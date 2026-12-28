import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2080911 : Store4 := (node (node (node (node (node (lf 57349) (lf 101716705222823) (lf 14027432133) (lf 140754267586798)) (node (lf 92918464454791) (lf 1450033) (lf 119311441748167) (lf 3244351)) (node (lf 99516339658901) (lf 106115288703145) (lf 61029808136231) (lf 15771828248)) (node (lf 12751945870) (lf 1153027620231151792) (lf 62129856946257) (lf 14362001492))) (node (node (lf 1409392645) (lf 483373) (lf 16040730831) (lf 3260675)) (node (lf 112711552966797) (lf 97318524493969) (lf 137453652033690) (lf 3178833)) (node (lf 118207768879251) (lf 12685107355) (lf 132506789404901) (lf 12080021539)) (node (lf 29139809902597) (lf 11953940565911115702276) (lf 141303419314385) (lf 15772418144))) (node (node (lf 1543577607) (lf 7315267629) (lf 7583965201) (lf 3326231)) (node (lf 114908697059465) (lf 8855234388183685070992) (lf 6510338081) (lf 3285391)) (node (lf 101715094446217) (lf 103916399665309) (lf 2056427) (lf 125355600674856)) (node (lf 125906229502117) (lf 118211393151111) (lf 2023669) (lf 125906229502117))) (node (node (lf 7305658333200028598407) (lf 4228259887) (lf 6107603027) (lf 3211559)) (node (lf 7748434236364146507923) (lf 32988905898004) (lf 55531981545509) (lf 126453501706256)) (node (lf 120407060603027) (lf 1581121) (lf 1957999) (lf 12885590080)) (node (lf 127004935774343) (lf 1679555) (lf 16443547829) (lf 127004935774343)))) (node (node (node (lf 286739) (lf 128104984289445) (lf 13758931085) (lf 140753999085758)) (node (lf 92919001325701) (lf 35737416605737) (lf 1108004270019068054) (lf 3178821)) (node (lf 810731505810817156) (lf 105565532881064) (lf 60480052314150) (lf 12080873524)) (node (lf 53330676293657) (lf 1630403) (lf 62129789829200) (lf 876628))) (node (node (lf 2508919334607006007301) (lf 876603) (lf 16040714383) (lf 3350935)) (node (lf 96216999387271) (lf 132503030849681) (lf 6510256205) (lf 3293535)) (node (lf 14429642899) (lf 9224227824150620029082) (lf 131957033582820) (lf 14362001443)) (node (lf 55528894275589) (lf 1630279) (lf 9445818464107210014896) (lf 15772450916))) (node (node (lf 4764917767) (lf 11879686309) (lf 123709085573265) (lf 3326235)) (node (lf 936845489248256140) (lf 3557187603) (lf 141302345441489) (lf 3219847)) (node (lf 828746454143238280) (lf 103915996946589) (lf 62129722662957) (lf 131952670539816)) (node (lf 1026915284316102788) (lf 5436399685) (lf 2007219) (lf 1026915284316102788))) (node (node (lf 1677795335) (lf 7449600047) (lf 14698602707) (lf 3195179)) (node (lf 46732801122323) (lf 9002857885867424759956) (lf 55531914428452) (lf 10470227992)) (node (lf 103914386186389) (lf 35738221944865) (lf 13503521126143666798638) (lf 126456722931776)) (node (lf 126455515504774) (lf 1794255) (lf 2056315) (lf 126455515504774)))) (node (node (node (lf 1204359) (lf 128104984289417) (lf 5436465223) (lf 17248821441)) (node (lf 756688309476966532) (lf 35737416572945) (lf 123709622509721) (lf 3227975)) (node (lf 47830433718291) (lf 1531963) (lf 131407143526599) (lf 14362574934)) (node (lf 1297089473536073744) (lf 5704884293) (lf 141303419363565) (lf 125358687682646))) (node (node (lf 13221568645) (lf 1925293) (lf 7583965263) (lf 3178773)) (node (lf 11745222791) (lf 106114751766673) (lf 1567305452923551820) (lf 3309923)) (node (lf 18143619768341) (lf 4094124085) (lf 1925227) (lf 1925155)) (node (lf 88255274414894044026257412) (lf 6912925767) (lf 9445818463007429755056) (lf 131956831289446))) (node (node (lf 11208302727) (lf 11611185293) (lf 132505178579089) (lf 3293473)) (node (lf 1543675923) (lf 12148170899) (lf 140752589619408) (lf 92368640737296)) (node (lf 972878684850651272) (lf 4362592303) (lf 110016382146554406048989228) (lf 117659824472116)) (node (lf 2751782919) (lf 4698177544) (lf 2023603) (lf 2751782919))) (node (node (lf 1677795333) (lf 16040468655) (lf 5704818709) (lf 3326251)) (node (lf 46732801122309) (lf 4228276263) (lf 128108474179749) (lf 105563317338136)) (node (lf 103364630364300) (lf 35738154827808) (lf 132507192058031) (lf 1597524)) (node (lf 26940786663433) (lf 1053962173398220994) (lf 2056379) (lf 26940786663433)))) (node (node (node (lf 1089541) (lf 8560081976655523119240) (lf 7449731143) (lf 3187075)) (node (lf 86321394720901) (lf 91880723694654925561987088) (lf 778331) (lf 3244363)) (node (lf 5838659603) (lf 4228341787) (lf 9076870068535266394278) (lf 1278059)) (node (lf 811043) (lf 5704818693) (lf 141303419347177) (lf 131955757547606))) (node (node (lf 13221666949) (lf 128655344124076) (lf 7583965261) (lf 3211543)) (node (lf 44532435656713) (lf 132504104607913) (lf 1576312652513886286) (lf 3309933)) (node (lf 17593863946260) (lf 4094074925) (lf 1007723) (lf 13087604776)) (node (lf 99517145063557) (lf 56630151012359) (lf 811091) (lf 99517145063557))) (node (node (lf 13355835527) (lf 15906218125) (lf 1080987069898670224) (lf 3227941)) (node (lf 3025491222364862709779) (lf 33538661720085) (lf 15504023779) (lf 9664364560)) (node (lf 10537361555) (lf 12953575599) (lf 130307497500845) (lf 12080472116)) (node (lf 6912532487) (lf 745549) (lf 1859795) (lf 6912532487))) (node (node (lf 2751602697) (lf 12819226767) (lf 51682885648454) (lf 3178813)) (node (lf 86321931657363) (lf 4161159206) (lf 9003056068993060733092) (lf 123155503644696)) (node (lf 12819062927) (lf 141300197728433) (lf 16040911023) (lf 15436636262)) (node (lf 26391030841352) (lf 630853) (lf 892989) (lf 26391030841352))))) (node (node (node (node (lf 155653) (lf 128104984289447) (lf 15906513101) (lf 1153058960071049406)) (node (lf 92919001325703) (lf 35737416622121) (lf 135804250415303) (lf 3277119)) (node (lf 99516071190661) (lf 106115288703129) (lf 60480052543558) (lf 131951596797976)) (node (lf 12751913102) (lf 1153027620231119024) (lf 62129856946225) (lf 15033172052))) (node (node (lf 2483200005) (lf 385059) (lf 14027448463) (lf 3293443)) (node (lf 774704907479523460) (lf 132503030849705) (lf 6510305365) (lf 3211601)) (node (lf 10268893319) (lf 12819325083) (lf 128108608659625) (lf 12885426211)) (node (lf 55528894308389) (lf 125907840311429) (lf 141303419314353) (lf 131956428636256))) (node (node (lf 2617319431) (lf 4094009381) (lf 62128917192721) (lf 3162395)) (node (lf 114910844559501) (lf 1466419) (lf 53332689952801) (lf 3342703)) (node (lf 119307280490633) (lf 106115557138605) (lf 1941613) (lf 126455112319016)) (node (lf 125905692565637) (lf 127008023044231) (lf 2056437) (lf 125905692565637))) (node (node (lf 1122313) (lf 7449485359) (lf 5704933395) (lf 3227943)) (node (lf 1220629) (lf 103915996881045) (lf 59930162274341) (lf 9664552976)) (node (lf 120409073885339) (lf 35738356260913) (lf 62129856897103) (lf 117660629778496)) (node (lf 127005338427527) (lf 1794253) (lf 2023655) (lf 127005338427527)))) (node (node (node (lf 1161947396767268868) (lf 128105521160357) (lf 15906480269) (lf 137455464202430)) (node (lf 92919001391241) (lf 26941055115281) (lf 9076770979996205891734) (lf 3227973)) (node (lf 810733704834072708) (lf 105565532881048) (lf 131407277777095) (lf 12886179904)) (node (lf 53330676293649) (lf 1728707) (lf 62129789829168) (lf 1925204))) (node (node (lf 9463472261) (lf 10994736881380318609442) (lf 1071971074416623758) (lf 3211529)) (node (lf 113809185431687) (lf 106114751766697) (lf 794709) (lf 3318163)) (node (lf 14429642887) (lf 1548349) (lf 128108541542568) (lf 15033172003)) (node (lf 88253503491431971867082756) (lf 5839118407) (lf 8892402629997261095088) (lf 131956697071716))) (node (node (lf 4765048839) (lf 12685025453) (lf 132505178595473) (lf 3178785)) (node (lf 936845489248256136) (lf 483379) (lf 15101264080) (lf 83572547584016)) (node (lf 972861642219094152) (lf 864795044787683500) (lf 7584194637) (lf 105565196386356)) (node (lf 1368103) (lf 4765294601) (lf 2056439) (lf 1368103))) (node (node (lf 2751537159) (lf 11879702695) (lf 14430134419) (lf 3244331)) (node (lf 29138736029701) (lf 9002839869819446395028) (lf 59380406452260) (lf 10200834072)) (node (lf 846763051944411276) (lf 35738289143856) (lf 13503516619794991923246) (lf 12885778496)) (node (lf 1384489) (lf 1925327) (lf 1007707) (lf 1384489)))) (node (node (node (lf 1597575) (lf 128105521160329) (lf 6376005711) (lf 141303419248833)) (node (lf 1155085) (lf 62126769446953) (lf 15034163414) (lf 3342663)) (node (lf 1677910023) (lf 4228358203) (lf 127008828350631) (lf 15033663584)) (node (lf 303139) (lf 6778626117) (lf 141303419363561) (lf 126458199326806))) (node (node (lf 11074117765) (lf 1532079) (lf 5436465169) (lf 3227925)) (node (lf 13892706439) (lf 132504104607917) (lf 53332690034775) (lf 3342691)) (node (lf 13745439023113) (lf 35738221977645) (lf 893035) (lf 16107044899)) (node (lf 99517413531813) (lf 5839052807) (lf 1007715) (lf 16107044971))) (node (node (lf 13355786375) (lf 15906218149) (lf 132506252353681) (lf 3326241)) (node (lf 3422724115) (lf 12550824083) (lf 1859683) (lf 98965710602256)) (node (lf 1269787) (lf 1432179870104240174) (lf 132507057823949) (lf 123157382692916)) (node (lf 6912548903) (lf 5369282568) (lf 2056419) (lf 6912548903))) (node (node (lf 2751537157) (lf 12819226791) (lf 46734747664404) (lf 3178801)) (node (lf 10182836929063844724740) (lf 4228276247) (lf 9003074085041039229124) (lf 13087473688)) (node (lf 103364630315148) (lf 141300197744829) (lf 16175194319) (lf 14362894422)) (node (lf 26940786647049) (lf 1679437) (lf 16846119099) (lf 26940786647049)))) (node (node (node (lf 1409359877) (lf 8560118009301034123400) (lf 7449862223) (lf 3195139)) (node (lf 95118293082253) (lf 91882494582086001678942224) (lf 1007707) (lf 3260747)) (node (lf 5838659591) (lf 8254906427) (lf 9076843046387410583718) (lf 1925276)) (node (lf 1351717) (lf 6778560517) (lf 141303419347153) (lf 125359358771296))) (node (node (lf 13221798021) (lf 1417261) (lf 62128917192781) (lf 3227927)) (node (lf 44533509398537) (lf 132503030800529) (lf 1576312102422495310) (lf 3162479)) (node (lf 13745371906056) (lf 11658630518499585720364) (lf 1941739) (lf 11274977320)) (node (lf 125906229469349) (lf 56630687883271) (lf 811059) (lf 125906229469349))) (node (node (lf 11208417415) (lf 8707709976289488437388) (lf 1080987069898653840) (lf 3309861)) (node (lf 10134659219) (lf 32988906012708) (lf 1053968771944571074) (lf 117657408552976)) (node (lf 12550643867) (lf 1581247) (lf 1080994218402152620) (lf 15772057652)) (node (lf 88859811084653856798556166) (lf 876635) (lf 1859763) (lf 88859811084653856798556166))) (node (node (lf 2751668233) (lf 16040583343) (lf 51682885648406) (lf 3195197)) (node (lf 99516071190675) (lf 4161159190) (lf 9003074083391570215076) (lf 125354526933016)) (node (lf 104463940632718) (lf 869299194305118384) (lf 16040714415) (lf 1597547)) (node (lf 26391030824968) (lf 7315497029) (lf 8188166204) (lf 26391030824968))))) (node (node (node (node (lf 155655) (lf 101716705222821) (lf 14027432077) (lf 140754267586750)) (node (lf 84122371432581) (lf 62125695688745) (lf 1108004270019068102) (lf 3326271)) (node (lf 99516339626117) (lf 101716973658265) (lf 60480052543526) (lf 1277987)) (node (lf 35736342700049) (lf 1153027620096901296) (lf 62129856716849) (lf 15301640276))) (node (node (lf 4630683653) (lf 483375) (lf 16040714439) (lf 3318163)) (node (lf 918828891648401540) (lf 106114751783057) (lf 794715) (lf 3178845)) (node (lf 14429659287) (lf 12550824091) (lf 132506789404841) (lf 1597475)) (node (lf 55528088969221) (lf 112163408068740) (lf 141303419117745) (lf 126459138850916))) (node (node (lf 4764803079) (lf 7315234853) (lf 101553901350691461298487312) (lf 3195163)) (node (lf 792713258540826760) (lf 434227) (lf 6510223393) (lf 3252619)) (node (lf 119309428007061) (lf 106115557138589) (lf 7584194661) (lf 11275165736)) (node (lf 125906229436549) (lf 963883583311200390) (lf 2007267) (lf 125906229436549))) (node (node (lf 1140924423) (lf 4228243495) (lf 6107619411) (lf 3309863)) (node (lf 29138736029715) (lf 6936804533563976614036) (lf 59380406698052) (lf 15771762704)) (node (lf 981886983818403986) (lf 35738356260897) (lf 62129856897071) (lf 123158187999296)) (node (lf 95668787273862) (lf 1925325) (lf 2023639) (lf 95668787273862)))) (node (node (node (lf 1106053) (lf 101716705222793) (lf 1062963875027648652) (lf 17248952545)) (node (lf 684626317392527492) (lf 62125695672361) (lf 1108004270018969750) (lf 3293509)) (node (lf 1237015) (lf 101716906541208) (lf 131407277777063) (lf 1597596)) (node (lf 1297089471455625232) (lf 1859779) (lf 62129789599792) (lf 16107044948))) (node (node (lf 10000343173) (lf 1433773) (lf 1712209) (lf 3178765)) (node (lf 11745239183) (lf 97318390276241) (lf 794701) (lf 3342687)) (node (lf 963853893275631750) (lf 35738222026805) (lf 131957033582760) (lf 15301640227)) (node (lf 88255274414894044227608610) (lf 6912860231) (lf 9445818464107209818288) (lf 15435915366))) (node (node (lf 9597689991) (lf 15906250925) (lf 132506252353741) (lf 3211553)) (node (lf 936845489248239752) (lf 417811) (lf 17181712600) (lf 10470162448)) (node (lf 972878684850667668) (lf 1564735) (lf 7584194605) (lf 13087703092)) (node (lf 3154452519) (lf 5436383241) (lf 2023651) (lf 3154452519))) (node (node (lf 22541129293829) (lf 12819243183) (lf 14698569875) (lf 3260715)) (node (lf 46730922074117) (lf 9002857884217955877012) (lf 130307497681061) (lf 92369177608216)) (node (lf 86321998758028) (lf 35738289143840) (lf 16175194343) (lf 15772155968)) (node (lf 26940786663461) (lf 1794243) (lf 1007675) (lf 26940786663461)))) (node (node (node (lf 1597587) (lf 6789194545579406164104) (lf 7449747535) (lf 141303352131776)) (node (lf 1207006484530069517) (lf 62125695639569) (lf 14564376728) (lf 3162443)) (node (lf 47830433718279) (lf 4094124083) (lf 131407143297191) (lf 15302099044)) (node (lf 319523) (lf 5167947781) (lf 132507192074449) (lf 14362173526))) (node (node (lf 13221601413) (lf 1925295) (lf 62128917192783) (lf 3277077)) (node (lf 13892968591) (lf 132503030833297) (lf 53332690001999) (lf 3178861)) (node (lf 18143619768329) (lf 4362575925) (lf 909419) (lf 98967321215016)) (node (lf 95119098552453) (lf 6912794631) (lf 1007699) (lf 16108052592))) (node (node (lf 10134610055) (lf 12684992653) (lf 1080987069898670284) (lf 3178789)) (node (lf 5570207763) (lf 1482805) (lf 6913040483) (lf 105562780467216)) (node (lf 155037179535378) (lf 12953575611) (lf 132507057823917) (lf 125356405981236)) (node (lf 3154436103) (lf 5369266184) (lf 2056403) (lf 3154436103))) (node (node (lf 22541666230281) (lf 11745419407) (lf 1761367) (lf 3211569)) (node (lf 10182981044251920580612) (lf 3422871575) (lf 9003074085041039229092) (lf 10201235480)) (node (lf 10403111055) (lf 141300197744817) (lf 16175194287) (lf 15033983072)) (node (lf 26391030841380) (lf 5436448837) (lf 1007725) (lf 26391030841380)))) (node (node (node (lf 2483101701) (lf 8560118009301034107016) (lf 6375989263) (lf 3227907)) (node (lf 112710479126669) (lf 91882494649641645491191824) (lf 8255168603) (lf 3293515)) (node (lf 10256777027746147745798) (lf 4501284810151336230938) (lf 9076870068535266164902) (lf 16107405424)) (node (lf 29140078370853) (lf 55531042086981) (lf 141303419347121) (lf 126458870415456))) (node (node (lf 7231862348606289805445) (lf 3288703013) (lf 7584096337) (lf 3277079)) (node (lf 2951623176328392572936) (lf 132504104607889) (lf 1843297) (lf 3211631)) (node (lf 17593863946248) (lf 106115557187765) (lf 1958123) (lf 117659019165736)) (node (lf 125905424130181) (lf 12027736550504854511622) (lf 679987) (lf 125905424130181))) (node (node (lf 13355901063) (lf 1433647) (lf 1728595) (lf 3326245)) (node (lf 14161191059) (lf 32988906012692) (lf 1876069) (lf 123154966773776)) (node (lf 14698127515) (lf 1564859) (lf 1080994218401956012) (lf 131953475846196)) (node (lf 96218610196615) (lf 1486246157188972620) (lf 1728691) (lf 96218610196615))) (node (node (lf 79790579942186610048679940) (lf 16040452239) (lf 47834259308566) (lf 3277117)) (node (lf 99516339626131) (lf 3355754518) (lf 9003074085041038983332) (lf 126454038577176)) (node (lf 10335993998) (lf 9445602264933595545776) (lf 8855513644349823500462) (lf 1925315)) (node (lf 97318121824421) (lf 893005) (lf 17249034431) (lf 97318121824421))))) (node (node (node (node (lf 286727) (lf 97318121808009) (lf 15906480325) (lf 140754267521214)) (node (lf 92918464454789) (lf 62126769446959) (lf 972895731106496662) (lf 3350935)) (node (lf 702645114753925252) (lf 106115288604825) (lf 56631426072614) (lf 11275567144)) (node (lf 53328528744465) (lf 1614019) (lf 62129722499121) (lf 15435874388))) (node (node (lf 4630814725) (lf 483363) (lf 13893165199) (lf 3326211)) (node (lf 9731956871) (lf 132504104607919) (lf 745557) (lf 3211615)) (node (lf 118207768879239) (lf 16845856923) (lf 132506789388457) (lf 688163)) (node (lf 55528894341157) (lf 125357547602052) (lf 9445818464107210014928) (lf 15301697636))) (node (node (lf 2617434119) (lf 7315365933) (lf 132506252353743) (lf 3277083)) (node (lf 936828446616682632) (lf 3959857203) (lf 53332622835744) (lf 3187075)) (node (lf 119309428007049) (lf 106115557073053) (lf 62129722662989) (lf 15771959336)) (node (lf 810742502202318980) (lf 1035941177349128326) (lf 2007251) (lf 810742502202318980))) (node (node (lf 22541666164743) (lf 7449468967) (lf 5839151123) (lf 3162411)) (node (lf 46730922074131) (lf 9002857885867424759972) (lf 59380406698020) (lf 131951059927056)) (node (lf 86322065875085) (lf 35738356162593) (lf 62129856700463) (lf 125357211287616)) (node (lf 1035923583082487942) (lf 1695939) (lf 16577781975) (lf 1035923583082487942)))) (node (node (node (lf 1597573) (lf 128105521225897) (lf 1695823) (lf 17248952513)) (node (lf 756683911430455428) (lf 62126769446957) (lf 1108003719927611542) (lf 3211591)) (node (lf 1677910035) (lf 105565532782744) (lf 135805324288199) (lf 1278036)) (node (lf 1297089473536073752) (lf 1613893) (lf 62129655382064) (lf 123159664394326))) (node (node (lf 11074084997) (lf 1532077) (lf 6510223439) (lf 3293453)) (node (lf 13892722831) (lf 132503030833321) (lf 696397) (lf 3228003)) (node (lf 1253401) (lf 4362575931) (lf 131957033566376) (lf 15435874339)) (node (lf 88255274378863047984037892) (lf 5302181895) (lf 9445818464106941382832) (lf 15772467302))) (node (node (lf 10134560903) (lf 12684992677) (lf 123709085556881) (lf 3244321)) (node (lf 1204243) (lf 12550840499) (lf 17181712592) (lf 9663963152)) (node (lf 972878684850667656) (lf 4362592315) (lf 7315693613) (lf 12080283700)) (node (lf 25841275035655) (lf 5369282628) (lf 2023635) (lf 25841275035655))) (node (node (lf 22541666164741) (lf 11879702671) (lf 5704933397) (lf 3309867)) (node (lf 46732801155093) (lf 9002857885867424645268) (lf 130307766132901) (lf 98966247473176)) (node (lf 103364630364308) (lf 35738289045536) (lf 132507192058063) (lf 131954281152576)) (node (lf 22542605918217) (lf 1925339) (lf 2056411) (lf 22542605918217)))) (node (node (node (lf 106662426886276) (lf 8560118009301034123428) (lf 6375989319) (lf 3162371)) (node (lf 1207006484530044932) (lf 62126769446929) (lf 15034163352) (lf 3195211)) (node (lf 5838675991) (lf 4228341811) (lf 9076870068535266394310) (lf 15436316774)) (node (lf 417827) (lf 6778691653) (lf 141303419363537) (lf 15772336214))) (node (node (lf 11074183301) (lf 1925307) (lf 53331750412305) (lf 3293461)) (node (lf 927837190414786694) (lf 106114751733905) (lf 12913153249393756520526) (lf 3244397)) (node (lf 18143619751945) (lf 4362575917) (lf 876643) (lf 105564391079976)) (node (lf 125905692598437) (lf 56630687948871) (lf 1007667) (lf 125905692598437))) (node (node (lf 11208351879) (lf 15906349229) (lf 1080978823360118928) (lf 3195173)) (node (lf 1812127763) (lf 29140480991253) (lf 13060772241828668530722) (lf 13087408144)) (node (lf 155037179789339) (lf 12953575611) (lf 132507057627309) (lf 126455917625396)) (node (lf 6912598055) (lf 647245) (lf 2056371) (lf 6912598055))) (node (node (lf 1677860873) (lf 16040452263) (lf 52232641372183) (lf 3260721)) (node (lf 10182981059645083369476) (lf 4228177943) (lf 8707908163813707907236) (lf 117657945423896)) (node (lf 12819062935) (lf 141300197728441) (lf 16040911055) (lf 15302418532)) (node (lf 22542538801160) (lf 663629) (lf 1007677) (lf 22542538801160)))) (node (node (node (lf 4630585349) (lf 385069) (lf 14027448519) (lf 3252619)) (node (lf 95118293049477) (lf 106114751783081) (lf 16846119067) (lf 3342667)) (node (lf 10268893331) (lf 12819341499) (lf 9076870067985174806694) (lf 11274616867)) (node (lf 55528357437477) (lf 55531042021381) (lf 132507057660081) (lf 15033262176))) (node (node (lf 1105927) (lf 4094042157) (lf 6510223377) (lf 3293463)) (node (lf 2951695242168969035784) (lf 8855301943827497320616) (lf 6510338129) (lf 3244399)) (node (lf 17593863929864) (lf 106115557187741) (lf 1925347) (lf 123156577386536)) (node (lf 99517413499013) (lf 127008023109831) (lf 67076786634802) (lf 99517413499013))) (node (node (lf 13356032135) (lf 3288719399) (lf 5839167571) (lf 3162407)) (node (lf 10403111059) (lf 29140413874196) (lf 59930162520101) (lf 125353990062096)) (node (lf 102814874558611) (lf 1564847) (lf 1067481769849749676) (lf 13087801408)) (node (lf 127005338443943) (lf 1695949) (lf 9224480056518695862450) (lf 127005338443943))) (node (node (lf 84122371432583) (lf 8781505959783715618958) (lf 51682885550102) (lf 3211583)) (node (lf 86321931657349) (lf 4161060886) (lf 1892455) (lf 10201423896)) (node (lf 12751945878) (lf 1153027620231151800) (lf 1974385) (lf 16107724912)) (node (lf 101716168335525) (lf 7315496973) (lf 17248936127) (lf 101716168335525))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbba3dbc3b108f1 0xd24172c2e50b92 0xb92177c105037e 0x11ea3dcc1050372) (w 0xd6411c47bb88be 0x1024052435786ae 0x1efe07782dc8f7b 0xc0c17447c1858a)) (q (w 0x179424247c3868a 0x141c2dd82fc8f8b 0x13dc2e284fc8f8f 0x13f613e80b689ef) (w 0x18023e4c1170271 0x11ea3e5c5cf0baa 0xb1417d47cd8b7a 0x1f462f284888f9f))) (q (q (w 0x48c00b47d3824a 0x173c24647d5823e 0x9cc0f44487890e 0xc141818736891b) (w 0x1f6626a85028faf 0x13323edc6c90d2d 0xd7c11c47dd8c22 0x1f861ad86048fbf)) (q (w 0x1bc23f1c5b909d1 0x1f963eb86ed0602 0x6cc0dd87a90471 0x1fa60ee82388fcf) (w 0x19123f5c1e100c1 0x174417446458d92 0x1fbe31c811c8fdb 0xb7a3f8c2ab0471)))) (q (q (q (w 0x189431f47f3858a 0x1d2c18387348c4b 0x1aac34e463f8fae 0x1f5e11583dd0cde) (w 0xdf23fac2d105d1 0x6cc17247f78572 0x1fee1ad83828ff3 0x19c611586290ce1)) (q (w 0x13a23fec35b0305 0xd341b747ff8b76 0x1cf418287509003 0x18ee362863a9007) (w 0x4043a746818d02 0x18a432048058e1e 0x201e12482388c83 0x11ca404c45f08e5))) (q (q (w 0x19bc115480b8b7a 0x11b40b084a08cdf 0xaac0d9821c82c3 0x4943b987d488db) (w 0x1f563b887d4901b 0xdea407c25b0471 0xdc2408c27304d6 0x59c0624813852e)) (q (w 0x205e2f985de902b 0x20661ee87db0d79 0x187240dc0790d95 0x2c335881d8d8a) (w 0x13e4129855c903f 0x207434c482189e6 0xb6a40ec3dd0016 0x16cc2734823858a))))) (q (q (q (q (w 0x209e16282f8904b 0x1392313c6290c4d 0x3f43fa46298b72 0x20a60d181f48feb) (w 0x1d9a415c5b908e5 0xcac1c0482d872e 0x20c622f8478905f 0x16a420f855707e1)) (q (w 0x169a419c3890b5e 0x157c41ac5af049a 0x17c411c48378b4e 0x20ee19a83709073) (w 0xd5a41ec54d0bf5 0x20fe1c28383068e 0x187630f861d0015 0x4f230fc15b02fd))) (q (q (w 0x11a440b484180ea 0x210e03d83d0902f 0x8e2422c3970ea9 0xd241a0884783be) (w 0x212e21e83d29093 0x3bc3f9484d80f6 0x207e40f822a909f 0xbe2335c66b0455)) (q (w 0x16cc27248518b76 0x1a6634c83dc90a7 0x8e242ac33d0471 0x1c2c42bc3490682) (w 0xe5c1e748598eda 0x17bc0ae84a090b7 0x217e2ac84f490bb 0xb7a430c02f0121)))) (q (q (q (w 0x2640b9486381de 0x1ec03b86d090cb 0x21a60c4870a90cf 0x185e30c86170015) (w 0x11f230cc15902fd 0x150441c486b822e 0x64c0cb88629073 0x21be03a86da90db)) (q (w 0xbfa438c1130279 0xb1417e4873869a 0x21de031813c90eb 0x21e623e85bd05f9) (w 0x32243dc0eb027d 0x1b1c321487d8136 0x21fe1ae860a8c87 0xf4a440c8390472))) (q (q (w 0xc942ef488380c6 0xce42fd4325864e 0x18c0a443278a9a 0xf743ed86a6910b) (w 0xc841a544bb8976 0x1f6e2f8887e8643 0xdc243fc275016d 0xd0c42a48878522)) (q (w 0x222620f84ca90ab 0x222e16f85bb09cd 0x22362d784030b51 0x140a447c07b03f1) (w 0x224e23e88918b72 0xe0c1bf82a510a9 0x225e22083d2912b 0x5ca44cc0ad0195)))))) (q (q (q (q (q (w 0x15e411c489b8136 0x227e2348484913b 0x1f8e1cb87e308e5 0x22861c2824905c9) (w 0x14362d6850d0b61 0x228e19f83470471 0xb92452c82d08e5 0x9440b948a78336)) (q (w 0x22ae2dc85069153 0xd5a456c2a70705 0x22be1bf83850566 0x17ea458c44709a1) (w 0xea428f48b38a8a 0x53c016814c916b 0x22e622083d4916f 0xac41c248bb80f2))) (q (q (w 0x22541ac835710aa 0x22f6455847c912b 0xb9245fc15b0651 0x182a460c02d005e) (w 0x38c45348c38a2a 0x9cc02d81e4914f 0x231e1d8847c918b 0x146a403c26d100d)) (q (w 0x147c29648c980a6 0x17142ed82e69197 0x17142ed82ea919b 0x189e313800a919f) (w 0xf52468c5e30a31 0x11042c748d380f2 0x235e1d8850891ab 0xbaa46cc0ad0305)))) (q (q (q (w 0x141246dc5e1038a 0x158430548dd89aa 0xa4c14886e691bf 0x238e019817291c3) (w 0xec4472c4d50a0d 0x23a641c860291cf 0x23ae36c82950f19 0x41a476c3570705)) (q (w 0x20e2083c011001a 0x136428b48ef84e2 0x1b5414a876e91e3 0x18142ba883891e7) (w 0xd3430248f58c12 0x1f6c3ef88f491ef 0xe123efc5e30ada 0x181247cc3430566))) (q (q (w 0x23ee41c823906ba 0x181e30385cb0c11 0x182601982510391 0x1ef227ec42909f9) (w 0x15c43f47bd806a 0x15f629e857c80af 0x136a1e3c389078d 0xe241e244db871a)) (q (w 0xe961c383a4878b 0x15721d3c387074d 0x14ec2ad455d8a76 0x157e29d855e8ab7) (w 0x15423e1c1010f85 0x6540ed45518a66 0x6ae0c981aa83b7 0x15aa2b4c5350ad1))))) (q (q (q (q (w 0x14dc26b456b8a6a 0x6be0c981ae89af 0x6b20d8c1930361 0xc0423641ad8326) (w 0x20ce118883288db 0x2a311c6230015 0x1884005461b8c36 0x1886333822a8017)) (q (w 0x8aa333c6690455 0x1a541ee422b8cda 0x19b634b83dc8cd3 0xf7234ac69b07b9) (w 0x1a7c1ee46978d3a 0x1a6e35784d687bb 0x135a34ec6b309ad 0x1b1c32f44d78d62))) (q (q (w 0x1a7e36386ba8cbf 0x19a2310c6c70c41 0x1b2432b46698d8e 0x19ee364867a8caf) (w 0x199a30dc6c90c35 0x1b2433646678d92 0x18ce36286328cdb 0x198a32cc6c50cb1)) (q (w 0x1b1434546638d8a 0x1a4636286908d17 0x19da34dc6c50d35 0x1b0400546778d82) (w 0x8ae360822a8017 0x18ba34ac6c10d29 0x1aac31b462f8d56 0x194635586508c6f)))) (q (q (q (w 0x1aa2346c6ab0d19 0x1aac31146a98d56 0x1a5e35586968c47 0x1972342c6870d09) (w 0x1a1c324465d8d0e 0x194e34386528c93 0x5a343c77d002d 0xe2c00b43e787ce)) (q (w 0xe1e1c380168717 0x5a355c725002d 0xe2400b46af8ef6 0xe361c680168713) (w 0x5a1f0c3e1002d 0x1ce400b43ed87da 0x1ace3bb80168d63 0x5a35dc771002d))) (q (q (w 0x1dfc00b46c18ebe 0x1b1e3b980168d8b 0x5a364c779002d 0x1dd400b46f38de6) (w 0x1ce63a680168e4b 0x5a36bc6d7002d 0x541f840178e1a 0x3e00783f0802b)) (q (w 0x1a72009c01307e1 0x66426b43f18332 0x1a6e0cc869a89af 0xb6a34ec1a31115) (w 0x207a386c1a30ffe 0x169a164c2c9058e 0xb723a6c553089a 0xb44175475f858a))))))) (q (q (q (q (q (q (w 0x151446a47718376 0xec43ab4773852e 0x1dde14b836e8eeb 0x23ba3bcc07503f5) (w 0x18143bdc6070496 0x17941ad838306fe 0x1de614a87788efb 0x16dc3bfc1a305b5)) (q (w 0xdc17347ff9166 0xb94304817290ff 0x118c230881c8c13 0x222e21e83d4903b) (w 0xb72477c3130fad 0x15842c548fd9016 0x24060e581f491ff 0x240e15882a50471))) (q (q (w 0x1412482c10f0c39 0x10ec1ee490783a6 0x35c0aa443b886a 0x242e0e988dc9213) (w 0x7e2486c2cf117d 0x1462487c13d05ee 0x7b427384d30a5e 0x207a488c1eb0396)) (q (w 0x7dc17c81a50596 0x15842c189109227 0x74c3c385e70afe 0x7cc27349118f0a) (w 0x44c08785bb1226 0x160c48882ff05f2 0xa143c487270f0a 0xd6c1c04911851a)))) (q (q (q (w 0x245614983709227 0x245e29985350b15 0x24660ca819303e9 0xb44235812901c1) (w 0xbea48dc0fd02b2 0xb3417d491d8262 0xc72490c10f123f 0xd34303492382aa)) (q (w 0x182c2b0858c924b 0x24a62de82fa924f 0x141a495c0a70305 0x54360492d83a6) (w 0x163a497c00f0026 0xf540fd893189c6 0x332499c07b087a 0xe5c1ea49358132))) (q (q (w 0x74417e493780f6 0x24ee2a185889273 0x29c49ec09b0189 0x250620d8588927f) (w 0xbf4482c1131209 0xb3407b813a9287 0x7dc0d2894305e6 0x1ec09e49438c66)) (q (w 0x251e2a284e4928b 0x252629985390bf5 0x188433cc6790675 0x250c17c494b8626) (w 0x250e0f981ed0cd6 0x182c2f4894b1165 0x13142c485611222 0xa34142829306b6))))) (q (q (q (q (w 0x1e142a287890e4e 0x250c273494b8bca 0x250e2db85b30bda 0x1624488841b11dd) (w 0x1c9c1468285098e 0x9430e48ef8f12 0x7c40e884eb027e 0xc4c49082f903da)) (q (w 0x10ec34c86710596 0x250c45988ef086a 0x15144a584ad094a 0x12ac3c287270f12) (w 0x10d6146828505aa 0x10d4477c4ab0ec1 0x8ac34144358526 0x1632115c31306a6))) (q (q (w 0x24cc3c24683887a 0x16fa21ac4350956 0x179430549118596 0x250e25587809267) (w 0xc3c1724435886a 0x4f402381f69297 0x183c489494d80ce 0x25460c48760929f)) (q (w 0x254e14e86210ce5 0x1a824aac02509d5 0x18c407b46a18cd2 0x9409f49578c2e) (w 0x256e29b84e692b3 0xbfa4aec5bb0a0d 0x123a4afc26104be 0x64c0fb49618bca)))) (q (q (q (w 0x259603d8963832a 0x1e3233dc67b0675 0x66c4a54967929e 0x25ae024850692d3) (w 0x25b6131825f11b9 0x25be03780ed027d 0x25c620b841b0a05 0x255c4b9c07b027d)) (q (w 0x2566037895892eb 0xbe24b5c04712d5 0x15b42d74977869a 0x25ee26a84e492f3) (w 0x13aa4aac1a512a9 0x186a4bec3f907fa 0x3da4bfc113021e 0x25fc17e49818946))) (q (q (w 0x254c14e82cb0cea 0x260e1fe84e492ff 0x26041ee84a912ad 0x44c313800b0c6a) (w 0x18d609e813f021e 0x25aa4c0c56d0c0d 0x1ec1e9498589aa 0x256e299895a930f)) (q (w 0x19d4114867b1291 0xf5233dc29d12fe 0x19f419d85fb09c6 0xbe4089800b0b6e) (w 0x894130895f1242 0xb540c384c50cf6 0x7cc11e84ab0e4e 0x16fa19dc1a503da)))))) (q (q (q (q (q (w 0x17ea33dc5f509be 0x10bc1e9467d90a6 0x344089895690a7 0xcec4bfc13d027e) (w 0x7cc255872705aa 0x6244bf433b834a 0xb540f981a50676 0x255a19dc4ab0e4e)) (q (w 0x17e4275497f81a2 0x25d608789749313 0x13ac17b85f906d9 0x25d4037895903ee) (w 0xb540c4894d128a 0x10d419d84ab0e4e 0x259c1a2870e8677 0xcec25582810ec2))) (q (q (w 0x12ac3c2433b886a 0x11bc2df433b8676 0x25660338870929b 0x1aca4bac02303ed) (w 0x262e00780150026 0x26362ea84970fa1 0x1814305856d0c29 0x69403781fa931f)) (q (w 0x243e03d890e9323 0x4f409f804712fd 0x264403d891903f2 0x29c35d497f85aa) (w 0xcec4bf49939236 0x7ec071896892ff 0x12ac4bf4969827e 0x1b6415e896692ff)))) (q (q (q (w 0x254438783450f1a 0x24dc4bf8435030e 0x25a2262c97f098a 0x24ba4a8c1eb025e) (w 0xea4243492f8eda 0x25a618982fa92cf 0x25fe299853709c9 0x2656057844b0191)) (q (w 0x25424cbc3bf0855 0x6241b8832b00f6 0xcee26287670676 0xd6c47a82b30701) (w 0x1c541a289518c1e 0x1ae42a849998bca 0x26643d546b98d2e 0xcee21a84c50676))) (q (q (w 0x25bc49b842f0c69 0x1ca416a878100f6 0x131619d87910f2a 0x18d614182890cdd) (w 0x5400780130d8d 0xaf44a749998f2e 0x1d8c36d83451337 0x13140c481870e22)) (q (w 0xcee21a833b0f32 0x182a07bc0d101ed 0xd5c47a44358ba6 0xd5c47444c58c1e) (w 0x23a630782b3054e 0xf424cec35b0c0d 0x74c0fb499f8736 0x242c20c85069343))))) (q (q (q (q (w 0x123a4d1c1d309aa 0xe3c1e849a588d6 0x18042e98516934f 0x26ae1af88f49353) (w 0x162a4d6c34910ae 0x15142c749af8ad6 0x26ce212860a9363 0x26d615982a70471)) (q (w 0x26de29e85410c01 0x123a4dcc5d705d5 0xdc24ddc10d0752 0x9dc0f249bd866e) (w 0x136a4dfc51b0a2e 0x21fc17444db8a7e 0x270613d857c90ff 0x180a4e1c46b0715))) (q (q (w 0xaa441c823906ba 0x15cc41b49c5856a 0x271e05380c4906f 0xa6a4e2c9c50b5d) (w 0x17e41b8836d04c2 0x12ac39d49c98a9e 0x4fc07b813c9397 0xdba07bc39b079a)) (q (w 0x26436449cd92be 0x246c06580cd014e 0x27463708717139f 0x274e0ca819705f9) (w 0x22024b6c96d06dd 0xabc15d82a30dca 0x3dc27248818b56 0x1a6433a86331392)))) (q (q (q (w 0x129425684ab0cda 0x14944e849d5887e 0x6aa109c5a30426 0x13ac1e8833700e2) (w 0x272407b83a90cfa 0x19d431986590a2e 0x2754336869909a6 0x10fc25284ad0956)) (q (w 0x1e1c07bc57f0ada 0x1e242f282d50426 0x84e21f842d0956 0xb5410984d513a9) (w 0x84e25587890afe 0xcec10984bb098d 0x12ac3c484a5095a 0xd3c1a886668427))) (q (q (w 0x17e44e4836d0cea 0x2644c949c98a9e 0x203a4c9c0cd0196 0xe240ff81df0132) (w 0x7fe28b85190786 0x139c289819b0431 0x144e2ec84d3090a 0x144c28c884903fd)) (q (w 0x246c4c9878b0b36 0x125c38786d90fb6 0x7fe2b685250bca 0x7fc2d2859d1101) (w 0x7fe2f285250ada 0x1e1c289c4d512e1 0x18c03b89c903fe 0x10bc263841707a6)))))))) (q (q (q (q (q (q (q (w 0xcec25e812f0426 0x12ac3c487270afe 0x4bc18784bd0c2a 0x131a0ffc4ab0ec2) (w 0x7fc3c2421392e2 0x75c17c41ff8956 0x76417e459d86a2 0x19ac31189050b4b)) (q (w 0x1044281480f8cde 0x84e1098849882a 0x33405380990d81 0x21c36048818196) (w 0xea41e749718102 0x1d84242882d13a3 0x112c4978469092e 0x25c4440842d08a2))) (q (q (w 0x1cdc36a891b0576 0x7fc0c4818710d2 0x179430a833b025e 0xcec4e541ff897a) (w 0x273c04086c893af 0x273e37082bb1236 0x3da4ecc6bd0ad1 0xcac3dc40f78a4a)) (q (w 0x16cc26a85fb139e 0x10fc07b89c913aa 0x1c9c2f2857f05aa 0x1e2419d842d0956) (w 0x1aea07bc42f0956 0x6cc0dc823903ba 0x165c10e821b0fb6 0x246c15d89930b42)))) (q (q (q (w 0x18c03b878b0db2 0x131c20b85e507a6 0x1e2407b84c70976 0x1e1425284ad0956) (w 0xac06440f78956 0x12ac387402b8196 0x7fc4eb80f71327 0x6aa07bc4bd0c2a)) (q (w 0x3dc47749c9848a 0x6e43f483ec81ef 0x8743ed892f0366 0x165c228844b0436) (w 0xaec4b888810b42 0x1cdc3b686d51236 0x3dc0c4818710d2 0x179430a833b03fe))) (q (q (w 0x158428240f7897a 0x112e19a85fa83ff 0x131a2cbc425078d 0x40417445a1887e) (w 0x5f413c80b68fd3 0xd0c450486982fe 0x16b2440c61106ae 0x151433e48a18c1a)) (q (w 0x178c2b688e892e3 0x27561cb83d0939f 0x275e24881250911 0x23224edc54309ed) (w 0x154c27b48c980a2 0x25c619a897093bb 0x5424efc43d098d 0x110c2c749e1810a))))) (q (q (q (q (w 0x279604286b093c7 0x279e03f8123029d 0x27a62b183ad0a05 0xdfa4f5c2710581) (w 0x5424f6c8f906ae 0x3324f7c14d009e 0x2dc0c149f18136 0x22ae45587b693e7)) (q (w 0x27d62aa81c109e9 0x1ac2442c0e31109 0x13d24fbc0f901fe 0x3f435849f989b2) (w 0x27f632c869893f7 0x228a4ffc0950051 0xd6c1bf860704e2 0x240c1bd4a01907e))) (q (q (w 0x281603b88b89407 0x11ca503c2970b19 0x4144fd46298c52 0x6540cb82f893f7) (w 0xdfc19188069413 0xcd43ff4a0b870a 0x283e2ba8606941b 0x2846303827d0305)) (q (w 0x133a509c1bb05d9 0x6ec1724a1588a6 0x15b43004a17860a 0x7f428c4a198bc6) (w 0x28762b986069437 0x133a3b8c5e10ee1 0xae43fd4a1f8c22 0x282e50582e49443)))) (q (q (q (w 0x522511c35f0305 0xa441b74a258116 0x28a62b08502944f 0x1812515c42d0995) (w 0x1742444a2d82ee 0xcd43e04a2f890a 0x28ce03b813c9463 0x270630089c10c09)) (q (w 0xbea51ac0e305b9 0xb142df4a378b6e 0x28ee1ab837a9473 0x28ba511c1231445) (w 0x42a2e5c5cb0baa 0x42e0a7814b0606 0xbaa51ec34502dd 0x1d409f4a3f8376))) (q (q (w 0x290e30684cc9483 0x3ec168846b01c1 0x9b42d64a458242 0x292612c855c948f) (w 0x1282525c4d909f1 0x293623484a18bde 0x157241ec3371079 0x11a45174a4f84ae)) (q (w 0x294e149858c94a3 0x33252ac33505b5 0x16ba52bc451013a 0x43417e4a598ae6) (w 0x2976092814a94b7 0x1dda52fc4690911 0xd341b54a618316 0x299621684ce94c7)))))) (q (q (q (q (q (w 0xbaa533c46b0fa1 0x29a62f081bb01f6 0xdb20e3c251038d 0x3bc3e44251866a) (w 0xf7c223883694d7 0x1f3417e48378c1a 0x3c00a86ba94db 0x2432537c78b0026)) (q (w 0x20e442b890d86ba 0x29c615a82a90472 0x29ce07d81030d75 0x121c24483c31385) (w 0x29c3f549c38bce 0x3fc35d47eb8786 0x2740b64a7581f2 0xd3c068881e94ef))) (q (q (w 0x207e17c859d05fa 0x29e60dd82cf05cd 0x11f23f8c29f0fe1 0x178c28b4a7b88be) (w 0xff424c83dc94fb 0x14762f1851c94ff 0x4d42634a818ada 0x18443be4a8387a6)) (q (w 0x3a40788626950b 0x4c00a86f2950f 0x592544c701001e 0x1f3417d41658646) (w 0xc7c11c47cd822e 0x8c3138a7e9517 0x2a3616d82dd0bf6 0x227a164c2c905b9)))) (q (q (q (w 0x5940be4a8f8bca 0x2a4e249814c9523 0x86254ac4710ebd 0x6d604381b5055a) (w 0x6ba54bc55909f5 0x188c32c811b1272 0x15f254cc66f0cd6 0x11f254dc27d0852)) (q (w 0x2a7608d82fd0096 0x2a7e0c9819714a9 0x141a04bc3ff012d 0xffe0cc81950762) (w 0x64c27483970e4d 0xa4c48c4aa18332 0x2a961cb84e89547 0x1c12553c1990326))) (q (q (w 0x4043824aa9868a 0x2a86550872c9557 0x1342556c5dd05d5 0x178c3024aaf88a6) (w 0x3c1d24ab18e5e 0x2ad61a68a089567 0x123a3f5c0810fd5 0x274a55bc5df0a22)) (q (w 0xe9255cc6eb022e 0x17542474abb880e 0xea455fc60b157b 0x2b0e2ea84889583) (w 0x6640cb845f0b7d 0x2b1e2558726958b 0x2892564c5510bf5 0x20c3554a25860a))))) (q (q (q (q (w 0x1aae18281490112 0x1ccc1ff860d1561 0xd3456285e91546 0xffe563872b1412) (w 0x1c7c35581590e09 0x4341a6817f07fe 0x65c0ca82fd1412 0xffe55c87271556)) (q (w 0x15842b685050e5d 0x2a8c399860d0c0e 0x2b02355c199032a 0x65428285070ac2) (w 0x2aca382c5e50332 0x6ec27c84f5080e 0x1c9c553872d0a46 0x17bc24783bf0e67))) (q (q (w 0x1cc42e185d30baa 0x6d41d24aa38bca 0xc9427a84070472 0x1cb42f081bb09f2) (w 0x5fc39384fd154e 0xf0c28585150306 0x6d6398848f0a22 0x171c2ec84690e65)) (q (w 0x15e40da85770e62 0x1cbc2f28aa30c16 0x1ca4355871f0e0a 0x155441c41b587fe) (w 0x170c0dd81df09ea 0x1c7a192c5210ba6 0x148428c832512ca 0x182c30385d301ee)))) (q (q (q (w 0x1ca42f283610ada 0xd340da872b07fe 0x65417e810d1412 0x263430240f7832e) (w 0x17941b080f70c2a 0xd340da83ff0e52 0xbf408686eb1412 0x7fa07bc197032a)) (q (w 0x141a0dac199032a 0x182c2ea848f0752 0x1ca42f28199036a 0x434504834d07fe) (w 0x6d60cb819505fa 0x3de0da80f70e5d 0x15841d485e5157d 0x1414283810d069a))) (q (q (w 0x65439782fd1412 0xffc3948199032e 0x6d6563872a8333 0x52c38f806303ed) (w 0x270c45b8103060a 0x6640c98195024a 0x3dc1ff87290922 0xdec39140f7836a)) (q (w 0xcf453c419581ee 0x6520ccc3010bc2 0x2ad407b87231552 0x1c8c0cc87f10602) (w 0xdea0cac73101ee 0x3dc39189190502 0x1d446c86ce836b 0x6d4086885512c6))))))) (q (q (q (q (q (q (w 0x3dc391873113a6 0x5220dac1950e3e 0x258c031810d1556 0x7fe0ca871f13a6) (w 0x7fc3758ab50369 0xc0c4b286ea836b 0x1c8c0ca871f036a 0xd5c45640f781ee)) (q (w 0x6564f688f910aa 0x1c8207bc0f71541 0xb6a0dac0f7153e 0x64c0cb8ac50bee) (w 0x64e39380f70e42 0x3de07b886d0e41 0xe920cbc18906e1 0x1a041a9403b8076))) (q (q (w 0x6d44e98a09023a 0x89c1118009000e 0x1e39380f70326 0x22c2004c40b1491) (w 0x4ac3f540f78c1a 0x6d62998a7e8327 0x20da0ffc30514d1 0x183c0ca422387d6)) (q (w 0x89e2f38ab6832b 0x1162192c5e3131d 0x7fa1ffc45b07be 0x68c3f941ff85a2) (w 0x128c25483dc88b3 0x128e03d881a88b7 0x2852288c1a905bd 0x44423e45158c1a)))) (q (q (q (w 0x1332340c3b108ce 0x214428246ab892a 0x1bae13182610d9f 0x1354382c3b10a05) (w 0x1c8608b813a8e3f 0x2aba391c7a91315 0xc143f447278922 0x1cae35384b88e53)) (q (w 0x151c272472d8cda 0x123a2a3c5b90726 0xbf2397c5e508d2 0x15aa398c119059a) (w 0x18c4079473384ce 0x2a4a3f4c0070c2e 0x104c1e947eb860a 0x6c240dc3ab1062))) (q (q (w 0xa2c2224831847a 0x19540d8428b851a 0x214608189e0906f 0x21b609080fb0299) (w 0x852456c11714d9 0x15e428e427784ee 0x24662bc860a91b3 0x2272412c8251165)) (q (w 0x22762f1851f0a7a 0x45c08c811b0fd1 0x259622684ce92c7 0x5bc13c82551515) (w 0x9560bf817d02da 0xbec17c80470239 0x13c02984869317 0x1efe16387be931b))))) (q (q (q (q (w 0x263e2278449001d 0x185a4e9c3f7098d 0x1c0054617800e 0x186e003861a8017) (w 0x189a40ec0071039 0x1c30e4627800e 0x188e00386228c3b 0x19c2337c0070cdd)) (q (w 0x1c3354671800e 0x188600386208cd7 0x1f5a333c0070ccd 0x1c31a47d7800e) (w 0x254e00389528c6b 0x8aa4abc00712ad 0x1c482422b800e 0x203e003880e920b))) (q (q (w 0xb2240fc007103d 0x1c54642c9800e 0x27b60038a8693c3 0x1f5a003c0071531) (w 0xe4c2724a09885e 0x19940ed4a158fae 0x188c33746658c46 0x6bc311865a9493)) (q (w 0x3c009872494d3 0xf7253cc7a1002a 0xd3c31a4a7f8c4e 0x1412543c36d06e2) (w 0xb7a545c2fd0b76 0x95c0b94a8d8346 0x26340a54a9984b2 0x1a942584a9f824e)))) (q (q (q (w 0xf1c2434aa18cd2 0x8c5344aa39386 0x115a534c2db05ba 0x2a9e20f83c70ada) (w 0x179c0f083c30a35 0x2aae06887e89553 0x2ac625a84b30d31 0x29fa559c4030995)) (q (w 0x72c45a4ab58722 0x2ade08b82fa916b 0xec27a4ab9858a 0x14fc29d83e509e6) (w 0x2b060e5851e8077 0x13aa562c0530789 0x148428c4ac78a8a 0xb9c1618ab69597))) (q (q (w 0x14f41048a1a956f 0x17c28b4a1b8a7e 0x14fc29e8acd8a32 0x2b46080871a959f) (w 0xbe2569c1d303f1 0x180256ac2c503a6 0x2b5e29e85410bca 0x2b4a56cc5c7091d)) (q (w 0x2b761408adb80f2 0x182a56fc0ef0275 0x181a570c53d0a82 0x2b961ad8ae38a7a) (w 0x22b2573c54d0fad 0xe41d24ae983a6 0x1e2a576c4fb15d7 0xfac53c8aef8956)))))) (q (q (q (q (q (w 0x1d7a1f7c3ef07ca 0x18441f74af18662 0x15044994ae395c6 0xd6c5714af38a7a) (w 0x2bd61d883ce95c7 0x1e2a57bc5e30c05 0x2bb41724af994f6 0x14fc29d83e50bc2)) (q (w 0x2bee2a2858a95db 0x2b3c0f24afd8f6a 0xbf42de886a959f 0x2b3e567851895ff) (w 0x2be2580c45f0f15 0x38c3af4af9821a 0x2c162f1860a9607 0x2b3a583c11908f5))) (q (q (w 0x178c11a853f0a7a 0x12642098a7e959f 0x11f41e780d107ee 0x117c1cb847308f2) (w 0x72c44e4b098a62 0x8dc11887311617 0xcd43864b0d8a7e 0x117c2398b0d0fd2)) (q (w 0x1ec039806b072e 0x124425587a08e1b 0x1d6c38d81010296 0x7940fa805b0346) (w 0x1e5c2f3851f0396 0x18c03d87010e1a 0x1db4140853f0a7a 0xafc56785210f52)))) (q (q (q (w 0x1d1c11a8ae30462 0x1c3458581f88e1b 0x1d1c140853f046e 0x168c4db470d8462) (w 0x8c415f870d0a1e 0x1e2c567823515c6 0x1ea43f384f48a1f 0x14fc29d8237046a)) (q (w 0x41407e86868e1b 0xdac19582e50e36 0x15042f1860b069a 0x2b8c3b682810a7a) (w 0x143c0fe820103c2 0x45c494886a959f 0x14f456788d09253 0xcd41b548d18a7e))) (q (q (w 0x2b8c3b68281159f 0x15041a68b049617 0x2c2c3ad4b058a7a 0x1e5a468cb0511a2) (w 0xe2438083c31252 0xea43dc80fd0202 0xcd43ad82e50e36 0x14fc29e8a1b0a3e)) (q (w 0xdac195820f0406 0x2c14140850f11a2 0x1d6a101cae30eda 0x17042e882e7066a) (w 0xdac19582030412 0x143c14088d1041e 0x80e571876d160a 0x143e19587290e35))))) (q (q (q (q (w 0x2c0410188c70f5d 0x239a394c5e50f2e 0x17943cb872905ee 0x80c3d785c10e1a) (w 0x140415d8afc8e53 0x45c0c282ff0dca 0xdac28787011252 0xa04386872906de)) (q (w 0x1e5c2e882030f5e 0x2b8c3b685c10bca 0x127426084b88a1f 0x11f423d85bf076e) (w 0xbf40ec861d08ce 0x199c353866b09aa 0xbdc40f47298a62 0x69c0d487290236))) (q (q (w 0xdc416d82dd069e 0x1674140853106d6 0x1db410187af058a 0x2b8c3b6833515c6) (w 0x13d40cd8a548e53 0x1d6c16287290f52 0x17042f287970a1e 0x2b8c3b6853f0a76)) (q (w 0x1ca60cd8aa48a1f 0x1ee61d68849079d 0x231e57183350ed9 0xdac468c34d15c1) (w 0x1db42878281118e 0xd3430548c795c6 0x298c2878ae09437 0x298e571876d0502)))) (q (q (q (w 0x1c363d485e10e19 0x2396472847705fd 0xedc25584a70971 0x1ebc2df82f508fa) (w 0x199c35385f70406 0x135429888e503ae 0xcbc19b82030f5e 0x1ebc3db8ae30eda)) (q (w 0x14f42a08a1b0406 0x6aa472cb010f16 0x23945314afd8046 0x231c3ad87970e1a) (w 0x91c2734a638a1e 0x4940a44b018486 0x2c3618281011617 0x15141cd81ab09cd))) (q (q (w 0x6240c28445128e 0x1c6c1fb8b0d0e02 0x19ac32c875b03d6 0x2c0429886670d46) (w 0x162c2c785650ac6 0x18343da832f0a8a 0x2c3438081890f42 0x1db414089b70e36)) (q (w 0x1ebc26a875b15c6 0xa04468836f0406 0x23441b58ae30eda 0x143c571876d0502) (w 0x298c463875b0e1a 0x2040c286e48737 0x3f408086870e02 0xcac46082e50e36))))))))) (q (q (q (q (q (q (q (q (w 0x81c468836b06de 0x231c3ad839b041a 0x2b8c3b682810a1e 0xe6e2f288d0841b) (w 0x2b8c3b6828106d6 0xcb419986708a1f 0x26de30d87ee918f 0x13d43cb88e70f51)) (q (w 0x14fc29d85c10bca 0x186c1d887ee94c7 0xbe42dd82cd0a0e 0x80c3d7834d05fe) (w 0x22ae1d888aa8fdf 0x1ec53187ef0c15 0x7e40cd806b00e6 0x14f42a081d303ea))) (q (q (w 0x80c3d787470502 0x46c45e420d841a 0x74c45547ef8776 0x22f60c4836e9157) (w 0xe92531c6590cd5 0x286c1b54b0d87ca 0x286e175832b0ba2 0x14f42a0803915da)) (q (w 0x13ec571876d0502 0x2bb629f853b0bc2 0x14f42a08a1b05c9 0x1784571876d0502) (w 0x13ec57683a49437 0x14ec1f28aed8bc2 0x4dc1e84b0f8a7e 0x1e5c1c783b10ebe)))) (q (q (q (w 0x182c2e085e509f6 0x14fc29d853d0a82 0x522588c2030f5e 0xec45818af995f2) (w 0x2c44380850f0f2e 0xcd41b8836b069a 0x83c2948b0f0eb6 0x168c15f82110412)) (q (w 0x1db414082350462 0x83410187af15c6 0x168e19a875e8a1f 0x13ea581cae30eda) (w 0x14ec2f08103161a 0x2c0c3ad4b0d8a7e 0xec457c80e3161a 0x2b5c3cb82030f5e))) (q (q (w 0x2c0c576875a961b 0x14fc29d83e501c6 0xdac1a68b1095db 0x286c3ad833506e2) (w 0x2b8c3b6828115da 0x8241078b0d0e02 0x846287820d0422 0x249250dc07b15a5)) (q (w 0x257417c4aed8a7a 0x80c3d7895d83a6 0x2b5c3cb83b115da 0x8443a382030f5e) (w 0x80c29542118a1e 0x2adc2e088e48407 0x1c6c17281010e02 0xdac19583350eb6))))) (q (q (q (q (w 0x2b8c3b68aed0502 0x834101820f0412 0x1ea42878ad70f2e 0x49424342038422) (w 0x84603d81fa841b 0x1e5a287c6710d85 0x2396248852b8762 0x11fa55bc5650fad)) (q (w 0x2a0e21e83b11506 0xdac38682930e8d 0x3bc47e4ae39166 0x49445b89c29607) (w 0x2c3e4c8861c961b 0xf4a588c059078d 0x14ac1e94b1380ee 0x10b4372807715ae))) (q (q (w 0x2c563078ae48a57 0x2412295c4530a55 0x24143354b1780e2 0x2c6e08781389633) (w 0x272627489c909c9 0xbe258ec2c705b5 0x2c543b64b1f8596 0x26143114b158f6a)) (q (w 0x2c8e32d81aa9643 0x1112592c6210d69 0x18343d046a18d42 0x13a2593c7b515de) (w 0x1b92594c1a5073e 0x6240c287a108a6 0xa44576836e9657 0x16b459584530dca)))) (q (q (q (w 0x2cb6101853b0a7a 0x129425684170d31 0x187459687a1098e 0x4fc02480d1004a) (w 0x261c03d83d5027a 0x16b4595842d0a62 0x2cae101853b0a7a 0x1d1c292852b0f5d)) (q (w 0x80c2d485ad1656 0xfbc3da853b0a7a 0xfbe3808b15164e 0xf5203ac0750321) (w 0x74430e452b80f6 0xa4c1b545a98cd6 0x2c9e08b87ba962b 0x178c3d783b110d5))) (q (q (w 0x17e41b54b2b88be 0x2cac305834d165b 0x2cbe380853d0a82 0x1db43088b2b0c01) (w 0x1c0429e8541165e 0xd34596876c9657 0x179456b8ae10c22 0x2b92570cb2b0f2e)) (q (w 0xa4c3b68ae58c22 0x2b861f7874715c2 0x23442f18ae90f5d 0x2344579879691a3) (w 0x2bdc3d748d1869a 0x1f34536834d03a6 0x29b608b853d0a82 0xbfc574c1d30f5d)))))) (q (q (q (q (q (w 0x2b86570878a9657 0x23463a388d10e01 0x184456b8a6d0f2d 0x129c0e687d694db) (w 0x14c4257807b03f2 0x2b842c7858b082a 0x1e2c380874707de 0x23441b5832f066e)) (q (w 0x1d1c3d08a6d0eda 0x29b43b682930e02 0xfbc3d087010e8e 0x19b4257878a91a3) (w 0x126429884b90d4e 0xfbc570858b0836 0x2caa468c7a111a2 0x1e5c1a685e3022e))) (q (q (w 0x184456b86070c02 0x1e8446882930eda 0x1d1c1f7853d0a82 0x129421d48d18e02) (w 0x4543134a6d898e 0x2bbc46841118222 0x2b861ad860a91a3 0x17ea595c7970bca)) (q (w 0x1e2a596c5ed0662 0x1e5a597c701164e 0x2b8a598cb2f0736 0x22cc3ad87a90a46) (w 0x1c041f788d10f82 0x1a1c071886495c7 0x1b942dc819308e6 0x23441cb8773128e)))) (q (q (q (w 0x148c386419387de 0x1c6c48d81930f52 0x2b8c19583350eb6 0xe5c4a3419391a2) (w 0x146429187a90e1b 0x16dc2d982f90396 0xfbc29f853d0326 0x5e4062419391a2)) (q (w 0xd401c803102da 0x1b942f084fb074a 0x6143d487e70e36 0x1f041b688b30eb6) (w 0x14ec1f28237046a 0xfbc46882030a7e 0x5ca432c78b0e02 0xf941d280350072))) (q (q (w 0x1c3626a870c95c7 0x1f9c599c5e109f5 0x1c6c571870d0f52 0x219419583350eb6) (w 0x1ebc468853f0a76 0x1db41f7878b0326 0x2b5c308823715e6 0xdaa432c5e5046a)) (q (w 0x2cd619b8ae3851e 0x1ea43ad81bb1665 0xe3c013839f109e 0x167440780ed08e6) (w 0x14c42db85b50bda 0x1c04468853f0a76 0x1ebc59a886590ca 0x18443b6878b0326))))) (q (q (q (q (w 0x1e844908ad70bca 0x1c04597879707de 0x6241284b2f9662 0x2cbe5778b2e9663) (w 0x45c022804315fd 0x2ce6298872c966f 0x2ce259dc499165d 0x117c4358417095e)) (q (w 0x2cee59d8701165e 0xb3406c831902ad 0xf7432486271242 0x2cee59d879682af) (w 0x224a59ec6670cc1 0x2ce43d784170836 0x22cc3f34b39960a 0x2cec3c547e78656))) (q (q (w 0x152c1fb85889677 0x179c0c9878a967f 0x21943c541938736 0x2cd449081930f5e) (w 0x1e841f787010736 0x184456b41939676 0x2cec3d081930eda 0xe6e59e81da8327)) (q (w 0xbaa432cb3f0fad 0x4e407182e90fce 0x1c0411b82350982 0x150430585d10b82) (w 0x2cbc30386150602 0x12f41f7857f0a7a 0x16223f3c8d10326 0x1a14336843b0a96)))) (q (q (q (w 0x99428083530cfe 0x16d42f682fd10d6 0x1ebc1b087e70b6e 0x182c30385e30c2a) (w 0x14c429e8541069a 0x12d41f784bd0afe 0x2cbc0c981170966 0x20f4432443b8e02)) (q (w 0x1ebc3b6850103ae 0xb2c0e5889d06b6 0xbec17f83a90fce 0x45c21d8929146e) (w 0x8dc11884b50966 0x64c597853f0a62 0x185221dc3ef0e02 0x1794300860b06b6))) (q (q (w 0x14f42a0843b0f2e 0xfbc0c984bd0afe 0x1d7c07289e08877 0xd8429883270456) (w 0x12f42bf86070c2a 0xbf40ec8265096a 0x17943cb8117058a 0xd3430585e30f5e)) (q (w 0x1d6c29e8541165e 0x64c1f787010876 0x19fc256866c8d0b 0x99434285ed06a6) (w 0x45c25a84b305fa 0x18543cb8361058a 0xd3430586070bca 0x15fc298853d0a82))))))) (q (q (q (q (q (q (w 0x1c040c984bd165e 0xfbe21d875b07de 0x2cc43b68ab91655 0x64c21d875b07de) (w 0x64e380853d0a82 0x263434343ef95a2 0x10ee0c9814f116e 0x1432342c0a502e5)) (q (w 0x1ed4372860d08a6 0x7e40f382930522 0x14ec11a806300a2 0x79e3a381cb0406) (w 0x1c343d485e10075 0x1ed43c587af0a5a 0xcc59987a88077 0x1b9405287bd0ee6))) (q (q (w 0x5bc0b981790196 0xdac305832b0e36 0xa4c01d8b050bc6 0x8c430684c90f6a) (w 0x14ec1f2853d0a82 0x1d1c3b682030a7e 0x2572052c193028e 0x178c3d782358762)) (q (w 0x14f42a08aed0c02 0x79c562851e8a1b 0x29401d81490bc6 0x14f43a3850d0c1a) (w 0x64c23a853f07d6 0x2282052c76d07de 0x1dcc1ea87b5085a 0x1a1c0ff87a9072e)))) (q (q (q (w 0x20c04580890dca 0x80c29d853d00c6 0x72c17f47018326 0xea43decb05113a) (w 0x434306847d0076 0x8c43a380a50a1a 0x1e2c22f853f046e 0x23943de87ae814b)) (q (w 0x52457c810d0752 0xfbc05283050e02 0x14fc11b82310f16 0x2272052c76d0326) (w 0x1434306803b158a 0x14fc1f582370462 0x1db40f3874708ea 0x79e56987ae8077))) (q (q (w 0xfbc0c9803b0295 0xbfc28f8ae88077 0x1504305834d118a 0x4343a3853f0a7a) (w 0x12bc2538b3887d7 0x178c3d781d305fe 0x1eec53d83a907d6 0xec3c5810d0e8e)) (q (w 0x1e2a01dc7a1014a 0xec18281510e02 0x1e840c980a507de 0x18443fd403b8eda) (w 0x64c101803b0606 0xa5c0c6403b8f42 0x18341b5836d0f6a 0x15043058601069a))))) (q (q (q (q (w 0x1e840c9812f0a7a 0xe9401a8172814b 0x239458487a909f6 0x2942e085e30f5e) (w 0x3c40cd861d0c9e 0x2a7416d80e301d2 0xcd438d82c50ebe 0x8dc118876d0696)) (q (w 0x1d6c29f853b07ca 0x1e843c5845f0076 0x8c63d08ae50326 0x1b9430684530b59) (w 0x14f414982910f6a 0x79a101c2030a76 0x5441b58063160a 0x64c3a383090406))) (q (q (w 0x1d6c3af80e30eda 0x8f4515858e83cf 0x17b44594237848a 0x14c411b8a690cd6) (w 0x290c3da423785b6 0x178c3d7859d046e 0x2a7430e864f014a 0xb6c011845f01d2)) (q (w 0xb140f381eb0ebe 0x8c43ad876d066a 0x8da01dc7a10076 0xbec12f80470c3a) (w 0xb6c011836b104e 0x29619a875f058a 0x1e84572803b0f15 0xbb401786868077)))) (q (q (q (w 0x1c6c0808a9f0296 0x1d1c101836b0656 0x1774235843b060a 0x124409287d30b8e) (w 0x1db4579834d0326 0xdaa0f3cad70c22 0x292101c3350406 0xcd4101875f01d2)) (q (w 0x2bcc1a681e70eb6 0x1e2c30687b50eda 0x64c2488ad70c22 0xee3d0803b0f2e) (w 0x1faa052c1010fd5 0x64e3dd8101021a 0x282201dcaef0075 0xd3c3eb41e7894a))) (q (q (w 0x8c6134858c8407 0x19aa11bc11b0c39 0x7b4413434b869e 0x7643f743e586d6) (w 0xfbe30a860687d7 0x9a4282443b869a 0x7b416d450d84ca 0x14c6162836b104e)) (q (w 0x14ee4c5800b0c79 0x163a29ec0890291 0x62c513453f848e 0x18f61e1851e8a83) (w 0x7e2343c0f10c39 0x104c2c646e58096 0x3f435947018836 0x6143bb471b820a)))))) (q (q (q (q (q (w 0x11e40248aaa8e8f 0x7ea3adc45f0f76 0x1dde00d876d834a 0x7ea3c5c7010e59) (w 0xeec23e4797804e 0x260a3d0c1110c4e 0xe5c239439d873a 0x1b923d7c45f0f53)) (q (w 0x444313847d00ce 0x1ed625383dc8dcb 0x153c2fd47bd8c4e 0xfdc4bf87bc8fa7) (w 0x3b420b8937072e 0xd9c0fc47e781ce 0x25640e8806705fe 0x117c43587af0fce))) (q (q (w 0xf723f7c1170f76 0x189c24c8865895e 0x1eec22f886b082e 0x1ebc07380ed022e) (w 0x21ac1d987ef0e8a 0x105c33448a188be 0x4e4088845a91a3 0x7da472c4c1096a)) (q (w 0x19c23e8a098096 0x19fc1a94a27822a 0x67c13083538cce 0x289c17f82cb03f2) (w 0x1f9c0e88a9d00ce 0x1eec22f886b0f5e 0x11c44bf419f822e 0x19fe45087af033e)))) (q (q (q (w 0xfe41cf8b3702ad 0x105c23987210932 0x45c3dd845f10d6 0x20e445f823882af) (w 0x23740eb866f0476 0xe0430382710ac2 0xb0c165835b0c22 0x12cc24e873f0b7e)) (q (w 0xeec1ce83dd0c46 0x105c3a284d50f42 0x45c3dd845f10d6 0xa0457d439d8076) (w 0x181c1c087490ac2 0xeee2f1861112a2 0xeec24ec4ab0e7d 0x1ef402582ff069a))) (q (q (w 0x1d0c22f886b082e 0x1c1c07680e7073a 0x45c3dd874502ae 0x1cdc3838345095e) (w 0x2b220abc8a10cfe 0x19a43eb86b50bda 0x17b42fd439d894e 0x19fe484831c8777)) (q (w 0x4ea3d0c5890f65 0x1caa3dec11700f6 0xf5c25c472b8c36 0x20c451343d787b2) (w 0xf6632e86e50c4e 0x39c1ec86ad0971 0x105c16a815701da 0x126422f811708fa))))) (q (q (q (q (w 0x14aa372c7bd164e 0x1ef423886e5097e 0x6244a246e5964e 0x228624c84b88fcf) (w 0x132c3cf4945882e 0x7dc41881f8944f 0x11f41e5813a9063 0x130400f813e9457)) (q (w 0x239622f847311ca 0x117c23981171455 0x5ee0ad817a958b 0x28ae22f8a2b08e5) (w 0x163a395c4170e55 0x1d143964ac9852e 0x12bc24c847d082e 0x1b9422f81170f76))) (q (q (w 0x114313845a95a3 0x1cdc5688189027a 0x2b1407380ed0e8a 0x1eec22f847d082e) (w 0x1f7222dc6e5022e 0x7143584ad1892a 0x2a7416182ed02b2 0x28f41ee8627007e)) (q (w 0x39c07687450932 0x1eec22f847d082e 0x38c3838345022e 0x55c3a085e1158a) (w 0x55e25786e508b6 0x1daa22dc5f905c1 0x1b9629985390896 0x10b42098a2707b9)))) (q (q (q (w 0x11dc0888987092a 0x1264515812f08ea 0x2c9c22f847307f2 0x25441a388f488ef) (w 0x1d643f7819e92a3 0x2514435419f81de 0x2c9c0cf83d90d5a 0x11dc073815701de)) (q (w 0x1bc390419f88be 0x4f20cfc19f01da 0x44403383d98982 0x12d455883dd0c3a) (w 0x239407380ed0966 0x55c2548b270eb2 0x13045354477833e 0x67e0cf8b2708ee))) (q (q (w 0x2b1223bc33505b9 0x55c0cf873501de 0x12a619b87d282af 0x126c2df82f51061) (w 0x188c1ee83f10cb6 0xf2c1d881190c4e 0x1241fc845f0756 0x117c23c87bb0732)) (q (w 0x1f4e0d881f48937 0x129c3eb832f0739 0x1fbe19783ba873b 0x23961cc83ab14fd) (w 0x1ebc22f849b08e5 0x251614989168937 0xbb40cd82f503ed 0x1c642fd81010656)))))))) (q (q (q (q (q (q (q (w 0xb0c2f085330f76 0x14e422f85370b7e 0x28ae3e18718944f 0x1d643d383cb144d) (w 0x55c3d7849b0dfe 0xf2e22f847908e6 0x7ea24dc01b12e9 0xf523d7c01b0046)) (q (w 0x289e2678975885a 0x16fa51ec6a107a9 0x1622535c5390a6e 0x18253fc4110832) (w 0x136453e4ac5814e 0x2da56bc5210ada 0x111c229844d0026 0x2b9601d84cf0306))) (q (q (w 0xec4574c69709ad 0xfe42fb85bf0756 0xa34142866a95db 0x12bc253869895df) (w 0x2be61988b1c95e7 0x2c1607881a10fe5 0x117c1628a6b15e5 0x46c582861d0756)) (q (w 0xc6c2df4b098232 0xf2c0ab875a8637 0x1eec22f84791612 0x17b414586708eb7) (w 0xf7433685bf0d46 0xfdc57984a70d36 0x943d783ab07aa 0xbd453581d3039a)))) (q (q (q (w 0x1d6c011801b03ee 0x1eec23c8b090796 0x192433f428b88be 0x129c3da85f90fae) (w 0x25f42d982410756 0x29ac1458b2912aa 0x7dc0e682f705ea 0x1d6c00d80230f5e)) (q (w 0x1eec23c8b090796 0xb92145c4ab08be 0xecc47243cb8606 0x11450446498722) (w 0x11c02081f68cff 0x71a33fc67f08fa 0x46423e40338066 0x1d6e2b68af6838f))) (q (q (w 0xfc428481ef07a5 0x11f402083d28f6b 0x2b2a4bec4170826 0x28262f184d90ada) (w 0x17ec2a8869b0d6d 0x189c3da46b78b7e 0x1cb408c84130836 0x17dc57685bf08fa)) (q (w 0x126416e84ab095e 0x29ac58284730fe6 0x1ed622f82c5153a 0xf3a565c1d30a11) (w 0x2bcc584c4170826 0x3a430e8a6b08e2 0x117c1628a9d0f6a 0x209a3dac28b160a))))) (q (q (q (q (w 0x19bc0e6882904c2 0x3a419883390c46 0x1ed40d187f305b6 0xb145828a6b153a) (w 0x1aac37c47b588be 0x20c4023847c8d57 0x196c414c3b300d6 0x25f6000897d0d2e)) (q (w 0x247a58ec52109e5 0x22041bf491f8232 0x186a595c03b0606 0x163a414c6571052) (w 0x25dc3034b2f8526 0x2b2c28385610b76 0x124c0a5450783a6 0x136458e4b338df2))) (q (q (w 0xd5e01d8356963b 0x20fa11cc03b0471 0xec42b483f8076 0x208601d882090af) (w 0x228a42ac03b10a9 0xec45748a38076 0x1f7e01d87de915f 0x23b2403c03b100d)) (q (w 0xec47d48ed8076 0x3e01d800e91f7 0x4a481c03b1205 0xec00a40138076) (w 0x23a601d88e8802b 0x26b2262c03b0989 0xec44049ad8076 0x225601d88949103)))) (q (q (q (w 0x27124dac03b1369 0xec0ca49c58076 0x273e01d89ce832b 0x282a501c03b1405) (w 0xec5004a0b8076 0x1fc601d87f09403 0x263a538c03b14e1 0xec12a498f8076)) (q (w 0x28ee01d8a3a84ab 0x6c201dc03b108d 0x105c3964847848a 0xecc23e4b3988fa) (w 0x18344e24b3b8236 0x178c2b6852108a6 0x1d9c3b486d50ede 0x2716181814888a7))) (q (q (w 0x2aba59ec84703e9 0x1c0c36584950c22 0xd6c3088980955f 0x2abc4e287570eba) (w 0x1cb2229cb3308a6 0xa2c4e2c499095e 0xf3a557c4ab03d6 0x105c2098b3388e2)) (q (w 0x2abe0f5828b155e 0x28aa488c5ed1221 0x1e9c3b582c30bc2 0x2abc37f875914d6) (w 0x7ac3da819f08be 0x220e44181489457 0x114c4888aef0b19 0x189c031807907e2)))))) (q (q (q (q (q (w 0x11d41cc881b0c3a 0x1c2c080847312fa 0x104c37887b50e96 0x464086841b1596) (w 0x1dac396841708fa 0x28ac25584af0932 0x117c0f5828b033e 0x28ae181888288a7)) (q (w 0xdfc05883430581 0x1ff40ca87fb112a 0x1c4c00b861106b6 0x28ac080810301f6) (w 0x105c209847d021a 0x12bc14584990e5a 0xc0c0f5845f0956 0x184450042c188a6))) (q (q (w 0x12ac160879f0e32 0x1aaa160c4530606 0x11d416086f90c22 0x12ac22981eb033e) (w 0x28ae00787388583 0x113c053815d02b2 0x43436987fd02fe 0x206c1ad847d00f2)) (q (w 0x117c396840f082e 0x1ed43ac87530516 0x1c2430884cf03d6 0x126425782c10ea6) (w 0x7ac14587b50956 0x17843e142c188a6 0x117c4b18b3888a7 0xa2c24c84ab0f6a)))) (q (q (q (w 0x16fa3e1c4af03d6 0xcbc2fb866b0d36 0x6343288634955f 0x2abc35b836d0bda) (w 0x11f435bc2f505ee 0xa4c0e9839d082e 0x126c14182890522 0x117c25787c30f5e)) (q (w 0xb040f5819f0516 0x1454342439d8956 0x1c640e081c512ca 0x1ecc19582ed0c1a) (w 0x25144a482c30bc2 0x1d6453587a70f3e 0x7ac3da845f073a 0xe7625580e30582))) (q (q (w 0x19ba342c0790319 0xdbc19b87c386a2 0x24440c68635150e 0x206c32684d700f2) (w 0x1ed44be88290c46 0x11f408c841b1596 0x12ac24c872d082e 0xb04145819f095e)) (q (w 0x1ada26bc45f03d6 0x7dc14182890522 0x135c013801f03f6 0x106c23e8acb14a6) (w 0x11cc39684170826 0x117c25784ab0932 0x67c145839d0582 0x2c451142c183d6))))) (q (q (q (q (w 0x7040e282390d5e 0x5bc0ad815905da 0xb0c2f0832b0202 0x29ac3d389490e32) (w 0x117c16086ff0eb2 0xb060f5819f0f6a 0xe760fc804108f9 0xa2a26bc6210cf1)) (q (w 0x256a35bc1eb0e5a 0x4041a282e50336 0x73c1ce48298e32 0x19a43108635082e) (w 0x3cc3f486310c6e 0x1c0c30686aa839f 0x1aae1cb82c0873b 0x12bc22f81191671))) (q (q (w 0x7ac14584990956 0x1ade25786b692b7 0x194405ec18f0179 0xa720c7c66f12a6) (w 0x190c33b864b017a 0x63c18e89090c8e 0x104c20e847d05ee 0x126c0e686b7082e)) (q (w 0x1fa400d80210eee 0x153c2a285f90b76 0x13ac274867f0bea 0x1264255819f0f6a) (w 0x11cc4ad81eb0516 0x2f6160845f0d56 0x3cc23e88d10c61 0x11cc05e802312c6)))) (q (q (q (w 0x117c24c895b0d56 0x7ac0cf87b50516 0xc0c41440bd895e 0x2f437f87590ed6) (w 0xb040f587b5033e 0x19144918666817b 0xbdc1b6818d0c9a 0xa4435b841708fa)) (q (w 0x1fa43bb849b0506 0x1ed4274867f0b76 0x126425580bd033e 0x11cc4ad81eb0516) (w 0x153c2fa845f0d56 0x73a0c7c5f90582 0x63c011867b0596 0x12bc3da819f0a9e))) (q (q (w 0x7ac1458499017a 0x117c355847312b6 0xcdc0e7418f8582 0x63c33e8955065e) (w 0x12644ad86ab08e6 0x1ed4145819f08be 0x2f416084af03d6 0x63e1cb897e817b)) (q (w 0x1bb205ec2c1017a 0xdfa0abc0bd02ae 0xcf43f8419f90aa 0xd6c308838306fe) (w 0x1f9437886f9039f 0x184430787a28517 0xb061628a9c853b 0x126439684131281))))))) (q (q (q (q (q (q (w 0xd0c1ab441d8a8a 0xdfa321c383070a 0xaac42a867786ae 0x28aa321c643053e) (w 0x162a33fc0150026 0xa04107820513b6 0xe141558356840b 0x1941e946ab86fe)) (q (w 0x174427e860a80cb 0x5fc0c083290246 0xaac3f8883902b6 0xc1c1bd829f056e) (w 0x1aac308871306b6 0x43444146b7860e 0x155427b477788fa 0xdea3dac527036e))) (q (q (w 0x16323f4c3570fe2 0x5435848298502 0x1fc41c14883801e 0xd7c50748d186ae) (w 0x2cc54881829213 0x17043f649238246 0x250604c803c8fdb 0x206a4a9c5b705b5)) (q (w 0x256e0a4895580c6 0xdaa4bec5231495 0x283e16d8a69047a 0x288e19683330cdd) (w 0x28ae37c80ef0ea5 0x60a525c4d509d1 0x178c1ae86071536 0x2842548c8fb0472)))) (q (q (q (w 0x3bc3ae4a1186be 0xd7c48c4a9d8e06 0xd7411c49198bc6 0xa5c03e4aaf86be) (w 0x2cfe05e87011036 0x2a425a0c5610c0d 0x117c4354a919422 0x1264584872c9687)) (q (w 0x1bf25a2c471095e 0x13ec29184d313d2 0x150c2f081bb09ee 0xe7420e85890df6) (w 0x11cc1c7886b0df2 0x105c209841b168a 0x126422f84750e5a 0xe7625584af02ae))) (q (q (w 0x1dda4e2c4ab1389 0x2f431f845f0202 0x1c4c0e7870a8eef 0x2f431f87770e0e) (w 0x1fae3f5873e8eef 0x2594009800f0d61 0x18ac59f87490c1a 0x2ccc40483990c36)) (q (w 0x2f412a815902ba 0x434209840f025e 0x105c53d81190236 0x2ccc182895a9667) (w 0x2f423a81010fd6 0x104c3bb8a7b021a 0x167c27b47eb882e 0x183429384cf043a))))) (q (q (q (q (w 0x18ac0dd8b3f0e3a 0xe641cb861b0e2a 0x202400b838f0106 0x256c07180fb0206) (w 0x1fac3838713060a 0x29ec086811b0232 0x105c09780bd0eee 0xe641e7459f8826)) (q (w 0x12ac2cf89c48eef 0xcbc1b6439d873a 0x17840dd897c8b3f 0x25f61c7882d0fd7) (w 0x29ee396841714f5 0x2712599c65915e5 0x1bbc5a2cb43082e 0xd1c4684b47873a))) (q (q (w 0xcfe30886ab067e 0x12bc255849914f5 0x5244aa872c91a3 0x12bc24c88d1021a) (w 0x48c39c49558956 0x29ee38480ff01f2 0x23ec00985cf10b9 0x18343da89651422)) (q (w 0x18ac2078b3f0eba 0xe6408c861b0e5a 0xfc53d884511a2 0x3fc2398739071e) (w 0x1d2c4aa80e301f2 0x1cd424c845f067e 0x1c24257812f017a 0xe742558753168e)))) (q (q (q (w 0x117c0868b388b9f 0x255625584af0932 0x18343da8a110471 0x186c3158b3f0eba) (w 0x56c1c7801f108a 0x1cb412a881b1612 0x117c4688b3b0232 0x12bc09787350932)) (q (w 0x18fc25587530e12 0x2d1c2e78955017a 0x20540be47b5873a 0x81414b86d3014e) (w 0x107420d87010eaa 0xe3c306875d0e5a 0x5042398739099a 0x38c07c80ff028a))) (q (q (w 0x173c31f89550f6a 0x12ac25787530e12 0xe7439a849908be 0x1be20a0cb47017a) (w 0x1c920a2c4ab168a 0x1c92102c0f901fe 0x5640b480b10a7a 0xd6c0bf81831146)) (q (w 0x105c23e86b7021a 0x1cfc22f8307138a 0x12ac3898145017a 0xa8c1578238828b) (w 0xcd454a8b08873b 0x12ac0a28765138a 0x27b423941458282 0x1cb425c83f90d5a)))))) (q (q (q (q (w 0x19540d7441d8932 0xf3c022841c8a7b 0x14f220ecb0907aa 0x2a543f986170672) (w 0x107423883970732 0x12bc24c872d0826 0x1cb420b847d0232 0xb0425e8499017a)) (q (w 0x5140a084af08be 0x51621286008283 0x1bba20ec1410f75 0x2f40ab8b270516) (w 0x67a0abc4ab0282 0x1844086835b1422 0x1cfc39b87350f76 0x1c4a0cfc0bd0c7e))) (q (q (w 0x64e23a81cf0326 0x6404181590d81 0x1c2c4b1814904aa 0x1da44be847301c6) (w 0x43422f84790762 0x11f60ac82548517 0x18fc0c9828b0839 0x12ac0ab819f017a)) (q (w 0xcfc38441938282 0x67c0c9874b0ea6 0x50405e81570c7e 0x239423941578956) (w 0x67e14b86ca8327 0x6c24a89750995 0x129c0c984711556 0x46c08c8475095e)))) (q (q (q (w 0x12ac59386f90f76 0xa2e0a0845f08f2 0x11d439f80a50e25 0x1b442208748814b) (w 0x1ac4267807f0c1a 0x19241ea8019085a 0x5640318af30c3a 0x40412a814912b6)) (q (w 0x107625380bd0e0e 0x173e086847d0d89 0x173c31fc60d144d 0x524041808900c6) (w 0x18fc38e45cf821a 0x4340a480630b9e 0x1b7c0ff86d68b9f 0x22e4041808b0112))) (q (w 0x2aac01185cf158e 0x18c024812f08e2 0x117c0c9810d0292 0x46425384af0092) (w 0xb9f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,17614299400529598587940015374877212676),(4,16108069005),(5,220453289377796),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,85771705958532),(21,936845489248256133),(25,98967322140813),(29,1040433780048076967),(43,113260906021007),(50,43985162870791),(58,87046201075368371167633417),(75,1207024626471903236),(82,67706524308907129444163624),(94,5839167529),(123,132506252411087),(131,85772108734599),(133,534848433398153968827640119428),(136,1842020078028251140),(160,58280492326997),(162,1153058960070795463),(171,477429394961858612),(176,137453651599507),(178,981889732597473426),(189,855786744074911886),(199,7181475925),(201,17614096576441723501244918197792161798),(202,132504104665269),(203,436884902009765913),(204,1031430430090764457),(207,5608458778880814489624),(213,10773132750418941878276),(214,10773348927599370633253),(215,10773348923201055662084),(216,10773348927599370608644),(218,224307687710798),(227,47834259308563),(231,1013416031379955881),(237,10847144907794660253702),(243,32040113252971327934283820),(255,1031423831812808851),(257,262470492037476332243771572268),(258,8264848494286016135264),(262,118761685827737),(264,26391030824985),(265,463924644199129120),(273,1085495068847775951),(275,619043772936270746787901751446),(277,3910998008641286946860),(280,508950742586228783),(282,56630687809577),(283,1787976882365546500),(284,12483674284),(296,35738289086496),(298,86321998774420),(315,72240106916522971331068040),(325,684605423315755060),(334,141300197097568),(352,47834259169287),(356,262461424171356899302904479748),(370,846777897163456660),(375,828761848849604741),(397,441397847687389234),(400,864795044384964763),(402,1126026915469590718),(403,67077793030189),(413,8412530502476195242009),(415,1013416031379857565),(421,14610298723676822290476),(425,3910998008641085620268),(427,12953575596),(451,108311694327940),(452,109411205955716),(453,116008275722372),(454,124804368744580),(461,262474118076930293647676858374),(462,132503634845865),(466,13691822212),(467,15302434948),(477,7248248891),(482,117661570228358),(483,126457663250566),(485,7121289988698641997972),(491,192420978090061),(492,436901392335159304),(494,1837526928123871308),(496,112709740839044),(498,2398355985748044619813),(499,113809252466820),(501,6912925703),(502,120406322233476),(503,1080994767486582974),(504,224307217989731),(511,131956429430928),(526,2509084312733940142434003105127384569084002310),(538,135255903985854),(541,1080994767486582847),(549,67077457584181),(553,8449478080004806123673),(556,55528894308372),(557,59926940778516),(566,8560158544446727987336),(571,35737685082132),(574,86321730322579),(579,118761685827734),(582,126456656355462),(589,22542538678277),(590,123156577296424),(592,14698561690),(593,83572547723273),(596,67076987822125),(605,3911137635074820390988),(610,135256105033900),(619,32038895677780574549164076),(621,15436906723),(635,1062977070777794724),(638,131401304367238),(643,140744401141801),(646,56631426015279),(647,1652879341253935148),(648,454892702778163205),(649,56631627604047),(650,16175079569),(654,1071984270166769830),(661,43985028849689),(664,292768064666509353),(669,25994192743172843956649988),(670,14315123785353289572356),(671,508950742452011053),(672,436884902143926289),(675,62129185644621),(680,13429734148748914294828),(685,131957302001836),(686,131957301805228),(687,130307430383788),(692,1648379043718479918),(693,1648378493358686254),(702,1080995317645164718),(715,131407076188294),(718,56629211316271),(719,35738289135648),(720,53332622442513),(721,4362510356),(722,56628204453895),(724,262460819450183666109136388100),(741,138003206561927),(743,2509084312733960424843002293888001201748213783),(771,17181819070),(772,68915708522567426263720084),(779,213856219611140),(780,104464141959315),(781,216055242866692),(782,218254266122244),(783,104466155282582),(784,1751958533056086060),(785,222652312633348),(786,3318039),(787,224851335888900),(788,486444290798026772),(791,3318029),(793,3252501),(794,14905446628855839596585),(795,3318037),(797,3252503),(798,74357719596934553157288071),(800,3350807),(801,1153027619828441257),(802,3219739),(804,32039855025580842439712786),(808,3318049),(809,3350817),(811,3219749),(812,3252517),(814,3350821),(815,3186983),(817,3252519),(818,30829305680793252013326340),(819,1769972931565568044),(820,1751958535203831884),(821,1783483730447679532),(822,1769972933713313868),(823,1819512527466643500),(824,1842030525603495980),(827,1153027620096901292),(828,14314961665113761153068),(829,490947890223923237),(830,59380406452284),(831,981897982156111924),(832,56630687506451),(833,62129789739056),(834,10625756954563132456969),(835,14647097629632178044934),(837,3252549),(838,3318085),(840,3252551),(842,1806001730732277836),(843,1824016129241759820),(844,1783483732595425356),(845,218259904036963),(846,486444288650321940),(847,3187055),(848,277330608876325199904686833680),(852,3318111),(853,1153027620096901289),(855,80273342496875),(856,756685010740740136),(857,1026900988382969956),(860,277331515939669833294834925612),(861,80273342496852),(864,864771401797632064),(866,1080944183911415920),(867,963850593599782998),(868,1035908187637710950),(871,60480052248614),(875,657604719426961424),(882,12885778485),(885,56628137549862),(889,684627416702812184),(896,62128782958640),(898,60480052543575),(902,62129320009813),(909,8412530535465772695652),(911,60480052568151),(912,47830433693704),(913,1026940575633997924),(914,1008886589873487968),(915,9445818456958974501009),(916,90716488089685),(917,29017724957488105341894660),(918,3911142141423495266380),(919,120410953269398),(920,5838782483),(921,1648378493358686247),(924,810728206269186100),(931,508942496181723153),(934,77380144857964065217847501),(941,1153058959735447742),(943,4026966036),(950,454889953395015685),(952,8449437547607555735699),(953,62129185497105),(954,1035926876180766772),(955,46734613463045),(956,508929300297359377),(957,1153059506068365489),(958,140751918342328),(959,454896551270432809),(965,34156065546254697680699440),(971,310774765319159813),(976,1080924390957080656),(980,55531042127892),(983,26391030702085),(987,56631157776466),(988,56631426146372),(989,51682885672982),(990,47831507476500),(991,382838957635182617),(992,46733271146521),(993,14905446628856175214636),(994,118761685926086),(995,56629546762262),(996,47830903496724),(997,17181819091),(998,51682885484569),(999,4161183766),(1000,118761685926038),(1001,722987208006830026910370938884),(1002,84122774044756),(1003,32039854985043497118449708),(1004,60480052568134),(1005,16510730427),(1006,15101264065),(1007,140753663484076),(1008,140754267586753),(1009,55531041751060),(1010,833265441161150488),(1011,436884900734509078),(1012,7121289991448763400361),(1013,1040457421158785193),(1014,1112492474403037332),(1015,7248289851),(1016,106115355779241),(1017,3557064724),(1018,9002857885867424587923),(1019,77380144655278989490192553),(1020,6936804533563641110676),(1021,140750441873584),(1022,12953239694),(1023,508962287257034793),(1024,105007722922016),(1025,7896039713597162946600),(1026,84122639433780),(1027,105015844151461),(1028,47834460618772),(1029,46733808001044),(1030,84122774044758),(1031,2150190451166439119284305637031940),(1032,869298094524981415),(1033,508942496047562769),(1035,74357940935341591244529842),(1036,1652879343401680972),(1038,32039670540121858879045636),(1039,2150190453282059294599408634609668),(1040,73753330478608783041462468),(1041,4026966052),(1042,508966138299252772),(1043,4161183782),(1044,97314363261008),(1045,54431530385428),(1046,1026926273861558336),(1047,1153027620231053373),(1048,88255274414892394825711620),(1049,633898146676441616215547707565),(1050,9445818464106941382829),(1051,14315123789751604518916),(1052,16845750444),(1053,35737685065760),(1054,67077793128493),(1055,1153027619828400285),(1056,184665178586136593),(1057,38487470710809),(1058,1026919676791791668),(1059,10773389486384832880644),(1060,56631426162767),(1061,62128917102600),(1062,508960088904769561),(1063,46732801245209),(1064,7969822201690033627269),(1065,53331616120840),(1066,106115557138606),(1067,103915996954781),(1068,864795044452089920),(1069,55531042111558),(1070,14698561693),(1071,73753035317191154129543332),(1072,756695457309204614),(1073,382835108740366361),(1074,1837526928123928654),(1075,92368640614409),(1076,927826195701170310),(1077,47834259308569),(1078,7969961814929628668051),(1079,7895855029175781105673),(1080,17593863831559),(1081,12818104342),(1082,3557081110),(1083,75318694191126),(1084,47833453740054),(1085,238708374114467845),(1086,7674638263315883761806),(1087,9002857885867424759941),(1088,8301904132913090699412),(1089,8043708269822064246824),(1090,828746454142197769),(1091,292766963879641105),(1092,123709555335367),(1093,62128917086216),(1094,9445818464106941358256),(1095,26391030841369),(1096,60480052420678),(1097,495452589698629654),(1098,1153027619828441233),(1099,62127104729096),(1100,936845491261546632),(1101,846771848238760081),(1102,8523413684433733386406),(1103,1108005919353659590),(1104,192420978090062),(1105,106115557081245),(1106,8412580035474758303764),(1107,846777897162416149),(1108,846771848775704724),(1109,56631157776425),(1110,51682885287961),(1111,1153054008711545016),(1112,1153054010859258063),(1113,67077793423420),(1114,9076870067985173766183),(1115,972878684850667653),(1116,62126970511368),(1117,62126970707985),(1118,436884902143983641),(1119,9224227824150620029085),(1120,846777897163235461),(1121,9224480049370058178727),(1122,105014636109975),(1123,15089914069593136472110),(1124,9076843046387410083975),(1125,609139043659283615057878253734),(1126,1022420481855627428),(1127,1022418282630906004),(1129,43985028849681),(1130,62129655119889),(1131,60480052453414),(1132,1044962120431952038),(1133,8449437547608159715461),(1134,60480052568102),(1135,137455463809135),(1136,1080943079768596521),(1137,846767450192248965),(1139,56631627538470),(1140,1108018015457779889),(1141,1080943081043664937),(1142,1153027619828400300),(1143,12885696576),(1144,9076870068535266418886),(1145,8855301925678172479529),(1146,1153056760711856300),(1147,140754267586623),(1148,9445818439364708311213),(1149,140753998561452),(1150,382843355748802580),(1151,131399223705648),(1152,91812442480676),(1153,106115355779217),(1154,218254736023556),(1155,60480052543529),(1156,17181843631),(1157,60480052568105),(1158,1126003273486475421),(1159,283753167555133465),(1160,6577340475),(1161,140750441906352),(1162,508942496047636512),(1163,7584178224),(1164,16779108527),(1165,118209647976595),(1166,279250666902462485),(1167,5838979091),(1168,4160954387),(1169,8043712747032406016135),(1170,17181818943),(1171,9224480026824297545776),(1172,47833453936665),(1173,104463672156295),(1174,56631426072617),(1175,981897982156210240),(1176,4169419068205819101221),(1177,137454927143102),(1178,7674638254518985359493),(1179,454910296977645593),(1180,27490542338055),(1181,130299712094288),(1182,6494033123002691993736),(1183,6494033123002691944583),(1184,59243416400319521383055493),(1185,14362091606),(1186,62129588150313),(1187,62129185767492),(1188,876604),(1189,58035376132517817715196052),(1190,549493036313624597),(1191,132504104698032),(1192,9445840983751728283805),(1193,67623992074276),(1195,3099287203109908037636),(1196,22542136057863),(1198,56629546958889),(1199,3288719382),(1200,118211594469526),(1202,140753663434957),(1203,118761685434439),(1204,33539064479766),(1205,56631425687559),(1206,3800484178484821090336),(1207,382828510462550021),(1208,508962287794004021),(1209,22542136057876),(1210,14026309640),(1211,12818202662),(1212,9445818460808339390640),(1213,59380540940356),(1215,7181475908),(1216,140753663484094),(1217,55531914502212),(1218,56631627014151),(1219,43985163067417),(1220,55529901105188),(1221,10256777048638680662034),(1222,118761685328007),(1223,1013429776952729733),(1224,454889953395154949),(1225,1278049),(1226,1085481321462112396),(1227,8781690628811129479310),(1228,981902380337037398),(1229,132504104698001),(1230,17181819073),(1231,55530034888709),(1232,56627600588808),(1233,56631627472937),(1234,1108003719121911955),(1235,13221019656),(1236,9445840982105078423750),(1237,1153056760711733420),(1238,9445840983751459774621),(1239,110620881945344067928195118),(1240,62129185620016),(1241,1126035160666005694),(1242,132504104681649),(1243,3172948079714691497988),(1244,9261364504478491115668),(1245,1108003719926571031),(1246,35737349496864),(1247,74357498236005667501834374),(1248,9445859000902171279566),(1249,1040450275608019076),(1251,792713258406576263),(1252,88255311515560969450618884),(1253,11275083816),(1254,292768063793922070),(1255,132506654875825),(1256,13355319364),(1257,53332622811168),(1258,55531042029576),(1259,1108009217821393049),(1260,1765472634030112814),(1261,1044961020786016365),(1262,8892375604549394137252),(1263,62128917299232),(1264,2474716443648698470507902916509702),(1265,508966138030718993),(1266,50780529785106249844572200),(1267,972878684850626695),(1268,62129319985231),(1269,8855513613009849483408),(1270,1842018980395655174),(1271,972878684850651271),(1272,7674638263315883761800),(1273,7600914337965114785926),(1274,73753367372096930460377261),(1275,6198813158030546354216),(1276,9003074085041173471396),(1277,6678478045741919027240),(1278,1319612970976264268),(1279,5435873961217981460487413197504517),(1280,140750441873565),(1281,7121298999747664085137),(1282,62126970576913),(1283,508967236401635345),(1284,132506655170726),(1285,77378373745326616231501972),(1286,508962287592579113),(1287,2028401911310838193864330094723078),(1288,17181302934),(1289,73752924452054386326446228),(1290,2190762711011701818879266796191788),(1291,8449455562006065258644),(1292,140754267545831),(1293,56628070391833),(1294,140753663287486),(1295,15101198529),(1296,1153054008711512233),(1297,14905446628856040955950),(1298,6678482547142590365841),(1300,131398552535110),(1301,8264952076524132671509),(1302,1153058960070369431),(1303,1108004270019068039),(1304,46733606690841),(1305,17593863946257),(1306,81917643235378),(1307,8254898198),(1308,67076786634805),(1309,869298094524989612),(1310,2271892347914856024107295610896392),(1311,73752924434039987816964244),(1312,184665178586120209),(1313,16175079640),(1314,968373436022988947),(1315,77380144857966262831538351),(1316,32038674249289996760563716),(1317,56631627382820),(1318,14698602650),(1319,131957301805245),(1320,1108005919353659527),(1321,508967236401635369),(1322,35737685082148),(1323,8892253978219175354504),(1324,9445818460806795878576),(1325,10133848102),(1326,972895727280881800),(1327,1108005919353659542),(1328,508960088569397265),(1329,1319612968828518444),(1330,17181712465),(1331,118761685434515),(1332,247606143699950350403966746630),(1333,7181320242),(1334,15053052129185513586720),(1335,119860593524820),(1336,1085467027878158481),(1337,815235655193903188),(1338,707149264137011284),(1339,923324245609709713),(1340,1008926177124515936),(1342,1071984270166999238),(1343,62129655373895),(1344,1085495069048881318),(1345,4169428084752600719385),(1346,123709488111800),(1347,14905446628855973748768),(1348,981897982155882520),(1349,60480052051990),(1350,454892702778335252),(1351,120411020517574),(1352,140753595891862),(1353,8265105216507475050644),(1355,73752924623204367514050724),(1356,130303739011220),(1357,131957436235919),(1358,8855247886883912065045),(1359,972895727280881799),(1360,3911142138674313543756),(1361,7969961827022176043140),(1362,55531914567716),(1363,8818485031718827982982),(1364,8560329705974398263431),(1365,1918569482702643314692),(1366,9002961468658854166676),(1367,1564844),(1368,14610298741271156154444),(1369,130307229155533),(1370,262470492295739758670963064836),(1371,2292187139941694766760776815820844),(1372,47832916992025),(1373,15906414724),(1374,1130538760830238870),(1375,9076870059187202670742),(1376,9076870067985174806567),(1377,1130538760897486998),(1378,7305658333200229924999),(1379,62129185521700),(1380,508966136890007569),(1381,60480052314153),(1382,9076870068535266394247),(1383,35738289086512),(1384,123709421002904),(1385,56628070391816),(1386,56629010014249),(1387,132506655170758),(1388,1108020212937572502),(1389,56628070391825),(1390,97313691607057),(1391,382835107062530056),(1392,137455464202433),(1393,508942496182009901),(1394,77380144799409570862973078),(1395,279807396018195551251155337262),(1396,32040297805993104481304652),(1397,13691822229),(1398,2150183033198975185125577092210738),(1399,14610330271413866733609),(1400,3959857172),(1401,217710416535630),(1402,56630687957060),(1403,1153058959534121150),(1404,3959857188),(1405,62129789771824),(1406,10773132750418941878293),(1407,391851653038546966),(1408,55531914371117),(1409,382843355748802585),(1410,46732801286149),(1411,51682885648403),(1412,6375989316),(1413,968375085223280776),(1414,1040450275608297625),(1415,119989614055250158699036678),(1416,126457663250575),(1417,43985162936337),(1418,508942496182009897),(1419,218254736023561),(1420,32038674249289997230465028),(1421,17593863929875),(1422,9003096605238333579460),(1423,4161232934),(1424,14942326625993236824068),(1425,14905203422929881440260),(1426,1643872141999194156),(1427,51682885672985),(1428,454917444138770437),(1429,77379554359467530802897044),(1430,7248240693),(1431,508966136890007593),(1432,436884902144024601),(1433,161085567705166),(1434,62126769553453),(1435,47830433603591),(1437,5839142919),(1438,722989929860829607499663720452),(1440,17181425775),(1441,47834460635161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080911,get4 s2080911 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080911 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173c0c9c0e30325 0x124086845f083a 0x107608c84a7095e 0x32c0c182811001) (w 0x22e40c686d1014e 0x133c0a3860d0e92 0x1ac41ea842d0996 0x187432980190036)) (q (w 0x192457983dd1012 0x40412a81590756 0x46420e83050e0e 0x43409780bd014a) (w 0x1eec22f84790092 0x1d72052c4a7095e 0x29c30686d31172 0x7842168061099e))) (q (q (w 0x6c39c83d50106 0x2bcc404861d0032 0x1dd40ac83ab0c92 0x1cd425383a904aa) (w 0x4640c98709017a 0x12bc25380a50ea6 0x1eec08684790092 0x5040ab828b08be)) (q (w 0x138457640a58956 0x11e42fb84a70b7e 0x51e3f982dd08e6 0x55e19981a705b5) (w 0x2bca0c9c441140d 0xb0430e84790756 0x3c4074814108be 0xb140a34255814a)))) (q (q (q (w 0x954052814108be 0x5060098882814b 0x51e1a8828706dd 0x247c12ac26503b5) (w 0x56c3f4428b8e62 0x48c0a4441d82de 0x47c23e45cf8106 0x774041821488fb)) (q (w 0x19261cc8ab48c7f 0x1ab607380ed0c4d 0x133a35bc24505b5 0x90c0d74775888e) (w 0x1eee1fb83ce8f6b 0x1eb41cb87eb0f4d 0x1d1429b85350e0a 0x1fa61c780bd014a))) (q (q (w 0x11cc3d380e3147d 0x17843d3480192fe 0xb0c3f4897f1002 0x14dc29c87e98b7e) (w 0x1d6422f80bd0e8a 0x17845094801814a 0x38c238897f0f4e 0x2cdc00f872a9013)) (q (w 0x12ac40484730276 0xf6c29985fb0656 0xc1437f8b43022e 0xb0c05e87450eb2) (w 0x14e440085bf059a 0xf6e052853708be 0x14dc29c845f0fd1 0xf6c59386ff060a))))) (q (q (q (q (w 0x2f405287450eb2 0x14e422f8a38817b 0x29605e80a50a6e 0x2f627b80090079) (w 0x10721edc09f02d5 0x146220ec3450ff2 0x20e4486445f8ae2 0x20449f45398472)) (q (w 0x40442b82e48ae3 0x13d401c8aba8e57 0x6cc11c47e989f2 0x215c17482e5059e) (w 0x15c615685708ff3 0x162a400c54b15cd 0x182a20ac58f082a 0xe9441048098af6))) (q (q (w 0x206e4d588fa902b 0x4ea441c42d13a1 0x18c09d48d180d2 0x24362b0851c91cb) (w 0x24fe0c18a9b0c15 0x1f5a4aac02711f9 0x258e257895b894e 0x8aa270c4e108e5)) (q (w 0x15424bec2fd04ca 0x194433749ab964a 0x187e1ae861e938b 0x1f02409c1851025) (w 0x228c1c24a078656 0x289e0ec8a489427 0x1632486c3a91219 0xccc0d74a3f8886)))) (q (q (q (w 0x8e253dc2dd05be 0x18aa54ac2ad0542 0x10b41e74ab58cae 0x2b9e1e2851e9577) (w 0x1f0a4f1c29713c5 0x10fc1e947c3869e 0x2bb614081fa887f 0x140a592c41f099d)) (q (w 0x61c4204b278b76 0x2ce648183809083 0x26d259fc1871481 0x146a5a1c381117e) (w 0x15e428c4b4580b6 0x213c3da87c0968f 0x8e401d8b468f6b 0xaa444c403b8bc6))) (q (q (w 0x24360e5890c9133 0x1be24fcc52113f1 0x9bc15f4b47826a 0x131a137c0cd018e) (w 0x188c5114437886e 0x2d2e033813c9693 0x288a5a6c3c908e5 0x158c55b4b4f850e)) (q (w 0x2d460ce82da956f 0x2b9a5a9c06b03f1 0x9f605a80b104fa 0x1f82393c60d0e4d) (w 0x215c29c47e18c22 0x73e18081ce8a73 0x2caa321c3010c85 0x444914ae78c22)))))) (q (q (q (q (q (w 0x1076180841c9247 0x2ada400c5331001 0x9d413e4ab78a6a 0x1bae0eb86ea84fb) (w 0xa2a4a8c35b12a1 0x1244586428b800a 0x248e1f48922961b 0x254207cc0f908f9)) (q (w 0x1dc09f447d8c1e 0x143c2b54951830a 0x2cae32484728a1f 0xb7a5aac15d02fd) (w 0x6243744b578342 0x20261af880896b3 0x19c25adc0850295 0xe925aec28f050e))) (q (q (w 0x20cc01d4b5f8802 0x4043fc403b873a 0x8841968a688ff3 0x2d8e34687c296c3) (w 0xdba5b2c4490995 0x31a5a7c36d169e 0x5d60ae8175131e 0x5d25b3c0af0305)) (q (w 0xb1c16e41758132 0x119c535866696d3 0xc4c0ed86650cc2 0x99400e8b370486) (w 0x2ae417e87210ebe 0x2dae08b82c50fe6 0x46c17e804b08fd 0x2dbe14881fa96db)))) (q (q (q (w 0x1aea5b8c18906d9 0x5bc0b9809902b2 0xfd61fa83d096e7 0x1a08ac1151695) (w 0x28ca003c1a3033a 0xb140034b4b830a 0x2dd62278a6e800f 0x1925bbc1610029)) (q (w 0x11ea032c18d0882 0x18c407a4b7988ca 0x119c5834b7b8c2e 0xa4c14b86d0960f) (w 0x2dfe05380c696fb 0x173a49cc11b1271 0x194c0c645cf860e 0x1dfe162877e8ca7))) (q (q (w 0xb145c0c1d305f9 0x21025c2c1171707 0xb2c5244841822e 0x1edc2dc8704970f) (w 0x224c1a68b408e0b 0x29ba5c4c1171252 0x1e45b74b8b889a 0x242c4d1856896df)) (q (w 0x13541094b8d8d7a 0xaa61548238971f 0x6c25c8cb0716f5 0xa3c3e14b93803a) (w 0x5225cac37106da 0xd3448f4b9780fe 0x44603781109733 0x2e6e2b183b70fb1))))) (q (q (q (q (w 0x162a4a2c9450f65 0x136429648df91be 0x150c0cd84fb09ee 0x234c2c781fb071e) (w 0x21ca5cec29500f2 0x46411b48738396 0x14d438f87ac8233 0x14cc29a87a0846f)) (q (w 0x19b413389d88f43 0x8de11b871f11ce 0xf4c1e7801f0741 0x239e1a786668f5b) (w 0x5ca0e3c467038d 0x71c30d40938126 0xf4c00f807d0c56 0x71e1d883eb079e))) (q (q (w 0x189a4ecc3b11711 0x13ca5cfc0eb01ca 0x1004279493b9276 0x1c44cf4ba18806) (w 0x224c17b8508933f 0x2d861638b609747 0xe545d2c07107a1 0x12e439686a70c36)) (q (w 0x11fc23285350836 0x45c1f5886b1126 0x2dea1cac6810762 0xcb416d447f81a2) (w 0x199433081a90cce 0xbec08d815703b6 0x76e1628827123e 0x12e63d9843d0f41)))) (q (q (q (w 0x14de29b85350a09 0x133a2b7c56f11e1 0x171c24247a18c26 0x224e00e81f490d7) (w 0x112a2d4c1cd0b51 0x2bcc5bd48f18a86 0x16e423c4ba78c3a 0xbf2424c8490826)) (q (w 0x39407585a9120a 0x17c0f24ba9858a 0x26d25d5c5190a2e 0x23e445788ed067a) (w 0x23e651783c691db 0x26ee09e89bb07a5 0x1d525d6c5e50fc1 0x1d425d7c8450c52))) (q (q (w 0x1b625d8c74f014a 0xe5c4bd4bb380ee 0x2ede21285ac976b 0x232e1d485611195) (w 0x29ba5dcc867027d 0x1212537c999014a 0x4c1e34bbb8bb2 0xe2c2424bbd883e)) (q (w 0x12442664bbf8712 0xe241c587c49783 0x2f1624884d09787 0x29f2435c5c110d5) (w 0x29a25e3c577077e 0x4e25e4c54d0a8a 0x28225e5c13d0036 0x2d425e6cad700be))))))) (q (q (q (q (q (q (w 0x10c5244b518672 0xbfc5e5813d0596 0x292649089cd05f6 0x2f3e2e885dd0909) (w 0x1d8a5e8c4ab0d75 0x2e725e9c761014a 0x17ac4004b9d8882 0x228c1bf4bd58bda)) (q (w 0x163422086dc97af 0x16dc47884f697b3 0xcd417082dd0336 0x2f6e052878291e3) (w 0x1d3c422852b0e69 0x2f7e22784ca97bb 0x1196232849908f1 0x1eb23ddc3f90f75))) (q (q (w 0x1aea5f0c5450b0e 0xa4c57d4be3814a 0x3a4078853a95f7 0x10a455f453b858a) (w 0x10a60c185e5084e 0x1422343c0e90d0d 0x5f25f2c1d9076a 0x21a62438869084e)) (q (w 0x17542b983c7091d 0x15ce2f286050c0e 0x2f125f3c41f078d 0x2c5c09f4bc58c22) (w 0x10c440e4b178272 0x15141cb867c97d3 0x29060c28a4097d7 0x2fb62dd8471128d)))) (q (q (q (w 0x832592cb250789 0x148c3584bef8922 0x1ea403d8bf18e46 0x16a45f84bf38276) (w 0x146c5f980ed17da 0xe241f686af071a 0x16f40e583e107ce 0x3b40144bed8596)) (q (w 0x2540d6839900e2 0x19bc31686550c46 0x7640eb81d30c42 0x12bc5f686c90e1a) (w 0xbfc17d82c50596 0x17944b0810d1242 0x2cd41c583890d5e 0x124437986bb030a))) (q (q (w 0xa61c583890f8a 0x17941c58389091d 0x29e40c48a89101a 0xf841f383ed0052) (w 0x2034247402988ea 0x11d40c48a89012b 0x10644c386b097db 0x129c27d87d70376)) (q (w 0x17ec2a1854b0b02 0x158430585e9107a 0x17841c386af071a 0x10c42a6895a97e3) (w 0x2fc42c6858b095e 0x2fac39187c10e72 0x12443798351069e 0x2fb453c8bbf0d76))))) (q (q (q (q (w 0xd341b283670bca 0xe241f686af0052 0xa61c583e107ce 0x1abc5ca83370f85) (w 0x3b409e80690c46 0x2584086813901ce 0x124437980290716 0x17941c486bb177e)) (q (w 0xa1c197866a92b7 0x256c1b7836d051e 0x3b409e80690c3a 0x1244379813901ce) (w 0x25845df810d0d76 0xa41c583890d5e 0x125c24240298bca 0xe2c1c4809492b7))) (q (q (w 0x256c04ac5e508ea 0xa42f2838b0712 0x39c07686228053 0x2fc603d8ade97db) (w 0xe2409784bd12b5 0x2a224adc5e50716 0xf9c23a895b101a 0xe2424783e107da)) (q (w 0x1ce24adc5e50716 0x83c0e78381140e 0x215459c4a078c22 0x14b45ce85790dae) (w 0x15fc50386b1061a 0x17c42e186f30d76 0x1df41ad86070fc2 0x256c53c84910c22)))) (q (q (q (w 0xf84014892f090a 0xe2c1c483ed07ce 0x1f842e188210bca 0xe342bf895b14f2) (w 0xf9c014892f070e 0x256e2f283e107da 0x14ac39c86430d61 0x133c3d4842d01de)) (q (w 0xe5c30884e50b72 0xa449786bb0a8a 0x1bcc1f083ed07ce 0x24be5e88a788053) (w 0xf841f683e70052 0x24ba014c95b0d66 0xfb41f380290922 0xe2c1c4848507c2))) (q (q (w 0x26c0b540298bca 0xce40d38952925f 0x93c454495b864e 0x19f2454ca9909f6) (w 0xe5c3d484eb05b2 0xa45f1899885b3 0xa61f683e707c2 0x17bc2f8803b14f9)) (q (w 0x28642b685250ba6 0x1f0c1b7403b8c1a 0x3ec08186c69333 0x2a260808148940f) (w 0x2f8e042807f0d8d 0x2fce04180890d8d 0x25b25fac0d105f5 0x221a4b6c4d50a1a)))))) (q (q (q (q (q (w 0xefc2b748878316 0x33421180c48adf 0x2fde14981f48847 0x1f3a5fcc293159d) (w 0x16dc459497d92fa 0x2ff6212848697f7 0x26fa5ffc07b1341 0x9041b849bf968a)) (q (w 0x1a44384b45848e 0x300619885a890e3 0x208c5a880e501d6 0x300e16282fd0fe6) (w 0x2182602c2c514a9 0xc840b94c07809e 0x18344bc432182da 0x113c224867e9813))) (q (q (w 0x303607f814a9817 0x270c0958129177d 0x111c226867e977f 0x30461da83d0981f) (w 0x16a2609c8a30701 0x5740c04c158596 0x30660ae867e982f 0x20fc45782a71145)) (q (w 0x22be146858e854f 0x1d442f2847d0e11 0xb4c0704c1b814a 0xb4e2f3856e81c3) (w 0x15be5478a51078d 0x307603880690c39 0xf1260fc4911761 0xbf2610cad7179a)))) (q (q (q (w 0x308e2de84630b52 0x2a3a612c60f1431 0xeb43244a8f97ce 0x107c3e587c4984f) (w 0x25ac2d247c58842 0x25ae09487388b4b 0x2dfa169c52105a5 0x1141de4c2980fe)) (q (w 0x24d2615c3cf07aa 0x12ac4024935810e 0x30be255874e985b 0x25aa618c5e50989) (w 0x90c275496b8256 0x61e0c38a329867 0x60c0bf80af1831 0x30662f789c09467))) (q (q (w 0x1a624c0c60f1301 0x120c3054c35983a 0x2a4e1838a928907 0xd601a84090749) (w 0x10263aa8545175d 0x18a61cb85450c51 0x2d42424c4111091 0x1fca5d7c83d0b6e)) (q (w 0x21ee43d80eb003a 0x5ee481835502f5 0x147c1aac4d90a5d 0xea40fc81cb0a3a) (w 0x7ac29583d10b0a 0x1584560451d80f6 0x2b061498a5303f2 0xf1211bc4ff046d))))) (q (q (q (q (w 0x17844fa43c59366 0x1b1601486c49367 0x13ea01ec1050079 0x27d62f081c50746) (w 0x2a5a61bc5f11139 0x1b1254bc5e10382 0x1cf261cc0fd020a 0x30f639d8c3b814a)) (q (w 0x128c0fc88e111e5 0x11402188788947 0x2386181837a90f3 0xa2479c123172d) (w 0x17840e282e905a2 0x16f459d4b9785ca 0x1dbc01d8736987f 0x9b441c4c418eca))) (q (q (w 0x131a136cc091432 0xbf20f3c9d303ce 0x1ea212ac2fb04aa 0x196c30b8bed08c6) (w 0x274e03480710caa 0x14043ab84d91581 0xf4c5298bdd0752 0xa4c447807b03d6)) (q (w 0x147428087569583 0x19a228ec57f0ac2 0x1d644238655094e 0x195434f856a97bb) (w 0x1ab436141b18362 0x74417b87330276 0x99c0d8824306d6 0x8444478bdd0b16)))) (q (q (q (w 0xe641c889d50526 0x1ec1e9843107a2 0x6c6149807b15a6 0xf243ab85e70a39) (w 0xe462c5858f0a02 0x140456085e70ead 0x1476149888f0b02 0x19b4356846108e5)) (q (w 0xef234fc68f0d26 0x10c41e4869f15a6 0xe4428e858d0872 0xa4c44781b10096) (w 0x1ec5d880a50eb2 0x28a430541b18dde 0x6021c8c5e90b66 0x11245ba451d82b6))) (q (q (w 0x1cce2f38bbe8d3f 0x23b2514c5d3186d 0xd444e648ed8c26 0x2b060f58b9c939b) (w 0xcc190824f02e5 0x2454c83208067 0x14641358baa849f 0x17bc50c45ab8b56)) (q (w 0x9ac28c4b758c1a 0x9ae2f185d31072 0x178c30388730a31 0x2e7600786c490e7) (w 0x16fa5d5c15d02b2 0x1e12535ca6b15d2 0x44c3564ae9814a 0x2c6a5dfc13f027a)))))))) (q (q (q (q (q (q (q (w 0x1c403486270d5a 0x8f42734b1b977e 0xc5618a896889cf 0x28ba4b4c1030795) (w 0x2d7c2d54bdd8bca 0x13642f381c50376 0x17842908b1d13f2 0x1bc076813a8b57)) (q (w 0x2c76532858e93f3 0x22dc0a780531545 0x22de0928bef0922 0x19aa551c0a50f0d) (w 0x2a8c3c94b5f983a 0x30de07789509547 0x8be1178233057d 0x8ce13282690a11))) (q (q (w 0x304215fc3a70819 0x1ee434c881d183a 0x21aa608c46108c6 0x3bc3d448f991f2) (w 0x31162bc88389887 0xb2c06a831b1241 0x272432a86210c2e 0x292c4bd8023048a)) (q (w 0xd3c524431b89aa 0x2272110c2290442 0x1f2c4b04229878a 0xae41838382878b) (w 0x311e2f786049493 0x25e243cc04110f1 0x170c4dc49798c1e 0x2ab62e38aac9373)))) (q (q (q (w 0x299e248812114cd 0x31263d483fd1039 0x312e25384af0d41 0x290409e80490d59) (w 0x10441ee86a1030a 0x210c25784a7126e 0x4fa350c07b072e 0x26f2088c1390222)) (q (w 0x12b41ee49bd8512 0x290653684b50966 0x96612c840b0abd 0x19b460e83f507a5) (w 0xfd62b486bd0d7e 0x181c607883504d9 0x9b6306856d16ea 0x102e33f83c7113d))) (q (q (w 0x157e3a987dd0e95 0xaa21d5c3ab10a5 0x170c30042a9856a 0x15a62e388f8856b) (w 0x113c2248a510815 0x10441de440b9816 0x1ab41e883d50d26 0x16e44e446938266)) (q (w 0x4fc3d4807113a6 0x214e2bc827e8d7f 0x129c2c484310cd1 0x230e461848e91f3) (w 0x131a536c03504b5 0x3fc5ad442f885e 0x16860c585a0989b 0x313e1e98c1d1561))))) (q (q (q (q (w 0x98e12f82630a11 0x842628c23306de 0x306c3a74c538502 0x269e4d3840c9837) (w 0x1d4a62ac3510c41 0x118c4c54753985e 0x7c3cb4c2f8b7a 0x1e5e2a688ae803f)) (q (w 0xf4a457c60f1491 0x10a21d9c3b310f2 0x2172524c12506b6 0x2f043a84c5788d2) (w 0x183462cc74f014a 0x307c3a94c5b8ea6 0x1d54350874e983f 0x12f43ac826d0a42))) (q (q (w 0x1bbc3a5857f0ea6 0x2582136c73518b6 0x45c49687510752 0xbe417f85bb021a) (w 0x1a860e989250f96 0x17944b085d511ed 0xea42dd875105f2 0x1424282810d022e)) (q (w 0x1bbc35085611516 0x1834136875703a6 0x9b662d87530e6a 0xc6c4a885150da5) (w 0x23740eb874f108a 0x316c377875909ba 0x1d2c3a9826d03d6 0x23ea350c75717ca)))) (q (q (q (w 0x23762f287530c1a 0x85c10e805103d1 0x7a61578527036e 0x23740f486a10ea9) (w 0x15841368c5b0616 0x12f41ca41e98aea 0x1a863a887570ea6 0x1bba0f4c1e91761)) (q (w 0x1d3a350cc5b0d42 0x149c2a18755176a 0xe7460785af0b5a 0x179430085f10bde) (w 0x1d4c30681e90d42 0x9b401d875704da 0x234201dcc1b0ea6 0x11c409d41e98226))) (q (q (w 0xe7603d852b04db 0x179427b81b711f5 0x28b439746a19762 0xea42f784690942) (w 0xe3c20083cf0cfe 0x15e42c485430d42 0x148c4398bc70ac2 0x1d3c1ce873509b2)) (q (w 0x2ec401d875d0bca 0x274c0d544a1885a 0x3b41ea858f047e 0x21142a28beb158e) (w 0xe7425087550812 0xec3ae842d0e9e 0x128662c8752873b 0xe76250839d0ddd)))))) (q (q (q (q (q (w 0x302c234885d0e11 0x1d2c5d88b4b0da6 0x1a863a9839d0c22 0x1ccc18480891819) (w 0x1c243a8cb0d024a 0x184426486a10dde 0xe765d88753073a 0x2ec42f2840b0ea5)) (q (w 0x1cd40db84fa8817 0x24fc0e98401155e 0x171c2ec87c70cfe 0xea420f8a5f0baa) (w 0x2fbc09289d70eaa 0xa5c2c785430a8a 0x307c2af840b0da6 0x2ec42f28753097a))) (q (q (w 0x1d741ce8757085a 0x2d2c3a5455f8076 0x157c37787530fba 0x102e1ce840b0da6) (w 0x1bbc03b826d1409 0xec3ae874f0abe 0x302c2248c1884db 0x102c264826d0da6)) (q (w 0x17943a9803b073a 0xfa460c426d9762 0x1d4c13684ce873b 0x1d4c60f84ca8817) (w 0x162c29189da8abf 0xdc2b08a9b0812 0xc843ed80e30072 0x31c14082ad152a)))) (q (q (q (w 0x179404c8087126a 0xec3ae81b10e6a 0x157c5d8874f0e96 0x33407188e48d43) (w 0x8e40ac809b02da 0x1f1e05380ad0e72 0x1f1c0c1887d155d 0x1a844b5861f152a)) (q (w 0x1d3c38481b10e6a 0x18443a5855f0dde 0x1d743a98bb10816 0x1bba205c26d0076) (w 0x1b4c26584911696 0x9b450f874b0816 0x1a4a136c7531762 0x128438686ef0226))) (q (q (w 0x1d743aa88450812 0x9b43a784750076 0x51c337440b9762 0x44c0988bed0b3e) (w 0x51c5af813e8abf 0xe644ff459f8b3e 0x196430e862f035a 0x6b63ac866b0cde)) (q (w 0xcac12d85431639 0x30410a462f86d6 0x54c26781cb02fa 0xb2c2f6831d05f2) (w 0x18bc1438369035a 0x6dc2af859f026a 0x1b4c39a82ad0136 0xc2c11d87470362))))) (q (q (q (q (w 0x44c1ad8aaf0e96 0x128425786ef1242 0x1d743ac840b09ba 0x9b4086874f0076) (w 0x16405b40c18ea6 0x284426781831816 0x17542f7848f084a 0x1d4c06086050c0e)) (q (w 0x9b40868bb10bca 0x564350873880b3 0x60c0bf844f014e 0x1844136810d1466) (w 0xea44d340c18ea6 0x11ac5bb848f0ab2 0x1a840648739015e 0x2ec4136810d0bca))) (q (q (w 0x26c2fe87530c22 0x297a0a9c0c1155e 0x17943a98c0b0992 0x54c136810d1762) (w 0x2a540608aaf0ae2 0x167c39a861f026a 0x157c0d886d30812 0x1d6409789210e8e)) (q (w 0x1d74308874b166a 0x4343a780590076 0x1cd202cc75304da 0x13cc27d814f0416) (w 0x10043aa806300f2 0x216c1e986d31566 0x22242168c0b0cfe 0x171c2ec83a90996)))) (q (q (q (w 0x307c3e8848714be 0x1d3c2f280590dde 0x1d4c5d8826d021a 0xea458986ee80b3) (w 0x182c2ea848f13ae 0x1b4c22081930ac2 0x1794308874b0182 0x1641a6826d021a)) (q (w 0xec3ae87531762 0x133c60580b68077 0x28443ab81830786 0x123c1d484250a12) (w 0x181c2ea85ef0ac2 0xd3417b803b0c0a 0x9b408685e500b2 0xee38487531762))) (q (q (w 0x65202cc4271621 0x2b4a05bc03b0606 0x30614082bd10de 0xea0a9c8550075) (w 0x228c38841958332 0x136429089b28333 0xd0c1588380835b 0x9b62f18c468363)) (q (w 0xd2a158cc3f1271 0x18dc07a891f06a2 0x8c0d7865b0cb2 0xd2e5b68b90857b) (w 0x204c05f832b0125 0x61403b813f01c6 0x30c2154093852e 0x582061c57b04fe))))))) (q (q (q (q (q (q (w 0x1c8c11c86b30be6 0x26c05780ad014e 0x30a0b0c099013a 0x1c8c359805d00b6) (w 0x60c0ae81590472 0x26c0b081810a3a 0x26c5578099013a 0x2bc42e872280bb)) (q (w 0x95c15f40c381ba 0x113c0b8831f0472 0x374255879a81bb 0x56402e87850186) (w 0x56402e816d015a 0x5b2061c15902fa 0x17406180db81b6 0x17406d40c382b2))) (q (q (w 0x30c0ac817f02b2 0x36e4a5803a8187 0x861238021012d 0x305204bc6730531) (w 0x47c36240dd859a 0x17242e18b42823f 0x5b60d18c0282c3 0x1f3c17e8265144d)) (q (w 0x179452f4299858a 0x2a4c2e7811e857f 0x1c3a204c3cb0372 0x25a2205c711014a) (w 0x2f6c3c74425837e 0x128619687be884f 0x13ce16e80e514d1 0x1152284c4ab0f19)))) (q (q (q (w 0xe8c00744218842 0x15662db844a8a3b 0x19c2202c4050841 0x156416e4421866e) (w 0x157e3138a408ab3 0xea2b8c1111481 0x1514412433b8676 0x172625787d68b3f)) (q (w 0x52c626807f0715 0x17ce2598b788b9f 0x76a08fc11f0299 0x8c31141db84be) (w 0xb740ab87c30236 0x209c17e873105b6 0x11c29d411b858a 0x55e16282fb05f2))) (q (q (w 0x1514314846f05b1 0x14ee09386c485b3 0xbfa2fec3510a1d 0x181a317c2fb01ba) (w 0x2c0450a46738aee 0x1a4e29d89c28cff 0x270a350c3391801 0x1a82349c6930242)) (q (w 0x1b12369c0e901e2 0x214408f40c38186 0x78c44e411f93ce 0x1c261cb873a8ddf) (w 0x606056835f0301 0x1c8e29c8857125d 0x1cd607e81590302 0x17bc0ae89190e45))))) (q (q (q (q (w 0x5ac04d85388e47 0x3c1c5416b8302 0xd241a086ee8e73 0x4c5ce46ef90ae) (w 0x26fc243474b802a 0xcac453474f9776 0xe5c5f58629158e 0xb3459d89568ea7)) (q (w 0x2ecc09e47558b7a 0x1d660e58a808eaf 0x17ea3aec44f099d 0x19aa35bc3390d6e) (w 0xb145a8875f1752 0x21ac0a285688f7f 0x11c416e41458b86 0xfdc55b47c78cfa))) (q (q (w 0x23c2412c58b0b1e 0x2fec3e34845871e 0x74c5fb48518a8a 0x21761a78c5490ab) (w 0x2bc126840d0281 0x2be063826f019a 0x1eb2439c3450075 0xb9a444c5450a96)) (q (w 0x1ed2453c1c10686 0x1862468c6230cb6 0xea30cc35b0252 0x237619583450f82) (w 0xea118c95f0461 0xd14186487f90fe 0x124441483810706 0xd6c3038561187a)))) (q (q (q (w 0x272c39f87dd0c22 0x272c39f861114ca 0xd0c18643458e0e 0x1844097877d129e) (w 0x29439e8c310566 0x1d244e5873f0e76 0x29445474383868a 0x22c4226814116ea)) (q (w 0xe0c3768491178a 0x1cec052873d0bca 0x1d244e5873f0c22 0x1f9401d4345868a) (w 0x16e427088628707 0x2f9a270c0ef0b76 0x26c43e80c500a6 0x25c40d5477d80b2))) (q (q (w 0x4844f247e589d6 0x20a60a6815113de 0x180a458c3450e6d 0x10ba301c575148e) (w 0x40401d442f896a 0x23961f4856e8203 0x1f5a168c2d10075 0x29c5d548f18fde)) (q (w 0x2d9c0bf818317be 0x2dfc027818291ef 0xc3c173492f814e 0x12544b085c70bba) (w 0x24bc40384cb0212 0x30a4006801102b6 0x13c064817b00a6 0x13c0be80a716fe)))))) (q (q (q (q (q (w 0x1b62008c0a716fe 0xc0c01d41099336 0x112c11e895282f7 0xc0e1998b4506e2) (w 0x1f12329c65307b9 0xea3e2cbc50c22 0x6fc01d43498692 0x6ce0d9803a837f)) (q (w 0xea173c2e70075 0xbbc01d42eb85d6 0xba6174803a85df 0xea19ec33d0075) (w 0xbb401d43438686 0xb96172803a85db 0xea082c1050075 0x3ec01d40fd81fa))) (q (q (w 0x40e081803a81f7 0xea2f0c5e10075 0xc1401d43018602 0x6e60dc803a860b) (w 0xea167c2cf0075 0x6ec01d43418682 0x7060e0803a8377 0xc320e2c1c50075)) (q (w 0xb54185430d85aa 0xc2616a83088617 0xea171c2e30075 0x216401d446d88da) (w 0x215e42b803a90b3 0xea460c8c10075 0x233401d48db91b6 0x233e467803a919b)))) (q (q (q (w 0xea48dc91b0075 0x26b401d47718ee2 0x2206440803a925f 0xea304c6090075) (w 0x285c01d493593f6 0x254e505803a9297 0xea4b4ca450075 0x7fc01d496b94e6)) (q (w 0x269e538803a83ff 0xea4d6ca250075 0x2b9c01d486d90da 0x1c6e38d803a9367) (w 0xea4dfc2d51455 0x1fac01d445388a6 0x14e629c803a8fd7 0xea4e1c2d51539))) (q (q (w 0x190c01d41cf839e 0x1fb63f6803a8c87 0xea20ec41d0075 0x1fd401d472b8e56) (w 0x23b6476803a8feb 0xea1e5c3cb0075 0xb5419049db9512 0xce16a80328643)) (q (w 0xea470c8e10075 0x27d401d403d807a 0x279e54b803a93cb 0xea4f7cc390075) (w 0xb5412749f5972e 0x16ae2d5803a849f 0xea4dcc9b90075 0x102401d49fb955a))))) (q (q (q (q (w 0x27fe503803a8813 0xea16ac2d50ea1 0x6c401d47518ff2 0x1096212803a8363) (w 0xea0d6c1ad0075 0x47c01d47f9912a 0x1cd639a803a823f 0xea391c7230075)) (q (w 0x1bbc01d416b82d6 0x1d4e3a9803a8ddf 0x144201dc8a70075 0x2e2a1cfc39f1016) (w 0x12445e287c511ca 0x7ac3c6830d0bca 0x14440a9894e8a23 0x1314159822d0afe))) (q (q (w 0x4bc0f5830f0bca 0x144624888e4898b 0x1c423e2c29503f5 0x2a4219fc307067e) (w 0xaac4be880b821a 0x18441ad83810572 0xb143e0832b0672 0x1bdc3c0879506c2)) (q (w 0x26ca0e7c1cf067e 0x30bc2df433f8202 0x19c433383f10c72 0x1adc19886d30d3a) (w 0xbd4568812f067e 0x17e42fb832b0f2a 0x7340e987810816 0x1e6217ac1cf0e7a)))) (q (q (q (w 0xe041ee89cf082a 0x8fc4fc83570c4e 0xb3426b86f70476 0x1f3c17d8315067e) (w 0x74c0e6879305ea 0x1cf43ca836103a2 0x129c1958611039e 0x1e0420585f9095e)) (q (w 0x209c19f8ad085eb 0xbd6195840b05ea 0x18e6568833f0815 0x18e434ec8730815) (w 0xfc423789108c73 0x1dfc0e886270b52 0x1d7c07880e916a2 0x18e4162882715aa))) (q (q (w 0x1cf43c0879505ea 0x193c03a42f5839e 0x11bc30e813b0272 0x36203ac9f908c6) (w 0x189c35686710632 0x153403a85bf07e2 0x1d64fc85fb1166 0x17a42fa88ff15ed)) (q (w 0x1e4c4e7879900ea 0x7440e9826505e2 0xa041a6879506c2 0x3664598b3c80eb) (w 0xbc64da85f1117d 0x7e432a80670c2d 0x17ec178879901b2 0xbf416185b7059a))))))))) (q (q (q (q (q (q (q (q (w 0x1bdc14089f900ea 0x102c439833f0702 0x73c39e8781097a 0x1d617a834d0c22) (w 0x17b44f683f11299 0xbf42d481d103a6 0x3c40748b510efe 0x1e5403a82c50ebe)) (q (w 0x1d60e7873d0f02 0x68461185f71471 0x19ac22c87f30d36 0x3660e983390da6) (w 0x1bdc26b82430421 0xd8413280d902f6 0x73c39e87810f2a 0xe04140837f0626))) (q (q (w 0xbd41a680750656 0x185c33c40d98c22 0x7e40fa80670486 0xb340bd86f713f2) (w 0xa0406c82fd058a 0xcac189837f0702 0x1cf43c0836100ea 0xbd41a68611039e)) (q (w 0x7e40d8886e80cf 0x73c39e857f1016 0xe04140806705ee 0xd341bf817b0dee) (w 0x1e4a03ac61105ea 0x1e64060c9cf0182 0xe040bd86f700ea 0x18440e7873d06fe)))) (q (q (q (w 0x1d634e82f5069a 0x187c27e88a31671 0xfc3fe86071422 0xdfa06cc10d0c22) (w 0x90e09788dd061a 0x240c3cc88d50db5 0x9841c08ae50c3e 0xcac2fc8b5504ba)) (q (w 0xd84074875f0456 0x1cf45a8810d0f2a 0x1d403382f30e22 0x73c30882f5069a) (w 0x2c144db42f18f02 0x1c4406c824305e2 0xbd41a6806700ea 0x1e040e7873d0c22))) (q (q (w 0x3c44aa82e080cf 0x72c46584f680eb 0x150c2c683d30b8a 0x2b040fc838f0336) (w 0x22e43e288d50882 0x7ac2bf829500f2 0x7e445a83d281b3 0x16c420084f6839f)) (q (w 0x3ac5ab42438aa6 0x6d646381b485e3 0x177a179c0670f1d 0x167a17ac5f1059e) (w 0x14e2189c6090656 0xbb218cc8571136 0x13e219fc2cf0682 0xcbc2104341919e))))) (q (q (q (q (w 0x5ac0c0885686ff 0x16a45a9862282d7 0x153453188468303 0x38c09d44018a8a) (w 0x90612084e68843 0x1e32273c96b0299 0x17bc30045b19862 0x10c461a45df8bca)) (q (w 0xf441e784a708c6 0x151c5f445f788e6 0x1d9c452899f10b6 0x19245d245478ed6) (w 0x118c2188439103a 0x23443f5460988c2 0x18241e7838f0732 0x952304c4dd08c6))) (q (q (w 0x195432f8617021e 0xe643f582c50f6a 0x1cdc3048473071e 0x13740f484ff0ed6) (w 0x187432781908c13 0xf44220810f0732 0x1ec4c3813f0276 0x151e0f485470c12)) (q (w 0x11c41e7843115e5 0x39c076876b0c3a 0xea43b784bd0a8e 0xa3453146098ec2) (w 0x7e44188261062e 0x1cdc0e882ff05fa 0xf443b3838f0fd6 0x1824089806913aa)))) (q (q (q (w 0x1d842a380ef01da 0x12f43b783a90ed6 0xb5624882d4862f 0x151e2e085d105d5) (w 0x12de33686a7096d 0x26222e8c0730ed9 0x4942474609872e 0x19e656087988c73)) (q (w 0xff622583fd0aa1 0xdea179c4ab05e5 0x217429e42a5854a 0x1cf41618b808897) (w 0x15460cd82ea8a7b 0x1a761338269104d 0x1632353c4ab0f1d 0x1e02369c2850d3a))) (q (q (w 0x404388476d85e6 0x20323f5c94b0f8b 0x2dbc36d47fd838a 0x71416886c711e6) (w 0x178417282e90336 0x1cf2405c7c50656 0x1fae195880b0fd6 0xa5c10e85270f31)) (q (w 0x296c4d6480b8502 0x202c10a86db0396 0xb0c0ff8bf30502 0x6ec2f087c505d6) (w 0x1d44138860a9017 0xd340e58711042a 0x1fac086836b05fa 0x151c4dc81ff17e6)))))) (q (q (q (q (q (w 0x17843e282eb0586 0x1f140a4880b0376 0x20320ffc1ff17e6 0xd243884751801a) (w 0x1e4c167834d0452 0xb0c17e81cb0a7a 0x26e4172810d05f6 0xbac16188cf0a8e)) (q (w 0x17840ff875113fe 0x14f650487988453 0x1542114c7fd0451 0x18c5f181f705a2) (w 0x1f1447945518292 0x1e4c149853c8ea3 0x66c0e581d303f6 0x2f8c16882eb0aa2))) (q (q (w 0x1cf42f0814900c6 0x27fa29ec22903fe 0x19e229ec53d0ea2 0x13427e86070c1a) (w 0x1c441a689db0306 0xa44443836b0f1e 0x1fac2f0853d0db6 0x7fe11481ff0e7a)) (q (w 0x7fe0ff876d0ec5 0x141a114c35b1301 0x126c06889b70092 0x4bc307832b0ebe) (w 0x8a43c981d310ea 0xd6c457873d016e 0x253c56e86da8a7b 0x8a43c9853d1336)))) (q (q (q (w 0x1d8c1ad88af0e7a 0x2074621453d8f32 0xd6c0cc83808aa3 0x1e6415c81998c1e) (w 0x1d460d983568cf3 0x1e642ba86790ec5 0x15d40cc87988cf3 0x183c33c899c8333)) (q (w 0x181a33cc7990ec6 0x1cf23e2c35b0c1e 0x6643e240c18182 0x1e643b186790182) (w 0x1fda060c53d0dee 0x13da0ccc60f06ae 0x10d229ec5550382 0x293c06d44358b9a))) (q (q (w 0x4545cf40db89da 0x224423c41118222 0x45625a8563076e 0x6ba1dbcbcb0abd) (w 0x183450e447993fa 0xd240df82ec89db 0x157e0e082ec837f 0xc0c072880f0735)) (q (w 0x273411082c510ea 0x269c04c89948443 0xb6c122858a8b9b 0x133a33cc333051e) (w 0x27042e9852d1742 0x13fc4b283df0bca 0x144407b81408f8b 0x26ea07bc5e50922))))) (q (q (q (q (w 0x614216814108d2 0x1b4443384cf0eea 0x13fc07b86ed0a2a 0x1b4207bc5e50e6e) (w 0x133c21684490126 0x1fac5e086ec8fd7 0xe740a087070fd7 0x13fc3e280f70e92)) (q (w 0x50207bc5e50e6e 0x179424888e516ca 0x2f745f384848f8b 0x132c2968ba10bb2) (w 0x24a3fbc5e50922 0x2f7c36884cb085a 0x235401080be8ffb 0x1b445dc88670882))) (q (q (w 0x1bb43fe87368043 0x24e2208092817f 0x161c34b87c306d5 0x1cec3a283bb094e) (w 0xd441b543f387e6 0x258a3fec749050e 0xfce39d874507e6 0xa3c55785e911bd)) (q (w 0x202e11d883d0a9a 0x1d2440587fd07e5 0x444f743f38bca 0x2036195833502e6) (w 0x1b4404e843107e6 0x1d2438387370126 0xd144e5873f0c1a 0x2036406873687e7)))) (q (q (q (w 0x18c30585d51375 0xd3406480cd1536 0x17941b8836d0502 0x258c2a183ba901f) (w 0xf4c1c783ad081a 0x24d418c481d87aa 0x31c5bf82c9015a 0x18c0388069026e)) (q (w 0x203c40587fd103a 0x1b4404e83f3101a 0x1bb405f84c90126 0x179439b87450fee) (w 0x18343a4873b0e0e 0xd144e5873f01ee 0xd3421a406989fe 0x924126836b09ea))) (q (q (w 0x3341378a9b0502 0x36a038c737018e 0xb427c84f7049e 0x24604888610062) (w 0x14c40a85d9091d 0x246048800d009e 0x158411788070905 0xea402c85030196)) (q (w 0x4a435840bf89fe 0x134c05f848f0256 0x208427b85d30bb2 0x1c401a80990012) (w 0x1794265852d0122 0x1cdc40986d1025e 0x3dc30687490e0e 0x23940a0407189fe))))))) (q (q (q (q (q (q (w 0x1c406dc4c90892 0x179439b88130da2 0x3dc27f860d0e92 0x36e2f280da80e3) (w 0x4ac18787f50d61 0x176426980bf091e 0x2441084f70ba6 0x4bc2f280350132)) (q (w 0x183427f852d01b6 0x93457584f68013 0x33413781730492 0x132c29680910012) (w 0x183438385e501b6 0xcac09784ff01ee 0x2639b8071066a 0x64c31685650c41))) (q (q (w 0x6145be87450042 0xcdc19780090da2 0x18343a4873700e2 0x2ef4106400981ee) (w 0x1bb424884cb0a22 0xd1427f80690012 0x264e5873f0bca 0x14444358bbd0995)) (q (w 0x15a2010c5e50922 0x1bb4248802107be 0x179427f873b186e 0x3bc4228b028043) (w 0x2f7c3e24069866a 0x14b403486ed0922 0x178401086d10a2a 0x1cdc27f873b0012)))) (q (q (q (w 0x30ec4e5873f068a 0x315c61e40098e76 0x24c22786d08043 0x843f58141099e) (w 0x861a28737187a 0x4ec12e87ef1631 0x103403185390a86 0xe3c1cc80af13ce)) (q (w 0xd1439b873b09b2 0x113c04e83e30e8a 0x4ac4f286b080e3 0xea42fd848f0a86) (w 0x11cc2fb85b508ba 0x202c25784d900e2 0x203461e891b0bce 0x24c368809d089e))) (q (q (w 0x1d1439b873b0e92 0x301c0c14071868a 0xd7c056826f1372 0x38c18c822d1232) (w 0xc3c04e844f00e2 0x1c1c39b80930da2 0x1c63a486ed068a 0x2d42bd8449132d)) (q (w 0x24639183190282 0x1bbc26481670021 0xf0c053873302fa 0x2444f781050256) (w 0x8461e84d900e2 0x1c1c39b80930da2 0x28c43a486ed068a 0xd1439b86ed0e76))))) (q (q (q (q (w 0x8600487430023 0x1c604c810502e5 0x1cfc4ef81891161 0x8637687490042) (w 0x2dd4306874d0281 0x1cf416985210ada 0x1cfc048c73b014a 0x1d0c01080af9396)) (q (w 0x272c39f40218012 0x240578742816b 0x263c09282be815f 0x30f424886930996) (w 0x1d0c05784ab0e7e 0x2fe010873b0012 0xefc23489e50e71 0x275c39982d50786))) (q (q (w 0x179c26c8a6717de 0x150c1b08c3d0922 0x2df4220858f0e0e 0x1cfc01080bf0da2) (w 0x1d0c05787490956 0x26458873b0012 0x4448c85d513ad 0x860f2873f0bce)) (q (w 0x82057c4310b11 0x136428c8acd1396 0x272c39f80910bce 0x246077845a8043) (w 0x171c2b689d70021 0x844e5873f0bce 0x93c01984f4817f 0x44248869301fe)))) (q (q (q (w 0x1cfc26c83450ada 0x1c1c05f80211396 0x132c1c78aba8067 0x1a4c1d481c509f2) (w 0x15b400884910e9e 0x1cfc01080bf0066 0x862f384d91396 0x1a4c44f898f0995)) (q (w 0x14842f380110922 0x1b4405a80338042 0xd1439b85610326 0x84290850b0e92) (w 0x36e0808318817f 0x12f41f7870706be 0x4de0108521068a 0x1a4c081808514b9))) (q (q (w 0x148409b873f0922 0x4405a41378042 0x29820a0c0210a42 0x115a117c4bd0876) (w 0x1a4c26583bf13ca 0x8bc39f849117de 0x2df4220858f0a86 0x2fc0a081370da2)) (q (w 0x84290874909b2 0x1cfa05fc3450e6e 0x1bb42b0822f161a 0x1cec3a48c370326) (w 0x20a209bc3450e6e 0xcc24883c313ee 0x4601085210022 0xce03f81270291)))))) (q (q (q (q (q (w 0x4dc36880110169 0x148405f83090e0e 0x55a008c3450042 0x14b449d402181de) (w 0xd1407b860d0e92 0x134c20989cb0e7e 0xe3c20b841b0a06 0x443a180091612)) (q (w 0x2d423b85e0816b 0x140c58485bb08e2 0xd1439b80110e86 0x2420b841b0e76) (w 0x12bc24c84b68023 0x1d1423a89cb0022 0x1cec61d80090e76 0xbfc0ea84d68013))) (q (q (w 0x1f3a008c113062a 0x1ea2023c827008e 0x16e427081ab0046 0x275205ac4e509d6) (w 0x134c4e985170752 0xe7a05ac4e5016a 0x15143a040bf81e2 0x27443a740f78012)) (q (w 0x4de24884cb085a 0x2d432a856111f1 0x1bb4257883d0fca 0x15fc2978745026e) (w 0x1d0c1a287370bca 0x1ea401185b3176a 0x3dc27584e50b72 0x243a0873b0e12)))) (q (q (q (w 0x30ca05ac73b093a 0x12bc39d40f7848e 0x3b45f68b22826f 0x2d2c4a889850283) (w 0x4d42308a3c82af 0x26140a086bf08e6 0x50626a87b91496 0x11cc09d801d1821)) (q (w 0x8be59981aa83ab 0x55c0a081d501da 0x4dc4e580b50e8a 0x292c12284d50f72) (w 0x1d04384897b0e76 0x304423940ed8012 0x1d1407680ef017e 0x135409b87090e76))) (q (q (w 0x23f2076c0090e82 0x11bc33d426f866a 0x9be13782d70593 0x744ea83a917dd) (w 0x129c1ee865d1392 0x1ee407686ed04de 0x1d1426a897b1496 0x243a087090e76)) (q (w 0x3b609b89cb0e7e 0x400e83bd13a9 0x19b432e868f1392 0x16e4552846107ba) (w 0xf5420889d485af 0x10402182fc862b 0x740d586550c2e 0x139412282d7062a))))) (q (q (q (q (w 0x16f42dc8463154a 0x1c2423a873b0e8a 0x3b409b80090e82 0x3cc069867a85af) (w 0x272432d89d30c6e 0x1ea4011870909ca 0x34e39d80090e82 0x18dc1a88bf501e5)) (q (w 0x195432d89d30c42 0x137c25487ef0356 0x1d1406985bb0b66 0x1d0416b87a90046) (w 0x12a2069c73b0012 0x19744e481ab0b66 0x129c069831507ba 0x4dc38487450046))) (q (q (w 0x243a082d70f52 0x2d2c07940d38e76 0x1a441de80050092 0x3ce5798c4b0c66) (w 0x2e605c80bb06e1 0x275407980010779 0x1a8c61584450172 0x129c579866d0d22)) (q (w 0x147c46289608003 0x18342b687cb0c0e 0x1b4205dc5e70752 0x2ec1e784330a2a) (w 0x13a426986090002 0x1d1416b87a901a6 0x1d0438484750e76 0x1cfc05a87490012)))) (q (q (q (w 0x3b43a181371396 0x34e2488a428177 0x1cec19a8b030dda 0x1d2400487410e12) (w 0x2ec4e5873f016a 0x19a004cc3d1162 0xc1c00440b5814a 0x25fc4c185508177)) (q (w 0x3b61cb84e10352 0x1e12079c18f0f4d 0x22ec22087791262 0x1e3436c88eb1582) (w 0xc040dc82e4826f 0x6060c0866e831f 0xe5c42787b901d9 0x3b616284d50b4a))) (q (q (w 0x1f3c330835111cd 0xb1400280d104aa 0xd441a781808353 0xb5e1d885068303) (w 0x1f5a183c33510a1 0x162c2c482870862 0x2da21a2c6ff156e 0xb6a1cfc32f08e2)) (q (w 0x1a1c0d783b9164e 0x249a16dc65901e2 0x112c37843b99072 0xcac1a380751046) (w 0x185a1a3c23b0dfe 0x9521dec10f0226 0xef443a8adf0086 0x10e3da86550cbe)))))))) (q (q (q (q (q (q (q (w 0x277212ac3170ec9 0x220a1efc00f0a3a 0x10a1f1c4cb071e 0x29436d4043858a) (w 0x110456443f38db2 0x87610e80088823 0x1e8a209c8730e25 0x1e6c0bd80b70ea6)) (q (w 0x104c08183cb038a 0x2204302441b8f06 0xbc4dc85470c22 0x40c20d849102a2) (w 0x1b1220dc76d02f6 0x12440bd886d016e 0x1e6c3a9829c8867 0x1e0c4a982e90bc2))) (q (q (w 0x1c9407d82d112d2 0x5ec3b6841b0866 0x1db420d84330826 0x17142ed82e88837) (w 0x23641aa889c8867 0xd0c19e8153016e 0xdec0cd8aec867b 0x144004833d05ca)) (q (w 0x5ec0a480630106 0xd560808712867b 0xcf609383c3067a 0xa7c36e8adb0011) (w 0x1c4a152c281054a 0x7d40cd843b8e56 0x1116140817b03a6 0x115e04183550291)))) (q (q (q (w 0xdec15284450012 0x49c19e879d0826 0xdd435542a582f6 0x5ec0938456867b) (w 0x1cac394879a8827 0xb0c2dd871308a6 0x104c00481d305f2 0x1e8a209c34d02f6)) (q (w 0xa0414a8a130b26 0x14446481fb0a3e 0x10cc0cd86dd00c6 0x40439580330292) (w 0xf0c2f3812702f6 0xa94209879d0e26 0xcf410a40338f06 0x24041875103c2))) (q (q (w 0xa94209879d0066 0x122a019c78302f6 0x1842ec84330286 0x49c2f383c30a3e) (w 0x20c4d08008867b 0x6ec004441380c6 0x1f8c4ae879b0377 0x52403080e30752)) (q (w 0xf2a209c19b0826 0xcf43ce841306aa 0xcc408827b04f2 0x5ec152834d024e) (w 0xce3b6841b0f06 0xa94019834306ad 0x53a019c41b0eda 0x49c0198491131a))))) (q (q (q (q (w 0xce3b6817b0836 0xa41d481211349 0x2dc38e40299096 0x1fc042802904f3) (w 0x1b32014c5e500c6 0xa60148279052a 0xa4439835b06f5 0x1db4140800902f6)) (q (w 0x21cc4c940298066 0x9e60cd80fb0796 0x9ee08088730795 0xd5c05b8919127d) (w 0x151c4dc834302a6 0x4940bd81031182 0x151c4fd848e854b 0x83219ec12502f6))) (q (q (w 0x23c029833d0286 0x9e45e8408f854a 0x66c152808f00fe 0xcc3b6802903f6) (w 0xbaa014c00900c6 0x1092047c0fb05a2 0x30b401941438686 0x8340bd8b0a841b)) (q (w 0x14ea014c76d0052 0x17c4194814901be 0xdec3f88207059e 0x9ec0c781b306ae) (w 0x37e0bd810110e6 0x54c1bc82770c15 0x2240c783571372 0x49c36281430372)))) (q (q (q (w 0x190c2f2817b0242 0x15e42bd83c68287 0x63e2f2860b091e 0x63c24f8a490e95) (w 0xdcc051855b081a 0x12f41ff834302a6 0x28e362896908d6 0xb940d982071475)) (q (w 0x1b143b883a70146 0x52404180890116 0x190c06f817b0286 0xbd411384da8147) (w 0x50e2f882cf0bca 0x12045548a9b00c1 0x179430581430bb2 0xb9c0fe82090be2))) (q (q (w 0xf0c2be4061859e 0x1842e3848f0782 0xa7c0ca85f10c16 0x1862f2837b0fe2) (w 0x123c2f085dd0075 0x8540f0805f0a52 0xd5c1ba81b308da 0xde431f403b8bca)) (q (w 0xec030815305c6 0x1b1409380830216 0x190c051810301f6 0x288201dc0df02f6) (w 0xcc01d860f02f6 0xb9a014c76d0052 0xee2e380338bba 0x14e202fc2cf0651)))))) (q (q (q (q (q (w 0x18644c89a713e2 0x5ec0d981990811 0x28e1e5802908ea 0x37e2e185d705d1) (w 0xc4a07dc9930f05 0x42e0cd817b083a 0x2ba408585090f45 0x17841e589b3016e)) (q (w 0x42e014817b05d2 0x2f6c25580b70f19 0x29407d40b78052 0x3ee4d980290216) (w 0x2de4d9857f016d 0x5ec06f87ed15c1 0x280c12489ea8217 0x5ec051835b11c2))) (q (q (w 0x3ec16783cb1366 0x2a2a051c10b016e 0x29401440b783a6 0x28c439870f0053) (w 0x23542a2879a8147 0x2207dc29501b2 0xa440240838106 0x2f544d740298146)) (q (w 0x1a6c36181ed0b7e 0x1c33586710e62 0x28e0d181a1058a 0x30844e7841f0b5d) (w 0x14843078ad70ada 0x2f1c2e98c248217 0xea40e58afe8287 0x54e08b85170a32)))) (q (q (q (w 0x24a417f83a90eb1 0x45c0a98435069a 0x209a0a9c5e30ada 0x8c23f417b83b6) (w 0x6563e78047031f 0x6660b9851513dd 0x1b720edcb590e25 0x1be20fec6cb0312)) (q (w 0x5ba103c1850316 0xf4a07ec15901fa 0x31245da420d983a 0x9de2f28638844f) (w 0x7f213cc09514dd 0x17941ce41fd840e 0x9ee3068774840f 0x1f72152c5e511c9))) (q (q (w 0x14d428742e38922 0xca62f2881a8627 0xd0219ec5331355 0x14cc35c43418bc2) (w 0xdce29a85fc86ab 0x15620a2c5c10289 0x14cc2004375866a 0xe9e2f188c2873b)) (q (w 0x2f82003c1a1000d 0xaac00441a18a96 0xab615680088557 0x22157c2af0011) (w 0xa7c00441b38366 0xade15b8008853f 0x2215cc2b90011 0x148c00443c78a4e))))) (q (q (q (q (w 0xffe29280088797 0x22180c3010011 0xa8c00442bb8576 0xa8615080088547) (w 0x22107c20f0011 0x82400442018402 0x22e04580088413 0x22044c0890011)) (q (w 0x2040044087810e 0x6e60dc80088103 0x22105c20b0011 0x77c00441dd83ba) (w 0x7860f0800883bf 0x220dbc1b70011 0xc1400441bd837a 0x85e10b8008860b))) (q (q (w 0x2210ac2150011 0x864004421b8436 0x7960f581e48013 0xc3a0e4c1eb0391) (w 0x7ac297421983d6 0x10060f5852c861f 0xc22186c1eb0619 0x15fc56041eb83d6)) (q (w 0xfd629a83f48613 0x1664204c5550651 0x1bcc5ff819b09f6 0xe1c1c685e1012a) (w 0x1b141e385210d92 0x28c413b86f28827 0x1aec1c583890826 0xc3430982a68827)))) (q (q (q (w 0x1b1400b8095092e 0x66c20484fa812b 0x1bcc24b8bff0c26 0x1b0404a85e10052) (w 0x2f0c1c3838d0826 0x1b1429086c9078e 0x1f041158826812b 0x13e42f086bb1462)) (q (w 0x2b4c0cd823d0dd6 0xe3435781d317fe 0x254379807b070e 0x8f61c5838904ee) (w 0xa9e1c48ad70d89 0x8f6153823d0d91 0xa9e2f081bb09f1 0x184c2aa835702c1))) (q (q (w 0x5c36084f909ee 0x1fcc19583350336 0x1aec16280ef05ba 0x2f443928bef0de6) (w 0xe1c1c6823d054e 0x5e04a83890d8a 0x22c0e3842d00c1 0x25605d883e80c3)) (q (w 0x8aa0b0c0d516f5 0x1a7425a89e1066a 0x2b545a885b30e62 0x24b40e98acb1156) (w 0x8f616283eb0762 0xa9a1c5c27303c9 0x2943634409878e 0xfb41f382788827))))))) (q (q (q (q (q (w 0x5c359427987c2 0x15b41c4851687cf 0x2c0a1f6c38d0d8a 0x24604884e30bf2) (w 0x1384048839709c9 0x5c35982790de6 0x1b141ff83ec802f 0xfb600b86ba8123)) (q (w 0x104a048c5e30121 0x1bca20dc6bb07da 0x15ca20ec279027a 0x43430686070ada) (w 0x1076362834d083a 0x102457e8aa50d65 0x1aec5f6865b0c6a 0x4fc19783370b76))) (q (q (w 0x1abc1b7836d05f2 0x106c1c683870d8a 0x1bcc20e813d0226 0x26042b9441d84f2) (w 0x1074360861306b6 0x1bcc362813d021a 0x2754359413d84f2 0x14641d485210d76)) (q (w 0xe3436285e70a3e 0xc6c1cb86ba883b 0x764204813f0d66 0x1b1435781d303ae) (w 0x9e4379838d070e 0x147a0ebc13d0836 0x75c364856d0712 0x72c1c686c50bca)))) (q (q (q (w 0x2fb409c413d827a 0xc6e28a86d683af 0x9e4379813d00ee 0x23b4362413d8d8a) (w 0x10b43d043878836 0x1bcc36283e7126e 0xe1c20d830104f2 0x1b040c2831a870f)) (q (w 0x9e437986c5070e 0x1c9209ec6bb027a 0x104c18dc13d17a2 0xb7a1c4c6bb070f) (w 0xe36075813b003a 0xf9e15781b70011 0x145c28f81e507fd 0x79650c856d0ba6))) (q (q (w 0x175c2e18105037d 0xd7c2bc83ee837f 0x5dc1a483da87df 0x14e20bbc105155e) (w 0x41417789b91012 0x1026180837c87b7 0x104e15782a30471 0x47432a8003035d)) (q (w 0xcb419986250c42 0x76416e82df1446 0xb1417c802105f6 0x175402c863885bf) (w 0x1794196c93f0306 0x158c0574425824a 0x33402680c8815f 0x181c6228604809b))))) (q (q (q (q (w 0xb7401181ae8193 0x199c19882c715f2 0xccc57142c78cae 0x11162bc88a28667) (w 0x382229c1251521 0x25dc49940e182be 0x2b2c49685610b76 0x6e4172445783a6)) (q (w 0xabc10e445b8206 0x11b61fb872c88c3 0x8e2237c0af0d31 0x2cc53c4471853e) (w 0x8e404f80a10712 0x5cc0b7815d02b6 0x5ec50740b381fa 0x11c1b5891f0b3a))) (q (q (w 0x3f61a882c50a62 0x5ee01380250fe5 0x15144ad8b2d06a5 0x1d7c198800688ef) (w 0xea41e8447f8fe6 0x72c27484d30a3e 0x69424d80250036 0x18d43e18b1e87a3)) (q (w 0xcdc2d444818512 0x28243ce4483865e 0x17ea245c1cb03a6 0x27140c6449d8b66) (w 0x2044e3449f865e 0x307226bc09b096f 0x8a43ce44db8d02 0x21d226fc7a30eca)))) (q (w 0x107c5db44e18396 0x1c4c2f2847c883f 0xd34474838089c7 0x74c05b82ff0ac2) (w 0x140e05b878689f7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,83818033476926109327083488935148168811279792860463125),(3,262469584605138265085242023954),(4,8560081975006121230376),(5,220453289377796),(7,119860593524869),(8,262462633429285465652918951943),(9,119860593524871),(10,119860593524883),(11,7932757550916841414709),(15,37936372719621),(16,387356301359226901),(20,12953264180),(21,936845489248256133),(25,9002961470858078748724),(26,1613965),(29,950362887817560116),(30,59243416400315122732539956),(33,30831298131822893934518276),(35,4161183751),(38,936845489248239751),(43,113260906021007),(44,15436669071),(46,1026907036435193956),(47,9224227824150619832372),(48,40046178090181843366192262777848135696),(50,87046828408798008286838791),(51,123709421002838),(52,8560320621249506484249),(56,846763051340308532),(58,46733271146501),(64,79723788034088),(65,84121834545192),(67,79723788017704),(68,84121834528808),(69,84122371432488),(71,9002839860471919697972),(72,1040411787265081384),(73,707127268266418193),(74,9445602257234933522472),(75,117268165906562138230816784),(81,1260136400389976404344214264434485898888159269),(82,712789),(87,62129655570511),(89,554653963533546334891897782324),(90,123709421002837),(91,60480052076566),(92,364827307971584009),(93,106115288473640),(94,594281345004011761899538546821),(95,55531041890309),(96,117655261069376),(97,72543961599320227121758308),(100,1153056760040767660),(105,132506252402841),(108,1108011409998159889),(109,783712657094090804),(110,3910939451399428431876),(111,1130506872912248884),(112,7748474770410060284051),(118,463926292661051417),(121,15301697621),(123,55529901105197),(124,10537345171),(125,9076806952710480142353),(126,3911101592532161044527),(128,86321931657268),(129,84122639835188),(130,86321663090740),(131,85772108734599),(132,1085473625685524496),(133,1085494519158980801),(136,15089828494601804316697),(138,508963389251969103),(140,218258896773124),(141,32040260853939468195242022),(143,72543518999064047017664564),(155,9003092051051304787993),(158,1013428123457339524),(160,83818033488076481926328495810368469039482829881401360),(161,8892375605649576943809),(162,1153056210218057943),(163,62126769430560),(169,1085495069047971865),(171,17115859179570214324092283072542875665),(176,3099426816347825291268),(178,981889732597473426),(181,707149813825806388),(182,3911164636328599166998),(186,68007870329103000978653317),(187,860273850625073204),(189,4630945797),(192,262462935697575306264228020228),(195,53327991848977),(199,3099219650765100589062),(201,62129789476881),(202,3099332256699643002901),(203,436884902009765913),(204,68009014036239471355150388),(207,5608458778880814489624),(208,11953999126450703745073),(212,262474118335216235877002027027),(213,10773132750418941878276),(214,1085494519158644788),(215,10773348923201055662084),(216,9445602264932588593204),(217,95118829191208),(218,269902968603665378115110477870),(219,125905692565544),(220,90718635196456),(221,125905154768936),(222,125905155432488),(223,1130498624762978356),(224,125905692565556),(226,125905155432500),(227,3800421136334898528272),(228,1026915284114505769),(231,609138438938087785239549386760),(234,17614360275001251615841819186943934484),(235,14942245523266927247366),(237,1008892088639037473),(238,96218475716648),(239,127005338427432),(240,127004801294376),(242,77380329338915049358868614),(243,32040113311508226680127520),(244,1677885447),(245,105565531840553),(254,1008889889078911009),(255,8449572657244570042420),(256,101716705206312),(257,262470492037476332243771572268),(258,8264848494286016135264),(259,1153053461439013079),(260,128104984256552),(261,128105521127464),(262,1787973037229023250),(263,128105521225768),(264,26391030824985),(265,463924644199129120),(266,6789194543930004275240),(267,8560118009300832780328),(268,105565532651561),(269,8560118009300832550952),(270,8560118009300698333224),(272,17613589432008107277703678355235192836),(273,1085495068847775951),(275,262474421894980846719814647812),(276,16175128769),(277,3910998008641286946860),(279,262468980880093716019830628356),(280,508950742586220566),(281,56629546967087),(282,56630687809577),(283,33853723433401847286186060),(284,12483674284),(286,3911173667720196956201),(288,55531914272813),(289,77380144830940816575168676),(295,8855504614055925153845),(296,35738289086496),(298,72544072468961689701187609),(300,15906668685),(305,56629546852399),(309,9261337509272361509036),(310,140752992297150),(311,32946955209644890424516645),(315,118211594469529),(316,84122438516868),(317,16175079631),(318,9076838540038198648975),(325,1324114371378741267),(332,262474420308416722501153996804),(334,141300197097568),(335,106114751782952),(336,97318524297256),(337,132503030849576),(338,126458535805143),(339,8560320698773867495464),(340,132503634845841),(341,106114751766568),(342,97318390079528),(343,132503030833192),(344,5838807047),(346,140753999143150),(347,106114751537192),(348,132504104607784),(349,132503030603816),(350,17614299400537457159160823277521403925),(351,120411020517526),(352,47834259169287),(355,118780872937270045722378280),(356,4021845118363646599189),(359,12550823988),(360,12013690932),(361,1085494519158989007),(362,69823768085957487675777077),(363,140744401281065),(364,62129185660981),(365,540386677644728125449658956289907206979605),(367,144296839413377551044330620661747855720472),(369,123709488111769),(370,846777896022474804),(371,9002857885867223318580),(372,9002857885867223187508),(373,9002839868169239298100),(374,9002857882567748780084),(375,828757449729155124),(376,238718270792998917),(377,117660696887381),(378,9076897086833086128180),(384,106115287646248),(385,35737685041184),(386,101715093651496),(387,508962288934854709),(388,1099004210743418897),(389,105565532651573),(390,101715026550825),(391,131957033566249),(393,4095636594410358423596),(394,454910296910757896),(395,72544072586059134745968665),(396,783712656758546484),(397,118207298977924),(400,7084324429761971585077),(402,1126026915469590718),(403,67077793030189),(404,140753663353004),(406,74357793379401199376343190),(409,508942496181952557),(413,8412152194057900466201),(414,33853944789819433645621292),(415,9002853371271070253108),(416,70126147029240944149037108),(417,106115557072948),(418,25257624099624795870183698841601409048),(419,31406520646039184442822202248969650200),(420,103915459944500),(421,28412966872742469168177156),(425,3910998008641085620268),(426,33853944789827131569438764),(427,12953575596),(441,33551454981413505637761068),(442,59377990410260),(447,1842030526073380910),(449,833201118925619224),(451,80273342496853),(452,9798992004),(453,105014568730665),(454,238718269719232517),(456,1107989970193014854),(458,56631291994137),(461,262474118076930293647676858374),(462,34156176055558711644823556),(463,382843905840209973),(466,13691822212),(467,75566387090065758589608086),(469,53332153065480),(473,5839126535),(475,2292174757820628261776834406006790),(476,74355948452768604620455984),(477,7248248891),(478,213856689512452),(482,1153052360920580246),(483,132506789388328),(485,128108608659496),(488,74357719596865822002421765),(491,192420978090061),(492,436901392335159304),(493,74356575687098711925628980),(494,1837526928123871308),(495,72846340952475784269037701),(496,112709740839044),(497,123709555269829),(498,2398355985748044619813),(499,72846340952451042572828712),(501,6912925703),(502,968354193227153461),(503,1080990919195885743),(504,224307217989731),(505,14362476560),(506,277332119812184740061650296850),(510,110016751094943378238251052),(511,132506789404712),(512,131957033582633),(514,1080995317242536077),(516,77378373754336014173110312),(517,1753244),(520,62129655259153),(521,132503634845736),(522,62129655373872),(525,80273342496821),(526,589329282098771385193415606280),(527,9445818463005751959728),(528,81915294171144),(529,932341889620869256),(530,1080990368836075673),(531,15034138720),(532,118211393077398),(535,53332153065504),(537,1022420481855356980),(538,15973769406),(539,436900846203306001),(541,67706635083954864282927156),(543,53331011706888),(546,1076487317488115869),(549,262473513872351464558688509956),(553,1153053460431995033),(555,1126018111255396393),(556,55528894308372),(557,6936804518167793008680),(559,74357830281905344559308966),(560,72846340749789059206938664),(562,6107619398),(566,3911142141423495290958),(567,119687825592455987439812684),(568,869296994543566888),(571,34156065568755651575193646),(572,2150183033198643116695807202729988),(574,135256105033885),(575,32039744191972570361397266),(576,14905446628855235551270),(577,32038932571259375246786564),(579,118761685827734),(581,8892362090994416820263),(582,126456656355462),(589,22542538678277),(590,7248568380),(591,2150173122121915136655680252084240),(592,382841706414252057),(593,8855301930081587634214),(596,67076987822125),(603,792713258406567976),(604,16107004001),(605,3911137635074820390988),(610,596756620472184342478569414681),(619,6494033123002691936296),(621,1787985682753593353),(623,1008867896028037184),(624,11207614486),(625,1085490669928587360),(627,65288783350142315902173236),(630,132506252337342),(633,247606143699950350403966803974),(635,1062977070777794724),(637,633899657944220942059687976982),(638,131401304367238),(641,1035888393072222230),(643,140744401141801),(644,16107044961),(646,56631426015279),(649,56631627604047),(650,16175079569),(654,1031444175261311109),(661,43985028849689),(664,292768064666509353),(667,7181492262),(668,95669055627316),(670,8892375604548789968948),(671,508950742452011053),(672,436884902143926289),(675,1112490274037334068),(686,131957301805228),(687,73752924452052736723288116),(693,1648378493358686254),(695,9076834032590415126734),(696,279806488991775915809702092820),(715,131407076188294),(718,56629211316271),(719,62129185456164),(720,53332622712849),(721,4362510356),(722,56631425908743),(724,32038674240281149647765508),(725,72846562344937014544752692),(728,968380034300379220),(740,32039855016569794021670956),(741,138003206561927),(742,8892262974972264226868),(743,534853873601235722806479700113),(744,55528558764037),(751,140753462059223),(752,16443547700),(761,53332421566486),(769,77380476935391137280688303),(771,17181819070),(772,55531041955876),(779,213856219611140),(780,118210453282963),(781,216055242866692),(782,218254266122244),(783,12550643862),(784,1751958533056086060),(785,222652312633348),(786,3318039),(787,224851335888900),(788,62129185660948),(791,3910988990995329368068),(795,3318037),(796,1108003719927611545),(797,3252503),(798,74357719596934553157288071),(800,3350807),(802,3219739),(804,32039855016569794759639046),(808,3318049),(809,262472305868936625201118117904),(812,3252517),(814,3350821),(817,3252519),(818,30829305680793252013326340),(819,1769972931565568044),(820,1751958535203831884),(821,1783483730447679532),(822,1769972933713313868),(823,1819512527466643500),(824,1842030525603495980),(825,140752992198846),(827,1153027620096901292),(828,4169459592355054501933),(830,59380406452284),(831,2190762711011701818879266997616686),(832,56630687506451),(833,62129789739056),(834,10625756954563132456969),(835,1787975784867209222),(837,3252549),(838,3318085),(841,8855477605656192819332),(842,1806001730732277836),(843,1824016129241759820),(844,1783483732595425356),(847,1013429776952729684),(848,32038784961277988551409668),(851,123159664312405),(852,3318111),(854,1842018978516606982),(859,67073766473773),(866,131951194325124),(871,60480052248614),(873,508950741915131945),(882,12885778485),(885,6912614447),(896,62128782958640),(898,60480052510807),(902,62129320009813),(909,8412422444675662381108),(911,60480052568151),(912,47830433693704),(915,1085491219684073617),(917,6789185535630768283700),(918,3911142141423495266380),(919,120410953269398),(920,5838782483),(921,127008090284164),(922,86321528971316),(931,508942496181723153),(933,131956026753228),(937,828724460621832244),(938,3210111799784886149124),(939,648564527977406486),(941,1153058959735447742),(942,140752589529233),(943,4026966036),(953,62129185497105),(955,46734613463045),(957,1153059506068365489),(958,8486398587000874836113),(959,55529364168745),(965,34156065546254697680699440),(971,62127776047145),(976,132506252345537),(980,55531042127892),(982,11953940565911384195142),(983,26391030702085),(987,56631157776466),(988,56631426146372),(989,630854),(990,47831507476500),(991,32038748090314436808876057),(992,46733271146521),(993,1819512527936544812),(995,3984951630216898715698),(996,47830903496724),(997,17181819091),(998,51682885484569),(999,4161183766),(1000,118761685926038),(1001,722987208006830026910370938884),(1002,84122774044756),(1003,32039854985043497118449708),(1004,60480052568134),(1005,16510730427),(1007,140753663484076),(1008,137455464095937),(1009,55531041751060),(1011,436884900734509078),(1012,9003056068993060470933),(1015,7248289851),(1017,3557064724),(1020,1153027619828146228),(1021,140750441873584),(1023,508962287257034793),(1024,4169455102501000265774),(1025,7896039713597162946600),(1026,84122639433780),(1027,105015844151461),(1033,508942496047505425),(1035,74357940935341591244529842),(1036,1652879343401680972),(1039,2150190453282059294599408634609668),(1041,4026966052),(1042,34156139364753438983716908),(1043,4161183782),(1045,54431530385428),(1046,1026926273861558336),(1047,1153027620231053373),(1048,88255274414892394825711620),(1049,633898146676441616215547707565),(1050,9445818464106941382829),(1051,14315123789751604518916),(1052,16845750444),(1053,35737685065760),(1054,67077793128493),(1055,1153027619828400285),(1056,436896995362414609),(1057,38487470710809),(1060,56630687965263),(1062,508960088904769561),(1064,508962288934813749),(1065,8523251542751781896334),(1066,508963387104108580),(1067,103915527053364),(1068,864795043981426740),(1069,55531042111558),(1070,1751958533525987372),(1071,73753035317191154129543332),(1073,382835108740366361),(1074,1837526928123928654),(1076,7969961798434873802886),(1077,134704671678662),(1080,2147688455),(1081,106115556941876),(1082,3557081110),(1083,75318694191126),(1084,5838544903),(1085,29139205824517),(1086,7674638263315883761806),(1087,9002857885867223064628),(1090,828746454142197769),(1091,436884902009708561),(1092,11953999126450703827014),(1093,62128917086216),(1094,9445818464106941358256),(1095,26391030841369),(1097,216195324652363781),(1099,62127104729096),(1102,8523413684433733386406),(1104,192420978090062),(1105,106115557081245),(1108,73752924623199418168090772),(1110,51682885287961),(1113,67077793423420),(1114,9076870067985173766183),(1115,1013428127484280985),(1117,62126970707985),(1118,436884902143983641),(1126,1022420481855488052),(1129,43985028849681),(1131,60480052453414),(1133,8449437545956878884916),(1137,846767450192248965),(1143,12885696576),(1144,267427088340627182875799044140),(1146,1153056760711856300),(1147,72543851184592903434584209),(1148,117572205417138685351731276),(1149,140753998561452),(1152,91812442480676),(1153,106115355779217),(1154,218254736023556),(1155,60480052543529),(1156,17181843631),(1157,60480052568105),(1158,1044962114592628775),(1159,283753167555133465),(1160,6577340475),(1161,140750441906352),(1162,508942496047636512),(1163,7584178224),(1164,16779108527),(1165,118208037281844),(1166,279250666902462485),(1167,5838979091),(1168,4160954387),(1169,113809923711111),(1170,17181818943),(1172,47833453936665),(1173,104463672156295),(1175,9445840983751459577908),(1177,137454927143102),(1180,47832111587335),(1182,6494033123002691993736),(1183,9224480054319940878486),(1184,59243416400319521383055493),(1185,14362091606),(1186,131948576514089),(1187,62129185767492),(1188,876604),(1191,132504104698032),(1192,35735805788177),(1195,3099287203109908037636),(1196,22542136057863),(1197,62129185398829),(1198,56629546958889),(1199,3288719382),(1200,118211594469526),(1201,3911092592479597609004),(1202,140753663434957),(1203,118761685434439),(1204,968358592548855860),(1206,463926291318824992),(1207,382828510462550021),(1208,508962287794004021),(1209,22542136057876),(1210,14026309640),(1212,8892375605649107067056),(1219,43985163067417),(1221,10256777048638680662034),(1223,1013429776952729733),(1224,454889953395154949),(1226,1085481321462112396),(1228,14905446628855168466976),(1233,56631627472937),(1235,1085464827512627252),(1236,9445840982105078423750),(1239,110620881945344067928195118),(1240,62129185620016),(1243,3172948079714691497988),(1244,1130504672546816052),(1246,35737148137504),(1247,8264825944947502260245),(1248,9445859000902171279566),(1249,8855121764102300934165),(1252,88255311515560969450618884),(1255,132506654875825),(1257,1319610221861216265),(1258,55531042029576),(1259,1108009217821393049),(1260,140744401281049),(1263,62128917299232),(1265,508966138030858257),(1268,62129319985231),(1271,1080950232232017972),(1273,7600914337965114785926),(1274,69217939977452939333476404),(1276,382828509992763397),(1280,140750441873565),(1281,7121298999747664085137),(1282,62126970576913),(1284,132506655170726),(1286,508962287592579113),(1288,17181302934),(1292,140754267545831),(1293,56628070391833),(1295,15101198529),(1300,1130530513351966886),(1303,1108004270019068039),(1304,46733606690841),(1306,81917643235378),(1307,8254898198),(1311,508967237542346769),(1312,15053052129185513529376),(1313,16175079640),(1317,56631627382820),(1318,14698602650),(1321,508967236401635369),(1322,35737685082148),(1323,8892253978219175354504),(1324,9445818460806795878576),(1326,972895727280881800),(1327,1108005919353659542),(1328,508960088569397265),(1331,123709487784083),(1332,247606143699950350403966746630),(1333,302088200883787143912926838834),(1334,8707750515283405938852),(1335,119861130412236),(1338,707149264137011284),(1339,923324245609709713),(1340,1008926177124515936),(1341,722987208486467894123423760388),(1342,1071984270166999238),(1343,62129655373895),(1344,1085495069048881318),(1345,4169428084752600719385),(1346,123709488111800),(1347,14905446628855973748768),(1350,454892702778335252),(1352,140753595891862),(1356,130303739011220),(1357,131957436235919),(1359,972895727280881799),(1360,3911142138674313543756),(1361,15436791910),(1362,55531914567716),(1363,8818485031718827982982),(1365,1918569482702643314692),(1367,1564844),(1368,14610298741271156154444),(1370,2400521),(1371,34156250045217882449068076),(1372,47832916992025),(1374,1130538760830238870),(1375,9076870059187202670742),(1377,1130538760897486998),(1378,7305658333200229924999),(1379,62129185521700),(1383,35738289086512),(1385,56628070391816),(1386,56629010014249),(1387,132506655170758),(1388,1108020212937572502),(1399,14610330271413866733609),(1400,3959857172),(1401,217710416535630),(1402,56630687957060),(1405,508967237810921513),(1406,10773132750418941878293),(1410,46732801286149),(1411,6308945939),(1413,968375085223280776),(1414,1040455223410622617),(1415,119989614055250158699036678),(1418,508942496182009897),(1419,218255205802004),(1421,224855832395801),(1424,14942326625993236824068),(1426,1153045214027899014),(1428,454917444138770437),(1429,262470492295757778017409187846),(1430,7248240693),(1431,508966136890007593),(1432,436884902144024601),(1434,62126769553453),(1435,47830433603591),(1439,436871705521192977),(1440,17181425775),(1442,59927746158624),(1443,8264825944944012353545),(1444,262462935623810849065494691844),(1445,35735805804561),(1446,382851053739630612),(1447,122105677222655503794348064),(1448,29140413947945),(1450,120409275211926),(1453,7969682573058819367045),(1454,15089945617330784911409),(1456,30225543832836829366861830),(1457,1463728157374275628),(1458,123709555335313),(1461,3763527633344072458260),(1462,51682885386247),(1463,35736879661073),(1464,436884902144081945),(1465,6936682918229880914004),(1466,132506655138011),(1467,1126013170231779475),(1469,3099161102320341663748),(1473,56628405936150),(1474,463918593932075033),(1475,32038415994872964826841092),(1476,1152978135294722073),(1478,14462751813578181165097),(1479,463926293466570784),(1480,28412966872728175315566596),(1481,10773348927599370608649),(1482,14905478176593689411616),(1484,12818505747),(1485,508963389520404559),(1489,495452589698629695),(1491,32039412019961108956758020),(1494,137454054727873),(1495,508942495577907241),(1498,59380540940373),(1503,1842018978986401800),(1507,1044962122311327951),(1508,279807394320928447888084844550),(1509,17593863946245),(1510,132506655170695),(1511,118761685827763),(1513,14362869824),(1514,554004883889045550),(1515,9445602264933327028381),(1516,8264789925498010206256),(1517,15033172055),(1518,118761685926023),(1519,123709555318929),(1522,7382818823),(1523,126457864577158),(1525,62129185660988),(1526,1824004580007124998),(1527,123709488152729),(1528,382835108136296470),(1532,508942496181952553),(1534,1076479072627450006),(1535,56627600588825),(1538,4362510372),(1540,8892375605650248040624),(1545,9445602264932790157469),(1547,120409275211918),(1550,218254735982601),(1555,262474421489152473253202247686),(1560,132505581133996),(1568,8523260514761362112552),(1571,140753998930110),(1575,2150175607069896738357763756990482),(1576,463909248888594464),(1577,97309530816537),(1579,14698602653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080911 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28a2285c1b306ad 0x8720f1c1e30786 0x77402882390366 0x102428582e480a3) (w 0x77c22f44098602 0x74c367445f87fe 0x1e41488ad28a17 0xf1c0dd84f68a1f)) (q (w 0xad62e082b48a23 0x15b4604883504d5 0xb6016808c84d7 0x17c42bc82ab0471) (w 0x23630286070702 0x15e411c81b710bd 0x181c2e185f10e96 0x9b626c860504da))) (q (q (w 0x3c00a80130835 0x1f641f386fa8a2f 0x16542b083a900a6 0x1e842ef872f154e) (w 0x17bc28b40538a2a 0xf9e2f284ed0c0a 0xea42b0810d0789 0x74c283850b05fe)) (q (w 0x14602882168a2f 0x54009800f0711 0x25e44468447001f 0x15b45ba83ff0572) (w 0x147c02d89608027 0x15b43e585e303ca 0x16b200aca190ba6 0x3c0f2c44d0aae)))) (q (q (q (w 0x149600a83bf0a47 0x134424a83bf0029 0x148c1ac8029088e 0x158449282fe89a3) (w 0x101406245038a06 0x2a6c2c682810196 0x22420d44058ac2 0x188c5a740838106)) (q (w 0x19642dd8a7a8837 0x1f5c33589e905b6 0x12b462742db956e 0xec45418681087a) (w 0x250c05286f50f0e 0xf72284c4b90a12 0x1ee4113452396ba 0xb7c26a8397017e))) (q (q (w 0x2fe01082c50b3a 0x82113c23f0a7d 0xd34212423f869a 0x12ac60285a3032a) (w 0x2fa293c8ef025e 0x4bc212834d008e 0x1d943ce879f08ea 0xdc205fc5270f06)) (q (w 0xa5c2d08411036a 0x167421e81c70316 0x1e1c3c68781022a 0xb1409784b90956) (w 0x2fe05f842717a6 0x85410d81bb0a51 0x6d60d9872a822b 0x18545488a110e1e))))) (q (q (q (q (w 0x2fc2558305024a 0x91c1a78ab68a4f 0x29841fd83710966 0xa5c2d084110326) (w 0x1e040e38af50316 0x1e1c3c6843d0a4e 0x91e477812f0956 0x10965ed84250f1d)) (q (w 0x6ec212835f0875 0x1e0c3d187530f36 0x2fe05f8305048e 0x1b640878b491025) (w 0x43443b42478eae 0x1096305893f080a 0x168a20dc9210835 0x17543e8810d0442))) (q (q (w 0x91c20d834d084a 0x21c443d859d087a 0x1bd43c3878d0312 0x12e416284970956) (w 0x2fc28488ef0bca 0x1d9451886f88443 0x88605f82210f06 0x121c49f877d155d)) (q (w 0x6e417642478bca 0xbec4f783890586 0x106e48d810d0256 0x27042bd8bfd10ae) (w 0x2e52212c5e50c02 0x2bc0d085f90d1a 0x276425d8701082e 0x277c24c84ad0c2a)))) (q (q (q (w 0x1bd43c3878d0312 0x23bc05f84b90956 0x172c2cb84848343 0x179430286070baa) (w 0x6fc2e5831a8877 0x10ec1a68aaf084a 0x1c4c48d8615028a 0x6843c180a50f1e)) (q (w 0x2fe05f84970442 0x3a0a2ca57001d 0x2c2a0d0c42916aa 0x164449942218116) (w 0x14f42e98329155e 0xc6e1e382a70a22 0x112c0f385130fad 0xc0c25684a5069e))) (q (q (w 0x8c162859d04a2 0x6820f3c5a3180a 0xaec045834d14ae 0x62c36c870f032a) (w 0x30142d1812503ce 0x79e3c3812f0f12 0x14410e80890711 0x404395833f0546)) (q (w 0xc142f0808f078e 0x9043e140518376 0x1a5c1bf837106da 0x25b410984a507ba) (w 0x144047c78509aa 0x8763c484ad0e1e 0x62c36c88050441 0x2fc0f38305043a)))))) (q (q (q (q (q (w 0x1c3a0f3c4ab0f0e 0x1860c586d900c2 0x129411b835511e1 0xc0c256842f18a2) (w 0x130c5c842218762 0x168c1f581c70046 0x1e24110818b180a 0x18410e4221825e)) (q (w 0x4bc0f387810442 0x12ac3c380bf0afe 0x4344b3843e80c3 0xb1a0c3c18700ee) (w 0xa6c33a866d171e 0x20ec18184a504c2 0xe220f3c1891662 0x3c1ef8451009a))) (q (q (w 0x6ec18d8035132a 0x23c10ec2bb078e 0x61c36c81e71236 0x15fc15284ad0e1e) (w 0x62424b8789017e 0x12ac3c380610dea 0x1c1425f87ac811f 0x8dc34c83f50d16)) (q (w 0x10bc62884ad094a 0x23c3c083b10d02 0x1e1c03086f50312 0x2fc2bf84ab0f12) (w 0x23e48d821c80c3 0xa62030c06111dd 0xd3c3e1844b1642 0x301419a830306da)))) (q (q (q (w 0x8e413a800883cf 0x60c041823b0826 0x3e41a6844b0c3e 0x13741e38021024a) (w 0x66c389878f0f3e 0x2ed210ec5a3180a 0x8743cd839704de 0x1d9419a8075180a)) (q (w 0x144389421d814a 0xc165898a80a3 0x1f0c12e89c90ce2 0x1a5c395865d0c82) (w 0x1ee42a7819b07ba 0x13545da8aa50e26 0x1e6c1cb84af094e 0x4bc10e830500a2))) (q (q (w 0x1e7405287650f3e 0x1e6c1e380688007 0x13d2028c76501da 0x1ee453c84d30aa6) (w 0x2c6c4324069881e 0x23c0fe40ed894e 0xe3c03480ed03b6 0xf1c0dd85e10636)) (q (w 0x2943c786f90f3e 0x2bf40ea40698f06 0x55c1ee81410cba 0x2ed455287b90a9e) (w 0xe5c25784a709aa 0xa9402880690f36 0x1e3c00184970df2 0x1e0c3ce8765014a))))) (q (q (q (q (w 0x2fc2bf80610f3e 0x1460718a5c8007 0x299c24880830b46 0xf3c022807c80c3) (w 0x1fbc1cf858707aa 0xa5c16382db0c56 0x1d441d8303050e 0x12bc19a8851094e)) (q (w 0x158c2d28ba680d3 0x112c19386790b66 0x168c2ce80e905be 0x2a8c42882c5180a) (w 0x1d437280610f32 0x4bc00180a5066a 0x1244028875e811f 0x23e432a40518106))) (q (q (w 0x17e40bd81af156e 0x38c23987f3094e 0x12443e8814b08ba 0x12bc53380830e1a) (w 0x1fca05fc3310672 0x19ac32a8687035e 0x9940ec80190c42 0x49c43a87cf027a)) (q (w 0xce419880bf021a 0x1dbc533870d00a2 0x23c3b58bd30ed2 0x11744b0408f8006) (w 0xb6a05fc10d08e6 0xb742a685bb0a1a 0xcd42538af106ea 0x2bc1da8ba681db)))) (q (q (q (w 0x49e193854d0722 0x2d8432683b500c9 0x19619a82db058e 0xd142dd83b51791) (w 0x194112850d0466 0x129c07680e9024e 0x19625785e5066a 0x10c414385670b19)) (q (w 0x6bc32a86690c42 0x12841ba82e1048a 0x1bf45f584af01de 0x49e19a84a70f62) (w 0x1c3416f834d00c9 0x28c42ce89c300d2 0xcd403a82c50b46 0xb6a032c0a5097a))) (q (q (w 0x3b45678333050e 0x1c3425780ef0942 0x49c03287990dee 0x1b9419a8075094e) (w 0x1960478003014a 0x16ec19389e908f1 0x129c16e82e10b6e 0x2ba034c4af00ea)) (q (w 0x20ac28240ed8bf2 0x162412f82630792 0x17e44b18ab7104a 0x1a419c80ed094e) (w 0x3bc38684af15e2 0x1dac3b4876f0de2 0x4f2032c08f00ca 0xa840c1802b0256))))))) (q (q (q (q (q (q (w 0xc140ff402b815a 0x544044813c80d3 0xc142488101153e 0x248c5f384ca8113) (w 0xc142488bef116e 0xc0328a670112 0x2c4095817c811f 0x49e42b89ef02d2)) (q (w 0x32c04e80ab0e95 0x11243a540ab809a 0x2582055c0ab089e 0x24fc0c185d500b2) (w 0x135c36540598bca 0x2abc1b58281052e 0x27bc0958059069a 0x2a411c41418e06))) (q (q (w 0x132402680cb0136 0x2ac1f482070ade 0x67a026c5e50102 0xd341af836b0632) (w 0x5ac04381748153 0x9a42b182028197 0x10440c9836b0a9a 0x32c09e4175852e)) (q (w 0x162065c91b0256 0x1b2c0a080cb0152 0x1bf425784a702ea 0x2a637486ff0e06) (w 0xcbc2fc84a70689 0x1bf425780a9066e 0x4ac02c40a98e06 0x29320bec9ef0283)))) (q (q (q (w 0x20402680ab0646 0xf541cc800a833f 0xbec0aa81350c8e 0x1fbc165831d0b0e) (w 0x6be49084a70bda 0x1bac33583ad0419 0x148c21886e103ab 0x2484140819f035e)) (q (w 0xd3459a836d06d6 0x38c4f781e902fa 0x204c2578949094e 0x258c218858c833f) (w 0x12bc2538949156e 0xe445a6858e83b7 0x76c41e854d0b6a 0xd3c1a6813906ce))) (q (q (w 0x140417e413986a2 0x15342db83910b16 0xd3c1a681db107a 0x10c40ea41e986a2) (w 0x7a4147852303ab 0x164086813901ce 0x252425385e50dc2 0xd3c1a68813095e)) (q (w 0x16d40578b2a8273 0x15340988113021e 0xdc40ed81e9107a 0xd441a784a71292) (w 0x7a60658058815f 0x2a40cf834d0272 0xbec0ec8b868273 0x4f4086801905fe))))) (q (q (q (q (w 0x246c370814100b2 0x5cc01a88a883fb 0x2abc1a482ed0bb6 0x1b7c0dd85e103fa) (w 0x2f920fec9211292 0x6be3f781af0b06 0x25240d781d512c5 0xa1c490836d166a)) (q (w 0x263c43e41af86d6 0x1345578179027a 0x32c19f815d00b2 0x6ec2f0891b02d6) (w 0xa1c0fe81af0f4a 0x4e459a836b0502 0x2a44098beb033e 0x2d2c06586e68273))) (q (q (w 0x1640a0810d13de 0x26c0268198833f 0xd240c282810dce 0x2abc1ae836d06d6) (w 0x2a409c819f069a 0x1f0c43881d68273 0x1641478367021a 0x1c740d7834d015e)) (q (w 0x17944a481390e2e 0x5f40f440af8152 0x5f604d81988273 0xd740be82ad0099) (w 0x2c5a026c139155e 0x245c3e1866b17da 0xd441b2836310e2 0x2fb460e813e83ab)))) (q (q (q (w 0x21c409fc66f0cd6 0x129c41241d7828e 0x1b820fec5f903d3 0x7f20ffc717009a) (w 0x75449081d706d2 0x1b8a101c337065e 0x7fc1018719009a 0xcdc19581d50e8e)) (q (w 0x1bac09f41ff865e 0x4fe490887106de 0x4fc0c2804d0dcd 0x1ec438e819f069a) (w 0xcdc19781ff0f66 0x23c05480af0656 0x1d2a047c0650006 0x4b402a8c1716ca))) (q (q (w 0x2f7c0d7834d11ee 0x204c20583f30e6a 0x1c343c880690dee 0x1bdc10180a50f32) (w 0x1c343c88069092a 0x23c3cc8aa30f2a 0x23e0328003014a 0x1bc453380890e15)) (q (w 0x188404b81da8113 0xeb40738648812f 0x28141e9813b076a 0x32c36a844100ee) (w 0x1640a0810d13de 0x1c2c253876b069a 0x2a6044876f0ed2 0x2c1d684310eed)))))) (q (q (q (q (q (w 0x55408986470d2a 0x17b4165831d05f6 0x309c1e9400b9242 0x2be2208077140a) (w 0x25c026825d10b1 0x2adc5f280af0daa 0x1c2c054800b1242 0x1dbc04484af094e)) (q (w 0x28da005c76b0ed2 0x2abc2fd8059021a 0x2a4005823b0a9a 0x1784019400b8ede) (w 0x4f43b38bdd0376 0x299c248845b0ea6 0xcac3b786f10706 0xf3423940338016))) (q (q (w 0x25e02686d48113 0x4404b84a7015d 0x106c02c8aaf0476 0x178438580a91242) (w 0xcac019870d0ece 0x2f4c3b4876f0016 0x194001808f0ed6 0x4e41a48aae8017)) (q (w 0x299c0284011809a 0x162c28083908067 0xd341b38bc90bf6 0x4c443a87cf03b2) (w 0x1d7c07280eb03ce 0x1e2401986f5058a 0xcd43c385e50f1a 0x22dc1e084e68067)))) (q (q (q (w 0x12441828bef024a 0x2c3b0803300a3 0x4e438740658006 0x23e36c8033069a) (w 0x204c36c80110e1d 0xcc3c680650dea 0x46001800b0ec2 0x23c02c810d1695)) (q (w 0x13436c4065869a 0x1bd438780650e8e 0xcc008832b00a2 0x2c3c687610006) (w 0x1cb45838ba68023 0x1eec0ba81c71092 0x1d7c411802308ca 0xec43c484bd07d6))) (q (q (w 0xe543c687870f02 0xcd43c38781097a 0x22242a68b628067 0x1eda026c4410822) (w 0x11942fd872d0b6a 0x1340e384390b02 0xec43c48ba30ac6 0x72c46b4051872a)) (q (w 0x71c0458585022a 0xdac14082970db2 0xe5437a830500a2 0xcc3c3878d097a) (w 0x443c080030ec2 0x119433f40518016 0x2e6c26a85450aca 0xb92032c3b10e3e))))) (q (q (q (q (w 0xe5437a8305100a 0xcac03287850376 0x1e040198051065e 0x1e243c3878d0022) (w 0xc25e800b0ec2 0x259411f83e68017 0x294005860d0ebe 0x13f2008c003066a)) (q (w 0x2d5460b85150246 0x18344b2860714de 0x841a6803389da 0xcd43e0875f0dee) (w 0x2c008840b014a 0x34c00540118006 0x28412d40518006 0x6cc2f7800f0aae))) (q (q (w 0x183427688f50c0a 0x111c52c40658bca 0xf1c0dd8243001e 0x29b418d408f8c1a) (w 0x25e0d982af0aaa 0xca2054c5f91769 0x35c4c540af8c1a 0x18ec165831d05f6)) (q (w 0x1ee42fa8af312c6 0xe5c26a8bb50dd6 0x25c1a686fb06d6 0x1bfc052834900ca) (w 0x2bc37482af0476 0x32e05486fa815f 0xcac06580970651 0x2c30686fd015e)))) (q (q (q (w 0x14602880110006 0x5542f682cb0639 0xa6c33a86450cce 0xbe42de87a8815f) (w 0x257c12f87a50262 0xdac0c280af0dd6 0x25c1a6892106da 0x17942bf892f00ca)) (q (w 0xabc11d8949094e 0x183400880510652 0x1b32032c00b0006 0xe5c28a8a4b02ae) (w 0x1834623808f0e2a 0x61437580ae8197 0xd34490836d06d6 0xabc03287170196))) (q (q (w 0x129c4a483290476 0x44005860d0afe 0x14602885e50006 0x315c032c27b001d) (w 0x32e30680af92ca 0x32c38b80a90e29 0x1441958329012e 0x44001800b0c1a)) (q (w 0x180c00e897480a3 0x1cac2a389b91392 0x2bcc0cd81010cb2 0x292c3dc85430816) (w 0x1e441cb84d5176a 0x1e54306830500d2 0x12545214069814a 0x440288aa300d2)))))))) (q (q (q (q (q (q (q (w 0x1c3a008c00b0006 0x44001800b0196 0xcc5cc8b7a80a3 0x8c205812f0f02) (w 0xfac19a8c050ebe 0x6d429c40338f02 0x2d045d14069860a 0x1a42054097869a)) (q (w 0xce30689090066 0xcc054cb890de9 0x1e1c02887810762 0xc005860d0022) (w 0x2f4c065870a8023 0xe001800b0022 0x85a005c2ab0ced 0x49419640118396))) (q (q (w 0xc019c5e506b6 0x1a1c5e4846e80a3 0xb14253875f01d2 0xaac14f83b88197) (w 0x14e206bc37b0502 0x44e1bd82ab053e 0x1bac4b1411586b6 0x2bc4076833903fa)) (q (w 0x1e8c37c89bf0f82 0x44a076c4ab0f3e 0xd6c180871310e6 0x3b607681138956) (w 0x14407684ab0f39 0x2ec3fd40ed8006 0x4c630782b9025b 0x10ea09cc00301da)))) (q (q (q (w 0x4e409ec49706b6 0x3b600180ed0c1e 0x1844439800b0709 0xaac238400b8602) (w 0x4e630283810be2 0x15841958be50195 0x12bc1ad86070272 0x184438186fd0dfe)) (q (w 0xcac1ad81388197 0x1844065813f8f82 0x5561808a848197 0x3b417185e50196) (w 0x14c03240cb8006 0x1f3c413810d0396 0x1ba44b28c13069a 0x8b415c86110dfa))) (q (q (w 0x253a029c2e31862 0xae402987c10656 0x14e00180ed0196 0x41c246802d0429) (w 0x6cc3fc837d0812 0xa4180800b0686 0x14c00182b90c22 0xc07680cb1862)) (q (w 0x14e2b08932805b 0xaac14f86831072 0x1fca032c37b0502 0x5ec445801d0036) (w 0x72c04182148037 0x63c5bd8875019e 0xde4411875f0336 0x32e05d812f0656))))) (q (q (q (q (w 0x33e2f28ac3048d 0x2f9c076c5d50909 0x26420280cd0c16 0x33c09583ed010e) (w 0x1b6415b835b0c32 0x125c37a870f030e 0xc3c6843d00a2 0x14601687830bca)) (q (w 0x14430781310279 0x2f3c17340518006 0xd5c3be81b310d6 0xadc180887306f6) (w 0x1bd40c386d90e1e 0x14401484970f06 0x13ca028c02d0006 0xc9c1958be51166))) (q (q (w 0x181c2f481390ac2 0x1e341628bad06b6 0x1c3a067c6110bca 0xb8c37a80cf08fa) (w 0xc02887870bca 0xc0288155005a 0x14605282f2805b 0x1c3a067c02d0006)) (q (w 0x53c0a8812314ea 0x10f41e980630176 0x2ac2091c3b10f06 0x1bd454184db07f2) (w 0x10f457a83d30246 0x48e1d887830f12 0xae4307812d0151 0x1e041d881230f1a)))) (q (q (q (w 0xc24980cf0f0e 0xd5c5eb40cf805a 0x184441f82ab053e 0x1844054840b0176) (w 0x2a8c03380a50762 0xe0168003019e 0x24fa016c297147d 0x2943cc4067821a)) (q (w 0xd2c26083028153 0x301401182c5057a 0x6cc23040cf8b46 0x82425b80c28247) (w 0x172202ec05d0372 0x102a061c4a7082a 0x2c413f412d8a72 0xe242ba82a303ba))) (q (q (w 0x6cc0dc8539155e 0x4c6052878e8163 0x45209cc2b706f5 0x45638788730602) (w 0x1152005c00b0e1d 0x334211825b0806 0xd3c1b9413d8136 0x176413b414f8e02)) (q (w 0x1e6c18387a282a3 0x5561e584ab0eca 0x1854136823f0b45 0x11d42f184d9178e) (w 0xefc0a841578eca 0xc1c3cd4151978e 0x12ac3b287a302ae 0x1cca0aac00302aa)))))) (q (q (q (q (q (w 0x12ac21341578032 0x13e20aac15502eb 0x1f4415f85c70a3a 0x1a4c0de812502f7) (w 0x11c534419f8922 0x5cc11d8347008f 0x93c27b80350642 0xcd407180e90336)) (q (w 0xb1437485a3180a 0x67c00183cb09ba 0x13641e58bc702aa 0xc1c38a419f8006) (w 0xc1c37d41af85aa 0xb2433e41af835e 0x168c6028335036b 0x6bc3d582c5072e))) (q (q (w 0x28c40aa8003033e 0x146c1f180bc833f 0x21d438581cb01fe 0x20c0de817b021a) (w 0x178c53384910d26 0x2f626c83cb178e 0x10c01380bf0719 0x1bc418b80ef10c6)) (q (w 0xb1427f84dd017a 0x9c16c8766804f 0x554001819f0ede 0x8ec2258046804f) (w 0x93c27b80350642 0x66c03a8a3501d2 0xf2c60283350b46 0x2943ca800309ba)))) (q (q (q (w 0x9c5e9840b058a 0x11c1838790808f 0x2940138bd30f32 0x3e41ef83e0804f) (w 0x4341a68b550342 0x66c3898875104e 0x2f341ff8c050956 0x9c50481cb05a6)) (q (w 0x12ac37c40478006 0xe5c0da4047808e 0x30142d184ab0f36 0x28c40238335058a) (w 0x11c2558764808f 0x1134007404782ea 0x28642e9826b178e 0x2b5a03acb750c1a))) (q (q (w 0x2f63068bcd164a 0x2f43c882c90f8d 0x29419a8c050b46 0xffc02382c500ea) (w 0x1d45e98003004e 0xc01383ff008e 0xaac41c860a804f 0x77c45180bb06f6)) (q (w 0x42023c5e30a32 0xd5c41382ab036e 0xa045ec4011869a 0x15e4451837b0272) (w 0x136405d80470ac2 0x2ec1e580110796 0x1be40ab80428023 0xb643cd8011092e))))) (q (q (q (q (w 0x13fc25587a30e26 0x9c02880270006 0x177c0a1800e8023 0x42021c56d0c1e) (w 0x4601380030452 0x11e5e3835b04d9 0x14638182d90df5 0x184400983cb027e)) (q (w 0x4405a82e30bc6 0x11a05ec003004e 0x4c171805109b2 0x184409f85e30c22) (w 0x9c00880b50bc6 0xbaa008c0bd0006 0x117c3f48239059e 0x13640d681bb0bc2))) (q (q (w 0x2ad403e401387fe 0x10642a481930356 0x7442d8a7f075e 0x9e1cb83150862) (w 0x332023c8190ad5 0xc62028c09b055a 0x157438986dd045a 0xa9c2a184070822)) (q (w 0x6ec2f084f50fd2 0x4400184d90796 0x1f625587a30eca 0x75432a83bd05f5) (w 0x1be42dd8023017b 0x1fbc275833715fa 0xe5c314830509ca 0x1e6c3a9854517d6)))) (q (q (q (w 0x1d943d1801100fa 0x178c4d4407d8956 0x117c2e98918817f 0x1f6c11c40f98bc6) (w 0x15b426c81ad08be 0x3fe00185e30022 0x29f40ef88570865 0x4e61ff856d1502)) (q (w 0xffc15181df0435 0x2440af8968827f 0x4fc39582390372 0xf0c4ea80630246) (w 0x1c4c08081390752 0x3a091c3ff060a 0x5dc2438a5f077e 0x6fc12d83250aae))) (q (q (w 0x215c0d982af013e 0x1c4c07c85390e66 0x3fc3cd8123092e 0xc2f1801100fa) (w 0x10a03ec1750956 0x183c2b683ff111a 0x44c03e40438572 0x4ac562407d8022)) (q (w 0x2061e181e10102 0x19a207fc9190a71 0x6ac32a89d3062a 0x1d4c38e41138046) (w 0x4341d341238e2a 0x72c17c82fd069a 0x2416185d70bba 0x95c1d2803105da))))))) (q (q (q (q (q (q (w 0x1fa4203855d049a 0x6ec2f084f509f2 0x2600184d90796 0x1b7a018c3051619) (w 0x38c38d89510102 0x37c0d980fe827f 0x17428c414385ca 0x246436f84351372)) (q (w 0x204c557857903be 0x50c195834910ae 0x178c3a986fb027e 0x254404086e680bb) (w 0x2420aac0e313de 0x24644dc81e30372 0x5540a1834910ae 0x17602e87031236))) (q (q (w 0x50e38187530df5 0x1d9a02ec05d0245 0x17602e8c410ea6 0xcdc0138023045d) (w 0xe5c5f58629158e 0x82c17640278df6 0x10d428c85c30bae 0x2abc2bc81df1232)) (q (w 0x1b7a091c5e30a72 0x1c5411680930632 0x1b7c4c7802a8127 0xcac0f188130122) (w 0x14e455781231232 0x315c48d813f0126 0x24740eb402b8e2a 0xcbc0ea80e70b76)))) (q (q (q (w 0x2fac3148947066e 0x3cc013802b072e 0x103c5df83dc804f 0x1b9c3a58077030a) (w 0x8b40b983190142 0x2b4373402b8246 0x83c4ea827f00ee 0x10d428f85190752)) (q (w 0x215c557857903be 0x315c0aa802b0692 0x1eac25784a70e3a 0x3cc2f180270e06) (w 0x2b1c07b8112804f 0x12bc5f584a70c52 0x31043b3882d0de2 0x3cc25e805d004e))) (q (q (w 0x4400180090062 0x1fa454c402780fa 0x13e4203855d0816 0xf2c0dd85e109ea) (w 0xae008800309b2 0x6ac37b85bb0179 0x182440184e50046 0x1d4c1cb8629066e)) (q (w 0x442a287ef17d6 0x2f4c3cc802b0f22 0x4a013c0a5004e 0x178c504808f0402) (w 0x5c4205401396ea 0x1d6c12c8323063e 0x223413585a70826 0x4c111800f089a))))) (q (q (q (q (w 0xffc5ba860d00ea 0x4400180270ada 0x2a1405a401380fa 0x4403e80130602) (w 0x16840a7802c8023 0x18c2009c29714c2 0x8c07a819510ba 0x21c43118b94804f)) (q (w 0x8ec0d480270312 0x178c27f83ef11f6 0x8c3c687890006 0xcd430a8c050b46) (w 0xae00887830ec2 0x1c041a78b4506e5 0x29844f1802d098e 0xb60c582970886))) (q (q (w 0x33c0d381a9004d 0x20c0b481488063 0x49430c806502fe 0x1e343c180bb06b6) (w 0x4438780110056 0x198c145861c80bb 0x12b455889de80cb 0x280406580d680ef)) (q (w 0xd6c00d843d0176 0x1c3c2f1843d0766 0x1743c080110006 0xac008878d0f06) (w 0x56c09e823880bb 0x228c5b98171006e 0x26404380c5015a 0x1b6415b80810e66)))) (q (q (q (w 0xac0018497030e 0x1e0c02e86f50e1e 0xf645b6402b8022 0x21d41328665166e) (w 0x45c55c80eb01ca 0xb14015878116d6 0xc27f805d0dea 0x295a015c0110f06)) (q (w 0x104c28c80570116 0x1f6c21a81a10306 0x4940ca834d02a2 0x1c3c2d18c05025e) (w 0x1d842f183ff0ada 0xc01580430022 0x85c48284e0806f 0xd441a782810cd6))) (q (q (w 0x62459881970606 0x8c01b86f50616 0xcd460285a30336 0x1e0c3c480430ec2) (w 0xc01583ff0022 0x301401885a2806f 0x1e0c3c4800309fe 0xc600880370f02)) (q (w 0xae430780950e1d 0xac09780310ec2 0x54c37a40318022 0xdc3c080310087) (w 0xc01583ff0022 0xb8c03087608057 0xe6a018c02b0022 0x46c59685b50582)))))) (q (q (q (q (q (w 0xcd42a2895b1166 0x8ec01a8320806f 0x1e2412782bd09ee 0x1e14071819b06c2) (w 0x29543c085a30816 0xdc3c283cb058a 0x1e2427f833501fa 0xd63c0812f0f1a)) (q (w 0x1f843fd877b0119 0x2ec30885e306b6 0xc01880350ec2 0x242018c0110056) (w 0x27420681590a3a 0x2f1c007824f14ee 0x20462b84d90796 0x1a941438620806b))) (q (q (w 0x17ac55084b1082a 0x256c4598393165a 0xd43c289710a8a 0x38c36c8c570d3e) (w 0xd8419a85a31026 0x1c3c3c684bd0f12 0x181c222808c806b 0xd43b0861106b6)) (q (w 0x1c3c01580030bc6 0xd600880310dea 0xb1452a80370895 0x19cc1e5826c806f) (w 0x1d8423b86110f0a 0xb042da86b7006e 0x39443a82650cca 0x2dac08b834d01d6)))) (q (q (q (w 0x1bd401a87811572 0x178c27f82c50062 0x1e3401587890006 0x104c41940318022) (w 0x178c3ed87df017e 0x18345ba83ff0ada 0xae001802b0062 0xc38783ef00d1)) (q (w 0xc600883610056 0x26401e80390631 0x4c39986d9010e 0x1e0c00184ff092e) (w 0x14e40d9823b0022 0xc438783ef0056 0x443c6800306c2 0xc608a87608027))) (q (q (w 0x4e008802b0026 0xd61828805023d 0x2f2c438806500ed 0xd437a81170312) (w 0x1e24249802d0db2 0xb63c187810f1a 0xd7c05682a104fd 0xb201ac57903be)) (q (w 0x4c015800309fe 0xac00880310022 0x14e442b817c8027 0x1b6404080350e1e) (w 0x243c2878d0ee6 0x44001802b0026 0x9f4104827e8013 0x246421a85191372))))) (q (q (q (q (w 0x4042bc81df06be 0xb618285e300d2 0x2401580030e1e 0x12dc0cc40318022) (w 0x14e442b82ad0136 0x2d2c36c840b006a 0xc01886f5022e 0x243c080130056)) (q (w 0x2c3b040098022 0xac00880130012 0x48407082388013 0x2440d9845f08d6) (w 0xc1422d82e50866 0x3e442b400b8202 0x40409c83c30016 0x178c0158009060a))) (q (q (w 0x21c028400b8006 0x286412d86d90b36 0x6fc04f8857030e 0x3e420982390162) (w 0x125c3ed891b0e66 0x1e0c387800b0dea 0x242b683ff00ea 0x4400185e30056)) (q (w 0x1c3c01680428017 0x24005878107fe 0xe00880030056 0x4341d48abd0c09) (w 0x2b545c18507069a 0x22144df40098bca 0xa4c2d1810d15a6 0x12ac3ce87a31706)))) (q (q (q (w 0x2e001836103d6 0x121c2ea83a908ad 0x223a008c5e50912 0x1be43e0822b050a) (w 0x74c56a8b510066 0x1e8c3b28131058a 0x2c255879f0f3a 0x43402c400b8006)) (q (w 0xc56a8b83069a 0xae08680108027 0x4940a6402d9706 0x1da40f585a301c6) (w 0x1da2018c2e30922 0x1bf41868a31150a 0x2c00180130062 0x67440f85a28027))) (q (q (w 0x2b4c42a8041003a 0xa4c16281d31706 0x2a8c3cc87950ec6 0x2c0528013016a) (w 0x99c189400b8006 0x4e341870103ea 0x2fe407480f10301 0xc616285a316a2)) (q (w 0xce0018293128a 0x2ddc39783c3070d 0xd63a585ef0e96 0x244201bc2270455) (w 0x70c4a0403987e2 0x81400b83a3010a 0x1b7405680a70472 0x68416c80fb0f36))))))))) (q (q (q (q (q (q (q (q (w 0x49430f81830c32 0x12ac3b2871306b6 0xcc001800b0bc6 0x223c08786a0802f) (w 0xdec140803d97e2 0xcac518876506b6 0x12ac3cf86f90f82 0xc00b8b05061a)) (q (w 0x10e25587a2802f 0x7ac5864017802e 0x5c005805185c6 0x2414577400b8006) (w 0xbc45788bf1007a 0x1bc43b580ef0f82 0xc340198a85058a 0xce00b80030016))) (q (q (w 0xc345188a850edd 0x5c019800b0e06 0x294353800b8006 0xa4c3ca8030802f) (w 0x29400b80b50ec6 0x2c05480030016 0x2dc1a680528017 0x19c00bc1d305fe)) (q (w 0x125c39940318bca 0xe74061403385de 0x21545698565003a 0xf659a82930a16) (w 0x7e417f80411555 0x2c54197803c8083 0xe7411d81e8807b 0xf41a7835108a6)))) (q (q (q (w 0xa4c42a8ad3003a 0x1e7c01487650c2a 0x41447182ec80a7 0x1b1424b8a2e80af) (w 0x170c2ea85d700ae 0x21cc1ad80311236 0xa4c50d40318eca 0x1be4389803100af)) (q (w 0x1794005879d00a6 0x1b72018c4ab0006 0xfbc07d871301b6 0xc42f2800b0052) (w 0x30a029c0030956 0x17619b832f0bf2 0x1861498147122a 0x23ea032cad905d9))) (q (q (w 0x1c4c10c83ef0066 0x179400580030c2a 0x3ec03886dc8067 0x179400184970e66) (w 0x14c019800b10e6 0x12ac38984ab0062 0xea403188968063 0x121c2e7814b0dc2)) (q (w 0x4942f280110912 0x124400581010006 0x42019c03114ce 0x246442b4053824a) (w 0x171c2ee802f05da 0x1b143e8814b0baa 0x299c2488101153e 0xcc034c12500cf))))) (q (q (q (q (w 0x1c5a019c0310016 0x1de24881250022 0x11a40b2891913e5 0x2d6c43483bf0baa) (w 0x40c5f789d7024a 0xc03b8693001a 0xc42488a670bca 0x157a019c0330016)) (q (w 0xe0203bc5e10692 0xbb41ab819b18a6 0x1f62f0887300ee 0x2062bb83bf0789) (w 0x1fa2041c3570191 0x178442b8319119a 0xd041ed851c810f 0x662045c9ef070e))) (q (q (w 0x27405680a710ae 0x1072046c1a10306 0x2abc2ff82ef0c7a 0x23648d85e5011a) (w 0x66c1a681410115 0x215401e8c571236 0x1bfc37e86f10286 0x86420085e50016)) (q (w 0x21a047c0030066 0x21e045814106be 0x1b843d28c571236 0x1d4c1088ad30336) (w 0x10042f2800b00f6 0xa4c03081850432 0x23c0018033128a 0x128c04387668117)))) (q (q (q (w 0x2ffc0e9870d0336 0x22c3b48c571236 0x17940058219011e 0x21e00184010066) (w 0x9c41c381bf0a71 0xd6c48981410c0e 0x1844439891b175a 0x21e018800b010e)) (q (w 0x1c2c1498a1b0e2d 0x43405b408b8dd2 0xd34303856100b2 0x22c30887170a2e) (w 0x21c00180310066 0x294c04481fa80b3 0xba42b0819b01c6 0x177422e893305ce))) (q (q (w 0x27d2043c2930baa 0x240428f408993de 0x21c17385ff0336 0x21e14985e50bba) (w 0x132444e809b018d 0x121402a805b009e 0x179404382f5091e 0x1d7401a40558786)) (q (w 0x15404440358102 0x1b1202ac5e109b2 0x24644dc81e3038a 0x246c1a48857024e) (w 0x34095803480b7 0x1b2c02d808900aa 0x1bc40a185e10612 0x86402c80310016)))))) (q (q (q (q (q (w 0x2462006c0030066 0x15642b81271372 0x4344b085c7010d 0xb944f784210786) (w 0x8440cd807b119a 0x10844dc40818526 0x15e41a682f71266 0x2041958857162a)) (q (w 0x1ec44782110336 0xc14980590016 0x37c17780fe8103 0x2582043c9ef0d8a) (w 0x10841e1810d0076 0x249201dc2e513de 0xcac42b8b150af2 0x844040819b0076))) (q (q (w 0x164005829300f6 0x3400180330432 0x59c227840c8103 0x17c0b1800f05d2) (w 0x17fc27784f1059e 0x146c44e8a290aee 0x7040fb81cb0a3e 0x1ec2f2803b0336)) (q (w 0x205a02fc5e109b2 0x13c44e80ab059e 0x7dc01a82810396 0x66c0e081c50422) (w 0x16c01d808900be 0x13642f083090daa 0x95403d87530ece 0x179410c800d0102)))) (q (q (q (w 0xc402c8003097a 0x6c2006c0330016 0xc3c486404f86b6 0x36444789870b1a) (w 0x258202dc2950882 0x6fc36283c30256 0x17e48d8bad0baa 0x179400686110106)) (q (w 0x36005803100b2 0xbdc00c84831629 0xb4409d86c5021e 0xb9417380e3020e) (w 0x1ab420a83dc8103 0xbdc4fc813b073a 0x2041958b15069e 0x7440e6819b094e))) (q (q (w 0xa4c2f0888f0422 0x1d4c38c870b0e2a 0x34374807b095e 0xc01982190016) (w 0x184402786cc8103 0x184404185e500b6 0xcc2f286e90102 0x2c01880590006)) (q (w 0xac00b400d801a 0x5c1d480ec802f 0x10a00bc5e50a0e 0x1244029402b801a) (w 0x25645f689728063 0x106416589628067 0x10e285895d05f2 0xa24240803306ce))))) (q (q (q (q (w 0x13e0e9888f0506 0x1ecc3d880310e06 0x3401580690063 0x3438e80030016) (w 0x120c240888e80a7 0x25bc01980e7150e 0x15401d403392e6 0xd42ec808c8077)) (q (w 0xe1c1e1812b12c2 0xbc06640359236 0x72c01a8099131e 0x66c10881f70502) (w 0xcc0c286e70076 0x1c7462b821900f6 0xc015800b0062 0x1dbc02987030f66))) (q (q (w 0x21cc489402f801a 0x1ec56982810e3a 0x1c72018c0290e06 0xc43d8808300be) (w 0xac25e802f053a 0x2c00185e5001a 0xae05286a7001b 0xbe0c4890f1179)) (q (w 0x1e540a3805d06e1 0x29405a87630526 0xc6006802b0006 0x105425780b90ca5) (w 0xd941ce84a7165e 0xf400e834f06a2 0xce149885515a6 0x199c33684310f2d)))) (q (q (q (w 0x1e4406c818d0c9a 0x129c5f5834f06a2 0x12bc0528795162a 0x7e45c981f4806b) (w 0x30c34c81cd0cb2 0x18a2029c4a7082a 0x14c0e685d10082 0xcbc2fc84af0186)) (q (w 0x1e5401a8365066e 0x1e4c2f18293014a 0x1e5400580310066 0xac05a8763097a) (w 0xc6001800d014a 0x10542c584af008d 0x106452940338526 0x200403d843107a6))) (q (q (w 0xd3c1a880570066 0xc43ca8b15094e 0xc05280b50ec6 0x14a019c00d0056) (w 0x10542578699161e 0xfc2fc8293094e 0xf44908793010e 0xcac1b28337065e)) (q (w 0x102c1f987350066 0x4bc10c8061030a 0xac05a87630062 0x2c00180a50f2a) (w 0x2e00680a9001a 0x1e0c24b89671099 0x3542df400d8dea 0x19c407a85e907e2))))))) (q (q (q (q (q (q (w 0xd443d786370c0a 0x243e1834d069e 0xb145d78bf90b46 0xae14985e5141a) (w 0x1e1430085d700ed 0x10f434189b10ac2 0x17943c681011522 0x1e2409781250056)) (q (w 0x2c3c6870f0526 0xbc37a402b8006 0xd8414986150056 0x2c3c180030f1a) (w 0x63c0f788748057 0x17e40e7875f1046 0x10f4341858f0ac2 0x70c042813c805f))) (q (q (w 0x228c481823904f2 0x29c056861f0c32 0x1c3c092835b0306 0x1d842f280d90db2) (w 0xc005878d0056 0x1f3c06886a08063 0x1dfc23b8a8d104e 0x6c36980310f0a)) (q (w 0x1e2401482c5087a 0x1e3401587610f06 0xe2018c0030016 0xd4c0e8862708ba) (w 0x1f3c43a80e5090a 0x1b4c09d83a902da 0x1ec426802d021a 0x179424b800d087a)))) (q (q (q (w 0xb141788b510056 0x1e343c180310dea 0xce00580030f12 0x1c3c03e837705d9) (w 0x38c5e781c511b6 0x4a409d83a90d8a 0x1ec426810d0256 0xac3b08497001a)) (q (w 0x11d4019833b0bc2 0x1e343c180310dea 0x20c2006c00b0006 0x126c1de81330caa) (w 0xb402887868057 0xc005800d0922 0x168c0728180805b 0x2a143b0829317f2))) (q (q (w 0x341628b510f12 0xb437a82f1061a 0x2c00182c50f1a 0x1e1c033870e805b) (w 0x3424881250022 0x46001800b005a 0x1c3c0cd803b0f0d 0xa4c10c821115a6)) (q (w 0x1ec3c6802d06c2 0x2c00886f50006 0x4dc34f84ce805b 0x18445d685c30bde) (w 0xc006802d0ec2 0x3600580110dea 0x28a008c1111481 0x3f41a784b51706))))) (q (q (q (q (w 0x8c5c88161031e 0x168c602833517f2 0xb61628b511272 0x26c43c284d9005d) (w 0x1e1c21e82c51272 0x24e45bd847e805f 0x7b44114031858a 0xc448f8731006e)) (q (w 0x1b4c3c385e3005e 0xb421e801b047a 0x343c08783025e 0xc00587890f1a) (w 0x228c05688528037 0xd4c18889031406 0x445a881890ec2 0x1b6438781cb039a))) (q (q (w 0x21041a688750f0e 0xc3455c8117170a 0x1e24162801b0dea 0x1e0c3c080030f1a) (w 0x2c1a008c00d0016 0xd3c0c0839d0026 0x52c086862f0462 0x13640e7806300e6)) (q (w 0x1e1c2b087850bc6 0x124c3cb8b2f1362 0x1e2421e82d70d06 0xa4c08086150f02) (w 0xa43b0878d0e1e 0x2c3c180030022 0x5740b54013801a 0x1bd408b87e68037)))) (q (q (q (w 0x99457d87d2805b 0x19741bf87af04d2 0x65c5208571066e 0xbe14988bd0312) (w 0xeda018c8730e1d 0xfac45687310982 0x29aa019c11703a6 0x3741fd8bd508ce)) (q (w 0x1ebc4ab83ab039a 0x14ac3cb89b10b1e 0x1ef403d82b1111e 0x4408b85f3087a) (w 0x1e0c00986f50066 0x1e243c6800d0f02 0xd4a019c0030016 0xd617f82fd0596))) (q (q (w 0xeec2f6854b14d5 0xdc1a984670b3e 0x943aa862f12ae 0x17cc21e83ab07aa) (w 0x1c8401a81d103a6 0xa3401a81ed03e2 0xbc08b8033050a 0x1e0c00880130dea)) (q (w 0x1e04001878d0f12 0x1e2a008c00b001a 0x1aa458383d70932 0x3f41a787c3000e) (w 0x1e19a8bf9180a 0x15842c6842d143d 0x18441ad80138c0e 0xb145a880070ec2)))))) (q (q (q (q (q (w 0x1e0400884bd0f12 0xc005878d001a 0x161c1d083d4800f 0x185c59686890a96) (w 0x7cc413873106a6 0x1d7c411802303da 0x24e4489832b0ffe 0x343c08789058a)) (q (w 0x184414682850502 0x1e3400382930ec2 0x1e008800b0006 0xdca011c07903f1) (w 0x134287854d0832 0x1e241a784110326 0x1e3400380290ec2 0x11ea012c00b0006))) (q (q (w 0x17ac597841508da 0xa4c41e854d0b6a 0x2c01286f4805f 0xce00f88ba804b) (w 0x1e2401985a90045 0x2cd41b5891f065e 0xa43b08293004a 0xc3c6800d0f02)) (q (w 0x8e00586f5000e 0x9608c889303f1 0x24ac13c403385ee 0xcac03880358faa) (w 0x1c3c0c68735122a 0xa43b084bd0f1a 0x228201bc6d90dea 0x192c01b40398e02)))) (q (q (q (w 0x44001878910ba 0xa43b0834d0046 0xde00586f5000e 0x105401983f70d31) (w 0x153401785eb165e 0x12f43c48037107a 0x1bd401487610526 0x343c08011000e)) (q (w 0xde001800b0f1a 0x734327802505fd 0xdbc1b5849f031a 0xa4c0118037166a) (w 0x1e2437a80290ec2 0x343c08011097a 0x1c001800b0f1a 0x1bc3d787208047))) (q (q (w 0x16a401c8b06804b 0x1f0c354834f0526 0x188a01bc117005e 0xdc39881f910f2) (w 0x9408b802f0f86 0xbc012862f0526 0x4a017c1170526 0x8c01787610c22)) (q (w 0x1e340068781097a 0x4400580030f12 0x1af44d74013869a 0x186c10f854d03a6) (w 0x18bc17f84170096 0x4c49487cd1242 0xc3c68789004a 0x2c0068781022e))))) (q (q (q (q (w 0xc41c040138046 0xa043088007069a 0x8c01787610026 0x1e340068781097a) (w 0x4400580030f12 0x19bc3288190800f 0xbec31782cb1796 0xa1414a828d000e)) (q (w 0x8c08b802f0026 0x1e0400884bd0f12 0xc005878d001a 0x2e42e8836800f) (w 0xd441a78667171a 0xb3406882fc801b 0x4e09989b68023 0xc942b089070f39))) (q (q (w 0x8e2f485b30c16 0x962fd84af0679 0x7e40fa801d0015 0x15fc3cd83fd0916) (w 0x217435a8003000e 0x2fb4342402f8f3e 0x142318473062a 0xdc44b18181072e)) (q (w 0x192c3e18351069e 0x8c017879f10ba 0xd3425585e506c2 0x7bc00840058006) (w 0x18242318473062a 0xbc3cf8181072e 0xd342f283610046 0x258c00280030956)))) (q (q (q (w 0x1e3c3cf8351069e 0x1ebc41540058956 0xbc002801f1652 0xd841a680030046) (w 0x294255878f0bca 0x91424581f4800b 0x8c25485fb0f36 0x1c052878f0bca)) (q (w 0x1419b83610006 0x2943c784e30eca 0x161a680070956 0x17bc00fc965001d) (w 0x18342f2802f8c0a 0xde003803189da 0x7440f85a30015 0x242c0fa80450b76))) (q (q (w 0x2b4c0e985070a0a 0x181c2b0856d1546 0x18341a680370f2a 0xb9a005c003000e) (w 0x13b4017401d8382 0x2942bf80c10bca 0x2c017c0070c1a 0x2e1a68005014a)) (q (w 0xe630685e511e9 0x74c0fa819d0259 0xe448487df1546 0x14306800b0476) (w 0x160038003069a 0x2afa005c08514ad 0xbfc2b083a9021a 0x17940e9850b12ba)))))))) (q (q (q (w 0x1824245879a8073 0x40410c403b83ea 0xec0cd82ed05ce 0x1e7419285c30bae) (w 0x1c25587130072 0xdac19a832b06c2 0x137a01dc0050006 0x1c2bf80390956)) (q (w 0xee002803b0006 0xe2a01ec4e30ec9 0x19201fca09179a 0xea408682c30336) (w 0x257417f82f903ea 0x4045a3404183a6 0x2b4c0e9804105fe 0x10b41e1842a808b))) (q (q (w 0x5744698387001e 0x2cc36e80a1013e 0x246c18c817302de 0x2abc1af8101072e) (w 0x1e7401f879b0ada 0xcac19a8713008a 0x142f2836f06d6 0x12ac00180070076)) (w 0x8f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,83818033476926109327083488935148168811279792860463125),(1,40),(2,5704769584),(3,240),(4,1153039709019480105),(5,72845344589571485041041541),(6,18611342131442104759599276265904054276),(7,14631420108),(8,2550308883),(9,25992753766527406279016452),(10,9445818460257509753006),(11,1153040266291896361),(13,986374639990218804),(14,73752924452056035593920564),(15,1153054010859274446),(16,387356301359226901),(17,74357202912440306438504489),(18,302091223198313650391756423212),(19,2150143411560677130612855170834450),(20,12953264180),(21,30225064136417872282050581),(22,5608247095405952114729),(23,123707809505344),(24,132506252402878),(25,14647106642330803052567),(26,7010451879026697994324),(27,15101255870),(28,968378380402016297),(29,1008924526782357552),(30,1085490669927792704),(31,1085494519158792233),(32,4990005133540177859847469647921193),(33,262474421304581435979104329766),(34,2743296588146843675741562847032121097057542177),(35,8265109703060108091440),(39,3911173661121650696217),(58,1085495069049102551),(75,1152978135294722111),(82,712789),(87,1153054010859249821),(96,117655261069376),(105,132506252402841),(128,86321931657268),(132,1085473625685524496),(133,1085494519158980801),(162,72845824340035835939397768),(181,707149813825806388),(182,3911164636328599166998),(208,968386082822660246),(223,1130498624762978356),(228,1026915284114505769),(242,77380144857960215316136109),(265,463924644199129120),(268,105565532651561),(276,16175128769),(282,56630687809577),(316,84122438516868),(317,16175079631),(340,132503634845841),(346,17181876462),(361,1085494519158989007),(363,140744401281065),(371,9002857885867223318580),(374,9002857882567748780084),(394,454910296910757896),(396,783712656758546484),(402,1126026915469590718),(413,8412152194057900466201),(414,33853944789819433645621292),(417,106115557072948),(427,12953575596),(452,9798992004),(488,74357719596865822002421765),(498,2398355985748044619813),(501,6912925703),(505,14362476560),(510,110016751094943378238251052),(527,9445818463005751959728),(539,436900846203306001),(543,53331011706888),(556,55528894308372),(576,14905446628855235551270),(577,32038932571259375246786564),(589,22542538678277),(590,7248568380),(610,596756620472184342478569414681),(616,348489191548199489154535234823042492637236),(623,1008867896028037184),(625,1085490669928587360),(637,633899657944220942059687976982),(641,9445768839835825782806),(643,140744401141801),(645,60480052248617),(647,56629211242513),(650,16175079569),(651,1153039709019553833),(658,42540184515161070453434489000730935469),(664,292768064666509353),(667,7181492262),(672,436884902143926289),(721,4362510356),(724,32038674240281149647765508),(725,72846562344937014544752692),(728,968380034300379220),(742,8892262974972264226868),(752,16443547700),(761,53332421566486),(771,17181819070),(772,55531041955876),(783,12550643862),(785,222652312633348),(786,3318039),(791,3910988990995329368068),(796,1108003719927611545),(821,1783483730447679532),(843,1824016129241759820),(851,123159664312405),(885,6912614447),(915,1085491219684073617),(920,5838782483),(922,86321528971316),(959,55529364168745),(991,32038748090314436808876057),(993,1819512527936544812),(996,47830903496724),(997,17181819091),(1002,84122774044756),(1003,32039854985043497118449708),(1007,140753663484076),(1009,55531041751060),(1027,105015844151461),(1043,4161183782),(1046,1026926273861558336),(1047,1153027620231053373),(1052,16845750444),(1057,38487470710809),(1067,103915527053364),(1070,1751958533525987372),(1087,9002857885867223064628),(1091,436884902009708561),(1114,9076870067985173766183),(1165,118208037281844),(1167,5838979091),(1168,4160954387),(1182,6494033123002691993736),(1198,56629546958889),(1201,3911092592479597609004),(1202,140753663434957),(1224,454889953395154949),(1228,14905446628855168466976),(1233,56631627472937),(1235,1085464827512627252),(1246,35737148137504),(1255,132506654875825),(1259,1108009217821393049),(1292,140754267545831),(1335,119861130412236),(1361,15436791910),(1367,1564844),(1383,35738289086512),(1385,56628070391816),(1386,56629010014249),(1432,436884902144024601),(1439,436871705521192977),(1448,29140413947945),(1463,35736879661073),(1464,436884902144081945),(1466,132506655138011),(1474,463918593932075033),(1538,4362510372),(1560,132505581133996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080911 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x16a4317813503f1 0x11c37c89211322 0x1143ce803f0f36 0xcac1b7803b0bca) (w 0x1c4c19783350f3e 0x14001836b000e 0xd6c3b4403b8956 0xf6255803c808b)) (q (w 0x29435380070076 0x1419b836a8077 0xb145a8403b8076 0xec01e80c0808f) (w 0xee05280070afe 0xf630680af0e2d 0x94c00a841f001d 0x201c0e4822d03ca))) (q (q (w 0x124410c887f05ce 0xad42eb85f1099a 0x15b45ba803f1432 0x2b3c018803d0c1a) (w 0xd84003860d0a2e 0xc01d836b0656 0x142c5514015800a 0xc00385610ada)) (q (w 0x1bdc08082ec8063 0x7d409a82c30336 0x2b4c0e982ff05f2 0x2dd413d8a6e8097) (w 0x259415a804b1546 0x1c4456780070c1a 0x2941b5836f0656 0xec00180150062)))) (q (q (q (w 0x34c0034015800a 0x210c45a81f88063 0x20b401886f100f6 0x174c2b6803f0bca) (w 0x145c01780451432 0x5406080050006 0xec30680a50afe 0xd64292404b800e)) (q (w 0x2dd40258357139e 0x145c01780450ada 0xec30680150182 0x1c2bf8003014a) (w 0x8c0124005800a 0x17941a6834f06c6 0x10c00ac7650512 0xa2437581d30f3e))) (q (q (w 0x129c34b40238eca 0x120401184af1346 0x1e3c27181d30eca 0x294255879f0f3a) (w 0xc00280070afe 0x11641b180208047 0x541f240218efe 0x138c60283350042)) (q (w 0x15fc26f80050506 0x1e3c01184ff000e 0x562558003014a 0x154c00785ef0649) (w 0x15b4169803f0b56 0x120418a8696801f 0x861cb81ed03e6 0x1ac008801305f9))))) (q (q (q (q (w 0xf44000831503e2 0x182427487e30b76 0x13fc2bf83970042 0x129c257879f014a) (w 0x137c002856d0bc6 0x3c3cd84ff0afe 0x2943c784e3002a 0x12ac00180070046)) (q (w 0x15b45ba85248003 0x1b82008c22d0c1a 0x18343938491002e 0x258a009c003000e) (w 0x145c283834f075a 0xa2414186fd0dfe 0x74c29b804e802b 0x1c3068015007a))) (q (q (w 0x1400182910026 0xefc00f40138002 0x174c41c82730a3e 0x2dd450c80110c0e) (w 0x183414080130ada 0x42f28005000e 0xa4428a83f28027 0x40018007000a)) (q (w 0xd3401740138026 0x4c060860d0a2e 0x405280070afe 0x11401740158006) (w 0x560008013002a 0x210a00bc0111861 0xc428f86f10752 0x20b4008883904e6)))) (q (q (q (w 0x181c29085d3002e 0xa042b680751432 0x1794001860d000a 0x1c2bf80130182) (w 0x600a8001014a 0x1f5c19e849d0425 0xaa40058034800b 0x6840ac850f0db2)) (q (w 0xd34092861f02fe 0x2e0018001000e 0x189442b84810081 0x124166811d06be) (w 0x257417f82f90202 0x4bc0058039104e 0x74c2f284750f12 0x2e00080030e1e))) (q (q (w 0xd441a783350f7d 0x7d4037800c8027 0x12006c1d315a6 0x341b184a5095a) (w 0xd44009833b09ba 0x1e24003857f069e 0xc0c489bd0002 0xb0c2f0801c800b)) (q (w 0xbe419d8aaf0656 0x14598803916e2 0x400586f50432 0xc0e9847506c2) (w 0x1600087870f06 0x301402380270b45 0x1b4569400b970a 0x56401a86d90522)))))) (q (q (q (q (q (w 0x1f2437a87d502fe 0x360e980190936 0x8d2009c4811331 0x4c311800d069a) (w 0x74c3988789137a 0x36000800307d6 0x4e2e680850289 0x2abc0bc807f1279)) (q (w 0x6c009803504f2 0x269c39a810102d6 0x62436c86f50027 0x1c3c005800d0316) (w 0x74c3988789000e 0x1e0400187830f0e 0xff2002c001000a 0x217419286b50bd2))) (q (q (w 0x11c0d183e5069a 0x1c2bf8c05066a 0x1400083610f12 0x1e421f400b8006) (w 0x6fc41c80ad0db2 0x18e41d483c30712 0xc19281830baa 0x49448d80010f06)) (q (w 0xc6436c400d8bc6 0x341a6835f0a82 0x3c19d86f50202 0x1400387810e1e) (w 0x400187830016 0x12d421b400586c2 0x19ac01985f30d2e 0x12b419783510f86)))) (q (q (q (w 0x26f414888870a82 0x4c016400d8316 0x14387800d0db2 0xc3c480070016) (w 0xda002c0010f06 0x143068517069a 0x1e02005c003000e 0x4283800b0762)) (q (w 0xc00380050c1a 0x3619a85308017 0x864125824905cd 0x1f2c2f189d70022) (w 0x28642eb856d056a 0x120c0fc400f8c1a 0x2dbc03c836b034a 0x145436c40118522))) (q (q (w 0x181c1a687890022 0x3c3c0891f0c1a 0xd3401f8785001a 0x1e1c2b686070fbe) (w 0xc1b080010016 0x1600380050c1a 0xc30780090051 0x1c00080050ec2)) (q (w 0xac59f81088017 0xcec1a184dd09f6 0x16c400586f50012 0x183c2bf84750bca) (w 0x40028761000e 0x1e02006c00303a6 0x183c3c3800d05ae 0xc0028761000e))))) (q (q (q (w 0x1a006c0010f06 0x400287610452 0xec404b400d801a 0xa40058ad50f02) (w 0xc3b080070c1e 0xdea005c001000a 0x13141a1834d0566 0x15fc00485170b62)) (q (w 0x143b080070c1e 0x2600180010f0e 0x243c081170a05 0x183c0e9800b0dea) (w 0xc3b08787000e 0x260008005001a 0xa41ad882f0efd 0x13441ab400b8ec2))) (q (w 0x1bd408b816d0c0e 0x15b430787890016 0x42c3c2878116ea 0x1c00489cf002e) (w 0x40028761001a 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h14 h15 h27 h28 h33 h36 h44 h46 h52 h58 h59 h60 h62 h64 h79 h80 h81 h91 h106 h111 h126 h127 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u110 := (R u46 Z2329 46)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2080911 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1020,(R u101 Z1932 101),(R u127 (R Z3258 u111 111) 127)⟩,⟨Z173,Z1182,Z2198,Z3609⟩,⟨Z497,Z1431,Z2613,Z3935⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R Z1656 u80 80),Z2862,(R Z4114 u106 106)⟩⟩,⟨⟨(R u1 Z40 1),(R u21 Z1046 21),(R u101 Z1987 101),Z3323⟩,⟨Z293,Z1214,(R (R Z2325 u110 110) u111 111),Z3689⟩,⟨Z542,(R u85 Z1481 85),Z2674,Z3983⟩,⟨Z897,(R Z1737 u33 33),Z2902,Z4136⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1080 21),(R u36 Z2030 36),Z3430⟩,⟨Z386,Z1231,(R u46 Z2439 46),Z3823⟩,⟨Z605,Z1532,(R u101 (R u85 Z2746 85) 101),Z4026⟩,⟨Z927,Z1809,(R u121 Z2930 121),Z927⟩⟩,⟨⟨Z139,(R u21 Z1131 21),(R u57 Z2070 57),Z3500⟩,⟨Z455,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2551,Z3911⟩,⟨Z651,Z1606,Z2806,(R Z4068 u106 106)⟩,⟨Z972,(R u101 Z1890 101),(R u121 Z2981 121),Z972⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1028,(R u101 Z1938 101),(R u127 (R Z3262 u111 111) 127)⟩,⟨Z181,Z1193,(R Z2219 u111 111),Z3632⟩,⟨(R Z509 u106 106),(R (R Z1442 u91 91) u124 124),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3944 u14 14)⟩,⟨Z796,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4118 u106 106)⟩⟩,⟨⟨(R Z61 u130 130),(R u21 Z1057 21),(R u101 Z2000 101),Z3328⟩,⟨Z332,Z1218,(R u46 Z2340 46),Z3755⟩,⟨(R u79 Z551 79),Z1496,(R (R Z2694 u100 100) u124 124),Z3997⟩,⟨Z903,Z1765,Z2907,Z4143⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1103 85),Z2046,Z3449⟩,⟨(R Z403 u80 80),(R u57 Z1245 57),Z2478,Z3868⟩,⟨(R Z612 u80 80),Z1543,Z2766,Z4030⟩,⟨(R Z932 u81 81),(R u36 Z1819 36),(R u121 Z2934 121),(R Z932 u81 81)⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1144 21),(R u121 Z2102 121),Z3519⟩,⟨Z469,Z1337,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3918 u14 14)⟩,⟨Z703,Z1620,(R Z2830 u63 63),Z4072⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1895 101),Z3105,(R (R Z988 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1034,(R u37 Z1959 37),(R u127 Z3300 127)⟩,⟨(R Z191 u100 100),Z1199,Z2256,Z3645⟩,⟨Z516,Z1447,Z2632,(R Z3951 u14 14)⟩,⟨(R (R Z801 u14 14) u15 15),(R u36 Z1723 36),Z2887,Z4125⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1064 85),(R u36 Z2017 36),Z3412⟩,⟨(R u79 Z343 79),Z1222,(R u46 (R Z2351 u14 14) 46),Z3773⟩,⟨Z566,(R u62 Z1507 62),Z2700,Z4006⟩,⟨Z908,(R u36 Z1773 36),Z2911,Z4150⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1108 85),Z2053,Z3473⟩,⟨(R u1 Z408 1),(R u121 Z1271 121),(R (R Z2486 u80 80) u111 111),Z3900⟩,⟨(R Z617 u80 80),(R u27 Z1558 27),Z2776,Z4040⟩,⟨(R u27 Z944 27),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u121 Z2938 121),(R u27 Z944 27)⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1159 85),(R u46 Z2135 46),Z3525⟩,⟨Z479,(R u27 Z1352 27),Z2583,Z3925⟩,⟨(R (R Z721 u80 80) u110 110),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2839,(R Z4082 u106 106)⟩,⟨Z995,(R u101 (R Z1904 u69 69) 101),(R u127 (R u121 Z3144 121) 127),Z995⟩⟩⟩,⟨⟨⟨Z35,Z1038,(R u37 Z1970 37),Z3318⟩,⟨Z284,Z1203,(R u46 (R u37 Z2278 37) 46),Z3665⟩,⟨(R u27 Z528 27),(R u21 Z1461 21),Z2642,(R Z3955 u14 14)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1727 36),Z2896,Z4129⟩⟩,⟨⟨(R u65 Z70 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u36 Z2023 36),Z3424⟩,⟨Z371,Z1226,(R (R Z2406 u15 15) u63 63),Z3816⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u62 Z1518 62),(R u37 (R u21 Z2720 21) 37),Z4021⟩,⟨Z923,Z1784,(R u57 Z2926 57),Z923⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1112 85),(R Z2062 u100 100),Z3491⟩,⟨(R Z429 u137 137),Z1305,(R u121 Z2516 121),(R Z3907 u106 106)⟩,⟨(R u79 Z645 79),(R u127 Z1588 127),Z2798,Z4044⟩,⟨(R u27 Z956 27),(R u37 Z1875 37),(R u121 Z2942 121),(R u27 Z956 27)⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1169 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3598⟩,⟨Z486,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2591,Z3931⟩,⟨(R u79 Z764 79),Z1647,(R u127 Z2850 127),Z4090⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u46 (R u37 Z1910 37) 46),(R u62 (R u46 Z3178 46) 62),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1022,(R u101 Z1934 101),(R u127 Z3259 127)⟩,⟨Z175,Z1187,Z2204,Z3610⟩,⟨Z499,Z1432,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3936⟩,⟨(R (R (R u79 Z775 79) u80 80) u111 111),(R Z1657 u80 80),Z2863,(R Z4115 u106 106)⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1049 21),(R u101 Z1988 101),Z3325⟩,⟨(R Z294 u69 69),Z1215,(R u46 Z2330 46),Z3690⟩,⟨(R u79 Z543 79),(R u85 Z1487 85),Z2677,Z3987⟩,⟨Z898,Z1757,Z2903,Z4137⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1081 21),Z2031,Z3441⟩,⟨Z395,Z1235,Z2444,Z3825⟩,⟨Z606,Z1537,Z2753,Z4027⟩,⟨Z928,Z1811,(R u121 Z2931 121),Z928⟩⟩,⟨⟨Z141,(R u21 Z1133 21),(R u57 Z2074 57),Z3501⟩,⟨Z459,Z1331,Z2560,Z3912⟩,⟨Z654,Z1608,Z2812,Z4069⟩,⟨Z981,(R u101 Z1891 101),(R u127 (R u121 Z3036 121) 127),Z981⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1030,(R u101 Z1941 101),(R u127 (R Z3263 u111 111) 127)⟩,⟨Z184,Z1194,Z2220,Z3635⟩,⟨(R Z510 u106 106),(R (R Z1443 u91 91) u124 124),Z2626,(R Z3946 u14 14)⟩,⟨Z797,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4119 u106 106)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 (R Z1059 u5 5) 21),(R Z2009 u111 111),Z3352⟩,⟨Z333,Z1219,(R u62 (R u46 Z2341 46) 62),Z3756⟩,⟨(R u79 Z556 79),Z1500,(R (R Z2697 u100 100) u124 124),Z3999⟩,⟨Z904,(R u36 Z1770 36),Z2908,Z4144⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1104 85),Z2047,Z3469⟩,⟨(R Z404 u80 80),(R u57 (R u27 Z1248 27) 57),(R (R (R Z2483 u80 80) u110 110) u111 111),Z3895⟩,⟨(R Z613 u80 80),(R Z1548 u126 126),(R u62 Z2767 62),Z4035⟩,⟨Z936,(R u36 Z1822 36),(R u121 Z2935 121),Z936⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1156 85),(R u121 Z2106 121),Z3521⟩,⟨Z473,Z1338,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3920⟩,⟨(R Z718 u80 80),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2832 u63 63),Z4073⟩,⟨Z989,(R u101 Z1896 101),(R u62 (R u57 Z3111 57) 62),Z989⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1035,(R u37 Z1960 37),Z3310⟩,⟨Z247,Z1200,(R (R (R Z2270 u100 100) u106 106) u124 124),Z3651⟩,⟨(R u27 Z520 27),(R u21 Z1449 21),Z2636,(R Z3952 u14 14)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1724 36),Z2890,Z4126⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1066 85),(R u36 Z2018 36),Z3415⟩,⟨(R u79 Z344 79),Z1223,Z2383,Z3774⟩,⟨Z567,Z1511,(R u37 (R u21 Z2710 21) 37),Z4009⟩,⟨Z920,(R u36 Z1774 36),(R u57 Z2923 57),Z4154⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1109 85),Z2057,Z3475⟩,⟨(R u1 Z414 1),(R u121 Z1280 121),Z2488,Z3901⟩,⟨Z618,(R (R Z1577 u15 15) u63 63),Z2791,Z4041⟩,⟨(R u27 Z945 27),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u121 Z2939 121),(R u27 Z945 27)⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1166 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3545⟩,⟨(R Z480 u14 14),(R u27 Z1353 27),Z2588,Z3927⟩,⟨(R (R Z723 u80 80) u110 110),Z1636,(R u127 Z2840 127),Z4084⟩,⟨Z1001,Z1905,(R u121 Z3150 121),Z1001⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1040,(R u37 Z1972 37),Z3319⟩,⟨Z287,Z1205,(R u46 (R u37 Z2284 37) 46),Z3666⟩,⟨(R u27 Z532 27),(R u21 Z1462 21),Z2644,(R Z3956 u14 14)⟩,⟨Z883,(R u36 Z1728 36),Z2899,Z4133⟩⟩,⟨⟨(R u65 Z71 65),Z1076,Z2025,Z3425⟩,⟨Z372,Z1227,(R (R Z2408 u15 15) u63 63),Z3818⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1521 u14 14),(R u101 (R u85 Z2736 85) 101),(R Z4023 u106 106)⟩,⟨Z924,Z1785,(R u57 Z2927 57),Z924⟩⟩,⟨⟨(R u65 Z128 65),Z1128,(R Z2063 u100 100),Z3495⟩,⟨(R u65 Z434 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2537 u81 81),Z3908⟩,⟨(R u79 Z647 79),(R u127 (R u79 Z1589 79) 127),(R Z2801 u126 126),Z4045⟩,⟨Z959,(R u37 Z1885 37),(R u121 Z2943 121),Z959⟩⟩,⟨⟨(R u36 Z161 36),(R u85 Z1170 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3599⟩,⟨Z488,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2592,Z3932⟩,⟨(R (R u79 Z771 79) u80 80),(R Z1653 u80 80),(R u127 Z2852 127),Z4093⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1911 37),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1026,(R u101 Z1935 101),(R u127 (R Z3260 u111 111) 127)⟩,⟨Z178,Z1189,(R Z2217 u111 111),Z3612⟩,⟨Z502,Z1434,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3941 u14 14)⟩,⟨Z794,(R Z1658 u80 80),Z2869,(R Z4116 u106 106)⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1050 21),(R u101 Z1996 101),Z3326⟩,⟨(R Z296 u69 69),Z1216,(R u62 (R u46 Z2332 46) 62),Z3742⟩,⟨(R u79 Z545 79),(R u85 Z1490 85),Z2680,Z3990⟩,⟨Z899,(R (R Z1760 u100 100) u106 106),Z2905,Z4141⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1083 21),Z2035,Z3443⟩,⟨(R Z400 u80 80),(R u57 (R u27 Z1239 27) 57),(R u46 Z2450 46),Z3854⟩,⟨Z607,Z1538,(R u62 Z2764 62),Z4028⟩,⟨Z929,(R Z1813 u100 100),(R u121 Z2932 121),Z929⟩⟩,⟨⟨(R u36 Z148 36),(R u21 Z1140 21),(R u57 Z2076 57),Z3505⟩,⟨Z462,Z1335,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3913⟩,⟨(R Z669 u69 69),Z1609,Z2813,Z4070⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1892 101),(R u127 (R u121 Z3037 121) 127),(R (R Z983 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1032,(R Z1957 u110 110),(R u127 Z3298 127)⟩,⟨(R Z189 u100 100),Z1195,(R Z2221 u111 111),Z3639⟩,⟨Z512,(R (R Z1444 u91 91) u124 124),Z2627,(R Z3948 u14 14)⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4120 u106 106)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1060 85),Z2011,Z3372⟩,⟨(R u79 Z334 79),Z1220,(R u62 (R u46 Z2343 46) 62),Z3757⟩,⟨(R Z562 u91 91),Z1501,(R (R Z2698 u100 100) u124 124),Z4001⟩,⟨Z905,(R u36 Z1771 36),Z2909,Z4148⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1106 85),Z2051,Z3470⟩,⟨(R Z405 u80 80),(R u57 (R u27 Z1251 27) 57),(R (R (R Z2484 u80 80) u110 110) u111 111),(R Z3896 u14 14)⟩,⟨(R Z614 u80 80),Z1553,(R u62 Z2768 62),Z4037⟩,⟨(R u27 Z941 27),(R u36 Z1831 36),(R u121 Z2936 121),(R u27 Z941 27)⟩⟩,⟨⟨Z153,(R u85 Z1157 85),(R u121 Z2109 121),Z3522⟩,⟨Z474,Z1339,Z2574,Z3922⟩,⟨(R (R Z719 u80 80) u110 110),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u127 Z2837 127),Z4074⟩,⟨Z990,(R u101 Z1898 101),(R u62 (R u57 Z3112 57) 62),Z990⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1036,(R u37 Z1961 37),(R (R Z3316 u124 124) u126 126)⟩,⟨(R (R Z271 u5 5) u14 14),Z1201,(R (R (R Z2273 u100 100) u106 106) u124 124),Z3661⟩,⟨Z521,(R u21 Z1452 21),Z2639,(R Z3953 u14 14)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1725 36),Z2891,Z4127⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1068 85),Z2019,Z3417⟩,⟨(R u79 Z346 79),Z1224,Z2387,Z3810⟩,⟨Z570,(R u62 Z1513 62),(R u37 (R u21 Z2716 21) 37),Z4017⟩,⟨Z921,(R u36 Z1775 36),(R u57 Z2924 57),Z4155⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1110 85),(R Z2058 u100 100),Z3488⟩,⟨(R u1 Z415 1),Z1288,(R u57 Z2490 57),Z3903⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u79 Z1582 79),Z2792,Z4042⟩,⟨(R u27 Z953 27),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u121 Z2940 121),(R u27 Z953 27)⟩⟩,⟨⟨Z158,(R u85 Z1167 85),Z2170,Z3546⟩,⟨(R Z481 u14 14),(R u27 Z1355 27),Z2589,(R Z3929 u106 106)⟩,⟨(R u79 Z761 79),Z1641,(R u127 Z2841 127),Z4086⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1906 37),(R u62 (R u46 Z3166 46) 62),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1041,(R u37 Z1973 37),Z3321⟩,⟨Z288,Z1206,(R u37 Z2290 37),Z3668⟩,⟨(R Z534 u15 15),(R Z1470 u157 157),Z2645,(R Z3957 u14 14)⟩,⟨Z894,Z1729,Z2900,Z4134⟩⟩,⟨⟨Z87,(R u21 Z1077 21),(R u36 Z2028 36),Z3427⟩,⟨(R Z375 u136 136),Z1228,Z2435,Z3820⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1527,(R u101 (R u85 Z2742 85) 101),Z4024⟩,⟨Z925,(R Z1791 u33 33),(R u57 Z2928 57),Z925⟩⟩,⟨⟨(R u65 Z129 65),Z1129,Z2064,Z3496⟩,⟨(R u65 Z441 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2541,Z3909⟩,⟨(R u79 Z648 79),(R u127 (R u79 Z1595 79) 127),(R Z2803 u126 126),Z4046⟩,⟨Z968,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u121 Z2944 121),Z968⟩⟩,⟨⟨Z162,(R u85 Z1171 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3602⟩,⟨Z491,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2593,Z3933⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1654,Z2855,Z4094⟩,⟨Z1016,(R u46 (R u37 Z1913 37) 46),(R u127 Z3241 127),Z1016⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1027,(R u101 Z1937 101),(R u127 (R Z3261 u111 111) 127)⟩,⟨Z179,Z1191,(R Z2218 u111 111),Z3613⟩,⟨(R Z507 u106 106),Z1437,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3943 u14 14)⟩,⟨Z795,(R u101 (R u65 Z1692 65) 101),Z2875,(R Z4117 u106 106)⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1053 21),(R u101 Z1997 101),Z3327⟩,⟨(R u79 Z331 79),Z1217,(R u62 (R u46 Z2335 46) 62),Z3752⟩,⟨Z547,(R u85 Z1493 85),Z2686,(R Z3995 u106 106)⟩,⟨Z901,(R (R Z1762 u100 100) u106 106),Z2906,Z4142⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1085 21),Z2045,Z3446⟩,⟨(R Z401 u80 80),(R u57 Z1242 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3866⟩,⟨Z611,Z1540,Z2765,Z4029⟩,⟨(R Z930 u81 81),(R Z1814 u100 100),(R u121 Z2933 121),(R Z930 u81 81)⟩⟩,⟨⟨Z149,(R u21 Z1142 21),(R u57 Z2080 57),Z3517⟩,⟨Z463,Z1336,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3914⟩,⟨Z702,Z1614,Z2816,Z4071⟩,⟨(R Z985 u81 81),(R u101 Z1894 101),(R u121 Z3039 121),(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1033,Z1958,(R u127 Z3299 127)⟩,⟨(R Z190 u100 100),Z1197,(R Z2222 u111 111),Z3644⟩,⟨(R u27 Z515 27),(R (R Z1445 u91 91) u124 124),Z2628,(R (R Z3950 u14 14) u106 106)⟩,⟨(R (R Z800 u14 14) u15 15),Z1712,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4124⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1062 85),(R u36 Z2016 36),Z3378⟩,⟨(R u79 Z335 79),Z1221,(R u62 (R u46 Z2346 46) 62),Z3769⟩,⟨Z565,(R u62 Z1504 62),(R (R Z2699 u100 100) u124 124),Z4003⟩,⟨Z906,(R u36 Z1772 36),Z2910,Z4149⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1107 85),Z2052,Z3471⟩,⟨Z406,(R u121 Z1268 121),(R (R (R Z2485 u80 80) u110 110) u111 111),Z3898⟩,⟨(R Z616 u80 80),(R u27 Z1554 27),(R u62 Z2771 62),(R Z4039 u106 106)⟩,⟨Z942,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u121 Z2937 121),Z942⟩⟩,⟨⟨Z155,(R u85 Z1158 85),(R u46 Z2124 46),Z3524⟩,⟨Z475,Z1340,Z2580,Z3923⟩,⟨(R (R Z720 u80 80) u110 110),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2838,Z4075⟩,⟨Z992,(R u101 Z1901 101),(R u127 (R u121 Z3143 121) 127),Z992⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1037,(R u37 Z1969 37),Z3317⟩,⟨(R (R Z272 u5 5) u14 14),Z1202,(R (R (R Z2275 u100 100) u106 106) u124 124),Z3663⟩,⟨(R u27 Z522 27),(R u21 Z1458 21),Z2641,(R Z3954 u14 14)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1726 36),Z2893,Z4128⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1073 85),Z2020,Z3418⟩,⟨(R Z349 u69 69),Z1225,(R Z2403 u63 63),Z3813⟩,⟨Z576,(R u62 Z1515 62),(R u37 (R u21 Z2719 21) 37),Z4019⟩,⟨Z922,Z1782,(R u57 Z2925 57),Z922⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1111 85),(R Z2060 u100 100),Z3489⟩,⟨(R u1 Z417 1),Z1296,(R Z2511 u33 33),Z3905⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u127 Z1583 127),Z2795,Z4043⟩,⟨(R u27 Z954 27),(R u37 Z1873 37),(R u121 Z2941 121),(R u27 Z954 27)⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1168 85),Z2188,Z3548⟩,⟨(R Z484 u14 14),(R u27 Z1358 27),Z2590,Z3930⟩,⟨(R u79 Z762 79),Z1645,(R u127 Z2849 127),Z4088⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u46 (R u37 Z1907 37) 46),(R u62 (R u46 Z3168 46) 62),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1044 21),(R u101 Z1985 101),Z3322⟩,⟨Z290,Z1213,(R u101 Z2322 101),Z3670⟩,⟨(R u79 Z539 79),(R u85 Z1475 85),Z2646,Z3981⟩,⟨Z896,Z1732,Z2901,Z4135⟩⟩,⟨⟨Z88,(R u21 Z1078 21),(R u36 Z2029 36),Z3428⟩,⟨(R Z379 u136 136),Z1230,(R u46 Z2437 46),Z3821⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1529,(R u101 (R u85 Z2745 85) 101),Z4025⟩,⟨Z926,Z1808,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z926⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1130 21),(R u57 Z2067 57),Z3498⟩,⟨(R u65 Z443 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2548,Z3910⟩,⟨Z650,(R u127 (R u79 Z1599 79) 127),(R Z2804 u126 126),Z4066⟩,⟨Z969,(R u101 Z1889 101),(R u121 Z2945 121),Z969⟩⟩,⟨⟨Z172,Z1180,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3608⟩,⟨Z496,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2594,Z3934⟩,⟨(R (R (R u79 Z773 79) u80 80) u111 111),(R Z1655 u80 80),Z2859,Z4096⟩,⟨Z1017,(R u37 Z1915 37),(R u127 Z3246 127),Z1017⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
