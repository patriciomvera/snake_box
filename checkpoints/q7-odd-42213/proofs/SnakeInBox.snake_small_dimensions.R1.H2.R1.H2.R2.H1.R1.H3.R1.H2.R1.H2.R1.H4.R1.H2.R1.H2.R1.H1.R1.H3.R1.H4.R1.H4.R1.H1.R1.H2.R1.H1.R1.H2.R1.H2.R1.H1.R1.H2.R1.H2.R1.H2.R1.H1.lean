import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2753376 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15301640278) (lf 57349) (lf 57349)) (lf 11611185293) (lf 7449731143) (lf 9224480056518695862450)) (node (lf 900812293645844612) (lf 103916265447573) (lf 47834259308566) (lf 1148555359906676926)) (node (lf 188437) (lf 12684992669) (lf 56631493189671) (lf 3342685)) (node (lf 56628540137479) (lf 43435608825863) (lf 69826572574767) (lf 1925283))) (node (node (node (lf 1409359877) (lf 16913358972) (lf 1409359877) (lf 1409359877)) (lf 12819243183) (lf 62127843418185) (lf 16443416757)) (node (lf 936845489248239752) (lf 30239925518358) (lf 68725718605909) (lf 3227925)) (node (lf 778267) (lf 17114325179) (lf 132506789404901) (lf 1179683)) (node (lf 1384489) (lf 40136939708425) (lf 8855513644349823500462) (lf 131952670539816))) (node (node (lf 2617319431) (lf 11879702673) (lf 1728595) (lf 9372081034554964132026)) (node (lf 46732801122323) (lf 12416622761) (lf 14967054545) (lf 3260715)) (node (lf 29140078370853) (lf 12617973936) (lf 1925347) (lf 11275567144)) (node (lf 8560118009301034123428) (lf 8560262142083443753096) (lf 132507057856721) (lf 116560447045686))) (node (node (lf 2751537159) (lf 3691405331) (lf 522468140014665748) (lf 139105000063164)) (node (lf 3691175955) (lf 9224227824150620029082) (lf 522476937181675556) (lf 3162439)) (node (lf 99517413499013) (lf 11953868503918762827780) (lf 139104396091597) (lf 12080930868)) (node (lf 1925295) (lf 6241755205) (lf 549502932790951986) (lf 17047249022)))) (node (node (node (node (lf 1161947396767268868) (lf 16912449622) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 8707709976289488437388) (lf 4058707078566841466894) (lf 958517)) (node (lf 86321394720901) (lf 6936804533563976614036) (lf 1794139) (lf 3187075)) (node (lf 1476558856) (lf 139100905971885) (lf 56631426072614) (lf 3342691)) (node (lf 100617059377319) (lf 56630687948871) (lf 13503584177088541343790) (lf 16912769148))) (node (node (node (lf 4630683653) (lf 139654889193596) (lf 4630683653) (lf 4630683653)) (lf 16040452263) (lf 132505178595529) (lf 2056315)) (node (lf 3025491222364862709779) (lf 105015642742935) (lf 12839492372788973043788) (lf 3227941)) (node (lf 6375858199) (lf 140200551866551) (lf 132506789404841) (lf 12214992950)) (node (lf 26391030841380) (lf 43985364631560) (lf 62129856946257) (lf 13087703092))) (node (node (lf 4765048839) (lf 132503030833321) (lf 6107619411) (lf 68727731888189)) (node (lf 46732801122309) (lf 4094124083) (lf 1818832) (lf 3211569)) (node (lf 55528088969221) (lf 1859779) (lf 62129722662989) (lf 13423050824)) (node (lf 8560118009301034107016) (lf 1794253) (lf 1085498367919390896) (lf 15772074038))) (node (node (lf 4899020805) (lf 12148170899) (lf 134704738771093) (lf 69827243663455)) (node (lf 712727) (lf 1423171021246464044) (lf 134706081112293) (lf 3342663)) (node (lf 6641602578041397330052) (lf 125907840344261) (lf 139104127590573) (lf 1597603)) (node (lf 1417261) (lf 14027432133) (lf 2007251) (lf 126457259802696)))) (node (node (node (node (lf 1597573) (lf 131956697071716) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 14027448463) (lf 7852564565)) (node (lf 918828891648401540) (lf 9002857884217955877012) (lf 6376087635) (lf 3260675)) (node (lf 119859250946194) (lf 4228341815) (lf 128108608413863) (lf 3244399)) (node (lf 127005875314855) (lf 127007486189767) (lf 132507192058031) (lf 100066832859176))) (node (node (lf 13221568645) (lf 8781505959783715618958) (lf 132505178579145) (lf 8523833435)) (node (lf 10403111059) (lf 9076653869361651925158) (lf 8523604059) (lf 3162407)) (node (lf 319523) (lf 12819341489) (lf 128108474212521) (lf 1179734)) (node (lf 97318121824421) (lf 110514274869385) (lf 62129789829200) (lf 125356405981236))) (node (node (lf 13355786375) (lf 16174686377) (lf 14698569875) (lf 563017031416119356)) (node (lf 117110136283283) (lf 4501284810151336230938) (lf 6913040483) (lf 3277117)) (node (lf 88255274378863047984037892) (lf 42336097181701) (lf 62129722466349) (lf 15436316774)) (node (lf 385059) (lf 1925327) (lf 958547) (lf 13423370312))) (node (node (lf 92918464454791) (lf 29140480991253) (lf 9002984002601856041108) (lf 69827176546366)) (node (lf 3691175955) (lf 12685107357) (lf 130307497435301) (lf 3260747)) (node (lf 1368103) (lf 125908377247941) (lf 8855504637150434525356) (lf 14228414548)) (node (lf 4094009381) (lf 13758931085) (lf 2023635) (lf 139651399532616)))) (node (node (node (node (lf 1335443) (lf 131956831289446) (lf 1335443) (lf 1335443)) (lf 4228243471) (lf 14966972559) (lf 16980549845)) (node (lf 792713258540826760) (lf 34638307680279) (lf 16846151899) (lf 3178761)) (node (lf 103364630364300) (lf 69823216672815) (lf 8781695141208057757862) (lf 3252619)) (node (lf 127005338427527) (lf 927851487757353094) (lf 140203773452495) (lf 11274993704))) (node (node (lf 13221666949) (lf 1369121227842879528) (lf 16174948553) (lf 16980598971)) (node (lf 7748434236364146507923) (lf 9076653868811560468630) (lf 8523604047) (lf 3326247)) (node (lf 1368227) (lf 104466222612656) (lf 1080992019110232232) (lf 16912613500)) (node (lf 128105521160357) (lf 119311039013061) (lf 62129655382064) (lf 138550545711156))) (node (node (lf 13355901063) (lf 3691421747) (lf 51132995510293) (lf 563013732344234044)) (node (lf 117110136283269) (lf 12819325083) (lf 59930162520133) (lf 3195205)) (node (lf 125905692598437) (lf 55531042086981) (lf 13429788193594314162220) (lf 17046929534)) (node (lf 1532077) (lf 1679437) (lf 1007667) (lf 15436636262))) (node (node (lf 110510650499205) (lf 522450545680990228) (lf 52232641470487) (lf 140203773386943)) (node (lf 5838659591) (lf 139100906021021) (lf 9003056068993060733092) (lf 3211601)) (node (lf 30239321546759) (lf 8412634141899923931268) (lf 69826572574823) (lf 15302156388)) (node (lf 11879686309) (lf 5436465223) (lf 2056371) (lf 15772319828))))) (node (node (node (node (node (lf 286725) (lf 15435874390) (lf 286725) (lf 286725)) (lf 15906218149) (lf 5302181903) (lf 1024117)) (node (lf 900812294115631238) (lf 101716973625493) (lf 51682885550102) (lf 1148553160883421374)) (node (lf 1543675913) (lf 16980091053) (lf 61029808136231) (lf 3318163)) (node (lf 88858040197222780681601030) (lf 56630687899719) (lf 69826438291535) (lf 16107044899))) (node (node (node (lf 2483101701) (lf 17047576702) (lf 2483101701) (lf 2483101701)) (lf 11879702671) (lf 1513254010252525640) (lf 17114783975)) (node (lf 1204243) (lf 34088551759894) (lf 68725718556749) (lf 3277077)) (node (lf 516119) (lf 12819292335) (lf 128108608659657) (lf 1335440)) (node (lf 26940786663461) (lf 44535120453641) (lf 9372026984762365821102) (lf 138549740404776))) (node (node (lf 4764803079) (lf 16174686383) (lf 5839167571) (lf 2072701)) (node (lf 3556941829) (lf 101717040857256) (lf 14899937488) (lf 3309867)) (node (lf 55528357437477) (lf 1614019) (lf 2056427) (lf 12080873524)) (node (lf 8560081976655523119240) (lf 181425459019852) (lf 1085498367919587536) (lf 12214517814))) (node (node (lf 4899020807) (lf 92484965266054652776169490) (lf 119311307530389) (lf 1139548161054703804)) (node (lf 5838659603) (lf 1548349) (lf 522473088689405988) (lf 3211591)) (node (lf 125906229502117) (lf 11953940561512800755716) (lf 139104396091565) (lf 12214255651)) (node (lf 1532067) (lf 7315497029) (lf 2023669) (lf 116561655005256)))) (node (node (node (node (lf 1106053) (lf 17046683734) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 14027448519) (lf 8389566565)) (node (lf 95118293082253) (lf 9002857885867424759972) (lf 6376104027) (lf 3195139)) (node (lf 1269787) (lf 139100905971869) (lf 60480052314150) (lf 3309933)) (node (lf 96218610196615) (lf 56630687883271) (lf 13503584176538181550126) (lf 17046683683))) (node (node (lf 4630814725) (lf 12819226767) (lf 16174948559) (lf 8523849851)) (node (lf 10134659219) (lf 135802505322647) (lf 1826911) (lf 3260709)) (node (lf 423372451578298382) (lf 140200551833775) (lf 128108608430249) (lf 1597584)) (node (lf 22542538801160) (lf 43985364615176) (lf 62129856946225) (lf 109963242962996))) (node (node (lf 9597689991) (lf 11879686289) (lf 5839151123) (lf 68727329366077)) (node (lf 10182981059645083369476) (lf 8254890043) (lf 14899937488) (lf 3162419)) (node (lf 55528894341157) (lf 1613893) (lf 62129722662957) (lf 14228357204)) (node (lf 385069) (lf 1925325) (lf 1085498367650955440) (lf 131953610063926))) (node (node (lf 40134925950981) (lf 12550856883) (lf 1098997070630109380) (lf 69827243532351)) (node (lf 3691175943) (lf 1423205656064114740) (lf 130307766132933) (lf 3162443)) (node (lf 8412526040113757855906) (lf 125908377215173) (lf 130307497500845) (lf 13422362659)) (node (lf 3288703013) (lf 15906513101) (lf 2007219) (lf 15772221512)))) (node (node (node (node (lf 1204359) (lf 138553766936676) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 14966972615) (lf 7852564533)) (node (lf 1171471) (lf 9002857885867424645268) (lf 8255168603) (lf 3293443)) (node (lf 846763051944411276) (lf 69823216705591) (lf 131407143297191) (lf 3285391)) (node (lf 127004935774343) (lf 113812943986823) (lf 140203907735759) (lf 13087604776))) (node (node (lf 11074117765) (lf 1450033) (lf 16174948557) (lf 8523833403)) (node (lf 12013723795) (lf 9076653869361651925142) (lf 69825364418639) (lf 3211559)) (node (lf 417827) (lf 12819308721) (lf 132506789159081) (lf 15302000740)) (node (lf 128104984289447) (lf 128107132035271) (lf 62129789829168) (lf 126455917625396))) (node (node (lf 10134610055) (lf 16174686353) (lf 981901281160872082) (lf 563017031415988284)) (node (lf 99516339626117) (lf 12819341499) (lf 1594330349893869602) (lf 3309885)) (node (lf 88255274414894044026257412) (lf 55531042054213) (lf 68726792429645) (lf 1925276)) (node (lf 1342104577880981538) (lf 1794243) (lf 958515) (lf 14228676692))) (node (node (lf 110510650499207) (lf 33538661720085) (lf 1098995421161226388) (lf 69827176415294)) (node (lf 5838659603) (lf 16980091067) (lf 9003074085041039229124) (lf 3293515)) (node (lf 30239724216359) (lf 125907840311429) (lf 9298240007368015970476) (lf 704547)) (node (lf 7315234853) (lf 15906480269) (lf 2023603) (lf 14227783764)))) (node (node (node (node (lf 1597587) (lf 138553901154406) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 16040714383) (lf 16980549813)) (node (lf 936828446616682632) (lf 34638307581975) (lf 14967070875) (lf 3227913)) (node (lf 846763051944411276) (lf 8523341879) (lf 9076843046387410583718) (lf 3187075)) (node (lf 127005875298439) (lf 1035941177349128326) (lf 140203773452463) (lf 125355600674856))) (node (node (lf 13221798021) (lf 1369155862660497452) (lf 14027399313) (lf 17114816731)) (node (lf 1220629) (lf 12416639157) (lf 17114587355) (lf 3162411)) (node (lf 1466531) (lf 12752224440) (lf 1080992018976014504) (lf 17046831230)) (node (lf 101716705222793) (lf 8560262142083443769540) (lf 132507192107217) (lf 139650057355316))) (node (node (lf 13356032135) (lf 3959857203) (lf 522468140014780484) (lf 139105000128748)) (node (lf 810733704834072708) (lf 16845889723) (lf 55531981545509) (lf 3227973)) (node (lf 99517145063557) (lf 46734412128261) (lf 139104396091621) (lf 11274616867)) (node (lf 1925293) (lf 5436448837) (lf 811091) (lf 1925315))) (node (node (lf 110512261111941) (lf 522446697188851732) (lf 52232641372183) (lf 1148555360443678942)) (node (lf 5838921751) (lf 12685058221) (lf 9003074083391570215076) (lf 3178845)) (node (lf 56628540153895) (lf 1630279) (lf 62129856897103) (lf 15435874339)) (node (lf 12685025453) (lf 6376005711) (lf 1859795) (lf 131955623329876))))) (node (node (node (node (node (lf 155655) (lf 1925206) (lf 155655) (lf 155655)) (lf 15906349229) (lf 7449862223) (lf 958565)) (node (lf 900812294115631236) (lf 103915996881045) (lf 14564368585) (lf 9408965512754617893054)) (node (lf 188425) (lf 16980091037) (lf 60480052543558) (lf 3228003)) (node (lf 88859811084653856798556166) (lf 47833655336967) (lf 69826438291503) (lf 16107462768))) (node (node (node (lf 4630585349) (lf 138554572243056) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 1513271052884099148) (lf 17114783927)) (node (lf 1543675923) (lf 105015777091751) (lf 1567303803656110156) (lf 3178789)) (node (lf 778263) (lf 17114325175) (lf 128108608659625) (lf 11275468840)) (node (lf 22542605918217) (lf 43985364631620) (lf 9372022478413690945710) (lf 139649252048936))) (node (node (lf 2617434119) (lf 11879686313) (lf 6107603027) (lf 68727732019293)) (node (lf 5704425477) (lf 1531963) (lf 14899937488) (lf 3326251)) (node (lf 29139809902597) (lf 1630403) (lf 1941613) (lf 12215091254)) (node (lf 8560118005452542083208) (lf 1695949) (lf 1085498367919587504) (lf 125356540198966))) (node (node (lf 40134925950983) (lf 12282405043) (lf 117112149942421) (lf 139104597409980)) (node (lf 188423) (lf 68723570860085) (lf 4280131069392286416932) (lf 3227975)) (node (lf 125905692565637) (lf 11953940565911115702276) (lf 132507057627309) (lf 12215148598)) (node (lf 1925307) (lf 5167947789) (lf 2056437) (lf 13422477384)))) (node (node (node (node (lf 1204357) (lf 126459138850916) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 14966989007) (lf 8389566549)) (node (lf 112710479126669) (lf 9002857885867424759956) (lf 6241869907) (lf 3227907)) (node (lf 102814874558611) (lf 139100905906333) (lf 131407277777095) (lf 3342701)) (node (lf 127005338443943) (lf 12027664488512367419398) (lf 140203907735783) (lf 17046986878))) (node (node (lf 10000343173) (lf 16040583343) (lf 14027448465) (lf 8389615707)) (node (lf 10403094675) (lf 135801968320663) (lf 69825364451415) (lf 3309861)) (node (lf 1335331) (lf 1144019321196298414) (lf 132506789388489) (lf 13422952520)) (node (lf 26391030841352) (lf 114912455614661) (lf 62129856716849) (lf 116560312827956))) (node (node (lf 10134560903) (lf 16174686381) (lf 14698586323) (lf 68726792364093)) (node (lf 99516339626131) (lf 4228341811) (lf 1769680) (lf 3227955)) (node (lf 55528894275589) (lf 46734412161093) (lf 68727060930637) (lf 1278038)) (node (lf 368675) (lf 1695939) (lf 1085497268139327664) (lf 138550679928886))) (node (node (lf 4899282953) (lf 12282388627) (lf 972894631594852500) (lf 69826438225983)) (node (lf 5838659591) (lf 1423205656064114732) (lf 130307766132901) (lf 3195211)) (node (lf 8412490009117514285188) (lf 117111478853765) (lf 139104127393965) (lf 13423108168)) (node (lf 4094042157) (lf 14027432077) (lf 2056439) (lf 131954818023496)))) (node (node (node (node (lf 1335431) (lf 139653278580836) (lf 1335431) (lf 1335431)) (lf 3154436111) (lf 16040714439) (lf 7852433461)) (node (lf 113261375783055) (lf 1499191) (lf 4501428942933745877018) (lf 3326211)) (node (lf 86321998758028) (lf 8523341883) (lf 9076870068535266394310) (lf 3309935)) (node (lf 100617059360903) (lf 127007083520135) (lf 140203907735727) (lf 109962437656616))) (node (node (lf 13221601413) (lf 62125695688745) (lf 14027432081) (lf 17114833147)) (node (lf 14161207443) (lf 9076626847213796245654) (lf 6376054863) (lf 3227943)) (node (lf 811043) (lf 12685090993) (lf 1080992019110461640) (lf 15436218470)) (node (lf 101716705222821) (lf 128107668906183) (lf 508967238280806448) (lf 15772057652))) (node (node (lf 13355835527) (lf 8855234388183685070992) (lf 1744981) (lf 563017030879117372)) (node (lf 117108525670533) (lf 12685107355) (lf 15504023779) (lf 3350935)) (node (lf 99517413531813) (lf 46734143692805) (lf 68726792429613) (lf 16107405424)) (node (lf 1433773) (lf 1925339) (lf 1007715) (lf 1597526))) (node (node (lf 110512261111943) (lf 270245118056103956) (lf 1098997070629994644) (lf 69826371108926)) (node (lf 47832446984211) (lf 103916399665309) (lf 9003074085041039229092) (lf 3342667)) (node (lf 25841275035655) (lf 125908377182341) (lf 9298226494919463764140) (lf 1335382)) (node (lf 7315365933) (lf 1062963875027648652) (lf 2056419) (lf 125358553464916)))) (node (node (node (node (lf 873787397950718084) (lf 139653412798566) (lf 873787397950718084) (lf 873787397950718084)) (lf 4058562945784431820814) (lf 1712209) (lf 16443547861)) (node (lf 936845489248256140) (lf 34088551858214) (lf 14698569883) (lf 3326217)) (node (lf 103364630315148) (lf 8523341871) (lf 9076870068535266164902) (lf 3219847)) (node (lf 6715398561535624495238) (lf 1646665) (lf 131407143362735) (lf 126455112319016))) (node (node (lf 1105927) (lf 11879702697) (lf 132505178546321) (lf 17114816699)) (node (lf 3556941843) (lf 101717107974313) (lf 17114587343) (lf 3195179)) (node (lf 1859747) (lf 12752224432) (lf 1941739) (lf 1277987)) (node (lf 128105521225897) (lf 7969930299079227113608) (lf 132507192074417) (lf 13087719478))) (node (node (lf 7305658333200028598407) (lf 3557187603) (lf 522468140014780436) (lf 1139548161054703804)) (node (lf 1237015) (lf 12550824091) (lf 59930162274341) (lf 3293509)) (node (lf 125906229469349) (lf 55530505150469) (lf 132507057823949) (lf 11275624488)) (node (lf 1433763) (lf 6241787981) (lf 811059) (lf 16107724912))) (node (node (lf 110512261177481) (lf 522450545680875540) (lf 51682885648454) (lf 1148555360443678910)) (node (lf 47832446984199) (lf 12685058205) (lf 9003074085041038983332) (lf 3277149)) (node (lf 56627600613383) (lf 47834058006599) (lf 62129856897071) (lf 15436374118)) (node (lf 15906250925) (lf 7449747535) (lf 1859763) (lf 138552693194836))))) (node (node (node (node (node (lf 286727) (lf 16107044950) (lf 286727) (lf 286727)) (lf 15906218125) (lf 7449731087) (lf 958549)) (node (lf 147339658502148) (lf 134702322458773) (lf 14564360392) (lf 3162371)) (node (lf 172041) (lf 103915996946589) (lf 60480052543526) (lf 3309923)) (node (lf 88859811120685952352403462) (lf 56629748359175) (lf 13503521126143398363182) (lf 16912449571))) (node (node (node (lf 2483200005) (lf 139654083887216) (lf 2483200005) (lf 2483200005)) (lf 12819226791) (lf 14027448521) (lf 16577781943)) (node (lf 3422724115) (lf 101717107859607) (lf 1567320846287716428) (lf 3195173)) (node (lf 778303) (lf 17114325167) (lf 132506789404873) (lf 12080775220)) (node (lf 26940786647049) (lf 40136872591368) (lf 1974385) (lf 100067638165556))) (node (node (lf 4764917767) (lf 97318390276241) (lf 5704933395) (lf 68727732019261)) (node (lf 5704687637) (lf 4228358203) (lf 1818840) (lf 3178801)) (node (lf 55528894308389) (lf 1728707) (lf 68727060930661) (lf 1597596)) (node (lf 8560118009301034123400) (lf 1679555) (lf 8892402629997261095088) (lf 126456051843126))) (node (node (lf 2751537157) (lf 12550840499) (lf 119311307415701) (lf 2089087)) (node (lf 450583) (lf 68723570810925) (lf 522476937181429796) (lf 3293511)) (node (lf 125906229436549) (lf 117111747322053) (lf 139104127590605) (lf 1597475)) (node (lf 1053944579064430754) (lf 7315628109) (lf 2007267) (lf 125357748158536)))) (node (node (node (node (lf 1335429) (lf 15772450916) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 16040730831) (lf 8389566517)) (node (lf 112710479093893) (lf 9002839869819446395028) (lf 8255152219) (lf 3252619)) (node (lf 120409073885339) (lf 1564735) (lf 131407277777063) (lf 3211631)) (node (lf 100616656707719) (lf 12027736546106405347334) (lf 132507192058063) (lf 98967321215016))) (node (node (lf 11074084997) (lf 16040452239) (lf 14027432137) (lf 8389615675)) (node (lf 14161191059) (lf 7010591510958326464662) (lf 6376087639) (lf 3326245)) (node (lf 303139) (lf 12819341497) (lf 132506789388457) (lf 14228258900)) (node (lf 26391030824968) (lf 119310502125765) (lf 62129722499121) (lf 12080300084))) (node (node (lf 11208302727) (lf 11879653521) (lf 14295916691) (lf 563017031416119388)) (node (lf 117108525670547) (lf 4228341787) (lf 1859683) (lf 3178813)) (node (lf 88253503491431971867082756) (lf 55530505183301) (lf 68727060930605) (lf 15302099044)) (node (lf 483373) (lf 1794255) (lf 1007733) (lf 139650191573046))) (node (node (lf 9740205152082650513412) (lf 1482805) (lf 1098997070630109332) (lf 69827176546398)) (node (lf 5838921751) (lf 12685107381) (lf 128108474179749) (lf 3244363)) (node (lf 8412526040113556504708) (lf 125907571875973) (lf 9298240007368016167116) (lf 14227767331)) (node (lf 7315267629) (lf 15906480325) (lf 2023651) (lf 138551887888456)))) (node (node (node (node (lf 1597575) (lf 15772467302) (lf 1597575) (lf 1597575)) (lf 7449468967) (lf 16040845519) (lf 16980549861)) (node (lf 113261375774854) (lf 34638307680295) (lf 14967070931) (lf 3350935)) (node (lf 103364630364308) (lf 4228309039) (lf 9076870068535266394278) (lf 3342703)) (node (lf 127005875364007) (lf 127007486173319) (lf 132507191861423) (lf 116559507521576))) (node (node (lf 11074183301) (lf 62125695672361) (lf 132505178579089) (lf 16980599003)) (node (lf 14161240211) (lf 9076653869361651826838) (lf 8523604055) (lf 3309863)) (node (lf 1351843) (lf 104466222612656) (lf 1049465172316979368) (lf 1925264)) (node (lf 128104984289445) (lf 128106595147913) (lf 62129789599792) (lf 131953475846196))) (node (node (lf 11208417415) (lf 1466419) (lf 51132995624981) (lf 4612235521360850026556)) (node (lf 117110136348821) (lf 16845873339) (lf 1876069) (lf 3178821)) (node (lf 95119098552453) (lf 55530236715013) (lf 13429734148748914294828) (lf 16912711804)) (node (lf 1417379) (lf 1053962173398220994) (lf 1007699) (lf 15302418532))) (node (node (lf 92918464454789) (lf 522450545680990244) (lf 52232641470535) (lf 140204578824383)) (node (lf 3691175943) (lf 139100906021045) (lf 8707908163813707907236) (lf 3178833)) (node (lf 56628003282983) (lf 7822338331541218279556) (lf 1957999) (lf 15301640227)) (node (lf 3984766962290204639244) (lf 1695823) (lf 2056403) (lf 126458065109076)))) (node (node (node (node (lf 1089541) (lf 16108052592) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 62127843434569) (lf 16443547829)) (node (lf 936845489248256136) (lf 34088551858198) (lf 1126021967331868826) (lf 3244301)) (node (lf 516123) (lf 12819325111) (lf 9076870067985174806694) (lf 1278096)) (node (lf 8486285992611741450374) (lf 44535120453701) (lf 140203773255855) (lf 15771959336))) (node (node (lf 1543577607) (lf 132503030849705) (lf 16174948497) (lf 16846119099)) (node (lf 5704425491) (lf 12416639145) (lf 139652943790286) (lf 3244331)) (node (lf 1351717) (lf 12752191664) (lf 1958123) (lf 1335452)) (node (lf 6789194545579406164104) (lf 8560226109437932765320) (lf 132507191877809) (lf 109963377180726))) (node (node (lf 1122313) (lf 3959873587) (lf 522464291522641940) (lf 139105000128700)) (node (lf 188435) (lf 16845856923) (lf 522476937181675588) (lf 3342661)) (node (lf 125905424130181) (lf 55531042021381) (lf 132507057823917) (lf 12080021539)) (node (lf 1532079) (lf 7315529805) (lf 679987) (lf 16913031292))) (node (node (lf 900799099506311300) (lf 103916265447589) (lf 51682885648406) (lf 1148555360443547838)) (node (lf 10134634630) (lf 16980091061) (lf 1892455) (lf 3293533)) (node (lf 56628540203047) (lf 56630151028807) (lf 69826572574799) (lf 1925155)) (node (lf 12684992677) (lf 6375989319) (lf 1728691) (lf 139652204838996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xada415c38308f9 0xa4a157c2af0be6 0xaca144c2890bd6 0x56c14442b784ca) (w 0x18ac339482d81a6 0x11fa418c31b105f 0x175c22d48338886 0xc9c0f348358c9e)) (q (w 0x175c33948378642 0x20ee1f880909073 0x198633285e50cc1 0x1854332c0c704f1) (w 0x1774150483d84b2 0xe0c241483f8a12 0x13dc2f384fc9083 0x17cc2fe851689ef))) (q (q (w 0x47416a811089fb 0x176414f42d5822a 0x11fa422c6731087 0x17a423648478bbe) (w 0x17dc237446d88ea 0xa7a23ac6190cb6 0x212e07d884984b2 0x213630c86350cb5)) (q (w 0x194a427c44308b9 0x3ec24048518c56 0x11c242ac44310a7 0x1fd242bc0d906da) (w 0x21663fd87fd0ab6 0x197a42dc4d10a09 0x1c74376485d8c6a 0xbfc30d885c90bf)))) (q (q (q (w 0x218e315866e90c3 0x19ba432c25904f5 0x21a623e88678bae 0x11aa230c60708c1) (w 0x18ac338486b86ce 0x21be31a865c90db 0x1ffa438c24503cd 0x21ce3b887f9106e)) (q (w 0xa7243ac60910c9 0xd0210ac219042a 0x174c13a421984a2 0x156c330427584fa) (w 0x186c30c87ac84fb 0x1b0c38186f290ef 0xa3243cc1d30786 0x21a243dc0d104d2))) (q (q (w 0xce2201c403080e 0xbfc32f440784a2 0x1a5c36248698c36 0x189415946c583a6) (w 0x21fe221845e90fb 0x138a440c3250675 0x186c32f48838bba 0x18e40f348858616)) (q (w 0x222630c846e910f 0x1982445c1f903cd 0x9b400e488d8ac2 0x22460c482ae911f) (w 0x138a449c32903cd 0x1514330489589a2 0x21fe303887e912f 0x74a44cc5df08bd))))) (q (q (q (q (w 0x15e433a46c38d86 0x14ac0c981c69137 0xe5444782b4913b 0x1412447c1910c4e) (w 0xcfa44fc4d10af2 0x20e423f48a184a2 0x22961b584f89147 0x217e1e1885f0e1d)) (q (w 0x18d433d48a78b0e 0x22ae38c868c9153 0x15ca456c0090d7e 0x22be27984f90406) (w 0x22c617b830903cd 0xf0c00488ab0ddd 0x22ce12c82769157 0x138245ac7190ddd))) (q (q (w 0x159c27948b78baa 0x22ee12c829c9173 0xbe617c830d03cd 0x1a5245ec14709c5) (w 0x9a405c46958d2e 0x22fe2ed84de8d2f 0x9ac30048c188b6 0x23160a381a89187)) (q (w 0x193a463c26b03cd 0xc7c19d48c98c56 0x1f142a387ca9197 0x102c2b283d6919b) (w 0x233e1a285cb0b8a 0x15d42e581fd0b85 0x18f40f348d18b86 0x2356077848291a7)))) (q (q (q (w 0x2246bc35308b5 0xce2346c68f0d1a 0x1172347c227043e 0xcf246cc27b0bbe) (w 0x15d246dc227043e 0x23762e285cb07d6 0xe9a46fc41d0b95 0xd4c3d848e180da)) (q (w 0xf8c32748e38f56 0x65c46382b291cb 0x99414548e78272 0x23ae13287b491d3) (w 0x2192476c18d03cd 0x93c0504865818e 0x23c6127833691df 0x74a456c8ad03a5))) (q (q (w 0x175c32746bf8d7e 0x175426f48f388ba 0x1bbe37783c291eb 0x79a47bc2ef03cd) (w 0x194a47cc30705ea 0x226413d48fb8bae 0x23fe017808091fb 0x9ea480c1ff0519)) (q (w 0x1d0a481c615018e 0x95c1484905818e 0x24262b484f4920f 0x19ca485c0e70545) (w 0x1a1c004490d8bb2 0xc6c48546878d12 0x243e192867c8d13 0x234a488c0dd0905)))))) (q (q (q (q (q (w 0x4cc48148d38a86 0x9ac1704913825e 0x245e31a867c922b 0xa8248cc2590541) (w 0x13e248dc4810bbe 0x151c327491d86ea 0x51c0d5491f8c16 0x248e1ba846c9243)) (q (w 0x2482492c0bb08e5 0x9b4300492780da 0xb743004929889e 0xb9c32842dd85be) (w 0xbec47b42df8a9e 0x24ae1a5846c91ef 0x24b613d85dd09c1 0x24be2e583eb0b89))) (q (q (w 0x3fa498c06d0359 0x120a499c019002a 0x141249ac383096e 0x23da49bc4810bb6) (w 0x24e619f833b0482 0xcec1a0824b106d 0x17e40fc828a9277 0x19ba49ec1fd0cba)) (q (w 0x2c07f493f8af2 0x22c08e4941801a 0x25162cd81e69287 0xcec11281fb04a9) (w 0x1b43964947867e 0xbfc41088f69293 0xbc418081e69297 0x253e1a584fa929b)))) (q (q (q (w 0x141a4a8c61108bd 0x1c7436c495389a2 0x99c0b6828a8db3 0x16c15a495583b2) (w 0x4fc144495780b2 0x256e20a85a292b3 0x25762c1858510f1 0x145a4afc5db0a11)) (q (w 0x15e44a9496189aa 0x25962bc850692c7 0xcfa4b3c4b71061 0xc8c4a649698486) (w 0x232a4b5c33f0682 0x93412181e7129a 0x10bc26648cb92d6 0x25be21f873092db))) (q (q (w 0x19424b8c4330999 0xdec28f49738a8e 0x13324bbc57712eb 0x151c2734979883a) (w 0x202425b882892f7 0x25fe10f833e92fb 0x20dc47b824b0681 0x79a4c0c939064e)) (q (w 0xd0418f8323049a 0x65c15849838676 0x261e1c18508930b 0x180c428498989a2) (w 0x257e4af848090a3 0x79a4c5c5770cdd 0x12dc339498d863e 0x264625b882e931f))))) (q (q (q (q (w 0x264e31283250561 0x1ff24acc0bb12b1 0x1fda4cac6030c0e 0x1fb24cbc7fb0af2) (w 0x12024ccc8070706 0x884445499b8706 0x2676028851a9117 0xa3414982671115)) (q (w 0xdec1d442938682 0x2686255882e933f 0x20ca4d1c57910c5 0x17d433e49a5896e) (w 0xeaa4d3c6230a3e 0x166c4d349a98696 0x26b61f584cc9357 0x26be29684390b95))) (q (q (w 0x145a34ac6950011 0xc3c19d49b18c46 0x23da4dac2e31367 0x26443e749b78486) (w 0xac24dcc30f106e 0x243a4bfc32312fe 0x26424ddc5e50bc6 0x66c15a49bd861e)) (q (w 0xcfc19188f6937f 0xcac44949c18682 0x187c0b3828e9127 0x271611482b09387) (w 0x99415b82270569 0x27262a285c8938f 0xada4c2c6271309 0xc3c41749cb8c4e)))) (q (q (q (w 0x2406480828e939b 0x273e0b8830f055d 0x18024e8c5790b65 0x10fc05049d385ae) (w 0x275e019811c93ab 0x19824ecc4d10a11 0x189415b49db8406 0x234c33e49dd864a)) (q (w 0x15741b484f293bf 0xc0c17981e693c3 0x27962fc867c93c7 0x234a4f3c37b0779) (w 0x27a6341867f0b2a 0x18a414f830f0cfd 0x22d436d49eb8bb2 0x153445ac3630786))) (q (q (w 0x26dc4c149ed8a8e 0x9341a049839382 0x14f432e49b785f6 0xcec14682930bf2) (w 0x17b4341429385fe 0x8040b646818d02 0xd441d46838066 0x1a0e09b86829077)) (q (w 0x1692320c5430c81 0xd141cd45a58a7e 0x168629f85a08737 0x114a1ccc3450731) (w 0xd0c1bb4453868e 0xde61a1837886ef 0x67a0cec1390339 0x14fc2d1419f8272))))))) (q (q (q (q (q (q (w 0x15be29e856e8b47 0x15ca2b8c53d0ae1 0x14f42ba45738a7a 0x5b609b816c8aeb) (w 0x5ba0b4c13702d1 0x4dc0b5416f826e 0x270615d89dc82d7 0x256a445c1371115)) (q (w 0x4c40c1495b8a7e 0x61e09881868307 0x98a0c2c1310309 0x4bc0a742638266) (w 0x5460978150829f 0x22720a9c12f02a5 0x1854432489d80ea 0x229630e88a490cb))) (q (q (w 0x2472484c6171211 0x184c45e491d8c3a 0x24d60748934917b 0x239a49ec3091279) (w 0x76c46748e78c4e 0x25560f18954919f 0x100a447c345111d 0x1f244dc44038966)) (q (w 0x1a4e34980089373 0x22345c68b0011 0x1aec0e940098d22 0x1aee35e81d28d23) (w 0x98a0e9c6c103a5 0x1b2c13146bd8d9a 0x1b0637583c284c7 0xf0a365c6ed0785)))) (q (q (q (w 0x1bcc1e146cd8de2 0xf0e37a83c28dd7 0x134a376c70509a5 0x1c1c26946f18e12) (w 0x1ac638d86b089a7 0x1a42370c71b0dc1 0x1c6c13146918e36 0x1b0638d86c084c7)) (q (w 0x1a2a353c71d0d4d 0x1c7435d468b8e3a 0x1b2e38e86ca8d77 0x1a8234dc7190d35) (w 0x1c6435446a18e32 0x1ad638c86b48d53 0x1b9236dc7190db5 0x1c6435e46e58e32))) (q (q (w 0x1bb638c86ec8d7b 0x22355c7130d55 0x1c4c0e940098e26 0x1b3638986cc83a7) (w 0x1b9a36ec7030db9 0x1c0c37f46e78e06 0x1a4e38186928de7 0x1aba375c7030dd5)) (q (w 0x1b5435c46af8daa 0x1a7636a869c8d73 0x7236ac7db0039 0xd1c00e43cd879a) (w 0xd0e1a1801c868f 0x7237ac7670039 0xd2400e4345868a 0xf1e1e3801c8693))))) (q (q (q (q (w 0x721e9c3d30039 0x1f5c00e46ff8f26 0x1c163e8801c8e07 0x72383c7d30039) (w 0x1f8400e47098fbe 0x1c663ee801c8e27 0x7238dc7d50039 0x1f6400e471d8f7a)) (q (w 0x1e4e3d4801c8ecf 0x72395c72b0039 0x6c1eb401d8e8e 0x1d1e3b483d68037) (w 0xf5a008c01107ad 0x1e043a34017802e 0x1b563c086d487af 0xd2237ac12d0de9))) (q (q (w 0x4d43784349827a 0x134e09a84d28de3 0x1bfa376c1350dd9 0x1de438146ff8eba) (w 0x1c163b687048e07 0x1c22383c7710e0d 0x1e3438947098f12 0x1c663c287188e27)) (q (w 0x1c7238dc7750e35 0x1df43b3471d8eca 0x1d9e3b087928e8f 0x72391c7230e55) (w 0x186c49e401d8e7e 0x1da647382ae8e57 0x24b23c9c7651371 0x151427d47a9828e)))) (q (q (q (w 0x1f460a384e68f7b 0x1f4e0a3888304ed 0x11b4227836d068d 0x22b23eac61908de) (w 0x5143ebc25d04b6 0x1f4a3ecc27504f2 0x183c4b947d38c26 0x1f7607d829e8fb7)) (q (w 0x146a3efc60b12e5 0x239e0c887e18c4e 0x24b625d84bd002d 0x15c449ec2050cbd) (w 0x11b41f785f712e7 0x11d623a861908de 0x22740e281f902dd 0x212a44ec1930a56))) (q (q (w 0x96413c49b98636 0x574134828e93bb 0x21f6449887c93df 0x27c63d583830f65) (w 0x120c22583850d19 0x12bc37549f388fe 0x15e43d949f5896a 0x25cc32d49f78f6e)) (q (w 0x181430487b092e7 0xac4194888a93f3 0x14a427e81c7038a 0xca60c886250b1a) (w 0x9da4fdc1910a2d 0x26324fec1470c26 0xd0419d82410496 0x27fe191833e931b)))))) (q (q (q (q (q (w 0x28064c689e30482 0x27f2501c34b08e5 0xa7a3edc7db0bb2 0xdc1454a0584ae) (w 0x79c4aa8267140f 0xd0419d872b0442 0x1b5c1b042938526 0xa24341811c8e57)) (q (w 0x13842ea864e92ab 0x11144554a098c16 0x226413c4a0b888e 0x197c0fe88869133) (w 0x5f445648878cc2 0x18d433f4a0d82ee 0x28462bb85b2941f 0xa4e17f861b0525))) (q (q (w 0xa3401b820302d9 0x198432f85f90516 0x4fc0b881a89427 0x92c12081e6942b) (w 0x2866070868c942f 0x141a50dc0e7053d 0x2876268857902f6 0x19ea50fc17b12a5)) (q (w 0x6a2510c5770956 0x285a511c131025e 0x289639487c90eca 0xa42043c08703ed) (w 0x40605d8101140a 0x384513c261053d 0x28ae15d88e89453 0x197a516c5df053d)))) (q (q (q (w 0x243514a2f8c72 0x1a8e1b084e68013 0xeaa518c0d708dd 0xa82519c06d06a6) (w 0x5c3894a3582f2 0x28251bc8230022 0xaca51cc08900f2 0xc543394a3b8576)) (q (w 0x4d42708776947b 0x3ac50c4a3f825e 0x29062a384de9433 0x1fd4521c62b0fbd) (w 0x1b3c1744a458ffa 0xb2e1658691148f 0x193a524c6c1148d 0xcf2165c6590596))) (q (q (w 0xd41bc4a4b861e 0x47423983f1149b 0x1782527c62101ae 0x18bc3294a5184be) (w 0x215e310885694a7 0x5de2be81770a0d 0x295610782110ce1 0x1b1a52bc6cb0df1)) (q (w 0x139a52cc23b0d22 0x1a5436f4a5b8052 0xa3252ec02906c2 0x241a52fc2650576) (w 0x1af435f4907827e 0xbec4f44a61859a 0x298e15d83250672 0x2996107820d0545))))) (q (q (q (q (w 0x2302533c1ed0cb1 0x193a534c55306b2 0x29ae2a983db11ea 0x1422004c0090195) (w 0x13442704a6d808e 0x1412538c60514df 0xbf43ab4a73880a 0xbfc52f4a7585fe)) (q (w 0x1145364a778c36 0x29e61ed836094db 0x137a53dc58d0b95 0x1b40d54a7d89a2) (w 0x296e0a48a5a94ff 0xaec30d82ff11d1 0x8ee364823a9503 0x139a541c3250671))) (q (q (w 0x12a2542c3e107ce 0x1b3434686fd017e 0x17e432f44a98dde 0x186c17f8a878522) (w 0x2a2e22c8a5c9513 0x2a3615d8a750511 0x2a1a547c3e709bd 0x16343404a878c36)) (q (w 0x2a4e31087fc9523 0x196a54ac43d077d 0x1b41d44a978a8a 0x15540f686509533) (w 0x23d647a86509537 0xd0a51dc2651475 0x22dc54d4a9d8076 0x65c15c4a9b8aaa)))) (q (q (q (w 0x2a8622b85e0953f 0x4400d80170e05 0x299e0f78a669547 0x2a960a48067035d) (w 0x2a4a0d2c1a50541 0x5c40d64a938c36 0x2aa609f81ae954f 0x252e17f87891295)) (q (w 0x5b408d800d0221 0xc3c339411b8d06 0x2a7609b8a9c9557 0x2302556c13f09cd) (w 0x161a460c3db07be 0x94c4134aaf8e22 0x39c1504ab18e76 0x2ad62c988a89567))) (q (q (w 0x186c184856310dd 0xf6c1ef8834956f 0x1bac38585569573 0x2af638b85869577) (w 0x145a55fc62d0ca5 0x27a2560c591032e 0x18941928a63049a 0x4400b871a94c7)) (q (w 0x116a561c8050036 0x20dc4f44ac5888a 0x90c41b89de93d3 0xd5c1d349df849a) (w 0xbf406b8a5e958f 0x18e432e4ac98c42 0x2b3600b8a9c9597 0x28da567c01106f1)))))))) (q (q (q (q (q (q (q (w 0x16ca51bc8230036 0x90c0f34ad18b16 0x4dc1454ad3849a 0x2adc41b4ad58276) (w 0xa6614c85e0956f 0x2b5e06b80d90039 0xd0256cc2fd0511 0xbf456a4adb84a6)) (q (w 0x5c38c4add8e7e 0xd1256fc81f0036 0x34456b4ae181a2 0x1454114819c95af) (w 0x3442384ae38a36 0x281e503828c95cb 0x472573c17b0351 0x23e41464ae9811a))) (q (q (w 0x17fc14848f981ae 0x103c2d14aeb8d06 0x4c409982a095db 0x29ca578c0e715df) (w 0x154c26f4af386fe 0xde257ac60b069e 0x1241c64af787de 0x29a63058a6895f3)) (q (w 0xa8257dc05f0385 0x1a4c50c8afd8302 0x141257fc6c30d7e 0x1622580c3fd07f2) (w 0x6241584b038e1e 0x2c1e0f9814e960b 0x2c261af80c508c1 0x164585c4130731)))) (q (q (q (w 0x2c3e0588110961b 0xaba588c36b02d9 0x109c2654b1381ba 0x2c5e0298096962b) (w 0x16ca58cc4130735 0x189448b4b1b8a8e 0x2c7e255847c963b 0x26fa590c55b0cb5)) (q (w 0x182c47a49bf8c4e 0x2c8e1a9854711eb 0x2c96311858d13bd 0x2c9e1c18353074d) (w 0x2672594c54509ed 0x15742e6499d809e 0x6c00886fe9657 0x2cbe1be86ee965b))) (q (q (w 0xdfe2bd837f0a09 0x2cc64db88370675 0x5b2599c0fb1065 0x2c42277c03b09de) (w 0x1b5c1b14b1186da 0x11342394b358d0e 0x2ce63198672966f 0x2cee2af816309e9)) (q (w 0x13d246bc61111ad 0x8b44e24b3d89aa 0x2cfe06686fe938b 0x1bfa5a0cb1108d9) (w 0x264a5a1c0d901a2 0x65c2cd89e593ca 0x2d1e02b819e968b 0x1bfa5a4c30510b9))))) (q (q (q (q (w 0xacc15880ab00ae 0x2d36063845c9697 0x1a525a7c57f0cdd 0xf0c4f980e301da) (w 0x100c2044b518dde 0x10262bf837d0807 0x1bba520c60b1481 0x14c07f4b538d52)) (q (w 0x19fc4e288d296ab 0x11aa5abc8930d02 0x2d025acc48506d6 0xc7c4454b41890a) (w 0x67e10f819e96b7 0x17325adcb5b11d1 0x34c59f4b5d8872 0x2d7e21c84ca967f))) (q (q (w 0x1246245849108b9 0x2d862bb830f10d9 0x222a10cc2c10431 0xb661a0833b05b2) (w 0x1782445c62b0bc1 0x16543404b6384b2 0x3541b6846c96cb 0x2da621f84c896cf)) (q (w 0x16645b5c3910a29 0x163433d4b6d8c46 0x23c16a4b6f8c46 0x2dc60d88516811f) (w 0x164c5b9c4bd0d01 0x27be30f89ee96eb 0x19825bbc20302d1 0xc1432f4b79860a)))) (q (q (q (w 0x2df616c828896f7 0x2dfe0ae82c10511 0x11c25c0c4f108e5 0x148c5714b8386d6) (w 0x18d4181865c95c7 0xc3c14f4b858c2e 0x15a45c24b8781ce 0x2e2612c8a1a970b)) (q (w 0x2e225c5c30f067d 0x191c26f4b8d8636 0x107425584c28c8f 0x2e461b584f2971f) (w 0x2e4e12c860f04f1 0xa8a5c1c61d1705 0x10a41e04b9582e2 0x2e660c98516972f))) (q (q (w 0x19825cdc6171641 0x15e443649ad935a 0x2e7e17e8116973b 0x11ba5d0c36b08d9) (w 0x156c5654ba3889e 0x2e9610385729597 0x13e25d3c44f1705 0x18645a44ba989aa)) (q (w 0x103420786809757 0x11ac2fb865a881f 0x2ebe0a981ae975b 0x2825d8c2050ae5) (w 0x165c2e24bb3811a 0x2ede0d08536976b 0x17ec27c8b7709e5 0x10e41e045e98bd2)))))) (q (q (q (q (q (w 0x2ee60c881c496ef 0x12ac5ddc41d0991 0x185c31a8b20977b 0x2efe10b85889643) (w 0x11aa5e0c325055d 0x64415a4bc38c32 0x99430f828e978b 0x2ad625e8ab4978f)) (q (w 0x5a25e4c6b5030d 0x5745e34bcb8402 0x1ec0e24bcd857a 0x1e41de4bcf8a56) (w 0x2f4e42382a097a3 0x5c008801b0e0d 0x23408a4bd58ff2 0x574133828a97af))) (q (q (w 0x21c611e887097b3 0xbe42c8823f0b89 0x189c1584bdb8cc2 0x2f7e221848097bb) (w 0x14625f0c6230a29 0x122c1e14be38732 0x189c4614be587ce 0xc4c18c88789187)) (q (w 0x2fa601d816897cf 0x141428482170305 0x2fb626a88e697d7 0x2fbe06080c90d29) (w 0x2fc6213842f002d 0xa7a58ec8931639 0x2fd60778bf3908e 0x196c10282d303cd)))) (q (q (q (w 0x4456f4bf78cbe 0x1a545f24adf903e 0x194c13c8651004e 0x1f5c13c4bf984ee) (w 0x2fee17386528faf 0x110c5fec0e908fd 0x30062b584fa97ff 0x5425f6c52517d9)) (q (w 0x1a4c35480fd146a 0x1962601c6c30d7e 0x3016173827703e6 0x12024bfc5f912fd) (w 0x301e07e82a10092 0x261e09a8131130d 0x30263bb8547147d 0x302e3c189650ef5))) (q (q (w 0x4d4098852d0a46 0x4bc0988a7e981b 0x25964b28782981f 0x1d6c292852f1815) (w 0x4c4606876b181e 0x110c3b94c0b826a 0x180c09a81330bc2 0x11241c64c0d8c56)) (q (w 0x141c28485830d82 0x1b5c29386e10ef6 0x154c2a383610f06 0x17843bb8a3f09c6) (w 0xc09981311816 0x180c09a812f000e 0x1e606839d0c56 0x14a43bd89870ee5))))) (q (q (q (q (w 0x28fc2a3875b0f06 0x1dac6058777181e 0x1bd2003c603000e 0x260439046e1831e) (w 0x260615d877f025a 0x1cf2003c0070f16 0x28043904c0d85fa 0xaec608c77f025a)) (q (w 0x1cf2003c0070f0e 0x34c39e4c13819a 0x63c6098c158dea 0x304e15e8265056a) (w 0x305e0ad802d0389 0x71c143828516b5 0x305c37a804d038a 0xaf4003877f0552))) (q (q (w 0x15c60a42858156 0x304c05582850562 0x2592142c2bd04ca 0x1bd402681c704a2) (w 0x4c405582ad182e 0x1e2c15e8007026a 0xa14313877b0c4a 0x171c21e8720850f)) (q (w 0x15dc2bc878304a2 0x261c28385450ed6 0x181409a8131147e 0x1c0ae82a98eee) (w 0x1dec3b986250f16 0x2242156c2850c4e 0xab414588f70646 0xaf4132877f025a)))) (q (q (q (w 0xa1614382850bc6 0x222a143c0e90211 0x186c3b787870886 0xab609a81330c42) (w 0xadc15880b10dc1 0x5540f3831f05c2 0xa242f185e502b6 0x1dfc09688f7051a)) (q (w 0xade14282bd04ca 0x1dcc3bd82a90f15 0xc8c0c48bdd1326 0xaf41428bcd056e) (w 0xa32142c00704ca 0x9942f182a9981a 0x1e2c25b88a2856f 0x11fa370c30f0656))) (q (q (w 0x2596342888b8956 0x1e1a4b0c19712c1 0xaa251fc60314ee 0x110c4b242a984ca) (w 0x1884156876f0f16 0x271411382a90bca 0x271c51f80dd04ca 0xac2154c773056e)) (q (w 0x37413282a90dc2 0xaa63b982b7138e 0x65c15bc3230561 0x3052370c2650c4e) (w 0x271c15480ab032a 0x8c215bc265056e 0x141c119857716aa 0x4c415580ab1446))))))) (q (q (q (q (q (q (w 0x1b843bd82a9026a 0xaae15b82850eb6 0xaae1558323055d 0x1c841df843d0f05) (w 0x1dac1a5837b0af2 0x117c284850700be 0x181c22181ab181e 0x1c8609a812f0262)) (q (w 0x1dbc06c80d10de9 0x1dcc15581950e42 0x1dec15b86250f16 0x1c15480bb0dc2) (w 0x1e15d82850eb6 0x1cf20cac607109d 0x1784221876f11f2 0x4cc301862b055a))) (q (q (w 0x1dfc15d8265026a 0x1e1a003c12d000e 0x26043c580071822 0x219c23f40078576) (w 0x1e0038772825b 0x1d8a142c0fb0541 0x2422003c00715e2 0x3bc57742a982c6)) (q (w 0xab631189168557 0xf8c1d242b78b1a 0x1bd60aa81c08dc3 0x1c862bb84ab0d01) (w 0x3022427c3ef06ed 0x102c5f148678c06 0x219c3c148f98a32 0x187c1778bd892cb)))) (q (q (q (w 0x20dc4b449818582 0x25a659889b711ee 0x138c270855306c1 0x183c09a812f0006) (w 0x2282001c0070ebe 0x10541cc48a1864a 0x15dc2d849b78a2e 0x2bbe2428b82947f)) (q (w 0x1dbc36c80030eee 0x2ec09a85e10882 0x1dac097813304f6 0xe003875f0c1e) (w 0x11b236cc44115dd 0x138c1a58af1890a 0x4d42f086d90eee 0x4cc307827b0176))) (q (q (w 0x1dac003875f025e 0xb640e24b318ede 0xd2c1d3805f022e 0x18745f6847306f6) (w 0x26dc47342d98322 0x71c2f3899d16ab 0x1e0c1a5825108e6 0xb643bb886709c6)) (q (w 0x183c09a812f0efe 0x6441ce80070ebe 0x14a4292896485b3 0x261c3ad877b05b2) (w 0x17842208b31181e 0x9dc17180bb026a 0x183c3b7827b0e7a 0x1c3af812f0266))))) (q (q (q (q (w 0x1dec4c38b3085b3 0x8ea16cc2d90c4e 0x73436c88670006 0x288c607876b03a2) (w 0x183c2f0827b0176 0x4cc09a80070ebe 0xafc3ad812f0ede 0xa143b1400385b2)) (q (w 0xe09981310006 0x189423f84ab0cfd 0xaac3b180e9064a 0x18ac3c585d70c52) (w 0xfac27940038006 0x1d7c48980028263 0x244c3af4003800e 0xb8c44b4135800e))) (q (q (w 0xfcc1038570839b 0x8ee371838e83a3 0x1d7c097813304f5 0x17dc2394285800e) (w 0xb6605d892a8557 0x278a36cc2e304ed 0x1034266475b8b2a 0x1d8e24284cc881b)) (q (w 0x2934239476b8872 0x9f4446811d0bee 0x2ec171873d0cbe 0x4cc3b5827b04ee) (w 0x1d7c3048619025e 0x1e1c09a876f000e 0x302c28a47778006 0x17d41f985710ef6)))) (q (q (q (w 0xdec2bb85790bda 0x4b432f8661040e 0x1cf4182811d0906 0x1ddc3c182850176) (w 0x1c3af86090c32 0xc3c381350ede 0x2582142c0e9096e 0x1b6442e473d8c4e)) (q (w 0x1dbc30c812f0266 0x18240018787026a 0xa143c580070ebe 0x158421985cc8007) (w 0xe0018772800f 0x2d62097c3f31749 0x185c56541338c3a 0xa1624287d4826b))) (q (q (w 0x29a236cc6130fa1 0xaec4c1475f8946 0x1dce005889c8edf 0x23023bbc6151131) (w 0x174447d477b8c22 0x1e0e30d8a128eff 0x1ea23c3c6271689 0x182c535478b8c26)) (q (w 0x1f463068ab88f53 0x10223eac1eb1535 0x18945ab44098966 0x225e2948bda90cf) (w 0x20e041800b0109 0x21628c85ef0a39 0x277228cc0750ee5 0xf743bd451d8c12)))))) (q (q (q (q (q (w 0x1dee19587868ee7 0x1f423c3c3dd0f51 0x182c3ea47a98946 0x102620f84088fa3) (w 0x2a023eac14710e9 0x134445e489982aa 0x2a1c2fb8b80913b 0xc2c45ec65f0cc2)) (q (w 0x6c56648c181ae 0xee42e5859711f7 0x15c41bc81b9036a 0x79c01d83ef02da) (w 0x80c2378473051a 0x17e431c8637026e 0x2a1c33085430bee 0x186406b830b110a))) (q (q (w 0xee60e8811c8373 0x182413c49138cc2 0x29453688ac92c3 0x9ec13b820f058e) (w 0x96445d82a10352 0x9da107c00302f6 0x96410781a903da 0x8413d420f82f6)) (q (w 0x6ac107c259041e 0x6ac309820e915b 0x9ea107c4d102f6 0xc59a4965829a) (w 0x261e0bd82a09307 0x19824cec6371109 0x15dc46f49dd87de 0x284e21d84cc91bf)))) (q (q (q (w 0x288e22580e30901 0xb1c57f4a4d8706 0xc150829f02fe 0x132421c848694d3) (w 0xb2414e4a6b898e 0xe0c2824a9b858e 0x280a565c4d11573 0x2b3623e83a50882)) (q (w 0x2bb2598c0ef0211 0x203c5514225844a 0x18d431286009547 0x158c184866095db) (w 0x2d1624284c2966b 0x38c23f4b578872 0x38c1c488aa96b3 0x22ae001883308fa))) (q (q (w 0x17441a7854909bd 0x36457045d18bb6 0x11cc1d7846e95c3 0x128422d4b5b95c2) (w 0xc34a89830786 0x3d413082a09703 0x128c472845a974b 0x2f6610b858a979b)) (q (w 0x2f4a5edc1eb02a5 0x176c23f4be381de 0x302e2a38a6e9813 0x3ec25b831b1145) (w 0x22de45b87de981b 0x151c2724c0f8a8e 0x147c29f894489cb 0x6c39149458c46))))) (q (q (q (q (w 0x304639b80170022 0x282a206c40d098d 0x153422e846106aa 0x1322609c0030c9a) (w 0x85c2db4c158866 0x175c5a74c17841a 0x306625e84c8969f 0x6444c94c1b884e)) (q (w 0x31c3c54c1d857e 0x1e2c22c86d8983f 0x30860a385471412 0x13841f1854b10f1) (w 0xa8a2a5c00309c6 0x2f42611c31b01f6 0x12b43374bd186da 0x12dc0964c258c62))) (q (q (w 0x12bc23f4c2781d2 0x210c3384c2981d2 0x30b6374838e9857 0x1a2c062835b08bd) (w 0x1241c786e30d96 0x214c09382a31452 0x181c2218833095e 0x21e21adc00301d2)) (q (w 0x30be00184ad0966 0x11ca332c25b0cc9 0x2572618c5e70bf6 0xc3ec495d8006) (w 0x28360018a0c8fb3 0x1a2a343c0030d0d 0xc505468b8006 0x1a5600186949417)))) (q (q (q (w 0x1a4a346c0030d19 0xc36146938006 0x1b1600186c48d87 0x1a4235fc0030d7d) (w 0xc35d46918006 0x74e00181d28d77 0xb2a4f9c00313e5 0xc43c42cb8006)) (q (w 0x29860018a6090f3 0x2a2a52cc00314b1 0xc2544a8b8006 0x2600180088953) (w 0x286252ec00314b9 0xc57f4a198006 0x2d460018b5095ff 0x1f5a5f3c00317cd))) (q (q (w 0xc5fc47d78006 0x2fbe0018bee97f3 0x612001c0031805 0x1b0a601c6930d6e) (w 0xe1c2844c338d26 0x30de3468710986b 0x145a61cc0f908fd 0x30ee26a81910a4a)) (q (w 0x30f640081470f31 0x171e10181f90b8d 0x1a6603786870d31 0x54461fc6930d59) (w 0x1afc35a81829883 0x310e34a83c28307 0x311615085dd0a0d 0x51c13d4c4782f6))))))))) (q (q (q (q (q (q (q (q (w 0x1d6e3ad89169893 0x312e0e3802f0381 0x472626c0c70e95 0x23b2627c207040a) (w 0x1bec25248ed8272 0x9c6204c518d82 0xcf2620c27704f2 0x13da629c20503fa)) (q (w 0xfec2d84c5582ca 0x139a62bc57f0cde 0x3943464c5984e6 0x317615e88e898b7) (w 0xabc43e8189118d 0x231e3138bc490fb 0xdb4236802d0779 0x25d60b88974978b))) (q (q (w 0x198262fc4b717f9 0x308440f4c618a7a 0x3184410873704a6 0x64428f4c638662) (w 0x319e1278c1098cb 0xf2c6318c698f3e 0x170a631c3d507a2 0x31ae29e853f0872)) (q (w 0x13cc0d885e30a2d 0x95422f834b09ee 0x20142218a1318d6 0x14fc0ed8523018e) (w 0x18242a0853d03c2 0x1972631cc63101e 0x31b629e85430c2e 0xf541e883cb1821)))) (q (q (q (w 0x31c60b8851e98df 0x14fc54c89751261 0x31ce3cf87eb0a82 0x189c3e4884b1009) (w 0xc3c119841d18e6 0x318c637824f099a 0x31be192882298c7 0x2e42639c6271875)) (q (w 0x150429e861d0a46 0x31d642587c89723 0x31de39b8253103d 0x14f42a186190cb9) (w 0xc944c8882298f3 0x201463a8805061e 0x1fe463c8821061e 0x13da631c33118c6))) (q (q (w 0x145c28a81b1075e 0x31e62a0853d0a7e 0x13cc0d883af0109 0x14fc63c85e309ea) (w 0x203a0d8c5410a7a 0x6a409f814709ee 0x145c28a8171075e 0x31e62a0853d0a7e)) (q (w 0x201463c862718e9 0x1a4436b4c75861e 0x9422c8a79042e 0x1e2c27385b90b66) (w 0xb9450488c5035e 0x18242a387db05ce 0x19844104a79828e 0x2a8c40f8a7918f7))))) (q (q (q (q (w 0x1e7c63a85230a4e 0x14f41ea83d10796 0x12fc2644c75873a 0x212c20e87c9064a) (w 0x318441085470b72 0x6c440f8aa3100a 0x8cc63a82510a56 0xc3c1ea83d10796)) (q (w 0x27ea0d8cc630662 0xf4463349fb8c4e 0x318263ac3cb07aa 0x94c6084c7d8662) (w 0xf541e883cb1823 0x320625584c898ff 0x11542434c83905e 0x208a631c1b118c6))) (q (q (w 0xdec4a284c91342 0xd2c1d583a7083a 0x51c407861d09f6 0x1b40b881af027e) (w 0x7943c081db1262 0x268618785410a7a 0x6ba642c5210a2d 0x304440f4c87828e)) (q (w 0x318c4d087f89823 0x31d43cf8c7d1042 0x6c611981b10fd6 0x23a412b87dd0f91) (w 0x6dc3cf47dd8516 0xdec084808500da 0x5c414688530176 0xa7c15182570bbe)))) (q (q (q (w 0x1f763ee853f01de 0x297c31384630c01 0x18842a0854304ca 0x20143ee87ea9343) (w 0xc3c1998621090a 0x6c43da89a10f92 0x6dc5b849a18662 0x14520dbc5410a7e)) (q (w 0x6dc277851700b6 0x17fc1348471153a 0x76c144828d0be6 0x6de31085410a7e) (w 0x1d4a5b8c06d1661 0xcc44d081b701ae 0x6de0d887b50666 0x14fc0cd89570a3d))) (q (q (w 0x215440249a18a82 0x32263fc8c6386f6 0x5c415180ef1585 0xf2c29f8c890a3e) (w 0xc3c2a083d507a2 0x1b524d0c9a10f92 0x281c1468601015e 0x672644c5410a86)) (q (w 0x14fc631851f0366 0x322e14a854103c2 0x14fc6458c630a29 0x26840db87f90a82) (w 0x2b0a631c333036e 0xf441e5882f096e 0xc944118c8b87aa 0x186c4108c630f92)))))) (q (q (q (q (q (w 0xccc18789a11912 0x6dc0d887b50662 0x318e06687529343 0x322637786e5071d) (w 0x2f345fa87dd0922 0x3bc4368bdf0802 0x18ac221860709fe 0x2ec63186d5007a)) (q (w 0x1f2440288231042 0x188c32e8a07051a 0x150c4d085e30c4e 0xcc4199830f0a7a) (w 0x6dc3fc81b10f6a 0xcc612b8b86836f 0x1ed40db82650f92 0x5ec4c441b18362))) (q (q (w 0x178c2f98a06836f 0x1b560bd81ac8cbb 0x31a43eec17b1215 0x1f240d88817061e) (w 0xf2c1e883d5064a 0x208c5ce8c109343 0xf441ea830f1342 0x20840d888170796)) (q (w 0x187427941b198fa 0x26862a0853d06d6 0xeac4a7c13f129d 0x30462a0853d035e) (w 0x422573cae70f91 0x31a606e8c63818e 0x108a63ec579184d 0x2ccc3e44c8d94ae)))) (q (q (q (w 0x1a0431284ab100a 0x323e18287529667 0x14fc2a18b330cf9 0x16dc5de866e9667) (w 0x208c2bc862b177b 0x323c4108b339666 0x207a648c7f90676 0x31b441087f91666)) (q (w 0x6c41198c91066a 0x2cce4078c7f103e 0x13d427d836b0a71 0x324630e85410a7a) (w 0x150c33e862515cd 0x323c6364c938a7e 0x18ac5de881e98db 0x208c2bc8c6d1042))) (q (q (w 0x2ccc648813f1926 0x207c27f81b10466 0x2cce3cf880f18fe 0x2f8a5dec54f10f1) (w 0x20143e48c6d82f6 0x19f434086250956 0x150c29f81b10f3e 0xf441ea8ac298ff)) (q (w 0xaec3da4c918796 0x151c63b4c93828e 0x1d4a64acb3314e2 0x325e09f828b05fa) (w 0x99451d8b470561 0x325e1328c96968f 0x252c540865d02d9 0x178c64b8c951042))))) (q (q (q (q (w 0x6c40f081db168e 0x197659984d709fe 0x3bc50f866d0545 0x19743e4817b18da) (w 0x324463f88230f3e 0x5ec611465d9666 0x9ec2258a5c9297 0x120c423847f0706)) (q (w 0xabc06e84b71066 0xf8c0d4817102fa 0x6c4119889d14e2 0x184c6488c7f1046) (w 0x1ed43cf8b33028e 0x1ed40a38ae70cba 0x1e7c59982330cba 0x51c64a8c7a8cbb))) (q (q (w 0x197419a879f0a7a 0x258c63b4ae79666 0x1ed415d87c902f6 0x31fc411865d15ce) (w 0x212a32ec79f1666 0x14c44d049638622 0x20cc42087f90fd6 0xf2c633865c9343)) (q (w 0x2f7232ec3d507a2 0x6bc0b8814711d6 0x188c33e48eb835a 0x201460687c895cf) (w 0x197440b8ae71046 0x2cce2a1853f0362 0x145c0c88a1304a9 0x76c6358b330c4e)))) (q (q (q (w 0x205c29f854103c2 0xdec04241e18cba 0x2a6463a879e968f 0x189c34487c89847) (w 0x31ae042851502e2 0x205c57388230a82 0x150c29f81b10cba 0x12ac46a880498eb)) (q (w 0x1fac611841d0996 0x24c43cf48d586f6 0x189c28b81710322 0x31d446a87c91847) (w 0x150411981e10fd6 0x78629f865d102e 0x23562a0853f1845 0x214c598844b0011))) (q (q (w 0x2a8c402814706a6 0x4fc015834b09ee 0x24c40d783a702f2 0x1cdc127879f00da) (w 0x8cc3f588d50f92 0x14f41ea83d10796 0x308e1bd865d102e 0x3bc5ef84850ff1)) (q (w 0x1ed406e8a3a98eb 0x1e7c3fc8c7917be 0x189c28b8191090a 0x308c4028c750f92) (w 0x6c42a0823306f6 0x31ac32e88170a7e 0x2b9c411854103c2 0x14fc0d8865d102e))))))) (q (q (q (q (q (q (w 0x1b44d441e18a86 0x30b634a8c2c9847 0x290a608c06d1821 0x23a4635c82105c6) (w 0x4fc3da8a810576 0x2442474c1a9118a 0x189c28f82b906f6 0x186c635833a9223)) (q (w 0x231447487b50576 0x149c291881f1546 0x1e7c0d6806d0fd6 0xf2c11981710366) (w 0x2b9c41183d507a2 0x14fc0d8865d102e 0xecc26641b38a86 0x31a43fc43b3876a))) (q (q (w 0x187c30e82b90f6a 0x4fc1a584fb0bd6 0x14ec03681af074e 0x14f411983b30fd6) (w 0x15040d9851f06f6 0x6c432e88170c4e 0x23aa0d9c79f0a7e 0x2a8c4a481af1926)) (q (w 0x6cc12985210a4e 0x205c0d882330f3e 0xf2c1e883d50cba 0xf546338b3303c2) (w 0xe9a0d8c3cb07a2 0x14ec03681af129e 0x1e7c2a0853d0fd6 0x7862508c8c8367)))) (q (q (q (w 0x246a1d9c3b50a3d 0x2fa427943cb81de 0xe7429d43d589ea 0x11fa32ec4d714f2) (w 0x186432d48e981ea 0x27ea475c53d0a86 0x214a4a7c5410a7e 0x2cce07789fb945a)) (q (w 0x150429f862718c9 0x319e13282b098cb 0x13820a7c027029d 0xac2634c1f103ea) (w 0x187427a4c6b8bd6 0x31de0a281ae98eb 0x31e618780dd0571 0x257e1c580fd12bd))) (q (q (w 0x193a354c6a90d7d 0x6ba63dc62d0942 0xc3c5894c7f80da 0x324636287169627) (w 0x29ba649c57d10f1 0x183c2a38c95828e 0x32663158650992f 0x326e5f586930d6d)) (q (w 0x21e264ec1a30a0d 0x10842dc4c9f858e 0x150c312890e9943 0xc3c3ee490f8a7e) (w 0x172421f87369947 0x207c0d8853d0a7e 0x30c05e8afe8e6f 0x329601b8168903f))))) (q (q (q (q (w 0x1e7c28a806d133d 0x150429f894f0c4e 0x138c58384de933f 0x329e505845c960f) (w 0x217a654c25b04ed 0x176c224858715ea 0x1b7c1b24cab86fa 0x1f446194cad8d2a)) (q (w 0x32c62568c42995f 0x32ce1a984a11589 0x32d622484ad08f9 0x422212ca570849) (w 0x138a52bc0e3017e 0x276265bc14906be 0x318265cc17d0716 0x20c43e44c61991e))) (q (q (w 0x30843da82bb191f 0x23541614cbb8e6e 0x169c137865d14f2 0x323a32ec7370f3e) (w 0x1fe432e87b51592 0x20bc18783371976 0x1f7c3a982e30362 0x1e7c63088210c56)) (q (w 0xe74243465d8e6e 0x314422a81e111ab 0x1974255848b098a 0x315c2dc841d0f0e) (w 0x180c31585470c9e 0x197639b8c611042 0xd841ce853b133d 0x1e2c3e48a850052)))) (q (q (q (w 0x20c461081470db2 0x1a4436e86cf05d2 0x19bc16385ad0d86 0x1f7c26b85a7105e) (w 0x180c31585470c9e 0x8dc11a8c611042 0x267e39b879f0cba 0x151c2d8866d1915)) (q (w 0x29e639b8c611042 0x16b443c82c710d9 0x267c2458a790f0e 0x1f7c32e8235046e) (w 0x18ac2a3864f18ae 0x1cdc63088210c06 0x68c537465d8f3e 0x15e44e881a392a6))) (q (q (w 0x180c2a3865d102e 0x1e7c39b8c611042 0x128418a88788cbb 0x267e60887ea92a7) (w 0x194a53ccb910c3a 0x1604315860312a6 0x12524a9c7370afe 0x193443c8445023e)) (q (w 0x29e43fc8953058e 0x20bc2dc854f0a9a 0x18ac337857f0b02 0x1b40f0411f8e6e) (w 0x128443c81f1035e 0x20c40c341e187ba 0x1aec0d986b30092 0x6bc09f81f109ea)))))) (q (q (q (q (q (w 0x18743f5893100da 0xb1c0f087f91722 0x47c2d4864f0ca2 0x20bc33785810afe) (w 0x180c2d385410a7a 0x1cdc63088210c56 0x205c32e880f0f3e 0x21fc08381ae823f)) (q (w 0x13d4402834b027e 0x150429e852309e6 0x29e43fc899f092b 0x21e4172866490ff) (w 0x187c3da80c70922 0x16042bf87f910fe 0x16dc53c854f0a9a 0x199630187370b72))) (q (q (w 0x19442d4812710d9 0x3184410862b0c06 0x31c5d7487f8e6e 0x12443528029020e) (w 0x254e43c8691158a 0x19c0308107194d 0x19344a98213035a 0x19b416385b30a9e)) (q (w 0x4224a9c6030e6e 0x125409287eb00da 0x17843da84570c3e 0x1bac16482e509a6) (w 0x16a4327848b03c2 0x21fc4a9886d0b02 0xfec31586030f52 0x208440788170cca)))) (q (q (q (w 0x17820f0c73718c2 0xf0c34a84d304c2 0x12b423b80270dd6 0x189c3e488051662) (w 0x6cc1bd80490a3e 0x5c40d7813f09ea 0x1fac498806d0842 0x7843fc8b910c3a)) (q (w 0x205c08f866507f6 0x169c2a0853d0a7e 0x3184410862b0c06 0x1974407879f0e6e) (w 0x6ce0938b9c823f 0x18ac08f81e1927e 0x47e39b8c611042 0x194425084a3193d))) (q (q (w 0x19bc2bf85ab0c9e 0x12563158603105e 0x8dc24a81271915 0x1cdc6308821046a) (w 0x20144928b30892b 0x147c2f886270f92 0x13ec09f81ab02e2 0x2a641d5837b0696)) (q (w 0x2e4430e87eb00da 0x14fc40b84950ff2 0x78440785410a7a 0x197463088210c56) (w 0x78639b879f023e 0x16b443681270cdd 0x2084315811f03c2 0xeaa08fc73718c2))))) (q (q (q (q (w 0x84c0d641e180da 0x1afc0bc868c892b 0x19760368aa88a7b 0xc3c0bd8ae7102d) (w 0x14fc2a18bf517a6 0x5ec40b466581de 0x19ec18786230546 0x3bc33284ab0d02)) (q (w 0x150c48788050f92 0x47c411879f0a7e 0x18b4245864e823f 0x38c07686948a87) (w 0x19ee033868c8ccb 0x19423cfc1450355 0x1fe243fc62f05ca 0x1fe641088eb17fe))) (q (q (w 0x2012475c5810d7d 0x7b443c47f98ff2 0xabc02c839892a7 0x253c0c88c650a56) (w 0x243c41143d187a2 0xafc1e888171346 0xf4639b87f9023e 0x1b2c40785d10fd5)) (q (w 0x21435985250a56 0x24fc5a78817030a 0x47c0d087370a7e 0x29a23f5c5d702e2) (w 0x13842d981ed0056 0x203c2a387df1482 0x251440b89a10a06 0x112422587eb1046)))) (q (q (q (w 0x1241bd85d70bb6 0x11fc42381710426 0x1f240778bd30906 0x1e040ed830f07a2) (w 0x180c08f854103ca 0x31ba0edc7370ff2 0x76c3fc83d1105e 0x7945fa87c883cb)) (q (w 0x2e1a0edc80503b6 0xf9c2d841e584b2 0xe1434643d187ba 0x1e0625b88228a83) (w 0x1fae377869b00dd 0x246a3fccc611041 0x203e07780430082 0x1324263843b090d))) (q (q (w 0x1d4c17e8340902f 0x208635d86b28ea7 0x1d4a4a7c30f1409 0x1ed408f81b10582) (w 0x76c4878780823f 0xf742d841b1900a 0x2f9a3a9c54d0c9e 0x12b4336875305be)) (q (w 0x180c0ed862b0966 0x1cde42587370ff2 0xc3c39b86811045 0x14fc0d887c91096) (w 0x47c40281db0956 0x6c64108184823f 0x2f320edcc510c9d 0x155443c453f8886)))))))) (q (q (q (q (q (q (q (w 0x1e060a087d88e6f 0x13da3dac0d51245 0x17221d8c3b70762 0x175428343b7887e) (w 0x257a3e4c579127e 0x86c28347d98302 0x134445647f98426 0x3b40844805828e)) (q (w 0x1240d6482180c2 0x22b61c788238086 0x243e20283fb0b6d 0x1202491c02b035d) (w 0x257e33286950716 0x1ea63d4854d0b71 0x267e1ac8a8f08b5 0x29ca247c48f0bc1))) (q (q (w 0x1a3437788ab0712 0x1bf425348ab8886 0x1c0425346cd8d9a 0x120423e86650922) (w 0x110c22e845f07c2 0x268621c83be8dfb 0x1202502c06d164d 0x208e33286951046)) (q (w 0x29a630384a1157d 0xe143b9848b0951 0x3142218a3311ae 0x30a41e144a987fe) (w 0xf0c659838e94e7 0x310a53cc6950dd2 0x203c644817b174a 0x12441f0835306be)))) (q (q (q (w 0x181c22e845f1662 0x20cc221885307fe 0x1dcc53c4a8f81de 0xffc6168a330952) (w 0xd6a254c0bf018a 0x27043a24773870a 0x8340c34aa98eb2 0x132255fc1ab035e)) (q (w 0x263439d4ac58876 0x2aa44e082fd0f1a 0x2632593c11f0576 0x264c3ac873b05fa) (w 0x2c9c07f893300ae 0x1ca2593c11f0576 0x2c9c5c8c7bf158a 0x269409080a904ae))) (q (q (w 0x38c05184ab0886 0x32e45ff84911156 0x13444cf8cb7140a 0x2212051c6070886) (w 0x30a445549a58c6a 0x32dc4cf80a3017e 0x110c30384d11972 0x1bec1ff86c08147)) (q (w 0xf8424884a70dfa 0x129e221845d08be 0x1a5437ec0610211 0x141c74a058cca) (w 0x199450286e30902 0x124425a83c30d96 0x181c22e845f07c2 0x117c1af83530886))))) (q (q (q (q (w 0x6aa002c6070886 0x1842408b278092 0x40c55f4baf81da 0x12a434584810d66) (w 0x2fc0628443175e 0xb241318a469823 0x137426d86570bc2 0x98e245849308b6)) (q (w 0x1d1414885f91109 0x124e30d8a7705fe 0x219a26dca8d0f99 0xbec55487591266) (w 0x99415d828905fa 0xe145c884dd823e 0xf0c33286950902 0x12dc25a813f0956))) (q (q (w 0x136c131875f018a 0x50c05d813f0926 0x9bc00280bf1822 0x2ffc05186070886) (w 0x257c4cf8a72800b 0xffc30380a389a2 0x3bc419844310a6 0x98e54780bf018a)) (q (w 0x181c13187730951 0x110c42983ff151e 0x14131c0ef1066 0x12041ff87ea800b) (w 0xf445580e314ae 0x135c17e8955167e 0xf8424887910576 0x117c1af835308ba)))) (q (q (q (w 0x145ff86070886 0xbfc3c1449389a2 0xf411d84808953 0x12d459f80e90d96) (w 0x1d0417e849312aa 0x117c24883e106a6 0x135c221860708ba 0x2ffc00287910576)) (q (w 0x1a0c5be81128477 0x47c26b82fd0512 0xaec11d80bb0e82 0x1faa11dc0050f22) (w 0xf841a9835f101e 0x117422f8b310922 0x110c42983ff0c0e 0x28a249c0ef1066))) (q (q (w 0x20cc221885307fe 0x29ac48940a381de 0x29e232bc4ab09b7 0x110c42983ff0ee6) (w 0x2fc05186570f46 0x2ec3a08607018a 0x135c07788330926 0x195c3d1875f08aa)) (q (w 0x124c05d874105fa 0x1411d80ef1066 0x1942002c45509ae 0xfec1e140a38c5e) (w 0x38c33289831532 0x19c45a40e388f6 0x120408483ff00da 0x117c24883e101d2)))))) (q (q (q (q (q (w 0x14221860708ba 0x2f6c5d7423b97fe 0x195e35788230d2a 0xe2c5d78bdb1159) (w 0x1b3c36886870d56 0x6aa355c6570dd2 0x1ab40bd86d517b6 0x2682357c693185a)) (q (w 0x136c40946cf8a5a 0x241c5d746e98e9e 0x21843e747eb980e 0x8dc0d448ab8f9a) (w 0xa44283813f0b12 0xc4412b85dd0d86 0x5ec3ee82a1062e 0x22ac3f5835b0d26))) (q (q (w 0x29d4374861f14be 0x1c5c22a83c30946 0x110c614826f0cae 0x1a341ee86ee8fd7) (w 0x11643f5838503c2 0x120405f80c50176 0x22aa3f5c4431852 0x29d4374861f14be)) (q (w 0xbf415d8880915b 0x22063a787c5102a 0x241e0d58bdb0359 0x16e411a8a670595) (w 0x1d544998a62933f 0x26863a28aa90eb2 0xbf452f8a6b0f95 0x220430f899f1342)))) (q (q (q (w 0x181c1378455115a 0x4fc30f82909103 0x29d417581f70dd2 0x141c2c4899f046e) (w 0xc4412b85dd0d86 0x1f7434982a1062e 0x22041ad838b02f6 0x1aac1ed83e307ca)) (q (w 0x1b7c240845506c6 0x116c13786570e2e 0xf0a0fbc6070886 0x1fac22d81f7069a) (w 0x2ec25584b71852 0x181c32b848107fe 0x110c13780c5017e 0x145ff823b01d2))) (q (q (w 0x941d088b483ef 0x1244240810907fe 0x117422f83e11066 0xbae074823b8886) (w 0x2b8a1b1c0050c0e 0x1e743d284d50c46 0x22d401e838b095a 0xdec3cd87951306)) (q (w 0x1a5453943a187fe 0x2fc06283a1070a 0x20cc221848107fe 0x2ec17e8a5f01d2) (w 0x1d04002879b0c3e 0x1dca1d0c1f706c6 0x122c1e1869512be 0x31430383a108b6))))) (q (q (q (q (w 0x110c24083ff017e 0x297c3c880e91066 0xd8c05d874105fa 0x7dc002879b0c3e) (w 0xa7c2ec8bcc8743 0x1e8c2218607024e 0x20cc25b87a5134a 0xbf452f879101d2)) (q (w 0x143cd861f0176 0xe840fb83630e82 0x51c3268274800b 0x74c36841f7983e) (w 0x208407141d385da 0x117422f83e10922 0x1c9a071c23b0886 0x12ac176c8e3158a))) (q (q (w 0x38c26b844308be 0x8d448743638c0e 0x1b0c38683c30ab2 0x96c6348a050d26) (w 0x1364481827504ba 0x20841b18c1f028e 0x117422f83e10922 0xd8e30380e30886)) (q (w 0x135c1b181f705d9 0x181c22e845f01c6 0x2ffc25580050886 0x7de18284da81c7) (w 0x2532176c4431851 0x28e42cd87670032 0x1c9c340833d0876 0x8cc3d587bb064a)))) (q (q (q (w 0xf41c284b70f66 0xf0c34a895f1046 0x3a424083ff05da 0x1e9c0fb87b90ebe) (w 0x110c22a84d704c6 0x2fc48280bb0956 0xf0a131c11f018e 0x12b4259862b0a7e)) (q (w 0x10ec008809085db 0x159c31b8487084e 0x132408e84c7040e 0x2de418286170cbe) (w 0x181c1764363823e 0x30a45e683c285db 0x189433f8629096a 0xbb43dd8607064a))) (q (q (w 0x24143d883630f72 0x195c22a84ab0176 0x2ffc22180bf04c6 0xbb600280e3018e) (w 0x1edc357805f0d9d 0x1eac1ad899f0716 0xd2c1a683db07c6 0x30a41e184a308b6)) (q (w 0x1e9c429837b07fe 0x195c1b187b905da 0x241405f82630f62 0x115407180bb018e) (w 0x12ac00284430c0e 0x49408440e397fe 0x2ffc07180c500ce 0x221c46d82b881c7))))))) (q (q (q (q (q (q (w 0x185c32f833d0bda 0x10c0374263823e 0x1994240810900df 0xf8425983c30d3a) (w 0xd4c1af849108ba 0x181c22180c708be 0x10bc5f88b2c85db 0x19fc31d8c1b0992)) (q (w 0xbb43d28625064a 0x124c1a987910f2a 0x181c3c780c708be 0x12ac07180050886) (w 0x31c175811f17fe 0x1430380e30f1e 0x38e21c83ba800b 0x97c36142eb8a4e))) (q (q (w 0xd541be8c4285db 0xe8617f834086ab 0x248a1f2cbc90d7d 0x273c44d44d9804a) (w 0x66c28d44db8f92 0xc8c09c81e68ab3 0x47c15982b5063e 0x2a1c2a28aac8caf)) (q (w 0x9c0d7469d8cc2 0x22143a240218042 0x1acc55f46ab8c6a 0xfe420085b08d5f) (w 0x1b463198a3c8d9f 0x2ce20f7c1ef035d 0xb1c33947738626 0x85c2da46338c66)))) (q (q (q (w 0x2f822dac235035a 0x1fae290858d09aa 0x1782411c6eb09a5 0x189415c44d389a6) (w 0x220618287449067 0x226e11b82350d7d 0x22b625184a10ddd 0x32a2471c3251065)) (q (w 0x1ae40c3492385ca 0x1ae61be83830786 0x260a10ac2150439 0x87622e845f07c2) (w 0x267e1a6838506a9 0x2c9a4d2c637146d 0xcc5e549cf8086 0x283a502c4fb0067))) (q (q (w 0xac251cc625064a 0x2b9a51ec13b0272 0x16346424a578b1a 0x19fa531c62309aa) (w 0x134a539c625064a 0x1e9a269c6690af2 0x13ca334c7bb1472 0x14842794a798bea)) (q (w 0x3d607a8a26951b 0x2a32513c56902d1 0x47c41b4a8d89aa 0x79e08f81e6906f) (w 0x23723b4c11f0ed1 0x47c17c48dd823e 0x22be08f88ae85f3 0x253247bc11f11ed))))) (q (q (q (q (w 0x47c468494d823e 0x25ae08f896a91a3 0x224a3b7c11f0edd 0x47c4f14893823e) (w 0x22c608f88b093c7 0xca249cc11f1271 0x47c0084329823e 0xa4e08f82928023)) (q (w 0x24ea4c6c11f1319 0x47c443493b823e 0x285e08f8a16910f 0x6a00bc11f002d) (w 0x47c496401b823e 0x277e08f89de925b 0x2b3a4f4c11f13d1 0x47c5694a8f823e))) (q (q (w 0x25a608f89689553 0x2c92556c11f156d 0x47c4654ab7823e 0x219e08f88669197) (w 0x2802562c11f16f9 0x47c5fb4a01823e 0x2b4e08f8b1c959f 0x225a438c11f10e1)) (q (w 0x47c5f84897823e 0x23ee08f88fa95c7 0x1d6a476c11f11d9 0x47c43e475b823e) (w 0x21f614b85e0823f 0x120a9c1f302a5 0x298c3be4b1d8342 0x4e43bc878d0f0a)))) (q (q (q (w 0x54e0a981a8964b 0x1d9a528c62f14a1 0x1a445234b278022 0x2ce61888878965b) (w 0x244a59fc5d90ca1 0x6c38e4b7d860a 0x5c3a34b918022 0xf0a5e4c0110036)) (q (w 0x116c05f835912be 0x181c2218b0908ba 0x2c2603e83bc86b3 0x28aa56cc13f15b1) (w 0x29cc0aa82fb0bca 0x1e14433c26510ce 0x8625e5c2c10f96 0x26864d0821985fa))) (q (q (w 0x24cc4334bcb9796 0x1d12433c2c11382 0x65405d8a0915b2 0x169c43387cd119a) (w 0x1416084d71796 0x235c1ac835a95b3 0x12ac56c83598886 0x209a1adc4af096a)) (q (w 0x4fc26e48d79342 0x151c0ca80bb1412 0x20a41ac87cf11ae 0x12ac25a84af06b6) (w 0x4e44c9435b800a 0x181c5a687ba89bb 0x17e426e894c91af 0xcfc19d867f047a)))))) (q (q (q (q (q (w 0x1e9c15f8625064a 0x65426ec0c7120a 0x235c25a84af06b2 0x12ac221800506b6) (w 0x268612c8c0686b7 0xd0456cc2fb106d 0x20dc19d4b4d867e 0x2d3411e824511ee)) (q (w 0x2dfc17e8754969b 0x2dfa5e5c0bb1022 0x2cb25edc81314ea 0x16c453382110c5e) (w 0xf6c3d4853f0cb2 0x12044cf88b513da 0x116c01480e9017e 0x1ea613786070886))) (q (q (w 0x2b7417d85f313d1 0x57430f8b7f051e 0x1ea45e582190e9e 0xb0425584b5095e) (w 0x1d623d4c0050176 0x20545bf88b585fa 0x1ea45ed499f8176 0x141ad80bb133e)) (q (w 0xf8c5de47a9832a 0x194c32c820b0c5e 0x2c9a4cfc2e3129a 0x29aa533c01b002e) (w 0x16ca5e5c4ab08aa 0x8cc0de81b51652 0xb8c534899e836b 0x91441b41bd8c0e)))) (q (q (q (w 0x6d24cfc33b0682 0x6d6340833d0aee 0x14fc25783551305 0xc3c15188430092) (w 0x1edc0de899f036a 0x214c1a583ff1796 0x1ee43d8876108b6 0x31405f80c701de)) (q (w 0x12ac303890509ba 0x1ea446b800506b6 0xea20dac1950886 0x1aac26e403f807e) (w 0xd620dec63514e6 0x12ac0de84b5095e 0x181c221845d000a 0x7dc3ac41bd836a))) (q (q (w 0x6541aac4550176 0x6d425584d7037a 0x1ec41b18904832b 0x6f606380bb08aa) (w 0x6f417f8b7f0dd1 0x117432184550176 0x6d425586070886 0x101a0cac195000a)) (q (w 0x6c37f41b5955a 0x21c419f41bd8022 0x2b540da4359906e 0x221a0dac61b05fe) (w 0xbfc1d0835b847a 0xc7c43843a18c36 0x27fa203c3410676 0x101c17989e310e2))))) (q (q (q (q (w 0x12be2ec827688b7 0x2ea226ec2bd0009 0x12bc329453f8a4a 0x1ba621185b88d57) (w 0x1a023d4c3850901 0x3f43d448d78aee 0x24162998b5c8f53 0x1d944ffc2c11699)) (q (w 0x124c11d4a69800a 0xa8c024868d018a 0x181c42a812701ea 0x29a4556c0fb163a) (w 0x122c25184b50dde 0x2b145cf4a69832a 0x117c05d82c114ea 0x21541ff86cd07c2))) (q (q (w 0x110c53487cd0eae 0x140ca848b0c0e 0x29a61af845e8d9b 0x2c12366c8610d99) (w 0x24cc15a4ac59126 0x219c0024b058272 0x22b2002c4ab0d9a 0x21541ff8195155a)) (q (w 0x121c21d87268d9b 0x12ac22a84c70992 0x20dc19f4005800a 0xbc4180835890ab) (w 0x219e15f8359933e 0x4241a9835f00dd 0x1a6c074823b0902 0x1be221845f115a)))) (q (q (q (w 0x9240f3435f896a 0x3bc11d423f847e 0x219a124c6070926 0xc9431282bf147a) (w 0x1bc53484a688bf 0x110c06380e90476 0x140ca8b1d0c0e 0xbf42034005896a)) (q (w 0x1e343dd87590f4a 0x187c0ae8c5c80df 0x1eec26e806e8477 0x1be0028b1d0f9e) (w 0xd7a221c4d117d5 0x1bc0ca8607018e 0x101a037c6cd163a 0x1d640cac2bf060a))) (q (q (w 0x20a43c68b1d0f4a 0xd7e00287cf00de 0x2ec22a836306a9 0x12ac58e82490eb2) (w 0xd7c002806f1052 0x1be3598442800b 0x172208fc893023d 0x5c00e42498b2a)) (q (w 0x172a1aac0110036 0x8721afc4390a66 0x145ff421d8056 0x6f600b81bc800b) (w 0x79a221c0171721 0x9944634493863e 0x231c2fe88e6894f 0x84c0c244dd8a56)))))))))) (q (q (q (q (w 0x1625b80048d37 0x2f72366c54509c1 0x2a043c448678322 0x145ff48c7826e) (w 0x239e17081e6800b 0xe82249c3230925 0x5ba4cfc61b15aa 0x29a60df81c70a5e)) (q (w 0x2ab605f80c50d29 0xeaa58ec5810ce1 0x256c61d4b2987ba 0x9da5a6c62717da) (w 0x10ac2644b5d83e6 0x2e462c085b296ff 0x2ea606080c91865 0x14bc2ad861714f1))) (q (q (w 0x5bc0e04a799736 0x223c26e4bcb9896 0x223e35a86ee89bb 0x5425edc2e312c1) (w 0xf741d24beb83e2 0x7de1b181f697e3 0x25321b1caa90679 0x2fde203896b047a)) (q (w 0x145a4dbc9b70a35 0x7d45964bff92b6 0xac2608c21b180f 0x5644844c1f937a) (w 0x30ee2c885169213 0x13d2625c43f0999 0x79a62ec55b0a5e 0x14c04f4c618ad2)))) (q (q (q (w 0x31be25f84c298cb 0x213a5c8ca551721 0x213e27c84f50072 0x79a642c5d90ce1) (w 0xa34144826702aa 0x15f40bf85069917 0x2ef62a68bbc82ff 0x3232647c3050e85)) (q (w 0x32362dc85b307fa 0x327e2dc83fd0b65 0x22a62cc86231151 0x212653c0630211) (w 0xe0c44f4ca98aee 0x32ce1c28c42913f 0x13e265bc02b0eed 0x2ee22f7c5e30bde))) (q (q (w 0x128443c4bb98a4a 0xafc5e04cbb8946 0x32f621885cc9783 0x7025fbc2bf17ed) (w 0x117265fc1370272 0xe2462146498c92 0xdec6544cc18716 0x2d3411682ae9953)) (w 0x542661c19118e6 0x87413a46a98d52 0x74a10ec6150eee 0x1d383e2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16617114660564635238629881849370001412),(2,712789),(3,1139543212446818480),(4,3099287203109908037636),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,85771705958532),(16,26391030702085),(25,98967322140813),(31,360328107061862407),(55,118478530806414892184436742),(65,109962438246537),(66,1071984270166769830),(67,663568504858268763906440986628),(71,8043703740382571544709),(81,563013732343971899),(113,8892375597402300137668),(122,47832917008403),(128,73751411787505791117221909),(141,4624929188316085767854326434472084),(143,77075810226505036154028182),(150,572017632124526614),(151,138554573168781),(152,73753035317191154398240964),(153,125908377288905),(154,1139543212245352635),(167,10773132750418941878293),(168,10773348923201055662084),(169,722989929860829607499663720452),(180,810742502202318980),(181,1026919682631073957),(182,1026915284316102788),(183,1026919682631049348),(187,508963389318750249),(191,508963389318815791),(193,17531416839961858464342022),(194,10847144907794660253702),(195,10847144912193109417990),(202,1139511322381402269),(206,819750800968704134),(207,1035925232349929606),(209,35062907538965853551075369),(210,2029367050631890780169),(216,30829748429675369062522886),(217,572025879736934495),(218,9408979020801096720553),(219,3800484190580187258921),(220,1139536064345972893),(222,981897982156013608),(230,16979435581),(232,131957302001805),(233,558479892791279653),(237,309521886338974378258642616396),(240,43985364615209),(242,12818243637),(243,102266259734690),(247,490917101146767368),(251,1139532765743784084),(263,3800484172986658922532),(266,33247747683392912806502438),(268,132503299235997),(270,2028451434957481460533086279319558),(274,1144046262788169905),(285,1031427681043259561),(287,1085469776657326242),(292,9408924974858399776943),(305,626466877892184881976044699798),(314,32988905898004),(318,139104396026044),(322,9335011878529454473350),(323,5838635016),(324,846777897163456660),(329,9335079423179291426978),(332,36876517584269138131869719),(340,9335097462319832539309),(341,1130537661184376980),(342,1148557009174192318),(343,855785096552431766),(347,1148557009375518910),(357,37783211994021603106471980),(362,981871040362856588),(364,118761550553109),(366,9076897086833086128283),(367,4612235521361185251373),(373,8892371093802672767172),(374,1819484489450373164),(380,1139514621251829917),(404,77077913371508819166044296),(408,12819259447),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(426,119860593524892),(428,1148519071391957149),(429,9335151482972084183202),(431,1085498365570318505),(433,1085471976418918562),(443,954875284611965060),(444,1026932878649892996),(447,508963389319012425),(460,113263121064070),(461,126457663250566),(464,1139511872942579874),(472,8707894637619850805385),(473,609138439011897359808215982246),(475,1085498367919128721),(476,8855504633849214902420),(481,224306412503116),(483,923326993851793540),(485,47833453879334),(486,932334193106534532),(488,62129789706317),(489,986377388634980484),(490,604186074354943536044875022504),(491,119860593524899),(498,30829748465705265861550086),(513,38387453479846891496267846),(515,846777897297715362),(516,572019280922140745),(518,1769679),(519,140201759989950),(530,504452641725202508),(545,981897982156128310),(553,119860996235410),(557,1139511873076797602),(559,140200014848157),(560,50583239688212),(566,118761551593620),(570,9335133490566424862868),(583,4280086028997496553522),(584,522469789684899860),(585,105015642783906),(586,283753167957860360),(595,8523224525002711048342),(596,1139536062399815848),(599,554006529867948068),(617,8194407951708271570803958917775410),(620,37936372719621),(621,55617339886213690410459230),(622,571989053461507392895953584260),(626,37783212016544552132837412),(631,1049447026616762533),(635,1062977070777794724),(638,1071984270166614182),(652,69823878703367138647023751),(654,32989040254996),(670,143617668984422448746939432964),(671,9003051565391419875492),(672,14647106647829904506884),(673,563013732344258651),(677,2353039319001465177594693394219044),(684,74357498236005667501957255),(695,1135039063399366860),(696,1080994217999302828),(697,1135039063399170220),(698,1135037413527748780),(720,1080995317645164718),(721,1144046262788145326),(722,1144045712428351662),(730,4169450593401734242312),(739,8892402627796626940069),(744,508962288800735305),(756,70126147096801536703266948),(759,1112516666678870180),(793,69825297096763),(800,1144052860663316666),(803,37783470284472382948671549),(804,37783470284463585781850132),(811,9076626847213796294806),(814,90714608631849),(816,16980476092),(818,224855966539780),(820,9335052399378812026932),(829,1787951593262489606),(832,140203706269886),(833,125355601207437),(835,213856219611140),(836,8523276326),(837,216055242866692),(838,218254266122244),(839,103366442475687),(840,213858904293420),(841,222652312633348),(842,224851335888900),(843,7748447747163028619411),(844,2656511300495478931460),(845,10847144917140509089798),(846,76471494881629914291544132),(848,3252501),(849,6571787946316979175824718033092612),(851,3219749),(852,30225285519868054475153412),(853,4612208486565724725284),(855,118478493701241618152095750),(856,3186983),(858,3252519),(860,1825632288867770111421064421892102),(861,216057927548972),(862,14646976032994075500562),(863,217707194990636),(864,213861052039244),(865,222105241501740),(866,224854020571180),(869,216060075294796),(870,1067416890140016676),(871,62129655373895),(872,8523595835),(874,463901001410486280),(876,486444289657053225),(877,3252549),(878,3318085),(880,490936345016475718),(882,3252551),(883,3318087),(884,101553938298221154844344368),(885,222657145061452),(886,218259904036963),(887,217709342736460),(888,224307217989731),(889,3318109),(890,70124486754715918436475046),(894,22541464928263),(895,756685010740740136),(897,1026900988382969956),(898,900800198816596040),(899,954843394345042004),(900,1134987379439861884),(905,1143994578694602878),(908,1080944183911415920),(909,80273342496854),(910,819735405523927094),(912,140200484135007),(913,80274013601924),(917,14315051745353585434628),(923,309517956776577237111638802478),(926,8781695141208258961583),(931,1035908187637710950),(937,4612235521361185718349),(941,77078356160951919157158050),(943,68726255427661),(945,14295892169),(947,810728206269186100),(948,8523251547150365327510),(949,16174981321),(951,132503433552034),(953,69825297080375),(957,1148544910922014895),(959,68725651431484),(960,287220224957064503152760487942),(961,9335079425378516115624),(963,68726255394893),(965,486444288650321940),(969,7047475985855619457078),(975,238713322789208069),(980,391858252457369607),(986,1031443076219117701),(990,9003042556542897651821),(996,572019281996005414),(1000,68726255132717),(1001,454900949786730537),(1002,454893802491289620),(1003,287220224957064504800886964228),(1004,56630687752199),(1005,4612194980714644938793),(1006,56629010030633),(1007,563017031214735420),(1008,8560329705973257527462),(1013,1148550411634647238),(1020,56631426015279),(1026,35062649252997232725401638),(1031,47832446869511),(1035,14899904657),(1039,255033179546553315131432206357),(1040,47831507435527),(1041,3763586205431351590988),(1045,463922444504809545),(1046,6936804533563372576901),(1047,69827377741886),(1048,69827377741879),(1049,9408695262138332397718),(1050,4612208495363965493316),(1051,140200551743650),(1052,69825297276990),(1053,108313439240333),(1054,46733271162933),(1055,463909248217432086),(1056,463922444504735766),(1057,67624126308374),(1058,572008833883758614),(1059,51682885394454),(1060,34088551882774),(1061,47832917008437),(1062,140204713017557),(1063,604184865318429938479321612437),(1064,69827377725500),(1065,47834259308599),(1066,1148519071861801122),(1067,7969952822025367494789),(1068,8744711522236567945300),(1069,60480052568134),(1070,140204713083068),(1071,201766424133708),(1072,17114833077),(1073,69827377872990),(1074,46732935602212),(1075,8523251547150365376681),(1076,16980590773),(1077,9002984002601856114889),(1078,69827377872958),(1079,1148557009576886460),(1080,102266461036706),(1081,954868135906754644),(1082,30240126828564),(1083,139104663273524),(1084,3320765255823988736044),(1085,9002970478057333629075),(1086,36876517584269138131869735),(1087,563013732343963701),(1088,139100905979958),(1089,522473086676000804),(1090,139104999612573),(1091,9335151482972084224162),(1092,1139529467276443796),(1093,122601385639958),(1094,139104395829436),(1095,162184005533772),(1096,7010591510958125162646),(1097,1148522920622260386),(1098,522474188402360356),(1099,76473450484245340299215005),(1100,1139511323186798761),(1101,1783487578738401321),(1102,463926291520200745),(1103,4685981958111746515017),(1104,1148550408480153769),(1105,572008835561537558),(1106,8560320698775009566884),(1107,33854018585810625662386222),(1108,1148557008704356559),(1109,819754646440476726),(1110,1783494178157273166),(1111,623995533130310267332200071364),(1112,1139514621721690274),(1113,522450545815232548),(1114,139650661785726),(1115,37783212016548400624795684),(1116,76473561146694288360972484),(1117,34088551882790),(1118,76473561133174690835505300),(1119,522476937181552708),(1120,9335151505514488570013),(1121,75566866777478066511241399),(1122,454892702644117542),(1123,100617461981308),(1124,572025879938302044),(1125,1085468677548294301),(1126,8855464076159572877366),(1127,72846562326915467196104877),(1128,76171219038349435975893196),(1129,1148555905367113890),(1130,14564360265),(1131,140202632265839),(1132,4280059002999135305748),(1133,12617900199),(1134,76171219038349435975631020),(1135,1085495065357181009),(1136,40136872591401),(1137,1148518522240155798),(1138,4612235521359776161861),(1139,619027450555899340452879679642),(1140,423386199232012307),(1141,14610393325660497461292),(1142,1040433780048076967),(1143,936841640957542536),(1144,855787295642820753),(1145,4612208495363965493268),(1146,563009333827764284),(1147,103915996954786),(1148,589329584920792349826102902918),(1149,981897982156251301),(1150,4280027468455894876180),(1151,900812295524917382),(1152,9002839869819446468756),(1153,46732801359908),(1154,1085497266058690729),(1155,88255274414892394825711620),(1156,9335097462319832473769),(1157,4161200166),(1158,69825297104947),(1159,62128782958640),(1160,4827785482278566801817606686490711),(1161,9335133490564545355924),(1162,9224227824150620070042),(1163,1148557009711120574),(1164,30240126844950),(1165,391851654179504150),(1166,8560320698775009263749),(1167,563017031214735452),(1168,454892702174330888),(1169,563013729055580196),(1170,1098995421161226261),(1171,454903698095939622),(1172,75566940623001156706558099),(1173,118761551200325),(1174,140202699489415),(1175,1085498367650930864),(1176,40135395975206),(1177,1335447),(1178,69825901289545),(1179,495452589698629654),(1180,855785096418181265),(1181,1148521271421845649),(1182,1139548161054711981),(1183,572024230469492830),(1184,1237125),(1185,846771848238760081),(1186,631419243840446821342454792354),(1187,8855513620157480370320),(1188,109960826789897),(1189,572013783363805225),(1190,103915527094429),(1191,105015373389846),(1192,454910297112084500),(1193,27203708975711765798461486),(1194,68915708522567426263720084),(1195,9076694401758298259591),(1196,846777897162416149),(1197,1144046262788087982),(1198,38387490413869084560539692),(1199,15089900570890291265540),(1200,32988906012692),(1201,47832715681845),(1202,4280099517803394138117),(1203,69827377684535),(1204,1148550408480137378),(1205,828762948562600093),(1206,14497194185),(1207,16174948438),(1208,16175005901),(1209,9335178535360402325708),(1210,9076870067985173766183),(1211,9076838540034976899143),(1212,1769553),(1213,4612208498113348403236),(1214,139654889177183),(1215,1130538758749741231),(1216,125906632220841),(1217,30225949719762040749342724),(1218,8523251547150365376687),(1219,463901001544704022),(1220,463926292795432998),(1221,131400163344478),(1222,846777897297658001),(1223,69827176357950),(1224,69827377684542),(1225,1148519072331612326),(1226,16913170549),(1227,8855473099851636269140),(1228,1080973869248733255),(1229,463918595878494230),(1230,139102919237789),(1231,1139514072167260329),(1232,391858251249393671),(1233,572025879736934494),(1234,9372085538152712339582),(1235,9408911461310067622054),(1236,108307264643080),(1237,9408879917970197176486),(1238,139102718107836),(1239,1085498367449571504),(1240,9408911461862038323366),(1241,12617973823),(1242,12348547133),(1243,74357498236005667636035718),(1244,69824827285557),(1245,140204176162999),(1246,105011884302423),(1247,8523224525002509566087),(1248,140200014946454),(1249,8449437547608159715461),(1250,9076874545743393079471),(1251,9076626847213997645974),(1252,1085498366040080493),(1253,8523251547150365401238),(1254,105011884302430),(1255,39035414544391),(1256,572019282331623472),(1257,74357940935336641697374386),(1258,1085464276951466120),(1259,846767450192248965),(1260,56631627399206),(1261,139100838797477),(1262,139101979844796),(1263,9408947495607328972962),(1264,73753367372096930460573897),(1265,139100905914530),(1266,77078097870478052255260838),(1267,7969930299079092404295),(1268,9408947495606255190178),(1269,9408947485154249990166),(1270,309519165997544756919897989124),(1271,8449437547607555735699),(1272,8486403092793753395252),(1273,14647138180724011745284),(1274,222657480679500),(1275,8855473082259450224692),(1276,15302295669),(1277,391851654649405462),(1278,454896551270432809),(1279,140199880630434),(1280,1139511873076740241),(1281,1098995421160833093),(1282,604186074244249544311061151885),(1283,9002857885867424759941),(1284,563009333827960868),(1285,3136320334185749331972),(1286,31131979875570177766735876),(1287,1148557009710989502),(1288,131399223705648),(1289,14497161361),(1290,91820294275113),(1291,102266460979345),(1292,218256749289476),(1293,4161200178),(1294,4685981958111746252841),(1295,495452590638030889),(1296,1148555360442638431),(1297,5839044627),(1298,102266796646454),(1299,76473302878739515617616004),(1300,4161200147),(1301,1098981675453816996),(1302,45633893752854),(1303,139104597016763),(1304,9002984002601855918237),(1305,454910296977907753),(1306,247725470047715335),(1307,1144034165945630846),(1308,140204712902839),(1309,1107989974220185750),(1310,1107989974287311011),(1311,131399223705680),(1312,563012082607079492),(1313,572025879736918076),(1314,76170739305852197136924732),(1315,1747430194417139756),(1316,27203708975711765798486060),(1317,12617908287),(1318,56630687899667),(1319,68916630976875148755771549),(1320,4612208489865736052791),(1321,563013731270230075),(1322,69827176046639),(1323,1148555360108077246),(1324,504435047391412268),(1325,4280131069388460826629),(1326,25390246441303524251942918),(1327,1098981675453816980),(1328,19042574141505591390339090),(1329,1148550411634647206),(1330,30239858483222),(1331,981897982156111924),(1332,4888516330822665503396764843049092),(1333,16175055060),(1334,56631425687559),(1335,522476937315917860),(1336,59380540940324),(1337,140204511576247),(1338,12685058172),(1339,139100503318676),(1340,1139543212245418153),(1341,9408924972660920287408),(1342,522476937315917892),(1343,40134926188580),(1344,139100503318692),(1345,1148521271422017712),(1346,522473088353935396),(1347,1139514071965794452),(1348,139100368961684),(1349,28110329535436439895031814),(1350,9003096605238333579460),(1351,8412697195593711812805),(1352,1148550411634589886),(1353,134702322122836),(1354,72846340826363998915141768),(1355,139105000128621),(1356,43985364631593),(1357,33539064520742),(1358,108312969494662),(1359,74357461157846294518423702),(1360,36876517584275186922176533),(1361,1026940575633997924),(1362,55528558764037),(1363,91812442480648),(1364,132503634845858),(1365,105011884277854),(1366,224855832305670),(1367,14610325770565971460142),(1368,139649856028784),(1369,3691397158),(1370,1148557009711145167),(1371,1148550411634221218),(1372,495452590436966473),(1373,33853944789827131569438764),(1374,15053047628335000698926),(1375,88859811120683203371794438),(1376,74357830281905344559374511),(1377,119860593524822),(1378,5172623571047844377542671662915746),(1379,454903699236519941),(1380,117110270763165),(1381,495452590638293065),(1382,604179119931819685171450945606),(1383,9335178535357113548962),(1384,906210194089666827543604756526),(1385,9408979019151762096290),(1386,1098981675520925859),(1387,117110136283270),(1388,1148522921024987298),(1389,132503769120913),(1390,134152768102563),(1391,1080983771162443888),(1392,7859209291242790887558),(1393,119860794826887),(1394,73752444949314404689027219),(1395,1148555359906750654),(1396,923341288241266833),(1397,604183655728356383366185123981),(1398,77078356151936474907336882),(1399,1031441426750709908),(1400,117111478845588),(1401,463924644064911433),(1402,563005485335814217),(1403,1067478469435760772),(1404,12027664488512367419431),(1405,8560081976655523119113),(1406,463901001544548359),(1407,255033179546539802133392408580),(1408,56631426162767),(1409,14462814868921438027822),(1410,1107986675685277859),(1411,722992045518114597826852093956),(1412,65289669010057028514947217),(1413,122608969900166),(1414,122608969900183),(1415,119859250946199),(1416,7859218307238809895077),(1417,828762947890700311),(1418,122060287893705),(1419,113261375840399),(1420,126458804101254),(1421,563012083211083824),(1422,572024230469156911),(1423,122601385640006),(1424,140204713058533),(1425,4612194980716322824252),(1426,734156016010969188),(1427,65894058146388948185825332),(1428,418877101442629640),(1429,8892375604549595537584),(1430,274751466596843564),(1431,14610226678178284904519),(1432,47832446959624),(1433,47833453936695),(1434,139104395632813),(1435,1098998719897436308),(1436,27203708975712865108738092),(1437,73753367372096930460377261),(1438,9003074085041173471396),(1439,563013732343971891),(1440,7859218293494646087828),(1441,7859128219301800099880),(1442,122060086575305),(1443,1071984270166507591),(1444,140204713083037),(1445,4989943235330579381132507864924200),(1446,76775645023141753464930473),(1447,572019281391935567),(1448,28413077566733106960474116),(1449,161084493905996),(1450,4990047236500344252625270697410694),(1451,132506051059913),(1452,51682885648403),(1453,604179122219697897050993868934),(1454,4280135550448905371693),(1455,132506051084489),(1456,131404458352765),(1457,4501528025423478710325),(1458,1148550411030347951),(1459,972894630990553221),(1460,16175054993),(1461,74357719601440902302261449),(1462,9408884439714182586569),(1463,1148555360108077278),(1464,391853303446970388),(1465,140203706147006),(1466,140203907473598),(1467,8892375597402300121224),(1468,16980476061),(1469,139105000128669),(1470,1139542662422175892),(1471,16175055055),(1472,170160459294859547969547302448268228739076),(1473,8449581680390569533588),(1474,140204712960173),(1475,12818243634),(1476,4161200181),(1477,12349472831),(1478,8523276341),(1479,14496292945),(1480,572024230469533743),(1481,562982942461566996),(1482,91813382119446),(1483,72846340893922941463986312),(1484,74357719601440902301950087),(1485,139105000104165),(1486,572025879736934462),(1487,99516339667092),(1488,1031443076219478164),(1489,1098997070629601427),(1490,47832447107091),(1491,8449581680389965119635),(1492,25691813727839492241530886),(1493,140204712829085),(1494,9335151509362980856004),(1495,391858250309730311),(1496,1135039063399170237),(1497,7674768869354344947848),(1498,8892393620597305114799),(1499,1049465172316979241),(1500,69823915520293541906776200),(1501,1818705),(1502,37783101318059662709833774),(1503,13503584177088541343783),(1504,1148518521636176022),(1505,1139529467276443844),(1506,7969952820925856006277),(1507,8449437548707872800916),(1508,1035947774888738918),(1509,574473093789347045242760929446),(1510,4612235521359306440781),(1511,69822882502617717389164677),(1512,65289853509024612403519621),(1513,423386197419933718),(1514,981901280825409620),(1515,923324245609709713),(1516,13503584176538181550119),(1517,103907406004244),(1518,8523251547150365376678),(1519,47834460635158),(1520,9408911461862038323398),(1521,51682885427238),(1522,1837528577726980174),(1523,38386715538020300621275180),(1524,887308094182588581),(1525,10773348932546904498180),(1526,1040457421293019305),(1527,1842018980395655174),(1528,418877101442646084),(1529,423386197889835030),(1530,51682885484599),(1531,100616656666781),(1532,20771662175341759998300098717779378182),(1533,4612235521359775965229),(1534,6308946002),(1535,5152341178370962201361576002699430),(1536,73752924623204367514050724),(1537,30829305680793252013326340),(1538,4612208486565254938669),(1539,490925898380771374),(1540,54432134520854),(1541,4612208498113482891300),(1542,8523538487),(1543,4612208498113348337700),(1544,4095668111361614233652),(1545,20771540473460729351269417408069271558),(1546,16175055053),(1547,62127776063527),(1548,17114464463),(1549,17114456265),(1550,1148544910854865065),(1551,609122116668419431171762397271),(1552,4612194980716322660393),(1553,108307264643113),(1554,69826371084375),(1555,8523726935),(1556,6107619410),(1557,572017629976780822),(1558,30830486416546749686530052),(1559,38386900045993434027507756),(1560,124808865546388),(1561,2140029502323630850052),(1562,463924642588180487),(1563,201761591705604),(1564,51682885648391),(1565,74357830281905344559308966),(1566,1026913079789002789),(1567,161079661477892),(1568,2353007120167293719528285115924486),(1569,3320765255821304053764),(1570,495452587550883862),(1571,495452587550908438),(1572,4280099517803394310164),(1573,16175005841),(1574,116558701961237),(1575,130303739011220),(1576,418884249006489676),(1577,15906357421),(1578,8707908163811694452869),(1579,572024230469533775),(1580,35062833720445117183467541),(1581,218254601764868),(1582,76473561187226685007012004),(1583,8523538514),(1584,9335119980315284979874),(1585,46732801130504),(1586,7674638251220450476167),(1587,9076653869361651949734),(1588,522473088689348653),(1589,9076901570639759335590),(1590,463922444504588329),(1591,1144034166616752334),(1592,9076870067985174806567),(1593,1071983720276615337),(1594,8707908163813708046500),(1595,238717171281231877),(1596,9076622340864583655447),(1597,563013732344225877),(1598,69826572509271),(1599,40135395975204),(1600,1704031),(1601,114357733138494),(1602,69826370846771),(1603,454892702644117512),(1604,30830929165428868883472390),(1605,604171565474004528048507207828),(1606,4169450598901238792240),(1607,139100905963572),(1608,201764276387884),(1609,279808000370424894123485380652),(1610,4280131070491999248425),(1611,4612194981816908029993),(1612,572025879938302012),(1613,255045269358156281734655688708),(1614,4058747620857078947877),(1615,62129655373872),(1616,508966136688746544),(1617,105010273116201),(1618,810742502202318997),(1619,40133650972679),(1620,1044962118283944007),(1621,20771459338868439557598223172127744046),(1622,30226244885681618611650564),(1623,309515537338333352333466976260),(1624,314465485176787228646323568644),(1625,222855504085979456873701720068),(1626,69825095983174),(1627,3136216737647807332357),(1628,463926292795170823),(1629,37782363340203724858834988),(1630,8892393620597171101872),(1631,1044936280432255139),(1632,31133160660864922755940356),(1633,628946084029577244935070228630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753376,get4 s2753376 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753376 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dde09b8c5d0f09 0x221a62ec63910e1 0x102c2644cc58442 0x1541cc4cc78826) (w 0x11fc06e84da9993 0x16f62de89de89b7 0x20dc665c59b0cf9 0xc143a8873f13c6)) (q (w 0x283a666c6350606 0x333e31a867d082e 0x221e19e8241110d 0x2afc0d786b51135) (w 0x9d40e6878a99a3 0x334e12e8902839b 0x2125b1c61516c5 0x158c41b4cd58b1e))) (q (q (w 0x33660ff816899af 0x336e15b8cd710dd 0x185c2798a2709f1 0xadc66b85c4944f) (w 0x13e22e2cab70b1a 0xab21b7c36f02ce 0x166c28b42ad8b36 0x2ffe5ff851a99af)) (q (w 0x278c18188370559 0x226644c8492855b 0x1c1266ec04d00fd 0x337e00d8011002e) (w 0x116a1adc35b0679 0x2fac41e445b857e 0x6245e5486590ca 0xafc4c94bcb857e)))) (q (q (q (w 0x4d45544beb8eca 0x33561c88cd4826b 0x188c0f388ed19ad 0x22e61b488b899af) (w 0x33862c6858f146d 0x2daa671c56303cd 0x16545694b6b8b1e 0x13d2186c2f9061a)) (q (w 0x32a2569c3d503f2 0x2b040f34ca982e2 0x2072672c5f50c72 0x83e0a387cf041e) (w 0x318259ec5211679 0x159c32d4c618c72 0x197c630866099cf 0x166c39e4c6185f2))) (q (q (w 0x324e2bd8c9299d3 0x442675c14104ed 0x12742294ced8936 0x230c17080b7816e) (w 0xaf425342e184d6 0x129e2938cd4893b 0x2302545c3e11515 0x180c46448c18c3e)) (q (w 0x6d616081b49193 0xdba3bbc13d0eed 0x189c560436f8c3e 0x2dae2938b6a9583) (w 0x2fea66ac61719cd 0x11246144bfb8c1e 0x259630989649853 0x2c1216fc60f05bd))))) (q (q (q (q (w 0x182c4bd4b058276 0x101e15f840692f7 0x267a1d0c2c10741 0x2b54645499f8582) (w 0x318630b8c6095ab 0x2d6a602c60f1809 0x18345e64b5b8c42 0x185630a88d8979b)) (q (w 0x1ae246cc6030ca5 0x192c60946b9870a 0x2e065058b808c97 0x6e25fcc60f17f1) (w 0x185c3bb41b99182 0x230617f899e8eef 0x2e02450c2bf1141 0xd4c4a8499f8c1a))) (q (q (w 0x198431c8ce292a3 0xbe617c8b818cbe 0x197c44686370885 0x17b42fc82b89827) (w 0x162e648858a9917 0x46a671c14504f5 0x198454386390406 0x46e1858885133a)) (q (w 0x12ec496801b164d 0xfa41bb430b897a 0x7fc1ea4885875a 0x225a1eac4d5167a) (w 0x225e2d387770ab6 0x186c4588a2f03cd 0x1e342c689b0925b 0x197a4d8c139027a)))) (q (q (q (w 0x335a517c5f50bce 0x224c5ee85fd04d6 0x12ec56f4a878322 0x7360a381cc964f) (w 0x11b2673c63712e5 0x12145138cef806e 0x1354291836b114a 0x156c1ea827c944f)) (q (w 0x113c44443d58a42 0xc946674cf1819e 0x33465d78cd0999f 0x172a679c2ad10b9) (w 0x33bc48e4cf58b22 0xc8c4434cf786ea 0x18d449e884c99f3 0x90c19e493d8c32))) (q (q (w 0x33f618282f919f7 0x33fe09d81390569 0x2afa680c19703cd 0x12145094d03828a) (w 0x22406a811c9427 0x12041ff8c2c9a0b 0x341e2ef825d108e 0x15dc28a83af0999)) (q (w 0x13e42a288590b66 0x185c26a852309ea 0x4fc0a381a70fea 0x1f8c397827b0876) (w 0x42403680671a0e 0x1e5c304882101d2 0x1427f86430f5a 0x148c45248598c4e)))))) (q (q (q (q (q (w 0xdc427d4d0989aa 0x221a685c6190ace 0x343630c8a130eda 0x25264a48a270e65) (w 0x1db43f385690925 0x19844a48a131a1a 0x9ec13c814705c6 0x42403680671a0e)) (q (w 0x208427f860901d2 0x1eac50987269293 0x2524074810900da 0x7cc0f585b89293) (w 0x20e418788869a0f 0x1c943a0847f060a 0x33cc3d280e9096e 0x216430c89490eba))) (q (q (w 0xcec662834090b3 0xb0c30c88811293 0x1442c87650f82 0x88611081e690b3) (w 0x2d52662c5770259 0x16c25aac1910c4e 0x57c48e4d0f8842 0x16fc1124d1189aa)) (q (w 0xdec0e184c9010a 0x211c240805f0956 0x343a112c5df0212 0x152661283c30a92) (w 0x5344b283571105 0x1f5c2c085488b7f 0x9d412e814b0d2a 0x1744377454984f2)))) (q (q (q (w 0x174623f89f30892 0x189c15f8b0508b5 0x18a44c7488390b2 0x259619e865f061e) (w 0x1ca4127854905c6 0x14a43e5810900c6 0x14943e2852b0f7e 0x1f0430c8cf30f9e)) (q (w 0x10240748765000a 0x18643b28cf30f9e 0x14a43e580050f82 0x1f142df852b0f7e) (w 0x182429585250f7e 0x15dc5cc871c8b7f 0xee406a8671019e 0x1d1418785ed0c52))) (q (q (w 0x221c517865f0cc2 0x1f3c3e2854905c6 0x143e0861919e6 0x8921dcc7cb0eca) (w 0x9e413a88ed027e 0x24244b282e305e6 0x1ca412783b909aa 0x16fc031840900d2)) (q (w 0x1f0430c8cf30f9e 0x18240848765000a 0x284c39442258f96 0x12ac66285ca8773) (w 0x1ca41288b69087e 0x16fc1dc87bf044a 0x1f0430c8cf30f9e 0x1e9c0748765000a))))) (q (q (q (q (w 0xae2112c8591106 0x9e22a4c89304d6 0x17f45ee45bf84b6 0xdec2bb830f0a3e) (w 0x11fc241812d1072 0x220e25b88598c4e 0x30ac2bb8b471665 0x25960778b9501de)) (q (w 0x6c24c7cc0d0449 0x84c40781f1058e 0x212c1508b310a3a 0x2d1e077825910ea) (w 0x36a5cacca90259 0x11b42fb844f16f6 0x2e661b584850266 0x1d0a654c0cf0ecd))) (q (q (w 0x1eb44c787bb1756 0x13fc00281a1168e 0x6945a3498f844a 0x696077825910ea) (w 0x30343dd82ad1275 0x2cc40d287610e4e 0xa5427f898f0586 0x10b45ea41a5844a)) (q (w 0x263e3098c48844b 0x31263ae8cf30f49 0x6440c682f90e89 0x8fc0034cc58272) (w 0x163c1cc8a8f002a 0x18dc28b851b08e6 0x17b42fa85f70c72 0xe62687c5290c32)))) (q (q (q (w 0x146c28b8415002e 0x18dc23988ed06e2 0x18642f685f70c72 0x2e82476c52509aa) (w 0x262c4884ba1890a 0x2aac2fa85f90c52 0x4cc476498b8c52 0x121444448ed8bee)) (q (w 0x12fa555c5f71a1e 0x2d5c2538889089a 0x78466f4889890a 0x1074048842d037a) (w 0x19842b484c9023a 0x5c00d83428123 0x2d5e1ba837107ae 0x6c687c34708e5))) (q (q (w 0xf5c00b8011151e 0x4e40cb82f8951f 0xea41a78cb29a27 0x10045574cb38756) (w 0x2abe241812d13e6 0xafc441c0e91105 0x15a44764d158322 0x23b65bc865f1226)) (q (w 0x186468a87451102 0x11cc2108c229a2f 0x27cc22084490dde 0x102425b80e908fe) (w 0x18643a087550e92 0x104c20b85149a33 0x2d5c1ba84eb0122 0x11cc1a589dd1226))))))) (q (q (q (q (q (q (w 0x197c51785f70c6e 0x186468c830516f2 0x11d2048c6271a2e 0x2522513c485144e) (w 0x34663b288810586 0x2ec68b8a270122 0x24630c81a50186 0x225c32f8cc51555)) (q (w 0x186468a87451102 0x1abe34586ae944f 0x83425b8aaf01da 0x1b40a38921035e) (w 0x1dac1ea87490e9e 0x169c30c84ff0e82 0x197c25b898a87ab 0x30c1ea83051a26))) (q (q (w 0x2445138619017a 0x289c68c81a50176 0x18640d280bb0122 0x2dac29189128123) (w 0x104c20b84870a2a 0x126c1f98bd5081a 0x7dc5178117023a 0x7de3a5830516f2)) (q (w 0x1404887c10c4e 0x221a048c1a50176 0x474627883b0926 0x1b5c1b243d5860a) (w 0x20ee1ed83a68937 0x2de432f83d50555 0x2ec3a183d5860a 0x21dc3b087ad034a)))) (q (q (q (w 0x24604887a7000a 0x4b423f821b1071 0x5e40044877955e 0x51c0a080029227) (w 0x23b618288ec8007 0x2aaa4c5c3051291 0xbe444b865f031a 0x30340484897860a)) (q (w 0x1d6439f8cf28123 0xf543e74a278c32 0x18645138bab0f1a 0x69404880bb1557) (w 0xe12c8002955f 0x23b4662c2c31315 0x18645138bab0f1a 0x2ec55788ed852a))) (q (q (w 0x7da557c1a50122 0x1455787ff0c46 0x7de0d280910176 0x1d242428ba108e9) (w 0x23b64768aaa955f 0x2ad42b084bb06a9 0x18d4311884d16de 0x225c66243558eb2)) (q (w 0x186405d878d07aa 0x2440d281f706aa 0x158425d8a8e912f 0x21345b78ab51642) (w 0x2ec44b86350c46 0xe740d281f70c32 0xbe40cc8888912f 0x18643c687f1050a))))) (q (q (q (q (w 0x2a3c1eb82849113 0x2c842b084bb002e 0x188c4268b6f156a 0xd5444b88890c6a) (w 0x7dc0d280bb0c32 0xc3444641a58122 0x12ec5fa8bd50f82 0x2dbc55a830f0956)) (q (w 0x1d2c31a8623056e 0x7dc0d287710ffe 0xae2048c091000a 0xc404d41a581fe) (w 0x11fa01ac379006a 0x23aa0fbc4ad0892 0x10842dc85b70aa2 0x27ca142c6ef1136))) (q (q (w 0x23a207cc68d01f2 0x5cc45d42b78896 0x25dc23e430d8632 0xcfa1aac8390cea) (w 0x3f451a45518482 0x134e34984d29073 0x7343e980bb1405 0xb6413a48898c32)) (q (w 0x2af216cc1470fa6 0x185c59e47d38d8a 0x225e12c89fc911b 0x11aa474c625199d) (w 0x24da475c619089a 0xab466d497791ae 0x2a3e0a58afe946b 0x2aca555c3170361)))) (q (q (q (w 0x261a55ac25902f6 0x24cc471498784b2 0x149c58549338eca 0x4e409e89b10a3e) (w 0x17fc1584abd802a 0xe0c3ca4b0b8be2 0x2c8607d848318da 0x28d42c68abd16dd)) (q (w 0x28d631186350cce 0xce2662c0ef130d 0xf0a667c2510582 0x7641964cdb8892) (w 0x20dc3ad4d1383aa 0x1134300475b8606 0x345609d813d07ae 0x11ca68bcaf708e5))) (q (q (w 0x4400b834701b6 0x159c5ab83d70036 0x18645bd4d198c32 0x29e431b8b5696f7) (w 0x18dc56f4a799736 0x2ec1ea875895bf 0x34761a586d89a37 0x347e2fb854508e6)) (q (w 0x1d0417c832319f9 0xbe63ae86190586 0x17dc2ee86cd0cb5 0x51c30c888913fa) (w 0x198468f865e8d9b 0x73405d86cd05c6 0xc143a746cd8c32 0x18e424983629113)))))) (q (q (q (q (q (w 0x2224330865f0ac6 0x18644fc86cd0ef2 0x2b2c46f8a9899fb 0x1e3c29b87b313e2) (w 0x11aa46fc7ab0f62 0x262c3a04d1f8bee 0x1d3a4c5c6190eba 0x1de2690c3050d9a)) (q (w 0x212c3e24d238d9a 0xce418784930d9a 0x197c2b186391552 0x27e46918d210cc2) (w 0x11ca366c98b0c32 0x278a4c5c4fb194a 0x17242cb8d238e7e 0x1cfc55445978856))) (q (q (w 0x262c5ab82f30b2e 0x262e25d8b6e8b2f 0x349634084ab18d9 0x2a0415d8a0702d9) (w 0x11ca693c2ff04ca 0x17dc30c8a8909de 0x280c34e44ef90d2 0x21a42fb82ff0c32)) (q (w 0x6e460687448d3b 0x280e30c8b351a4e 0x34a60a4835709c5 0x212a5c0c9e31701) (w 0x2ed40f34a4b9496 0x17d431c8909047e 0x1d6211fc52f0ab6 0xc9c5b94bb596f6)))) (q (q (q (w 0x18644408c129a57 0x250466e8a689103 0x2f2c0c488910a66 0x94415f8a010926) (w 0x36c68b4a6983aa 0x17c42998b7b0cb6 0xafc5828cbf0bda 0x3c00c82510c32)) (q (w 0xbfc160828a9797 0x1a4a609c1370276 0x300c1504cdd901e 0x8fe11f8a789a2f) (w 0x222253cccc50e81 0x1d42444c741192a 0x199c4448c95944e 0x186442e884d0a8a))) (q (q (w 0x1d0c43089f91756 0x3252444c8611756 0x2eac333874514f2 0x5ec1e54a799472) (w 0x33cc3d989f1192b 0x29e43b0878f0cd2 0x4cc25d86670c32 0x2eac4268d19089a)) (q (w 0xe0c1e5466990c2 0x2b7c4b94a7982f6 0x2ec5be875495bf 0x1d525bec811039a) (w 0x1e845be87b70372 0x26964d2897296fb 0x1d6447683d5041d 0x186413781cd0176))))) (q (q (q (q (w 0x167c695420f8f1a 0x1df466287648b3f 0x167c4f1875d0ec2 0x186442e886111d2) (w 0x1d52454c4bd1152 0x37413148e9860a 0xf543aa42638212 0x1f2c24982630176)) (q (w 0x19842b48785181a 0x4cc3f6806d0bf2 0x1e8430c865f0bee 0x5ec4cc83ca91db) (w 0x6641cb851e8797 0x23a447649e38b3a 0xc143ac48e9904e 0x212c16189b291db))) (q (q (w 0x346c13149b3852a 0x1eec4d987cf0926 0x15a42fc878d0c32 0x1fc403688ed0cc2) (w 0x1e945da85f70266 0x1d44220899a84c7 0x2ec2398aaf144e 0x26ce07786190a3a)) (q (w 0x29341bf84491885 0x12144b64cc59336 0xac66287ab1a37 0x134453887d909be) (w 0x1ec43b08cf30f66 0x199c07787551366 0x217417185451756 0xfbc1ec886113f2)))) (q (q (q (w 0x213430c863512e6 0x2eac22d87449367 0x4e45f54cc59366 0x26cc6628beb8276) (w 0x5c457d83a69367 0x13ac278838310e2 0x289c3a882a10696 0x2ec2398aaf0e7e)) (q (w 0x3bc30c825912c2 0x1cfe2bb893689d7 0x20dc3d989f112ed 0x3bc275876119e6) (w 0x2eac49e86670c32 0x28e45d5874510c2 0x346422684bb0266 0x218417182f31366))) (q (q (w 0x1864426885d1756 0x24f646087ba89d7 0x25de3e78bf70eb1 0x21a40ae85f90515) (w 0x348a513c2ff0582 0x186442e8bab0b3e 0x11044458a0e9473 0xc3c05d84730be2)) (q (w 0x3bc30c884b0a3a 0x24dc18788d6941f 0x2c5246bc0ef1666 0x2ac06d4aaf890a) (w 0x2c562928cd695f7 0x18645ab8d191759 0x33161eb8346975b 0x1ed42fb8cd5002e)))))))) (q (q (q (q (q (q (q (w 0x2d5c5d68bc319e2 0x2a0e15f8a82975b 0x1d6e31282510eb6 0x120a5e1cb351259) (w 0x235e07788d70956 0x1c82402c17b1009 0x24d43d24cd5861e 0x283a68cc79519e3)) (q (w 0x18140d14a0f8696 0x348e4e885790347 0x1d42695c3250585 0x33361828ccd0c46) (w 0x309a647c2ff191d 0x18a454b4d2d93ee 0x24fc2eb84da952f 0x24fc2eb882a89b7))) (q (q (w 0x34c62a284f29a5f 0x197a699c19b17b9 0x1f2268fc6191a3e 0x186445e47c982f6) (w 0x2d0c4f181bc917b 0x22f449685ed0c6e 0x13543ae86190cbe 0x24fc54b89d09687)) (q (w 0x2a5e2bc8c4693a3 0x3e269ac0bb16e1 0x472079c9f301e6 0x21e207cca4f15d6) (w 0xe2442d4aeb846e 0x86c2c34d378af6 0x3cc1424d398cde 0x66c0424d3b8da2)))) (q (q (q (w 0x34fe18e86749a7b 0x172a2e8c37d0ba1 0x85c5814d4199c2 0x2c0e56589890d96) (w 0xea41d2802506c9 0x35161c188d69a87 0x351e06180bd0d29 0xaf41848ac51161)) (q (w 0x1f2a184c62504ca 0xc2432f4ac5836a 0x18643218ac5118e 0x226466743098c6a) (w 0x14c4452489985fe 0x352601584de958b 0x352e684815d0121 0x2e0412186cd11bd))) (q (q (w 0x2f22366c2c30c32 0x10ac0de84430fba 0xcf4187822d0b96 0x21a41218637000e) (w 0x1dac3668bc305fe 0x6dc3b5876c800f 0x1d743bc87650efa 0x280c4554007800e)) (q (w 0x1dac29b44438c86 0xc0c2cb4007800e 0x18dc2fa866116f2 0x18642ad865b0bee) (w 0x198417f80070b2f 0x2382003c0070ab6 0x232c3a0465b8706 0x237a17cc75d05f2))))) (q (q (q (q (w 0x3484366c7611552 0x33f436642f385e6 0x27e4179865f0c72 0x165c00382f90c32) (w 0x2cd430c8d2685e7 0x9f2003c00705e6 0x1dac179800705fe 0xbce25b8d2e800f)) (q (w 0x1e6c444889f0f49 0x2eac3a042f98f42 0x165e3ce879519e2 0x24d43dd820f1029) (w 0xf543a446cd9112 0x73440280bb0f7e 0x1b343b687ab0fce 0x1f1a366c9f90c32))) (q (q (w 0x2ec4dc875107aa 0x203444481cd041e 0x1864366877d0f66 0x19a2107c597000e) (w 0x1b3647486699152 0x98e334826318fa 0x30a408480c31a75 0x102425b806d01d2)) (q (w 0x1fa43d98669103a 0x1c10782631032 0xbe43ca420f8b2e 0x1f2c69187c484c7) (w 0x2a5c3f842f98f9e 0xbe41e58a7901de 0x21843c182bb04c6 0x1c17f86610a8a)))) (q (q (q (w 0x4dc141894884c7 0x28bc32d834b09f2 0xc3c68642f985fe 0x1fc42bc86710e5a) (w 0x22f43668d1905f2 0x218429c861904c6 0x83c43482ff0c52 0x34d43e34263800e)) (q (w 0x203415d86050d3a 0x1fa43ce82ff0f06 0x3742498a3a85f3 0x2ec5b881090f8e) (w 0x1b417c88bd0ad2 0x98c3ce877d0fd2 0xbfc43486610bda 0x199436f420f841e))) (q (q (w 0x5f40158cac84c7 0x2a6449881af0842 0xe0c526806d0cb6 0xbe663e87a482fb) (w 0xbe21e5c7a11112 0x1c3d083cb0cd2 0xf2e69687ba85f3 0x16da2cbc1b90eb1)) (q (w 0x1e0e2bc89d1171e 0x22241e58c7d0b2d 0x11d405d82f9039a 0x1c5be820f090a) (w 0x222463e88148797 0xf2e0038b7d0796 0x165e1e080510775 0x9e42ee8c9d0f05)))))) (q (q (q (q (q (w 0x323c2bc860904ea 0xb8c3668669176a 0xdac24286191a3e 0x2e8405d81330bee) (w 0x1c10782f90796 0x1ecc0dc875085f3 0x1e7423a80bb039a 0x1c406820f090a)) (q (w 0x2dec3a8400785f2 0xbe400381330bee 0x283c53e4007841e 0x213442e854505c6) (w 0x292a107c6090c32 0x2202107c20f11da 0x2fac3ad8b810b3e 0x1e344bb42f98c32))) (q (q (w 0x94410782f90797 0x11d649a87be85f3 0x9bc30c8b8114d2 0x2f2c3b2459f981a) (w 0x167e1378c0d0b3e 0xe0c3ad88d70f89 0xbe43bc87e7102a 0x27c446b42f98b3e)) (q (w 0x1d820dac1b50b3f 0x6d449e46699826 0x6d600382f9181a 0x169c184875b0f4d) (w 0x1f3a184c6190cd2 0x1e9a366c7bb1132 0x226423a475b94d2 0x6d418486cd0eb6)))) (q (q (q (w 0x1c17c86691702 0x2ed20dac76b0c32 0x2102107c20f18ba 0x1fb217ccacb0cda) (w 0x83a17cc2f918fa 0x3bc42582f90f1a 0x1efc44f87ca841f 0x1db217cc97708b6)) (q (w 0xc263c2878d113e 0x83e184820f05f1 0xe843d5889f0f6d 0x83c4d98309127a) (w 0xbcc40a420f9366 0x26cc10788110fce 0x30ac335887c841f 0x2b7c63e89a485f3))) (q (q (w 0x26cc30c896d081a 0x6d4003820f090a 0x83e516899a836b 0x120a184c069158d) (w 0x2d621d0c0ed0716 0x293464d44758896 0x8fc5cd46698706 0x13aa11fc5a70eee)) (q (w 0xa6c28544eb9472 0x17ec562429b926e 0x23b41ad466b8266 0x212c46b830f0f1a) (w 0x1b3611f84ea86b7 0x24d430c835b0796 0x57c335435b8706 0x1b343f883cb9732))))) (q (q (q (q (w 0x3034335c26f0c32 0x6543aa46cd86b6 0x1b3463e87850f96 0xd6e11f835b0cd6) (w 0x18642758a270f75 0x1c0da835b047e 0x24dc336848289d7 0x1eda335c0ef1666)) (q (w 0x8fc30c8a2705e6 0xf2c3d5423f86b6 0xd6c275823f144e 0x6d600381b50c32) (w 0x20aa11fc4bd164d 0x333442e42f38956 0x1d421adc1b50c32 0x1df44dc87c7032a))) (q (q (w 0x65446087b2832b 0x6d4003835b103a 0x65618f8914800f 0x145428b805b0731) (w 0xd6e2e88482836b 0x1a721e5c091000d 0x1c2e288150c0a 0xbfc67d44eb8796)) (q (w 0x1c2758965061e 0x2cd427783cb1786 0x349c22144eb8796 0x2cd430c84eb09df) (w 0x4dc54444eb8796 0x110a275c3cb09d6 0x349c62487f116e2 0x2cd40038619146a)))) (q (q (q (w 0x2cd430c84ef181a 0x110e27580bb0796 0x17dc2b889dd08e5 0x2a2443486610406) (w 0x110c1e5861905fe 0x31245b887f08887 0x18644308c0d0176 0x13ae22183cb000e)) (q (w 0x1d12277c9db1259 0x110c06b84a90576 0x13ba221c3cb09d6 0x85c0c344eb9162) (w 0x13be3b58442830f 0x10344b986351349 0x3034242861912da 0x12a415d83b88b8b))) (q (q (w 0x110c1e584ef0b8a 0x78c0ef8bc28773 0xee446083ca8887 0xaf43138c668773) (w 0xbfc45e44ef8322 0x2d0a2e2c3b90796 0x19842b3856916e2 0xf2c2e280bb05fe)) (q (w 0x13aa2e8c0070772 0x2a0415d8b4b0646 0x13ae3c8862704ca 0x13ac34ec06d050d) (w 0xf2c2e280d90176 0x1d92275c5d1000e 0x190c2e884eb118e 0x278c49644eb8796))))))) (q (q (q (q (q (q (w 0x159c2b4870519be 0x17b431b80d101b2 0xbfc43488bd0cc2 0x13541e584eb0eda) (w 0xf2a275c0070772 0xee430c84eb144e 0x2b8c1ca83ba89d7 0x4cc47580d1068e)) (q (w 0xf2c0b384851682 0x4dc2798d4b0ad2 0x13ac684836b0a46 0x186400383b909aa) (w 0xee634886c6800f 0x2b0428a88cf03cd 0x2b9c2fa863b0c7a 0xf2e192858d156e))) (q (q (w 0x14f2275c0d91385 0x176c23e453d82e6 0xa822e2cb0107f6 0x2f4061853d1432) (w 0xafc44845d184b2 0x1d6e003874a8d9b 0x8762ef825d0439 0x1dde2498a9f03cd)) (q (w 0x158c181c3030cc1 0x1e0e00287ae8ac7 0x178c63548058f5a 0x1d6e002875a90fb) (w 0x1c1a440c4bb14e5 0x22460038889800a 0x29c42a28b790e95 0x24440287f7028e)))) (q (q (q (w 0xa4a44cc00710d2 0x1eb2149c45b0576 0x22643fa489f800e 0x226622d80070f2e) (w 0x197c454c3050e95 0xcea44cc8990c2e 0xaec17f81630926 0x1c44c48ab9502)) (q (w 0xcf450b872e9133 0x265c338830f1152 0x1d6e5bc875a9153 0x1c3ff88a90ab6) (w 0x18d431488ab0122 0x1d6a44cc8990c72 0x1fdc0a38a710a8a 0x24422d87970fea))) (q (q (w 0x1c44c8293113e 0x1d6c00387708eb7 0xac42f6865e8eb7 0xce409a82550d1e) (w 0x99417f81630926 0x231c15d8a011502 0x231c14981358c86 0x1d32149c6431526)) (q (w 0x73430c80bb07aa 0x7363d787991002 0x1b4490820d035d 0x7343f941af828e) (w 0x7363ad82930eea 0x1cc41828cf918c1 0x1dd40e686170e9a 0x1dd422d41cd8eb6))))) (q (q (q (q (w 0x7360e6875b041b 0x8360e680050419 0x2ec0638a770f5d 0x4d42544293800a) (w 0x4d6106861b0576 0x7340028b790e99 0x734002874c87ab 0xc14443873088b7)) (q (w 0x185c2b4849308b6 0x1e643ba878b1002 0x4d41ea85450f5e 0x73410680050526) (w 0x147c09c8d00826b 0xc7458e41cd89aa 0x2b0c0028bd4841b 0x19542e786588527))) (q (q (w 0x153c2a38c4087ab 0x1fac02d8a6288b7 0x19561738cea8953 0x1234376829908fd) (w 0x15fc10d8bbd0d7e 0x218c417893f0ee6 0xa662a7862b0c06 0x97c5288479053d)) (q (w 0x2c745ce86ed0d86 0x122c5f386ef0dd6 0x180c31582990966 0x1f0214cc54f07ce) (w 0x120a23cc7c3000a 0xcea32cc9371442 0x2ac07f468f929a 0x1124256882a8eb7)))) (q (q (q (w 0x4e409e851a8ee7 0x1ebc00388049133 0x22a61288cbe913f 0x26da446c55b1119) (w 0x22ae09e8139002a 0x350a45ec3e117e1 0x3452463c5470b5e 0x259c3c448cf8c76)) (q (w 0x143b848df9122 0x4f409b8c7491d3 0x23b61ff887891d7 0x4f409b852d1149) (w 0x12ec4b683d6914b 0x24da48ac4c7097a 0x24f62bc8b9d1626 0x120a4b9c2e30efd))) (q (q (w 0xee411c497786fa 0x15145ab84fa8773 0x233a4cbc5b10b32 0x265a467c3cf0792) (w 0x187409e81370aee 0xd342a68834932f 0x141c57c8504906b 0x23ce30188f2934b)) (q (w 0xb9406180bd1865 0x22cc4c7865502f2 0x184c0a381af1242 0x72490c25900da) (w 0x26ce00a8019001e 0x188406b82fd0521 0x4dc09d80050e0e 0x5400780190eea)))))) (q (q (q (q (q (w 0x12b461c49b39366 0x2f425286930892 0x26de37980c3018e 0x21b461282130d71) (w 0x16bc2d481ad074e 0x2d3437f81e100da 0xd2c2a681dd0b4e 0x187427d836b0e0a)) (q (w 0x1c1c2a2813d026e 0x1e243c6871d000a 0x5400c800f1122 0xe0c15f893c83bb) (w 0x1c740ee87470a72 0x13ec1b587050532 0x1de42a2861d11d6 0x169c3ef86530ca2))) (q (q (w 0x182409e8139026e 0x1e3431589b30ece 0x224400287070f12 0x77600a8019001e) (w 0x4ec4de86270349 0x22443c4878d0272 0x69600a8019001e 0x3c00c801511bd)) (q (w 0x543c681a50e3a 0x6963be800f0032 0xe0c26284850ed9 0x84c2db850b083a) (w 0x1d4c2558c2f14aa 0x6942bc8b9d1346 0x1c1c0ee82e705ca 0x18243c6862b000a)))) (q (q (q (w 0x22443c489b30ece 0x69600a8019001e 0x24da0eec4851229 0x325c0be8a990b5a) (w 0x2fac47186ff01ba 0x4ec1c188d70e3a 0x1e244d987670272 0x3c00c80151122)) (q (w 0x331c1cc4299834a 0x187446789968b53 0x1e242d885470ef2 0x16a428f85771122) (w 0x1c1414c877d0c46 0x6400a800f03ba 0x4e409e81a508aa 0x31444b981188d73))) (q (q (w 0x3a4614808d08fe 0x12ac25d8ced07ae 0x108420f84c90e46 0x147c2cc86b9083a) (w 0xa643be86230b52 0x4f409c81dd0e0a 0x3c448878903c6 0x11540d280150032)) (q (w 0x5400c800f003a 0x9cc4bd41a591d2 0x290459185db12a2 0x69438d41dd86a6) (w 0x69600a8019001e 0x78e5ce81271345 0x2c2214cc54d0c9d 0x128c41a46b98876))))) (q (q (q (q (w 0x2fc06286928ef3 0x145411485a2906b 0x18ac48f42298a36 0x237e0368c62919f) (w 0x1c1a3dec7bd1545 0x2b0c1a380050266 0x6941e983c7079a 0x1c1c05d8af091d3)) (q (w 0x151c1a18c210f16 0x23a60d288e90e06 0x2b0c47488910e11 0x6941e983c7079a) (w 0x23ae2a3878a91d3 0xf341e988e919bd 0x12ba474c1a5078e 0x184c16f82e70296))) (q (q (w 0xf4c2428cde895f 0x184e0d283c7079a 0xd0c1a286b90e45 0x23a437f8cdf034a) (w 0x6941e983c7079a 0x222456146b98c26 0xf341e383d30d72 0x2b5c23846b9834a)) (q (w 0x1438383470686 0x1c1c35c87670c26 0xf1c1e68ac3000a 0x2222238c1a507a6) (w 0xf3456184710c42 0x1d9c0d283d3078e 0x35145a344718d72 0x184e37f8bf70e3a)))) (q (q (q (w 0x1f7c328813f0f79 0x15e455c46b984ea 0x2d1c5fb871c8f7b 0xf1c1e68ac30dfe) (w 0x30ba474c1a507a6 0x142c5ce87530426 0x23a41c18579127e 0x18ac16f86b905ca)) (q (w 0x2ec06d86130e26 0xd0c1a4826f08e6 0x143838603068e 0xf3456188910e12) (w 0x11c40d283d3078e 0xd0c56b84728c27 0x2b0c0028707068e 0x6941e983c7079a))) (q (q (w 0xdf444781848d73 0x184c35c8766911f 0x11cc05d82868c27 0x1438383470686) (w 0xf4c1e383cd1586 0x184c238806d034a 0x107c66d89a0850f 0x6842d881850842)) (q (w 0x146c28f853b0aee 0xd141a485a70e8e 0x18843b385e3073a 0x1c1c30e87030a8e) (w 0x22443848471000a 0xf4c1e383cd1586 0x2bfa309c171034a 0x184c1c18a4d0612))))))))) (q (q (q (q (q (q (q (q (w 0x84c35f86c50d6a 0x3bc12c884b0542 0x1c0c2a3887f095e 0xa1c31087670c3a) (w 0x180c23880050e0e 0xf3456188910e12 0x184e0d283d3078e 0x19a464985430741)) (q (w 0x2b2c2688309069e 0x21fc1c18c9714fa 0x64429d46b98a8e 0x1bfa474c51f0a2a) (w 0x24560b88191124e 0x25ce224854308f9 0x169c1058c1d0b45 0x146c29d81a10772))) (q (q (w 0x23a42bb85b3122a 0x184c38e86b90e8e 0x1c0c2a384af10fe 0x17ac310861d0ece) (w 0xd242d382870bc6 0x1c1c301839d068a 0x2b0c4488709000a 0x6941e983c7079a)) (q (w 0x175c240428788e2 0xf363108b368773 0x218a098c131115d 0x146a1e9c90f0afe) (w 0x11c629084d50bde 0xaec4e080571325 0x2f4345405784ca 0x3d442580088c27)))) (q (q (q (w 0x10b421a8a368013 0x1a4031866881eb 0x338421485c68d73 0xec67745c791f6) (w 0x28420880988077 0x22462ae84f28823 0x302a474c2411299 0x1b6c1b048fb8c1e)) (q (w 0x265e05e8c02922b 0x195e32b826b03cd 0x20a44138c0f1029 0x26ce06b87589343) (w 0x2124150821315fd 0x181444a881c937b 0x188457249c3902a 0x276e564875893a3))) (q (q (w 0x12145d349dd8ffe 0x280e26a87e09403 0x16443380b30e25 0x56415f8bed0926) (w 0x104458b40b38f1a 0x7540fc82010132 0x5a415f88f0941f 0x250439d8a0f0926)) (q (w 0x3743c6810900be 0x1e345fb816891e3 0x80408e4a0f8eb2 0x23c405d8759141e) (w 0x19a454548f19282 0x20744e186ab0716 0x6840af82bf10ce 0x95c13a801f052a))))) (q (q (q (q (w 0x4fc13b825d0bba 0x2f9432846698c06 0x2ebc34a86ab8d56 0x12041ff86690f4a) (w 0x17642ef825d108e 0x20a4301813f04ee 0x1eec06e880b000e 0x23c40ff849305c6)) (q (w 0x7c3c687ff13ba 0x257c1ff86aa803f 0x97442380c30902 0x9dc13a85d90bbe) (w 0x2cc40e86698c06 0x7fc00f816f02d2 0x27743dd88f105c6 0x1c414813f01ba))) (q (q (w 0x2fda00fc7ff1016 0x19a2059c7590f1a 0x5c440e81ab0206 0x11cc2f882b90eee) (w 0x2fa412b80bb0c3a 0x9dc13a849302d6 0x1e3417181ff05e2 0x20a43dd87590c06)) (q (w 0x5ae3d2813f000e 0xcc0b480370239 0x9de08e8758806f 0x1b4050843b0fe1) (w 0x1cec074810900be 0xdc0fc82770176 0x2cc3d2803302d6 0x7c4ed880b0eb2)))) (q (q (q (w 0x8f456a401f8ffe 0x18843ac833701ae 0xa3201bc7ff0582 0x3bc14f82571366) (w 0x202c01b830f0c42 0xb043ff801f0f9e 0x113c4e84037916a 0x5ae47c85ca8167)) (q (w 0x1240fcc1270905 0x2bfc334cc0304ef 0x2f406182e705ca 0xa8443a88b30426) (w 0xdc3dd82591096 0x20a4301813f0342 0x202c07787ff000e 0x14f201bc01f0f9e))) (q (q (w 0x2f406186ab85ca 0xa8443a88b30caa 0x1eec3bbc2590c06 0x3bc0038829027e) (w 0x1cc1df48b58f4a 0x3445004073872a 0x19c61b8588877f 0x6a40d58c4514ca)) (q (w 0x32540bd8389174a 0x10f403948f181de 0x23c440e88f98e76 0xdac1df8713007a) (w 0x202c09f81670a5a 0x149c47c43bf8b4e 0x12041ff8c8891f3 0x154c24489b388fe)))))) (q (q (q (q (q (w 0x138c27385c70bb6 0x5b447c834b06ce 0xe7409f800b007a 0x23e629384ff102a) (w 0x154c24488391365 0x139c2e385dd0bb6 0xd2c588836709c6 0x149c27f839d027e)) (q (w 0x113c24289d089c7 0xf020b0c1610e26 0xbc39d843d090a 0x23e4271816102da) (w 0x1c41486030a4e 0x22d41df881501de 0x23c2017c7a51016 0x2054017881d1972))) (q (q (w 0x22d43d2813f077e 0x272017c5a71016 0x1a0c47f804b087e 0x586341873b13aa) (w 0x13c40f0841d0b99 0x35021dfc5210696 0x148439d83cd087e 0xefc3108a8d0aba)) (q (w 0x207411980bb02c2 0x1fc453c8c7f16e2 0x22d43d2813f005e 0x210c3a9402f9016) (w 0xb14361812713ea 0x278c28f81e70aee 0x11fc240871306f6 0x11cc2f88441089e)))) (q (q (q (w 0x1c41486030f1a 0x3bc1e68a370c42 0xfd4046875882c3 0x12041bd822909da) (w 0xf1423985f10882 0x18841e680f502c2 0x59c0b180ef104e 0x150c23f40f589aa)) (q (w 0x10841658c510892 0x7841d383f90b5e 0x1cec13780f50696 0x20a43018a79103a) (w 0x8dc0778a65000e 0x2ec017882718fe 0x1b40d5817116e2 0xdc09f87a5116a))) (q (q (w 0x1ffc405801f0f9e 0xb8c07c875881eb 0x2dc405d80f51342 0x20a4301813f0fe2) (w 0xbc45a86210f4a 0x1c00f87cf006e 0x1a0a017c7ff1016 0x35c17e811d1742)) (q (w 0xdc01788b50eb2 0x202c3ff801f0f9e 0xbe1ed8364803f 0x9d201bc5d50c8d) (w 0x32f207ac1ed03d6 0x14bc2e640f98aca 0xdc423641618aba 0x10d42168a6683d7))))) (q (q (q (q (w 0x23e1e4808e8597 0x19f2117c22f012d 0x28fc28f43bf928e 0x10ac2198a66879b) (w 0x138e1658726887b 0x218c3d584ab16bd 0x13b644f87b91572 0x15dc468843f0e4d)) (q (w 0x134444f897109da 0x25ca276c7b30f62 0x1a342e186ef0a8a 0x34a42bb8583083a) (w 0x293457a8acb1532 0x134424287ab13e2 0x143d684ed0f66 0x1ecc3c787b11972))) (q (q (w 0x13b644f87b90c06 0x1edc278c5471a45 0x1ecc3c787b109da 0x16c2276c89f0f72) (w 0x231c0be45af9776 0x1ecc24287ab13e2 0x1b6c2d784c70f5a 0x309425584b30dde)) (q (w 0x1edc4fb87531346 0x180c3d980050c56 0x1eaa0bec89f0f72 0x5f43b585af926a) (w 0x143d684ed09ae 0x218a0bec7b30f1e 0x140417c44ed896e 0x19ac0968c4508ee)))) (q (q (q (w 0x180c15f87a701de 0x1e9a096c89f0f72 0x27dc0968c0d09b6 0x4b625b87b30f6e) (w 0x9441af857710c5 0x3a442087ab025a 0x1ee43d9817d096e 0x5c449e412d913e)) (q (w 0x494417417d8a16 0x170e4a6833c85f3 0x132a2e3c25f0a79 0x18b45a845f1881e) (w 0xc042c888dc8c8f 0x8dc2dc4683929a 0x25ac474898c916b 0x21b40948862918f))) (q (q (w 0x23462188b2a8253 0x1a32117c41b045d 0xe6220dc06900c6 0xa8246ec7eb0952) (w 0x23a62ef84470a7a 0x2bf2478c4d11481 0x94c19e48f994da 0x251e69c867291ff)) (q (w 0xb1c3278c1110c5 0x2146315882f10a2 0xeda4c6c9670f4d 0x35465443b784a6) (w 0x26ce0f884e69343 0xcda4e1c3e90989 0x180c64c49d1929a 0x276e11685a293ab))))))) (q (q (q (q (q (q (w 0x242626a85251211 0xd4c2a388bf12a1 0x184e0618612917f 0x8822e2c3f90b89) (w 0x14ea110c2d303f6 0x5c4042851f09aa 0xe9c2d6837b035a 0x1b40d0839d03c2)) (q (w 0x277650283f492a3 0x151436b89730d81 0x4fc01584f7005e 0x25cc62849e38696) (w 0x281630188c91403 0x316a1b0c02506c1 0x144044a0f81be 0x1562510c7fd1433))) (q (q (w 0x145a2acc627072a 0xa34152889313b6 0x289e132862705c2 0x99414682a70d2d) (w 0x1cf411682b8854f 0x289a34bc627032e 0xb4c00d839913c2 0x189c3f082b9082a)) (q (w 0x4c30f826509aa 0x113c2fb81d90032 0x289e22880b5015e 0x99416982a50519) (w 0x15cc5b5801a854b 0x13d41f7837705a7 0x272c17b827f09f2 0x187c26a862705c2)))) (q (q (q (w 0x113c2fb81d9001a 0x145a13fc451016a 0x2bc13f82a5144e 0x9fe30f84d50c4e) (w 0x256c00d89e10731 0x4c3f08517082a 0x9fc30088d30c7e 0x187c31384d504ca)) (q (w 0xa960ec81df0032 0x13e427a83ef05a5 0x2ac4e58283109e 0xb6c15282a701a2) (w 0xb7431c82d70c7e 0x189c0ec827f0c02 0x9fe30f826509aa 0xa961e78b6d0c81))) (q (q (w 0x8a41d783ad0985 0xa9400d84990c76 0x344057884f0c02 0xfbc102855f0522) (w 0x58c15484f909ea 0x1354313819703ce 0x9fc00c861f04ca 0x13d42af89da8453)) (q (w 0x18040f382830cee 0x2bc34b82b9056a 0x6430f82650156 0x145c3f0841504fe) (w 0x2be31384d50452 0x58c27a82050521 0x18dc00d42a58c3e 0xebc26142a79172))))) (q (q (q (q (w 0x12645ad88af110a 0x180415386410792 0x30ec34b80b50732 0x2bc15281e719d2) (w 0x8a43f08517082a 0x34009801904fe 0x187c13284d50c4e 0x79c22989d2815f)) (q (w 0x213c2af83cf0522 0x59c1b784f50732 0x197a05ac61f0016 0x1a5c2d188b119ca) (w 0x1f8428b8059072e 0x187c13286270336 0x1c6a114c4d50552 0xa9e383827f800a))) (q (q (w 0xa42114c0af0452 0x250442786971162 0x1354114816706de 0x1e12114c61f04ca) (w 0xb4e09b81a5111a 0x143ff42298452 0xb4e169878885bb 0xa442b982f703cd)) (q (w 0x13d44278373054a 0x59c1b780b509f2 0x1cf409c819b068a 0x135431385170a2a) (w 0x2d6057861f04ca 0x224c05b88b111cd 0x8a457686350b36 0x187c13284d50552)))) (q (q (q (w 0x15641bb40b7816a 0x22bc27a8167153a 0x180422983c90ae6 0x99426a862711a6) (w 0x163405b80af0c3e 0x15641a14229816a 0xa9427c8039109e 0x187c13284d502c6)) (q (w 0x16ec2614039815e 0x125c1e4837709e6 0x121c16d860108a6 0x1f8402c895b0572) (w 0x135431385590336 0x2d4057861f04ca 0x1c4c27687088553 0x15dc05782a90e36))) (q (q (w 0x8a40f380b7016a 0x125c26142298072 0x163c2dd86010022 0xa44243857305ae) (w 0x13e427a884f06e6 0x79c114816706de 0x187c13284d50c4e 0xe601c80b7016a)) (q (w 0x1641a2836f0731 0x65c2ce86970fc2 0x2bc13284d50072 0x31e45ef4039816a) (w 0x2264169837b10da 0x69459287750ee2 0x2d42bb80390272 0x99431384ff09ae)))))) (q (q (q (q (q (w 0x1e1445288aa8073 0x187c59d40b5834a 0x2d5c4488016816f 0xae416d8601089a) (w 0x994289839900b2 0x2b0405b81e70c3e 0x189c01c80b509aa 0x29fc37f40b78b1e)) (q (w 0x5c409f81670e0a 0x24741a142298336 0x2fb411442a989f2 0x2dc28d819b0552) (w 0x2d426a861f015e 0xaa205bc6270072 0x14540cd834502ce 0x2bc30f84d50a2e))) (q (q (w 0x8a63138039016a 0x59c169c2870e31 0x13e2154c61f0552 0x18040b182a508ca) (w 0xae44ad86771126 0x66c3f080590d2e 0x187c13284d50552 0x189c01c80b5015e)) (q (w 0x12141dd42a58452 0xdac1a284f30b76 0xa9405b855906de 0x189c01c80b50452) (w 0xe6057861f09aa 0xac2057c1a50f09 0x3fc15a40b58576 0x99431382bb12ae)))) (q (q (q (w 0x124c0558900816f 0xaec05b8bdd056a 0x2bc30f82650c4e 0x2de01c85110a42) (w 0x8a63fd8005100d 0xd94000802b157d 0x1b2c36086b30dae 0x7364e281cc854b)) (q (w 0x297c48082ef11ee 0x187c13286270576 0x2dc01c8521015e 0xb6e31e894485af) (w 0x124c47b81631455 0x2bc11682e18c3e 0x189c0cd851f0a42 0x2d401c80b709aa))) (q (q (w 0x2d6313819b04ca 0x189c4e589c705c1 0xaec01c8521015e 0x23dc17d81cc85ef) (w 0x2ac1698a0705de 0xaec16b80b505ee 0x2bc30f82650c4e 0xe605b80390a42)) (q (w 0x2d606680d305a5 0x198a05bc0050f31 0x24242298d0b19b2 0x189c57682b91126) (w 0x185c0cd803909aa 0x2b3a066c5670c6a 0x73631a86170656 0x135427a850d122d))))) (q (q (q (q (w 0x2c5216bc5670c2e 0xb5c4378cd903fe 0xe426a8627039a 0x25120e6c5670c2e) (w 0x33413581cd170a 0x33600b819b09aa 0x146c291884d090d 0x189c2b380cd00b2)) (q (w 0x33600b819b09aa 0x2bec23985f714e5 0x7642608b0f0232 0x3364019816907ea) (w 0x121c30e8b5709f6 0x148c5f680170072 0x66c26a86270a36 0x20c04a805c839b))) (q (q (w 0x146c29183f5086a 0x66c313851f0b36 0x187426a84fb0066 0xae202ecbed0072) (w 0x172041c6010cee 0xb4c0e6801716ae 0x189c28d8523090e 0x176169819b09aa)) (q (w 0x12ac16a847f0e99 0x374229846314e6 0x9ac46182b90882 0x15ac0f3889305b6) (w 0x166c02e84e9025e 0x1354313851b0a3e 0xb4c06680170336 0x2d5c279405d815e)))) (q (q (q (w 0x166c0f384870ad6 0x19f42f5826b0a1a 0x189c1928c8b0572 0x15240f3409589aa) (w 0x149429f8ce902b2 0x16404a40cd8c4e 0x2bc0cd8017072a 0x19f202ec2d300ba)) (q (w 0xfb44ee40959916 0x2b9a0e6c3f307e2 0xb5e26a8ad30a1a 0x143427a8cd90679) (w 0x322c16b84d515ce 0xc9415c85eb0072 0xb4c02c86270336 0xbde002872e85af))) (q (q (w 0x332c0f3856b05ad 0xc9415c826b1916 0xb4c02c86270336 0xb5e1698017015e) (w 0x332195c5ff08d5 0x335a1b2c61d16ae 0xfbc13584f502b2 0x135431380cd0106)) (q (w 0x13da041cc730a4a 0x19e42b581591386 0x20c2f582b91126 0x1494639836508a6) (w 0x2bc313805905ae 0x17416980170336 0x256c0ef86408107 0x77e1638c06819b)))))))) (q (q (q (q (q (q (w 0x1ec43db8a410f71 0xc0e2b6830285af 0xf321b2c5df0f51 0x133c240837b073e) (w 0xdce27384e10bb6 0x1d7431082c115b9 0x39c42487dd0ec2 0x147c1bd8b3286ef)) (q (w 0xddc3be86230b1a 0x6943c2813d0272 0xc3c33388730eea 0x4f619288370eca) (w 0x4f41bbc0050ee9 0x2efc42d413d906e 0x1a6c150439793b2 0xd5c1d2439f853e))) (q (q (w 0x1bac20483fd0aae 0x23241ef86e086af 0xfc34643a5917a 0x112c43c835707fa) (w 0x218c241847d0892 0x1b1435f8c2f0e1a 0x86c431403f8d86 0x6945924357905e)) (q (w 0xeb64d880ae834b 0x34421d7c8a5015d 0x22a405743cd8a4a 0xfb6310887a879f) (w 0x268220ac4bb098d 0xc8c366445181ae 0x118e242886a88a7 0x21fa232c63b1101)))) (q (q (q (w 0x14b4468447d8c1e 0xb8619182e0892f 0x2ba24cc60d18f5 0x18941e544c3957a) (w 0x139e30786548797 0xda047c00d011d 0x17d416d40378b9e 0x13a603686b885b7)) (q (w 0x25a22dc60f08b5 0x26e050809b0446 0xc7c24988710de9 0x88e1e7819109de) (w 0xc7e12882bf0381 0x18fc4a6810f0329 0xf3e31d898a832b 0x29ea276cc0d0f99))) (q (q (w 0xcb46294511956e 0x144e2bb8c26865b 0x17d4469821f0a2d 0x44169421f8c46) (w 0x15ae41185e08a93 0xb9c4ea81f31165 0x1294464456d8c06 0x163e36086fb177a)) (q (w 0x168e316848b0ca5 0xac22ddc0050fe9 0x2022e7c2bb0926 0xa7a2f5c00d0026) (w 0x2e8a300c2c9058e 0x314084460d819e 0x1440140c580ce 0x1fdc00388028c6b))))) (q (q (q (q (w 0x100443146358c6a 0xf8414c463f87fe 0x11241a886ea8533 0x251c23f88770e2a) (w 0xff41fd886286a3 0x7d42a68a488c83 0x1956329864f0c02 0x198e3d180070f2d)) (q (w 0x19de109821b0a15 0xbe1d4802f074d 0x96414f89b504f1 0x1a5e06286948cf3) (w 0x4ca34dc59b11a5 0x21c40e046b9889a 0x14bc160815d1302 0x1b8660688288d9b))) (q (q (w 0x7ec1df897f04a9 0x7ee192833f0676 0x66404280550461 0x2d6c65240558a42) (w 0xc6c422419995de 0xefe3028a7c84ab 0x235237ac31b1435 0x25e451946fb88aa)) (q (w 0xfcc2ba46fb8df6 0x1dac4024207840e 0x155463489d48dff 0x106c41d83a88e33) (w 0x162438787110d96 0x25c418584c68b13 0x27dc1ca8d3c8e23 0x227c3dc473d8aee)))) (q (q (q (w 0x1cae360872a8f0b 0xf540a4862d006e 0xde2a38a09123e 0xdec1d18aa70109) (w 0x247c32380368f47 0x6b435b8186806f 0x11c08280ef0d26 0x3144246897308fe)) (q (w 0x16e43c383fd006e 0x151c3058aa51636 0x1e0c3d7878508ea 0xcf4695893a806f) (w 0x1f7c2eb8bfc830f 0x191e3b0818705c6 0x1eec52186331659 0x8d411b87270c8e))) (q (q (w 0x1ebc0d080370466 0x10ec5a240378f0a 0xa640d383ab0f56 0x12cc6288a850f0e) (w 0x12ac3d6862b1192 0x1e142a3860b0a86 0xf844fa42998e4e 0xf5405188f50d86)) (q (w 0xa643dd818705c6 0x8cc11a82370e4e 0x151c30581a10ec2 0xdc3c287830f5e) (w 0x2f643d18a048147 0x135c1ce89310a76 0x2c6c2bb85a70342 0x108c2a385b90f0e)))))) (q (q (q (q (q (w 0x1bac36087150dee 0x28c2dc890f0f0e 0x1e0c3d780370a86 0x1e143d985470c16) (w 0x151c0d18b1a806f 0x20142318a668147 0x19f434085f7097a 0xc9431284651376)) (q (w 0x29344b98c428347 0x1ebc3058cb90706 0x29bc0a483bf069e 0x28c2bd860b0a8e) (w 0x34920a4c0370f0a 0x68c3d387af1946 0x28c2bb81490f56 0x1e1401b84f10f76))) (q (q (w 0x2d442ed8d288147 0x3a461483d908fe 0x132425584bd14ce 0x1ebc30583cf087a) (w 0x30da0a4c0a30f6e 0x293465c83970612 0x1eec0a487b313e2 0x52605187af073a)) (q (w 0x68e1a787870755 0x52214cc0e90905 0xa641fd86ef095a 0x1b41d4889f0f72) (w 0x20820a4c8e1069e 0x524350868d0196 0x32e0028a230612 0x2f3a0a4c2f30991)))) (q (q (q (w 0x77c32942f382ae 0x77e31586031192 0xa621a7c61d1679 0x12cc04887b90c7e) (w 0x14a428984fc87f7 0xafc60f44238322 0x1ee431381910846 0x229a211c7b70122)) (q (w 0xd5c1a881df1652 0x12dc6148991184e 0x1eac036862b01d2 0x143d684ff0ed6) (w 0x2443dc878f0f6e 0x1d0a1a8c3fb0846 0x1af21fdc76117ee 0x15ac08482cd014e))) (q (q (w 0x1d4c23b847b0dde 0x15dc4318c250ce2 0x180c27f837b0a3e 0x135404887b90c56) (w 0x32d415240a78f62 0xa9603688e1074a 0x25440158c3f120d 0x169c23a88630aee)) (q (w 0x1b40d584ff006e 0x5c425b80910f72 0xdc1528385014e 0x10241fd878f00da) (w 0x1ee431384ff052a 0x1eec1a880050122 0x118c01d85e8814f 0x34241b58523115e))))) (q (q (q (q (w 0xdc3d8861d09aa 0x12142d384ff0f1e 0x3344948766806f 0xf345f686b90ab2) (w 0x189c30e84d518e6 0x1cf4613403b8a56 0x29c3d580370a56 0xd442d380050f5a)) (q (w 0x3022066c7bb0122 0xd2c16b80e9096e 0x1d0c066845108da 0x1eac24280370076) (w 0x1eb41a885a7014e 0x1ebc3dd8091000a 0x29e0c88bc10077 0xec403f803118a9))) (q (q (w 0x7045dc824703fa 0x149402c8a8702b2 0x1c9a066c19117da 0x91c393407780ee) (w 0x264a123c191037e 0x1dc152c76704da 0x29c0c88247009a 0x13415240778076)) (q (w 0xdcc2a387b8848f 0xca43db87af113e 0x1dc09f8157048e 0x1ec406e81910c4e) (w 0x29c06687ab13f2 0x1a1203bc7610076 0x79c4a2859b161a 0x219c2fc85fd04d6)))) (q (q (q (w 0x189c3b080771126 0x1de05381910076 0x146454382f30549 0x29c06680770a56) (w 0x1de0c8803b0ec2 0x1da053c59b0461 0x2c7c3424077857e 0x1d0a066c5f70882)) (q (w 0x147c0cb87610b86 0x17d43d580cb06f6 0xf2c4ef867d0a4e 0x1d8405187b70b1a) (w 0x1dc3c7803b0c4e 0x14841e540a38f5e 0x107c21089e28197 0x1b454c88e10356))) (w 0x118c0050c06 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1764713253186938012756388855562244),(2,712789),(3,16980287575),(4,26297235908875982630600708),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,85771705958532),(15,139649050722388),(16,26391030702085),(23,97926681115942210632744964),(25,98967322140813),(26,68916446482412814499717262),(27,623991603125132701276690063412),(28,127008962437301),(29,1144041311227510836),(31,21104030004183221446174349064369717292),(42,596759038545247553771170816135),(43,140200014946439),(46,42374010715946587046487032428875628676),(55,118478530806414892184436742),(57,70126220870269782511984775),(59,1040432131317506100),(65,42374010715946587046437488984683856004),(66,1071984270166769830),(67,663568504858268763906440986628),(71,112710479151237),(72,139103724535895),(74,77078097870478052188012694),(77,7674773355910401163398),(81,8523251546600407605300),(83,77077544251975361669415054),(87,1966243),(89,972894630655205523),(90,1080963426908545158),(91,11274985512),(98,46731995824133),(101,9408924972111030050978),(102,77078097870489597529219142),(113,8892375597402300137668),(121,1787980734951661572),(122,29140346839060),(124,8892375591354986004653),(128,73751411787505791117221909),(141,9335079421529151479956),(143,77075810226505036154028182),(148,69827377872919),(150,8560325177080097202228),(151,138554573168781),(152,623995533130310267332200112324),(153,125908377288905),(154,2072759),(158,17114325164),(164,936805353181036617),(167,10773132750418941878293),(168,10773348923201055662084),(169,722989929860829607499663720452),(176,8892362082205639770281),(180,810742502202318980),(181,4888650044064973364516164249895046),(182,1026915284316102788),(183,1026919682631049348),(187,508963389318750249),(190,3732416491514292774937048946237510),(191,508963389318815791),(193,17531416839961858464342022),(194,10847144907794660253702),(195,77075957786949025904476305),(202,8080516178032094101661),(204,38053472052584367032545981281070235782),(206,819750800968704134),(207,1035925232349929606),(209,563005483926495240),(210,89618654216292),(215,454903698095988777),(216,30829748429675369062522886),(217,572025879736934495),(218,74357719601440902302253256),(219,3800484190580187258921),(220,139102516584605),(222,981897982156013608),(230,73752924623204366440267917),(232,131957302001805),(233,558479892791279653),(237,309521886338974378258642616396),(238,4612194980716322824245),(239,4686035995257410584622),(240,43985364615209),(241,69827377897575),(242,12818243637),(243,102266259734690),(245,1031443076219510932),(247,490917101146767368),(251,69825095983126),(252,47833453944854),(253,77078097879481952907886736),(259,138554371768461),(262,69827176570927),(263,3800421132488084480022),(266,33247747683392912806502438),(268,132503299235997),(270,247613700187344257582085865478),(271,631425288912419899384035377314),(272,105016045478050),(273,8560329682882506694825),(274,8043735294171023548500),(276,16107864176),(279,16040190086),(280,38552256859080962212227338714004922406),(285,1031427681043259561),(287,1148549861341757552),(292,9408924974858399776943),(298,69825297047574),(305,178676478173188),(314,32988905898004),(315,391847804814934023),(318,139104396026044),(319,80273342496853),(322,980486898678163469707078221865),(323,80273342496881),(324,846777897163456660),(329,119860996194508),(332,6308945990),(333,4058747614811174461495),(339,116558031536260),(340,4868352778273971378819967776604294),(341,1130537661184376980),(342,1148557008704086178),(343,855785096552431766),(347,51682885427219),(357,981899629812654132),(361,131951194325124),(362,981871040362856588),(364,7969952762092520382505),(365,77078282306397989200248994),(366,139652204838999),(367,563017031214342189),(368,1031429330310701218),(373,8892371093802672767172),(374,1819484489450373164),(379,14228258903),(380,69827377479703),(385,16980222125),(388,55530236723205),(389,1148540514217656372),(390,571987392802971689),(399,8892375579258210533540),(405,1098997070629994675),(406,9372013444822935650477),(408,12819259447),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(423,8892393620049025999012),(426,609136323133165828765366542398),(427,69827377741871),(428,1148519071391957149),(429,34155881069802362142638084),(431,1085498365570318505),(432,11953868503918762827785),(433,1085471976418918562),(434,391853303447052295),(439,8560320698774204096645),(443,1335381),(444,1026932878649892996),(447,508963389319012425),(459,110621361578704934185582662),(460,113263121064070),(461,126457663250566),(463,88859811125191751070040070),(464,56631157776391),(466,572025877320769606),(470,127558852305022),(471,125908377215139),(473,609138439011897359808215982246),(475,132507124990097),(476,67625804152854),(479,59380540940356),(481,224306412503116),(483,923326993851793540),(487,140203907670235),(488,62129789706317),(489,572025879736737840),(490,68726725247036),(491,119860593524899),(498,30829748465705265861550086),(502,959370087072440467),(513,38387453479846891496267846),(515,103366375317666),(516,572019280922140745),(518,1769679),(519,140201759989950),(520,932341889620869256),(522,17114554584),(525,218257957208073),(530,504452641725202508),(542,1085487370990944308),(545,139104395681973),(553,100617059377302),(557,2535581007850779731441294495596550),(559,140200014848157),(560,50583239688212),(562,17114554551),(566,118761551593620),(568,72846304058976641062584484),(570,6308945939),(572,14228570166),(574,68726724976693),(583,4280086028997496553522),(584,522469789684899860),(585,105015642783906),(586,283753167957860360),(587,1085493418036633776),(588,68726725238869),(589,14315123807345938309124),(590,1040432131384615062),(595,1085494517682479270),(596,1148550411634647175),(599,563012082606710829),(609,9076870067984973193342),(617,172882718493962758847562259167171942858756),(620,37936372719621),(621,55617339782623201728381015),(622,571989053461507392895953584260),(625,119860794654772),(626,37783212016544552132837412),(627,562979093835259945),(628,3800470679781305139209),(629,8449568153646822473861),(630,1135007170179334231),(631,1040435979809628329),(635,1062977070777794724),(648,9408924972660920287394),(652,69823878703367138647023751),(654,32989040254996),(670,17531453724441157293981700),(671,9003051565391419875492),(672,14647106647829904506884),(673,563013732344258651),(676,8855419053362740609158),(677,2353039319001465177594693394219044),(680,104465954103441),(684,8560329705973458854023),(689,16980517037),(693,2474741204565916154302178794242098),(694,572025875844210733),(695,1135039063399366860),(696,1080994217999302828),(697,1135039063399170220),(698,1135037413527748780),(708,2555860942179922658159066190561298),(709,38085258954455229361668140),(711,2576175538829058685301822352474158),(715,8560262142083443753095),(719,631418940649680115423534047284),(720,1080995317645164718),(721,563013731471810620),(722,1144045712428351662),(724,13423403142),(727,7379508347242648625204),(730,4169450593401734242312),(733,125358553464919),(734,9408947495606993428642),(735,522450546083667988),(737,855780697901908125),(738,56630687965263),(739,16624611785777595736539140),(743,74355690229880072573337762),(744,119988027666791615414214677),(756,70126147096801536703266948),(757,109962438271113),(759,1112516666678870180),(760,1148539965267370174),(768,33539064520726),(774,1098997070629675155),(777,216057591799814),(778,414377898519330836),(794,16980426854),(799,69827377619015),(800,69827377635407),(804,37783470284463585781850132),(805,2535581007851702181247616450461702),(810,20771662175347200681132320345985286166),(811,74355727132373220223893654),(812,77078245480411603684343830),(813,463918595274473513),(814,90714608631849),(816,16980476092),(817,756672912958324776),(818,224855966539780),(820,2069021200181584978961069907263492),(821,572013783363928119),(827,56629546967087),(828,6788924266922016686100),(829,1787951593262489606),(832,140203706269886),(833,5111763977345377460462385349542045),(835,213856219611140),(836,8523276326),(837,216055242866692),(838,218254266122244),(839,855785095948419229),(840,213858904293420),(841,222652312633348),(842,224851335888900),(843,15089819480804204625926),(844,2656511300495478931460),(845,9408970012505484394658),(846,47833655091220),(849,6571787946316979175824718033092612),(851,3219749),(852,30225285519868054475153412),(853,2535452245765937192140834678652932),(855,252556090025577527100190015492),(856,3186983),(858,3252519),(860,125908779966665),(861,216057927548972),(863,217707194990636),(864,213861052039244),(865,222105241501740),(866,224854020571180),(869,216060075294796),(870,8892362067359816794274),(871,62129655373895),(872,8523595835),(874,463901001410486280),(876,486444289657053225),(877,3252549),(878,3318085),(880,1144052852139417655),(882,3252551),(883,3318087),(884,101553938298221154844344368),(885,222657145061452),(886,218259904036963),(887,217709342736460),(888,224307217989731),(889,3318109),(890,8523276338),(893,55531042054185),(894,22541464928263),(895,132504641503284),(897,1026900988382969956),(898,900800198816596040),(899,954843394345042004),(900,1134987379439861884),(904,1148550410627612724),(905,1143994578694602878),(908,4686036008454100631597),(909,80273342496854),(910,819735405523927094),(912,140200484135007),(913,80274013601924),(917,27203930345656096844718084),(923,309517956776577237111638802478),(927,1076416941629423638),(931,1035908187637710950),(937,4612235521361185718349),(941,10134659206),(943,68726255427661),(945,14295892169),(947,810728206269186100),(948,8523251547150365327510),(949,16174981321),(951,132503433552034),(953,572013783632502857),(955,4611933745546703175702),(956,4612208498112274735177),(957,1148544910922014895),(959,68725651431484),(960,287220224957064503152760487942),(961,12080291892),(962,12080611380),(965,486444288650321940),(969,7047475985855619457078),(975,238713322789208069),(986,1031443076219117701),(990,4685981958111545188425),(996,4685981958111276490793),(1000,68726255132717),(1001,33854018585804027250196524),(1002,454893802491289620),(1003,287220224957064504800886964228),(1004,56630687752199),(1005,4612194980714644938793),(1006,56629010030633),(1007,563017031214735420),(1013,1148550411634647238),(1020,56631426015279),(1026,14228553780),(1031,47832446869511),(1035,14899904657),(1039,255033179546553315131432206357),(1040,47831507435527),(1045,463922444504809545),(1046,6936804533563372576901),(1047,69827377741886),(1048,69827377741879),(1049,9408695262138332397718),(1050,222656809050118),(1051,140200551743650),(1052,391843407506776071),(1054,46733271162933),(1055,463909248217432086),(1056,463922444504735766),(1057,67624126308374),(1059,51682885394454),(1060,34088551882774),(1061,47832917008437),(1062,140204713017557),(1064,4686036008453630820404),(1065,47834259308599),(1066,1148519071861801122),(1067,7969952822025367494789),(1068,571983915489803958286568579094),(1069,60480052568134),(1070,140204713083068),(1071,201766424133708),(1072,17114833077),(1073,69827377872990),(1074,88255274563518880117227524),(1076,16980590773),(1078,69827377872958),(1082,30240126828564),(1083,314470623664994976676645617668),(1084,3320765255823988736044),(1086,1103486374659940518),(1089,8523224525001704071255),(1091,9335151484072333951121),(1092,954843394345042007),(1093,122601385639958),(1095,16949482578546545149634956684547121158),(1097,1148522920622260386),(1098,522474188402360356),(1099,454896551404675113),(1101,1783487578738401321),(1102,463926291520200745),(1103,16980017204),(1104,140203907276969),(1105,572008835561537558),(1107,33854018585810625662386222),(1109,1108013067185750179),(1110,1783494178157273166),(1113,522450545815232548),(1114,508966136889843753),(1115,37783212016548400624795684),(1117,34088551882790),(1118,51132458672198),(1119,37783212016544551260463124),(1120,16980025513),(1121,75566866777478066511241399),(1122,454892702644117542),(1123,828762947623035025),(1124,69827377856604),(1125,1085468677548294301),(1126,8855464076159572877366),(1127,572025879736918108),(1129,1148555905367113890),(1131,1148474535667351607),(1132,68727664771132),(1133,12617900199),(1134,9408924972111030239432),(1135,382846104058011670),(1136,40136872591401),(1137,1148518522240155798),(1138,4612235521359776161861),(1140,210474894029341685010047090692),(1141,4612194980714175078420),(1142,28715308972093318854197292),(1143,936841640957542536),(1144,563012082741321796),(1145,563009333223923732),(1146,563009333827764284),(1147,103915996954786),(1148,463924641380319239),(1149,4612194981816908029988),(1150,4280027468455894876180),(1151,132503903371409),(1153,46732801359908),(1154,1085497266058690729),(1157,4161200166),(1158,69825297104947),(1159,62128782958640),(1160,4827785482278566801817606686490711),(1161,207990551248609640026606813188),(1162,14647093138680357363716),(1164,30240126844950),(1165,391851654179504150),(1166,8560320698775009263749),(1168,4612140922125618159657),(1169,563013729055580196),(1170,1098995421161226261),(1171,454903698095939622),(1172,75566940623001156706558099),(1173,118761551200325),(1174,1139510223205400738),(1175,1085498367650930864),(1176,40135395975206),(1177,1148515772655755318),(1178,69825901289545),(1179,495452589698629654),(1180,855785096418181265),(1181,1148521271421845649),(1182,3732416503301393357200823033716806),(1183,572024230469492830),(1184,1237125),(1185,846771848238760081),(1186,631419243840446821342454792354),(1187,110621398517234025747955790),(1188,1139544858761298082),(1189,572013783363805225),(1190,103915527094429),(1191,105015373389846),(1193,27203708975711765798461486),(1194,68915708522567426263720084),(1196,846777897162416149),(1198,38387490413869084560539692),(1199,15089900570890291265540),(1200,32988906012692),(1201,47832715681845),(1202,8560329651539981877303),(1203,69827377684535),(1204,1148550408480137378),(1205,828762948562600093),(1206,14497194185),(1207,16174948438),(1208,16175005901),(1210,9076870067985173766183),(1211,423386199030833174),(1213,563012082606833700),(1214,139654889177183),(1217,30225949719762040749342724),(1218,8523251547150365376687),(1219,463901001746030614),(1220,463926292795432998),(1222,6715425560590581162036),(1223,454892702778335252),(1224,69827377684542),(1225,1148519072331612326),(1226,16913170549),(1227,252555787978608090124245843972),(1228,1080973869248733255),(1229,463918595878494230),(1230,139102919237789),(1231,2535548814156867580247910194921476),(1233,572025879736934494),(1234,98531513046213137300832328),(1235,9408911461310067622054),(1236,108307264643080),(1237,9408879917970197176486),(1238,139102718107836),(1239,1085498367449571504),(1241,4280131069390273093677),(1243,122408425127858525367083029),(1244,69824827285557),(1245,140204176162999),(1246,2089231806845364757555591646429188),(1247,8523224525002509566087),(1248,140200014946454),(1252,1085498366040080493),(1254,105011884302430),(1255,39035414544391),(1256,7010591507109767299229),(1258,69827377856572),(1259,846767450192248965),(1266,77078097870478052255260838),(1267,7969930299079092404295),(1268,9408947495606255190178),(1269,9408947485154249990166),(1270,309519165997544756919897989124),(1271,8449437547607555735699),(1272,8486403092793753395252),(1273,14647138180724011745284),(1274,222657480679500),(1275,8855473082259450224692),(1277,391851654649405462),(1278,454896551270432809),(1279,140199880630434),(1280,2535588435190001627069233005953094),(1281,8560329707622524969126),(1282,314474552895238126259654983750),(1283,9002857885867424759941),(1284,563009333827960868),(1285,3136320334185749331972),(1286,31131979875570177766735876),(1287,26642407428),(1288,131399223705648),(1289,14295834769),(1290,91820294275113),(1291,102266460979345),(1292,16912449621),(1293,4161200178),(1294,4685981958111746252841),(1295,495452590638030889),(1296,16913170556),(1297,5839044627),(1298,102266796646454),(1300,4161200147),(1303,16980402364),(1304,9002984002601855918237),(1310,1107989974287311011),(1312,563012082607079492),(1313,572025879736918076),(1314,76170739305852197136924732),(1315,1747430194417139756),(1318,56630687899667),(1319,68916630976875148755771549),(1321,563013731270230075),(1322,69827176046639),(1323,1148555360108077246),(1324,504435047391412268),(1325,4280131069388460826629),(1326,25390246441303524251942918),(1328,19042574141505591390339090),(1329,1148550411634647206),(1330,30239858483222),(1331,981897982156111924),(1333,16175055060),(1334,56631425687559),(1336,59380540940324),(1337,140204511576247),(1338,12685058172),(1340,463918595274367017),(1341,9408924972660920287408),(1345,1148521271354851497),(1351,17115859112718429925053224698771554308),(1352,1148550411634589886),(1354,72846340826363998915141768),(1356,43985364631593),(1357,33539064520742),(1358,108312969494662),(1360,36876517584275186922176533),(1362,55528558764037),(1364,132503634845858),(1365,252558810735946541210676813830),(1366,224855832305670),(1367,122060086567113),(1368,139649856028784),(1369,3691397158),(1370,56628540252201),(1371,1148550411634221218),(1372,495452590436966473),(1373,33853944789827131569438764),(1377,119860593524822),(1380,117110270763165),(1382,604179119931819685171450945606),(1384,906210194089666827543604756526),(1385,604186074354943536044875063464),(1388,1148522921024987298),(1389,132503769120913),(1392,7859209291242790887558),(1395,1148555359906750654),(1396,923341288241266833),(1397,279801652587471652243129090089),(1399,1031441426750709908),(1401,463924644064911433),(1402,563005485335814217),(1403,1067478469435760772),(1407,255033179546539802133392408580),(1408,56631426162767),(1409,2555860939762476901350322098241609),(1410,135252279746723),(1411,722992045518114597826852093956),(1413,950363987329343654),(1420,126458804101254),(1421,563012083211083824),(1422,572024230469156911),(1424,7379454290852376666167),(1425,4612194980716322824252),(1428,418877101442629640),(1430,274751466596843564),(1431,14610226678178284904519),(1432,47832446959624),(1433,47833453936695),(1436,27203708975712865108738092),(1439,563013732343971891),(1442,122060086575305),(1443,3763527634444456624148),(1444,140204713083037),(1446,76775645023141753464930473),(1447,572019281391935567),(1448,28413077566733106960474116),(1449,161084493905996),(1450,70126220951334025176621190),(1451,1031444175731146949),(1454,4280135550448905371693),(1456,131404458352765),(1457,4501446953483360460853),(1458,1148550411030347951),(1459,972894630990553221),(1460,16175054993),(1463,1148555360108077278),(1464,391853303446970388),(1465,140203706147006),(1466,140203907473598),(1467,8892375597402300121224),(1468,16980476061),(1469,139104999874717),(1471,16175055055),(1473,8449581680390569533588),(1475,12818243634),(1476,4161200181),(1477,12349472831),(1478,8523276341),(1480,572024230469533743),(1481,562982942461566996),(1482,574473998380395573308752715798),(1483,72846340893922941463986312),(1486,572025879736934462),(1487,99516339667092),(1488,125908377215124),(1490,47832447107091),(1492,25691813727839492241530886),(1493,140204712829085),(1494,76473007681314534593249460),(1495,391858250309730311),(1496,1135039063399170237),(1497,7674768869354344947848),(1499,1049465172316979241),(1502,37783101318059662709833774),(1505,1139543209024012450),(1506,7969952820925856006277),(1507,8449437548707872800916),(1510,563017029335531597),(1512,65289853509024612403519621),(1513,423386197419933718),(1515,923324245609709713),(1516,13503584176538181550119),(1517,103907406004244),(1518,8523251547150365376678),(1520,9408911461862038323398),(1521,51682885427238),(1526,1040457421293019305),(1527,1842018980395655174),(1529,423386197889835030),(1530,51682885484599),(1531,100616656666781),(1532,2535603286540910613948541442342918),(1533,563017029805056045),(1535,628947897750361596845895303334),(1536,73752924623204367514050724),(1537,30829305680793252013326340),(1538,563000534513369133),(1539,490925898380771374),(1542,8523538487),(1546,16175055053),(1547,62127776063527),(1548,17114464463),(1549,17114456265),(1553,108307264643113),(1554,69826371084375),(1555,8523726935),(1556,745559),(1557,572017629976780822),(1558,30830486416546749686530052),(1559,38386900045993434027507756),(1560,124808865546388),(1561,2140029502323630850052),(1562,463924642588180487),(1566,1026913079789002789),(1568,2353007120167293719528285115924486),(1569,3320765255821304053764),(1570,495452587550883862),(1571,495452587550908438),(1573,16175005841),(1574,116558701961237),(1575,130303739011220),(1576,418884249006489676),(1579,572024230469533775),(1580,35062833720445117183467541),(1583,8523538514),(1585,46732801130504),(1586,7674638251220450476167),(1590,463922444504588329),(1591,1144034166616752334),(1592,9076870067985174806567),(1595,238717171281231877),(1598,69826572509271),(1599,40135395975204),(1600,1704031),(1601,114357733138494),(1602,69826370846771),(1603,454892702644117512),(1605,1130507972356915350),(1606,4169450598901238792240),(1607,16980090932),(1608,201764276387884),(1611,4612194981816908029993),(1615,62129655373872),(1616,508966136688746544),(1617,105010273116201),(1619,40133650972679),(1621,20771459338868439557598223172127744046),(1623,309515537338333352333466976260),(1624,314465485176787228646323568644),(1625,2048746225472978488259036617703428),(1627,3136216737647807332357),(1628,463926292795170823),(1629,37782363340203724858834988),(1632,31133160660864922755940356),(1633,628946084029577244935070228630),(1634,65894242622850078675615876),(1636,113263121064079),(1639,1085471976418877609),(1640,2292164851277815079366859686182920),(1641,46732801245203),(1642,140195182403647),(1646,14942254543110095839236),(1647,981897982156275784),(1649,4279883343371408932869),(1651,9335151511562809467084),(1652,9408884439714383716527),(1654,122608030015634),(1657,1148557009576845474),(1658,8892375605649106927791),(1659,8560320698775210991749),(1663,1107986675685154966),(1665,727939572700690847966047551493),(1666,959370085260206213),(1667,62127776047141),(1668,1040457422299799716),(1671,604179121703013394561763426436),(1673,139650796011693),(1675,2068941968090061800866585428148228),(1677,14295867593),(1678,887268506998317097),(1679,1139529467276329148),(1684,4280099542543949438981),(1687,4685981958111276752969),(1688,9003056068993060733037),(1689,8523251547150365376647),(1691,508963389520404559),(1695,69826371108911),(1698,1148474535667376183),(1699,224853684822022),(1700,4280131069392286162949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753376 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x342427982030331 0x33411887ab06d6 0x145c1bd81710336 0xec313876117c2) (w 0x1ee43db84d50f1e 0x1ec4402861d113e 0x33603b87af0146 0x20143db889f006d)) (q (w 0x2c2328082806f 0xec06583990026 0x18ec49440838ec2 0x13e448e8b570ece) (w 0x5c40cd81ab027e 0x1eac03680831406 0x189c0668599006e 0xec06584d50f1e))) (q (q (w 0x1ec4402861d0ec2 0x26201bc0770146 0x285c5338097039a 0x204494863d0c76) (w 0x135431387610ece 0x16642cd80770c3a 0x2ec0f540978076 0xcac15c80dd0212)) (q (w 0x189c02e8b5714ce 0x176009861d0076 0x1d0c05d894d1285 0x3363b080e90212) (w 0x113431d88c303ce 0x166c2cc809700ba 0x1c9c03684d50a1e 0x1ebc01b85230f56)))) (q (q (q (w 0x18743b0803b0196 0x1e3c05187b1100a 0x3004533405d80ee 0x104204bc61d16ae) (w 0x107460c4199825e 0x66427d834b03c2 0x24a431d88d3012e 0x1d9c040813f0466)) (q (w 0x65c0cd81ab1262 0x189c02e851f02e2 0x1eac393806d09aa 0x32c44f80370a46) (w 0x201430e87610076 0x1dc3c780a30f62 0x274117867c80bb 0x28204bc4730bee))) (q (q (w 0x25e0058097005a 0x16cc0b88577134d 0xfac04b82331262 0x25e3d588050a8a) (w 0x230c162844119a1 0x6ac0b882db128a 0x13fc14a813f02ca 0x754066416589aa)) (q (w 0x13ec09780970ae6 0x189c02e837502ca 0x1eac393806d09aa 0x227c3db80370a46) (w 0x1d8401d80cb0f5e 0x28c3d888050c3a 0x1a0202ec0770f1e 0x17428680830826))))) (q (q (q (q (w 0x28c3d880370a46 0x234c46140378076 0xc9401b405d83ce 0x27c43d740378076) (w 0x1de1a588f08077 0x1ecc31289350f75 0x20e3d787ab006e 0x18943dd812d0a5a)) (q (w 0x14da04bc7af006e 0x18943dd812d0dfe 0x25e04b87af006e 0x4b404b85330105) (w 0xdc31287af0f76 0xc5401f8a048107 0x2bd44c887190b06 0x26242688ab9042e))) (q (q (w 0xc944f2403f8c06 0x15dc0b8803f0f76 0x1ec42688ab91312 0x14cc29787ab13e2) (w 0x4d43dc80370f66 0xfe15f80050106 0x19444f485d71115 0x17340748545040a)) (q (w 0x1194541843d05c6 0x94401f812d0f76 0x1ee430180370ec2 0x109201fc083026a) (w 0x23842e283db1852 0x12143d589f11532 0x1ecc40285a70e22 0xfe01f878f006e)))) (q (q (q (w 0x16ba041c23318fd 0x1ecc01f87bb0dfe 0x1eba01fc7af006e 0x5c415c80dd1336) (w 0x17e4282850b0bb6 0x1a04539803b0aee 0x1ecc3d58625064a 0x309c3d7403b806e)) (q (w 0x25e01b803f13ee 0x12ac3d789f10531 0xdc04b87bb0076 0xd6446381fa8077) (w 0x28e0f187ba812f 0x131c25e896d14cd 0x11943c187ad090a 0x1ee43d980a30076))) (q (q (w 0xdc01f87b7026a 0xee2a788b4806f 0x2f8c65187211889 0x9442948a7a807f) (w 0x33660687ae8147 0x1e9c2558bf50f5d 0x167c3d3412d806e 0x3062097c7b3006e)) (q (w 0xb0c42a41658856 0x299c2e480a30aca 0x2adc1e7858d087a 0x5943b0876b025e) (w 0x20143dd80370f5e 0xdc06687a68333 0x10cc0b040cd8332 0x6660758ca682c3)))))) (q (q (q (q (q (w 0x133439384150595 0x19440f685b2839b 0x269c5de88790aee 0xdec1be85d70892) (w 0xc3c18b831102e2 0x2f4c241847f07b2 0x1324255830b025a 0x1edc3d58603025e)) (q (w 0xdc3d380ef019a 0x1ebc00287ad090a 0x227c3dc87bb039a 0x19fc31d84e2825b) (w 0x1e9c5fa81eb861e 0x188c0f541fb806e 0x2f640f68c9083d7 0x2ef432885b10b72))) (q (q (w 0xa8c14f8c1704be 0x27ac20e860303d6 0x4bc27f862301de 0x130401b87a70f6e) (w 0x1eb424280cd025a 0x227c3dc81cd000a 0x345a0f5c7bb0f5e 0x29942ef880f00d2)) (q (w 0x12045118a990752 0x8c6077837d121e 0x8c40f5848909c5 0x4bc27f862303f6) (w 0x1eac096841d0982 0x143d681cd090a 0x1edc01b87a70f5e 0xba2066c7bb019a)))) (q (q (q (w 0x2632096c8350da6 0x1ebc0668785006e 0xfac20a8ac2806f 0x213424284cd081a) (w 0x4be40b8730819b 0x33460d8ac30976 0x6ec4778730839b 0xcec19e81d10586)) (q (w 0x33cc15686170cc2 0x6ee09a88610eea 0x74619e824f0e61 0x261c4b0879905c6) (w 0x31c07381bb1006 0x218441b803704b2 0x1fcc0e6842f0606 0x4d43e18775019a))) (q (q (w 0x6ee3ee8802819b 0xda0e6c2530e61 0xc143a641eb91ee 0x2dea118c27d03f7) (w 0x1fca123c6190556 0x1b641a582471206 0x2ec3a68b790a8a 0x8c44008c3d131e)) (q (w 0x4d43e182590f32 0x4d45c687c28463 0x104c28f8536848f 0x8b42158b7f0b96) (w 0x90c46d83631586 0x110c2b085ed0c6e 0x21a413e8a2f1786 0xbfc3ba86610ed6))))) (q (q (q (q (w 0x129c0dd422d9182 0x18dc2b088db0526 0x1dd443486611786 0x1e6417f81350f86) (w 0xbfc19e830f1182 0x1e643f986fb0fca 0x8b440081cd1182 0x10e429385108377)) (q (w 0xa961f088e4845b 0xab63ba894d0e99 0xae625d84bd1585 0x1d5a165c0d70ead) (w 0xa32166c7cd1592 0xcc4165862114ea 0x285c39c42cb859a 0xa341338789066e))) (q (q (w 0xb2c53a875701ae 0xa439542cb8c42 0xbec125833c859b 0x188c31d867e85af) (w 0xba61b2883885b7 0x2aea179c0070b75 0x19c42028879163a 0x9842e342ff905e)) (q (w 0xc2e19a86828607 0xca600380050ff5 0x1334263842f047d 0xcae0a38776847f) (w 0xa7c300821303a5 0x347423641d38542 0x9644de43318c9a 0x20944b3882686a3)))) (q (q (q (w 0x1fb4403823f0652 0xd8e1c983ba86b3 0x1fb41ac84850451 0xd6613682d28453) (w 0x1d521b2c2bb006d 0x143fd848516ce 0x22741ae868c86e7 0x1afc4ae88110742)) (q (w 0x18fc27381330fa6 0x120c42383570882 0x309c368847508fe 0x209c07484b71852) (w 0x4d44128037047e 0x143fd84850f96 0x1fec5648754847f 0x13c1de435d800a))) (q (q (w 0xd7411f405b80b6 0x209a11fc8070f96 0x209418783251322 0x2e4067875486bb) (w 0x2b423740b9889e 0x113c15985e30172 0xabc0c782d304da 0x143fd8485057e)) (q (w 0x2e609a880706ba 0x18344a6818910f9 0x2c43aa82bf022e 0x1fec24280af0156) (w 0x4d4403835d000a 0x3302067c7a10172 0x11d42418553029a 0x20641df88951852))))))) (q (q (q (q (q (q (w 0x204428c834b096e 0xdc099846b104e 0x20943018ac908be 0x37400287fb090a) (w 0x63c585887d0172 0xafc09a880706ba 0x1e8406782d30eaa 0x2e41b988068173)) (q (w 0x1fb411487cb047e 0x33e12680f88173 0x3e63a680050e95 0x1fdc08e85270615) (w 0x51c3c58a710176 0x20020a6c7970fea 0x1406387990f16 0x232c07c414d829a))) (q (q (w 0x8fe3b780368453 0xe6c016852716ed 0x2c21c8bc508da 0xbaa126c36d090a) (w 0x2c6426542b38722 0x934159800b0872 0x1c7a126c48506da 0x12145b3824d17a2)) (q (w 0x31c30a424d8872 0xedc4d782068567 0x1e4050809f045e 0x2e005843904a6) (w 0x1cc203cc2dd1015 0x4d400582dd85ee 0x1dc2005c0b9049a 0xc042ba424d86ee)))) (q (q (q (w 0x15dc19e83b7135e 0x19cc43182eb861e 0x1cc412984c90956 0x288403c862b0872) (w 0x309a1aec0f9026a 0xbdc129899105d6 0x288403c80f906ba 0x2dd414942eb826a)) (q (w 0xbae175832508ca 0xbde027804d055d 0xbae05c876b05d5 0xd7640180050fed) (w 0x27a1b6c4bf1829 0x13416e837384a6 0x3e2029c43900a6 0x2c405582dd17ae))) (q (q (w 0x9343b58053078e 0x47c2d240538ed6 0x1374229835f019e 0xf1415f82510a66) (w 0x1514103814c8157 0xcf44a685950b92 0x270401b80f91196 0x93409a8439064a)) (q (w 0xf141b640b1892e 0x94c16e40cf8792 0x93405580cf0162 0x2c175876b00a6) (w 0x30c5ed400b8172 0x1cb46608253030e 0x30a442384750906 0x12ac25f88a101d2))))) (q (q (q (q (w 0x1fa43b784c9006e 0xf641e287e50eda 0x1e2a029c4330792 0x151457b85f7124a) (w 0x1f9c4dd85c915ce 0x23742c68ab70f2a 0xdc25f83251142 0xf143b6876f0992)) (q (w 0x2ae02984330792 0x14e05c800b00a5 0x18f40cb856503cd 0x2adc57380950b92) (w 0x12fc4a083250b1a 0x189c21983c9078a 0x2ac219876d0992 0x14e02980b90016))) (q (q (w 0xcfc18f81ff0925 0x94429484070322 0x26443f84095857e 0x1f4a055c30f064a) (w 0x211c24184e70c7e 0x12dc3688c2706ae 0x1e5427f87f101d2 0x1db43b78037012a)) (q (w 0x2c09a87ef0fca 0x2dd466f40958172 0x19ec0d640b188ca 0x1e542738a590d7e) (w 0x120c3a4850317ee 0xd5c23a88470742 0x3a425b86d1184e 0x1fa409a87ef0eda)))) (q (q (q (w 0x2ac05887f1012a 0xdc3f281350fde 0x1db405c80530ede 0x143f240538016) (w 0x2e00580530fc6 0xda04ac47d10f1 0x7cc13a40ab9592 0x47e17389d50163)) (q (w 0x53618a831d10f1 0x67a0f9c2cb1441 0x67e19c8ccf156e 0xd820ffc2f31001) (w 0xb2e538889507c6 0x3102175c3e314b9 0xb6a179c279017a 0x2ec19842db8976))) (q (q (w 0xcc60a38a090f16 0xce65b3860d050d 0x22da1afc4350999 0x1f921b0c5470c16) (w 0x1f4a1b6c7ef0122 0x34414843778802 0x25dc5a8439184d2 0x3f41c284828727)) (q (w 0x25616f809481fb 0xc0e14f83030545 0x2ea21cdc59916e5 0x263c273892302f2) (w 0x183c12c830d1176 0xb9c355430d828e 0x24ec56c89388743 0x30406483a08763)))))) (q (q (q (q (q (w 0x151c49588f4877b 0xf2e0088cc4878f 0xf3600d80170a91 0x25621f1c6370525) (w 0x2c8c45f897b05c6 0x269a1a9c3530c22 0x5c1e543eb86f6 0xfee2bf8bbc8797)) (q (w 0x101e40084e5100d 0x2dc2208c42f0799 0xa840b986bf0ba2 0x126a20ac25901de) (w 0x12ec1e644238d82 0x10f61af84c7081a 0x183c1738b5d0ca1 0x96427384148887))) (q (q (w 0x11462e886be882b 0x339a231c2fd006d 0x1dc3cd44778792 0x11ee1298bb280ef) (w 0xb8c17e883d006d 0x1e54590888e8903 0x126e5038036892f 0x103c0de84350e49)) (q (w 0x103e3d2832508ca 0x129e03480c30211 0x12143ca8c290726 0xf6400280e90f2e) (w 0x12f40de8799099a 0x103c26487a50956 0x25c23282bb006e 0x169c3d2875d0c4a)))) (q (q (q (w 0x120c07e84968577 0x2fd45f183171852 0x3ec3cb84850f2a 0x1e6426683d9000a) (w 0x12ac25d84bd037a 0xaec3c887a50992 0x130421e872481fb 0xbf416143938f4a)) (q (w 0x6c217ec33d067e 0x7a412f8385182e 0x286c59982a3041e 0x285c17e830f106e) (w 0x18ec226849f021e 0x1c9421a842d037a 0x12143cc879501de 0x10743d2875d098e))) (q (q (w 0xaec3c880fd0726 0x2dc3cb40fd8b4e 0x3f63a080fd016f 0x81408881130e81) (w 0x43e3ae88370642 0x2b9c089c5e50555 0x2040168031021e 0x28404e85eb0096)) (q (w 0x14441db8521040e 0x10fc00383cf0b1a 0x3f43d0872504a6 0xb63cc875d0f4a) (w 0xe0c26484ab0531 0x1c9421f802d0f3a 0x1e5407e87a10f32 0x1d8c05b402d816e))))) (q (q (q (q (w 0x1e8401680318872 0x4cc3cd402d81fa 0x11042ed82a51482 0x15fc368847f0b1e) (w 0x12dc0748c290b02 0x115401887a1184e 0x1e64016862b0c06 0x115433187988063)) (q (w 0x35c01b40318062 0x27613480368097 0x32c206bcc4b0e49 0x3f61d284831446) (w 0x43e2c08a550b6d 0xb9412d8a4305e5 0x6c631582df0c12 0x6c435f84b713e5))) (q (q (w 0xb7c07e83a3021e 0x3f620480630c56 0x30343ff88610121 0x6c61c1866a821f) (w 0xeaa0dec4350449 0xda102c2a50842 0x55401b4207860e 0x896145803682ab)) (q (w 0xda129c28f006d 0xbbc01b4269851a 0xa3617d80368517 0xda147c291006d) (w 0x20b401b42898512 0x36e13780da8523 0xda069c0d3006d 0xa0401b40d181a2)))) (q (q (q (w 0x36606c80368503 0xda141c283006d 0x188401b42ab8c36 0xbbe30f80368577) (w 0xda160c2c1006d 0xaf401b415b82b6 0x9961328036857b 0xda133c267006d)) (q (w 0x57401b42f585ea 0x58e0b1803682bb 0xb0a0b3c167006d 0x9bc0b442c384de) (w 0x5be137816e82d3 0xda17dc9c1006d 0x27bc01b41018202 0xc865278036860f))) (q (q (w 0xda1c9c857006d 0x29d401b43a390c2 0x103e4aa80368757 0xda24bc969006d) (w 0x21a401b449f973e 0x130613785e8897f 0xda26ecbc7006d 0x6e401b44e3933a)) (q (w 0x139657080368373 0xda24ec49d006d 0x27fc01b423b8476 0x13f6460803689e3) (w 0xda10cc219006d 0x9bc569411b8236 0xdbe1b780368a0b 0xda048c26f0121)))))))) (q (q (q (q (q (q (q (w 0x13bc01b450d925a 0x143e1378bac89df 0xda059c0b3006d 0x9bc01943ed87da) (w 0x15e02b80368067 0xda170c2e1006d 0x88c01b42a98552 0x2d605a80368447)) (q (w 0xda275c4eb006d 0x173c01b40398072 0x61e13781868a23 0xda0f9c1f3006d) (w 0xe4401b42d785ae 0x67e0cf80368723 0xda137c26f06d9 0x1b3401b41bb8376))) (q (q (w 0xec61d8803686db 0xda1a9c353006d 0x8c47e40379462 0x5141d04025804a) (w 0x22ec28e887501e2 0xf8c32f40f19092 0x3ac37e43a1881a 0x4d45c6847887c7)) (q (w 0x94409e833c8a27 0x3340fd82310ac6 0x6ea066c51300f2 0x200a0ddcc8f04fa) (w 0x104c20b87c90a3e 0x109c46d84c90956 0x159c2b482930a1a 0x1e6409a84790eea)))) (q (q (q (w 0x323c517866109fa 0x9f625f86370bda 0x19bc2bb83b30a2d 0x10bc46d84c90956) (w 0x19842b8850d12da 0x18a42f68c8f145e 0x75419643b3897e 0x7fc50e88030766)) (q (w 0x1e40dd880704fa 0xe8c3cc86610c72 0x33427e8c8f097e 0x33609a84790eea) (w 0x323c24389ad0741 0x91c03c41bb8556 0x3340dd84c70572 0x26b20ddc0cd090e))) (q (q (w 0x33606681bb090e 0x336066830501f1 0x26920ddc52b0445 0x252111c4d10af2) (w 0x151c62b84991722 0x8a440342478c56 0x1fcc3ba875f048e 0x8a603c80cd1442)) (q (w 0x53625c84b10299 0xbfa13ec46301f1 0x1d7c12342ab8922 0xb8c5c381d0848f) (w 0x1fcc3e18259107a 0xc1c22c840683a3 0x10438d80b50212 0x19440f88185007a))))) (q (q (q (q (w 0x2ef432a88790d66 0x201c5ce84b10d96 0x3e424082190522 0x17742ef825f179a) (w 0xa7c1518217080a 0x181c3e18671105e 0x18ac16081a10fe6 0x1dd40e884f100f2)) (q (w 0x1f0c18d80cd1442 0x1dd40e884f100f2 0x1f0a0c2c7c301ce 0x115c2b541d18636) (w 0x18ac12c830d01e2 0x20bc25c84a30942 0x31fc37440f18c0e 0x32ec5de813f046e))) (q (q (w 0xbbc12b825f051e 0x1be430388010ad6 0x118c25084a30d96 0x286a10cc4570176) (w 0x8642a384df0bba 0x8663cc860708b2 0x28a407383e30d2d 0x2c745ce80f10432)) (q (w 0x3e40c287990f86 0x20bc25c83c30c56 0x1fcc25084a303a2 0x201a078c0cd1442) (w 0x20bc25580f114d6 0x3c60668a2103a2 0x19c42bb83b70e61 0x23242a288070c56)))) (q (q (q (w 0xc6c0668a2101e2 0x18fc1d442198f86 0xef415542918c82 0x7d431588bb05ca) (w 0x282c26942ab905e 0x2962bf8021014a 0x124432584d913d9 0x2a6c0bc80a508c2)) (q (w 0xaac60386010592 0x20bc58e85ab0afe 0x233c2a681d10ce2 0x3c432988c90432) (w 0x1f0c0668a210c56 0x6143cc87f30c0e 0x3c607387c2814b 0x7463e180e70c01))) (q (q (w 0x5cc07888491659 0x7440c287990f86 0x3ac096421983ea 0xa7415185df08ba) (w 0x1f0c0fa82191176 0x4b60e887f30c0e 0x4b432780e71085 0x181c3e180cd1442)) (q (w 0x327c403412d8fe6 0x1a5419e83c3156e 0x7a40f680c5027a 0xa7c3008261165a) (w 0x5cc40180f11092 0x1f0c3ba817902f6 0x29403c81850f32 0x193425184a105c6)))))) (q (q (q (q (q (w 0x1fcc0668a21025a 0x2372096c7c31216 0x201c40083f7045a 0x1a542a785550786) (w 0x128c40180c50606 0x9840bc817b0942 0xa7c15188d90ca2 0x1dd409680f11086)) (q (w 0x181c3e180cd1442 0x1e40c287990fe6 0xc44474412d814a 0xb3c05441d1818a) (w 0x1bc434a8aad0d8a 0x1f7c2a781d10bc2 0x2a630380c50ca2 0x18a43228a1115cd))) (q (q (w 0x200c55b88070152 0x5e40bd8213052e 0x2a6119830f0eea 0xb720a9c7df02a5) (w 0x18434341d191fe 0x201c0a981ad0d4a 0x1764130865103a2 0x8cc06280a90542)) (q (w 0x288407c8463067a 0x1fcc30387c3019a 0x29403c81850f32 0x1b0a054c12d061e) (w 0x163440388350a9e 0x5ec109880315ce 0x18bc150845d02f2 0xf542ec86290bae)))) (q (q (q (w 0x33451080a90ca6 0x1e643f986070f86 0xc3c0528079030a 0x1bc455040a9825a) (w 0x5ec3178bef11b2 0x225c150853d02f2 0x147406480c109ce 0x33451080a904b2)) (q (w 0x1e643f986070f86 0x19245b140a9830a 0x21d4376814511d2 0xb9c1de86bf0faa) (w 0x87a060c17b0c0e 0x19f44d387e5076a 0x10742bb8c7f099a 0x16e42d981e903e2))) (q (q (w 0x334510864d165a 0x201c3118233058e 0x1e6419e8775156e 0x4b418782e3030a) (w 0x267a0a9c0a500f2 0x282463f80bf07fa 0x7c447985b90b66 0x3140a98b2d03ea)) (q (w 0x2b0c40383d90182 0x200c1cd82db156e 0x5c40bc817b0426 0x1f0c0668a210eea) (w 0xb1c0c287990fe6 0x2a4171833d0466 0x29403c812d061e 0x7c43438a46814b))))) (q (q (q (q (w 0x3140d681a900c2 0x294150825904c2 0xb8c163833d0466 0x1e643f987c30152) (w 0x39c096830f030a 0x32dc13a40a58f86 0x8cc63b40a98192 0xc9422f833d0f32)) (q (w 0x2a417180f9014a 0x1fcc30380c9004a 0x2a609182f8804b 0x334510802500f2) (w 0x37c498899e817f 0x322c1ec817101ca 0x374340867d0572 0x37c4cf40c18c4a))) (q (q (w 0x32608281ad008a 0x3241ce84870999 0x16cc2db854d083a 0xc943f980c10aee) (w 0x3261b483f48183 0x107c39887e5011a 0x16cc2db8545083a 0x1f94291850481bf)) (q (w 0x200c54c85f50a8a 0x10044dd867d0b72 0x37c2bb83fd0af6 0x8cc06083f71586) (w 0x20043128465064a 0x117c3cc80c711d6 0x33451087f301f2 0x65c40140c1814a)))) (q (q (q (w 0x17743eb883314da 0x253413c820b04ae 0x1dd4060833d05c6 0x31c05f80dd0c0e) (w 0x2943f980f9064a 0x2b0c24389708183 0x201c0058b75073a 0x29419284650182)) (q (w 0x121c62587308183 0x37e403800b073a 0x48c4174105814a 0xe7424384c70956) (w 0x54e50788ac825b 0x118422e844513d9 0x31c30381531192 0x218c255812e82a7))) (q (q (w 0x288409681530afe 0x4143f980bf019a 0x4a2096c0c100f2 0x4140668a210afe) (w 0x28840a987f28253 0x4a408280bf019a 0x237a05fc0c100f2 0x33451087f30152)) (q (w 0x2fb402c8b548183 0x41629284d51986 0x414094c1e31005 0x2940608799057e) (w 0x22fc400839d0b4e 0x181c0668a21018e 0x21a060c6670fe6 0x153c173814101ea))))))) (q (q (q (q (q (q (w 0x237c507812d0d3e 0x1e422f80250f32 0x29406380f90182 0x181c0668a210ef2) (w 0x197411240258fe6 0x99407c82ef08c6 0xcda043c0a506ca 0xb84043823304fa)) (q (w 0x941b283531002 0x33451087f30eea 0x9f411d4087814a 0x28843f983531002) (w 0x21c3cc82bf019a 0x318a012c025014a 0x200429881c700be 0x114c0c4822901ba))) (q (q (w 0x3e4052845f047a 0x50413a40878fe6 0x18405f8c628183 0x9e413a821d0282) (w 0x3d63f980c70c0e 0x1284251864d1919 0x260c2eb82a4820b 0x4b622e8461088e)) (q (w 0x226c0d38cd30d19 0x314030812d020a 0xb9417380bf18c6 0x288430388eb01ea) (w 0x1fcc0638025019a 0x20045a6812880c3 0x117c04380790452 0x2940308799057e)))) (q (q (q (w 0x3e401287e50b4e 0x200a030c0cd1442 0x200401c88510366 0x2852043c607119e) (w 0xabc11287990466 0xb84177823b066e 0x2fe1b282650eea 0x12744df80b5081d)) (q (w 0x22b437282231006 0x2fc400854718ae 0x169c07c8463010e 0x18ac012836504ca) (w 0xbec0668a2100f2 0x21e3f980a500c2 0x13bc699875b081d 0x13463240bf84ca))) (q (q (w 0xb7405a843b0496 0x2fc24981bb081e 0x22b437282231006 0x1dd431588cf18ae) (w 0x135c1b287e50b4e 0x334510854704fa 0x94030808701f2 0x25a012c7f3014a)) (q (w 0x3e401280790c4a 0x1841b285a70eea 0x118c19d4025814a 0x9440082e101f2) (w 0x2943ba806106ca 0x1e02012c0a501be 0xb8c4a682750416 0x424072873111fe))))) (q (q (q (q (w 0x922026c06d0eea 0x30f2030c94d066a 0x8cc2de8c7f09ee 0xfcc0198061067a) (w 0xce3cc877507e2 0x157457b89bb08e5 0x2534030844f0b2a 0x23c019811d05aa)) (q (w 0x2b0c219804d0176 0xc94232862502ca 0x4d44048603073a 0x232c5fb8799004a) (w 0x27244ea40338eea 0xba026c2e3066a 0x1b7c38b85870a06 0x50456186c507ee))) (q (q (w 0x321c1628195028a 0x2aa41218c7f035a 0x15dc026833d0466 0x20bc431830f0436) (w 0x202422a84c90956 0x2fdc3cc806d026a 0x232c01980cf1016 0x201c01280530eea)) (q (w 0x2aec0d78878809b 0x23243298bfb05ca 0x18fc152848918a2 0x10ac54c81e11586) (w 0x18ac067804d083a 0x2fdc3cc80331016 0x14c40384550eea 0x4d44048603004a)))) (q (q (q (w 0x201c3ba823f0e9a 0xf9c39b88008067 0xdb425c84b104be 0x27544188a1b0ca6) (w 0x89c405862b171a 0x180c156820b064e 0xc3c17181fb1012 0x1f0c3ba833f0682)) (q (w 0x13640382510066 0x1f0c02681e50581 0x2e2416040538066 0x1e6401987c3009a) (w 0xc44547880280c3 0x10cc0b080a31002 0x9641288b650572 0xd3c18540878416))) (q (q (w 0x151457f88030a52 0x202c2b689d50626 0xab41058061010e 0x4fc013874d017a) (w 0x7ec459851d1012 0x1dd4029833d05c6 0x18244038251004a 0x1e6402682c104b2)) (q (w 0x1142026c0330f86 0x286c1888679062e 0x8c440484e701ce 0x201c30482590586) (w 0x1340d080330f86 0x1860618ce280a7 0x21e25e83250be1 0x150c1638a5512a5)))))) (q (q (q (q (q (w 0x21b44ea8c570b66 0x18ac301875310c6 0x2fe2138410816b 0xa3a062c2e306c1) (w 0x2e0a066c26705ea 0x14427282a90bf6 0x14605983bb0782 0x2da2067c14b11f5)) (q (w 0x94448240df8976 0x2f4c5ca848281eb 0x4a660687f2820b 0x3bc4b2866d0209) (w 0x43e08787f6820b 0x5040f7412d8fe6 0x157429684f2825f 0xf9c2ab414b86d2))) (q (q (w 0x58612b825282a7 0x5e610b821b1175 0x248c23e814702a5 0x6840264153839e) (w 0x225405e82ea830b 0x181448184e110ea 0x1d320cac25909a2 0x352427041a785fa)) (q (w 0x177407383031002 0x2e1c0f4855f0ba6 0x1f0c0d3830f027a 0x25bc2e485450f32) (w 0x39c62241a7839a 0x15dc2c6880302f6 0x1f0c0c28799034e 0x1f5a019c033100e)))) (q (q (q (w 0x5040a285dd02ee 0x36a0a0c27504f2 0x11b42fd844f19ee 0x14b41b5861d08d6) (w 0x1d45cb801681b7 0x113426083470296 0x11ac3da860d0bf6 0x14b41b5861d075e)) (q (w 0x10a41b140db81b6 0xd14071414b802e 0x36c059852d075e 0x10c42cb40e386d6) (w 0x17ec1c9414b8296 0x52c071417786de 0x14b406d817706d6 0x3a407840db8d72))) (q (q (w 0x113c22683ca81c7 0x1f740938c6c81e3 0x36e24280da8297 0x19f20bbc6030c9d) (w 0x1433141859126 0x6a625584c6834f 0x11bc236861d00ed 0xd5c07e87d280ef)) (q (w 0x309c08f84a70da2 0x12c3ca84b7126a 0x1d040848031005a 0x3f605d81a701d2) (w 0xd20d9c79907ee 0x1104018846f0c3a 0x12f420c87a518be 0x10b41e284c508da))))) (q (q (q (q (w 0xd639281b30f32 0x151c0da85770169 0x179c30e879b0a76 0x1dc237879d0bc6) (w 0x1de3cc81a70f42 0xf1c171811d0e81 0x3c45ab83f10f36 0xd42368077089a)) (q (w 0x1e640d380d70f42 0x3f201ac02d0062 0x1e643d0802d0812 0x35c01a80310f2a) (w 0xb9c2538c328063 0xa641c287410156 0x1e4418e83150896 0x26440748c5f096e))) (q (q (w 0xc4242879512ce 0xd60168799034e 0xa641be858f114d 0x309c25b831d062a) (w 0x1de4c88c29126a 0xd44ea865307ce 0x12143ca802d0c56 0x1e640d386030062)) (q (w 0x58c147402d88aa 0xd620f85b08063 0x544222834d16a5 0xacc22e84610056) (w 0x7d44d940d7818e 0xb601680b681e3 0x8ac1e6842d013d 0x143431b85670666)))) (q (q (q (w 0x252425f8661110e 0x27e6478617015e 0x39c43a81d312c1 0x1c3ff40b784b2) (w 0x9207ec80b000a 0x69e22a8163800a 0xa540528bab0e99 0xb8c626851c814b)) (q (w 0x6ce42e83a31692 0x2f40618a8f0329 0x2dc3ec8311062e 0x96430b81ff1092) (w 0x1c08783a30366 0x3f40d380a501de 0x9207ec39d0c86 0x952087c0fd181a))) (q (q (w 0x2b0c55784ab01c6 0x18dc07e8295000e 0x323c68f8367097e 0x10320cac10f090a) (w 0x143a0d9c10f090a 0x31ba0dac4850d72 0x121430c8477017e 0x199c0d981b50ed6)) (q (w 0x3f60ca810f01fa 0x2da087c0070e99 0x202a05bc0c70c86 0x29600380a5171a) (w 0xe0c46b81b10ffd 0x2dc3f987e3025a 0x27a052c0fd014a 0x18e42ad81110bd6))))))))) (q (q (q (q (q (q (q (q (w 0x127c08d84e3189e 0x1d2c39784bf0cc2 0x1b408480bb191e 0x29427e87e3005a) (w 0x1d3204fc0e701fa 0x27c00380a50372 0x12cc201409f834e 0xb2052c6410b06)) (q (w 0x283461a40b78476 0x96c12e81450282 0x3f613c82750bba 0x38607080eb0d0d) (w 0x24646318041073d 0x219435286b101c2 0x4d43e1404184b2 0x72401640e1813e))) (q (q (w 0x4b6231801c8237 0xb20a0c4630511 0x15141fa415d82ba 0x12cc3208acc832b) (w 0x15e41c1817c8367 0x6d60e2802c82fb 0x237455b840b0b95 0x6e629087eb0b1a)) (q (w 0x145c1bd81711235 0x2d9a0ddc0ef0a2a 0xa941df41c5890a 0x11e20e4c6030aa6) (w 0x30ca0e6c7c3000e 0x16c423e8a4d0afa 0x82429f85450f8e 0x162a0e7c1e902b2)))) (q (q (q (w 0x824108813f14e2 0x15bc2d8847d0b72 0x12d40e787c5119a 0x107404c80930256) (w 0xf2401e80710f96 0x44438e8b690992 0x2b4234846719da 0x341408c811d0216)) (q (w 0x2894180808b030e 0x129c3a286670e52 0xc3c3b280e91a26 0x1e4c0f481d90f7e) (w 0x12140e687cd0f86 0xf74628409388f2 0x151408288c9184a 0x135c1a78521034a))) (q (q (w 0xa3a04cc7710efa 0x1c0c49082bb025a 0xe9c05d83f90132 0x143b88b7103c2) (w 0xb4c3828a7900da 0x4ec54e834b005a 0x312c39140998686 0xb4c1268485015b)) (q (w 0x26638d80990686 0x42e09a809f0e39 0x1da088c9670e39 0x1c38483d908aa) (w 0x1de38d83670e0a 0x1d1c2e483830e7d 0x26407780a304a2 0x1e34499871b05a6))))) (q (q (q (q (w 0x1c14003870900ee 0x4ec1b383e907de 0x1de38d83430272 0x164c03f80df16ad) (w 0xde429785cb0386 0x94403b8a9d073a 0x3fc471871d0132 0x1c241a1813b0272)) (q (w 0x3d2051c2d30216 0x28c3b680db0aea 0x3fc471871d0132 0x4e409d81d705a6) (w 0x42c38480770686 0x94429781c28147 0x119438e809900fe 0x10e421f83d706f2))) (q (q (w 0x4e454e80a30856 0x1c2416980770686 0x196c3a3407f8216 0xb4c2978521005a) (w 0x280c3be40a38696 0x1d94470837b0706 0x4e41a5802d0132 0x42c38480a30686)) (q (w 0xc7c08841198e36 0xd0c09c8a9d0232 0x1c2438280a305a6 0xd0c1d7871b0216) (w 0x1c7203fc07f0e26 0xe7407a800b0132 0x1c2403f83790aea 0x75c14382d30216)))) (q (q (q (w 0x1c6c44480770686 0x1fe085870880ef 0x2fa04cc5330059 0xaec1c840a38872) (w 0x3d621f8372817f 0xda085c60f1245 0x10dc23d40378576 0x46613285108223)) (q (w 0x195a02ac59100a9 0x18940c2412b99fe 0x4ee05782a8825b 0xfea0c2c6050e31) (w 0xe2405241878b02 0xe0a28002814b 0xb620a2c139033d 0x914016419f8662))) (q (q (w 0x55e0ab802c834b 0xb20aac1550059 0x93c01641cf847a 0x74e128802c83a3) (w 0xb20ebc52f0059 0x14c401641e58a4a 0x7b6294802c83d3 0xb20f7c52b0059)) (q (w 0xb0401641fb857e 0x1f603e802c83ff 0xb2038c0710059 0x56c016407580ea) (w 0x82615e802c82b7 0xb20c4c1890059 0x634016418b8316 0x64e0c9802c831b)))))) (q (q (q (q (q (w 0xb20c8c1910059 0x57c016415982b2 0x1ee03d802c82bf 0xb20c7c18f0059) (w 0x6fc01641c18382 0x71e0e3802c837f 0x672016c1c30059 0x6840b6419d8342)) (q (w 0x5a60d0816882db 0x2020e1c1a10a71 0x68416140818342 0x846055801c8343) (w 0x4be173812f13a9 0x866177815d09f1 0x13e4279820302d1 0x80e0c8851a82d3))) (q (q (w 0x87604c807d1529 0x67210fc49313a1 0x75c10c419d844e 0x80e31382028447) (w 0x16341d683450a29 0x896389834905a6 0x321c0858045195d 0x1b40a38927035e)) (q (w 0x8a60c4894c844f 0x89616981ed0449 0xcfa056c0ad05a5 0x75c2ba422b83f6) (w 0x8bc04585cb0b92 0x74c21f80f50142 0x17c03687230222 0xb4c0748109003a)))) (q (q (q (w 0x1c1438d807f0c86 0x2d4200ec0ad090a 0xa642ed837d15ea 0x1c8c5b484ab08fe) (w 0x1fc16980e91852 0x30c38287030e36 0x3d60568485003a 0x11c42e081490e8d)) (q (w 0x4dc09c84f909f6 0x18742398441068e 0x1dc16985a901ea 0x1214382871b0692) (w 0x7600e80bb015a 0xa9a056c6230449 0x2b4389401d803a 0x3d6606871a815b))) (q (q (w 0x3d4088c00b0e39 0xd1207ac0ad050e 0xd2431382031156 0x1c7209cc2d303da) (w 0x3d41ce8139181a 0x2c0a07ac71b015a 0x120c336844915e6 0xe0c07789fb10a6)) (q (w 0x1c5a09cc4d11572 0x2c0c1cb844912be 0x10920a4ca4d0706 0x2c040a482258ee6) (w 0xc2409c84e90752 0x1344143838315ea 0x1c6c03f80f50e8e 0x8be3958b068273))))) (q (q (q (q (w 0x8c118cb310221 0x1c6c00e8287029e 0xb2c1668230829f 0x1b5c117814f112a) (w 0xa1c37586c10d5a 0x61409c827f003a 0x29431581c909a2 0x1fc30180f50e8e)) (q (w 0x3bc530414f8e36 0x161423f882f08ea 0x112461284ad0bc2 0x743158185029e) (w 0x180c07a874709a2 0x1c6a0a7c71b00fe 0x874391422f9852 0xb4c382807706f6))) (q (q (w 0x217c1cb421d8272 0xee424184050392 0xa1c077821d126e 0x3d43a3814f045e) (w 0x4e4088871b00fe 0x3fc17d40f5850e 0x3fe38e8713003a 0x44638e82870015)) (q (w 0x189c1b28b05047d 0x4e600e871d05a6 0x2943b98d291885 0x1d1c2688cb9149a) (w 0x44403681a30272 0x1c6c03f860301fe 0xa8a07fc70301ea 0x287c636811199aa)))) (q (q (q (w 0x2dba09cc0ef02f6 0x1c1c03b82d30226 0x31c20a7c0bb04fe 0x12ac2618be3068a) (w 0x149c3828b71029e 0x1d1c2c686230376 0x3d41a482d30272 0x1c1209cc6670e36)) (q (w 0x85c2ee88a715ea 0xa7c25984ad0a4e 0x2fcc4b28c2b0546 0x3bc03f82d3050e) (w 0x4e4389894b0e8e 0x1c120a7c0f50e36 0x149c241847f1956 0x1fc14381050cda))) (q (q (w 0x1d1c38d80ef05a6 0x3c459641058632 0x180c2a982a513aa 0x31fc35141bb8c56) (w 0x1f440a186d7154a 0x6ec61786c10aaa 0x41461288630966 0x252c0a783190626)) (q (w 0x3d407f81390e26 0x1c6c03f8603003a 0x1c1a03fc70304fe 0x3d600e827f0422) (w 0x148427c81371a1d 0x29e45b887470176 0x88c38280f50e3a 0x1c1c15d807f01b6))))))) (q (q (q (q (q (q (w 0xd2400e871b04fe 0x6b203bc2d300ee 0x44a03fc0211226 0x3d605d81071352) (w 0x300a07fc1ff03e5 0x4160248383094e 0x30c084802304f5 0x2f740ab84928047)) (q (w 0xa3a083c1fb036a 0x2ebc35741378576 0x6440fd89928273 0xe6402c87688287) (w 0x166101849303f6 0x19fa01ac57b0069 0x5020a7c6810d36 0x140448c41418096))) (q (q (w 0x55e2ed80ef10a6 0x129411c854d1941 0x1b1434887010d8e 0x624045821e8377) (w 0x2860e881bf0142 0x66c0f3810d00ed 0x2d3c142410d832e 0x317c36880f310ee)) (q (w 0x206a0cdc1f7096e 0x1fbc4be88091a5e 0x22c0864203904a 0x1cb408e811706ea) (w 0x135405d84730a3e 0x1f9c31381090c3a 0x1efc3f487490086 0x1a3452082e30fc6)))) (q (q (q (w 0x8c15289d501e6 0x176c43c8bbd06f6 0xa6423a88470882 0x18240748c5f1852) (w 0x26e42d38005015e 0x218c2bf85771346 0x18ac16f83570d7e 0x18d2045c4b70da2)) (q (w 0x644441410d8122 0x80c0cd81fb022f 0x8c08687ef0f9a 0x3a461388470af2) (w 0x182425b89b90116 0xd52045c5a70cce 0xabc15a830f0bfa 0x189c0c8885901ba))) (q (q (w 0x40358d028337 0x542035c6b501e6 0x96c0858279004e 0x9e35386bb05ca) (w 0x4220cfc547033d 0x8aa021c043008e 0x4fc0624047864a 0xe540c98084818b)) (q (w 0xc6c6428a1a810b 0x79c13581068327 0x6d40d281cf02de 0x41e0f78191038e) (w 0x23120b7c15d09b9 0x80e11a8b1b042e 0xa6015802910e9 0x21d45c982e50005))))) (q (q (q (q (w 0x84617285be8007 0xee01d858b0b61 0x5de2a688bd02ed 0x1084628421d9672) (w 0xac411081c0843f 0x8ae526841a8447 0x216c43187f911d9 0x18ac268895d0ce2)) (q (w 0x8c60ff8496845f 0x99402b81450561 0x4620a2c32506ca 0x46614681eb0312) (w 0x6263fb8c470f81 0x13c0f381550235 0x4d43e0404f8316 0x17140a44155813e))) (q (q (w 0x13a457a83090752 0x1f320a4c4d10706 0x3d20c5c81b14f2 0xb6c1e640f5883a) (w 0x3d433f423b8736 0x109461140f58992 0xdf4220844908e6 0x3d4255848308fe)) (q (w 0x2ec311823b07b2 0x79c0d2833e81eb 0x7ec0a1877b04d6 0x7020f3c325015e) (w 0x258c20a404f809e 0x5c0088076847b 0x24bc21580118036 0xf3c0f681d314f6)))) (q (q (q (w 0x15942e440178b1a 0x90e008801b8866 0x10ac25e84870995 0x68414042438486) (w 0xfbc239833f067a 0x130c55484330b92 0x17942fb863d0022 0x199c5488a570736)) (q (w 0x5c311858d079e 0x92606e8658848b 0x7600780150039 0x24bc2e4855d176d) (w 0x4640f58aa90b2a 0xd940a28a3d0516 0x7208cc3250c4a 0x1845a8401d8032))) (q (q (w 0x51641585df0892 0x16440c6805502d5 0x74c2e184d503da 0xcf4187810080ab) (w 0x119404383cc8203 0x5ae24284c6810f 0x5ac25e84bb0021 0x1c40df416b9a36)) (q (w 0x14d40164071831e 0x1234247402d89ae 0x93e2ea88f883d7 0xcea0c1c2170305) (w 0x20fa128c1a5027a 0x3de1c380f70302 0x4f20c0c1fb012d 0x9441a04255834a)))))) (q (q (q (q (q (w 0x35a128c1ff08c6 0x25c3a540d79976 0xec4397409783f6 0x4ac469824884af) (w 0xc9419f81a5039e 0x235c3e081fb0c4a 0x143f18383003a 0x3e2095c35d004a)) (q (w 0x4ae095824984a2 0x71a12ec1d1066d 0x74403e825d0452 0x93c17941c783f6) (w 0x9643048c0511b2 0xcfc0e7868e8453 0x84417386a8849f 0x986304851d10ea))) (q (q (w 0x9f60f583d118a1 0x8a460282e515fd 0x140c13080bd04fa 0xa8401182130712) (w 0x3bc42588d702ae 0x2e43fb82590fe6 0x135c304812b073a 0x8a60b181550ffa)) (q (w 0x25e3e08625012d 0x8a60b180af0452 0x28a43f98127056d 0xa423e817f15fe) (w 0x134412c80cf077e 0x5543fe85470fee 0x2e40b182290fea 0x2bc04b812b073a)))) (q (q (q (w 0x9443a5402982c6 0x1d2a014c1630052 0x1654425830f0b86 0x1f0421c85cb0fe6) (w 0xa40e9812b0132 0xe740058163003a 0x8c4014812b0b4e 0x1cc200ec24d0052)) (q (w 0x1ec056402983a2 0x93c07c407580ea 0x25e126832503f6 0x2f448c82130cd1) (w 0x212c5a380ef0186 0x25c3e087f3015b 0x760b1801d09fe 0x92204bc3ef1761))) (q (q (w 0x12ac5a8401d803a 0x33e13588e2815f 0x107c03283810751 0x8d418b821480cb) (w 0x3e612c817302f2 0x34e06989d7051d 0xc0c18883170d7d 0x99c04e8cec8257)) (q (w 0x206040809a82f3 0xc617782070061 0x4f409f80830679 0xbbc2318031051e) (w 0x20e09e814e8063 0x4ac08483110ba1 0x25204dc0e71712 0x25610185470d9e))))) (q (q (q (q (w 0x1ff201dc5b50075 0x53e0b1812b82aa 0xadc34980210005 0x1fdc11d83d913ea) (w 0x3ec18786c3130e 0x20e442580f912c6 0x1fcc0a7825909ce 0xe0b1801d0ff6)) (q (w 0x76a043c35f010d 0x3243fa40f98d9e 0x23407c80950a8a 0x120c14985d707b2) (w 0x205c25584bd08fe 0x1cbc0de8087090e 0x180c0748c290e96 0x58c3fd87f3029e))) (q (q (w 0x1f04043c465003a 0x212a001c00302c6 0x21c3e081a11716 0x58c3f980030466) (w 0xd9412b4003803a 0xc0b1824d0f82 0x19c0108b30810f 0x2e9466e81ac8043)) (q (w 0x188c255808280cf 0x5ec29e87f7056e 0x743f98087049a 0x1cbc16b806702c6) (w 0xc18b83110d86 0x58c3f980870042 0xfaa033c30f003a 0x2f8c24187f702e2)))) (q (q (q (w 0x15dc34084ab18da 0xc3c033854f0b66 0x1fcc0a7808701de 0x19e0b1801d0ff6) (w 0x153c0bd870f15a1 0xffc024868b0396 0x2fd451483030546 0x199c01080671666)) (q (w 0x3bc00e87fb029e 0x860b187f3010e 0x19e19e84630e95 0x841198003061e) (w 0x1d4c4fa400382c6 0x97c0bd858b0d86 0xa7c42182a307fe 0x8dc0018b3317ea))) (q (q (w 0x21c0778021046a 0x1fcc0a786030cce 0xe00e81630ff6 0x1400185a70065) (w 0x20e19287cc8043 0x21e53184a90339 0x193a04ac25909cd 0x294a064c8d903ea)) (q (w 0x4440c440fb85ca 0x5ec3f980ef17c6 0x8400e87f70f82 0x17140d481448223) (w 0x1fcc24383831532 0x441ec84330232 0xc94232839d16ea 0x169c3fb81110016)))))))) (q (q (q (q (q (q (w 0x5544ca801d0006 0x90c09e41118042 0x1f04077832b00ce 0xf3c2c681550ffa) (w 0x2adc0dc87f50fe6 0x9340018111045a 0x234a00ec01d0042 0x17e400d8911032e)) (q (w 0x2b9c00884ab0bea 0x741928b751522 0x163455b83cf0fe6 0x84001824d0222) (w 0x3c00a80768037 0x140c13e400f8032 0x7a40af811a802b 0x301443c401980f6))) (q (q (w 0x56408d401d98a2 0x257469f88788043 0x1ee0f284f480cf 0x44621684350021) (w 0x452060c2e70181 0x341404482f119da 0x602006c0d5001a 0x7ec4654089801e)) (q (w 0x69424940d5801e 0xb5208ac00f12d6 0xb9c35f40138026 0x3c469411985ca) (w 0x556007893a829f 0x2aa20afc00f142d 0x3c55b417f801e 0x62600784928303)))) (q (q (q (w 0xb820cbc00f047d 0x3c110419d801e 0x176007805c834b 0x1420d4c00f0615) (w 0x3c0964051801e 0x6e600781b8825b 0x162065c00f0195 0x3c02a4059801e)) (q (w 0x6f6007824e80ab 0x1a3a0e3c00f038d 0x3c05041cb801e 0x76e00785c28143) (w 0x13a083c00f020d 0x3c1d8404f801e 0x3e007822283eb 0x6fa010c1e90041))) (q (q (w 0x4540de420783a2 0x3ae075838c822b 0x145c0ea859d00b1 0x794313819117fe) (w 0x12dc035405989aa 0x261400c835880d7 0x15645ff8323039e 0x189c0c881ef09aa)) (q (w 0x7564e7838e8033 0x29cc26483e90225 0x7ec03a81068227 0x1d6333814304da) (w 0x1ee26a861d00f5 0x76a02ec15900b9 0x157c0c4410799ea 0x50e29081070b9a))))) (q (q (q (q (w 0x56603683850d5d 0x29e0e7818d014d 0x4f609e832f1285 0xf52096c5a10259) (w 0x20520e7ca0904e6 0x142210ac7f101b6 0xc945ba4221842e 0x8a6024802e8447)) (q (w 0x200c3e180591001 0x1845078284845b 0x2434368857f0c62 0x48c09286750ce6) (w 0x49646f81238c12 0x1b7434982290355 0x3ec46c86c304e6 0x125458e42298c12))) (q (q (w 0x18d440d4231846a 0x43e0878756847f 0x2464109810503f1 0x7e6077884b017a) (w 0x107c54c4213968e 0xb7c10e424386fa 0xee43fc837f0892 0x3bc425815710a6)) (q (w 0x1124211421d8706 0x2022124c4a71336 0x12c44e640e181c2 0x1cc40dd825d049b) (w 0x233c17182e51722 0x8b40fd8a430a8e 0x18ac16f8455073a 0x8b64058b8d0f86)))) (q (q (q (w 0x1b2411c83d301ad 0x31c0ee8211004e 0x9e31582df0c12 0xb940dd824d066d) (w 0x1fd452288cf05c6 0x1cbc0fd805903a2 0x83401387f70f82 0x8b45c68643073a)) (q (w 0x9e070862b05be 0x1f3c02080e7094d 0x1ffc0ee881500b2 0x8b41ce8027103a) (w 0x9c40f5402781c2 0xbc02484a50356 0x1b6c376868d0de6 0x1b430486bf0d86))) (q (q (w 0x4841684041817a 0xb9412d86d1062a 0x10411440d78c56 0x1b4304820505be) (w 0x16b454c4041817a 0x1044938c870092 0x1941e184b110c6 0x35c35f86c50d1a)) (q (w 0x48c2538109017a 0x8c416f8205024a 0x283a020c6090c56 0x39435f83e50f3e) (w 0x1b4020880a8093 0x982013c0e1004e 0xc5c0b8805f005a 0x2acc2538109027e)))))) (q (q (q (q (w 0x96407388751712 0x202a016c4ff073a 0x9e01380e103c6 0x2acc0cc82e71555) (w 0x1f0c12c851d1712 0x1824108880303ce 0x57c0b880ce8083 0x82c11a81db1262)) (q (w 0x39c39883250092 0x4243a680dd01c6 0x844020806d0182 0xe644d540418c12) (w 0xe6c0e8803d03b6 0x1cc418b81711806 0x9645c48ab3170e 0x200c1ce81e70f86))) (q (q (w 0x12604a809a807b 0x44404680130101 0x8ec1cd808f0e62 0x2ec1ce832508ca) (w 0xf403680490f86 0x10406180bd0e9a 0x4e013880301c2 0x1d32014c0290059)) (q (w 0xa43e186250112 0x53c096402981c2 0x13241258241097a 0x11941928111067a) (w 0xb8c39881550342 0x38401480c101fa 0x4c27f80270c12 0xd4316821e8053)))) (q (q (q (w 0x116c16f8c051a0e 0xc4408c86bf1166 0x3dc5c4868d062e 0x222016c60904b2) (w 0xb43e180358c4a 0xb600180e108aa 0x341b88c3102d1 0x119408884c90572)) (q (w 0x20043e187310c3a 0x1b40e18c970092 0x2f43a680e1005a 0x13fc01480bb0186) (w 0xe7401380030026 0x4340458828801b 0x20a2009c00d073a 0x20a2013c09f0362))) (q (w 0x4c49a8079000e 0x7ec1034013801a 0x1f3c39d805f0322 0x22c084801f103a) (w 0x2d1c002839d01d2 0x298d3a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17114726612),(2,712789),(3,16980287575),(4,26297235908875982630600708),(5,12281839688),(6,1080926038747848757),(7,4990047223805073543605530114949160),(8,14631420108),(9,9372026921532325961781),(10,19276098106211763002704746421854552103),(11,140203907670056),(12,628946084029577254280986288168),(13,2089172),(14,2535524055053850417731060686536750),(15,139649050722388),(16,69218419592814251562041384),(17,522446697188737029),(18,1736790),(19,9371504492428934062135),(20,76770958969104606599487508),(23,97926681115942210632744964),(24,631418637606464914469662654505),(25,17113677910),(26,1148549858657017896),(27,972894631594532916),(28,127008962437172),(29,20937876514619975096159613612529623048),(31,77072821421555200957923350),(33,4764893191),(35,140200014905384),(37,117108525670452),(38,7516897320),(39,574460400068223070638363279400),(40,4868352778273602443953339610202164),(41,7516897333),(42,72846304058977740171485224),(43,140200014569524),(44,76775645023141754605854760),(45,7969930299079092658311),(46,42374091845585001948285095554854461480),(48,522446697188892677),(51,314467903286734919235539517484),(53,982962778350892347086330044457),(55,118478530806414892184436742),(56,55617340003327623834951720),(57,70126220870269782511984775),(58,77077544423125891940786216),(59,9798992004),(60,17047388286),(61,8707903660213207859240),(62,110510650499112),(63,207990551248641166323510034440),(65,1148556456263385142),(66,8781695141206379520040),(67,77077913371533558714646569),(69,900789752046477365),(72,139103723774005),(73,977386134714105909),(75,1135039063399112893),(76,132506789158952),(78,12013690932),(79,2072631),(80,515038673682667474938051493928),(81,14631444681),(82,572025879065714767),(83,9408879913571143761960),(84,8523849751),(85,117110270566452),(86,459414994439020584),(87,67400935249304897844748292),(88,490925348289355796),(89,972894630654926900),(90,572025879736991852),(91,1031427681042202664),(92,16107044936),(95,959370085729984564),(98,851271047671849061),(100,563017031415988269),(101,1148550411634647223),(102,9002853371271070253108),(104,117107988783156),(105,9002857882567278895156),(106,132503433355304),(108,117107988668468),(109,132506520821961),(111,140203907571857),(112,1015894),(113,1490967),(117,98530627489893313900109847),(120,522473086676082733),(121,1787980734951661572),(122,2843677168284294924071948900827880927516606485),(124,2535603292889062655203629639237703),(125,563013731270221877),(127,138546787024936),(128,73751411764987792510582805),(130,1764750396223819852622602906550290),(131,72846340961477484891996317),(133,68723436593188),(134,139095066730549),(135,14295466108),(136,14631444625),(137,9408839393820894748820),(138,101167351963688),(139,8523224524999086497832),(140,1783494176009527342),(141,8560118009300698333224),(143,572025875709927444),(148,116556756058167),(149,14228095060),(151,4686035973815725793288),(152,623995533130310267332200112324),(153,125908377288905),(154,2072759),(155,7859159749997756579892),(156,2069021205924277774537687931355140),(157,594281345004146896826260308020),(158,9408699766836061962385),(160,959367886706810932),(161,72846304058982137748390045),(162,2353014558084653403249678712479785),(164,311998672964313385240023867446),(165,56630687752233),(166,572009384579162156),(168,10773348923201055662084),(169,901258131811768876678404022313),(171,463925193283657781),(172,2069021203204821928252823555948548),(173,90718635196456),(174,125905154768936),(175,12483698833),(176,9002839860471583375411),(177,1736789),(178,17114734799),(179,125905155432500),(180,604184865318429929678664278057),(181,17114505417),(182,1026915284114505769),(183,8449437548705657290792),(187,4612235519709502054470),(188,122607560253492),(190,455617247499303317252587839561),(191,16174760113),(192,140203907670193),(193,33549831559837081724575750),(194,572025878931587117),(195,38388006967750691788636218),(196,12819292332),(197,76170812957718852141654057),(198,127005338427432),(199,100616522227752),(200,127005875298344),(201,8523726903),(202,936861435589394541),(203,16174735412),(205,69822255308792517060386856),(206,125906900672564),(207,65289853135177458309832745),(208,101717039816745),(209,563005483926495240),(210,12819341489),(211,85),(212,623994626140793147029099847837),(215,454903698095988777),(217,4949435350482684517174025510264902),(218,8560118003803140194344),(219,3800484190580187258921),(220,1148550411634647240),(222,104465953955880),(223,6789194543930004275240),(224,8560118009300832780328),(225,1080992019110232105),(226,117111478526085),(227,70125113984550668424323112),(228,563017030543646797),(229,104465954095261),(230,16980033590),(231,4612172462718655569941),(232,11879456808),(233,16174686248),(234,98531217785703672605646884),(235,132506789388328),(237,104465417224349),(239,4686035995257410584622),(240,43985364615209),(242,128108608659496),(243,1148549861878456360),(244,128108474212392),(246,132506789404712),(247,128108608430120),(249,138550814146612),(250,140200081760308),(251,69825095983126),(252,3210062261838386888725),(253,12416639016),(255,12415565864),(257,4612194980714175127593),(258,37783433390990831190089736),(260,101717106917416),(263,3800421132488084480022),(264,563013729055580180),(265,3763527644340195598376),(266,9372031474061093404744),(268,8560320698773867495464),(270,37783101291036415342600245),(272,499956190064197679),(273,140203907473591),(274,314470623701856936328474230857),(275,309515537891753686194819579908),(276,93547249854324932695719897700263682508894799583576068),(277,1787985682753986569),(279,314474552710833739215743172652),(280,4686022496002326732808),(285,1148549861878628542),(286,4612077871730834972713),(287,15436054630),(289,508954591950872617),(290,9408924972109956366518),(291,4686036006804833083445),(292,17115838902118114186581374878530052118),(297,9002839868169239298100),(298,140200551784488),(305,178676478173188),(306,12282388532),(307,12550823988),(308,9002857885867223187508),(311,1040441473407451189),(314,32988905898004),(315,391847804814934023),(321,101715899752500),(324,846777896022474804),(328,572025877454987272),(332,6308945990),(333,4058747614811174461495),(338,563017031415865413),(349,16443416628),(367,563017031214342189),(372,391853303446970375),(374,1819484489450373164),(375,16443547700),(379,855785096552194183),(400,68916630976875148755574836),(404,139104327958615),(405,4612140912229879193622),(412,73752444949309454269071473),(424,255033179546553311831286497284),(427,69827377741871),(429,34155881069802362142638084),(430,15436775526),(434,12416639028),(443,33854018585800178959499308),(461,140203236384958),(466,572025877320769606),(469,12684591156),(476,67625804152854),(481,224306412503116),(483,65289853238766847614820412),(487,140203907670235),(502,959370087072161844),(522,37782141925220649498222633),(529,30226466282644251840389124),(542,140203840438417),(545,563017027187785773),(561,12684861492),(562,17114554551),(566,118761551593620),(570,6308945939),(572,14228570166),(574,68726724976693),(589,9002857885867223064628),(591,86321998757940),(595,40135731363845),(599,563012082606710829),(621,55617339782623201728381015),(627,562979093835259945),(628,3800470679781305139209),(629,8449568153646620778548),(630,1135007170179334231),(672,14647106647829904506884),(677,2353039319001465177594693394219044),(680,104465954103441),(697,1135039063399170220),(708,2555860942179922658159066190561298),(711,2576175538829058685301822352474158),(721,563013731471810620),(738,56630687965263),(759,1112516666678870180),(768,33539064520726),(777,216057591799814),(799,69827377619015),(812,77078245480411603684343830),(813,463918595274473513),(818,224855966539780),(827,56629546967087),(832,140203706269886),(835,213856219611140),(836,8523276326),(841,222652312633348),(844,2656511300495478931460),(846,47833655091220),(860,125908779966665),(861,216057927548972),(863,217707194990636),(865,222105241501740),(866,224854020571180),(871,62129655373895),(872,8523595835),(874,463901001410486280),(878,3318085),(880,1144052852139417655),(883,3318087),(885,222657145061452),(887,217709342736460),(888,224307217989731),(890,8523276338),(937,4612235521361185718349),(949,16174981321),(953,572013783632502857),(959,68725651431484),(969,7047475985855619457078),(990,4685981958111545188425),(1001,33854018585804027250196524),(1005,4612194980714644938793),(1039,255033179546553315131432206357),(1040,47831507435527),(1048,69827377741879),(1056,463922444504735766),(1057,67624126308374),(1059,51682885394454),(1061,47832917008437),(1065,47834259308599),(1078,69827377872958),(1082,30240126828564),(1083,314470623664994976676645617668),(1084,3320765255823988736044),(1086,1103486374659940518),(1093,122601385639958),(1105,572008835561537558),(1124,69827377856604),(1134,9408924972111030239432),(1141,4612194980714175078420),(1160,4827785482278566801817606686490711),(1162,14647093138680357363716),(1171,454903698095939622),(1178,69825901289545),(1179,495452589698629654),(1182,3732416503301393357200823033716806),(1183,572024230469492830),(1187,110621398517234025747955790),(1189,572013783363805225),(1191,105015373389846),(1198,38387490413869084560539692),(1199,15089900570890291265540),(1201,47832715681845),(1207,16174948438),(1210,9076870067985173766183),(1213,563012082606833700),(1214,139654889177183),(1224,69827377684542),(1227,252555787978608090124245843972),(1228,1080973869248733255),(1229,463918595878494230),(1235,9408911461310067622054),(1243,122408425127858525367083029),(1258,69827377856572),(1267,7969930299079092404295),(1277,391851654649405462),(1278,454896551270432809),(1280,2535588435190001627069233005953094),(1284,563009333827960868),(1289,14295834769),(1292,16912449621),(1293,4161200178),(1296,16913170556),(1300,4161200147),(1312,563012082607079492),(1313,572025879736918076),(1318,56630687899667),(1322,69827176046639),(1323,1148555360108077246),(1325,4280131069388460826629),(1340,463918595274367017),(1352,1148550411634589886),(1356,43985364631593),(1368,139649856028784),(1369,3691397158),(1370,56628540252201),(1372,495452590436966473),(1373,33853944789827131569438764),(1389,132503769120913),(1396,923341288241266833),(1397,279801652587471652243129090089),(1399,1031441426750709908),(1401,463924644064911433),(1402,563005485335814217),(1413,950363987329343654),(1428,418877101442629640),(1430,274751466596843564),(1431,14610226678178284904519),(1432,47832446959624),(1436,27203708975712865108738092),(1439,563013732343971891),(1442,122060086575305),(1443,3763527634444456624148),(1448,28413077566733106960474116),(1451,1031444175731146949),(1456,131404458352765),(1458,1148550411030347951),(1460,16175054993),(1463,1148555360108077278),(1464,391853303446970388),(1466,140203907473598),(1478,8523276341),(1480,572024230469533743),(1481,562982942461566996),(1486,572025879736934462),(1488,125908377215124),(1529,423386197889835030),(1532,2535603286540910613948541442342918),(1538,563000534513369133),(1542,8523538487),(1555,8523726935),(1556,745559),(1558,30830486416546749686530052),(1559,38386900045993434027507756),(1576,418884249006489676),(1579,572024230469533775),(1580,35062833720445117183467541),(1583,8523538514),(1598,69826572509271),(1599,40135395975204),(1600,1704031),(1601,114357733138494),(1603,454892702644117512),(1625,2048746225472978488259036617703428),(1636,113263121064079),(1652,9408884439714383716527),(1668,1040457422299799716),(1688,9003056068993060733037),(1691,508963389520404559),(1698,1148474535667376183),(1699,224853684822022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753376 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x266c08485db09d1 0xa4016c21d01d2 0x1322014c00d0026 0x32cc20e8421015e) (w 0x1bbc2a083a6807b 0x182410280418846 0xe740454049800a 0xdf420f83a880cb)) (q (w 0x20600281a318a2 0x17c0df81d10e75 0x151c0e78c290102 0x64402c81fb102a) (w 0x7c1ce82130f9e 0x166032881d000a 0x18bc210854d0075 0x1b400280490082))) (q (q (w 0x30c614803b8486 0x19402c8081817a 0x19600680290026 0x282443c848b06b5) (w 0x22611381a305ca 0x51c2a381af095e 0x1b412180650fb6 0x4c05e80c300b2)) (q (w 0x12202cc029001a 0xee425a85db09d2 0xe0c07482991336 0x73a024c21d1852) (w 0x151c69b8af51402 0xe0c002860909a2 0x23e131802e80cb 0x4c02c80650091)))) (q (q (q (w 0x3401480c3017a 0xa60f387cc8027 0x4c0018007168e 0x3434e800d047e) (w 0x351401a87cc8093 0xc003810f00b3 0x3400980490d3a 0x1c10980288093)) (q (w 0x72a014c23f0006 0x212c0d0830f0aa2 0x30a40204095852a 0x254041823b07b2) (w 0x43c05e80c3000a 0xa439c824300da 0xc003823f0092 0x4e204dc00d0026))) (q (q (w 0x51c01e80950892 0x1b412187390136 0x2f406180070052 0xc0068049021e) (w 0x1c02c40298026 0x32040a2403d8006 0x90c54c841d0842 0x43c0148383007a)) (q (w 0x3400980030c12 0x1d140f387508007 0x182459f82788053 0xa61098028807b) (w 0xa410980350e51 0x29c66489a68053 0xe6c0ed818d0b36 0x1f1c3a2843d0126))))) (q (q (q (q (w 0xa40e880470426 0xa60068013073a 0x11fc2f086650de1 0xec31684490b46) (w 0x31fc643827304e2 0x2f4061806d0c12 0x11e040869c8077 0x1f6c0a385470111)) (q (w 0xec11b8235008e 0x90c34e80c3017a 0x4c333802900da 0x3142009c003001a) (w 0x168c3bf857b02ee 0x21044cd89370772 0xa61c180050c12 0x7201dc103011d))) (q (q (w 0x15ec2be817705ca 0xee401485df0892 0xe0c002899b126e 0x30c032803a803b) (w 0xe0c002801d005a 0xe0098003001a 0x3604f81350f95 0x209a009c0a90211)) (q (w 0x1f2c0f381fb022e 0x7e440c8b47003b 0xc4038819003a 0x3ec3868152803b) (w 0x2dc417484151a8e 0x5d45fc40298c12 0x31fc0d6827304e2 0x1b41ab8a550966)))) (q (q (q (w 0x1c2a016c62b017a 0x11f40a983e7136e 0x1ac35f40478c12 0xa40368229008e) (w 0xb431580bd0186 0x42c6178876808f 0x11c0a382270346 0x30c036802d025e)) (q (w 0xdf414c402d817a 0x44c61484ab16a2 0x209c192823b07b2 0x1a7405d80c3005a) (w 0x1f2c00287fb1032 0x7419488250052 0x201a00ec003100e 0x19dc436402d8006))) (q (q (w 0xe9408f895d10f2 0x8441c180a50ee6 0xd43aa40478c12 0x8ba024cd450f96) (w 0x1042ef80fb180a 0x30c115895f18a2 0xe9402386ef0786 0xe0c30480a50ee6)) (q (w 0x1244134047949a 0xca40028825008e 0xb600e8003005a 0x201a006c0030019) (w 0x126036810901d2 0x17141ed803b0491 0x196c0238a990292 0x30c4038999156a)))))) (q (q (q (q (q (w 0x20941ce8049018e 0xc00e802d001a 0x36019880a8007 0x1d5a00ec1a90679) (w 0x434276802d81aa 0x20a2019c0e10006 0x43411f8033002e 0x21da019c00301c2)) (q (w 0x3a44be8047894e 0x43400186670b4e 0x5c4488404981c2 0x12ac2fa85f9124e) (w 0x32c5488a571026 0xa54414858d0106 0x212c187824480b3 0x20a402c8a210f9a))) (q (q (w 0x384086823f0092 0x14a019c0030066 0x41a024c0030b4e 0x11a029c5cb16c2) (w 0x169c02480e9096e 0x169c00640478006 0xcfa02cc0470006 0x212c1878055003a)) (q (w 0x7b40e980d50f9e 0x190c1ce881d0eb2 0x120c18b8104803b 0x9644258ab308ea) (w 0x3545b487c70956 0x16407487510e6a 0xc00e80170006 0x5e02c80470066)))) (q (q (q (w 0x3cc14c83d9165d 0x2da40b284ab0022 0x30a440e873501be 0xa640a38158803b) (w 0x2da40a184ab102a 0x2ac439d87cf087e 0x129c2d387590052 0x1b40748109017a)) (q (w 0x91418087928053 0x6843a2872915b6 0xdf402040558036 0xf6414c884713fa) (w 0xcf400884ab05c6 0x6041928b750d02 0x2f42538c29000a 0x163403680e90212))) (q (q (w 0xa411e8055079e 0xc07484a7003a 0x16400b80470066 0x7601687cc802f) (w 0x72014c259103d 0x1f3200ec12b000e 0x18c017402d839a 0x1a9435686870dba)) (q (w 0x266c0228182805f 0x17742ef8ab90a12 0xe0c304815104f6 0x746a280268067) (w 0x7c41a8401d800a 0x3bc43a8b93094e 0x9e3048211149a 0x177455c81830a11))))) (q (q (q (q (w 0xac13a827b05ce 0xe0c0008069074e 0xf2000c6090422 0xbc01982e70162) (w 0x84401381490002 0x293400283830c12 0x649a85a7003a 0x19dc2248af30b11)) (q (w 0x55c4298841126e 0x29341c180ef1096 0x10141108588803b 0x266c49b85db0892) (w 0x9e52683831082 0x3b401d861300dd 0x4061801d004e 0x141c185a7126a))) (q (q (w 0x600b80030092 0x196c1ed85a70449 0x761c18a990b8a 0x169c00e80e9004d) (w 0xc00b80010092 0xe6c11180868003 0x2c3e1400391ba 0x7ec4be819a802f)) (q (w 0x8fc3338c0d005a 0x9e05680e0803b 0x1354674805d1a11 0x7ec03a8b0b10fa) (w 0x9c01680830322 0x7441481ef1442 0x434000823f04de 0x244070401d81c2)))) (q (q (q (w 0x1846164027847e 0xa6423a88470afe 0x20844be80e9184e 0xb400586670c12) (w 0x4404801d171a 0x176c2a5402b804e 0x51c451821b0afe 0x3a46138c5f0da2)) (q (w 0x2e844be88131852 0xb4005802b0176 0x9bc00e8609171a 0x20245108001047e) (w 0x9ba00ec667004e 0x2884000823f02d6 0x76013801d1052 0x4aa013c01b00f1))) (q (q (w 0x1e0708005000e 0x20243b58c7d0171 0x400e87fd0fde 0x760038a19000e) (w 0x43f7816b0035 0x76003801d1052 0x8a00dc01b0ffd 0x62015c609108e)) (q (w 0x663e1880103f6 0x11e2016c00b0f7d 0xd43a4402f8016 0x1d22019c7f10f7e) (w 0xd63df81fb022a 0xce200cc0191005 0x64431385170bce 0x1d343e181ef010a))))))) (q (q (q (q (q (q (w 0x15dc3f984851006 0x199c00c8547016a 0x840c4403b8b4e 0x7a40e8807d038e) (w 0x7ec3a8880d0e6a 0x91c2d380188043 0x745c680350076 0x1d1200cc0010cce)) (q (w 0x2c0e987c700a6 0x2e343f280990872 0x7400080190172 0xb7c0a6893e8033) (w 0x18242bc8b9d0ea6 0x2e3400b40358c56 0x740008019006a 0x660b5880a802f))) (q (q (w 0x69c00087e50036 0x2bbc3e24017802e 0x66c010403b88f2 0x2904045803b03f6) (w 0x10c15289470176 0x1c5c34988790716 0x110c36286c30c7e 0xc5418e82990056)) (q (w 0x177c22085db0896 0x317c4c884b7181a 0x30a407486090c56 0xee0b587ce8043) (w 0x11b41e3834b18b1 0x20542a386090176 0x5ac05d84851742 0x7c21d80a0807b)))) (q (q (q (w 0x17c0b5873b0eb2 0xf40fd801b0212 0x169c019801b0076 0xce010800501d2) (w 0x2d1a01ec0e904ed 0x11d434c4041932e 0x52021cb31024e 0x153c60283b90d9e)) (q (w 0x10c05e835105be 0xf40208157000a 0x258c5598023062e 0x182401982591096) (w 0x2c01d401581d2 0xbe016802f0067 0x76c2eb888b16c9 0x1d2401481d30886))) (q (q (w 0xc3c12c876b0fe2 0x10c063801b1096 0x8c18b803d0082 0x96442589631566) (w 0x8400a80b9005e 0x4304801701d2 0x148c0b44015803a 0x200c1b5861d09aa)) (q (w 0x2e40cf80351002 0x12143a6876b038a 0x1f9400a801d0002 0x275200bc0250002) (w 0x251c0c381d504e6 0x1a4c38b838b1042 0x1b0c362863f0dce 0xc5418e829909ce))))) (q (q (q (q (w 0x309c01588470896 0x317c4c884b71852 0x74000862b01d2 0x9a00bc017002a) (w 0x400b87e50032 0x30c1f089148043 0x23ac4bd8119039e 0x1f6c0a382030a8e)) (q (w 0x3a419580328047 0x1cca014c0050036 0x36c05c402b9426 0xa4002801b0056) (w 0x3a4195802c8053 0x5400b80210052 0xb2015c001003a 0x1f9c00187e9156a))) (q (q (w 0xa43f887ed0056 0x8400a801d0002 0x5ac40a4029802e 0xb60b587588057) (w 0x110423f84ab1689 0xac35c80a30266 0x6c242819f01d2 0x8400a801d000a)) (q (w 0x3e2015c029002e 0x175c1ec808d032a 0xa6423f801116ae 0x44426484ab097a) (w 0x1cb404a87bf08ca 0x1f9c0748c290e92 0xa401587f10046 0x7400080050036)))) (q (q (q (w 0x18240108017002a 0x148c09880508003 0x1354177836b090a 0x6e437040118002) (w 0x3fc06d87ef0316 0x20240f983650f9a 0x4411f40158002 0x7cc1b287cd1296)) (q (w 0x440480ff002a 0x760bd803e802f 0x7cc1b287cd01de 0x86000882901fe) (w 0x2bbc039844f00ed 0xa0c0b381310e72 0x8fc26a8d090a46 0xbbc1b580170042))) (q (q (w 0x4404801503e6 0x7cc1b284ec802f 0x4f411d40218002 0x43c1d5802395d2) (w 0x1ce401088290002 0x1fbc0c58b710176 0xd943e68015002e 0x440480ff03e6)) (q (w 0x17bc0074015800e 0x9940ae836b03d2 0x3e00080b70412 0x1ae424280a300a1) (w 0x5e000836b03d2 0x13e2010c63f0365 0xbbc0f2807b012e 0x40ae80150c86)))))) (q (q (q (q (q (w 0x27ec4ba82a28053 0x12c23180228057 0xbb2011c00103ea 0xbe151829f02e6) (w 0xbc18883170d89 0x94a017c3c30dd6 0x502019c09d01a2 0x43a8803583fe)) (q (w 0xd600080348077 0x2cc415080bb02c1 0x46c0e0805f02e2 0x57417781d703a6) (w 0xf600081ff01de 0x13401e80350ea9 0x1d3201ec00102ba 0xfe000815d006a))) (q (q (w 0x322020c0350e91 0x11242bd8b3918a2 0xa6c1dc81770cee 0x180c1c1820f1336) (w 0x7f40ff804e8087 0x2fc2b9813b03b2 0x1ec014821907de 0x5432184d503ca)) (q (w 0xa600085a702ba 0xa422a80430075 0x5c01f80ef0082 0x57400a803d0b4e) (w 0x401940178002 0xc6c4b78c828053 0xce403800d002a 0x1aec15086e301d5)))) (q (q (q (w 0x141c2a7863f0bba 0xc4c18c80b50a16 0x200c0bd8b9d0af2 0x1f9201dc0150066) (w 0x1f9200cc03b0032 0xcc2d386430022 0x6600b8019002a 0x1fc12f84b115d5)) (q (w 0x286c41880131452 0x431582310636 0x18ac102829108aa 0x6400a806d0c06) (w 0xcf2009c0170066 0x7d40258463027a 0x8cc3a6803b8002 0x202c03688030daa))) (q (q (w 0x5c00c87310026 0x64011874c8033 0x169c009880b0e62 0xa9459440138066) (w 0xce0ef801998a2 0x2aec1ef82a503c1 0x18ac30188c90192 0xfe6068012807b)) (q (w 0x8540dc801d0fd1 0x3bc26b80b901b6 0x2da40bc849e803b 0x2ec3a880310e6a) (w 0x10640e80011032 0x334231817f0201 0xbbc001801f0eb2 0x3d2021c0010176))))) (q (q (q (q (w 0x209c3aa8031129e 0xe7422a82ef0086 0x29e45b880410176 0x5c00080ef003a) (w 0x207200ec03f0026 0x1cb2020c7e902d6 0x443f887490046 0x54321814b0082)) (q (w 0x7401f80130b4e 0x99c0af4011802e 0xba011c03b0062 0x180c10280190192) (w 0x210c093847e805f 0x1154614802f0bae 0x3bc00a806d0486 0x5c009801d0022))) (q (q (w 0x4e00081f48023 0x5e000804b1741 0xd200ec0110f85 0x443a2800102ba) (w 0x180c00c803c805f 0x84614862b00da 0x5422a82ef09ae 0x169c00b87bf0096)) (q (w 0xe0c32c40198002 0x1f1c07185f30bf2 0x643e780030062 0x400b87bf0096) (w 0x264461480328007 0x1b422a862b0462 0xbc00187cb0486 0x180c00e80170f7e)))) (q (q (q (w 0xe0008011002a 0x1ca400180230f9d 0x4402580170f7e 0x34c2001c001005e) (w 0x70c1a580b5099e 0x13fc32d85790f7a 0x5e000839d05de 0xe00880030e89)) (q (w 0x7040da81a505ed 0x46000818f0412 0x8240b7804b0e99 0x69415840198002) (w 0x1d6438f862500e2 0x824132875102fa 0x643aa8001031e 0x3c0b7804b0e92))) (q (q (w 0x75c00a8039031e 0xbbc01480770022 0x2dc132820909d6 0x2aa007c00102ba) (w 0x6600180118002 0x169c005401d8e9a 0x1d644f3893c8043 0x1dc02b805b05ee)) (q (w 0xd9405980a309d6 0xdac24286b9033a 0xe400a87490ea2 0x8405c800104ca) (w 0x6600e80030032 0x4400081970ea9 0xd9400987588043 0xe43a8871f002e)))))))) (q (q (q (q (q (q (w 0x4401080010b4e 0x3c00a801d0032 0x401b40038006 0x560008252801f) (w 0xd9200bc00104d1 0x414440198002 0x86000804a803b 0x362011c00101a1)) (q (w 0x415d40298002 0xc60008264805f 0x126a019c0010641 0x40cb40378002) (w 0xf60008b2c8077 0x15a01fc00107d9 0x401c40418002 0x10e00081f28073))) (q (q (w 0x7fa022c00108c5 0x40ad40478002 0x12e00081368093 0x5a000c00101a5) (w 0xc0944017808a 0xd02026c00302c6 0x13e02281bd04aa 0x134028c003004d)) (q (w 0x92026c00308f2 0x210400540538006 0xd7425b80e909b6 0xc02680190072) (w 0x1da001c05100a6 0x2e017803f006e 0x8e011802900ed 0x1dc01480490039)))) (q (q (q (w 0xbc0108016803b 0x7601f801c802f 0x163c15280f10079 0x303400188008053) (w 0xdc01d87c4806f 0x21e201bc0031022 0x97c0c287d30392 0x12e425882170bba)) (q (w 0x64c41886890dea 0xe6070862b006e 0x201c01c803b0f85 0xf600380428073) (w 0x12dc61486d100cd 0x72405281850072 0xe401b862b09a2 0x1b441ab8376807f))) (q (q (w 0xe425b8c270532 0x10c2ed81848087 0xdc01c803f18be 0xfe2ff8032806f) (w 0xf4003801909d9 0x5b201cc039000f 0x474000804b0402 0x60018021005e)) (q (w 0x5a01bc0370071 0x5e0018045007e 0x7400b81ef0109 0x12140194017808e) (w 0x42ff800f003b 0x200c3a68017001f 0x2d417185770af2 0x20042a3802513aa))))) (q (q (q (q (w 0x9600180e1006e 0x30343e24007800e 0xa2019c003004a 0x2e4462b8603000a) (w 0x9400385470c56 0x7dc3008029806e 0xdc2a389d501de 0x1f1a01cc025000e)) (q (w 0xe423c8745002e 0xb8c05a85770af2 0xdc019854713aa 0xe40194017800e) (w 0x17fc00e846e8073 0xbc3a280210002 0x290c171803908f2 0x1c01b80170066))) (q (q (w 0x443a740018006 0x9400287f5002f 0xa2000c0030002 0x290c25b8c290da2) (w 0x9400380370002 0xc022800e8003 0x7c01a8758800b 0x9a003c0010036)) (q (w 0x1e000800708aa 0x2032007c047009e 0x7600187c51a8a 0x3c02380130e3d) (w 0x1dac4134007800e 0x3e0b580010fe2 0x1c00780050e91 0xaa007c0010036)))) (q (q (q (w 0x2dbc34085f5061e 0x2fcc255858d0c46 0x400287588027 0x7e00087ff000e) (w 0x1c3a281b70ea1 0x76003801d000a 0xc3c00980050e89 0x7400380e3048a)) (q (w 0x7c00d8001001a 0x3601d8001001e 0x343fd80050ea9 0xc00b400d800e) (w 0x2c0628014801f 0x443ac80410046 0x4018802f0032 0xd6c09380088017))) (q (q (w 0x14087400994b6 0x4600080070036 0x1c00d80050e99 0xb43a440138002) (w 0x1c000801b000a 0x1c002874e802b 0x245b840038006 0x143a280ef05d2)) (q (w 0x5400d80030a8e 0x4c0088603001a 0xf2001c0070002 0x2c00740058032) (w 0x6c0018005001a 0x9a001c4550002 0x30002 0x0)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h16 h28 h33 h44 h52 h53 h59 h60 h64 h76 h96 h107 h110 h112 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u80 := (R u16 Z777 16)
  have u14 := (R u16 (R u15 (R u12 Z778 12) 15) 16)
  have u8 := (R u16 (R u15 (R u12 Z782 12) 15) 16)
  have u32 := (R u16 (R u15 (R u12 Z783 12) 15) 16)
  have u48 := (R u16 (R u15 (R u12 Z784 12) 15) 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753376 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4125 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1108 85),(R u37 Z1970 37),(R u121 Z2945 121)⟩,⟨(R Z191 u76 76),Z1326,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3261 u128 128)⟩,⟨(R u16 (R u12 Z566 12) 16),(R u96 Z1540 96),Z2610,Z3749⟩,⟨Z956,Z1772,Z2815,Z4008⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4159,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1157 85),Z2023,(R u121 Z2982 121)⟩,⟨(R Z405 u80 80),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2335,Z3415⟩,⟨(R u16 (R u15 Z728 15) 16),(R u96 Z1583 96),Z2674,(R Z3898 u8 8)⟩,⟨Z989,Z1822,Z2855,Z4030⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1216 96),Z2064,Z3155⟩,⟨Z469,(R u96 Z1431 96),(R u112 Z2466 112),Z3522⟩,⟨Z894,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u101 (R u85 Z2745 85) 101),(R Z3943 u14 14)⟩,⟨Z1037,Z1870,Z2897,Z4054⟩⟩,⟨⟨(R u12 Z149 12),(R u57 Z1251 57),(R (R Z2143 u44 44) u170 170),(R (R Z3208 u110 110) u128 128)⟩,⟨(R u12 Z515 12),Z1496,(R (R Z2563 u52 52) u178 178),Z3642⟩,⟨Z926,(R Z1734 u33 33),Z2793,Z3984⟩,⟨(R u85 Z1068 85),(R u37 Z1910 37),(R (R (R u57 Z2929 57) u59 59) u185 185),Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z4131 u107 107),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1128,(R Z1983 u167 167),(R u60 (R u57 Z2950 57) 60)⟩,⟨Z284,Z1335,Z2276,Z3318⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1544,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3774⟩,⟨Z967,Z1782,(R Z2830 u53 53),Z4014⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4167,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1168 85),Z2043,Z3105⟩,⟨(R Z429 u137 137),Z1384,(R Z2354 u14 14),Z3491⟩,⟨(R u15 Z743 15),Z1592,Z2680,(R Z3902 u8 8)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2862,Z4037⟩⟩,⟨⟨(R u1 Z104 1),Z1221,(R u57 Z2076 57),Z3168⟩,⟨Z479,(R u21 Z1452 21),(R (R u112 (R (R Z2485 u80 80) u110 110) 112) u128 128),Z3546⟩,⟨Z899,(R u101 (R u65 Z1704 65) 101),Z2765,(R Z3949 u14 14)⟩,⟨Z1041,(R u101 Z1891 101),(R Z2909 u128 128),Z4060⟩⟩,⟨⟨(R u12 Z156 12),(R u121 Z1271 121),Z2159,Z3225⟩,⟨(R u15 (R u12 Z519 12) 15),(R (R Z1521 u14 14) u32 32),Z2578,Z3651⟩,⟨Z930,Z1750,Z2797,Z3992⟩,⟨Z1076,(R u101 Z1932 101),(R u121 Z2933 121),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4144,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1133 21),(R u101 Z1988 101),(R u57 Z2954 57)⟩,⟨(R Z296 u69 69),Z1339,(R u37 Z2287 37),Z3323⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1565 15),Z2630,Z3821⟩,⟨Z971,Z1797,Z2839,Z4018⟩⟩,⟨⟨(R u65 Z65 65),Z1180,Z2049,(R u57 Z3117 57)⟩,⟨(R u65 Z443 65),Z1389,(R u15 Z2398 15),Z3498⟩,⟨(R u21 (R u1 Z842 1) 21),(R u96 Z1634 96),Z2689,(R (R Z3908 u8 8) u107 107)⟩,⟨Z1016,Z1848,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4042⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1226 96),(R u121 Z2109 121),(R (R Z3180 u64 64) u190 190)⟩,⟨Z495,(R Z1470 u157 157),(R u57 Z2490 57),Z3602⟩,⟨Z906,Z1725,Z2769,(R Z3954 u14 14)⟩,⟨(R u21 Z1049 21),(R u101 Z1896 101),(R u57 Z2917 57),Z4080⟩⟩,⟨⟨Z173,Z1296,Z2167,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z524 15),(R u96 Z1529 96),Z2586,Z3666⟩,⟨Z936,Z1755,Z2802,Z3996⟩,⟨(R u21 Z1081 21),(R u101 Z1938 101),(R u121 Z2937 121),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4150,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1143 21),(R u101 Z1999 101),(R u121 Z2978 121)⟩,⟨(R Z400 u80 80),Z1353,(R u101 Z2316 101),Z3351⟩,⟨(R (R Z721 u80 80) u110 110),Z1571,Z2643,Z3854⟩,⟨Z981,(R Z1813 u107 107),Z2849,(R Z4024 u107 107)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1203 u8 8) u32 32),(R u112 Z2054 112),(R u121 Z3138 121)⟩,⟨Z455,Z1393,(R u15 Z2402 15),Z3506⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u96 Z1654 96) u128 128),(R Z2698 u124 124),(R Z3916 u8 8)⟩,⟨Z1030,Z1855,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4048⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1239 57),Z2135,(R (R Z3184 u64 64) u190 190)⟩,⟨Z505,(R u85 Z1487 85),Z2547,Z3633⟩,⟨Z922,Z1729,(R Z2777 u53 53),(R Z3960 u14 14)⟩,⟨(R u85 Z1062 85),Z1905,(R u57 Z2925 57),Z4090⟩⟩,⟨⟨Z180,(R (R Z1311 u28 28) u154 154),Z2183,Z3257⟩,⟨(R u15 Z530 15),Z1536,Z2591,Z3690⟩,⟨Z944,Z1761,Z2811,Z4002⟩,⟨(R u85 Z1103 85),(R u37 Z1959 37),(R u121 Z2941 121),Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4126 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1109 85),(R u37 Z1971 37),(R u60 (R u57 Z2947 57) 60)⟩,⟨(R Z192 u76 76),Z1328,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3262 u128 128)⟩,⟨(R u12 Z567 12),(R u96 Z1541 96),Z2613,Z3756⟩,⟨Z957,Z1773,Z2823,Z4009⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4161,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1158 85),(R (R Z2033 u8 8) u48 48),(R u121 Z3036 121)⟩,⟨Z406,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2346,Z3417⟩,⟨(R u16 (R u15 Z730 15) 16),(R u96 Z1584 96),Z2676,(R Z3899 u8 8)⟩,⟨Z990,Z1825,Z2856,Z4032⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1217 96),(R u57 Z2067 57),Z3158⟩,⟨(R u12 Z473 12),(R (R Z1444 u76 76) u124 124),(R (R u112 (R Z2482 u110 110) 112) u128 128),Z3524⟩,⟨Z896,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),(R Z3944 u14 14)⟩,⟨Z1038,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2906 u128 128),(R Z4055 u107 107)⟩⟩,⟨⟨(R u12 Z150 12),Z1256,Z2147,(R Z3209 u110 110)⟩,⟨(R u12 Z516 12),Z1500,(R (R Z2565 u52 52) u178 178),Z3644⟩,⟨Z927,(R Z1735 u33 33),Z2794,Z3985⟩,⟨(R u85 Z1069 85),(R u37 Z1911 37),(R u121 Z2930 121),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4132 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,(R u101 Z1985 101),(R u57 Z2951 57)⟩,⟨Z287,Z1336,(R u37 Z2278 37),Z3319⟩,⟨Z618,Z1545,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3816⟩,⟨Z968,Z1785,(R Z2832 u53 53),Z4015⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1169 85),(R u112 Z2045 112),(R u57 Z3106 57)⟩,⟨(R u65 Z434 65),Z1386,Z2382,Z3493⟩,⟨(R (R u15 Z750 15) u143 143),Z1597,Z2683,(R Z3905 u8 8)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2863,Z4038⟩⟩,⟨⟨(R u65 Z115 65),(R u96 Z1222 96),(R u57 Z2080 57),Z3176⟩,⟨(R Z484 u14 14),(R u21 Z1456 21),(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3553⟩,⟨Z901,Z1712,Z2766,(R Z3950 u14 14)⟩,⟨(R u21 Z1044 21),(R u101 Z1892 101),(R Z2910 u128 128),Z4061⟩⟩,⟨⟨Z157,(R u121 Z1274 121),(R Z2164 u110 110),Z3227⟩,⟨(R u12 Z520 12),(R (R Z1523 u14 14) u32 32),Z2579,Z3661⟩,⟨Z931,Z1752,Z2798,Z3993⟩,⟨(R u21 Z1077 21),(R u101 Z1934 101),(R u121 Z2934 121),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4146,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1140 21),(R u101 Z1995 101),(R u57 Z2955 57)⟩,⟨Z300,Z1340,(R u37 Z2290 37),Z3325⟩,⟨(R Z718 u80 80),Z1566,Z2639,Z3823⟩,⟨Z972,Z1798,Z2840,Z4021⟩⟩,⟨⟨(R u65 Z67 65),Z1182,(R u112 Z2051 112),(R u57 Z3118 57)⟩,⟨(R u65 Z446 65),Z1390,Z2399,Z3500⟩,⟨(R u21 (R u1 Z847 1) 21),(R u96 Z1637 96),Z2692,(R Z3910 u8 8)⟩,⟨Z1022,Z1850,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4043⟩⟩,⟨⟨(R u65 Z125 65),(R u96 Z1228 96),(R Z2112 u107 107),(R (R Z3181 u64 64) u190 190)⟩,⟨Z502,(R u85 Z1475 85),(R (R Z2511 u33 33) u53 53),Z3603⟩,⟨Z908,Z1726,Z2770,(R Z3956 u14 14)⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u101 Z1898 101),(R u57 Z2918 57),Z4082⟩⟩,⟨⟨Z174,Z1305,(R Z2168 u110 110),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z525 15),(R u96 Z1530 96),Z2588,Z3668⟩,⟨Z941,Z1757,Z2803,(R Z3997 u107 107)⟩,⟨(R u21 Z1083 21),(R u101 Z1941 101),(R u121 Z2938 121),(R Z4114 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4152,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1144 21),(R u101 Z2000 101),(R u121 Z2979 121)⟩,⟨(R Z401 u80 80),Z1358,(R u101 Z2317 101),Z3353⟩,⟨(R Z722 u110 110),(R u15 Z1572 15),Z2644,Z3866⟩,⟨Z982,(R Z1817 u107 107),Z2850,Z4026⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1206 u8 8) u32 32),(R u112 Z2055 112),(R u121 Z3143 121)⟩,⟨Z459,(R u96 Z1421 96),(R u112 Z2411 112),Z3517⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z2699 u124 124),(R Z3917 u8 8)⟩,⟨Z1032,Z1865,Z2888,Z4049⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1242 57),(R (R Z2138 u44 44) u170 170),(R (R Z3205 u110 110) u128 128)⟩,⟨(R Z506 u76 76),(R u85 Z1488 85),Z2551,Z3635⟩,⟨Z923,Z1730,Z2790,Z3981⟩,⟨(R u85 Z1064 85),(R u37 Z1906 37),(R u57 Z2926 57),Z4094⟩⟩,⟨⟨Z183,(R (R Z1312 u28 28) u154 154),Z2188,(R Z3258 u128 128)⟩,⟨(R u15 Z531 15),(R u96 Z1537 96),Z2592,Z3742⟩,⟨Z945,Z1765,Z2812,Z4003⟩,⟨(R u85 Z1104 85),(R u37 Z1960 37),(R u121 Z2942 121),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4128 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1111 85),(R u37 Z1972 37),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R Z193 u76 76),Z1331,(R u112 Z2260 112),Z3263⟩,⟨(R u16 (R u12 Z570 12) 16),(R u96 Z1542 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3769⟩,⟨Z959,Z1774,Z2824,Z4010⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4163,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1159 85),(R (R Z2035 u8 8) u48 48),(R u121 Z3038 121)⟩,⟨(R u1 Z408 1),Z1372,(R (R Z2351 u14 14) u48 48),Z3488⟩,⟨(R u16 (R u15 Z731 15) 16),(R u96 Z1586 96),Z2677,(R Z3900 u8 8)⟩,⟨Z992,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2858,Z4033⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1219 96),(R u57 Z2070 57),Z3166⟩,⟨(R u12 Z474 12),Z1447,(R u112 (R (R Z2483 u80 80) u110 110) 112),Z3525⟩,⟨Z897,(R u101 (R u65 Z1698 65) 101),Z2753,(R Z3945 u14 14)⟩,⟨Z1039,(R u101 Z1889 101),(R Z2907 u128 128),Z4057⟩⟩,⟨⟨Z151,(R u121 Z1265 121),Z2152,(R (R Z3210 u110 110) u128 128)⟩,⟨(R u15 (R u12 Z517 12) 15),Z1507,(R Z2566 u178 178),Z3645⟩,⟨Z928,(R Z1737 u33 33),Z2795,Z3986⟩,⟨(R u85 Z1073 85),(R u37 Z1912 37),(R u121 Z2931 121),(R Z4104 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4141,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1130 21),(R u101 Z1986 101),(R u57 Z2952 57)⟩,⟨Z288,Z1337,(R u37 Z2281 37),Z3321⟩,⟨Z650,Z1546,Z2626,Z3817⟩,⟨Z969,(R Z1787 u33 33),Z2837,Z4016⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1170 85),(R u112 Z2046 112),(R u57 Z3111 57)⟩,⟨(R u65 Z437 65),Z1387,Z2394,Z3495⟩,⟨Z830,(R Z1605 u79 79),Z2685,(R Z3906 u8 8)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1845,Z2869,Z4039⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1223 96),(R u121 Z2096 121),Z3178⟩,⟨Z491,(R u21 Z1458 21),(R (R u112 (R (R Z2487 u80 80) u110 110) 112) u128 128),Z3557⟩,⟨Z903,Z1723,Z2767,(R (R Z3951 u14 14) u107 107)⟩,⟨(R u21 Z1045 21),(R u101 Z1894 101),(R Z2911 u128 128),Z4063⟩⟩,⟨⟨(R u12 Z161 12),(R u121 Z1277 121),(R Z2165 u110 110),Z3231⟩,⟨(R u12 Z521 12),(R (R Z1524 u14 14) u32 32),Z2580,Z3663⟩,⟨Z932,Z1753,Z2799,Z3994⟩,⟨(R u21 Z1078 21),(R u101 Z1935 101),(R u121 Z2935 121),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4147,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1141 21),(R u101 Z1996 101),(R u57 Z2956 57)⟩,⟨(R (R Z350 u69 69) u79 79),Z1341,(R Z2299 u173 173),Z3327⟩,⟨(R (R Z719 u80 80) u110 110),(R u15 Z1569 15),Z2641,Z3824⟩,⟨Z979,Z1801,Z2841,Z4022⟩⟩,⟨⟨(R u65 Z68 65),Z1189,(R u112 Z2052 112),(R u121 Z3132 121)⟩,⟨(R u65 Z447 65),Z1391,(R u15 Z2400 15),Z3501⟩,⟨(R u21 (R u1 Z849 1) 21),(R u96 Z1643 96),(R Z2694 u124 124),(R Z3911 u8 8)⟩,⟨Z1026,Z1852,(R (R Z2882 u52 52) u184 184),Z4045⟩⟩,⟨⟨(R u65 Z127 65),Z1231,Z2117,(R (R Z3182 u64 64) u190 190)⟩,⟨Z503,(R u85 Z1481 85),(R u121 Z2516 121),Z3613⟩,⟨Z920,Z1727,Z2771,(R Z3957 u14 14)⟩,⟨(R u85 Z1060 85),(R u101 Z1901 101),(R u57 Z2923 57),(R Z4084 u107 107)⟩⟩,⟨⟨Z177,(R (R Z1309 u28 28) u154 154),(R Z2169 u110 110),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z528,Z1532,Z2589,Z3670⟩,⟨Z942,Z1758,Z2804,(R Z3998 u107 107)⟩,⟨(R u21 Z1085 21),(R Z1957 u110 110),(R u121 Z2939 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4153,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1154 u151 151),Z2011,(R u121 Z2980 121)⟩,⟨(R Z403 u80 80),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2320 101),Z3359⟩,⟨(R (R Z723 u80 80) u110 110),(R u15 Z1573 15),Z2645,Z3868⟩,⟨Z983,Z1818,Z2851,Z4027⟩⟩,⟨⟨Z88,(R u96 Z1213 96),Z2056,(R u121 Z3144 121)⟩,⟨(R u12 Z462 12),Z1422,(R u112 Z2416 112),Z3519⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R u101 (R u85 Z2736 85) 101),(R Z3941 u14 14)⟩,⟨Z1033,Z1866,Z2892,Z4052⟩⟩,⟨⟨Z139,(R u57 Z1245 57),(R (R Z2140 u44 44) u170 170),(R Z3206 u128 128)⟩,⟨Z512,(R u85 Z1490 85),Z2560,Z3639⟩,⟨Z924,Z1731,Z2791,Z3982⟩,⟨(R u85 Z1065 85),(R u37 Z1907 37),(R u57 Z2927 57),Z4096⟩⟩,⟨⟨Z186,(R (R Z1314 u28 28) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3259 u128 128)⟩,⟨Z532,(R u96 Z1538 96),Z2593,Z3746⟩,⟨Z946,Z1770,Z2813,Z4004⟩,⟨(R u85 Z1106 85),(R u37 Z1961 37),(R u121 Z2943 121),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4129 u107 107),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1112 85),(R u37 Z1974 37),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R (R (R Z269 u5 5) u8 8) u14 14),Z1334,(R (R (R Z2273 u76 76) u107 107) u124 124),Z3317⟩,⟨(R u16 (R u12 Z576 12) 16),Z1543,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3773⟩,⟨Z962,Z1775,(R Z2829 u53 53),Z4013⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4164,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1166 85),(R u112 Z2042 112),(R u121 Z3040 121)⟩,⟨(R u1 Z414 1),Z1375,(R (R Z2353 u14 14) u48 48),Z3489⟩,⟨(R u16 (R u15 Z734 15) 16),(R u96 Z1588 96),Z2679,(R Z3901 u8 8)⟩,⟨Z1001,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2859,Z4034⟩⟩,⟨⟨(R u1 Z103 1),Z1220,(R u57 Z2074 57),Z3167⟩,⟨(R u12 Z475 12),(R u21 Z1449 21),(R (R u112 (R (R Z2484 u80 80) u110 110) 112) u128 128),Z3545⟩,⟨Z898,(R u101 (R u65 Z1703 65) 101),Z2764,(R Z3948 u14 14)⟩,⟨Z1040,(R u101 Z1890 101),Z2908,Z4058⟩⟩,⟨⟨(R u12 Z155 12),(R u121 Z1268 121),Z2158,Z3211⟩,⟨(R u15 (R u12 Z518 12) 15),Z1518,(R (R Z2567 u52 52) u178 178),Z3649⟩,⟨Z929,Z1749,Z2796,Z3990⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1913 37),(R u121 Z2932 121),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4143,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1131 21),(R u101 Z1987 101),(R u57 Z2953 57)⟩,⟨Z291,Z1338,(R u37 Z2284 37),Z3322⟩,⟨Z654,Z1553,Z2627,Z3820⟩,⟨Z970,(R Z1788 u33 33),Z2838,Z4017⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1171 85),(R u112 Z2048 112),(R u57 Z3112 57)⟩,⟨(R u65 Z441 65),Z1388,(R u15 Z2395 15),Z3496⟩,⟨(R u21 (R u1 Z836 1) 21),(R u96 Z1633 96),Z2686,(R Z3907 u8 8)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1846,Z2875,(R Z4040 u107 107)⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1225 96),(R u121 Z2100 121),(R (R Z3179 u64 64) u190 190)⟩,⟨Z492,(R u21 Z1461 21),Z2488,Z3598⟩,⟨Z904,Z1724,Z2768,(R Z3953 u14 14)⟩,⟨(R u21 Z1046 21),(R u101 Z1895 101),(R u57 Z2915 57),Z4064⟩⟩,⟨⟨(R Z164 u8 8),Z1288,(R Z2166 u110 110),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z522 12),(R u96 Z1527 96),Z2583,Z3665⟩,⟨Z934,Z1754,Z2800,Z3995⟩,⟨(R u21 Z1080 21),(R u101 Z1937 101),(R u121 Z2936 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4149,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R u121 Z2977 121)⟩,⟨(R (R Z352 u69 69) u79 79),Z1352,(R u101 Z2313 101),Z3328⟩,⟨(R (R Z720 u80 80) u110 110),(R u15 Z1570 15),Z2642,Z3825⟩,⟨Z980,Z1810,Z2842,Z4023⟩⟩,⟨⟨(R u65 Z69 65),Z1195,Z2053,(R u121 Z3137 121)⟩,⟨(R u65 Z450 65),Z1392,(R u15 Z2401 15),Z3505⟩,⟨(R u85 (R u65 Z862 65) 85),(R u96 (R Z1653 u80 80) 96),(R Z2697 u124 124),(R Z3913 u8 8)⟩,⟨Z1028,Z1854,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4046⟩⟩,⟨⟨(R u65 Z128 65),Z1235,Z2124,(R Z3183 u190 190)⟩,⟨Z504,(R u85 Z1482 85),Z2541,Z3632⟩,⟨Z921,Z1728,(R Z2776 u53 53),(R Z3959 u14 14)⟩,⟨(R u85 Z1061 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z4088⟩⟩,⟨⟨Z179,(R (R Z1310 u28 28) u154 154),Z2181,Z3252⟩,⟨(R u15 Z529 15),Z1533,Z2590,Z3689⟩,⟨Z943,Z1760,Z2806,Z4001⟩,⟨(R Z1102 u150 150),Z1958,(R u121 Z2940 121),Z4117⟩⟩⟩,⟨⟨⟨⟨Z35,Z4155,Z35,Z35⟩,(R u85 Z1156 85),Z2017,(R u121 Z2981 121)⟩,⟨(R Z404 u80 80),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2325 u110 110),Z3375⟩,⟨(R u16 (R u15 Z727 15) 16),(R u96 Z1580 96),Z2646,(R (R Z3896 u8 8) u14 14)⟩,⟨Z985,Z1819,Z2852,Z4029⟩⟩,⟨⟨(R u1 Z90 1),Z1215,(R u112 Z2057 112),(R u121 Z3150 121)⟩,⟨(R u12 Z463 12),(R u96 Z1425 96),(R (R Z2434 u79 79) u107 107),Z3521⟩,⟨Z883,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R u101 (R u85 Z2742 85) 101),(R Z3942 u14 14)⟩,⟨Z1036,Z1867,Z2895,Z4053⟩⟩,⟨⟨Z141,(R u57 Z1248 57),(R (R Z2141 u44 44) u170 170),(R (R Z3207 u110 110) u128 128)⟩,⟨(R u15 (R u12 Z513 12) 15),(R u85 Z1493 85),(R (R Z2562 u52 52) u178 178),Z3641⟩,⟨Z925,Z1732,Z2792,Z3983⟩,⟨(R u85 Z1066 85),(R u37 Z1908 37),(R u57 Z2928 57),Z4100⟩⟩,⟨⟨(R Z189 u76 76),Z1325,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3260 u128 128)⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),(R u96 Z1539 96),Z2594,Z3747⟩,⟨Z954,Z1771,Z2814,Z4006⟩,⟨(R u85 Z1107 85),(R u37 Z1969 37),(R u121 Z2944 121),Z4123⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
