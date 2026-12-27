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
private def s2755658 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906349229) (lf 62127843418185) (lf 16443547829)) (node (lf 110512261177481) (lf 134702591025301) (lf 16846151899) (lf 3227941)) (node (lf 188425) (lf 1564735) (lf 8781695141208057757862) (lf 12080775220)) (node (lf 56628540153895) (lf 15503794375) (lf 9372026984762366017742) (lf 125356405981236))) (node (node (lf 1409359877) (lf 12819226791) (lf 6107603027) (lf 16980598971)) (node (lf 7674638247921714299016) (lf 101717107859607) (lf 1827023) (lf 3309873)) (node (lf 103364630315148) (lf 12819341489) (lf 1049465172316979368) (lf 1597596)) (node (lf 6715398561535624495238) (lf 128107132035271) (lf 132507057856721) (lf 14228676692))) (node (node (lf 7231862348606289805445) (lf 97318390276241) (lf 522464291522641940) (lf 139105000128700)) (node (lf 3556941843) (lf 4094124083) (lf 8634112179769926238370) (lf 3195211)) (node (lf 1368227) (lf 55531042054213) (lf 13429734148748914294828) (lf 1597603)) (node (lf 8560118009301034123428) (lf 1794243) (lf 549502932790951986) (lf 15772319828))) (node (node (lf 13356032135) (lf 12550840499) (lf 1108007568621060294) (lf 1148553160883421374)) (node (lf 954848892909928580) (lf 12685107381) (lf 8707908163813707907236) (lf 3228003)) (node (lf 125905692598437) (lf 125908377182341) (lf 62129856897103) (lf 17046986878)) (node (lf 1925307) (lf 5436465223) (lf 9224480056518695862450) (lf 138554572243056)))) (node (node (node (lf 1161947396767268868) (lf 3288719399) (lf 114912858284177) (lf 17114783927)) (node (lf 900812294115631236) (lf 9002857885867424759972) (lf 68725718605909) (lf 3211559)) (node (lf 102814874558611) (lf 4228309039) (lf 132506789404901) (lf 14228258900)) (node (lf 88858040197222780681601030) (lf 13893165191) (lf 9372022478413690945710) (lf 138550545711156))) (node (node (lf 4630683653) (lf 16040583343) (lf 14698586323) (lf 9372081034554964132026)) (node (lf 1204243) (lf 9076653869361651925158) (lf 17114587343) (lf 3277117)) (node (lf 516119) (lf 104466222612656) (lf 1958123) (lf 15436316774)) (node (lf 26940786663461) (lf 8560262138234951729288) (lf 1085498367919390896) (lf 16107724912))) (node (node (lf 2617434119) (lf 11879653521) (lf 972894631594852500) (lf 2089087)) (node (lf 5704425477) (lf 12685107355) (lf 59930162274341) (lf 3342667)) (node (lf 29140078370853) (lf 55531042021381) (lf 132507057823917) (lf 14228414548)) (node (lf 8560118009301034107016) (lf 5436448837) (lf 2007251) (lf 126459138850916))) (node (node (lf 40134925950983) (lf 6863008549520194945170) (lf 1108007568620961942) (lf 3195139)) (node (lf 1237015) (lf 139100906021045) (lf 1892455) (lf 3342701)) (node (lf 99517413499013) (lf 8412670170696942895236) (lf 69826438291535) (lf 109962437656616)) (node (lf 4094042157) (lf 7449731143) (lf 958549) (lf 4094042157)))) (node (node (node (lf 1597573) (lf 3154436111) (lf 114912724066449) (lf 2056315)) (node (lf 112710479093893) (lf 9002857885867424645268) (lf 1567320846287716428) (lf 3162411)) (node (lf 102265051635858) (lf 12819325111) (lf 132506789404841) (lf 16107307120)) (node (lf 100617059377319) (lf 44535120453701) (lf 62129856716849) (lf 116560447045686))) (node (node (lf 11074084997) (lf 62125695672361) (lf 14698569875) (lf 563017031416119388)) (node (lf 10403094675) (lf 9076653868811560468630) (lf 1818840) (lf 3227973)) (node (lf 778303) (lf 12617973936) (lf 68727060930661) (lf 17046929534)) (node (lf 22542538801160) (lf 181425459019852) (lf 958563) (lf 125357748158536))) (node (node (lf 9597689991) (lf 1466419) (lf 1098997070629994644) (lf 69827176546366)) (node (lf 99516339626131) (lf 12550824091) (lf 4280131069392286416932) (lf 3277139)) (node (lf 55528088969221) (lf 117111747322053) (lf 139104127590573) (lf 15436374118)) (node (lf 1342104577880981538) (lf 7315497029) (lf 2023635) (lf 139653278580836))) (node (node (lf 4899282953) (lf 29140480991253) (lf 1777865) (lf 3293443)) (node (lf 450583) (lf 16980091061) (lf 60480052543558) (lf 3342703)) (node (lf 8412526040113757855906) (lf 43435608825863) (lf 132507192058063) (lf 15771959336)) (node (lf 7315365933) (lf 16040730831) (lf 8389566517) (lf 7315365933)))) (node (node (node (lf 1335443) (lf 4058562945784431820814) (lf 14027399313) (lf 8523833435)) (node (lf 113809185431687) (lf 30239925518358) (lf 8523604047) (lf 3309867)) (node (lf 86321998758028) (lf 17114325167) (lf 128108474212521) (lf 1335452)) (node (lf 127004935774343) (lf 43985364631560) (lf 62129789599792) (lf 131953610063926))) (node (node (lf 13221601413) (lf 132503030849705) (lf 46734814781461) (lf 563013732344234044)) (node (lf 12013756563) (lf 12416622761) (lf 1859683) (lf 3211591)) (node (lf 319523) (lf 1859779) (lf 68727060930605) (lf 12080930868)) (node (lf 128104984289447) (lf 1925325) (lf 1007667) (lf 138551887888456))) (node (node (lf 10134610055) (lf 3959873587) (lf 14967054487) (lf 1148555360443678942)) (node (lf 117108525670533) (lf 68723570860085) (lf 130307766132901) (lf 3342685)) (node (lf 88255274378863047984037892) (lf 117111478853765) (lf 9298240007368015970476) (lf 16107462768)) (node (lf 1925293) (lf 14027432077) (lf 2056371) (lf 139653412798566))) (node (node (lf 110512261111943) (lf 522450545680990228) (lf 6241869907) (lf 3326217)) (node (lf 12282159239) (lf 103915996946589) (lf 128108608413863) (lf 1278096)) (node (lf 1368103) (lf 1468216364308684806) (lf 132507191861423) (lf 100067638165556)) (node (lf 15906250925) (lf 16040714383) (lf 16980549861) (lf 15906250925))))) (node (node (node (node (lf 286725) (lf 15906218125) (lf 1513254010252525640) (lf 16443416757)) (node (lf 900799099506311300) (lf 103915996881045) (lf 14967070875) (lf 3309861)) (node (lf 172041) (lf 4228341815) (lf 9076843046387410583718) (lf 12214992950)) (node (lf 56627600613383) (lf 13490512007) (lf 9372026984762366017710) (lf 126455917625396))) (node (node (lf 2483101701) (lf 11745419407) (lf 5704933395) (lf 17114816731)) (node (lf 936845489248256140) (lf 105015642841239) (lf 2089183) (lf 3227955)) (node (lf 221207) (lf 12819308721) (lf 1080992019110232232) (lf 13423050824)) (node (lf 8486285992611741450374) (lf 128107668906183) (lf 1085498367919587536) (lf 15302418532))) (node (node (lf 1105927) (lf 132503030833321) (lf 522468140014665748) (lf 139105000063164)) (node (lf 5704425491) (lf 8254890043) (lf 1876069) (lf 3244363)) (node (lf 1466531) (lf 46734143692805) (lf 13429788191944442740780) (lf 13422362659)) (node (lf 8560081976655523119240) (lf 1925339) (lf 2023669) (lf 131955623329876))) (node (node (lf 1122313) (lf 12148170899) (lf 999917878626533526) (lf 9408965512754617893054)) (node (lf 954862087519248530) (lf 12685107357) (lf 9003056068993060733092) (lf 3309923)) (node (lf 99517145063557) (lf 8412670172896167502018) (lf 62129856897071) (lf 98967321215016)) (node (lf 1053944579064430754) (lf 6376005711) (lf 2007157) (lf 139654083887216)))) (node (node (node (lf 1106053) (lf 4228259887) (lf 16174948559) (lf 2023655)) (node (lf 86321394720901) (lf 9002857885867424759956) (lf 68725718556749) (lf 3227943)) (node (lf 120407060603027) (lf 69823216672815) (lf 128108608659657) (lf 15302000740)) (node (lf 88859811120685952419553314) (lf 15503777927) (lf 1974385) (lf 139650057355316))) (node (node (lf 4630814725) (lf 16040452239) (lf 14295916691) (lf 2072701)) (node (lf 3422740499) (lf 9076653869361651925142) (lf 14967054545) (lf 3309885)) (node (lf 778263) (lf 12752224440) (lf 1925347) (lf 1925276)) (node (lf 22542605918217) (lf 8560262142083443769480) (lf 1085498367650955440) (lf 16913031292))) (node (node (lf 4764917767) (lf 16174686377) (lf 1098997070630109332) (lf 69827243663423)) (node (lf 5704687637) (lf 16845873339) (lf 522476937181675588) (lf 3178833)) (node (lf 55528357437477) (lf 11953868503918762827780) (lf 139104396091597) (lf 15301640227)) (node (lf 385069) (lf 6241787981) (lf 2007219) (lf 15772450916))) (node (node (lf 2751537157) (lf 1482805) (lf 1108007568218308758) (lf 3227907)) (node (lf 188435) (lf 139100906021021) (lf 61029808365639) (lf 3211631)) (node (lf 125906229502117) (lf 8412670172895966150788) (lf 69826438291503) (lf 116559507521576)) (node (lf 7315267629) (lf 7449862223) (lf 958517) (lf 7315267629)))) (node (node (node (lf 1204359) (lf 7449468967) (lf 16174948557) (lf 8523849851)) (node (lf 112711552835717) (lf 1499191) (lf 1567320846287667276) (lf 3195179)) (node (lf 119857237680274) (lf 17114325179) (lf 128108608430249) (lf 16912613500)) (node (lf 127005338443943) (lf 44535120453641) (lf 62129722499121) (lf 125356540198966))) (node (node (lf 13221568645) (lf 1369121227842879528) (lf 1744981) (lf 563017031416119356)) (node (lf 14161191059) (lf 12416639157) (lf 1818832) (lf 3293509)) (node (lf 6375858199) (lf 1614019) (lf 62129722662989) (lf 11274616867)) (node (lf 26391030841352) (lf 1695949) (lf 958515) (lf 126457259802696))) (node (node (lf 10134560903) (lf 3691421747) (lf 14564352199) (lf 69827176415294)) (node (lf 117108525670547) (lf 16845856923) (lf 522476937181429796) (lf 3178845)) (node (lf 55528894341157) (lf 125907840344261) (lf 130307497500845) (lf 1925155)) (node (lf 1433773) (lf 7315628109) (lf 2023603) (lf 15772467302))) (node (node (lf 9740205152082650513412) (lf 33538661720085) (lf 14564368585) (lf 3326211)) (node (lf 3691175943) (lf 12684992669) (lf 60480052543526) (lf 3252619)) (node (lf 8412490009117514285188) (lf 56629748359175) (lf 132507192058031) (lf 131952670539816)) (node (lf 11879686309) (lf 14966972615) (lf 7852564565) (lf 11879686309)))) (node (node (node (lf 1597587) (lf 11879702695) (lf 16174948497) (lf 8523833403)) (node (lf 113261375774854) (lf 34088551759894) (lf 1576329145188302926) (lf 3326251)) (node (lf 103364630364308) (lf 140200551866551) (lf 132506789159081) (lf 11275567144)) (node (lf 100617059360903) (lf 43985364615176) (lf 62129655382064) (lf 138550679928886))) (node (node (lf 11074183301) (lf 11879702673) (lf 51132995510293) (lf 139105067180221)) (node (lf 14161240211) (lf 101717040857256) (lf 6913040483) (lf 3227975)) (node (lf 417827) (lf 1613893) (lf 62129722466349) (lf 12214255651)) (node (lf 128104984289445) (lf 1695939) (lf 811091) (lf 139651399532616))) (node (node (lf 11208351879) (lf 3691405331) (lf 14564253847) (lf 1148555360443678910)) (node (lf 117110136348821) (lf 68723570810925) (lf 128108474179749) (lf 3211615)) (node (lf 88255274414894044026257412) (lf 125908377247941) (lf 9298226494919463764140) (lf 16912449571)) (node (lf 1433763) (lf 15906480325) (lf 1859795) (lf 16108052592))) (node (node (lf 92918464454789) (lf 522446697188851732) (lf 8255152219) (lf 3277077)) (node (lf 100065692762246) (lf 139100905971885) (lf 131407143297191) (lf 1179683)) (node (lf 30239724216359) (lf 1468229558850871302) (lf 140203773452495) (lf 13087703092)) (node (lf 12684992677) (lf 8781650092566125265038) (lf 16980549845) (lf 12684992677))))) (node (node (node (node (lf 155655) (lf 8707709976289488437388) (lf 1513271052884099148) (lf 17114783975)) (node (lf 900812293645844612) (lf 134702322458773) (lf 16846119067) (lf 3326245)) (node (lf 1476558856) (lf 69823216705591) (lf 9076870068535266164902) (lf 1597584)) (node (lf 56628540203047) (lf 127007083520135) (lf 8855513644349823500462) (lf 15772057652))) (node (node (lf 4630585349) (lf 16040452263) (lf 1522266157712302098) (lf 17114816699)) (node (lf 936845489248256136) (lf 105015642742935) (lf 17114587343) (lf 3178813)) (node (lf 516123) (lf 12685090993) (lf 1080992018976014504) (lf 14228357204)) (node (lf 8486322024707295297670) (lf 8560262142083443769540) (lf 1085498367919587504) (lf 15436636262))) (node (node (lf 2617319431) (lf 11879686289) (lf 119311307415701) (lf 1139548161054703804)) (node (lf 46732801122323) (lf 4501284810151336230938) (lf 59930162520101) (lf 3260747)) (node (lf 1859747) (lf 55530236715013) (lf 139104396091621) (lf 13423108168)) (node (lf 8560118005452542083208) (lf 1053962173398220994) (lf 2056437) (lf 138552693194836))) (node (node (lf 2751537159) (lf 12550856883) (lf 1108007568621060246) (lf 3162371)) (node (lf 954862087049461892) (lf 16980091067) (lf 9003074083391570215076) (lf 3342691)) (node (lf 125906229469349) (lf 7822338331541218279556) (lf 69826572574799) (lf 100066832859176)) (node (lf 1417261) (lf 7449747535) (lf 1024117) (lf 139654889193596)))) (node (node (node (lf 1204357) (lf 7449485359) (lf 14027448465) (lf 16577781943)) (node (lf 95118293082253) (lf 9002839869819446395028) (lf 1567303803656110156) (lf 3309863)) (node (lf 120409073885339) (lf 8523341879) (lf 128108608659625) (lf 15436218470)) (node (lf 88859811084653856798556166) (lf 8486430125394151096454) (lf 62129856946257) (lf 13087719478))) (node (node (lf 9463472261) (lf 1450033) (lf 1794259) (lf 68727731888189)) (node (lf 3025491222364862709779) (lf 9076626847213796245654) (lf 14899937488) (lf 3350935)) (node (lf 516111) (lf 12752224432) (lf 2056427) (lf 16107405424)) (node (lf 26940786647049) (lf 8560262142083443753096) (lf 1085497268139327664) (lf 17047249022))) (node (node (lf 4765048839) (lf 16174686353) (lf 9002984002601856041108) (lf 69826438225983)) (node (lf 46732801122309) (lf 12819325083) (lf 522476937181675556) (lf 3211601)) (node (lf 29139809902597) (lf 11953940561512800755716) (lf 139104396091565) (lf 15302156388)) (node (lf 483373) (lf 7315529805) (lf 2056439) (lf 131956697071716))) (node (node (lf 4899020805) (lf 33538661834789) (lf 1777877) (lf 3252619)) (node (lf 3691175955) (lf 12685058221) (lf 56631493189671) (lf 3244399)) (node (lf 125906229436549) (lf 1630279) (lf 13503521126143398363182) (lf 125355600674856)) (node (lf 4094009381) (lf 14027448519) (lf 8389566565) (lf 4094009381)))) (node (node (node (lf 1335431) (lf 4228243471) (lf 14027432081) (lf 8389615707)) (node (lf 918828891648401540) (lf 34088551858214) (lf 1826911) (lf 3244331)) (node (lf 119859250954395) (lf 12819292335) (lf 132506789388489) (lf 17046831230)) (node (lf 100616656707719) (lf 43985364631620) (lf 62129789829200) (lf 126456051843126))) (node (node (lf 10000375941) (lf 1369155862660497452) (lf 51132995625029) (lf 563017031415988284)) (node (lf 10403111059) (lf 101717107974313) (lf 14899937488) (lf 3342661)) (node (lf 1335331) (lf 1630403) (lf 62129722662957) (lf 11275624488)) (node (lf 26391030824968) (lf 1679555) (lf 1007715) (lf 15772221512))) (node (node (lf 11208302727) (lf 3959857203) (lf 14967054535) (lf 69826371108926)) (node (lf 117110136283283) (lf 9224227824150620029082) (lf 125909316706469) (lf 3277149)) (node (lf 55528894275589) (lf 112713432342661) (lf 139104127393965) (lf 1925283)) (node (lf 1417379) (lf 14027432133) (lf 2056419) (lf 131956831289446))) (node (node (lf 92918464454791) (lf 270245118056103956) (lf 1794139) (lf 3350935)) (node (lf 3691175943) (lf 16980091053) (lf 56631426072614) (lf 3187075)) (node (lf 8412526037914533249156) (lf 56630151012359) (lf 140203907735759) (lf 138549740404776)) (node (lf 12685025453) (lf 16040714439) (lf 7852564533) (lf 12685025453)))) (node (node (node (lf 873787397950718084) (lf 12819243183) (lf 8855378520966094717072) (lf 17114833147)) (node (lf 792713258540826760) (lf 105015777091751) (lf 1827035) (lf 3178801)) (node (lf 103364630364300) (lf 140200551833775) (lf 1080992019110461640) (lf 12080873524)) (node (lf 127005875364007) (lf 114912455614661) (lf 132507192107217) (lf 139650191573046))) (node (node (lf 13221666949) (lf 16174686383) (lf 522468140014780484) (lf 139105000128748)) (node (lf 7748434236364146507923) (lf 1531963) (lf 1594330349893869602) (lf 3342663)) (node (lf 811043) (lf 46734412161093) (lf 68726792429645) (lf 12215148598)) (node (lf 101716168319113) (lf 1794255) (lf 811059) (lf 125358553464916))) (node (node (lf 11208417415) (lf 92484965266054652776169490) (lf 14966907031) (lf 1148555360443547838)) (node (lf 117110136283269) (lf 1423171021246464044) (lf 9003074085041039229124) (lf 3318163)) (node (lf 99517413531813) (lf 117111747289221) (lf 1957999) (lf 16912769148)) (node (lf 1925295) (lf 13758931085) (lf 1859763) (lf 16913358972))) (node (node (lf 110510650499205) (lf 522450545680875540) (lf 6376087635) (lf 3178789)) (node (lf 188437) (lf 139100905971869) (lf 9076870068535266394310) (lf 1335440)) (node (lf 56628003282983) (lf 13893181639) (lf 140203773452463) (lf 109963242962996)) (node (lf 11611185293) (lf 1712209) (lf 16980549813) (lf 11611185293))))) (node (node (node (node (lf 286727) (lf 1433647) (lf 14027448521) (lf 2089207)) (node (lf 900812294115631238) (lf 6936804533563976614036) (lf 1126021967331868826) (lf 3162407)) (node (lf 1269787) (lf 8523341883) (lf 9076870067985174806694) (lf 13422952520)) (node (lf 56628540137479) (lf 15503843527) (lf 9372026984762365821102) (lf 131953475846196))) (node (node (lf 2483200005) (lf 12819226767) (lf 1745107) (lf 16846119099)) (node (lf 936845489248239752) (lf 7010591510958326464662) (lf 17114587355) (lf 3244349)) (node (lf 778267) (lf 104466222612656) (lf 1941739) (lf 15302099044)) (node (lf 1384489) (lf 7969930299079227113608) (lf 8892402629997261095088) (lf 1925315))) (node (node (lf 4764803079) (lf 16174686381) (lf 1098997070630109380) (lf 139104597409980)) (node (lf 3556941829) (lf 12819341499) (lf 55531981545509) (lf 3293515)) (node (lf 1351717) (lf 55531042086981) (lf 132507057823949) (lf 14227767331)) (node (lf 8560118009301034123400) (lf 1679437) (lf 2007267) (lf 139652204838996))) (node (node (lf 4899020807) (lf 12282388627) (lf 1108004269683425430) (lf 3187075)) (node (lf 954862087519248516) (lf 103916399665309) (lf 9003074085041038983332) (lf 3309933)) (node (lf 125905424130181) (lf 8412634141899923931268) (lf 69826572574767) (lf 13087604776)) (node (lf 3288703013) (lf 6375989319) (lf 958565) (lf 3288703013)))) (node (node (node (lf 1335429) (lf 4228243495) (lf 14027432137) (lf 2023607)) (node (lf 112710479126669) (lf 9002857884217955877012) (lf 1567320846287716436) (lf 3326247)) (node (lf 120409073868947) (lf 8523341871) (lf 132506789404873) (lf 1925264)) (node (lf 88859811120685952352403462) (lf 1646665) (lf 62129856946225) (lf 109963377180726))) (node (node (lf 10000343173) (lf 62125695688745) (lf 1728659) (lf 68726792364093)) (node (lf 10134659219) (lf 9076653869361651826838) (lf 14899937488) (lf 3178821)) (node (lf 778255) (lf 12752191664) (lf 1941613) (lf 16912711804)) (node (lf 26391030841380) (lf 745549) (lf 1007733) (lf 116561655005256))) (node (node (lf 2582715319200744800263) (lf 8855234388183685070992) (lf 1098995421161226388) (lf 69827176546398)) (node (lf 10182981059645083369476) (lf 16845889723) (lf 522473088689405988) (lf 3342673)) (node (lf 55528894308389) (lf 11953940565911115702276) (lf 139104127590605) (lf 15435874339)) (node (lf 483375) (lf 6241755205) (lf 2023651) (lf 138553766936676))) (node (node (lf 40134925950981) (lf 33538661834773) (lf 14564368585) (lf 3260675)) (node (lf 188423) (lf 12685058205) (lf 61029808136231) (lf 3285391)) (node (lf 6641602578041397330052) (lf 56630151028807) (lf 140203907735783) (lf 126455112319016)) (node (lf 7315234853) (lf 14966989007) (lf 8389566549) (lf 7315234853)))) (node (node (node (lf 1597575) (lf 7449600047) (lf 16174948553) (lf 8389615675)) (node (lf 918828892453732493) (lf 34088551858198) (lf 8523604059) (lf 3260715)) (node (lf 119859250946194) (lf 17114325175) (lf 132506789388457) (lf 1277987)) (node (lf 127005875314855) (lf 40136872591368) (lf 62129789829168) (lf 15772074038))) (node (node (lf 11074117765) (lf 11879702697) (lf 51132995624981) (lf 563017030879117372)) (node (lf 12013723795) (lf 12416639145) (lf 1769680) (lf 3162439)) (node (lf 303139) (lf 1728707) (lf 68727060930637) (lf 12080021539)) (node (lf 97318121824421) (lf 1794253) (lf 1007699) (lf 131954818023496))) (node (node (lf 13355786375) (lf 3557187603) (lf 16577716441) (lf 140204578824383)) (node (lf 99516339626117) (lf 1548349) (lf 130307766132933) (lf 3293533)) (node (lf 88253503491431971867082756) (lf 125908377215173) (lf 8855504637150434525356) (lf 16107044899)) (node (lf 1532077) (lf 15906513101) (lf 2056403) (lf 138553901154406))) (node (node (lf 110510650499207) (lf 522450545680990244) (lf 6376104027) (lf 3178761)) (node (lf 12282159251) (lf 16980091037) (lf 60480052314150) (lf 3219847)) (node (lf 8412526040113556504708) (lf 1468229558850879559) (lf 140203907735727) (lf 139649252048936)) (node (lf 11879686285) (lf 16040845519) (lf 7852433461) (lf 11879686285)))) (node (node (node (lf 1089541) (lf 16040468655) (lf 1728595) (lf 16980599003)) (node (lf 936828446616682632) (lf 105015777091735) (lf 17114587355) (lf 3211569)) (node (lf 846763051944411276) (lf 1144019321196298414) (lf 1080992019110461608) (lf 12215091254)) (node (lf 127005875298439) (lf 119310502125765) (lf 132507192107185) (lf 13423370312))) (node (node (lf 13221798021) (lf 11879686313) (lf 522468140014780436) (lf 1139548161054703804)) (node (lf 1220629) (lf 4228358203) (lf 15504023779) (lf 3162443)) (node (lf 1351843) (lf 55530505183301) (lf 68726792429613) (lf 1597475)) (node (lf 6789194545579406164104) (lf 1925327) (lf 679987) (lf 126458065109076))) (node (node (lf 13355901063) (lf 12282405043) (lf 16577716375) (lf 1148555359906676926)) (node (lf 810733704834072708) (lf 1423205656064114732) (lf 9003074085041039229092) (lf 3195235)) (node (lf 95119098552453) (lf 125907840311429) (lf 69826572574823) (lf 17046683683)) (node (lf 1532067) (lf 15906480269) (lf 1728691) (lf 17047576702))) (node (node (lf 110512261111941) (lf 101716973625493) (lf 4501428942933745877018) (lf 3195173)) (node (lf 1543675913) (lf 139100905906333) (lf 9076870068535266394278) (lf 11275468840)) (node (lf 30239321546759) (lf 127007486189767) (lf 131407143362735) (lf 116560312827956)) (node (lf 15906218149) (lf 62127843434569) (lf 16443547861) (lf 15906218149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa9e15385d3055d 0xa1e14385cb0521 0x5a606b816905f2 0x194a157c25f0555) (w 0x1fa618687e78c26 0x1fae31885b70879 0xc4e189831903c5 0x190e32385c50c85)) (q (w 0x17dc323c0cb04f1 0x12a423047ed84a6 0x16f414c47ef8c0e 0x171c27347f189ea) (w 0x5ec14a44e189c2 0x1a540ac81d10616 0x19ac333866d0cfa 0x1942273c0090cca))) (q (q (w 0x175c32c47f38abe 0xf41b347f58ba2 0x18f4223844b0a8a 0x10a621485fb0c3e) (w 0x46409082c9022d 0x1fe62dc82968fef 0x172422447fb8ca6 0x94c14b444988a2)) (q (w 0x17ec30e863c88a3 0x1ffe30384648ffb 0x11a2400c6130c69 0xdf4231c4630ba2) (w 0x12ec27844698942 0x201630e86409007 0x2012403c6f70d81 0x140a404c2f10bfa)))) (q (q (q (w 0x119a405c60b032e 0x184c327480d8702 0x2046129827a901f 0x111a221c5e90885) (w 0x184c328481386a2 0x205e30e863e902b 0x78a40cc15d03c5 0xc4c3e3481b847e)) (q (w 0x204240ec7490f82 0x84414a481f8bd6 0xd442244211842a 0x20862978644842b) (w 0x9d613e85b304e9 0x1dfa13ec5450c85 0x1b1a411c5fd0bf6 0x7441d886990dba))) (q (q (w 0x209e0ca82ac904b 0x354414c2630515 0x20b612583289057 0x20be2fe82f10c81) (w 0x1a6e0e886750d35 0xcaa418c4270895 0x16f42674833862e 0xbf42fe8640906b)) (q (w 0x20e631081e2906f 0x78a41dc5fb0895 0x152c321483d83e6 0xc6e18d81e2907f) (w 0x712420c4bb099d 0x190a421c13f0282 0x15142d148458a5e 0x17442ef82ac908f))))) (q (q (q (q (w 0x212e30f84869093 0x742426c5bf0881 0x157c32a46998d32 0x10c40858486909f) (w 0x12ec2af84f08217 0x214630782ac8863 0x214e0a081430e7a 0x9e242ac6270bc1)) (q (w 0x201c37548578b7e 0x1962375c56d0762 0x1bcc33548078c3a 0x216e004869510b3) (w 0x137427181ff0ab1 0x7e40ff81c890bb 0xbec0f1485f8ab2 0x2164361486185d2))) (q (q (w 0xa3242cc3b10012 0x94c13b48199032 0x219637986c290c7 0xa52433c5b50999) (w 0x23c04f486984a6 0xbac17f81e2813f 0x21ae0a784ce85d7 0x2f2339c6750ce5)) (q (w 0x16ec265467584c6 0x1782437c43d10db 0x21c6216862704ca 0x6ba414c0d11051) (w 0x184c3184873829e 0x21de30f85e090eb 0xcaa43cc30d0ca5 0x14c43cc487b8622)))) (q (q (q (w 0x7e42d1487d8f26 0x18940f1487f8b56 0x220e1a0843c9103 0x19ae336866b0011) (w 0xca2336c5ef0c69 0x10fa442c2210436 0xcb2443c27b0b7e 0x156a444c2210436)) (q (w 0x222e2d285ab07ae 0xe5a42ac42d10a9 0xd043c0488d80e2 0xd043c7488f8efa) (w 0xf4431848918f26 0x225612f82889127 0x194244bc25f0f09 0x32c40848998602))) (q (q (w 0x216e42d81d09023 0x9e244dc5b904f1 0x1a540e8489d8bde 0x227e2de82948d2b) (w 0x228621f85b70c61 0xec2451c5b50995 0xb840f146c38d86 0x17641658818914b)) (q (w 0x16dc31a48198a5a 0x154c26f48a7887a 0x22ae426827a9153 0x7ec14548ad8bee) (w 0x17dc065827a915f 0x22ce065871c9163 0x1bfa45ac0b904d1 0x154426f48b780e2)))))) (q (q (q (q (q (w 0x22ee078829a9173 0x2245ec5b90ca5 0x22ea332c6670cca 0xb5c1934667861a) (w 0x14b444048bf845a 0x4dc09d88b09103 0x230e30e865a9183 0xa62462c3010535)) (q (w 0xd8427148c784a6 0x17b429886309193 0x23360a781b09197 0x1122467c08d0145) (w 0x1c446648d186c2 0x2356213846491a7 0x235e16982d10bc1 0x236629c82db0c65))) (q (q (w 0x1102452c2ed1149 0xf6c26f48db8b6e 0xcec22448dd89c6 0x9ec2de84cc91bf) (w 0x16ac1eb85a491c3 0x2396111809a91c7 0x2292473c0710365 0x23a6197832b0476)) (q (w 0xcac19882450625 0x17640f9828891d7 0x193a0f9c1f90c7e 0x105c28f48ed8abe) (w 0x23be23883a70752 0x78a478c08d0241 0x7d412748f38afa 0x23d6197832b043e)))) (q (q (q (w 0x118247bc4a108c1 0x119a47cc42d093a 0x183c07b88fb885e 0x23fe251865c91fb) (w 0x1c1a480c60f062e 0x1f74452490380e2 0xbcc0f1490585e2 0xcec272490785c6)) (q (w 0x242e2f984409213 0xa22486c4bb09e5 0x243e0eb826102e6 0x244602f80610559) (w 0x161a489c147050d 0x15ac412491587ea 0x12fc27f49178ad2 0x246e2af890c9233))) (q (q (w 0x241a48ec55f09e5 0x247e1978331062a 0x8f40f1890710f5 0x13c243dc91f048e) (w 0x103c25b49218b6a 0x102c25084b49247 0x249e20984b6924b 0x18ca494c49d0961)) (q (w 0xdb4283492b8a62 0x24be1fe84b6925b 0xcba498c53109a5 0x91419849338436) (w 0x23a418c8313114a 0xc5412381e2926b 0x24de19583310622 0x78a400c5e51001))))) (q (q (q (q (w 0xc5c15449398622 0x11b446a493b8c12 0xbc018828691ab 0x24fe2ae84fc927b) (w 0x1f12489c0bf1225 0x6824a0c5e50bd2 0x250e11082a500ba 0x140a41ec21d1079)) (q (w 0x98441e494580ae 0xa46198828b0522 0x1f9a4a3c36d0731 0x157c4074949892a) (w 0x171c2ee82889297 0x253e3058506929b 0x16aa4a8c3d7096d 0x224a9c515082e))) (q (q (w 0x181427f46738ce6 0x255e24e846292ab 0x140a4acc4a308c5 0x256e25f85090c16) (w 0x257616b83010655 0xaa24afc23d1149 0xab24b0c3151266 0xc544524963833e)) (q (w 0xc6a4b2c331065e 0x5b4146431b863a 0x157432d431d8c02 0x25a611282a892cf) (w 0x97c15782210559 0x25b630682ae92d7 0x1f9a4b7c3850755 0x22bc14649718602)))) (q (q (q (w 0x1ffe25187fe915f 0x4824b9c55f0b2d 0x12ec27a4975806e 0xc5c30482ae92ef) (w 0x25ee440865a92f3 0x386009800b01c1 0x25f617a82e503c5 0x22024bfc4bf09f9)) (q (w 0x2606330865d0aee 0x184414b83010cb9 0x219435849838b72 0x24da432c34d0762) (w 0xcc249bc96512be 0x13924afc2ed048e 0x18fa4b2c63d0baa 0xa2c14885d90a4e))) (q (q (w 0x1982148c2f10656 0x1f3a32fc65f0b9a 0x5ca330c7b90682 0x239201bc03703fa) (w 0x5044a1405b80b6 0xde09f803691cb 0x18a2134c14304d1 0x14a42c446298a5a)) (q (w 0x160629485808b13 0x160a2c2c5290b09 0xcd41c645838a52 0x130619c84c0871b) (w 0xdaa1b1c33306c5 0xccc1b2436b8666 0xd9e199836686cb 0x11a21b4c33306d1))))))) (q (q (q (q (q (q (w 0x5040d0446988e2 0x6960a081a48343 0x161a0d1c1410345 0x149c2ab45878a52) (w 0x156629385588aaf 0x5ca2adc5270ab5 0x4fc0b74173827e 0x5d609f817482df)) (q (w 0x5c20bbc13f02ed 0xb4445a4171827e 0x250e1598978916b 0x245241ec13f1079) (w 0x4e40c449158a52 0x63e09c818e8313 0x6320c5c1390315 0x4ec12e418d8272))) (q (q (w 0x55e09b815684bb 0x56a0acc13702b1 0x17dc408415b826e 0x22e62fc88b89023) (w 0x21aa464c5ff1191 0x17e44b2486b8bea 0x7ce17d81f292cb 0x217a40cc5c51031)) (q (w 0x77c487485f8a4e 0x10a61e08428921f 0x22273c13709cd 0x19a400446718ce2) (w 0x2633780088cd3 0x742337c69103a1 0x1a5c0e846918d26 0x976351825c83a3)))) (q (q (q (w 0xec2349c6bf0761 0x1b141d846978d82 0x1afe36383b08d47 0x10921d8c6c90761) (w 0x1b8425e44258da2 0x1b1637284bc8d83 0x12f2363c6df0979 0x1bd434344bd8dc6)) (q (w 0x1ade37a86b68d0f 0x1a4a337c6f50cdd 0x1bdc33f46938dea 0x19a637b86688cff) (w 0x1a5a348c6f70d21 0x1bdc36346978dee 0x1a0637986808d8f 0x1ac2345c6f30d15))) (q (q (w 0x1bcc35d46b18de6 0x976379825c8d77 0x22360c6f30d81 0x1bbc0e840098dde) (w 0x1a8e37786a283a3 0x1b5a359c6dd0d65 0x1b7433846c98dba 0x1afe36e86be8ce3)) (q (w 0x1a3a342c6ad0d09 0x1ab433c468f8d5a 0x1ab63d3801c8cf3 0x721ddc3bb0039) (w 0xccc00e4337866e 0x1b4639f801c8667 0x7219ac3350039 0xed400e43398672))))) (q (q (q (q (w 0xf061e0801c876b 0x7236bc7670039 0x1e7c00e46dd8f46 0x1b863d0801c8dbf) (w 0x72371c7ab0039 0x1ea400e46e58f5a 0x1bce3c6801c8ddf 0x7237ac7a50039)) (q (w 0x1c1400e46f78ef6 0x76390801c8e0b 0xf1200dc01b0789 0x441e247218e82) (w 0x5e00b83c48023 0x1ab21e2c7550e41 0x51426046ad8eaa 0x1c860a188b48983))) (q (q (w 0xce2368c1350da1 0x4f43624339828a 0x12f609e84bc8d8b 0x1b02363c13d0d8d) (w 0x1cd436b46c1827a 0x1b763a686dc8daf 0x1b8236fc7450dbd 0x1d7437146e18e92)) (q (w 0x1b963b086e48dc7 0x1bca377c7590ddd 0x1d4437a46f38e7a 0x1bde39c86f68deb) (w 0x7237ec6fd0e09 0x17f40f9401d8e32 0x10a61db842883e7 0x2382382c5bd04f5)))) (q (q (q (w 0x53c269473f829e 0x53c41a82768e83 0x95c12a885a8eab 0x9d413c814d0ecf) (w 0x1d562fa87548ef7 0x24aa3c6c5f11255 0x1834281479f8bda 0x151c20985a28f43)) (q (w 0x155c10086408f47 0x1e9e12982788f4b 0x1ea63c3855f0f05 0x1eae3e883410f75) (w 0x18f23d6c1630519 0x17ac3c047a58f4a 0x65c27f48358bce 0x53c2fa8276916b))) (q (q (w 0x8ec122893891c3 0xcba495c3310656 0x25f411d8939862a 0x16e447049799256) (w 0x1574328478d8f1a 0x23862ea86110a0e 0xa224c2c3fd014d 0x243c13089878076)) (q (w 0x7cc10e81e3121f 0x7ce14883310656 0x17b426685b50c61 0x108c21088588523) (w 0xa1c0a384ce90b3 0x110c21e80bf0b76 0x213413c49898be6 0x19040fc88389317)))))) (q (q (q (q (q (w 0x16e444e48398c86 0x60c42d466d8cda 0x187432e485b82fa 0xbc42fe81f2913b) (w 0xec0ff817283e7 0x19042ec82890516 0x243c145498d8c86 0x8ec0f1490f84c2)) (q (w 0x3b4335498f848a 0x264e07882969323 0x12ec2af818109e5 0x265e06886e0932b) (w 0x24324ccc5d708cd 0x3c43fd499b8302 0x4dc0d747fb861a 0x1b9c2a1499d8272))) (q (q (w 0x108421f499f8d7e 0x3b412d82969343 0x269605f84409347 0x110a4d3c6071139) (w 0xacc44a49a98056 0x26b631086409357 0x194a33dc0090cf5 0x60427a49af892a)) (q (w 0x112a4d9c4bb1363 0xdf43f749b581b6 0x1c41a0839a8fdf 0x4400b86e4936f) (w 0x1f405349b98fbe 0xacc155407d8116 0x26f618386529377 0x1d2a21ac4350b81)))) (q (q (q (w 0x26fe09b813d099a 0x1b924c8c0f31321 0x14c426549c181f2 0x2716309879e9387) (w 0xb724e3c7c50f7a 0xb0c33789c98d4a 0xcb2161c6390c62 0xe41b349cb8602)) (q (w 0x113c4e7c3dd139b 0x274630180db0242 0x18d24e9c2590b81 0x181c33149d58c2e) (w 0x158c0be84f293af 0x82c106865093b3 0x277634b86cc93b7 0x277e11a866f0d39))) (q (q (w 0x11824f0c3050529 0x27824f1c60b0702 0xacc14549e184b2 0xbb44c049e584be) (w 0x279e15983170652 0x27a607c80f70dc5 0x27ae29e834710dd 0x14f41e488a30c61)) (q (w 0x33e33d80ce93db 0x243233dc04b09e9 0x13324f7c20d0412 0x27ce2f389f18976) (w 0x27d617882ef0e5d 0x27de2fe82f113c9 0xd2a33dc0490cf5 0xc0414a49f98792))))) (q (q (q (q (w 0x27f62b785aa93f7 0x6c24ffc4bb0995 0xbc444a4a0180e2 0x134a501c2b30bfa) (w 0x1902502c3cf07a6 0x28261478a078bb2 0x132a505c5fd05e2 0x27d41434a0d8b7a)) (q (w 0xf4c26549f58566 0x28262fe8a08941f 0x1f12508c56f0cbd 0xe0427e4a138c06) (w 0x285e2b7850f142b 0x113a50cc4bb0cf5 0x1c41cc4a1b884e 0x287e0f48632943b))) (q (q (w 0x13142e04a218a7e 0x228e4518632898b 0xcca4ddc25f1375 0x219c5104a23807e) (w 0x67415848678a7e 0x6c00b86dc9443 0x1ac0da4a258022 0x11bc4064a2782a2)) (q (w 0x17f45094a29884e 0x28ae30789ba9427 0x2412516c0dd0dc5 0x1412482c2f10eba) (w 0x45a517c6070ade 0xdc0b9811f001a 0x109c06d844e806f 0x288e09f8a229463)))) (q (q (q (w 0x28ce158806108d5 0x28d6074849508c5 0x21be1e483cd10dd 0x28de38a824d0fc5) (w 0xa6251cc61b0ca1 0x153440b4a3b81e2 0xcd240bc5fd05f6 0xf343f54a3d8036)) (q (w 0x1b9c2a04a3f8792 0x1bc42b646e78d7e 0x290635d86c28de3 0x13fa521c6150c69) (w 0x2602522c573033a 0x182418b89e7048e 0x11ac2ed84fc93cf 0x291e28783810ade))) (q (q (w 0x13f447285d50cc5 0x182c2b78a2f148e 0x3e42334a2f8702 0x6c2523c60f0706) (w 0x108421e4a4982f2 0x293618989809497 0x91c11e831312f5 0xd161a2839692f7)) (q (w 0x180c17780db13c9 0x29460c081b0949f 0x13d2517c50f145d 0x60425d899b07d2) (w 0x11bc21389e294a7 0x295e1c083aa94ab 0x112a52cc08b0145 0x188431f4a5b81aa)))))))) (q (q (q (q (q (q (q (w 0x118402f80fa94bb 0x441b34a5f88ca 0x1f7c00d89b894c3 0x298e1b6888c9373) (w 0x2996123823d03c5 0x299e29686590fbd 0x29a60a1813f0511 0xc4a533c52914cd)) (q (w 0x1ae41bd4817902e 0x3a41b6846a94d7 0x262416b88a694db 0x36c06e801c914f) (w 0x29be12683309313 0x29c638c82ef14d1 0x28f61be83831479 0x1f6c00d80170ddd))) (q (q (w 0x29d61e484ca94e7 0xeaa53bc0d50669 0x3544c44a798812 0x13f411281a09313) (w 0x14ac2604a7b8a06 0xeac01983a48983 0x29fe1b583a494fb 0x16124c3c9870515)) (q (w 0x269c4038a818452 0x118c074829a9507 0x2a1e06b828e950b 0x2a261c180f908c5) (w 0xdea545c42f066d 0x4ec14c4a8d8d7a 0x132a547c0f10272 0x2a462f6833f0a7a)))) (q (q (q (w 0xdea549c68102ad 0x2a561cd839500ce 0xa624f5c5ed13d5 0xf842784a97830e) (w 0x17b44534a9987ca 0x29401680a2914f 0x2a6e0f78156805b 0x45a50bc607142d)) (q (w 0x101c25a4a9d816a 0x2a862988596953f 0x229a551c5450c79 0x18344b148a78682) (w 0x228e2f688a292c7 0x25ea552c3410a62 0xe5a4bdc6050ade 0x15c1c64aa78682))) (q (q (w 0x2aa623284670942 0x132a4a2c0551289 0xfcc1c64aab8a5e 0xdbc27843f388ca) (w 0x136c0b94aad8ac2 0x1abc1a644db807e 0x5ac26f4aaf8cca 0x17cc4414ab18a92)) (q (w 0x2ace25f84de9107 0x119a4b4c22912d1 0x1740d14ab5884e 0x2ae61168596956f) (w 0x1b0a4e1c5ed1385 0x109c2234abb8d02 0x19744b48880957b 0x111a55fc31b0cbe))))) (q (q (q (q (w 0x20c2560c47306ae 0xc4441e483188da 0x105c2d6483d912a 0x2b1606b831c9587) (w 0x1102563c0f91569 0x128454f4ac990da 0x2b2e20b84b4953f 0x11f421f4acd88e2)) (q (w 0x4ec14a4acf88ee 0xc0440a4ad18272 0x32c2204ad38aba 0x111c01e844a95ab) (w 0x2b6612985c095af 0x112256dc4710959 0x112a56ec0d906b2 0x13fa56fc4650b86))) (q (q (w 0x106c2594ae18c16 0xdfe1bf84fc95c7 0x1962572c6050af6 0x12ba573c6050ade) (w 0x2443fb4ae987fa 0x1fde3058a148123 0x197a0dbc1b709fd 0x119a575c575094a)) (q (w 0xbdc3214aed8c16 0x2036305880c95df 0x1132578c2f70c81 0x146c0e04af386ae) (w 0x29fa57ac24b0572 0x105c238854b14fa 0xbd431f4a7f9586 0xa5a57bc5f90c3a)))) (q (q (q (w 0x2bda57cc0f10602 0x103425a4af78aa2 0x2bf6129899295f7 0xb4e16982cd0cb9) (w 0x45a57fc30d15f9 0x1192169c2d3085a 0x137a02fc46100be 0xd942714b018a8a)) (q (w 0x15142a583669607 0x1964540865c960b 0x2c1e1ab84dc9503 0x2c2612985f104f1) (w 0x204a579c5ff15e5 0x2c2e213846f0bf6 0x17a551c5f91545 0x190a586c5cd0bae))) (q (q (w 0x2fc579495192a2 0x2c3e20984ae95e7 0x2b32588c40f095d 0x157c40a4b138946) (w 0x2c5e177811a962b 0x297258cc42b0895 0x12744254a5d8a8a 0xfbc1f8865e9097)) (q (w 0x2c7602f83349637 0x2c7e22385d70c79 0x2c862fd83d507ae 0x1562591c15b0369) (w 0x23c0534b258402 0x2ca617e827c964f 0x1482595c14709c1 0xd5c55e4b2d834e)))))) (q (q (q (q (q (w 0x2cbe2168464957b 0xeb2598c61d1201 0xff42594b33882e 0xac259bc495166b) (w 0xc5c1534b398c1e 0x2cf62fd84469677 0x196259fc1970559 0x1a2c0c74b418946)) (q (w 0x2d1617e828e9687 0xe9453e83db06d5 0x4400d86e0968f 0x2a2a5a4c7c1002e) (w 0x182c23184650716 0x2d3604781189697 0x206a5a7c21f0b0d 0x1834154481b846e))) (q (q (w 0x2d4e30284fc96a3 0x2d561e984770761 0x2092514c60b1451 0x5ba5abc3050616) (w 0x12fc4054b59807e 0x314066867296b7 0x212e216884a96bb 0x18f410082c703c5)) (q (w 0x4453942c78c82 0x1d9c13c4a738fb6 0x2af62ff8abc8ecf 0x18e25adc50d16b5) (w 0xfe42c24b5f83de 0x2d7c13b4b618456 0x17644b04b5f85b6 0xa2c05786d096c7)))) (q (q (q (w 0x1d2c29889be96cb 0x1d5c48e874e96cf 0x4e428a850b16d3 0x4e45004b6b827a) (w 0x145c5b44b6d826e 0x1d0c5b687330a1a 0x2da609e813916d6 0xdb4031833b11dd)) (q (w 0x1ccc3a784f50362 0x1d0c3ab851b0a1e 0x26fc26783410a62 0x4dc09c8b690e96) (w 0xde2477c5e5027a 0x1d3c27984f50ad2 0x1d5c357850f0d6e 0x133c29e85310696))) (q (q (w 0x4e45b4874b137e 0x4f409b80070006 0xe477838f0bca 0x1e30180dd0f59) (w 0x3544b588190515 0xad4301825f01ee 0x3e441346b78c1e 0x1c35b86d10f5b)) (q (w 0x1444260860f0bc2 0x14c43998757056a 0x1d2c5b689bf083e 0xc3a18b690b82) (w 0x184c47787470c06 0x97c09e81350276 0x2db43a140038bca 0x13060ca86d0800f))))) (q (q (q (q (w 0x1d4c09a89350df5 0xe001875f0566 0x1c5a35bc98716c9 0x25e437d481985de) (w 0x1d6c1598753026a 0x34438b40038006 0x1b4406b8716904f 0xab40ca882711df)) (q (w 0x712413c2b504be 0x20f249ac163005e 0x7140e382850506 0xa9449a86d100a6) (w 0x2bc15a80030ea6 0xaa402e88ee838b 0x97c41380af038a 0x7020e2c60f056a))) (q (q (w 0x3dc10e86d102c6 0xc0c8896b0552 0x97c30782b50f5a 0xaa405a84c0850b) (w 0x78c18882d5055e 0x170c2e2816302ba 0x4d4452828b050e 0x71415a825f0ea6)) (q (w 0x206414541c5850a 0x169a142c25f0b86 0x14bc2988757082e 0x67410d874f13e6) (w 0x27dc18a875b0552 0x1d2c4b48003026e 0x3e407b86d1063a 0x1c12f828512d6)))) (q (q (q (w 0x2462003c1c50e66 0xc541544285833a 0x1306306819d055f 0x1c057819b11dd) (w 0x183c12f82af12d6 0x3e435b40078566 0x66e0f183111376 0x66a157c4f30e9d)) (q (w 0xacc45289ab02d6 0x97c3a981350c02 0xeb2003c60f000e 0x133c19d841908e2) (w 0x1bec003874b0bce 0x6c40318b6d0e86 0xc09e81370272 0x1b42001c1c50e66))) (q (q (w 0x1e00880170036 0xe0018a8f0e75 0x230a0cdc16b1171 0xb5c32241c58c0a) (w 0x169e25f8a14875b 0xd92322c3d10729 0x175c23546b787b6 0x1bee24a88ec8da3)) (q (w 0x206609e81391239 0x1702413c5e516cd 0xb5c42248b98842 0xf7c101855691df) (w 0x4dc09d827a9233 0x24d60018737123b 0x9da4fbc0bf11bd 0x2a3e1968a1585ae))))))) (q (q (q (q (q (q (w 0x12da5b2c57712f9 0x11cc25b43ef87de 0x18341424b67882e 0x1cdc2f589be850b) (w 0x1d4c00349bf8006 0x1cdc2f5891c800f 0x23043a3491d8006 0x15e41ea800696d3)) (q (w 0x5bc11c85a50b5a 0xbac26f84dd007e 0x9f42ea861f05fe 0x1d4c09a85451546) (w 0x285217fc5f90006 0x1cdc2f581370276 0x15fc27e45798006 0x153c0f18007070e))) (q (q (w 0x1d3c2bc86430aa2 0x188430f875f1032 0x4d42e685d50c3a 0x1e17f87570ea6) (w 0x17e40038a150c81 0x1cdc2f581370276 0xcec26840078006 0x1d1c21385fb089e)) (q (w 0x4dc49a80bf0196 0xc39b85eb027a 0x1d2c2bc86430a5e 0x104c2d64007800e) (w 0x1c38b42ff8a96 0x133c286874a800f 0x11bc3a18b6d0e66 0x17ec50d844b0676)))) (q (q (q (w 0x2fc0658747084e 0x17ac09e8137123a 0x134600380030e6e 0x1ff429784d7137d) (w 0x1d1c3af85fb1436 0x24740658819017e 0x1d5c00380030e6e 0x112a003c4d10e9e)) (q (w 0x134621385fb08da 0x190c13e852f137d 0x4dc09d827705ae 0xc39b80070bd6) (w 0x135e17b883e800f 0x2732003c0070eb5 0x48422485ff0826 0x11b422584b716ce))) (q (q (w 0x1c5c16b88c10e8e 0x4ec2f5813704ee 0x273a2bcc0030e6e 0x112c09084490bfe) (w 0xadc568873a8e87 0x92c19683310602 0x170420f85788e97 0x4f400187370bd6)) (q (w 0x2fc09d80070c26 0xc39b85eb126a 0x8b44ce87328af3 0xc0416b832d0e96) (w 0x4dc09d8ad104ee 0x1cce00187370bd6 0x4ec3128a65151d 0x17ac09b8753026a))))) (q (q (q (q (w 0x1cec18b80030e6e 0x4d62bc875f0e66 0x196c2ae856f055d 0x1ccc39d8317026a) (w 0x1d7c303813d0272 0xb5c19541358af2 0x9ec57988268273 0x1cdc2f581370276)) (q (w 0x4d43ab80070006 0xb5c3a14007884e 0x1d1c213800704ee 0x24d405f80cb0e2e) (w 0x1cdc2f581370276 0x11b45b440078006 0xe0018737000e 0x28c2003c46f1579))) (q (q (w 0x17fc56041358c06 0x4ee2388a9e826f 0x2b1a09ec5f914b9 0x183c3d642af8c1e) (w 0x1c5e2fa87408af3 0x27aa399c60314b5 0xacc49b47378916 0x1d062fb898a8e77)) (q (w 0x2a0a3a3c5f310dd 0x17f44c6474b8c0e 0xb4e2e882d28e9f 0x23822e8c5f50e7d) (w 0x17b44f6473f8b9a 0x1d5e2f78a3e8ea7 0x2afa3adc1e710cd 0x2c044475f8c12)))) (q (q (q (w 0x340734087810e 0x173c282408981c6 0x10ac39940e38a02 0x14062f587a681cf) (w 0xb4a282c3cb0e8d 0xf2c3a942d38176 0x1d1e24587568e67 0x23ea3a9c5ed0eb5)) (q (w 0x53c40f4757815e 0x1e9e0ae8a028eb7 0x190c3d6c9190241 0x20662f582788ffb) (w 0x6c2413c15504f5 0x2aba433c18300ca 0x60414c486f8006 0x238630f88369183))) (q (q (w 0x12da47dc3db0c85 0x17d413d49198832 0xafc1608294923b 0x227e44f84f2926b) (w 0x2892105c20d0416 0xbec32149378f96 0x16c421f42fb8a9a 0x1140c4498b8b76)) (q (w 0x1c162d88704931b 0x112a4cec0dd14ed 0x26764ce844f073e 0x26fe303842d08d5) (w 0x21bc1d884890879 0x10f24e6c0030ce6 0x56a4e7c48b1126 0x14a447949eb83ce)))))) (q (q (q (q (q (w 0x1bf2479c6050a0e 0x1c3c00b80110036 0xfbe1f784b093db 0x285630384a308d5) (w 0x166250dc4130965 0x2cf2512c2090426 0x65c49d4a3188da 0x10ec38b4a3f856e)) (q (w 0x53c29882910ba2 0x11f623e842494b7 0x297602e806108c5 0x15e029805708c5) (w 0x13341e885351049 0x23e21e8c003099e 0x194253bc60b0702 0x9543234a838ff2))) (q (q (w 0x105420680108c8f 0x1e942a8863c951f 0x245e0018916953f 0x216a3bdc0030ef5) (w 0xc332485b8006 0x2600180088ccb 0x2162334c0030cd1 0xc33948598006)) (q (w 0x19ae001866a8ce7 0x1a62338c0030ce1 0xc34d46998006 0x1a5600186948d37) (w 0x1a42337c0030cdd 0xc0e846918006 0xb0e00182c283a3 0x277a412c0031049)))) (q (q (q (w 0xc06749df8006 0x26460018990819f 0x1d9a557c00316ad 0xc5ae47678006) (w 0x2af606986d68007 0xcfe412833f0995 0x2afe338868d0319 0x1a622d3c50b0b4d)) (q (w 0xdcc27a4ac18ce2 0x15b433586ec958f 0x65c28684fe8adb 0x199433b46ed897e) (w 0x19c4341467780e6 0x1a2c0c44ad182b2 0x19cc1d841898d2a 0x2d5e483833095e7))) (q (q (w 0x2d7614c85bd09e5 0x14bc55c4b698302 0x183c07b84649573 0x53c13d4b6b885e) (w 0x230e5b288c296db 0x2d960e380310381 0x4825b7c0cb0e49 0x12325b8c2030402)) (q (w 0x2b425b9c6930da6 0x2b4613b8279004e 0x2dd610081f90659 0x209440a821310d1) (w 0xb642458489155e 0xf8c2ca4b7785b6 0x19aa5bcc5650c9e 0xad444a4b7b81de))))) (q (q (q (q (w 0x6641c5850296fb 0xcf457941998c16 0x2cfe3068b3e95e7 0xd64224802f074d) (w 0x24b60bc892c96ff 0x1f6a5c0c5270c85 0x1f74387824d14b6 0x27b25c1c3211702)) (q (w 0x2e1e3b88b858492 0xf0c1df83b91706 0x14a428587f69707 0x2e0c3e58b898a56) (w 0x14b42fc863e9707 0xee44f64b8b8a4e 0x239a5c6c3c3077e 0x14ac2948a1d125a))) (q (q (w 0xff430587710f6a 0x2e3412484b7045a 0x18343764b839706 0x17fc2858b06971b) (w 0x18fa583c52b0a4e 0x2e3e293852d0bf6 0x3a418fc7ff063d 0x7743cb8253052e)) (q (w 0x1ffe2e4830103c2 0xc5c3ef89490961 0xc7a3ffc3010ffe 0x7840ee8269016e) (w 0x1f7c4a48464816f 0x178405b83170546 0x14b43ff860b084e 0x1f7413583010a56)))) (q (q (q (w 0xc845c187c1171e 0x14ac29487f6816f 0x84c33786ae84d3 0x165c012843b13f2) (w 0x6d42e884d30b36 0xb6c16c829110e6 0x53c2f585310f1a 0xa8c32187dc8547)) (q (w 0x142c28789370fb6 0xefc1dc877104d2 0x9a61c785270786 0x8b413485130fed) (w 0x9a6190852b0a52 0x2e1218fc60d1169 0x1e361dc83c3077e 0x27b23ffc3211701))) (q (q (w 0xefc1dc88b5849a 0x115453349498786 0x1f9c24a84b293db 0xdb41cc83fd13da) (w 0xc0429585290a0e 0x1ed40d981790c16 0x1ed405b822d00e2 0x1f743c6877104d2)) (q (w 0x142427f40b78ffe 0x27b60a781b484d3 0x6da45ac8b50fb5 0x6de29585290376) (w 0x6ee27f806109f9 0x113451181b709b6 0xa2c2e985df04c6 0x14ac29481d9050e))))))))) (q (q (q (q (q (q (q (q (w 0x14a40dd41b78c06 0x36c39541d98a56 0xc8c190846d036e 0x141a0dbc0b70f0a) (w 0x14ac294819f1222 0x132416e863289b7 0x24dc3ee84410296 0x18042fe80bf0d4e)) (q (w 0x8c14482870cd6 0x16fc12c825b028e 0xa540d781b30b72 0x8b40bc81b90ee2) (w 0x1e141e183bf0772 0x141a4fcc7970bd2 0x136c4fc8a678716 0x14ac294804303b2))) (q (q (w 0xe520ecc7c10602 0x180449b8341166a 0x1ed422a84530bc2 0xefc1dc852d0746) (w 0x114e1b6852b0786 0x24dc1a0892f0729 0xefc1dc83c30c02 0xe0426dc36d0f6a)) (q (w 0x178405986ac925f 0x14ac29689870516 0x141c0dc81a093f3 0x14ac0ee8529125e) (w 0x1fdc26d492f8526 0x14ac294892f09fa 0x2dc3c281b70f82 0x13fc2298506925f)))) (q (q (q (w 0x682229c52b0a52 0xa4c49784530f1a 0x7644fc87c103ba 0x1e141918321036e) (w 0x1c43da492f816e 0x65c3b884710366 0x1192229c45302f2 0xe8426d4b83892a)) (q (w 0xa9425a846109fe 0x114c3f384951706 0x24bc3cb83170fbe 0x27e42e485fd0fba) (w 0x14ac294822d03b2 0x1e1419083230602 0x182c0db87c1016e 0x1e5c1288af8836f))) (q (q (w 0x2dc3c281b704be 0x14b42fe863e816f 0x60414a41b78a4e 0x114e0c081b283b3) (w 0x22ea0ecc25303b1 0xc045c384b58302 0xc5c3cb80b70fa6 0x136e1dc83bf0786)) (q (w 0x22d245dc25f0bc1 0xc0426d87df162a 0x1f4c1dc83bf0786 0x2de3ff87dd016e) (w 0x242226dc497122d 0x6d41cd87ff828e 0x18fa45ac52b0a4e 0x17ac3ee878505e2))))) (q (q (q (q (w 0x18fe293852d0bca 0x3a4497c0cb0209 0x604154879693f3 0x27742014b8382f2) (w 0x2e3e17b872a970f 0x14b45c8c6070cb5 0x2cdc3274b938a52 0x1f7c2af86130b32)) (q (w 0x2e3c3ee8b379726 0x2cdc3ed4b958656 0x2e541928b8b0fba 0x25243ed80b7045a) (w 0x14e441243258f96 0x14a405b8b90966f 0xc3414d4b8b8a5a 0x10c25cac1811723))) (q (q (w 0x1f6c28f83ab06da 0x1c3c3da824d0832 0x1dc4274806300e2 0x2e2c3ef83250986) (w 0x183c12f8b829717 0x2e0c22987969707 0x6d40d9814f0f0a 0x1ed42388b8a9707)) (q (w 0x2e0c5c5c77100e2 0xc943b880b7045a 0x53c15987849707 0x114c0da8797172f) (w 0xc943b8822d1716 0x2adc15543259706 0x178c31f4ab78552 0xee45c283248bc7)))) (q (q (q (w 0x2d42192c3c3077e 0x6d40bc814f112e 0x181432d463f8366 0x1f4c29587f6912f) (w 0x1dc25c1c529064a 0x2b823c6ca1d0f1a 0x9243b888e702f2 0x1f4c295822d0e1e)) (q (w 0x2e2e3da8529064a 0x65c5ccc8e70ee1 0x2e6e30684ff02f2 0x2e6a5c1cb831715) (w 0x199a5c5c52b0a52 0x6e45cc4b9b82f2 0x11c428387b502f2 0x1f4c295822d0c16))) (q (q (w 0x2e665c18529064a 0xaec3e081390fd9 0x139430085ff0f0a 0x6d41cb81470676) (w 0x9243b8852500e2 0xe8c3da89490e1e 0x149c1168b9906da 0x2e0c05b87970a56)) (q (w 0x1ed43c683fd096e 0xc943e9836d0702 0x182c5cd85068273 0x225c3ef852b0a52) (w 0x14a405b83250fa6 0x1c445a478d8a5a 0x4e43c68796916b 0x1f7416b89c48273)))))) (q (q (q (q (q (w 0x280c15988950f1b 0x6bc43981470f0a 0x17f43c6832a912b 0x21cc44a87850566) (w 0x143c28587db126e 0x1dc40d980710f6a 0xee411681790372 0x225c3ef83c3077e)) (q (w 0x14a405b83250fa6 0xe8425b41b98a5a 0x27e43e043a18746 0x18042ff82b10f0a) (w 0x51c19d84e50b96 0x149403881b5072e 0x149c11683a10f6a 0x14ac0dc850706da))) (q (q (w 0x2dc19287d30c1a 0x18fa0dcc7710a52 0x24dc48181b5172e 0x6e412685090a1e) (w 0x1f4c05b822d0ee2 0xee41df83c3064a 0xf0c5c281391706 0xe5a05bc3b9077e)) (q (w 0x149403881b50ffe 0x1dc429585270f6a 0x6e62448b868273 0xc9628283e51142) (w 0x1ed21d0c0f10209 0x24140db43a38b4e 0x13720dbc7dd03ba 0x1fa20eec4df16b2)))) (q (q (q (w 0xe3c29243b9892a 0x10f21dfc4c30546 0x2c419a450590b2 0x17ec31e463f807a) (w 0xc7a3c6c5270a5a 0x28c218fc52b0a52 0x109c56b47ff884e 0x32c3a048958bf6)) (q (w 0x14b42518662912f 0x7c426649058a52 0x181c5a0494983da 0xaa24fcc5290a5a) (w 0x17fc26f4a318b96 0xde433986bc9683 0x2e0e340869496b3 0x2e1630a84890c61))) (q (q (w 0x2e5e2e185d30511 0xe325ccc0710369 0x158c412406180c2 0x14c40a789f09737) (w 0x184c3194b9d8be2 0x1a36338868c973f 0x20925d0c14704e9 0x2a7408f4ba3857e)) (q (w 0x14d42998824974b 0x2ea6200859a974f 0x1c3a5d5c3010969 0x149c29485a90836) (w 0x1a523edc7db016e 0x1c44a34bad9322 0xc7c306877109fa 0x132a18fc52b0a52))))) (q (q (q (q (w 0x10fa54dc4cf1536 0xcf41a18baf90b2 0x2ece12a82769763 0xd2a4f0c9e113bd) (w 0xd043a04bb5818e 0x12245254bb78196 0x10125ddc3411773 0x30c082440593ba)) (q (w 0x5441a484ce93bb 0x133e5c78b8082a3 0xacc5c0c7e90f2d 0x2e3e3ed8a5b0f0a) (w 0xefc1518b8b0575 0x1f6c3b8858b04d6 0x1e145278b808547 0xc9c5c787c10546))) (q (q (w 0xb5c05b87e70602 0x1f74309879f0e56 0xa8e3ed8771099e 0x179403881030649) (w 0xe3c2928ae0864b 0xc940d981790372 0x1ccc151847716e6 0x14ac29485970b36)) (q (w 0x18c45bc84c30b16 0x1f742f286130a62 0xa8e3b887db099e 0xd2c1c78525063d) (w 0x17443cb8a050052 0x1fa452d814f0e2e 0x19bc35986a505ba 0x193c15f85910d32)))) (q (q (q (w 0x1e7c261858b0fce 0x179430985310c62 0x8c411784cf0fba 0xc7e3ed87710546) (w 0x1ed4192c41915b5 0xd2e3878b73136e 0x1e1414a8a4f0f2d 0x270c38b81a90b7a)) (q (w 0x122c1e78a050f82 0x2de42ca864d0696 0x18c423b84950e56 0x1f742f286130a62) (w 0x20521a5c7db099e 0x1ccc2c88825057e 0x8c418f84770696 0x2de43cf82a3045e))) (q (q (w 0x179430985310c62 0x1dc43ed84cf0fba 0x24340d489f08547 0x1f4c2af8973063f) (w 0x1f742f285310546 0xa8e3b887db099e 0xd2e24483071049 0x17fc1dfc8b50f69)) (q (w 0xd2c31a48b5960e 0x15942b386130bca 0x49423f434b8fb6 0xafc31788250842) (w 0x14dc45a87c10696 0x159c3f3859b0a72 0x1f6c309864f0aca 0x6d403881b88697))))))) (q (q (q (q (q (q (w 0xf2c244882503da 0x1343f4818e8373 0x137c34881390d12 0x1c40da814703da) (w 0x2c1c2ff87b511ce 0x18cc15f81b90f82 0x15941a5858d0c62 0x149c3f3864f0ace)) (q (w 0x184c2f2858b0a56 0x1dc43ed84cf0fba 0xd2e3e982a30f96 0x191a1dfcb89077d) (w 0x32c567882505b2 0x1f041df86010f0a 0x14e429b85670aca 0x1f6c2cd8599116a))) (q (q (w 0x4c440a43bf8bca 0x1794319858d116b 0x1f6c26787dd0c26 0x40c0658b22949f) (w 0x292c567867d0052 0x2eba014c8250cde 0x6cc03580650206 0x14e43178029041e)) (q (w 0x1f6c32682bf0b2e 0x1c408240298bca 0x10dc5c4812b0f6a 0x1afc16084bd0b82) (w 0x163431884770372 0x293c01488150ace 0xf8c30985e50e8e 0x1f743e587d3077e)))) (q (q (q (w 0x1702014c7db099e 0xdb44a741b984b6 0x6d40a384df0272 0x1ed4473807102f2) (w 0xa43e08b070bfe 0x149c29487d30696 0x1dc43ed858b0a56 0x2c52014c2a30f96)) (q (w 0xa409cc8ed0262 0x1f6c26787dd0c26 0x12242458ba28053 0x15942c786310c66) (w 0x184c2f287e70c9e 0x209418388148697 0x200431984770b1e 0xefe1a586130bca))) (q (q (w 0x18043cb860b1175 0x17043c28993083e 0x209425e82c105b2 0x163c31884770d7e) (w 0x14b41df8131102a 0x1f2c30985e50a56 0x8bc118834b0fa6 0xefe3ed84cf0fba)) (q (w 0xf9c50e860b0745 0x122c31843a38a52 0xe8c1df85371177 0x1f7430985e50696) (w 0x8c411787cb099e 0x253a1a5c7d30fb6 0x13940a381b102f2 0x28741cd836d0676))))) (q (q (q (q (w 0x2c1c2ff87b500e2 0x14a43e9834b0f82 0x4e43e5852b0a4e 0xa8c26787dd0c26) (w 0x4e63ed87710052 0x2054151c1310c9d 0x184c01481390b22 0xa63ed84cf0fba)) (q (w 0x2b3c35280cb05b9 0xe6a09cc8250cde 0x1064257434b80e2 0xefe10781b28747) (w 0x1a54352c17f0cd5 0x1ed64fc87de8ee3 0x11dc31840298052 0x180c2f04a4b8c2a))) (q (q (w 0x1ac3354a4f8f0a 0x2c8e0a681b0960f 0x2e0630b82d90c65 0x2dc5c4c2b7065d) (w 0xc343cb4b8b8052 0xc044fc87df1716 0x2e3e2b386949717 0x9e45d1c2d70c85)) (q (w 0x1e143e080cb117a 0x6dc2f1878d0fbe 0x1f742938b8b13f2 0x149e0f48824836f) (w 0x1e7c16b82b7064d 0x23b43e986ed0f96 0x1f6c01480b70a52 0xc0448287df0c26)))) (q (q (q (w 0x1f7a2f1c1b70c1e 0x6dc29687e71202 0x14e455745e38bc6 0x2004319848b0912) (w 0xec23c6c6130bca 0x18c434d84210a6e 0x32c5bb82db087e 0xb5c19382b90f0a)) (q (w 0xc0401480b70f1a 0xc2c30985e50fb6 0x1fa40db478d860a 0x2e4c3ef85e30f2e) (w 0xd044e145e38602 0x9441298a4e8fbf 0x109c46a80e9052e 0x1f7a295c52b0a5a))) (q (q (w 0x1f9c3da452d8976 0x2be20dbc5e3036e 0x133c3ee45e384a6 0x2dac02f86ac899f) (w 0xbbc19846ad8c1e 0x1a4434447dd8e56 0x24161e5859a8fbf 0xa405b82b90fb9)) (q (w 0x18c41e58594816f 0x182c3e947dd8a6e 0x1f045c58b150a56 0xb6c16c81388a57) (w 0x1bb43e587370f3e 0x2c542b385650fa6 0xa42948b8b0ca2 0x184c05b8785036e)))))) (q (q (q (q (q (w 0x183c3ed84cf0bca 0x22c06c81188273 0x1ab454e870f0e56 0x1f04236842711aa) (w 0xf0c0f0860f0272 0x56208cc1b7092a 0x19f4298862f1352 0xc2c3c6866f16f2)) (q (w 0x184c3ed8029034e 0x1f7c0c64139899e 0xa5c024856703c3 0x4e44348651162a) (w 0x204406582db05b2 0x184c01481a70fda 0x14ac12987db099e 0x6dc24a81190f2e))) (q (q (w 0x1f6c26780b70f0a 0x186c3f940298f6a 0x46606c88d0816f 0x13ca09cc41b0b51) (w 0x85c27941b78b6a 0x1c1443543c3841e 0x2092267c14f0682 0x33433545298412)) (q (w 0x1ab60a3881e8a57 0x1c161f583e30b31 0x1c3e06b80d10db9 0xd1e1a38a0f0879) (w 0x124223dc47b0b81 0x290a248c6a30daa 0x63a395c5e90912 0x1e160d881b50412)))) (q (q (q (w 0x1d3a3c6c9f50f35 0x27ac0d9474f85e2 0x18bc13a47978362 0xb7c0e886a88f6b) (w 0x1aa6095810483a3 0x173441c88890561 0xa42fc8641065a 0x143c20b83a48f83)) (q (w 0x1f4e12c86988f97 0x1f6e2a285150b59 0x1a523efc2f10661 0x67c28147f39686) (w 0xc540a081e290d7 0xa415582ad0622 0x8401381b48557 0x27ae202839a9353))) (q (q (w 0x16524fac60113c9 0x26f24fcc3e107d2 0x7ac0da49bd8c36 0x1f042fc8a06941f) (w 0x94c0a484e68f83 0xafc32944e7829e 0x12fc5a94a078c36 0x12f2521c5090ade)) (q (w 0x18241584a4f8d7e 0x8c41178694955f 0x122c24486c29687 0x2abe18b8aae9717) (w 0x8625c9c2d91765 0xf3c43742118422 0xcb210cc43f0882 0x53440f486f85ee))))) (q (q (q (q (w 0x16e43184baf819a 0x25965d089649767 0x2e862a2827d05ae 0x11dc24883d31209) (w 0xc5c44e49058e0a 0xaa25dec7930c12 0x9a25dfc1430282 0x9a630284bf0ade)) (q (w 0x2f0630483170cb9 0x13725e1c18109ed 0x15440b74bc58a12 0x2f1625f8bc4978f) (w 0x78a189c0290625 0xa444541e38052 0xbae01482ea9117 0x229242ec02910b9))) (q (q (w 0xa448348a58052 0x247e014891e920f 0xc6a39dc0290e75 0xa44be431b8052) (w 0x2186014886092fb 0x42474c02911d1 0xa40f940118052 0x24ae014892a83e7)) (q (w 0x20e2475c02911d5 0xa44c748398052 0x5e0148016931f 0x293200dc0290035) (w 0xa45304a4d8052 0x29960148a6494c3 0x25ea40bc029102d 0xa443d497b8052)))) (q (q (q (w 0x28f60148a3c90f7 0x25e23afc0290ebd 0xa441e49798052 0xb1e01482c6907b) (w 0x2a3a40dc0291035 0xa45ab4a8f8052 0xa601488c296af 0x1d42461c1ef02b5)) (q (w 0x1d343b0875904d2 0x7c42a04bc98282 0x274e30b89d29797 0x182418b8961156d) (w 0x8b4193496184be 0x2f3600886f6956f 0x2f3e109820f1029 0x18ca4e4c66f1391))) (q (q (w 0xbdc3fe4bd18b72 0x2f5600d86e297a7 0x4400d80170de9 0x2f662ae85aa97af) (w 0xcc45edc2ed0625 0xc4c1954bdd865e 0x2f7411b823f114a 0x6c00b8bcc97bb)) (q (w 0xcc411f8312979b 0x15242704bdf8656 0x182418b898097c3 0x205e40b882c9303) (w 0x20b6008801b0dad 0x2f8e189881b065d 0x17f41788a69102d 0x1f7c11b8838902f)))))))) (q (q (q (q (q (q (q (w 0x206a3efc5fd05e2 0x2f96198832b0622 0xb944be881b1271 0x16743fe42e597ca) (w 0x190c2e185f9100e 0x24e6259861d0c82 0x2f525f3c0cb0ef1 0x1e1a5eac011002e)) (q (w 0x157432f4be98196 0x2fb628d8ac297d7 0x2f8a5eec2b917b9 0x2f7e5ef82e305e6) (w 0x182415b8bbf056e 0x19f40ac4bbf862e 0x18040b28b7c97c7 0x6c00b801c96fb))) (q (q (w 0x185423f4bef8022 0x2fce015821897e3 0x2f56206841517a9 0x78a416c0171059) (w 0x17744054bf58622 0x83c0c6480b967e 0x2fde0cb8b50967f 0x1d725fcc0af0ded)) (q (w 0x6fa5fdc13f1406 0xc545fa4bfd80c6 0x17f453487de97eb 0x2bce1a18af28fbf) (w 0x2ffe06180c90ce5 0xe6a600c5670ca1 0x24543764c038796 0x12ca376c60d16b6)))) (q (q (q (w 0x159c2cb4c058816 0x202e288880a980f 0xe52604c1ed02b1 0x8dc4834c0b8796) (w 0x13fa5f2cbe5123e 0xd541d34c0d922a 0x7c44e44355881e 0x1242608c217181f)) (q (w 0x15cc27f4c13879e 0x42608481e2982b 0x12ca60bc41b096d 0x157c4904c1987ae) (w 0x306e2a881e29243 0xa5a60ec55d09fd 0x276c6034a0d941a 0x137c01e86b6983f))) (q (q (w 0x16e432846b789c6 0x2cde29b8b369843 0x165a611c2f70e39 0x2172612c59b07ca) (w 0x8a4175485d86ca 0x30a65718700984f 0x1d02615c0670209 0x244419a4c2d8056)) (q (w 0x122c24488249223 0x131e2638440985f 0x1fb259dc2b71675 0xadc5f24c3185ae) (w 0x2b0e5a38ac297cb 0x5625a3c5b50ca5 0x304c21f4c339706 0xbac4024c138882))))) (q (q (q (q (w 0x1d045f98274986b 0x7b40e84bf38bee 0x124261cc2bf186f 0x5342734c3b8802) (w 0x87610e883889cf 0x197457bcaf70625 0x196c1fb889c987b 0x8ec41c4c3f8c3a)) (q (w 0x23bc2e84839865a 0x17dc56c48ef84ea 0x13745e384e295b3 0x17e45804bc78bf2) (w 0x2d461328b509603 0x206e421881b038d 0x140a0e2c57d0389 0xc4c0e24843981a))) (q (q (w 0x2fd20e2c97d05ea 0x105c3ed47a78f4e 0x303612b82188fb7 0x6c00880170dbd) (w 0xb9615b82e49883 0x30264088c090fd9 0x310e39e82b71275 0x121a09ec13d14c9)) (q (w 0x31162e485c5021a 0x20b21bfc57106fd 0x14245594c478c3e 0x306e3108c1a9567) (w 0x63a624c54f0c79 0xf5c3d2418f8d1a 0x190460d86428d1b 0x1a3431e4c1b85d6)))) (q (q (q (w 0x1a361b28bc68c7b 0x2e6a5e3ca8f0059 0x52413b4b9b8ac2 0x313603481b29897) (w 0x26fa53bc47114ed 0x182c2d349bf894e 0x225623688948b4f 0x205a43ac5e510e9)) (q (w 0x183452248178572 0xdfe287837e948b 0x20f2624c5f91891 0x17d441343218642) (w 0x191e2fb8646904f 0x23620a8c5f302a1 0x17cc5dd483d8be2 0x24c62f6893091b3))) (q (q (w 0x306a3efc2b90fbd 0x17c45af4bbb8bf2 0x2676301899c96bf 0x221a4e7c5ef139d) (w 0xacc4b048878bee 0x1f6e3ed8a7e92c3 0x82a53fc5e50c69 0x17cc1a3420b830a)) (q (w 0x273642c89cc868f 0x1f7a190c2b30641 0x17bc4e647df85e2 0x242e1a0890a939b) (w 0x306e19d836d0749 0x13f2627c4d90c85 0x17641584c5187da 0x7c42cb4c538b9a)))))) (q (q (q (q (q (w 0x103c203801098ab 0x3166579844098af 0xda62dc14d04f5 0x190c504862103fe) (w 0xde17e883711c2 0x31761ce83d506c9 0x12fc55981fb03b9 0x21844d681e298bf)) (q (w 0x15bc4aa48618bfa 0x25560a081450ec2 0x26b62ea85c70c81 0x1d8a376c2290dd9) (w 0x53c4774c6180e2 0x318e12b827a91df 0x20ea632c03b0891 0x2012215c0d30856))) (q (q (w 0x15cc2d54c67838a 0x50c0a082ac98d3 0x31b62e8872698d7 0x1e12637c19d03c5) (w 0x8741984785829a 0x1bb45c6421d8656 0x2e365fe81048ddb 0x2ff613a81530ecd)) (q (w 0x1bda638c25504f1 0x10345a44c7381a6 0x2db62fa8b6c98eb 0xcca63bc36d072d) (w 0xd6c1e280170036 0xcdc227436186c2 0x5c0088a610036 0x5fc0674a61878a)))) (q (q (q (w 0x31e617b821c819f 0x2e3a63dc10b0035 0x10042cd85990a76 0x21a229dc6c31686) (w 0x5a5c7c30b02f6 0x9d263ec3d507e2 0x27de0a7875513ee 0x2cf2378c69b0de1)) (q (w 0x14bc4844c7f86ce 0x2ace2fc8ab29213 0x320612981811475 0x317a460c2531181) (w 0xca262fc5450a12 0xa22641c24b0572 0xa2642c2b902ba 0x113a014c2f50626))) (q (q (w 0x4400b833701be 0x153c1b083c50036 0x8244ef444f8bf6 0x32262fd8af0990f) (w 0x1c5a645c01b01bd 0x4464547178676 0xfbc214841314c2 0x17ec17b8b67096e)) (q (w 0x29862eb84468853 0xa22645c49f15cd 0x4fc0a182f10572 0x17ec56b8c7e991b) (w 0x2fc5e9872c98ff 0x248a5e9c7cd11de 0x5046214c8f88e6 0x2bc06f4c438286))))) (q (q (q (q (w 0x32142ab86429923 0x17ec3d285d905e2 0x1d3e159874e8f4b 0x152c642c5d718fd) (w 0x17ec21486430c82 0x18f631e84b68853 0x175c63f8b21096d 0x10a62fd84290c7a)) (q (w 0x2c7a050c0a10dfd 0x113e2fd8361089e 0x312400b83c5066d 0x2cf421581190bae) (w 0x412215c361089e 0xbec430444f817e 0xc7e2f3831e85f7 0x175417a82f103b9))) (q (q (w 0x7762a28aa304fa 0x18f64b9855f063d 0x155a58fc3170575 0xbc46114b2196ea) (w 0x17ec5308640967b 0x29a6534873894c3 0x6bc340802302b5 0x158c0c084530d2a)) (q (w 0x308e2af8b6896eb 0x2312624c2311049 0xff42ca48c582f2 0x324e12481be98ff) (w 0x941a74c958dfa 0x19ca64bc399072a 0x320a64cc0c70182 0x280a3d3c2f10f4e)))) (q (q (q (w 0xf5426e4c8382ca 0xc445a84c9b87ae 0x2f4c3c343119036 0xd1603683449037) (w 0x16125a8c66f0d39 0x89427d8bd387ea 0x197c2eb8c5308d6 0x118227dc6090cba)) (q (w 0x702629c4a308e2 0x144c2814c9d856a 0x37418e4c9f8702 0x109c23684609943) (w 0x32962b8897e9947 0x10fa653c5c908c1 0x5ec3b8485790ae 0x1dc44c882988ee3))) (q (q (w 0x32a612980c1018e 0x442499c2211265 0x3bc3394cab83be 0x272656c3b101d6) (w 0x2c0178caf8136 0x74c0fc820301ca 0x190c2fc85570ffa 0x1c2457182f70c82)) (q (w 0x20dc08583b7077a 0x80e30f8c890c3e 0x12c4101846d0e49 0x190c2fc8b208407) (w 0x2b243c04c898c82 0x95c5f94ac9911e 0x5142f04bf38b7e 0x646554cb18286))))))) (q (q (q (q (q (q (w 0xf0407c8a329957 0x17e41b181710082 0xb2416880970c82 0xedc08881d7059a) (w 0x32ac216860f0c3e 0x2fd451081e28083 0x5c617a8642812f 0xe3404b82d18a9a)) (q (w 0x2d408780b908d6 0x107404380410026 0x10b430783b7077a 0x10630f882f0112) (w 0xa742928ae10719 0x26b419685f90026 0x91454f85870222 0x21e0e981d705ea))) (q (q (w 0x43c05c80970719 0x2c82044c3bd0026 0x44416486430f82 0x116c0438bf50112) (w 0x240430783b7077a 0x10457189790c3e 0x11b423884b305ca 0x21e24e884b0962)) (q (w 0xa7c08882c91911 0x2b8c043846b01ee 0x187c1db804112f2 0x11b4216860f1096) (w 0x127425984b108e2 0x2fd4196404185ca 0x32ba043ca650a9a 0x39401783150016)))) (q (q (q (w 0x2c842ab808d131e 0x17e4043841d0f5a 0xbdc577810d0c82 0xedc1de80410216) (w 0x11b4425861f105e 0x127425984b108e2 0x48457180948083 0x17e465582f70ffa)) (q (w 0x640078cb101ca 0x20bc1db804103aa 0x10b4307884b0c3e 0x10624e84b108da) (w 0x2f02043c5c31461 0x2bbc3924089893e 0xb9415981f2812f 0xaa42e686408173))) (q (q (w 0xca409e824f110a 0x97c178816b17ea 0x2fec15989791406 0x2fec05c810f8c56) (w 0x118205cc62b1426 0x37c41d411186fa 0x7ce213846d112a 0xbdc47d83ef0789)) (q (w 0x1d2423687ff03e6 0x23f419941f38032 0x10a45858a47147a 0x109c23687ff112a) (w 0x1284602429f8082 0x1eb41ef8b490593 0x1c9417b8aef0242 0xbd63de88ef017e))))) (q (q (q (q (w 0x1c446682090369 0xbd43bf4363829e 0x2e40f9829f0ed6 0x1034384429f8082) (w 0x25a17ac4a10966 0x10417a8b490a9e 0x2dac58e4097853e 0x225421584a11946)) (q (w 0x104307842708da 0x2e40f9829f012e 0x7cc17240978082 0x25c0208c830173) (w 0x1e9c47d87a483e7 0x2e43158bfb05e2 0x25c02081f30ffe 0x7ce2a786428173))) (q (q (w 0x25c05c874905c9 0x2e61a089fe812f 0xa7e0a0813f1719 0x3a414f82490df9) (w 0x1ce442980cb053f 0x64007801517f6 0x25c149862b05ca 0x6dc32842e5856e)) (q (w 0x1284238811085eb 0x22cc477871c8223 0x1c9c17280970e9e 0x1104297886c8853) (w 0xd0444b82d70c86 0x17a43b187690eda 0x25c45984290857 0x1c2a214c2e50e9e)))) (q (q (q (w 0x1e9625084b3081a 0x2d3c27e89730f91 0x12cc1968455045a 0x254440d852517ea) (w 0x24dc41f855507ae 0x1043a687d10f4a 0x14bc17b89ad0c1e 0x1d3c215842915de)) (q (w 0xf5e04b82e51662 0x10ac1eb88ef1591 0xb943a780970bd2 0xf5e2148aef0a5e) (w 0xf7c16480cb1799 0xf5c05f81210ffa 0x1d3c21482f715de 0xf5e17280970082))) (q (q (w 0x3943e08a9d0235 0xf1400d801117ea 0xb9408784330082 0x2bbc2a8854f012e) (w 0x17e417b86410c42 0x46c01a809487bf 0xfb42358a9d023a 0xf7c25084b3081a)) (q (w 0x153c2a885d70c42 0x10417b8aef0c82 0x31ba1efc5f90c1e 0x10a625f85070282) (w 0xf7c259840d0df1 0x1da2215c4a107ae 0x259222ac8b71206 0x190c16b88970676)))))) (q (q (q (q (q (w 0x1d3c2a78bee8e9f 0xf7c020842b1166 0xb941eb85f9021e 0x43c1ef871d012e) (w 0x25e17283d70bf2 0x1bf2087c30f1801 0x5c00d80111232 0x11c402089230276)) (q (w 0x28f43e54041812e 0x445398bd70666 0x25e23880170036 0x182c23085db0a0d) (w 0xf5e2ed846085cb 0xe321efc607100d 0x21a2215c3ed002e 0xccc3ff474f861a))) (q (q (w 0x2d2400b801b078a 0x2bea3d2c415151e 0x170c65347a78942 0x1f0618684508f5b) (w 0x1bca40dc60718a5 0x2032442c04115fe 0x20b2477c47101f6 0x24a418684b50fbe)) (q (w 0x118a48cc0410de6 0x246437b496581f6 0x23bc37a8471110a 0x1b941dd88858082) (w 0x17a42f5877e91df 0x25e609d80169233 0x23be238892911de 0x541e280fb08d1)))) (q (q (q (w 0x23bc4bc83369427 0x11c449480411426 0x25e62e6899891df 0x23be238892311dd) (w 0x3ea4ccc01b0022 0x16cc5d94a138016 0x18dc2d786388b67 0x15ec1c38b528c6f)) (q (w 0x3e407b83328c73 0x181c251889c9443 0x17fc1b08446913b 0x28ce16d8c4a9463) (w 0x6bc1e581ed1049 0x8c44e44a9f8b36 0x36c4184a9f953e 0x1ba42a148318c06))) (q (q (w 0x241c19545438d36 0xce019885e95f7 0x223c3be834b0ec5 0x514281485f8efe) (w 0x182c1c08b1d8282 0xde435d86949643 0x27c44b989f903ce 0x27c40f581ae96a7)) (q (w 0x2ac5ac4b6b8296 0x114c14d8295008e 0xf0e0c0820b0786 0x253e0a28141129d) (w 0x32c2559c5451565 0x302a5acc4270bf6 0xf4c5b94b8d879e 0x2d6630e8b589767))))) (q (q (q (q (w 0x253a5fdc4a307bd 0x4fc5a04c0b8702 0x181c5ac4b41828a 0x312e2a784e496b3) (w 0x19aa295c0c50a55 0x108c21f4c6f86e6 0x51409f88dc9907 0x75426f855911bb)) (q (w 0x8ca644c145027e 0x3ec2354b5196a2 0x133e06584ce994f 0x1fae19e85370fd5) (w 0x1ce2657c0710dad 0x2fc0658719168a 0xde25a2c13f0286 0x17f439c43799482))) (q (q (w 0x1bca520c0cb168a 0x2c825a2caaf01e2 0x18b440c4cb38a16 0x17944504cb58b72) (w 0x31c0608ac09143 0x2db4519817f05b2 0x53c1b188cd10c6 0xd8e12980710bea)) (q (w 0x161a466c0fb08c9 0x76c605838118a6 0x2b062e485c30222 0x72629c2b31275) (w 0x32de00a8019001e 0x106465cc471096d 0xe8603883a09977 0xae405f86f30dae)))) (q (q (q (w 0x1804534828f1356 0x4fc0a18aa50e9a 0x1b7c65b82ef04d6 0x5400787491976) (w 0x6400786fd0032 0x82c4e44cbd802a 0x2dd45ae4cbf8462 0x114c0d7810103da)) (q (w 0x9ac0c08935197e 0x2dd61d086de926b 0x1b5c49a87511966 0x130c4d582b90de6) (w 0x4fc0a1828f017e 0x32f416b860114d2 0x5400c800f04d6 0x16cc21d89c2926b))) (q (q (w 0x13fa2d9c5310b7a 0x5140a08ac10a4a 0x1d440318c950b86 0x19442af81050aba) (w 0x31ac3b0830101d2 0x50c2c5893b010e 0x640078141027e 0x4fc6494ac1802a)) (q (w 0x32ec3a24c6b8282 0x31ac36b8c9380e2 0x3c408280630dfa 0x6400a800f0de6) (w 0x2fc450862d1582 0x4fc5348287172e 0x1b7429882d704d6 0x29a600a8019001e)))))))))) (q (q (q (q (q (w 0x3c40828c930df9 0x2b0600a8019001e 0xc0418688ff0ec1 0x324e2e288ff9326) (w 0x2fc2d9828f0b86 0xacc36b86f31582 0x4fc0a18a690572 0x3c00c86dd05ae)) (q (w 0x1d2465e8935002a 0x1bcc5ba86d68b67 0x645018c8d11de 0x201409f8015001e) (w 0x1d7452082fd0bfa 0x20c43a48cb70b66 0x296c36e42fd996e 0x50464f8cb30dae))) (q (q (w 0x181c17e86f7028a 0x16ce00a8019001e 0x16ec48582731261 0x20161a089c3154a) (w 0x6400782fd0dee 0x324c6444935802a 0x181c621850d04a6 0x4140748b449407)) (q (w 0x280c36b80cb00e2 0x16cc36f89350e9a 0x5040a1858b0eba 0x6400782fd0dee) (w 0x178c37945b3802a 0x11aa49acb31113a 0xc042eb865f17a6 0x76c07d899311fe)))) (q (q (q (w 0x5400c84a30c0e 0x1bdc2c582530526 0x5400c800f05fa 0x4ec03886de91ff) (w 0x197c0748585020a 0x310c18b8aaf0dae 0x16cc06588ff0de6 0x76c0a081430b16)) (q (w 0xbf437b89350946 0x1d2400c800f002a 0xfd418b865e8b0b 0x128c303838d119a) (w 0x233623684b08b67 0x16162c288ff8946 0x1bdc2c28aff0ec1 0x5400c800f05fa))) (q (q (w 0x280e5748394926b 0x111c1b686df0676 0x18a424e8ca3026e 0x11b421385ff1962) (w 0x77c00a800f0032 0x1f9c03886a8826f 0xac415b83010dae 0x504379860f10a6)) (q (w 0x3c00c80150286 0x1cd415b8c6a83bf 0x3a4082806300e2 0x16143b086fd03be) (w 0x24d437980410eba 0x3c17e86f70196 0x252a354c0150032 0x1bd4429cb150262))))) (q (q (q (q (w 0x1d2435487451966 0x183c2c28761026e 0x24d437980410eba 0x4de0078019002a) (w 0x2434187804d16a5 0x1bd42af8b150862 0xe3c09d85871816 0x1b742988b8103b6)) (q (w 0x16143b085eb026e 0x1d7417e86f70b16 0x3c49a86f30082 0xa7a520c019002a) (w 0x174439a81df056e 0x11b42138743017e 0x290436f86a90dc2 0x14c43cf82d70e32))) (q (q (w 0x1d7430981370dba 0x1bdc49a86f30082 0x3c2c2876105fa 0x1bd209bc0150032) (w 0x2a0a14fcb150c16 0xbf62af884f146a 0x1bca2c2c48b0fd5 0x1c6630786a9861a)) (q (w 0x1fae06180c90ce1 0x113249ac8850dc5 0x27d2226c46d0bfe 0x32c37b8bef05de) (w 0x113605f844d0dc2 0x11344fac1290209 0x1b5c038830d0de6 0xccc285850d0dbe)))) (q (q (q (w 0xed41e083bb066e 0x8942c34a35826e 0x2c1a520c50309fa 0x95c12a8b4300ca) (w 0x53c5b688730362 0x2fbc09a86e090e7 0x1e7c5bc8a9f0912 0x1b8c30985311196)) (q (w 0x1bdc183830f110a 0xed41e083370666 0x65c36b852502f2 0x290451a86dd0d52) (w 0xcd41dd86490e32 0x4d62c58339026e 0x32c370846f0891 0x149409a8873017e))) (w 0x290451a86dd0666 0xcd41dd86490e32 0x5e42c58339026e 0x4d635481970dae)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1842018980395655174),(3,15369674953),(4,220453289377796),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,85771705958532),(20,9408979023553701060770),(22,936845489248256133),(25,5111761502976492949626276965326981),(27,9335079421529151479956),(32,2072759),(43,122060287320199),(45,13825794191),(47,1108007568621060231),(48,1035941177416278183),(62,7674750854955835465861),(67,1103486374659940518),(68,140204511551671),(72,8043703740382571544709),(75,65894058146400494131478630),(79,7674768858908179153032),(80,62870636630557474967060520),(91,572019281995743291),(92,4280131070491999510601),(103,207990551248609640026606813188),(112,116558702747783),(113,1071984270166769830),(115,118761551470739),(132,6420241645857810899091),(133,1126021967331434643),(135,69827176570927),(136,135254024773833),(140,1031443076219117701),(154,571978776189867422220987277375),(155,1335409),(156,1085498367919128721),(157,1695945),(158,9335137994713928704162),(168,454917444138770437),(171,10773132750418941878276),(172,10773348923201055662084),(173,10773348927599370608644),(180,828761848849604741),(183,810742502202318980),(184,16980476077),(185,1026915284316102788),(186,1026919682362613892),(187,1026919682631049348),(196,17531416839961858464342022),(197,10847144912193109426215),(198,10847144907794660253702),(199,30829600855720029130375172),(204,1044962122310951047),(205,9335097462319832539309),(208,819750800968704134),(209,1035923583082487942),(210,1035927981531652230),(219,67627347927078),(220,4501528025423478710291),(221,9076870068535266394247),(226,1148557008704086178),(232,558479892791279660),(236,463904850171043881),(238,9335151512112833798312),(239,49269261744544128786939924),(240,30829748429675369062522886),(241,102266259734690),(249,139103590523068),(257,139103120875604),(261,56628540219439),(264,33247747683392912806502438),(266,972894631259349140),(268,2353007127724150102341988797956100),(270,1139544858761298082),(302,14646976032994075500562),(308,1148550411634647206),(314,32988905898004),(318,139104396026044),(322,8781695141208258961583),(323,846777897163456660),(328,563009333827960868),(335,611586510143715746497394778174),(337,69827176546367),(339,855785096552431766),(341,9076626847213796294806),(343,972894630789439623),(353,37783211994021603106471980),(355,9335178535357113548962),(356,1974479),(360,16980517037),(361,140202632437915),(370,8781690632659956973734),(373,1139514621251829917),(378,572017632728301606),(381,1139543209024012450),(382,65289299741862446412316727),(383,1139543212446818480),(392,70126220762173494038675592),(393,140200551743650),(397,1148522920622260386),(398,8449437547608159715461),(399,4058770141607484596265),(400,1098983324721258673),(402,14899814545),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,124804368744580),(415,19275996689211984476503616796328575020),(418,55530236723205),(419,454917444139106381),(421,43985364615209),(426,7969916788280344510597),(432,1031444175731146949),(433,4612140922125618159657),(434,954875284611965060),(435,1026932878649892996),(436,1026937276696404100),(437,1026937276964839556),(444,3320765255824928464902),(447,9076883578784056991945),(454,1035941177416278150),(464,40135865737236),(465,122060287844497),(470,1139548161054703677),(472,224306412503116),(474,923326993851793540),(476,122604070346807),(477,932334193106534532),(479,283753167957860360),(480,986377388634980484),(481,2089330849000532121618143460532228),(482,119860593524899),(488,2353039319001465177594693394219044),(491,1108010317802832070),(495,140204713033950),(503,1769679),(505,609136020532974242156707496070),(514,504452641725202508),(530,1801489334609272850),(532,609138438938101360918879723692),(533,8486484173537817460935),(536,572019281996062790),(538,36876517584275186922332210),(545,50583239688212),(548,118761551593620),(550,311734873822280881215472883114060735873045),(551,9999400968),(552,34088551882774),(553,463901001410486280),(554,109962438246409),(561,122060287819926),(564,13893181590),(573,4280086028997496553522),(574,1801492083388342290),(584,558497487125069900),(602,56629010030633),(606,222108194734179),(608,1040432681274720431),(610,36876517633819180668436517),(611,35062575457030233252995092),(615,454910296507981865),(616,16980287636),(619,139104395829405),(621,38387490413871833339609132),(624,1062977070777794724),(627,314454301432251563378183651334),(637,9408920463560983109782),(640,32989040254996),(642,287229897544357175335179042820),(659,27203708975711765798461486),(660,27203708975710115926999079),(661,1787975784867209222),(662,4612194981816908292169),(669,980486898678163469707078221865),(673,37480722248663321169739820),(683,1080994217999302828),(684,1135039063399170220),(685,1135037413527748780),(694,277332120254906584634660798468),(700,828762948696875143),(704,1144046262788341966),(705,1144046262788341934),(706,4612208498112274735177),(707,1144046262788145326),(708,1144045712428351662),(723,130857387729097),(729,631418941240111087104891699334),(744,486444288650321940),(753,12818243637),(788,1144052860663316666),(795,68726725247036),(796,1148545463832297679),(798,4685981960860659916841),(799,7342691439533838475398),(801,16980476092),(802,490936345016475718),(803,46733271195701),(815,140203706269886),(816,9298185943824139460677),(818,213856219611140),(819,8523276326),(820,216055242866692),(821,218254266122244),(822,4612100396326377136148),(823,213858904293420),(824,222652312633348),(825,224851335888900),(826,7748447747163028619411),(827,2656511300495478931460),(828,3350793),(829,56631425687559),(831,3219749),(832,3252517),(834,3350821),(835,3186983),(837,3252519),(838,42041541452770861791971978035911262340),(839,3350823),(840,216057927548972),(841,213861052039244),(842,217707194990636),(843,216060075294796),(844,222105241501740),(845,224854020571180),(849,220458121805900),(850,14646962515047495122948),(852,6715272442052011352127),(854,90713400713236),(856,3252549),(857,3318085),(859,604184865318429938479321612437),(861,3252551),(863,222657145061452),(864,218259904036963),(865,217709342736460),(866,224307217989731),(867,216060880781411),(868,3318109),(872,1130538761300000918),(875,756685010740740136),(878,1026900988382969956),(879,900800198816596040),(880,954843394345042004),(881,1134987379439861884),(882,1143994578694602878),(883,33853944789827131569438764),(885,33854018585810625662386222),(886,76775645023141754001875113),(887,1080944183911415920),(888,33854018585804027250196524),(889,819735405523927094),(890,1035908187637710950),(891,810728206269186100),(893,1004372544080191591),(894,80274013601924),(898,62128782958640),(903,8412530535465772695652),(907,887268506998317097),(908,9113349171634253062207),(912,100067639189659),(917,68725584339004),(921,68726255394893),(923,68726255427661),(925,132503433552034),(927,9261305965378909757502),(928,382843355748802580),(929,65289853518031261231456404),(931,68725181653069),(933,9408979020254428250318),(935,69822679785510),(937,68726255132717),(938,454900949786730537),(939,1108004268877717651),(941,454893802491289620),(943,77077212183564285625335970),(947,287220224957064504800886964228),(952,17531453724441157293981700),(957,287220224957064504802296365062),(962,727939572700690847966047551493),(966,9297974254852054679606),(971,88255274414892394825711620),(975,563017031214735420),(976,8560329705973257527462),(977,1085498367651127501),(978,9335034400928590602324),(979,14497210513),(980,8855473082259450224692),(981,9371972920119111884869),(982,134705074340038),(986,4612176961917619044372),(992,69822679785494),(997,8892371093802672767172),(1001,1819484489450373164),(1005,76473450466220498577047728),(1006,4612235521361185718349),(1007,16980025513),(1011,69827377741886),(1012,69827377741879),(1013,222656809050118),(1014,46733271162933),(1015,1148536666329833673),(1016,463909248217432086),(1017,30829748465705265861550086),(1018,140203706269907),(1019,1071984270166999241),(1020,67624126308374),(1021,8523595831),(1022,9335133490564545355924),(1023,16980287684),(1024,69827377725500),(1025,60480052568134),(1026,4612194980716322824245),(1027,1148557009711120606),(1028,17114833077),(1029,72846303919357355160314006),(1030,1040450275272892566),(1031,69827377872990),(1032,46732935602212),(1033,9002984002601856114889),(1034,69827377872958),(1035,1148557009375109289),(1036,32988906012692),(1037,140201827049670),(1038,954868135906754644),(1039,30240126828564),(1040,1139548161054310509),(1041,139104663273524),(1042,3320765255823988736044),(1043,454892702778163205),(1044,9002857885867424587923),(1045,9002970478057333629075),(1046,981897982156013608),(1047,16980590773),(1048,14295670941),(1049,140200350515383),(1050,15302295669),(1051,139104999612573),(1052,9335151484072333951121),(1053,1139529467276443796),(1054,563017031214342189),(1055,139104395829436),(1056,522474188402360356),(1057,628947897750361596845895303334),(1058,16980082797),(1059,9335137999664684245200),(1060,950360688727212182),(1061,16980336794),(1062,522464290582978580),(1063,572019281996005438),(1064,828762948696850582),(1065,69827377897575),(1066,9076897086833690108082),(1067,4280059002999605207060),(1068,3136320334185749331972),(1069,31131979875570177766735876),(1070,41875631369449486008200261808541991044),(1071,68916594038340008603680820),(1072,1139510223205400738),(1073,522450545815232548),(1074,30226466255621554296102916),(1075,56627600588807),(1076,34088551882790),(1077,74357498236005667501957255),(1078,522476937181552708),(1079,139100973039773),(1080,9076897086833690108087),(1082,69827377856604),(1083,76473634987712128990462130),(1084,69827176415287),(1085,1085468677548294301),(1086,8855464076159572877366),(1087,1085498367650955437),(1088,1148555905367113890),(1089,454914145604223049),(1091,414377898519330836),(1092,12617900199),(1093,76171219038349435975631020),(1094,40136872591401),(1095,8412616116498780954676),(1096,8412616117598292582454),(1097,4612235521359776161861),(1098,16980287621),(1099,46733808074805),(1100,105011884277870),(1101,554006529867948052),(1102,17114833086),(1103,495452588020785190),(1104,563009333223923732),(1105,563009333827764284),(1106,103915996954786),(1107,55617265986633109827395657),(1108,73753035317191154129543332),(1109,4280027468455894876180),(1110,382843355278901268),(1111,9002839869819446468756),(1112,46732801359908),(1113,98966516178965),(1114,69827377872991),(1115,92368641007625),(1116,4501528025424082935858),(1117,4612235521360849969229),(1118,69825297104947),(1119,104465953169457),(1120,463901001746030614),(1121,10773389486384832880644),(1122,105014568083478),(1123,30240126844950),(1124,8560320698775009263749),(1125,563017031214735452),(1126,1818837),(1127,7674638263315883761806),(1128,1031443076219043973),(1129,454903698095939622),(1130,135254830129302),(1131,9076897086833086128283),(1132,563005484866117705),(1133,554006531545792532),(1134,1099005867796832419),(1135,118761551200325),(1136,139102919237789),(1137,1085498367650930864),(1138,105014636109975),(1139,40135395975206),(1140,855785096418181265),(1141,1148521271421845649),(1142,572024230469492830),(1143,1144053407063097476),(1144,846771848238760081),(1145,631419243840446821342454792354),(1146,8855513620157480370320),(1147,1108004269683499206),(1148,135254628827334),(1149,139101979844796),(1150,118760544854163),(1151,2089173),(1152,17114808503),(1153,109960826789897),(1154,558508482577014832),(1155,103915527094429),(1156,9003042556540749717573),(1157,454910297112125460),(1158,60480052568102),(1159,73752887558569537844977832),(1160,609126650177158998776142250116),(1161,846777897162416149),(1162,1144046262788087982),(1163,38387490413869084560539692),(1164,14228553845),(1165,572019281996062758),(1166,454892702778294292),(1167,828762948562600093),(1168,572024780225306694),(1169,14497194185),(1170,16175005903),(1171,16175005901),(1172,1794264),(1173,846777897297658001),(1174,9076870067985173766183),(1175,46732801130504),(1176,563012082606833700),(1177,12349464743),(1178,4259816109725669414765122093572220),(1179,1026940575633997924),(1180,9408979010356004495508),(1181,1148519072331612326),(1182,846777897163235461),(1183,9076843046387410583663),(1184,16913170549),(1185,140200014946454),(1186,9076843046387410083975),(1187,109406776270856),(1188,522473088689348653),(1189,572025879736934494),(1190,1022420481855627428),(1191,130857387475107),(1192,139102718107836),(1193,1085498367449571504),(1194,1085495069048594558),(1195,120411020378262),(1196,140202229678230),(1197,1085494519158849702),(1198,12348547133),(1199,132503500660909),(1200,1148544361099075752),(1201,8523224525002509566087),(1202,8191327255110419103878),(1203,1148555360443285615),(1204,9076874545743393079471),(1205,9076626847213997645974),(1206,8523251547150365401238),(1207,70126220906302428157116551),(1208,105011884302430),(1209,572019282331623472),(1210,846767450192248965),(1211,56631627399206),(1212,138003206422678),(1213,1148550411634221218),(1214,139100905914530),(1215,9076870068535266418886),(1216,9408924967160140628130),(1217,9408947485154249990166),(1218,792713258406576209),(1219,9002857885867424759941),(1220,117110136283270),(1221,54432000286740),(1222,10846928735012546469897),(1223,102266460979345),(1224,218256749289476),(1225,4161200178),(1226,4685981958111746252841),(1227,64079746868077093224218708),(1228,9372085520010770481353),(1229,495452590638030889),(1230,64383048432322900221247622),(1231,37480722248671019093557292),(1232,522468140417458196),(1233,4161200147),(1234,671100121857540164),(1235,140204712902846),(1236,26391030702085),(1237,1098981675453816996),(1238,16980402364),(1239,122604070322238),(1240,463924642386993193),(1241,463926291654434857),(1242,9002984002601855918237),(1243,454910296977907753),(1244,1144034165945630846),(1245,1107989974220185750),(1246,8523595835),(1247,140202431004822),(1248,9371770231199187894398),(1249,563012082607079492),(1250,572025879736918076),(1251,76170739305852197136924732),(1252,274751466596843564),(1253,12617908287),(1254,2535548814156867580247910194921476),(1255,563017029335531597),(1256,68916630976875148755771549),(1257,4612208489865736052791),(1258,563013731270230075),(1259,1148555359906676926),(1260,508963389318750249),(1261,69827176046639),(1262,46730720731144),(1263,504435047391412268),(1264,38387527091161907864109094),(1265,1040453574210502857),(1266,1098981675453816980),(1267,9408924967160140701858),(1268,1135007721545826428),(1269,33853243714465441887322120),(1270,454892702644117512),(1271,56631627227183),(1272,522476937315917860),(1273,59380540940324),(1274,4228022280),(1275,7969952762092520382505),(1276,62129655373895),(1277,105007051849766),(1278,9408924972660920287408),(1279,522476937315917892),(1280,40134926188580),(1281,999917869431570500),(1282,522473088353935396),(1283,69825297096763),(1284,1139514071965794452),(1285,139100368961684),(1286,35062833720445117250592790),(1287,490917101146767368),(1288,1148550411634589886),(1289,100065692762245),(1290,140201827025046),(1291,1148550411634622665),(1292,56631627014151),(1293,16175055053),(1294,43985364631593),(1295,4612235521360849674285),(1296,887309742778802308),(1297,108312969494662),(1298,62127776063527),(1299,55528558764037),(1300,127007888842902),(1301,104465887043734),(1302,76170185763930494244798588),(1303,9408924972110560436392),(1304,8449590689239293116622),(1305,4612208465124576829481),(1306,4726373435165379280228682744864831),(1307,139649856028784),(1308,69826370846779),(1309,3691397158),(1310,8043699260975622668420),(1311,1148544910854865065),(1312,628947897750361596845895565510),(1313,1148550411634647238),(1314,8892375605650314944687),(1315,972892981723324551),(1316,91811972677640),(1317,563013732344258651),(1318,9408947495606255190178),(1319,3763586205431351590988),(1320,463901000940683272),(1321,463926292258414633),(1322,127008492921033),(1323,8560329700476370624648),(1324,7674638254518985408645),(1326,122060287565959),(1327,9076798002143725797522),(1328,1139529467276329148),(1329,109406306467881),(1330,132503634845858),(1331,9076870067985174544519),(1333,1765467134257324038),(1334,1108007568217268247),(1335,132503769120913),(1336,134152768102563),(1337,1080983771162443888),(1338,4280131069392286523469),(1339,15503941833),(1340,70125667463443971732283528),(1341,609136625549358428175966994566),(1342,8560262142083443769477),(1343,68727664771132),(1344,77078245480486929828659406),(1345,572017629976780822),(1346,8191327255102365294630),(1347,73751411787513494544556165),(1348,999917878022430855),(1349,116009349464196),(1350,1837524728295251974),(1351,119860794368133),(1352,563005485335814217),(1353,14646949005897947717636),(1354,12027736547206319644740),(1355,463901001544548359),(1356,56631426162767),(1357,722992045518114597826852093956),(1358,119859250946199),(1360,563012083211083824),(1361,139105000104165),(1362,4612194980716322824252),(1363,454910296508121096),(1364,74357424381466582294118537),(1365,1067416890140016708),(1366,508963389319012425),(1367,1148518522240155798),(1368,73753367372096930460377261),(1369,1139543212379906212),(1370,1108004269884752022),(1371,104466222612529),(1372,130304007086190),(1373,161084493905996),(1374,64381498707634834069553192),(1375,30829305680793252013326340),(1377,4888635187575022654970029940457648),(1378,8449437547608159789189),(1379,463924642588180487),(1380,564561110846464480284282093588),(1381,132506051084489),(1382,16175055049),(1383,522469789684899860),(1384,2353007120167293719528285115924486),(1385,131404458352765),(1386,522464291522641973),(1387,1098997070630109317),(1388,4501446953483360460853),(1389,14899871945),(1390,972894630990553221),(1391,8191327263358635393172),(1392,1071984270166999206),(1393,16175054993),(1394,9408884439714182586569),(1395,1148555360108077278),(1396,14899937361),(1397,140203907473598),(1398,1040450275272867990),(1399,16980476061),(1400,139105000128669),(1401,27203967239142594794635270),(1402,8892235966570250420388),(1403,1148557008569884834),(1404,12818243634),(1405,855785095948419229),(1406,4161200181),(1407,8523276341),(1408,9335137996365948010660),(1409,4949482416688578056024804088381572),(1410,9335137999112780685444),(1412,562982942461566996),(1413,139102516781257),(1414,138003609223303),(1415,132506051084493),(1416,122060287877321),(1417,17114734793),(1418,572025879736934462),(1419,99516339667092),(1420,1098997070629601427),(1421,140201759989950),(1422,1108013067185733795),(1423,1148522920756543656),(1424,127558852616355),(1425,238713322789208069),(1426,1135039063399170237),(1427,7674768869354344947848),(1428,1139543212245295261),(1429,1062977070777794597),(1430,1049465172316979241),(1431,1108007568822435990),(1433,8892375597402300121224),(1434,1818705),(1435,37783101318059662709833774),(1436,855784546461073558),(1437,1148518521636176022),(1438,16980090932),(1439,10847144917140509089798),(1440,1062977070777933987),(1441,1783487578738401321),(1443,69825632911422),(1444,981901280825409620),(1445,8523395679929217761412),(1446,923324245609709713),(1447,1144046262788145329),(1448,261235719509737512),(1450,1837528577726980174),(1451,828759100137685149),(1452,140204712829091),(1453,1040457421293019305),(1454,495452587550883862),(1455,563000534513369133),(1456,131957436235919),(1457,1130538758749741231),(1458,8560118009301034123397),(1459,16174981321),(1460,495452587550908438),(1461,4280108551390592573478),(1462,454892702778335252),(1463,116558701961237),(1464,130303739011220),(1465,418884249006489676),(1467,314474552341826793549437788213),(1468,572024230469533775),(1469,218254601764868),(1470,1031427681043259561),(1471,7969952820925856006277),(1472,563013732343963701),(1473,161082346160172),(1474,563013732344225877),(1475,405368501919383624),(1476,104465887002793),(1477,1783494178157273166),(1478,51132458672198),(1479,571987392802971689),(1480,69822679662614),(1481,563013729055580196),(1482,572013781216206870),(1483,1112492474403037348),(1484,40135395975204),(1485,34156250045217882449068076),(1486,4612194981816908029993),(1487,572025879938302012),(1488,9335137994714464559124),(1489,16980475965),(1490,65893393982524857301237900),(1491,34156176249234388490338350),(1492,508966136688746544),(1493,105010273116201),(1494,2140070035821533782020),(1495,382836208453361669),(1496,287229897544357173685978824710),(1497,490943492714561614),(1498,97926090784102505085575189),(1499,454910296508039221),(1500,563013731203326020),(1501,1139536611484385437),(1502,9408979013656820613174),(1503,140200014848157),(1504,140204511576247),(1505,495452588557656105),(1506,9003096605238333579460),(1507,981881485521961093),(1508,734156016010969188),(1509,13429734148748914294845),(1510,981897982156111924),(1511,69827377356839),(1512,563013732343971891),(1514,1135026966891733116),(1515,1035947774888738918),(1516,1085495067505197167),(1517,1148522921024987298),(1518,140199880630434),(1519,1148519071391957149),(1520,8892375604548789969060),(1521,14315123785353289572356),(1522,100616656666781),(1523,819754093932625941),(1524,1080962874132307989),(1525,140202632265839),(1526,1085497266058690729),(1527,119860593524892),(1528,4612109407376003186714),(1529,247613700187344257582085865478),(1530,105015642783906),(1531,8523251547150365376681),(1532,6641507992001781465140),(1533,17114833134),(1534,287232616705001498078764646404),(1535,224855832305670),(1536,572024230469156911),(1537,418877101442629640),(1538,16175055055),(1539,572019282331172911),(1540,88255274563518880117227524),(1542,19275834390316237638534209163440996356),(1543,490925898380771374),(1544,4095668111361614233652),(1545,37480980458049306242957332),(1546,74357830281905344559308966),(1547,16175005841),(1548,15906619597),(1549,8560262142083442729029),(1550,9076843046387410321519),(1551,572024230469533743),(1552,69826370846771),(1553,4685981958108659130390),(1554,62129655373872),(1555,9335128966624020021405),(1556,132506050789428),(1557,40133650972679),(1558,3136216737647807332357),(1559,37782363340203724858834988),(1560,103909553528885),(1561,30225285519868054475153412),(1562,9408979022449692917917),(1563,558479892791279653),(1564,558480992504234021),(1565,37480869791098411579719753),(1566,77078356178969069063225506),(1567,1148557009710866622),(1568,981897982156275784),(1570,1103503969194827933),(1571,9335183018066892357672),(1572,279801652587471652243129090089),(1573,76473561133181838802059428),(1574,328789163828887559),(1575,1139538814198841509),(1576,74357719601440902302277839),(1577,1148518522441580710),(1578,508967235126427693),(1579,119860794826885),(1580,2352982368923364421787225772146694),(1581,4279883343371408932869),(1582,954878033323925636),(1583,626471413245770012427306827944),(1584,810740296802795529),(1585,522446696249196563),(1586,972894630655074437),(1587,1148557009576845474),(1588,8892375605649106927791),(1590,8412417918530610339860),(1591,14647178705423942434820),(1592,522450546083667988),(1593,64381941429492603098791988),(1594,8043735294171023548500),(1595,109406306467848),(1596,1139544858492682397),(1597,9224371949235441213587),(1598,1076480171736342663),(1599,114906549305452),(1600,56628540252201),(1601,522468140014272531),(1602,76473819383089774087209160),(1603,504435047391395879),(1605,1148555360108077275),(1607,14295867593),(1608,810733704968315012),(1611,97926681115946059326627910),(1612,224853684822022),(1613,9003056068993060839629),(1614,70124449861227770748911780),(1616,8449568153646822473861),(1617,135254830129350),(1618,74357830281905344760897734),(1619,74357129206533206899310726),(1620,119988027666791615414214677),(1621,10940022939),(1622,405366852517289988),(1623,6198763607988143464457),(1626,563017579627978772),(1628,1704137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755658,get4 s2755658 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755658 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118424a880f1269 0xed419b852508e2 0x28d409a85070aba 0xeec32487191482) (w 0x162c19c8137066a 0x141c5a783011712 0xce438c8335026a 0x162c09b83bb0c92)) (q (w 0x4c440741358d52 0x1bcc02086e30d53 0x4d437a855f061a 0x1c6630988ca826b) (w 0x2bca439c071125d 0xbbc00e488580ce 0x28d63018446926b 0x1f9c24a829f08c1))) (q (q (w 0x4d409b8337066a 0x8b4473429f8dc6 0xa940cb83270dae 0x11c436f80fb0566) (w 0x182c283846b02f2 0x194458a855d0dea 0x184c14f87e7092a 0xcdc19a83390dc6)) (q (w 0xa7e49a8135026e 0x18443298495194d 0x4dc19b83350b9a 0x20dc00e42a5826a) (w 0xa7e14f8041054a 0xa5c074846d08c5 0x183c37986510b72 0x157c4278495066a)))) (q (q (q (w 0x4d430586f5026e 0x268c0658c58854b 0xa9437088ef0dbe 0x21a4278818707ce) (w 0x16bc2da85b70c32 0xa7c42786510dee 0x1bd42af88150dc6 0x1924307860b0de6)) (q (w 0x32bc08242a5826a 0x3a40cb80cb0dbe 0x1184235850708e2 0x2c5424a855d0dea) (w 0x10437187e7102a 0xcd419c8afd0de6 0xa9409a8137066e 0x1b8a14fc29f0dee))) (q (q (w 0xccc24a87e70ffe 0x4dc09a829f0dc2 0xa9414f86e11946 0x1b9209ac137066a) (w 0x1b5a14fc1350946 0x4140388bef177e 0x1b7c07480fb089a 0xf041dd83331036)) (q (w 0xcd414f846b076a 0x1b943038137066e 0x2f7436b42a5826a 0xff4065834b0dee) (w 0x132c2dd84b31216 0x10407d444d8682 0x1b8422685310dc6 0x11ac40d846d0dbe))))) (q (q (q (q (w 0xcdc19a829f08c2 0x4d43728607026e 0x4d615286dd0bce 0x17a14fc5310ba1) (w 0x127402f42a58942 0x1c142b2880e889b 0x1c1606086688b5f 0x3192427c3871949)) (q (w 0x8ec4834935807e 0x296e06d87308477 0x12044dc4a698f8e 0x13541ad83890bc2) (w 0x109c223805f055e 0x1b94236860f0bfe 0x94401d881f0f3a 0x2fc3c585eb04f6))) (q (q (w 0x34c3984389828e 0x1f1c534838909ab 0x13f41fb84608713 0x17fc22543f78c16) (w 0xe263e38389084e 0x2702528c07114a1 0x11b41c449c181ee 0xe1c47b43898f8e)) (q (w 0x21043ec48f78c16 0x24d623689349083 0x109c49a8a3502e9 0x296c0ba493588da) (w 0x1f1c1c48935007e 0xfc0ba86030896 0x1f1c213846d126a 0x127456f41758712)))) (q (q (q (w 0x48408a4935884e 0x210205ec6e5017a 0x7ec0fe80bd0716 0x180c233817703ae) (w 0x179c0a385c30b96 0x109c01f833b0fa2 0x2f6213844b126a 0x1cc208acba50e61)) (q (w 0x17c372411f823e 0x45408f80b50906 0x5dc0eb81fb03fa 0x109c01f85c30c06) (w 0x2f621380bd0896 0x2f208ac5e71081 0x135437240bd88da 0x109c30584670716))) (q (q (w 0x45405e8445007e 0xe2419d87d1028e 0x296c3c541158f8e 0x28843ce86ad023f) (w 0xfc05e80bf022a 0x2f61c487c70ec2 0x34c15b85790dc9 0x9ec3ce82510e62)) (q (w 0xec08f80bf103e 0x179c3e38175028e 0x2f422483890fa2 0xee3e3846d0f8e) (w 0x1dc205ec4bf0f41 0x304063811585b2 0xa6440f88631466 0xd3a08fc2530bca)))))) (q (q (q (q (q (w 0xffc61d41758792 0x7ee24e8b2e82ef 0xd3e15c824b0381 0x2c921c4c3810f95) (w 0x79c13a444585e2 0xdf4008448383d2 0x10345e644d5947a 0xedc0484579882a)) (q (w 0x8ae115809a8123 0x30ba32dc8f50cb5 0x52c1e846ad8aca 0x24944938bcc8ec3) (w 0x104c5e648419252 0x3dc37b48f58816 0x15e4380493581f2 0x1bda51ec929096e))) (q (q (w 0x106c3804a5b94fa 0x2a7e298863c94d3 0x203a560cb350b29 0x12343184adf8aba) (w 0x1b541878307166e 0x25ca36ac6130d46 0x126459b8825143e 0x252c1878307092e)) (q (w 0x184c2f288150fba 0x287e3c387a90f06 0x1de43b180f11845 0x1e1c50f87890082) (w 0x6043334a1f8f06 0x2cc62368840960f 0x203c5a2c4951851 0x1d8c03889f496a7)))) (q (q (q (w 0x2ffc1b9839693eb 0x4ac3f34b758876 0x2dd408289f51713 0x1c4244848b0762) (w 0xaf453249f58ec6 0x14bc0f885a51392 0x15a44fa86350c62 0x1df45a9855d0ad6)) (q (w 0x184c39c884108e2 0x287c59889190efe 0x17e40ee49f58f06 0x77650f89f50f12) (w 0x16924fac24d0e01 0x25f444782291556 0xcc419784710efe 0xaec4fa88411662))) (q (q (w 0x12ec41a87390082 0xc1c6174a1f8f02 0x81c1f38b731557 0x11d440a880f1006) (w 0x102c47a855d0b12 0x14f429f85ad0b4a 0xb5c31a86330a5e 0x1e0c3c486130c92)) (q (w 0x14bc05c877c9007 0x157424a85a5159a 0xcb418088150fce 0x23d4598877e91eb) (w 0x287c3c487811006 0x27d43c181dd106a 0x265402087789007 0x200c3c38a9f0f12))))) (q (q (q (q (w 0x1e0c3b181dd0f02 0x25cc0f389f083bb 0xca401c5e70a6a 0x59c26f84e307b6) (w 0x23d61c582ae8067 0x1dc250fc9070659 0x259c4cd4b5384b2 0xc2c4e449679756)) (q (w 0x223c446430b860a 0x266e1b683810efa 0x166a5bac9070e39 0x8ec4954ba58462) (w 0x1214314423b923e 0x1e2a242c8d70bc2 0x286c5e64bbf8946 0x2f0432f86230aea))) (q (q (w 0x2f4e3c58317177e 0x1de415d8bab065d 0x27d43c181a717a6 0xaec5ba833093eb) (w 0x293432f81d3062e 0x27d44bd856f177e 0x69c39c878b0c0e 0x2054099880e92f7)) (q (w 0x8f44be813c93eb 0x213e305884e827b 0x11342258ad717f1 0x109c47b8a3103f6) (w 0x25f6236860b0bfe 0x19aa115c3f90455 0x2f321fcc06d00ce 0x20525bac40714ee)))) (q (q (q (w 0x20525dfc30d0f52 0x1ac464b4bef861a 0x270e25d89c297f3 0x30fa54bc67b152d) (w 0x30f257bc60715ee 0x3cc14c4c0b8c0e 0x11841b684f09847 0x140a61dc41f0b76)) (q (w 0xe0425f850b044a 0x16062c085870c16 0x28f23a5c4a30e95 0x9341964a3d88e2) (w 0x15d425483de987b 0x213e284884e87bf 0x203a61fc37b072d 0x200415f86311822))) (q (q (w 0x662400c6130fce 0x14120ccc4bf0a1a 0x181c52645058192 0x2bb61c58aec949b) (w 0x183c13380f70559 0x4e612681389823 0x119a621ca3d0ef9 0x11242e1833b18ee)) (q (w 0x12c262cc4270896 0x3646394c658946 0x1840cb8c6098d7 0x28842338b3918b2) (w 0x1f9c180830d0ef2 0x2f341ae83510efa 0x125439c849d0942 0x1e242e585c30892))))))) (q (q (q (q (q (q (w 0x186213844b0bf6 0xd6424380b50781 0x1df22e5c42709aa 0x17c1b685cb1406) (w 0x17143d6833b08ca 0x1ce422584490b86 0x12ba2e5c061084e 0x172c030844907aa)) (q (w 0x1ffc1ed8aee80c3 0x2c3c3d445cb8e3a 0x1eb63f38815092a 0x232c55684770da9) (w 0x1eb449387871296 0x1e0c25d83c70866 0x1e24309878115da 0xecc51888350b96))) (q (q (w 0x31ac62183b7084e 0x27a2e5c0610e3a 0x14c02c87010af2 0x172c38e83b718d6) (w 0x18fc243409f80c2 0x12845e643b7888e 0xc3417e45cb893a 0xdb4380841b0f0e)) (q (w 0xcec25783fd072a 0x183c22387830ef2 0x310c02f85c30c16 0x27c2e5871d18d6) (w 0x33a030c42700c2 0x1de204fc29b1346 0x11b403042fd81e2 0x18fe2f28b9e80c3)))) (q (q (q (w 0x1b5603088ff0f15 0x201a3d6c6231501 0x187432e82c70452 0x201e1fc86c2858f) (w 0xd92465c2290b0d 0x2b2201cc03907ba 0x242a1eec7810a62 0x280e1a0853110da)) (q (w 0x22fe4b988bf0c7d 0x3ea382c0c70e09 0x11844ac8a21885e 0x1492587c6070946) (w 0x5e40718507097e 0xe5c2c8836d0366 0x1c40d3838f0696 0x2e7e0bc8c1c9673))) (q (q (w 0x41260ec1b30b2e 0x3ac5bd445588aa 0x11042df891c96f7 0x124c1d7848e923b) (w 0x18341c2886a891f 0xa2c1508674870b 0x8a415842a184be 0x124e306819d050a)) (q (w 0xdfe2ac837f0035 0x178416780f70561 0x183425f825f085e 0xf6c1bf46758c02) (w 0x9fc35b84e309be 0xa8406a80af12da 0xb2c31382cf0cea 0x10bc2f088d70c42))))) (q (q (q (q (w 0x97c25f860d03ae 0x2b9431441d78c02 0xe7425642a1877a 0x12043118a41073e) (w 0x1adc2f082a10036 0x152414780d50166 0x138c26f83db0402 0x6740f1816b0336)) (q (w 0x180412f84bf0c1a 0x232a150c1d70032 0x9fc32b84df0a92 0xac415685e103c6) (w 0x97c05780b30926 0xfd40eb80190c02 0x12fc15084ff0f42 0x80414740b38c1a))) (q (q (w 0x806300816b09be 0x8040f180f70925 0x12fc00c81d70166 0xe1419940b384be) (w 0x804271803d0d6e 0x180412f84bf02d6 0x167425641d78166 0x9fe3008ab08403)) (q (w 0xcca150ca010dad 0x1bba156c4e31192 0xab40b682b1826a 0x11bc3e582cb8c02) (w 0xe141c083571642 0x2802167c0b3097e 0xcd436f895b02f2 0x51c0b2816d0dae)))) (q (q (q (w 0x12fc05982ad0596 0x1b5a156c2cf0c02 0xdb419d888d193a 0x1d1427184ff0b3e) (w 0x4dc3ac8b41163a 0xab4007813f0282 0x180430684bf0166 0xe2c43542ad859e)) (q (w 0x15c42ac42cb8c1a 0xa3c26f801105d2 0xccc01e8a2306be 0x1b7a167c601097e) (w 0xed41dd82a1012e 0x138c0a3816d026a 0x75c0f18855059e 0x13f458e8179033a))) (q (q (w 0x1834274850316b6 0xab4059860104be 0x1562150c4bf0596 0x17840ce8c150c76) (w 0x4442a842d03c6 0x137c35b835f051e 0x75c19a816d09c6 0x2cc300825f0c1a)) (q (w 0xe0425f82cb055a 0x2c0a059c2a1070e 0x2cc007813f11ba 0xb2c15682a10702) (w 0x1d62059c601097e 0xacc608419d826e 0x13e40ce833503af 0xa8605985090716)))))) (q (q (q (q (q (w 0x2cc27c825f18a5 0xb5c543872c855b 0xcec272852f0c7e 0x1f8415687e3111a) (w 0xdb4300825f097e 0x1dcc0b6850b0f6e 0xab6059850d0a12 0x312a167c42d10ed)) (q (w 0xb3c174c01106be 0x1834150816d055a 0xe1c300825f097e 0x18040b682e88543) (w 0xab40eb8134855b 0x97c25f860d059e 0xe2c05984f90c02 0xaa20ebc2a1070e))) (q (q (w 0x97c30682a18566 0x812156c0b309f2 0x22940b585530126 0x2fd41908c111222) (w 0x180412f82b3062a 0x14240ce860d055a 0x1392049c0b309f2 0xc744c3803d164a)) (q (w 0x1834608891102da 0x674300825f097e 0xacc05984f90a12 0x10a201ec1d70126) (w 0xb84452809392d2 0x183415989e5115e 0x14240ce860104be 0x26aa0ebc03d0166)))) (q (q (q (w 0x18045fa88a502d6 0x14240ce8229055b 0x12fc306819f0a0e 0x97c15080b3007a) (w 0xab2150c60d033e 0x674306896d12d6 0xba615980b30a12 0xb8445282ed0125)) (q (w 0xba405782b1130e 0x183415981d70542 0x14240ce860104be 0x258a01ec03d0166) (w 0x35c158409381f2 0xd8426e40b381a2 0x12245f841d78bfe 0xafc60742a18842))) (q (q (w 0x5c62aa817085c3 0x5b414582630269 0x1cd2131c2870c02 0x14441b68341111a) (w 0x25542b7894f1792 0x4dc3ac864909d2 0xdbc29f8c2e85d3 0x1d3455380b91106)) (q (w 0x1d740df851700c6 0x205c12582b9069e 0x96439c81850e6a 0x114414d84b50b7e) (w 0x4fc17487511326 0x17a409b87590282 0x2bd439a418581e2 0x4fc22884b50e72))))) (q (q (q (q (w 0x3c409b87590282 0x1b7c174ca170ea2 0x3c00c8301030a 0x4dc3ac8145002a) (w 0xba20c2c3170e7a 0x51609b8759028a 0x1cd430182b914e1 0x3c422884b50e72)) (q (w 0x4141a2809e85d3 0xdb439a836300e2 0x25542b7894f0a22 0x1d1417487511792) (w 0x19245ac81450eba 0x207407881370eb2 0xc4c39e83010c92 0x27e1898185062e))) (q (q (w 0x51609b8b130eb1 0x61614b8b3f0531 0x19943f584231215 0x19c036867d0d06) (w 0xc862fc82c685d3 0x19421a2c5050885 0x3a450a878b0252 0x11042db841f020a)) (q (w 0x128c259434f8bd2 0xdb41a7855f0f16 0xd3e1c8839307fa 0x2e2c06180c90cd5) (w 0x10041c88345069e 0xd3e1b783730bd2 0x2e3443a83cd0c89 0x4de09b8bc886af)))) (q (q (q (w 0x12c21afc6031055 0x11cc4094361893e 0x226311808886ff 0x11321c2c5f11701) (w 0x11c41c44391885a 0xab618a82ac8713 0x317a1c9c5ef1709 0x17cc05c439d8bf2)) (q (w 0xe7e20687a48173 0x242214c5f11465 0xe1c1fb4091801a 0x11362078b7487ef) (w 0x318a04bc3c5012d 0x34c10a44818182 0x13e63118c8a8927 0xb5c282c52f0c7d))) (q (q (w 0x220410d84fe8aa7 0x13fa2aac6050baa 0x15c6302865f118a 0x17022cec0110561) (w 0x123443a459f949e 0x189e34986d3166e 0x213c53b8353012d 0x18a62c584e90712)) (q (w 0x11de30a84770c69 0x18ee1598bf50551 0x191600680130109 0x195e16082bf052d) (w 0x19d620684151881 0x17a08ec08d0239 0x2c62369c6070946 0x32408246ef81a6)))))))) (q (q (q (q (q (q (q (w 0x10545eb474d80d6 0x12dc494839e8eb3 0x1e963078794873f 0x1f623acc40d0eb1) (w 0x12cc3a584950ff6 0xecc02084d70f2a 0x204e25084b28f97 0x1d663ac87cb17ae)) (q (w 0x20dc3ca8aff0f05 0x2b8c3a587d90082 0x1d641de849d0c3e 0x1184207838c8eb3) (w 0x17341d984ad161a 0x1d6438647cb8bae 0xf9c1f4880e8eb3 0xf941f1880e87cf))) (q (q (w 0x83c10b84f687d3 0xe640ba8396902f 0xa5c4ae827882eb 0x15f4440481d84a6) (w 0x21560c087f09057 0x93a431c5eb10c5 0xcac0fa865b16c6 0x110a127c317065e)) (q (w 0x97c428465b9762 0x21ae2f389fe90a3 0x216243bc30d1325 0xd04221890b07a6) (w 0x22be2f98a0287a7 0x2316244848b0809 0xc42465cbff1519 0x128c2564311832e)))) (q (q (q (w 0x2106238884091af 0x14fe29f89490c7d 0x1e221c6c38d11f1 0x2cf43fe49118082) (w 0x130c56480bf1166 0x1e2451e85e70b16 0x22cc0bf83d28ffb 0x164c5778a2711ce)) (q (w 0x26dc1ff87fd0a5e 0x1de43c48a3d0efa 0x181c4b343d39222 0x1dfc030878b0c3a) (w 0x24443bc878907a6 0x1e2c39c8c668b27 0x208c2c9878300c2 0xf4e3c483d30efe))) (q (q (w 0x164e251844d15b5 0x1a4c365838f0805 0x1cdc550859b07ca 0xf961e985310726) (w 0x12bc4e484951379 0x11c43c589c5089a 0xf9411782310b26 0x4221f2c3d30f06)) (q (w 0x22c04686f7044a 0x10c27e8a7b0f42 0x232c25c81210236 0x2fc45982d70e02) (w 0x2a9444684cb07fe 0x1494447885f07ba 0x69c39c83e50efa 0x182c29885ed0b16))))) (q (q (q (q (w 0x10cc26183d31336 0x2c7c47541098f06 0x1b543bf43e5865a 0xc7c55041098212) (w 0x128c32f431f8a62 0x2eac32f4593862e 0x15742c984a30ef2 0x42454f878b063e)) (q (w 0xd74224431f87a6 0xec42a0839286bb 0xcc37b43d38dd2 0x21d417086348067) (w 0x1c72170c6130bca 0x7b4549454197ca 0x24c40648b791716 0x280c29887190f3e))) (q (q (w 0x244436ac3410c26 0x21c60880328f43 0x1bb40cc82b70082 0x1e843c084bf0a1a) (w 0x1e1c0cb81a71232 0x1843bf8a3d0efa 0xe2c40540338f16 0x30445b286f701f2)) (q (w 0x14440cb82b70496 0x1aa440a40338066 0x1bb61178c2e8d53 0x1e2c2ae86a91221) (w 0x18d4160825c8f43 0x30c21d84390b82 0x1afc3618105097a 0x184c27484970256)))) (q (q (q (w 0x159414989190b0a 0x1e2c030877f0d52 0x1df4019876300e2 0x9763c087a10b4e) (w 0x4a4082843b1001 0x2464038825d0fce 0x1e1c3b186a91672 0x1e842d3877d0c1a)) (q (w 0x1e2c030877f0f02 0xf4a12ec9110066 0x56c3c4868507d2 0x79c19e83431566) (w 0x6cc50e8397028e 0x13f40bc836d0362 0x9742c5850909fe 0x1e842d3877d00e2))) (q (q (w 0x1dfc3068781097e 0xcc3b1878b00c2 0x22341f0840482b7 0x1cdc1a089b711b2) (w 0x23f45448a5a84bb 0x296a160c471089a 0xf4e238844d11fa 0x203c2ae80e3033e)) (q (w 0x1df428782c1092a 0x266c18f878704ba 0x244426180610efe 0x1e2c019876302b6) (w 0x56e0cb8b3b0067 0x1c02160c07b0e01 0x9060cb81bf0482 0xb0437b82671275)))))) (q (q (q (q (q (w 0x56c0cb824100a6 0x3e437b42418066 0x9040af8a3f04ce 0x198a0afc03302b6) (w 0x78c479857d08ba 0x2fdc2ec85dd04ca 0x183439c815f0636 0xadc0ad81970066)) (q (w 0xc7c598878682b7 0x57e3b1897d0f02 0x56c01984a3145d 0x1e0428583d28483) (w 0xe041208787063e 0x2c0ad87630efa 0x2fc5a688b28483 0x15ec0828bcd0e02))) (q (q (w 0x197c31280e9153a 0x128c480808909f6 0x57c3bf824100e2 0x28440ad87630066) (w 0x19244bd415f8066 0xcc251815e8483 0x1d8c120803282bf 0x128c27d415b82b6)) (q (w 0x57c49a803302b6 0x328a019c033062e 0x83427b415b86da 0x8b45cc415f8412) (w 0x1c042a381388483 0x1ce438e8be50a42 0x1043c4880f0aba 0x172c61442658066)))) (q (q (q (w 0x772132cb4504ca 0xb0601987390a82 0x2f4c160884104c9 0x28742368ae884cb) (w 0x5e449d82b70ec6 0x56c2ae85d909ee 0x182418b865f1782 0x128c01987830efa)) (q (w 0x1e2a0adc0610f16 0x9942ae87a90b26 0x8ec12742c18066 0x1264555424f97be) (w 0x205c45f853905c2 0x1e2c4a58b150602 0x1e2439c871d049e 0x99430787870082))) (q (q (w 0xcc3c1815b0efe 0xc7e429878a8637 0xd3c2cc822d065d 0x1dfc02087890636) (w 0xb043c1877d02b6 0xc6e01982650f0e 0xc0418b88150f15 0xb0402087890636)) (q (w 0x2a3c4c78a588583 0x24d408287011166 0x13ec3128b6101d2 0x22425189010cbe) (w 0x1c40ee878b062e 0xb0415b87630a46 0x1ce43be815b0efe 0x31920adc03304ca))))) (q (q (q (q (w 0xc7c0ad81dd88e2 0x1e1c02087890f06 0x13d2019c03304ca 0x107c2dd829914da) (w 0x1a43cb415b8b7e 0x1de4340866b02fe 0x14e45d242658066 0xc6e1ce827c8583)) (q (w 0x69218fc3d70fed 0x1b41cd405580aa 0x1e2c2518c28869f 0x1e2426b871c873b) (w 0x12542e5830d0fce 0xe7401987790966 0x3cc615439d94d2 0x18cc0f4859687a7))) (q (q (w 0x1a9c32b82dc87af 0x30c21d826514fe 0x1d34160834b020a 0xcc3bc810900e2) (w 0x1972084c39d0f0e 0x13842e281610626 0x181c251873909ba 0x3ec4df42658f16)) (q (w 0xe545e6800d06da 0x99419d83d506ca 0x18e42ae85950a5e 0x12fc0cc850d0ae2) (w 0x11b43bf81090ec6 0x181c25189830962 0xcc3bc87870f16 0x13a4226877d073a)))) (q (q (q (w 0xba40ab419987fa 0x3241cd859b03d2 0x223c2988aa51262 0x4240cc878107ba) (w 0xff4258846d0efe 0x128c4c1877d09d2 0x1794226878b0c0e 0xcc3bc839d0f0e)) (q (w 0x15e420687ac8333 0x128c1ce81990e02 0x1eb20ccc78b0c0e 0x6642594265877a) (w 0x28320ccc78b0946 0x20d4411852f0682 0x30d417586430f02 0xc04114871d1776))) (q (q (w 0x28f444e8bfb0efa 0x1de439c81990f12 0xbf20ccc78b0066 0x6660cc82dd8066) (w 0x16542cc81eb16a1 0x2bbc55c886e85d7 0x6643c38a830602 0xbf61ce80330ef2)) (q (w 0x16f43c0888f0995 0x5e444482991776 0x2bbc4d6852f0a0e 0x157448c8739167a) (w 0x1de417e87a90c16 0x28f4030877f0066 0x1e240cc839d0e3a 0x1b543c042dd85ba))))))) (q (q (q (q (q (q (w 0xe743c381a70a1a 0xe4a17ec5e50332 0x2ce44738af30b1e 0x141c0bc82fd0ec6) (w 0x3b423585db09fa 0x15942ae80e901e6 0x1e1c01987790c16 0x1843bf82dd073a)) (q (w 0x10ec43a43bd8332 0x2ce408481050b1a 0x1574274861300e2 0x1dfc1ce87870c16) (w 0x1e02084c19900c2 0x1d8c36a82fd12fe 0xe743c383bd0212 0x182c2ae82dd0bca))) (q (q (w 0x4260cc80610efe 0x118452e8a2108c5 0x4243be847105ca 0xee4305855d0066) (w 0xb740cc80330ef2 0xb745f781988213 0x2efc01987790212 0xb741ce80330ef2)) (q (w 0xc340cc41098332 0xe5216ec0330ef2 0x12cc1fe8399110a 0x22f42b28495092e) (w 0xdb407889931506 0x1dfc16e89a30212 0xe743c3819900c2 0xcc3bc8a3d0efa)))) (q (q (q (w 0x1861e284d48067 0x17f409e890f14c9 0xca084c24b05e2 0x127c101413d914a) (w 0x80e1e788928333 0x28b207fc0ff0361 0xa9400b40d581aa 0x19ac29d42a58722)) (q (w 0x12fc284827e85bb 0xe76236892885fb 0x91617682450659 0xef630286230cb9) (w 0x182c1c08471063d 0xf7657682b0863f 0x2d4a21cc92111d9 0x424198444d84b6))) (q (q (w 0x129c132410985e2 0x36406982b085e3 0x69611081a488bb 0x3cc27380ff103d) (w 0x21a4460830501da 0x185c53f40ff8302 0x53c08f44a785b2 0x195c1078c36823f)) (q (w 0x1122107c299052e 0x1c4225ec62f0e2e 0x29cc24e84af0832 0x11c43db89230276) (w 0x220416a44f58f6e 0xca16ac1e3013e 0xacc42844f78566 0x3e407b82b08567))))) (q (q (q (q (w 0xadc28983108a43 0x150625189808623 0xfee1be84a107f5 0x1c6a2b8c4171971) (w 0x24bc3e3457998da 0x172e39d80328b27 0x13d2304c0cb110d 0xcec59546178ae2)) (q (w 0x7ec26a46338a5e 0x183c23880f711fa 0x1bde2878b208dab 0xca10ac4730429) (w 0x934052470193ce 0x2245758c408e2f 0x249c1ce8c408e3b 0x185c27a846d124a))) (q (q (w 0x128c50d871c8e73 0x106c383471d862e 0x154c196473b8966 0x1574383824d0272) (w 0x93639d8495101e 0xc043f384950e75 0x13d438e87bb049a 0x93630b80410f72)) (q (w 0x9d238ec3851049 0xb6c31f873b83de 0xc1c18788248ec7 0x291c4c4844a8ef3) (w 0x1df6301842708de 0x1dfe13c80c115a1 0x17d45f388910881 0x224443687930066)))) (q (q (q (w 0x17d63c980330bea 0xa442e880bf0979 0x105425b4291829e 0xf7629083dc897b) (w 0xf7409a819f1091 0x1c9406b8996833f 0x1d1e3a3882487bb 0xeaa3c0c35d0021)) (q (w 0xea61d480e318fa 0xa6a38ec83d0e39 0xcfa226c297089a 0xb6c08a433f9292) (w 0x23a23c1c277022b 0x228a3c3c8eb17b6 0x25ba3c4c53111be 0xd043b5478b928a))) (q (q (w 0x315c53e47a18ed2 0x1eb63a6844c8f53 0xea6029805d0751 0x167600d80170b39) (w 0x1fde25e89290f4e 0x280c49882d71225 0x1ff61a085f3154a 0xcca400c565166d)) (q (w 0x111c56b84870162 0x205e207859c9017 0xa62411c3c90b35 0x1e0e2f882530f06) (w 0x12c41f7849f0b39 0xf2c5cd44bd897a 0x10d21e5c5970b36 0x1274416443584da)))))) (q (q (q (q (q (w 0x11c425b84b1081e 0x181c13244b78276 0x21061778032906b 0xa22424c8b70735) (w 0x124a42fc16b05da 0x1fb4019449388de 0xca177c2d705de 0x105437f486d930e)) (q (w 0xc5c0448b1b105a 0x31c082486f8eee 0x128c3bb488180da 0x21be43788858966) (w 0x1ddc25584bd0dfd 0x162c44288cd0957 0x178425f876c897b 0x16fc05f82811216))) (q (q (w 0x23409083e504a2 0x263c4838b571326 0x4342be83010626 0x121c178865d0cb2) (w 0x1034416842d0c46 0x11c43b486ff082a 0x1ddc30384ab0e6a 0x12ac25e876b0962)) (q (w 0x21bc3b2858b110a 0x2b8c37f410d8e36 0x1dcc3bb84a30503 0x29dc3d4410d821a) (w 0x16ec26388b087cb 0x2af2216c0cb0b7a 0x20c401944ab81b2 0x36e06d8032897b)))) (q (q (q (w 0x432263c4d70e35 0x305c37f45e18c92 0x159c4ed85989063 0x7be0f7897290df) (w 0xe6a442c41518e9 0xca443c2030802 0x57401942f985f2 0xa26144803282bb)) (q (w 0xca146c28d0065 0xa2c019416982d2 0xbb617680328517 0xca147c28f0065) (w 0x9ac06f4287850e 0x39613580e481bf 0xca06bc0d70065 0x37401940d181a2))) (q (q (w 0x17f62fe803281bb 0xca301c6030065 0xae401946018c02 0x58e0b180328573) (w 0xca15ac2b50065 0x984019425f84be 0xb9e173803284c3 0xca0b2c1650065)) (q (w 0x5b4019416b82d6 0xaee13582ba82db 0xca0b7c26b02dd 0x9ac39042838506) (w 0x223e4af80328e43 0xca449c9430065 0x24f40194837906e 0xc7618e80329147))))) (q (q (q (q (w 0xca452c94d0065 0x28ac01948b39376 0x232e4e88032917f 0xca073c0e70065) (w 0x282c01948099012 0x237e5048032919b 0xca474c9890065 0x20bc019490f962e)) (q (w 0x24465628032905f 0xca489c99d0065 0x238401949199652 0x229e453803291c3) (w 0xca490cb970065 0x1c3c019478d8f1a 0x24d64b080328e1f 0xca49ec26b17d1))) (q (q (w 0x2f74019494396fa 0x1f7e3ef8032929b 0xca414c8290065 0x66c0194037806e) (w 0x218643080328337 0x324217dc2fb0065 0x28d4019494f84d6 0x1116222803292ab)) (q (w 0xca1afc35f0065 0x9fc01942ad855a 0x2ce059803284ff 0xca131c2630065) (w 0xf4019495d9942 0x18ee31d8032807b 0xca18dc26b0635 0x424019485190a2)))) (q (q (q (w 0x1df63be80328213 0xca122c2450065 0xf7401940d581aa 0x1a36135868c87bb) (w 0x17d217ec2fd0065 0xacc019426b84d6 0x17d63c380328567 0xca3c3c7fd0065)) (q (w 0x217c01947fd936a 0xd2442688268067 0x9401188aa8693 0x128c5718708804b) (w 0xe4c60f871c909b 0x217e309853116f2 0x1de624c84970ef1 0x167a42fc73710bd))) (q (q (w 0xf9c1cc459f886e 0x2644082495f87d2 0x334616827492c3 0x259e0948b8892c7) (w 0xe624b4c1290fcd 0x1c72496c1b3125a 0x25ae309839316f2 0x2eb24b6c14904e9)) (q (w 0x25be1298299171e 0x316a273c30509cd 0xc144b7497b818e 0xc160a6814910d2) (w 0x292c15f89db0a4d 0x205431f8b790b2e 0x184c2f287dd101e 0xc1c18786268a4f))))))))) (q (q (q (q (q (q (q (q (w 0x189e3ee84970932 0x25464a883ef0b39 0x15c1d38af706d5 0xecc2518b0f0016) (w 0x11c43a583f5080e 0x205a005cbfb033a 0x11c452b4817880e 0x11b42138a3092df)) (q (w 0xb94472866292fb 0x118c572857b0a26 0x182c23085db0bae 0x313433842e58702) (w 0x2e0c46145db8ee2 0x2b8a461c5310a72 0x11bc3f7449f893e 0x34c1da446f884e))) (q (q (w 0x14c429343b595ba 0x1cc4126855f0fdf 0xe0439787270e52 0x1c1c784930eae) (w 0x11c410a8b0b0c1e 0x109c1bf85c51202 0xc442af87288927 0x2fc01785790a4e)) (q (w 0xd6439384490a62 0xe3c126813515ba 0xc4448087308623 0x2b7456b872f0b8a) (w 0xe3c3be824d026a 0x11c42138a47000e 0x23e440b43118082 0x1b521acc47116fe)))) (q (q (q (w 0xc4618880190926 0x25e04b858b0b39 0x1f62249c49d1599 0x124c228830d106a) (w 0x23e4597891301d2 0x1d442138471054a 0xc4453b8795093a 0x132c24c8ba68927)) (q (w 0x16f412c88bd1802 0x179c3ea82970b72 0x3a4565830d0f92 0xcec405838308c6) (w 0x181c223844b0fb2 0x1d4424985c30b9a 0x11d453b849d0f2a 0xc44003842708e2))) (q (q (w 0x205447787d68927 0x1641fd830d0aba 0x170c22580af0dea 0xdf43ec8b7f0f2a) (w 0x11a420388f70222 0xc44213847108de 0x3a41dc88d480b3 0x1f5c18887950f82)) (q (w 0x11c41a889551616 0xdf6213837f0b86 0x1f6436983b50e51 0x109c238821506fa) (w 0x124c04b437d8ea2 0x25e1be805980b2 0x2bc1d380530561 0xe24514838106b2))))) (q (q (q (q (w 0x8541bf85c3012e 0x11c402c840f06a2 0xedc00d4053884e 0x37c23484630032) (w 0x170c2e68ad7129e 0x166647842708e2 0x119a04bc9c30fc9 0xa9407d81fb00c2)) (q (w 0x121a030c4710222 0x11a465583c5093a 0x1842e680fb0666 0x11a44ab801683f7) (w 0x12c210ac38308e2 0x111c0fd821508be 0x11c403085c315ae 0x7ee6478311084e))) (q (q (w 0x6c24e8059165d 0x4c07380af08d2 0x4e0fd8c8f08e2 0x270c2978aef0f35) (w 0x1663c9879910d6 0x1f8c04b882110d5 0x140457f82d70fa2 0xcec2e680bf00b2)) (q (w 0x181c21385c3088e 0xc440298013097a 0x117c5658471000e 0x1e6478471042a) (w 0x2b740038b670561 0x18400980d308e2 0xc44213801301a6 0x127400d4007991e)))) (q (q (q (w 0xc44030401398f6 0x170c2e281110026 0x1c64784270896 0x121a009c1fb08e2) (w 0x6c24e8b2f016a 0x170c2e281110026 0x11c464780070896 0x2bfc3f24007884e)) (q (w 0x14e1258bec8027 0x16614a85bd1361 0x1863f384db1029 0x190c44a8b050ffd) (w 0xeb440c4097800e 0x34e56f85a2815f 0x239a0fdc5810b4d 0xffc4034215809a))) (q (q (w 0xe5c1ca84890846 0x2a12188c4430882 0x126a1a8c36d09de 0x1621acc6970db6) (w 0x2fac5e140598302 0x215a1bec0590602 0x5fc611437f8bee 0xeb60a48a0e8713)) (q (w 0x85e109821710d1 0x140413c8bd10f35 0x27643b343b58bd6 0x9e40a4814d0b7a) (w 0x148445f43b784ea 0x101e55d815887f7 0x1c6a22fc46d1061 0xabc47e86d701b2)))))) (q (q (q (q (q (w 0xe2c255871a855f 0xabc1b684390ede 0x1dcc23687fb0eca 0x125425842af88be) (w 0xabe086846d055e 0x1e2416b87430e35 0x112c3ba85ff0eda 0x11b421382af1076)) (q (w 0xabe22f8773000e 0xa3a21cc6271295 0x205c256416b82d6 0x1904618876488bf) (w 0xabc3b58041105e 0x11be476861108cf 0x11ba243c04d0311 0x11be4a587750bf2))) (q (q (w 0x2a8c26382c9188d 0x2ffc05584548927 0x21641d88af30b82 0xd0c19e837309d6) (w 0x22dc23a839b0732 0xff4209841b105a 0x2ae3b482af0ed6 0x20b42a381390dfd)) (q (w 0xb2405584b3093a 0x184c407855d0ad2 0x15c42f484930eea 0xabc3b5846f0ee6) (w 0x4e620f84408157 0x29fa20fc54f1059 0x11564128c2f0c2a 0x1152055c0ab0219)))) (q (q (q (w 0x2684400446f8c8e 0x25ac2378a070c5e 0x16143b185670aca 0x11be06585e9101e) (w 0xf423780410ee9 0x11be3b782af0ed6 0x21d42cd81e9185d 0x184c23387748927)) (q (w 0x14e422a449b8c22 0x1fec3b244558c7e 0x1dcc2f0877708de 0x482237c0ab0ed2) (w 0xbea045c08b01ae 0xbfc423831b043e 0x17e425f85091936 0x2acc5e2803f06ca))) (q (q (w 0xabc39a85f90a8a 0x87e055876f08de 0x1ddc2a3841301a5 0x34e24e84a3105a) (w 0x203c2ae894709f9 0x12cc1fe841b116e 0x34c30584bf021a 0x142410f8775109e)) (q (w 0x2ac3b7876908de 0x13e43d1882c81a7 0x87e42785090ade 0x1b5c53d83530da9) (w 0x205c3d4878b074a 0x1cd453b84710c52 0xe04305850b097e 0x2ac3b780d305f7))))) (q (q (q (q (w 0x11ac0218a8a8157 0x182c274836d06f6 0x1d94333810c81a7 0x159c4b5437b82f2) (w 0x20b2237c3570a4e 0x15442a781e310e2 0x12ae30584bf0e6a 0xfac258c3ff0b29)) (q (w 0xe4c2c2846f06b2 0xf414284ab0eea 0x17a4055877306f6 0xabc3b582fb0ed2) (w 0x13f41c3836d09fe 0xd66297860b097e 0x12fc142887103c5 0x1bac40a437b8c16))) (q (q (w 0x6841038499061a 0x11d4245837b0eca 0x1dd43bb882d10ea 0x151410f85490a8e) (w 0x1cd429783590b16 0xabc3b584e90156 0x13fc27e83870376 0x28210fc60b097e)) (q (w 0x86c111839700c6 0x13fc0dd87690342 0x22aa050c4fd06da 0x3174050803d0196) (w 0xcec01c8147007e 0x17a410f84dd09be 0x13f4157876b05f6 0x182201fc60b097e)))) (q (q (q (w 0xc42050c0cb0f6a 0x1ddc23780a10c66 0x17a43b985850bc2 0xabc3b580cb0ed2) (w 0xcb46228a64843f 0x21ec3d1829d105a 0x1cd4142821f120e 0xdb427f80ab092a)) (q (w 0x182c25f84fd070e 0xbec2fc87750e36 0x1dda10fc03f0c02 0x68411086630e9e) (w 0x1714300821f0eca 0x6ec27f8179007e 0x182c25f80ab092a 0x157445a80aa807f))) (q (q (w 0x17e410fc775007e 0x22d40864221821a 0xa1601f855d0156 0x7c3498be30c11) (w 0xf8c20081770906 0x153c2ca85970d1a 0x2b3c3ba84c30a5e 0x1dac2f487690196)) (q (w 0x51c455401f855e 0x32c26e84df0676 0x1dac2f4801f02ef 0x1dd418d8773055e) (w 0xbec25f80ab050a 0x7e110803f0aba 0x190c30f857f083d 0x66c59e846710c2))))))) (q (q (q (q (q (q (w 0x88401f84bf0e6a 0x7e086821f003e 0xb645c9896302b1 0x1c7435f8b370d06) (w 0x20f424b8499021e 0x1043ba85850c26 0x14243b985e90986 0xf4157876b0ed2)) (q (w 0x43417d801f0156 0x18fc5748492807f 0x66e157876b166e 0x2cf4167841f0c85) (w 0xe1c22d819b0eea 0x94412c81790a0e 0xa6c300810f0aba 0x11443fc8a83052e))) (q (q (w 0x125424b8499061a 0x1dcc30584bf0156 0x1d94086801f0a12 0xe5a0cdc0e9007e) (w 0x34c082821f8876 0x1ae41fc808b01e2 0x21d434b86c30dfe 0x1cd44e485390726)) (q (w 0x184c60085e90b0a 0x96412d82af0ed6 0x11540cd84951082 0xfac01f876504b2) (w 0x184c60080ab102a 0x1dcc08685e90b0a 0xbec3b4801f0a12 0x34e38d82af0ed6)))) (q (q (q (w 0x1a2436388b90d2d 0xa5414b8049031a 0x12412980d28093 0x184c40a8c0107d6) (w 0x13a405584c30b0a 0x7c28487730bd2 0xabc3b582fb0ed2 0x34e01f8765021a)) (q (w 0x2fc0cdcc4f051d 0x2ac157876b159e 0x66a110cb3d0bf2 0x2bca0cdcb3d0bf2) (w 0x66c05f844107a6 0x96c32883eb0442 0x2ac12885b90b7e 0xbec3b4801f0bd2))) (q (q (w 0x1d9408682af0ed6 0x66e0698775007e 0x1cfc2a783871059 0x12fc16784670c86) (w 0x1dd459e85f90c16 0x66c14a817901a6 0x66e01f8765021a 0x1dd40cd85d9105d)) (q (w 0xf1c024419b81a6 0x30041c383eb105a 0x126c30f873f0ca2 0x94c434817908ce) (w 0x34c3ba85f90336 0x17a427480ab0986 0x1dac00f85090ee6 0xfc3b2810d055e))))) (q (q (q (q (w 0x12621181b8803f 0x1d94086830d003d 0x1ae454a401f807e 0x7ac59a8598807f) (w 0x108c63740d38abe 0x10f41cd83950042 0x2d5419e84010886 0x34c34a869b0a86)) (q (w 0x1dac2f48495166e 0x157c24a8ac1055e 0x1dbc26180ab092e 0x860558499003e) (w 0x2de18380b70edd 0x157c4378a25036d 0x17e424d865081a7 0x1dbc2af88150eea))) (q (q (w 0x7c05b8021061e 0x12b43e5842a803f 0xa02010c5d708c2 0x7c3b980ab092a) (w 0x12541d186fe803f 0x7c3b480ab08e2 0x125c24c83b0803f 0x276c10481b68157)) (q (w 0x7e00f810c816f 0x564210833d1575 0x182421f84430056 0x1bec61d419b8196) (w 0xfa0dbc55f0b6e 0x237c3ba403f8d2e 0x242c31f8841017e 0x16ec0a381ed02a6)))) (q (q (q (w 0x17cc29a84cb09a6 0x1da4157876b0f42 0xa620dcc01f0eda 0x2a9c3b2804d0096) (w 0x1a0c17484f70fd6 0x1db44208157050e 0x51c157876b003e 0x242c0658027017e)) (q (w 0x132c26985bd0b76 0xabc3b587a10be6 0x6e400f876d0ed2 0x2bbc3ba4157896e) (w 0x1db40ab852f0a62 0x309c3214157803e 0xd220dccbfb113a 0x55c08640cd819a))) (q (q (w 0x7ae21684ca82af 0x8861cd83e1154d 0xa060ab88310ee5 0x132c142c62f0885) (w 0x22cc21680cb176e 0x1f9c180830d0eca 0x125422b84590eea 0x1dac2f98a1b098e)) (q (w 0x1db415787a10ed2 0x4340ab8773003e 0x2122086c281096e 0x12742598ae307fa) (w 0x1e843b482c9105a 0x1dcc00f876d055e 0x7e08684b702ae 0x11c4251836108bd)))))) (q (q (q (q (q (w 0x7e00f871a821b 0x89c2ce840d0149 0x218430f854f0646 0x87441786431072) (w 0x55e59e85f9033a 0x3c440f820f1031 0x248c4dc421d84a6 0x89e23889290276)) (q (w 0xa06238841711ae 0x89e140810d044d 0xa0616b8b6f0a01 0x12b424a87fb044d) (w 0x266214ac40f08e2 0x284a14ec4711252 0x4ec14e400d801a 0x89c3248295055f))) (q (q (w 0xa56315821c844f 0x2042164c46d07dd 0x129449c42e9860a 0x2fc5b787c705ee) (w 0xb24315821d15fe 0xbee57f87c68593 0x18ac16480cb0439 0xa560658294843b)) (q (w 0xb3a164c2d70a01 0x269a167c84b0e42 0x190a188c4a30626 0xa062a584d70502) (w 0x6665a4819905f5 0xa0610e8281052a 0x249c17b801b01bd 0x11b404b839d1076)))) (q (q (q (w 0x8741408895084e 0x167416488fa81bf 0x11b441d8929017e 0x37c10e87ff084e) (w 0xb2660c86428503 0x6640b8831105f5 0x37c0ce821d052a 0x19140ab41718502)) (q (w 0x2dc43108545022e 0x190c487803711c2 0x2cf43928709105e 0x7c0388105017e) (w 0x89c0b887df0f5e 0xfc4628411781e2 0x5c459e809682af 0x5c43ef4097822e))) (q (q (w 0x39c15283328333 0x1ffc44a846d11f6 0x17342eb8097033a 0x5c459e8117105e) (w 0x128447b8020812f 0x2542010c5d70b9a 0x25e208bc171167a 0x6c1e2833501f6)) (q (w 0x45c2a582a50022 0x190c2e685d70042 0x2cf41138293105e 0x1a62010c92902e2) (w 0x16ec4d241178bb6 0xd040b984cb119a 0xb442a589370022 0x14bc417861f04fa))))) (q (q (q (q (w 0x7a10ecb3d0c86 0x21e2140c1990742 0xdc39882c9092a 0x16742a78281017e) (w 0x190c40485e9043a 0x20bc30f8611167a 0xde0cc809702e2 0x12841d98c050aad)) (q (w 0x484394409783fe 0xfb404a84fd14a2 0x1364259840d07e2 0x51c0ff809702da) (w 0x26b432180bf119a 0x5c441785cd167a 0x12841d98199003e 0x26ba01bc281006e))) (q (q (w 0x19d441c84b30602 0x184459e85fd0e0e 0x1eec3a2882f0c3e 0x5c411380371012) (w 0x1140268aa6806f 0x190447d8c84812b 0x2fe204bc5fb14c2 0xc7a0b6c6c3080a)) (q (w 0x250c00f41718a1e 0xedc42d8ac68333 0x16f412a8257029a 0x199210ec27904ea) (w 0x612079c0ed01e6 0x3cc463892f008a 0x3ce604867d0d0e 0x6163cd88750f39)))) (q (q (q (w 0x3ca113c3811035 0x1fa43e340f384a6 0xe5a12bc7c50f22 0x8d410a4281809a) (w 0x72400f421582ea 0xa5642082868393 0x181c52683bd04c9 0xa9615683fa84cb)) (q (w 0xa2e2e385dd0515 0x7a089c11305a9 0x1fa4398416582ca 0x8f419842c98e3e) (w 0xb465fa88be847b 0x16a216ac94d1269 0xafc51c42f78a92 0x9ec2de8948857f))) (q (q (w 0x81217dcc3703a2 0xbe44784311848e 0x14f4101886a8637 0x270c3ec43238bca) (w 0xcf63f287e30fa2 0xf121a4cafd0f39 0x2b341acc49d0942 0xd861a983330562)) (q (w 0x170c300815b15a9 0x14541a984df06b2 0x96454b437b8676 0xec41e183790d36) (w 0x2dac529897702a2 0xdec36e87370976 0x288c19d83391772 0x1bdc37a8181071e)))))))) (q (q (q (q (q (q (q (w 0x1b842f783330562 0x720a8c01f000e 0xda41b18379897a 0x25921b1c6df0dba) (w 0xa4c236835b06b2 0x2ee41e3840486f7 0xd8c1bd86e106ca 0xd2c1cb83e106da)) (q (w 0x54436f80710bca 0xccc19d801f026a 0xd8e60b86fc82a3 0x5441ed83610ab5) (w 0xccc0ea80370dc6 0xdac1ed805282a3 0x1cf2029c2b1000e 0x4d40298151049a))) (q (q (w 0x12b2029c333071e 0x105c029835306b2 0x14e19982b108e2 0x14c1b2846d06c5) (w 0x16242d141518562 0x5441d9854707aa 0x546158833303b6 0x75625183d50965)) (q (w 0x109c23685b31945 0x181c25181d506ca 0x80427f41d580a6 0xac40a081510c16) (w 0xd64511833909be 0xccc46e836508da 0x9a40ea415180a6 0x75619981410562)))) (q (q (q (w 0x1d0416b81210039 0x1b8401c80cb01ca 0x7540a885ff0c02 0x1bca0a8c0530676) (w 0xdb4651860f06f6 0xcec1ad8359111a 0xccc0a88517003e 0x75602986df0562)) (q (w 0x76e02080370de5 0xd140ed88c50dc5 0xd2c1cb83e106e6 0x1b841b285e9078e) (w 0x7c37a807103aa 0xac40a885170a12 0x14c36f833b026a 0x11b449382b082a3))) (q (q (w 0x14c0a8836906ce 0x5460ed86e280a7 0x6720eac51b003d 0x105c40b41db8dee) (w 0x9a647483dc8403 0x1e02178c60705e1 0x106c38b40d981b2 0xd162f88b928667)) (q (w 0xca1a9c6030ff9 0x12a417240338c02 0xd6e2f78bb885cb 0x18ea1b0c61d1815) (w 0x1c3ed436584be 0xda62f3853e86cf 0x10b2066c5f70199 0x83405b436b8b62))))) (q (q (q (q (w 0x8361898264816f 0x67a132c5ef0b09 0x17cc48e419f8a42 0x9606480248627) (w 0x7a148c29113ed 0x90c00f423f847e 0x5760ae801e8487 0x7a11bc237003d)) (q (w 0x92c00f42498492 0xdee28b801e8497 0x7a1cbc50d003d 0x144400f439b8a32) (w 0xe8e289801e8743 0x7a15bc2b7003d 0x8e400f42b98572 0x206040801e8473))) (q (q (w 0x7a03dc07b003d 0x1e400f407580ea 0x58e0b1801e80f3 0x7a15ac2b5003d) (w 0x64c00f41918322 0x65e0cb801e8327 0x7a0b0c161003d 0x1fc00f416782ce)) (q (w 0x6f60de801e80ff 0x7a0cac195003d 0x6fc00f41c18382 0x71e0e3801e837f) (w 0x68200fc1c3003d 0x69c0d141a1834e 0x5ce0d381728347 0x14920b7c1a702dd)))) (q (q (q (w 0x69c29141c3834e 0xf0e0d3851e876f 0xaea042c1a70109 0x24bc2e541a7834e) (w 0x1b84158807101d2 0xab445942bb8dbe 0x28544b486e4878b 0x11ac24a83c510e6)) (q (w 0x54419b83350576 0x14541bd86e10dbe 0x1b9215dc60f0562 0xcd407d8667142a) (w 0x1bcc0c086f3066e 0xdec28486f50576 0x11b422342bb8562 0xeb431f43d58bfe))) (q (q (w 0x14c1ea43dd85b6 0x277a15dc2bb066e 0x29440f38a3b04b2 0x60403881b30416) (w 0x11c410083a48417 0x18040b284e2874b 0x150407d8a1487ab 0x1bcc307836481f7)) (q (w 0x5e44ad86f514a2 0xac413f83350362 0xce430084e3028e 0x9fe03882bb00a6) (w 0xac21f0c1ff02dd 0xfb619b833501f6 0x122c244836f0a51 0xd145cc81b10c12)))))) (q (q (q (q (q (w 0xff40a386e1143a 0x15242d684e103ae 0xf0415881e5048e 0xce402980710776) (w 0x245c4fa41d782a2 0xb6c2458489125e 0x21d431f86e1070a 0x138437285ff0a5e)) (q (w 0x75c0b783ed09c6 0xaec13f815100e2 0x13720b7c33900a6 0x21ca0ebc4e307c2) (w 0x157440a880f0266 0x1bd452184fd0dca 0x170c2ff86e102de 0x14c19c827f03ae))) (q (q (w 0xaec19a81510562 0xac443d801c8267 0xc34379816f856e 0x2bf437941d78266) (w 0xaec1ea81d702de 0x5be099833900a6 0x2f820ebc24b038d 0x5bc37280fb02c2)) (q (w 0xcdc19a82b100a6 0x1b7a07dc1330576 0xcd402980fb074a 0x140a07dc2bb0782) (w 0x7541d24133832e 0xcd415880530dbe 0x1834099416f8782 0x53c05089f28267)))) (q (q (q (w 0x2abc372427f82a2 0x93443980e903be 0x32c0a881350de6 0x32040a1c1410286) (w 0x77e13f86dd01f6 0x4fc09b850509c1 0x54426180fb0a12 0x9fe37a80530562)) (q (w 0xaee0a780a10ba1 0x287219ac0cb02a2 0x203c0a18b7707c6 0xdb4297855d10ea) (w 0x2c742708ae10dbe 0x4fc0a0813703b6 0x1b7407d850904fe 0x77c37a860b066a))) (q (q (w 0x54419c80530562 0xd645718082826f 0x151c0a0824b003e 0x14c07d813f09c2) (w 0x2b34158813706f6 0x4fc270854706b2 0x4dc1bd805301f6 0xa145db41418562)) (q (w 0x50e06583410172 0x2842648285112d 0x10d431f41db8196 0x514372861310ea) (w 0x132c1a086df02de 0x17c41b581db099a 0x50436e813702a2 0x16f431784cc826f))))) (q (q (q (q (w 0x5062f8827b04ea 0x6d40d88753190d 0x5be0c88906828b 0x1b8423683630561) (w 0x21045374137826e 0x4dc158801d0dfa 0x13942d084b2803b 0x3ec09f860109c6)) (q (w 0xac409a825d0dba 0xae40a8833900a6 0x1b92029c01d026e 0x125425180fb8fd2) (w 0x7427b86f300a6 0x3ea00ec13702a2 0x2b340ee86f3092a 0x4d400e86df049a))) (q (q (w 0x1b8200ec2b102a2 0x7609b801d06f2 0x14e4d480cf0365 0x9ea067c5e91905) (w 0x8e06381050046 0xc40de8c110039 0x3ee15b81d68063 0xd3209ac5bf1819)) (q (w 0x114497413f879e 0x126460940459432 0x5462db86190caa 0x1d7415b823b0e5d) (w 0x180c14741bd8e26 0x141c0d083a083af 0x2b9c2b785d509fa 0x1fac641867083b7)))) (q (q (q (w 0x8ee30f8af083bf 0x78a12ec2b90651 0x24ea11cc2430472 0xaa2121c197056e) (w 0xdec2d6427f856e 0xa1620985470496 0x28a19ac5610961 0x1972028c0a700a2)) (q (w 0xa52051c65f1056 0x14dc5d440a781b6 0x1b6434e848d0466 0x1b0a14ac69b0cde) (w 0x9c0ac433987fe 0x9541a28279004f 0xd3633f869105b2 0xa421acc1670381))) (q (q (w 0x10e458a42918a62 0xa9a1b1c6130abe 0x72153c19501f2 0x16041f8878b14fa) (w 0x182c2d3850b097e 0x12c082436b8702 0x27ec4eb4047808e 0x2f0c4d8855d0b7a)) (q (w 0xfcc55a404b8302 0x12fc0b388c886f3 0xc5c1fd4167872e 0xeee301844a874b) (w 0xf061868c211325 0x10121bcc42706f1 0x8dc0f143cf8792 0xf8e16c8c7087c3))))))) (q (q (w 0x2f60cb83970179 0xd92014c6070051 0xfb6176813d0322 0xa9a1f7c15d013d) (w 0xa1a153c317056e 0x97615c825d07de 0xfbe1d081931829 0x2ef21f9c181113d)) (w 0x1043ca440f806e 0x1086020878e883f 0x42b806e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1842018980395655174),(3,1745097),(4,220453289377796),(5,77078356133924275555475638),(6,12215050373),(8,119860593524869),(9,1144052852139155509),(11,119860593524871),(13,119860593524883),(14,9798992004),(15,8560081975006121230376),(16,16980312119),(17,522446697188737029),(18,522464289576001541),(19,10773348923201055662101),(20,1148557009375174818),(22,936845489248256133),(24,6752256019234743697448),(25,1031425481684394036),(27,2072631),(28,116561655931021),(29,139649050722388),(30,127008962437172),(31,30830929174437167918293060),(32,2072759),(34,3800484189479333322759),(35,4764893191),(36,4501528025423680036883),(37,77078245372325211486478377),(40,936845489248239751),(41,207990551248641166323510034440),(42,1035927981531652233),(43,122060287320199),(44,463909248687333417),(45,13825794191),(47,1108007568621060231),(48,38388006922695450907066412),(58,79723788034088),(60,110510113611816),(61,79723788017704),(62,7674750854955835465861),(63,110510113595432),(64,110510650499112),(66,900795251014271017),(67,1103486374659940518),(68,17114554551),(69,846763051340308532),(72,112710479151237),(73,1040432681274720391),(74,454910296507867143),(75,9335079440773625217212),(79,17114325164),(80,563009882509713444),(81,77078097838970447452274850),(83,959367886706810932),(85,224308895670348),(87,76473782561670205083631636),(89,1080950232232017972),(91,69825900978223),(92,486445391383535689),(94,1040457421293019176),(102,55531041890309),(103,50583239294995),(104,86321663205428),(105,572019281995890735),(106,9298118361792853803060),(107,86321663090740),(108,8043753310768690602117),(109,117108525670452),(110,117107988668468),(111,139104394600501),(112,116558702747783),(113,1071984270166769830),(114,954845044417790005),(115,118761551192116),(121,30831298131823994318684164),(125,8892375579258008961064),(127,572013781216305193),(132,1139543209225240628),(133,1126021967331434643),(134,17114726601),(135,69827176570927),(136,135254024773833),(137,5172554247614385730405120943030418),(138,309503447969474753250602401796),(139,1480759518735630159382039777918980),(140,1031443076219117701),(142,846771848238809233),(143,4612140912229879193622),(153,8560329705973257527336),(154,2353007127723781081909164251332612),(155,80273342496821),(156,950323298754396180),(157,1695945),(158,103915527094324),(159,11953940570858649591812),(160,4612140933120600080404),(161,4612149944720049119285),(162,37783064388525123602513928),(168,314474251217316163496962408468),(171,9076843046387410673871),(172,10773348923201055662084),(173,9076797940012794961958),(174,95118829191208),(175,56629546852399),(176,125905692565544),(177,90718635196456),(178,125905154768936),(179,1040457422299242536),(180,828757449729155124),(181,73752924452052736723288116),(182,277328795266207825829244248134),(183,6973693510414113153064),(184,1085498367583961289),(185,1026915284114505769),(186,97926681115942210632744964),(187,604186074354943536040579342389),(194,9372080996613356224566),(196,17531416839961858464342022),(197,10847144912193109426215),(198,10847144907794660253702),(199,30829600855720029130375172),(200,100617059360808),(201,127005338427432),(202,100616522227752),(203,127005875298344),(204,1031427681042202664),(205,2353007129839880994182769282482216),(206,1966243),(207,594281042292887479575494295665),(208,819750800901324841),(209,1035923583015108649),(210,1035932929870848134),(211,101717039816745),(219,9076770931611183931475),(220,1148557009039409309),(221,9076870068535266394247),(222,138550747037736),(223,6789194543930004275240),(224,8560118009300832780328),(225,1080992018976014377),(226,1148557008704086178),(227,8560118009300832550952),(228,8560118009300698333224),(232,558479892791279660),(234,132506789158952),(235,7859159749997756579892),(236,463904850171043881),(237,5172623588276808392653242178584710),(238,2089161),(239,14942385167844750966788),(240,30829748429675369062522886),(241,102266259734690),(245,4280131069391414001717),(247,4685981958108189401125),(249,139103590523068),(253,9372026980363983765705),(256,14631444681),(257,563017031415865413),(261,504459788013723689),(262,1148539965468410018),(263,4575067280097163911190),(264,33247747683392912806502438),(266,3613134524131357200045536404837854034066989060),(267,61026586763311),(268,2353007127724150102341988797956100),(270,2353039319605005615076588847964180),(271,3431477243815175299080),(272,3726625152293264719880),(275,140203236409545),(277,16040190086),(283,11879702568),(284,1085469776657268776),(285,139104597270685),(286,132503769120943),(287,11879686184),(288,97311678341156),(289,1148544910854864936),(290,104465215660084),(292,11879456808),(293,16174686248),(294,12281839688),(295,77078097879481952907837597),(299,9372081013110996713556),(302,9408686251088772759592),(303,12282388532),(304,12550823988),(305,69217939977452939333476404),(306,563012081533165641),(308,81922609545268),(309,68916151235377858292924469),(314,32988905898004),(318,139104396026044),(319,9076653868811560468520),(320,328800158810701831),(321,103914923008052),(322,132506520756264),(323,846777896022474804),(324,9002857885867223318580),(325,1022420481855356980),(326,9002839868169239298100),(327,9002857882567748780084),(328,65289853135177458309832745),(330,20771479576708574390283750688870989864),(334,1144053407399117001),(335,4612194980714175078420),(336,563001636575420442),(337,69827176546367),(338,8855468580311439278132),(339,140200014569512),(341,9076626847213796294806),(342,1031429330310545460),(343,139654956941513),(344,131951194325124),(345,100616455241780),(346,101717106917416),(347,12416639016),(348,12415565864),(349,4612140928722553610260),(351,69826370838587),(352,563012081197359145),(353,37783211994021603106471980),(355,9408979023553902657698),(356,1144014371380240478),(357,1044962122311065735),(359,76473634987712128990232629),(360,824253300681654324),(361,140202632437915),(362,1148544361098919988),(366,21103786568223535939442643953273323524),(368,4686035995257410584622),(370,1148544913069695177),(371,103916399468596),(372,4685855830930679472166),(373,4169459600601727221800),(374,12684992564),(375,103914385612855),(376,140203840553179),(378,572017632728301606),(379,8892402626147359522989),(380,103915459944500),(381,307044192318060186777042665492),(382,1085494519158644788),(383,1139543212446818480),(386,4685720721841541398565),(389,4685756755037546512428),(392,8892393596405767504012),(393,3726625146244608327700),(397,779209057131175988),(398,8449437545956878884916),(399,1071984270166966473),(400,9408979023552896024738),(401,563017030543646797),(402,14899814545),(409,132500883095688),(410,508966138433626185),(411,950348591616016516),(412,14610330262619317436489),(414,76776087785532471915823172),(415,19275996689211984476503616796529999918),(418,68723436593188),(419,454917444139106381),(420,1144014369366458421),(421,43985364615209),(422,973058654090266867435919736872),(423,43985364615173),(424,67103352482007949974683703),(425,972894631594532916),(426,7969916788280344510597),(427,572025877320769606),(428,70126146975193350708174888),(429,68725584339012),(430,972894631258914949),(431,959370087072161844),(432,1148557008570138786),(433,4686036008454905978964),(434,9076622337566049583156),(435,9335137996364068733104),(436,572025878931587117),(437,76775645023141755679744146),(444,74357424381468231561560198),(445,132506789388328),(446,9408839333338694475817),(447,414377898989232148),(450,68726724976693),(452,30239925542919),(454,74357424394980680114176134),(456,135254628827271),(457,68726725238869),(459,128108608659496),(461,128108474212392),(462,1794261),(463,139102717616212),(464,132506789404712),(465,128108608430120),(466,1148549858656813108),(468,574474001738252496559116836999),(470,490921499461754888),(472,224306412503116),(474,9297978727659450310676),(475,1080992019110232105),(476,122604070346807),(477,972894631594459188),(478,1148544913472446654),(479,283753167957860360),(480,8523726903),(481,1080992019110461481),(482,9076829509195954044980),(485,279807093676073700546348187692),(487,504452641725202501),(488,2353039319001465177594693394219044),(489,40135865565191),(490,8560320698773867495464),(491,37783433390990833404969005),(494,4686035973815725793288),(495,140204713058511),(496,837766849014022184),(497,563013729055580180),(498,8560329700475900838021),(499,69827377619015),(500,69827377635407),(502,9076649365210858422312),(503,9076883578784056729640),(505,495452588020785193),(507,8560329705974465708239),(508,218257957208073),(509,1080968376455561268),(514,504452641725202508),(515,247615211566051757398566412292),(519,1148557008503029860),(527,139103656788022),(528,139101643276342),(530,1801489334609272850),(532,562979093835259945),(533,16980181064),(536,572019281996062790),(545,50583239688212),(546,1080994216388567092),(548,118761551593620),(550,2287643987311497232388),(551,9999400968),(553,463901001410486280),(558,1080981019094589574),(561,122060287819926),(564,13893181590),(571,563013731471810620),(573,4280086028997496553522),(574,1801492083388342290),(576,63775231475731),(577,29140346839060),(578,628949711360505988119847649435),(579,21460573363691889757585447),(583,191323345494100),(584,558497487125069900),(591,140203907571857),(595,68725651234869),(602,56629010030633),(606,14295474228),(608,1040432681274720431),(610,36876517633819180668436517),(615,454910296507981865),(616,16980287636),(618,981896882443313314),(624,1062977070777794724),(627,314455812589526081664652034054),(634,16107044936),(635,12416639028),(636,140203907670235),(637,9408920463560983109782),(640,32989040254996),(656,131953677492356),(659,572025879736991852),(661,1787975784867209222),(662,4612194981816908292169),(669,980486898678163469707078221865),(673,37480722248663321169739820),(681,130304812507261),(682,631425288912419899384035377314),(684,1135039063399170220),(694,277332120254906584634660798468),(696,1974473),(705,1144046262788341934),(707,1144046262788145326),(713,9371900821838244265992),(718,131956026753228),(719,166077070932410247141457475748926820073493),(723,130857387729097),(727,572025879736737840),(741,132503433396276),(744,486444288650321940),(753,12818243637),(762,1148519070922055732),(766,16980549684),(768,16443547700),(769,16443416628),(779,13489799240),(788,132506655170761),(795,68726725247036),(796,1148545463832297679),(798,4685981960860659916841),(799,69827377856572),(801,16980476092),(803,46733271195701),(811,33539064520726),(813,35062243352582662803062790),(815,140203706269886),(816,9298185943824139460677),(819,8523276326),(820,216055242866692),(821,218254266122244),(822,4612100396326377136148),(823,213858904293420),(824,222652312633348),(825,224851335888900),(827,2656511300495478931460),(828,3350793),(829,56631425687559),(832,3252517),(834,3350821),(837,3252519),(839,3350823),(840,216057927548972),(841,213861052039244),(842,217707194990636),(843,216060075294796),(844,222105241501740),(845,224854020571180),(849,220458121805900),(850,14646962515047495122948),(852,8523849838),(854,2576175538829833489089161882615852),(856,3252549),(857,3318085),(859,604184865318429938479321612437),(861,3252551),(863,222657145061452),(864,218259904036963),(865,217709342736460),(866,224307217989731),(868,3318109),(872,1130538761300000918),(883,33853944789827131569438764),(886,2535581003015998902780852609318953),(887,1098997070629675155),(888,33854018585804027250196524),(896,9408924967160140546100),(898,216057591799814),(903,8412422444675662381108),(908,572025879736918108),(917,68725584339004),(921,68726255394893),(923,68726255427661),(924,14295105608),(925,490925348289355796),(928,382843355748802580),(929,65289853518031261231456404),(931,309512213788597724866498904108),(933,1148557009308401870),(934,46731995824133),(937,68726255132717),(938,454900949786730537),(939,1108004268877717651),(940,139103657238630),(941,454893802491289620),(943,77077212183564285625335970),(944,19276098101260002734855728285442482217),(945,572025875709927444),(947,287220224957064504800886964228),(952,17531453724441157293981700),(956,572009384579162156),(957,287220224957064504802296365062),(959,287232314473546596622105116678),(961,309501634506904309066553769988),(962,727939572700690847966047551493),(963,55615199897253658359308340),(966,9297897684860685172788),(971,88255274414892394825711620),(975,563017031214735420),(978,135805121904694),(979,14497210513),(980,8560271153680745021573),(981,9371972920119111884869),(982,3136225745947043635222),(1001,1819484489450373164),(1006,4612235521361185718349),(1011,69827377741886),(1012,69827377741879),(1014,46733271162933),(1015,572025879736991845),(1016,463909248217432086),(1017,30829748465705265861550086),(1018,140203706269907),(1019,16107896977),(1020,67624126308374),(1021,8523595831),(1023,16980287684),(1025,572019281996062765),(1026,4612194980716322824245),(1030,1040450275272892566),(1031,69827377872990),(1032,46732935602212),(1033,1704143),(1034,69827377872958),(1036,32988906012692),(1037,140201827049670),(1038,6788924266922016686100),(1039,30240126828564),(1040,1139548161054310509),(1041,508966136688713776),(1042,3320765255823988736044),(1043,454892702778163205),(1044,9002857885865813893172),(1049,140200350515383),(1051,139104999415860),(1052,9335151484072333951121),(1054,563017031214342189),(1055,139104395829436),(1056,12684861492),(1057,628947897750361596845895303334),(1058,16980082797),(1061,16980336794),(1062,140203907514452),(1063,132506655170767),(1064,828762947891413044),(1065,69827377897575),(1066,463909248217456662),(1069,31131979875570177766735876),(1070,41875631369449486008200261808541991044),(1071,4686036006804833083445),(1073,32989040255012),(1074,30226466255621554296102916),(1075,56627600588807),(1077,59380540940356),(1078,9002857885867223064628),(1079,572024230469304367),(1081,382846104058011670),(1082,69827377856604),(1083,8523276338),(1085,1085468677548294301),(1086,8855464076159572877366),(1087,1085498367650955437),(1088,40135731363845),(1089,454914145604223049),(1090,981901281026252884),(1091,37783433390990831190089736),(1092,12617900199),(1093,76171219038349435975631020),(1094,40136872591401),(1095,132503500595252),(1096,8412616117598292582454),(1097,140200014692404),(1099,46733808074805),(1100,105011884277870),(1101,554006529867948052),(1102,17114833086),(1104,563009333223923732),(1105,846777894210412596),(1106,1022420481855488052),(1107,55615199843205515028537396),(1108,73753035317191154129543332),(1110,382843355278901268),(1111,4612194980716322824212),(1112,46732801359908),(1117,4612235521360849969229),(1118,69825297104947),(1120,463901001746030614),(1121,309519165997400627436425879556),(1122,4612190472718649008206),(1123,30240126844950),(1125,68916630976875148755574836),(1126,139099227979828),(1127,7674638263315883761806),(1128,1031443076219043973),(1129,454903698095939622),(1130,135254830129302),(1132,563005484866117705),(1133,554006531545792532),(1137,1085498367650930864),(1139,40135395975206),(1141,1148521271421845649),(1142,572024230469492830),(1145,631419243840446821342454792354),(1146,1040450275474071687),(1147,127008090243279),(1150,118760544854163),(1151,2089173),(1152,17114808503),(1153,109960826789897),(1154,558508482577014832),(1155,103915527094429),(1156,9003042556540749717573),(1158,60480052568102),(1159,86321998757940),(1160,8449437545957482864692),(1162,1144046262788087982),(1164,1139543212245098548),(1165,572019281996062758),(1167,828762948562600093),(1168,1112492474402897972),(1170,16175005903),(1171,16175005901),(1172,1794264),(1173,846777897297658001),(1174,4990062091780815136696132941717512),(1175,46732801130504),(1176,563012082606833700),(1177,12349464743),(1181,1148519072331612326),(1182,1080925488924762133),(1183,9076843046387410583663),(1184,16913170549),(1186,9076843046387410083975),(1189,572025879736934494),(1193,1085498367449571504),(1196,140202229678230),(1197,1085494519158849702),(1198,8449568153646620778548),(1199,572025877454987272),(1200,1787959289978093572),(1201,46733271146501),(1203,8523849751),(1206,270245117720600596),(1207,1044962121103253640),(1208,105011884302430),(1209,572019282331623472),(1210,846767450192248965),(1211,56631627399206),(1213,522446697188892677),(1214,125908712857806),(1217,9408947485154249990166),(1218,792713258406576209),(1221,54432000286740),(1222,10846928735012546469897),(1223,102266460979345),(1224,218256749289476),(1225,4161200178),(1226,4685981958111746252841),(1231,37480722248671019093557292),(1232,522468140417458196),(1233,4161200147),(1241,463926291654434857),(1243,454910296977907753),(1246,8523595835),(1247,140202431004822),(1248,1144014920800567422),(1250,572025879736918076),(1251,76170739305852197136924732),(1252,274751466596843564),(1253,12617908287),(1254,2535548814156867580247910194921476),(1255,563017029335531597),(1257,4612208489865736052791),(1258,563013731270230075),(1259,1148555359906676926),(1260,508963389318750249),(1261,69827176046639),(1262,46730720731144),(1263,504435047391412268),(1264,38387527091161907864109094),(1265,1040453574210502857),(1268,1135007721545826428),(1269,33853243714465441887322120),(1270,454892702644117512),(1271,56631627227183),(1272,522476937315917860),(1273,59380540940324),(1276,62129655373895),(1278,9408924972660920287408),(1282,522473088353935396),(1283,69825297096763),(1290,140201827025046),(1293,16175055053),(1294,43985364631593),(1295,855780697901908125),(1296,116010691780742),(1298,62127776063527),(1299,55528558764037),(1304,8449590689239293116622),(1307,139649856028784),(1308,69826370846779),(1309,3691397158),(1312,628947897750361596845895565510),(1314,8892375605650314944687),(1316,91811972677640),(1317,563013732344258651),(1318,1148550411030200482),(1320,463910897484898340),(1322,127008492921033),(1326,122060287565959),(1327,9076798002143725797522),(1329,109406306467881),(1331,9076870067985174544519),(1333,1765467134257324038),(1335,132503769120913),(1338,4280131069392286523469),(1339,15503941833),(1340,70125667463443971732283528),(1343,68727664771132),(1344,77078245480486929828659406),(1345,572017629976780822),(1352,563005485335814217),(1356,56631426162767),(1357,722992045518114597826852093956),(1361,139105000104165),(1362,4612194980716322824252),(1364,74357424381466582294118537),(1366,508963389319012425),(1369,1139543212379906212),(1370,1108004269884752022),(1371,104466222612529),(1375,30829305680793252013326340),(1377,4888635187575022654970029940457648),(1382,16175055049),(1385,131404458352765),(1388,4501446953483360460853),(1392,1071984270166999206),(1395,1148555360108077278),(1397,140203907473598),(1399,16980476061),(1401,27203967239142594794635270),(1404,12818243634),(1405,855785095948419229),(1406,4161200181),(1407,8523276341),(1408,9335137996365948010660),(1411,69825901027369),(1412,562982942461566996),(1416,122060287877321),(1417,17114734793),(1418,572025879736934462),(1425,238713322789208069),(1426,1135039063399170237),(1427,7674768869354344947848),(1430,1049465172316979241),(1433,8892375597402300121224),(1435,37783101318059662709833774),(1438,16980090932),(1441,1783487578738401321),(1443,69825632911422),(1445,8523395679929217761412),(1447,1144046262788145329),(1448,261235719509737512),(1451,828759100137685149),(1454,495452587550883862),(1455,563000534513369133),(1456,131957436235919),(1460,495452587550908438),(1461,4280108551390592573478),(1462,454892702778335252),(1463,116558701961237),(1465,418884249006489676),(1468,572024230469533775),(1469,26642407428),(1475,405368501919383624),(1477,1783494178157273166),(1479,571987392802971689),(1480,69822679662614),(1482,572013781216206870),(1484,40135395975204),(1485,34156250045217882449068076),(1486,4612194981816908029993),(1487,9076843046387409870887),(1488,9335137994714464559124),(1489,16980475965),(1491,34156176249234388490338350),(1495,382836208453361669),(1497,490943492714561614),(1498,97926090784102505085575189),(1499,454910296508039221),(1501,1139536611484385437),(1502,9408979013656820613174),(1506,9003096605238333579460),(1507,981881485521961093),(1509,13429734148748914294845),(1511,69827377356839),(1512,563013732343971891),(1514,1135026966891733116),(1516,1085495067505197167),(1525,140202632265839),(1529,247613700187344257582085865478),(1530,105015642783906),(1533,17114833134),(1534,287232616705001498078764646404),(1536,572024230469156911),(1537,418877101442629640),(1539,572019282331172911),(1544,101167352037523),(1546,74357830281905344559308966),(1549,8560262142083442729029),(1550,4990047236500343860770863308939272),(1551,572024230469533743),(1554,62129655373872),(1559,37782363340203724858834988),(1561,30225285519868054475153412),(1564,558480992504234021),(1566,132503903371409),(1567,98531217785704222159863814),(1572,279801652587471652243129090089),(1578,508967235126427693),(1586,2089176),(1588,8892375605649106927791),(1596,1139544858492682397),(1597,9224371949235441213587),(1599,114906549305452),(1612,224853684822022),(1613,9003056068993060839629),(1620,119988027666791615414214677),(1622,405366852517289988),(1626,563017579627978772),(1628,1704137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755658 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10b601b80410f21 0x2e8416b833b112d 0x2eda13ec0cb04fa 0x9ac3c9852f1746) (w 0xfca13ec78f04fa 0x166186805906a2 0x15bc4fe887f0aa9 0x20e017808286a3)) (q (w 0xfce3eb84b50f35 0x22a221acaf90cb9 0x16742be81e302c2 0xef432f85c50c4a) (w 0xef625f819d0cba 0x78c09e823f0651 0x197432f86250afa 0x3c43d644398572))) (q (q (w 0x6c00b8136887b 0x50c3c944478022 0x1c9a228c7910f2a 0x115639287290286) (w 0xe43a082d70621 0x5842a484e10676 0x1e44065845106f6 0x197431184468073)) (q (w 0x111e30384a315d6 0x2cb2228c49f0e05 0x102c2ba85ab05ee 0x115e3fa8a1485ef) (w 0x6c00b80110039 0x27f4471840b0023 0x15bc27c83a10496 0x141c02e8a14802f)))) (q (q (q (w 0x15bc3fa860503b6 0x6e2518ae70baa 0x640078015026d 0x4de1c8838c80bb) (w 0x1cba0edc9270021 0x17602e82b710f6 0x11b4492839d03b5 0xfbc25f888a83b7)) (q (w 0x223c198813d0ae6 0xe3615c824b0742 0x173c2b9819315c1 0xe84198838d027a) (w 0x7220c9c2b90496 0x6fa0fcc1f903fe 0x21420ffc19500ea 0x65615a819501f2))) (q (q (w 0x7e261851d003d 0xc8215ac47908f5 0xfc425943218946 0xe36251874b17f6) (w 0x103a1cec7590e51 0x6e4190852f0172 0x101a05cc6070946 0x16e42de883d155a)) (q (w 0x258c395827904ea 0x18bc4c541b984ca 0x1672190caad066a 0x144052808f0132) (w 0x1054206859c811f 0xe4c1e54099811e 0xcd6190865a814b 0x212a1f7c54d0c85))))) (q (q (q (q (w 0x15dc00881e3059a 0x2fec1ef883f07de 0x5400e42cd913a 0xcaa007c019001e) (w 0x1fc200ac23f013e 0x661b980f5030e 0x724059823f0225 0x228c0c8851d050e)) (q (w 0x24ec0cc80f702c6 0x97c1f68893074a 0xa9c15b819d0c0e 0x1e6c05c871e81eb) (w 0x93c39740b9801e 0x181c05c8041056e 0x107c3eb4113801e 0x2e6c63f41138226))) (q (q (w 0x66c244862f0966 0x9940dc82db0642 0x32c1f181430f32 0x24ac37c41918bd2) (w 0x93c39681b905ae 0x181c0a18191056e 0x32c00784a30bd2 0x1ca415b824e8323)) (q (w 0x181c08981910f2a 0x8fc04f4113801e 0x210400a83308323 0xbc407a40158572) (w 0x44c15c85f50e06 0x8fc1f040f5801e 0x44e32e832d0c4a 0x44a0cdcc2f0335)))) (q (q (q (w 0x6763f682d70bc6 0xae400a85f50df1 0x128c30380f5033a 0x93c39140f5801e) (w 0x6743c741b9856e 0x17d438341b98372 0x181c07a81b90572 0x1e6a07ac00f0946)) (q (w 0xa4166405d80ba 0xa1422a4029801e 0xe418b8447143e 0x29340e9824b00ba) (w 0x3d4014800f0946 0x3c2518607033a 0x69404181be8053 0x17d4194825d01c2))) (q (q (w 0x1c0400a82ed02ba 0x287a01cc24b0572 0x1e3c129872315f2 0x74c01c8029049a) (w 0x3d42c5824b149a 0x275a014c4a3001e 0x93c39240398aba 0x1763a48607056e)) (q (w 0x20f416b879f0efd 0x6418089830226 0x1e441298afd01e2 0x1d2430387c300ba) (w 0x10b44a087c50946 0xadc43d87248033 0x178c50f405d8e92 0x74c02e87910e4a)))))) (q (q (q (q (q (w 0x1d2400c824b149a 0xa425187af0f7e 0xae42fa87088033 0x6601487490032) (w 0x2b62014c4230159 0x18bc1e540838846 0x1d1c2cd40ad8912 0xc9a070c393184a)) (q (w 0x5bc0e340f58492 0xadc124808101ea 0x660ee80188227 0x2bea0b7c1ed0c6d) (w 0x30ca0d2c32f046e 0x140440f83e305b6 0x5439241b98bd6 0x140c1c5822a802b))) (q (q (w 0xcda02dc05b09fe 0x25643d4842f0752 0x11c453b8381044e 0x18e42098010838f) (w 0x128c57385d506a2 0x71442241d389f2 0x24020f6c79b04d6 0x7aa121c2430bb2)) (q (w 0x43432188910a5e 0x17a40e28361177a 0x42c07241c58946 0x1674090807b0c46) (w 0x1c0c20a808d013a 0x27c11f82f300b6 0xe5c31c83bd0966 0x1e3c4578793097e)))) (q (q (q (w 0x7143cd871f03ba 0x181400787990196 0x6412184a3002e 0x3c30284a3033a) (w 0x98414440178032 0xf6c222828681cb 0x180426f84e30d6e 0xae425f839702ca)) (q (w 0x67625182c68217 0x27c11f82ed0661 0x5c15c84a30872 0x5e00c8605001e) (w 0x287a0e2c2430031 0xc04124865f0afa 0x640078afd0e12 0x1e4439284a3002e))) (q (q (w 0x261200cc017038a 0x7162cb8595045a 0x5600c80170029 0x3a41b686d10cb9) (w 0x764460837d0602 0xdb402540178c0e 0x181c23284630bae 0x12e06280ce8033)) (q (w 0x87419086ed0159 0x17a41f18cb5107a 0x31419a866c818b 0x3162f4887301de) (w 0x1e6c00580b90f1d 0x27a45b0802c8017 0x13ec32f8bd5131e 0x240418b87130c4a))))) (q (q (q (q (w 0x128c007800b0082 0x7743c7400b85e2 0x24ba05cc0cb018a 0x263c5e340c59206) (w 0x11c410084ac819f 0x14845b080cf018a 0x189427d865f01d2 0x128c0078901062e)) (q (w 0x2e40ecc01505e2 0x128c00b80150016 0x3a427d400b802a 0x2e627a831710e6) (w 0x5c3cc41eb8946 0x128c00a800b03d6 0x69c078881c8017 0x32c0ec8795002f))) (q (q (w 0x2e00a85e90016 0xe620ecc52b0ecd 0x1a61ff806906e2 0x31ec4df838b0039) (w 0x7ae2ce86230b3a 0x10dc34a86c513a5 0x17a428081d90006 0x1b04041866a8007)) (q (w 0xc16c862d0d2a 0x8bc18482108007 0x20e129817b042e 0x12c33584a70d29) (w 0x53c21d89308097 0x20c02580030eb6 0x94c2148baf0712 0x22341ff8af28007)))) (q (q (q (w 0x3b408a4083943a 0x71a08ac87311ce 0x7663c9878f0a16 0x17e4480803703d9) (w 0x3c30e819d021a 0x1ee2086c00b0c0a 0x13ec11380e910e6 0x128c48083170bae)) (q (w 0x3c4107881e833b 0x6743cd82530fda 0x54005810d0196 0xdb449988f2821b) (w 0x20c179890705c6 0x4ac38182a111d6 0x21cc07580ef0246 0xa7c3c981d9097e))) (q (q (w 0x3c0d380cb0e3e 0x33c062419d802a 0x3a429080f90456 0x189427d865f044e) (w 0x240404483170bae 0x128c005800f033a 0x434001810d002a 0x2e00a800b09d2)) (q (w 0x21cc08a89911685 0x2e400b8798818b 0x17a4251800b127a 0xc0401c400b802a) (w 0x5e0c0829b16d2 0x40c14c825b0431 0x239c03580650202 0xe60c085e908a6))))))) (q (q (q (q (q (q (w 0x2e61ad89090725 0x40606b8975051d 0x17a41188b6b0071 0x273c5cd40398302) (w 0x4942dc8b690542 0x28ec07881310606 0x56c01c8181096a 0xc2434a40398302)) (q (w 0x5ba086c44d0606 0x4565cc81171186 0x3c4038844f0241 0xdb42eb881a822f) (w 0x3a42518855002e 0x1e6a00bc4a30032 0x2bcc09c401985aa 0x20c1b6836f142a))) (q (q (w 0x48c09580eb0542 0x2fc059844f0086 0x5aa041c0710bd2 0x212098c60105f2) (w 0xecc42e402d805a 0x2162ec85dd1502 0x27c0a382410659 0x18044208131051e)) (q (w 0x19641fa8a148263 0x4c42ec85df1502 0x1e3c29680830f26 0x128c30382d50f2a) (w 0xe3400a84710032 0x4c2041c00f0016 0x1e4c2278601010a 0x1e3c006852d00e2)))) (q (q (q (w 0x20c07482d50f2a 0x3c23883b70032 0x128c00a86070016 0x27a006cc65071a) (w 0x175c169865d023a 0x2cc1c58a150e06 0x224c42084a30c0e 0x7ac1ec81208033)) (q (w 0x115a041c4a30966 0x216251857b070e 0x12cc048808b0839 0x128c00c80850106) (w 0x27c05140199082 0x1c4227831a8107 0x216074878f0e06 0x20c04284f7049d))) (q (q (w 0x128c00a86070032 0x66007800b001a 0x2c4453b82e50b39 0x3400c808588e2) (w 0xb5438f400d8946 0x66006800b001e 0xbb438f84f71065 0x3425186070106)) (q (w 0x36007800b0032 0x2da200cc8a50d6d 0xfcc3eb830117d6 0x176421a40918526) (w 0x195c4e440a384a2 0x1f240bd8aa50296 0x1c422988e71732 0xcb4180844c8273))))) (q (q (q (q (w 0x4c409c822d0462 0x4c64208071089e 0x28c09880390f65 0x2c078874d0122) (w 0x5400684a30c0e 0x1ca2048c1dd071a 0x181c01b872f0072 0x24400680150946)) (q (w 0x24605982628073 0x1d3422681f71395 0x79442080f1022e 0x113418082448147) (w 0x3c43a68707022f 0x181c04181e50146 0xe400a800d0946 0x128c042800f0016))) (q (q (w 0xc0421e40858072 0x20c0f286f9048a 0x5400684a30c0e 0x214007800b0072) (w 0x1714176886c801b 0x240427b83a50ebe 0x128c005800f04be 0x21610584f48073)) (q (w 0x3c43a681170e21 0x2143ea808303ca 0x3425180390f32 0x2c00a800f0c0e) (w 0x3642080908017 0x1c2201cc3ff0581 0x3e4290822b019e 0xc5c27d865f0c4a)))) (q (q (q (w 0x1e4400789010112 0x10b2041c4a30016 0xc0c65440858016 0x3c457e810d020a) (w 0x94c21480710113 0x3a408f87bc8123 0xe040e389590a16 0x1ebc23880170f7e)) (q (w 0x94c4bd800f0122 0x1f1400a85eb0106 0x83200bc00b010a 0x12cc0908885011a) (w 0x41405f87251082 0x1c240ee87af00e2 0x5c251800f01e2 0x5e00580150106))) (q (q (w 0x42041c42d0f89 0x2bac32e86231436 0xc04042c6070946 0x21400b4091802e) (w 0x15240468310810b 0x33e12984288147 0x45e53f81f10c61 0x286c17b84510021)) (q (w 0x27c12384a31626 0x5c0428015062e 0x1e3c4488a62823f 0x142418b83190036) (w 0x47c2b781d302e2 0x5c2518015001e 0x79421e401b810a 0x6c0428015013e)))))) (q (q (q (q (q (w 0xb644ea40158122 0x2164b086948037 0x5600a884d002d 0x5e03a807b0561) (w 0x209203dc8ff0029 0x231a048cb7316be 0x25ec044409f9322 0x2adc2cc4089819e)) (q (w 0x191a067c3010c9a 0x5840e4411f940e 0x4e615f81d08263 0x9e413d814905bd) (w 0x9e461c827a82b7 0x135453c859c82d7 0xe5c26f416f801e 0x67616d896c82e3))) (q (q (w 0x472058c0b10241 0x12844be411d85e6 0x2d3c1ac41c7893a 0x304427f8387003a) (w 0x12fc0cb81330596 0x65c55441d38c1e 0xd0c1a741d99822 0x74e1cb81d283d7)) (q (w 0x21ea0f6c5670d59 0x21a0f8c00f056e 0x3c15b819717ea 0x247c11f8bf4810f) (w 0xb6c34a41f7801e 0x277c0d9420d85b2 0x5c07b81d8841f 0x766307846d084e)))) (q (q (q (w 0x4f20f1c00f03c5 0x3c483413d801e 0x85e00784d48423 0x2d5a10cc00f1695) (w 0x3c5fa4227801e 0x906007887a8457 0x2eea121c00f0b95 0x3c63c4245801e)) (q (w 0x93e0078838848f 0xd9212ec00f0559 0x3c0844263801e 0xa1600782d08213) (w 0xa9214cc00f0789 0x3c0d2429f801e 0x44e0078112834b 0x64a152c00f143d))) (q (q (w 0x3c11c4193801e 0xa9e00785f48473 0x28a007c00f07d9 0x30f4458822b028e) (w 0xdfc21f82d70b7e 0x85c1b340a38196 0x85e238892905fe 0x38a156c38107c9)) (q (w 0x4c2071c381032e 0x2dc0d941318736 0x60417442b182fa 0x7de0fb81a4857f) (w 0x722160c5bb087d 0x1e4a02ac1c100aa 0x1f42163c791099e 0xb363dd87c7099e))))) (q (q (q (q (w 0x5c625f85ff02e1 0x12fc0cb839709fd 0xa9663482a485a3 0xa942d685490455) (w 0x159c5a842d38a12 0x54c26485950b36 0xb5611f81e282a7 0x23446780510135)) (q (w 0x137c11f855880a3 0x1024008409b8392 0x1fc03c801c85c7 0x1e74089871480ff) (w 0x2a8c2ea8b0085cb 0xbb6026817485d3 0x27e34a81e1013d 0xb420f0c1e918a9))) (q (q (w 0x1c9c38f82d18c1a 0xadc0e942f18e52 0x25ec5bd853a83a7 0x22f44de85650c32) (w 0x4a409586550ca6 0xbe643982f78bd6 0x1acc33882ed0361 0x6c53f869904e6)) (q (w 0xefc60042ed8bd6 0x117422542ff845e 0x11b401080128623 0xc6630587a4862f) (w 0x10cc020839f0e05 0xbcc043431b88da 0x1cbc22e87430896 0xc6c3eb879b11ea)))) (q (q (q (w 0xc5c213846d071e 0x4e01b8012862f 0xb3c64d81570021 0x55e2fc84bf072e) (w 0xca62978aef0e3d 0x42135c04104d6 0xb3c2a7832b9026 0x12fc1cb815702ee)) (q (w 0x1043ca826b0bf2 0xc641c785eb085a 0x55c0de879a82af 0xc6a009c3170026) (w 0x21ca010c46d0042 0x1e720abc42d01e2 0x21cc0ab804105ee 0x860098021085a))) (q (q (w 0x3a40abc36d1569 0x2fc19d8105111a 0x1c423684d10ffe 0x11b43fb426b8c16) (w 0xbe43e242cf8e26 0x8400987e5059e 0x18fc043887c8027 0x112c16b82f30bfe)) (q (w 0xadc0fb40218e86 0xb3e3ca8729010f 0x4450284750121 0xb64137827316f2) (w 0x2714298871906ba 0x23d46088727003a 0x1c7c0cb82b703a6 0x2fc30984330bd6)))))))) (q (q (q (q (q (q (q (w 0x46236842711ee 0x2c241e982db013d 0x2afc19d82808123 0x2fc06081030892) (w 0x220418483030122 0x94c0788afd1476 0x1c640a381408123 0x9240ec8727037e)) (q (w 0x1be40cb82b703a6 0x1d404c409f8e3e 0x21f41da40758722 0x1d0c22582d70bfe) (w 0x1c0c124807508ba 0x21c213846d0c56 0x840084075813e 0x184c0878075017e))) (q (q (w 0x6fa008c42708da 0x65c15b824903b2 0x4401d879d0e2a 0xe3c0488319059e) (w 0x25c2008c46d0866 0x16bc0cd4021892e 0xf8c1a6869f0466 0x20f42f580cb100a)) (q (w 0x8419340758c26 0x1c6416b82d9052a 0x74c12487bd138e 0x1efc3c88709056e) (w 0x2bfc315810f00ea 0x4c309883d0022 0x3cc07888808043 0x20143e881d30f3a)))) (q (q (q (w 0x4401087d90f8e 0x55c44640118026 0x1124225833b0b86 0xf8c0424021884e) (w 0x5fc27340758bd6 0x3f446382970f06 0x94c4bd80750182 0xfdc52040858bd6)) (q (w 0x22340e187c906da 0x112c19d85c70bfe 0xe3c08280bf0892 0xc6417b842700e2) (w 0x184c17f883d010a 0x44236829100e2 0x94c04440858026 0xc4439840898bd6))) (q (q (w 0x17fc044879d11ea 0xa4404287d90fa2 0x44038846d084e 0x9c415a40858026) (w 0x5d4026848d0362 0x1ac4360866b0d92 0x1c42f586950d32 0x49c16240918182)) (q (w 0xb6412a89bd060e 0x24417640998c26 0x1c42f58887107a 0x164450e40918182) (w 0x24446989ed009a 0x1a41d88497101e 0x26434a869b0cd6 0xbdc44081050182))))) (q (q (q (q (w 0xbfc41e888705f2 0x1a603885eb0c26 0xf8c5d780c50fd9 0x2dea048c5eb0196) (w 0x3bc34a87f31646 0x28945bd83388133 0x8bc5cc88e7029a 0x4ac09182a10132)) (q (w 0x9940ce83e30122 0x1a43e385930196 0x1c400985eb010a 0x7bc13a40118022) (w 0x121c27940138906 0x16f412a806989e2 0x2162f5813904f2 0x24635f86ab05bd))) (q (q (w 0x10042dc86191032 0x73c069810f07fe 0x27e57f855f010a 0x11b426887f70e25) (w 0x4e0f08012818b 0x20a04fc55f013e 0x27c05f80cb018a 0x1043ce409f8022)) (q (w 0x3ce3f280c5806e 0x7fc1bc409f813e 0x183c3e3803b08da 0xcec2ff833c81fb) (w 0x11b421384490896 0x49e05f80cb0f8e 0x5e4031801f0371 0x220408281470612)))) (q (q (q (w 0x3c440f8afd1476 0x7e274838f04a6 0x72429081190a39 0xec07e846d03b2) (w 0x2b422140fd8f8e 0x2840ac834312c6 0x1a0434f823301c2 0x17ac1f186950d22)) (q (w 0x2c408e40e1900a 0x81429781c5002e 0x3d4115808d02c2 0x92410385630422) (w 0x226c41e4017856e 0x1f4400b80e105b6 0x1e7415b80fd100a 0x1c543988249003e))) (q (q (w 0x27c3158853024e 0x44274838f0bd6 0x17ac09c877a802f 0x4e2af8012803f) (w 0x27a204fc4d10105 0x1e9c010813701b2 0x1e6c39787130c1e 0x20c05f846d09a2)) (q (w 0x3fc17b8873020a 0x3cc038838f09d2 0x2352010c0170022 0x8bc05640b1838e) (w 0xc84150865b104a 0x183c05887c704ca 0x4ac09180ef0692 0x41410e80e90252)))))) (q (q (q (q (q (w 0x1f44093819d07c6 0x843158b9d10a6 0x13a42f5801700e2 0x19aa008c07b0022) (w 0xb5200bc68b0f0a 0x2f4413c4021846e 0x1043cc40b18bd6 0x21c3cc40d9806e)) (q (w 0x1ec3f18aff0e5a 0x53445640878022 0x259c08240e18686 0x1c403d87e301df) (w 0x1f32079c0d90fc2 0xcec2ff82d70eaa 0x109c224844b0e86 0x32c3e1872d08da))) (q (q (w 0x21c1c780f3017e 0x54432840118022 0x7b44d08824810f 0x1a6c055880f0aca) (w 0x1f5a079c5eb07c6 0x9f43c840f5873a 0xe3c57f879b03b6 0x37c3f240fd8022)) (q (w 0x1ec3ce411d80f6 0x4407e811d0247 0xb2c2ee809281fb 0xadc07d81c10062) (w 0xc60cb83a10496 0x3ee07e80f50022 0x1f9207ec07b0fb1 0x7c4397411d80f6)))) (q (q (q (w 0x5e41b6895a824f 0x51c19d81b1111a 0x17e42a28ab3178a 0x104163413780e2) (w 0x3d4135813701be 0x4206fc0fb0022 0x22f40ad414183b6 0x4a409586a7023e)) (q (w 0x32c07085eb16f6 0x37c0a087c510e6 0x9ac16640df81f6 0x4741c7807b026e) (w 0x3ec00880df01fa 0x276c5e781b281bf 0xd140a240fb8c26 0x2b4c152411f829e))) (q (q (w 0x106c38141298b56 0xe84125871f0252 0x37c0088aff0f2a 0x7c40188728826f) (w 0x1e4209bc1370022 0x2bfc07780cb03b6 0x4dc03880df0022 0x1a7c10a80168283)) (q (w 0x1a6c34886950d6a 0xc1c162401780e2 0x41c00b82d904aa 0x142452282110236) (w 0x184c2c587bd097e 0x2fc14980fb07ba 0x32c3df80c1018e 0x2dbc08f807101de))))) (q (q (q (q (w 0x442c580ef03b6 0x50409b807101be 0xe145d9801a802f 0x178c196401b8bd6) (w 0x76c3e382ef01f7 0x92c01881230e62 0x106c169410780f6 0x76c1668715146e)) (q (w 0x1c404481230e62 0x162c1c7807b020e 0x5c07e80df0022 0x76c13e8082802f) (w 0x226008838f0082 0x2bfc04481270f35 0x76c04140898022 0x41e03d80c481bf))) (q (q (w 0x226044811f823a 0x12ec548830100c1 0xb5c2408159064e 0x1a543b386710d02) (w 0x1d8c2f583e30d32 0x186077806d00ce 0x19e2b5830f1029 0x126400d406180c2)) (q (w 0x17ac16c89bd08ee 0x5640a187908037 0xadc1fc848103b6 0x3bc036824b00c2) (w 0xf8c03386950d02 0x18657f87630bd6 0x32c0ed805d0f21 0x5c0088aff00c2)))) (q (q (q (w 0xb5c07d405d8112 0x1cc2030c24b1612 0x1ec030812303e2 0x1b60ed87c680c3) (w 0x17403d80610196 0x5d202ec0110112 0x186359867106e6 0x22616d873b0161)) (q (w 0x2e62058c48303a1 0x281a07dc1490906 0x19ea093c1d10256 0x17ac3bd88190b7a) (w 0x3ec15881270257 0x1c40778071020a 0x57c1b78b8a824f 0x1c5434a81b30146))) (q (q (w 0x48c0758b7b10b6 0x1f1c070873101e2 0x4741f181db059a 0xe3c2f5807b020e) (w 0x49c07d8071020a 0x28e02e80170022 0x1702070c85b041d 0x13bc276864f08fa)) (q (w 0x2434f82350366 0x32c2f583730e0a 0xac4070861b04aa 0x2603880c70182) (w 0x216c34c88d300c1 0x30406380cb00e2 0x28741e7888c80c3 0x26f400484970932))))))) (q (q (q (q (q (q (w 0x1c415880610b16 0x18615186508013 0x1ad42dc817509de 0x27c40f48c9904ee) (w 0xeb45cc88670362 0x32c2f580090292 0x1b2004c071018e 0x28c00480cb00f6)) (q (w 0x2602e80170022 0x183c07b82670555 0x218c01385008023 0x1e542d38792802f) (w 0x74400b40278f1e 0x1f3a00bc6950d02 0x1d643eb405d8082 0x9c178805d05a2))) (q (q (w 0x150c1198596804f 0x1e6a036c6910d3e 0x3d2051c78f055e 0xf1c051805d03a6) (w 0x162c013855d00da 0x28e200bc0170c92 0x9c2ae80e1860e 0x17200bc01715fe)) (q (w 0x24541d980a3017a 0x2bfc01385830b0e 0x19242c58017040e 0x17ac262827a802f) (w 0x9540e88274804f 0x54a075c82702aa 0x20945d384cb0792 0x16f445e84970bd6)))) (q (q (q (w 0x17ac0e8827904ea 0x110c21240f78aca 0x166c00284c9004e 0x414201823300e6) (w 0x32b435086790d96 0xec424886930d46 0x17ac13d80eb0d7e 0x28c02081bc800b)) (q (w 0x194c24b8005078e 0x192407b82550c36 0x208c26540058aca 0x9e2f58825174e) (w 0x100c24781530881 0x8cc01383af08fe 0x1b6434f8275024a 0x1a6c34881d10d9e))) (q (q (w 0x5ac2de85bf04aa 0x17ac002864d0c96 0x2d1c01340058aca 0x40c0278233025e) (w 0x1a64338869516f6 0x1a4434f80c1018e 0x186424b8652804f 0x4b40274027804e)) (q (w 0x62c5bd80270206 0x1af4338868906ee 0x1a6c34c86910d2a 0x159400280c1018e) (w 0x9e004801715fe 0xc7a039c09f0f71 0x1254039809f8746 0x2fc0658027137a))))) (q (q (q (q (w 0x2bfc2ae80f5000a 0x182002c009002e 0x17ac09c82790b72 0x1cc0038082804f) (w 0x1401380bf0196 0x29d42ca40058012 0x242013c5eb0a66 0x1862f582790932)) (q (w 0x1cc0418a5501e9 0x9c03080bf0196 0x16d430c8655092a 0x159c087830f0b72) (w 0x2400b8005039e 0x8044b74005823e 0x1f4200bc3a314ee 0xc43c7402780f6))) (q (q (w 0x18612687948063 0x105c314824b1585 0xc41c08471000e 0x13d457f80610742) (w 0x1608f80050012 0x1e42030c07b0fc5 0xdaa039c7bd017a 0x2bfc3dd409191fa)) (q (w 0x24210800900f6 0x2f6115827e8147 0x30653b82011971 0x472051c0a301ea) (w 0x177405e40c795fe 0x31c3cd81970266 0x28c3dc83a30702 0x79400480f50c16)))) (q (q (q (w 0x10441714005800a 0x3ae1268792817b 0x12040358065031d 0x17ac11881b5035e) (w 0x41207ac1490396 0xe9c08780630132 0x2db419d85b904aa 0xdac3e7814f0626)) (q (w 0x93447e82010b16 0xe0403d847114ee 0x32c063879b023a 0x1ee43eb80070f8a) (w 0x26605180050012 0x1e6c04c80f50499 0x28c0028009018e 0x157c0098084800b))) (q (q (w 0x175406580ae810b 0x2662fc85eb02ee 0xbaa051c0070855 0x157c009806d0792) (w 0xf244cf406d8196 0x301c2da86191532 0x1b405b810f01a6 0x2a8a036c0cb0026)) (q (w 0x17e42a281770baa 0x17ac27a80eb03aa 0x1b446d40af8856 0x2bc04281cf021e) (w 0x25da036c0cb0bd6 0x1160658047008a 0x85a057c5eb17f9 0x2bc17d82bd0472)))))) (q (q (q (q (q (w 0x17ac04284f503aa 0xc3c04340af8856 0x33402280af0ad6 0x32c2f58aff00da) (w 0x2c2022c0a30106 0x258c15881b504aa 0x17ac035814d12f6 0x1acc09f406d8196)) (q (w 0x74434c837f112e 0x4d445840878196 0x2be06585eb10ce 0x15ac0be830f05e9) (w 0x14542a280988163 0x19442af84f501d6 0x21c12a861b060e 0x2c421580af0292))) (q (q (w 0x28c04180ff00da 0x95417d406d808a 0x1b40a78b6d04ea 0x2c405180830196) (w 0x11608f80450bd6 0x1ec3dd80070f8d 0x14004804480db 0x21e00387b8808b)) (q (w 0x7e2af8013003d 0x11400480870f89 0xc3c4828654810f 0x6dc042843f016e) (w 0x1e6c307824d0abe 0x11c406585eb15fe 0x4ac08240858f72 0x4c00f813900ca)))) (q (q (q (w 0x1e6c065824d0abe 0x21c04280b1057e 0x160228009000a 0x1f9400481dd0f71) (w 0x23a002c045000a 0x4e03e801d00ee 0x1cc200fc07b0f75 0x2f4593404580f6)) (q (w 0x1f1a03bc2490102 0xc43d94085802a 0x21e0ed87ae8063 0x1c8a047c24d0f1d) (w 0x2663c782b703ee 0x1c3df838100e5 0x1e441d180e280e7 0x149c2ae80070f7e))) (q (q (w 0x5ba039c0730a62 0xe8c53b808100ee 0x11c43ca871f0e06 0x28e098822a80ef) (w 0xe6c12480810226 0xadc39487c90e1a 0x1ea447e819e815f 0x2bc1d18a770702)) (q (w 0x162c2388077056e 0x2bfc04c807310be 0x16aa039c009000a 0x1c3c840778496) (w 0x1e54094871e8133 0x75420b824d0496 0x1cc27a8aff0062 0x23b2018c0050012))))) (q (q (q (q (w 0x2c543ee883d0ef2 0x1ce30985eb0abe 0x262057caff011d 0x25dc0ac40b1849a) (w 0xeac19d836d115a 0x18c012898d1666 0x32c20b81d50bd6 0x1a54340868b01de)) (q (w 0x224033847107c6 0x2bc57f80b10196 0x17ac018807309ea 0x1b2012c0050012) (w 0x2044b740318012 0x5453b82010e2a 0x7c1d180310866 0xa433b40638012))) (q (q (w 0x24bc0c381250046 0xc451d89930196 0x17ac004825301e2 0x2e6c4f780688047) (w 0x1cdc4508393014a 0x28a014c4bb0a62 0x1c5417282490102 0x11401480270736)) (q (w 0x32c005808907c6 0x48c15b80310866 0x142f5858b0046 0x3f430b8009003e) (w 0x24012801f00c6 0x2c54067894a8017 0x1dec3d981a705ae 0x17c437860b0c1e)))) (q (q (q (w 0x7405f83fd0086 0x1bbc22584af107a 0x1ec42ff8119038e 0x1c8c04384f50522) (w 0x10cc003846d084e 0x184c00580090bd6 0xe040484023800a 0x1d40d58304804b)) (q (w 0x28145da85d08053 0x14c438c86af1262 0x43c3de866f029e 0x1efc012883d0036) (w 0x2c404c858b00e6 0x11c430986490bd6 0x122c0ef401b95fe 0x1a64079806b00ca))) (q (q (w 0x185c018c10f01de 0x6c065808907c6 0x184c00580090bd6 0x204200dc023000a) (w 0x2245d78b8f0052 0xc404740298196 0x32c04483e30052 0x17ac011801b0f5e)) (q (w 0x14309800b0012 0x8e06582ba8037 0x2304013862901f9 0x93409180f10eb6) (w 0x1b2014c061003e 0x6c00580290196 0xdd427840298012 0x21945cd85bd17e6))))))))) (q (q (q (q (q (q (q (q (w 0x1d0439582790916 0xf8c044837f12c6 0x2b402540318bd6 0x2dec2c98065035a) (w 0xc41f18089041a 0x9ec4bd802301fa 0x1c00a87c70196 0x6c004801f000a)) (q (w 0x12e2f5800b0052 0x8bc4ec80ad0581 0x2a642ca40638bd6 0x2842448c2f1736) (w 0x16fc136843f139e 0x18c02585b90b7a 0x22401180fd0062 0x543e380cb07c6))) (q (q (w 0x6c004801f000e 0x17ac002800b0052 0x9400181228063 0x11c4013803109d2) (w 0x1c00a87c70046 0x2c00280290b16 0xe004801b003e 0x442002c0bd0025)) (q (w 0x182c0fd836b085e 0xfa41ca400988e2 0x157c1e0400b87ce 0xd7c4a2801c8027) (w 0xf541ed8b250136 0x12fc1cb817102ce 0xae40b286010c16 0x12f4397401b8006)))) (q (q (q (w 0x8dc0f140238006 0xc6c01b8022804b 0xc25e40298046 0x12e06e88d08063) (w 0xc0b2837b05d1 0x19e45284de80c7 0x24840df82370279 0xc02f805714ba)) (q (w 0xa5c0bd87d280bf 0xc2434d40698536 0xec435f80690606 0xc15c80a680d3) (w 0x13bc1ab816c80d7 0xf043338499092e 0xc02540738fd2 0x6c03987d48097))) (q (q (w 0x1ce403d81db0fc6 0xa431584330986 0x1794219836280eb 0x6c394407b8052) (w 0x162c03d80290c56 0x114001816500d6 0x1d4001816500d6 0xc25e87228037)) (q (w 0x1ee5ca87b280eb 0x114c15881e713c1 0x206038818114a2 0x76c00184bd0e59) (w 0x3c4003807a810f 0x1ec219806c80f7 0x39c1c8801c80db 0x11b447b804b1462))))) (q (q (q (q (w 0xc03684270c16 0x125c624404b8036 0x3bc4d1805304b2 0xbfc18689930fd2) (w 0x10cc029c0030c26 0x1b6309888712be 0x14e4af888700a5 0xa403885e500d9)) (q (w 0x6e00d80870096 0xc00d84bd0089 0x2dcc1018c028037 0xf34101834a8053) (w 0x179443a81170dce 0xc153404b8c26 0xc25e871e80db 0xa4025401b8036))) (q (q (w 0x1ee30980710bca 0x444ae80f90039 0x97c27b8033050a 0xd4a00dc01b0006) (w 0x7e403340878006 0x5940e4860103ea 0x228c00e40678006 0x22600188411052)) (q (w 0x2cc444822914cd 0x18044668245049e 0x246001860b097e 0x9840e480670049) (w 0x2104006828900f2 0xae41cd81650c02 0x1e435b400d8006 0xa1c45281c90112)))) (q (q (q (w 0x1804420824b0572 0xc1bd81650036 0x18c45e58634804b 0xc17380e480cf) (w 0x180400c828680f3 0xa2200cc0030036 0xc14640898006 0x28600181688137)) (q (w 0xa3a051c00309ed 0xc14340a58006 0x2b600180da814f 0x17f2057c00301b9) (w 0xc30140b18006 0x2f60018600816f 0x982063c00304bd 0xc14140cb8006))) (q (q (w 0x33e0018b3c819b 0x20da069c0030279 0xc45140db8006 0x38e001831c81bb) (w 0x232a072c0031149 0xc07340eb8006 0x3ce001886c81cf 0x244207ac003121d)) (q (w 0xc48c40f78006 0x3fe00188a681f7 0x1e5a081c0031241 0xc3c641078006) (w 0x45e001870e8227 0xb0a08cc0030485 0xc185411d8006 0x49e001835e824b)))))) (q (q (q (q (q (w 0x2a6a094c00304b9 0xc01e412b8006 0x4be0018262807b 0xb82098c00310a1) (w 0xc08441338006 0x35600180d48213 0xbf209ac00304d1 0xc15941378006)) (q (w 0x34600180d08273 0x2102019c0030065 0xc059413d8006 0x4fe00187868167) (w 0x22a06bc00301ad 0xc461408b8006 0x50e00183fa8283 0xae20a2c00302c9))) (q (q (w 0xc14c41498006 0x53e001828a829b 0x5720a8c00302c5 0xc0cc41538006) (w 0x55e001829e82ab 0xeea0acc0030325 0xc0eb415b8006 0x57e001819482bb)) (q (w 0x42a007c003001d 0xc080410b8006 0xe00181148203 0x29202cc3b900b1) (w 0x2ec2424115828e 0x32c080811b003a 0x30541c581e30422 0x4dc25f80bd12b6)))) (q (q (q (w 0x68205dc60b0a12 0x32e27f81bb1112 0x70206bc0d70039 0x92c03b8055044a) (w 0x51431484170292 0x94397405586f6 0x642a985a480ef 0x20542ae81490496)) (q (w 0x1dc186837b028a 0x11200cc06300aa 0x1f5a00cc019004a 0x47c02ac037160e) (w 0x125456640638c52 0x254a08dc7e900ef 0x3c45ae855d146e 0x18c08d80fd0302))) (q (q (w 0x6c00a80190c52 0x5ec24c856c80c7 0x1d3454189a302fe 0x3c418686670ff6) (w 0x20c08f8b070237 0x6209bc01b0032 0x125c03d4161960e 0x1ebc038895f0ff6)) (q (w 0x6c03180190986 0x640b0811b026e 0x4de105801e80f7 0xccc20d89450059) (w 0x182c02d8715146e 0x1f6425f8509109e 0x54031807b026e 0x21da00cc0190036))))) (q (q (q (q (w 0x52409e808904a2 0xb605e81450e5a 0x13d401680810235 0x18400d80190f86) (w 0x122c02540198032 0x9438f402d875e 0x1c7a012c0190f32 0x643cc879b01f6)) (q (w 0x642b887988097 0x19cc0c1810680b7 0x122403340618d0a 0x182031c6e90762) (w 0x2ea030c0c90186 0x184083879502f2 0x18ac07780bf0192 0x257c01680630d0a))) (q (q (w 0x184c02d808f00e2 0x17a401286490096 0x6c00c87910f32 0x9600c871f0986) (w 0x6401280150f39 0x96416e40198036 0x1d344d1817f07d6 0x1fec4c983c1092e)) (q (w 0x96078830d0cce 0x222016c0130031 0x264c3948251027a 0xb5c072404b8292) (w 0x16e05e872b0172 0x2f4016830d0095 0x2cdc1eb402d828a 0x199a025c5ef185e)))) (q (q (q (w 0xe5c30583c1173e 0x154016c02d097e 0x18621587b880ab 0x1fe414d80490d49) (w 0x1262f486c11322 0x18e118822f0d31 0xb2033c0ed13b9 0x18400d8083004a)) (q (w 0x162c32480550012 0x1d344e640558032 0x16fc12d89cf004a 0x3c45c8829702fe) (w 0x1fa458a84990f7e 0x184c00d84c3061a 0x1ee01680550032 0x16fc0bf89cf1399))) (q (q (w 0x199c4d184990e9a 0xc343f480f11326 0x6c3d780bb8c26 0x24261802d00aa) (w 0x642c5864900f6 0x184c03880528193 0xb402a85e500a7 0x30fa072c0c90032)) (q (w 0x124000806f0686 0x126424b86c30d76 0x394132830d0fd2 0x130c03d84e90192) (w 0x600c8055005a 0x1a645c585390c61 0xb62f786710cd6 0x10ec02340398072))))))) (q (q (q (q (q (q (w 0x18c41a58a1d15e6 0x15942c785910726 0x472023c5ef0c26 0xb45c58537039a) (w 0xb62f7866b139a 0x264c1808021064d 0xbbc03c808904a2 0x5240428145017a)) (q (w 0x8600080450036 0x4f40d281910661 0x219c05981148093 0x114016813d0086) (w 0x9442dc825b0ac2 0x28ec5b4874d0612 0x2f426180f1096a 0x404280190b16))) (q (q (w 0x3f401081810036 0x5400f811f0012 0x6c00c858b0002 0x5fc0bd8038803f) (w 0xa6c3fc844d04b2 0x1d3403880671326 0x8c43b8402d81e2 0xe60388b990362)) (q (w 0x19ac0018c251715 0x94451d83890352 0xe40a38141014a 0x4f401683090606) (w 0x41408f8045017e 0x1c403380f10e9a 0x6c0008085017a 0x6010801f0032)))) (q (q (q (w 0x642c5800d0e3d 0x12c09940038002 0x16c08783070932 0x1e6c3098b151296) (w 0x6c3c880bd048e 0x1c7c00c855f0002 0x5140a4810b0f2a 0x400d80190b16)) (q (w 0xe00081230006 0xa72006c0010245 0x1e6c067813b03e6 0x214c000800d0c92) (w 0x3432480090f2a 0x2600080190b16 0x36c12786111131 0x1c0c38f800d819e))) (q (q (w 0x405e88530f36 0x409180190abe 0x2bbc26c8090803f 0x162c00f87950e06) (w 0x8600080cf0032 0x8412782290195 0x12fc05e80cf048a 0x1e5438f83190e06)) (q (w 0x860008003003e 0x2940c282510b3d 0x24b40a3858d0172 0x130c2ae8047036a) (w 0x5425f8319017a 0x184c38f813d0bd2 0x30c05f826512be 0x1c4010879b01de))))) (q (q (q (q (w 0x48c00c80090f1e 0x1e44001801f0f2a 0x1e6c354801b0002 0x600081230042) (w 0x40aa860f001d 0x7405f80e28007 0x1c407480f9020a 0xcc008824d029a)) (q (w 0xc00080c70146 0x1be2004c0010c1e 0x68c10d8223013a 0x3dc0718035005e) (w 0x5340ab82a901f2 0x242c581290146 0x401e80c70c1e 0x3cc00e40018006))) (q (q (w 0x26a001c0b7024e 0x2605b80af02a2 0x52411f8153037d 0x740a880a68033) (w 0x6a00fc0b30037 0x4400e401b824e 0x57c0a4815302a2 0x8606880d68023)) (q (w 0x16f439b83691049 0x125c24c899304b2 0x3c454182130ff6 0x1d82016c667061a) (w 0x159424b85bd04b2 0x1d3422687f91802 0xc341e087fb1326 0x3072017c5e901e2)))) (q (q (q (w 0x257c46240338972 0x93403880ff136e 0x1743c940358146 0xe600087cf006e) (w 0x10cc00380730f61 0x2a0a01ec0010072 0xc3412581d517b2 0x11c420b805901e2)) (q (w 0x11e00080390f9a 0x1c2c39382ef14dd 0x11c3d880810292 0x43e6803d0f7a) (w 0x11e24a87fa807b 0x109c23680e714be 0x46c0ac404b8526 0x1f343e480390c56))) (q (q (w 0x182c02587bd0002 0xf6000803d0f92 0xf43c981190f99 0xc8c412403d8002) (w 0x15603b87fa8097 0x125c44183470921 0x1fec2de85bf0932 0xf403080df10ee)) (q (w 0x12c378405580aa 0x84c2de825906d2 0x199c43b8499092e 0x184c01e83c10fd2) (w 0x1e4202ac0550097 0x16602a81db0232 0x1cba02dc1090f35 0x16c020805d8482)))))) (q (q (q (q (q (w 0x20fc157405b8292 0xe3c126879b019e 0xcaa037c0550c92 0x33c41f80b10476) (w 0x172039c79b0e3e 0xff403980410146 0x16c037808f136e 0x16e02c803d00aa)) (q (w 0x7ac01f84bb0255 0x2c5c58681118a 0x101201fc8d901fe 0x2e46c89b70016) (w 0x52409e823d044d 0xd0401f405d8496 0x1540a48571011e 0xf42f3805b0e6e))) (q (q (w 0xd04005403f80b2 0x1cdc01f8571011e 0x15401e805900b6 0x2c1c784f48017) (w 0x36402587e0807f 0x84396404b8016 0x440af800f014e 0x56a02ac0a30c1e)) (q (w 0x1f0c05f842708da 0x154038803501de 0x3643f0804b0f32 0xf4005803f0f6e) (w 0x86402b8a208017 0x604535403593c6 0xf651381b30cd2 0x17a01fc53d1175)))) (q (q (q (w 0x24225801d019a 0x109c05b8a5f0ba6 0x17b401f400981ce 0xfe0fe8172803b) (w 0x2dc090810102ba 0x1eba025c001015a 0x4c005405580ea 0x184441089728027)) (q (w 0x3840c4810f0412 0x4c3cd80cf0162 0x200c218890d009a 0x4e00580390abe) (w 0x11b400480d50035 0x27c33040098292 0x2afc02180090106 0xf445d384cb0056))) (q (q (w 0x16f412c8495092e 0x268c2ae85670aca 0xf0443b86670ff6 0xe42f3800b061a) (w 0x4c00080370fae 0x26423680968013 0x43cd80cf0106 0x2c4123871e8027)) (q (w 0x26004879b0292 0x3c09780dd0031 0x2c2c581310a42 0x2a00cc2b70c1e) (w 0x1043eb401b9236 0x640bc81970036 0x1e6a004c0390012 0x244ca863d0652))))) (q (q (q (q (w 0x20a00cc0390016 0x2401b802f0046 0x24fa011c0390016 0x2c406d800d0baa) (w 0x2234381836d0e3e 0x30403081c31122 0x1e6c18c80130f2a 0x242c580190046)) (q (w 0x1cba006c0010016 0x28c09785210142 0x6c0bc80410272 0x2c006860f0b16) (w 0x4442ce40138072 0x3cc06e85c906aa 0x29dc1c088fd033e 0x31c005858b08e2))) (q (q (w 0xfc09040198c1e 0x1cbc010808b0226 0x24c06987130002 0x10405187d70982) (w 0x31c14980090026 0xf043c94009801a 0x1fbc000800b0abe 0x36004800b0abe)) (q (w 0x4e00080310e4d 0x5c15680470069 0x43c984710746 0x3bc026821e8037) (w 0x1a3c1fc8875031a 0x268c12c86c3166e 0x43c24b84990156 0xc3443b86670ff6)))) (q (q (q (w 0x1ef400582650c26 0x1ec400080090026 0x343c987c90036 0xb43df40138002) (w 0x53c520401b800e 0x1fc01a87570942 0xe8c1c08017055a 0x2c2c586490c16)) (q (w 0x6c3ca402388e2 0x1efa00dc1490046 0x1ecc394813f0062 0x16f419f40238016) (w 0x3c443b84970cae 0xae018864904ae 0x39c52f84950591 0xac392842708da))) (q (q (w 0x2de4315864900aa 0x8c3058613183e 0x14c431f82d70036 0x524009800b0bca) (w 0x4c0168009001a 0xc43c8402b8012 0xac3c7871f027e 0x14c431f82d70036)) (q (w 0x2c00681490026 0x2ec3de400d8012 0x4004838f000e 0x2c02987b08027) (w 0x9400080090bca 0x2c3c980130f62 0x95a009c001001a 0x29dc10084af092a)))))))) (q (q (q (q (q (w 0x1c23886490f7e 0x9601680088037 0x4940a582310369 0x1c40148a4b0fce) (w 0x18ac012801b00aa 0x2de431e89c50bca 0x4c38c86130a62 0x6e0058009001a)) (q (w 0x26f420180630b35 0x29dc10084af092a 0x96005838f08e2 0x26dc26585910065) (w 0x70c3c7889100e2 0x1a5c35f86cd004a 0xc43c8801d0726 0x6c18c87950e3e))) (q (q (w 0x18f42f2858b0a4e 0x24309853116f2 0x400680130016 0x29c08b8726801b) (w 0x183c0af800f0022 0x210a007c0010146 0x29c0a781471492 0x1ec403880ef017e)) (q (w 0x130406980190386 0x28c00788530f92 0x31c005858b0c92 0x4004800d0c1e) (w 0x1ca400c8722801f 0x29c09a8021027e 0xb5c0af82b70022 0x4600585310c7e)))) (q (q (q (w 0x1e00380190f7d 0x22c3f383010285 0xc3848a4b0e4a 0x8c03880930052) (w 0x184c2c5800700aa 0x440518565018e 0x18fc16b85270abe 0x2c007853110ea)) (q (w 0xe00680090bca 0x166c24a89bd00c5 0x643868403064a 0x2340b940078016) (w 0x1c1c05381210116 0x8c39180930042 0x1afc34b86cd000e 0xc00e8393027e))) (q (q (w 0x15942af80110146 0x14c431f852705ae 0x2c0048613001e 0xe000800d018e) (w 0x177c043847301d5 0x1e000813d0096 0x21401d806b0e61 0x17439840098006)) (q (w 0xe44100400b8006 0xcec0a383a70206 0xe0c07e833d13e2 0x52403f801f002e) (w 0x1f443f185310bce 0x4f423880c50fca 0x1f62006c0030002 0x3d44f980b5101a))))) (q (q (q (q (w 0x10bc06880a7028e 0x14c40a4813d001a 0x3143f287d10fc6 0x36000800308e2) (w 0x1eea007c0030e61 0x1f8c007813f001a 0x3143f280090016 0x400181490fa2)) (q (w 0x2e0a480490013 0x2c0a4806d0df1 0xf0c60d40098012 0x162c274886b1366) (w 0x2e1a005c0010012 0x14c4612859b0e66 0x2140038044801b 0x10cc003c0030012))) (q (q (w 0xd0411089ea8023 0x40134013800e 0x106438a40178006 0x47c29884710016) (w 0xe3c2b884f5002e 0x194027400b8006 0xc0c096866b0ee2 0x43422680a913f2)) (q (w 0x8b4118800500d2 0x3c43a68715001a 0x14c400783930e6e 0x1f6453b811f002e) (w 0xe3c2b884f50016 0x5400180070012 0x25401e40058022 0x884033888d0366)))) (q (q (q (w 0x1eec03880170f56 0xc0048007000a 0x3c4034400b8002 0x88400587530012) (w 0x1f94038873711b2 0x1401b87bb0f56 0xc0048007002e 0x600880150002)) (q (w 0xc544e0846900a1 0x8b4193807d0456 0x4f438a800d0832 0x934298800f0726) (w 0x1e7408f80a3071e 0x1600080070006 0x1c409f88d90025 0x47c39b80050f76))) (q (w 0x1c00b879d0146 0x5400080030012 0x22 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2170 107)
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
  have u131 := (R Z3340 u205 205)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755658 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1111 85),Z2023,(R u121 Z2981 121)⟩,⟨Z186,Z1330,(R u101 Z2316 101),Z3491⟩,⟨(R u16 (R u12 Z570 12) 16),Z1553,Z2643,(R Z3901 u8 8)⟩,⟨Z945,(R u107 Z1799 107),Z2853,Z4042⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1166 85),(R u57 Z2070 57),(R u121 Z3138 121)⟩,⟨Z402,Z1375,(R u112 (R u107 Z2413 107) 112),Z3550⟩,⟨(R (R Z723 u80 80) u110 110),(R u96 Z1634 96),(R Z2697 u124 124),(R Z3948 u14 14)⟩,⟨Z983,Z1850,Z2897,Z4082⟩⟩,⟨⟨Z87,Z1220,(R (R Z2141 u44 44) u170 170),(R (R Z3207 u110 110) u128 128)⟩,⟨(R u12 Z462 12),(R u21 Z1452 21),Z2537,Z3663⟩,⟨(R u85 (R u65 Z868 65) 85),Z1726,(R Z2776 u53 53),Z3992⟩,⟨Z1037,(R u101 Z1898 101),(R (R (R u57 Z2929 57) u59 59) u185 185),Z4119⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1268 121),(R u107 Z2217 107),(R Z3262 u128 128)⟩,⟨(R Z507 u76 76),(R u96 Z1527 96),Z2590,Z3769⟩,⟨Z922,Z1758,Z2812,Z4016⟩,⟨(R u85 Z1073 85),(R u37 Z1959 37),(R u121 Z2945 121),Z4163⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 Z1130 21),Z2044,(R u121 Z3038 121)⟩,⟨(R Z193 u76 76),Z1336,Z2335,Z3500⟩,⟨Z650,(R u15 Z1570 15),Z2674,(R Z3907 u8 8)⟩,⟨Z957,(R u107 Z1809 107),Z2858,Z4048⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1170 85),(R u121 Z2096 121),Z3155⟩,⟨Z406,Z1389,(R u107 Z2425 107),Z3602⟩,⟨(R u16 (R u15 Z730 15) 16),(R (R u96 Z1654 96) u128 128),(R u101 (R u85 Z2742 85) 101),(R Z3954 u14 14)⟩,⟨Z990,Z1868,(R Z2909 u128 128),Z4096⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1225 96),(R Z2165 u110 110),Z3211⟩,⟨(R u12 Z474 12),(R u85 Z1481 85),Z2560,Z3670⟩,⟨Z894,Z1732,Z2792,Z3996⟩,⟨Z1041,(R u37 Z1906 37),(R u121 Z2933 121),Z4141⟩⟩,⟨⟨Z151,Z1282,(R u107 Z2221 107),Z3319⟩,⟨Z512,Z1533,Z2594,Z3817⟩,⟨Z926,Z1762,Z2823,Z4022⟩,⟨(R u21 Z1078 21),(R u37 Z1970 37),(R u60 (R u57 Z2949 57) 60),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1141 21),Z2050,Z3105⟩,⟨Z291,Z1340,(R (R Z2353 u14 14) u48 48),Z3517⟩,⟨(R (R Z665 u69 69) u79 79),(R u96 Z1580 96),Z2680,(R Z3914 u8 8)⟩,⟨Z967,Z1819,Z2869,Z4054⟩⟩,⟨⟨(R u65 Z64 65),Z1195,(R u121 Z2109 121),(R (R Z3179 u64 64) u190 190)⟩,⟨(R u65 Z437 65),Z1393,(R (R u112 (R (R Z2484 u80 80) u110 110) 112) u128 128),Z3635⟩,⟨(R u16 (R u15 Z734 15) 16),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2764,(R Z3960 u14 14)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2916 57),Z4106⟩⟩,⟨⟨(R u65 Z115 65),Z1235,(R Z2169 u110 110),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z491,(R u85 Z1490 85),(R Z2566 u178 178),Z3703⟩,⟨Z899,Z1749,Z2797,Z4004⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u37 Z1911 37),(R u121 Z2937 121),Z4147⟩⟩,⟨⟨(R u12 Z161 12),Z1296,(R u112 (R u107 Z2254 107) 112),Z3325⟩,⟨(R u15 (R u12 Z518 12) 15),(R u96 Z1539 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3825⟩,⟨Z931,Z1772,Z2838,Z4029⟩,⟨(R u21 Z1085 21),(R u101 Z1987 101),(R u57 Z2953 57),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1154 u151 151),(R u112 Z2055 112),(R u57 Z3117 57)⟩,⟨Z333,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u15 Z2402 15),Z3524⟩,⟨(R (R Z719 u80 80) u110 110),(R u96 Z1588 96),Z2689,(R Z3942 u14 14)⟩,⟨Z972,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4061⟩⟩,⟨⟨(R u65 Z68 65),Z1215,Z2126,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u65 Z449 65),(R u96 Z1431 96),Z2488,Z3644⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),Z2768,Z3984⟩,⟨Z1022,(R u101 Z1892 101),(R u57 Z2925 57),Z4112⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1248 57),(R u107 Z2203 107),(R Z3258 u128 128)⟩,⟨Z503,Z1507,Z2580,Z3749⟩,⟨Z906,Z1753,Z2803,Z4010⟩,⟨(R u85 Z1064 85),(R u101 Z1935 101),(R u121 Z2941 121),Z4153⟩⟩,⟨⟨Z177,(R (R Z1311 u28 28) u154 154),(R u37 Z2281 37),Z3359⟩,⟨(R u107 Z558 107),Z1543,Z2630,(R (R Z3896 u8 8) u14 14)⟩,⟨Z936,(R (R Z1787 u33 33) u43 43),Z2842,Z4034⟩,⟨(R u85 Z1106 85),(R u101 Z2000 101),(R u121 Z2977 121),(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1112 85),(R (R Z2033 u8 8) u48 48),(R u121 Z2982 121)⟩,⟨(R Z189 u76 76),Z1331,(R u101 Z2317 101),Z3495⟩,⟨(R u16 (R u12 Z576 12) 16),(R u15 Z1565 15),Z2644,(R Z3902 u8 8)⟩,⟨Z946,(R u107 Z1800 107),Z2854,Z4043⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1167 85),(R u57 Z2074 57),(R u121 Z3143 121)⟩,⟨(R Z403 u80 80),Z1379,(R u112 (R u107 Z2414 107) 112),Z3557⟩,⟨(R u16 (R u15 Z725 15) 16),(R u96 Z1637 96),(R Z2698 u124 124),(R Z3949 u14 14)⟩,⟨Z985,Z1852,(R Z2906 u128 128),Z4088⟩⟩,⟨⟨Z88,Z1221,(R (R Z2143 u44 44) u170 170),(R (R Z3208 u110 110) u128 128)⟩,⟨(R u12 Z463 12),(R u21 Z1456 21),Z2541,Z3665⟩,⟨(R u85 (R u65 Z873 65) 85),Z1727,(R Z2778 u53 53),Z3993⟩,⟨Z1038,(R u101 Z1901 101),(R u121 Z2930 121),Z4120⟩⟩,⟨⟨Z141,(R u121 Z1271 121),(R u107 Z2218 107),Z3263⟩,⟨(R Z508 u76 76),(R u96 Z1529 96),Z2591,Z3773⟩,⟨Z923,Z1759,Z2813,Z4017⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),Z2946,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1131 21),(R u112 Z2045 112),(R u121 (R u107 Z3039 107) 121)⟩,⟨Z284,Z1337,Z2346,Z3501⟩,⟨Z651,Z1571,Z2676,(R Z3910 u8 8)⟩,⟨Z958,(R u107 Z1811 107),Z2859,Z4049⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1171 85),(R u121 Z2100 121),Z3158⟩,⟨(R u1 Z420 1),Z1390,(R u112 Z2466 112),Z3603⟩,⟨(R u16 (R u15 Z731 15) 16),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R u101 (R u85 Z2745 85) 101),(R Z3956 u14 14)⟩,⟨Z992,Z1869,(R Z2910 u128 128),Z4100⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1226 96),(R Z2166 u110 110),Z3226⟩,⟨(R u12 Z475 12),(R u85 Z1482 85),(R (R Z2562 u52 52) u178 178),Z3689⟩,⟨Z896,(R Z1734 u33 33),Z2793,Z4001⟩,⟨(R u21 Z1044 21),(R u37 Z1907 37),(R u121 Z2934 121),Z4143⟩⟩,⟨⟨(R u12 Z155 12),Z1288,(R u107 Z2222 107),Z3321⟩,⟨(R u15 (R u12 Z513 12) 15),Z1536,Z2606,Z3820⟩,⟨Z927,Z1763,Z2824,Z4023⟩,⟨(R u21 Z1080 21),(R u37 Z1972 37),(R u60 (R u57 Z2950 57) 60),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1142 21),(R u112 Z2051 112),(R u57 Z3106 57)⟩,⟨Z292,Z1341,(R (R Z2355 u14 14) u48 48),Z3519⟩,⟨(R (R Z666 u69 69) u79 79),(R u96 Z1583 96),Z2683,(R Z3916 u8 8)⟩,⟨Z969,Z1825,Z2875,Z4057⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1203 u8 8) u32 32),Z2117,(R (R Z3180 u64 64) u190 190)⟩,⟨(R u65 Z441 65),(R u96 Z1421 96),(R (R u112 (R (R Z2485 u80 80) u110 110) 112) u128 128),Z3639⟩,⟨(R u15 Z743 15),(R u101 (R u65 Z1692 65) 101),Z2765,Z3981⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1889 101),(R u57 Z2918 57),Z4107⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1239 57),(R u107 Z2198 107),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z492,(R u85 Z1493 85),(R (R Z2567 u52 52) u178 178),Z3742⟩,⟨Z901,Z1750,Z2798,Z4006⟩,⟨(R u85 Z1060 85),(R u37 Z1913 37),(R u121 Z2938 121),Z4149⟩⟩,⟨⟨(R Z164 u8 8),Z1305,(R u112 Z2260 112),Z3327⟩,⟨(R u12 Z520 12),(R u96 Z1540 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3854⟩,⟨Z932,Z1775,Z2839,Z4030⟩,⟨(R u85 Z1103 85),(R u101 Z1995 101),(R u57 Z2954 57),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1156 85),(R u112 Z2057 112),(R u57 Z3118 57)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2403 u43 43) u48 48),Z3525⟩,⟨(R (R Z720 u80 80) u110 110),Z1592,Z2692,(R Z3943 u14 14)⟩,⟨Z979,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4063⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1216 96),Z2135,Z3193⟩,⟨(R u65 Z450 65),(R (R Z1444 u76 76) u124 124),(R u57 Z2490 57),Z3645⟩,⟨(R u21 (R u1 Z847 1) 21),Z1712,Z2769,Z3985⟩,⟨Z1028,(R u101 Z1894 101),(R u57 Z2926 57),Z4113⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1251 57),(R u107 Z2205 107),(R Z3259 u128 128)⟩,⟨Z504,Z1518,Z2583,Z3752⟩,⟨Z908,Z1755,Z2804,Z4013⟩,⟨(R u85 Z1065 85),(R u101 Z1937 101),(R u121 Z2942 121),Z4155⟩⟩,⟨⟨Z179,(R (R Z1312 u28 28) u154 154),(R u37 Z2284 37),Z3417⟩,⟨(R (R Z559 u76 76) u79 79),Z1544,Z2639,(R Z3898 u8 8)⟩,⟨Z941,(R (R Z1791 u33 33) u43 43),Z2849,Z4037⟩,⟨(R u85 Z1107 85),Z2009,(R u121 Z2978 121),(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1128,(R (R Z2035 u8 8) u48 48),(R u121 Z3036 121)⟩,⟨(R Z191 u76 76),Z1334,(R u101 Z2322 101),Z3496⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1566,Z2645,(R Z3905 u8 8)⟩,⟨Z954,Z1801,Z2855,Z4045⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1168 85),(R (R Z2086 u33 33) u43 43),(R u121 Z3144 121)⟩,⟨(R Z404 u80 80),Z1384,(R u112 Z2416 112),Z3598⟩,⟨(R u16 (R u15 Z727 15) 16),(R u96 Z1643 96),(R Z2699 u124 124),(R Z3950 u14 14)⟩,⟨Z988,Z1865,(R Z2907 u128 128),Z4090⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1222 96),Z2158,(R Z3209 u110 110)⟩,⟨Z469,(R Z1470 u157 157),Z2548,Z3666⟩,⟨(R u85 (R u65 Z875 65) 85),Z1728,Z2790,Z3994⟩,⟨Z1039,(R u101 (R Z1904 u69 69) 101),(R u121 Z2931 121),Z4122⟩⟩,⟨⟨(R u12 Z149 12),(R u121 Z1274 121),(R u107 Z2219 107),Z3317⟩,⟨(R Z509 u76 76),(R u96 Z1530 96),Z2592,Z3774⟩,⟨Z924,Z1760,Z2814,Z4018⟩,⟨Z1076,(R u37 Z1961 37),(R u60 (R u57 Z2947 57) 60),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1133 21),(R u112 Z2046 112),(R u121 Z3040 121)⟩,⟨Z287,Z1338,(R (R Z2351 u14 14) u48 48),Z3505⟩,⟨Z654,(R u15 Z1572 15),Z2677,(R Z3911 u8 8)⟩,⟨Z959,Z1814,Z2862,Z4052⟩⟩,⟨⟨(R u65 Z62 65),Z1182,(R u121 (R u107 Z2102 107) 121),Z3168⟩,⟨(R Z429 u137 137),Z1391,(R (R u112 (R Z2482 u110 110) 112) u128 128),Z3613⟩,⟨(R u16 (R u15 Z732 15) 16),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R u101 (R u85 Z2746 85) 101),(R Z3957 u14 14)⟩,⟨Z1001,Z1870,(R Z2911 u128 128),Z4102⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1228 96),Z2167,Z3231⟩,⟨Z479,(R u85 Z1487 85),(R (R Z2563 u52 52) u178 178),Z3690⟩,⟨Z897,(R Z1735 u33 33),Z2794,Z4002⟩,⟨(R u21 Z1046 21),(R u37 Z1908 37),(R u121 Z2935 121),Z4144⟩⟩,⟨⟨(R u12 Z156 12),Z1293,(R u112 (R u107 Z2250 107) 112),Z3322⟩,⟨(R u12 Z515 12),(R u96 Z1537 96),Z2610,Z3821⟩,⟨Z929,Z1765,(R Z2829 u53 53),Z4026⟩,⟨(R u21 Z1081 21),(R u101 Z1985 101),(R u57 Z2951 57),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1143 21),(R u112 Z2052 112),(R u57 Z3111 57)⟩,⟨(R Z296 u69 69),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2382,Z3521⟩,⟨(R (R Z668 u69 69) u79 79),(R u96 Z1584 96),Z2685,(R Z3917 u8 8)⟩,⟨Z970,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4058⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1206 u8 8) u32 32),Z2122,(R (R Z3181 u64 64) u190 190)⟩,⟨(R u65 Z443 65),Z1422,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3641⟩,⟨Z830,(R u101 (R u65 Z1698 65) 101),Z2766,Z3982⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1890 101),(R u57 Z2923 57),Z4109⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1242 57),(R u107 Z2201 107),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z495,Z1496,Z2577,Z3746⟩,⟨Z903,Z1751,Z2799,Z4008⟩,⟨(R u85 Z1061 85),(R u101 Z1932 101),(R u121 Z2939 121),Z4150⟩⟩,⟨⟨Z173,(R (R Z1309 u28 28) u154 154),Z2276,Z3328⟩,⟨(R u15 Z529 15),(R u96 Z1541 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3866⟩,⟨Z933,Z1784,Z2840,Z4032⟩,⟨(R u85 Z1104 85),(R u101 Z1996 101),(R u57 Z2955 57),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1157 85),Z2060,(R u121 Z3132 121)⟩,⟨(R Z400 u80 80),Z1372,(R u112 (R u107 Z2409 107) 112),Z3545⟩,⟨(R (R Z721 u80 80) u110 110),Z1597,(R Z2694 u124 124),(R Z3944 u14 14)⟩,⟨Z980,Z1845,Z2888,Z4064⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1217 96),(R (R Z2138 u44 44) u170 170),(R (R Z3205 u110 110) u128 128)⟩,⟨Z455,Z1447,(R (R Z2511 u33 33) u53 53),Z3651⟩,⟨(R u21 (R u1 Z849 1) 21),Z1723,Z2770,Z3986⟩,⟨Z1029,(R u101 Z1895 101),(R u57 Z2927 57),Z4116⟩⟩,⟨⟨(R u65 Z128 65),Z1256,(R u107 Z2214 107),(R Z3260 u128 128)⟩,⟨Z505,(R (R Z1521 u14 14) u32 32),Z2588,Z3756⟩,⟨Z920,Z1756,Z2806,Z4014⟩,⟨(R u85 Z1068 85),(R u101 Z1938 101),(R u121 Z2943 121),Z4159⟩⟩,⟨⟨Z180,(R (R Z1314 u28 28) u154 154),(R u37 Z2287 37),Z3488⟩,⟨(R u16 (R u12 Z566 12) 16),Z1545,Z2641,(R Z3899 u8 8)⟩,⟨Z943,(R u107 Z1796 107),Z2850,Z4038⟩,⟨(R u85 Z1108 85),Z2011,(R u121 Z2979 121),(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1129,(R u112 Z2042 112),(R u121 (R u107 Z3037 107) 121)⟩,⟨(R Z192 u76 76),Z1335,(R Z2325 u110 110),Z3498⟩,⟨Z618,(R u15 Z1569 15),Z2646,(R Z3906 u8 8)⟩,⟨Z956,(R u107 Z1808 107),Z2856,Z4046⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1169 85),(R u121 (R u107 Z2093 107) 121),(R u121 Z3150 121)⟩,⟨(R Z405 u80 80),Z1388,(R u107 Z2420 107),Z3601⟩,⟨(R u16 (R u15 Z728 15) 16),(R u96 (R Z1653 u80 80) 96),(R u101 (R u85 Z2736 85) 101),(R Z3953 u14 14)⟩,⟨Z989,Z1866,Z2908,Z4094⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1223 96),(R Z2164 u110 110),(R (R Z3210 u110 110) u128 128)⟩,⟨(R u12 Z473 12),(R u85 Z1475 85),Z2551,Z3668⟩,⟨Z883,Z1729,Z2791,Z3995⟩,⟨Z1040,Z1905,(R u121 Z2932 121),Z4123⟩⟩,⟨⟨(R u12 Z150 12),(R u121 Z1277 121),(R u107 Z2220 107),Z3318⟩,⟨(R Z511 u76 76),Z1532,Z2593,Z3816⟩,⟨Z925,Z1761,Z2815,Z4021⟩,⟨(R u21 Z1077 21),(R u37 Z1969 37),(R u60 (R u57 Z2948 57) 60),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1140 21),(R u112 Z2048 112),(R u121 (R u107 Z3041 107) 121)⟩,⟨Z288,Z1339,(R (R Z2352 u14 14) u48 48),Z3506⟩,⟨Z663,(R u15 Z1573 15),Z2679,(R Z3913 u8 8)⟩,⟨Z962,Z1818,Z2863,Z4053⟩⟩,⟨⟨(R u65 Z63 65),Z1189,(R u121 (R u107 Z2106 107) 121),Z3178⟩,⟨(R u65 Z434 65),Z1392,(R u112 (R (R Z2483 u80 80) u110 110) 112),Z3632⟩,⟨(R u16 (R u15 Z733 15) 16),(R (R u96 (R Z1657 u80 80) 96) u128 128),Z2753,(R Z3959 u14 14)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1875 37),(R u57 Z2915 57),Z4103⟩⟩,⟨⟨(R Z113 u131 131),Z1231,(R Z2168 u110 110),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z484 u14 14),(R u85 Z1488 85),(R (R Z2565 u52 52) u178 178),Z3696⟩,⟨Z898,(R Z1737 u33 33),Z2796,Z4003⟩,⟨(R u21 Z1050 21),(R u37 Z1910 37),(R u121 Z2936 121),Z4146⟩⟩,⟨⟨Z157,Z1294,(R u107 Z2251 107),Z3323⟩,⟨(R u15 (R u12 Z517 12) 15),(R u96 Z1538 96),Z2613,Z3823⟩,⟨Z930,Z1771,Z2837,Z4027⟩,⟨(R u21 Z1083 21),(R u101 Z1986 101),(R u57 Z2952 57),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1144 21),(R u112 Z2054 112),(R u57 Z3112 57)⟩,⟨(R Z297 u69 69),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u15 Z2398 15),Z3522⟩,⟨(R (R Z670 u69 69) u79 79),(R u96 Z1586 96),Z2686,(R Z3941 u14 14)⟩,⟨Z971,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4060⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1213 96),Z2124,(R (R Z3182 u64 64) u190 190)⟩,⟨(R u65 Z446 65),(R u96 Z1425 96),(R (R u112 (R (R Z2487 u80 80) u110 110) 112) u128 128),Z3642⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),Z2767,Z3983⟩,⟨Z1016,(R u101 Z1891 101),(R u57 Z2924 57),Z4110⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1245 57),(R u107 Z2202 107),Z3252⟩,⟨Z502,Z1500,Z2579,Z3747⟩,⟨Z904,Z1752,Z2802,Z4009⟩,⟨(R u85 Z1062 85),(R u101 Z1934 101),(R u121 Z2940 121),Z4152⟩⟩,⟨⟨Z174,(R (R Z1310 u28 28) u154 154),(R u37 Z2278 37),Z3351⟩,⟨(R u107 Z554 107),(R u96 Z1542 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3868⟩,⟨Z934,(R (R Z1786 u33 33) u43 43),Z2841,Z4033⟩,⟨(R u85 Z1105 85),(R u101 Z1998 101),(R u57 Z2956 57),(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1159 85),Z2064,(R u121 Z3137 121)⟩,⟨(R Z401 u80 80),Z1373,(R u112 Z2411 112),Z3546⟩,⟨(R Z722 u110 110),(R Z1605 u79 79),(R Z2695 u124 124),(R Z3945 u14 14)⟩,⟨Z982,Z1846,Z2889,Z4080⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1219 96),(R (R Z2140 u44 44) u170 170),(R Z3206 u128 128)⟩,⟨Z459,(R u21 Z1449 21),(R u121 Z2516 121),Z3661⟩,⟨(R u85 (R u65 Z862 65) 85),Z1724,Z2771,Z3990⟩,⟨Z1036,(R u101 Z1896 101),(R u57 Z2928 57),Z4117⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1265 121),(R u107 Z2215 107),(R Z3261 u128 128)⟩,⟨(R Z506 u76 76),(R (R Z1524 u14 14) u32 32),Z2589,Z3767⟩,⟨Z921,Z1757,Z2811,Z4015⟩,⟨(R u85 Z1069 85),(R u101 Z1941 101),(R u121 Z2944 121),Z4161⟩⟩,⟨⟨Z183,Z1328,(R Z2299 u173 173),Z3489⟩,⟨(R u12 Z567 12),Z1546,Z2642,(R Z3900 u8 8)⟩,⟨Z944,Z1797,Z2851,Z4039⟩,⟨(R u85 Z1109 85),Z2017,(R u121 Z2980 121),(R u85 Z1109 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
