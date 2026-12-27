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
private def s2755658 : Store4 := (node (node (node (node (node (lf 1161947396767268868) (lf 12752224432) (lf 140204511576254) (lf 1161947396767268868)) (node (lf 1220629) (lf 15906480325) (lf 98967321215016) (lf 1220629)) (node (lf 127005875364007) (lf 68725718556749) (lf 127005875364007) (lf 127005875364007)) (node (lf 4026966036) (lf 9298240007368015970476) (lf 4026966036) (lf 4026966036))) (node (node (lf 10000375941) (lf 125908377215173) (lf 3252619) (lf 10000375941)) (node (lf 188423) (lf 14027448465) (lf 131953475846196) (lf 188423)) (node (lf 1417379) (lf 1876069) (lf 1417379) (lf 1417379)) (node (lf 855785096552530070) (lf 62129789829168) (lf 855785096552530070) (lf 855785096552530070))) (node (node (lf 1122313) (lf 127008023109831) (lf 12080873524) (lf 1122313)) (node (lf 103364630315148) (lf 8043744303020015894674) (lf 15302418532) (lf 103364630315148)) (node (lf 1433647) (lf 1044962122311188646) (lf 1433647) (lf 1433647)) (node (lf 9224227824150620029082) (lf 2056403) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 112711552835717) (lf 8560262138234951729288) (lf 14227767331) (lf 112711552835717)) (node (lf 125905692598437) (lf 999917878962176150) (lf 1884374) (lf 125905692598437)) (node (lf 16174686383) (lf 1958123) (lf 16174686383) (lf 16174686383)) (node (lf 139100905971885) (lf 17114816699) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 1597573) (lf 1630403) (lf 3252619) (lf 1597573)) (node (lf 117108525670547) (lf 7449747535) (lf 116559507521576) (lf 117108525670547)) (node (lf 1384489) (lf 17114587351) (lf 1384489) (lf 1384489)) (node (lf 101716973625493) (lf 132507192058063) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 13221666949) (lf 125907840311429) (lf 1335440) (lf 13221666949)) (node (lf 117657878806662) (lf 16174948557) (lf 13423263816) (lf 117657878806662)) (node (lf 1532079) (lf 59380406452260) (lf 1532079) (lf 1532079)) (node (lf 12416639157) (lf 132507192107185) (lf 12416639157) (lf 12416639157))) (node (node (lf 92918464454789) (lf 8486430125394151096454) (lf 1753244) (lf 92918464454789)) (node (lf 303139) (lf 5704810516) (lf 2080963) (lf 303139)) (node (lf 12819243183) (lf 128108608659657) (lf 12819243183) (lf 12819243183)) (node (lf 12685107381) (lf 1728691) (lf 12685107381) (lf 12685107381))) (node (node (lf 792713258540826760) (lf 1695949) (lf 15301640227) (lf 792713258540826760)) (node (lf 125905692565637) (lf 14564384981) (lf 2080982) (lf 125905692565637)) (node (lf 16174686381) (lf 68727060930637) (lf 16174686381) (lf 16174686381)) (node (lf 17114325179) (lf 68726792364093) (lf 17114325179) (lf 17114325179)))) (node (node (node (lf 1335443) (lf 46734412161093) (lf 3244331) (lf 1335443)) (node (lf 117110136348821) (lf 14966972615) (lf 17047027752) (lf 117110136348821)) (node (lf 101716168319113) (lf 1144036915530088654) (lf 101716168319113) (lf 101716168319113)) (node (lf 9002839869819446395028) (lf 140203773452495) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 10134560903) (lf 8412634141899923931268) (lf 1597584) (lf 10134560903)) (node (lf 120409073868947) (lf 16174948497) (lf 1884342) (lf 120409073868947)) (node (lf 12685025453) (lf 8707908163813707907236) (lf 12685025453) (lf 12685025453)) (node (lf 101717040857256) (lf 1085498367919390896) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 900799099506311300) (lf 43985364631560) (lf 2080924) (lf 900799099506311300)) (node (lf 1466531) (lf 972894631594852500) (lf 17047289928) (lf 1466531)) (node (lf 11745419407) (lf 128108608430249) (lf 11745419407) (lf 11745419407)) (node (lf 139100906021021) (lf 16980549813) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 936845489248239752) (lf 1794255) (lf 1925155) (lf 936845489248239752)) (node (lf 8412490009117514285188) (lf 119311374647496) (lf 2081003) (lf 8412490009117514285188)) (node (lf 8855234388183685070992) (lf 132507057823917) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 140200551866551) (lf 139105000128748) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 9463472261) (lf 11953940561512800755716) (lf 3244363) (lf 9463472261)) (node (lf 954862087049461892) (lf 1513254010252525640) (lf 116560312827956) (lf 954862087049461892)) (node (lf 8560118005452542083208) (lf 1818832) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 105015777091735) (lf 8855513644349823500462) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 11208351879) (lf 127007486189767) (lf 16107307120) (lf 11208351879)) (node (lf 86321998758028) (lf 14295916691) (lf 2080950) (lf 86321998758028)) (node (lf 15906218149) (lf 128108608413863) (lf 15906218149) (lf 15906218149)) (node (lf 12819325083) (lf 2007267) (lf 12819325083) (lf 12819325083))) (node (node (lf 86321394720901) (lf 110514274869385) (lf 1490979) (lf 86321394720901)) (node (lf 29139809902597) (lf 1098997070629994644) (lf 15772319828) (lf 29139809902597)) (node (lf 1450033) (lf 1080992019110461608) (lf 1450033) (lf 1450033)) (node (lf 12684992669) (lf 17114833147) (lf 12684992669) (lf 12684992669))) (node (node (lf 14161207443) (lf 7315497029) (lf 16912449571) (lf 14161207443)) (node (lf 100617059377319) (lf 14967070875) (lf 100617059377319) (lf 100617059377319)) (node (lf 12550856883) (lf 139104127590605) (lf 12550856883) (lf 12550856883)) (node (lf 12685090993) (lf 139104597409980) (lf 12685090993) (lf 12685090993))))) (node (node (node (node (lf 1106053) (lf 12752191664) (lf 140203706269886) (lf 1106053)) (node (lf 5704687637) (lf 13758931085) (lf 12215189544) (lf 5704687637)) (node (lf 127005875298439) (lf 14967070935) (lf 127005875298439) (lf 127005875298439)) (node (lf 3557064724) (lf 9298226494919463764140) (lf 3557064724) (lf 3557064724))) (node (node (lf 11074117765) (lf 117111478853765) (lf 3219847) (lf 11074117765)) (node (lf 118209782145171) (lf 14027432137) (lf 138550545711156) (lf 118209782145171)) (node (lf 1532077) (lf 7248584772) (lf 1532077) (lf 1532077)) (node (lf 828762948696850582) (lf 62129789599792) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 4899282953) (lf 127007486173319) (lf 1491100) (lf 4899282953)) (node (lf 221207) (lf 1744981) (lf 1884355) (lf 221207)) (node (lf 3288719399) (lf 1071984270166769830) (lf 3288719399) (lf 3288719399)) (node (lf 1548349) (lf 2056371) (lf 1548349) (lf 1548349))) (node (node (lf 918828891648401540) (lf 8560262142083443769480) (lf 14228414548) (lf 918828891648401540)) (node (lf 125906229469349) (lf 972895731106496662) (lf 1925334) (lf 125906229469349)) (node (lf 11879686313) (lf 2056427) (lf 11879686313) (lf 11879686313)) (node (lf 139100905971869) (lf 16846119099) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 1204359) (lf 1728707) (lf 3326211) (lf 1204359)) (node (lf 117110136283283) (lf 14027448519) (lf 14362673192) (lf 117110136283283)) (node (lf 22542538801160) (lf 17114587343) (lf 22542538801160) (lf 22542538801160)) (node (lf 6936804533563976614036) (lf 132507192058031) (lf 6936804533563976614036) (lf 6936804533563976614036))) (node (node (lf 13221798021) (lf 125908377182341) (lf 11275468840) (lf 13221798021)) (node (lf 1476558856) (lf 14027432081) (lf 14228570196) (lf 1476558856)) (node (lf 1532067) (lf 59380406452260) (lf 1532067) (lf 1532067)) (node (lf 101717107974313) (lf 132507192074417) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 110510650499205) (lf 8486466154191170060422) (lf 15302099044) (lf 110510650499205)) (node (lf 319523) (lf 117112149942421) (lf 14362935368) (lf 319523)) (node (lf 11879702671) (lf 128108608659625) (lf 11879702671) (lf 11879702671)) (node (lf 12685107357) (lf 1126034062429536434) (lf 12685107357) (lf 12685107357))) (node (node (lf 936828446616682632) (lf 1679555) (lf 15302156388) (lf 936828446616682632)) (node (lf 125906229436549) (lf 119311441764553) (lf 17047519332) (lf 125906229436549)) (node (lf 11879653521) (lf 68726792429645) (lf 11879653521) (lf 11879653521)) (node (lf 12819292335) (lf 8389492828) (lf 12819292335) (lf 12819292335)))) (node (node (node (lf 1597587) (lf 55531042054213) (lf 3326251) (lf 1597587)) (node (lf 117110136283269) (lf 16040714439) (lf 12215287860) (lf 117110136283269)) (node (lf 6789194545579406164104) (lf 14899937488) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9002857884217955877012) (lf 140203773452463) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 11208302727) (lf 8412670170696942895236) (lf 13422952520) (lf 11208302727)) (node (lf 102265051635858) (lf 8855378520966094717072) (lf 1925302) (lf 102265051635858)) (node (lf 15906250925) (lf 9003056068993060733092) (lf 15906250925) (lf 15906250925)) (node (lf 12819341499) (lf 1085498367650955440) (lf 12819341499) (lf 12819341499))) (node (node (lf 900812293645844612) (lf 43985364615176) (lf 11275624488) (lf 900812293645844612)) (node (lf 1859747) (lf 1098997070630109332) (lf 14363033684) (lf 1859747)) (node (lf 16040452263) (lf 132506789388489) (lf 16040452263) (lf 16040452263)) (node (lf 12685058221) (lf 16443547861) (lf 12685058221) (lf 12685058221))) (node (node (lf 10134659219) (lf 1794243) (lf 1925283) (lf 10134659219)) (node (lf 8412526040113556504708) (lf 51683221266458) (lf 17047617648) (lf 8412526040113556504708)) (node (lf 12282405043) (lf 139104396091597) (lf 12282405043) (lf 12282405043)) (node (lf 140200551833775) (lf 1139548161054703804) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 10000343173) (lf 117111747322053) (lf 3342667) (lf 10000343173)) (node (lf 954862087519248516) (lf 1513271052884099148) (lf 14362771508) (lf 954862087519248516)) (node (lf 8560118009301034123400) (lf 14899937488) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 101717107859607) (lf 9372026984762365821102) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 11208417415) (lf 127008023060679) (lf 2080912) (lf 11208417415)) (node (lf 103364630364308) (lf 14698602707) (lf 13423370312) (lf 103364630364308)) (node (lf 15906349229) (lf 131407143297191) (lf 15906349229) (lf 15906349229)) (node (lf 16845889723) (lf 2007251) (lf 16845889723) (lf 16845889723))) (node (node (lf 95118293082253) (lf 128106595147913) (lf 1491107) (lf 95118293082253)) (node (lf 55528894308389) (lf 119311441649815) (lf 131955623329876) (lf 55528894308389)) (node (lf 62125695688745) (lf 1049465172316979368) (lf 62125695688745) (lf 62125695688745)) (node (lf 16980091053) (lf 16980599003) (lf 16980091053) (lf 16980091053))) (node (node (lf 12013756563) (lf 14027432133) (lf 16912769148) (lf 12013756563)) (node (lf 127005338443943) (lf 14698569883) (lf 127005338443943) (lf 127005338443943)) (node (lf 12282388627) (lf 139104127590573) (lf 12282388627) (lf 12282388627)) (node (lf 104466222612656) (lf 140204578824383) (lf 104466222612656) (lf 104466222612656))))) (node (node (node (node (lf 1204357) (lf 12617973936) (lf 1148555359906676926) (lf 1204357)) (node (lf 46732801122309) (lf 15906480269) (lf 13087604776) (lf 46732801122309)) (node (lf 6715398561535624495238) (lf 17114587355) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 32988905898004) (lf 201218077605934) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 13221601413) (lf 125907571875973) (lf 1278096) (lf 13221601413)) (node (lf 118209782145159) (lf 132505178579145) (lf 17047126068) (lf 118209782145159)) (node (lf 1925293) (lf 7248584740) (lf 1925293) (lf 1925293)) (node (lf 855785096552431766) (lf 62129655382064) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 92918464454791) (lf 127008023044231) (lf 1597596) (lf 92918464454791)) (node (lf 778263) (lf 6174711876) (lf 16107724912) (lf 778263)) (node (lf 7449468967) (lf 1071983720075411622) (lf 7449468967) (lf 7449468967)) (node (lf 68723570860085) (lf 1859795) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 918828892453732493) (lf 8560262142083443753096) (lf 1753123) (lf 918828892453732493)) (node (lf 125905424130181) (lf 999917878962077846) (lf 16107880560) (lf 125905424130181)) (node (lf 97318390276241) (lf 1941613) (lf 97318390276241) (lf 97318390276241)) (node (lf 139100905906333) (lf 9372081034554964132026) (lf 139100905906333) (lf 139100905906333)))) (node (node (node (lf 1335431) (lf 1859779) (lf 3350935) (lf 1335431)) (node (lf 99516339626117) (lf 14966989007) (lf 125355600674856) (lf 99516339626117)) (node (lf 26391030841352) (lf 140202699612375) (lf 26391030841352) (lf 26391030841352)) (node (lf 9002857885867424759972) (lf 140203907735759) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 7231862348606289805445) (lf 8412670172896167502018) (lf 12080775220) (lf 7231862348606289805445)) (node (lf 120407060603027) (lf 16174948553) (lf 1753270) (lf 120407060603027)) (node (lf 1053944579064430754) (lf 9003074085041039229124) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 12416639145) (lf 1085498367919587536) (lf 12416639145) (lf 12416639145))) (node (node (lf 110512261111941) (lf 1646665) (lf 1884316) (lf 110512261111941)) (node (lf 1351843) (lf 119311307415701) (lf 131954818023496) (lf 1351843)) (node (lf 16040468655) (lf 132506789404873) (lf 16040468655) (lf 16040468655)) (node (lf 16980091067) (lf 16980549861) (lf 16980091067) (lf 16980091067))) (node (node (lf 936845489248256140) (lf 1794253) (lf 1884195) (lf 936845489248256140)) (node (lf 6641602578041397330052) (lf 14564384969) (lf 2080998) (lf 6641602578041397330052)) (node (lf 16174686377) (lf 139104396091621) (lf 16174686377) (lf 16174686377)) (node (lf 17114325175) (lf 8389492796) (lf 17114325175) (lf 17114325175)))) (node (node (node (lf 873787397950718084) (lf 46734143692805) (lf 3227973) (lf 873787397950718084)) (node (lf 810733704834072708) (lf 16040714383) (lf 13087703092) (lf 810733704834072708)) (node (lf 8560118009301034123428) (lf 14899937488) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9002857885867424645268) (lf 131407143362735) (lf 9002857885867424645268) (lf 9002857885867424645268))) (node (node (lf 13355786375) (lf 1630279) (lf 14228258900) (lf 13355786375)) (node (lf 119859250954395) (lf 14430150867) (lf 16107618416) (lf 119859250954395)) (node (lf 12684992677) (lf 9003074083391570215076) (lf 12684992677) (lf 12684992677)) (node (lf 12685107355) (lf 1085497268139327664) (lf 12685107355) (lf 12685107355))) (node (node (lf 900812294115631238) (lf 114912455614661) (lf 12080021539) (lf 900812294115631238)) (node (lf 1351717) (lf 9002984002601856041108) (lf 125358553464916) (lf 1351717)) (node (lf 16040583343) (lf 132506789388457) (lf 16040583343) (lf 16040583343)) (node (lf 12685058205) (lf 16443547829) (lf 12685058205) (lf 12685058205))) (node (node (lf 14161191059) (lf 1053962173398220994) (lf 16107044899) (lf 14161191059)) (node (lf 1368103) (lf 14967070931) (lf 17047715964) (lf 1368103)) (node (lf 12550840499) (lf 139104396091565) (lf 12550840499) (lf 12550840499)) (node (lf 12819341497) (lf 139105000128700) (lf 12819341497) (lf 12819341497)))) (node (node (node (lf 11074084997) (lf 125907840344261) (lf 3211601) (lf 11074084997)) (node (lf 1237015) (lf 14027448521) (lf 125356405981236) (lf 1237015)) (node (lf 1342104577880981538) (lf 1769680) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 105015642742935) (lf 9372022478413690945710) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 13355901063) (lf 118210990497927) (lf 1277987) (lf 13355901063)) (node (lf 103364630364300) (lf 14430134419) (lf 14228676692) (lf 103364630364300)) (node (lf 15906218125) (lf 1071984270166999238) (lf 15906218125) (lf 15906218125)) (node (lf 12550824091) (lf 2007219) (lf 12550824091) (lf 12550824091))) (node (node (lf 112710479126669) (lf 8560262142083443769540) (lf 1597603) (lf 112710479126669)) (node (lf 99517413531813) (lf 122609976533143) (lf 17047388244) (lf 99517413531813)) (node (lf 11879702697) (lf 1080992018976014504) (lf 11879702697) (lf 11879702697)) (node (lf 16980091037) (lf 16980598971) (lf 16980091037) (lf 16980091037))) (node (node (lf 14161240211) (lf 15906513101) (lf 2080803) (lf 14161240211)) (node (lf 127005875314855) (lf 1126021967331868826) (lf 127005875314855) (lf 127005875314855)) (node (lf 1482805) (lf 130307497500845) (lf 1482805) (lf 1482805)) (node (lf 104466222612656) (lf 140204511707358) (lf 104466222612656) (lf 104466222612656))))) (node (node (node (node (lf 1335429) (lf 1614019) (lf 3227907) (lf 1335429)) (node (lf 99516339626131) (lf 5436465223) (lf 109962437656616) (lf 99516339626131)) (node (lf 8486285992611741450374) (lf 14967038159) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 103916265447589) (lf 140203907735783) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 11074183301) (lf 125908377247941) (lf 1179683) (lf 11074183301)) (node (lf 100065692762246) (lf 114912724066449) (lf 1597622) (lf 100065692762246)) (node (lf 1433763) (lf 6778552356) (lf 1433763) (lf 1433763)) (node (lf 855784546461073558) (lf 132507192107217) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 110512261111943) (lf 7896134315035445444742) (lf 14228357204) (lf 110512261111943)) (node (lf 1335331) (lf 6174711828) (lf 16913031292) (lf 1335331)) (node (lf 11879702695) (lf 132506789404901) (lf 11879702695) (lf 11879702695)) (node (lf 68723570810925) (lf 1859763) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 113261375774854) (lf 181425459019852) (lf 1753251) (lf 113261375774854)) (node (lf 125906229502117) (lf 999917328870719638) (lf 16913186940) (lf 125906229502117)) (node (lf 11879686289) (lf 68727060930661) (lf 11879686289) (lf 11879686289)) (node (lf 12819325111) (lf 2072701) (lf 12819325111) (lf 12819325111)))) (node (node (node (lf 1597575) (lf 1613893) (lf 3227943) (lf 1597575)) (node (lf 117108525670533) (lf 16040730831) (lf 131952670539816) (lf 117108525670533)) (node (lf 26391030824968) (lf 140202699579599) (lf 26391030824968) (lf 26391030824968)) (node (lf 9002857885867424759956) (lf 140203907735727) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 9597689991) (lf 7822338331541218279556) (lf 1491088) (lf 9597689991)) (node (lf 120409073885339) (lf 14027399313) (lf 15302312036) (lf 120409073885339)) (node (lf 11879686309) (lf 9003074085041039229092) (lf 11879686309) (lf 11879686309)) (node (lf 12416622761) (lf 1085498367919587504) (lf 12416622761) (lf 12416622761))) (node (node (lf 110512261177481) (lf 40136872591368) (lf 16107405424) (lf 110512261177481)) (node (lf 1368227) (lf 1098997070630109380) (lf 138551887888456) (lf 1368227)) (node (lf 12819226791) (lf 132506789404841) (lf 12819226791) (lf 12819226791)) (node (lf 139100906021045) (lf 16980549845) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 936845489248256136) (lf 1695939) (lf 1884323) (lf 936845489248256136)) (node (lf 8412526040113757855906) (lf 14564368585) (lf 16108052592) (lf 8412526040113757855906)) (node (lf 16174686353) (lf 132507057823949) (lf 16174686353) (lf 16174686353)) (node (lf 17114325167) (lf 139105067180221) (lf 17114325167) (lf 17114325167)))) (node (node (node (lf 2483101701) (lf 55531042086981) (lf 3195211) (lf 2483101701)) (node (lf 954862087519248530) (lf 62127843434569) (lf 109963242962996) (lf 954862087519248530)) (node (lf 8560081976655523119240) (lf 1818840) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 105015777091751) (lf 9372026984762366017742) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 10134610055) (lf 118211393167559) (lf 1753232) (lf 10134610055)) (node (lf 119859250946194) (lf 14698586323) (lf 16912924796) (lf 119859250946194)) (node (lf 11611185293) (lf 9003074085041038983332) (lf 11611185293) (lf 11611185293)) (node (lf 16845873339) (lf 2056437) (lf 16845873339) (lf 16845873339))) (node (node (lf 900812294115631236) (lf 119310502125765) (lf 12080930868) (lf 900812294115631236)) (node (lf 29140078370853) (lf 1098995421161226388) (lf 15436775508) (lf 29140078370853)) (node (lf 16040452239) (lf 132506789159081) (lf 16040452239) (lf 16040452239)) (node (lf 16980091061) (lf 16443416757) (lf 16980091061) (lf 16980091061))) (node (node (lf 10403111059) (lf 6241787981) (lf 16107462768) (lf 10403111059)) (node (lf 1324083581831888902) (lf 16846151899) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 12148170899) (lf 132507057627309) (lf 12148170899) (lf 12148170899)) (node (lf 12819341489) (lf 139105000063164) (lf 12819341489) (lf 12819341489)))) (node (node (node (lf 13221568645) (lf 112713432342661) (lf 3342703) (lf 13221568645)) (node (lf 188435) (lf 16174948559) (lf 15436513332) (lf 188435)) (node (lf 1433773) (lf 15504023779) (lf 1433773) (lf 1433773)) (node (lf 855785096552530086) (lf 1974385) (lf 855785096552530086) (lf 855785096552530086))) (node (node (lf 13356032135) (lf 127007083520135) (lf 1335452) (lf 13356032135)) (node (lf 846763051944411276) (lf 14698569875) (lf 1753283) (lf 846763051944411276)) (node (lf 8707709976289488437388) (lf 1071984270166999206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16845856923) (lf 2056419) (lf 16845856923) (lf 16845856923))) (node (node (lf 112710479093893) (lf 7969930299079227113608) (lf 13423108168) (lf 112710479093893)) (node (lf 95119098552453) (lf 999917878962176198) (lf 15302574180) (lf 95119098552453)) (node (lf 11879702673) (lf 1941739) (lf 11879702673) (lf 11879702673)) (node (lf 103915996946589) (lf 17114816731) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 7748434236364146507923) (lf 14027432077) (lf 2080931) (lf 7748434236364146507923)) (node (lf 127004935774343) (lf 68725718605909) (lf 127004935774343) (lf 127004935774343)) (node (lf 4026966052) (lf 8855504637150434525356) (lf 4026966052) (lf 4026966052)) (node (lf 12752224440) (lf 140204511707326) (lf 12752224440) (lf 12752224440))))))
set_option maxRecDepth 65536 in
private def p2755658 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62e0c583bd0329 0x4b227bc1730341 0x18a0f4c1e903de 0xedc1fb44f98506) (w 0xee419b43f787f2 0xf041fe43318662 0xdb40148230866f 0xf6c1f882cf05a6)) (q (w 0x2da1fcc2b7079e 0x13ee05c80c1036a 0xb4616c83bb05a1 0xb66183823705c9) (w 0xb3a1ddc23b05c5 0x8f417244fd8436 0x58c09644ff8612 0x140e10d82d08a03))) (q (q (w 0x14161e881d707e9 0x104e08e840d0825 0xfd2283c1ed03fd 0x4b20f1c1e307a2) (w 0xf3c169450987ba 0x1436097812c8a17 0x692287c17b0029 0x7c4096451181f2)) (q (w 0x144e1ed82fc83e3 0x14561a880ff0235 0x3f411f850f0345 0xafc05682fc8a1f) (w 0x3440d1845a815b 0x88419942fd819e 0x14661f183ca8a2f 0xe0228dc3d907f9)))) (q (q (q (w 0x147619683330272 0x147e0e781e10259 0xcb2290c4210831 0x794096452386f2) (w 0x36c19341d183a2 0xc9e206840a83cb 0xf2a0bbc17700fd 0x5e4096440b82f2)) (q (w 0x14961ed83ca881b 0x9d2293c1e703fd 0xecc1d7828b06ee 0x4cc1d645298412) (w 0xf84096452b8766 0x102420380008a5b 0x53c0a381fc880f 0x53c0a382008813))) (q (q (w 0xecc13e83828a5f 0xaec28c4531875e 0x14ce021824e8a33 0x14d624b82130939) (w 0x14de25782130951 0x68213cc27907d5 0x14e60678101081a 0x4b229dc1730319)) (q (w 0x104408e40fb81f6 0x104620c8266823b 0xcba20cc1c90259 0x4d40c7453d86fa) (w 0x150604181828a7f 0xcba2a1c0830881 0x7b41ff454586f6 0x14b61b1852c8a8f))))) (q (q (q (q (w 0xcca2a0c0c90a81 0x16c03645498456 0x153611582d08a97 0xf2a2a7c2b505c1) (w 0x10622a8c1bf037a 0xa04197441983a6 0x9f41d745538666 0x54403343af8766)) (q (w 0x436021810c8aab 0x80c0ff815f0831 0x8140b381e88aaf 0x4bc0c6455983fe) (w 0x156e09983f30786 0x157600280030151 0x4b22afc05b0181 0x4c40b845618726))) (q (q (w 0x158e10181ff029a 0xb7a2b2c30705bd 0xb8a2b3c2bb0606 0x15ae0518569857a) (w 0x15b60f683090801 0x4b2219c0430865 0x6322b7c1cb03b2 0x15c6091817501e2)) (q (w 0x15ce01e803f0345 0xe6a2bac0d50315 0xc7c19f45778526 0x8140f5856e8af3) (w 0x15bc293457b8406 0x15ec0b48161025a 0x15f6151831c8a4f 0x15fe14f83070635)))) (q (q (q (w 0xc5a2c0c2a90639 0xd9c1f645838606 0xcae1b3832a87db 0x8122c2c1470405) (w 0x7bc0f4841902ce 0x5a409645878aae 0x7fc10281e703d6 0x162e0f3812c8b13)) (q (w 0x153a2c6c1ed033d 0x2042ba454f85d2 0x67401d81048aeb 0x524286419d829e) (w 0x163e01a83408a1b 0x63c0ca81750a19 0xab41d94195840a 0xc9c000459186a6))) (q (q (w 0xc9e18482e48003 0x164e18f83470681 0x67a2cac1610831 0x151a2cbc1eb0b0a) (w 0x40c0d14547876e 0x80c0f584188b33 0x7cc0f8459b840a 0xf54075819083e3)) (q (w 0x167e0a9819e8b3b 0x5cc27b814f0345 0x168e11f82628b43 0xb820c8c53f0321) (w 0x6dc1e5453f8612 0x169e01180c08b4b 0xffa2d4c1ed09ed 0x87419645ab8a5a)))))) (q (q (q (q (q (w 0x73409645ad86de 0xf0c1ff45af83b6 0x16ce18f833c8b63 0x100c200838f0a59) (w 0x99c29084148b6b 0x16542c442198432 0xd7c1f944158b36 0x7fc0c781950786)) (q (w 0x9427c419583ae 0xe601c855489f3 0xf920cec0cf0339 0xd841ce43e586c6) (w 0xe5e1b08396873b 0x9221ccc3610731 0x82412342498412 0x8b6103822c848f))) (q (q (w 0x8ba160c20b0581 0x81c118422f840e 0x8ce10382328463 0x41216cc2ed05b1) (w 0x33c0834105819e 0x92e104824a820f 0xdfa1cdc3610735 0xd7c1c0437f86be)) (q (w 0xd7e1af83828703 0x3b2078c0cd01e1 0x33407940ed819a 0x3be06680ee81e7) (w 0x14321c1c1a90b51 0xd842bb450d819a 0x32e06580f68a43 0x145207bc2ed09fd)))) (q (q (q (w 0xf4c28b44ff808e 0x145e1e685448a2b 0x156a2a2c3d30a91 0x49429441e183c2) (w 0x14a60958570824b 0x143a1fcc27307f1 0x105c133450f8412 0x99e20d8266882f)) (q (w 0x103a20bc423082d 0x9bc00a440f8842 0x82e105801484df 0x52103c2070029) (w 0x83400a42098412 0x9ae1358014841b 0x52139c2730029 0x130400a441b890a))) (q (q (w 0x108e25d80148843 0x52242c4bd0029 0x132400a44bb898e 0x13062628014897b) (w 0x5225fc4bf0029 0x130c00a44a7894e 0x125624a80148987 0x52218c4310029)) (q (w 0x4c13a4015888a 0x111622e82748027 0x9d2004c00904e9 0x11cc222400f801e) (w 0x836069820c84eb 0x108220dc4530835 0x117c211442188d6 0x111623184848847))))) (q (q (q (q (w 0x12f2229c47b0975 0x11dc260445d88fe 0x121623384be88e7 0x130a253c45b094d) (w 0x115c24a44bb88de 0x10a62148430892b 0x78200ac43f0029 0x14e40d241e187a2)) (q (w 0xfe613683f88863 0xd0221fc0db0305 0x4ec1fa44bd81fa 0x4bc07944bf86fe) (w 0x3fc1a884ff0232 0x4be0f881a081ff 0x162a25fc4bf07e1 0x8140ff815f02ce))) (q (q (w 0x130e0f582028983 0x131626085af02be 0x5d4263c0270319 0x7840a4812d0a52) (w 0x5260ca820503fe 0xfdc1fa81330a11 0x75c1e88148832b 0x9c09c80f08293)) (q (w 0xfd41e1818d031e 0x57c096402787ee 0x6a429d413982ce 0x132604882d283c3) (w 0x13fe02c804b00e1 0x11a2284c1a90341 0x1172294c0c9064a 0xd9c1914539814a)))) (q (q (q (w 0xa0c01282308a93 0x24406082d70aab 0x105c20e455b87ae 0x5cc0d4818e882f) (w 0x85e10b82c4883b 0x10721b5c36b07d5 0xeca2b8c3d103ae 0x10c0854577870e)) (q (w 0xf440eb853a8b13 0xf0c1fa458b8352 0x166e1c384028b2b 0xd342d4c23b0679) (w 0x10c12845b7870e 0x14260b9850884a3 0x69a2dcc02b040d 0xbac1dd45bb8202))) (q (q (w 0xe1c1a145bd856a 0x16e606685b88b7f 0xfe0d3803f05cd 0x170621d816f09e5) (w 0xcfa2e1c0130411 0x12122e2c38b0202 0x138c0098009001e 0xb9c1e2833c89c7)) (q (w 0x171e1a6823b070e 0xcf40ce83bf0809 0x8ec1c385bf0b8e 0x8f405282e28b7f) (w 0x16d60f485b48b8f 0x5a40b081e90b55 0x754048841c8b57 0xd342df45c987ae))))))) (q (q (q (q (q (q (w 0x172e11d82628b7f 0x8c21f9c3dd07e5 0x8d429945cd8012 0x5a40b0812c8b9f) (w 0x174e0b782048ba3 0x170e11b823d0b85 0x13bc009800f08e5 0x175e04582088bab)) (q (w 0x1766131801f04b9 0xe62263c4c7031d 0xa9c12f45db82aa 0xb9210fc04b043e) (w 0x8c211ec23d014a 0x6403642a78502 0x3e40cf401980de 0xa4416e82468bbb))) (q (q (w 0x1dc05b4291807a 0x177e14e831a85bb 0x93a2f0c3870b55 0xd4124424f8426) (w 0xd617082e3060e 0xed2019c0330b1d 0x39c197458f86de 0xc7c19745e386e2)) (q (w 0x167e0aa859e8bcb 0x16322f3c2b505c5 0x16c608083930b62 0x14322f4c03b020d) (w 0x1672286c53b03ce 0x2942f345eb811a 0x177e18385de8bcf 0xc6e17682ad0635)))) (q (q (q (w 0x17b6167802905a5 0xb422f7c2ed0625 0xc622f8c08f0446 0x8e419e45f38562) (w 0xff22fac3910473 0x17c27d45f7870e 0x17e6185840280bf 0x7741fb45fb871a)) (q (w 0x17fe0ee83f48bfb 0x1002300c22105a9 0x2da0dfc1bf0372 0xb8205bc1bf0576) (w 0xcca0dfc2df007a 0x176c2004603845e 0xf4c30043fd87fa 0xbac1e784fc8bb7))) (q (q (w 0x2042ed44fd856a 0xc5615183148bb7 0x2ea300c3090635 0x884168460583aa) (w 0xfce1b683f28c0f 0x100a289c3030a25 0x822304c28d051e 0xf041f8460b837e)) (q (w 0x9ec13e860d859e 0x4ec1c0460f879e 0xd6e084835a8c23 0x15b2309c2bb05c1) (w 0x3f408c461587b2 0x18660f681a48c2f 0x68a30dc3cf059d 0x103c065461d81fa))))) (q (q (q (q (w 0x3b609b80ec8197 0x4661a8804d0231 0x3c00480130889 0x17405c440f89b2) (w 0x5360a6839a8173 0x12f226cc15d0a01 0xaec2894501863e 0x4ec0d9812c8a27)) (q (w 0x175230fc3f507e2 0x1402277c4ef0012 0xa541cc45018696 0xf0c2cb45d582ae) (w 0x17760f585dc8c43 0x14a623483670a51 0x11c40638587084d 0x15e2213c47d0352))) (q (q (w 0x109c22c45798202 0x145e0738516884f 0x8ba2c3c31f0b51 0xa4c12346238502) (w 0x4f41bf4625867e 0x3240c14627850a 0xb5a314c42708aa 0x70c0bf462b8782)) (q (w 0xc72317c2010c5b 0xbbc18e428d851a 0x15042304631855a 0x1154064862c8a83) (w 0xf6423e4633884e 0x18d431683f48c6b 0x109c22a80c9079a 0xb5c10783288c5b)))) (q (q (q (w 0x20c23082b5079e 0x119406486290102 0xfdc1b2842708aa 0x11e431684690c66) (w 0xb441e985548653 0x18ba1b2c2d30182 0x11c406383e10ba2 0x7b421384550192)) (q (w 0x11b2063c47d08b2 0x7b406383ff070e 0x14a2063c47d08b2 0x115406481830bb6) (w 0x31c23a8329084e 0xd92063c465056a 0xad4063817f0386 0x204041843d08c2))) (q (q (w 0x115423280c90c52 0xba42a040c7884e 0x109c22a8465018e 0x32617685de818f) (w 0x85a0bfc3cd07e5 0x6a420a42178602 0x3fe00180fe8653 0x15a013c3d1004d)) (q (w 0x26a02ac0550006 0x3fa02bc097000a 0x1f405b4097808e 0x2de0f985b08137) (w 0x15a207fc27706d5 0x3742c541f380e6 0xd9631380c084ef 0xa041fb436b87ee)))))) (q (q (q (q (q (w 0xfce157831c87a3 0x175a20ac3d90795 0x95c16944278126 0xb9a213c42705ae) (w 0x9e4162443d8576 0xd842b042798602 0xa3418b4455868a 0x116618482e6851b)) (q (w 0xe8a230c2a90631 0x186a0a1c143028a 0xc2c18c43a385d2 0x6b407e858c88cb) (w 0x36c1b3832488d3 0x11b611d8566864b 0x11c615582a10011 0x11d625f837b07e1))) (q (q (w 0x101a000c0c70001 0x31c2094407818e 0x31e063811c8827 0x122a08ec3490b0d) (w 0x99a06dc4df01b6 0x15bc10240018002 0xaf405182e084cf 0x4f409d80c088f3)) (q (w 0x3ee06780fa88fb 0x14a609d81330401 0x101a074c0e90661 0x6ac29d44078142) (w 0x4bc07c840c8a77 0x844000412f834a 0xb4400d825e8003 0x7b427841a58446)))) (q (q (q (w 0xd1c19f42118966 0x103604180aa8447 0x68214cc4170531 0x13c2259c19f0bd2) (w 0xd8c1b0821107fe 0xd8615a83a28423 0xd8e1e782b50bd9 0xcba1d1c0830301)) (q (w 0x36408744f187a6 0x155617f83ea8a83 0x107a087c043021d 0xb7405f44138826) (w 0x84c17f82c4883f 0xa6e20b829a858b 0x1532085c0d90215 0x9641984417811e))) (q (q (w 0xac41d8425984b6 0x79610981e484b7 0x69a013c1d7004d 0xf3410081950a5e) (w 0xab412e452f8422 0x32c063454d869a 0x158608183408197 0x79c0f580cf0259)) (q (w 0x68610881a10346 0x107214dc29b04a5 0xf342ca456987aa 0xe1c2d9452f8a5e) (w 0x7b40d34587868e 0x8e01180ec8b2b 0x3b606880cf033d 0x88e18f83870445))))) (q (q (q (q (w 0x7a22d8c1ed0801 0x84409641e98422 0x10c61088430825b 0x742298c2110a61) (w 0x84428e41d18422 0x106610884188a3b 0x15ea2b7c2110add 0x844194457b8422)) (q (w 0x7c610881f08653 0x147a2d7c2110b5d 0x8442ab451f8422 0x2610880088aaf) (w 0x13020a4c2110291 0x8442ac44c18422 0x65610881948ab3 0x3a09cc2110271))) (q (q (w 0x844009400f8422 0x16ae10885aa8027 0x17322d9c2110b69 0x8442e845b58422) (w 0x174610885e08b9b 0x170a293c2110a4d 0x84426245c38422 0x1436108850c898b)) (q (w 0x13622ebc2110c3d 0x84423844d98422 0x99e108826688e3 0x4ba07dc21101f5) (w 0x88c237412f8422 0x33c235847f08ee 0x7b42cb84b28423 0x2424a446b82e6)))) (q (q (q (w 0x4c00784ba8967 0x5cc23445978012 0x177e0e981e88bb7 0x7fa2f0c203040a) (w 0x5740b1841903d2 0x3c25945e18bc2 0x58c0f444b38026 0x106a2f4c1ff040a)) (q (w 0x80a30fc0090026 0x1362313c1e909b2 0x18a610281ff03ce 0x7342d784d90985) (w 0x20c24941cd8c52 0x13660d785e08987 0x17a40e581d90c4d 0x6b407681ad0b5f))) (q (q (w 0x38c29d40ed83da 0x7c4097453b87aa 0x17861c783b0825f 0x24009800f0029) (w 0xab41ab83b28bd3 0x187e007861e8c4f 0x12f20f3c1e70259 0x12f61a8861d078e)) (q (w 0x125230ec0fd033d 0x162c23d462d80e6 0x704096462f819a 0x18d602081128c67) (w 0x20f3c1eb03cd 0xa7c18c4001842a 0x12f628784bc842b 0x18a42bd815d0add)))))))) (q (q (q (q (q (q (q (w 0x189631283408a1f 0xcfa314c521067d 0xac418e46378716 0x18ee1bd812c8c73) (w 0xccc19780290c45 0xe9414483a08c47 0x18fe2b982088c7b 0x186230bc34b0c2d)) (q (w 0xa941da4619835a 0x143e0d6850e8c83 0x6521d5c3ab0b55 0xcca0cac20102be) (w 0xcfa2d5c22501d6 0x18a41a046438726 0x9de13b81e68c53 0x4c004800f0845))) (q (q (w 0x7360d681cc8c8b 0x191e22d81ad0b19 0x190a0bfc17f0b99 0x148a07dc12d01f6) (w 0xe2411c421d843a 0xf742e2812c8473 0xd1c2f24523877e 0x18ee1ee863a8bcb)) (q (w 0x12fa321c37907e1 0x18ec1fb427d84fa 0xfc20e8c1d107ea 0x11c400c427d84fa) (w 0xfc61c985788033 0x1f603e82fb0581 0x7060bc840b0382 0x10f217dc2ed08d9)))) (q (q (q (w 0xba41b1440b861a 0x10f61ea85aa86c7 0x190a11cc34d0471 0x7dc286446d879a) (w 0x7461e681d083ef 0x11aa213c3d7084d 0x6a40fb446b8352 0x11c610982c883ef)) (q (w 0x22286c3c3034d 0xe122d5c2a3053a 0x9ec11743858826 0xee41fa441384aa) (w 0x5e407d43b9877e 0x3f40f8819f078e 0x22415c850a81f7 0x190e1c583b28c77))) (q (q (w 0x4b2324c1eb0329 0x18d4055464b8202 0x181e17786068c6b 0x9d40078013040d) (w 0xb5a113c22b044e 0x242da80130416 0x652115c275001e 0x30423e84f903ce)) (q (w 0x17f41fa862b03ba 0x2b4009447d83ba 0x9ec147800e89f3 0x18ae118861a8b6b) (w 0x7f22f2c3cd0bc9 0x632326c16d035e 0xb5a06ec1af01ba 0x24007820b012a))))) (q (q (q (q (w 0xde411382750026 0xf3c2ff464f879e 0x2400980948bff 0xa341fc82a90456) (w 0xf3c0ee8631063a 0xfe618285f68457 0x18ae1e785ed0c55 0x191a328c2ef0af9)) (q (w 0x100a323c0d1019e 0xdfc1fb46538732 0x12fc1e181d701ba 0x6a401340dd879e) (w 0xdcc1e0862a804f 0xf3c11583f707ea 0x9f613e831c8457 0xf04315860f0639))) (q (q (w 0x8ae1e7822b04fa 0xf3c113864f0c19 0x3c13a820a84fb 0x18ec20b83c108da) (w 0x9f6113827d0c36 0xdfa1b9c0810155 0x20421f44178a52 0x75c13b864c88db)) (q (w 0x12fe071858a84ef 0x54c19d82930731 0x100c1e0850d05ce 0xbb416f450d8802) (w 0x49409645298612 0xf7c1f085c5067a 0xe1c2e883ff077e 0xf04294412583da)))) (q (q (q (w 0x6ac08a460d8ada 0x8ec1a883408357 0x24e049859c8c1f 0x186e15a82e905bd) (w 0x2ca0a7c14f0b09 0x19c034412b8256 0x264001801b0b0b 0xdac08f8133027a)) (q (w 0xfd41fb83cd06fe 0x9c421a85f303ba 0xf6c0f180ad04da 0x14420f1c3db0bfe) (w 0xf3420b4511835a 0xb22315c3f507ee 0x34c1e5463b8a6a 0x44095464d81a2))) (q (q (w 0x9cc052803e8257 0xf3411680ef005a 0x6d40de806507ea 0x9b405981230372) (w 0xb609582bb07b6 0xfe0f385bb0259 0xfc1ba81db07ed 0x2c403d82e70492)) (q (w 0x154016800b00ee 0xaec13682710566 0xb61ed850500ae 0x65c1ae833f0491) (w 0xee410083cd0016 0x59c23a839b0166 0x15608f812303b6 0x2c403d803f0491)))))) (q (q (q (q (q (w 0x105a01fc2710016 0x2cc0da83f70a5e 0xb6c02a81e7007e 0xf6c2b6826d04e2) (w 0x73401685f3098a 0xc5c17482ed0632 0x18aa01fc3030a26 0x28c0cc80b3036a)) (q (w 0x13142f9803f05ce 0x144c1ed826d005a 0xc5c17682e90576 0xb60e683030632) (w 0x17341ba81e70401 0x7ac0018584807f 0x16c09c80990036 0xacc1b2841706fe))) (q (q (w 0x2bc1fa83cd007e 0xb405681dd0bfa 0xf6c282826d04e2 0xc5c17682e90a26) (w 0x18a016c3030632 0x7741b580c10be6 0x193404c83cd0256 0xb40908011000e)) (q (w 0x144c1ed850504da 0xc0c18b82e90576 0xfe18285b0805b 0x122a02ac02d0891) (w 0x137c0e68083087e 0xf34282849b08ce 0x1541ed81dd07ea 0x11b42444057805a)))) (q (q (q (w 0x135417c81cd0176 0xf3402b81e308c6 0x7742ff83f50936 0xf6c282802d00aa) (w 0x1562fe8446805b 0x15e0e681a90291 0x5fc0b88409033d 0x75c07381e703fa)) (q (w 0x6a4262858b02e6 0x15c032c3e70c5e 0xb7a02bc3e70c5e 0x254285407b846e) (w 0x25615a82e906c6 0x7741e8828d04e9 0x118c1748361012a 0x81a04ac01108ce))) (q (q (w 0x13f42e385c30ad6 0xba41b083630456 0x1122057c02d056a 0x10fc1e7808108fa) (w 0x2bc24d848b09be 0x2c61838214815f 0x3041b28285081e 0x20422381dd0bfa)) (q (w 0x122424c84d5087e 0x15c04a80af09a6 0xa8421a40af805a 0x152059c3070632) (w 0xb4059840f06f2 0x182a02ac0af09a6 0x9f4183861b08f2 0x2ce15a82e906c6))))) (q (q (q (q (w 0x10dc0ee864903a1 0xb405983cd0892 0x15c04a80af00aa 0x2540e64055805a) (w 0x15401684bf012b 0x15423381cc815f 0x9dc1e880dc8167 0x2541f3862f03ae)) (q (w 0xb405780b306c2 0x118c0e6409580aa 0x18d202ac055012a 0x10a204ac0cf019a) (w 0x20c04e809502d6 0x34317845705fa 0xf9c0e68011000e 0x126a04ac1ad00aa))) (q (q (w 0x2be04080830ae2 0x112202bc09500ad 0x65421b40b38bfa 0xdec0f3844903ba) (w 0x119c21f84df079a 0x15c059849b0916 0x15e02a8095015e 0x1ee18382ed00f5)) (q (w 0x8f423c85d90415 0xbb414e823700f6 0x10fc22040af860e 0x25402a80270a86) (w 0x11c424640b38896 0x150c05980dd890e 0x2ce04a802700aa 0x3be02b861509d5)))) (q (q (q (w 0x374077843f0c75 0x37604a802700aa 0xa1405880830965 0x37404080c106d6) (w 0x9c05981dd0bfa 0x15c04a8055005a 0x14bc16e80ba804f 0x4c00481e70132)) (q (w 0x194161802d04ea 0xdec1bc8055012a 0x7741fa83dd0bfa 0x8403140b1879a) (w 0xb9c16e80bd0176 0xc1c18c82a10516 0xdec1e083dd0162 0x7742fe83f506f2))) (q (q (w 0x18e1e68057005a 0xc7c1a280cf0c95 0xc6415084248163 0x15c183802700c6) (w 0xfdc0e183a28167 0x2ec1bc85e88177 0x9c031802d0166 0x194031844100aa)) (q (w 0x10a2013c095004e 0x3c009800907e6 0xbb4016857d0192 0x1532013c057004e) (w 0x13bc2cb82070b86 0xbb400780130012 0xb7c1e28344805b 0x15e1e282de80ab))))))) (q (q (q (q (q (q (w 0x18e1c882410679 0x19605280a3040d 0x2561e98227059d 0xd02059c56f03fd) (w 0x8ec05dc0cf01a6 0xdb42f240dd88ce 0x33c006862481df 0x334278412181a6)) (q (w 0xde419a412b81a6 0x3341a985148293 0x3342a9416781a6 0xda41f5417f81a6) (w 0x6662ca84a6832b 0x153a0dac34901b9 0x29c17041b98612 0x7360d4858c837b))) (q (q (w 0x344008847f094e 0x746067800d000e 0x10820ebc2ed0639 0x183c0da841b064a) (w 0x74424a80d3019e 0x340088007090a 0x6d6109854881a7 0x10c055809d0331)) (q (w 0x108c323841b0106 0x33c068847b01a6 0x4400381d1092a 0x185425340d3801a) (w 0x32402184228333 0x100c04e83990156 0x191c0f685950836 0xe7c0698083094e)))) (q (q (q (w 0xc2409380cf01a2 0x74424a84850332 0x118c0088007001a 0xa4c0f6840281a3) (w 0x34e1848249037a 0x66618482e9062d 0x44003848501a2 0x652068c47f001a)) (q (w 0xf4c16a41958602 0x7542b441bd85d2 0x111404184950bd2 0xe6a0dec081037a) (w 0x7461a0833d02a6 0x11720edc0430819 0x3b420d41dd8612 0x6f405580430bd2))) (q (q (w 0x14a4211809d014e 0x9ac139826f040e 0x82c10481dd05ce 0xc8a0dec45d01a2) (w 0x9c05341e38426 0x11140f1836708a6 0xb9c29482e90846 0x82c10481dd05be)) (q (w 0x6f4210845d01a2 0x9ac13784e3014f 0x6fa0dec0d104e6 0xdbc19641dd8606) (w 0x57e0af856e83c7 0x85626e809108a1 0x35404081830949 0x8b604484508457))))) (q (q (q (q (w 0xb4a10ac2150455 0x137410a82b507a6 0x8f605185388457 0x8ae26e82e90455) (w 0xb82124c2410ac9 0x2d2139c2b50606 0x1fe22e807f0182 0x4dc03f824509d9)) (q (w 0xb8c0798123026a 0xad401583bd07ae 0x1fe15a82d304e6 0x114205ac41f08a1) (w 0x6fc22e40bf817e 0x2d405f807705f2 0x3cc0918135026e 0xb4c15a802b07ae))) (q (q (w 0x1fe17482b500fe 0xb8c122822d08b9 0x1fc166802b056a 0x1fe26e822b09da) (w 0xac03f80650971 0x854168402b88fe 0x137417484dd0056 0xc0c309402b89d2)) (q (w 0x1fe11d854c80cb 0x2205ac3770c81 0x17a05fc5c3046e 0x55c033405f84da) (w 0x4d62b183fe81e7 0x160c2bf85810965 0x294051849482af 0x8ae2ec8494842b)))) (q (q (q (w 0x179a0abc2e902ad 0x15bc100422d848a 0x7641c5853084e7 0x15bc22042778ade) (w 0x15ec0af84c084fb 0x1294184849a82bf 0x6c413e82048517 0x16cc201811f03da)) (q (w 0x127c2e883870516 0x163a13ec457094a 0x17b4316428b854a 0x25403281dd05a6) (w 0xba41e982b50492 0x3ce14a80f2812b 0x77614e82fb0965 0xc7c1a481530681))) (q (q (w 0x54e1cb839b0476 0x68a124c16f0401 0x96a146c17b0146 0xc2418b425b82de) (w 0xa960cc84a4852b 0x146a166c3df07f9 0xf6420085d702aa 0xb460aa839a859f)) (q (w 0xb560128283045d 0x158216dc09f080d 0xb4419f423f847e 0x7040c7819703e2) (w 0x66c0bb42e182e6 0x69a0bbc173031e 0x66e080857902aa 0x4c12385ad05c1)))))) (q (q (q (q (q (w 0xd040d382930366 0x2c1ea8173063e 0xae41e081230022 0xafc03c8075057a) (w 0x6cc0cb818e85c3 0x8e4009418f82e6 0xa0411781978702 0x73c0c38333065e)) (q (w 0xf5418f81c109ee 0xae41e08123000a 0x61e15f8079057a 0x61c0c782e1067d) (w 0x61e1ea831f00ea 0x28c00985ad048d 0xcfc0d382930a42 0x6ec1f1800b0682))) (q (q (w 0x5cc0c383cb0a5a 0x4a400883d5063e 0xa040cb41298246 0x6243118333065e) (w 0x5dc045807309ee 0x6dc1f181bb0252 0x61c1e5855107ba 0xf540b9831f0246)) (q (w 0x9c42fa83e48247 0x95c12a83128253 0x4c17b83df03a2 0x1d431183cb0252) (w 0x4ec1b881930116 0x145c199832f0502 0xc7c080812d01ce 0x48c00883d502e6)))) (q (q (q (w 0xcbc1b882d08117 0xf2c096818907f6 0x1d40cd81a70346 0x441ea817300e6) (w 0xcfc1a082930246 0x64a03ac31f0116 0xf54073832f0276 0x8741ed80128253)) (q (w 0x104c12b83128277 0x9b417b84270a3a 0x91c1e5813b07ca 0x18dc0cd80a300f2) (w 0x1d4094812d07e2 0x22c1a0833f0526 0x1400580110246 0x1d61ea8173063e))) (q (q (w 0x64c09682c10b49 0x91c311837104e2 0xc075843d065e 0x148c1fa407987aa) (w 0x90c0cd839b0a3e 0x40c1a0833f007a 0xc7c28b83d502e6 0x64a045c075090a)) (q (w 0x1574311819b0a3e 0xc7c04580eb087a 0x11da045c3d502e6 0x22c06680d101de) (w 0xe040e7812c8117 0x188c11481290326 0x10f403c8333065e 0x33c081820901d6))))) (q (q (q (q (w 0xc7c19f833d0af2 0x1e603a83d502e6 0x7c403e851f0c65 0x22c20a83d90726) (w 0xf540b9831f0a2e 0x8fc117407d80f2 0x147419780eb0b72 0xf2c160826d0702)) (q (w 0xf540b9831f0a5a 0x1e41c3807d00ea 0x188c11f82068117 0x39c09483330052) (w 0x1d41ea8173063e 0x48e1d3831281df 0xbd4136822f065a 0xbc40dd83cb0582))) (q (q (w 0xd0401e8521034e 0x5cc18f823f0206 0x121403c807507aa 0x3bc045812d00ea) (w 0x2417a83128117 0x6dc1c483a70796 0x8a40c982f10702 0x10f4199832f0c46)) (q (w 0xc7c096808b01d6 0x1f403c83d502e6 0x10f4123407d81de 0x66c1a0803d0412) (w 0xc7c03e8101072a 0x1e603c807502e6 0x1e403ec0d10421 0x59c09040798642)))) (q (q (q (w 0x178a045c0d108ee 0x78c007412187aa 0x6ec1e582b7044e 0xcec123803d034e) (w 0x48409683d502e6 0x1e4045831f0b8a 0x162420d41218712 0x35407584230277)) (q (w 0x81a0b3c10301ea 0x59a0bbc3330a8a 0xd0408181770a02 0xc7c1ea80750242) (w 0x5da090c0790116 0xcf4081820901d6 0x1d41ea831f067e 0x11ca0b3c0790116))) (q (q (w 0x5dc0758187837a 0xb2c199418987aa 0x7c41e580e70252 0x66c0d3852107f6) (w 0x6240818341007a 0x1d41ea8173063e 0x4a60b380790116 0xcb41d382ef04b9)) (q (w 0x8fc21e82210412 0x22c0b381290242 0x1d41ea831f00f2 0xbac2a6818880f3) (w 0x8fc11d822101ba 0x22e03c8075063e 0x108c2c980f50b11 0x38c075841b0412))))))))) (q (q (q (q (q (q (q (q (w 0x1d40bb818901aa 0x37604583d5063e 0x83c29981ab0835 0xccc19f83a9046a) (w 0x11dc09580bb08be 0x1c06680cf01a2 0xf5418f807501ba 0x9142b0408b8116)) (q (w 0x73c1c4838081bb 0x8a40c9832f0012 0xc7c10380290b72 0xb4211412187aa) (w 0x29c135826f0276 0x48419980d501d6 0x404077812d0a32 0x140419e80bb01ea))) (q (q (w 0x1d41ea81730682 0xc7c03c80dd0116 0x18dc1f783808177 0xaec09683cb0202) (w 0x8a40c980090a32 0x3ac199832f0c46 0xf540b980ef0412 0xc7c06e808b00ea)) (q (w 0x1e405d82410476 0x3340bf860280eb 0x2ec11d8075000e 0xc7c03c80dd0116) (w 0x34423b407587aa 0x22e0d4828c80f3 0x1d419c81730399 0x2ee03a834709e6)))) (q (q (q (w 0x522068c2bb0a49 0xf5407580090452 0x3bc04580a681df 0xf540b9831f01a2) (w 0x90412280750672 0x6a40cf408b8176 0x1d419c8173014f 0xdf4030813e8177)) (q (w 0xa3431f841901ce 0x6a40f581e703ee 0x1e405d83d502e6 0x18603a8339068e) (w 0x131c01486110669 0xa3431f80eb0b3a 0x1e41ea8173063e 0x6a403a8339068e))) (q (q (w 0x68a014c08b00c2 0x5cc0d485730152 0x79c039819080c3 0x6a4030819f0346) (w 0xd1c03c83d502e6 0xa601480750672 0x1064030c59f0161 0x6a420e81910392)) (q (w 0xd1c03c83d502e6 0x782045c02900ea 0xf540f3841901ce 0xd1c03c81550153) (w 0xa418f8103068a 0x40c0b980a700ea 0x13dc2d080a8814f 0x6a403a834700f2))))) (q (q (q (q (w 0x10640e980608163 0x1cc0c384c70392 0x6a404580a70162 0xd1c03c83d502e6) (w 0x1662014c02900ea 0x2340c34061814a 0xbfc1794075810e 0x7b422d81e88117)) (q (w 0x2c60d685dc814f 0x7b423483090ca5 0xc1418b40b18162 0x3460f585108177) (w 0xa2a01fc3df007d 0xbb403f40eb86a6 0x2a60f580a880ff 0x772002c00500bd))) (q (q (w 0x9d4016405f8546 0x34e069824a805b 0x19a077c0890a05 0x1ae038806b0296) (w 0xcfa080c3df07f1 0x40e1df852d028e 0x67a090c009030d 0x2f2094c1a903ce)) (q (w 0xc240df40bd80b6 0x4ee1c9852c8257 0x4c409a862102e1 0x4c60f6820303fe) (w 0x4d609e828506bd 0x4f624980270945 0x126c184805f0bdd 0xc8a09fc49f094a)))) (q (q (q (w 0x4f41b3813f0a6a 0xa9424d413d8642 0x46209ec13d0932 0x15ac115411981be) (w 0x129202fc2ed00be 0x3a209fc0fd0c32 0x4cc12c8051003e 0x38408a861702ca)) (q (w 0x14041a5803d01f6 0x124216401f81fa 0x44c0b2842c81d3 0x5ec2c6413381fa) (w 0xc40748149892a 0x129409f80fd0266 0x1254052849a81d3 0x3a406f846902f6))) (q (q (w 0x101206fc4a5027e 0x4b422a83930522 0x18741e183c702f2 0x129422b80df03e2) (w 0x52206fc13f01fa 0xd4404b80fb0232 0x115c09f801f01be 0x7e0d680fd094a)) (q (w 0x127409e81570941 0xc242df4095812a 0x17a04bc01f094a 0x128409e849d0692) (w 0xc24b823b012e 0x20405c854280bf 0xe4405584b3085a 0x100c1f0809d05ba)))))) (q (q (q (q (q (w 0xc242b6803f0a1a 0x25424c805f0086 0x7c24084a50936 0x129418484a50b36) (w 0x7c13e405f8936 0x7c184850c803f 0x126c02f8215094a 0x43a00fc4a503da)) (q (w 0x57c098405f82b2 0xbb414a40958b5e 0x7e00f849e812f 0x18341e182370161) (w 0x15c2d440b18ada 0x37e14f846480af 0xb3200fc01f0925 0x106400f40e984e2))) (q (q (w 0x466174858281f7 0x15a099c3df0801 0x3a202bc23b05da 0x2240c340e9861a) (w 0x7e413b408f811e 0x4fe0d4801e827b 0x13ca0a4c5f1089d 0x5220a5c0a30372)) (q (w 0x171c0a5818705da 0x113a0a4c2ed056a 0x52e0d481730bd6 0x10e20aac2a303ad) (w 0x2fc14e825f0096 0x894176807909de 0xabc02c806a82af 0x1034020844f0872)))) (q (q (q (w 0x19404e814b003e 0xbb40aa815704e2 0x992020c00309b6 0xabc025806b004a) (w 0x2bc00182ed0872 0x104084835900f2 0x32427740258292 0xbec11d8439043e)) (q (w 0x61a012c2ed004a 0x13ca020c0a50146 0x2be17682bd0a7e 0x2bc0c380f709e5) (w 0x12d427280250082 0x139405884f2804b 0x133425a8025091e 0x2be15681d6804b))) (q (q (w 0x2d2058c40d09b9 0xd3409e40b582d2 0x10fc04084d70182 0x137a064c48909aa) (w 0x324041848b087e 0x3de194801e8193 0x3cc12d85910269 0x5bc025807100de)) (q (w 0x9c21b8003055a 0x138a001c025015e 0x13a40f6803f0bf6 0x19405f404b804a) (w 0x19617680a30ad6 0x9415681d70095 0x2fe17785028097 0x1ba09ec31108c1))))) (q (q (q (q (w 0xdc018843702de 0x2e42244037855a 0x9ac03b8073086e 0xe7201bc467006e) (w 0x34431380b5025e 0x6b40b68357097a 0x4d4064406f84d2 0x8042b7838f0762)) (q (w 0xe0c00f84490a4e 0x119c01382ad03da 0x9a409e40b581d6 0x5bc21b40b984da) (w 0x119c03780b9016a 0x12c0578631006e 0x132c001c0250006 0xfc2fd8644806f))) (q (q (w 0x160408c86448097 0x9401b82e90afe 0x118402540378006 0x9426881ed0612) (w 0x7a001c0030996 0xc14099404b8b92 0x130c29b82c880df 0xd0c2da8262815f)) (q (w 0xe442fc40b584c2 0x15642ef85568173 0xce01985a28193 0x2d2068c5ab0bb1) (w 0x48205ac0310076 0x15d2075c013001e 0xfb4238832b0386 0xa8c07541218426)))) (q (q (q (w 0x4d60ea801e825f 0x4f607381d30319 0x10aa077c2eb01dd 0xfc304861f0556) (w 0x122a0a4c49103da 0x52418c84910612 0x24400f41498906 0x52e0ef801e8123)) (q (w 0x7a0aac1d3003d 0x62c00f41578326 0x2660be809882bf 0x7a046c08d003d) (w 0xf5c00f4087810e 0x59e1ea801e82cb 0x7a0b7c1af003d 0x5d400f417182e6))) (q (q (w 0x38e071801e82e7 0x6c2073c0e7003d 0xe0c00f417582fa 0x6262ce801e82ef) (w 0x7a0c5c557003d 0x156c00f418d8a12 0x646302801e831f 0x7a0c9c5eb003d)) (q (w 0x176c00f419788d6 0x68e29d801e8337 0x8a0d3c4d9003d 0x2a400f402382fa) (w 0x1d603a801e8153 0x7a049c093003d 0x4a400f40298052 0x2be0be80ae8253))))))) (q (q (q (q (q (q (w 0x7a064c0c9003d 0x132400f41218242 0x7e09e801e82fb 0x12b200bc0170305) (w 0x66c274413d804e 0x2140c0418389c2 0x122c0ac85408337 0x12b40f680ed0402)) (q (w 0x5c0cd81c30892 0x5e27484d3010a 0xe1410c81450219 0x5641d083a50512) (w 0x71417f83e90402 0x9e416382c90386 0x5c041843f0302 0x1124076848b03da))) (q (q (w 0x12b409e84e709a6 0x138c1788580802f 0x139400185fb049a 0x12b40f6803f002e) (w 0xbc431c8436802f 0x2162728003049a 0x4c200bc01709d1 0x3b60f6813f0316)) (q (w 0x134a06bc0d70309 0x71c00b41318746 0x5e09e84e70262 0x5c274818301d9) (w 0x21423384ad073e 0x70c0c04017895a 0x1782042c4370492 0x36a076c56f03f2)))) (q (q (q (w 0x5641d5810f0662 0xa1401180ed0402 0x8e24584670506 0xdbc153854705ad) (w 0x15bc07682b9071e 0x1401180c109f6 0x138c15480850102 0x9340f6803f01be)) (q (w 0x119c293850f002e 0x5c01b84e509d2 0x139423380f70892 0xde14e812e8047) (w 0x1012042c2ed0b95 0xe441a88055033a 0xf141e082e50bea 0x17ca02ac23b05be))) (q (q (w 0x22413540db860a 0x8ec22640898be2 0xbb405f80ef03e6 0xedc2b6845081bf) (w 0xc0de85f10bda 0xbb415a85c7049a 0x6942b3803681db 0x37c03240ef85da)) (q (w 0x3aa032c0ed0022 0x12c2016c02d073e 0x1ea032c06505f6 0x224226407b856a) (w 0xbb405f84ed0256 0xb2044c46f056a 0x224016c07b00ca 0x97c018818680cb))))) (q (q (q (q (w 0x16f411d80ef00e6 0x86c05f806500fe 0xb6176802d0546 0x632011c0230959) (w 0x39c0ab40318082 0x1ce01b831280cb 0x16602c808d0181 0x1ee1298287049d)) (q (w 0xbb418480bb00e5 0x15e1a6805680e7 0x14a203fc1a30291 0x4d40af40898476) (w 0xc605480308177 0x81205fc0e30291 0x79c0c640df82c2 0x39e0d3819681c7))) (q (q (w 0x157a076c3710761 0xc1c13a40ef8296 0x18e421440f78606 0x6f4001845a8257) (w 0x4aa097c207049a 0x61c097822f05d2 0x9ec1ce83ac8263 0x49c098826906de)) (q (w 0xc62093c187040e 0x186a098c30904f6 0x8bc15a82e901a6 0x34e09783090262) (w 0x33c0938123067d 0x16e4106832f030e 0x5fc11782e901ee 0x34a091c12f040e)))) (q (q (q (w 0x81c06781870446 0x70c060801481a7 0xb5404180990302 0x48c1e98167088a) (w 0x12ea069c12f01a6 0x34e0c380d3068e 0x8c41748581030d 0x121409780d30466)) (q (w 0xde156803681a7 0x7a091c16502f9 0xc3c02a401f82ce 0x49e0b8812880ab) (w 0x522094c1630291 0x5ac0a4412f82ba 0x5160b681488263 0x5220aec3550291))) (q (q (w 0xd3c0a4415f8696 0x58e1a8814882c3 0x5220b5c1ad0291 0x13c0a4416d82de) (w 0x1260248148809f 0x522022c0450291 0x3e40a44047808e 0x3f607e814881f3)) (q (w 0x522070c0e10291 0x1340a440e581ca 0x4460888148809b 0x52208ac1150291) (w 0x46c0a441138226 0x45e08b81488237 0x41a082c1090209 0x42407841078212)))))) (q (q (q (q (q (w 0x14e084805281e3 0x632084c10902e9 0x161c22e41498152 0x5be10481870976) (w 0xd0208dc1450235 0x1f40b7417581fa 0x20c21f407d8642 0x5f403e842082fb)) (q (w 0x3dc2f9805080fb 0xdbc0678145022e 0x34c0b780cd0662 0xc6c0c3807d02ba) (w 0x334198836f01ee 0x1f40ae80d302de 0x16dc2114051830e 0x61c23884bb08ba))) (q (q (w 0x1442108083041a 0xba4095818680a3 0x1462428051088a 0x5421481350ba5) (w 0x129a00ac051030e 0x560288015027e 0x7600e8111051a 0x55a028c16b0235)) (q (w 0x4140b0407d82ca 0xe1c1df833d068a 0x5ac2c640cd8bee 0xf421840cf81fa) (w 0x5d40f3816b048e 0x1c4017806c807b 0x100c09d8400805f 0x1c604880ba80db)))) (q (q (q (w 0x45205dc2970821 0x176400a40d381ca 0xc7c0a9828f0066 0xce11d811d0692) (w 0x49a072c1c50301 0x3de0aa80fb01f2 0xe1c2bb852b0205 0x4b4070853c81f3)) (q (w 0xedc1f080eb0726 0x1e420081330806 0x4a40fe40e1863e 0xf841c9812d01f6) (w 0x3ee0b684010806 0x1be05c806f01d5 0x5e409681290405 0x1e40b580cf016e))) (q (q (w 0x36c217407983da 0xecc076835a816f 0x116206dc29f071a 0x2400a40ed866e) (w 0xa7c004c013001e 0x5840a28577075e 0x1162007c3870202 0xcdc06683450076)) (q (w 0xc242fb83bf070e 0xaa41bb83b08027 0xee00982410012 0x15fc08c85810011) (w 0xbbc18b40cd85d2 0xc2c18280088207 0x52081c6510206 0x1e0088007001a))))) (q (q (q (q (w 0x12c4226816b0129 0x4a4053400d800e 0x7b4139844c8023 0x16cc08f81450962) (w 0x138400680070612 0x80c09780b2801b 0xd0412280f28167 0x82a01cc039067e)) (q (w 0xc9c06882bd016a 0xbb417d823b0112 0x18c1548008816b 0xc242fb83bf01f2) (w 0xf0c2b640d18202 0x2b404c40cf819e 0x3ac060804907be 0x10bc155805b00d2))) (q (q (w 0x29c09481d90072 0x57c03180e10632 0x12a423884af063e 0x3c0418443012e) (w 0x3400b80cf0612 0xe618482ce801f 0x29c09481550409 0x5b400b830901f6)) (q (w 0x3e0068007001e 0x1122006c0cf0019 0x340f6816b0166 0x3600784ab000e) (w 0x62007c4330819 0xdc18940198272 0x175400c800f05da 0x1434201809d0082)))) (q (q (q (w 0x1c2b681ed07c2 0x18e00680e90612 0x7b40ed809d0a19 0x18c2584025804a) (w 0x5e42ca4063802e 0x102c1228014812f 0x3ac1ef80eb09f2 0x14cc14b80008133)) (q (w 0xd2405a400184a2 0x2ba056c4af0952 0xe403983cd0ada 0x133a01cc00707b2) (w 0x1434044809d03b6 0xc242b681ed0782 0x340318039096e 0x8d40a784548073))) (q (q (w 0x40ec856f0396 0x314217808b0ab2 0x76c04f80a10186 0x10fc25780ad063e) (w 0x1c08480830886 0x640074001801a 0x27402080a501e6 0xf8428684030112)) (q (w 0x15b401f81ed0782 0xc2403180070002 0x12d2000c039001a 0x341848001004a) (w 0x169c0ab4001802e 0x14c035400f811a 0x59c0a58064804b 0x35402f82008073)))))))) (q (q (q (q (q (q (w 0x4d401c8157014e 0x39c258403982ce 0x29a029c0070002 0xf0404d8401017a) (w 0x1d41228459085e 0x17e0bb81350612 0xc6404c827f0181 0x90407640638612)) (q (w 0xaca032c3090722 0x18c18c800500b2 0x4d4184805f00ca 0x17e053806c80b3) (w 0x10bc021837301dd 0x252031c09d0952 0x16402f8063027e 0x40298309001a))) (q (q (w 0x1540754059800e 0x164176831505f6 0x110a029c30900a6 0x14c000800701ce) (w 0x110c09f850680ab 0x14c184805f02aa 0x5c003800100aa 0x3cc00c84348003)) (q (w 0x100c1f080a50082 0x15b401f81ed0a1a 0xc2400084ab000e 0x22000c00109a6) (w 0x17ec20083df08c2 0x41cf80230612 0x36c05b80088033 0x5a4184860108c2)))) (q (q (q (w 0x6400681ed014e 0x106000839f0046 0x4c25485370b9d 0x15c1a381ed03de) (w 0x1c020838701a2 0xe7c0118309001a 0xea006c0190002 0x16cc08f83870202)) (q (w 0xc241c3840303da 0x1c02085d109a6 0x61a000c00d0002 0x2006c0450092) (w 0xaac00440138332 0x71c06b40098542 0x540a680d28033 0x374146833f0482))) (q (q (w 0xee18f80fd02ea 0xd614680fd0069 0x79a01dc15f0075 0x106003857b0252) (w 0xd2005c00b09f5 0xba415a800d0146 0xd60038138801b 0x79a022c00704cd)) (q (w 0x1c0924049800e 0x15600380a880a7 0x52202bc00701c5 0x1c01e4059800e) (w 0xc60038030807b 0x9ca02fc0070165 0x1c0644063800e 0x1e00380f680cb))))) (q (q (q (q (w 0x13aa020c04100bd 0x1ae26884dd03ca 0xcfc08f83950079 0xc7c0af80fd0c52) (w 0x1b63218062807b 0x1b41da83710091 0x7d42af406d868e 0xbc0334073814e)) (q (w 0x52017c05b0a96 0xea023c04d008e 0xb4a01dc03d02d6 0x4f4273403d811e) (w 0x9e01384b8809b 0x5ac020405b89ea 0x44a020c4b1089a 0x3f40b58131001a))) (q (q (w 0x10401584b90876 0x3627482c3049a 0x6d4275803b0971 0x3412684ed09ba) (w 0xf4228400d80b6 0x13ac1e984b9045a 0xba415a832509da 0xb6a01dc05b001a)) (q (w 0x28406380cb0216 0x50c16d80ba807b 0x56c087810d01b2 0x314061808b007a) (w 0x20c0ca801901ca 0x16c01d84dd0162 0x36274800d0086 0x12b201dc0130099)))) (q (q (q (w 0x10600984e100f2 0x43401a80f5012d 0xf40a0815b00c6 0x274256843703da) (w 0x10c00c80ab0892 0x6600980e50082 0x2402e800b0049 0x1bc05c8005086e)) (q (w 0x20412681ed007e 0x642248041095a 0x3400984e10076 0x1400984f2800b) (w 0x12e2002c00509ca 0x182004c4ad0026 0x45400e80dd078e 0x5840a2816b00a2))) (q (q (w 0x4c270400b81fa 0x4c273400d89da 0x2c274401989ea 0x2e004816100a6) (w 0x10ec2e082b100d9 0x2422880cd00d6 0x93401180130016 0x160068005073e)) (q (w 0x682005c013004d 0x13200ec0a302f6 0x212005c0190016 0x660b182fb006e) (w 0x8e275801309bd 0x1372012c56b0065 0xce00984d1005a 0xee265801309a1)))))) (q (q (q (q (q (w 0x4e22880130891 0x13a201ec00109b9 0xcc01e803f8206 0x212019c0050076) (w 0xbec01b843b009e 0xcc1618001002e 0x34002803b02c6 0x9611d80248067)) (q (w 0xde00280030011 0x22016c02d007d 0xbb4011800d004a 0x426e84e902fa) (w 0xcc01b839f005a 0x1c2002c0050076 0x802012c00502da 0x194048813500e6))) (q (q (w 0x5cc01a402d800a 0x192016c02d0072 0x2443034033800a 0x2fc0124035800a) (w 0x12e201bc443000a 0xd4254842f005a 0x110c00280370122 0xb4002804a805b)) (q (w 0x24c0528014806b 0x4fc00f8057003a 0xd400281710892 0x14091402d805a) (w 0xde002813e806b 0x59201cc0050121 0x140b8403b800a 0x1060028188807f)))) (q (q (q (w 0x642025c005031d 0x140c9404d800a 0x1460028054809f 0x21a014c0050051) (w 0x1400f4053800a 0x1560028134803f 0x5b202bc0050241 0x1402c405b800a)) (q (w 0x176002807e80b3 0x1f2018c0050061 0x140034061800a 0x16002800e800f) (w 0x15402f80110409 0x24003805c801f 0x540408040800f 0x10c04e80a50156))) (q (q (w 0x7c00e800300b2 0x1c004803f006e 0x54403484248023 0x8400d8107028e) (w 0x67c052804f0082 0x14401b80590062 0xb400b8011073e 0x1c0048029007e)) (q (w 0x15406f8044800f 0x3c2004c14500b6 0x3040028061026e 0x1600380390076) (w 0xf2401a82ef0095 0x160038055000a 0xf4015802508a1 0x2600484508023))))) (q (q (q (w 0x3602380190019 0x13403b83bb09d9 0xbb400682bd00a6 0x13cc228805709a2) (w 0x4416180170012 0x16c275802709ea 0x16c0078009800e 0x16c0198424801b)) (q (w 0xa62004c009001a 0xd9c31e83a501fe 0xf40028012801b 0x3e16180058012) (w 0x14109807b0535 0x1e00380228023 0x7ac11e82d9005d 0x5640fd84ff0092))) (q (w 0x15421d800d055e 0xc1b384510aaa 0x12e40058037049a 0xb140084003800a) (w 0xc268804300ae 0xdc00b800b042e 0x2400280070972 0x78001001e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2755658 : (runProg 5 (evenMask 217) (s2755658,get4 s2755658 0) p2755658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h16 h28 h33 h44 h52 h53 h59 h60 h64 h76 h96 h110 h112 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u48 := (R u16 (R u15 (R u12 Z784 12) 15) 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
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
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2755658 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R Z3260 u123 123) u128 128),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z459,(R u101 Z1937 101),Z4017,Z459⟩,⟨Z980,Z2346,Z980,Z980⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z2803,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z66 65),Z1752,Z3854,(R u65 Z66 65)⟩,⟨(R u15 (R u12 Z517 12) 15),(R u112 Z2046 112),Z4046,(R u15 (R u12 Z517 12) 15)⟩,⟨(R u85 Z1061 85),Z2541,(R u85 Z1061 85),(R u85 Z1061 85)⟩,⟨(R Z1390 u123 123),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z1390 u123 123),(R Z1390 u123 123)⟩⟩,⟨⟨Z141,Z1808,(R Z3944 u14 14),Z141⟩,⟨(R (R Z723 u80 80) u110 110),Z2112,Z4088,(R (R Z723 u80 80) u110 110)⟩,⟨Z1129,(R Z2644 u123 123),Z1129,Z1129⟩,⟨Z1496,(R u121 Z2940 121),Z1496,Z1496⟩⟩,⟨⟨Z292,Z1868,Z3995,Z292⟩,⟨Z922,(R Z2219 u123 123),(R (R Z4126 u43 43) u51 51),Z922⟩,⟨(R u96 Z1217 96),(R u101 (R u85 Z2742 85) 101),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1544,(R u121 Z3144 121),Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 (R u65 Z1698 65) 101),Z3322,(R u65 Z23 65)⟩,⟨Z492,(R u37 Z1961 37),Z4023,Z492⟩,⟨Z989,(R u112 Z2414 112),Z989,Z989⟩,⟨Z1328,Z2838,Z1328,Z1328⟩⟩,⟨⟨(R u65 Z70 65),Z1757,(R Z3899 u8 8),(R u65 Z70 65)⟩,⟨(R (R Z560 u76 76) u79 79),(R u112 Z2051 112),(R Z4053 u27 27),(R (R Z560 u76 76) u79 79)⟩,⟨(R u85 Z1066 85),(R (R (R Z2566 u49 49) u58 58) u178 178),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u96 Z1421 96),Z2889,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨Z179,Z1814,(R (R Z3951 u14 14) u43 43),Z179⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R Z4102 u63 63),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1157 85),Z2676,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u96 Z1527 96),(R u121 Z2944 121),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨(R Z400 u80 80),(R u101 Z1889 101),Z4001,(R Z400 u80 80)⟩,⟨Z928,(R u112 Z2250 112),(R (R Z4132 u43 43) u63 63),Z928⟩,⟨(R u96 Z1223 96),Z2767,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u96 Z1583 96),Z3178,(R u96 Z1583 96),(R u96 Z1583 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1723,Z3521,(R u65 Z31 65)⟩,⟨Z504,(R u101 Z1995 101),(R Z4033 u63 63),Z504⟩,⟨Z1029,(R Z2434 u79 79),Z1029,Z1029⟩,⟨Z1338,Z2849,Z1338,Z1338⟩⟩,⟨⟨(R u65 Z116 65),Z1761,(R Z3905 u8 8),(R u65 Z116 65)⟩,⟨Z663,(R u112 Z2057 112),(R (R Z4058 u27 27) u51 51),Z663⟩,⟨(R u85 Z1104 85),Z2590,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R (R Z1444 u76 76) u124 124),(R Z2909 u128 128),(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩⟩,⟨⟨(R Z189 u76 76),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R Z3960 u14 14) u63 63),(R Z189 u76 76)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z2165 u110 110),(R Z4113 u63 63),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1167 85),Z2683,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1536,(R u121 Z2979 121),Z1536,Z1536⟩⟩,⟨⟨(R Z405 u80 80),(R u101 Z1895 101),Z4006,(R Z405 u80 80)⟩,⟨Z932,(R (R Z2273 u76 76) u124 124),(R Z4161 u63 63),Z932⟩,⟨Z1231,Z2792,Z1231,Z1231⟩,⟨Z1592,(R (R Z3205 u110 110) u128 128),Z1592,Z1592⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1735 u33 33),Z3665,(R u65 Z62 65)⟩,⟨(R Z509 u76 76),(R (R Z2033 u8 8) u48 48),Z4039,(R Z509 u76 76)⟩,⟨Z1039,(R (R u112 (R (R Z2485 u80 80) u110 110) 112) u128 128),Z1039,Z1039⟩,⟨Z1373,Z2855,Z1373,Z1373⟩⟩,⟨⟨(R u65 Z126 65),Z1797,(R Z3914 u8 8),(R u65 Z126 65)⟩,⟨(R (R Z719 u80 80) u110 110),(R u121 Z2100 121),(R (R Z4064 u27 27) u63 63),(R (R Z719 u80 80) u110 110)⟩,⟨(R u85 Z1109 85),Z2630,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u85 Z1487 85),(R u121 Z2932 121),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨Z284,Z1848,(R Z3985 u27 27),Z284⟩,⟨Z897,(R Z2169 u110 110),Z4119,Z897⟩,⟨Z1182,(R Z2695 u124 124),Z1182,Z1182⟩,⟨(R u96 Z1540 96),(R u121 Z3132 121),(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨(R u65 Z447 65),(R u37 Z1911 37),Z4013,(R u65 Z447 65)⟩,⟨Z967,(R u101 Z2317 101),Z967,Z967⟩,⟨(R u121 Z1274 121),Z2796,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u96 Z1643 96),(R (R Z3210 u110 110) u128 128),(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z3262 u123 123) u128 128),(R u65 Z19 65)⟩,⟨(R u12 Z475 12),(R u101 Z1938 101),(R Z4018 u27 27),(R u12 Z475 12)⟩,⟨Z982,(R u112 Z2409 112),Z982,Z982⟩,⟨(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2804,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z67 65),Z1753,Z3868,(R u65 Z67 65)⟩,⟨Z554,(R u112 Z2048 112),Z4048,Z554⟩,⟨(R u85 Z1062 85),(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R Z1391 u123 123),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨(R u12 Z161 12),Z1810,(R (R Z3945 u14 14) u27 27),(R u12 Z161 12)⟩,⟨(R u16 (R u15 Z725 15) 16),Z2117,(R Z4090 u51 51),(R u16 (R u15 Z725 15) 16)⟩,⟨(R u21 Z1130 21),(R Z2645 u123 123),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1500,(R u121 Z2941 121),Z1500,Z1500⟩⟩,⟨⟨(R Z296 u69 69),Z1869,Z3996,(R Z296 u69 69)⟩,⟨Z924,(R Z2220 u123 123),(R Z4128 u43 43),Z924⟩,⟨(R u96 Z1219 96),(R u101 (R u85 Z2746 85) 101),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1545,(R u121 Z3150 121),Z1545,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 (R u65 Z1703 65) 101),Z3327,(R u65 Z25 65)⟩,⟨Z495,(R u101 Z1985 101),(R Z4024 u43 43),Z495⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u112 Z2416 112),(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1335,Z2839,Z1335,Z1335⟩⟩,⟨⟨(R u65 Z71 65),Z1758,(R Z3900 u8 8),(R u65 Z71 65)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u112 Z2052 112),(R Z4054 u27 27),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1069 85),(R (R (R Z2567 u52 52) u58 58) u178 178),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1422,Z2892,Z1422,Z1422⟩⟩,⟨⟨Z180,Z1815,(R Z3953 u14 14),Z180⟩,⟨(R u21 (R u1 Z842 1) 21),Z2152,(R Z4104 u43 43),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1158 85),Z2677,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u96 Z1529 96),(R (R u121 Z2945 121) u123 123),(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨(R Z401 u80 80),(R u101 Z1890 101),Z4002,(R Z401 u80 80)⟩,⟨Z929,Z2251,(R Z4147 u63 63),Z929⟩,⟨(R u96 Z1225 96),Z2770,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u96 Z1584 96),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u96 Z1584 96),(R u96 Z1584 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1726,Z3525,(R u65 Z32 65)⟩,⟨Z505,(R u101 Z1996 101),(R Z4034 u27 27),Z505⟩,⟨Z1036,(R (R u112 (R Z2482 u110 110) 112) u128 128),Z1036,Z1036⟩,⟨Z1339,Z2850,Z1339,Z1339⟩⟩,⟨⟨(R u65 Z117 65),Z1762,(R Z3906 u8 8),(R u65 Z117 65)⟩,⟨(R (R Z665 u69 69) u79 79),Z2060,(R Z4060 u27 27),(R (R Z665 u69 69) u79 79)⟩,⟨(R u85 Z1106 85),Z2591,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u85 Z1475 85),(R Z2910 u128 128),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R Z191 u76 76),(R (R (R Z1844 u44 44) u52 52) u164 164),Z3982,(R Z191 u76 76)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2166 u110 110),(R Z4114 u43 43),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1168 85),Z2685,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u96 Z1537 96),(R u121 Z2980 121),(R u96 Z1537 96),(R u96 Z1537 96)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1898 101),Z4008,(R u65 Z434 65)⟩,⟨Z934,(R (R (R Z2299 u41 41) u61 61) u173 173),(R Z4164 u63 63),Z934⟩,⟨(R u121 Z1265 121),Z2793,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1597,(R Z3206 u128 128),Z1597,Z1597⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1749,Z3670,(R u65 Z63 65)⟩,⟨(R Z511 u76 76),(R (R Z2035 u8 8) u48 48),(R Z4040 u43 43),(R Z511 u76 76)⟩,⟨Z1040,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z1040,Z1040⟩,⟨Z1375,Z2856,Z1375,Z1375⟩⟩,⟨⟨(R u65 Z128 65),Z1799,(R (R Z3917 u8 8) u63 63),(R u65 Z128 65)⟩,⟨(R (R Z720 u80 80) u110 110),(R u121 Z2102 121),Z4080,(R (R Z720 u80 80) u110 110)⟩,⟨(R u85 Z1111 85),Z2639,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u85 Z1488 85),(R u121 Z2933 121),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨Z287,Z1854,(R Z3986 u27 27),Z287⟩,⟨Z898,Z2205,Z4120,Z898⟩,⟨Z1189,(R Z2697 u124 124),Z1189,Z1189⟩,⟨(R u96 Z1541 96),(R u121 Z3137 121),(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨(R u65 Z449 65),(R u101 Z1932 101),Z4014,(R u65 Z449 65)⟩,⟨Z969,(R u101 Z2320 101),Z969,Z969⟩,⟨(R u121 Z1277 121),Z2797,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u96 (R Z1653 u80 80) 96),Z3252,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z3263 u123 123),(R u65 Z21 65)⟩,⟨Z479,(R u101 Z1941 101),Z4021,Z479⟩,⟨Z983,(R u112 Z2411 112),Z983,Z983⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2832 u51 51) u53 53) u63 63),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z68 65),Z1754,(R (R Z3896 u8 8) u14 14),(R u65 Z68 65)⟩,⟨Z558,Z2049,(R Z4049 u63 63),Z558⟩,⟨(R u85 Z1064 85),(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R Z1392 u123 123),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z1392 u123 123),(R Z1392 u123 123)⟩⟩,⟨⟨Z173,Z1811,(R Z3948 u14 14),Z173⟩,⟨(R u16 (R u15 Z731 15) 16),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z4096,(R u16 (R u15 Z731 15) 16)⟩,⟨(R u21 Z1142 21),(R Z2646 u123 123),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1507,(R u121 Z2942 121),Z1507,Z1507⟩⟩,⟨⟨(R Z297 u69 69),Z1870,(R Z3997 u43 43),(R Z297 u69 69)⟩,⟨Z925,(R Z2221 u123 123),(R Z4129 u43 43),Z925⟩,⟨Z1220,Z2753,Z1220,Z1220⟩,⟨Z1546,Z3155,Z1546,Z1546⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 (R u65 Z1704 65) 101),Z3328,(R u65 Z26 65)⟩,⟨Z502,(R u101 Z1986 101),Z4026,Z502⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2420,(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1336,Z2840,Z1336,Z1336⟩⟩,⟨⟨Z87,Z1759,(R Z3901 u8 8),Z87⟩,⟨Z651,(R u112 Z2054 112),(R (R Z4055 u27 27) u43 43),Z651⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2588,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u96 Z1425 96),(R Z2906 u128 128),(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨Z183,Z1818,(R (R Z3954 u14 14) u51 51),Z183⟩,⟨(R u85 (R u65 Z862 65) 85),Z2158,Z4110,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1159 85),Z2679,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u96 Z1530 96),(R u121 Z2977 121),(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨(R Z403 u80 80),(R u101 Z1891 101),(R Z4003 u51 51),(R Z403 u80 80)⟩,⟨Z930,(R u112 Z2254 112),(R (R Z4153 u51 51) u63 63),Z930⟩,⟨(R u96 Z1226 96),Z2790,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u96 Z1586 96),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u96 Z1586 96),(R u96 Z1586 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1727,Z3635,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z506 u76 76),(R u101 Z2000 101),Z4037,(R Z506 u76 76)⟩,⟨Z1037,(R u112 (R (R Z2483 u80 80) u110 110) 112),Z1037,Z1037⟩,⟨Z1340,Z2851,Z1340,Z1340⟩⟩,⟨⟨(R u65 Z118 65),Z1765,(R Z3907 u8 8),(R u65 Z118 65)⟩,⟨(R (R Z668 u69 69) u79 79),(R u121 Z2093 121),(R Z4061 u27 27),(R (R Z668 u69 69) u79 79)⟩,⟨(R u85 Z1107 85),Z2592,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u85 Z1481 85),(R Z2911 u128 128),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R Z192 u76 76),Z1845,Z3983,(R Z192 u76 76)⟩,⟨Z883,Z2167,Z4116,Z883⟩,⟨(R u85 Z1170 85),Z2686,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u96 Z1538 96),(R u121 Z2981 121),(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨(R u65 Z441 65),(R u101 (R Z1904 u69 69) 101),Z4009,(R u65 Z441 65)⟩,⟨Z936,(R u101 Z2313 101),(R Z4167 u63 63),Z936⟩,⟨(R u121 Z1268 121),Z2794,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u96 Z1633 96),(R (R Z3207 u110 110) u128 128),(R u96 Z1633 96),(R u96 Z1633 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1750,Z3690,(R u65 Z64 65)⟩,⟨Z512,(R u112 Z2042 112),Z4042,Z512⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R (R u112 (R (R Z2487 u80 80) u110 110) 112) u128 128),(R (R u21 (R Z1059 u5 5) 21) u53 53),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩,⟨Z1384,Z2858,Z1384,Z1384⟩⟩,⟨⟨(R u65 Z129 65),Z1800,(R Z3941 u14 14),(R u65 Z129 65)⟩,⟨(R (R Z721 u80 80) u110 110),(R u121 Z2106 121),Z4082,(R (R Z721 u80 80) u110 110)⟩,⟨(R u85 Z1112 85),(R Z2641 u123 123),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u85 Z1490 85),(R u121 Z2934 121),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨Z288,Z1865,Z3992,Z288⟩,⟨Z920,Z2214,(R Z4123 u63 63),Z920⟩,⟨(R u96 Z1213 96),(R Z2699 u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u96 Z1542 96),(R u121 Z3138 121),(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩,⟨⟨(R u65 Z450 65),(R u101 Z1934 101),(R Z4015 u63 63),(R u65 Z450 65)⟩,⟨Z971,(R Z2325 u110 110),Z971,Z971⟩,⟨Z1288,Z2798,Z1288,Z1288⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z3258 u123 123) u128 128),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u101 (R u65 Z1692 65) 101),Z3321,(R u65 Z22 65)⟩,⟨Z491,(R u37 Z1959 37),Z4022,Z491⟩,⟨Z985,(R u112 Z2413 112),Z985,Z985⟩,⟨Z1325,Z2837,Z1325,Z1325⟩⟩,⟨⟨(R u65 Z69 65),Z1755,(R Z3898 u8 8),(R u65 Z69 65)⟩,⟨(R (R Z559 u76 76) u79 79),Z2050,(R Z4052 u27 27),(R (R Z559 u76 76) u79 79)⟩,⟨(R u85 Z1065 85),(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),(R u85 Z1065 85),(R u85 Z1065 85)⟩,⟨(R Z1393 u123 123),Z2888,(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨Z177,Z1813,(R Z3950 u14 14),Z177⟩,⟨Z830,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z4100,Z830⟩,⟨(R u85 Z1156 85),Z2674,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1518,(R u121 Z2943 121),Z1518,Z1518⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3998 u43 43),(R (R Z352 u69 69) u79 79)⟩,⟨Z927,(R Z2222 u123 123),(R Z4131 u43 43),Z927⟩,⟨(R u96 Z1222 96),Z2764,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u96 Z1580 96),Z3158,(R u96 Z1580 96),(R u96 Z1580 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1712,Z3501,(R u65 Z27 65)⟩,⟨Z503,(R u101 Z1987 101),Z4030,Z503⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2425,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1337,Z2841,Z1337,Z1337⟩⟩,⟨⟨(R u65 Z115 65),Z1760,(R (R Z3902 u8 8) u27 27),(R u65 Z115 65)⟩,⟨Z654,(R u112 Z2055 112),(R Z4057 u27 27),Z654⟩,⟨(R u85 Z1103 85),Z2589,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u96 Z1431 96),(R Z2907 u128 128),(R u96 Z1431 96),(R u96 Z1431 96)⟩⟩,⟨⟨Z186,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z3957 u14 14),Z186⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2164 u110 110),Z4112,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1166 85),Z2680,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1533,(R u121 Z2978 121),Z1533,Z1533⟩⟩,⟨⟨(R Z404 u80 80),(R u101 Z1894 101),(R Z4004 u51 51),(R Z404 u80 80)⟩,⟨Z931,(R u112 Z2260 112),Z4155,Z931⟩,⟨(R u96 Z1228 96),Z2791,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u96 Z1588 96),Z3193,(R u96 Z1588 96),(R u96 Z1588 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1729,Z3663,(R u1 Z38 1)⟩,⟨(R Z508 u76 76),Z2017,Z4038,(R Z508 u76 76)⟩,⟨Z1038,(R (R u112 (R (R Z2484 u80 80) u110 110) 112) u128 128),Z1038,Z1038⟩,⟨Z1372,Z2853,Z1372,Z1372⟩⟩,⟨⟨(R u65 Z125 65),Z1796,(R (R Z3908 u8 8) u43 43),(R u65 Z125 65)⟩,⟨(R (R Z670 u69 69) u79 79),(R u121 Z2096 121),(R Z4063 u27 27),(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1108 85),Z2593,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u85 Z1482 85),(R u121 Z2931 121),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R Z193 u76 76),Z1846,Z3984,(R Z193 u76 76)⟩,⟨Z894,(R Z2168 u110 110),(R Z4117 u51 51),Z894⟩,⟨(R u85 Z1171 85),Z2692,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u96 Z1539 96),(R u121 Z2982 121),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨(R u65 Z443 65),(R u37 Z1907 37),Z4010,(R u65 Z443 65)⟩,⟨(R (R Z962 u27 27) u51 51),(R u101 Z2316 101),(R (R Z962 u27 27) u51 51),(R (R Z962 u27 27) u51 51)⟩,⟨(R u121 Z1271 121),Z2795,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u96 Z1634 96),(R (R Z3208 u110 110) u128 128),(R u96 Z1634 96),(R u96 Z1634 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1751,Z3825,(R u65 Z65 65)⟩,⟨(R u15 (R u12 Z513 12) 15),(R u112 Z2045 112),(R Z4043 u51 51),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u85 Z1060 85),(R u121 Z2516 121),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z1389 u123 123),Z2859,(R Z1389 u123 123),(R Z1389 u123 123)⟩⟩,⟨⟨(R u65 Z130 65),Z1801,(R Z3942 u14 14),(R u65 Z130 65)⟩,⟨(R Z722 u110 110),(R u121 Z2109 121),(R Z4084 u43 43),(R Z722 u110 110)⟩,⟨Z1128,(R Z2642 u123 123),Z1128,Z1128⟩,⟨(R u85 Z1493 85),(R u121 Z2939 121),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨Z291,Z1866,Z3994,Z291⟩,⟨Z921,(R Z2217 u123 123),(R Z4125 u43 43),Z921⟩,⟨(R u96 Z1216 96),(R u101 (R u85 Z2736 85) 101),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1543,(R u121 Z3143 121),Z1543,Z1543⟩⟩,⟨⟨Z455,(R u101 Z1935 101),(R Z4016 u63 63),Z455⟩,⟨Z972,Z2335,Z972,Z972⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z2802,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R Z3259 u123 123) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2755658 ok2755658)
