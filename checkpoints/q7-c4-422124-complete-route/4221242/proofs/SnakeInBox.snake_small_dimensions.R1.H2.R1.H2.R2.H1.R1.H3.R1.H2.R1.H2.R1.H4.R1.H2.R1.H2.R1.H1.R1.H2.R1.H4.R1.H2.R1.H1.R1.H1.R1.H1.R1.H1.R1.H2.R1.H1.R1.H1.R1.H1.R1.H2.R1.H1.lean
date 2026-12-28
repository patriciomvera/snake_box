import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2733713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375461) (lf 57349) (lf 57349)) (lf 999887088878043286) (lf 11732417495893935505438) (lf 107598678076773038304280644)) (node (node (lf 15944059559941) (lf 100065759117336) (lf 15944059559941) (lf 15944059559941)) (lf 94569074278532) (lf 1794253) (lf 8855513644349823500462)) (node (node (lf 86321931657349) (lf 15436374118) (lf 86321931657349) (lf 86321931657349)) (lf 7449600047) (lf 14295916691) (lf 16779165918)) (node (node (lf 88520954929289) (lf 16912449603) (lf 88520954929289) (lf 88520954929289)) (lf 101167352037526) (lf 139103322218715) (lf 3162411))) (node (node (node (lf 1409359877) (lf 3211631) (lf 1409359877) (lf 1409359877)) (lf 35736342732825) (lf 565315) (lf 1071984270166999238)) (node (node (lf 96217938927759) (lf 10940022812) (lf 96217938927759) (lf 96217938927759)) (lf 3288653861) (lf 15906513101) (lf 1007715)) (node (node (lf 17044108140551) (lf 123157382692916) (lf 17044108140551) (lf 17044108140551)) (lf 132503030849681) (lf 1540278906820018198) (lf 3252619)) (node (node (lf 17044376608787) (lf 16107880534) (lf 17044376608787) (lf 17044376608787)) (lf 1116998273120764056) (lf 8265136760400524181660) (lf 3359031))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1543577607) (lf 1543577607)) (lf 123705863954577) (lf 1630279) (lf 136905372803303)) (node (node (lf 7674638247921714299016) (lf 98966650126366) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1925293) (lf 7449862223) (lf 8389566565)) (node (node (lf 100615582834835) (lf 15772074038) (lf 100615582834835) (lf 100615582834835)) (lf 12550840499) (lf 119311441764505) (lf 3522833)) (node (node (lf 981886983952621714) (lf 15435915366) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311901) (lf 123710025162911) (lf 3342663))) (node (node (node (lf 1140924423) (lf 105562780467216) (lf 1140924423) (lf 1140924423)) (lf 319523) (lf 4765294601) (lf 139104396091565)) (node (node (lf 1220629) (lf 12214255651) (lf 1220629) (lf 1220629)) (lf 11879686285) (lf 6510223377) (lf 16980598971)) (node (node (lf 7895918115861830975622) (lf 1736771) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846777897163571364) (lf 104576584825608357357961242) (lf 3293467)) (node (lf 8117414155484147122316) (lf 139101174472861) (lf 6510321697) (lf 3473751)))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 1106053) (lf 1106053)) (lf 1318945) (lf 4362592305) (lf 1892455)) (node (node (lf 86321394720901) (lf 14228324376) (lf 86321394720901) (lf 86321394720901)) (lf 6912598055) (lf 1794243) (lf 132507192074417)) (node (node (lf 117108257235077) (lf 1966115) (lf 117108257235077) (lf 117108257235077)) (lf 16040452263) (lf 121510599237829) (lf 16779165918)) (node (node (lf 119309428007063) (lf 1736804) (lf 119309428007063) (lf 119309428007063)) (lf 136901614297269) (lf 139103053766813) (lf 3326251))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (lf 53330676293661) (lf 1614019) (lf 1071983720075411622)) (node (node (lf 113810124955783) (lf 10469531676) (lf 113810124955783) (lf 113810124955783)) (lf 1333122667527847972) (lf 13758931085) (lf 679987)) (node (node (lf 47830433718279) (lf 16107601972) (lf 47830433718279) (lf 47830433718279)) (lf 132504104607889) (lf 122610110881943) (lf 3326211)) (node (node (lf 10404369013426501156891) (lf 126458870415456) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12685107379) (lf 53332690034719) (lf 3522871))) (node (node (node (lf 4765048839) (lf 3441021) (lf 4765048839) (lf 4765048839)) (lf 123705863938201) (lf 5839052807) (lf 893035)) (node (node (lf 1543675923) (lf 13087522846) (lf 1543675923) (lf 1543675923)) (lf 1053944579064430754) (lf 14027448463) (lf 206716307144808)) (node (node (lf 118208171548823) (lf 12885450816) (lf 118208171548823) (lf 118208171548823)) (lf 6863008549520194945170) (lf 136904298930389) (lf 3277077)) (node (node (lf 85837127663781805736230924) (lf 138553901154406) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570745373) (lf 14967070935) (lf 3457353))) (node (node (node (lf 1677795333) (lf 117657408552976) (lf 1677795333) (lf 1677795333)) (lf 1368227) (lf 1477237857080344584) (lf 1135037413930401964)) (node (node (lf 15944596496389) (lf 1597475) (lf 15944596496389) (lf 15944596496389)) (lf 15906218149) (lf 132505178595473) (lf 68727732019261)) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 14967070875) (lf 3359007)) (node (lf 52228882882575) (lf 139100905906333) (lf 123710025179297) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (lf 53328528793629) (lf 106115557171361) (lf 13208364209916567371814)) (node (node (lf 112710479093893) (lf 126454038577176) (lf 112710479093893) (lf 112710479093893)) (lf 56628540203047) (lf 7315529805) (lf 1085498367919587536)) (node (node (lf 117110136348821) (lf 16912449571) (lf 117110136348821) (lf 117110136348821)) (lf 4362477615) (lf 972894631594852500) (lf 8120967233)) (node (node (lf 119309428072601) (lf 1966292) (lf 119309428072601) (lf 119309428072601)) (lf 106115288703129) (lf 139103322218701) (lf 3244337))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 53330676293649) (lf 1613893) (lf 7047274597)) (node (node (lf 927837191354310790) (lf 123155772080156) (lf 927837191354310790) (lf 927837191354310790)) (lf 483373) (lf 8707854109071898083468) (lf 2056371)) (node (node (lf 47832446984211) (lf 12214362166) (lf 47832446984211) (lf 47832446984211)) (lf 1080969475564863632) (lf 122609976533143) (lf 3547567)) (node (node (lf 120407194837147) (lf 136354475212896) (lf 120407194837147) (lf 120407194837147)) (lf 1126003273486450842) (lf 52232909938719) (lf 3375425))) (node (node (node (lf 13355786375) (lf 3342721) (lf 13355786375) (lf 13355786375)) (lf 106113677861009) (lf 127008023109831) (lf 1958123)) (node (node (lf 10134659219) (lf 10604019742) (lf 10134659219) (lf 10134659219)) (lf 3288702989) (lf 16040845519) (lf 16711876792)) (node (node (lf 100615985488019) (lf 123158187999296) (lf 100615985488019) (lf 100615985488019)) (lf 11363716799950764785684) (lf 1008925627905638552) (lf 3375385)) (node (node (lf 121506572230797) (lf 16644923512) (lf 121506572230797) (lf 121506572230797)) (lf 103916399665309) (lf 122609976598687) (lf 3195211))) (node (node (node (lf 1677860873) (lf 16107307024) (lf 1677860873) (lf 1677860873)) (lf 3557138469) (lf 745549) (lf 132507192058063)) (node (node (lf 10182728842672787832836) (lf 1736867) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8707709976289488437388) (lf 132506252353681) (lf 114852565098911132447113276)) (node (node (lf 10330320810210796666888) (lf 15435874371) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1396149973036711958) (lf 1810525) (lf 3227943)) (node (lf 86441664369572614550765582) (lf 9298010295745849426076) (lf 8302034753247350751392) (lf 3277151)))) (node (node (node (node (lf 1597587) (lf 3195245) (lf 1597587) (lf 1597587)) (lf 35736342749201) (lf 106115490054304) (lf 131407277777095)) (node (node (lf 918828892453707908) (lf 136349643374616) (lf 918828892453707908) (lf 918828892453707908)) (lf 127005875364007) (lf 7315628109) (lf 1085497268139327664)) (node (node (lf 1237015) (lf 12080144436) (lf 1237015) (lf 1237015)) (lf 4362477585) (lf 52232641470535) (lf 3162371)) (node (node (lf 7969822186296669536392) (lf 14362116182) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 864792845495992472) (lf 121510330736797) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (lf 88521357598865) (lf 11953940561512599404548) (lf 8121032805)) (node (node (lf 114910844559501) (lf 136349911810076) (lf 114910844559501) (lf 114910844559501)) (lf 483363) (lf 7449747535) (lf 137454121795762)) (node (node (lf 47832446984199) (lf 123157516910646) (lf 47832446984199) (lf 47832446984199)) (lf 3557187603) (lf 999917878962077846) (lf 3211535)) (node (node (lf 837756402579759250) (lf 1925220) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860085) (lf 15101321435) (lf 3178821))) (node (node (node (lf 11208417415) (lf 9663963152) (lf 11208417415) (lf 11208417415)) (lf 7084274890716363292816) (lf 963883583311200390) (lf 68726792429645)) (node (node (lf 14161207443) (lf 136350046027806) (lf 14161207443) (lf 14161207443)) (lf 7315234829) (lf 1712209) (lf 8389615707)) (node (node (lf 118208171532423) (lf 15772155968) (lf 118208171532423) (lf 118208171532423)) (lf 101716973740181) (lf 1794139) (lf 3490073)) (node (node (lf 6936696433977169445004) (lf 16913399932) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557138589) (lf 1843297) (lf 3178833))) (node (node (node (lf 84122371432581) (lf 86871619387416) (lf 84122371432581) (lf 84122371432581)) (lf 6778298373) (lf 876635) (lf 16040911055)) (node (node (lf 117108257235091) (lf 15033720928) (lf 117108257235091) (lf 117108257235091)) (lf 3288719375) (lf 6107619411) (lf 139105000063164)) (node (node (lf 1261025489527685128) (lf 1966147) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101717107859607) (lf 68725987057741) (lf 3424553)) (node (lf 87421577519247) (lf 35738356211743) (lf 1013430876934635680) (lf 3473761))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 286725) (lf 286725)) (lf 999887088878043278) (lf 1581121) (lf 107598678076773038304280612)) (node (node (lf 24740957921293) (lf 105563317338136) (lf 24740957921293) (lf 24740957921293)) (lf 98967120789636) (lf 1695939) (lf 132507192107241)) (node (node (lf 99516339658901) (lf 1925155) (lf 99516339658901) (lf 99516339658901)) (lf 11879702695) (lf 14698602707) (lf 2048238)) (node (node (lf 101715631349911) (lf 16913031292) (lf 101715631349911) (lf 101715631349911)) (lf 100617260679318) (lf 123709890977949) (lf 3244331))) (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (lf 53328528777241) (lf 581699) (lf 1071984270166999206)) (node (node (lf 113810124972175) (lf 98966515908636) (lf 113810124972175) (lf 113810124972175)) (lf 2617548809) (lf 14027432077) (lf 1007699)) (node (node (lf 30238650343447) (lf 12080414772) (lf 30238650343447) (lf 30238650343447)) (lf 106114751766673) (lf 1540282755446259734) (lf 3260675)) (node (node (lf 32437673631771) (lf 136353804124246) (lf 32437673631771) (lf 32437673631771)) (lf 1531963) (lf 9298167940976811278492) (lf 3408183))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (lf 123708011454623) (lf 5839118407) (lf 16108036326)) (node (node (lf 7674638256168252850316) (lf 100066161770526) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1433763) (lf 14027448519) (lf 8389566517)) (node (node (lf 118207768879251) (lf 16107618358) (lf 118207768879251) (lf 118207768879251)) (lf 12148170899) (lf 136904298930391) (lf 3358995)) (node (node (lf 1286173) (lf 15772467302) (lf 1286173) (lf 1286173)) (lf 33538661785629) (lf 15101321423) (lf 3375433))) (node (node (node (lf 1677795335) (lf 9664225296) (lf 1677795335) (lf 1677795335)) (lf 417827) (lf 5436383241) (lf 132507057627309)) (node (node (lf 15944596496403) (lf 12215148598) (lf 15944596496403) (lf 15944596496403)) (lf 15906250925) (lf 12396644407632502292496) (lf 2056411)) (node (node (lf 7896026205551489900690) (lf 1736899) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 846777897163571348) (lf 14967087323) (lf 3391773)) (node (lf 8117414157133615890572) (lf 103915996946589) (lf 12986944728738600452128) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (lf 18144022470681) (lf 4362477601) (lf 61029808365607)) (node (node (lf 95118293082253) (lf 117657945423896) (lf 95118293082253) (lf 95118293082253)) (lf 3691307015) (lf 1053962173398220994) (lf 132507191877809)) (node (node (lf 117110136316053) (lf 1966243) (lf 117110136316053) (lf 117110136316053)) (lf 16040452239) (lf 121510599237781) (lf 8389599329)) (node (node (lf 101715631349909) (lf 15436775526) (lf 101715631349909) (lf 101715631349909)) (lf 106115288719513) (lf 123709890928845) (lf 3391789))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (lf 35736342700049) (lf 1630403) (lf 1908841)) (node (node (lf 113811198828687) (lf 13087506460) (lf 113811198828687) (lf 113811198828687)) (lf 1333122666856742920) (lf 15906611405) (lf 13651140117477859147826)) (node (node (lf 47832447000599) (lf 136351522422836) (lf 47832447000599) (lf 47832447000599)) (lf 1080969475564880044) (lf 119311441649815) (lf 3350935)) (node (node (lf 10404369013426501148690) (lf 15033262176) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12685107355) (lf 53332690001999) (lf 3162431))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (lf 106113677893777) (lf 6912794631) (lf 909419)) (node (node (lf 1812111379) (lf 14228373534) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 14966972615) (lf 136904835801273)) (node (node (lf 100615582834823) (lf 13087801408) (lf 100615582834823) (lf 100615582834823)) (lf 1482805) (lf 123709622493337) (lf 3211543)) (node (node (lf 88521223397525) (lf 1966187) (lf 88521223397525) (lf 88521223397525)) (lf 106115557187765) (lf 122610245099679) (lf 3490121))) (node (node (node (lf 1677795333) (lf 123154966773776) (lf 1677795333) (lf 1677795333)) (lf 1466531) (lf 1477237857751449608) (lf 1957999)) (node (node (lf 29139004497941) (lf 1335363) (lf 29139004497941) (lf 29139004497941)) (lf 12684992653) (lf 132506252353741) (lf 8389501021)) (node (node (lf 18143619768341) (lf 15033983072) (lf 18143619768341) (lf 18143619768341)) (lf 1499191) (lf 14698569883) (lf 3522847)) (node (lf 86441664234464075638292494) (lf 7084401006900703232156) (lf 123710025113761) (lf 3162463)))) (node (node (node (node (lf 1335431) (lf 3506535) (lf 1335431) (lf 1335431)) (lf 18144022437905) (lf 106115557105825) (lf 108202919607636519910162470)) (node (node (lf 112711552835717) (lf 10201423896) (lf 112711552835717) (lf 112711552835717)) (lf 56628540137479) (lf 6241755205) (lf 1085498367919587504)) (node (node (lf 117110136283269) (lf 16912769148) (lf 117110136283269) (lf 117110136283269)) (lf 3288719377) (lf 990909030104334484) (lf 211114555015232)) (node (node (lf 6789122479188201341064) (lf 16644735096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184565) (lf 123709890863261) (lf 3260721))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (lf 88521357631633) (lf 6778626117) (lf 8121032807)) (node (node (lf 1187857) (lf 10469802012) (lf 1187857) (lf 1187857)) (lf 876589) (lf 1695823) (lf 1859795)) (node (node (lf 30238650327047) (lf 13087719478) (lf 30238650327047) (lf 30238650327047)) (lf 1466419) (lf 999917878962176198) (lf 3383707)) (node (node (lf 102814874558611) (lf 138553498501216) (lf 102814874558611) (lf 102814874558611)) (lf 1548349) (lf 52232641437727) (lf 3408193))) (node (node (node (lf 10134610055) (lf 83572547584016) (lf 10134610055) (lf 10134610055)) (lf 123705863905425) (lf 118211393151111) (lf 1925347)) (node (node (lf 10403094675) (lf 126454441230366) (lf 10403094675) (lf 10403094675)) (lf 7315267629) (lf 14966972559) (lf 136904768684216)) (node (node (lf 118208171532435) (lf 12885721152) (lf 118208171532435) (lf 118208171532435)) (lf 11363716796102272647188) (lf 1117012018962530456) (lf 3408153)) (node (node (lf 121508719730843) (lf 16912449643) (lf 121508719730843) (lf 121508719730843)) (lf 139100906021045) (lf 14967038111) (lf 3244363))) (node (node (node (lf 139273) (lf 136349106503696) (lf 139273) (lf 139273)) (lf 6778363941) (lf 647235) (lf 132507192058031)) (node (node (lf 10182836931262867980292) (lf 14362001443) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1433647) (lf 1008921229322190992) (lf 139105067180221)) (node (node (lf 10330320810210796666888) (lf 15436636262) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1396146124410372118) (lf 68725987057755) (lf 3309863)) (node (lf 122606352326811) (lf 35738356244535) (lf 1013431976714764448) (lf 3318163)))) (node (node (node (node (lf 873787397950718084) (lf 3244397) (lf 873787397950718084) (lf 873787397950718084)) (lf 53328528793617) (lf 106115489988768) (lf 131407277777063)) (node (node (lf 9961593105863934074886) (lf 138548666662936) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 127005875298439) (lf 7315496973) (lf 958563)) (node (node (lf 17044108140563) (lf 13087703092) (lf 17044108140563) (lf 17044108140563)) (lf 11215908654132681342992) (lf 52232641372183) (lf 3187075)) (node (node (lf 7969822190145161576584) (lf 126458199326806) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1116998273120780468) (lf 139103053717661) (lf 3473717))) (node (node (node (lf 13221666949) (lf 3473785) (lf 13221666949) (lf 13221666949)) (lf 106113677910169) (lf 117111747289221) (lf 8121032805)) (node (node (lf 97317584773257) (lf 138548935098396) (lf 97317584773257) (lf 97317584773257)) (lf 10994736881380318609442) (lf 5436465167) (lf 8389599349)) (node (node (lf 84023517438318590189256710) (lf 12214632502) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959873587) (lf 999917328870719638) (lf 3260687)) (node (node (lf 981871590655615122) (lf 1966180) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738221977645) (lf 123710025195679) (lf 3227973))) (node (node (node (lf 13355901063) (lf 10939924496) (lf 13355901063) (lf 13355901063)) (lf 8264866511433774596240) (lf 1035941177349128326) (lf 68726792429613)) (node (node (lf 12013756563) (lf 138549069316126) (lf 12013756563) (lf 12013756563)) (lf 90673421238059478307602444) (lf 6510223439) (lf 8389615675)) (node (node (lf 118209782210711) (lf 16107700288) (lf 118209782210711) (lf 118209782210711)) (lf 103915996995749) (lf 6376087635) (lf 3522841)) (node (node (lf 8117288054694580748428) (lf 138555109113976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472885) (lf 6510338129) (lf 3293521))) (node (node (node (lf 79174032212100) (lf 10200834072) (lf 79174032212100) (lf 79174032212100)) (lf 55528894341157) (lf 12175328519692063703106) (lf 16040911023)) (node (node (lf 99516339626131) (lf 819235) (lf 99516339626131) (lf 99516339626131)) (lf 7449485359) (lf 5839151123) (lf 139104999932092)) (node (node (lf 1261025489527668744) (lf 1966275) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 101167352135846) (lf 53332555702301) (lf 3457321)) (node (lf 122606218076311) (lf 35738356146207) (lf 1859683) (lf 3490145))))) (node (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (lf 999887088878010510) (lf 35738356260913) (lf 107598678058756990325784612)) (node (node (lf 42333143965709) (lf 10201096216) (lf 42333143965709) (lf 42333143965709)) (lf 1368103) (lf 1794255) (lf 132507192107185)) (node (node (lf 117108525703317) (lf 1335403) (lf 117108525703317) (lf 117108525703317)) (lf 16040468655) (lf 14430134419) (lf 2048222)) (node (node (lf 119307817394327) (lf 14363033686) (lf 119307817394327) (lf 119307817394327)) (lf 106115288719541) (lf 139103053766869) (lf 3260715))) (node (node (node (lf 1409392645) (lf 3260783) (lf 1409392645) (lf 1409392645)) (lf 35736342732817) (lf 680003) (lf 1044962122311188646)) (node (node (lf 113811198713999) (lf 100066027552796) (lf 113811198713999) (lf 113811198713999)) (lf 3288653833) (lf 14832738501) (lf 811091)) (node (node (lf 47830836387863) (lf 126455917625396) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607917) (lf 12617996332616565440534) (lf 3285391)) (node (node (lf 50029859676187) (lf 138552827412566) (lf 50029859676187) (lf 50029859676187)) (lf 4228358203) (lf 1826911) (lf 3473719))) (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (lf 88521223381137) (lf 6912860231) (lf 16644907238)) (node (node (lf 7674638256168252850312) (lf 105563719991326) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1532079) (lf 14966989007) (lf 7852564533)) (node (node (lf 87421443301511) (lf 136351656640566) (lf 87421443301511) (lf 87421443301511)) (lf 12550856883) (lf 123709622509721) (lf 3178773)) (node (node (lf 85837127663781805736280084) (lf 16108011622) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810925) (lf 123710025097375) (lf 3408201))) (node (node (node (lf 1677795335) (lf 13087408144) (lf 1677795335) (lf 1677795335)) (lf 811043) (lf 1477237857751449668) (lf 1135039063399416012)) (node (node (lf 29138736029715) (lf 12885426211) (lf 29138736029715) (lf 29138736029715)) (lf 12684992677) (lf 132506252353743) (lf 2056379)) (node (node (lf 7896026202252887867526) (lf 14362001475) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 828761849185206420) (lf 16846135515) (lf 3490077)) (node (lf 1302559) (lf 139100905971885) (lf 123710025212121) (lf 3539287)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (lf 18144022470673) (lf 11806208975238779502624) (lf 61029808136231)) (node (node (lf 112710479126669) (lf 123155503644696) (lf 112710479126669) (lf 112710479126669)) (lf 6912663591) (lf 1679437) (lf 132507057856721)) (node (node (lf 99516339626117) (lf 16643981347) (lf 99516339626117) (lf 99516339626117)) (lf 1071953480082833550) (lf 990910679573217476) (lf 8389599297)) (node (node (lf 119307817394325) (lf 1736811) (lf 119307817394325) (lf 119307817394325)) (lf 136902151184567) (lf 139103322218709) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (lf 53328528744465) (lf 1728707) (lf 66527500755045)) (node (node (lf 927828394321764486) (lf 14228357148) (lf 927828394321764486) (lf 927828394321764486)) (lf 1333122667527847944) (lf 14832738445) (lf 2056419)) (node (node (lf 30238650327059) (lf 138550545711156) (lf 30238650327059) (lf 30238650327059)) (lf 1080961229026328720) (lf 122609976631447) (lf 3482023)) (node (node (lf 87421711769747) (lf 15772418144) (lf 87421711769747) (lf 87421711769747)) (lf 12550824091) (lf 53332690001951) (lf 3277119))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (lf 123705863938193) (lf 56630687883271) (lf 876643)) (node (node (lf 5570207763) (lf 117658348077086) (lf 5570207763) (lf 5570207763)) (lf 3288703013) (lf 16040714439) (lf 16712007896)) (node (node (lf 118207768879239) (lf 14228652096) (lf 118207768879239) (lf 118207768879239)) (lf 11363464594523139899412) (lf 136903762026649) (lf 3227927)) (node (node (lf 103914654638235) (lf 1966315) (lf 103914654638235) (lf 103914654638235)) (lf 106115557187741) (lf 14967070879) (lf 3539273))) (node (node (node (lf 73733) (lf 9664495632) (lf 73733) (lf 73733)) (lf 1859747) (lf 1477237857751433224) (lf 1648378493627121710)) (node (node (lf 29138736029701) (lf 1597603) (lf 29138736029701) (lf 29138736029701)) (lf 15906349229) (lf 123709085556881) (lf 8389500989)) (node (node (lf 13745439023113) (lf 819267) (lf 13745439023113) (lf 13745439023113)) (lf 34638307581975) (lf 16846119067) (lf 3162407)) (node (lf 86441664369572614550798358) (lf 9298023808194401697964) (lf 123709890961569) (lf 3211615)))) (node (node (node (node (lf 1597575) (lf 3539303) (lf 1597575) (lf 1597575)) (lf 35736342749209) (lf 869298094524989600) (lf 13208337187768711561254)) (node (node (lf 112711552966797) (lf 15771828248) (lf 112711552966797) (lf 112711552966797)) (lf 88859811120685952352403462) (lf 7315497029) (lf 1085498367919390896)) (node (node (lf 6641530511650192507012) (lf 100067638165556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362477613) (lf 990910679573102740) (lf 1729450434685042752)) (node (node (lf 7969714099905612644488) (lf 16913170556) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280857) (lf 139103322218653) (lf 3326257))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (lf 106113677910173) (lf 6778560517) (lf 8121032807)) (node (node (lf 82209907356971112272592904) (lf 126454307012636) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 385059) (lf 5436465223) (lf 1859763)) (node (node (lf 47830836371463) (lf 14228570166) (lf 47830836371463) (lf 47830836371463)) (lf 3691421747) (lf 999917878962176150) (lf 3178765)) (node (node (lf 120409073885339) (lf 15435874404) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026805) (lf 12913148743045081579550) (lf 3440961))) (node (node (node (lf 11208351879) (lf 85771570872336) (lf 11208351879) (lf 11208351879)) (lf 123708011454617) (lf 127007486173319) (lf 2056427)) (node (node (lf 12013707411) (lf 10604077086) (lf 12013707411) (lf 12013707411)) (lf 4094009381) (lf 16040714383) (lf 136904768684216)) (node (node (lf 118209782145171) (lf 126456722931776) (lf 118209782145171) (lf 118209782145171)) (lf 93091568025196665124454420) (lf 1117015867454570648) (lf 3424537)) (node (node (lf 88521223348365) (lf 16913358972) (lf 88521223348365) (lf 88521223348365)) (lf 139100906021021) (lf 14966972575) (lf 3293515))) (node (node (node (lf 204809) (lf 138548129792016) (lf 204809) (lf 204809)) (lf 3557072901) (lf 876623) (lf 16175194319)) (node (node (lf 86321931657363) (lf 14362632278) (lf 86321931657363) (lf 86321931657363)) (lf 3288719399) (lf 1080978823360118928) (lf 139105067049149)) (node (node (lf 1261025489527685140) (lf 1925187) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1396149973036613654) (lf 53332555816989) (lf 3375401)) (node (lf 122606352326807) (lf 35738356244511) (lf 1013431976714698912) (lf 3375457)))) (node (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (lf 53330676293663) (lf 106115221553312) (lf 128108608413863)) (node (node (lf 9961593105864873598982) (lf 86871887822876) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1035923583015338118) (lf 14027432133) (lf 958547)) (node (node (lf 30238247673875) (lf 14228553780) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783057) (lf 1540282755446358086) (lf 3195139)) (node (node (lf 7969822190145161560200) (lf 14362173526) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1116994424628740248) (lf 139103053652125) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (lf 123705863954585) (lf 112163408068740) (lf 860261)) (node (node (lf 6493974569610265067656) (lf 10603487262) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1433773) (lf 6375989319) (lf 8121131109)) (node (node (lf 84023517546408279781031942) (lf 126456051843126) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405331) (lf 123709622509781) (lf 3326223)) (node (node (lf 981886983952629915) (lf 16643981412) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738221977629) (lf 123710025162959) (lf 3342661))) (node (node (node (lf 13356032135) (lf 98965710602256) (lf 13356032135) (lf 13356032135)) (lf 1335331) (lf 1035945575395639430) (lf 13429788191944845393964)) (node (node (lf 14161240211) (lf 12080021539) (lf 14161240211) (lf 14161240211)) (lf 11879686309) (lf 5436465169) (lf 2072827)) (node (node (lf 118209782145159) (lf 136352327729216) (lf 118209782145159) (lf 118209782145159)) (lf 103916265447573) (lf 6376087579) (lf 3244315)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 6510338081) (lf 3359063))) (node (node (node (lf 83572078723204) (lf 10939990040) (lf 83572078723204) (lf 83572078723204)) (lf 55528894275589) (lf 1695949) (lf 131407143362735)) (node (node (lf 117108525670547) (lf 1335396) (lf 117108525670547) (lf 117108525670547)) (lf 4228243495) (lf 14430150867) (lf 139104060407996)) (node (node (lf 88520954929301) (lf 16643981379) (lf 88520954929301) (lf 88520954929301)) (lf 101167352135830) (lf 68725987057693) (lf 3506473)) (node (lf 720663361889681550) (lf 34638576148511) (lf 6913040483) (lf 3514795))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457381) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 999886538786652302) (lf 4362592317) (lf 107598678076773038304034852)) (node (node (lf 9887797121270329483268) (lf 13087473688) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3691372583) (lf 1925327) (lf 132507192074449)) (node (node (lf 99516071190661) (lf 1925283) (lf 99516071190661) (lf 99516071190661)) (lf 11745419407) (lf 121510599237843) (lf 1949918)) (node (node (lf 119307280507017) (lf 15034122336) (lf 119307280507017) (lf 119307280507017)) (lf 101717107974297) (lf 121510733455517) (lf 3309867))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (lf 53328528777233) (lf 811075) (lf 1071984270166769830)) (node (node (lf 96217938911367) (lf 105563585773596) (lf 96217938911367) (lf 96217938911367)) (lf 3288637449) (lf 15906480325) (lf 811059)) (node (node (lf 30238247673863) (lf 12080472116) (lf 30238247673863) (lf 30238247673863)) (lf 132503030833297) (lf 122610110881991) (lf 3293443)) (node (node (lf 50031738740763) (lf 15033204832) (lf 50031738740763) (lf 50031738740763)) (lf 8254873627) (lf 53332690034775) (lf 3506487))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (lf 106113677893785) (lf 6912925767) (lf 16644964585)) (node (node (lf 7674638256168252833928) (lf 10603749406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1532067) (lf 16040730831) (lf 2039929)) (node (node (lf 100615985504407) (lf 138550679928886) (lf 100615985504407) (lf 100615985504407)) (lf 12282388627) (lf 136903762043033) (lf 3227925)) (node (node (lf 85837127663781805736280076) (lf 136354877866086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723570810909) (lf 15101321375) (lf 3424585))) (node (node (node (lf 73735) (lf 14228258832) (lf 73735) (lf 73735)) (lf 1351843) (lf 1477224662940811272) (lf 1080994218401956012)) (node (node (lf 29139004465171) (lf 12886237248) (lf 29139004465171) (lf 29139004465171)) (lf 11611185293) (lf 123709085573265) (lf 2072701)) (node (node (lf 7896026205551422750854) (lf 14362894422) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 846776247694688404) (lf 14832853147) (lf 3522845)) (node (lf 52231030431771) (lf 139100905971869) (lf 123710025212065) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (lf 35736342749213) (lf 106115557171377) (lf 13208364209916567371846)) (node (node (lf 95118293049477) (lf 10201366552) (lf 95118293049477) (lf 95118293049477)) (lf 6912532487) (lf 5436448837) (lf 132507057856689)) (node (node (lf 117108525670533) (lf 16644333688) (lf 117108525670533) (lf 117108525670533)) (lf 1450033) (lf 990910679573217428) (lf 8389402689)) (node (node (lf 101715094446217) (lf 1925332) (lf 101715094446217) (lf 101715094446217)) (lf 136901614297241) (lf 123709890928797) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3391859) (lf 10000343173) (lf 10000343173)) (lf 53330676293657) (lf 1859779) (lf 7047274597)) (node (node (lf 927837190414786694) (lf 117658213859356) (lf 927837190414786694) (lf 927837190414786694)) (lf 1333122667527831560) (lf 15906480269) (lf 2056403)) (node (node (lf 47830836371475) (lf 105565330604086) (lf 47830836371475) (lf 47830836371475)) (lf 1080969475564880016) (lf 118211661586583) (lf 3514795)) (node (node (lf 102815008792731) (lf 16107962464) (lf 102815008792731) (lf 102815008792731)) (lf 16845856923) (lf 53332689936415) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3211649) (lf 11208302727) (lf 11208302727)) (lf 123708011454621) (lf 98531217821735768159698950) (lf 1941739)) (node (node (lf 82814444134824463330082835) (lf 123155906297886) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4094042157) (lf 13893165199) (lf 16712007864)) (node (node (lf 118209782161559) (lf 117660629778496) (lf 118209782161559) (lf 118209782161559)) (lf 11363716799950764785700) (lf 136904298930329) (lf 3277079)) (node (node (lf 121506840682651) (lf 16643981419) (lf 121506840682651) (lf 121506840682651)) (lf 139101174472891) (lf 14967038159) (lf 3162443))) (node (node (node (lf 1677860873) (lf 126453501706256) (lf 1677860873) (lf 1677860873)) (lf 1351717) (lf 630851) (lf 16175194343)) (node (node (lf 29139004465157) (lf 1736739) (lf 29139004465157) (lf 29139004465157)) (lf 15906218125) (lf 132505178579089) (lf 8389369917)) (node (node (lf 18143619751945) (lf 1597540) (lf 18143619751945) (lf 18143619751945)) (lf 1396149973036711974) (lf 9224371956933029675162) (lf 3211559)) (node (lf 86441664369572614550798350) (lf 9298023808194401632412) (lf 1013431976714764496) (lf 3244383)))) (node (node (node (node (lf 1335443) (lf 3178861) (lf 1335443) (lf 1335443)) (lf 53328528793625) (lf 106115490054320) (lf 13208364209916567142438)) (node (node (lf 918828891648401540) (lf 16107372568) (lf 918828891648401540) (lf 918828891648401540)) (lf 100617059360903) (lf 5167947789) (lf 1085498367650955440)) (node (node (lf 7822122132367603810436) (lf 105565196386356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288702993) (lf 1761367) (lf 1729450434685042752)) (node (node (lf 7969822190145161576596) (lf 123159664394326) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184537) (lf 139103053717709) (lf 3375413))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (lf 123705863954589) (lf 55530505150469) (lf 860263)) (node (node (lf 82209907429036952849072136) (lf 16107405340) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 876591) (lf 6376005711) (lf 1728691)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (lf 3959857203) (lf 972895731106496662) (lf 3244301)) (node (node (lf 102815008776339) (lf 876644) (lf 102815008776339) (lf 102815008776339)) (lf 33539064504349) (lf 123710025195735) (lf 3547567))) (node (node (node (lf 13355835527) (lf 86871082516496) (lf 13355835527) (lf 13355835527)) (lf 123708011454609) (lf 127008023044231) (lf 1941613)) (node (node (lf 10403111059) (lf 16107421726) (lf 10403111059) (lf 10403111059)) (lf 7315365933) (lf 8781650092566125265038) (lf 2056315)) (node (node (lf 100615985488007) (lf 12885778496) (lf 100615985488007) (lf 100615985488007)) (lf 11363716799950764670996) (lf 1117015867454554264) (lf 3473689)) (node (node (lf 103914654638229) (lf 16644964472) (lf 103914654638229) (lf 103914654638229)) (lf 106115557138605) (lf 8265145767599913156766) (lf 3342667))) (node (node (node (lf 84122371432583) (lf 85772107743256) (lf 84122371432583) (lf 84122371432583)) (lf 6778429477) (lf 745539) (lf 16175194287)) (node (node (lf 99516071190675) (lf 15033172003) (lf 99516071190675) (lf 99516071190675)) (lf 4228259887) (lf 1728595) (lf 139105000063196)) (node (node (lf 1261021641035644936) (lf 1597547) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101717107957911) (lf 68725718605853) (lf 3408169)) (node (lf 122606352326799) (lf 35738356211759) (lf 1013431976446263456) (lf 3440993)))) (node (node (node (node (lf 872488965) (lf 3162479) (lf 872488965) (lf 872488965)) (lf 18143888220177) (lf 1597507) (lf 131407143297191)) (node (node (lf 87420906365063) (lf 10469269532) (lf 87420906365063) (lf 87420906365063)) (lf 1035927981061849222) (lf 14832771277) (lf 958515)) (node (node (lf 47830433718291) (lf 117659824472116) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607919) (lf 1540282755446358038) (lf 3227907)) (node (node (lf 1269787) (lf 15772336214) (lf 1269787) (lf 1269787)) (lf 1116998273120780440) (lf 9298167940976811344076) (lf 3522869))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (lf 106113677910161) (lf 116561454579844) (lf 991337)) (node (node (lf 7674566190327676371080) (lf 10940039198) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1532077) (lf 7449731143) (lf 8121131061)) (node (node (lf 87421443301523) (lf 12214689846) (lf 87421443301523) (lf 87421443301523)) (lf 12282405043) (lf 136903762043093) (lf 3490065)) (node (node (lf 981886983818403986) (lf 16912449636) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723839311925) (lf 15101321431) (lf 3211591))) (node (node (node (lf 1122313) (lf 100065222246416) (lf 1122313) (lf 1122313)) (lf 303139) (lf 5436399685) (lf 139104396091597)) (node (node (lf 7748434236364146507923) (lf 12080930868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685025453) (lf 6510223437) (lf 16980599003)) (node (node (lf 6715326495144419672198) (lf 138551351017536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101716973625493) (lf 8255135771) (lf 3277083)) (node (lf 8117414157133615939724) (lf 139101174472877) (lf 6510321745) (lf 3408215))) (node (node (node (lf 1155085) (lf 98966247473176) (lf 1155085) (lf 1155085)) (lf 99517413499013) (lf 1679555) (lf 16040714415)) (node (node (lf 117110136283283) (lf 15435874339) (lf 117110136283283) (lf 117110136283283)) (lf 7449468967) (lf 14698586323) (lf 16846282975)) (node (node (lf 101715094462613) (lf 16644595832) (lf 101715094462613) (lf 101715094462613)) (lf 828762948696850582) (lf 123709890978005) (lf 3522857)) (node (lf 8191075032088930599054) (lf 34638307647519) (lf 1053968771877191842) (lf 3539297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda24eec4470a39 0x277e086827f07c6 0x200a4f0c33f06f9 0x1f742914803908e) (w 0x5e44f1c7510e66 0x25a4f3c5ad13cb 0x16b429140978952 0xf641c8836293d3)) (q (w 0x27b62e7853293d7 0x1f0c3eec84d0fb9 0xdca4f8c52313df 0x1e9c4f9c6150d4e) (w 0x1f8c396872f1022 0x18dc14685230fc2 0x21343d0472d888e 0x21124fbc75113eb))) (q (q (w 0x12940f04845908e 0x1abc38049f98952 0x143c01d843c93f7 0x6e24fec4ff0a1a) (w 0x7020e5c1cb01a6 0x27fe0ed81e30756 0x147c500c7dd0ea1 0x1aa428f4a0382f2)) (q (w 0x281e357850e940b 0xcd41b84a098dee 0x1b7437b4a0b826e 0x283e0a48534941b) (w 0x28460d680fb03b1 0x284e09f81450035 0xd4250ac1370a41 0x1a741de8a1781d6)))) (q (q (q (w 0x4944f44a198d52 0x286e2fe860e93d3 0x1bea3b1c8470ec5 0x42c2874a1d8dba) (w 0x2364121895c943f 0x19dc1864a219362 0x210c3e84a238592 0x1ce623d8739144b)) (q (w 0x289e12a823b119d 0x1aaa514c3db1439 0x17ca416c733105a 0x28b61218a2b8b8e) (w 0x247427e85d30a69 0x1f82517c91f1182 0x1e5a518c8111056 0x19bc3814a3393ea))) (q (q (w 0x235c51bc6dd146b 0x184251cc8d311b6 0x1ff43fd4a3b8c56 0x157c1d381aa8ff7) (w 0x157e1be892e874f 0x1cea51ec6dd0df1 0x27d43d847258e4a 0x228c08588ac8e77)) (q (w 0x290632f8a0c947f 0xd4a521c7a106dd 0x1a7c1a64a45866a 0x42c4c9434d86ae) (w 0x1ac437c43579256 0x1cbe3978764948f 0x1d96494810b1321 0x11ec3c387f30fa9))))) (q (q (q (q (w 0x19dc16447d58576 0xf3c1ef8a498ca2 0x3fc1a183629497 0x293e11d841c949b) (w 0x1e2615d872b0f11 0x29463cc88471069 0x1812529c4fd0a1d 0xf9c37d4a558d4e)) (q (w 0x296637082c894af 0x1d32507c5d3141d 0x41448e474d9062 0x28fe51f8a5b8206) (w 0x6a52ec8470f31 0x1bf24bfc90f12fe 0x1e7252fc59d0cbe 0x1b7452b4a618ffa))) (q (q (w 0xf9c1b14a638b36 0x248412a891694cb 0x261c12a894c94cf 0x265c12a894e94d3) (w 0x924123895094d7 0x29be32b86fc94db 0x17ca41bc839106d 0x2032538c23d0b1a)) (q (w 0x29d64008a73909a 0x185253bc6b706fd 0x1e1c15d4a7994ea 0x8f42e385f68f0f) (w 0x29f62b385f294f7 0x122a52bc59514ad 0x17e42658563094a 0x20343074a7f8bee)))) (q (q (q (w 0x171c1024a818e66 0x40c0ce4a838486 0x232400d4a85848e 0x5340a188c9917e) (w 0x284c4664a878292 0x284e54388f512ce 0x238a0e4c57d0391 0x2a1e134826b06fe)) (q (w 0x2122532c33f14c9 0xd6435c48499072 0x22241ca891c9513 0x21fc1c488809517) (w 0xe3c1ca8914951b 0x211c3bb4a8d951a 0x20e43da4a8f8f32 0x1cc43f247798ef2))) (q (q (w 0x21e23dac7a90a4a 0x20e43e34a91843a 0x1b7438047c78fee 0x2a5603988529527) (w 0x1e0c54bc8310e3d 0xf941644a99800e 0x2a762b885129537 0x1f4a54dc3d31535)) (q (w 0x2a5e23d8007152e 0xd9254fc335069d 0x16242b74aa1867e 0xcd41b74aa38362) (w 0x2a9e04680be954b 0xf561ea83e90591 0x1ca21f4c2770c09 0xd1435c47298e56)))))) (q (q (q (q (q (w 0x1f8e3fe87e28e57 0x9dc1544aa98f4e 0x2ab61a282c89557 0x2abe13b863d0c09) (w 0x1a4c26186630915 0x1a42558c42b0d2e 0x1b32559c69705c6 0x2ade3838ab58a4e)) (q (w 0x19a255cc53f0d99 0x116255dc6911566 0x17421587070996 0xb2255ec61f0a2e) (w 0x1c041818abf8dca 0x130c26586971566 0x2adc4cf89a108b2 0x174134842b157a))) (q (q (w 0xdca30ec61f0c3a 0x4944f3461f9552 0x1f2e3fe87ca93cf 0x10723adc7310eb5) (w 0x1c7c0034aa9846a 0x1ccc521471f8e42 0x290e18184168e43 0x19a255bc3030835)) (q (w 0x2af634986970942 0x802560c63d08d1 0x1bc0bc4ac3835e 0x2b0603a8ac0958b) (w 0xdf2563c7891051 0x2ab61348299155a 0x2172564c33f06c1 0x1cc43bf4acb89c2)))) (q (q (q (w 0x1ea639887a88eff 0x1e7a566c1af03bd 0x2a6415d47318e62 0x2a661c48aa08f3f) (w 0xdba3c1c7830575 0x1d42344aa18d4e 0x2b4631e89ba959f 0x11ea569c20902f5)) (q (w 0xf2c16447d38fa6 0xf8c1e882c895ab 0x17340d8856e87a3 0x211c3a94ad78dc6) (w 0x2b660bd87998f32 0x1dda56dc8030f89 0xe41b14add9006 0x2b86172836295bf))) (q (q (w 0x1d5c3e4c82b0f91 0x2b9606d834895c7 0x2b22573c33306cd 0xe244f04ae98712) (w 0x8bc11188a695d7 0x1c6c38c800695db 0x1c6e415877a8e33 0x187c290477b8eae)) (q (w 0x2bbe08c85228c3f 0x5e255fc655157d 0x85c4f34af1824e 0x1d5641c875493cf) (w 0xdd241cc3450761 0x1b743814af387f2 0x253c1c6893695eb 0x2be609288c295ef))))) (q (q (q (q (w 0xd4a22cc42b08b1 0x3ac45b4afb8f32 0x2bfe19a837295fb 0x5e2580c6a906e5) (w 0x1a742904b0380ea 0x2c1e076817a960b 0x2c2613b863d0555 0x48c39987a106e5)) (q (w 0x1d6453083508e67 0x298603a89e48f43 0x1d8e0e287630ea5 0x144a571cae302f1) (w 0x1d45844b0b81c2 0x2c3e03a817a961b 0x2c4628083470d71 0x2c4e07e81ad01bd))) (q (q (w 0x2fa58ac84d0f85 0x15343694b1780f2 0x2c6e42687749633 0x21d258ec59b0a1d) (w 0xfe45524b1f8632 0x2c8e27e85349643 0x2c961d783ad0d71 0x16d423d8a250fd9)) (q (w 0x2c9e18380bc944b 0xfb258bc089162d 0x1b9438443ed8756 0x2be18380ae9653) (w 0x1b4a595c3c7114d 0xf5c56a4b2d872a 0x2cbe2a686cc95ab 0x1452598c3890d9d)))) (q (q (q (w 0x13f42884b338862 0x2cde0a3837c966b 0x1a9c3014b39871e 0x2c6259ec3531677) (w 0x12843494b3f872e 0xc1c05846938d2e 0x2d0e3bd817a9683 0x1d41564b45855a)) (q (w 0x1b442a4891c968f 0x5c00981609693 0x1484352860e9697 0x106418e8ad4969b) (w 0x150c3684b4f883a 0x2d4e2a486d096a3 0x5825aac6410d9d 0x58a5abc00b0012))) (q (q (w 0xb941b18343067e 0x2d5c5a582830502 0xb9604581e282c7 0xcb25acc67b0591) (w 0x107420c830505be 0x20164248804865b 0x782424c5bd0a65 0xafc04981c107ba)) (q (w 0xcfc56f8ae88127 0x2d6e29e8b3495bf 0x2d7628185b70a65 0x2b525afc5bf0e09) (w 0xb225b0c3db13aa 0x1c125b1c3cd07ba 0x1d6c0b94b658b8e 0x157e08c855e82e7))))))) (q (q (q (q (q (q (w 0xafc1a0828106c1 0x16c02e837e96cf 0x34401c897e96d3 0x2dae19f83631592) (w 0xa025b6c6a50c29 0x27bc2344b6f807a 0x2dce2b381be96e3 0x41c0ce803106c9)) (q (w 0xc7c5b1841896eb 0x20143014b77883a 0x1b0432d82730de2 0x2de63fe8808900b) (w 0x14725bdc6570df1 0x20ac4084b7d8fc2 0x2dfe27285f69023 0x20125c0c5c10bed))) (q (q (w 0x53c54343c98792 0x13942de85f6900b 0x2c6e58d880c9707 0x9a4181814b0539) (w 0x18a25c2c37b06fa 0x186c1bd4b878882 0x19044c84b898e06 0x201e41588069717)) (q (w 0x1b52415c5710a29 0xc0c20e4b8d8c82 0x2e46050830c971f 0x10725c9c29906f5) (w 0x1f744194b958bd2 0xec25ccc523172f 0x14f45914b9b835e 0x2e7e2188604973b)))) (q (q (q (w 0x26525d0c1af03b9 0x111c4d04ba38d76 0x2e9e2a58992974b 0x1c0a5d4c10b0a21) (w 0x11b25d5c6290d5a 0x13f45d44bad8862 0x2ec625085f8975f 0x14e2394c729000d)) (q (w 0x1cc2364bb38b7e 0x2ede18f8ad4976b 0x26ea5dccb8f06f5 0xa6c1bf4bbb8c76) (w 0x250c09b88d6977b 0x2f062238616977f 0xa725e1c0a10409 0x1c0c1bd86770cde))) (q (q (w 0x2f1e16283ee978b 0xdea5e4c66b0e05 0x1b743818bcb8612 0x2f3e2fe8610979b) (w 0x14d2570cae106c9 0xc644384bd18b7e 0x2f56181838097a7 0x111c5ebc5fd0c29)) (q (w 0xcfc5e68a9a97b3 0x2f7655f870297b7 0x2f25bccb790eb1 0x10725efc04f00aa) (w 0x2c542344be18486 0x1641bd480d901a 0x20161b58804962b 0xb225f1c58d0a1d))))) (q (q (q (q (w 0xfc25f2c3df079e 0x2bd21f8c2bd058a 0x1c0a5f3cbe5060a 0x2f5420e4be98d62) (w 0x27be4f7846a97ab 0x1daa5f5c0330a21 0x18fc364476b8f6e 0x1c1433b8abe97db)) (q (w 0x1c344ec4bef8e0e 0x19845b7836497e3 0x287c28a8a090d6e 0x2dbe085854b0b1a) (w 0x1adc2538ae10ccd 0x163450f85151412 0x28225f9c10b0a96 0x152c2c68bf30c9e))) (q (q (w 0x2cda5b7cb6f0216 0x4dc4a34b37867e 0x2edc20c4bf391b6 0x2afc3824bb7883a) (w 0x2fde1ed841897eb 0x2fe646981371279 0xb9e01a82e70501 0x2d0204bc037012d)) (q (w 0x1540574b4180aa 0xb9e13382e6815f 0xd2214fc269053d 0x1944340434984d6) (w 0x116e215845a8d03 0x10f22ffc42f0bfd 0x10a421f443d8852 0xa76134829c887f)))) (q (q (q (w 0x199222ec42b08b9 0x193c33346658c9e 0x19a632786688ccf 0xa0a140c2670501) (w 0xeb4572428384ce 0x2b961c289e0875b 0x2eba59bc387166d 0x40c4f54baf8a82)) (q (w 0x1976324865c93d7 0x10e214ac2610529 0x108c22744398842 0x19b6325866c889f) (w 0x2a12522c6bf1489 0xe2456f4a858722 0x9161228b1695bf 0x2aba58bc62f17b1))) (q (q (w 0x4dc5794aaf8d8a 0x29fe2148a7e97b3 0x157a160c2c11561 0xb1c5b3455f8256) (w 0x2ac611f8418858f 0x24a4fec48913f9 0x1c9c00340938902 0x1c7638e80068e4f)) (q (w 0x33a003c723000d 0x1e0415d40cf8e86 0xaee3c282ba8e47 0x11ea16dc78b05b5) (w 0x1f4423d47438f9e 0x11ee3eb847a8f03 0x15823c2c7e70ac1 0x20bc35545618fd2)))))) (q (q (q (q (q (w 0x1da642687688d57 0x1e12067c84d019d 0x211c16d4785909a 0x1586423856085b7) (w 0x1cfa355c8470d55 0x1ff43ac473f8ffa 0x1d9e3db87668eb3 0x1eaa3a0c7b70e81)) (q (w 0x21043b6478b9082 0x1eae42087ea8edb 0x1c8a3dbc841103d 0x21043a147239082) (w 0x1f3e42188188e87 0x1e0238ec8430e39 0x20c43a347819086 0x1dc641887708e8f))) (q (q (w 0x20923ddc8310f75 0x209c3c947d1904e 0x1e41380068f27 0x1d8215dc8270575) (w 0x1fcc3ed47618fe6 0x1c9e3f987268faf 0x1e5239ec7af0e79 0x120c00d47958f5e)) (q (w 0x10b6216801a8907 0x6a214c4290035 0x25dc00d47af91d2 0x107e20f801a8fb7) (w 0x6a215c42b0035 0x11fc00d442f885e 0x1226244801a88ff 0x6a3f3c96f0035)))) (q (q (q (w 0x252c00d47e992c6 0x1fce4c1801a8fd7 0x6a3fec97b0035 0x24cc00d481992ce) (w 0x20964b9801a903f 0x6a413c8870035 0x246c00d482f92d6 0x2106432801a9063)) (q (w 0x122a00dc8ab0035 0x23b424540198032 0x3e007848a9087 0x210a00ac0150915) (w 0x9b42ff448b920e 0xeb613583ac8bff 0x1f6a3d7c25d0f5d 0x23ac20f47db920a))) (q (q (w 0x10be136842e883f 0x1fa23f3c8fd0fcd 0x239c3f547e991e2 0x1fce48987f28fd7) (w 0x20623fec90b0ff9 0x238c40f481991ea 0x20964808824903f 0x20ba413c87d104d)) (q (w 0x237c418482f91f2 0x210642d88409063 0xe0200dc8a10035 0x12044fe4843955a) (w 0x24e0058092908f 0x10b2426c2771679 0x19d442dc015001e 0x1032432c50113f6))))) (q (q (q (q (w 0x1cee1fc8a0b0e76 0xd3a443c2770c0d 0x216a455c27714aa 0x193c32f88650b86) (w 0x143c504850109fe 0xefc45d485b8b1a 0xcdc3cf4865877a 0xd4413a88e98672)) (q (w 0xc414048ed869a 0x22aa483c36515c2 0x22ae3628a5d1006 0x3c00a801912fd) (w 0x504214491b93a2 0x4dc1b849338296 0x170c00a494b87f2 0xbb437d49638b72))) (q (q (w 0x1abc4b5c66712cf 0x28242878515094e 0xd424b9c58d12df 0x111c492497794a2) (w 0x260e36e870492f7 0x148c27d84490e3d 0xcd44a549fd8a3e 0x2cf631c8988955b)) (q (w 0x26fa4b5c96b0ded 0x17ba5b3c6bb0d7a 0x2ff62e18bfb89ca 0x248a5ffc5010851) (w 0x25aa600c6bd0d7e 0x283436e850d094e 0x18e44914c038b1a 0x301e31c89be980b)))) (q (q (q (w 0x1bf239dc3bd0e75 0x2f9c20e4c098b36 0x2f9418e841c97cf 0x10c42894c0b8832) (w 0x2f9e5f38418981b 0xd82607c1190a6d 0xb1c1a08c118072 0xda417381e2858f)) (q (w 0x12ac17486669827 0x1bec1718a58982b 0x14fc3684a598dfa 0xa24147879e982f) (w 0xe417482809833 0x1bec358836106c6 0xb1c1b14c1b8dfa 0xc7416442c78682))) (q (q (w 0x47438f43238646 0x3a6074817a983b 0x2e6a60fc28d179d 0xdb41564c218682) (w 0x1694380436d82f2 0x97c1544c238cd6 0x140c5514c2584c2 0x37a551c6df0b96)) (q (w 0x6b41a1850502a6 0x1d6c1b64c2781f6 0x1c3a7436d8efe 0xcf41b84c29827a) (w 0x56c1be4c2b823a 0x20ea616c33f070a 0x174c4c14c2f8e36 0x180432b8a3c9863)))))))) (q (q (q (q (q (q (q (w 0x30ce210842712da 0x134461ac5c91235 0x1bea61bcaf51306 0x1c3a44c398dc2) (w 0x30ee25480988e93 0x229a61ec12302f1 0x10f261fc8610466 0x1ac42538367007a)) (q (w 0x44437d86fd0a26 0x1faa620c4fd0b36 0x38c0ba4c438226 0xa3430a40e3823a) (w 0x311e088850e988b 0x30dc624c4ab0df5 0x246a61bc6dd147a 0x28f437d84ab0b0a))) (q (q (w 0x44c2874c4b8dba 0x5400c87ea989b 0xa2c1b94c4f801e 0x314e1c2837c98a3) (w 0x88c5768c2d1149 0x18c090817898ab 0x99430188fa98af 0x49c60e4c5984be)) (q (w 0x316e0ad88c4983b 0x227262ec76b03d9 0x3156111821718aa 0xe9420082bb0f59) (w 0x317e2fe82948577 0x318625480370879 0x318e08881e30a26 0x28f2632c5871235)))) (q (q (q (w 0xadc18d4c678cc2 0x48454b42b38566 0x31a6070817a952f 0x18c0bc80450555) (w 0x106a635c77f0eb6 0x1f3c3c74c6d846a 0xb4c248831b0cba 0x31c603482aa98df)) (q (w 0x1c8e18d87230f19 0x106a639c0290c0d 0x1d0c3ec4c7587b2 0x1a9c150836e8fb3) (w 0x20fc3d486010c0e 0x197263bc8351006 0xe141b14c7985a6 0x19bc5494c7b867e))) (q (q (w 0xdca63ec943127a 0x1d6c3d48179054a 0x3206014817a98ff 0x1c7413c80690c0e) (w 0x260a641c11d024e 0x10845604c858b4a 0x1e4c1594c878846 0xace2da8a250fe2)) (q (w 0x17fa644c64d0c05 0x2a4c19f86b90cde 0x256449784fd0dba 0x2552645c94d12b6) (w 0x2a4c335866f183e 0xf5c5f74c8d92b6 0x106a647c385082e 0x236c11f8bef07ae))))) (q (q (q (q (w 0x13840bc88750246 0xc3c647894700ea 0x3246489883f0eb6 0x324e0ae81550fe5) (w 0xdd2512ca971449 0xdba54bc2f705ea 0x97c1554c9585ee 0x8fc20d4c9784c2)) (q (w 0x48413c871e9933 0x1d40bc82ab0236 0x19bc34a4c9b8fa6 0x184c30089710cae) (w 0x108c210842712f2 0x20cc53988351006 0x327603a8c968c27 0x18123a4c74901e5))) (q (q (w 0x231262fc2ab18be 0x31f44a34c9f8ba6 0x32866168a3898fb 0x257a651c0470c29) (w 0x329663e8ca11306 0x329e17d82f5179d 0xcec38e812718fd 0x32a618d87230f1e)) (q (w 0x20ea646cc8d12bd 0x1b243018cab900e 0x24fa656c6bd0bfa 0x24144ab89cb191e) (w 0x2a1c5b08368995f 0x260c4884a87870a 0x31e41508cac9963 0x16d43368471179e)))) (q (q (q (w 0x1b244198a73194e 0x13043074cb38d7a 0x32de6598cb5897a 0x1e343e787ab0f6e) (w 0x29cc653831b0f1e 0x1af42fe86c91066 0x9e421b86048f57 0x16d43f782b30e3e)) (q (w 0x11bc63c8c768567 0x49c35382b30842 0xbd4615837506de 0x1f3c3c9831b05ee) (w 0x1ea42da87ed0fe2 0xace41a8803107e 0x1f3c63f8c791905 0xc6c391878f0676))) (q (q (w 0x11be23884770eb6 0x1f043c9c44f08d5 0x1ede15382790e52 0x1edc63bc0750555) (w 0xbd46158375024e 0x20fc3bf87a905ee 0x1af4364883d0f96 0x1edc23c846e8f6f)) (q (w 0x20fc3d582b308ee 0x1af436488351006 0x1c74034846a8567 0xcec63f8127023a) (w 0x11be18d87230f1e 0x20f43e582a708d5 0x12f423782f518ee 0x1f2c159847308ea)))))) (q (q (q (q (q (w 0x1b2441f883d0efe 0x32c435e87ab194a 0x1d2458742b38b4a 0x11ce0348c8088df) (w 0x1574237c1c708dd 0x6ac237447588e6 0x11cc38f875d08ea 0x1a9c2138c7f023a)) (q (w 0x31ac40186030c0e 0x20fc41a875b0ece 0xb3c6568ca50d92 0xac416982d1059a) (w 0x32c435e834b0566 0x32439441ab8b4a 0xa9c13c817b02f2 0xc6c17a8c770567))) (q (q (w 0x257a168c47b0f2a 0x2a1c63e446f9916 0x1e4418d82f3194e 0x38406481190e3e) (w 0xa9c13c817b02f2 0xf6445d447584de 0xf6c63d447787b6 0x27644898c8e88f3)) (q (w 0x1a421b8c5e8ebb 0x1e3c3c6871d0eda 0xbd463b44378636 0x11d4581811b086e) (w 0x200c5398c5705a2 0x20d4419875b0efe 0x32c435e86c9107e 0x24c2168c30f195e)))) (q (q (q (w 0x10de4758979191e 0x11e41b080390501 0xcfc1c2875d07b6 0xb4c1668cad18fa) (w 0x11bc21b82d10596 0x1d6c58142cb861e 0x1d76364883f05a3 0x16bc165876d8246)) (q (w 0x177435e81ab0b52 0x1c4438585a50bb6 0xb2e0228ca28357 0x1f3c3e887ef196d) (w 0x4f43a5874f0e9a 0x5e40bd80c90596 0x20fc419875b14e6 0x1af465285fd0d92))) (q (q (w 0x27405a413d8b4a 0x1fc438e8725004a 0x32cc3c947258fda 0x1ca440d88230f82) (w 0x1c9441e87cb0e3e 0x1af4364883f0e82 0x1cf440e474b8626 0x181c05a865d013a)) (q (w 0x1d2c13c8029004a 0xc5c39285b508e2 0x200c41f87410626 0x27635e86c9106a) (w 0x321c04e84bd08d5 0x5e40bd8127023a 0x20fc41e875b0f96 0x32c435e813d0d92))))) (q (q (q (q (w 0x252204ec06f0b4a 0x214512413d886e 0x46c05a80250e92 0x315c0bc817b03d2) (w 0x1b2441f875b0e82 0xc3c1a58caf027a 0x1bc2d28cb10d7a 0x1d6c41f4025813a)) (q (w 0x2d63648179010b 0x16bc01284378246 0x6ac037809d0b52 0x1c4435e85dd0bb6) (w 0x174c38240258e16 0x257c61888c4813b 0x82463a8c548357 0x11d4651817888e3))) (q (q (w 0x180c16682a70542 0x1fec65385e318de 0x20f43ad880314e6 0x1b2441f88351066) (w 0x32c4652813d0bfa 0xc3c0d584710d7a 0x11d62e98a38827b 0x5ec16580c91851)) (q (w 0x108423982a702f2 0x31bc62c86010c06 0x29cc3fd8ca70bc6 0x20cc41e875b1006) (w 0x17f4364883f106a 0x11c435e813d08ea 0x178a09ec30f0356 0x20f43fd847389c2)))) (q (q (q (w 0x6ac238813d0d92 0x106a09ec6bd061e 0x298c4a6447188ee 0x11c44af8aed08eb) (w 0x11c618782230412 0xa9c3538c6f0c05 0x1ea40bc8c7f152e 0x28dc46944bd8eb6)) (q (w 0x174c46d45af91ae 0x12462488c788b6b 0x19763858c9113b1 0xc6c17b8ae706dd) (w 0xa8413c871f0f22 0x1972150c26f059a 0x20cc5398c8d1306 0x1af436487110e16))) (q (q (w 0xa342e985ae8cbb 0x16d41ed82a10556 0x1dfc3d4865d193e 0x200c25e811d024e) (w 0x384388870b106a 0x1b2441f875b02f6 0x1f2c03a8c870d7a 0x1c2c3648471107a)) (q (w 0x3162150c6bd0e22 0xa842d7c2b518de 0x20d4401870b0e22 0x1a5a150c6bd0d92) (w 0x1384150465d8cde 0x20f43fd84710bc6 0x1c4435e813d0d92 0xa5463b413d8e16))))))) (q (q (q (q (q (q (w 0x1dbc18d82cd195a 0x31bc38f871d0f22 0x1c9613c8c728543 0x193424787851935) (w 0x12ec30186070d42 0x5e40f582a7054a 0xa8406680cb0236 0x31bc587872518ae)) (q (w 0x31c2065cc870d7a 0x205c40e87190566 0x256454d8366819b 0xcfc543895f11ce) (w 0x137c26d87d283d7 0x1c943a4871f034a 0x46c0668491161e 0xbe430981f103de))) (q (q (w 0xadc17b82fb05ea 0x178c26c85af0196 0x200c3e587fb18ae 0x20f43ad877f0ed6) (w 0x1b2441f88351066 0x85c35e830f0696 0x25241ed8c328197 0xf6c51e41ef9302)) (q (w 0xace51b893c8543 0x2b2215bc9471286 0x2bd2248c38507b6 0x257c4ad84bb8cee) (w 0x1b220f5c1eb15ca 0x16be35e87f7106e 0x3c00a8019103d 0x260c2b184ab0b9e)))) (q (q (q (w 0x25041ed8a1d147a 0xe0a309c947125e 0x16bc239473d867e 0x12f2065c0cb042e) (w 0x1fec0bc85e300de 0x20d441e875b1006 0x32c09186c9107e 0x1c2c012813d042e)) (q (w 0x181a012c6bd0e22 0x2312065c4930932 0xe0c1bd815b070a 0x1ac437d413d867e) (w 0x124e1ed847386ce 0x126630083db14dd 0x192463c87891039 0x274c5148956897b))) (q (q (w 0x184c65081aa8b5f 0x1d0651b89548c0f 0x1b7437d835d17b5 0x2b944af88e712b2) (w 0x7c20f5c61303d6 0x1b2217cc2f705f2 0x2d23a5c759107a 0x15c435e81eb0232)) (q (w 0x1d36337870683d7 0x27644e4876b8b6a 0x1e3664f8c8c8f0b 0x1e14383866b183d) (w 0x1e3424987918b6a 0x5e40bd812301c2 0x20fc419875b14e6 0x9bc15381eb0d92))))) (q (q (q (q (w 0x1d2a0f5c5710d7a 0x1b22153cb030d7a 0xaac249c71b1076 0x314c0d547938d7a) (w 0x1d43c94795867e 0x184c08c873d050a 0x1e12153c1eb054e 0xb4409185711452)) (q (w 0x1e343bf82ab051a 0x29cc41f82d10246 0x1cf635e86c91066 0xbdc20082b11951) (w 0x31e430186a706de 0xa9400380cd0f5a 0x48c39e806900de 0x200c06582d1023a))) (q (q (w 0x1ea43ad877f18d6 0xa9c364883f106a 0x16bc35e847103d6 0x2392065c0250ae2) (w 0x2522066c9111452 0x33406589811452 0x144a012c0250ae2 0x1c4401240cb89fa)) (q (w 0x33603a846a804b 0x11aa0f5c6491911 0x3243a442a589b6 0xac601e8428854f) (w 0x92168c4e108d9 0x191434c40258e16 0x16be1f38c4088e3 0x2a6c39ec2990705)))) (q (q (q (w 0x1b7435c86fb0bfe 0x18c578478d867e 0x1eae01382aa8f27 0x3c00c80150fcd) (w 0x2bd44c184d10f5b 0x28f450e865f0b0a 0x26e438589bf07b6 0x1c444a989bb1312)) (q (w 0x17243d64025804a 0x197c57a898309a2 0x1c2c4df83db147a 0x19bc38447b79372) (w 0x1f3e21880ca8f83 0x1f4613c8069055d 0xa9a3f6c075055d 0xab40bc817b008a))) (q (q (w 0x1fbe6438075184a 0x1fca3f8cc431299 0x239c3c6481b8226 0x14a4237478d92b2) (w 0x5740aa87f10a1e 0x257c4a684fd0f1a 0x1e3638d82ac88df 0xdec0bc82850eae)) (q (w 0x2b941c281190fe3 0x229a237c33f08de 0x16be4af894d0b5e 0x5ec512c77b055d) (w 0x2a1e3e5883c9473 0x1c2c2b8807508dd 0xf6c4898b6088df 0x1c2c2378612952f)))))) (q (q (q (q (q (w 0x189a237c711004a 0xd2c3f74ae78cde 0x3843e747ef8fa2 0x1d426d817b08da) (w 0x255c4a6871f0fa6 0x26023e7c7931292 0x126621084270932 0x113a578ca291329)) (q (w 0x10c4236846909b6 0xab4070828d0196 0x1efc578807502f6 0x38c3e784990e3a) (w 0x1c2c3f785750af6 0x1f2c3c98c250fa2 0x20f43ad877f1006 0x11bc364883f106a))) (q (q (w 0x1c442b886bd004a 0x11be24982ae81c7 0x144a249c2350381 0x38a24cc4fd0222) (w 0x99c15840e38bc2 0x11be35e846e8563 0x257a2bac70b0b5d 0x313a2bdc70b143a)) (q (w 0x172452085af92b2 0x2a6c33b8a930b9e 0x25642bd870b12be 0x15ee388895b11ce) (w 0x1c122f0c4410a75 0xd9c2da87cf8d62 0x11bc091826f08e6 0x5e40708c7b0c26)))) (q (q (q (w 0x1af43a5840302f6 0x48c57282b688df 0x191430480b50232 0x19dc3838abd0b6a) (w 0x2a5c4ec89d5063e 0x1c2c23783db07ae 0x942bd80750d7a 0x1c44385895e856f)) (q (w 0x11ce2da870488df 0x4640918ae50c25 0x8bc2ba457b8806 0x13f463145758446) (w 0x11dc50e89951176 0x88c10485750e16 0x193430042b7856e 0x48c1b945758c92))) (q (q (w 0x144425285a28fdf 0x290633a8a9293ab 0x16142d78af18b9e 0x11bc4a6895b0b2e) (w 0x2f3414e4b618e22 0x1e5409e88db02ba 0x182419f8385185a 0x18a209ec6070c26)) (q (w 0x174c46b88d30cde 0x2b0421885110a4e 0x178c2d084db089e 0x12ac4c185a50ac6) (w 0x1ac435a86b70df2 0x1efc3c283db06ce 0xa14146871d0386 0x7bc07082a704de))))) (q (q (q (q (w 0x1f4415782ad1856 0x1e4c0bc817b184a 0xdb440187cb0ff6 0x20f43d4875b0efe) (w 0x4f4364883f106a 0x1d435e834b0bb2 0xcfc2bd87f083df 0x10dc30942a7870a)) (q (w 0x1d45b081ef054e 0x1af401287110e16 0x20ea012c2b701c6 0xf9463340e39022) (w 0x5400c88c883df 0x174c32784ab001e 0x260c51e85630b9e 0xb1c16442a787b6))) (q (q (w 0x8bc38581aa886f 0x14420d5c025042e 0xa9c3c8444f8852 0x4f4364883314e6) (w 0x8bc15b86bd0e16 0x960d58025042e 0x13a40ff81d10185 0x56404f80150ba2)) (q (w 0x28c27480c2827b 0x9438889528357 0x2fbc192841a83a3 0x1edc4dd41ff846a) (w 0xade194841a854f 0x18fc01282a703a1 0x74633b8a9a804b 0xa9e18883150f0d)))) (q (q (q (w 0x15ee33982990c45 0x181e0128711129d 0x184e194824b0835 0x1e16647832517dd) (w 0x6400780151031 0x19d43814791933e 0x12ac4c185630f22 0xf6c51486dd147a)) (q (w 0x181c4d0870b134a 0x2c40604025804a 0x1e56008807d0c0f 0x1ede012870f12b9) (w 0x14ea3dfc6ad0e11 0x74461b47d189fa 0x276c4e8890f15ea 0x1d6c63480ca83a3))) (q (q (w 0x10de54d84368fe3 0x7425b0c6770e05 0x944eb89a30f6e 0x1ede322869283a3) (w 0x2dac56a84130532 0x173c5e2891b0dfe 0x2edc1bd815d0b92 0xcfc1c28ae50f0a)) (q (w 0x2b8a5b5c9d1121e 0x1fc2614c46d0246 0x1a6440a849d093e 0x191448d8663183e) (w 0x19d433786e3138e 0x1c1c3828bef0cd6 0x1d44de863d121e 0x16944eb8b6b128a))))))))) (q (q (q (q (q (q (q (q (w 0xab23f8c993061e 0xa3460f8c2b9636 0x30b6335866f138e 0x26f431e87f10e0e) (w 0x16945b5894500ea 0x944eb81d11346 0x1d5c3e4846c8fe3 0x21cc0bc84e11867)) (q (w 0x10c446c824b0246 0xf6424c8c6d18c6 0x15f44c988b909fa 0x166463144998ae2) (w 0x1bc2620c3d90496 0xb3416786030d42 0x211440186c105a6 0x7b40d387808d43))) (q (q (w 0x1c8c18d83fd0f1e 0x138426d84df0d42 0x1da43fb82f90bc6 0x5e43a987510eaa) (w 0x1fec2f141a78246 0x21cc60f84e11026 0x19bc20d89c7047e 0x2fbc38383d70cd6)) (q (w 0x12640d388d90ba6 0x273c486890f061e 0x26f431e840312fa 0x275c5b5894500ea) (w 0xc9418f8bdc834f 0x246c228862883db 0x1c0433186ad0dc6 0x264a17cc90f17de)))) (q (q (q (w 0x2eac29386af0a1a 0x246c25384ab0e06 0x1a5417c85c90b9e 0xa1414684d9138e) (w 0x1c6c3fb82ad0bc6 0x30b40f687570eaa 0x1c1a17cc90f0c7a 0x5e409188d90ba6)) (q (w 0x30b40f6849905f2 0x26f431e890f034e 0x275c5b5894500ea 0x276c1ed8c36834f) (w 0x944d187f1034e 0x10d423441a783a2 0x181456e82aa83a3 0x31ea17cc5fd051a))) (q (q (w 0xaaa18dc3d90222 0xca464c4499851a 0x307c25f86148a4f 0x1d5614685fd0c62) (w 0xffc3368273158d 0xdd460f82ab0676 0x27d4539871b0fde 0xa3409187510eae)) (q (w 0x188418482c88f1f 0x198435686e10c4a 0x3192312c6fd0df6 0xf6427e8c631882) (w 0x120c04480c28fe3 0x161c09e80a309d2 0x13f463187f11882 0x309c1ec89d1121e))))) (q (q (q (q (w 0x236443989930652 0x85c11688b912ba 0x69c1048223045e 0x9601289a313ae) (w 0x10f209ec389182d 0x143c28881a7894a 0x211600580ff0fe3 0xdec33b815d0539)) (q (w 0x274619f870713c2 0x2742563cb7902f5 0x274659886410712 0xe245648adf0501) (w 0x2a6c33086f89593 0x16c0af4b6b8592 0x14fc42285350a66 0x5a449a8b7989fa))) (q (q (w 0x11a2613c02513a2 0x44c3e485110862 0x11040bc842b0eae 0x14d4299811902b2) (w 0x30b627e853f108a 0x238c31e8c27126a 0x9403a89d11276 0x1b442948aea93a3)) (q (w 0x1c3c4a34c278712 0xd6435c86dd186f 0x3c21e43598a22 0x1c3c51e89469883) (w 0x129c252850f06ba 0x19042ff83591882 0x17242e78c171572 0x24bc27e853f1282)))) (q (q (q (w 0x14442528c4086b3 0xd6449a49418a1e 0xd6601289d1184e 0x116c4e8c6750e0d) (w 0x5642998ab90c82 0x14d40b4836b16f2 0x188a621c4fd0a7e 0x190433787010d5a)) (q (w 0x1c043568620989f 0x1904627866f0c3a 0x314e3d48814989f 0x260c62ac70f1329) (w 0x5e44fb837498af 0x946218c5693ef 0x18f46168b789887 0x310c4a988e7129a))) (q (q (w 0xdac03a802502d2 0x1c843ba4c4386b2 0x1de63bc840c8e43 0x99464b8add0c09) (w 0x48c4fb4add84be 0x317e2e988ca98af 0x144407084091689 0xfe462f84fd0a7e)) (q (w 0x543278a3c968b 0xd74320859708b6 0x132c60b8ab90b6a 0x144429b85630e1e) (w 0x317c27e853f0a1a 0x2d144fb81190246 0x143a327c63d0862 0x303a5a2c4fd0a7e)))))) (q (q (q (q (q (w 0x1d6456081790882 0xab41b6877d0f9a 0x317c31e84fd0a7e 0x2d121b6c3f90812) (w 0x5ec0708511034e 0x2456087cd0eb6 0x190422084cb08b6 0x13f429f8ab90a6e)) (q (w 0x27dc08c812318be 0x69e012864f06da 0xfe41b6c5d311a1 0x27dc091836c8c9f) (w 0x2b9a0d3c1a70c9e 0xdb64c58641156a 0x17fc36e8a891281 0x270c4e485c90b9e))) (q (q (w 0x14fc60b8ab90c82 0xa34387836d09fa 0x69e01281a7050a 0xdb653987550f1d) (w 0x5e4320875112aa 0x239464f81231572 0x254c4a6863d12ae 0xd6403a8025034e)) (q (w 0xfe462b41a79886 0x172c2e885ae86b3 0xa3461586148c9f 0x235a4e1c6310bfa) (w 0x2de2544c90b185a 0x5e209ec169027a 0x2b9e1568ab58ef6 0x264454481e50279)))) (q (q (q (w 0x940d3807515a2 0x1bec2cb8014827b 0x2504089835d0ffa 0x276436e85c90b9e) (w 0x14fc422870f182e 0x2734012899109fa 0x4f609e81a712b6 0xb220d3c23f169d)) (q (w 0x105a544c325063e 0x23c45f783d7064a 0x9ac133836096f3 0xe4c60b8b78981f) (w 0x1d425bcc025027a 0x24d21b6c17906da 0x309e1c98c17184e 0x262c62f812306d9))) (q (q (w 0xdb64c488ef131a 0x309a615c6b106c9 0x18ac60b807506da 0x4f41c986cf0c82) (w 0x105a1b6cb79004a 0x305c4c84b799512 0x9409e8393184f 0x130c05f413d86da)) (q (w 0x14cc04480330146 0x161c327843d0b5e 0x4442888b45094a 0x6a1b6c4fd0a7e) (w 0xda2327c1110226 0xdb44304c2d87b2 0x305c1c98aed118a 0x8b410b822f0412))))) (q (q (q (q (w 0xdb4117894c86db 0x232c0d388669887 0x21c262bc8f1131e 0x315a632c9cd034e) (w 0x8b41b68c430726 0x4f6012813d042e 0xdb61b382e703b1 0x273400c80150ff9)) (q (w 0x315e07f842a9887 0x193a633c34106cd 0x161c245464f81fe 0x1ae2635c01b0856) (w 0x194c2ff4c6f8bfe 0x194e60883628bff 0x30464ad870f13b1 0xdd2624cc491479))) (q (q (w 0xecc5bd4c718232 0x156439c809a96f7 0x175c27084db09be 0x7c422084cb08d6) (w 0x313c33785a50c4e 0xa2c3b487c91336 0x1d5c142828d050e 0xfe40bc89f70ea2)) (q (w 0x25942ec88cd0246 0x26e03a822f133a 0x78a0f8c6751575 0x1c3c4d24559811a) (w 0x28323b4c13d0e73 0x1e4455dc65f0b2e 0x1da44c185d50b9a 0x253c59889370136)))) (q (q (q (w 0x154401289990c7a 0x268409e81690bb2 0x26e01286cd027a 0xcfc54c816306f9) (w 0x28406147698712 0x10c417c4c738642 0x4f439c894e98eb 0xe245ed8ac88e73)) (q (w 0x28f434187029593 0x1ce436e8b611536 0x4f404d88f5133e 0xd8a04dc13d1342) (w 0x2ba239cc11107a2 0x2f6c56486f905d2 0xd9a564c3890dba 0x1b3a63ec2e70d6e))) (q (q (w 0x9404d8c7f8726 0x1da407f81609903 0x2b941bd81f500b2 0x2edc36885510f0a) (w 0x267c2ec8169067e 0x9404d839311ea 0x31d42894769827a 0xd8c1b486b704de)) (q (w 0x261445783d90222 0x31d636085710afa 0x1062641c1231199 0x82411188af07b2) (w 0x2de61638b789913 0xa043ad8c6906c9 0xa7c2f180090ffe 0x7dc4348a2309c2))))))) (q (q (q (q (q (q (w 0x10743158c75034e 0x2fbc2d283cb1512 0x19dc38186b107ae 0x23d44cf8b7915aa) (w 0x322403a86411336 0x32043b489370726 0x4f401289990136 0x12cc3c78178834f)) (q (w 0x69c46685d70246 0x2fbc33b87030dc6 0x24dc5bc83d715aa 0x19044cd80750ed2) (w 0x267c2ec8c810c56 0x26644ce88f311ea 0x4f404d83931912 0xf6c5bc41a7804a))) (q (q (w 0x267c0d389a50ed3 0x26c1c9813d11ea 0x9609e89a1004a 0x18020d3c07105a1) (w 0xb4636084330cb2 0x10f2300c4410a65 0x19b43074659894e 0xfdc148836e8f1f)) (q (w 0x288e1498372933f 0x12e625c84b50c1d 0x11925bcc8210cd9 0x30a634c4230842) (w 0x14ca63ac0c5005a 0x48c5794c818b92 0x188430e862295e7 0x3226266845a8c3b)))) (q (q (q (w 0x3c2154c8b8c32 0x14442c5857f01a2 0x1162646c05b0a1a 0x323e02d84cb0a62) (w 0x20f2648c5470da1 0xb404c4c998ff6 0xe02016c0c3018a 0x1c0a04cc2850232)) (q (w 0x14c0584c9b8d02 0x153c3684ca189a6 0x32962c685149947 0x10641e78a890839) (w 0x32be33781ec9953 0x116a658cc8b0e01 0x53c29a4cb380a2 0x105c3428a3c996f))) (q (q (w 0x32e657a867717ca 0x1f4a65dc0790339 0x29dc29b4cbd8886 0x132c22d4a77829e) (w 0x66a660c535197f 0x330e03b8239028a 0x672662c03d0501 0xa02663c197009a)) (q (w 0x332e1b28cc995c2 0x2772666c4ff0a25 0xc0c05e4b6d96da 0x13f429b4ccf8142) (w 0xdec1428b1699a3 0xcfc58a8aea99a7 0x1b745ed86fa99ab 0x58402680c099af))))) (q (q (q (q (w 0x7d4294825b1942 0x336622385229943 0xa6433d8be906f5 0x337602c829c99b7) (w 0x337e1e683231551 0x33861f0859b1439 0x27f408f81290e51 0x105a671c7d308f6)) (q (w 0x28c430742e385c6 0x28c430a4ce58a46 0x33a6218850c99cf 0x2d8a558ccdf1561) (w 0x8d420c8707060a 0x2f2c55f4cdf9552 0xa72675c7070e0a 0x1ac45e5837b0c36))) (q (q (w 0x33b636787050e0e 0x2d32677c53d14a5 0x1c1a5a6c7dd14e6 0xc0c14e4cf1860a) (w 0x33d63e1846a99e7 0x302a67bc58d0df9 0x5746684c0b84ae 0x7d40fd81da99f3)) (q (w 0x984131836e83f7 0x33f6095852099f7 0x13c4233807110c5 0x119e210842309b2) (w 0x30f603782131879 0xca40d78863118e 0x33fe4ba88eb1512 0x2582680c9f51065)))) (q (q (q (w 0xec2874d038a7e 0xd0c1584d058a1a 0x5d2683c36906c6 0x341c2894d09845e) (w 0x343608883d91a17 0x107a687c54912c1 0x31144b84d1181a6 0x108c31589790c82)) (q (w 0x1c1a689c811084e 0x4246884d158cee 0x345e2a589609a23 0x25c268cc54b143d) (w 0x20cc3644d1b8c66 0x1c1268fc7dd1a3b 0x1c02690c5690ada 0xeac17682c90cee))) (q (q (w 0x25d447586fb0dee 0x25e42b385690ada 0x349627885f49a47 0x285621284231429) (w 0x1bea693c6bd12d9 0x1812694c3ab0b2e 0x1c444a44d2b8c76 0x317662e87e49a5b)) (q (w 0x34be50a85ad026e 0x25a2698c3af0e09 0x34d64a48d338e22 0x34de27e8541141d) (w 0x27fa69cc70d1301 0x8f40dd4d3b8122 0x31742924d3d8492 0x148262ec4250846)))))) (q (q (q (q (q (w 0x11a269fc4250846 0x216c4bc4d418c7e 0x34442a5870d1302 0x25844a48d3511d6) (w 0x350e2e187069a6b 0x16344b04d458cea 0x107a6a4c9811a8f 0x13946a5c019001e)) (q (w 0x352635d8d489a9b 0x13262fb84c90409 0x353e1d583d9037d 0x18ec3648cab0c09) (w 0xda4137896d0d7a 0x344421384211a9e 0x1c2c4b44cab8722 0x260411d81970a96))) (q (q (w 0x27ac1d583db037a 0x32ac06b80db06c6 0x35024f5cd110722 0x34aa655c4210846) (w 0x1afc213842104ee 0x34ae41a86c89a23 0x25b46888d419006 0x27ac48c86bf0c7e)) (q (w 0x27ae69a8d2112c2 0x19ac337860f12e1 0x18fc4bc85a50e0e 0x108c2a089650a3a) (w 0x29cc3ee8427084a 0xf8437e4d119066 0x344668889609a6b 0x18a26a8c23b032d)))) (q (q (q (w 0x6b44544d538cf2 0x109c2118c449aab 0x35661f086fa9aaf 0x33f26a6c4eb1a99) (w 0x321a68fc63b1a3e 0x18ec364883d0f96 0x35764b68d271ab7 0x1c1a6adcd5b12d9)) (q (w 0x35744424d5f8b8e 0x175438349eb93d6 0x347c4b24d5d8cea 0x347e21284230a7a) (w 0x25826b0c3df0df1 0x35544634d638a7a 0x347e68f896c9aab 0x2fd462485d5001d))) (q (q (w 0x6ec15f82c50756 0x1b744ba88eb037e 0xf545b089789acb 0x1b746b2859b0df6) (w 0x359620f897511d6 0xfa6213842107d1 0x25826b3c4bb12f1 0x25826b2cd211aca)) (q (w 0x139c2fb4d698b36 0x35b6398880a9ad7 0x33f4500ca0102e9 0x1ea6b8c12b1adf) (w 0x105c20c81990176 0x27a205dc3970a9a 0x24644b280eb1402 0x8442118363182e))))) (q (q (q (q (w 0x132c29b4d738246 0x35de29f8d758a6a 0x1d443ee89e912ca 0xe4c48c80eb02ea) (w 0x2ec44281231ae6 0x108c2c689690422 0x6cc46388a912c2 0x374069800b036e)) (q (w 0x12ac00c80db01ae 0x9540cb40bb92ea 0x91c11d81bc836f 0x25924f4c3970832) (w 0x90c2d08c171ae2 0x73c45481bd01d6 0xd8c20c89190412 0x221425584250846))) (q (q (w 0x14fc29a41cf93d2 0x88c50085209ae3 0x25a2500c4250846 0x4ac0758a011a8e) (w 0x28046b488a89403 0x351e6818d749403 0xe4c48c8a0112ca 0x2ec4f48885039e)) (q (w 0x1bec37c84ab0032 0x35c06e80d312ea 0x2d144b040bb81b6 0x35c06e8d46839f) (w 0x73a4f4c9750032 0x165c4b041cf81a6 0x28f20e7c9e9039e 0xe541b149e98956)))) (q (q (q (w 0x231c2ea87049403 0x19046374d4787f2 0x31be4ba89790d9a 0x355610e82291aa9) (w 0x31be06d80dd18dd 0x24645008b031109 0x1d6c3d48371066a 0x35ce2a689609ad3)) (q (w 0x1f946b4812b110a 0x15342d086fa9ad3 0x6b46b48cfd110a 0x25a46aa8d2f118e) (w 0x351c0cf84250846 0x36c624801918de 0x31bc687897501a6 0x2ec4a481cf12ca))) (q (q (w 0x20b43cb83508177 0x20b61c9836281b7 0x2584637c5971689 0x35561cb8c909a8f) (w 0x1ea05dc6dd0175 0x8ec20e81930646 0x23ac1f08397037a 0x260a6b4c3ab12ea)) (q (w 0x34c6b9819703e6 0x10f428841f381ae 0x1bdc4b0854d0b2e 0xe541f582ed0dba) (w 0x34c00581ad03e6 0x28520f9c3ab01ba 0xcd44a587a70fc6 0x231c0de83e71232)))))))) (q (q (q (q (q (q (q (w 0x7ce4a483ab03e6 0x626bcc64112f1 0x14d429b84cb1a8e 0x35a40f989650a8e) (w 0x374069800b12ea 0x2f8a0f9c0bb01ae 0x2a6c48c4d479a1e 0x1d6c68480eb1ace)) (q (w 0x1f94095897511d6 0x22a46a3896919fa 0x351e4b084250846 0x8542a48d2f12d1) (w 0x74c463850f07f2 0x25944b08d47035a 0x374069819f039e 0x108c1118d6e839f))) (q (q (w 0x2f8a697c12b084a 0x25a44b08d478a92 0x62697c0eb1a5e 0x25846b88c6f0ba2) (w 0x6f448c8d2f12ca 0x25241f083db1152 0xeac0f98885039e 0x34c06e80d70176)) (q (w 0x348449889751aca 0x144205dc9eb12fa 0x143a069c50f094a 0x153436841cf93aa) (w 0xe5c387894883e7 0xe5c36849d583e6 0x26026b2c54d1a5f 0x27ac4be80bb13aa)))) (q (q (q (w 0x359e1a5839893ab 0x33f43f087c9190d 0x35a26b7c9651ad3 0xfa26b4c4250846) (w 0x2b0448c87c51006 0x108c6b480250c7a 0x35a64b686c10842 0x26026bdc45113d9)) (q (w 0x2ec4ea88851ad2 0x355a05dc9691262 0x23ac5f749d58c6e 0x35f6335860e9ad3) (w 0x353205dc0bb12c1 0xafc5f74d4d92ea 0x17dc53d8249037a 0x35fe4bc88eb1a9a))) (q (q (w 0x36062a783970da9 0xfe409b87b51415 0x171c2df88c712ca 0x1ed62d284250846) (w 0x153c1ca89191afe 0x153c69089310da2 0x35fe4f5897d0176 0x25241cb8b5312c1)) (q (w 0x2ec4f5897d1afe 0x360e32086cc9aff 0x1094211812b0a49 0x361e33789789b0b) (w 0x107c0df858f1a09 0x258427e8bd101ae 0x36262a185bf1a62 0x108c40987e319f9))))) (q (q (q (q (w 0x355c4b84d8b884a 0x25946c58d799af2 0x35ba6c4c62b1b12 0x108c6c486cd0a86) (w 0x35fc442896d084a 0x34844f5897d0176 0x9042fb40bb9262 0x218c57984f1118e)) (q (w 0x190c40a83190f52 0x18246ab828d1386 0x27ae4b6862b0846 0x3486299805b0a69) (w 0x11a43e18a731af1 0x24c4210842300ea 0x17fc5924d578c56 0x540698105037e))) (q (q (w 0x14dc2b4845708a6 0x151c4b084fd1a42 0x25d46ab8885029a 0x199a6abc0bb0022) (w 0x114c29c4d6f894e 0x16440dd801502b2 0x34826bcc0110b2a 0x1b326bfc4fd0a7e)) (q (w 0x355e6ab8d039a06 0x1b326c4c4c50029 0x16429b4d8b8a86 0x363e27589789b1b) (w 0x25226c8c4e512f1 0x8241278c5d07f2 0x313c4bc4c5d826e 0x108c6898b7c9b27)))) (q (q (q (w 0x364c2d286cd084a 0x2df66ab89651262 0x18726c9c2370be5 0x361c6cac7030d5a) (w 0x221467e87e11a26 0x259421284231ae6 0x2df64988d5716fa 0x17ba689cd0f12d1)) (q (w 0x365e26c8d878b4a 0x15a426284eb0029 0x8126ccc5f30bf2 0x366e0088d3d028a) (w 0x8241208ac510c5 0x36746c885f69b3b 0x108c67e87e50eb6 0x221409585c5084a))) (q (q (w 0x6ec2e280a91b36 0x25842c5858f002a 0x344c00889750ace 0x36644bc4d9192d2) (w 0x1f943ad8d9d1b37 0x25d4211812b19fa 0x8f46cd4d9d884a 0x366e4ba8d9d110a)) (q (w 0x70416283af1935 0x17e46cc8569098a 0x13d264dc0110be6 0x6e42f782bf17de) (w 0x94c24284810ad2 0x34f64758d3d0492 0x16942b48c5d0375 0x25e262ec8c7033e)))))) (q (q (q (q (q (w 0x367e2f78d9d88ce 0x33f43f087c918ba 0x366c64d8d3d110a 0x10944ba84231b22) (w 0x259468989690022 0x2df44988d570176 0x10942118cfc98bb 0x3141708d689937)) (q (w 0x25e404f8239017e 0x1694463888510c6 0x326c26c84e100be 0x119423489dd142a) (w 0x275440987cb0fc6 0x108421284230c6e 0x24c46ab89650176 0x285662e8b7d12e2))) (q (q (w 0x2df619a86c306a1 0x6fa62ec3bd06a1 0x2c72689c6e10ada 0x34f627e8541020a) (w 0x17540df8d290029 0x34a636e80110ad2 0x355e2b585670a1d 0x6ec1d585671439)) (q (w 0x1c2c4c08ce10372 0x338469489829ad3 0x25d43858d691302 0x1c2c4c04d298022) (w 0x34b469489609ad3 0x34a650a897d0176 0x1bec1d58d23037d 0x2ec008858d1a26)))) (q (q (q (w 0x348e4b08d2912d2 0x17e42f984a71b11 0x143c65286af0dee 0x25842a581051aae) (w 0x165405d89750492 0x34b669489691a46 0x1ed44b08d1f0bdd 0x119c52b89190d7e)) (q (w 0x1f242ca89790dba 0x108c2128cfd0fc2 0x295e1f08a1c88cf 0x34b444284671292) (w 0x28544be8d230b2a 0x119e69489691262 0x347e2b485c10375 0x540ac80a90409))) (q (q (w 0x35e42f685910376 0x2a60088d1f0ace 0x344c0df83ab0df5 0x344e4ba80a90022) (w 0x25d405483ab1439 0x344c2b58bd08153 0x4405481b902b2 0x358c4b240a99ac6)) (q (w 0x34a44b484671a27 0x348e3578d209a3f 0x16542f981cd0df5 0x25940548d1f1a46) (w 0x2ec694896908ce 0x259469489690b7e 0x2ec437e40a988ce 0x119e12a85f2839b))))) (q (q (q (q (w 0x2f4268fc14d0a69 0xd42696c4fd0a7a 0x2a469c4d57866a 0x32aa69cca1512fa) (w 0x2a1e31f86c9150e 0xf1c4544d7980be 0x258419a8351020a 0x66c07083911232)) (q (w 0x34fc4b24d89832a 0x362269fc119029a 0x1cc43ee8d3f1a22 0x18fc364883f1066) (w 0x1aec6bc82550d76 0x29f62b48a7c9a23 0x25e43f2875b19fd 0x10942118cfd0836))) (q (q (w 0x74c6364cff8756 0x23ac4bc8d991512 0x34fe0d7824312ea 0x17dc345c68b0835) (w 0x6fc2e387070756 0x90c69f8a7d12f2 0x1f246cf4d3f8022 0x218c03881790eae)) (q (w 0x15a42b38a7d04ae 0x231c45481bb0416 0x35e62df8d309153 0x29f40e08cff12ca) (w 0x231c09188a9049e 0x344444280111a7e 0x2a44c08d391292 0x25f405d8d2912d2)))) (q (q (q (w 0x344a454c931142a 0x17a40dd81c119fe 0x18cc5404cff8ad2 0x19bc6ce89710f86) (w 0x159c38085f50cd6 0x108c6bc81c10ada 0x3672540c979084e 0x163c3f085f50f92)) (q (w 0x2a044b2855319fa 0x221467f84250846 0x1b22540c24f12fa 0x2fbc4bc4d139a36) (w 0x33fc54081b9057e 0x344a540c88511d6 0x171c38388330cde 0x259467e89790fba))) (q (q (w 0x1aec21284230a7a 0x33fc6b1855299ff 0x22a4540897d110a 0x260469c89491a22) (w 0x25f469489690152 0x24c405d8011142a 0x2ee2e385f48153 0x33f43ee883317d9)) (q (w 0x108c4b0853d12ca 0x22a66938931084a 0x22a64548d171109 0x17e250ac0151a99) (w 0x1364442886304a6 0x32ac634807500e6 0xd0c28280de9503 0x17ba06fc14301ee))))))) (q (q (q (q (q (q (w 0x18ec3644c698b7e 0x33fe280850e9957 0x1b2441e87cb1501 0x22a44b686bd0c72) (w 0x95438689489503 0x34446ad88849a23 0x35244b0858d1302 0x546a54d119502)) (q (w 0x13944ba8a149a27 0x346e2bf8960942b 0x344a693c49f1429 0x169428e89651706) (w 0x15fc2c58d270bee 0x32ac41987dd12c2 0x25d42118d1112da 0x2a046a488a9084a))) (q (q (w 0x2a064ba8d129153 0x2a02688c58b12c1 0x22a44bc4d138b86 0x16e4371856e9153) (w 0x258405484ff1a4f 0x131426387068153 0x34e62df89649a53 0x1bda69fc49d0bf1)) (q (w 0x1274250850d0d5e 0x352e12a85f69a93 0x1b426a6cd110bdd 0x1ed44a44d5b872a) (w 0x356c48c85f904aa 0x1b423dacd4d1a22 0x8245814d638726 0x1f943ad8d110bf2)))) (q (q (q (w 0x1ed44428d850256 0x25c23dac5a51a72 0x3532688c64113aa 0x22a44be89310f6a) (w 0x344e2dc8d128f6b 0x2524366807513d5 0x27ae1ca8393110a 0x25b44ea8a75155d)) (q (w 0x108468989eb1232 0x25e46c18971084e 0x24c4454897d0f6a 0x1ed6454897d0da2) (w 0x3482054cd1b0151 0x3e420f49d58a06 0x2a450a897893d7 0x343c3da8d8f0f6a))) (q (q (w 0xd3a054c8a912fa 0x4244f547b5877e 0x2abc6ad89189153 0x24c4688880f1006) (w 0x10844bc896d084e 0x28560828b4493d7 0x27ae4f58b2f12c1 0x27aa681cd0312c9)) (q (w 0x23406349eb9ae6 0x1f24643896c9a1f 0x22144988c9b0fc2 0x3442643cd0313d6) (w 0x1d4643862b101a 0x25e449884210846 0x2bd2406c9eb110a 0x161454089318cea))))) (q (q (q (q (w 0x27ae4b08a1d0b2e 0x25a2643c45b0a65 0x20344be80a91ad2 0x27ae4bc89eb1937) (w 0x1b744f58b6117c9 0x23ac388894912f2 0x25f4054896912ea 0x294a054cc9b101a)) (q (w 0x14d2406c10b0a82 0x1b745af49eb8a06 0x25a42d688c694a7 0x2a241a28b84918f) (w 0x25d4475841d195e 0x8e44634c9b8152 0x2e5c29048c784a6 0x2e5e21284230d92))) (q (q (w 0x9541c58c9b12f1 0xbfc3364c9b8152 0x260465c89489a07 0x25d4475870b0e22) (w 0x7cc4b04d1192f2 0x3446688897d1a27 0xe3c4a4871112f9 0x34460548d110716)) (q (w 0x344e054838f1a25 0x25a43868c9b1291 0x344e689897d1a22 0x258468dc58d0a19) (w 0x344c4c08d1112d2 0x2ff432f8a809a73 0x25842c68a0d09fe 0x34444b489791a72)))) (q (q (q (w 0x2832689cd131302 0x345c6894d398b1a 0xd92688cd1112d2 0x14453b4d138216) (w 0x1c344be4a77809e 0x2a41c5838f1292 0x353612a84189a2f 0x25f43858c9b12d1)) (q (w 0x7cc4be4c9b83e6 0x345c64d89490e1a 0x34ce2a58d329937 0x129c330896317dd) (w 0x163442d86f71152 0x1c444b489790dba 0x35a6688897511d6 0x34ce64d89811a66))) (q (q (w 0x28f26b9c38713c1 0x2f9416482e385c6 0xdf41c083450612 0x34cc4a4838b15ea) (w 0x2604054897511d6 0xe3c0f949759936 0x2a44ba897d1937 0x25f46b4898092eb)) (q (w 0xe3c0c48d171292 0x62605489750716 0x46435e8639172d 0x25d44b6814f12ca) (w 0x1cc4314b978152 0x1f2c2918469118e 0xfa440088090fba 0x67448c862b0d8a)))))) (q (q (q (q (q (w 0x25f42a68a991632 0xcc4b68189172e 0x24cc4b282b11152 0x4640a7814b0282) (w 0x1084475842312ea 0x6264b08d110152 0xa521f4c5c31481 0x13940f848098ee2)) (q (w 0x28141b941f188fa 0x3c00c87e890c7 0x3082454c98f002a 0xc841648abf07a2) (w 0x41c3f448c7864e 0x4043f4497581ee 0x2340ed40f581ea 0x152436641018b26))) (q (q (w 0xe240888364931f 0x8bc5484a41867e 0x2e5e121841a9523 0x3c00a8019104d) (w 0x18cc4e24895912a 0x345e35f86c89a23 0x4ac699ca0506e1 0x24a26b4c7dd13ea)) (q (w 0x242c54d83d515fa 0x3c6214afd939a 0x16642c389cd939a 0x23a647483509887) (w 0x3142640c5031901 0x1e1c3938c518272 0xc2c26a86809af3 0x97c13187b49b0b)))) (q (q (q (w 0x1d2c0ba47b58d86 0x2c5c51885228e97 0x3443d74d89888e 0x1b4256fcadf06c6) (w 0x44c4774d8f8712 0x2d4c4774d918f5e 0x19044844d998712 0x367631e88fa9b37)) (q (w 0x5e43ab871b0556 0x8bc12f826100ea 0x366608c8d9911ee 0x33b46cfc1f50839) (w 0xc0c02c838902c6 0x2a6412e890315aa 0x1d422389e682c7 0x58c29f88ee99db))) (q (q (w 0x23940b483890da2 0x3446c841639b32 0x16456f805902c6 0xcfc1bd8389067e) (w 0x23ba0b1caeb0712 0x21ec1c48adf83e6 0x111c30a416382c6 0x2ea26ccc26504c2)) (q (w 0x53c29b4da18a9a 0xdec02c837c9b47 0x3fc6654da5867e 0xcfc6d287af1b4f) (w 0x20fc3bf8c9c9b4b 0x36ae38688e49b53 0x24346d28dad870a 0x2f126d2c8ef02c6))))) (q (q (q (w 0x19141bd8299157e 0xcfc12e8ae10c8e 0x3694089800902c6 0x58c4868dad11de) (w 0x2f340f784368c8f 0x242419f890304ba 0x2f163238911086f 0xe146d2c71111c9)) (q (w 0x2f160b1890d178a 0x2834341c68315e9 0x191c488858d1212 0x191e4778bc511ee) (w 0x2442042c08502f5 0x29cc6cc4bc58e1a 0xa6447f86c91066 0x23ec35e863b06f6))) (q (w 0x278443d814f11e6 0x36b619f8163121a 0x2b742188b5b11dd 0x1af431d88f700ea) (w 0x36b447988fb004a 0x6d7c163121a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(18,99512312578073),(22,515044718053547161499015979150),(66,1697874653382606856),(73,544755581855044992760196268165),(75,108313439240333),(76,101167350997015),(77,864790640767713305),(78,16778977439),(84,1491011),(87,113260906021007),(90,36574286156359588261314568),(93,1013430876397371551),(101,990910129817288852),(102,1477237857751449625),(103,124824616366432827151122451),(105,972894631594926228),(109,302092432050332777926875299860),(111,968373436022988947),(113,3088743),(116,10330320812410021150725),(122,954849442934202502),(128,68009641239055374371422353),(158,968373432197234713),(177,136901480063011),(185,15975024496765919461384),(196,1253443),(211,12101532540045589946385),(213,72845418376549429549342860),(219,68010047216058627024666772),(228,703187724824897537175839735820),(229,837758051981418645),(230,76472860116369143634559136),(231,623989487689483388551901184148),(232,12101532542244747280389),(245,13134604256868827963428),(246,1085498365033455778),(247,139104395632813),(248,9298244509318241853647),(249,136903493353625),(253,67405731727066671241920652),(255,72845971855448227865419933),(290,7674552683927042113669),(320,11544076420),(321,12080947332),(330,10847144912193109417990),(334,126455515504774),(335,126456052375686),(336,139104060186805),(338,12101532540046328512520),(339,14905446628855839596578),(344,108312969494662),(345,1139543209090531382),(347,1085473625686147217),(349,262462633466178950501803245598),(352,72846562326915467196104877),(355,103366643876021),(357,13208337187768711176199),(360,13134644787616005505101),(365,126034501461787381667758092),(369,1139516821214789805),(370,66497856833787026402869393),(371,1351821),(380,287233524986002384268757860360),(397,959372835784401053),(401,8633945523490613641361),(406,8855513621806747746448),(420,837769598330101906),(422,1387141674136010772),(427,1116976830227611700),(428,19647073881740212246355976),(438,56826192044970959208398996),(467,1270082716897075218),(470,100067639189659),(484,309521885896220999690804895773),(488,8633927506343123763357),(490,9335106447525364908189),(500,139104395993295),(502,9298023808193998979227),(504,1135011022027219100),(527,80273342496835),(532,887298196832829572),(533,896305396087570564),(534,950348591616016516),(535,124804368744580),(539,1139511873076895779),(540,1459221259950268420),(542,13691822212),(543,14228693124),(551,534854480019540933231279915140),(556,117661570228358),(557,126457663250566),(558,126458200121478),(563,8302034753247350628505),(567,138551350992993),(568,9150670557827942711472),(569,1135044559480258590),(570,1139516270988992576),(571,869298644079050780),(572,1139516820879220884),(573,15053020595190753755202),(575,923326993851793540),(577,932334193106534532),(580,986377388634980484),(581,119860593524899),(584,1139516820879220900),(585,65893578449967793822720146),(588,10920940922625841201160),(604,13208337187768711651407),(605,16980517039),(606,307042075775525141743355133986),(612,68010268680582947822362774),(659,1085473625686139025),(684,66498484090639526938181777),(687,58035228545009892223819799),(688,126035018123768025208995866),(698,13134604256868827963460),(701,8892375605650314944687),(727,981897982156210240),(730,1135029716073283614),(752,999917328870326343),(767,1884387),(768,999917878962176071),(771,4219251282054889266484086431613062),(777,1085473625686122641),(782,1121527164670107874),(783,26297162157928486757777430),(786,5132046387553528947709637396234402),(803,128105387040803),(807,959366236432547868),(809,846777897163571333),(812,15906414724),(814,1085495069048963248),(818,138554573168844),(819,131957301805228),(820,138554371571884),(822,201218077605934),(832,1080995317645164718),(833,139104396091625),(837,8892407118750864081056),(841,1085498367650930864),(848,126035128849273411609174061),(853,15385134060406556999730),(908,14351864145614343290884),(909,3481897),(910,14499438098204019703812),(911,14647012050793696116740),(912,1337603177880895526),(913,262462633281657466569179283472),(914,107598678076773038303649797),(915,14942159955973048942596),(916,15089733908562725355524),(917,1126024165750956215),(918,463922444504588310),(919,3514653),(920,3547445),(921,15237258330353936097305),(924,579420320474669516182225436829),(925,215421213909605470835264708637),(926,1040432131183337622),(927,3514641),(928,1139543209761620032),(929,14352044320389790793794),(931,3252501),(932,163423802475829895813851561988),(933,36574286156359588261314580),(934,16175128798),(938,1612345298226110519),(940,3514649),(941,3547417),(942,4464634540571238801430),(944,3318043),(945,84930433299070833855250452),(946,131951664209972),(947,3547421),(948,76473450475217251330334882),(949,9298244507667832733726),(950,36574286156372233114869785),(952,3252519),(956,10957658747848140128288),(957,2433305),(959,3547433),(960,14499618272979467206722),(961,14610298719827390726178),(962,8892330548760434614434),(963,14905446625006743552034),(964,15089914065743839068194),(965,3187007),(966,1914087019458641928),(967,906280311455140562511805857838),(968,981902380337037398),(969,1261038134381191175),(970,34564106502593652871069165094060523652),(972,2531609),(975,2150098843603384418178676142686212),(976,10367592619970448998420),(980,3547447),(981,10920940886889431367685),(982,1053962173398220900),(983,80273342496803),(986,1387177409069359139),(987,9150670558927454314672),(989,3252549),(991,15973769438),(992,137455128600798),(995,2892105),(996,3481929),(997,3514697),(999,1818803),(1000,999917329072046230),(1001,14610298737421724516418),(1002,2150158270771006118241827568320546),(1003,3318097),(1004,12433582936723997425730),(1005,80273342496875),(1006,3383639),(1009,3514711),(1011,80273342496868),(1012,116558031536260),(1013,864771401797632064),(1014,1333122667527831577),(1015,11437229051169768464409),(1016,972894631594459268),(1017,1134987379439861884),(1021,3514721),(1022,131951194325124),(1025,3416421),(1026,968375087236669593),(1027,3481957),(1028,14647174191377277050886),(1030,990910129817165977),(1032,3481959),(1036,963850593599782998),(1037,76170185763930494244798588),(1039,819735405523927094),(1042,1035908187637710950),(1043,684627416702812184),(1045,972894630654935133),(1046,9187347846801680384148),(1047,1008886589873487968),(1048,810728206269186100),(1051,3449209),(1052,1126003273486491802),(1056,657604719426961424),(1057,8634116659177344827542),(1058,972894631594729619),(1059,120960977666261),(1060,8302007728900404797638),(1062,881506399539432153216383885332),(1069,76473450434697501013721236),(1073,103374594981762691779313686),(1074,1134992872366907445),(1091,107598678076773038304034869),(1098,981897982155882520),(1108,119860996194508),(1109,15385052987364913676341),(1123,596757827774519329196113895569),(1124,711649014467035166),(1140,3434472669205577010996348624683278762053255172),(1142,419247152002633912475140212974033052008454),(1155,828761849185075337),(1165,1117012568181407864),(1176,16980517071),(1177,7268841412844082880644),(1184,70730204200766575679750292),(1189,11437373174605322534943),(1201,1053966022829768839),(1203,1139548160584810669),(1205,1139548160786137292),(1207,9335133486168378351764),(1209,9335133488917157421204),(1210,954862637073735814),(1211,13909367482122682908692),(1213,1035926876180766772),(1215,1116972980930379896),(1217,2072798),(1223,136904768757973),(1231,11437445232199360462895),(1249,3800484181233130405896),(1254,131956026753228),(1256,16175055055),(1258,999919528296767623),(1262,1540287703718486098),(1263,828761848849604741),(1264,101167352160406),(1265,1265563178176659478),(1266,28412966809682178847457288),(1267,3579060201952221798408),(1268,139103053652156),(1269,999919528296767638),(1270,972895731106570438),(1271,1544791852162007048),(1272,1481735960290443286),(1273,886458763716739087168616841238),(1274,3383607),(1275,18740379517029239962648584),(1276,7564052382712138514580),(1277,15973728467),(1278,983027757818548724375484547076),(1279,544759509646406076895413289100),(1280,9187325324955051303060),(1281,28412966863725374375903240),(1282,1540282755446104086),(1283,1130524467246309524),(1284,9335115471769868869780),(1285,11437373172956055117855),(1286,16980476124),(1287,972895731106177177),(1288,56826191963905616159858828),(1289,689133764974657566),(1290,9187469458837173674137),(1291,93091568025196665124397081),(1292,11363568183911840456729),(1293,13208364209916567396422),(1294,16980345020),(1295,8117540287063797440665),(1296,9150310206077084893214),(1297,11437445226701466550279),(1298,1265568673117274120),(1299,869283249036984350),(1300,139102986444981),(1301,1013430876934242463),(1302,1013430876934512799),(1303,7969804170244596858910),(1304,2941271),(1305,2548021),(1306,16779190503),(1307,16980517095),(1308,31433842359558615108583432),(1309,13208918155969268826150),(1310,16980476092),(1311,84122639171612),(1312,9187437916045448609949),(1313,869298094524981415),(1314,11363739315200122454036),(1315,139104060145843),(1316,1085498914319466658),(1317,9335138000211822485666),(1318,959370087072440467),(1319,869295894964723865),(1320,3088693),(1321,16980386007),(1322,107598678058756988312379428),(1323,139102986444957),(1324,76473192157747075364536482),(1325,86321931657268),(1326,3416373),(1327,1139543210634739869),(1328,3468379737510031597590),(1329,139102516584605),(1330,9334881264245931221140),(1331,6641553030194527731764),(1332,954851641957023808),(1333,7895931627206777421888),(1334,725165861937872960),(1335,139102986403949),(1336,76472860125376343425933465),(1337,3383655),(1338,2941285),(1339,65289927187904617560219783),(1340,13171443699621292458022),(1341,1013428677374107801),(1342,1013430327178428571),(1343,70730462455180858096132256),(1344,119860593524803),(1345,1013416029701980302),(1346,7969862734086948462728),(1347,66528238657544),(1348,8892384591956164354210),(1349,1121512867863363608),(1350,1121498015665127448),(1351,2531625),(1352,711652310518341665),(1353,16980492510),(1354,83572547584009),(1355,869298644079460476),(1356,1121496924677243028),(1357,9335106447525834768546),(1358,959382182505381981),(1359,11363716799950899028004),(1360,1396170314471628838),(1361,1139531116677685405),(1362,1396149973036736550),(1363,62871706505693199774892168),(1364,869295894964723869),(1365,10920940921526195453990),(1366,11437373174605322559519),(1367,1603336999258325045),(1368,70729281719419661156851857),(1369,1085498367650955437),(1370,1337586683192983560),(1371,869298093920936096),(1372,136904768676053),(1373,139104395894989),(1374,76171219038350535755694252),(1375,138000387637410),(1376,1477236207812902937),(1377,8191196629828961018006),(1378,1261025489527685137),(1379,1607802660835196936),(1380,9335174026259391226018),(1381,810727104274112564),(1382,66497856896837421320347788),(1383,1477237857080344601),(1384,1966185),(1385,1261096408027660296),(1386,8633945525140149616802),(1387,990912328638914717),(1388,1391629878721413128),(1389,2924873),(1390,4280113054991763398664),(1391,136901546942499),(1392,828761849185280148),(1393,1481701871268839432),(1394,106115154485398),(1395,31433842368565814363340808),(1396,1121499673590669476),(1397,136901480063126),(1398,864776896871931929),(1399,1540314091997552710),(1400,139104395911375),(1401,11437274089914821238809),(1402,2072814),(1403,9187442420738211446838),(1404,6715326459403781218327),(1405,10367592616121956859924),(1406,9335133469123128008725),(1407,1396146124611698710),(1408,1396161517908705302),(1409,153933775577110),(1410,1540295399829979158),(1411,10330415389651463372805),(1412,1333121018595950600),(1413,990909030104334357),(1414,1333121018595950617),(1415,153933775577108),(1416,1126024165952250003),(1417,64383048328718116948459667),(1418,828762948696727687),(1419,1612345298226176038),(1420,1121523864859771033),(1421,2941225),(1422,9335025395928627650708),(1423,1134986279256596529),(1424,11437274089915827929119),(1425,999917878962200726),(1426,124258908332187),(1427,53199193175658590463164552),(1428,15973728443),(1429,7084252354570109820981),(1430,1121523865061073049),(1431,136904768659609),(1432,136904768413877),(1433,990910679572709445),(1434,972895731307806868),(1435,100617461948569),(1436,1121496924475875481),(1437,107598678076773038303895588),(1438,14228070505),(1439,1121523864859844761),(1440,113260906135695),(1441,1337586683192967176),(1442,1121517267924459668),(1443,1333122667527847961),(1444,1121520014622883892),(1445,963859941059395735),(1446,124825649627337670324174870),(1447,70729281719430106718666897),(1448,136904298913976),(1449,136904298897592),(1450,136905372786872),(1451,963857191877664901),(1452,8818597636552047034530),(1453,1013428127954141332),(1454,1013430327178879174),(1455,16779059415),(1456,16779190447),(1457,8633945525139679756445),(1458,16779059359),(1459,16912425077),(1460,896317493198864519),(1461,626473226634512921529914081442),(1462,886468435123296017398301769766),(1463,76472860084826352446095513),(1464,1544791851490902024),(1465,995397782700515474),(1466,65288783476258500376731781),(1467,72846414577303797871411357),(1468,215511728767022),(1469,139104999022653),(1470,11363757332347545362452),(1471,8892344075504450134176),(1472,8302007728900270194847),(1473,8892344072205848141984),(1474,8486331036855090684057),(1475,1071983720075149383),(1476,9224421502573895671986),(1477,136904835915988),(1478,1121528813870317752),(1479,869295894897680544),(1480,8781442908838572581009),(1481,1040432681274720431),(1482,8302039255196166979760),(1483,1013416031648350367),(1484,1697908742404227094),(1485,9224218816401005338781),(1486,1013431976379195542),(1487,107601666485341776270606372),(1488,66497856896837421320347796),(1489,138552693170293),(1490,131955757473863),(1491,1117016417209884792),(1492,7969952822025031950489),(1493,130857387475110),(1494,1477288986652835848),(1495,968391031027835033),(1496,8744770121815262077088),(1497,1013428677844189334),(1498,1477237857751433233),(1499,72846414577303799146496160),(1500,7121271975400583848096),(1501,16107118697),(1502,8523224525002509566087),(1503,1080963976730959895),(1504,13208364209916567281702),(1505,8191142586633432514705),(1506,138546585804835),(1507,9298023808193663434908),(1508,2048111),(1509,1076461478293684399),(1510,1139511873076871343),(1511,13208364209916567396390),(1512,1013428677844287638),(1513,131951059542065),(1514,7121271975400382398614),(1515,13208337187768912887846),(1516,11437373174605322436639),(1517,76473192018133288295506082),(1518,130853562056866),(1519,6494006103054195196039),(1520,1013416031379914911),(1521,9335065929974743187604),(1522,9335106449725394895010),(1523,9335106449725059252384),(1524,1949875),(1525,7969952822021810364549),(1526,25233924212),(1527,132506050724002),(1528,138554572218433),(1529,9297978755151536250903),(1530,122057469034658),(1531,1139516820946329760),(1532,8486322015906839584791),(1533,8892344075504718643407),(1534,1085491220020134095),(1535,7859263343234412232836),(1536,12080586869),(1537,9335133488917157421266),(1538,98964167532596),(1539,138546787590249),(1540,1139540462392541341),(1541,76473192180267822750122129),(1542,990909030103941189),(1543,103366442524835),(1544,138554572800097),(1545,66497856883338167377436820),(1546,131957301944485),(1547,136903627808952),(1548,2150190453584585897408795909439492),(1549,1139531664621764789),(1550,119988322814686348131360772),(1551,13208364209916567396407),(1552,9224218816401206665373),(1553,16778125407),(1554,162734700625955),(1555,136905305546936),(1556,257515709196756299360782983176),(1557,1130504673687797908),(1558,7121271974300132548756),(1559,3088681),(1560,16980304031),(1561,1265568675265019912),(1562,9150589481488167305336),(1563,1135007168165584950),(1564,139102986404027),(1565,887303695062114436),(1566,1261038134314082321),(1567,7084274891259944075280),(1568,1053962173398220997),(1569,1080985420899664029),(1570,13208337187768711561271),(1571,8117540287063797440669),(1572,139104999809212),(1573,9335169511116435325048),(1574,8117540287063797440645),(1575,136905372786910),(1576,1396163716932059143),(1577,2941239),(1578,138552692973633),(1579,64382642513860942950875268),(1580,1603345246266916899),(1581,7932964743439010234398),(1582,93091568047714663261249556),(1583,122609976639518),(1584,1613965),(1585,66498779337639292866658461),(1586,72542670448852050480717840),(1587,846779546430898324),(1588,1013430876934693072),(1589,4482939947130961613721524744781852),(1590,869298093987979421),(1591,9335174015816044224660),(1592,1396198901773951014),(1593,72845455265533977341075596),(1594,7674638256168252850309),(1595,1333122666856742937),(1596,1639378441399271473),(1597,869298094457921684),(1598,950362887616102541),(1599,136904768495797),(1600,120411020517574),(1601,7895918079571503816727),(1602,2072671),(1603,69521425955105635693084806),(1604,131407076188294),(1605,131407277514886),(1606,38884482953724090928020864300525830295),(1607,14966907031),(1608,136903627571353),(1609,9298127387684947132540),(1610,11437229051170506792998),(1611,162734700519432),(1612,3088737),(1613,136903493345433),(1614,162734700519449),(1615,1004420927289032734),(1616,2497987030166251831632300418811723147241472140),(1617,136904298659993),(1618,9335065929974743072916),(1619,13208337187768912715823),(1620,76473450475217251330179232),(1621,206716307144805),(1622,4464598511778985189412),(1623,1085494516742758562),(1624,1126028014847058054),(1625,126457663250569),(1626,13208337187768711766095),(1627,8191327264458147291289),(1628,9335137997463043375266),(1629,65288783381669163501232261),(1630,119687567256963715040862274),(1631,126458804101254),(1632,69521204589670402033369222),(1633,7969822189595405721735),(1634,13221855397),(1635,7969822190145161560199),(1636,6789217068525278101636),(1637,828761849185075332),(1638,990912328840544404),(1639,52896666541324006669254792),(1640,972895731307823254),(1641,108205650081585031507910743),(1642,1121497474567413895),(1643,76473192157744876743991458),(1644,1540287703718486038),(1645,127005942538415),(1646,126455515504791),(1647,70730351671120427786428573),(1648,139102516682909),(1649,465523892125557326400555437714272176775172),(1650,272378244514564324466885181462),(1651,12654934865557425012774),(1652,990910679573217349),(1653,8191183131675737817250),(1654,463924093771833369),(1655,1013430876867567764),(1656,14899617967),(1657,126455716831366),(1658,1855540226450571272),(1659,1139540463198052540),(1660,7969961830873688367239),(1661,170428463505443),(1662,12617964804669589348377),(1663,990910679572709523),(1664,3088695),(1665,201218077605927),(1666,990910679573217413),(1667,7268863942938726662278),(1668,10330613566177009647636),(1669,544758000333941088814342766726),(1670,544758000333963606812479692934),(1671,62871706577752443885592712),(1672,131956831363177),(1673,7859141737249454194841),(1674,16175055023),(1675,206716307046453),(1676,8302025742199402438809),(1677,9335065929974743187652),(1678,226507516444776),(1679,8191327264458147045511),(1680,999917878962176135),(1681,1130525566757953671),(1682,8892344075504718184593),(1683,1013430877135978650),(1684,1712335),(1685,228706539700328),(1686,123709488275606),(1687,136903694753945),(1688,14899699867),(1689,103374594981762692249214998),(1690,1139540462862344349),(1691,118211795476633),(1692,139104060448981),(1693,4462669916623847844076646281920645),(1694,1139528917520195737),(1695,8302025743848334467232),(1696,196270946680936),(1697,15973753039),(1698,16175079631),(1699,9335174021313602404500),(1700,9335043411976606326989),(1701,8302034751047790502041),(1702,1013416031648415897),(1703,8043649714781443809426),(1704,65289115531152180200521876),(1705,1040455772629680294),(1706,136903627645081),(1707,11363716799950899027988),(1708,1139548159443738781),(1709,136903694655641),(1710,16174932127),(1711,15973752991),(1712,1139548160517480621),(1713,136903694753973),(1714,136903493427353),(1715,864792845495762997),(1716,15237433991081979469849),(1717,8302034751047723122833),(1718,2924853),(1719,131957301747884),(1720,9187478466036428849302),(1721,100617461899414),(1722,972895731106570390),(1723,9187446939739324276886),(1724,3456759799952514301659015063176339587084730372),(1725,1040450275608510671),(1726,13208945174268498165830),(1727,1121518367436087431),(1728,1121523865665151129),(1729,136905372786904),(1730,131957436235919),(1731,1013430876934635615),(1732,3800484194429417340950),(1733,136904768757975),(1734,7969961829224420794503),(1735,136903694672053),(1736,815233455969320995),(1737,8302034753247350349981),(1738,136905171468519),(1739,1013430876933709905),(1740,1612345848116207651),(1741,136904835915811),(1742,860195),(1743,8228117152769424744599),(1744,9187437930889862357145),(1745,7969961829224420925593),(1746,105561237233699),(1747,7859141737249454055556),(1748,207264921444377),(1749,105561505865763),(1750,6789226077374470447128),(1751,55617340025851669486682147)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733713,get4 s2733713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6429084410c4d 0x366436488ff0d3a 0x1c6c3ee8a731076 0x36bc31f8c9d0eea) (w 0x2f2c4f081191b5a 0x58c4868647067e 0x20ee31d88fa8c8f 0xcfc1bd82971b21)) (q (w 0x191e32389e101a2 0x1b246c8c6bd11f5 0x243441d8dad9b52 0x191c1c3887b02c6) (w 0x20ee41d890c8c8f 0x94c0624daf82c6 0x42c4774db189e2 0x2a6c5e288e49b67))) (q (q (w 0x2434481825d15aa 0x23da323c64702c6 0x1c3438588e51a9a 0xe1c6d983629b6b) (w 0x5ea6dbc647067e 0x1bc1554db980de 0x106412b877f10b2 0x1b2447288f7107e)) (q (w 0x244435d870d0e16 0x36bc12f8261086e 0x24346db887b0c8e 0x3c3d7443782c6) (w 0x170c6d7c9630032 0x28744c185910b02 0x1c4438688f71222 0x191c0b1890d1206)))) (q (q (q (w 0x23941c2843682c7 0x1634406416382c6 0x2044308443791de 0x1adc1b246478f4a) (w 0x340668083729b6f 0x36ee13182610d92 0x2dbe12e8b6f11dd 0x23bc538c5c714e1)) (q (w 0x1dd44fa8bd9117a 0x643d74dbd84c2 0x158c3d7c00f002a 0x17dc2fc84d3095a) (w 0x94c2788db1018e 0x17c187831910b2 0x36f464b8c251212 0x2434472863f1206))) (q (q (w 0x23cc5b783950722 0x10de0b188e1086e 0x10de21b854b11dd 0x21ea5b7cda90d91) (w 0x36a631f84371b5a 0x260a6d6c98f11dd 0x2bcc45e8db18b8e 0x1d4155877513ea)) (q (w 0x21ec12f82611b3a 0x36f60b188e1086e 0x23cc6dfc12b06e5 0x36f4472839316a2) (w 0x1d4155877513ea 0x238412f826304c2 0x243421b887b02c6 0x21ea21bcd9d1b52))))) (q (q (q (q (w 0x36f61ca8da9804a 0x370621b88f70d9e 0x1e9e3d387591605 0x8bc6e0812b06e6) (w 0xe541c9887b11ca 0x238413182610d9e 0x370621b88f702c6 0xdcc3d2871b18ed)) (q (w 0x97c13182610256 0x23846e0862b1b87 0x366447f4dc182c6 0x371e4848dc58c82) (w 0x21ec56fc39515bd 0x36a26e0cdc11b93 0x23cc21b88f71922 0x23dc6e08dbd1b82))) (q (q (w 0x4f447b4da9886e 0x4f6479887b086e 0x20cc6c88cab11f5 0x4f4095837313ea) (w 0x23846d4890d10f6 0x4f6131826102c6 0x36926c8c69d0a3d 0x10dc47b813d0722)) (q (w 0x1da209ecda9121a 0x4f609e890304ba 0x239421b871111ed 0x4f66d4890d027a) (w 0x242221bca3711fd 0xe54648413d827a 0x150c6cd86cc9b4b 0x4642208bb29b37)))) (q (q (q (w 0x27d453983730c2a 0x2ece132826304c2 0x18ac5d9877518ed 0x150c6cd88ff0d9a) (w 0x58c470825f04c2 0x1c1a5d9c39510f6 0x23da6cdc66b0b4a 0xe5443d8bb30136)) (q (w 0x23ba04dc5170726 0x21ea04dc09b182e 0x98c1308ca31b7e 0x26c479816311c2) (w 0x1b3c3158dc69767 0x23cc5d987a51022 0x18ac64e4bb38136 0xdcc3d2871b1b5a))) (q (q (w 0x2ecc1ca887b0256 0x58c470826304c2 0x7ca5d9c09b11e6 0x4ac6e44da9872a) (w 0x366440a87a906e6 0x984484864111fe 0x18ac0b188e104c6 0x36fa6dec09b11e6)) (q (w 0x31fa6dfc26304c2 0x8bc3d34dbd9b7a 0x2b7c43d812b1b7e 0x2ecc47b8dbd11ca) (w 0x58c470809b11e6 0x243409e8bc48137 0x94442c4adf8136 0x46402f80730326)))))) (q (q (q (q (q (w 0x1ea43bf8373192e 0x23941c8826304c2 0x58e0b188e115be 0x24440c9c6bb0d91) (w 0x26c486863f027a 0x20fc6d9816290b3 0x26c486863f10b2 0x2dbc04d883a82c7)) (q (w 0x21ec09e89110d76 0x26e04d890d02c6 0x227a09ec21f02f5 0x3840828355078e) (w 0x2374361825f04c6 0x2cfc48641638136 0x36ea1aac62b0c76 0x100467d483b8c7e))) (q (q (w 0x1c2c47b44018f52 0x4640cb854b10b3 0x1b0c0f9890d1076 0x2394123809b11ba) (w 0x20fc09b84009077 0x243431f86c91b76 0xae415a883b072e 0x239404d88dd0d86)) (q (w 0x23941c58db4856b 0xae40f9890c8573 0x1e2c15a88e10716 0xf1c44f80f10e8a) (w 0xd4c1a788e50766 0xc0b481630f6a 0x2974477825f000a 0x98c04d88dd0d86)))) (q (q (q (w 0x18ac3768c588007 0x297412f834f0d9e 0x26c46e86c31006 0x1ed446e400584c6) (w 0x18fc5b741638136 0x1b0c00282b5921a 0x26c46e800310f6 0x141c682b4800b)) (q (w 0x239404d88dd0d86 0x2974001887b02c6 0x58e6ce8dc2800b 0xc43d800511c2) (w 0x1ddc6ce8c9c8007 0x18ac6e240058006 0xad62a689090d9a 0x203c477809b0736))) (q (q (w 0xae6001800510f6 0x26c46e86c30d91 0xe5c486839b8c7e 0x21ec00188350572) (w 0x36ac48642b9800a 0x21ec15c838f0716 0x20d41cd42b9800a 0x2d5447f439b8006)) (q (w 0xae4001880f1b32 0xe484839b121a 0x18ac0028b1910f5 0xae41cd890d0006) (w 0x19bc30e400391de 0xae61d98a6e800b 0xe6e25782ef0ccd 0x227a200c38f1945))))) (q (q (q (q (w 0x1e2e37d861d8b36 0xe5c470816310f5 0x24220b1c6cf071a 0x166c37d83d50976) (w 0x1d640bd80eb113e 0x26c46e890304ba 0x244436e807511de 0x2c2447d483b8006)) (q (w 0x2374130883b0efa 0x21ec11780750136 0x36b447b88ef165e 0x144a0b1c16311ca) (w 0x384599483b8d5e 0x2b7e64d88ee94df 0x23fc64e8b1b162d 0x98447d89090c82))) (q (q (w 0x2b7c43d81630c56 0xecc30e86fc95bf 0xd4c1a7865701d6 0x8ec472461d8c06) (w 0x101407088bd032a 0xd3c08c813700be 0xdcc64b8c2506a6 0x1ea43bf873119f6)) (q (w 0x237412f826304c2 0x2b7c470862b0136 0x1016477854d02c6 0x101440a82b511dd) (w 0xad604d88dd0d8a 0x1e8c52e88030c39 0x1b1415a887b1b7e 0x2374132825f04c6)))) (q (q (q (w 0x2b7c47088ef0136 0x58c31580031222 0x166c37d416391f6 0x23dc2a58a70856b) (w 0x23bc00189110e22 0x4dc45e8163121a 0x1016131826106e6 0x106c18783551849)) (q (w 0x1dfc398834f0766 0x26c46e825f04c6 0x10dc48443558476 0xd5441f86c90c5a) (w 0x244420288e511f6 0x243435f88ef0006 0x22f404d88dd02c6 0x98c1308373026e))) (q (q (w 0x18b421b435590f6 0x1016364890911f6 0x24441aa89f51066 0x58c48686bf0006) (w 0x24221aac09b11ba 0x1c44472838b1972 0xc488890304ba 0x24341aa88e110f6)) (q (w 0x13142fc435582c6 0x16e44818dae886f 0x187432f89088c3b 0x283457a898309a2) (w 0x24441aa88f70b1a 0x10121aac8ef0006 0xc4888a5d106a 0x243404d88dd0d7e))))))) (q (q (q (q (q (q (w 0xecc3c5440582c6 0x10141a9834f01d6 0x97c13183550dba 0x1afc001891111de) (w 0x26c46e8163121a 0x1632080048007 0xaac30284610c29 0x1e6c539871b100e)) (q (w 0x99412f82610f2e 0x58e04d88dd0d8a 0xef40708b1d113d 0x1ed41a783531222) (w 0x23ec47f86c502c6 0x98c55c862b0c82 0x13f404d88dd04be 0xc47988ef0a7e))) (q (q (w 0x10c4070851086ab 0x58c56e8353080b 0x23ec47f80750d8a 0x3554315864110f6) (w 0x23bc27e853f1572 0x97c131835511ca 0xc479809b11ba 0x240c3d741639212)) (q (w 0x1bdc2cb88ee86ab 0x173c2e483550cbe 0x242400188f30dba 0x198437e461d9306) (w 0x7362c881cc8f17 0x1ebe12984f10bed 0x24423daca5d1a55 0xf8452f461d8c3a)))) (q (q (q (w 0x22f625d8be490f7 0x18740b1870d1219 0x78c630851491c3 0x1c04337845a91ef) (w 0xd543718c8113aa 0x16fc2fb8b8309d6 0x23ba47dc00311e6 0xc47988fb0a7a)) (q (w 0x58c486861d10b2 0x1c142df885891df 0x243400188f30c3a 0x29cc51d48fb82c6) (w 0x13ac33187970d32 0xf1c47f8355069e 0x227c335866f0cea 0x16fc1278bef0e0e))) (q (q (w 0x99412f826304c2 0x243400188f30d7e 0x1b8c04d88dd02c6 0x23bc47d86e51512) (w 0x239412e89030c3a 0x58c486885911c2 0x2212001c9090c3a 0xe2466a409b8312)) (q (w 0x62627e8d7082c7 0x2f5a12ec10b12e9 0x18b45e7425f8c5a 0x98e35e8caa84c3) (w 0x3522132c4fd1aed 0x9340804355893e 0x18762c288468203 0x1cea423c6c5110d))))) (q (q (q (q (w 0x18b4656473b841e 0x221636e8c4890b3 0x2eda0f8c48703e1 0x242c6324487870a) (w 0x227e1c48cd6910f 0xbe2426c6c51099 0x17a465042f98c62 0xcbc15e833091bb)) (q (w 0xcc63188c1e865f 0x2372422c5011089 0x18ec4da48dd830a 0x1b1430248e18c6a) (w 0x1c8a472c5fd04ee 0x23be00183b9078a 0x24ba479c0751529 0x350447248fb98b6))) (q (q (w 0xe6c0f148ff8c5a 0x25dc68b49038dfa 0xb2c3cf49098d7e 0xd3c17b83a50192) (w 0x2a941b982a906a6 0xcd43d4877f0e62 0xd3a1d2c003051a 0x1cc41d282a9059e)) (q (w 0xe9614683350efe 0x329c18087210551 0x1c86198828d0c62 0xa416580c90e4d) (w 0x27d41a9860506e6 0x1ddc3ba8a5d1006 0xdac05483350d8a 0xa3431882770bfa)))) (q (q (q (w 0x841a940298006 0x2a419a8731074a 0x118430242cb86d6 0xaac1d2c2cb1016) (w 0x185436287870052 0x1c842fe828d0c62 0xcc43258277066a 0x1b141d240298006)) (q (w 0x185415583310c96 0xe962fe828d0c62 0xaaa390c27d06a5 0x1ae23cfc28f00c6) (w 0x129c37e490d8bfe 0x44c1ae843d1223 0x25446a38d1b0b1a 0x305c29f8883004a))) (q (q (w 0x25d64a78da509fa 0x1f2c2f784d908d5 0x2c5c39688130b4a 0x1d4223828d0256) (w 0x25dc6c7892e92ef 0x24ba4bbc5490b1a 0x279408c812b15d6 0x25dc4a88aed190a)) (q (w 0x111c4a9862b08ea 0x19044aa894d12ea 0x25346d4888300ea 0x165c2c285ae92eb) (w 0x19cc3388a9b0c4a 0x1f7443182850c4e 0x2554220875113ea 0x1d439689e502f2)))))) (q (q (q (q (q (w 0x11d4576895911ce 0x4ac4c78951190a 0x2cc44978ab9129e 0x1f74431447592ea) (w 0x11d4441462593ea 0xe543674475929a 0x148223ac97508ea 0x111c4acc4fb023e)) (q (w 0xd4c6b6860492eb 0x2a8430849778d8a 0x183a17dc2fb05ee 0x29c62fe8a3b888e) (w 0x1eb254ac12b02ed 0x1b7435c47ad9372 0x19841f286fc9373 0x16042c887ac9543))) (q (q (w 0x16e41768bee95bb 0x287437b865f0f5a 0x1b7447e83e915ba 0x16fc2a287ae95bb) (w 0x2c7608f851e95bf 0xdca599c4470a41 0x315a5b7cb1718a6 0x140c29d4bb38226)) (q (w 0x4c419e8372978b 0x307e0838cba97af 0x3de0a180f7032d 0x98c612c6251065) (w 0x344a62bc12b1893 0x67262cc10b1992 0x21ca62dc54b04aa 0x19ec3844c61844e)))) (q (q (q (w 0x325e38589d898cb 0x89e42b82271139 0x89c108821b10a9 0x18a43288b588437) (w 0x10de21b85f2844f 0x17d25acc5bf0a75 0x346a64ec4eb0b26 0x200c4264ca18a7a)) (q (w 0x13402885389957 0x4942d8851e995b 0x13b4273800e9977 0x49410a81789993) (w 0x23b600188ec99ab 0x1c6260cc0031831 0xc00347198006 0x1c76001871c800f))) (q (q (w 0x1c7a394c0030e51 0xc393471f8006 0x1e1e00187868e4f 0x1e0a3c4c0030f11) (w 0xc4fe47838006 0x1f5600187d493fb 0x1c8a153c003054d 0xc3a447238006)) (q (w 0x12f600184bc8e93 0x307215dc0030575 0xc6714c1d8006 0x23a600188e899af) (w 0x175a001c0031af1 0x15044d14ce38ac6 0x15344454cfb9132 0x222267dccfb0a7e))))) (q (q (q (q (w 0x26426a0c9850a8e 0x1e1a6a4c8970a9a 0x33ec6a04d718e4e 0x9dc4cc4d418d8e) (w 0x35e627088749aef 0xe401a81c103c1 0x544174d998016 0x26b64d68019001e)) (q (w 0x22526cec72908f5 0x2fbc57a856309a2 0xf6c51e8a290956 0x2c5a6d5c1ef10fa) (w 0x18426d6c83314e6 0x1ea453983730d4e 0x2252308c83f1066 0x38c1984daf8b86))) (q (q (w 0x36ae6d5889681c7 0x36ce28281550a69 0xd4a488c4a51221 0x220419a8db584ee) (w 0x36ee44c8883071a 0x78a6dec0eb1159 0x6fa6dfc2ef05da 0xdf206ec0dd0ad6)) (q (w 0x53c591456b8716 0xaf416283ea9647 0x16ac2d387d29b83 0x371608985129b87) (w 0xdc25c3c285170d 0x18a26e3c3350256 0x9dc1574dc9850a 0x341c35b8ba89b97)))) (q (q (q (w 0x37360858cc706c6 0x30be3648c2f0559 0x373e0cd80d10339 0xdd26e8c28d1549) (w 0x5e26e9c28d0246 0x13f46434dd58426 0x19443814dd79afe 0xa3462b46518caa)) (q (w 0x315e14e837a8cab 0xdf26ecc28d0559 0xdea6edc37b19ba 0x337619f8ae519ba) (w 0xd3a6eec2570bf1 0xcd41578ddf951e 0x2eb26f0c6c504ee 0x11045774de380ea))) (q (q (w 0x1aaa577c6290706 0x4c428f4de589f6 0x50c07c81989bcf 0x37ae2c785f49bd3) (w 0x3412650c4fd1941 0x144a6f6c58d09fa 0xb5c3014b9f973e 0xce460c42d585aa)) (q (w 0x111c5b64def866e 0x37c60a7838096db 0x65629b8cb30329 0x2db2659c05d1b19) (w 0x20a25b6c7dd14e6 0x363633687898f12 0x2f3a6f9c05d08b5 0xcc26facaab1636)))))))) (q (q (q (q (q (q (q (w 0x1f745994df794e6 0x1e743ac8b0e9bf3 0x65a6fec3511bf7 0x1dc0cd4dff820a) (w 0x3806519834e80ef 0xd3a415c4311055 0x116a701c2770d8a 0x1b147004e0580ae)) (q (w 0x381e19a8e0184ee 0xd3a704c0e51b39 0x23bc3918e0b866e 0x383619d836e91df) (w 0xaba707cc190c29 0x138a708c273062a 0x54458947d98fb2 0x11b2589c501068e))) (q (q (w 0xa2c38f4e1380ea 0xa344314e158f06 0x47c094872890c7 0x386621984649c2f) (w 0x1a5270dc5951a69 0x1cc2354e1d89e2 0x4dc502894a9c3f 0x4e438f4e218b5a)) (q (w 0x389629886289c47 0xaaa713c38b0701 0xb2e13b85fd0596 0x5da6ffc2471bfd) (w 0x1482714c0630252 0x113670b8729089a 0x81402a83070539 0x2292715c2370706)))) (q (q (q (w 0xa8c5e74e2d8706 0x2f3e2e38e2a8547 0x2fc44d78db111ad 0x38be2e38d249c57) (w 0xa52718c66f1abd 0xa5615582af05ea 0x11e42488039022d 0x124603782ae822f)) (q (w 0x306a719c0490555 0x93c4674e3587b6 0xf745f74e37846a 0x9ec1a641ff83fe) (w 0x2cdc467427b8776 0x40c1c38a649c73 0x38e671c893894cb 0x235a404c8090f05))) (q (q (w 0x226a71dc943166e 0x251a6d5c87f1b56 0x843d54e3d95ca 0x226c1c389468f57) (w 0x39063b782949c7f 0xc4e18b83130f05 0x138a705c3b91c15 0x28a44d944e38fae)) (q (w 0xe441b447d79242 0xe4454b83689c87 0x391e02a829c9c8b 0xaaa021c0431c65) (w 0x10c29080450082 0x9ac134837a8083 0x9c41e1834c8087 0x11240338468808b))))) (q (q (q (q (w 0x185e14686169c67 0x1fca724c38b06f5 0x38e44464e4b8296 0xac01182aa9c73) (w 0x3532726cbd70e52 0x19441644d4d8722 0x29fe3288a7e8593 0x2af2421c6511085)) (q (w 0x19441ea4abd8ca2 0xf4632883d087ab 0x2d8a56ac65115a9 0x19442434b638ca2) (w 0x2f963288be4890f 0x2f6a54dc6511535 0x19445a74bdb8ca2 0x3e328800e969f))) (q (q (w 0xc8a52cc65114b1 0x194400a43238ca2 0x663288018802b 0x2daa4b1c65112c5) (w 0x19444a04b6b8ca2 0x31063288c409283 0x1da239cc6510e71 0x194465c47698ca2)) (q (w 0x2a263288a889973 0x2b22646c6511919 0x194444f4ac98ca2 0x2ede3288bb6913f) (w 0x2f9a654c6511951 0x19445bb4be78ca2 0x2ac63288ab096ef 0x302a66fc65119bd)))) (q (q (q (w 0x19444634c0b8ca2 0x33263288cc8918f 0x2a5a328c6511179 0x22f638384190cf6) (w 0x289c446824310f1 0xcfc5dc8dda944f 0x91c12a88b09c9f 0x38e671c89209ca3)) (q (w 0x2272729c00f1061 0x1e1a72ac8a5166e 0x392440f4e5787ee 0x1f5e3eb89509cb3) (w 0x396e0078019103d 0x209272ec0190fe5 0x397e0078019002a 0x30fc11f823510a9))) (q (q (w 0x22c4121889c987f 0x547294e379c6e 0x9a472c4e618032 0x5c135800d0026) (w 0x51c3e7837c9cb3 0x398e5b08bf48f9f 0x180a732cd151535 0x29243844e678bfa)) (q (w 0x3972524c6b10682 0x1e1a72ec00f002a 0x2a6a734c3b50776 0x8ac42a4e6b8cee) (w 0x39be33587069cdb 0x214a732ce651439 0x28405e4e718432 0x39d672c8be69ce7)))))) (q (q (q (q (q (w 0x1d2a73bc2431185 0x229a73cc1250416 0x220a73dc2550492 0x2b942af4e7d9b56) (w 0x38f671e892c8abf 0x260c57a84d10bad 0x17342ea85ae9cff 0x6400a801a9d03)) (q (w 0xcfc2af4e83801e 0x46457288830232 0x3ec08688268abf 0x1b642b04e8590ee) (w 0x17342ea89ac8ac3 0x392e72589468db3 0x396a743c11906f9 0x195c3014e5b802a))) (q (q (w 0x39de73b89389d13 0x3a2e0a88157105d 0x3a362dd85c51cc1 0xb22747c4e50be9) (w 0x2dc428e4ac39586 0x2a2420d4b71888e 0x55c0a8897e9d23 0x3a565188b329d27)) (q (w 0x308274bcd850405 0x33f2610c2c9157e 0x13c42fc4ce799ce 0x3a662e2891a99fb) (w 0x21ca74dc5cd1235 0x16945b84e9d845a 0x40c1e8836896e3 0x28c65188a708207)))) (q (q (q (w 0x3a7e2c185930031 0x5e2750c1b11235 0x1f242354c339866 0x3a9633c8a929d47) (w 0x3a9e2dc85c31235 0x26ba74dc5d51d35 0x19dc55e4ea99946 0x1ff2755cb6307ba)) (q (w 0x92445b4ead827e 0x3ac62248d9c9d5f 0x2772759c79902e9 0x2da42154a319462) (w 0xdcc17e82ba96d3 0x3ad627585f885fb 0x8026c9c5c71b25 0x11643144ea19d42))) (q (q (w 0x395e1f98e569d6f 0x26a275cc67b15e9 0x17da75dc93d0802 0x1d440ba4ebd8a9e) (w 0x17342ea8e5a9d7f 0x3b0e1ea86fa9d83 0x187a762ca730749 0x2ed2763c28b0892)) (q (w 0x19044da4ec989c2 0x20043bf8ec49d97 0x17f413b86031016 0x1a2634481ec9d8b) (w 0x2f94766c67b0e05 0x1b741f088b51142 0x1c0c26889829d9f 0x17b460d4ed18dba))))) (q (q (q (q (w 0x2b12769c3db17ee 0x2ac44594ed5845a 0x2ac647e886d11a2 0x376a512ca2502ed) (w 0x23b2521c37b1486 0xe3448a4045808a 0xae442648ed8726 0x91c20c42b9869a)) (q (w 0xc243404ed787c2 0x3b6e2a78d2e9db3 0x245a76ec79902ed 0x158c48d4edf88ea) (w 0x3b8e31d89a69dc3 0x2f52772c63b11f9 0x2362773c23b028e 0x3ae45f24ee9824a))) (q (q (w 0x3bb613b89bc9dd7 0x1a7c34d864706e5 0xcfc5e68cdc8c8f 0x82420d469b870a) (w 0x4ac0928e7699bb 0x3bbe3cc834c9cef 0x254a264c5c50991 0x19841644ef18c76)) (q (w 0x3bd625d83d49de7 0x201c733c6311ccd 0x19d477087049def 0x28f437d865f15ea) (w 0x3a6c4c14ee18dba 0x3bee11088b09df3 0x1b3c366838f0aa1 0xce419b8e0e9dfb)))) (q (q (q (w 0x3aee75d88909c1f 0x2bd277fc38f0da1 0x2ec44b54f018d02 0x17142f74bb18dee) (w 0x1bc1158a389e07 0x1ddc3ef80409e0b 0x17342ea89cc8083 0x1b644c14f079306)) (q (w 0x18e03181789e13 0x25aa785c5cd1cbd 0x9340624f0d8942 0x3c067688f009e1f) (w 0x6a2786cf0d0ded 0xd1459c41a98aba 0x9c41a7455d8592 0x3c4e33c89fa9e23))) (q (q (w 0xab22b4c5690381 0x4e4763406780ce 0x29c1858eb69d8f 0xdc61d4eb78156) (w 0x3d608280f49877 0x2c8a5e2c5c91789 0x14f46f64b238a82 0x239631888e49bdb)) (q (w 0x38ba6f4c5411bd1 0x1c447154e2f8482 0x355e35f8d569c57 0x23fa169c2d30979) (w 0x13e465d44bd8d7a 0x1c86362872091ff 0x375a65dc6351bb1 0x1afc5f64dd78a7e))))))) (q (q (q (q (q (q (w 0x30861e88c209bb3 0x39d278ac24f16ed 0x36c47844e7586d6 0x393e1c28e4e9e13) (w 0xbea75bc3071d6d 0x1b146dd42918522 0x36ee3188df485f7 0x22f26fac0eb1cf1)) (q (w 0x18c476248bd8486 0xe9613b83a49cf3 0x14342538d050879 0x29c63178a709d8b) (w 0x292273ac38b1ce9 0x171c45e4a4984d6 0x39e63628e78917b 0x2a52755c3e11d55))) (q (q (w 0x2f346ed4a9580ea 0x398a5e6c33f0712 0x165460d4e639d82 0xa145b643e787ce) (w 0x3c5e31b89c49837 0x1bec37e86e11de5 0x36e21eac3d51de7 0x3bdc3cd4db98456)) (q (w 0x1b4e1c786d29def 0xe92519ca331ba1 0xe0a78cca730e36 0x16ec74c4f1b8d62) (w 0x2f0e5e18ac29d33 0x2bd278ecc530c29 0x243c7708e6b9cd6 0x3c8611081749e3f)))) (q (q (q (w 0xd4a791c1b10401 0xe2c6544f2584ea 0x8a411788769e4f 0x339c353861e9e53) (w 0xf4c1634ce78256 0xf4e11b85f4858f 0x3cae11b8e990be9 0x16e44b180191ca5)) (q (w 0x16ec2f94e538b86 0x18b44924f2d8b02 0x30e41644f2f9246 0x18b44804c399536) (w 0x644644f3191fa 0x36be2dc8dae9e67 0x264a79ac5b91399 0x18f44914f379dfa))) (q (q (w 0x297440182b89e73 0x3acc1a942b984ee 0x5d2759c339023e 0x9f447449e393c6) (w 0x9ee362827b069a 0x26ba474ca5d1955 0x1eb2655c991131e 0x10dc46883551e5a)) (q (w 0x163410482150bf2 0x3cf66c188969e77 0x2d4a79fc38d0da1 0x10d47094f41871a) (w 0x1dbc2fc871d09b2 0x5dc14a8209023e 0x1ddc3e28e2902f6 0x1d413b82b90ea6))))) (q (q (q (q (w 0x25444a985490b1a 0x34d23b7c94d1292 0x92c20e4f438b36 0x3bae7758a1c9e8b) (w 0x2c3a7a3c0390a29 0x2c3e31e82b90ea6 0x296620d831d14b1 0x259e36e89671419)) (q (w 0x3d2651b890b1dd5 0xdfe135826906fd 0x3d2e494884d1375 0xe0a7a6c07502ed) (w 0x88c45b4f4f8666 0xad615a88769ea3 0x23a23eac4f90fa9 0x9d414a48e98c76))) (q (q (w 0x22408781e29ea7 0x7e466480be9eab 0x28c1024f578362 0x22a27adc5c51eb3) (w 0x3c6a2c0c5810b22 0x165c48d4f5d8532 0x3a8c3ab4f5f8b0a 0x16142cb8e829d47)) (q (w 0x3d8e253850c9ec3 0x3d5e04482371ead 0x3d961db83c30f0d 0x9f4390843514a9) (w 0x3d9e24e843c94ab 0x3bac4c185971d81 0x36d27b4c8c311c6 0x158c4544db58d8a)))) (q (q (q (w 0x3db63988db49ed7 0x10dc2fc83551129 0x176443c8a271e5a 0x3bac1cc4a278b1a) (w 0x21f41b58b530b1a 0xef415a4f2d9112 0x10d44bb42b58766 0x3b0e2cd8ec29edf)) (q (w 0x3dc627a8cc90879 0x349233ec67d0c51 0xc641574d25849a 0x3dd613b87ec9ee7) (w 0x310400c842d0a25 0x3dde2458015001e 0x3ac27bcc4311155 0x3ac6236846b0866))) (q (q (w 0x108e21184250a39 0x1096032844913c9 0x39027bdc24f0831 0x296404b4e418e3a) (w 0x29661f081e31b7e 0x11a26dfc4f70a3d 0x4a40314f7d891e 0x1096094842480c7)) (q (w 0x386c37d8a591075 0x29662cd83e1049e 0x3dea001c2710005 0x15244b94e1b87c2) (w 0x2a419a80029ef7 0x3e061a78f7f86d6 0x3e0e36e8eb91d85 0x2be252fcef514bd)))))) (q (q (q (q (q (w 0x17545494af98256 0x11f424085d69f0b 0x16142cb8e609f0f 0xdc01980be9f13) (w 0x1c643a280f09f17 0x4d44fe40f18136 0x13ec6f341358e3e 0x379e04f80be8e8b)) (q (w 0x346a7c6c3b31155 0x64245842d0852 0x18742758015001e 0x152c2c685f9086e) (w 0x9dc59d8e029f1f 0x22ac0708c0c9677 0x38428a4c0d8572 0x22ac537834c9f23))) (q (q (w 0x1bec3708e9094df 0x39c07787269f27 0x3e5e21e8d1a9f2b 0x3d92547ca8f0699) (w 0xcd47014f659f2a 0x3bde77b8e029f2b 0x32e27ccc4ff1371 0x29cc0144f9b8716)) (q (w 0xe5c1ca89169f3b 0x3e8607787209f3f 0x3e1c73f858512d5 0x3e9636e8fa39306) (w 0x218a625ced11895 0x1432431c943177e 0x3ea62c28fa789fe 0xe027d5c71113ad)))) (q (q (q (w 0x250c1c58fa5028e 0x26ec58b8285051a 0x3e43fe4fa58a2e 0x185c6cd8b6c9f5b) (w 0x29cc2ec8fa49f5f 0x27327d2cdd91066 0x3ec62c285971da2 0x3e944e28fb39dd6)) (q (w 0x3eac4eb890b12b6 0x3ed614686249f4b 0x225c35f86351be9 0x200c7a54fb7938a) (w 0x20fc41a86570e62 0x18d42cb8d17141a 0x27147db88d71e0e 0x338445b80eb0696))) (q (q (w 0x3ecc783c89712b6 0x3e944eb890b12b6 0x20441d24f4b9f56 0x39323d2c7a50e36) (w 0x1c844bb879b0e36 0x31445eb871d01de 0x9dc31885fd0f4a 0x3b82390c28d066a)) (q (w 0x20467a5890f0ca2 0x2aec77c861d1cfd 0x39367a585d90a2e 0x30961468c250d91) (w 0x3e962d681370c6a 0x18d41468d011a2d 0x1afc6124d01866a 0x30962d6863f026e))))) (q (q (q (q (w 0xf0c1db802911a1 0x3ecc70188d09f67 0x20fc419873114e6 0x1afc61286350d92) (w 0x36d44da4fb3866a 0xa7dbc9c11eca 0x3edc6ab834f01de 0x31443a2828707fa)) (q (w 0x1cc43ee86251416 0x1b2441f88330f52 0x2fe446985ad11c2 0xcd435f8fb31382) (w 0x2272001c36b0152 0x1afc00188b51f4a 0x292c383400399c2 0x1eb2525c5cd143a))) (q (q (w 0x2fe655d8a1d0b0a 0x20cc53984471f5d 0x1afc31a828d0d92 0x397c2c28a4a9f4b) (w 0xc6ae8abb1f4a 0x292c30e848a9497 0xe55d80031aba 0x1b7455d8e810e09)) (q (w 0x255461288c51497 0x2d2c1c140038006 0x3096135826911c6 0x28747d2c5851cfd) (w 0x145c7dbc6511f67 0x309628b8c250bb2 0x195c7dcc27710b1 0x3e6c3288a3d1276)))) (q (q (q (w 0x3eda612cc251cb2 0x176428b8c251202 0x4542274c258006 0x3c00c8f9b085a) (w 0x28742c28e5b002a 0x35746708abb0ca2 0x9b47cc848a889f 0x30946ae844f04d6)) (q (w 0xe0018abb0696 0x3ea44a984310979 0x25542ec85171cfe 0xe0018a4b0006) (w 0x9b431484cb08b1 0xa227c01304d2 0x3d2c7268711146e 0x1f746c883508007))) (q (q (w 0x5d43a9875114ba 0xcd4095822301d6 0x281434e8350984b 0x1d4452e87dd0a3e) (w 0x27726c8c1750ea6 0x29743ee80450d3a 0x1d40bd87530ea2 0x3e4a726c22301d6)) (q (w 0xdea7a5c59b046a 0x4dc7da4f938d6e 0x3ea61468b6c9f33 0x3ed62ec85170aa9) (w 0x64620b81910835 0x215a7dbc4e110dd 0x138442f4fbb89c2 0x178c7db8fbb1f32))))))))) (q (q (q (q (q (q (q (q (w 0x1a1410d87070b4a 0x28f42b881910652 0x33847cd8651143a 0x1b2441e87fb1066) (w 0x2620c8c6bf0c7e 0x218c5b685230716 0x235c4e28ba50b5a 0x3e62342c7dd0a2e)) (q (w 0x240445f8e590b5a 0x20cc3d486850322 0x3ed431f86c9107e 0x3e9477541918d7e) (w 0x145c0c88a371216 0x399c72f41918bb2 0x2fe42c2865704ee 0x200c3288a1d147a))) (q (q (w 0x1afc31f86c9106a 0x3032342cd5d1576 0x20d450e88fd0766 0x122c364858509fe) (w 0x2aec35f86851dca 0x29cc7d746859aba 0x250c364828d1066 0x8ec73a8635174a)) (q (w 0x145c34289c51e0e 0x2732342c6bf0806 0x3c1e2c288638b2e 0x1a1451b8fb11e91) (w 0xe00188110322 0x64609b8b991a2d 0x3862342c12b1a01 0x1a945cf481189be)))) (q (q (q (w 0x380c4a94b9989ee 0x23142d689dd0d52 0x256c3a087dd0766 0x1b24419883f0e62) (w 0x26e23a0c6bf1de2 0x17fc1f58b9f8752 0x38662c284ff12ce 0x1bec2c289310b5d)) (q (w 0x256c55d86dd0e82 0xc388895b1496 0x17fc5cf82c88e83 0x39fc2c284ff12ce) (w 0xd2c28b8ef51b82 0x282a5cfca37121e 0x380619a83f91c02 0x2e7e2ec8b9f1dc1))) (q (q (w 0x3be2770cb6d0f2d 0x25747d58b9f1576 0x1942001c0030e82 0x17647d983db11be) (w 0x145c73f47418a2e 0x24a451485850bb2 0x34ca3a0c0030e82 0x20fc41987a90fba)) (q (w 0x10d438e4b9f8d92 0x1af431d8b9e9a67 0x19dc2c28c389df3 0x239c0f78af51cfe) (w 0x145c3a0891712b6 0x1d0638880030bb2 0x398416485cd1a29 0xf6c1ef83cf11be))))) (q (q (q (q (w 0x36b41314f499aba 0x1a6c40f4dad851a 0x398400c800f1b5a 0x2fe42c280151cbe) (w 0x28dc6ae8f49143a 0x18443644f499576 0x3ec451446118c8e 0x3b52323cf491252)) (q (w 0xc3234f498256 0x35742d746478e82 0x2aec7408e650b0a 0x191c48b895b11ce) (w 0x191e00187110e82 0x1d064fa87dd1c41 0x21ca710cf1f1255 0xc7104e8180e2))) (q (q (w 0xe32389d70c8e 0x9b424584ff0d71 0x175c5f7464784d6 0x28f450e86610b0a) (w 0x2aec36e86470ca2 0x38862ec85171da2 0x26e278fc7971c05 0x386473f4f9b868a)) (q (w 0x145c77a8e19946e 0x1b7455d86470bb2 0x3ece1d486b89f57 0x1bea7dac00b0cb1) (w 0x176428b8fab1f4a 0x111c4f24fa58dba 0x38847688fa49f57 0x1bec7618e189c43)))) (q (q (q (w 0x39fc57a85850cee 0x30944484e198dba 0x145c7d14fa5916a 0x21e27d1c6dd0bb2) (w 0x3e8a7dbc1370256 0x1c847604e219c42 0x194465c8bf9071a 0x3a0c5408e5f1cc2)) (q (w 0x213c42885cd0916 0x338438989831aba 0x1b1c3738403146e 0x10b47d94a819576) (w 0x6400780150592 0x35742e685ff0916 0x12ec36e8983146e 0x2aec36e89670df6))) (q (q (w 0x1e5c5398a3a97f3 0x19ac2fe86311c06 0xef435c83330f5a 0x3d8472f842d085e) (w 0x122c00c800f002a 0x28dc6ae8af51496 0x16142cd8abb0dba 0x19d47c24a4b97f2)) (q (w 0x3b045258e609d83 0x2aec5408bf90b0a 0x3c7a525ce210006 0xa3409588b30c4a) (w 0x225c4a18335184a 0x2a047d2893c9503 0x3b3c612887c9503 0x2a043048eeb1ed2)))))) (q (q (q (q (q (w 0x2a0650e83b319c2 0x1b3c0218eeb0c85 0x16946b28a81071a 0x3541a44a819306) (w 0x2a0206ac6b90a26 0x1734768886303ca 0x7d41c043499306 0x218e4c1838d17ce)) (q (w 0x1c4a1a4c3491251 0x1c74157884f17a6 0x9dc423843508c2 0x1c6c40387450a3a) (w 0xd443cb879b0fba 0xcac06383350d8a 0x9dc15c8dc10082 0x384082818f0316))) (q (q (w 0x1454315894309ee 0x7cc04d8eff0a1a 0x1b9c0b4854d165e 0xecc32b89670d8e) (w 0x12bc2538f0d0df6 0x26ec50686dd12d6 0x16945258e210692 0xd32020c0031306)) (q (w 0x2bb457e87139bf6 0x1b7437d83b31b82 0x38841a489bb04ee 0xe0a1a4ca4b0006) (w 0x384199894303f6 0x29cc1a6834f0662 0x399c40588010e62 0x3e0c76189c50612)))) (q (q (q (w 0x1b1444b82770692 0x1bec1d986570082 0x12bc57a866b0dba 0x260c2e689cd1376) (w 0x3884506890b1da2 0x3ec452589291496 0x3b1437b40419496 0x5e43cc8db48693)) (q (w 0x292e03a80eb0446 0xdf414281191b11 0x1f745024a8186f6 0x33b44614afd8ea2) (w 0x5ea6fdc93d184b 0x1cc47014e219d46 0x39e45bd8e029d47 0x101c7014b7b866a))) (q (q (w 0xcd43d487311ba2 0x39341888a38880f 0x18c413b83bd01d6 0x8bc22389e50252) (w 0x2c6c584431180ea 0x200c52a4b1b962e 0x3bbc0bd4e4d94ba 0xef4767c0eb1d8b)) (q (w 0x35662cd8d589ddf 0x11aa75fc6251d7d 0x1e846844ae395c6 0x1e8619a83bd01d6) (w 0x187c1b986a51e39 0x3216642872c8c3f 0x2fe476085851129 0x2242684cabb10f2))))) (q (q (q (q (w 0x16b409b872d146e 0x2202396cda91a12 0x36a443e872d1592 0xf6c60787688e5b) (w 0x4ac6424d098726 0x234a78ec72d190b 0x260c51b8ed11e16 0x1d40bc87510e82)) (q (w 0x11d45318aed1576 0x24023a0cd090256 0x1d0278fc26d000a 0x30923a0c72d1e3a) (w 0x18245e688e31cc6 0xaca0f7c1ef0dba 0x1d040f78f1f1592 0x1e320f7c72d1576))) (q (q (w 0x5e44fb87570812 0x339c354861e8567 0xc0f780408813 0x1cb6253851483df) (w 0xc6d48c85112d 0x3ae461c47418082 0x27147688f0712ce 0x1d06020890b0e82)) (q (w 0x242c3a08ac91285 0xe0f780410006 0x11d2020ca89082d 0x191c32841ef9a12) (w 0x2aec36e8a1d1da2 0x161449889ac8e83 0x2aec3a0858d0f1b 0x309600c81148e83)))) (q (q (q (w 0x3e3a642c6511439 0xc3a04ce784aa 0x144c21888468e83 0x1bda684c6af0cae) (w 0x380c35786a71d12 0x9dc401858d181a 0x33dc68486fa981b 0xae40708c0d0766)) (q (w 0x3092606c8030b1a 0x18742758f77001e 0xf8420885f9086e 0x3c6a612cce70b1a) (w 0x1abc2864d098232 0x20d43988c0c9cc7 0x35b41a64e89907e 0x3a2674486c89adb))) (q (q (w 0x2aec47c8f091c31 0x1ed41a74e198a2e 0xc70c47b5866a 0x3a2456e4eb98e82) (w 0x16e43e04add9802 0x1bcc56e88e11e3b 0x1eb431d8e888de7 0x300432f86f307d2)) (q (w 0xfaa379ceb91a72 0x13fc69383ab1dea 0x2aec4b383e91cc2 0x16343a086f311be) (w 0x16e44c146f39d72 0x2aec1f4891b0e83 0x1b1452e8c0c8f5b 0x3ae437987ac95bb))))))) (q (q (q (q (q (q (w 0x1eb603a8cd48de7 0x3ae42c686f31439 0x30061468b168de7 0x2872606c8f91cd5) (w 0x1bcc6068abb0f1a 0x12ec61c478d8006 0x163455083e90c8e 0x1bcc3c68abb0dba)) (q (w 0x1e3634e8b988de7 0x2e6613c84350c09 0x2f947794c0d8c7a 0x16142cb89ac9cd7) (w 0x2b1610f8ac49d13 0x1c1a6abc0eb1aad 0x197c7bb4eb98b72 0x3e5a779c61d1412))) (q (q (w 0x28ea7b0c58d1a0a 0x19ac51dc9dd0d4a 0x4ac2044f698b4a 0x3dde6cd8b4c8813) (w 0x3e163798003135d 0x3bac13b88591389 0x17e27cbc90b1376 0x3e5a7d1c54b04aa)) (q (w 0x24a42c68d390cae 0x26ea7cbc58d1452 0x20d439888031676 0x2eec35f86c9107e) (w 0x152c3b2896e9677 0x19ac1514fa58b1a 0x21647158af519aa 0x20cc539883f0eb6)))) (q (q (q (w 0x2712151c6bd0d92 0x3e9444b82a31d9a 0x242c4ad89bb1872 0x1b745dd89671252) (w 0x28741d98f971676 0x3e1469c86570b1a 0xa3420442a38de6 0xa3422384089677)) (q (w 0x30e627c8d9c8813 0x4ac4198e6f1699 0x9f44ba871c9b3b 0x201c1b986030526) (w 0x1e5c3cd89f50fba 0x17f4095833506a2 0x34408a427d8d8a 0x1bcc15189d68527))) (q (q (w 0x2874328896a8547 0x124c0f046f38dba 0xc47c86f28927 0x218c13e89388de7) (w 0x22c4446830901d6 0xecc5f289a915ea 0x213c6b28e7f0cae 0x283450e8eeb19c2)) (q (w 0x145c37387d70e2a 0x23e44b482a30d8e 0x1bcc24084030006 0x335213ec003134e) (w 0x1694379cd690ea2 0x36a4446898300ea 0x2fe446783f91c32 0x1c564a886dd12d6))))) (q (q (q (q (w 0x1f5e20388151801 0x36a46c189211352 0x218e00182a30a9a 0xa8a5fcc28d1351) (w 0x1c5613e80030e2a 0x38626b4c6dd12d5 0x1c5449c88f9113e 0xc13e82a31ad2)) (q (w 0x9f600189af1576 0x360c49087211351 0x213c4b4854d1b52 0x2bec54a471590a2) (w 0xcd413b80eb0e43 0x22340f789210d8a 0x1c7238ac9a70e2a 0x5ec14787531c9a))) (q (q (w 0x9dc0758eb31636 0x1d449089a90d8a 0x7bc5aa8209111a 0x24e41c68ca91936) (w 0x254438b884f0e2a 0x25a415186c70dce 0x7be00189a711f2 0x19c431384cb1525)) (q (w 0xa1414689a90c82 0x4ac15180750566 0x8840018863111a 0x22c47448863111a) (w 0x3bba159c0030b36 0x1ae2313c22104ee 0x141c2ff83630dea 0xe2419f86410a16)))) (q (q (q (w 0x189c4908b311b1e 0x24e464d888d00ea 0x269c15181ef0566 0x26bc001859b1162) (w 0x269c31e800304fa 0xcd45b741ef8006 0x3b6c513887f026e 0x203c600427d8a92)) (q (w 0xa3413e891715ba 0x2244673895484fb 0x141e79f88808567 0x326c49746719db6) (w 0x152433886f59106 0x9f41c984748ce3 0x2d4c2a48d830566 0x1b745d8427d8ce2))) (q (q (w 0x25cc5a9858d0316 0xe4c79642b38a92 0x9f432182b31106 0x15245a986cd0ce2) (w 0x19c63578f6084fb 0x309467b86fb0cbe 0x10442fc47158b1a 0x218e37d8f0d10a3)) (q (w 0x14341aa88511221 0x1c5443186af1ec2 0x34cc56047158b1a 0x213c22389750f3e) (w 0x25543bb87c50fbe 0x1b9c6c18add0e2e 0x7bc2a486c70006 0x1c5e13b89490546)))))) (q (q (q (q (q (w 0x25cc30480e10edd 0xe641b587170c86 0x1b340018715122e 0x9f40b4854916a6) (w 0x346a13ec2a303de 0x33dc37d86590d5e 0x1dbe1ae81130e2f 0x9f41c9847512e6)) (q (w 0x7bc5a985490b1a 0xc6439d427d8546 0x62c1f48ef288eb 0x16341b583991f1e) (w 0x213e2a4840316a6 0x326c0c588e310b5 0x21465a985491f1e 0x218e43e854910b5))) (q (q (w 0xd3244fc6831a71 0x202c3578731056a 0x195c32f8e671ec2 0x239215ac2770d8a) (w 0x14343cd8431100e 0x1bdc1d986af04f6 0x218c07082b519ee 0x203c58b8289051e)) (q (w 0x3aec428889315ba 0xc6c1884f151a 0x7bc5a985490b1a 0xe04d827d0546) (w 0x7bc00182b3112d 0x2dc42f740038546 0x329427b84e50862 0x15242c68d471de6)))) (q (q (q (w 0x152444f86cc84f7 0xaba159c2a303de 0x300a15acbd311e6 0xbc303484f8a92) (w 0x370408a832b0012 0x11f42fc8241049a 0x25ac78682ed095e 0x1abc28086fb0dee)) (q (w 0x15244b9858d109e 0xae43bb82b4805f 0x5a40f7858d04ee 0x25cc070802f1252) (w 0x152400181690566 0x9f420182a303de 0xbe2728f028007 0x96401984d30181))) (q (q (w 0x1a3c32c8c3b0bde 0x32942728437005e 0xace2c68ef31412 0xaca15ac58d0edd) (w 0xad44b982b39542 0x100c0018a631b52 0x2d4c2c686cd04fa 0xe15181ef0a92)) (q (w 0x234443684751165 0x8f412982491276 0x277213ecf8f1936 0x17bc68d85a509ee) (w 0x33423484d90862 0x1d443ab87dd0f92 0x1d413d80e102f6 0x254c13e888f1e76))))) (q (q (q (q (w 0x3b2c22389230e2a 0x15245a9858d0d9a 0xe4c15a82b284f7 0x1b3413d8a631b52) (w 0x26ec2a48b530b1a 0xe15181ef0006 0x163478683550ce1 0x9f6245842c84f7)) (q (w 0x7bc001862b131d 0x30412c40038546 0x194437c41ef89a6 0x23c413b88590cae) (w 0x36b449a42a38dba 0x262c151891d0d36 0x25344c88003146e 0x3daa151c0030e22))) (q (q (w 0x260c7688a1d110a 0x2dea159c8f10ca2 0xaca15ac8150e62 0xace00189910006) (w 0x2a2c25d82c716d5 0x2cec40a8407123a 0x264431e88f11802 0x262415189930dba)) (q (w 0x2052163c4470006 0x28c453886a91d46 0x16b46718a930cd6 0x18f44c385171196) (w 0x380c1428ee086ab 0x51c203c3330702 0x181e31e838f1672 0x169430383111111)))) (q (q (q (w 0x24c445683551306 0x1bdc37c83b31dea 0x3cdc5e68683123a 0x145c4c582c7126a) (w 0x264c478898d12c2 0x1b744c889890546 0xc4c382b3129a 0xa8e0018991146e)) (q (w 0xbb445485b917dd 0x23c437d86f70cbe 0xace1f485810dba 0x2cca163c5c31d49) (w 0x1e6454a43118d52 0xc15982a28b03 0x1022001c0031322 0x169429142a38c6e))) (q (q (w 0x20cc6ce87dd0813 0xa34165469b8256 0x28cc5bd42cb8efe 0x111c1468fae8df3) (w 0x3c2a3b7c83314e6 0x19ac538484f8baa 0x9dc0f582ca90a3 0x289e1f08f4a90c7)) (q (w 0x28ce45a82231121 0x2162545c0731ee5 0xbac0164add8cae 0xa1478d402d8186) (w 0xc8619082c895f7 0x106a5b5c67f0e0d 0xe2c7734b718476 0x2f3605182029763)))))))) (q (q (q (q (q (q (q (w 0x1072601c2df0655 0x1bea612c2510716 0x303c46f4ce79cc6 0x18461468610981f) (w 0x4d267bc10b0a25 0x78a097c9fd025e 0x373209acc6318fa 0x1a40744c638722)) (q (w 0x2c1e0348b0681d3 0x19b263ece3b1251 0x183c30a88290512 0x146627d85190e52) (w 0x3eb268dc2090839 0x4c47114d338212 0x192c53889c09a8f 0x1e0417f8b789ad3))) (q (q (w 0x2de66b48a71162e 0x11ac23280230871 0x2b3e2238ace8047 0x17d2022c0eb0089) (w 0x13fc56b4d698482 0x36760ab838295af 0x1d2a6d6c97b0d35 0x27ec2894dcd81d6)) (q (w 0x1c9c6a38a229c33 0x288e1f98e570f06 0x2c720e8c06b03a1 0x3a5430a4b1d89f6) (w 0x38ae2e18f349c47 0x49471dc20b02f1 0x367614d8d9c9c9b 0x380a064c0c901e1)))) (q (q (q (w 0x21fa731cdb51eca 0xb041644e7f8546 0x1b8c372857b0c42 0x19bc65787030d5a) (w 0x16fc38589aa8583 0x19bc51b870713a6 0x15ee4ce89c11396 0x31aa74ac53f1319)) (q (w 0x14dc00780150032 0x14fc28780d30b92 0x26340c4826509fa 0x3102635c0e101d6) (w 0x360c4e54ea39af6 0x273a74ac99d1d2a 0x15ee4e08e950af6 0x263274ac4fd1319))) (q (q (w 0x1c1a752c5bf1646 0x14cc6908ebb9912 0x1e144ab4ecd8b7e 0x345c49389cb0e1a) (w 0x2a4c53989d31066 0x116c31984cd0c1e 0x24142998d210882 0x16fc304864d0c96)) (q (w 0x2632326c93f1d2a 0x3b62326c64d0a7a 0x2bd476883811972 0x255a74ac90512ae) (w 0x249a76ccae50e22 0x26dc3248ed91f72 0x15d42308a1a9db3 0x1d6c4018a7302f2))))) (q (q (q (q (w 0x345c41f88351066 0x1af43168025124e 0x56c46a8217136e 0x19344d58ed90232) (w 0x15ec4ce893f0c96 0x15d660b898c88c3 0x221417486830ccd 0x2cc45ed8ae9147a)) (q (w 0x11842ba89ce85d3 0x31ac7b64461933a 0x7ac19983771016 0x17fc36282771372) (w 0xdde1c48927136e 0x18ac1bb870f13a5 0x255c4c684fd1572 0x3ee44db4377871a))) (q (q (w 0x255c1c28575924e 0x19241bb89cf0e22 0x15ec304893f133a 0x26321bbc89308c2) (w 0x11864d585bf173a 0x1824295852f1d99 0x13f429e85328a5f 0x16fc297898d0c9b)) (q (w 0x26741bb89ab08c2 0x15d44e743778af6 0x24fc324838f070e 0x53c3888e9488c3) (w 0x32444e7893f0c12 0x294c4d5452f88c2 0x1c2c4e9452f8a5e 0x273a2bacea51356)))) (q (q (q (w 0x26322bac5750da2 0x118429785750a82 0x267449f857b06ee 0x21604286c886ef) (w 0xdf2230c07515c5 0x29d40f5452f871a 0x1b1431882771436 0xec454441eb8c96)) (q (w 0xa1c70a4575882e 0x1ea43988f808af7 0x126c0434649866a 0x12dc352851c810f) (w 0x174422d449b8972 0xd3a333c5350a6e 0xdca46ac2a91bde 0x394076857b183a))) (q (q (w 0xf2c54449b9866a 0x337a53ac41917c2 0x48c3a54ae98b8e 0x1b7e36f87049663) (w 0x1ae25f0c1231b99 0x215a136c26b04da 0x218260ec22b042a 0x31ae60e88c50426)) (q (w 0x1bf202ec05d0705 0x1c1266fc66107be 0x1c44334e158b72 0x37d635f8df49d2b) (w 0x45a5fbc38517ed 0x16342f389851b66 0x2fdc1f38e351da6 0xdf208bc003070a)))))) (q (q (q (q (q (w 0xaaa1f3c34702aa 0x1d4c3bb81710132 0x18ec075821f0572 0x386c4d188af02e3) (w 0x35dc2c68f4100de 0x261444588691332 0x45c00183e7123e 0x294c4c24bf79816)) (q (w 0x2f8a71ac0031b67 0x13f429e8ded022a 0x35dc03781709d4b 0x21a44cc89a3115e) (w 0x386c752891f1116 0x2fdc71a858d1e82 0x5c608b80031816 0x93c48884370915))) (q (q (w 0x3284752858d07c2 0x5c47a88f10a7a 0x302e29e871497ef 0x3840758a59115d) (w 0xae441a8d1694b3 0x26644d1863b14b2 0x1634605891f1116 0xbd41574a59871a)) (q (w 0xbd613b80751612 0x2fdc0b88a591b65 0x45e3a08003022e 0x5c641f875b1e99) (w 0x39d252cc06f1ba9 0x116a08bc11704aa 0x35aa5fbc4c3002a 0x16dc36f4c0b8b7a)))) (q (q (q (w 0x35ae004815e8dbf 0x117256bc58715ad 0x1144310452b8a56 0x55421446218cf2) (w 0xf1c6ab4db382ba 0x5e401081749aaf 0x375612b80c48043 0x3c4270dcf9f1255)) (q (w 0x1adc0694ecd878a 0x33be0888cee9da7 0x3b66215842d0a65 0x324276dc54f1b1d) (w 0x3b9e4c28ee1871e 0x2f72779c33f06f5 0xa6430d825d15c2 0x26225eec33f0536))) (q (q (w 0x3bf45ee898b1502 0x2ce446585ad1de6 0x261c19f838f11e2 0x2ce677385171db6) (w 0x2f76358861b0e05 0xb2455f83a91711 0x336c20e841905be 0xe3c5aa89908753)) (q (w 0x3bd43418a3c9db7 0x153c4c38c550d9e 0x3bfc456838f11e2 0x1cc3bc82ae9de7) (w 0x1c3c4c347798632 0xd52781ceff0a9e 0x1b3c34186f71262 0x3c0c4ca84010dba))))) (q (q (q (q (w 0x3b6c4c5838f1312 0xef40a78985028e 0xd5659c891d1de6 0x1a0e1c7824716ed) (w 0x1074498c3451511 0x10641f88ef39bb6 0x3c0c0c28efe9e07 0x3b6c59c838f0dce)) (q (w 0x23c41aa894d0d06 0x1b440c28f269dff 0xd544a68eff132a 0x35021aac38f11e2) (w 0xe3c36881690006 0x16943e74eff932a 0x24741df86069e17 0x181e76d898b1672))) (q (q (w 0x2622785c38f1e15 0x181e7858eff0c0e 0x8ec2ae83250839 0x23c4303894d1762) (w 0x138467a455d871e 0xa144338b6d00e6 0x1a0c781838104a2 0xd5459c838f11e2)) (q (w 0x18dc2238eff0dce 0x232c2d68edb1316 0x101c54046078aba 0x181c4a683bf1312) (w 0x18dc2ae88cb0b5a 0xd5476d898b071e 0x261c59c891d1dfe 0x29c21aacee70802)))) (q (q (q (w 0x1f7453985251846 0xd544c84407888e 0x3cfc5448b9486ab 0xd14358838d0e0a) (w 0x32d45cc85188abb 0x29cc20388070a46 0x380c3cb879b0fba 0xa3c2ae894d077e)) (q (w 0xccc35880751636 0xd5444488f112c2 0x1b04223862f0bfa 0x101e4c882b3132a) (w 0x38447018b991bdd 0x17f43ba87971002 0x308c291455d8c5e 0x3dba303c7dd169a))) (q (q (w 0x1304354851901da 0x29cc5a685231666 0x2c6c147855d0fba 0x25841df807504ee) (w 0x17f41aa8889131a 0x265436084470c5e 0x13064c489910566 0x95c40a8e9502e5)) (q (w 0x3c0c58b80eb0412 0xdec78a8285115a 0x101c260894d071a 0x22244c488f10696) (w 0x2644159860906aa 0x121c2f4878482e7 0x156c5bc44079b1e 0x1f7453982d11666))))))) (q (q (q (q (q (q (w 0x1d4c3a884b71006 0x18244f2817915c6 0x1306223862f0bfa 0x232c2e38d151bb5) (w 0x101c4a684c1042a 0x247419f838900ea 0x2644159899502e6 0xd5444488f112c2)) (q (w 0x2c6a0b9c6091312 0x2bac142891d00ea 0x4944658b651e36 0xd5444481730232) (w 0x19bc4c841739312 0x2642203c7070567 0x106228cc6ad000a 0xacc381455b96c6))) (q (q (w 0x3440b042b38a32 0xace159898a8a33 0x2e2c77e417382e6 0x1302341c98b0a2e) (w 0x214438148018232 0x4642ae8f1b14e6 0xc4ca84c1077e 0xa1479f894d045e)) (q (w 0x247436280751636 0x261c2a886831b1e 0x22244c6896102e6 0x5ce28b898906aa) (w 0x2cca2aec2dd082d 0x1d4452e87dd1432 0x1a0e0758f210ea6 0x28662e785c91cc1)))) (q (q (q (w 0x23c259cc003123d 0x3c7c4854b8b83e6 0x2e666458538972b 0x1b342e981491526) (w 0x1be447e4c238a8e 0x1b7461188c907f2 0x207c1ca88310fd6 0x4c0068b8b071e)) (q (w 0x23f237ccb95002e 0x2c843d18a5d1c06 0x1c023d1c3bf066a 0x283c2e986af1732) (w 0x145c3d188bf1426 0x207c1ca88310a8e 0x5c009800d071e 0x1e8c2a386cc8f47))) (q (q (w 0x2e5414686f91226 0x1fac5c5838f103e 0x1be6009800d002e 0x1e8e6e88c531801) (w 0x9ac1ca825d06c9 0x192212ec2670026 0x2054098806d077e 0x2c6c48983f707e6)) (q (w 0xc3d18c0116de 0xe3c40f8335051a 0x23d43f589051716 0x97441886c50df2) (w 0x3c7c00b800d0026 0x97648588fd121e 0x13f413643f790fa 0x19262a285f684db))))) (q (q (q (q (w 0xc37cc70d1225 0x4c00680170fd6 0x1b741364a0f91ea 0x1fa43f586f904db) (w 0x1be60098017001a 0x283a509c5bf1525 0x1b8c32346f98df2 0xfde37c83f68c8f)) (q (w 0x53c5918cbf0a6d 0x1192507c54109fa 0x10f225cc4b9088a 0x3843f84b2381a6) (w 0x2e6631a86c89717 0x20fa611c6091e61 0x29cc41a880310c6 0x23f461186c91066))) (q (q (w 0x21f46b283f69847 0x23f2611cc23121e 0x23f64788c230d8a 0x19d4611c45b0a75) (w 0x314e38287070d5e 0xfdc43e88fd1cb1 0x237c1ed8c0e91fb 0xe4468988f0981f)) (q (w 0x99c13588fd11be 0x192247ec3f710fa 0xe2c40246498b7e 0x237c3278366900b) (w 0x121424086468c9f 0x237c1c88c0e8c8f 0x1e5c78c879a981f 0x3b40728d70996b)))) (q (q (q (w 0x36d4766828b0772 0x1cc417a8b09153e 0x9dc48288eb0efe 0xa2e19a80750d8a) (w 0x2e02475c58f0a29 0x127c2f949058486 0xefc1e0864e997f 0x99c009826b0766)) (q (w 0x17e40eb87168c9f 0x16344b9827b022a 0x1c5e2bf85f284f7 0xe4468949738b6e) (w 0x33ba6b2c26704d6 0x15fc2454cef8b1e 0x16fc75d4e958b16 0x9ee29e827a9d77))) (q (q (w 0x14ca5e1c15b1785 0x14fc2884edb8a86 0xcfc56a882c9dcf 0x3b6e2df8eda9dfb) (w 0x143277fc08b03b1 0x2b144204f038b1e 0x23ae2a588ea9e17 0x3772788c5b71a41)) (q (w 0x1aec44d4ddd89e2 0x2b9278cc00317da 0x2c5619f8385162a 0x261278fc10b06c5) (w 0x39438e4f218a96 0x4ac6e1851e9e4f 0x3682078c0f10e3e 0x332a591c54d1646)))))) (q (q (q (q (w 0x2ad41574f2d96ae 0x16ac22189e49e63 0x3bbe1108eee9e6f 0x1c8257fc28d15fd) (w 0xf47a34721866a 0x8bc1df8ec49e77 0x3d2e18e8b629e8f 0x27aa7a6c34b0505)) (q (w 0x111c30f45cb8b96 0x13f47734f6b851a 0xf401c8ee69edb 0xd14164403989fa) (w 0x162c5fb4ee786fa 0x3dbe2f985f70afe 0x2c2224cc0750931 0x3a55ac075156a))) (q (q (w 0x21227b9c5990b0e 0x10f4286484988a2 0x3e1603a80849f03 0x3ad27c7c5fd12ed) (w 0x35c0ec4eb58b16 0xf1c1a64f9781a2 0x159c0e04fa581d6 0x20fc3bf8c768383)) (q (w 0x3eb61dc857a98ef 0x1fb2666c57f1999 0xfb40f147ed8c7e 0xbf41b843ed83b6) (w 0x10e6247843885fb 0x1e527c7c2771f1d 0x3a946e0825905be 0x29fc37081d707d6)))) (q (q (q (w 0x2f8c2c686f70dfa 0x127423e8ded0cb2 0x14dc6508f610952 0x13f438a85350b82) (w 0xb7e2db89ea83af 0x143a1f5ccb51c05 0xa3453c46e18b0e 0x1bde31885fd11ca)) (q (w 0x30e21f5c33507d5 0x1814355827909f6 0x41447546059006 0x140407f850e8d57) (w 0x143c0198bfe8f2b 0x163c3558cc7033a 0x322c38348eb8492 0x1abc6918edb14f3))) (q (w 0x29fe2df854316be 0x88c0424be39b16 0x168a5ffc92b10fe 0x398261cc47d090a) (w 0x322e2b184c5093e 0x1394752c57f1cc1 0x3ad47468ebd0be6 0x3a3648e823d0a9e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2072663),(2,136905372786914),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,1261025489527685125),(17,99143871166988698312605766),(18,99512312578073),(20,108202661339683947196882988),(22,515044718533180521813973803150),(23,8892344074404938506399),(28,1121514519010779269),(32,8892199941622663151778),(33,12349530275),(34,51177630859696522518938014278050062342),(46,896316943107276935),(49,1261055726567235591),(51,1333122667527847943),(59,65288783381669163635449991),(66,36574286156359588261298184),(67,9887945740058032709636),(73,544755581855044992760196268165),(75,108313439240333),(76,101167350997015),(77,548888),(78,16778977439),(84,1491011),(87,113260906021007),(90,36574286156359588261314568),(93,1013430876397371551),(100,1033125767164584837124),(101,990910129817288852),(102,1477237857751449625),(103,124824616366432827151122451),(105,972894631594926228),(106,5071162016309453935514758474547380),(109,302092432050332777926875299860),(110,116010960257179),(111,968373436022988947),(113,1697917539571245111),(116,1261025489796145157),(120,31240779569487587382754323810999820660896341999620),(122,86321931657350),(123,65289927187903518518485139),(128,8301958157414907936913),(129,55617266207344130883035289),(139,139103321989303),(151,119998505593084561080967172),(154,66498779238556251364499604),(158,10330307299411780313096),(177,136901480063111),(184,207259619737620),(185,136903426236503),(196,1121518367436087446),(200,299612925046751744395705753631),(201,206716575621224),(202,4665489063924366846413394807013524),(211,12101532540045589946385),(212,10404391531424638009371),(213,72845418376549429549342860),(219,68010047216058627024666772),(224,995397782834733202),(228,703187724824897537175839735820),(229,837758051981418645),(230,9335065929974206136480),(231,623989487689483388551901184148),(232,12101532542244747419653),(235,5132006768031478356892467258917014),(245,481941791756042293),(246,1085498365033455778),(247,303566435420301727351683638885278209376392),(248,1135039612819611855),(249,136903493353625),(253,67405731727066671241920652),(255,8892330548759025148061),(269,711654512695975969),(275,69823804902881143901438114),(290,7674552683927042113669),(302,105564056264824),(303,13208413748962578186278),(304,13208413752811003355174),(305,25233924197),(306,1121514519011123350),(310,139102651064483),(317,5132043908952740012430879217565828),(318,65894242622850078675615876),(320,11544076420),(321,12080947332),(325,1072105342360443062519173914649),(328,108210298305266000844955695),(329,6641530511650326749316),(330,732949363142068962167430905862),(334,126455515504774),(335,126456052375686),(336,139104060186805),(337,56630687752217),(338,12101532540046328512520),(339,1819512527936503857),(344,108312969494662),(345,16711843942),(346,108510427488870803932897333),(347,1085473625686147217),(348,126039851738175487900819476),(349,32038895686789422668677150),(352,8892375605648100352162),(355,139103724904655),(356,102266259734690),(357,8783169758512061572844852945018933),(360,13134644787616005505101),(361,4575283464424686755886),(362,107598678058756990325727277),(365,126034501461787381667758092),(367,1013430327178879126),(369,1139516821214789805),(370,66497856833787026402869393),(371,1351821),(372,9335173998771600531618),(378,10920940921526195445785),(380,35062649253004379685158920),(381,6247440241682858900109815296753684),(382,6287809439765410196378456122703894),(392,1540287703248429078),(393,1783483730447704081),(397,959372835784401053),(400,8892168410377017901201),(401,869296994543485073),(406,8855513621806747746448),(407,131954281685136),(408,1612349146651205687),(420,9335178522164652056786),(422,1387141674136010772),(426,136903426236569),(427,1116976830227611700),(428,19647073881740212246355976),(438,56826192044970959208398996),(443,7181353014),(447,101167352012950),(461,16108069005),(466,13209201878897367900213),(467,1270082716897075218),(468,70428452257610098673991840),(470,100067639189659),(484,309521885896220999690804895773),(488,851279847053607069),(489,8302034753246813479069),(490,9335137989765186732189),(499,118209849516179),(500,139104395993295),(501,463926290983346229),(502,5111711971772587458231506138464396),(504,1135011022027219100),(507,12886237208),(512,136904298651801),(514,972894631593811989),(515,15503966420),(516,1540353673946251286),(527,80273342496835),(529,188022797295683),(530,423386195876323335),(532,887298196832829572),(533,896305396087570564),(534,950348591616016516),(535,124804368744580),(539,1013430876934627488),(540,1459221260285812740),(542,13691822212),(543,14228693124),(550,8296352310013454361379438493581316),(551,1071983719874216099),(556,117661570228358),(557,126457663250566),(558,126458200121478),(560,3837283093786831036438),(563,8302034753247350628505),(567,138551350992993),(568,9150670557827942711472),(569,1135044559480258590),(570,26296534901074885435695121),(571,869298644079050780),(572,1139516820879220884),(573,15053020595190753755202),(575,923326993851793540),(577,932334193106534532),(579,8892199938873548357792),(580,986377388634980484),(581,119860593524899),(584,10920940892387996278801),(585,36558191927280464109599749622318907532),(588,10920940922625841201177),(589,886468435123296013549608493126),(604,108210962388052657274740804),(605,16980517039),(606,544992186539212853),(608,2535556246633138567323417024053256),(612,8302007724499002450070),(625,14942295089804420415504),(643,9187451432339941802008),(652,7895918115861831000198),(659,1085473625686139025),(661,1035947224662728838),(663,1121502422369714326),(684,66498484090639526938181777),(685,7121271970451707658397),(686,869298094524965029),(687,55617340025839021009141783),(688,126035128804232467466305562),(692,1004404982089474194),(693,869295345343078550),(698,619042864544611909206187196570),(701,262463237744594294381683556356),(704,1391660117304483860),(727,981897982156210240),(730,1135029716073283614),(741,986407080079646870),(752,999917328870326343),(767,1884387),(768,999917878962176071),(770,312047590820269263303274160975106763141650114207432710),(771,124830814715678308998627350),(776,4464607518978239553558),(777,1085473625686122641),(779,13208364209916567142455),(782,139102919524565),(783,257522661221262924919569956886),(784,1044962122311327951),(786,15237433991081509568534),(787,3726535066004113006600),(803,14698586275),(804,1013428127618302105),(806,1013431976379195590),(807,959356339216719933),(808,1139543209829441698),(809,846777897163571333),(810,36573806527536961952342041),(812,15906414724),(814,1085495069048963248),(818,138554573168844),(819,69521204589670399349014662),(820,138554371571884),(822,201218077605934),(824,9335183028513058496716),(830,8523413689382341042342),(832,1080995317645164718),(833,31133049881308641494245398),(834,4464575984431777882137),(836,1085495616254386338),(837,8892407118750864081056),(841,1085498367650930864),(845,113945095885364726375833625),(848,126035128849273411609174061),(853,1013427027301343385),(873,1121523865061089433),(876,1008928925768999008),(879,139103322202327),(880,8080646798916378140820),(889,232759023920584092863374237704),(890,9187437920985398296600),(891,3800484181234002878517),(892,12886237305),(905,2213847999418753818644),(906,76472860098353095052304564),(907,8302034752697594978464),(908,1751936540138848260),(909,3481897),(910,1769950938648330244),(911,1787965337157812228),(912,35062058750020190508097556),(913,32038895664264827462058000),(914,107598678076773038303649797),(915,1823994134176776196),(916,1842008532686258180),(917,1126024165750956215),(918,8744747601617900642452),(919,3514653),(920,3547445),(921,15237258330353936097305),(924,64382089111547529435299997),(925,26296534901074886576562205),(926,1040432131183337622),(927,3514641),(928,16980386011),(929,14352044320389790793794),(930,1540282755446136851),(931,3252501),(932,19949194611137382822494212),(933,36574286156359588261314580),(934,16175128798),(938,1612345298226110519),(940,3514649),(941,3547417),(942,4464634540571238801430),(944,3318043),(945,84930433299070833855250452),(946,131951664209972),(947,3547421),(948,9335137974922451001506),(949,9298244507667832733726),(950,36574286156372233114869785),(951,1697914241036247095),(952,3252519),(956,31434469665966105446055953),(957,2433305),(959,3547433),(960,14499618272979467206722),(961,1783483730447679532),(962,8892330548760434614434),(963,1819512527466643500),(964,1652879341253935148),(965,1139543211641372845),(966,881479806750249125659288428580),(967,906280311455140562511805857838),(968,981902380337037398),(969,1261038134381191175),(970,990910679572979859),(972,2531609),(975,10920940922624566042631),(976,287231407963658335234835030038),(977,3800484190579449061429),(978,1400676115739500597),(979,170976205807638),(980,3547447),(981,1333122666856620037),(982,1261055728781877273),(983,8892344075504449691793),(986,36574286156374983437623332),(987,9150670558927454314672),(989,3252549),(991,15973769438),(992,137455128600798),(995,2892105),(996,3481929),(997,3514697),(999,999900284628230297),(1000,999917329072046230),(1001,14610298737421724516418),(1002,2150150844642001512495154605703212),(1003,3800484190579650388021),(1004,262472305868950137102397882384),(1005,80273342496875),(1006,3383639),(1009,3514711),(1011,80273342496868),(1012,116558031536260),(1013,864771401797632064),(1014,1333132013376667673),(1015,11437229051169768464409),(1016,972894631594459268),(1017,1134987379439861884),(1021,3514721),(1022,131951194325124),(1024,3062953366294790068313803915993096),(1025,3416421),(1026,968380035038994585),(1027,3481957),(1028,262474118076966323544475885574),(1030,990910129817165977),(1032,12101532542246559785030),(1036,963850593599782998),(1037,76170185763930494244798588),(1039,819735405523927094),(1042,1035908187637710950),(1043,684627416702812184),(1045,972894627433259077),(1046,9187347846801680384148),(1047,1008886589873487968),(1048,810728206269186100),(1051,3449209),(1052,1126003273486491802),(1053,1130524467044843668),(1056,657604719426961424),(1057,1040432681274671254),(1058,118761551470739),(1059,13134568226422339960885),(1060,8523409190731657134287),(1062,107605761626497342771732500),(1063,1035950523533221990),(1064,1612420065151197271),(1068,544994935452770340),(1069,76473450434697501013721236),(1073,8783169831047979684604077618421813),(1074,1134992872366907445),(1085,1139543210634780829),(1090,16980222140),(1091,8855306451275885043728),(1098,981897982155882520),(1103,1139543212514091221),(1108,119860996194508),(1109,15385052987364913676341),(1118,69823767986873899437777020),(1123,72844459150362295791755409),(1124,711649014467035166),(1130,28137207186817896339531111875770977452310116204548),(1134,37056632180424777868648959363538632844),(1136,15436030057),(1138,1603338098971279413),(1140,15385129552409084207124),(1141,557138307531822040482724389012),(1142,1121502422502916148),(1143,419248647587052302954082597544968549859344),(1145,10201726985),(1147,66498890031614532596768916),(1149,7932964725840985636894),(1150,10939588632),(1151,1540281106178498585),(1153,76473413518675958738165908),(1154,8302007728900270465183),(1155,828761849185075337),(1156,4464580473187864035348),(1158,137454390231218),(1160,139101979844796),(1165,1117012568181407864),(1176,8892199938873414262946),(1177,7268841412844082880644),(1184,8043753310768959438996),(1189,11437373174605322534943),(1196,1540278906014343187),(1201,123710025072775),(1203,16980345005),(1205,1139548160786137292),(1207,9335133486168378351764),(1209,8302021240249378316448),(1210,1540287703248216083),(1211,257522057164172478927826354196),(1213,1035926876180766772),(1215,1116972980930379896),(1217,2072798),(1223,136904768757973),(1231,11437445232199360462895),(1238,1008926177124515936),(1244,65969227100266819955277148344132247573),(1249,3800484181233130405896),(1254,131956026753228),(1256,16175055055),(1258,999919528296767623),(1262,1540287703718486098),(1263,828761848849604741),(1264,101167352160406),(1265,28412966809682178847457300),(1266,28412966809682178847457288),(1267,3579060201952221798408),(1268,139103053652156),(1269,999919528296767638),(1270,972895731106570438),(1271,1544791852162007048),(1272,1481735960290443286),(1273,886458763716739087168616841238),(1274,3383607),(1275,18740379517029239962648584),(1276,7564052382712138514580),(1277,15973728467),(1278,119998505593084561080893444),(1279,544759509646406076895413289100),(1280,9187325324955051303060),(1281,28412966863725374375903240),(1282,1540282755446104086),(1283,1130524467246309524),(1284,9335115471769868869780),(1285,11437373172956055117855),(1286,16980476124),(1287,8486470664936548933766),(1288,56826191963905616159858828),(1289,139104194666711),(1290,9187469458837173674137),(1291,93091568025196665124397081),(1292,1004420928095289396),(1293,13208364209916567396422),(1294,16980345020),(1295,8117540287063797440665),(1296,9150310206077084893214),(1297,28317776302992558027903688022702974432708674076676),(1298,31433842359554766616559624),(1299,76473450380641657678979229),(1300,139102986444981),(1301,1013430876934242463),(1302,1013430876934512799),(1303,7969804170244596858910),(1304,33249297426095927156465746),(1305,8486204919017993150497),(1306,16779190503),(1307,16980517095),(1308,31433842359558615108583432),(1309,108211478923908868997890135),(1310,16980476092),(1311,84122639171612),(1312,9187437916045448609949),(1313,8486371572000918790322),(1314,11363739315200122454036),(1315,139104060145843),(1316,1085489568135143596),(1317,30528955852337956302037014),(1318,959370087072440467),(1319,869295894964723865),(1320,3088693),(1321,16980386007),(1322,881506399539414137165385465861),(1323,139102986444957),(1324,1261024939771871249),(1325,86321931657268),(1326,3416373),(1327,1139543210634526877),(1328,3468379737510031597590),(1329,139102516584605),(1330,1139511323186667673),(1331,6641553030194527731764),(1332,954851641957023808),(1333,7895931627206777421888),(1334,725165861937872960),(1335,69292256807205571728209434992437534756),(1336,1612349146651205719),(1337,3383655),(1338,596755108134178589692453453983),(1339,65289927187904617560219783),(1340,128108004434054),(1341,1013428677374107801),(1342,1013430327178428571),(1343,136904835866839),(1344,55617340012301285031919703),(1345,1013416029701980302),(1346,7969862734086948462728),(1347,66528238657544),(1348,1085473625552068770),(1349,1333122668668682257),(1350,1121498015665127448),(1351,1337602078234935316),(1352,711652310518341665),(1353,16980492510),(1354,1261055728110739476),(1355,869298644079460476),(1356,1121496924677243028),(1357,1139514621721690274),(1358,959382182505381981),(1359,11363716799950899028004),(1360,1139543211641315501),(1361,1139531116677685405),(1362,1396149973036736550),(1363,62871706505693199774892168),(1364,869295894964723869),(1365,10920940921526195453990),(1366,11437373174605322559519),(1367,1603336999258325045),(1368,7121271929760917979152),(1369,1085498367650955437),(1370,3726481014562448678934),(1371,869298093920936096),(1372,136904768676053),(1373,139104395894989),(1374,9298244511517264707756),(1375,138000387637410),(1376,1477236207812902937),(1377,549697972062271710891632468118),(1378,1261023840260243473),(1379,1607802660835196936),(1380,1139547607204798626),(1381,810727104274112564),(1382,66497856896837421320347788),(1383,12101532543345400250393),(1384,1966185),(1385,1261096408027660296),(1386,869298644079460514),(1387,120410818732189),(1388,1391629878721413128),(1389,2924873),(1390,1067419639053328420),(1391,1085491219684073617),(1392,828761849185280148),(1393,31435023104301719850500104),(1394,106115154485398),(1395,31433842368565814363340808),(1396,8301904129063323426973),(1397,136901480063126),(1398,864776896871931929),(1399,6937173413731375961323562964074583),(1400,139104395911375),(1401,11437274089914821238809),(1402,2072814),(1403,9187442420738211446838),(1404,819741999438700567),(1405,138000991436839),(1406,1265563178176503830),(1407,1396172513025105942),(1408,1396161517908705302),(1409,153933775577110),(1410,1540295399829979158),(1411,1261037034869563397),(1412,1333121018595950600),(1413,990909030104334357),(1414,1333121018595950617),(1415,76472675112910429073121300),(1416,1126024165952250003),(1417,959367336615452819),(1418,106115154485383),(1419,1612345298226176038),(1420,1121523864859771033),(1421,3800484190578844942344),(1422,1540282755445891091),(1423,1134986279256596529),(1424,11437274089915827929119),(1425,75263491529841504213434500),(1426,124258908332187),(1427,53199193175658590463164552),(1428,15973728443),(1429,7084252354570109820981),(1430,1121523865061073049),(1431,136904768659609),(1432,299616552193001333677013278740),(1433,1540287703248683030),(1434,972895731307806868),(1435,100617461948569),(1436,139102583685172),(1437,3837386685926659776537),(1438,14228070505),(1439,1121523864859844761),(1440,113260906135695),(1441,1337586683192967176),(1442,1121517267924459668),(1443,1333122667527847961),(1444,1121520014622883892),(1445,963859941059395735),(1446,124825649627337670324174870),(1447,7121271974299998355601),(1448,136904298913976),(1449,136904298897592),(1450,136905372786872),(1451,963857191877664901),(1452,1013428127752831126),(1453,1013428127954141332),(1454,1013430327178879174),(1455,16779059415),(1456,16779190447),(1457,869298643609600157),(1458,16779059359),(1459,16912425077),(1460,60150848751903525773131908),(1461,14899863727),(1462,15237479035876493942822),(1463,31133566489222998084861974),(1464,869298093987979417),(1465,995397782700515474),(1466,65288783476258500376731781),(1467,8892199939422029086877),(1468,7261672121658935789450960589914178),(1469,93096623288784281955393589),(1470,11363757332347545362452),(1471,8892344075504450134176),(1472,8302007728900270194847),(1473,8892344072205848141984),(1474,8486331036855090684057),(1475,1071983720074371111),(1476,9224421502573895671986),(1477,972894631594328085),(1478,1121528813870317752),(1479,869295894897680544),(1480,8781442908838572581009),(1481,1040432681274720431),(1482,16711442534),(1483,1013416031648350367),(1484,206716307144807),(1485,9224218816401005338781),(1486,1013431976379195542),(1487,299616552193177004301131112470),(1488,66497856896837421320347796),(1489,138552693170293),(1490,131955757473863),(1491,1117016417209884792),(1492,7969952822025031950489),(1493,130857387475110),(1494,1477288986652835848),(1495,968391031027835033),(1496,869295345141801113),(1497,7859209291242790887558),(1498,1477237857751433233),(1499,8892199939423304171680),(1500,7121271975400583848096),(1501,16107118697),(1502,8523224525002509566087),(1503,1080963976730959895),(1504,13208364209916567281702),(1505,4503227301542266204636248473313425),(1506,120410953269398),(1507,9298023808193663434908),(1508,2048111),(1509,1076461478293684399),(1510,8191286701821508403345),(1511,69521536486930945859100822),(1512,1013428677844287638),(1513,131951059542065),(1514,7121271975400382398614),(1515,1396163716931960851),(1516,11437373174605322436639),(1517,9334903782793958301858),(1518,128108608250023),(1519,6494006103054195196039),(1520,2454458795565067020058235112759321),(1521,16711950551),(1522,1139516821281816738),(1523,1139516820946174112),(1524,1949875),(1525,7969952822021810364549),(1526,25233924212),(1527,132506050724002),(1528,138554572218433),(1529,9297978755151536250903),(1530,122057469034658),(1531,1035947775090065607),(1532,1035951066040426535),(1533,8892344075504718643407),(1534,1085491220020134095),(1535,41209719079429883989578402274012725256),(1536,1612345298226176055),(1537,1080969476370210990),(1538,98964167532596),(1539,138546787590249),(1540,1139540462392541341),(1541,8302007728900203085969),(1542,1603345245797105669),(1543,1139516819536814132),(1544,138554572800097),(1545,66497856883338167377436820),(1546,131957301944485),(1547,136903627808952),(1548,262474420603587145679784525828),(1549,15237762763203378135127),(1550,711647910324084761),(1551,65288783476248604302254213),(1552,6678505075586893078685),(1553,69521425950599287017750662),(1554,869295345208860817),(1555,136905305546936),(1556,257515709196756299360782983176),(1557,1130504673687797908),(1558,7121271974300132548756),(1559,4464634540572312649736),(1560,16980304031),(1561,31435023095294520595759112),(1562,9150589481488167305336),(1563,1135007168165584950),(1564,1135030266232430748),(1565,108313439338637),(1566,1261038134314082321),(1567,725166955476254736),(1568,119860593524933),(1569,1080985420899664029),(1570,13208337187768711561271),(1571,8117540287063797440669),(1572,36573732709031619284221974),(1573,1139547059462307960),(1574,8117540287063797440645),(1575,136905372786910),(1576,1396163716932059143),(1577,8892366593502519410822),(1578,138552692973633),(1579,8486331036855090659462),(1580,7859141737249454104708),(1581,68009936535594184767340680),(1582,93091568047714663261249556),(1583,122609976639518),(1584,9150233644883486449693),(1585,65289853441463470026653849),(1586,137454457438383),(1587,846779546430898324),(1588,1013430876934693072),(1589,864777999537676313),(1590,869298093987979421),(1591,9335174015816044224660),(1592,1396198901773951014),(1593,72845455265533977341075596),(1594,7674638256168252850309),(1595,1697914236673753113),(1596,1639378441399271473),(1597,869298094457921684),(1598,1080948026832748574),(1599,136904768495797),(1600,120411020517574),(1601,7895918079571503816727),(1602,1139543211641413794),(1603,69521425955105635693084806),(1604,131407076188294),(1605,1004424226965717044),(1606,4564077015301645584507787325751447),(1607,14966907031),(1608,136903627571353),(1609,9298127387684947132540),(1610,11437229051170506792998),(1611,138554572218465),(1612,3088737),(1613,136903493345433),(1614,8892344075503711551645),(1615,1004420927289032734),(1616,1139534415213011140),(1617,136904298659993),(1618,9335065929974743072916),(1619,13208337187768912715823),(1620,9335137974922450845856),(1621,136905305686112),(1622,999917878961578119),(1623,1085494516742758562),(1624,1126028014847058054),(1625,972895731106242695),(1626,1391668916484759605),(1627,8191327264458147291289),(1628,1139543209829400738),(1629,10921017483819506597896),(1630,119687567256963715040862274),(1631,8302034751047857709216),(1632,69521204589670402033369222),(1633,7969822189595405721735),(1634,13221855397),(1635,7969822190145161560199),(1636,1013429776952729733),(1637,828761849185075332),(1638,1013430326977396884),(1639,52896666541324006669254792),(1640,972895731307823254),(1641,108205650081585031507910743),(1642,10330568530181138620424),(1643,56826646987983072070380302455355416580),(1644,1540287703718486038),(1645,127005942538415),(1646,106115489988641),(1647,1139543211641413805),(1648,139102516682909),(1649,8265145769249180598430),(1650,272378244514564324466885181462),(1651,9335043411976606220476),(1652,990910679573217349),(1653,8191183131675737817250),(1654,463924093771833369),(1655,1013428127954018461),(1656,14899617967),(1657,126455716831366),(1658,1855540226450571272),(1659,8117526774614708363417),(1660,7969961830873688367239),(1661,977398225181523992),(1662,8892344074404938121361),(1663,990910679572709523),(1664,544992183452082198),(1665,201218077605927),(1666,990910679573217413),(1667,7268863942938726662278),(1668,138000991567895),(1669,544758000333941088814342766726),(1670,544758000333963606812479692934),(1671,62871706577752443885592712),(1672,131956831363177),(1673,7859141737249454194841),(1674,16175055023),(1675,206716307046453),(1676,8302025742199402438809),(1677,106115221553185),(1678,226507516444776),(1679,8191327264458147045511),(1680,999917878962176135),(1681,1130525566757953671),(1682,8892344075504718160017),(1683,1013430877135978650),(1684,1712335),(1685,228706539700328),(1686,123709488275606),(1687,136903694753945),(1688,14899699867),(1689,1080981018826154118),(1690,1139540462862344349),(1691,118211795476633),(1692,139104060448981),(1693,4462669916623847844076646281920645),(1694,1139528917520195737),(1695,8302025743848334467232),(1696,136903760986136),(1697,15973753039),(1698,16175079631),(1699,14647106643980540108804),(1700,136905305563160),(1701,8302034751047790502041),(1702,1013416031648391321),(1703,8043649714781443809426),(1704,65289115531152180200521876),(1705,1040455772629680294),(1706,136903627645081),(1707,93091900341310668878880793),(1708,1139548158973976733),(1709,136903694655641),(1710,16174932127),(1711,15973752991),(1712,1139548160517480621),(1713,136903694753973),(1714,959372835650035865),(1715,864792845495762997),(1716,8302034753246813479057),(1717,6715326495144419672197),(1718,1607818055877165076),(1719,131957301747884),(1720,262463237744553761983627837444),(1721,100617461899414),(1722,972895731106570390),(1723,117653515968549),(1724,1134986279256858705),(1725,1040450275608510671),(1726,13208945174268498165830),(1727,1121518367436087431),(1728,1121523865665151129),(1729,136905372786904),(1730,131957436235919),(1731,1013430876934635615),(1732,3800484194429417340950),(1733,136904768757975),(1734,4095654608808867905580),(1735,136903694672053),(1736,232759023736076107084845989908),(1737,1013430876934234269),(1738,136905171468519),(1739,1013430876933709905),(1740,544759510679549850211432243333),(1741,909407),(1742,1040432131183206535),(1743,8228117152769424744599),(1744,9187437930889862357145),(1745,7969961829224420925593),(1746,136903627546777),(1747,7859141737249454055556),(1748,136903493329049),(1749,869278299288141848),(1750,7647037927400250294098805846867993),(1751,1013432525396312088),(1752,16980385951),(1753,7932987261437885997188),(1754,1387164214124494868),(1755,950360688592978068),(1756,1261043631469527057),(1757,4058747622506614882342),(1758,954848886466486293),(1759,1540347077346385942),(1760,864795044384989340),(1761,119687567288493311217205314),(1762,8117526774614708363397),(1763,11437373172956055117849),(1764,1071983720075411495),(1765,10920940921526195453960),(1766,299616552192992326477624320022),(1767,7969822190145161552008),(1768,1396172513494884405),(1769,11437445230550092865561),(1770,68009752068149049088393352),(1771,9187514498681872752846),(1772,25233924149),(1773,1035929081647349934),(1774,8892344074404938391697),(1775,10957888430329154650148),(1776,31435797822529465640943624),(1777,1477288986652835865),(1778,126035018222850515277332499),(1779,62870046294216368882516103),(1780,7933059319581075726472),(1781,8302034749398522790045),(1782,1139534415213011077),(1783,262474420603564631530274086916),(1784,968375087236694169),(1785,126457663250599),(1786,36573843357952170841579545),(1787,1860047126156582967),(1788,1860043276791988246),(1789,69519949954306081099792409),(1790,35061062616831361401692180),(1791,65289853441461269392728214),(1792,30528586971505176942649375),(1793,1387164214594281522),(1794,126457663250575),(1795,1400675013476409397),(1796,17614096554156082120614521895129235460),(1797,11363757363134139375652),(1798,1396149973305188390),(1799,487301963811353673864000347708434151735300),(1800,10920940921527000735752),(1801,1477237857751433241),(1802,16779059419),(1803,15089828501747556081668),(1804,8781650099163597668500),(1805,6826106039326153900084),(1806,8892402629996791070865),(1807,1477237857751449617),(1808,31435023104301719850483720),(1809,257522661627167870579594543126),(1810,71939609680768615469858967),(1811,869295344537772182),(1812,1261055726097432583),(1813,131956496654540),(1814,6567788573550717616156),(1815,1085491220019667089),(1816,132506655137951),(1817,1477237858221195271),(1818,16980386004),(1819,869283245211238428),(1820,8264573720276410548248),(1821,10330316308810393894920),(1822,9298028290349390544948),(1823,9297992278594801811480),(1824,49183545467200384353816668648668971012),(1825,7121289988698641997972),(1826,58337349301477045922070652),(1827,126455515504783),(1828,869295345343185049),(1829,76167972019532010070442038),(1830,10330568511489306730504),(1831,1035934029449699488),(1832,869283249036984348),(1833,1013432525396541492),(1834,6678424000340991131676),(1835,14905446628856175190060),(1836,106113812078646),(1837,981897982156128310),(1838,1135026966690889852),(1839,1035947774888738918),(1840,981897982156111924),(1841,6247244631740855145399419461148678),(1842,9335137990867785523362),(1843,13134604257418516668452),(1844,14905446628856040955950),(1845,9335137989766461898914),(1846,5756032705080064180249),(1847,1818735),(1848,5608458752490387791896),(1849,53199193144132843315757192),(1850,1139516820879048857),(1851,58337386136381010359820311),(1852,486445391383289909),(1853,1013398437112578076),(1854,684615317376630808),(1855,6641512470309486649396),(1856,1116971880478351369),(1857,981897982155915292),(1858,6678405983748827086872),(1859,101167352135703),(1860,9335061429123894853728),(1861,8264965591174996852832),(1862,75264524615063077005762612),(1863,8892344075504718569632),(1864,8892199941622662971552),(1865,9150409306713055330424),(1866,1013431426489106595),(1867,72544367756494954472661146),(1868,9150598493085333971064),(1869,1117015316825890936),(1870,9150233644883486449689),(1871,1013431426018943123),(1872,5030587289350263676379811615522936),(1873,69823509836056703310332101),(1874,68010231773583454718296116),(1875,1117016417612955768),(1876,1121528260959871072),(1877,72846340790330252751814813),(1878,8855153311844110745732),(1879,1080987616432824348),(1880,3657466509564609364549745593785629328673931268),(1881,287228385206301860954808418323),(1882,8892344072205713907872),(1883,8523413693229088104591),(1884,15973753051),(1885,1035951623783374982),(1886,9187491980683265704089),(1887,232759023551541112353339916308),(1888,139104395845791),(1889,9335178518313542369437),(1890,18135842811238431282331656),(1891,391858251249369095),(1892,1477237858892283921),(1893,1121528814003601508),(1894,11363757363133736697901),(1895,18135842811238431550808072),(1896,2072783),(1897,972894631259168916),(1898,1261061223655587857),(1899,1139516820946133145),(1900,67103352950414751847989380),(1902,1391626030229389320),(1903,9335174030108284944436),(1904,136903627563161),(1905,123153423343712),(1906,10939736169),(1907,6789226073525979463830),(1908,9150296695277598482455),(1909,1139537714083274914),(1910,136347495342117),(1911,2398315440155648008200),(1912,105561237299264),(1913,596756619291453109079238787232),(1914,1139543209560785053),(1915,287234733911821994499751952420),(1916,36573732709031619754123286),(1917,8264843959344669401113),(1918,75262753538481367301767316),(1919,56825896815999337094086801),(1920,139104328925358),(1921,8302007727800893079709),(1922,31434469602902515785039889),(1923,1139542661952872654),(1924,139101912424544),(1925,693290553105494736056518647830),(1926,1139548160786137297),(1927,68009751991577410062631048),(1928,8302021240249378291847),(1929,127008492904655),(1930,8892344059559383679133),(1931,16108011625),(1932,1693437030895902744),(1933,138000991568022),(1934,1126032413497762011),(1935,7859159753297432559769),(1936,1013429227532525654),(1937,8191340745017036873878),(1938,11363716796102272516101),(1939,118779396986059571631013892),(1940,702645111263600673),(1941,614086269680406192556596240504),(1942,529893954080368112887011664020),(1943,1035926878462746676),(1944,31433842359558615108599816),(1945,65894058146376852752597022),(1946,1080987620594008268),(1947,29319661214925547374821384),(1948,12080455732),(1949,990910679572848773),(1950,1121523315305021464),(1951,136903694753975),(1952,1121520016569147575),(1953,1139540462392582301),(1954,869295894964707473),(1955,309514328670786163637647212552),(1956,10330613578273650843665),(1957,7121294490099111927953),(1958,11074043957),(1959,100616455241779),(1960,1080949678985715737),(1961,6004321182859828938084939829657605),(1962,66498779238544706290983045),(1963,557121078272726585324201902213),(1964,8191286701821508370577),(1965,8301967166263765680273),(1966,1130530512345358486),(1967,9335169515514951745656),(1969,8744747601617900683469),(1970,262463237855265752723526688774),(1971,14027366532),(1972,108211479504938641937719383),(1973,3837386685925653102614),(1974,1121514519011033236),(1975,69521536662592225671700640),(1976,72543851193610551338565829),(1977,995412629462950021),(1978,10920940921526195453977),(1979,124825428261900788135673878),(1980,15385471823781741166645),(1981,9335174029560744943764),(1982,12101532531250101272584),(1983,51509734987502575441508606129532452868),(1984,8117540287063797629060),(1985,1139537713613258909),(1986,4464634540571238801428),(1987,1008928926440464542),(1988,9335047913926496256052),(1989,7674732831760427630725),(1990,15385435794984722268213),(1991,31435871794160492026937364),(1992,990910679573102613),(1993,116010826260646),(1994,1387164214594297909),(1995,6936696433976968110220),(1996,15237474527328594223135),(1997,1139534964633067703),(1998,124825391359385098349092908),(1999,1121498022309003316),(2000,11363649242107862032389),(2001,8302025742199268319385),(2002,11363757328497979400217),(2003,990912329042010308),(2004,15237479035876493942839),(2005,31133308234793320089567240),(2006,20771337532983820924986806187289886724),(2008,139104328851669),(2010,15906414739),(2011,711652309847171095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34ea76dc66b1abd 0x2c269dc4810b26 0x19044944f618616 0x270c20089149f5f) (w 0x1904492897b00e6 0x217418c86cd1246 0x17e453382531f67 0x24a42a785d909d6)) (q (w 0xcb43814fb9923e 0x3ee42c5891c865b 0x16e42df85c31cc2 0x33f61298cfc9f73) (w 0x3eca418c1431061 0x3e7c2a78fb90f5e 0x31c27d9cca31252 0x11043ba853913ea))) (q (q (w 0xa3403989c3055a 0x360c36689250c56 0xc641fc8fb3123e 0x21746518f9f151a) (w 0x24a474687af1182 0x3ee4491854f02d2 0x20c60a68830951b 0x2cba3dfc7bf0c51)) (q (w 0x386c3684b2f9f5e 0xd22638c54d0d8e 0x3b442e48e610b2e 0x1b7429f84fd1306) (w 0xd264968b39125a 0x37de0ba8df70ea1 0x4521a4c3491239 0xa4c3f84e8d8012)))) (q (q (q (w 0x13942758e609f3f 0x9ec07e82929f5f 0x150c6f681d71ef6 0x16dc7d741d796a2) (w 0x241213dc5f30bf2 0x56c5ce45b789e2 0x2e0c75a8ea4920b 0x30213dc53d04f6)) (q (w 0xe0414e8b41009e 0x134434382eb11ba 0x1c0c36886cf0592 0x1ac41a283470e0a) (w 0x105c1f8823f1bb6 0x2d541948f45083a 0x2a04294891e9683 0x169436886b106fa))) (q (q (w 0xf7433b8bef0e06 0x249449188df16c6 0x306c3fa4ea596aa 0x7d42f1891f0702) (w 0x1ac438285a50ba6 0xfc412d857d1bb6 0x107420b8ea51146 0x8b45aa89251e72)) (q (w 0xd243738b4110ba 0x3d1643f892111be 0x1f1e2f187c71769 0x3dee2018c711239) (w 0x24945548ced1181 0x24ac46f8b550d12 0x3ee609288c09f67 0x3dec43f8fb31251))))) (q (q (q (q (w 0x24827bdc92b0d9e 0x247c4958f7b1692 0x3dee5b1841a9693 0x17da7d9c33b0af5) (w 0x19046ca4fbb9a52 0xa8c4924fbd8cde 0x23b443f89291f7a 0x24ac48f8b49072e)) (q (w 0x3efe2e981fe9693 0x3f065398bc90661 0x32bc32086931431 0x313e46f866f189e) (w 0x69c225802b0e4d 0xb3439186150f0e 0x126415686a7067a 0x29cc38d87c906e6))) (q (q (w 0x1d5c1fe83ff13ea 0x2c0c31b89f70ea2 0x2464091828d00ea 0x313c4928403124e) (w 0x237c7df88c1042e 0x24ac5a48be31242 0x1ac47528a42855b 0x24c420b4ea5989e)) (q (w 0x19dc5b18ddb1263 0x24544768ea50e06 0x2d2462788df055a 0x1a2420e42ad9256) (w 0x386c2a382470daa 0x100c46f82ad10fe 0x1072156cb491256 0xab449446d5848e)))) (q (q (q (w 0x24ac60b891c855b 0x4640918a2e9693 0x1b8c4ea8cb0945f 0x34c0e78a191902) (w 0x13f429f83490dce 0xf243c44cb19572 0x1d5436b833b0cda 0x27d45398fc106e6)) (q (w 0x1d442fe8df70602 0x1d4581892313ee 0x32c4517862b01c2 0x15f428b89271572) (w 0xab445182230692 0x2f8c490839710fe 0x24a46278925051a 0x24744958b4911da))) (q (q (w 0xab429f891c855b 0x19bc6ca42ad9256 0x1b2c15189250793 0x21fc156891f11da) (w 0x100c495891d18e2 0x2d0456547899252 0x249415189151e8a 0x1e243678b550d12)) (q (w 0x31c4490887f1252 0x100c46f891d0a92 0x247c49583490dce 0x39fc4764789855a) (w 0x360c49286d1072e 0xab448f892b0f12 0x1e264c7891c855b 0x3db2156c2ad1251)))))) (q (q (q (q (q (w 0x2d8a476c0e10862 0x2aa411a8419063e 0x10747a5841893ef 0x2ce40c9892c9553) (w 0x2484533827a8327 0x2b2e50c853484f7 0x275664089d508b5 0x1c7a26ac4d51ec1)) (q (w 0x2472032c06b00ca 0x3a5c384406b8a96 0x313e4fd89ec9693 0x34a473085650e09) (w 0x313a638c49f1916 0x14ca263c4c70986 0xb2640c53f09fa 0xb618e823f0142))) (q (q (w 0x2f0a549c5cf1525 0x31c42f94bc38466 0x115c29b4c8b8bee 0x36561948e1c9963) (w 0x14da5f5c10917d5 0x270a028c4fd00a2 0x217403989c38632 0x116c61c84cf048a)) (q (w 0x53c48a814d0882 0x31c459789250dce 0xd242a084fd1a0a 0x248c54682ad122e) (w 0x14ca122c8311256 0x13f406982451432 0x91641881090a82 0x322a50cc70b14cd)))) (q (q (q (w 0x9ec4944b2f8b7e 0x916122870d0e16 0x3e2413dcaf11251 0x13f4122892d1a0a) (w 0x2482122c8310a82 0x13f42a0824517a2 0x24b455d8aca9063 0x13f449488310e16)) (q (w 0x2482122c2450a82 0xd2454688318e1e 0x91449582ad122e 0x624068842a848b) (w 0x3982565cc811afe 0x447464c718b16 0x386e04f80c29bef 0xc741918b631599))) (q (q (w 0x237c7df8928863b 0x387629e8b2e959b 0x248410b8acd1181 0x91443f82091c3a) (w 0x387449082231146 0x2b36122887f0412 0x21fc70ec07115c5 0x398642e84d90882)) (q (w 0x398273fc6e30e09 0x322c08c85ef04ae 0x14f45e885bf0c9a 0xab4602824509fa) (w 0x27444944245959a 0x286c681825e959b 0x286e08c875c84bf 0x14fc6828acb1689))))) (q (q (q (q (w 0x1c4448b4d0389fa 0x31c62bf8c709cc3 0x32046bf8a791571 0x3a5e67d850e9d1b) (w 0x1c444ca8e35130d 0x3b47934e358e1a 0x1c24358837a9d4b 0x126e25a849a9e4f)) (q (w 0x12d60a581410fd1 0x6bc1c180af03f9 0x3ac4574f45868a 0x3d8648f8f4b9116) (w 0x3f060758ac510b9 0x39725bcc60916f1 0x48438f4fc38b76 0x13b4787411b8236))) (q (q (w 0x118c56985f49e1f 0x1b94113446389b2 0x3f163d689a095a7 0x2ef27e3c2151139) (w 0x2fc44ad4bbd8296 0x4343fe4bf193ae 0x2f4c4ad40fb81f6 0x28c27380c09f93)) (q (w 0xa6c22a8d529f97 0x302e12b8c0a88ab 0x1c7a09ec0eb0279 0x23da074c0e900c6) (w 0x23c247bc2470b32 0x23026a9c81904da 0x927e6c8cb19de 0x116c29b4fcf8a2e)))) (q (q (q (w 0x15fc2c5891a9fa3 0x97637c825c9fa7 0x1b6237cc58d1d11 0xb6404346d98b8e) (w 0xb6602d852a810f 0x2412295c39316a1 0x9047ad49058b82 0x192612a86489d13)) (q (w 0x3c4270ac6e31c29 0x152478145038a06 0x3c462a28f209e07 0x131a789c5c31e25) (w 0xe2c36844c78b9e 0x3b363618ecc9eb7 0x2b3a69dc00b1a75 0x173c6274acf8c6e))) (q (q (w 0x2b4e3568ad2989f 0x1262591c10b1645 0x18c47c744998c6e 0xc76125831c9f1f) (w 0x3c124fec42313f9 0x3947594f058632 0x29563628a549d67 0x3732097c423025d)) (q (w 0x4ac75f4dcd8d7e 0x3dae31b8f6a9d7f 0x218a0cacd750329 0x18c416548638c62) (w 0x4d608881348597 0x272222ecebb08b9 0x1b8c78e4ebb8c66 0x160c2dd83d29e3b))))))) (q (q (q (q (q (q (w 0x2afc181862287a7 0x3c3fe46238d5a 0x2f1e15e8bc69fab 0x10ac2168da3103d) (w 0x25433184b09b47 0x440aa8c229faf 0x6fc6a78c669847 0x32541544c67999a)) (q (w 0x1b0c1e38a16992b 0x163c2a48d92942f 0x34862df8d209a9f 0xd8267fc0fd19fd) (w 0x1ac45698ad50aba 0x1c1c38286190cf6 0x170465f8b8086c3 0x1866001899a8abb))) (q (q (w 0x1abc23e8d23190d 0x2e062df861895a7 0x2e042f784eb1389 0x131c2f74b818b2a) (w 0x1b7c5c08e5f0b7a 0x262a36fc6190b2a 0x1b7e30c86df0a7a 0x22ea5c0c15d0705)) (q (w 0x10e42344d938006 0x2bec384443988d6 0x265257dc66b0c2a 0x356c1a44fd98a96) (w 0x1c5e2dd87169fb7 0x28ac24f84c91cb9 0x13262a7823d0e2e 0x15fc72e84e513b1)))) (q (q (q (w 0x13ac4ec4a2b893e 0x10dc2dc8e5c9fbb 0x26927efc54f0be6 0x22ec0c4887508ea) (w 0x9240c182530bd6 0x236c5158fdd1fbe 0xe5c4af8c9b128e 0x11d66518395125a)) (q (w 0x32046bf8a79131d 0x17da515c5bf132a 0x1bca53cc5f3093e 0x1cea379c3f900ea) (w 0x2c7e45d8253163e 0x29ea6bfc63d1b95 0x3972264c54f0992 0x17e42e185b90b16))) (q (q (w 0x11d40c18dcb9d7a 0x315a7eec54f16a6 0x2ee60a583a91772 0xc640398de1137d) (w 0x1fcc4328cc910ea 0x4fc38b8d4f12be 0x60c3158a7b028a 0x263c7ee8947072e)) (q (w 0x3f6c4ca8c9b16a6 0x153c6e5413f8a9e 0x51609f84c908ea 0x257c0a28249163d) (w 0x13244a3839711b6 0x153c7ed8c9b16a6 0x265409f8a2b134a 0x360c15189c8827f))))) (q (q (q (q (w 0x226c51589a513b2 0x1e941b94145827e 0x13262a4899488eb 0x2b6c5674145828a) (w 0x14544d28431155e 0x3ac45d858f168a 0x363c4e4892d0bfa 0x4fc44d89d91b06)) (q (w 0x26fc2648145128e 0x257a515c0e1132a 0x13b47e14b1f9e7e 0x17e42f9843711b6) (w 0x82410a88750b1e 0x189c51c8f051176 0x1d46c7892d04ee 0x26fc31e813f1136))) (q (q (w 0x251c2648995163e 0x17e2515ca2b028a 0x93462bc4f10b1e 0xc6431388751176) (w 0x27646c78a2b125a 0x26fc09f889b00ea 0x251c2648995163e 0x29cc4f9413f828a)) (q (w 0x132641f88330f52 0x27ce31a828d1732 0x28ae0d885830add 0x2f5a58fc28d1b75) (w 0x267c5114bd7850a 0x1b8c0d88b48933f 0x2d260c28bb89447 0x2ee637185cd0e09)))) (q (q (q (w 0x26fa0dbcfd9036d 0x178c3fb883704c6 0x147c34e86c88fef 0x1f0c3e587dd107a) (w 0x15c467b84311d92 0x1adc19f8bf30fee 0x332c46d85ad132a 0x21d46bc82090c7e)) (q (w 0x6dc4d9823b04a2 0xabc09783128d3b 0x20cc1fe877f0fba 0x2fcc1318ef9107e) (w 0x9bc13f8843128e 0x7403988db13a6 0xd943398be88fef 0x26fc4ec87f71c8a))) (q (q (w 0x16b412888750c7e 0x6dc4d9823b11b6 0x29cc6008e3c8fef 0x111c4df846b0f86) (w 0x27243fb869c906f 0x21d46bc8073106e 0x6dc4d9834b04a2 0x2edc4ec41b78c7e)) (q (w 0x6de0db869d9226 0x6dc3fbcda913b5 0x20ac2f141b7932a 0x1f743e487f5176a) (w 0x15c43e347f58fc2 0x13dc5d48a1f0862 0x18fc6bc87f50a3e 0x21d446d85ad0fee)))))) (q (q (q (q (q (w 0x614128823b1366 0x4644ca820904aa 0x1adc5ba47c7836e 0x1f1c34e47f597d6) (w 0x2a7c7b28a448d3b 0x50c3f947c78d7e 0x1adc62c482b829a 0x139472e48379646)) (q (w 0x3f6475a871714f6 0x3462421c9d9047a 0x2e7a591c4ff0afe 0x236c5f983f91b0e) (w 0x38fc1c8884312be 0x12745b38169070e 0x152c0858515180e 0x276c2c5880d134a))) (q (q (w 0x145421d8ccb027e 0x152c085858b1da6 0x2dd633486949087 0x210c72e8d4513b1) (w 0x257a421c9b31646 0x20dc4ed87110d3a 0x6743fa882b134a 0x20de421810b032e)) (q (w 0x15945d4c5630e09 0xe44388895e8acb 0x2ed61ca89db1086 0x158c6564837906e) (w 0x13f401981cf00f6 0x6dc4d2880d175e 0x210c2ec8251048e 0x6de0858199106e)))) (q (q (q (w 0x1fde421846f0fed 0x73a0dbcbb5036e 0x269440684fd0aca 0x42c3fb8a850d3a) (w 0x6040c188430bb2 0x36da0dbc837036e 0x15960858beb0062 0x15344ed87111085)) (q (w 0x1a744d247f7836e 0x257c5da810b0a82 0x6de4ca81b70fee 0x2d43a8869f0e65) (w 0x1a7603a81231606 0x15ac79f8b490d9d 0xb8e1ef82e28d3f 0xbbe17784af0cd1))) (q (q (w 0x11c21efc2171605 0x1c2c15644af8cc6 0x24a47c48c848e67 0x237c399892d04f6) (w 0x1947be846a84f7 0x19b441088230f02 0x3ad47298c8a80cb 0x2ce4386892c8e67)) (q (w 0x19bc53889248f03 0x1a9460647f78cd6 0x110c152483799ae 0x17ec6e482aa854b) (w 0x17ee31e8c0d04f2 0x248442e8c711c5d 0x230425984db09ba 0x148c27c81250fa6))))) (q (q (q (q (w 0x137648c89270a3a 0x13742d287f70e0d 0x29cc3ee891d1252 0x10cc03a846b1066) (w 0x64c41e87cb1582 0x1f6226ec5170c7a 0x88c10f84b709f2 0x4a407985230a42)) (q (w 0x1d1c38f8e2900c6 0x744235843309ba 0x1f743e589591582 0x20fc419883d0eb6) (w 0x18f448c89270326 0x1452031c0750a2e 0x2f2c6ed40f38876 0x171c7dc89e4896f))) (q (q (w 0x10c456744dd8b4a 0xc8619383208a43 0x13723a3cfbd1251 0x21fc03a87330412) (w 0x24a43a3897b151a 0x17ba26ec91d0a92 0x2b343838c710d0e 0x1e2448e854909ba)) (q (w 0x2f8c48f44dd9252 0x2b2c3f844dd89ba 0x12142cf474789fa 0x1374418459f88fa) (w 0x1b1c15689170692 0xd2631f80cc855b 0x137615687811255 0x237c1c58a190751)))) (q (q (q (w 0xab44958b39125a 0x33740bd4781922e 0x237c451874916c6 0x3845ff47499232) (w 0x171c4908555039e 0x1d240e18e4d1182 0x1f7414c85fb163a 0x18a43ad877f1006)) (q (w 0x112441f88351066 0x1d403181930882 0x1abc371878110fe 0x1d3438185a50d5a) (w 0x137448b82c103da 0x18ec48e89290cde 0x24b435d891f11be 0x18e156892b1672))) (q (q (w 0x64e1648abf0e55 0x2482031c0631245 0x24ac38385bf0e16 0x19bc51b892d055a) (w 0x2ce2031c0631252 0x1c44496892114a6 0x1376156892b0e1a 0x183a2fdc4e11c3d)) (q (w 0x9ec59c462995f6 0x30a3a4c91d125a 0x18c7974781811a 0x148a3c4c2ad1256) (w 0x23044bd87f7824a 0x16942df85c7123e 0x31c42f289d09063 0x210e494891d0e66)))))))) (q (q (q (q (q (q (q (w 0x1c1c33a8c711239 0x210e49488430bce 0x91448f81250169 0x230442e806f123a) (w 0x954121825710fe 0x24b43c486bb0412 0x24ac26e8917022e 0x20c2122c843055a)) (q (w 0x1b2443f88330fba 0x9142fc85f500d6 0x38543c48faf1086 0x45c49686bb1252) (w 0x245c156892b00c6 0x1c2c3a4406389ba 0x137448b80631242 0x2502031c2ad1256))) (q (q (w 0x24aa035ca9501c2 0x91615689210e16 0x24ac59c827b1cc1 0x914496427b855a) (w 0x916490891d04f6 0x2474122854b0e65 0x24ac386891684f7 0x284c59c44dd855a)) (q (w 0x13744964733848a 0x2d6226ec66f0e66 0x1c3449547498882 0x38c1314789855a) (w 0x24b4399866b1246 0x24ac26e89250f12 0x245c0318915055a 0x24ac7978dac81c7)))) (q (q (q (w 0x24940318915055a 0x24ac35e892289bb 0x1d6c7e04733855a 0x95c41f874b1146) (w 0x1b245178209049e 0x145c602853d165e 0x2454156892b048a 0x4ac3ae474b80c6)) (q (w 0x1ccc071874b123e 0xab44958063122a 0x32bc1ce841c8f13 0x1b243c4820909ba) (w 0xab4495816911be 0x38c399874b123e 0x18e48e8f3900c6 0x18c43f8a6704f5))) (q (q (w 0x9142ec80e30806 0x1c410980b480c7 0x18e031892881c7 0x1da2122c4cf1c09) (w 0x325213dc39111ea 0xab614387a90efe 0x2eda267c5c316fd 0x2aec4c244dd8722)) (q (w 0x170c74747338f22 0x1d2c3a087328e97 0x1ccc2c689848e67 0x137403147339342) (w 0xd7447480628f13 0x34ac4c2851301c2 0x1c0c20d841d0d5e 0x1a5431f8657094e))))) (q (q (q (q (w 0x266447a866f195e 0xff46c6483189d6 0xcc46e987550602 0x9cc0318487126e) (w 0x29cc788888b1aee 0x216441f88330f52 0x267447a86570d92 0x21a23aac9990c5a)) (q (w 0xcc452c866b1b2a 0x222c24389370246 0x21646bb8f1100c6 0x20fc3ad899911ea) (w 0x210e5cc883314e6 0x36544458c3d10d1 0xcc4031866b09ba 0x13763ad88f510c6))) (q (q (w 0x235438f831310d1 0x3d84076879f011a 0xcdc1a684b11116 0x35dc2188f110672) (w 0x121c03184bd1c06 0x1bb432d84dd126e 0x1cc44018a731086 0x20fc41a88330efe)) (q (w 0x25944ce88f51732 0x266c3aa89990c5a 0x17d42e388cd1062 0x1c344a784eb0bf2) (w 0x268439989a50d76 0x1d2c70a87908963 0x1e42258c9a10962 0x26142c5857f1a8a)))) (q (q (q (w 0x119a258c9a10962 0x18a26ec57f0b72 0x94445473395aa 0x218c4cc427b84f6) (w 0x20d4419880314e6 0x18c35f8d17107e 0x28dc4cd863504f6 0x21a43bf849084f7)) (q (w 0x35dc1878329107e 0x1944031841b1a2e 0x2f9c73a83851116 0x23d431a827b126e) (w 0x253c4d28a371336 0x12c44cb87110e16 0x23d4642427b9342 0x1e442cb89848923))) (q (q (w 0x124476889830ac6 0x18cc07144919342 0x48c12b88690d76 0x222c4cb8243119a) (w 0x12444d2870b14d6 0xb6a258c27b0806 0xb5413983170106 0x3d8216ac8030cb6)) (q (w 0x2d4042811915ca 0x24dc445806f0c6a 0x93c35d82090962 0x95c434840314d6) (w 0x12444d2870b132e 0x14344c242db84f6 0x1abc34a8791094e 0x17ac2f385e90b86)))))) (q (q (q (q (q (w 0x19bc657874d0e06 0x268416d899b1e3a 0x12444d2870b132e 0x1e4213dc27b11ea) (w 0x261455d8d450e82 0x269438889971342 0x9ee13d894f0e1a 0x1e4216dc3db00c5)) (q (w 0x265218bc5b90b86 0x1fca258c0030e16 0x2b545268653162a 0x251c19f83851226) (w 0xcfc1c2837a8bd7 0x31dc3644755928e 0x3841b2826f16ce 0x1d5414281b71136))) (q (q (w 0x301c4a38385067e 0x5ec1048b8e8f3f 0xa14155877d0eb2 0x206e07f881a9063) (w 0xd9413780751061 0x1d5414b879f1036 0x6dc44d8c070bd6 0x17ae4a3833f070a)) (q (w 0x145c19f83851e59 0x33aa3aac81b036e 0xc0c3aa89131b3e 0xe1415e89e1052e) (w 0x2c5440d4303867e 0x276c48983031dfa 0xcfc1c285eb06f6 0x2d6c4d94303928e)))) (q (q (q (w 0x206c1b28025007a 0x6dc44d815d1926 0xc0c57289a5067e 0x26ca181c947070a) (w 0x2d9c36445eb804a 0x11a42de86008eab 0x14442bf8431001e 0x1d429e8ed30a1e)) (q (w 0x226c28b80251366 0x19f2300c6b7036e 0x341c5608a970882 0x6dc44d85110862) (w 0x2b1443a467d9036 0x22ec33e85ed169e 0x244c2bf858f001e 0x236a33ec1b71136))) (q (q (w 0x13647268875005a 0x2a5c7098075158a 0x342c686843108ee 0x6dc44d867d0a26) (w 0x10ec289402d9036 0xb640d802d0b16 0x105a33ec55501a5 0x1d723cfc9130646)) (q (w 0xd043cf84770446 0x1d6c4d98ed510ea 0x26940958755107e 0x272401681b71136) (w 0x4ac1b98285051a 0x26fc5b38601134a 0x20fc3ad87a90666 0x1fcc3aa883d0f96))))) (q (q (q (q (w 0x206c35a86b70686 0x1552016c1b71136 0x6dc44d89b31f9e 0x17b420e43438d8e) (w 0x226c3f6830f0686 0x8241004343836e 0x1d472680b511b6 0x1d6c3ee851f0b4a)) (q (w 0x4ac131883f1066 0x13f406e89a502ca 0x180644d836b09ee 0x98c41f877f0685) (w 0x26fc5b386010a22 0x11dc0db800b007a 0x9bc1b183d90796 0x332c40d802d06ca))) (q (q (w 0x206c1818c07005a 0x236c1918e728687 0x82410f820b10ea 0x4ac4d246019226) (w 0xf430080cb016a 0x2d9c4838ccb05ce 0x11dc1b281b71136 0xb41b18a970796)) (q (w 0xd0c40d8303180e 0xb60db889b00ea 0x13f4016853d1a41 0x6dc44d85170bd6) (w 0xd0e5b380b4805b 0x88c300c12b00ea 0x226c603879f9366 0x22f446d4831836e)))) (q (q (q (w 0x1d409580b50416 0x6dc44d82a31392 0x2694603883116ce 0x2762418c303005a) (w 0x105648984151512 0x1054421c2090c01 0x22ec08883630682 0xb44d2883108ee)) (q (w 0xc0c60381b71136 0x48c0378342805b 0x8d412588db10ea 0x4ac05a44158412) (w 0x8b40378b67004a 0x6dc44d89b310ea 0x20c415b89d89063 0x301c45d841508ee))) (q (q (w 0xade0db889b0606 0x25c18285c71c31 0x163c0d783230592 0x258c3f9409785c2) (w 0xc8c05c81b31bd6 0x296443a8f55011a 0x244c20d809711b6 0x93c2c781e303ba)) (q (w 0x1d6441e8754812f 0x33bc4d2812b012e 0x11dc45d8111056e 0xc0c60381b71136) (w 0x6ce29e8972812f 0xade2c58d3f0a19 0x6cc15b88491cb9 0x145c2f584fd0a7a))))))) (q (q (q (q (q (q (w 0x180215bc1b71136 0xadc170c9a5180e 0x6dc44d88db0416 0x1a7215bc303012e) (w 0x82c15b89c9051a 0x25c0db889b11b6 0xc0a15bc303180e 0xb860db889b05c2)) (q (w 0x39742c584ed0175 0xb9c02680be882b 0x80c06b8c6702ca 0xc0c0e1836b1d12) (w 0xadc05184e70b8a 0x25c170821f10ea 0x142c28481b71136 0x171427385f50bee))) (q (q (w 0xb8410f8875056e 0xb9e0db889b012e 0xb9c20a85bb1cfd 0xb8410f8875056e) (w 0x1e7c0db889b012e 0x301c0db889b134a 0x226a170c0970606 0xb9e28b81b70bd6)) (q (w 0x32ec43a830f1f95 0x2d43bf89c9043e 0x310403a883f1092 0x98c2bf8033006e) (w 0x206c6828b3501a6 0x4640a981590fe6 0x14f427e81b71136 0x17045ce8b67137e)))) (q (q (q (w 0x301c15b82e105ce 0x26ca04bc0970606 0x226c28b80251a5a 0x1bc05a4153836e) (w 0x26cc08c825710ea 0x210c4d2802502a6 0x8240db889b16ce 0x25e1818c07012e)) (q (w 0xa8c4e48b5513b1 0x276c0db889b0726 0x26cc0128303012e 0xc0c04b89db028a) (w 0x144a04bc1b71136 0x173c61a4145887a 0xade65887fc82a7 0x32c2170c58b01e5))) (q (q (w 0x6043fa42e7829a 0xcf47d94187830e 0xcfc1c38d128607 0x1c41168faa882b) (w 0xbc223bc871138a 0x199418783dd03aa 0x3cc445b8283028a 0x2d5c6718f870aa2)) (q (w 0xc03a82771496 0x8240fa86d100c6 0xcfc1a282c91376 0x336c1d483330d6e) (w 0x13440218b8916aa 0x1764367862b0dfe 0x75608c81690a2e 0x105c5258b631169))))) (q (q (q (q (w 0x2a24765867700c6 0x2714199833f068a 0x10c08c81d5096e 0xecc6ef41d58d9e) (w 0x105c36282771612 0x1a041928ecb00ea 0x186c19983450592 0xdf403182850612)) (q (w 0x10c0ea89e10702 0x30fa0eac6cf09a2 0x11ac12d80eb09c2 0x105c03a8b6302f6) (w 0xb8c1928b410412 0x1a0477987510f86 0xa141848b6d0592 0x1b3c31580430806))) (q (q (w 0xd1422381690bb2 0x182425b833f00c6 0x32e45a0886c8507 0x346c58142e38086) (w 0x3b5417184770646 0x339430385fd0ea2 0xd1414183810232 0x182422384b7067e)) (q (w 0x19ac2d2804303aa 0x1b3c31586ff09a2 0xa0e08c852e83ab 0x11d2171c5c91cfd) (w 0x3b344774323851a 0x1dfc3988ed5055e 0x39460c42af8eb6 0x285c3cc813c88eb)))) (q (q (q (w 0x2d5c6d3816088ef 0x134619f8ae5162a 0x28aa191c3350645 0x163c2f945098b76) (w 0x17244f5450b849e 0x17ae6838b348b77 0x18061648abf0761 0x28f45148c1506d1)) (q (w 0xc64b436987b6 0x80426981fc87b7 0xe161c280628ccb 0x1ff234ec3391bc9) (w 0x22da3aac15d02aa 0x16fc5f7479f8b1e 0x20c64988a428feb 0x18a421cdbd00c5))) (q (q (w 0x1341c04487890e 0x1e14031485d809e 0x218e1948dd48f0b 0x2af243fc3a90581) (w 0xc6c03148a38c8a 0x144c7da84928637 0x784357856d075e 0x2a245b18ba083c3)) (q (w 0x26521d7c235063e 0x6dc44d402d805a 0x22f62be88ac8927 0x230620b8caf19e5) (w 0x265a248c0030921 0x3b470448d58006 0x23be1aa888891bf 0x26ca48ac5cd1e45)))))) (q (q (q (q (q (w 0x11446274917827e 0x13b42fc49198cf2 0x16562ca86fc923b 0x220a48fc1591961) (w 0x75a490c38f071a 0x26442a48d8f0802 0x29ba0ebc0031342 0x3aa2491c27714ba)) (q (w 0x235a492c5d9071e 0x189c7e288b71a9e 0x256c2a486cd14fe 0x225c3a980751e82) (w 0x26ec0318991124a 0x248c7d2879e924f 0x249444b892714ba 0x3d044ad83bf15a2))) (q (q (w 0x75c09f89910a92 0x75e4dd806304ee 0x26440eb838916a5 0x1a7c60841d79286) (w 0x26bc48588971592 0x14623cfc33f0712 0x186c77e870703ea 0x2c5466d837b0752)) (q (w 0xcfc1c48ae518fe 0x249e60889ae8c37 0x242c0b485170c36 0x26bc4858ac9004a) (w 0xa141bd461b8f3e 0x26ec1178e87156a 0xea41048ab48f3f 0xa0c1bd86cf050a)))) (q (q (q (w 0x26bc485879f12b6 0x250c0eb861b00c6 0x242c34f42839376 0x26bc1418c11112e) (w 0xa0e001894303ae 0x75638181d50e09 0x75444b8d491eb5 0xa0c35880031822)) (q (w 0x7564a181d7135e 0x2682141c755056d 0x30420eac1d5184e 0x1d431388b70b36) (w 0x14fc4ad89bb1a0a 0x189c45b42b789fa 0xa0c3f8807501fa 0x26ec29f84fd056e))) (q (q (w 0xc608428392b6 0x264414189a1056f 0x7541c7838d112e 0x250c4d7861b00c6) (w 0x2b646da41d583ae 0xa0e012806283af 0x7821d4c3df11b5 0x35647a189030736)) (q (w 0x26947b083e10b36 0xe6e070894f130a 0x7521efc1c103b1 0x2440fd41d59f7a) (w 0x8dc0078c9d0b26 0x5cc4c240918a12 0x164c2c1800e82e7 0x186e1e881e28a13))))) (q (q (q (q (w 0x16762c4859d1151 0x31fa34fcf731a09 0xbb4334479f8c82 0xcd413b897685db) (w 0x240e1c98c2c8cd3 0x1b0c19a82ad055d 0x1e3426f80f0855f 0x1f944058e3308da)) (q (w 0x39407682af0f9a 0x18f413b8a4b0e42 0x1d419a836b0152 0x1432494c6c30256) (w 0x240a495c4fd0a7e 0x3b1c07849038222 0x2a4494878d0866 0x38419a8a4b06d6))) (q (q (w 0x1b1439080ed01ca 0x18f4157880b0fca 0x3c6095807504ee 0x3ca157c69f0fe1) (w 0x65a079c00f1ee6 0x263c44447e59d5a 0x2cfc4c349299b02 0x34ba494c929111a)) (q (w 0x1904496c8971a92 0x152479e49319252 0xdd24b9c88d1112 0xdac05483710606) (w 0x153c65f8ebc92ef 0x27ae33c8d4292f7 0x153c509cd8312b5 0x28ae2e388d69433)))) (q (q (q (w 0x235c11e897b1399 0x27ac50c83f91456 0x7542a78e151b06 0x290e6c189ae945f) (w 0x299e521854d130d 0x28be4988973145e 0x732533ca6712e5 0x7361d983bd1d5e)) (q (w 0x8241298bd30819 0x29742fc87b314d7 0x16440e6834f1e1a 0x26ec4e686c504ee) (w 0xcd416386dd0e82 0x7543738d831fb6 0x2ab44d041cd8a9e 0x29ac2f985bf1456))) (q (q (w 0x1e5c52e89f50f66 0x7546c189bb1f2a 0x130c3df42c78a9e 0x15fc4c844c38cf2) (w 0x3af44bd84c3139a 0x171c5df89a08987 0xdc414284c30b7e 0x27d43d98a6b154a)) (q (w 0x26ec7ca879714ba 0xefc19a836b058e 0x28bc0e689171b06 0x25cc533854f03aa) (w 0xe546c18ea8839b 0x299c2a781cd00c6 0x25cc5338a1912e6 0xb9c21441cd9262))))))))) (q (q (q (q (q (q (q (q (w 0x2d144958d0501f2 0x314473142c789fa 0x2a43d48731055a 0xdc613b833506d6) (w 0x3eb2261c5eb00c5 0x16461b580a9078a 0x15346c145eb869e 0x22b23d9c95b129a)) (q (w 0xe5c5aa47bf86e2 0x2642498c7b31a92 0x24c41cb8b8d03e6 0xf2444b47b38f66) (w 0x190444b49318f66 0x32023d9c7b31262 0x1b82228c4510ba2 0x3ef444b46e189fe))) (q (q (w 0x25ce50080629263 0x1f92500cfbd1341 0x8e611c8cc3183e 0x7363d9870f0399) (w 0x7343f2cd8313b1 0x28666c18990839b 0xb1c63785851d45 0xfdc50c84fd166a)) (q (w 0xb1e0e687b30806 0x264427e82e71a65 0x2682163c2c71b06 0xb1c0e68d830006) (w 0xb1e2cd88ae839b 0x24c40e68fbd1a91 0x1ece0508202839b 0x319461083d11dfd)))) (q (q (q (w 0x30820d8c6e30362 0x24c63d981d90116 0x235a515c12b1905 0x28be4d789a113ce) (w 0x26ba13ec00f04f9 0xc0124a678c82 0x1b441c98a671822 0x299e3668641039a)) (q (w 0x11f47898d051f01 0x8245014a6b94ce 0x280e2f785f90b4a 0x242c4d085bf0e8d) (w 0x2fd23a3ca671b06 0x128c250832f05e2 0xd7c1ae867b09da 0x3e9c28a89fb002a))) (q (q (w 0x242c2f78f670a1a 0x1e543fe8a6b0726 0x235a197ca671b06 0xcbc2d285c70de6) (w 0x7346c181d50e8e 0xcbe1c98a1314ce 0x13fc28a82e11881 0x29ac1978c4d0226)) (q (w 0x36da197c06314ce 0xd7e62681131e76 0x3f52197c32f0da1 0x21144f584a1802a) (w 0x1d1e2c5857f1b06 0x35ea3cac025132d 0x165c3ca84a109fa 0x211449380030b0a))))) (q (q (q (q (w 0x360c0e68d630e8e 0xcbe4c88063065e 0x164c74f85830941 0x160e126891c8943) (w 0x232a197cd83065d 0x1f042d285c70de6 0x26144c880050d5a 0x7544a689870a86)) (q (w 0x2a4a002c32f039a 0x3ef44d747478cf2 0x1619780050a92 0x18c002879f135d) (w 0x25de4fa8976923b 0x2642509c4411755 0x152400280630f3e 0x732002c32f123a))) (q (q (w 0x24760318005004a 0x2152533cc7f00c5 0x824111822d169e 0x3ac45eb836090ab) (w 0x26ec2d285a7086a 0x1f243ff85e31396 0x1d443ab875b13ea 0x138476a8f371866)) (q (w 0xe4c1b580a900e2 0x754095879f1216 0x73448e8a670c56 0x18121b0c063000a) (w 0x1a8c35284df08be 0x1ffc502851f0bc6 0x1d6c2d684490fba 0x28bc79b87530ea2)))) (q (q (q (w 0x1d458186c111ae 0x17644e589bb110e 0xdac05483610a2e 0x754095879f0726) (w 0x299c00180970c56 0x5a448e85170aa2 0x142ec832f039a 0x15f445b436180c6)) (q (w 0x242c1c9885506c2 0x154400180970f3e 0x7340b4891d0a2e 0x18c00285d9065e) (w 0xd846628a9c812f 0x106420b820905ba 0x444481882d0d6e 0x145c2a8809707b2))) (q (q (w 0x7340b48393123a 0x142ec832f00c6 0xb762708870812f 0x16ac22189f10549) (w 0xd8609183a8865f 0xada13ec01504f9 0x9400280971f7a 0x160028063039a)) (q (w 0x3d84457822303ad 0x16342cd8075132e 0x75419a8eeb130a 0xd2c001899911ea) (w 0x960e68169000a 0x3d8445783bd1bf9 0x266436281d5066a 0x253c2a48997045e)))))) (q (q (q (q (q (w 0x141a58003004a 0x23d47c181cd02d2 0x9600189850006 0x88c04bc07503ad) (w 0xd2c2ce8843115a 0x1d1c0e681d5066a 0x14fc4c48543130e 0x26420ebc005004a)) (q (w 0x260c2e488a90cbe 0x14fc3a381d7141a 0x5ac1b94025804a 0x1dd452e89f51b6a) (w 0x1d419a8b090eee 0x75e76e8db482d7 0x1b4215bc0251431 0x5a40ea836b0732))) (q (q (w 0x94002834b039a 0x339c08786588733 0x360c1f0896f1e86 0xadc1cc859b004a) (w 0x360c7a881cc88bf 0x69c4384605804a 0xd44063879b0f92 0x12a41d98411081e)) (q (w 0x196403e843d0dfa 0x341407084311ece 0x11447838b451256 0x75419a8169123e) (w 0x143628d83039a 0x94366862b0da2 0x48c52546a389fa 0xcd40e688b711ae)))) (q (q (q (w 0x3baa3cfc1d5000a 0x1a8c3cf482d9e0e 0x25a351c0251b06 0xcd420186a30736) (w 0xd2c00186e703aa 0x360c0e68169000a 0xe6422f8605004a 0xe6e0128d831322)) (q (w 0xd2c3688715135d 0xe640128d83000a 0x26ea15bc39b056e 0x9615b80251b06) (w 0xade0128d83124d 0xe66076806903ad 0x1ea439885eb06e5 0x21a1cdc6c3066a))) (q (q (w 0x1cd41d386f100e2 0x7c00387190ebe 0x714091811d024e 0x212c0bd81750392) (w 0x1e7439887590e5e 0x1b0c50b83c70afa 0x75419a836b0152 0x734111800501d6)) (q (w 0x4760128995003f 0xb7c2ae8c0b1151 0x261446588670a86 0x824110894d130e) (w 0x5dc0bd81190246 0x1e743ac80eb08ee 0x9408e8917142e 0x7340ea8005066a))))) (q (q (q (q (w 0x310208ec1cd00ea 0x340c646857f0b16 0x360c485864d173a 0x49e2df84fd1092) (w 0x290c08e8d831342 0x152429f899685bf 0x269216fc11d05be 0xe9e16f8025003e)) (q (w 0x1f9222fc5b50311 0xb7c1d3853f003e 0x57a08ec025023a 0x2434f8d7508a2) (w 0x5a40ea836b0016 0xb7e27e853f039a 0x247c46d8217012d 0x1fc407080fd0fe6))) (q (q (w 0x7540028335137e 0x13f429f81cd004a 0x9445d899505be 0x1ff408c8cb0874f) (w 0x1fc407080fd03ae 0x22dc4dd82df00ea 0x7340ea8005066a 0x3f629f8d8309fa)) (q (w 0x16420ebc07503ad 0x85c0eb8ab501ca 0x3e52228c3350246 0x11463a9845114ba) (w 0x2c0a2f5c0fd1311 0x48c10b839908a2 0x317c2034451866a 0x142f5898d08a2)))) (q (q (q (w 0x73407e83a703aa 0x14fc52140fd823a 0x3d9c2fc43a7930e 0x13f42c78f0305be) (w 0x150c50c42df8a86 0xb7e12782df080f 0x150c16f8d83116d 0x49c20342df874e)) (q (w 0x14fc15b41278a86 0x3f416f8127130e 0x2df207eca01023a 0x6a208ec1750f32) (w 0x27f427d80cf03ce 0x1d8439082751efe 0x2a43c187871372 0xa1c6e387dd06d6))) (q (q (w 0xcd409589f506e6 0x3ac76e8a16819f 0x17cc21b8f34824f 0x3ef44ec41758b06) (w 0x3b340674025804a 0x6a619a8a170d86 0x280c789849d1ee1 0x1b843c685150a1e)) (q (w 0x22dc4dd85490b1e 0x3f40958025024e 0x73400281d5066a 0x175433c870683cf) (w 0x1c3c46b80f11886 0x79c4d780f188a2 0x3941cd88b71016 0x9dc4c8812701c2))))))) (q (q (q (q (q (q (w 0x26ec03a81d70732 0xcd431586411396 0x940ea812b000a 0x3c20f3c1cd01fa) (w 0x264400f88b71396 0x3f40e681d5000a 0x79c1e489bb004a 0x147de8caa800b)) (q (w 0x163c67f400583ce 0x961108e6c803f 0x78a078c5930b05 0x2840518c030942) (w 0xec0198f8b018e 0x31d201dc0890466 0xf6403140fd8642 0x7561c98bb6839b))) (q (q (w 0x18a0f3c39300c5 0x1b8c0e742879b52 0x5246a842b78d5e 0x92c1948d0e8293) (w 0xe4e329806285bf 0x3d621ccca8918d9 0x1abc288439b8baa 0x10741ec839c874f)) (q (w 0x16e42f943c98836 0x101e09180e287b3 0x18a27dccef00c5 0x16f45fd45838222) (w 0x16f62e98bee8b27 0x27522f5caeb00c5 0x186a302c4850b92 0x42417041118222)))) (q (q (q (w 0x4dc7b541098a96 0xe461c8806285c3 0x22a230dc1191409 0x318c0314641993a) (w 0x131c3244653878e 0xf8e1f18062898f 0x18a13fc27f00c5 0xd940314395872a)) (q (w 0x1a7e4ef806286cb 0x18a351c9e100c5 0xe24031436386c6 0xf2e1e580628713) (w 0x18a1ebc3d700c5 0xd9c031410b8216 0x1c86508806286cf 0x18a08ac34b0229))) (q (q (w 0x3fc031410d821a 0x41e083806281ff 0x18a1aec35d00c5 0xe1c03141138226) (w 0xcfe19f8062870f 0x18a1adc35b00c5 0xd2c1d043418682 0xe761a5839c8743)) (q (w 0x18a1f2c3e500c5 0x2a140314735943e 0xf461e880628ebf 0xeb23b0ca9900c5) (w 0x2cb403143ad8696 0x1e7e57280628f33 0x18a3f2cb3700c5 0x2b840314843975e))))) (q (q (q (q (w 0x221e54d806290ab 0xfc2481cbdb00c5 0x241c03143f18696 0x11e623c8062920f) (w 0x18a48ecc7b00c5 0x28a40314845908a 0x1ce639c8062923f 0x18a3b4c76900c5)) (q (w 0x304c031416382c6 0xdb61b68062924f 0x18a4eacbb700c5 0x37c03149df9a0e) (w 0x27866d2806281bf 0x18a406c80d00c5 0x231c03149f19482 0x27f65508062918f))) (q (q (w 0x18a07bc0f700c5 0x298c0314a01983e 0x28465d980629407 0x18a50ccdc500c5) (w 0xd2c6e04a1f9ae6 0x28be53280629453 0x18a520cd4d00c5 0x39940314a439492)) (q (w 0x292e72780629493 0x18a2afc55f00c5 0x30840314a639d0a 0x29ae72a806294cb) (w 0x352081c10300c5 0xd2c38a40d58696 0x4d609a80628e2b 0x18a537ca7500c5)))) (q (q (q (w 0x363c03142e985d2 0x29fe6b2806294eb 0x18a149c34b0525 0x3c7c0314a859c86) (w 0xfb61a583ec951b 0x18a549cda100c5 0x332c031452b8a56 0x29365268062952f)) (q (w 0x18a54cc34b1f3d 0x3ec0314a9b962a 0xd2e1a58df681f7 0x18a54ecb2300c5) (w 0x30ac03141b7836e 0x2ab66db80629543 0x18a2b2c56500c5 0x124c0314415882a))) (q (q (w 0xb601680628927 0x18a0c3c18700c5 0xa84031481b9036 0x134626880628543) (w 0x18a1b4c36900c5 0x2d3c0314ac19ab6 0x8e611c8062958b 0x18a0d8c1b100c5)) (q (w 0xd7c03149319262 0x1e563ca806286bf 0x18a564cc4700c5 0x44403141d583aa) (w 0x446159899280c7 0x4ec1fe83ff0f0d 0x1e00387270e9e 0x4f209dcbd50ab5)))))) (q (q (q (q (q (w 0x166c4c2407180e2 0xeb406e890c8ab7 0x2f941e7830b03fa 0x1e44442841107c2) (w 0x4647688af51772 0x23d43f78373119a 0xa340f38335071a 0x144cd840315ee)) (q (w 0x1e944cc40dd8dba 0x100c57b81e701ba 0x126206ec0051336 0x144cd879b0e36) (w 0x79c6bb840315ee 0x382c7ce877483fb 0xa344cc8d77161a 0x266c19a8ecd0d86))) (q (q (w 0x100c57b81fd000a 0x3760f380dd134a 0x26620fec0ed1e49 0x23344fb8f4b1b6a) (w 0x12643ba89f50fde 0x3740b488f51342 0x144cd828d066a 0x170c7dd430b9aee)) (q (w 0x540078f32875b 0x1b941a086b88823 0xf441728a648e9f 0x159e2b381bc85cb) (w 0xb141f784130619 0x104e2a588ea87df 0x23ae49887b307a1 0x19e2bd80670e4d)))) (q (q (q (w 0x1902486c2371939 0x1e221e9c3d30b8e 0xe8c169464184a2 0x1e946e88e7905ee) (w 0xa844c48b1f0592 0x197c4c5866b0cee 0x23c44ca8a3715ea 0x22a4385848d1322)) (q (w 0x16fc2e485cf130e 0xa864c888f117de 0xbde37185c90e01 0x24c609b85ad1b11) (w 0x27dc11d87bf13a9 0x311440a898d11e2 0x18dc4c485fd088e 0x5cc49a82a31112))) (q (q (w 0x1efe4c280051316 0x14962238b010a49 0x24a453486871d79 0x16942d68701130e) (w 0x1efc46581370a4a 0x204c44487a90fc6 0x311414682a3102a 0x26140b98447126a)) (q (w 0x26242fe86370806 0xfaa292c0051316 0x14ac4c347bf878e 0x262c09183230506) (w 0x2222494c517000a 0x24a64c489291aaa 0x232c4788c5f03fd 0x14778895c93ab))))) (q (q (q (q (w 0x162c2bf85ae94d3 0x29cc73786169597 0xe445624acd9066 0xf7e1ef81e2958b) (w 0x119a568c2bf07ba 0x2b562df8649093e 0xefc1de82c71349 0x3741cb888a858f)) (q (w 0x22bc2ca89a481bb 0x3e541d983bd077e 0x165673c8cb50cae 0x24da56cc1f31309) (w 0x144cd85950802 0x328a200c9a31332 0x268c2008595872a 0x3745a989848803))) (q (q (w 0x10064d18401129e 0x1b42570c2871309 0x268c0b4838f1a82 0x266465a8b7a95cb) (w 0x268c002899b0dba 0xa2575cae5126e 0x27d45398aa507e6 0x39e47ca865b0f2e)) (q (w 0x26645728937051a 0xefc4d180051336 0x268c5708aeb134a 0x253c06e8ad88053) (w 0x9ec014c9a30052 0x2a961c5883087e7 0x2d8c1998f4b012d 0x23d433b84b70e66)))) (q (q (q (w 0x2ad426844b79116 0xdf4142811903ea 0x1c0c38386b106f6 0x105c20e8209096e) (w 0x1b3c3448999000a 0x23d406e888b130a 0x1e5465a830a896f 0x26145a984b7126e)) (q (w 0x1406e899b1332 0xfcc445827b1346 0x29ba06ec9a1129e 0xb1c4a7430b8486) (w 0x21942c789b2858f 0x2df44a243f3877e 0x28ac49b44b78716 0x13fc13e44d195f2))) (q (q (w 0x84c467427d8a02 0x476095811c8a03 0x47202ec05b00b9 0x47611183c701d6) (w 0x160a174c38905d1 0x1ac433e837d0742 0xecc32943a18d5e 0x9fe13f83668ca7)) (q (w 0x6ae46380890355 0x31722acc5990ab1 0x13c46b447958d7e 0x22408681e2918f) (w 0x28ae2a28cb6929f 0x1a2e399868b0be9 0x150c5ae850308b5 0x17bc5698bf68a07)))))))) (q (q (q (q (q (q (q (w 0x140a537c6af0a66 0x21a281c005090a 0x294452240878e6e 0x100c06e47379a2e) (w 0x2b4e0058d6a94a3 0x1c5256cccd91345 0x26f238acb530a92 0x294c2484ae18c7a)) (q (w 0x2bae6de888895cb 0x1e1a57bc6430d99 0x19e1b580a900ce 0x339c37d89110ce1) (w 0xbc0f746718b1a 0x1e4401985f90bde 0x129c32c868f0d1a 0x18746528a091876))) (q (q (w 0x190c50183e506ba 0x152436686711ace 0xc4d1800516a6 0xa8c088402f8b1a) (w 0xdac0178889130a 0xc200402f95ca 0xc13d402f805e 0x111c30b402f805e)) (q (w 0x14544998a1e83df 0xf9620a810b1e76 0x1b747808a290df5 0x10561fe8a0a8803) (w 0x1f4c3ec87bb0045 0x1a3627d88888047 0x26123c3c8bd1329 0x227c4c24791931e)))) (q (q (q (w 0x11d458447918f22 0x202c3ad877f02f6 0x1d460486570c06 0x222c4b2899d130a) (w 0x18c42fe86c70052 0x9dc36280051336 0x222c3c88997045e 0xed41d986c70052)) (q (w 0xed61de88af0776 0x1d4c15c82c71309 0x18c41da80ed160e 0x8bc002899b1332) (w 0x100c4458791132e 0x3b1215cc6c70052 0x1c4a034c0ed00d2 0x222c3c88997045e))) (q (q (w 0xae615c86c70052 0x156c7a542c79aee 0x28743638029058e 0x23d477a8f4a858f) (w 0xae416386c70052 0x2d0c24c42b99aee 0xae414142c780ea 0x265c36380291116)) (q (w 0x12142d042b98f22 0xae406e43b588fa 0x2dac17242b99342 0xb6c5d485a28777) (w 0x277c62d875f1542 0x1fc40048beb007a 0x13f42a0810b0722 0x29444068843094a))))) (q (q (q (q (w 0xf2c2b380de807b 0x29fc4ef8429039a 0x15040a48843101a 0x6620a4c10b0722) (w 0x42c1c8814d00a2 0x1da41b444758a82 0x121601e898686d3 0x6740188aa116bd)) (q (w 0x41c24282550a8a 0x20922adca510722 0x16fc3c4874d11fa 0x95407b87fd02d2) (w 0xd8a07bc5450722 0x3dc4c3456785b6 0xf62ad8a51007a 0x3de16d89e9123d))) (q (q (w 0x5340cd85bf1959 0x12141c882550a8a 0x240201eca51007a 0x1c2c01e448591fa) (w 0x16860a7879e8ab7 0x130a389c7891321 0xe44085854108ea 0xed417189cc8987)) (q (w 0x1da448f80f71dae 0x6dc16d8c0f0986 0x176452883910ab6 0x17240dd43b5807a) (w 0x11d40a4455b8ba6 0x50c0a6897e8293 0x1d7e1a083b088eb 0x243c1eb8bef13ad)))) (q (q (q (w 0x5244c9476993c2 0x2ab47e8414993c2 0x41c00481990062 0x2a843c4832c8f23) (w 0xe4401880790302 0x19dc4eb4181820e 0xfba196caa10e06 0xa7c2ff86b90dfe)) (q (w 0x944056832d06b6 0x1e442968181033a 0x173c0a48009020e 0x16841c887690ba6) (w 0xf5c0e682db0e66 0x264a056c9e1121e 0x7342ec8703056e 0x1ccc056867b05b6))) (q (q (w 0x41e08389e1121e 0x11fc65886af0e05 0x6f406f810708ea 0x7342e985c902a6) (w 0x1ccc056867b0796 0x19ec38389e1121e 0x27844878733015a 0x37e2a08992815b)) (q (w 0x29444f0803d015a 0x94403b403d876a 0xf4261899280ef 0xf652883b513c2) (w 0x6da056c6b106c5 0x29044c381078e16 0x5261c88567151a 0x606002864314cd)))))) (q (q (q (q (q (w 0xe444b98a8d1325 0x3e1c26284f2837b 0xe4402089d6856f 0x6f41a08a8504ce) (w 0x6042a68524837b 0xf428b81bd0da2 0x1020c0c391015a 0x6040a483910682)) (q (w 0x26ba020ca8504ce 0x2b438141498e16 0x5260a481b6837b 0x99c520839106d2) (w 0x1060208181150a 0x331c0ce80310ff9 0x59c00b8ac48303 0x65c663803d0a2e))) (q (q (w 0x10720b3c2550722 0xe440b382390652 0x23c4562416784aa 0x59e12a81670a96) (w 0x8e612a88f10e25 0x152c2b28cc700f5 0x8e412a839118b6 0xadc5ba407b82ce)) (q (w 0x190433b8d151f0e 0xf5c01e85170e66 0x293c03d804105b6 0x29fc47841678722) (w 0xf2c54481668473 0x5220b3c2390082 0x1ec020816705b6 0x59c4c8828713ae)))) (q (q (q (w 0x22c4106886a80f7 0x264a0a4c21b119e 0x59e03d816911de 0x41e02082db020d) (w 0x26ba0b3c98702ce 0xcfc7244107820e 0xc2455e420d80f6 0x1b1c1eb8645041a)) (q (w 0x2e4c1e58a8905b6 0x1040b38a7f0e66 0x1ec083833f0722 0x8361438166820f) (w 0x275c54486771145 0x8341e583d705b6 0x59c53f87331726 0x1ec19f83910082))) (q (q (w 0x61c62d4041820e 0x5040a587fd0722 0x1ec12a8239090e 0xe442a581970082) (w 0x121c4c8804104aa 0x1ec02082550472 0x10408587128083 0x1ee12a816911fa)) (q (w 0xf403d84b1130d 0x1ee020810b06ae 0x1ec368818d0e25 0x23f4020810b0722) (w 0x9543c4407b82d2 0x41e02087650472 0x6dc083870b130d 0x1ec01e81110006))))) (q (q (q (q (w 0x2652020c0410216 0xa203dc39703e6 0x1ec3638d550006 0xab4391806680f7) (w 0x1b403983b90efe 0x2c6c1f588150262 0x18bc19a8c0116de 0x39e432d8277051a)) (q (w 0x1b1c6aa802880cf 0x1042018066820f 0x1b1c088898d00f6 0x26240838355126a) (w 0x22941f588b280cf 0x207c1f587e680f7 0x24e41f589a6820f 0x9dc5478d7e82cf))) (q (q (w 0x65e0828412831b 0x19e1cb81f300cd 0x1c2c4a18abb128d 0x5471389451272) (w 0x19c2dd8cb31aea 0x5a42428da3029a 0x368c0a6819b04aa 0x7ce6f48169090a)) (q (w 0x83640f88051b45 0x37a410682e703e5 0x26fc13b873683e7 0x59a10dc0410e16) (w 0x26cc4d48e51078e 0x1041b588e10436 0x1efc4ed416784aa 0xfac4de4239937a)))) (q (q (q (w 0x19c4e3804104cf 0x37fc45c8041078e 0x53403381f305ce 0xcb6240843c856f) (w 0xcb400a84a71419 0xadc4ed8f5f0a1a 0x53466880670996 0x86a15bc14d0a6a)) (q (w 0x173c00a84a7141a 0xb9c0f988e10b76 0xadc0a6819901c2 0x59a10dcd1f0a1a) (w 0x5340cd819901c2 0x3d8c506416785ce 0x16ec2e789ad0df2 0x5340cd825502ce))) (q (q (w 0x1b2464c85e282cf 0x23842cb870b1af2 0x15c42b185cf002a 0xb9c2d281670436) (w 0x5340cd820900ee 0x1040f982b70d7e 0x269a03bc14d0a6a 0x1eac6a3414d84ee)) (q (w 0xdac054828d1ed6 0x23e4657841a82cf 0x223453681671352 0xecc06787831162) (w 0x2a7c70589510f8e 0x2a43868a45055a 0x18fc35f89ab06d6 0x1ea462888330efe))))))) (q (q (w 0x376441f87311d9a 0x106a067c14d066a 0x1e0c4dc888d1ca2 0x25a44d58e0b078e) (w 0xecc19a8db504ee 0x127c34a41679f2a 0xab476681668333 0x376441f87a90e62)) (w 0x26c431f86bf066a 0xb3c277000a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2072663),(2,2040039),(3,144294014114227627264418196650797851262980),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,1013428677709635731),(16,1261025489527685125),(17,446468079780833630004434696546447553740816),(18,702640711069343769),(20,117658012811350),(22,9298028309041088766004),(23,139103322161207),(28,1121514519010779269),(29,4868335440765490824775353729425541),(30,106113140441140),(32,12953264180),(33,12349530275),(34,51177630859696522518938014278050062342),(40,7969961830870466764935),(46,109413689344135),(49,544757999005658408721193205812),(50,446468910588905716490641398001944945172498),(51,16711688345),(52,2213847999418753818629),(53,5679614496169449662539639365754905),(56,1261037034668236817),(59,35893517131683446139917663330385322116),(61,6715317461001022382108),(66,36574286156359588261298184),(67,1783485376896278532),(72,41543263486129594965541750688483278981),(73,544755581855044992760196268165),(75,3726481021159518445588),(76,101167350997015),(77,548888),(78,16778977439),(84,1491011),(86,1130506872912248884),(87,113260906021007),(90,36574286156359588261314568),(93,1013430876397371551),(100,1033125767164584837124),(101,990910129817288852),(102,1477237857751449625),(103,596754803393682718499858210869),(105,972894631594926228),(106,5071162016309453935514758474547253),(109,302092432050332777926875299860),(110,14362001472),(111,1117012019029155960),(113,36574286156359038505500689),(116,983009019209995686307134906386),(120,1013428677172764817),(121,65894427121817113412665477),(122,86321931657350),(123,139101979811892),(125,1080950232232017972),(126,596749969941091719748711989381),(127,117107988783156),(128,8301958157414907936913),(129,55617007907890002828402740),(131,55011511845290075385987125),(132,1013427027905290373),(133,117108257234996),(134,86321663090740),(136,14228062310),(137,117107988668468),(138,5756068780064155664437),(139,139103321989303),(141,14647012049144898576388),(142,37782510923150869070585881),(147,37780887443024900887068680),(151,14648255077280829923332),(154,8117526762517664342068),(157,58337460022472785783922838),(158,10330415388002196004872),(159,138555177050236),(162,8117526774615244963972),(164,1008893188419747873),(166,123151745196069),(169,1117015317564457080),(177,136901479686196),(179,4685791273918300331620258497880117),(181,3726490030008443346969),(184,207259619737620),(185,136903560691895),(186,72543851202621595796611217),(192,594276507640386722961843978386),(195,64382088985431893978685492),(196,1121518367436087446),(198,3726512548007251181576),(200,299612925046751744395705753631),(201,8338874177855457427618),(202,569517707998579912017085382804),(203,8301994201055870820505),(204,8892402629996522873008),(211,12101532540045589946385),(212,8377397775155182643885397886017561),(213,4888573270623716088259826576039988),(216,38385961615488161107296760292176961588),(217,1013430327111753888),(219,138548733771828),(222,1071960077756432436),(224,995397782834733202),(228,703187724824897537175839735820),(229,837758051981418645),(230,106115556941876),(231,623989487689483388551901184148),(232,12101532542244747419653),(234,9187564022331298021428),(235,3726481021159048658964),(240,41709335843585800664999199677074276492),(243,136902151184436),(245,481941791756042293),(246,1085498365033455778),(247,13208364209916567281719),(248,1135039612819611855),(253,67405731727066671241920652),(254,11363716796102272557061),(255,8892330548759025148061),(262,534855083855220908542779228214),(275,69823804902881143901438114),(284,76171476761270781768802333),(290,15436669071),(302,12886237337),(303,906280312082334367367880622150),(304,13208413752811003355174),(305,25233924197),(306,1121514519011123350),(307,9150125549144097873973),(310,139102651064483),(317,14362288214),(318,117112150016204),(319,6936777507566152359988),(320,11544076420),(321,53332085735449),(323,136903493099572),(325,1072105342360443062519173914649),(328,108210298305266000844955695),(329,5756068781163868618805),(330,732949363142068962167430905862),(334,126455515504774),(335,126456052375686),(336,7933054820930525536311),(337,56630687752217),(338,12101532540046865457160),(339,1819512527936503857),(342,15975348772433643823140),(343,7969952822025702842516),(344,108312969494662),(345,16711843942),(346,108510427488870803932897333),(348,139104932773974),(349,32038895686789422668677150),(352,8892375605648100352162),(355,3800276996957029998612),(356,102266259734690),(357,1072164277162116890666522304565),(360,13134644787616005505101),(361,4575283464424686755886),(362,8458074324795254058363747674857489),(364,126458401448087),(365,139101174472756),(366,131951059804241),(367,72845455400660107969831048),(368,463918594066366495),(369,1794263),(370,4462560964904438174258791158259764),(371,8523368657784918974599),(372,1139547607204642868),(374,138554371571901),(375,16913375373),(378,10920940921526195445785),(379,15973703895),(380,35062649253004379685158920),(381,6247440241682858900109815296753684),(382,6287809439765410196378456122703894),(385,32038969437731422795522052),(389,72846082535910471099473972),(392,1540287703248429078),(393,1783483730447704081),(395,1013432526067826774),(397,959372835784204340),(398,544751954487240799467821211788),(400,1085469776657268881),(401,463926290647785494),(407,3837359664329499262984),(408,1612349146651205687),(415,12282388532),(417,76166791216179430828457992),(420,1477247203600285721),(421,702645114753835061),(422,1387141674136010772),(426,136903426236569),(428,19647073881740212246355976),(430,103916265185332),(431,8117540287062052216884),(432,693322590156178302557533495321),(433,846777896961998900),(434,828760198978109492),(435,846774597487591476),(438,56826081283440074189602868),(440,1072088114392736784462169677853),(443,7181353014),(447,101167352012950),(450,106115288719412),(451,101717107744820),(452,136901614297140),(457,846777896961876020),(458,136901614051380),(460,72844901921772855062945949),(461,932333094467453073),(462,1116994424628510773),(464,341684707000281203646940365943173863899286),(466,13209201878897367900213),(467,1130522268021588116),(468,84634105243674109198671894),(470,123709555335328),(471,596753596976872535763031662740),(477,36890539525700362504090002857280020532),(484,74960522079071360662085784),(485,106115557187636),(488,851275997957562420),(489,596755108835262964628234428573),(490,9335137989765186732189),(491,106115557072948),(492,1013430877136027808),(493,131949516300375),(495,465521675725584822268471689356),(497,103915459944500),(498,66498890031611783951884340),(499,118209849516179),(500,139104395993295),(501,463926290983346229),(502,5111711971772292256281481385705525),(503,5111756536707122899772992333774990),(504,1135011021691519029),(505,76170481055921719178928181),(507,12886237208),(512,76473413563729549345390645),(514,972894631593811989),(515,36574286156372233047711761),(516,1540353673946251286),(520,981897982155931678),(522,11437373171306787676191),(527,80273342496835),(529,188022797295683),(530,423386195876323335),(532,887298196832829572),(533,896305396087570564),(534,950348591616016516),(535,124804368744580),(539,1013430876934627488),(540,99143871166988697640960004),(542,13691822212),(543,14228693124),(550,8296352310013454361379438493581316),(551,1071983719874216099),(552,309517050082244038691221921817),(554,1040455772629557383),(556,117661570228358),(557,126457663250566),(558,126458938318982),(559,76171514082661373303554078),(560,3837283093786831036438),(561,693314432268511482014500855828),(563,8302034753247350628505),(567,138551350992993),(568,9150670557827942711472),(569,1135044559480258590),(570,9150553418602596302968),(571,37780887443024900887027720),(572,1139516820878950452),(573,15053020595190753755202),(575,923326993851793540),(577,932334193106534532),(578,15436374040),(579,8892199938872273272884),(580,986377388634980484),(581,119860593524899),(584,16980295873),(585,138546787024920),(588,1333122118241779737),(589,108211478896886720404004943),(592,1080987620459790493),(599,74962293182692814098923693),(602,954863736585379972),(603,51180308353201740349642375932773048340),(604,108210962388052657274740804),(605,16980517039),(606,544992186539212853),(608,2535556246633138567323417024053256),(611,8302007728900203356313),(612,113945095885355379520225302),(615,1085491219751624864),(616,963870386418819095),(618,131402243891334),(622,8302021240249243934873),(625,14942295089804420415504),(637,1013428127953821748),(640,8264852966541776592913),(641,136904298946775),(643,9187451432339941802008),(644,1013431426018943109),(645,8302034751048126046365),(652,7895918115861831000198),(656,1477288986585784345),(659,1085473625686139025),(661,1121520016703365172),(663,1121502422369714326),(684,64382863906313925882445969),(685,1004420924873859218),(686,8302007728900068868255),(687,55617339895198896143892503),(688,126035128804232467466305562),(692,1004404982089474194),(693,869295345343078550),(698,619042864544611909206187196570),(701,262463237744594294381683556356),(704,1391660117304483860),(705,117108525670452),(712,309517048606315360509656973316),(713,8892344074404938571983),(714,136904298405940),(718,1139532215988371613),(719,1135030266232471759),(727,981897982156210240),(730,1135029716073283614),(731,72846082639510307039600785),(734,1085485719240327327),(741,986407080079646870),(752,999917328870326343),(757,136901479809076),(765,1477237858892300305),(767,1884387),(768,6936777508117519024282),(770,126458535805143),(771,124830814715678308998627350),(776,4464607518978239553558),(777,1085473625686122641),(779,13208364209916567142455),(780,139103657705574),(781,1540314091997552691),(782,139102919524565),(783,257522661221262924919569956886),(784,1044962122311327951),(785,75868876875959185482023074),(786,15237433991081509568534),(787,3726535066004113006600),(788,886432170263504816850288263238),(803,14698586275),(804,1013428127618572441),(806,1013431976379195590),(807,959356339216719933),(808,1139543209829441698),(809,534854479392342630273269604381),(810,36573806527536961952342041),(812,15906414724),(814,1085495069048963248),(818,932333094467485846),(819,69521204589670399349014662),(820,31435797993673398440861716),(822,201218077605934),(824,1139534415280119996),(830,614085967227612881314546647188),(832,1080995317645164718),(833,31133049881308641494245398),(834,4464575984431777882137),(836,1085495616254386338),(837,40047841426055984599304929536474611764),(838,8302003193411046637592),(841,1085498367650930864),(845,113945095885364726375833625),(846,126035018222850515277357075),(847,828757449729155124),(848,126035128849273411609174061),(849,101167351906356),(853,1013427027301343385),(873,1121523865061089433),(874,869295894964707481),(876,122609238007904),(879,1139537164662710374),(880,986407079945412756),(889,3468379734762796081177),(890,9187437920985398296600),(891,3800484181234002878517),(892,1139532216055480416),(906,9335174021313602265141),(907,8302021240249243664543),(908,1751936540138848260),(909,3481897),(910,1769950938648330244),(911,1787965337157812228),(912,56825417196149820548546612),(913,32038895664264827462058000),(914,107598678076773038303649797),(915,1823994134176776196),(916,1842008532686258180),(917,1126024165750956215),(918,8744747601617900642452),(919,3514653),(920,3547445),(921,869298643609600052),(922,8117540287063797211188),(923,4464580470439084851220),(924,64382089098034530724585524),(925,26296534901074886576562205),(926,1040432131183337622),(927,3514641),(928,16980386011),(929,14352044320389790793794),(930,1540282755446136851),(931,139103724822735),(932,1013428127752437831),(933,1085491220020060320),(934,16175128798),(935,124258908332084),(938,1080982120351064196),(940,3514649),(941,3547417),(942,4464634540571238801430),(943,1126003273486254132),(944,1121496923536261172),(945,84930433299070833855250452),(947,3547421),(949,9298244507667832733726),(950,36574286156372233114869785),(951,1697914241036247095),(952,3252519),(956,31434469665966105446055953),(957,2433305),(959,3547433),(960,62871706577752443885592718),(961,1783483730447679532),(962,8892330548760434458676),(963,1135023664799686749),(965,1139543211641372845),(966,881479806750249125659288428580),(967,906280311455140562511805857838),(969,1261038134381191175),(970,93091752515155400356765716),(972,1121523865060843572),(975,106115154231348),(976,287231407963658335234835030038),(977,3800484190579449061429),(978,1400676115739500597),(979,170976205807638),(980,3547447),(981,1333122666856620037),(982,1261055728781877273),(983,8892344075504449691793),(985,8191142586633432547473),(986,36574286156374983437623332),(987,9150670558927454314672),(992,137455128600798),(995,51177732271744540592822693277680771078),(996,3481929),(997,3514697),(999,999900284628230297),(1000,999917329072046230),(1002,2150150844642001512495154605703212),(1003,3800484190579650388021),(1004,262472305868950137102397882384),(1005,80273342496875),(1006,3383639),(1009,3514711),(1010,100615985504308),(1011,80273342496868),(1012,116558031536260),(1013,864771401797632064),(1014,1333132013376667673),(1015,11437229051169768464409),(1016,972894631594459268),(1017,1134987379439861884),(1018,1085491219684229282),(1019,12617996332615759814681),(1021,3514721),(1022,131951194325124),(1024,3062953366294790068313803915993096),(1025,3416421),(1027,3481957),(1028,262474118076966323544475885574),(1032,12101532542246559785030),(1036,963850593599782998),(1037,9298118361792853803060),(1039,819735405523927094),(1042,1035908187637710950),(1043,684627416702812184),(1045,9298127371192272715900),(1046,76473413568229301621891234),(1047,1008886589873487968),(1048,72846267003353408694837410),(1051,32522225015950171237604917218329126299041620574233),(1052,1126003273486491802),(1053,1130524467044843668),(1056,657604719426961424),(1058,118761551192116),(1059,13134568226422339960885),(1060,8523409190731657134287),(1062,107605761626497342771732500),(1063,1035950523533221990),(1064,1612420065151197271),(1066,828760199582089268),(1068,544994935452770340),(1069,76473450434697501013721236),(1070,101167351799943),(1073,72846082603469412171366536),(1074,1134992872366907445),(1085,1139543210634780829),(1087,72846303896839357023404192),(1090,16980222140),(1091,1139514621251829812),(1098,981897982155882520),(1103,1139543212514091221),(1108,119860996194508),(1109,15385052987364913676341),(1120,72844901921771755886887046),(1123,8892344075504718176401),(1124,711649014467035166),(1130,139103255052384),(1134,37056632180424777868648959363538632844),(1135,2150158270771006118239077379776518),(1136,15436030057),(1138,1603338098971279413),(1140,15385129552409084207124),(1141,4503096072946298853675777553211444),(1142,1121514519009992725),(1145,10201726985),(1147,534854479835213126073603793044),(1149,7932964725840985636894),(1151,1540281106178498585),(1153,9334903782793958146100),(1154,1013428127954034847),(1155,828760197904277556),(1156,4464580473187864035348),(1158,8892344075503711543453),(1160,139101979844796),(1162,986376289995956374),(1163,138555176222816),(1164,127008090284239),(1165,1117012568181407864),(1166,869298094457651252),(1167,139102986444852),(1168,1121498024322269208),(1169,1032508491654038717615017787445),(1170,1121528263711580313),(1171,66497856883326622303944756),(1172,9187446939188426367007),(1173,1121517267924459716),(1174,136905305366552),(1176,31133566534276586880155679),(1177,7268841412844082880644),(1184,8043753310768959438996),(1189,11437373174605322534943),(1191,66497856775238581174181940),(1196,1540278906014343187),(1201,123710025072775),(1203,16980345005),(1205,1139548160786137292),(1207,9335133486168378351764),(1210,1540287703248216083),(1211,124825501864207505133060100),(1213,9187491980683064377497),(1215,1116972980930379896),(1217,2072798),(1223,136904768757973),(1231,3456759802611396243640586916833859183545827332),(1238,1008926177124515936),(1249,31133566412667302313074696),(1254,131956026753228),(1256,16175055055),(1258,8892299034009074376734),(1262,1540287703718486098),(1264,136903627317300),(1265,28412966809682178847457300),(1266,28412966809682178847457288),(1267,3579060201952221798408),(1269,15503990991),(1270,972895731106570438),(1271,1544791852162007048),(1272,9187437916044307701812),(1273,4464634540024033370134),(1274,3383607),(1275,8892199939422029078685),(1276,7564052382712138514580),(1277,15973728467),(1278,1139543211641249844),(1279,544759509646406076895413289100),(1280,65288783381669163299807284),(1281,139102516387892),(1282,1540282755446104086),(1283,1130524467246309524),(1284,9335115471769868869780),(1286,16980476124),(1287,8486470664936548933766),(1288,7859209280796557885492),(1289,130857387212871),(1290,9187469458837173674137),(1291,11363757328498918924313),(1292,8117526774614707970100),(1293,5571461709593850413081),(1294,16980345020),(1295,100615582826548),(1296,9150310206077084893214),(1297,72544035679071181414326429),(1298,31433842359554766616559624),(1299,76473450380641657678979229),(1301,8302034750498168823961),(1302,1013430876934512799),(1303,1139511321576022068),(1304,33249297426095927156465746),(1305,8486204919017993150497),(1306,16779190503),(1307,16980517095),(1308,31433842359558615108583432),(1309,108211478923908868997890135),(1310,16980476092),(1311,84122639171612),(1313,1085489568000868404),(1315,139104060145843),(1316,9335137990867785367604),(1317,1035934029449527348),(1318,959370087072161844),(1319,869295894964723865),(1321,16980386007),(1322,107605761608481291773313029),(1323,139102986444957),(1324,1261024939771871249),(1325,86321931657268),(1326,3416373),(1327,1139543210634526877),(1328,3468379737510031597590),(1329,5608481308422950846488),(1330,6420241645857945133108),(1331,136904768495668),(1332,127006478770240),(1333,5756073231430671646748),(1335,621515421257923492424391000279),(1336,1612349146651205719),(1337,3383655),(1338,136903694671924),(1339,65289927187904617560219783),(1340,1013431976446238880),(1341,1013428677374107801),(1342,1013430327178428571),(1343,959372834441994292),(1344,55617340012301285031919703),(1345,1013416029701980302),(1347,66528238657544),(1348,1085473625552068770),(1349,1333122668668682257),(1350,7859159753297231028276),(1352,711652310518341665),(1353,9187437930889862127668),(1354,1261055728110739476),(1355,828760197904236596),(1356,534854480019513913832874475573),(1357,106115154108468),(1358,1013430326977044532),(1359,11363716799950899028004),(1361,1139531116677685405),(1362,72846267003353408627556505),(1363,62871706505693199774892168),(1364,7121271963854503649425),(1365,10920940921526195453990),(1367,1603336999258325045),(1368,7121271929760917979152),(1369,1085498367650955437),(1370,3726481014562448678934),(1371,869298093920936096),(1372,136904768676053),(1373,139104395894989),(1375,138000387637410),(1376,136903694426164),(1377,549697972062271710891632468118),(1379,1607802660835196936),(1380,8117540287063797243956),(1381,8302030245798761463872),(1382,13909844887875795599415),(1383,1477237308465381401),(1384,477897147109524877472645136524),(1385,819742003801809029),(1386,8302007728900069138585),(1387,120410818732189),(1388,103372308125947652242915350),(1389,2924873),(1390,1067419639053328420),(1391,1085491219684073617),(1392,16643981417),(1393,31435023104301719850500104),(1394,16980385985),(1395,31433842368565814363340808),(1396,8301904129063323426973),(1397,954848893110493205),(1398,864776896871931929),(1399,6937173413731375961323562964074583),(1400,139104395911375),(1401,11437274089914821238809),(1402,2072814),(1403,136905305669848),(1404,819741999438700567),(1406,1265563178176503830),(1407,1396172513025105942),(1409,153933775577110),(1410,1540295399829979158),(1411,1261037034869563397),(1412,1333121018595950600),(1413,990909030104334357),(1414,1333121018595950617),(1415,76472675112910429073121300),(1416,1126024165952250003),(1417,959367336615452819),(1419,1612345298226176038),(1420,1121523864859771033),(1421,3800484190578844942344),(1424,11437274089915827929119),(1426,124258908332187),(1427,53199193175658590463164552),(1428,15973728443),(1429,7084252354570109820981),(1432,299616552193001333677013278740),(1433,1540287703248683030),(1434,972895731307806868),(1437,3837386685926659776537),(1438,14228070505),(1442,1121517267924459668),(1443,1333122667527847961),(1445,963859941059395735),(1446,124825649627337670324174870),(1448,136904298913976),(1449,136904298897592),(1451,963857191877664901),(1456,16779190447),(1457,869298643609600157),(1458,16779059359),(1459,16912425077),(1460,60150848751903525773131908),(1462,15237479035876493942822),(1464,869298093987979417),(1465,995397782700515474),(1467,8892199939422029086877),(1468,886396201694835028218805321794),(1470,11363757332347545362452),(1471,8892344075504450134176),(1472,968374537145335943),(1473,8892344072205848141984),(1474,8486331036855090684057),(1475,1071983720074371111),(1477,972894631594328085),(1480,8781442908838572581009),(1481,1040432681274720431),(1482,16711442534),(1483,1013416031648350367),(1484,206716307144807),(1485,9224218816401005338781),(1487,299616552193177004301131112470),(1489,138552693170293),(1490,131955757473863),(1491,1117016417209884792),(1493,130857387475110),(1494,1477288986652835848),(1496,869295345141801113),(1500,1794207),(1501,16107118697),(1502,8523224525002509590663),(1503,1080963976730959895),(1504,13208364209916567281702),(1505,549710363957796167558068674705),(1506,120410953269398),(1507,1135012671898640540),(1508,2048111),(1510,8191286701821508403345),(1511,69521536486930945859100822),(1512,1013428677844287638),(1516,11437373174605322436639),(1518,128108608250023),(1519,6494006103054195196039),(1520,2454458795565067020058235112759321),(1521,16711950551),(1524,1949875),(1526,25233924212),(1527,132506050724002),(1528,138555110064320),(1529,9297978755151536250903),(1530,122057469034658),(1532,1035951066040426535),(1534,1085491220020134095),(1536,1612345298226176055),(1539,138546787590249),(1542,1603345245797105669),(1544,138554572800097),(1547,136903627808952),(1548,262474420603587145679784525828),(1549,15237762763203378135127),(1550,711647910324084761),(1553,69521425950599287018021011),(1554,869295345208860817),(1556,257515709196756299360782983176),(1559,4464634540572312649736),(1560,16980304031),(1563,1135007168165584950),(1564,1135030266232430748),(1565,108313439338637),(1567,725166955476254736),(1572,36573732709031619284221974),(1573,1139547059462307960),(1577,8892366593502519410822),(1578,138552692973633),(1579,72846082639509205313364113),(1584,9150233644883486449693),(1586,137454457438383),(1588,1013430876934693072),(1589,864777999537676313),(1590,869298093987979421),(1593,72845455265533977341075596),(1596,1639378441399271473),(1598,1080948026832748574),(1603,69521425955105635693084806),(1604,131407076188294),(1607,14966907031),(1608,136903627571353),(1611,138554572218465),(1613,136903493345433),(1614,8892344075503711551645),(1615,1004420927289032734),(1616,1139534415213011140),(1619,13208337187768912715823),(1620,9335137974922450845856),(1623,1085494516742758562),(1625,972895731106242695),(1626,1391668916484759605),(1628,1139543209829400738),(1629,10921017483819506597896),(1630,119687567256963715040862274),(1632,69521204589670402033369222),(1636,1013429776952729733),(1638,1013430326977396884),(1639,52896666541324006669254792),(1640,972895731307823254),(1641,108205650081585031507910743),(1642,10330568530181138620424),(1643,56826646987983072070380302455355416580),(1644,1540287703718486038),(1645,127005942538415),(1647,1139543211641413805),(1648,139102516682909),(1649,8265145769249180598430),(1652,990910679573217349),(1654,463924093771833369),(1656,14899617967),(1657,126455716831366),(1658,1855540226450571272),(1660,7969961830873688367239),(1661,977398225181523992),(1662,8892344074404938064017),(1663,990910679572783251),(1664,544992183452082198),(1665,9187478468785342161058),(1666,990910679573217413),(1668,138000991567895),(1672,131956831363177),(1674,16175055023),(1675,206716307046453),(1677,106115221553185),(1678,226507516444776),(1680,1013428677844287623),(1681,1130525566757953671),(1682,8892344075504718160017),(1683,1013430877135978650),(1684,1712335),(1686,123709488275606),(1688,14899699867),(1690,1139540462862344349),(1691,118211795476633),(1692,139104060448981),(1693,68009641239055924328562821),(1694,1139528917520195737),(1696,136903760986136),(1698,16175079631),(1699,14647106643980540108804),(1700,136905305563160),(1701,8302034751047790502041),(1703,1121520016568869021),(1705,9334786668309637005398),(1707,93091900341310668878880793),(1708,1139548158973976733),(1710,16174932127),(1711,15973752991),(1712,1139548160517480621),(1715,864792845495762997),(1718,1607818055877165076),(1719,131957301747884),(1720,262463237744553761983627837444),(1722,972895731106570390),(1725,1040450275608510671),(1726,13208945174268498165830),(1727,1333121018596032520),(1730,131957436235919),(1733,136904768757975),(1736,232759023736076107084845989908),(1737,85770229178396),(1739,1013430876933709905),(1740,544759510679549850211432243333),(1741,909407),(1742,1040432131183206535),(1745,534855082711522775972787028022),(1749,869278299288141848),(1751,1013432525396312088),(1752,16980385951),(1753,7932987261437885997188),(1754,1387164214124494868),(1756,1261043631469527057),(1758,954848886466486293),(1759,1540347077346385942),(1761,119687567288493311217205314),(1763,11437373172956055117849),(1766,36573843204818238504640534),(1767,7969822190145161552008),(1768,1396172513494884405),(1771,9187514498681872752846),(1772,25233924149),(1773,1035929081647349934),(1774,8892344074404938391697),(1776,31435797822529465640943624),(1777,1477288986652835865),(1779,62870046294216368882516103),(1782,1139534415213011077),(1783,262474420603564631530274086916),(1784,968375087236694169),(1785,126457663250599),(1786,36573843357952170841579545),(1788,1860043276791988246),(1789,69519949954306081099792409),(1792,30528586971505176942649375),(1793,1387164214594281522),(1795,1400675013476409397),(1797,11363757363134139375652),(1798,1396149973305188390),(1799,487301963811353673864000347708434151735300),(1800,10920940921527000735752),(1801,1477237857751433241),(1802,1843419),(1803,15089828501747556081668),(1805,62870636594538024132509831),(1806,31435023104301719850500113),(1808,31435023104301719850483720),(1809,257522661627167870579594543126),(1810,71939609680768615469858967),(1811,869295344537772182),(1813,131956496654540),(1814,6567788573550717616156),(1815,1085491220019667089),(1816,132506655137951),(1818,14228070465),(1819,869283245211238428),(1820,8264573720276410548248),(1821,10330316308810393894920),(1824,49183545467200384353816668648668971012),(1827,126455515504783),(1828,869295345343185049),(1829,76167972019532010070442038),(1835,14905446628856175190060),(1836,106113812078646),(1837,981897982156128310),(1838,1135026966690889852),(1839,1035947774888738918),(1843,13134604257418516668452),(1844,14905446628856040955950),(1845,9335137989766461898914),(1847,1818735),(1848,5608458752490387791896),(1851,58337386136381010359820311),(1852,486445391383289909),(1853,1013398437112578076),(1854,684615317376630808),(1855,1818843),(1856,1116971880478351369),(1857,981897982155915292),(1860,1013423726283374737),(1861,8264965591174996852832),(1862,136904097587413),(1864,8892199941622662971552),(1865,9150409306713055330424),(1866,1013431426489106595),(1867,66498779337617298539855896),(1868,9150598493085333971064),(1869,1117015316825890936),(1870,9150233644883486449689),(1872,5030587289350263676379811615522936),(1874,14499438108649850052614),(1875,1117016417612955768),(1877,72846340790330252751814813),(1881,35062058741003645136085011),(1882,8892344072205713907872),(1883,8523413693229088104591),(1884,15973753051),(1885,1135033558257049705),(1886,9187491980683265704089),(1887,28412966742131483441569812),(1888,139104395845791),(1889,9335178518313542369437),(1890,18135842811238431282331656),(1892,1477237858892283921),(1894,1387177408264028205),(1895,18135842811238431550808072),(1896,2072783),(1900,67103352950414751847989380),(1901,15100797039),(1902,1391626030229389320),(1903,9335174030108284944436),(1904,136903627563161),(1905,123153423343712),(1906,10939736169),(1907,6789226073525979463830),(1908,9150296695277598482455),(1909,1139537714083274914),(1910,136347495342117),(1911,2398315440155648008200),(1914,1139543209560785053),(1915,287234733911821994499751952420),(1917,8264843959344669401113),(1921,9187491975735597891741),(1923,1139542661952872654),(1924,139101912424544),(1925,693290553105494736056518647830),(1927,68009641311112967805321352),(1930,8892344059559383679133),(1931,16108011625),(1932,1693437030895902744),(1933,138000991568022),(1934,132506655138011),(1936,1013429227532525654),(1939,1071978769454391462),(1940,702645111263600673),(1941,614086269680406192556596240504),(1947,29319661214925547374821384),(1951,136903694753975),(1952,1121520016569147575),(1954,510087820219872651512143593616),(1955,309514328670786163637647212552),(1956,10330613578273650843665),(1958,11074043957),(1959,100616455241779),(1961,6004321182859828938084939829657605),(1962,66498779238544706290983045),(1963,557121078272726585324201902213),(1966,1130530512345358486),(1967,9335169515514951745656),(1971,14027366532),(1972,108211479504938641937719383),(1973,463918594066366486),(1974,1121514519011033236),(1975,69521536662592225671700640),(1977,995412629462950021),(1978,10920940921526195453977),(1979,124825428261900788135673878),(1980,15385471823781741166645),(1981,7121235941654688694429),(1986,4464634540571238801428),(1990,15385435794984722268213),(1991,3800484180133484576788),(1992,990910679573102613),(1993,116010826260646),(1994,1387164214594297909),(1995,6936696433976968110220),(1996,15237474527328594223135),(1997,1139534964633067703),(2000,11363649242107862032389),(2001,8302025742199268319385),(2002,11363757328497979400217),(2004,15237479035876493942839),(2008,139104328851669),(2011,711652309847171095),(2015,8892299023561633554589),(2019,5829873724570430832665),(2020,131954281414705),(2022,8302003193961137995806),(2025,9150598491986426708088),(2027,72845898136035275568423069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173c31086ad0f81 0x86e2e7874c83e7 0x82410583c91161 0x223403a8123016a) (w 0x1aec49c8167007a 0x1cca01ec0051362 0x59e1c284171726 0x10741be814f04b5)) (q (w 0xe2c767888c856f 0xf744588149056e 0x366412d41498766 0x105c178838b1e9a) (w 0x21ac03981490836 0x1a5424f84a309de 0x5264d382770cc6 0x64c14c8e250705))) (q (q (w 0x1ac437281670292 0x1c0c01e86ad0d5e 0x269c51b89b30a2e 0x144d88caf1dc6) (w 0x19bc17b821b135a 0x1d342e988cf11f2 0x52609b8624807b 0x59c1c58b0d1119)) (q (w 0x20cc3bf81491272 0xbb420b86c9107e 0x233c5d58695050a 0x11f46ae84cb098a) (w 0x26cc35d88f9195e 0x1ac43a685a511aa 0x265c4d3866f0e06 0x144d88ee3007a)))) (q (q (q (w 0x22341c58a4e8437 0x20fc142877f161a 0x59c22c8dd91756 0x1c0c35888f91b3a) (w 0x1aa0b3c0051362 0x20fc44685550eb6 0x24e406782630082 0x261c10d85d702ce)) (q (w 0x23544d988f9195e 0x1c0c37186af0e9a 0xf44cb89a70cde 0x37c201ec0051362) (w 0xc94178406b8716 0x59e2a284c6819f 0x20c210dc6611ac1 0xb2212dce6b1726))) (q (q (w 0x19dc2ff827d1f36 0x32215bca370cbe 0x144cd4027804e 0x22443f288d28193) (w 0x22403c80bc85e3 0x52c0a083071192 0xf443518b8506f6 0xcb61c387e5067e)) (q (w 0xcfc1968a8d1195 0x29ac3f28857070e 0x333a196c3f706d6 0x209c53280890062) (w 0x298c0a8876110aa 0xe240b185eb06f6 0x27c14e4341867e 0x174c5e18205057a))))) (q (q (q (q (w 0x18c1848702813f 0x22241abc5990742 0xe6c44a808d013e 0xfdc19f8383122a) (w 0xda62aa80f286b7 0xe4656b8b910cfe 0x7ee2ea8f7303f5 0x34a41b38031017d)) (q (w 0x7e41b483bb03a6 0x222456b81fb11d6 0x54453188270112 0xd041ad815b02ae) (w 0xcb454888531e52 0x1764114821d0462 0x100c1fb8209067e 0xcb638688988063))) (q (q (w 0xcb41a0c38916a5 0x22346d884931112 0x13b43c0432d8062 0x16e42e1889506b7) (w 0xa7418483070e0e 0x21dc19f838319e6 0xe862b68708872f 0x1a0400a896303be)) (q (w 0xc9c27384ed0942 0x13c0458bdf017e 0x2a9c00a41df80aa 0x521dacd4509e2) (w 0xcac78780c509ce 0xb243af81b5076a 0xa5c1e881df157e 0xe5c1c1804f00aa)))) (q (q (q (w 0x21dc20183f7067e 0x139c73f8014836b 0x31678780c512c6 0x27fc4b183050741) (w 0x2e4276806303b6 0x2e62c1858f0022 0x135c38486e30029 0x258c692832b060a)) (q (w 0x2e405f808b011a 0x222405cc58f018a 0xfdc029805b009a 0x214c0da88770806) (w 0xcb443c820f0432 0x3161048031111a 0xf8c0458f9707bd 0x3ae444a41df857e))) (q (q (w 0x2fc18284e709da 0x13c41954305817a 0x2fe05e80bf060a 0x139c2e1867f09ad) (w 0x349c1e8889505b2 0x22242c7801f03ba 0x22441380d701b2 0x7e1fb80bf011a)) (q (w 0x7c03e868d16ad 0x225200fc1df111a 0x2fe3718abf014a 0x2d5c69d85bf0e12) (w 0x2fc6d78708860b 0xc1441380d70202 0x298c0ef801f09aa 0xfdc10481b5018a)))))) (q (q (q (q (q (w 0x21dc018888d0806 0x21e410c8853041e 0x152c465401f865a 0x2324062ca01017f) (w 0x215c50f814b0282 0x824112820f119e 0x7c1c387e50062 0x2fe05f88ce836b)) (q (w 0x236402f8319185d 0x280453a819d10ae 0x1b041bd8285017e 0x124c46488d10c62) (w 0x28bc52d814b0282 0xcfc178889d143e 0x12d205fc3870fca 0x52c00d89330d56))) (q (q (w 0x61c43341df8282 0x28fc0ce81df1402 0x8647908187870e 0x100c1fb8031017e) (w 0x7c0a781b50412 0x29cc6698988833b 0x262c35d8b991066 0x264c2a58387067e)) (q (w 0x22b45178493033a 0xfdc0c3854b0a9e 0x6d405f82190806 0x67600f82090062) (w 0x2e141bd8b271bb5 0x21ac417808900f2 0x52c0a0819d1162 0x2fc10c8387067e)))) (q (q (q (w 0x824018801f036a 0x391a00fc01f143e 0x38b42e382050142 0xcfc1b58025113a) (w 0x7c11082150412 0x170c1ad84108063 0xc1c18487070b72 0xcfc5e7829d19e6)) (q (w 0x2fe2c788ca80f3 0x307410480790705 0x85419f8031179e 0x2e44654079803e) (w 0x17402780550173 0x307445f80790706 0x824201833f179e 0xc6018801f042a))) (q (q (w 0x26b40468357130d 0x24542f5839b013e 0x23e443588cf0706 0x100c19f80311162) (w 0x8bc11581690412 0xc600f8221042a 0x2f2027c5a51501 0x33cc14e80a1120e)) (q (w 0x4340ab833f06f2 0xe4202ace8b0112 0xdec1c4810d19e2 0xf4413f405d867e) (w 0x7ec02e807994ca 0x23e419f8055130e 0x56c7458089021a 0x156458886b119e))))) (q (q (q (q (w 0x38bc278858f07a5 0x17642087fd1a8a 0x35144868bb9001d 0x28642a9409f8b8e) (w 0x142453c85f5093a 0x19fc03c40bd801e 0x2d946af86af017a 0x1e6086800d0b8e)) (q (w 0x1e205ec2d909ad 0x5a42e3809f1446 0x17419f83890412 0x1540ad815702a2) (w 0x8bc10a82210062 0x82400f81690456 0x241c7ab887080f3 0xdec6ed83070406))) (q (q (w 0x174086809f00f2 0xcfc2e3815702a2 0x854110803100aa 0x7c0b4822b045e) (w 0x2f42f8405d8412 0x170c27380a50cfe 0x774693841107a2 0x146406b80d90202)) (q (w 0x1e65ab88bf1192 0x14c02d804d0171 0x100c05f88bf00f2 0x15402e8c1d1f9a) (w 0x8bc10a82210062 0x82400f81690456 0x171c4508bf4809b 0x3a0c0df8bcc80a7)))) (q (q (q (w 0xafc456858b0afe 0xb145b987b280bb 0x1e402e805280f3 0x38bc45b40538b8e) (w 0x9444e815100a6 0x8840188055009a 0x5a4115822f042a 0x22da00fc209003e)) (q (w 0x7c2e3874d0442 0x962e3874d112e 0x20ec6324031803e 0xec4c8858f00c6) (w 0x21c40d880891992 0x367407d890b0b8e 0x100c2e3874d067e 0x1ff401888970456))) (q (q (w 0x171c6ce81510e9a 0x7c104833f028e 0xc410a88d68063 0x1794698403b912e) (w 0xd449381d90592 0x40c1e8869f0302 0x2ef452d8b930ffa 0xcfc485803b070e)) (q (w 0x6f201dc01f0412 0x97452d8b9307a2 0x2eaa026c33f070e 0x1340b0805900b6) (w 0x7c201803b0cde 0x39c443c403b8062 0x170c00c810118d6 0xf4433d87070b72))))))) (q (q (q (q (q (q (w 0x3440a080d706da 0x100c19f803b002e 0xee018801f0412 0x136110820f10f1) (w 0x14e0268fc710ed 0x864456854b030d 0xec0298209041e 0x31442b40558062)) (q (w 0x82453588c9044a 0x97402a405b80a6 0xe1c5de814100b6 0xcfc1b5803b00a6) (w 0xee018801f0806 0x14240e086791651 0x156044894f03b2 0x1541e8867b0e0d))) (q (q (w 0x209c531885300ab 0x100c10a821907ee 0x5542df801f0412 0x53c029804d02ba) (w 0x152026c0310076 0x22fc4648c1d021a 0x574029804d10f2 0xec0a785bf02aa)) (q (w 0xc600f82090062 0x2a4446782151119 0x1360a7815b0077 0x6ac07e84ef1359) (w 0x23ac4d786e503f2 0x261c56b81fb0e0a 0x23e47458089021a 0x824115822f10d6)))) (q (q (q (w 0xda202ac0310076 0x222456b88970356 0x298c71c823110a6 0x54402a83f7104e) (w 0xdac01d81e51b3a 0x141048403067e 0x70c018804d003e 0x167c671870480ab)) (q (w 0xf4439c80ad124e 0x9745178a5b1726 0xcfc02a87e5070e 0x13400f82090806) (w 0x87444e404d8062 0x83c45840558452 0x5a43f280551c72 0x156026803106d6))) (q (q (w 0x16e7948efb1119 0xc6018804d00aa 0x7c029802500b5 0x6b413f87fc804b) (w 0x80456183d101f6 0xe0c2e382690e9a 0x13619f8d9d0e7a 0x163c09a873d07a1)) (q (w 0xcfc10a88bf1196 0x82400f8031009a 0x22242c78134809b 0xfdc1c1829907a2) (w 0x824201833f009a 0x136012801f0062 0xb9444a85991111 0x298c11888530736))))) (q (q (q (q (w 0x82448a81c3111a 0x15644c340558076 0x26b4390882f021a 0x8bc435839b0116) (w 0x29941e880550456 0x1cf41c1891504d2 0x94026803b1b3a 0x7c0188209067e)) (q (w 0x226200fc031143e 0x379a012c8d9042a 0x173c4e64031811a 0x166c2ce404d8b92) (w 0x1444070873680ab 0x9dc3f485411b46 0x10a421680031032 0xbe202dc7e70c76))) (q (q (w 0xcd41918f8f02da 0x1f9c14186c104ee 0x6c0638f0a80bb 0xd9c1cf81cd081e) (w 0x10f414584a9152e 0x384c07084d90fce 0x8243ad87cb152a 0x1b2405a883f107a)) (q (w 0x144bf86bb0c7e 0x1f415180751202 0x10a413582b10862 0x2064095816906d6) (w 0x14f42c58c6880c7 0x1e621f843d1ece 0x18bc49187c5159d 0x243c1a08549172a)))) (q (q (q (w 0x1f9c25284310e1a 0x1fcc473864f07ee 0x10a403c88190006 0x22c031881e8117) (w 0x206400187f307ee 0x18a045c42900f2 0x90c05d406380f2 0x238c1c18b4b013f)) (q (w 0x22c7d1882700c6 0x129424e80030fe6 0x2064214826904d6 0x18e3f4843d00f2) (w 0x24441d988ab05b5 0x354c48940798862 0x18c417870b0852 0x3cfc38788e68117))) (q (q (w 0x20bc218805d11c6 0x14412853f00c6 0x2064045890f0fd2 0x9b4489405d8852) (w 0x20643f4842900ba 0x78c329801a80bb 0x210403c82510fe6 0x36d476483b301c2)) (q (w 0x20f439887cb1c06 0x12a4364883f106a 0x25fc21e8ee5094a 0x83403386c5066a) (w 0x21f41fb8a7f0a82 0x10a4218881900ba 0x1fa43f38063105e 0x3b242ac884080bb)))))) (q (q (q (q (q (w 0xecc41e87cb087a 0xf1c00d824701ea 0x20bc36488351156 0x1f9c31d86c500c6) (w 0xc3f98a7f0862 0x1fa402e806712fe 0x1e621483f710fa 0x200c47283890085)) (q (w 0x2b3c15187c511c6 0x10a42188005104a 0x1e603c805d0fce 0x1fcc03c870b12fd) (w 0x174031882f0006 0x18e001881880bb 0x1e63f987e904da 0x1f9c045c0eb012d))) (q (q (w 0x32e435c81e70666 0x1ff436e842d085e 0x2b94417822300f2 0x2f8440f40a58fe6) (w 0xadc3a786bd0c5a 0x2bd451e82c90fce 0x30c4464865116c2 0x2944bf80031032)) (q (w 0x209410d801b0446 0x10bc51b86dd19c2 0x1ff403c8483085a 0x2963f98ae5105e) (w 0x25fc3f9807900b5 0x29444a804100ce 0x1e423f84890906 0x32440bf853680b7)))) (q (q (q (w 0x2b6388897e814b 0x15044178b35014a 0x10b4215805d1942 0x16c3f587f300f2) (w 0x1fca031c7f300c6 0x166c08a40a58006 0x14fc14185110a1a 0x2ee14188268173)) (q (w 0x2b205ec6390fcd 0x2064650882f0172 0x209c02d87eb014a 0x1fcc03c842d00c6) (w 0x11fc24488a900ba 0xae202dc0790906 0x5c03c40638006 0x2960208daa80f3))) (q (q (w 0x375a056c5bf062d 0x43c07940b9800a 0x3162788862817f 0xb7a068c6c31c15) (w 0x151456a40d989de 0x3d631e82f481e7 0x308a07dc24b1551 0xdfc77340fd8a0a)) (q (w 0x40e3178a308203 0x5d2086c6371f51 0x43c0fd4135849a 0x5b6316825e82a3) (w 0x12da0bac6c105a9 0xaf41f7417f80ce 0x61e13488c08303 0x78a003c09b000d))))) (q (q (q (q (w 0x192c032419d83c2 0x1fbc19d872280cb 0x20fc3d4840715e6 0x149c05841ab8d92) (w 0xbb433b82570186 0x1a6434b87eb05de 0x11fc02d86e70e1a 0x6b63fe84f10906)) (q (w 0x30641a786e90d39 0x283c40c8b171bde 0x2164068881f0cb6 0x107c13b8c0d074a) (w 0x182402d86bb0fb6 0x39220d8c5fd1006 0x1c2c41741b597d2 0x70602d8255037b))) (q (q (w 0x6cc056848b1db1 0x20642a080f31706 0x70402d81bd0ffa 0x76638687ea8383) (w 0x16a0e0c05b0382 0x396443f41d983b2 0x6c440f88250716 0x20d43bf873106e2)) (q (w 0x1aec3ed86c9107e 0x9543f381c10c7e 0x1aac00d87fd03b2 0x6f4539805b00ba) (w 0x1aec31f8d1d00b6 0xe1c54641b180b6 0x1040ec41bd867e 0x1fa20d8c7e90362)))) (q (q (q (w 0x1214216805d1526 0x6c44bf8169000a 0x41c64d87e88383 0x16c1df8005104a) (w 0x25fc0e080670fd6 0x5ac16341078362 0x1fac79f881f051a 0x1f9c13b80751e8e)) (q (w 0x38408a8f03105e 0x1429f8f6d104a 0x41c413805d00b6 0x16a0d8c7e909fa) (w 0x6c44bf81c18e16 0x776386805a83b3 0xe9a0efc1b112fe 0x2f443e0850b0526))) (q (q (w 0x13f4083805d0b7e 0x77c3f587e90a7a 0x77e3fe81d9105e 0x77c2df845d0c99) (w 0x7663f481d9105e 0x14320efcb651191 0x93c75a843704fa 0x7863fe805d0b1e)) (q (w 0x2324092820b1b21 0x16940ec88190b8e 0xf1c083882701d6 0x7860f0801b00b6) (w 0x142c08a83a70e09 0x456083805d03c2 0x1f9c13b80751ddd 0x1fac08388270036)))))))) (q (q (q (q (q (q (q (w 0x1b6c06d41e1822a 0x25640e88def1832 0x2c6c2fe87c50fbe 0x248c0c68315088e) (w 0x1b3431587e700ea 0x14781882509ee 0x206436187db083e 0x1fac02d83bf03b2)) (q (w 0x3840838827022a 0x1740f0858f0a2a 0x36c386897e81b7 0x36e02d81150fd6) (w 0x3dd208ac2770699 0x4541d9841b061e 0x1dfc08388270c72 0x90c08ac7e70e62))) (q (q (w 0x15244bf81dd0fd6 0x1d3441241dd81b6 0x20fc68b86330b8e 0x15244bf87fd03ba) (w 0x2f468b41dd81b6 0x23240928171017b 0x25fc0ec881903ba 0x41c41380db0a92)) (q (w 0x110c1688cd682e3 0x169428f87f70d4a 0x23fc07188411a4a 0x1ff43ed841f024a) (w 0x41c413805b0d86 0x77c31c81d91032 0x38441d80ed0fce 0x5c4075801b00ba)))) (q (q (q (w 0x20d44018107104e 0x25fc05e88330fba 0x20fa02ec0db0a92 0x1c343f580bd022a) (w 0x17b42c7801b01d6 0x36c2a4897f00ba 0x17602d8107104e 0x2f602e81c1105d)) (q (w 0x27dc14985a30289 0x10c1c08f9308fe 0x2c6c1c68bb9050a 0xa8c46487e7103e) (w 0x144128ced00ea 0x1ff43f580bd12fe 0x41c413805b0dce 0x17441781d91032))) (q (q (w 0x174417805b0e1e 0xa8c413405d8fd2 0x2f60028825020e 0x2d4c417870f00b5) (w 0x2f440f87e90712 0x7d40b040db80ba 0x121c3cf878501c7 0x145c06d87eb0086)) (q (w 0x2f440f805d0712 0x2f64bf81070ffa 0x209c1418be3105d 0x25fc05e8819020e) (w 0x18fc05a40bd80ba 0x16c35d8107104e 0x19bc62940db817a 0x23242e081158e0e))))) (q (q (q (q (w 0x1ff406d81190246 0x1e1206dc107104e 0x1fac0a2c3850086 0x1ff402d85bf0e1a) (w 0x36c40f80bd00ba 0x41c03a882681b7 0x16dc42040db81b6 0x82c10f87eb1192)) (q (w 0x14f427d801b0442 0x209c3fe80db0fd2 0x2ea00dc05d020e 0x6c4178517020e) (w 0x18fc05e401b80ba 0x13e422688288177 0x111c5398b7902da 0x58206dc7dd12ea))) (q (q (w 0xe143cf80430616 0x1c3438587eb105e 0x41c3fe805b103e 0x58600d80bd00ba) (w 0x2964420807d0189 0x13ac04f88c90162 0x191c6a28e950916 0x41c41387fd0586)) (q (w 0x20bc38687eb0fd2 0x2c605e805b0e16 0x31c33782ef0d29 0x41c373807d0c8a) (w 0x95c3fe84f10d8e 0x1c2c417870d0fd6 0x20bc0d680bd00b6 0x10b43a78a890e16)))) (q (q (q (w 0x1c343f5805d085e 0x58409580b10ffa 0x2ec364883f0eb6 0x16c35d8107104e) (w 0x31605e801b1032 0x171c5cb83d717dd 0x3144208a591192 0x2c4216874f1512)) (q (w 0x1d6c02e842f0ffa 0x1aec05d86c9107e 0x6c40c81610256 0x1c343f58107104e) (w 0x2f402d870b105e 0xcc46cd86548037 0x1b242488b6680b7 0x5bc5d6883a8163))) (q (q (w 0x144e040bb81c2 0x19c4aa40c5939e 0x144a083c0051122 0x58627e843b021e) (w 0x1fda0b6c5430b25 0x1f7422381251eee 0x5c618e8e1a82df 0x16942e38ee913c9)) (q (w 0x7060878e92835b 0x373c0cd814b0035 0x52c42e801a8297 0x66e001889a8297) (w 0x4bc000806d1ea5 0x162c44a40018ee2 0x15fc4e6412f8afe 0x39419c835283b3)))))) (q (q (q (q (q (w 0x233c091832283bb 0x78601e895083bf 0x2dda0f1c03d135d 0x23c56841f98716) (w 0x182c3068628811f 0xccc5c0893883f7 0x10c44d38f8f0dee 0x166407085830a1a)) (q (w 0x37cc22d89ad01a6 0x26a466882650882 0x80e27e80050c0a 0x18bc106c5fd0cd1) (w 0x10c46d989a71272 0x34c2cc80e10a1a 0x23e42e789ad017e 0x3a3427e80051352))) (q (q (w 0x83e10180050c0a 0x1fc45698d5d135d 0x16644d685830406 0x181427e820f1592) (w 0x8664d8836b000a 0x5560aa82b113e1 0x114c0aa82191271 0x166459a89ad13da)) (q (w 0x18141078ac90b06 0x26c410184fd000a 0x1ac45e4826082ab 0x80e713856b050a) (w 0x1b8c2b5817d039d 0x1bf20bec6af0d62 0x3304668420f893e 0x86e68282928433)))) (q (q (q (w 0x1da10ec1e70da1 0x13f41c5800914ee 0x2da467c80bc80ef 0x44c01c8760844b) (w 0xc627780308073 0x199a10cc4fd0431 0x14600284fd00a2 0x1f5c49c8c9b130d)) (q (w 0x144d4806712a2 0x8a414389868453 0x6142b54229934e 0xd1c2b5423182fa) (w 0xa145e48bc084af 0x18d42b58e270d62 0x26a45cc883314e6 0x23544d986bb03c6))) (q (q (w 0x97611489b10a2e 0x97449c83a5134d 0x29cc41f877f0232 0x26a40208b991066) (w 0x23544d986bb03c6 0x97e11489b10a2e 0x1b540bec18502f9 0x26bc0f68703083a)) (q (w 0x261c47c8bc10cd6 0xe2c4198a730c6a 0x97c57f893904ba 0x1aec5cc883f0f52) (w 0x26a428b88d51366 0x8a44d8804103c6 0x16943358f26830b 0xa142238523169a))))) (q (q (q (q (w 0x2bfc49c838b030a 0x20cc3d487dd04be 0x1aec31a8b99107e 0x26c428b88d51366) (w 0x78c4d480410452 0x5060a08256830b 0xc541538e571c19 0x614386895083c7)) (q (w 0x8a44d888d51366 0x3b741a641858a2e 0x95e08c8f4e8453 0x97657886f91439) (w 0x2aac15580610e45 0xedc3e380e70af6 0x9dc6da82ad0786 0x1cc47d0877f1f2a))) (q (q (w 0x9744c34061866a 0x23e432888d5135e 0x46457f425d935e 0xecc7ca89a684bf) (w 0x345c41f87310082 0x80c4d342618082 0x53c364883314e6 0x26a435d82611272)) (q (w 0x5341a64261807a 0x173c3db89ac84d3 0x2d8433b8d150dc6 0x3ac4588b63063e) (w 0xecc01e88f904d2 0x1b1c68b883f0e62 0x286a135c261111a 0x9ac243879f0412)))) (q (q (q (w 0x98444686bb11f2 0x233c105876c84d7 0xf5c0e685bd1162 0x9ac49c86bb11f2) (w 0x9b64d98261111a 0x16f446781231a01 0x9b46ab88b107ba 0x24e4364883f0e62)) (q (w 0x23e4130888d04d6 0xf44d489b30d76 0x48c7df88ce84c3 0x23e450b88b11a02) (w 0x1cc419a803d1352 0x1cda135cd17107e 0x3b3400382750f56 0x1ea419a828d1ba2))) (q (q (w 0x345c41f87310efe 0x34dc467812d0266 0xf44d489ab130e 0x9ac57f888d0a2e) (w 0x26a468b883f0f52 0x1e4c38e4133807a 0x106c41082090042 0xc0419e81ed0cda)) (q (w 0xdcc1ba866b097e 0x1d6c3d489f30c22 0x8614686c9107e 0x1c1456686af0bc1) (w 0x46409188cf0ba6 0x10444686c90042 0x1aec47c89690266 0xdea010c03d1352))))))) (q (q (q (q (q (q (w 0xe1419f8a9b030e 0x61e309886a8267 0x1d6c6e68a591162 0xaaa135cd17107e) (w 0x21ac037814d829a 0x345c41f877f0c26 0xf1c022426d911a 0x9ac090826d1162)) (q (w 0x2adc2de8209119e 0xa1414e82bd05e6 0x1aec47c89ab12d2 0xf468b883f0e62) (w 0x95c50b4045911a 0x345c41f87311b9a 0x26b47b9809284af 0xb242e485cf0036))) (q (q (w 0x2d843828347068a 0x23e47df8f1b0706 0x233c08c8a588127 0x21407089870126) (w 0x3efc309886b00de 0x1d6c35d82571162 0x1144468d17107e 0x23e401e8aa50266)) (q (w 0x21ac2de8500808b 0x82420d8329064a 0xe8c189409391f2 0xa1414b8c2f0592) (w 0xd145b082c884af 0x57412b8b811e36 0x27e42cc80ca84af 0x17242e78569135a)))) (q (q (q (w 0x5740088f1b0e0a 0x9b4142814c84db 0x3844c38257057e 0x1bc09e80851162) (w 0x9ac08d877f1356 0x1d6c0498b07119e 0x25a40998d17107e 0x23e401e8aa5111a)) (q (w 0x1aec0758f84810b 0x184c042886a827b 0x11409e88b11f7e 0x2a9444681330126) (w 0x23e413080211272 0x8601e89b30d76 0x38dc6ae8f450731 0x1bc05a8125119e))) (q (q (w 0x4f4458861310d6 0x61444681330d76 0x2e6c458404591f2 0xd14109821f119e) (w 0x2a24192886b157e 0x82420d8329063e 0x1bc0c3408591f2 0x4646e680b51162)) (q (w 0x1aec0998085008a 0x1892022c185111a 0x20cc14686111b36 0x24e4042c12b0d92) (w 0xf44d486bb008a 0x212022c185111a 0x223401e89a90d76 0x9a2042c9b3030a))))) (q (q (q (q (w 0xecc1ee88b101d6 0x2e6441f8731008a 0x614446803d1352 0x1abc33e40938d76) (w 0x1b644588b6316c2 0x9a446780e101d6 0x2fbc2d28cd9024a 0x261c47c86c70126)) (q (w 0x20fc39880450766 0x26a45cc88330fba 0x265c0c2888d007a 0x111c20440458d76) (w 0x1141c287850abe 0x24e45cc88330fba 0x844cb8185010a 0x26cc35d803d1352))) (q (q (w 0x18fc47c840304ba 0x2aec4c34021935e 0x2d84443403d935a 0x260a022c6dd110a) (w 0xf446a80858b92 0x1c344d988d515e2 0x864d7802112a2 0xf6006801300f1)) (q (w 0x116c2ab81431789 0x2aec4a640798c0a 0x2bc404285af0127 0xe0c1508934827b) (w 0x180451b80d7053a 0x291c2568f4d019e 0x2aec32f80f70dfa 0x2d8401e86510036)))) (q (q (q (w 0x1e206bc13d0dba 0x1f045f78cdf0b0a 0x4f406b80190b92 0x2bc436e86c70036) (w 0x60c7484079807a 0x291c2ad85750762 0x260c36e865110f6 0x3c55d894d0cbe)) (q (w 0x260c61885c902be 0x1c440058af1007a 0x35e001827b0e16 0x21ec10b8dbd1661) (w 0x1afc4aa88d31122 0x23443f7888e81ef 0x29cc07b83a5051a 0x20fc41987a90efe))) (q (q (w 0x2aec19a86bf0d92 0x17242e9800f11c2 0x155c29c40f795e2 0x1b1c07b845b0fa2) (w 0x4b400340f795e2 0x1844154804704e2 0x1a64335830f0c2e 0x20cc539877f0d22)) (q (w 0x20fc3d48dd1051a 0x83a003c6bf0d92 0x23444a980070ca2 0x19144c583a5136e) (w 0x1dfc32f8abb0d8e 0x1b244198a73107e 0x174c00786bf11c2 0x3dc0b489830b92)))))) (q (q (q (q (q (w 0x7401e8af101ae 0x1c2c001827b00f2 0x24d2003c0210e22 0x214007401d9576) (w 0x2bc4003801d008f 0x1c2c001827b00f2 0x3a003c0210e22 0x7657880850126)) (q (w 0x20e424f8a8908e1 0x30c432881bb0dfa 0x3c32f8a5f003a 0x1b743638007010a) (w 0x1e4005803d15e2 0x1c44385800304f6 0x11402340078042 0x1e401e8af1000e))) (q (q (w 0x1c44385800304f6 0x66437e40078042 0x197c0498651195e 0x1c33782f7001e) (w 0xc13d8af100f2 0x84388870b007a 0x767a680ce800f 0x291c0dd84ad0c02)) (q (w 0x197c022887b0dfa 0x1b745b08c310902 0x21400a40478ca2 0x44578804700f3) (w 0xc13d80070012 0x11e010870b007a 0x20fc4198a730595 0x2bc455d8078810b)))) (q (q (q (w 0x9ec0038047129a 0x1e01087110006 0x81a023c5ad0291 0x1b943e881bf00ae) (w 0x16d47df8bb902b2 0x4401e88db08e6 0x2fcc1428c4880af 0x132c22a8bab128e)) (q (w 0x1d3435686e30bae 0x19bc06e85ad0e06 0x2ad203cc1e5137e 0x226c14182170246) (w 0xa6c65989470a82 0x13f428b89bf050a 0x19bc03c84571756 0x2dc41d98f9480f3))) (q (q (w 0x2e2a049c19b014a 0x24c0b48a950aaa 0x98c41f875b0e62 0x1abc3588d9d128e) (w 0x236c02b80dd0e06 0x19bc65789bf00f2 0x2654004803d0d8e 0x29cc02d849280f3)) (q (w 0x274c1318833010a 0xcdc0fe405b8d7a 0x329c40b82d30e32 0x226c0ee87ed18f2) (w 0x1dfc3988a730406 0x2164246883f1066 0x55c13b80151732 0x16c4a38a9b1772))))) (q (q (q (q (w 0x18d401f89810d7a 0x15c6ae80dd137e 0x2654237871111b6 0x306c71340578e16) (w 0x37644a38e4b1066 0x18d40cd80a50322 0x37467684470b5a 0x251c0428b9880b7)) (q (w 0x29444d854100ee 0x31e2042c6bd13a6 0x77439487ed103a 0x1dfc3988495160e) (w 0x9dc41f88590eb6 0xa0c10b84bd1732 0xfc4c08517010a 0x26fc02d86bd132a))) (q (q (w 0x2403c89c900ae 0x11bc38587110022 0x380a01fc021000e 0x20fc39882030c36) (w 0x2e644198a730fba 0x2a941d989bf0d7e 0xf42d68f99128e 0x1afc5cc88330c12)) (q (w 0x2ec414e8e2680af 0x1dbc4a3405b828e 0x2e6402b88db00b6 0x15e35f86090c6a) (w 0x22ec1d982470835 0x274c19a83711c06 0x16e39880a50336 0x107436a817d06f9)))) (q (q (q (w 0xe2c0da870317ba 0x20fc02d89470582 0x32bc31f8dd9137e 0x29402b89c90cde) (w 0x15e4ca803d0336 0x2c34399881b1239 0xf457782850532 0x357415781ce80b7)) (q (w 0x4ac54a83a901c2 0x1b8c2d2805b128e 0x1d3435686af0d62 0x1f744df866f0e06) (w 0x20fc419875b0efe 0x1b1c2aa863f0162 0xa9406d405b82d2 0x20f440187cb181a))) (q (q (w 0x2c42fe88351066 0x18fc4c089bf16ce 0x2ee472e848d00ea 0x272467688db1aba) (w 0x37402b899500b6 0x1c237803f0e22 0x97a02bc0210e16 0x20fc4a382190f52)) (q (w 0x226c6ec8a0f0a82 0x45202dc9c9014a 0x6ac08c80798b6a 0xa344e986bf1a02) (w 0x32ec1488499059a 0x20cc53980750efe 0x21641f87a90c7e 0xd9a049c1e506c1))))))))) (q (q (q (q (q (q (q (q (w 0x11cc2de86b107ae 0x21440d809311b6 0x1d6c3bf849904de 0x16c4e4803d107e) (w 0x2145b38b98810b 0x14a40e740859392 0x1e7c18d80938b92 0xf46ec881b0f0a)) (q (w 0x12f44df40cf89fa 0x39742cc80cb0862 0x3ac2e785c91176 0x464070879f18a6) (w 0x236c10b83a902f6 0x56c03c40d79392 0x20fc3ad80d703ca 0x1d40428947019e))) (q (q (w 0x1274585405b80b6 0x1d6434a817b093e 0xaac55f877d0cc6 0xa1414c8075042e) (w 0x15ac78d82771136 0x26fc657863f0f3e 0x19bc38186b1007a 0x2161428ab480f3)) (q (w 0x226c5d58283042e 0x1e408c814f0a62 0x26fc2e785b51cba 0xbdc27e85170e9a) (w 0x85c1a140798cde 0x26fa067c63f00ea 0x35ec05f88bb00c2 0x345c2a0882b107e)))) (q (q (q (w 0x46406780a51136 0x18fc27e89d31302 0x38447b40d78ed6 0x3e546da88bb0766) (w 0x1cc472e89bf00c2 0xcd42a0883f1aea 0x2604052889b1a2e 0x33a052c4fd13a6)) (q (w 0x1dac06b80a50246 0x19bc17b8079128e 0x15c4ca863f00b6 0x1c237870b0e22) (w 0xa72003c03f0042 0x1ac45b087030cde 0xfe035814f0ad6 0x20fa02bc6bf0f69))) (q (q (w 0x16e31d826300c2 0x35201bc0370339 0x283437d84a7079e 0x3ec436e891f12d6) (w 0x1d1c416406189fa 0x9dc56e8a0c80d7 0x18419f8ed11e0e 0x1ac4e285ff0d72)) (q (w 0x1b744c884fd1376 0x1c4ad8c970922 0x84388870b007a 0x86572894c800f) (w 0x82030c78b17dd 0x34e2010c0071c6a 0x846508ded0cb2 0x86003800304f6))))) (q (q (q (q (w 0x1ae2df8d21190d 0x844ca870d1299 0x14f46a2806a80f3 0x1b1c5f8800709fa) (w 0x33a2052c0790042 0x1364275846504fa 0x7c2067cbfd0bde 0x162c72e80d58c8a)) (q (w 0x1b1c5f880cf0afe 0x111c03c80070a96 0x3aec68b883d0f96 0x2724052827b036e) (w 0x1e52067c0210e1a 0x12e46c984311f22 0x162c75a8b790492 0x397435484f9091a))) (q (q (w 0x16942e185b90a3a 0x1f2c4df85fd019e 0x20f439887dd14e6 0x111c68b883f1066) (w 0x1c344e48ebb036e 0x9ec01086c717e2 0x1e4003854b014a 0x1452067c1690136)) (q (w 0x6e40e5800b1ece 0x9f4371856f1a62 0x92411e84eb0b5e 0x2fc45fe85f30bde) (w 0x84003854b0d8e 0x35c06a8aca81af 0x1e400386c717e2 0x20d206ac0cf0042)))) (q (q (q (w 0x257c1e38dd91246 0x3ad473d89550c66 0x2b2c2d789530a96 0x1e406a85c30b72) (w 0x1c01086c717e2 0x4dc4f940d7819e 0x2b2c06b83e5125e 0x3542e385c3118a)) (q (w 0x257c4aa84470d76 0x5a42a58485019e 0x9ec03c8021000e 0x1f7458240cf814a) (w 0x33540928751016a 0x29cc7378a7081ab 0x2d9c4df86c91066 0x844e480a504f6))) (q (q (w 0x1d406a40d78e1a 0x35c2e388db042a 0x272475d819b088e 0x33c01080070e1a) (w 0x36a06ac0a504f6 0xb440e8846b0936 0x1f7453980750f96 0x20d4419883d1006)) (q (w 0x35e2fe8633088e 0x18cc4a489530d92 0x2554441895f0d76 0x29413d80cf01aa) (w 0x10141a640a58042 0x205440787311156 0x38c446d40cf84ee 0x9ec03a80b5024a)))))) (q (q (q (q (q (w 0x152c29e82091136 0x162c27585ef0bea 0x2d9c71a8f1d1cba 0x1b1c5f880a50e1a) (w 0x246206ac021000e 0xfcc70140db8a7a 0x10c407086a70a26 0x195c42388e90c06)) (q (w 0x2a2c43a83210d2a 0x27ec01e85d904ee 0x26fc3e086e50cde 0x20fc398877f09ca) (w 0x2d9c36488351006 0x38d406a86c717e2 0x1c340108007014a 0x33546ae88da807b))) (q (q (w 0x1d6c01e849300ea 0x36c13d86c9107e 0x1c345b38e3501aa 0x1c3638bf1014a) (w 0x1c340108c070042 0x3562a58cfc807b 0x35413b8a8b10e9 0x1dfc3d6889b0926)) (q (w 0x162c5f6883f0eb6 0x39745b38c07137e 0x171c2e1827b11b6 0x3c7471a803d0b7e) (w 0x1b1c5f88007014a 0x188a01ec70d0042 0x356337865d1566 0x294363874d17e1)))) (q (q (q (w 0x36fc39a40f78042 0x248a02dc05b026e 0x16c49783e5078e 0x25242a58eb51cf6) (w 0x23142d288e712ae 0x254c2d78acb0b8e 0x1b2441987dd106a 0x2fc478e85c314d2)) (q (w 0x1aec03c80a50d8e 0x3dc2df827b12be 0x16e01e80070042 0x20da03ccc0d19ad) (w 0x23fc3fb851f0886 0x1f7402d8883024a 0x1b2441a88331006 0x29a42d78953091a))) (q (q (w 0x171c2e1827b118a 0x3c7407b85a50b7e 0x1b1c5f88007014a 0x257c35d89571292) (w 0x273201ec021007a 0x236a02dc2e301e6 0x184408c81231506 0x844e4889b128e)) (q (w 0x1d22052c007007a 0x3de3088acd0232 0x1aec4e289431732 0x16fc3358d85014a) (w 0x844ec40a5800e 0x4b670a89cc822b 0x1b2202dc16700b5 0x8243ae413d8d36))))) (q (q (q (q (w 0x16c08c8f6f112e 0x16fc29e8d2d0c9a 0x1c6888991007a 0x2b342e38bbe828f) (w 0x27144a18ba515fe 0x9ec6ec883f0f52 0x1c68886bf028e 0x13f40528706828f)) (q (w 0x34444c880070b7e 0x29601e81470082 0x5264e482a3128d 0x27140a6c2a31285) (w 0x10444b80a504f6 0x1aa052c03d028e 0x14f43268707099a 0x27320a3c5bf09fa))) (q (q (w 0x5041d6814b0212 0x38542a5838b04aa 0x271406b89ba8213 0x1afc6ec8a87022a) (w 0x42444b807504f6 0x294003803d028e 0x1aec05a41419322 0xe14016855f0412)) (q (w 0x225c03a81411496 0x2940a3827b0212 0xf420180071a22 0x2422016c9910042) (w 0xcd41e380eb1776 0x142c08a8943116e 0x225c4c885bf0a7a 0x16e003803d00b6)))) (q (q (q (w 0x10541ff84430fa9 0x235c5cf85230a3e 0x119c51685a5177e 0x1afc054803d0a96) (w 0x162c24689431396 0x2ba446b40a5800e 0x6a46ab83fd116e 0x1b1c44b839d1b8e)) (q (w 0x272c485803d000e 0x27ac4e641419286 0x29471584670afe 0xcd476681410a96) (w 0x1cc43ee81151286 0x376441f88330f52 0x264401e805b04f6 0x16e31f8007005a))) (q (q (w 0x284428780d303b1 0x14f432680db1a42 0x29648585bf09fa 0x4b205dc4d90175) (w 0x2ec382412d93d6 0x378a05dc2090bea 0x13e452c85130fb2 0x147c46b844309ee)) (q (w 0x2ec2d285c70a46 0x1764096848d0b16 0x1f2c54a80e11396 0x20f405a875b0fba) (w 0x1b24095883f1066 0x9ec08a86bb1286 0x10444b8075014a 0x1c054863f00b6))))))) (q (q (q (q (q (q (w 0x16e0168991007a 0x14f46968d050ea9 0x2ec0bb40a589fa 0x2ba05dc007016a) (w 0x45604f8a8309da 0x23fc0008cbd0fed 0xe0c08a88d68003 0x2ec3588119024a)) (q (w 0x9ec08488970e0a 0x1c01e858b014a 0x171c00088d68177 0x1f2c4e580bb0b4a) (w 0x20f43ad877f0fba 0x2a1c6ec883f1066 0x182435f863f00ea 0x225c24689eb06d6))) (q (q (w 0x162c052827b0212 0x264402d802d025a 0x6a000c007007a 0x336c3998a4d0726) (w 0x41c28a9b067e 0x242c4c8802d00b6 0x5402e4001807a 0x3272016c00f0032)) (q (w 0x1b8c016405b849e 0x42df8d450e0a 0x1abc07b40a5800e 0x16fc383866b0e0a) (w 0x355c45a40bb800e 0x2ec07bc9c91122 0x345c41f873100b6 0x16fc05280f3126a)))) (q (q (q (w 0x401e8021000e 0x171c46540a58c7e 0x111c7b58acd026e 0x262c49a86c9066a) (w 0x1afc31f80a504f6 0x191434b40a5800e 0x262a079c4e50cea 0x2e8c31f86c90176)) (q (w 0x4f205dc9350042 0x24d444484470c66 0x2e8c05d827b1316 0xf401080a50082) (w 0x2940a38006814b 0x4261278f7a8177 0x22444698a5910dd 0x3ad426e802c822b))) (q (q (w 0x24ea096c54b04aa 0x251c440893d01ae 0x4b436480a90042 0x9ec01e8001014a) (w 0x2ec003863f0d7e 0x5060f78890827b 0x6a456b83fd11a5 0x371c4e489c101ee)) (q (w 0x1c1c33581410d0a 0x1cc43d480210b72 0x1b244198a73107e 0xf40008d45025a) (w 0x3de003863f0d7e 0x234c0a0c4150351 0x2bfc4e489c11122 0x162c275809f1f6e))))) (q (q (q (q (w 0x1cc409e80f7005a 0x1b2441f88330f52 0xf40108d45025a 0x2ec13d80a50002) (w 0xb635f863f000e 0x16e466680e108c5 0x8a07bc4310afe 0x230c57c8a5911fe)) (q (w 0x3dc72d858b013e 0xd2424784d90936 0x1f7453987cb159e 0x20cc41e80d70eb6) (w 0x1aec5cc8447107e 0x24fc4a38881127a 0x29405480210bb2 0xb4020863f000e))) (q (q (w 0x8e05d827b007a 0x132456685c71f6d 0x224478c828d088e 0x1a2a07bc63f000e) (w 0x2d468a87070412 0x1aec03a857f0b72 0xa8c4e489011cbe 0x46a2863f0042)) (q (w 0x10407b812b000e 0x73420d413d807a 0x8241058329116a 0x1d420380b510de) (w 0xa8c4e488d30d76 0x4f42c584eb013e 0x351401180f70256 0x1c05280010042)))) (q (q (q (w 0xf401680410c7e 0x17d2011c0bb04f6 0x6a016c57f0b72 0x3e00c8015001e) (w 0x1d142c8401589ca 0x200c3ee86250e4a 0x195c09b80570e6e 0x232c13b88351066)) (q (w 0x26240588695131a 0x113c54484eb167a 0x3c13d8995126a 0x357c2d285bf0dca) (w 0x3c743a68a3513d6 0xf400080230cde 0x660108ba3000e 0x15e27586630d29))) (q (q (w 0x12ac2038ddd10cd 0x2cf434a88cb1112 0x113c2a98a8909d6 0x16fc372800f126a) (w 0x1d3451a89eb1abe 0x8c3378f1d0d8e 0x845d180070002 0x6601e80190082)) (q (w 0x107420d839d06b9 0x129c289850d0bd2 0x162c2758fa30d2a 0x1b94007844f1512) (w 0x28d44f585bf0d5e 0x2963378f1d0e9a 0x6205ac54b1a95 0x1c3638023014a)))))) (q (q (q (q (q (w 0x181a00cc001007a 0x1b9408088330232 0xc946ec8633088e 0x9ec4c583f11512) (w 0x39644188f15083a 0x841c582550c92 0x351400784eb06d6 0x1c01e80191c2a)) (q (w 0x4c02e40238002 0x12bc3fa40bb801a 0x13ac2df80fd0176 0x3de70a8d45001e) (w 0x258444480d71311 0x9ec4ca898b1bb2 0x6401086c701ee 0x8e0118001000e))) (q (q (w 0x16fc3fa80fd0175 0x1f745398f6881af 0x23c441981ed17de 0x35c13d898b1bb2) (w 0x351401183250c7e 0x1c000803d0032 0x35e33b87b68047 0x10c1e587331512)) (q (w 0x2ea021c3850266 0x12bc5f740bb802e 0x3c27580430176 0x234a07bce151a8a) (w 0x42444888b51bea 0x1c33586771476 0x16943db80bb007a 0x20cc3ee8a7301ee)))) (q (q (q (w 0x162c04f863f1bb2 0x8c0a3827b025a 0x351400784eb0086 0x6436380011c2a) (w 0x45207bc007007a 0xa1451d83830232 0x16943ad87dd14e6 0x19ac41f8833185e)) (q (w 0x37644798bef068a 0xc9454481ed0c7e 0x2ec07b830f0652 0x51c096809f04f6) (w 0x10c35f80230b16 0x351400784eb0d8e 0x1c01e80191c2a 0x1f7457740238002))) (q (q (w 0x1b240c988330532 0x2d9c13d8caf00ae 0x113c35686af0d62 0x28d431f85a50b7e) (w 0x3c011866f0e9a 0x1c00c8e151a8a 0x6000803d0042 0x3a003ceb5001d)) (q (w 0x3ad42f984e50afe 0x662a58255016a 0x157438b8b83001d 0x1a010c53d0486) (w 0x1e29e8b830366 0x1aa427c81fd19ad 0x1714007402393ba 0x43c048403d8e2e))))) (q (q (q (q (w 0x1ad4359805d0706 0x3adc05580a70d5a 0x4243398299061a 0x3a021c0bb1626) (w 0x6144cb405d8b86 0x348c64485328123 0x29e38287070d5e 0x2d6117801f1101)) (q (w 0x2ee126823710ad 0x3a07bc65f001d 0x29a07ecd451772 0x162403041018ba6) (w 0x297c77a800f0b92 0x1724007406195e2 0x246048888c825b 0x35431084eb001d))) (q (q (w 0x3c742df87c10d5a 0xbdc0f9800e81ab 0x85c44141338cde 0x2124007413d993e) (w 0x284a0a3c6af0dc6 0x104440414b850a 0x1140964157925e 0x3b32022c98315e2)) (q (w 0x1b8c0074159866a 0x57e2df8d450e0a 0x22ca0b3c041111d 0x254a0bec9bf00c2) (w 0x3c4056416782ce 0x8a056c24d0bee 0x3a011c075054a 0x16429d40f18b0a)))) (q (q (q (w 0x4c00d40599be6 0x6fa006c017001a 0x116c008c2070022 0x2a62009c24505b2) (w 0x1b8c4a0401795a6 0x61e0918e3a830b 0x34a09ec22f0279 0x34f445840d3820a)) (q (w 0x6461df83bd1366 0x8120ccc3bf1655 0x8cc0ad80a30ba2 0x3c0d786648147) (w 0xf84551887b1d22 0x54a0cdc00d046a 0x24aa0cec9831576 0x260c4c8804d094e))) (q (q (w 0xb9c05e404d941a 0x3da0d4c4fd01f2 0x2bc450689830b92 0x3dc002840081ef) (w 0xa4c1a582188357 0x9dc6b688e48367 0x1abc02c8f1a836f 0x56c6ae870518a6)) (q (w 0x6744eb4059800a 0x6fe38789db0377 0x1d40e5c6271379 0x6fe0df899283b3) (w 0x3dc0df80051389 0x1438785711392 0x1344ec41dd837e 0x1360df870f0ae2)))))))) (q (q (q (w 0x3e3a0f6c0f71329 0x574659817d1e9e 0x38408281b11ace 0x341467f8c170862) (w 0x13f4495853f168a 0x100c00681c303da 0x774026857102bb 0x6ca026c70f037e)) (q (w 0x13f429f8b451a0a 0x100c0d5417d800a 0x6da0d9c9bf0363 0x24ac5a2843101c2) (w 0x6cc0d8899510ca 0x6fc3878571009a 0x174c02c404d83ba 0x576373815c80b3))) (q (q (w 0x5740d8c6df1351 0x190c55c415d800a 0x5744c880050367 0x269a0aec04d0ae2) (w 0x2a2c43741c38b7e 0x1c38d862b049a 0xd344d4879b1b16 0x3840e18277036e)) (w 0x340c4958b450862 0x70e00683bf000a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121),(1,2072663),(2,2040039),(3,1085491219684565152),(6,163),(7,14631420108),(8,549711270762782792877912211591),(9,4665503920111790890126140102664348),(10,1085491219885859020),(11,4381527900320817239835088486850613),(12,8892344075504248692889),(13,9798992004),(14,596758432680200539921670242357),(15,100609676443681),(16,8892344071655957995679),(17,255944746921228377305309053524453427474697631396438041),(18,9150296712871999447073),(19,1365185175439756402694),(20,117658012811350),(22,1013430326977495200),(23,139103322161207),(24,596749062287482804495784673415),(27,41709335843585800812595685108294516869),(28,9187446939737511731252),(29,1008893188150665249),(30,68010305574074396729147551),(31,8892299023563042791558),(32,12953264180),(33,328070587734235031765384369085833458982965),(34,1139543211305615412),(35,15237447501880391680031),(38,7932640436982947258421),(39,67404403669591296861577303),(40,75263602232841537196310665),(41,711654513232584737),(42,139103053660317),(43,8892402623948134940845),(44,1121528812796305567),(45,8892344075503711821981),(46,123710025187532),(48,1139543211305615517),(49,16980582614),(50,54500599432166288004780937711412518930),(51,16711688345),(52,2213847999418753818629),(53,8486515702584238031054),(56,1261037034668236817),(59,65289927318514506325500039),(60,32522225015950171237614821947679927434710755065881),(61,6715317461001022382108),(66,6161667413320560484374),(67,1783485376896278532),(69,3726481021159518478361),(71,477897147109524877472645136517),(72,123159664394264),(73,5111721884663368300047313549844628),(75,3726481021159518445588),(76,101167350997015),(77,548888),(78,16778977439),(79,1013430876397641887),(81,7933032297433958424721),(82,74962293187205760112140470),(83,126458737131735),(84,1491011),(86,8302007725048556822614),(87,113260906021007),(88,1693471120588480616),(90,5608247083309310836769),(92,1121518367436087502),(93,1013398437380734992),(94,80273342496888),(95,8043753310768690602117),(98,8053940326),(100,136903559790678),(101,990910129817288852),(102,1477237857751449625),(103,888906238060421015856405250101),(104,1387177408666705956),(105,7969952822025635733657),(106,8892375605650248097954),(107,9150670554527729844399),(108,8892253987565024190600),(109,1040455223410860239),(110,14362001472),(111,1117012019029155960),(113,67405510375142237202956422),(116,983009019209995686307134906386),(120,1139532216055480524),(121,9150670554529072275632),(122,1333121018596024345),(123,139104395952343),(125,869295894025183377),(126,132506252312735),(127,117107988783156),(128,126458334470303),(129,4058747622509366665298),(131,136896043286552),(132,8301904124666082246813),(133,117108257234996),(134,1860043277261791287),(136,14228062310),(137,117107988668468),(138,84633293586950262295937046),(139,139103321989303),(141,14647012049144898576388),(142,37782510923150869070585881),(147,37780887443024900887068680),(150,122609976590540),(151,8302030245798761136152),(153,1085495069049020620),(154,8855450586257518993553),(157,58337460022472785783922838),(158,67405547408241969445740569),(159,138555177050236),(160,68627683591982260999249256668574507033),(162,1085489568940482612),(163,9261305980225672896716),(164,9298194941127789568025),(165,130857386434599),(166,1080963973039972377),(168,67405473472649639308132485),(169,1117015317564457080),(170,554662427527168857867843207264),(171,819690320177823768),(172,1387177408398270509),(174,626472923443480512578626002997),(175,132506252402892),(176,8117535783463834329221),(177,136901479686196),(179,54979876782104),(181,3726490030008443346969),(182,9187564039927376830671),(183,15237479035876023722009),(184,36557989103176568615828316027817656455),(185,136903560691895),(186,1032479775533247791200620224529),(190,75263749806794126671413301),(191,6247460058698343071240947056943124),(192,623993717859756210052324884622),(194,9261238419633789845652),(195,10330424396301230874632),(196,1121518367436087446),(198,3726512548007251181576),(200,554662125221656728397125492789),(201,8338874177855457427618),(202,569517707998579912017085382804),(203,8301994201055870820505),(204,864776898751209525),(205,76473450389648856732377238),(206,9335169526510202298488),(211,12101532540045589946385),(212,571993588077164179517206462584),(213,76473745560084131064545333),(214,5030594722125334740207542342983688),(216,1139537160098857056),(217,1121528264047386837),(218,1071962826468540569),(219,3800484180133954363412),(221,1139547059596730488),(222,959370087005102132),(223,1117010913141727297),(224,614082641537667584993763958904),(225,41377109974278591504094882580226646069),(228,703187724824897537175839735820),(229,74957828327447813907750920),(230,106115556941876),(231,623989487689483388551901184148),(232,12101532542244747419653),(234,9187564022331298021428),(235,3726481021159048658964),(236,9150125528252906971161),(239,554644893970209336533990154265),(240,1085494518822469696),(241,122112945239820544887889958),(243,136902151184436),(245,481941791756042293),(248,1135039612819611855),(252,72844901899241662652326041),(253,886432170263504820698646110247),(255,8892330548759025148061),(262,31435871794160492161179668),(269,4462664967283387007182228157538357),(270,136903694753844),(274,35893517131675587753128270117267865720),(275,69823804902881143901438114),(276,18135842811234582790307848),(280,41875773306696886586758644368300802201),(284,76171476761270781768802333),(301,5132046383320849539346109746790562),(306,1121514519011123350),(307,9150125549144097873973),(318,117112150016204),(320,11544076420),(321,53332085735449),(330,732949363142068962167430905862),(334,126455515504774),(335,126456052375686),(337,56630687752217),(338,12101532540046865457160),(342,15975348772433643823140),(343,7969952822025702842516),(345,16711843942),(346,108510427488870803932897333),(348,139104932773974),(349,32038895686789422668677150),(352,8892375605648100352162),(356,102266259734690),(366,131951059804241),(368,463918594066366495),(372,1139547607204642868),(379,15973703895),(380,35062649253004379685158920),(381,6247440241682858900109815296753684),(382,6287809439765410196378456122703894),(385,32038969437731422795522052),(389,72846082535910471099473972),(392,1540287703248429078),(393,1783483730447704081),(397,959372835784204340),(401,463926290647785494),(407,3837359664329499262984),(408,1612349146651205687),(415,12282388532),(416,1121520016569065524),(421,702645114753835061),(422,1387141674136010772),(426,136903426236569),(428,19647073881740212246355976),(430,103916265185332),(431,8117540287062052216884),(433,846777896961998900),(434,828760198978109492),(443,7181353014),(450,106115288719412),(451,101717107744820),(452,136901614297140),(457,846777896961876020),(458,136901614051380),(462,1116994424628510773),(467,1130522268021588116),(471,596753596976872535763031662740),(490,9335137989765186732189),(492,1013430877136027808),(493,131949516300375),(498,66498890031611783951884340),(499,118209849516179),(500,139104395993295),(501,463926290983346229),(502,5111711971772292256281481385705525),(529,188022797295683),(530,423386195876323335),(540,99143871166988697640960004),(542,13691822212),(550,8296352310013454361379438493581316),(552,309517050082244038691221921817),(559,76171514082661373303554078),(560,3837283093786831036438),(570,9150553418602596302968),(571,37780887443024900887027720),(572,1139516820878950452),(573,15053020595190753755202),(579,8892199938872273272884),(585,138546787024920),(604,108210962388052657274740804),(605,16980517039),(608,2535556246633138567323417024053256),(615,1085491219751624864),(616,963870386418819095),(625,14942295089804420415504),(637,1013428127953821748),(641,136904298946775),(643,9187451432339941802008),(656,1477288986585784345),(659,1085473625686139025),(661,1121520016703365172),(663,1121502422369714326),(688,126035128804232467466305562),(692,1004404982089474194),(693,869295345343078550),(701,262463237744594294381683556356),(704,1391660117304483860),(705,117108525670452),(714,136904298405940),(734,1085485719240327327),(741,986407080079646870),(765,1477237858892300305),(767,1884387),(770,126458535805143),(777,1085473625686122641),(779,13208364209916567142455),(780,139103657705574),(782,139102919524565),(783,257522661221262924919569956886),(786,15237433991081509568534),(787,3726535066004113006600),(808,1139543209829441698),(812,15906414724),(818,932333094467485846),(819,69521204589670399349014662),(820,31435797993673398440861716),(822,201218077605934),(824,1139534415280119996),(833,31133049881308641494245398),(836,1085495616254386338),(841,1085498367650930864),(847,828757449729155124),(848,126035128849273411609174061),(849,101167351906356),(873,1121523865061089433),(874,869295894964707481),(880,986407079945412756),(889,3468379734762796081177),(890,9187437920985398296600),(891,3800484181234002878517),(906,9335174021313602265141),(907,8302021240249243664543),(909,3481897),(911,1787965337157812228),(913,32038895664264827462058000),(915,1823994134176776196),(916,1842008532686258180),(917,1126024165750956215),(918,8744747601617900642452),(919,3514653),(920,3547445),(921,869298643609600052),(924,64382089098034530724585524),(925,26296534901074886576562205),(926,1040432131183337622),(927,3514641),(928,16980386011),(929,14352044320389790793794),(933,1085491220020060320),(934,16175128798),(940,3514649),(941,3547417),(945,84930433299070833855250452),(947,3547421),(956,31434469665966105446055953),(957,2433305),(959,3547433),(961,1783483730447679532),(963,1135023664799686749),(966,881479806750249125659288428580),(967,906280311455140562511805857838),(972,1121523865060843572),(975,106115154231348),(976,287231407963658335234835030038),(977,3800484190579449061429),(978,1400676115739500597),(979,170976205807638),(980,3547447),(981,1333122666856620037),(982,1261055728781877273),(983,8892344075504449691793),(992,137455128600798),(996,3481929),(997,3514697),(999,999900284628230297),(1003,3800484190579650388021),(1006,3383639),(1009,3514711),(1015,11437229051169768464409),(1016,972894631594459268),(1018,1085491219684229282),(1021,3514721),(1024,3062953366294790068313803915993096),(1025,3416421),(1027,3481957),(1028,262474118076966323544475885574),(1032,12101532542246559785030),(1048,72846267003353408694837410),(1053,1130524467044843668),(1058,118761551192116),(1062,107605761626497342771732500),(1063,1035950523533221990),(1064,1612420065151197271),(1066,828760199582089268),(1069,76473450434697501013721236),(1085,1139543210634780829),(1087,72846303896839357023404192),(1090,16980222140),(1103,1139543212514091221),(1109,15385052987364913676341),(1123,8892344075504718176401),(1134,37056632180424777868648959363538632844),(1135,2150158270771006118239077379776518),(1138,1603338098971279413),(1142,1121514519009992725),(1145,10201726985),(1149,7932964725840985636894),(1153,9334903782793958146100),(1154,1013428127954034847),(1158,8892344075503711543453),(1163,138555176222816),(1165,1117012568181407864),(1168,1121498024322269208),(1169,1032508491654038717615017787445),(1170,1121528263711580313),(1172,9187446939188426367007),(1173,1121517267924459716),(1174,136905305366552),(1176,31133566534276586880155679),(1184,8043753310768959438996),(1189,11437373174605322534943),(1203,16980345005),(1207,9335133486168378351764),(1210,1540287703248216083),(1211,124825501864207505133060100),(1213,9187491980683064377497),(1215,1116972980930379896),(1217,2072798),(1223,136904768757973),(1231,3456759802611396243640586916833859183545827332),(1249,31133566412667302313074696),(1256,16175055055),(1258,8892299034009074376734),(1262,1540287703718486098),(1264,136903627317300),(1265,28412966809682178847457300),(1266,28412966809682178847457288),(1267,3579060201952221798408),(1270,972895731106570438),(1271,1544791852162007048),(1272,9187437916044307701812),(1274,3383607),(1275,8892199939422029078685),(1277,15973728467),(1278,1139543211641249844),(1281,139102516387892),(1282,1540282755446104086),(1283,1130524467246309524),(1284,9335115471769868869780),(1286,16980476124),(1290,9187469458837173674137),(1294,16980345020),(1296,9150310206077084893214),(1298,31433842359554766616559624),(1299,76473450380641657678979229),(1301,8302034750498168823961),(1305,8486204919017993150497),(1306,16779190503),(1307,16980517095),(1308,31433842359558615108583432),(1313,1085489568000868404),(1316,9335137990867785367604),(1318,959370087072161844),(1319,869295894964723865),(1321,16980386007),(1322,107605761608481291773313029),(1323,139102986444957),(1324,1261024939771871249),(1326,3416373),(1328,3468379737510031597590),(1330,6420241645857945133108),(1331,136904768495668),(1335,621515421257923492424391000279),(1336,1612349146651205719),(1337,3383655),(1338,136903694671924),(1341,1013428677374107801),(1342,1013430327178428571),(1344,55617340012301285031919703),(1348,1085473625552068770),(1349,1333122668668682257),(1357,106115154108468),(1358,1013430326977044532),(1359,11363716799950899028004),(1362,72846267003353408627556505),(1367,1603336999258325045),(1368,7121271929760917979152),(1370,3726481014562448678934),(1372,136904768676053),(1373,139104395894989),(1376,136903694426164),(1379,1607802660835196936),(1381,8302030245798761463872),(1383,1477237308465381401),(1385,819742003801809029),(1387,120410818732189),(1388,103372308125947652242915350),(1389,2924873),(1391,1085491219684073617),(1392,16643981417),(1393,31435023104301719850500104),(1394,16980385985),(1395,31433842368565814363340808),(1397,954848893110493205),(1398,864776896871931929),(1399,6937173413731375961323562964074583),(1400,139104395911375),(1402,2072814),(1403,136905305669848),(1406,1265563178176503830),(1407,1396172513025105942),(1409,153933775577110),(1412,1333121018595950600),(1414,1333121018595950617),(1415,76472675112910429073121300),(1416,1126024165952250003),(1417,959367336615452819),(1419,1612345298226176038),(1420,1121523864859771033),(1421,3800484190578844942344),(1424,11437274089915827929119),(1426,124258908332187),(1433,1540287703248683030),(1437,3837386685926659776537),(1442,1121517267924459668),(1443,1333122667527847961),(1446,124825649627337670324174870),(1448,136904298913976),(1449,136904298897592),(1451,963857191877664901),(1456,16779190447),(1457,869298643609600157),(1458,16779059359),(1462,15237479035876493942822),(1468,886396201694835028218805321794),(1470,11363757332347545362452),(1471,8892344075504450134176),(1475,1071983720074371111),(1481,1040432681274720431),(1490,131955757473863),(1491,1117016417209884792),(1493,130857387475110),(1500,1794207),(1504,13208364209916567281702),(1507,1135012671898640540),(1516,11437373174605322436639),(1518,128108608250023),(1521,16711950551),(1527,132506050724002),(1532,1035951066040426535),(1534,1085491220020134095),(1536,1612345298226176055),(1542,1603345245797105669),(1544,138554572800097),(1547,136903627808952),(1548,262474420603587145679784525828),(1554,869295345208860817),(1556,257515709196756299360782983176),(1560,16980304031),(1563,1135007168165584950),(1564,1135030266232430748),(1565,108313439338637),(1567,725166955476254736),(1573,1139547059462307960),(1578,138552692973633),(1579,72846082639509205313364113),(1584,9150233644883486449693),(1588,1013430876934693072),(1589,864777999537676313),(1590,869298093987979421),(1593,72845455265533977341075596),(1598,1080948026832748574),(1607,14966907031),(1613,136903493345433),(1614,8892344075503711551645),(1620,9335137974922450845856),(1623,1085494516742758562),(1626,1391668916484759605),(1628,1139543209829400738),(1642,10330568530181138620424),(1648,139102516682909),(1649,8265145769249180598430),(1654,463924093771833369),(1658,1855540226450571272),(1661,977398225181523992),(1665,9187478468785342161058),(1666,990910679573217413),(1668,138000991567895),(1674,16175055023),(1677,106115221553185),(1682,8892344075504718160017),(1683,1013430877135978650),(1684,1712335),(1686,123709488275606),(1690,1139540462862344349),(1691,118211795476633),(1696,136903760986136),(1698,16175079631),(1699,14647106643980540108804),(1700,136905305563160),(1703,1121520016568869021),(1708,1139548158973976733),(1710,16174932127),(1711,15973752991),(1715,864792845495762997),(1719,131957301747884),(1720,262463237744553761983627837444),(1722,972895731106570390),(1725,1040450275608510671),(1726,13208945174268498165830),(1727,1333121018596032520),(1736,232759023736076107084845989908),(1739,1013430876933709905),(1741,909407),(1756,1261043631469527057),(1758,954848886466486293),(1761,119687567288493311217205314),(1768,1396172513494884405),(1776,31435797822529465640943624),(1783,262474420603564631530274086916),(1788,1860043276791988246),(1789,69519949954306081099792409),(1792,30528586971505176942649375),(1793,1387164214594281522),(1795,1400675013476409397),(1799,487301963811353673864000347708434151735300),(1800,10920940921527000735752),(1802,1843419),(1803,15089828501747556081668),(1806,31435023104301719850500113),(1808,31435023104301719850483720),(1809,257522661627167870579594543126),(1811,869295344537772182),(1815,1085491220019667089),(1816,132506655137951),(1824,49183545467200384353816668648668971012),(1843,13134604257418516668452),(1844,14905446628856040955950),(1845,9335137989766461898914),(1851,58337386136381010359820311),(1852,486445391383289909),(1854,684615317376630808),(1855,1818843),(1856,1116971880478351369),(1860,1013423726283374737),(1867,66498779337617298539855896),(1868,9150598493085333971064),(1869,1117015316825890936),(1870,9150233644883486449689),(1872,5030587289350263676379811615522936),(1874,14499438108649850052614),(1875,1117016417612955768),(1877,72846340790330252751814813),(1881,35062058741003645136085011),(1882,8892344072205713907872),(1883,8523413693229088104591),(1886,9187491980683265704089),(1887,28412966742131483441569812),(1888,139104395845791),(1889,9335178518313542369437),(1890,18135842811238431282331656),(1894,1387177408264028205),(1896,2072783),(1901,15100797039),(1903,9335174030108284944436),(1904,136903627563161),(1909,1139537714083274914),(1910,136347495342117),(1911,2398315440155648008200),(1914,1139543209560785053),(1915,287234733911821994499751952420),(1924,139101912424544),(1931,16108011625),(1933,138000991568022),(1934,132506655138011),(1941,614086269680406192556596240504),(1947,29319661214925547374821384),(1951,136903694753975),(1952,1121520016569147575),(1954,510087820219872651512143593616),(1956,10330613578273650843665),(1962,66498779238544706290983045),(1966,1130530512345358486),(1967,9335169515514951745656),(1971,14027366532),(1973,463918594066366486),(1974,1121514519011033236),(1980,15385471823781741166645),(1990,15385435794984722268213),(1994,1387164214594297909),(2002,11363757328497979400217),(2011,711652309847171095),(2015,8892299023561633554589),(2020,131954281414705),(2025,9150598491986426708088),(2027,72845898136035275568423069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733713 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140c00784eb18d1 0x261c0b6c54302da 0x6dc4d341c38386 0x10c41df81dd9352) (w 0x24ac68180050b7e 0x245c0068b4501c2 0x16fc537870483db 0x7b44c841ef9c2a)) (q (w 0x15c40ae89170386 0x13b4007415d809a 0x140f741c389ce 0x5b44c841ed8a86) (w 0x1342b8817d130e 0x140ee415d82ba 0x2d1407084310322 0x5740f689871256))) (q (q (w 0x1f020aec04d0ae2 0x31a403584eb028e 0x15c42df89d717fa 0x51e4c9853d09fa) (w 0x136026815d1362 0x8dc3a5890d001d 0x264c124800682bb 0x64610d850e82db)) (q (w 0x13ac0078f1d0c09 0x96a0eecc6917fa 0xf8437d86b1071a 0x5f44c841ef801a) (w 0x3dc4ad857114ae 0x2b1a0f9c04d0ae2 0x254c0fec8e500ea 0x2d1409e843101c2)))) (q (q (q (w 0x25544a68d031256 0x4f600680050ae2 0x24ec46885df1851 0x106c1998209012e) (w 0x19dc37f8b630d72 0x3d9c7df86890d2a 0x2ae403a862b0cb2 0x24ac21880050bfe)) (q (w 0x3840be8d051e7e 0x14fc2b88d03168a 0x140d9800d09fa 0x3cfc294837c8367) (w 0xf745f78b610d62 0x141c6883116c6 0x2752101c00d0f0e 0x1e1c10189351252))) (q (q (w 0x111422588de8407 0x6cc1018990840b 0x834447413d827a 0x3cfc36688810c56) (w 0x14fc5a2843101c2 0x224444188891256 0x1342b881f3027a 0x5540be413d800a)) (q (w 0x15c409e89870a7e 0x3ac1998096827b 0x22e435c89bd0446 0x3bac52b86dd0bfe) (w 0x25744d8857109fa 0x3409e8899009a 0x5c20d9c13d1326 0x3411a84ef011a))))) (q (q (q (q (w 0xf342b481da82e3 0x2c1258f550112 0x1bbc762400b821e 0x17c06c8e808113) (w 0x198c0b0801c80bf 0x1b8c33a891b012a 0x2fbc1ee87050e0e 0x1c6c720401d801a)) (q (w 0x2b8c3ab8049040a 0x9dc03a8b03156a 0x20ea04ac0e501da 0x390451a87771ef2) (w 0x43e13b897d138e 0x8147338adb0199 0x1bbc04a8121021e 0x38407680e50dd6))) (q (q (w 0x26f413b84510112 0x15e4361897d139e 0x15c44c980750ae6 0x25747df88d9042e) (w 0x342be88b9009a 0x30c025807c8113 0xca400580d9011a 0x136427088730496)) (q (w 0x3efc00e81530112 0x22644eb804d12ba 0x276c4c9857d1172 0x4f42b889b10366) (w 0x32bc349400b801a 0x18dc4e3866f0266 0x25744eb800b0c56 0x2e006804d027a)))) (q (q (q (w 0x1c4c9401d828e 0x2c0f6801c8097 0x19a44a2400b8ae2 0x271c03b85fd0c62) (w 0x3e40d480bd0862 0x3a5c682850d01c2 0x145c4c984fd19f6 0x257400581690ae2)) (q (w 0x257a00ec9bd009a 0x15c4453857d0356 0x74033804d12a2 0x28544a6407d8016) (w 0x74033857100fa 0x740f6804d0016 0x161c007400b8ae2 0xdc21e401d8b32))) (q (q (w 0xf8469a80cb1ab2 0x3a01bc87b0b36 0x66a026c0a30b96 0x8d4654839d02b6) (w 0x6744c9407d801a 0x2567768fa48113 0x1d4c52e808913b6 0x3ac111807502f6)) (q (w 0x226445c89b113ae 0x1c3c04489da8147 0x26f410b8b0e817b 0xdc2cd88d901c2) (w 0x275c4d8889900fa 0x213201bc95d0146 0x9dc31e8ec50dda 0x1d4c52e8803137a)))))) (q (q (q (q (q (w 0x236410b807502f6 0x22644eb80a31f7e 0x274203ec00d1362 0x12423540cb8b9e) (w 0x1c8c3c184e10e3e 0x3d46bf8b0d0d42 0x297438d87c901a2 0x9dc03a87530eae)) (q (w 0x7a42f140498c7a 0x1df439f87fb016e 0x81205bc4e11afe 0x11ac2f184330b52) (w 0x1f243fd8e41034e 0x3443cd879d0e36 0x1d427080b70626 0x18f413b80e5042e))) (q (q (w 0x3b408d812108a2 0x2d847ae8644816f 0xca43098b631d56 0x2c0c08c80b710e6) (w 0x26f422889450092 0x85c03e80ed01ca 0xdc4ed8fbf11b2 0x275c4be89cf0016)) (q (w 0x257444c89b10146 0x26c405e8993001a 0x34164403793ae 0x28e006873280fb) (w 0x2fba06cc00d16c5 0x3424340f9801a 0x46e0068902821f 0x1ce2090c00d10b5)))) (q (q (q (w 0x345444133801a 0x51e0068cae827b 0x89a0adc00d1951 0x340ff4161801a) (w 0x69e0068a488337 0x3aaa0d4c00d14c9 0x341ea41ab801a 0x76e0068ef48367)) (q (w 0x39aa0f4c00d0ca1 0x3476141ed801a 0x7fe0068a2683e7 0xba2101c00d1971) (w 0x341604205801a 0x3ee00680fa841b 0x340a107c00d0d11 0x340c94219801a))) (q (q (w 0x86e00689f68327 0x21fa113c00d075d 0x343fa4233801a 0x91600685bc846f) (w 0xc2a0eac00d03a9 0x340cb424b801a 0x4ee006813a832f 0x2a9212bc00d07c9)) (q (w 0x34418425b801a 0x97e0068fbe84bb 0x892030c00d00c1 0x340844225801a) (w 0x7e600681f88213 0x11206ac00d01a9 0x162c0af400d801a 0x14f44eb804583ba))))) (q (q (q (q (w 0x8e201bc0371326 0x271c4eb88b9033a 0x6764c9894502bf 0x15ea044c08913ad) (w 0x1cb2040c0830102 0x31c34a818f0956 0x2c22041c25109de 0x1072040c0730102)) (q (w 0x20443982510106 0x71403f81a10346 0x1c6c4be89cf0392 0x3e543ce872f0f36) (w 0x73a03fc211078e 0x2364007807f01c2 0x51c69b8d7b05ee 0x13f467d89bd0cde))) (q (q (w 0xdc0b4800b0a2e 0x276c4d889d71172 0x25140ce80891326 0x1dc01f407f92ba) (w 0x275c0b4851719f6 0x257403f8993006e 0xfc12a804a807f 0xfe4eb803712ba)) (q (w 0x276a025c15f1325 0x6fc01f40778e1e 0x53c696807f9362 0x12c4a28993006e) (w 0x26f46f089448097 0x18ac51580730632 0x2b7c06a89fb10e6 0x1fc025866f0b7e)))) (q (q (q (w 0x22e401b803f077a 0x37c01b403f93ae 0x11d404780f88097 0x34c0ca81530286) (w 0x97c123810509fa 0xdc4ae804b1326 0x26c44eb80bd007e 0x12c0b689d68097)) (q (w 0x246a025c037007e 0x19bc6bd80d305ee 0xfc02584fd0a82 0xde4c989d7006e) (w 0xfe09187a70fdd 0x12e01b853f1321 0x40203fc00515ed 0x1fc01b4081800a))) (q (q (w 0xd5449a404b8096 0x1fbc08c845e80ff 0xcd414683230f4a 0x144a389c9137e) (w 0x22649488ca8107 0x22e519808b1169 0x5ac17c88ed012d 0x9dc146833500ea)) (q (w 0x37bc38d8b0c811f 0x25c21a82cf0eae 0x7f47628a3902f6 0x62204bc07504ee) (w 0x93c0be85e7002e 0x14fc27e8021000e 0x144018804c802f 0x231447d88610cce))))))) (q (q (q (q (q (q (w 0x82410b822d15da 0xdac29f84fd000a 0x2bc455d800e8043 0x24f422888d28063) (w 0xfa026c9c1136a 0xa3404788d1042e 0x2b4c132403f866a 0x181427e87f11282)) (q (w 0x25a028c0050a7e 0x24ec461808f842e 0x1b0c026803f06ee 0x2a400285170106) (w 0x220465a82fa807f 0x38401f8891111e 0x3cfc315803100a2 0x305c55c86050102))) (q (q (w 0xdc02580050a7e 0x1c14442812c807f 0x13657886dd03d2 0x1abc37180130a75) (w 0x3574040809d057e 0x1412f82450ba6 0x2622009c1190112 0x24d2009c0130646)) (q (w 0x23c465405180b2 0x20e31b89611312 0x85c43380b71605 0x2624465804901f6) (w 0x3b46de80e512c2 0x14449a838d0106 0xacc4ca801306ee 0xfc444804d0a2e)))) (q (q (q (w 0x2e01b804b0016 0x24e44d481df134d 0x14fc0408f3f002e 0x16fc0534013800a) (w 0x4c4c340178a86 0xdc0058be3111a 0x8404b400b8096 0x1ac4a0895101c2)) (q (w 0x305c3028d670196 0x254c4a684fd0a7e 0x25244aa89570c6e 0xdc002800b1106) (w 0x189c45a400b8096 0x24e2009c9b50362 0x2502010cd6716a6 0x260404b403f9aea))) (q (q (w 0x12638789bf1392 0x269c4d48969012d 0x250401d80e10092 0x164065837700d6) (w 0x18ac6b3803106d6 0x14fc55c8c170c0a 0x100c002851709fa 0x1b1409187a08093)) (q (w 0x24d44658055115a 0x3dc5788c311312 0x12c00580490096 0x20c4c5404d806e) (w 0x164030837715d6 0x1428b804d06d6 0xdc025800b0092 0x12c005804918aa))))) (q (q (q (q (w 0x5c4c3404d806e 0x2c0028049009a 0x223200bc0370096 0x226c03580498e1e) (w 0x14fc30280310196 0x5c444800509fa 0x2e02580370016 0xfa00bc7a51641)) (q (w 0x1c5a981830316 0xfe27e85470a06 0x27b421884410ded 0x151c08282af1eda) (w 0x254c002895509fa 0x1367708067125e 0x1340cc8cb5069d 0x257c3628277066a))) (q (q (w 0x19c4aa8953125e 0x2722026cee1000a 0x5c4df40518e1e 0x5e387828d11b6) (w 0xc40268051186e 0x151c3028d371dc2 0x19c4a6404d800a 0x1ae02682b280c3)) (q (w 0x19ac4c482b50661 0x5a040c6dd15ea 0x18400280810202 0x1fc0358547009a) (w 0x381c6e84017809a 0x254449c83f9077e 0x233c48b89a9134e 0x19c69b8031007e)))) (q (q (q (w 0x3b842a380050c0a 0xfe002898b0063 0x1360188a53130d 0x1fa035c0311311) (w 0x245c1df806b07d6 0xc44a6803f009a 0x12c0058067002e 0x1dec720400b806e)) (q (w 0x5e03a842502f2 0xc63a886a91bf1 0xde23e84e51e55 0x1d4093803102ed) (w 0x226400589a301d6 0x268c15188988063 0x176c230403f8016 0x111c111863713c6))) (q (q (w 0x2264075800b1346 0x3f4c275809e8097 0x5c474e404d9aba 0x2fc2d2897f13ca) (w 0x2c4c00e819b00be 0x26c42aa804b1172 0x25145dc891b009a 0x271c2238d5d007e)) (q (w 0x2c4ae89d71346 0x2bf40bb403f9132 0x1d44a080e103ae 0x1c0c4de85a50d5e) (w 0x3574337874d1772 0x275c4d185d90aaa 0x12e01f88990016 0xe74093821b1171)))))) (q (q (q (q (q (w 0x251419a89d700ea 0x268c00189db1132 0x25444c404d8016 0x2c4d1800313b6) (w 0x3d1202fc75314ba 0x4f411380370382 0x2c021858f0652 0x3ac02f81768087)) (q (w 0x13403a80431172 0xfc02589b11442 0x22640f2895d13ae 0x25c4de403f9326) (w 0x7fc45c80eb0446 0x25744eb89cf12fa 0x12e4e386371132 0x1f743e48dc30045))) (q (q (w 0x1d443ab871f14ba 0x5ec13a84df0ea6 0xf1c1118ec51c42 0x1b0c31b8075088e) (w 0x13841168e20809b 0x25fc0b8887300bf 0x2ee400e80bf1236 0x13445c8b131aba)) (q (w 0x15544eb89cf12fa 0x2c4d184470bb2 0x1ae31b889900ea 0x89c20d86450355) (w 0x22e411a8d5d003a 0x226403580e101d6 0x12c4ed89c713ae 0x4ac4a2811f0252)))) (q (q (q (w 0x25744d18899007e 0x3bb4762404b8016 0x3ac1e3822300d7 0x2c4d1800313b6) (w 0x3ada040c89900ea 0xa6439e830d0d6a 0x8d420d80d90ce6 0x6bc3328f448107)) (q (w 0x20c11a8329027a 0x275c02580811172 0xfc09589450232 0x257400589a31132) (w 0x9c45398e0e8097 0x3b143a886a704ea 0x1d410f807108ee 0x2061e380eb0c6e))) (q (q (w 0x21cc7448fd31c5d 0x273c4be88b90102 0x2b944ed89d71132 0x2c4d189c7088e) (w 0x171c02d8ea08107 0x275c041858f006e 0x87c3b18070806f 0x17d4439819f0ae2)) (q (w 0x13942e28e890cca 0x16e44c80eb13ae 0x3ac439821f00d5 0x138a035c3c71132) (w 0x7443b9846d0886 0x1f247208295086a 0x18f47d2879b0e36 0x3a6424689bd04ee))))) (q (q (q (q (w 0x3f4c03580b3118e 0x10c45c83c700b6 0x276c03a80370c12 0x12c4d88a2115ca) (w 0x4640f289d712fa 0x4ac4a2811f0252 0x2c4d18899007e 0x72201bc99312ba)) (q (w 0x1bc73380e9010e 0x1a440387590e5e 0xf1c3cd879d1d8a 0x88c75980eb1f4a) (w 0x271a01fc6c504ee 0xdc46c889919da 0x502021c00b1346 0x2144de404b93ea))) (q (q (w 0x279c220866f1756 0x4944eb804300ea 0xdc46c8899042e 0x264a021c00b1346) (w 0x251415189c7014a 0x275c44c800b1346 0x16e4ae80431362 0x1d2c08480d71235)) (q (w 0x264c2c789d71c2a 0x271c01888b9049e 0x23640928ae513b6 0x226400589a3006e) (w 0xc602189b112ba 0x21cc0b7875114b1 0x271c31b80310652 0x2364092895d13ae)))) (q (q (q (w 0x226400589a3006e 0xf1c77682288063 0xdc46c812501d6 0x2b944ed800b1346) (w 0x1d44ae80431362 0x3b3440440379132 0x281458480f50892 0x1f7438d80d10a46)) (q (w 0x1d4c3a8875714ba 0x582035c27700ea 0xf7414c8383191e 0x42435686b10dca) (w 0x19bc381874d0836 0x93c02d803113ae 0x26c44ae80371172 0x275c01881470086))) (q (q (w 0x76c50e403192ba 0xc4ed40378b36 0x1c3c021c00b1346 0x57202dc0311362) (w 0x264c037c58f15ae 0x3f2038c05b13ae 0xc441a84083921a 0x1d4c3a88a5d0fba)) (q (w 0x72c45c408582ee 0x21e44c80750062 0x2262044c5a500e2 0x26f2047c03103b2) (w 0x349443983191afe 0x23c45c89930b1e 0x23643d687570e36 0x268c2d280750112)))))))) (q (q (q (q (q (q (q (w 0x16c44c800b13ae 0x171c03840898062 0x26f202dc08700b6 0x1bcc4f2844700d6) (w 0x236401281250f5a 0xc44d189cf00b6 0x22402188990016 0x187a012c89900ea)) (q (w 0x96a018c335051a 0x1e944de404383d2 0x271c021894515fe 0x944ed89d7146e) (w 0xc44a2404392ba 0x1ae2d2874c80b7 0x10ec2538f670d29 0x2b5c00e891b1076))) (q (q (w 0x52c2914071820a 0x380c3cb87dd0c4a 0x1ac043c66f137a 0x251419a8f6b138e) (w 0x2c4d180250716 0x3dac04389c68113 0x21e00589a3066a 0x111c31b87cf00b5)) (q (w 0x268c2d2806b138e 0x2b6202dc0250016 0x1384223863713de 0x51c43989c700e6) (w 0x9402d8a4f0652 0x16e044800b1346 0x21ca047c3291849 0x25143e4808f0bf6)))) (q (q (q (w 0x18dc56c80310fc2 0x2c4d18025088e 0x28d45ee82308063 0x8cc10681b51326) (w 0x51c36a8087128a 0x16b401889c70cde 0x1b9c012805b11b2 0x2242ec800b1346)) (q (w 0x18dc5b68cf480b7 0x16c4eb4087888e 0x7b2021c95d0086 0x357474d8f5f1a2a) (w 0x4dc46c89d71576 0x944ae838b128a 0x268c4ed89930086 0x43467a405b8016))) (q (q (w 0x138403984470c6e 0x35740388a348113 0x8ec20d80d90cee 0x19dc349864500e3) (w 0x89c48d841b01b2 0x264c45c810515ae 0x357411d85710afa 0x71c24b847a812b)) (q (w 0x11943d580270e52 0x1d9c3e5817f153e 0x2054409877f0e62 0x19ac31b828d0c2e) (w 0x80438389c7033e 0x1ac28d85db0bba 0x25f42d285a70b56 0x4c408c8169139e))))) (q (q (q (q (w 0x2364361823b0272 0x941c58945026e 0x178a013c00b1346 0x1a5426c84ef18c2) (w 0x1bc403886571172 0x1cc43fd884b1326 0x1b5c74d8f950f3a 0x51c51a874d137a)) (q (w 0x1c636180250cde 0x9c0388267138d 0x4dc46c89d7012a 0x268c021838b128a) (w 0x16c012895d0016 0x8042d28088804f 0x51c43983ab138e 0x293c20c8329027a))) (q (q (w 0x9409b88d90476 0x16e00589a30232 0x2db2038c4e1010d 0x1cc03840878c6e) (w 0x28d443985a5138e 0x23c35882850e0a 0x16c4a2856b1c4e 0x9400589a313ae)) (q (w 0x9c021811912ba 0x276c6258992804f 0x2362021c0270766 0x16e2d285ad0336) (w 0x51c4398089138d 0x106a038c41b0a4e 0x4dc01889c7028e 0x251402d807111b2)))) (q (q (q (w 0x22e412389d703f2 0x2c4d18043078e 0x9c1d9895d004a 0x357400e8226804f) (w 0xc03b40318836 0x17fc395807c8087 0x3d7c13e867712ce 0x1b7451b8ed115ea)) (q (w 0x10c013405b9576 0x1582013c00b1346 0x62038c5b1034a 0x152c12a8eb51d4e) (w 0x17e42dc81c28033 0x2c440dc40778be6 0x13fc3718d27164a 0x9400c8992811f))) (q (q (w 0x6601389b113ae 0x2566bf89230eed 0x1cc45c83bd137a 0x6600c895d0632) (w 0x1eba02dc05b1325 0x94c2a58eb51d4e 0x6204ec8731326 0x9c4d8854b15c2)) (q (w 0x35144eb4019804a 0x6204fc0271362 0x26c404f89931fa6 0x26c4012809d004e) (w 0x20a00cc9d7004e 0x39fc48d40838b8e 0x17e204ec74b193a 0x27475384eb174e)))))) (q (q (q (q (q (w 0x26c400c824913ae 0x264a012c025004e 0x26c400c80250b1e 0x4ac49e4019804e) (w 0x62012c005020e 0xd52013c00b00c6 0x2c4d040639936 0x224408e89c8813b)) (q (w 0x29e0338c10813f 0x21408f81290099 0x1b0c1e380eb00ea 0x25e44e589d9112e) (w 0x27400c8005138a 0x9c00c80a7004e 0x1a2026c9af116e 0x19c4ab406984ea))) (q (q (w 0x19c4af40a79126 0x19c4a940b39136 0x18444440b7911e 0x245c572895a80c3) (w 0x2f602685d90032 0xf2063c58116f9 0x70c2fb85f90b16 0x217c49a85490e2e)) (q (w 0x2140408e7709a2 0x24f44978075088e 0x176400580c7127e 0x1404e80a901d6) (w 0x2f41e386c30032 0x3d044c8409d809a 0x13400c809d12b6 0xa6014888a813b)))) (q (q (q (w 0x27405ec92d12b5 0x190c4c7409d8032 0x1ef43e48438818f 0x1a40bd8e170eae) (w 0x1a0c78b809700ea 0x25e44e589a1174a 0x2c0758221138a 0x2741de8019000a)) (q (w 0x162c02e8ebc8197 0x152412980770386 0x25ec69484f480bb 0x235c11e85c714f6) (w 0x385402e8fc90e76 0x642a784031322 0x2c0658029112e 0x250a02ec04d013a))) (q (q (w 0x32c44b805d124a 0x13645b804d0032 0x24d202ec2b91349 0x18642a882a31e7e) (w 0x19c02e8995000a 0x27646708990813b 0x40a065c04d12b6 0x26ec6b7851309ee)) (q (w 0x36440708af50cd6 0x28344b383b30b4a 0x27140958a1d1306 0x8bc4ec8991000a) (w 0x16945d28a6081a3 0x276400289c51306 0x8bc005801900ba 0x3bda069c9af0196))))) (q (q (q (q (w 0xe0c36282770666 0xecc32b83091376 0x28745068af503e6 0x250c06981190dba) (w 0x144e280cb01a2 0x26444ec859b135e 0x134005801900ba 0x1432186d28197)) (q (w 0x3524082896e81a3 0x26442cd80cb112e 0x32e00c804d13b2 0x64063c005018d) (w 0x3872065c9910196 0x1f0c06640d3845a 0xb7408c80d2819b 0x8d407d813b10e2))) (q (q (w 0x3c5c59d8943071a 0x144e28ced11ae 0x1b9c0268ba51822 0x6400289c50196) (w 0x32e4d7800b1342 0x220a069c33505c1 0x1f5c4dd40d58a0e 0x35c068894281af)) (q (w 0x2f40148005138a 0x646a488970016 0x3d0449e40cb8196 0x2312068c00512aa) (w 0x3dac0698fb700ce 0x19c43c40df866a 0x3d0444040f5918a 0x3d040a640f780ce)))) (q (q (q (w 0x144e2895b017a 0x2b8c6cb89e4817b 0x4d446b8c6b024a 0x1d42c785491a9e) (w 0x35c4a140fb8806 0x3ec44b8197071e 0x32c5d280bd1e2e 0x6400289c5009a)) (q (w 0x1364c8800b1342 0x37203fc07f1111 0x17438780bd8016 0x2b2065c00b0032) (w 0x25418c886909e2 0x13402e83bf0b1e 0x144cd86370a92 0x22ba02ec00b0032))) (q (q (w 0x9dc03a805d1dde 0x32c4cb80bd1332 0x272202ec00b130a 0x64002800b0c32) (w 0x12ec02a81b2815b 0x2b944aa40559d82 0x2f600c80051352 0x24bc49c87151269)) (q (w 0x17400c80bd0546 0xf45bf800e817b 0x152401eceb50e2e 0x229462b885e8197) (w 0x32c461820b0426 0x287206bc2090a92 0x7a4768884f19c6 0x3ee0028abb1306))))))) (q (q (q (q (q (q (w 0x12c17e8f951369 0x1d4452e89f502b2 0x17401289c10ea6 0x64002893d066a) (w 0x23427780c28097 0x2ee406c800f0142 0xca44698c6d1aba 0x2c0c4378209042e)) (q (w 0x27c45a804b1e92 0x944c580fb0292 0x140058955127a 0x1740b4804d0032) (w 0x2aec04e409f8bb2 0x281a04ec0050292 0x3640d58b610d96 0x8d400e8031044e))) (q (q (w 0x25c01f80e1114a 0x24fc31b80a91276 0x35745dc800f013a 0x17641518ced1186) (w 0x2c00c804d00ba 0x1f2c3f180228143 0x18dc40a88130e62 0xfc10d88a48047)) (q (w 0x274054893b0142 0x230c6ae8bb9001e 0x1742ec82a319da 0xfe0058019009a) (w 0x2342778c7301b1 0x88c42f88a50a4e 0x24d204ec209045a 0x2ee4007809d007e)))) (q (q (q (w 0x33b449788c31aba 0x174026809f0546 0x353c03b8114807f 0x12c2a4858f049e) (w 0xcd4093898b116a 0x255449e80251352 0x2f40a4807502d2 0x64002805d007e)) (q (w 0x39dc06584d0804b 0x2a406b893b0982 0xa8c49789351272 0xfc05e8149004a) (w 0x13400c80050016 0x2b2012c07500ba 0x12e012803f8e1e 0x15404ec70f0291))) (q (q (w 0x230c49d8627114a 0x13402582a319da 0x1d402e8019000a 0x2d4c4c5404b804a) (w 0x27e00c80051352 0x27c15180211269 0x942018d670096 0x8602e81690032)) (q (w 0x86c29783330115 0x5a408c812511a6 0x844da838d00ba 0x9600c8005009a) (w 0x3ac458859b03dd 0x56c4d38209012e 0x45c1c689ab12d2 0x13400c86370042))))) (q (q (q (q (w 0x22e277800e8097 0x27e4d380cb11a1 0x1f144018aaf12d9 0x1742108427159e) (w 0x16941ee80f88143 0x3ac0728017116a 0x1074114820901da 0xecc315820f04ee)) (q (w 0x9412e86cf136a 0x1340028955071a 0x64010836b00ba 0x13e4226401780ea) (w 0x10e43dc87bd0e86 0x136c3ee87c912ea 0x38843a8875709be 0x88c04b806902f6))) (q (q (w 0x111c31b807501d6 0x2b61c68ab0804b 0x23144af8055114d 0x2c6c04c808480ab) (w 0x1d402f80ad0d8a 0x641c684470c6e 0x266010805d19da 0x1e5a056c203137d)) (q (w 0xcbc701866d169a 0x3a9408c83331042 0xa24147838106f6 0x2640568b1b050a) (w 0x840128055071a 0x33b4223863700ea 0x64026805d002e 0x254c1c680ac817b)))) (q (q (q (w 0x840268019012e 0xe3420c40ad8c6e 0x30e104822300aa 0x3ac02a838d04b9) (w 0x2f41d980c3015a 0x640268021000a 0x15602e801719da 0xe0c7eb834500f9)) (q (w 0x2c6c0db82850862 0x13bc0468c7312a6 0x357461f800f003a 0x231443088a71772) (w 0x17c04281190132 0x18dc03a8021009a 0x26602e8ced088e 0xe34468821b1165))) (q (q (w 0x4f468d40ad92a6 0xdec08c83450982 0xcba05ec38d0702 0x19ac33687031a12) (w 0x12346e1802314e2 0x23145dc8d5d001e 0x3a9438f8821017a 0x2c6c1428289051e)) (q (w 0x26407680e5015a 0x840b98075004a 0x18dc0058019009a 0x1b0c02e801719da) (w 0x2b400c402380aa 0x306204cc021009a 0x47c52e880314aa 0x1c8c6bf8a250eee)))))) (q (q (q (q (q (w 0x26413b8b1b0512 0x111c31b807500be 0x17e02e801719da 0x3940568c191635) (w 0xee41e2805f01da 0x1d402a8023078e 0x33b400c804d0042 0x26da011c05d002e)) (q (w 0x5c223802303d6 0x3e344b6401780ba 0x18dc1c687c504ba 0x10844b88949159e) (w 0x8402e804d000a 0x3444d440238032 0x3d044d34055800a 0x2f448b405f92a6))) (q (q (w 0x64010804d0096 0x17403a8b1b050a 0x3c6c56581908097 0x2d940418d5d0d5e) (w 0x1524026802102d2 0x82c45340998032 0x82463580770b1e 0x26446281250982)) (q (w 0x15244c7889f122e 0x2c6c142804b12a2 0x8c00b805500be 0x134005807502e6) (w 0x64010836b00ba 0x6400289b4802f 0x22d401b80508047 0x144c580230c4e)))) (q (q (q (w 0x5c03a804d0032 0x26dc1de80248047 0x9602e8023002e 0x1344df80371165) (w 0x5cc00b870f004a 0x9601080190016 0x1cc47088def1c05 0xa943c7404b8efe)) (q (w 0x39a402587cd102a 0x3b439487271052 0x25c7598289051e 0x9dc2fe8b1b03d6) (w 0x8bc03a80250d8a 0x8c2238637002e 0x16940fd402580ba 0x108c30786150232))) (q (q (w 0x1d6c3ee8a731606 0x109c56787cd0f86 0x18dc22380250842 0x8402e822f0046) (w 0x1d4c3d64023802e 0x20c2c788d31246 0x245c31383bf116a 0x152400989b50c56)) (q (w 0x144c589a9131e 0x5c00c805d009a 0x2342009c02300ea 0x169402989e5024a) (w 0xdc55d89831e12 0x204436402582d2 0x27c04182411166 0x245c4db89a711a2))))) (q (q (q (q (w 0x1d40098447004a 0x8c026805d002e 0xbfc30a40518032 0x1f2459980650d4a) (w 0x3943ee8a73169a 0x1d443ab85b30b62 0x8543d689e5010a 0x1b0c1df8051024a)) (q (w 0x1d400b8025122e 0x17400984470c6e 0x5cc00c804d0046 0x9600c80210016) (w 0x3c6c40a8d7d0e05 0x130403481190096 0x111c0f585fd0c6e 0xefc03a8b1b050a))) (q (q (w 0x3f5c3e6852080a3 0x38407683ed0096 0x1d458d86370806 0x632025c44703d6) (w 0x23400e804b0816 0x32c43588b109de 0xefc02882090456 0x35740078abb122e)) (q (w 0x8400581731772 0x8c00980250c4e 0x13402e801700ea 0x2ec03b401d8032) (w 0xefc04a831910ae 0x152401b858f122e 0x1d400b88cf113a 0x245a01bc019009a)))) (q (q (q (w 0x279426085a51306 0x7401b8125042a 0x2c012862702e6 0x1d400b80210032) (w 0x4c22386370046 0x4e00980a100ba 0x351c0368b1b016d 0x2c014809b1b86)) (q (w 0x4c083828d014e 0x645dc800f091a 0x2da00bc04d1aba 0x214c29383b307d6) (w 0x37c7b580170112 0x64083804d066a 0x4c441800b0052 0x29c46cd85e2802f))) (q (q (w 0x1f0c3e48a730ff2 0x214c2be84e108d6 0x86c11f887711e6 0x7610484470c6e) (w 0x200c14e834b0f19 0x338c46e880f0702 0x1a1c1758a710206 0x1f406c866b0cea)) (q (w 0xd1c3828b610e06 0x16b454086b1068a 0x9dc20e801d01ea 0x80c05b820f0166) (w 0x220449086cf04ba 0x14441801701aa 0x1342ec800b0052 0x4c00c81070c6e))))))))) (q (q (q (q (q (q (q (w 0x205415682ba802f 0x39e460087a305ae 0xcd4069827707d6 0x19c031892f016e) (w 0x29c0838637002e 0x2c009802900c2 0x8601f80178032 0x226a011cec1001d)) (q (w 0x9600980270e1e 0x8e55d861d0045 0x2344011870f137d 0x4c014893b01a6) (w 0x942a680630016 0x13400c80170042 0x1874768800e8047 0x1f5c38789471576))) (q (q (w 0x942a680630046 0x13400580130052 0x8e01080170032 0x1fc012c7d71311) (w 0x6400b80210046 0x5e00580130052 0x32c11e82431105 0x4c014810701be)) (q (w 0x8602680190016 0x234a011c23d0195 0x6400289b51c02 0x9e00580130052) (w 0x9c06987d711a1 0x100c1df8d670046 0xdac0178021122e 0x244014804d0032)))) (q (q (q (w 0x3a010c00b0026 0x9e55d83e90e82 0x1abc6af80cf10a1 0x2c009802916ca) (w 0x642a486cd0c56 0x19d44fd8510806f 0x10c409785e701c2 0x29744558923069a)) (q (w 0x223c13b86cd0c56 0x4c02680190a92 0x2de421884b8807f 0x123427b84f90a1a) (w 0x23c2d2800f13ba 0x12e2fe8bfd0bde 0x9340258d45025d 0x203c545885309e2))) (q (q (w 0xfc3bb87c50fbe 0x17fc00580290136 0xdc13b86cd0c56 0x22440268549111e) (w 0x4c1df8019000a 0x4bc1ec800e806f 0x220401b8eb5099e 0x13407b86f50a92)) (q (w 0x35c201bc0190026 0xa3c07380ef02ea 0x6343bb83fb07ea 0xc6454587791636) (w 0x94c03d885f00e6 0xefc04d82090492 0x2c0098029127e 0x24f449d85fd04ee))))) (q (q (q (q (w 0x349a01fc019000a 0x3c13e857f14fa 0x230c01f8eb5099e 0x245c01b80630046) (w 0x8407b86f5004e 0x13436686d10c56 0x4c00b80910a92 0x18200bc0190016)) (q (w 0x144c5807f004a 0x64009800b0052 0x13ac00a400b802e 0x562cb80f08027) (w 0x29cc5e08d9b010d 0x662e3806e802f 0x866e1851b1021 0x8e2a5823d0079))) (q (q (w 0x133c75a802d001d 0x2c5a016c4f1004b 0x94c01640378512 0x4005402d8a96) (w 0xf61f382248017 0xfe27c857700e1 0x12e005821d12a1 0x3dac35386a91c45)) (q (w 0x11a2026c447051a 0x1dd403682ab0056 0x14fc01e402b8f86 0x2c1c4833f0d8e) (w 0x145338954807b 0x2c1b240518016 0x156005869e80a7 0x79a02ec00b06c5)))) (q (q (q (w 0x2c1c2405f8016 0x18e005858280c3 0xd72032c00b01fd 0x2c08940678016) (w 0x1b6005833e80d3 0x1e62037c00b0145 0x2c3cf40718016 0x1de005810e80e7)) (q (w 0x46a03dc00b10a9 0x2c23c407d8016 0x21600588448103 0xa0a043c00b0289) (w 0x2c09940898016 0x23e0058162811b 0x27c2048c00b0725 0x2c4fe40958016))) (q (q (w 0x2660058a02812f 0x31f204dc00b1dbd 0x2c521409f8016 0x28e00581a68143) (w 0x6a2053c00b1cf9 0x2c10240ad8016 0x2de00584fa8167 0x14aa05dc00b14e9)) (q (w 0x2c52640bd8016 0x33e0058a9a8187 0x124a068c00b0d45 0x2c53340d38016) (w 0x366005831a81ab 0xe1a06fc00b1539 0x2c1c440e58016 0x3ae005859481cf)))))) (q (q (q (q (q (w 0xe52076c00b03a9 0x2c08540ef8016 0x3d6005835e81e3 0x92a07bc00b0399) (w 0x2c56040fb8016 0x40600589e081ff 0x7a020c00b0081 0x2c1a0401f8016)) (q (w 0x41600582568207 0x6f2084c00b0439 0x2c01c410b8016 0x2d600580b48073) (w 0x59a006c00b0019 0x2c0ab410d8016 0x233c01d83588017 0xa8c4c2403b82d2))) (q (q (w 0x44e15189a2821f 0x264a08ac91713b5 0x268a05ec94d017a 0x44c940c98192) (w 0x46e00089b0822f 0x22a08ec00112b9 0xa72045c0c109d2 0x10444440c1978e)) (q (w 0x24400d4123929a 0x1a400d40918186 0x30e405c401b80ca 0x1ec14040658432) (w 0x2e635b87f080d3 0x30e020810112b9 0x2262080ce110605 0x10446240c38186)))) (q (q (q (w 0x18407d412790f2 0x14e034805281f7 0x134c019808b04b1 0x9f421e8c3b0b8a) (w 0x143c28a865f0d1e 0x19c2fc85ef1412 0x19c436680970026 0x2d4c2c680990c3a)) (q (w 0x10444c40338a92 0x304048406792ba 0x1b4002808f06f6 0x6ec014406981ce) (w 0x3c2e680a28117 0x5655d8d5d002a 0x3dc03182350061 0xd40a88b568063))) (q (q (w 0x23402980d11a2a 0x39c036809500c6 0x2362a680fe806b 0x34c047c70f0235) (w 0x25e38780d2812b 0x23408d80430116 0xa400680968117 0x14448828d1262)) (q (w 0x223444088791132 0x23a006c08b111e 0x22e00a80d3011a 0x122032c5d300c9) (w 0x3400a80d30116 0x1f404a400d8002 0x126072810b011a 0x305c03ec03500d1))))) (q (q (q (q (w 0x12444c80e70166 0x36201800d0002 0x81a024c0b900a5 0x2b402e80ab03a6) (w 0x1540b285d50142 0x12400480f5017e 0x12604280630dc2 0x272021c0430111)) (q (w 0x2240218055800a 0xec0028bf880bb 0x17401dc9391362 0xe7c024406380ea) (w 0x22428b80550aaa 0x12604c81690806 0xa8c4cb853f02a9 0x24e44d880051352))) (q (q (w 0x5a404c80630092 0x222024c00d0002 0x1d4031803b0006 0x265a001c00d0002) (w 0x1403289a90546 0x5402e89391362 0x3400080490006 0x100c03e80428007)) (q (w 0xee044851702d2 0x1302021c0b300b5 0x26a460b8997024a 0x233c48b800501ce) (w 0xec4d389691362 0x126021801f00ea 0x1f201dc0430075 0x12401d89b100b2)))) (q (q (q (w 0x5a400180010086 0x49a001c403001a 0x17c6a08931003a 0x220c14680ed0212) (w 0x234083888d014e 0x2c086800100ce 0xa145d5400d8006 0x5e42208751008e)) (q (w 0x271c10b89e70cde 0x13444a2811311b2 0x3dc20b401d8a2e 0x1444aa820f00be) (w 0x146fd80050546 0x1a9426f80788077 0x1f743ff851f0bc6 0x1d443ad8803007e))) (q (q (w 0x61c2be8f370ea6 0x22d451986c10b5a 0xa8c06289b511a6 0x2a46fd807502d2) (w 0xec002851709a2 0x80a01dc075003a 0xec0a4809b00be 0x7603a801d000a)) (q (w 0x3844f28b871d7d 0x1ab435781cf0446 0x1ac51a8bb91172 0x4ac4e380310cde) (w 0x2514089895d0aaa 0x54044851702d2 0x24bc15189548077 0x5c27080cc807f))))))) (q (q (q (q (q (q (w 0x3afc49e885f088e 0xa7c004805301c2 0x16940fb8181050a 0x19dc5b08d150d62) (w 0x18ac107841700de 0x17c0188209047e 0x1401f80ed01aa 0x22400e80150076)) (q (w 0x372004c00100ea 0x12c4d4853f0546 0x2449c89b103c2 0x26001800d0002) (w 0x1bd46a0804f010d 0x19c07381070176 0xdac001810d0002 0x24a006c00900da))) (q (q (w 0x1cc06780870036 0xf200ac4fd01b2 0x10c00a895d0072 0x1dc04280e2802b) (w 0x155403980cf010e 0x14a00bc01512ba 0x1cc0678b570036 0x1b4073816900d2)) (q (w 0x21c0fa80ec803b 0x39c036837d00d2 0x5400b8035003a 0x340b480010086) (w 0xdba001c0030012 0xaa43548273133e 0x1c9c01081e313ba 0x1f2c3f1802b1a8e)))) (q (q (q (w 0x204c53987a90efe 0x111c0988139102a 0x3fc6a0804d1802 0x25844c681171112) (w 0x44414689890c5e 0xa8c04440098002 0x340048122801b 0x222004c0010222)) (q (w 0x24d403f81730a2e 0xc08b89870012 0x1c400286428007 0x225c0008cfb13ae) (w 0x26bc4c883db0013 0x190c58c40158006 0x544eb800501de 0x560018991112e))) (q (q (w 0x271400283db13ad 0x26bc00a8089001a 0x44eb400d8006 0x2a044e28005002b) (w 0x24072809f0b5a 0x250c03689bb112e 0x2764400837c8013 0x1407380b3138a)) (q (w 0x2d4044800113ae 0x250c03689bb12f2 0x34004807502d2 0x5e00189af1322) (w 0x2e4c4e284c10111 0x88c040806f13b2 0x22dc08c801b0122 0x18406c8073019e))))) (q (q (q (q (w 0x2403a801712b6 0x26ec006894300da 0xc4d7899112f2 0xa467d80448007) (w 0x3ac44440098002 0x9e44bb400d822e 0x10343bc87b104e6 0x4dc1fc88b90782)) (q (w 0x824124863d0632 0x25144ed887311b2 0x4c01289cf137a 0x3ac01680230242) (w 0x5e07880df0a96 0x90442988f31385 0x1ea45ec88790196 0xa346008447102a))) (q (q (w 0x220444c80051122 0x240008017111e 0x92004c003001a 0x4c08280f90bce) (w 0x37c2a580e500f6 0x2262009c06d01e2 0x3408180130002 0x472004c0030012)) (q (w 0x30a006c04101d6 0x4e06e800117c6 0x29cc60080a51121 0x18f436380b11066) (w 0x17c5a940178a2e 0x4c00b8067003b 0x434005800d1106 0x40c00080668017)))) (q (q (q (w 0xc00481230016 0x2e29e80448013 0xa3403a821506b1 0x29cc76d8330801b) (w 0x21a418c8b470eea 0x3446680cb0482 0x3244cc862f051a 0x3600589a3126e)) (q (w 0x271c46c806b0de5 0x18ac08040138546 0x1c6c4a586a7181a 0x1d443ab880313ea) (w 0xd6466a86c10ea6 0x1b3446989b5042a 0x1d400980050a92 0x271a009c2a3018a))) (q (q (w 0x162c2f740179c62 0x1b3438380fd0d0e 0x4c2e380170a92 0x1764151802f022a) (w 0x27ec25981848027 0xdc335866d0e02 0xe9c5b2401794e2 0x204c3e58acf0862)) (q (w 0x3a40708823002e 0x29c200bc5c71b72 0x5c3a88a731db6 0x32c452824110be) (w 0x1304268811f0032 0x152409f80d7127a 0x24ec4a280050066 0x4005800d0026)))))) (q (q (q (q (w 0x2a4201807502d2 0x24d45f1810e801b 0x3408b80010222 0x15a006c0030012) (w 0x36c0794013861e 0x1c12c8fd3064e 0x8dc29e890503ba 0xa72003c103016e)) (q (w 0x2ee41c180af0022 0x38bc15e82bf0106 0x4947e980f911b2 0x13040f881ad0232) (w 0x1d44e38645088e 0x1764013811500da 0x4608189bd12fa 0xa6457380130325))) (q (q (w 0x1ab43578aef050a 0x1c1c51a800f0b4a 0x3c74337806d1a8a 0x49466a87510fba) (w 0x268c0088e3111b2 0x44de863d000e 0x2403a81690206 0x3400f80030806)) (q (w 0x5cc0738b50800f 0xc0068007022e 0x251408989c6800f 0x2572006c03f003a) (w 0x40068005014a 0x43a002c00b01ba 0x40888935017a 0x1c0048003000a)))) (q (q (w 0x16fc5ab8052800b 0x33c04380fb0036 0x44ae806100e6 0x2e03681690206) (w 0x45c00080bd02e5 0x2400380050016 0x31c00a40018006 0x180011322)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h36 h42 h44 h56 h59 h63 h64 h95 h114 h122 h123 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3775,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z773 u95 95),(R Z1577 u63 63),Z2562⟩,⟨⟨Z258,Z3924,Z258,Z258⟩,(R (R Z932 u84 84) u114 114),(R u101 Z1891 101),Z2855⟩,⟨⟨Z496,Z4004,Z496,Z496⟩,(R u21 Z1144 21),(R u121 Z2100 121),(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨Z596,Z4099,Z596,Z596⟩,(R (R Z1392 u95 95) u123 123),Z2358,Z3517⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3820,(R u1 Z37 1),(R u1 Z37 1)⟩,Z789,(R u37 (R u1 Z1666 1) 37),(R Z2641 u123 123)⟩,⟨⟨Z334,Z3942,Z334,Z334⟩,(R u20 Z990 20),(R u101 Z1934 101),(R u57 Z2923 57)⟩,⟨⟨Z517,Z4041,Z517,Z517⟩,Z1218,(R (R Z2194 u44 44) u59 59),Z3322⟩,⟨⟨Z619,(R Z4129 u56 56),Z619,Z619⟩,(R Z1446 u84 84),Z2377,Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R u1 Z90 1),(R u1 Z90 1)⟩,Z812,Z1765,Z2678⟩,⟨⟨Z402,Z3964,Z402,Z402⟩,(R u85 Z1064 85),(R u37 Z1972 37),(R u57 Z2951 57)⟩,⟨⟨Z541,Z4060,Z541,Z541⟩,(R u121 Z1268 121),Z2253,Z3399⟩,⟨⟨(R Z670 u69 69),Z4148,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1516,Z2415,Z3651⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3903,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u21 (R u1 Z842 1) 21),(R u36 Z1822 36),Z2794⟩,⟨⟨Z459,Z3985,Z459,Z459⟩,(R u85 Z1105 85),(R u36 Z2029 36),(R u121 Z3138 121)⟩,⟨⟨Z560,(R Z4081 u42 42),Z560,Z560⟩,(R Z1336 u122 122),Z2299,Z3447⟩,⟨Z722,Z1542,(R u64 Z2451 64),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R u65 Z19 65),(R u65 Z19 65)⟩,Z777,(R u64 Z1615 64),Z2594⟩,⟨⟨Z284,(R Z3929 u42 42),Z284,Z284⟩,(R u20 Z943 20),(R u101 Z1898 101),Z2892⟩,⟨⟨Z500,(R Z4009 u56 56),Z500,Z500⟩,(R u85 Z1168 85),Z2154,(R u127 (R (R Z3263 u95 95) u123 123) 127)⟩,⟨⟨Z601,(R (R Z4116 u42 42) u114 114),Z601,Z601⟩,Z1424,Z2365,Z3525⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,Z793,(R u101 (R u65 Z1692 65) 101),(R Z2646 u123 123)⟩,⟨⟨Z344,Z3947,Z344,Z344⟩,(R (R u20 Z1011 20) u28 28),(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨⟨Z521,(R Z4046 u56 56),Z521,Z521⟩,Z1228,Z2203,Z3327⟩,⟨⟨(R Z642 u5 5),Z4134,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u85 Z1478 85),Z2386,Z3579⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R u1 Z104 1),(R u1 Z104 1)⟩,Z816,(R u36 Z1774 36),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u1 Z408 1),Z3968,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1988 101),(R (R (R Z3076 u28 28) u44 44) u59 59)⟩,⟨⟨Z545,Z4065,Z545,Z545⟩,Z1282,Z2261,Z3417⟩,⟨⟨Z697,Z4152,Z697,Z697⟩,Z1520,(R u127 Z2420 127),Z3656⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3908,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u85 (R u65 Z868 65) 85),(R (R u36 Z1842 36) u44 44),(R Z2804 u114 114)⟩,⟨⟨Z470,Z3990,Z470,Z470⟩,(R u85 Z1109 85),Z2047,Z3167⟩,⟨⟨Z565,Z4085,Z565,Z565⟩,(R Z1340 u122 122),(R u101 Z2317 101),Z3460⟩,⟨Z742,Z1546,Z2468,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,Z781,Z1644,(R Z2616 u59 59)⟩,⟨⟨Z291,Z3933,Z291,Z291⟩,Z954,(R u37 Z1908 37),(R Z2906 u128 128)⟩,⟨⟨Z504,Z4013,Z504,Z504⟩,(R u20 Z1187 20),(R Z2167 u122 122),(R u64 Z3283 64)⟩,⟨⟨Z610,(R (R Z4120 u42 42) u56 56),Z610,Z610⟩,Z1432,Z2369,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,Z797,Z1712,(R u20 Z2651 20)⟩,⟨⟨(R Z352 u69 69),Z3952,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1046 21),Z1957,(R u121 Z2941 121)⟩,⟨⟨Z528,Z4051,Z528,Z528⟩,(R Z1234 u84 84),Z2214,Z3339⟩,⟨⟨Z648,Z4138,Z648,Z648⟩,(R Z1496 u95 95),Z2395,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3892,(R u65 Z118 65),(R u65 Z118 65)⟩,Z820,Z1808,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z434 65),(R Z3973 u114 114),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1079 21),(R u101 Z1998 101),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z550,Z4070,Z550,Z550⟩,(R Z1311 u28 28),(R Z2271 u100 100),Z3432⟩,⟨⟨Z706,Z4157,Z706,Z706⟩,Z1532,Z2426,Z3663⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z3914 u56 56),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u20 Z894 20),(R u37 Z1875 37),Z2838⟩,⟨⟨(R Z481 u42 42),(R Z3996 u42 42),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1128,Z2057,Z3183⟩,⟨⟨(R Z586 u28 28),Z4089,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R Z1364 u28 28) u59 59),Z2329,Z3501⟩,⟨Z749,Z1551,Z2483,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3811,(R u65 Z32 65),(R u65 Z32 65)⟩,Z785,(R (R Z1655 u95 95) u128 128),Z2626⟩,⟨⟨(R Z298 u69 69),Z3937,(R Z298 u69 69),(R Z298 u69 69)⟩,Z980,(R u37 Z1913 37),(R Z2911 u128 128)⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,(R u20 Z1199 20),Z2181,Z3317⟩,⟨⟨Z615,(R Z4125 u114 114),Z615,Z615⟩,(R Z1441 u84 84),Z2373,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,Z808,(R Z1737 u42 42),(R u36 Z2661 36)⟩,⟨⟨Z395,Z3958,Z395,Z395⟩,(R u21 Z1053 21),(R u37 Z1961 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z532,Z4056,Z532,Z532⟩,(R u57 Z1245 57),(R Z2221 u123 123),Z3384⟩,⟨⟨(R Z665 u69 69),(R Z4143 u114 114),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1507,(R u127 Z2411 127),Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3898,(R u65 Z128 65),(R u65 Z128 65)⟩,Z824,(R Z1813 u100 100),Z2770⟩,⟨⟨(R u65 Z447 65),Z3978,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1086 21),Z2011,(R u57 Z3111 57)⟩,⟨⟨Z556,Z4074,Z556,Z556⟩,Z1317,Z2276,Z3437⟩,⟨⟨Z718,(R Z4163 u56 56),Z718,Z718⟩,Z1538,Z2435,Z3689⟩⟩,⟨⟨⟨Z178,Z3919,Z178,Z178⟩,(R u20 Z899 20),(R u37 Z1885 37),(R u127 Z2849 127)⟩,⟨⟨Z489,Z4000,Z489,Z489⟩,(R u21 Z1132 21),(R u57 Z2076 57),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4095 u56 56),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1375,Z2343,Z3510⟩,⟨Z761,Z1559,(R Z2487 u128 128),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z774 u95 95),Z1606,Z2563⟩,⟨⟨Z261,Z3925,Z261,Z261⟩,(R (R Z933 u84 84) u114 114),(R u101 Z1894 101),Z2886⟩,⟨⟨Z497,Z4006,Z497,Z497⟩,(R u85 Z1156 85),(R u121 Z2102 121),(R (R u127 (R (R Z3259 u95 95) u123 123) 127) u128 128)⟩,⟨⟨Z597,Z4100,Z597,Z597⟩,(R (R Z1393 u95 95) u123 123),Z2359,Z3521⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,Z790,(R u37 (R u1 Z1672 1) 37),(R Z2642 u123 123)⟩,⟨⟨Z335,Z3944,Z335,Z335⟩,(R u20 Z992 20),(R u101 Z1935 101),(R u57 Z2924 57)⟩,⟨⟨Z518,(R Z4042 u114 114),Z518,Z518⟩,Z1222,(R (R Z2195 u44 44) u59 59),Z3323⟩,⟨⟨Z621,Z4130,Z621,Z621⟩,Z1447,Z2379,Z3574⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,Z813,(R u36 Z1770 36),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨⟨Z403,Z3965,Z403,Z403⟩,(R u85 Z1065 85),(R u101 Z1985 101),(R u57 Z2953 57)⟩,⟨⟨Z542,(R Z4061 u56 56),Z542,Z542⟩,(R u121 Z1271 121),Z2255,Z3401⟩,⟨⟨Z671,Z4149,Z671,Z671⟩,Z1517,(R u127 Z2416 127),Z3652⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3904,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u21 (R u1 Z847 1) 21),(R u36 Z1831 36),Z2795⟩,⟨⟨Z460,Z3986,Z460,Z460⟩,(R u85 Z1106 85),(R Z2035 u56 56),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z561,(R Z4082 u42 42),Z561,Z561⟩,(R Z1337 u122 122),(R u101 Z2304 101),Z3452⟩,⟨Z723,Z1543,(R Z2457 u44 44),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,Z778,(R u64 Z1626 64),Z2607⟩,⟨⟨Z287,Z3930,Z287,Z287⟩,(R u20 Z944 20),(R u101 (R Z1904 u69 69) 101),Z2895⟩,⟨⟨Z501,(R Z4010 u56 56),Z501,Z501⟩,(R u85 Z1171 85),Z2156,(R u64 Z3276 64)⟩,⟨⟨Z603,(R Z4117 u42 42),Z603,Z603⟩,Z1426,Z2366,Z3528⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,Z794,(R u101 (R u65 Z1698 65) 101),Z2647⟩,⟨⟨Z346,Z3948,Z346,Z346⟩,(R (R u20 Z1013 20) u28 28),(R u101 Z1939 101),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z522,Z4047,Z522,Z522⟩,(R Z1230 u84 84),Z2205,Z3328⟩,⟨⟨(R Z644 u5 5),Z4135,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1481 85),Z2387,Z3606⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,Z817,(R u36 Z1775 36),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u1 Z411 1),(R Z3970 u42 42),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1076,(R u101 Z1995 101),Z3098⟩,⟨⟨Z546,Z4066,Z546,Z546⟩,Z1288,Z2262,Z3424⟩,⟨⟨Z698,(R Z4154 u56 56),Z698,Z698⟩,Z1527,Z2421,Z3658⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3909,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 (R u65 Z873 65) 85),(R (R u36 Z1843 36) u44 44),Z2806⟩,⟨⟨Z471,Z3991,Z471,Z471⟩,(R u85 Z1110 85),Z2051,(R u64 Z3172 64)⟩,⟨⟨Z566,Z4086,Z566,Z566⟩,Z1341,(R u101 Z2320 101),Z3467⟩,⟨Z746,Z1547,Z2470,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3791,(R u65 Z26 65),(R u65 Z26 65)⟩,Z782,Z1646,Z2617⟩,⟨⟨Z292,Z3934,Z292,Z292⟩,Z956,(R u37 Z1910 37),(R Z2907 u128 128)⟩,⟨⟨Z505,Z4014,Z505,Z505⟩,(R u20 Z1188 20),(R Z2168 u122 122),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨Z612,(R Z4121 u42 42),Z612,Z612⟩,Z1433,Z2370,Z3548⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,Z805,(R u36 Z1724 36),(R u36 Z2655 36)⟩,⟨⟨Z353,(R Z3953 u114 114),Z353,Z353⟩,(R u21 Z1048 21),Z1958,(R u121 Z2942 121)⟩,⟨⟨Z529,Z4052,Z529,Z529⟩,Z1235,(R Z2217 u123 123),Z3341⟩,⟨⟨Z650,Z4139,Z650,Z650⟩,Z1500,Z2400,Z3615⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3895,(R u65 Z125 65),(R u65 Z125 65)⟩,Z821,Z1809,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z437 65),Z3974,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1080 21),(R u101 Z1999 101),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z551,(R Z4071 u114 114),Z551,Z551⟩,(R Z1312 u28 28),(R Z2273 u100 100),Z3433⟩,⟨⟨Z707,Z4158,Z707,Z707⟩,Z1533,(R u127 Z2427 127),Z3665⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z3915,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,(R u20 Z896 20),(R u37 Z1878 37),Z2839⟩,⟨⟨(R Z484 u42 42),Z3997,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1129,(R Z2059 u100 100),Z3193⟩,⟨⟨(R Z587 u44 44),Z4090,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R Z1365 u28 28) u59 59),Z2332,Z3505⟩,⟨Z754,Z1554,(R Z2484 u128 128),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3813,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z786,(R (R Z1656 u95 95) u128 128),Z2627⟩,⟨⟨(R Z323 u5 5),Z3938,(R Z323 u5 5),(R Z323 u5 5)⟩,Z982,(R u37 Z1915 37),(R u57 Z2916 57)⟩,⟨⟨Z513,Z4037,Z513,Z513⟩,(R Z1206 u56 56),Z2188,Z3318⟩,⟨⟨Z616,Z4126,Z616,Z616⟩,(R Z1442 u84 84),Z2374,Z3568⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R u65 Z70 65),(R u65 Z70 65)⟩,Z809,Z1756,(R u20 Z2662 20)⟩,⟨⟨Z396,Z3959,Z396,Z396⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1962 37),(R u57 Z2947 57)⟩,⟨⟨Z534,(R Z4057 u114 114),Z534,Z534⟩,(R u57 Z1248 57),(R Z2222 u123 123),Z3386⟩,⟨⟨(R Z666 u69 69),(R (R Z4144 u56 56) u114 114),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1511,Z2412,Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3899,(R u65 Z129 65),(R u65 Z129 65)⟩,Z825,(R Z1814 u100 100),Z2771⟩,⟨⟨(R u65 Z449 65),Z3979,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1102,(R u36 Z2016 36),(R u57 Z3112 57)⟩,⟨⟨Z557,(R Z4075 u56 56),Z557,Z557⟩,Z1319,(R u37 Z2287 37),Z3439⟩,⟨⟨Z719,Z4165,Z719,Z719⟩,Z1539,(R u64 Z2443 64),Z3694⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3920,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z901,(R u37 (R Z1888 u5 5) 37),(R u127 Z2850 127)⟩,⟨⟨Z491,(R Z4001 u114 114),Z491,Z491⟩,(R u21 Z1133 21),(R u57 Z2080 57),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4096 u56 56),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1389 u95 95) u123 123),Z2344,Z3512⟩,⟨Z763,Z1561,Z2488,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z775 u95 95),Z1608,Z2565⟩,⟨⟨Z262,Z3926,Z262,Z262⟩,Z936,(R u101 Z1895 101),Z2889⟩,⟨⟨Z498,Z4007,Z498,Z498⟩,(R u85 Z1159 85),(R u121 Z2106 121),(R (R u127 (R (R Z3260 u95 95) u123 123) 127) u128 128)⟩,⟨⟨Z598,(R Z4114 u42 42),Z598,Z598⟩,Z1421,Z2361,Z3522⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3822,(R u1 Z40 1),(R u1 Z40 1)⟩,Z791,(R u37 (R u1 Z1677 1) 37),(R Z2644 u123 123)⟩,⟨⟨Z336,Z3945,Z336,Z336⟩,(R u20 Z995 20),(R u101 Z1936 101),(R u57 Z2926 57)⟩,⟨⟨Z519,Z4043,Z519,Z519⟩,Z1223,(R Z2196 u59 59),Z3324⟩,⟨⟨Z622,Z4131,Z622,Z622⟩,(R u21 Z1449 21),Z2382,Z3577⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,Z814,(R u36 Z1771 36),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨⟨Z404,Z3966,Z404,Z404⟩,(R u85 Z1066 85),(R u101 Z1986 101),(R u57 Z2955 57)⟩,⟨⟨Z543,Z4062,Z543,Z543⟩,(R u121 Z1274 121),Z2256,Z3412⟩,⟨⟨Z694,(R Z4150 u56 56),Z694,Z694⟩,Z1518,Z2417,Z3653⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3905,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 (R u1 Z849 1) 21),(R (R u36 Z1839 36) u44 44),(R Z2800 u114 114)⟩,⟨⟨Z462,Z3987,Z462,Z462⟩,(R u85 Z1107 85),Z2045,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z562,Z4083,Z562,Z562⟩,(R Z1338 u122 122),(R u101 Z2310 101),Z3456⟩,⟨Z724,Z1544,Z2462,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,Z779,(R Z1627 u28 28),Z2613⟩,⟨⟨Z288,Z3931,Z288,Z288⟩,(R u20 Z945 20),Z1905,Z2897⟩,⟨⟨Z502,Z4011,Z502,Z502⟩,(R Z1180 u95 95),(R Z2164 u122 122),(R u64 Z3277 64)⟩,⟨⟨Z604,(R Z4118 u42 42),Z604,Z604⟩,Z1427,Z2367,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,Z795,(R u101 (R u65 Z1703 65) 101),Z2649⟩,⟨⟨(R Z348 u69 69),(R Z3950 u42 42),(R Z348 u69 69),(R Z348 u69 69)⟩,(R (R u20 Z1014 20) u28 28),(R u101 Z1940 101),(R u121 Z2939 121)⟩,⟨⟨Z524,Z4048,Z524,Z524⟩,(R Z1231 u84 84),Z2209,Z3335⟩,⟨⟨Z645,Z4136,Z645,Z645⟩,(R u85 Z1490 85),Z2389,Z3610⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,Z818,Z1785,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u1 Z415 1),Z3971,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1077 21),(R u101 Z1996 101),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z547,(R Z4068 u42 42),Z547,Z547⟩,(R Z1309 u28 28),Z2265,Z3425⟩,⟨⟨Z700,(R Z4155 u56 56),Z700,Z700⟩,Z1529,(R u127 Z2424 127),Z3660⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),(R Z3910 u114 114),(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,(R u85 (R u65 Z875 65) 85),(R (R u36 Z1844 36) u44 44),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z473,Z3992,Z473,Z473⟩,(R u85 Z1111 85),Z2052,(R u64 Z3173 64)⟩,⟨⟨Z567,(R Z4087 u114 114),Z567,Z567⟩,Z1358,(R u101 Z2322 101),Z3498⟩,⟨Z747,Z1548,Z2474,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3792,(R u65 Z27 65),(R u65 Z27 65)⟩,Z783,(R Z1653 u95 95),(R Z2618 u59 59)⟩,⟨⟨Z293,Z3935,Z293,Z293⟩,Z962,(R u37 Z1911 37),(R Z2909 u128 128)⟩,⟨⟨Z506,Z4034,Z506,Z506⟩,(R u20 Z1193 20),(R Z2169 u122 122),(R u64 (R Z3287 u63 63) 64)⟩,⟨⟨Z613,(R Z4122 u42 42),Z613,Z613⟩,Z1436,Z2371,Z3551⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,Z806,(R u36 Z1728 36),(R u20 Z2656 20)⟩,⟨⟨Z375,Z3954,Z375,Z375⟩,(R u21 Z1049 21),(R u37 Z1959 37),(R u121 Z2943 121)⟩,⟨⟨Z530,(R Z4054 u42 42),Z530,Z530⟩,(R u57 Z1239 57),(R Z2219 u123 123),Z3372⟩,⟨⟨Z654,(R Z4141 u114 114),Z654,Z654⟩,Z1501,(R Z2408 u63 63),Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3896,(R u65 Z126 65),(R u65 Z126 65)⟩,Z822,Z1810,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z440 65),Z3975,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1081 21),(R u101 Z2000 101),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z554,Z4072,Z554,Z554⟩,Z1313,(R Z2274 u100 100),Z3434⟩,⟨⟨Z708,Z4159,Z708,Z708⟩,Z1536,(R u127 Z2428 127),Z3668⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z3916,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,(R u20 Z897 20),(R u37 Z1880 37),(R u127 Z2840 127)⟩,⟨⟨Z486,Z3998,Z486,Z486⟩,(R u21 Z1130 21),(R Z2060 u100 100),Z3194⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4092,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R Z1366 u28 28) u59 59),Z2333,Z3508⟩,⟨Z757,Z1556,(R Z2485 u128 128),Z3758⟩⟩⟩,⟨⟨⟨⟨Z35,Z3817,Z35,Z35⟩,Z787,(R (R Z1657 u95 95) u128 128),Z2630⟩,⟨⟨(R Z326 u5 5),Z3940,(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z985 u84 84),(R u101 Z1932 101),(R u57 Z2917 57)⟩,⟨⟨Z515,(R Z4039 u42 42),Z515,Z515⟩,Z1216,(R (R Z2191 u44 44) u59 59),Z3319⟩,⟨⟨Z617,Z4127,Z617,Z617⟩,(R Z1444 u84 84),Z2375,Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,Z810,(R (R Z1761 u100 100) u114 114),(R u36 (R u20 Z2663 20) 36)⟩,⟨⟨Z400,Z3961,Z400,Z400⟩,(R u85 Z1060 85),(R u37 Z1969 37),(R u57 Z2948 57)⟩,⟨⟨Z538,Z4058,Z538,Z538⟩,(R u57 Z1251 57),Z2250,Z3390⟩,⟨⟨(R Z668 u69 69),(R Z4145 u114 114),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1512,Z2413,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3901,(R u65 Z130 65),(R u65 Z130 65)⟩,Z830,(R Z1815 u100 100),(R Z2777 u56 56)⟩,⟨⟨(R u65 Z450 65),Z3983,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1103 85),(R u36 Z2018 36),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z558,Z4076,Z558,Z558⟩,Z1326,(R u37 Z2291 37),Z3445⟩,⟨Z720,Z1540,(R u64 Z2445 64),Z3716⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3921,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,Z903,(R u101 Z1889 101),Z2851⟩,⟨⟨Z492,(R Z4002 u114 114),Z492,Z492⟩,(R u21 Z1140 21),(R u121 Z2093 121),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z592,Z4097,Z592,Z592⟩,(R (R Z1390 u95 95) u123 123),Z2345,Z3514⟩,⟨(R Z771 u95 95),Z1565,(R u57 Z2490 57),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3780,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z776 u95 95),(R u64 Z1610 64),Z2567⟩,⟨⟨(R Z270 u5 5),Z3927,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u20 Z941 20),(R u101 Z1896 101),Z2891⟩,⟨⟨Z499,Z4008,Z499,Z499⟩,(R u85 Z1167 85),Z2144,(R (R u127 (R (R Z3262 u95 95) u123 123) 127) u128 128)⟩,⟨⟨Z600,(R Z4115 u42 42),Z600,Z600⟩,Z1423,Z2362,Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,Z792,(R u37 (R u1 Z1678 1) 37),(R Z2645 u123 123)⟩,⟨⟨Z343,Z3946,Z343,Z343⟩,(R u20 Z1001 20),(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨⟨Z520,Z4044,Z520,Z520⟩,Z1224,Z2201,Z3325⟩,⟨⟨Z634,(R Z4133 u114 114),Z634,Z634⟩,(R u21 Z1467 21),Z2383,Z3578⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,Z815,(R u36 Z1773 36),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,⟨⟨Z405,Z3967,Z405,Z405⟩,(R u85 Z1069 85),(R u101 Z1987 101),Z3052⟩,⟨⟨Z544,Z4063,Z544,Z544⟩,(R u121 Z1277 121),Z2259,Z3415⟩,⟨⟨Z695,Z4151,Z695,Z695⟩,Z1519,(R u127 Z2418 127),Z3654⟩⟩,⟨⟨⟨(R u36 (R u20 Z151 20) 36),(R Z3907 u42 42),(R u36 (R u20 Z151 20) 36),(R u36 (R u20 Z151 20) 36)⟩,(R u85 (R u65 Z862 65) 85),(R (R u36 Z1840 36) u44 44),(R Z2802 u114 114)⟩,⟨⟨Z465,Z3988,Z465,Z465⟩,(R u85 Z1108 85),Z2046,Z3158⟩,⟨⟨Z564,Z4084,Z564,Z564⟩,(R Z1339 u122 122),(R u101 Z2311 101),Z3458⟩,⟨Z740,Z1545,Z2465,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,Z780,Z1643,(R Z2615 u59 59)⟩,⟨⟨Z290,(R Z3932 u114 114),Z290,Z290⟩,(R u20 Z946 20),(R u37 Z1906 37),Z2898⟩,⟨⟨Z503,Z4012,Z503,Z503⟩,Z1182,(R Z2166 u122 122),(R u64 Z3280 64)⟩,⟨⟨Z605,(R Z4119 u42 42),Z605,Z605⟩,Z1430,Z2368,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R u65 Z63 65),(R u65 Z63 65)⟩,Z796,(R u101 (R u65 Z1704 65) 101),(R u36 Z2650 36)⟩,⟨⟨(R Z349 u69 69),Z3951,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R u20 Z1015 20) u28 28),(R u101 Z1941 101),(R u121 Z2940 121)⟩,⟨⟨Z525,Z4050,Z525,Z525⟩,(R Z1233 u84 84),Z2211,Z3337⟩,⟨⟨Z647,(R Z4137 u56 56),Z647,Z647⟩,(R u85 Z1493 85),Z2391,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3888,(R u65 Z117 65),(R u65 Z117 65)⟩,Z819,Z1791,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z429,Z3972,Z429,Z429⟩,(R u21 Z1078 21),(R u101 Z1997 101),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z548,Z4069,Z548,Z548⟩,(R Z1310 u28 28),Z2268,Z3427⟩,⟨⟨Z701,Z4156,Z701,Z701⟩,Z1530,(R u127 Z2425 127),Z3661⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3911,(R u20 Z158 20),(R u20 Z158 20)⟩,Z883,(R u37 Z1874 37),(R u127 Z2837 127)⟩,⟨⟨Z476,(R Z3995 u42 42),Z476,Z476⟩,(R u85 Z1112 85),Z2053,(R u64 Z3174 64)⟩,⟨⟨Z576,(R Z4088 u114 114),Z576,Z576⟩,(R (R Z1363 u28 28) u59 59),Z2325,Z3500⟩,⟨Z748,Z1550,(R Z2482 u128 128),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3810,(R u65 Z31 65),(R u65 Z31 65)⟩,Z784,(R (R Z1654 u95 95) u128 128),(R Z2619 u59 59)⟩,⟨⟨(R Z296 u69 69),(R Z3936 u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,Z979,(R u37 Z1912 37),(R Z2910 u128 128)⟩,⟨⟨Z507,Z4035,Z507,Z507⟩,(R u20 Z1194 20),Z2170,(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨Z614,Z4124,Z614,Z614⟩,Z1439,Z2372,Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,Z807,Z1731,(R u36 (R u20 Z2657 20) 36)⟩,⟨⟨Z378,(R Z3957 u56 56),Z378,Z378⟩,(R u21 Z1052 21),(R u37 Z1960 37),(R u121 Z2944 121)⟩,⟨⟨Z531,Z4055,Z531,Z531⟩,(R u57 Z1242 57),(R Z2220 u123 123),Z3375⟩,⟨⟨Z656,(R Z4142 u114 114),Z656,Z656⟩,Z1506,Z2409,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3897,(R u65 Z127 65),(R u65 Z127 65)⟩,Z823,Z1811,Z2753⟩,⟨⟨(R u65 Z443 65),(R Z3977 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1085 21),Z2009,Z3105⟩,⟨⟨Z555,Z4073,Z555,Z555⟩,(R Z1314 u28 28),(R Z2275 u100 100),Z3436⟩,⟨⟨Z709,(R Z4162 u56 56),Z709,Z709⟩,Z1537,Z2430,Z3670⟩⟩,⟨⟨⟨Z172,Z3918,Z172,Z172⟩,(R u20 Z898 20),(R u37 Z1882 37),(R u127 Z2841 127)⟩,⟨⟨Z488,Z3999,Z488,Z488⟩,(R u21 Z1131 21),Z2064,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4093,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1370,Z2339,Z3509⟩,⟨Z759,Z1558,(R Z2486 u128 128),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3818,(R u1 Z36 1),(R u1 Z36 1)⟩,Z788,Z1659,Z2639⟩,⟨⟨Z331,Z3941,Z331,Z331⟩,(R Z986 u84 84),(R u101 Z1933 101),(R u57 Z2918 57)⟩,⟨⟨Z516,Z4040,Z516,Z516⟩,Z1217,(R (R Z2193 u44 44) u59 59),Z3321⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,(R Z1445 u84 84),Z2376,Z3570⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,Z811,(R (R Z1762 u100 100) u114 114),(R u36 (R u20 Z2667 20) 36)⟩,⟨⟨Z401,Z3962,Z401,Z401⟩,(R u85 Z1062 85),(R u37 Z1970 37),(R u57 Z2950 57)⟩,⟨⟨Z539,Z4059,Z539,Z539⟩,(R u121 Z1265 121),Z2252,Z3397⟩,⟨⟨(R Z669 u69 69),(R Z4146 u114 114),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1513,(R u127 Z2414 127),Z3644⟩⟩,⟨⟨⟨Z141,Z3902,Z141,Z141⟩,(R u21 (R u1 Z836 1) 21),(R u36 Z1819 36),Z2793⟩,⟨⟨Z455,Z3984,Z455,Z455⟩,(R u85 Z1104 85),(R u36 Z2022 36),(R u121 Z3137 121)⟩,⟨⟨Z559,Z4077,Z559,Z559⟩,Z1328,(R u37 Z2296 37),Z3446⟩,⟨Z721,Z1541,(R u64 Z2449 64),Z3718⟩⟩,⟨⟨⟨Z247,Z3923,Z247,Z247⟩,Z926,(R u101 Z1890 101),(R u127 Z2852 127)⟩,⟨⟨Z495,Z4003,Z495,Z495⟩,(R u21 Z1142 21),(R u121 Z2096 121),(R u127 Z3251 127)⟩,⟨⟨Z594,Z4098,Z594,Z594⟩,(R Z1391 u123 123),Z2356,Z3515⟩,⟨Z772,Z1570,(R Z2537 u114 114),Z3764⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
