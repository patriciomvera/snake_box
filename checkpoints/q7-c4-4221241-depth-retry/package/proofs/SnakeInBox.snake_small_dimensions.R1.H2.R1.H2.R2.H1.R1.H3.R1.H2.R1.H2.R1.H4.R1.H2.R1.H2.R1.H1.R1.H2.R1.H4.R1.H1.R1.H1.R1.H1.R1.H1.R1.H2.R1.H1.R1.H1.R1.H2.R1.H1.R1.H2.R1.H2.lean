import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2751070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912449571) (lf 57349) (lf 57349)) (lf 1859747) (lf 132505178579145) (lf 1720444884832075870)) (node (node (lf 110511187370117) (lf 17047576702) (lf 110511187370117) (lf 110511187370117)) (lf 1387141674136125460) (lf 53332555702301) (lf 3375401)) (node (lf 17044108140563) (lf 105015642808479) (lf 1153045214430625952) (lf 3440993)) (node (lf 18143888236565) (lf 1044949476249731208) (lf 141303419363537) (lf 85772107743256))) (node (node (node (lf 1409359877) (lf 13087719478) (lf 1409359877) (lf 1409359877)) (lf 127005875364007) (lf 1728659) (lf 17249067249)) (node (lf 113810124972175) (lf 105015777091735) (lf 1826911) (lf 3522869)) (node (lf 10268893319) (lf 1630403) (lf 131407277777095) (lf 3539303)) (node (lf 8117414157133615939732) (lf 1679437) (lf 13651140118577370775602) (lf 86871887822876))) (node (node (node (lf 13221798021) (lf 1925187) (lf 13221798021) (lf 13221798021)) (lf 1433763) (lf 14094483606) (lf 3326211)) (node (lf 10403094675) (lf 8254873627) (lf 123710025097375) (lf 3547567)) (node (lf 10330573015638421454856) (lf 56629748359175) (lf 909419) (lf 3219847)) (node (lf 8191075032088930599054) (lf 8707854109071898083468) (lf 17181769912) (lf 10940039198))) (node (node (node (lf 11208417415) (lf 126458870415456) (lf 11208417415) (lf 11208417415)) (lf 12819226767) (lf 16846151899) (lf 3277079)) (node (lf 1677893637) (lf 11658900734477227950108) (lf 12986944728738600517664) (lf 3211601)) (node (lf 50029859676187) (lf 12101460473106039095364) (lf 69826438291535) (lf 10470162460)) (node (lf 88521357598865) (lf 16040845519) (lf 1711436586065690716) (lf 12215148598)))) (node (node (node (node (lf 1106053) (lf 100067638165556) (lf 1106053) (lf 1106053)) (lf 303109) (lf 132505178579089) (lf 141304358887647)) (node (lf 900803497552822404) (lf 103916265447603) (lf 8389369885) (lf 3522857)) (node (lf 30238247673863) (lf 860289795624386718) (lf 7315431461) (lf 3539297)) (node (lf 51131384569877) (lf 876623) (lf 1153054011731804368) (lf 98966247473176))) (node (node (node (lf 2483200005) (lf 12214689846) (lf 2483200005) (lf 2483200005)) (lf 1035923583015338118) (lf 6241689621) (lf 17249050849)) (node (lf 720655664502898824) (lf 855785096552530070) (lf 53332689936415) (lf 3473719)) (node (lf 12282159251) (lf 5167980613) (lf 1071984270166999238) (lf 3342701)) (node (lf 1302559) (lf 5436448781) (lf 1859795) (lf 100066027552796))) (node (node (node (lf 2617319431) (lf 1966275) (lf 2617319431) (lf 2617319431)) (lf 1925307) (lf 6510288921) (lf 3457285)) (node (lf 12013756563) (lf 12819325083) (lf 140202699612319) (lf 3375433)) (node (lf 101715631349911) (lf 127007486189767) (lf 1958123) (lf 3441021)) (node (lf 8191210140077751713934) (lf 7449747535) (lf 8389615675) (lf 13087522846))) (node (node (node (lf 1677795335) (lf 138553498501216) (lf 1677795335) (lf 1677795335)) (lf 3691421747) (lf 9224371956933029675162) (lf 3424537)) (node (lf 3556941829) (lf 103915996946589) (lf 123710025212113) (lf 3375445)) (node (lf 87421711769747) (lf 12101460473106039078920) (lf 132507192058063) (lf 12080775220)) (node (lf 123705863938201) (lf 1712209) (lf 1711436585126035516) (lf 1597603)))) (node (node (node (node (lf 1204359) (lf 123157382692916) (lf 1204359) (lf 1204359)) (lf 94569074278532) (lf 132506252353681) (lf 1153061709118554334)) (node (lf 95117487743109) (lf 846776247694688404) (lf 139103322218701) (lf 3260715)) (node (lf 10256632915856606773254) (lf 1144019320927797406) (lf 195720318058532) (lf 3457381)) (node (lf 121506840682651) (lf 1679555) (lf 974931) (lf 109961363914776))) (node (node (node (lf 9463472261) (lf 139650191573046) (lf 9463472261) (lf 9463472261)) (lf 303113) (lf 1531274456344330260) (lf 3162371)) (node (lf 936836693155233928) (lf 101717107974297) (lf 12913153249393756454942) (lf 3522875)) (node (lf 12282159239) (lf 4899512325) (lf 1071983720075411622) (lf 3342703)) (node (lf 122606352326811) (lf 7315496973) (lf 8523800679) (lf 123155772080156))) (node (node (node (lf 4764917767) (lf 17047249022) (lf 4764917767) (lf 4764917767)) (lf 15906218149) (lf 6376104027) (lf 3383707)) (node (lf 15944596496403) (lf 1548349) (lf 140202699514015) (lf 3490121)) (node (lf 720660063086346376) (lf 15503843527) (lf 8389501005) (lf 3359103)) (node (lf 6509830175) (lf 7449862223) (lf 17114833147) (lf 10604077086))) (node (node (node (lf 40133852209157) (lf 16108011622) (lf 40133852209157) (lf 40133852209157)) (lf 3691405331) (lf 53332555816989) (lf 3277083)) (node (lf 99516339626131) (lf 851282596235411612) (lf 141302345490593) (lf 3490133)) (node (lf 102815008776339) (lf 128107132035271) (lf 132507191861423) (lf 13422952520)) (node (lf 1335331) (lf 1513262256791076940) (lf 1153060609606910140) (lf 15033720928)))) (node (node (node (node (lf 1597587) (lf 16107601972) (lf 1597587) (lf 1597587)) (lf 6912663591) (lf 1728595) (lf 1148555359906676926)) (node (lf 148439304364038) (lf 1396180759362289702) (lf 1135030266232520908) (lf 3391797)) (node (lf 87421443301511) (lf 581699) (lf 13208364209366475784230) (lf 3408231)) (node (lf 121506840682645) (lf 1925327) (lf 1007667) (lf 15771828248))) (node (node (node (lf 11074117765) (lf 15033983072) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 14161600663) (lf 3227907)) (node (lf 3422740499) (lf 101717040857240) (lf 15101321423) (lf 3408193)) (node (lf 18143619768329) (lf 109964384813188) (lf 16175145161) (lf 3539315)) (node (lf 122606218076311) (lf 14832738501) (lf 2097384) (lf 16107405340))) (node (node (node (lf 11208302727) (lf 15772221512) (lf 11208302727) (lf 11208302727)) (lf 1062952877763625100) (lf 14967087323) (lf 3293455)) (node (lf 15944596496389) (lf 4094074909) (lf 53332690051105) (lf 3244363)) (node (lf 828750302635262088) (lf 1646665) (lf 132507057627309) (lf 3473791)) (node (lf 6509830169) (lf 16040730831) (lf 17114816699) (lf 139648580960286))) (node (node (node (lf 110510650499207) (lf 1966315) (lf 110510650499207) (lf 110510650499207)) (lf 12282388627) (lf 6510321741) (lf 3522845)) (node (lf 99516339626117) (lf 1135011022027194524) (lf 1013431976714698912) (lf 3211615)) (node (lf 981886983952629915) (lf 1044949476249747652) (lf 9372026984762365821102) (lf 1925264)) (node (lf 811043) (lf 132506252353743) (lf 2089087) (lf 1335403))))) (node (node (node (node (node (lf 548871) (lf 16912769148) (lf 548871) (lf 548871)) (lf 1351717) (lf 114912724066449) (lf 1720444884563640414)) (node (node (lf 110511187435657) (lf 16913399932) (lf 110511187435657) (lf 110511187435657)) (lf 1387137825643986964) (lf 68725987057693) (lf 3408169)) (node (lf 30238247673875) (lf 140200551833775) (lf 1859683) (lf 3473761)) (node (lf 51129505521691) (lf 745549) (lf 1153054011731837160) (lf 86871619387416))) (node (node (node (lf 2483101701) (lf 109963377180726) (lf 2483101701) (lf 2483101701)) (lf 127005338427527) (lf 5570600981) (lf 17249067233)) (node (lf 113811198713999) (lf 101717107859607) (lf 69825498701915) (lf 3359031)) (node (lf 12282175639) (lf 1728707) (lf 128108608413863) (lf 3178861)) (node (lf 8117414157133615939724) (lf 5436448837) (lf 2056419) (lf 10469269532))) (node (node (node (lf 7231862348606289805445) (lf 1597547) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532079) (lf 14899789974) (lf 3350935)) (node (lf 12013707411) (lf 11585104750433446281242) (lf 140202833862815) (lf 3211591)) (node (lf 10330573015638421438472) (lf 12027628456416746422278) (lf 876643) (lf 3375485)) (node (lf 8191210140627843104918) (lf 1695823) (lf 2056315) (lf 98966650126366))) (node (node (node (lf 13355901063) (lf 15033262176) (lf 13355901063) (lf 13355901063)) (lf 16040583343) (lf 14967070875) (lf 3326231)) (node (lf 3556974613) (lf 103916399665309) (lf 12986944728738600452128) (lf 3244369)) (node (lf 10404224882845128286226) (lf 99135164195684672269221896) (lf 1648378493627318350) (lf 10604380190)) (node (lf 123705863954585) (lf 14966972559) (lf 1711436586065690684) (lf 548899)))) (node (node (node (node (lf 1204357) (lf 12080144436) (lf 1204357) (lf 1204357)) (lf 3557072901) (lf 132506252353737) (lf 141304358887615)) (node (lf 147339658502148) (lf 846777897163571364) (lf 139103322218715) (lf 3162411)) (node (lf 30238650327059) (lf 1144019321196298414) (lf 195720318304324) (lf 3375461)) (node (lf 85837127663781805736280084) (lf 745539) (lf 1153054011597586640) (lf 100065759117336))) (node (node (node (lf 4630683653) (lf 15772074038) (lf 4630683653) (lf 4630683653)) (lf 319525) (lf 1531274456747098180) (lf 141304224686305)) (node (lf 7674566190327676371080) (lf 828762948696850582) (lf 69825498701855) (lf 3506487)) (node (lf 100615985488007) (lf 5167980613) (lf 1071984270166999206) (lf 3211631)) (node (lf 10551960966121102983190) (lf 7315497029) (lf 1859763) (lf 10469531676))) (node (node (node (lf 4764803079) (lf 16912449603) (lf 4764803079) (lf 4764803079)) (lf 1053944579064430754) (lf 5973286937) (lf 3482023)) (node (lf 14161240211) (lf 12550824091) (lf 17114587343) (lf 3408201)) (node (lf 101715094462601) (lf 15503794375) (lf 1925347) (lf 3473789)) (node (lf 1318945) (lf 5436465167) (lf 8523833435) (lf 109961766567966))) (node (node (node (lf 40133852209159) (lf 139653010145376) (lf 40133852209159) (lf 40133852209159)) (lf 3959857203) (lf 1810525) (lf 3473689)) (node (lf 83417800140907063963435012) (lf 139100905971885) (lf 141302345490653) (lf 3391829)) (node (lf 102815008792731) (lf 114912455614661) (lf 132507192058031) (lf 12214992950)) (node (lf 123705863938193) (lf 53331750412361) (lf 141304224768189) (lf 13422362659)))) (node (node (node (node (lf 1335431) (lf 126455917625396) (lf 1335431) (lf 1335431)) (lf 98967120789636) (lf 8855446076609906966728) (lf 1153061709118554302)) (node (lf 95118293082253) (lf 846777897163456660) (lf 123709890863261) (lf 3309867)) (node (lf 87421443301523) (lf 21475328032) (lf 1892455) (lf 3506533)) (node (lf 86322065875085) (lf 1794253) (lf 974899) (lf 123155503644696))) (node (node (node (lf 10000343173) (lf 13422362691) (lf 10000343173) (lf 10000343173)) (lf 162730271342600) (lf 1531274456746983444) (lf 3187075)) (node (lf 936836693155217544) (lf 12416639157) (lf 12913288357382577569822) (lf 3277117)) (node (lf 6715326495144419672198) (lf 630853) (lf 16175145191) (lf 3482023)) (node (lf 105014166282391) (lf 14027432133) (lf 8523800631) (lf 126454307012636))) (node (node (node (lf 4765048839) (lf 123158724870216) (lf 4765048839) (lf 4765048839)) (lf 12684992653) (lf 6376087579) (lf 3178765)) (node (lf 1677893651) (lf 4094124085) (lf 9371954918371161129118) (lf 3539273)) (node (lf 828750302635278484) (lf 13893165191) (lf 1639378441399517260) (lf 3383707)) (node (lf 2214830105) (lf 7449731087) (lf 16980599003) (lf 15771877406))) (node (node (node (lf 4899020805) (lf 138553901154406) (lf 4899020805) (lf 4899020805)) (lf 12282405043) (lf 8389369947) (lf 3293467)) (node (lf 86321931657349) (lf 1135011022429913260) (lf 141302345474257) (lf 3539285)) (node (lf 120407194820755) (lf 114912455614601) (lf 140203773452495) (lf 15033565280)) (node (lf 303139) (lf 123709085573321) (lf 1153060609606779068) (lf 15435874339)))) (node (node (node (node (lf 873787397950718084) (lf 138550545711156) (lf 873787397950718084) (lf 873787397950718084)) (lf 6912532487) (lf 745555) (lf 17249067261)) (node (lf 87420906365063) (lf 1396180759362289686) (lf 1008927827197264028) (lf 3424565)) (node (lf 100615985504407) (lf 680003) (lf 13208400238163494748198) (lf 3424615)) (node (lf 103914654638221) (lf 1794243) (lf 811091) (lf 16107372568))) (node (node (node (lf 13221601413) (lf 15435874371) (lf 13221601413) (lf 13221601413)) (lf 1417379) (lf 14966907031) (lf 3252619)) (node (lf 5570224147) (lf 1531963) (lf 17114603743) (lf 3440961)) (node (lf 10330320810210796666888) (lf 112163408068740) (lf 131957033582792) (lf 3252619)) (node (lf 105014032031887) (lf 13758931085) (lf 17181769912) (lf 138548935098396))) (node (node (node (lf 13355786375) (lf 16107765832) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 14832853203) (lf 3391763)) (node (lf 29139004497941) (lf 8389107765) (lf 53332689952801) (lf 3293515)) (node (lf 1269787) (lf 48933166964805) (lf 139104127393965) (lf 3506559)) (node (lf 88521357631641) (lf 14966972615) (lf 9372081034554964132026) (lf 12080021539))) (node (node (node (lf 110511187370119) (lf 16912449643) (lf 110511187370119) (lf 110511187370119)) (lf 6863008549520194945170) (lf 8389402717) (lf 3359007)) (node (lf 702645114753925252) (lf 105015911309471) (lf 1153045214564941984) (lf 3318163)) (node (lf 981886983818403986) (lf 936859236700815496) (lf 9372022478413690945710) (lf 1966224)) (node (lf 1351843) (lf 123709085573265) (lf 14093884496544902529118) (lf 1925283))))) (node (node (node (node (node (lf 548883) (lf 17046683683) (lf 548883) (lf 548883)) (lf 3557072901) (lf 132506252353741) (lf 14093884496544902529118)) (node (node (lf 684626317392527492) (lf 17047617662) (lf 684626317392527492) (lf 684626317392527492)) (lf 11363464594523139899412) (lf 8389369933) (lf 3457321)) (node (lf 17044108140551) (lf 140200551833759) (lf 843875) (lf 3490145)) (node (lf 51129237069845) (lf 647235) (lf 1085498367919587536) (lf 10200834072))) (node (node (node (lf 4630585349) (lf 123157516910646) (lf 4630585349) (lf 4630585349)) (lf 127005875298439) (lf 6241853509) (lf 141304358904033)) (node (lf 113810124955783) (lf 105015642841255) (lf 53332690034719) (lf 3408183)) (node (lf 100615985488019) (lf 1859779) (lf 127008828350631) (lf 3244397)) (node (lf 8117414155484147122316) (lf 6241787981) (lf 2056403) (lf 10940022812))) (node (node (node (lf 1105927) (lf 1925315) (lf 1105927) (lf 1105927)) (lf 1925295) (lf 122059885166742) (lf 3416479)) (node (lf 10403111059) (lf 12819341499) (lf 17114587355) (lf 3227975)) (node (lf 88520954929301) (lf 12027736546106338197510) (lf 1007723) (lf 3391869)) (node (lf 8191210140627843104910) (lf 5436465223) (lf 8523849851) (lf 100066161770526))) (node (node (node (lf 13356032135) (lf 15772418144) (lf 13356032135) (lf 13356032135)) (lf 16040452239) (lf 14698569883) (lf 3375385)) (node (lf 29139004465157) (lf 139100906021045) (lf 12986944728738332016672) (lf 3293521)) (node (lf 10404369013426366930962) (lf 12101460469257547055112) (lf 1648386740300103758) (lf 1179683)) (node (lf 123705863954577) (lf 16040714383) (lf 1711436586065559612) (lf 1597475)))) (node (node (node (node (lf 1335429) (lf 13087703092) (lf 1335429) (lf 1335429)) (lf 99517413499013) (lf 123709085524113) (lf 141304358756543)) (node (lf 147339658625037) (lf 846777897163571348) (lf 123709890977949) (lf 3195179)) (node (lf 30238650327047) (lf 1144019321196298398) (lf 195720318304292) (lf 3391845)) (node (lf 85837127663781805736230924) (lf 12175328519692063703106) (lf 1007735) (lf 10201096216))) (node (node (node (lf 4630814725) (lf 16107618358) (lf 4630814725) (lf 4630814725)) (lf 2617548809) (lf 1531274456747098132) (lf 17248952545)) (node (lf 936828446616682632) (lf 855785096552431766) (lf 69825364451359) (lf 3522871)) (node (lf 10671546503) (lf 598085) (lf 1044962122311188646) (lf 3285391)) (node (lf 10551960966121102950414) (lf 5167947789) (lf 1728691) (lf 13087506460))) (node (node (node (lf 2617368583) (lf 16913031292) (lf 2617368583) (lf 2617368583)) (lf 12684992677) (lf 53332287234073) (lf 3514795)) (node (lf 7748434236364146507923) (lf 16845856923) (lf 14966972575) (lf 3424585)) (node (lf 88520954912905) (lf 13490512007) (lf 2056427) (lf 3506557)) (node (lf 2214846493) (lf 6375989319) (lf 8523833403) (lf 123155906297886))) (node (node (node (lf 4899020807) (lf 15435915366) (lf 4899020807) (lf 4899020807)) (lf 3557187603) (lf 6510321755) (lf 3490073)) (node (lf 86321931657363) (lf 139100905971869) (lf 123710025212065) (lf 3424597)) (node (lf 120407194837147) (lf 128106595147973) (lf 140203907735759) (lf 1179715)) (node (lf 123705863905425) (lf 53331750395977) (lf 139104127525053) (lf 13423108168)))) (node (node (node (node (lf 1597575) (lf 12080472116) (lf 1597575) (lf 1597575)) (lf 1368103) (lf 8855378520966094717072) (lf 1153061709118423230)) (node (lf 112710479126669) (lf 1499191) (lf 139103322218653) (lf 3326251)) (node (lf 100615582834835) (lf 1597507) (lf 13208400242012121219142) (lf 3539301)) (node (lf 121506572230805) (lf 1695939) (lf 1007715) (lf 126454038577176))) (node (node (node (lf 11074084997) (lf 13423370312) (lf 11074084997) (lf 11074084997)) (lf 876603) (lf 14967005383) (lf 3195139)) (node (lf 1543675923) (lf 12416639129) (lf 15101321435) (lf 3350935)) (node (lf 1253401) (lf 565253) (lf 132506789404873) (lf 3359091)) (node (lf 122608365609119) (lf 14832771277) (lf 7986798647) (lf 10469859356))) (node (node (node (lf 9597689991) (lf 126457259802696) (lf 9597689991) (lf 9597689991)) (lf 15906349229) (lf 8255135771) (lf 3244301)) (node (lf 29139004465171) (lf 4094124061) (lf 1843297) (lf 3162443)) (node (lf 828746454143238280) (lf 15503777927) (lf 139104396091597) (lf 3408255)) (node (lf 53328528777241) (lf 14027448519) (lf 16980598971) (lf 16107421726))) (node (node (node (lf 4899151881) (lf 139653412798566) (lf 4899151881) (lf 4899151881)) (lf 12550840499) (lf 6241869853) (lf 3440925)) (node (lf 99516339658901) (lf 1135011022429913244) (lf 123709890896033) (lf 3359067)) (node (lf 837756402579759250) (lf 128106595147913) (lf 9372026984762366017710) (lf 15436218470)) (node (lf 319523) (lf 132505178595529) (lf 1139548160517701820) (lf 15436374118)))) (node (node (node (node (lf 1089541) (lf 139650057355316) (lf 1089541) (lf 1089541)) (lf 56628540137479) (lf 679955) (lf 141304359002353)) (node (lf 113809185431687) (lf 11437512780695877238806) (lf 1135030266232520860) (lf 3473717)) (node (lf 10671562903) (lf 811075) (lf 13208400242012120989734) (lf 3457383)) (node (lf 6936696433977169445004) (lf 1925339) (lf 811059) (lf 138548666662936))) (node (node (node (lf 11074183301) (lf 15436636262) (lf 11074183301) (lf 11074183301)) (lf 1532077) (lf 14899888326) (lf 3260675)) (node (lf 82814444134824463330082835) (lf 4094124059) (lf 15101321375) (lf 3506497)) (node (lf 10330573015638421454868) (lf 1630279) (lf 1925227) (lf 3449251)) (node (lf 122608365592719) (lf 15906611405) (lf 2097336) (lf 139648446742556))) (node (node (node (lf 11208351879) (lf 138551887888456) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 14832853147) (lf 3490067)) (node (lf 1946361877) (lf 8389107741) (lf 12986944728738600517712) (lf 3342667)) (node (lf 17044376608787) (lf 44535120453641) (lf 1080994218401956012) (lf 3539327)) (node (lf 88521357631633) (lf 16040714439) (lf 2072701) (lf 12080930868))) (node (node (node (lf 84122371432581) (lf 16913358972) (lf 84122371432581) (lf 84122371432581)) (lf 1482805) (lf 6510321693) (lf 3490079)) (node (lf 810733704834072708) (lf 140200551866551) (lf 9445746397716005126304) (lf 3375457)) (node (lf 981886983952621714) (lf 1044945627757707400) (lf 132507192107241) (lf 16912613500)) (node (lf 1368227) (lf 132505178595473) (lf 1720444884832141422) (lf 1966115))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046986878) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 434213) (lf 123709085556881) (lf 141304358985951)) (node (node (lf 900799099506311300) (lf 139654889193596) (lf 900799099506311300) (lf 900799099506311300)) (lf 1387141674136010772) (lf 6241755165) (lf 3506473)) (node (lf 30238650343447) (lf 140200551768223) (lf 1053968771877191842) (lf 3514795)) (node (lf 51129505521685) (lf 745551) (lf 1153054011731837136) (lf 10939990040))) (node (node (node (lf 4630618117) (lf 126456051843126) (lf 4630618117) (lf 4630618117)) (lf 819750800901554310) (lf 6241853461) (lf 17249050865)) (node (lf 927837191354310790) (lf 855785096552530086) (lf 69825498701903) (lf 3424567)) (node (lf 10671546515) (lf 1613893) (lf 131407143297191) (lf 3309933)) (node (lf 8117414157133615890572) (lf 7315529805) (lf 2056371) (lf 98966515908636))) (node (node (node (lf 1543577607) (lf 1966147) (lf 1543577607) (lf 1543577607)) (lf 1532067) (lf 6510288969) (lf 3449251)) (node (lf 12013723795) (lf 12685107355) (lf 14967070879) (lf 3342663)) (node (lf 101715094462613) (lf 13893181639) (lf 1941739) (lf 3416479)) (node (lf 8191210140627843072142) (lf 6376005711) (lf 8389615707) (lf 10603749406))) (node (node (node (lf 1122313) (lf 16107962464) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 16846119067) (lf 3408153)) (node (lf 3557007381) (lf 139100906021021) (lf 12986944727638820388896) (lf 3342673)) (node (lf 10404369013426501148690) (lf 12101460473106039095304) (lf 140203907735783) (lf 1335440)) (node (lf 88521223381137) (lf 8781650092566125265038) (lf 14020088513050138345532) (lf 1335363)))) (node (node (node (node (lf 1597573) (lf 109963242962996) (lf 1597573) (lf 1597573)) (lf 98967590576290) (lf 132505178546321) (lf 140203773386943)) (node (lf 86321394720901) (lf 828761849185206420) (lf 139103053766813) (lf 3244331)) (node (lf 10256524826167014998022) (lf 1144019321196232862) (lf 195719646969892) (lf 3424613)) (node (lf 103914654638235) (lf 1695949) (lf 974947) (lf 13087473688))) (node (node (node (lf 78582687194285503361908741) (lf 138550679928886) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 319497) (lf 1531272257321074708) (lf 1157564759124345056)) (node (lf 936836693155233932) (lf 855784546461073558) (lf 69825364353055) (lf 3359035)) (node (lf 12282224791) (lf 4899512325) (lf 1071984270166769830) (lf 3309935)) (node (lf 88521357615255) (lf 7315628109) (lf 137454121795762) (lf 109961632350236))) (node (node (node (lf 2617434119) (lf 17046683715) (lf 2617434119) (lf 2617434119)) (lf 11611185293) (lf 1794139) (lf 3547567)) (node (lf 1220629) (lf 9224227824150620029082) (lf 17114587295) (lf 3457353)) (node (lf 6789122479188201341064) (lf 127007083520135) (lf 1941613) (lf 3539325)) (node (lf 2214846489) (lf 7449731143) (lf 8255135803) (lf 126454441230366))) (node (node (node (lf 1677795333) (lf 15772467302) (lf 1677795333) (lf 1677795333)) (lf 3959873587) (lf 68725987057755) (lf 3522841)) (node (lf 99516071190675) (lf 139100905906333) (lf 141302345490641) (lf 3473749)) (node (lf 120409073885339) (lf 110514274869385) (lf 140203907735727) (lf 1597584)) (node (lf 725166411895472272) (lf 1513254010252525640) (lf 1153060609606910172) (lf 15033172003)))) (node (node (node (node (lf 1335443) (lf 15772057652) (lf 1335443) (lf 1335443)) (lf 3691307015) (lf 8855446076609906966672) (lf 1153061708313116862)) (node (lf 112710479093893) (lf 1396146124410372118) (lf 139103053652125) (lf 3375413)) (node (lf 10268893331) (lf 565315) (lf 13208400242012121219110) (lf 3359079)) (node (lf 121506572230797) (lf 1794255) (lf 1007699) (lf 10201423896))) (node (node (node (lf 13221568645) (lf 15033172035) (lf 13221568645) (lf 13221568645)) (lf 163834346553378) (lf 14967005335) (lf 3219847)) (node (lf 1812127763) (lf 12416622745) (lf 140202833862875) (lf 3375425)) (node (lf 13745439023113) (lf 112713432342661) (lf 15638257865) (lf 3391859)) (node (lf 105014032031895) (lf 15906513101) (lf 17248886969) (lf 15771861020))) (node (node (node (lf 10134560903) (lf 13422649416) (lf 10134560903) (lf 10134560903)) (lf 15906218125) (lf 104576584825608357357961242) (lf 3326221)) (node (lf 3556941843) (lf 8389107771) (lf 53332690051153) (lf 3195211)) (node (lf 828750302635278472) (lf 8486430125394151096454) (lf 139104396091565) (lf 3441023)) (node (lf 6509830173) (lf 14966989007) (lf 17114816731) (lf 138549069316126))) (node (node (node (lf 84122371432583) (lf 1966187) (lf 84122371432583) (lf 84122371432583)) (lf 12148170899) (lf 68725718605853) (lf 3490077)) (node (lf 99516071190661) (lf 1135011022429847708) (lf 1153045214564942032) (lf 3391835)) (node (lf 981871590655615122) (lf 128107132035269) (lf 8855513644349823500462) (lf 1179755)) (node (lf 417827) (lf 114912858284177) (lf 1153060608667254972) (lf 1925155)))) (node (node (node (node (lf 872488965) (lf 12214362166) (lf 872488965) (lf 872488965)) (lf 100617059360903) (lf 1794259) (lf 141304359002337)) (node (lf 96217938927759) (lf 1396180759362191382) (lf 1135028616763637916) (lf 3506485)) (node (lf 100615582834823) (lf 1614019) (lf 128108608643271) (lf 3506535)) (node (lf 8117288054694580748428) (lf 1053962173398220994) (lf 679987) (lf 139648178307096))) (node (node (node (lf 13221666949) (lf 876611) (lf 13221666949) (lf 13221666949)) (lf 1925293) (lf 14899888278) (lf 3293443)) (node (lf 10134659219) (lf 8254890043) (lf 140202833862863) (lf 3522881)) (node (lf 10330573011789929414664) (lf 56630151028807) (lf 893035) (lf 3187075)) (node (lf 7010483411371519295630) (lf 14832738445) (lf 1900728) (lf 10603487262))) (node (node (node (lf 13355835527) (lf 139651399532616) (lf 13355835527) (lf 13355835527)) (lf 16040452263) (lf 14967070931) (lf 3178773)) (node (lf 29138736029701) (lf 68723570810909) (lf 106389051217826615441096736) (lf 3178833)) (node (lf 32437673631771) (lf 48933166964745) (lf 1957999) (lf 10201727000)) (node (lf 123705863954589) (lf 13893165199) (lf 68726792364093) (lf 12214255651))) (node (node (node (lf 110510650499205) (lf 17046683755) (lf 110510650499205) (lf 110510650499205)) (lf 1387141674136125476) (lf 68725987057741) (lf 3522847)) (node (lf 1237015) (lf 140200551866527) (lf 1153045214564843680) (lf 3408225)) (node (lf 1286173) (lf 1044949476249747592) (lf 132507192074449) (lf 17046831230)) (node (lf 1466531) (lf 123709085556937) (lf 1720444884832141406) (lf 1966243))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6a444c1cd0625 0x1c02445c07700fa 0x1384446c6690e7a 0x224613982a8911f) (w 0x16cc449c5c50bfd 0x17842cb842a912b 0x16442cb85fe912f 0x226e3a3870c9133)) (q (w 0x227613480e30501 0x1a8a44fc4cb0879 0x228e33288a18ea6 0x2296134813d0536) (w 0x12ac44a48a781c6 0x22ae3a387449153 0x1bc00348ad8dfe 0x1a3c11b48af80d2))) (q (q (w 0x1c31c863b0d1f 0xefc22c839e9163 0x1842459c19d0342 0xb1c0be48b58b4a) (w 0xa6a45bc19f034e 0x17ba45cc5ff0b32 0x47421f48bb8ba2 0x22fe3a98750917b)) (q (w 0x17942ff88c18e86 0x12e41a384429187 0x74c06e813a918b 0x232606d8280918f) (w 0x207445dc61b1175 0x141428a48cb9036 0x233e3a986e8919b 0x234634d873d0ce9)))) (q (q (q (w 0x1b5a469c7470d71 0x17442f948d58e82 0x23663a986fc91af 0x237627288db8ea2) (w 0x1cd632887350b41 0x16e246fc3070495 0x1cf434d48e18c36 0x2396450869691c7)) (q (w 0xaa2473c59b0a1d 0x1d1c37548e9860a 0xa12476c6ff11d7 0x1c12477c18d11a2) (w 0x23ce35e88f18e0e 0x59a47ac8d30d31 0x1102160c4550582 0x1cf437644558696))) (q (q (w 0x634218867511ef 0x23ee25e843e91f3 0x110a47ec5d10be1 0x240626788ff869a) (w 0x1ada481c7530d6d 0x76c0df49059142 0x242629c85c0920f 0x242e0ed80f50f85)) (q (w 0xa62486c1db0381 0x153c2fa490f8d46 0x19de32686769223 0xe3434986fb0db5) (w 0x9dc1464913846e 0x245e1a6801a922b 0x1a5611b86430d29 0x17ca48cc59d0a1d))))) (q (q (q (q (w 0x133c45e491b85da 0x138c46d8894917b 0x247e0ed8150923b 0xece1be83b306fd) (w 0x1a62331c6430cc5 0x15542fb49218e8e 0x1a7a492c4971247 0xa0c493c6f10e0e)) (q (w 0x24ae1348929885e 0x24b638887330ddd 0x139a497c50f085e 0xd34220493191da) (w 0x24d6176828c9267 0x1d4249bc2fd0495 0x167c21849039206 0x24c42194285850a))) (q (q (w 0x24e638386f09263 0x245a49dc47b0f39 0x76c3e649178642 0x153c2fb493d83d2) (w 0x250625e8442927f 0x1c2c4a1c7530e2d 0x172e2e585fe928b 0x146a4a3c5ad0555)) (q (w 0x174c2344949928a 0x253624884f69297 0x8da4a7c59f085d 0x130c27f46938d26) (w 0x125448d495183c6 0x1f043e4801a92a7 0x2556241818c8f93 0x7f40ff82ab0fc1)))) (q (q (q (w 0x24d6139893492af 0x1d224acc9050625 0x1794140895b91c6 0x257606d848305be) (w 0x17924afc73d0e91 0x258e143896192b6 0x21724b2c08302a1 0x111c4074967888e)) (q (w 0x118430385da92d3 0x9fa4b5c2450486 0x5a4445496d840e 0x25be22387909117) (w 0x179414c88a10e85 0x216a4b8c5c50b66 0xb6c4b8885f0c42 0x1e4423d82b712d2))) (q (q (w 0x1e424b9c44712ce 0x9a42238969056e 0x1e2a4b9c21512e6 0x20224bac7890566) (w 0x25d64ba82b5056e 0x111c3c882b51045 0x111c411497392e6 0x189c223885a92ef)) (q (w 0x1adc189497392e6 0x25ce4b985be92f3 0x25ee07980ed0035 0x148c224834b12e5) (w 0x16cc4ac829892e7 0x25fe469874492fb 0xb6c4b849818626 0x148c4b985b89307)))))) (q (q (q (q (q (w 0x26163a3868292e7 0x9fa4c3c0f302b1 0x75c4be496192c2 0x167c140498985b2) (w 0x72c0e387829317 0x7443c1498d81fe 0xe3446a872a931f 0x1cf436649918ac6)) (q (w 0x18424cac7011327 0x1cf435349978ba2 0xa644cdc7571333 0x1cec31c499d8bfe) (w 0xb94175824a933f 0x1c4cf86d885cb 0xb342ed499f871a 0x268613b85af019a))) (q (q (w 0x1a8a456c8ad0bc9 0x9a413f48d991b2 0x2696139828e9347 0x269e37587470d95) (w 0x26a60b6848f08d1 0x16cc4d5c2690531 0xb9c177824a935b 0x26be103850e85cf)) (q (w 0xc2a4d8c8db0bfd 0x26ce0e381c10592 0x10fa320c6430c81 0x189c3cd4643825e) (w 0x18844c1879e936b 0x166c28549b784d2 0x1bac386842b1373 0x26ee365870d8c8a)))) (q (q (q (w 0xa3417d824d0495 0x26f61398891051e 0x224c25586430f05 0x11ec21584190b22) (w 0x190e3aa86210f3e 0xa3407c80f10035 0x1e244ba878104e6 0xa5416882db05ba)) (q (w 0x1d143228642937f 0x17943a486470dda 0x18843cf85c5137e 0xc84113832d08f6) (w 0x1e744b9806503fa 0x22a44c64643936a 0x1bfc3aa829f09ce 0x17f24c6c5b30d4a))) (q (q (w 0x1a9c32387570ac6 0x16cc4ce8299094e 0x10b419780ea9383 0x27042cf82710856) (w 0x18cc31b865f0e56 0xb7411b868b0d1a 0x1bac3a285e505ae 0x264231bc5c508f6)) (q (w 0x17f41f683eb0946 0x19143aa898d1126 0x1e2c4db85b30c6e 0x190c12e825b0442) (w 0x144c310879f0b8a 0x1e5c3c28973042a 0x26d43ce847b0f1a 0x1bfc27046438f36))))) (q (q (q (q (w 0x24560788914931b 0x24d24dac4650b5d 0xd2c3c849b781f2 0x153c2c246438c86) (w 0x27162f083e91387 0x271e37e874309ba 0x224a4e4c9bf0bc9 0x1d244e449cb8942)) (q (w 0xcb421586ed0c8e 0x272c2c885b30f16 0x1e444e386510ea2 0x1e742e2847b0696) (w 0xc8431086270f3e 0x149c291806503fa 0x1e6c32184a112e6 0x1e244ba88908c87))) (q (q (w 0x166c21749c78f16 0x272e2e985ae9393 0x273623e80e70859 0xae24e7c32d0855) (w 0x1d0c2f249d184fa 0x275629185b893a7 0x23cc18946438c86 0x167c21549d789c2)) (q (w 0x276e4c085e493b3 0xa0447ac8f50625 0xf542ac839e93bb 0x277e19085890b06) (w 0x92a456c8ad09c1 0x25fc2f149e18bb2 0x279638386d093c7 0x50c337c64f0cdd)))) (q (q (q (w 0xcb41a5882293cf 0x3743d349e98866 0x27b61f484e693d7 0x10b24f7c8f70e91) (w 0x1d2437885e50b2e 0x1a6c34f86470c9a 0x18ec31c80068d37 0x243e328890e8de3)) (q (w 0x1a6c4f8c207050d 0x1bb421649f385b6 0xa043a4859f0c8e 0xd8a4fac69b0bca) (w 0x50a4fbc433134e 0x261437549f98cce 0x261619684330466 0x50a4fdc59f0859))) (q (q (w 0x5ac0e1488f911e 0x1bb44ec829893fb 0x1d2432886470d46 0x106421f49ff8e86) (w 0x138421580ff0942 0x1bfc3768a018282 0x1d2432286470cce 0x1d41b24a038e8a)) (q (w 0x179416d880f140b 0x191432386cb0e92 0x281e21586eb0dda 0x27d2504c32d101d) (w 0x13824fac0e305b6 0x10fc32384a10e02 0x281c1b284190d9a 0x203c50482a300ea))))))) (q (q (q (q (q (q (w 0x27d40ec833d0572 0x1c044f64a0788f6 0x1b342a786470b0a 0x1d450183650bc2) (w 0x1cc24f6c47b067a 0x27b2501c2d70d2a 0x139a505c1d90b8a 0x1bfc3a489c5938a)) (q (w 0x1bac37686450c8e 0x280c4e046ed88f6 0x215c3f5882312fa 0x11ec215859f1416) (w 0x27062e281d90dda 0x10fc33280ff0279 0x267435184a10ca2 0x167c21189e90532))) (q (q (w 0x2712211c4190b22 0x27a623d86fd0e86 0x1c39587410c69 0x42425385410ac6) (w 0xa7c2ff85fd03ee 0x208a501c5b30532 0x1d445018a0b865a 0x3844f486510d46)) (q (w 0xc5c211842d01a6 0x281c15986ed1382 0x149c29182150a26 0x11ec1a585c512e6) (w 0x1774317864303b2 0x108e4ea84d50bf2 0x2712376c3ab0bc1 0x191432687450e0a)))) (q (q (q (w 0x270623d86b90d7a 0x16fa4e2c0750f5d 0x9cc14549e98a46 0x1a263278688940f) (w 0xd8a356c64f0d59 0x108c4f44a0d80ea 0x38c13482828847 0x193e32786a0941f)) (q (w 0x139a350c2b31349 0x1a6c14049a5932a 0x27d416d85990d37 0x188440c49f581c6) (w 0xa62509c81d1423 0x1d40a14a158b3a 0x1bac3228667142f 0xa6250cc32d0866))) (q (q (w 0x27bc2164a1b8b32 0x1b2c5024a1d8bc2 0xe3250fc6eb0c8a 0xb8c12546d98db2) (w 0xacc2df4a2185d2 0x10ac2cb85e49447 0x289632286eb0e8a 0x1bac380866b1401)) (q (w 0x1b3c32286470c96 0xcb450286cb0d9a 0x26541b0464780ea 0x76432346cd89ce) (w 0x191e23d862110b6 0x165c44281d913d9 0x1b2c32286eb0856 0x217c196807506ca))))) (q (q (q (q (w 0x149c291833d0c8e 0x108c23d834b12e6 0x220a211c64313aa 0x2212323c61b0c42) (w 0x27b632388870c4e 0xbb448d85a70521 0x289e03a81409403 0x2752514c0670285)) (q (w 0x1d1c3334a2b93da 0x28be0a18a2d8d32 0x8ca518c32d1409 0x28ce50286d30d12) (w 0x1a0a51ac0dd0f5d 0xf41464a379136 0x28ee126828c9473 0x28ce03a832d1465))) (q (q (w 0xa6251ec0e30505 0x41c4534a3f8b66 0x128421f4a418b66 0x291639986ce9487) (w 0x38c4f54a478cd6 0x2926064827a93d7 0xa64525c5990bfd 0x293e3518751149b)) (q (w 0x139437e8a518ca2 0x281a529c5b303b2 0x22342734a558566 0xacc4484a578286) (w 0x296e193842e94b3 0x29762d98107053d 0x216c52fc6270b71 0x28ca530c34b0a46)))) (q (q (q (w 0x189c1598819040e 0xcf410a85b90b7e 0x27da519c9730a46 0x16cc52749f781ba) (w 0x424236899e949f 0x50427080d301c2 0x194433286fd0286 0x294c1f683eb149e)) (q (w 0x228c0a04a6383b2 0x10fc07f829f14cb 0x16cc03a8a630942 0x21dc3fe882d03b2) (w 0x8542dc8627108e 0x298451989730a46 0x298e32184231456 0xa642cc82711405))) (q (q (w 0x1b2432886a30ea2 0x20b419685b3140a 0x16e400e8627108e 0x28cc53184210036) (w 0x144c19e832114c2 0x148c032821503fa 0x190c2118a2b12e6 0x5cc06089a09467)) (q (w 0x72400e801b0842 0x7f412e825b1406 0xa6413885990bf2 0x8542d9829f01fe) (w 0x2686475866682e7 0x89a501c4790855 0x12843eb881b02e6 0x1d445278a5d1356)))))) (q (q (q (q (q (w 0x8540fe85130d46 0x20bc2d9884b10fa 0x18cc318800682e7 0x18ce196885c8c63) (w 0x18cc42e833d1409 0xc840b986510d92 0xd2c4b9852500ca 0x1a8440d41739456)) (q (w 0x8cc06780e30406 0x193433586870286 0x281436786d10c96 0x7640b98075065a) (w 0x21744b98215067a 0x190c2118a330696 0x108e399868482e7 0x193c51e46438cd6))) (q (q (w 0x19362a689e08c97 0x1a1621689a10279 0x1b3e0f981f71479 0x1c4f0c1090281) (w 0x18e631d8639115e 0x1aec31dc73d0cd1 0x22be2e886128cd3 0xa5a469c8d30dd5)) (q (w 0x1ea214bc29f0b26 0x19a40a0429f88fa 0x28ce2e289da9457 0x8ca51ec0df0285) (w 0x19163228683040e 0x194632886a30539 0x25644d54a4f820e 0x298e04980ae94c3)))) (q (q (q (w 0x502533c5990bc9 0x1d43e54a47948e 0x29ae17f861894d3 0xadc40d86271031) (w 0x16e429185bf02e6 0xad42df4a6d8a46 0x5cc15a89e894df 0x29c603e80aa93d3)) (q (w 0xb4413f86450d31 0xe4c22c855d0bea 0x6fc0a884d300ce 0x99c13d8a490186) (w 0x9f40fe82150b5e 0x16cc4ce40c3840e 0x20b434cc2690c8b 0x85406185c3133b))) (q (q (w 0x10d421d84a109aa 0x97412282430472 0x1940fe822704b6 0x267425587d48187) (w 0x45c13d85af0b86 0x9f410a843f023a 0x1c2c4d7427b83fa 0x1a8c34c87530b2a)) (q (w 0x1f544d6832d0956 0x71c4cec82d10b6 0x96c061827b0872 0x7f4113825d0486) (w 0x189c4f6821500ca 0x1ee2061c5b90c36 0x9a44be827b85b2 0x72c4ce882d03b6))))) (q (q (q (q (w 0x189c10a80c313da 0x1d4c34040c38b72 0x148c1a880c2933b 0x27a453681730a4a) (w 0x29ce31385888187 0x542061c34b0185 0x222e08e81bf1116 0x29d60e887d70efa)) (q (w 0x180c27283c90ac5 0x1cac44587d70956 0x1df411b868d0e82 0x25ec53a897d05a6) (w 0x2004032832103fa 0x1bf42d9826910f6 0x1cf43ab86a30ea6 0x1a8e10a89ad0d4e))) (q (q (w 0x1df2353c2691311 0x1eec351888b83ce 0x89c12e825b0d4e 0x20bc03281fd042a) (w 0x144c4b9817313da 0x30e53689e90186 0x1a8e0bd80cb0b5d 0x30e29180c30b71)) (q (w 0x1a9e16f80e70d35 0x7444bdc8f504fd 0x10840bd498985b6 0x7240ed843f083e) (w 0x90c12e825b038e 0x29b603281fd044e 0x260e3e282691305 0x85425089e914da)))) (q (q (q (w 0x29d6061847b02e6 0x1ea253bc6990f89 0x292435389070d32 0x10d44b585af04ce) (w 0x97412d8a7714da 0x7f410a82270486 0x171413e85dd00ca 0x149453a89e908f6)) (q (w 0x1a66061817312e6 0x26d22edc5db0d45 0x176e0ed85db08ce 0x85415a811d1305) (w 0x5cc291847b0b7e 0xc4a34cc6990186 0x18bc16d81d11382 0x149c29185c50d32))) (q (q (w 0x30c2ee897309aa 0x9a410389888d33 0x1ef424186a68d47 0x25ac2d7490783b6) (w 0x6fc0e38a49086a 0x7f40dfc243023a 0x96c12e827d0a4a 0x9a435187d9120e)) (q (w 0x7f415a8831044e 0x17740b9897300ca 0x148c2df86990186 0xe3446a86f88d33) (w 0x29c2483c4b311ab 0x17645354983811e 0x25660e889588bb3 0x1d143a386a5052d)))))))) (q (q (q (q (q (q (q (w 0x170c21f85e501fe 0x89c12d86190b4a 0x29bc41681fd042a 0x26aa3a2c47b05b6) (w 0x262616d88ad0b1a 0x72c0e888b30f41 0x138446c89889167 0x91452482f31166)) (q (w 0x89c2d782390486 0x9a434d86a7019e 0x17740fe8215052a 0x128423d82db04fa) (w 0x7443ea42f38c0e 0x29bc505460789c2 0x1bac2f285970856 0x1bfc38387470e9a))) (q (q (w 0x10d417986070e0a 0x11ec3a284a1099e 0xb6c31080650642 0x148c34c834b06a2) (w 0x5cc4b985270a4a 0xadc2df42f38186 0x6fa293ca11086b 0x1f0c25081c90bb6)) (q (w 0x22a42ff826701fe 0x1a943aa8299052e 0x97412d86370e8e 0x25d42d982270486) (w 0x1940fe8215056a 0x20543ed8817026a 0x6fe2ee881d0b8a 0x16fa2edc8990855)))) (q (q (q (w 0x149c21a880f037e 0x149429185130696 0xbcc061817312e6 0x5ce12682f68187) (w 0x6fe17a823d05f1 0x16e2113c1fd044d 0x16ea061c5230186 0x18b444242f38566)) (q (w 0xbd64ea80c310d6 0xbd4311862110cd 0x214a17ac0c313aa 0x122435342f98896) (w 0x149e3a9870a8a4b 0x181e141859d0a19 0x18de0838a6514b9 0x2c234cc0dd0f51))) (q (q (w 0x1224216469b813e 0x149e29387508d4f 0xc3a375c73d0ead 0xda2382c239047a) (w 0x257c3874745934e 0x236616282f69167 0x29524afc4b90879 0x10f24b9c2731472)) (q (w 0x11024c4c41f096a 0x1dc24d3c1290842 0x1c1c38f49b580ea 0x275626186149383) (w 0x146c368c9c10da1 0x84414549c186ca 0xaaa4f4c23d04ea 0x13da51cc06300ca))))) (q (q (q (q (w 0xf742bc4a65893e 0x29b62b0891294d7 0x8a2538c5370b7d 0x251c1548a7584b6) (w 0x4742214a778b5a 0x29ee02c815694f3 0xaac1548a3914e9 0xa1253ac1230882)) (q (w 0xa1607382df0912 0x29f624883ff0a01 0x21e2387c73d0e1d 0x206253fc8590a72) (w 0x1c1c3894a818a72 0x24b6496850a9507 0x1c6a542c54f0be1 0x233c3a846eb8dd6))) (q (q (w 0x1c76399871c8ea3 0x255a467c4bd09fd 0x29d653a8a878246 0x2a261fc84b909fd) (w 0x2a2e25a848d09f5 0x261a38bc99d0e2d 0x1a7414249878102 0x249c21842858dde)) (q (w 0x1c463998710933b 0x2a360ab803302a5 0xa3c14682c502e5 0x2a3e07a829282e7) (w 0xb3a110c221054d 0xc9c287416b82d6 0xd41494a918a0a 0x17c443e40338066)))) (q (q (q (w 0x2a5602d852c9527 0x1a54bc3b70a01 0x12ec22146418c82 0x2a6e11282aa9533) (w 0xc3a54ec09f038d 0xc0c49b4a9f858a 0x184c12f82a6926f 0xaaa550c5d10606)) (q (w 0x2a8e139889104b6 0x2a7a552c5050a2d 0xa3a54fc8911546 0x12ec21f4a3b9476) (w 0x1afe36086be954f 0x2a7a554c9371121 0x9cc1468aa3137a 0x2ab62e285e49557))) (q (q (w 0x2a861398aa105c9 0x2a2541ca830cd9 0x16f2557c05900ba 0x18b42de4ab18c46) (w 0x4400480fa9567 0x2ade03082a6956b 0x2a1a38dc73d0e35 0x39c353473d852a)) (q (w 0x19fe360867e950f 0x17f255cc11b02a5 0xb743d44abb8b8a 0x15bc3264abd905e) (w 0x23a255fc6170c2a 0x2afa560c2730236 0x17662b385d911be 0x193412582ff0c29)))))) (q (q (q (q (q (w 0xe4127821091bf 0x15242bd403983f6 0x15de2a485768af7 0xd5a2bac5490ae9) (w 0xc9428343578642 0xcee18f833a864b 0x8a219cc31f0671 0x15242bc422983fa)) (q (w 0x15762a3855c8a0f 0x84a108c1fb0421 0x7ec107421383f6 0x15e61658a48841f) (w 0x29aa524c2b11581 0x18b44844a6b8a92 0x154e29f85529213 0xd121a1c3190685))) (q (q (w 0x15042b243458632 0x158e2a085628acb 0x25ca480c12d1201 0x79c4c149738566) (w 0x2b062d985fe9307 0x27a24efc23f13bd 0x73c31b49e9848e 0x29b62a08a6c9587)) (q (w 0x26fa4decaa31379 0xa5453a49bf8f1e 0x2b160f988b094eb 0x1a31fc63f000d) (w 0x18f400346358c6a 0xbe324802e800f 0x2f231ec65b0179 0x1a2c11b40bd8cba)))) (q (q (q (w 0x196e34682368c93 0xb0a11bc691046d 0x1ac4161465d8d5e 0x1a2e36a838c8587) (w 0xe32346c6d70719 0x1b741c646918db6 0x1abe37a8456871b 0x168222bc6f708ad)) (q (w 0x1ce42d046b18e6e 0x19ee3a9867a8b43 0x1aba32ec7530cb9 0x1d1c31e46af8ea6) (w 0x115e3a384568c7b 0xba358c7470d61 0x1c1c336402f8e66 0x19f6383867c8cdb))) (q (q (w 0x19e205ec7070179 0x1b0416146798d82 0x192639f86488587 0x18d2345c73f0d15) (w 0x1d0432d46358e82 0x1a363a0868c8cb7 0x1a360c73b0d89 0x1cb411b40078e5a)) (q (w 0x196637d8658846f 0x1b92339c6fb0ce5 0x1bec31f46c58df6 0x1a4637d86908c7f) (w 0x6a32bc6b50cad 0xe5400d46b5908a 0xc8e191801a872b 0x6a18fc31f0035))))) (q (q (q (q (w 0x210c00d46d58fca 0xc5618a801a8daf 0x6a190c3210035 0xe6c00d43918722) (w 0x1b6e41a801a8737 0x6a36ec84d0035 0x212400d46e590a2 0x1bde410801a8deb)) (q (w 0x6a37dc83d0035 0x20e400d47078f1e 0x1cce406801a8e5b 0x6a39bc76f0035) (w 0x641cf401b8f5a 0x1ce63f4839e8033 0xe7a007c00f073d 0x1fec39c4015802a))) (q (q (w 0x1ad63fd86b4873f 0x15e2192c2010649 0x7c436a457983fe 0x1b5e3fc86d68dab) (w 0x1b6a18ac7e70629 0x200c36e46db8fda 0x1b9640386e48dbb 0x1bda37ac7ff0de9)) (q (w 0x1fd437d46f78fc2 0x1c1e3c387068df7 0x1cca396c7f10e59 0x1d9c39b47338fba) (w 0x6e3d2801a8e6f 0x181a39cc787137d 0x246413f4607840e 0xb6c3dd473b840e)))) (q (q (q (w 0xd4108473f85b2 0x1cea3a0c28f1476 0x17ca39dc9211136 0xaa23a3c55d04aa) (w 0xeac4894753926e 0x1d9e286850f0a7e 0x265c30a82630611 0xcb442f476f8ba2)) (q (w 0xb6c16e87a68f1f 0x1d1e3a385ee8f5b 0x14323f2c3f909ed 0xaaa3f4c69d0e22) (w 0x203609887fb955e 0xa2a410c2610151 0xe40d3403d807a 0x106c4cf48358526))) (q (q (w 0x3742194839883a 0x11f406e8930907b 0x21164d084329087 0x11f406e88498286) (w 0x21464d28368909b 0x166c14982030a1d 0x226c219842b019e 0x253c140491991d6)) (q (w 0x22c24a7c92111d6 0x174430a49a58436 0x2b1e08186f0937f 0x172a564c3e9015d) (w 0x169c2fa45cb8946 0x254148855d1597 0x2b360d380390126 0xa5a567c5a50881))))))) (q (q (q (q (q (q (w 0x8645524ad1845e 0x2b5625284e095a7 0x22c20b5c27502d5 0x8cc14c820904de) (w 0x131c20f89a895af 0x49c06649a98ba6 0x3c40b482770842 0x11f406e842c819b)) (q (w 0x444003866095b3 0x34c08486408223 0x2b6e0a1814101c2 0x2b7608180d30279) (w 0x2b6c03780690c81 0x236c2704adf95ba 0x11b425185cb11b7 0x40c138829a95c3))) (q (q (w 0x2b96236842a95c7 0x11b4573c4a309c1 0x2bae26789be95d3 0x4f256ac46d15a9) (w 0x1572576c0d30202 0x22642164aef877a 0x1bfc37e88eb117e 0x2bce2358af189c2)) (q (w 0x10b42cf85910535 0x199c33288eb1142 0xa4257ac107027a 0xa4257bc0f9041a) (w 0x17ca57cc0cf0406 0x8dc3594afb8baa 0x11c457342e185c2 0x1ace267843c88e3)))) (q (q (q (w 0x34608180d10279 0x1414573c2190a35 0x2bfe255860295fb 0x227a580c3bd0be5) (w 0x16c428a4b03868e 0x1d41968368960b 0x3c00a86e4960f 0x1fc0594b099102)) (q (w 0xcd40174b0b811e 0x2c36104806f01c2 0x2c3e03481050281 0xa6a563c109158d) (w 0x4b447f4b11820e 0x1d7433f81aa91ff 0x22e645f88b89627 0x2c5638486fd0d5a))) (q (q (w 0x21ea58bc47b09cd 0x2c6629f85450bc6 0x24ca58dc5450bc1 0x17242f24933825a) (w 0xc6c18b842a963b 0x20b456f838c963f 0x13c1194b2190ee 0x1a2433780690282)) (q (w 0x1a2c39185529647 0x2c9e29f83a7164b 0x8ca592c53f1649 0xac2884b298406) (w 0x1b7e34586de9657 0x18744cb4b2d87de 0x209c4188567165f 0xc5c5024b31905a))))) (q (q (q (q (w 0x150c2864b338632 0x2cde30e89be966b 0x2c6a59cc59d0a35 0x7cc1194b1b8a7e) (w 0xccc3864b3b83ea 0xb5c58e4b3d8aa2 0x2cc6598882e963b 0x50a028c0510a35)) (q (w 0x20e259fc06f01c2 0x2c7c21684330666 0xf341e885149683 0x50405a86409687) (w 0x2d1611882090286 0x1852028c04f00a1 0xe9c2a94b47899e 0x2d2e282850a9693))) (q (q (w 0x18d2595c2091655 0x2d3658781410202 0xe0e1c3838307dd 0x3c00a80190ded) (w 0x1b6406986f0870f 0xa442d385f2969f 0x2d4e1d78b2496a3 0x14fc2a986950e51)) (q (w 0x15142a085fa96ab 0x2d661d7850a96af 0x17ea5adc4cf0f89 0x2d7625384e50792) (w 0x20c259ac53f1669 0xf2c2724b5b96b6 0x2d86020831e96bf 0x50a5b1c2d70625)))) (q (q (q (w 0x19bc0348b2315f2 0x278603489e095f3 0x10b2591c0290465 0x2d7205dc0d30176) (w 0x7ec5b04b658b2a 0x2d9e09782ae96c3 0x1b8a5b4c4a10885 0x2d041f780d30de2)) (q (w 0x1c32371cb1f00d2 0x2da25b5c3a3074e 0x129c2ff4b69867a 0x14fc2a1850a96db) (w 0x2dc62e685fc96df 0x23f25b9c56d132d 0x2ba5bac2eb0aae 0x13341fe81c1032e))) (q (q (w 0x2dde096809b002a 0x2de605083fd015d 0xff42b4835107cd 0x235a5bdc4cd0142) (w 0x641904b7d8c3a 0xe8c1d3889696ff 0x2c3c576899e874f 0x158a44bcb3f15aa)) (q (w 0x2bb4458499f8e62 0x19bc5b18b3f161e 0xf1c4894b818d7e 0x138456a8b1d074e) (w 0x1bcc384874f09ce 0xb921d3c47b1702 0x2df430e89970ade 0x13944ca83689703)))))) (q (q (q (q (q (w 0x18042d88562932b 0x25fc5b14b838bfe 0x1afc189497f963a 0x15444c085e8970b) (w 0x2c7432d498185ba 0xfbc47b86e10e92 0x62a370c06f0dc6 0x19cc31f816701b2)) (q (w 0x2c742f286930b8e 0x22ac44489e101a2 0x1bfc35f866f0cf2 0xba068c2dd0e12) (w 0xea4104806f1656 0x278427386f10746 0x19bc38788f115c6 0x1d243a5874d0d5a))) (q (q (w 0x244c2a885e10e9e 0x171425384a30d1e 0xa5a017c97f0b66 0x4c422040d98d5a) (w 0x24dc30a4167869a 0xea62e8861d16ea 0x2be40a18b3f169d 0x17345c146798cde)) (q (w 0x1a3634689130e56 0x18e2371c41b0855 0x1ab433786d915c6 0x214438483310656) (w 0x2b7a198c07509ce 0x1a341c6875d0cde 0x2be633481428c73 0x1806301858d0c01)))) (q (q (q (w 0x180e59688dd0d19 0xc4c57182d51161 0x2d0437986bf0d5a 0x2cae06e806f00d2) (w 0x2b4c5a7c6eb0c01 0x228445c4b838b66 0x2e1e33781409173 0x2e261b48107148d)) (q (w 0xda25c5c5b515a5 0x8ca5c6c66b148a 0x141410c850f146e 0x129c2268330971f) (w 0x8ca198c5b30946 0x22fc2ff47178e2e 0x196439785629723 0x8642cc80990c0a))) (q (q (w 0x6b452e829b009a 0x199433d88a1117e 0x1362d981070282 0xe8c2f088b30a15) (w 0x1c5c28d40998aa2 0x42432083430412 0x196610c85050206 0x50433288a1052d)) (q (w 0x1962459c2190e2f 0x196636c838d0d82 0x2b5e356868915ad 0x8642d984e70e12) (w 0x2e4e45981090206 0x141456983cf0a35 0xa5a1e7c2190b6a 0x1c843568b95820e))))) (q (q (q (q (w 0x146c3638342972f 0x19bc4a18adf079e 0x86428287090dfa 0x2dac38c851a9733) (w 0x1b1c2828b2d0686 0x2d021c1c6e70706 0x2b7c069866711d6 0x110a1c1c3830c82)) (q (w 0x2e7607f8b9b867a 0x14b4294825f0495 0x17cc2ab85a30baa 0x19bc4f04b9f8bee) (w 0xdfa5d0c7091732 0x22a25d1c5350696 0xf024cdca5d1336 0x2442a78581093a))) (q (q (w 0x14a407c803f001e 0x108420f8323143a 0x92c22284190b52 0xbec06780c3044a) (w 0x296455189bd0556 0xe9c534812f16f6 0x217442f85c508f6 0x14cc17986270c42)) (q (w 0x215c3f589b509aa 0x1d441988590fda 0x2afa048c2b304e6 0x127651082e90606) (w 0x20cc42b87eb074d 0x17da5d2c075143b 0x84412880cf15e6 0x9cc5038973051a)))) (q (q (q (w 0x18ec09e4af38566 0x271407f86bb01ba 0xb441768a9f0626 0xea442f84ab15e6) (w 0x29a45d2885d0c4e 0x1d415988590fda 0x774049880c974b 0x92c008800901f6)) (q (w 0x26f415582fb0452 0x2e940978a591546 0x1fb44da81350122 0xacc139807510b2) (w 0x203631385bc8123 0x29a45d2c3a710ba 0xacc41988570fd6 0x24c4e24ba780ea))) (q (q (w 0x92c578847d0152 0xbec0da81bd019e 0x296455189bd10be 0x12845d3812f11d2) (w 0x19c13982b30122 0x1d442c87ed136a 0x8645cb8ad28123 0x157c2b388550b6a)) (q (w 0x6436d4ba7932e 0x174c1aa83511753 0x17dc2f98b9f0aaa 0x29725d5c8590fda) (w 0x2cb252ec6ad045e 0x139457f84790792 0x2974384875d09c2 0x217c2d984ab15c2))))))))) (q (q (q (q (q (q (q (q (w 0x287442e8627174e 0x208c419885714d2 0x236c4494a1d80ea 0x11ec2d9802f11b7) (w 0x175c4ef8528974f 0x17642b386110b46 0xe0a2ecc6210a66 0x13821c1c2190b6a)) (q (w 0x2e642738383078e 0x217c2ec88550b6a 0x1a4037847b174e 0x21643f688570fd6) (w 0x237a2ecc0751066 0x2dd44df899704c6 0x228e4518ae293bf 0x1b641c686f115be))) (q (q (w 0x3c00a86da96eb 0x2eb642c80cd1352 0x21545cc838309cd 0x2cac4e28bad16f6) (w 0x128c5ba83a108f2 0x26d4034806f094e 0x1d441988570fd6 0x15545d64b2b8b66)) (q (w 0x2dd417683c30bee 0x11ac23e8479138a 0x215c3f5806900de 0x2b425d7c0751066) (w 0x138409b87090d5a 0x4de5708baf15e2 0x277c42f85b31656 0x28742ec885d0c4e)))) (q (q (q (w 0x1d441188590fda 0x11f448d89c48bb3 0x545d44a1d88d6 0x271448d8497001e) (w 0x132c50e8af501ba 0x271642c85d1098a 0x138456085c31439 0x217c52e87090eba)) (q (w 0xe9c42e8627138a 0x20cc42b87eb14d2 0x271625080751046 0x1ab45b18ae31161) (w 0x16cc449875d0d7e 0x21743138136943b 0x133c42f85b3143a 0x208c2ec84a1138a))) (q (q (w 0x1fac034806f0122 0x112403a883310ae 0xb445948a068123 0x18ec21186bb0626) (w 0x33c10a81430cd6 0x1fb409789bd0556 0x4de159827310b2 0xacc09b8ba50f95)) (q (w 0x1fac42b88331046 0x91c18782a6826f 0x2122187c1fd0482 0x80c26b86a1019e) (w 0x108c5228233160e 0x3fc10a81410cd6 0xacc1398891054e 0x289435c45d9865a))))) (q (q (q (q (w 0x33c14682d10626 0x221a4e2c47b1092 0x2714534c7d70956 0xacc13986270c42) (w 0x143c54181429583 0x281c1468203019e 0x21f4439849d0a0a 0x127613987bb1006)) (q (w 0xea447e82ed0f49 0x12744cb85490afa 0xbb41088a068753 0x12ac3de449d936e) (w 0x1c14534849d0f42 0xbcc29989c50752 0xcb442685d91582 0x27b21d4c2b304e6))) (q (q (w 0x1384236847b0d1a 0x1c045b78b3b1666 0x226c45f8423148a 0x199c332866b0c76) (w 0xacc44880ff0282 0xcb44ca83ed07d6 0x281c4b982108bb3 0x3fc51547a58566)) (q (w 0x1e941688a9f0626 0xacc31085d90e0a 0x2b0615985bc9457 0x2b02594c54f0e19) (w 0x8ca1d4c3a91456 0x80c0a186438c86 0x28844de8a07019e 0x85455187bb10fa)))) (q (q (q (w 0x17c2595c2730556 0x2e9612582e50aae 0x2e9411f849d0f6d 0x8a451c84450b4a) (w 0x2cac31382f30a66 0x2a8c196884d138a 0xbec13982b30556 0x4bc4ab812f14b2)) (q (w 0x4ca1d4c2b30752 0x2ea621f843d00c6 0x1f7c31383a7105d 0xc8a5d7c829103e) (w 0x16bc00780150032 0x9d42b6848f092e 0x17444cb8b81064a 0x2cc441785130ede))) (q (q (w 0x20ac3ef85f9074e 0x1ea4414881f0fc2 0xea43e28baf109a 0xd144c983649663) (w 0x2d3444b86c30e02 0x29ca44bcb0f167e 0x199445f86010abe 0xfa42898533112e)) (q (w 0x12ac4ca83ed07d6 0x2bb459f86f0912f 0x2d4c2704a73961e 0x18ec44d87010a16) (w 0x2b8436c8a730cce 0x209c587c5050b62 0x20bc1f583ed112e 0x20c425583a7132a)))))) (q (q (q (q (q (w 0x1f7c3e28a0b1662 0x4dc1d48829103e 0x15437b4b318122 0x8340ee80b3015e) (w 0xfa4148876b0072 0x11ec4248851019e 0x185441782e90b4e 0x1f8441589df157e)) (q (w 0x2d3642687a9019a 0x2ba40b186af0df9 0x244c33984a30836 0x34c1f583ed0d26) (w 0x11ec2e2884910a2 0x11e433c46af909a 0x2ebe58388510da6 0x6740ddc1bb015d))) (q (q (w 0xfa43b581dd0126 0x237c4248851019e 0x20bc183847b1442 0x20ac31089df169a) (w 0x2d3642687a90fc2 0x1abe23d897f0d5d 0x207c3ef8627105e 0x129c5d74bb19052)) (q (w 0x1d743464baf932a 0x2ebc26b83eb0cf2 0x11b423c891b0b4e 0x2ba26bc2ed08d6) (w 0x69c24b800f0142 0x20ac02286f7011e 0x10aa33cc1dd1352 0x44441c81411342)))) (q (q (q (w 0xfac1f6876b0cf2 0x33c06980e107d2 0xbb426b884910a2 0x20c45d886af105e) (w 0x21343d480cd169a 0x20a459881a91416 0x4dc1d487df103e 0x18842de43a98122)) (q (w 0x1c143d2468d8566 0x16f254fca59153e 0x28ae15984a11456 0x22045848a211249) (w 0xbb43db4b318f7a 0x445988af305ca 0x189c17985330452 0xcb44e2884d1656))) (q (q (w 0x9cc15982ab1546 0x4bc26384cd12ae 0x1a3415984a11456 0x4cc22042f3826e) (w 0x2df424b83868d1b 0xbb441584c50996 0xfac1f68b0e870f 0x20c444b8995104e)) (q (w 0x12841d3882f070e 0x1ea4414881f0fbe 0x4445c34387909a 0x34c07087090cf2) (w 0xbb442484e1019e 0x2ec4357882f09ae 0x3344ca83e90ed6 0x1ea41c387c516b6))))) (q (q (q (q (w 0x207c4148a0b109a 0xea425082f30fbe 0x14aa09bc091026e 0x18842b386110b46) (w 0x168c29442f38a66 0xbcc2b380c30c22 0x1c821c3c6210a66 0xc1c55f43a98d5a)) (q (w 0x19e61748a2109af 0x1ede24182dd13b5 0x1a4244bc9e30625 0x8ca4e2c4a70946) (w 0x19bc34489e1168a 0x129c25186d893b7 0x158c3ae85fc93c7 0x27141c6872f13b6))) (q (q (w 0x276e25184a70b66 0x16cc2ff8ad70eb9 0x1bc445181409457 0x2dc434948a3958e) (w 0xd1450286c9117e 0x278c39786c10ac6 0x158e25385b3138a 0xe0c1048335171d)) (q (w 0x11ec27084e7078e 0x1f2c5cc89df10ba 0x86438b81070212 0x18841c388550b6a) (w 0x21643f688570fd6 0x9bc322472f9066 0x278c34787ed8b9a 0x16cc19a83331146)))) (q (q (q (w 0xba42cc7170212 0x17344ed402f88f6 0x1c5c2d989130cb2 0xe0c5c94659894e) (w 0x21245bd80e110aa 0x19641d08479175a 0x2b84253802f10ba 0x1ebc38b81090b66)) (q (w 0x215c4198859109a 0x1dc431b87cb0fd6 0x1734170897c8cb3 0x28ac2cc85c515af) (w 0x9f442c884d0cb2 0x40c41988570fd6 0x2dd232cc7170212 0x212242cc3350666))) (q (q (w 0x740708bab08d6 0x2c3c1d08b74961f 0x217a587c2ed175a 0x14ba32cc72f0cb2) (w 0x2872598c56906a2 0xbc50ecaf101c2 0x2c3c3d7402f88f6 0x129c3e58859109a)) (q (w 0x20cc42b87eb0956 0x2d7c0d64b0f8b66 0x199431d867b0e02 0x2eb25a2c1070282) (w 0x2bc25a6c2ed124a 0x1325adc47d01ba 0x2d343e5804d968a 0x189c5878b5b0f5e))))))) (q (q (q (q (q (q (w 0x2c3e29985b315c2 0x2cc4587802f10b9 0x86410b88550a66 0x1cbc42f8659042a) (w 0x19663f588571066 0x212406980e11161 0x502397c32d08f6 0x2dec3bf48b1958e)) (q (w 0x2b9620d8ae4961f 0x1a4c1f583ed0d22 0x19ac4758a45160e 0x1cba598c32d0cce) (w 0x1f3a397c47b12fe 0x21cc43787f513be 0x142c5a48b06968b 0x1a94354889b148a))) (q (q (w 0x1c94347826f0532 0x16d45c782091146 0x1c5c084832d0a0a 0x2d161c38b449147) (w 0x33458789251611 0x1f6443a89a905da 0x27b45a288870f7a 0xcb4426872f1146)) (q (w 0x2c3e38b8109020e 0x276c23c83ed0661 0x1c5c08481031456 0xcc42cc8ad68663) (w 0x9f4587802f1146 0x1c5c084832d109a 0x212c3138a00805f 0x33c101846b08f6)))) (q (q (q (w 0x23ac0a18233163e 0x1b4c365866f0d12 0xcb44268b330f56 0xd142da8aa48663) (w 0x279456d83650d8e 0x1c2c389866f1286 0xe242a08b6f0e2a 0x1c5c084832d005e)) (q (w 0x28dc287402f8662 0xe260f981f91676 0x199a4edc32d0e5e 0x50423588fd1652) (w 0x1ecc0838b8105da 0x2d14439886f0fea 0x28064268621070e 0x158c4ca83eb0c71))) (q (q (w 0x158e196838908f2 0xfac1f680e116e9 0x16cc57088511092 0xe242d98ae10ac6) (w 0x645844563865a 0x246c1a885d30c73 0x24944408807173e 0x220431c4a2b85da)) (q (w 0x10ac1a28a1e8c73 0x38431a88390d86 0x21241f583ed01a6 0x14cc515846b10a2) (w 0x27b444387bd10ea 0x21344ed8a010ac6 0xe2401782170432 0x8ac2874a01865a))))) (q (q (q (q (w 0xc7459986cb1136 0xe240178a011457 0x16cc2fe4a01865a 0xbcc45f887f146f) (w 0x15045b7886d0e16 0x85410c8a010a8a 0x19641968389005e 0xbce0838716805f)) (q (w 0xbe09b8091005d 0x1f2a32cc5b314a1 0x16e2500c85f099e 0x2b5e3108a518a66) (w 0x224a587c5c50f6d 0x226c5b74b29917e 0x281434986cb168b 0x2b6c31f86c7068a))) (q (q (w 0xe244f08add167e 0x2d145984add865a 0xcb41c48add0cce 0x11b44dd8a0495bb) (w 0x1ca41c683450aa6 0x19aa394c32d0d8e 0x2b6c320808d161a 0x42439787290cae)) (q (w 0x2b7411a87170206 0x2361968389109a 0x8d643f84cf0fa1 0xe2459888b10d1d) (w 0x4244ed4657865a 0x23411a87171146 0x26541c483eb07da 0x1284500832d0662)))) (q (q (q (w 0x2b6c394408d85e6 0x26541f683eb13b6 0x133c3e34729865a 0x7d4394472f909e) (w 0x1442394c2170432 0x1384115846d16a6 0x199c31d889b0e02 0xfac39789db0e52)) (q (w 0x280411a832d132a 0xb8211ac2170942 0xaf423d847d166a 0x6ac18984e10456) (w 0x226c33d86bb0e02 0x50433386650c76 0x2340fa8235020e 0x8ca046c4a104fa))) (q (q (w 0x189c5a642358846 0x1f2c42e87af099a 0xe245b78b748cf7 0xfac38b81090662) (w 0x10a423d84790cf6 0x50c59f84e101ba 0x196433286fd0e16 0x1342d98ae114a6)) (q (w 0x11ec50e43318942 0x215c419867b0713 0x2d5a33dc4a116b6 0x28ac2b18b6f0a4e) (w 0x1342d9867b065a 0x85c10c81f50942 0x2492046c08d0662 0xba198c62705da)))))) (q (q (q (q (q (w 0xbe0488137011a 0x236355866d0275 0x23a2017c449005d 0x186c47e4091825e) (w 0x19ee03a885a826f 0x1f5413982b30121 0x8d2394c82d110a 0x50c503866b0406)) (q (w 0xaac06782e5042a 0x21343578b2b1546 0x9cc159812f137a 0x1ffc41687d5065a) (w 0x211c43b87fd10f2 0x94450342358e52 0x220c55088fd093a 0x22143ff887913da))) (q (q (w 0x21343dc83a70566 0x21dc3fe882d065a 0x176457946af908e 0x1ee424e82ed0e0a) (w 0xe9c159884d1106 0x21dc3fe882d065a 0x12ac2fc81a9108e 0x19ec42d82350d5e)) (q (w 0x186c4df4235805e 0x6741f481ba893b 0x237c235825710a2 0xbb418385f30be2) (w 0x220c0ee89bf0ba2 0x276c06787d513da 0x5044f08143020e 0x1ffc43c8877108e)))) (q (q (q (w 0x2214196884d0f72 0x432b41bb8ef6 0x623d89db163a 0x17cc2a7846b0e19) (w 0x220c12bc5d1026e 0xc4c168800113da 0x199c31d88ab0d76 0xcb443b88470376)) (q (w 0x8644514001910a 0x1c5a0ddc9db0ac6 0x6ee0dd8109042e 0x1ff443b88470002) (w 0xbc11a885b0cf6 0x246c23584e08003 0x27b431d85d10e02 0x41c1d381411106))) (q (q (w 0x128444284cf0faa 0x1ee43fe8877108e 0x21dc42381bb109a 0x216c33d832d0ffa) (w 0x1124000802f046a 0x138423c8b748003 0x11ec270402f95d2 0x8d62da8ba08377)) (q (w 0x22022b1c48309c1 0x17662a4854d0c22 0x2b7c1388a4f0cc9 0xd0c36186c70c6a) (w 0x1a45cb83cf0a36 0x8642da850500de 0x6660cc80fa8caf 0x19ee07f833d0889))))) (q (q (q (q (w 0x2357c3550881 0xd345bf400183b2 0x11245d346bb868e 0x18843eb87d90e53) (w 0x1efc3e887c70c4e 0x228e2da8ae690a3 0xacc3e288510fa9 0xe9e22483a690a3)) (q (w 0x27b4427887f100a 0x1b1434948b18c42 0x9bc2a883cb07de 0x6b458d85e109c6) (w 0x19fc45588f10536 0x1d743aa875b0d5a 0x17144cd889503ea 0xf2e2d981070956))) (q (q (w 0x207c41487df074d 0x11ec1e546c5905e 0xcf457e43cb86b2 0x2e8c1bf872110e6) (w 0x1124026806714ba 0xf2e2d984ab0796 0x1df43b68777074d 0x1b141e5840f0eca)) (q (w 0x16dc15986271162 0x1bd21e5c00110a2 0x1b1643c8019002a 0x211c43b87fd074d) (w 0x23a62fc89ed1163 0xbc27283c915fd 0x1a452e87090eba 0x1ff4224804d00de)))) (q (q (q (w 0x16cc255884710ee 0x23a4026c885105a 0xf2e42882b30796 0x1adc428c8a10535) (w 0x23f62cc858d11d3 0x2c5245cc5b31171 0xcdc1c0499b8b66 0xe0a4edc4031377)) (q (w 0x1c841e3866f13c2 0x86428d84e109ce 0x21c428282350b6a 0x211c1ac833d0696) (w 0xe0e22487fd10ee 0xecc20f83f7001d 0x1fc1c1843d06fe 0x11ec06686f5003a))) (q (q (w 0x21e43dc877b0c8e 0x448084cf0c42 0x188415985b7105a 0x26843534a018796) (w 0x2cb4370841b0286 0x138427383c71302 0x37423d844901a2 0x21dc3fe864701a3)) (q (w 0x110a370c621108e 0x1b8450049818696 0x41ac8621105a 0x133421e46e18566) (w 0x2c2c37b4a01868e 0x1e41bf4a1d881e 0x2874527c34d1457 0xfdc1bf4a1d881e)))))))) (q (q (q (q (q (q (q (w 0x2b3424b800f068e 0x294e176807f01f2 0x29761d9833b06f9 0x294c37b834d00f2) (w 0x33450e862f1352 0x2d0250ec82b03ba 0x23dc59f814300d2 0x1d3c3a484a70cde)) (q (w 0x2af42e28aad115a 0x11243ef8829105e 0x2a863d480dd08fa 0xdf41f483271085) (w 0x20b2421c44906fe 0x1dac50e8aa10c4e 0xacc00084d51062 0x287637083cb0b6e))) (q (q (w 0xb7437a86270db9 0x1b9445c86b70626 0x110425080ff024e 0x2c3c36e4aa1887a) (w 0x1ca436e4acd8dca 0x1b9436a83150dae 0x103c03f837e95b7 0x14a412f822695bb)) (q (w 0x1ddc3944adf8a5a 0x1d943bf877d0eda 0x2b7656d8add15e7 0x1ef457fc1dd1615) (w 0x2e9c43e4b0d881e 0x14f629e87f71082 0x2c7c10c80d90de5 0x8644ff40d99076)))) (q (q (q (w 0x1e8a4ffc86d1636 0x27fc5d34b1595fe 0x3662d9847b01b2 0x3fc06c8aff0f75) (w 0x14f400784c7087e 0x1fc1c08337064e 0x2c34224840f162a 0x112429e40d995e6)) (q (w 0xcdc29ec00f0c72 0x2bcc207807f0702 0xd1c56d80d9083e 0x1ef206ccadd0696) (w 0x1eac3d187bb0e52 0x18bc06c80cd0f6a 0x266c27240d989aa 0x10f422084a101fe))) (q (q (w 0x276e03f89da8e53 0x7744d4887914a5 0x27fe37a877b0f72 0x189c4ff80cd0f71) (w 0xeca06cc5b701b2 0x443bf8b0900f2 0x1e4207837e93ff 0x1db43bb838894a7)) (q (w 0x189c52987650efa 0x1dea1c4c449008a 0x27fc1c48a5d00f2 0x110c20f84a1099a) (w 0x241a6812d1266 0x27fe2108aa08713 0x189c1c48add0016 0x10043bc80189543))))) (q (q (q (q (w 0x19c1938381081e 0x19bc47581430866 0x131c27087090dfe 0x1084093843f0942) (w 0x107c29e4adb8892 0x138407f84a1087e 0x23ac33786ff027a 0xe0419384330de6)) (q (w 0x1124207807f13b6 0x1dfc587877c8a7b 0x37456d8acd0a7a 0x189c550834708fa) (w 0x27fc37a453d8712 0x27fc03f884293ff 0xe0420186c49087 0x50c2198067064e))) (q (q (w 0x1c2437f866f11d6 0x112423e80dd09c2 0x49c21f84a1098e 0xe0a4ffc6f50842) (w 0xd1c4ff801d08fa 0x36429e877b1086 0xf2c3708a1d0712 0x20b206cc5b70002)) (q (w 0xecc20b43898c42 0xf5c1bf43cb86fe 0x152c19243cb8796 0xdfc01b8378882f) (w 0x1b8619d83788a7b 0x1ff43ea83a70c8d 0xe9e29c884710ee 0x42df82730122)))) (q (q (q (w 0x255c53b409181b2 0xe52421c2950872 0x11842f584d312e6 0x9cc0b3843d0b5e) (w 0x12ac5ad4461934e 0x1f5444287b90892 0x10b24ffc323136e 0x118250ec4e111da)) (q (w 0x14dc20b89a713fe 0x16fc29c84d50c5e 0x2a7c0988273061e 0x16bc2f5897288c3) (w 0x118409484390642 0x105c1878a9f0262 0x135431782730a6e 0x3ea187c5bf0a72))) (q (q (w 0x11863508a0705da 0x5407d84970be9 0x8fc1268a3b04a2 0x107c26684610422) (w 0x240b384430b4a 0xaac11480650022 0x18bc187812f1546 0x135409a82730122)) (q (w 0x3642df85370a72 0xe9c2df40918002 0xa3211fc00101b2 0x2bfc3dc403d807a) (w 0x139c1f4877b01a2 0x21c4224847b046a 0x21dc3fe882d0c8e 0x108437a8359108e)))))) (q (q (q (q (q (w 0x16fc29b8539087a 0x3460008901099e 0x20b4323847b0705 0x49c126c6f5003a) (w 0x24042678539087e 0x16fc048823f01a2 0x932128c00101b2 0x14e406882510842)) (q (w 0x240404880d90b7e 0x1f52068c001047e 0x12845ad404d809a 0x49c066843f0f72) (w 0x2c8211fc4490842 0x2e0c1d083c90cca 0x133436284e50cb2 0x24cc221841f0942))) (q (q (w 0x13437a834d025a 0x2b8410c87fd108e 0x20b444285b30892 0x11e42b08602849b) (w 0x10f425084e11706 0xf2128c5b315c2 0xc4c51f82d104ce 0x1ee2187c6bf0d5a)) (q (w 0x106401e82ed15b2 0x146c19e82510b5a 0x93418786f30e42 0x8642828235047e) (w 0x221443884490b66 0x211c43b87fd105a 0x1354317853706b2 0x14e404880d1009a)))) (q (q (q (w 0x24600080d90b7e 0x1cac0d582bd0cb5 0xcf421e85650942 0xf3c569851b0626) (w 0x228438e867d0d6e 0x141414b86a90d56 0x21c408385b50432 0x34643b87fd0faa)) (q (w 0x265c06cc2630aed 0x2c0409b4251937e 0x16f4159882c857b 0x404885b90a72) (w 0x10fc09386f4861f 0x17e406884cf1202 0x16e400085370a72 0x10f21d3c30f0122))) (q (q (w 0x220c23d84cf0706 0x14dc29c85f901a2 0xc3c00080910b72 0xa5a068c3a7003a) (w 0xd1c356844301fe 0x98c56985770e42 0x133c45a86150abe 0x16d410c88b10faa)) (q (w 0x3442d288711106 0x2442dc85370a72 0x1a32068c30f0002 0x151c00786bb002a) (w 0x133c2628137057a 0x9440ff82770512 0x16f41598b030b5e 0x17442dc85370a72))))) (q (q (q (q (w 0x41c32b87168513 0x2bdc24d43a78432 0xe3c17288df0e8e 0x26fc12886f5060e) (w 0xe9c3ea84cf1202 0x21e43ff88710892 0xd6426a88470ffa 0x10842d685d10a72)) (q (w 0x14dc20b8289083e 0xa2609a80010b72 0x1fc19b840306f5 0x344144830e874f) (w 0xb4454240d18122 0x146c1d482968513 0x226c42c850e88c3 0x1c5c35280690462))) (q (q (w 0x11e41c145eb852e 0x3fc084844316ea 0x1ff443b88470bd6 0x15845c143838892) (w 0x8641c145eb894e 0x16cc2248ae10a0a 0x19944f043838bd6 0xe0c2508659005e)) (q (w 0x8fc126801d0bd6 0x16cc10c8235009a 0x1ff444288710892 0xc3c1ac884710ee) (w 0xacc29c853701a2 0x404885b90b7a 0xd3409884428003 0x1362108322805f)))) (q (q (q (w 0x164068c33b06f5 0x17142fd42358646 0x9360ec8000847f 0x882187c09f015d) (w 0x18bc2de42218602 0x16e22f5c5390707 0xcf41bf46038c42 0x1a3636383448caf)) (q (w 0xfac1b083cd09c9 0x21661a28360879b 0xa72458cb4309c9 0xf1428a4933843a) (w 0x22c645883c98792 0xc60588031015d 0x10f24ffc4a909c9 0x3842194a85898a))) (q (q (w 0xbd42954aa1866a 0x178a17ac5f90a52 0xf741ab4acd85b6 0x5f256cc52115a7) (w 0xfcc27f4adb818a 0x2bce358875495bb 0xc4257bc6290b79 0x562186c30d0486)) (q (w 0x17ba188c08101ee 0x1d040ac4aff8c56 0x2c0e49c84309603 0xd5a584cad90c21) (w 0x16454a4b0d80b6 0xaac02c8154952b 0x2c56091843e961f 0x1102590c07d02b1))))))) (q (q (q (q (q (w 0xc8a595c123128e 0xf6c1ab4b2d80f6 0x2cc62108441087e 0x1dc0f0811902ad) (w 0x2d1603e81549687 0x2d2603b812102ad 0x2d360a9805702b1 0x8425a9c11d02a5)) (q (w 0x2ca5adc28f1476 0x30c2954b5f8126 0x1f40a74b718a52 0x27c0544b7581e6) (w 0x6ee22481ba96fb 0x2400880fb02e5 0x9cc55b8a5896ff 0x20f6196883c956f))) (q (q (w 0xde24d8c9b109c1 0x102c2c54b818696 0x122416f88c28b17 0x1bac2fe48c38b8a) (w 0x20f6225883c9707 0x4c422184bd153d 0x10ca5c3c2731472 0x14325c9c447065a)) (q (w 0x102c27f4b978a0a 0x2e860f5876c9733 0x596349867302c9 0x279414b822f06c9) (w 0x26bc38a87130d5a 0x20cc18e83170632 0x2b9a117c833088e 0x2e9e14d86a90e3a)))) (q (q (q (w 0x16d407f831d0632 0xd2c41d843f103e 0x9a42318465087a 0x16d44284bab903e) (w 0xd2c44e883b0d2e 0x3fc21e881f04d2 0x21462328463087e 0x1a7c336844b0279)) (q (w 0x74c42888330502 0x5b43d582d901b6 0x207c134878d0266 0x1194231843f01fe) (w 0x2eb6316884690a3 0x8bc41b8baf89f6 0x2eac21f814901fe 0x1174231846510a2))) (q (q (w 0x119421f80c5103e 0x31421f422f88c6 0xc92428c46308ca 0x291459943258696) (w 0x112c463866b1667 0x16bc192883300ea 0x1eac15b878d1082 0xc642da8ba6864b)) (q (w 0x18a427d4ba7863a 0x213424488371096 0xc5c03a844b1092 0x2e9c41d4bab81ba) (w 0x99c5d588330696 0x5b43d581d3064a 0x10f407f8133035e 0x1194233881f087e))))) (q (q (q (q (w 0x1e34428845d08c6 0x8be117880b056e 0x4f2192c1d51099 0x11f42248845908a) (w 0x28ca426c0dd03aa 0x213c16e848903a6 0x2bdc27d86231096 0x5b43d5884d106e)) (q (w 0xc5c09a8133035e 0x10fc06280ff045e 0x2136232845d08c6 0x188c428ca33109d) (w 0x2e9c30a8850974f 0x5d416481cd05ba 0x118c233817f0912 0x18b420a44678f8e))) (q (q (w 0x261c27d84f900fa 0x1eac07981e902b2 0xe5c57b884b08ce 0x119e22e84630726) (w 0x3cc0ac807d0ed9 0x261e0f3876c90a3 0x2034423485190a2 0x1edc47e8888974f)) (q (w 0x212c42887ab05ba 0x2c4a428c1d1174e 0x2b6247ec8a90956 0x214441b4b138a72) (w 0x1e3408e87c708ce 0x3fc0628315109a 0x118c232881f087e 0x11ec58f422f845e)))) (q (w 0x37423e843288cb 0x14cc573883a88cf 0x1c7418e8319108e 0x21462448b1e909b) (w 0x13da5d5c9270501 0x12ac0d54bb18816 0x1767 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,99512312135705),(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(23,122059281064071),(24,936836693155233925),(25,846777897163235461),(28,1351821),(30,846777897163571333),(38,116009349464196),(40,13208400238163494363143),(70,11474018942780788867080),(72,1157524616546353177),(76,4612235511464171544653),(93,12544200349668402716691),(94,129660319644891343849947155),(97,127006949040225),(102,99516473909395),(104,7674764379501364314244),(108,1080995317645164735),(136,163424406938748711427205283844),(155,140204713017532),(178,32039854894948412813434898),(179,115462211297415),(181,75564874335441879479607453),(185,76169374120719644240347284),(204,8154186043692512592004),(221,12987070831177568092185),(223,138551150149788),(263,12081004709),(264,11544076420),(265,12080947332),(272,8523224525002509770911),(275,100067236438150),(276,126455515504774),(279,986388384355237955),(282,4280103471089478460915493519900804),(283,220459195383842),(287,14093884498194169970782),(294,12147499033),(296,77380661434356521609445582),(299,126039962576347836571123780),(317,131951864815669),(322,15643401961846073491485),(324,1153060609605869629),(331,170427993604118),(335,819740900598718518),(350,9445881522749269713084),(352,1270082716897075218),(353,15975429839976319565850),(368,37480611392548597437579292),(370,9335106447525834768546),(371,9335106447525364908189),(377,26598397344524330000916488),(378,1148548762434330850),(380,1008916274136948761),(390,139650796011678),(391,7674633752569565028492),(392,7416419879479216906373),(394,80273342496835),(399,887298196832829572),(400,896305396087570564),(401,950348591616016516),(402,3579064704452203323400),(408,1139543210634682525),(412,13423386756),(413,13691822212),(417,1468216364308684806),(418,1468229558850871302),(427,1035941177416278150),(449,1144052859925168312),(451,1148550411634589793),(452,141304358420534),(454,15053020595190753755202),(456,923326993851793540),(458,932334193106534532),(461,986377388634980484),(463,119860593524899),(467,923348437818286213),(468,2941239),(473,1044947826982305928),(484,13208400238163494838351),(485,594281344819665938696702656648),(486,871608923153180823623779778592),(487,196819494232119),(523,1884387),(529,3481897),(538,15570739353),(554,127007687516310),(555,126035018123768025208995866),(560,35667112149301994902044694),(562,1531292599292985411),(563,12544222867669425299481),(568,106390158035981287140098077),(590,140204712902846),(619,633902378027445672222330732703),(643,1144046262788145326),(658,562998335490113565),(659,3137893),(670,1044949476249747589),(681,200119438647372),(686,131957301805228),(689,106390084249006641569333277),(690,201219084509262),(698,1144046262788341934),(699,1080995317645164718),(700,100067639189659),(701,1144045712428351662),(709,9445818463007429894345),(720,15938536383717355175986),(741,1720444884563533915),(748,140753260757118),(749,115464960131176044576833604),(757,9372081024658688254136),(768,210015244632158),(769,17114734824),(771,1603450799382765588),(792,14351864145614343290884),(793,138551887888453),(794,14499438098204019703812),(795,314463368375831114154378469384),(796,1144034165945630846),(797,3449113),(798,126033542186047456325828627),(799,14942159955973048942596),(800,15089733908562725355524),(801,154483934134280),(802,4686022485557503213606),(803,17249067132),(804,213862125617186),(805,1950087779065298969),(806,1148555905367113890),(807,3547445),(808,15237542059880044871702),(811,1044949476249239623),(812,1860056471401062438),(813,216061148872738),(814,15237560077027937501210),(817,3350807),(820,2629913),(822,3514649),(823,3547417),(825,3318043),(827,3514653),(828,42540468476324068396086329359436341405),(829,122059884126231),(830,3514655),(831,3547423),(834,27808540847406207207653396),(836,3547433),(837,14352044320389790793794),(838,1837524728295251974),(839,217710416314402),(840,14942340130748496445506),(841,222108462825506),(842,224857241894946),(844,819740897712480277),(845,7674633752569565028488),(848,100617461989524),(849,563003283426680863),(851,12544348968459931197460),(854,3547447),(855,127007687098503),(856,15385134061506068627506),(857,140201827025055),(858,129202415255684),(861,70730204146716782342979716),(863,3547457),(864,3252551),(866,1080983771162443908),(870,240188176162202194881391656992),(871,169328347734041),(872,2941257),(874,80273342496803),(875,80273342496875),(876,14610298737421724516418),(877,900800198816596040),(878,1134987379439861884),(879,12433582936723997425730),(880,8560226111087401549956),(881,1531274456948473924),(882,1143994578694602878),(885,3137895),(886,14020088513049064480837),(888,14647012050793696116740),(890,131951194325124),(891,819735405523927094),(893,1035908187637710950),(898,139650795937950),(899,684627416702812184),(902,1878060424416133188),(903,3449189),(904,3481957),(907,26598397344524329598238728),(909,3449191),(910,3481959),(916,519994663013840531871741960224),(918,1008886589873487968),(919,122604002762782),(921,810728206269186100),(922,15237560108916392214578),(923,80274013601924),(924,6752192951796724375576),(925,229252738285621),(926,101167352012953),(927,138548934582325),(928,828761849185075337),(930,12581075819022487420936),(931,9445872513900076564684),(936,3137877),(937,631420148985217471730276384918),(947,881442929974536564469387264034),(951,77380661434346623051677854),(967,139651399532613),(978,103366375415980),(982,98966516506685),(987,563017030140428317),(996,711649014467035166),(1010,9445818456959444811983),(1012,169881795051556),(1014,572008833682432038),(1021,455617249381028859101704192135),(1030,16980517048),(1040,7047444454062500708488),(1050,66497856883338167377436820),(1052,262468376417292007190525165572),(1054,1531274455740031001),(1057,8486452642841525411974),(1058,27808540784355812424466452),(1060,27808540784355812424450056),(1062,1914157942656491575),(1064,1531292598688833565),(1068,6653437517734217354454805529526278),(1092,175925887229981),(1093,1134995627320746108),(1094,2892057),(1095,240188780772721961039665725448),(1096,855785096552554646),(1097,1720444885033467998),(1098,1720444885033271351),(1099,563017030878855200),(1100,210015244501075),(1101,3416421),(1102,1387141674270367769),(1103,140201827098822),(1104,3383607),(1105,1612345298024710199),(1106,292180447668761823200202113044),(1107,35666558553315652246118422),(1108,14093884498192760234015),(1109,3416445),(1110,309521885637935054162676383776),(1111,1153061709319880894),(1112,7261974183562067068803485467795488),(1113,31133086729749247499091976),(1114,1153061708313116883),(1115,544759509646406076895413289100),(1116,1860056471401062422),(1117,140204713017564),(1118,140201826705561),(1119,3383679),(1120,3137917),(1121,4686036009553142128669),(1122,123708951306390),(1123,1261023840260243464),(1124,11363464594523139842073),(1125,8707854093673433104436),(1126,1612353545167495238),(1127,1153045213624926367),(1128,2531613),(1129,2793793),(1130,12950091770787864870978),(1131,1153061709319733436),(1132,1135012122142802076),(1133,314474553264218049228617482272),(1134,14130642861308324216864),(1135,633902377769191254640641196191),(1136,17114833128),(1137,3449141),(1138,2548021),(1139,195718640336932),(1140,1445720355263365142),(1141,3416405),(1142,2892117),(1143,1866130252360779871084523250941964),(1144,3514721),(1145,2892097),(1146,20737130528),(1147,3449173),(1148,227805752716839498075793948684),(1149,123709152288918),(1150,314474552489265612859512143894),(1151,122059280867463),(1152,140201222725767),(1153,3137857),(1154,2629943),(1155,311992929939422357805041467422),(1156,132506252288184),(1157,5940558740998611959838),(1158,67101249760377172994998414),(1159,1860051520981450790),(1160,1139548159443697773),(1161,32039854985043497655418914),(1162,846777897163399315),(1163,905332937381265540),(1164,126037453499358649667747908),(1165,9445872513898734067869),(1166,314474552489441286233616998432),(1167,5866771764703841648776),(1168,3416373),(1169,9445872508950931939516),(1170,9445872508949925167261),(1171,2793781),(1172,26599393603823845285068820),(1173,26599393603824944998023188),(1174,187473981096004),(1175,3615958200298821156884),(1176,29319845722925072281501716),(1177,93696104915636158038458375),(1178,9334881264245931221140),(1179,9408893424920318804130),(1180,3514709),(1181,1134990675491397656),(1182,725165861937872926),(1183,1153060607593250925),(1184,123708346982550),(1185,3383655),(1186,2941285),(1187,950360688727212182),(1188,13171506750016075644966),(1189,9335052421375286984858),(1190,9445872500154973159629),(1191,15384980911628396961812),(1192,9445881507353287975065),(1193,9445872513899069612189),(1194,703187724824897537175839735820),(1195,101166009729078),(1196,170980568170527),(1197,3121461),(1198,37783433305389451108917273),(1199,123709152682182),(1200,37783433282875301464260644),(1201,37783433282875301464145940),(1202,7416311777694326096017),(1203,1135017065582436441),(1204,900818888030887988),(1205,1157563659545469103),(1206,169328817643570),(1207,900803494868099096),(1208,38388006873147058443141158),(1209,103366375415941),(1210,101708449873944),(1211,900819987542515766),(1212,27649343520),(1213,270245118056103968),(1214,4685743240939793858592),(1215,68725651234848),(1216,127008492822678),(1217,7674552683927042113669),(1218,27808540806877109834383368),(1219,88521223381059),(1220,15101288646),(1221,1387154318989631508),(1222,15348127970173423124512),(1223,711652310518079512),(1224,33551602663466231273193538),(1225,3449161),(1226,240188780625112002195844497416),(1227,1153061709319880926),(1228,3449143),(1229,1589840493758832662),(1230,1391662867895844884),(1231,224307821985870),(1232,2793753),(1233,1387141674270367780),(1234,262474420603587142930669912068),(1235,13289054355),(1236,139102919057565),(1237,1396180759362314278),(1238,1396185707164639270),(1239,195719646969909),(1240,314473646569853338256736452640),(1241,628940642055360348704992313486),(1242,109960826658825),(1243,9334881264245931221125),(1244,195720318181444),(1245,8560226111637156855941),(1246,579411555725583813176189960340),(1247,1153061709319749822),(1248,2393579378500919434679052801458184),(1249,1085498367650955373),(1250,122408425186410819356295234),(1251,7010447377619986317336),(1252,1531278305037680660),(1253,1139534965237235890),(1254,12544222867670365020189),(1255,1531274456747098185),(1256,101717040627765),(1257,1855551774141415484),(1258,9445881521098324426911),(1259,3579091739248066789408),(1260,1531274456746983475),(1261,1044947826981871749),(1262,270245118056071188),(1263,5192928284428313647703888930029727),(1264,10330573028283274960903),(1265,119688342092277903713206338),(1266,3514697),(1267,15975276702193544232968),(1268,846779546632364164),(1269,98966515687445),(1270,17248010364),(1271,3121493),(1272,169328817643540),(1273,563000536862203924),(1274,563000536862203929),(1275,1866199585164077838148233710477320),(1276,15348087403687419478024),(1277,1531274456746844180),(1278,67102393593621030745907350),(1279,106389051190798420002734111),(1280,115462614098079),(1281,12544222867670365216836),(1282,12101460469257547055129),(1283,846777897297813668),(1284,109963242938420),(1285,109963377156150),(1286,99135164195684672269221913),(1287,1387138925356941337),(1288,141304358404148),(1289,141299324796980),(1290,1396180762315120678),(1291,10330573038178879610900),(1292,3394597266464088203284),(1293,1396183512369258534),(1294,29319919527920164615225364),(1295,12581075815173995397145),(1296,8633927506343123763357),(1297,15570755765),(1298,15385147558010628374588),(1299,10330573038178879610902),(1300,10330793722806957973524),(1301,8560226109437932347527),(1302,2531609),(1303,11400484171913575432200),(1304,1477229061188665369),(1305,572025878327296032),(1306,900805692213108757),(1307,1720444884832075831),(1308,896317493198864519),(1309,828761849185280148),(1310,84628054238689389224984581),(1311,1396185707164614694),(1312,38386641647448567889256473),(1313,14094090335),(1314,3481929),(1315,12138353934861957513224),(1316,1148518522441425049),(1317,1720444884563509299),(1318,115463853326544816277217318),(1319,1044949476249313415),(1320,17181843687),(1321,8892375589155761168519),(1322,103366375415972),(1323,240188176162202172338382995464),(1324,104465887043734),(1325,1531332181107556372),(1326,1044945627757215876),(1327,16980517096),(1328,4353701847613223256096),(1329,7674624745370176069774),(1330,633901470742785174533660311708),(1331,1711436584052031539),(1332,9372080983420290474079),(1333,1144046262788087982),(1334,314470321470415540720478142498),(1335,15570755737),(1336,15503794360),(1337,983009019246889175554267013145),(1338,8486448130995493683353),(1339,69521019982603230599364742),(1340,122059079540889),(1341,6789154008234084974727),(1342,9445872500153832251552),(1343,15772491848),(1344,128106594992180),(1345,2924825),(1346,140202431103174),(1347,12544348968459931394077),(1348,1153054010859184288),(1349,1153045214363123869),(1350,828750302635278469),(1351,6936804533563037032601),(1352,195726291034148),(1353,9445858995404277252220),(1354,1044962122310688903),(1355,9445800442560800989344),(1356,140202833658006),(1357,8523224525002509566087),(1358,67102393539577835217404049),(1359,9371774752393350332566),(1360,1531274456746631173),(1361,828762948898250902),(1362,1612353545167495206),(1363,140202833756310),(1364,631420148985217473379543826582),(1365,628944268906646712829074391188),(1366,1711437685778513980),(1367,752189108433027207),(1368,17114603704),(1369,16175079608),(1370,85772108734599),(1371,855785096552554631),(1372,6789226065828525580436),(1373,1720444885033468014),(1374,1135007172124975158),(1375,77380661380303427791585442),(1376,17181368501),(1377,38386641647440321484890120),(1378,32038969451234523351138308),(1379,119988322814686348131360772),(1380,720655664502898769),(1381,1139540462862303411),(1382,1711436586065690677),(1383,16845947030),(1384,170427993473033),(1385,1076486768202145926),(1386,12986944727089064181791),(1387,17114734823),(1388,1076488417469587590),(1389,981886983952621719),(1390,9445746397715132653728),(1391,8560329705973257519238),(1392,4686004472810677403680),(1393,1396180759362084883),(1394,1531277205727543364),(1395,13208400238163494748215),(1396,12987079838376621965344),(1397,1153061709319487647),(1398,10330573015638824132627),(1399,131957301944492),(1400,38386973864503724363481108),(1401,14130755464493819117618),(1402,27808540725809017671327764),(1403,16980385976),(1404,11843206029682604670984),(1405,1153060607593251003),(1406,1612353544697462839),(1407,9335178533710866424028),(1408,6789217068524942598292),(1409,1932094823180304404),(1410,13208440774408767553606),(1411,1477229061658451993),(1412,633902378359536630985406341254),(1413,7674750846159742443653),(1414,1035941177416278153),(1415,55617340012328776111390855),(1416,11437512780695877181465),(1417,1085498917473804422),(1418,122059885043865),(1419,12987070831177165832224),(1420,208924121587772),(1421,208915598762076),(1422,208915598639163),(1423,186923151458371),(1424,6789122479188067098757),(1425,1333086381831946245),(1426,4575283472122610548802),(1427,4575283472122811891778),(1428,1860056473481953374),(1429,891813893571395737),(1430,63778253305456582278062212),(1431,1148557009375576286),(1432,1035937875525525638),(1433,1914078225043578905),(1434,23891632164),(1435,1148557009375445182),(1436,13208400238161615544358),(1437,19864510472),(1438,1878069770264969293),(1439,1261056276323049477),(1440,6896281736338437274153251925704708),(1441,828749752879423623),(1442,6789090952341408063621),(1443,1153061709118161055),(1444,828750302635237511),(1445,195720318345284),(1446,828750302635262087),(1447,197370860912734),(1448,77380587498732848476881044),(1449,828750303037956244),(1450,558506282278404130),(1451,1720444884563615838),(1452,1603335349655412804),(1453,828761849185075332),(1454,7748752016770491319457928652120096),(1455,7674624745370176069768),(1456,108312969494662),(1457,175930249535520),(1458,7748752016770343659936946055667744),(1459,855784546461073567),(1460,10067107911),(1461,1878051628054618189),(1462,14093884496544902422607),(1463,23891632196),(1464,1071984270166999137),(1465,9445881522748665872591),(1466,55616491367525793297211525),(1467,40047740004103236510405715578768728199),(1468,8892262976622471291020),(1469,1085494517682135185),(1470,6457081089159628685448),(1471,623979512796935325616924983431),(1472,1044962121103253700),(1473,1616862093402620014),(1474,29058629664),(1475,9371959400527962742919),(1476,1785050137593037871027922682454024),(1477,196819964190775),(1478,10367466530177341227016),(1479,463908148705787912),(1480,1860056473280626782),(1481,1531277205794529300),(1482,1396146123605008409),(1483,195720318345252),(1484,9445818456959444656288),(1485,14899396679),(1486,14898749463),(1487,42540427911504861461869535566367260834),(1488,123705863938115),(1489,1085494517749588104),(1490,5192923331761462141452026243301538),(1491,16980049987),(1492,8191300224714951295122),(1493,1535760461839351828),(1494,17248821315),(1495,1013431976714305603),(1496,9445818456959444811977),(1497,86442882012307466339172374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751070,get4 s2751070 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751070 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25e25dac41109f9 0x189442785c50e6a 0xc6c27c84f70396 0x25e616d8269063a) (w 0xb745dbc4891465 0x72c0f487ab1773 0x284204800e9777 0x1f404780a90166)) (q (w 0x76c42088470eda 0xb6c39a89d2977b 0x274e18e831b04d2 0x5da5dfc097116d) (w 0x185a5e0c1e903c6 0xc525e1c56d097e 0xfe45e2c019001e 0x2f2642083b5178f))) (q (q (w 0x1eaa5e5c0e70501 0xc645734bcd82d2 0x10145e34ae7863a 0x2f3e1a5837c978f) (w 0x13462b684d10c2d 0x1f1a370c53d0dc1 0x234c1894bcd979a 0xc6c07382d90862)) (q (w 0x9343c648d3862e 0x2f4e01e82b717a3 0x75c16388d31016 0x2f563d5817b08fa) (w 0x21225ebc2ed17a5 0x43c0718a0f045a 0x138425582370cc2 0x1bfc4d5829b0b9a)))) (q (q (q (w 0x23ac356864f0e6a 0xc6c21586f30dd2 0x14001883f0fc6 0x9a42d9831d062e) (w 0x2ef45d987c68007 0x16cc14d86ab0cfa 0x261e4c38150846f 0x3cc040823701fe)) (q (w 0x111c22488330f1a 0xe134815b0006 0x3cc03e811d02a1 0x7643e3878d0eda) (w 0x202c00181cb03a2 0x26ba001cbd517ae 0x1c4411bc31d062e 0xc5c18d842b0dde))) (q (q (w 0x2f6629c88469767 0x2ecc2238bdb9066 0xf25eec61b0b72 0x2f7440582ed056e) (w 0x12cc32d86f897bb 0x1bfc44e84e105a6 0x1bcc47581070c9e 0x202c071842b108a)) (q (w 0x1e340ec8449049a 0xe14001884f17ba 0xc5c41f87e30636 0x202a001cbd50716) (w 0x16cc4274385849a 0xc6c2e185d10e6a 0x8b44d644b3863a 0x12cc2f9861b109e))))) (q (q (q (q (w 0x193c0a1889d05a2 0x1bcc37486ad0cde 0x1124071842f1256 0x9a418b831b03b2) (w 0x1be631388468967 0x17cc2ea8bbd02f9 0x12cc3c6822f0df2 0x1b2a495c315103e)) (q (w 0x20cc22383650e76 0x4740a880670102 0x1e3407983170632 0x63c0be846b0966) (w 0x202c49582d1058e 0x2f54001846b17ae 0xe40f822f062a 0x18a42e8830713a9))) (q (q (w 0x13041db800e8967 0x12f427d492b8a02 0x5f40bd81df092a 0x13ea5dec629058e) (w 0x17540be81df1256 0x210424a85f70be6 0x211a495cbbd0c52 0x2f2626084ff1792)) (q (w 0x3c5e481e50ed9 0x5dc16685f30922 0x18a45de892b02f6 0x8bc4208003106e) (w 0x18a44a94003862a 0x1c0c56484e69257 0x2b245064953948a 0xc643b680a112a6)))) (q (q (q (w 0x20ca4a9c1d9062e 0x254e22489531402 0x1e34506c2b70b79 0x65c0c8800f12a6) (w 0x210448d846b092e 0x5620cbc92b106e 0x242019c2b70066 0xcc3c6809183b2)) (q (w 0x20dc07c82ed0322 0x169c2d681971256 0x24ac048883692a7 0x2462d385ad032e) (w 0x1e3415b81db1069 0xbb407c89530122 0x15e4165817d02f6 0xe18a822f0006))) (q (q (w 0x1c52048c3fb09fd 0xd1c22041978c9e 0xf6c22045799066 0x266c2704953887e) (w 0x21044a980189337 0x17ca564c0c50196 0xadc4054bbd8df2 0x134c0d888d302a6)) (q (w 0x20dc3d5813703ae 0x11ac2488497077a 0x32c060843f177a 0x119a1dec38f018a) (w 0x76422484e111da 0x124424b88370f56 0x2ef4521831708d6 0x32c56483bd0f1a)))))) (q (q (q (q (q (w 0x7844b243bd818a 0x2b2615b828c92cb 0x2f325dec5390c05 0x142a5e4c1d103ae) (w 0x17dc2a785ff0a4e 0x128425c80190922 0xc5c4208629087e 0x16cc06280cb063a)) (q (w 0x11041ed84d28a4f 0x43c64bcd887e 0xc4c16c880b1592 0x12842ff875d0d7e) (w 0x5a43d585b3087e 0x149c41b8bc9179a 0x32406280cb0182 0xef42e185d1109e))) (q (q (w 0x32629b85b88003 0xc6c073899d0501 0x14cc42343bd862e 0x26761ba8b310a4f) (w 0x16e4314861b09a5 0x5a40c78151133a 0x10fc22083db0182 0x202a4cec0c50196)) (q (w 0x2f2423e82b711a6 0x23ec0d8883702a6 0x10fc06087ab02f2 0x2674060c0c50196) (w 0x119a469c001058e 0x1ae447584678892 0x74c47d88370626 0x23ee18b87ab02f2)))) (q (q (q (w 0x22740d5867d0d3d 0x1f1c4058107039e 0x128447d816905da 0x314065815b087e) (w 0x234c3c682c705a2 0x8bc40f80030002 0xe31088468003 0x250c469c5b515cd)) (q (w 0x2676265843e91f7 0xd445e6c8d31075 0x22a43e384cd088a 0x11943748943117e) (w 0x15e44ce884f088e 0xf5c4c1876c8af3 0x10f40bb813307c6 0xc5411783471402))) (q (q (w 0x22a43e343e3818a 0x227c21e884f0372 0x260e0ec8a268373 0x2ea400181b70c2d) (w 0xb2430c499d818a 0x267445e817d059a 0x1e324cec0c5045e 0x22a44c187c7023a)) (q (w 0x10ec1ee899d109e 0x1ba433788bf0372 0x20cc22384650de6 0x207c2bc80ff07c6) (w 0x6e6000884b106e 0xcc35882691015 0x3cc16387550396 0x5dc0be88a911fa))))) (q (q (q (q (w 0xc7418d811d0f8e 0x1f9c210832302b6 0xce2e285b301fe 0x19bc0ec8ad10281) (w 0x112423286f30d5a 0xce07f80330f1a 0x250c41d85b50a29 0x1864374855f0ae6)) (q (w 0x4cc22481b708ca 0x207c18e83190f1a 0x6de41b80011096 0x16d41f1c8e90625) (w 0x9a441d81d105b6 0x2b2430c880b0ae6 0x5f407982c70592 0x6dc08e87c702ee))) (q (q (w 0x3fc21b8033109e 0x4425822f103e 0xc8c2d685a5106e 0xce3f381b90842) (w 0x132c1ee80031169 0x1e320dbc4cb0886 0x1124067880b1592 0x1ac4232843104d2)) (q (w 0x22a4163875511d6 0xc5c18d87c702fa 0x17142d9847b063a 0x110c1a38832886f) (w 0xb445e94579888e 0x9a42f2880b11d3 0x1ba449c87350e9a 0x10dc266857908ca)))) (q (q (q (w 0x6dc42785b30b8a 0x16b421083230066 0xc7418d87e70372 0x20dc23d822f103e) (w 0x1eaa019c0011096 0x23a418a816905ba 0x179413382691016 0xc6c2d985c50e6a)) (q (w 0x1d34374884b063a 0x32c21f41b79272 0x211c1c38bcc8373 0x20dc23286e91286) (w 0x11ec0db884f1096 0x10de425883708ca 0xb3416480030c29 0x5f456d81b88007))) (q (q (w 0x1f1c454884f0006 0x119437488bf086e 0x1382001c84b106e 0x11ec3e381b983a2) (w 0x20dc23288eb0dfe 0x1cba21bc4a11096 0xc21b81a9036e 0x212c41b847b08ca)) (q (w 0x5a40b880c08007 0x33c0a88081062a 0x6c439781b70862 0x212c23d83170636) (w 0x202a060c11d0352 0x76c15b87ab01ce 0x5c6067815102aa 0x6de374894315cd))))))) (q (q (q (q (q (q (w 0x20ec2da81710862 0x1084191834b0102 0x474060843f0886 0x11ec18b831b0fce) (w 0x3cc4c340c19096 0x5c6005808102ee 0x202c21bc2191355 0x2f322bcc5b5056e)) (q (w 0x5c418a80cb08aa 0xeca0b8c6e91286 0x15dc39ac34b0a6e 0x128430a86190c42) (w 0x3c04081d10356 0xc5412182cd0592 0x5c407f80c515b6 0x19fc45f88a9109e))) (q (q (w 0x56c42086f30dd2 0x83a0b8c7c71096 0x25c19b80431592 0xb2c163800f0102) (w 0x2b6c18a8177047a 0x2b7a021c841018a 0x11541a585370b52 0x1adc45085791076)) (q (w 0xadc40582db0626 0x207c0a881550396 0xb2e16d8a60841f 0x10d42da82191016) (w 0x110422a83751076 0x20418a80cb1792 0x10c40678043041e 0x1e3441980c102e2)))) (q (q (q (w 0xcc0018449088e 0x8bc40f83170636 0x4425883708f6 0xce4208bc68007) (w 0x5e411e82c9157d 0xcc27f895103d2 0xb2430a40438fce 0xcc4bc40c1859a)) (q (w 0x202c4e9884708d6 0x32e2e285b3056e 0x22520b8c6230b71 0x213c2d985c515e6) (w 0xc7418d84a10976 0x10c423417984d2 0x5e4065884f0c46 0x16f2021c2b71016))) (q (q (w 0xc02180cb975a 0x207c11780011096 0x1c743ac88948087 0x83e25085b315ce) (w 0x18b41078a511075 0x22a616e8a32859b 0x72c0c8846b0f56 0x64631684ff09ee)) (q (w 0x8bc4238033059a 0x4425881f0006 0x8be31685b88003 0x14e4419844b1409) (w 0x2b9c38f89e5108e 0xc64293883b0b6a 0x213c31185b9062e 0xc021878d0002))))) (q (q (q (q (w 0x79427f4001903e 0x1db45ca84110f8e 0x86429d87210d5a 0x20ea001c51315ce) (w 0xd6400180438a4e 0x5f2474c4bb0c46 0xd34480843d083e 0x23a441948fd8022)) (q (w 0x188c25d80c111fa 0x10fa474c001103e 0x5247ec43d00c6 0x21040c8840507f2) (w 0x23f420f88470323 0xb3442349019096 0x23a4427884b1202 0x1bba166c81f0002))) (q (q (w 0x2ecc1c2484d909a 0xb3441b847b0892 0x213458f42cd9096 0x13ea426c47b088e) (w 0xadc2db80fd0926 0x20dc5e0815702a2 0xd4c4198015109a 0x110c20f834d00b6)) (q (w 0x24008884111fa 0x83c42748e98242 0x21345ed420f8976 0x212c474820f106e) (w 0x207c166878d0086 0x16dc2f840438002 0x17d2107c2c713d2 0x5ec1768291032a)))) (q (q (q (w 0x16942d6841f041e 0x23f440582030a9e 0xc5c11b850f0a16 0x6560048011063a) (w 0x2e9a107c3530885 0x293439742cd8af2 0xb343c68b950942 0x226c3ac81950432)) (q (w 0x1c8438c871d0d5a 0x10c293883b15ce 0x16e2021c001103e 0x23ec37441958df2) (w 0x20dc23d8449163e 0x23f420f88470322 0x11240db8b1e8323 0x213c311883708f6))) (q (q (w 0x65442585b90322 0x1c8435685788323 0x16fc0c8878d11a6 0x1cbc4ac85788323) (w 0xb6c41b847b12e2 0x16fc405826902f2 0x1aaa0bcc219086a 0x2e540e781ab0cfa)) (q (w 0x1bf40dd41b7820e 0x12f441b81d90cb2 0x12840db87c70e5e 0x6dc0bc878c836f) (w 0x56e0c8815b0432 0x212a0bcc2b90b7d 0x440f815b032a 0xf84283415b8086)))))) (q (q (q (q (q (w 0x64629685290446 0x110c1eb841f0029 0x1841bf83b30882 0x111c232419580b2) (w 0x18241f084d2836f 0x4b403084630a5e 0xd542dc844111fa 0x8bc42342238b52)) (q (w 0x8bc0c842238446 0x14b40308a990886 0x1d4444a42cd86aa 0x16e4313884b036e) (w 0x159c42784430942 0x18242dc41b78a52 0x20dc0db84430322 0x1840ca8833059a))) (q (q (w 0xd54111852d0a52 0x2104021815b1076 0x110a021c001103e 0x14b429480610c12) (w 0x149c1aa85b90446 0x16d42d9883b109e 0x6000881f0086 0x13ea021c1e909f5)) (q (w 0x38c217415b83be 0x18520c8c3170636 0x28fa0dbc61101b2 0x1112111c7210d5a) (w 0x16942f942cd86a6 0x11962d288fc8767 0x13e22bcca970bed 0x73c189460987fe)))) (q (q (q (w 0xce00a80328cb3 0x2f1233ec4bb09ed 0x210401946f9802a 0x210437c403387f2) (w 0x83e090820e8df3 0x1be2397c4b51295 0x11a237cc4b50972 0x274a3a8c4b70bae)) (q (w 0xb7c1de47598b8a 0x234e5d684f69083 0x2102474c2b70195 0x23a4405884184d2) (w 0x1244249884b0f56 0x212a469c8d308d6 0x283440548419082 0x21063d5884111d3))) (q (q (w 0x11ac248849309d6 0x7b43b648d391a6 0x1db64698bad0a02 0x2f64419844b144d) (w 0x41c0e788b90cca 0x12ec2dc87c7109e 0x12843b6878d097a 0x6ac16e816491a7)) (q (w 0x41c0e7865916c6 0x1afc33f84bd0f8e 0x213c42588950eba 0x128446986230c52) (w 0xe2c002883f0fc6 0x2f32002c76d0f1a 0x16e442381658a66 0x37421886e91286))))) (q (q (q (q (w 0x13dc23584930f56 0x1db43c68005175a 0x1640f83170636 0x8bc2da85390005) (w 0xef2001c2b70f1a 0xae40f487ab05b2 0x207c405826908d6 0x1be427b84ff0006)) (q (w 0x144238a511076 0xe5d685bd103e 0x12343d5844b13ed 0x1618b831908d6) (w 0x21443d58ba1175d 0xfa41b186cb11d6 0x1d418c83170006 0xc1f48075000a))) (q (q (w 0x107c47e40058896 0x123427988408357 0x2eec5d7436388d6 0x107c0008751109e) (w 0x20cc002878d06c6 0x162ee8003103e 0xc002840b108d 0xce0198846800b)) (q (w 0xca002c003000a 0x107c23443638916 0x41b180330ba6 0x1be4002884b0006) (w 0x420288468003 0xb6c13f40018006 0x1621a8bd08007 0x1152019c24d0571)))) (q (q (q (w 0x65429643638842 0x65629b834b15be 0x20da1c5c8dd0c01 0x211c29c8001000a) (w 0x171423d89d2800b 0x189c427884b0b66 0x20dc40f85b90c06 0x1d621dec8470002)) (q (w 0x10c6310884f0b66 0xef2234c44913e9 0x1440588470a72 0x226c4d788e8800b) (w 0xc7440f81650e32 0x212a0b2c317108e 0x16d40b28627109a 0x20dc40f85331076))) (q (q (w 0x1441988470002 0x202c23d843082cb 0x441b881f086a 0x211c313884b02ca) (w 0x2ca0b2c1650b72 0x1bba18ec409012a 0x11341c281911666 0x5943c68001106e)) (q (w 0x277a000c0051066 0xd241bf40058c3a 0x6460eb831282cb 0x110c03d83d706f5) (w 0x3fc14e43858242 0x10c620f843e877b 0x47c37cc07b02ad 0x1db608f8b0e8eb3)))))))) (q (q (q (q (q (q (q (w 0x16ea3e3c61b0b79 0xad400047e38c4e 0x3cc23e87aa903f 0xc541ba81551766) (w 0xf6c291806506ae 0x202c2df843f0882 0xaa452c85ad04f2 0xab60008123055a)) (q (w 0x6d430683d709a5 0x1d64017834d06f6 0x29d4114841f00f6 0x16f412d82a50a6e) (w 0x11ec425483f8b7e 0x149c29d8bb3101a 0x13542df883f1083 0x213640f82ad0002))) (q (q (w 0x2a7c22181b502ad 0x8a43108a3900b2 0x96c15281230a76 0x21344058527054b) (w 0x13542de85bf107e 0xab640f82ad0002 0x16fc4058bd91081 0x48c15682ab04e6)) (q (w 0x2c0a156c81f0002 0x8dc3d5871308fa 0x202c18a80cf01e6 0xdd4139827902aa) (w 0xc6c220816714ea 0x207c0008123062e 0x251c41f82a8846f 0x16fc53882370b5a)))) (q (q (q (w 0x207c000812309aa 0x8de15684471066 0xad411b80cb106d 0xfc0aa40cb8002) (w 0x16c5954237806e 0xe4c26942ad80b2 0x6d419d860d0a4f 0xdb41a381570b82)) (q (w 0x269c154843f06de 0x48c11b82790842 0x6d4269436d856a 0x16f4154838f0c1a) (w 0x16b420f8947046a 0xd34017875906ee 0xdb418a85bf02ce 0x59e3f38123046e))) (q (q (w 0xce211ac5330fc5 0x40658123046e 0x32c0b38000846f 0x32c48488468197) (w 0x1d040aa40cb846e 0x8de25d861082cf 0x32a18ac4bf16e5 0xaba065c001056a)) (q (w 0xbfc0b54339860a 0x10fc1aa804c82d7 0x2540cf404d8886 0x136432242ff8926) (w 0xdb62e2897d12e2 0x19021bbc1d9131d 0x2d1a3a0c0d701d2 0x1f9e2e883070c36))))) (q (q (q (q (w 0x1c1a40fc47b1449 0x1e6400780150032 0x122c20f872e907f 0xb26164817a8e5f) (w 0x21061f983ff0029 0x92a426c937115d 0x17bc12a8851858a 0x3c36242558be6)) (q (w 0x107c54246c590f2 0x237608c891e91a7 0x28ea0e0c2c90381 0x48c22142c981ee) (w 0x9941f2857691d3 0x240631687fc91f7 0x240448fc24d0fdd 0x254615b87851297))) (q (q (w 0xa4acc5390ff9 0x1ff2001c1f303ee 0x260e40089798c4e 0x20144c3c6210ff9) (w 0x267648087ee931f 0x22b2001c0031305 0x1ff24c1c48305ba 0x16f24e9c2b3101a)) (q (w 0x277e224899d933a 0x27a615989010b79 0x7d403a86430281 0x27a43f781d903e6) (w 0x190e07f82b313be 0x190c3f589590b7d 0x1d44c246438566 0x2dfc1148a710fd6)))) (q (q (q (w 0x7cc0fa89df0912 0x1e8c15581351002 0x9cc5108173019e 0x2a8c3fb89d314b2) (w 0x5ce0f882b30c86 0x1a1c336844b0285 0x1a1e06780751676 0x1a1c4c2c9590fd5)) (q (w 0x1b541278aae8d0f 0x1d9417d80f10496 0x73c0e987bf0f46 0x93e3fb81f10396) (w 0x93c343894b0b75 0xa344b9828b0556 0xacc551827302e6 0x210a0b9c64314b2))) (q (q (w 0x110c21f804d1472 0x2964554860d0592 0x9cc3fb81f10246 0x2b040b987850566) (w 0x16ee196850e849f 0x190e0fc81f31136 0x48c59582a514b1 0x1c6428d833d0b7a)) (q (w 0x1ff429c87eb0c86 0x1e1415981f903ea 0x20143f985b102e6 0x5ce15985bf049e) (w 0x5cc51185330705 0xacc4e9824f13d2 0x93e091844082e7 0x16ea152c4bb11d1)))))) (q (q (q (q (q (w 0x2bda1c1c1f903e6 0x18a42dc4687856e 0x14323b2c9590dab 0x12cc17281370a9e) (w 0x2e5451f87bf100a 0x7e43fb81f103ee 0x1a0445086831136 0x1d943f580750466)) (q (w 0x1a1c3c281f303ea 0x1e120f8c1730fbe 0x1fbc2de82b7049a 0x159c45741f183e2) (w 0x7c64bc81f08967 0x263a343cb4f0a2d 0x1d960b987df0b66 0x16e43d1c5330ff9))) (q (q (w 0x1f7c2da87f30eca 0x25442dc476582e6 0xcf454c47a38f46 0x28fc28d80ff100a) (w 0x7d44508943053a 0x26120fcc1f903ee 0x7e4340823300ea 0x1e8c3f989010b72)) (q (w 0x5cc3ef81f303ea 0x247c15b87850eca 0x16f20f9c2b70f0a 0x1faa0fcc1f3130e) (w 0x16fc31785390c86 0x13540f881f30b7a 0x7e44028a3f0d4a 0x7d40fb81730fbe)))) (q (q (q (w 0xbd20b9c1f3133a 0xb4449f41f18ace 0x7de1c187ea83e7 0xe0b980030fb5) (w 0x14020fcc2b515ed 0x14cc0f842f587ae 0x16e429c81f683e3 0x26aa0fbc69d0e22)) (q (w 0x16d438a86438d5a 0x1f7c3f587f30706 0x16e415a85390a66 0x7dc36787850b7a) (w 0x7d60b987db03ea 0x7de2e2874f0bc9 0x201432782db08f6 0x188400188010fde))) (q (q (w 0x1f6c0fa86270c5a 0xd8a001c7fd02e6 0x10444674173822e 0xd8e2ab85f683eb) (w 0x146a1c1c4910af1 0x104427f45799736 0xab41c846cf83da 0x32e065878c8ecb)) (q (w 0x12ca3c2c2b3156d 0x7ac17f44b38c3a 0xc96224832485ff 0x2cc23c6c4851679) (w 0x174415e47a38022 0x1ede0eb87b6857b 0x2a7a04cc3a50131 0x7745bb47bf8566))))) (q (q (q (q (w 0x95e30d82568fb7 0x2c1a3efc61b0579 0xe945b547eb8896 0x1fce1598b868fdf) (w 0xfe1be803f14b9 0x6621bec5b10d0d 0xe320ccc0090022 0x26ba343c46d08f2)) (q (w 0x16d432147f78a0a 0x2d431f46438432 0x143c14e802b00a2 0x248444d88a10506) (w 0x413486830d02 0x81c2da8505052a 0x168205ac0030432 0x154c31f85c7083a))) (q (q (w 0x14343b380250756 0x12c32187150a1e 0x192439180b50466 0xf3c14a80010d26) (w 0x14142da82190a36 0x2e2c2a0820704d2 0x20e42d040b58006 0xc1d58b250b92)) (q (w 0x173c20d85a08c93 0x143c28680b50c92 0xa5400086430e2a 0x12c5c58541079e) (w 0x16d410c851b0466 0x82c14145a18a0a 0x19263a2842a8b9f 0x2ed2391c61f132d)))) (q (q (q (w 0x249c14347458c4a 0x17c423582d1085a 0x123c48d47fd8bde 0x65c28748018ba6) (w 0x27bc35348058506 0x1a9e2cc859f0bca 0x17da421ca150a2d 0x1b92175c55705d6)) (q (w 0x3f2480c121022e 0x111207ec0110012 0x76c0bd491b883e 0x10aa0bdc1c70392) (w 0x22ac47584850dda 0x18c432f80ea8393 0x3dc59046ed8006 0x45c0778152923f))) (q (q (w 0x166c2a9850a924f 0x9a416d836c927f 0xbd617a84fa86db 0x13f24a5c61b132d) (w 0x181a4a8c4050926 0x94c42849599136 0x24340cf81a104c2 0x13c08741c38386)) (q (w 0x110a087c29b0532 0x110a129c06100ca 0x2622428c05700b6 0x1e406849798696) (w 0xfec00740d18012 0x73c0a04985880e 0x13941d284e0930f 0x263e0018a6c874b))))))) (q (q (q (q (q (q (w 0x1d9a4cec0031349 0xc31847678006 0x1e00180068c63 0x20e231ac0030c69) (w 0xc32048398006 0x1bc600186f08c83 0x1a4a31fc0030c7d 0xc34a46938006)) (q (w 0x1a3e001868e8d2b 0x2d0232dc0030cb5 0xc08849a58006 0x244e00189128223) (w 0x29ca170c00305c1 0xc5aa49d38006 0x27a60018ac693bf 0x244a001c0030e81))) (q (q (w 0x164c525474187d6 0x280631f869293ef 0x74450ac20712f5 0x2772525c4ab13ee) (w 0x2e143ae4a4d81c6 0xa0a525c1d11496 0x543964a61840e 0x29b64328019001e)) (q (w 0x20fa539c6410719 0x158a542c497091e 0x167428b456383ae 0x10fa54bc943053a) (w 0x69a54fc4210252 0x2a8a0d2c1a50362 0xd5c22141b18562 0x159c20a4ab7809a)))) (q (q (q (w 0xbc220ac3d506ae 0x1862563c2390486 0xb645e54ad1926e 0x29ce1948a7295b7) (w 0x2e52573c47b0371 0x12b44c74af38432 0x10da256c5fd1126 0x1a0634088a10b62)) (q (w 0x44031805f02f5 0x89e030822682f7 0x26ca53dc06114f5 0xc824d9c06300be) (w 0x79c0a880f301da 0x251e4a3843e960f 0x8de2a4854d046d 0xbda587c2d30d29))) (q (q (w 0xa2e145828f01ea 0x1fda17bc6410d8d 0xad42de46c7865a 0x275618289d4963f) (w 0x2c864a18b390531 0x38c4244b318d5a 0x7641268075102e 0xb6c5494b33865a)) (q (w 0x2a4e2a3854d05a2 0x2ce62208b0d02a1 0x11a259dc06506ad 0x2cf643e846988f6) (w 0x21e25a0c9431715 0x22025a3c5b90c4e 0x86443c836d0c42 0xad415b882b102e))))) (q (q (q (q (w 0x15245b8886f0b7e 0x2d1c43e85b90a96 0x2d3e31688788a97 0x152e2a588650b72) (w 0x1e625aac469102d 0x21f45aa854b049a 0x152e5a3854b0f32 0x16e42a58b4f10c9)) (q (w 0x21941268b548a97 0x16f4313887d0c5a 0x246440b4b4790f2 0x138416882db0dfe) (w 0x5ea5a7c47b115a 0x16b41ab8a390616 0x1f4c08e843f0886 0x92412284a10956))) (q (q (w 0x5ee440839d0732 0x4743d18a8d0d69 0x7443bc87d31686 0x152c29c85330396) (w 0x21e42de862d10ca 0x2d3a122cb470f32 0x22042e28a7f065a 0x1e640bd862710fa)) (q (w 0x18843168865168e 0x21e429985390b7a 0x219422382450a96 0x21e453f85bd0c5a) (w 0x27bc4e7417b8a96 0x132124c5e1048b 0xc2e0f1811d151a 0x1afc40b8a930625)))) (q (q (q (w 0x11342728709049a 0xfa42ec84a103b2 0x5ec2db85470b0e 0x152c43c8a7f0a92) (w 0xe6411b88648733 0x152c0bd85b71102 0xe66472827e846f 0x81c5498269086e)) (q (w 0xadc41588170b6a 0x21bc11b8799056a 0x5ec2db88790a66 0x11ac59942378a96) (w 0x16dc2a3854d0bde 0x2cf40bd844d0a96 0x29fc3cc824d102e 0x10443bc439d8a96))) (q (q (w 0x21e42c3839d10ca 0x5ec2db85470a92 0x17c1ab439d8a96 0xe6610383988a8f) (w 0x16cc299886f086e 0x152c2db8a93046e 0x20ac15b881704d2 0x21e40bd839d056a)) (q (w 0x8de225884882f7 0xa621cec1030279 0x15842fd454984de 0xcb44a7454b894e) (w 0x11cc371454d81c6 0x267428d45d9865a 0xfc636f83f08bf7 0x1ad610483350a1d)))))) (q (q (q (q (q (w 0xfb41958b5909cd 0x2ee05d81108657 0x13e236fc07506d1 0x85c37846e3881a) (w 0x11e427347798d1e 0x1f4e10a82968f33 0x9fa40bc5950a2d 0x1ab432789ab0456)) (q (w 0x43c00386609057 0x21961f4837a8cc3 0x1bc2437c32d11cd 0x187c4df487981d2) (w 0x17412e822890fb 0xc14473c1c71103 0x10aa4a7c1df0672 0x1e824f7c33316b2))) (q (q (w 0xce63d487bd0672 0xa1a4a7c4c3129d 0xde253fc20705b2 0xaaa549c5350816) (w 0x845914b338562 0x2cce1398b329647 0x8a22e6c5cd0bfd 0x12543da4b3d80ba)) (q (w 0x78c3d04b4790c6 0x145e4ce8516969f 0x6260c481870625 0x26f2125c17b0495) (w 0x5ec17349bd82f6 0x28860bd8a2085cf 0xb9249bc17b126d 0x5ec46f42e582f6)))) (q (q (q (w 0x2aae0bd8aaa91bf 0x1d4a554c17b1551 0x5ec007475382f6 0x560bd8014801f) (w 0x1200cc17b0031 0x5ec5cf400582f6 0x2d660bd8ba496ab 0x19e23edc17b0fb5)) (q (w 0x5ec35d467982f6 0x9560bd82548d77 0x21320cac17b0329 0x5ec420484d82f6) (w 0x26160bd89849083 0x2b420e1c17b0385 0x3c399417b82f6 0x1e8452487bc95a3))) (q (q (w 0x6437b4b6b8f52 0x6436e4b73801e 0xfcc420800f16ef 0x5437d484187fe) (w 0x18425bfc00f0032 0x23ac4e74b858b46 0x6400a8ad0970f 0x2e6e13a876e95a3)) (q (w 0x71a5cfc3b70bdd 0x46608c80a50382 0x2e863c180e30f85 0x9fa2f4c2db0bd1) (w 0x545bb4ba58b32 0xb4c3494b77801e 0x1e4c0718810974f 0x2e965d285e49753))))) (q (q (q (q (w 0x2eb60ff81fb051d 0x20625d7c5050a1d 0x1e225d9c79b01c6 0x2ed64f5878101ce) (w 0x17d404980950ab9 0x2d3c3d845f5834e 0x7843b0493d927a 0x79c3b14b4f83b6)) (q (w 0x235a5a7cb4f0f42 0x92a5ddc61f05ce 0x219217dc30105f6 0x21960a184e500ce) (w 0x70a34cc6990f15 0x3e438341c382d2 0x115a5e0c78101e2 0x7b43b044578b8e))) (q (q (w 0x545b94bc583d2 0x2f1e23e87bc96e7 0x29ca0e1c1130385 0x4ac3964a73865e) (w 0x3843204bc9824a 0x5c0e14bcd81a6 0x23ac28289ee8387 0xfe427e49ef9136)) (q (w 0x27f412544fd8c56 0x78c0a949fd85f6 0x7a40a94bd18236 0x1ec406e879297a7) (w 0x1e8406e878297ab 0x2408f80fa97af 0x186c46b40fb817e 0x92c326816a91af)))) (q (q (q (w 0x2f66208850082d7 0x2a3a2b8c5710b0d 0x9142f24a8f85da 0x2f6e2b58b70848b) (w 0xa4a5eec5030a35 0x14aa5efc0f51442 0x273a5f0c5fd0abe 0x124c00c4be391da)) (q (w 0x24b42154be5891a 0x2e365c68140925b 0x1c8a26bc4d711bd 0x116424d48df8ae6) (w 0x24b6196892c8937 0x2f9e245849115a1 0x244a5f4ca390641 0xaba5f5c48508e6))) (q (q (w 0x101428043018602 0x2be657c831297db 0x2b6a5f7c493107d 0x130c0ad4bf19242) (w 0x2fc65f886a482b7 0x1a1a5f9c2690535 0x12545dd4bf58006 0x2fde16881a69777)) (q (w 0x16825fcc0e70f79 0x1a5c19a8bfb9286 0x14143408283100a 0x2b125fec269040e) (w 0x2f8c26e4ac5840a 0x1c2c3448bfa97c7 0x1414103850d0e2a 0x22842a4450d84d2))))))))) (q (q (q (q (q (q (q (q (w 0x184c1f089be97f7 0xc5c53946138ba2 0x193c3888606862f 0x2dc2539c6f30dde) (w 0x7cc3034bff8abe 0x174c2f941f3850e 0x3006030852c8c0f 0x1682601c6ff09b9)) (q (w 0x226c211871d0d6a 0x81c28286a50d52 0x5436d4c0584d2 0xa1a603c019001e) (w 0x301421b4c09945a 0xbbc2b7884c9817 0x1c445cb42ef85ce 0x240e48189f6909b))) (q (q (w 0x1ec2606c97d0626 0x9ac2fd4c0f83a6 0x71a136c59d04da 0x15dc45745fb85f6) (w 0xad408d81569823 0x304e31f8ba68237 0x209455cc2b51571 0x2b16562827e982b)) (q (w 0x2c21dbc3b70e8d 0x7a42804c1783d6 0x30463098c109833 0x17ba60dc2c505e1) (w 0x9a456d43b7876e 0x240e48189dc983b 0x246a231c46302f9 0x187c18a4c1f898a)))) (q (q (q (w 0x2fce2d98bf2862b 0x20e2610c62d1731 0x133c002431b8636 0x1bb606586ec800b) (w 0x152a21bc5b5086d 0x28840b5454b8b62 0xbbe30e82ee82d7 0x1a9a41ccbad1379)) (q (w 0x12f418546a78912 0x1536225854c8617 0x4624dec2731735 0x2eb455541198022) (w 0x168610385a09557 0x4622ffc5b10bfd 0x3b40e14119872e 0x2e6e31480c88387))) (q (q (w 0x10ba611c2b714e1 0x14e43f14c25865a 0x72c2508c208fc7 0x2136426869c9843) (w 0x1682613c8e5086d 0xaba614c9430846 0x2a744fe4c2b8b4e 0xfcc00749fd85f6)) (q (w 0x2cc43744a9d87fe 0x74c09e4b318de6 0x19463288664985b 0xc4a617c4bf15b9) (w 0x7643c049039206 0x1041c04c3183ae 0x1f40a84041806a 0x28d651a87909867))))) (q (q (q (q (w 0x1eca61ac0e70f51 0xb141844c3781ce 0x30ee3138a509873 0x30f63ca80dd0f65) (w 0x92a609c0e91825 0x17ca57dc2e515f6 0x226c0f94c3f8b46 0x25620f9c2071242)) (q (w 0x223409e49599242 0x7fc0fe82aa911b 0x310e16a86929883 0x2f862d185c317c1) (w 0x2aa622c2ef1249 0x1a544cf409b8136 0x267e134896c8157 0x161a2a9c7250aa5))) (q (q (w 0x8f418447258aae 0x15b44a542398472 0x193c5918a60988f 0x14345cb87150d12) (w 0x143610c8269040e 0x9a4286828912d9 0x2c8e60481428513 0x1b121b3ca4706cd)) (q (w 0x7c43fa4a478ba6 0x65c1434c098402 0x312e1fa837e9893 0x1d1a626c26f1401) (w 0xe7c1914747948e 0x12fe25f88de948f 0xa2246fc2eb15f5 0xfac1c64289984e)))) (q (q (q (w 0x310c1894afb87da 0xfb424084e6989f 0x1f403b87328903 0x314e067828698a3) (w 0xe3262ac59f12d9 0xfdc0b24c5787da 0x2d2c593836082cb 0x316e16c888898b3)) (q (w 0x31761fa8401001d 0x25ea371c1eb0dc5 0x1d8262fc2d903ae 0x12ec21e4c6183ae) (w 0x319616d889698c7 0x12ec2e082a10c29 0x319e56b88768b83 0xcb4402859f125d))) (q (q (w 0x319c43f4c69840e 0x11244314c6790da 0xa845584c6b9532 0x31b631185a50c2a) (w 0x2cd4388874b1599 0x1d2e2a2853f040e 0x2964114860d005d 0x1d2c40a8b330362)) (q (w 0x21ec09185130b7a 0x215a637c2b50f8e 0x11243cb8c6f088e 0x31be633887f1052) (w 0x20a4638c2b51561 0x31d629c887698e7 0x185c1ee817106ae 0x2a9c21e88fd0542)))))) (q (q (q (q (q (w 0x215a63bc6230976 0xf7422581b70a72 0x31b445a817118d6 0x31dc31184bb0b4a) (w 0x31cc3cb8ab10a26 0x21fc4148c6f10c6 0x11a443d4c6b98ce 0x31a2637c87f0f8e)) (q (w 0x31e60718c738a86 0x205263dc62110ed 0x2ac44318c6f049a 0x6436b4c6f90fe) (w 0x238263ec015001e 0x21ec63c885718ea 0x20a4159881508d2 0x1e5c6378c6b10fe))) (q (q (w 0x5400786d698d7 0x2a7c21882550922 0x12ec4df85d10ff2 0x187c4df83dd0606) (w 0x1fe654c84bb0e46 0x250c14085930a29 0xb6c3a787430c9e 0xacc40a8acd01c6)) (q (w 0x2a6419e87f910f6 0x150c2a085450a7e 0x31da28ac82910c6 0x10f23fcc5130872) (w 0x20a425d87f918da 0x31bc63588630a2a 0x1456633887f0f2e 0x16f23fcc2b51051)))) (q (q (q (w 0x21fc28a87f918f6 0x1fe656688148a2b 0x26fe2a2853f1599 0x319e4a384a10c01) (w 0x31ae15a880d10ed 0x2dbe42b832d16dd 0x150c1be886d14e2 0x150430087551136)) (q (w 0x14621bec215056a 0x148c43685b11706 0x1284221833d14de 0x150c2a0854506fa) (w 0x26fa1bec2150246 0x205463387551156 0x21ec1be82ab04e6 0x48c2a082b518d6))) (q (q (w 0x31a440a437d9052 0x1b5c29c853c937f 0xfe40178347153e 0x150c56089be98cf) (w 0x2d1c22580dd0c56 0x14541be87971052 0x319c27b885709aa 0x21dc1fc862b1052)) (q (w 0x2a7c29e86d6937f 0x20525a3c02f068e 0x1d2e16889730e96 0x2d1e1f98c75168d) (w 0x2b0423589f51029 0x18b443b4c6789ee 0x319e2258c6718d7 0x215c63383fb0eed))))) (q (q (q (q (w 0x1e5c4df887b168e 0x1dde414851506fa 0x26fe4c9844b1461 0x215c1a58b0510d9) (w 0x150e2a18541137e 0x1d0c4a18749067a 0x1d244a18542937f 0xcf43a58b190e86)) (q (w 0x73c44b454390f6 0x21ec2a2853f0e96 0x150c221812f0fa2 0xacc4df87f88a87) (w 0x4c41298443128e 0x151429f85430dae 0xdf43cb887b153e 0x31f2129c8290a2a))) (q (q (w 0x31f22a1c48b0922 0x10c42d2874b973e 0x107c3a547f9887e 0x1d41b3474b8b4a) (w 0xcf41b888570896 0x1fe407f874b087a 0x13ec2dc83e90396 0x94c2a1862909ee)) (q (w 0x14541be87970eee 0x18040f9875484a7 0x2bdc159881501c6 0xd9e2a186290a82) (w 0x2b0440a81cf18c9 0xd9c43d85450a7e 0x12e43e8879718d6 0xdf412984a1097a)))) (q (q (q (w 0x218a129c8290a2a 0x10b21b3c797049a 0x31cc42b453f9316 0x215c226881501c6) (w 0x23344a28b348a87 0x16c419e8541040e 0x1f422a2c34b10da 0x12842558443025e)) (q (w 0x38c52d88648e97 0x1d7433784190892 0x1d6c478875511d6 0x1124071813c8eef) (w 0x1ddc22080ff0ff3 0x7645ab875d0cde 0x21da2a2c5450e96 0x21b4234887b1876))) (q (q (w 0x20542a185450b62 0x1e5c129886306ce 0x94e414851506fa 0x292a1b3c5370a51) (w 0xdf64f687d70e7e 0x284a28ac4a909c5 0xb740eb84831466 0x18b440c4543856e)) (q (w 0x206c2a188110a8b 0x1ee22a1c2b70f4e 0x28523a5c7b10c5a 0x220a3bbc269039a) (w 0x251643488658c5a 0x1adc4be865d0ef1 0x9a40c28189030e 0x2b12072c0e501aa))))))) (q (q (q (q (q (q (w 0x60410b864f0586 0x2ab451989710e9e 0x171413480d501ca 0x60c32e891281ab) (w 0x2b3422883d1075e 0x1d3c44a85fd155a 0xa0434b864f117e 0x17142d980d513ba)) (q (w 0x18b443b888501ab 0x21aa072c2690c46 0x218c433862101aa 0x32c3a5894501ca) (w 0x150c134873f026a 0x2094316882c81ab 0x20c206ac2b501aa 0x1cfc3e28a4b0712))) (q (q (w 0x1f543bb87b881cb 0x150c15a80e50e7e 0x1ddc3ec418181aa 0x60e0eb84831466) (w 0x60c3d08a4b0f79 0x3940c0862106fa 0x3542a1873f056a 0x225426c8aac81ab)) (q (w 0x1a5c32788bf0e9e 0x6061d8808a81cb 0x1224140895b0bcd 0x2a1a0c1c2df01ce) (w 0x24a20c2c0e71756 0x9420c3c205065e 0x63c0ba41898c3e 0x17cc0d780c5058e)))) (q (q (q (w 0x122c27d85d30862 0x73c3b1418f8e5e 0xb1e03282ae8587 0x105a1bec3470879) (w 0xe2621e85af0a3e 0x29821d8c32d1695 0x12e41be451f8fd2 0x2a7c29e832286fb)) (q (w 0xfcc1a3837d005e 0x153c4dc437d8972 0x23ac44d85f7085e 0x150e25c8adc885f) (w 0x2dfc18f86bb1525 0x5400c800f0d8a 0xf5400a83568bcf 0x24625c80908e5f))) (q (q (w 0x4ca3a5c4b5031d 0x17ba3bbc441097a 0x117c26947e9959e 0x10ca22fc4430882) (w 0x19bc0708143004a 0x251e37f88eb0e12 0xc7e0988129063d 0x860a080210279)) (q (w 0x2ca4dccb1d0d1d 0x12ec43e49bf881e 0x50c02389a490fb 0xe3250acaa1027a) (w 0x1245004a3188de 0x296e2d6843c8093 0x2a1e19083230879 0x157c2b385fd0dc9))))) (q (q (q (q (w 0x2a4e0f281f48acf 0x10f2550c62d14a1 0x1ada562c5b91626 0xb645254acf9722) (w 0x8fe5ff823e95bb 0x20e2582c2db1495 0x5040a180ff019e 0x282436f880e9627)) (q (w 0x31a42cd8c24966b 0x7f4100852c968f 0x132c2628ad09697 0x25b4072897a96af) (w 0x396134820705b6 0x242437b836d0fe1 0x4c21a87330e7a 0x297c4018017001a))) (q (q (w 0x30843f84b918a72 0x9a41b6864512fa 0x17145c882b50dee 0x297c399880305b6) (w 0x5c37a8539086a 0x1ffa5c8c013001a 0x8ec1454b9f977a 0x7ee12381fb03fe)) (q (w 0x1bd448480e50fe1 0x3400b873d0dee 0x8645c840e58026 0xad40ca86f70df6) (w 0x804009800d002e 0x8ee3f187fe83ff 0x200c0fd80e50e65 0x2e7c40381ff0476)))) (q (q (q (w 0x396009800d002e 0x81c4b681970b75 0xb6c3ff8c090a0a 0x1bdc401873304d2) (w 0x1b6c39e87c703f6 0x5c009800d01ca 0x65e60487fe81cb 0x7fe2e8861b0511)) (q (w 0xad437b82b70e66 0x5c009800d01ca 0xe644d5423b832e 0xadc39982db04d2) (w 0x4c00682b50dee 0x16d411d8803002e 0xad437b81970432 0x4c006801701ca))) (q (q (w 0x4c11786f481cb 0x1fc40cbc017001a 0x39440387c91496 0x5c21a873305b6) (w 0x268a11dc013001a 0x159c3ae864f0456 0x3400b85b306da 0x1fd416d85c50026)) (q (w 0x1bdc15a8956848f 0xa26009800d002e 0x29ac55082470fe1 0x7f43fa852d0a56) (w 0x7f640382410402 0x65c3f8821906d9 0x8ec08e828903fa 0x3400b84350e66)))))) (q (q (q (q (q (w 0x65e07288070026 0xa220fecc271345 0x3400b86f70246 0x81c0fe42018026) (w 0x1ffa11dc2db03fb 0x90611d87f50a66 0x9043ee82b703f5 0x65e10085dd032e)) (q (w 0x7ee15b880d0ffd 0x1ffc61d8c0b0df5 0x65c40181fb0e66 0x39440382010b66) (w 0x1e1c009800d002e 0x65e46a84b081cb 0xd820fdc4bb0e45 0x9061e48201867e))) (q (q (w 0x1822123c561032d 0x3a433042898926 0x21e2145c26901ae 0xd5c222439981ae) (w 0x185430b85a50ada 0x14ae1ea83568963 0x1a722b3c0e3168d 0x182613486971852)) (q (w 0x13ea2b3c44b0acd 0x175c0db4661876a 0x167425e85788e47 0x4bc4fe457981fe) (w 0x1f8e08e89408e7b 0x31323fac4a1150d 0x84571829b00d6 0x8631d89990282)))) (q (q (q (w 0x18ee06980e10c7d 0x141a403c4bd0f91 0x14a6296852904be 0x46626081e30231) (w 0x63a260c4b511f9 0x1654496452d8c3e 0x23562f088798b2e 0xd943f783410635)) (q (w 0x2a923f7c32d06d2 0x1714398822d0aca 0x8b615f82e10d2a 0x1b120adc62302b5) (w 0x140425b82bf87fe 0x1cc631184fb05ea 0x1b82496c0790135 0x1dfa1a4c5370692))) (q (q (w 0x25061938381081e 0x24844558a6712d9 0x24844558ba492af 0x61616f81849333) (w 0x221a4d1c5051161 0x21bc21549fd88f6 0x139a437c8eb1136 0x10c2533c3ed08fe)) (q (w 0xb6c4bd4a6b898e 0xf741f08442954b 0xd845b484dc87c3 0x2b7e6008ade968f) (w 0x20124afc35112bd 0x3140ce4b698a0a 0x11740be40bf817e 0x13841e383ee88bb))))) (q (q (q (q (w 0x76c0e143c789ce 0x2da61038b688387 0x13da5c8c4b50861 0x274a5cfc3f90c5a) (w 0x11345134ba58892 0x2eae29c85be944f 0x1dfa5ffc44710be 0x2e8c43a4c018106)) (q (w 0x1c443bf87f7081e 0x20c4134896d0d3a 0x30044a082db056a 0x11243cf82b7103a) (w 0x217c29c8a5f110e 0x25224a0cbff088e 0x252628287f70432 0x2ada52fc53914bd))) (q (q (w 0x148454c4ab7897a 0x12ec30a86110542 0x2b64150861697ff 0x16942328aa718c6) (w 0x12ec31180c917fe 0x2b1440c4bff9562 0x119455382a10c2e 0x2ac425d86230b4a)) (q (w 0x30065da8848958b 0x2824235849300ea 0x14e427b880f0896 0x15dc5c88ad1080a) (w 0xc0c15083e1039e 0x275430a86110f86 0xad44ba8bff158a 0x12ec31182951562)))) (q (q (q (w 0x2e9434749d582e2 0x1c2435f866f16c6 0x128426781bb0f86 0x2b160ec88151016) (w 0x139c56a83ed0e81 0x19bc4558709163a 0x1a4a5d2c47b0cce 0x302623d88ab163a)) (q (w 0x1bfc2738ad515f5 0x41431f86411812 0x2e945768b3f144e 0x1a4a513c47b03b2) (w 0x45c2204aed938a 0x2c5e2248b1695f7 0x1aee35d8347001d 0x14a41c783d90691))) (q (q (w 0xed4568436786ce 0x2ab2294c45907ae 0x23063d688951182 0x2b425d2c13512ea) (w 0x110a604c40707f6 0xbd427b814907aa 0x124c5df4c218972 0x3cc0a84bbf8726)) (q (w 0x29e13280a69853 0x2e0e2d88b831715 0x2072626c6cf0ed1 0x2e942de4c658976) (w 0x2f9c568881b0926 0x11ac27584590972 0x2f62275cc650942 0x18b43b48ba583da)))))))) (q (q (q (q (q (q (q (w 0x1cca275c4eb1032 0x313440c4bd9822e 0x4845ec44eb89d6 0x31360768bd297b3) (w 0x14c22a2c54509d5 0x133c61c4531970a 0x2e1630d894b115e 0xae261cc1b309fd)) (q (w 0x13ac57b89d593aa 0x2b42275c81b0c36 0x125c2478b57188e 0x183c5c287de988f) (w 0x167c4e74b8596ae 0x1ab4475829918cb 0x8645c587210e32 0x204c2af8c678b6a))) (q (q (w 0x16e45c285331296 0x174412a846b1012 0x25a4407861b0fba 0x204440d881914be) (w 0x25d43e3494b89d6 0x2e1403a8324970b 0x28243d3894b052a 0x206452f8c47101e)) (q (w 0x186c2e887dd04aa 0xc9627588111036 0x125c46585551031 0x1dbc5ab87df158e) (w 0xc9412187e70606 0x90e40d861b0bf2 0x2862192c7c71035 0x186c57587c303a2)))) (q (q (q (w 0x21f4408844908fa 0x3042275c81b0486 0x186c52f88e10a6e 0x1e245da84ea8edf) (w 0x2d5c3ef82e70f4e 0x1dbc40787dd093a 0x25d2275c81b0486 0x204c275813518ce)) (q (w 0x203c4b488190966 0xb9c3d3847d0ede 0x1f7c457855f0fba 0x204430d849d16ae) (w 0xc9440d824310fa 0xb9c2b7881885cf 0x206c30d8243115e 0x11542d483668487))) (q (q (w 0x2e0a173c5370696 0x1ab410c85b31436 0x2062192cb8b0e42 0x1276407881b14be) (w 0x1340968127150d 0x11344f386f28967 0x119a275c49d00ea 0x12741ac84eb1412)) (q (w 0x1e9c09a8bb503aa 0x22fc44c89ce89d7 0x138437f86fd11d6 0x25a40eb8243103a) (w 0x1e9c23e849d06b2 0x86459889ce8edf 0x25a440d880d12ea 0x16c43d3847d06b2))))) (q (q (q (q (w 0x10fc20c849d1026 0x1f0c08e8443067a 0x1284121881d0956 0x206427587890ede) (w 0x1dbe61d881889d7 0x206a275c81b09d6 0x1c6c42147e78ede 0xcac59248438d5a)) (q (w 0x1c0c57283b11346 0x2914475889b1286 0xcae28286cb0d92 0x23ac44d893f1849) (w 0x1c9c5e681430cce 0x2b92381c691071a 0xd043818ae911da 0x2cd450283eb07da))) (q (q (w 0x20544058a090656 0x76403a85b106b2 0x12742238243103a 0x1c2a381c7e71026) (w 0x2c9c489850b17f6 0x1414195836907da 0x8b42dd432b8432 0x1aa444d86b10e3a)) (q (w 0x9c451f897d0d4a 0x24c2116c5050b62 0x8b432086ed0d0e 0xcf41ae87290832) (w 0x3162116c8151016 0x1c6438f889b13ca 0x1cc036822d0a36 0x20544058ae10656)))) (q (q (q (w 0x158410c85050b62 0x11e418d422d864a 0x27da195cc250866 0xd7451f8b4709b2) (w 0x1ab445f8a450dfe 0x1ba437788eb1662 0x544067832b0de6 0x16c4033807300da)) (q (w 0x72c19285610432 0x125c2aa87e88657 0x26a422184cd15a2 0xd7419e89c086bb) (w 0x7443e1811d0656 0x25d410c8a09045a 0xd6440a87030f12 0x16c4275844702fe))) (q (q (w 0x141424e8243103a 0x203431387e71026 0x2812116c81b1032 0xcae282851b0da2) (w 0x2a245f38bed15a1 0x1014568435d8e96 0x125460044d987f2 0x15ec39244eb88d6)) (q (w 0x1da2178cac705e2 0x17dc2ea82f103d6 0x12e4568855515fe 0x72c26c84eb09ee) (w 0x1d2c2dc853b06ba 0xd64121844b1412 0x1d4289881b0c52 0x20442a28789093a)))))) (q (q (q (q (q (w 0x7ac280422d845a 0x8b43b788128487 0x12d4604422d9036 0x2b42178c4fb0a02) (w 0xbc424680910926 0x15144ea42f183d6 0xbc6178876886bb 0x28cc3d384890459)) (q (w 0xbc43d387ad03a6 0x1e24116835d103a 0x19bc09d42f18a8a 0x12761a0836486bb) (w 0x194226cc26f0ef1 0x167c4f08109042e 0x282450244eb8b22 0x151619e834b101e))) (q (q (w 0x17f43ae88430ead 0x23ac2ec45d58b66 0x234c0d583568d63 0x1c0e09784448da3) (w 0x1bc2053c3e5014d 0x24721f2c07100d6 0x22d444f47258956 0xbc617885bc8e4f)) (q (w 0xf5439344f389e6 0x13cc408472987b2 0x234c1b885b889e7 0x104c1c3852a8edf) (w 0x14a40d588d30ede 0xe5c27984d5076a 0xf4c58e80aa8edf 0x6b444986010b62)))) (q (q (q (w 0x1bf433f88ab117e 0x12ac27187090dfe 0xa5c0248140835b 0x1c24356866f15c6) (w 0x7416b8449162e 0x20241cd85b31466 0x6b43e1812f024e 0x202c0d5843101fe)) (q (w 0x11ac1f487dd102a 0x8b43b7881d0a52 0x1f0a024c4f303b2 0x10c407f811d035a) (w 0xf4e3c4822d102a 0x1f0c271c11d0861 0x1e241e981d10cff 0xfa43b7881d0092))) (q (q (w 0x1264279852908d6 0x13cc26a85dd076a 0xe5c24c4049845a 0x104e1da841307a7) (w 0x8224cc3b507a5 0x4bc3c488090b66 0x3fc0d687c309c6 0x139c38088151016)) (q (w 0x20744b4843f045a 0x203c02484130c42 0x2b4422d83e908d6 0x177427984d50932) (w 0x861da8529045a 0x7640e8867f0f11 0x263c2cf81c88827 0x16d42e28a370536))))) (q (q (q (q (w 0x22ac45f8b1d1426 0x1c2437f86fd0d5a 0x11ac1f4880b09ce 0x204c07f844f0092) (w 0x202422d843d0696 0x104c0108431025e 0x13cc26a849915a2 0xed4294822d0bba)) (q (w 0x2b4427187890892 0x8b42ee84d50932 0x8629484f3076a 0x843e181ad1425) (w 0x2b44209843101fe 0x13cc26a80490932 0x14a41da822d0bba 0x861f4881508d6))) (q (q (w 0x1f0a024c0511265 0x133456841c9898e 0x312c568445b898e 0x259224cc7dd0d76) (w 0x12ec0c444f3823a 0x14a60408b2c8313 0x2cba293c38f0a4d 0x8b233fc56d0996)) (q (w 0xca4501476f8bba 0x1cf60ee873c8fcf 0x137625383eb09b9 0xaaa3f4c3170855) (w 0x244a421c2790252 0x7743d644a5894a 0x72c27084ab0f86 0x22be02d809a913f)))) (q (q (q (w 0x185412a8263132d 0x7ac27c48cb8ba2 0x23b61f589fe91a7 0x39c48ec98b1399) (w 0x1bfc47587090c9e 0x13ec0f584149263 0x1056307860b09ee 0x10f454c84210265)) (q (w 0xdd4586460b8976 0x24b2499c9530882 0x75c4c1492d8806 0x40408286f0927f) (w 0x41620f89ca8203 0x1e82378c407182d 0x47c54d494b839e 0x260e0988a9a92cb))) (q (q (w 0x9cc51d87531555 0x3c407c86f48ea7 0x149407386a69317 0x1a9e3118ac08a4b) (w 0x115e20d847308ad 0x1d023a2c1eb0e89 0xe9427084e508de 0x11be25a84fe874b)) (q (w 0x138a296c4b70a59 0x16cc2e644e3898e 0x130620f84c08e83 0x1ca24cbc42115f5) (w 0x2c5df47298996 0x25262da89489383 0x1f9a393c4cb0e4d 0xb7c29247e7888e))))))) (q (q (q (q (q (w 0x2ae2a080aa8a4b 0x179a2d0c2690b41 0xe3c1a445e7873e 0x21be196886e8693) (w 0x302a3a9cbad0ea5 0x16d402449cb8b6a 0x27565a58b548093 0x61a4a9c9531671)) (q (w 0x2c6c4dc418781d2 0x6b60e881ac9373 0x206a145c0cb0515 0x2afa4f3c79d01c6) (w 0x93c37b49ff926e 0x2f32127c3210646 0x280e0a181410212 0xe723ccc3ed0f31))) (q (q (w 0x1c40358641179a 0x44044439d9406 0xb7c464400b8016 0x232604a892c8c83) (w 0x216a021c48d0085 0x203c15b85bd0c5a 0x1bc070813e925b 0x136613884d8827f)) (q (w 0x198625e8661119d 0x2a340ab805b156d 0x280e08e87e303c6 0x2a2a509c40716fd) (w 0x284a50cc1eb0c52 0x18a42804a1387f6 0x7ac24a8a191426 0xf9c13185749427)))) (q (q (q (w 0x15d60968353038e 0x28661fd84b909f1 0xd5a509ca130ee9 0x13dc232843d07fe) (w 0xa5a50dc5a5071e 0xa54000829b09b2 0x2ade506822c89b3 0x5e255fc539045d)) (q (w 0xae45584179852a 0x2bae09a827d052a 0x62c14b815d0ef1 0x73415d88a10cee) (w 0xc2434b869f0e7e 0xa54425887b15b6 0x1eec07387d704d2 0x18541cd8263003a))) (q (q (w 0x175c07f81170c22 0x138c02184310356 0x11ac1da872916ee 0x188c40184fb09fe) (w 0x1df2021c79d0976 0x1e7402182bb83da 0x2bee39484fe8087 0x112c03a86331091)) (q (w 0x2afc4414b0d90ba 0x11ac58dcb0d162f 0x2c9e3dd80dd0396 0x105411c83710b81) (w 0x31413181750496 0x184430a81af0182 0x107c0d585d70ea2 0x200c5bb84311312))))) (q (q (q (q (w 0x188c25d84f70e52 0x5d6203877c8183 0x6ae31184bb09ee 0x12ec27b81750181) (w 0x84414881990c46 0x2bac00482c5045a 0x20bc09982390612 0x1e7413181b30542)) (q (w 0x108445a81490c2a 0x318c52d8ab10b4a 0x66625d86230886 0x124c58680dd0f75) (w 0x6dc2bf84f708d6 0x18441c781710a42 0x6640e586230976 0x10c638882e835f))) (q (q (w 0x10e311879d156e 0x6bc1a58bbd036d 0x66402184bb0c46 0x2c9c02141af871e) (w 0x13dc2498b2686e3 0xe4c02186231082 0x2f941b844158976 0x185c0d981330356)) (q (w 0x10541ab8ad917fe 0x16942328171154e 0x188c1c78199035e 0x66602181350976) (w 0x1ca427f81eb0ef9 0x12ec311848d16ee 0x6be5c8849e8357 0x1eec06e81d31635)))) (w 0x10e021846b0356 0x188c02180c109f5 0x438976 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,1842008535035191302),(2,9408979020800895238303),(3,1805979735667294212),(5,109961364529289),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,121510062096436),(23,122059281064071),(24,936836693155233925),(25,833265996823011353),(28,1351821),(30,846777897163571333),(31,1044945627757322376),(32,1044949476249477253),(33,1148556458545741948),(36,108210298300759652438523911),(38,1040453570586132612),(40,13208400238163494363143),(70,11474018942780788867080),(72,1153045213557817489),(76,563017030207938637),(77,62870046294216368882516103),(83,131402243891334),(85,61029741084730),(90,1612345295340232757),(93,56494056020439856734724854667553062916),(94,129660319644891343849947155),(95,6936696433976968110220),(97,127006949040225),(100,17181761737),(101,548888),(102,99516473909395),(104,7674764379501364387975),(106,9482761462708236943513),(108,1080995317645164735),(114,1335320),(125,824244503850426503),(126,98966516703367),(128,14647012049144898576388),(130,139103389311154),(135,767606849055078314029862813714),(136,19949268407121976427069444),(140,8301967165713808564359),(141,824246703410585736),(155,140204713017532),(159,1261056275853262853),(173,1148541614802854045),(178,8560329695528098078856),(179,6789217068524472811668),(181,77075699505508196780597405),(184,17114661089),(185,127007083143315),(186,1135030815182921852),(188,127555429662775),(189,77078245444448234050519202),(192,147341873094660),(193,4612235516959112183837),(194,4612082380278130425885),(195,3246996292278057058309),(196,9408979020254428274894),(199,1153060607929073883),(200,175928370495517),(202,127008761258166),(203,262472306053458110236139733022),(204,9408974508406785450108),(210,67405731857672160349945996),(214,314474552821496190359270842390),(215,9298172444575498731670),(216,824258249356419222),(219,77380661420845722727334094),(220,12986944728738600517663),(221,12987070831177568092185),(223,138551150149788),(224,4503234731599910820776388678795406),(225,8191345248066774179987),(228,1004423125506883614),(248,140203907670242),(249,15385737618081358192660),(250,9445818456955283562641),(251,1945624866401779772),(252,139103321907353),(253,140204713033953),(254,56628875812917),(255,1148557000113053749),(256,99135717634039529469452356),(263,122059683471495),(264,11544076420),(265,12080947332),(272,8523224525002509770911),(273,1616862088905768998),(275,100067236438167),(276,126455515504774),(278,12080611380),(279,16175136993),(282,139104396042424),(283,27807987382033601137901576),(284,105015575683230),(285,68726389399605),(287,7748454942596971101487434813939806),(288,7261914762440181370545341903478852),(289,9445746396615687774353),(290,37783433282890696573395004),(291,21103746043025966528323443806664409118),(292,37783433354950490037305417),(293,102266259734690),(294,12147499033),(295,5977434210898224906294),(296,77380661434356521609445582),(297,876598),(298,77380587633858430155210914),(299,15385733114479583625284),(310,7261394823996903925873110807896068),(317,131951864815669),(322,15643401961846073491485),(324,8302034745000006516893),(325,767558489697994957380697366534),(331,170427993604118),(335,819740900598718518),(338,1148541613326655641),(342,828762947018891399),(349,1135030811961270396),(350,1153061709319610556),(351,8855450585157538005193),(352,1270082716897075218),(353,86871082541081),(355,7342659925882862485639),(356,6789217068525815013509),(357,4612217473423544467488),(358,999914579889930375),(368,4575269945379467460636),(370,1139514621721690274),(371,1144046262251233430),(373,9445872508950931742893),(375,77078356138405333248000157),(376,140752589324340),(377,26598397344524330000916488),(378,1153045214430617760),(379,1472713363241877508),(380,1008916274136948761),(381,860288145685758111),(383,8301958157414907936913),(384,6752310067929776644246),(389,8523409173135913902233),(390,139650796011678),(391,7674633752569565028492),(392,7416419879479216906373),(394,1148557009375469775),(395,32039854985041848588976134),(397,3911083585281550499844),(398,8892253969423082332296),(399,887309742778802308),(400,896305396087570564),(401,950348591616016516),(402,69826371182647),(405,292184982358160579810591817753),(408,1139543210634682525),(412,440756830163169145189180882972),(413,13691822212),(417,1468216364308684806),(418,1468229558850871302),(420,127007553347785),(427,1035941177416278150),(430,15975024496765919461384),(433,9445872508950931800237),(435,76775645027646455489831110),(438,4686035998005652791334),(443,86871619936289),(446,8560302673930334167202),(449,9445872500153832145056),(450,7637857378905661579399),(451,1148550411634589793),(452,1126028014847148210),(453,38387453493361539205955616),(454,15053020595190753755202),(456,923326993851793540),(458,932334193106534532),(460,1787965339506745350),(461,986377388634980484),(462,1012719580189769844942967144473),(463,119860593524899),(466,58488567378209363114581019856055255072),(467,923348437818286213),(468,2941239),(472,195720318345289),(473,1153060607593439420),(475,9445872513900076564689),(478,11437661434118532382758),(483,871611341004838072228642357280),(484,13208400238163494838351),(485,594281344819665938696702656648),(486,871608923153180823623779778592),(487,196819494232119),(489,1135030266232430796),(496,16040714390),(497,4353701847613021880342),(498,14647043593583743614985),(504,32040076400018327283007554),(521,8191340756007991541793),(523,1884387),(529,3481897),(535,1032519373351505882108104572948),(536,14899962006),(538,15570739353),(539,170431214968885),(554,127007687516310),(555,1878069770399211546),(557,1004414879170551860),(558,995397782834733202),(559,9371954909023969722518),(560,35667112149301994902044694),(561,1004404982089474194),(562,16846143623),(563,1531277204183556121),(564,68725986730009),(567,1153045214363517088),(568,106390158035981287140098077),(576,106389051190796770332639261),(588,596757224676790201967858221108),(589,1008928926910218396),(590,99135717634035680440025095),(594,262472608284858969597722181663),(598,63473212974271283106039457286854230047),(600,5192928280801130306435090243305606),(601,1040453570586206340),(607,1148557008704381135),(608,15101288583),(616,9445881516149314142367),(619,77380661380303426583543967),(620,11437512808733759160324),(622,106390158035981836896297033),(625,14698143897),(629,3247000785980670287879),(633,905310946544746641),(638,76473450434700800018735264),(643,1144046262788145326),(646,59380540563509),(650,106389051208812818512216095),(651,59485346408087065187029508109560332292),(655,3984938101825159331860),(658,68725382750237),(659,1144037465621373086),(660,7785431311701242953865),(661,1035942826683719814),(662,140204712927451),(664,77380661366797578859495590),(670,1044949476249747589),(671,102770058275972433190494228),(673,1153045213558153376),(674,99140440500476933937987609),(675,1035941177416278159),(676,1396180759630766118),(677,14093884496543895789647),(678,1878041180814876697),(681,217711624691788),(686,131957301805228),(689,12987070831177568550941),(690,201219084509262),(691,186921876103193),(696,9445818463005819134127),(698,42207857213995476494639027634643779719),(699,1080995317645164718),(700,886433076072281696542788993047),(701,1144045712428351662),(709,9445818463007429894345),(720,13209201878894280876036),(733,195719647010852),(741,1720444884563533915),(742,1720444884563509307),(743,1387137825643855877),(746,4686022494356817502246),(748,1531292598890332233),(749,115464960131176044576833604),(755,8302016731151454511206),(756,1711436585126035509),(757,9372081024658688254136),(762,5132068672287181898430988235735185),(765,549700692145365843807275499662),(767,1720444884832018526),(768,210015244632158),(769,17114734824),(771,1153060607593504956),(772,1391668913397735428),(773,77077322927078571567677574),(777,1153061709319626942),(792,1751936540138848260),(793,138551887888453),(794,1769950938648330244),(795,314463368375831114154378469384),(796,1144034165945630846),(797,1823994134646661126),(798,126033542186047456325828627),(799,1823994134176776196),(800,11363757328498918924313),(801,238051180077109),(802,4686022485557503213606),(803,17249067132),(804,27808540847432598708322312),(805,1950087779065298969),(806,1148555905367113890),(807,3547445),(808,10367601624420723245078),(811,1044949476249239623),(812,175925887229977),(813,26374651962),(814,15237560077027937501210),(816,1153045213423599775),(817,3350807),(820,2629913),(822,3514649),(823,3547417),(825,3318043),(827,3514653),(828,5192928280800835009900675947815069),(829,122059884126231),(830,1153061707440685264),(831,140204713058511),(832,1337638915230064693),(834,27808540847406207207653396),(835,15053020599040051101762),(836,3547433),(837,14352044320389790793794),(838,1837524728295251974),(839,26575978554),(840,14942340130748496445506),(841,27112849466),(842,27448393786),(844,819740904289386517),(845,7674633752569565028488),(848,100617461989524),(849,563003283426680863),(851,140202833535157),(854,3547447),(855,127007687098503),(856,1878069770197860425),(857,140201827025055),(858,23891558405),(861,981896882443313314),(863,3547457),(864,3252551),(866,131956026753228),(867,195719982555189),(870,240188176162202194881391656992),(871,9445818456959444263057),(872,9408875427566655750344),(874,16980443361),(875,80273342496875),(876,14610298737421724516418),(877,900800198816596040),(878,1134987379439861884),(879,12101460473106039078937),(880,1044949476451098822),(881,8302034753246343700625),(882,1143994578694602878),(885,3137895),(886,15717068780756244143063044),(888,8301958157414303907976),(890,131951194325124),(891,819735405523927094),(892,7416419867933875028103),(893,1035908187637710950),(897,999914579286220959),(898,139650795937950),(899,684627416702812184),(902,1878060424416133188),(903,3449189),(904,3481957),(907,26598397344524329598238728),(909,3449191),(910,3481959),(913,77380661375804228358594766),(914,314474552489432272435614580767),(915,1153061708312993990),(916,140754602827983),(918,1008886589873487968),(919,8486484173537817460935),(920,9408920465212263964832),(921,810728206269186100),(922,127007351971976),(923,80274013601924),(924,6752192951796724375576),(925,229252738285621),(926,67102135271651103913255057),(927,138548934582325),(928,1720444882952609847),(930,77077913344508114605678737),(931,9445872508401176133836),(933,140754468741339),(937,828762948898046100),(940,7416419880578728534151),(946,507611033446946183890445869188),(947,107598013912907295467454500),(950,6789226075723727536263),(951,16980017204),(955,557140423041388963031086678150),(956,32038969451244420365172740),(962,104465887043719),(966,229256563720269),(967,139651399532613),(972,12986944725439058878496),(977,126457260195987),(978,103366375415980),(982,98966516506685),(987,68727664812061),(991,1144014922814046358),(995,17114833080),(996,711649014467035166),(1001,170435509936150),(1005,596753900130786238646340165767),(1007,140204712763580),(1009,123708346982553),(1010,9445818456959444811983),(1011,1531277205123473481),(1012,56494339984085082981924333236598751238),(1013,180325276262425),(1014,572008833682432038),(1015,69292662173113159038366491323203125252),(1017,1144038012692635783),(1018,729663412976517215),(1019,195719982514229),(1020,10330613559580409667606),(1021,455617249381028859101704192135),(1022,5192923331761277016428560355983380),(1024,1153060607526084765),(1026,3615868112362147184660),(1027,8302039216159544344606),(1030,16980517048),(1035,13208422764408774385702),(1039,15385147560759407444028),(1040,7047444454062500708488),(1045,15975411825577541673010),(1050,66497856883338167377436820),(1052,6789226077373397647508),(1054,1531274455740031001),(1055,981897982155882520),(1057,101167352037523),(1058,27808540784355812424466452),(1060,27808540784355812424450056),(1062,169881795092516),(1064,14899290247),(1068,6653437517734217354454805529526278),(1074,141304157446268),(1079,1878051628054552612),(1084,554002133969207369),(1086,140204712927422),(1088,15436406927),(1092,175925887229981),(1093,1134995627320746108),(1094,13023797650400015990804),(1095,240188780772721961039665725448),(1096,855785096552554646),(1097,1720444885033467998),(1098,1720444885033271351),(1099,563017030878855200),(1100,210015244501075),(1101,3416421),(1102,1387141674270367769),(1103,479147483520413504350890377140665133277236),(1104,3383607),(1105,1612345298024710199),(1106,292180447668761823200202113044),(1107,35666558553315652246118422),(1108,572025878327066653),(1109,3416445),(1110,309521885637935054162676383776),(1111,62871485144765414771884167),(1112,7261974183562067068803485467795488),(1113,31133086729749247499091976),(1114,1153061708313116883),(1115,544759509646406076895413289100),(1116,1860056471401062422),(1117,140204713017564),(1118,140201826705561),(1119,3383679),(1120,54407417838835188703658039),(1121,4686036009553142128669),(1122,123708951306390),(1123,1261023840260243464),(1124,61964864567030738534408327),(1125,9445881522747390787746),(1126,1612353545167495238),(1127,1153045213624926367),(1128,2531613),(1129,8302034753246813462673),(1130,14020088505352483176521),(1131,140204712886460),(1132,1135012122142802076),(1133,314474553264218049228617482272),(1134,5866771764703707332743),(1135,77380587593326032837787810),(1136,17114833128),(1137,3449141),(1138,2548021),(1139,69521425837985653746557078),(1140,122059079737497),(1141,3416405),(1142,106389051190797869844267039),(1143,1866130252360779871084523250941964),(1144,3514721),(1145,2892097),(1146,20737130528),(1147,3449173),(1148,227805752716839498075793948684),(1149,131957436235919),(1150,14899888263),(1151,122059280867463),(1152,1143998428126150782),(1153,4685896366076104802324),(1154,2629943),(1155,311992929939422357805041467422),(1156,132506252288184),(1157,5940558740998611959838),(1158,67101249760377172994998414),(1159,1860051520981450790),(1160,1139548159443697773),(1161,3911115110478942584890),(1162,846777897163399315),(1163,905332937381265540),(1164,126037453499358649667747908),(1165,122060489146518),(1166,841892317581233613433624305684),(1167,6789217058628868120709),(1168,3416373),(1169,9445872508950931939516),(1170,9445872508949925167261),(1171,828761847977156755),(1172,26599393603823845285068820),(1173,1139548159779184797),(1174,1013419877589385268),(1175,3615958200298821156884),(1176,13023838213585336967197),(1177,1049465171108610185),(1178,9334881264245931221140),(1179,1148522920622260386),(1180,3514709),(1181,1134990675491397656),(1182,725163659088871452),(1183,4612235510914550005789),(1184,1144046804959764569),(1185,3383655),(1186,141304156618848),(1187,13023815695585320837125),(1188,463909249089986613),(1189,711654505246326809),(1190,9445872500154973159629),(1191,631418941572030871144412455062),(1192,77380144799411770892746909),(1193,69520983161160032230490260),(1194,703187724824897537175839735820),(1195,1878069770264739893),(1196,229255422582804),(1197,3121461),(1198,37783433305389451108917273),(1199,127008694223055),(1200,37783433282875301464260644),(1201,37783433282875301464145940),(1202,8523224525002509590663),(1203,1135017065582436441),(1204,900818888030887988),(1205,1157563659545469103),(1206,169328817643570),(1207,900803494868099096),(1208,38388006873147058443141158),(1209,103366375415941),(1210,101708449873944),(1211,900819987542515766),(1212,127008694296777),(1213,270245118056103968),(1214,4685743240939793858592),(1215,68725651234848),(1216,127008492822678),(1217,1040432681274720391),(1218,1013429776952729733),(1219,10330573015088665640968),(1220,15101288646),(1221,1080963426908545158),(1222,15348127970173423124512),(1223,38387490413869084560605242),(1224,33551602663466231273193538),(1225,3449161),(1226,240188780625112002195844497416),(1227,13288808595),(1228,15385147558008749203492),(1229,314466089898014509987180838934),(1230,32040334546336321158397956),(1231,169328817659957),(1232,2793753),(1233,886471457954353889684440604704),(1234,841831266642875643816595996676),(1235,13289054355),(1236,139102919057565),(1237,1396180759362314278),(1238,1396185707164639270),(1239,195719646969909),(1240,314473646569853338256736452640),(1241,628940642682585683704784609415),(1242,109960826658825),(1243,9334881264245931221125),(1244,217728804692060),(1245,8560226111637156855941),(1246,77380661434346622716108958),(1247,8892235955023767502984),(1248,68009641239055924328562821),(1249,1085498367650955373),(1250,122408425186410819356295234),(1251,7010447377619986317336),(1252,1531278305037680660),(1253,6912663605),(1254,12544222867670365020189),(1255,1531274456747098185),(1256,101717040627765),(1257,119996218169786276178550809),(1258,633901773564580931693564182716),(1259,3579091739248066789408),(1260,1531274456746983475),(1261,1044947826981871749),(1262,270245118056071188),(1263,68177036410938),(1264,10330573028283274960903),(1265,119688342092277903713206338),(1266,3514697),(1267,1135006072345427989),(1268,14647012062339038109700),(1269,98966515687445),(1270,17248010364),(1271,1878057675368579149),(1272,169328817643540),(1273,563000536862203924),(1274,563000536862203929),(1275,210015244501043),(1276,15348087403687419478024),(1277,1531274456746844180),(1278,1144052852273717341),(1279,77380661380303427321823394),(1280,3911007013088876609540),(1281,68009678312702350829281433),(1282,12101460469257547055129),(1283,846777897297813668),(1284,109963242938420),(1285,109963377156150),(1286,17181352089),(1287,1387138925356941337),(1288,141304358404148),(1289,1139537164662710374),(1290,6896712543703496574152894943797268),(1291,10330573038178879610900),(1292,1013430876330262673),(1293,77380513756812893629415629),(1294,29319919527920164615225364),(1295,12581075815173995397145),(1296,851279847053607069),(1297,15570755765),(1298,15385147558010628374588),(1299,309517049934629563601376239641),(1300,10330793722806957973524),(1301,8560226109437932347527),(1302,2531609),(1303,11400484171913575432200),(1304,1010196854899879905402200621122),(1305,572025878327296032),(1306,900805697582202901),(1307,1720444884832075831),(1308,896317493198864519),(1309,828761849185280148),(1310,84628054238689389224984581),(1311,1396185707164614694),(1312,38386641647448567889256473),(1313,14094090335),(1314,3481929),(1315,65894242622850078675615876),(1316,1148518522441425049),(1317,572010483016966175),(1318,270245118056071193),(1319,1044949476249313415),(1320,17181843687),(1321,8892375589155761168519),(1322,103366375415972),(1323,240188176162202172338382995464),(1324,104465887043734),(1325,14899790003),(1326,1044945627757215876),(1327,16980517065),(1328,169328347856916),(1329,7674624745370176069774),(1330,633901470742785174533660311708),(1331,106390084249003342296588320),(1332,9372080983420290474079),(1333,14698143894),(1334,1008926177124515936),(1335,15570755737),(1336,15503794360),(1337,187473980727316),(1338,8486448130995493683353),(1339,69521019982603230599364742),(1340,122059079540889),(1341,828754151395762311),(1342,9445872500153832251552),(1343,169328347684884),(1344,128106594992180),(1345,2924825),(1346,9335047910074916995096),(1347,999888187517091972),(1348,1153054010859184288),(1349,1153045214363123869),(1350,828750302635278469),(1351,9334881263145278742681),(1352,195726291034148),(1353,1153054010858791057),(1354,1044962122310688903),(1355,1022632168554671294810721402902),(1356,140202833658006),(1357,8523224525002509566087),(1358,1013429776953188485),(1359,14899667091),(1360,16175128801),(1361,828762948898250902),(1362,562979093835186208),(1363,140202833756310),(1364,77075810226509984157679766),(1365,9371774752393350267028),(1366,1711437685778513980),(1367,752189108433027207),(1368,17114603704),(1369,16175079608),(1370,85772108734599),(1371,140747757027380),(1372,824246703410585748),(1373,1720444885033468014),(1374,1135007172124975158),(1375,16175079625),(1376,17181368501),(1377,38386641647440321484890120),(1378,77077249059006143260950553),(1379,103915929854108),(1380,846776247694598292),(1381,1139540462862303411),(1382,1711436586065690677),(1383,1445725307562541150),(1384,981897982156111924),(1385,1076486768202145926),(1386,12986944727089064181791),(1387,17114734823),(1389,169328347856925),(1390,572010482547023901),(1391,8560329705973257519255),(1392,4686004472810677403680),(1393,1396180759362084883),(1394,1531277205727543364),(1395,12987070831177568550943),(1396,12987079838376621965344),(1398,38387305919409498479935546),(1399,131957301944492),(1400,38386973864503724363481108),(1401,1396172513024925721),(1402,27808540725809017671327764),(1403,16980385976),(1404,3246897190544387244040),(1405,9445881507354227892384),(1406,1612353544697462839),(1407,9335178533710866424028),(1408,6789217068524942598292),(1409,1932094823180304404),(1410,572025878662783007),(1411,492749102924242514252317917318),(1412,633902378359536630985406341254),(1413,7674750846159742443653),(1414,76169705891848055303643156),(1415,224857241919541),(1416,11437512780695877181465),(1417,5679530306271959423491082249510920),(1418,122059885043865),(1419,138553566240892),(1420,208924121587772),(1422,208915598639163),(1423,17181368473),(1424,124833028388017547787034662),(1425,217895582757038166813528195080),(1426,4575283472122610548802),(1428,1860056473481953374),(1429,891813893571395737),(1433,824258248752439446),(1435,1148557009375445182),(1437,1035941177416278183),(1438,126455515504783),(1439,1261056276323049477),(1440,227056533954615),(1441,828749752879423623),(1442,6789090952341408063621),(1444,828750302635237511),(1446,828750302635262087),(1447,88520953937948),(1448,77380587498732848476881044),(1449,828750303037956244),(1452,633901773896662832675353378978),(1453,828761849185075332),(1454,7748752016770491319457928652120096),(1455,7674624745370176069768),(1456,108312969494662),(1457,175930249535520),(1458,7748752016770343659936946055667744),(1459,855784546461073567),(1460,463908148571684884),(1461,54709649410832983379918876),(1462,14093884496544902422607),(1463,23892394091),(1464,1071984270166999137),(1465,981897982156128310),(1466,55616491367525793297211525),(1467,1135026966690889852),(1468,8892262976622471291020),(1469,1085494517682135185),(1470,6457081089159628685448),(1471,1035947774888738918),(1472,1044962121103253700),(1473,572024230268166199),(1475,1878051628054626377),(1476,1785050137593037871027922682454024),(1477,196819964190775),(1478,217901628124150118095859662856),(1479,463908148705787912),(1480,15101288598),(1481,1531277205794529300),(1482,1396146123605008409),(1483,195720318345252),(1484,9445818456959444656288),(1485,139103724904649),(1486,14898749463),(1487,1085491220154384591),(1488,810734804546076693),(1489,1085494517749588104),(1490,9445818456959310045329),(1491,222108462850101),(1492,1008905282778824725),(1493,16174883000),(1495,195719982514212),(1496,9445818456959444811977),(1497,131953476173845),(1498,98966516727829),(1499,572025876179583005),(1500,69827377233949),(1501,9408979012004332454045),(1502,17114734793),(1504,6678405983748827086872),(1505,9445881516150522241214),(1506,123705863905308),(1507,1144000075715584093),(1508,8264965591174996852832),(1509,1387141674136125469),(1510,1842008533156143110),(1511,1044962120633450632),(1512,8301863596116719902868),(1513,8301863581822666064020),(1514,1008892088639291413),(1515,711654513232298005),(1516,810732055700734004),(1517,8892375605650314879073),(1518,13208891138769550884902),(1519,55617266207344130883035289),(1520,115461677083684206663426166),(1521,29319919527920164615618633),(1524,60150848751903525773131908),(1525,4612163451120414900282),(1527,68010231796101449700802584),(1528,170977615298589),(1529,1396185707164639254),(1530,262472608211071987804453117958),(1531,8117288054694178029629),(1532,1144000075715223573),(1534,572013781216305172),(1537,15348127970173423124560),(1538,170980970782773),(1539,981897982156275784),(1542,4685896366076239069216),(1543,1008892084880678937),(1544,77380661434356521609183406),(1545,32038969464754118527696902),(1546,67705749572679284164395062),(1548,9445746396615687774361),(1549,860291444757594268),(1550,169328482099229),(1551,140202431004822),(1552,9445746396615620894873),(1553,127007083372697),(1554,1531272257321115668),(1555,169881459154997),(1556,5903665252851260653701),(1557,1130507972356915350),(1558,10330573013989154013204),(1559,9445881507353221210272),(1560,85772108308513),(1561,5903647236803349586053),(1562,819740897712709653),(1563,1035913683047718933),(1564,77379554490082915784056983),(1565,16980517095),(1566,1035913686403563541),(1567,1153060608063275196),(1568,101167352012950),(1569,222108462850077),(1570,633902378470253114877692625053),(1572,1607818055877165076),(1573,8892375592454497812616),(1574,8301863581822666064019),(1575,1819630178431926301),(1576,6641516997552507002932),(1577,1387190602873348132),(1578,169330361204789),(1579,1010191112170163810792387452994),(1581,175925417467933),(1582,1085487370991116421),(1583,436878304268812317),(1584,85771571437601),(1585,140202833756358),(1586,1531274456747024435),(1588,441401146893312020)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751070 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30627d83b509fd 0x188c25d80430332 0x6660f2877c8087 0x66409980c70711) (w 0x31e2dc813511fa 0xdec42e844b15e9 0x4d43eb813310a2 0x10e40cc882f01ba)) (q (w 0x13fc0e580c70842 0x1c74282851a818f 0x16cc57982190d52 0x2c32099c043110e) (w 0x1f5c09988730696 0x72c19e877d03ca 0x10f42d280c68267 0x20bc27f81330886))) (q (q (w 0xaec3ce40c781ba 0x31e27f87bb018e 0x1b6418d83e50939 0x164420d841d0482) (w 0x1cfc48141338896 0xf545bb4199839a 0x1f8c2718661119e 0x166c58141ab83c6)) (q (w 0x6bc1dc80c686e3 0xad40f4814909da 0x662063c46b0b7a 0x2ddc24987bb01ce) (w 0x13fc23784a10972 0x1f5c0218887018e 0x16f415b881b0356 0x31c15d8500818f)))) (q (q (q (w 0x12d40ba8b76818f 0x16f461082bb09f6 0x2fc414d4175818e 0x10c454580ff0f76) (w 0xfec3be419984d2 0xed427a819916ee 0x16cc063817509d2 0xad415b882f1036)) (q (w 0x31e02188870b7a 0x21ca0bac1170db9 0x20461441999396 0x31e43280c68357) (w 0x72c22180ff0e2d 0xcf43eb88cf097a 0x1b7c1958ac307d2 0x294443986330432))) (q (q (w 0x31c3ce844b00ea 0x217402188870b66 0x13544a28883162e 0x2a8444141af93ca) (w 0xa642bc87d68577 0x21cc10c8af3052e 0x6bc355871f0576 0x1e7402188870b66)) (q (w 0x37c2d04043818e 0x108c352892114c2 0x192a0d7c6a90e3a 0x159c63486f30b3a) (w 0xaee22580e3040e 0xaec11689451581 0x2174021882f09aa 0x16e2021c0c70f3a))))) (q (q (q (q (w 0x251402188830a72 0x1674497404389aa 0x183415440c79252 0xe2604989be86f7) (w 0xee607b80ef0db9 0x1a4a1f2c3350c11 0x1dc36e44158c76 0x4840ba442380fa)) (q (w 0x3dc0778be882eb 0x107418b443984e6 0xc5e219842d0836 0xaaa24ec1210df1) (w 0x1dc3be44e984e6 0xadc0a981570772 0x5d448f877c8773 0x2d6a1dcc2b70772))) (q (q (w 0x1df4211807d04ee 0x53615b83b9029a 0x1bfc3238a6909c1 0x10c4348b9311d6) (w 0x11f40e581e110ba 0x1eec3be804310d2 0xee40aa80cf01ea 0x266a211ca0d056e)) (q (w 0x21a432389ed14d2 0x79c3dd847d0086 0x474091882f0efa 0x72c0a6842301fe) (w 0x283402188690772 0xee629c8882829b 0x259a0a6c435029a 0x10c434814d0772)))) (q (q (q (w 0x1ad418d414d886a 0x28142cd84eb078a 0x226c5228c250fd6 0x199c335848711d6) (w 0xcb40e981431092 0x2f3434643b980ea 0x13ae2cd89ce8847 0x10741c68663021d)) (q (w 0x223a087c59f0836 0x1a5220dc44d00ea 0x11ec0ec897f102a 0x28aa276c76f1036) (w 0x14dc5c044f5869e 0x159e23d822c8a43 0x9262a884850491 0x9be16b826f07c5))) (q (q (w 0xbc640c862d05e1 0x72620981d10391 0xf8e0e884ab1361 0x2042209c5b71611) (w 0x18fa2b3c2f10ace 0x167405c810d0d6a 0x16d410c8299052e 0x1a4c40c8ad71026)) (q (w 0x1bfc16b86ad1136 0x20540dc89d70e12 0x7442b3822d1016 0x206205cc2f11022) (w 0x2e605c8969177a 0xbc440884cf0f86 0x26c39945798942 0x149c04a83a70806)))))) (q (q (q (q (q (w 0xfa4540837e874f 0x116c3e181d10e4a 0x265c0f38083074e 0x23044b484490f12) (w 0x207425087690ace 0x8b417888110af2 0x33c6288150874f 0x4742208419085a)) (q (w 0x1f0c0ec8789132e 0xe9c0dc84e1113e 0x22ac4788aad0ed2 0x22543aa875b11d6) (w 0xbc44088579103a 0xe9e2508567045a 0x1db453d83e31215 0x14cc40982290b62))) (q (q (w 0x2c7c154862f04b6 0x29bc59584410b5a 0x20442ee8123056a 0x20742e2856705e2) (w 0x14845044579845a 0x25c40981a50042 0xc9c02287330bfe 0x287421580cf0c76)) (q (w 0x4bc22d84410832 0x1a3c34989d30f86 0x1bf433788eb117e 0xb4416b87090dfe) (w 0x1e240ec88ad09c2 0x205449f87a70af2 0x159c17888111016 0xe9c40489a70942)))) (q (q (q (w 0x86116881d0b8a 0x11243c48a8114dd 0xbc4408802112d2 0x8b2010c3a71012) (w 0x1e241788811158a 0x2c7a0d2c021012f 0xad422085ad06f6 0x202401081a50246)) (q (w 0x284458f4021874e 0x69405c8808834b 0x204426787c30942 0x267204bc09705e2) (w 0x152c28d8a1501a6 0x151440985b10a0a 0x250c45f899305ae 0x251c456866f11d6))) (q (q (w 0x1c2437f86fd0e02 0x1e240ec81bb0892 0xbc4408880b102a 0x8419e84a10ace) (w 0x8b404b881d0b8a 0x6962d888da8173 0x3b40d083bf0339 0x76c0d5873302d2)) (q (w 0x68611682d10f5a 0x6845568b290e85 0x16c40d28969069a 0x10ec25085671022) (w 0x2e4116881d0042 0x68604b82f10a4e 0xd9420e806d0dd9 0x264c4e78b930412))))) (q (q (q (q (w 0x1bfc38088eb10de 0x25a450484e1127e 0x159c1788811101e 0x15444c741a5845a) (w 0x1c6c58e85e1119a 0x224c3aa87571156 0x16c40d086bb089e 0x1f740d2834b1026)) (q (w 0xcf425085671016 0x25c40e85c50042 0x68605c8135045a 0x6961a68083160d) (w 0x3b451282d10339 0xd9439986cb02d2 0x1f74583806700fa 0x2824457833d045a))) (q (q (w 0x2540d2880f12d2 0x134c3b487a70812 0x72c0e481d715a2 0x20443ee88190342) (w 0x10ec1ed856705e2 0x8605c80970042 0x1aec39984011375 0x10c42108529069a)) (q (w 0x25e3ee843f0886 0x2e61c0840f0ed1 0x14e404b8bd90102 0x11820d0c0211032) (w 0x69628285b50432 0x10f419e834b1026 0x68419b8499083e 0x48c5ec88090102)))) (q (q (q (w 0x206429c809701fe 0x5e60bc80978042 0x1c7c3c688f1078d 0x18842c441a18e32) (w 0x14642d8855f103a 0x6820d5c5050a36 0x26740d541a18892 0x211407080d30342)) (q (w 0x764224880b102a 0x204427686e7045a 0x126421880ff05e2 0x202454f8733066e) (w 0x159c116897f02f2 0x1e240ec83590042 0xc9c1788811012e 0xdbc1b5834d067a))) (q (q (w 0x5e640c834b1026 0xdc19b84991031 0x16fc20f82b9063e 0x1f740bc843d0886) (w 0x206405c80970042 0x2bb45de881c806f 0x19bc3c687090376 0x202c40a81410cce)) (q (w 0x204411681d90892 0x1fc3b440b985e2 0x3fc21f84210646 0xdc03388510172) (w 0x8b43ee881912fe 0x1e240ec80210ace 0x2a041788811012e 0xcf450f89ce806f))))))) (q (q (q (q (q (q (w 0x25e21f84430832 0x3fc09788b31011 0x289c50487c3012e 0x202c40a81d900ea) (w 0x203c0108567045a 0xbc4408803712d2 0x2e640c85331026 0x273c11882410fdd)) (q (w 0x23ac4378a450e3a 0x86414b86a50d52 0x2f64404801d0b6a 0x159c40a80ff0246) (w 0x28e453b401d8a0a 0x250c451880912ea 0x106419e89cf0dd2 0x7421f84430b5a))) (q (q (w 0x141405c87891412 0x1f7440c85331026 0x25a440780210ace 0x2e61788811006e) (w 0x2c7444a83ed15d9 0x29143a6881d06c2 0x1bbc49c8603117e 0x28244e788190dd2)) (q (w 0x203c2b3880b102a 0xbc4408803712d2 0x16fc4ba80b9045a 0x10fc2218419067a) (w 0xf4a05cc0b90042 0x16cc1f14179871e 0x204c1c3881d0b8a 0x1f0c504801d1032)))) (q (q (q (w 0x2e4091811d1012 0x842b3822d0f12 0x204401b8969101e 0x1de438b401d85e2) (w 0x384069897f1012 0x25c42480ff025e 0x1d40ec85671412 0x20540108a270f86)) (q (w 0xbc440889691016 0xdc407801d045a 0x1e3437f8798803b 0xfac19f86cc8043) (w 0xd4425c88e8806f 0x2e61f584e4812f 0x273a069c0f31865 0x19ec28d410f821e))) (q (q (w 0x167c20c859b053a 0x6ae1cb87228343 0x25320ddc3df0a8d 0xac43a941c98c56) (w 0xa761018258845b 0x1bd2178c6af0de9 0x3bc37a41138226 0x6ac362433796b6)) (q (w 0x5c427f853707fe 0x2da21a6c5430976 0xdae1348a6107ca 0x10da1b7c47b0859) (w 0x1bd20d7c269035e 0xc461888927093a 0x9e40b9842114e9 0x48c24e8a8d0dea))))) (q (q (q (q (w 0x4c409486f486f7 0xf1e25d89fe874f 0xf4e29a834b0a79 0x4a418f832106f1) (w 0x12d45d8431f8262 0xf6e5ac801c86f3 0x1e2a1efc14d0f39 0x29bc3ce43e588d2)) (q (w 0x1e6c23488828877 0x116e226896e889f 0x2b32230c6290e95 0x10c43444998b32) (w 0x15cc1a88726893b 0x13b6203850089cb 0x10f4220814b0795 0xf2e0ca834b0b52))) (q (q (w 0x2124333846b085d 0x2c059442f8286 0x124c27c84bd116e 0x2e0f58407012a) (w 0x110c28cc5a915bd 0x14a61a884b912be 0x14d60f480f51601 0xa022a2c2030d41)) (q (w 0x23643d244998932 0x1e1454d812b0e0a 0x216a2a3c2730566 0x2e6c2a5c79b0576) (w 0x1d922b3c01d03f2 0x1ee45ba8157189a 0x1ae462d877b178a 0xad43ff82db0e76)))) (q (q (q (w 0x1f545c886c50246 0x1ffc04b830b0246 0xaec196879b056a 0x159c021801d10b6) (w 0x115429e831e812f 0xd9c2f385a907fe 0xd2c4bc817106fa 0x1ffc28980970a6e)) (q (w 0x3740e98848812f 0x1af432c430b8912 0x8840a087d50cda 0x2aac1688a2101fe) (w 0xc7e13987ff051a 0x1a9c18f87f31315 0x2bdc021830b0f72 0x216c19680750896))) (q (q (w 0xc7e04b82b314e2 0x245437a812b1535 0x1f541108a2112e6 0xc2c3dc831f039e) (w 0x9cc3ff8af70086 0x216c2258075065a 0x88604b82b314e2 0x1dec0f6891f066d)) (q (w 0x7e455885350a8e 0xacc13982210f36 0x2aaa04bc82d012e 0x3dc16481231552) (w 0x1ffc3cd8965066e 0x219a110c2730566 0x88611082c9849a 0x11ec22384eb0b75)))))) (q (q (q (q (q (w 0x1a7c49c869d0e22 0xbc61d382f0863f 0x31c0678b450ef5 0x110411284190646) (w 0x81c3ff89a71656 0x1e6c091832d088e 0x79c3dc42258576 0x2a3462f83378ef6)) (q (w 0xaac42186f504ce 0x29bc112852306aa 0x81c15d879b0246 0x744338a7110b6) (w 0x89641680970442 0x14bc1f4855f0715 0x10f4151853d0942 0x22142d4844105e2))) (q (q (w 0xd2c47089a706ce 0xaec224885b0a6e 0x1e6c0ec801d089e 0x219c1108225056a) (w 0x1eba04bc097105a 0x111c5f142218576 0x99e5178a60844b 0xaec151c24d0039)) (q (w 0x31a42cd80c685e3 0x111c4378c0286ab 0xdf622e819c86cf 0x1cb222ec5a908a9) (w 0x1dcc529840f0a7a 0xaec429834b134e 0x29bc3c944eb8a66 0x209404b853309d6)))) (q (q (q (w 0x20c0f0811a89d7 0x742998a228237 0x13ae04b882509d6 0x25a291c12f0f99) (w 0x123400745359542 0x256c55645478926 0x1a7c1b889ae8acf 0x39c14282870e22)) (q (w 0x1224142c20705be 0x217c15d879e86e3 0x13ae29a84ea8af3 0x1d3c566854f0b15) (w 0x240a29ac5c50c9e 0x2fbc280457f839e 0x124c60c446f88de 0x1b0442c458b880a))) (q (q (w 0x129c4f1806d148a 0x10ac11286490dde 0x11ec2e2832d0492 0x10d4126878a844b) (w 0xb6c18f827e8493 0x167c124801d040e 0xb6c124801c8b6f 0x10ac49c874d0bca)) (q (w 0x25c29985c50b6e 0x13ac23d835912ee 0x2b5c4184249865a 0x2dca124c0970492) (w 0x6b21fac3f50802 0x11543e283e901fe 0xe4c20f84c70dc2 0x6b623d834b1052))))) (q (q (q (q (w 0xe4e02b81270ded 0x16a42108a950ded 0xd2426983930882 0x6b41fa8ba307a6) (w 0xd2c27584d50a66 0x9244118ad71062 0x146421e41ad812e 0xd2c0d683498886)) (q (w 0x92441180970a66 0x6b461d882e835b 0x81c1aa41ad812e 0x1a543434249865a) (w 0x22fc384842d16ba 0x199c332866f11d6 0x164c2cc859f04d6 0x76407182670286))) (q (q (w 0x9ae528809684cf 0x6b404b853314dd 0xe4e23482a286ab 0x1d2413f88f718c9) (w 0xb6c10385e5063e 0x143a1fac47b003a 0x2e4c2cd80cf0a8a 0x1d2447b870f139e)) (q (w 0x9cc4c187390bca 0x6b41c983f50566 0x171419684eb08f6 0xfd6275835508b6) (w 0xd541fa83930f21 0xbc43ce43f589d6 0x9ac313885d06aa 0xbc61fa84eb012e)))) (q (q (q (w 0xbc40d682b314e1 0x12842c9823e87eb 0x1154221827f0b52 0x4bc103864f117e) (w 0x17943c1874f0e86 0x2c1416d847b08d2 0x13ac04b85330b8a 0xd54178834b035a)) (q (w 0x2e8c207877c847f 0x10ec224826700ce 0x13ac299823f1096 0x94c04b826b0c4e) (w 0xfd400e81ad05e2 0x13ac1c989ec835b 0x18840d683550f3e 0x18e204bc09704d6))) (q (q (w 0x18b42948a8b0b16 0x21ac0f488850a66 0x6b604b8295063e 0x1ef40d682db12d9) (w 0xcb4103857906e2 0x6b604b826910be 0x6b44438c3b1109 0x8fe24a8242835b)) (q (w 0x2212121caa11109 0x6b400e84350a66 0x21ac0d682a284cf 0x6b6133879f0486) (w 0xce14a81350065 0x221c168848f034d 0x2a944bd86390f7a 0x7441eb803b18be)))))))) (q (q (q (q (q (q (q (w 0x14f45e78269040e 0x52c00e87d90a4e 0x47448081470292 0x21ac019879f056e) (w 0x16a422a843d0486 0x25c14a8a71032a 0xce0d6834b0a6e 0x54406980770645)) (q (w 0x44e0898152835b 0xa2a121c4cf0965 0x26b4141804f809e 0x16cc356864f17e6) (w 0x13c5f9426784d2 0x292c556874f0d5a 0x9ae16d85b306da 0x9a414d804f0531))) (q (q (w 0xa0c0868c12809f 0x193c1338bf304fe 0x9a414a80010d5a 0xa0e09086f4821b) (w 0xa2e3cd8aa10f25 0x72178cad710cd 0x9a44154355941a 0xebc1e8899086db)) (q (w 0x178c44a85fd08a2 0x1d3c3ae8aad075f 0x144c21a801d06da 0x218c14582950002) (w 0xcc2e280970b66 0xfd6433853305e2 0xb6c200c4350039 0xa2c433853307ea)))) (q (q (q (w 0x13407b816687eb 0x30ec433443b8b5a 0x13da1fac3f5093a 0x16940078491076e) (w 0x134221843f06a2 0x248456d87b888a3 0x2fcc27d86a5092a 0x9a422880ff0292)) (q (w 0x11560f6877a88a3 0x124428084070ef5 0xbd617a874688b7 0x122c36284b908a1) (w 0x25ea17ac45b05ea 0xbd40e581e904f6 0x2bdc0198269040e 0x17743148ab71876))) (q (q (w 0x1154280427b812e 0x14b43628491076e 0x30ec13d84bf0ba2 0x2c641d7427b8c52) (w 0xdb43a7875d155a 0xa5400085b30b8a 0x114c32e42f585b6 0xebe1e880ab1322)) (q (w 0xede2b983d50a61 0x163c1a685bb10b5 0x2e44362434d8c46 0x12ec27f80c1076e) (w 0x26ac14d821501fe 0x22843888455069a 0x81c4cf86970d3a 0x2b5c31182db04d2))))) (q (q (q (q (w 0x9ec24e82f50066 0xfd4289809701ca 0x2d2437a427b8516 0x13c4493877b123e) (w 0xa0e141804c8537 0x249c141891f0ef5 0x2834550829b08aa 0xfd413d801d056e)) (q (w 0x13213dc0e50516 0x1102026c283022e 0xd2c39a85a90296 0xa0e04b8295032a) (w 0x72145c0e70491 0x17141f1429b9592 0x9a41038aa4869b 0x267c18f885a876f))) (q (q (w 0x44a18fc2db040e 0x44e0f08b43123e 0x3242d486b30c5d 0x25c14a81950696) (w 0xf562ee827b09aa 0x9ec04b831f0039 0x133c21d431f87aa 0xadc506862f117a)) (q (w 0x1774072827b09aa 0x1e6c3ea831f023a 0x14bc07f87d2863f 0x11740ca43d58882) (w 0x207a1fac097052a 0x10ee23d891905a2 0x2d8c1e68ad51225 0x10ec35c86cb0dfe)))) (q (q (q (w 0x216c223832d0042 0xedc00e82b714e2 0xc7c0e8879b10ee 0x9ec04b82950002) (w 0x10ee5b180aa863f 0x1cc1a2841d05ed 0xda41b0822500da 0x17f45b6843b09b6)) (q (w 0x42d985c51126 0x1b2c1968447052a 0x6e43c140738eaa 0xe1c0dcc4a1099e) (w 0x144c37f80730066 0x10d423d8797012e 0x9ec223831f0a66 0x23c426e803280e7))) (q (q (w 0x197c35581f10d16 0xa4407582990b56 0x167c2c8841d0ef2 0xa416882dd019e) (w 0x273c2ec8b1d0406 0x21bc40f878d1726 0xcb403988eb1156 0x25c14a8001088e)) (q (w 0x10d423d879704fa 0xa613d831f0a66 0x1c1c21e81270a4d 0x13d429e86e10b52) (w 0x6541a583f5177a 0x1d7c0148791081e 0x9ec04b84d5052a 0xa618f8533086a)))))) (q (q (q (q (q (w 0x17142fe8b6d0155 0x22fc04b85130b66 0x1ae44558b1d0d6e 0x6e2039c27b08f6) (w 0xcc5de838712de 0xa435e88f100e6 0xc7c299843508f6 0x2b5c18f402984f6)) (q (w 0x1cc17a803280e7 0x25c2898029003a 0x35c08640298bba 0x259c2dd82490e2a) (w 0x1ce103885d10f6 0x4343ae40ab8a06 0x9242ca80d70bfa 0x217443d896700e6))) (q (q (w 0x2dc42af85b3040e 0x2b5c01985330156 0x74014827b012e 0xa44418029029a) (w 0x16b4357808680e7 0x55414681e7006a 0xadc1768a8f02a6 0x2ae30d88ca810f)) (q (w 0x9ec25084ab0066 0xbb441a40d781ca 0x2e9c4bd40eb856e 0x3ac00e8269040e) (w 0x1a443bd846b03ce 0x1e644768ad509c2 0x74443b82950002 0x61c3bc40eb888e)))) (q (q (q (w 0x226414c82e10216 0x16cc3a089f71172 0xc4c16882570066 0x1bf435f86ad117e) (w 0x407587090dfe 0x21dc0bf8029052a 0x111c19681d1012e 0x139436240eb84f6)) (q (w 0xcc4f6848f092e 0x1f5407584ab01ae 0x30ec014827b10b6 0x1b4c1b240d780e6) (w 0x265c019833d04ce 0x1f403b86f50486 0x81c19684470ef6 0x25c072827b10b6))) (q (q (w 0x19c0d480731876 0x76c0438151003a 0x21e03980d7023a 0x1dec25581130fa9) (w 0x120434840d793ae 0x1b2c37f8c4f079a 0x35c16889190d72 0xadc4f685b315c2)) (q (w 0x75c145801d156e 0x1ee4196844708fa 0xa54000887710b6 0x30ec014809704f6) (w 0x2bc2043c08700e6 0x1ee425081d708fa 0x3dc07a89ed009a 0x111c124801d156e))))) (q (q (q (q (w 0xa4072827b10b6 0x21c06780731876 0x1e0c5bd875e809b 0x11ac2d9887907c6) (w 0xd4433f89d50066 0x1e4413d896f012e 0x1343ce86270a66 0xb5448940738052)) (q (w 0x1e0461881910f32 0x157c5b88c3f150a 0x443c84dd0bfa 0x25bc3c88797052a) (w 0x1343ce86270a66 0x1bfc35c80730052 0x25c2d987550b96 0x30c5f0408784f6))) (q (q (w 0x21c23589d50be6 0x1e7431385330eaa 0x25c2d98029009a 0x2f6c46f408784f6) (w 0x1c34285846b0a06 0x9ec4b780e51136 0x14cc00e8791065a 0x1343ce879b0c4e)) (q (w 0x131441f40c38052 0x21c01987df070e 0xa43ce827b00e6 0x6443c04073809a) (w 0x1ae403982d105da 0x1e6c00e827b0186 0x1ce014804d0f3a 0x189c299856b0b05)))) (q (q (q (w 0x23c41e6810e810f 0xe8435688eb1326 0x1d543ab875b1862 0x17f4542883f0eba) (w 0xf8c5b8855f0ad2 0x168c2e185d30b66 0x4dc2f8846b0066 0x153c04382e511be)) (q (w 0x1e6c299862700e6 0x39414a8001003a 0x9ec4b78797012e 0x1343ce8791065a) (w 0x8d43cd40738052 0xa54039827d0572 0x134014879d012e 0x25ec22c8bf6809b))) (q (q (w 0xf5c0e8803b16ee 0x14f43eb80d5179e 0x51c0a58283087a 0x16a40ba811d0292) (w 0xfd45388269040e 0x740ca80c90696 0x9ec14a879d029a 0x13429b8029012e)) (q (w 0x9fc4728bf28053 0x17d40a882d101fe 0x174c13481e70106 0x13541e5403b891e) (w 0x16fc15c8c3b04f6 0x14dc13e8097052a 0x2972039c029009a 0xec1a58283001e))))))) (q (q (q (q (q (q (w 0x59447080331876 0x16fc15c80730106 0xa5402685370052 0x2c1a01dc27d012e) (w 0x20c0a3803f069e 0xfc103803a807f 0x16fc15c807301ca 0x14dc13e8097052a)) (q (w 0x317c3dc403b809a 0x9ec61d803b040e 0xee04b82690052 0xec00e8c230f35) (w 0xa602680291876 0x30ec06486290592 0x27c18381c48077 0x674049816a807f))) (q (q (w 0x2a7429e404d807e 0x21e29b86e080e7 0xf4a061c13f09b1 0x131c317872d18ba) (w 0x356267812d024e 0x1d742c086ad07a9 0x18bc2938895010e 0x127425085370066)) (q (w 0x6542d4843d01aa 0x25c1fa834b052a 0x93401440d585e2 0x141c13280ae81af) (w 0x89c12e80ae81d7 0x15c04280eb0a5e 0x14841bf80870776 0x14a427784f100e6)))) (q (q (q (w 0x354550817112f2 0xfd42d4843d01ae 0xa5401d81950696 0x3240148135012e) (w 0x291a01dc01d0a6e 0x3741dc4073801e 0xa4164801c810f 0x273c4d081408193)) (q (w 0x124c24686c481ab 0x72c5c487d481af 0x13dc27d815b07d2 0xcb404387b901ae) (w 0x139425d88770896 0x188c0148075012e 0x42e0f5877a81d7 0x16944af86c50706))) (q (q (w 0x18a423082ed1256 0x43e0f584ec821b 0x43c54580910d89 0x19bc061411383d6) (w 0xd9436980c38d5a 0x2624218833d01fe 0x112c2d98075096a 0x41c0e7835c826f)) (q (w 0x12f444a87d50eba 0x2c27c80cf0942 0x4d450c86c5080e 0x30c379400b83d6) (w 0x1064221842b01fe 0x35c4af83510972 0x1dec09b800b08d6 0x21c3dc810d0086))))) (q (q (q (q (w 0x16cc03a832d10ee 0xa422580970066 0x30e20388d28017 0x216c075800b10b5) (w 0x2e064801d0076 0x10ea064c4950225 0x28dc1e88197039e 0x23ac3c688bf0bb2)) (q (w 0x1b4c36586c90d7e 0x12841a4833d140a 0x171414a80010a26 0xfc2075c32d0896) (w 0x176450287eb078a 0x1d5c475878d1326 0xcb407588950eaa 0x214c24e88630896))) (q (q (w 0x25c14a80290002 0x30ec550803b049a 0x188401980290a66 0x2e00e800b14a2) (w 0x280201dc107130d 0x2d8c57189e1167e 0x435f86ad0cde 0x28fa075c5b3052a)) (q (w 0x54039410d8b3e 0x17cc22c86c480e7 0x4de2e8861b0fbe 0x1c451e8a2d0b9d) (w 0x27a443b868e827f 0x229c14a8001027e 0x38c4ee82d30b66 0x285a09fc26903b2)))) (q (q (q (w 0xae453841478cda 0xa5415c85bc8297 0x9f40148135012e 0x30ec17341518016) (w 0x16cc22488a701fe 0x7640a8861b0066 0x216c04b800b0052 0x54430d8033027e)) (q (w 0x112461d800b012e 0xa540a5413f8052 0x2c13e8135012e 0xaec429415b8052) (w 0xa40a8862902cb 0xa540a5813f0016 0x9f40148135012e 0xb044ae413f8016))) (q (q (w 0x42400f80070ce2 0x25540c581070206 0x19b433b8143027a 0x190416f84830d3e) (w 0x25c13482950002 0xa40ea800b01b6 0x21740a38028800f 0x2b6a081c13f02b6)) (q (w 0x112400381030d3e 0x36c04b826903aa 0x50a003c00b0052 0x1a7c33680db03a6) (w 0x4fc003849d0c82 0xa404b800b04d2 0x63432a81808207 0xa54000813913d2)))))) (q (q (q (q (q (w 0x1a7c33b82df01b6 0x60c61682690c82 0x6142198597004a 0x24e433680db0912) (w 0x2c13486410d3e 0x12740818029012e 0x216a06dc13f000e 0x112c429815b1542)) (q (w 0x36c014800702b6 0x56c15d885c800f 0x36e005813f0052 0x25c081c1d9076d) (w 0x36e06d800b0052 0x225424283af146d 0x24e401984330b8a 0x1a5c34f875515ae))) (q (q (w 0xcb444e854d0f72 0x1ed416d89eb0896 0xa5400085130f5e 0xa404b826904fa) (w 0xbd209cc00b02b6 0x4fc24e80970a26 0xb6c52641478016 0x2b5c06b84fb0396)) (q (w 0xcc31184bb09ca 0x25c0058269028e 0x4fc24e81390052 0x56c0b280288067) (w 0x1c06d80330016 0x1cc461780d6800f 0x30e41f0400b8c46 0x12ec0c481fb0e52)))) (q (q (q (w 0xe3c1ec8a648053 0xce0d581b70c22 0x13dc27f81e9093d 0x10fa04bc397071e) (w 0x1d8206dc421024e 0x124c087413983a6 0x1c25b81aa821f 0xcd41058804827f)) (q (w 0x52e44684e6828f 0xe1201ec03d0039 0xc40444151868e 0x16c29540898162) (w 0x6ec0498a630152 0x56e2af89c280b7 0x2e7a0bac6231419 0x34430541838972))) (q (q (w 0x10140e440d183de 0x61e2b78586830b 0x135a0cac5c70489 0x3d400e419d899e) (w 0x6e652c801c81eb 0x1b420e2c5b10699 0x720e4c397098a 0x23ac3f341f184ee)) (q (w 0x89631084d08417 0x72113c9730039 0x83400e423585d2 0x90e15b801c841b) (w 0x72126c28f0039 0xa3400e42579122 0x99e159801c84cb 0x7213bc2910039))))) (q (q (q (q (w 0x3e400e427b8526 0x3c6078801c81f3 0x72077c0ef0039 0xac400e40f781ee) (w 0x9ce139801c84ff 0x7213ac2750039 0x9f4109428385c6 0x6fe13e81be8427)) (q (w 0x72145c2ed0039 0x281c00e428d926a 0xa4652a801c851f 0x72149c8390039) (w 0x288400e4299936e 0xace350801c8563 0x7215bca490039 0xb9400e42b99476))) (q (q (w 0xb26551801c8583 0x72066c0cd0039 0x1400e42d59232 0xb7e198801c800b) (w 0x72171c6790039 0x1e1400e42e596a2 0xba63df801c85cf 0x72176c7f30039)) (q (w 0x59c00e42f19256 0xbae175801c82cf 0x7217ac8010039 0x9f407e42f7923e) (w 0x6c60d8801c81fb 0x72183c27d158d 0x2aac00e431f9666 0xd1613e8ba88663)))) (q (q (q (w 0x721a4c27d1741 0x9f45da434b937a 0xd3e5e0801c869b 0x2eca0b5c16b0039) (w 0x2dac00e435184fa 0xd865ef801c86bb 0x721b4ca8f0039 0x9f460d437f922a)) (q (w 0xe16589801c8707 0x279a1c3cac10039 0x1d4c00e427d84fa 0xede274801c875f) (w 0x720a6c14d0039 0x288c00e43b98872 0xf2e1ef801c8777 0x72188c3110039))) (q (q (w 0x13400e422d845a 0x760ba801c809b 0x2d320bac2691795 0xf440cb40fd81fa) (w 0x65e2e285fd1126 0x150c1ee8bbb01a1 0x7ec131838f07e6 0x1ffc43e81890052)) (q (w 0x62415088c48053 0xa457b800710fa 0xa600386230086 0x2b4157807f074d) (w 0x23ec06c857704be 0x185c150843e81a3 0x2ac42d385a501a2 0xefc1c780070066))))))))) (q (q (q (q (q (q (q (q (w 0x177409f849f07fe 0xfcc15f40d18c46 0x15dc12f8b6681b3 0xe3c0f783050c2e) (w 0x13dc27f849f01a2 0x1c2ee80330b4e 0x12ec311813f01b2 0x21c40d2882c81a3)) (q (w 0x2a9c19e80ff000e 0x12ec01985a518c6 0x34431180070bba 0x42c00540298052) (w 0xa0c13b400b8052 0x25e40d5402984ea 0x12ec27f8b9901b2 0x3462c688168067))) (q (q (w 0xac2085c2d70d29 0x95a01fc04d007e 0x22ac24c404d84fe 0x93c38341a59242) (w 0x1714256425781ca 0x122c24886ba8507 0x91e23b8246857f 0x18421c7c1df12a1)) (q (w 0x1b121e6c5d7098a 0xf462a18a7d031e 0x2bea1e9c62d06a9 0xfcc04b43d58976) (w 0x69e1be81a687af 0xdf649088eb0a7d 0xe4205ec15d0179 0x342079c0f301da)))) (q (q (q (w 0x88e2ea85990446 0x1aa42ea871d01a1 0x9ac2b3828081a3 0x9ae23d826905b6) (w 0x1682140c711175d 0x9a453087f70056 0xf6631083548057 0x34610c80d1086d)) (q (w 0x5620f8c1f104c9 0x18c16343dd81ea 0xb1e3128bc280c7 0x13da1efc4ab0b99) (w 0x38c02743e981b2 0x26242608356809f 0x13dc50d872e86af 0xd5a1f8c5a5087a))) (q (q (w 0xc5a1abc007072e 0x14244cc4045808a 0x11ec16d85e9103e 0x14b41f443979156) (w 0x248a1f4c4bb0c3e 0x2e7428e43f38922 0xffe0038b7e87eb 0x309403884870265)) (q (w 0x279449c8143107a 0x1c2c389866f1286 0x37419685050e2a 0x304418385f280e3) (w 0xa0437741338ba2 0x17ca140cb93065a 0xc02218c5f115de 0x1292180c131043e))))) (q (q (q (q (w 0x11ba1d2c3a511da 0x7ac31684110122 0x11f43dd44358f26 0x167c342443988f6) (w 0x37c0378b228877 0x76447a828680df 0x14e029836481bf 0x228a228c47d0f5d)) (q (w 0x3bc0f843a98752 0x114e09181b083e3 0x138213ac275059d 0x5aa22dc799120e) (w 0x99222ec69b16be 0x250c2d044778b4e 0x2ff4340870b01d2 0x45c3d144998d8e))) (q (q (w 0x2c3c1894117800e 0x23c03e80a8893f 0x47c08a825d0f92 0xebc1588937054e) (w 0x1d8c07a829b0572 0xa5415b827f06ba 0x47e07285f904e6 0x23c14dc03516f9)) (q (w 0xacc15c870702d6 0xb9c0dc834f024a 0x30c4182827304ce 0x74408f83770ebe) (w 0x47e07281cb03ae 0xc1409788e7055d 0x1e4c0e582730986 0xa544e3416b823e)))) (q (q (q (w 0xd7613382aa8573 0x9cc15c83030452 0x24c13387fa8573 0x2aba1d7c273126e) (w 0xfec00a44a58126 0x9d40b786f10162 0xac4252864d0496 0xabc02c805d043e)) (q (w 0x39413982b9075e 0x1d7c098816f8f02 0x1e4c0b58783039a 0x69a10fc1cb023e) (w 0x8f411a8093017e 0x69e0948706817f 0xaca11ec0a9011e 0x69e11e81a7006a))) (q (q (w 0x175c32680a3107d 0x27040bdc4bb02f6 0x31417f817a847b 0x69c053823d0e0e) (w 0x5bc10f834f017e 0x47c3c980e50396 0x1e0c3af81cd0f02 0x19415240a782d6)) (q (w 0x48c0d8831f0452 0xadc08f81cd0f9a 0x48c05340c5814e 0x3d415287b082d7) (w 0x8a402c8065029e 0x3140b581b1063e 0x72c08f80a704fe 0x71c04f8b3c814f)))))) (q (q (q (q (q (w 0x1e8419c84c3060a 0x72c13982950272 0x29c0e981cf0bf2 0x8a418181b8813f) (w 0x2ba062c27306ba 0x124c00a83fb013a 0x6aa08fc093091a 0x118c0be87450c46)) (q (w 0x8d4049811f0346 0x253c3e0893705fa 0x3140dc801104e6 0x72c139894f0586) (w 0x27e04f80a7039e 0x27c3e683050371 0x27e05381cf03b2 0x72445b40c5825e))) (q (q (w 0x23c07c84bb0dc6 0x24dc16387d4823f 0x2fc08f85470f82 0x4a409887c901f2) (w 0x27c29180c50586 0x72c05381d9039e 0x2fc09787a0817f 0x29c0e781d3013e)) (q (w 0x74c0e68782813f 0x29c4a58780814f 0x1f340e78792814f 0x75c00d40bf86ee) (w 0x7443d040c58e5a 0x303c3c9411f83ae 0x7343e441399862 0x5ae07b80ef0036)))) (q (q (q (w 0x1d8a04fc007013d 0x1d820b7c7c900fa 0x5bc0e6801b00fa 0x54c5a68159022a) (w 0x29ec15541158396 0x9cc08a816b01f6 0x280a07dc27f0396 0x9fc0e581190eb2)) (q (w 0x45607d813501ca 0xa5407b80ef04ad 0x3ec08a8bd1026a 0x9fc5e940fb84fe) (w 0x3ee09180fb01ea 0x6c41b08c610ee5 0x3dc0a7807d006a 0x4d4072827f0396))) (q (q (w 0x8b201ac12301f6 0x9fc198411581ea 0x31208cc123013e 0x46407780c59686) (w 0x9fc3e681150ee6 0x45601a812301f6 0x3bc08f80c518c1 0xd407d827f01ea)) (q (w 0x9fc04f81150662 0x3d419840358246 0xd40e681d10f62 0x27c13f80fb0246) (w 0x26e02c809a806b 0x3163af81d90ee5 0x3c40498aaf0e59 0xcc415582fb01f2))))) (q (q (q (q (w 0x3be13987f10372 0xaac17d84a5069d 0x76407281b90662 0x27c0e5827301de) (w 0xd406280bf02fe 0x23c14d82b081df 0x1c1c07dc265049a 0x5fc13980e5069e)) (q (w 0x2f2407c80fa822b 0x49408a81d90fe2 0x2fc06280ef0256 0x3be01a81cb04e6) (w 0x3ee3c381cf0f81 0x89c1bf81310f91 0x22208ac12f039e 0x104448480b100ae))) (q (q (w 0xd40e582610faa 0x22609487c880af 0xc420683571309 0xb9c153825d0112) (w 0x73c08a82b100ae 0x3bc09780fb04e6 0x1e6a02bc0350396 0x3bc02b84d5086a)) (q (w 0x4bc3c14057806a 0x15c01a875e8113 0x3ec09782c281f7 0xbb439b405780ae) (w 0x27c19880f901e2 0x2a207dc05701de 0x1bd402c805d0072 0xa4407880f90396)))) (q (q (q (w 0xe404d40a98562 0x2a4208822905d2 0xaac16482b10522 0x9cc00383311882) (w 0x15c077809f0396 0x2ad4198403981f6 0xe4053812b013e 0xb241144057806a)) (q (w 0x1c09782730556 0xd401c80a700ae 0x18ac1f9403584ce 0x131426586c48073) (w 0x71c0c9882080af 0x17c0d68077121a 0x10fc06983211366 0x4740f380ab0886))) (q (q (w 0x3d202fc7e10386 0x232441180cf0492 0x23244bb88dd03ce 0x12f441281e700ee) (w 0x26e4d484cd16e6 0x47404fc1e701a5 0x2a40b486f68153 0x1f8404d80f3033e)) (q (w 0x13345b9809503ce 0xe7a02fc05f1352 0x19f204dc4b50972 0x26c1f840a98c4a) (w 0x6c24a82f105be 0x118413386f7010e 0x1cb4315800715ee 0x1b6c22582bb0546))))))) (q (q (q (q (q (q (w 0x297c07286d70dea 0x301a00dc6dd0dea 0x1b741cd86f514be 0x21e00d83950722) (w 0x9a460285b50779 0xc8412784410432 0xe441cd83ff0646 0x21a04dc01b072a)) (q (w 0x21e04d87070576 0x2bdc04dc2a30e59 0x21c31383550e0e 0x10f2069c6f50dba) (w 0x99c151872d0eee 0x189c1aa870701a6 0x1b7419183210dea 0x1ca043c0870036))) (q (q (w 0x102c06c40738032 0x6e00b801a81a7 0x4fa06cc44912dd 0x77446440ef8c46) (w 0x30e24980c281e7 0xee207dc007036d 0x18941e3411584fe 0x47e5cc83d08233)) (q (w 0x108a010c4470041 0x3a40a341258632 0x4ae16d81a481d3 0x6b2098c44b0739) (w 0x77401f413f83ce 0x2960528574807f 0xa0a0a3c5910341 0x474269414f8b62)))) (q (q (q (w 0x1bd41e98a870882 0xe541cd83210646 0x1bd41ec813501ca 0x267c074860882d3) (w 0x5a416d824f04d2 0x1c07286fb0a0a 0x1b92072c087026a 0x1cb431681710a6a)) (q (w 0x1bd4043853908d2 0x3a636d80e50e0e 0xaec07482db050d 0x1c1c0718087040e) (w 0x2acc04d408781ca 0x39438386f504ce 0x7d43e4409b810e 0x18b40e581cf0e6e))) (q (q (w 0x1c1c151872d0dea 0x110a074c08701ca 0xcf407f8107100e 0x16d4225832d0656) (w 0xa8c3968abf0db6 0x1bdc10c80870dea 0x1c1c00386fb0136 0x112c074871701ca)) (q (w 0x1cb455f86db00ea 0x26c37b82a30432 0x1c1c37a80070df6 0x22a04dc08701ca) (w 0x1a7c49c8467075a 0x444318889d0ca6 0xdf43338143008e 0x2272045c0b701c6))))) (q (q (q (q (w 0x22c088818d11a2 0xdf43338143008e 0x23e2023c0b701c6 0x9400f88ef0b3e) (w 0x238c48e401f8046 0x11c0c5867511ee 0xdf43338143003e 0x166c28f402381c6)) (q (w 0x81c539842d0b3e 0x1b40298232804b 0x3112023c6cb0d06 0x3c04d40538c3a) (w 0xd5c007c019002a 0x18b40608a891732 0x124425c8b7e8033 0x116426a8007093a))) (q (q (w 0x2cc02a80ae8117 0xab4076809a80ab 0x2a34091815702a6 0xaa41818228815f) (w 0x26c0b982791086 0x48c0aa808100f6 0xae38e802a80f7 0x81c4a4835f171d)) (q (w 0xf643108b1f104a 0xcb4433800710c2 0x2ef4433408190a6 0x219a040c0810167) (w 0xbc11440b78a72 0x1e4c05982f8805f 0xcb41b840818102 0x16d44508b208167)))) (q (q (q (w 0x2345ca40e58432 0x1dca046c219020e 0x3b63d880e983ce 0x1fc453686bb1895) (w 0x54e52f88668223 0x226c015416990d2 0x1a9435486811242 0x2c7c4128355086e)) (q (w 0x2184040886b0c4e 0x14ec537402b800e 0x21a4015886682d7 0x81c62486c68057) (w 0x21840aa80cf02df 0x48c01582db000e 0x14e44294173856a 0x5ce537817310ce))) (q (q (w 0x55407a8bb90f61 0xad40b980350246 0x5ce015808110d6 0x3d40e58bb70f61) (w 0x204435815502ae 0x1ec20abc02b0486 0xc4c24481cb07ba 0x228445586b7155a)) (q (w 0x55c07f82970d4a 0x209410c808110d6 0x90c003886102e6 0x3b40ac41578056) (w 0x3b612187b101ea 0xac07682dd02ad 0xac0b988250476 0x22a2015c00710c2)))))) (q (q (q (q (q (w 0x20443587b10272 0x55e17c879281db 0x228a05bc0b70775 0x1dcc38e840f0cae) (w 0x14e410c82970d52 0xac0ab80b7104a 0x219c00388610a0a 0x4440ee831c82b3)) (q (w 0x29ac43385390ee6 0x56407f81070f9a 0x55c3c980b7104a 0x122407641118056) (w 0x4440b480ed8f62 0xe02088c02b02ae 0x1a7420787111522 0x38c10382870ee6))) (q (q (w 0xb6c01587930222 0x14e4088800710c2 0x4460a9886910ce 0xbe20a9c9d11019) (w 0xae01587930222 0x112c42980790ee5 0x1dca088c02b0f26 0x1de015811100ee)) (q (w 0x45c04d807d0ee5 0x1dca03ec0770056 0x1f603e802b0106 0x210c154825b0451) (w 0x2f72041c2790252 0x153c09585af0e32 0x16242c2886912d6 0x8a412f886714be)))) (q (q (q (w 0x16c42258853042a 0x204435800710c2 0x108403e879301c6 0x298a088c0770e5a) (w 0x72c095c2fb037a 0x15fc48187b10f9a 0x297c43482db1186 0x1c43085b10fe2)) (q (w 0x2dc071808110d6 0x1f43c9844b10a6 0x44415788670942 0x9e4499833d06e6) (w 0x10840948a9f134e 0x1dc015872d010a 0x112c42980b7000e 0x1dca042c07d0f26))) (q (q (w 0x214c015808500fe 0x21603e87930896 0x1d742f0815b1575 0x1a9435684271156) (w 0x1f3405f8af3011a 0x218443385390b62 0x214c0158067000e 0x21ac2e287930896)) (q (w 0x1284322408d8102 0x49c066843f04d2 0x103c3968421011a 0x1714076877300fe) (w 0x8644338a5f10d2 0x2044358085104a 0x112c42980770056 0x1f43c9800710c2))))) (q (q (q (q (w 0x1de2a486928057 0x17bc16083b5030d 0x1f62e88555057a 0x6e00680130035) (w 0x26ea042c64f133d 0x904592408d98ba 0x10c205bc5050762 0x3b61848239058a)) (q (w 0x446248848b001d 0x161a093c4b90fc9 0xa9407641298af6 0x6cc0fd82630ba2) (w 0x6c1f482bf1532 0x6e019887d0bba 0xec2076c36313fd 0x87418b41579136))) (q (q (w 0x25e1fc809682b3 0x3a0adc2bb0f39 0x2a24007416987f2 0x221c52087d682e7) (w 0x5f6587838c82f7 0x16942328ad30879 0x1e2a0c3c6150c2e 0x9620c9c1d9006a)) (q (w 0x274362419f837e 0x15602a80b1012a 0x3a04ec185001d 0x30400740b18aaa) (w 0x18940e4809703d2 0x44446540978976 0x13142ab89fe8183 0x19fc542800f0bee)))) (q (q (q (w 0x1e7402982ef0c3a 0x123c07641a18f16 0x14c177800f098a 0x6a029c61d0cfe) (w 0x1314007401b8c3e 0x68e1f2882481db 0x3a0d2c405001d 0x19fc30e807d079a)) (q (w 0x12ec30f80c0834f 0x6ae19e80e48183 0x97c11441ad8886 0x6c60318619055e) (w 0x62630f83d50311 0x2c5422185ad0361 0x299c1d241b18246 0x7ec1f080c08367))) (q (q (w 0x13240b6803e8183 0x136091804c807f 0x2cdc33f807d01d9 0x63c04e40ed8c3a) (w 0x27625d8625062a 0xdb20b6c2db12c1 0x4b4166418f85b6 0x2cec0308444836f)) (q (w 0x34009809a80c3 0xf0c007400d802e 0x5e02d87028027 0x1daa0dec3fd001d) (w 0x21d202fc82f00be 0x17ea0dfc85f0d8e 0xff40508a63099a 0x70e00681dd025e)))))))) (q (q (q (q (q (q (w 0xe320fac49f0d0d 0x128c1f684db093e 0x876103886e83f7 0x1b6036821b0465) (w 0x22210dc497001d 0x4c48940898246 0xb4c30382d1124a 0x15841c5401385a2)) (q (w 0x22c210fc4a707d6 0x1c24390875d16ca 0x1314058422d8b62 0x3433f88bb0156) (w 0x4cc2ad83828163 0x2ac46b861b00ae 0x2c400680071176 0x2ae1d0800e80af))) (q (q (w 0x4ce1038c490fed 0x12c42d280611855 0xc1409782250c2a 0x2ba030c621000e) (w 0x1c43840af856a 0x254c09f8774844b 0x1e5408b81db023a 0x1f3c52f80cf01c6)) (q (w 0x11f43d980131496 0x189c23c883b08da 0x11ac058887510da 0x111c124800d000e) (w 0x21cc1128a5f10aa 0x2ba119c00708f6 0x143441642358246 0x27b445d8b1f0a9e)))) (q (q (q (w 0x38c23588850f36 0x268c34342399106 0x250c47881cb093e 0x1c2c38982350d7e) (w 0x272c3fb882d0e2a 0x16c40658429084e 0x8e443b80e30f36 0xa1a11cc47d0f72)) (q (w 0x153c1688207109a 0x220c44288bb11ae 0x180211dc23908d6 0x277c4e289590eaa) (w 0x37c169898f0d26 0x79c3bd40df840e 0x37c3cd8235047b 0x11e4236836b105a))) (q (q (w 0x21dc423823b0472 0x1af411681f48473 0x11240ec866d0cde 0x11f411c87b883eb) (w 0x50a116c23308f6 0x11240ec807503ea 0x186267806083eb 0x9243c8883301bd)) (q (w 0x9045fa423981b2 0x226c4a189e5008e 0x1e443fb870b0e26 0x8e407184290196) (w 0x11b42d889cb04a6 0x364282820708f2 0x11ac52f80b10af2 0x2da42cf80c68473))))) (q (q (q (q (w 0x2ef444340c7840e 0x1e740ad80df10ba 0x8e4425887b04fa 0x1f1211cc47908da) (w 0x94c0098a4b00be 0x17e09a80cb1396 0x20c400980850e29 0x2c7c02f887f037e)) (q (w 0x11ac3138a5f0162 0x32c23c846d000e 0x8d2009c239026a 0x4c4e5882f1116) (w 0x7d43c040138472 0x11f43da87ab069a 0x2c7c4e5829e80bf 0x297c5e3845100be))) (q (q (w 0x4c21c80570c4e 0x11ac23d8233045a 0x17e50988608027 0x216316837906ad) (w 0x18b460c81a5834a 0x15fc3ea41f58306 0x8b625082db0f36 0x34c39483f101f5)) (q (w 0x188c07784bb09ee 0x8ce52f816481df 0x2c7c11cc9cb1049 0x1c02f82330f26) (w 0x38c099423b8c4e 0x66c1e083270ebe 0x43c1688c190a02 0x3c2aa8925080a)))) (q (q (q (w 0x189c11d818308c2 0x219c0cdc00700be 0x1dea11dc01308d6 0x8ec089c6290226) (w 0x66e009846b0336 0x2a7c13c812b16cd 0x3cc18782290136 0x774007809513b6)) (q (w 0x29ac006840f0386 0x25629c8007025e 0x19b405f8a290701 0x1a7c04a8539081e) (w 0x209419388530ee6 0xdac099816f050e 0xac24e82db040e 0x1e4c1a2800710c2))) (q (q (w 0x1c008808281e7 0x131c00b873c8023 0x5e00681dd083e 0x4c0cd80f310cd) (w 0x8e407482348107 0x4c041800710c2 0x3a656783128107 0x1714103897b0b26)) (q (w 0x72c3bf84a105b6 0x43c05484f70a02 0x18b4042800f080a 0x3a054c46b0306) (w 0x1dea079c3fb080e 0xd440b7885b0dc6 0x12f4095c2db10e2 0x8b4095416f800e)))))) (q (q (q (q (w 0x5bc003879b01c6 0x221425d812a82df 0x11ac054816f000e 0x20c009819b093a) (w 0x21c44e5882c8153 0x7d40f48235000e 0x20e04180a908d6 0x219a054c00701dd)) (q (w 0x1e4c244849d0466 0xc1c09440ef8f62 0x3c2aa84050072 0x18a402b80070306) (w 0xc0412a403988c2 0x16942d6852b00c6 0x13dc21f844301a6 0x18a400384bd025e))) (q (q (w 0x2e5a02bc00d08c2 0x109438889d30aa6 0x7cc099869d0cce 0x121c16c820714fe) (w 0x211c3cd87b90faa 0x18a41a6800710e2 0x274402b80a70072 0x3bc24e846b15ee)) (q (w 0x14e429a89f080c7 0x1ee416d862d0442 0x2e7c0d240d38912 0x188c25d80a909ee) (w 0x1e0406987bc8153 0x2a41a680630912 0x20c009846b01de 0x297c124885280c7)))) (w 0x127407388670056 0x69c7b10912 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,1842008535035191302),(2,9408979020799620145204),(3,231),(5,1148549861475950744),(6,163),(7,14631420108),(8,12349530259),(9,6510321717),(10,119860593524871),(11,69521315202566003788849297),(12,132506252460192),(13,9408979020254092533913),(14,140202833289268),(15,227799103071303192964608630789),(16,563003284903239712),(17,132044846272291121698703202191297617272855),(18,486439343196905492),(20,842263300809064500),(21,15033172057),(23,8486502183536870932647),(24,936836693155233925),(25,1153061707440529568),(26,12281348129),(27,255044967938511261152081117216),(28,9335137992517052760117),(29,10330573028283207852040),(30,846777896961876020),(31,631415614701629079690111230004),(32,1044949476249477253),(33,16913277052),(34,841840031871594703841940545556),(35,15348087426230293659655),(36,108210298300759652438523911),(38,104465886814260),(39,11437512780696078499861),(40,13208400238163494363143),(41,9408979020801029456029),(42,594277112988717726166548545671),(43,1139534415548309663),(45,69520614221782105707487377),(47,1139537160098857056),(48,1148550409553895583),(49,10201309237),(54,1333122119449739271),(55,26598581879521260597354501),(56,7241082702925061652800180282695705),(57,119860929085644),(59,14906365392320102588454),(61,9408744802284324724884),(62,77380661434357069687046196),(64,140202765713497),(65,10536853557),(66,132506252443867),(67,80273342496821),(68,100615447625752),(69,1013432526536933478),(70,72846340902929041206608005),(72,1153045213557817489),(74,8892235967669090885777),(75,631425591254546256987340120217),(76,563017030207938637),(77,9798992004),(78,140204713058529),(79,707149264204210309),(82,5152326320067807189286990678057095),(83,86871888822305),(84,17114603740),(85,14631419981),(87,824246703276368022),(88,140204713058524),(89,68724376117277),(90,1612345295340232757),(91,3992318007128340096864251444448811876868456514),(92,106389051217824415813804064),(93,56494056020439856734724854667553062916),(94,1062177338530972410665328869395),(95,123155906756641),(96,1148557008301211798),(97,1013431975707648145),(98,123155504037921),(99,463919144694620180),(100,9445872508401511276689),(101,548888),(102,87421711704116),(104,572017632728244277),(105,1008892084881170485),(106,227807566622136300878310850568),(107,1080987620459790493),(108,109961364119641),(109,14899470483),(111,172884047579961868590366044757694779432980),(114,227056063922231),(116,4686022498754260074528),(117,1072094462028075530909030547481),(118,9408979020801499217972),(120,86321663205428),(121,123709689569425),(122,86321931657268),(123,84122639835188),(124,86321663090740),(125,9445881521099331322062),(126,6789122480837670002741),(128,14647012049144898576388),(129,563003283426680857),(130,139103389311154),(133,224858517356605),(134,1396185709043703846),(135,1153045213423575185),(136,139103322218702),(137,1139542662221365405),(138,7342628389138921070644),(139,13423026323),(140,9408924968809408069794),(141,905324141086974097),(143,9445872500154973102240),(146,3763487110842024108038),(147,1153054010859290831),(152,123622995561076170835623961),(153,463908149041471508),(155,9408979020253958357180),(156,123155772538913),(159,522459663867091640850098307217),(163,108210298836690758753771558),(165,240188176162202172338383011860),(166,138548733771828),(167,945824578020953225474106408991),(168,932355636938875015),(169,1139543209090940981),(171,229255422992457),(172,56494340011320368309094489450470498324),(173,1134990677303173173),(178,1008916274136653849),(179,6789203543981494009908),(180,1085491219885859020),(181,1080990367829385369),(182,4612235508163019161636),(184,17114661089),(185,9445818456959176245408),(186,1387141674270367773),(188,138553499295951),(189,5152356008864469182996290690351129),(190,32039854985043497655443509),(192,147341873094660),(193,132506252443855),(194,1139543211977195725),(195,9445881510103006904510),(196,9408979020254428274848),(199,1950127366047457333),(200,175928370495517),(201,684600473298567201),(202,37782326473742674372927548),(203,63473212974270073737466467388511240222),(204,1135033558256508981),(206,9445881516146965102751),(207,76171034278137334873554997),(208,631422263793627950200926945304),(209,8264961083725333315637),(211,9408979020804720443444),(213,227062506643511),(214,1860108701961871415),(215,56628540252185),(216,77078245408419437501407385),(217,58488567378209362893152533128302297119),(219,999914579890004103),(220,104465886789684),(221,126457260597391),(222,1085487370991141009),(223,13135225821243812855861),(224,4503234731599910820776388678795406),(225,8892262989266855108753),(226,38388006922706997792669727),(228,140203169374408),(248,846777895284269108),(251,1945624866401779772),(252,139103321907353),(253,53171695959888906963168605208712855605),(254,56628875812917),(255,1148557000113053749),(256,99135717634039529469452356),(261,1878054376431001673),(262,95118829854772),(263,122059683471495),(264,11544076420),(265,11074043957),(269,1139532216391024797),(270,1878051628054552629),(271,38387195238941208133312544),(272,900805690938064921),(273,572017632728244262),(274,1966182),(275,103366375022644),(276,126455515504774),(279,16175136993),(282,100616052646041),(283,27807987382033601137901576),(286,131952201146521),(287,9445872500154033217681),(289,12416393268),(290,37783433282890696573395004),(291,1416267479735343670697610428981486495205670941),(292,48383411003412),(293,102266259734690),(296,77380661434356521609445582),(297,876598),(306,846777896961998900),(307,12416639028),(309,4686035998005652791320),(310,7261394823996903925873110807896068),(311,4612217475622701891606),(313,12282388532),(315,846774597487591476),(317,846777896022474804),(318,1134990677303009301),(319,101717107744820),(320,3800466178930456690708),(322,563000535520026653),(324,8302034745000006516893),(325,139100905775156),(326,9334881264244320534580),(327,846777897297674292),(328,103366375276596),(329,6789226065278165745716),(331,170427993604118),(332,9334881264244320411700),(334,1062952877763428389),(337,6509985817),(349,4899381273),(351,9335065932722716860578),(352,1139514621251829812),(353,86871082541081),(356,828762948495392820),(357,4612217473423544467488),(362,126037453499309721131712564),(367,1139543210634485812),(368,4575269945379467460636),(369,5192928280800835009890230386008116),(370,77380587498732847335899188),(373,9445872508950931677236),(377,26598397344524330000916488),(378,1153060607525888052),(379,6789122479187865673780),(381,860288145685758111),(389,4612082372579938213896),(390,139650796011678),(392,8855342480071494672436),(395,841831266642875643820152881158),(397,3911083585281550499844),(398,8892253969423082332296),(402,69826371182647),(405,292184982358160579810591817753),(408,9371774752391269875764),(411,131952201113628),(413,13691822212),(417,1468216364308684806),(420,711652307565264917),(421,77380661434346622581719092),(422,85772107948053),(424,131951596314645),(426,17181122612),(427,15101288648),(435,3579091739247530024996),(436,9334881253798960111668),(437,56628540252180),(439,12544348973408136609812),(445,8855342480073038233753),(446,15384998937022022721556),(450,5679530306271147446976474276634632),(451,17181368372),(452,72845197002109746018394248),(454,15053020595190753755202),(455,77380144799411770892738717),(457,8389402649),(459,1878069770600513589),(460,1787965339506745350),(467,131953677492356),(468,1400676115538296887),(472,195720318345289),(473,1153060607593439420),(475,828762947891413044),(477,15570755636),(484,13208400238163494838351),(485,138546787024920),(487,196819494232119),(489,132506251894836),(490,1153061707440578720),(491,77380550627781392637436057),(493,633901773896662832674883518516),(495,14093884494344469569567),(497,38387896309796549945917471),(506,108207051741363274258890775),(512,15570509876),(521,631424986496452501952418750598),(522,3911007013089346494470),(523,1884387),(525,29319919527911914922516500),(535,5192923313017466486056507903475720),(540,138548934877277),(541,27808540707794618759168020),(551,1135039057694040117),(553,100617059246132),(554,131956496146585),(555,1878069770399211546),(557,3925102674868556391585732791224401286610026526),(558,5172529480954918044955637892317236),(559,9371954909023969722518),(564,68725986730009),(567,633893309866241387797308178456),(568,106390158035981287140098077),(571,1130506872912248884),(576,106389051190796770332639261),(588,572013782424281141),(589,1008928926910218396),(590,16912449632),(620,11437512808733759160324),(622,106390158035981836896297033),(625,14698143897),(633,905310946544746641),(638,76473450434700800018735264),(650,106389051208812818512216095),(651,59485346408087065187029508109560332292),(658,68725382750237),(659,1144037465621373086),(677,131954818351157),(686,131957301805228),(689,12987070831177568550941),(690,201219084509262),(696,9445818463005819134127),(733,195719647010852),(741,1720444884563533915),(748,1531292598890332233),(749,115464960131176044576833604),(757,9372081024658688254136),(767,1720444884832018526),(769,17114734824),(777,1153061709319626942),(794,1769950938648330244),(795,314463368375831114154378469384),(797,1823994134646661126),(798,126033542186047456325828627),(801,238051180077109),(802,4686022485557503213606),(807,3547445),(808,10367601624420723245078),(811,1044949476249239623),(812,175925887229977),(813,26374651962),(816,1153045213423599775),(820,2629913),(822,3514649),(823,3547417),(825,3318043),(827,3514653),(831,140204713058511),(836,3547433),(839,26575978554),(840,14942340130748496445506),(841,27112849466),(844,819740904289386517),(845,7674633752569565028488),(849,563003283426680863),(854,3547447),(856,1878069770197860425),(858,23891558405),(861,981896882443313314),(863,3547457),(866,131956026753228),(867,195719982555189),(871,9445818456959444263057),(874,16980443361),(876,14610298737421724516418),(881,8302034753246343700625),(885,3137895),(897,999914579286220959),(898,139650795937950),(903,3449189),(904,3481957),(907,26598397344524329598238728),(910,3481959),(914,314474552489432272435614580767),(919,8486484173537817460935),(927,138548934582325),(933,140754468741339),(947,107598013912907295467454500),(956,32038969451244420365172740),(966,229256563720269),(967,139651399532613),(987,68727664812061),(995,17114833080),(1005,596753900130786238646340165767),(1009,123708346982553),(1012,56494339984085082981924333236598751238),(1014,572008833682432038),(1018,729663412976517215),(1019,195719982514229),(1020,10330613559580409667606),(1022,5192923331761277016428560355983380),(1030,16980517048),(1055,981897982155882520),(1060,27808540784355812424450056),(1079,1878051628054552612),(1088,15436406927),(1092,175925887229981),(1097,1720444885033467998),(1098,1720444885033271351),(1099,563017030878855200),(1100,210015244501075),(1101,3416421),(1104,3383607),(1106,292180447668761823200202113044),(1109,3416445),(1114,1153061708313116883),(1115,544759509646406076895413289100),(1116,1860056471401062422),(1118,140201826705561),(1119,3383679),(1122,123708951306390),(1123,1261023840260243464),(1127,1153045213624926367),(1130,14020088505352483176521),(1133,314474553264218049228617482272),(1136,17114833128),(1140,122059079737497),(1141,3416405),(1145,2892097),(1147,3449173),(1151,122059280867463),(1154,2629943),(1159,1860051520981450790),(1160,1139548159443697773),(1161,3911115110478942584890),(1163,905332937381265540),(1165,122060489146518),(1168,3416373),(1174,1013419877589385268),(1176,13023838213585336967197),(1180,3514709),(1181,1134990675491397656),(1182,725163659088871452),(1184,1144046804959764569),(1185,3383655),(1187,13023815695585320837125),(1193,69520983161160032230490260),(1195,1878069770264739893),(1201,37783433282875301464145940),(1203,1135017065582436441),(1206,169328817643570),(1208,38388006873147058443141158),(1210,101708449873944),(1211,900819987542515766),(1214,4685743240939793858592),(1216,127008492822678),(1222,15348127970173423124512),(1223,38387490413869084560605242),(1226,240188780625112002195844497416),(1234,841831266642875643816595996676),(1236,139102919057565),(1237,1396180759362314278),(1238,1396185707164639270),(1240,314473646569853338256736452640),(1242,109960826658825),(1244,217728804692060),(1250,122408425186410819356295234),(1252,1531278305037680660),(1253,6912663605),(1254,12544222867670365020189),(1255,1531274456747098185),(1256,101717040627765),(1257,119996218169786276178550809),(1260,1531274456746983475),(1266,3514697),(1268,14647012062339038109700),(1271,1878057675368579149),(1273,563000536862203924),(1274,563000536862203929),(1275,210015244501043),(1276,15348087403687419478024),(1277,1531274456746844180),(1278,1144052852273717341),(1285,109963377156150),(1287,1387138925356941337),(1298,15385147558010628374588),(1304,1010196854899879905402200621122),(1305,572025878327296032),(1306,900805697582202901),(1311,1396185707164614694),(1313,14094090335),(1314,3481929),(1317,572010483016966175),(1319,1044949476249313415),(1323,240188176162202172338382995464),(1325,14899790003),(1327,16980517065),(1328,169328347856916),(1332,9372080983420290474079),(1333,14698143894),(1335,15570755737),(1340,122059079540889),(1343,169328347684884),(1345,2924825),(1348,1153054010859184288),(1350,828750302635278469),(1353,1153054010858791057),(1355,1022632168554671294810721402902),(1356,140202833658006),(1359,14899667091),(1363,140202833756310),(1366,1711437685778513980),(1368,17114603704),(1370,85772108734599),(1372,824246703410585748),(1374,1135007172124975158),(1375,16175079625),(1377,38386641647440321484890120),(1381,1139540462862303411),(1389,169328347856925),(1390,572010482547023901),(1392,4686004472810677403680),(1394,1531277205727543364),(1395,12987070831177568550943),(1396,12987079838376621965344),(1400,38386973864503724363481108),(1401,1396172513024925721),(1404,3246897190544387244040),(1406,1612353544697462839),(1407,9335178533710866424028),(1410,572025878662783007),(1413,7674750846159742443653),(1416,11437512780695877181465),(1422,208915598639163),(1423,17181368473),(1425,217895582757038166813528195080),(1426,4575283472122610548802),(1440,227056533954615),(1441,828749752879423623),(1446,828750302635262087),(1447,88520953937948),(1449,828750303037956244),(1456,108312969494662),(1457,175930249535520),(1463,23892394091),(1468,8892262976622471291020),(1473,572024230268166199),(1475,1878051628054626377),(1477,196819964190775),(1478,217901628124150118095859662856),(1479,463908148705787912),(1480,15101288598),(1486,14898749463),(1490,9445818456959310045329),(1493,16174883000),(1499,572025876179583005),(1500,69827377233949),(1502,17114734793),(1510,1842008533156143110),(1514,1008892088639291413),(1515,711654513232298005),(1525,4612163451120414900282),(1532,1144000075715223573),(1542,4685896366076239069216),(1546,67705749572679284164395062),(1550,169328482099229),(1551,140202431004822),(1554,1531272257321115668),(1555,169881459154997),(1558,10330573013989154013204),(1560,85772108308513),(1562,819740897712709653),(1563,1035913683047718933),(1566,1035913686403563541),(1569,222108462850077),(1575,1819630178431926301),(1577,1387190602873348132),(1578,169330361204789),(1579,1010191112170163810792387452994),(1581,175925417467933),(1582,1085487370991116421)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751070 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x12840e585b101d1 0x171427b85010f66 0x127439f84050912 0x18b40428039001e) (w 0x34c003846b0306 0x3be6138c1c810b 0x4a60fc87b9105a 0x4a424e84890f71)) (q (w 0x214438808501a6 0xdac4184085800e 0x21d4244849d03f2 0x1c04287bd17f2) (w 0x18c23580d30152 0x3a009c0130106 0x12f40ef838f09fa 0x49c00740638c56))) (q (q (w 0x20e31581850e96 0x1bfc4a388eb0175 0x13741f6817c810b 0x1c242e5831309ce) (w 0x19b433788bf0d7a 0x2ee2d981d90cca 0xc6a069c2db1465 0x10cc273802d0746)) (q (w 0x23ac3848a0f085a 0x38c333866f1242 0x8c33387f8805b 0x8e0ea80e306fa) (w 0x248447589fb14c1 0x16b444082ae824f 0x3a094c1bb0e06 0x92a095c8c51722)))) (q (q (q (w 0x34160416f801a 0x16006800482fb 0xb8a0c2c00d07b5 0x3435d419b801a) (w 0x75600682fa834b 0x4520f9c00d0fe9 0x3409f4115801a 0x4660068118827f)) (q (w 0xafa0cec00d0339 0x3448b41f5801a 0x8ce006845c845b 0x14a03ec00d00f9) (w 0x340d04053801a 0x69e00681a68343 0xfa060c00d0181 0x34076403f801a))) (q (q (w 0x263c0138516801b 0x9e3fb85050b62 0x139a076c129038d 0x6c2094c4471262) (w 0x133c18288bd0b4a 0x78c0e080ec8363 0x6ec54f81231722 0xcfc18d40ed91d2)) (q (w 0xca42cd80490a36 0x24e421989cd065e 0x5d435287190d3e 0x39c2da826906fa) (w 0x1ae40fd4049888e 0xdf409484e109ba 0x39c0eb82d91262 0xfac1004129888e))))) (q (q (q (q (w 0x70616c8a328377 0x250c1ad826d15b5 0x149414282050c9e 0x2ab44b1874f0e86) (w 0x39c16c85b10b8a 0x57c0ae8026838f 0x19dc0c5818d02c2 0x1a7c19989430e22)) (q (w 0xa1c09986970d3a 0x4fa013c20701ce 0x562099c9530842 0x16c44d6821f009e) (w 0x1bfc1058912827f 0x1384169821f0b2e 0x12ac52583e315c2 0x1ae20acc5b103a2))) (q (q (w 0xb6c0e88313072e 0x16d410c82ca82bf 0x13e352804e82c3 0x212011c2d90045) (w 0x23ac09f814300d6 0x1c2437f86ad0cde 0x5640ec814b09ce 0x21633481fa80d7)) (q (w 0x238209fc2bb10bd 0xdf44fc414b8a76 0x62e07182d903a6 0x8d20a5c0070295) (w 0x198439741fb83ce 0x7da100c7e3119e 0x63e2d982db031e 0x3b20fbc1e30401)))) (q (q (q (w 0x1c25e81e3015e 0xb640c840ed8246 0x33c02280868323 0x1f5408e8133013e) (w 0x1ee40f3844702b2 0x23ac35b877b0322 0x34435288a10ac2 0x45c1348219147e)) (q (w 0x1c43881350196 0x2d3c11a404590ee 0x111c09481590f72 0x1c43881350196) (w 0x219c022882d10ee 0x3243bd4045910a 0x21c431480ef0f72 0x63c021409f800e))) (q (q (w 0x27e4428013013e 0x72c0e680af0f71 0x10c3ea82db1466 0x20b409181f901da) (w 0x4c4428045013e 0x33c09940458a96 0x1df40fd87ba813f 0x52406040c9905e)) (q (w 0x7440b040c18312 0x2d3c04f87b881a3 0x111c024836f0ef6 0x133c0d684190dd2) (w 0x3443ea811d117a 0xb6c43b88710432 0x27e003816a8093 0x219c0a580491105)))))) (q (q (q (q (q (w 0x12604f882d000e 0x11543dc83d501ad 0x1a9416d892102ea 0x2ac406089ab0086) (w 0x16d402480a90c46 0x21c404f882d0432 0x152c0038013008a 0x40c439404590b6)) (q (w 0x6bc43840498f2a 0x8a060c0070f36 0x2ba406f40238892 0x31c09383ab0dfe) (w 0xd4422480c7804a 0x211c0ec844f0bba 0x1c009879b10e2 0x34644280c104a6))) (q (q (w 0x15c09781f50885 0xb640134057897a 0x35e24a8112804f 0x1f540e780270f72) (w 0x1c438879b00ae 0x17144b14057908e 0x81c02b849d05b6 0x4c433882d06a2)) (q (w 0x34402280c104a6 0x1f1c2274057910a 0xa8422140c193a2 0x3461a384cb0c26) (w 0x137c4d285910791 0x1c6403489390ffa 0x1bc34f854f0dfe 0xa1c01281271646)))) (q (q (q (w 0x141410383510892 0x128409b82d110e2 0x186c3e380d104a2 0x94c0ec80070ba2) (w 0x1be22780c1052a 0x1e6c037800b10cd 0x15e022801300ae 0xcda037c11b0ef5)) (q (w 0xdec03787d515ba 0x1be4e5882d056a 0x7a402181c10f71 0xad41bd81f90396) (w 0x1bc43389cb105a 0x11402b8225110a 0x172405a406f8026 0x2d64ab816d0e32))) (q (q (w 0x9a40ff888305b6 0xf2428a40c1840e 0x171c2e487110ece 0x1bfc38c869d0b1a) (w 0xb6c4ab828712c6 0x1f5406781cb1106 0x6c403d837b0f8e 0x1c060882d056a)) (q (w 0x141410381350196 0x5242d28aa680f7 0x2ac41eb803301f6 0x219c00d84bb0c46) (w 0x15c037822500f6 0xc5a00dc013008a 0x4c462b40338de6 0x2ec0358ae1043e))))) (q (q (q (q (w 0x764443887b01c6 0x1162da82950002 0x76420d80850285 0x295c1f58075089a) (w 0x212c071807503b2 0x12202bc1d901a6 0x1160ec80d3008a 0x244a024c1a3105d)) (q (w 0x11a442e406b8946 0x1ee0a9801a80df 0x215c42a80e3018d 0x1c2ee82bb1066) (w 0x21606c81d90026 0x1bc022825300ad 0x3640098007010a 0x7943e54045827e))) (q (q (w 0x4440e980271512 0x104411f80390442 0x215442b88330c4e 0xaec4298771000e) (w 0x1f2c3168a92804f 0x196415d88530ee2 0xb6c556874f0d7e 0x11409f8027093a)) (q (w 0x1b62013c0130036 0xe640e180170156 0x6ec572834d0692 0x32c14080d902b2) (w 0x1e4419687950f2e 0xd3453f8780802f 0x43c0f58172808b 0x1e4c1ab862d008a)))) (q (q (q (w 0x24e4036875f002e 0x1c4c344864f13ca 0x272c363878b0e2a 0x1e543c8879f040e) (w 0x6c0038013004e 0x9e2348872802f 0x195433b81810319 0x9453f89d30d3e)) (q (w 0x1d433388330f96 0xb640c5801f06fa 0x184029834d0442 0x5c06c81d900f6) (w 0x56a00fc0130036 0x7e00f806f0726 0x84c24983bf033d 0x15f42b68009002a))) (q (q (w 0x2a642d288b50826 0x274408c82a1154e 0x180c0c385bd013a 0x5941ab80a90976) (w 0x5c3108007003e 0xb6c62a40098036 0x190c49c81a1139e 0xd3438a87130c9e)) (q (w 0x1e5406c82490d8e 0x1d7a00ac791000e 0x1e74059878103d6 0x1e4c25d809d0032) (w 0x5c0048791002a 0x232004c01b0026 0x50c04381a500ce 0xb447f80db0886))))))) (q (q (q (q (q (q (w 0x42425084a714d6 0x11244528af101fe 0x14e4443887b04fa 0x297c01385b503b2) (w 0x11240bd4015800e 0x76452f8469002a 0x29a42248af0802b 0x11a40ec888704fa)) (q (w 0x7e01589f4802f 0x8c3dd80950ef9 0x297c00a80491096 0x5c23481a909aa) (w 0x2afc00f401594be 0x297c0098015093a 0x11200ac01b0012 0x9ac3c5875f012a))) (q (q (w 0x1d3c3278b050f06 0x1e7c2e282db0bca 0x1e4a00bca5f0f3a 0x4c00a8017157e) (w 0x245de801b0012 0x5643eb40098036 0x2174443887b12ce 0x13c124401590e6)) (q (w 0x2154103844710de 0x4ca00bc5b31396 0x33c61a876b169e 0x208c4bb82490252) (w 0x32c003801704a6 0x190c38a4017826a 0x5c43a8831037e 0x5e08e81a9000e)))) (q (q (q (w 0x81c122859f02d9 0x21cc22382db0b8a 0x4a4064401f90aa 0x94c09a80cb10ba) (w 0x27dc54681f28047 0x1dc44b681e11686 0x193c45f870f0d8e 0x2ab43a787430e92)) (q (w 0x1c00f802305b6 0xad414a811d022e 0x33c5a78ab88047 0x221c4a089f30a4a) (w 0x5c15a880d0046 0x8744c640178352 0x1f3c22384ab03a2 0x5643e2402390aa))) (q (q (w 0x272c129882312ee 0x272c41840238046 0x189c58f802310ea 0x5c09a80cb000e) (w 0x1f2c38786c68047 0x2ab4582801f0e92 0x32c003801505b6 0x560118017026a)) (q (w 0x221c4a0815f0fb1 0x5600b8023002a 0x138c003862d03ed 0x2c7c24c8824802f) (w 0x7e00388610c4e 0x63c067893d1829 0x7c24e89f3038e 0x214c430802b10c6))))) (q (q (q (q (w 0x1c0d4801710d6 0x5e00a81350196 0xe404586cf0ee9 0x1774003886100be) (w 0x244088401f8c4e 0x20943b58ba503da 0x189c58f801f1396 0x72c05787b2803f)) (q (w 0x1f3c0918a3318b6 0x1d3c35f8007104e 0x208a011c2db155a 0x1b1c3e540258d8e) (w 0x2bc00c87b0804f 0x316c44981cb0942 0x9409180271466 0x22fc38780230b62))) (q (q (w 0x1d0c3a4818f0d7e 0x127416d8aad0e9e 0x5e00a8017003e 0x2bc07e8a8d010d) (w 0x20c40f68123056a 0x6fc38a86430efe 0x5400b887510d6 0x1f3a00ac117000e)) (q (w 0x5e41388730d46 0x5c33f821b0161 0x79c11a8133023a 0x9243ba80cf186e) (w 0x1c0e48855088e 0x7e4e58017802a 0x3c45b867f02f1 0xe3404383a1011e)))) (q (q (q (w 0x6ec572811d0242 0x1b2c49c80030266 0x874389804703ce 0x81c0678c350ed6) (w 0x208c1248a0b0d8e 0x45c09a80cb12ee 0x5426a80070392 0xe00f8253002e)) (q (w 0x25c24e80b30f65 0x1c42a8861013a 0x92407387b0802f 0x3c0408853092e) (w 0x72433f80b1013a 0x25c3d4401f800e 0x7f441288230166 0x5c00f849d05b6))) (q (q (w 0x543108b1f0006 0x14e45374003800e 0x21d410380b4802b 0x9a40cc82db031e) (w 0x5e0018a5f000e 0x1dac279820718a5 0x17943e2874f0c9e 0x20bc2e28b0505b6)) (q (w 0x297c00a80171062 0x2afc412401f8006 0xc00f8015002e 0x6c0048003177a) (w 0xfdc00740038026 0x4e204800e8013 0x18a00ac4cd036d 0x10140b440179352)))))) (q (q (q (q (q (w 0x271405c86908037 0x7e0eb848108e2 0x8e439805f0f65 0x152004c4030011) (w 0x96585809b00f2 0x4aa013c47f1461 0x92016c12f0512 0x189c1aa40098012)) (q (w 0x75c51940258006 0x12ac074403985ba 0x1140858026808b 0x9e2d885c507c6) (w 0x2a5a01cc4830071 0x1443f440459142 0x172c2ce859f04e2 0x22fc47b8a3f052e))) (q (q (w 0x1d0c3a486ad1286 0x11e22385b30e9e 0x1edc35b8599121d 0x1102024c2dd1112) (w 0x13e04d822d0242 0x14600181dd0465 0x14e09e843b0ca1 0x79c5a682f70135)) (q (w 0x26a02ac00301ea 0x83202bc07900fe 0xc132405f8006 0x18e001827680c3) (w 0x3da036c00304f5 0xc139406f8006 0x1ee001828a80f3 0xa3a03fc0030519)))) (q (q (q (w 0xc14840818006 0x21e00181b8810b 0x25d2045c0030525 0xc14c408d8006) (w 0x2460018226811f 0x5f204ac0030801 0xc16440978006 0x2ae00180cc813b)) (q (w 0x12057c00305a9 0xc0c240058006 0x2ce00182de8163 0x66a05ac00305c1) (w 0xc17240b98006 0x30600182a28177 0xd5201ec0030079 0xc0b340c78006))) (q (q (w 0x33600182ea8193 0xbda068c00305e9 0xc19840d38006 0x38e001834a81bf) (w 0xe12073c00306d1 0xc1c340ed8006 0x3de001892c81df 0x53207dc003076d)) (q (w 0xc08a40fd8006 0x44e00183ba8207 0xc4208ac0030795 0xc07841198006) (w 0x46e001827e81e3 0x72090c00304cd 0xc121401d8006 0x3d600180f4824f))))) (q (q (q (q (w 0xa207cc00301f1 0xc1e940298006 0x4ae00181f08253 0xd2098c00308ed) (w 0xc22940358006 0x1f6001807c8267 0x3209bc0030325 0xc0d3400d8006)) (q (w 0xfe001803e827b 0x2c72001c0030099 0x1dc34986a51156 0xb740e68a32809b) (w 0x2414579413f8912 0x1ab403b41498cb2 0x42c0a481970eba 0x16d42b08691071a))) (q (q (w 0x1de24284730432 0x14c13780690829 0x16d408381cf1586 0x2fc17940538432) (w 0x1a601581350f9a 0xca07cc0f90135 0x13408480eb0c76 0xce03a85b30e2e)) (q (w 0x19945f584af1171 0x16cc083803b04de 0x65c075875c8077 0x11cc24285b30076) (w 0x1362d98b108077 0x2262014c02902dd 0x1e42075c4191486 0xfd402240f781ee)))) (q (q (q (w 0x112401540459286 0x274c5b1868e8213 0x2b41fe80128297 0x11ac48885108027) (w 0x39c05781310406 0x2b644d80f500f6 0x23ac2ec878d032d 0xc4c1ef80b481cf)) (q (w 0x45405686b90eaa 0xcb4223821f004e 0x2ba056c17f03a2 0x1fb405a40af85a2) (w 0x86410f8c0d004e 0x165c5c340278956 0x27bc34840b58dfe 0x138462185970dfe))) (q (q (w 0x11f45708c0d1362 0x27bc356810c8263 0x7c4e287090dfe 0x23ac4ec401f888e) (w 0x313c62186b912fa 0x86410f8131003e 0x7e23e832d088e 0x111c4d880b509c1)) (q (w 0x10743bc8644816b 0x10ac58e82090b3e 0x1d5447588ab10de 0x4362e2832d112a) (w 0x4cc4c0802f01f5 0x40c221402f8236 0x46e0928c248207 0x1ad2078c0f101f1)))))))) (q (q (q (q (q (q (q (w 0x2da07cc3351392 0x16ea05bc943148a 0x177c0ab41259506 0x2892074c0e90eaa) (w 0x12ac05a40af815e 0x45401c8780816b 0xfba098c1270182 0x2fc3c187250132)) (q (w 0x1b9c19285610a0a 0x2663cb85c50216 0x3fc19e83a9052d 0x42e10c843f087a) (w 0x107c0318c5d0081 0x3c404d810b0b5a 0x1a42020c0ab11fe 0x9c41d0816308ae))) (q (q (w 0x224c322883f0eaa 0x10425084cd098e 0x1a4c33980990352 0x1e5c0bf82d105ae) (w 0x8642d9879b0a72 0xc942b085c50a0a 0x10600380c10f2a 0x15c207865701c9)) (q (w 0x2fc06287430156 0x17140208a330bca 0x45404687950a72 0x304000893b0f36) (w 0x1060038121024e 0x17e402085eb0b7d 0x26611e81188083 0x297c060879b024e)))) (q (q (q (w 0x297c3cd40418082 0x31609381310182 0x8b40a2820f08bd 0x16b401e80610136) (w 0x1572030c12b0216 0xf40368acb00be 0x107c039403d80de 0x26c19d804f02a2)) (q (w 0x184293849b007a 0x12ac60682d10256 0x75c28285f90faa 0x3043cd81190f72) (w 0x16fc29c88710432 0x7843bd403d800e 0x17e42de862f007a 0x14e4060879b0232))) (q (q (w 0xf602080c50b7e 0x6d404087050421 0x324017809700de 0x1e409180030266) (w 0x1e6c08c803d105a 0x16f429c862f0182 0x17e402080c50b7e 0x10609180de807b)) (q (w 0x1eba027c0550ee1 0x45c42e804f0072 0x3043c88127004a 0x1aa01cc03d10b6) (w 0x235458e810d0aa2 0x36449d8115008e 0x88c2b0879706b2 0x9c3c1403d8432))))) (q (q (q (q (w 0x26a013c797017e 0x11e0ee80318062 0x133405083e706a6 0x20fc1fe80270156) (w 0x157c0bf80b301a2 0x1e5410c875f0446 0x9e31380c1000e 0x9c3c08c31003d)) (q (w 0x1e5c3ca85b3007a 0x43c580d90f36 0x1c09081270182 0x1d8a027c03906b2) (w 0x15040568b4f16a6 0x32c07a817f1706 0x4542e2811700aa 0x25429d80c70c4e))) (q (q (w 0x16cc09a8359000e 0x45c02a80070eea 0x76c5a9405f86b2 0x7143e2406181ea) (w 0x17c223847b104e 0x14ec0638627022a 0x4d41ac8007012a 0x17e407a804100c2)) (q (w 0x364013803c80bf 0x1c3ca80cb06b2 0x246c00940278182 0x19402e875f0126) (w 0x2740ea822900b2 0x224250808701f6 0x4540e288db0f06 0x16c41ac80d91276)))) (q (q (q (w 0x332009c0070f2a 0x80c108828108d6 0x1fc0478081019e 0x1e2c009807b0c4e) (w 0x1e6c3ca8027026e 0x13c02f80070182 0x34c04d40138072 0x1e843b08b4f1686)) (q (w 0x1edc3d98447038a 0x1d5407540278b8a 0x45c013403d8246 0x31c31381150872) (w 0xd6400380950a76 0x16c400f4027826a 0x27455a8228803f 0x22407d80df00b3))) (q (q (w 0x11f400f878b016a 0x1e5c3ca87810b62 0x17e40608c310196 0xe40278013004e) (w 0x1543b94013800e 0x2540938539022e 0xa200fc01310ce 0xe041c480f116c2)) (q (w 0x103c02b8a4f0d36 0x9e0ee80ab0a72 0x296c09680f100c5 0x167c12240298886) (w 0xa201cc5c512e2 0xcf4250803905a2 0x2e3c1958203021a 0x9c4298075065a)))))) (q (q (q (q (q (w 0x1dc02987cd0ee6 0x218c41b802b0446 0x7c3c985b110ce 0x48441280278432) (w 0xa6003801310c2 0xecc05d801501e1 0x1f6c023401580f6 0x543b983fd0142)) (q (w 0x2e3c03482030156 0x214c0078075065a 0x297c31380d10166 0x209410c802910d2) (w 0x1c43088670242 0xa6009801f0f26 0x1c009802710c1 0x1dcc3ed80f0804f))) (q (q (w 0x1a4101801500da 0x3c03a832d171e 0x189c06880b310a6 0x9c434807b14be) (w 0x1c43088670432 0x56009801f0f26 0x3fc0a0822b0249 0xd4015821501f6)) (q (w 0x2f3457c402780ea 0x11cc5f5838d05ae 0x199c0a54047890a 0x11e02380af0d72) (w 0x199c33288bf01cd 0xd0402387cd01da 0xac013832b067e 0x16c42828863106e)))) (q (q (q (w 0x1d401a800710c2 0x33c2174027865a 0x21a403d862700fe 0x214c03a832d004e) (w 0x5441280351756 0xac00f87930052 0xe200ac01310ce 0xf4412401f8432)) (q (w 0xcb400f80af048a 0x171416e88530912 0x49c01280fd0a72 0x2184433802b012a) (w 0x4c00a87b1000e 0x30342a88246803f 0x225c51981490446 0xa610c85c505ba))) (q (q (w 0x11d4243833f1649 0x1c4424832b0762 0x20dc0158bd5065a 0x1d410c87b110c6) (w 0x21a452f88530f26 0x219c43188370052 0x1ec400388610b62 0x7c3c980150272)) (q (w 0x121c05b40358026 0x2124332866b08ea 0x1d401381430073 0x214c5ea832d00e2) (w 0xd441281211756 0x1ec400f87930272 0x218c41b802b002a 0x4c43085b110ce))))) (q (q (q (q (w 0x86431b4013800e 0xdd40378154802b 0x47453c80db045a 0x5e24a8016803f) (w 0x4442f683f90ae1 0x4a013c0970c56 0x115408c402b8252 0x1c04a81270a76)) (q (w 0x3a015c0130056 0xd5c24a80b30306 0x1bac5c54035957e 0x170c2c3855f0c0a) (w 0x20fc202855515fe 0xd5c04181830942 0x18b4077878b157e 0x4c00387950b62))) (q (q (w 0x1c2c0d583e6807b 0x153c05883b10146 0x17c42be85f1059e 0x16b42108177004e) (w 0x2a2408581ef0b4a 0xf408883f90972 0x2afc1ab85f9061a 0x1414077878b045e)) (q (w 0xd431680070f2a 0x7943af40278026 0x11ba01ec4bd0032 0x11e20881eb1512) (w 0x1d7c023813f0f01 0xf43c180270086 0x1e6c55f862d01ee 0x4a013c0130056)))) (q (q (q (w 0x107405e402b957e 0xd0c361863504e2 0xf3c57e813b0096 0x226c38e866d0d6a) (w 0x2bcc35286a90d56 0x1ebc51a88550a0a 0x409a844b000e 0x8a01ec107052a)) (q (w 0x1ebc0038075002a 0x1362011c01309aa 0x226c45080f916de 0x30b4333866511d6) (w 0xac01e802301ba 0x16cc01a81cf020e 0x8e00984d5093a 0xae0a180710071))) (q (q (w 0x112c19687cf17ae 0x1f443e5800700ea 0xe609a87a1014e 0x112c00c81e50ee1) (w 0x2e74195403d897a 0x212461e82190e2e 0x11ac4da8771065a 0x6404181cb03ca)) (q (w 0xe425e803d000e 0x4d401a8023157e 0x135424e85b3004e 0x8e14a80010026) (w 0x1d4505844b0055 0x208c3d486990b62 0x1c07788270002 0x12743158035014e))))))) (q (q (q (q (q (q (w 0x4c09a8abf09aa 0x1d450582368057 0x208c34c81cb08d6 0x5c07780190106) (w 0x4d455f802b097a 0x4c26a849d0c56 0x5e013802304a6 0x1d742f08551029d)) (q (w 0x1a9435680771156 0x4c26a8af31706 0x8e14a80010b8a 0xd942cf83c50235) (w 0x23ac4508a45009a 0x85c33386650cd6 0x18dc0a08015171a 0x56196810700ea))) (q (q (w 0x8e083826f0045 0x9c3e5885710aa 0xca015c0070b66 0xec10c8b830ac2) (w 0x112c00a87d10f9e 0x9c26a802b00ea 0x1c14a80010b8a 0x43c00740158026)) (q (w 0x540e582c31512 0xd5c3168017004e 0x5a015c013157e 0x29c0098abf002a) (w 0x5601381350056 0x215c3d7802910a9 0xa54000801309aa 0xc2c3b0402b800e)))) (q (q (q (w 0xac4da844b065a 0x640e581df03ca 0x4c55f8015097a 0x17fa00ac017004e) (w 0xae2e285b101d2 0x176a019c1010d1d 0x199c33288eb117e 0x212407080330282)) (q (w 0x1284061876a8067 0x11ac0c1802b001e 0x73c003882706ae 0x3bc41180170f8a) (w 0x540098abf0c5a 0x128400c402b804e 0xb5c3b5803303d6 0x112c196802b1466))) (q (q (w 0x1f140e7800104a6 0x3bc4118075002e 0x18b40138015157e 0x2edc3d4402b8026) (w 0x1f140e7802b157a 0x9c009862d01de 0x5e00a80170bba 0xae0ef84bd0059)) (q (w 0x6407781e50ed5 0x5400b84bd0c5a 0x16c401140158026 0x543bd4017839e) (w 0x7ac25a80088047 0x4423580230dc6 0x20b4089853b0242 0x21c406b8043002e))))) (q (q (q (q (w 0x1c009802710ee 0x1c140434009802a 0x24404283a70422 0x20b40048a3305a2) (w 0x17e406b8043002e 0x73c003887110ee 0x543ea8013004e 0x10740ae863c8013)) (q (w 0xd0c361863504e2 0xf3c57e88c70096 0x226c38e866d0d6a 0x1a9435486ab01ba) (w 0x20b41ac810715e6 0x18a436a80ef0a76 0x1c4388505108e 0x445dc80428023))) (q (q (w 0x1f540e780090f72 0x21c42d88013004e 0xc2004c015000e 0x30c36280a50142) (w 0x42c20f877b01e6 0x21c428285f9105a 0x12f40ef80db000e 0x4600a80130012)) (q (w 0x44015853b0225 0x240098015000e 0x47c0f2877a8023 0x1c31486d50a76) (w 0x1641554017897a 0x1e4090812f0116 0x5c0218029105a 0x2400887b903a6)))) (q (q (q (w 0x211c013813509aa 0x4c003887110ee 0x38c0824009802a 0x19fc03e860f001e) (w 0x1409e800d0c3a 0x14418e81bc800b 0x1ac437f400d83ba 0x111c5b181b31226)) (q (w 0x8c44ca401183a2 0x4425483eb06ce 0x7440108447065a 0x116c0a381948023) (w 0x4e00480110432 0x20c409181030081 0xb742b184a10026 0x1dfc02a87bd03ae))) (q (q (w 0x1b2c37f87190376 0x45c05786b90d4a 0x27f45d5885f0f1e 0x1e7c0128127110e) (w 0x213c43f80c11282 0x4e004800710ea 0x11ac20c80ff01a9 0x13dc21e84430396)) (q (w 0xd5c00d862d0032 0x5603a844b157e 0x12f43ec81cf05e5 0x864195833d002a) (w 0x112c03a88310b6a 0x217c3c7879f01de 0x21ac55f81290c5a 0x2400388750026)))))) (q (q (q (q (q (w 0x1e42009c009110a 0x273a00ac8530182 0x22844a188eb028e 0x5e10c86b70d72) (w 0x17642b28b410dd1 0x2d8c32d89130e56 0x241968021006e 0x156414e8b8e8013)) (q (w 0x2de4006800f00ce 0x3c2006c1dd0126 0x3401f8c1f025a 0x67405c81dd00b6) (w 0x1e0c0048c31001b 0xcb43af80170022 0x4543c580d91276 0x43c987970f2a))) (q (q (w 0x343b94009802a 0x86418580690f62 0x2184412849d065a 0x24060810900ea) (w 0x18840638015000e 0x23cc5734009977a 0x1e0c06c893b0022 0x43c98797022a)) (q (w 0x209410c8068801b 0x34060807510c2 0x1c00484a1099e 0x2ef431080c7002a) (w 0x105c310800501de 0x14ea004c013000e 0x49c04a80070132 0x16d402487b8801b)))) (q (q (q (w 0x343ea800f8432 0x254003853b003e 0x4c09387c701fa 0x24433800710e2) (w 0x3a006c009105a 0x1c3ea8871047a 0x34267882d10ce 0x1f1c29d80fd0232)) (q (w 0x4c0038127012a 0x22d4085400d8012 0x46060879a801f 0x36006800910ce) (w 0x48c001860d005d 0x219c00880c7013e 0xe0098009001a 0xa5c16e89e90f01))) (q (q (w 0x1ab418989b90d6a 0x1adc3a1870b0926 0x2e2c02280730e42 0x3c085855f0ada) (w 0x12ec28285b50432 0x7ac3ba400988d6 0xcb403a830b0f66 0x1c3ca88550896)) (q (w 0x1ea40f5876a801b 0x282c22580750616 0x34004808d1046 0x2ac40908001003a) (w 0x2a400c81cb06ae 0x10c31184bb177a 0xc0038417000a 0x2c29d40018026))))) (w 0x5c400e80070002 0x130006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h24 h28 h31 h32 h42 h50 h52 h64 h96 h106 h107 h108 h114 h122 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u88 := (R u24 Z1182 24)
  have u23 := (R u32 (R u24 (R u20 Z1187 20) 24) 32)
  have u22 := (R u32 (R u24 (R u20 Z1193 20) 24) 32)
  have u8 := (R u32 (R u24 (R u20 Z1199 20) 24) 32)
  have u56 := (R u32 (R u24 (R u20 Z1200 20) 24) 32)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u50 (R u42 Z2954 42) 50) 57)
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4013,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R u65 Z875 65) 85),Z2049,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z182,Z4161,Z182,Z182⟩,(R (R Z1311 u28 28) u58 58),Z2344,Z3508⟩,⟨Z513,Z1596,(R Z2487 u108 108),Z3760⟩,⟨Z672,(R Z1870 u108 108),Z2893,Z3918⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4052,(R u1 Z37 1),(R u1 Z37 1)⟩,Z980,(R u121 (R u107 Z2106 107) 121),(R u124 Z3295 124)⟩,⟨Z335,Z1373,Z2382,Z3570⟩,⟨(R u107 Z547 107),(R u101 (R u65 Z1698 65) 101),Z2626,Z3792⟩,⟨Z720,Z1905,(R (R u57 Z2929 57) u58 58),Z3940⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4092,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1065 85),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3327⟩,⟨(R u65 Z437 65),(R u21 Z1467 21),Z2417,Z3620⟩,⟨(R Z590 u28 28),Z1775,(R u37 (R u21 Z2716 21) 37),Z3868⟩,⟨Z772,Z1957,(R u124 (R (R Z3104 u108 108) u122 122) 124),Z3962⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4134,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1169 85),(R u101 Z2316 101),Z3427⟩,⟨(R u42 Z474 42),(R Z1525 u22 22),(R Z2458 u64 64),Z3690⟩,⟨Z622,(R Z1839 u52 52),Z2823,(R Z3896 u8 8)⟩,⟨Z808,(R u101 Z1998 101),(R (R Z3179 u58 58) u64 64),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4034,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u50 (R u20 Z899 20) 50),Z2053,Z3245⟩,⟨(R Z191 u84 84),Z1315,(R u42 Z2348 42),Z3515⟩,⟨Z520,(R Z1600 u96 96),(R u50 Z2560 50),Z3764⟩,⟨Z690,(R u37 Z1880 37),(R Z2910 u88 88),Z3923⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4059,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z985 u84 84),(R u42 Z2135 42),(R u124 Z3302 124)⟩,⟨(R Z400 u88 88),(R Z1390 u123 123),Z2391,Z3577⟩,⟨(R u107 Z554 107),(R u42 Z1723 42),(R Z2641 u123 123),Z3817⟩,⟨Z724,(R u37 Z1909 37),(R u121 Z2942 121),Z3945⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4096 u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1073 85),(R u42 Z2236 42),Z3334⟩,⟨(R u65 Z449 65),(R u85 Z1487 85),Z2424,Z3652⟩,⟨Z597,Z1797,(R u101 (R u85 Z2742 85) 101),Z3876⟩,⟨Z776,(R u37 Z1961 37),(R u57 Z3112 57),Z3968⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4139,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u57 Z1239 57),Z2325,Z3434⟩,⟨(R u42 Z479 42),Z1543,Z2463,Z3707⟩,⟨Z645,(R Z1844 u52 52),Z2838,(R Z3901 u8 8)⟩,⟨Z816,Z2011,(R (R Z3184 u58 58) u64 64),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z932 u84 84) u114 114),Z2057,(R Z3258 u123 123)⟩,⟨Z285,(R Z1339 u122 122),Z2369,Z3522⟩,⟨(R Z538 u43 43),(R Z1604 u96 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3780⟩,⟨Z701,(R u101 Z1890 101),(R u57 Z2921 57),Z3928⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4064,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u24 (R u20 Z1001 20) 24),(R (R u42 Z2142 42) u58 58),Z3317⟩,⟨(R Z404 u88 88),Z1423,(R Z2404 u43 43),Z3596⟩,⟨(R u107 Z558 107),(R u50 Z1728 50),(R Z2646 u123 123),Z3825⟩,⟨Z754,(R u37 Z1915 37),(R u57 Z3010 57),Z3952⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4102,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1109 85),(R u37 Z2278 37),Z3341⟩,⟨Z460,Z1500,Z2428,Z3658⟩,⟨(R Z613 u108 108),(R u107 Z1808 107),(R u50 Z2770 50),Z3880⟩,⟨(R u32 Z787 32),(R u37 Z1972 37),(R u121 Z3132 121),Z3975⟩⟩,⟨⟨⟨Z156,(R Z4150 u56 56),Z156,Z156⟩,(R u57 Z1251 57),Z2333,Z3446⟩,⟨Z491,(R Z1547 u96 96),Z2471,Z3713⟩,⟨Z656,Z1850,Z2842,(R Z3906 u8 8)⟩,⟨Z830,(R (R Z2035 u8 8) u56 56),(R Z3206 u122 122),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4046 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u20 Z945 20),Z2064,(R Z3263 u123 123)⟩,⟨(R (R (R Z323 u5 5) u8 8) u23 23),(R (R Z1363 u28 28) u31 31),(R Z2376 u106 106),Z3564⟩,⟨Z543,(R u37 (R u1 Z1672 1) 37),(R Z2617 u52 52),Z3786⟩,⟨Z710,(R u101 Z1896 101),(R u57 Z2925 57),Z3935⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4086,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),(R u107 Z2211 107),Z3321⟩,⟨(R u1 Z420 1),(R (R Z1441 u84 84) u96 96),(R u107 Z2413 107),Z3615⟩,⟨Z570,(R (R Z1762 u106 106) u114 114),(R u124 Z2690 124),Z3841⟩,⟨Z763,(R u101 Z1936 101),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),(R Z3957 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4109,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1128 u88 88),(R u101 Z2304 101),Z3388⟩,⟨Z470,(R u32 Z1512 32),Z2439,Z3665⟩,⟨(R Z617 u108 108),Z1818,Z2795,Z3884⟩,⟨(R u32 Z796 32),(R u101 Z1987 101),(R u121 Z3144 121),Z3980⟩⟩,⟨⟨⟨Z174,(R Z4155 u56 56),Z174,Z174⟩,(R u121 Z1277 121),(R u42 Z2340 42),Z3458⟩,⟨Z502,(R Z1552 u96 96),(R Z2483 u108 108),Z3752⟩,⟨(R Z668 u69 69),(R Z1865 u108 108),Z2856,(R Z3913 u8 8)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2045,Z3211,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4014,(R u1 Z11 1),(R u1 Z11 1)⟩,Z883,Z2050,(R (R Z3236 u31 31) u64 64)⟩,⟨⟨Z185,(R Z4163 u56 56),Z185,Z185⟩,(R (R Z1312 u28 28) u58 58),Z2345,Z3509⟩,⟨Z515,Z1597,Z2488,Z3761⟩,⟨Z675,(R u37 Z1875 37),(R Z2907 u88 88),Z3919⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4053,(R u1 Z38 1),(R u1 Z38 1)⟩,Z981,(R u42 Z2126 42),(R u124 Z3296 124)⟩,⟨Z336,Z1375,Z2385,Z3572⟩,⟨(R u107 Z548 107),(R u101 (R u65 Z1703 65) 101),Z2630,Z3810⟩,⟨Z721,(R u37 Z1906 37),(R u121 Z2939 121),Z3941⟩⟩,⟨⟨⟨Z87,Z4093,Z87,Z87⟩,(R u85 Z1066 85),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3328⟩,⟨(R u65 Z440 65),(R Z1470 u31 31),Z2418,Z3644⟩,⟨(R Z591 u28 28),(R Z1787 u43 43),(R u37 (R u21 Z2719 21) 37),Z3873⟩,⟨Z773,Z1958,Z3105,Z3964⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4135,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1170 85),(R u101 Z2317 101),Z3430⟩,⟨(R u42 Z475 42),Z1532,(R Z2459 u64 64),Z3691⟩,⟨(R Z639 u5 5),Z1840,(R (R Z2829 u23 23) u56 56),(R Z3897 u8 8)⟩,⟨Z810,(R u101 Z1999 101),(R (R Z3180 u58 58) u64 64),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4036,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u50 Z903 50),Z2054,Z3246⟩,⟨(R (R (R Z270 u5 5) u8 8) u22 22),(R Z1336 u122 122),Z2358,Z3517⟩,⟨Z524,(R Z1601 u96 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3775⟩,⟨Z694,(R u37 Z1882 37),(R Z2911 u88 88),Z3924⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4060,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u24 (R u20 Z990 20) 24),(R (R u42 Z2138 42) u58 58),Z3304⟩,⟨Z401,(R Z1391 u123 123),Z2392,Z3578⟩,⟨Z555,(R u50 Z1724 50),(R Z2642 u123 123),Z3820⟩,⟨(R Z747 u31 31),(R u37 Z1911 37),(R u121 Z2943 121),Z3947⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4099,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u42 Z2238 42),Z3335⟩,⟨(R u65 Z450 65),(R u85 Z1490 85),(R u107 Z2425 107),Z3653⟩,⟨Z599,(R u107 Z1799 107),(R u101 (R u85 Z2745 85) 101),Z3877⟩,⟨Z777,(R u37 Z1962 37),(R u57 Z3117 57),Z3969⟩⟩,⟨⟨⟨Z150,Z4140,Z150,Z150⟩,(R u57 Z1242 57),Z2329,Z3436⟩,⟨Z480,Z1544,Z2464,Z3708⟩,⟨Z647,Z1845,Z2839,(R Z3902 u8 8)⟩,⟨Z818,Z2016,Z3188,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4043,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z933 u84 84) u114 114),Z2058,(R Z3259 u123 123)⟩,⟨Z287,(R Z1340 u122 122),Z2370,Z3524⟩,⟨Z539,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2594,Z3782⟩,⟨Z702,(R u101 Z1891 101),(R u57 Z2922 57),Z3931⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4079,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),(R (R u42 Z2143 42) u58 58),Z3318⟩,⟨(R Z405 u88 88),(R u124 Z1424 124),(R Z2408 u43 43),Z3602⟩,⟨Z559,(R u50 (R u42 Z1729 42) 50),(R u124 Z2678 124),Z3830⟩,⟨Z756,(R u101 Z1932 101),(R u57 Z3012 57),Z3954⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4105,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1110 85),(R u37 Z2291 37),Z3372⟩,⟨(R u42 Z463 42),(R u32 Z1501 32),Z2432,Z3660⟩,⟨(R Z614 u108 108),(R u107 Z1809 107),(R (R Z2777 u22 22) u56 56),Z3881⟩,⟨(R u32 Z789 32),(R u37 Z1974 37),(R u121 Z3137 121),Z3976⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4152,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u121 Z1265 121),(R u42 Z2335 42),Z3447⟩,⟨Z496,(R Z1548 u96 96),Z2475,Z3715⟩,⟨Z657,Z1851,Z2849,(R Z3909 u8 8)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2042,(R Z3207 u122 122),Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4048,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u20 Z946 20),(R u57 (R u42 Z2070 42) 57),(R u124 Z3291 124)⟩,⟨Z331,(R (R Z1364 u28 28) u31 31),(R Z2377 u106 106),Z3566⟩,⟨Z544,(R u37 (R u1 Z1677 1) 37),(R Z2618 u52 52),Z3787⟩,⟨Z711,(R u101 Z1898 101),(R u57 Z2926 57),(R Z3936 u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4089,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1061 85),(R u107 Z2214 107),Z3322⟩,⟨(R u1 Z421 1),Z1447,(R u107 Z2414 107),Z3616⟩,⟨(R Z586 u28 28),(R (R Z1763 u106 106) u114 114),(R (R Z2696 u84 84) u114 114),Z3854⟩,⟨Z764,(R u101 Z1938 101),(R u124 (R (R Z3100 u122 122) u123 123) 124),Z3959⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4110 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),(R u101 Z2307 101),Z3403⟩,⟨Z471,(R u32 Z1513 32),Z2444,Z3668⟩,⟨Z618,Z1820,Z2799,Z3885⟩,⟨Z804,(R u101 Z1995 101),Z3155,Z3983⟩⟩,⟨⟨⟨Z176,Z4158,Z176,Z176⟩,Z1282,(R u42 Z2341 42),Z3460⟩,⟨(R Z507 u106 106),Z1591,(R Z2484 u108 108),Z3756⟩,⟨(R Z669 u69 69),(R Z1866 u108 108),Z2858,(R (R Z3914 u8 8) u56 56)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2046,(R Z3232 u64 64),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4015,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u20 Z897 20),Z2051,(R Z3237 u31 31)⟩,⟨⟨(R Z188 u84 84),(R Z4164 u56 56),(R Z188 u84 84),(R Z188 u84 84)⟩,(R Z1313 u58 58),(R u42 Z2346 42),Z3512⟩,⟨Z517,Z1598,(R u57 (R u50 Z2490 50) 57),Z3762⟩,⟨Z678,(R u37 Z1878 37),(R Z2908 u88 88),Z3920⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,Z982,(R u42 Z2128 42),Z3298⟩,⟨Z344,Z1378,Z2386,Z3574⟩,⟨Z550,(R u101 (R u65 Z1704 65) 101),Z2636,Z3813⟩,⟨Z722,(R u37 Z1907 37),(R u121 Z2940 121),Z3942⟩⟩,⟨⟨⟨Z88,Z4094,Z88,Z88⟩,(R u85 Z1068 85),(R (R u107 Z2222 107) u123 123),Z3331⟩,⟨(R u65 Z443 65),(R u85 Z1475 85),(R u107 Z2420 107),Z3645⟩,⟨Z592,(R Z1791 u43 43),(R u37 (R u21 Z2720 21) 37),Z3874⟩,⟨Z774,(R u37 Z1959 37),(R u57 Z3106 57),Z3965⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4136,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1171 85),(R u101 Z2320 101),Z3432⟩,⟨Z476,Z1533,(R Z2460 u64 64),Z3694⟩,⟨(R Z643 u5 5),(R Z1842 u52 52),(R (R Z2830 u23 23) u56 56),(R Z3898 u8 8)⟩,⟨Z812,(R u101 Z2000 101),(R (R Z3181 u58 58) u64 64),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4037,(R u65 Z22 65),(R u65 Z22 65)⟩,Z926,Z2055,Z3247⟩,⟨(R (R (R Z271 u5 5) u8 8) u22 22),(R Z1337 u122 122),Z2359,Z3519⟩,⟨Z529,(R Z1602 u96 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3776⟩,⟨Z697,(R u37 (R Z1888 u5 5) 37),(R u57 Z2919 57),Z3926⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4061 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u20 Z992 20),(R (R u42 Z2140 42) u58 58),(R u124 Z3307 124)⟩,⟨(R Z402 u88 88),(R Z1392 u123 123),Z2398,Z3579⟩,⟨(R u107 Z556 107),(R u50 (R u42 Z1726 42) 50),(R Z2644 u123 123),Z3823⟩,⟨(R Z749 u31 31),(R u37 Z1912 37),(R u121 Z2944 121),Z3948⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4100,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1107 85),Z2241,Z3337⟩,⟨Z455,(R u85 Z1493 85),(R u107 Z2426 107),Z3654⟩,⟨Z602,(R u107 Z1800 107),(R u101 (R u85 Z2746 85) 101),Z3878⟩,⟨(R u32 Z780 32),(R u37 Z1969 37),(R u57 Z3118 57),Z3972⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4148,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u57 Z1245 57),(R u42 Z2330 42),Z3437⟩,⟨Z486,Z1545,Z2465,Z3710⟩,⟨Z648,Z1847,Z2840,(R Z3904 u8 8)⟩,⟨Z821,Z2022,Z3204,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4044,(R u65 Z27 65),(R u65 Z27 65)⟩,Z936,Z2060,(R Z3260 u123 123)⟩,⟨Z288,Z1341,Z2371,Z3525⟩,⟨Z541,Z1659,(R Z2615 u52 52),Z3783⟩,⟨Z704,(R u101 Z1894 101),(R u57 Z2923 57),Z3933⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1057 21),(R u107 Z2207 107),Z3319⟩,⟨(R u1 Z408 1),(R u124 Z1430 124),(R u107 Z2409 107),Z3613⟩,⟨Z565,(R u50 (R u42 Z1732 42) 50),Z2679,Z3833⟩,⟨Z760,(R u101 Z1933 101),(R u57 Z3014 57),Z3955⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4107,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1111 85),(R u37 Z2296 37),Z3375⟩,⟨Z465,(R u32 Z1503 32),Z2435,Z3661⟩,⟨(R Z615 u108 108),(R u107 Z1811 107),Z2793,Z3882⟩,⟨Z790,(R u101 Z1985 101),(R u121 Z3138 121),(R Z3977 u56 56)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4153,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u121 Z1268 121),(R u42 Z2336 42),Z3454⟩,⟨Z497,(R Z1549 u96 96),Z2476,Z3733⟩,⟨(R Z665 u69 69),Z1854,Z2854,(R Z3911 u8 8)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2043,(R Z3209 u122 122),Z4004⟩⟩⟩,⟨⟨⟨⟨Z35,Z4049,Z35,Z35⟩,Z956,(R u57 (R u42 Z2074 42) 57),Z3292⟩,⟨Z333,(R Z1365 u28 28),(R Z2378 u106 106),Z3568⟩,⟨(R u107 Z545 107),(R u37 (R u1 Z1678 1) 37),(R Z2619 u52 52),Z3789⟩,⟨Z718,(R u101 Z1901 101),(R u57 Z2927 57),Z3938⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4090,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1062 85),(R (R (R u107 Z2217 107) u108 108) u123 123),Z3323⟩,⟨Z429,(R u21 Z1455 21),(R u107 Z2415 107),Z3618⟩,⟨(R Z588 u28 28),Z1765,Z2700,Z3861⟩,⟨Z770,(R u101 Z1939 101),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),Z3960⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4112,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1167 85),(R u101 Z2311 101),Z3408⟩,⟨(R u42 Z472 42),(R u32 Z1516 32),(R Z2456 u64 64),Z3670⟩,⟨Z619,Z1825,(R Z2802 u114 114),Z3886⟩,⟨Z805,(R u101 Z1996 101),Z3158,Z3984⟩⟩,⟨⟨⟨Z178,Z4159,Z178,Z178⟩,Z1288,(R u42 Z2342 42),Z3465⟩,⟨(R Z510 u106 106),Z1592,Z2485,Z3758⟩,⟨(R Z670 u69 69),(R Z1868 u108 108),Z2886,(R Z3916 u8 8)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2047,(R (R Z3233 u31 31) u64 64),(R Z4009 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4016,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u50 (R u20 Z898 20) 50),Z2052,Z3240⟩,⟨⟨(R Z190 u84 84),Z4167,(R Z190 u84 84),(R Z190 u84 84)⟩,(R (R Z1314 u28 28) u58 58),(R u42 Z2347 42),Z3514⟩,⟨Z518,Z1599,(R Z2537 u114 114),Z3763⟩,⟨Z684,(R u37 Z1879 37),(R Z2909 u88 88),Z3921⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4058,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z983 u84 84),(R u42 Z2130 42),(R u124 Z3301 124)⟩,⟨(R Z352 u69 69),(R Z1389 u123 123),Z2390,Z3575⟩,⟨(R u107 Z551 107),Z1712,Z2639,Z3816⟩,⟨Z723,(R u37 Z1908 37),(R u121 Z2941 121),Z3944⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4095 u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1069 85),(R u42 Z2234 42),Z3333⟩,⟨(R u65 Z446 65),(R u85 Z1481 85),(R u107 Z2421 107),Z3651⟩,⟨Z594,(R u107 Z1796 107),(R u101 (R u85 Z2736 85) 101),Z3875⟩,⟨Z775,(R u37 Z1960 37),(R u57 Z3111 57),Z3967⟩⟩,⟨⟨⟨Z141,(R Z4137 u56 56),Z141,Z141⟩,Z1235,(R u101 Z2322 101),Z3433⟩,⟨(R u42 Z478 42),Z1536,(R Z2461 u64 64),Z3696⟩,⟨(R Z644 u5 5),(R Z1843 u52 52),Z2837,(R Z3899 u8 8)⟩,⟨Z814,Z2009,(R Z3183 u58 58),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4038,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z931 u84 84) u114 114),Z2056,Z3257⟩,⟨Z284,(R Z1338 u122 122),Z2365,Z3521⟩,⟨(R Z534 u43 43),(R Z1603 u96 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3778⟩,⟨Z700,(R u101 Z1889 101),(R u57 Z2920 57),Z3927⟩⟩,⟨⟨⟨Z61,Z4063,Z61,Z61⟩,(R u24 (R u20 Z995 20) 24),(R (R u42 Z2141 42) u58 58),(R Z3314 u96 96)⟩,⟨(R Z403 u88 88),(R Z1393 u123 123),Z2402,Z3589⟩,⟨(R u107 Z557 107),(R u42 Z1727 42),(R Z2645 u123 123),Z3824⟩,⟨Z751,(R u37 Z1913 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3949⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4101,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1108 85),Z2276,Z3339⟩,⟨Z459,Z1496,(R u107 Z2427 107),Z3656⟩,⟨Z612,Z1801,Z2753,Z3879⟩,⟨(R u32 Z783 32),(R u37 Z1970 37),(R u57 Z3124 57),Z3974⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4149,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u57 Z1248 57),Z2332,Z3439⟩,⟨Z488,Z1546,Z2469,Z3712⟩,⟨Z654,Z1848,Z2841,(R Z3905 u8 8)⟩,⟨(R Z824 u96 96),(R (R Z2034 u8 8) u56 56),(R Z3205 u122 122),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4045,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u20 Z944 20),Z2061,(R Z3262 u123 123)⟩,⟨Z291,(R (R Z1362 u28 28) u31 31),Z2375,Z3563⟩,⟨(R u107 Z542 107),(R u37 (R u1 Z1666 1) 37),(R Z2616 u52 52),Z3784⟩,⟨Z706,(R u101 Z1895 101),(R u57 Z2924 57),Z3934⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4085,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u23 23),(R u107 Z2209 107),Z3320⟩,⟨(R u1 Z417 1),(R u124 Z1436 124),Z2411,Z3614⟩,⟨Z567,Z1751,(R u124 Z2681 124),Z3835⟩,⟨Z762,(R u101 Z1934 101),(R u124 Z3096 124),Z3956⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4108,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1112 85),Z2299,Z3380⟩,⟨(R u42 Z469 42),(R u32 Z1504 32),Z2437,Z3663⟩,⟨(R Z616 u108 108),Z1814,Z2794,Z3883⟩,⟨(R u32 Z793 32),(R u101 Z1986 101),(R u121 Z3143 121),Z3979⟩⟩,⟨⟨⟨Z172,(R Z4154 u56 56),Z172,Z172⟩,(R u121 Z1271 121),Z2339,Z3456⟩,⟨Z499,(R Z1550 u96 96),(R Z2482 u108 108),Z3735⟩,⟨(R Z666 u69 69),Z1856,Z2855,(R Z3912 u8 8)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2044,(R Z3210 u122 122),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4051,(R u1 Z36 1),(R u1 Z36 1)⟩,Z979,(R u121 (R u107 Z2102 107) 121),Z3293⟩,⟨Z334,(R (R Z1366 u28 28) u31 31),(R Z2380 u106 106),Z3569⟩,⟨Z546,(R u101 (R u65 Z1692 65) 101),Z2623,Z3791⟩,⟨Z719,(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z3939⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4091,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1064 85),(R (R (R u107 Z2219 107) u108 108) u123 123),Z3325⟩,⟨(R u65 Z434 65),(R u21 Z1456 21),Z2416,Z3619⟩,⟨(R Z589 u28 28),Z1771,(R u37 (R u21 Z2710 21) 37),Z3866⟩,⟨Z771,(R u101 Z1940 101),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),Z3961⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4113,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1168 85),(R u101 Z2313 101),Z3412⟩,⟨Z473,Z1519,Z2457,Z3689⟩,⟨Z621,Z1827,Z2806,(R Z3895 u8 8)⟩,⟨Z807,(R u101 Z1997 101),Z3178,Z3985⟩⟩,⟨⟨⟨Z180,Z4160,Z180,Z180⟩,(R (R Z1310 u28 28) u58 58),Z2343,Z3467⟩,⟨Z512,Z1595,(R Z2486 u108 108),Z3759⟩,⟨Z671,(R Z1869 u108 108),Z2891,(R Z3917 u8 8)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2048,(R (R Z3234 u31 31) u64 64),(R Z4010 u56 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
