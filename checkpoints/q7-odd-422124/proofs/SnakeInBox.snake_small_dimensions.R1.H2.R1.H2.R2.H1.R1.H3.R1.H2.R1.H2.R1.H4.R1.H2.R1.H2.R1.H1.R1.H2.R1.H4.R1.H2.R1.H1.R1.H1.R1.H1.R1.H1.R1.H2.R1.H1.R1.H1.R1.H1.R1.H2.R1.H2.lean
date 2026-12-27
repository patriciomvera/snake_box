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
private def s2732112 : Store4 := (node (node (node (node (node (lf 57349) (lf 14832771277) (lf 126455917625396) (lf 57349)) (node (lf 47830836387863) (lf 860263) (lf 138553498501216) (lf 47830836387863)) (node (lf 1351843) (lf 3457321) (lf 1351843) (lf 1351843)) (node (lf 106115288719513) (lf 10200834072) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 13221601413) (lf 188022327492678) (lf 138550679928886) (lf 13221601413)) (node (lf 118209782161559) (lf 16175145137) (lf 118209782161559) (lf 118209782161559)) (node (lf 1333122667527847972) (lf 3162431) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 106115557187741) (lf 10940022812) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 73733) (lf 68725987057755) (lf 15033172035) (lf 73733)) (node (lf 102815008792731) (lf 68727732019261) (lf 102815008792731) (lf 102815008792731)) (node (lf 1450159) (lf 3457381) (lf 1450159) (lf 1450159)) (node (lf 106115490054320) (lf 10604077086) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 1220629) (lf 1843297) (lf 1736811) (lf 1220629)) (node (lf 53328528744465) (lf 3326211) (lf 53328528744465) (lf 53328528744465)) (node (lf 1482805) (lf 3187075) (lf 1482805) (lf 1482805)) (node (lf 6912860231) (lf 15033720928) (lf 6912860231) (lf 6912860231)))) (node (node (node (lf 1106053) (lf 8707854109071898083468) (lf 138550545711156) (lf 1106053)) (node (lf 30238650327059) (lf 991337) (lf 16643981412) (lf 30238650327059)) (node (lf 3557072901) (lf 3244331) (lf 3557072901) (lf 3557072901)) (node (lf 136902151184537) (lf 10201096216) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 4765048839) (lf 118761685827734) (lf 117660629778496) (lf 4765048839)) (node (lf 118209782145159) (lf 811059) (lf 118209782145159) (lf 118209782145159)) (node (lf 385059) (lf 3490121) (lf 385059) (lf 385059)) (node (lf 106115557138589) (lf 117658213859356) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 204809) (lf 121510733455517) (lf 15436636262) (lf 204809)) (node (lf 8117414157133615939732) (lf 14020088513050138345532) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362477613) (lf 3539303) (lf 4362477613) (lf 4362477613)) (node (lf 1597507) (lf 12080021539) (lf 1597507) (lf 1597507))) (node (node (lf 10182728842672787832836) (lf 13134568226422340206660) (lf 123159664394326) (lf 10182728842672787832836)) (node (lf 123708011454623) (lf 3547567) (lf 123708011454623) (lf 123708011454623)) (node (lf 11363464594523139899412) (lf 83572547584016) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 127008023044231) (lf 1335403) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 1204359) (lf 6510223377) (lf 14228570166) (lf 1204359)) (node (lf 47830836371463) (lf 1941613) (lf 136354877866086) (lf 47830836371463)) (node (lf 1368103) (lf 3375413) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 123155503644696) (lf 1548349) (lf 1548349))) (node (node (lf 13355786375) (lf 123709622509721) (lf 12885778496) (lf 13355786375)) (node (lf 1261021641035644936) (lf 2040021) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3288703013) (lf 3359063) (lf 3288703013) (lf 3288703013)) (node (lf 139101174472861) (lf 10940039198) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 87420906365063) (lf 139103053652125) (lf 16643981379) (lf 87420906365063)) (node (lf 720663361889681550) (lf 8389402689) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 106114751783057) (lf 3482023) (lf 106114751783057) (lf 106114751783057)) (node (lf 1614019) (lf 12885426211) (lf 1614019) (lf 1614019))) (node (node (lf 117108257235077) (lf 1612345848116297798) (lf 16107880534) (lf 117108257235077)) (node (lf 123708011454621) (lf 3375385) (lf 123708011454621) (lf 123708011454621)) (node (lf 1396149973036711958) (lf 13087408144) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1477237857080344584) (lf 16912449571) (lf 1477237857080344584) (lf 1477237857080344584)))) (node (node (node (lf 1597587) (lf 6107619411) (lf 126456051843126) (lf 1597587)) (node (lf 118207768879251) (lf 139104396091597) (lf 16912449643) (lf 118207768879251)) (node (lf 6912663591) (lf 3359031) (lf 6912663591) (lf 6912663591)) (node (lf 33538661785629) (lf 136349643374616) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 1122313) (lf 136903762026649) (lf 1736771) (lf 1122313)) (node (lf 7969822186296669536392) (lf 1745077) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1433647) (lf 3490145) (lf 1433647) (lf 1433647)) (node (lf 34638307647519) (lf 14228373534) (lf 34638307647519) (lf 34638307647519))) (node (node (lf 1543675923) (lf 1843359) (lf 14363033686) (lf 1543675923)) (node (lf 35736342749209) (lf 3227907) (lf 35736342749209) (lf 35736342749209)) (node (lf 132504104607889) (lf 3408249) (lf 132504104607889) (lf 132504104607889)) (node (lf 6778560517) (lf 1736867) (lf 6778560517) (lf 6778560517))) (node (node (lf 30238247673875) (lf 7047274597) (lf 126458870415456) (lf 30238247673875)) (node (lf 123708011454609) (lf 3522841) (lf 123708011454609) (lf 123708011454609)) (node (lf 101167352037526) (lf 126453501706256) (lf 101167352037526) (lf 101167352037526)) (node (lf 14631403714) (lf 14228553780) (lf 14631403714) (lf 14631403714))))) (node (node (node (node (lf 286725) (lf 14832738501) (lf 12080472116) (lf 286725)) (node (lf 30238247673863) (lf 8121032805) (lf 15435874404) (lf 30238247673863)) (node (lf 1368227) (lf 3506473) (lf 1368227) (lf 1368227)) (node (lf 136902151184567) (lf 10939990040) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 1105927) (lf 188022327492630) (lf 12885450816) (lf 1105927)) (node (lf 100615985488019) (lf 1085497268139327664) (lf 100615985488019) (lf 100615985488019)) (node (lf 1333122666856742920) (lf 3375433) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 139101174472891) (lf 105563585773596) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 1677860873) (lf 68725987057741) (lf 15033983072) (lf 1677860873)) (node (lf 981871590655615122) (lf 8389501021) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11745419407) (lf 3506533) (lf 11745419407) (lf 11745419407)) (node (lf 106115490054304) (lf 16107421726) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 29138736029715) (lf 1585320401323032608) (lf 1966292) (lf 29138736029715)) (node (lf 106113677910173) (lf 3350935) (lf 106113677910173) (lf 106113677910173)) (node (lf 1387141674136125476) (lf 3391869) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 6912925767) (lf 819235) (lf 6912925767) (lf 6912925767)))) (node (node (node (lf 1204357) (lf 1712209) (lf 105565330604086) (lf 1204357)) (node (lf 47830836371475) (lf 16644907238) (lf 16912449636) (lf 47830836371475)) (node (lf 6778429477) (lf 3309867) (lf 6778429477) (lf 6778429477)) (node (lf 1531963) (lf 13087473688) (lf 1531963) (lf 1531963))) (node (node (lf 9597689991) (lf 123709622509781) (lf 123158187999296) (lf 9597689991)) (node (lf 7895918115861830975622) (lf 679987) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 483363) (lf 3244363) (lf 483363) (lf 483363)) (node (lf 139101174472885) (lf 123155772080156) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 83572078723204) (lf 123709890928845) (lf 1597547) (lf 83572078723204)) (node (lf 8117414157133615939724) (lf 139104060407996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 3288702993) (lf 3178861) (lf 3288702993) (lf 3288702993)) (node (lf 565315) (lf 12080930868) (lf 565315) (lf 565315))) (node (node (lf 117108257235091) (lf 13134568226422340206628) (lf 14362116182) (lf 117108257235091)) (node (lf 106113677893785) (lf 3383707) (lf 106113677893785) (lf 106113677893785)) (node (lf 1387141674136010772) (lf 10939924496) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 126457193447558) (lf 1966243) (lf 126457193447558) (lf 126457193447558)))) (node (node (node (lf 1335431) (lf 132506252353741) (lf 117659958689846) (lf 1335431)) (node (lf 47832447049751) (lf 68726792429645) (lf 138553901154406) (lf 47832447049751)) (node (lf 3691372583) (lf 3391797) (lf 3691372583) (lf 3691372583)) (node (lf 68723570860085) (lf 126454038577176) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 11208351879) (lf 136903762043033) (lf 16107700288) (lf 11208351879)) (node (lf 1261025489527685128) (lf 2039989) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 4094042157) (lf 3473751) (lf 4094042157) (lf 4094042157)) (node (lf 139100905906333) (lf 98966650126366) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 95667176464518) (lf 15101288663) (lf 16644595832) (lf 95667176464518)) (node (lf 1318945) (lf 8120967233) (lf 1318945) (lf 1318945)) (node (lf 132504104607919) (lf 3391859) (lf 132504104607919) (lf 132504104607919)) (node (lf 1630403) (lf 12886237248) (lf 1630403) (lf 1630403))) (node (node (lf 117108525670533) (lf 1612345848116297766) (lf 136353804124246) (lf 117108525670533)) (node (lf 106113677861009) (lf 3408153) (lf 106113677861009) (lf 106113677861009)) (node (lf 1396146124410372118) (lf 14228258832) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1477237857751449608) (lf 16912769148) (lf 1477237857751449608) (lf 1477237857751449608)))) (node (node (node (lf 873787397950718084) (lf 5839151123) (lf 12214689846) (lf 873787397950718084)) (node (lf 118208171548823) (lf 1974503) (lf 16644964472) (lf 118208171548823)) (node (lf 6912532487) (lf 3473719) (lf 6912532487) (lf 6912532487)) (node (lf 68723570810925) (lf 138548666662936) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 1677795335) (lf 1117015867454570648) (lf 1736899) (lf 1677795335)) (node (lf 7969822190145161576584) (lf 2039929) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3288719399) (lf 3514795) (lf 3288719399) (lf 3288719399)) (node (lf 11732417495893935505438) (lf 117658348077086) (lf 11732417495893935505438) (lf 11732417495893935505438))) (node (node (lf 10134659219) (lf 1794263) (lf 15034122336) (lf 10134659219)) (node (lf 53328528793625) (lf 3252619) (lf 53328528793625) (lf 53328528793625)) (node (lf 3691421747) (lf 3473785) (lf 3691421747) (lf 3691421747)) (node (lf 117111747289221) (lf 14362001443) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 47830433718291) (lf 7047274597) (lf 15033262176) (lf 47830433718291)) (node (lf 303139) (lf 3227943) (lf 303139) (lf 303139)) (node (lf 101167352037526) (lf 136349106503696) (lf 101167352037526) (lf 101167352037526)) (node (lf 1679437) (lf 117659824472116) (lf 1679437) (lf 1679437))))) (node (node (node (node (lf 286739) (lf 13758931085) (lf 16107601972) (lf 286739)) (node (lf 47830433718279) (lf 8121032805) (lf 876644) (lf 47830433718279)) (node (lf 3557138469) (lf 3522857) (lf 3557138469) (lf 3557138469)) (node (lf 136901614297241) (lf 98966247473176) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 2617434119) (lf 1540278906820018198) (lf 13087801408) (lf 2617434119)) (node (lf 100615985488007) (lf 1007715) (lf 100615985488007) (lf 100615985488007)) (node (lf 1333122667527847944) (lf 3408201) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 139100906021021) (lf 13087506460) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 1677860873) (lf 68725987057693) (lf 819267) (lf 1677860873)) (node (lf 981886983952621714) (lf 8389500989) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1450033) (lf 3359079) (lf 1450033) (lf 1450033)) (node (lf 106115489988768) (lf 136350046027806) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 29139004497941) (lf 1013430876934635680) (lf 16644735096) (lf 29139004497941)) (node (lf 106113677910169) (lf 3482023) (lf 106113677910169) (lf 106113677910169)) (node (lf 1387141674136125460) (lf 3416479) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 5839052807) (lf 1335396) (lf 5839052807) (lf 5839052807)))) (node (node (node (lf 1335429) (lf 6510223439) (lf 12214362166) (lf 1335429)) (node (lf 47832446984211) (lf 893035) (lf 15435915366) (lf 47832446984211)) (node (lf 6778298373) (lf 3326251) (lf 6778298373) (lf 6778298373)) (node (lf 4228358203) (lf 14228324376) (lf 4228358203) (lf 4228358203))) (node (node (lf 10134560903) (lf 136903762043093) (lf 12885721152) (lf 10134560903)) (node (lf 1253401) (lf 1666398938913718322) (lf 1253401) (lf 1253401)) (node (lf 10994736881380318609442) (lf 3293515) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 106115557073053) (lf 126454307012636) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 86321394720901) (lf 123709890928797) (lf 1966147) (lf 86321394720901)) (node (lf 8117414157133615890572) (lf 8389599329) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4362477585) (lf 3342701) (lf 4362477585) (lf 4362477585)) (node (lf 581699) (lf 12214255651) (lf 581699) (lf 581699))) (node (node (lf 117108525670547) (lf 13134550210374361710628) (lf 126458199326806) (lf 117108525670547)) (node (lf 123705863938201) (lf 3178773) (lf 123705863938201) (lf 123705863938201)) (node (lf 1499191) (lf 98965710602256) (lf 1499191) (lf 1499191)) (node (lf 4765294601) (lf 16643981347) (lf 4765294601) (lf 4765294601)))) (node (node (node (lf 1597575) (lf 132505178579089) (lf 123157516910646) (lf 1597575)) (node (lf 84023517438318590189256710) (lf 68726792429613) (lf 1966187) (lf 84023517438318590189256710)) (node (lf 6912598055) (lf 3506485) (lf 6912598055) (lf 6912598055)) (node (lf 35738221977629) (lf 10201423896) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 11208417415) (lf 136904298930389) (lf 136352327729216) (lf 11208417415)) (node (lf 1261025489527668744) (lf 2072789) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 7315267629) (lf 3490135) (lf 7315267629) (lf 7315267629)) (node (lf 35738356211743) (lf 105563719991326) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 7674638256168252850316) (lf 1843419) (lf 16912449603) (lf 7674638256168252850316)) (node (lf 18144022470681) (lf 3162371) (lf 18144022470681) (lf 18144022470681)) (node (lf 106114751766673) (lf 3252619) (lf 106114751766673) (lf 106114751766673)) (node (lf 1613893) (lf 1335363) (lf 1613893) (lf 1613893))) (node (node (lf 1237015) (lf 13208337187768711561254) (lf 138552827412566) (lf 1237015)) (node (lf 123705863905425) (lf 3473689) (lf 123705863905425) (lf 123705863905425)) (node (lf 12349530278) (lf 117657408552976) (lf 12349530278) (lf 12349530278)) (node (lf 12175328519692063703106) (lf 105565196386356) (lf 12175328519692063703106) (lf 12175328519692063703106)))) (node (node (node (lf 1409359877) (lf 990910679573102740) (lf 16107618358) (lf 1409359877)) (node (lf 100615582834823) (lf 16175128751) (lf 16913399932) (lf 100615582834823)) (node (lf 88859811120685952352403462) (lf 3506487) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 68723570810909) (lf 86871887822876) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 73735) (lf 1794203) (lf 14362001475) (lf 73735)) (node (lf 7969822190145161560200) (lf 25233924200) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228259887) (lf 3375461) (lf 4228259887) (lf 4228259887)) (node (lf 1581121) (lf 123155906297886) (lf 1581121) (lf 1581121))) (node (node (lf 10403111059) (lf 1794207) (lf 1736804) (lf 10403111059)) (node (lf 18143888220177) (lf 3260675) (lf 18143888220177) (lf 18143888220177)) (node (lf 3959857203) (lf 3506553) (lf 3959857203) (lf 3959857203)) (node (lf 112163408068740) (lf 14362632278) (lf 112163408068740) (lf 112163408068740))) (node (node (lf 17044108140551) (lf 8121032807) (lf 16107962464) (lf 17044108140551)) (node (lf 319523) (lf 3375401) (lf 319523) (lf 319523)) (node (lf 12282282134) (lf 138548129792016) (lf 12282282134) (lf 12282282134)) (node (lf 7315497029) (lf 123157382692916) (lf 7315497029) (lf 7315497029))))) (node (node (node (node (lf 9518817198302440767492) (lf 14832738445) (lf 136351522422836) (lf 9518817198302440767492)) (node (lf 47832447000599) (lf 860261) (lf 1966180) (lf 47832447000599)) (node (lf 6778363941) (lf 3162411) (lf 6778363941) (lf 6778363941)) (node (lf 106115288703129) (lf 105563317338136) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 4764917767) (lf 188022327394326) (lf 14228652096) (lf 4764917767)) (node (lf 118209782210711) (lf 811091) (lf 118209782210711) (lf 118209782210711)) (node (lf 1333122667527831560) (lf 3457353) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 106115557138605) (lf 14228357148) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 139273) (lf 123709890978005) (lf 1597540) (lf 139273)) (node (lf 8117288054694580748428) (lf 8389369917) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 3288719377) (lf 3457383) (lf 3288719377) (lf 3288719377)) (node (lf 106115221553312) (lf 138549069316126) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 29138736029701) (lf 6913040483) (lf 16913170556) (lf 29138736029701)) (node (lf 106113677910161) (lf 3514795) (lf 106113677910161) (lf 106113677910161)) (node (lf 1387137825643986964) (lf 3383707) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6912794631) (lf 15436374118) (lf 6912794631) (lf 6912794631)))) (node (node (node (lf 1597573) (lf 6510223437) (lf 13087719478) (lf 1597573)) (node (lf 30238650327047) (lf 876643) (lf 16108011622) (lf 30238650327047)) (node (lf 98967120789636) (lf 3178801) (lf 98967120789636) (lf 98967120789636)) (node (lf 12617998490) (lf 117657945423896) (lf 12617998490) (lf 12617998490))) (node (node (lf 11208302727) (lf 119311441764505) (lf 126456722931776) (lf 11208302727)) (node (lf 1261025489527685140) (lf 2072825) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 102266259734690) (lf 3342667) (lf 102266259734690) (lf 102266259734690)) (node (lf 139101174472877) (lf 136349911810076) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 112710479126669) (lf 121510330736797) (lf 1966275) (lf 112710479126669)) (node (lf 1302559) (lf 8389599297) (lf 1302559) (lf 1302559)) (node (lf 11215908654132681342992) (lf 3285391) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 680003) (lf 12215148598) (lf 680003) (lf 680003))) (node (node (lf 117108525703317) (lf 1892455) (lf 14362173526) (lf 117108525703317)) (node (lf 106113677893777) (lf 3277079) (lf 106113677893777) (lf 106113677893777)) (node (lf 1396149973036711974) (lf 9664225296) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1477237857751449668) (lf 16644333688) (lf 1477237857751449668) (lf 1477237857751449668)))) (node (node (node (lf 1335443) (lf 132506252353681) (lf 12214632502) (lf 1335443)) (node (lf 100615582834835) (lf 13429788191944845393964) (lf 16643981419) (lf 100615582834835)) (node (lf 3691307015) (lf 3522869) (lf 3691307015) (lf 3691307015)) (node (lf 68723839311925) (lf 16107372568) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 13356032135) (lf 123709622493337) (lf 138551351017536) (lf 13356032135)) (node (lf 7969822190145161576596) (lf 2072757) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8707709976289488437388) (lf 3318163) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 34638576148511) (lf 13087522846) (lf 34638576148511) (lf 34638576148511))) (node (node (lf 7674638256168252833928) (lf 1843415) (lf 16913031292) (lf 7674638256168252833928)) (node (lf 18144022437905) (lf 3187075) (lf 18144022437905) (lf 18144022437905)) (node (lf 132504104607917) (lf 3375481) (lf 132504104607917) (lf 132504104607917)) (node (lf 6778626117) (lf 1736739) (lf 6778626117) (lf 6778626117))) (node (node (lf 17044108140563) (lf 66527500755045) (lf 15033204832) (lf 17044108140563)) (node (lf 123708011454617) (lf 3490073) (lf 123708011454617) (lf 123708011454617)) (node (lf 12349530262) (lf 123154966773776) (lf 12349530262) (lf 12349530262)) (node (lf 1794253) (lf 13087703092) (lf 1794253) (lf 1794253)))) (node (node (node (lf 2483200005) (lf 1761367) (lf 136351656640566) (lf 2483200005)) (node (lf 118207768879239) (lf 1974447) (lf 138555109113976) (lf 118207768879239)) (node (lf 1035923583015338118) (lf 3522871) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 106115557187765) (lf 10469269532) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 1677795333) (lf 1810525) (lf 14362894422) (lf 1677795333)) (node (lf 87421711769747) (lf 136904768684216) (lf 87421711769747) (lf 87421711769747)) (node (lf 11879702695) (lf 3391845) (lf 11879702695) (lf 11879702695)) (node (lf 4362592317) (lf 126454441230366) (lf 4362592317) (lf 4362592317))) (node (node (lf 84672462880915) (lf 1761439) (lf 15436775526) (lf 84672462880915)) (node (lf 53328528777241) (lf 3293443) (lf 53328528777241) (lf 53328528777241)) (node (lf 3557187603) (lf 3539321) (lf 3557187603) (lf 3557187603)) (node (lf 5839118407) (lf 15033172003) (lf 5839118407) (lf 5839118407))) (node (node (lf 30238650343447) (lf 8121032807) (lf 136354475212896) (lf 30238650343447)) (node (lf 417827) (lf 3408169) (lf 417827) (lf 417827)) (node (lf 106115288719541) (lf 86871619387416) (lf 106115288719541) (lf 106115288719541)) (node (lf 14027432133) (lf 12080414772) (lf 14027432133) (lf 14027432133))))))
set_option maxRecDepth 65536 in
private def p2732112 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfa250c1e30441 0xcc4113433f86ca 0x2cc175c2f105d6 0xcc61b383308947) (w 0x129613a82a902e5 0xb941738347063a 0x4641138333066a 0xc62172c1e30502)) (q (w 0xd941b142e786ce 0xd8e15582228633 0x129e049815b02e1 0x2ea254c06502c9) (w 0x99c13844ab81ca 0xd1c1a88332895b 0xce619d8338895f 0x59a205c1770815))) (q (q (w 0xad423244b182b6 0xfe225ac2af0967 0xcb225bc2b7056a 0x4b40fa830b066e) (w 0x39607281c6865b 0xc3609682e30619 0x12e6189836506b1 0xc4a25dc2a904d9)) (q (w 0x114c00d44bd86ca 0xa64165445387de 0x3dc214425184a2 0xd9c1a244bf88d2) (w 0xc2e185812c8983 0xec61d883b70035 0x5e60818179079d 0xb621b4c04706d1)))) (q (q (q (w 0xede003830906aa 0x5ba261c15b02c5 0x6cc09744c582b6 0x42c13641a5834a) (w 0xb8617182e08367 0xb8e18e833b0669 0x5ca18ec10b0241 0x20425142e385c6)) (q (w 0xca619d8328866b 0x1a17cc2e905f1 0x70216cc2db05b2 0x4fc0e242db827e) (w 0xc161748304898f 0x32a18fc2e9063d 0xba418b40cb8182 0xc5e1db812c85d3))) (q (q (w 0x7d2184c3090259 0x67c097432b8656 0xc4c1b282f2833f 0xc921dbc0b50627) (w 0xd441934325867e 0xb5c16a8006864f 0xb5e1a8830085ab 0xb8c112430185ea)) (q (w 0xcd606d833485c7 0x5ca264c31302cd 0x12405944cb82b6 0x133e03380b4899b) (w 0x134608582870245 0x2fc02f44d38092 0xd9c17e405f80da 0x2fe0da84c480db))))) (q (q (q (q (w 0x67a029c14300a5 0x75410e4143834e 0x59c154826a833f 0xac415983f8834f) (w 0x5c00980aa86cf 0x135615883f88157 0x6b60d081ad025d 0x9d2205c0750815)) (q (w 0x2840bb44d7854e 0x54c0d681c289b3 0xcec1a144db838e 0xd1e1a883468687) (w 0xd120bcc0a102f1 0x27408f406d80da 0x5d40bb8103027e 0xd061a88340868b))) (q (q (w 0xd46113833106ad 0x32226ec0c1031d 0x8dc23240c98182 0xb86170800689bf) (w 0xf0a270c1530285 0x9ca271c41d0126 0x99c13a44e584ce 0xd0c17b44e783c6)) (q (w 0x13a601a81748687 0x4ba0bcc16d02f1 0x5040d1c1af0346 0x6be14482bc8283) (w 0x70a275c2cf0939 0x14a270c1c709c2 0x74c0f540338066 0x7760e881dc80a7)))) (q (q (q (w 0x43a08fc103023d 0x5fc0bb41018202 0x7ae1468296821f 0x139a08ec0fd0239) (w 0x21c205429784f2 0xb7e16f80068817 0x4b2003c2dd000d 0xcbc0fa412d860e)) (q (w 0xd941a982ac83eb 0xb7619d82f6855b 0x4b217bc3610641 0xd5417d412d86c2) (w 0x1e1a7800685f7 0x6a16fc33705bd 0x112c00d41d183a2 0x7260e4801a860f))) (q (q (w 0x6a0e9c1d30035 0x10ec00d4321888e 0xcde212801a865f 0x6a19dc4570035) (w 0x10fc00d434f889e 0xd56207801a86a7 0x6a1b0c4490035 0x110c00d43658716)) (q (w 0xfde1fb801a8717 0x6a1b8c3710035 0x640fc401b874a 0x3e00781f88033) (w 0xc1a00ac01503f1 0xf540e441f987d2 0xc1e1f283208393 0xcda190c3d9065d)))))) (q (q (q (q (q (w 0xfcc19d432f87a6 0xcee1f5834e866f 0xd521a7c3dd06a5 0xf9c1b04353879e) (w 0xd861c1836486ab 0xfda1b2c3e10715 0xdac1b8438b8796 0x6e1d0801a86d7)) (q (w 0x58a0d3c10b034d 0xc5a1b8c10b0976 0x594084815f02ba 0xcfc1b843a182d6) (w 0x642294371897a 0x10021d2c00f002a 0x79416c43d383c6 0xfae11182270436))) (q (q (w 0x71a1fbc2830915 0xc5a0a0c1c30282 0x4ba08ac1150236 0xb620aac15502a2) (w 0x464272407980f2 0x103e16b835a8803 0xcba212c25b0749 0x10ee00780150032)) (q (w 0x77203cc08300f1 0x712010c2050042 0x4b4187408381c6 0x4d40f5412d829e) (w 0x7ae147826a829f 0x48a102c13d02dd 0x712187c0fd01f6 0x12418740e781ce)))) (q (q (q (w 0x9e0138274861f 0xd6a21fc13b09c9 0x99c15e826b0682 0xd7c17c84cc8683) (w 0x110e03f835b857a 0xd7a012c025004d 0xaf4059802785f2 0x112612f83c6888f)) (q (w 0xa340a7830d0699 0xb741ae82bc861b 0x112e15c846685bb 0x7aa227c04903e5) (w 0x8340f941eb851a 0xa2e14582a2841b 0x49a00fc01f0245 0xadc22542a38092))) (q (q (w 0x2d4180812688af 0x12ee194835c8603 0x10da22bc2cd08ad 0x9a2273c2d3059a) (w 0x712147c28d051e 0xd3a276c15901de 0x13be00c800f002a 0xb22278c2b908c9)) (q (w 0x4c4099826b054a 0x4c618c833f026a 0x39a152c45709e1 0x9ec20040e782b2) (w 0xc661a180b48593 0xd22152c2b30549 0xb442334343863e 0x115e12f83b88803))))) (q (q (q (q (w 0x4ba278c2b1084d 0x118a279c15702a6 0x5419d44f58562 0xa4c13444f78032) (w 0x72c0f741d783ae 0xc402941ef839a 0xa4e0ef832a84d3 0x128227cc0a10451)) (q (w 0x78c11344d789ae 0x13f601a811e89f7 0xfac03d808505c1 0x47a03dc32b03ea) (w 0xc8c0f94085827e 0x3f407f816e827f 0xc8e043822482df 0x10e2195c2e706ad))) (q (q (w 0x8dc21c44ff856a 0x140e1ab82bc8a03 0x7220f8c28903e1 0x7c2282c019001e) (w 0xaf20e5c1cb039a 0x10e20f8c33f06b2 0x142622885078562 0x115201ac0350451)) (q (w 0x10e415a850b859a 0xaf425d81ca8a1b 0xd5c0d744bb8512 0x8ac21e83230662) (w 0x10340e781cd0872 0xc8c28083888647 0xdbc07a82648647 0x124023820b0712)))) (q (q (q (w 0xaf20e5c1cb03de 0xca40e541ef850a 0x111414182bd06ba 0x5428241cb8646) (w 0x72c21c82470496 0x65c0b141cb8a12 0x15e02780568647 0x11440e5850b0881)) (q (w 0x68a0e5c4ff0a0e 0xa6c1a241a3853e 0x60422681cb038e 0x1152194c1cb01ee) (w 0x1434284434589fe 0xb3c194842286bb 0x141c228835d0882 0xc427c4329868a))) (q (q (w 0xd1607b81c28063 0xc821aec2fb0239 0xdbe00a800f0032 0x21c0b8c36302e1) (w 0x13da206c33105ce 0x3fc1914445801e 0xb74057432381f6 0xa5c257822685bb)) (q (w 0x78c19a444d83c6 0xac41eb43358092 0xd7c182830e895f 0x13de15c83d6861f) (w 0xf8a013c0270169 0xc3c15e43e3850a 0xe0425783ed07c6 0xf441a283de861f))))))) (q (q (q (q (q (q (w 0x5ca1c0c2cf059a 0x3f4195c2bd0656 0x6741cf40fd81fe 0x3fc030806f02d2) (w 0x5a627b83c901f6 0x5ba1f1c28901f9 0xf7a0b7c31f0376 0x2dc11b81bb859a)) (q (w 0xac41f683e300ea 0x5ba1efc3d101d6 0xaf407e835f0126 0xf7c0c483ed0512) (w 0x3f61e8812b0252 0x4a61e881810701 0x4a4095c2b107d9 0xbb417b80fd079a))) (q (q (w 0x6440ce839f00d2 0x5a4191816702c6 0x3ec0028003015a 0x13dc1e484bd07ae) (w 0x6ba001c30f01fe 0xf5c095800306b2 0xfc415a83d68007 0x67a001c003000b)) (q (w 0x6c4128406980c2 0x334010821c81f7 0xc12b83da8043 0x12bc1f680050376) (w 0x1619483888007 0x138207ec2770681 0xa1424140ff82fe 0x99c0d9412984fe)))) (q (q (q (w 0x5a602483688257 0x5be13b81f10255 0x63402c8025062d 0x4840b38163027a) (w 0xc1417484c502e6 0xc08c815b063e 0x4840998162804b 0x56c18282e9004a)) (q (w 0x740b340258232 0x72c0ad82e9004a 0xec091402582da 0x78c138403b8236) (w 0x2c208dc26700b3 0x78c112418d810e 0xa5c1a18172833f 0x6ce166849c8363))) (q (q (w 0x2ca0ddc0810445 0xe820f8c08101b2 0xc08a42258006 0x9c600182d4822b) (w 0xb82003c003000d 0xc16c42d58006 0xb7e00182de85b3 0xc22170c0030615)) (q (w 0xc1f542ed8006 0xc26001832c85ef 0xc32096c0030259 0xc03c430b8006) (w 0xe001807a80f3 0x1ee1cc822f08e5 0x1ec1168239071d 0x8b616f82e080f7))))) (q (q (q (q (w 0x7d211cc10b08d5 0xaa413941f585aa 0xd5c18f84c102e6 0x42c0b3427386be) (w 0xc3603283a68553 0x49a187c18102ed 0x103c09243178216 0x16c05e4323857a)) (q (w 0x464262405b8176 0xca606b80b2817b 0xcb60ba84fd02ed 0xab21a0c0f904c9) (w 0x1ac05c421b8436 0x57c08a406b8132 0x78c26b409982ba 0xd601b8034855b))) (q (q (w 0xde19884c10559 0xab618e806d09c9 0x67a18ec4c10591 0x1bc05b419f8662) (w 0xda60858162816f 0x58a0fac06303e9 0x524093438182ba 0x28c02f4107820e)) (q (w 0xbb408b82d880bf 0x52602381f28147 0x48a1c4c18102f5 0x960858267004a) (w 0x47205bc0eb016d 0x47609181270276 0xef21cfc043024d 0xbb21d0c0e301e2)))) (q (q (q (w 0xadc1cd435d86ba 0x7400f42b7870a 0x52c0a382ec803b 0x51e0c98380803f) (w 0x5aa0a5c10302e9 0x5d20ccc1050332 0x27419b43818302 0xd160c383448793)) (q (w 0xf3607580f70755 0xd4a1c5c00f0715 0x6419b43818702 0xeac074839c87a3) (w 0x541c5439d8742 0x40c1c0438b8032 0xe0600b800d0026 0xf421d0c26704d5))) (q (q (w 0x5021e8c00f002a 0x35416e43d78702 0x3b41d143db8102 0x43c20543a381ee) (w 0x1d4087838700ea 0xf261e4842087bf 0xdea1f1c21704c9 0xc9c0f943eb81c2)) (q (w 0xfc612a83a487db 0x992205c29f0359 0xc7419e440f8426 0x9ae133810b04d6) (w 0xb6e0ba82db0659 0x2c20ccc1990449 0x42c24442258626 0xc4e189816a865b)))))) (q (q (q (q (q (w 0x692142c2850859 0x9ec1d041a5853e 0x41608281628743 0x492062c23d0189) (w 0x9ec095403d807a 0x1ae117806a824b 0x6ea095c1350615 0x5b41eb41358432)) (q (w 0x8f613d82ac8377 0x9aa156c06507b5 0x9e408d426b84f6 0x6ee0c081ba8237) (w 0xda0c6c0490319 0xd0c13a430b8222 0xd0e084816684eb 0xf5e1f2827707cd))) (q (q (w 0xffa1edc2550889 0xbac05743ff850e 0x120e02480b085d7 0x472184c2190611) (w 0x1cc066411d8212 0xfb417a40cd809a 0x12be0a6812687db 0x7360e681cf0441)) (q (w 0xbda0d2c1a504a1 0x5aa048c2d90122 0xda2034c37100d2 0xd1c16441cf82b6) (w 0x46419542218636 0x3f2128c15b04fe 0xd8c0b2431b8216 0xbcc17884bd0662)))) (q (q (q (w 0x46401b40af815e 0x24c1a882bc806f 0xc7c198817082cb 0x5c615e835f06ae) (w 0xdea139c2730579 0x21c1bf432b808a 0x1d422643478126 0x5de0ba81770222)) (q (w 0xda21b8c3ed0169 0xc7c17480bd037e 0x1b426841bf82b6 0xc4c05a406d852e) (w 0x5cc15382748627 0x21c172427585c6 0xb9602481f085c7 0x9b21bfc119052d))) (q (q (w 0xa1c086c10d03b2 0x1284153805884db 0x8dc07b826480b3 0x103417881f087db) (w 0x6fc1a4837e83e3 0x636264818c837f 0x130408d829b08bd 0x118c15a81af06ae)) (q (w 0xad422e84b5056a 0xd460438350881b 0x9618281190049 0x12ba0f5c10b03d6) (w 0x6040e3444d808e 0x46413940f381e6 0xbdc045809084e7 0xfe01f84ce8117))))) (q (q (q (q (w 0xb72048c0650331 0xa6c24a419980ca 0xac423042dd891a 0x43c1698430895f) (w 0x131418d8402898b 0x12b2146c485051a 0x1304059828f03da 0xd641ab82f9067e)) (q (w 0x121413b82bd06be 0x1d405383c101b6 0x106c12b847b051a 0x125a053c2dd08de) (w 0x29e1ca80a7095e 0x10c2059c25708f5 0x106c05082d3061e 0x2ce05982af092e))) (q (q (w 0x28418782d10861 0x2cc12b847b0932 0x29e237841b014e 0x28a013c0270579) (w 0x2640b140a38226 0x1e40b940b38242 0x56c03180670146 0x103412b845880f3)) (q (w 0xf62146c2b503db 0x4ec093428f856a 0x49e085804909a2 0x4ee1af82f90905) (w 0x41216ec0430651 0xa6c23141058336 0x6140bb845c8337 0x13620bbc19b08be)))) (q (q (q (w 0x5de0bb8459030a 0x41c1b4810d0131 0x99c17e8311067a 0x9641dc410784f2) (w 0x6160cd845e821b 0x46a0cdc18302e9 0x65c083811b8982 0x66c213840d08ce)) (q (w 0xfe4024806d0222 0x118421c81850566 0x41e22e8177071a 0xf620cbc40d07f5) (w 0xfca0cdc3ef0562 0xc8419782b5059e 0x66c0098017001a 0x14e02982288337))) (q (q (w 0xaf2159c22f0142 0x9bc1eb42fd84fe 0xcfc0f5835e8637 0xaf41ab84c106b2) (w 0xfba18dc3e50636 0xe041ec831b0562 0xf6218dc19b0706 0xc6c194c3cb0572)) (q (w 0x5e60c081788637 0x8b2188c31d0621 0x45c0c9806700c6 0x134426182a9020a) (w 0xf5418282e9024e 0x56c024810b07d2 0x85e10b8340822f 0x8b60bf84e9021d)))))))) (q (q (q (q (q (q (q (w 0x132a18ec23708b1 0x56c0c6433d8232 0xd060a881ac831b 0x9d2080c1610201) (w 0x3a0b0c11903c6 0x9a1c0c24f0492 0x92c20743838092 0x1940ce816a872b)) (q (w 0xa8e14482a28783 0xc460ad831106d1 0x10221e5c0f507c5 0xe2a1eac3f9056a) (w 0x135420343d78426 0xf960d681c487c7 0x70a1f4c0eb038d 0xfe20e1c1c70682))) (q (q (w 0x7a411441c7846e 0xd06125838a83d3 0x32a028c05100a9 0x32e0a88155035a) (w 0xd020a8c07506b5 0x7b422d4155848e 0x7b616782d308ce 0x8a21a0c09b0955)) (q (w 0xcc068422984d2 0xea2019c0c102fa 0x3061fd838f00ca 0x1de03b807d05b1) (w 0x34624d84eb0865 0x9a6123824b0749 0x32a118c2310639 0x73417b40cb81de)))) (q (q (q (w 0x22e0e6808a85ef 0x7aa0b0c28102c1 0x9ec01241cd84f6 0x7ae13e8492804b) (w 0x74e0e984f906a5 0x12a2090c2050241 0x2a40be4205833a 0x6d402481f08153)) (q (w 0x7c61438316836b 0x5ca13dc2b108cd 0x130425243178442 0xc761af8357063e) (w 0x133211ec1190479 0xb341f1435b81b6 0xa9c136438b87aa 0x77c10643a98006))) (q (q (w 0x76e0ed821c841b 0x65a1eac29b0809 0xb4c20483fd04ae 0x65e26a8407059e) (w 0x89a0a4c2110291 0xecc1e983e38102 0xf4e12b825907f6 0x111a0aac15507f1)) (q (w 0x95c1fd83f98102 0xe141d9836d0086 0x34c07b80e901f2 0x101c0cb83f507fe) (w 0xcc41e9419789aa 0x71c15e838506ae 0xf5c0aa819704ca 0xf54202825507fe))))) (q (q (q (q (w 0xff20aac4d5080e 0x111a0aac1550716 0x4820cbc04501ae 0x486089831f060a) (w 0x11620c3c18709c1 0x61c0aa41c7856a 0x3fc1648412830f 0x13041b6c23902aa)) (q (w 0xa4415e80fd06ae 0xa46235827707ba 0x11ac1ee836d01f9 0xdb617e83570982) (w 0x2cc16c801f06e9 0x304033803b009e 0x5740b58209071e 0x8e40ea823102be))) (q (q (w 0x3fc0aa816f06d2 0xb1414a82c90826 0xc1417484c106da 0xf7417e835f06ae) (w 0x11ac13b843d08de 0x99414d846d0522 0x11d416784290426 0x13ba01dc471038e)) (q (w 0x13ba01dc03b04aa 0xec22c824b048e 0x2ce0a181548077 0xcfc26081cd08d5) (w 0xaf41af835906ae 0x11b413f82a502aa 0xc141cf41438536 0x5140ac835f06ea)))) (q (q (q (w 0x5540e282bd0472 0x6ec0bf838f0346 0x9fc0a184130282 0x11d414d846d07ba) (w 0x11a416982cd0852 0x65a01dc4710076 0x1fc07c837504fa 0xe3c23480e90776)) (q (w 0x71c23a82cd097e 0x302074c03b037a 0x111c0138075021e 0x104c1c7804304fe) (w 0x12fc07880d301d2 0x11a407c8375037a 0xec0e38475059a 0xec14d846c8077))) (q (q (w 0x71c23a403b88e2 0xee01d8429059e 0x76a060c1ab02a9 0x27c0f440e98496) (w 0x56c08c831681f3 0x50e0c7812e8283 0x86a0bfc17f02a9 0x3fc0aa41ab82be)) (q (w 0xbc016817a81ff 0xbe15c8154805b 0x54c27981ad0191 0x9141d340c981c6) (w 0x70414d808482a7 0x5ee2068468810b 0x1a20ddc06703e9 0xaa2034c10b097a)))))) (q (q (q (q (q (w 0xa940aa41c1876e 0x7361ad83c6838f 0x11620eac29b09e9 0xe040ed4107820e) (w 0xac422d41db801e 0x7d614d847c83d3 0x702104c07f0399 0xabc13d41c18092)) (q (w 0x8c612b81e88437 0x1e40c6810905ed 0xcc40b681cb05da 0x21c17381730226) (w 0x894102407982b6 0x41403c411380ca 0x6a40aa407982b6 0x3bc0ac805682e7))) (q (q (w 0x20e279808280af 0x3a20c6c07f032d 0x552038c23700e2 0xd140aa40e9821e) (w 0x65e1ef8154821f 0x5520d4c22d02a9 0x6e417041558896 0xb7c1778095036e)) (q (w 0x19c1a14007800e 0x28c01e82de812b 0x4f40c5812a807b 0x4bc11080bd04d6) (w 0xa7c25b845d047a 0xf64233829b08be 0xdbc16681fb08c6 0x28e12b825b08b6)))) (q (q (q (w 0xe9c097c19d0621 0xafc23382a107d2 0x6241b38233055e 0xd9a09ec1d508be) (w 0x75422f807f0282 0x50409e838c8283 0xa1421a413d88ba 0x91c21d414183aa)) (q (w 0xac422c418b8496 0x89601d820588e6 0xef2116c18105b5 0x12e4258423981ae) (w 0x13ec239423d857a 0x9de1438488848f 0x5b40e5803d05c1 0x6de0db84a6807b))) (q (q (w 0x116a0a9c15308cd 0xc6c1f3427b84ae 0x61e0c38462850b 0xa461b3802f08c9) (w 0x552150c22f08c9 0xbc087845b059a 0x11f2087c291096e 0x61a148c155059a)) (q (w 0x61e01780f707b2 0x43c059c29f0165 0x30414842a58652 0x126c0c3810f054a) (w 0x30615284630562 0x75404d82290681 0xf204dc2330312 0x64c1828121025a))))) (q (q (q (q (w 0xd240468041008e 0xdfc0d8806d0622 0x42c08c827902b6 0xee201ec26b052a) (w 0xaec102813d0136 0xf2036c1770822 0x118410d80c1037a 0x1b40bb8411030a)) (q (w 0x11da01ec45d08c6 0xf2036c4150622 0xad4210403d8562 0xe2420f8415059a) (w 0x74c04f803d006a 0x2ec07b80ad050a 0x2b414281d3013e 0x5e40e9403580d6))) (q (q (w 0x3e401a408d86a6 0x8f201ac06b011a 0x304166848b0216 0xf340ce806c80d7) (w 0x4a4035848108f2 0x1ae07b80c102da 0x1b6244812f093d 0xad403583af0922)) (q (w 0x3e40608035007a 0x2e403080bb016e 0xc442444035813e 0x236085847680d7) (w 0xe6204dc157026d 0xc8204fc3c501b2 0x45c01740b7856a 0xaf41ec835f060e)))) (q (q (q (w 0xf9c0ea84530512 0x2e61a781d105c6 0x2e207cc19b03a1 0x96405540b984ae) (w 0xd8405c83cf02fa 0x103419b80f907da 0x744081820303fe 0xc840ee8257069e)) (q (w 0x2e614783f28157 0x2ac1b282cd03a2 0x3e615883208157 0x2ae0e880ab07de) (w 0xc1a05bc0b7066d 0x30415b41038506 0x45e03981da821f 0x49a02bc21500ad))) (q (q (w 0x3bc0e14121850e 0xde1408036824f 0x6aa002c005000d 0x26408a81630582) (w 0xa54159834f052e 0xb2407e814706a6 0x7e40e4810b04da 0x99c19f826f016e)) (q (w 0x2dc167832e800f 0x1c14d8354822b 0xaf41af835905d2 0x130419d83070512) (w 0x452003c2890a06 0x1e19080070182 0x114a08ac02f0641 0x2da003c00701f2))))))) (q (q (q (q (q (q (w 0x3e42298129859a 0x3e412b836481f3 0x4be12c83b081f3 0xc1c141802701ae) (w 0x18402282b108a6 0x93410b821d06d6 0xcec00383610156 0x20406a80ae804f)) (q (w 0x3e41a782590762 0x674003836100ca 0x6e013801b016e 0xcbc15882cf08a5) (w 0xaf200dc0b70036 0x20409d80278206 0x3e41a782590762 0xd8400d823508a6))) (q (q (w 0x75c0014045800e 0x88c1f182a703be 0x7e40e48081026a 0xd3c0038361016e) (w 0xc1c097828301f2 0x1c1b0804500ce 0xd5c1988359067e 0x6c11a8453004e)) (q (w 0x1c0948364800f 0x1c1588452800f 0x6e08a80078642 0x9e19881e307c5) (w 0x6a022c0cb00a1 0x14602d80bb013a 0xb6028802d0035 0x472028c40d0735)))) (q (q (q (w 0xbec04580010082 0x18c0af81668003 0x16e0c084da8083 0x60400480310069) (w 0x105416484768063 0xd5c2608075061e 0x11fc0fa847905fa 0xd5c19884fb03d2)) (q (w 0x11e40f4847f05fa 0x25c187403583ea 0xd4167842a8117 0x7a423f817b0902) (w 0x1d40be4035843e 0x27615a845a812f 0x11da055c0750679 0xba40608191039e))) (q (q (w 0xc3a057c2bd06be 0x2bc20a80a18142 0x2de046816a815f 0x2dc032840b0755) (w 0xba405bc19107c2 0x2bc1c882bd06be 0x3a406981508177 0xe441f080bb01fe)) (q (w 0x35422140bb815e 0x5cc12f83ab077a 0x2bc1c880bb082a 0xef403f82508197) (w 0x105406580e984be 0x11e405783910176 0x97c1de40af8536 0x3a423c407f80fe))))) (q (q (q (q (w 0x7411e40bb8536 0x2f408280050212 0xc1418f815b0232 0x23c15e835f05d2) (w 0x11ec12f83bd0112 0xcf410f829b08f2 0xaf41af831f0176 0x9ca002c29b08f2)) (q (w 0x14060839100fe 0x5d2002c29b08f2 0x760bf81a9010a 0xeac03fc4ed06ed) (w 0xd7c17c819905ba 0x2340914085857a 0x13b41bb80430113 0xe4415e835f060a))) (q (q (w 0xeac0ce8090811b 0xef4042807d011a 0x4e4263825f01a6 0x11ec2208111023e) (w 0xa6c15e835f05d2 0x25c0cc407d8722 0xef403a82dc810b 0x97c276837702fa)) (q (w 0xd7c17c80850756 0x7403e8391057a 0x8e203ec29b045a 0x7140ac837704be) (w 0x444044408581a6 0xd7c18280430152 0x8b41c8801d057a 0x1941c140898536)))) (q (q (q (w 0x13b40448376811b 0x21403e808d0756 0x10541168391003a 0xa6c24080af000a) (w 0xe740198082800b 0x10c2238081077a 0x2341d584ed06ee 0xf8401a8391003a)) (q (w 0xef426e83aa80fb 0x13cc1bb80d701ba 0xf8406981c502b2 0xeac021807e8107) (w 0x1f403a8199088e 0xd41c8801d0106 0x1f604382728087 0xa6c23c8043082a))) (q (q (w 0x11e2021c0350722 0xd41c8829b00fa 0xba405b804280fb 0xa6c23c82fd06be) (w 0x10e23480350722 0x10c0bf819709f5 0x105417e83570662 0x14234803500fa)) (q (w 0x6f404e829b08f2 0x1202002c47d0512 0x1421582cf013a 0xd615a8426800b) (w 0x47c0be80a30821 0x26c0a1829b00ba 0x12dc16582070202 0x68c00d82b50532)))))) (q (q (q (q (q (w 0x10e01a829f0172 0x6c021825b0031 0x804279828a8087 0x68c06182cb031e) (w 0xa640d2803504be 0x2e415d825b001e 0x103401d80430016 0xa6c00282d3059a)) (q (w 0x50c080809a8087 0x3ec16580c3040e 0x97c0fb8299096e 0x5202ec1a3053e) (w 0x24008805d04b6 0x2e4206803b0086 0x92021c005059a 0x961af83570982))) (q (q (w 0x1416980430069 0x7bc0128154806b 0x57404a40438932 0x10fc1a5812b04e2) (w 0xe6c02082a3029e 0xc1417484c1061e 0x3f40fd835f06ae 0x294085801505fa)) (q (w 0x10c21081a904ba 0x122c13f802308aa 0x10e16684e7078e 0xf241ab830b0711) (w 0x1440b281af0842 0x89419a81e304fe 0x108401282fc80bb 0x43c1cd822f0062)))) (q (q (q (w 0xd340a740258932 0xfc02082d50546 0xbe418282e903fa 0xbf4085835f01fa) (w 0x940e380db02de 0x174233802308aa 0xa6c24980430916 0x139c16680110012)) (q (w 0xd5a004c005006a 0x8e15e80118236 0x9624982890916 0xb3401a82250536) (w 0xc7c0554031800a 0x8bc1af842100a6 0x43c1cd81af0566 0x33c104403f8926))) (q (q (w 0xfc1af82f90892 0x5f2020c49305fa 0x73403a829f023e 0x10c06784488087) (w 0x108417e835f05f2 0xa6c249803f0082 0x139c166803108ce 0x260048005006a)) (q (w 0x240d982b508c5 0x261468005800a 0x2423382cf084d 0xd612b80048063) (w 0xec00482cf0049 0x1a41ac4025806a 0x9f421b819d035e 0x8dc1ca83a3085e))))) (q (q (q (q (w 0x9540c5843b085a 0x2415d80d10062 0xc40178025000a 0x36402483f8804b) (w 0x7ac0288259078e 0x940048005059e 0x10b2012c0350076 0x94217827d0046)) (q (w 0xf2a011c0350076 0x11341be4025846e 0xe6c0aa80250216 0xd7c17c830505ca) (w 0xfdc245824b035e 0x96401d83c707a2 0x1412a81ed04ae 0xb3c00482bb01a2))) (q (q (w 0xbc0ce8068804b 0x62c11b83950746 0xaf41ac842d0876 0xaec06882550282) (w 0x2421b80310046 0xea2018c025000a 0x4d41f1822303be 0xcc401883870102)) (q (w 0xaf41ac8357067e 0x50421d842d03f6 0x95c12c803b076a 0x108c002802304aa) (w 0x1272011c0250862 0xd4415e40258012 0xb403884448063 0x8dc0c080f70116)))) (q (q (q (w 0x44243402d84aa 0x95c01d81af091e 0x77c184403f800a 0x89c11181b70372) (w 0x96427183c302e2 0x7ec20e84950396 0x56c08283db000a 0xba41988025083a)) (q (w 0x6bc1af8357063e 0xa2400280350076 0xf8a012c463005e 0xf0c09a80010526) (w 0xc14198849504b2 0x12ec0d7835f06ae 0x5b413782890092 0xec016839703f6))) (q (q (w 0x9401f83db04ae 0xbc002802308c6 0x54003400188c6 0x432012c00f0032) (w 0x10440ad81610126 0x1401a803b08be 0x78c13e8030805b 0xec22f8411071a)) (q (w 0x8c01680c1006a 0xc607883e4805b 0xe4c1df82dd06f1 0xe5412a8024807f) (w 0x105a012c23701ee 0xec15e84190022 0x1e2020c0350512 0x12341c983bf036e))))))))) (q (q (q (q (q (q (q (w 0x9641a3833d0926 0xd5c18f82e90082 0x2401282bd06be 0xec01680010046) (w 0x261448005006a 0x78c18e8259068d 0x141c981af0232 0x5cc0e2402d8512)) (q (w 0x34c06a8159075a 0x1240c6844706f2 0x21c12c82e3077e 0x140008041005a) (w 0x8c00480c10512 0x6a004c0350076 0x3e00c8015001e 0x26000829b0011))) (q (q (w 0x1e0068013000d 0x117c0d7801108b9 0x4600282570076 0x5fc00e814b0165) (w 0x1e00b8006802b 0xe4c1d682ad077d 0x1414f80590062 0xcc426080070046)) (q (w 0x96414481af06ae 0x4412b803b004a 0x8c0048001002a 0x1d401f4007800a) (w 0x1304088805902fa 0xd5c19182f90662 0xa240d7816906be 0xec003814502b2)))) (q (q (q (w 0x4412b802504b2 0x140118009002a 0x6000829b0002 0x8ac1298395001d) (w 0x86404a8002800b 0x12410684a10556 0x34009801a8007 0x102c0104007802e)) (q (w 0x1c03780eb0013 0xad424f400d849e 0x86c008c46505a2 0x56118801385a2) (w 0x4c00a825708fd 0x119407680048027 0x4940248318802b 0x60c20582da802f))) (q (q (w 0x66003815303aa 0x104400dc13d08ad 0x79c0dd40198032 0x64231401d83c2) (w 0x4c15784f10562 0x86259801983d2 0x38c10a804f0089 0x3140634023800e)) (q (w 0x3bc066804d0342 0xc4a005c0730016 0x15c1954025858e 0xa6c248402d8072) (w 0xe84192844e806b 0x941618035003a 0x114424b84890216 0x36c02482410486))))) (q (q (q (q (w 0x12a00ec25f078a 0x15c02780550056 0xdec07781590016 0x109400e820b0422) (w 0x126c009843504be 0x119412283af0732 0x8fc23f8021093e 0xa0401a400b8032)) (q (w 0x95c00c849b0016 0x6625a849e8017 0x1bc07580090935 0x91423283af00f6) (w 0x8fc10f847f0032 0x4c21a800b015a 0x1424d4009800e 0x10d400580f708ca))) (q (q (w 0x13c2002c0090026 0x4c0058005007a 0x93c124800e800b 0x127c19683c08013) (w 0x2d417984bd0966 0x2e03280df0092 0x3e1cc83af08fe 0xa1c18982c5034d)) (q (w 0x12f419f84890216 0x36c02480b505e6 0x11fc1cc825f078a 0xb6401481f28027) (w 0x4c409682ed0422 0x51c09081f109a6 0xbd425e82d7064e 0xa1c085804905e6)))) (q (q (q (w 0x8619c8262803b 0x9610881f10606 0x7c0a380210629 0x36c0248211004a) (w 0x7e03380770216 0x7c1bd840b09d9 0x18c244801d099a 0xf1406d801300ce)) (q (w 0x1415a849f04be 0x3c24d8451092e 0x1c21a839908fe 0x3e23f801108ca) (w 0x13ca009c0070359 0x1c2054021800e 0xa60038126804b 0xc2015c0070191))) (q (q (w 0x1c02d4031800e 0x3e12b800e800f 0x12441d782b500d9 0x126a01cc465083e) (w 0xe601c803b8536 0x10d401c80a1001d 0xfe168849e8073 0x95c23f80110071)) (q (w 0x106150800e8073 0x104232800d0849 0x4401c800f086a 0x126a006c47f0936) (w 0x3c01c800d002a 0x1042007c4f5001b 0xb5c269401182ee 0x76409982f50132)))))) (q (q (q (q (q (w 0xc4c18080b50382 0x36c024810b002e 0x5e158800c802b 0x10e422e80150771) (w 0x7c26640158502 0x7401480db06e6 0x18c21c845d0772 0x60c00a8067061a)) (q (w 0x6c053825f0822 0xabc10f818508ce 0x3c0028017071a 0x13c40068231001a) (w 0xabc0064005801a 0x3400282b10802 0x1600682b104f6 0xf1c2458221017d))) (q (q (w 0x109a007c2d10232 0xac40c24015807a 0xabc12f800e802f 0x4400b82b1002a) (w 0x3400282310562 0xbc4155819e800b 0x19402481130162 0x361cc800508e6)) (q (w 0x1423982e30731 0x78c06f82ea801f 0xe64032800508e6 0x128c01183ea8037) (w 0x24016811708a6 0x8ec00d83af00be 0x9741d2825908fe 0x12440f1800f083e)))) (q (q (q (w 0x1421a849b08e6 0x3e232803b0732 0x12f419883270005 0x83c17982f105ea) (w 0x78c06f8371016a 0xdc2001c2810092 0x8c1bd821101c2 0x2408b83a508a6)) (q (w 0xc1d7805f04ba 0x8ec24d849708a2 0x1423981e304c2 0xe14083990092) (w 0x2401580250389 0x18403283af01c6 0x124424d83990006 0xe640078087083e))) (q (q (w 0xe002843508e6 0x4a004c00b0731 0x2e07181c5053a 0x38c0ac80330041) (w 0xc00483af0016 0x21c20f80750936 0x142398399001e 0x96423f4003886a)) (q (w 0x1242001c4650006 0xc1e28399066a 0x126c14d800508e6 0x126c14f80308013) (w 0x127c248800d075e 0xc1e28081051a 0x10d41cc800508e6 0xb72004c00908fe))))) (q (q (q (q (w 0x5641bd802705e2 0x10d424d84910012 0x11cc00183c50102 0xd72001c399000a) (w 0x134409081e5020a 0xb5c0a3822706c6 0xbc417a84bd0662 0x26085804905e6)) (q (w 0x127a001c03b0005 0x2e0028473081a 0x964001847f05a2 0x78c0048488801b) (w 0x20417281b50946 0x125c00683c5013e 0xe64002800308e6 0xe1cc80490016))) (q (q (w 0x260ad811904e9 0xdea005c15901e5 0x107c193800b0292 0xa0412380090666) (w 0x14239800303c6 0x10d424d8009806a 0xa0401b813e8017 0x36108804703c6)) (q (w 0x126c14d806b0921 0xc21a8181083e 0xdec0068490801f 0x3940ac800d8536) (w 0x11cc0018093078a 0xc3c20f4013800a 0x10d4001849b0026 0x2e007800b00ea)))) (q (q (q (w 0x22006c0e70019 0x107c00683c50126 0xebc075849b000e 0x142398019033a) (w 0x2c0c884350006 0x1c206803e800f 0xfc2003c00508e6 0x8dc07b8009872a)) (q (w 0x11fc24d800308ca 0x1a417f400b800e 0xebc0ca848903e2 0x2c21a814d008e) (w 0x3d411b80088017 0x2a004c37b08ca 0x1c23f823704ee 0x11fc23282690006))) (q (q (w 0x11fc0018009000e 0x992004c49b000e 0x126c1f8821309be 0x1c23f800901da) (w 0x93423240038006 0x1c23f80090006 0x1e00a838c8007 0xe32004c2b10005)) (q (w 0x14112400b8022 0xb8c1588410801b 0x3c00b8002801f 0x41a006c00d0006) (w 0xc00680050562 0x1c0df845c801b 0x8140ea845f0016 0x24001800d000a))))))) (w 0x161b380038002 0x1192001c003005d 0x180050002 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2732112 : (runProg 5 (evenMask 217) (s2732112,get4 s2732112 0) p2732112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u103 := (R u119 (R u111 (R u101 Z1998 101) 111) 119)
  have u47 := (R u111 Z2382 111)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s2732112 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u101 Z1933 101),Z4043,(R u1 Z3 1)⟩,⟨Z519,(R u36 (R u20 Z2657 20) 36),Z4139,Z519⟩,⟨(R u85 (R u65 Z862 65) 85),Z3512,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1426,Z3920,Z1426,Z1426⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z2191 u44 44) u47 47) u59 59),Z4063,(R u65 Z68 65)⟩,⟨Z548,(R u119 Z2892 119),Z548,Z548⟩,⟨(R (R u20 Z1011 20) u28 28),Z3606,(R (R u20 Z1011 20) u28 28),(R (R u20 Z1011 20) u28 28)⟩,⟨Z1529,Z3942,Z1529,Z1529⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),Z2332,Z4085,(R u36 (R u20 Z157 20) 36)⟩,⟨Z647,Z3167,Z647,Z647⟩,⟨(R u119 (R u85 Z1159 85) 119),Z3780,(R u119 (R u85 Z1159 85) 119),(R u119 (R u85 Z1159 85) 119)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3975,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z459,Z2435,(R Z4118 u42 42),Z459⟩,⟨Z795,Z3327,Z795,Z795⟩,⟨Z1288,Z3866,Z1288,Z1288⟩,⟨(R u36 Z1771 36),Z4000,(R u36 Z1771 36),(R u36 Z1771 36)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1957,Z4048,(R u65 Z19 65)⟩,⟨Z524,(R u36 (R u20 Z2667 20) 36),(R Z4145 u114 114),Z524⟩,⟨(R u20 Z897 20),Z3521,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1439,Z3926,Z1439,Z1439⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z2220 u105 105) u123 123),Z4069,(R u1 Z104 1)⟩,⟨Z558,(R u57 Z2927 57),Z558,Z558⟩,⟨(R u21 Z1049 21),Z3658,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z1538,Z3951,Z1538,Z1538⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),Z2362,Z4090,(R u36 (R u20 Z161 20) 36)⟩,⟨Z720,(R Z3183 u58 58),Z720,Z720⟩,⟨(R u20 Z1193 20),Z3792,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1659,Z3983,Z1659,Z1659⟩⟩,⟨⟨(R Z481 u42 42),(R Z2562 u58 58),Z4124,(R Z481 u42 42)⟩,⟨Z813,Z3339,Z813,Z813⟩,⟨(R Z1313 u58 58),Z3895,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z1811,Z4007,Z1811,Z1811⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u36 Z2029 36),(R Z4054 u42 42),(R u65 Z25 65)⟩,⟨Z530,Z2753,Z4151,Z530⟩,⟨Z936,Z3563,Z936,Z936⟩,⟨Z1500,Z3931,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z118 65),Z2256,Z4073,(R u65 Z118 65)⟩,⟨(R (R Z589 u28 28) u44 44),(R u122 (R u121 Z2975 121) 122),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u21 Z1077 21),Z3716,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1542,Z3962,Z1542,Z1542⟩⟩,⟨⟨Z331,Z2375,Z4097,Z331⟩,⟨(R Z771 u95 95),(R u64 Z3280 64),(R Z771 u95 95),(R Z771 u95 95)⟩,⟨Z1216,Z3830,Z1216,Z1216⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3987,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z500,(R (R Z2615 u55 55) u59 59),(R Z4129 u56 56),Z500⟩,⟨Z819,Z3432,Z819,Z819⟩,⟨(R (R Z1364 u28 28) u59 59),Z3905,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R (R u36 Z1842 36) u44 44),Z4013,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z2076 57),Z4058,(R u65 Z32 65)⟩,⟨Z542,Z2793,Z4158,Z542⟩,⟨(R u20 Z945 20),Z3572,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1517,Z3937,Z1517,Z1517⟩⟩,⟨⟨Z141,Z2265,(R Z4081 u42 42),Z141⟩,⟨Z615,(R u122 (R u121 Z2982 121) 122),Z615,Z615⟩,⟨Z1129,Z3762,Z1129,Z1129⟩,⟨Z1570,(R Z3970 u42 42),Z1570,Z1570⟩⟩,⟨⟨(R u1 Z408 1),(R u127 (R u111 Z2418 111) 127),(R Z4114 u42 42),(R u1 Z408 1)⟩,⟨Z783,Z3321,Z783,Z783⟩,⟨Z1228,Z3859,Z1228,Z1228⟩,⟨(R u36 Z1728 36),(R Z3996 u42 42),(R u36 Z1728 36),(R u36 Z1728 36)⟩⟩,⟨⟨Z515,(R u36 Z2650 36),Z4134,Z515⟩,⟨Z823,Z3439,Z823,Z823⟩,⟨(R (R Z1391 u89 89) u123 123),Z3911,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117),(R Z4039 u42 42),(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117),(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u101 Z1936 101),Z4044,(R u1 Z6 1)⟩,⟨Z520,(R u36 Z2661 36),(R Z4141 u114 114),Z520⟩,⟨(R u85 (R u65 Z868 65) 85),Z3514,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1427,Z3921,Z1427,Z1427⟩⟩,⟨⟨Z88,(R (R (R Z2193 u44 44) u47 47) u59 59),Z4065,Z88⟩,⟨Z550,(R Z2911 u128 128),Z550,Z550⟩,⟨(R (R u20 Z1013 20) u28 28),Z3652,(R (R u20 Z1013 20) u28 28),(R (R u20 Z1013 20) u28 28)⟩,⟨Z1530,Z3946,Z1530,Z1530⟩⟩,⟨⟨(R u20 Z158 20),Z2343,Z4086,(R u20 Z158 20)⟩,⟨(R Z666 u69 69),(R u64 Z3172 64),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1167 85),Z3782,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R (R Z1655 u95 95) u128 128),(R Z3977 u56 56),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z462,(R (R Z2457 u44 44) u47 47),(R (R Z4120 u42 42) u56 56),Z462⟩,⟨Z806,Z3328,Z806,Z806⟩,⟨(R (R Z1310 u28 28) u58 58),Z3874,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R u36 Z1773 36),(R Z4001 u114 114),(R u36 Z1773 36),(R u36 Z1773 36)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z2011,Z4050,(R u65 Z21 65)⟩,⟨Z525,(R (R (R Z2697 u84 84) u100 100) u114 114),(R Z4146 u114 114),Z525⟩,⟨(R u20 Z898 20),Z3524,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1447,Z3927,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z115 65),Z2250,Z4070,(R u65 Z115 65)⟩,⟨Z560,(R u57 Z2928 57),Z560,Z560⟩,⟨(R u21 Z1053 21),Z3665,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1539,Z3952,Z1539,Z1539⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z2366,Z4093,(R (R Z191 u84 84) u100 100)⟩,⟨Z721,(R (R Z3208 u125 125) u128 128),Z721,Z721⟩,⟨(R u20 Z1194 20),Z3810,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3984,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z489,(R Z2563 u58 58),(R Z4125 u114 114),Z489⟩,⟨Z815,Z3341,Z815,Z815⟩,⟨(R (R Z1314 u28 28) u58 58),Z3899,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z4010 u56 56),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2051,Z4055,(R u65 Z26 65)⟩,⟨Z531,Z2770,Z4152,Z531⟩,⟨(R u20 Z941 20),Z3564,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1507,Z3933,Z1507,Z1507⟩⟩,⟨⟨(R u65 Z126 65),Z2259,(R Z4075 u56 56),(R u65 Z126 65)⟩,⟨(R (R Z590 u28 28) u44 44),(R u122 (R u121 Z2976 121) 122),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u21 Z1078 21),Z3721,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1546,Z3964,Z1546,Z1546⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R u111 Z2409 111),Z4098,(R (R Z349 u69 69) u103 103)⟩,⟨Z777,(R u64 Z3283 64),Z777,Z777⟩,⟨Z1217,Z3835,Z1217,Z1217⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3988,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z503,(R (R Z2616 u55 55) u59 59),Z4130,Z503⟩,⟨Z820,Z3433,Z820,Z820⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z3907 u42 42),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R (R u36 Z1843 36) u44 44),Z4014,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2080 57),Z4059,(R (R u65 Z34 65) u69 69)⟩,⟨Z545,(R u127 (R u119 Z2837 119) 127),(R Z4162 u56 56),Z545⟩,⟨(R u20 Z946 20),Z3577,(R u20 Z946 20),(R u20 Z946 20)⟩,⟨Z1518,Z3938,Z1518,Z1518⟩⟩,⟨⟨(R u20 Z149 20),(R Z2274 u100 100),(R Z4082 u42 42),(R u20 Z149 20)⟩,⟨Z616,Z3052,Z616,Z616⟩,⟨(R u21 Z1130 21),Z3763,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R Z1577 u63 63),Z3971,(R Z1577 u63 63),(R Z1577 u63 63)⟩⟩,⟨⟨(R u65 Z434 65),(R u127 (R u111 Z2420 111) 127),(R Z4115 u42 42),(R u65 Z434 65)⟩,⟨Z784,Z3322,Z784,Z784⟩,⟨(R u57 Z1239 57),Z3862,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1756,Z3997,Z1756,Z1756⟩⟩,⟨⟨Z516,(R u20 Z2651 20),Z4135,Z516⟩,⟨(R u21 (R u1 Z836 1) 21),Z3501,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3915,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1905,Z4040,Z1905,Z1905⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u101 Z1938 101),(R Z4046 u56 56),(R u1 Z15 1)⟩,⟨Z521,(R u20 Z2662 20),(R Z4142 u114 114),Z521⟩,⟨(R u20 Z894 20),Z3515,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1430,Z3923,Z1430,Z1430⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z2194 u44 44) u59 59),Z4066,(R u1 Z102 1)⟩,⟨Z555,(R u57 Z2923 57),Z555,Z555⟩,⟨(R (R u20 Z1014 20) u28 28),Z3653,(R (R u20 Z1014 20) u28 28),(R (R u20 Z1014 20) u28 28)⟩,⟨Z1536,Z3948,Z1536,Z1536⟩⟩,⟨⟨(R u36 Z159 36),Z2345,(R Z4087 u114 114),(R u36 Z159 36)⟩,⟨(R Z670 u69 69),(R u64 Z3173 64),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1182,Z3784,Z1182,Z1182⟩,⟨(R (R Z1656 u95 95) u128 128),Z3978,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨Z471,(R Z2487 u128 128),(R Z4121 u42 42),Z471⟩,⟨Z809,Z3335,Z809,Z809⟩,⟨(R (R Z1311 u28 28) u58 58),Z3875,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R u36 Z1774 36),(R Z4002 u114 114),(R u36 Z1774 36),(R u36 Z1774 36)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u36 Z2016 36),Z4051,(R u65 Z22 65)⟩,⟨Z528,(R u37 (R u21 Z2710 21) 37),Z4148,Z528⟩,⟨(R u20 Z899 20),Z3525,(R u20 Z899 20),(R u20 Z899 20)⟩,⟨(R u21 Z1449 21),(R Z3929 u42 42),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u65 Z116 65),Z2252,(R Z4071 u114 114),(R u65 Z116 65)⟩,⟨Z565,(R (R (R u57 Z2929 57) u58 58) u59 59),Z565,Z565⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3668,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1540,Z3954,Z1540,Z1540⟩⟩,⟨⟨Z284,Z2368,(R Z4095 u56 56),Z284⟩,⟨Z723,(R u64 Z3276 64),Z723,Z723⟩,⟨(R u20 Z1199 20),Z3817,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3985,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z492,(R Z2565 u58 58),Z4126,Z492⟩,⟨Z816,Z3412,Z816,Z816⟩,⟨Z1341,Z3901,Z1341,Z1341⟩,⟨(R u36 Z1822 36),Z4011,(R u36 Z1822 36),(R u36 Z1822 36)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2053,Z4056,(R u65 Z27 65)⟩,⟨Z534,Z2771,(R Z4154 u56 56),Z534⟩,⟨(R u20 Z943 20),Z3569,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1512,Z3934,Z1512,Z1512⟩⟩,⟨⟨(R u65 Z128 65),Z2261,Z4076,(R u65 Z128 65)⟩,⟨(R (R Z591 u28 28) u44 44),(R u122 (R u121 Z2978 121) 122),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u21 Z1080 21),Z3722,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1559,Z3966,Z1559,Z1559⟩⟩,⟨⟨Z403,(R u127 (R u111 Z2411 111) 127),Z4099,Z403⟩,⟨Z778,Z3317,Z778,Z778⟩,⟨Z1222,Z3854,Z1222,Z1222⟩,⟨Z1712,Z3991,Z1712,Z1712⟩⟩,⟨⟨Z512,(R Z2618 u59 59),Z4131,Z512⟩,⟨Z821,Z3436,Z821,Z821⟩,⟨(R (R (R Z1389 u89 89) u95 95) u123 123),Z3908,(R (R (R Z1389 u89 89) u95 95) u123 123),(R (R (R Z1389 u89 89) u95 95) u123 123)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z4035,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2165 u105 105),(R Z4061 u56 56),(R u1 Z37 1)⟩,⟨Z546,(R u119 Z2839 119),(R Z4163 u56 56),Z546⟩,⟨Z962,Z3578,Z962,Z962⟩,⟨Z1519,Z3940,Z1519,Z1519⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),(R u111 (R u101 Z2317 101) 111),Z4083,(R u36 (R u20 Z151 20) 36)⟩,⟨Z617,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z617,Z617⟩,⟨(R u21 Z1131 21),Z3775,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1606,Z3972,Z1606,Z1606⟩⟩,⟨⟨(R u65 Z443 65),(R u127 (R u111 Z2424 111) 127),(R (R Z4116 u42 42) u114 114),(R u65 Z443 65)⟩,⟨Z788,Z3323,Z788,Z788⟩,⟨(R u57 Z1242 57),Z3863,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z1761 u100 100) u114 114),Z3998,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩⟩,⟨⟨Z517,(R u36 Z2655 36),(R Z4137 u56 56),Z517⟩,⟨(R u21 (R u1 Z842 1) 21),Z3508,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R (R Z1393 u89 89) u95 95) u123 123),Z3916,(R (R (R Z1393 u89 89) u95 95) u123 123),(R (R (R Z1393 u89 89) u95 95) u123 123)⟩,⟨(R u37 Z1911 37),Z4041,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 Z1940 101),Z4047,(R (R u1 Z18 1) u5 5)⟩,⟨Z522,(R u36 (R u20 Z2663 20) 36),(R (R Z4144 u56 56) u114 114),Z522⟩,⟨(R u20 Z896 20),Z3517,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1432,Z3925,Z1432,Z1432⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z2195 u44 44) u47 47) u59 59),(R Z4068 u42 42),(R u1 Z103 1)⟩,⟨Z557,(R u57 Z2926 57),Z557,Z557⟩,⟨(R (R u20 Z1015 20) u28 28),Z3656,(R (R u20 Z1015 20) u28 28),(R (R u20 Z1015 20) u28 28)⟩,⟨Z1537,(R Z3950 u42 42),Z1537,Z1537⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z2356,(R Z4088 u114 114),(R u36 (R u20 Z160 20) 36)⟩,⟨Z719,(R u64 Z3174 64),Z719,Z719⟩,⟨(R u20 Z1188 20),Z3789,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3979,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨Z473,(R u57 Z2490 57),(R Z4122 u42 42),Z473⟩,⟨Z811,Z3337,Z811,Z811⟩,⟨(R (R Z1312 u28 28) u58 58),Z3881,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u36 Z1775 36),Z4004,(R u36 Z1775 36),(R u36 Z1775 36)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u36 Z2022 36),Z4052,(R u65 Z23 65)⟩,⟨Z529,(R u37 (R u21 Z2719 21) 37),(R Z4150 u56 56),Z529⟩,⟨(R (R Z933 u84 84) u114 114),Z3545,(R (R Z933 u84 84) u114 114),(R (R Z933 u84 84) u114 114)⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),Z3930,(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R (R Z1496 u89 89) u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z117 65),Z2253,Z4072,(R u65 Z117 65)⟩,⟨(R (R Z588 u28 28) u44 44),(R u122 (R u121 Z2973 121) 122),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u117 117),Z3670,(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R u85 (R Z1075 u69 69) 85) u117 117)⟩,⟨Z1541,Z3958,Z1541,Z1541⟩⟩,⟨⟨Z288,Z2373,(R Z4096 u56 56),Z288⟩,⟨Z724,(R u64 Z3277 64),Z724,Z724⟩,⟨(R Z1206 u56 56),Z3823,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3986,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z498,Z2594,Z4127,Z498⟩,⟨Z817,Z3427,Z817,Z817⟩,⟨(R (R Z1363 u28 28) u59 59),Z3904,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R (R u36 Z1839 36) u44 44),Z4012,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2057,(R Z4057 u114 114),(R u65 Z31 65)⟩,⟨Z541,(R Z2777 u56 56),Z4156,Z541⟩,⟨(R u20 Z944 20),Z3570,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1513,(R Z3936 u56 56),Z1513,Z1513⟩⟩,⟨⟨(R u65 Z130 65),Z2262,Z4077,(R u65 Z130 65)⟩,⟨Z614,(R u122 (R u121 Z2979 121) 122),Z614,Z614⟩,⟨Z1128,Z3756,Z1128,Z1128⟩,⟨Z1565,Z3968,Z1565,Z1565⟩⟩,⟨⟨Z405,(R u127 (R u111 Z2414 111) 127),Z4100,Z405⟩,⟨Z782,Z3318,Z782,Z782⟩,⟨Z1223,Z3858,Z1223,Z1223⟩,⟨(R u36 Z1724 36),(R Z3995 u42 42),(R u36 Z1724 36),(R u36 Z1724 36)⟩⟩,⟨⟨Z513,Z2649,(R Z4133 u114 114),Z513⟩,⟨Z822,Z3437,Z822,Z822⟩,⟨(R (R (R Z1390 u89 89) u95 95) u123 123),Z3909,(R (R (R Z1390 u89 89) u95 95) u123 123),(R (R (R Z1390 u89 89) u95 95) u123 123)⟩,⟨(R u101 Z1891 101),Z4037,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2170,Z4062,(R u1 Z43 1)⟩,⟨Z547,(R u127 (R u119 Z2841 119) 127),Z4165,Z547⟩,⟨(R Z985 u84 84),Z3579,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1527,Z3941,Z1527,Z1527⟩⟩,⟨⟨(R u20 Z155 20),Z2329,Z4084,(R u20 Z155 20)⟩,⟨Z645,(R (R Z3103 u123 123) u128 128),Z645,Z645⟩,⟨(R u85 Z1156 85),Z3776,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u64 Z1610 64),Z3974,(R u64 Z1610 64),(R u64 Z1610 64)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u127 (R u111 Z2427 111) 127),(R Z4117 u42 42),(R (R Z455 u89 89) u105 105)⟩,⟨Z790,Z3325,Z790,Z790⟩,⟨(R u57 Z1245 57),Z3864,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u36 Z1770 36),Z3999,(R u36 Z1770 36),(R u36 Z1770 36)⟩⟩,⟨⟨Z518,(R u20 Z2656 20),Z4138,Z518⟩,⟨(R u21 (R u1 Z847 1) 21),Z3509,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1421,Z3919,Z1421,Z1421⟩,⟨(R u101 Z1932 101),(R Z4042 u114 114),(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2732112 ok2732112)
