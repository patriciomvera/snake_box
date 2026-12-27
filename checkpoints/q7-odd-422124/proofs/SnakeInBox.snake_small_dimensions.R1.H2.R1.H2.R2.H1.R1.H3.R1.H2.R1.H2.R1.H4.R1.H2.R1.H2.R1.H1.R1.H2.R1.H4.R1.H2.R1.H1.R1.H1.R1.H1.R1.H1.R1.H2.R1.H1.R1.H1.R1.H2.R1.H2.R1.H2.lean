import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2519197 : Store4 := (node (node (node (node (node (lf 57349) (lf 10994736881380318609442) (lf 123710025195735) (lf 86871619387416)) (node (lf 95118293049477) (lf 170427993702422) (lf 1941739) (lf 1925283)) (node (lf 118207768879239) (lf 6912860231) (lf 3457297) (lf 14362173526)) (node (lf 35736342732825) (lf 132506252353741) (lf 3359063) (lf 35736342732825))) (node (node (lf 1597587) (lf 7315365933) (lf 1843297) (lf 10201563160)) (node (lf 1204243) (lf 35738221977645) (lf 1085498367919587536) (lf 1925172)) (node (lf 88520954929289) (lf 1477237857080344584) (lf 3326241) (lf 983140)) (node (lf 106113677910161) (lf 1540278906820018198) (lf 3457381) (lf 106113677910161))) (node (node (lf 4764917767) (lf 1450033) (lf 6913040483) (lf 10469998620)) (node (lf 86321931657363) (lf 1581231) (lf 25233924200) (lf 12885450816)) (node (lf 837756402579759250) (lf 7315497029) (lf 3309875) (lf 837756402579759250)) (node (lf 319523) (lf 8255152219) (lf 3391859) (lf 319523))) (node (node (lf 73733) (lf 1080969475564880044) (lf 66527500755045) (lf 426019)) (node (lf 47832447000599) (lf 869298094524989600) (lf 70926620958785) (lf 1597540)) (node (lf 17044242358287) (lf 7449862223) (lf 3547567) (lf 17044242358287)) (node (lf 56628540203047) (lf 14832853149) (lf 85771570872336) (lf 56628540203047)))) (node (node (node (lf 155655) (lf 1925293) (lf 15101321431) (lf 100065759117336)) (node (lf 113810124972175) (lf 106115288719513) (lf 68726792429613) (lf 1335416)) (node (lf 118209782145159) (lf 56630151012359) (lf 3211543) (lf 14362312790)) (node (lf 53330676293661) (lf 1008921229322190992) (lf 3440987) (lf 53330676293661))) (node (node (lf 2483134469) (lf 15906250925) (lf 12987084341976450695248) (lf 100066027552796)) (node (lf 1812127763) (lf 68723839311901) (lf 1085498367650955440) (lf 105565330604086)) (node (lf 7969822190145161576596) (lf 1695949) (lf 3326247) (lf 16108011622)) (node (lf 106113677893785) (lf 122060287959190) (lf 3539303) (lf 106113677893785))) (node (node (lf 13355835527) (lf 4362477613) (lf 13134568226422340206628) (lf 105563719991326)) (node (lf 10537345173) (lf 1499311) (lf 68727732019293) (lf 12885721152)) (node (lf 33537319477275) (lf 14832771277) (lf 3506485) (lf 33537319477275)) (node (lf 6778363941) (lf 14832853147) (lf 3424633) (lf 6778363941))) (node (node (lf 204809) (lf 3959873587) (lf 8121032807) (lf 12885426211)) (node (lf 30238650327047) (lf 680003) (lf 3227907) (lf 1925187)) (node (lf 8191075032088930599054) (lf 14966972615) (lf 3408201) (lf 8191075032088930599054)) (node (lf 127005875298439) (lf 14832738461) (lf 100065222246416) (lf 127005875298439)))) (node (node (node (lf 1106053) (lf 1532067) (lf 15101321375) (lf 117657945423896)) (node (lf 44533509398537) (lf 12685107355) (lf 130307833036972) (lf 12885426228)) (node (lf 13745439023113) (lf 127008023044231) (lf 3473689) (lf 15772418144)) (node (lf 53330676293649) (lf 12470404365078690807826) (lf 3318163) (lf 53330676293649))) (node (node (lf 10000343173) (lf 7449485359) (lf 123709890961617) (lf 117658213859356)) (node (lf 29138736029715) (lf 106115557187741) (lf 1007667) (lf 123157516910646)) (node (lf 17044376608787) (lf 1925327) (lf 3522857) (lf 1966315)) (node (lf 123708011454621) (lf 15101272279) (lf 3342701) (lf 123708011454621))) (node (node (lf 1122313) (lf 106114751783057) (lf 13208364209916567371846) (lf 123155906297886)) (node (lf 17044108140563) (lf 1581121) (lf 14020102025499227553884) (lf 16107700288)) (node (lf 85837127663781805736230924) (lf 15906611405) (lf 3506487) (lf 85837127663781805736230924)) (node (lf 55528894341157) (lf 53332555816989) (lf 3539321) (lf 55528894341157))) (node (node (lf 1155085) (lf 29140480991253) (lf 860261) (lf 1597603)) (node (lf 84022336846697872777953286) (lf 1613893) (lf 3326211) (lf 1966275)) (node (lf 53328528793629) (lf 6510223439) (lf 3162443) (lf 53328528793629)) (node (lf 1333122667527847972) (lf 53332690034719) (lf 117657408552976) (lf 1333122667527847972)))) (node (node (node (lf 1204359) (lf 3288703013) (lf 14967038159) (lf 10201423896)) (node (lf 7674638247921714299016) (lf 68723839311931) (lf 16175194319) (lf 15033172020)) (node (lf 1261021641035644936) (lf 7047094343) (lf 3326235) (lf 15435874404)) (node (lf 123705863954589) (lf 47834326425623) (lf 3490145) (lf 123705863954589))) (node (node (lf 1543577607) (lf 1433767) (lf 1013431976714764448) (lf 10469859356)) (node (lf 29138736029701) (lf 1581243) (lf 1666398938913718322) (lf 15772074038)) (node (lf 87421711769747) (lf 5436448837) (lf 3309867) (lf 1925244)) (node (lf 123708011454609) (lf 123159866687640) (lf 3309935) (lf 123708011454609))) (node (node (lf 73735) (lf 132504104607917) (lf 130857454854342) (lf 15771877406)) (node (lf 30238650343447) (lf 1441222253865205792) (lf 1949918) (lf 14362894422)) (node (lf 8117414157133615939732) (lf 6376005711) (lf 3408193) (lf 8117414157133615939732)) (node (lf 6912598055) (lf 12839366271999406604316) (lf 3416479) (lf 6912598055))) (node (node (lf 86321394720901) (lf 1387137825643986964) (lf 893035) (lf 1335396)) (node (lf 118207768879251) (lf 13758931077) (lf 3547567) (lf 1597564)) (node (lf 35736342749201) (lf 12396644407632502292496) (lf 3293515) (lf 35736342749201)) (node (lf 368675) (lf 52232909938719) (lf 16107307024) (lf 368675))))) (node (node (node (node (lf 155653) (lf 1433773) (lf 15101321435) (lf 10200834072)) (node (lf 17043571204103) (lf 1396146124410372118) (lf 1958123) (lf 1966115)) (node (lf 118209782161559) (lf 6912925767) (lf 3178773) (lf 15772336214)) (node (lf 53328528777241) (lf 123709085556881) (lf 3473751) (lf 53328528777241))) (node (node (lf 873787397950718084) (lf 7315234829) (lf 53332690051153) (lf 86871887822876)) (node (lf 1543675923) (lf 35738221977629) (lf 1085498367919587504) (lf 1966132)) (node (lf 101715094446217) (lf 1477237857751449608) (lf 3211559) (lf 1015908)) (node (lf 123705863954577) (lf 1540282755446259734) (lf 3539301) (lf 123705863954577))) (node (node (lf 4765048839) (lf 4362477615) (lf 59930162520101) (lf 10940039198)) (node (lf 10268876947) (lf 1581215) (lf 206716776947816) (lf 13087801408)) (node (lf 981886983952621714) (lf 7315628109) (lf 3375413) (lf 981886983952621714)) (node (lf 417827) (lf 6376087579) (lf 3252619) (lf 417827))) (node (node (lf 1677860873) (lf 3691421747) (lf 7047274597) (lf 1335348)) (node (lf 30238650327059) (lf 1597507) (lf 3162371) (lf 15435874371)) (node (lf 10551681742394114621454) (lf 14027448519) (lf 3227973) (lf 10551681742394114621454)) (node (lf 56628540137479) (lf 15101305037) (lf 86871082516496) (lf 56628540137479)))) (node (node (node (lf 286739) (lf 1433763) (lf 123710025162911) (lf 105563317338136)) (node (lf 927837191354310790) (lf 12886417590) (lf 13429720636300764741676) (lf 1015843)) (node (lf 6715326495144419672198) (lf 56630687883271) (lf 3375385) (lf 15033204832)) (node (lf 35736342700049) (lf 1080978823360118928) (lf 3178845) (lf 35736342700049))) (node (node (lf 2483200005) (lf 12684992653) (lf 12987084341976450695200) (lf 105563585773596)) (node (lf 10403094675) (lf 33538661785629) (lf 1085497268139327664) (lf 12214362166)) (node (lf 7969822186296669536392) (lf 1794253) (lf 3408169) (lf 15436021862)) (node (lf 123705863938201) (lf 118761685827734) (lf 3178861) (lf 123705863938201))) (node (node (lf 11208417415) (lf 3288702993) (lf 13134550210374361710628) (lf 10603749406)) (node (lf 10268876933) (lf 1499295) (lf 68727732019261) (lf 126456722931776)) (node (lf 85837127663781805736280084) (lf 14832738501) (lf 3522869) (lf 85837127663781805736280084)) (node (lf 3557072901) (lf 122060556427418) (lf 3449251) (lf 3557072901))) (node (node (lf 84122371432583) (lf 3691405331) (lf 860263) (lf 12886237248)) (node (lf 47830836371463) (lf 811075) (lf 3252619) (lf 1597547)) (node (lf 1318945) (lf 16040714439) (lf 3424585) (lf 1318945)) (node (lf 819750800901554310) (lf 1008927827197264028) (lf 105562780467216) (lf 819750800901554310)))) (node (node (node (lf 1204357) (lf 1925307) (lf 14967070935) (lf 123155503644696)) (node (lf 82209907429036952849072136) (lf 1532059) (lf 1957999) (lf 548916)) (node (lf 18143619768329) (lf 963883583311200390) (lf 3490073) (lf 16107962464)) (node (lf 87046201075363972919820304) (lf 120960776175764) (lf 3375457) (lf 87046201075363972919820304))) (node (node (lf 13221568645) (lf 7449468967) (lf 123709890896033) (lf 123155772080156)) (node (lf 29139004465171) (lf 106115557073053) (lf 811091) (lf 12214632502)) (node (lf 32437673631771) (lf 1925339) (lf 3162411) (lf 983147)) (node (lf 106113677861009) (lf 14564384921) (lf 3211631) (lf 106113677861009))) (node (node (lf 1140924423) (lf 132504104607919) (lf 13208364209916567371814) (lf 10604019742)) (node (lf 30238247673875) (lf 1441187618913386528) (lf 14020102025499227553852) (lf 12885884992)) (node (lf 88521223397525) (lf 8707854109071898083468) (lf 3522871) (lf 88521223397525)) (node (lf 55528894275589) (lf 68725987057741) (lf 3187075) (lf 55528894275589))) (node (node (lf 15944059559941) (lf 33538661720085) (lf 991337) (lf 14362632278)) (node (lf 84023517438318590189256710) (lf 6778626117) (lf 3350935) (lf 983107)) (node (lf 18144022437905) (lf 5436465169) (lf 3195211) (lf 18144022437905)) (node (lf 1333122666856742920) (lf 53332690001999) (lf 9664495632) (lf 1333122666856742920)))) (node (node (node (lf 1335431) (lf 4094042157) (lf 14967038111) (lf 15771828248)) (node (lf 7674638256168252850316) (lf 33539064504349) (lf 16175194287) (lf 819252)) (node (lf 1261025489527685128) (lf 5436399625) (lf 3490077) (lf 876644)) (node (lf 88521357598865) (lf 52232641372183) (lf 3514795) (lf 88521357598865))) (node (node (lf 2617319431) (lf 1433743) (lf 1013431976714698912) (lf 15771861020)) (node (lf 29139004465157) (lf 12953510063) (lf 206716776947816) (lf 16107618358)) (node (lf 120407194837147) (lf 6241787981) (lf 3326251) (lf 1966200)) (node (lf 7084274890716363292816) (lf 1794139) (lf 3342703) (lf 7084274890716363292816))) (node (node (lf 1140924421) (lf 132503030833297) (lf 130857454854310) (lf 16107421726)) (node (lf 47830836387863) (lf 11806492703664571285536) (lf 70926889590881) (lf 15033172035)) (node (lf 8117414157133615890572) (lf 7449747535) (lf 3440961) (lf 8117414157133615890572)) (node (lf 3691307015) (lf 12839492372788972978204) (lf 3441021) (lf 3691307015))) (node (node (lf 95117487743109) (lf 1387141674136010772) (lf 909419) (lf 15436374118)) (node (lf 87421443301511) (lf 112163408068740) (lf 3383707) (lf 123159664394326)) (node (lf 53328528793617) (lf 132506252353743) (lf 3342667) (lf 53328528793617)) (node (lf 483373) (lf 52232641437727) (lf 9664659472) (lf 483373))))) (node (node (node (node (lf 286725) (lf 1417379) (lf 123710025195679) (lf 10939990040)) (node (lf 9961593105863934074886) (lf 170427993604118) (lf 1941613) (lf 1966243)) (node (lf 118208171532435) (lf 5839052807) (lf 3227925) (lf 16107880534)) (node (lf 35736342732817) (lf 132505178579089) (lf 3490135) (lf 35736342732817))) (node (node (lf 1089541) (lf 12685025453) (lf 53332690051105) (lf 10940022812)) (node (lf 1812111379) (lf 68723839311925) (lf 8892402629997261095088) (lf 983092)) (node (lf 6789122479188201341064) (lf 1477237857751433224) (lf 3227943) (lf 15435915366)) (node (lf 123708011454623) (lf 122610110881991) (lf 3359079) (lf 123708011454623))) (node (node (lf 9597689991) (lf 3288719377) (lf 59930162274341) (lf 10603626526)) (node (lf 10537312403) (lf 1532087) (lf 8389615707) (lf 117660629778496)) (node (lf 1286173) (lf 7315496973) (lf 3391797) (lf 1286173)) (node (lf 1368227) (lf 104576584825608357357961242) (lf 3375481) (lf 1368227))) (node (node (lf 1677860873) (lf 3959857203) (lf 7047274597) (lf 12214255651)) (node (lf 47830836371475) (lf 565315) (lf 3187075) (lf 15436636262)) (node (lf 86441664234464075638292494) (lf 14966989007) (lf 3293509) (lf 86441664234464075638292494)) (node (lf 88859811120685952352403462) (lf 15101304989) (lf 10939924496) (lf 88859811120685952352403462)))) (node (node (node (lf 548883) (lf 1532079) (lf 15101321423) (lf 10201096216)) (node (lf 1187857) (lf 12416630936) (lf 13429788191944845393964) (lf 1335420)) (node (lf 1253401) (lf 127008023109831) (lf 3408153) (lf 126458870415456)) (node (lf 53328528744465) (lf 6107619411) (lf 3277149) (lf 53328528744465))) (node (node (lf 4630683653) (lf 15906349229) (lf 12987084341976450596896) (lf 10469531676)) (node (lf 84672462880915) (lf 68723570810925) (lf 1007715) (lf 13087719478)) (node (lf 7969822190145161576584) (lf 1925325) (lf 3424553) (lf 15436054630)) (node (lf 106113677893777) (lf 999917878962077846) (lf 3244397) (lf 106113677893777))) (node (node (lf 13355901063) (lf 4362477585) (lf 13134568226422339960868) (lf 13087522846)) (node (lf 10537312389) (lf 1433759) (lf 70926889492541) (lf 12885778496)) (node (lf 85837127663781805736280076) (lf 15906480325) (lf 3359031) (lf 85837127663781805736280076)) (node (lf 6778429477) (lf 1810525) (lf 3473785) (lf 6778429477))) (node (node (lf 84122371432581) (lf 92484965266054652776169490) (lf 8121032805) (lf 548899)) (node (lf 47832447049751) (lf 1614019) (lf 3260675) (lf 1925315)) (node (lf 18144022470681) (lf 16040714383) (lf 3457353) (lf 18144022470681)) (node (lf 3288653861) (lf 1826911) (lf 9664225296) (lf 3288653861)))) (node (node (node (lf 1335429) (lf 1053944579064430754) (lf 122610245099679) (lf 10201366552)) (node (lf 6493974569610265067656) (lf 1548349) (lf 1648378493627121710) (lf 1597492)) (node (lf 10330320810210796666888) (lf 1035941177349128326) (lf 3522841) (lf 15033368672)) (node (lf 88521357631641) (lf 1761367) (lf 3408225) (lf 88521357631641))) (node (node (lf 13221601413) (lf 1450159) (lf 1013431976714764496) (lf 10469802012)) (node (lf 15944596496389) (lf 105565801365676) (lf 811059) (lf 126456051843126)) (node (lf 10404369013426366930962) (lf 1053962173398220994) (lf 3195179) (lf 1925240)) (node (lf 123705863905425) (lf 123709622509721) (lf 3244399) (lf 123705863905425))) (node (node (lf 1677795335) (lf 132503030849681) (lf 13208337187768711561254) (lf 126454441230366)) (node (lf 47830433718291) (lf 1441222253865304112) (lf 14020102025499227422780) (lf 12885917760)) (node (lf 6936696433977169445004) (lf 1695823) (lf 3350935) (lf 6936696433977169445004)) (node (lf 1368103) (lf 53332555702301) (lf 3219847) (lf 1368103))) (node (node (lf 24740957921293) (lf 1387141674136125476) (lf 1908966) (lf 15033172003)) (node (lf 87421443301523) (lf 6778560517) (lf 3416479) (lf 1597560)) (node (lf 35736342749209) (lf 6510223437) (lf 3244363) (lf 35736342749209)) (node (lf 1333122667527847944) (lf 53332690001951) (lf 126453501706256) (lf 1333122667527847944)))) (node (node (node (lf 1597575) (lf 7315267629) (lf 14966972575) (lf 16107372568)) (node (lf 7674638256168252850312) (lf 68723570860085) (lf 16040911055) (lf 15435874356)) (node (lf 1261025489527668744) (lf 1477237857751449668) (lf 3522845) (lf 1925220)) (node (lf 106113677910169) (lf 1540282755446358086) (lf 3539297) (lf 106113677910169))) (node (node (lf 4764803079) (lf 1958063) (lf 1013431976446263456) (lf 16107405340)) (node (lf 10182728842672787832836) (lf 12953510047) (lf 206716776947816) (lf 12214796342)) (node (lf 102814874558611) (lf 7315529805) (lf 3178801) (lf 1966204)) (node (lf 1335331) (lf 6376104027) (lf 3482023) (lf 1335331))) (node (node (lf 1677795333) (lf 132504104607889) (lf 130857387475110) (lf 10604183582)) (node (lf 30238247673863) (lf 12953559225) (lf 70926889590849) (lf 15033983072)) (node (lf 1302559) (lf 6375989319) (lf 3506497) (lf 1302559)) (node (lf 6912663591) (lf 15101305051) (lf 3383707) (lf 6912663591))) (node (node (lf 95118293082253) (lf 1499191) (lf 876643) (lf 1925155)) (node (lf 118208171548823) (lf 1630279) (lf 3326221) (lf 14362116182)) (node (lf 53330676293663) (lf 123709085573265) (lf 3178833) (lf 53330676293663)) (node (lf 385059) (lf 12913153249393756454942) (lf 9664692240) (lf 385059))))) (node (node (node (node (lf 548869) (lf 1532077) (lf 123710025162959) (lf 10200973336)) (node (lf 87420906365063) (lf 101167352037526) (lf 68726792429645) (lf 983075)) (node (lf 118209782210711) (lf 6912794631) (lf 3277077) (lf 14362280022)) (node (lf 53328528777233) (lf 132506252353681) (lf 3391835) (lf 53328528777233))) (node (node (lf 1409359877) (lf 11879686285) (lf 53332689952801) (lf 10469408796)) (node (lf 5570207763) (lf 68723839311917) (lf 1085498367919390896) (lf 1015860)) (node (lf 7969714099905612644488) (lf 12175328519692063703106) (lf 3309863) (lf 15772467302)) (node (lf 88521223381137) (lf 122060287959238) (lf 3457383) (lf 88521223381137))) (node (node (lf 13355786375) (lf 35737416622097) (lf 13134568226422340206660) (lf 100066161770526)) (node (lf 86321931657349) (lf 1532063) (lf 8389615675) (lf 123158187999296)) (node (lf 18143888236565) (lf 14027432133) (lf 3473717) (lf 18143888236565)) (node (lf 3557138469) (lf 14967087323) (lf 3408249) (lf 3557138469))) (node (node (lf 139273) (lf 3557187603) (lf 8121032807) (lf 12215148598)) (node (lf 47832446984211) (lf 581699) (lf 3195139) (lf 876611)) (node (lf 10551960966121102950414) (lf 14027448463) (lf 3342661) (lf 10551960966121102950414)) (node (lf 127005875364007) (lf 123709890863261) (lf 9664102416) (lf 127005875364007)))) (node (node (node (lf 9518817198302440767492) (lf 1925295) (lf 123710025097375) (lf 13087473688)) (node (lf 44533509398541) (lf 1548475) (lf 132507057627309) (lf 12214255668)) (node (lf 18143619768341) (lf 118211393151111) (lf 3424537) (lf 15033262176)) (node (lf 53330676293657) (lf 5839151123) (lf 3211615) (lf 53330676293657))) (node (node (lf 4630814725) (lf 3288719399) (lf 12987084341976316379168) (lf 13087506460)) (node (lf 1220629) (lf 68723570810909) (lf 1007699) (lf 117659958689846)) (node (lf 7969822190145161560200) (lf 1794255) (lf 3457321) (lf 1966187)) (node (lf 123705863938193) (lf 122060220711062) (lf 3309933) (lf 123705863938193))) (node (node (lf 13356032135) (lf 11215908654132681342992) (lf 1892455) (lf 117658348077086)) (node (lf 1237015) (lf 864793395251757214) (lf 68726792364093) (lf 15772155968)) (node (lf 85837127663780156267462668) (lf 13758931085) (lf 3408183) (lf 85837127663780156267462668)) (node (lf 6778298373) (lf 68725987057755) (lf 3506553) (lf 6778298373))) (node (node (lf 83572078723204) (lf 33538661834773) (lf 8121032805) (lf 1335363)) (node (lf 47832446984199) (lf 1630403) (lf 3293443) (lf 1966147)) (node (lf 35736342749213) (lf 1712209) (lf 3490121) (lf 35736342749213)) (node (lf 3288653833) (lf 53332690034775) (lf 13087408144) (lf 3288653833)))) (node (node (node (lf 1597573) (lf 1417261) (lf 14967070879) (lf 126454038577176)) (node (lf 7674566190327676371080) (lf 35738222026805) (lf 16175194343) (lf 14362001460)) (node (lf 1261025489527685140) (lf 4765294601) (lf 3293467) (lf 15033401440)) (node (lf 88521357631633) (lf 52232641470535) (lf 3440993) (lf 88521357631633))) (node (node (lf 1105927) (lf 11879702671) (lf 8302034753247350751392) (lf 126454307012636)) (node (lf 29139004497941) (lf 12953542839) (lf 679987) (lf 12214689846)) (node (lf 10404369013426501148690) (lf 1679437) (lf 3244331) (lf 1015915)) (node (lf 123708011454617) (lf 15101272217) (lf 3285391) (lf 123708011454617))) (node (node (lf 1677795335) (lf 106114751766673) (lf 13208364209916567142438) (lf 10604077086)) (node (lf 17044108140551) (lf 1441222253865304096) (lf 14020102025498287898684) (lf 14362001475)) (node (lf 8117288054694580748428) (lf 5436465223) (lf 3375425) (lf 8117288054694580748428)) (node (lf 3691372583) (lf 68725987057693) (lf 3391869) (lf 3691372583))) (node (node (lf 9887797121270329483268) (lf 1387141674136125460) (lf 1925227) (lf 15033720928)) (node (lf 100615582834835) (lf 11953940561512599404548) (lf 3514795) (lf 1015875)) (node (lf 53328528793625) (lf 6510223377) (lf 3260747) (lf 53328528793625)) (node (lf 1333122667527831560) (lf 53332689936415) (lf 15771762704) (lf 1333122667527831560)))) (node (node (node (lf 1335443) (lf 7315234853) (lf 8265145767599913156766) (lf 10201530392)) (node (lf 7674638256168252833928) (lf 68723570860061) (lf 8855513644349823500462) (lf 876596)) (node (lf 84122774184073) (lf 12101532530699875680264) (lf 3522847) (lf 1966180)) (node (lf 123705863954585) (lf 1540282755446358038) (lf 3391845) (lf 123705863954585))) (node (node (lf 2617434119) (lf 16040452239) (lf 1013430876934635680) (lf 10469965852)) (node (lf 10182836931262867980292) (lf 1581239) (lf 25233981561) (lf 12214829110)) (node (lf 120409073885339) (lf 6241755205) (lf 3260721) (lf 1015928)) (node (lf 303139) (lf 6241869907) (lf 3359091) (lf 303139))) (node (node (lf 1677795333) (lf 864788446912544912) (lf 1908841) (lf 10604216350)) (node (lf 47830433718279) (lf 12953526449) (lf 70926889394241) (lf 819267)) (node (lf 52229017165847) (lf 7449731143) (lf 3522881) (lf 52229017165847)) (node (lf 6912532487) (lf 123709890977949) (lf 83572547584016) (lf 6912532487))) (node (node (lf 112710479126669) (lf 170427993702438) (lf 1007723) (lf 1335403)) (node (lf 100615582834823) (lf 5839118407) (lf 3293455) (lf 126458199326806)) (node (lf 18143888220177) (lf 132505178595473) (lf 3277139) (lf 18143888220177)) (node (lf 483375) (lf 12913148743045081579550) (lf 85772107743256) (lf 483375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe723a0c16f05ad 0x172c2cb47438606 0xb0410a47458a1e 0x17642cf42b98572) (w 0x13ec2c083a28b3f 0xe8a3a3c11b0a16 0x10641d3474987ea 0x16062ee85808e97)) (q (w 0x175a2a6c5dd0a99 0x1d3e2ca874d8bb2 0x2ae0a980ab0281 0x55c0ad82910285) (w 0x1d4625b839e82a7 0x3b43a9c2630501 0x1d5e07e83a88eab 0x9da3acc0ed0741))) (q (q (w 0x36c3a4475b816e 0x1d7622084508e93 0x15ca3afc5d90ab1 0x16fc25c47618baa) (w 0x104421c44fb89f6 0xb3410a45bf834a 0x191420d83a8859b 0x160a3b2c6970ec7)) (q (w 0x16622c1c5a70b7a 0x169e2ae85998b36 0x1aa23b3c75f0a89 0x6a431147698596) (w 0x3c628480f08ed7 0x3ca3b6c54d0aad 0x6540b440f38a12 0x1dbe13182788a13)))) (q (q (q (w 0x15e227bc4f70a35 0x80419385390b22 0x804279853a8a37 0x1dc60d486908a77) (w 0x1dce2a285d90b8d 0x112a3bac76f097e 0x106c3ab4777896a 0x1de606486268eaf)) (q (w 0x8a3bdc5d90a89 0x85237ac6890dea 0x6dc348477d858a 0x6dc362477f8d32) (w 0x172c2e447818df6 0x12f43c2c55b0f07 0x16962ee85a48f0f 0x10f229cc5390401))) (q (q (w 0x8a2eec19f0822 0x542326c6430c9a 0xa1c333478987ae 0x1db416b4287838a) (w 0x176e2e585da8f17 0x1d7e16b875f0bad 0x1e362a285d90a55 0x80428185d30a65)) (q (w 0x5f4300478f817a 0xc9c3b085b28f23 0x15ae2e5856a8f27 0x1e5621683230b2e) (w 0x13a211cc23903d5 0x1e5e00785370b86 0x1352296c5cb0a59 0x98c13a474f8e9e))))) (q (q (q (q (w 0x1e6e25684488f33 0x25a3cec26304fd 0x13cc278479f80fe 0x13ce2cd858489e3) (w 0x7340f845858aa2 0x169e2d382d68f43 0x1d7c26a47a38856 0x1d9e3b382d68ebf)) (q (w 0x1d3c21547a584ee 0x12a411484a08e9f 0x124625084910453 0xa0a11cc1c50471) (w 0x166c2b745858b0a 0x145627c85148adf 0x3a3d3c0cf0235 0xc82274c4eb09d2))) (q (q (w 0x18c08d44eb88e2 0x13ae03484ea8f53 0x154a298c4f90a61 0x1eae13f855389f2) (w 0x80227cc4f90a95 0x14dc100454b8f2e 0x1e5e25684468a6f 0xc9a3d6c0690641)) (q (w 0x4ec1e545758aea 0x176428647af882e 0x16f42b647b18a8a 0x10ba3d9c5110adb) (w 0x3a3a2c11d0e8a 0x1c8a271c4e509c6 0x156416d44e5839a 0x14be2de852e8f6b)))) (q (q (q (w 0x16141d047b78a22 0x1ee606e811a8b0b 0x191a287c5cb0a1d 0xbbc18945cb81b6) (w 0x1eee13182828627 0x4723dec0690235 0x11c40f947bf8172 0x1e2c3ce47c1839a)) (q (w 0x1f0e03e809a8f17 0x9dc3e2c4b109a9 0x13d627a85450bae 0x26a2a2c7b30235) (w 0x1a43e045d784b6 0x1d9e3b382748f67 0xffc19387610b1d 0xa4614882b487ff))) (q (q (w 0x18aa3b0c24d05b5 0x7140f547c7855e 0x1f26178839283d7 0x1f2e13c84b50891) (w 0x11423e6c06903e9 0xae23e7c3a10966 0x56a3e8c2e104ae 0xacc10a47d380fa)) (q (w 0x1da432442b18562 0x1f560d882e08ed3 0xac23ebc4b308a9 0x85215dc2e10576) (w 0x96412982b7856e 0x10f23ecc2bb04a7 0x102c21e47db86f6 0xa1e08182868fbb)))))) (q (q (q (q (q (w 0x1f7e1bd84070879 0xb822d0c5bd0b41 0x176c2e4425384a6 0x176e25d85c989aa) (w 0xe8c3f0c5810b89 0x1f9618184bb0fc7 0x1c123f3c3b10751 0x13c400747e98606)) (q (w 0x1fae033832489e3 0x196a3f6c46f0e3d 0x1df23f7c6bb01da 0x1104229477d8592) (w 0x1fce20483a88fe3 0x11522afc5610abd 0x1fde18187f58882 0x147a143c27d050d))) (q (q (w 0x1e1416c451f8ac2 0x13023fdc4bf0ff3 0x137439e47fd88e6 0xb3616382cc8fff) (w 0x200632f80ed0d7d 0xc5224fc483093d 0xbb417d431585de 0x123623c848c85f7)) (q (w 0x792245c4790915 0x70c13641e58382 0xe46174839084db 0x125217bc2e505ed) (w 0x118c3fb449588f6 0x200e35c82b88fef 0x3a277c4ef001d 0x13b400744e789ce)))) (q (q (q (w 0x13b62998200801f 0x9b2100c5350401 0x15c4193426d8a82 0x14d62b983268a67) (w 0xc9a2a0c577064d 0x15ec19345718af2 0xe462bf8390864f 0xf122b9c5870789)) (q (w 0x170425c43c58b12 0x15ce2ec85728973 0x140225cc5d90971 0x166c28945018b7a) (w 0x14762b0851c8a27 0x14ca276c5d309d9 0x175427345338ba6 0x8062ea820089cf))) (q (q (w 0x141229ac5d50a69 0x170c29245058b86 0x15862e185628a4b 0x3a29fc5b70a7d) (w 0x16dc2a0400f8b6e 0x13fe2c884fe8a83 0x159228bc5910a2d 0x164427745638b22)) (q (w 0x15962c8857089df 0x14a228cc5550a31 0x155427e45298aaa 0x14862aa852089fb) (w 0x8a2aac6ed0045 0x1bac01142ed85da 0xb8e17180228ae3 0x8a177c2ef0045))))) (q (q (q (q (w 0x1b0c01145778dc2 0x15ee37c80228af3 0x8a2bfc6f10045 0x1ab401145878db2) (w 0x164637280228b13 0x8a2cdc60f0045 0x1a5401145b78dba 0x17062f780228b7b)) (q (w 0xcd2011c62f0045 0x19c419a40218042 0x5e00b83348b87 0x170a00ec01d0669) (w 0x1a042aa43358d02 0x15c633f85708aab 0x15da171c66f05c5 0x19ac2bc45778cf2))) (q (q (w 0x15ee346857a8af3 0x161a2bfc6850afd 0x199c2c445878ce6 0x164633d85908b13) (w 0x16da2cdc6050b35 0x198c2de45b78cee 0x17062f285c08b7b 0x1f92011c6250045)) (q (w 0x199c40145c388ce 0x17560e687ca8ba7 0xb4a2ecc78705b5 0x11322f2c7550eda) (w 0x1ddc13a45ef839a 0xa94320460f839a 0x9942a546258546 0x167c307462f84ce)))) (q (q (q (w 0x8437a460f8ef6 0x19c639a8017003a 0x1a5607f80f705d9 0x72356c0ed0501) (w 0x9da361c403081a 0x98c25e86d98ee6 0x1b863c282d68dbb 0x12f2372c2a30bb1)) (q (w 0xc0c34e46eb8dc2 0xe3c18284e88ddb 0x1d02378c39f0746 0x11b435946f98f0e) (w 0xa9415486268edb 0x10341bd84348f97 0x200e236869a8fcb 0x1792402c46d0e45))) (q (q (w 0x1e1425f45e58546 0x1e1626e82a90e82 0xb841288257056d 0x112425684d0856f) (w 0x152a403c59f0e9a 0x8522a5c1d903be 0x13a2404c25704a2 0x2d408e480b81a6)) (q (w 0x20360ee87f0816b 0x7c2407c3f10855 0x2b2408c1c1037e 0x6b431440ad820a) (w 0x9ac14041058bd2 0x14bc2e6481381a6 0x205e1618646902b 0x104c3384819857e))))))) (q (q (q (q (q (q (w 0x207625b82809037 0x46a40fc00f0a0d 0x77422a482181b2 0x7401085789047) (w 0x76c1414825802e 0x202e06e880a904f 0xbea414c0d90501 0x134201ac34f006a)) (q (w 0x131c26a482b88fe 0x14f214fc29f105b 0x113229ec24f09da 0xb0c32f444d805a) (w 0x15f2418c6d5105f 0x874246457d8a66 0xb9c17284ea891b 0x20d625a84549067))) (q (q (w 0x20aa41bc22f0509 0x6fc0f9482b88f2 0x86c26b48398382 0x20f614c882c9077) (w 0x121c19c879709a1 0x20fe03488388f2f 0x192240fc81f017d 0x20643b448418836)) (q (w 0x210e02084548ed3 0x1fc2422c2cb0c91 0x17323f8c231045e 0x110426084490b42) (w 0xd741b084508b43 0x174428a87bc8b9b 0xfc42148478982 0x212628a85d09087)))) (q (q (q (w 0x197a425c4c10236 0xcf4246484d8836 0x21462208446909f 0x1302226c1cf0899) (w 0x130a429c5130b9e 0x110442148559092 0x215e165865e9087 0xc8a42cc41b0c8d)) (q (w 0x86c269485b80d2 0x110c27d485d8912 0xdc419144c98992 0x2186051881e90bf) (w 0xc92431c29905ad 0x1e6c42e486586ee 0x1543dc485d8912 0x219e06787bc8f73))) (q (q (w 0x10b241dc21d1075 0x1a40fb486986e2 0x1fe63fc84c290d7 0x20540fb486d89c2) (w 0x21c62b785ce90df 0x13842ec4873864a 0x209636788248bb3 0x1b5243ac2fd075d)) (q (w 0x17a243bc4e109b6 0x26a43cc6bb04ba 0x122a43dc08906fe 0x14e243ec5650b5e) (w 0x161a43fc2430492 0x1c0c0108017003a 0x220e165865c9103 0x2216287855b05ad))))) (q (q (q (q (w 0xae2443c2c30cb9 0xbd4190488984b2 0x20341af84549117 0xd7e0ee844108ca) (w 0x2236285854d0509 0x25a00cc0190115 0x2241bf83eb032e 0x154c2d44197865e)) (q (w 0xf5c154875e87d7 0x223408d45a989be 0x223628981148ebf 0x10aa3dbc7b70235) (w 0x120c26c488f87ae 0x21d606788749123 0x15fa449c25d05c1 0x22563988021003a))) (q (q (w 0x225e2ab854d0501 0x127a44cc4c509a1 0x1264248423d847a 0x127e03f815a8923) (w 0x219244dc0d90c9d 0x91c16c486580ca 0x22763f882d8848f 0x111e1798487088d)) (q (w 0x16ba44fc5cd0859 0x78413f48a18ac6 0x202c0f1828283c3 0x228e29c853709de) (w 0xd6e1ad835708a1 0x16cc24a489f913e 0xb9c172831c914b 0xfde1fb842c914f)))) (q (q (q (w 0x78e18481e308a9 0xa12184c413074d 0x12bc2ed48a981b2 0x165c3c184ba9157) (w 0x134a456c42b0b2f 0x16642e748af854a 0x6341bb842c9163 0x22d623384ba9167)) (q (w 0xea245bc0470629 0xf5c45648b98206 0x22ee17f8574915b 0xc5245ec1030755) (w 0x23061d488bf86d2 0xfd425d88b10851 0x1f5e3eb87429187 0x23160be83f50859))) (q (q (w 0x231e063806d0249 0x13c2464c3030745 0xc9c37880d501be 0x160c22a48cb8aea) (w 0x16042d287ce8b07 0xa9c41d82da8f9f 0x7040e1827e919b 0x233e07083a08383)) (q (w 0x1ef2468c54d0b89 0x2dc08b48d3831e 0x16042e284c091ab 0x236606c87bc91af) (w 0x10ea46dc18905ad 0xb9c3ac48dd870e 0x11bc225475985d2 0x238624b84d891bf)))))) (q (q (q (q (q (w 0x109441d822f0f1d 0xb5413b84c70312 0xa943ce84b905ae 0x1b9c33682e904c6) (w 0x1d34175800d000e 0x361d98756800f 0xc82336c4730641 0x5c17146e790e2)) (q (w 0x1e3e1bd87578042 0x19b617282e70cd9 0xbac17281cd11bd 0x20ee2e384bc85d7) (w 0x237e2cf85c70981 0x130a3c7c3810f1d 0x11cc471c66d10e2 0x235c46748e580d2))) (q (q (w 0x15bc41948d788de 0x1b7c23784c10b9e 0x171c2cf82ea9067 0xec446b86d685d7) (w 0x235e36f82e905ce 0xeaa473c37d0879 0x20a21b4c3a906d2 0xc343a5482984c6)) (q (w 0x225e44b82d691d3 0x1e3a475c24d05b1 0x1341d4478f8dd2 0x12c1d548ed874e) (w 0x8f611e84d88097 0x9da477c26304ed 0x138447248f18546 0x23ce0db843891cb)))) (q (q (q (w 0x18b247ac3b10fe5 0x235c35548f7855e 0x235c1db860c91af 0x1e3e00e878e91af) (w 0x18342f681b5087d 0x229c034806706de 0x102421a466d8cda 0x23e623784c0914f)) (q (w 0x13042e7856f0cd9 0x19b646b86df08da 0x1e1636087850c95 0x183247dc1b7033e) (w 0x18b437b88fb1066 0x1d5a419c66d07ca 0x1ba43c74757803a 0x1d5a3c7c34906f6))) (q (q (w 0xfb41ce86d70fbe 0xf741f1878f087a 0x1b7c47c85c50b02 0xba437482e71066) (w 0x129a336c66d11ae 0x1b9c25d4235846a 0x19b633686ee8dcf 0x156a377c1b70879)) (q (w 0x19b4379456b8ad6 0x1d5e15282748cdb 0xe143c7c07f013d 0x235e0bb88d89067) (w 0x145436082c30c96 0x1b6c26d84bf0ba2 0x1aac37986f70cda 0x1bcc33686db11ca))))) (q (q (q (q (w 0x239623984c291b3 0x12fa003c0070d81 0xb0c00342eb85d6 0x2364355866d0db6) (w 0x6cc3c2862c800f 0x236430681a70336 0xfd4215462d8de6 0xe9a47dc1710f0b)) (q (w 0x11cc37948fd862a 0x32447b86dc91ff 0x136c46c860d015e 0x1b6c37b86ab0d26) (w 0xa0247bc6f30cda 0x17b43168127019e 0x238c18e805106ee 0x236430682e505ce))) (q (q (w 0x15bc2e8855304c6 0x1b6c26d84bd0b9e 0x1bdc35586930cda 0x192a172c8f70de6) (w 0x1b5c3ac839d000e 0x13e42c082e50766 0x171c2e2855f0aa6 0xba417384bd0ba2)) (q (w 0x1a4c26d88d90c1a 0x19b436d86f70d56 0xafc003c8ff0de6 0x17b6119849485cb) (w 0x1bcc26e82e50d81 0x183602388bc85cb 0xbae34982eb0de5 0xbaa316c1b704a5)))) (q (q (q (w 0xb9637b86df05ca 0x1142175c52503c9 0xa9416b464b88ce 0xca41bd84908cdb) (w 0x1aae3a882828923 0x44e19181130859 0x1ca236fc18f0f21 0x1d44140475988ce)) (q (w 0x16042a680e10f23 0xa3e147821491b3 0x225639880171129 0x2352471c4e10855) (w 0xf8444a48d582da 0x18bc13b48f787d2 0xddc0bd842c8c5f 0x209e077882691ff))) (q (q (w 0x135a480c53909de 0x1dec1568275043e 0x83415a49038e9a 0x70c3ab420d8406) (w 0x214c08b42b5837e 0x214e44281168eaf 0x20fa442c2a90df1 0x1a0a41fc5d10a62)) (q (w 0x136c33486750c5a 0x6f633e81bd09ba 0x1302316c0630239 0x23440e04675907e) (w 0x19f63c984948383 0x1a1c23981c10981 0x2044033824e8383 0x7f40fc84731072)))))))) (q (q (q (q (q (q (q (w 0x6f425f85d10a62 0x199434386690512 0x2f4283853f0382 0x9e413a8295055e) (w 0x2c002810d056a 0x70c330877b037e 0x1a1c2398674800b 0x1e12002c0050c06)) (q (w 0x1ff4343400b82ee 0x12fa002c0050b8e 0x2bc3e441bd89b6 0x70627084be837f) (w 0x1a2a0e1c33b07b5 0x154c3ce4005800a 0x10f20fec5d103f3 0xe4a127c1b5070e))) (q (q (w 0xc5215ac15b006a 0x1fd2283c4d9092e 0x1184421453f88c2 0x17960b785e48c07) (w 0x91a2d0c4610b41 0xcc4248424782f2 0x16a60c485a88923 0x65a330c21910b9)) (q (w 0x136c45641978652 0x19a6232880c8ccb 0x1c6233ac33b0f2d 0x1dd2341c46908de) (w 0x7342254687839a 0x1a2e23088df0882 0x127438cc40d09b1 0x1b6636c84c08f27)))) (q (q (q (w 0x112a0fcc1dd03f1 0x7cc0fc85a3062e 0x11040ee846508aa 0x11960e98278862f) (w 0x168e0ef805503e5 0x1aae2a685810d55 0x1e5e1c780d50741 0xc0c22847c98606)) (q (w 0xed412747f58882 0x3541cf480d8812 0x20e6458842e9023 0x2344140483f8976) (w 0xff2421c0d90982 0xe821fec5350b1e 0x9ac141458f8606 0xddc41f485d81ce))) (q (q (w 0x22c60b88664915b 0x1cf2439c8730975 0x61c31148df89b6 0x5ec2f049058bc6) (w 0x1702482c90502e2 0x17dc00e80170042 0x242620483ae920f 0xf9e1c083e70875)) (q (w 0x12fa2eac59f0ba9 0x8ac14745c98b92 0x14240ab81590476 0x36c1fc839e8457) (w 0x36c0ba811a8477 0x10b419d842a851f 0x1426002854a87f3 0x3a271c00509c5))))) (q (q (q (q (w 0x14273400f800a 0x13c600284f089cf 0x13ba274c00509d1 0x1429c44ef800a) (w 0x14ee002853a8a73 0x13b229bc0050a6d 0x1410044ed800a 0x152e00286f08403)) (q (w 0x21fa28dc0050a35 0x1429e46f1800a 0x207e002881e8a7b 0x202a430c00510c1) (w 0x14451480b800a 0x228e00288ca90ff 0x2402317c0050c5d 0xdc428d4005800a))) (q (q (w 0x187c1d987069197 0x30406386f49203 0x1acc23086b49217 0x16362a0858c921b) (w 0x13bc29c41c38386 0x244627485b4921f 0xc72489c1cd0df9 0x223a48ac37105fe)) (q (w 0xac43ea488f8312 0x245e46884c08fab 0xb0c30487550c01 0x73413c4919857e) (w 0x247627084c29237 0xf66299858b07b1 0x1b4404807b0129 0x3c627380f08b17)))) (q (q (q (w 0x247e1f983ef0ae9 0xa02490c891002d 0x1172491c26301c2 0xb0c32c492583aa) (w 0x249e15f86b90eaa 0x1c72494c46f0e39 0x14c40fb892b839a 0x7da496c4c10ba2)) (q (w 0x24c6298892f839a 0x97448380671259 0xcb412089290e62 0x24a639a83330662) (w 0x120c22d804f08b1 0x24a649486a088b3 0x22a2496c1dd0f39 0x13042e8855303ba))) (q (q (w 0x24ce0b9811a9153 0x24d62a4851311a9 0x12e249bc1cd0d41 0x39c1cf4939871e) (w 0x3e4061812a9277 0x120c1c384a0927b 0x97c13084a18902 0x24fe494820f0412)) (q (w 0x157c16c817d0cb1 0x11cc26185d10596 0x24a436784e10482 0x116c22c81eb1283) (w 0x1c4410787350906 0x30417741eb927e 0x31e0d38127018e 0x1c4427081890ff1)))))) (q (q (q (q (q (w 0x117c12f8241101a 0x82413081eb0e6a 0x116649486cf041e 0x1c440fb88151239) (w 0x144350880d039a 0x40c22c863b018e 0x117c12f82410d02 0x82413087350e3a)) (q (w 0x7ac49486cf041e 0x24c42e844598622 0x90427084c30d42 0x1a0638e89290d9e) (w 0x1c443fcc4091121 0x186c0348681101b 0x7ac39a845f08b2 0x11641d2889088b3))) (q (q (w 0x116649b81f0874b 0x138426185d10a62 0x1c7449486cf0482 0xe9422e81d5101a) (w 0x7ac39a845f0906 0x1a061528738874b 0x12dc1ce83ed1121 0x24dc350868104ea)) (q (w 0x1c7449486cf05fa 0x75422c480d8e06 0x13e42c0880d08ba 0x13042e885c50a62) (w 0x117c1208483074a 0x7ae0f587350e3a 0x98c0e6868104e9 0x23e42e884f90d42)))) (q (q (q (w 0x1c7439a81eb0d72 0x10ea0f5c9290d9e 0x207446743a587ca 0x16042e8855301c2) (w 0x99c28444598b8a 0x72c13a480d84ca 0x139c18180f2902b 0x57425a826b08aa)) (q (w 0x83c167828504fe 0x1c9c49486e90426 0x1f5a079c6b903d6 0x1a407942138606) (w 0x16940fa805900c2 0x17140ee85530a62 0x250426186b90ba2 0x7ac39384690482))) (q (q (w 0x984250871109c2 0x1b3c107820904be 0xb62079c7351252 0x20d413f4209831e) (w 0x3cc0f58474841f 0xeac45b812681e7 0x12e027804a83d7 0x13e2c085a50425)) (q (w 0x4a2109c27305b5 0x1ac096425f8192 0x9ce0e6827484c3 0x76c0b6802d103d) (w 0xa1408d8119064a 0x14542b788131052 0x3642e885cf0aa6 0x1a435c865911f2))))) (q (q (q (q (w 0x1ba438e82bf0586 0xdbc251845f0e6a 0x3cc2408483094e 0x1c9e1e784288943) (w 0x9d23ebc8710645 0x1284367481d84ca 0x2182250c7310c36 0x19844874835805a)) (q (w 0x22de27685aa90c3 0x7da47cc6f105b5 0xde248ec1c90492 0xc2c29f43798afa) (w 0xe1c2fb41df83be 0x15f60c7818b0e22 0x13741c388eb0bed 0x120c253857d0e6a))) (q (q (w 0x17442af80f30902 0xf4c1ae85749253 0x1c44217842d079e 0x28c01684e91252) (w 0xc9408d811d0082 0x15bc2cc885b00d2 0x130c2e885cf0a2a 0x1cd426e86e908ee)) (q (w 0x15f41b784a308be 0x3cc2408483094e 0x10630d84a10e62 0xdd4192833f085d) (w 0x1060208738864b 0x11de29b81db09d1 0x128626283bd09a1 0x128e06a80df09e1)))) (q (q (q (w 0x15f6263829d09a5 0x107a30dc027103d 0xccc19888910596 0x1ba60c7866c883f) (w 0xe4a448c30509d1 0xe1c25349298066 0x120c12687310bee 0xa9416a80f30902)) (q (w 0x137425e85d10abe 0x1a8436787390e6a 0x245c49345f78e22 0x1a842fb8735122f) (w 0x17dc3fc87028bef 0x11cc39a45f78e22 0x1b922fbc5f70e23 0x12b422946e5849a))) (q (q (w 0xe54210841e88a7 0xf3c465441f8bee 0xf4c1ba842e8ff3 0x3b43a886ac9197) (w 0x157c16a492787ea 0x24c639a84c10ba2 0x1e7249bc0ef09d1 0x98c13a893103da)) (q (w 0x13042e884f90aa6 0x1384350841f0d72 0x1b3c34085f70e6a 0x245c350441f8d42) (w 0x196220fc41f0e6a 0x104375817d001a 0x107c38185f709c2 0x9d232cc6cf0e6a))))))) (q (q (q (q (q (q (w 0x13e416a879d03da 0x9d20f6c55f0aa6 0x245e13184f91256 0x1ae448b85d10981) (w 0x1cd43508659057e 0x1b3c34086a08cb3 0x1a1c38e46818cb2 0x1b3e3508735015e)) (q (w 0x10a41b784a70e61 0x18ec0d482b5079a 0x1ae43678739055e 0x130c2e78599057e) (w 0x17dc07984810906 0x1a843408659052a 0x107c38183b30e6a 0x136c39c40f38082))) (q (q (w 0x3ce2fb873501e6 0xea212fc1a904bd 0x107c38180410766 0x1552240c0f307da) (w 0x120408080f91242 0x107c38180f307da 0x1041998331065a 0x37c08c40418e22)) (q (w 0x3bc27840f380aa 0x13c418583a0865b 0xb2c32d430b8946 0xcce20888dc8663) (w 0x7cc0fb822f03c9 0x10e02181f2883f 0x1912240c4c709a5 0x155634784838596)))) (q (q (q (w 0x14da136c4ef04d9 0xafc35f42eb85d6 0x9c01581f68bef 0x11fc23e84fa8c77) (w 0x148e291841e8cb3 0x9ea340c2450a6d 0x194a350c1c70542 0x1b3e35986b98596)) (q (w 0x1043be82bf0cd5 0x92e12586808e07 0x792340c29d1039 0xbfc18183270a52) (w 0x10e01e804283cb 0xe8401f803903e5 0xafc36440398086 0xc1402c83208087))) (q (q (w 0xae602082b880b3 0xac210ac0410429 0x10415d42b18082 0xb3602082cc8577) (w 0x94a294c0410ef9 0x10400b42538082 0xade02082b6802f 0x2022388c0410fa1)) (q (w 0x10400e471d8082 0x860208020803b 0x2222361c0410d85 0x1043ec47318082) (w 0x8ae020822a8e6b 0x162a39cc0410fa9 0xb0c34840418082 0x3c23bec6450b17))))) (q (q (q (q (w 0x18ca078c2e50146 0x16f2319c1a9036e 0xafc2c447d1802e 0x1f66010857a8fab) (w 0xd761ae83590639 0x2026010801d0fa1 0x20762e885530ea9 0x7c00a801b0fa9)) (q (w 0x6760ce876a9113 0x1dae00b801d0fb1 0x1f6614b82a10a71 0x192246ac0db11a9) (w 0x1d5a48bc19d032a 0x18aa490c0db02da 0x1362495c1b70356 0x4e4115436b86d6))) (q (q (w 0x15ce26285728457 0x8ae00f80f50455 0xc72498c37b0875 0x3ec37a493f8676) (w 0xe0c33840f581ea 0x160c467437d86fa 0x160e1c3843e8707 0x247a20bc4170ce1)) (q (w 0x1034338494189d2 0x107420b49438806 0x107603285e6882f 0x122a4a2c7b1022d) (w 0xdec33848b7916e 0x25261c0843e928f 0x55a4a5c175022d 0xac4170413b8276)))) (q (q (q (w 0xc4c22e494d8352 0x252e06d894a8627 0x196a3f5c3770fd5 0x1ec408c494f857a) (w 0x254e237867892a3 0x9ea4aac46f0c29 0x11bc36449578f62 0x256e27787d892b3)) (q (w 0x9d202ac0550235 0xecc45c495d838e 0x245e0a289169173 0xcca49ec3b31279) (w 0xe3411d41a38346 0xcce26f888e8477 0x102447c1b10e69 0x2dc4904041802a))) (q (q (w 0xc5e0e683169243 0x1fd20f2c30503c9 0x6cc02047f588c6 0x1ba626f86e88083) (w 0x792060c0c10455 0x62c31641e585ce 0x169429783168457 0xfae1f584548c5b)) (q (w 0x16124afc1cb04f1 0xe0e0708383096a 0x100c36180210fa1 0x212408b46c3881a) (w 0x19e4230867a8fa3 0x71424b845a92c3 0x258e201889488b7 0x10b24b2c4710d35)))))) (q (q (q (q (q (w 0x251413c49678636 0x17524a2c26701aa 0x215408e45d58ef6 0x25a6034885588e6) (w 0x4624b5c2970de1 0x72c20f496d80d2 0x1e4066815a92df 0x25ce28a87be92e3)) (q (w 0x25d614d82ab0a71 0x74c23282f50eed 0x25de1a382fa8eef 0x16f24bcc26504ed) (w 0x86416d40c5818a 0x248a150c2a104f6 0x6bc46e497b8a9a 0x25fe12681f692fb))) (q (q (w 0x1baa4c0c2f10c1d 0xba41ce4983831e 0xc143a342e785ce 0x139c29142e980ae) (w 0x148e0b5811a89cf 0x1524c2c3390641 0x37c174405581be 0x261e0ed881e85d3)) (q (w 0x7da002c1c70009 0x62c3d442138426 0x1c13180049313 0x3842e5400584fa) (w 0x157c29882128b97 0x138c28180bc8427 0x3ac2a544e385ca 0xe3c49d40eb89d2)))) (q (q (q (w 0x262e145812e9277 0x11224c6c2730e41 0x2bc1c9498f839a 0x183c0df827a9323) (w 0x2cc05d84ee837f 0x1e363c6827a9327 0x9ca4bac99312e9 0x2ec232499384c6)) (q (w 0x265e15f86ba932b 0x13024ccc7030ccd 0x1f8c260499b903a 0x1dec4c647e381da) (w 0x263613187550a9e 0x17142a985810f21 0x11bc3c8c4c10ba2 0x267e03285fa933b))) (q (q (w 0x4724d0c22f0a79 0x255e15180b712ae 0xfaa2a2c5450645 0x12dc2c282830966) (w 0xd341c943838706 0x161615f828c87d7 0x17ba4d1c2bf0d61 0x100c47045ef85e2)) (q (w 0x269e034828e934b 0x112a4d4c1dd0fed 0x26ae23881cf05ea 0xa3a3d4c17f0f51) (w 0x3841c149ad80ca 0xedc0db843e8707 0x7741818382935f 0x2364285828e8707))))) (q (q (q (q (w 0x6040e6895691b3 0x26c612685e492af 0x17421c1c46b0705 0xb2c34741f983f2) (w 0x26d62b286f09367 0xf561ba83d5085d 0x1e124bfc06712fd 0x95410a478582fa)) (q (w 0x26de161865a84ab 0x3962a580e501d5 0x492075c58d07b5 0x174251406b80d6) (w 0xb9c49d832c87b7 0x2d602e80b4865b 0x238a2c6c05d0f7d 0x24da1e8c3ef07a2))) (q (q (w 0x1fd439248e381ce 0x8cc452493788f6 0x1fd43fb88a58a6a 0xc0c22c4937926e) (w 0x2e405884f09373 0x12cc1cb84509377 0xe5c2f68454872f 0x1eb618187ac872f)) (q (w 0x11622b3c4a30acd 0xa8c3a044598dda 0x26f602f888a8e83 0x258a1c7c38f1021) (w 0x28c2714811881a 0x246c4ba827292c7 0x270615f86bc937f 0x1cda3dac60f0f69)))) (q (q (q (w 0x22bc34f49c389ba 0x1d3423f84790e6e 0x270e4e184c30b8e 0x1b324c7c98f0e35) (w 0x1ccc35b82bf1386 0x1c6c23787329387 0xec41d3471b9386 0x1a7c45786cc9387)) (q (w 0x11f423d864a938b 0x11de0eb84768c97 0x122a1a2c34500ed 0x12cc1ce49c78682) (w 0x9d24e4c35b06b2 0xa0a0f8c1f1101a 0x2c405c84771016 0x23b418a49cb84c6))) (q (q (w 0x46c43a8322939b 0x17442e785150ade 0x34406b84f090eb 0x11b437e49cf864e) (w 0x6160c286e493a3 0x178a372c849097d 0x17aa424c18b02ea 0x2126424864902e6)) (q (w 0x1a43e0822f03ed 0x14544b649d3839a 0x18c499496d8ba2 0x27564e887069267) (w 0x275e1b1801d0629 0x1eba203c40711cd 0x9c08b47af87c2 0x20f429b48e78236))))))))) (q (q (q (q (q (q (q (q (w 0xa2444749d9919a 0x2576156895c911f 0x46c01d803d08a9 0x234441b403d8c06) (w 0x243a301c7fb097e 0x239c08d82690076 0x14543018281050a 0x12fc2e885531026)) (q (w 0x180e17783a68077 0xfd426f83d70f45 0x62c3b0416f82de 0x106420988088ec3) (w 0x20de0e2845c8f47 0x1a12468c3b50879 0x116c34249db892e 0x198a4efc67b13bb))) (q (q (w 0x111c33c49e1854a 0x162413f822f0a36 0x8740af86430596 0x12b426282d505ae) (w 0x135c1ce83a10962 0x19bc41e88ab0b92 0x17442a9855f0cfe 0x16042e3874d0b3e)) (q (w 0x1a3426e84bb0b8a 0x6c00f845d05fa 0x57e0e2867b002a 0x17261c683bd0739) (w 0x26d219fc33f127d 0x15fa49fc67f0cde 0x24fc2408485094e 0x17442af82d50482)))) (q (q (q (w 0xcfc4f085c70e9a 0xbf42e485cf0ade 0x16040e2867b08ba 0x137422f84bb0b8a) (w 0x5400f801b0d1a 0x71422e836302be 0x117c34689e10cf6 0x7c2bc89df06aa)) (q (w 0x19cc189801b002a 0x57e00d867b038a 0xb3a0e2c17d0dd5 0x71433b84091172) (w 0x193434684dd13c2 0x15e4108820b001a 0xc4e00d801f002a 0x24fe26e82a90dd5))) (q (q (w 0x277c22f831302bd 0x135a0afc67b13b6 0xc8a189c393079a 0x904252836f03de) (w 0xc0c242857f05aa 0x15bc2e8855f13c2 0x1fd43fb84930b9e 0x119c25d85c50b4a)) (q (w 0x7c00d868d09ba 0x72428d41ef802a 0x12bc262839d06c2 0x7bc26984810892) (w 0x1fd43fb84470466 0xc0c33f866f0882 0x171c3a6859f13c2 0x12ec2e285a50b02))))) (q (q (q (q (w 0x19e434684dd08ce 0x113c262893683df 0x15e423a81ee8903 0x113c00d8015003e) (w 0x7be344860502be 0x40c45c88bf0755 0x111418944a58766 0x78c2a0431385e2)) (q (w 0xefc0538391001e 0x110433f866f0992 0xc0418e400f8b4a 0x131428d80a786b6) (w 0x2144007883d09aa 0x744057831303a6 0x2784223879911de 0xecc33f866f09ba))) (q (q (w 0x1d342cf84f90882 0x15bc2e285a50b8e 0x17442a981e10b9e 0x162413184610982) (w 0x542278587094a 0x15e4346801f0036 0x57c00d801f002a 0xcd2007c6630cf2)) (q (w 0x3a0afc4130832 0x3e302868903de 0x25820e8c4690981 0x7e426041d3889e) (w 0x74e34481d303c7 0xc520f7c3151385 0x74c444430186c6 0x23420e9c663001e)))) (q (q (q (w 0xa2414343138812 0xd6e1e78898850f 0x151a1c8c7d10985 0x243a264c5430c5a) (w 0x76c14e80b90162 0x1f043cc891b12ba 0x19bc29884f913a6 0x98c03481cd0cfe)) (q (w 0x150e1f283928a83 0x42c18081a50fb9 0x10e2316c3a9074e 0xf7421c466f8692) (w 0x7ba344c4010cff 0x19320f7c32f0802 0x7c16582d702ea 0x18b23e8c01b002a))) (q (q (w 0x42a316c409057e 0xe72085c2c3057e 0x150a250c38d0942 0x10044764543876e) (w 0x46c41a811c90a3 0x1d343e28272906b 0x5e416d47c58ef6 0x7743dd4889849a)) (q (w 0x27c1b380949133 0xac245fc1ad012b 0x10541d4425184a2 0x1d9e1528766882b) (w 0x2dc3b780d91269 0xf741f189d691a3 0x21d249ac439087a 0x1edc3e0496180d2)))))) (q (q (q (q (q (w 0xf8400b47b780d2 0xf8c4a449b587d2 0x15c06e884a9293 0x2dc157827a93af) (w 0x50e1e4814293b7 0x2e44efc29d08ed 0x1dbc3cc895d0162 0x98c2a984f90506)) (q (w 0x2796034883493c7 0x22b24f3c47310d5 0xd6428d48ad87ae 0xf541e88333107a) (w 0x12f21e8c3d7107e 0x65406043d590de 0x55c148815a8183 0xf5c0b8842a8523))) (q (q (w 0x136c0c388ac90df 0x22b619c82f6830f 0x132613184c904e5 0x9ea2a1c0c90a85) (w 0x23aa10cc21b0432 0x125c23a48eb82f2 0x12ae1c084a70956 0x13141e2814909a9)) (q (w 0x247c2ba842b071a 0xaf4347414987ae 0x39407786910c8a 0x1a9c34983a30666) (w 0xaa42c54333860a 0x135c1118076878b 0x13f409b83c5029a 0x109c19386450a32)))) (q (q (q (w 0x13a419983ef07ea 0x16042e8851d030e 0x5241eb829f0b8a 0x1d342e7859906e2) (w 0x136c25d87830b8e 0x1de349869f0d4e 0xa428c8137029d 0x245422583270056)) (q (w 0x238434e402985ea 0x10a41f683f30902 0x1da09bc3d70d26 0xa634f86930052) (w 0x1de0a880a50299 0x2a40a7817101e1 0x109c0c1854b1276 0xc004834500ee))) (q (q (w 0xc47d80288007 0xdc40a4832709fa 0x121c24486a3026e 0x135426b84ad098a) (w 0x16942b78599053e 0x14742cf874d0b02 0x171c2e285cf0f06 0x136c0c384bb0ba2)) (q (w 0x1a6c34f86931006 0xd24404400387ae 0x22a004c3c706ca 0x6d42c14029847e) (w 0x40407c85bc80ef 0x3c61bf88088153 0x202209bc1ad1125 0x10040a4c37b0702))))) (q (q (q (q (w 0x20220a6c439087e 0x5343ef814f87c6 0x1f9a0a6c14d07ba 0xec40a64107820e) (w 0x88e06d8644829b 0x1d9211fc2c11299 0x189a199c0cf01b2 0x94415b434582e2)) (q (w 0x1dfc0a642518576 0x1e8c1d442b78d32 0xd964e683088577 0x13a2014c36d0051) (w 0xe9a1b6c05f00ae 0x1b9408d43c78766 0x1a440c7883e8803 0x1a8c00488e08897))) (q (q (w 0x121e3e586f88903 0xc04026808702d1 0xdfc1f08808809b 0x60c0c686270bce) (w 0xdbc239883f0692 0x1341d64087879a 0x5c41d9864501fa 0x5ac24080090c4e)) (q (w 0xdfc40483c907c2 0xdbc239883f0692 0x1360438607079a 0x191407e83b30759) (w 0x179c1c4817b06c6 0x20fc0438607009a 0x241e6836f0842 0x532004c4730692)))) (q (q (q (w 0x2600486990866 0x52418488510601 0x2426d86990862 0x2635184810d4e) (w 0x179c31387af01e1 0x230c0c881890c8a 0xd241e6836f107e 0x1a8c23980090d2e)) (q (w 0x522026c6a709ba 0x1343be408787ba 0x21c34c84db1186 0x1a9c1e6836f0d46) (w 0x2623980090d2e 0x13606d80e10aa9 0x1a92043c3630e95 0x1e8c47040098012))) (q (q (w 0x5361a2842a81e3 0x10e20b4c1490869 0x2192180c43d0012 0x1a4c289856f106a) (w 0x173c0c38065006e 0xeaa184c4db0976 0x47c49443458622 0xc0208fc3b30152)) (q (w 0xecc3f984090242 0x1a9c26d883e8243 0x1a941bb817b08e6 0x1b432283cd0bce) (w 0x47e05480fd023e 0xaec1f683e90299 0x12ec2e785990752 0x1a9c1e6880309b6))))))) (q (q (q (q (q (q (w 0xecc3b1414d8766 0x53608f814d023e 0x1a9c17e84db0dcd 0x5341c982f10756) (w 0x1441d985bd0186 0x11c1d540c39006 0x136c3ca414d8766 0xea435382fd07da)) (q (w 0x179c1bb817b0756 0xecc0a680c300da 0x1a62061c80300a2 0x1d9406181218242) (w 0x30e35283b3072a 0x30e061811f0241 0x69c04f800902b5 0xa543e5824100f2))) (q (q (w 0x13740be81c50ff6 0x137424386268013 0x1a640da898a823f 0x2616880cb0012) (w 0x59c0b183c30269 0x14e428b84ef0106 0x5e412386eb054e 0x47c0a280090bce)) (q (w 0x147c140826904d6 0x1e1c25e85d10aa6 0x9434f869309ba 0x122422440098d1e) (w 0x9ac23b869b0392 0xa0414284b504d2 0x17442e385530b3e 0x9434f8693097a)))) (q (q (q (w 0x40c35288030d1e 0xc02041c0cf0152 0xfc428d40cb8812 0x136c15b86a28243) (w 0x30c1d980090106 0x191408180a9019e 0x1a9c352880301fa 0x20f43b886268013)) (q (w 0x13441108201053e 0x14d426283cf09aa 0x1a7c34984950b66 0xcdc093816b113e) (w 0x17142d285c70e9a 0x1de2041c5cf0b32 0x8cc353808310de 0x30c220875d0a7e))) (q (q (w 0xe543b282bb1006 0xea41f687f30d32 0x241d983ab05fa 0x173c2cc85c50b4a) (w 0x2a61eb86a68107 0x31c31381710856 0x1a7418888ff0bce 0x1d9406186630106)) (q (w 0x1fcc34c83ab072a 0x241d983a907da 0x20e34d85cf0b32 0x20c061c8030985) (w 0x243f986988107 0x136c35340098766 0x2635280830012 0x4ea041c0cd0189))))) (q (q (q (q (w 0x204c4c340c587c2 0xec406540c7850a 0x5dc1618644824f 0x181c0b581270d32) (w 0x2a431341278012 0x181c03285448153 0x6e42f3836f05fa 0x270c18080cf086a)) (q (w 0x241d887f30812 0x4d609386a51006 0x275c1c8861b1095 0xafc085868f0142) (w 0x33c35286070d26 0x51400481271006 0x1a6435286a709b6 0x238435140a1826a))) (q (q (w 0x4ee197810b862a 0x5363ae85ed0a7d 0x16e425d85c50b4a 0xd5418685650d3a) (w 0xbf434d813b1012 0x1a7c34980a1075e 0x1a9435384db1006 0x211a050c1350d32)) (q (w 0x243038803019e 0x1c7404e413b8d4a 0x21d42f3836f035a 0x1a42618309027e) (w 0xc3c02388090796 0x28409d83af0092 0x181c09388030cc6 0x1a9435384db0012)))) (q (q (q (w 0x1e7a04ec1350d32 0x21d42f3836f035a 0x11c03484c30612 0x200c09d83af0092) (w 0x1a9c26d80090c0e 0xca408540478d4a 0x174428a88668093 0x1241d786070976)) (q (w 0x200c004809d008e 0x1a9435384db024e 0x54a023c1350d32 0x20c03780498026) (w 0x97404d809f008a 0xdbc2f381ad00fe 0x1a8c2cc842d1166 0x136c30384bb0b9e))) (q (q (w 0x1e8c20986a50d4e 0x4d434c83ed0836 0x1a940048803024e 0x1a9c1e983cf008e) (w 0xf3409a86990152 0xee10d803a808f 0x13844c187870412 0x63c34f86931006)) (q (w 0x822041c0090c0e 0xdc42b286f109be 0xfb42e78599085a 0x1a7c1e78693066e) (w 0x130c2e8855f10c6 0x137c0c788030f46 0x1a9434884090d32 0x1a9c0048607008e)))))) (q (q (q (q (q (w 0xf341d88168813b 0xbf427540a1813a 0x424041868e8153 0x1a4405483af019e) (w 0x1a940048607008e 0x141c1d740a9813a 0x1454433809d0652 0x1a9c26e84c30ba2)) (q (w 0x1a640c786a51006 0x24303832b0142 0x10da084c0470d22 0x424351410b835e) (w 0x1a6405086a28213 0x1a9c195862707ae 0x63c4f280a8826b 0x173c34c85150ade))) (q (q (w 0x23b426183b10ba2 0x4d40a28109006e 0x1a4c35384dd0d36 0x27435288030d22) (w 0x2a60048607008e 0x174428a818f10cd 0x1a4434c84e10986 0x145446941098c0e)) (q (w 0x1a4427084c30ba2 0x200c0048607008e 0xdc41fb41358d4a 0x35c27485750277) (w 0x1a7c349813501a2 0x130c2e78599031e 0x181c023869109c2 0x4d635288030012)))) (q (q (q (w 0xb2c347880b0105 0x1ebc40483550aea 0xbf44de81350c8a 0x1a7c3498109075e) (w 0x130c2e7856f0152 0x181c023869109c2 0x27435288030012 0x1a6c34c83cf07a6)) (q (w 0x3c40f740838d4e 0x20c1d880a111da 0x20e351809d0152 0x1a94401893f0d4d) (w 0x181c04186270302 0x20e02386910012 0x120a04ec3dd029d 0x202c274868f01ae))) (q (q (w 0xd5c4e440a18d26 0x184405b86308153 0x1ea42f340f18d2e 0x22844564109816e) (w 0xbc10f8445138e 0x4fe2278936826b 0x53e23981750dd5 0x58e06880d709d1)) (q (w 0x3541c784251095 0x59e26085c50b02 0x5a603484730dcd 0x72639d87ff0da1) (w 0x13a20f7c1b9080d 0x1aa05ac0b500aa 0x119c454406b81f6 0x26f40b680c681f7))))) (q (q (q (q (w 0x14542b7811b0232 0x173c2a080690aa6 0x11b417e84c10ba2 0x19ec33c8497106e) (w 0x364342868d01f6 0x6a41f482b4818f 0xea4011815f01f7 0x2bc0678295055e)) (q (w 0x1dbc14087990d1a 0x7342a984f90766 0x13044cd85d10b0e 0x198c22d826308be) (w 0x166c0e9867b0cf2 0x5400f8007018e 0xb0c32186850036 0x31e15f82b90cce))) (q (q (w 0xe920afc6e90cc5 0x104401185c1070e 0x5ac0c0818b059e 0x57c16b87d10cee) (w 0x130c2e8855f13c2 0x19ac34684dd12a6 0x82c1088685001e 0x80600f80150036)) (q (w 0xfe421587f90859 0xb5410e84d28413 0xf8c3384211854e 0x102c083421b87ba) (w 0x1061038040820f 0x1eb210ec1b70625 0x2c44a2421f88d6 0x39617380e48443)))) (q (q (q (w 0x7120e1c33b0385 0xaa40b741c589c2 0x7ae1b481ea82df 0xf2123c82b13b1) (w 0x8dc045403d88c2 0x1cb204bc09f012e 0x11e44e2423788ce 0x31c1008528853f)) (q (w 0x9b432c8326854f 0x37c06a80e10946 0xbbc45e8588856f 0x13141de84d48577) (w 0xb9e157875a859f 0x11da184c40911d9 0x9ac13484b10422 0x102c33787dc8423))) (q (q (w 0xc8c456832084d3 0xc4e202867e861f 0x1e92195c88d0a91 0x1a446c433b84c6) (w 0xe26238892e86af 0xe3e35f88011339 0xeb63cc89750edd 0xf0e08080f90af5)) (q (w 0xc4c2ee837b0ed5 0x1cf40cf83b71292 0xfde03e82cc8793 0x1f32035c19b00d5) (w 0x15d20cdc6f108ee 0xb2c050864507e2 0x112c1ac86930d3e 0x15bc034832505a2)))))))) (q (q (q (q (q (q (q (w 0xebc17e8169005a 0x10ac1f689690146 0x200c26185cf0b32 0x63c35280cf0106) (w 0x13bc0cd40a189be 0x28c050868f01ba 0xbf40b48969005a 0x20f421583ed075e)) (q (w 0x14c43a68599119a 0x17442e385cf0abe 0x1a7c35288030986 0x33c26f818f0d26) (w 0xf6c08e40a18106 0x165c35240a3822e 0x1a9c26d80c281bb 0x5dc3de419b8d4a))) (q (q (w 0x1a3c46b864487b7 0x145430382bf0586 0x144410868e880b 0x191404f8515057e) (w 0x6b4161807d0ba2 0x49c00486070336 0x66e33182b904ba 0x1004135805f09e1)) (q (w 0x1a3c06c884313ae 0x136c3038693057e 0x1a7c1f883270d4a 0x13142ed426b8d26) (w 0x9ac32283ff078a 0x1a8c2f3819b0c4e 0x1a4c34f837506ee 0xd640048803072a)))) (q (q (q (w 0x49c217836f0856 0x374352804709b6 0x1a9c352880309b6 0x3762598396808f) (w 0x1d2432288cf1365 0x136c45a85c50b02 0x49e30383030d4e 0x14d41b683750645)) (q (w 0x49c06e85b30b6a 0x1a4c34f83f307de 0x15bc2d2830308ce 0x17142c087c90b9e) (w 0x181c35384db116a 0x2a41ba88a481bb 0x12cc1c6811308a2 0x3743a183a3009e))) (q (q (w 0x16042d2856f0b32 0x136c45a85c50b9e 0x181c23386930d3e 0xc8a027c6a70606) (w 0x16d429a836d130a 0xc0206ec4950b66 0x47a089c9490d86 0x1a9c0cf86450356)) (q (w 0x200c3bf86990d4a 0xedc180411f8d4a 0xadc1cf41278d32 0x160425784c5098e) (w 0x9ae2c287108337 0x1fcc08980cf0a45 0x1fd434e42b78762 0x26aa180c493092e))))) (q (q (q (q (w 0xf1645183978966 0x36c11d8337073e 0x104420686451012 0x1a7c4d284d907da) (w 0x16042e3859f0d26 0x145415b86970602 0x17142d280690ba2 0x24421ffc6a311ca)) (q (w 0x1f240ef814d137a 0x1a4c1ff869d0dda 0x17142d2858108e2 0xadc34b85cf0ade) (w 0x1a447285d10a2a 0x19d443941df8d46 0x77c352440185e6 0xe8c0d1822283bf))) (q (q (w 0xc8c1b983590bce 0x77c1aa82ff013a 0x16042b782b70d2e 0x17442e285cf0a2a) (w 0x11c435186a511ca 0xbfc42f41df80d2 0x63c20286908447 0x101628a810d0f7a)) (q (w 0x12e41ad8443083d 0x9b4451819b0a4e 0x13c349869f09de 0x16042e88531021a) (w 0x167c3a684010b8a 0x173c2b782230b8e 0x1a40ef86990186 0x24940f9419b88e2)))) (q (q (q (w 0x66a0e7c471039e 0x354070839b0732 0xbf418281cf080a 0x30c2e8853100d2) (w 0x13c34e86a3092e 0x30e0ef8699021a 0x1a642f3809d0345 0x19141aa837106e6)) (q (w 0xe8c1c680db0aea 0x66e349869f073a 0x15d41c6804d0741 0x1a4c34f819b06b2) (w 0xc8c2e285810d46 0x15bc27582f300d2 0x66e23884c10b9e 0x5fc1ac838d06f1))) (q (q (w 0x2fc1d183a10306 0x13a4079805501be 0xc8c179819b0a0a 0x15bc3cb84eb137a) (w 0x17142e785150b02 0x1a4c34f84c10ba2 0xe4a05fc06908e2 0x96c12a40df85f2)) (q (w 0xba4211854482ff 0x66e25184f106da 0x175a0efc47310b5 0x207c4b4425580fa) (w 0x1a640c783d102ce 0x73c0ff883d07fe 0xbf406182ff060a 0x1a7c03480bf123a)))))) (q (q (q (q (q (w 0x1a8c24b846f0d26 0x1a5c35286a709ba 0x30e030888a817f 0x30c03082fd039d) (w 0x1a5c15480028187 0x1ef2001c6a50d4e 0x11c348818f0142 0x181c03482b70d32)) (q (w 0x1a9437280a18012 0x1a9435184e10d4e 0x10d4186809c82cf 0x10240a489c30762) (w 0x1a8c0b38699134a 0x96c47585e682cf 0x123c2e884ab0abe 0x103422f8809097a))) (q (q (w 0x26940a488e10452 0x1a9c26e86a3092e 0x218c10441cf8d4a 0x1fec2af85990486) (w 0x5f41fa85d10b9e 0x13740e786990382 0x1a7c0b386970d4e 0x191435282170d26)) (q (w 0xafc15382cb0d22 0x137435341678d4a 0x114c26841c18d4a 0x1fec245822f0462) (w 0x218c466851b113a 0x1a6a0e7c5650b5e 0x1a5c3498371027e 0x2435383cf07a6)))) (q (q (q (w 0x16942cc8785118a 0x1a9445a85c50b9e 0x181c24180090d2e 0x260e081670d3a) (w 0x10ac041804f0d2d 0x119c26185cf0b32 0x157c0e741ff8d4a 0x16942e3874d0ba2)) (q (w 0xfc435384c30b8a 0xdd41b882cb0c8a 0x1a7c34b8083085e 0x130c2e785990d26) (w 0x1a940c781ff08ce 0x70434c8009021a 0x43402781670d3a 0x1a7435286990012))) (q (q (w 0x2d42ba400982ce 0x13e3e483bd07b2 0x19435181a30bcd 0xfec05486450646) (w 0x1084349869f009e 0x16042e885150012 0xcfc1e685c50b4a 0x15bc04186970606)) (q (w 0x119c0e084c30b9e 0x13e0b3869d0d4a 0x119c2a1893f0c4d 0x179a05ac6a50d4e) (w 0xaa40da82db0122 0xc841b783d9086e 0x2d4178831d06ba 0x1a7c0278607076e))))) (q (q (q (q (w 0xfb400484210d26 0xef41e685d10abe 0x1a5c181833f0d4e 0x130c2e7856f0106) (w 0x1a7435284670382 0x44c351404f82ce 0x19140d186a28123 0x2d60c581750bce)) (q (w 0x5ac04883b70c0e 0x13e00483cd009e 0x24205ac0b50011 0x2405a8607076e) (w 0x49c303409182d6 0x2441f286270302 0x5ac1f680090842 0x1bb44e186968123))) (q (q (w 0x8c422b40b585fa 0x17340a64127845e 0x1fea0c5c4670882 0x130c2e285a5024e) (w 0x16940c5869a824f 0x49c29d85bb0b8a 0x17442af88cd0d3e 0x130c2e3874d107a)) (q (w 0x1a9c04886a508ce 0x2d402781c10d3a 0x13e0b3800907da 0xd5404280a502c9) (w 0xc544c4805706da 0x2334123853909fe 0xe4408d8863024e 0x157c28a851f0e9a)))) (q (q (q (w 0x17442e381750d4e 0x130c067864505fa 0x41c2048309074e 0x200c04188f50762) (w 0x59c34e86930d3e 0x181c02780090382 0x1342e140578d4a 0x13c35281670d3a)) (q (w 0x70402b86970c0e 0x108408f8112809b 0x24351804f876e 0x1f842c74009809a) (w 0xafc348404d916a 0x36c1d140098012 0x3b41fa899c80af 0x1a5c34d82c30c8a))) (q (q (w 0x1a3c34c86a5008e 0xf3c41e40478012 0x100423b85750107 0x494028891d0446) (w 0x24ec274899d019e 0x1d342cf85d10a62 0x15bc2e285810b8e 0x76c26d84bf0b9e)) (q (w 0x247c0288400810b 0x136c06788e3024a 0x84404282810123 0x30c3a685530abe) (w 0x174429885c70b3e 0x136c25f85cf0ade 0x2460488284810b 0x7d419380830de1))))))) (q (q (q (q (q (q (w 0x13bc02882230802 0x33c077832d024a 0x21442e80910d56 0x30c30381950ef2) (w 0xc34e8627017e 0x1a4c34f89a90602 0x171c3a6859f0a62 0x173c2cc856f0b4a)) (q (w 0x1a5c49386450516 0x17442a985150142 0x136c25f85c50b02 0x1a9434c80470d22) (w 0x1a8c34d80090d1e 0xe35286a708e6 0x11e00183b70225 0x2fa027c04f0005))) (q (q (w 0x166434d8069056e 0x173c28a85310e9a 0x137425f85d10b8e 0x181c35286910006) (w 0x2422041c6a7009e 0x384411869705fa 0x9fc14284b5019e 0x17142d286a508d2)) (q (w 0x1a3c0ee85d10aa6 0x137425e80030012 0x1a9c35284690c0e 0x13c34880830d3a) (w 0x2422c868e809f 0x189c28a81088107 0x6c40dc85d10eae 0x32c260833302d6)))) (q (q (q (w 0xc1ca88030762 0x216004868f0d4a 0xc04e84990e31 0x117c20e884a8123) (w 0x1cc4254816b0372 0xdec24c840d0876 0x1a94001804f0cc6 0x129c24782b8813b)) (q (w 0x125c0a488090143 0x13040418731134a 0x24404e80030cc6 0x21434b80e10d4a) (w 0x2594004868f009e 0x181c3bf80468013 0x108402782d10012 0xd1c1c940038006))) (q (q (w 0x1940b9884a8013 0x13e1f2810a808f 0x1a8a032c32f0479 0x75c3d540038006) (w 0x21620687da8107 0x282048c40d1261 0xe0433984970e62 0x16844898002813b)) (q (w 0x29637e84850143 0x17c2050c0a10df9 0x1fc0f884e90496 0x184407880b90b46) (w 0x99c132827b06a6 0x9cc48982f1076e 0x133424480030d16 0x174429884f90142))))) (q (q (q (q (w 0x118436b870103a2 0x27437f80a50dfa 0x13743628381087e 0x19f204ec7050e12) (w 0x111c334835f0fe2 0x14c42cf85a503ea 0x19c2e885c70b8a 0x110423081d103ba)) (q (w 0x237437f86af0be2 0xeec20189a5057e 0x1c0404e80911102 0x137436287050dae) (w 0x220204ec6fd0e12 0x2861bd834907ba 0x1aba052c2af11dd 0xedc15f861111a2))) (q (q (w 0x18c4327840d087a 0xf741f282c31102 0x274050891307c6 0x1c1438484dd0d8a) (w 0x100c479409d8006 0x7f426040a187ba 0x1bec26d8708816b 0x2754425409d813a)) (q (w 0xafc35780d900c6 0xb443c0861102d6 0x6e42f881a50c9e 0x27438484db0df6) (w 0x1b1426e8708813b 0x1034440409d813a 0x34c43f40bf8806 0x3c61d886888197)))) (q (q (q (w 0xac07180e909c5 0x106440d4109912e 0x44e08083448217 0x278a032c41300c9) (w 0xf9421c411f839a 0x17bc1c941258362 0x24e20a4c3cd099e 0xfe4075416584ce)) (q (w 0x59e25888ae81d7 0x2e405888910335 0x1754057814882e7 0x5260e6859f100e) (w 0x6fa0b3c16704ed 0x1f120c5c1cd0ef6 0x8220cdc18b079a 0x218c16d82490486))) (q (q (w 0x28a0dfc3f502fa 0xdc42ba832702e6 0x10ac21683f9079e 0x15419287bf1282) (w 0x66c28685690b2a 0x734110847100d2 0x7061ed865e82e7 0x37a0a1c14302a9)) (q (w 0xe8a06fc017136a 0x15fa077c0ef060a 0x98c0f641558202 0x7b617e831e839f) (w 0x7c624e836308b9 0x26fa0aac1550751 0x154c27c8083104e 0x7f6131827d000e)))))) (q (q (q (q (q (w 0x9f400382ad13bd 0x55407c83a883ff 0x98c0e6876682ab 0x8863cd88ae8423) (w 0x17e2070c0e11135 0x3640e0422386ee 0x1efc3d884648383 0x246a117c0b900be)) (q (w 0x2e402e823192a2 0x63c26f821080bb 0x46c058836c8423 0x8c60348230847b) (w 0x8c43db80b103fd 0x8c613180d902ee 0x1434118877b1325 0x3640bb805d0f7a))) (q (q (w 0x1ec4477405d84c6 0x25441734117822e 0x5b408b4231816e 0x91e16186d0822f) (w 0x9b60d6825d0f1d 0xa1602f80b90231 0x1efa11ac49b0469 0xfcc43442a786da)) (q (w 0xcbc2098364856f 0x13141e7874e85cf 0xbe6043821c85d3 0x25f2180c0b912bd) (w 0x59a186c40307be 0x171a0b3c77b0e9a 0x6641f3431f89ea 0x154c2d2820e8643)))) (q (q (q (w 0x1362107c5d10b8a 0xabc26443258826 0x1c2408386be864f 0x1b4a083c7170cbe) (w 0xf74412432d92b2 0x774107432f87c6 0xacc0a1815a83bb 0x3a41414143840e)) (q (w 0xd2447940e983b6 0x130a103c409043a 0x275425e420f813a 0x1fac37d4283813a) (w 0x138c094802d076e 0x244c34383ad015e 0x13e436b87010dfa 0x2742e7856f0ba2))) (q (q (w 0x384071861108e6 0x1e740eb81db0c9e 0x17442a98753019e 0x98c151889681c3) (w 0x76e1a1848a8253 0x6a43c081870c61 0xfc42b243338d8a 0xcfe217842b06ea)) (q (w 0xf521a2c2a50f15 0x9c23980e10a7a 0x1a040eb80e309c6 0x1e743a980e90ede) (w 0x1c042e8855309f2 0x193c168809d021a 0x1c1a070c70704c6 0x7fc41643538506))))) (q (q (q (q (w 0x1e743a980e308ee 0x3842a9874d0396 0x1c041a985d10b8e 0x1c1c327809d0dae) (w 0x1c1c16180c7042e 0x89c17040e1828a 0x31c07083cd02b6 0x38638480030e0e)) (q (w 0x3a40eb89130759 0x17442a984f90f3a 0x193c36b87010506 0x18c438382630586) (w 0x38600180e103ff 0x174427c891304f1 0xc13189d1097a 0x3840578707013a))) (q (q (w 0xc15981fe81c3 0x38638380c701c2 0x1a042be81cd03b5 0x1d342e884f903f6) (w 0xccc38441db8b8e 0x7fe15f86c483f7 0x129c1b781ed08b9 0x9c226802d090a)) (q (w 0x244c48d83ad09c6 0x7540eb84970dfa 0xa0413f86ff01c6 0x167c2b7892d01d2) (w 0x171c2e7855309f2 0xb7c4e884bd0ba2 0x1c0400180e104c6 0x193c04e810d0dae)))) (q (q (q (w 0x38638386af0586 0x6cc2f881fb0e0d 0x7fc4ea86c501c2 0x20a400140e18e0a) (w 0x274410785d10aa6 0x184435782c30c9e 0x1c1c0ff80e10d8a 0x18a415786be81c3)) (q (w 0xabc1eb84f483db 0x7fe41c84be83f7 0x15605180551375 0x2192051c3e9093d) (w 0x49a107c4c310e2 0xfc3a941278636 0x1dcc3b742278f3a 0x11c4390427f8982))) (w 0xb7e26e88848507 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,52),(2,51509734987502575441508606129532452868),(3,1491011),(4,990910679304741012),(5,106390194929469984247898137),(6,14429708441),(7,12886237208),(11,119860593524869),(12,927837191354343567),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(20,131402243891334),(26,1613965),(28,103374078517964625997496327),(29,174244678587055585865383523461183727411222),(30,7261795921103104352266216754323463),(32,7121222419309793493125),(33,12281741376),(35,4464580457243066155025),(36,544759509646406076895413239941),(37,118761685573767),(38,4722911475055245017110),(39,8302034751047790207121),(42,123622995624126565484593177),(43,12617996332615759814681),(44,1477237858221195271),(46,309517050082244038691221921817),(50,131956832166103),(53,6789117975588439728263),(59,8892344074404938064017),(65,238047958810671),(66,1085491219751624864),(67,118761685917903),(72,1085491220020060320),(74,7637744768020833730696),(75,515045321926098099812703469702),(78,117656402206806),(80,1013430327178698905),(81,7564011834922329342097),(82,11363757329598631878676),(83,108210962388052657274740804),(84,108211478896886720404004943),(85,837758051981418645),(86,968361341395042451),(90,544992733207896102),(95,1013432526067826774),(96,8191345248066774179987),(97,99142838752874940267798533),(98,8080394567646874599564),(99,12953419897),(101,3456759802610970293228846808983953707041480708),(110,446468910588905716490641398001944945172498),(111,8043753306917111496837),(112,14362001472),(114,14648255077280829923332),(116,1396146124410314759),(117,3925105400118437303676543580483546211217047580),(119,1540282755446136839),(120,123709756727456),(121,1261055726097432583),(122,716156463525953656),(125,65289558293558289063157908),(130,7121262956098378498064),(131,558499136123879454),(132,174235373058067010471074708081055658868757),(133,122609976574072),(137,1040450275608043655),(139,148569429399759833485304578068),(143,8782592875431255397996262580232214),(144,17614238573113873849913672600012554271),(146,1013431976446140573),(147,2596448042192792580378623561957385),(148,38688024552124834543542294),(154,59928820097061),(155,8892199941622528712849),(157,12987084341975443570719),(159,886396201694835028218805321794),(161,477897147109524877472645136524),(164,8458299633509956251197262325588021),(166,906280312082334367367880622150),(167,4722911454162711732249),(169,544759509646406076895413289100),(170,8855437073259546484868),(175,11806650362639361253401),(177,14647012049144898576388),(178,15385134050510213914643),(179,1032480683002407260324758986772),(180,576527277455081497),(183,4612122915424360980509),(185,2408654726784508439429656009235161510370869273),(191,1085469776657268881),(194,38690090808144070233530385),(195,4612231011163414175761),(197,126038634235052224560988213),(203,596754806935844924858555269256),(205,1032507279481195829245753393205),(206,869283249036443676),(209,1085491220019667089),(222,206716575621217),(223,479170744340970699508696038867742411423775),(224,84630637102651018246873113),(225,307041169708493862060008423452),(226,4464580493529634537503),(228,16107700353),(231,15975456864322930008117),(232,25233924199),(233,10939588632),(237,113954688304893938291400757),(238,1697914241036107831),(239,1477247203600285721),(240,1396172513025081391),(241,544992736429137973),(242,262470492369517728868474404903),(245,69521204589642911155667092),(246,819740898182479925),(247,8302007728900203356305),(248,127007620456614),(252,207264854499381),(253,126035239624311244400599060),(254,130870131137938629398536221),(255,4722911471757045661728),(256,12886237305),(259,8302007728900069138585),(260,479138842808177588275104622598658365685792),(262,12886450351),(263,38690090808161663426174993),(264,37782658542144952713256985),(265,8782600302465699976346645444075528),(266,102266259734690),(268,1387137825576951828),(269,123709890871416),(270,1013428127618572441),(271,1477237308465381401),(272,63145550654552836931487217932868952100),(273,131951059804241),(275,170427993726983),(276,1085498367650955437),(277,1261043631469527057),(279,3726481021159518445573),(280,37780887443024900887068680),(282,132506990543023),(283,126452159684713),(284,12215181446),(285,1540281106178498585),(286,983009018435173888415909462037),(287,7121271971551219261593),(291,16107429952),(293,1783483730447704081),(295,8892344075504449691793),(296,58337460022472785783922833),(297,72844901921771756960628896),(298,72845455256526777952116878),(303,7969862735736215904406),(304,65288783381669163635449991),(308,8302007728900068868255),(309,7121289978253013090449),(310,72845455400660107969831048),(313,1387164214594281522),(319,4464580470439084851220),(321,983145),(322,1261037034399776773),(323,968380035038994585),(327,10330568530181138620424),(328,66498004403236016451911820),(335,14020390257524848148587),(336,792374717153412948367394471956),(339,983009018435173888415909429253),(344,869298643609600157),(346,8117540273316546453652),(347,12987084341975980826656),(348,12953419938),(349,534855082711522775972787028022),(358,11544051871),(359,14020102025497415475260),(367,4612231011161266708509),(369,80273342496835),(370,67),(371,126458535805143),(372,38690238350587407987343392),(373,262474118076966323544475885574),(374,887298196832829572),(375,896305396087570564),(379,1459221259950268420),(380,8302007728900203356313),(381,13691822212),(384,1387137825643896837),(388,123709555400839),(389,8296352310013454361379438493581316),(390,1085491219952541841),(391,99143871166988697640960004),(393,1013430327178428575),(394,126457663250566),(395,13209201878897367900213),(399,113945981428162204344426516),(400,8892344075503711543453),(402,15973703895),(403,4612149944718035689501),(405,11400231966485950660616),(406,12885762112),(407,1013431426019229760),(408,16107626526),(410,119860593524899),(413,38688024574643933601333268),(415,67299307011736541624104324257204666399),(418,38690238206450776884428832),(427,3468379734762796081177),(436,118761685901462),(437,14899863751),(446,1013429776952729720),(449,56630687752217),(452,1333121018596032520),(455,55011954522105800693629015),(456,38690090808125926412566548),(459,195719848419333),(466,1013431975908999325),(470,6247244621162348395399592877989894),(481,968358042658701436),(482,3969998169230718463291411310382768546126512153),(483,122060220711065),(484,123705729687676),(499,8892344075503711551645),(501,1067474072463057044),(507,729670561345708173),(510,262472306053458110236139733022),(522,986407080079646870),(523,122609238007928),(547,13134644787616005505101),(571,262463237744594294381683556356),(581,1639370194458083372),(582,1639378441399271473),(584,132506722246863),(591,66498484090639526938181777),(592,940937797737395551920573833286),(593,15089828501747556081668),(594,1035946124077375622),(612,463926290983346229),(625,1033125766064871882756),(626,8321933349),(627,49183545467200384353816668648668971012),(628,1787965337157812228),(630,1751958533056086060),(631,1823994134176776196),(632,1842008532686258180),(633,3514711),(635,3514653),(636,3547445),(637,1860053722890649650),(640,3481873),(644,262474420603587145679784525828),(647,3449113),(649,3514649),(650,3547417),(653,262470492037476332793191841836),(656,3350817),(658,3252519),(660,12282331298),(662,3449129),(663,3481897),(664,3547433),(665,14352044320389790793794),(667,1783483730447679532),(668,1819512527466643500),(670,32038895664264827462058000),(672,1072105342360443062519173914649),(673,123708212748441),(678,3383607),(681,3547447),(687,3547457),(688,3252549),(689,3318085),(690,14942340130748496445506),(691,11990775497364351410180),(693,2695489),(694,3481929),(695,3514697),(696,80273342496875),(697,126035128804232467466305562),(698,14610298737421724516418),(699,80273342496868),(700,864771401797632064),(701,80273342496892),(703,131951194325124),(704,3383639),(706,12953526424),(707,963850593599782998),(708,819735405523927094),(710,1261037034869563397),(712,1035908187637710950),(716,3514721),(717,684627416702812184),(719,3416421),(720,544994935452770340),(722,3383655),(723,1589841041568530464),(724,563017030140698653),(731,1008886589873487968),(735,1013430876934512799),(736,657604719426961424),(737,4722911475055714820118),(740,1540282205959020614),(741,819741999438700567),(745,106115087302710),(748,36573843402994766131363872),(750,1013428677374107801),(754,26296534901074886576562205),(763,12953026614),(769,67103352950414751847989380),(774,7969961814377993674887),(775,15385052987364913676341),(786,85766269542453),(790,569520428118590069220159144070),(791,51177427936563469212387987540404125700),(793,869283249036984348),(797,1333122667527708677),(805,1612355194233610310),(806,711649014467035166),(816,940942028977764200924332826669),(818,37783396443450693290033181),(822,11806492736650255704096),(824,119860593524856),(832,1387177408666705956),(833,15436030057),(835,4722911473953585668116),(837,544992186539212853),(842,7268841412844082880644),(848,1387144422915153940),(854,1396163716932059167),(860,12281741342),(871,6711328798),(876,4464580473187864035348),(878,38690090808141321588875284),(879,711652310518341665),(880,1697927432625422368),(884,11806479210458210803737),(885,4722911475603524255776),(887,8302034751047790502041),(888,1819512527936503857),(890,80273342496888),(897,12282331200),(908,15973753039),(909,876598),(915,106390195055573523063595088),(920,132504104607906),(922,72844901903756807286030493),(924,68009198625294443101831325),(928,11806492703664101384221),(929,1540287703718486098),(930,316941969902744220258273493000),(931,28412966809682178847457288),(932,12618009843414641926169),(934,3416445),(935,316950433490362762368091914272),(936,1540282755446104086),(937,170427993726998),(938,1396163716932083743),(940,131956831363177),(943,2029313002487754702856),(944,11806492703664571097105),(947,38690238206449677171458080),(948,4295409694),(949,119860593524860),(950,100063679160374),(951,1387138925356941332),(954,4722911448664683872276),(955,107605761608481291773313029),(957,3416373),(962,106390194929469984248176671),(964,703187724824897537175839735820),(966,1337602078234935316),(968,4464580491881843449878),(969,15503990991),(972,1387141674270367780),(974,170427993727014),(976,10920940921526195453990),(979,1261090910939324424),(983,14698143901),(985,1333121018595950617),(986,2596405951323471168592803027877920),(987,3726481014562448678934),(988,1261038134381191175),(989,1396146124611698710),(990,153933775577110),(992,1333121018595950600),(993,62870636653085369849487502),(994,126035239624313446041354293),(995,7084252354570109820981),(996,1540287703248216083),(999,124825649627337670324174870),(1001,66497856833787026402869393),(1002,869275001425002550),(1003,1697914239492603912),(1004,14905446628856040955950),(1005,8892344075504450134176),(1007,8892344072205848141984),(1009,36573843389496062548303903),(1010,1085491220020134095),(1012,131955757473863),(1013,1477237858892283921),(1014,16107118697),(1015,1080963976730959895),(1018,1612349146651205719),(1019,1612345298226176038),(1021,576527277119373344),(1022,3080313),(1026,8322490473),(1030,262474420603564631530274086916),(1031,106390194929469984516341791),(1032,131956496654540),(1033,170427993497619),(1034,1387141674136125445),(1035,106115086336030),(1036,12952453150),(1038,1697904891965906975),(1042,981897982156210240),(1043,1396163716932059143),(1046,14020102025497213894715),(1047,12953026590),(1048,8322023454),(1049,72845344589573134576918664),(1053,228707009503336),(1056,1004420927289032734),(1057,4464580470438883483673),(1058,105565397712926),(1059,544992731664162838),(1060,864777999537676313),(1061,4464580457792821968904),(1062,122609975918622),(1063,1639378441399312433),(1065,38688024574631287338483732),(1066,4722911436018420973576),(1067,12281937950),(1068,1004420926617862174),(1072,284382278397948935859439868163578059767661796427612164),(1073,11806492736650255753248),(1077,1333122667527831577),(1078,4464580493529634439200),(1081,4722911475604530954248),(1083,105561774301281),(1084,869294795519344656),(1085,72845418376549429549342860),(1086,269902968788186869195566759980),(1089,12281905182),(1091,12952993822),(1092,11806492703664571146257),(1095,72846082535909921343643801),(1098,131956026753228),(1099,38688024574643933400006678),(1100,1396172513025105942),(1105,56826646987983072070380302455355416580),(1107,1013430876934693072),(1109,38690238458679296669671484),(1112,37783396443450693290024989),(1113,12987084341976450146321),(1114,206716776947815),(1115,32947139744644019507281964),(1116,122060220588185),(1117,119687567256963715040862274),(1119,62569032400989367489888392),(1120,8486475169636761649286),(1122,106390194929467234999345183),(1123,55616491367525793297211525),(1124,1540287703718486038),(1125,12987084357369814687776),(1130,10330568523584068886553),(1133,11806492721257092972573),(1135,131950053367905),(1136,16175128798),(1137,14647106643980540108804),(1138,25233981561),(1139,1261025489527685125),(1140,127008090284239),(1141,1441222253865066513),(1142,122060287959175),(1143,1387141674270367764),(1144,11363487112521276694548),(1145,8302034753247350628505),(1146,15101255830),(1147,131956228079773),(1148,1000352270531000332620770263072),(1150,8486502191785355886726),(1151,12987084341976450195473),(1152,119305065381912),(1153,126035239624308495621701677),(1154,711654512695975969),(1155,981897982155816976),(1157,707149264137011320),(1158,1035927977974374454),(1159,262463237744553761983627837444),(1163,725165861937610782),(1164,11437850603996727123992),(1165,1387164214124494868),(1168,36573843357952170841579545),(1169,1396163716932083737),(1173,1013398437112578076),(1174,170431214968885),(1177,1261024939771871249),(1178,8486515705882839933088),(1181,1540282755446136851),(1182,968375085223272584),(1185,123710025072760),(1187,8892344073304957091960),(1188,1085491219751608480),(1189,10330568530181138620436),(1191,131954348843038),(1192,1391626030229389320),(1194,83571004743704),(1195,3726535066004113006600),(1197,2150098845719558045365482201071620),(1198,1387177408264028205),(1200,113949449821378626615246873),(1201,1033125767164584837124),(1203,106390194929471082685792265),(1204,576527274904592404),(1205,14905446628856040955953),(1206,207259619737620),(1207,6004321182859828938084939829657605),(1208,8117414157133615865989),(1209,15975119076206586167301),(1211,14027366532),(1212,1387141674538803220),(1213,1860034478551244825),(1214,8892344075504718160017),(1215,1333122668668682257),(1216,15385471823781741166645),(1222,4427610423846913875999),(1223,13134568228071808974901),(1224,120960776175637),(1225,1387164214594297909),(1226,11363649242107862032389),(1227,16107708470),(1228,94568939257910),(1231,79172890468361),(1232,32038895664264827327799312),(1233,123158255108150),(1234,132506655138011),(1235,1261055728781877273),(1237,195719848542213),(1238,10330568530181138620433),(1239,1013430876397641881),(1240,26296534901074885435695121),(1243,16107708446),(1244,1697913690206429209),(1246,12101532542244747419653),(1248,12952993846),(1249,123709958054086),(1251,1639370194458026028),(1253,65969227100266819955277148344132247573),(1255,2150158270771006118226982751887364),(1257,10920940921526195445785),(1261,11363757328497979400217),(1262,15571148963),(1267,1333132013376667673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2519197,get4 s2519197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2519197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11404580290e31 0x1f4014c7c3013e 0x90430985df070e 0xb540b586df02f2) (w 0x12f42e8855f0dd6 0x180416f85ff09ba 0x184c1c380288483 0x17fc03e816b0dbe)) (q (w 0xe1c0d780288667 0xcfa014c5ff00fa 0x4ec090433f8276 0x90c19f83d30412) (w 0xa416c86130de2 0x23ac2ef817f0666 0x173c14c855f0b32 0x12f416f82410ba2))) (q (q (w 0x182c26e861905ca 0x180416282c9057e 0x181429482170596 0x2b2014c61d12aa) (w 0x11c40cd40ad8272 0x74e0e9867a8243 0x90607c81010de9 0x22a130c1b304c1)) (q (w 0x95c020809f06ce 0x10603681b30406 0x95e35884c90e15 0xa660e6878d0711) (w 0xb1615783d709ad 0x18a42f481870d7d 0xafc35e890d0d62 0x97c0968261036e)))) (q (q (q (w 0x4340e982bb0202 0xa1c15d41d3927a 0x44c0e942878b12 0x9fa0e9c93d050e) (w 0x178213fc723039a 0x16640ce82bb91fe 0x12f436e85cf055e 0x9fe001827f09b6)) (q (w 0x1c3431982af04ad 0x9f4341827f0e2e 0x1cfa12bc1b70006 0x18fc3958721064e) (w 0x23b41f6825704ff 0x97c089800303a6 0x4ac057812d04c2 0x38c14041018202))) (q (q (w 0x272c16180bd0ca2 0xabc27685370a06 0x73436d870f0d02 0x25744c982631236) (w 0x13e42b780c30106 0x17442e785530a62 0x1c5423982630ffa 0x129c1a48008817b)) (q (w 0x2f400140c3891e 0x1c2c38b82bf0d62 0x73411040bd892e 0x4b61da82f88257) (w 0x74e15186e1097d 0x150a015c02b12c5 0x3dc07f80230d2a 0x19440ba861281ef))))) (q (q (q (q (w 0x5d430f40ff8dbe 0x60430f42218cba 0xacc13542578c7e 0x11c31485e9020a) (w 0x174c33380db1242 0xedc304876d0d5e 0x150400141058d7a 0x11cc26085d10aee)) (q (w 0x1702130c2ed0dea 0x80437a41a38346 0x9844cc420185da 0x80416889af0b36) (w 0x8141a583470af6 0xba2100c2fb05da 0x28c2e04261859e 0x173c2b782fb0fd6))) (q (q (w 0x8c0d480c9052a 0x13042e3860f055e 0x15dc23782010b6e 0x1bd42bd800305e2) (w 0x3e176800f0c0a 0x17442af815f0cd5 0x684045415f837a 0x57c12e809f0132)) (q (w 0x1bd426d820f0b82 0x1bc194834f0af6 0xbc42bf82fb12ee 0x8042db82ed0416) (w 0x228a007c00f021a 0x36c1fa823b11ce 0x118c2c8409982ee 0x3c22f857713ba)))) (q (q (q (w 0x11b42bb400f85da 0x2fe20480be82bf 0x231a0d0c47f053d 0x33406f4201834e) (w 0x37e1c2826c819b 0x274a103c3b5040d 0x6b4128420b88e2 0x94623c88b6841f)) (q (w 0x21f2020c0110081 0xa940b3426b88f2 0x536230814c82cf 0xf2002c1cb0009) (w 0x5240cd403d8882 0x6fe26f81be8293 0xb5a06ec47b01b9 0x203a01dc7fb0076))) (q (q (w 0x132c0b2426d879e 0x1fdc406850904ea 0x162424484a50b0e 0x26ac18b85a10d02) (w 0x15ec2b882e3039a 0x596220859f089e 0x171a14fc3d709c5 0x174427c853102ca)) (q (w 0x119c25d85c50b4a 0xc2db857b09b6 0x1f5c25d42c98aee 0x1702167c4db06ee) (w 0x6cc01185b7030e 0x61e2bd81a9036e 0xddc0bd83cd03fd 0x3242db839309b6)))))) (q (q (q (q (q (w 0x5ee007857b0a86 0x3c405f83350c05 0x161c1d982070fbe 0x1f448340bf8afe) (w 0x5ec0a183e107d2 0x164401188e9018e 0x16941c98165055e 0x2bc29884f90242)) (q (w 0x1a1c2e885c70b8a 0x2fc2db84db097e 0x3c2bd800d0c9a 0x61c2c383b3050e) (w 0x66c2e340bf8aee 0x137415284bd0aee 0x161c1d980bf0af2 0x16da05fc4730af6))) (q (q (w 0xedc0168039053e 0x1f1413d84b704ce 0x734139819b0c1e 0x16042bb810d0af6) (w 0x171c2e2853109f2 0x137415284bd0ba2 0x2fc239857b0af2 0x17440fe87d482cb)) (q (w 0x2fc23985710982 0x150c01181650aee 0x8e2007c2c9001e 0x15fc24b845d057e) (w 0x81406340bf85de 0x5940078591017e 0x2182007c6f50006 0x82c1c48681007e)))) (q (q (q (w 0x2fe03481cd0f66 0x25a43de80b10aee 0x13e4298857105c6 0x16342e3874d0b3e) (w 0x11cc26185d10a2a 0x166c37a857b09b6 0x43c08f4165801e 0x19844d0410f8d0e)) (q (w 0x1a40bdc1f703e6 0x13e42cf874d0d02 0x130c2e885c70a62 0x136c2b88473039a) (w 0x5940c686f50af6 0x61e2bb800f0b36 0x5960c3818f02c9 0x171a0c3c00f0b36))) (q (q (w 0x11b40c6c4c30242 0x15ec26e82a50aee 0x61c2db83b10dea 0x7f620488e083ef) (w 0x7fe2bf81870b6e 0x15e40ff83b10c59 0x3c0c385b703ee 0x7de161864c830f)) (q (w 0xa9426e831f097d 0x8ac0d1864c83ff 0x12fc2e885151296 0x166c2bd857f09ba) (w 0x68e0c38587001e 0x166c15e89230b11 0x154c0c38587001e 0x68c1618578840b))))) (q (q (q (q (w 0x57c26041a38dea 0x193406d896d02bf 0x1bd40c385870346 0x228a0d1c00f0b36) (w 0x15c25982ff088e 0x17044be83ed073e 0xb8c06d823b008e 0x166c2bd857f0ae2)) (q (w 0x11b40c38587001e 0x2e42bb81f70457 0x166c0d180b70046 0x16042e3859f001e) (w 0x7de37a815f0b8a 0x15dc11584110c99 0x2dc01180b90876 0x16042e3859f0346))) (q (q (w 0x15e426e84bf0b8a 0x3c2cd857b03ee 0x26b4326422b8dea 0x166c0d781990b82) (w 0x1d842e041af801e 0x157c152857f070e 0x15e426e84bf0ba2 0x3c2cd857b03ee)) (q (w 0x14540d7822b0dea 0x15e426e84bf0ba2 0x68c05b802303ee 0x1bd4007859b0af6) (w 0x19320d1c1870b0e 0x174428a88d5040a 0x2dc0ff857902be 0x68c1e683e50046)))) (q (q (q (w 0x15ec007859b0dea 0x4ea011c1870b0e 0x145426d809902ee 0x16642e285810ba2) (w 0x16da04cc1bd0b9e 0x3c2cd802302ca 0x16ea011c003001f 0x4fc0a6838d0616)) (q (w 0x16043e483030b4a 0x57e01c84e6829b 0x23ba0b2c18103a5 0x11404d4181854a) (w 0x232435a4045813e 0xc403741878d5e 0x4bc01980f68063 0x6dc2a180c904be))) (q (q (w 0x8a019c3b70512 0x79c0f48215027a 0x4030896e81ef 0x139a000c52501ca) (w 0x464133880d007e 0x14540e6891b0eee 0x1a42e3859f09f2 0xfe2e885310f66)) (q (w 0x186058826704f1 0x632097c0bd0d8d 0x4f623782a509ba 0x1cd20c6c0bd0e25) (w 0x2040a141a38512 0x50e46083aa8103 0xa24008860d0201 0x38e071895a8023))))))) (q (q (q (q (q (q (w 0x17442af824305a9 0x137400184bf054a 0x40638a87170d8e 0x1ec02041af831a) (w 0x11a405a89a28083 0x1c540d7870d03b2 0x1dba03dc1010006 0x12016c02f005a)) (q (w 0x154c3ba88ef053a 0x1625f85d109f2 0xbda080c29d12f1 0xc5c38541af8ac2) (w 0x174429882bf0d62 0xc0e885c50b4a 0x1c540c6c18d0e1a 0xbd4244890e837b))) (q (q (w 0x4ac01c868104ce 0x11bc0e682730c1e 0x14c403d870f0db6 0x1d342cf85d109f2) (w 0x12fc2e285810b8e 0x6f436382a509ba 0x1ee38587150e2e 0x1ec25b82730e15)) (q (w 0x137425f85d109f2 0x1c5c0de86c7054a 0x9ea03dc0030e2a 0x75405a412b92a2) (w 0x7cc029853c837b 0xeb405984770f42 0x246c04182ab0536 0x26542988993039a)))) (q (q (q (w 0x2262029c26309f2 0x78c38641d3819e 0x2f64d18003017a 0x1c5a0ecc2c10561) (w 0x78e0c686c709ba 0x79e1fa82bf071d 0x7ce0ae872301c2 0xc0bb80d90f6d)) (q (w 0x12c35f83b30c42 0x117439181d503d2 0x20bc24b81f30622 0x136c41788768097) (w 0x11a43f185f683ab 0x7a6070830307ea 0x4435f81f903a1 0x4600186210766))) (q (q (w 0x13c44f385b10919 0x13e41a0858d00c2 0x17442d085150a62 0x5dc34581d1039a) (w 0xdc37b80110006 0x75439181e90023 0x136c270804b0e5a 0x197a01bc1e310ee)) (q (w 0x38439182c303ce 0x78c26d887709c2 0x50c2a981d283ab 0x12941d985d10d7e) (w 0x1cb400186210ffa 0x20bc0ae81c08287 0x7440a185d10a2a 0x212a0a1c5f70e5a))))) (q (q (q (q (w 0x706239806902ee 0x33432080530e45 0xecc1e185d111d2 0x70400186210982) (w 0x11cc39b86f7019e 0x2bc07d41d1905e 0x264c48d8641052a 0x13e43b5872300a6)) (q (w 0x98c1d985d106d2 0x1bdc00186210982 0x3640e040fb8e6e 0x20bc0e880fb0383) (w 0x125c19282bf0d7e 0x75407dc4730286 0x78c43b84db09c2 0x21c2544037806e))) (q (q (w 0xf0c1d440878932 0xdc46f41438766 0xc2447e403783c6 0x270c1b581d18812) (w 0x74e01b84090762 0x13620eac4750921 0x169439187f50926 0x27411b84c10b8a)) (q (w 0x78e26e872d03a6 0x1904178899111e1 0x252409f81ab014e 0x12dc1c6833707c6) (w 0x1034201839d0ed6 0x1c8c22081e307da 0x13e42c085a50ade 0x13042e885c50b9e)))) (q (q (q (w 0x1cb411b80030606 0x74c04e81c909ba 0x29e1728037076e 0x2ac00989770725) (w 0x20941e582930282 0x10d40d5819f0702 0xedc0e487e50872 0x7541974013806e)) (q (w 0x29c01b81c90026 0x1ff40c585c68027 0x1b2c23386d5055e 0x1b241db89491256) (w 0x1034201832f104a 0x29c01b81c90026 0x26e426040138006 0x137439681d3013a))) (q (q (w 0x1a41478856814f 0x27426085d10a2a 0x137405386bf03a6 0x4c26e82370c42) (w 0xc8c054814c814f 0x1a42b78447137a 0x173c2cf85810b4a 0x119c18185c70b8a)) (q (w 0x1b0436484c10882 0x1b2c30586d508ce 0x74c04e8013014e 0x29e42b86be8027) (w 0x4a055c3b111d1 0x1da09fc1c911c2 0x25fc2fe4077876e 0x18840018077039a)))))) (q (q (q (q (q (w 0x174428a8531134e 0x201439183e30ffa 0x103404e865f0ed6 0x269409f84090822) (w 0x13740e480370026 0xc157818a8283 0xcbc1db89491256 0x13042e386c9104a)) (q (w 0x7244d2840d065a 0xdc09f86d50026 0xbfc1e241d58282 0x36c11d8057073e) (w 0x167c2c081d50c16 0xcdc26085c70b8a 0x192419688250d92 0x1024208840d013a))) (q (q (w 0x4c4d2813f07da 0x1b3436081c9006e 0x81c44a40138282 0xb0c020406580ca) (w 0x81c0aa838b0572 0x1a1409683b5043a 0x4b403240418812 0x18740b5884680cb)) (q (w 0x270c03280cf126a 0x4c20483b111ea 0x772032c0370eb2 0x1ff439486bb0fd2) (w 0x4c15f875900ca 0x2dc3f686d880cb 0x1aec31e8263055e 0x10241d881250e7a)))) (q (q (q (w 0xdc00980410c3a 0xfb43f787908083 0x4c1db88f30b7e 0x4b601b83e30d76) (w 0x4fe35d89230c39 0xf7444a81bd03e1 0x4b440888f3087a 0x1aec09f83b7036e)) (q (w 0x2743fe85d10aa6 0xdc03280130082 0x4c15f800308e6 0x8400e800e8083) (w 0x11d4254400f802e 0x18a2032c37b0932 0x41449083ed024a 0x248c2e58819030e))) (q (q (w 0x17142a985811232 0x27401b84c10ba2 0x27600982c303a6 0x185c32a89330be9) (w 0x2524050800e820b 0x194050c3b7036e 0xdc063809d04b2 0xc23980410026)) (q (w 0xf74201843a813b 0x7400b8022825b 0x123c25340178042 0xedc377401d8702) (w 0x743c980168043 0x269424b80c704b2 0x1040098037013a 0x5a009c013057e))))) (q (q (q (q (w 0xf7400b401d9292 0x844a4843906f6 0x5a010c3b7036e 0x69413483130fbe) (w 0x3c400e40378762 0x228a00ec3b10fbe 0x1d0c25b838d0602 0xc4c20780168083)) (q (w 0x191c4908628813b 0x1ec37d40c78c12 0x4c06c803a80f7 0x1cda01dc27d000e) (w 0x5d401d413f8342 0x21b44b586ea8077 0xec32f41418026 0x127a01dc6d50c42))) (q (q (w 0x38c0e74155834e 0x4c3ce81d70ea6 0x38e131855301d2 0x3a642081770c15) (w 0x1762037c06f012d 0x1aa204bc71702fa 0xafc36a4187902e 0x6f6131895c834b)) (q (w 0x73a0e4c29d1059 0x232c4e741cf854a 0x174428a87bd0276 0x173c2cc817704da) (w 0x1744034897303a7 0x1e9c1d741d582ee 0x18ba0eec2fd0636 0x34402f84ef0fb2)))) (q (q (q (w 0xa841c8885501ae 0x130c2e884f90abe 0x145408e81270026 0x17e00984c30ba2) (w 0x8a093c2a90dc1 0x5600f80150036 0x6e0098189024d 0x191c00fc2a50389)) (q (w 0x1d4c35d41278d52 0x17442a983a9019e 0x4c1d98473097a 0x17442a98752838b) (w 0x73c12341e3897a 0x187418081d30cb6 0x13e439786bb04c6 0x1c00984c30ba2))) (q (q (w 0x1c4c39e81c508e6 0x4c1098968838b 0x75419841e780d2 0x11cc26182e50c3a) (w 0x9f438d88b90026 0x716389873d038a 0x9407180fb0da9 0xecc0a1865f11da)) (q (w 0x960e28737001a 0x1ee406984ef0281 0x1454239818f0f7a 0x23942e884f90602) (w 0x70441882630026 0x23942e880250c42 0x1c00986bf0e6e 0x943a98126804b)))))))) (q (q (q (q (q (q (q (w 0x23942e8855308e6 0xea4067800d0026 0x11d404340d38766 0xae412c88e1062a) (w 0xecc1e388ed01a6 0x185a043c015038a 0x21c30481f911c2 0x21e0e2801311ca)) (q (w 0x5a42ba80bf035d 0x232c13080b106e2 0x25a42c6896103ba 0x11cc152818f0f7a) (w 0x174427c85310a2a 0x16642e3874d0b3e 0x34e00988e50b9e 0x73408f8061017d))) (q (q (w 0x1aa413183010d92 0x167c3a681a101a6 0x17442e3853109f2 0x1c009847311ca) (w 0x43c11780be80c3 0x194c13187531026 0x11cc00381d5030e 0x174427c85310aa6)) (q (w 0x23942e3874d0b3e 0x98c42140078026 0xb0c003871b0cae 0x21c03082d108e6) (w 0xa5c29b4007804a 0x29c009814f02c6 0x16340f382430492 0x1c6c36a818f0f7a)))) (q (q (q (w 0x11cc31082e504fa 0x4c47285d10a2a 0x9600382bf1172 0xa406981d51089) (w 0x94172827d0e36 0x1c45c801311ca 0x73a003c007057e 0x53c32840258026)) (q (w 0x22e416586130026 0x1b1c15280250d62 0x11cc47280bd0ba2 0x71400387170026) (w 0x1bc416c40078006 0x9b4431813b0aca 0x166446585d10abe 0x18600988e50b9e))) (q (q (w 0x1afa043c0bd0e25 0x1c47a80cf0ea6 0x1aa205ec5d10aa6 0x4840f682a5024a) (w 0x12f2069c3b10d66 0x20ea05ec013017a 0x2f4003801301a6 0x33c00981e308e6)) (q (w 0x2f6239800711ea 0x77c0b5836f0879 0x173c28a856f0236 0x34e03488e50ba2) (w 0x190205ec0bd0005 0x17f40b6836f009e 0x15bc499811b03be 0x23942e885cf0a2a))))) (q (q (q (q (w 0x4c310810700d2 0x22e4014404f8842 0x4c02780d3017a 0x23d406783b1072a) (w 0x22e413e89c305fa 0x552003c007017a 0x213c224404f8192 0x9bc13885ad012e)) (q (w 0x110401e84fb09d2 0x2c41e083bf0e46 0x10ac02f81c30172 0x16942cc842d0276) (w 0x17142e785150b3e 0x1cb426185d10b8e 0x5f437b8013046e 0x102438b83ed109a))) (q (q (w 0x1994315403d800e 0x63c074401f803e 0xa544c0872280bf 0x25e064804f0726) (w 0xe4c14a89810e3d 0x18f41d980c9009e 0x199430e8223079a 0x5c1f6842d0856)) (q (w 0x171c00384190826 0x11cc26185cf0b32 0x1c7a05ec73d0026 0x32415a82950316) (w 0x171c003841911ee 0x5ac00984730986 0x196a069c3b3017a 0x34c31e40e382e2)))) (q (q (q (w 0x1c20d80bd01c6 0x75432d40bd8c3a 0xb9439780bd0e7a 0x1c20d80130986) (w 0x5a05ec00308e6 0x1d0204bc3b3012e 0x4c26185d10abe 0x1c8c008872c81a7)) (q (w 0x213436a80fb0096 0x34c3204011800e 0x5f421583cd012e 0x213447f85fd0022) (w 0x104c05e83ed0c42 0x16642e380070832 0x4c23984c30b9e 0xa540cd86c88097))) (q (q (w 0x18400f85eb009e 0x10ac1e6842d06ee 0x4fc1f685cf0b32 0x11cc26185c70e9a) (w 0x1c20c8413002e 0x176200fc3b30026 0x182a027c2a50de2 0x76c0278649003e)) (q (w 0x4fc29985650b56 0x104c00b83370836 0x171c3a682e50832 0x10ac1e7842d06e2) (w 0x11cc26185cf0b32 0x12c00383ed0026 0xd3411a82b0803f 0x3240d48393056a)))))) (q (q (q (q (q (w 0x75c05a404f802a 0x76c31481bd0412 0x18e429985ab057e 0x5c19b83b3009e) (w 0x174427c84190826 0x10b41b8836f0cca 0x166421583cf079a 0x4c23984c30b9e)) (q (w 0x25e05e800707da 0x26c02282c10115 0x9740d6809b80fe 0x7c04b85ff0bbe) (w 0x10b4332836f06ee 0x104c00b841b07da 0xb9405e80070832 0x11cc26185cf0b32))) (q (q (w 0x95200fc04b0026 0xa440a982030032 0xe1403f83e90192 0x5c40be85eb0c56) (w 0x660b5801711fe 0x2104152819b0ca5 0x661f683b30032 0x6600c80ff0c15)) (q (w 0xfa40648009009d 0x18d424281488013 0x24b431b8497094e 0x154c2e381710c52) (w 0x4c23984c30ba2 0x15cc1b8826a809f 0x6f402984291156 0xf5c0fd82c5028e)))) (q (q (q (w 0x188c42c8657055e 0xe1412e82bf009e 0xfb41d98009120a 0x104c00b83370836) (w 0x174427c80070832 0x173c2cc85c70e9a 0xb4400984730986 0x97404d404f817a)) (q (w 0x5c42ef85ff070a 0x64027860111fe 0x1664025801f02d6 0x4c26185c70b9e) (w 0x11cc20d840907da 0x10642098017017a 0x6600182e5000e 0x35c0e6844f09cd))) (q (q (w 0x4401d8723007a 0x1a4086841b109a 0x1ef4298855f05ca 0x2dc2e885150b1a) (w 0x1d3409f89690162 0x11cc00c84c30b8e 0x7e0098007017a 0x74c01dc0bf0ca5)) (q (w 0xb9420d813f003e 0x1d342cf84f90a62 0x14542c687bd0b8e 0x130c4b480b10ba2) (w 0x1c00984730032 0x75406c871a803f 0xf432b803a807b 0x2c400f82d10022))))) (q (q (q (q (w 0x106c4b487bd0b1a 0x145417280bd000e 0x167c2e884f90a62 0x6426185c70e9a) (w 0x122008c01308e6 0xfa4022806f0062 0xe1412e80df00fe 0x5dc02f85e30c46)) (q (w 0x43400b816b0306 0x7c0088002803f 0x130c2e785991166 0xfb400980bd0032) (w 0x1c20d84130832 0xa9438b401188e6 0x1c5c0cd870a8033 0x171c1d986c70032))) (q (q (w 0x4c23980030986 0x6600384090022 0x1c20480110319 0x102400886130032) (w 0x2fc38b4019800e 0x46c2c680b10e16 0x1a436d870f12d2 0x174427c85310a2a)) (q (w 0x130c2e3874d0b3e 0x4400984730032 0x1b1a00fc0070812 0x194400f8175010e) (w 0x4423980190836 0x1e00180070812 0xfda008c2a50f8d 0x4243b34019802a)))) (q (q (q (w 0x7e15282630676 0x58a018c23d10a5 0x15d401880d1054e 0x157428785990276) (w 0xa9426f86e90ab6 0x6540f54031831e 0x187c48080c901fa 0x2b4011403b872a)) (q (w 0x44c1b48415019a 0x187c48080c901fa 0x1ccc0184023872a 0x844390403d8de6) (w 0x1974024c2cb0d7a 0x5f416b403d807a 0xea025c2a509be 0x1564025865d0046))) (q (q (w 0xbc439084710c1e 0x187c48080c90726 0x18fc1528395007a 0x137c0be801e8077) (w 0xf4c1e7803a803f 0xee39f83cd07ae 0x1a401ec9570e41 0x1f9447081d0809f)) (q (w 0xec41e684090e76 0xee01d871500a7 0x6640488321002d 0x1be0d5801c80bf) (w 0xe0400b89a505cd 0xbda043c8a70fca 0x1744e0402f805e 0x187c399805d8e42))))))) (q (q (q (q (q (q (w 0xec36982c30cba 0x14e02987150e7e 0x3240d481d90569 0x1cfc1eb863f1202) (w 0x4341e683950e2a 0x5401d86d300a6 0x6dc00e873a812f 0x25c01d86d300a6)) (q (w 0xfa41f080168077 0x267c1bb874480a7 0xab429b40978bf6 0x21ec338409b853a) (w 0x14340fd873e815b 0x144c2ae866c816b 0x232c1368030817b 0x2d408e4031831e))) (q (q (w 0x2dc38a818300d2 0xb8205ac63f0c3e 0x6b415c82b30b0a 0x19740bb809704ba) (w 0x1c5430f803b0586 0x1b4c00a80b50e76 0x47405e873e812f 0x187c04b818f00d2)) (q (w 0xb0c36940978e2a 0x72423b875e816b 0x1ef4286874d1206 0x2c405c826301b2) (w 0x1cfc4e0817700d2 0x1ccc01d80b50cba 0x2fe38a86d30de6 0x23e2024c0490e7d)))) (q (q (q (w 0x35c2af84ef10c6 0xa9401887bd0b3a 0x12432e873f017a 0x2fc0c786f30e66) (w 0x187c04b80b90162 0x137c39f40318e2a 0x58412580928093 0x18c039811502c6)) (q (w 0x17432e40638266 0x1c54399873f0586 0x1c5402486d30c3e 0xdf421f40318062) (w 0xec40f780f10436 0xcac477405d8372 0xae2049c2af016e 0x541664097802a))) (q (q (w 0x2fe00a8528817b 0x1cc2066c01504a5 0x5439c40d1802a 0x35e00a888e81a7) (w 0x83a06cc015047d 0x540bf40df802a 0xce00a803281c7 0x3da074c0150345)) (q (w 0x23c0314015802a 0x144c27b814b02a2 0x276c2a385490a02 0x2dc03481cd0532) (w 0x17ec31f8721055e 0x17432e816b0362 0x1ccc01d8037003a 0x1cec39f861f0de6))))) (q (q (q (q (w 0x21a01bc0310da6 0x17601883b107ca 0x2fc0dd825b00c9 0x24c05586bd0596) (w 0x21c00e80cf0436 0xec439f873b11ea 0xb44018863f04ae 0xc630f8069006e)) (q (w 0xc6018805d0e75 0x1af201bc2631235 0x1cc23b405d84fe 0xd441f5406380ea) (w 0xe1404f84a70246 0x18c3e040658366 0x8b404b406380ce 0xe1403282e1094e))) (q (q (w 0x4cc03185fb0366 0x1e240a580710262 0x151c29786f30e66 0xabc4c9854909ee) (w 0x30c04b406382e2 0x197400b8063015e 0x34400688e9064a 0xe544808721092e)) (q (w 0x18fc018810d0076 0x17439f87150e76 0x1b4c15f86d30d7a 0x1740db801c80bb) (w 0x7639d80310da6 0x1c843e2855905ad 0x18fc0c482a30076 0x1c5400e873f09be)))) (q (q (q (w 0xc408188f5003b 0x740fe827f0d7a 0xecc018401d8e76 0x90404080968077) (w 0x6a406481eb01f2 0xc4369803b0586 0x80437a405d803a 0xbc43da406380d6)) (q (w 0x17ec1c98721049a 0x7ac08581a707d2 0x5f435e81031172 0x197426f82a5003e) (w 0x434064800d0e7e 0x17400e81450062 0x1c54395846b0076 0x7e037873a801b))) (q (q (w 0x36018801d001a 0x74018810d0045 0xc943384023801a 0xecc24b88e90012) (w 0x1b4c018801d001a 0x156402540098e76 0x137c15284710336 0xc41d9873f0e42)) (q (w 0x24011865d0e2a 0x2600e8031003e 0xbc274856d00b1 0x4ac13385110396) (w 0x2dc03482310232 0x128a006c561055e 0x64c4ed800d0396 0x2dc08b400d80aa)))))) (q (q (q (q (q (w 0x142c4bd89c0803b 0x5dc06d86d30f7a 0x1c1c05a865d0c3e 0xabc00e401f8012) (w 0x34416080d2803b 0x1af4146801d0c7e 0x1c1c05a865d01b6 0x1cfc39d861f0012)) (q (w 0xafc369801f0e2a 0x2574175401d8da6 0x1d443e0820b060a 0x160429786810746) (w 0x143428585110ef6 0x1c8200fc1cd00d2 0x137c399818f02e6 0x1cfc38383b9054a))) (q (q (w 0x187c00e80090e2a 0x1ebc02f40238de6 0xbe011873b07ca 0x1a400e803d0c7d) (w 0xfb401780318c3e 0x74027861e8077 0x9341c48720807b 0x18fc1f2897d0bf6)) (q (w 0x269c288852f007a 0xfb4034803b0cba 0x187c004873b0e0e 0xba01dc01d0046) (w 0x8e01880230822 0x1d1c181801f0e41 0x88406d89a706ae 0x1c1c39980230cba)))) (q (q (q (w 0x1cfc30f8009003a 0x7630f80690076 0x7e04b82dd0fa5 0x2704004898d0e0d) (w 0x8e36982c30cba 0x138a017c3f5110d 0x24ec077839f072e 0x1dec2cf84f3006e)) (q (w 0x1c84140854f0aa2 0xbc161865d01da 0x1cec07486bd04c6 0x1cfc157863f0352) (w 0x7408680090e0e 0x14a011c0230da6 0x20cc056402f832e 0x324062829104b6))) (q (q (w 0xb44210802f003a 0x124094402f8046 0x11da018c0230312 0xd1410b84c70396) (w 0x39c05e85a90ece 0x1ccc379873f0062 0x12435e82630312 0xb2c01180090e0e)) (q (w 0x19740b7873e8063 0x2438380230062 0x1e6401588968063 0x15343bd88270302) (w 0x98c16b85570ab2 0xc435e873f054a 0x7408680230092 0x14a01dc0090e0e))))) (q (q (q (q (w 0xb1c06080e310f6 0x66064801900c6 0x740368079005d 0x19740c885fb02d6) (w 0x18fc39d802302fa 0xfa40ab402f8062 0x6409c841700fe 0x1ac01780f50dea)) (q (w 0xc431f801d0192 0x6442fd816b0e76 0xa2c01d817d0cba 0xb2c00cc02305a2) (w 0xc615285a6805f 0x16043bd881501c9 0xadc2ab85590aea 0xba401881bf1196))) (q (q (w 0x2018c2a507ea 0x14b41ce87430632 0x155c2ad85750b02 0xba40df88c5056e) (w 0x146a000c2a507ea 0xe74121824905fe 0x164c2af858105b6 0x1d3c1e980010b3a)) (q (w 0xc425884b704ca 0xbc32e83f505d2 0x1ccc379873f054a 0x2438380230092) (w 0x220a000c01904fa 0x8c000801902fa 0x10fc1a389428003 0xc4c4a340198872)))) (q (q (q (w 0x67c1db85dd1292 0xf9400c85428047 0x19744d885fa8033 0x24383819f036a) (w 0xbe0008715003a 0x6dc4a489430041 0x93c2fd4021876e 0x17944a4824d1286)) (q (w 0xedc0048707005e 0x8436980230cba 0x8e00e80010e2a 0x8c31f81ab0031) (w 0x438a801d076e 0x22a00cc73b0d7a 0x89403e87c3008a 0x8e0ad8291041a))) (q (q (w 0x1c5439d80210039 0xedc00e40218002 0x14aa017c0010e2a 0xa8c39083890316) (w 0x1b4c12680670c7e 0x11ac01780218042 0x2fc23a8228805f 0x1cec10d837b0932)) (q (w 0x1c54395802f0032 0x250c127402f8002 0x17ec0da83b71292 0x1c5400e802f0063) (w 0x82017c73b0002 0x438a83b70506 0x10344704021803a 0x438a873b005e))))))))) (q (q (q (q (q (q (q (w 0xbc10d8020805f 0x7401880010e2a 0x8639d80010e2a 0x11ac191856b05a5) (w 0x19c44d2872b0606 0x24421d83e706de 0xe041db843e805f 0x9340bc802f1286)) (q (w 0x1cfc152870700ce 0x197406b86d30012 0x6ac39d80190596 0x7400087150042) (w 0x11412d80be8013 0x19c403f80231216 0x242fd8387061a 0x740d580d70122))) (q (q (w 0x6439d80210596 0x841f280010e2a 0x10aa000c0010e2a 0x1f6c00b400981d6) (w 0x664a48313013a 0x171200ec23308a9 0x400988e512f6 0x14944b784e88043)) (q (w 0x4442b3830e805f 0x400981648063 0xf600380008077 0x16b2022c021132d) (w 0xd0c24580d5005e 0x1a840b38119007e 0x14542e380f303fe 0x12fc2e884f90a62)))) (q (q (q (w 0x1a400084730026 0x269c198402f8042 0x8435d80450da2 0x1c1425f85d10a2a) (w 0x18740008013007a 0x40038708808b 0x12e00386ae8093 0x13e23c847d131d)) (q (w 0x1afa02ac4b702bd 0x269c32f40599246 0x12402c82cb034a 0x23942e885530a2a) (w 0x193a02cc0010026 0x1c070405d800e 0x94000405f8002 0x18e165805c804b))) (q (q (w 0x23942e880250096 0x402c805f0026 0x4c02f82a5029e 0x262032c0590002) (w 0x1b8c386800b07a6 0x46a005c0130e4a 0x1d241fa817712ce 0x4bc005406b81b6)) (q (w 0x4c0e6817a8017 0x843b4406d8002 0xcdc45d406f80ca 0xfb400b80e500ae) (w 0xf94186897d0122 0x1c943868637020a 0x15e06d823b02ba 0x17a409b82b30ba5))))) (q (q (q (q (w 0x414686a9018e 0x5c03f802280e3 0x21241f283870122 0x1c415f816b0c56) (w 0x15c00589a50042 0x46c08c816b015e 0x36c0358047050a 0x114037815d11aa)) (q (w 0x16042e8851500b2 0x12fc2e785990b8a 0x11cc034801305ca 0x9ca005c0650002) (w 0x2c436781cd00aa 0x684010802f0172 0x2c16882a5134e 0x160423982e500d2))) (q (q (w 0x145429884f90e9a 0x12fc2e885c70b8a 0x4009805900ca 0xa5c13286d88017) (w 0xc1c18740218002 0x32a011c56309de 0x1c02017c26303c2 0x7406e4045800e)) (q (w 0x1f3c259838d06c2 0x169423385c3009a 0x1f2418185cf0ade 0x4c45a85c50b02) (w 0x864435401d8002 0xc040174047838e 0xb2c025402f84c6 0x840ba805d005e)))) (q (q (q (w 0x464023804500be 0x14542a9846712d2 0x22d42e884f90a62 0x400982e50016) (w 0x1ecc011402180d2 0x14c423385090a72 0x22d42e7856f0ba2 0x1a4000801305ca)) (q (w 0x122011c0b10172 0x4c45a85d1004a 0x90c0fa40258002 0x14c423380230a12) (w 0x4c17288b50ba2 0x2c405c80690002 0xa5c0a780628047 0x17c012804b0046))) (q (q (w 0x8e00080450026 0x71c435824900bd 0x14c423380210046 0x4c00588b50ba2) (w 0x91400640218002 0x21ac08082510a42 0x271c09a85b10b5a 0x4c17280a70942)) (q (w 0x3602383390002 0x7fc38b83a50c81 0xff42e4800d0076 0x11c0b58427007e) (w 0x1d34298851512d2 0xfb41b783830b8e 0x13e410f83390082 0x15bc0ef80a90ba2)))))) (q (q (q (q (q (w 0x192c2c084670b9e 0x22d42e285a50606 0x4c172801d01b6 0x534018400d8002) (w 0xce400e800d0172 0xc0c10f81df0152 0x16942b782e50042 0x22d42e285cf0b02)) (q (w 0x4009800b08ce 0xc741a084d68017 0x1842006c37507a6 0x1e000800b000e) (w 0x17442a9800b1231 0x4c23980070976 0x1e005860b0002 0x18544c980290c11))) (q (q (w 0x4c25d85d109f2 0x11cc3108007054a 0x1c9a003c0010016 0x189436e400b87de) (w 0x400980af0192 0xd40ad401d800e 0x9d401582768043 0x21ca011c007021a)) (q (w 0x4009837700b6 0x6cc1fa82ba804b 0x4c003819d0352 0x67c00c40298002) (w 0xfd44584019876e 0x612015c00100f6 0x1c22017c0010026 0x12f42e885530d5a)))) (q (q (q (w 0x98c000803d0026 0x22412a80bc8063 0x17f4051800f06fe 0x7344c9897f052a) (w 0x1c0ca87af0e46 0x742e884f90a62 0x1afc36a80310cbe 0x760008013097a)) (q (w 0x74320862511b5 0x1b542e8855f0e7a 0x760008013097a 0x7403d83c9000d) (w 0xf435f80310cbe 0xf440e80e0803b 0xb440008013097a 0x7635f801d105e))) (q (q (w 0x1b1415289930df9 0xc62e884f9007a 0x4c25e81cf0ba1 0x207401840358002) (w 0x400e8013097a 0x9c012817a8077 0x26c14088e3005a 0x264c01b80830d02)) (q (w 0x14c42a986c9039a 0x174427c82630b3e 0x684018803505ca 0x4c25e85c70e9a) (w 0x138a013c001003a 0x12dc13382f50072 0x734139860f04f6 0x14c42e38007021a))))) (q (q (q (q (w 0x17142c085d109f2 0xc60008013097a 0x1aa4152801b0d66 0xf425e80270d5e) (w 0x6e0008013003a 0xec32480190da1 0x6c03d801d006a 0x1aca013c007007a)) (q (w 0xedc01386a9027a 0xf4003801b00f6 0x8a00dc01d0002 0x13e42a98753044e) (w 0xb4402f402384c6 0x18ec012853c804f 0x39c4718005005a 0xb9414e809b0502))) (q (q (w 0x6f413185310aa6 0x4c25e85d109f2 0x174401180058002 0x20c0008013097a) (w 0x4c25e85d104c6 0x20c00240238002 0x12f42e884f91326 0x1613180010026)) (q (w 0xcf4006839b0851 0x11dc2d887bb0916 0x2cc05d81c909e2 0x2941eb82af058a) (w 0x1d3417280050046 0x173c2cc856f0b8e 0x98c41384f9037a 0x4c25e85d10aa6)))) (q (q (q (w 0x13c16880270002 0x4c25e85c70b3e 0x1d5401340058002 0x12f42e885530036) (w 0x282006c0010026 0x8e1db81b7010a 0x1ec00689b7000e 0xf400e801b000a)) (q (w 0x14a006c6b3000b 0x25c00f807d117e 0x21e431480c901b2 0x14400385e90366) (w 0x1a0400286b700da 0xb4400684f9039a 0x1744298859f0036 0x4c25e85c70e9a))) (q (q (w 0x23fc015801d0002 0x12f42e7859907ea 0x1ec357801d0026 0x205c01e80050002) (w 0x1aec01180050036 0x16002801b000e 0x360c482a30dd5 0x1c0400082e500c1)) (q (w 0x193a00dc17d007a 0xf4002801b0596 0x1ec01e80e10092 0x4f4000401b807a) (w 0x1b1402483b70dfa 0x1c002801b057e 0x14c44bf401b807a 0x400984bd0ba2))))))) (q (q (q (q (q (w 0x5422e401d839a 0x1d0c17e84990e5a 0xe342e4807d001e 0x25c40ad81590776) (w 0x5f409d83cd0012 0x1604172878507ea 0x28c2e785990b8a 0xc414a81a70192)) (q (w 0x1ec391801d0bfa 0x4fc01e8641000e 0x12f42e3874d05a2 0x14000801b0026) (w 0x26002827d014e 0x14c42fe84e512fd 0x400984bd0ba2 0x1cf400483e500ee))) (q (q (w 0x1ae2004c0070c82 0x157c1728031037e 0xa942e785990ba2 0x1401e807b0012) (w 0x171c3a682d1027e 0x4009801b097a 0x25240968016801f 0x643294015810a)) (q (w 0x17442af85f31112 0x1c7c1528013097a 0x400383b7027a 0x5200bc00f0012) (w 0x6ac00b8015870e 0xedc09e86350e3e 0x240008007001e 0x3e01480e88013)))) (q (q (q (w 0xfd447f85f90bd6 0x173c2cc8005000e 0x400d8013097a 0x1b54007873c802f) (w 0x173c2cc8005000e 0x4009801b097a 0xb3c12281e4801f 0xbcc00583890f82)) (q (w 0x1b243f5837700ce 0x14c4002827d0bd6 0x173c2cc856f0ba2 0x12f42e3859f009e) (w 0x2e00080130036 0x253c00380e90009 0x3c00b89170016 0x2e0048005000e))) (q (q (w 0x96c0ad809500a5 0x5ec028870300fa 0x7340188681052a 0x1436a86d10d92) (w 0x1d342e884f90a62 0x171c2cf804f0192 0x4009801b097a 0x1ec00581a7011a)) (q (w 0x3e0048007007a 0x1c14480df0015 0xf403d800f000a 0xa54066863c8017) (w 0xa2401486350062 0x1c03d800b0c56 0x173c2cc8005007a 0x4009801b097a))))) (q (q (q (w 0xa54010400b8012 0xcc00d86c90062 0x14064854307ca 0x24003800b1256) (w 0x2415f862a8017 0x32004c00b000a 0xf403d80090026 0x1f14364400b8002)) (q (w 0x4401e807b07ae 0x12f42e38009028a 0x2c00080130daa 0x52005c005057e) (w 0xbc2fe800d836a 0x1c00583b70012 0x1b5415f8004801f 0x32007c73d001e))) (q (q (w 0x66c01785f3076e 0xabc003800b076e 0x12f42e38009001e 0x1402180010026) (w 0x1c00583b70336 0x171c004800f055e 0x1c7c0008013097a 0x1c00583b70336)) (w 0x171c004800f055e 0x11cc0008013097a 0x30002 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h20 h28 h36 h42 h44 h56 h59 h63 h95 h106 h114 h122 h123 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u31 := (R u95 Z1553 95)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2519197 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 (R Z1059 u5 5) 21),Z2409,Z3919⟩,⟨Z290,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u101 (R u85 Z2736 85) 101),Z4008⟩,⟨Z547,(R u36 Z1771 36),Z3395,Z4127⟩,⟨Z789,Z2051,Z3716,Z789⟩⟩,⟨⟨(R u65 Z32 65),(R u21 Z1085 21),Z2435,(R Z3938 u126 126)⟩,⟨Z406,Z1511,(R Z2906 u128 128),(R Z4045 u90 90)⟩,⟨Z596,(R (R u36 Z1842 36) u44 44),Z3475,(R (R Z4145 u114 114) u124 124)⟩,⟨Z811,(R (R Z2194 u44 44) u59 59),Z3780,Z811⟩⟩,⟨⟨(R u1 Z103 1),Z1182,(R u57 Z2490 57),(R Z3959 u126 126)⟩,⟨Z486,(R u127 (R u95 Z1588 95) 127),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4065⟩,⟨(R Z665 u69 69),(R u37 Z1911 37),Z3560,(R Z665 u69 69)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z2284 37),Z3835,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R Z1230 u84 84),Z2649,(R Z3983 u90 90)⟩,⟨Z522,(R Z1658 u128 128),Z3283,(R Z4088 u114 114)⟩,⟨Z735,(R u37 Z1972 37),Z3620,Z735⟩,⟨Z954,(R u106 Z2362 106),Z3896,Z954⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u85 Z1064 85),(R u127 Z2414 127),Z3924⟩,⟨Z335,Z1426,Z2771,(R Z4012 u124 124)⟩,⟨Z558,Z1784,Z3424,(R Z4131 u126 126)⟩,⟨Z793,(R Z2059 u100 100),Z3737,Z793⟩⟩,⟨⟨(R u1 Z41 1),(R u85 Z1106 85),(R Z2456 u44 44),Z3945⟩,⟨(R u1 Z417 1),Z1516,(R Z2910 u128 128),Z4050⟩,⟨Z614,(R u101 Z1889 101),Z3506,(R Z4150 u56 56)⟩,⟨Z815,(R (R Z2219 u105 105) u123 123),Z3792,Z815⟩⟩,⟨⟨(R u65 Z127 65),(R u20 Z1193 20),(R Z2563 u58 58),Z3966⟩,⟨(R u106 Z498 106),(R u127 (R u95 Z1597 95) 127),Z3166,(R Z4071 u114 114)⟩,⟨Z674,(R u101 Z1933 101),Z3569,Z674⟩,⟨(R u20 Z896 20),(R u101 Z2311 101),Z3860,(R u20 Z896 20)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u57 Z1248 57),(R u20 Z2656 20),Z3987⟩,⟨Z529,(R u37 (R u1 Z1677 1) 37),Z3321,Z4092⟩,⟨Z772,(R u101 Z1995 101),Z3653,Z772⟩,⟨Z982,(R u106 Z2373 106),Z3902,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1069 85),(R u127 Z2418 127),Z3930⟩,⟨Z372,(R u85 Z1481 85),(R (R Z2804 u114 114) u126 126),(R Z4035 u90 90)⟩,⟨Z567,Z1811,Z3436,Z4136⟩,⟨Z797,(R Z2086 u42 42),Z3756,Z797⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1133 21),Z2472,Z3951⟩,⟨Z462,Z1529,(R u57 Z2925 57),Z4056⟩,⟨Z619,(R u101 Z1896 101),Z3515,(R Z4155 u56 56)⟩,⟨Z819,(R u106 Z2250 106),Z3817,Z819⟩⟩,⟨⟨Z141,Z1216,(R Z2615 u59 59),Z3972⟩,⟨Z513,Z1606,(R Z3179 u58 58),(R Z4075 u56 56)⟩,⟨Z697,(R u101 Z1939 101),Z3578,Z697⟩,⟨Z901,Z2333,Z3864,Z901⟩⟩,⟨⟨Z247,Z1296,(R u36 (R u20 Z2663 20) 36),Z3992⟩,⟨Z533,Z1712,Z3327,(R Z4096 u56 56)⟩,⟨Z781,(R u36 Z2016 36),Z3661,Z781⟩,⟨(R (R u20 Z1011 20) u28 28),Z2386,Z3908,(R (R u20 Z1011 20) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1077 21),(R u127 Z2425 127),Z3934⟩,⟨Z402,Z1504,(R u127 Z2840 127),(R Z4041 u90 90)⟩,⟨(R (R Z589 u28 28) u44 44),(R u36 Z1824 36),Z3449,(R Z4141 u114 114)⟩,⟨Z807,Z2185,Z3762,Z807⟩⟩,⟨⟨(R u1 Z90 1),(R u95 (R u85 Z1166 85) 95),(R Z2484 u128 128),Z3955⟩,⟨Z473,(R u127 (R u95 Z1583 95) 127),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4060⟩,⟨Z645,(R u37 Z1906 37),Z3524,(R Z4159 u126 126)⟩,⟨Z823,(R (R Z2274 u100 100) u124 124),Z3824,Z823⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),Z1223,(R (R Z2641 u113 113) u123 123),Z3976⟩,⟨Z518,(R (R Z1631 u28 28) u31 31),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z4084⟩,⟨Z720,(R u37 Z1960 37),Z3615,Z720⟩,⟨(R u20 Z943 20),(R Z2351 u42 42),Z3875,(R u20 Z943 20)⟩⟩,⟨⟨Z284,(R (R Z1312 u28 28) u58 58),(R u37 (R u21 Z2710 21) 37),(R Z4002 u114 114)⟩,⟨Z542,(R u106 Z1756 106),Z3339,(R Z4100 u126 126)⟩,⟨Z785,(R Z2035 u56 56),Z3668,Z785⟩,⟨(R u21 Z1045 21),Z2395,(R Z3914 u56 56),(R u21 Z1045 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1060 85),(R u127 Z2411 127),Z3920⟩,⟨Z305,(R (R Z1365 u28 28) u59 59),(R u101 (R u85 Z2742 85) 101),(R Z4009 u56 56)⟩,⟨Z548,(R u36 Z1773 36),Z3412,Z4128⟩,⟨Z790,Z2052,Z3721,Z790⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1086 21),Z2437,Z3940⟩,⟨(R u1 Z408 1),Z1512,(R Z2907 u128 128),(R (R Z4046 u56 56) u90 90)⟩,⟨Z605,(R (R u36 Z1843 36) u44 44),Z3500,(R (R Z4146 u114 114) u126 126)⟩,⟨Z812,(R (R Z2195 u44 44) u59 59),Z3783,Z812⟩⟩,⟨⟨(R u1 Z104 1),(R u20 Z1187 20),Z2548,Z3962⟩,⟨(R u106 Z489 106),(R u127 (R u95 Z1589 95) 127),(R (R (R Z3077 u28 28) u44 44) u59 59),Z4066⟩,⟨(R Z670 u69 69),(R u37 Z1913 37),Z3563,(R Z670 u69 69)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z2291 37),Z3854,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u20 Z158 20),(R u57 Z1239 57),(R u36 Z2650 36),(R Z3984 u90 90)⟩,⟨Z524,Z1659,Z3317,Z4089⟩,⟨(R Z745 u31 31),(R u101 Z1985 101),Z3635,(R Z745 u31 31)⟩,⟨Z956,(R u106 Z2366 106),Z3897,Z956⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 Z1065 85),Z2415,Z3925⟩,⟨(R Z352 u69 69),(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z2776 u56 56),(R Z4013 u126 126)⟩,⟨Z559,Z1785,Z3432,(R Z4133 u114 114)⟩,⟨Z794,(R Z2060 u100 100),Z3742,Z794⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1110 85),(R Z2458 u44 44),Z3946⟩,⟨(R u65 Z437 65),Z1517,(R Z2911 u128 128),Z4051⟩,⟨Z615,(R u101 Z1891 101),Z3509,(R Z4151 u124 124)⟩,⟨Z816,(R (R Z2220 u105 105) u123 123),Z3810,Z816⟩⟩,⟨⟨(R u65 Z128 65),(R u20 Z1194 20),(R Z2565 u58 58),Z3967⟩,⟨(R u106 Z500 106),(R u127 (R u95 Z1598 95) 127),Z3167,Z4072⟩,⟨Z694,(R u101 Z1936 101),Z3570,Z694⟩,⟨(R u20 Z897 20),(R (R Z2325 u105 105) u125 125),Z3861,(R u20 Z897 20)⟩⟩,⟨⟨Z172,(R u57 Z1251 57),(R u36 (R u20 Z2657 20) 36),Z3988⟩,⟨Z530,(R u37 (R u1 Z1678 1) 37),Z3322,Z4093⟩,⟨Z777,(R u101 Z1996 101),Z3654,Z777⟩,⟨(R Z983 u84 84),(R Z2379 u126 126),Z3903,(R Z983 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1073 85),(R u127 Z2420 127),Z3931⟩,⟨Z378,(R u95 (R u85 Z1487 85) 95),Z2806,(R Z4036 u90 90)⟩,⟨Z570,(R Z1813 u100 100),Z3437,(R Z4137 u56 56)⟩,⟨Z801,(R u106 (R Z2165 u105 105) 106),Z3758,Z801⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1142 21),Z2476,Z3952⟩,⟨Z465,Z1540,(R u57 Z2926 57),(R Z4057 u114 114)⟩,⟨Z621,(R u101 Z1901 101),Z3517,(R Z4156 u124 124)⟩,⟨Z820,(R u106 Z2253 106),Z3820,Z820⟩⟩,⟨⟨(R u20 Z147 20),Z1217,(R Z2616 u59 59),(R Z3973 u114 114)⟩,⟨Z515,(R (R Z1627 u28 28) u31 31),(R Z3180 u58 58),(R Z4076 u124 124)⟩,⟨Z698,Z1957,Z3579,Z698⟩,⟨Z903,Z2343,Z3866,Z903⟩⟩,⟨⟨Z258,Z1305,(R u36 (R u20 Z2667 20) 36),Z3998⟩,⟨Z534,(R u36 Z1724 36),Z3328,(R Z4097 u124 124)⟩,⟨Z782,(R u36 Z2018 36),Z3663,Z782⟩,⟨(R (R u20 Z1013 20) u28 28),Z2387,(R Z3910 u114 114),(R (R u20 Z1013 20) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1078 21),(R u127 Z2427 127),Z3935⟩,⟨Z403,Z1506,(R u127 Z2841 127),(R (R Z4042 u90 90) u114 114)⟩,⟨(R (R Z590 u28 28) u44 44),(R u36 Z1825 36),Z3456,(R Z4142 u114 114)⟩,⟨Z808,Z2188,Z3763,Z808⟩⟩,⟨⟨(R u1 Z91 1),(R u95 (R u85 Z1169 85) 95),(R Z2485 u128 128),Z3956⟩,⟨Z476,(R u95 Z1584 95),(R (R (R Z3073 u44 44) u58 58) u59 59),(R Z4061 u56 56)⟩,⟨Z648,(R u37 Z1907 37),Z3525,(R (R Z4162 u56 56) u124 124)⟩,⟨Z824,Z2276,Z3825,Z824⟩⟩,⟨⟨(R u36 Z154 36),Z1224,(R (R Z2642 u113 113) u123 123),(R Z3977 u56 56)⟩,⟨Z519,(R Z1632 u28 28),Z3276,Z4085⟩,⟨Z723,(R u37 Z1961 37),Z3616,Z723⟩,⟨(R u20 Z944 20),(R Z2354 u42 42),Z3876,(R u20 Z944 20)⟩⟩,⟨⟨Z285,(R (R Z1314 u28 28) u58 58),(R u37 (R u21 Z2716 21) 37),Z4004⟩,⟨Z543,(R (R Z1761 u100 100) u114 114),Z3341,Z4124⟩,⟨Z786,Z2045,Z3670,Z786⟩,⟨(R u21 Z1046 21),Z2400,(R Z3915 u124 124),(R u21 Z1046 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1061 85),Z2412,Z3921⟩,⟨(R Z323 u5 5),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2753,(R Z4010 u56 56)⟩,⟨Z551,(R u36 Z1774 36),Z3415,(R Z4129 u56 56)⟩,⟨Z791,Z2053,Z3722,Z791⟩⟩,⟨⟨Z35,(R u85 Z1104 85),Z2439,Z3942⟩,⟨(R u1 Z411 1),Z1513,Z2908,(R (R Z4047 u90 90) u124 124)⟩,⟨Z612,(R (R u36 Z1844 36) u44 44),Z3501,Z4148⟩,⟨Z813,Z2201,Z3784,Z813⟩⟩,⟨⟨(R u65 Z115 65),(R u20 Z1188 20),Z2560,(R Z3964 u90 90)⟩,⟨(R u106 Z492 106),(R u127 (R u95 Z1592 95) 127),(R u57 Z3111 57),Z4069⟩,⟨Z671,(R u37 Z1915 37),Z3564,Z671⟩,⟨(R u85 (R u65 Z868 65) 85),Z2299,Z3858,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1242 57),(R u20 Z2651 20),Z3985⟩,⟨Z525,(R u37 (R u1 Z1666 1) 37),Z3318,Z4090⟩,⟨Z746,(R u101 Z1986 101),Z3639,Z746⟩,⟨Z962,(R u106 Z2368 106),Z3899,Z962⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u85 Z1066 85),(R u127 Z2416 127),Z3926⟩,⟨Z353,(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z2777 u56 56),(R Z4014 u126 126)⟩,⟨Z565,Z1808,Z3433,Z4134⟩,⟨Z795,(R u57 Z2076 57),Z3746,Z795⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1111 85),(R Z2460 u44 44),Z3947⟩,⟨(R (R Z455 u89 89) u105 105),Z1518,(R u57 Z2923 57),Z4052⟩,⟨Z616,(R u101 Z1892 101),Z3510,(R Z4152 u126 126)⟩,⟨Z817,(R Z2221 u123 123),Z3813,Z817⟩⟩,⟨⟨(R u65 Z129 65),(R u20 Z1199 20),(R Z2567 u58 58),Z3968⟩,⟨(R u106 Z503 106),(R u127 (R u95 Z1599 95) 127),Z3173,Z4073⟩,⟨Z695,(R u101 Z1937 101),Z3572,Z695⟩,⟨(R u20 Z898 20),Z2329,Z3862,(R u20 Z898 20)⟩⟩,⟨⟨Z178,Z1256,(R u36 Z2661 36),Z3989⟩,⟨Z531,(R u101 (R u65 Z1692 65) 101),Z3323,Z4094⟩,⟨Z778,(R u101 Z2000 101),Z3656,Z778⟩,⟨(R u20 Z990 20),Z2382,Z3904,(R u20 Z990 20)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 (R Z1075 u69 69) 85),Z2421,(R Z3932 u114 114)⟩,⟨Z400,Z1500,(R (R Z2830 u56 56) u63 63),(R Z4037 u90 90)⟩,⟨(R Z586 u28 28),(R Z1814 u100 100),Z3439,(R Z4138 u124 124)⟩,⟨Z804,Z2170,Z3759,Z804⟩⟩,⟨⟨(R u65 Z68 65),(R u95 (R u85 Z1157 85) 95),(R Z2482 u128 128),(R Z3953 u114 114)⟩,⟨Z470,(R (R Z1548 u90 90) u126 126),(R u57 Z2927 57),Z4058⟩,⟨(R Z643 u5 5),(R u101 (R Z1904 u69 69) 101),Z3519,(R Z4157 u124 124)⟩,⟨Z821,Z2256,Z3821,Z821⟩⟩,⟨⟨(R u20 Z149 20),Z1218,(R Z2618 u59 59),Z3974⟩,⟨Z516,(R (R Z1628 u28 28) u31 31),(R Z3181 u58 58),(R Z4077 u126 126)⟩,⟨Z718,Z1958,Z3613,Z718⟩,⟨Z936,Z2344,Z3868,Z936⟩⟩,⟨⟨Z261,(R (R Z1310 u28 28) u58 58),(R (R (R (R Z2697 u84 84) u100 100) u114 114) u124 124),Z3999⟩,⟨Z539,(R u36 Z1728 36),Z3331,(R Z4098 u124 124)⟩,⟨Z783,(R u36 Z2022 36),Z3665,Z783⟩,⟨(R (R u20 Z1014 20) u28 28),Z2389,Z3911,(R (R u20 Z1014 20) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1080 21),(R u127 Z2428 127),(R Z3936 u56 56)⟩,⟨Z404,Z1507,(R u127 Z2849 127),(R Z4043 u90 90)⟩,⟨(R (R Z591 u28 28) u44 44),(R (R u36 Z1839 36) u44 44),Z3458,(R Z4143 u114 114)⟩,⟨Z809,(R (R Z2191 u44 44) u59 59),Z3764,Z809⟩⟩,⟨⟨(R u1 Z92 1),(R u95 (R u85 Z1170 85) 95),(R Z2486 u128 128),(R Z3957 u56 56)⟩,⟨(R Z481 u42 42),(R u95 Z1585 95),(R (R (R Z3074 u28 28) u58 58) u59 59),(R Z4062 u124 124)⟩,⟨Z650,(R u37 Z1908 37),Z3545,(R (R Z4163 u56 56) u126 126)⟩,⟨Z830,(R u37 Z2278 37),Z3830,Z830⟩⟩,⟨⟨(R u20 Z155 20),Z1228,(R (R Z2646 u113 113) u123 123),(R Z3978 u124 124)⟩,⟨Z520,(R u95 Z1633 95),Z3277,Z4086⟩,⟨Z724,(R u37 Z1969 37),Z3618,Z724⟩,⟨(R u20 Z945 20),(R u106 Z2356 106),Z3881,(R u20 Z945 20)⟩⟩,⟨⟨Z287,Z1341,(R u37 (R u21 Z2719 21) 37),Z4006⟩,⟨Z545,Z1765,Z3380,(R Z4125 u114 114)⟩,⟨Z787,Z2046,Z3689,Z787⟩,⟨(R u21 Z1049 21),(R Z2406 u63 63),(R Z3916 u126 126),(R u21 Z1049 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1062 85),Z2413,(R Z3923 u90 90)⟩,⟨Z331,(R (R Z1391 u89 89) u123 123),Z2770,(R Z4011 u124 124)⟩,⟨Z557,(R u36 Z1775 36),Z3417,(R Z4130 u124 124)⟩,⟨Z792,Z2057,Z3735,Z792⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1105 85),Z2444,(R Z3944 u90 90)⟩,⟨(R u1 Z415 1),Z1515,(R Z2909 u128 128),(R (R Z4048 u90 90) u126 126)⟩,⟨Z613,(R u37 (R Z1888 u5 5) 37),Z3505,Z4149⟩,⟨Z814,(R (R Z2217 u105 105) u123 123),Z3789,Z814⟩⟩,⟨⟨(R u65 Z118 65),Z1190,(R Z2562 u58 58),Z3965⟩,⟨Z496,(R u127 (R u95 Z1595 95) 127),(R u57 Z3112 57),Z4070⟩,⟨Z672,(R u101 Z1932 101),Z3568,Z672⟩,⟨(R u20 Z894 20),(R u101 Z2304 101),Z3859,(R u20 Z894 20)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u57 Z1245 57),(R u36 Z2655 36),Z3986⟩,⟨Z528,(R u37 (R u1 Z1672 1) 37),Z3319,Z4091⟩,⟨(R Z749 u31 31),(R u101 Z1988 101),Z3641,(R Z749 u31 31)⟩,⟨Z980,Z2370,(R Z3901 u90 90),Z980⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1068 85),Z2417,Z3927⟩,⟨Z369,(R u95 (R u85 Z1475 85) 95),Z2795,(R Z4034 u90 90)⟩,⟨Z566,Z1809,Z3434,Z4135⟩,⟨Z796,(R u57 Z2080 57),Z3752,Z796⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1130 21),(R Z2461 u44 44),Z3948⟩,⟨Z459,Z1519,(R u57 Z2924 57),Z4055⟩,⟨Z617,(R u101 Z1895 101),Z3512,(R Z4154 u56 56)⟩,⟨Z818,(R (R Z2222 u105 105) u123 123),Z3816,Z818⟩⟩,⟨⟨(R u65 Z130 65),(R Z1206 u56 56),Z2594,Z3971⟩,⟨Z512,(R u95 Z1600 95),Z3178,Z4074⟩,⟨Z696,(R u101 Z1938 101),Z3574,Z696⟩,⟨(R u20 Z899 20),Z2332,Z3863,(R u20 Z899 20)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z1294,(R u20 Z2662 20),Z3991⟩,⟨Z532,(R u101 (R u65 Z1698 65) 101),Z3325,(R Z4095 u56 56)⟩,⟨Z780,Z2011,Z3658,Z780⟩,⟨(R u20 Z995 20),Z2383,Z3905,(R u20 Z995 20)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1076,(R u127 Z2424 127),Z3933⟩,⟨Z401,Z1501,(R u127 Z2837 127),(R Z4040 u90 90)⟩,⟨(R (R Z588 u28 28) u44 44),(R u36 Z1822 36),Z3447,(R Z4139 u126 126)⟩,⟨Z805,Z2181,Z3760,Z805⟩⟩,⟨⟨Z88,(R u85 Z1158 85),Z2483,Z3954⟩,⟨Z471,(R u95 Z1580 95),(R u57 Z2928 57),Z4059⟩,⟨(R Z644 u5 5),Z1905,Z3521,(R Z4158 u126 126)⟩,⟨Z822,(R u106 Z2262 106),Z3823,Z822⟩⟩,⟨⟨(R u36 Z150 36),Z1222,(R Z2619 u59 59),Z3975⟩,⟨Z517,(R (R Z1629 u28 28) u31 31),(R Z3184 u58 58),Z4083⟩,⟨Z719,(R u37 Z1959 37),Z3614,Z719⟩,⟨(R u20 Z941 20),Z2345,Z3874,(R u20 Z941 20)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1311 u28 28) u58 58),Z2700,Z4000⟩,⟨Z541,(R Z1737 u42 42),Z3337,(R Z4099 u126 126)⟩,⟨Z784,(R u36 Z2029 36),Z3666,Z784⟩,⟨(R (R u20 Z1015 20) u28 28),Z2391,Z3913,(R (R u20 Z1015 20) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1083 21),Z2430,(R Z3937 u124 124)⟩,⟨Z405,Z1510,Z2855,(R Z4044 u90 90)⟩,⟨Z593,(R u36 Z1841 36),Z3467,(R (R Z4144 u56 56) u114 114)⟩,⟨Z810,(R (R Z2193 u44 44) u59 59),Z3776,Z810⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1171 85),(R Z2487 u128 128),(R Z3958 u124 124)⟩,⟨(R Z484 u42 42),(R u127 (R u95 Z1586 95) 127),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59),(R Z4063 u126 126)⟩,⟨Z654,(R u37 Z1910 37),Z3548,(R (R Z4165 u124 124) u126 126)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z2281 37),Z3833,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u36 Z156 36),(R Z1229 u84 84),Z2647,(R Z3979 u126 126)⟩,⟨Z521,(R u95 Z1637 95),Z3280,(R Z4087 u114 114)⟩,⟨Z731,(R u37 Z1970 37),Z3619,Z731⟩,⟨(R u20 Z946 20),Z2359,Z3895,(R u20 Z946 20)⟩⟩,⟨⟨Z288,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u37 (R u21 Z2720 21) 37),Z4007⟩,⟨Z546,(R u36 Z1770 36),Z3388,Z4126⟩,⟨Z788,Z2047,Z3703,Z788⟩,⟨(R u21 Z1050 21),(R Z2408 u63 63),Z3918,(R u21 Z1050 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
