import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2596744 : Store4 := (node (node (node (node (node (lf 57349) (lf 8855234388183685070992) (lf 16711885015) (lf 2089087)) (node (lf 1543675923) (lf 106115557138605) (lf 14967070935) (lf 3211559)) (node (lf 29139809902597) (lf 127008023044231) (lf 132507057627309) (lf 3244399)) (node (lf 7315365933) (lf 12396644407632502292496) (lf 2023651) (lf 126458199326806))) (node (node (lf 10000343173) (lf 29140413874196) (lf 16846119067) (lf 9445881518900173848766)) (node (lf 5704687637) (lf 12953575611) (lf 9445746397716005191888) (lf 3326269)) (node (lf 6912548903) (lf 118761216049288) (lf 13503584176538181550126) (lf 126453501706256)) (node (lf 3154436111) (lf 1728595) (lf 16980549813) (lf 138555109113976))) (node (node (lf 11208351879) (lf 3355754518) (lf 139103322218715) (lf 141304224686273)) (node (lf 14429642887) (lf 106115691389089) (lf 57731273482279) (lf 3293511)) (node (lf 57727112241189) (lf 3984911095072614285324) (lf 62129856946281) (lf 105564391079976)) (node (lf 1450033) (lf 50583239802948) (lf 1153058410315055288) (lf 1450033))) (node (node (lf 11342585993) (lf 12550824091) (lf 69825498701903) (lf 3293443)) (node (lf 12819112087) (lf 117111747289221) (lf 66528037642343) (lf 3211615)) (node (lf 828755251310133384) (lf 7449731087) (lf 9445818464107209818288) (lf 116561118134336)) (node (lf 97318524493969) (lf 51682885648406) (lf 68726792364093) (lf 97318524493969)))) (node (node (node (lf 1204357) (lf 3959857203) (lf 16711950553) (lf 69827176546398)) (node (lf 10134659219) (lf 864795044787683500) (lf 17114587351) (lf 3162411)) (node (lf 95119098552453) (lf 13356277897) (lf 139104127393965) (lf 3252619)) (node (lf 15906250925) (lf 16174948559) (lf 2056403) (lf 139652339056726))) (node (node (lf 13221666949) (lf 101716973625493) (lf 68725987057755) (lf 141304359002337)) (node (lf 117110136283269) (lf 17114341567) (lf 9445746397715736690848) (lf 3277119)) (node (lf 6912532487) (lf 181425459019852) (lf 140203907735759) (lf 1376296)) (node (lf 4058562945784431820814) (lf 6107619411) (lf 17114800375) (lf 4058562945784431820814))) (node (node (lf 13356032135) (lf 136901614280873) (lf 139103322218701) (lf 141303956119745)) (node (lf 2214764553) (lf 9445602264933595545760) (lf 61029808136231) (lf 3244363)) (node (lf 468400752277372964) (lf 14832738501) (lf 508967238281003056) (lf 126455112319016)) (node (lf 62126769446959) (lf 121510330785989) (lf 8389615707) (lf 62126769446959))) (node (node (lf 11745239183) (lf 68723839311931) (lf 12913288357932669026382) (lf 3326217)) (node (lf 999903581619536014) (lf 47834057990151) (lf 1621357445551800360) (lf 3318163)) (node (lf 483373) (lf 14966972615) (lf 1007699) (lf 131954281152576)) (node (lf 132503030849681) (lf 135804653068487) (lf 68726725247036) (lf 132503030849681)))) (node (node (node (lf 1409359877) (lf 12550840499) (lf 8255152219) (lf 141304358985967)) (node (lf 12013756563) (lf 4362592315) (lf 53332690051105) (lf 3309867)) (node (lf 11342749829) (lf 14027366537) (lf 62129856897103) (lf 3342715)) (node (lf 15906349229) (lf 15101206733) (lf 1728691) (lf 138553498501216))) (node (node (lf 4764803079) (lf 9002857885867424759956) (lf 68725987057741) (lf 141304358969537)) (node (lf 188435) (lf 35738356260897) (lf 1892579) (lf 3178821)) (node (lf 127004935774343) (lf 14631420108) (lf 140203773452463) (lf 1753174)) (node (lf 16040468655) (lf 14698586323) (lf 17114783959) (lf 16040468655))) (node (node (lf 1140924421) (lf 136351858458792) (lf 1135030266232520908) (lf 9482770504547611443392)) (node (lf 2147647496) (lf 1613893) (lf 495453140528185382) (lf 3211601)) (node (lf 101716168335525) (lf 1695823) (lf 132507192107217) (lf 105565196386356)) (node (lf 62126769446957) (lf 9003002018649834406036) (lf 13946306041455445753914) (lf 62126769446957))) (node (node (lf 927837190414786694) (lf 68723839311917) (lf 15101321435) (lf 3244321)) (node (lf 6510092321) (lf 14430101703) (lf 1639378441600868396) (lf 3178857)) (node (lf 1532079) (lf 16040714383) (lf 679987) (lf 117661971955796)) (node (lf 106114751766673) (lf 9076770979996205891734) (lf 141304224522429) (lf 106114751766673)))) (node (node (node (lf 2483200005) (lf 1482805) (lf 14832853203) (lf 9445881521099734106334)) (node (lf 5704425491) (lf 69823350956079) (lf 53332622934048) (lf 3309873)) (node (lf 1368103) (lf 972891882010476680) (lf 69826438291535) (lf 105562780467216)) (node (lf 3288719399) (lf 16175079633) (lf 16712114389) (lf 138553901154406))) (node (node (lf 9597689991) (lf 4228276247) (lf 12839492374438441861196) (lf 141304224751857)) (node (lf 712727) (lf 35738289143840) (lf 134155586797732) (lf 3342661)) (node (lf 126455515504774) (lf 7315529805) (lf 1080995317645164718) (lf 2031736)) (node (lf 12819226767) (lf 14698569875) (lf 1153058410315284696) (lf 12819226767))) (node (node (lf 9731907719) (lf 8254890043) (lf 53332690034775) (lf 3195139)) (node (lf 14698373275) (lf 1745093) (lf 1108016365720846502) (lf 3178845)) (node (lf 101716168319113) (lf 6375989319) (lf 132507057660081) (lf 131953475846196)) (node (lf 62126769446929) (lf 1761367) (lf 17114816731) (lf 62126769446929))) (node (node (lf 7674638247921714299016) (lf 11658900734477227950124) (lf 140202833862863) (lf 3260709)) (node (lf 15100813457) (lf 14430036103) (lf 16175177933) (lf 3178861)) (node (lf 4094042157) (lf 53331750412305) (lf 2007267) (lf 136353669906516)) (node (lf 132504104607913) (lf 14564384981) (lf 9445872513900345000124) (lf 132504104607913))))) (node (node (node (node (lf 155653) (lf 8855301943827497320592) (lf 15101272277) (lf 69827243663423)) (node (lf 3422724115) (lf 139101174472885) (lf 17114587355) (lf 3227943)) (node (lf 1315075283132653572) (lf 1035945575865442438) (lf 16980484301) (lf 3285391)) (node (lf 11879686309) (lf 12396716465226540220432) (lf 2023635) (lf 131955757547606))) (node (node (lf 11074084997) (lf 32988905898004) (lf 9224371956933029675162) (lf 9408965512754617893054)) (node (lf 46732801122309) (lf 140200686117051) (lf 8302034753247350751392) (lf 3162431)) (node (lf 56627600613383) (lf 647245) (lf 140203907735783) (lf 131951059927056)) (node (lf 7449468967) (lf 5839167571) (lf 2007253) (lf 139654620758136))) (node (node (lf 13355835527) (lf 4161060886) (lf 139103053766869) (lf 141304224555201)) (node (lf 2214780949) (lf 106115557171361) (lf 57731273252903) (lf 3342663)) (node (lf 57727649128487) (lf 14027432133) (lf 62129856946257) (lf 116559507521576)) (node (lf 35737416622121) (lf 50583239802900) (lf 1153058410180837560) (lf 35737416622121))) (node (node (lf 112711552835717) (lf 9224227824150620029082) (lf 69825364451415) (lf 3326211)) (node (lf 999887088542466190) (lf 14295801989) (lf 62129454243881) (lf 3244383)) (node (lf 828759099802173576) (lf 14027448519) (lf 1153054011731607728) (lf 117660629778496)) (node (lf 132503030849705) (lf 47834259308566) (lf 68727664902236) (lf 132503030849705)))) (node (node (node (lf 1204359) (lf 3557187603) (lf 1794139) (lf 69827176546366)) (node (lf 10403094675) (lf 1135012671898730676) (lf 17114587343) (lf 3195179)) (node (lf 11611218085) (lf 14564335815) (lf 1135039063399170220) (lf 3187075)) (node (lf 12684992677) (lf 14027448465) (lf 2056371) (lf 126458870415456))) (node (node (lf 13221798021) (lf 103915996881045) (lf 68725718605909) (lf 141304359002305)) (node (lf 98966046916740) (lf 17114325179) (lf 9445746396616225063072) (lf 3309887)) (node (lf 10847144907794660253702) (lf 1695949) (lf 140203907735727) (lf 1474612)) (node (lf 11879702695) (lf 5839151123) (lf 16712130791) (lf 11879702695))) (node (node (lf 1122313) (lf 136902151184553) (lf 139103053717709) (lf 141303419248833)) (node (lf 2147663892) (lf 9445602264933595480224) (lf 495453140528414790) (lf 3260747)) (node (lf 468396903785332744) (lf 15906480325) (lf 508967238012370992) (lf 131952670539816)) (node (lf 35737416605737) (lf 121510330671253) (lf 8389615675) (lf 35737416605737))) (node (node (lf 13892722831) (lf 68723570860085) (lf 12913288357382577635406) (lf 3277077)) (node (lf 1318945) (lf 56630687883271) (lf 1941613) (lf 3342687)) (node (lf 483375) (lf 16040714439) (lf 1007667) (lf 136352327729216)) (node (lf 106114751766697) (lf 9076798002144061571270) (lf 139105067180221) (lf 106114751766697)))) (node (node (node (lf 2483101701) (lf 12148170899) (lf 6376087635) (lf 141304358953199)) (node (lf 14161240211) (lf 69823350956091) (lf 53332689952801) (lf 3326251)) (node (lf 12148121765) (lf 14564237449) (lf 62129856897071) (lf 1179664)) (node (lf 15906218125) (lf 16174948557) (lf 9224480056518695862450) (lf 139653010145376))) (node (node (lf 2617434119) (lf 9002839869819446395028) (lf 68725718556749) (lf 141304358904033)) (node (lf 5838659603) (lf 35738356162593) (lf 134156258132164) (lf 3195205)) (node (lf 127005338427527) (lf 1679437) (lf 131407143362735) (lf 1835104)) (node (lf 12819226791) (lf 14295916691) (lf 16577781975) (lf 12819226791))) (node (node (lf 2751537157) (lf 136352328261800) (lf 1135028616763703500) (lf 9482761497348356702400)) (node (lf 155037179535378) (lf 178125984538628) (lf 127008828350631) (lf 3293521)) (node (lf 101716705222823) (lf 5436465223) (lf 141303419363537) (lf 116560312827956)) (node (lf 35737416572945) (lf 9002984002601856041108) (lf 17114833147) (lf 35737416572945))) (node (node (lf 44533509398537) (lf 68723570810925) (lf 123710025162959) (lf 3293473)) (node (lf 53330676293649) (lf 15503843527) (lf 1639371844329504812) (lf 3211625)) (node (lf 12483674284) (lf 8781650092566125265038) (lf 67076786634802) (lf 123159530176596)) (node (lf 132504104607917) (lf 9076798002144061472918) (lf 139104127525053) (lf 132504104607917)))) (node (node (node (lf 4630683653) (lf 33538661720085) (lf 16846135515) (lf 9445881521099734106302)) (node (lf 46732801122323) (lf 8523341883) (lf 53332622835744) (lf 3178813)) (node (lf 3154452519) (lf 114362498449544) (lf 69826438291503) (lf 116557896908816)) (node (lf 4228259887) (lf 15101206673) (lf 16712114357) (lf 139653412798566))) (node (node (lf 10134560903) (lf 4228177943) (lf 12839492372788973043788) (lf 141304224751841)) (node (lf 5838659603) (lf 292768064666468384) (lf 1099008066618687652) (lf 3211591)) (node (lf 1384489) (lf 6241755205) (lf 1144046262788145326) (lf 2064508)) (node (lf 16040583343) (lf 981902380739747986) (lf 1153058410315284664) (lf 16040583343))) (node (node (lf 11342520455) (lf 4501284810151336230938) (lf 69825498701915) (lf 3227907)) (node (lf 119859250946194) (lf 14295801989) (lf 1071983720075411622) (lf 3277149)) (node (lf 101716705222793) (lf 7449731143) (lf 1153054011731837136) (lf 136351522422836)) (node (lf 91882494649641645491191848) (lf 52232641470535) (lf 17114816699) (lf 91882494649641645491191848))) (node (node (lf 7674638256168252850316) (lf 106115557187765) (lf 15101321423) (lf 3309861)) (node (lf 15101075617) (lf 15503777927) (lf 16175177901) (lf 3309933)) (node (lf 7315267629) (lf 62128917192781) (lf 2007251) (lf 138552693194836)) (node (lf 132503030800529) (lf 136903762043093) (lf 9445872513899808129212) (lf 132503030800529))))) (node (node (node (node (lf 141838207991812) (lf 1466419) (lf 136904298930389) (lf 69827243532351)) (node (lf 5570224147) (lf 139101174472877) (lf 140202699579599) (lf 3309863)) (node (lf 1315079681447600132) (lf 14027382981) (lf 16980484269) (lf 3309935)) (node (lf 12685025453) (lf 12396716473473078771728) (lf 2023603) (lf 136353804124246))) (node (node (lf 13221568645) (lf 99517816152213) (lf 1810525) (lf 141304359002361)) (node (lf 10182981059645083369476) (lf 12953575599) (lf 9445746397716005191840) (lf 3211583)) (node (lf 3154436103) (lf 745549) (lf 132507192058063) (lf 138548129792016)) (node (lf 4228243471) (lf 6107603027) (lf 2007221) (lf 139654889193596))) (node (node (lf 11208417415) (lf 106115288703145) (lf 123709890928845) (lf 141303956250849)) (node (lf 1543675913) (lf 106115288670369) (lf 61029808365607) (lf 3162443)) (node (lf 57727112241161) (lf 14832771277) (lf 62129856946225) (lf 117659019165736)) (node (lf 62125695688745) (lf 46734747664404) (lf 2056315) (lf 62125695688745))) (node (node (lf 112161729912964) (lf 1548349) (lf 69825364418639) (lf 3350935)) (node (lf 999903581619568790) (lf 1630279) (lf 66527500754985) (lf 3277151)) (node (lf 828759099802157192) (lf 14966989007) (lf 1153054011597390000) (lf 123158187999296)) (node (lf 106114751783057) (lf 51682885550102) (lf 68727664902204) (lf 106114751783057)))) (node (node (node (lf 9798992004) (lf 483379) (lf 6376104027) (lf 69827176415294)) (node (lf 14161191059) (lf 1135012671898730668) (lf 1843297) (lf 3244331)) (node (lf 99517145063557) (lf 14027382921) (lf 1957999) (lf 3219847)) (node (lf 15906218149) (lf 132506252353743) (lf 1859795) (lf 131956428636256))) (node (node (lf 1543577607) (lf 6936804533563976614036) (lf 53332555767885) (lf 141304358969585)) (node (lf 116558232961156) (lf 17114325167) (lf 1859683) (lf 3326271)) (node (lf 96218610196615) (lf 1794253) (lf 132507191861423) (lf 1572928)) (node (lf 12819243183) (lf 12470404365078758055954) (lf 16712130775) (lf 12819243183))) (node (node (lf 1140924423) (lf 105565532881064) (lf 1008927827197329612) (lf 9482770506747171569856)) (node (lf 1476558856) (lf 9445602264933327044768) (lf 495453140528414758) (lf 3293515)) (node (lf 468400752277372936) (lf 15906611405) (lf 508966138500743216) (lf 138549740404776)) (node (lf 62125695672361) (lf 9003002018649834406084) (lf 8523833435) (lf 62125695672361))) (node (node (lf 13892706439) (lf 35738221977645) (lf 123710025195735) (lf 3162395)) (node (lf 4362346513) (lf 1468220762757849094) (lf 68727060930637) (lf 3228003)) (node (lf 163831125229612) (lf 13893165199) (lf 811091) (lf 138551351017536)) (node (lf 97318390276241) (lf 8191327264458147414166) (lf 141304224653533) (lf 97318390276241)))) (node (node (node (lf 4630585349) (lf 12550824083) (lf 8255168603) (lf 141304358887647)) (node (lf 1220629) (lf 4362592303) (lf 53332555735073) (lf 3178801)) (node (lf 12148056197) (lf 14564335753) (lf 69826572574799) (lf 92368640737296)) (node (lf 8707709976289488437388) (lf 14027432081) (lf 16980582645) (lf 131956831289446))) (node (node (lf 4764917767) (lf 9002857884217955877012) (lf 12839366271999406669900) (lf 141304358904001)) (node (lf 188423) (lf 35738221944865) (lf 134156258132132) (lf 3227973)) (node (lf 95668787273862) (lf 5436448837) (lf 140203773255855) (lf 1884262)) (node (lf 11745419407) (lf 14698602707) (lf 2039929) (lf 11745419407))) (node (node (lf 2751602697) (lf 4228358203) (lf 1135030266232471756) (lf 3162371)) (node (lf 155037179789339) (lf 14295867589) (lf 131407143297191) (lf 3227987)) (node (lf 101716168335497) (lf 6376005711) (lf 141303419347153) (lf 123157382692916)) (node (lf 62126769446953) (lf 9003002017000365523092) (lf 16980599003) (lf 62126769446953))) (node (node (lf 2951695233922430500872) (lf 11658630518499585720364) (lf 140202833862871) (lf 3178789)) (node (lf 1297089473536073744) (lf 13893165191) (lf 1639378441399271468) (lf 3228009)) (node (lf 1417261) (lf 1712209) (lf 2023669) (lf 126458065109076)) (node (lf 132503030833297) (lf 9076798001593970114710) (lf 9445872513900345131228) (lf 132503030833297)))) (node (node (node (lf 4630814725) (lf 32988906012708) (lf 14832853147) (lf 9445881521099733975230)) (node (lf 3556941829) (lf 8523341871) (lf 53332488618016) (lf 3244349)) (node (lf 56628003282983) (lf 118760544960648) (lf 13503521126143398363182) (lf 117657408552976)) (node (lf 7449485359) (lf 16174948497) (lf 2072821) (lf 138554572243056))) (node (node (lf 11208302727) (lf 4161159206) (lf 12839492374438441812044) (lf 141304224751809)) (node (lf 5838659591) (lf 35738289045536) (lf 134156257886372) (lf 3227975)) (node (lf 26940786663461) (lf 7315497029) (lf 1144045712428351662) (lf 2080894)) (node (lf 16040452239) (lf 1744981) (lf 9445854497302812229816) (lf 16040452239))) (node (node (lf 9731907717) (lf 12819341499) (lf 53332690001999) (lf 3252619)) (node (lf 10805797015) (lf 1613957) (lf 1108012517094375590) (lf 3293533)) (node (lf 828759099802173604) (lf 7449862223) (lf 1153054011731837104) (lf 138550545711156)) (node (lf 91882494582086001678942224) (lf 52232641372183) (lf 16846119099) (lf 91882494582086001678942224))) (node (node (lf 7674638256168252850312) (lf 139101174472891) (lf 17114603743) (lf 3326245)) (node (lf 1351717) (lf 127008023109831) (lf 139104396091597) (lf 3342701)) (node (lf 4094009381) (lf 53331750395921) (lf 2007219) (lf 139652204838996)) (node (lf 132504104607889) (lf 15101272279) (lf 9335178535360133824700) (lf 132504104607889))))) (node (node (node (node (lf 1106053) (lf 434227) (lf 16711885013) (lf 69826438225983)) (node (lf 3025491222364862709779) (lf 139100905971885) (lf 14967038159) (lf 3326247)) (node (lf 99517413531813) (lf 14564253893) (lf 15906480301) (lf 3342703)) (node (lf 11879686285) (lf 15101206735) (lf 2056419) (lf 138552827412566))) (node (node (lf 11074183301) (lf 103916265447589) (lf 53332555817045) (lf 141304359002353)) (node (lf 117110136283283) (lf 140200686117039) (lf 9445746397716005126304) (lf 3244351)) (node (lf 6912598055) (lf 745551) (lf 132507192058031) (lf 139647641436176)) (node (lf 7449600047) (lf 5704933395) (lf 16443416757) (lf 7449600047))) (node (node (lf 13355901063) (lf 136902151184565) (lf 139103322218709) (lf 141303956250817)) (node (lf 2214780937) (lf 9445602264933595545776) (lf 56631493189671) (lf 3195211)) (node (lf 216195324652584968) (lf 15906513101) (lf 508967238281003088) (lf 123156577386536)) (node (lf 35737416622097) (lf 50583239688212) (lf 8523849851) (lf 35737416622097))) (node (node (lf 9731956871) (lf 35738222026805) (lf 12913153249393756520526) (lf 3178761)) (node (lf 999903581619568782) (lf 56630687948871) (lf 66528037642281) (lf 3293535)) (node (lf 385069) (lf 16040730831) (lf 1007715) (lf 126456722931776)) (node (lf 132504104607919) (lf 122610110881991) (lf 68727664771132) (lf 132504104607919)))) (node (node (node (lf 1089541) (lf 417811) (lf 6241869907) (lf 69826371108926)) (node (lf 10403111059) (lf 1564735) (lf 53332690051153) (lf 3260715)) (node (lf 12148088997) (lf 14564335813) (lf 69826572574823) (lf 3309947)) (node (lf 12684992653) (lf 132505178595473) (lf 1859763) (lf 136354475212896))) (node (node (lf 2617319431) (lf 9002857885867424759972) (lf 68725987057749) (lf 141304358969569)) (node (lf 1237015) (lf 1581121) (lf 23757373539) (lf 3350935)) (node (lf 127005338443943) (lf 1794255) (lf 140203773452495) (lf 1736788)) (node (lf 11879702671) (lf 14430150867) (lf 17114783975) (lf 11879702671))) (node (node (lf 2751537159) (lf 136352328261812) (lf 1135030266232520916) (lf 9482770506746634698944)) (node (lf 2147663880) (lf 9445602263833815416992) (lf 468430992672604198) (lf 3342667)) (node (lf 468400752277356552) (lf 15906480269) (lf 141303419363565) (lf 139649252048936)) (node (lf 35737416605713) (lf 8117540287063797563540) (lf 8523833403) (lf 35737416605713))) (node (node (lf 13892968591) (lf 68723839311925) (lf 140202833862875) (lf 3244315)) (node (lf 6509830161) (lf 1468229558850871302) (lf 68727060930605) (lf 3342691)) (node (lf 1433773) (lf 16040845519) (lf 811059) (lf 139650862661696)) (node (lf 132503030833321) (lf 9076798002144061571222) (lf 141304224653501) (lf 132503030833321)))) (node (node (node (lf 2483134469) (lf 102266662445202) (lf 14967087323) (lf 141304358887615)) (node (lf 3556941843) (lf 8523358271) (lf 53332622934096) (lf 3211569)) (node (lf 810742502202318980) (lf 118761216065732) (lf 69826572574767) (lf 98965710602256)) (node (lf 1433647) (lf 132506252353741) (lf 2040053) (lf 136354877866086))) (node (node (lf 4765048839) (lf 9002857885867424645268) (lf 12839492374438441861204) (lf 141304358772929)) (node (lf 5838659591) (lf 35738289143856) (lf 129757540286628) (lf 3293509)) (node (lf 126455112851590) (lf 6241787981) (lf 1144046262788341966) (lf 1966192)) (node (lf 16040452263) (lf 14430134419) (lf 141303956054201) (lf 16040452263))) (node (node (lf 9740061023700435124228) (lf 4094124083) (lf 1826911) (lf 3187075)) (node (lf 14698111123) (lf 1679557) (lf 1108016365720846534) (lf 3277139)) (node (lf 97318121808009) (lf 7449747535) (lf 141303419347121) (lf 126455917625396)) (node (lf 62125695639569) (lf 9003002018649834291348) (lf 16980598971) (lf 62125695639569))) (node (node (lf 7674566190327676371080) (lf 11658900736126696767532) (lf 15101321431) (lf 3227941)) (node (lf 12953329809) (lf 15503909063) (lf 16980517101) (lf 3342697)) (node (lf 3288703013) (lf 62128917192783) (lf 2056437) (lf 131955623329876)) (node (lf 106114751733905) (lf 123709622509781) (lf 9445872513900345131196) (lf 106114751733905)))) (node (node (node (lf 9463472261) (lf 32988906012692) (lf 14698569883) (lf 9445881521099197104318)) (node (lf 5704425477) (lf 11732696719620923932718) (lf 141302345474209) (lf 3277117)) (node (lf 2751782919) (lf 118761216065672) (lf 13503584177088541343790) (lf 123154966773776)) (node (lf 4228243495) (lf 8855446076609906966672) (lf 16980549845) (lf 139654083887216))) (node (node (lf 13355786375) (lf 4161159190) (lf 123709890978005) (lf 141304224686305)) (node (lf 14429642899) (lf 35738154827808) (lf 1892455) (lf 3260743)) (node (lf 22542605918217) (lf 7315628109) (lf 1974385) (lf 98967321215016)) (node (lf 8781505959783715618958) (lf 51132995510293) (lf 1121531563521802424) (lf 8781505959783715618958))) (node (node (lf 11342520453) (lf 12685107355) (lf 69825498701911) (lf 3260675)) (node (lf 10805764239) (lf 14295867589) (lf 1108016365720617126) (lf 3342685)) (node (lf 792726454291169416) (lf 6375989263) (lf 1085498367919390896) (lf 139650057355316)) (node (lf 106114751783081) (lf 51682885648454) (lf 2072701) (lf 106114751783081))) (node (node (lf 7674638256168252833928) (lf 139100906021045) (lf 140202699612375) (lf 3162407)) (node (lf 29140078370853) (lf 127007486173319) (lf 139104396091565) (lf 3211631)) (node (lf 7315234853) (lf 62128917192721) (lf 2056439) (lf 123159664394326)) (node (lf 8855301943827497320616) (lf 136904298930391) (lf 9445872510601273245884) (lf 8855301943827497320616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e9e173845d07bd 0x8da3d4c0a10195 0x1832116c22d0afa 0xe8c1f042378b8e) (w 0x178c2b483c08f57 0xa8c15381728f5b 0x1ebe2b4860c8547 0x17ee2ff85770bf5)) (q (w 0x81c2ffc0a1043d 0x16c424283ea8f63 0x133c2b782408f67 0x12dc2bc84bc8f6b) (w 0x16142c784d8896f 0x1ede05c80ca897b 0x18623dcc50f0c15 0x8fa3ddc5830b12))) (q (q (w 0x11c419847bd8ad6 0xf823e0c47b0f7f 0x15ec1e747c38ae2 0x81c11f43cf87ae) (w 0x1f162e985f487af 0xe8c1e147c78b3e 0x1f2e2d883ee8f93 0xfb61f6858307e5)) (q (w 0xf4a3e6c47305e2 0x1f123e7c0a905b6 0x1d723e2c5950c4a 0x1d923e8c75909ee) (w 0x5ca3e9c63d0c76 0x1d82150c2a1054a 0x17e2152c76b080e 0x17023eac5d30c56)))) (q (q (q (w 0x1b1a2e0c5c30aea 0x174c2fc45c38e1a 0xa0c2d087d48faf 0x1f6e2ca85b88fb3) (w 0x5ca3eec5990b71 0x18942dc47df855a 0x1f8e24487ca8fc3 0xfc23f2c4e10a95)) (q (w 0x11dc1f747e785ee 0x1fae2b486088fd3 0x17da3f6c2d50799 0xbe41f947ef8ba6) (w 0xfb21f9c5b10912 0xa5c30647f185f2 0x1fd612485c08fe7 0x5ca3fbc6290fad))) (q (q (w 0x68411e41eb83d6 0x81c11041a1834a 0x109427585fc834b 0x16a42d687888ff3) (w 0x1ff627b85fa8ff7 0x1ffe2ca859f0ef1 0x20062d0859f0ea5 0x1b32401c10f045d)) (q (w 0x5b419486910dd2 0x201e2958172900b 0x32404c0a70019 0x14ac2ae480b85f2) (w 0x203e14185f8901b 0x199434948118b42 0xa8c163469382da 0x5ca409c283020e))))) (q (q (q (q (w 0xd0c18f48158bae 0xbe41f84817863a 0x16a431285ba9033 0x207612485ba9037) (w 0xf1240fc1f902c9 0x173430648218746 0x209627b855a9047 0x1282413c5d50845)) (q (w 0x13dc2ae48298892 0x20b62b883c49057 0x158a348c69102d9 0x15fc2fc482f8c96) (w 0x20ce2bb861c9063 0x202241ac1f902c5 0x8c11a48098152 0x112c1a2828d0642))) (q (q (w 0xcc400682d5079e 0x20de2c883b10766 0xcc4109841b0b25 0xf4416d82d5001a) (w 0x5c4404883707a6 0x91c124813502de 0x20de16c83d28837 0xa5c41cc1d50579)) (q (w 0x20f627584b49077 0x20fe1ba804b0641 0x12ca420c5c70bcd 0x21161a18843868e) (w 0xdd4423c4f90abd 0x212e14b82bc9093 0x16fa426c2970479 0x9bc420484f8b2e)))) (q (q (q (w 0x214e103821c90a3 0x12e242ac34b0a15 0x17742c9485785b2 0x216e04a822290b3) (w 0x16fa42ec56b0bcd 0x106e2cc84070836 0x1bfa42fc45f07bd 0x218628e83290b86)) (q (w 0x2134431c56b0fe5 0x81c11e486588be 0x21a62e9861890cf 0x1a34435c7090cb5) (w 0xb44259486d800a 0x12e40c6850a90df 0xa1c0b948718966 0x21ac364487384fe))) (q (q (w 0x1792435c329000a 0xa3c11e487589d6 0x21e608c824090ef 0xf0243dc3a310bd) (w 0x140c259487d85a2 0x220628184b490ff 0x220e10a85d70b25 0x2152331c6650cc5)) (q (w 0x59425c81890aae 0x155e124810f096a 0x178a332c095078d 0x17142f1483d907a) (w 0x221627585e290ab 0xb4a437c86f0781 0x1b14443c6570d62 0xac42f348898652)))))) (q (q (q (q (q (w 0x22362e385e29117 0xf12447c29710cd 0x15ac11e48918ada 0x22560ea82be9127) (w 0x16e244bc0f10931 0x15c411048998b2e 0x179a44dc3c30142 0x1404198489d84de)) (q (w 0x14062b1855d06c6 0x227e2b181890ab5 0x16e2450c5970b75 0x188430d83e70aee) (w 0x16641fd85b89147 0x9bc07882b8914b 0x22a620385b8914f 0x2e412148ab8b32))) (q (q (w 0x22be08c8242915b 0x4d2458c45707c9 0x5ca0a9c1ab02a6 0x101c3b848b38bb6) (w 0x22de05c83e4916b 0x81c12048b988be 0x179245ec0b91177 0x16ac45048bf89de)) (q (w 0x230e1ba849c9183 0x1ec240ec59b1039 0x196c00248c584de 0x165c259465b8cba) (w 0x6cc0d582ca8cbb 0x13ac16887ac918f 0x20ea464c4b50972 0x15406748cb81e2)))) (q (q (q (w 0x233e05c83e2919b 0xed442c48d18746 0x235605780ca91a7 0x13ca46bc33d0bc5) (w 0xca436286570df2 0x236e097817291b3 0x5b246ec0a10349 0x3bc24e486d90da)) (q (w 0x226e050889a91bf 0x284470c56b043d 0x87a44ec89d04de 0x239613788e3840e) (w 0x5b2473c42f0939 0x15bc11e468d8d1a 0xf0c2b485e291d3 0x23b607580d091d7))) (q (q (w 0x5ca364c6c90651 0x15a42f348ef84f6 0x12d2479c3c111e3 0xcc40b985078a0e) (w 0x4d42ec85db02a2 0x228c1f381b30c32 0x165c02485b90b76 0x228e416822087cf)) (q (w 0x16ea47ac0a10441 0x23de2ca863d0496 0x1caa47cc0f10e59 0x24410b48fb8142) (w 0x85e10282348123 0x34247ec5050bf9 0x141425a48ff80aa 0x240e2b5860c9203))))) (q (q (q (q (w 0x195e32b86550009 0x24161d182e5119d 0x195600288870ca9 0x221e21780a10f91) (w 0x1262483c4570931 0x120c3114909885e 0x164a486c5d91217 0x2d4067490f8772)) (q (w 0xbdc48287309223 0x244e1d183e2920b 0x90a48ac5d30c35 0x3dc38e4917851e) (w 0x22d617b88b49233 0x1df248dc09d01a1 0x22dc432845710d2 0xb942da8407054a))) (q (q (w 0x16e448284d50232 0x241445a85950b56 0x24762ca85ab0b72 0x22d248fc5951151) (w 0x245448f877d1172 0x247447b81350366 0x1242d582e50b72 0x22d62ca890509aa)) (q (w 0x219447bc2f70ee1 0x1df431e87610232 0x219648288b50c4a 0x5442ca84d310ad) (w 0x16542d585bf049a 0x101c45a863d10ca 0xbcc20d48b590ca 0x106e02484d30b56)))) (q (q (q (w 0x16fa432c865116a 0x15c412048b5880e 0xb8c25c491d87c6 0x248605c891c923f) (w 0x1262491c0f1057d 0x106c397492588be 0xb94490441b920a 0x21d2494c119124f)) (q (w 0x24a447b492b84de 0x22e439848f7920a 0x87a482c2e505ee 0x1c2c336485d90ba) (w 0xbf449087308cdb 0x1f8a494c11905ca 0xd341e647e3815e 0xa2c03182e1032a))) (q (q (w 0x176c459800d0662 0xfbc31180bf0bb2 0x1f8c121828f0912 0x54c126812f02a2) (w 0x1cc41fd83af0b7e 0x16ac39e8929124e 0x219426a80490232 0x241447b85990836)) (q (w 0x18c318873c80c7 0xb641904063920a 0x65616c83cc82a7 0x22aa145c2ab0c45) (w 0x18e47b85ab00c6 0x38a170c6390ac5 0x9cc2f2441b8116 0x170c37047e389de))))))) (q (q (q (q (q (q (w 0x219623585c38652 0xaea145c5db0515 0x76415f42bb83b2 0x24161bf849c91ef) (w 0xa32477c28111dd 0x1dfa493c16f02e2 0xb9420489299242 0x24b608c85770b72)) (q (w 0x16ac497c4091131 0x24c445b877e9263 0xb94496861908ae 0x24b62d584d500c6) (w 0x16ac49682fd07cd 0x88a1f3c4d509a6 0x10242dc44d381fa 0xf9c497879289ab))) (q (q (w 0x128a1f3c0630b56 0xd2c25a492d88ee 0x24ce27585489263 0x24a249ac0230641) (w 0x18bc08c82e505ee 0xf9e03183e70e7a 0x157245ac5991169 0x16fa494c563068e)) (q (w 0x15b426549378812 0x794477493987c6 0xa8a49dc2cd0592 0x24f616482cf03e2) (w 0x17dc2c58183045d 0x1a403e493f8312 0x250e28786089283 0x16ac4a2c4b109b9)))) (q (q (q (w 0xed423683ea928f 0x252e23e861c9293 0x16ea359c70d0d65 0x114c250494d8b56) (w 0x25461b5853a929f 0x254e28c851b1009 0x13424aac56d099d 0x159c26549578242)) (q (w 0x256e1c884aa92b3 0x171c304495d8892 0x258611584ba92bf 0x213a4b1c4770951) (w 0x6ac16649658b56 0x259e14088ef0542 0xb2416781f10541 0x79403481be83e3))) (q (q (w 0xa0447789670542 0xb9426e41bf83e2 0x25541f149678232 0x25a61cc856292ab) (w 0x12ea4b5c50d09ad 0x13dc2fb496d89d6 0x1ddc287877492df 0x25ce01f84dc92e3)) (q (w 0x186a4bac50f12bd 0x163c11749778b0e 0x16bc26e49798af2 0x15e42c7823292f7) (w 0x198e331800492fb 0x1c9a4bfc47507d9 0x1f24c0c79f03ae 0xbec18f498380ce))))) (q (q (q (q (w 0x261e2878548930b 0x1c8a4b0c9610bf9 0x186a391c1d503a6 0x75c39049899166) (w 0x1c056498b8f2a 0x9f40b940ad8016 0xb944b5498d850a 0x135a4c7c60912d7)) (q (w 0x75c3b449918962 0x171c30549938e32 0x265e20485c0932b 0x188430e852b1165) (w 0x148c14587df1333 0x7cc167499b8b5e 0xaac30e42818502 0x18824cec8b302e6))) (q (q (w 0x1f3230fc61f0afe 0x16b4452462187fa 0x24613080908f9b 0xfca130c645132d) (w 0x167444043f38182 0x215e2d188569103 0x247a452c59d1201 0xa1c49f49018b46)) (q (w 0x7c607b81f0923f 0x155a0dfc0f7037d 0x198400245578b36 0x196632c80048cc3) (w 0x5b2002c65f0009 0x1a2c0b6465f8d12 0x5b6347816c8d13 0xca2345c6c50651)))) (q (q (q (w 0x1b2c194468f8d8e 0x1b1e36683288d8b 0xeb2194c6cf0651 0x1b5c1d646cb8daa) (w 0x1b3637684ae875b 0x1742257c6ef095d 0x1c3c2e846cf8e22 0x1a8e38586a28ba3)) (q (w 0x197a33fc70b0cfd 0x1c2c345465f8e16 0x196638686588d17 0x1a3a344c70d0d11) (w 0x1c2433b468f8e1a 0x1a0e38486828cef 0x1af235ac7090d69 0x1c2437a46bd8e12))) (q (q (w 0x1b2e38486ca8dab 0x19e2366c7090d99 0x1c0c35f46798e06 0x1638180048d7f) (w 0x1b120b6c70302d9 0x1ba433946c58e06 0x1ade37486b68ce7 0x1b4a360c6e90d81)) (q (w 0x1ba436e46d38dd2 0x1b7637486e68daf 0x1b1a330c6e90cc1 0x1abc35646c78dd2) (w 0x19f6357867c8d5b 0x19a2343c6af0d0d 0x1abc35046698d5e 0x1abe2d0891e8d43)))))) (q (q (q (q (q (w 0x21b2373c2451025 0x87c080820b0412 0xe640a946e98446 0x11bc23c833082a7) (w 0x1bbe0c885f88ddb 0x43c37ac2130465 0x1c261cc831e8e07 0xaf2385c5230ab9)) (q (w 0x434119470d83b2 0x1c3e137872a821b 0x53a388c38d0941 0x21aa409c1d700aa) (w 0x87a48fc3a7074a 0x62440a482d905a 0x21b249fc5fb0bf2 0x187208ec11d0246))) (q (q (w 0x2c432d41238ba6 0x208e22d8822933f 0x26861bb837b0651 0x1fe624e87f90a99) (w 0x8fa4d1c20d10d9 0x1bec27a49a58186 0xcf41e349a78d8e 0x26ae107823e9353)) (q (w 0x3ac46a49ad8162 0x26be21383c091ab 0x26c6213845b0931 0x16c44d9c4890245) (w 0x26de2d88122936b 0x17e24dcc571047d 0x5b434f49bb8bae 0x26da4dfc279137b)))) (q (q (q (w 0x270631584890552 0x133a002c0050cd5 0xd342fc466b8242 0x271617887b29387) (w 0xcc24e3c44b0fd9 0x9024e4c4870902 0x1644c149cb823e 0x273621283c29307)) (q (w 0x12724e7c2a90595 0x2d44cf49d186f6 0x274e17b8734933f 0x1fc24eac50f0a8d) (w 0x1a6c13a47f18182 0x276612c89d78cbe 0x276e14f816d0d51 0x27642f149dd84aa))) (q (q (w 0xfe41e849d98bd2 0x2066060881893bf 0x188a4f0c5cb0bcd 0x169c3e749e38b62) (w 0x2fc060800c8f9f 0x66c0ce860a93cb 0x27a604a80d093cf 0x279a4f5c2530459)) (q (w 0x224e0cd81991126 0xfaa4f6c635139d 0xfba4f7c5b305ee 0x21a24f8c3af07f2) (w 0x3f410b49f38c4e 0x27d631389b6842f 0x133a4fbc1b710e5 0x66412149f98ade))))) (q (q (q (q (w 0x66c11e49fb8336 0x27fe0bc85e893fb 0x27b2500c26913c1 0x1405249ed81ee) (w 0x296244876e800b 0x1e62501c035099d 0x27c0684a058a46 0xd742654a0780a6)) (q (w 0xa0c39d4a0986b2 0xce0198a029417 0x158a501c4890f49 0x26421d4a0d8a46) (w 0x1b24362865b0db6 0x277e1d789de941f 0x1da2508c5cf0c19 0x1e7a509c6270c56))) (q (q (w 0x284e509876f0c82 0x1e743b686350f49 0x148c30f4a139426 0x285e17b84d6942b) (w 0x189c4d94a198a46 0xd5c30449b38b62 0xae250dc4610936 0xac0064a1d8526)) (q (w 0x24460278910943f 0x27fa510c0190295 0x148c32949ff82f6 0x1f9a511c61d0c46) (w 0x902512c3af07f2 0x2bc1f64a27827e 0xb9422b83ec9453 0x1832516c0af1457)))) (q (q (q (w 0x173c3054a2f88c2 0xa1c27f87ee9463 0x189c3eb42878b42 0xce43d64a338b42) (w 0x9c44364a35866a 0x28e62e485e6946f 0x287251dc52309b1 0x72c3484a1d84d2)) (q (w 0xa6415e4a3d8386 0x29062c38622947f 0x8fa521c3a50781 0xa8c4cc486390c6) (w 0xa8c4c44a458c6a 0x262631a81f303ce 0x27ba523c2a90c3d 0x18224f7c3f9075e))) (q (q (w 0x37c03c4a498a1a 0xb941f6407f80fe 0xbdc18f40df815e 0x293619784509497) (w 0x2672527c5d70bed 0xa1c4db88690376 0x21cc27f85f6850f 0x161c26c4a5182e6)) (q (w 0x294e31685230c32 0x295630c858709ad 0x18b4529852300c6 0x295e156899894a7) (w 0x2966230845b0d8d 0x296e230845b0d91 0xf424d7c3a5135d 0x183a52ec3af07f6)))))))) (q (q (q (q (q (q (q (w 0x18943f74a5f8a1a 0x24ec0dd88ee94c3 0x6fe07b81f1037e 0x5ca0f8c37d0939) (w 0xfd20f9c1f303ce 0x137249dc0af05ca 0xcc2531c3f50b1a 0xebc3e74a6585e2)) (q (w 0x29a613882be94cf 0x29ae178848707d5 0x4d2431c29710c5 0x29b626e84d7036e) (w 0x29be18f8025062d 0x17a2538c0a707a5 0x6ec29c4a7384ca 0x26de4db886914eb))) (q (q (w 0x324e1c9c314c1 0x112c3e34a77876e 0xab430d4a7989fa 0x18b42dc4a7b8a56) (w 0xf2c11a4a7d8b52 0x29fe1b3853a8797 0x126a540c4130ae5 0xdc1764a099412)) (q (w 0xb4c35b86fa9507 0x6c543c4f3150b 0x8f2544c3c30302 0x902545c295024e) (w 0x19844cf8a8d8252 0x132a547c6910d1a 0x2826504835706a6 0xafa548c0fd0465)))) (q (q (q (w 0x11fc1f541cf839e 0x28662d88a189527 0x159c311850d0999 0x136254ac5e70b8a) (w 0x18041f3c4d707ce 0x9bc2f24a978b52 0x1154196844e9533 0x113e20385c0865b)) (q (w 0x19222ac4f70bf9 0x7e03d807d003e 0x11ec54dc3870951 0x38c0dc8070953b) (w 0x1c6197847101ca 0xf4a072c3690605 0x18fc2fa41b98b32 0x16bc2918988953f))) (q (q (w 0x2a8e27584b69543 0x15924b9c03d12e5 0x18ac48a4aa589f2 0x165431e85bc954f) (w 0x2aae287860e9553 0x12e2556c4570fe1 0x160425c4aaf92fa 0x44c25a4ab18aea)) (q (w 0x18c26c4ab389f6 0x12c425a4ab589ae 0x2ae631685ba956f 0xfc255dc4b10cb9) (w 0xb641e74abd875e 0x2b0631c85ba957f 0x2ad2561c1c10a91 0xf0a562c5ab0962))))) (q (q (q (q (w 0x14543044ac78142 0x2b2e1d783cc9593 0x2b02566c4010b7d 0x18c430e4ac18b2a) (w 0x2b462018194959f 0x159255fc403157d 0x116424c4ad38732 0x27fc15f4ad58852)) (q (w 0x49c4d14ad784e2 0x268e121823f135a 0xff456cc3990951 0x103420983c295b7) (w 0x165c258859295bb 0x2b8632484a495bf 0x16641e6802907a1 0x2b96090824095c7))) (q (q (w 0x8b41188213143d 0x2b9e07880ca943f 0x15ca574c2970e19 0x18f44074aeb840e) (w 0x2bb6295861e901f 0x2bbe30f81bd01d1 0x1282578c5a307a1 0x135a579c39907fa)) (q (w 0x16bc2978af585e6 0x186257cc4b115ef 0x285a57dc5af0a46 0x17d250bc4b10b66) (w 0x187a57ec4f70b3a 0x1c0a57fc52908f2 0x63408b47038b4a 0x1f9e2d987e69603)))) (q (q (q (w 0x2c0e08782450459 0x14a4582c48b0c3d 0x174c14285f6960f 0x40a584c5050b3a) (w 0x12c442b4b0b8cee 0x2c3e16c84b6961b 0xfba588c5d314f5 0x1eda589c5ad07f6)) (q (w 0x91c1184b158142 0x1fa61ff87e8962f 0xaf258cc5ab0b71 0x165c55c4b1b83a6) (w 0x2c7e2cb8a7c963b 0x1ee2590c5c70fe5 0x11141e74b23852e 0xfac02383ee964b))) (q (q (w 0x16b41d783fb164f 0xd941da83309653 0xc7c40b83f107da 0xf402285ad0802) (w 0xffc32285b886cb 0x13dc25a43f18b5a 0x2cb62d588989657 0x8ca597c5c71645)) (q (w 0x89c25a4b31821e 0x1c00580aa9667 0x186453a861c966b 0x2c5a59bc5a914eb) (w 0x91c2e04b178b36 0x2cee05c823e9673 0x2c8259ec0b9019d 0x168c41b4b3f88be)))))) (q (q (q (q (q (w 0x271e2cf89c6906f 0x36a5a0c3af07f2 0x2c0a06dc5d70842 0x121c3f844218506) (w 0x12c4098897a9687 0x11dc3f8497b85f6 0x2d1628789948fe3 0x2cc25a3c1f90ac9)) (q (w 0x156a598c2050b4a 0x13dc5274b498362 0x2d2e0d68560949f 0x20da0c9c1930a15) (w 0x12c425c4b4d8766 0x2d4623d84a2969f 0x25ba413c46d104d 0xa5c15b496f8b3a))) (q (q (w 0x2d5616c831696a7 0xf345abc5890be9 0x2d662cf8343068e 0x8fa45fc271117d) (w 0x2d761038b5b852e 0x6442854b5f8172 0x2b7e2d58ade96c3 0x16f62d684010b79)) (q (w 0x9325b1c26f0439 0xd945364b658432 0x12c417b85ad128e 0x2d9e2e9896e86cb) (w 0x2da62cd82470b75 0x15725b5c3890ac5 0x2c425b6c56506ce 0x189c1434b118c4e)))) (q (q (q (w 0x2dbe13282b8850f 0xb645b8c4b10965 0x34441f849c96e7 0xbc41c48b54907f) (w 0x2b2e16c8aca96eb 0x2dde1da848107dd 0x1c325bcc3b507dd 0x1634259470d81e6)) (q (w 0x12e458084b296f7 0xc825bec57b0b1a 0x189c2fa4b7f8732 0x2e062ce85d309ee) (w 0x2e0e223859f0799 0x2e1622386290f8d 0x17f25c3c4570945 0x12c450c4b89884a))) (q (q (w 0x2e2e3e182409433 0xfb41f7830114ed 0x6c429d4a778b66 0x43c108822e971b) (w 0x7ae0ef81ea971f 0xc841b5803f0605 0x16bc26b4b91862e 0x28962d98a249727)) (q (w 0x2e5614d829d1009 0x1eaa3eec4050fb9 0xac08b4b978172 0x12d432e818b1733) (w 0x13dc3fe85f50b0e 0x166c2de4b9b8c72 0x26c05186628b7b 0x2e7e21788f2973b))))) (q (q (q (q (w 0x209a20dc0890835 0x252a413c441076a 0x2e862c485830c52 0x2e8e1c383910661) (w 0x16342bd858912c1 0x2e43e1823e92c3 0x64412e8172974b 0x2b2a5d3c5f90bea)) (q (w 0xed45494acb8b46 0xbdc4a24a938b62 0x2ea62728795128b 0x40a3f6c4450fd9) (w 0x198433b80bd1396 0x17a25d5c6910d1a 0xdc429c4bad82fe 0x2eb410e41bd837a))) (q (q (w 0xdc1f14bad84e6 0x1eaa5d7c0bd0482 0xb4425b4bb188be 0x2ed604a87c89767) (w 0x4325dbc45f1285 0x299a086c5a70152 0x12c0684a6787f2 0x209631f88249773)) (q (w 0x8ca3f5c7eb07c1 0xa0c4014bbb8b22 0x2ef608988a49007 0x2efe1d783f9106d) (w 0x24525e0c58d10ad 0x17f25e1c5230b5e 0xafc21284eb04ca 0xdfc079849d0a9a)))) (q (q (q (w 0x6dc26e4bc583b2 0x143422b861e978f 0x2f2e2cd8acc9793 0x188c5e6c58907e9) (w 0x16a431785ba979f 0x2ede2e38bb697a3 0x2f4e2e3845f0c11 0x2ec25eac63116d1)) (q (w 0x10bc3e44bd78172 0x2f6e2d7861c97b3 0x9142d2827b171d 0xb642d183d497bb) (w 0x2dae2948b6a97bf 0x2f8609882fb09b9 0x101c2d486310b71 0xd1c1904be38b32))) (q (q (w 0x2f9e05c8b8a97cb 0x2bf25f4c523152d 0x167422a4beb8c7e 0xb4422ac3c1084a) (w 0x2fbe21689d097db 0x26825f8c62712dd 0x216a334c0570cd2 0x14ac4c6485b84ca)) (q (w 0x2fd619b843a97e7 0x217a5fbc45f112d 0x2fe650d83530ad2 0x148c2dd8579152d) (w 0x10bc42e4bfb8c5a 0x15941b3853c97fb 0x111c5684bff8aba 0xd3c0c94c018b3e))))))) (q (q (q (q (q (q (w 0xd3e2ca8a608327 0x2c4a52ec59914b9 0xff43f84a61875e 0x2c263158b088fe3) (w 0x2b2a589c6271785 0x16a45ea4acb87f2 0x2f562d78bfa9787 0x27b20a9c40302a5)) (q (w 0x16bc52949ed83fa 0x2ad62d58ab494a7 0x2d62568c5a315a1 0x16b43f44b59868a) (w 0x2b3e2d48ace8fd3 0x203a527c59d149d 0xfe45ba480f8b36 0x2e3e2d28b8e96eb))) (q (q (w 0x2ea24e1c5d31385 0x18ac3734ba989ce 0x26de2d889b68dcf 0x2c6a5cdc5971735) (w 0x16845284b1b81da 0x29361958a4c94a3 0x288a5fdc1d114d1 0x160426f4a238b5e)) (q (w 0x16a458e44db89b6 0x270e31289c289bf 0xa1a51ac4331469 0x16c00642878b62) (w 0x109c2168328963b 0x301631488689807 0x1bea0fac1f50ac9 0x4845c546fb8da6)))) (q (q (q (w 0xeac05983e2980f 0x95412b823c9813 0x23a647484cc9817 0x332606c19d0336) (w 0x18ac5ed4c0f8172 0x100c2504bdb8ba6 0x2cc1f04c118732 0x1a3c37084689827)) (q (w 0x16c41da83f4982b 0xca421583c0982f 0x90260cc6630caa 0xf0260dc0bb041e) (w 0x28da60ec43311ae 0xf0c1e085e70036 0x307e0d18520946f 0x164a610c1770209))) (q (q (w 0xfd2309c6130c22 0x125a611c5b108ea 0x152a612c40f0826 0x2b22613c1990346) (w 0xaa44a54ac98ad2 0x152c0bd89a69853 0x104c1d64c2b8a8e 0x104e13885e6875b)) (q (w 0xfb20e7c0ed039d 0x29da616c03b007e 0x260048477017e 0x25262d982f71291) (w 0x30be2e684630c11 0xbba618c7bd0c15 0x8242ff4c338d86 0x30de28285f4986b))))) (q (q (q (q (w 0x30e62bc858d07a9 0x30ee24d83370931 0x1f6e2d686390fb5 0x30f63bd86390eed) (w 0x30fe33086850255 0x2fd4620c6c50db5 0x311658687809887 0x157a623c5830329)) (q (w 0x199a624c18d0306 0x19ea02bc0570cae 0x312e08186678cc2 0x313622c84270931) (w 0x313e2d485ab0f35 0x314627e83930ab5 0xae415f82911479 0x31562b784cc98a7))) (q (q (w 0x31660908c578482 0x316e093829d10cd 0x2a9a62ec4f70ac9 0x15f44b64bf397e6) (w 0x284397457d8b1e 0x1a2c36c843498bf 0x87c00c8c4a98c3 0x68c4334c4b843a)) (q (w 0x10ac5ca8805132a 0x318e139826b0866 0x145430483550a8d 0x5bc0b8828898cb) (w 0x4c418084dc98cf 0x116436443018b66 0x67428e4c6988ba 0x2cee1038b3a833b)))) (q (q (q (w 0x8da635c42f0785 0x1af41774c6d88be 0x48411e4c6f8d92 0x31ce090814c98e3) (w 0x2412638c20718e1 0x284066490581de 0x16b42cb8acc98eb 0x31de2778804959b)) (q (w 0x2e463cc1211175 0x31f6303824298f7 0x186a63fc26b11c5 0x1140744c818b5e) (w 0xb9426d4c838082 0x2e2c1f28119190b 0x3f45d94c878172 0x322602a814c9767))) (q (q (w 0x12ca619c6631865 0x15ca645c4b51732 0x1b342b94c8d8756 0x2a9e2d78aa6991f) (w 0xa6014808b0019 0x324622f80b910c5 0x233a481c9030479 0x1da4dcc0b91372)) (q (w 0x5f43444c9380ca 0x10941e04c958d02 0x32661ee8242992f 0xada64dc213045d) (w 0x9b43494c9d84de 0x10bc44e4c9f84ce 0x328e07882bc9943 0x329609089f91099)))))) (q (q (q (q (q (w 0x255617580bd12a9 0x178a653c6770d19 0x8f2654c5c90856 0x8ba4fcc12113f2) (w 0x90a655c5750b0a 0x32644814cad8242 0x32660908297194a 0x2012657c6930e0d)) (q (w 0x171c2f24cb18a26 0x32d61d083c29967 0x214a65bc3a30781 0x10a44a94cb984de) (w 0x32ee22f849692a7 0x2a3a65ec28f1675 0x330604e8cbf812e 0x45a661c99f0d19))) (q (q (w 0x99410f4cc5804e 0x332604b886a998f 0x8f2665c2090439 0x10ac5214ccd841a) (w 0x334632f86f8999f 0x32a4efc59f13bd 0xff44964cd3933e 0xd4c56483de925b)) (q (w 0xe0602a838099ab 0x335e346811f0cb5 0x178a66cc29b1461 0x268266dc5c9081a) (w 0x337624c849b0852 0x2cc66fc0b70cc5 0x172c13585e499c3 0x33960bc880499c7)))) (q (q (q (w 0x339e13881d1056d 0x2082674c9a10935 0x3f446e4ceb85a2 0xc4017891c99db) (w 0x1a24340491d8172 0x178c19b854699df 0x33bc0954cf189da 0x2684276854699df)) (q (w 0xa64149869099e7 0x143c4ac87b88527 0x25661d18c1c8f73 0x250c67ac5670999) (w 0x10c40f84cf78a1e 0x33e605e865a83e3 0x2552585cb0b0d19 0x4f410e49558252))) (q (q (w 0x179a09ec2b710ce 0x6042a64cfb885e 0x10e02180e299fb 0x33267fc0a30cb5) (w 0x532680c04f016e 0xbbc681c031006e 0xd741aa854a9a0b 0x342600e814e9a0f)) (q (w 0xf8a685c6290245 0x3436670866305d6 0xca4169840d1485 0x10442b94d0f8d72) (w 0x34461ad895e8823 0x10e2689c46507be 0xc0a21cc6c50db6 0xc6c03e836d00ce))))) (q (q (q (q (w 0x198c68183e280cf 0x10ac51c46db99c2 0x340e14a89a29473 0x300a68ac2830e59) (w 0x124422e80cb19c2 0x33268bc3a30786 0xdc0a54d19809e 0x346e05b804f07c6)) (q (w 0x2f6a68ec6a5053d 0x2cc32a4bdb8552 0x34862e585e49a3f 0x3341ac80531111) (w 0x2b7419d80b907c6 0x2e5c1d183c3078a 0x198c6108d1a9a47 0x15ca36dc67d0db6))) (q (q (w 0x47c6194d25898e 0x326614b8c990486 0xd6420684690e5a 0x1b6c3758b9707c6) (w 0x348c04f80990172 0x182a693c3a30432 0x300c6934d29852e 0x348c04f80990db6)) (q (w 0x2e41f183590432 0x1cf2693cb970746 0x34b657e8d2b8ba6 0x3262697c3251a1d) (w 0x32661d183e306b2 0x1cb464c8d2f08d1 0x1bac5cb83e306b2 0x27c04c80b90db6)))) (q (q (q (w 0x32661d182191a46 0x9d40be8179029d 0x32424e4d2f8b96 0x346c6108d049a63) (w 0x1a7c32b867905d6 0x19e636d86c30d36 0x4846398c210295 0x1a7e3308c330cf6)) (q (w 0x2ebc68d82051521 0xcd469882530d3e 0xd6404a85a50652 0x26405c86db07c6) (w 0xf0410c8d23013e 0x2e5c22c83a31a4e 0x346a34fc5b51932 0x315210bcbaf042e))) (q (q (w 0x48412182410c0e 0x282c2d282171866 0x11a419484330d87 0x1bac1f18359081a) (w 0x2541d182190db6 0x1b0a548c09f0132 0xc9419e8469111a 0x1ae41f1835905a6)) (q (w 0xf0410c86db0dd6 0x26404a8a910746 0x30840a646c3813e 0x69c14f4a918296) (w 0x9042b7820d099a 0x30cc35281210486 0x282c2d282170cb2 0x34ba10bc2af07c6))))))))) (q (q (q (q (q (q (q (q (w 0x12742f185e90192 0x19e419a833d042e 0x1ae41f1809505a6 0xf0415782190db6) (w 0x1a7c361845f1806 0x2e41f183590db6 0x2e5c691809f0132 0x195210bc2190746)) (q (w 0x544444679802a 0x1a7e1f180cd06b2 0x1244361c01501a1 0xe8c1e283c31a2e) (w 0x1eac56e869e8db7 0xe8c1e183c50676 0x90a64cc0b91843 0xa5c682cc310992))) (q (q (w 0x196461986e108d2 0x15ac60e46e186b2 0xb4c24883c09a2f 0x1ad432d8031019e) (w 0x1ca2634c3a318d2 0x26f413b4217842e 0x340468f869e937b 0xf0c1e2833b15ba)) (q (w 0xca234fcb970746 0x118c23285c712b2 0x85c47d869e9a37 0x27c0298c0e8d3f) (w 0x3c424e469f8d3e 0x2e5c47d86da9a3f 0x349e0508c989a47 0x85e10b869f0e7e)))) (q (q (q (w 0x16bc29882ad1229 0x34c61cc83169a5f 0x348252fca5f09b5 0x546844d2184d2) (w 0x28860088a209a13 0x34ce0088019029d 0x34d607f826d0445 0x1832508c29b1421)) (q (w 0x2e4a69bc5cf04aa 0x13d269cc5230962 0x10ac3644d3b867e 0x13dc25b4d3d8866) (w 0x332e1358cca9a7f 0x19526a0c4c90a8d 0x350e1e183c50676 0x351605181010349))) (q (q (w 0x134a6a3c56b0bc5 0x97440344d384ca 0x62c2c0899910d2 0x13dc2ce8d3f0966) (w 0x1d92403c5d312de 0x1e4a4ccc63f0c82 0x18a43b24d498c86 0x35243b74d4b8c56)) (q (w 0x148c6404d499a96 0x35362d787349a97 0x28ee2d784b11475 0x12ca6a7c6b70cf5) (w 0x16042594d518b0e 0x16bc2988c049aa7 0x26ae05d89aa9aab 0xbba6abc1d50a99))))) (q (q (q (q (w 0x21dc30f4d598242 0x255c267850d0ade 0x46451d4d5b8242 0x1d7c5ed87569abb) (w 0x5fc0824bdb8ea2 0x35861ac8c149abf 0x9c46b1c2950d21 0x359651e8c53057a)) (q (w 0xcc234fc13b0d3d 0x11241984d67870e 0x3dc3894d698882 0x14ac4774d6b8e5a) (w 0x35be56387509adb 0x2e746b8c207175d 0x35b66b682c6973b 0x994119857d0bd1))) (q (q (w 0x914581810f0b4a 0x35ce2d28aae8afb 0x1cca505ca0b1605 0xb442be4d7581f6) (w 0x25410b83a30782 0x1f2410b80951416 0x35de27d82a28afb 0x12d22bec57d11f5)) (q (w 0x1f226bcc10b09f6 0x13ec25b457d8afa 0x29cc11a4d7b8216 0x12e425b858f09d6) (w 0x254539c3c105a2 0x1a7c3a0810f0eda 0x15f41d18d6f0b4a 0x108447d457d8f92)))) (q (q (q (w 0x15f43e48217012a 0x1b9c10881ea8843 0x1684141822d0462 0x1086210872c8afb) (w 0x2bb2373ca7b1339 0x35f64398d6f855a 0x2e726bfc5050fdd 0x2f44fd4b9d8746)) (q (w 0xa544d582bd0cb6 0x360e56b86909b03 0x2646708c6907c5 0xcd4194801b0746) (w 0x360a634c45d08b2 0x31a41e04d839402 0x31a63e48d1f0746 0x17a268fcd811b05))) (q (q (w 0xac43de4d8184de 0x10823dec9590bd2 0xcf43de4d8398d2 0x35ca3dec3a30782) (w 0x15ac10e4d73821e 0x28dc6818c329b0b 0xf8c2098a01123a 0x1a4c2574a378746)) (q (w 0x306c2b98295098e 0x347a041c0831356 0x11a43de86e30dba 0xc94191801b0172) (w 0x233a3dec3a30782 0x347e1d18d0386b2 0x90c01b89a31865 0x20c51b80cf0562)))))) (q (q (q (q (q (w 0x28e420980b907c6 0x6c68f8c15082a 0x28041d183c30782 0x360c3de8d830842) (w 0x20e1d184210786 0x8746258177056d 0x1056263812a8827 0x1ef6133826d0d21)) (q (w 0x179a041c0830e75 0x245c4a549a39b0a 0x1cd461985af006e 0x252e0768712922f) (w 0x12e428685811809 0x1ccc39b810f0a8e 0x115c60a8335067a 0xe8c1e082d10b42))) (q (q (w 0x343448b4a378106 0xe8c4678d0f1a3f 0xc9439986290172 0x189c4034d0f8ba6) (w 0x115c6878a37100f 0x26400d8c690106 0x10841e082d10786 0xe8c39e8d030746)) (q (w 0x6f40744083842e 0x5cc2d782ab0c3e 0xab45774421933a 0x2bbe156861e946f) (w 0xe8c04188fb0785 0x31a603583308107 0x1082687c50d0c3d 0x24745074421946e)))) (q (q (q (w 0x103405c809f019e 0x11742168491085e 0x35f45194a0f8106 0x283c36d4a338c4e) (w 0xe8c6818c14941f 0x1cec0418433081a 0x27c04c8d1e946f 0x11a419d86eb078a)) (q (w 0x2e431483590872 0x10341d1873311a2 0x28dc2e985df0106 0x9a415c4083941e) (w 0x28de0878b4e941f 0x23ec6104d038b4a 0x1340674d1f8172 0x78c0f78172809b))) (q (q (w 0x40a6c1c15f1afb 0x10542b94d878cea 0x362619d83c4882b 0x2f62041c0830e79) (w 0x746a14bd991f6 0x15940d888729b17 0x13f41c98c510bee 0x122c1984c518b42)) (q (w 0x14ac2b04d8d8906 0xd1413f88731afa 0x174c27e85f50bee 0x36345194d8f8b42) (w 0x363e3138d8f1467 0x17e26c8c5030661 0x2aba6c9c5a110e6 0x362c1104aaf821e))))) (q (q (q (q (w 0x20c5cb4d95878a 0x362e6c582228107 0x365e14a81c90579 0x2c0a6ccc19f0255) (w 0x2cc45d74b03812a 0xe8c04c809f0cc6 0x20c68d8095042e 0x21d2598c72b1932)) (q (w 0x12c411a84b504ca 0x1d9c10285a5021e 0x27c3318d0d175e 0x91464c80950132) (w 0x20c68d85c70746 0x21d610b8b310e56 0x326439680951415 0x85e68f821710ea))) (q (q (w 0x904302829d0829 0x85c5cb4415847e 0x2f740f58164842f 0x68c0954875821e) (w 0x1a1436082ee9417 0x68c01b8b318256 0xf8c61882430992 0x68c5984d1b8746)) (q (w 0x183c481835b0992 0xf7c01a869f052e 0x366e04187ab0746 0x367604c809f0cc5) (w 0xa5c232869f1a35 0x182a68dc0b90106 0x346c6cd4d9f8a2e 0x5f40814217842e)))) (q (q (q (w 0xbba6cdc21f1a37 0x18143608573098e 0x1054120823f0d0a 0x21aa20ac46507ba) (w 0xf14110833b003a 0x219c505860e9b43 0x2ec47d8da09417 0x118c232841507c6)) (q (w 0x81c10c80830d3e 0x2e5c10b83a31ae2 0x20e10b83a3158e 0x2f4210bc95109b1) (w 0x6044eb44158b2e 0x10e25e8c1a70d3f 0x10bc49244398676 0x1f5e31287d69b43))) (q (q (w 0x22926d1cbb10ea9 0x149c26c4da58216 0x7e46b6861e9b4f 0x11ec1984d6d8c6a) (w 0x1c606b80709b53 0x78c6d5c52d0ac1 0x1ce26d6c8730be6 0x10943e44daf8106)) (q (w 0x36ce14b84689b63 0x5ca6dac50502e5 0x21cc5c78979114a 0x43c0b081650356) (w 0x36de0d884da971f 0x16fa6dcc0371865 0x189440e4dbb8b56 0xb9c1f24dbd8b52))))))) (q (q (q (q (q (q (w 0x15fc2dd4dbf88ba 0x203e2cd863d101e 0x2d8625a82d716c1 0x9842c08cab0972) (w 0x24de087859b126e 0x25f42abc3130aad 0x166c2df810f155e 0x155c51b4aaf903a)) (q (w 0x31da2abc59b0962 0x16145574c7789da 0x2abe087859b0466 0x1ccc6e0c0b915cd) (w 0x2ed4217873a9b87 0x36bc49b8aaf0e66 0x2ed631d8996955f 0x1cf26e2c7030019))) (q (q (w 0x37026e3c0b91762 0x203c3964dc9812a 0xa0c64d480f884a 0x372e07787129937) (w 0x117c3b78c9b0019 0x37244078dcb0932 0x1845da87331b8a 0x2e3c6de805b00be)) (q (w 0x36bc2cd810f155e 0x24de5da8936901f 0x1d5a557c42f196d 0x1d4414b8965168a) (w 0x1024324875f0eb2 0x1d6c20a8261132e 0x1056407875d0106 0x2b3e22b82a9159d)))) (q (q (q (w 0x1d7420a8bd90ea9 0x1d6c5da8415901e 0x206a5ecc083101e 0xa5c555481b8b2a) (w 0x206c5eb875e9937 0x1d6c20a8bd90eaa 0x10a20ac80f0106 0x68c3054043808e)) (q (w 0x15341ab8548808f 0x2f6607587b6901f 0x105620a82491b5d 0x32de2d4862f0b71) (w 0x267220ac4150e55 0xe346d64a5794ae 0x13e416b84b69b5b 0x37362588b2a9b93))) (q (q (w 0x373e0b988db1b4d 0x17dc16485050541 0x9bc4708a988bef 0xc841b1830291c3) (w 0x143426d4dd1863a 0x2f405d84129ba7 0x81c137829716ba 0x375e00e882c9bab)) (q (w 0x1cf420a813b1ba9 0x1e926eacdaf0c5e 0x36bc3178dd516be 0xd646dc4dd5882a) (w 0xe8c1f187ab0482 0x376e01784ce9bb3 0x4e26eacdd50e65 0x32846ea4ddd8356))))) (q (q (q (q (w 0x1cb26eac73b082a 0x37546d787330c92 0x377e28a88049bab 0x19d4081801d0789) (w 0x67c4ee4de18cbe 0x379659d82411bc7 0x1cea668ccd109e5 0x375620a8dd5110e)) (q (w 0x1ec26f3c0ed11ed 0x102456c4de984ca 0x12c172831a95b3 0x1ea41588b3a9bd7) (w 0x37826f6c0b90f62 0x237459d8241033e 0x2e43d8826b04e6 0x28409d83a3040e))) (q (q (w 0xac43db4de1882a 0x1db43d88b3b1bdf 0x378620a80a11bc2 0xb226f8cd750591) (w 0x2ac26f9c28f01d6 0xb442cb85bb19da 0x92c6ea83a3078a 0x10540508daf1bc2)) (q (w 0xbac173886a99db 0x374e1728dd290d7 0x109c06a866d0ce9 0x21c13682670206) (w 0x8841e180030176 0xe8c1038d95043e 0x8841368102810f 0x132450540d5843e)))) (q (q (q (w 0x19b6447887b0c1e 0x10e61e284390785 0x21b243dc6610525 0x358a505c291052a) (w 0x161c5954d638522 0xcc26cac59d17d6 0x362c4164dd5872e 0xb5c6a885f49b17)) (q (w 0x26f26f0c59d0a06 0x37de12a8df582fa 0x33b46d7863b0e65 0xf143618d429bf3) (w 0x32c05980b70746 0x37e4361c0a101e2 0x1840334df9882a 0x33b431e872c80cf))) (q (q (w 0x24e2676cdaf1bf2 0x2e5a6d7c0b705d6 0x37e605086db8db6 0x1eac22b8cbd0c39) (w 0x17e26fdc5d30b52 0xe8c56384251bd2 0x9946f98b3a958f 0x20c44504df38f6e)) (q (w 0x1f243d8842504ca 0x105467680a10b2a 0x27345ec84a49063 0xe8c20487ab08ae) (w 0x325409549cd8142 0x37e44e68764992b 0x20c412580b919da 0x2c241514415882a)))))) (q (q (q (q (q (w 0x186a4e6c61d1063 0x1cd44c682a30a62 0x48a676c5d3050a 0x37f62e9861b06de) (w 0x23fa466c0ef1199 0x4fc06648ff81de 0x2e4103824111ba 0x165426a4dff8142)) (q (w 0x38066ff87470c7a 0x1d52701c4090e8d 0x165426a863d16d2 0x10545eb8e010c7a) (w 0x12d41428b989c03 0x17da5ccc96f0cba 0x2e404a80cb01d6 0x91c1418b170bef))) (q (q (w 0x18f42ca8ac69c0b 0x2b82563ce010afe 0x25743e08a9d1ad2 0x2b8607d84090c7a) (w 0x18f42ca8e050ea9 0x38042c2857f15c2 0x2772563cac717ae 0x1ec446e811b01fe)) (q (w 0x2e41038241047e 0x37ea702cac71c03 0x38146fdc74f0172 0x381e563863d082a) (w 0xcc2704c63d16d1 0xa8c0918dfd082e 0x1d7c4e187d51612 0x382e31e85951c12)))) (q (q (q (w 0x382c706c2830e55 0x381e7038e0b958e 0x2540df88ff0e4d 0x1d7c1238283162e) (w 0x16142d4874f1c02 0x2b1c31e84151c0e 0x1d7c1238996837f 0x38167028e0a962f)) (q (w 0x1e4c09088bd162d 0x18f470285a9189e 0x30a258bc1bf158e 0x18f43a385d30b52) (w 0x2b1c0df8b170e9e 0x26720dfc72d082a 0x48c15688731afe 0x2b1e07d84a4882b))) (q (q (w 0x92c5eb8e011bf5 0x2c5e31e85950b76 0x174c05c8acf0f55 0x2da45eb8b170ebe) (w 0x1d52567c72d0c7a 0x16e47018dff0812 0x1f4c2dd824b16d2 0x237258bc595159e)) (q (w 0x1d9245ec8bd0282 0x1f4c2dc8b170812 0x1d623e9c595159e 0x313a567c75504c2) (w 0x37fc3a44b1797ae 0x265c123824b0eae 0x18f42d58b170f16 0x1d643e88b98962f))))) (q (q (q (q (w 0x16542ef84e3117a 0x2c5c31e85810afe 0x2baa3e8c24b048e 0x2cec12086050982) (w 0x1cfc05c82070f56 0x91c12587d10e9e 0x130658b85a90746 0x1e32302cd23159d)) (q (w 0x1e7c5cb840908be 0x15fc302828312de 0x22f431e85c10b52 0x18162608b1709c6) (w 0x2841038df3043d 0x6fc3e9863d0982 0xa0c2fb82308fa3 0x16142bf85950e7e))) (q (q (w 0x10246d142318c7a 0x18f42e085a90ebe 0x165411888030172 0x130430287d10b0a) (w 0x6fe39687d3037e 0x12e2118c1ab09b5 0xcc2260c2dd022a 0x17540f982d716da)) (q (w 0x293c0f945f78966 0x1f462ce8b2a8c0b 0x1f4e0f985271055 0x200e39484e70e6d) (w 0x25bc52785870bed 0x1e7a2fbc4f70b3a 0x2a9a415c74f09ce 0x2a9e418898d0a62)))) (q (q (q (w 0x2032567c53109b1 0x25bc13e898d03e6 0x174c273879509ee 0x16940878dcc901b) (w 0x7ac46d815c962f 0x12c45ee810f1b4a 0x139c2fb879483d7 0x1e6c40687489657)) (q (w 0x1d242738794901b 0xb740888b4e96db 0x30a60908cf69733 0x25bc212858710dd) (w 0x21be2ce84f70ffa 0x1ce210bc21709b9 0x231c6db4cf7837e 0x348e28187ee918f))) (q (q (w 0x350a62ec39918b9 0x17dc3c64d7f8416 0x139c2fb87589b47 0x22f645e80829b6f) (w 0x804224844118d1 0x324a0d7c1af127e 0x136c224820114fe 0xec0228811118e)) (q (w 0x23c00680db05f6 0xb2c0d780e701d2 0x2ef407d84c10542 0x4ec59585f70962) (w 0x36dc2d0845709ca 0x117c6d18601117a 0x23e04184e7172e 0x1e7c2d788310245)))))))) (q (q (q (q (q (q (q (w 0x115c047880d0bee 0x1394273813b172e 0x1f4c3ac408f8106 0xa0c4c68de90eae) (w 0x139c272808f04fa 0x346c3d8408f8106 0x7ac3cd40db91ba 0x2c0c64c41af848a)) (q (w 0x33dc0478d1f0e52 0x1e7c27081ae811f 0x23c1418d1e835f 0x2e5c22f8732811f) (w 0x806047864303d7 0x20ac0d78d270ebd 0x18ac3208cf70106 0x2632047c201011e))) (q (q (w 0x1d420d7c55d0a4e 0x2b3a100c08f1a4e 0x1f4e2d7817311b6 0x156a406c2d710fd) (w 0x5cc19885270712 0x13dc4b78a4f0baa 0x1574182823090ff 0x21fc43985270ab6)) (q (w 0x12c45de84b305ae 0x13dc2d084e50ece 0x27dc1888d828463 0x9fc0f1855d0aca) (w 0x12d42c3896f10e6 0x8c43a0810f1a7e 0x23c3b5808309ee 0x8c610085a1037e)))) (q (q (q (w 0x5cc46d853309b1 0x15fc2ea85d70662 0xb4464b85f88623 0x229418885a1146e) (w 0x3454258810f1102 0x139c27087410ece 0xe8c10082310ed2 0x6fc047876b0106)) (q (w 0x15fc2e2898e8463 0xe8c68a8bed10be 0x8c4509899908be 0x1da427b84b30bbe) (w 0x13943b384b109ce 0x6fc047876b0106 0x2662188c2010b42 0x8c429f8a1317ae))) (q (q (w 0x8146ec487f8bbe 0x26404f82351103 0x17bc05c8821012a 0x12c451b84b505a2) (w 0x1da42708767021e 0x1684188874110fe 0x1dac04182310402 0xcc2047c1bf011e)) (q (w 0xaac0b941bf8a4a 0x8c60f489408403 0x1572188c52515e9 0x14b42ad487f8356) (w 0x21fe0db887e8a5b 0x12d2452cdb11735 0x16044b78c8b0316 0x18e427b859d0afe))))) (q (q (q (q (w 0x229647d88a4918f 0x12d249fc007022d 0x1ce20c1cc8b0306 0x4646e948a5914a) (w 0x1f7e15587de9283 0x135229cc5391229 0x11ec25044d58b56 0x19843de4915870e)) (q (w 0x28de28b8dde931f 0xabc3cf824d1035 0x65c4024acf811e 0x1414198817306a2) (w 0x17e42fd85d50bae 0xafc132826d04ce 0x10b42ca8de1011e 0x3c46268897084a))) (q (q (w 0x175c6da4af5811e 0x1ef42fc85fb032e 0x10b436382bf04ca 0x31340ea87c9084a) (w 0x165422e808f01e2 0x2b3c04781d515ea 0x265c40d87928f93 0x1f2404782af049a)) (q (w 0x189439e47c9914a 0x1f2647d87c9159f 0x37ea57ac4830661 0x1f263e4874f0c4a) (w 0x21ea581c29718e1 0x21ee0ea82bd140e 0x21ea595c0b70f55 0x32c15f80b304da)))) (q (q (q (w 0x75422f80f11656 0x21ee394808f0e6e 0x118c2ef83a30871 0x23ec43d8b9708ca) (w 0x33a21cc8a50f92 0x25743e047c9809e 0x21ee54e8d69094a 0x31c221cc4390e55)) (q (w 0x37f429c48a5851e 0x257612e82888a73 0x32c2595c1c90f79 0x3fc10e4b9b8a22) (w 0x313621c873897db 0x24e049841f0775 0x25221ddc5951385 0x11fc60b441f87fa))) (q (q (w 0x15f6122857c9293 0x13024e1c64515b1 0x18fc62e44c18b4a 0xa1e244828695b3) (w 0x31ca4c3c4e1130d 0x16cc5314c1789ca 0x21d6122887494c7 0x33b2038c00b00e1)) (q (w 0x9146b64c5d8c56 0x30360938c0c98d3 0x3352639c63f1b59 0x247c60c4c9386aa) (w 0x19e601886789833 0x2b0249bc249126d 0x18ec26a4c978b56 0x35545d34cb18b2a)))))) (q (q (q (q (q (w 0x37040474cd58246 0x33de22b841499db 0x24bc676cced0e65 0x346e39e86250b52) (w 0x1052693c2ab14a1 0x2ccc4b74d5588fa 0x32c43994b3389ee 0x1cd26b6c0b91762)) (q (w 0xa5c6b68cad995a 0x1ca468d80b9011e 0x360e31d894c9adb 0x368e39e8409196d) (w 0x18ec2048bd910f5 0x2e45d88b5f0eaa 0x1cca5eccd1b011e 0x2e45d88249176a))) (q (q (w 0x2ec66b68bd91a36 0x156a06ac67501a9 0x35442fe4b919722 0x30ca5dac42505a2) (w 0x15225ecc5150a1e 0x2ec439c4d1b8302 0x3546573878e9763 0x251a6b6c1010441)) (q (w 0x33a099c2fb0266 0x1cca6d6c05501da 0xb7418e4db19b8e 0x33c025831a9b6b) (w 0x371e19a86549b6f 0x18942d485a119ed 0x1ce46d88c4d172e 0x6b420b861e989b)))) (q (q (q (w 0x13dc628855d089a 0x25bc439852b15fa 0x2a5a628c6270ba6 0x32b267bc4b10a5e) (w 0x23c05c82971962 0x32b6626873d0e52 0x3552658c1d50291 0x32b42d4863b0b2a)) (q (w 0x10e639c8c4d0872 0x90a626c1ad0c3d 0x27c05c88cf1b72 0x2c624d5c9ab0746) (w 0x16a43f04cad8c72 0x23ec5d847e18b2a 0x2e3c16e8b1c9aab 0x2541248d730e06))) (q (q (w 0x1ce421c8d551762 0x20845da83c28873 0x13943c547038746 0x139439a4b1d8e8e) (w 0x1d2a5dac7291763 0x1e6a6aac4e109ca 0x183a6b9c74f09ca 0x117c42f89031282)) (q (w 0x36c6188833090bf 0x156a6dcc57f0baa 0x25bc1cc88730a56 0x13dc2e9862718a2) (w 0x2d461c38b5098a3 0x1cf242fc29710bd 0x13dc2ce81830e16 0x60e39e86270962))))) (q (q (q (q (w 0x21fc57e857f1b4d 0x21bc1e08873084a 0x167425884b305a2 0x189c39e470b89ee) (w 0xe8c0c1870b1b4f 0x20401a8dc68307 0x115c1f083df092e 0xf0400d82d1100e)) (q (w 0x35cc5c084250786 0x20c1d18183163a 0xe8c42f41838872 0x2ed40c18733011e) (w 0xcc20c1c4390106 0x156c22084490a52 0x13dc6b983991702 0x11040df470b8c7e))) (q (q (w 0xe646dc855b153e 0x1c2c25884b305ae 0x13dc2ce84390106 0x322a0dfc1830c7e) (w 0x1c2e2588ab70316 0xa3c075825f01cd 0xadc15f817306de 0x6140d8853d06e2)) (q (w 0xe6456c855b0382 0x18fc27b859d0e16 0x2b62073c2650c02 0x39c43983991692) (w 0x60c31f81bf10de 0x39e04783a309ee 0x39c0c1c8030105 0x11944d540e78872)))) (q (q (q (w 0x2e5c05c8c21037f 0x35f428087d284bf 0x21be42f8754900f 0xafc0e088c30ac9) (w 0x2cc1328d8a9187 0x2846108703016e 0x1cac27b859d0746 0x81c6b884128167)) (q (w 0x24746194413852e 0x233c067870388ba 0x27c0788b970172 0x371a54fc3a30132) (w 0x233c067849d0062 0x6c04c80f10172 0x2c761d183c30782 0x1cf20dfc1bf172d))) (q (q (w 0x160422a88731622 0x1f442c38d3f05a2 0x39c05983a3021e 0x26ec0b941eb83d6) (w 0xcc222ac5a110e6 0x11242c3896f18e6 0x43c6ca87d10882 0x39c05981eb0c7e)) (q (w 0xe8c6b880868167 0x1d642708756810f 0x1e2c270878c83d7 0x26ee07e81a48893) (w 0x167441082d1169e 0x312a5a4c72b1623 0x290a5dac16904ce 0x1b3c192842705a6))))))) (q (q (q (q (q (q (w 0x12bc5758bb51843 0x81c6b88b9d0d72 0x177c04d80a310be 0x23c073813b0746) (w 0xcc242fcb49097e 0x25ec0068215121e 0x1f4c5cc880d15ee 0x21bc3af85d30b5e)) (q (w 0x3694047859d0746 0x1cca437c0e70962 0x2baa42fc86f10be 0xc9425c86cf095a) (w 0x874168865501fa 0x300c3de83c10826 0x2ed41d187a71516 0x26c0518661040e))) (q (q (w 0x117c3364413810e 0x12bc5758c21052e 0x196435c86810826 0x26c0518b9d176a) (w 0xe8c1038d71010e 0x177c42f81eb0892 0x4ec21c808f0106 0x21e2ce80b301ce)) (q (w 0x6fa209c8fb1621 0x11f44ce41bf852e 0x18a42d787d302e2 0x104c64c81bf0ebe) (w 0x39c25f84b11b4a 0x7aa043c08f010e 0x2cc04180871bda 0x340a043c439011e)))) (q (q (q (w 0x5c6073808719d6 0x33b425f8a9f0e65 0x343460141bf811e 0x1e9c58e8099013e) (w 0x104e1d1878d0f2a 0x104c2708a9f0f15 0x23c67681bf0106 0x1cf20dfc0b30872)) (q (w 0xa5c2f785eb122e 0xd6410289ab046a 0x2e404f88cf1bb2 0x12fc1d18b970132) (w 0x43c2ce84b1096a 0x39c0438095011e 0x1cda043c1bf02e2 0x138439a408f8166))) (q (q (w 0x21c041808f0167 0xd6c63740878872 0x39e31d87dc811f 0x12ac2528b590f81) (w 0xcc20b8c44701d6 0x81622181bf8896 0x104e22b845f17b5 0x158a224caa70fa9)) (q (w 0x9c1e745eb873a 0xb8e17189010cdb 0x167c2e986ef0f8d 0x1bbe5fc849a8d9f) (w 0x28fa3e0c35b1865 0x2cac15e47d38386 0x100c43d485f8572 0x5dc2a6486f8c86))))) (q (q (q (q (w 0x6b40b9487b82fe 0x39e2d580e6835b 0x243e125863d1299 0x10943998bf70e79) (w 0x26ae0888900922f 0x111c3974a9f8962 0x2c460c5817295d7 0x16bc314847d19a9)) (q (w 0x82410f4b2b8ba6 0xa6c48e8c949693 0x90460788e3053a 0x2e410381a5047e) (w 0x143464289b896b3 0x2e445780b91862 0x1d545758b2a915f 0x21c40080b915ce))) (q (q (w 0x2ed63a8875f173b 0x1d445fcc297115d 0x4ec25f8b591843 0x464025816096b3) (w 0x69407e8241181e 0x2d645da80b9040e 0x30fa5acc5b5049e 0x9546774bb58756)) (q (w 0x238c0cf891d02fa 0x69459d8241181e 0x1faa625c0b9040e 0x250645c8b8b1282) (w 0x3ac43787550826 0xabc05c84bf0196 0x2aa209c0870ea6 0x111c56883cf0766)))) (q (q (q (w 0x2d62639c2d90806 0x12fc09d8c4b0826 0x32561548dfc990b 0x1124221844b0662) (w 0x32143af862b0b5e 0x2d6462587531002 0x2d6625f80870276 0x81c0d28a271895)) (q (w 0x2e1c4314a278172 0x2bac3af84030736 0x3ac5738b9d0eaa 0x21c3a980b90196) (w 0x289c2098750970f 0x24f2209c4bf181e 0x104c3af862b154e 0x15438b8b870ea2))) (q (q (w 0x32c0758a270e7e 0x16d45ac8251181e 0x1ce2209c0b9097e 0x21c397841301ce) (w 0xf8414e8bb4927b 0x289e05c8ba51716 0x32c6e188f90ec9 0x1e8a49ec93d0172)) (q (w 0x5dc15f4b599656 0x25025c3c26d0446 0x25324a0c45f0172 0x243c39c494d8496) (w 0x21c20987ff127a 0x1ffc5ae8b58973b 0x2e40438779088e 0x2d6605c876b1aa2)))))) (q (q (q (q (q (w 0x1dca5dac7ff1b05 0x2b9c2d58087116a 0x9345ac8bb50172 0x2ed60438413173a) (w 0x16ac5da82a50b7d 0x104c3ff824d16b2 0x1ce25accb9d010e 0x16ac4544b9d8826)) (q (w 0x1cbc5dac63d1153 0x2e7404384130ffe 0x2ed449e4b5996b2 0x1ffc5ac875b0ea6) (w 0x238a209c0870826 0xdc1f2475b84da 0x24f605e82410fff 0x104c04a8447157d))) (q (q (w 0xb7c1984b598e66 0x21c5ac872e973b 0x1f2605b87c896b3 0x308405c8b5d0e59) (w 0x1294201872e976b 0x115c399864315d6 0x33c45c83e501d6 0x4ec61f802f006e)) (q (w 0x81c05c8241010e 0x2eaa575cb3b053a 0x99410e872901fe 0x190c6f84bab840e) (w 0x1f02642c733091a 0x117c45c87eb127a 0x2bac1288bab190a 0x2cec147829d0536)))) (q (q (q (w 0x25c04e82070172 0x1f062098bb5097e 0x2e45c587ff144d 0x1d4c07d886e8fff) (w 0x25043aa486f810e 0x1f065da87c110de 0x1f04073c0e70e65 0x1f06043872f1282)) (q (w 0x1cf2437c4471655 0x67c4c74a278f82 0x86c0a78149009e 0x200c0ea8ca3057e) (w 0x1cdc04b809d0e52 0x30fa595c8f90e5a 0x33c1208295123a 0x81c5dacb3b1757))) (q (q (w 0x23e4595813b0172 0x27425f84490e5a 0x2cae39c859f012e 0x14bc2458cbd0c45) (w 0x2cac221844b0662 0xf8a595c5af0ba6 0x15a381c3e10e06 0x2cac5134c85923a)) (q (w 0xdca595cb590826 0x2d6603582f30716 0x2cae0438b2b0e5d 0x2cac5138cbd1625) (w 0x18942ca88a89657 0x21c3978b2b144e 0xcc41d88bde9153 0x30e42594a2795f2))))) (q (q (q (q (w 0x289c16a850315f3 0x25404388010ea6 0x22a43e0875f0826 0x1c345ac87168827) (w 0x122c3118bdb051e 0x110c22583310a5e 0x174c25f87590826 0x1d7c43787550b5e)) (q (w 0x21c3a988010f82 0x122c0df44139152 0x2bec53d8ba70906 0x16bc2e986271626) (w 0x21c40087530826 0x6fe45487c10ebe 0x118c209c3a907c1 0x1d4e1d58c128e2f))) (q (q (w 0x1d5614e811b10cd 0x1f060ea81d90e29 0xd0e1a183670661 0x20da05ec0bd1395) (w 0x167c27b82d916f6 0x110c1d883cc9003 0x14a42ae486f8b3e 0x7e45c084f7040a)) (q (w 0x2e439a8c790e52 0x17e406c82888abb 0x160c22184230d9e 0x167c583861d0662) (w 0x1b3e2e98a791b1a 0x1fbc0c283890ac1 0x5cc19884ff0a52 0x1b3c5d382ab0886)))) (q (q (q (w 0x167c2ae8d8d1ade 0x13fe53c85d30432 0x174c57d8a791b19 0x13dc385455d89fe) (w 0x263457a8d6e8e17 0x29e45b382a9160e 0x289e05c8c569397 0x1d2c6aa8a7b8242)) (q (w 0x1e54584817317ba 0x187c2d7850d0a6a 0x112c198848b1bfa 0x272c3ac87d90886) (w 0x2e446647598552 0xf2e1e584ba8fb3 0x1d643af82830bed 0xcc41558b069613))) (q (q (w 0xa8c5f942ab94a2 0xab45d342a3850a 0x161c4b74a518ba6 0x2d662988ac49657) (w 0xf5625d8cc507a9 0x9f44c681f31b55 0x2d9e2378afa84fb 0x1c025bdc48b1add)) (q (w 0x143458247018d06 0x2f6e0908920960b 0x2044087858b045d 0x343a5eec283048a) (w 0x2e44dc8939051e 0x100c1c384a097e7 0x32f604480aa9827 0xe4620183910941)))))))))) (q (q (q (q (q (q (w 0x11e65c284791b21 0x2e746c88b571705 0x2fca5abc4470b3e 0xdca458c0b91162) (w 0xa6c348406d80da 0x2c1c5bd82009707 0x2c2629f8b088403 0x2e160b781e9003d)) (q (w 0x1d62519ca791465 0x35bc1554bf38a7e 0x174c51984431b1a 0x2dec69342ab94f2) (w 0xf52519c5d3160e 0x1624142828305b2 0x167c57e87fd0b0e 0x1c2c27f428589ee))) (q (q (w 0x1cf427b859f0fde 0x1d445f9875e87ab 0x2c243b743d587aa 0xaae1ea82190556) (w 0x23e424d83750ab5 0x1714304850d050a 0xaac22f84f715fa 0x9f613e8204850b)) (q (w 0x182428686050ac1 0x13dc13e896f0b8a 0x63c00f427d88be 0x9f447c407b80f6) (w 0x109424c849706ea 0x63e155845f050a 0xafc1ba81c10ac1 0x182428680f10936)))) (q (q (q (w 0x17141328d2d08be 0x9f627b8afd0ffa 0x2c1a142c2651185 0x1cf41028735114a) (w 0x8642cf870b0e52 0x1fbc39e42ab84fa 0x2fdc27b859f0556 0x812155c27d084a)) (q (w 0x9f439e872b1466 0x7a403d43d58556 0x1c4c439806f071e 0x3ac079872b040a) (w 0x1be2258425124a 0x1ac0898b8502e5 0x81438983cb071e 0x249407580f30e56))) (q (q (w 0x25bc52785870b16 0x112c15583d500de 0x167c0c7827d084a 0x2bba037c73309ee) (w 0x273a0c7c5351b1a 0x94416341e981d6 0x1e40258b3c84a3 0xdd41bf871900d6)) (q (w 0x69c2a44079893a 0x1cda13ec9a7100a 0x2e41f042ab80de 0x177c1c7cc430752) (w 0xddc61d8499010e 0x353462e43cb8936 0x345439543d58e5a 0x13fc63d83d489ff))))) (q (q (q (q (w 0xb2a1eac7290e7a 0x187c07b850d1586 0x12641bf84570e2a 0x2c142a44535893a) (w 0x14d40f485618382 0x37f42d787491aaa 0x1f542758425040a 0x1d043a788310fde)) (q (w 0x9420f4c59f0e96 0x187c28685490382 0x115c10c85b50552 0x1cdc39684e70932) (w 0x1e540578ae484a3 0x16bc2458421040e 0x1da419888311bfa 0x1584165442181d6))) (q (q (w 0x1fbc27582051062 0x3ac2cf85d30bf2 0x1084273872d0a6b 0x13ac03781e904a2) (w 0x10943f785030a0a 0x167c2e985f90886 0x1d643b4425187aa 0x262a210c25100de)) (q (w 0x70416580f714f6 0x187c2d7850d0a92 0x126422b82a90246 0x17e421287ef09d6) (w 0x1084273859f0ba6 0x48e03783d503d2 0x194054811513d5 0xcc40c781ff00f2)))) (q (q (q (w 0x14142da81230ea2 0x110c21287ef0a06 0x9442cf85d30bf2 0x1e603783d50842) (w 0x7a421084e70a69 0x23e403c806f07aa 0x1cd203cc73d00f2 0x117c091cc291282)) (q (w 0x1bc39b872909ce 0x2254394407980f2 0x3c4155826500f2 0x6c4626418f80f2) (w 0x2f2424c41e983fe 0x17e427584250a92 0xa3c39e85d30fde 0x7fe0ea859f057a))) (q (q (w 0x9462cf8d2b0bf1 0x7a46ab8375003d 0x1fbc24584eb0a0a 0x814389873d00d6) (w 0x944157859f0896 0x1ca40ff80eb01e6 0xaac0c7807900de 0x12c457b8204803f)) (q (w 0x35542e98b6d0bf2 0x1bc2cf801f1056 0x232c394401f831e 0x7e03c82ab003e) (w 0x22ba035c50f18b1 0x1be2868c870c0e 0x358a00fc01f0e65 0x1e615f82b903a2)))))) (q (q (q (w 0x33820c7cc410875 0x1d4c66f41e980a6 0x18240d3851c83ff 0xaae2b487af04a3) (w 0xf7c1f0803518dd 0x1086315873c87ab 0x1bbc1c7443b8e5a 0x177c24c849b0876)) (q (w 0x10ee246801f010e 0x112e396845f0841 0x10ee246801f0876 0x7c21d844b1875) (w 0x2dcc3b3443b891a 0x112e2cf864109ee 0xcc228ec45f0e79 0x1cda29ac3950716))) (q (w 0x1586246801f0c82 0x10862468421003d 0x158421081230e51 0x123400f862b0a3a) (w 0x200a091c43b11f2 0x1086246801f0c82 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3099287203109908037636),(4,1040455223477985427),(15,77380587516760990008942679),(20,108312298430598),(25,468430992672219143),(33,999908529421893767),(35,572024227046481959),(38,17593662578695),(43,1475820599486753849348),(49,1121523314164293729),(51,569517103277352646072947966097),(53,4685981958661636169750),(54,8781650092566125265031),(55,127002116743255),(56,8302021209458690121872),(60,1819516376227217440),(61,62871669742819887916654734),(63,7674638251220450508936),(65,66527433515093),(67,16979255381),(71,4095636601008636354566),(72,12081062043),(73,117661972979867),(82,1004420927289540672),(86,14228299911),(89,126451958292585),(94,47832111587335),(106,117268202818066882914058244),(109,1315097823993462788),(111,999917878961037335),(114,1035950524204638342),(115,1139547610426286176),(134,7859141737249454235781),(142,31131979875570177766735876),(145,626462041376947899604946051136),(153,136904701239431),(158,2398355985748044693545),(169,132506252386440),(182,220455974060076),(184,9445872500154570547233),(193,1080956277666537557),(199,4575211414528975290444),(201,138554573168781),(202,1098999269854716114),(206,13503521126143398363185),(208,3355828239),(210,3557064724),(214,105015844151468),(215,633901773564598946090261651632),(220,9187451443338951557268),(222,131957436235919),(223,139103724535895),(231,35738154803217),(244,1842020079101992969),(245,8855473082259047522356),(248,563003284902903825),(249,132504104681649),(250,9445818463005818855569),(255,1842023930479697924),(256,1153061708514320556),(258,139103053717710),(267,76775866424604137023193254),(278,846777897163456660),(280,8892267488468502978696),(283,69827377741886),(296,906210496653181138927253831743),(303,572013233608237118),(304,136905372737720),(318,20605326104470140549101725518068580396),(320,77380144655275690485457056),(322,633898146602460918609097531424),(323,1148557009375387829),(325,1148553160883421371),(329,1819524072808636460),(336,12953575596),(337,9408979023553701093565),(338,977386680309416000),(341,110621398472192531379150926),(349,4169256928723025002513),(368,9335174030111373131952),(369,1017934476562047109),(384,1040455773166313607),(392,1108018014988288207),(404,224306412503116),(406,138553499295956),(417,131406270963909),(423,1148557009912430780),(434,136904701567144),(448,101553310987325458780332041),(455,307037542931021509023071060044),(456,9445746397716005167309),(470,14757823148216879308818),(477,1148557009912176828),(485,9334561461387548876832),(487,990910679573102740),(490,30831076793430702073430092),(491,4161183766),(499,9187586565073077551230),(502,999917878962077846),(504,1121530463808921815),(505,140202229817479),(520,441403896880578610),(521,51683154124822),(522,77380661434359821083852981),(525,999887088206897294),(527,127008694296791),(528,626462042299496781819295834199),(540,139096274690133),(548,9408979022453518598337),(549,9482765997097880436800),(551,140754200207544),(554,9445872497403442348204),(572,9408979012007621247189),(599,27381252195),(603,15839297700),(606,130857387319462),(608,15168086149),(617,103914922221588),(618,1153058410180960481),(621,130857387475110),(623,140204444623032),(639,139100905013300),(640,77380144857956366622785709),(643,1099002567651074212),(654,139644487065687),(662,9445818463005819134127),(666,14631444625),(668,633902378470275652120437309614),(683,77682782190776389461254313),(686,77380661434357070223302709),(702,9408978994412616229012),(734,1153058408234418357),(736,140754200232120),(737,192970331111500),(744,14905536733288342437946),(757,1153054011731345553),(763,1153060609002578108),(765,1153060608667254972),(767,46733271146546),(770,9445872508949119860913),(777,77682892848727232232439986),(783,1153061708313116862),(784,123709488226454),(810,342311506039324676),(811,213856219611140),(812,216055242866692),(813,218254266122244),(814,136905037201604),(815,213858904293420),(816,222652312633348),(817,224851335888900),(818,81919790981188),(819,161079661477892),(820,2292152472784079615701248995540996),(821,468430992672604201),(822,8117540287062857785477),(825,3318049),(827,3252517),(828,342312608973602825),(830,3350821),(831,3186983),(833,3252519),(835,3350823),(836,216057927548972),(837,213861052039244),(838,217707194990636),(839,216060075294796),(840,222105241501740),(841,224854020571180),(847,4021678471983831351342),(848,3350845),(849,3187007),(854,3350847),(855,9445872477612233072813),(857,3219781),(858,3252549),(859,3318085),(862,3252551),(863,3285319),(864,3318087),(865,436896998315532341),(866,220458121805900),(867,222657145061452),(868,217709342736460),(869,14647120165776485146642),(870,26643054691),(871,633902378470253119276343345332),(873,3318097),(874,3252585),(875,3318109),(877,53332153114644),(878,3318111),(880,1947346557761475254684861759275012),(883,77380661420849022000414892),(884,18135842856281025699545094),(886,140202833862860),(887,4685909895568966672416),(890,9002839869818506739859),(893,2990417),(896,3006759),(897,252569087675446006927650267140),(900,1085491219751551112),(902,508960088569397265),(903,98964435640381),(904,77380144799411771899838671),(907,69825095983126),(913,1080943079768596521),(937,6308945939),(938,69822545518633),(941,35737685041172),(979,463924093772251215),(980,46732801212438),(981,51682885672982),(982,563009333223923780),(983,69825297276990),(984,5704745013),(985,9408812373322977894598),(986,468430990793293846),(987,5838733332),(988,4685981958661636407358),(989,1153061708313116883),(990,1819489987679658030),(991,123710025089228),(992,756683909819277361),(993,51682885394454),(994,1148557009912430812),(995,9445881522748330311893),(996,47831507533831),(997,9408839395470833500310),(998,140754200223957),(999,972894631594729605),(1000,139104396001444),(1001,571992889958408224),(1003,9408979025203170083004),(1004,53332152754193),(1005,1139547611097399511),(1006,1153058410315129045),(1007,17114325164),(1008,140204713124056),(1009,563017031214342189),(1010,4464621033075656753200),(1011,1040450275608510614),(1012,1121520016703504534),(1013,572017632124526614),(1014,9003024536647971258573),(1016,15101255815),(1017,69827176415297),(1018,1153058408301502633),(1019,9408979022453115945148),(1020,42041906573270440252408935167459459104),(1021,136905774579798),(1023,4685932413567103205380),(1024,1139543211373142164),(1026,3320765255823988736044),(1027,42540468476325277654113990845044048041),(1028,117110136283270),(1029,118210855846020),(1030,139104597328077),(1031,508966138500735024),(1032,9445872513898734166197),(1033,508963935249268753),(1034,139105066664108),(1035,118761014739080),(1036,1108004270019068039),(1037,140204713124024),(1038,1153058410314768553),(1039,8892199939422498881672),(1040,47834460618772),(1041,69825498669118),(1042,1139543212849635536),(1043,1139534415481462938),(1044,77380587521269540660576461),(1046,382843355748802580),(1047,8892402623948336406704),(1049,9445881518900643610814),(1050,8892199939422498898056),(1051,118761551708308),(1052,508942496181854240),(1053,572019279445434400),(1054,9003029011654390005852),(1055,7969876198701979140116),(1056,69827377725500),(1057,1099002567919771844),(1058,134155586904269),(1059,1085498366040318128),(1060,1085498365838753873),(1061,69823350833184),(1062,69823350849574),(1063,136905708208312),(1064,572025878327337013),(1065,4026966052),(1066,137997098778716),(1067,15168348324),(1068,74357940935341590908985522),(1069,103913848479780),(1070,563000534983155732),(1071,14905478154053499658272),(1072,33854018585810625662386222),(1073,69825297129494),(1074,4649007398023202455628),(1075,4161183782),(1076,9445881522749001547998),(1077,31133160660864922755940356),(1078,2140029502323630850052),(1079,1139531116745236676),(1080,9298258023415256023236),(1081,139100905971886),(1082,106115020169352),(1083,12818202662),(1084,11207589910),(1085,508963937866588197),(1086,108308070047826),(1087,1153054011597119655),(1088,54103193955405590618587140),(1089,76473634987712128386293907),(1090,130300517498972),(1091,563003285574426677),(1092,405366852517666820),(1093,4612235508163824574497),(1094,69827377856604),(1095,69823350874150),(1096,54431530385428),(1097,8523227183),(1098,508942496047636512),(1099,53332622934081),(1100,140754200477912),(1101,50583239565348),(1102,563000536660975669),(1103,1153054011731607725),(1104,140754200477880),(1105,382843355278901268),(1107,563003284097843253),(1108,1139537711398051893),(1109,140754200477909),(1110,5838979110),(1112,9445881440825787473990),(1113,140204578291884),(1114,136905708183736),(1115,6308945990),(1116,69825498636358),(1117,3557081110),(1118,544983389372325929),(1119,563017031214440493),(1120,140754200355000),(1122,68725181521973),(1123,9335174033410109112488),(1124,9003029011654389760085),(1125,572019281593114665),(1126,53329065590801),(1127,5839142982),(1128,5839167558),(1129,74357940935341591244529842),(1130,10805764116),(1131,563017029805252677),(1132,4132561614353581309996),(1133,1040433780048076967),(1134,5704687652),(1135,53332488618001),(1136,563009331411722260),(1137,4026966036),(1138,68723839246356),(1139,563003285440167968),(1140,495453140528119846),(1141,563009333223923732),(1142,10804690952),(1143,106115557138606),(1144,68725651431484),(1145,563000536661000252),(1146,46732801359908),(1147,508942496047562769),(1148,12885696545),(1149,12080291861),(1150,9335178535359059820717),(1151,53329065574417),(1152,124259109470341),(1153,69825297104934),(1154,62128917282833),(1155,122602056810528),(1156,563003286044188704),(1157,9408965512754617868478),(1158,1148553160883396798),(1159,9335174031760170688681),(1160,2751725575),(1161,47834460635158),(1162,1153045214430691535),(1163,1144037465486188609),(1164,963876433934598160),(1165,29139205685253),(1166,5838544903),(1167,3136320334185749331972),(1168,5839044646),(1169,53330676514864),(1170,572010485164728352),(1171,138551351550127),(1172,1153054011731583152),(1173,1067421839351357493),(1174,1013430876867526816),(1175,140754200477921),(1176,1099002567651270820),(1177,1067415241476603952),(1178,972891881876004997),(1179,136904298635433),(1180,4058752127208035762198),(1181,9076798001593969074199),(1182,51682885386247),(1183,810742502202318983),(1184,127002116628567),(1185,572024230469492830),(1186,135255434125478),(1187,136904701427878),(1188,1148538315932745878),(1189,9664208929),(1190,9445854496202427998377),(1191,5192920848324896149784143857320140),(1192,1144046262788087982),(1193,2576175538225075449395465706487852),(1194,57181517570055),(1195,495453140528185385),(1196,563017029469773901),(1197,9445746396616225038496),(1198,864796144500637868),(1199,69827377872990),(1200,76473265944736015861588117),(1201,9445746394417134698656),(1202,136904701575352),(1203,1108012517093335079),(1204,1153054011731746992),(1205,1108012517093662791),(1206,1099002567047020653),(1207,1153060609606951100),(1208,8855473099851636269140),(1209,1108012517093875847),(1210,572025879736934494),(1211,9445881518900173889726),(1212,1022420481855627428),(1213,140203236073607),(1214,1022418282630906004),(1215,9408852906269715513494),(1216,9372026932528314458153),(1217,936845490254913671),(1218,1040450275138142343),(1219,4686017992406793510960),(1220,9408947495607329104049),(1222,139101174472878),(1223,19647295310230786880356356),(1224,135255904018630),(1225,8855301925678172479529),(1226,69827377872958),(1227,140754200305848),(1228,1157564208629153856),(1229,9445881516150925017260),(1230,9445881518899099713708),(1231,26642407428),(1232,1837530776884428881),(1233,563000534983155748),(1234,34088216174613),(1235,4575283472122610548780),(1236,490942942623146004),(1237,124259109511301),(1238,507923),(1239,53332421550148),(1240,572010485097603104),(1241,1148557009375387838),(1242,1153061709319692478),(1243,633902378470248625024578281678),(1244,5839044670),(1245,11073396756),(1246,4575080794195117850668),(1247,4575067281746565644332),(1248,140204712845505),(1249,1121528813467713696),(1250,1148536666665402575),(1251,1139529467276443853),(1252,14967038156),(1253,9445881522748665798849),(1254,77380661434362020241326273),(1256,508960090381459488),(1257,14430036070),(1258,4685981960860727042128),(1259,2361457992901419450412),(1260,37782916774043436552929324),(1261,4648867771589467684908),(1262,4648867771589669011500),(1263,1139531666433941652),(1264,68725651243067),(1265,9408965508355497582782),(1266,14429642884),(1267,69827176046639),(1268,9999482888),(1270,1148550409084174481),(1271,127008492937429),(1272,1108007568553975958),(1273,9408979023553701462238),(1274,9408979020803647135934),(1275,1139542110049312935),(1276,468430990793490473),(1277,3288719382),(1278,27491079413798),(1279,68725651152941),(1280,68725651284027),(1281,1135029716073300092),(1282,9408974517205159870566),(1283,46731995906053),(1284,3837386691975785865248),(1285,2398360480549229871108),(1286,9445881516150924902576),(1287,562985691710447648),(1288,8523595835),(1289,1157494381789184064),(1290,9445881516150925017278),(1291,15973802199),(1292,140203907670231),(1293,572024229395554336),(1294,572025876515348512),(1295,73751743860435318383739014),(1296,468396903785209861),(1297,5172638446277990141194655717916862),(1298,127008023158934),(1299,495453140528324646),(1300,999917878962077719),(1301,972895727079120967),(1302,972895723387936791),(1303,572024229395554366),(1304,69826370846779),(1306,68725181653069),(1307,38387564236874176417710124),(1308,68725584339004),(1309,140203907670182),(1310,1819489987478298665),(1311,571992890025566240),(1312,9408947493957323702462),(1313,50583642480708),(1314,9408947495606255362220),(1315,1153061708313116865),(1316,131400163344478),(1317,1040450275608494216),(1318,138553499295951),(1319,1153060609002537147),(1320,9445881522748867182783),(1321,9408961006405741690977),(1322,77380661402830224773333190),(1323,9445881518900375175340),(1324,1824027674583752780),(1325,1783495277937418316),(1326,1121517267924459668),(1327,8523287566048020906046),(1328,1121518367436087446),(1329,8523395679381877997718),(1330,119861197504711),(1331,118211795656837),(1332,562985690770808864),(1333,1108004270019068111),(1334,9076838540037124849798),(1335,118761216065669),(1336,73752444949314404689027219),(1337,604169449115801793768163287122),(1338,633902378359595187678180262094),(1339,8523395679932774531204),(1340,9445881522748665798861),(1342,1148554810553671896),(1343,1144046262788169902),(1344,549493036985049138),(1345,1468220762757849127),(1346,200665972908036),(1347,4132561606656395673604),(1348,277331515423093440838376136765),(1349,56629211316271),(1350,56628204453895),(1351,31131979902594524645572612),(1352,88255421988844984502124548),(1353,1148538315999994054),(1354,42374132388109497791028127430919815206),(1355,1148554810150936802),(1356,563017030878896181),(1357,9445746397715736682656),(1358,1153045214162182304),(1359,127007888580741),(1360,1148550411634352305),(1361,13154680941),(1362,1153054009718317232),(1363,1148557008704118973),(1364,9335174032858675683512),(1365,572019281996005438),(1366,118761685311583),(1367,563003285574426692),(1368,16577495204),(1369,1099010815397634221),(1370,1121527164602957921),(1371,134156258173092),(1372,9408961009155393331384),(1373,136905037242564),(1374,9076770979996407218326),(1375,123709823819924),(1376,1139547611433148600),(1378,136905171460193),(1379,9445746397716005191873),(1380,572019281391935567),(1381,14765711573),(1382,16711868600),(1383,141304224751742),(1384,123709823819986),(1385,1153054011597529264),(1386,563003285842878496),(1387,563000535318634528),(1388,139104395993264),(1389,9445818456959444770976),(1390,52232909922324),(1391,1126036811544150194),(1392,139104932864193),(1393,9187469459386929922181),(1394,56628204609558),(1395,53330676203540),(1396,572019279445360657),(1397,5131927525660838585172564799275012),(1398,9445881516150320775343),(1400,990910679573217428),(1401,9445818456959444811991),(1402,140202699505868),(1403,140203236540623),(1404,9003074078442895474836),(1405,9445881521099398504670),(1407,9445881516150522241214),(1408,1067452079008948356),(1409,572013781887393833),(1411,1153061708514320574),(1413,2140029502325107499012),(1414,15503892644),(1415,15839436964),(1416,103916332499109),(1417,1148557009375518910),(1418,47834460495904),(1419,1139543212379513001),(1420,1153058410180960472),(1421,35738288988177),(1422,436899747228983361),(1423,140204444623064),(1424,69827377741889),(1425,572024230469492801),(1426,8302007727800557535380),(1427,9076798002144061571207),(1428,1121518367436087431),(1429,1153060609002856636),(1430,140754200355032),(1431,572025879736934465),(1432,30830486412029407640477702),(1433,633901773896676373713825243317),(1434,12080816263),(1435,633902378359608698477062373582),(1436,1153058408301600949),(1437,5838979125),(1439,572025878663061569),(1440,139102651064525),(1441,118761685901447),(1442,572025879736934462),(1443,9445818463005819019433),(1444,32989308690452),(1445,77380144857966262831538351),(1446,118761551200403),(1447,134155922342052),(1448,1013430876934627488),(1449,69823350931504),(1450,118761551691974),(1451,77380587521267341637361870),(1452,1148554809680715873),(1453,69823350849558),(1454,69823350874134),(1455,69824827367477),(1456,76171329727817776872530084),(1457,562985691106394148),(1458,105565532782645),(1459,77380661420846272550281435),(1460,1153058410314866869),(1461,1153061708514320560),(1462,8855473075661977755750),(1463,103908211408928),(1464,134156258173124),(1466,132505581297871),(1467,1108005919353659542),(1468,9076798003793396162710),(1470,950367285595668612),(1471,1085491219751534728),(1472,140204713058524),(1473,1819524072674279468),(1475,292763115857379348),(1476,9335178535360133562461),(1477,51682885287958),(1478,1144046262788145329),(1479,1139511872942579848),(1480,633898146602645631622950027460),(1481,1148548762367180998),(1482,4685878361574743728172),(1483,6308946005),(1484,134155922120837),(1485,34156250045217882449068076),(1486,119861063303365),(1487,563003285440069692),(1488,1148557008301613246),(1489,15101280465),(1490,6308945982),(1491,77380587633871626241040558),(1492,74357793311820262300000297),(1493,16949421676844442608463358525536616452),(1494,563000534513369133),(1495,47834259144711),(1496,126451958226985),(1497,15838257189),(1498,16949421676841420293914321952599851012),(1499,4686036006804967399511),(1500,9194176532),(1501,9002961468658854166676),(1502,139103388999853),(1503,14430150804),(1504,14295916708),(1505,140204444229813),(1506,626473226744648405331644784657),(1507,9076874571584802177199),(1509,1121531561575383221),(1510,9261373532570748764310),(1511,631423777755100336306609701014),(1512,33551713172779043142451252),(1513,572025879535558743),(1514,1148554810352263352),(1515,69825498636373),(1516,38387564236863727164506116),(1517,56630687875113),(1518,77380587606836832525263017),(1519,120960574963860),(1520,1108012517094137991),(1521,140204444393665),(1522,1067471872701530248),(1523,6308945958),(1524,1148554810352263394),(1525,1139548160853287132),(1526,270245118056177705),(1527,508960089911697440),(1528,1148557009979580604),(1530,12839492372788973043793),(1531,572010485164728385),(1532,127002116546625),(1533,563012080190726176),(1534,4612122914324513988628),(1535,77380624486822979638263982),(1536,139103322153170),(1537,1837521980522930254),(1538,9408979023553500029150),(1539,463922444504473622),(1540,5839044627),(1541,4094124070),(1542,57181517258799),(1543,5838635016),(1544,9445818456959444811989),(1545,9445746397716005167311),(1546,4649011904371877331020),(1547,544992182982221832),(1548,37782068160772245918105604),(1549,5838782483),(1550,563017029335531597),(1551,13503584176538181550119),(1552,8523260552146838020148),(1553,9408852905719624155286),(1554,53332421533776),(1555,508963937866604583),(1556,4685981958661636603945),(1557,307043285955930541509908742220),(1558,999917878961578119),(1559,69826371084375),(1560,69826370846742),(1561,3763487110841554223108),(1562,46733271195701),(1563,9445872513900345000109),(1564,1022438075987951764),(1565,53332622811168),(1566,9482747966750479745108),(1567,30829305680793252013326340),(1570,963887429252333654),(1571,1112523263144820949),(1572,1085498366040055973),(1573,459414994304696340),(1575,136905774579814),(1576,1148557009375363253),(1577,1819489987612450848),(1578,495453140528029734),(1579,495453140527923222),(1580,495453140527947798),(1581,69825901010991),(1583,14227513365),(1584,3542193746401240399948),(1585,38388006877664403509452853),(1586,4686022496006420889679),(1587,105565801316527),(1588,77077913330981370791895209),(1589,563003285440184340),(1590,572025878663061566),(1591,3763541157889266212870),(1592,56629010014249),(1593,1139534415078523012),(1594,46732801130504),(1595,37783101318059662709833774),(1596,56628405936150),(1597,56630687735849),(1598,572018181947047958),(1599,68723436593172),(1600,9445881521099197178046),(1601,999903582089379975),(1602,3209913622707235266564),(1604,468400752277372945),(1605,9003074081739215569064),(1606,549493036447842323),(1607,1787996129121157170),(1608,69825498636353),(1609,572019280922157135),(1610,9445881522749001294017),(1611,1139547611097522360),(1612,5839167508),(1613,572019281996005441),(1614,562985691710398512),(1615,1842007985816510510),(1616,563003285440045109),(1617,53330676531248),(1618,4685941425713019625513),(1619,161082346160172),(1620,68726725238869),(1621,1112492474403037348),(1622,9335174031760842088664),(1623,201764276387884),(1624,4169432570756484874276),(1625,69827377856572),(1626,116004651442196),(1627,1148554810553540824),(1628,68723839246372),(1629,572010485164728400),(1630,98966181159044),(1631,255033179472752825838554226692),(1632,31131979916107522685370389),(1633,261234070107906052),(1635,103907406004244),(1636,27203708975707365268570116),(1637,68723436593188),(1638,4161232934),(1639,68725584339012),(1640,4132561606655657492524),(1641,218255205761028),(1643,17531121683047830522052612),(1644,8523726907),(1645,68726725271643),(1646,15053106176229332729888),(1648,224855966539780),(1649,68726724976693),(1650,27203708975711765798461486),(1651,563012080190865453),(1652,15053052124237509902368),(1653,108307734503444),(1655,30829748429675369062522886),(1656,4612235519711716900941),(1657,1010196855158192875277879296077),(1658,554003234286264358),(1659,140204444541135),(1660,1787976882365546500),(1661,563017030140862524),(1662,4169432579004164341805),(1663,14647097629632178044934),(1664,47831507435527),(1665,127006747828393),(1666,572013782290120726),(1667,508963938873499696),(1668,468412297619251205),(1669,9408979023552627589310),(1670,15089900570890291265540),(1672,572025878461669447),(1673,572025877991931983),(1675,562996688169050163),(1676,22541464928263),(1677,4169459613796068098093),(1678,14462814842529937571886),(1679,12080308309),(1680,68726725025851),(1681,9445881522748867059900),(1682,4501469469831491633191),(1684,69827176546369),(1687,1153061709319823535),(1688,1085491219751551172),(1689,468400752277233669),(1690,292763115857453076),(1691,69825297096763),(1692,140203907670214),(1693,1639378441399410732),(1694,1783494178157273166),(1695,139104395755684),(1696,34156139369264186913251367),(1697,3136315798696392441860),(1698,46732801286149),(1699,68726725247027),(1700,1157564200911634496),(1701,9445881521099398504638),(1702,17114783846),(1703,2662693),(1705,135806062526660),(1706,1080956277666685031),(1707,4169450606598088564777),(1708,12027628455864977121286),(1709,77380661294670157846200361),(1710,140203907670055),(1711,1315111018065862660),(1712,4649011904371877314631),(1713,222105711403052),(1714,14905532197248759570464),(1715,123709689569484),(1716,139103322218702),(1717,10805051408),(1718,238718270792957957),(1719,1153061708514443439),(1721,9371981909726180876393),(1722,12953329760),(1723,1148550412037005503),(1724,1099010815397568681),(1725,132504305901737),(1727,25692699171557777468342276),(1728,563009333223759925),(1730,67623992074276),(1731,1747420847360221188),(1732,418881500093194260),(1734,17114587340),(1735,9408979020803512639657),(1737,9445872513898734067886),(1738,1139543211977179300),(1739,62126769430560),(1740,10847144917140509089798),(1741,88253540411941717050294276),(1742,224855832305670),(1743,572024230469156911),(1744,4686035998007800537120),(1745,136905574064254),(1746,139103388934313),(1747,141304224686206),(1748,123710025187532),(1750,35736879546385),(1751,495453140528324615),(1752,9076883578784057082060),(1753,105784551419033652879171647),(1754,118760544469125),(1755,936857587297812502),(1757,1121530463137759416),(1758,1148557009911980201),(1759,463924093772226582),(1760,53332152950804),(1762,6789217063576334811268),(1764,16174915748),(1765,9664471073),(1767,74357830277398993468489897),(1768,8486475169086804394118),(1770,1085491219885859022),(1771,3136216737647807332357),(1772,30830818516475327010717700),(1773,3837386691973973352455),(1774,126455716831366),(1777,4648867771589668995111),(1778,311987186397950437611635310614),(1779,62126769537041),(1781,114362363207689),(1782,47834460594229),(1783,391848905937494036),(1786,4575080794195117850661),(1787,4575080795294830805029),(1788,53332153114677),(1790,9445881522749001294014),(1796,1139547611432755381),(1798,139101174472756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596744,get4 s2596744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139c272844b0ed1 0x7c09184210e82 0xd4c45b4123891a 0xb941ee8db686a7) (w 0x177c1a9818e87bb 0xd4e61d849b010e 0xc6c61c804b13d1 0xf7c17282d90966)) (q (w 0x167c27b83530752 0x126c1ba8499084a 0xddc1c743538e6e 0x126424d8c3b06a6) (w 0x369a1a9c0870bbe 0x307a1c7c73708be 0x1c140a485490242 0x9f4363817d0302))) (q (q (w 0x174c3fc837b04aa 0x225432882bd04ca 0x1ca41c7853f03aa 0xd4c22f845d08b2) (w 0x7c2da859f0bbe 0x3c409182af091a 0x12c439a427d8246 0x1ca427282d90966)) (q (w 0xd4e27b827d0b3e 0x8962c9822517bd 0x8941c7c3b10661 0x20342598af70bda) (w 0x12c42d78b0d037e 0x19445b682d90ba6 0x16d42cf83531aaa 0x48c157848d003e)))) (q (q (q (w 0x19044e5401f84fa 0x8963208b468247 0x1dba05dc0bb19f1 0x117c2ef8a130aba) (w 0x1094142427d8a7e 0x174c5c0862712de 0x18ac523428589ee 0x108600c810286a7)) (q (w 0x272c59d828f0d9d 0x18042ef8a130e6e 0x4640b1443b8432 0x2e406782410096) (w 0x7042868353049e 0x63c19f854d0a8e 0x16d404385df093a 0x27404b8c84849f))) (q (q (w 0xdfc05c80cb019e 0x115c22e8459049e 0x86400f813b0796 0x3502127c43b040e) (w 0x18ac3e3873509d6 0x151c19f818e86ff 0x1d9c26482e70797 0x177c24b842506fe)) (q (w 0x954471444b810e 0x21ac356809d053e 0xddc1bd89a118de 0xf941f083a90896) (w 0x6fc300893d0ea6 0x9040cf843b0432 0x112e59d82070172 0x1f41bf838b0409))))) (q (q (q (q (w 0x6f445881f700c2 0x18ac1a987350e26 0x25c33141bd8a7e 0x6f43964353813a) (w 0x90422584570926 0x93c07580ef0172 0x86410381bf0876 0x15f439541bd803e)) (q (w 0x2e406580950e5a 0xb2c0fb8712849f 0x13fc39682a90c56 0x6f412780eb01de) (w 0xea45fa41bd803e 0x93e24d849907c2 0x147c49c83db1a49 0x11642e88057178a))) (q (q (w 0x1bfc36c824f08ba 0x30fc32c86570cc2 0x25c14a8291123a 0x2cec0678241013a) (w 0x21c2ef80b915ce 0x180400f813b0b3e 0x3c40de82070ba6 0x1d4c002424f837a)) (q (w 0x8146c7437f8022 0x1cdc3138b070e56 0x4400289ad051e 0x2e457380cf123a) (w 0x21c00f81bd049e 0x13246a686228717 0xf2c24e43db8a1a 0xf8c14783db0cd2)))) (q (q (q (w 0x141d58c1b135a 0x117422c838b178a 0x2474008837f08ae 0x177c05c8ae7019e) (w 0x7c09d859f010e 0x3c412781bd0ba6 0x27462541bd837a 0xdc1ad84c91866)) (q (w 0x93c3f5873c849f 0xf943a9801f0276 0x1c04095424f8172 0x1fac1ad84c90556) (w 0xf8400f813b0e7a 0xd6e05c83e5006e 0x2cc21bfc6c10d09 0xd6c39e8ac91286))) (q (q (w 0xf840cf80370ad2 0x4ec5d28b8b07ca 0x147405c81bd003e 0xb6418d41bd837a) (w 0xe2e02d887486b7 0x20d21e5c10f1619 0x2cc39b43db90fe 0x6fc0de81230167)) (q (w 0x2e41278b8a8247 0x158c2868c2e849f 0x126461d8375031e 0x1cf422f86ef0936) (w 0x21c2ef81f90c82 0x117c127418f803e 0x13840c7879f03d6 0x63e09181bf037a)))))) (q (q (q (q (q (w 0x1e6c04e809715d5 0x48c0c787571896 0x48e0df801f0276 0x1da413e843b049d) (w 0x48c3a8876709c2 0xa14091c1bd037e 0xb6404a8af8831f 0x167c05c8ae7122e)) (q (w 0x63c09184f7091a 0x27404b8baa831f 0x2e41038c4b07ae 0x63c39b424f8eae) (w 0x48c0df824f09c2 0x48e0de801f0276 0x7c08782d91a7d 0x25e442b418f8246))) (q (q (w 0x93e0878283048a 0x1d9a13ec4e10ed2 0x93e1e5827d049e 0x63c09181bd003e) (w 0xea43438ce884fb 0xf8414a80370256 0x2e45d28b8b07ca 0x2e2c26183e48507)) (q (w 0x17bc11a42858172 0x1e7c1e5c095082a 0xa1422b845f15ce 0x2ac425b859f09c2) (w 0x215c05c858f05b2 0xa160de801f021e 0x117c57383cb0f35 0xa143ca828308ae)))) (q (q (q (w 0x12dc558858f0172 0x4ec2cf82d910ae 0x43c586801f021e 0x48c0c7827d003e) (w 0x8941ce87128247 0x7ec1ce8066831f 0x3bc16c818f0e32 0x3ac00f83d909ee)) (q (w 0x2c5c0df40678246 0x48a033c01f00ce 0x6f2033c06701e2 0x6fa0c7c0670166) (w 0x6f400f818f049e 0x7e09180f100ce 0x167c61c885b0bf9 0x13843b340678b0e))) (q (q (w 0x3f403341238ed2 0x63e00f873280cf 0x2e420dec0fb0e81 0x100c1cc84f705b2) (w 0x8961ec818f0c7e 0xb64437891516ad 0x100c22387410c86 0x2e82127c01f0e8e)) (q (w 0x1cfa13ec62914a2 0x258425d85fd09a6 0xa0e04a858d0b12 0xcc43e080f916a1) (w 0xa0c2758503130e 0x2afc437827d0e9e 0x100c12782d915a2 0x167c3a3874b088e))))) (q (q (q (q (w 0x53a127c225003e 0x1a3c0bf86d10702 0x152c19c8c93134e 0x53e2878c2f130e) (w 0xc5a13ec4571851 0x1282141c321007e 0x143c2a3837504fa 0xe066098330850b)) (q (w 0x100c16c886f08f2 0x16242cf85f50a06 0x1cf21e5c44715a2 0x13ac39b83cb050a) (w 0x100c6aa859f0bea 0xa162238ad10b12 0xe6c07c827d0945 0x1da40a781d70e32))) (q (q (w 0x177c14286431a92 0x111c2018d55003e 0x140c48a833084fb 0xb64437859f0bea) (w 0x111c56885890806 0x1b21e5c18f050b 0xcc428682f508f6 0x13ac281800d0a92)) (q (w 0x31ec3af89610152 0x1cdc0ea814f1746 0xecc13e83cb0c52 0xb645688abf10de) (w 0x93c0c784470806 0x89400f85df1aaa 0x5dc4c3401f8e6a 0xa5c68289b880db)))) (q (q (q (w 0x190c5ee414f8172 0x93e5e08ad0844b 0x9f659d8def11c5 0xf2e6398111049d) (w 0x10560c78219088e 0x10ee3a8810f049d 0x105421d82250795 0x7c0c784470b3e)) (q (w 0x9f404a8abe844b 0x564190427d888e 0x89413e818e8797 0x1d7c314817084fb) (w 0x93c04a810f0f6e 0x63c2238403157e 0x89400f827d029e 0x2f820a7c735003f))) (q (q (w 0x53a0b8c58d0b06 0x6c40af4225837e 0x236c0b98973097a 0x16141098211001a) (w 0x2e8c17d8316849f 0x2afc43780a7001a 0x4540c784470806 0x53c58682d9044a)) (q (w 0x77432f8694829f 0x11d41fe83ea831f 0x9f61ff8cb6844b 0xfaa20ac5251321) (w 0x2e741e6443b8af6 0xe4c29e8c488897 0x45a23cc16f0656 0x46c66b449389f6))))))) (q (q (q (q (q (q (w 0x134e19e84f2897b 0x12f428ec99f0481 0x147e1038097013a 0x136426b80490269) (w 0x7ce13d81f28a7b 0x3213dc629136d 0x2b422aec7f10982 0x157414445618882)) (q (w 0x15d42c085f9186e 0x37406b80d916f2 0x129407d85d5104e 0xec42b0455d8882) (w 0x15743c2457d8ef2 0x1c722aec57d010e 0x1fec3b1878315d2 0x15f61cc892f0b5a))) (q (q (w 0x1ddc3be82970575 0x160c2b087610e36 0x13541cc8b37125e 0x17e4132857d0872) (w 0x1754197855d0b2a 0x3e407d84a101d6 0x1cba15dc441094a 0x13560438439829e)) (q (w 0x322aec8f70f05 0x2de45588561822a 0x15f63f883ed060a 0x15f43b1855d0e39) (w 0x3ac15d84d50732 0x35c13284a101f2 0x3ec06c828901ba 0x17e42fa8191094a)))) (q (q (q (w 0x157206cc5d50882 0x209c3b1871d17d6 0x17542fc826501b2 0x3ac07d82bb09aa) (w 0x167422084a501f2 0x37617883ea81b3 0x372144ccf50c15 0x53206ec47307fa)) (q (w 0x29bc006411d823a 0xff42398a9a8577 0x15762d88c048883 0x10ea2bec46d01b1) (w 0x16c4112443b8aea 0x110446a8620844b 0x14bc17e8b928883 0x33c00880ca8a5f))) (q (q (w 0x17b60e58a688ba3 0x2e9422e81f10651 0x9c413481c70d26 0x17be56a82b9057a) (w 0x181e56b8a010d19 0x19a62d884751a15 0x17ec2fe85d30ca1 0x12e4012815e8bf7)) (q (w 0x16ac4c840258222 0x34e40248a3a8bfb 0x16cc17984148093 0x1a161398bec8ca3) (w 0xca2343c17d0291 0x5448f46ad8852 0x3441e383c3005a 0x27ec15e46cf8196))))) (q (q (q (q (w 0x834017886c8da3 0x8fc12185d1019e 0x151a377c9ad0da2 0x24ac25b47019736) (w 0x88c10f80fd0ad6 0x53c3b9470b84de 0x11fc1984715810e 0x2c623a0c4850e33)) (q (w 0x2c0432e47578c8a 0x178a3acc5970972 0x1c3c42047c18862 0x1f1e19f8c608e1f) (w 0x15722e1c5c308cd 0xa5c618455d88ea 0x1fbe2e98bf08fab 0xf0a3fcc09b19fd))) (q (q (w 0x26e04d87fd874e 0x132a401c44512b5 0x178a413c4cd1506 0xf1c2b482d112da) (w 0x265a415c42f0786 0x258a418c6490496 0x10fc252485b81f6 0x229636b843490ff)) (q (w 0x24b2457c0b507ad 0x13b42f148b18736 0x26404f86609187 0x23de27584b291ab) (w 0x137426b81b70a75 0x245e2718c28922b 0x21c2495c5a70799 0x16ac53649438b2e)))) (q (q (q (w 0x258620383cc92b7 0x17642ed88071725 0x18cc57d85230b0e 0x5bc153828c900f) (w 0x18a406c42a784ba 0xe561ca831a92c7 0x1962421c84310e1 0x10bc3d2496d812e)) (q (w 0x261e218849c92df 0x262e09084e31961 0x19b24c8c6470b71 0xb645be402b8056) (w 0xac2cc81950cdb 0x65627c84b28057 0x3272336c66d106d 0x35c211499783aa))) (q (q (w 0x26de05f8b7681af 0xfb24e5c0950349 0x125a4e7c36b06de 0x169c538446b88d6) (w 0x6040bd82be93d3 0x27a61d989e893d7 0x25c04e826b0979 0x9040d288530d0a)) (q (w 0x16418d49fb840e 0xd64637431b85f6 0x2dc02681dc9467 0x1a4434486610d2e) (w 0x13615f82b90336 0x127424c83550705 0x1a5e2368b78816f 0xe361c686450941)))))) (q (q (q (q (q (w 0x291e41082d10e15 0x2e72528c597169d 0xbdc6984a698902 0x29c62aa832094db) (w 0x169c1d980a707a1 0x1f6e20087da8b4f 0xf9e2588c4f07cd 0x1272506c6331419)) (q (w 0x2efa53dc42f146a 0x259c1f24a838112 0x2c924b3c0b917ce 0xb644a142df85be) (w 0x160c2c085970fda 0x2b0e0dd81729537 0x301a574c0e10951 0x160c5684aeb88be))) (q (q (w 0x2bbe31d84470fba 0x2fa253bc9e514ed 0x29d22bccb190af2 0x10ec2bb82f105ee) (w 0xff4317847504fa 0x1924497427d8b5a 0x65257cc5ad0877 0x644561419585ae)) (q (w 0x2b0e12e85650ac6 0x25de2d489771569 0x29f255ac20d0979 0x10042e04afd8802) (w 0x75e0eb8c889603 0x2c1614d829d13ad 0x257a534c48714d1 0x25ac1ef4b078a1a)))) (q (q (q (w 0xe4c55243df92be 0x79c4c6860492d7 0x181627c8b7083cf 0x26361a2843f1acd) (w 0x2452552c34508a1 0x12f41204b098962 0x2bea1d3c571074e 0x1eec3d94b178c6a)) (q (w 0x2c1614b8b048f67 0xd8e1b383630f65 0x250a2f7c0f10bdd 0x101c41b82d90b1a) (w 0x250e55185e88f67 0x79a019c0331519 0x6c44441e78c82 0x2a8e2d88c94951b))) (q (q (w 0x79407b806900f5 0x16cc17b8b0880d3 0x18ac2d889cc80f7 0xf0454683c283cb) (w 0x2a363158aa2939b 0x164a551cb990019 0x109448340918122 0x2b2c4e282048b27)) (q (w 0x12c45e34907875e 0x14dc29d85b305ee 0x9ee23a827a8a6f 0x14a424285b113e5) (w 0x946128860c8a77 0x9542f18bd112bd 0x27ce2e382371082 0xf02180c4b10601))))) (q (q (q (q (w 0x2912584c09f123e 0xbd41ad4b258b62 0x224006435b80b6 0x27ca530cb2914c2) (w 0xa421149f39642 0x176453a4029879a 0x285631a8a149653 0x2582377c1790ddd)) (q (w 0x189c53c49618b32 0x2e9c0dd886894f3 0x29720ddc5d30c3a 0xebc1fd8ae314c2) (w 0xa5c287828890d3 0x2b8e2588da494bb 0x56426e830914a1 0x5562d584b102aa))) (q (q (w 0x6b226ec09d12d9 0x6920c2c25d030a 0x6b648d809d0026 0x94469b81a7195d) (w 0x171c2318c2f046e 0x197c37c84f084a3 0x10f4192843689e3 0x10f61dc8858886f)) (q (w 0x44c25a81910469 0x169455948598b4a 0x1584480800c9237 0x1c8e39189928ac3) (w 0x24063bc80870f09 0x25b61d88b3507a5 0x17a40cd83391009 0x2b5c50082bf0572)))) (q (q (q (w 0x179c12a869e9327 0xbbc1bf8d988d3f 0x26e4261824286ff 0x30c15c4ab38172) (w 0x8fc6cc82409663 0x2c2658483c6966f 0x9c415b817b0bc9 0x1040da813482f7)) (q (w 0x243a020c4db06e6 0x165465641b58b2a 0x7e25f801e856f 0x15e21b9c4bf07cd) (w 0x11bc4b143e78c5a 0x20362ce880c8af3 0x1fb21c8c4450721 0x92c40f47ed8806))) (q (q (w 0x3e607c88b0903f 0x2d52458c5971321 0xff4536490f880e 0xd8e242836292c7) (w 0xaa2fbc6410bed 0x614561402b880e 0xdfe01b837e830b 0x2a6a4c8c4e512ad)) (q (w 0x16745994a6d880e 0x1b4614a86d09537 0x2a8a035c4e300d5 0xe2c006497b92f6) (w 0x2c1228dc48717 0x13843cc400b8716 0x21d40258c0e8717 0x21d2005c00b012a)))))))) (q (q (q (q (q (q (q (w 0x244a005c00b00be 0xf0c19d80cd0cf2 0x222233cc8210746 0x19e43d5800306b2) (w 0x2c68f48759226 0x6940a08c4a8017 0x20c05082070482 0x2c0c14aa38172)) (q (w 0x2b0e0508a468017 0x21621c5c38b0f39 0x21c39d48819102 0x2cf625f8aa29667) (w 0x20c59e8ac30245 0x11a2561c00b1666 0x10ac36286e517f2 0xe8c24683c10866))) (q (q (w 0x2cf648987ab06b2 0x15ac121888b019d 0x30cc6ec80370062 0x326404f8099077e) (w 0x12fc3d58359167a 0x220428540319226 0xb5c04a809f0132 0x43c6818c99096a)) (q (w 0x12c401887510b4a 0x2b0c0c18b33097e 0x90a018c0870016 0x1b1401b86e51b66) (w 0xd64219842b1832 0x25404f809914e6 0x16943d589130746 0xcec43a43bf821e)))) (q (q (q (w 0xefc41083c315ba 0x1eac018812303d6 0x2ccc1d18083091a 0x2e4561800b0306) (w 0x1db45fc87a48017 0xba469c83c11a7a 0xe8c043891305ca 0x36741198ce1048a)) (q (w 0x1b5437b8095013e 0x12fc29f813b09d2 0x1304005891b049e 0x340c16880830962) (w 0xb4441085a5021e 0x119434740319a06 0x60e551875e8247 0x2e5c4ac84630245))) (q (q (w 0x48e043875d0b8e 0x201c1728457116d 0xc425f81831a72 0x28462541838016) (w 0x1bcc01881830246 0x2c29f813b09d2 0x129a018c4bf0106 0x48e246864b1aea)) (q (w 0x291c39f8a071111 0x3ac39688fb1042 0x2c1cc8123094e 0x15cc1038c208307) (w 0x171c25f8d3d0d9a 0x2dc20f5c3a30782 0xf542ba8ca909d6 0x344c25884bf07be))))) (q (q (q (q (w 0x124c5b8424f8746 0x51a174c5751562 0x65c08c869302f2 0x32cc29e84d904ae) (w 0x26521dfc4eb0a9e 0x45c624850d0472 0x244c17483bf096e 0x60c274857318de)) (q (w 0x3c000801d002a 0x222421286f10d9a 0x273434583290d92 0xb44127845708c6) (w 0xe6429f808303d6 0xc425884bf0016 0xe8c68985c712b2 0x273421281228307))) (q (q (w 0x48e1d1845708c6 0xf54127842b10f9 0x256468981830246 0x2c1cc83a30b8e) (w 0x22f43ae4183897e 0xc404381830e9a 0x10617980408307 0x7ae1cc852508f6)) (q (w 0x1cb211cc2d70c09 0x102c1ea812317f2 0x256425f800b0732 0x93e1d18d130b8e) (w 0x115c19885250081 0x12fc005839907aa 0xe8c68985c712b2 0x32a40c082508083)))) (q (q (q (w 0x344c12780411472 0x60c2d282391666 0x12fc005853f0746 0x2a2452140418062) (w 0xc942158a391952 0x7ac19841838746 0x14f20f5c0310016 0x93e2af84d90356)) (q (w 0x15d412785230e79 0xe640f584f90472 0x10401884b10016 0x18cc2ec8b668063) (w 0x2c018873d03d7 0x2ebc6ce40318082 0x307437583c30ad6 0xd6460a84690866))) (q (q (w 0xe8c2468b971226 0x10605c80870f4a 0xbac6ce42518816 0xba63b383291932) (w 0x20c14b8ab304bd 0x119409182e904bf 0x171c5cb891312b2 0xe6412880b91666)) (q (w 0x94620580310016 0x130c1748d170481 0xd641d180830ece 0xba65cb80b91226) (w 0x306c370809f0cf1 0x2e5c04184c305d6 0x1cd4179c0b91226 0xc962058031091a)))))) (q (q (q (q (q (w 0x1ca41478c6911f5 0x1cd42728ab31932 0x2c041832505d2 0x944237840b0062) (w 0x102128c0870e76 0x2c29f86330306 0x2dac19840419666 0x2c4b582510e7a)) (q (w 0x34f430340418082 0x13a407686d50da2 0x233c17983590e42 0xe8c04180b9172e) (w 0xc424682e90306 0x2c29f8b330306 0x2c02081f903f6 0x90468b886a8083))) (q (q (w 0x3264261809f0132 0xe8c04181831226 0x1040fdc7490172 0x2ccc018800b0a7e) (w 0x73e13881ce8083 0x7e40918b0712d1 0xba2091c3990c96 0xc40fd812304be)) (q (w 0x2564005853f0306 0xe8c5998d130b8e 0xc40418bb10082 0x22cc0d584d88017) (w 0x214a018c5af0b0e 0x1061398cb302fe 0x1b6463b84351119 0xb5c19841238d16)))) (q (q (q (w 0x6ae4b18651083e 0x7ee2d682491795 0x9462e4840d0bcd 0x367212fcba310b5) (w 0xba606880cf016a 0x1dac3b0800b0ec5 0x5264fe814885e7 0x8fa192c2dd0971)) (q (w 0x251212bc25704aa 0xbfc20a43bf8b66 0xec4006833110e2 0xf3c1e989e9069a) (w 0xc1412742ff8962 0x12c42d984d7021e 0x93e2d28b71156e 0x2e44678a3307c1))) (q (q (w 0xf8422e837e87ab 0x36ea1bfc0b9119e 0x23546b243df8492 0x1dd2205c7c90f6e) (w 0x3442206c087029e 0xd544af441586b2 0x7c39d446386ae 0x69c268401f8e5e)) (q (w 0x11c443f4469833e 0x138c0908a5c88e3 0x124e1148b0c88f7 0x129e2d4862f125d) (w 0x1ed2261c1211159 0x2b4226cc4e50242 0x1c92274c3b1087e 0x13243f5455f81de))))) (q (q (q (q (w 0x19e638180ce8c0b 0xe52345c0b915d5 0x148c4bb439585ae 0x120c30e468f8c5a) (w 0x16443e746c58bb2 0x15ec5dd410d821a 0x48451d87988dab 0x7a406846d98232)) (q (w 0x26844c341e98196 0x337422e84590652 0x1b9604a8bbe8dc3 0x239a20dc41b0155) (w 0x72465146eb81e2 0x18bc4198cb68de3 0x165c1f846f388fa 0x1c0e2d688988def))) (q (q (w 0xb74392c05f0641 0x5641a384b68e7f 0x56616b8817062e 0xae4b0802b1781) (w 0x16345be802310ad 0x24604980908e93 0x32a20fac4fb03e9 0x1d4637e832909e6)) (q (w 0x22323aec9eb1965 0x23f234fc5c70d3e 0x264c24e475f8b3a 0x125c19c85e28f6b) (w 0xecc5ef48078862 0x7f41ce8982902f 0x20ce34987509043 0x15b4120893b099d)))) (q (q (q (w 0x197a43ac5710742 0x6c169487d852a 0x4641df487f95ba 0x329406f82429103) (w 0x222e14b812109ca 0x216a456c03d0271 0xcbc594485b87fa 0x2e463e8be69167)) (q (w 0xb240f982cc916f 0x46c0a441f38c8e 0xb26477872a8293 0x132a45ecb130f01) (w 0xcec46b48e786b2 0x23be0588a8e91af 0x1247dcc1b0009 0x12c448d48fd9442))) (q (q (w 0x16bc2ec861c9227 0x20a631f88289277 0x25163d78ac91729 0x7ca4b1c20f1569) (w 0x91c32382810542 0x22ca0f9c72b0e6e 0x92c580428188fe 0x207c0d98b108543)) (q (w 0x9740c28315106a 0x7e42e082cd059e 0x1df212ec6470496 0x2845fe42cd8f62) (w 0xb2c6bb8564903f 0x1c72165c1fd073a 0x1d1432382cb11fe 0x1474346483584ba))))))) (q (q (q (q (q (q (w 0x12c43c0812118b6 0x20d43c485c7107a 0x9ac07e81010b2e 0x238c46e868504ca) (w 0x9743a2842f0142 0x17da28ec887040e 0x147439d8207198e 0x4843ba451d8142)) (q (w 0x117c05c8b8b1282 0x1dd24bbc771106b 0xaa405c868f15ca 0x1df4103825d0e86) (w 0x14743b8874312ee 0x9c3ac451d84ba 0x101c16c883710ae 0x22ac2c085830eb3))) (q (q (w 0x97432382190a3a 0x22c20f9c1f30e6e 0x1cdc0f985ad0802 0x976291837283e7) (w 0x12ac20b8a9d0661 0x270c20486470732 0x11143d5872e86e7 0x270c22b80b906e6)) (q (w 0x102432383990956 0x7cc39986f70e62 0xb0c56041f38e6e 0xb0e10c88c70bee) (w 0x1d1c3a288870e85 0x1476362833086e7 0x221c41a877d16d6 0x22ac162896b0582)))) (q (q (q (w 0x2c543b942c18c8e 0x24bc45580eb0582 0x23fc48c42c18c8e 0xb163b8877f0142) (w 0x100439d83730582 0x191c455892f0b72 0x16b439842c18b2e 0x221c41a877c8e8f)) (q (w 0x1d1e2d487471aea 0x1cec3a381bd06e5 0x16042c185ad0eb2 0x6f610c82af0582) (w 0x35d444389770ef9 0x1cec1b982c503e6 0x113c13084df159a 0x7cc1618647037a))) (q (q (w 0x1cbc4438d74837b 0x92c150844f0e62 0xc541ed42c18c8e 0x13dc0fc856517fe) (w 0x1804160873b036a 0x6f412585c103e6 0x21c3be42c18c8e 0xb0e560881b0ff6)) (q (w 0x1e243be88870f25 0x113c161873b1062 0x137c32382a10496 0x6f60de824b0582) (w 0x9840758da10e65 0x113c39782470e76 0x2f0c39e82470c8e 0x1df449287728543))))) (q (q (q (q (w 0xa844088087084a 0x9845e18b690afe 0x1cac1238647089e 0x7ce0de81f301d6) (w 0x91c0f985bd0e61 0x6f632381bd0e56 0x30340d441f38e6e 0xa740d0851b024e)) (q (w 0xb060d6899e8543 0x146c09388930351 0xa7a0d0c29d0342 0x21ac355809d18fe) (w 0xea417388070d8e 0xf843a983e50ad2 0x2e412081271676 0x9ac4f041a9840e))) (q (q (w 0x179c5d689dc8587 0x24f448e80cf0922 0x25c04e8569187e 0x9040cf8c4b06fe) (w 0xb1659d82070172 0x2841fa83a118d5 0x67c6fa42e78912 0xc56120823f04ae)) (q (w 0x17a41b9c33d150d 0x15a405183c1175a 0x81c2178cfb10ba 0xf1c00e8a8686ff) (w 0x2de21d4c1a511d6 0xc5a1edc5b108fe 0x29ec05b444f85ea 0x82e1058c8c816f)))) (q (q (q (w 0x137e325839910b5 0x1cba2bfc4eb1765 0x2bca2dec7310016 0x100c16f474788da) (w 0x1e04005877485bf 0x1eae0bf82228eb3 0x13ca3fdc2731966 0xe0e19c83830df6)) (q (w 0x2f7a279c42f0e5d 0x29941fa46fb884a 0x20d6010800c9023 0x1e0242dc0a10ee9) (w 0x1c543bf440d881a 0x22c621889528e2b 0x130411482ff1575 0x165c2d58b0d05b2))) (q (q (w 0x332217fc9650962 0x99c61a48c7813a 0x10f621e833091ff 0x176448cc3b915bd) (w 0x24f62858c8a924b 0x254e31d83ff0af9 0x2b7a4bbc0870efd 0x253220cc5dd0832)) (q (w 0x9c434945dd8c62 0x1cbc0438730929b 0x198e33186e09307 0x2fa429185871901) (w 0x149417e84da930f 0xc7c2a98a7e8a4b 0x251c4ad81b7007a 0x28d440249938962)))))) (q (q (q (q (q (w 0x165431d8b189387 0xf7e2cd83de939b 0x2a61e780a90499 0x2c62209c4590825) (w 0x92c6dd44598c8e 0xebc1fd83cc8c8f 0x2e45da49e18b32 0x27404b820701e2)) (q (w 0x2b9c25f813b0e5a 0x1bc24fec72d0172 0x3c43708693052a 0x9245ea87368de3) (w 0xafa521c72b1467 0x3c41388a4303a2 0x283e1488a0e9487 0x290c523c0f10de2))) (q (q (w 0x36f439d872b1466 0x1cf439689fd0e56 0x1cec443872e93fb 0x6d45e185990e56) (w 0x6d639e89fd0bba 0xc7426d8343063d 0x17761368a3689b7 0x175e2eb821515bd)) (q (w 0xedc2eb88db077d 0x46453145d795c6 0x236e5ae888f015e 0x1dca4fec6491659) (w 0x25444c9497792ee 0x2cb425885ab0a7a 0x8fc4b182428a7b 0x9bc103813c847f)))) (q (q (q (w 0x230631e88c0827b 0x16ac31e8b69037d 0xbfe20382fe837f 0x2612498c93114a1) (w 0x97439e495192e6 0x258e31281ba84bb 0x24624c2c3df06c9 0xcc400685d50426)) (q (w 0x14f440681330a66 0xf7c2588ac50982 0x26144bb87e1056e 0x4ce2cd8b190c76) (w 0x16ac2df82470e59 0x19e248cc72b0b36 0x3c41e1809f0132 0x12fc21783a31232))) (q (q (w 0x9c444a46798172 0x1bc60788a0f0de2 0x19e43b087430eee 0xf7c4a0873d07ce) (w 0x16ac2cd85bf048e 0x89c13143e78e56 0x216416b817314a2 0x2494049808d0662)) (q (w 0x184c29886110c2e 0x23610984b10b36 0x8e4293843d02e5 0xdac046864f1226) (w 0x16ac006895b0426 0x12c426082470b36 0x25441ba86ea811b 0x1dc42588ac5011a))))) (q (q (q (q (w 0xf7c24683e70ec6 0x166c2df82471632 0x1cac099873b0b56 0x24e4c985fc811b) (w 0x24a099cba314dd 0x1cac2cd8b1907be 0xb94468872e844f 0x1cca113c731044e)) (q (w 0x2c6404682270c5e 0x1cac4c2872b0b36 0xecc2c68560811b 0xbec4b9831c844f) (w 0x16ac2c683c9044e 0xb6440483d2844f 0x89e113859b05f6 0xc741a28059073d))) (q (q (w 0x189417f4263862e 0xf7c049859b1632 0x234113859b1632 0x11426d40938e56) (w 0xb6c05440458076 0xec41a184d68153 0x124c1e883cf0b1a 0x243c2d5859b0b7e)) (q (w 0x89c17d800c844f 0x23404985a70152 0x166c2d585bf048e 0x1d32046c72b07be) (w 0x24e3a2874b148e 0x1f403b818700c9 0x1de258893080cb 0x1f63b080870ec5)))) (q (q (q (w 0x2a604684090e65 0x21b20c3c4010119 0x1f4c4d68911140e 0x1cf2113c297143a) (w 0xb6e1478297130e 0x1cf217dc5ab1039 0x171c69442ff9282 0x155c04643438e7a)) (q (w 0xf7e2d5872b103a 0x2321f3c4070eed 0x2cfc3b84493880e 0x1cf4249877b03f6) (w 0x16ac1248bd51582 0x17aa0fdc0a90e56 0x17bc651871b0382 0x148c347862d051e))) (q (q (w 0x1dc40548b3f0e7a 0x328a249c08d0802 0x2a429182e10382 0x36b438d839d05fe) (w 0x124c3bd8c3d05b6 0x1d0c20087710172 0xa941f381fb0152 0x101c04685b503e6)) (q (w 0x10043c141fb811a 0x2a6c293881485b7 0x18e42588ac51226 0x1cac04382db192e) (w 0xb860fd80a9011a 0x2b145f4850d0685 0x2a4170873b0962 0x102c3a542db85b6))))))))) (q (q (q (q (q (q (q (q (w 0x1cf40da845714a6 0x10bc5eb8a0f112e 0x7ec170873b01e2 0xb6c04641b58152) (w 0x250412e41b5836a 0x6d43b484010ec6 0x6d6054808d03e6 0x1cac39e8bc30e59)) (q (w 0x2fec205809283f7 0x14fc0fd80f1141e 0xf6405481b50bbe 0xa9437887428127) (w 0x6d404685b50126 0x1cac39e8bc30152 0x2a44a0808d080e 0x1cc2049c5df07be))) (q (q (w 0x24c046825d8802 0x281c6ce8cd28127 0x10043a242db9222 0x101c200877085c3) (w 0xd0e32a8b0885ff 0x1d8c078883b05c1 0x16ac39581871c12 0x6d4049873b010e)) (q (w 0x2e3a1efc08d0152 0x1c3438e83df00c2 0x16dc312873d052e 0x1cac7048763036a) (w 0x24c39d80870b56 0xf9e0548187011a 0x5cc19882110831 0x203467b853108aa)))) (q (q (q (w 0x12c4562873d177a 0x1cec1f382fb07be 0xbee04980a90e56 0x141419884831339) (w 0xd3c69785ab19ee 0x1cac69788730776 0x101c3bd434f8e7a 0x1cf4312834e8777)) (q (w 0x23404982fb0776 0x2fdc0df82a4869f 0xbec17f83bb069e 0x24c054808d0b6a) (w 0x1cac12388c0837f 0x117c43182a485f7 0x1d8a152c0b9010e 0xa9417081871196))) (q (q (w 0x2a40da808d0b6a 0xc4c681418785f6 0x2340c38249171e 0x2d646c9408d8e56) (w 0x23439e86250ba6 0x24c0df84250e76 0x260a046c72b0152 0x4d2049c4070802)) (q (w 0x14cc4a38151127e 0x2a6046821906d6 0x54604985951631 0x61e049863d1659) (w 0x2a40dac86f0661 0x12c458682d9101a 0x934571809312ca 0x39c0c38965158a))))) (q (q (q (q (w 0x2a6049808d0432 0x94307845714ed 0x16ac48a8b8d00c6 0xadc45487710b2a) (w 0x23410c824d0962 0x18f43b0829712ca 0x14343f0873d165a 0x24c4e68773158a)) (q (w 0xdbc46d40e78152 0x1d8456280e705fa 0x1f8431e87730e7a 0x2a43b88b2d139a) (w 0x24c04682191152 0x251c05788788153 0x23410382fd139e 0x175c00640e78126))) (q (q (w 0x18c2ca8b8d004a 0x1f8456280e7122a 0x93418084b10b56 0x23410c8b2d0c7a) (w 0x9604982b712ca 0x4646778197042d 0x99c05a8867097e 0xa5c3ad85ff0f52)) (q (w 0x4ec012876301e2 0x1f8431e873d049a 0x16ac2588965165a 0xadc10c88a9040e) (w 0x2a404680a10126 0x960a8863b0e66 0xd9c53f8a930661 0x554097831f0aa6)))) (q (q (q (w 0xd9450b83bf02b2 0x18e596896505ee 0xee4048832d0845 0x16ac438833105b2) (w 0x184457b8063004a 0x25ec2588a970c2a 0x2cb4318824d0b2e 0x2464b2808d0432)) (q (w 0x24416b8be51575 0x864318824d02aa 0x2465968965011a 0x1dc1a38935022d) (w 0x5bc49e8c8b05ae 0x24432786470a7a 0x165c012808d0432 0x2aea03bcb2d0962))) (q (q (w 0x9340aa8b2d14e2 0x23410c859708b2 0x154c2fe409192ca 0x85421e4093860a) (w 0x24c4a8800d1b9e 0x9345cc8d790122 0x1dc22c82390622 0x165c2588965165a)) (q (w 0x1de04682190b56 0x1cf2048c7b10ee1 0x16ac14782970de6 0x24403b808d1676) (w 0x1cec046872d04de 0xb7c3d94091804a 0x9bc3ab88e3012a 0x9403b873b0b32)))))) (q (q (q (q (q (w 0x18c048872d011a 0x974012c07713fa 0x3f46758a5080c7 0x18c04680a111ba) (w 0x9601284070e5e 0x1a32031c99f07ad 0x1a1447180778a3e 0x2ba44e7408d840e)) (q (w 0x11d413d855d06c6 0xcac1b3894e8123 0x24e4598a750c32 0x1cd2054c2490e55) (w 0x54601280e7965e 0x940a889750ecd 0x1cf422b873b1062 0x24dc3954151894e))) (q (q (w 0x1da4590879e82ab 0x115c253883102a2 0xcdc5cd41518e76 0x1e020acc5490a9a) (w 0x1d8c3c187891936 0x2d7c3be416f88ae 0x5bc0438c010ec2 0x16e439585830b5a)) (q (w 0x18ec41884090fea 0x129c01281510b2a 0x2dfc16b87be82a3 0x5be0a8840900b6) (w 0x56c569834b0f7d 0x5bc0728709062e 0xfc41308399004a 0x5be20481510c8a)))) (q (q (q (w 0xdbc384815b12d1 0x1024130816f06d2 0x5462cb81510c8a 0x3620adc8c50e75) (w 0x29c37a40d98c76 0x1cf20b7c5990492 0x2fc1f74187894e 0x3f441e41bf876e)) (q (w 0x16e42d68982842b 0x10240ad85950c76 0x85e05783d682b7 0x5540ad88310e59) (w 0x20c45af876082ab 0x16e20adc9370e56 0x1dda126c5950c76 0x1cec4978645165e))) (q (q (w 0x56c3b885ad049a 0x940aa87610eea 0x5560c384091062 0x10243d9873f0835) (w 0xcc41b683870bbe 0x5540a88445087e 0x4e4101816282b7 0xc24493818b00ca)) (q (w 0x340dc8a1f02de 0x56c124810d1012 0x10242cc8831004a 0xdb417a83870bbe) (w 0x554222843f0662 0x127c53687dc821b 0x4360aa85df021a 0xecc1e487250019))))) (q (q (q (q (w 0xe1c48782f5021a 0x1024222843f0662 0xecc568410d82aa 0x56e02f805b001a) (w 0xb642748ba30641 0x554086840902b6 0x1094387872c821b 0x4343228c110fea)) (q (w 0x55420481871062 0xe441c0410d82a2 0x1cec31d844701b2 0x10240a88155021a) (w 0xb5c1e58dc881b3 0xa4443e410d8726 0x5562d888b282a3 0x110c2cf802907a1))) (q (q (w 0x14fc0de40298baa 0x5be123872a82b7 0x22ca021c0430605 0x61e01285a908de) (w 0x15dc4e2847514e9 0x29a4434418b8af6 0x80e31e8702837b 0x128a123cbad1bc5)) (q (w 0x92627484031746 0x33c4232829d0245 0x30bc4af899519b2 0x1d7414941238b8e) (w 0xa4e05086ce84bb 0x186a152c3971051 0x295a15bc52b1696 0x84c39542df8912)))) (q (q (q (w 0xb8621484988427 0xafc54c81771b09 0x1caa17ac26d13d6 0x8bc3954107820e) (w 0x8ce119872a845f 0x1caa11ac2350e55 0x864055422d845a 0xbee2d2872a8157)) (q (w 0x1caa053c0a70e55 0x168439542298452 0x916122872a85fb 0x1caa108c2110e55) (w 0x43c395427f84fe 0x44e089872a821f 0x45a08ac1150e55 0x8ac39541178432))) (q (q (w 0xc06357872a8457 0x1caa182c8730e55 0x25f4395430992f2 0xa1e143872a8623) (w 0x1caa18fc7cf0e55 0x2024395432b93ee 0xd2e10c8b7c865b 0x1caa1a7ca670e55)) (q (w 0x86463343639956 0xdbe681872a86cb 0x1caa1c0c4c10e55 0x86445443879672) (w 0xe5e628872a8723 0x32f21dcc21912b9 0x24ac39543bb8432 0xf2e4f4872a8793))))))) (q (q (q (q (q (q (w 0x1caa1e8c5610e55 0x8644b643df9236 0xfc610c8b3487cf 0xaa127c24f0e55) (w 0x8643a4402b8432 0x106e36a872a8833 0x1caa10cc2190cd9 0x4c45144239226)) (q (w 0x5c4006443d802a 0x943ba41718766 0x2d468c44438ef2 0x1166258832488ab) (w 0x182c11b835d0b85 0x267c06642378b8e 0x28c6eb822288df 0x9043aa8cc28147))) (q (q (w 0x10bc10a4483840e 0x2746b6421591ba 0x219c14d84828927 0x212a241c10101fe) (w 0x2fbc52c44c18392 0x135e2ff87bd1936 0x336c12a89e719c9 0x26546598c650a92)) (q (w 0x136e2e38cf112be 0x149e22180870f01 0x19a431483fd0121 0x14f61fe8a4a8123) (w 0x2b6c5d1841f02a9 0x112a0aac4750952 0x112e1fb83af0b46 0xcb41e8858d106d)))) (q (q (q (w 0xf2c18b8321007e 0x1a603482c8807f 0x25322a9c3110971 0x163457b455784d2) (w 0x157617b85b307d6 0x15862778ca71abd 0x10fc1988a830c41 0x20d22bdcacb088a)) (q (w 0xb6441b8319185a 0x2e8c5328473075e 0x111421f83fd0662 0x315a21fc57b1596) (w 0x48a2bdc121116e 0x38342fb412397a6 0x176423f86188b37 0x161411945a18b62))) (q (q (w 0x235c1d445858aea 0x16962e3842f078e 0xea647589a90751 0x1bf22d3c5bd0e71) (w 0x16543eb45ab8d42 0x9c0c681168b6f 0x160c558865d0372 0x43c25b41b98b02)) (q (w 0x175e2cb8cb68bab 0x3602144c2970511 0x5446c345eb885e 0x161604a85848bdf) (w 0x68e0d181a710cd 0x179c5d685cb1615 0x7140d1854a834f 0x15ac2f241a389ce))))) (q (q (q (q (w 0x127407580428bfb 0x17fe46f87128087 0xdd41cc839d0e66 0x184621282d9062e) (w 0x11441d889cb106d 0xc0c586823901fa 0x168c1ec814f149a 0x12da11cc48d0c22)) (q (w 0x109444684eb1376 0x81439d8bbf012a 0x1c4a309c2d916ea 0x20fc07580ef0596) (w 0x994309873d0c6a 0x1cec385885d0e5a 0x2dd421282d9040a 0x6d2165cbbf012a))) (q (q (w 0x6d65ba82d91682 0x8e611c82cb0e61 0x1cca165c4470e29 0x127c07146138472) (w 0xdb41b58563093f 0x22c198815706d2 0x63405583bb022e 0x2ac425988370046)) (q (w 0xb642d185810b06 0x54c22284e90732 0xda62588db082af 0xe6424f88ed0951) (w 0x22c04480950096 0xdb4072800d169a 0x11140ab83690606 0x1844309815309d2)))) (q (q (q (w 0x8420c88368113 0x54c04482d900be 0x10fc39940898c26 0x22611c80890117) (w 0x12dc2aa87cd0e71 0xb6401080270642 0x298439c4027977e 0x45a013cbbf004e)) (q (w 0x29f42df8479021a 0xc8401187391b92 0xfa42288aa51b92 0xbdc0da8027082e) (w 0x184416c85a3087e 0x22439c40278112 0x19140dc88aa8113 0x156a072c2d901b2))) (q (q (w 0x39452684f70c72 0x3744181830d06d6 0x18440138089004a 0x54c228402785b2) (w 0x8642c6805b032a 0xfc41f388371002 0xb642d18027000e 0xecc17180aa800f)) (q (w 0x1c1e683cf0b1a 0xd6a003c2d90b46 0xcc41a5800d0712 0x113a013c2d90766) (w 0x32044c3310712 0x2ae16c80070796 0x22604483930505 0x3961c0858d063d)))))) (q (q (q (q (q (w 0x39416c80890155 0x10c3994089800e 0x1094274832f06ea 0x2c9c2588283083a) (w 0xf2c072800d0b02 0xb6400383c9082e 0x38a021c0890762 0xec01c80d101d6)) (q (w 0x254021831d0096 0xf2420e8417106e 0x394044800d0762 0xe616c80070796) (w 0x127407582cf11f1 0x8ac2ac85550e66 0xe442b84b30452 0xf24212828306ea))) (q (q (w 0x13a41d8800d106e 0x1c1e580e50112 0x372a003c2d90b46 0x1543894039873a) (w 0x2f7c04a872901a2 0x17fc01c84250762 0xe4c1988375073a 0x272c5ef40398712)) (q (w 0x10e07e888d084a 0x25043c34089961a 0x13ac27b81710112 0x34e45b88a9f0e7a) (w 0xfe416c85a306de 0x22601c80070616 0x13ac01c8043021d 0x1c843fd88b08087)))) (q (q (q (w 0x126c61c80ef012a 0x32ec22f8bd3084a 0x10c2598ccb0e62 0xe741ba83f90b46) (w 0x3f4003808905b2 0x354a021c039021e 0x18d430f8a450aa2 0x3bc0d487208157)) (q (w 0xaa405584570936 0x1cc43968d7b06ea 0x25437d40ab8b46 0x2ac137870b1346) (w 0xfe404482d9073a 0xe408780fd000e 0x126a021c0430e7a 0x22630c84571b96))) (q (q (w 0x372c04a87b70e61 0x1cf2055c3f917be 0x2240558425111a 0x161c27585510aaa) (w 0x10c5588857096e 0x1c16c839d06ea 0x53c077871c8087 0x19c25940898abe)) (q (w 0x168c27b8d3f0baa 0x1274212873b05b2 0x10c044803906ea 0x1ccc00383f9073a) (w 0x100c1c98389071e 0x100c3994039800e 0x153c4854043800e 0x44c25b40678d8a))))) (q (q (q (q (w 0x1324430408989f6 0x2f9c45c87eb082a 0x223414e84310852 0x2ae05c845f18da) (w 0x38e00383f90e61 0x38c275853f0155 0x13243cc40ab8086 0x25045f388b90fd6)) (q (w 0x38c22f80ab0172 0x1ffa055c04309ee 0x2e45f388b90c0a 0x1cc4072c09d08be) (w 0xfe42ea81a50276 0x12dc07e8043000e 0x133a086c2d90156 0x45e090814b1bd6))) (q (q (w 0x52e3a2878109ca 0x54e05c84e50af5 0x104c3f5811f011d 0x171c5c588071172) (w 0x2e422f81530f32 0x4340a5814f0e52 0x2dc425b84ad01fa 0xb642d180ab0966)) (q (w 0x10c01c800707f2 0xb6408b8734811f 0x23ea055c7290072 0x1f242e880cf028a) (w 0x43605c80f115ce 0x27b40fe896b00d1 0x27ec08687670c6a 0x1ca43ec84e50e42)))) (q (q (q (w 0x2e4055873b1ae6 0x23c0218039077a 0x1f043cc4069829e 0x90420984c707aa) (w 0x159c2b780b9119e 0x2ebc25984eb0ada 0x1a42b7856d095a 0x53c02182d90b46)) (q (w 0x233c24883dc80d3 0x2f9c12085711a8e 0x153c31140ab8172 0x1d3c6c687df0dce) (w 0x4340908734821b 0x13ec39d84eb0156 0x372442b84b70b0e 0xb6403480fd1562))) (q (q (w 0x53c04780430072 0x28ec08c80aa80d3 0x2dc439d873d09d6 0xe416c85a300d2) (w 0xe60a7808f0086 0x38a021c5811481 0x32e408740398072 0x122c021406981fa)) (q (w 0x35ec3ef40438a52 0x10e02182d90072 0x12dc02180670661 0x1f7c2c385811b92) (w 0x10e16c80391af6 0x3f410e8069048d 0x1e62033c10f040e 0x22ec1eb8067003e)))))))) (q (q (q (q (q (q (q (w 0x109405c810f0962 0x43c0d280951872 0x23c1de804301fa 0x38c0a7803905b2) (w 0x7c047873c803f 0x9e1d88026803f 0x4a413684dd1a39 0x10940338799151e)) (q (w 0x95408c8a3b17be 0x2cec45d821d033e 0x69404a8097013a 0x23c39e80fd029e) (w 0x215c0878027040e 0x7c0ca80391356 0x1ce407180b90b46 0xc12003c007080e))) (q (q (w 0x3200fc5f10a5a 0x9e5df834f014e 0xe62748ba3007d 0xd4a021c2d90806) (w 0x19e37081e90f92 0xae2034c5d10cc5 0x18cc57f40ab84ba 0x43622d82e081c7)) (q (w 0x20644e480290661 0xfec1d789c714d6 0x2e8c25040298b5a 0x5162d48962822f) (w 0x74410e817f0a91 0x99c5a4414b84da 0x16c423a81ba82af 0x214a0b8c59d0c52)))) (q (q (q (w 0xd543a841b582ee 0xb4407e88a28373 0x7a605084b3096a 0x1a242b386bb104d) (w 0x26520feca310c16 0x4944eb42198a36 0x49605a82570486 0x8a61e383350d9d)) (q (w 0x97a115c6650469 0x8e632183fd0afa 0x3641c382d90055 0x111c0a784030f46) (w 0x190c3c480870efa 0x317c471402b8472 0x91e11c85bc81b3 0x8e41238ae11201))) (q (q (w 0x237211cc643050a 0xd942fc42478906 0x219a12bc5d30a72 0x132a023c29d008e) (w 0x159c67a87f9006e 0x28042f3885d0d1a 0x10bc475425d84de 0x2c405a865684bf)) (q (w 0x31d40178b368507 0x19d433f82831176 0x1045c140db81b6 0x13cc39d4285853a) (w 0x1df40438788859f 0xb8e17b822485c3 0x2dba06dc20701b5 0x43c394430381e2))))) (q (q (q (q (w 0x81c26084d6821f 0x18a42fa430d81e2 0x279c51f431f8ba6 0x1b1c19480ab0aae) (w 0x171c07981f1021a 0x3ce0b287288157 0x2842086cc1d1065 0x640a3416588ae)) (q (w 0xcbe5578b3283e3 0x1dca19ac4e70105 0x20a047c793011e 0x584394434b89c2) (w 0x1944494833082c3 0x2a8431a85230b42 0xd6e12a8a30869f 0x34405880b500ad))) (q (q (w 0xa746cf40578196 0xda627689d486cb 0x8de2158433046d 0x16f21b5c0f10e65) (w 0x20921b6c731029e 0xcdc630436f8732 0xe26132822a870f 0xe245cf438f91e6)) (q (w 0xcb43974389885e 0x61e31781868727 0x20821d8c40d0a4d 0x16c414040f781ee) (w 0xf2620188028503 0x5521e5c4850ab9 0x16540a2415587fa 0xf364ac8b32828b)))) (q (q (q (w 0x7921cbc007072d 0x16c416f41e58ba6 0xf3e17d855285bf 0x2cca1eac0251445) (w 0x17cc00f41838306 0xf7604f843c803f 0x1ca20f6c1ed0e51 0x42439441ef83de)) (q (w 0x41e08387288213 0x1ca20efc1df0e51 0x7e439441f783ee 0x92e125872883f3) (w 0x1ca2122c2450e51 0x78439441e383c6 0x186030872883c3 0x1ca202dc05b0e51))) (q (q (w 0x4bc394412d825a 0x4c60988728825f 0x1ca2085c10b0e51 0x17c39441118222) (w 0x2a6054872880bf 0x1ca20aec15d0e51 0x57c394416382c6 0x4de09d813682bf)) (q (w 0x94a09ac13b0269 0x4ec5b242538276 0x48e04181228277 0xf9e15e86ef0571) (w 0xfa61fe8ba3062d 0x12e21f8c4eb1a8d 0x4d220bc2fb021e 0x168c25d41b38366)))))) (q (q (q (q (q (w 0x10762d48ab88833 0x102e0788a0f0815 0x1ed20c7c9e7031d 0x94624e835504a2) (w 0x27406680130441 0x11162b88d7e887b 0xcee1e2833b05a5 0x113e46a87fd0cc1)) (q (w 0xc1e1fa830707dd 0x12d416b85811392 0x15d41834451896e 0xb744f284511392) (w 0x1d8a228c4b705ae 0x1cdc0f9876d0fb6 0xb1e12282c688f3 0x78e0f781e302e5))) (q (q (w 0x90443380351415 0x126e23b87708917 0x2e446784c71175 0x30e420c449f8ada) (w 0xe440a783b08833 0x108410f44ad87b2 0x82613582091996 0x14dc1b389510575)) (q (w 0xbdc2d98a170962 0x108609d8acc8577 0x2540508bbf0ee5 0x139c69c878c8973) (w 0x278a25dc0250f1e 0x19ac286856f10ee 0x1e32260c12112ae 0xec55e44c7800e)))) (q (q (q (w 0x92c56644c985f2 0x2aac51587b8899f 0x13a6327889889af 0x5860798ddd02c1) (w 0x69219bc3371829 0xf82293c01d0036 0x3332296c3e306b2 0x72e0e58a3d1ac6)) (q (w 0x1e2a10cc2990431 0x1e343c98765069e 0x1e2c27084c6869f 0xa8e2d882a2898f) (w 0xb1e0fc82a9058d 0x17d41828345056d 0xbf42e984fd1a46 0x1fbc151872c856f))) (q (q (w 0xf6c18589488547 0x426084815e8617 0xf40b9810701e5 0x25ac1984107825a) (w 0x168430f8485025b 0x17da1edc5b11312 0x6be0f384f7035e 0x1c420f3c12111d1)) (q (w 0x8e43b0448588e6 0x14de59587d089fb 0x7be27d81ef0ac9 0xc229cc10f096d) (w 0x148c018ca0d113e 0x5cc08585068aa3 0x15dc2ed83310a62 0x12c430e893b0c3e))))) (q (q (q (q (w 0x2bc3dd8c228a0f 0x79c12182e50a1a 0x154e23a81211ab6 0x36a2083c10702b9) (w 0x2634252447188e2 0x1cda252c4030952 0x42c25a44a9800e 0x3ca085c59d0a0a)) (q (w 0x33f20c4c189031a 0x171467d418d82f2 0x141614782b10c3a 0x9bc21782510931) (w 0x15565c388ee84a3 0x333c654809f06e5 0x1f7c2a789e2813f 0x14e4044858705be))) (q (q (w 0x351a29cc489082e 0x71c0cc823d0706 0x1d443498295057a 0x29ec56b849d06aa) (w 0x3c42178a010932 0x71e20784108333 0x226c12f857f078d 0x2e6a1c1c42f0142)) (q (w 0x278a12ec25d09da 0x178438044118a1a 0xea22a7c4290862 0x3521d4c207175a) (w 0x2840d687a90506 0x356396820701e2 0x1cca160c2c10195 0x28465a40d581aa)))) (q (q (q (w 0x9ec0b880dd084a 0x353c08140dd8b62 0x20b4219817f05a6 0x227447080a30446) (w 0x1cec0b8c0a104de 0x24b206ec0dd04f7 0x14ec6b445599746 0x11d43198af304f6)) (q (w 0x1cbc39680d501ba 0x18cc0f782de81ab 0x20c39840dd8732 0x1e3436187828ab7) (w 0xec465087988abb 0x1574270878b0763 0x1fbc39d455d8ab6 0x22222afc26504de))) (q (q (w 0xcbc2f587a7067a 0x1cc459983a30306 0x28e2af80a30a7e 0x157e38a81710f21) (w 0x15742af80a30761 0x1cb406a85bd01aa 0x27c43240a38e5e 0xd5451a8ad70452)) (q (w 0x2244504409f9212 0x35c40540d5802a 0xe8428183f51022 0x5421283c50bf6) (w 0x15c36780af001e 0x35e2da80d10196 0xe0400680c1060d 0x163c2c88213082e))))))) (q (q (q (q (q (w 0x15c06a80d68183 0xbf411a809501a2 0x57a02bc0c1021e 0xab40f089e30656) (w 0x43c0308057060a 0xdac5f784890e26 0x174c5e2853f0b62 0x1ccc39d80a305fa)) (q (w 0x21fc66740578e6a 0x181c1aa86b5100a 0x2fbc24c8bfb093a 0x3562178a011b2e) (w 0x15e02b873306d6 0x35e39d83970e6d 0x1804078809f0dd5 0x1ccc06b842f0106))) (q (q (w 0xe2202bc0a300ae 0xbec29c80c105a2 0x1cb204fc5b1021e 0x56202bc55b00ae) (w 0x153206bc42b0bc2 0x786654880f1386 0x12d4168858f0455 0x13ac115c2fb096e)) (q (w 0x9a406b81e1055b 0x379c0ec81cf04ca 0x1094168838e81af 0xe6c03080f90642) (w 0x365c06b40f987fa 0x30407c894b0e26 0x1cec08782fb0e6a 0x14fc04884750b62)))) (q (q (q (w 0x30639680a300ae 0x15c06080dd0e6d 0x15e2da80570b4e 0x1cec244809f0e65) (w 0x28c02b80b3072e 0x10bc4788c6a813f 0x15c06e80b28183 0x13843c1409f813e)) (q (w 0x250a06bc087081a 0x15a06ec8f305a2 0x66439940578166 0x15c1cb873b0a7e) (w 0x27c2d3872d0146 0xf1a02bc72f0b6a 0x28406d889b003a 0x348c198409f885e))) (q (q (w 0x18ac546859d0502 0x40c01986668147 0xf0c3fe85270ada 0x5f405182cf078e) (w 0x81c47181a504ca 0x28402b873709c2 0x156c019c7330e6a 0xe2c443878081f3)) (q (w 0x1cdc07c84e101ae 0xd2c3bf40d78066 0x1cdc01980d70f16 0x161c1a484b28067) (w 0x12840498453069a 0xff4140818b1746 0x16c4049c09108ea 0x15c01986370b7a))))) (q (q (q (w 0x28e70680a28067 0x35e0fb806101e5 0x3e616789050e25 0x1cca0c5c2650559) (w 0x43c05180d701f2 0x15c01982450e6e 0xcc31b80928067 0x156a019c0570b62)) (q (w 0xce39780330166 0x69463f82731615 0x85c185409391c6 0x2c9430e81ef051e) (w 0x25ac198847f0bb2 0x16c431a81f916d6 0x1cc207cc0570066 0x1cbc05080f91932))) (q (w 0x66631a82c681f3 0x14ac576892915e9 0x18d45b582c9054e 0x3e40fc81991c1a) (w 0x19c0570066 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,3099287203109908037636),(3,1974485),(4,1040455223477985427),(5,123703179010133),(15,76473450416678704055296052),(18,2040039),(19,118211795271732),(20,139104932782293),(21,1144053408674095230),(24,633902378396466156728018018512),(25,1148544363044741160),(28,1013428677709955124),(31,972894631460634676),(32,69827377405997),(33,15101239348),(34,8523377665533124206727),(35,69827176079407),(36,140203907670151),(38,18610956671574681050394330355585925124),(45,9195020328),(47,9195003944),(48,9731907624),(49,218257219297284),(50,62871669612198455084646532),(51,37783101264014816236085280),(52,309519165554809363059863339014),(53,572019281995571222),(54,38387859393796452441759781),(55,127002116743255),(56,8302021209458690121872),(59,2140061028622279188501),(60,1819516376227217440),(61,1144046262251348174),(62,1139528367697559616),(63,7674638251220450508936),(65,66527433515093),(67,16979255381),(68,132504305901620),(69,14430150752),(70,4611956266294424485929),(71,9372031480108071780436),(72,9408979020254428274903),(73,4611924734499090497540),(77,50583239565331),(79,4612145438921398329384),(81,77078356133924275756736564),(82,1004420927289540672),(83,117107988783156),(84,136901613223976),(85,4686035998007196393489),(86,14228299911),(89,131956831363177),(91,831933489464146074151954939920),(93,218258896773124),(94,47832111587335),(96,563003285440004116),(106,4612194978517299503136),(107,869295894159302696),(108,14227570741),(109,459413894793068548),(110,738659064540209212),(111,999917878961037335),(113,1148550411231813822),(114,4685909891718393954325),(115,1035897741673111617),(121,828759099466383400),(123,132504104345735),(131,56221839806623085169639464),(132,6494033127949890265128),(133,139103388934184),(134,2535603291679103700820683603165228),(135,11073388584),(136,11074052136),(137,11611185204),(138,11074052148),(139,9445746397716005208280),(142,2109625631959061982451267304226820),(145,38388007003780588386451543),(146,2361462498150314246151),(150,1153054010389414064),(151,127005338427432),(152,127004801294376),(153,1013429777422925957),(154,95668719894569),(155,126455045472297),(157,105565531840553),(158,562985691710398505),(162,1148557009912316124),(164,468401852191678500),(165,34156213156219589218418733),(167,139102516093015),(168,213859374194732),(169,572023680042459177),(170,1153061707440644256),(171,35738087759892),(172,2292179711696996158189207577559084),(173,16712081601),(174,828759099600830504),(175,792724804889280552),(176,8486331026406911295528),(177,828759099600601128),(178,14966317115),(182,220455974060076),(183,136902151184436),(184,562996687028002856),(189,563017027993190445),(193,61578758774869),(194,1153054009718202557),(195,1148554810285105371),(196,1067454278367510568),(197,6051022999119355945012),(198,508963937866719277),(199,314473646348316744244521140240),(201,138554573168781),(202,134156593676493),(206,13503521126143398363185),(208,69825900986415),(209,4464621016579626623017),(210,3557064724),(211,2535528999559530187260511503294468),(212,311998672632244966467196944437),(213,132506655138007),(214,3557031941),(215,1153060609002889409),(217,105014568730665),(218,32988906004525),(220,1010196855121231822689615314988),(221,77380661434359821083853020),(222,1121517267924459717),(223,1108007568621101203),(227,53882311630898),(229,1819489986874253350),(235,508963935249285137),(239,106114751782952),(240,2535581007550171734135710301929516),(241,132503634845736),(242,1148557008100319425),(243,495453140528119849),(244,1099008066617778229),(245,1148550411634614491),(246,97318390079528),(248,1771072099552969424901),(249,16711688304),(250,1153054009718055057),(251,106114751537192),(252,132504104607784),(253,136897653899316),(254,2576138397908276654113774499119148),(255,1842023930479697924),(256,1153061708514320556),(257,1139547609419669697),(258,139103053717710),(260,10773461521438949605416),(261,549493036447866899),(264,12550823988),(265,12013690932),(266,73752813487830726515269685),(268,572025879065534511),(274,1148541614467727558),(275,38388006841624609092345888),(276,3394583760066339667988),(277,8707709969686982205492),(278,846777896022474804),(279,9002857885867223318580),(280,8892267488468502978696),(281,9002839868169239298100),(282,9002857882567748780084),(283,38388006891179600975142974),(284,16980385985),(287,279247368904425476),(290,106115287646248),(291,572003885477339174),(292,1013431976714739872),(293,136902151184424),(294,1139547611433017560),(295,8892402629997194043444),(296,4612122914324849532960),(297,136352328261673),(299,348491518001465400756475900810715731574837),(302,11419241682131790059464155847375188280222194974764),(303,563009333559468052),(304,136905372737720),(305,594278926857314722547483836551),(317,1134953839704055848),(318,1148554810285105367),(319,139100906020916),(321,26105536516),(322,1819524076835168309),(323,1148557009375387700),(324,4685968447862754254886),(325,1148553160883421371),(329,3394583758416938180640),(336,572014334193319983),(337,1148557009375387712),(338,9335137992517187469517),(341,110621398472192531379150926),(347,77380661434359820882386996),(349,9372026980363111424146),(352,218256615145492),(353,68725651234869),(354,311998672595351474469943549992),(357,9335047914476721348704),(358,1144030862040858677),(359,138552692973661),(365,1842190506357235744),(367,1153061708514386092),(368,1144053407936053374),(369,1148544913673740498),(371,5172623580417572755749976662515765),(372,224855832395784),(377,9150598488138068787264),(378,562985691106353184),(381,2007092),(383,136903760986196),(384,9445872477611964604468),(385,103910358917182),(388,1022420481855488052),(390,38387564200849228293480501),(392,1022418281489924148),(394,4575080794194580906006),(397,1040445876286398599),(399,9408979022453854183644),(402,134155586535557),(404,224306412503116),(406,117107988676660),(407,53332153114692),(410,544997683157966889),(411,38084705520616069168504910),(413,11953909041263882174468),(417,27808430148951555226779652),(423,67707778565886061436469312),(425,224853684822022),(429,69826370838587),(433,1112492474402897972),(434,69827176570927),(436,38388006967746843095203917),(437,15032918049),(438,139103322161273),(439,139104396099809),(441,504463086280081412),(447,4612190474917672091701),(448,15167692852),(449,68725986992181),(451,3542193746401240424526),(454,75264524615086170844102863),(456,139103723774005),(457,81922609545268),(458,112713230590088),(459,140204713058356),(467,25692736087560076143017988),(468,4612190472168892964884),(470,14757823148216879308818),(476,864796144500572213),(477,83023128199221),(479,15503909030),(484,1153045213960839328),(485,1148544913069760719),(486,67076048461901),(487,882806693041438772),(488,1017930623573082164),(490,631425591586592153365460287678),(491,4161183766),(493,77380661380312225562501310),(494,46732801024005),(495,132506319167540),(499,35738288914454),(500,1013429777355817156),(502,999917878962077846),(504,130300517253171),(505,140202229817479),(517,4612122915425703436329),(518,1139537163924217958),(520,9408965499558934593647),(521,53332421566486),(522,69827377619015),(523,124257967702056),(524,8707854111820072910996),(525,950360687451996212),(526,1148554810553671864),(527,127008694296791),(528,1121514517600575529),(529,132506654711860),(539,1567320846489067604),(540,139096341798996),(541,136905708282049),(542,29140413759493),(543,15101255893),(544,1153045214095073300),(545,116556286443604),(546,3136185211349763145732),(548,9408979022453518598337),(549,8302025744948517314766),(551,1824008432324231172),(552,129756802203812),(554,2751627271),(556,134155922079877),(561,69827377635407),(564,468430990793498671),(565,866596112242166784197556568142),(567,218254400356356),(568,77379554494590914934702240),(572,1121464484453072960),(573,572019281995767849),(577,571986292485963813),(578,77380144799410672119767247),(581,175807132578672812746151706628),(585,29140413915141),(589,1013432525932642388),(591,56631493320757),(594,1153045214564884640),(595,17114800353),(596,1745008),(598,1139477233024032821),(599,27381252195),(603,15839297700),(604,1008924520473862165),(605,77077544405109838929723433),(606,2140020493476518051844),(608,631424986090592554350415495209),(609,56630687809577),(611,8486511197329034125408),(612,9076770979996406718599),(615,136903627644968),(617,1639371844329447468),(618,16979533911),(619,534855082268683806469490794558),(620,544992184458616854),(621,4686036006805437251688),(622,216057591799814),(623,132506252402881),(628,628949711471195467458880929984),(632,4575296993365510701100),(633,116556621946973),(638,1139534415010627648),(639,139100905013300),(640,77380144857956366622785709),(642,42540468488699838432398553972463886369),(643,633902378211953671196877766696),(654,9445881518898026217662),(655,14646976032443782733845),(658,1085494518219399334),(659,4630945797),(662,47834259382294),(663,1148544913740849359),(666,14631444625),(667,1153060609002537124),(669,1148557009375387855),(670,1040455223410819208),(679,20771479603947184743181294286099922988),(680,77380661425349872177651920),(681,633902377437118297628939370537),(682,17115128945972093891309668744850210820),(683,1842040971433844782),(684,1013430877068910752),(685,117655865196629),(687,554661819595744203951200182312),(688,309519165997400627436425879556),(700,1148557008301678808),(702,9445872500154771898583),(706,1112490274036547605),(713,122610378350624),(717,139104395730996),(722,314474553042857115393682931732),(723,136354543091924),(725,2990397),(731,1148557009912299708),(734,123709421158521),(736,140754200232120),(737,3542202753600629358668),(744,2147663877),(747,140204444491992),(750,2576145827663652890331965334962229),(757,4612172460519162650677),(758,562985690569449504),(759,2398360480550706520068),(763,139104395731132),(766,68726724984883),(783,1153061708313116862),(784,123709488226454),(808,132506655056079),(810,342311506039324676),(811,213856219611140),(812,216055242866692),(813,218254266122244),(815,213858904293420),(816,222652312633348),(825,3318049),(827,3252517),(830,3350821),(833,3252519),(834,562979093835259945),(835,3837197513300155637798),(836,216057927548972),(837,572013784035156009),(838,217707194990636),(840,222105241501740),(841,224854020571180),(843,9076811514592278274198),(847,38388006873149258003284014),(849,3187007),(854,15053106167432971141196),(857,3219781),(859,3318085),(862,3252551),(863,3285319),(864,3318087),(866,1153061708849963198),(867,222657145061452),(868,217709342736460),(869,14647120165776485146642),(870,26643054691),(871,3394583758416938008596),(872,35737282281494),(873,3318097),(875,3318109),(876,9408974517197441671207),(877,53332153114644),(878,3318111),(880,15053106176229332672544),(882,14430150677),(884,18135842856281025699545094),(885,563003285440168001),(886,140202833862860),(891,136905372737751),(906,1139533865389334624),(907,69825095983126),(908,1148540514956067020),(913,1080969473349263401),(928,140202699579596),(931,9445818456959310586071),(937,6308945939),(938,69822545518633),(940,8486515701484524347494),(943,1139548159443697837),(980,46732801212438),(981,490925348289355796),(982,563009333223923780),(983,69825297276990),(984,5704745013),(987,5838733332),(990,1819489987679658030),(993,51682885394454),(994,1148557009912430812),(995,4021822604766240997454),(996,47831507533831),(997,9408839395470833500310),(1000,139104396001444),(1002,69826370871318),(1004,53332152754193),(1005,139104932995287),(1007,17114325164),(1008,140204713124056),(1009,563017031214342189),(1010,4464621033075656753200),(1011,1040450275608510614),(1012,1121520016703504534),(1014,1099002018432434381),(1016,15101255815),(1017,69827176415297),(1019,9408979022453115945148),(1020,1787975784867209222),(1021,572025875709927444),(1022,50583239294995),(1023,4685932413567103205380),(1026,3320765255823988736044),(1027,563017030140936269),(1030,16980394189),(1031,508966138500735024),(1033,508963935249268753),(1035,120960574455955),(1036,1108004270019068039),(1037,140204713124024),(1039,563003285440004149),(1041,69825498669118),(1043,98531513050719486512644174),(1045,73752813663472761250160660),(1047,8892402623948336406704),(1052,508942496181854240),(1053,572019279445434400),(1054,9003029011654390005852),(1056,69827377725500),(1057,9298258023415256064196),(1058,134155586904269),(1059,1085498366040318128),(1060,1085498365838753873),(1061,69823350833184),(1062,69823350849574),(1063,136905708208312),(1064,572025878327337013),(1065,4026966052),(1066,137997098778716),(1069,1035944469373296661),(1070,563000534983155732),(1071,14905478154053499658272),(1074,4649007398023202455628),(1075,4161183782),(1077,31133160660864922755940356),(1079,1139531116745236676),(1080,9298258023415256023236),(1082,74357129228999522687541286),(1084,11207589910),(1085,508963937866588197),(1088,15503908903),(1089,76473634987712128386293907),(1090,130300517498972),(1092,405366852517666820),(1093,549710667369640007405794762793),(1094,69827377856604),(1095,69823350874150),(1097,8523227183),(1098,508942496047636512),(1099,53332622934081),(1100,140754200477912),(1102,563000536660975669),(1104,140754200477880),(1106,14942295096402295554124),(1107,563003284097843253),(1109,140754200477909),(1110,126455515504777),(1111,4161183751),(1114,136905708183736),(1116,69825498636358),(1117,3557081110),(1118,77078356138419077612617814),(1119,563017031214440493),(1121,563017031214661709),(1123,3320765255823652986886),(1124,9003029011654389760085),(1126,53329065590801),(1127,5839142982),(1128,5839167558),(1129,74357940935341591244529842),(1130,222656809050118),(1132,4132561614353581309996),(1133,69823657405496341939363893),(1134,5704687652),(1137,4026966036),(1138,68723839246356),(1139,4058752127208774164559),(1143,31131979902594524645613572),(1146,46732801359908),(1147,134155586797677),(1148,12885696545),(1150,257516917532217056534332588038),(1151,46733606740021),(1153,69825297104934),(1154,62128917282833),(1155,1148557007697666261),(1156,563003286044188704),(1158,1148553160883396798),(1160,2751725575),(1163,572019281996005417),(1166,5838544903),(1167,3136320334185749331972),(1168,5839044646),(1169,53330676514864),(1174,1013430876867526816),(1177,1067415241476603952),(1180,4058752127208035762198),(1186,38387564160312983222321196),(1188,1148538315932745878),(1193,1139547610023682263),(1194,57181517570055),(1195,495453140528185385),(1199,69827377872990),(1200,1121517267790217412),(1203,1108012517093523543),(1207,9372080965826292457557),(1208,8855473099851636269140),(1210,572025879736934494),(1215,9408852906269715513494),(1216,9372026932528314458153),(1217,16980295892),(1221,508963387104108580),(1223,19647295310230786880356356),(1224,544996034964144169),(1226,69827377872958),(1227,4612194960923569856553),(1228,1157564208629153856),(1229,9445881516150925017260),(1230,9445881518899099713708),(1231,26642407428),(1232,1837530776884428881),(1233,563000534983155748),(1234,34088216174613),(1235,4575283472122610548780),(1238,507923),(1239,53332421550148),(1240,572010485097603104),(1241,1148557009375387838),(1242,1153061709319692478),(1243,1108005919353659539),(1244,5839044670),(1246,4575080794195117850668),(1247,4575067281746565644332),(1248,140204712845505),(1252,14967038156),(1256,508960090381459488),(1257,14430036070),(1259,2361457992901419450412),(1260,37782916774043436552929324),(1261,4648867771589467684908),(1262,4648867771589669011500),(1263,1139531666433941652),(1264,1121517267924459716),(1265,9408965508355497582782),(1271,127008492937429),(1272,1108007568553975958),(1273,572025878461775924),(1274,9408979020803647135934),(1276,468430990793490473),(1279,68725651152941),(1280,68725651284027),(1281,1135029716073300092),(1282,9408974517205159870566),(1283,46731995906053),(1287,68723839295520),(1288,8523595835),(1289,1157494381789184064),(1290,9408924972110560370878),(1291,15973802199),(1292,140203907670231),(1293,572024229395554336),(1294,572025876515348512),(1296,468396903785209861),(1298,127008023158934),(1299,495453140528324646),(1300,999917878962077719),(1302,972895723387936791),(1303,572024229395554366),(1306,68725181653069),(1308,68725584339004),(1309,140203907670182),(1310,1819489987478298665),(1316,131400163344478),(1318,138553499295951),(1319,1153060609002537147),(1322,77380661402830224773333190),(1324,1824027674583752780),(1325,1783495277937418316),(1327,8523287566048020906046),(1333,1108004270019068111),(1339,1040453574210543748),(1340,1148557009375371469),(1341,563003285440143392),(1342,1148554810553671896),(1344,549493036985049138),(1346,200665972908036),(1349,56629211316271),(1351,31131979902594524645572612),(1352,88255421988844984502124548),(1354,42374132388109497791028127430919815206),(1363,1148557008704118973),(1364,9335174032858675683512),(1366,118761685311583),(1368,16577495204),(1375,123709823819924),(1379,9445746397716005191873),(1381,14765711573),(1382,16711868600),(1383,141304224751742),(1386,563003285842878496),(1388,139104395993264),(1389,9445818456959444770976),(1390,52232909922324),(1395,53330676203540),(1399,139104932864213),(1400,990910679573217428),(1403,140203236540623),(1404,136904298913985),(1405,9445881521099398504670),(1406,1148554810553671895),(1409,572013781887393833),(1410,571991791386394668),(1412,3394583758416938303494),(1414,15503892644),(1415,15839436964),(1417,1148557009375518910),(1419,9408965510005369061569),(1421,35738288988177),(1422,436899747228983361),(1423,140204444623064),(1424,69827377741889),(1425,572024230469492801),(1426,9408924967162288283820),(1427,9076798002144061571207),(1431,572025879736934465),(1432,292768064666263573),(1433,8322211925),(1437,5838979125),(1440,139102651064525),(1441,118761685901447),(1442,572025879736934462),(1449,69823350931504),(1453,69823350849558),(1454,69823350874134),(1455,69824827367477),(1456,76171329727817776872530084),(1457,562985691106394148),(1464,134156258173124),(1472,140204713058524),(1476,9335178535360133562461),(1487,563003285440069692),(1489,15101280465),(1492,74357793311820262300000297),(1494,563000534513369133),(1495,47834259144711),(1496,126451958226985),(1499,4686036006804967399511),(1500,9194176532),(1503,14430150804),(1510,9261373532570748764310),(1511,631423777755100336306609701014),(1515,69825498636373),(1516,38387564236863727164506116),(1517,56630687875113),(1519,120960574963860),(1521,140204444393665),(1523,6308945958),(1527,508960089911697440),(1536,139103322153170),(1537,1837521980522930254),(1540,5839044627),(1541,4094124070),(1542,57181517258799),(1543,5838635016),(1547,544992182982221832),(1549,5838782483),(1550,563017029335531597),(1554,53332421533776),(1555,508963937866604583),(1557,307043285955930541509908742220),(1566,9482747966750479745108),(1567,30829305680793252013326340),(1570,963887429252333654),(1571,1112523263144820949),(1573,459414994304696340),(1575,136905774579814),(1577,1819489987612450848),(1578,495453140528029734),(1579,495453140527923222),(1580,495453140527947798),(1581,69825901010991),(1583,14227513365),(1585,38388006877664403509452853),(1589,563003285440184340),(1592,56629010014249),(1594,46732801130504),(1595,37783101318059662709833774),(1596,56628405936150),(1597,56630687735849),(1599,68723436593172),(1601,999903582089379975),(1604,468400752277372945),(1607,1787996129121157170),(1608,69825498636353),(1615,1842007985816510510),(1616,563003285440045109),(1617,53330676531248),(1618,4685941425713019625513),(1620,68726725238869),(1625,69827377856572),(1627,1148554810553540824),(1628,68723839246372),(1631,255033179472752825838554226692),(1632,31131979916107522685370389),(1637,68723436593188),(1639,68725584339012),(1640,4132561606655657492524),(1644,8523726907),(1648,224855966539780),(1649,68726724976693),(1651,563012080190865453),(1655,30829748429675369062522886),(1657,1010196855158192875277879296077),(1658,554003234286264358),(1661,563017030140862524),(1664,47831507435527),(1667,508963938873499696),(1668,468412297619251205),(1670,15089900570890291265540),(1677,4169459613796068098093),(1680,68726725025851),(1681,9445881522748867059900),(1684,69827176546369),(1689,468400752277233669),(1690,292763115857453076),(1693,1639378441399410732),(1697,3136315798696392441860),(1698,46732801286149),(1699,68726725247027),(1701,9445881521099398504638),(1707,4169450606598088564777),(1708,12027628455864977121286),(1709,77380661294670157846200361),(1710,140203907670055),(1712,4649011904371877314631),(1713,222105711403052),(1716,139103322218702),(1717,10805051408),(1719,1153061708514443439),(1722,12953329760),(1732,418881500093194260),(1738,1139543211977179300),(1739,62126769430560),(1741,88253540411941717050294276),(1742,224855832305670),(1745,136905574064254),(1751,495453140528324615),(1754,118760544469125),(1759,463924093772226582),(1760,53332152950804),(1764,16174915748),(1770,1085491219885859022),(1773,3837386691973973352455),(1777,4648867771589668995111),(1778,311987186397950437611635310614),(1782,47834460594229),(1787,4575080795294830805029),(1788,53332153114677),(1790,9445881522749001294014),(1798,139101174472756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x328402bcb330e61 0x34088845881f3 0xcc40b983b51106 0x12c4406859d0216) (w 0x42e1df812f0262 0x36c078801301a1 0x5c40508791034a 0x12fc2588af70216)) (q (w 0x42c3b6412f8b5e 0x16bc258838315ee 0x4be019812f0eca 0x3e609780f90abd) (w 0x1db2098c2c10d19 0x3e43b2807d0706 0x114006407d825e 0xb8c4bf8133076e))) (q (q (w 0x1161fe841f05ee 0x35a440686ed0375 0x2bdc13d86290b3a 0x1f401985af0962) (w 0x16d403e804505e6 0x14bc6ea407d8066 0x11d457d85870aa2 0x113207cc1eb0c66)) (q (w 0x7942248d2308fe 0x4be3158aa70b3a 0x5c6019807d0e76 0x46412080af05cd) (w 0x81c17b85af077e 0x5c6399803302e2 0x5c40ccc9830e75 0x5c404f873282e3)))) (q (q (q (w 0x97a04fc033097e 0xaa428341718142 0x18dc23a84b10a5e 0x1f404f85bd0b5e) (w 0x2bdc085407d8066 0x27e01985af0962 0x12c408782fb1191 0x16c02f800c8217)) (q (w 0x358c03982bc80b7 0xde419486c705d2 0x1cea039c37d01e2 0x42c019409f813e) (w 0x42a0ddc42f00fa 0x6ec04f41cf885e 0x16bc52a409f8e66 0x73c04f81988377))) (q (q (w 0x259a0ccc07d0066 0x10ac21988cf1ac2 0x1e441d184b10216 0x18040cc877f0e2a) (w 0x27c03e80330b5e 0x1f4022803280fb 0xcc2de807c8067 0x82434940338e5e)) (q (w 0x1b8417a81c90cfa 0x1f613780f11246 0x27e10385ef16c5 0x266c0dd81e30a01) (w 0x148c2d7847d0516 0x5620ccc63303d6 0x1ff437c84271a76 0x122c0a8868d0ff2))))) (q (q (q (q (w 0xa4407f8101005a 0x31e44c58c170982 0x81c0908a8b18e2 0x139c0ea85d30bbe) (w 0x34d46cb868c81ff 0x3c43d48a07133e 0x1cd20acc0a111fe 0x260c019848901fe)) (q (w 0x187207fc7330e6e 0xa3c05782e5179a 0x16c46388c791ab6 0x265c28288948377) (w 0x12240dd879904de 0x16d407f86530b62 0x6ee01984e7055e 0x17ac5458a0104b9))) (q (q (w 0x10bc13786851472 0xcd40dd873b0f02 0x3fc019820709ce 0x1e74137837e8377) (w 0x3fe39980ff0376 0x21c39889c10e5a 0x277410d81488377 0x10bc3428a9518d6)) (q (w 0x162417284c08293 0x7262d883ef07da 0x180443a81490e75 0xa3c09085b1040e) (w 0x6ec07f848918e2 0x3fe39a803309ce 0x2d41e384ed0ca9 0x26c05081710926)))) (q (q (q (w 0x1cec3c0842f18f2 0xcc19a820701fe 0x3fe39987370376 0x31e405783fd0391) (w 0xcc27280ff08ea 0x31e405781c88293 0x16f40a4873482e3 0x4fc0d240ff81fe)) (q (w 0x6ee2e58cfa8293 0x56401941cf84d6 0x5644e0872c82b3 0x194c28241598e76) (w 0x177c2da82af04a2 0xdec063829283b3 0x7140d1814d06ee 0x219c45d81d913b6))) (q (q (w 0x1a1404d84bd0912 0x18040ac842f039e 0x81c27380ff0b5e 0x1cdc39980331a8a) (w 0x56402280fe82b3 0x566258880c81ff 0xcc19a80ff0e61 0xcc19a873081ff)) (q (w 0x3fe07f87368347 0x90c62c828f0821 0x16ac13c41d98242 0x14342a4818109ea) (w 0xaf4147825513c6 0xdac0ea889517de 0x174c07f803309ce 0x796244873303c7)))))) (q (q (q (q (q (w 0x269c27a8a85135d 0x1f942a483770302 0x1434501861e83d7 0x281c5f7828f03d6) (w 0x194c07889231946 0x7540f287910f32 0x139c30085b5055e 0x28c39641e58066)) (q (w 0x28e39d81e501fe 0x324120820f1a85 0x305c029804f018e 0x4bc396404f8242) (w 0x1ccc24480a303c6 0x14c464181348147 0x1cea063ca17077e 0x15840f040a38146))) (q (q (w 0x262c60b85130026 0x139c67381d503ce 0x14142178a010e6a 0xabc32980d50b62) (w 0x3fc05185df0b6a 0xd0a06ac4890066 0x1b3c50389110132 0x126424e835506f6)) (q (w 0x15144ec4099885e 0x30c0e281cd18b2 0x48443a8c6b009e 0x26439a842f09ce) (w 0x28c2d880ff0066 0x23da027c48901aa 0x21946678ca905a2 0xbec1bb837b0932)))) (q (q (q (w 0x3fc300849d0962 0x13c051842f07b2 0x3ac15480c68133 0xcc04c804f11f2) (w 0x113a027c7330912 0x9a46b181e10bc2 0x365c44a82bd04e2 0x139c503891103aa)) (q (w 0xb942c482248133 0x2bc23a84d903b2 0x1cd4051c4750392 0xcc02784e707fa) (w 0x35610888d2818f 0x3401080230835 0x128c1a483190076 0xedc5d1833104a6))) (q (q (w 0x107c1e5863707da 0xff40aa82f705c6 0x3fc01985b5018e 0x1e62010c04f08ea) (w 0x3ac04887670132 0x13c1fe80a30042 0x13c022803309ce 0x1cdc027802101f6)) (q (w 0x13941fe80a28043 0x11601081a28077 0x117429681ff0d71 0x6c199888905a6) (w 0xf0416886db10e2 0x1e5417d84b10306 0x21c3c684e5085e 0x2c0418b330746))))) (q (q (q (q (w 0x3fc01080450f06 0x10c44e840218066 0x86010872e808b 0xa0c06286751521) (w 0x1244461404f9442 0x14c034886b0ad6 0x2f6c5f38c1b0482 0x104c0908955182e)) (q (w 0x276a034c4e70172 0x2461218241041a 0x203c2f4833707c1 0x13bc2b485c91aae) (w 0x2660ea8271117e 0x28e0298d33181d 0x1d4c6048d0705dd 0x754090811f097a))) (q (q (w 0x2646b186c10522 0x247433040c78172 0x358c0638c1b029a 0x75405180b90132) (w 0x264051823f09ce 0x26605c84e703aa 0x211a063c8bd0e75 0x13ac12740ff908a)) (q (w 0x47e1ea85c50bc6 0x4c2097c9b30f31 0xcc05080f11a6a 0x4ba098c2950522) (w 0x8401984e51432 0x14ec15b8718825f 0x5562d8862713ea 0x248c36c8687137d)))) (q (q (q (w 0x84097813102aa 0xa541488033051e 0x1a1419e8cd0825f 0x9bc10385eb173e) (w 0x2e7c26985e88263 0x6e424e4155885e 0x5541588a7b0932 0xa440a886930df2)) (q (w 0x248a0a8c42f052a 0x4bc0a8c15104e2 0x54402b80210a7e 0x1cea097c0210a7e) (w 0x1cc43008a13136a 0xa3c010853f1666 0x2841d44151825e 0x1a7413a4183885e))) (q (q (w 0xf1a082c1050cee 0x9020d1cd091a66 0x11aa040c20f0102 0x6e61698323146a) (w 0x2e7c2f4801b06e5 0xf1a0e4c42f0182 0x766217825f06e6 0x9041e083731a8d)) (q (w 0x51c0ec80c5074e 0x60c2178de3020a 0x51a082c1c904aa 0x7c200ac01d002a) (w 0x46c00a83c70022 0x72412a810513ae 0xa7a008c183085e 0xcf416986b10d46))))))) (q (q (q (q (q (q (w 0x10bc3008b9f0bd2 0x1acc36e81b8802b 0x1eb414f86a50d56 0x180400a81811952) (w 0x59c0b483d9085e 0x30400d8b9e802b 0x97c00d87ac8183 0x4400a80c10302)) (q (w 0xcc010853f0c02 0x460a8842f025e 0x115c39a8b1707a9 0x2f432a8a35092e) (w 0x306c2f18d470b8a 0x18040e48de306e6 0x10bc14780210a7e 0x6c04184e50bbe))) (q (q (w 0x5601986db065e 0xf34177856b0179 0x2ec169852d07c6 0x1aa435386b30d7e) (w 0x5a40b3829f0d4a 0xcbc272801b002a 0x1cc404183a30db6 0x180409781510022)) (q (w 0x1dfa008c7330066 0x12ec50c82e511a2 0x8401984e50f16 0x161c2bb81948177) (w 0x187405ec5d90662 0x18cc2d884750183 0x352a082c02101c6 0xe6431985230062)))) (q (q (q (w 0x11d407180c08063 0x18cc00587310b62 0x4614780110042 0x139408280310eb1) (w 0x1cca018c0210066 0x2f3a060c0111946 0x90c28682e5015e 0x16c409081e713f2)) (q (w 0x414502861e820b 0x2c4c39d411b93ea 0x284c244811a825f 0xcc010853f0c02) (w 0x73c04d84bc8237 0x2f204dc42f10ce 0x18d430f861d0a52 0x2f62d880210ece))) (q (q (w 0x2f42918a15023d 0xd3c21781a30136 0x8429f8601020a 0x30408d85df0066) (w 0x6ca082c4890022 0x1db2024ca3b0092 0x47e01082a30552 0x31aa0a3c2a90ecd)) (q (w 0x305c09080c510ea 0x51e0248146818b 0x47c2d88021018a 0xaa405240c58066) (w 0x10bc0d1823f018a 0x4140088601023e 0x1cc439980c10066 0x47c08d40a58106))))) (q (q (q (q (w 0x178a062c0830e62 0x2f2082c5e70302 0x843988b2507aa 0x1cc424480bd8bbe) (w 0x171411e8121028e 0x31421781050ad6 0x30405281750022 0x1ccc01980830042)) (q (w 0x18742ec8330814b 0x11d42d8863301c6 0x187c29187348183 0x1cd2071c4750c66) (w 0x18cc2a980e30092 0x4401980a50042 0x286401040a58ab6 0x351c60e8cd081c7))) (q (q (w 0xcc5d880a48237 0x446ae8866823f 0x8f20a3c021023e 0xbec08c8b7107e2) (w 0xcbc21782d11476 0x51c07187311666 0x4401080bb023e 0x12408f4011814a)) (q (w 0xcc05280110062 0x164c5c040118042 0xad405b403193ea 0x197c36986f902aa) (w 0x2962178a010d22 0xa3c15980310e75 0xcc008802118e2 0x2c457340318e6a)))) (q (q (q (w 0x72a05bc66111aa 0x244450380b70db2 0x84018828701e2 0x1ccc2ad80330022) (w 0x2bc4a4812c8063 0x14a44c88c5905ca 0x1e643b683db0a1a 0xcc00881c10546)) (q (w 0x180450980830e62 0x31414780210a7e 0x4c44ed40318062 0x35140e7809b0336) (w 0x29204dc42f13fe 0x10bc4ff81d30386 0x8429f8011014b 0x83408d411f8066))) (q (q (w 0x6ea08dc56b0ae2 0x46c11e89db13ba 0x10bc4ff8121181a 0x14fc300811f0e6a) (w 0x1ccc01980110042 0x2ec401940318062 0xdcc6a3823c8237 0x1b6c19780150036)) (q (w 0x46c01840158e62 0x3fa018c0e30037 0x24341ea83310aee 0x1243288b131406) (w 0x70401986010962 0x6c29185af0022 0x31a07fc2af0042 0x8407f80c78092)))))) (q (q (q (q (q (w 0xcc041801b097e 0x314147812e81ff 0x316010801b01fe 0x11fc24b88490661) (w 0x215405e40ff88ae 0x108c12780ff09d6 0x12fc0e086510092 0x1cc4217801b0a46)) (q (w 0x314300809b014a 0x8429f80330022 0xc43bf40498106 0x1a32018c0830092) (w 0x12fc063404988de 0x6c0108b331432 0x38c00a40838066 0x20c21789ff014a))) (q (q (w 0x50c00d80210a7e 0x2ec01980110062 0xec39a40118062 0x8407c80330022) (w 0x4600885bd0022 0xa54148826f0119 0x46008872e802b 0x81c545855515cd)) (q (w 0xfe4483401b81e2 0x238c133801a8043 0x57a00dc0f1035a 0x1b940494031821e) (w 0x1cec1eb89d308d2 0x2cc17280110042 0x2c9c05f800d001e 0x2bc1d783f907d6)))) (q (q (q (w 0x9c00885b113e2 0xebc2d883f9164e 0x444079400f8022 0x27bc007402180be) (w 0x3e00880070022 0x42019c99f1175 0x5c439a403b800e 0xfe459381371752)) (q (w 0x3c00883af0b62 0x4f2007c01113de 0x1c0074015802a 0x2c9c013400f8022) (w 0x441d785b107f2 0x1cb2007c489001e 0xeec578408384de 0xc7418b805f068a))) (q (q (w 0xfe41d782f7144a 0x2ac0c7409b85aa 0xd6c4de40a5943a 0x87c6fb82208157) (w 0xae42ee860e8167 0x12240a240bb82ae 0x109c363885e817b 0x2ea062c0f1085a)) (q (w 0x10b421380c508c2 0x2ee14b80f10142 0x1d0412b85090771 0x1f140a285b70c4a) (w 0x3162ca85ad004a 0x31439e80bb0e6d 0x1cbc21282af0fb6 0x2ee2128acb0e72))))) (q (q (q (q (w 0x31621281bd13c1 0xa440e88019197d 0xafc545885311ca 0x31e103826f114e) (w 0x1ce4071c0c5059d 0x13dc0f440bb8176 0x19143a340f98962 0x11d408b40ff9baa)) (q (w 0x226208dc62f030e 0xffc08d411f8802 0x165c08883248237 0xffc23b8116825b) (w 0x109439d89530c76 0xe3407f41178e66 0x18bc23a811b0942 0x2cbc39b40ff87fe))) (q (q (w 0x45c39a873d0dee 0x2ec212873301fe 0xe6449640bb804a 0x15f4242833081ff) (w 0x1ce208bc63f054a 0x10bc3b640bb8176 0x92c2e0411b8eca 0x4c61678732825f)) (q (w 0x81c638829d0165 0xf6417f8202826f 0x9409b8734827b 0x1cb409e80a10bbe) (w 0x92c2dd41378176 0x18f42ca85ad026e 0x47a09bc0bb0e5a 0x484123411f8b5a)))) (q (q (q (w 0x4dc0628130827b 0x109405e873c818b 0x4c64b7877c817b 0x2f606280bd01c5) (w 0x1cca062c24b1141 0x112a05ec739017a 0x312071c46d08e6 0x2b1a062c5ad0c92)) (q (w 0x1ce4212864907fe 0x2f605e8477017a 0xc840118933096d 0xdd42a5402385ba) (w 0x1cb2011c3ff0046 0x17da05dc0bb017a 0x17c08440bd84ca 0x9ac139868c8213))) (q (q (w 0xcc20a1c99f026f 0x5161fe86210d2e 0xfdc22380e3022d 0x26b447f8a8e81c7) (w 0x124c0a14117840e 0x92c554414398f2 0x54644e8772828f 0x1cb20aac0250e69)) (q (w 0x51e2d68401028e 0x10042d684cf09d1 0x3143964147828e 0x55439c40c5828e) (w 0x1ce4014872e828f 0x3140a3873d061a 0x16b427487330e72 0x1ce406282af0802)))))))) (q (q (q (q (q (q (q (w 0x2cbc42d88e48053 0x93439d826f059a 0x940628029087e 0x1cdc39c84010b5a) (w 0x4640f681088053 0x2bc120839f0a16 0x163425b87cb068e 0x44416e832105e2)) (q (w 0x3402f8db5025a 0x16b424483f3037e 0x81c20087e104fa 0x4ea014c7390052) (w 0x16542df85b90c7a 0x27c202fc4010b5a 0x245c63c8457015e 0x16b40128799018b))) (q (q (w 0x42409e877a8213 0x9402f87a50f32 0x17e01487390e6e 0x9439a80c50e79) (w 0x124c22741098b5a 0x81c34285170d22 0xdec48f411184d6 0x4b62a383c306ee)) (q (w 0xb5c00689b70661 0x4b427584b705ba 0x3f42c68a6b1032 0x16b446e8493042a) (w 0x4b62cb82070802 0x237409681410905 0x115440f85c70222 0x446012879b0eea)))) (q (q (q (w 0x48410384830441 0x51e05a82ec8283 0x207c10385130285 0x2d467a812c8287) (w 0x50c271812118f2 0x42408881410efa 0x2efc62f41098e6e 0x1ce405d8109012a)) (q (w 0xda202fc05f0052 0x42622d8a591342 0x10fc3c580c50f25 0x2262062c5ad004a) (w 0x943c587670c92 0x1dcc21d87608223 0x2264324813a825b 0x1e4c20085ad159a))) (q (q (w 0x314088812d027a 0x17c39b84010b5a 0x108202fc0290e72 0x17c39c8029055e) (w 0x2264318813a80bf 0x17c20085ad159a 0x3ca014c7390052 0x1d9202fc15d115a)) (q (w 0x20c40f40c58dee 0x11e40f980070ec2 0x1ce41ec80290a7e 0xa429f81f3018a) (w 0x21443be40838e72 0x1f6c39d40c59942 0x31600380c501e7 0x1cec00386f702a1))))) (q (q (q (q (w 0x1f6c05d8083018a 0x100458f87390052 0x1ba2014c0290e72 0x81c6f240839a02) (w 0x82c54740bb8172 0x165462388aa818b 0x1a2c5f1873c8223 0x37e439780250e6a)) (q (w 0x1cf407280ca825b 0x2e4397812d17c6 0x1cea09dc72d1bf2 0x1cf420387e1018e) (w 0x1cd46fc8c910e5e 0x1ce439b813b004a 0x58a063c0290e62 0x92c03081f710f2))) (q (q (w 0x1c4c10380b9025a 0x1cc406388f901de 0x31e39987390052 0x442096c649025d) (w 0x21c20484fd088e 0x1cec31d80290e62 0xb82088c0c70e72 0x32dc2c18c0116be)) (q (w 0xa43988409049a 0x31c39d87390b2a 0x102409641118222 0x1cd4014873118f6) (w 0x1cf2096c739004a 0x1cd42028b2f0bae 0x1ce4096872d004a 0x1cb413780d8825f)))) (q (q (q (w 0x31c0968111025e 0x104c43540c78e6e 0x81c05c88b9087a 0x1cc206cc45f0ea6) (w 0x1d4c43540298052 0x4e2088c4310922 0x1ce2096c15f0462 0x4be39680c702b6)) (q (w 0x31a09ccdc10051 0x317c09c413b800e 0x4e6097813b0ee6 0x101453e8b5f0e79) (w 0xa439c80c70b32 0x31e09c872f025e 0x31c0148ded025d 0x31e0728c4a8053))) (q (q (w 0x1a040b5812b1815 0x2c434d865904ee 0x2c60be83150506 0xce3468cef0065) (w 0x212c44988af19dd 0x3960788297111e 0x19ba097cb31043d 0x116c1eb80d3133e)) (q (w 0x173c508829b04b6 0x87c04b88530032 0x5fc03640d3840e 0x87c00c8097151e) (w 0x66014820710a6 0x25d2036c1791a35 0x118430441098212 0x34c04641398a2a)))))) (q (q (q (q (q (w 0x4ee2068798811b 0x1cec09ec14f0e61 0x1a344ed80628283 0x18e10382c3175a) (w 0x1220a1c2390ec5 0x13f43bd404998fe 0x50e0a1878682a3 0x1e020adc5fd043d)) (q (w 0x3e20afc79b001e 0x3c3c340f98b3a 0xc9c15541638f4a 0xb0a0b3c6cb075a) (w 0x1d8a0b4cce30f8e 0x34a0b5c76f001e 0x81c660417184d6 0x22bc4c7812e82eb))) (q (q (w 0x81c150829716b6 0x1cf2097c097013a 0x2a2c477417f801e 0x5fc3984181840e) (w 0x9cc3d5815a8307 0x238c0be81a482b7 0x63e32081ae830f 0x66e13681b516a5)) (q (w 0xb6065802d01a1 0x1dca0a1c1430efd 0xac3c941a382a2 0xae0b18143001e) (w 0x1e2a05ec0bd0f61 0x27220d7c76709be 0x1dda0d9c9ef1682 0x12444a241b5887e)))) (q (q (q (w 0x26bc1e283c7085a 0x28406d8527035a 0x2bc44088ba8373 0x6e439741bb944a) (w 0x8144ef41bb8376 0x2cc08c80950a4a 0x81c1eb88bb053a 0x1d82059ca25015e)) (q (w 0x2cc07cc18f01f2 0x26c19840b38e6e 0x26e4f784870902 0x285c2b484911491) (w 0x149c0d683c5078e 0x237418a80b50162 0x26c3bd80a10f62 0x1cd40dd80b3040e))) (q (q (w 0x39413380d28163 0x5944de40b18162 0x15a41d0836507ea 0x149c21e83c5015e) (w 0x68c05087b101b6 0xbdc2d982070366 0x1cdc0d980f88167 0x2bc3f340b38166)) (q (w 0xf1402583a118ea 0x2e8c05082d10a7a 0x10fc20f81a307d2 0xbdc059879107fa) (w 0x46422b8a5e8167 0xbdc14b888f11b6 0x1cd405880b301a7 0x2c6398802902fe))))) (q (q (q (q (w 0xa405884ad0e75 0x61c04d8c5e8163 0x1cc2058c0b10e6a 0x2c4059c13b0722) (w 0x120a058c73b0052 0x214a06dc3bf0232 0x285c06d850d0156 0x34c05887350eaa)) (q (w 0x5fc01440b18e6a 0x121c10240b18162 0x25462f89ef13be 0x2c60588735030e) (w 0x1ec1b8848701d1 0x2c439d40d3942e 0x303a058c0290166 0x2ce05c88bb0292))) (q (q (w 0x1cea06dc1410051 0x1b405540b18162 0xa842878cd90032 0x3c39e8019840e) (w 0x2c4254802909c2 0xa4270801881cb 0x1cbc05e872c8033 0x2c407280190e6e)) (q (w 0x1cc4014800f0e7a 0x60200cc02909aa 0x2d740cd82b904ce 0x6b439e80bd852e) (w 0x64014800f01e2 0x6b405e40e58162 0x6600c80b101e2 0x2a2c136826702e9)))) (q (q (q (w 0xa440ba40bd840e 0xafc15c885302ee 0x2a2c078801b017a 0x44170401b840e) (w 0x39400c80db017b 0x266429b40198052 0x3f4055850f0e6e 0x23740c381a104ca)) (q (w 0x68c05082070f62 0x366c47a408b8116 0xcea055c0a1088a 0x195c35b844f010a) (w 0x28405586750cf6 0x32c068802d07ba 0x53c0a8402d8142 0x21638a81430016))) (q (q (w 0x5aa045c0290116 0x2141ec808b0056 0x2a043f9402b8052 0xe141a083290b9a) (w 0x223c1038519098a 0x183c2b388e6810b 0x22e14b8d2903fa 0x13c404280ed0359)) (q (w 0x5c21b808b0a1e 0x198436986d70a4e 0x22bc0ab87bd193e 0x69447182a1135a) (w 0x81c14b819b025e 0x2c400c802b07b2 0x119c35e86e2810b 0x17342658359104e))))))) (q (q (q (q (q (q (w 0xa64305860f0ace 0x119c3d740ab8a36 0x146436e83c5074a 0x45c0458691003a) (w 0x2ac14b819b11ba 0x21400ec8ff0142 0x2c400c802b07b2 0xa421c8730810b)) (q (w 0x22c005801c8117 0xac01480850e2a 0x1dca00ec0b10032 0x38c3974085898e) (w 0x6425f8085036a 0x2c4014801d09c2 0x11046b484aa810b 0xff439b863f0732))) (q (q (w 0x28401680eb0e66 0x742708019010a 0x1c5200ec0b10052 0x64014801d06da) (w 0x74581802a803b 0x1df200ec0b10032 0xb60078793087e 0x1fb42c183b904ad)) (q (w 0x2e8c25086ed14f2 0x1fdc2bc86290322 0xb2c2018789063e 0x2f438a814f0b3e) (w 0x1cf2042c029005a 0x2141de808b8022 0x6401582af003a 0x1cec01480b1097e)))) (q (q (q (w 0x12941e484708033 0x26c398401d8806 0x150c446402b8e6a 0xeb42148c2512be) (w 0x1b3400185730d96 0x4dc0b686770206 0x69410387fb18fe 0x2162e3804711c6)) (q (w 0x1244cf802f1175 0x238c09b8c7f0066 0xc0b38c8e8137 0x5b404286ff0136) (w 0x1fec63f81370d12 0x171c02388e3040e 0x16943fd81b9010b 0x21600c87fb010a))) (q (q (w 0x214015c02b18bd 0x60c0144085818e 0x21416280ab810a 0x443be40858032) (w 0x25c03e804c8163 0x9bc62581ad0522 0x21407882f5114e 0x422026c0190156)) (q (w 0x4b203ec02909c2 0x7e403080f7073a 0x169400387610e36 0x3f407580ef0e6e) (w 0x1a440d282c100fa 0x12fc0ba868d0d26 0x5c402082070342 0x6402680290306))))) (q (q (q (q (w 0x36203ec04d0036 0x2162e3845f100e 0x124421888c70f6d 0x104c0d4806308ba) (w 0x49c0948207087a 0x21604280b91176 0x87a055c4310d59 0x12542a78c2718aa)) (q (w 0x144c0148c7f09c2 0x134042807c817b 0x15b46ed407d8032 0xd4c68680cf05d6) (w 0xa427086e119c2 0xf92042c097013a 0x31e20984910222 0x24e41a98cf310d5))) (q (q (w 0x25c04e84e11b5e 0xa404280c30826 0x13400d807c810b 0x136023809a8037) (w 0x7203ec15b0b8e 0x1e2400ec63701f6 0xb601680b10efe 0xbdc23b813314ed)) (q (w 0x1e4c3c4841f07fa 0x5ac01683bd0022 0x6b4026402d82be 0xb400c815b0b8e) (w 0x1cc2026c0290036 0x219c147873501a6 0x10f4341812b015e 0x11c03e868d0002)))) (q (q (q (w 0x56c2e38601040e 0x3ac014802d18fe 0x13400d80190a7e 0xd7c1b0895e8137) (w 0xea4631846300ea 0x15cc07a81db02ce 0x1c1c25786730d2a 0x5b40018013002e)) (q (w 0x1a4c348868d0cbe 0x238c0d2804700fa 0x31fc0ad85c7040e 0x13404d8029005a) (w 0xaea001c01b0032 0x137c3b040098012 0xe01580028027 0x8ec268841505d9))) (q (q (w 0xa14000843d0d82 0x2d1410381a10126 0x60c01484e10a1e 0x23c01440018052) (w 0x5c21f8012802f 0x3fc39940138c02 0x1a3421282c101d6 0x56c10381a10752)) (q (w 0x1cdc398801318fe 0x137c3c940138002 0x1cc4009800f02d6 0x601480010e6e) (w 0x1cc4009c43f0971 0x6400d800118be 0x109412440018006 0x31dc067888d01d6)))))) (q (q (q (q (q (w 0xcc22b8465005e 0x1cbc3ff87171176 0x2cec05c80470536 0x28439985c70fc6) (w 0x6c0008c4b013a 0x229433d40038032 0x214c2f2810309da 0x103c2b487e30176)) (q (w 0x67c61f8063175e 0x81c59d80b91176 0x25c04e80a10006 0x6400d80011896) (w 0xc254872e8007 0xe0008c4b0142 0x10414d843d0189 0x2cec05c849f18b6))) (q (q (w 0x238a00bc5c7040e 0x5a2015c15b0176 0x1b7c14f84350646 0x28426e83530d4a) (w 0x49c03181c70056 0x127c21e88bb0252 0x5c1038b3b0172 0x6c00c80010006)) (q (w 0xe0fc882e8003 0x30fc3f18569175d 0x5e14a8207013e 0x21ec0e38511070d) (w 0x138424f81750296 0x10f40d38097002e 0x239414882951176 0x32e459d80b91bda)))) (q (q (q (w 0x5e014826f040e 0x9bc4208425157d 0xa4005872f012a 0x1cd40cc87368057) (w 0xec3c6402d8e7a 0x2d7c016802f8f26 0x6c00080170052 0x56c668402d8032)) (q (w 0x32cc19f821902ae 0x1cca019c26f1082 0xae00b80330056 0xa400584a90161) (w 0x5c016802b005e 0x64000801b0052 0xae21f8730802f 0xb600b80a10e5e))) (q (q (w 0x6c01684b90efd 0x6400088e5002e 0x5e28f81368003 0x6e024813f0905) (w 0x3514023802d91ba 0x171c39780a102b6 0xae00c80010056 0x56c6a287550059)) (q (w 0x13ac20c402d8142 0x332c671842501fa 0x5c400b402f8586 0x6c0d24017811a) (w 0x81c24980410eaa 0x5c009877e8037 0x4e02087550036 0x6a00bc02d0ee5))))) (q (q (q (q (w 0x5c0b8868d0a3e 0x400987550082 0x1da009c0190056 0x2cc3aa80410536) (w 0x6400080131676 0x5e01481830027 0x6e342856b0fc5 0x5600c80150001)) (q (w 0x2c439e801d0e59 0x5c00a80290016 0x22c014401d8026 0xb600984a90057) (w 0x268c06184910f85 0x17a2019c223043a 0x30c04280c70a8a 0x40400d81c50106))) (q (q (w 0x20a01dc0670066 0x19c00d885d017a 0x324017811c8083 0xec0208095012e) (w 0x3f40808b0d0e6a 0x139c16c80670066 0xac39980290036 0x4c00b801d005a)) (q (w 0x6c05d80190002 0x401680170026 0x22000c0150032 0x406a400987fa) (w 0x90c01b8bd88027 0xa5c3ea89b9135a 0x139c0ea80a30172 0x100c421803e802b)))) (q (q (q (w 0x425882fb05b2 0xfe45588818802f 0x43c1d782d9004e 0x293403d40198002) (w 0x135a00dc43f1596 0x143c14b87d5015e 0xfe45a18204803b 0x1cec0008acb004e)) (q (w 0xae39d813d0053 0xb600080a9109d 0x9c17c84c90639 0x42d683fb05b2) (w 0xae0158738805f 0xce000810f1b29 0xb941968a4d04c5 0x16345ed83d312c2))) (q (q (w 0x2ac445a40379086 0x4054810f05b2 0x293a020c02b0077 0x1c82023c00104fe) (w 0x21bc29a80b9119a 0x1a2c20382d9007e 0x1c7a024c001004a 0x21bc29a812103ae)) (q (w 0x138c20382d9007e 0x94024878d0f16 0x104003800115de 0x1cec01580290e62) (w 0x1c9c2718c888053 0x1f8429a879f1302 0x101c16c803f10de 0xec00381210002))))))))) (q (q (q (q (q (q (q (w 0x313c31288aa8083 0x10601280410f36 0x12600080a91141 0xac39d80290081) (w 0xae00080428053 0x10600380190f05 0x143c58784eb09b5 0x10e000810f0052)) (q (w 0x10c00cc0191889 0x10e0008041021e 0x43c02184e10031 0x660c180010082) (w 0x5ec51780a51945 0x1062e3829701e2 0x1b84363855700f1 0x247400283ab0a5a))) (q (q (w 0x365c02280cf0ba2 0x2e420980f115ce 0xef4014872d0002 0x25407787b6800b) (w 0xb6406b83cf0e26 0x14000810f048a 0xac39984a90032 0x212c0c140058e72)) (q (w 0x60a00cc4a903aa 0x1cca015c02901ce 0xa42ef8017802e 0x14fc00c80f10056) (w 0x356200cc0050952 0xeac60d8c090a5a 0xae05c86bd0cb6 0x17443e485ed0d1a)))) (q (q (q (w 0xa405c86d1141e 0x1cdc00a80988087 0x10c0788029000e 0x236200ac0050032) (w 0x2ab44ba40198672 0x51a013c02707f2 0x15bc34482410d76 0x134426684ef082a)) (q (w 0x143c14d829d09b6 0x139c3c08121168a 0xa401387348087 0xa425480430002) (w 0x6c39840278306 0x14fc01485df0c02 0x6e00280270952 0xf441d980a717bd))) (q (q (w 0x3c1a6871d0636 0x21c425988431026 0xb6458680fd0e7a 0xbec01384b10036) (w 0x12a4273853f0bbe 0x3e00080050052 0x139c39a806f0245 0x1401481530952)) (q (w 0x734048401b801e 0x48462c851300d2 0xf42013c4e70172 0xc6c1a68393102e) (w 0xb6442184b310e2 0x9c39a84b10e26 0x177c1de82fb0fb2 0xa40078015000a))))) (q (q (q (q (w 0x4254853f0036 0x9e00088fc8037 0x14c07a802b0ce1 0x75c01387b7019a) (w 0x2e409089551836 0x5c39a402789ce 0xa42ef83bd004e 0x3c00a801b0a7e)) (q (w 0x1639c80050952 0x12007c731005e 0xb6401c40158076 0x155c15f40178002) (w 0x155c4d0401b8156 0x31dc00d85e9093a 0xfc00b80368037 0xa42ef82fb05b2))) (q (q (w 0x3c0038001000a 0x1cd40028407002a 0x8aa002c005004a 0xc0c00082fb1712) (w 0x1e27b87d10b0e 0x406e818b1119 0x33d4301823c801f 0x123c61540158ad6)) (q (w 0x5e287891708c2 0x1aec51080810cb1 0xd42b682ed0786 0x1ac4ab84cd08c2) (w 0x139c2878121122e 0xa6002872e804f 0x12c24e82e91805 0x4642b1803106ea)))) (q (q (q (w 0x33646058a1b0a1a 0x10432689bf04b2 0x1c0e0889302f2 0x123414b884b0572) (w 0x14fc07882af0022 0x40028029021e 0x32443be40078306 0x2f5c098402b8022)) (q (w 0x440158087163a 0x48450d819c8057 0x28f40e5825919b2 0x3c414b884b0572) (w 0x2dc0c1802f8e0a 0x3c40148911140e 0x1401580070a7e 0x14428781dc800f))) (q (q (w 0x196c34c82e90256 0x296c52c8c030d06 0x284466c8c0b1436 0x10bc21689bf04b2) (w 0x772018c00102f2 0x367446a89a10d32 0x1274230822900e6 0x5e405a80310932)) (q (w 0xf9c15c89ad1126 0x3c414b884b1362 0xba018c0290306 0xbe078884b03aa) (w 0x5f41ab898b0a41 0x328c6b1806d031a 0x1e7c6cb84e703aa 0x2dc3828c53005e)))))) (q (q (q (q (q (w 0xa40188911140e 0x1c07880050022 0x62003c0050056 0x286c24c849d08b6) (w 0x1cec2cd872c8033 0x40038029085e 0xf1c2b889a48057 0x28bc46c833d183a)) (q (w 0x223458280191046 0x1cec2e38cfb020a 0x401580290a7e 0x166c003872c8033) (w 0x20aa00cc0010032 0x9141168309012a 0xae00082fb021e 0x1400880190e79))) (q (q (w 0x196c684810a8033 0x1d9c2a085451612 0x2d144ca81250d92 0x4e458289ad1046) (w 0x22342e384ef09da 0x46c3b687691082 0x14008848d0ede 0x994015402f8002)) (q (w 0xbc39d85c719f6 0x1cf400380190052 0x2c22015c0050022 0x49432d85451a12) (w 0x2c1452d89ad132a 0x139c09c84ed13e6 0x21044468737020a 0x1c39d84f30b8e)))) (q (q (q (w 0xac00280290032 0x14008873d0002 0x408781068057 0xbc010800c805f) (w 0x8443af817303be 0x914117858b0426 0xbec21284ff0e5a 0x105a010c001021e)) (q (w 0xc2404a83c705a2 0x1cb47068245045a 0x86000810f0042 0x30aa017c2db0d91) (w 0x285c03d850d06a2 0x125401789a08063 0x1cd403d803106a2 0x1cdc39884e7002e))) (q (q (w 0x140088427085a 0x4d200bc0870bbe 0x14cc1c08065007a 0xefc0ac837106ce) (w 0x1cd42588a1700f6 0x1cc40028011004e 0x1c4c6b58001010e 0x8400b8737120a)) (q (w 0x1c00c80290056 0x1e00280110e7a 0x99400088850455 0x42e3810f1082) (w 0x66184883c802f 0x3c44208271044d 0x417d80188043 0x9e2c684508033))))) (q (q (q (q (w 0x2ccc3d082870f09 0xae00080050ef2 0x1472003c0070e71 0x6541ef87df0402) (w 0xb82017c00105f6 0x47c1cb87311922 0x143b08c3d0ef6 0x1cc2018c00103e6)) (q (w 0x1c0188b3301e6 0x1cf421780168063 0xa417d80a9083a 0x10bc01040178002) (w 0x8601480170e7a 0x187438e828f1635 0xbc4ce858703ea 0x24241ba84571ade))) (q (q (w 0x5c07880290dd6 0x8457e862d0b52 0x61200bc00105f6 0x44c0448235061e) (w 0x161c2c7899d0c3a 0x115c04a802f1ade 0x5c1d188970786 0x842d48b1f0c5a)) (q (w 0x4014842f05f6 0x6200bc1f30e5a 0x5c003401984ca 0xa3200bc7370062) (w 0x84425a83130312 0x8cc1168311079e 0x86000810f05f6 0x20ec08f8acf0e75)))) (q (q (q (w 0x40788acd0152 0xc8402e87128063 0xfcc0df800d05ba 0x1bac484837508ae) (w 0x177c217864f120a 0xabc29f848d0062 0x100408f85ad01e2 0x1840b040318052)) (q (w 0x8448280ad0e36 0x206c427877b09e6 0x1dc4648877d0b52 0xc41578025000a) (w 0x1c054810f002e 0x2f5c39840358002 0x1242c28c6a806f 0x1e2439d864f0746))) (q (q (w 0xabc246800505c2 0xe600080a9021e 0x2540568bb902c1 0x16a440d884f0042) (w 0x2a401a80370072 0x14fc0128005021e 0x5c01880f1055e 0xcc2010c001000e)) (q (w 0x16a431286c51bfa 0x1dec56a801a806b 0x15438d8395006a 0xa3c14a82910096) (w 0x248441c814d05ca 0x1dc43be80b91b7e 0x4840ea8031000a 0x6e078883b09c6))))))) (q (q (q (q (q (q (w 0xd602c805d0019 0x6c02b840b0e61 0x1c00b80310042 0x6e00380250e6a) (w 0x2b3402b8bb70e61 0x7ea010c0010152 0xc600080070036 0x9401880210e69)) (q (w 0x5e00380170052 0x4566816f0e59 0x1cd434587308043 0x40fd80250042) (w 0x1e00d8007002e 0xbea00bc00102dd 0x4089401b8002 0xa600081148043))) (q (q (w 0xd8a018c0010601 0x41c040378002 0xee000824e8073 0x108a01ec0010d3d) (w 0x400f403f8002 0x10600080a8803f 0x912021c001021d 0x402740458002)) (q (w 0x15c4106810c8003 0x213410c841502f6 0x171c0908ca5052e 0x2d84558404989ca) (w 0x65c0b9404b806e 0xcc421988050026 0xd744468ca91a42 0x5ec59084eb09f2)))) (q (q (q (w 0xa5c4ca850d0076 0x171c01f84b10036 0xf0a009c5b30ca2 0x1c399403b9b12) (w 0x6600c85e6807f 0xcc29b801f1ad1 0x10c1cc873b0c7e 0x8dc007401f807e)) (q (w 0xa5c00380050e5e 0x7c02183d9001f 0x51407080c0803f 0x16c43198dc915b6) (w 0x7c0bf87a308ea 0x7e021803f0dee 0x240c22b83fd1115 0x5ca019c121052e))) (q (q (w 0xdbc56c80310362 0x1e84018c63f008e 0xabc37b82530066 0x6ac01887988067) (w 0xabc37b82530066 0x11e01881628067 0xcc023802b0f45 0xabc37b825307b2)) (q (w 0x4c02487348057 0x7c01580050e5e 0xfc37b8739007e 0x9a00fc17f0027) (w 0xb7c017802109f6 0x7c3d186330b62 0x4e01f86f70026 0x7e01f80050b79))))) (q (q (q (q (w 0x10413040218026 0x9e01f80210e72 0x1cc2010c0210e71 0x9439a82970986) (w 0x8601380130042 0x6c6d180050b4d 0x4e01f80130042 0xc02f81b702b9)) (q (w 0xe64396804503f2 0xfc00980430356 0x90c51689f88007 0x5609080150c1a) (w 0x137c3b682530061 0x35d425540218dee 0xe64325803d084a 0x5414e872d07fa))) (q (q (w 0x6ac0d783fd09ca 0x5426f816a802b 0x4c01f80070042 0x1daa001c00307b2) (w 0x1bdc001801309be 0x7cc2d34003807e 0x4c001872d000a 0x941794003807e)) (q (w 0xc39b40138ece 0x16b41ff802c8007 0x15b401d85c2802b 0x26442668add06b2) (w 0x4273850f122e 0x72000c12100d6 0x761fe873509c2 0x7439682390e75)))) (q (q (q (w 0x1c200ec003007e 0x5842ac805b017e 0x6421287f101f6 0xfc396804501ae) (w 0x10c00e800f0b8e 0x5439c400f87b2 0x14fc004800f007e 0x3e01f86010006)) (q (w 0x3c001847b0e69 0xb945148240802b 0x11dc26684d10ade 0x143c271812107fe) (w 0x1cec11c876b0ece 0x3c001801d002a 0x18040044015807e 0x54001853f007e))) (q (q (w 0x14fc0048734802b 0x2c8c01f86010006 0x6600180150b8e 0x255c1fe80df18ad) (w 0x1dd44b8849b0242 0x139c000401d87b2 0x1c002801d0e6a 0x3c27383d90a7e)) (q (w 0x18040048003007e 0x6001853f007e 0x763b38af90f2d 0x1fa2010c0010e71) (w 0x64c1cd803500fe 0x12dc0e087230b1a 0xa416e80230072 0x11dc3f881bf001a)))))) (q (q (q (q (w 0x842d683ff15f2 0x3c29f850f09c6 0xfc00180150bbe 0x34004801c801b) (w 0xfc30080030a7e 0x7c000c0010032 0xdc31d8b608013 0xb42e085811562)) (q (w 0x6c3bc84090082 0x12a006c043000a 0x6c020802d0b02 0x42d3400f8086) (w 0x3a00ac03f000a 0x15c2ef80150812 0xc29f8009001a 0x542006c001007e))) (q (q (w 0x5c2e0400f8512 0x2c8c3b080178c92 0x143c271800f0b8e 0x1de422184090242) (w 0x55400a400f800a 0x3c02b85c71646 0x24001803f001a 0x138c51340098002)) (q (w 0x1d8c00981210a1e 0x3400a8409002e 0xc0028001007e 0x2c43bc40018012) (w 0x1ce400081828007 0x4400587928013 0x2c2d3878e8017 0xc003800907b2)))) (q (w 0x1cf2001c0050002 0xc01f84a70002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h44 h58 h59 h64 h76 h78 h79 h91 h100 h114 h116 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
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
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596744 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1231,(R u100 Z2257 100),Z3211⟩,⟨(R u1 Z408 1),Z1537,(R u79 Z2421 79),Z3500⟩,⟨Z897,Z1811,Z2795,Z3821⟩,⟨(R u21 Z1085 21),(R Z2033 u36 36),(R u121 Z2936 121),Z4126⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3262⟩,⟨(R u12 Z475 12),(R u79 Z1582 79),Z2482,Z3604⟩,⟨(R u27 Z945 27),(R (R u100 Z1870 100) u116 116),(R Z2832 u53 53),Z3911⟩,⟨(R u21 Z1141 21),Z2064,(R u121 Z2979 121),Z4165⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2358,Z3305⟩,⟨(R u79 Z556 79),Z1638,Z2598,Z3649⟩,⟨Z993,(R Z1931 u166 166),Z2860,Z4019⟩,⟨Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3103 u116 116),Z1182⟩⟩,⟨⟨(R u100 Z186 100),(R u85 Z1490 85),Z2390,Z3325⟩,⟨(R u79 Z756 79),Z1756,Z2652,Z3752⟩,⟨(R Z1039 u116 116),(R u37 Z1974 37),Z2909,Z4068⟩,⟨Z1214,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3178,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1242 57),(R u100 Z2266 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z434 65),(R Z1547 u78 78),(R u79 Z2427 79),Z3517⟩,⟨Z921,(R u100 Z1848 100),Z2799,Z3854⟩,⟨(R u85 Z1106 85),(R u100 Z2043 100),(R u121 Z2940 121),Z4132⟩⟩,⟨⟨(R u65 Z70 65),Z1328,Z2332,Z3293⟩,⟨Z505,(R u79 Z1589 79),Z2486,Z3610⟩,⟨(R u27 Z956 27),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2840,(R (R Z3943 u14 14) u78 78)⟩,⟨(R Z1154 u151 151),(R u57 Z2076 57),(R u121 Z3026 121),(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z130 65),Z1435,Z2369,Z3309⟩,⟨(R u12 Z576 12),Z1655,Z2613,Z3665⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1936 101),(R (R Z2881 u64 64) u184 184),Z4027⟩,⟨Z1191,Z2148,(R u57 Z3111 57),Z1191⟩⟩,⟨⟨(R u79 Z334 79),Z1504,(R Z2406 u15 15),Z3359⟩,⟨(R u79 Z775 79),Z1783,(R (R Z2670 u36 36) u50 50),Z3756⟩,⟨(R u21 Z1046 21),(R u101 Z1995 101),(R u57 Z2924 57),Z4075⟩,⟨Z1218,Z2213,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1268 121),(R u37 Z2284 37),Z3239⟩,⟨(R u65 Z449 65),(R u27 Z1554 27),Z2439,Z3524⟩,⟨(R u114 Z925 114),(R u100 Z1857 100),Z2812,Z3872⟩,⟨(R u85 Z1111 85),(R u100 Z2048 100),(R u121 Z2944 121),Z4139⟩⟩,⟨⟨(R u1 Z92 1),Z1337,Z2343,Z3297⟩,⟨(R u27 (R u12 Z515 12) 27),Z1609,(R u121 (R u114 Z2516 114) 121),Z3632⟩,⟨Z972,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2850,(R (R Z3951 u14 14) u78 78)⟩,⟨(R u85 Z1159 85),(R u121 Z2096 121),(R u121 Z3037 121),(R u85 Z1159 85)⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z1444 u76 76) u91 91),(R Z2379 u78 78),Z3315⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1712,(R (R Z2619 u59 59) u179 179),Z3690⟩,⟨Z1017,Z1958,Z2888,Z4035⟩,⟨Z1197,Z2166,(R Z3129 u53 53),Z1197⟩⟩,⟨⟨(R Z349 u69 69),Z1515,(R u79 Z2412 79),Z3471⟩,⟨(R u12 Z796 12),(R u100 Z1796 100),(R (R Z2775 u50 50) u53 53),Z3793⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),(R u57 Z2928 57),Z4114⟩,⟨Z1222,Z2220,Z3200,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1288,(R u101 Z2307 101),Z3258⟩,⟨(R u12 Z463 12),Z1562,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3550⟩,⟨Z936,(R u100 Z1866 100),Z2823,Z3903⟩,⟨(R u21 Z1130 21),(R u100 Z2054 100),(R u121 Z2975 121),Z4152⟩⟩,⟨⟨(R u65 Z115 65),(R u27 Z1353 27),(R Z2353 u14 14),Z3301⟩,⟨(R u27 (R u12 Z522 12) 27),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R u114 Z2591 114) u116 116),Z3641⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1908 37),(R Z2855 u117 117),(R (R Z3958 u14 14) u78 78)⟩,⟨(R u85 Z1169 85),(R u121 Z2109 121),(R Z3099 u116 116),(R u85 Z1169 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1456 21),Z2383,Z3319⟩,⟨(R u79 Z660 79),(R u114 (R u100 Z1752 100) 114),(R Z2642 u116 116),Z3742⟩,⟨Z1029,(R u37 Z1969 37),Z2901,Z4046⟩,⟨Z1202,Z2170,(R u121 Z3143 121),Z1202⟩⟩,⟨⟨Z402,(R Z1525 u14 14),Z2416,Z3493⟩,⟨(R u79 Z812 79),(R u100 Z1800 100),(R u114 Z2791 114),Z3810⟩,⟨(R u21 Z1078 21),Z2020,(R u121 Z2932 121),Z4121⟩,⟨Z1226,(R u100 Z2251 100),Z3207,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1232,(R u100 Z2260 100),Z3226⟩,⟨(R u1 Z414 1),Z1539,(R u79 Z2424 79),Z3501⟩,⟨(R (R Z906 u17 17) u50 50),(R Z1817 u97 97),(R u114 Z2796 114),Z3823⟩,⟨(R u85 Z1103 85),(R Z2034 u36 36),(R u121 Z2937 121),Z4129⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2325,Z3263⟩,⟨Z479,Z1583,Z2483,Z3606⟩,⟨Z946,(R u37 Z1873 37),Z2837,Z3914⟩,⟨(R u21 Z1142 21),(R u57 Z2067 57),(R u121 (R u114 Z2980 114) 121),Z4166⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2361,Z3306⟩,⟨(R u12 Z566 12),Z1644,Z2604,Z3651⟩,⟨Z996,(R u101 Z1932 101),Z2862,Z4023⟩,⟨Z1187,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3104 u116 116),Z1187⟩⟩,⟨⟨Z292,Z1496,Z2394,Z3327⟩,⟨(R u79 Z772 79),(R u114 Z1758 114),Z2654,Z3753⟩,⟨(R Z1040 u116 116),(R u101 Z1985 101),(R Z2910 u116 116),Z4069⟩,⟨Z1215,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1245 57),Z2276,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z437 65),(R Z1549 u78 78),(R u79 Z2428 79),Z3519⟩,⟨(R u114 Z922 114),(R u100 Z1849 100),(R Z2803 u117 117),Z3866⟩,⟨(R u85 Z1107 85),(R u100 Z2044 100),(R u121 Z2941 121),Z4134⟩⟩,⟨⟨(R u65 Z71 65),Z1331,Z2335,Z3294⟩,⟨(R (R Z506 u76 76) u78 78),(R u79 Z1595 79),Z2487,Z3611⟩,⟨(R Z959 u17 17),(R u101 Z1889 101),Z2841,(R (R Z3944 u14 14) u78 78)⟩,⟨(R u85 Z1156 85),(R u57 Z2080 57),(R u121 Z3027 121),(R u85 Z1156 85)⟩⟩,⟨⟨Z141,Z1438,Z2372,Z3310⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1656,(R (R Z2615 u59 59) u179 179),Z3666⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1937 101),(R (R Z2884 u64 64) u184 184),Z4030⟩,⟨Z1193,Z2161,(R u57 Z3112 57),Z1193⟩⟩,⟨⟨(R u79 Z335 79),Z1507,(R Z2408 u15 15),Z3417⟩,⟨Z777,Z1785,Z2753,Z3757⟩,⟨(R u21 Z1050 21),(R u101 Z1996 101),(R u57 Z2925 57),Z4076⟩,⟨Z1219,Z2217,Z3193,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1271 121),(R u37 Z2287 37),Z3242⟩,⟨(R u65 Z450 65),Z1557,Z2444,Z3525⟩,⟨(R u114 Z927 114),(R u100 Z1859 100),Z2813,(R (R Z3896 u14 14) u78 78)⟩,⟨(R u85 Z1112 85),(R u100 Z2049 100),(R u121 Z2945 121),Z4140⟩⟩,⟨⟨(R u1 Z102 1),Z1338,Z2346,Z3298⟩,⟨(R u12 Z516 12),Z1614,(R (R u114 Z2588 114) u116 116),Z3633⟩,⟨Z981,Z1905,Z2851,(R (R Z3952 u14 14) u78 78)⟩,⟨(R u85 Z1166 85),(R u121 Z2100 121),(R u121 Z3039 121),(R u85 Z1166 85)⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1445 u76 76) u91 91),(R Z2380 u78 78),Z3316⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z1735 u33 33) u36 36) u50 50),Z2636,Z3694⟩,⟨Z1020,(R u37 Z1959 37),Z2893,Z4039⟩,⟨Z1199,Z2167,(R u121 Z3132 121),Z1199⟩⟩,⟨⟨Z372,Z1518,Z2413,Z3473⟩,⟨Z797,(R u100 Z1797 100),(R (R Z2776 u50 50) u53 53),Z3794⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2009,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4115⟩,⟨Z1223,Z2221,Z3204,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1305,(R u101 Z2310 101),Z3259⟩,⟨Z469,(R u27 Z1566 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3598⟩,⟨(R u27 Z941 27),(R (R u100 Z1867 100) u116 116),Z2824,Z3907⟩,⟨(R u21 Z1131 21),(R u100 Z2055 100),(R u121 Z2976 121),Z4153⟩⟩,⟨⟨(R u65 Z116 65),(R u27 Z1358 27),(R Z2354 u14 14),Z3302⟩,⟨(R u27 Z528 27),(R (R Z1630 u64 64) u160 160),(R u114 Z2592 114),Z3644⟩,⟨Z989,(R u37 Z1910 37),(R Z2856 u117 117),(R (R Z3959 u14 14) u78 78)⟩,⟨(R u85 Z1170 85),(R Z2112 u97 97),(R Z3100 u116 116),(R u85 Z1170 85)⟩⟩,⟨⟨(R u100 Z177 100),(R Z1470 u157 157),Z2385,Z3321⟩,⟨(R (R Z669 u69 69) u78 78),(R u100 Z1753 100),(R Z2643 u116 116),Z3746⟩,⟨Z1032,(R u37 Z1970 37),(R Z2906 u116 116),Z4047⟩,⟨Z1204,Z2181,(R u121 Z3144 121),Z1204⟩⟩,⟨⟨Z403,Z1527,(R u79 Z2417 79),Z3495⟩,⟨(R u79 Z813 79),(R u100 Z1801 100),(R u114 Z2792 114),Z3816⟩,⟨(R u21 Z1080 21),Z2025,(R u121 Z2933 121),Z4122⟩,⟨Z1227,Z2252,Z3208,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1235,Z2261,Z3227⟩,⟨(R u1 Z421 1),Z1541,Z2425,Z3505⟩,⟨(R (R Z908 u17 17) u50 50),(R u100 Z1845 100),(R u114 Z2797 114),Z3824⟩,⟨(R u85 Z1104 85),(R Z2036 u36 36),(R u121 Z2938 121),Z4130⟩⟩,⟨⟨(R u65 Z65 65),Z1322,Z2329,Z3291⟩,⟨(R Z484 u14 14),(R u79 Z1587 79),Z2484,Z3608⟩,⟨(R u27 Z953 27),(R u37 Z1875 37),Z2838,Z3916⟩,⟨(R u21 Z1143 21),(R u57 Z2070 57),(R u121 (R u114 Z2981 114) 121),Z4167⟩⟩,⟨⟨(R u65 Z128 65),Z1431,Z2366,Z3307⟩,⟨(R u12 Z567 12),Z1649,Z2607,Z3661⟩,⟨Z999,(R u101 Z1933 101),Z2863,Z4024⟩,⟨Z1189,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3105,Z1189⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1500,Z2399,Z3328⟩,⟨(R u79 Z773 79),Z1765,Z2656,Z3754⟩,⟨(R Z1041 u116 116),(R u101 Z1986 101),(R Z2911 u116 116),Z4070⟩,⟨Z1216,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1216⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 (R u27 Z1248 27) 57),(R u37 Z2278 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z441 65),(R Z1550 u78 78),Z2435,Z3521⟩,⟨Z923,(R u100 Z1851 100),Z2806,Z3868⟩,⟨(R u85 Z1109 85),Z2045,(R u121 Z2942 121),Z4137⟩⟩,⟨⟨(R u1 Z90 1),Z1335,Z2340,Z3295⟩,⟨(R (R Z507 u76 76) u78 78),(R u79 Z1599 79),Z2488,Z3612⟩,⟨Z968,(R u101 Z1891 101),Z2842,(R (R Z3946 u14 14) u78 78)⟩,⟨(R u85 Z1157 85),(R Z2086 u33 33),(R u121 Z3028 121),(R u85 Z1157 85)⟩⟩,⟨⟨(R u12 Z146 12),(R (R Z1441 u76 76) u91 91),(R Z2377 u78 78),Z3313⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1657,(R (R Z2616 u59 59) u179 179),Z3668⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1939 101),(R (R Z2885 u64 64) u184 184),Z4032⟩,⟨Z1195,Z2164,(R u57 Z3117 57),Z1195⟩⟩,⟨⟨(R u79 Z344 79),Z1511,Z2409,Z3441⟩,⟨(R u12 Z794 12),(R (R Z1787 u33 33) u36 36),Z2767,Z3769⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1997 101),(R u57 Z2926 57),Z4077⟩,⟨Z1220,Z2218,Z3198,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1280 121),(R u37 Z2290 37),Z3245⟩,⟨Z459,(R u27 Z1558 27),Z2450,Z3545⟩,⟨(R u114 Z929 114),(R u100 Z1862 100),Z2814,Z3900⟩,⟨Z1128,(R u100 Z2050 100),(R u121 Z2973 121),Z4150⟩⟩,⟨⟨(R u1 Z103 1),Z1339,(R Z2351 u14 14),Z3299⟩,⟨(R u27 (R u12 Z520 12) 27),Z1620,(R (R u114 Z2589 114) u116 116),Z3635⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1906 37),Z2852,(R (R Z3954 u14 14) u78 78)⟩,⟨(R u85 Z1167 85),(R u121 Z2102 121),Z3052,(R u85 Z1167 85)⟩⟩,⟨⟨(R u12 Z158 12),(R u21 Z1449 21),(R Z2381 u78 78),Z3317⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z1749 100),Z2639,Z3701⟩,⟨Z1023,(R u37 Z1960 37),Z2899,Z4041⟩,⟨Z1200,Z2168,(R u121 Z3137 121),Z1200⟩⟩,⟨⟨(R Z376 u136 136),(R Z1521 u14 14),Z2414,Z3488⟩,⟨(R (R Z801 u14 14) u15 15),(R u100 Z1798 100),(R (R Z2778 u50 50) u53 53),Z3795⟩,⟨Z1076,Z2011,(R u121 Z2930 121),Z4117⟩,⟨Z1224,Z2222,Z3205,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3260⟩,⟨(R u12 Z473 12),(R u27 Z1571 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3601⟩,⟨Z943,(R (R u100 Z1868 100) u116 116),(R Z2829 u53 53),Z3908⟩,⟨(R u21 Z1133 21),(R u100 Z2056 100),(R u121 (R u114 Z2977 114) 121),Z4163⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2355 u14 14),Z3303⟩,⟨(R u27 Z532 27),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R u114 Z2593 114) u116 116),Z3645⟩,⟨Z990,(R u37 Z1911 37),(R Z2858 u117 117),(R (R Z3960 u14 14) u78 78)⟩,⟨(R u85 Z1171 85),Z2117,Z3101,(R u85 Z1171 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1475 85),Z2387,Z3322⟩,⟨(R u79 Z751 79),(R u114 (R u100 Z1754 100) 114),(R Z2644 u116 116),Z3747⟩,⟨(R Z1037 u116 116),(R u37 Z1972 37),(R Z2907 u116 116),Z4048⟩,⟨Z1205,Z2188,(R u121 Z3150 121),Z1205⟩⟩,⟨⟨Z404,Z1530,(R u79 Z2418 79),Z3496⟩,⟨Z883,Z1808,Z2793,Z3817⟩,⟨(R u21 Z1081 21),Z2026,(R u121 Z2934 121),Z4123⟩,⟨Z1228,(R u100 Z2254 100),Z3209,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 (R u27 Z1239 27) 57),(R u100 Z2263 100),Z3231⟩,⟨(R Z429 u137 137),Z1544,(R u79 Z2426 79),Z3506⟩,⟨Z920,(R u100 Z1846 100),(R u114 Z2798 114),Z3825⟩,⟨(R u85 Z1105 85),(R u100 Z2042 100),(R u121 Z2939 121),Z4131⟩⟩,⟨⟨(R u65 Z69 65),Z1325,Z2330,Z3292⟩,⟨Z495,Z1588,Z2485,Z3609⟩,⟨(R u27 Z954 27),(R u37 Z1879 37),Z2839,Z3917⟩,⟨(R u21 Z1144 21),(R u57 Z2074 57),(R u121 Z2982 121),(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1433,Z2367,Z3308⟩,⟨(R u12 Z570 12),Z1654,Z2610,Z3663⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1934 101),(R (R Z2880 u64 64) u184 184),Z4025⟩,⟨Z1190,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3106 57),Z1190⟩⟩,⟨⟨(R u79 Z331 79),Z1501,(R Z2404 u15 15),Z3351⟩,⟨(R u79 Z774 79),Z1782,Z2665,Z3755⟩,⟨(R u21 Z1044 21),(R u101 Z1987 101),(R u57 Z2923 57),Z4072⟩,⟨Z1217,Z2201,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1217⟩⟩⟩,⟨⟨⟨Z35,(R u57 (R u27 Z1251 27) 57),(R u37 Z2281 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z443 65),Z1553,Z2437,Z3522⟩,⟨(R u114 Z924 114),(R u100 Z1855 100),Z2811,Z3871⟩,⟨(R u85 Z1110 85),Z2047,(R u121 Z2943 121),Z4138⟩⟩,⟨⟨(R u1 Z91 1),Z1336,Z2341,Z3296⟩,⟨Z512,Z1606,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3613⟩,⟨Z969,(R u101 Z1895 101),Z2849,(R (R Z3950 u14 14) u78 78)⟩,⟨(R u85 Z1158 85),(R u121 Z2093 121),(R u121 Z3036 121),(R u85 Z1158 85)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1443 u76 76) u91 91),(R Z2378 u78 78),Z3314⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1658,(R (R Z2618 u59 59) u179 179),Z3670⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1941 101),Z2887,Z4033⟩,⟨Z1196,Z2165,(R u57 Z3118 57),Z1196⟩⟩,⟨⟨(R u79 Z346 79),Z1513,Z2411,Z3445⟩,⟨(R u12 Z795 12),(R (R Z1788 u33 33) u36 36),Z2768,Z3774⟩,⟨(R u85 Z1060 85),(R u101 Z1998 101),(R u57 Z2927 57),Z4078⟩,⟨Z1221,Z2219,Z3199,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1282 u81 81) u91 91),(R u101 Z2304 101),Z3246⟩,⟨(R u12 Z462 12),(R u27 Z1560 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3546⟩,⟨(R Z930 u81 81),(R (R u100 Z1865 100) u116 116),Z2815,Z3901⟩,⟨Z1129,Z2051,(R u121 (R u114 Z2974 114) 121),Z4151⟩⟩,⟨⟨(R u1 Z104 1),Z1340,(R Z2352 u14 14),Z3300⟩,⟨(R u12 Z521 12),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R u114 Z2590 114) u116 116),Z3639⟩,⟨(R (R Z986 u81 81) u91 91),(R u37 Z1907 37),(R Z2853 u117 117),(R (R Z3957 u14 14) u78 78)⟩,⟨(R u85 Z1168 85),(R u121 Z2106 121),Z3097,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1452 21),Z2382,Z3318⟩,⟨(R u79 Z657 79),(R u114 (R u100 Z1750 100) 114),(R Z2641 u116 116),Z3703⟩,⟨Z1027,(R u37 Z1961 37),Z2900,Z4043⟩,⟨Z1201,Z2169,(R u121 Z3138 121),Z1201⟩⟩,⟨⟨Z401,(R Z1524 u14 14),(R u79 Z2415 79),Z3491⟩,⟨(R u79 Z811 79),(R u100 Z1799 100),(R u114 Z2790 114),Z3800⟩,⟨(R u21 Z1077 21),Z2019,(R u121 Z2931 121),Z4120⟩,⟨Z1225,Z2250,Z3206,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3261⟩,⟨(R u12 Z474 12),(R Z1577 u15 15),Z2477,Z3602⟩,⟨(R u27 Z944 27),(R (R u100 Z1869 100) u116 116),(R Z2830 u53 53),Z3909⟩,⟨(R u21 Z1140 21),Z2061,(R u121 Z2978 121),Z4164⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2356,Z3304⟩,⟨(R u79 Z551 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2594,Z3647⟩,⟨Z992,(R u37 Z1913 37),Z2859,Z4017⟩,⟨Z1180,Z2135,(R Z3102 u116 116),Z1180⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1481 85),Z2388,Z3323⟩,⟨(R u79 Z755 79),(R u114 Z1755 114),(R Z2645 u116 116),Z3749⟩,⟨(R Z1038 u116 116),(R u37 Z1973 37),(R Z2908 u116 116),Z4049⟩,⟨Z1213,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3158,Z1213⟩⟩,⟨⟨Z405,Z1533,Z2420,Z3498⟩,⟨Z894,Z1810,Z2794,Z3820⟩,⟨(R u21 Z1083 21),Z2031,(R u121 Z2935 121),Z4124⟩,⟨Z1230,Z2255,Z3210,Z1230⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
