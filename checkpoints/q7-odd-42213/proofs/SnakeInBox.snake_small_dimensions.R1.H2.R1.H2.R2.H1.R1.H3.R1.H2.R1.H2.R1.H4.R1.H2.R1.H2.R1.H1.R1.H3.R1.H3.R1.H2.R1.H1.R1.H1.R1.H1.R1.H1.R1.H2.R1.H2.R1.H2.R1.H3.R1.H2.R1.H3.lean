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
private def s2596744 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 876579) (lf 57349) (lf 57349)) (lf 483363) (lf 7315529805) (lf 62129856897071)) (node (node (lf 11342520453) (lf 16107724912) (lf 11342520453) (lf 11342520453)) (lf 132503030849681) (lf 14295916691) (lf 2007221)) (node (lf 5838659603) (lf 1548349) (lf 53332555817045) (lf 16980517089)) (node (lf 1368227) (lf 811075) (lf 15101305049) (lf 3244363))) (node (node (node (lf 1409359877) (lf 116559507521576) (lf 1409359877) (lf 1409359877)) (lf 7315234829) (lf 1695823) (lf 8855513644349823500462)) (node (node (lf 26940249612297) (lf 123159664394326) (lf 26940249612297) (lf 26940249612297)) (lf 483379) (lf 9003002018649834406084) (lf 8389615675)) (node (lf 1476558856) (lf 8389107757) (lf 139103322218715) (lf 3227907)) (node (lf 12148056197) (lf 1630279) (lf 57731273252903) (lf 3309923))) (node (node (node (lf 7231862348606289805445) (lf 126455917625396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468967) (lf 8781650092566125265038) (lf 132507057660081)) (node (node (lf 10403094675) (lf 15772467302) (lf 10403094675) (lf 10403094675)) (lf 101716973625493) (lf 119311441649815) (lf 16980599005)) (node (lf 414348759649124364) (lf 69823350956079) (lf 69825498701903) (lf 3162407)) (node (lf 783718705347707014) (lf 14564253893) (lf 1108012517094375590) (lf 98965710602256))) (node (node (node (lf 13355901063) (lf 136352327729216) (lf 13355901063) (lf 13355901063)) (lf 35737416605737) (lf 16174948557) (lf 2023635)) (node (node (lf 434197) (lf 138555109113976) (lf 434197) (lf 434197)) (lf 136901614280873) (lf 16711885013) (lf 17114718431)) (node (lf 6510092321) (lf 35738289045536) (lf 17114587355) (lf 3244351)) (node (lf 101716705222823) (lf 876623) (lf 1941613) (lf 12080021539)))) (node (node (node (node (lf 1106053) (lf 16107044899) (lf 1106053) (lf 1106053)) (lf 1925293) (lf 7315628109) (lf 69826438291503)) (node (node (lf 94567664820356) (lf 16913031292) (lf 94567664820356) (lf 94567664820356)) (lf 106114751766673) (lf 8043744303020015894674) (lf 16712130775)) (node (lf 5838659603) (lf 4094124085) (lf 8389369947) (lf 16712081601)) (node (lf 29140078370853) (lf 1859779) (lf 1859683) (lf 3178833))) (node (node (node (lf 2483200005) (lf 11275165736) (lf 2483200005) (lf 2483200005)) (lf 12684992677) (lf 6375989319) (lf 62129856946257)) (node (node (lf 2951695242168969035784) (lf 131955757547606) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12550824083) (lf 9003002017000365523092) (lf 17114833147)) (node (lf 1270064576834265106) (lf 139100906021045) (lf 139103322218701) (lf 3350935)) (node (lf 56628003282983) (lf 12027736546106338197510) (lf 495453140528414790) (lf 3211631))) (node (node (node (lf 4764803079) (lf 136351522422836) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 62127843434513) (lf 1007667)) (node (node (lf 12013723795) (lf 139653412798566) (lf 12013723795) (lf 12013723795)) (lf 9002857885867424759956) (lf 8191327264458147414166) (lf 9335178535360133824700)) (node (lf 10805764239) (lf 12953575611) (lf 12913288357932669026390) (lf 3162411)) (node (lf 22542605918217) (lf 14564237449) (lf 62129454243881) (lf 116557896908816))) (node (node (node (lf 1140924423) (lf 14228676692) (lf 1140924423) (lf 1140924423)) (lf 62125695672337) (lf 15101206673) (lf 1859795)) (node (lf 5704687637) (lf 136352328261800) (lf 6376087635) (lf 17114833137)) (node (lf 53330676293649) (lf 12953575601) (lf 17114587343) (lf 3350935)) (node (lf 828759099802173604) (lf 1679555) (lf 13429734148749316948012) (lf 548899)))) (node (node (node (node (lf 1204359) (lf 16912449571) (lf 1204359) (lf 1204359)) (lf 1053944579064430754) (lf 15906513101) (lf 132507192058063)) (node (node (lf 11745239183) (lf 123159530176596) (lf 11745239183) (lf 11745239183)) (lf 132504104607889) (lf 50583239802900) (lf 2039929)) (node (lf 117657878806662) (lf 4362575925) (lf 68725987057741) (lf 1144052860462170304)) (node (lf 10773132750418740527108) (lf 1679557) (lf 134156258132164) (lf 3342673))) (node (node (node (lf 10000343173) (lf 138549740404776) (lf 10000343173) (lf 10000343173)) (lf 15906349229) (lf 14027448519) (lf 508967238281003088)) (node (node (lf 7674638256168252850312) (lf 126458870415456) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32988906012708) (lf 52232641372183) (lf 17114816699)) (node (lf 119859250946194) (lf 139100905971885) (lf 1135030266232520908) (lf 3293453)) (node (lf 3154436103) (lf 15503909063) (lf 495452590436827174) (lf 3342703))) (node (node (node (lf 4765048839) (lf 13087801408) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 62128917192721) (lf 67076786634802)) (node (node (lf 1220629) (lf 16644923512) (lf 1220629) (lf 1220629)) (lf 4228276263) (lf 9076798001593970114710) (lf 69827243532351)) (node (lf 999903581619536014) (lf 17114325167) (lf 15101321435) (lf 3309867)) (node (lf 57727649128457) (lf 114362498449544) (lf 893035) (lf 9664552976))) (node (node (node (lf 2751537157) (lf 15033983072) (lf 2751537157) (lf 2751537157)) (lf 62126769446929) (lf 5839167571) (lf 16980582645)) (node (lf 117110136283283) (lf 4094124059) (lf 14967087323) (lf 17114800353)) (node (lf 123708011454609) (lf 12953526449) (lf 53332690051105) (lf 3293509)) (node (lf 828759099802157192) (lf 1794255) (lf 16175177901) (lf 14227767331)))) (node (node (node (node (lf 1597587) (lf 98967321215016) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 15906611405) (lf 140203773452463)) (node (node (lf 13892706439) (lf 131955623329876) (lf 13892706439) (lf 13892706439)) (lf 1466419) (lf 121510330785989) (lf 1121531563521802424)) (node (lf 2214764553) (lf 8389140541) (lf 6241820749) (lf 1135043461647171776)) (node (lf 99517145063557) (lf 14295867589) (lf 1099008066618687652) (lf 3244383))) (node (node (node (lf 11074117765) (lf 13087703092) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 16040714439) (lf 16175194349)) (node (node (lf 5570207763) (lf 136354475212896) (lf 5570207763) (lf 5570207763)) (lf 101716973740197) (lf 51682885550102) (lf 68727664902236)) (node (lf 6241624097) (lf 4362592315) (lf 53332690034775) (lf 3178789)) (node (lf 96218610196615) (lf 127007486173319) (lf 135805189808295) (lf 3342715))) (node (node (node (lf 13355786375) (lf 126456722931776) (lf 13355786375) (lf 13355786375)) (lf 35737416622121) (lf 16174948559) (lf 2007251)) (node (node (lf 3556941843) (lf 17047576702) (lf 3556941843) (lf 3556941843)) (lf 3355754518) (lf 15101272279) (lf 69827176415294)) (node (lf 532513) (lf 35738356260897) (lf 15101321423) (lf 3326257)) (node (lf 468400752277372936) (lf 647245) (lf 1941739) (lf 138548129792016))) (node (node (node (lf 9731907719) (lf 1925187) (lf 9731907719) (lf 9731907719)) (lf 106114751783081) (lf 5839151123) (lf 2072821)) (node (lf 116560313360530) (lf 12819325083) (lf 16846151899) (lf 17114603713)) (node (lf 319523) (lf 1597507) (lf 53332622934048) (lf 3293511)) (node (lf 876589) (lf 1053962173398220994) (lf 9298240007368015970476) (lf 15033172003))))) (node (node (node (node (node (lf 286727) (lf 1925155) (lf 286727) (lf 286727)) (lf 10994736881380318609442) (lf 5436448781) (lf 69826572574799)) (node (node (lf 11342585993) (lf 16643981379) (lf 11342585993) (lf 11342585993)) (lf 106114751766697) (lf 14698602707) (lf 16443416757)) (node (lf 188423) (lf 35738222026805) (lf 68725987057755) (lf 16980517057)) (node (lf 1466531) (lf 1614019) (lf 15101305041) (lf 3260747))) (node (node (node (lf 2483101701) (lf 117659019165736) (lf 2483101701) (lf 2483101701)) (lf 11879686309) (lf 5436465223) (lf 9372026984762365821102)) (node (node (lf 44533509529617) (lf 126458199326806) (lf 44533509529617) (lf 44533509529617)) (lf 417811) (lf 8117540287063797563540) (lf 8523833435)) (node (lf 2147663880) (lf 95509714830349899919687724) (lf 139103053766869) (lf 3252619)) (node (lf 6641602578041397330052) (lf 56630687948871) (lf 61029808365639) (lf 3178861))) (node (node (node (lf 1105927) (lf 12080472116) (lf 1105927) (lf 1105927)) (lf 4228243471) (lf 1712209) (lf 1085498367919390896)) (node (node (lf 12013707411) (lf 131956831289446) (lf 12013707411) (lf 12013707411)) (lf 103915996881045) (lf 122609976631495) (lf 16980484317)) (node (lf 414364153214615572) (lf 8523341883) (lf 69825364451415) (lf 3211559)) (node (lf 1035923583015338118) (lf 13356277897) (lf 1108016365720617126) (lf 105562780467216))) (node (node (node (lf 13356032135) (lf 138551351017536) (lf 13356032135) (lf 13356032135)) (lf 62125695672361) (lf 14027432081) (lf 2023603)) (node (node (lf 696341) (lf 139654620758136) (lf 696341) (lf 696341)) (lf 136902151184553) (lf 16711950553) (lf 17114718399)) (node (lf 4362346513) (lf 35738154827808) (lf 140202699579599) (lf 3277119)) (node (lf 101716168335497) (lf 876635) (lf 68727060930637) (lf 12080930868)))) (node (node (node (node (lf 1204357) (lf 16107462768) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 6241755149) (lf 110620845065368920025317422)) (node (node (lf 112161729912964) (lf 17046683715) (lf 112161729912964) (lf 112161729912964)) (lf 106114751733905) (lf 1744981) (lf 17114783975)) (node (lf 5838659591) (lf 68723570860085) (lf 53332555767885) (lf 16711950529)) (node (lf 24741763391493) (lf 1613893) (lf 13060772241828601151522) (lf 3211601))) (node (node (node (lf 4630683653) (lf 15771959336) (lf 4630683653) (lf 4630683653)) (lf 11611185293) (lf 7449731143) (lf 62129856946225)) (node (node (lf 7674566190327676371080) (lf 136353804124246) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 837768498751226002) (lf 9003002018649834291348) (lf 16980599003)) (node (lf 12550627475) (lf 106115557138605) (lf 139103053717709) (lf 3178761)) (node (lf 2751782919) (lf 14430101703) (lf 495453140528414758) (lf 3244399))) (node (node (node (lf 2617368583) (lf 138550545711156) (lf 2617368583) (lf 2617368583)) (lf 16040468655) (lf 62128917192781) (lf 811091)) (node (node (lf 14161207443) (lf 16107044971) (lf 14161207443) (lf 14161207443)) (lf 9002839869819446395028) (lf 9076798002144061571222) (lf 2089087)) (node (lf 999887088542466190) (lf 12953575599) (lf 12913288357932669026382) (lf 3195179)) (node (lf 26940786663433) (lf 14564335753) (lf 66527500754985) (lf 117657408552976))) (node (node (node (lf 22541129293831) (lf 14362001475) (lf 22541129293831) (lf 22541129293831)) (lf 35737416572945) (lf 16174948497) (lf 1859763)) (node (lf 5704425477) (lf 1531963) (lf 8255168603) (lf 17114833121)) (node (lf 12953329809) (lf 12953559225) (lf 9371954918371161194702) (lf 3178821)) (node (lf 792726454291169416) (lf 1794253) (lf 13429788191944845393964) (lf 1597475)))) (node (node (node (node (lf 1335431) (lf 16912769148) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 14027432077) (lf 132507192058031)) (node (node (lf 13892722831) (lf 126458065109076) (lf 13892722831) (lf 13892722831)) (lf 7084346957107568115856) (lf 46734747664404) (lf 16712130745)) (node (lf 2214780949) (lf 68723839311925) (lf 6510321741) (lf 1144052860462039232)) (node (lf 99517413531813) (lf 1745093) (lf 134156258132132) (lf 3277139))) (node (node (node (lf 11074084997) (lf 139649252048936) (lf 11074084997) (lf 11074084997)) (lf 15906218125) (lf 14966989007) (lf 508967238281003056)) (node (node (lf 7674638256168252833928) (lf 15033262176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32988906012692) (lf 51682885648454) (lf 16846119099)) (node (lf 4093911067) (lf 864795044787683500) (lf 1135028616763703500) (lf 3293455)) (node (lf 6912598055) (lf 14430036103) (lf 131407143526599) (lf 3252619))) (node (node (node (lf 9597689991) (lf 116561118134336) (lf 9597689991) (lf 9597689991)) (lf 12819226767) (lf 12396644407632502292496) (lf 2023669)) (node (node (lf 172051) (lf 16912449643) (lf 172051) (lf 172051)) (lf 4228177943) (lf 123709622509781) (lf 69826438225983)) (node (lf 999903581216882830) (lf 1144019871287689390) (lf 123710025162959) (lf 3326251)) (node (lf 216195324652584968) (lf 118760544960648) (lf 909419) (lf 15771762704))) (node (node (node (lf 2751602697) (lf 15435874371) (lf 2751602697) (lf 2751602697)) (lf 91880723694654925561987088) (lf 6107603027) (lf 2040053)) (node (lf 117110136283269) (lf 4228341787) (lf 14832853203) (lf 17114800321)) (node (lf 123158188531856) (lf 12953526433) (lf 53332689952801) (lf 3211591)) (node (lf 385069) (lf 1925327) (lf 16980484301) (lf 14228414548)))) (node (node (node (node (lf 873787397950718084) (lf 105564391079976) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094009381) (lf 14832738445) (lf 131407143362735)) (node (node (lf 13892968591) (lf 136353669906516) (lf 13892968591) (lf 13892968591)) (lf 434227) (lf 121510599237781) (lf 2056315)) (node (lf 17593662603272) (lf 4094074925) (lf 8389369941) (lf 3162371)) (node (lf 12148088997) (lf 117111747289221) (lf 134156257886372) (lf 3293535))) (node (node (node (lf 11074183301) (lf 116560312827956) (lf 11074183301) (lf 11074183301)) (lf 7449485359) (lf 13893165199) (lf 16175194321)) (node (node (lf 1812127763) (lf 138553498501216) (lf 1812127763) (lf 1812127763)) (lf 101716973740181) (lf 423386199232135190) (lf 68727664902204)) (node (lf 4093812749) (lf 69823350956091) (lf 69825498701915) (lf 3227941)) (node (lf 127005338443943) (lf 127008023044231) (lf 1108016365720846534) (lf 9663963152))) (node (node (node (lf 11208351879) (lf 12885778496) (lf 11208351879) (lf 11208351879)) (lf 62125695688745) (lf 14027448465) (lf 2007219)) (node (node (lf 5704425491) (lf 136355548954736) (lf 5704425491) (lf 5704425491)) (lf 4161060886) (lf 136904298930391) (lf 69826371108926)) (node (lf 794657) (lf 35738221944865) (lf 17114603743) (lf 3277117)) (node (lf 468400752277356552) (lf 745549) (lf 1958123) (lf 139647641436176))) (node (node (node (lf 11342520455) (lf 1597547) (lf 11342520455) (lf 11342520455)) (lf 97318524493969) (lf 102157552558725185994768402) (lf 16980549845)) (node (lf 116560313360516) (lf 12550824091) (lf 14698569883) (lf 16980582641)) (node (lf 417827) (lf 565315) (lf 53332622835744) (lf 3342663)) (node (lf 385059) (lf 1679437) (lf 1957999) (lf 15033720928))))) (node (node (node (node (node (lf 286739) (lf 1335403) (lf 286739) (lf 286739)) (lf 1433773) (lf 6241755205) (lf 69826572574767)) (node (node (lf 1155085) (lf 16644595832) (lf 1155085) (lf 1155085)) (lf 97318390276241) (lf 14430134419) (lf 17114800375)) (node (lf 5838659591) (lf 4362575931) (lf 6510321755) (lf 16980385985)) (node (lf 1859747) (lf 1630403) (lf 15101304993) (lf 3293515))) (node (node (node (lf 4630585349) (lf 123156577386536) (lf 4630585349) (lf 4630585349)) (lf 11879686285) (lf 6376005711) (lf 9372022478413690945710)) (node (node (lf 1771031555610981269512) (lf 14362173526) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 12550840499) (lf 9003002018649834406036) (lf 8523833403)) (node (lf 2147647496) (lf 106115557187765) (lf 123709890928845) (lf 3293443)) (node (lf 1368103) (lf 56630687883271) (lf 56631493189671) (lf 3309933))) (node (node (node (lf 1543577607) (lf 15772057652) (lf 1543577607) (lf 1543577607)) (lf 7449600047) (lf 62128917192783) (lf 1007715)) (node (node (lf 14161191059) (lf 136354877866086) (lf 14161191059) (lf 14161191059)) (lf 6936804533563976614036) (lf 135804653068487) (lf 16980484285)) (node (lf 414364153214615564) (lf 8523341871) (lf 69825364418639) (lf 3227943)) (node (lf 1384489) (lf 14564253833) (lf 9076870067985174806694) (lf 9664225296))) (node (node (node (lf 7305658333200028598407) (lf 139650862661696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416605713) (lf 123709085556881) (lf 2056419)) (node (node (lf 3556941829) (lf 139654889193596) (lf 3556941829) (lf 3556941829)) (lf 105565532881064) (lf 1794139) (lf 9408965512754617893054)) (node (lf 6509830161) (lf 12953575613) (lf 14967038159) (lf 3309887)) (node (lf 97318121808009) (lf 12175328519692063703106) (lf 68727060930605) (lf 12885426211)))) (node (node (node (node (lf 1335429) (lf 16643981347) (lf 1335429) (lf 1335429)) (lf 1925295) (lf 14027432133) (lf 110621361578709332567638062)) (node (node (lf 1215997189231337478) (lf 17047249022) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 132504104607913) (lf 51132995510293) (lf 17114783959)) (node (lf 14429642899) (lf 8389107771) (lf 68725987057749) (lf 16175079617)) (node (lf 29139809902597) (lf 1459208065340948484) (lf 1892579) (lf 3244369))) (node (node (node (lf 4630814725) (lf 131952670539816) (lf 4630814725) (lf 4630814725)) (lf 15906218149) (lf 7449862223) (lf 62129856716849)) (node (node (lf 7674638247921714299016) (lf 138552827412566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 1761367) (lf 16980598971)) (node (lf 14698111123) (lf 139101174472885) (lf 1008927827197329612) (lf 3211529)) (node (lf 6912548903) (lf 15503843527) (lf 468430992672604198) (lf 3285391))) (node (node (node (lf 2617434119) (lf 139650057355316) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 53331750395921) (lf 811059)) (node (node (lf 12013756563) (lf 16108052592) (lf 12013756563) (lf 12013756563)) (lf 9002857884217955877012) (lf 9076770979996205891734) (lf 69827243663455)) (node (lf 999903581619568790) (lf 17114341567) (lf 12913288357382577635406) (lf 3244331)) (node (lf 57727649128487) (lf 118761216065732) (lf 66528037642281) (lf 123154966773776))) (node (node (node (lf 2751537159) (lf 14362894422) (lf 2751537159) (lf 2751537159)) (lf 62126769446953) (lf 8855446076609906966672) (lf 1728691)) (node (lf 5704687637) (lf 4228358203) (lf 6376087579) (lf 17114833089)) (node (lf 15100813457) (lf 12953559217) (lf 1843297) (lf 3195205)) (node (lf 828755251310133384) (lf 1925325) (lf 16980517101) (lf 1335363)))) (node (node (node (node (lf 1597575) (lf 17046683683) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 14832738501) (lf 140203907735759)) (node (node (lf 113811198713999) (lf 14227955796) (lf 113811198713999) (lf 113811198713999)) (lf 8855301943827497320616) (lf 50583239688212) (lf 16712114361)) (node (lf 1543675913) (lf 4362575917) (lf 8389402717) (lf 1144052859925168320)) (node (lf 95119098552453) (lf 14295801989) (lf 129757540286628) (lf 3162463))) (node (node (node (lf 13221568645) (lf 105565196386356) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 16040730831) (lf 508967238012370992)) (node (node (lf 1204243) (lf 15772418144) (lf 1204243) (lf 1204243)) (lf 29140413874196) (lf 51682885648406) (lf 2072701)) (node (lf 4093911061) (lf 1135012671898730668) (lf 1135030266232471756) (lf 3244315)) (node (lf 6912532487) (lf 15503777927) (lf 127008828350631) (lf 3187075))) (node (node (node (lf 10134560903) (lf 117660629778496) (lf 10134560903) (lf 10134560903)) (lf 16040452239) (lf 12396716465226540220432) (lf 2056437)) (node (node (lf 3556941843) (lf 16913358972) (lf 3556941843) (lf 3556941843)) (lf 4161159206) (lf 14564384981) (lf 69827176546398)) (node (lf 1318945) (lf 1581121) (lf 140202833862871) (lf 3178801)) (node (lf 468400752277372964) (lf 118761216065672) (lf 876643) (lf 131951059927056))) (node (node (node (lf 9740061023700435124228) (lf 15436636262) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 91882494582086001678942224) (lf 5704933395) (lf 16712114389)) (node (lf 98966046916740) (lf 8254906427) (lf 16846135515) (lf 17114734817)) (node (lf 1335331) (lf 12953460897) (lf 53332555735073) (lf 3227975)) (node (lf 368675) (lf 1794243) (lf 16980484269) (lf 14362001443)))) (node (node (node (node (lf 1089541) (lf 11274838056) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 15906480269) (lf 9372026984762366017742)) (node (node (lf 927837190414786694) (lf 138552693194836) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959857203) (lf 119311307415701) (lf 8523849851)) (node (lf 17593662603272) (lf 68723570810925) (lf 8389369933) (lf 3187075)) (node (lf 11342749829) (lf 13758931077) (lf 1892455) (lf 3318163))) (node (node (node (lf 13221666949) (lf 117659824472116) (lf 13221666949) (lf 13221666949)) (lf 4228243495) (lf 16040845519) (lf 16175177937)) (node (node (lf 3025491222364862709779) (lf 139653010145376) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 99517816152213) (lf 119311441748167) (lf 68727664771132)) (node (lf 6241624085) (lf 4362592303) (lf 53332690001999) (lf 3309861)) (node (lf 127004935774343) (lf 8486466157489704943750) (lf 1108016365720846502) (lf 10939924496))) (node (node (node (lf 13355835527) (lf 15772155968) (lf 13355835527) (lf 13355835527)) (lf 62126769446959) (lf 123709085573265) (lf 2056439)) (node (node (lf 46732801122323) (lf 138554572243056) (lf 46732801122323) (lf 46732801122323)) (lf 106115288703145) (lf 16711885015) (lf 17114816751)) (node (lf 4362346513) (lf 35738289143856) (lf 140202699612375) (lf 3162431)) (node (lf 97318121824421) (lf 876621) (lf 1925347) (lf 11274616867))) (node (node (node (lf 92918464454789) (lf 1925315) (lf 92918464454789) (lf 92918464454789)) (lf 132503030849705) (lf 14430150867) (lf 16980549813)) (node (lf 1237015) (lf 16845856923) (lf 9224371956933029675162) (lf 16980582625)) (node (lf 811043) (lf 581699) (lf 53332488618016) (lf 3162443)) (node (lf 483375) (lf 5436448837) (lf 69826572574823) (lf 15435874339))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1925283) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417379) (lf 7315497029) (lf 69826438291535)) (node (node (lf 9887797121270329483268) (lf 16912449603) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030833321) (lf 14698569875) (lf 16712130791)) (node (lf 712727) (lf 68723839311931) (lf 68725718605909) (lf 16712081633)) (node (lf 1351717) (lf 1728707) (lf 8302034753247350751392) (lf 3342667))) (node (node (node (lf 1409392645) (lf 126455112319016) (lf 1409392645) (lf 1409392645)) (lf 15906250925) (lf 7449747535) (lf 1974385)) (node (node (lf 2951695242168969052168) (lf 15772336214) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 12148170899) (lf 9002984002601856041108) (lf 114248139091603012690067514)) (node (lf 1269787) (lf 139101174472891) (lf 139103322218709) (lf 3326211)) (node (lf 3154452519) (lf 12027664488512300269574) (lf 61029808136231) (lf 3342701))) (node (node (node (lf 2617319431) (lf 131953475846196) (lf 2617319431) (lf 2617319431)) (lf 4058562945784431820814) (lf 53331750412305) (lf 1007699)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 9002857885867424759972) (lf 9076798002144061571270) (lf 139104127525053)) (node (lf 414364153214566412) (lf 11732696719620923932718) (lf 12913153249393756520526) (lf 3309863)) (node (lf 26940786663461) (lf 14564335813) (lf 66528037642343) (lf 13087408144))) (node (node (node (lf 1122313) (lf 14227767363) (lf 1122313) (lf 1122313)) (lf 62126769446957) (lf 16175079633) (lf 2056403)) (node (lf 5704425477) (lf 136351858458792) (lf 6376104027) (lf 17114833145)) (node (lf 6510092321) (lf 12953575609) (lf 17114587351) (lf 3326271)) (node (lf 101716168319113) (lf 1695949) (lf 62129722466349) (lf 12886237248)))) (node (node (node (node (lf 1597573) (lf 16644333688) (lf 1597573) (lf 1597573)) (lf 1925307) (lf 14832771277) (lf 140203907735783)) (node (node (lf 9731956871) (lf 117661971955796) (lf 9731956871) (lf 9731956871)) (lf 132503030800529) (lf 50583239802948) (lf 16577781975)) (node (lf 14429642887) (lf 35738221977645) (lf 6510321749) (lf 1144052860462170336)) (node (lf 10773096719422698307588) (lf 14295867589) (lf 15235326117) (lf 3293521))) (node (node (node (lf 9463472261) (lf 136350717116456) (lf 9463472261) (lf 9463472261)) (lf 12684992653) (lf 4058707078566841466894) (lf 62129722499121)) (node (node (lf 7674638256168252850316) (lf 139652339056726) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 33538661720085) (lf 52232641470535) (lf 17114816731)) (node (lf 14698373275) (lf 139101174472877) (lf 1135030266232520916) (lf 3178765)) (node (lf 56627600613383) (lf 13893165191) (lf 495453140528185382) (lf 3309935))) (node (node (node (lf 4764917767) (lf 12885450816) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 62127843418129) (lf 679987)) (node (node (lf 14161240211) (lf 16643981419) (lf 14161240211) (lf 14161240211)) (lf 9002857885867424645268) (lf 9076798002144061472918) (lf 69827243663423)) (node (lf 999903581619568782) (lf 17114325179) (lf 123710025195735) (lf 3260715)) (node (lf 57727112224777) (lf 972891882010476680) (lf 1925227) (lf 126453501706256))) (node (node (node (lf 1140924421) (lf 15033172035) (lf 1140924421) (lf 1140924421)) (lf 62125695639569) (lf 1728595) (lf 9224480056518695862450)) (node (lf 46732801122309) (lf 4094124083) (lf 4501428942933745877018) (lf 17114800369)) (node (lf 15101075617) (lf 12953559201) (lf 53332690051153) (lf 3227973)) (node (lf 828759099802173576) (lf 1695939) (lf 16175177933) (lf 1597603)))) (node (node (node (node (lf 1335443) (lf 17046986878) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 15906480325) (lf 140203773452495)) (node (node (lf 11745222791) (lf 15772319828) (lf 11745222791) (lf 11745222791)) (lf 8855234388183685070992) (lf 119311307530389) (lf 16711884985)) (node (lf 2214780937) (lf 68723839311917) (lf 68725718556749) (lf 1144050660901912768)) (node (lf 11611218085) (lf 1613957) (lf 134155586797732) (lf 3211615))) (node (node (node (lf 10000375941) (lf 12080144436) (lf 10000375941) (lf 10000375941)) (lf 3288719399) (lf 14966972615) (lf 508966138500743216)) (node (node (lf 1543675923) (lf 131956428636256) (lf 1543675923) (lf 1543675923)) (lf 32988905898004) (lf 47834259308566) (lf 68726792364093)) (node (lf 6241394709) (lf 1564735) (lf 1826911) (lf 3293467)) (node (lf 88859811084653856798556166) (lf 127008023109831) (lf 131407143297191) (lf 3219847))) (node (node (node (lf 11208302727) (lf 123158187999296) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 15101206735) (lf 2007267)) (node (node (lf 5704425491) (lf 17046683755) (lf 5704425491) (lf 5704425491)) (lf 4161159190) (lf 136903762043093) (lf 69827176546366)) (node (lf 270353) (lf 35738356260913) (lf 15101321431) (lf 3211569)) (node (lf 468396903785332744) (lf 118761216049288) (lf 1007723) (lf 136349106503696))) (node (node (node (lf 92918464454791) (lf 876611) (lf 92918464454791) (lf 92918464454791)) (lf 91882494649641645491191824) (lf 6107619411) (lf 16712114357)) (node (lf 116558232961156) (lf 12819341499) (lf 14832853147) (lf 17114734785)) (node (lf 303139) (lf 7121298999747529801888) (lf 53332622934096) (lf 3260743)) (node (lf 483373) (lf 1925339) (lf 15906480301) (lf 14362632278)))) (node (node (node (node (lf 872488965) (lf 13087604776) (lf 872488965) (lf 872488965)) (lf 7315365933) (lf 8707854109071898083468) (lf 9372026984762366017710)) (node (node (lf 1187857) (lf 139652204838996) (lf 1187857) (lf 1187857)) (lf 3557187603) (lf 121510330671253) (lf 8389615707)) (node (lf 2147663892) (lf 8389107765) (lf 123709890978005) (lf 3195139)) (node (lf 12148121765) (lf 14295801989) (lf 61029942616135) (lf 3342687))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (lf 3154436111) (lf 16040714383) (lf 16175177905)) (node (node (lf 10134659219) (lf 15435915366) (lf 10134659219) (lf 10134659219)) (lf 103916265447589) (lf 119311441748119) (lf 68726725247036)) (node (lf 270233571573268492) (lf 8523358271) (lf 69825498701911) (lf 3326245)) (node (lf 127005338427527) (lf 14027382981) (lf 1071983720075411622) (lf 92368640737296))) (node (node (node (lf 11208417415) (lf 131954281152576) (lf 11208417415) (lf 11208417415)) (lf 62125695688721) (lf 15101206733) (lf 2023651)) (node (node (lf 172037) (lf 139654083887216) (lf 172037) (lf 172037)) (lf 136902151184565) (lf 15101272277) (lf 17114783983)) (node (lf 6509830161) (lf 35738289143840) (lf 14967070935) (lf 3211583)) (node (lf 101716168335525) (lf 745551) (lf 2056427) (lf 11275624488))) (node (node (node (lf 9731907717) (lf 16107044931) (lf 9731907717) (lf 9731907717)) (lf 106114751783057) (lf 14698586323) (lf 2007253)) (node (lf 188435) (lf 9224227824150620029082) (lf 1810525) (lf 16980582593)) (node (lf 1351843) (lf 680003) (lf 123709890961617) (lf 3195211)) (node (lf 876591) (lf 6241787981) (lf 62129856897103) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47a353c5d70d4d 0x196c16748e781d2 0x1a7436c42c5858a 0x23a623884b48cb7) (w 0x23ae35c8647091d 0xaca476c6470db1 0x23c614d88ef81d2 0x23ce3468563098d)) (q (w 0x23d62d6864d05b1 0x23de0368071000d 0x16562ca86570b35 0x80c1a281a705a9) (w 0x1c8c39c874d031e 0x1c38d87210e3a 0x23e612a809c8b37 0x1b5a47dc107023d))) (q (q (w 0x66c16648fd8bfa 0x240632482d691ff 0x128a481c64f0969 0xb5a251c4ab0cb2) (w 0x11c424844ab8536 0x241e34684ca920b 0x13262648661099d 0x129a484c5530756)) (q (w 0xaca485c0f3072a 0x243e188890d81c2 0x212a488c24d0385 0x215a489c8470bda) (w 0x218a48ac6ff0dfa 0x245e48a88bb0e16 0xd2e1a4834b0421 0x246642484e11075)))) (q (q (q (w 0x246e43084e110a5 0x247637986e710c5 0x247447286ff10c9 0x247e3db877e923b) (w 0x213423e8567120d 0x18d2490c83d1076 0x17b42c849238b8e 0x249e1d885c0924b)) (q (w 0x132a494c3b10999 0x191c36a492b8aae 0x24be1c784a0925b 0x1a342b383b3099d) (w 0x24c61d984c8899f 0x24c2499c33f0db1 0x6f403249358aaa 0x24de33182c880cb))) (q (q (w 0xb5249cc2830421 0xad211fc243047e 0x1784364493b8536 0x1a24457493d89fe) (w 0x19ec41d493f8d0a 0x1e743c249418cfa 0x250e10183e50ea2 0x251633e86711091)) (q (w 0x251e07882a70591 0x6a4a4c0f10035 0x143c0a0494b8766 0x80c3948752929b) (w 0x253e47684b28ea7 0x25461e9840d07a9 0x203e40788850035 0x15ea442c3b30999))))) (q (q (q (q (w 0xe144a549538a7e 0x5fc0c081ec9297 0x255e238849292ab 0x13f24acc6a30db1) (w 0x193c249495b8d56 0x1d463a8820292bb 0x51a4afc5370da9 0xc7c35e49618a2a)) (q (w 0x3cc4a449638a2a 0xf5c01982cc9293 0x128c295840f066a 0x12041fc801b071e) (w 0x19ba4b2c66d08fe 0x6c1fc82a709ea 0x129c2528395071e 0x814105894912ca))) (q (q (w 0x259616f82e10382 0x129a4b3c6430e29 0x9b41b049698726 0x164a4b6c33f12d7) (w 0x5541b1496f8bc2 0x110c03383d692e3 0x25d634e86bc92e7 0x10344bbc4110b21)) (q (w 0x110c2f7864292f3 0x25f619f836092f7 0x1a624bfc33f05a9 0xc4c4ba49818ce6) (w 0x261614d82b09307 0x12924c3c4170bf1 0x165a360c66f0d82 0x1acc33749898726)))) (q (q (q (w 0x263606882b69317 0x1af24c7c31f0561 0x6044b249918c92 0x259633a84e10d32) (w 0x12ca4c9c64f0565 0x247c3d449958a7e 0x24ca4cbc60b07ca 0x266e4bf89998c92)) (q (w 0xc441b1499d8a7e 0x268614d82d4933f 0x1d344d1c7b30e41 0xe2c2c849a5800e) (w 0x165c11685f8934f 0x8b40f849a98b22 0x8424d5c5f9044e 0x178431b49ad8662))) (q (q (w 0x26b619489ac935f 0xf9400389a30f01 0x26c619b82d49347 0x54a4d9c5150af9) (w 0x69416c49b58262 0x26e62388994936f 0x16424ddc2a50421 0x17cc2c949bd8be6)) (q (w 0xaa4356866e937f 0x270e0cf82c69383 0xd4a4e2c19b0b25 0xbe60a8814b05f2) (w 0x261a393c7290e4d 0x7c42cb82270c7e 0x18fe170819b0b26 0x1ae2394c0d10929)))))) (q (q (q (q (q (w 0x1a6c35c498792de 0x27262f086b8938f 0xe324e5c9a7091d 0x1df44e6c71d0ed6) (w 0x31c08849cf87ca 0x274e34e86b893a3 0x19ba4eac33f1341 0x3b424849d78d56)) (q (w 0xb524edc50f13b3 0x9b41b149dd8c92 0x27861e0859693bf 0xad24f1c1670af1) (w 0x279624880e90c9e 0xd7a4f3c3130d79 0x27ae18989e982ce 0xb6a4f6c10705b5))) (q (q (w 0x1ac410849ef834a 0x27ce270888e93e3 0x14fc4fac1070971 0x27e614d82d893ef) (w 0x1aea4fdc4e11041 0x38409249fd8bca 0x280631586ba93ff 0x15f2501c4510af5)) (q (w 0x1c840034a058886 0x19cc4c34a078e46 0x19cc2c84a09830e 0xa6c50482b49417) (w 0x191c2484a0981d2 0x14342da8a09141b 0x193c2484a0981d2 0xe2c24a4a0f8a1a)))) (q (q (q (w 0x17841c588ea9423 0x1af2509c5930b2e 0x59c4b64a158602 0x28660398122942f) (w 0x11c450dc107096d 0xb6a50fc8af143b 0x120c4c54a2181fa 0x28963a987b09447)) (q (w 0x1ae2513c0fd023d 0x1e8c2f44a29880e 0x28ae1f2877d0e3a 0x6a516c9c91415) (w 0x6ec1084a2f854e 0x28ce074893a9463 0x80a51ac0e90929 0x5942be49a5934a))) (q (q (w 0x28e607489e4946f 0x3a451dc6490565 0xaca4f3c9e70626 0x14342be4a3d8536) (w 0x29063a68202947f 0x1b92521c64d05a9 0x191c35c4a45866e 0x1e041f24a478922)) (q (w 0x292619282108f03 0xb3c1648199145d 0x28be32386bc859f 0x1bbc46e4a4b891e) (w 0x1bec46f4a4d8dce 0x2702526ca4d11ca 0x257415a4a4f890a 0x294e287857c94a3))))) (q (q (q (q (w 0x295628780e30929 0xaaa52bc0e90569 0xe742cb42ab819a 0x296e071812494b3) (w 0x1cc0924a5d82b6 0x29862fa859294bf 0x1a531c6490db1 0x124238ec71d0e36)) (q (w 0xe8450d4a658a1e 0xec44568a6788e2 0x1c4e6871a94d3 0x273628789048e37) (w 0x15e2535c50f0af1 0x14dc2bc4a6d82b6 0x27c62ef89f094df 0x1242538c50d0af1))) (q (q (w 0x15843724a7381c6 0x22ba53bc6af14eb 0x28b253cc85512fe 0x14345064a7b8a1a) (w 0xb8434c83c114f6 0x20f433985b50d0e 0xec45348a671412 0x49407f88f6941b)) (q (w 0x1d343918721023e 0xd8c18b83070406 0x29e437788a904da 0x59c45287f510d6) (w 0x28b2390ca0f10aa 0x1a64457869d0782 0x8d439082df0de6 0x1a1c50681c11046)))) (q (q (q (w 0x16d403181a50302 0x282441e86730a1a 0x1c861d88a6914ce 0x1c82391c1030245) (w 0x26e448e472181c6 0xec435a83a110aa 0x47a3a6c7210dfe 0x11c425b48f781a2)) (q (w 0x59c07188fa9373 0x38c5324a098e9a 0x283e327897e941b 0x22bc3a681a5141a) (w 0x1c841d88a090dce 0x1d3618888f08e43 0x28924f9c3b113e5 0x1b64122860b0676))) (q (q (w 0x3940924a098daa 0x28b61d8888e944b 0x1bfc42981a5133a 0x29a639086e7113e) (w 0x229a53cc0c10261 0x29ee42e899d933a 0x262253ec62d0af5 0xb940ef86710b6a)) (q (w 0x29a433886870d32 0x29fe53484e10dfe 0xb3a540c10705b1 0x6040dd82e1135a) (w 0xeb44b242cf8ce2 0x16d434388d912cb 0x2a0e1c280630dce 0x18c343838512c9))))))) (q (q (q (q (q (q (w 0x29a453f85b58b6a 0x2a16270869892cb 0x7144b2820d0381 0x16d24b2c0630302) (w 0x135c53d4a879056 0x2a1c17082cf0d32 0x29fc4a48a8312ca 0xe1433886ff14d2)) (q (w 0x18c0d281810d0e 0x1a1c1708a84859f 0x193c16c49498cee 0xe7c2cb4965896e) (w 0x29ee083896494d3 0x25240e0820d0b69 0xd8a53fc0630302 0x2a1e18c8a8382ce))) (q (q (w 0x227c544c53f0af1 0x2a1c13688990dde 0x2274516851502ce 0x28b6167872114fe) (w 0xb8434c8a7b13e5 0x1a1c1d08a2d1042 0x1c8453f8677034a 0xb7c4f98698945b)) (q (w 0x28b442986770d0e 0xe8453d872114fe 0x19cc2c94721834a 0x28b64fb88ac93e7) (w 0x28b453fc69d12c5 0x28b61d082cf0762 0x2432543c9910565 0x2a3614d8a8b8626)))) (q (q (q (w 0x2a341d88a7b1159 0x2a3e16781a50742 0x2a46070831f0565 0xa6c1678a8f10c6) (w 0x2a3e14d8a90859f 0x28b41678355123a 0x28b61c983d6859f 0x20ca549c3930941)) (q (w 0x54254ac8230a7e 0x1b924e8c14f13a2 0x29ec41e4a97869e 0x1c841d081a5059e) (w 0xc7c47742cf8762 0x2a66060814a8e43 0x19ba54dc47d0995 0x1aea17ec2fd05f6))) (q (q (w 0x1e5a54ec5e5063a 0x153448fc3e5123e 0x1ac63588a96953f 0x15f254bc27106c5) (w 0xcac5244aa188a2 0x2a8e0d082ca9493 0x1b52552c5e10d7d 0x29ec4504aa78c0a)) (q (w 0x2aae0c382b69553 0x2192556c5570b0d 0x1bf4472870b1516 0x2a2e14d82cf117a) (w 0x165c557c4170b25 0x213446c85b49563 0xec450f45b59516 0x17843194a1f8742))))) (q (q (q (q (w 0x16d450f889e9517 0x287e0ac88fa8b6b 0xcc1eb4ab381c6 0x2ade0ac8362956b) (w 0x6941d083b11551 0x16d616785b50de2 0x2ada554c47d094d 0x159c2654ab98632)) (q (w 0xc7c28d86bc9577 0x2a1633a8a84957b 0x1a6255fc51b1209 0x1a62560c67509ae) (w 0x192c2d44ac389c6 0x38c55f4ac5896e 0x2b1e28d8490957f 0x1b52564c0910161))) (q (q (w 0x16342e04acb8bfa 0x842567c687159b 0x154c2634ad18c32 0x120c2a784c695a7) (w 0x2b5e24284cc95ab 0x2b6619688d51491 0x1db256dc0d10591 0x38c563476d8f6e)) (q (w 0x2b7e21c862295bb 0x2b8630386091285 0x16ba571c64b0b59 0x2b9e2fe8ae5835a) (w 0x1b52574c6450b51 0xb0c2cc4aeb8d3a 0x2bbe343898095db 0x2bc60d283a10b81)))) (q (q (q (w 0x25d2571cae3096d 0x134c54d4af38a36 0xc401982c49537 0x2bde2fd85ba95eb) (w 0x70257cc5e10b31 0x224a57dc24d00be 0x228a57ec8990bfa 0x170257fc89308e2)) (q (w 0x17f45754b0180b2 0x195c33582c69607 0x2c1e34585c0960b 0xb2a584cb050b25) (w 0x22a585c6570cd6 0x1c9c0034b0d883a 0x2c3e34585bc8e4f 0x1322588c54f0991))) (q (q (w 0x9bc3ed4b138aaa 0x1a045514b1591be 0x2c5e04780b09547 0x241a58cc3b507a9) (w 0x17f43194b1b8aaa 0x2bb657686c8963b 0x2c7e136826b0fa9 0x3da590c0930881)) (q (w 0x1292591c0110012 0xc9c1084b258a4e 0xe8457b4b27865e 0x2ca62c685ba95ef) (w 0x2cae3e1826f10bd 0xf3a596c69d0dad 0x178c4e74b2f8742 0x23e621f88f89663)))))) (q (q (q (q (q (w 0x189257dc18115f5 0x176c30e46258bb6 0xef61c283bc8c3b 0x187a310c5db0c41) (w 0xe1c244461f8bb6 0x242626c89088913 0x70a0e0c1810381 0x176c31141c38302)) (q (w 0x17e62ec85f88c47 0x24420d1c17f0345 0xbec15549118302 0xbee3448ac08557) (w 0x17aa560c5db15bd 0x17442f445eb8ba2 0x6de0bc81b68bd3 0xe3223dc37f08f5))) (q (q (w 0xdf41d3438d86f6 0xea61be83a8874f 0x182a306c5d30c19 0x17542c5460b8ba6) (w 0x63e0bb818e8b17 0x24d20c8c1770321 0x43c267493589b2 0x26fe33c89be899f)) (q (w 0x29824c4c67f1311 0x19fc5344a618cf2 0x26ae2ec89aa94d3 0x2cc2360c67b0d81) (w 0x174c5704adf8ba2 0x18fe33b863e95c3 0x166a573c5c915cd 0x1c94003459b82ee)))) (q (q (q (w 0x1e38f80068e4b 0x80a38fc7490405 0x1d3c10147498e96 0x1d2e3be83e48407) (w 0xf923a7c77f07c9 0x1e141f2477d8f06 0xf963c383e48eff 0x162a23dc79308f5)) (q (w 0x1ee4353458b8f42 0x1d763da875c8d4f 0x1e523a0c7b50e81 0x1ed438f47838f6a) (w 0x1d2e3da874a8e3f 0x1d22003c7b7000d 0x1edc3a747498f6e 0x1cee3d9873a8e9f))) (q (q (w 0x1dba3a2c7b30e89 0x1ecc3ba476f8f66 0x1dde3d687768eeb 0x1df2101c7ad0405) (w 0x1e74398477d8f5a 0x1cce3ce87328e63 0x1dc239bc79d0e6d 0x1e743bc47718f3a)) (q (w 0x1e163ce878e8ef3 0x1c923c3c79d0f35 0x1e743bf47258f3a 0x1d9e3b487668eff) (w 0x1d6239fc7690e7d 0x21f400d47598ed2 0xfbe1f7801a8ed3 0x6a1c3c3870035))))) (q (q (q (q (w 0x1fac00d43838706 0x1e4e43d801a8f1f 0x6a1bcc3790035 0xe2400d4385870a) (w 0xfa61f4801a8713 0x6a1fac3f50035 0x21a400d4795903e 0x1e76428801a8f37)) (q (w 0x6a3d0c8890035 0x220400d47ad911a 0x1ed6436801a8f67 0x6a3dbc8750035) (w 0x20e400d47b990e2 0x6e3e3801a8fd7 0xfe200cc01907f1 0x3c1fc47c78fde))) (q (q (w 0x5600a83f8801f 0x1da21fcc8070f8d 0x60c1554769900e 0x1e3e0ba878e8557) (w 0xde23c9c8050f25 0x6141c443798fda 0x162e0be858a8713 0x1e6a3cac7df0f29)) (q (w 0x1f9c3ce479b8fe6 0x1e8640987a08f3b 0x1eca3d6c8170f59 0x1fdc3da47b39016) (w 0x1ede3ff87b68f6b 0x1faa3dcc7fb0f71 0x1ef400d47c78fc6 0x1ef61bd8ade8037)))) (q (q (q (w 0x26923f5caf90d7d 0x28b23f7c29f053a 0x64407481f88ce 0x20e6468800f002a) (w 0x2146233839707ad 0x21a60cd82a70595 0x21b642385fd1081 0xb2a438c27106c1)) (q (w 0x1cc0ed48758332 0xc041b1487b84de 0x11d423989a290fb 0x222629b84d09103) (w 0x2692446c95d0565 0x7524aec1a9035e 0x8424d1c187034a 0x281a144c28904fe))) (q (q (w 0xec426849a581fe 0x2b7e0d685aa945b 0xf924acc53b12b1 0x49257cc4450896) (w 0x24f431b4b3181be 0xb4c0ec493d8afa 0x174c3194b338246 0x5dc0ea4b358ba2)) (q (w 0x1e942f54b3782f2 0x101c24a4b398efe 0x3fc15182d69677 0x2cfe0688492967b) (w 0x15e25a0c501091d 0x2d162808b438a76 0x2d0a5a3c64f05ad 0x34c08f4b438a0a)))))))) (q (q (q (q (q (q (q (w 0x2d2e0d685ac9693 0x2d3607880f306f1 0x23ca5a7c3af079d 0x14ac49748f38756) (w 0x15942af883896a3 0x2d56069872496a7 0x3c00a80190f39 0x2d6607e84ca96af)) (q (w 0x1eb25adc1ab05b1 0x2d7646c800f002a 0x124258bc079162d 0x17f42d44b5f89fe) (w 0x2d8e225857c96c3 0x2d962e885d30c61 0x24c24d2c1031349 0x1aec4694b67821e))) (q (q (w 0x1d8a5b4c5d10bae 0x2dae17683470406 0x12925b6c5d70d71 0x43c4424b6f89aa) (w 0x2dc62b284c8910b 0xc345b9c6a10d79 0x2dde34686e496eb 0x762485c6831215)) (q (w 0x43c4074b79834e 0x8ec36b4b7b821a 0xdec2474b7d8472 0x8ec36d4b7f86fe) (w 0x3440924b818472 0x8dc4ee8b7c9707 0x1d2c3c449dd8472 0x21fc5c3c455170b)))) (q (q (q (w 0xec42634b899196 0x13542654b8b8d1e 0x19342d64b8d88fa 0x8e411b82da971f) (w 0x2db62e88b6c9723 0x2e4e0bc817703ad 0x2dca5cac2170d7d 0x159c4324b73860e)) (q (w 0x2e6602785ac972f 0x2e6e03880e70249 0x2e76214842d0b51 0x11525ccc04d1731) (w 0x281a1efc3df07b6 0x213a5cfc78101a6 0x2e86443887f0e06 0x75a5b7c47d16dd))) (q (q (w 0x174c36a4ba385a6 0x1a9436c4ba58bae 0x235a5d4c33b174f 0x2eae469885b0dda) (w 0x1ba45d6c6ed10bd 0x219438188de975f 0x1bdc4724baf975e 0x2ebe5d788dd10c6)) (q (w 0x183c5d8c3b10b75 0x15ec21386d49767 0xcec1af4bb58a82 0x2ee601f8382976f) (w 0x75a5ddc06d0e45 0x8645ca4bbd8052 0x1b943078718972b 0x11f426a8928977f))))) (q (q (q (q (w 0x2f0e0e482d89783 0x2b625e2c0f30f41 0x170a56cc32d1026 0x2ee25e3c68d0c1e) (w 0x3f42644bb982fe 0x2f2e29b84c89793 0x21745ab4bcd81fa 0x2f2e1d08bca96af)) (q (w 0xa4446f4bcf81fa 0x1a9436b4bd18fb6 0x129c20a853097a7 0x2f5e1c184a697ab) (w 0x23aa5ecc0190709 0x182a5edc3fd0802 0x1dd43c04bdd8f62 0x2f8634f86bc97bf))) (q (q (w 0x2eda5f1c60f0b79 0x9843a84bb7860e 0xd041b04be584b2 0x3c00a87b497cf) (w 0x16ea5f4c8a70032 0xec430784d10cd2 0x2fb633286e497d7 0x2f1c5f585bb15f6)) (q (w 0x2bee1d8868f0c1e 0x2f1e34180f112d1 0x123a5f7cba91285 0x266416b4bf188e6) (w 0x135423e8b8a9333 0x2fce3bd83a69717 0x52605981490159 0x2fd607e83a10991)))) (q (q (q (w 0x20e25fbc3b107a9 0x14c25fcc45908c2 0x14542bc4bfb87e2 0x145418c86bc97fb) (w 0x150429d877e97ff 0x150429d87809803 0x2d062398b409807 0x2d7646c801916b9)) (q (w 0x1292602c567113d 0x1b6a603c47d09ae 0x15945ab4c098bf6 0x11342be4c0b8abe) (w 0x3f41d084d0981b 0x134433485c0981f 0xeac1d98bd89823 0x6400a87b297b3))) (q (q (w 0x3c41c24c13919a 0x305e23e890a982b 0x132260cc31706c5 0x131a60dc0fd0762) (w 0xf5260ec3ab0aca 0x275c1fc4c1f88b6 0x275e1c483850306 0x7024ccc33f1331)) (q (w 0x30862e085bb04a2 0x308e03c846b07a9 0x30961ea80350799 0x752613c0f1094d) (w 0xf3a614c187035a 0x12141c34c2b80aa 0x30be21a8622985b 0x1b92618cb7f10cd)))))) (q (q (q (q (q (w 0x2e742bd4c338ace 0x30d602883a6973b 0x17a41c687710f49 0x124410f802b186f) (w 0x30ee0da82d89873 0x1d445208725134a 0x109c21185a8987b 0x2ba5cecb9d187f)) (q (w 0xd8a620c0b1005e 0x15742634c4384ca 0x2ece3468bb2988b 0x16d62dd85b50b79) (w 0x1aea623c6850d96 0xfac2974c498626 0xbc045452f8a6a 0x29aa017c0af0162))) (q (q (w 0x94c04e453582c2 0xfc42a8814d0296 0xdc20d808a84a7 0x312e05580b1044a) (w 0x129a626c4370779 0x149c2514c4f8cea 0x314e2f0859498a3 0x1652580c0571601)) (q (w 0x19fc2534c558bde 0x3166228863698af 0x2d9a62dc5fd0db5 0x110c1e84c5d8a6e) (w 0x194c32f859698bf 0x318e23f84a898c3 0x31962f8819f0b25 0x319e2dd82cf0b79)))) (q (q (q (w 0x282a634c58d0b25 0x3cc5514c6b8b1a 0x31b623e84cc9547 0x1384637c3930945) (w 0x3cc078879498e3 0x1a1c2c68c6698e7 0x31de30186d498eb 0x1a6263cc47d0941)) (q (w 0xcac4e14c7b89ba 0x5ac14483768657 0x2a4e26f8a929387 0x2af2637c4df18dd) (w 0x14e42bc4c7d8d3a 0x2e541b14c7f8a06 0x30ac4844c81862e 0x127c292801508ae))) (q (q (w 0x1242615c3b30a3e 0xb52274c4e709d2 0x286a641c17902f6 0x124a642c37f06fa) (w 0x321e1bd837f01d2 0xdfc644c0e30925 0x1a744434c8b86f6 0x323637c87051116)) (q (w 0x19cc647c58d0cdd 0x324e0708a3c9923 0xf42524c958622 0x326633a8c978942) (w 0x38c64dc15b023d 0x327e18c8af2993b 0x2dfa650c15b0af9 0xa9c5dc4ca38a1a))))) (q (q (q (q (w 0x47a652c2c50592 0x32a60ad8ca781c2 0x21c2655c167023d 0x280436b4cad867e) (w 0x32be14d86509403 0x31d2658c38106fe 0xc644ba4cb38bf6 0x2dfe28d8b7e996b)) (q (w 0x21aa65bc67f0949 0x194c2524cb99436 0x135465c4cbb8996 0x161a65ec37f06fa) (w 0xeb42dd4cbf82da 0x330e34586171983 0x1a3c5d84cc58b1a 0xaca664c58d198f))) (q (q (w 0x21a2665c0ed0622 0x8b40d14ccd8d02 0x24a63478928999f 0x33461c0837d1695) (w 0xf4a669cc87106d 0x1cec0c74cd58762 0x134c644886699af 0x2622644c37b06fe)) (q (w 0xe4c2ca4cd98b1a 0x3376645886699b7 0x32266428c8910d5 0x47a66fc0d11955) (w 0x338e0ac8ce181c6 0x339626584370999 0x339e34484d70995 0x12ea674cc8710cd)))) (q (q (q (w 0x136c49544bb820e 0x33ae19f835e9257 0x129a676c15b11f5 0x1292677c4a5082a) (w 0x9ac1b04bd597aa 0x33ce34e893299e3 0x14dc6794cf59116 0xdfc1be84ba99ef)) (q (w 0x33e619f88fc8977 0x132a67dc5250945 0x135c67ec4c700c2 0x219a67fc68908fa) (w 0x120c00a4cd399a6 0x254426684c90866 0x17c34484dd07aa 0x43c2684d0180ae))) (q (q (w 0x34162f685929a07 0xb2a683c69d19f1 0x4407a4d098336 0x41c16b4d0b8012) (w 0x343e1c985909a1b 0x33ca688c1070245 0x19fc4b44d138a7e 0x2d4633d8b509a2b)) (q (w 0x129268bc47d09aa 0x2d9a68cc4fb09ee 0x13542644d1b8aca 0x19ec33e8cd29a3b) (w 0x16340de8b0699a7 0x5641af4b07876a 0x2d9a690c3191a3f 0x117c2c34d238aae))))))) (q (q (q (q (q (q (w 0x349e2fe8b2c9a4b 0xe1a694c0d112ad 0xcc1e6848100b2 0x207c1c98a931312) (w 0x297a3f6c7ed08ce 0x5540b687c501c6 0x219a3e2c7ed10ce 0x17b44438b7f1312)) (q (w 0x1f1440e819b0b26 0x221a3e2c6811912 0x1c0437a884f19ea 0x119c2c385370e1a) (w 0x219a3e2cc890f8a 0x1f143348c8b1526 0x5741b147c58d02 0x221c65a888a82bb))) (q (q (w 0x213c27f87010dea 0x17e23e2c7c50e1a 0x120468a47ed8466 0x33d62c6859696ff) (w 0x32e423e8c2b0941 0xdfc43c837d169a 0x149433489a8969b 0x2d342518d1518a2)) (q (w 0x1a0464588670726 0x1f163e28c8910f2 0xd725a6c5590b0d 0xc044864c2b867e) (w 0x3234487884e921b 0x1f1441b8cb10536 0x243e1d683cc8f8b 0x24ba644c3930799)))) (q (q (q (w 0xa6c3904c8b8cf6 0x32c618b89fc991b 0xb5a65cc19103b5 0x17e2695c29b067e) (w 0x1a1c6484d2d8462 0x34be13686349923 0x15f2698c2ad05c9 0x34046104d3389fe)) (q (w 0x16341d88689159e 0x1f140ad886e9a03 0x34de180835e9a6b 0x15f269cc58d0b21) (w 0x56c4b9c12512e6 0x128406884ff1a77 0x19fc1c9847d1a2a 0x3214433886b197a))) (q (q (w 0x328e3e2886f1946 0x128406884ff12e5 0x32f41c9847d094e 0x32144358d3519ba) (w 0x21bc651888719a6 0x116464447c58f8a 0x5844cf49738756 0x328e21983ce933f)) (q (w 0x132a63cc39318f1 0x132a65ec4830abe 0x5a44384cd38906 0x34d6334859099bb) (w 0x19a42cb8ccf0b21 0x119c1eb4ccf8cb2 0xe041be8b609a7b 0x149c33d84a096c3))))) (q (q (q (q (w 0x350627f86c89a7f 0xbfa6a1c22b0345 0x5ac059412b8256 0x351e2c68bb29a8b) (w 0xb626a4c07f079d 0x643cd4d4b9206 0x353644b8015001e 0x132426583bb1859)) (q (w 0x23c0324c2d8d1e 0x92c31140658776 0x66c15282c69a9f 0x24e613c89389aa3) (w 0xf926a9c68b0b75 0x2f026aac40909ce 0xd144a14bc18d1e 0x41c4744d578686))) (q (q (w 0x356e01f81a29ab3 0x2c82684c0d11a11 0x14345254b2188b6 0x2a6605f8a989abb) (w 0x357e22b845f0029 0x19a432c866715d9 0x41c48182d695db 0x23340078c129207)) (q (w 0xa43938d549827 0xac435e82b30d76 0x1fbe3f782b29ac3 0x311263cc67f18f1) (w 0x7aa622c68d0906 0x1f603e8195050a 0x1662566c3b11599 0x14944974d638bee)))) (q (q (q (w 0x359610e86be925f 0x359e12a843f0c41 0x359618e8d650561 0x42c16c8051096d) (w 0x35ae21183a89ad3 0x20526b6c2a70f1d 0x14fc4744d6f92fe 0x35ce22180ac9ae3)) (q (w 0x16aa6bac38b0b29 0x5f40bc8d778bfa 0x35ee29f8aca9af3 0x21d26bbcd770ff9) (w 0x305a43ac68301e6 0x9b459b4c1789aa 0x35fe1378b369afb 0x7b26c0c0670249))) (q (q (w 0x47a6c1c1990062 0x35f43f24d8582b2 0x24b649684b49b0f 0x182c22a87850f5d) (w 0x15e41ff86d5176a 0x182e29f81670af6 0x25fa3d7c00f0f1d 0x1eba6c4c17b02f2)) (q (w 0x2c4c58d8439090a 0x17346be47af9006 0x362e33682ca9afb 0x36360bd817905b1) (w 0x1c143758d6f0fc9 0x7a26c7c17b02f2 0x354410889390376 0x1f743fe82dd0336)))))) (q (q (q (q (q (w 0x17d440485cd0b8e 0x19f440181750bda 0x5e45404d91865a 0x67c5304a8182f6) (w 0x11f426a8d149b27 0x365e33489889b2b 0x1b226ccc3371905 0xd8c27f85e10602)) (q (w 0x11440b4857d0c6e 0x66c5844d9b84e2 0xb240c989ba9613 0x26ee4018175058a) (w 0x1e3c10880c105fd 0x5d40cc8193057a 0x16dc6c141939006 0x19b415384d10f1e))) (q (q (w 0x64e4dd8193058e 0x64a032c07700c9 0x1ff430c8065135a 0x159c37285fb0b56) (w 0x5e408387f50d1a 0x3f40be880302ea 0x35f43ee83371b1a 0x20346cd87bb1906)) (q (w 0x1f9437488090dce 0x363c3fc86a90dda 0x16cc26840778cfa 0x29943f841938cde) (w 0xaec0c9846f08fa 0x363c3fc867d01a2 0x664242878e8577 0x1f20c9c2cd0326)))) (q (q (q (w 0x13443c782110b6e 0x64c33682a7054a 0x186403289ad0576 0x1b942fd85ab0ffa) (w 0x41c3fa868d0ace 0x1f746cd87bb00ee 0x3f46418d7d066e 0x1f94404880d1b1a)) (q (w 0x1bb437486a90dce 0x5f4401817502f2 0x1966c787f90cfa 0x1e3c00781a1137d) (w 0x95421f862280ef 0x1f94381837302a2 0x1f603288151b12 0x188c0c9c2510b81))) (q (q (w 0x20546c487e50e06 0x130c12ac68f00ca 0x163412a42bb8cd2 0x19bc153807684ab) (w 0xaec12a83bb0b66 0x1a3c03e855f0aca 0x257a03bc67d1006 0x205403b807d0d36)) (q (w 0x17ec54087f51b32 0x16345d8407780ca 0x3f403b8cc880fb 0x35dc54087f51b1a) (w 0x25fc3f287031012 0x20540be817b02f2 0x1df423d407780ca 0x29ac5a183ff04ab))))) (q (q (q (q (w 0x140ad85790af6 0x1fe408388010fd2 0x1b4c36786511b1e 0x5ec3018c831b1a) (w 0x1f94381880902fa 0xaee03288151b12 0xa2c31a84510f75 0x280c3dd44c384ae)) (q (w 0x1f722d9c15502d6 0x130e12b84c3166e 0x143c20482550ca1 0x320c318857d0da2) (w 0x14ec29f854108a2 0x5540b585b30f76 0xaec2618d9906ee 0x1f9419687031012))) (q (q (w 0x19440a80771b12 0x1fa40be800502f6 0x166c787f91002 0x2c22032cd891029) (w 0x17343ee82dd1b22 0x1c0c37f8809101a 0x295203bc67d065a 0x26242cb87f10716)) (q (w 0x1f743fe858d0336 0x202440685cd0b8e 0x1f9403286e90dce 0x1fe433e800500ee) (w 0x1bbc6b740059b1e 0x5e46c380659012 0x1f7416f87e502f6 0x1724032407785c2)))) (q (q (q (w 0x1f740bd817900ee 0x19616f87e505c2 0xb840328d010ff9 0x19dc63d40659006) (w 0x1342032c0650d12 0xe8403bc6e50cce 0xaee29b8aca84ab 0x35ea261c06703ad)) (q (w 0x14fc36a45b38d3a 0x14fc49945b78d3a 0x1fc60838d708fd3 0x1943fcca810fe9) (w 0x20062e585aa80cb 0x20346be86f51011 0x17ec12a495f80ca 0x20242e385ab0b5a))) (q (q (w 0x20340be81790dea 0x9562b3868d00ca 0x199c4ddc4d90995 0x66452c49bf8d1a) (w 0x12f41dd8c2d0f5e 0x120c334865902ea 0x66426c84c88333 0x1a344df86e51376)) (q (w 0x1f7412a87fd0ace 0x66654087f512be 0x1fd42b3868d17d5 0x5e416c80fd1502) (w 0x1c646c4881502f6 0xcdc0cc8355000a 0x5e416c80fd1906 0x1946c4881502f6))))))))) (q (q (q (q (q (q (q (q (w 0x194002871884ab 0x196433489c48f5f 0xe842e584d10fba 0x17ec31c85b10b56) (w 0x194406817d02f2 0x1f740cd89e08b63 0x13441d085ad0b96 0x195433286670996)) (q (w 0x5f43d785b10dca 0x1fd42b3868d06aa 0x320c19b81991502 0x5ec0bc82d901fa) (w 0x1944068d89102a 0x66412a87fc8333 0x29246a882108333 0xa342f881e90376))) (q (q (w 0x1f9416e880302ea 0x1a040cd85930332 0x2bd46b642558b1a 0x6f40dd8a49058e) (w 0x200c0ba81e903e2 0x16c60cc87e505ba 0x17e232ac0fd09a1 0x165c2d883910506)) (q (w 0x1a042c6819b0b26 0x6643f2800504aa 0x5442b38c2e84ab 0x95c3dd816b0162) (w 0x320c59b8d7f066e 0x94402f8b0100b6 0x16342e085bb1842 0x6643f288090b9a)))) (q (q (q (w 0xec4032880d0d1e 0x1b52141c2550fba 0x1a74328846f1112 0x30842fd881500be) (w 0x5ec2e085bb1766 0x1a3c002881102fa 0x163414182550762 0x12045e340058ff2)) (q (w 0x1a041928d5084ab 0x55c092428385ba 0x1e3c43480d1064b 0x1ec04180810f76) (w 0xb7434081f100ce 0x1f9414189390336 0x5d640181750332 0x1d641a38d7904ed))) (q (q (w 0x10ac1d3877b0ece 0x2e4c2d585ad00e6 0xc0bc8c83166e 0x8040fd81f502fa) (w 0x1f742e581991502 0x203400287fd02ea 0x38415a400380ca 0xe4c33f84a8800b)) (q (w 0x5d620883d680cb 0x311a0bcc1071a95 0x142c5b1417d8c1e 0x7d6180898c8333) (w 0x1f840bb817b0009 0x14fc4f140038006 0x108c3238994800b 0x14345434177976a))))) (q (q (q (q (w 0x19ec2698b2482f7 0x13fc64b41fb88fa 0xe042c542018cfe 0xe0620e87ec84ef) (w 0x339a20ec675180d 0x1364691458b88fa 0x1e3e26a8c788b63 0x319a3d7c4df103d)) (q (w 0x19fc54947bb8d0e 0x1f86344892a8fbb 0x35523f2c4d512e5 0x1a046a847ed8ba2) (w 0x1fe63408b088feb 0x33c23fec5d11671 0xf9c5fd480382c6 0x20361338c189013))) (q (q (w 0x29aa408c68b177d 0x2c07d481582b6 0x197c2e140f981f2 0x145c5ed40fb8b7e) (w 0x20bc04187d68b7f 0x20bc03d880e8b87 0x21a605f8ad6903f 0x2226280850b07c9)) (q (w 0x24ae00180df16a9 0x257e0d7806d03ad 0x352a38dc0030e35 0x40425b4973835a) (w 0xbbc16a498d88f2 0x290c2d549bb85da 0x278611d8239137f 0x12d24f1c1070241)))) (q (q (q (w 0x1e5c2a54a438202 0x3cc60a4a598e9e 0x12a41e084a49503 0x120c2684a939502) (w 0x141c2474ad78d1a 0xc393871b07ca 0x42415182d89613 0x145c514848e964b)) (q (w 0x2ce610a8190966f 0x19ba5aac7390321 0x1f6236fc6df0dba 0x18643724b938a2a) (w 0x17142ed8ad09763 0x6400d4ad18d16 0x2ece3e98015001e 0x2efe346855509a1))) (q (q (w 0x2f1e11b82410c69 0x1ff25edc64718ed 0x2fae31886350432 0x310a5fdc3170d79) (w 0x1642644c0782c6 0x4346164c1580aa 0x2e00b800b0aae 0x2b5634783b115a9)) (q (w 0x1b52621c3951a91 0x1b5a633c6a30a86 0x1dec1d44c779202 0x2d7e5af858698f3) (w 0xc2a185451285 0x339e14e88ee9907 0x195e32b86690951 0x348e2bd83ff0af1)))))) (q (q (q (q (q (w 0x2b82504c0031411 0xc4ae4ae18006 0x1c76001871c92bb 0x2202003c003000d) (w 0xc39348818006 0x281e0018a068e4f 0x1d42392c0030e49 0xc3a947518006)) (q (w 0x29060018a408ea7 0x1d2238fc0030e3d 0xc10147498006 0x2fbe0018bee8407) (w 0x2f924a1c0031285 0xc5cf4be58006 0x2dae0018b6a973f 0x30f24d2c0031349))) (q (q (w 0xc6ab4c3d8006 0x1fbe00187ee9a93 0x2262001c0031ac1 0xe326a8c89d0df6) (w 0x1d1c0db4d558ede 0x33644514d578e4a 0x35b639287509ac3 0x190a3d5ca070f55)) (q (w 0x1caa6b7c22d0446 0x1cf2395c0750e3a 0x35de0c78d718e4a 0x35e634286871191) (w 0x6400780150f71 0x1c9c1f24d7b916a 0xd8c19c8be49afb 0x5845fe4d7f86be)))) (q (q (q (w 0x12541578a2e9b07 0x19342d54d878a1a 0x36360d68d8985b2 0x363e0d983451341) (w 0xc46c8c40f079d 0x36661c78cef192e 0x4c2518c1811461 0x35da098c0cf09f6)) (q (w 0x35de15882b30052 0x250c59682411341 0xc2c28b85071a92 0x10943184d9d863a) (w 0xcca6cfc6030daa 0x1702105c2050416 0xeee34781bd0776 0x368629e85390f01))) (q (q (w 0x368e28d80ed150d 0x369634180f30951 0x20aa686c29b1a19 0x12426d3c8cd051a) (w 0x19fc6874da98a1a 0x196a687c5dd0bb2 0x18c2dd4dab8a7e 0x17742ed8dad8b7a)) (q (w 0x1e043ba83a89b5f 0x36ce0d681d89b63 0x369a6dacae10dad 0x2a826d3c5c70b96) (w 0x61c2c94aa182ca 0x19cc2ee85d903aa 0x294a6dbc5c9035a 0x30a42c94db982be))))) (q (q (q (q (w 0x20ac2ee85d904ae 0x36ee38488d11b4e 0x16526dec0e90241 0x7540c382af1422) (w 0x23642868975035a 0x235438686f71af6 0x19fc33c8845112e 0x23446d38dbb0d02)) (q (w 0xfcc1f682570e12 0x284641585d907ee 0x361e2868d87091d 0x1a7c24882af0d79) (w 0x11146c389cf08e6 0x1b9429b85770896 0x361e6bd870f0a1a 0x3743c584e90e9d))) (q (q (w 0x1243258b0908a6 0x16ac36a85e3084a 0x2c7434e86350b5e 0x15b437c88d90bfa) (w 0xfb42ed85df1b0e 0x21e42e783f707e6 0x7640c688d5119a 0x6b4422889703aa)) (q (w 0x1a0433f86730cf2 0x17241b482570ca6 0xa5c04f882b119a 0xa5e10682091422) (w 0x16b439385ff17e5 0x124c32584750b56 0x172443c895700da 0x3b4162884497e7)))) (q (q (q (w 0xe4c44b8bf301a2 0x16641c588cd1056 0x7540ec81870046 0x23342e485dd0bb2) (w 0x2e142294bf39056 0x2fce0d68bf2970b 0x20ac5088257052e 0x31ea14bc37106da)) (q (w 0x229a508c6890ce6 0xe4c2cc4d879ab2 0x369e33f85dd0bb2 0x27e26ddc5e51285) (w 0x37060838dbf835a 0xb6a6e1c3a118bd 0x1bb446a4dc58da6 0x372668788969b8f))) (q (q (w 0x30ca6e5c10711d2 0x176c2ef8dcd8d1a 0x47c06880649b9f 0x1a3445381071ba3) (w 0x15ec29b86e50cc2 0x15f427f850d112e 0x1be46bd845102ca 0xfdc1f9828b1766)) (q (w 0xa5c14688cd07da 0x371c2ef85db06d2 0x35ec27f8aa09ba7 0x19e41b687050d92) (w 0xa2c5d985d90bbe 0x23541f683f707e6 0x375614b828d119a 0x143429f81650af1))))))) (q (q (q (q (q (q (w 0x1c2c44b88a71af6 0x171c4688d0f1422 0x375e1fb83f307da 0x1c2c6bd84510c69) (w 0x17f41fb83f307da 0xb415b4dd99bae 0x24144ab86b7139e 0x13a43a787970a8e)) (q (w 0x1fe444b884501d2 0x248c2f184491a1e 0x1c3c2b68acb163a 0x173c6eb8dd911a2) (w 0x1ad42fe88790bb2 0xdb446c88cd0d3a 0x2ecc1b88dd31baa 0x95c14b828b051a))) (q (q (w 0xa5e1fb83f307da 0xfb608389b91b91 0x704145809d13a1 0x1fe61b483f3041a) (w 0x6944dcc3a101f5 0x2ece0838d4b0972 0x7626bac1871ae9 0x1c9c63c4dd380e6)) (q (w 0x141c2868b8498f3 0xfb25c2c8790b9e 0x229c07d83ed8742 0x23042ed85dd198e) (w 0x34a41644dd5852e 0x164444b81a30716 0x7040048d0f0b26 0x83410486530cc6)))) (q (q (q (w 0x229c1b8836d0bb2 0x23042ed85dd198e 0x7021b6cdd5052e 0x37541b68d299b5e) (w 0xdb614b88c1041a 0x331c45383ed0b75 0x1fe21f6c5db0bba 0x6940de8d4b0a6e)) (q (w 0x229c1b6810706ea 0x23042ed85dd198e 0x14dc4e847f9852e 0xe841da84b9013a) (w 0xdd410687f901f6 0xda41b681070516 0x176c2ee8cc7114e 0x2761f982971182))) (q (q (w 0x164214bc7bb1af5 0x8241b4c5931ab6 0x19421b6c5dd0bb2 0x16c4da43758da2) (w 0x2b623fcc01100be 0x22d24dac30115e6 0x34a42de49d18e0e 0x8342ed85dd1a53)) (q (w 0x36be18c835c9ab7 0x235412b8dd5867e 0x1bd446c885d0e02 0x834104809d052a) (w 0x15bc440848e9baf 0x376643c85cf0a82 0x191c47683410c15 0xe84453853f132a))))) (q (q (q (q (w 0x356c345868f11b2 0xa54313809f0b3a 0x217410682090526 0x27e6eb88b5013a) (w 0xd4c0e0856b0ff1 0x16ec07d8d530d1e 0xfdc1f9820f0bb6 0x2741068dd70bba)) (q (w 0xf4060838487e7 0x14fc0838998807b 0x27e04f83f28c17 0x27121f9c4251af9) (w 0xd823fcc5dd0bb2 0x356e19f89c582c2 0x217445a825711b2 0x298c16a4dd7813a))) (q (q (w 0x1b9419b89c494c7 0x177c45a8dd70d16 0x27442e82570bb6 0x235419b8dae9baf) (w 0x177c34586eb0dca 0x27442e82570bb6 0x29e40a64daf9bae 0xc040aa80fd058a)) (q (w 0xcfc615836105b6 0x7746d788d906a6 0x83c10681a503c2 0x217404f825707ee) (w 0x2d1c50d41dd813a 0x194c3fc41e1820e 0x17742ed81dd0b7a 0xc441ae409f813e)))) (q (q (q (w 0x77604e885d04ae 0xcfc46c868b0dc9 0xd4e2ed85df066e 0xd4c04f81dd1089) (w 0x253a04fc09d10ba 0x77634588d9067e 0x3ea1a9c99b11b1 0x354c1a943f78bb6)) (q (w 0x17742ed83f7034a 0x27c29b809d10ba 0xd4c2dc83ec86a7 0xfdc0ee85bc87ef) (w 0xd4c1d083b1114e 0x17742ed809f0a6e 0x261204fc09d10ba 0x368c46a41dd830e))) (q (q (w 0x164c33f8679112e 0x17742ec831103ba 0x23620eec09d10ba 0x155437243539866) (w 0x1fe21fbc5db0bbe 0xcfc1a945b98d02 0xd4e2ed85df066e 0x7743fcc5b91089)) (q (w 0xcfc34688d883bb 0x267445a435386a6 0x217434c87070d12 0xecc611494f813a) (w 0x182c4538485070e 0x1a4c3378707116a 0xdb44a7803f0572 0x6b43398a0b0b26)))))) (q (q (q (q (q (w 0x17742ec88070bbe 0x20ac04f88c110ba 0x27410482950526 0x14344f34293841a) (w 0xa4e0ee8292929f 0x217426e860b114d 0xa544e88293013a 0x83404e820903ba)) (q (w 0x6b45c7897e8527 0x2746393877a933b 0xa8c258842b074e 0xb6c36b80450046) (w 0x36cc4bf899d03aa 0x1a740d6833f19e6 0x22d438088d50b96 0x82414a825710f2))) (q (q (w 0x23040ee882b041a 0x217414988d1013e 0x95c6ad4293813a 0xa4e149809d10ba) (w 0x217412b83531389 0x42c5714a79813a 0x86c1b14ae3874a 0x2b8c5038a4102ce)) (q (w 0x2c944e28339067a 0x21e42e78a79114e 0x217404f88c104ae 0x7540ec8023013a) (w 0x230441585cb04ae 0x236437a88b5013e 0x8240ee82950526 0x23040d6809d041a)))) (q (q (q (w 0x27e0ee882b013e 0x236404f86ef11a1 0x8240ee82950526 0x1ae204ec09d041a) (w 0x1b9204fc69f0a0e 0x2e3c16a41dd8ab6 0x5641b04293835a 0x194c33182c6852b)) (q (w 0x2d1e29b8a6294f3 0x250a5c7c393079d 0x17644f94c238c02 0x19cc1b649f38bba) (w 0x176c3438d289867 0x30ca694c5dd041a 0x2712619c2df05c6 0x1a7435d4d5b84da))) (q (q (w 0x36be53f88449b47 0x17f437f85b711a9 0x1c2c45a87bb1182 0x1c2446685dd0bb6) (w 0x229a6ebc6f311b2 0x30ce6198dd71422 0x14fc6ebc33f0db5 0x1eec46085fd1bb7)) (q (w 0x1bec46685dd0bb6 0x30cc42e86e711b2 0x31ea6eec6fd116a 0x19c46ee88a70d12) (w 0x377e136882a98f7 0x23341708d5b1055 0x31ec37e88b50df6 0x217437388d9067e))))) (q (q (q (q (w 0x11bc2484d5b9866 0x13fc2bc85370996 0xacc07e83010d92 0x2114074829b11ce) (w 0x19c42ec85df1ab6 0x1a4c619885d02ce 0x343c44b8c7b0d2e 0x377445386fd116a)) (q (w 0x356e286897498f7 0x37761ae85b91bbd 0x229c6efc471091d 0x2a1444b850d09ba) (w 0x23542ec8a0b0716 0x1a1434c85dd18f6 0x259a6f0c6f1116a 0x176c50584e3078e))) (q (q (w 0x30cc04e85dd0bb2 0xf1e34c8de118f6 0x22d438388fd1199 0x2304453833f0fd2) (w 0x1a741e386870d12 0x30cc42e8de111b2 0xf1e3398c7b11aa 0xb84415826d1b6d)) (q (w 0x23041e38c3310ba 0x23342ee85db188e 0xc4c4c249678dde 0x259c6f0c8451b6f) (w 0x30cc42e89f3030e 0x266a4b3cc7b11aa 0x229c2428bb918ba 0x20ac33787e9035a)))) (q (q (q (w 0x21742ef82e10572 0x1a5c34a86931866 0x31ec46a869d078e 0x23642ed87bb1182) (w 0x17642ee8a0b12ce 0x27cc0c38de113e6 0x31ec46a8c3310ba 0x1fa668388c08d2f)) (q (w 0x30cc42e82e11a52 0x23641e38c7b11aa 0x22d438388cd12ce 0x16f43f4499b8d2e) (w 0x27cc4cd836d03be 0x1a5c45a8707119a 0x1a4c34a896711b2 0x217463d88d5078e))) (q (q (w 0xdb62ee85db1866 0x2baa1e3cabd1089 0xbb44a146938a6e 0x1a5e4d28a408d2b) (w 0x225a3f4c03b0345 0x47a4b3c1871466 0x5944d9499b81fe 0x190c221846b0fa6)) (q (w 0x22d42ec85db013a 0x217438188d50e1a 0x23c3b449f3919a 0x22042484abd816a) (w 0x40c07f859a9867 0x341e14e82b098f7 0x1b52694c2a105a9 0x161a6f0c5410c0e)))))))) (q (q (q (q (q (q (q (w 0x2fc26f1c55709a6 0x1c7c3d14de58a0e 0x2c455e87269bcf 0x21e4033807100da) (w 0x59c4d94abd813a 0x26cc22186429367 0x233404e85d90bb6 0x22d423386429bd3)) (q (w 0x2742ec85db1bd2 0x190a6f4c9f3119a 0x233404e85d90bb6 0x9c2058b9e9bd7) (w 0x2a40ec81250096 0x15041358073014e 0x15f42bd87d309ce 0x173c6f5844308d6))) (q (q (w 0x1ba446c882b10f2 0x1c0445a89f302ce 0x9e4668de911aa 0x110c6638953114d) (w 0x9c2e586431182 0x2742ee85d90bb6 0x59c37488d91056 0x235438088b513e6)) (q (w 0xdb446888cd1bd2 0x12e07487f8804f 0x225a053c67b16dd 0x49406880a70096) (w 0x281a025c4ff11aa 0x173c6018b9f1336 0x2a62a084e710f2 0x1a4054850b1b91)))) (q (q (q (w 0x14fc453804b00de 0x11ac2be857b0fa6 0x17642ed86430886 0x59c37488d9013a) (w 0x233446a8701116a 0x9e4f98de9004e 0x2ab2025c33b17a5 0x2f6c25940a989b2)) (q (w 0x5644be440b8846 0x9c41588cd84da 0x250c2398a7293e7 0x2bcc539c2ed0d6e) (w 0x17942f18d0f112e 0x196c43c85cf0c6e 0x1a7436a86030c0a 0x9c1b688d10b9a))) (q (q (w 0x76c0398b84955b 0x173c28389430436 0x37245b7c3ff10f2 0x18a435c86bb05da) (w 0x1b543028603155a 0x1c1446a869d0cb6 0x173445a89f310ba 0x20ac013836d11a2)) (q (w 0x255c08c81da955b 0x164c453838b030e 0x17642ed8cc70b22 0x343c44b8b858bba) (w 0x250c1858ce69bd3 0x1a0442280e909d2 0x181430188971bd2 0x18d468785e50bc6))))) (q (q (q (q (w 0x173443c85cf0c6e 0x37a61b688d1004e 0x37ae3828af311a9 0x32e26f6c8b510ba) (w 0x1ce4015811901d2 0x250c38f8bf109d2 0x30ca65cc8790b9e 0x764038806d0232)) (q (w 0x179435b8cb9047a 0x173c36982ed0c66 0x234401385cd10f2 0x11c42a34c3386da) (w 0xbbc13b87970ca2 0x139c5b7877f0e9e 0x2cb430286290d72 0x173c2df8ded1866))) (q (q (w 0x37a4212869d10f2 0x217438288d51182 0xdb446885cd116a 0xa8c3284de9804e) (w 0x2ab46f48dc89bdf 0x37b2556c82b13e6 0x217438288d51866 0x2af2619c425116a)) (q (w 0x114c05987910072 0x76c03380730fa6 0x30cc44b8da7030e 0x349c2f18443084a) (w 0x17f458e8acb1246 0x235434e809d155a 0x22d44f9885d0e0a 0x9c1b688d10b9a)))) (q (q (q (w 0x1a523c8c1551056 0x1ae435d85070a2e 0x196c36a86030c56 0x1a5634e88790b9e) (w 0x250c556c0e309d1 0x21e42e782ed157b 0x18ac09c86b89867 0x1a745798c33165a)) (q (w 0x235412d82630d2a 0x9c45a885d0e0a 0x37b666488a69bd3 0x1ae26f8c5db0a8a) (w 0x37d62f18df38a2e 0x1a7434a8df11bd2 0x22d442e870511aa 0x2304013826304b6))) (q (q (w 0x30cc5794de99b92 0x217438288d51867 0x9c131825b116a 0x37e62148ae49bef) (w 0x2b2c69385fd1bee 0x217438288d50d3a 0xdb446885cd116a 0x139c6a44df7804e)) (q (w 0x37ee43c85cf12ea 0x1dec0d683a70b5d 0x37ec17687531906 0x61c4af88790b9e) (w 0x225c6d38df91056 0x349c31885e31bee 0x1a746f485fd1596 0x27cc42e870511aa)))))) (q (q (q (q (q (w 0xdb446885cd116a 0x20ac3c8826304b6 0x4e435d4de9804e 0x1e446f4862f0d72) (w 0x217438288d50d3a 0x1e4601388b513e6 0x173c2f28a731bd5 0x180c302865b10f2)) (q (w 0x1c1446a869d0daa 0xbb45b74a73804e 0x173435c86bb0c6e 0x2dbe1b688d1004e) (w 0x180c5b785e314e5 0x1a7432d86d50c0a 0x29ce013870511aa 0x2af25b7cdeb1169))) (q (q (w 0x18145b786b716ea 0x173c31b86350bca 0x173438288d510f2 0x29cc1b688d1004e) (w 0x114a6f4c8b510ba 0x173c55e4deb80e6 0x2dbc176834510f2 0x23542f28629165a)) (q (w 0x9c45a885d0e0a 0x2dbe28d86b8957b 0x235434e8de9157a 0x22d442e8a730e0a) (w 0x10943018634957b 0x37a46fa8abc9bd3 0x1c1446a869d14e6 0x23442e688b510ba)))) (q (q (q (w 0x27cc6e4802706da 0x35c38d4a739056 0x6bc27f8b5f091e 0x11a405484d90c96) (w 0x229c46085a90b5e 0x30cc2a284291be2 0x21e431585e3165a 0x14dc13787d302e2)) (q (w 0x2354131825b0d2a 0x23442e6885d0e0a 0x2e6c5b7802706da 0x217438288d50d3a) (w 0x1c43924171916a 0x5c46e441af824a 0x20ac4f9879114e6 0x76c02381d482e3))) (q (q (w 0x273c10e8dd90d2b 0x1504529844b0ffa 0x56c5a28b9b14d6 0x9c2e688790b9e) (w 0x5c23c8c36d11a2 0x1f4e0b8857b02b6 0x27ce52081ab140d 0x191c36b834305b2)) (q (w 0x44c06b80e70c9e 0x173c2b88495091e 0x10242be4a7390f2 0x15045f5840714e6) (w 0x18ac31787d30a76 0x21e43c8825b04c6 0x9c41585cd02e2 0x21123c8c36d11a2))))) (q (q (q (q (w 0x1c5c56c8649121a 0x13fc31486c90daa 0x8342ef85790af6 0x9c36586270bb2) (w 0x56c33d836d0ada 0x13fc3c747d391aa 0x51a55ec57d14e7 0x3454110821f01a2)) (q (w 0x112c2b787fd09aa 0x14ec0ad8879157a 0x14fc453847d0a82 0x1e4444b80270fa6) (w 0x19e45c2422182e2 0x2c744608a6b11aa 0x9c1b688d10b9a 0x1e4429f8dec8f23))) (q (q (w 0x17342ed8b1d1182 0x1e461b688d1004e 0x1b5435186a51285 0x173c22584450c5a) (w 0x56c2bd47d390f2 0x1e44131825b0fa6 0x332446047d3804e 0x17342ed86310bfa)) (q (w 0x2d7e1b688d1004e 0x250c619c34317a5 0x229c5af844b0c5a 0x14ec2a0853f16bf) (w 0x1e4412d82630fa6 0x1e4601388790b9e 0xadc55381890ea5 0x384324829d15f2)))) (q (q (q (w 0x2b64422890d1686 0x13fc36487170602 0x8342ef85790af6 0x189c43c85d90b9e) (w 0xdb4013856d0d96 0x1e4444b815b0cf6 0x2e2c46047d391aa 0x98c5af490d963a)) (q (w 0x14fc453890d04b6 0x1f4c29b853b0a82 0x173c1108791112e 0x20ac2e6817110f2) (w 0x8861b688d1004e 0x1e4636586b50e1d 0x243631387d38ada 0x25d2553c36d004e))) (q (q (w 0x145435c4a7394e6 0x5c4553822096bf 0x88637588d882e3 0x1a346c34aa782e2) (w 0x2fce5f9882a9b0f 0xba45f98b851181 0xc0418988450d02 0xcdc42e836106ba)) (q (w 0x356445383f70df2 0x5c446c86271b0e 0x2a9c46a882b0b9a 0x2e161b688d1004e) (w 0x9b46c3c6f910b9 0x5c446c8b851bb3 0x2c225c2c0271056 0x6b41d28071164a))))))) (q (q (q (q (q (q (w 0x1a2c4608a1b1b66 0x37a623888790b9e 0x41c65c8bc705b5 0x18d421685e30bca) (w 0xcdc1ae83070d6e 0x234441580270b9a 0x1b9419b836106da 0x177c31a842d1bd2)) (q (w 0x178c0b888d90bb6 0x2344013882b0b9a 0x2de26f6c53706da 0xc1c4828cb90232) (w 0xcdc1b0835d0d6e 0x37b42128de90dca 0x5c446c85db0bbe 0x20ac2e685e30bca))) (q (q (w 0x14dc1b688d1004e 0x2e140b888d91b0e 0x23025bccaa711aa 0x1a041748bf300fa) (w 0xd741808313108a 0xfdc37c833710ba 0x176c5bc88a70d1a 0xdb40b888d90c4e)) (q (w 0x37640138aa711aa 0x9c0b888d91056 0x2de623c8a0680fb 0xcdc2ed85df03b9) (w 0x2304083897283bb 0xfda0eec1dd0d16 0x77445383f78d1a 0x217414a81dd866e)))) (q (q (q (w 0x1be40b888d91056 0x369a5c2c17111b2 0x20ac34588c11852 0xcdc14a885c97e7) (w 0x14dc5f986e50df2 0x225c2ed85df170a 0x17340b888d900fa 0xdb446880271056)) (q (w 0xb6c0d688c080fb 0x20ac6ec807c970b 0x1f6013817111b2 0x20ac0b881dd11b1) (w 0x1be442e8295116a 0x9b40b888d9116a 0x236441586f910ba 0x77601388b502e2))) (q (q (w 0x281c3248cb11481 0x1c40368b2505b2 0xce46d98107035a 0x1a2c42e88a71182) (w 0x91437286f90d1a 0x173c2ed85df066e 0x14dc0b888d910f2 0x20ac2e6863303ba)) (q (w 0x22d455388d500fa 0x1f61b688d1004e 0x77634f84e70d71 0x2e1203ec07d0529) (w 0x361a553c68b020e 0x22d40b888d900fa 0x20ac01388b51bb2 0x229a03ec17111b2))))) (q (q (q (q (w 0x56c03e4b859b9a 0x15ec2818af897e7 0x2b444604c298af2 0x352c1d081a5035a) (w 0x201c10481070972 0x5c446c85dd041e 0x177c19b8b851056 0x2e160b888d90bb6)) (q (w 0x32e60b88dc711b1 0x361e08081050e4d 0x32e45f9cbf317f9 0x2e1403e89c510ba) (w 0x2114341866e970b 0x91410e87509b4f 0xa8457c85ab0c6e 0xb6439287270c9a))) (q (q (w 0x1c403681d5164a 0x14e40838db3035a 0x1a3434588a71182 0x176c2ef83370dca) (w 0x5c446c88790b9e 0x234403e882b0b9a 0x2e1429b802706da 0xd3455386e49b8f)) (q (w 0x2a9e29b85db0bbe 0x229c346834d0dc9 0x271442e8aa71bb3 0x177c5c285371b8e) (w 0x20ac0b888d90bb6 0x2fcc03e4b8580fa 0x2e14136885d1972 0x21725f9c0271056)))) (q (q (q (w 0x20ac5c2826d1972 0x14444a14cb9804e 0xb6432482a10d7a 0x1a2c4608107035a) (w 0x2a9c5b583370dca 0x176c2ef853d0a72 0x217446c88790b9e 0x14dc65c8dd90a6e)) (q (w 0x96c131885d17e6 0x236403e8b8504da 0x176c2ef882b02e2 0xcfc110407d804e) (w 0x88648188b502e3 0x884415c70510b9 0x20aa110c8d5116a 0x20aa553c8d506a6))) (q (q (w 0x8844538aa7052a 0x240a110c8d5116a 0x5c646a882b02e2 0x298c480804d036d) (w 0x2ea42fe87490e86 0x7142e786d90db6 0x9c12e826700fa 0x13637588d906a6)) (q (w 0x20aa553c2171285 0x8840b888a7009a 0x3522026c8d5116a 0x1aec28b85070bca) (w 0x1a7443c85cf12ea 0x11cc2f183e482e3 0xc7424886b90ea6 0xb7442280e91b3a)))))) (q (q (q (q (q (w 0x173c0b8830106ee 0xcdc03e809d10f2 0xd0c1a2869d004e 0x806100897482e3) (w 0xddc16e831f1089 0x33f43b482010602 0x225c23e84d30016 0xcdc03e809d02e2)) (q (w 0x155c1a9885d02de 0x1b5446086030d1e 0x229c45a869d1596 0x236402680271b96) (w 0x229c45a833707ee 0x377442241719b96 0x1fe2100c02711e2 0x80603e82010626))) (q (q (w 0xb5c14c829b1b4d 0x177c23e8a9b01fa 0x1a042cc42218bba 0x348442e47698336) (w 0x99c1ae47f98df2 0x1fe446c482b862e 0x13445a865b170b 0x331c460404d82e2)) (q (w 0x23442ee85db0b8e 0x864318417186da 0x32e60c38a3297e7 0x343c2c989671089) (w 0x17742ec85b90cf2 0x1a3c1f6496780fa 0x23564b388d49b3b 0x23545818d9d1181)))) (q (q (q (w 0x259e6e588a7004e 0xcdc4b38dcd11b1 0x372c45385db0bbe 0x59c1a6885c92cf) (w 0x196c46c8dcf17fa 0x1346e588a712ce 0x1454536404d91aa 0x124023896492cf)) (q (w 0x1da26cec10717fb 0x17642738bf10716 0x1da6026807d0bba 0x369e4538abf11a9) (w 0x37226e3c7490e85 0xffc3184da79b4e 0x225a6e5c5e30d72 0x14dc34782210402))) (q (q (w 0x8061a988d5009a 0x8044608d271709 0x22d401388d506a6 0x8344da42019b4e) (w 0x1e5c6fa874e841b 0xcdc36b86030a8e 0x173c3b4820d06ee 0x9c026809d10f2)) (q (w 0x235434e807d05ba 0xddc1808a72841b 0x23540aa809d066e 0x88434788c0936b) (w 0x83444b89b51a4e 0x554256804d0a6e 0x80442e807d05ba 0x9c46a88b51b4e))))) (q (q (q (q (w 0x26d437c88d8936b 0x80645a820110ba 0x9743158df31285 0x21e42e7876906c2) (w 0x26d646a80271962 0x1a3c4da8221112d 0x1b5c69386031182 0x13429b8bb706a6)) (q (w 0xd4e46a869d004e 0x372445a816f0419 0x12b445a835310ba 0x1522106c2011b4e) (w 0x1d4c44b879f0ed2 0x20ac110830704ba 0xcdc42e835f06c2 0x236434683f70df2))) (q (q (w 0x14dc2e78201041a 0x22d401388d5009a 0x6da100cda7095a 0x34465b420d9b8e) (w 0x235435e82b309fe 0x1a7410083c68443 0x372c4a1435391aa 0xa6c18f8220878f)) (q (w 0xd4c44b84d308fa 0x369c45a88d50d3a 0x1fe2100c201108a 0x80446c83f7066e) (w 0x80646a88b51b4e 0xdb42b6879111a9 0x88610080270c4e 0x5542b88a1506ed)))) (q (q (q (w 0xd4c684811e86a7 0x1b943318653013a 0x236438c82dd0bbe 0x176c02685370442) (w 0x15b4013862706da 0x1f446a86b50402 0x2be42f18630813b 0xd1c3af87670e9e)) (q (w 0xb6450d823d0b4e 0x27432486470d42 0x1a2c38c88c106aa 0x176c2ef83370dca) (w 0x14dc31388790b9e 0x9c46a856d0d6a 0x14f41b6822111b2 0x13410081070a72))) (w 0x6a7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,170161456337575601869779096912309474443270),(2,572010485164728385),(3,1769950938648330244),(5,1040455223477985427),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(19,1925232),(23,62871669684270893737582734),(30,7342691439533838475398),(37,69826370871355),(38,1925214),(50,120960574963860),(59,631423777755100336306609701014),(62,1925288),(78,1058450378184409110),(79,68726725238869),(83,1139531666433941652),(84,1013430876867526816),(124,14228553877),(125,130857387475110),(149,9224227824150620029075),(152,14161494171),(164,7674638251220450508936),(174,35738154827793),(184,129207045595241),(186,1067471872701530248),(187,4685909891720273322016),(188,6308945958),(189,4612122914324513988628),(190,1148554810352263394),(199,1315075283132653572),(200,1315079681447600132),(201,9076874571584802177199),(204,508960089911697440),(209,810742502202318980),(215,122406174390864111850373126),(219,10847144907794660253702),(224,95668787273862),(225,126455515504774),(238,68726725271643),(240,5839044670),(250,103913848479780),(253,1139534415213011092),(256,1925216),(257,1806001728584532012),(261,105565801316527),(262,262474118076930293647676858374),(272,1925247),(287,3355828239),(297,68010157747887788702957702),(298,118761551470739),(315,27112816739),(321,106115422920873),(324,8633945523490613641361),(329,468430990793490473),(330,4362584112),(331,616566079173800146065191190732),(341,12081062043),(349,1004372544080191591),(354,846777897163456660),(359,1121523314164293729),(380,76774980764684476340158606),(381,136903627808952),(382,9076897086833086128283),(402,1342316552),(405,9002880403865561612461),(421,1053948428495978658),(425,1058445425214414911),(436,9003074081739215569064),(438,2040043),(442,4685914399718014181426),(444,80273342496835),(448,138554573168781),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(454,178125984538628),(467,1468220762757849094),(468,1468229558850871302),(477,1040455773166313607),(478,1035945575865442438),(483,1393962651480798132309214627937707184699588652),(495,1513271053555212304),(498,15053020595190753755202),(500,923326993851793540),(502,16510705895),(503,932334193106534532),(505,2150170653798360943369593620054020),(506,986377388634980484),(508,119860593524899),(517,4685981953163004616783),(526,1121517267924459668),(573,14757800630218742456338),(580,981902380739747986),(593,990910679573102740),(597,4161183766),(605,6308945987),(609,617050326306177060),(612,999917878962077846),(615,140202229817479),(628,52232909922324),(663,138553499295956),(666,53332622876737),(709,1121518367436087446),(714,15839297700),(717,21103644531929143014340069997037010948),(728,15101255815),(729,4686036006804967399511),(730,9187586565073077551230),(731,572025879535558743),(732,15772065961),(735,68725181653069),(737,1116968032187777040),(756,1639371844329504812),(757,1639378441399271468),(764,1135039063399170220),(773,69825498636353),(774,13503584177088541343790),(782,1144046262788341966),(783,1144046262788341934),(784,1080995317645164718),(785,1144046262788145326),(786,1144045712428351662),(799,76171514168236915129917576),(810,9076798001593970114583),(811,1022438075987951764),(813,69827377741886),(841,122604070346862),(842,468400752277356551),(843,32038969451239472898433028),(851,15053110685878018850874),(856,1148553160883421371),(864,626472017155209934741513322644),(879,9408938487307757568178),(909,2804215883863232135172),(910,1751936540138848260),(911,1751958533056086060),(912,68725181423666),(913,2147549191),(914,1823994134176776196),(915,1842008532686258180),(916,81919790981188),(917,19948751844240868136501252),(920,3318029),(921,3318031),(923,3318043),(925,3252517),(927,3350821),(928,3186983),(930,3252519),(932,1769972931565568044),(933,14352044320389790793794),(934,5704785973),(935,14499618272979467206722),(936,1819512527466643500),(937,1842030525603495980),(940,3350833),(942,3187007),(950,3219781),(951,3252549),(952,3318085),(954,3252551),(955,3285319),(956,3318087),(958,14794766178158820032578),(959,14942340130748496445506),(960,14610298737421724516418),(961,3187039),(962,3318097),(963,3318111),(967,14765711573),(969,80273342496875),(970,756685010740740136),(973,954843394345042004),(974,864771401797632064),(976,1134987379439861884),(981,1652857348336697348),(982,1143994578694602878),(983,132506252386440),(985,1080944183911415920),(986,963850593599782998),(987,1035908187637710950),(988,1008886589873487968),(989,1121527164602957921),(990,37783101318059662709923844),(994,67),(995,810728206269186100),(1001,1117024657507065953),(1006,123709823819986),(1008,1121520016703504534),(1010,132505581297871),(1012,810742502202318997),(1013,73752813807609391681863740),(1014,15053034108739421585474),(1015,2150098844208105591415719610859524),(1016,69825498636373),(1018,846779546632364201),(1022,37480722203628425615786028),(1024,4464607518428148080678),(1025,35738288988177),(1028,138553499295951),(1030,563012080190726176),(1031,1116972980930379896),(1032,5172638446277990141194655717916862),(1034,6510329941),(1039,9150242661430939549736),(1045,563012080190865453),(1052,1117012568181407864),(1064,1085491219751043205),(1076,9076770979995400183955),(1078,8855473082259450224692),(1080,508942496181780497),(1082,7859141737249454235781),(1085,508963935249268753),(1086,103908211294240),(1088,262468981064678267941168398340),(1090,1108004270019068039),(1092,123314344747336099095494722),(1094,382843355748802580),(1126,69826572197929),(1130,1925244),(1139,46732801212438),(1140,51682885672982),(1141,563009333223923780),(1142,69825297276990),(1143,46733271146546),(1144,5704745013),(1145,1148536666665402575),(1146,468430990793293846),(1147,9999482902),(1148,131401304367238),(1149,5838733332),(1150,572024230469492798),(1151,9002857884217955917972),(1152,8254898198),(1153,6308945982),(1154,50583374045204),(1155,9408839395470833500310),(1156,123709488226454),(1157,972894631594729605),(1158,1116962534965780577),(1159,1040450275138724036),(1160,126456656355462),(1161,1067452076055724084),(1162,139104931807296),(1163,136897519943744),(1164,977380083239649332),(1165,977386680309416000),(1166,136897654390848),(1167,12950091770787864870978),(1168,65288635762665729982890036),(1169,4464621033075656753200),(1170,1139544862318411972),(1171,1108012517094514854),(1172,1040450275608510614),(1173,222655533981702),(1174,572017632124526614),(1175,9003024536647971258573),(1176,999917878961684615),(1177,69827176415297),(1178,1148541614467235975),(1179,9113790554088039424148),(1180,8633945523490613698722),(1181,3557064724),(1182,42041906573270440252408935167459459104),(1183,136905774579798),(1184,139104663273524),(1185,262470492037476332793191841836),(1186,139104663568436),(1187,9002970478057333629075),(1188,1121523315103932585),(1189,968383332164452484),(1190,3579051173861910544396),(1191,563003285440045109),(1192,118761014739080),(1193,572010484829126688),(1194,101166412488840),(1195,47834460618772),(1196,69825498669118),(1197,9335052421375286984858),(1198,2150190453584585897409895756611588),(1199,468430988847120391),(1200,4612122900578739322892),(1201,68727664812085),(1202,47833453740054),(1203,8389402718),(1204,1098997070630109332),(1205,508942496181854240),(1206,572019279445434400),(1207,134155586535533),(1208,88515048603696),(1209,463922444504473622),(1210,69827377725500),(1211,1099002567919771844),(1212,134155586904269),(1213,1085498365838753873),(1214,69823350833184),(1215,69823350849574),(1216,136905708208312),(1217,572025878327337013),(1218,4026966052),(1219,9003029011654390005852),(1220,15168348324),(1221,74357940935341590908985522),(1222,5839044627),(1223,68723033915428),(1224,68725651243059),(1225,45633759518740),(1226,572010484829143110),(1227,2271904730338006202848682145497134),(1228,69825297129494),(1229,2147647507),(1230,4685941425713019625513),(1231,53330676457520),(1232,4161183782),(1233,752191854459879465),(1234,218257487486980),(1235,134156258132037),(1236,76171329727822176865321156),(1237,76171182140342292813521032),(1238,9335106447525834768546),(1239,1067415241073754160),(1240,12818202662),(1241,68725986951233),(1243,11207589910),(1244,130857387212871),(1245,4094124070),(1246,1139544861311606980),(1247,495453140528119846),(1248,76473634987712128386293907),(1249,579414276066963901516975718545),(1250,53330676531248),(1251,137997098778716),(1252,130300517498972),(1253,9003074081733309276242),(1254,53332153114644),(1255,32039854985043497856811012),(1256,1472713363241877508),(1257,69827377856604),(1258,69823350874150),(1259,42041825443638678169279933591151755396),(1260,50583239802933),(1261,53332018872373),(1262,8523227183),(1263,508942496047636512),(1264,468430989384081446),(1265,5838635016),(1266,414377898519330836),(1267,563000536660975669),(1268,53330676531260),(1269,563003284097843253),(1270,5838979110),(1271,11207688214),(1272,1148555905367113890),(1273,2150098843603384418182525842767876),(1274,6308945990),(1275,69825498636358),(1276,3557081110),(1277,1121515615501844520),(1278,563017031214399533),(1279,3557031944),(1280,38388007008284184792236081),(1281,508960090515308561),(1282,114905475416096),(1283,1787965337157812228),(1284,2576168110887181895000463889670188),(1285,136905037201604),(1286,6510256210),(1287,69824558932006),(1288,16711868600),(1289,9003029011654389760085),(1291,572019281593114665),(1292,22542136033297),(1293,5839142982),(1294,5839167558),(1295,5839003668),(1296,10133946406),(1297,74357940935341591244529842),(1298,29139205685253),(1299,10133700628),(1300,563017029805252677),(1301,277331515939624790701357154348),(1302,9076838537839242789014),(1303,68725651431484),(1304,8634116660276118233255),(1305,5704687652),(1306,50583239688245),(1307,53332488618001),(1308,50583239565348),(1309,67623992074260),(1310,4026966036),(1311,563003285440167968),(1312,1783483730447679532),(1313,51682885648403),(1314,9408965512754617892927),(1315,563009333223923732),(1316,8633945525140149616802),(1317,563000536661000252),(1318,136897654390896),(1319,76473634987712128721838227),(1320,382843355278901268),(1321,53332018855968),(1322,6510256196),(1323,46732801359908),(1324,311992929976338370547801489474),(1325,5704515592),(1326,6510256136),(1327,22542136016913),(1328,139103388934308),(1329,69825297104934),(1330,53332018872340),(1331,13355376725),(1332,124259109470341),(1333,53332622876704),(1334,6510329948),(1335,122602056810528),(1336,563003286044188704),(1338,9408965512754617868478),(1339,1148553160883396798),(1340,1112492474403037348),(1341,5839044646),(1342,4169464113549619372064),(1343,69827377766453),(1344,7859209291242790887558),(1345,53330676514864),(1346,136905708183736),(1347,563000534983155732),(1348,572010485164728352),(1349,1067415241476603952),(1350,8389140533),(1351,1024053),(1352,8389042226),(1353,604181237950603219490953248902),(1354,9371909852130196578344),(1355,508942496047562769),(1356,999887088206897294),(1357,9076811516241478590614),(1358,563017031214342189),(1359,311992929939422362203222278210),(1360,62128917282833),(1361,959367887847833733),(1362,130300517253180),(1363,2150158270771006118243477641109550),(1364,9002984003701568995476),(1365,90713736257556),(1366,6376087637),(1367,1099002567651270820),(1368,134155586871460),(1369,5839167553),(1370,972891881876004997),(1371,4362567728),(1372,8389140528),(1373,9408947481861890392214),(1374,968391024383229984),(1375,8389320789),(1376,1144046262788087982),(1377,1121531563521876152),(1378,4058752127208035762198),(1379,68725181661204),(1380,7674638264415596716168),(1381,572024230469492830),(1382,135255434125478),(1383,136904701427878),(1384,631419243840446821342454792354),(1385,74357239914028594649227462),(1386,1040455223679320279),(1387,9408839397120100843670),(1388,869298644079460476),(1389,9002857885867424759829),(1390,8389304402),(1391,495453140528414761),(1392,314470321470415540720478142508),(1393,468430991934144519),(1394,495453140528185385),(1395,572019281995808809),(1396,554003234286264390),(1397,69827377872990),(1398,76473265944736015861588117),(1399,136904701575352),(1400,1108012517093335079),(1401,69827377668156),(1402,846777897163235461),(1403,1108012517093662791),(1404,123314603042287727034376258),(1405,9408924972110560551080),(1406,8855473099851636269140),(1407,1035945576267300947),(1408,1108012517093875847),(1409,572025879736934494),(1410,1022420481855627428),(1411,140203236073607),(1412,20771337580031890127038055711911231492),(1413,1022418282630906004),(1414,130303671771268),(1415,1148548762367180966),(1416,8302021240249378193558),(1417,9408852906269715513494),(1418,9372026932528314458153),(1419,936845490254913671),(1420,1040450275138142343),(1421,9408852906269715611798),(1422,4685981960860727042096),(1423,1080943079768596521),(1424,1071978770998018193),(1425,14228299911),(1426,5838782483),(1427,9335106449725394895010),(1428,135255904018630),(1429,8855301925678172479529),(1430,69827377872958),(1431,972891881875767367),(1432,2147549189),(1433,3837206520499141869576),(1434,62129588469808),(1435,563017029335531597),(1436,1315079681783144452),(1437,490942942623146004),(1438,507923),(1439,81919321194564),(1440,53332421550148),(1441,69825498669088),(1442,572010485097603104),(1443,122604069830694),(1444,2147663891),(1445,468430992672604201),(1446,8302025743848535875744),(1447,7969930302377627287687),(1448,1139529467276443853),(1449,1117015317564457080),(1450,1747425245675167748),(1451,981897982156210240),(1452,9076798002144061571095),(1453,27490542338055),(1454,1144034165945630846),(1455,68727664902241),(1456,572019282063188035),(1457,508960090381459488),(1458,62129588469840),(1459,122060287959175),(1460,16912310332),(1461,38085074315869460290191404),(1462,8389484636),(1463,68727664902229),(1464,972895730905170070),(1465,68725651284027),(1466,8389361723),(1467,9408965508355497582782),(1468,14647106653327127003140),(1469,1117010915222388856),(1470,69827176046639),(1471,118761551200403),(1472,69825296998447),(1473,9999482888),(1475,277330608654923736974124138512),(1476,72539681652918763341316112),(1477,127008492937429),(1478,1108007568553975958),(1479,972894631460651144),(1480,3288719382),(1481,1134986277444886544),(1482,68725651152941),(1483,1004420927289540672),(1484,468430992672219143),(1485,46731995906053),(1486,3837386691975785865248),(1487,262470492037476332790708486148),(1488,68177237663808),(1489,3837206516650515554312),(1490,8523702366),(1491,69825297104955),(1492,69825297129531),(1493,69277554925632),(1494,1148557009307435072),(1495,69277554966592),(1496,77078245480481981489201327),(1497,130857386623063),(1498,572024229395554336),(1499,572025876515348512),(1500,108312969494662),(1501,2751725575),(1502,3837107435808439205893),(1503,9408852905719624155286),(1504,127008023158934),(1505,225202523840102409),(1506,76170185763930494244798588),(1507,508963937866604583),(1508,999917878962077719),(1509,972895727079120967),(1510,972895730300346391),(1511,972895723387936791),(1512,9371815281487770419216),(1513,69826370846779),(1514,623995532539951399431013286036),(1515,4949442797771027124376360593703044),(1516,70730204196258027511496836),(1517,572019281391935567),(1518,15053047628335000698926),(1519,12064648055249806393410),(1520,68725651497020),(1521,9408947495606859612326),(1522,14905446628855839596585),(1523,571992890025566240),(1524,981902380337037398),(1525,2515298598550982996049172416266306),(1526,9408947493957323702462),(1527,21103644601263457654040081686669410348),(1528,50583642480708),(1529,4169459613797343174701),(1530,999917878961037335),(1531,1040450275608494216),(1532,1117025213370474616),(1533,563017029805154349),(1534,47830232276999),(1535,68727664812097),(1536,122408425186410819356295234),(1537,119688342092277903713206338),(1538,1004420928631717972),(1539,35738154803217),(1540,131400163115070),(1541,1004420928095387712),(1542,436899746557460497),(1543,9076798001593969074199),(1544,74357461301979076122427542),(1545,1080983771162443888),(1546,999917878961578119),(1547,118211795656837),(1548,562985690770808864),(1549,1040453574210543639),(1550,1108004270019068111),(1551,972891332254245000),(1552,9076838540037124849798),(1553,18777597050402363529304283675741339692),(1554,118761216065669),(1555,73752444949314404689027219),(1556,1010196855158174857030877593632),(1557,69823350931504),(1558,69823657410009289765077124),(1559,1144046262788169902),(1560,14227832899),(1561,8523726907),(1562,1468220762757849127),(1563,4132561606656395673604),(1564,277331515423093440838376136765),(1565,56628204453895),(1566,2150190453584585924434242635448324),(1567,468430992672694351),(1568,7674638256168252850309),(1569,7969952820925654245509),(1570,1148538315999994054),(1571,1148554810150936802),(1572,563017030878896181),(1573,66800826099900788803485832),(1574,1035950524204638342),(1575,9187451443338951557268),(1576,9335065929974743072916),(1577,13154680941),(1578,132504910069924),(1579,972894631594852500),(1580,4169450606599229276177),(1581,572019281996005438),(1582,118761685311583),(1583,108864805601361),(1584,16577495204),(1585,9003002020299101733012),(1586,1099010815397634221),(1587,69826371084375),(1588,134156258173092),(1589,136905037242564),(1590,9076770979996407218326),(1591,123709823819924),(1592,136903963353236),(1593,7859128219301800099880),(1594,136905171460193),(1595,69826370846742),(1596,30830486412040401280090116),(1597,2576128482901506715617684325851140),(1598,69827377668149),(1599,563003285842878496),(1600,563000535318634528),(1601,2576128491667288936085707345477676),(1602,712771),(1603,5704802357),(1604,118761551691974),(1605,9335043411976606335181),(1606,8389304373),(1607,9224480056519031406770),(1608,1126036811544150194),(1609,491573),(1610,532533),(1611,9003002018649834406021),(1612,9187469459386929922181),(1613,6509740052),(1614,6510256150),(1615,69827377668161),(1616,6510313552),(1617,8228220748206714683528),(1618,73751743860435318383739014),(1619,3557031958),(1620,6509994006),(1621,53330676203540),(1622,572019279445360657),(1623,67076786634805),(1624,563017031214440493),(1625,136904700715105),(1626,69827377725505),(1627,990910679573217428),(1628,11073658933),(1629,549711876332749477534313398420),(1630,1108005919353659542),(1631,8302034753247350751377),(1632,1108016365720846543),(1633,140203236540623),(1634,17114652879),(1635,130857387704535),(1636,15973802199),(1637,46733606690866),(1638,828761848581095571),(1639,950367285595668612),(1640,57181517406249),(1641,9076798003793396162710),(1642,1040450275608395912),(1643,1787953244006555652),(1644,15503892644),(1645,15839436964),(1646,508960088569397265),(1647,81920126361622),(1648,5704515606),(1649,5704785942),(1650,9076770979996205965462),(1651,46733271195701),(1652,14227628085),(1653,69823350931488),(1654,6510272532),(1655,9002984002601856114836),(1656,292768063391268881),(1657,69827377741889),(1658,134155922342052),(1659,122604070346817),(1660,572024230469492801),(1661,8302007727800557535380),(1662,9076798002144061571207),(1663,1121518367436087431),(1664,1121524965579612328),(1665,9076798001593970114695),(1666,1139544862318411940),(1667,32989308690468),(1668,9002839869819446435861),(1669,12080816263),(1670,5838979125),(1671,1925333),(1672,5838733320),(1673,572025878663061569),(1674,118761551708308),(1675,139102651064525),(1676,9002997515050206584980),(1677,118761685901447),(1678,999917329072046230),(1679,4362584124),(1680,8389140542),(1681,53332622811168),(1682,8302034753247350726816),(1683,572025879736934462),(1684,4161232934),(1685,69823350874134),(1686,1135039063399170237),(1687,4169459613797343305769),(1688,105565532782645),(1689,121502545084448),(1690,134156258009284),(1691,103908211408928),(1692,134156258173124),(1693,972885278161862676),(1694,1085491219751534728),(1695,9335065929974743187652),(1696,9335178535360133562461),(1697,810740302977540228),(1698,7674714826158011154568),(1699,140203907670231),(1700,314468809833471633322033012780),(1701,51682885287958),(1702,981901280825409620),(1703,1144046262788145329),(1704,1121512863770214484),(1705,1148548762367180998),(1706,218258158952452),(1707,252559716987521837668862312452),(1708,6308946005),(1709,572025878663045180),(1710,563003285440069692),(1711,1053966022494265479),(1712,963887429252333654),(1713,9003029034199143522468),(1714,563000534513369133),(1715,131957436235919),(1716,47834259144711),(1717,1468229559052197894),(1718,262463237744553761983627837444),(1719,1085498366040055973),(1720,1319590975911280644),(1721,6493907013966452818001),(1722,15838257189),(1723,163426221028544491710826299398),(1724,136905774579814),(1725,1008926177124515936),(1726,262470492037476332790507159556),(1727,14905446628855973748768),(1728,9194176532),(1729,68725987065921),(1730,4362256404),(1731,1842020080779714564),(1732,495453140527923222),(1733,9002961468658854166676),(1734,495453140527947798),(1735,69825901010991),(1736,8154433770812364849288),(1737,139103388999853),(1738,14430150804),(1739,14295916708),(1740,73752444949314405293146245),(1741,626473226744648405331644784657),(1742,5838544903),(1743,4686022496006420889679),(1744,119687567288493311217205314),(1745,69827377856572),(1746,8117526774614708363397),(1748,563003285440184340),(1749,572025878663061566),(1750,1108016365720846471),(1751,1058444877002416225),(1752,262474119257666047147430658054),(1753,468430989316923400),(1754,2576168108166508387948204992708652),(1755,68723839246372),(1756,53332018855953),(1757,20771479616327491572077834781940203566),(1758,46732801130504),(1759,56628405936150),(1760,56630687735849),(1761,107761266991175),(1762,572018181947047958),(1765,4612235519711716900941),(1768,990909030102990870),(1769,468400752277372945),(1770,69827377504304),(1771,69826371108929),(1772,77078245444455383493517398),(1773,572017632325853249),(1775,50583374045252),(1776,572024229798355023),(1777,8302025743299115614368),(1778,68725584339012),(1779,1643872141999194156),(1781,101553310987325458780332041),(1783,67076786634771)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596744,get4 s2596744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169c0d98cb1078d 0x2b441a688c110ba 0xe8404e82a1034a 0x78448082d705b6) (w 0x14f429c810706a6 0x173c10788070412 0x80402688790bba 0x88446c802711aa)) (q (w 0x1b941a68718813b 0x236404e88a70d1a 0x189c2ed85df0442 0x15b435a804d0a6e) (w 0xdb401388d50402 0xd0419d8750813b 0x83e53f88d48413 0x2dac51e80d50005))) (q (q (w 0xd5443c85cf153a 0x1ad42b686270e32 0xb640da823d0a7a 0x1a3445381070536) (w 0xcdc372868b1182 0x176c2ef804d0a6e 0x274422820f11b2 0x8041b6802711aa)) (q (w 0x1d242888d648007 0x1a841a3875f0e9e 0x14e416c823d0006 0xd5414d81070a7a) (w 0x1b943468719114e 0x177c19b820f11b2 0x189c43c85cf0bb6 0x15b435a804d0a6e)))) (q (q (q (w 0xdb401388d50402 0x36ba001c09d108a 0x83e10088d5013a 0x83c46c8d0d1bb1) (w 0x211400189eb10ba 0x176c2ef8201013a 0xe46a804d0a6e 0xfb44ab8653134d)) (q (w 0x343c453889701d2 0x23042dc884502e2 0x17742ec80030b8e 0xdb4468802700fa) (w 0x17f457488fc8007 0x1362388b36804f 0x16aa03ec3c30b29 0x17f4565809d8c8a))) (q (q (w 0x8062888c0c82e3 0x2902107c10b140d 0x6d4571422199ae 0x8f412285aa86a7) (w 0x26840e382b086db 0x143435e41c786ba 0xfb622183ce878f 0x276a1fbc16919e1)) (q (w 0x52a2dccccb0c9e 0x6944d045cf80ba 0x1b408281208bb3 0x10b421286348bb7) (w 0x177e0b188708bbb 0x35aa3b3c02d03b5 0xe9425b476993a2 0x2baa3c8cd870e4e))))) (q (q (q (q (w 0x1514259879f8856 0x10ec04783bc8ff3 0x20ca403c3d10162 0x141c5f048458dea) (w 0x21c6036812090bb 0x1b425b805103ad 0x1d7c1a34879820a 0x229e35086ba912f)) (q (w 0x232a45ac37b0e35 0x11a41e848c18c62 0x15c44e788b30fa2 0x10a4033807100e6) (w 0x12dc090811f0742 0xe2c1bd8405020e 0x11c4248849309d2 0xff42be47d19ab2))) (q (q (w 0x23562d2865091a3 0x76246cc33f0dad 0x1f424d3c1d71672 0x9438d47d181c6) (w 0x10a401289ce936b 0x4924e8c4b70242 0x13a44e849eb804a 0x1244249840511d2)) (q (w 0x285608389d188e2 0x31dc539c5a705b5 0x1e5c2a5833f15c7 0x2ce6214800718f2) (w 0xf32173c2e706ed 0x302407d4b8588ce 0x8f40c881d497c3 0x229e18388a69813)))) (q (q (q (w 0x1d9a606c26d1669 0x845de4767804a 0x8401481da977b 0x175c2ea86509997) (w 0x108c215863099af 0x62418782b699e3 0x2e9e1a18ba69a1f 0x35ae14d81890b35)) (q (w 0x1b626d3c5f50b31 0x354a352c6a505da 0x19426d7c60f0b1a 0x96c520427784ee) (w 0x17b42ca4dc784c6 0x341e1858d069b93 0x124424984050e35 0x3bc0c6893a9b9b))) (q (q (w 0xb5417a86509b9f 0x376632486b885eb 0x215a555c3011555 0x37a63808ddd8e06) (w 0x16aa6a1c0391a85 0x1c1445e4ded92ba 0x1bb437588569be3 0x37cc6f888649be7)) (q (w 0x2f608480bc9beb 0x2f8e345858d17c5 0x37de41f8701108d 0x9de36685fd04ed) (w 0x211a366c7710e79 0x37e6426884117c6 0xea26fdc26d0c6d 0x6945f14dfd835a)))))) (q (q (q (q (q (w 0x244c33c8d389bff 0xc10849139082 0xd2e001834a8423 0x26a231fc0030c7d) (w 0xc52449a98006 0x2c9e0018b269493 0x3a4d6c0031359 0xc144400f8006)) (q (w 0x5600180148513 0x2f6200cc0030031 0xc4e14bd98006 0x24e600189389387) (w 0x357a680c0031a01 0xc5184d5f8006 0xbd615082f48007 0x20d4518c6ed1099))) (q (q (w 0xb4616886509c03 0x642701cb6d11a5 0x95c1bb4e05843a 0x381e00787c686ef) (w 0x2db2704c42914b1 0xcf43a84e0b8a36 0x35fc1b083171c1b 0x1140ec4e0f97ca)) (q (w 0x384e00c87a09c23 0x117c22b8d5f001e 0x117c22b8b5c9c2b 0x6400a87b69c2f) (w 0x1bdc45b4e19801e 0x547034e1b8df2 0x17c42c94e078032 0x17c42ca4e1d832e)))) (q (q (q (w 0xc043f54e1f832e 0x3c00c87948fd7 0x388e1a882109c43 0x1afa49bc653126d) (w 0x547094e258626 0xc3c3a84e13801e 0x3b44254e278606 0x1a2c1a88bb09c53)) (q (w 0x2ec6183835e86a3 0x1a04715c19b19e9 0x41c07189d09c5b 0x1a6034812293a3) (w 0x9f613e82870421 0x15ec143c06707d9 0xb46e643ed824a 0x38be20883d09b9b))) (q (q (w 0xad2718c69f09dd 0x38826e6c4931b9a 0x9741b04e21802a 0x8f40db4e33867a) (w 0x361c21183e49c6b 0x39c2bd8b451a46 0x44e1be853f0226 0x38de07187c51429)) (q (w 0x66c141893903e1 0x35c07387269c73 0xdee1bd89ce9c77 0x18ca4e7c6050dad) (w 0x86c0c74e3d8c0a 0x390619b83769c7f 0x232c18083771669 0x5bc382870d16d2))))) (q (q (q (q (w 0xcfc459885b05ba 0x1b5436b853f066e 0x38dc41485d30bae 0xdde71b88430fa2) (w 0x1c6a5b4cd090925 0x1e0c3c4471b8056 0x9c42b784530a96 0x1ba44658b350c62)) (q (w 0xf8c1ee83e10ba2 0x24143c1c8d70ba6 0x19f45b4871b0f13 0x21dc1ee8abf11a6) (w 0xddc42187d11052 0x175c32882a30532 0x1c6e2388e370baa 0x278a482c68116d1))) (q (q (w 0x175c2e886b9091a 0x26b456d4b699c6e 0x19f43c183510922 0x22fc5b488d30d52) (w 0x42c25b83a50092 0xddc46b88050e36 0x194414c89050a6e 0x1f4441485d50bae)) (q (w 0x1c6e71b884308e2 0xddc38d8e0b1755 0x1a0447f471b9c6e 0x9459c478381a2) (w 0x1e0c24981211b3a 0x1aec35c83010a1a 0x216c43b83e30ba2 0x210c50e810705ba)))) (q (q (q (w 0xa8c14c87d11052 0x11c42eb871b0ca2 0x1e223c1ce370baa 0xddc3c188d301c6) (w 0x210c38d82dd10b6 0x356471b87d11052 0x175c2388cae86ef 0xdde1bb8e370baa)) (q (w 0x16f238dc29b19ad 0xe0402047839582 0x23a408984b28f13 0x1434544411388e2) (w 0x23fe6b3814e8fa3 0x2b2c36a8cb31081 0x2a260cb8a60920b 0x152a56dc6130b79))) (q (q (w 0x156441c454b8852 0x4b6096825296d3 0x2832129c5fd15d1 0x2eae45c8ae988e2) (w 0x1fd45828a610421 0x7b40f88249135a 0x32be5038da08feb 0x1fd60cd89550fe9)) (q (w 0x1a62659c05118f1 0x35246da4d098d0e 0x390e6ce81229c17 0x391629e83a30971) (w 0x391e42c86f31191 0x39262c983911a59 0x1c1c32f8a790b2e 0x2b0e0cd86771586))))))) (q (q (q (q (q (q (w 0x163471583c90c7d 0x6cc2d5463f8cee 0x178c6dd4e4b8c02 0x39360838caa9b77) (w 0x377a561c6fd1585 0x1842e74ddf8a1a 0x393e023872a8b9f 0x394631b84270c65)) (q (w 0x124a729c15511f5 0xe442ca4e55804a 0x66c53c4e578bde 0x8440018ada9cb3) (w 0x14842948e069cb7 0xc4c51d8c489cbb 0x38f612e8e3c9477 0xf4c1eb84310779))) (q (q (w 0x39862fd80fa9cbf 0x398e0a88d670dc9 0x39960ce83970b29 0x1e260ce83970f12) (w 0x32ca733c02d1119 0x12dc47482d90852 0x9240e14cb388e2 0x1e2604087889cd3)) (q (w 0x39ae28b85071285 0x17a2736c23d16d5 0x58c54b4de79bce 0x19c1d083d09cdf) (w 0x39ce1ac88fa9ce3 0x35f273ac31d1cd9 0x39826bec3a50746 0x1a8c5654e778742)))) (q (q (q (w 0x2c273dc5431cf3 0xc3c0c74e7d8126 0x84273fc2b3056a 0x9ec1084e818122) (w 0x9c462c427b850a 0x383619c8e0c98b3 0xada54bca970fad 0x6346b54e838046)) (q (w 0x28660b28a189ad7 0x297a742ce3b1111 0x116c1e84e8782ca 0x3a2e30880fa9d13) (w 0x245435a87f11239 0x8a611481a2922b 0x165a48ec71b1085 0x1702746c3970342))) (q (q (w 0x19e46824e8f80be 0x3a460bf81851a0b 0x25564aa893903dd 0x3a4e41985cd11bd) (w 0x3a5642385cd1031 0x2a2449c800303d1 0x3a5e2c682830336 0x2dc075804f0ed1)) (q (w 0x12444ca88e90aee 0x1da6287853f08e2 0x23a641385cd1185 0x26561cb819d19e9) (w 0x170274cc1ad02e1 0x1cc19247838f06 0x13fc36189ca9d37 0x24543828baa9397))))) (q (q (q (q (w 0x3a46748880a9757 0x14642484e9d8b9a 0x28cc71f88f09d3f 0xb7474b88c89c7f) (w 0x321448e8a149d43 0x171c750491d88e2 0x22cc4e84a1591be 0x1c146ac8c850a7e)) (q (w 0x2476074891c93a3 0x3a4c40b8a15109a 0x1bb43818bab06ee 0xeb474549d193a2) (w 0x274448e8834942b 0x2eae07e8152923b 0x1da24dec3911379 0x1ad45d78de9109e))) (q (q (w 0xddc2e585cd10be 0x1da648a89d110c2 0x189c5d787f11bd1 0xa646594c858d6a) (w 0x34406b80e7059a 0xe2c362810712ae 0x66c2c68e2b0b26 0x321442f85c710b2)) (q (w 0x247433e87691036 0x2744430884f06ee 0xa045644769922a 0x24563088cc08503) (w 0x164a48ec0090345 0x39da111c3690446 0xcec5704957834a 0x388a4e8c6d90daa)))) (q (q (q (w 0x116c055434f869e 0x111e223857a9593 0x389a570c1630249 0x15847104c858e4a) (w 0x330620087fc9967 0xcca711c06d0245 0xc4455b42f785ee 0x2ade2ff8c228667)) (q (w 0x1222611c1890561 0x2b52067c0cf09f6 0x157456b448989b2 0x2b562e68c0c89f7) (w 0x220256bc6811d19 0x171c58e488186fe 0x30362e58db2963b 0x244a608c68f1821))) (q (q (w 0xdf463c49138d6a 0x26d61be89b498f3 0x38e205ec2a30179 0x440964db385ba) (w 0x2a4e3418a92825b 0x36ea6d8c37d1b61 0xdf46be4dbb8ba2 0x2ade2e98ab69afb)) (q (w 0x102a4f0c1b313c1 0x2e94504440b884a 0x2c264408b089413 0x26d21bec37d1671) (w 0x11e405e49b58092 0x2b0e1708ac2817b 0x2a0a59cc2dd1d2d 0x287c3b44e278602)))))) (q (q (q (q (q (w 0x38ae09c84948ed3 0xf42660ccc10c69 0x1ce473f4e39875e 0x2da62a88b689cef) (w 0x36c273fc21f0c65 0x115c0074e8b8356 0x4bc17f4e8d88be 0x3a860c682b49d2f)) (q (w 0x2b3a751c16119d5 0x1da2752c3b5037e 0xe5c1e9476981c6 0x48c03383d09d4f) (w 0x3aae1fe88b49d53 0x752564c0931591 0x172c4584ead84da 0x172c4164eaf904a))) (q (q (w 0x173445b4eb18b8e 0x172c4644eb3904a 0x3a743ef4eb59066 0x272e33c89ca9d3b) (w 0x13f25a6c4571699 0x367463c4eb7825e 0x183c5874eb98a7a 0x2c3e0c08185102e)) (q (w 0x5400c800f0711 0x211c2e388409d77 0x3afe0c3893a9d7b 0x36c2760c38d17e1) (w 0x40408f4ec38856 0x3b1e22e85869d8b 0x3b26291852b1c41 0x128a765c53f1c01)))) (q (q (q (w 0xe7c5348ecd8076 0x218438288b89d9f 0x3b4e0bb857a9da3 0x22f25f3c25917cd) (w 0x206a76ac7010dd2 0x61c66c4ed782b2 0x148c29588389db3 0x3b7613382089db7)) (q (w 0x163476fc19d14d1 0xc1418a87509dc3 0xd7c76e83629dc7 0x11dc35184ee9dbb) (w 0x26e40f044ef8a86 0x27bc0838c770bf6 0x11a41eb49b9820e 0x3b9619f89b893df))) (q (q (w 0x11e46ab4ee7906a 0x11e466b87489dd3 0xbb40db8d570e86 0x8f40118d9d0436) (w 0x343416c89e3147a 0x41c3e2829b1276 0x255e4ab892c8e87 0x3b2c775c9f71a96)) (q (w 0xd540838705107e 0x128c24080f49d97 0xe4c26f85270fba 0x24ec5e187429ddb) (w 0x20d25e1c1070536 0x16744f18bc31d96 0x2f0c50f88351462 0x3ba25e1c59d13c6))))) (q (q (q (q (w 0x240c6a584b5068a 0xd8a481c1070f8a 0x3ba618782b7042a 0x3bae29f81071dd5) (w 0x12e2777c30f1479 0x641c14ef180a2 0xe7c1cc83f9002a 0x3bd623784b49de7)) (q (w 0x2e1a711c1051c45 0x12d4496842b08ee 0x3bde29f84b91432 0x3b9e5e180e11dcd) (w 0x240a77cc0e11785 0x240e0838d4b1de2 0x3b2e7738ef91d95 0x2a2a69bc3371a6d))) (q (q (w 0x36746ab4ee7848a 0x355e09182d9067a 0x3ae425b4ef19a1a 0x36743954eb9896a) (w 0x116c2204efb8f8a 0x19277ec093075a 0x33166628e0708fe 0xe3c2f986570b21)) (q (w 0x1da44a0883b198a 0x3b2c4268bc301a2 0x3bf43e049419df2 0x1b94700833719ba) (w 0x14ac70386170ad2 0x1aa442389410a46 0x2134375883f0d16 0x3be43b4883b1d96)))) (q (q (q (w 0x2f0e2958e069283 0x3b2c42686e91281 0x148c5e149419df2 0x331623b84b49787) (w 0x11e45214e018a86 0x267e136899e9487 0x3b2e1a281a71341 0x3bf613682710f7d)) (q (w 0x5277fc08f0155 0x2d6a206c40d086a 0x1c9413b410b8216 0x2f763a98bdc96b7) (w 0x3452780c67918d1 0x19ec2f683931a6a 0x148c23f84a09a6b 0xc6c5b54f038cf6))) (q (q (w 0x3c1e07088fa9e0b 0x3d45eb4f0982b6 0x41c50c4bd7870e 0x396616e8e589e17) (w 0xf52786c47f0cdd 0x14ac6bd4f0f88b2 0xcb472c4f118a46 0x3c4e0d68a7a9cb3)) (q (w 0xe1a78ac0bf01e9 0x2642204f1787f2 0x3c6e12089429e33 0x15f26bfcee31afd) (w 0x9641b04f1d8a26 0x361a6bfcd7f067a 0x3b8a78fce8701be 0x9ac1fb836306da)))))))) (q (q (q (q (q (q (q (w 0xfde0b0877f170e 0x2e1c4a18315180d 0x348c5a181771e43 0x2ea629f8ba90af6) (w 0x6be4958ec5035d 0x3c8e057822f005d 0x2eec08f80df173d 0x2540174f25820e)) (q (w 0xcbc1938b270512 0xcbe1228632812b 0x3bea793c7fd1286 0x33b45218a030042) (w 0x20b4083853f0246 0x2d0c0bb877e9df7 0x984104857b1a46 0x3ca629f836306be))) (q (q (w 0xf4a795c0d119d9 0x17f46c64f2d875e 0x2ecc36989b89e5f 0x22c42f086330bf6) (w 0x38325d9c1071e5e 0x3cc61b1835f04ce 0x2ea41a08b811389 0x189c3748833152a)) (q (w 0x584414881d095a 0x3b8c77386c89703 0x5841b189c50602 0x49400f813e9753) (w 0x112c49e413f81be 0xd8c5d483010efe 0x4fc0434ee782c2 0x3c72799c2f3028a)))) (q (q (q (w 0x3c7c5c34f358896 0x15ec0bb83e51dee 0x14fc0ad8b431a46 0x361a77bcbaf02ef) (w 0x232c77b4f1f80e2 0x2cc60388b309def 0x3cde0ad8f351e49 0x3cda79cc88b11ae)) (q (w 0x3ce4376884f10b6 0x235a79bc6b5175e 0x2b544654f39974a 0x1c9c23c84b695ab) (w 0x2d0c5f74f3b9b0e 0x3ca4769831517ce 0x3c825f7c1610a7e 0x9ac1b0833b0682))) (q (q (w 0x14fc5a1857b170e 0x14fc7694f2182ce 0xc5413083629da7 0x14fc0b08d229e53) (w 0x13fc2828ee69e7b 0x1bb477d88329dcf 0x5da77dc81b0e06 0x1c0c5d08baf10b6)) (q (w 0x5de77d86b50c4e 0x2e862bc85051e6d 0x11145d08ba51e49 0x15e42bd8ef70a0a) (w 0x31e25d0c6b50976 0x48c069806d0f22 0x2cc46c384b7023e 0x3cda63cc3e50f23))))) (q (q (q (q (w 0x2e8429f853d0a72 0x2eba0bbcefb02ee 0x5dc691853f1e6a 0x116c5ae41778d6a) (w 0x19a42cc4ba188c6 0x5de0ad81769def 0x15e20d4c1a90c19 0xcba77dc5390a0a)) (q (w 0xc143a9832f8ffa 0x2be42228361062a 0x348c2bd826d13be 0xc541978ee29e6f) (w 0x2e246c38a18865f 0x27d279fc8cb07ca 0x20b45988f3f0846 0x12ec691857b1df6))) (q (q (w 0x23245ce83f693eb 0x16445f785890b1a 0x1ba42f68b811e72 0x348c25d839313ea) (w 0x5dc77d867b0af6 0x31e45bc8da087ef 0x6a24facb310a7a 0x1c9c2d485ad0f62)) (q (w 0x3aa25bcc479095e 0x16b25f7c3a10962 0x1ec45f785a90352 0x15f42218b790f22) (w 0x23244af89f50a26 0x61c59885890b1a 0x2e0444588d70b22 0x3bec37485ed1b92)))) (q (q (q (w 0x3c920d4c53d0a7e 0x35fa3d8c8cb10fe 0xe946c289f59256 0x20b443f81770962) (w 0x6a44168f131196 0x19ec0bb83f70726 0x1b0c23f8eb68963 0x67c2c88c130422)) (q (w 0x33644a083511986 0xfec25888c30b1a 0x20b440586a90f62 0x14f41c981a90e2e) (w 0x1a4433d83f70a6e 0x5dc77d83550ada 0x12e40248b9e8353 0x4fc6c38d850246))) (q (q (w 0x3b8c4a189e905e6 0x1dfc5d4825d04ce 0x3cd477d882915f2 0x11142bc84ff0976) (w 0x2b5479b40498af6 0x3bec35a84bb0092 0x3b8c79840498c4e 0x15f4773825d05e7)) (q (w 0x2074414877f0d52 0x3ccc4f443519e6a 0x9741338ee31286 0x3cd43a5872f0efe) (w 0xd8c19789c487ef 0x1dfc1a8856f07ee 0x3cd435a881d1052 0x3c9a197c6a91b36)))))) (q (q (q (q (q (w 0xd8418a83050f8a 0xcbc56a826d13be 0x1c5c35480490a7a 0x3bec0d486271e6a) (w 0x15b4348867b0d6a 0x5dc0b3817706aa 0x6a65c081768093 0x22fc79e8ed31e41)) (q (w 0x16442c68eb510e6 0x6a40b385cb0726 0x189c02481770cf6 0x1920d4c5ed0dd2) (w 0xe1a197c66f057a 0xcbc240847f002a 0x16446618ad70d86 0x1a2c66c8941137a))) (q (q (w 0x23a41c986a90b1a 0x19ec0d48eb10e2e 0x5dc1aa856d0d22 0x2be2024c0491d3a) (w 0x5de2bd85790a0a 0x6a67988e331dc5 0x42410743518efe 0x17442e988c08213)) (q (w 0xfde374884c841f 0x216a258cf3506a1 0x14145cf44bb8dda 0x15e469184b90846) (w 0x113478e44238af6 0x1cb403a84231b42 0x840698a07000e 0x48c6ce84bb00eb)))) (q (q (q (w 0x41c3e281c5023e 0x3c1a25dc04902b6 0x116c73e472d82c2 0x1d437488ca8e5f) (w 0x1f140918049038a 0x41c65581231b3a 0x34c39547b18976 0x1ec46cd80211183)) (q (w 0x41c65581231b3a 0x1f1402481c50cf6 0x12ec0b384bb0d52 0x108e79c84228977) (w 0x108c29f88d700e9 0x47c0918d9d0042 0x1f1402481c5020e 0xf4203ac15b0976))) (q (q (w 0x2043d944238726 0x20c21144bb80f6 0x2de60cd8cd88f63 0x1d43818f091d79) (w 0x3843a14b819282 0x2e0478488349753 0x3c1c305884c9703 0x355a63ccb810dd2)) (q (w 0x1d0c25580e501aa 0x1f1442081070536 0x31e439688469a47 0x2e044a08d230b8e) (w 0x1cb603a8049038a 0x66c5c0c3931b91 0x262263cc72d0092 0x66c19682dd160a))))) (q (q (q (q (w 0x355e2e3885f1a47 0x2de46ab8d2310b1 0x31e439680750092 0x352c2d084b880eb) (w 0x34436282cc8b43 0xe4c2ca867b1956 0x66c4c481070cd6 0x56c39680750092)) (q (w 0x1d600783868093 0x19ec32b81f50d91 0x171c42c41f58cca 0x6144c4472d90be) (w 0x21dc38f4b7982fe 0x4140c787390e3a 0xadc11c829d053e 0xd7c159811f1dd2))) (q (q (w 0xa7e18880e106c6 0xa7c43bce830249 0x7d214fc31101c2 0x66c4a041f5830e) (w 0x182436b4c7999b2 0x3b143924d578682 0xcec5f28e7d9256 0x3a0e0ac835f06c6)) (q (w 0x2e064af81871701 0x3b8a74ec7251dc5 0x2cc45f38e831cfa 0x37a476a8b8102b2) (w 0x22cc45888251d5e 0x206a5c0c04910de 0x1c045c04e7d82de 0x3aa64958ee29703)))) (q (q (q (w 0x12441287051035 0x1b2455588189da7 0x19a43338aed0b32 0x5b45a64aab81a2) (w 0x17cc58e8e211dfa 0x1bac4198aab0bc2 0xe4c3ee8c6f1e06 0x20b429384df1da6)) (q (w 0x2e04024867b104a 0x1e2c6f581da9557 0x102c3fe874f043a 0x319c58e86350802) (w 0x41c797440b8bfa 0xcca5a6c0491bea 0x257c0d74deb84da 0x3b8c520873b0322))) (q (q (w 0x178431981af8c02 0xc0418283150d92 0x21bc0ac8b3106c6 0x37ac354826d1166) (w 0x19ec5a683550e2e 0x3ac402488b70d22 0x2d3629b8e9892bf 0x8ac03e861f1642)) (q (w 0xbc05880af040a 0x1f340b5809308b6 0x37cc205825704de 0x21bc35a88571bea) (w 0x1e9a03ec8b71166 0x1ff42f584770f22 0xc5469786330802 0x6bc136815906c6))))))) (q (q (q (q (q (q (w 0x2cc41b18305062a 0x1f413681590666 0x14ac78886c30842 0x21bc45988b712be) (w 0x2e0475880490d6a 0x1641e6407d9556 0x2d342c340af87ae 0x9bc3e1846902da)) (q (w 0x213c42d885f0816 0x12435a87051bea 0x6be29384df1d62 0x2f9c0808e9d1d05) (w 0x237c0ac8d851662 0x8ae56a85db10fe 0x3c62199cb610815 0x102e2fd83af0ab2))) (q (q (w 0x17cc3d68633002a 0x213457680f30bc2 0x9b41998e171b82 0x6bc3758ad50456) (w 0x31bc781848101a2 0x149c26f83930fba 0x1ad47588aab00fa 0x22c203ecb810092)) (q (w 0x12403e81af8e0a 0x209c6f588c28457 0x1f45c0822b10b2 0x38646af840a8667) (w 0x17842f983870c66 0xccc4208aed01e6 0x1204115885904da 0xe4c3ee8c6f1e06)))) (q (q (q (w 0x1ffc461852709be 0x1f445888e9104e 0x28f203ec0491702 0x22cc36580e11e0a) (w 0xb42115cd0d0092 0x1f32168cc770da2 0x85458e433382ae 0x102e1338b1c842b)) (q (w 0x41c19f8ae303c1 0x1164230800e8bb7 0x361449582f28c3f 0x56414f479182b2) (w 0x2b1416985ae853f 0x257e6cb87dc8fff 0x24b42d284af06e9 0x8ac45e85fd0ffe))) (q (q (w 0x343414d82d90366 0x37a445b8049020e 0x348c41f422b8092 0x8ae02488570456) (w 0xdd66868e731479 0x8ac555c1c5053d 0x1624725879095c7 0x22dc08383531312)) (q (w 0x8ac459886f0dd2 0x124571883f0336 0x2b8c2ed88bc95c7 0x20fa115c0490456) (w 0xe4c6e4819b053e 0x8ac2e388b71bd2 0x257a115c1c50092 0xab42938eed033a))))) (q (q (q (q (w 0x66c4af4ae38456 0x12e25b0c83515db 0x7845628b818da6 0x1c145b04ac5820e) (w 0x1f4115852715c6 0xdd40688c6e95c7 0x79c1eb43758a4e 0x2b8c1ba822a96c3)) (q (w 0x330471e437580fa 0x2132660c1f304ba 0x149c4af819b0dd6 0x1f41ba85db0456) (w 0x1240d7822b95c6 0x2164555807c835f 0x1e420d7c22b035e 0x2bb442043759c86))) (q (q (w 0x22c4293807d035e 0x308203ec0490456 0x3b8a0d7c6630cd6 0x24ac1b18361047a) (w 0x1f2115c1591b0a 0xed474445db9282 0x11fc1c38b011af6 0x26e24afc6610902)) (q (w 0x215c6fa8bb31c82 0x56436285ed116e 0x34416088fb02aa 0x21ec3e6895f00ca) (w 0x209475988b70d86 0x31e40c3817f0092 0xe4c2c885ed137a 0x176c0d0858d0cf6)))) (q (q (q (w 0xf32024c07d19b2 0x3c41c38d5f076a 0x137c63787dd1e06 0x176c0d080490a4e) (w 0x1f466c839302fe 0x1f638188608093 0xcfc41945db8df6 0x155426c84c692bf)) (q (w 0x11f426984c69557 0x17542e9880095c7 0x2bb63088b289003 0x12425d9cef30941) (w 0x18946b749939326 0x31e610283e708c2 0x1aea691c26d1505 0x69c4f94d979b76))) (q (q (w 0x22ec38388dc93e7 0x37a609b86be9b83 0x15462a8851f0b0d 0x22726f5c5591d8d) (w 0x17a26fac8bb0f5e 0x18c0e04e17880e 0x26a270cc5bd0b76 0x2152720c6530cbe)) (q (w 0x19ba721c8530092 0x20f2739c183030a 0x1e6a741c83b0ed2 0x131a744c0490ed2) (w 0x27436b4e9d8756 0x154c26c8e9c9d67 0x3b1e61283869d3b 0x2e12769c557098d)))))) (q (q (q (q (q (w 0x3c609838317b2 0x3b5626c80150032 0x3532773c5cd1131 0x131a6a6cbe90ed2) (w 0x165c6308eed8cd2 0x3c160198efd8cf2 0x3b4a555c68d1555 0x2daa769c4d90d1e)) (q (w 0x1b6a788c3190642 0x35da78cc5410c06 0x8408f4d778bca 0xe9453d4f1d8246) (w 0x98460c43a5836a 0x32045b98a4094f7 0x2cd659a88ca9833 0x1c5e36486a90e2d))) (q (q (w 0x6742cb803503d5 0x2ca63438b28806b 0x128c25384f30a61 0xc9c09544f38d06) (w 0x18c5f1412b8d5a 0xeb45764f219b5e 0x14942504f258d1e 0xc746114f279de6)) (q (w 0x6845858a689847 0x3cde28183e49e67 0x124402280251101 0x3ce608f8125092a) (w 0x35b279ecb9106c1 0x3c7409182a1008e 0x2cf479e82d705b6 0xe141c384c69e7f)))) (q (q (q (w 0xcfc37587ac9e83 0x3d161bb88549e87 0x1e9c2f54f479c86 0x1a745ff45eb8ea6) (w 0x1da4024889097ff 0x6040c285c09e93 0x158c2ae8e068303 0x20f40248e829e97)) (q (w 0x1dcc17a87489e9b 0x1d2217ac3a71102 0x2e643d482d90542 0xbd61bb82f50c1a) (w 0x3c023d4c5110d71 0x19ec7394f018bda 0x151a739c6a908fa 0xcfc63b491f923e))) (q (q (w 0x1afa7a8c0fd1e9f 0x1a347394f5389fe 0x3d5623a84909ce7 0x28bc24840dd81ba) (w 0x6140bf8ab09eaf 0x5fc10385930bf2 0x109479c4207830a 0x143c79a8a6b0afa)) (q (w 0x2014558c15b01c6 0x2f7e5ef83a6900b 0x3d662d58c350b51 0x20165bc88050fe5) (w 0x81a7adc681040d 0x2a6a103c6270ce6 0x1bf43fd4a9b8aaa 0xd7a103c207100a))))) (q (q (q (q (w 0x1ed27a1c3011e86 0x81c4078e890f1e 0x149c0098017001a 0xb3407b88050ff6) (w 0x5c33e817f0306 0x1e740ac8f43001a 0x4c40287fb0e0a 0x3d5a7a1c00d002e)) (q (w 0x3d0c7ad4f5d81c6 0xec47694f438c4e 0x3d6e28d8f569da7 0x1a7419f8a011855) (w 0x3a2454788129403 0x1f1c00680170026 0x34103880f1e86 0xfe2103c013002e))) (q (q (w 0x204a7afc5250a3e 0x3d0c3e386ed191a 0x3d8600b800d0026 0x1fcc7b0874d0f39) (w 0x5c0068f430f8e 0x2a343ce4f618026 0x1ed47b08e731026 0x4c7a187c7040e)) (q (w 0x1fec37c8017001a 0x2a3c3e34207900a 0x4c00b800d1e86 0x12ae08184aa951b) (w 0x1fec54687051025 0xc441af4805900a 0x20147a187c70f3a 0x5640098017001a)))) (q (q (q (w 0x205c402879d067e 0x5c0068013040e 0x201623480a8840f 0x205e34484db098d) (w 0x17f40d285c50f6d 0x3f463b82db0bf6 0xe1c1c2838909a2 0x159c2684a8d840e)) (q (w 0x3cc418b8e0c9ce7 0x3f4670879a9e87 0xe142aa8bbf15c6 0x1a340ac8207070e) (w 0xde43c98f3e95c7 0x2efc07e8e72977f 0x99c3468387070a 0x2efe103815906c2))) (q (q (w 0x6641c68bf115f1 0x1dc43cd8f1d0afa 0x20347a1875309aa 0x5641bc87930a2a) (w 0xfa41f78ae31af6 0x3f419c833d07ea 0xe142b384d11e82 0x2efc3468207070e)) (q (w 0x18cc2e387b69e87 0x84c133821f15a2 0x35c39287511e62 0x32ac09181a5008e) (w 0x1e4c1c482d91e3a 0x84e103838506f2 0x17ec10984d50f35 0x1b944078299054a))))))))) (q (q (q (q (q (q (q (q (w 0x1aa433e86e70cde 0x3d0407e8f430f42 0xcf419c856709a2 0x5641c383850712) (w 0xfbc5718d7b0d1a 0xcdc10383f507d2 0x178c35c4213977e 0x1a3426a8f4095a3)) (q (w 0x239c3cd4bbf840e 0x84c3e38159177e 0xe1473980fd0ace 0x84e103868d070e) (w 0x35ec29d85410961 0xde43c98537102e 0xfa41f7838507ea 0x1eb40ac8207070e))) (q (q (w 0x16ec3db48178426 0xe2436d8c5b0bf6 0xcfc40b8207070a 0x205e10987ad0d12) (w 0x155c36d8a7d1af5 0x10a41d34a7d8a6e 0x1d442d48779177f 0x316c47e8bd30c8a)) (q (w 0x1a3c3db85c70bfa 0x3f40818a7d09a2 0xd84133825d1e7e 0xfd41bc8793067e) (w 0xe1c1f483ef070a 0x1eb40ac84ad040e 0x84e40b880f0426 0x101c7ac864b091d)))) (q (q (q (w 0x1d446a48779102f 0xd0c31889230432 0x29f62fe85c7068a 0x15cc739c0e31e71) (w 0xde43c98a7d0896 0x150429d87b7095a 0x203c34784d50f36 0x8644a14f438d12)) (q (w 0x15bc28586311246 0x150426a879b1e86 0xd0c1bc87930a76 0x1edc2e385fd068a) (w 0x3d0e344880f0d1e 0x3d8606b80e70e49 0xfbc7a184d91af5 0x3d0e10383e907ea))) (q (q (w 0x3d8e1c2838307a5 0x55c00d4f65840e 0x3d9403380830246 0x3f42e38f2f0f2a) (w 0x14dc10383850992 0x1edc344880f1e86 0x17842c84f438d1e 0x3d9610383830712)) (q (w 0x18c4678844b17bd 0x1c142d48d7b1eca 0x6d43d086450d46 0x1e4c0b88b031596) (w 0x84c5ab84ad06f2 0x1a2440785c70ca6 0x3d0c34787b70bfa 0x81c1f483ef07ea))))) (q (q (q (q (w 0x2f7e2698c568d47 0x188a62bc0e30f35 0x3d0e2e085bb04a2 0x3d0a7b3c4d7189d) (w 0xfbc1c283890c4e 0x3da635186cb040e 0x13643d08693098d 0xe1c1c286938e0a)) (q (w 0xfd41f7821316ae 0x17f4351820707d2 0x35227b5cf690f6e 0x139c20485410432) (w 0x2a8450186311246 0x11440b285fd0b8e 0x3f45a684d09407 0x19547974b4d9e5e))) (q (q (w 0xb7456587950a6e 0x6c19686ad1386 0x1a442e38a030e1e 0xe141bc87930c4e) (w 0x1b2c1098b57070e 0x3da43db86a3066e 0xfa41f78f6b1af6 0x195634d820707ea)) (q (w 0xe247b6c6271351 0x2d5c37f83831edf 0xfd41f78f718426 0x20e47b9c20707d2) (w 0xe1c1c4866f0caa 0xfd41f483ef0d46 0x2d343ca4655840e 0xcb400d89c305ba)))) (q (q (q (w 0x203c38785c71406 0x189c32a82a51ee6 0xe1c1c283790f26 0xcdc365821316ae) (w 0x35ec7b487b70d46 0xfd41f483ef1ed6 0x352232ac681040e 0x2bac6e58de10a76)) (q (w 0xde43c9869d153a 0x171c32a87c70bfa 0x1e8254ecf690f6e 0x3d6254eca9d0cf2) (w 0x20e25a6c7810eea 0xfbc1fa8a9d0ce6 0x35ea54ec20707d2 0xe1c1c28a9d0d26))) (q (q (w 0xfd41f7821316ae 0x17f4351820707d2 0x29f2349cf690f6e 0x1e6c47385730ae2) (w 0x1e4c29d854109aa 0x19543e384ad06f2 0x3dac6bd8f690f6e 0x3f41fa83e907de)) (q (w 0x3d041c3838509a2 0x124253ec2070d46 0x38431888e70aea 0x17f426a8f650f36) (w 0xfbc7b58d7b0d26 0x134407e83f507d2 0x1a8c7a08387070a 0x29f45658647040e)))))) (q (q (q (q (q (w 0x1edc2e386550f8e 0x317c31846559ed2 0x6c3ca80831eca 0x5c450182d31e5e) (w 0x3dac6bd86550a6e 0xfd41bc87930b8e 0xfa41f783850706 0x3da43db85fd040e)) (q (w 0x172474c401b8d26 0x20e43498f708cab 0xfa41fa83ef0036 0x1a0c250401b840e) (w 0x1a8e3408f6c8d27 0x1e4e3db868f1519 0x1e8432d85371a4e 0x145c48f4a038036))) (q (q (w 0x17f43c94a7d89ce 0x6c36c86d70a6e 0x6b472c87948f27 0x2a3434782d50f6e) (w 0x280c1098b570a6e 0xfa43c986490036 0x1e4e10383f507de 0x1a3c2e281a514c5)) (q (w 0x316c36d87b70bf6 0x6c1c283890f26 0x3f468e4793840e 0xe1436b864905ae) (w 0x81c2fe8c5b0a6e 0x280e00d868f0f6e 0xde459e80e91b99 0x1f1c4d081b50c8e)))) (q (q (q (w 0x17f436b86490f26 0x1e6c00d868f0f6e 0x17642e24a039406 0x1b6c3e387b70bf6) (w 0xe2429b879318b6 0x81c00d8a03070a 0x171600d8a03151a 0x1e4e2e285670f59)) (q (w 0xe143c984d5098d 0x1eb43468207070e 0x3f408f8c570b8a 0xe1c1c2879309a2) (w 0x17143d6868d040e 0x2aac6bd479382b6 0xfd41f783e90f26 0x1eb41038387070a))) (q (q (w 0x19cc4d447938b8a 0x11b2501c4e11a9a 0x2a361e683d30106 0x81c33f82ad17ad) (w 0x203c74489a8953b 0x189c33f8a9d09c2 0x1e4c5f483830712 0x81c1f483ef07ea)) (q (w 0x2f5e646879a953b 0x1e4c54e8d4d0f42 0x81c1f783e907ea 0x189c5618a8c953b) (w 0xfa41f783850706 0x280c54e87c7040e 0x1e4c1c183890c4e 0x81c1f483ef07ea))))) (q (q (q (q (w 0x2a7435187c69407 0x2fa474483890706 0xfd4501880f0f26 0x1a8e10383e907de) (w 0xe0c1f486b51edd 0x1a1c6104a03840e 0x315e27084a0951b 0x34fc0688ced1af5)) (q (w 0x353441c84e1189e 0xe0c50187a11d12 0xfd43c98be9070e 0x280e10383e907de) (w 0x280c34183770f35 0xfa41f7879317d2 0x2a743e3820707ea 0x20e454687b68f27))) (q (q (w 0x1e543c985cd0b92 0xe141fa83890d46 0x1a8e10383e907de 0x1e4e18f80e1150d) (w 0x3c32501c647096d 0x1a0c6314a9d8d5e 0x317e23183d0989f 0xf344bbc9771351)) (q (w 0x68c01983d098c7 0x26a42c8822d0822 0x36ec19086ba9b9b 0x3540034e598ea6) (w 0x3a6603c8efe9d13 0x20cc38389df11bd 0x1afa77fc31902b2 0x66c4264f0d8632)))) (q (q (q (w 0x3da62708aee9ecb 0x19d425386610d31 0x138415f82c30726 0x14442be4f6b91c6) (w 0x3dbe27a8bd49edb 0x129c2c7866f0d82 0x22bc49f841d08fa 0x19ba360c56d0cea)) (q (w 0x15b42c784991ede 0x3dbe1d08f128b1f 0x5446480990882 0x18f431c85ef0f76) (w 0x15e450587ad0a6e 0x129c334848108fe 0x20cc33a84ff0b1e 0x163e36081a118e2))) (q (q (w 0x1cc1eb846b0fb5 0x163c38a46c180ce 0xae416082df0ada 0x163c33089688b1f) (w 0x282a2c7c2c10cea 0xe4c2c68c710d86 0x6b42e48eac92d3 0x25a44648a4d18e3)) (q (w 0xb04432858f0d6a 0x1384419818705be 0x1a622c7c89f109a 0x41c47b8675126e) (w 0x23de44f88e3109a 0x138447b82fb115d 0x21347b28f6b0b1e 0xbee0ad889f11c6))))))) (q (q (q (q (q (q (w 0x219437e8eff11c9 0x3d9417d88bd0e16 0xc7c15b42fb91c6 0xfc766458f81c2) (w 0x23de1c98cce807f 0x345249bc5ef0b21 0x38475f48f791ee 0x3ab623e8f6692d3)) (q (w 0x3afe086810f0f59 0x242217dc96905f5 0x24bc28f8b5d1d7e 0x47a75fc4d508fa) (w 0xfb60ad83ed179a 0xfb25e6c0d11275 0x213407887ad0766 0x61c75f88bd179a))) (q (q (w 0x1e3c1c984d50cfe 0x227c6ca803b01a2 0x13c421b8ef2979b 0x1a3c23e8c2d099a) (w 0x16ec21e84c69d7f 0x10f42644ecd8d1e 0x15342bb4eff8872 0x3a3e7478c209ecf)) (q (w 0x2b4e34783b715a5 0xfc292851f001d 0x153c28f8cba807f 0x1a0c6134cbb88fa) (w 0x87c10c8362984f 0x3a5e3598e969ed7 0x26127b8c481184d 0x235c68682d91cea)))) (q (q (q (w 0x239414d810706aa 0x66c42681870092 0xbec5e688af113e 0x39418589f29ceb) (w 0x24ec4c28c2301aa 0x235c426829b05b2 0x12447281871116 0x37a27b9c833020e)) (q (w 0x1b0409189e3026a 0x41c02488e509be 0xed403c83d08d83 0x69431c80fa9bd3) (w 0x376450182d90742 0x22f428a8f758d72 0xe4c2c885e10d82 0x239475a8e930b1a))) (q (q (w 0x1a0c41981070092 0x17847ba4f779ee6 0x6b42614f759a72 0x5ac7ba88c9100e) (w 0x28643ed8bd108d6 0x309c27f84df117a 0x239424080f100ca 0x1a0c45781070092)) (q (w 0x1832261c3930c4e 0x36245c880710f56 0xe8c59281d503ae 0x18360838f13035a) (w 0x22f23d5c46b1bd1 0x1eac3ed86c11432 0x18344648d390bc2 0xe4c26187ad0086))))) (q (q (q (q (w 0x41c0c3888b0342 0x130e3138683115e 0x286445e84df1709 0x18361da87ab0fb6) (w 0x20ca360c4291b61 0x22bc7bb8f730986 0x4dc5ba87508987 0x2e4413181ab1256)) (q (w 0x48c4f181db03ae 0x41c472888b11ae 0x3ddc41988df0092 0x2c945034807830e) (w 0x1afa5c8c1cb1b8e 0x2cf25e8c3210bca 0x1d244f9875f068e 0x2e440ea81a717a2))) (q (q (w 0x2e46038806d16ea 0x161c29b8ef50fb9 0x137c2348b9109fe 0x222c46b8ced117a) (w 0x1f6c024810711ca 0x4640aa88df10f6 0x61c7bb883306aa 0x11bc68a4119900e)) (q (w 0x12dc1d08b8e984f 0x3bd626f8469184e 0x3bd445e85151721 0x19c08c811f01a2) (w 0x237c43d87db100e 0x39d44198f770986 0x222c46b8355020e 0x227c02488e5030e)))) (q (q (q (w 0x46617d8bcd115e 0x21940b38bbb13e9 0x130e46b888b0232 0x201e26f83931709) (w 0x237c136822b03a9 0x12dc43c83a1100e 0x130c45e84df184e 0x41c08c886501a2)) (q (w 0x22bc46b888b030e 0x21946c2889f179a 0x2f3445781070232 0x1941808f528457) (w 0x1eb424080f1128e 0xe4c69c860d0bc2 0x8ac75a8e930342 0xba4083804911ca))) (q (q (w 0x3dcc34181190d22 0xbec5e688af038a 0x1d4c3f6422b913e 0x20cc6db8f648987) (w 0x12447281870456 0x21945e688af113e 0x9d208cc2fb0232 0x1c943ab810500d2)) (q (w 0xd7c11c87510e92 0x109422a406986c6 0x572115c57d0af2 0x153c669415d8632) (w 0x11563398cf485f7 0x2e12306c55f1de5 0x18f41eb48078762 0x120407884a49117)))))) (q (q (q (q (q (w 0x197427e49f58d06 0x32ec17d854f0182 0xcb46964b8588fa 0x16346bc85b49723) (w 0x2f3618c8cea8b6b 0x325c78a8b8501e9 0x19fc28f84d3094a 0x16fc2be4b858906)) (q (w 0x30043a84c278a1a 0x2f641d5800e9977 0x1f1c527800297b3 0xeec3478a89124e) (w 0x3af433c858d132a 0x32c76349279d2a 0x3bfc766843500be 0x31d42c68acf1e86))) (q (q (w 0x32e1d884dd0d12 0x293e42486270fc6 0x143c02080850281 0x256c07c80e3024e) (w 0x6742f986c317b2 0x17141cb80811cca 0x131c2658cfd021a 0x21641d8e830fc6)) (q (w 0xe5c0ce8bd91df9 0x120c2428387137a 0x14dc0428b670cd2 0x20640b3833f0db6) (w 0x293c420886d0b92 0x1bfc426883f106a 0x1a2426e86e70dfa 0x3a0c4938849128a)))) (q (q (q (w 0x3af2042c6270fc6 0x381a093c6271716 0x10ce2788433081e 0x12e22e2c0bf1b29) (w 0x2516083817915e2 0x381a1ccc39919f5 0x11747034a4f8a3e 0x1b9c425446588ca)) (q (w 0x1d3c6018e7895e3 0x1b5a67dc7730eea 0x2d326bcc33f0c8a 0x25645a6c199173a) (w 0x21044368d79067e 0x2143b48843106e 0x2bc442686fb108e 0x1f8c065884b0916))) (q (q (w 0x122c74186fb15e2 0x20d2065c1611096 0x32e42580cb0dfe 0x212c06586fd107d) (w 0x157c5ec84cc8197 0x133623e8d17171a 0x1f1a6bcc53f12e5 0x30740868bc31932)) (q (w 0x1a243f184cd110a 0x246441d884b08fa 0x20d2065c6910196 0x212a266c6ff1bb6) (w 0x1bec4254ddb8dfa 0x39d443684cc9ceb 0x20f44a08ddb107e 0x2bc4426884b0196))))) (q (q (q (q (w 0x43c0868f408197 0x146c78644cd985a 0x24de1c8893695e3 0x362425785a505a1) (w 0x30b60ad8a7085a3 0xbf26edc6f31091 0xa844f94e75819e 0x3a0e07e89209cf3)) (q (w 0x2102749c26f1ba5 0xb8c40c89731dd6 0x41c6ed884d0a7e 0x241442349739092) (w 0x2134065869d0e12 0x2b92482c8491bb6 0x15943064ec78742 0x3bd628a80ca8c1b))) (q (q (w 0xb8c4b98d011079 0x36ec35c49739092 0x1b5c1a183451e83 0x25cc384884710da) (w 0x3bd4482853b0a82 0x376c426869d106e 0x20f2482c8490196 0x21240658a110b6e)) (q (w 0x25ce6ed884d120a 0x16744b9870910d9 0x25ce6ed884d1092 0x21244b98aef1081) (w 0x21b42db4905920a 0x3bd667d8f5892e7 0x20f47a9c53f1859 0x376c426891909ba)))) (q (q (q (w 0x14fc2d049198196 0x241448c88489bb7 0x24662fd8aea920b 0x241441f870b1091) (w 0x2bac57b84b2920b 0x1f944978a4e95ef 0x134c23e867f0f1e 0x19fc7938e06949f)) (q (w 0x132c27c866e9e4f 0x19ba061c0bf0186 0x129c27a8ebf0192 0x19fc23e80c3094a) (w 0x34e2061c58d0d1e 0x10cc1e644f98bde 0x2af275fcb8b0762 0x110c23587c102be))) (q (q (w 0x1f040b28124957b 0x2af41eb80670106 0x20641c98d9501a2 0x3afc4208ebd0b96) (w 0x2af626a83930f1e 0x49c569854f1e4d 0x134c52788471d7a 0x49e23e8abd107e)) (q (w 0x68c27f803b0951 0x212c2f085f113a6 0x19fc4898d390b2e 0x12a6313858d0b3a) (w 0x1f1a2a7cf4b120d 0x119c75e4913821a 0x2b4e0b08834957b 0x328275fc15b107d)))))))) (q (q (q (q (q (q (q (w 0x47a7b2c4ff0886 0x1f0407e8f7382ae 0x1174264883b01c6 0x3d9441f857f0a4e) (w 0x10c67a684310866 0x10ce2358a370f81 0x397422ecca1107d 0x10c627f84430862)) (q (w 0x9c40ae457f8a5e 0x212c55f883c82bb 0x381a7bac83b0862 0x3dd47bbc4570912) (w 0x2af6207857f157a 0x103c28f84571c0d 0x103c2984f75957a 0x19fc2c689a89ef3))) (q (q (w 0x110c2198f7b8726 0x20fc218840f09fe 0x3af255ecabd1eea 0x13fc2218abd0866) (w 0x14c255ecf75107e 0x10c42078e0708ae 0x3dd428f845c9eeb 0x3d0a22ec4ff0886)) (q (w 0x3ddc2bf4f758b1a 0x117441d8377107a 0xb6222ec40f157a 0x15fe327847513e6) (w 0x1a341a688ff0dc9 0x16a44da812491ff 0x11d435c85e3156e 0x124424a86470c96)))) (q (q (q (w 0x38c5ba8bd102ae 0x1f04272851f1076 0x20fc22b84691c0e 0x13fc41b88471eca) (w 0x2af4218884b081e 0x20fa218c45d1082 0x11ac23387c1146e 0x10c627f84430862)) (q (w 0x117622181610af9 0x5743e04a3789fe 0x28dc2c1883e957b 0x10c62188905106a) (w 0x1a2426b847d098d 0x28de689884c8b07 0x1afa7b2c5f11a71 0x145441f4f7d98a6))) (q (q (w 0x146c18c8f5c9eff 0x38c0ac8f389f03 0x2e6461d4f839086 0x3d3438189269733) (w 0x30ee35a80cb1092 0x11ac3e0816914a5 0x20fc61d88350886 0x49c41d89270e02)) (q (w 0x1ad406588491e9a 0x3e1e32388d89f0b 0x49c41d80e314ca 0x30ec41a8701107e) (w 0x190c2fd86e9109a 0x3d3449385ed1f0a 0x3e1635a80cb1092 0x3e262af85651c0d))))) (q (q (q (q (w 0x88c2e5858d1081 0x5a41b04f8b9032 0xfde19f83f682d3 0x2146fb416982d2) (w 0x32c4248f4d024e 0xa3c3e081690d6a 0x20d47c282571f16 0x249c33c85ed1876)) (q (w 0x1ad406588491e9a 0x1e3c3f28bc2810b 0x1ad406588491e9a 0x30ee19f884c924f) (w 0x39721fbc3f71389 0x3d341fb883f1d3a 0x88c334865f04ae 0x1c0c41a85ed0cf2))) (q (q (w 0xfde35a80cb1092 0x1c043648e27107d 0x19e4111866507ee 0x1c0c41a82570bda) (w 0x20d412b816887ef 0x5a614787c10e06 0xfdc0b486271bed 0x192c2c489ca82d3)) (q (w 0x1c040b0883e87ef 0x1c0441f8a6b1397 0xdea6fbc9271076 0x12441fe8e278056) (w 0x190c2fd8f87091e 0x150442184430ade 0x12344f5837a9cbb 0x2d1472e8a5286f7)))) (q (q (q (w 0x272c374884d1bee 0x5a4380883f0bda 0x20d20b4c9271076 0x32820b4c1690e06) (w 0x20d4382883f0a1e 0x10c43c7883b0886 0x1ad406588491e9a 0x17ec664886c924f)) (q (w 0x27ae382883e9397 0x6645a282690ff9 0x11440b286350c62 0x272c4238085106e) (w 0x32c4248f4d02d2 0x43c5dc42698d6a 0x13442c88593021a 0x1b2432e86650cce))) (q (q (w 0x19c0914df78cf2 0x95c0a880b101fa 0x17842fa86330696 0x5ac04980951bee) (w 0x21247a687e31f12 0x1f044e586b50196 0x1084376884d04d2 0x20fc0428169108e)) (q (w 0x1e3c41d88350e0a 0x1ad406588491e9a 0x43c00d4e5d924e 0x54436d8c41021a) (w 0x18cc1a5857304ae 0x37dc2f085f50c62 0x55404a8f890126 0x272c13487c11cba)))))) (q (q (q (q (q (w 0x2f6421086ed109a 0x211c49387e31c0e 0x20ec382883f02d2 0x21247a6878f010a) (w 0x6e41a86b50196 0x2240d2808312a9 0xdac19385fd0b56 0x21041148197109a)) (q (w 0x165437680390d92 0x107c33285890b1a 0x211c2f989bd0722 0xe633c808502d2) (w 0x9fc0b580911e45 0x22641a87e3164e 0x256c017812f1d01 0x18cc12b8f8902d6))) (q (q (w 0x21342f085f51396 0x1f8c04486ed0d92 0x20d40428169108e 0x21247a684830cf2) (w 0xbe35586b50196 0xbc3e084511b71 0x1c1441f80390036 0x21247a6878f1076)) (q (w 0x5a442386b50196 0x328200dc927106a 0x123a017c01b09fe 0x3dd201cca651c4e) (w 0x2104044c68f0762 0x1bb454f89cb1eb2 0x32c4248f4d095a 0xfc40b480850d6a)))) (q (q (q (w 0x210c272874f0ee6 0x56c3258a6b106e 0xbc22584450072 0x210c27285231076) (w 0x211c00d84ff106a 0x3bd4420402f82d2 0x14b44de85890b1a 0x12b442188370916)) (q (w 0x272c2b68679010a 0x1ad406588491e9a 0x5a442384450896 0xe4c5ec83cc8073) (w 0x328204ac4d51a2e 0x25441d84ff0072 0x32c42487e31e9a 0x389c24840398d6a))) (q (q (w 0xe4518412f891e 0x6c4938835005e 0x4ba00dc83513d6 0x2d345f5864b0ade) (w 0x2ed436a802f8332 0xe65a28b4d0c8a 0x33043bf8ee31db9 0xec42c68f430842)) (q (w 0x2d1401c88410d1e 0x12b442188370d96 0x6c0b380850332 0x135441d8169108e) (w 0x21247a684d9107e 0x1a8a01cc6b50196 0x17c06481af132a 0x381c24184fb0cde))))) (q (q (q (q (w 0x16342e08617137a 0x211c33c83b11992 0x21247a6868d02d2 0x32635486b50196) (w 0x13f4097c2ab0cdd 0x19e470383f70906 0x3d347a586a90d1a 0x6be35a80cb1092)) (q (w 0x1084114c50f1f05 0x6942d581af04d3 0x135441d81670332 0x6c04284d9107e) (w 0x3244208169108e 0x21247a68679137a 0xe442686b50196 0x38ec08182d8835f))) (q (q (w 0x2d34249864d0b4a 0x664280888906f6 0x26d439188b484ff 0x3ce4247802b01ae) (w 0x381a13fc19904fe 0x59c0cc84fb04d2 0x136441f84d51076 0x19e44de8169108e)) (q (w 0x3d3400d8039109a 0x9a635a80cb1092 0x6b40da80d70e55 0x362478e811f0246) (w 0x20ec41b826901fa 0x1aa46cd816709aa 0x3d3433c84d9107e 0x5a4423801b010a)))) (q (q (q (w 0xe442680c91082 0x9a635a80cb1092 0x9b44eb80351031 0x13f431980cd04ae) (w 0x164433783f70bc2 0xf0425e8bd90b52 0x9a41d083ab0766 0x1f8c4de8f4b035e)) (q (w 0x21426a883b0cf2 0x1a340b488470036 0x32442086a91e9a 0x32c4248039109a) (w 0x11cc13f40cd8d6a 0x16242d48b4d173a 0x20ec2568843106e 0x136441f816709aa))) (q (q (w 0x211c00d80851e9a 0x2134064884102d2 0x1ad406588490072 0x140454f4039819a) (w 0x21042ff8228819b 0x66401c85fb1992 0x135441f883b02ce 0x211c00d8f4d09b2)) (q (w 0x1ad4065884902d2 0x15f40cc80cc8073 0x1e3c316883b0af6 0x1b9419b86c306c2) (w 0x210c41b85f31e96 0x20fc2ff868d095a 0x272c42686a90dd6 0x3d342fd8cc91082))))))) (q (q (q (w 0x21240b488470036 0x1b22066c6b50196 0x14dc27f86e51a6e 0x6be354857b0afa) (w 0x1c5c37284ff14dd 0xd8c1b08301066e 0x19e406681af0c5a 0x20fc354868d06aa)) (q (w 0x17ec4e5884d0dd6 0x5a4423801b1e9a 0x58435a80cb1092 0x272c42686eb107e) (w 0x21240b4801b1e9a 0x2f0a066c6b50196 0x3d3423e878f11e6 0xe435a80cb1092))) (q (q (w 0x15f4222802e835f 0x20dc272816114d6 0x3347a684ad1086 0x211c00d81af1076) (w 0x2124064884102d2 0x13fc04286b50196 0x15f42228f82805f 0xbc70383fb02c2)) (w 0x6c0d7883b09fe 0x3d344798169108e 0xe435a80cb1092 0x5f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1040433780048076967),(2,572010485164728385),(3,1769950938648330244),(5,1040455223477985427),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,139100301033524),(19,4685981958661636407358),(23,77078356048344885370822708),(26,9003029018254412923013),(28,139102785011764),(30,7342691439533838475398),(31,8302007727800624390277),(36,139102516093015),(37,69826370871355),(38,563017029469773901),(50,120960574963860),(52,1248986025297982627979650956592889713989402628),(58,65894242622850079749456006),(59,631423777755100336306609701014),(62,1139547061340799040),(66,139100301369396),(68,1144046262251348174),(74,9335034404227595763874),(78,554003234286264358),(79,68726725238869),(83,1139531666433941652),(84,1013430876867526816),(87,118761216049287),(94,47830500802579),(97,571994494808431418821982707844),(100,1148557008704012340),(101,136901278269492),(102,139100301418548),(103,117661972979867),(110,50583239565331),(124,14228553877),(125,130857387475110),(132,1787976885251268612),(133,47832111587335),(137,38387305919408949462474773),(140,139649050722388),(147,7933059317379904643124),(149,9334921800491271078035),(150,8302021209458690121872),(151,75566940623001156505206939),(152,14161494171),(159,32987496529925),(164,7674638251220450508936),(174,68727060570129),(180,139104395624500),(184,4685981958661636603942),(186,1067471872701530248),(187,123314603042287727302688800),(188,6308945958),(189,4612122914324513988628),(190,1148554810352263394),(192,135255433986211),(199,1315075283132653572),(200,1315079681447600132),(201,9076874571584802177199),(204,508960089911697440),(209,810742502202318980),(212,1819516378978721824),(215,1148557007496052788),(219,10847144907794660253702),(224,95668787273862),(225,126455515504774),(227,2398355985748044693545),(238,68726725271643),(240,5839044670),(250,626468994877572400713565511733),(253,1139534415213011092),(256,563003284902903825),(257,1806001728584532012),(259,1335409),(260,14905541226988472623148),(261,105565801316527),(262,262474118076930293647676858374),(263,131948576833616),(264,102266259734690),(265,7932757550916841644097),(266,38387859393796452441759781),(272,32038674249289998237212676),(273,9003074081739215610024),(277,101553901355201108105232400),(287,3355828239),(297,4686026999605779816518),(298,118761551470739),(315,122106193763040056035655730),(317,837766848812695697),(318,1085469776657326242),(320,8892267488468502978696),(321,106115422920873),(323,972886384317177865),(324,869296994543485073),(329,468430990793490473),(330,4362584112),(331,616566079173800146065191190732),(335,47833118318632),(349,1004372544080191591),(354,846777897163456660),(359,1121523314164293729),(360,314470019275912682452529242134),(371,614076597166954545915079491744),(377,14905478176593689296928),(378,772461571086648777962789929294114165142384245817313902596),(379,864796144500637868),(380,76774980764684476340158606),(381,9076811514592278274198),(382,9076897086833086128283),(402,1342316552),(405,9002880403865561612461),(407,5071211541165059928804789669240997),(409,123154966773793),(421,106115691282594),(423,140200551743650),(424,279806488733480985624857550880),(425,57181517570055),(436,9003074081739215569064),(438,468430992672546863),(442,279806488622746471938415394838),(443,6980034645),(444,80273342496835),(446,1947346557761475254684861759275012),(448,138554573168781),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(454,178125984538628),(460,1013428677710028948),(466,6912925703),(467,1468220762757849094),(468,1468229558850871302),(477,1040455773166313607),(478,1035945575865442438),(483,563017030140862524),(495,1513271053555212304),(498,15053020595190753755202),(500,923326993851793540),(502,7969961822627216236564),(503,932334193106534532),(505,2150170653798360943369593620054020),(506,986377388634980484),(508,119860593524899),(517,38387859393796452441923629),(518,1076480171736342663),(526,1121517267924459668),(529,117111948624008),(536,121510062096436),(537,72845492181505483783929908),(547,436900846203306001),(554,136904701411492),(558,114905475416129),(562,8302016732799110881332),(573,14757800630218742456338),(580,127008694296791),(593,990910679573102740),(596,4888632707161250827652746806550580),(597,4161183751),(600,279806488991789446951831347232),(605,1080956829100482672),(609,2211045118801780238390740591689772),(612,999917878962077846),(614,74357461301979627019059332),(615,140202229817479),(628,52232909922324),(631,572007736318550042),(633,623989487615682896509439221908),(636,1099010815733375172),(637,1148538315932745878),(663,138553499295956),(666,53332622876737),(677,12913288357932669026375),(679,631414709962848949953109344308),(680,8302021240249244057760),(703,2150145892881401568039396918345732),(705,1121518367436087494),(709,1121518367436087446),(711,8389042212),(714,15839297700),(717,21103644531929143014340069997037010948),(720,472934592031678486),(728,15101255815),(729,4686036006804967399511),(730,1121527164602138726),(731,572025879535558743),(732,53332018733109),(735,68725181653069),(737,1116968032187777040),(738,118211795411091),(743,999908529421893767),(748,11207688245),(749,139104395132992),(750,508963938873499696),(751,62126769553425),(756,1639371844329504812),(757,37480722275684918933962796),(764,1135039063399170220),(773,69825498636353),(774,122609976647877),(782,1144046262788341966),(783,132505782591621),(784,1080995317645164718),(785,1144046262788145326),(786,1144045712428351662),(799,9298280536464986382505),(810,572019281996005417),(811,1022438075987951764),(813,69827377741886),(841,8117540287063797563573),(842,468400752277356551),(843,32038969451239472898433028),(849,80273342496881),(850,69825297096763),(851,15053110685878018850874),(856,1148553160883421371),(864,32040297783470157602545670),(870,2662693),(879,9408938487307757568178),(907,5132063721736688662495436910100668),(909,7181320245),(910,1751936540138848260),(911,1751958533056086060),(912,68725181423666),(914,1823994134176776196),(915,1842008532686258180),(916,81919790981188),(917,19948751844240868136501252),(918,8855473088856117289024),(919,932341890627543176),(920,3318029),(921,3318031),(923,3318043),(925,3252517),(927,3350821),(928,3186983),(929,459414994304696340),(930,3252519),(932,1769972931565568044),(933,14352044320389790793794),(934,5704785973),(935,14499618272979467206722),(936,1819512527466643500),(937,1842030525603495980),(940,3350833),(942,3187007),(947,468412297619251205),(948,16979255381),(950,3219781),(951,3252549),(952,3318085),(954,3252551),(955,3285319),(956,3318087),(958,14794766178158820032578),(959,14942340130748496445506),(960,14610298737421724516418),(961,76775866424604137023193254),(962,3318097),(963,3318111),(964,1135039058835308677),(967,14765711573),(968,34156065411130213231935494),(969,8389361717),(970,756685010740740136),(973,954843394345042004),(974,864771401797632064),(975,572025878461669447),(976,1134987379439861884),(980,563017030879158349),(981,1085494516943822983),(982,1143994578694602878),(983,132506252386440),(984,959381083128144017),(985,1080944183911415920),(986,963850593599782998),(987,1035908187637710950),(988,1008886589873487968),(989,1121527164602957921),(990,37783101318059662709923844),(994,67),(995,810728206269186100),(1000,4686035998007800537120),(1001,1117024657507065953),(1006,123709823819986),(1008,1121520016703504534),(1010,132505581297871),(1012,810742502202318997),(1013,73752813807623138194727004),(1014,15053034108739421585474),(1015,2150098844208105591415719610859524),(1016,69825498636373),(1018,1139511872942579848),(1020,572025877991931983),(1022,37480722203628425615786028),(1023,4058752127208035762239),(1024,544994385696464934),(1025,35738288988177),(1026,1013430876867133585),(1027,8892371098751481864388),(1028,138553499295951),(1030,563012080190726176),(1031,1116972980930379896),(1032,5172638446277990141194655717916862),(1034,6510329941),(1035,54168272163194087940543309825207550029),(1039,9150242661430939549736),(1045,563012080190865453),(1052,1117012568181407864),(1058,1085491216529735720),(1064,1085491219751043205),(1070,68725584339004),(1076,9076770979995400183955),(1078,8855473082259450224692),(1080,22541464928263),(1082,7859141737249454235781),(1083,270245116848013317),(1084,3837314625581896466439),(1085,508963935249268753),(1086,103908211294240),(1088,32039670540121858879045636),(1090,1108004270019068039),(1093,1085497816821301384),(1094,382843355748802580),(1099,14462814842529937571886),(1107,68726725025851),(1114,342311506039324676),(1120,19948751857751667018612740),(1126,69826572197929),(1128,436899746557763616),(1130,4501469469831491633191),(1132,69827176546369),(1139,46732801212438),(1140,8855473075661977755750),(1141,563009333223923780),(1142,69825297276990),(1143,46733271146546),(1144,5704745013),(1145,1148536666665402575),(1146,468430990793293846),(1147,7969952805530478215300),(1148,131401304367238),(1149,5838733332),(1150,572024230469492798),(1151,5172633491494854327312983245717658),(1152,8254898198),(1153,4685932413567103205380),(1154,106114952658996),(1155,9408839395470833500310),(1156,123709488226454),(1157,972894631594729605),(1158,1116962534965780577),(1159,1040450275138724036),(1160,126456656355462),(1161,7932910682650155450420),(1162,1108018014988288207),(1163,136897519943744),(1164,131400163369054),(1165,977386680309416000),(1166,810742502202318983),(1167,262472306053458114634320543810),(1168,65288635762665729982890036),(1169,4464621033075656753200),(1170,1139544862318411972),(1172,1040450275608510614),(1173,222655533981702),(1174,572017632124526614),(1175,9003024536647971258573),(1176,999917878961684615),(1177,69827176415297),(1178,1148541614467235975),(1179,134156593676493),(1180,869296994543542434),(1181,3557064724),(1182,42041906573270440252408935167459459104),(1183,136905774579798),(1184,139103724535895),(1185,262470492037476332793191841836),(1186,1108012517093523543),(1187,9002970478057333629075),(1188,1121523315103932585),(1189,968383332164452484),(1190,3579051173861910544396),(1191,563003285440045109),(1192,118761014739080),(1193,572010484829126688),(1195,69820151979125755559075862),(1196,69825498669118),(1198,2150190453584585897409895756611588),(1199,1144006668691431464),(1200,4612122900578739322892),(1201,68727664812085),(1202,47833453740054),(1203,8389402718),(1204,1351733),(1205,508942496181854240),(1206,572019279445434400),(1207,134155586535533),(1208,88515048603696),(1209,594280738733010265543226875956),(1210,69827377725500),(1211,9298258023415256064196),(1212,134155586904269),(1213,1085498365838753873),(1214,69823350833184),(1215,69823350849574),(1216,136905708208312),(1217,572025878327337013),(1218,4026966052),(1219,9003029011654390005852),(1220,15168348324),(1221,74357940935341590908985522),(1222,5839044627),(1223,68723033915428),(1224,68725651243059),(1225,414377898989232148),(1226,134155922120837),(1227,2271904730338006202848682145497134),(1228,69825297129494),(1229,2147647507),(1230,4685941425713019625513),(1231,508960088569323561),(1232,4161183782),(1233,752191854459879465),(1234,218257487486980),(1235,88255421988844984502124548),(1236,9298258023415256023236),(1237,76171182140342292813521032),(1238,1139514621721690274),(1239,1067415241073754160),(1240,12818202662),(1241,68725986951233),(1243,11207589910),(1244,127002116546622),(1245,4094124070),(1246,139104597328077),(1247,495453140528119846),(1248,76473634987712128386293907),(1249,58337681405932864185581713),(1250,53330676531248),(1251,137997098778716),(1252,130300517498972),(1253,8855405528265039667252),(1254,53332153114644),(1255,572024230469156911),(1256,2576168108166656024956687278940204),(1257,69827377856604),(1258,69823350874150),(1260,50583239802933),(1261,53332018872373),(1262,8523227183),(1263,508942496047636512),(1264,57181517258799),(1265,5838635016),(1266,414377898519330836),(1267,563000536660975669),(1268,53330676531260),(1270,5838979110),(1271,1013428676568686728),(1272,1148555905367113890),(1273,262463237744544753136515039236),(1274,990910679572979859),(1275,69825498636358),(1276,3557081110),(1277,1121515615501844520),(1278,563017031214399533),(1279,3557031944),(1280,572025879736623164),(1281,67625804152854),(1282,114905475416096),(1283,1787965337157812228),(1284,314473646348514927369418973228),(1285,136905037201604),(1286,6510256210),(1287,69824558932006),(1288,16711868600),(1289,9003029011654389760085),(1290,132506654990502),(1291,572019281593114665),(1292,53329065590801),(1293,5839142982),(1294,5839167558),(1295,5839003668),(1296,10133946406),(1297,74357940935341591244529842),(1298,29139205685253),(1299,10133700628),(1300,563017029805252677),(1301,277331515939624790701357154348),(1302,9076838537839242789014),(1303,68725651431484),(1304,1139516820677443636),(1305,5704687652),(1306,50583239688245),(1307,76773430936398773606686772),(1308,50583239565348),(1309,563009331411722260),(1310,4026966036),(1311,563003285440167968),(1312,1783483730447679532),(1313,6308945939),(1314,9408965512754617892927),(1315,563009333223923732),(1316,869298644079460514),(1317,563000536661000252),(1318,136897654390896),(1319,8892344071655957889076),(1320,382843355278901268),(1321,53332018855968),(1322,6510256196),(1323,46732801359908),(1324,311992929976338370547801489474),(1325,5704515592),(1326,6510256136),(1327,22542136016913),(1328,139103388934308),(1329,69825297104934),(1330,53332018872340),(1331,13355376725),(1332,124259109470341),(1333,53332622876704),(1334,6510329948),(1335,122602056810528),(1336,563003286044188704),(1337,499956188252192790),(1338,9408965512754617868478),(1339,1148553160883396798),(1340,1112492474403037348),(1341,562985690569449504),(1342,2535563672762512274618840083185730),(1343,69827377766453),(1344,7859209291242790887558),(1345,53330676514864),(1346,136905708183736),(1347,563000534983155732),(1348,139103388934313),(1349,1067415241476603952),(1350,9187519004479382159494),(1351,1024053),(1352,8389042226),(1353,66498779337645340180627590),(1354,9371909852130196578344),(1355,74958714018894319236644896),(1356,999887088206897294),(1357,9408947486809692741782),(1358,77078097897519443577839794),(1359,311992929939422362203222278210),(1360,62128917282833),(1361,959367887847833733),(1362,130300517253180),(1363,2150158270771006118243477641109550),(1364,9002984003701568995476),(1365,1148541614467727558),(1366,6376087637),(1367,1099002567651270820),(1368,62129521303637),(1369,5839167553),(1370,972891881876004997),(1371,279808000370424893023302664236),(1372,8389140528),(1373,9408947481861890392214),(1374,6641476453608840503348),(1375,8389320789),(1376,1144046262788087982),(1377,136904298635433),(1378,572014334193623110),(1379,68725181661204),(1380,932333093527847048),(1381,572024230469492830),(1382,135255434125478),(1383,136904701427878),(1384,563017031214661709),(1385,864790091011620897),(1386,1080930438203580457),(1387,15168086149),(1388,869298644079460476),(1389,9076883578784056729766),(1390,8389304402),(1391,495453140528414761),(1392,35735470219272),(1393,631417430045654814006472220737),(1394,495453140528185385),(1395,572019281995808809),(1396,6510272597),(1397,69827377872990),(1398,1108018014988132550),(1399,136904701575352),(1400,68726725189697),(1401,69827377668156),(1402,846777897163235461),(1403,609136323132990187280387465298),(1404,123314603042287727034376258),(1405,9408924972110560551080),(1406,8855473099851636269140),(1407,1035945576267300947),(1408,1108012517093875847),(1409,572025879736934494),(1410,1022420481855627428),(1411,140203236073607),(1412,2535563669437339004807910449528836),(1413,1022418282630906004),(1414,130303671771268),(1415,132506654630014),(1416,8302021240249378193558),(1417,9408852906269715513494),(1418,9372026932528314458153),(1419,936845490254913671),(1420,1040450275138142343),(1421,9408852906269715611798),(1422,4686017992406793510960),(1423,1080943079768596521),(1424,1071978770998018193),(1425,14228299911),(1426,5838782483),(1428,136905171460294),(1429,8855301925678172479529),(1430,69827377872958),(1431,972891881875767367),(1432,2751725573),(1433,3837206520499141869576),(1434,131948576833584),(1435,563017029335531597),(1436,9335092938925975871650),(1437,490942942623146004),(1438,507923),(1439,81919321194564),(1440,53332421550148),(1441,69825498669088),(1443,122604069830694),(1444,2147663891),(1445,468430992672604201),(1447,7969930302377627287687),(1448,1139529467276443853),(1449,1117015317564457080),(1450,1747425245675167748),(1451,981897982156210240),(1452,9076798002144061571095),(1453,21103786620222155856239404744622260228),(1454,1144034165945630846),(1455,68727664902241),(1456,7969930296329575407781),(1457,508960090381459488),(1458,62129588469840),(1459,122060287959175),(1460,1117016417612955768),(1461,38085074315869460290191404),(1462,8389484636),(1463,68727664902229),(1464,972895730905170070),(1465,68725651284027),(1466,8389361723),(1467,9408965508355497582782),(1468,1745059),(1469,1117010915222388856),(1470,69827176046639),(1471,118761551200403),(1472,4685972942114318180374),(1473,9999482888),(1474,1013430327111753908),(1475,277330608654923736974124138512),(1476,72539681652918763341316112),(1477,127008492937429),(1478,1108007568553975958),(1479,972894631460651144),(1480,8855504620655411175605),(1481,1134986277444886544),(1482,68725651152941),(1483,1004420927289540672),(1484,468430992672440327),(1485,46731995906053),(1486,3837386691975785865248),(1487,262470492037476332790708486148),(1488,1144034166146474110),(1489,3837206516650515554312),(1490,8523702366),(1491,8523595835),(1492,56080931921960),(1493,999903581216817175),(1494,1148557009307435072),(1495,69277554966592),(1496,562985691710447648),(1497,73752592545788292178264270),(1498,572024229395554336),(1499,572025876515348512),(1500,108312969494662),(1501,2751725575),(1502,468396903785209861),(1503,1468225711097044998),(1504,127008023158934),(1505,9335047913926496256052),(1506,76170185763930494244798588),(1507,508963937866604583),(1508,999917878962077719),(1509,972895727079120967),(1510,69827377504288),(1511,972895723387936791),(1512,68727060791341),(1513,69826370846779),(1514,623995532539951399431013286036),(1515,7822077086474584432693),(1516,981902929958592674),(1517,572019281391935567),(1518,277332120402588641210264829996),(1519,8302003224201265709204),(1520,8523287566048020906046),(1521,140203907670182),(1522,14905446628855839596585),(1523,571992889958408224),(1524,981902380337037398),(1525,2515298598550982996049172416266306),(1526,9408947493957323702462),(1527,7674728292422779461664),(1528,50583642480708),(1529,4169459613797343174701),(1530,999917878961037335),(1531,1040450275608494216),(1532,1117025213370474616),(1533,563017029805154349),(1534,47830232276999),(1535,69827377766465),(1536,122408425186410819356295234),(1537,119688342092277903713206338),(1538,1004420928631717972),(1539,35738154803217),(1540,5922721114836959459402475278508036),(1541,1004420928095387712),(1542,544992182982221832),(1543,9076798001593969074199),(1544,8523395679381877997718),(1545,1080983771162443888),(1546,999917878961578119),(1547,118211795656837),(1548,119688268305298858082418720),(1549,1040453574210543639),(1550,1108004270019068111),(1551,972891332254245000),(1552,9076838540037124849798),(1553,562979093835259945),(1554,118761216065669),(1555,563003285440143392),(1556,1010196855158174857030877593632),(1557,69823350931504),(1558,68725987065941),(1559,1144046262788169902),(1560,14227832899),(1561,8523726907),(1562,1468220762757849127),(1563,4132561606656395673604),(1564,277331515423093440838376136765),(1565,1144013265761198132),(1566,2150190453584585924434242635448324),(1567,468430992672694351),(1568,7674638256168252850309),(1569,7969952820925654245509),(1570,1148538315999994054),(1571,1148554810150936802),(1572,563017030878896181),(1573,66800826099900788803485832),(1574,1035950524204638342),(1575,8117553797861740028052),(1576,9335065929974743072916),(1577,13154680941),(1578,132504910069924),(1579,9187577547977010069700),(1580,4169450606599229415441),(1581,572019281996005438),(1582,118761685311583),(1583,923346788416626824),(1584,16577495204),(1585,76171329727817778147672260),(1586,1099010815397634221),(1587,69826371084375),(1588,134156258173092),(1589,136905037242564),(1590,9076770979996407218326),(1591,123709823819924),(1592,508963387104108580),(1593,7859128219301800099880),(1594,136905171460193),(1595,69826370846742),(1596,9372031483412244439205),(1597,2576128482901506715617684325851140),(1598,69827377668149),(1599,563003285842878496),(1600,563000535318634528),(1601,2576128491667288936085707345477676),(1602,2150098845719558045365482201071620),(1603,5704802357),(1604,118761551691974),(1605,9335043411976606335181),(1606,8389304373),(1607,9224480056519031406770),(1608,1126036811544150194),(1609,491573),(1610,532533),(1611,9003002018649834406021),(1612,9187469459386929922181),(1613,6509740052),(1614,6510256150),(1615,69827377668161),(1616,6510313552),(1617,8228220748206714683528),(1618,73751743860435318383739014),(1619,3557031958),(1620,6509994006),(1621,53330676203540),(1622,572019279445360657),(1623,2150175607069896720337864199553028),(1624,563017031214440493),(1625,9408843893572164190248),(1626,69827377725505),(1627,990910679573217428),(1628,11073658933),(1629,2576128492272046993798201285656620),(1630,1108005919353659542),(1631,8302034753247350751377),(1633,140203236540623),(1634,51683154124822),(1635,130857387704535),(1636,15973802199),(1637,468400752277233669),(1638,828761848581095571),(1639,950367285595668612),(1640,57181517406249),(1641,9076798003793396162710),(1642,1040450275608395912),(1643,7181320242),(1644,15503892644),(1645,15839436964),(1646,508960088569397265),(1647,81920126361622),(1648,5704515606),(1649,5704785942),(1650,9076770979996205965462),(1651,46733271195701),(1652,14227628085),(1653,69823350931488),(1654,6510272532),(1655,9002984002601856114836),(1656,508966138500735047),(1657,69827377741889),(1658,134155922342052),(1659,122604070346817),(1660,572024230469492801),(1661,6632662411320140293001569326694466),(1662,9076798002144061571207),(1663,1121518367436087431),(1664,136904701567144),(1665,9076798001593970114695),(1666,139104396001444),(1667,68723436593188),(1668,1121530463137759416),(1669,12080816263),(1670,5838979125),(1671,292763115857453076),(1672,5838733320),(1673,572025878663061569),(1674,118761551708308),(1675,139102651064525),(1676,9002997515050206584980),(1677,118761685901447),(1678,999917329072046230),(1679,4362584124),(1680,8389140542),(1681,508960088569380905),(1682,8302034753247350726816),(1683,572025879736934462),(1684,4161232934),(1685,69823350874134),(1686,1135039063399170237),(1687,4169459613797343305769),(1688,105565532782645),(1689,121502545084448),(1690,1139543211373142164),(1692,134156258173124),(1693,972885278161862676),(1694,1085491219751534728),(1695,9335065929974743187652),(1696,9335178535360133562461),(1697,98967322140813),(1698,7674714826158011154568),(1699,140203907670231),(1700,314468809833471633322033012780),(1701,51682885287958),(1702,9335034403677772824780),(1703,1144046262788145329),(1704,1121512863770214484),(1705,1148548762367180998),(1706,218258158952452),(1707,572024229798092847),(1708,6308946005),(1709,572025878663045180),(1710,563003285440069692),(1711,123709689569415),(1712,963887429252333654),(1713,9003029034199143522468),(1714,563000534513369133),(1715,131957436235919),(1716,47834259144711),(1717,2576128482901506729126833940480006),(1718,262463237744553761983627837444),(1719,1085498366040055973),(1720,1319590975911280644),(1721,6493907013966452818001),(1722,15838257189),(1723,20771479616315401206964439781539463174),(1724,4685936918815998025750),(1725,1008926177124515936),(1726,262474421489161483201370275844),(1727,1819512527936364576),(1728,9194176532),(1729,68725987065921),(1730,4362256404),(1731,1842020080779714564),(1732,495453140527923222),(1733,9002961468658854166676),(1734,495453140527947798),(1735,69825901010991),(1736,8154433770812364849288),(1737,139103388999853),(1738,14430150804),(1739,2535603291981519605144082547425326),(1740,73752444949314405293146245),(1741,626473226744648405331644784657),(1742,5838544903),(1743,4686022496006420889679),(1744,119687567288493311217205314),(1745,69827377856572),(1746,8117526774614708363397),(1747,9335151503864080212132),(1748,563003285440184340),(1749,572025878663061566),(1750,1108016365720846471),(1751,140203907670214),(1752,32040297760945562395926534),(1753,869294245227544712),(1754,2576168108166508387948204992708652),(1755,68723839246372),(1757,309519165997544756919495245870),(1758,46732801130504),(1759,56628405936150),(1760,1135044003617439840),(1761,107761266991175),(1762,572018181947047958),(1763,14610330271413866733609),(1764,139104395755684),(1765,4612235519711716900941),(1766,5111771407403280209428415736250533),(1767,46732801286149),(1768,990909030102990870),(1769,468400752277372945),(1770,69827377504304),(1771,69826371108929),(1772,68726725247027),(1773,4685945929314459115542),(1774,1139543211909054528),(1775,563003285574426692),(1776,572024229798355023),(1777,8302025743299115614368),(1778,68725584339012),(1779,33853944816841031409844268),(1780,1040445876286398599),(1781,8302025743848468381841),(1782,149741855825782718108185127149784916967428),(1783,67076786634771),(1784,1144053406526062688),(1785,140204711870528),(1786,9298244455434923278420),(1788,6641575533350331662388),(1789,4169450606598088564777),(1790,12027628455864977121286),(1791,140203907670055),(1792,69825095983126),(1793,16912310364),(1794,1315111018065862660),(1795,981897982156111924),(1796,311992929976338370547667230786),(1797,21103969149531606475260609450996088876),(1798,1819512527936544812),(1799,122106119944513272555053088),(1800,3837138962656239214599),(1801,1135026966690889852),(1802,1135030815786934396),(1803,1639371844329447468),(1804,9076870067985174610088),(1805,140200685469792),(1806,1099010815397568681),(1807,132504305901737),(1808,981897982156013608),(1809,47831507533831),(1810,563009333223759925),(1811,3911115110478942609429),(1812,1135006070466060309),(1813,382843355815747604),(1814,127006747828393),(1815,1067465824917815432),(1816,4612109407376003186714),(1817,62126769430560),(1818,10847144917140509089798),(1819,7114252373),(1820,936862535100989575),(1822,4685981960860726730799),(1823,1315097823993462788),(1824,1135042911891194052),(1825,9335016377178527531072),(1826,463924093772226582),(1827,1121522759509000256),(1828,76171329727817776872530084),(1829,508963939410526255),(1830,53332152950804),(1831,19948751938817560292696068),(1832,508966138500735024),(1833,10805239828),(1834,382851049645481989),(1835,16174915748),(1836,67959316887795806112162140191086559278),(1837,609139345632452554493869236386),(1839,8486475169086804394118),(1840,127006881923183),(1841,5172633493308612027649046307143830),(1842,15839076485),(1843,3136216737647807332357),(1844,126455716831366),(1845,2535563671855448907461402672087084),(1846,38085074315869460290175015),(1847,62126769537041),(1848,114362363207689),(1849,3911124121526622322720),(1850,74357940935338842264133787),(1851,117268202818066882914058244),(1852,262463237486290336104581316612),(1853,572019281995980887),(1854,1013402285940146216),(1855,4169459613796068098093),(1857,65288635654557348558962711),(1858,262472608211103519599786893318),(1859,53329065574417),(1860,14499438108649581494276),(1861,262474119257666047147430453287),(1862,123709689569413),(1863,9076838540037124849815),(1864,16979878000),(1865,508963935249285137),(1866,8855247895680609230900),(1867,986392784616775858),(1868,936836693155217543),(1869,2751627281),(1870,1108009217821393103),(1871,46734747738132),(1872,238718270792957957),(1873,69825498456124),(1874,136904701239431),(1875,118760544469125),(1876,32038969482772916761436166),(1877,364829504176177156),(1878,1121514519011033236),(1879,8486511172590022500448),(1880,1080956277666685031),(1881,4685968447862754230310),(1882,9371981909726180876393),(1883,9224371956933029675195),(1884,252569087675446006927650267140),(1885,124809201172684),(1886,8855473082259047522356),(1887,123157382332449),(1888,11953904540962991472644),(1889,33551602663466231138934790),(1890,47830903455763),(1891,896276805966422057),(1892,9335047913926496157736),(1893,69822545518633),(1894,69823804983961882663182534),(1895,1017934476562047109),(1896,1139547053220429888),(1897,127008694264018),(1898,68010121102126211715580016),(1899,105564390883361),(1900,15503892517),(1901,9335169515514951745656),(1903,124259109511301),(1904,127007888580741),(1905,1819512527936528430),(1906,127002116546625),(1907,8855391985029087920169),(1908,292763115857379348),(1909,127002116628567),(1910,9076820523440800456902),(1911,35737685041172),(1912,138849662396997036119403980612983727472644),(1913,119861063303365),(1914,1416251146015577968656245512340924377781076034),(1915,1099008065612054692),(1916,1139537711398051893),(1917,53332421566496),(1918,76472749417889752642257060),(1919,1076479072627450006),(1920,139104396042404),(1921,1139531116745236676),(1922,626464763231352853645369614469),(1923,5838905376),(1924,6510272565),(1925,53332152754193),(1926,68726725247041),(1927,1085486271345246344),(1928,4649142514806572949550),(1929,56630687875113),(1930,98966181159044),(1931,65894242622850078675615876),(1932,572019281593229374),(1933,2251609936497372893390938084573223),(1934,2147663877),(1935,15089828501748629823497),(1936,140203907670151),(1938,132506655056079),(1939,557138912105542943020330418228),(1940,35737148137504),(1941,10000015447),(1942,972891332119953543),(1943,4685981958661636169750),(1944,14905478176593689411616),(1945,959367887847587973),(1946,62128917159968),(1947,1010196854899879905402200621122),(1948,32039928803546090067722260),(1949,15089828503949330661380),(1950,292768063793922070),(1951,32038969482773466383122454),(1952,2535603291981593446170170386497582),(1953,76775866424604137023455430),(1954,963875880353570880),(1955,9335016377178527694912),(1956,1139533859148005463),(1957,9408843898519966613556),(1958,1139528365549494324),(1959,69826370871318),(1960,83021651624001),(1961,572025878663061589),(1962,50583239294995),(1963,563000536660934676),(1964,98531513050719486512644174),(1965,68725181480980),(1966,68725651447868),(1967,1013431426489106595),(1968,1824004582758588422),(1969,7969723103255637049476),(1970,1099010815733301421),(1971,866596112242166784197556568142),(1972,136904701550776),(1973,59927746158624),(1974,563003285104599072),(1975,109408319889449),(1976,972894630655205523),(1977,1476558865),(1979,69823768085966836678950964),(1980,1135030266232520913),(1981,1135039062996590796),(1982,882795695307456572),(1983,1008905280966860852),(1984,8389304385),(1988,1004420928095289396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8bc29b82f70dc9 0x1b2420f816114d6 0x19e42f9839108c6 0x1aa47a6868d06aa) (w 0x212400d81af1076 0xb5a114c6b50196 0xcdc1d085a90c9a 0x153c37284c701fa)) (q (w 0xe401782291e96 0x1f047a6868d019a 0x6c35486791b36 0x3244208169108e) (w 0x21435a80cb1092 0x8a42378a0c8453 0x20ea114c1af1076 0x11bc24881af01c6))) (q (q (w 0x6bc41d84ff005e 0x9b45998360805f 0x19c0b080831032 0x1aa433c8d9b0f82) (w 0x2140b488470036 0x8bc01c83d6845f 0x20ec247838b08ba 0x16a2117c01b035e)) (q (w 0x192c26382698742 0x143c117427f88de 0x33401c8f4b04fe 0x6bc41d8f4d0d1a) (w 0x32c42480c91082 0x1b220d7c0850d6a 0xf9c2f986210416 0x19e4114802f035e)))) (q (q (q (w 0x5a400d86a906aa 0x1bac41f402f8192 0x16340c9402f805e 0x1874311868f0762) (w 0x64e7a884c88193 0xec4420833f004d 0x375c29b81930742 0xe4066802f109a)) (q (w 0x3d340b488470036 0x21435a80cb1092 0x13245b389128037 0xeea01cc537005f) (w 0x220424740858b1a 0x1bdc31240cd81ce 0xebc21141698c86 0x2fc1c2419380f6))) (q (q (w 0x6be2c18cff0b16 0x244a105c5251c0d 0xa8478d4229821e 0x352459682d705b6) (w 0x3452117ca6d0a76 0x3f411742ab88fa 0x2102117c843106e 0x8bc265868f1c16)) (q (w 0x15e45da8b430a6e 0x56c4ba830d0642 0x14ac41f884b0d3a 0x210c41b84ff0a4a) (w 0x17a2117c3fb08fa 0x1a3c59688410bfa 0x30042658d490f4a 0x29b410f85370a76))))) (q (q (q (q (w 0x11f4421883713a6 0xfec17bc51512ea 0x56c5da4327907e 0xc9e41f869d064e) (w 0x11f41938c8b1095 0xf9c23e8f27045e 0x11f4793422f87d6 0x20fa193c3eb07ce)) (q (w 0x8bc07e83271936 0x2f62117c2ab01a2 0x100417b43278fc6 0x3284425854113a6) (w 0xfc427f8bc30af2 0x47c07e84c9064e 0x8bc0ad82ab01a2 0x128401e84fc85ef))) (q (q (w 0x197419382f706f7 0x1f8c26484cb0ca6 0x47c07e822f08fa 0xaac68580d102b6) (w 0x378a17bc22f1f12 0x1f0423280931896 0x4840aa815700ce 0x2422193c0d1023e)) (q (w 0xaac703832701fa 0x2e1411782f7107e 0x8be26a82f7107e 0x3cfc751821706c1) (w 0x212a155c167067e 0x8bc42685150dda 0x8bc37c884c85ef 0xc9c17b883e864f)))) (q (q (q (w 0xfae33a8c5685ef 0x20fc00d85151095 0x8bc426855507ef 0x108e00d884a883f) (w 0x325c25280bf15c5 0x11f42698b1b19fa 0x6bc20e445d8d1a 0x119623e84d71932)) (q (w 0x2134423845d07ed 0x107c17b8835045e 0x1bd442642f789fe 0x108c5278f7e87ef) (w 0x82a17bc67f05ee 0x106c2c3420b8a3e 0x17f475944138826 0x107e2c68a888837))) (q (q (w 0x79c2e083c308a9 0x78e343858d03c6 0x35da22ec0e51d11 0x1af435f86451732) (w 0xa6c2e38a3d01b2 0x8c49d40d9863e 0x3a6225eca2501ca 0x101445a450188c6)) (q (w 0x262a2a7c4930922 0xc644294583890e 0x164c11882cc8c3b 0x202a118c681033e) (w 0x188e0bf82071e02 0xe0a312c68118c9 0x1eca316c59714d2 0x18b40d086c38d46)))))) (q (q (q (q (q (w 0x81c405462d8d02 0x1e965b788308e47 0x358a3d9c26d1571 0x52444c681033e) (w 0x3d6a489c617153a 0x1da4411492781c6 0x67c6d349559042 0x2c7c595495b8d02)) (q (w 0x26d664688629317 0x22b24ebcef30b21 0x1c86447883d0e42 0x27ae41d83771079) (w 0x22aa4ebc67f13ad 0x129a512c89b0ed2 0x38c2527c47f1a16 0x3882534c4730a0e))) (q (q (w 0x3d92544c51f0a4a 0xf5a54ec67f0726 0x10044a14ae388c2 0xd8c1af86bf0472) (w 0xc9258fcc8116e6 0x388c5034b2781c2 0xa9c3514b2b9662 0xb1434081a10592)) (q (w 0x81c587880a9667 0x81e1038e909017 0x1fac1664b0f9026 0x3a424687e30d02) (w 0x6140bf818301a2 0x19fc64741858716 0x1fae3468a9a891b 0x2a6e16b8e3505b1)))) (q (q (q (w 0x1f1a066c0cd0929 0x86435d4b45890a 0x2baa5a6c31706ba 0x20e25b7c65b048a) (w 0x7025c2c51f0a4a 0x3ec220805b049e 0x23a675888e89787 0x251a2dac59d0b69)) (q (w 0x188c59c49478d06 0x26f633c89bc8c47 0x24ba59cc0f31e65 0xd24095492f89be) (w 0xd260b688048257 0x201a402c4e11911 0x11f45ef480789b2 0x17ae2e885ea97bf))) (q (q (w 0x133262bc3b71d99 0x117c7bb44cd8d1e 0x2f762e98bdc98cb 0x3b52644c5cb15c9) (w 0xcf479e43f987f2 0xcbe340832e9917 0x3062647c5c91e5d 0xdfc2bf4c1996da)) (q (w 0x12c60b084b08aff 0x3d8a58fcb6d163d 0x2372583cb07132a 0x231a64cc8310b9a) (w 0x19c4f14c9b8b8e 0x326e64d88dc9983 0x123c2488b6d1c4d 0x13e61c884f89a6f))))) (q (q (q (q (w 0x217404f8c3917e1 0x217623883db0a0e 0x190c2de82491c31 0x1da455f88e48493) (w 0x1da44698e369873 0x35de18b8c069ac7 0x1b0a6d3cabf1ac5 0x85c6d14db9801e)) (q (w 0x62e0c581d50432 0xc746d1821d1309 0xf9434e8e589baf 0x382e1908da29bef) (w 0x3c94244839107f1 0x1af21fcc627100e 0x2152273c69f09ce 0x165a403c8531b4e))) (q (q (w 0xbb416b4e27872e 0x1a3c5664e3185de 0x26a41dc8aec959b 0x106423f8387002a) (w 0x163425184a71ee2 0x66c1df82488773 0x31a42c6868f0b76 0x12d2124c6811a72)) (q (w 0x1b060838a1b0d82 0x383a576c2e11a11 0x383e71188fb1ec2 0x38d603880e70241) (w 0x38de3b480491125 0x247a71dc5eb0c61 0x10a43cf4e5989d2 0x4d409b89748f3f)))) (q (q (q (w 0x109c2128aea826f 0x20c402488209cbb 0x8f412285ae9d03 0x3a461888d1e9d13) (w 0x212a758c1071159 0x218c4728ac31a56 0x3ac4418870b0de2 0x1a2426d86989587)) (q (w 0x212a561c6731586 0x239419f82e11d22 0x2b0c17188630de2 0x58c6564ac39062) (w 0x2b0e4668ac2995b 0x2392748c2c119b1 0x15b46e08ac30de2 0x2f7a561c56d122e))) (q (q (w 0x6b447a4dc1873e 0x2b5c42548f58b96 0x384c1d780e10f42 0x2dfc68a851f0cd2) (w 0x137c0688c6f0732 0x3ac64568da7113a 0x3b3623f851f0fb9 0xe4c76ac4df07ad)) (q (w 0x369c44e8ecd1c2a 0x33064568eb11982 0xe4c7668e150799 0x369c44e84df1982) (w 0x24e40f44cc1915a 0xa0e16e819b0506 0x24b270ac1650fb1 0x2b1429f8eb18b4e))))))) (q (q (q (q (q (q (w 0x85c4f44edd820e 0x27a60b38f3f138a 0x1d4278dc31510c5 0x221c4698f1b1256) (w 0x3c6e4318339067a 0x14e40db86a711a9 0x290c15184b70396 0x1c943a28479164a)) (q (w 0xcf43a88a410ea6 0x367478d83630672 0x47c1558f1d0246 0x234c443810713d2) (w 0x2302353c86302ce 0xd8c3538261180e 0x48c78e8d9d1e36 0x218c0b389e9023e))) (q (q (w 0x1a9e083888711a6 0x317a3a2c1071af1 0x19c6d948d58722 0x36bc77588e493d3) (w 0x137c1e288ad1176 0x68c0788b7f1b2a 0x2a7466c807f0f42 0x231c64c83930f56)) (q (w 0x239262fc8310b96 0xa9c246868b13ee 0x2a0462787a109ea 0xe4c2c6881315ae) (w 0x212a246c47f0742 0x22b4709848d1e12 0x37d41e884d5075a 0x13e43d58c5f07ae)))) (q (q (q (w 0x231c245867f0726 0x20c464c846b0b96 0x157c74784d08f57 0x384c62fc4830d1e) (w 0x163479283b111aa 0x235403c8c2091ab 0x369c45683b10d1e 0x163464c87ab113a)) (q (w 0x1eae41885cb118e 0x1f642338f0b1175 0x235664c88310f56 0x20c43d58f0b0fb1) (w 0x137c4878e128f57 0x23543d588bb1d9a 0x227433f839309f2 0x172c4638c991ac6))) (q (q (w 0x11841e847ab9062 0x15c62f8e130722 0x2b341d888d59842 0x22b42c6868f1e4a) (w 0x20c42e588c70f56 0x38a474347ab9932 0x3c9434788d4921f 0x352a46ac58d159a)) (q (w 0x18445e181a50a6e 0x22ea308ca1508b2 0x18447098ecd1dd6 0x227433f84f9020e) (w 0x239446a88ad1ac6 0x32a442546119b5e 0x41c76688bb091a 0x227433f84f91c26))))) (q (q (q (q (w 0xeb41da88ad1ac6 0x1fa2246c6110762 0x32ba308c0651526 0x12dc25988790202) (w 0x7401d8c6f1176 0x184423784810f42 0x61c116841907f6 0x33641c985911352)) (q (w 0x22b46b1889d0cfe 0x234c1d083b1076a 0x1eac4188813110e 0x3732308c48d0b1a) (w 0x1fa62c68cd90726 0x212c0c38e291275 0x184432c87e9113a 0x243c3ec4879891a))) (q (q (w 0x89c48480ad1176 0x15c02f805b081a 0xe043d085f91c26 0x165c2c98e270722) (w 0x22b4242848310f2 0x17043f4889d1b4e 0x20c433086590b76 0x16e308848d0b1a)) (q (w 0x134421e85671e85 0x369c4568cc90d1e 0x19fc3f448798b1a 0x22b43478e8e8fd3) (w 0x1fa444e8da710f2 0x1844246858d00b6 0xe44717859080b7 0x39c2858b9e90f3)))) (q (q (q (w 0x13442378493091e 0x384c210843d1682 0x234c62f85b11176 0x1a3c664858d110e) (w 0x21e44d4838b0086 0x1a3c7478c2100ae 0x16346d388ad159a 0x16c3408611091a)) (q (w 0x23943458c2091ab 0x21ec3ec8eeb00f2 0x137c26a88bb115a 0x61c4d48c6310f2) (w 0x235444e8cd90726 0x2374308805b0d02 0x1eac418858d091a 0x18466d0817680b7))) (q (q (w 0x362a46aca070e4e 0x143c44e490f8cb2 0x6b45f188c6942b 0x24ac4cd4a93834a) (w 0x5645988d7f0e4a 0x9d478c84b09337 0x24ac3aa812500de 0x2774771871f0e4a)) (q (w 0x40c07f897d12b2 0x3a8c1558305062a 0x40c4cd833f02ce 0x1f1446984b18556) (w 0x12c63e284b08eab 0x4925e1c15b1ce5 0x3db264cc11f1e3e 0x14f429c83e515f2)))))) (q (q (q (q (q (w 0x3446ca4c299852 0x25d26bcc0fd023e 0x140c27785790266 0x14fc5b744ef8a7e) (w 0x1a346bc8b8c96df 0x21342b3822f109a 0x2a826bcc15b045e 0x212c3e08d7f8a2a)) (q (w 0x88a6c5c9051e9a 0x18cc2f0858d0cfe 0x268c2de422384ae 0x27ac345858d19b2) (w 0x326466587269347 0x18dc2ba8af91c46 0x14fc6dd8a6d1486 0x2134302860309de))) (q (q (w 0x27ac11185fb1346 0x362c14588191d2a 0x189c41b884305d6 0x24147a6884b107a) (w 0x332c46a422384ae 0x59410081050202 0x3a543e08a191d0e 0x88c49c82891032)) (q (w 0x189c41b88430fc6 0x24147a6884b107a 0x11a465f410584ae 0x88e26f815d0f82) (w 0x28fa144c1591799 0x1d4c61442eb82ce 0x1bbc423880d0aeb 0x344c4268339067a)))) (q (q (q (w 0x241441a80cb02ce 0x24e641b88430d22 0x15d24d1c25d1389 0x268c0b38bb11056) (w 0x32c3488905106a 0x32a2bac843106e 0x1a4448288350632 0x1a44482883506be)) (q (w 0x1a44482883502b2 0xe6e1cd84a29057 0x241441a86f11875 0x1d42415c82b0d22) (w 0x3e43c44c3b9ec2 0x119427e80c70426 0xf5a063c4830c4e 0x8a407cc3970102))) (q (q (w 0x334c35780c70862 0x20d43f183b317b2 0x189c34487151e96 0x241441580cb0d6a) (w 0xe5c01740c78d22 0x31c26386691352 0x1ad431387151e96 0x20ac34486730196)) (q (w 0x1652017c691120a 0x25441e681e70822 0x104407c40c78722 0xbc11481e79cca) (w 0x79c10984851576 0x1c5401780c70766 0x20d406586b51422 0x1a244158691120a))))) (q (q (q (q (w 0x33dc265402f8c4e 0x20d4065884d0452 0x12143448691120a 0x211c37783b30f8e) (w 0xe449941e7805e 0x79c377884d0d3a 0x1a4448288350196 0x3e201cc02f108e)) (q (w 0x241441a82eb0886 0x32c117883b0d22 0xe601c882b107e 0xe40f3c6ef1099) (w 0x2842017c02f108e 0xbc348890505ca 0x333c0198988805f 0x20343a940398cd2))) (q (q (w 0x30a42ba8339067a 0x32c41b8843108e 0x20fc0b3802f107a 0x1a4448288351056) (w 0x32c3778a368863 0x20fc3488905106a 0x10c4017883d1056 0x4be067812e805f)) (q (w 0x1e9c1f285e9013d 0x20fc49c85748863 0xbc26e883d1056 0x344c0f388468aeb) (w 0x32c48288350aea 0x20f4348882b107e 0x368a017c02f09ba 0x11bc3ee40cb9ed6)))) (q (q (q (w 0x24bc01f8cce83cf 0x33641c989a907ce 0x137c313867f0b1a 0x1f0403f8d44807f) (w 0x104443d81050346 0x61c6a1883f045a 0x336401f85911352 0x16347a688190726)) (q (w 0x21244f5867f108e 0x1454650403f805e 0x15d620c89a8820b 0x1aa438c47898b22) (w 0x10c45b98752901b 0x24167c084229057 0x21247a68d211095 0x15f2499c22f005e))) (q (q (w 0x24e628a8319163e 0x8ee11b823b0b5d 0xd824a8c42514b1 0x1ae211dce890476) (w 0x28de28885770802 0x2c5a3d8c46b0f61 0x10c255dc29108d6 0x82c6924b178ea6)) (q (w 0x125258fc4df1c0e 0x20dc5154cbf826a 0x210c53685410a76 0x309a67bc83b0a1a) (w 0x1ae410f8cf702b6 0x20ec286869d0d7a 0x2134313801b1096 0x20f267bc83f0dee)))))))) (q (q (q (q (q (q (q (w 0x2102692c83b1b4e 0xbc42485cb1a8e 0x8ec38f4d459032 0x22d41c6804f0ed6) (w 0x2dc5698c271902 0x20ec2868b731086 0x2fec17a423b906a 0x10ac2d18649166e)) (q (w 0xb6c47a82d9067a 0x123c5de823b1b12 0x212441a88430922 0x6b441d850d005e) (w 0xb6460785ac8477 0xbd6327846f0c96 0x2bec42081ad0476 0x20642b3868d0c4e))) (q (q (w 0x8ee692884d1a8a 0x8ea2d1c33d0e3d 0x20d441d850d196a 0x8ee41f8cf70846) (w 0x20d2569c02b0719 0x32ea482c83b120a 0x179457583451b96 0x30cc286869d13a6)) (q (w 0x6c4e5884b165a 0x27ac41d88371086 0x20fc11d88471d2a 0x381257dc02f1092) (w 0x2fc4011838d0d9a 0x177454f81d903aa 0x87c5b5825b034e 0x20dc42186bd0d72)))) (q (q (q (w 0x6c425850d06ee 0xe343b78dc696d7 0x123c69b802b0bba 0x191c34f86a10922) (w 0x381c6a18500981f 0x163462f85951842 0x5543e088410762 0x10a42be826f1912)) (q (w 0x206421084450bba 0xb9a137c02f1092 0x554426802f069a 0x143412b862f0afa) (w 0x2832173c01b1096 0xb9c3b387bd08e6 0x2134346838b04de 0x1ae42f086bd0602))) (q (q (w 0x212c2868843181e 0x20644238e950036 0x2102137c02f1092 0xb9e0d281ad159a) (w 0x9bc45a862b1c21 0xa8c248848f0056 0x2dac16a82db0c9e 0x3a544218c0f0d72)) (q (w 0x14341aa802f1092 0x211c173801b1096 0x4d4523426f9032 0x143461385e30d7e) (w 0x1ae43238d368a03 0x1dc47604a0d813e 0x381439c873d0e96 0x18bc0ec81d50046))))) (q (q (q (q (w 0x9bc2bb8445141a 0x212c28682e70a02 0x3a5441b88430036 0xbc4248819108e) (w 0x3a544f5890515f6 0x212441f883b0476 0x14443a7423b805e 0xd1c6dd875f0d72)) (q (w 0x14e432482a10c02 0x5e416c8d8905b6 0x9be08381ad0746 0xe8413787e91081) (w 0xd5435a88371086 0x35e441e86f7108e 0x2102137c819109a 0x1bdc1378f13007e))) (q (q (w 0x20644268d79107a 0x3612137c83f0476 0x13546ca80d11d06 0x266a173c48b095a) (w 0x20dc42181671c46 0x20d440c82e7107a 0x9be41f823b04de 0x378423784a91081)) (q (w 0x8bc41e869d0ff2 0xd4c0c587268a03 0x35244cb83e5035a 0x2dbc41b88470a02) (w 0x28dc32d8a430b6e 0x13bc1c9869d0a7e 0x2064421822f107a 0x189c01f89728317)))) (q (q (q (w 0x20f468988350316 0x8ec41f826f045e 0x1abc2b08810807f 0x330c0e08e07049a) (w 0x17344268df90dee 0x2433f84f90b1a 0x210454e8cd90346 0xfc40c8e950b96)) (q (w 0xbc424801b1096 0x11bc57b418b8476 0x62c254853f0cc2 0x21041c9858d107a) (w 0xfc2e58e95024e 0x206411d801b1096 0xfe0178849107e 0x20fc1178eeb1079))) (q (q (w 0x168476e8d4a824f 0x14fc0938841020e 0x49e41f822f107a 0x20fc0938f531075) (w 0x29a20c5c01b1096 0x109c1a289430266 0x2e9c575865b0aee 0x20dc4218579146e)) (q (w 0xf1c28689d3043e 0x101c65f423b8d3a 0x210c6a48c2704df 0x14344e9821f106e) (w 0x150429d869d078e 0x110c219423b8476 0x20fc41a828d0c86 0x189c4e543e5807e)))))) (q (q (q (q (q (w 0xf941aa8712884f 0x274c2f08427108e 0x20f411d8b2d0bf6 0x49c41d850d0316) (w 0xbc365801b1096 0x16344a24127907e 0x12e41d188410d16 0x49c426853d020e)) (q (w 0x20dc460418b907e 0x3c7408f803f038a 0xfe08381231b3a 0x367401f844d173d) (w 0x31fc091811f1e3a 0x41c0c588371086 0x12b47a6884b107e 0x20fc0ad802f1092))) (q (q (w 0x212c28a883f1942 0xbc42484ad1e9a 0x58449c403f907e 0x8ee0938a308317) (w 0x20ec11d8c2d1095 0xfc41e883f1af2 0x20ec17b85788747 0xe8c41a81670a6a)) (q (w 0xbde01f883d107e 0x20f409382e71075 0x3062173c835007e 0xe8e0b38e331aaa) (w 0x2c221f2cc811055 0x322c08188371086 0x35c5f883a307ca 0x109479c8a9f01ce)))) (q (q (q (w 0x210c2868c2705d6 0xbdc01f8127106e 0x20fc41a82e702ce 0x69456641278846) (w 0x28fc2128bc285cf 0x212c2868ebf184e 0x49c6bc823b1076 0xfc41e883f1086)) (q (w 0x8cc586403f85ee 0x20d419f8932824f 0x26745fa82da8467 0x8ee19f81ad0b96) (w 0x1a3c1d88eed198d 0x155c2fd823b1082 0x6c26c884b165a 0x8cc41d8da7107a))) (q (q (w 0x212441a803f067e 0xfc1fb8819005e 0xbde37a803e8467 0x181c4e988a71cd5) (w 0x2cb42f08b4d0c12 0x58c3e043a38d3a 0x8cc12b828f12fa 0xe8c3214233906a)) (q (w 0x8cc00d84671096 0x20dc421822f1076 0x213419f8841007e 0x782119c83505ee) (w 0x41c4258b2d14e6 0xbc424883d1e9a 0x17ec5968422851f 0x213419f828f0466))))) (q (q (q (q (w 0x8ce41a884105ee 0x2dcc28b8507132d 0x136460d41fd83fa 0x7f45ee824105b6) (w 0x2d342ab865b085a 0x20f4117883b165a 0x6c425869d1372 0xfc41b8843067e)) (q (w 0x8cc2ce88350c4e 0xfa0fec03f07ee 0x1c340fe4233864e 0x1be401f41fd807e) (w 0xbde2ad803e851f 0x1a7c2f1815906a1 0x82c35e86bf0842 0xbdc18c822309fe))) (q (q (w 0x20dc421828f106a 0xfc41e8da71076 0x7f44238f4d1096 0x88e426802f1092) (w 0x20d2147c469007d 0x213401f86f902ba 0xa3c3e081fd108e 0x1be46718834851f)) (q (w 0x310217bc03f109a 0x8a40498ab904ae 0xbdc41d89210416 0x5b411184ad0b02) (w 0xa3c01f86f9106a 0x338c41d42f7909a 0x20d40b682f71bc6 0xfc42682230df2)))) (q (q (q (w 0x211c55e828f851e 0x38c7b942f783fa 0xbdc41a82331076 0x8ce111828f0f82) (w 0xfc11986eb1095 0x3e0441a4233909a 0x20ec00d884b0df2 0x88c11980fd0fd6)) (q (w 0x272a111c03f109a 0xf32119c22303fa 0xfc22f84df071e 0xbde6e28178851f) (w 0x20f40838e61034a 0xbda193c2230466 0xa3c7bd42f7820e 0xa3e0fe84230d6a))) (q (q (w 0x3d0c07c8b451d39 0x1a3c1dd84d918ca 0xa3c41d8da7107a 0xbc4248e950b1a) (w 0x88c36581fd007e 0x319461284cc851f 0x14dc01f87e309b2 0xc9c24589eb15d6)) (q (w 0xe8e211828f0446 0x20f464185e51c15 0xe8c1ddc83b045e 0x372c1a1834515d6) (w 0x210c193828f165a 0x1a740fe8847106e 0xeea147c2230846 0x372c193c8371086))))))) (q (q (q (q (q (q (w 0x2cb41a283430d3a 0x21b44238ebd15d6 0xbc424822303fa 0x484050811e8747) (w 0x1d443ab8f6104e6 0x179416981b50e92 0x367c2ee8c890b5e 0x369c556891f0f3e)) (q (w 0xd0c1a28aeb0746 0x21b475e8b2d1b96 0x20dc421828f1082 0x7f4423803f0ada) (w 0x108c34e802f1092 0xc6450040a18446 0x88c21180a1051f 0x88a050c1fd108e))) (q (q (w 0xa3e0fe8847051e 0x2841d68ecd163d 0xa3c41a816f007e 0x196c29b803f13d6) (w 0xa3e05083b10446 0x27ac10581e70965 0xfc1d883ad107a 0xa3c36980a10742)) (q (w 0x12043e341e78446 0x137c7708ecd1e4e 0xed441e8da71076 0x3a54119820b875a) (w 0xfc017884903ce 0x82a0f3c0a103fa 0xbc4248e950762 0x82e05081fd007e)))) (q (q (q (w 0x7f4423832715d5 0xec44f542338446 0xd0c1a282330916 0x1a740f38b2d1b96) (w 0x2840fe88470446 0xbea0f3c4230416 0x39947208bd90452 0x6c26c845f077e)) (q (w 0x178436b87ff107a 0x20642d486310c8a 0x211c01f87e31912 0x21b442080a10742) (w 0x7f40f38ebd0446 0x82e221802f1092 0x123c24880eb1169 0x1f1c27f8dcb016a))) (q (q (w 0x3e42d880a91096 0x2064105801b09b2 0x192c2d781b51912 0x236441a803f02de) (w 0x1ffc41e822f1076 0xe842d486450dae 0x3af4420886d0142 0x21240fe884703ce)) (q (w 0x3a5a00dc223005e 0x6a017c9c3054a 0x1014514403f865a 0x3e603183d28143) (w 0x1e820f3c8130505 0x21d456c80f10372 0xb6414c82c70596 0x41c34181e7034a))))) (q (q (q (q (w 0x6e60cd82dd0092 0x1e820f3c0f11789 0x2a8c0fec2a71672 0xd1c15082d88417) (w 0x3ae429f81ad13da 0x12bc0388107096a 0x88e49581790eca 0xe947898123023e)) (q (w 0x41c02d88c7035a 0x365445d88ad02b6 0x20c4443825509be 0xd5410587a1016a) (w 0x7f41648ad9046a 0x16c405ac68303ce 0x13541c983ec83fb 0x82e45d80d10766))) (q (q (w 0x7f605a81fd1b2a 0x47c12280d30445 0x3c4c4f68d890246 0x56c0838887035a) (w 0x16c46342239176 0x1eac418822300b7 0x10c0fe88ad1982 0x189205ac355016a)) (q (w 0x330411141fd8b1a 0x79a111c8ad074a 0x16a105cd950416 0x20c43d5805b8446) (w 0x79c6ca422386aa 0xd9c0a8422980ba 0x155c26984c90452 0x1e840f38dc08453)))) (q (q (q (w 0x82c114810d021e 0x82a111c0b50446 0x1eac02d822302de 0x239202dc83106aa) (w 0x3da437988c70e8a 0x2b0c45d82df1062 0x22b2105c05b11c2 0x238416f820b1422)) (q (w 0x273c515405b80b6 0x196c36b842d1286 0x250c12e8a2a8417 0x23b45ed8d488447) (w 0x8be1298aca8453 0x39e2119c5250735 0x358c44e42538546 0x1c2c45b4283915a))) (q (q (w 0xa8e29f8966851f 0x1bcc46f8a111152 0xa3c16f86ff11ba 0x22da147c01b0e12) (w 0x237437988df14fe 0xa3e147870b0dfe 0x12520bdc0e902f5 0x1c2414742fb9c2e)) (q (w 0xc9e30785b4851f 0x2242196c9a51805 0x4540eb439b957e 0x3fc0818d6b1276) (w 0x6b44d08dbf0686 0xeee54788dc8747 0xf9629f8edd02f1 0x18240d989e1048d)))))) (q (q (q (q (q (w 0x24ea1f6c345047e 0x12f44d243f781c2 0x12f463d811e880b 0x86c14d830902b6) (w 0x277412342af855e 0xd1411f86090366 0xfdc1578c92847f 0x2262123c87f1196)) (q (w 0x22da157c0490ed2 0x237c1dd82470e0a 0x91c37683ba848f 0x13442378da8848f) (w 0x22621ddc56701d2 0x137c45483f79b4e 0x101c61b442389b2 0x12540168c36884f))) (q (q (w 0x334a219c93b148e 0x2cba226c68d0aba 0xc041668a1b0066 0x115c46f869d0d7a) (w 0x128c6098e1b09fe 0x8cc336846f08fe 0x15b4079890b072a 0x226434182af11ba)) (q (w 0x95436142339b4e 0x6c6d388990466 0x8ce14788db048e 0x284327823f1bcd) (w 0x87c18684950922 0x146c34e8a47124e 0x230c58d80e311be 0x95444c800b021a)))) (q (q (q (w 0x1c1446e88cb090a 0x230c11f8c3c8953 0x193c23784751da6 0x249c10f830d0922) (w 0x7443f88cb148e 0xc3628d80e30d86 0x15b41868e1b11bd 0x305c382889911ba)) (q (w 0x8cc45484a90d86 0x386a119c2470036 0x1545c7430d8ada 0x17ec36b833702a2) (w 0xebc2ac80990882 0x369c44c8c131abe 0x26615788dd0d3a 0x11a40688f730fa9))) (q (q (w 0x26428f8551094a 0x22643418107125e 0x14942c344a99b4e 0x12d46af80990a6e) (w 0x237c254846f08fe 0x41c6d38899061a 0x6c11985b11152 0x26614788db048e)) (q (w 0x262119c3af0799 0x318a04cc42302de 0xc3647483930b1a 0x240416c823d1e21) (w 0x100435c8dd90d7e 0x31fc29e853f1712 0x14540ad89670afa 0xabc46e81071196))))) (q (q (q (q (w 0x22dc14788db1152 0x34c65744238132 0x47c78e8d9d12ce 0x108c0b282010246) (w 0x2374083887f1196 0xa3c46d88a9055e 0x29ba157c099116e 0x13fc5b3842382b6)) (q (w 0x305c12a878f0d86 0x12a600d88b704ab 0x333425d87231b65 0x1c8c4f48124895f) (w 0x20b4257815b01a2 0x91c04c88b70036 0x15f423a8eaa895f 0x299452a8bbb1662))) (q (q (w 0x12ee0ad850f01c6 0xabc2548899095e 0x12a604c88b7048e 0x12a416e84bb1059) (w 0x26445b82470036 0x494143857c8953 0x95444c42878766 0xabc123801b0952)) (q (w 0xfca123c099116e 0x11cc01283fd0206 0x47c2be812508ea 0x38c5328a5514d6) (w 0x15f212ac15b0a1e 0x95444c43f3884a 0x21fc465824709aa 0x2661578099116e)))) (q (q (q (w 0x8aa100c2010f01 0x14544c84247984e 0x368a157ca91063e 0x369c44f44a9863e) (w 0x17846ba44af915e 0x1fcc6d387f68977 0x13be26f839889a7 0x14064518da71125)) (q (w 0x2d2254c5e10951 0x2d645682830372 0xfba0dccbd909a1 0x38dc45145598062) (w 0x16067a488a08ac3 0x2b5c16083b918d5 0x19cc3438cd90726 0x339a1dccaef0b1a))) (q (q (w 0x137414146258606 0x160e2c180188e27 0x1abc3a5c4871921 0x1dc62fc83688e9f) (w 0x1f0646e894f1131 0x3a3e3c4dd19a9 0x1bf4450439d873a 0x2b0c45d47d59282)) (q (w 0x1fa627188a08fc7 0x1d4a3f5c7691141 0x1c9c61447ff862e 0x204e64c8c288e4f) (w 0x22ba40cc5151e19 0x18ec617482b9872 0x94402b883587aa 0x20de2c68acf151a))))))))) (q (q (q (q (q (q (q (q (w 0x2bb241dc5bf1285 0x139c49c483d8cee 0x78c0dd883489cf 0x16d44c08d01159a) (w 0x1a1c41584dd0762 0xa9c07882cc8b6b 0x128c07982e4906b 0x210608c8cd8907f)) (q (w 0x33122dac5b5113e 0x145435f45398a72 0xb8c6844843863e 0x11f426b84a0908f) (w 0x2ba448d48498cea 0x3c2400d484b8d22 0x3bc2425c84b107a 0xa6c0b381070f8a))) (q (q (w 0x71442580e501aa 0x212c0838cab0b3a 0x1d4c19e89a2909b 0x21b60b387c51852) (w 0x226243ac9490035 0x1bbc43a88a781c6 0x21d4133836290eb 0x2ec243ac167062e)) (q (w 0x59c43688c18672 0x138455f889491db 0x6c43a88ed107a 0x20f427088a690eb) (w 0x6c72688750dde 0x21d4270828290eb 0x213400d86e7107a 0x1bcc2da84ad1096)))) (q (q (q (w 0x178c111484b8b6a 0x88e13386bf16e6 0xf4c07d840d07a9 0x1ab41548c90909b) (w 0x1ab40018acc8d5b 0x3042001c41f090a 0x34ac4ea80fd034a 0x1fae3f588908d5b)) (q (w 0x1a1c70c8ac1106d 0x94c16d48758b1a 0x71a129c7c505ae 0x84c6a641c78536) (w 0x149c00780150032 0x13841dc42138a52 0xee6557845485af 0x16d2453cb011631))) (q (q (w 0x20f46804327864e 0x1aac153874a91db 0x3a9430d8d4d0d86 0x31d456b8875137a) (w 0x1b9c37d883d0b1a 0x1d2e37e88ed0fd6 0x2304436831713bd 0x225444c886d82ce)) (q (w 0x1bbc57488531042 0xb7c41e8eeb0b6a 0x6c34386770d32 0x115415f82fe9203) (w 0x2fa411883910422 0x1b8c3a780cf018a 0x19dc36f86190dba 0x316153858d0fee))))) (q (q (q (q (w 0x13e430985830421 0x10e4062871503fa 0x1a1c3da8a8d054e 0x2b5c3fb82df0cee) (w 0x110c17540c58b1a 0x163463a80c5114e 0x15b44808855111e 0x19dc34c82df107a)) (q (w 0x6c3a582830d0e 0x33e41b8b28818b 0x16d4118c26d1ba9 0x208c38386f11152) (w 0xb7c41e88a110aa 0xa0c34386770d32 0x3a3461242bf8e96 0x6c41e80ce8dbf))) (q (q (w 0x30ac50e861c8dc7 0xb7c13686e30742 0xa0c34386770d32 0x6c06282bf0e96) (w 0x2acc44c46e38b6a 0x6c06282bf0dc6 0x1d3e53380ce8dc7 0xafc41e86e310a6)) (q (w 0x1a1c34c82df018a 0x2082371c01b0cee 0xa0c41e86e3157e 0x6c06282bf0e96) (w 0x1c1c3a788908dc7 0x31415f883d0dc6 0x1bc41cd46e38036 0xa0c06282bf0dc6)))) (q (q (q (w 0x6c476801b0e96 0x1c8c37e82d6818b 0xafe00d80c50e0e 0x117c22b8d5f00e9) (w 0x1204334862c80eb 0x2c041e9439b8e46 0x18ec14b46e3876a 0x3c78b429788c2)) (q (w 0x5cc47c82f88e97 0x344c3da417380fe 0x184c0b987a10f3a 0x5ce2da81110f76) (w 0x5cc3f18cb510ad 0x16d42b5829707ae 0xe6c1d686fb0dde 0x120424c86e3151a))) (q (q (w 0x20f4334847f08fa 0x1a1c33b869905be 0x27dc405417389fe 0x2a0414bc7b90f6a) (w 0xbe61d084a71ee2 0xa5e1d082970709 0xec41da839305f1 0x5ce0b9890b0cee)) (q (w 0x2f9217cc3191061 0xe6e1b189df1196 0xe6c4148f311059 0x103c03c846c8737) (w 0xb5a24cc3cd07a6 0x60441e80cf0dce 0x31415f81730d0e 0x17c42640cf8036)))))) (q (q (q (q (q (w 0xe5441f405f80aa 0x11fc20685ba82e7 0x3a4425284a30cd2 0x201434386770d32) (w 0x6041c48a8c8303 0x1a6416f817313ea 0x60641e86870cee 0x6041d883b5052d)) (q (w 0xafc06789f502e6 0x1a1c34c82df018a 0x31600d883d0cee 0x2152067c2f91035) (w 0x89404541738632 0x36e20c0c0b10156 0x48a112c019002a 0x16341dc42bf82ce))) (q (q (w 0x214c3b4885485af 0x10366d388908773 0x138c45080c509c6 0x1374062456b818a) (w 0x35b22b5c56b0cef 0x2f9c59e8bbb1736 0x1b8e19f87c5176e 0x15ae06284e10ad5)) (q (w 0x23623a5c0150e95 0x3123a7c5b50d3a 0x226231fc01b0c7e 0x344c19347bb89c2) (w 0x31426e888f0ad6 0xa3c48d87bb1aa2 0x31427080c50d22 0x201626e88a88f77)))) (q (q (q (w 0x1eec06287690df6 0x5f42fd874e906f 0x20dc389858d18ea 0x20142b587bb0916) (w 0x20b44658e0e82fb 0x23042da884b0dde 0x1c4c0b387c50fe2 0x3143dd848b106e)) (q (w 0x5f4062474f8ad6 0x3bac193417d8e9e 0x5f442f84dd10aa 0x5f62b580c5051e) (w 0x21b2193cae90ad5 0xc9c48d8821112a 0x15ac0be80c50d22 0x31427085b50de6))) (q (q (w 0x36ea193c56b1dd6 0x18fc193474f8c06 0x1ad431f43278d6a 0x150479a8f388c7f) (w 0x215437985b514e2 0x208c071815b0f66 0x145426e888f114a 0x18fc06284e102fa)) (q (w 0x208a193c56b064e 0x1374447463f89ba 0x22d406647bb89c2 0x201637385b4819b) (w 0x1da429f89991235 0x285c42a4837820e 0x1a4441b863f0cee 0x1bfc2b5817d018a))))) (q (q (q (q (w 0x1fd41e48e2c82fb 0x6c062817d05c2 0x15ae270871282fb 0xc9c2b5817d1009) (w 0x3be43f440c5818a 0x11520bec0c5055a 0x1a1c7a183c11972 0x201436583278f76)) (q (w 0x3be40be8c75087a 0x31415684dd0b1a 0x3be419344558df6 0x1bec2c688050d96) (w 0x2eaa193c0c5055a 0xa6c4d082d9066e 0x61c53082111cea 0x186c56781a514ae))) (q (q (w 0x115419383ad087e 0xa6c343858d18ea 0x1fdc3dd84e10ce2 0xab426e817d1df2) (w 0x24740e0417d818a 0x10e430d8acf03be 0x8920efc0c5055a 0x2152193c5230a56)) (q (w 0x30c7794455992a 0x21477088490f72 0x2bbc62b82e5064e 0x1bf43ea847d0b1a) (w 0x1bec39180c5055a 0x2fa2061c6ff02fa 0x78c0ef8f030f8e 0x3be466c8393137a)))) (q (q (q (w 0x2bbc2c680c5055a 0x31d4172841f02fa 0xab406186ff15de 0x1332061c17d018a) (w 0xb3c01a86db0a6e 0x19c43438f431a9e 0x1bec77c888f0e46 0x31415682e50b1a)) (q (w 0x1bfc429833f15de 0x31d42fd86e70b6a 0x30c0be86fd1122 0xedc21e86ac83bf) (w 0x16d44298c7503be 0x1bf437386ff1122 0xab477c80c3111e 0x3f44db40c3818a))) (q (q (w 0xa6c1db8eff159e 0x1b0a0efc17d018a 0x19c46a780350006 0x31d40ef8f43059e) (w 0x2142c686870dce 0x31415686ff05ca 0xe0be86fb15de 0x69410682350f05)) (q (w 0xc0c08189a10b3a 0xcfc77788ef11ce 0xc452885502ce 0x1bfc2da82e5038a) (w 0x1a1c2c68aef0dce 0x1bec1568ef90536 0x30c06280e902fa 0xd66018ba68007))))))) (q (q (q (q (q (q (w 0x31435a8c95122d 0x311411240038006 0xf5431d8435185e 0x2b3406381e30376) (w 0x2bbc1d88d011992 0x4bc29784fc810b 0x26a41128393090e 0x330c04280030d0e)) (q (w 0x163462386e10dba 0xb9433981e3160e 0x2bbc06282ad0de6 0x5d463540c38e46) (w 0xb940f180c30722 0x2bbc06282ad0de6 0x104455a81a28187 0x1dc41b4839105ae))) (q (q (w 0x1c544238875040a 0xc06282ad0186 0x31aa061c58d0ce6 0x1c2417281e31116) (w 0x31e57780c5055a 0x4be1df863b1651 0x396c0bec2a90b05 0x229c1ea8297002e)) (q (w 0x265470e80c7025e 0x13e448a82e503c6 0x2bbc04280c30e12 0xab434386730b1a) (w 0x3041c14085818a 0x30e2508c9709fa 0x2145618a8f0189 0x117c11240858006)))) (q (q (q (w 0x214548856a818f 0xe00180c50536 0x33aa042c0d5023d 0xb8400d40c58626) (w 0x77e547801a825f 0x78e242810d0995 0x1f741eb848100e9 0x395a03ac3931d9a)) (q (w 0x816230839116c2 0x20b214bc3390b45 0x11a423387bf02ba 0x19ec1bd84a4859f) (w 0x1e4216bc6ab0a46 0xd8416d825d036a 0x20a440e816712be 0x209437f881b01fa))) (q (q (w 0x209c37d882d0dfa 0x97641886e70006 0xb86241855f1d6d 0x6a172c2df0035) (w 0x2afc418436992c6 0x2a245d9437b8ed2 0xefe2e783bc876f 0x27ea1eacb7d0c69)) (q (w 0x209220fc63f06f6 0x1336385848782b6 0x13f655f8a111045 0x150429d81991285) (w 0x160e28685791b1e 0xc2c2c186f31065 0xb7c00d817b063a 0x20a440e84cd09fa))))) (q (q (q (q (w 0x1c2c4128003104e 0x11920bdc709105a 0x305c1b442df8c1a 0x11f467e810d0d46) (w 0x14dc54a858b0d12 0x1a7441285150af2 0x1c2c37984cd1066 0x5ec4108709105a)) (q (w 0x14fc536417b883e 0x5ec37f8830863b 0xda62b3883282f7 0x1a0c6398cef09e5) (w 0xd9c1b28ca4883f 0x2e2c6b380b086cb 0x2a842be87bf0886 0xdcc0ad812300ce))) (q (q (w 0xdc6416851506e2 0xdbc524861911fd 0xd943728371194a 0x2f5425284f51a32) (w 0x15b43ef8c73083e 0x3f467e86ed1062 0x1bdc23e868d0996 0xd94157801a86cb)) (q (w 0xda433f86ed1062 0x2ff439543659066 0x48c55080d301be 0x20b428a810702b6) (w 0x1bdc3768831103a 0x20cc1b2882319da 0x20a440e825486cb 0xd941b7c82106d3)))) (q (q (q (w 0x281c100872a86cb 0x3c740698d9d0a7a 0x33b4091896718fe 0x20a440e810702b6) (w 0xda40bd882f1d02 0xda441084d51046 0x3594736420186ca 0xdc628a883086cb)) (q (w 0x20921b9c5691965 0x80641982010df2 0x117c22b8ecd1c41 0x6cc0da8c3a883f) (w 0x143c4688f3888bf 0x129641480e314aa 0x1c3441288210842 0x13343868486899b))) (q (q (w 0x44c4e644878fca 0x44c4b38e808227 0x20a42438823152a 0x20bc38688250d96) (w 0x1e52089c20102f6 0x28aa243c4c9021a 0x13363138829103a 0xda638683691049)) (q (w 0x2dbc51b86a51285 0x20a440e8823152a 0x1ae435e821f0d96 0x1332279c2010d3a) (w 0x3c545c644cd843e 0x1654639865f0076 0x19fc1c98d950b22 0x133451b853716ce)))))) (q (q (q (q (q (w 0xda441084f309aa 0x209435c85e10d7a 0x1336100869d0e1a 0x1d243c5815f07bd) (w 0x15e42bb86a5048a 0x20a429d895915d6 0x1ae435e821f0c4e 0x80434e870d104a)) (q (w 0x39742a0857682bf 0x1c34412815f099a 0x1c3441285150402 0x157c5b380c282bf) (w 0x345c0538e210d56 0x19ec411847d09aa 0x1f7c4188e811d92 0x44c1b4815f1042))) (q (q (w 0x1c3a053c17b105e 0x29c3e940c38ada 0x163a089c17b0402 0x3c54484415f9db2) (w 0xe4c6ca83b71ee2 0x137c3ca8ecd0cfe 0xede23e8113104a 0x77e1db8c1703bd)) (q (w 0x77c08985b11049 0xede5448c6e83bf 0x17f456582d11589 0xd146fb42d1820e) (w 0x2cb46198dcb0a8a 0xf7e34e8c6715d6 0x1de41d48b8103c1 0x180c17b81b70e8e)))) (q (q (q (w 0x1a7416883df0c0a 0xed418641b7820e 0x10c0db88e90cfe 0x5ec4178829103a) (w 0x1ad4053882d0402 0x208c089882509be 0x27d40d1430d83be 0xcc2fb85250f2a)) (q (w 0x16341eb85911352 0x107c33f839319b2 0x107e26f882f11d2 0x14448186d303c1) (w 0xf7c0db82f70002 0x208c186841f05a2 0x1a74089882503be 0x5ec414881d0d6a))) (q (q (w 0x6053882d0402 0x44e00087051061 0x4740878f1045 0x6de245817b105e) (w 0x15e46218537090d 0x15f422184510f7e 0x1354053882d02b6 0xeac27f8113104a)) (q (w 0x20bc74088231d92 0x20c40db848b02f6 0x6dc7648d1b0002 0x3a0441184d51062) (w 0x122c0bd882f0002 0x123c74284928003 0x209423783d10716 0x24240dc80431602))))) (q (q (q (q (w 0x20a440e8e8f1842 0xec400088210fbe 0x10d421e858d0d1e 0x32421083f107ce) (w 0x5ec41788e91992 0x44e10086cb014e 0x6de41083771045 0x3ce2065c0cb0411)) (q (w 0x20740c541df81d2 0x826222816718fe 0x4186c1611035 0x3664434879487bf) (w 0x364220fc47d19de 0xe3c20f84a100aa 0x23cc3468e2118da 0x3882243c47d09aa))) (q (q (w 0x1e5420f80311946 0x131c5548869110a 0x365220fc4d508fa 0x19fc278841f093e) (w 0x1e3c26a847d098e 0x149c2588824883f 0x2cb441888290f1e 0x1a3c41988270bfa)) (q (w 0x440d841f12be 0x107c6228486883f 0x1f9441684d50cfe 0x33c579441f8756) (w 0x25d2266c6b5090f 0xe7c3ca44f3819e 0x13d635a80ce873f 0xc4c15b81871cad)))) (q (q (q (w 0x3440bd881b1062 0x135c33a847d19de 0xc360bd830c89fb 0xc4c27e8d5b1041) (w 0x1bbc419817b1036 0x3dc43ca44fd9062 0x11f41c78c17110a 0x160c26688208b07)) (q (w 0x6c37788330d12 0xc1c6da458382f6 0x143434e8975062e 0x14342bc853b12be) (w 0x59c2c184d71042 0x2074377883309fa 0x206c00188271062 0x18fa27ec3fb02f6))) (q (q (w 0xbac40d4583895a 0x168e418882102f6 0x2ec022801f0e55 0x25840a1811f024a) (w 0x143440e80cf01c6 0x114440d81671062 0x5ec27e882d0b46 0x13fc54341439042)) (q (w 0x13d4068838f1092 0x135c33a847d19de 0x159c4af44fd82f6 0x6bc0bd881b06be) (w 0x59c27e801b01e6 0x135c23e8cef09ea 0x20c43ef81430cea 0x208a0a1c17b1036)))))))) (q (q (q (q (q (q (w 0x1bbc1cd44fd9e56 0x14f43bf88c1019e 0x59c63f8967152a 0x5ec40d8829103a) (w 0x20c41fd81431046 0x33942af8e208287 0x168e0bd84cc8737 0x38842b18bd90991)) (q (w 0x59c51387df089a 0x20ca226c17b1036 0x50c418844d0b46 0xe6c2c5444d81a2) (w 0x6a1cdc47d0d12 0xe6c0878c73018a 0x3160bd881b02ce 0x13fc6398a870035))) (q (q (w 0x1f7c2b3846519fe 0x20cc0bd84f501a2 0x11344108143018a 0x31627e84dd1062) (w 0x32f47108bd916e1 0x1a240718a270fbe 0xc3441081430b06 0x11362b28e208737)) (q (w 0x4341cf44fd89e2 0x50c27e858b19fe 0x3141cd841d1d5a 0x50e153801a818b) (w 0x20b42bc86ef1529 0xa9c104857c854f 0x3144118371061a 0x8260bd881b1062)))) (q (q (q (w 0x2252153c60507a9 0x1602186c8d30092 0x1c042c043718e0a 0xb421cdc4ad07ca) (w 0x2bf463b892d0da2 0x224c083839b1132 0x376c3f5439b8ed2 0xe6c2e388990e02)) (q (w 0x41c3b484ad1126 0x1c0c77388208737 0xe6c4a087690c46 0xe7c77283b8873f) (w 0xdc21cfc39b095a 0xe7c7728f471dd6 0x3ba21b8c39b095a 0x2d5a1cdc15901c2))) (q (q (w 0x7ba1cfce130632 0x1c920f7c1eb0582 0x51c08180ff003e 0x564798811f024a) (w 0xb1c00d41478632 0xb2e165801a858f 0x6a164c2c90035 0xb1400d42cd859a)) (q (w 0x3d615680f4858b 0x6a1eac6810035 0x3cc00d40f181e2 0xb06160801a81e7) (w 0x6a1f2c67d0035 0xb7400d441d8d06 0xae615c801a85bb 0x6a15ec2bd0035))))) (q (q (q (q (w 0xca400d42a5854a 0x66e0cd801a8653 0x6a0cfc19f0035 0xab40d141a18342) (w 0xb0e161801a8347 0x6a198c3310035 0x26b400d44fd95ea 0x162e582801a8b07)) (q (w 0x6a2d1cb0b0035 0xab466745b59216 0x17de60b801a8b9f 0x6a306ca810035) (w 0x29e400d46239b4a 0x19d66d9801a8c77 0x6a33bc7f50035 0x2b5c00d467b9b26))) (q (q (w 0x1a061568ef88cfb 0x6a197c32f0035 0xab478a46839672 0x1a4e349801a8d0f) (w 0x6a352cb910035 0x251c00d46d19ee2 0x1b861568d428dbb 0x6a387cc4f0035)) (q (w 0x222400d462d8c5a 0x1c8615687208e27 0x342a3a3c2ad149d 0x2ccc00d4771855a) (w 0x1e2e4ad801a8f07 0xe2124c2490035 0x243c00d4039855a 0x2d605a801a8f2b)))) (q (q (q (w 0x6a017c02f0035 0x79c00d47bb906a 0xab615688f683cf 0x6a02dc05b0035) (w 0xcac00d41fd83fa 0x6e0f7801a8657 0x7be44d80031125 0x16541ea8187131d)) (q (w 0x40c43847c78b22 0x1f562c68e268fa7 0x1c86382829b0e41 0xf540cd858b0b31) (w 0x125418085e10716 0x1f7628d892713a6 0x1b5c32d842d123d 0x38c3ee47e98d3a))) (q (q (w 0x1c8437c82dd095e 0x1c8644787050506 0x223c382851b0505 0x1fd638688a88fbb) (w 0x38d4038802d1745 0x1f4c23a8725100b 0x21ac0718add092a 0x1fd439088230b9a)) (q (w 0x87c45283430ea2 0x1a743ee86bd13a6 0xd1444787050506 0x82c2398adc906b) (w 0x87c34e886b114a 0x2dc4408b5a906f 0x1ef205bc6031996 0x2dc24a84e90ece)))))) (q (q (q (q (w 0x38c417789bb0356 0x196c3158603106e 0x17342f188350dae 0x1f7435e89d30fea) (w 0xa0c43588a50d3a 0x1c84411888f0e0a 0x2dc37c84ae816f 0x3bc73382b6816f)) (q (w 0xbbe646828281df 0x1a5a09bc1370245 0x18ae14d82d91d96 0x18aa34bc0e51d41) (w 0x6340c489a10686 0xbb45be8aa68313 0x368c6cf863303ba 0x1a746e58aeb165a))) (q (q (w 0x1a2c40686e48c57 0x7bc3b488a28e43 0x345433489a88f7b 0x1fd64ef882e8fbb) (w 0xb32063c457018d 0x13645fb44578602 0xf341da862c901b 0x345241ac6d10b1a)) (q (w 0x164306862d0cd2 0x183636883cd07ae 0x129c41bc3811ded 0x203c0d080f30082) (w 0x168c2cb40418da2 0x1ffe18387fe907b 0x1a3c26386691985 0x8c110483f8762)))) (q (q (q (w 0xa6c16c82b50366 0x8866ca88aa8367 0x17dc40783b30799 0x103c4708a8f01e2) (w 0x127c45584d51a2e 0x88424fc8ab16a6 0x16343458e8e8443 0x212e0698ec4908f)) (q (w 0x13644848b110029 0xc7c543484d8766 0x642e2890890d3 0x17163c785250a3e) (w 0x34541e78c150ab1 0x217a2acc47d0726 0x154c2ac486d8132 0x1c8c11280c717b2))) (q (q (w 0x1e3c292851f09b2 0x15663f285538b8a 0x1a7435e870d073d 0x384c1c28aab16ba) (w 0x156400a8f5f001e 0x147c29285c50aa6 0x11f43c784ff0a4e 0x147e3868852873f)) (q (w 0x187468f4553867e 0x22642a9855986aa 0x3aa46038e0c8aa7 0x7844c6833d0e4a) (w 0x24b42d3889283c3 0x41c6a58eeb0972 0x12e22e2c88f0a7e 0x438cd4b12ae))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,117110941745192),(1,2040039),(2,572010485164728385),(3,1769950938648330244),(5,1040455223477985427),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,6494015113552253222964),(19,4685981958661636407358),(23,542276074888402492169013829684),(26,119688342092277902438055995),(28,7859263342685059096629),(30,7342691439533838475398),(31,139101174472756),(32,343045836873677523362859643230850393243700),(36,139102516093015),(37,69826370871355),(38,563017029469773901),(45,9298118385984391315508),(47,8523377665533124206727),(50,120960574963860),(52,1248986025297982627979650956592889713989402628),(58,8302025743848871051400),(59,631423777755100336306609701014),(62,1139547061340799040),(66,29139205799955),(68,1144046262251348174),(74,9335034404227595763874),(76,16107708528),(78,554003234286264358),(79,68726725238869),(80,68727664648261),(83,132504104534056),(84,1013430876867526816),(87,118761216049287),(90,76170222711481077169332276),(91,8301998720050741059670),(94,47830500802579),(97,1144052860462170209),(98,9298280527665604337704),(99,131956496613585),(100,1144046262788219086),(101,1000293939749523462321034723360),(102,262471096758649569833841115140),(103,1135012670488420392),(108,309521583996816493259258241064),(110,50583239565331),(119,46733271146501),(120,117107988783156),(121,117107988668468),(122,81923415244853),(124,972885282859843719),(125,130857387475110),(130,8389402704),(132,1787976885251268612),(133,47832111587335),(137,968380034031886376),(140,139649050722388),(147,15905955972),(149,1139516821147631763),(150,8302021209458690121872),(151,136901614182452),(152,14161494171),(155,572025873629356040),(159,32987496529925),(161,12013690932),(163,37783101304549962534101012),(164,7674638251220450508936),(174,68727060570129),(175,127007888220213),(180,596758434045349691514223460526),(184,4685981958661636603942),(185,963875881762865213),(186,1067471872701530248),(187,123314603042287727302688800),(188,6308945958),(189,136902151045160),(190,74357940935334443680751763),(192,62871669612198455084646532),(194,734155464442945557),(196,38387305779774817938227237),(197,4612122917074501124161),(199,1315075283132653572),(200,1315079681447600132),(201,959381083732123783),(204,508960089911697440),(205,11342749748),(207,11611185204),(208,11074052148),(209,774711505958502453),(212,1819516378978721824),(215,75263823593770421912248452),(217,2150190451166549790739349415034889),(219,963886879764971560),(220,609133602755144512689226924182),(224,95668787273862),(225,126455515504774),(227,292768064666509353),(238,68726725271643),(239,32039928803546090067894304),(240,2150150840712549827325503094177796),(241,1108007568621101203),(243,9298118361792853803060),(247,116556286443604),(250,626468994877572400713565511733),(253,1139534415213011092),(254,132506654711860),(256,106114147401768),(257,1806001728584532012),(258,1085486271210922153),(259,2072739),(260,1135044006570106920),(261,172884214057994753363831403212948371882028),(262,262474118076930293647676858374),(263,131948576833616),(264,102266259734690),(265,76472860120873842840051777),(266,38387859393796452441759781),(272,9150589484787171262550),(273,20771479608895620095996896432808755249),(274,131956026753228),(276,2576145826152643252826559937527852),(277,101553901355201108105232400),(279,4685981958661636603974),(280,572025879736623145),(281,972891882614456455),(285,549710667369640007405794762793),(287,69825900986415),(291,831933489464146074151954939920),(292,8892402629997194043444),(297,3910988990995329368068),(298,58280626528322),(302,1121488676326441000),(308,896276805966422114),(311,4021804585968812400673),(315,122106193763040056035655730),(317,837766848812695697),(318,1085469776657326242),(319,609133602681357481412095959123),(320,8892267488468502978696),(321,138552828133500),(323,534855083965820281250889596948),(324,8523849793),(327,16711688304),(329,468430990793490473),(330,4362584112),(331,1751958533525987372),(335,47833118318632),(337,69827377766487),(338,12550823988),(339,4686022496006152257583),(341,4685950429613471047702),(342,7969952798932066140213),(343,8389402677),(348,101716839407668),(349,1004372544080191591),(350,98417364869172),(351,53330676203528),(352,101715899752500),(353,103914923008052),(354,846777896022474804),(355,9002857885867223318580),(356,9002857885867223187508),(357,9002839868169239298100),(358,9002857882567748780084),(359,8301976177858784534568),(360,4686022496006152446039),(363,5131999341297973902823682334802054),(366,106115288604724),(367,9187469458837174001826),(368,1126020867820282043),(370,136902151184436),(371,15503908903),(373,563003285440168001),(375,1135024768069312565),(377,14905478176593689296928),(378,74357129228999522687541286),(379,69826438160422),(380,1134999469436674088),(381,110016382146546708460699668),(382,9076897086833086128283),(390,558512881428783188),(398,69825498677335),(402,1342316552),(403,1139542661952872654),(404,139100906020916),(405,9002880403865360244788),(406,314468810091802611547631706116),(407,619044376919515667490627952692),(408,139100905906228),(409,123154966773793),(420,123709823836305),(421,106115691282594),(423,140200551743650),(424,279806488733480985624857550880),(425,57181517570055),(434,20937876497283977440856711105467531303),(436,1085473624343355432),(438,468430992672546863),(439,116559507628072),(440,1139527262481096791),(441,1148540514217558056),(442,279806488622746471938415394838),(443,6980034645),(444,80273342496835),(445,92364815900712),(446,1947346557761475254684861759275012),(448,138554573168781),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(454,178125984538628),(460,1013428677710028948),(461,4362510381),(462,119860593467525),(463,15101255893),(465,38387305950939093246844969),(466,6912925703),(467,1468220762757849094),(468,1468229558850871302),(475,8301994213150901305384),(476,1139528367697559616),(477,5172623580417572755749976662515765),(478,1035945575865442438),(479,69521425946093487897444506),(483,563017030140862524),(490,2007092),(495,959359086116536353),(498,16980549684),(500,923326993851793540),(501,1121517267790217412),(502,572014334193319983),(503,932334193106534532),(505,436901396831920160),(506,986377388634980484),(507,131955623329879),(508,132506655138007),(514,1787965339506835479),(517,38387859393796452441923629),(518,123159530176599),(521,8302034751047588905101),(525,4685981958661636341798),(526,16443416628),(527,968391031765925928),(529,14966071388),(531,504463086280081412),(536,8275532637153536919841301003255852),(537,309518863138878035657555804180),(547,436900846203306001),(550,8228229759804418359336),(554,117660629778485),(555,9002812838873819226164),(558,1769950940997263366),(559,262474421304599456974683562005),(562,9187478468785342161058),(573,14757800630218742456338),(579,76169410942120507250221096),(580,127008694296791),(582,1135039612752035964),(588,594278926857314722547483836551),(591,74961629059376508929245270),(593,990910679573102740),(594,6198542904664743280672),(596,130300651741237),(597,4161183751),(599,139652339761278),(600,69826102698049),(605,7315431461),(606,3557031941),(609,2211045118801780238390740591689772),(612,999917878962077846),(614,7084306398869243732008),(615,140202229817479),(617,14363033763),(627,309514329777703414546263670816),(628,52232909922324),(631,123709353992340),(633,76169410942120507250278440),(634,864783495820976168),(636,134156593717453),(637,1148538315932745878),(638,846777894210412596),(640,126458200227942),(655,1085491219482181696),(663,138553499295956),(666,53332622876737),(668,53332421566486),(677,12913288357932669026375),(679,3136315798696392441860),(680,8302021240249244057760),(681,68009899344836023596777537),(684,954831846116958270),(688,1139537163924217958),(693,138555176984700),(698,76171329727823826132902084),(703,262468981064588178354757353476),(704,1139533865389334624),(705,1139514621251829812),(709,1022420481855488052),(711,8389042212),(714,15839297700),(717,21103644531929143014340069997037010948),(720,472934592031678486),(721,1022418281489924148),(728,15101255815),(729,4686036006804967399511),(730,972894631594336308),(731,572025879535558743),(732,53332018733109),(735,68725181653069),(737,1116968032187777040),(738,963886877013450836),(743,950367284790067253),(748,11207688245),(749,139104395132992),(750,508963938873499696),(751,62126769553425),(756,1639371844329504812),(757,4575283464424686731308),(763,118211795263540),(764,1135039063399170220),(773,69825498636353),(774,72543519129698676002537524),(776,8276203600957061104902096953032736),(782,954868682508107837),(783,132505782591621),(784,1080995317645164718),(785,8117526774614707970100),(786,46733606740021),(789,314474553079809162984198832194),(790,72543888064554858070458420),(797,1112492474402897972),(799,1121515615501860904),(810,572019281996005417),(811,1022438075987951764),(813,69827377741886),(826,869287647687802932),(827,1139511872137003060),(829,139103388934196),(830,15167692852),(832,139103723774005),(833,117110337478708),(835,83023128199221),(841,8117540287063797563444),(842,468400752277356551),(843,29140413915141),(849,80273342496881),(850,8855504620655411175476),(851,1135012667535925335),(854,69823657405496341939363893),(856,1148553160883421371),(864,32040297760950510600945670),(865,131951194325124),(870,2662693),(872,972894630654926900),(878,959370087072161844),(879,1013429777422925957),(880,92370050850869),(881,314474552821442132317919584288),(903,8117553797861739757620),(905,1017926228882333748),(907,5132063721736688662495436910100668),(909,7181320245),(910,1751936540138848260),(911,1751958533056086060),(912,5172628539734992374234409397125310),(913,1966243),(914,1823994134176776196),(915,20771479608897131142536888386639151108),(916,81919790981188),(917,19948751844240868136501252),(918,8855473088856117289024),(919,932341890627543176),(920,3318029),(921,3318031),(923,3318043),(925,3252517),(927,3350821),(928,3186983),(929,459414994304696340),(930,572013784035156009),(931,73752555643291295095513141),(932,1769972931565568044),(933,981900731069595794),(934,5704785973),(935,2576175538829833561149505236582446),(936,1819512527466643500),(937,1842030525603495980),(938,1134976933408022593),(940,3350833),(942,3187007),(947,468412297619251205),(948,16979255381),(950,3219781),(951,3252549),(952,10000326709),(954,3252551),(955,3285319),(956,3318087),(958,14794766178158820032578),(959,14942340130748496445506),(960,14610298737421724516418),(961,6936804515419081547828),(962,3318097),(963,3318111),(964,9298258023415256162500),(965,1139534963693428788),(967,14765711573),(968,34156065411130213231935494),(969,8389361717),(970,950360687451996212),(973,954843394345042004),(974,864771401797632064),(975,69827377619015),(976,1134987379439861884),(978,9297915684964470005800),(980,563017030879158349),(981,1134999473396588649),(982,1143994578694602878),(983,132506252386440),(984,1085484621473587345),(985,68727060570153),(986,963850593599782998),(987,1035908187637710950),(988,1008886589873487968),(989,9002970478055991173172),(990,9335088446873300566118),(992,76171182027701718755057717),(994,67),(995,1062973770027737138),(1000,4686035998007800537120),(1001,2751627271),(1002,134155922079877),(1006,623995533130238200940592660628),(1008,1121520016703504534),(1009,138555176222816),(1010,132505581297871),(1012,2576175536713659888931101622157374),(1013,1139533865390080096),(1014,15053034108739421585474),(1015,2150098844208105591415719610859524),(1016,69825498636373),(1018,74959599462609857295122464),(1020,572025877991931983),(1022,37480722203628425615786028),(1023,15089999660526313381934),(1024,544994385696464934),(1025,35738288988177),(1026,3837305611237292580869),(1027,117661972824128),(1028,138553499295951),(1029,15503483006),(1030,1040455223410819208),(1031,1116972980930379896),(1032,5172638446277990141194655717916862),(1033,2535581006945450578922960612229140),(1034,6510329941),(1035,54168272163194087940543309825207550029),(1036,68726725288001),(1039,9150242661430939549736),(1045,139652339056725),(1050,594281042293018097711939076148),(1051,76171329727809530468008077),(1052,1117012568181407864),(1053,20771337592412197324946041076980236332),(1054,9002893914663302627380),(1055,9408879931166081867983),(1056,1144041313240334420),(1057,68726725287989),(1058,1085491216529735720),(1059,1148544911861416087),(1060,1121517267924459716),(1061,5838733331),(1062,1013428127349784711),(1064,1085491219751043205),(1070,563011532180086869),(1076,68725651185684),(1078,16107044928),(1080,1040401339219894294),(1083,270245116848013317),(1084,1099002567651278984),(1085,508963935249268753),(1086,103908211294240),(1090,1108004270019068039),(1094,382843355748802580),(1099,14462814842529937571886),(1107,9076838540038333137031),(1114,342311506039324676),(1120,68723839295520),(1126,69826572197929),(1130,18777495616066588343973959022728495108),(1132,69827176546369),(1139,46732801212438),(1140,1080990365681393769),(1141,563009333223923780),(1144,5704745013),(1146,544992184458616854),(1149,5838733332),(1150,572024230469492798),(1153,4685932413567103205380),(1155,9408839395470833500310),(1156,123709488226454),(1158,1116962534965780577),(1160,126456656355462),(1161,42374132442593672772134381995492262023),(1162,1108018014988288207),(1163,136897519943744),(1164,131400163369054),(1165,977386680309416000),(1167,262472306053458114634320543810),(1169,4464621033075656753200),(1170,1139544862318411972),(1171,8389304380),(1172,1040450275608510614),(1173,222655533981702),(1174,572017632124526614),(1176,999917878961684615),(1178,1148541614467235975),(1179,134156593676493),(1180,37782510936674313209126944),(1181,3557064724),(1182,42041906573270440252408935167459459104),(1183,136905774579798),(1185,262470492037476332793191841836),(1186,1108012517093523543),(1189,968383332164452484),(1190,3579051173861910544396),(1191,563003285440045109),(1192,311992929976338370548002816066),(1193,572010484829126688),(1194,1139528367697362984),(1196,69825498669118),(1198,2150190453584585897409895756611588),(1199,1144006668691431464),(1202,47833453740054),(1203,8389402718),(1204,1351733),(1205,508942496181854240),(1206,572019279445434400),(1207,134155586535533),(1208,88515048603696),(1210,69827377725500),(1211,9298258023415256064196),(1212,134155586904269),(1213,1085498365838753873),(1214,69823350833184),(1215,69823350849574),(1216,136905708208312),(1217,572025878327337013),(1218,4026966052),(1219,9003029011654390005852),(1220,15168348324),(1221,1080969473349263401),(1222,5839044627),(1225,414377898989232148),(1227,2271904730338006202848682145497134),(1229,477417848747401222),(1230,4685941425713019625513),(1231,508960088569323561),(1232,4161183782),(1234,218257487486980),(1235,88255421988844984502124548),(1236,9298258023415256023236),(1237,76171182140342292813521032),(1239,1067415241073754160),(1240,12818202662),(1241,68725986951233),(1242,1135012664918409269),(1244,127002116546622),(1246,16980394189),(1247,495453140528119846),(1248,76473634987712128386293907),(1250,53330676531248),(1251,137997098778716),(1252,130300517498972),(1254,53332153114644),(1256,2576168108166656024956687278940204),(1257,69827377856604),(1258,69823350874150),(1259,1062973771504853198),(1260,50583239802933),(1261,53332018872373),(1262,8523227183),(1263,508942496047636512),(1264,57181517258799),(1265,5838635016),(1266,414377898519330836),(1267,563000536660975669),(1271,1013428676568686728),(1272,1148555905367113890),(1273,262463237744544753136515039236),(1275,69825498636358),(1276,3557081110),(1278,563017031214399533),(1279,3557031944),(1281,67625804152854),(1282,114905475416096),(1283,1787965337157812228),(1284,314473646348514927369418973228),(1285,136905037201604),(1287,69824558932006),(1288,16711868600),(1289,9003029011654389760085),(1290,1135023662652203101),(1291,572019281593114665),(1292,53329065590801),(1293,5839142982),(1294,5839167558),(1295,5839003668),(1296,10133946406),(1297,74357940935341591244529842),(1298,1139547059529613432),(1301,277331515939624790701357154348),(1302,9076838537839242789014),(1303,68725651431484),(1305,5704687652),(1306,50583239688245),(1307,563017030140936269),(1308,50583239565348),(1309,563009331411722260),(1310,4026966036),(1312,1783483730447679532),(1313,6308945939),(1314,9408965512754617892927),(1315,563009333223923732),(1317,563000536661000252),(1318,136897654390896),(1320,382843355278901268),(1321,53332018855968),(1322,6510256196),(1323,46732801359908),(1324,311992929976338370547801489474),(1325,5704515592),(1326,6510256136),(1327,22542136016913),(1329,69825297104934),(1333,53332622876704),(1334,6510329948),(1335,122602056810528),(1336,563003286044188704),(1338,9408965512754617868478),(1339,1148553160883396798),(1341,562985690569449504),(1342,2535563672762512274618840083185730),(1343,69827377766453),(1345,53330676514864),(1346,136905708183736),(1348,8302030245798761267240),(1349,1067415241476603952),(1351,1024053),(1352,8389042226),(1353,9408974517197441671207),(1355,74958714018894319236644896),(1356,999887088206897294),(1357,10847144909993683369990),(1359,311992929939422362203222278210),(1360,62128917282833),(1362,130300517253180),(1365,1148541614467727558),(1368,62129521303637),(1371,279808000370424893023302664236),(1372,8389140528),(1373,1085473623806976135),(1375,8389320789),(1377,138555177050236),(1379,68725181661204),(1380,932333093527847048),(1381,572024230469492830),(1382,15503909030),(1384,563017031214661709),(1385,178125984538645),(1386,1080930438203580457),(1389,9076883578784056729766),(1390,8389304402),(1391,495453140528414761),(1392,35735470219272),(1393,1085486271211012232),(1394,495453140528185385),(1395,572019281995808809),(1396,6510272597),(1397,69827377872990),(1400,68726725189697),(1404,123314603042287727034376258),(1406,8855473099851636269140),(1407,1035945576267300947),(1409,572025879736934494),(1415,1335420),(1417,9408852906269715513494),(1418,9372026932528314458153),(1419,20771459326483900381411281915747876908),(1421,9408852906269715611798),(1422,4686017992406793510960),(1424,1071978770998018193),(1425,14228299911),(1426,5838782483),(1427,3556909064),(1429,14647106643979600658450),(1430,69827377872958),(1432,2751725573),(1434,131948576833584),(1435,563017029335531597),(1437,490942942623146004),(1438,507923),(1439,81919321194564),(1440,53332421550148),(1441,69825498669088),(1443,122604069830694),(1444,2147663891),(1445,468430992672604201),(1446,563017027993190445),(1447,7969930302377627287687),(1448,1139529467276443853),(1449,1117015317564457080),(1450,1747425245675167748),(1451,981897982156210240),(1452,9076798002144061571095),(1455,68727664902241),(1457,508960090381459488),(1458,62129588469840),(1459,122060287959175),(1460,1117016417612955768),(1462,8389484636),(1465,68725651284027),(1466,8389361723),(1467,9408965508355497582782),(1468,1745059),(1469,1117010915222388856),(1470,69827176046639),(1471,118761551200403),(1473,9999482888),(1474,9150598491986426708088),(1475,277330608654923736974124138512),(1477,127008492937429),(1478,1108007568553975958),(1481,1134986277444886544),(1482,68725651152941),(1483,1004420927289540672),(1484,468430992672440327),(1485,46731995906053),(1486,3837386691975785865248),(1487,262470492037476332790708486148),(1488,1144034166146474110),(1490,8523702366),(1491,8523595835),(1492,56080931921960),(1494,1148557009307435072),(1495,69277554966592),(1498,572024229395554336),(1499,572025876515348512),(1500,108312969494662),(1501,2751725575),(1502,468396903785209861),(1503,1468225711097044998),(1504,127008023158934),(1507,508963937866604583),(1508,999917878962077719),(1509,972895727079120967),(1510,69827377504288),(1511,972895723387936791),(1512,68727060791341),(1513,69826370846779),(1515,7822077086474584432693),(1516,981902929958592674),(1518,33854018585804027250196524),(1519,1013428127954141332),(1520,8523287566048020906046),(1521,140203907670182),(1522,14905446628855839596585),(1523,571992889958408224),(1524,981902380337037398),(1525,2515298598550982996049172416266306),(1526,9408947493957323702462),(1527,7674728292422779461664),(1529,4169459613797343174701),(1530,999917878961037335),(1531,1040450275608494216),(1532,1117025213370474616),(1533,563017029805154349),(1535,69827377766465),(1536,122408425186410819356295234),(1537,119688342092277903713206338),(1538,1004420928631717972),(1540,5922721114836959459402475278508036),(1541,1004420928095387712),(1542,544992182982221832),(1546,999917878961578119),(1550,1108004270019068111),(1551,972891332254245000),(1552,9076838540037124849798),(1553,562979093835259945),(1554,118761216065669),(1555,563003285440143392),(1556,1010196855158174857030407831584),(1560,14227832899),(1561,8523726907),(1562,1468220762757849127),(1564,139646433157205),(1566,2150190453584585924434242635448324),(1567,468430992672694351),(1568,7674638256168252850309),(1572,563017030878896181),(1573,66800826099900788803485832),(1574,1035950524204638342),(1576,9335065929974743072916),(1577,13154680941),(1578,132504910069924),(1580,4169450606599229415441),(1581,572019281996005438),(1582,118761685311583),(1584,16577495204),(1585,76171329727817778147672260),(1588,134156258173092),(1590,9076770979996407218326),(1592,508963387104108580),(1595,69826370846742),(1596,9372031483412244439205),(1598,69827377668149),(1599,563003285842878496),(1600,563000535318634528),(1602,2150098845719558045365482201071620),(1603,5704802357),(1604,544996034964144169),(1605,35737282281494),(1606,8389304373),(1607,572019281995571222),(1609,491573),(1610,532533),(1613,9298240003512342618217),(1614,6510256150),(1615,69827377668161),(1616,6510313552),(1619,3557031958),(1620,6509994006),(1621,53330676203540),(1622,69826572197905),(1624,563017031214440493),(1627,990910679573217428),(1630,1108005919353659542),(1633,140203236540623),(1636,15973802199),(1637,468400752277233669),(1640,57181517406249),(1643,7181320242),(1644,15503892644),(1645,15839436964),(1646,508960088569397265),(1647,81920126361622),(1648,5704515606),(1649,5704785942),(1652,14227628085),(1654,6510272532),(1656,508966138500735047),(1657,69827377741889),(1658,134155922342052),(1660,572024230469492801),(1661,6632662411320140293001569326694466),(1662,9076798002144061571207),(1665,9076798001593970114695),(1666,139104396001444),(1667,68723436593188),(1670,5838979125),(1671,292763115857453076),(1672,5838733320),(1673,572025878663061569),(1674,118761551708308),(1675,139102651064525),(1677,118761685901447),(1678,999917329072046230),(1679,4362584124),(1680,8389140542),(1681,508960088569380905),(1683,572025879736934462),(1684,4161232934),(1685,69823350874134),(1686,1135039063399170237),(1687,4169459613797343305769),(1688,105565532782645),(1689,121502545084448),(1690,1139543211373142164),(1692,134156258173124),(1693,972885278161862676),(1694,1085491219751534728),(1695,9335065929974743187652),(1696,9335178535360133562461),(1699,140203907670231),(1700,314468809833471633322033012780),(1701,51682885287958),(1704,1121512863770214484),(1705,1148548762367180998),(1707,572024229798092847),(1708,6308946005),(1710,563003285440069692),(1712,963887429252333654),(1713,8322211925),(1714,563000534513369133),(1715,131957436235919),(1716,47834259144711),(1718,262463237744553761983627837444),(1719,1085498366040055973),(1720,1319590975911280644),(1721,6493907013966452818001),(1723,68723839180817),(1725,1008926177124515936),(1726,262474421489161483201370275844),(1727,68727060832273),(1728,9194176532),(1729,68725987065921),(1730,4362256404),(1731,1842020080779714564),(1732,495453140527923222),(1734,495453140527947798),(1735,69825901010991),(1738,14430150804),(1739,2535603291981519605144082547425326),(1741,626473226744648405331644784657),(1742,5838544903),(1744,119687567288493311217205314),(1745,69827377856572),(1747,712789),(1748,563003285440184340),(1749,572025878663061566),(1750,1108016365720846471),(1751,140203907670214),(1752,32040297760945562395926534),(1755,68723839246372),(1757,309519165997544756919495245870),(1758,46732801130504),(1759,56628405936150),(1761,107761266991175),(1763,14610330271413866733609),(1764,139104395755684),(1765,4612235519711716900941),(1767,46732801286149),(1768,990909030102990870),(1769,468400752277372945),(1771,69827377405997),(1772,68726725247027),(1774,1139543211909054528),(1775,563003285574426692),(1776,572024229798355023),(1778,68725584339012),(1779,33853944816841031409844268),(1780,1040445876286398599),(1781,8302025743848468381841),(1782,149741855825782718108185127149784916967428),(1783,67076786634771),(1784,1144053406526062688),(1785,140204711870528),(1787,21104030014092484674631916113218715694),(1789,4169450606598088564777),(1790,12027628455864977121286),(1791,140203907670055),(1792,69825095983126),(1793,16912310364),(1796,311992929976338370547667230786),(1798,1819512527936544812),(1799,2535563670042060123995713625727008),(1801,1135026966690889852),(1802,1134986279256858657),(1803,1639371844329447468),(1807,132504305901737),(1808,981897982156013608),(1809,47831507533831),(1810,563009333223759925),(1811,134155586535557),(1813,382843355815747604),(1816,4094124054),(1817,62126769430560),(1820,936862535100989575),(1821,2515298598550982951010975776882732),(1822,4685981960860726730799),(1823,1315097823993462788),(1825,9335016377178527531072),(1826,463924093772226582),(1827,1121522759509000256),(1828,76171329727817776872530084),(1829,508963939410526255),(1831,19948751938817560292696068),(1832,508966138500735024),(1833,10805239828),(1834,382851049645481989),(1835,16174915748),(1836,2150173131189781296628164591108116),(1839,8486475169086804394118),(1841,5172633493308612027649046307143830),(1844,126455716831366),(1845,2535563671855448907461402672087084),(1846,38085074315869460290175015),(1847,62126769537041),(1848,114362363207689),(1851,117268202818066882914058244),(1853,572019281995980887),(1854,1013402285940146216),(1855,4169459613796068098093),(1856,6198664521646495924264),(1859,53329065574417),(1861,262474119257666047147430453287),(1863,9076838540037124849815),(1865,508963935249285137),(1868,936836693155217543),(1869,2751627281),(1871,46734747738132),(1873,69825498456124),(1875,118760544469125),(1877,364829504176177156),(1879,8486511172590022500448),(1880,38387195225429858958237718),(1881,4685968447862754230310),(1882,9371981909726180876393),(1884,252569087675446006927650267140),(1885,124809201172684),(1889,33551602663466231138934790),(1891,896276805966422057),(1892,9335047913926496157736),(1893,69822545518633),(1894,15101288661),(1895,1017934476562047109),(1896,1139547053220429888),(1898,1013427028106969224),(1899,105564390883361),(1900,15503892517),(1901,9335169515514951745656),(1903,124259109511301),(1909,127002116628567),(1914,1416251146015577968656245512340924377781076034),(1917,53332421566496),(1918,76472749417889752642257060),(1919,1076479072627450006),(1920,139104396042404),(1921,1139531116745236676),(1922,626464763231352853645369614469),(1923,5838905376),(1924,6510272565),(1925,53332152754193),(1926,68726725247041),(1927,1085486271345246344),(1928,4649142514806572949550),(1929,56630687875113),(1934,2147663877),(1936,140203907670151),(1938,132506655056079),(1940,35737148137504),(1941,10000015447),(1942,972891332119953543),(1946,62128917159968),(1947,1010196854899879905402200621122),(1948,32039928803546090067722260),(1949,15089828503949330661380),(1951,32038969482773466383122454),(1952,2535603291981593446170170386497582),(1953,76775866424604137023455430),(1954,963875880353570880),(1956,1139533859148005463),(1959,69826370871318),(1962,50583239294995),(1963,563000536660934676),(1964,98531513050719486512644174),(1966,68725651447868),(1968,1824004582758588422),(1971,866596112242166784197556568142),(1973,59927746158624),(1975,109408319889449),(1980,1135030266232520913),(1982,882795695307456572),(1984,8389304385)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21d60d682f71b11 0x171444885530a3d 0x223c1b8889d0c4e 0xb462e382d08aa7) (w 0x37dc28ec51d13a5 0xd0c2a285431b76 0x22544dc8871068a 0xb44449810710ce)) (q (w 0x189c44788990d3a 0xb442a9889885a3 0x150e19f855885a3 0x10ce5238b3b0865) (w 0x1f9c5ec8f0f16ad 0x171611681a28aa7 0x1af462484090bd1 0x66c2ca45e98626))) (q (q (w 0x220614c82ca90e3 0x3892444c33f1d65 0x9144d0488b8a1a 0x1d8c1a342418482) (w 0x90431a48d18406 0x22b2120c5cd04b6 0x21520b9c1730dd2 0x2312476c8a90dee)) (q (w 0xc4442a48ef95ce 0x15e429e84e691e7 0x139e4118825019e 0x2d3a434c51510d1) (w 0x5541df48f788b6 0x17b44eb43bf8afa 0x1f6247cc5311d76 0x2c9c3e648ff964e)))) (q (q (q (w 0x19c15788fe9203 0x116447c85231202 0x19c207846708d6 0x23fe1c983d3079a) (w 0xe4c68b8f0311f1 0x38469d47e58fca 0x1602480c4ff0726 0x61c2c749058a4e)) (q (w 0x20240af83bc9217 0x240448288ff1176 0x16162c2814a82bf 0x30400c84370876) (w 0x345401980f50d0e 0x3b341c9866118c2 0xe1221bc7af0a4a 0x336448a80330032))) (q (q (w 0x1612482cb790b1a 0xe145bf80c1017e 0xef421d8c4d16f2 0x3b342928437120a) (w 0x10de47f815f0f5e 0x20401880391a29 0x1ebc21b80398726 0x12a42c8415f82be)) (q (w 0x2e34483865f117a 0xe7c23e83930cfe 0x7960f281a2886f 0x13c4298890b1cad) (w 0xe434384370953 0xe7c3f288bb1b2a 0x10da482c90102be 0x165221bcd95017e))))) (q (q (q (q (w 0xfd401d890f8c7a 0xf5c7bc84f1086e 0xe7c3f288bb120a 0x2de4480815f1b2a) (w 0x243c1eb415f8726 0x36541c980310076 0x22e453f88e2886f 0x1a1c0d7890711c2)) (q (w 0xe7c6ca8b79086e 0x1f9425441af88fa 0x8140d14437873e 0x395c377869918f2) (w 0x68c21b88e08347 0x3de472b83d70066 0x6bc27884c50a62 0x19fc1cf83b10fca))) (q (q (w 0x68e0af88ff0726 0x6be0af890b11c1 0x397c6b781e50c85 0x1a045fc803b0872) (w 0x3c0c69a85ed1db6 0x22ac47f8393035e 0x161201dc1a302be 0x34541c286870182)) (q (w 0x19a401c843b1012 0x262472f8c4d077a 0x2de401d8cd91b92 0xe60d188ff0726) (w 0xef438386fb1011 0x23fc0d180390006 0x24dc3d785308073 0x34d4156866900f6)))) (q (q (q (w 0x243b887471a2a 0xe61c9867f0072 0x19a42408ecf01e9 0x19fc01c84a10946) (w 0x11640c940398726 0x12043a585cf070e 0x8ca01dc39316f2 0x23e20afc01508b2)) (q (w 0xe1c1e6869308ce 0x2de41c283e907de 0x64e1c980390da2 0x57e0af8461015d) (w 0x68e33e86690b69 0x68c1c9815f0325 0x3a6c412415f8072 0x110c1df81938f9a))) (q (q (w 0x34540688ecd07e2 0x2bc23584f709fe 0xfd432f8cfd0b1a 0x13c43688b790346) (w 0x11fc1c980390d26 0x328445c41af82be 0x21c4320801a83cb 0x2bc02c8063035e)) (q (w 0x1b445bc81a307ea 0xe40af847f1a2a 0x5540a540598726 0x19c02a8053024a) (w 0x3454068805907a6 0x11fc34984f709e2 0x2de40d1815f07ea 0x14e1c980390da2)))))) (q (q (q (q (q (w 0x26240cd8ca10325 0x2bc221846b00a6 0x345434980d109fe 0x57c766847f07ea) (w 0x2de401c86d10346 0x297c41840398726 0x34415787d900a7 0x56c27f847f00ca)) (q (w 0x166221846b1942 0x3aec4c485c50b21 0xe4c33f80590c3e 0x384a02cc45908c2) (w 0x2be22c84610a2a 0x3445c9851500a5 0x56c02c80af0e1e 0x110c1c98ca109fe))) (q (q (w 0x2e0c032405388d6 0x19a4039852302ca 0x16444118be90f96 0x19fc02985ed0092) (w 0x11ac01c84d50726 0x1f6a029c45908c2 0x1664e9857d02ca 0x1f2a057c4430209)) (q (w 0x52e70a804902ca 0x372443881f50b21 0x57e1c9867f0bda 0x218c14f863d10e1) (w 0x22b429f88e50dee 0x15f42bd84ff02be 0xe4c02981c50886 0x135423580af0296)))) (q (q (q (w 0x11fc3a540538072 0xc2c0d940af8902 0x28f449d89e30436 0x22cc07081070e86) (w 0x22842c088bb038a 0xe426f84d500a6 0x36741be81e08297 0x41c47d81231e3a)) (q (w 0x7ac0d28b2502f2 0x21c442b864102c6 0x2de40a5819b0cea 0x22cc43783cb0726) (w 0x1394450846b0f9a 0x116402984d51af6 0x52e01c84df08c2 0x228403981571a21))) (q (q (w 0x209426a846b0f9a 0x52c01c84df00a6 0x61c62986ba80a7 0xc7c548858f0c92) (w 0x13542c088bb0726 0x2ae20a5c03909be 0x18c42b801b04ae 0x1ee403d83d10cea)) (q (w 0x2de4032862301e2 0x57e01c84df0726 0x13fc24d84570d7d 0x22ec029867f02be) (w 0xe426f84d50b02 0x19ac1c988710bc2 0x57e0a5819b1312 0x64e1f7807b1c71))))) (q (q (q (q (w 0x24dc76f803b0335 0x57c334847f1312 0x18e453a415f8cfe 0x1ac404d82108347) (w 0x26e30a85690882 0x199435789371af5 0xeb447a88b0835f 0x14c5bc809b0742)) (q (w 0x2284083815f104a 0x6ce01c84df09aa 0x17ec29b8a4505b5 0x3abc0d68d8902f2) (w 0x78608388251162 0x2bc1c281430cdd 0x13e47908daf0cfa 0x6cc0d781e10b1a))) (q (q (w 0x1354450867f16f2 0x52c0af803909be 0x17c40cf8594835f 0x23d473881d68367) (w 0x22c47578107035a 0x6bc630868b030e 0x209426a88a100a6 0x6cc01c84df02be)) (q (w 0x23ea0d7c3930296 0x13fc03280d10272 0x16442f089d30d76 0xe4c33f865f0cc2) (w 0x6bc45e869d1142 0x137c26a85811176 0x3abc43a41398072 0x78608388251162)))) (q (q (q (w 0x8443dc81bf15b5 0xcbc03286b301e2 0x35ec05789d309fe 0x34e448a867d0bc2) (w 0x7842c68cd909f2 0x6cc0d788bd0272 0x160445d815f0296 0xe4c33f8b791142)) (q (w 0x4e601c84df09aa 0x24b43cf85a7132d 0x140c0bc89f7174a 0x36ac4e983450a22) (w 0x52e083853f0f8a 0x22b40afc51513a5 0x178409c803909aa 0x189c0a541af8bda))) (q (q (w 0x52e09c81af0bc2 0x27dc49685a7118d 0x52c0838eeb02f2 0x4e42f681af0a7e) (w 0x27dc75889028297 0x6be29f810702f2 0x6fe456870311e5 0x7140df80e5035d)) (q (w 0x228c6c78c3c837f 0xa6c3e280e5035e 0x341c5b686510172 0x13fc0df869d1bae) (w 0x24ec06880650562 0x13540e288710536 0x19a469c81390072 0x61c33f85910b12))))))) (q (q (q (q (q (q (w 0x2e61c9814b0b2a 0x6b40eb8e710b59 0x208c45185cb035f 0x41c2e58874837f) (w 0x24b40d58ec283c3 0x352c51b89f70a72 0x78445f88c70d3a 0x206a0fac1070a7e)) (q (w 0x1240fa80010c16 0x16240c380b9037e 0x52c2c88d390b2a 0xe426a83930cfe) (w 0x3ae205cc13900a6 0x2c9416c80710c9e 0x27ca0a5c10703ae 0x1af435c8e31043e))) (q (q (w 0x280c5038da10a22 0xf441d084b9131a 0x41c3e2806700e2 0x56c09141bf8356) (w 0x52c0dfc1bf03af 0xe4c0d788bf118e 0x41c024813900a6 0x206c5ce89388297)) (q (w 0x41ef88271062 0x1f1409c85390296 0x24e20a5c1070092 0x209c40d85a10a7a) (w 0x14e43e2800107be 0x6be08380490f56 0x59c09181d11571 0x1bdc42c41d1820e)))) (q (q (q (w 0x6bc2e581d103eb 0x4e40a587ab1d6a 0x231a0a5c0490172 0x14e42d286c10f52) (w 0x19340838a1b05b2 0x17842ea864b0c8a 0x192c2c48d690b22 0xe4c33f814b0c9a)) (q (w 0x2fba0a5c0490272 0x193c6ec8a1b0ae2 0x6be083817905b2 0xdcc1a786390dc9) (w 0x6bc08381bf1066 0x6b441441bf8bc2 0x17840d781bf117e 0x231c6df805a837f))) (q (q (w 0x41c0df88310d4e 0x26242ca86650be2 0x52c0c38c611cae 0x4e4029839316f2) (w 0x6ba02dc0490172 0x4642f08be3034a 0x16c66c8d39091a 0x14c1c9867f0916)) (q (w 0x16e02480b90272 0x266a0a5c65f17d9 0x208c09c81671776 0x2e445788ed114a) (w 0xe426a87c50c4e 0x36dc0cd405b80b6 0x15a40a541af830e 0x68c5f481bf8c2a))))) (q (q (q (q (w 0x395c4c485950cca 0x22b41a781af18c2 0x2de445788ed0dd2 0x2e401c84d50c4e) (w 0x7461c9805b1c3e 0x16c70f8b79069d 0x3aea0dfc1bf0726 0x395c2ca81bf0346)) (q (w 0x387c1a786650cbe 0x6fe5bc839300b6 0x61c15881af06c9 0x66a0d7c19b0536) (w 0x6fe02d81bf12d2 0x2fbc2b987b100b1 0x191c50184b50742 0x41c09c80530d72))) (q (q (w 0x122c08c85950bc2 0x12405c88e50726 0x239428a805b03a2 0x12405c8139037e) (w 0x11fc01d405383a2 0xc3c22e88968077 0x6bc4638c3d036a 0x2f8c03284ff1c06)) (q (w 0xac411e82ed034a 0x3540728d0d13f2 0x1243e2893b01a2 0x122c05c8119030e) (w 0x26240cd803b0536 0x14c49b805b1dbe 0xee0e881070cfe 0xef462686150295)))) (q (q (q (w 0x344c1a788e280a7 0x1641a5886080b3 0x6cc26f88b916f2 0x135427088ab0726) (w 0x19d202dc0390076 0x49c05640b980f6 0xa4403c83d100ba 0x2e44178f0b0fae)) (q (w 0x22ac26f88b916f2 0x241c9859509aa 0x17601d803909c2 0x2b633f8cdf1079) (w 0xba40c981a30029 0x246c68988e3015a 0x24083805b00ba 0x22e42458b790022))) (q (q (w 0x138401d88ab09be 0x395c630803909aa 0x262433283930b2a 0x68c04d883880b7) (w 0x344c02c88e300a6 0x2de448d86651156 0x31840d984d50916 0x16c2ca8e5719b2)) (q (w 0x137c270803b1172 0x14e4c483930072 0xb2a02cc31d11c5 0x19ac3dd80f106d6) (w 0x3cc1b582cc80bb 0x14c02e880f0d06 0x138401d867f00b6 0x243c4c4866b0072)))))) (q (q (q (q (q (w 0x145445c40538726 0xec01c84e109be 0x19c7b783d080b7 0x41c2c688c5057e) (w 0x174552859080bb 0x20bc33f805b0632 0x22ac1c980530336 0xec26f88b909aa)) (q (w 0x238a02dc03909c2 0x1354455853f0dee 0x138401d84df1172 0x16c43089670072) (w 0x138401d84df1172 0x28643eb405b8072 0x66c417805b08d6 0x1354455810700a6))) (q (q (w 0xec26f84e11172 0xb0c36440538072 0x16202dc67f00ca 0x19a402d84ff0dd2) (w 0x17b46e485910cca 0xe4c33f805311c2 0xec45584df1172 0x14e01c84d509c2)) (q (w 0x22ac26f8f091171 0x138401d805309aa 0x56443040398072 0xf3c1d08ae68077) (w 0x2e403c88c5105e 0x2de407a880f106a 0x3b3406388db0726 0xe426f86f911c6)))) (q (q (q (w 0x128c33484811d9e 0x137c1c9867f0942 0x55c3eb803b1172 0x3454370883680a7) (w 0x10462580ab0516 0x19fc004807f1882 0xd5476881550726 0x3b3406384df0076)) (q (w 0x14c5c280930072 0xee0ab87d71172 0x1e43618a9916fd 0x2da4049803b0302) (w 0x1f5c0298525170a 0x137c76680c702ae 0x56c0aa80391172 0x14e03389ff0077))) (q (q (w 0x9c440f887d0f75 0x20bc2e180810336 0xec01c88db0cfe 0x49409e8aa080b3) (w 0xba436e405b9cde 0xc044ef405d838a 0x1e4407805d0127 0x16402d87d700fe)) (q (w 0x236c033803b10c2 0x235202cc0530072 0x233c4418f351c46 0x34c01c88db0076) (w 0x19c01d812501be 0x203c078883c80b7 0x2e4040819b05ba 0x14c02c805b0002))))) (q (q (q (q (w 0x14e1c9867f16f2 0x238c76d8a7f11c1 0x127c26489070756 0x16645584d508fa) (w 0x16202dc86911c1 0x1e3c1c986d1017e 0x14c4558d9509aa 0x1b0c1108c1480b3)) (q (w 0x1e3c26a803100b2 0xe402988ab1b2a 0x166083811a80a7 0x22ac033803b01a2) (w 0x17602988b9073e 0x1741cc8c510fb9 0xe426f83930cfe 0x37a2029c0531172))) (q (q (w 0x23143eb89530886 0x235202ec7451432 0x1c402c409b81a6 0x1d7c3b280071256) (w 0x1934150836d068e 0x172416d82d9164a 0x211c4628059835a 0x236c1c9805d11c6)) (q (w 0xd5401d88830072 0x14c5bc8675105e 0x10e030804301fa 0x10e021810f1155) (w 0x36542fb80f10d85 0x1d1402c405d8072 0x16343c44059874a 0x19401f8059118a)))) (q (q (q (w 0x44424086dd01e2 0x3f4021805d1156 0xe446d83930cfe 0x20bc1aa803b1106) (w 0x10e0298b790cea 0x3c403284190d49 0x18601c84810dba 0x26a43768eeb11c5)) (q (w 0x18440783b510f2 0x19fc2c6867d0b22 0x18601c80530726 0x41c03080591189) (w 0xec441803911b6 0x2de433a882f06aa 0x884498406180a6 0x22ac3c784d500ba))) (q (q (w 0x102021c04300c2 0x19fc2938b85075e 0xe476680c7079e 0x10626f80530726) (w 0xe8437c88ef11c5 0x3b3406383cf106a 0x20bc02188b909be 0x236c1c98b790cea)) (q (w 0x1832021c0530072 0x2de426f8ecd018e 0x2ae01c80618726 0x41c6e8846f1435) (w 0xe843c788ab0076 0x66c18087f4815b 0x19b424b87950592 0xe446d803b0cfe)))))))) (q (q (q (q (q (q (q (w 0x1c5a05cc04310c2 0x26cc470887d135e 0x236c33f826d0b92 0x26aa05fc8b910c2) (w 0xe4c43886770822 0x244c6a941118072 0xaf430588e30d16 0x23142c68cd910f2)) (q (w 0x110c088882f017e 0x194078880f07a2 0xe4c33f80b90c46 0x2184029803b0072) (w 0x22ac05588b90086 0x2b41e980ad0f1e 0x31c2056c0530726 0x277c18082c5030e))) (q (q (w 0x164419385748173 0x2314471858d1986 0xe4c33f80b90c16 0x10c43080ad0076) (w 0x2ac45c803911b6 0xc9c55c88e08173 0x3a1c40787d711ee 0x34407980f10936)) (q (w 0x22e402983930172 0x218413680ad0156 0x10e01c88db0086 0x135402e849f16cd) (w 0x2b402188ab1b2a 0x19dc20c89aa8087 0x2b4021882f10e2 0x10e02980390726)))) (q (q (q (w 0x3cc24d80f9101d 0x89c16687bb0036 0x6e20c85f91a5a 0x3cc24d8f2d101d) (w 0x1b1c76d82cd0f76 0x2624335801b0157 0xe4c33f819b10e2 0x79200dc0530072)) (q (w 0xb3424d860d0886 0x19fc5bc80ab1a5a 0x13fc02980390726 0xf42055c4190082) (w 0xec50240ad940a 0x2e602088b909fe 0xe841d68f131189 0x3b6c45580b907a2))) (q (q (w 0x67c16085f91b2a 0x14c01c83930156 0x106400d882f0086 0x19ac15c89888157) (w 0x13fc7b780ac8173 0x23146ca88ab1172 0x16442ca858d0582 0xe4c33f80b90156)) (q (w 0x10402180530076 0x16200dc01b105e 0x220c174810706aa 0x3cac4554041905e) (w 0x184202cc01b0f1e 0x2cc40808d871656 0x26c6c240ab9e6a 0x2cc47118f350156))))) (q (q (q (q (w 0x10c01d80408137 0x231400d878f1156 0x2ba020c03911b6 0x36b41e88879086a) (w 0x19fc5bc862d076a 0x120433080390726 0x1040cd89888087 0x16403286570086)) (q (w 0x10600d80530726 0x10445c84df00e9 0x6e0298b790036 0x22e476680c71da9) (w 0x1061c980530072 0x2382021c79311c1 0x106020801b055e 0x6a02ccf1d0e4d))) (q (q (w 0xf4a01dc03b1e0e 0x1e3c26a8edb0756 0x14e02080530726 0x22aa03ac53f1259) (w 0x20c201dc0530076 0x206c0b0881d09ce 0x1b9c4174053904a 0x182c41940ab8092)) (q (w 0x20bc0bd881b0156 0x145402940ab8092 0x2ae2029c56d1062 0x102440e89d10432) (w 0x2b634e86bd1b46 0x6da057cd631d01 0x17f42cf882d0072 0x3dac26140b9895a)))) (q (q (q (w 0xbe40ac86bd1b46 0x1a7435a881d1052 0x151405fc33b0682 0x2b2079c0af15d6) (w 0x2e4259847709ea 0x2bc1aa80f30da6 0xd7a056c0af1a42 0x1a7c11140b98196)) (q (w 0x206c0678ab90d7a 0x32e418881d1052 0x32c4ba88451059 0x37ac27f8001019e) (w 0x2bc210804902da 0x2822065c39f1046 0x2bc34e80ad017e 0x34846bb882d108a))) (q (q (w 0x1084000881b02ba 0x1efc1cf8823015e 0x4a409f40ad8196 0x1cdc1328bb700d2) (w 0x1efc42580b906c6 0x20a4272855102da 0x33c31380af103a 0x206c1cf88230092)) (q (w 0xacc34940698e1a 0x1dfc3fc864f08de 0x1a7435e80b90a12 0xfec277838f01a2) (w 0x207441480691c42 0x33c0568a89015e 0x206c1cf88230092 0x3b5a034c4670e1a)))))) (q (q (q (q (q (w 0x1a642280690e1a 0x2b41db80d11ca5 0x161a05cc39f1046 0x2b454480b90ab6) (w 0x1a402486910e22 0xb3c1cf88230002 0x208c05780011036 0x2ba034c4df073e)) (q (w 0x2b603488250546 0x12b4056820100a5 0x14e03488250092 0x360a056c55f0899) (w 0x1a7c2be818b084a 0x2e628a80af8d7a 0x440d8167019e 0x1ad40348825103a))) (q (q (w 0x208c20f8ec88003 0x1e3c000883100a6 0x131a000c0531046 0x2214056822505ae) (w 0x1f7c37d8b51183a 0x20bc34484d708fa 0xe7c41240538002 0x44178053018a)) (q (w 0x15141a08d9680a7 0x2b2c02586d71cf6 0x208c0bd881b103a 0x209c2fe869d00a6) (w 0x1a6000882f0006 0x20b40008707105d 0x20bc0bd80cf00d2 0x20ca034c6b50002)))) (q (q (q (w 0x1a4000882f0de2 0x2b637e8ac280d3 0x1a6000882f00d2 0x441780ab0411) (w 0x1a441280531046 0x112c67d83a68003 0x171c2fe863119e2 0x1b244ed803e80a7)) (q (w 0x1c1441280530bc2 0x8bc34d864700a2 0x20bc2e381711596 0x208440e882902f6) (w 0x257c36d40518002 0x14440d85fd0d96 0x2c0c6b188310cf2 0x2082028c0011042))) (q (q (w 0x2092029c0010a6a 0x13ca034c707018a 0xd5440e88291cd6 0x2ae41880011042) (w 0x1a74055851b17f5 0x208419d83411062 0x196c57586070002 0x1c0441240ab9062)) (q (w 0x14441680ab00a6 0x1441b4882c8157 0x2ac40d80011042 0x804029881a80a3) (w 0x33c493405380a2 0x2ae41880011042 0x14441982010dd6 0x2092028c053104a))))) (q (q (q (q (w 0x95441240538a6a 0xec46108e8f109a 0x20a44aa89bd0d1e 0x4410858d103a) (w 0x80448c8cc8817f 0x208a05fc0bf1062 0x208405f80c59b4e 0x31441040bf8002)) (q (w 0x14c41040c58002 0x209c05f881b0002 0x229c610405380a2 0x122426c83f9018e) (w 0x2fe1d8868f0b1a 0x14441380c500a6 0x14e0b384a480a3 0x2094065c00106dd))) (q (q (w 0x109421840cf817e 0xe2c0c38a5081e7 0x3e607485910b26 0x9a080c4751bdd) (w 0x272088c6cb12be 0x46e2fe82a7178e 0x264a034c6fb00d1 0x146c410412781da)) (q (w 0x117c24841398002 0x10a42d785a90c96 0x2a406384e50a8e 0x2084256881d1cfa) (w 0x1d243cb86270002 0x30044af88251052 0x349c17683450ea2 0x207441485fd1b96)))) (q (q (q (w 0x1a7435e821f0d96 0xbac2a3413d93a6 0xf641ed84010f2e 0x12b44148de70e92) (w 0x20b4053881b16e6 0x206c6ab80011042 0x87c09e882d014e 0x1a7409c86bd13a6)) (q (w 0x4e6067882700a2 0x24dc0dc80fd0555 0x197433286670d56 0x1c0440d86c9104a) (w 0x1f7c41480a70bda 0x19e40288537103a 0x44209ec1391062 0x199c26c84c70742))) (q (q (w 0x20b436487170cba 0x30d404e411186aa 0x1d2436b80270ee6 0x38f42058357084a) (w 0x4442f08b1d0c62 0x12b429b88290096 0x20b42fe83010d22 0x19143b98f588097)) (q (w 0x4465e986d70e92 0xc8c2d2804f13f1 0x1dcc3ad8f59074e 0x44417687490406) (w 0x2df411b809c809f 0x28c1698ce08317 0x16bc3a4875704e6 0x62c088804f05da))))))) (q (q (q (q (q (q (w 0x2c743188217084a 0x441084ad1052 0x142c137404f8bfa 0x14ec2a087fd0332) (w 0x13c10f8705104a 0x4f4416804b1036 0x2084028881d0602 0x19e406788270002)) (q (w 0x205a025c1391062 0x1d4c2f587730fda 0x39f4054404f8e92 0x110c22888250147) (w 0x1d5c58e863104e6 0x20746198749009e 0x12b400088210bfa 0x20a4088895f1052))) (q (q (w 0x13e2fe86cb095a 0x10943188c330bd5 0x13e2fe804f07b2 0x4462128bf30bb9) (w 0x192c2478ad30921 0x15bc6018ef50ede 0x25c4051413d8bfa 0x110c09e88250152)) (q (w 0x20a42f382191246 0x17f408884ad103a 0x4f20c9c0011042 0x110c05188250896) (w 0x4440c986310816 0x2084256881d1052 0x1b5a051c5fd0002 0x10043fe84eb068a)))) (q (q (q (w 0x46c0c58425163a 0x20742fe80a3009e 0x15cc4af835e809f 0x20b4053881b0d96) (w 0x28c0b08a528147 0x29c40d8701104a 0x144025804f105a 0x441080cf104e)) (q (w 0x20c2025c1391062 0x44108701090e 0x20942a08052809f 0x44c40d8051009e) (w 0x12c47480011042 0x974265404b819e 0x34c4508404f8d12 0x1334027405382f6))) (q (q (w 0x14dc00088210cd2 0x12b431f817b00a2 0x1a8a027c04b105e 0x33f4029867d021a) (w 0x20b402885370996 0x1a24256863f00d2 0x14e027804b105e 0x19cc7538f0518c5)) (q (w 0xcc0ba40a3872e 0x282c051859717b2 0x120c62e8387072e 0x18fc0278053090a) (w 0x12c417867300d2 0x12b402885370fbe 0xf5c4bc8bd88097 0x19642cb803307a6))))) (q (q (q (q (w 0x1f7c1cb84830cd2 0x13c5b38386809f 0x14429b87df090a 0x12c10080aa809f) (w 0x20940718caa80a7 0x3f440d80530dd6 0x80448380011042 0x20cc0288537009e)) (q (w 0x143c1f9404f8096 0x59c0008821094a 0x209402582011036 0x12e028804f09b2) (w 0x13e000837b1041 0x2cb2025c04b0189 0x6c44d040518c12 0xc444c94053868a))) (q (q (w 0xff479c406981da 0x1ca416640a3892a 0x191c15d827e814f 0x1c1441240ab8bfa) (w 0xbe47ae40c58196 0x33e35a80011042 0x247c41885e30f49 0x2b2c2d48429018a)) (q (w 0x804089882d0bfa 0x191c40e882906d2 0x209c24884730c96 0x20940278823017e) (w 0x208402584ff0196 0x242471040bf8002 0x20c407e85290a42 0x2fc40d80cf1b0a)))) (q (q (q (w 0x208402584ff01c6 0x209402788230002 0x148410940018196 0x13e0c48a328097) (w 0x291a05fc0e30649 0x40c38e40c58a1a 0x11c54d40cb81fe 0x1d0406589f91b7a)) (q (w 0x2852023ce3f0e72 0x1da445740cf8a2a 0xe7462a4113913e 0xec4555411b801e) (w 0x11e14d80468273 0x4f63e487690f95 0x9f413d88a919ba 0xb4c000819b03d2))) (q (q (w 0xca43fb81a5035a 0x1ef401f83b919c6 0x5d644786910006 0x228c45485c90835) (w 0x20bdc33f0006 0xfc4296418b8336 0x1b9c457419387ce 0xc45181ad02f6)) (q (w 0x1bfc42a86fb0002 0x165c1e4898082f7 0x66c33b863b0b16 0x68e0bd812f0ce2) (w 0x6be09785a30b25 0x165432f849d1301 0x19244bf81750b26 0xc45185fd11b2)))))) (q (q (q (q (q (w 0x1b140cd81af025e 0x215437e88a10346 0x5ec37388af0dfe 0x5d633886fb1152) (w 0x5d60ba86ff08a9 0x29d4372856917d1 0x66e0f8800082f7 0xb2a0d1cb37162d)) (q (w 0xa40e941af8286 0x6d66ef8d628363 0x20dbc5cd06ed 0x6944b241bf83da) (w 0x41c2dd85bd0742 0x15942af8d7a83a3 0x345c16b8bd883cb 0x1caa0f6c3b308fa))) (q (q (w 0x47c09280ff0206 0x23642168bdc83e3 0x80e38088a88403 0xd7c1cd82390fdd) (w 0x49408f8363008a 0x218a102c0e10622 0x145c3f442099b0a 0xe2c6f242138a0e)) (q (w 0x88633c89248433 0x88e1c18b7909a5 0x279c2f083d50b25 0x1c343f3851b13a6) (w 0x81c3d086f50f5a 0xe24361839f0f36 0x81e11183831772 0x292c111c301014d)))) (q (q (q (w 0x14341118d5c845f 0x60c2868a350447 0x8ce58783828307 0x60c1ea831f1ab9) (w 0x2ee41c5879b0466 0x2de41c182070f72 0xe2411042078706 0x8863d086c3040e)) (q (w 0x31a119cd630619 0xc72340c788ce 0x4ae154812a846f 0x1ef211ec6b305c1) (w 0x155c0f2425d8ac2 0x9960b58aba83cb 0xcaa137c7d11ac5 0x158c41f427b87aa))) (q (q (w 0x1360268d6284fb 0x379a14fc04906e1 0x19e467a42a38ba2 0xaae1ea883c8553) (w 0x18b2156c0031021 0x21746b142b18e46 0x2565bc80948573 0x1c8215dc5d11455)) (q (w 0x18143a742bf8006 0x8a61bf82288587 0x2142c2850001 0x9e40004195832a) (w 0xa2e145800084f3 0x2146c28d0001 0xb7400042cf85c6 0x20e041800085a7))))) (q (q (q (q (w 0x203dc07b0001 0x6f400041bb8376 0x65e0cb8000837b 0x20cec19d0001) (w 0x4bc00040818102 0x7a60f48000825f 0x702000c1eb0001 0x71417441c1838a)) (q (w 0x7160e28d3083d7 0x82a042c0ff0109 0x3d45ef420b8ba2 0x16ec12881c081eb) (w 0xe2416bc68f0b82 0x87c15142dd870a 0xf1c12282e18d72 0x196c51b8ba70a1a))) (q (q (w 0x1a7429b81e515d6 0xf1c51b82e085c7 0x9143868d7b0a1a 0x2bac32d8ba70f3a) (w 0xfa436186a319e6 0x88434e83ef07ea 0x2cdc32982f4848b 0x87c2f082bb0b22)) (q (w 0xf1c6f0853b0d72 0xf32170c69d0a1a 0x912174c4d9018e 0xde40d682e305c2) (w 0x1edc11086a30712 0xe141748d7b05ba 0xfa41f783f5040e 0x91636180390f36)))) (q (q (q (w 0x1644170c5e11bb1 0x36fc0d683d505b2 0x1a342b384d101fa 0x35ec28682450f5a) (w 0x1edc01c879b05d2 0x1b0c103838905ba 0xfd41f48387070a 0x165a122c22107de)) (q (w 0x323416ec3d50316 0xb8e1108389040e 0x1784103884305b9 0xe24171879b13ae) (w 0xbe611083f507de 0xbe43dc80f517ad 0x81c1c4824505ba 0xe43cd40f58442))) (q (q (w 0xb8e36182e3048b 0xb8c2e582d70f6d 0x3d61c2838901ea 0x1bbc3d689d30441) (w 0x282c6bd85e10a2a 0xe2407a880f0e0e 0xfa411086c3040e 0x70207ac3ef07ea)) (q (w 0xe142dd424d849a 0xe24361860f1016 0x2a3c11042d78f5a 0xbe633f859885c7) (w 0x383a16bc68b05ad 0x1b0a186c1671182 0x296c3cd430f8e1a 0x13641eb4323873e))))))))) (q (q (q (q (q (q (q (q (w 0x19c10386c308ce 0x5643ce43238646 0x1b0a187c323061e 0x312191c79b0072) (w 0x60c2cc85e1030a 0x81c1ea80f502fe 0x1ee411082e30712 0x1ed207ac323061e)) (q (w 0x1eb20bfc0f51b4e 0x5fc122418385ae 0xb4444e41858d86 0x88616980b4840f) (w 0x39409080230569 0xc4443b820481cb 0x234c090c15901c2 0x3d543924205910e))) (q (q (w 0xf0426542459ec2 0x197c5a982b589a2 0xb462ca85930722 0xb445a986530569) (w 0x16541c8839716f6 0xa3c37d886285a3 0xa9c4a142d790da 0x1a7428885410ade)) (q (w 0xb8e2ab888e854f 0x9da191cda7040d 0x12412e42778542 0x132212ec4ad0d02) (w 0x3f429b864504d2 0x229c612818484d3 0x33242c680c9086a 0x22c2064c3b10d1e)))) (q (q (q (w 0x2842192c1ad159a 0x37cc45d432b838a 0x22da18fc31f0622 0xc45c85cd1b5e) (w 0x19344d88b76865f 0x6b45728b4b0bf6 0xed40de80fa8677 0x38418f8a3c81f7)) (q (w 0xd9601c88b6863f 0xda61d9805518d9 0x28421b5c103177d 0x197c4bb42cf859e) (w 0x10741c989810c1a 0xdbe1c88ae286db 0x9e62d8bcb004d 0xb2a1b8cb470475))) (q (q (w 0x6fa1b9c1430316 0x29621bcc19b1cd2 0x29dc6bd437b87fe 0x16343078e571986) (w 0x17340c388b1116e 0xdf60ec81d30b96 0xdfe016802b1275 0xe0e25b84290969)) (q (w 0x34a21c2cbe31161 0xe261308be51c1a 0xe160d281ad0709 0x215a028c34100a1) (w 0xd0645b88bd0dee 0x21cccd8d1125 0x183c07d4195832a 0xe6e0dd8ada81f7))))) (q (q (q (q (w 0xc3a1cec1ad137d 0x148400780150032 0x1c14429430f8a52 0xebe0c58594875b) (w 0x61213dc2d304f5 0x3e00c8015001e 0x164a00ac03910d9 0x6633c85f5032e)) (q (w 0x89e113822d0335 0x215a116cf4510a5 0x234c12a43b58e9a 0x27c0738426876f) (w 0x18e45bb40e79bca 0xebc0d98665069e 0x2ba0d9c56705ba 0x58443385150c3a))) (q (q (w 0x31425d8494815f 0xebe28680e91472 0xa0a1dec66d0599 0x1bb445d43bf8e02) (w 0xf2e2fd8b768783 0x227443380cf01b1 0x392c5cc8d6c81b3 0x192c18d830906fe)) (q (w 0x276c4788f55092a 0x216442f80ed0a1e 0x10ca1edc29b10b6 0x39da1efc29b1aca) (w 0x3a425e88e70196 0xfa63e2829b02ce 0x9521f7c0fd1cc5 0x1f141f483f190b6)))) (q (q (q (w 0x1f14202811e87d3 0xed61f483b487e7 0x8741c686cd031d 0x3bc15b888d0a2e) (w 0x3a418989e71476 0xade375820501df 0xed2054c0c70151 0x1bac4da42b7856e)) (q (w 0x214a15bc3b5056e 0x22ea15bc2b7192a 0xed62dc858101de 0x214a1f4c0ef0505) (w 0xff644e83f5815e 0x320405180e7153d 0x39e53884250b7e 0x19f40bf810f0569))) (q (q (w 0x19ac336814305ba 0x10163e2825487ff 0x1dd43cc854d0a69 0xf8c2e985d51eb2) (w 0x1b2c12a837707c2 0x87c2f543e38f8a 0x17ec4918633089e 0x38cc19b833916ee)) (q (w 0x58c73785df04e2 0x17fc61f842e82c7 0x13443bf85490742 0x11bc32584730a32) (w 0x940468493092a 0x1ccc3c380fd0206 0xbcc092811f03e2 0x58c0ac80e31c66)))))) (q (q (q (q (q (w 0x1f1434683770d96 0x22cc2b388bb0d52 0x22fc12a408d87c6 0x1f1404688b102c7) (w 0x232c12a408d9f02 0x1f141db87c50dd2 0x59c07382ea87c7 0x380c3e283770d96)) (q (w 0x39e1f186b50a1a 0xffc1c5851b045d 0x62c1ea85670366 0x22ec117c7fb0d1a) (w 0x23407388b70dd2 0x216c202408d856e 0xe2c11140e790ae 0x62c1ea81b307fe))) (q (q (w 0x23407341b38d1a 0x21ac4528254811b 0xddc450837701cf 0x20ec31b408d811a) (w 0x29a111c09f1ca2 0x16542c9838b0cd6 0x11bc72a40a787aa 0x40c07f8b1b0e4a)) (q (w 0x82409282f301fa 0x1f140ac80e31c66 0x29a104c4d911a6 0x3e0410443e38bc2) (w 0x2ada104c08d0dd6 0x9fc5ba8bd10142 0x146c24a864708e6 0x213c42c80e315ba)))) (q (q (q (w 0x1a34375820910c6 0x28604684d90aaa 0x217c104cf8111b9 0x23405086eb0dea) (w 0x1bac7c082828143 0x234050822d04ff 0x22fc4398254811b 0x2342e388b10143)) (q (w 0x15f421280a2845b 0x59c071850f0a6a 0x28e39688b71196 0x6ce2b381b3045d) (w 0x5c006801302fd 0x1f141db88ba82ff 0x1ba40bf81b3045f 0xadc046822d0146))) (q (q (w 0x14345178da88147 0x1bd47c08c9a8367 0x8b605186eb011a 0x28c11686f50e59) (w 0xe2c7be40a3811a 0x146c18c822d9496 0x5cc28d822c876f 0x22a4374818b0506)) (q (w 0x28c6d385010b8e 0x25ba046c2b7011a 0x17fc5ce86310b12 0x99c04340a3888a) (w 0x3cd4541813f028a 0xef4268408782c2 0x4fe1d9810f1646 0x4940f8801f0281))))) (q (q (q (q (w 0xb3414c8c3c803f 0x7c06880d301be 0x21c1808315060a 0x58471982f30e62) (w 0xd44282857909da 0x62c79a8d9b0146 0x22642e38867112a 0xadc35483e502c2)) (q (w 0x23442988911126 0x7e046889107fa 0x104c6b38a770a65 0x5b41a480b30162) (w 0x11a426c85550d1a 0x95c3e483370106 0x56455c815d06be 0x7c375889d0c3a))) (q (q (w 0x7e04688531132 0x227442980af1121 0x1bd4046801f0dd2 0x58477d401f803e) (w 0x7cc19e8f3e810f 0x171c08383530f22 0x214c44c80a382b2 0x223c4498867112a)) (q (w 0xff200fc08d003e 0x18c1bc40af8dd2 0x1bd44484063837e 0x7e046801f015e) (w 0x11c51c802d0929 0x35c2046c50d01d2 0xdfc325818f1732 0x33c24a84911eaa)))) (q (q (q (w 0x28f449d821b0dda 0x7c04c85c70536 0x1f140b180e90f8a 0x2ce64683c0815f) (w 0x7c37c801f015e 0x50664688ba815f 0x66a0a2cda7016d 0x9520aec28b0106)) (q (w 0x8bc3e2817396da 0xc041f141bf819e 0x146c4938a4703e3 0x1bb40df80e31176) (w 0x1be400f80af0316 0x1bb406c40af803e 0x26405788931122 0x3c2444740d9803e))) (q (q (w 0x99e547889c837f 0x7c1aa80d9075a 0xade0c580d9815e 0x33c550815d0f91) (w 0x224416982b70dda 0x7c04c80af01b2 0x3cd2057c01f0df2 0x1bdc05740d982b6)) (q (w 0xabc44e401f803e 0x5fe0bf87f2815f 0x27040c1819d0fa9 0x6400782110906) (w 0x6f42c689bd0cf2 0x4920decacd0376 0x24ec02381670046 0x3bc07487c51176))))))) (q (q (q (q (q (q (w 0x1b2c2c68cc3037a 0x218a077c68b0b3a 0x16341d78cc3037a 0x3bc42b868b0d96) (w 0xed4077c01f02fe 0xee41d78862855f 0x3be07782af10ae 0x1b7c242805f070d)) (q (w 0x12241d881391626 0x1bac1f4405f89b2 0x3bc0bf801f00be 0x5fc077805f100e) (w 0x1bb411740ef803e 0x3f41dd42af81de 0x1a2c56681a505b2 0x7c157829b0762))) (q (q (w 0x2282059c0ef0166 0x1f1404642b781ce 0x3b43a188a0811b 0x167405982af011a) (w 0x3a4062408d803e 0x3bc37c808c8167 0x163466181bc811b 0x5fc077c68b0d96)) (q (w 0xf5450941bd803e 0x60a157c58d0316 0x8ba179c07b0102 0x1434157435f837a) (w 0x7c28d82ae876b 0xd7e1af83b9811a 0xed41af8d6301cd 0x25121dac08d003e)))) (q (q (q (w 0x141c28b8a1b1c12 0x22ec238858d055e 0x21bc45988a10b02 0x7c34586cb076a) (w 0x60a046c35f011a 0xe6c661821102fa 0x62c1ea84f90faa 0x1a2c365858d03fa)) (q (w 0x50c17940fb81f6 0x105c2fc827b044e 0x62c1ea85930b2e 0x17a0bec2d30b1a) (w 0xabe00f818382fe 0x1bac04642f3811a 0x2341dc8282811b 0x6f444e408d85e6))) (q (q (w 0x22440dec3f5011a 0x14f42bd42f3811a 0x21c79a8351088a 0x167412e408782c2) (w 0x234179888f003e 0x1bb4046889107fa 0x9760468891015e 0x23412e8c950759)) (q (w 0x6f212ec08d04ce 0x6f6046889106aa 0x6f4133c6ed10a5 0x1b2c0be42f3811a) (w 0x9740de885305e6 0x21a0dec08d003e 0x224444c8867112a 0x6f604681bd111e))))) (q (q (q (q (w 0x214a179c08d04ce 0x1b2c17981bd02fa 0x6f612e808d003e 0xbce52089a50f21) (w 0x6f2157c2af0379 0xcf41ba43518dd6 0x2274083855902b2 0x2264433889506a2)) (q (w 0xabe04682af111e 0xabc42983ad02f9 0x23400f86cb037a 0x7c12e80fb04ba) (w 0x38cc520401f82fe 0x239c5cd89a51a1e 0x1f14074862502ce 0x3ee55b8e3a811b))) (q (q (w 0xf6a0bec6ed10a9 0x7c3a685cd190e 0x6f63a68bad0dda 0xcea12ecc8d118d) (w 0x132c26486670742 0x40c2a742af8d1a 0xa6c076869701fe 0x6b46df868d05ea)) (q (w 0x97400f85cd0ace 0x178c45a40ed837a 0x2cc34b8103092a 0x14346df80dd01d2) (w 0xa6c07682831146 0x2ce0de801f036e 0x6f40598c8d11b9 0x3b637688568167)))) (q (q (q (w 0x2cc0a0c74d0282 0x3f426c82ae8167 0x172c05985551b7e 0x1be442c41bd803e) (w 0x6f605981bd0e9a 0x6f40a2874d10a9 0x24ea059c0b31b4e 0x1a841e341bd8392)) (q (w 0x2b54046425d8616 0x1bb41f8408d803e 0x8bc643808d0617 0x1a441aa8718811b) (w 0x45c0ef433b8d6a 0x9040ec84450896 0x27e419d88d104b6 0x2db406e89f31342))) (q (q (w 0x234286825d1846 0xa6c2e68c870d96 0x2360a0801f1b9e 0x2343a68bad11b9) (w 0x1ad43e0886c822f 0x45e04688b7022e 0x2ce08b81830165 0xbba08bc58d1379)) (q (w 0x236059808d0dd6 0x2340a0cda71151 0xcdc1e5408d8166 0x2ce0d682db1b1a) (w 0x64c31082350bd5 0x17ec31985e10d92 0xc04182833716ee 0x3cd44ef8f2906c2)))))) (q (q (q (q (q (w 0x7c2e6826d02c2 0x60e04683e50d52 0x3d54248895d05e9 0x18cc2f086c909fe) (w 0xc1419b8b770bf6 0x277c79483610602 0x22c40ac80e31662 0x9b4346818310de)) (q (w 0x1aa400f85cd15aa 0x1c642b3808d07ca 0x2ac20c1c69106aa 0x37cc0c186ed10b6) (w 0xfbc05941838306 0x252c68141938d1a 0x60c11741df8d86 0x139408b800e8307))) (q (q (w 0x13fc2bc8c31153e 0x185c31985e10d92 0x24f415f84450bf6 0x6641b08301066e) (w 0x60c25686cb13be 0x173456a826d06aa 0x1aa404683e5003e 0x1f14185419982b2)) (q (w 0x28b20ccc5670332 0x47c24880fd08de 0x178436484ff01c6 0x1a3415f85fb0c66) (w 0x277c18083550d52 0x17341368361066e 0x60c00f856702b2 0x664076808d07ca)))) (q (q (q (w 0x35c06640ed845e 0x2db479c8b9b1776 0x15e42be84250896 0x3b400f815b0a1a) (w 0x35e0bf81de819b 0x22c40d682f515b9 0x3b400f85cd0d1a 0x1adc12240cd819a)) (q (w 0xc5c1838e0d0446 0x9b471989df06c2 0x60e2e68b9b1776 0x17841c5858d0f8d) (w 0x146c3278a47092a 0x3b406680e3158e 0x199c55540cd8ace 0x155447a80b30742))) (q (q (w 0x3b62aa82af01fa 0x3b44638f8110b1 0x173426c86eb0df2 0x288a0ccc01f019a) (w 0xcc3ca4223854a 0xf3c02a86c30062 0x3c0f58587082a 0x1be42648485018e)) (q (w 0xec409c848904fa 0x7c348819909b2 0x1560668555011a 0x22fc42c8183118d) (w 0x3b402a81550dd6 0x7c2e680cd09b2 0x3340bf805f0f8a 0x156066805502de))))) (q (q (q (q (w 0x952046c66d01ad 0x15445b88cb10fe 0x217c3758208819b 0x15404c8055019a) (w 0x7c0db82b680ab 0x9fc42a409980aa 0x7c0db8099028a 0x15602a814100aa)) (q (w 0x224a04cc51116c5 0x112c2f5405f80be 0x17ec3198d2f043e 0xcdc19c833d0dca) (w 0x59c5418361180a 0x1734365889d0d52 0x226413688910d1a 0x348a066c01f00aa))) (q (q (w 0x226406683550c3a 0x33602a8891003e 0x2bc09cc05504ce 0x1342057c0551122) (w 0x15f407e86291d8e 0x1a6c0ad86b9023e 0x5ac0c985150cce 0x17343468e870f92)) (q (w 0x22741a686cb180a 0x7c44c88910272 0x15444980cd10a6 0x45439c89a68283) (w 0x2d7a065cbbd0196 0x1a6c15088d10bca 0x2cc16d82d90c02 0x6b40a080cb0732)))) (q (q (q (w 0x173443388951126 0x227405786cb180a 0x7c44c88910272 0x3a059c055019a) (w 0x43c02b84fb10f2 0x163430b86190382 0x2cc1d88cc9159a 0x2be00f80af07aa)) (q (w 0x5fc26c80ed00bd 0x15444c80af0b9a 0x6fc448405f803e 0x26a057c05f00aa) (w 0x17c447889510ce 0x224444c801f02ce 0x15444e826700aa 0x1ffc6658c088137))) (q (q (w 0x30a440983170e7e 0x9b44e281671506 0x15c456840b38b9a 0x1c402c8d7d0c92) (w 0x3c4c0bc8b2505b2 0x14e40d68353181a 0x2c92066c5cd020e 0x388c09180590392)) (q (w 0x225400f815b020e 0x2244447889910ce 0x16602a809b00be 0x112c57c8db11e75) (w 0x2dd446840ed888a 0x18dc2f2851504a6 0x1a540d3807101da 0x33402c81d503b6)))))))) (q (q (q (q (q (w 0x2cc08385390d96 0x225443380af0136 0x17c44788990b9a 0x16602a801f1122) (w 0xb6c16c82a111a1 0x3340e581d6819b 0x41c02c825b04c6 0x2244057809b0166)) (q (w 0x226443388950d96 0x15402f888f003e 0x164375889c80b3 0xdec25a409b80aa) (w 0x1a7c6fd8e510d7e 0xc5c65885e50c8e 0x332c4f140af84da 0x17741d440b380e2))) (q (q (w 0x6ac4f98a43131a 0x1de419c826d035a 0x3b608380af1c1a 0x2c940ec8d9d0e49) (w 0x41c0578e0d01da 0x94c2e6826d0166 0x173413680af0166 0x1be442940af820e)) (q (w 0x223c2b6809b015e 0x2254433889900be 0x16402a86cb003e 0x172c6a388b080ab) (w 0x1ae42f0824880b3 0x234a02fc2ad0d36 0x1f1402a82550dd2 0x2be20382a28137)))) (q (q (q (w 0xa6c4458d5d1846 0xa5c5aa40ed8626 0x357470b86be821f 0x3cc2be41398a1a) (w 0x4e41ac8c270af2 0x1f1414b87530f46 0x1434701833d0672 0xc5c54140f38d6a)) (q (w 0x154313809b01e6 0x189c3658bae8137 0x50604d80f380aa 0x51628680e907bd) (w 0x357435f8ccb084d 0x3120aac50d1eae 0x8aa0bcc50d05f6 0x4d438e8c2700d6))) (q (q (w 0x1e143d3817901b6 0x64439c873d0e7e 0x1f1473681d503b2 0x55435a850d1c06) (w 0x1d9c665849480d7 0x36c0a2806a81b7 0x9143b2406b8a1a 0x8740ea81ab068e)) (q (w 0x143406d87c50d7e 0x3d9a0aac1f303ee 0x5fe1c683d90b7e 0x1ae035832102a9) (w 0x357435f802b084d 0x91a0aac50d0366 0x5e409d8135014a 0x1cf439f87850f4e))))) (q (q (q (q (w 0x29628681cf0322 0x143406284270929 0x123c2138dd88277 0x4ec08a857f05b2) (w 0x234412180a503a6 0x1ad42868e031cda 0x1ac0aa82ed028a 0x1e8c075817880d7)) (q (w 0x940e940a58e3e 0x840d840eb805a 0x2940d380eb092a 0x380c0aa82ed00d6) (w 0xd1a010c6b50a1a 0x101c1c6876b0eba 0x14343658d5d0d7e 0x1db43c3817e80d7))) (q (q (w 0x23ac1a3875f0eca 0x1b2c035821f013e 0x7cc0fb84ad0a1a 0x6cc0158d5c80d7) (w 0x31401588ea813f 0x84035809f043e 0x7c02a86270d96 0x860a0850d0136)) (q (w 0x42c45a8135184d 0x39b42138b251bb2 0x15431386cb02aa 0xac35a850d1c06) (w 0x1ae00f89cd036a 0x1341d486490215 0x4241c68383096e 0x1d8c3b0876d0eee)))) (q (q (q (w 0x7dc0f983470ebe 0x6d42e5802b00d6 0x23b41bb8471139a 0x1b2c04d81410042) (w 0x7c3e280550c4e 0x13637488ba8043 0x2b7c458409b80aa 0x191437282ad0bf6)) (q (w 0x145c151409f8d36 0x43a052c6bd0d76 0xe141be81d50046 0xcdc02a86270bd2) (w 0x22cc14b87a3003e 0x26c35a801f013e 0x159c3468355066e 0x228402c80211142))) (q (q (w 0x1660108055003e 0x356450e82b90a95 0x1b2c706878700b2 0x8445980550c4e) (w 0x8741c281d480b3 0x1a342b3809f0d76 0x7c02a83771142 0x26c18b83550d6a)) (w 0xe8450e88a0818b 0x172c458832f1a8e 0x75c055003e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,792724804889280552),(1,2040039),(2,572010485164728385),(3,1769950938648330244),(5,1040455223477985427),(7,14631420108),(10,14295105600),(12,139103388934184),(13,136353737015348),(15,140201960611880),(16,77076842964908749667950640),(19,534855082268683806469490794558),(23,542276074888402492169013829684),(26,119688342092277902438055995),(28,1974485),(29,16644743288),(30,7342691439533838475398),(31,139101174472756),(32,138555109843064),(33,1135043453593026613),(35,3763518633292515835908),(36,139102516093015),(37,9335065932723051700289),(38,1148550411164024928),(39,38387305865350358489178150),(40,572025879065534511),(41,69822545518599),(42,140203840405625),(44,5172569110146308742952594539151404),(45,9298275971834409558036),(46,118211795271732),(47,23295492566928031047837623232281795797758681776180),(48,131956496572468),(49,8486398591398317195304),(50,120960574963860),(52,50583239663669),(53,42373442546001751009387348321798447148),(58,572017632325853206),(59,631423777755100336306609701014),(61,9195020328),(62,1139547061340799040),(64,9195003944),(65,9731907624),(66,3557031955),(67,4169441595551012896833),(68,1144046262251348174),(70,609139043068906732208023289988),(73,851242456342405152),(74,1139530566922313936),(76,563012082338471968),(77,9408848400464957349984),(78,554003234286264358),(79,347129889931251884321016738244760840175657),(80,126450683093077),(81,36574175484941382082641985),(82,309521886191296826383117172780),(83,8707709969686982205492),(84,1013430877068910752),(85,609131789255338256202973634643),(86,16711950460),(87,4132561602807366795308),(89,468422193223901189),(90,76170222711481077169332276),(91,8301998720050741059670),(92,4612122903879489126432),(94,47830500802579),(95,5704392712),(97,1144052860462170209),(98,347125236943580500140009379061532320989229),(99,15101280465),(100,9372026980363111424146),(101,31434506514407811365134357),(102,38085074315860113300439062),(103,138552692973661),(107,609139043068906732210103664772),(108,7584096333),(109,3837337145229770563589),(110,50583239565331),(114,29140413759493),(115,117654254436437),(117,77077286096607280269885525),(118,2535578528344846093088137098412073),(119,9408979015305618800680),(120,117107988783156),(121,1148534461534511168),(122,118207298977924),(124,1099008066617778229),(125,168798831447851581446187846678836261797932),(128,67076786659347),(130,8389402704),(136,4169459613798350053421),(137,1144053407936053374),(139,16980435149),(140,139649050722388),(141,1085487370789486725),(144,58278545989685),(147,50583239622709),(149,139101174456467),(150,8302021209458690121872),(151,136901613223976),(152,14161494171),(155,572025873629356040),(156,110016861775406172570353708),(158,1139528367697166352),(159,4990076944340798233295274994884660),(161,12013690932),(163,37783101304549962534101012),(164,7674638251220450508936),(165,1148548762098712766),(174,869295894159302696),(175,69827377856609),(177,1035883995898486850),(180,596758434045349691514223460526),(184,4685981958661636603942),(185,563003285909971010),(186,139104932773974),(187,123314603042287727302688800),(189,631424986976139913159822000214),(190,1148557007562391616),(192,62871669612198455084646532),(194,9798992004),(196,38387305779774817938227237),(197,11073388584),(199,1315075283132653572),(202,6494033127949890265128),(203,11611185192),(205,828759099466383400),(206,11074052136),(207,11611185204),(208,11074052148),(209,170161456459297296288763959029941179629612),(212,1819516378978721824),(215,9002839860471584153652),(217,563003285440004116),(218,53332153114692),(220,609133602755144512689226924182),(221,127005338427432),(222,238713322856415241),(224,95668719894569),(225,126455515504774),(226,105565531840553),(227,292768064666509353),(232,1108016365720846423),(238,68726725271643),(239,609139043068906731107370811524),(240,572023680042459177),(241,1108007568621101203),(242,122609976574048),(243,9298118361792853803060),(244,828759099600830504),(245,136352328261673),(246,76472749417889753648914594),(247,116556286443604),(248,6051022999119355945012),(250,1148550411566497856),(253,1139534415213011092),(254,132506654711860),(256,2576168110887034289506732560728108),(257,1139534415145074774),(258,138546787131445),(259,9298122900026627661908),(261,21104030036376312076124459336202666028),(262,262474118076930293647676858374),(263,131948576833616),(264,102266259734690),(265,2576175536713659902441901108248638),(266,38387859393796452441759781),(268,108310284689493),(272,76170222711448091618607144),(273,74357940935341591244529716),(274,131956026753228),(275,1067454278367510568),(276,314470926044023834573554679852),(278,738659064540209212),(279,138553498501205),(280,572025879736623145),(281,68177841971287),(283,136897654210624),(285,549710667369640007405794762793),(286,120960977658043),(287,69825900986415),(291,831933489464146074151954939920),(292,8892402629997194043444),(294,105014568730665),(297,3910988990995329368068),(298,58280626528322),(302,563003285439995957),(306,132504104345735),(308,534855081272483060347640209431),(311,572010484829167648),(315,122106193763040056035655739),(316,106114751782952),(317,869292596227637288),(320,8892267488468502978696),(321,138552828133500),(322,97318390079528),(323,534855083965820281250889596948),(324,8523849793),(325,106114751537192),(326,132504104607784),(327,16711688304),(329,468430990793490473),(330,4362584112),(335,139096744730711),(337,4132561606655657492524),(338,12550823988),(339,1416267480067650672120021707233110163949305900),(340,139103724667044),(341,882806693041438772),(342,631425591586592153365460287678),(343,631416523388494348350512750633),(344,8855455086004157857844),(346,9076798001593970106518),(349,33853944744784538091667500),(350,98417364869172),(352,101715899752500),(353,314474553079813667132507963450),(354,846777896022474804),(355,9002857885867223318580),(356,9002857885867223187508),(357,9002839868169239298100),(358,9002857882567748780084),(359,136903627644968),(360,9150648028283591229560),(361,106115287646248),(363,136897520074816),(366,124257967702056),(367,9187469458837174001826),(368,130300517253171),(369,1013432525932642388),(370,136902151184436),(371,15503908903),(372,1013429777355817156),(373,563003285440168001),(377,2292174748450641620129351741784068),(378,74357129228999522687541286),(379,69826438160422),(380,1062973771169169572),(382,9076897086833086128283),(390,309517049934625066598818914345),(391,1139534415615680718),(398,69825498677335),(399,140202765713461),(401,9298122900026627661911),(402,8265109710207671672871),(403,1139542661952872654),(404,139100906020916),(405,1121514517600575529),(406,314468810091802611547631706116),(408,139100905906228),(409,123154966773793),(416,1008875593280520256),(420,123709823836305),(421,106115691282594),(423,140200551743650),(425,57181517570055),(434,123159597416544),(436,9076770979996406718599),(437,1468225711097045015),(438,623997044287512719225718587444),(439,132505648341128),(440,4381532826993512873827626817757222),(441,9002839851675423244328),(443,6980034645),(444,8486331026406911295528),(447,4630945797),(448,138554573168781),(449,47834259382294),(451,950348591616016516),(452,14905446628855235551270),(461,9076883578784056729640),(462,495453140528119849),(463,15101255893),(465,38387305950939093246844969),(466,6912925703),(467,1468220762757849094),(470,1139534415010627648),(471,68725986992181),(475,90168342782017),(479,1085491219617448060),(490,2007092),(501,1121517267790217412),(502,572014334193319983),(504,864744460473876544),(505,218256615145492),(507,131955623329879),(508,132506655138007),(510,1135023667215605844),(514,7114334293),(518,123159530176599),(526,16443416628),(529,14966071388),(531,504463086280081412),(547,436900846203306001),(562,9187478468785342161058),(573,14757800630218742456338),(580,127008694296791),(588,594278926857314722547483836551),(597,4161183751),(599,139652339761278),(600,69826102698049),(606,3557031941),(612,999917878962077846),(615,140202229817479),(628,52232909922324),(636,134156593717453),(638,846777894210412596),(640,126458200227942),(654,69827377856589),(655,1085491219482181696),(663,138553499295956),(673,954832948380205121),(681,596752993362684115716882366528),(688,1139537163924217958),(693,138555176984700),(704,1139533865389334624),(705,1139514621251829812),(709,1022420481855488052),(714,15839297700),(717,21103644531929143014340069997037010948),(721,1022418281489924148),(728,15101255815),(729,4686036006804967399511),(730,972894631594336308),(731,572025879535558743),(737,1116968032187777040),(748,11207688245),(749,139104395132992),(764,1135039063399170220),(773,69825498636353),(774,72543519129698676002537524),(784,1080995317645164718),(789,314474553079809162984198832194),(797,1112492474402897972),(810,572019281996005417),(813,69827377741886),(829,139103388934196),(830,15167692852),(832,139103723774005),(833,117110337478708),(835,83023128199221),(843,29140413915141),(854,69823657405496341939363893),(865,131951194325124),(872,972894630654926900),(881,314474552821442132317919584288),(903,8117553797861739757620),(905,1017926228882333748),(909,7181320245),(911,1751958533056086060),(914,1823994134176776196),(917,19948751844240868136501252),(919,932341890627543176),(925,3252517),(930,572013784035156009),(932,1769972931565568044),(934,5704785973),(936,1819512527466643500),(937,1842030525603495980),(938,1134976933408022593),(940,3350833),(954,3252551),(958,14794766178158820032578),(960,14610298737421724516418),(961,6936804515419081547828),(962,3318097),(965,1139534963693428788),(967,14765711573),(975,69827377619015),(985,68727060570153),(994,67),(1001,2751627271),(1002,134155922079877),(1008,1121520016703504534),(1009,138555176222816),(1013,1139533865390080096),(1016,69825498636373),(1023,15089999660526313381934),(1024,544994385696464934),(1025,35738288988177),(1026,3837305611237292580869),(1027,117661972824128),(1028,138553499295951),(1030,1040455223410819208),(1034,6510329941),(1036,68726725288001),(1045,139652339056725),(1056,1144041313240334420),(1060,1121517267924459716),(1064,1085491219751043205),(1078,16107044928),(1085,508963935249268753),(1086,103908211294240),(1088,9002839860471583375411),(1090,1108004270019068039),(1092,4685968447862754254886),(1114,342311506039324676),(1120,68723839295520),(1126,69826572197929),(1128,38085074315869460088864812),(1130,18777495616066588343973959022728495108),(1132,69827176546369),(1139,46732801212438),(1142,1148535560240545856),(1144,5704745013),(1149,5838733332),(1150,572024230469492798),(1155,9408839395470833500310),(1156,123709488226454),(1158,1116962534965780577),(1160,126456656355462),(1163,136897519943744),(1165,977386680309416000),(1167,262472306053458114634320543810),(1172,1040450275608510614),(1178,1148541614467235975),(1179,134156593676493),(1181,3557064724),(1183,136905774579798),(1186,1108012517093523543),(1190,3579051173861910544396),(1191,563003285440045109),(1192,311992929976338370548002816066),(1196,69825498669118),(1203,8389402718),(1205,508942496181854240),(1206,572019279445434400),(1210,69827377725500),(1211,9298258023415256064196),(1213,1085498365838753873),(1214,69823350833184),(1215,69823350849574),(1216,136905708208312),(1217,572025878327337013),(1218,4026966052),(1219,9003029011654390005852),(1220,15168348324),(1221,1080969473349263401),(1222,5839044627),(1225,414377898989232148),(1230,4685941425713019625513),(1231,508960088569323561),(1232,4161183782),(1234,218257487486980),(1236,9298258023415256023236),(1246,16980394189),(1250,53330676531248),(1251,137997098778716),(1252,130300517498972),(1254,53332153114644),(1257,69827377856604),(1258,69823350874150),(1260,50583239802933),(1262,8523227183),(1263,508942496047636512),(1264,57181517258799),(1265,5838635016),(1266,414377898519330836),(1267,563000536660975669),(1271,1013428676568686728),(1272,1148555905367113890),(1273,262463237744544753136515039236),(1275,69825498636358),(1276,3557081110),(1278,563017031214399533),(1282,114905475416096),(1283,1787965337157812228),(1287,69824558932006),(1288,16711868600),(1291,572019281593114665),(1292,53329065590801),(1294,5839167558),(1295,5839003668),(1296,10133946406),(1298,1139547059529613432),(1305,5704687652),(1307,563017030140936269),(1310,4026966036),(1312,1783483730447679532),(1315,563009333223923732),(1318,136897654390896),(1322,6510256196),(1323,46732801359908),(1326,6510256136),(1329,69825297104934),(1333,53332622876704),(1334,6510329948),(1335,122602056810528),(1336,563003286044188704),(1339,1148553160883396798),(1341,562985690569449504),(1342,2535563672762512274618840083185730),(1346,136905708183736),(1349,1067415241476603952),(1351,1024053),(1352,8389042226),(1353,9408974517197441671207),(1355,74958714018894319236644896),(1359,311992929939422362203222278210),(1360,62128917282833),(1375,8389320789),(1377,138555177050236),(1379,68725181661204),(1380,932333093527847048),(1381,572024230469492830),(1382,15503909030),(1386,1080930438203580457),(1390,8389304402),(1392,35735470219272),(1394,495453140528185385),(1396,6510272597),(1397,69827377872990),(1400,68726725189697),(1404,123314603042287727034376258),(1406,8855473099851636269140),(1407,1035945576267300947),(1409,572025879736934494),(1418,9372026932528314458153),(1421,9408852906269715611798),(1424,1071978770998018193),(1425,14228299911),(1426,5838782483),(1430,69827377872958),(1432,2751725573),(1434,131948576833584),(1435,563017029335531597),(1438,507923),(1439,81919321194564),(1440,53332421550148),(1441,69825498669088),(1444,2147663891),(1446,563017027993190445),(1448,1139529467276443853),(1449,1117015317564457080),(1452,9076798002144061571095),(1458,62129588469840),(1459,122060287959175),(1462,8389484636),(1465,68725651284027),(1466,8389361723),(1467,9408965508355497582782),(1469,1117010915222388856),(1475,277330608654923736974124138512),(1477,127008492937429),(1478,1108007568553975958),(1482,68725651152941),(1483,1004420927289540672),(1484,468430992672440327),(1485,46731995906053),(1487,262470492037476332790708486148),(1488,1144034166146474110),(1490,8523702366),(1492,56080931921960),(1498,572024229395554336),(1499,572025876515348512),(1501,2751725575),(1504,127008023158934),(1508,999917878962077719),(1510,69827377504288),(1511,972895723387936791),(1512,68727060791341),(1516,981902929958592674),(1520,8523287566048020906046),(1521,140203907670182),(1523,571992889958408224),(1525,2515298598550982996049172416266306),(1530,999917878961037335),(1531,1040450275608494216),(1535,69827377766465),(1536,122408425186410819356295234),(1537,119688342092277903713206338),(1538,1004420928631717972),(1541,1004420928095387712),(1542,544992182982221832),(1550,1108004270019068111),(1551,972891332254245000),(1561,8523726907),(1564,139646433157205),(1566,2150190453584585924434242635448324),(1577,13154680941),(1580,4169450606599229415441),(1582,118761685311583),(1584,16577495204),(1588,134156258173092),(1595,69826370846742),(1598,69827377668149),(1599,563003285842878496),(1602,2150098845719558045365482201071620),(1604,544996034964144169),(1605,35737282281494),(1606,8389304373),(1607,572019281995571222),(1609,491573),(1610,532533),(1613,9298240003512342618217),(1614,6510256150),(1615,69827377668161),(1619,3557031958),(1620,6509994006),(1621,53330676203540),(1622,69826572197905),(1627,990910679573217428),(1630,1108005919353659542),(1636,15973802199),(1640,57181517406249),(1643,7181320242),(1644,15503892644),(1645,15839436964),(1646,508960088569397265),(1652,14227628085),(1654,6510272532),(1657,69827377741889),(1660,572024230469492801),(1662,9076798002144061571207),(1666,139104396001444),(1674,118761551708308),(1675,139102651064525),(1677,118761685901447),(1678,999917329072046230),(1679,4362584124),(1683,572025879736934462),(1685,69823350874134),(1689,121502545084448),(1692,134156258173124),(1694,1085491219751534728),(1695,9335065929974743187652),(1696,9335178535360133562461),(1699,140203907670231),(1700,314468809833471633322033012780),(1704,1121512863770214484),(1712,963887429252333654),(1713,8322211925),(1715,131957436235919),(1718,262463237744553761983627837444),(1721,6493907013966452818001),(1727,68727060832273),(1728,9194176532),(1730,4362256404),(1732,495453140527923222),(1734,495453140527947798),(1738,14430150804),(1742,5838544903),(1747,712789),(1748,563003285440184340),(1757,309519165997544756919495245870),(1758,46732801130504),(1759,56628405936150),(1761,107761266991175),(1763,14610330271413866733609),(1765,4612235519711716900941),(1767,46732801286149),(1769,468400752277372945),(1772,68726725247027),(1774,1139543211909054528),(1780,1040445876286398599),(1782,149741855825782718108185127149784916967428),(1784,1144053406526062688),(1790,12027628455864977121286),(1791,140203907670055),(1792,69825095983126),(1793,16912310364),(1801,1135026966690889852),(1809,47831507533831),(1811,134155586535557),(1813,382843355815747604),(1825,9335016377178527531072),(1826,463924093772226582),(1828,76171329727817776872530084),(1831,19948751938817560292696068),(1835,16174915748),(1836,2150173131189781296628164591108116),(1841,5172633493308612027649046307143830),(1845,2535563671855448907461402672087084),(1855,4169459613796068098093),(1859,53329065574417),(1861,262474119257666047147430453287),(1865,508963935249285137),(1868,936836693155217543),(1871,46734747738132),(1873,69825498456124),(1875,118760544469125),(1877,364829504176177156),(1893,69822545518633),(1894,15101288661),(1900,15503892517),(1909,127002116628567),(1918,76472749417889752642257060),(1919,1076479072627450006),(1920,139104396042404),(1921,1139531116745236676),(1924,6510272565),(1926,68726725247041),(1928,4649142514806572949550),(1929,56630687875113),(1934,2147663877),(1936,140203907670151),(1938,132506655056079),(1946,62128917159968),(1947,1010196854899879905402200621122),(1948,32039928803546090067722260),(1952,2535603291981593446170170386497582),(1953,76775866424604137023455430),(1956,1139533859148005463),(1959,69826370871318),(1962,50583239294995),(1964,98531513050719486512644174),(1968,1824004582758588422),(1984,8389304385)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2596744 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bdc42b80c500b1 0xcdc02a802101d6 0x16637a80548043 0x8602a86f50041) (w 0x26e01089c50135 0x17ec1d080fd00ed 0x6b41ce829305b6 0xc6404d40778d1a)) (q (w 0x27ca04dc02106ba 0x1f144d0825d01ba 0x31635a850d1c06 0x17a084c1f500a9) (w 0x314084860f0dee 0x1dc1a0850d01b6 0x7c02a86270d96 0x8404d80f30d6a))) (q (q (w 0x3c84126405f8ace 0xd3442c407797c6 0x45417a8da88217 0x42a087cc0d035a) (w 0x154087810b80ee 0x43e00f80f30d1a 0x94c087834d172d 0x1ad42868e0301b6)) (q (w 0x17c01086cb01e6 0x26c1a0809b003e 0x17e02a86270d96 0x17c47689c51141) (w 0xddc01080550c4e 0xc5c4e2804c80bf 0x17c010805506ba 0x1af410f86b881b7)))) (q (q (q (w 0x1bdc1568108821f 0x159c084c6b500aa 0x42c02a862711da 0x192434d82d5035a) (w 0x84079850d021e 0xddc02a80db00be 0x1b2c06d8341003e 0x15437a80550c4e)) (q (w 0x36e6a3805480bf 0x42e6ec8b370545 0x17c07585cb02c5 0x268208ac01f0f8a) (w 0x15408a80211bfe 0x34e417082d4826b 0xe2c5f183d5034a 0x23b46b181b50a1a))) (q (q (w 0x26c08a813501b6 0x8402a862701d6 0x91a010c05900be 0x1e143d1813906b6) (w 0x14345b987510e3e 0x3d8407f8caa80b3 0xe2202fc7c50e4a 0x2e6c02f8a9311a6)) (q (w 0x15437481671776 0x15202fc01f0042 0x17c026409b8dd2 0x2342026c0f300aa) (w 0x974062823901da 0x2e5435a8e031b9e 0x96402c405f8a1a 0x1ad4701805984d6))))) (q (q (q (q (w 0x42a062c50d172a 0x3b6324864f0542 0x1ad42868e030809 0x2942b3809e81e7) (w 0x1ad419b833906ae 0x27e42b82610d1a 0x10ac1508e6b01d9 0x27c1ce829305aa)) (q (w 0x27840d688b30f8a 0x228437b885704c2 0xddc02680f31162 0x7c01080550c4e) (w 0x14345ca8058813f 0x7c2e580a080b3 0x109c6ec82d48143 0x27340da806b0056))) (q (q (w 0x284075402b91da 0x27e06d806b813e 0x15742bb897b001d 0x271c08440a18a6e) (w 0x1dc12480a10bc2 0x183c2ce82571e4a 0x314476850d00d6 0x8402686cb00be)) (q (w 0xddc02a8627003e 0x17c04f88a080bf 0x36c015405f86ee 0x14347018b9500b2) (w 0x154313804d0d6a 0x8402f81cd00d6 0x1bd402f80eb003e 0x26c1fe401f80aa)))) (q (q (q (w 0x1bd400f889106aa 0x1bdc02a402180aa 0x7e00f802110a6 0x2e2010c523001d) (w 0x62c000402b8632 0x340098184809b 0x3c41b9400d802e 0x32a418f4013883a)) (q (w 0xe7c3468b8d01fa 0x135467e805d003e 0x5e00f847d0d1a 0x166040819d0335) (w 0x27e2015c1610055 0x32a445d405f934a 0x159c00b406b81fa 0x103c3438cb6802f))) (q (q (w 0x2f041e983cd0102 0xe3c26a847d0762 0x175c2e988d880ef 0x71c2558c848137) (w 0x89204fcecb067e 0x2860068bd9183e 0x13fc00682df1091 0x2e62af800e814b)) (q (w 0x3162c685ed01f1 0x389a06dc50f1135 0x226a075c673033a 0x214a076c51b073e) (w 0x2242079c8570a1e 0x146c3f140f9819e 0x1f0a07cc0f9019e 0x6b402741099d0e)))))) (q (q (q (q (q (w 0x29437f80f2809f 0x97c31a40f3992a 0x3cc05280f88217 0x22e406d803b014b) (w 0x3b447040a5814a 0x29464a88610e0a 0x3b628d889a81b7 0x3ce052870b01b5)) (q (w 0x13fc3c7851b10a5 0xcc545859481f3 0x18d2019c39707ae 0xce26d80330886) (w 0x325407980f90159 0x1f5a052c0a501b6 0x2940b580db9542 0x1bb447140f391b6))) (q (q (w 0x53c25f82fc81f3 0x10fc1a5821102a2 0x647a18b530376 0x163408b8acd1992) (w 0x341d8868f0cf2 0x110c0418bf6822b 0x454550857d0fae 0x29407c86cb01e6)) (q (w 0x16c45c815b11b6 0x61202dc0e11172 0x67410880f38256 0x23c0e18001032e) (w 0x5ac14580b10122 0x15f43eb85c30886 0x340ad80a51542 0x10c02d88b911b6)))) (q (q (q (w 0xd542ed4043814a 0x16c54888e080b7 0x652021c0430536 0x264c44d405b8102) (w 0x29418880e10076 0x10e02188610163 0x45601c874d1135 0x23142fe85c91bd9)) (q (w 0x295c34b81870552 0x193c32584750716 0x220c4678491092a 0x226c0748c8d11c2) (w 0x226c09383090636 0x323447080f9014a 0x218401d889b11b6 0x267c45c40f98086))) (q (q (w 0x10e07c804311b6 0x226c646807d11c1 0x10c08a80430076 0x1c1454788e08087) (w 0x842021c8610086 0x341a5407d801a 0x45600689f081f3 0xe1a093c00d0b05)) (q (w 0x345ec412b801a 0xf6006803c826b 0x119209cc00d069d 0x340dc413b801a) (w 0xbe006802e8283 0x7b20a2c00d0c19 0x341b6414f801a 0x3be00680ee82ab))))) (q (q (q (q (w 0x10a006c00d03bd 0x279c44840438162 0x302c193813a8163 0x1a2423e8b51183a) (w 0x19a4075413b89ba 0x58626e86890996 0x1b0c0b080fd1939 0x4ec4298b6703c6)) (q (w 0x108c34484dd0dfe 0x1c5209dc6ff10ae 0x214a09dc13b059e 0x15b43f1839f18fa) (w 0x1c2c432870b0dfa 0x2940218c950276 0x58604189ee8277 0x17e40d2828500b5))) (q (q (w 0x104407e82d908da 0xeac3348595120e 0x3ac0ce839707ae 0x78c36180811d4e) (w 0x1bc43448567099e 0x4ec14d84dd0dce 0x1bfc0e2405b8086 0x137434486710d32)) (q (w 0x14dc07e8b8c81d7 0xc46386551b7e 0x13c44e413b8d12 0x239446388d30276) (w 0x1f14436800301d6 0xe9a075c05b0086 0x2a3c075413b8206 0x16c1aa832a81d7)))) (q (q (q (w 0x4aa075c0eb0086 0x1bcc0e2412b890a 0x1bcc42b41639422 0x58c07541798de2) (w 0x16aa02dc04300b6 0x17f42e489bd0b12 0x58e383885681d7 0xa3c01c83af10a5)) (q (w 0x10c02d862705ae 0x16c313828f02c6 0x260c44f41638086 0x1a444e417f929e) (w 0xe40bf80390df6 0xe438380b080d3 0x2940b180690fc6 0x1bbc021805b0df6))) (q (q (w 0x2892021c05b0086 0x10c01dc8e10076 0x10635a804080b7 0x1a6301854515d5) (w 0x3b4020c04100b5 0x11c44ec80430076 0x10c45580411136 0x1066d388aa8077)) (q (w 0x22b202dc24f02a5 0xec0218175151e 0x25d446f40a59e12 0xa6c54889168163) (w 0x29445080e1143e 0xea021c03b0086 0xee5478043015a 0x3a021c1751159))))))) (q (q (q (q (q (q (w 0x1ec0c240a588b6 0xe5c62940ad8102 0x58e378889e81db 0x1f20bac6f1115d) (w 0x83402f417f8122 0x83202fc7c51482 0x26c4be89dd0956 0x60e0b3833f13aa)) (q (w 0x8520c8c9a50e69 0xa406a8c3d043a 0xec14d89850566 0x85c73f40298f8a) (w 0x180c2a086d481ab 0x9cc3ac877a8327 0x65e2b088c6832b 0xec00b804902f9))) (q (q (w 0x2364382885a82fb 0x175c2e988d711a6 0x67638288548333 0x27e69580ff013d) (w 0x22b20d3c3ad1139 0x7ec44f419d833a 0x228a0d5c0d101d2 0x22ba0d8c8c9002e)) (q (w 0x19e406241b591da 0x239400b88ac818b 0x174c2db88b2836f 0x219400b88548373) (w 0x228400b88bc837f 0x229400b88d6838b 0xec00b81aa838f 0x72e7a488ba8357)))) (q (q (q (w 0xec0d688010745 0x28f410d893a839b 0x862958020839f 0x74e14e83090565) (w 0x1d4c3a88c0102ed 0x3840ad80d903a6 0x329c022812482ef 0x674450404581c2)) (q (w 0x75e0d38890833b 0x37c2085c4510215 0x7660db819d002e 0x77e09284bd0e55) (w 0x15f406e802d1d55 0x143c52a804513ca 0x21b2016c0e902b6 0x1c3445840c5818a))) (q (q (w 0x345c0f240dd90b2 0x5c46f41ed9716 0x281404a41f39152 0x1e3c27f852302b6) (w 0x142c2b88228812b 0x12f45a08493092a 0x7d6074804706fe 0x143c53585411e71)) (q (w 0x224c074815b01b2 0x216438288b1012a 0x41a285d8812b 0x254381886c83ef) (w 0x1f1409088c710b2 0x214029859a812b 0x5dc0e9893b097a 0x14e14d80e102b6))))) (q (q (q (q (w 0x2f0407e82e713f1 0x7ee3e28052810b 0x19c02f828d03ed 0x4940818853030e) (w 0x32a412a893b097a 0x17e070815b03a6 0x15942af8077001d 0x21b402f80779716)) (q (w 0x17e04a87c503f6 0x17c0c183031925 0xdfc71584bc80bf 0x3a447880470307) (w 0x11e3e281ed03ae 0x11bc6de80fd1251 0xe2c406849300ce 0x75c17480c701d2))) (q (q (w 0x22ec26c839f0912 0x2f82023c3b1008e 0x275435681a50a6e 0x17c02383b1067e) (w 0x5947274047812a 0x239c6de89f901ca 0x2254268810101fa 0x22cc66b8b8b08de)) (q (w 0x1a3c14d83b10a6e 0x175445f8ba50332 0x5c3e280470bae 0x95444f40478076) (w 0x71c3e2807700bf 0xec02381b1002e 0x20c57087da80ef 0x6fc063880d00ce)))) (q (q (q (w 0x22f438281ab0912 0x11c0d881b700ee 0x21b2023c03b002e 0x22943e2803900a6) (w 0x223c0fa80c480a7 0x228c45287c500a6 0x1f140908047115a 0x672029c047114a)) (q (w 0x14e0238053192a 0x1de45786ed037d 0xec03b88a50241 0x1f1402388ad00a6) (w 0x3840e740479752 0x56c4584047808e 0x21640e48705024a 0x24ec0c6809f0312))) (q (q (w 0x12b445f81b101c2 0x27a029c7c50076 0x1de3e2829b0d2e 0x1c6c008846f01ad) (w 0x94421e81890382 0x3c043ea8f43034a 0x163433c8acd1992 0xec434787c5002e)) (q (w 0x21449d81870076 0x216023805301c2 0xec00b848b1081 0x1f1443281d900be) (w 0xec2568017038e 0x14c04281c70242 0x1f1401d84ad008e 0x21623180a480a7)))))) (q (q (q (q (q (w 0x1ae5e0839f00d5 0x227451982e70311 0x6dc469888700d6 0x14c463803b095a) (w 0x3b6449d4053808e 0x954447406b81c2 0x11c03b819d00d6 0x65c34088a510d6)) (q (w 0x7a03bc03b00a6 0xec34088af00d6 0xec029819700ee 0x27e40de89e280d7) (w 0x1ac45680e1020e 0x5da023c04700a6 0x17f4619802901aa 0x42a014c29b07da))) (q (q (w 0x12f43958a410c02 0x73c09283f301fe 0x32a40ad804503a6 0xec2e387c501c2) (w 0x3d642288194808b 0x174c2ea820f166a 0x1141f081f903fe 0x14e01d86270b8e)) (q (w 0x40c07f84bd1ad9 0x32a40ad81d3039e 0x52035c7c501c2 0x77a029c04700a6) (w 0x2e6407484510ae6 0x2e9444a820f0202 0x171c01485d70baa 0xa6c01d8ce90c4e)))) (q (q (q (w 0xa6c11f806a80ef 0x1c0c42d406b808e 0x11c03b886d00d6 0x71c02f406b80a6) (w 0x14c674801700d6 0x171c01440538076 0x21ac01d803910da 0x1140da405f914a)) (q (w 0x14c02388a500be 0x114073888e808b 0xa7c089404580a6 0x1142568049003e) (w 0x2c843ed40458076 0x3a1c09a85651dfe 0x1e3c06885230042 0x22bc26a8d171b2a))) (q (q (w 0x36fc66880fd039a 0x5f401d80490b96 0x227a029c047008a 0x7c2e581cd005a) (w 0x114029803b19d2 0x2292016cc95008e 0xccc65340458466 0xe541e78f03010a)) (q (w 0x3f408680ad01ea 0x7940a78b670992 0x14e1cf8d1709aa 0x290439d8183031d) (w 0x28cc47880e903a6 0x3a414d81cf047e 0x14e02981d700bf 0x14c035c1991165))))) (q (q (q (q (w 0x1240d340538d96 0x1de2c0819d1b4e 0x732029c03b00a6 0x1f1401d80530b96) (w 0x2560ec81be80a7 0xec03b84ad00a6 0xb6023802d192a 0x5c45e839f113d)) (q (w 0x1de1a487da80a7 0xe44368c9b0051 0x234c443859d0076 0x814016889d008e) (w 0x221c4698255005a 0x2f43954029805a 0xd4c09981570046 0x24ec51e88fb13c6))) (q (q (w 0x326a011c88701c2 0x8c456409f8072 0x167404f88bb073e 0x27c0e640238076) (w 0xec01188870b3a 0xb40148047113a 0xa6469805e8047 0xa444388d3009d)) (q (w 0x8e01680470046 0x8c01d8f09036d 0x1be44314029805a 0x221c01481211176) (w 0xb401188e511a6 0xa60c382f88047 0x256416182a713a5 0x227a016cb2d0cb6)))) (q (q (q (w 0x144479b403b803e 0x8e5478022808f 0x2152005c00b0191 0x1364005404f816e) (w 0x162401481d48017 0x17e18783488053 0x27e19f81ad06e1 0x88a052c755036d)) (q (w 0x2f603e80b78046 0x31646988870145 0x2944698887010d 0x22b2043c03911ba) (w 0x29604388bb073e 0xe4c26f89770289 0x326011858d07aa 0xe446e80c5032e))) (q (q (w 0x29425680871176 0x79c0d78184810f 0x1a0c0f4819b00ae 0xb4c0c583d5051a) (w 0x318444240a58046 0x11f41c9805d09aa 0x22b4062c0230316 0x14dc1d08d1c81ab)) (q (w 0x323c32a8c8901fa 0x222070c8dd0bfa 0x3961cf878f1012 0x6dc01c80e1118e) (w 0x35606a88ad002e 0x65c0648eeb0395 0x12b4110803903c2 0x8c06a808710c6)))))))) (q (q (q (q (q (q (q (w 0x1d7c059800681c3 0xa84066834704c6 0x2c9416c82db0c02 0x221c1d281ad1b1a) (w 0x8842e6810711a6 0x1e0118863095a 0x1946f484810309 0x26a443d84190fb2)) (q (w 0xb040d0859112ee 0x65c2c68cd9030e 0xf541c980e1000e 0xe446e85cd016a) (w 0x21c43184ad0442 0x9a003c02301aa 0x17f419f8f4f01fa 0x21e26f8d3e804f))) (q (q (w 0x17ec2d48dc30c61 0x1f2c09c808302f6 0x11425888af18b2 0x2ce02488a90b8e) (w 0x390c01f82d30b15 0x162404388a10166 0x17d42f986650cd2 0x31846b089890bc2)) (q (w 0x122c01c839319b6 0x1c02480c50316 0x346c01040878046 0x8c3c7805d09aa) (w 0x323c19686548167 0x2cc00340b58f8a 0x122c50b8e428167 0x371a06ac0491152)))) (q (q (q (w 0x48c0ed89a5006a 0x1c3c160802e806b 0x19c5648021001e 0x22c3e5816b006a) (w 0x61c0d080f910f6 0x163466c81170cf6 0x3cd459880b5032e 0x11406a803f02b6)) (q (w 0xe445485cd10d6 0x1c02480b3010e 0xbca010c0230726 0xbb418a833d1662) (w 0x9b44ef8bbb138a 0x21ac2458e4302ce 0x22a402286ed0092 0x8445780870072))) (q (q (w 0x8605980070092 0x21c0ac896d0405 0x2cc010819d1142 0x22ba017c0070092) (w 0x84450802f0dd6 0x1e05980070092 0x86011812f1301 0x1741d9836907a5)) (q (w 0x8c34484d70726 0x8c003801a805f 0x8201ac02f000f 0x182c47286850ad6) (w 0x15ac0aa40458fc6 0x4bc0228863014a 0x8c00380350086 0x79c4048498808b))))) (q (q (q (q (w 0x3c4c25383eb0742 0xe4c0a289770cd2 0x10c56183d50ad6 0x1c00188c7006a) (w 0x11601c8023008a 0x62c1c98c611509 0x1c024c023025e 0x41c50c87ce810f)) (q (w 0xe4c0a28f03010a 0x8c001874509c2 0x6b474987cc814b 0xe4c0a28f03010a) (w 0x22dc45885c909c2 0x8c37e8003014a 0xd402180870072 0x374a01ac045000e))) (q (q (w 0x237c58a87db0b92 0x51478186e71742 0x6b401184e10726 0x2322042c0490072) (w 0xd400180850dce 0x182003c007008a 0x31445440358046 0x229431540458072)) (q (w 0x17f466d80c50bc2 0x8c0c587c5000e 0x2160628d6080c3 0x8c022818b00c2) (w 0x1842e3808480c3 0x18601180450316 0x1f2a042c02b000d 0xb4c043c15d1afe)))) (q (q (q (w 0x7140628085037e 0x62c3e2804500c2 0x57a022c023000e 0x1f1401540618bc2) (w 0x2202015c015000e 0x6944f182d901a2 0xa340cd81e900ce 0xb4c083818b07aa)) (q (w 0xac1b240858046 0x34c6ce88d48057 0x33b406f81231c06 0x1ad40ad851501b2) (w 0x1c052c1070f8a 0xf42059c02b008a 0x17e4056841100c6 0x215c169827b0026))) (q (q (w 0x2624458866b0146 0x1ad41c98cdb19b2 0x189c0c587c5000e 0xac05980231166) (w 0xe401a4013808a 0x4e011801b0026 0x2f9c5db820119e5 0x2f340f9402b8d3a)) (q (w 0x1ecc0ac80070072 0x37f201ac013000e 0x11e4592898d0706 0x41c3e28775140e) (w 0x290401c8ad4808b 0x3c747118a7b008a 0x1c0838c8b1182 0xd6009803502b2)))))) (q (q (q (q (q (w 0x82a031c4010575 0x380c0878b751a92 0x26428a8b4313a6 0x1a743e286b5176a) (w 0x2c0a051c015000e 0x22c402e84d518ba 0x2ce1cf8023000e 0x4ea051c0150146)) (q (w 0x19343a482d90ee6 0x16bc2d585e50f3e 0x17f41a183450c56 0x229445181ad1a4e) (w 0x2ca05ac5cd0f8a 0x5405a80a302b6 0x13fc14340a3800e 0x1e3c02e84d501a2))) (q (q (w 0xe4c24580531b2a 0xa42d5405d8046 0x7742f086290c5e 0x259c0828445153e) (w 0xe4c0e387c50132 0xa62e68007035a 0x22bc01486f90389 0x56c029402980ba)) (q (w 0x56c0e240538916 0xa402988af0df2 0x5405181bf0362 0x228403085908053) (w 0x1ad41ea83930192 0x163400380150c4e 0x8c00980350052 0x1c35a86cb01ca)))) (q (q (q (w 0xd401480150c4e 0x3c403240538026 0x1f2c6f482b10902 0x25dc43d80170832) (w 0x61c08c89a90b22 0x1634029839319b2 0x1ad424583d50052 0xd400a85cd0c4e)) (q (w 0x5e0118013000e 0xa6083813713c5 0x6e417b8a371d15 0x15b403a89f70a7e) (w 0x1472029c69d020e 0x114c5b2405d8bc6 0x1143c6805d0f02 0xa4039806d00e2))) (q (q (w 0x38040f087c500a6 0x5403485cd020e 0x5c01a8013000e 0x5601a80148053) (w 0x5400380a5002d 0x3c444fe80cc808b 0xb6c16c86010c92 0x41c0d68d8d1002)) (q (w 0x1be445840538b9a 0x18c2030c8c910b2 0x17842fd81dd12a2 0x26a42c881d107f6) (w 0x22cc1c9868b128a 0x1c35a83d5117a 0x8c2c686270f8a 0x11402980610192))))) (q (q (q (q (w 0x1c00b80350d6a 0x542e686270052 0x4e011801b0026 0xa244574015805e) (w 0x5e00980070dde 0x13fc2ca85e11e19 0x19a468a83eb0582 0xe4c0aa814512ee)) (q (w 0x4c00386b507aa 0x138400a80170046 0x1ad40aa40178026 0x8c00982e5000e) (w 0xe400a885509c2 0x4a00ac013002e 0x3b3406340178092 0x6e0118393028a))) (q (q (w 0x25dc3348d3307d5 0xf541c981450886 0x8c00980070d6a 0x11c3ff83628053) (w 0x15f43ff8af8805f 0xbe6dd802f0d7e 0x61440483a10931 0x19a42da83eb1e26)) (q (w 0x51400d86d112ee 0x1c35a83d50726 0x5401c80230026 0x5600984e1002e) (w 0x5446187b3002d 0x1c01c80130006 0x13840ad8028802b 0x55200bc0390026)))) (q (q (q (w 0x4c00386b509c2 0x215a003c2e50046 0x1a44245891b0036 0xe400980070026) (w 0x1e0118015002e 0x8c1ea8d41014d 0x8b40f889d28027 0xdbc2a940158046)) (q (w 0x27436782d4802f 0x15bc5f5401b8c92 0xa62fe86550a82 0x95201ac09b04a9) (w 0x2254258403991ae 0x116003801f113e 0x13e430980bd001d 0xd401c40479992))) (q (q (w 0x1f140038045003e 0x1c0c00380ce806b 0x18a022c00710a6 0x2ed42bc857d0a76) (w 0x25d44e9821f02b6 0x7c44f86270d3a 0x1c0c44e8045000e 0x143c022c00710a6)) (q (w 0x111a024c7c5006a 0x3a1c4d28b9f1806 0x952029cbbb1432 0x1f1401a80451c06) (w 0xfc402240498092 0x12438187c5006a 0x12600f80c2808b 0x1f413c805901ed))))))) (q (q (q (q (q (q (w 0xa940a182c5000e 0xb4c1ea818b058e 0xfc2c580190046 0x1c0c582d30092) (w 0x11ec13b40198046 0x352459e8b2d005a 0x178c29d8c010efa 0x14544e9810f14da)) (q (w 0x81c34e84ad0326 0x225400f889f113a 0x1c44c80190b9a 0x22c74c81c0805b) (w 0x19f421a861b0cf6 0x2b34044811702d6 0x1f24447858d1992 0xa4029829f1126))) (q (q (w 0x56c28285131662 0x642e6889f112a 0x214c01686b51132 0x1c00f8045006a) (w 0x281a014c0230f8a 0x15e460189a51692 0x56c79a8b311776 0x226442980190052)) (q (w 0x7c3e2889f112a 0x660228035000e 0x1f14117851502e5 0xb72014c0190ada) (w 0x162c06884950716 0xfc401f82d3058a 0xb6011818b0a1e 0x1260c080570381)))) (q (q (q (w 0x14e3e282550031 0x2cc452a8bbb1169 0x2d945d281010ae6 0x14c2eb83dd0baa) (w 0xa4016886d0b9a 0x1f1401a80450032 0x7c3e280190072 0x27240534019800e)) (q (w 0x62c4ba83010046 0x261a014c0230d3a 0xc5c371402d8b16 0xb201ac16712ea) (w 0xb42016c02307aa 0x23842f68d050cd2 0x1c44d818b0052 0x8c46d80051156))) (q (q (w 0x4a40388190800b 0x327475182f10176 0x2e1c201894d14ba 0x143c2bc857d0a82) (w 0xcfc401815b12b2 0x143c46780050073 0x6ca002c0071136 0x1ba447040458632)) (q (w 0x14471804500a7 0x1646d80071136 0x70c5bd80c100b5 0x168c03d80ad1222) (w 0x7a402c8b530b1a 0xb4c72b89870336 0x23841ea818b051a 0x1f2022c0230e06))))) (q (q (q (q (w 0x17bc2f8800f047a 0xa040e08acd02d2 0x5ac132846b0e5e 0x3a1c03387d70522) (w 0x1c0c297815b024a 0x226c071800510c2 0x15b400c88db0f8a 0x238434e8045000e)) (q (w 0x218428788db0e06 0x9bc45587c5000a 0x1c44d80e302b6 0x1bdc430400f8032) (w 0x238c3e280e3000a 0x6444d88db001e 0x9452a4005800e 0x49407f81030e56))) (q (q (w 0x38c66e81671b0a 0x1c44d8861067e 0x57428780da801f 0x62c003889b05a6) (w 0xad42cb40458046 0x62c1ea866b0cda 0x4ac33740578046 0x16601183d50cfa)) (q (w 0x94412583c50001 0x4d409c8a770c42 0x13442fa85f30756 0x16433482d1120e) (w 0x3bc354818b00ae 0x22ac2b3868d11c2 0x8c003889b1ac6 0xf5c26083d080c3)))) (q (q (q (w 0x15f404083970886 0x25c0a9406396f6 0x49c19481310272 0x2409f800d0662) (w 0x159c03180610022 0x358c47088ab0d1a 0x226c287818b07aa 0x143c0a38023000e)) (q (w 0x3c0b388e301c6 0x226c3e2804510c2 0x189c00c88cf000e 0x2d4c06b4009800a) (w 0xf542cb867d0722 0x35ca007c023000e 0x2ddc048857d0496 0xdc3c5813900fa))) (q (q (w 0xa94006839709fa 0x162c163866d0286 0x1aa431383d5058a 0x22ac2b3868d11c2) (w 0x8c003889b1ac6 0xb24008808c801b 0x189c00383d50f06 0x5fc0a940118046)) (q (w 0xaf407b80c105fe 0x68409c8b7b0022 0x1aa4287800d033e 0x22ac2b3868d11c2) (w 0x8c003889b1ac6 0x7ac50b88e30126 0x3a1c3eb815b10c2 0x226c002800901c6)))))) (q (q (q (q (q (w 0x3a006c019000e 0x198c335866d0286 0x300a007c0230c4e 0x15e408f89a501b2) (w 0x226c28788cf003a 0x532008c15b000e 0x614060836714de 0xb1c591801116f6)) (q (w 0x56c1ea800f059a 0x3a1c3eb816b007e 0x143c45586ed11c6 0x8c003889b01c6) (w 0x23c079807c801f 0x15e429b81510122 0x67c0d080f916f6 0x22ac006816b001e))) (q (q (w 0x1f5c0ad8d6311c2 0x226c071850f1d0e 0x1f140028009000e 0x51a006c0230032) (w 0xad4389400f8a1e 0x52c33381150282 0x2b346b38e6314ee 0x544048808f0382)) (q (w 0x159c1a6811f01fa 0x189c48688e30d1a 0x3c430816b02b6 0x1f5c3e288cf001a) (w 0x1c44d80e31d0e 0x8c00c80050012 0x64003889b0082 0x2d9c68d80b8800b)))) (q (q (q (w 0xf5449b867d030a 0x1c6a840098046 0x46c5108cbc801b 0x221460e81850342) (w 0x4601180090cd2 0x440f185371029 0x239446381ad067e 0x1bec26e86ef025e)) (q (w 0x10c16b86891422 0x8c001800d1ac6 0x1bbc44f400d800a 0x46003885317fe) (w 0x2844415850d0051 0xa3c008812f0dde 0x2db401a40198046 0x19a45ac401d8a1a))) (q (q (w 0x78c0718009023e 0x24fc457853709ba 0x59c46b830d14e2 0xa3c0088019003a) (w 0x32f400b40198dde 0x47c09280fd00ce 0x1a2426e815b01c6 0x5e14780190022)) (q (w 0x6400b8ae910a9 0xb2008c28f0022 0x1f1400840178602 0x25d2006c00d000a) (w 0xe2008c69d002e 0x21b400388991196 0x28440978a4d01c6 0x1c44c8d630086))))) (q (q (q (q (w 0x392415540198046 0x124406882c50b46 0x4bc50888a908e2 0x1c44c83d50316) (w 0x262c43e40298046 0x19ac03f8031059a 0x6841cb867d07ae 0x14dc26781e3030a)) (q (w 0xbac53884dd0886 0xc3446f88a9127e 0x1ad42868029003a 0xa3c43681670032) (w 0x1c44c88cb07aa 0x1400687c50046 0xf241138334801b 0x168c15582a50b26))) (q (q (w 0x62c1ea82cb058a 0x178440c40198046 0x6140d083970b2a 0x1b9c26781e3113a) (w 0x1c4b6889f180a 0x4bc26e868902ce 0x143c00ec0231422 0x614334867c8053)) (q (w 0x14dc5b381e30996 0x38c08f80fd0af2 0x1a24014802302ce 0x3a00ec01d09ba) (w 0x20c1bc400f81c6 0x645508b230f92 0x1b9c4c0889d0a2a 0x223c305889f0d0a)))) (q (q (q (w 0x741aa8003000e 0x14097818b001a 0x143400840298046 0x1c52008c7f10086) (w 0xd542b680070226 0x2c8c6c08378805b 0x1b9c4c0801901a2 0xa4008802d0d0a)) (q (w 0xc003818b025e 0x740b383550c4e 0x460118005001a 0x1b9c44e8c7f005d) (w 0x39144b5833d0672 0x2254447889f020e 0x25b4136801d000e 0x358c021402982ce))) (q (q (w 0x1e403f8184805b 0x14345b6830c805f 0xc4452800e8063 0x740088029005a) (w 0x14043e28005001a 0x140018007003a 0x33c18e400f801a 0xb9437f8a11111e)) (q (w 0x8c00386f3113e 0x2152008c00710a6 0xb40c585b3010e 0x76011812f1422) (w 0x2c8c08e806706f1 0x56c00c810701c6 0x1a14379802110aa 0x62c00180071056))))))))) (q (q (q (q (q (q (q (w 0x4bc508802d0d6a 0x8c002800f0022 0x7457f8adc8033 0x1c508802d0032) (w 0x3400780110006 0x660118005025e 0x78c65e802f0141 0x15e408f853701fa)) (q (w 0x38c28780eb0212 0x21640ad8715035a 0x1a2450884dd05ca 0x4431380030ada) (w 0x3d0200ec0230d96 0xd142bc85410a76 0x17f436b815b0686 0x228a014c69d0a1a))) (q (q (w 0xb4014815b04de 0x760088003003a 0x215426e8b97055d 0x38c08f80fd020e) (w 0xa62e4886502b6 0xb943798a111055 0x4400e82370052 0x143e280190046)) (q (w 0xb1a002c00f001a 0x8c172400d8046 0x4601182cc801f 0x50a00cc0230589) (w 0x8c1ea401d8046 0xc601181a08053 0x49a01ac023007d 0x8c2c540378046)))) (q (q (q (w 0xfe011863a8073 0x7f2021c0230cf9 0x8c16e40458046 0x18e011812e80c3) (w 0xb4a032c0230315 0x8c06540698046 0x8e011804c80db 0x1364335801d0011)) (q (w 0x193c15081a28013 0x25fc028879f169a 0x1a740d6899d067e 0x3924630404d8b96) (w 0xc040094051807e 0x19468286651a3e 0x22f419f85ed1122 0x3962009c007003e))) (q (q (w 0x10a4327806d1d3e 0x26744bf8a6305b6 0xcfc00981ad0b96 0x7c45e88b30f8a) (w 0x377400380051122 0x29f400a4013800a 0x33cc46c8065085a 0x224445987c5009a)) (q (w 0x12b400988bb0d3a 0x1c00f88bd116e 0x5c35e4071800a 0x194034851b002f) (w 0xa8a039c0071122 0x1254327840707da 0x2b744e9810f16ea 0x172c34e80e30a36))))) (q (q (q (q (w 0x1a74038885700e6 0x22dc25680131176 0x14448801f117a 0x236442b4013800e) (w 0x2874042869d0b3e 0x228414181e106ee 0x22f445b80130fd6 0x1c0028891003e)) (q (w 0x163401480468027 0x22c43478f25008a 0x4e00288b70026 0x22440098da71141) (w 0x2242009c005000e 0x1bec45d8007193e 0x4c45c870910ae 0x22f2023c005116e))) (q (q (w 0x22e445b80470dde 0x2272009c0050026 0x612023c0070e02 0x1c62d880ad10a2) (w 0xf4488805b0385 0x442648d3d0046 0xc0407e806704ae 0x347c08f812506c2)) (q (w 0x155c2d880e302b2 0x2426c859d0052 0x6dc19f804700ca 0x1c1c38088e1095a) (w 0x2dc70940098026 0xe6c634807d0bde 0x16340228f250d1e 0x1940148009118e)))) (q (q (q (w 0x52004c0130e02 0x150c59685d30426 0xcfc00287c5000e 0xf664f889a8047) (w 0x2403284ad0045 0x11e26c8070808b 0x19400383b70075 0x1c637a88e280b7)) (q (w 0x4c383804500b6 0x136411d40098012 0x6b419f8a630a6e 0x11438088e0808b) (w 0x1c0446340458e0e 0x6da022c04507f2 0x14c471405b8e02 0x1c1c256804500b6))) (q (q (w 0x1340ac802a808b 0x150c59685d3169a 0x1a7419f87c5000e 0xf40098009008a) (w 0x240228707000e 0x3e0401d402b8026 0x4c0048045000e 0x1c1c01580710056)) (q (w 0x56437140098026 0x81c6d3802300ca 0x2cb434e8b4d0ba6 0x12bc19f87010506) (w 0x240098007003e 0x11600383be8057 0x11400387070079 0xf600980090056)))))) (q (q (q (q (q (w 0x11600380411135 0x5d40b186f11871 0xac01e8007008a 0x261a004c0130012) (w 0x11c0f1851b0cbe 0x214c26c80650052 0x155c3808863000e 0x1c3443181bf0d3a)) (q (w 0x4c0048701095a 0xf638688608057 0x4c38380090056 0xb6c5e782928057) (w 0x6e0d6801b0db2 0x116386870110c5 0x291c24a810f015d 0xd1428f80e30a36))) (q (q (w 0x1c2e5801b0686 0xfe406e869d09b2 0x6c38681be8037 0x240098005008a) (w 0x247a00dc02b095a 0x2401e402b8432 0x6e00987070036 0x12bc3808323009d)) (q (w 0x201a01ec007003e 0x2afc44d4045800e 0xa0c01e828f1156 0x6c02280070e0a) (w 0x9d2004c0130012 0x1d24392875700de 0xc1408189dd0ea2 0x36141b08125062a)))) (q (q (q (w 0x2cf407181591a3e 0x226446587c5013e 0x136419f80070012 0xc64058401b8026) (w 0x236c37e88dd0a36 0x2444c80130036 0x8200dc6cb000e 0x230a01ec68909b6)) (q (w 0x24009801b0016 0x6e004886d0d96 0x7cc46f86f111b5 0x2400984ad0036) (w 0x22a400383f68027 0x124a004c0090026 0x401281a5141e 0x49408182570e56))) (q (q (w 0x38c0ac8d8512fa 0x32b459e87cd0106 0x19400388910f8a 0x4e002833f0012) (w 0x74003804301ed 0x1a401c8019001a 0x1940098857006a 0x22006c0050052)) (q (w 0x22ec0068013919a 0x6941924019800a 0x192c74f891e8037 0x32242d584e90852) (w 0x762e685fd0caa 0x10fc30d80430091 0x2245668117086a 0x74458858d1992))))) (q (q (q (q (w 0x3a4c3e680e302d6 0x2431387c50b9a 0x22cc00388910d96 0x6c00c8857095a) (w 0x3600288bb001a 0x22ec00686ff1171 0x36002801910ae 0x6b4647806d0039)) (q (w 0x5628d80148033 0x3400280071122 0x372c015401b80ca 0xf9c21089a915d6) (w 0xa466480890bf6 0x1a7435a86cb0c4e 0x3400c88b10b1a 0x22cc256801b0b9a))) (q (q (w 0x1f1400480071122 0x3c508401b800a 0xc4588cf910ae 0x3434e801b1172) (w 0x2282001c0050012 0x1c0018005081a 0x1b5c1348c768007 0x171c013400d8db6)) (q (w 0x242402f87ce801f 0x47c1b080fd04e2 0x231c44980e302b2 0x3e26c833f001e) (w 0x124c1d0838b1df9 0x6e32286470b52 0x1f0c224811101f5 0x13fc28c83491cb2)))) (q (q (q (w 0x2aa00ec4e9095a 0x1254248838b18c2 0x38c00d8acb003a 0x75c26c87c510c6) (w 0x1b2c002806b000e 0x6e2ab80090bfa 0xde43ec8067017d 0x6c382806902ba)) (q (w 0x30cc00683450b62 0x136403285fd0b8e 0x24001800f03ae 0x231a006c005000e) (w 0x3400dc8590e0a 0xc0048007001e 0x1c00a8852801b 0x2b4086812c802b))) (q (q (w 0x16c40b783790152 0x1a40ae801709fe 0x8c34e8003002a 0x362568065001a) (w 0xd240b6872f0095 0x25f42e187d704ae 0x1c144308159195a 0xf0c630401591c2)) (q (w 0x2b45bd81e30992 0x14dc2d883790102 0x218403484d91606 0x23140328015193e) (w 0xf400480071136 0x189c005800d0006 0x3600186cb0012 0xc0048007001d))))))) (q (q (q (q (q (q (w 0x1ac00c801a801f 0x1c2e6800f03ae 0x1b2c00480050f8a 0x3e001800d095a) (w 0x2382009c0130019 0x2f2416c40158fc6 0x16ac2d7864d0742 0x6b426d85570037)) (q (w 0x218442c85fd0b92 0x3c00980150e0a 0xc0068009000a 0xc365800a801f) (w 0x3e00780090c4e 0x2b9426c8bf51b11 0x224c57e82e3035a 0x200400c401d895a))) (q (q (w 0x396200cc5cd035a 0x96596865b0c06 0x3d5424a88051169 0x146c02e87d3004a) (w 0x7400c88bf01c6 0x189c00287c5000e 0x342e6800f095a 0x1b2c00580090006)) (q (w 0x6600486270006 0x76429870b1135 0x9642c870b1189 0x5c46c4836b0b5d) (w 0x2f443a9877b0bfa 0x1b5c1a28343095a 0x146c467869d035a 0x2400685c90bfa)))) (q (q (q (w 0x4c00c801d001e 0x1f8200ec0070006 0xe04234802f0292 0x165412b898b0cd2) (w 0xc41cb80330086 0x155c2d881e3030a 0x7434484db0e16 0x3431385fd0b92)) (q (w 0xc004800f0d6a 0x340058024801b 0xc36580090c4e 0x81a006c0190026) (w 0x3e003888f053e 0x19400082570529 0x32b409e8083067e 0x60038da7009e))) (q (q (w 0xdc1c58b3f0021 0x228c2c681bb00c2 0xa64324864f11fa 0xa0c00081a512fe) (w 0x369c027833f0046 0x240038029001e 0x6032800d0006 0x318401f86fd1c91)) (q (w 0x138c03180210cbe 0x19400380291136 0x8432f80508023 0x4e032802900c6) (w 0x66141802d1449 0x4008800d0081 0x7600486270006 0x74009c4e30025))))) (q (q (q (q (w 0x400880190d6a 0xc0048627000e 0x340074001801a 0x13c4668000801f) (w 0x3c6d38009000e 0x69a007c00d0006 0x1c2c42940119112 0x1724008869d19f2)) (q (w 0x226c0f781ad0bfa 0x8c400c4011800e 0x1c00180010022 0x66006800f0012) (w 0x2400080410021 0x60078003001a 0xc000870b100d 0x600c8007001a))) (q (q (w 0x22e2001c03b1135 0x1bc03b400d838a 0x4944848725061e 0x3f407f81030352) (w 0x6dc0718d8502b2 0x5a007c1c7012a 0x38c28d8ac70c8e 0x3c7c0886500d2)) (q (w 0x143e28007003e 0x4603280010012 0x15c333866900b1 0x1a3426c89351636) (w 0x58454b40178aaa 0x56418c8b7b072e 0x24375801509b2 0x44718017000a)))) (q (q (q (w 0x5c37c8860802f 0x1c001801111c6 0x360008005001a 0x34455801f115d) (w 0xc6d38001000e 0x215a006c0070002 0x1b9c45d86f31f02 0x22440068001117a)) (q (w 0x4a008c007000a 0x4401e86f10226 0x243138007001a 0x6fc430400d8002) (w 0x4e00f84ae8023 0x5e45e80551171 0x12445ba84731b75 0x18042ff80e3148e))) (q (q (w 0x155c1a4801b09fe 0x6c40d68e930fb6 0x1734007800b09b2 0x3400187c5003e) (w 0x243138001002e 0x2e2568007000a 0x5437c87b30021 0x3400588e30dd6)) (q (w 0x243138001002e 0x2e2568007000a 0x1c00980410005 0x22ea001c00b0002) (w 0x2442b86e70f66 0x1400088bd0006 0xd540bc4009801a 0x400288bd0012)))))) (q (q (w 0xc407640098006 0x16c43f1818515e2 0x1c44f80050dfa 0x1c2c432855703c6) (w 0x24001868909b6 0x1bc400440058002 0x12ba002c0050006 0x1bc40028001000e)) (w 0x30012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h44 h58 h59 h64 h76 h78 h79 h91 h100 h114 h116 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596744 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4005,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1053 21),(R u37 Z1908 37),Z2813⟩,⟨⟨(R u100 Z183 100),Z4096,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1218,(R u121 Z2100 121),(R u121 (R u114 Z2981 114) 121)⟩,⟨(R u12 Z516 12),Z1500,Z2330,(R u128 Z3304 128)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1678 1) 37),(R u128 Z2473 128),Z3665⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4023,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1086 21),Z1958,Z2855⟩,⟨⟨Z370,Z4124,Z370,Z370⟩,(R u57 (R u27 Z1248 27) 57),Z2164,(R u57 Z3112 57)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u14 Z1520 14),Z2358,Z3321⟩,⟨(R u114 Z929 114),Z1765,Z2604,Z3773⟩⟩,⟨⟨⟨Z87,Z4043,Z87,Z87⟩,(R u21 Z1142 21),Z2009,Z2901⟩,⟨⟨(R u65 Z437 65),Z4149,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1328,Z2205,(R u128 Z3187 128)⟩,⟨(R (R u14 Z693 14) u142 142),Z1562,Z2390,Z3498⟩,⟨(R Z983 u91 91),(R u100 Z1846 100),(R Z2644 u116 116),Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4076,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1193,(R u100 Z2049 100),(R u121 Z2937 121)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4165,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,Z1435,(R u100 Z2263 100),(R u128 Z3245 128)⟩,⟨(R u14 Z793 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2424 79),Z3609⟩,⟨Z1020,(R u37 Z1880 37),Z2753,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4009,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1064 85),(R u37 Z1913 37),Z2824⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4100,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1222,Z2112,(R u121 Z3028 121)⟩,⟨(R u27 Z528 27),(R u14 Z1506 14),(R u14 Z2339 14),(R u128 Z3308 128)⟩,⟨Z894,(R u101 (R u65 Z1704 65) 101),Z2488,Z3689⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4028,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1107 85),(R u37 Z1969 37),Z2862⟩,⟨⟨(R Z379 u136 136),Z4129,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u121 Z1280 121),Z2168,(R u121 Z3132 121)⟩,⟨(R (R Z644 u5 5) u15 15),Z1533,Z2369,Z3328⟩,⟨Z943,(R Z1788 u36 36),(R (R Z2615 u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4047,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),Z2021,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z446 65),Z4153,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1337,Z2218,Z3209⟩,⟨(R u79 Z755 79),(R u79 Z1582 79),(R Z2405 u15 15),Z3517⟩,⟨Z992,(R u100 Z1859 100),Z2654,Z3907⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4082,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1198,(R u100 Z2055 100),(R u121 Z2942 121)⟩,⟨(R u12 Z475 12),(R (R Z1445 u76 76) u91 91),(R u37 Z2287 37),(R u128 Z3292 128)⟩,⟨Z797,(R u128 Z1641 128),(R u79 Z2428 79),Z3613⟩,⟨(R Z1037 u116 116),(R u101 Z1890 101),(R Z2776 u50 50),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4013,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),Z2838⟩,⟨⟨(R u79 Z334 79),Z4115,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1228,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3052⟩,⟨(R (R Z562 u76 76) u91 91),(R u14 Z1512 14),Z2343,(R u128 Z3312 128)⟩,⟨(R Z908 u50 50),(R u114 (R u100 Z1750 100) 114),(R (R u114 Z2588 114) u116 116),Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4032,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1111 85),(R u101 Z1985 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z404,Z4134,Z404,Z404⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2188,(R u121 Z3144 121)⟩,⟨(R (R Z669 u69 69) u78 78),Z1544,(R Z2379 u78 78),Z3378⟩,⟨(R u27 Z953 27),(R u100 Z1799 100),(R (R Z2620 u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4066,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),Z2031,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z459,Z4157,Z459,Z459⟩,(R u27 Z1352 27),Z2222,Z3227⟩,⟨(R u79 Z775 79),(R u79 Z1599 79),(R u79 Z2412 79),Z3524⟩,⟨Z1008,(R (R u100 Z1867 100) u116 116),(R u37 (R u21 Z2710 21) 37),Z3912⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4086,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1202,(R u57 Z2067 57),(R u121 Z2973 121)⟩,⟨Z495,(R u21 Z1455 21),(R u101 Z2304 101),(R u128 Z3296 128)⟩,⟨Z823,(R u128 Z1650 128),Z2439,Z3639⟩,⟨(R Z1041 u116 116),(R u101 Z1895 101),(R u114 Z2792 114),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4017,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1080 21),(R u101 Z1939 101),Z2850⟩,⟨⟨(R u79 Z344 79),Z4120,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1235,Z2148,(R Z3102 u116 116)⟩,⟨(R u12 Z576 12),(R u14 Z1516 14),(R u14 Z2347 14),(R u128 Z3316 128)⟩,⟨Z923,(R u114 Z1755 114),(R u114 Z2592 114),Z3753⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R u128 Z2887 128)⟩,⟨⟨(R u1 Z415 1),Z4138,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1316,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z687 14),(R u27 Z1554 27),Z2383,Z3488⟩,⟨Z968,Z1810,Z2640,Z3872⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4072,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1187,(R u100 Z2043 100),(R u121 Z2933 121)⟩,⟨⟨(R u14 Z465 14),Z4161,(R u14 Z465 14),(R u14 Z465 14)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u100 Z2254 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u14 (R u12 Z789 12) 14),Z1609,(R u79 Z2417 79),Z3551⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1873 37),(R u101 (R u85 Z2736 85) 101),Z3916⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4092,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1213,(R u57 Z2080 57),(R u121 (R u114 Z2977 114) 121)⟩,⟨(R (R Z508 u76 76) u78 78),(R u85 Z1487 85),(R u101 Z2316 101),(R u128 Z3300 128)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1659,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3649⟩,⟨(R u21 Z1048 21),(R u101 (R Z1904 u69 69) 101),Z2803,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4006,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1909 37),Z2814⟩,⟨⟨(R u100 Z186 100),Z4097,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1219,(R u121 Z2102 121),(R u121 Z2982 121)⟩,⟨(R u27 (R u12 Z520 12) 27),Z1501,Z2332,(R u128 Z3305 128)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1692 65) 101),(R u128 Z2475 128),Z3666⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4024,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1103 85),(R u37 Z1959 37),Z2856⟩,⟨⟨Z373,Z4126,Z373,Z373⟩,(R u57 (R u27 Z1251 27) 57),Z2165,(R u57 Z3117 57)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1522,Z2361,Z3322⟩,⟨Z930,Z1782,Z2606,Z3810⟩⟩,⟨⟨⟨Z88,Z4044,Z88,Z88⟩,(R u21 Z1143 21),Z2011,(R Z2908 u116 116)⟩,⟨⟨(R u65 Z440 65),Z4150,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1331,Z2207,(R u128 Z3198 128)⟩,⟨(R (R u14 Z694 14) u142 142),(R u27 Z1566 27),Z2394,Z3500⟩,⟨(R Z988 u91 91),(R u100 Z1848 100),(R Z2645 u116 116),Z3903⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4077,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1195,(R u100 Z2050 100),(R u121 Z2938 121)⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4166,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,Z1438,(R u100 Z2266 100),(R u128 Z3246 128)⟩,⟨(R u12 Z794 12),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2425,Z3610⟩,⟨Z1023,(R u37 Z1885 37),Z2767,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4010,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),(R u37 Z1914 37),Z2829⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4101,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1225,Z2117,(R u121 Z3036 121)⟩,⟨(R u27 Z532 27),Z1507,Z2340,(R u128 Z3309 128)⟩,⟨Z895,Z1712,(R Z2511 u50 50),Z3690⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4029,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1108 85),(R u37 Z1970 37),Z2863⟩,⟨⟨Z401,Z4130,Z401,Z401⟩,(R Z1282 u91 91),Z2169,(R u121 Z3137 121)⟩,⟨(R u79 Z656 79),Z1537,Z2372,Z3351⟩,⟨(R u27 Z944 27),(R u100 Z1796 100),(R (R Z2616 u59 59) u179 179),Z3821⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4048,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1159 85),Z2025,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z447 65),Z4154,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1338,Z2219,Z3211⟩,⟨(R u79 Z772 79),(R u79 Z1587 79),(R Z2406 u15 15),Z3519⟩,⟨Z995,(R u100 Z1862 100),Z2656,Z3908⟩⟩,⟨⟨⟨Z147,Z4083,Z147,Z147⟩,Z1199,(R u100 Z2056 100),(R u121 Z2943 121)⟩,⟨(R u14 Z477 14),Z1447,(R u37 Z2290 37),(R u128 Z3293 128)⟩,⟨(R u79 Z811 79),(R u128 Z1645 128),Z2429,Z3632⟩,⟨(R Z1038 u116 116),(R u101 Z1891 101),(R Z2778 u50 50),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R u101 Z1935 101),Z2839⟩,⟨⟨(R u79 Z335 79),Z4117,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1229,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u128 Z3085 128)⟩,⟨(R u12 Z566 12),Z1513,(R u14 Z2344 14),(R u128 Z3313 128)⟩,⟨Z920,(R u114 (R u100 Z1752 100) 114),(R (R u114 Z2589 114) u116 116),Z3703⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4033,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1112 85),(R u101 Z1986 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z405,Z4135,Z405,Z405⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨(R u14 Z674 14),(R Z1547 u78 78),(R Z2380 u78 78),Z3388⟩,⟨(R u27 Z954 27),(R u100 Z1800 100),Z2632,Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4068,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1169 85),(R Z2033 u36 36),(R u121 Z2930 121)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4158,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,(R u27 Z1358 27),Z2250,Z3231⟩,⟨(R u79 Z776 79),(R Z1601 u91 91),Z2413,Z3525⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R u100 Z1868 100) u116 116),(R u37 (R u21 Z2716 21) 37),Z3913⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4089,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1203,(R u57 Z2070 57),(R u121 (R u114 Z2974 114) 121)⟩,⟨Z505,(R u21 Z1461 21),(R u101 Z2307 101),(R u128 Z3297 128)⟩,⟨(R (R Z829 u76 76) u78 78),(R u128 Z1651 128),Z2444,Z3644⟩,⟨(R u21 Z1044 21),(R u101 Z1896 101),(R u114 Z2796 114),Z3996⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4019,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1081 21),(R u101 Z1940 101),Z2851⟩,⟨⟨(R u79 Z346 79),Z4121,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u57 (R u27 Z1239 27) 57),Z2156,Z3105⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u14 Z1517 14),(R u14 Z2348 14),Z3317⟩,⟨(R u114 Z924 114),Z1756,(R (R u114 Z2593 114) u116 116),Z3755⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4039,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1133 21),(R u101 Z1997 101),(R u128 Z2893 128)⟩,⟨⟨(R u1 Z417 1),Z4139,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1317,(R (R Z2196 u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z688 14),Z1557,Z2385,Z3491⟩,⟨Z969,Z1811,(R Z2641 u116 116),Z3898⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4073,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1189,(R u100 Z2044 100),(R u121 Z2934 121)⟩,⟨⟨(R u14 Z466 14),Z4162,(R u14 Z466 14),(R u14 Z466 14)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2255,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u14 (R u12 Z790 12) 14),Z1620,(R u79 Z2418 79),Z3602⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1875 37),(R u101 (R u85 Z2742 85) 101),Z3917⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4093,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1214,Z2086,(R u121 Z2978 121)⟩,⟨(R (R Z511 u76 76) u78 78),(R u85 Z1490 85),(R u101 Z2320 101),(R u128 Z3301 128)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3651⟩,⟨(R u21 Z1049 21),Z1905,Z2806,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4007,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1060 85),(R u37 Z1910 37),Z2815⟩,⟨⟨Z247,Z4098,Z247,Z247⟩,Z1220,(R u121 Z2106 121),(R u121 Z3026 121)⟩,⟨(R u12 Z521 12),(R u14 Z1503 14),(R u14 Z2333 14),(R u128 Z3306 128)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1698 65) 101),(R u128 Z2477 128),Z3668⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4025,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1105 85),(R u37 Z1960 37),Z2858⟩,⟨⟨(R Z374 u136 136),Z4127,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u121 Z1268 121),Z2166,(R u57 Z3118 57)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1527,Z2366,Z3325⟩,⟨Z936,Z1785,Z2610,Z3816⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4045,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1144 21),Z2019,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z441 65),Z4151,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1335,Z2213,(R u128 Z3199 128)⟩,⟨(R (R u14 Z695 14) u142 142),(R u27 Z1571 27),Z2399,Z3501⟩,⟨Z989,(R u100 Z1853 100),Z2646,Z3904⟩⟩,⟨⟨⟨Z139,Z4078,Z139,Z139⟩,Z1196,Z2052,(R u121 Z2939 121)⟩,⟨⟨(R u12 Z473 12),Z4167,(R u12 Z473 12),(R u12 Z473 12)⟩,(R (R Z1441 u76 76) u91 91),Z2276,Z3263⟩,⟨(R u12 Z795 12),(R u128 Z1636 128),(R u79 Z2426 79),Z3611⟩,⟨Z1027,(R u37 (R Z1888 u5 5) 37),Z2768,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4011,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1068 85),(R u101 Z1932 101),Z2830⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4102,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,Z1226,Z2135,(R u121 Z3037 121)⟩,⟨(R u79 Z551 79),(R u14 Z1510 14),Z2341,(R u128 Z3310 128)⟩,⟨Z897,(R (R Z1735 u36 36) u50 50),(R u121 (R u114 Z2516 114) 121),Z3691⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4030,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1109 85),(R u37 Z1972 37),Z2869⟩,⟨⟨Z402,Z4131,Z402,Z402⟩,Z1288,Z2170,(R u121 Z3138 121)⟩,⟨(R u79 Z657 79),Z1539,(R Z2377 u78 78),Z3352⟩,⟨(R u27 Z945 27),(R u100 Z1797 100),(R (R Z2618 u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4049,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),Z2026,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z449 65),Z4155,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1339,Z2220,Z3225⟩,⟨(R u79 Z773 79),(R u79 Z1589 79),(R Z2408 u15 15),Z3521⟩,⟨Z996,(R (R u100 Z1865 100) u116 116),Z2665,Z3909⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4084,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1200,Z2061,(R u121 Z2944 121)⟩,⟨(R u14 Z478 14),(R u21 Z1449 21),(R u37 Z2291 37),(R u128 Z3294 128)⟩,⟨(R u79 Z812 79),(R u128 Z1647 128),Z2435,Z3633⟩,⟨(R Z1039 u116 116),(R u101 Z1892 101),(R u114 Z2790 114),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4015,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1077 21),(R u101 Z1936 101),Z2840⟩,⟨⟨Z336,Z4118,Z336,Z336⟩,Z1230,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u128 Z3091 128)⟩,⟨(R u12 Z567 12),(R u14 Z1514 14),(R u14 Z2345 14),(R u128 Z3314 128)⟩,⟨Z921,(R u100 Z1753 100),(R (R u114 Z2590 114) u116 116),Z3750⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4035,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,(R u101 Z1987 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z406,Z4136,Z406,Z406⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3158⟩,⟨(R u14 Z683 14),(R Z1550 u78 78),(R Z2381 u78 78),Z3445⟩,⟨(R u27 Z956 27),(R u100 Z1801 100),Z2636,Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4069,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1171 85),(R Z2034 u36 36),(R u121 Z2931 121)⟩,⟨⟨(R u12 Z462 12),Z4159,(R u12 Z462 12),(R u12 Z462 12)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u100 Z2251 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z777,Z1606,Z2414,Z3545⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R u100 Z1869 100) u116 116),(R u37 (R u21 Z2719 21) 37),Z3914⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4090,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1205,(R u57 Z2074 57),(R u121 Z2975 121)⟩,⟨(R (R Z506 u76 76) u78 78),(R u21 Z1462 21),(R u101 Z2310 101),(R u128 Z3298 128)⟩,⟨Z830,(R u128 Z1652 128),Z2450,Z3645⟩,⟨(R u21 Z1045 21),(R u101 Z1898 101),(R u114 Z2797 114),Z3997⟩⟩⟩,⟨⟨⟨⟨Z35,Z4020,Z35,Z35⟩,(R u21 Z1083 21),(R u101 Z1941 101),Z2853⟩,⟨⟨(R Z349 u69 69),Z4122,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1242 57),Z2158,(R u57 Z3106 57)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1518,(R u14 Z2349 14),Z3318⟩,⟨(R u114 Z925 114),(R u114 Z1757 114),Z2594,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4040,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1140 21),(R u101 Z1998 101),(R u128 Z2899 128)⟩,⟨⟨(R Z429 u137 137),Z4140,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1322,Z2198,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z690 14),(R u27 Z1558 27),Z2387,Z3495⟩,⟨Z972,Z1817,(R Z2642 u116 116),Z3899⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4074,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1191,Z2046,(R u121 Z2935 121)⟩,⟨⟨Z469,Z4163,Z469,Z469⟩,Z1431,(R u100 Z2257 100),(R u128 Z3239 128)⟩,⟨(R u14 Z791 14),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2420,Z3606⟩,⟨Z1016,(R u37 Z1876 37),(R u101 (R u85 Z2745 85) 101),Z3981⟩⟩,⟨⟨⟨Z179,Z4094,Z179,Z179⟩,Z1215,(R u121 Z2093 121),(R u121 Z2979 121)⟩,⟨Z512,(R u85 Z1493 85),Z2325,(R u128 Z3302 128)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3661⟩,⟨(R u21 Z1050 21),(R u37 Z1906 37),Z2811,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4008,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1061 85),(R u37 Z1911 37),Z2823⟩,⟨⟨(R Z270 u5 5),Z4099,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1221,(R u121 Z2109 121),(R u121 Z3027 121)⟩,⟨(R u27 (R u12 Z522 12) 27),Z1504,Z2335,(R u128 Z3307 128)⟩,⟨Z883,(R u101 (R u65 Z1703 65) 101),Z2483,Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4027,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1106 85),(R u37 Z1961 37),Z2859⟩,⟨⟨(R Z378 u136 136),Z4128,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u121 Z1271 121),Z2167,Z3129⟩,⟨Z618,Z1530,Z2367,Z3327⟩,⟨(R u27 Z941 27),(R Z1787 u36 36),Z2613,Z3817⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4046,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1154 u151 151),Z2020,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z443 65),Z4152,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1336,Z2217,Z3204⟩,⟨(R (R u14 Z697 14) u142 142),(R Z1577 u15 15),(R Z2404 u15 15),Z3505⟩,⟨Z990,(R u100 Z1855 100),Z2652,Z3905⟩⟩,⟨⟨⟨Z141,Z4081,Z141,Z141⟩,Z1197,(R u100 Z2054 100),(R u121 Z2940 121)⟩,⟨(R u12 Z474 12),(R (R Z1444 u76 76) u91 91),(R u37 Z2278 37),(R u128 Z3291 128)⟩,⟨(R u12 Z796 12),(R u128 Z1639 128),(R u79 Z2427 79),Z3612⟩,⟨Z1029,(R u101 Z1889 101),Z2769,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4012,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1073 85),(R u101 Z1933 101),Z2837⟩,⟨⟨(R u79 Z331 79),Z4114,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1227,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨(R u79 Z556 79),Z1511,(R u14 Z2342 14),(R u128 Z3311 128)⟩,⟨(R Z906 u50 50),(R u100 Z1749 100),(R u114 Z2577 114),Z3694⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4031,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1110 85),(R Z1983 u167 167),Z2875⟩,⟨⟨Z403,Z4132,Z403,Z403⟩,Z1305,Z2181,(R u121 Z3143 121)⟩,⟨(R u79 Z660 79),Z1541,(R Z2378 u78 78),Z3372⟩,⟨Z946,(R u100 Z1798 100),(R (R Z2619 u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4065,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),Z2027,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1340,Z2221,Z3226⟩,⟨(R u79 Z774 79),(R u79 Z1595 79),Z2409,Z3522⟩,⟨Z1005,(R u100 Z1866 100),Z2700,Z3911⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4085,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1201,Z2064,(R u121 Z2945 121)⟩,⟨Z479,(R u21 Z1452 21),(R Z2299 u173 173),(R u128 Z3295 128)⟩,⟨(R u79 Z813 79),(R u128 Z1648 128),Z2437,Z3635⟩,⟨(R Z1040 u116 116),(R u101 Z1894 101),(R u114 Z2791 114),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4016,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1078 21),(R u101 Z1937 101),Z2849⟩,⟨⟨(R u79 Z343 79),Z4119,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1231,Z2147,(R u128 Z3097 128)⟩,⟨(R u12 Z570 12),Z1515,Z2346,(R u128 Z3315 128)⟩,⟨(R u114 Z922 114),(R u114 (R u100 Z1754 100) 114),(R (R u114 Z2591 114) u116 116),Z3752⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4036,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1130 21),(R u101 Z1995 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u1 Z408 1),Z4137,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3178⟩,⟨(R u14 Z684 14),Z1553,Z2382,Z3447⟩,⟨Z959,Z1808,Z2639,Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4070,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,(R u100 Z2042 100),(R u121 Z2932 121)⟩,⟨⟨(R u12 Z463 12),Z4160,(R u12 Z463 12),(R u12 Z463 12)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2252,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u14 (R u12 Z788 12) 14),Z1608,(R u79 Z2415 79),Z3546⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R u100 Z1870 100) u116 116),(R u37 (R u21 Z2720 21) 37),Z3915⟩⟩,⟨⟨⟨Z173,Z4091,Z173,Z173⟩,Z1206,(R u57 Z2076 57),(R u121 Z2976 121)⟩,⟨(R (R Z507 u76 76) u78 78),(R u85 Z1475 85),(R u101 Z2311 101),(R u128 Z3299 128)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1653,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3647⟩,⟨(R u21 Z1046 21),(R u101 Z1901 101),(R u114 Z2798 114),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4021,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1085 21),Z1957,Z2854⟩,⟨⟨Z353,Z4123,Z353,Z353⟩,(R u57 Z1245 57),Z2161,(R u57 Z3111 57)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u14 Z1519 14),Z2356,Z3319⟩,⟨(R u114 Z927 114),(R u114 Z1758 114),Z2600,Z3757⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4041,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1141 21),(R u101 Z2000 101),(R u128 Z2900 128)⟩,⟨⟨(R u65 Z434 65),Z4148,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1325,Z2200,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R u14 Z692 14) u142 142),(R u27 Z1560 27),Z2388,Z3496⟩,⟨Z981,(R u100 Z1845 100),(R Z2643 u116 116),Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4075,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1192,(R u100 Z2048 100),(R u121 Z2936 121)⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4164,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,Z1433,(R u100 Z2260 100),(R u128 Z3242 128)⟩,⟨(R u14 Z792 14),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u79 Z2421 79),Z3608⟩,⟨Z1017,(R u37 Z1879 37),(R u101 (R u85 Z2746 85) 101),Z3982⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4095,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1216,(R u121 Z2096 121),(R u121 (R u114 Z2980 114) 121)⟩,⟨(R u27 (R u12 Z515 12) 27),Z1496,Z2329,(R u128 Z3303 128)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1677 1) 37),Z2472,Z3663⟩,⟨(R u21 Z1052 21),(R u37 Z1907 37),Z2812,Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
