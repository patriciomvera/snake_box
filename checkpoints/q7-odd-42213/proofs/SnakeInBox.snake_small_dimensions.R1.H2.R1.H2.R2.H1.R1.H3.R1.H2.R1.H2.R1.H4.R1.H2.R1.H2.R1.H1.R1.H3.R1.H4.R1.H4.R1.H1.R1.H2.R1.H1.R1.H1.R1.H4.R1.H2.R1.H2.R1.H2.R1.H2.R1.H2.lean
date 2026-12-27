import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2706102 : Store4 := (node (node (node (node (node (lf 57349) (lf 8389107765) (lf 132507192058031) (lf 17047535742)) (node (lf 12013707411) (lf 1925339) (lf 141304224653533) (lf 12013707411)) (node (lf 319523) (lf 9003002018649834291348) (lf 3277139) (lf 319523)) (node (lf 7449468967) (lf 15101321431) (lf 17047027838) (lf 7449468967))) (node (node (lf 1597587) (lf 4228358177) (lf 1007699) (lf 1597587)) (node (lf 12147925125) (lf 6376005711) (lf 9445881521099733975230) (lf 12147925125)) (node (lf 125906229436549) (lf 6376104027) (lf 3277179) (lf 125906229436549)) (node (lf 132503030800529) (lf 53332488618016) (lf 14362894422) (lf 132503030800529))) (node (node (lf 9597689991) (lf 5704818693) (lf 1859795) (lf 9597689991)) (node (lf 972865490509791368) (lf 123709085573265) (lf 3293443) (lf 972865490509791368)) (node (lf 6789194545579406164104) (lf 6510321741) (lf 1597475) (lf 6789194545579406164104)) (node (lf 9002857885867424759972) (lf 1108016365720846534) (lf 123159530176596) (lf 9002857885867424759972))) (node (node (lf 9731956871) (lf 663623) (lf 8389615675) (lf 9731956871)) (node (lf 14966513807) (lf 14698602707) (lf 3227943) (lf 14966513807)) (node (lf 3288703013) (lf 1135030266232471756) (lf 16912449571) (lf 3288703013)) (node (lf 16845873339) (lf 1639370194860736556) (lf 15436873824) (lf 16845873339)))) (node (node (node (lf 548871) (lf 138551150198956) (lf 140203773452495) (lf 16913358972)) (node (lf 1220629) (lf 6241787981) (lf 9445872513900345131196) (lf 1220629)) (node (lf 1368227) (lf 47834259308566) (lf 3228003) (lf 1368227)) (node (lf 12819226791) (lf 140202699612375) (lf 117659824472116) (lf 12819226791))) (node (node (lf 2483200005) (lf 4026925088) (lf 2023669) (lf 2483200005)) (node (lf 1237015) (lf 14966989007) (lf 141304359002353) (lf 1237015)) (node (lf 1368103) (lf 14832853147) (lf 98965710602256) (lf 1368103)) (node (lf 483379) (lf 9445746397716005126304) (lf 1867971) (lf 483379))) (node (node (lf 13355835527) (lf 954875284410613892) (lf 16980549861) (lf 13355835527)) (node (lf 972878685320413320) (lf 1080987069898670284) (lf 3293453) (lf 972878685320413320)) (node (lf 828759099802173576) (lf 8389369933) (lf 14228414548) (lf 828759099802173576)) (node (lf 9002857885867424645268) (lf 1108016365720617126) (lf 15772319828) (lf 9002857885867424645268))) (node (node (lf 44533509398541) (lf 647235) (lf 17114833147) (lf 44533509398541)) (node (lf 999903581619536014) (lf 51132995510293) (lf 3244331) (lf 999903581619536014)) (node (lf 7315365933) (lf 53332690001999) (lf 12080971828) (lf 7315365933)) (node (lf 499771) (lf 139104396091597) (lf 138553498501216) (lf 499771)))) (node (node (node (lf 1106053) (lf 516143) (lf 132507192107185) (lf 139654889193596)) (node (lf 3556941829) (lf 14027432133) (lf 9445872510601273245884) (lf 3556941829)) (node (lf 29140078338053) (lf 9076798002144061571222) (lf 3309933) (lf 29140078338053)) (node (lf 16040452239) (lf 14967038159) (lf 12080472116) (lf 16040452239))) (node (node (lf 13221568645) (lf 680003) (lf 2007219) (lf 13221568645)) (node (lf 1237139) (lf 16040714439) (lf 141304291786976) (lf 1237139)) (node (lf 127004935774343) (lf 9224371956933029675162) (lf 15302000656) (lf 127004935774343)) (node (lf 12550824083) (lf 15504023779) (lf 1925187) (lf 12550824083))) (node (node (lf 1122313) (lf 5839052807) (lf 16443547829) (lf 1122313)) (node (lf 14698373275) (lf 6107603027) (lf 3227927) (lf 14698373275)) (node (lf 1417379) (lf 123709890928845) (lf 15033720928) (lf 1417379)) (node (lf 3355754518) (lf 909419) (lf 123159664394326) (lf 3355754518))) (node (node (lf 7674638256168252850312) (lf 1695949) (lf 17114816699) (lf 7674638256168252850312)) (node (lf 6509830161) (lf 50583239688212) (lf 3350935) (lf 6509830161)) (node (lf 12684992677) (lf 69825364418639) (lf 14362673238) (lf 12684992677)) (node (lf 4094074925) (lf 139104127590573) (lf 1925348) (lf 4094074925)))) (node (node (node (lf 1204359) (lf 8523341871) (lf 1085498367919390896) (lf 1204359)) (node (lf 10182981059645083369476) (lf 15906480325) (lf 69827176415294) (lf 10182981059645083369476)) (node (lf 99517145063557) (lf 123709622509781) (lf 3252619) (lf 99517145063557)) (node (lf 132503030849705) (lf 53332690051153) (lf 139650057355316) (lf 132503030849705))) (node (node (lf 1105927) (lf 1728707) (lf 2023603) (lf 1105927)) (node (lf 14429642887) (lf 6510223439) (lf 3195139) (lf 14429642887)) (node (lf 97318121824421) (lf 8389369947) (lf 1376419) (lf 97318121824421)) (node (lf 29140413874196) (lf 1062975421309026468) (lf 16913031292) (lf 29140413874196))) (node (node (lf 3020038157) (lf 127008023044231) (lf 16577781975) (lf 3020038157)) (node (lf 6241624085) (lf 102157552558725185994768402) (lf 3195173) (lf 6241624085)) (node (lf 1925295) (lf 1008927827197329612) (lf 1884323) (lf 1925295)) (node (lf 1531963) (lf 1958123) (lf 16107880534) (lf 1531963))) (node (node (lf 5570207763) (lf 1695939) (lf 68727664902204) (lf 5570207763)) (node (lf 1843361) (lf 8117540287063797563540) (lf 3260747) (lf 1843361)) (node (lf 3288719399) (lf 140202833862875) (lf 1376363) (lf 3288719399)) (node (lf 8389107757) (lf 1957999) (lf 1884267) (lf 8389107757))))) (node (node (node (node (lf 548869) (lf 139100906021045) (lf 140203907735759) (lf 1966187)) (node (lf 12013723795) (lf 1053962173398220994) (lf 141304224653501) (lf 12013723795)) (node (lf 417827) (lf 1761367) (lf 3293535) (lf 417827)) (node (lf 7449600047) (lf 140202833862863) (lf 12080144436) (lf 7449600047))) (node (node (lf 873787397950718084) (lf 4161241136) (lf 1007667) (lf 873787397950718084)) (node (lf 14295408773) (lf 7449731143) (lf 9445881521099197104318) (lf 14295408773)) (node (lf 6641602578041397330052) (lf 6376087635) (lf 3309947) (lf 6641602578041397330052)) (node (lf 1466419) (lf 9445746397716005191888) (lf 15033172035) (lf 1466419))) (node (node (lf 10134560903) (lf 125908377247941) (lf 1859763) (lf 10134560903)) (node (lf 972878685320429716) (lf 132505178595473) (lf 3326211) (lf 972878685320429716)) (node (lf 828759099802173604) (lf 8389402717) (lf 1335363) (lf 828759099802173604)) (node (lf 9002857885867424759956) (lf 1108016365720846502) (lf 15302557780) (lf 9002857885867424759956))) (node (node (lf 11745239183) (lf 663621) (lf 8523833435) (lf 11745239183)) (node (lf 999887088542466190) (lf 14430134419) (lf 3326247) (lf 999887088542466190)) (node (lf 4094042157) (lf 1826911) (lf 16912769148) (lf 4094042157)) (node (lf 12819325083) (lf 139104396091621) (lf 15033262176) (lf 12819325083)))) (node (node (node (lf 286739) (lf 1564735) (lf 140203773452463) (lf 17047576702)) (node (lf 3556941843) (lf 7315529805) (lf 9445872513900345000124) (lf 3556941843)) (node (lf 1466531) (lf 51682885550102) (lf 3309923) (lf 1466531)) (node (lf 16040452263) (lf 14967070935) (lf 123157382692916) (lf 16040452263))) (node (node (lf 9463472261) (lf 1597507) (lf 2056437) (lf 9463472261)) (node (lf 5838659603) (lf 16040730831) (lf 141304359002337) (lf 5838659603)) (node (lf 1324083581831888902) (lf 16846151899) (lf 9664225296) (lf 1324083581831888902)) (node (lf 417811) (lf 9445746397715736690848) (lf 1884227) (lf 417811))) (node (node (lf 11208417415) (lf 1026932878448541828) (lf 16980549845) (lf 11208417415)) (node (lf 1269787) (lf 1080978823360118928) (lf 3178773) (lf 1269787)) (node (lf 828759099802157192) (lf 123709890978005) (lf 14362001443) (lf 828759099802157192)) (node (lf 4228276247) (lf 9076870067985174806694) (lf 16107864148) (lf 4228276247))) (node (node (lf 114908697059465) (lf 745551) (lf 16980599003) (lf 114908697059465)) (node (lf 999903581216882830) (lf 50583239802948) (lf 3260715) (lf 999903581216882830)) (node (lf 11879686309) (lf 69825498701911) (lf 1376323) (lf 11879686309)) (node (lf 8389107771) (lf 139104396091565) (lf 139653010145376) (lf 8389107771)))) (node (node (node (lf 1204357) (lf 1040447) (lf 141303419347153) (lf 1204357)) (node (lf 5704425477) (lf 14832771277) (lf 2089087) (lf 5704425477)) (node (lf 1315075282931302404) (lf 9076770979996205891734) (lf 3211631) (lf 1315075282931302404)) (node (lf 1450033) (lf 17114587351) (lf 15772057652) (lf 1450033))) (node (node (lf 11074183301) (lf 811075) (lf 2056439) (lf 11074183301)) (node (lf 14429642899) (lf 13893165199) (lf 141304157569248) (lf 14429642899)) (node (lf 127005338427527) (lf 1810525) (lf 15436218384) (lf 127005338427527)) (node (lf 1482805) (lf 130307497435301) (lf 1966147) (lf 1482805))) (node (node (lf 11342520455) (lf 12027664488512300269574) (lf 16443416757) (lf 11342520455)) (node (lf 119859250946194) (lf 5704933395) (lf 3277079) (lf 119859250946194)) (node (lf 1925293) (lf 139103322218709) (lf 1867811) (lf 1925293)) (node (lf 4161060886) (lf 876643) (lf 15302574166) (lf 4161060886))) (node (node (lf 7674638256168252833928) (lf 1679555) (lf 16846119099) (lf 7674638256168252833928)) (node (lf 794657) (lf 121510599237829) (lf 3211591) (lf 794657)) (node (lf 15906218149) (lf 12913288357932669026382) (lf 15033761888) (lf 15906218149)) (node (lf 499765) (lf 8855504637150434525356) (lf 1966308) (lf 499765)))) (node (node (node (lf 1335431) (lf 17114325179) (lf 9445818464107209818288) (lf 1335431)) (node (lf 12147925139) (lf 13758931085) (lf 69826371108926) (lf 12147925139)) (node (lf 125906229469349) (lf 14564384981) (lf 3162491) (lf 125906229469349)) (node (lf 132503030849681) (lf 53332622934096) (lf 14227767363) (lf 132503030849681))) (node (node (lf 1543577607) (lf 1859779) (lf 2056419) (lf 1543577607)) (node (lf 14429642899) (lf 6510223437) (lf 3227907) (lf 14429642899)) (node (lf 101716168335525) (lf 53332555767885) (lf 12080021539) (lf 101716168335525)) (node (lf 32988905898004) (lf 1099004218327990436) (lf 17046683715) (lf 32988905898004))) (node (node (lf 9887797121270329483268) (lf 963883583311200390) (lf 2056315) (lf 9887797121270329483268)) (node (lf 270233571573268492) (lf 14430150867) (lf 3227941) (lf 270233571573268492)) (node (lf 1532067) (lf 1135030266232520916) (lf 1925283) (lf 1532067)) (node (lf 8254890043) (lf 1925347) (lf 138552827412566) (lf 8254890043))) (node (node (lf 3422740499) (lf 1794255) (lf 68727664771132) (lf 3422740499)) (node (lf 15100813457) (lf 9003002018649834406036) (lf 3293515) (lf 15100813457)) (node (lf 4228259887) (lf 15101321435) (lf 1925288) (lf 4228259887)) (node (lf 1024061) (lf 1648378493627121710) (lf 1925350) (lf 1024061))))) (node (node (node (node (lf 155655) (lf 139100905971885) (lf 140203907735727) (lf 1966315)) (node (lf 14161240211) (lf 1679437) (lf 139104127525053) (lf 14161240211)) (node (lf 811043) (lf 51682885648454) (lf 3318163) (lf 811043)) (node (lf 11879702695) (lf 15101321423) (lf 13087703092) (lf 11879702695))) (node (node (lf 872488965) (lf 4161241120) (lf 679987) (lf 872488965)) (node (lf 14295670933) (lf 7449862223) (lf 9445881518900173848766) (lf 14295670933)) (node (lf 8412526037914533249156) (lf 14967087323) (lf 9663963152) (lf 8412526037914533249156)) (node (lf 434227) (lf 8302034753247350751392) (lf 15033983072) (lf 434227))) (node (node (lf 11208302727) (lf 125907840311429) (lf 1728691) (lf 11208302727)) (node (lf 972878684649324680) (lf 132506252353741) (lf 3350935) (lf 972878684649324680)) (node (lf 792726454291169416) (lf 68725718556749) (lf 1597603) (lf 792726454291169416)) (node (lf 9002839869819446395028) (lf 1071983720075411622) (lf 15436775508) (lf 9002839869819446395028))) (node (node (lf 13892722831) (lf 43985163288584) (lf 8523833403) (lf 13892722831)) (node (lf 999903581619568790) (lf 14698569875) (lf 3162411) (lf 999903581619568790)) (node (lf 7315267629) (lf 53332690034775) (lf 17046683683) (lf 7315267629)) (node (lf 1548349) (lf 132507057823949) (lf 15772418144) (lf 1548349)))) (node (node (node (lf 548883) (lf 516155) (lf 131407143362735) (lf 16913399932)) (node (lf 5704425491) (lf 7315497029) (lf 9445872513899808129212) (lf 5704425491)) (node (lf 1859747) (lf 9076798002144061571270) (lf 3342691) (lf 1859747)) (node (lf 12819226767) (lf 17114587355) (lf 15302295604) (lf 12819226767))) (node (node (lf 10000343173) (lf 565315) (lf 2007267) (lf 10000343173)) (node (lf 5838659591) (lf 14027448463) (lf 141304358904033) (lf 5838659591)) (node (lf 96218610196615) (lf 14698569883) (lf 117657408552976) (lf 96218610196615)) (node (lf 12550840499) (lf 9445746396616225063072) (lf 1884355) (lf 12550840499))) (node (node (lf 13355901063) (lf 1630279) (lf 16980549813) (lf 13355901063)) (node (lf 1270064576834265106) (lf 1728595) (lf 3277077) (lf 1270064576834265106)) (node (lf 10994736881380318609442) (lf 139103322218715) (lf 14362632278) (lf 10994736881380318609442)) (node (lf 4161159206) (lf 1925227) (lf 138552693194836) (lf 4161159206))) (node (node (lf 6493974569610265067656) (lf 745539) (lf 16980598971) (lf 6493974569610265067656)) (node (lf 1318945) (lf 50583239802900) (lf 3309867) (lf 1318945)) (node (lf 12685025453) (lf 69825498701903) (lf 1597608) (lf 12685025453)) (node (lf 68723570860085) (lf 132507057627309) (lf 1884388) (lf 68723570860085)))) (node (node (node (lf 1335429) (lf 8523341871) (lf 1153054011731837136) (lf 1335429)) (node (lf 5704687637) (lf 15906513101) (lf 69827176546398) (lf 5704687637)) (node (lf 99517413531813) (lf 9076798002144061472918) (lf 3285391) (lf 99517413531813)) (node (lf 3288702993) (lf 17114587343) (lf 16107601972) (lf 3288702993))) (node (node (lf 13221666949) (lf 1614019) (lf 2023651) (lf 13221666949)) (node (lf 1237127) (lf 16040845519) (lf 3162371) (lf 1237127)) (node (lf 783718705347707014) (lf 6510321755) (lf 139647641436176) (lf 783718705347707014)) (node (lf 32988906012708) (lf 1099008066820260036) (lf 1966275) (lf 32988906012708))) (node (node (lf 11342520453) (lf 127008023109831) (lf 17114783975) (lf 11342520453)) (node (lf 4093911061) (lf 6107619411) (lf 3326231) (lf 4093911061)) (node (lf 1433763) (lf 139103322218701) (lf 1867939) (lf 1433763)) (node (lf 12416622761) (lf 1007723) (lf 15436791894) (lf 12416622761))) (node (node (lf 1204243) (lf 1794253) (lf 2072701) (lf 1204243)) (node (lf 6509830161) (lf 119311307415701) (lf 3195211) (lf 6509830161)) (node (lf 15906349229) (lf 12913288357382577635406) (lf 1867944) (lf 15906349229)) (node (lf 8389107765) (lf 9298240007368015970476) (lf 16913301628) (lf 8389107765)))) (node (node (node (lf 1597575) (lf 17114325167) (lf 1153054011731607728) (lf 1597575)) (node (lf 14295408787) (lf 15906611405) (lf 9445881521099734106334) (lf 14295408787)) (node (lf 125905424130181) (lf 15101272279) (lf 3187075) (lf 125905424130181)) (node (lf 97318390276241) (lf 53332622934048) (lf 14228676692) (lf 97318390276241))) (node (node (lf 2617434119) (lf 1613893) (lf 2056403) (lf 2617434119)) (node (lf 14563844233) (lf 6510223377) (lf 3252619) (lf 14563844233)) (node (lf 92919941079177) (lf 68725987057749) (lf 12080930868) (lf 92919941079177)) (node (lf 103915996995749) (lf 9003074083391570215076) (lf 17047249022) (lf 103915996995749))) (node (node (lf 112709673787525) (lf 1035941177349128326) (lf 8523849851) (lf 112709673787525)) (node (lf 414348759649124364) (lf 14698586323) (lf 3309861) (lf 414348759649124364)) (node (lf 1925307) (lf 1135030266232520908) (lf 1966115) (lf 1925307)) (node (lf 12819341499) (lf 2056427) (lf 139652339056726) (lf 12819341499))) (node (node (lf 10134659219) (lf 1925327) (lf 68726725247036) (lf 10134659219)) (node (lf 1335331) (lf 9002984002601856041108) (lf 3342667) (lf 1335331)) (node (lf 7449485359) (lf 123710025162959) (lf 1966248) (lf 7449485359)) (node (lf 4094074925) (lf 140203907735783) (lf 1966310) (lf 4094074925))))) (node (node (node (node (lf 286727) (lf 103916332548268) (lf 132507191861423) (lf 16912449643)) (node (lf 7748434236364146507923) (lf 5436448837) (lf 9445872513900345131228) (lf 7748434236364146507923)) (node (lf 1351843) (lf 51682885648406) (lf 3342687) (lf 1351843)) (node (lf 12819243183) (lf 17114603743) (lf 116560312827956) (lf 12819243183))) (node (node (lf 1409359877) (lf 4161142816) (lf 67076786634802) (lf 1409359877)) (node (lf 117110136283269) (lf 14027448519) (lf 9408965512754617893054) (lf 117110136283269)) (node (lf 8412526040113556504708) (lf 16846135515) (lf 11275468816) (lf 8412526040113556504708)) (node (lf 3959857203) (lf 9445746397716005191840) (lf 1867843) (lf 3959857203))) (node (node (lf 13355786375) (lf 125908377182341) (lf 9224480056518695862450) (lf 13355786375)) (node (lf 972878685320429704) (lf 132506252353681) (lf 3178765) (lf 972878685320429704)) (node (lf 828755251310133384) (lf 8389369941) (lf 14227767331) (lf 828755251310133384)) (node (lf 9002857884217955877012) (lf 1108012517094375590) (lf 14227955796) (lf 9002857884217955877012))) (node (node (lf 927837190414786694) (lf 630851) (lf 114248139091603012690067514) (lf 927837190414786694)) (node (lf 999903581619568782) (lf 1744981) (lf 3195179) (lf 999903581619568782)) (node (lf 7315234853) (lf 69825498701915) (lf 17046986878) (lf 7315234853)) (node (lf 4094124085) (lf 132507057823917) (lf 16107962464) (lf 4094124085)))) (node (node (node (lf 9518817198302440767492) (lf 8523341883) (lf 9372026984762365821102) (lf 17047617662)) (node (lf 46732801122323) (lf 7315628109) (lf 9335178535360133824700) (lf 46732801122323)) (node (lf 1351717) (lf 8191327264458147414166) (lf 3178861) (lf 1351717)) (node (lf 16040583343) (lf 140202699579599) (lf 15436513332) (lf 16040583343))) (node (node (lf 11074084997) (lf 581699) (lf 2007251) (lf 11074084997)) (node (lf 1252047976952643590) (lf 14966972615) (lf 141304224686305) (lf 1252047976952643590)) (node (lf 127005338443943) (lf 16846119067) (lf 123154966773776) (lf 127005338443943)) (node (lf 12148170899) (lf 1594332548849745954) (lf 876611) (lf 12148170899))) (node (node (lf 13356032135) (lf 5839118407) (lf 16443547861) (lf 13356032135)) (node (lf 14698111123) (lf 5839167571) (lf 3211543) (lf 14698111123)) (node (lf 1433773) (lf 139103053766869) (lf 15033172003) (lf 1433773)) (node (lf 4161159190) (lf 893035) (lf 139652204838996) (lf 4161159190))) (node (node (lf 7674638256168252850316) (lf 12175328519692063703106) (lf 17114816731) (lf 7674638256168252850316)) (node (lf 270353) (lf 46734747664404) (lf 3326251) (lf 270353)) (node (lf 15906250925) (lf 69825364451415) (lf 14228455508) (lf 15906250925)) (node (lf 8389107771) (lf 139104127590605) (lf 1867883) (lf 8389107771)))) (node (node (node (lf 1597573) (lf 8523341883) (lf 1153054011731837104) (lf 1597573)) (node (lf 46732801122309) (lf 14832738501) (lf 69827176546366) (lf 46732801122309)) (node (lf 125905692598437) (lf 9076798001593970114710) (lf 3342703) (lf 125905692598437)) (node (lf 97318524493969) (lf 1843297) (lf 138550545711156) (lf 97318524493969))) (node (node (lf 13221798021) (lf 1630403) (lf 2023635) (lf 13221798021)) (node (lf 1761431) (lf 1712209) (lf 3187075) (lf 1761431)) (node (lf 1035923583015338118) (lf 68725718605909) (lf 1376291) (lf 1035923583015338118)) (node (lf 32988906012692) (lf 1099008066820260004) (lf 16912449603) (lf 32988906012692))) (node (node (lf 11342585993) (lf 127007486173319) (lf 17114783959) (lf 11342585993)) (node (lf 6241394709) (lf 5839151123) (lf 3277083) (lf 6241394709)) (node (lf 1532079) (lf 139103053717709) (lf 1884195) (lf 1532079)) (node (lf 12416614568) (lf 1941739) (lf 15772336214) (lf 12416614568))) (node (node (lf 1543675923) (lf 1925325) (lf 68727664902236) (lf 1543675923)) (node (lf 1319057) (lf 9003002018649834406084) (lf 3244363) (lf 1319057)) (node (lf 1433647) (lf 123710025195735) (lf 1884328) (lf 1433647)) (node (lf 499757) (lf 9298226494919463764140) (lf 17047519358) (lf 499757)))) (node (node (node (lf 1335443) (lf 139650796044462) (lf 1153054011597390000) (lf 1335443)) (node (lf 117110136283283) (lf 1695823) (lf 9445881521099734106302) (lf 117110136283283)) (node (lf 125906229502117) (lf 15101272277) (lf 3219847) (lf 125906229502117)) (node (lf 132503030833321) (lf 53332622835744) (lf 14362001475) (lf 132503030833321))) (node (node (lf 4765048839) (lf 5704884293) (lf 2056371) (lf 4765048839)) (node (lf 828750302433935496) (lf 132506252353743) (lf 3260675) (lf 828750302433935496)) (node (lf 101716705222823) (lf 6510321749) (lf 548899) (lf 101716705222823)) (node (lf 6936804533563976614036) (lf 1099008066820014244) (lf 117661971955796) (lf 6936804533563976614036))) (node (node (lf 112161729912964) (lf 581701) (lf 8389615707) (lf 112161729912964)) (node (lf 414364153214615564) (lf 14295916691) (lf 3211559) (lf 414364153214615564)) (node (lf 1053944579064430754) (lf 1135028616763703500) (lf 1966243) (lf 1053944579064430754)) (node (lf 12685107355) (lf 1941613) (lf 15302656096) (lf 12685107355))) (node (node (lf 10403094675) (lf 1794243) (lf 141304224719037) (lf 10403094675)) (node (lf 303139) (lf 9003002017000365523092) (lf 3227987) (lf 303139)) (node (lf 4228243495) (lf 140202833862871) (lf 16912810108) (lf 4228243495)) (node (lf 68723570810925) (lf 132507192058063) (lf 16913318012) (lf 68723570810925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x722233c3d508cd 0x12620dfc1bf0862 0x108417541c988ba 0x108424c443188ee) (w 0x1244215848c8c27 0xee421683be8857 0x10dc21e849c8773 0xf8c01a824a877f)) (q (w 0x11ac24382f705f6 0x73a246c2dd0896 0x109418344918846 0xc0421782f88c2b) (w 0xc060d281ce85f3 0x185e2258469090d 0xc4230cc2cf05d9 0x187605b861b88ae))) (q (q (w 0x8a30fc45d08f5 0xc52310c0b1016a 0x1632187c30f086e 0xc562ca859707c6) (w 0x31a311c433090d 0x29417d462581f2 0x15d41f186168c4f 0x15bc2be85810afe)) (q (w 0x18ae28f84f48c53 0x18b62b7831f0ae5 0x302317c4690915 0x8740af463181f2) (w 0x18d622e84948c67 0xc4231bc1a50371 0x117424b46398702 0x18f623484888c77)))) (q (q (q (w 0x57a313c4530c4d 0x18fe08a811b0be2 0x84c24c4641820e 0x1916096815e8c87) (w 0x89a323c4ab0c5d 0xf8c21546498416 0x193619f80dc8c97 0x193e2cc80a50b9d)) (q (w 0x9bc276850509f5 0x13142774651829a 0xb6c17d44ef829a 0x195630983048ca7) (w 0x187232bc2cf05dd 0x1464268461d8726 0x135626284d489a3 0x51a32cc213044d))) (q (q (w 0x3a232dc1070212 0xe04187465d870e 0x198623184988cbf 0xeaa276c4ed0299) (w 0x1882331c0f9070e 0x188605b854d0b42 0x8a2332c20108f5 0x91c17e466781da)) (q (w 0x19ae10981cc8cd3 0x534263851d09c9 0x11cc22344c780b6 0x139610081b488e7) (w 0x144a336c425036d 0xfec315c26f0c56 0x19c621186428cdf 0x11a424e46738cd6))))) (q (q (q (q (w 0x80c102815e8ceb 0x19e60d281b48cef 0xeda33dc36b0609 0x6940e6467d87de) (w 0x38c0f1821e8cff 0x131426141e381d2 0xbac11e83b48987 0x1a0622e8476898b)) (q (w 0xbb2341c2130cfd 0xc12342c33f012a 0xfb41414687859e 0x8dc20e8417054e) (w 0x10740b7841487db 0xfde20a83f70d13 0xe82345c47102bd 0x12ec007468d856e))) (q (q (w 0x109417644bb897a 0xb8423944bd8372 0xa3614684768d1f 0xe82348c12f02bd) (w 0x108c0db4693857a 0x111a332c66503ea 0x53234ac4710362 0x108423b44e989d2)) (q (w 0x13dc137469785da 0x1a66210847a89ef 0xfc41db469b85d6 0x1a7e21184988d3b) (w 0x3a350c33b05d5 0xe7225ac4b7096a 0xf7434544b7867e 0x1a8e1b1839c8d17)))) (q (q (q (w 0x127a352c23d05d5 0xccc17d46a788d2 0x1fc06946a98112 0x1ab612383ba8d57) (w 0x1abe0db842308f5 0x1ac62b8836b0b01 0x1c2359c21b094d 0x2540db46b580ae)) (q (w 0x11c435946b78402 0x1ae605483088d67 0xbf235ac1a10d69 0xd1c30c46bb85b6) (w 0x105a35fc0950d7b 0x702360c41d052a 0x5bc244843f02d6 0x1b0e1a382ec82df))) (q (q (w 0x11ea362c37d0619 0xe8a363c45d068e 0xac4207435f86be 0x1b261d883c2881f) (w 0xeaa365c3810755 0x1b1a1bec2bf06fa 0xb406146cd8402 0xf8c244402d818e)) (q (w 0x1b4605282fc8d9f 0x1b4e21684430381 0x10b621684430389 0x110e22982db0da1) (w 0xf0a261c4c3001d 0x55c10446d588aa 0x186e1bf861a8daf 0x187a36cc1fb0d8d)))))) (q (q (q (q (q (w 0x116c24746db83f6 0x1b7e1a982fa8dbb 0x1a2a370c3b10781 0x1b8e25284a1080a) (w 0x11541fe86b30c66 0x121c21d83bc8c67 0x57c10d84a08dcb 0x10cc25246e78d16)) (q (w 0x8dc12e44a38946 0x96e11b825a84bb 0x92a124c2350491 0x42409a424b846a) (w 0x4de0848136826b 0xfd21f9c3d707e5 0x41c09143f587ae 0x49608381248247))) (q (q (w 0x110a093c107024d 0xf6420744438636 0xf861e783e0881f 0xb62095c1010255) (w 0x8bc12942d98462 0xfee1e883fa84a7 0x44a1d7c3d3075d 0x112433e411381fe)) (q (w 0x19f6224869c894b 0x1b4234ec44f0d59 0x112437246ad88a6 0x5be102816e8da3) (w 0x12320a9c15307d9 0x130400743ed84fe 0x12e625c800e891b 0x532007c4bf001d)))) (q (q (q (w 0x13ac0a644bf89ce 0x130627a826e829b 0x9ba273c4f904dd 0x13f413744eb89f6) (w 0x13d627f82d884df 0xeba16cc50105b1 0x14341d744f98a12 0xebe28583ae89f7)) (q (w 0x119a27ec52108cd 0x146c23344ff8a46 0x147c26c44678a3a 0x12e628f84b889b3) (w 0x130225fc51f097d 0x146426d44c18a3e 0x138628c84e089b7 0x13e227ac51909e9))) (q (q (w 0x145400744f98a32 0x53628a814c801f 0x1322273c51509cd 0x141428144c98a0a) (w 0x1236282848c8a03 0x138a275c50509d5 0x9e401144e389e2 0x8e611c802284f3)) (q (w 0x8a11ac2350045 0x8ac01144f18a82 0x8de11b80228457 0x8a11dc23b0045) (w 0x9fc011427384e6 0x140e2b6802284ff 0x8a282c5a90045 0x16e401145098b3a))))) (q (q (q (q (w 0x14362de80228a17 0x8a28ac5b50045 0x16b401145198b42 0x14762d280228a37) (w 0xa0a011c5850045 0x151414140218042 0x5e00b82828a3f 0x147a00ec01d0505)) (q (w 0x3f427842838ab6 0x8ae2a1822a89e3 0x13ea11dc10d0475 0x4141d744fb820a) (w 0x13e608284f8875f 0x1412281c5390a05 0x152428445058aaa 0x142e2b1850a8a13))) (q (q (w 0x1452286c5670a19 0x153428c45158abe 0x146e2ac851a8a33 0x8a28ec5510a39) (w 0x11340b740238a7a 0xfb613a83ec82df 0x110423e83df0779 0x113c17c82fd0666)) (q (w 0x14860f982288a3f 0x107c236819f040d 0x11241f1842b090e 0x6b41f382088a47) (w 0x10b40df81c5076e 0x10522a0c11b08a2 0x722a2c3e5058a 0x122a2adc3790706)))) (q (q (q (w 0x6da2b6c3f302ea 0x6bc0e24585834a 0x254177459d8236 0x27405185028b43) (w 0x16a608c81c48b4b 0x8d22b6c56d090d 0x16b617c862705be 0x19822dac4690941)) (q (w 0xcfc1d045b986ce 0x19860d581ce8b7b 0xe72372c08905dd 0x115c2da46e986ce) (w 0x1bb6236848a8dd7 0x122a19ac3350dd1 0x108c0e646e9853a 0x5c00e850c8ddf))) (q (q (w 0xccc17646f18c16 0xf5423c86068de7 0xf5423b46f5879e 0x6a60d484268def) (w 0x11ea1c8c391061d 0x125a0f7c1ef08c2 0xbaa37cc17b02fa 0x1be237dc231045a)) (q (w 0x1bbe0bd81790dde 0x1baa37ec4a90ce9 0xf3c37b46ff8952 0x1bde0b1847c879f) (w 0x1262380c3fd0839 0x892381c20f08ca 0xdc11a4705841e 0x8400e85048e0f))))))) (q (q (q (q (q (q (w 0x59437b4709802e 0x129c1fe84b28def 0xff425344b38942 0x1c1e08387068e17) (w 0x125a386c45b094d 0x100c33a446588ca 0x8141f5863c8e1f 0x12a43174711889a)) (q (w 0xa2c218462f889a 0x14441f04287850e 0x145c1fd451189d6 0x1c160f587048e27) (w 0x8400b801d0a31 0x10ec25347158bae 0x19c633881ce8e2f 0xbec17e82970495))) (q (q (w 0x4e009809f0e33 0x1b9a38dc46d0911 0x1c443758675031e 0x19dc1f584888dd7) (w 0x74383448982be 0x1c761a1839c8e23 0x1c7e24e843b0781 0x1c861b6836709d5)) (q (w 0x1c8e1b6836709ed 0x1bc630580210de1 0x702392c3930b75 0x1452393c10b020e) (w 0x1ca63028021003a 0x4d2338c2130ce1 0x1cae1e383c10316 0xfda396c2e30471)))) (q (q (q (w 0xd5c30b43f78806 0x87424f472f87d2 0x1bec2cd4731880a 0x51609b81448e67) (w 0x11e239ac3890619 0xac412e473783ea 0xd8413a835a8e73 0xd6e28783e084eb)) (q (w 0x1bc038802b00bd 0x17e07984b68057 0x19a037c2130449 0x19e07280e3031a) (w 0xc12038c4af090d 0xd4c17c418d86c6 0xf861f1848686c3 0x143e18e80b70c71))) (q (q (w 0xeda39dc42d0775 0xeda08fc3e7023e 0xd941ce473d8762 0x7e437b82288e7f) (w 0x40408181cc8def 0x1d0e1a382ea8e83 0x111a3a2c22d0462 0x84c2dd47478762)) (q (w 0x1d2e19e86fa8e93 0x8aa3a6c2b704c9 0x694213474f80fe 0x1d4e11982310ea3) (w 0xe723aac0f9074d 0xdac02f475781e6 0x1d6e20284a28eb3 0x16ea3a7c0a30e9d))))) (q (q (q (q (w 0x19ec2cf475d8cf6 0x8bc3a782fb0636 0x8c4177475f8462 0x166c2c18095045a) (w 0x1d8e225844d0ec3 0x189a3b2c0950cad 0x1d142cd4767863e 0x1dae10085848ed3)) (q (w 0x11342cd86850b05 0x1db62db82310896 0x166c3b7c33f0e65 0x1dce0f981b68ee3) (w 0x53427e4775834a 0x84c10681610eef 0x8940da82290422 0x16bc29f81f301e6))) (q (q (w 0x8923bcc1a504da 0x121c0f284a90e92 0xf8c2d34749891e 0x3cc3a4c7490ef7) (w 0xca4197876d0b66 0x1dec243476d8b6e 0x16cc194832f095e 0x1db62db876d0b46)) (q (w 0xca4196874f05f5 0x16dc3b1876c8653 0x113c35b859a8ec7 0x16ca35bc1a50b4e) (w 0x1adc3b1476d895a 0x160c22987688d6f 0xca235bc7630d6e 0x1adc3b18769063e)))) (q (q (q (w 0x1a603484c68653 0x1bdc11282290422 0x7ec1d080df03de 0xca42d180f30686) (w 0xc2d7853f0ec6 0x8a2194c0cb04ce 0xe8406f86f700d2 0x14fc1a180f303f6)) (q (w 0x1a613380030b5e 0x16cc2d584550e15 0x32c03440df8b76 0x16ca034c20d0422) (w 0x1ade25184c78952 0x1ae6118822f0d71 0x26402c81f701b5 0x119c27e84cb029a))) (q (q (w 0xc240e584270ef2 0x16bc29f8231045e 0x9b4119800d0006 0x83410982110196) (w 0x112c3a485b280b3 0x166034805881b7 0x16c4010835701b5 0xd5c263848a81b7)) (q (w 0x8ac069801703be 0x3dc074806501b6 0x82c2d880590a56 0x1ae410985bb08d2) (w 0x166c03485b70896 0x8c4117818d01e6 0x1a6173876e80b3 0x6bc069405980b2)))))) (q (q (q (q (q (w 0x15ac0ea81c3035a 0x8940f281f30b06 0x6fa06dc44b0e9e 0x1272074c1d50236) (w 0x1dc20c6c45507fa 0xca4079805901b6 0x131e079822488cf 0x7ec11244cb83ea)) (q (w 0x119c2db80f309fb 0x16ca02cc32900b2 0x5e43bb44678c5e 0x69433f81e7084e) (w 0x1ccc19984670b06 0x14fc118849301b6 0x79413682330b5e 0x16dc113822502c6))) (q (q (w 0x2bc26884e881b7 0x16bc29f830103ce 0x1d7a0bcc00d0012 0xccc19f859b05b6) (w 0x15ac0ea81c283cf 0x68c0f387330e9e 0x53426980af039e 0x3400485af0a7e)) (q (w 0x160c22681e50b3e 0x89c0b186ef02f2 0x6a2004c5b7044a 0x5e6119823103b6) (w 0x8940bc81fb0011 0xb6c18d861c8013 0x36c3a5859b0353 0x262cf80090b76)))) (q (q (q (w 0x1d2c2db86ff0b65 0x16ec39281a90b36 0x3cc004820b0426 0x168c02c859f0b46) (w 0x10a428740098652 0xb6c3a7805985f6 0x1443a640db863a 0x2dc1c080c1074a)) (q (w 0xc74116822f01f2 0x166c11682310dca 0x8bc18440db81b6 0x14413241db8462) (w 0x8bc32b80890182 0xc40604051845a 0x1442cd874f05f2 0x15aa028c3a5056e))) (q (q (w 0x16842c141e780aa 0x8b4118856b03aa 0x2242cd81e7017e 0x14418f859b0cae) (w 0x8c4117830506c6 0x3e40ed80a9045a 0x14600480db0b3e 0xdcc213850109fd)) (q (w 0x894109820d0396 0x1ccc3a280d901ae 0x8b411882690cae 0x3662cd826d0466) (w 0x8c411781cb860a 0x113c2d341e7872e 0x2140f3831f05f6 0x76c028822b00fe))))) (q (q (q (q (w 0x14600480db0b3e 0x1fe199831f0e65 0x21620183830945 0x36e01080170455) (w 0x16c414981e7857e 0x9b6256866284d3 0xccc1a986db0b6d 0x1fc134826d0b76)) (q (w 0x26194800900a2 0x69403fc0950ee5 0x166c19986fa84d3 0x262d980510012) (w 0xc4a028c4510b39 0xc242cf432988b2 0x8c411780a9016e 0x79e16281e686e7))) (q (q (w 0x119e20183950945 0x1cc2268c44b0dbd 0xabc18944ff88d2 0x15c05f45018622) (w 0xa5c17e45a181ee 0x1a4c29546df85f6 0x1ce0d080728a57 0x190a0f3c5b103cd)) (q (w 0x1bee2dd869388ba 0xc4237fc35105f1 0x1c92385c30d009a 0xeda398c3630d26) (w 0xdac349474587c6 0x43c044851e8e93 0x1b2228fc1b5036e 0x169c22a83fd0262)))) (q (q (q (w 0x1d742d9856b0b56 0x16da364c231045e 0xcbc06947318e62 0xaf402d432f88da) (w 0x189c19983a101ba 0x13240f985830132 0x58c0a684ed099a 0x89c11286ef02f2)) (q (w 0x3400185af0a7e 0xb6c10980cb04ce 0x167c034859b0636 0x1b94060400381e6) (w 0xa006c22d0462 0x6a42dd40038606 0x167a001c7710006 0xe00480030d92))) (q (q (w 0x1d9a02dc7250b3d 0x5d40698207065a 0xcbc245848703be 0x16ca034c44b06a6) (w 0x2400c8069095e 0xf8200cc0030b46 0x72c0ed40698892 0xc00c8231045e)) (q (w 0x10cc21e870a8033 0xc3c12c85aa8133 0x1dd2065c0b9063a 0xe0406540dd8112) (w 0x168c00480190b3e 0xc7c3b440198006 0x2943b585828197 0x76c2cf41638b36)))))))) (q (q (q (q (q (q (q (w 0x58a0bcc0a90172 0x36060800d0112 0x5e400680530ad5 0x168c06580f9001b) (w 0x2400c85b70006 0x1a1c06c81da8007 0xc742cf8397045e 0x16da004c31f0b36)) (q (w 0xd8c25784ad0df6 0x79a00cc3a5075a 0xb1415f80cb803a 0xf8c24383ad08d6) (w 0x32a06cc5b1095e 0xe9c16282bf06f6 0x16b20b1c5b1075a 0x4843838249013e))) (q (q (w 0x104c1db83b5001a 0x58c2a18019058a 0x3e422880d90b6e 0xec42d540198012) (w 0xb8c04340198032 0x27e059809b035e 0x169a06cc6770c5d 0x7406d40198032)) (q (w 0x58e077822881b7 0x32a0bcc3e30e35 0x1cca065c2bf0b62 0x32a0e5c3330696) (w 0x1b6c2dd40cb8526 0xccc25784ad0b6e 0xd4c398859e83cf 0x8c41178733060a)))) (q (q (q (w 0x79c1d583630666 0x2407c81cb0196 0x16c406d40198032 0x72e0c3841a81b7) (w 0x16ca0f3c3b10775 0x112436740198032 0xcb600c876084cf 0x167a197c2130445)) (q (w 0xf861b183050702 0x104e1bc846f0661 0x132615482ab0945 0xf86118822f07c1) (w 0x104156806b00cd 0xe941b980e30182 0x6dc04480f907c2 0x694004800303e6))) (q (q (w 0x16ca020c0190b06 0x1db41d540678196 0x16ec1c180f900ce 0xd442db80db08ba) (w 0x1d4c02083530696 0x642c18009065a 0x69410981ce8013 0x1060ba83f48033)) (q (w 0x13fa033c2e10e15 0x12a4375406b8952 0x36e08783b88197 0x1d4a071c407082d) (w 0x242d182ad8ef2 0xedc08d858308ea 0xf8c2b585ab0762 0xcb622585b30b4e))))) (q (q (q (q (w 0x8aa1b9c20b098d 0x132a1f0c0b90166 0x6a42cf43f58416 0x100c20e44cb860a) (w 0x8c411784ca899b 0xf8405186688997 0xc6c16d84570622 0xfd42d143e1889e)) (q (w 0xff42d543f58012 0x14aa27fc363094e 0x394295c0ed01ee 0x167c0ed80a907ea) (w 0xc265836307c2 0x16ec19980090b46 0xcb42db875308ba 0x3411541db8b4e))) (q (q (w 0xc04f831b048e 0x2dc060400d8886 0x27c018824a813f 0xb6c22186df001a) (w 0x167c076831b001b 0x8c41178305073a 0x114c05280090b46 0x294229800c813f)) (q (w 0x3600485a30a56 0x11ec1b9845b01bd 0x242d1867b03f6 0x37e2cf8231045e) (w 0x3604f8363001a 0xd8c006831b01bd 0xccc0ed8583013e 0x8aa006c32d0b6e)))) (q (q (q (w 0x166a04fc05300aa 0x8c4199800d05d6 0x167404f400d845a 0x75408d84510296) (w 0x51c322822a81bf 0x5b404f869d035a 0x37c2ce842d038a 0x114c2d3811b01d2)) (q (w 0x7543a5859b014a 0x242d185b10a86 0xbaa04fc56b0b6e 0xc1402d40df867a) (w 0x19fc10584ff094e 0x11541fe83c30252 0x116c22e83b10b76 0x1d4c2d985ab0b4e))) (q (q (w 0x27c2c18231045e 0x11d4156405b8b6e 0x27e00485a300b6 0x1adc0c880d90b65) (w 0xc2d8854301d6 0x169a001c05b001a 0x19dc0af848f07e2 0xd8c001821d0436)) (q (w 0x16c42a1822f060a 0x160c226800d0462 0x1ae402d8469013e 0x168c118822f0eba) (w 0xc6c32940038012 0x11343b880d9814a 0x242d1809f0b06 0xc2cf805b001a)))))) (q (q (q (q (q (w 0x2617083108007 0x88a006c1f308f9 0x1924253405b83e6 0x3ae07a8228813f) (w 0x121a0c8c4af0c95 0x112423483e30952 0xd4c22582f683b7 0xd4c25586168457)) (q (w 0xcb622881c4855b 0x114408d809b0389 0xf861c1870e86e7 0x12b413882bf07ed) (w 0xc4412c872c87eb 0x7021fbc459061e 0x522265c11b035a 0xc2227fc12f0332))) (q (q (w 0x11541e0452b859e 0xf1422c825a8a7f 0xc8413745438786 0x864328459d851e) (w 0xdc0914217842e 0x23c04b84c28247 0x16b619e869a8b3f 0x121c0ba81dd02bd)) (q (w 0x5c39441758916 0x130c2ce45af8c0a 0x11ec0db84790052 0xb8439a459d836a) (w 0x136c08942e188ae 0x59c23e44db89d2 0xc222d9c1ff036a 0x16ee05681d1007e)))) (q (q (q (w 0x29e22980a70b51 0x19aa2d4c0f30e39 0x71230bc1030202 0x11543534627888a) (w 0x82c3a0464587fa 0x185c2b285570c8a 0x185c2b246498aba 0x64c07682268ca7)) (q (w 0x194c254855c8cd3 0xa64124455d8c92 0xaf41a183a08c93 0x1a1e2d085250ca7) (w 0x2942a3833d0c31 0x3d434346198112 0x2a40ea85a10a4a 0x4042ae856103a2))) (q (q (w 0x7542d045258206 0x186429285368d0f 0x151a292c55d0ac2 0x158404480a50d7a) (w 0x14c27846198aba 0x13c60ea80bf00aa 0x13c40d783730aa5 0x2a407c853703aa)) (q (w 0x153c081810103a2 0x1592278c6190a4a 0x15841b1837f0d26 0x1496278854b0aba) (w 0xe741d082a106e9 0x109c23d82d10442 0x141c19e84b308b6 0x6a41c984d50a8e))))) (q (q (q (q (w 0x1d042b2820b015e 0x4042a7861703a2 0x41400580070206 0x155c22c855d0ac2) (w 0x14da003c4f10a96 0x2dc1fb802d03aa 0xc742ab80fd01f2 0x1c29284f10a96)) (q (w 0xf0c158825a800f 0x3f60f981b48017 0x6d400381f30a75 0x40c003853b01fe) (w 0x3fe15483ac800f 0xe7a080c463084d 0xdc1244103856e 0xfa4162841e820b))) (q (q (w 0xdd604a86368443 0x13e21d7c233075d 0x8cc27d44d58466 0x13c625486448467) (w 0x5e206cc45301b1 0x114426541798892 0xdce0ea83728997 0x4a1f6c34f07d9)) (q (w 0x9f41fa401388a6 0x1226226848887eb 0xf22259c4550965 0xdca1e2c3c5086a) (w 0xb7c0094373835e 0xa1e1a282868027 0x1c42065c4570195 0x12ac33a43c98042)))) (q (q (q (w 0x13ee14b810489f3 0x10aa283c5f10e11 0x1432102c3eb040a 0x7421f5c0b90166) (w 0xbaa0d5c0ab0356 0xe82146c345051a 0xd161a182bd01e2 0xe9a215c40b094d)) (q (w 0xc8c16c40ff81fe 0x73401e80ae85b3 0x11c1874323839e 0x2ec1fb40438086) (w 0x124624884968a4b 0x1c1b783710ca1 0xe7c144839c8a6f 0x12d600384b48513))) (q (q (w 0x12e2007c007001d 0x1c26144b9800e 0x12ee00384ba8987 0x13b2246c0070919) (w 0x1c27744ed800e 0x13a600384e889df 0x53225fc007097d 0x1c328414d800e)) (q (w 0x85e00382168a77 0x167a2a3c0070b39 0x1c26d454b800e 0x5cc0b58418800f) (w 0x44c24684dc82e7 0x5c00e851c891b 0x9ba26dc5e50042 0x424348454f8986))))))) (q (q (q (q (q (q (w 0x3022abc3c50aa7 0xc3a2aec0b90086 0x12322b0c3f704ba 0x12360da81b70052) (w 0x93e1b8824f0609 0x11640988259078d 0xda41b284f68acb 0x167e0be83fa8b3b)) (q (w 0x185e1a380950d5d 0xeda2a7c23f0a9d 0xf5c13b83b5020a 0x11c12d461987b6) (w 0xf0c02783c0808f 0xed2322c3db07b2 0xc1a091c3b70246 0x27406246518156))) (q (q (w 0x7ec11146918166 0x1ae60c982130d6f 0x126026804903c5 0xf641ee8455013d) (w 0x27e2f280f30326 0x3cc04f86590c15 0xeda04fc5e50326 0x5740ac85f10c82)) (q (w 0x7320f1c3db07ae 0x82c35b46418d3e 0x115427c84a70c12 0x27c0c983d907ba) (w 0x6fc35580e4813f 0x74c0f280ed0152 0x87c109832f044e 0x4fc09c809f0c16)))) (q (q (q (w 0xa040ae81590252 0x150a04fc57b0326 0x84c11380ed0092 0xf0c1e284550c16) (w 0x9f40ac83d9013e 0x16a024c19307b6 0x1154253405b8326 0xf7410582130c16)) (q (w 0x16c2c9409f87b2 0x1952024c09f0092 0xf0c22a860b0426 0xf6402782590bae) (w 0x934024836307b6 0x3961c9804880b7 0x39409cc6730c15 0xf0c094804906c6))) (q (q (w 0x96c22c83d907b6 0xf1202dc27d00b6 0x14fc09c40e587b2 0xf6c1ec80e50252) (w 0x17ec02d804906c6 0x16e08780fc8093 0x3962f8845103c5 0x6ea09cc3710a8d)) (q (w 0x2dc187415983ea 0x74e22e847882bb 0xf641e181290d05 0x43c0dd41e387b6) (w 0x151e1b5839a89f3 0x3e405b802d07ed 0x396072857a805b 0x119232cc1a70369))))) (q (q (q (q (w 0x1124247420f841e 0x19ce11e865688cb 0xe8219dc33b0741 0x12fc26f43418682) (w 0x1aae10582248d3f 0xa3234fc69f0255 0x35c112428d859e 0x7d430f82130b0a)) (q (w 0x185e0fa86168d6f 0x4e2364c1610369 0x73c0e4803d0156 0x182422e81f50d06) (w 0x84c3028417095e 0x16c41eb83cd07b2 0x164c0d285e50092 0x11640f1404981ca))) (q (q (w 0x164c2fd80490bae 0x27c33f404981ca 0x3942c985e5070e 0x182c22a83c30252) (w 0xf642fd83db0092 0x7c408881b48093 0x4ac26f84bf0972 0x2ac056849b0302)) (q (w 0x69433886830426 0xdac38185b1079a 0x191412d409f8092 0x3cc1d041118782) (w 0x73e15b83330273 0x9f41ec84550221 0x3c269411187b6 0x1194304400f8646)))) (q (q (q (w 0x9dc1ee83590402 0x1241cb83d70502 0x109434241e383ca 0x25c25d427780fe) (w 0x112435786088503 0x164c30c81e3012a 0xb9c19f80e50be2 0x27c30540498092)) (q (w 0x17ec07285930222 0x4f4348409f8bae 0xed41db87070276 0xc6c2a185f1089e) (w 0x17ec2bd809f0aca 0xf5c1ed80490b92 0x88a024c3d904fa 0x130a04fc22701aa))) (q (q (w 0xa8c31a40e5815a 0x11e2088c371060a 0x874353413b88c2 0x4ea09ec4550816) (w 0xf4c213413b83d6 0x118c13741e387aa 0xff41d8853e83d7 0xa8e27583ae84fb)) (q (w 0x1b42191c1ed0cb1 0xf8c32581e509f2 0xec41fe83c286e3 0x10ec1da43af88aa) (w 0xf5e19f82ea879b 0xed2055c0ab0cc1 0xc5422483d98762 0x57a18ac58d0b1e)))))) (q (q (q (q (q (w 0x124319415f8092 0xf76024867687b7 0x5a231c0490dcd 0x12400e40178092) (w 0x860248020803b 0x32a232c0490ab5 0x12424440cb8092 0x5d602481748913)) (q (w 0x155a1e4c0490791 0x1242a944d38092 0x2b412883088093 0x154e00b802284a3) (w 0x11f22abc21109d9 0x7428d455b868e 0x16ea2bdc0170042 0x1cea2a5c54b034a))) (q (q (w 0x154a2c9c11b08a2 0xeda2d8c021003a 0x15522e4c11707ce 0xcb60858107065a) (w 0x175e08b83e70771 0x179600b80210a05 0xf742f8c21d0eb5 0x181610e815e8bf7)) (q (w 0xa741f9806b08c5 0x18f42458439022a 0x11a407481c3037e 0xb3c2a5406b889a) (w 0xfce21181b4853b 0x6d424681610445 0x152e1f9847a8917 0x712304c3e30771)))) (q (q (q (w 0x1ca085c10b020e 0x16d2039c0fb058e 0x7141ee8439043a 0x115410e842a8b6b) (w 0x12a42fd862e843b 0x114408d81e68857 0x6640cf815e83cf 0xe341ca84da8bf7)) (q (w 0x179600e85e48c17 0x6ac055817f0255 0x4b4029814082ff 0x153e120854e8c33) (w 0x8cc080462f845a 0x125c2cf82228203 0x12bc15f83a88467 0x18ce37c82228b3f))) (q (q (w 0x1a41f184490799 0x153c26181008c6b 0x3e406141018482 0x2e00583c68483) (w 0x19f22a7c40f0785 0x10041e14645822e 0x167e1c2859e8cb3 0x12140cc84070835)) (q (w 0x12bc034448587ba 0x1b4c33e815e8cc3 0x52c0c283dd0996 0x16d40df44cb828e) (w 0x19c6029850c8b6b 0x132a2dac10b0b69 0x1922265c11b0cb6 0x19261dd83b7006a))))) (q (q (q (q (w 0x196e21a8439038a 0x70c0df81ad0c7d 0x18fe08e82488387 0x8ea242c2bf0909) (w 0x132c3a2805500a6 0x1d1233bc11b06e6 0x624251467d8762 0xf742fd84050292)) (q (w 0x1ae0ea806b0406 0x11b40af80490cb1 0xd542d841498876 0x8543194685869a) (w 0x18ce0298514842b 0xeea348c3f90789 0x1432353c429086a 0x4da367c0b50162))) (q (q (w 0x4a40e846d1830a 0x11e15f80468dcb 0x1672373c2c50759 0x93434844e189c2) (w 0x6740cb815e8b3b 0x6761068556832f 0x1124330843b0e89 0xafc16283c8841b)) (q (w 0x834291863508d6 0x1d142af43c98cc2 0x12c1e34523820e 0x18d622487448aaf) (w 0x195c11e84f90775 0x102e20583c289f3 0x19f6228811b0cf9 0x99c199843b0989)))) (q (q (q (w 0x131622483e30c96 0x16422a7c54f078d 0xccc1b846918ea2 0x57c024840a86e3) (w 0x61420b404988aa 0x5c41db418b8316 0x4a42ce440b8246 0x181610d8604882f)) (q (w 0x15b2375c38d0af5 0x7741034295852a 0xa5614a84868adb 0xf8237cc257078d) (w 0x12bc11043e18956 0x1ce02b80728443 0x32a291c10d0a45 0x11d418a40cb8726))) (q (q (w 0x19de0ea8676862b 0xb20e1c7270385 0x10a432d402d8702 0x16002817e8cb7) (w 0x4020bfc4af0909 0x11242914101845a 0x148e2248676890b 0x1222016c31d0059)) (q (w 0xa9c1e046778436 0x8f41e6848e8df7 0x19dc27843cd8666 0x4f62548469027a) (w 0xeba33bc6e90c79 0x842a946e98312 0x11961c1837908ca 0xbb20e1c3dd0385))))))))) (q (q (q (q (q (q (q (q (w 0xf361678657079a 0x19ec32084170935 0xa44124441786d6 0x2540f984f88aa7) (w 0x1906109841689f3 0x62c03484330cb1 0x131417583dd0666 0x11241d883b5047a)) (q (w 0xf5c2b9418b87c6 0xb3c1d883b5047a 0x15dc2ba83e30892 0x1cf40b8812287af) (w 0x11242bb81238762 0x62c2bb417187c6 0xf5c25784c502e2 0x5c629c82cf0aea))) (q (q (w 0x62e1d8844909f1 0x1220b8c1710af9 0xe341ebc5fb02a6 0xff40c6821b0a7e) (w 0x131623484a909e2 0x162a068c0d10661 0x9a42c644f98c82 0x62c27c85988c83)) (q (w 0xec424282cf098a 0x9220c5c64102e2 0x62c25783c906aa 0xec439e83b5023a) (w 0xf8c224817105ce 0x1a3420f418b8c82 0x18221e4c2290326 0x79411e81bb021e)))) (q (q (q (w 0x112416783cd05de 0x163c320809507c6 0x4341e1418b8316 0x11340e143cd8212) (w 0xf3409e818a8387 0xf362fb83fd08aa 0xd8c298805700d5 0xadc1d0839b01ea)) (q (w 0x70c0cc8405083a 0xbb404481d50216 0x17dc25485e1067e 0x11340b882cf079a) (w 0x1d642ef406b8316 0x62c0b8852300d6 0xf74376815e80d7 0xff436a40f5889a))) (q (q (w 0xf36084810d0ace 0x13fc26980470839 0x11e0ab81990802 0xc0c379820501ea) (w 0x155403584af059e 0x3d60b8818b03aa 0x2240e1814f008d 0x7542aa85ed01ea)) (q (w 0x12bc0c581710606 0x5c11d404780d6 0x5fc07ac01d0042 0xd341aa843b04ce) (w 0x46c242820d0c6a 0x62c03584af008e 0x1ae2f9804782e2 0x5fe02382690b29))))) (q (q (q (q (w 0x79a0c5c3790b5d 0x5c4035817f0ce6 0x15402982348387 0xdcc0ea84cb065a) (w 0x5c40f381c30112 0x11c2fe817f00d6 0x1ae16083a4808f 0x5c61a783570bc9)) (q (w 0xef20bfc03305f1 0x70e22583ef0486 0x1a720c3c18702bd 0x13b2102c3b1023a) (w 0x105a0f4c1e903ee 0xc2a0fbc36b0c26 0xfe05681d1007e 0xa0c00e80210469))) (q (q (w 0x7da106c2470486 0x77c103430b8426 0x27c377812a83bf 0x84c00184b909be) (w 0xb5c328409f8d06 0x4a42ce867a8257 0xdac33586130936 0x42400542078426)) (q (w 0x110421b83030472 0xc7c02a863085af 0xb5c0298630865b 0xc7c26882df065a) (w 0x90216bc1d701ba 0x165418f82d701ba 0xb5e00c850c8483 0xb5c00b82ab0781)))) (q (q (q (w 0xd8c12683a50522 0xd4c07c83070612 0xb3421b83610152 0x134416e82df0882) (w 0x7216bc31f01ba 0xe92184c2910556 0xc24183836301f2 0xb5c026804b0796)) (q (w 0x10dc166844105ba 0xd4c06e84d106c2 0x165412080a9063e 0x8d4115404d8bce) (w 0x5c01082830472 0x3fc1f682c5003a 0x12bc18f8353075a 0x134120c0f901ff))) (q (q (w 0xc1e277871285af 0x16140da8029013d 0x2ac05681f3034a 0x17ac04fc2130032) (w 0x9042c5430985ae 0x161a026c04d0612 0x11c02685cf013e 0xcb6224873c8613)) (q (w 0x119a091c3e30245 0xde40c644178436 0x126e21e8766890b 0x19142fd80e302bd) (w 0x38e1f1843b08da 0xd8422280a70495 0xc7c3b380a503aa 0x8e411540a786a6)))))) (q (q (q (q (q (w 0x104c3b381de8457 0x112c1a9864705ba 0xefc3b3856c83bf 0xc7c1d182ab0992) (w 0x95c1e543a38706 0x198a099c40d0266 0x112c2348295063e 0xe54375425786a6)) (q (w 0x122420b857a852b 0xa5421585f1069e 0x1cbc23485590b1e 0x53c0cd802a852b) (w 0x66e15d83408057 0x8a415b81930835 0x11d43144341873e 0xfe40798340877f))) (q (q (w 0x1a422d83e3092a 0xefc1b5864b03ca 0x1aac2334341808e 0x7942c0817101e6) (w 0x18f42c041718682 0x5c61f1844b02e2 0xccc0b8836b0ead 0x15f42b985750682)) (q (w 0x8bc118830482e3 0x8c605282fe845f 0x396117812b01c9 0x130c0728615007d) (w 0xaa01fc12b045e 0x60c1fd406380c6 0x108430980e5892a 0x34616e80d0845f)))) (q (q (q (w 0x57a17fc1e500dd 0xb0c1ff802b02e6 0x11b4235820d00ca 0x1cf407b82ff091e) (w 0xf8c1d883b50486 0xccc15e85270896 0x14e42bb839d073e 0x5c425485810aea)) (q (w 0xae2be80f3072e 0xac2be84a90d61 0xae1cb81710606 0x7cc275819d0449) (w 0x7941e441718336 0x76c25482670666 0x5c20b9c3e308d2 0x69429081f30d92))) (q (q (w 0x18428641718c06 0xaf60b985ec833b 0x89c0c981030839 0x13c40c6820b06c6) (w 0x11a425482bd07fa 0x24401f826e8207 0xae4182877505aa 0xa24001860304c2)) (q (w 0xc0b8403f873e 0x165401f836906ca 0x17da048c103007f 0x2442f681a5040e) (w 0xe7c13086548207 0x5c6300836b0426 0x3f608781a501f9 0x40c1f181710e7a))))) (q (q (q (q (w 0x163a081c0910896 0x24408185990616 0x12a414a403f807e 0x2441e6813c8123) (w 0x17da048c1b30926 0x2440b8867d0616 0x132a048c03f0056 0x8140ea83730c66)) (q (w 0x24401585f30bfa 0x19c2015c0f3007e 0x8341b0403f813a 0x12ac18f83a303be) (w 0xfc41a9844b0c8e 0xa0c1154091855a 0x274051801d041a 0xc7c04883a303be))) (q (q (w 0xd4c22586470956 0x24615683f107de 0x95a081c3830315 0x9042f041718956) (w 0x177a0c5c5fd0056 0x5c416b41df8056 0x77c0c5802b0482 0x1c41f480a682e3)) (q (w 0xd4c24d83530896 0x15d42f9817103be 0x5c6241840a814f 0x71a0efc02b0ae5) (w 0x136a0e3c48f0766 0x129c240840901a2 0x70c1db860b08c6 0x11a42a883b10896)))) (q (q (q (w 0x16c10d815708aa 0xac053818b034a 0x15442c5804d0092 0x29c1d886450056) (w 0x14c28e405b8316 0x16c0ea83730996 0x29c01581df040a 0x244026405b8316)) (q (w 0xae053818b0056 0x14e411a813307b9 0xb74123820d038e 0x10dc21e844505be) (w 0xc7c052876706c2 0xac1a983b10896 0x1360c580a700b6 0x1be2015c02b00b5))) (q (q (w 0xb7411c820d0262 0x13441b0843705be 0x29408582050762 0xac225831f03aa) (w 0x62c053805b009a 0x13610985808057 0xbb202dc3ff0dc1 0xf7c39b40918cda)) (q (w 0xdec1a583a4814f 0x1ae1c2806a81a3 0x4d2085c029000d 0x4c61e183c1009e) (w 0x1622099c34d0ea9 0x142209ac587008e 0x44a0abc02b008e 0x1104186418b83fa))))))) (q (q (q (q (q (q (w 0xa9c00e825c8387 0x7460d281d0838f 0x4ca0efc4290c45 0xa9c0ae413386ee) (w 0x102412a853e82bb 0x9f402783ae83fb 0x8341a882f6840f 0x3c6078871c8437)) (q (w 0xee2115c3df08f9 0x6dc0878423014e 0x1702053c1f50376 0x4d20ddc0470056) (w 0xcb209ac5890056 0x103c282824187c6 0x11641e183c702aa 0x42408681570a32))) (q (q (w 0x6c00a801f020e 0xff42af41078ac6 0x146422c83c3020e 0x434084856302ae) (w 0x5600f801b002a 0x84c083c3cd0abd 0xfe431d810682af 0x42408684590786)) (q (w 0x41e2ac801502ae 0x434084801b0015 0xacc06980e68017 0x3e42a183c504f6) (w 0x7dc1fc83630aa2 0x434084863b0392 0x84c00f801b02b6 0x2c22a8567043e)))) (q (q (q (w 0x55400a81070a9a 0x1242005c55902b6 0x3cc03740158426 0x7e1f783bc8037) (w 0x6940478097001d 0x23e0478280801f 0x11f204bc3430d01 0xcf434b40d38686)) (q (w 0x41e14983a681cf 0x143a084c6990d85 0x2dc32f410d85b6 0xe4c18b4155863a) (w 0x56e18c82f682af 0x8c210fc31f06b9 0xf5c29f423188a6 0xff421d846f08e2))) (q (q (w 0x146212bc4ad031a 0x1462130c09b0142 0x4aa140c05300aa 0x16a095c00509c2) (w 0xdc0bf405b84aa 0x1b404e819c82ff 0x30a036c0f70182 0xfe36780c7007e)) (q (w 0xfc051802f0191 0x694272403f81f2 0x22431b864e818f 0x8320cec10f01ef) (w 0xfdc1898325055e 0xfac30084590507 0xc6c17e82fb006e 0x173c22782db0ace))))) (q (q (q (q (w 0xb6c1414289833a 0xad4187428388b2 0x10fc04342958562 0xab62ab872a810f) (w 0xac622c82550d89 0xccc159c2010a95 0x112c18d82fc856b 0x43c2cc82b50c22)) (q (w 0xad6019803705b6 0x110c15a831b02fd 0x1c620bfc3eb006e 0x6cc229864f0636) (w 0x173c14482db024a 0xc6c0eb80c4824b 0xdc2218033005e 0xbe2e7817f024a))) (q (q (w 0x1c6416d84290c71 0x1b2019c03705b6 0x5ac078853500ae 0xc44093861106c6) (w 0x10a4229844b0536 0xcc2f587190496 0xdc1f5803705b6 0x173c144819d0636)) (q (w 0x2240ac402f805e 0x1662019c10f0c9e 0xbf419984530566 0xb6c087803305f2) (w 0x1b9a019c5cf005e 0x3dc17e406d86a2 0x43c01986110896 0xbe2e7802f05b6)))) (q (q (q (w 0xce0b481650451 0xbe2e7831b005d 0x194c2f5831f007d 0x46436786870a6a) (w 0x31c2cc864f03aa 0x17740158611021e 0x1662078c5cf005e 0x3c42c040f7818e)) (q (w 0xfc0ea80f681e3 0x43c07985eb063e 0x3c42c0802b0c22 0xbe01785dd0b9e) (w 0xf6201fc1fb02c5 0x3c622482410c7e 0xbbc176823d06e1 0x261bb800881ef))) (q (q (w 0xe82092c4ad0e01 0x165a093c33d050e 0x56618181350b52 0xc9415482930b61) (w 0x5fe12186fe82d7 0xdf434286e70b61 0x86c2d8419d8266 0x1f417d421b889e)) (q (w 0x8c10d834b0012 0x113c2b48565040a 0x163422c83b10562 0x86e16d83190b1e) (w 0x204188832b088d 0x20c223407d80fa 0xbec17e83270506 0x116422782db00fa)))))) (q (q (q (q (q (w 0x116402d407d8762 0x8341f283d880b7 0x1f402d85b10103 0x16542b282050046) (w 0x14f42c783b10ad2 0xcc203ec58d089e 0x8341c580cf010e 0x20e16d82f505e6)) (q (w 0xed42cb83df012d 0x16c041844f062a 0x159410280230176 0x163c1d885950ad2) (w 0x12203ec07d0b1a 0x1f42cc40498d2a 0x81401185c90092 0x113c2b485950aca))) (q (q (w 0x163c2c684590762 0x162a024c2db0a7a 0x972024c0490436 0x57203ec2e100ce) (w 0xd62041c13502d6 0x9ec14980830636 0x162a041c135072e 0x4d4153808302aa)) (q (w 0x1a140e7858a8107 0x3c42b440838106 0x21e2c7858d07c6 0x25e13e820704b5) (w 0x2ee164858f0b1a 0x1662067c08304e9 0x15a42ca82570db6 0x165c0b583330a7a)))) (q (q (q (w 0x33c078c58f0106 0x20c149835c819f 0x151c2cc408381e2 0xadc041827b0176) (w 0x3c42c582930666 0x20e06780490b12 0x8a05dc213092d 0x115c37e4023813a)) (q (w 0x3c602f8586819f 0x33e201838f019d 0x12620aec23f0d41 0xae41cd40e581ca) (w 0x20c1d3416b86da 0x96419440838756 0x8161a885b0839f 0x12840ba818f0ce9))) (q (q (w 0xd2c102417588d2 0x8161d88644831f 0x61e0ee816d030d 0x47a0eec2e508e5) (w 0xd1c340411f88a2 0x5c122801e840f 0x42200fc4510242 0x11c2b8410983f6)) (q (w 0x8341da421b8ade 0x183435f85d8841b 0x836227820c848b 0x5f415283210cdd) (w 0x1bd41118499092e 0x117439b828f08ea 0x17920bec1f50c3e 0x14ea125c34b06a2))))) (q (q (q (q (w 0x89423e817b0516 0x5ee37b81ef0452 0xf8c1ec84fb0481 0x46c324854084b7) (w 0x9760ea83b108a2 0x11e4119828f0c55 0x11ec190845d0c3e 0x18ec0e482a508ba)) (q (w 0xa0e22787468467 0x8ca143c25502a9 0x59423c428983f6 0x38a0b2c1f90446) (w 0x112409140e38016 0x52621981488247 0x5c20fcc3d1060d 0x11342da417188fe))) (q (q (w 0x3e001800e8517 0x17720bdc3cf02f5 0xf4c348429b865e 0x19cc05342a787aa) (w 0x152c1ef80da814f 0x7d411e82e9001a 0x36e1678742801b 0x7400b823704f9)) (q (w 0x4c2154c6f10042 0xac620c83c3030a 0xace256846f0909 0x10ec34581850785) (w 0xaa4283418588aa 0xacc34482bf058a 0x544256849307fa 0x44018814482a3)))) (q (q (q (w 0x45c20f82c50492 0x17b40cf83e70bae 0x12b40a781510aee 0x15d4374868a82a3) (w 0xff412b818d0946 0x128a12bc4ad0016 0xe1c256800b0c0a 0x1812154c2e702a2)) (q (w 0xb9c0a882b58016 0x46c1ba858e857b 0x17b42bb82c3821e 0xe1c173815104ae) (w 0x104400881448593 0x1a9c1db82490062 0x1b8c21484350592 0x15dc256800b057a))) (q (q (w 0x5441c382570bda 0x46154840505ce 0x12b416280f90751 0xee2018c3870022) (w 0xf9401882970586 0x95c2bb85ed0022 0x461738151070e 0x11c0f382450b29)) (q (w 0xc0c2be85f30bfa 0x36c30640318022 0xc411e8011008e 0x165435281e68023) (w 0x17f42f9857d0c2e 0xa8c2134031868e 0xc430640db83c6 0x195a018c2cf008e)))))))) (q (q (q (q (q (q (q (w 0x138c14e80050202 0xb3c1278003034a 0x40611f8764800b 0x11ec25a816906b5) (w 0xd1c049808d0d02 0x1174146808d88ba 0x11c2fa80110bee 0x1ec31740938b4e)) (q (w 0x97c19b852b01b6 0xa34167865705da 0x9bc1b780e480f7 0x24c03d40db8a2e) (w 0xb3c08885ef0b4e 0x17dc02385f508ba 0x24e16782510022 0x1ea072c2cf04a1))) (q (q (w 0x44422e8657045a 0x254053407b859e 0x11c173825d0b32 0x4404985810062) (w 0x1ee046807a814f 0x11c173825d054e 0x117414682cf0006 0x2342bc807a811b)) (q (w 0x29c22e828d0006 0x236018809301ca 0x1408081eb01b5 0xc4173825d0b2e) (w 0x184412785b70c0e 0x24c2bf82510022 0x16023808d059e 0xa342d5825100f5)))) (q (q (q (w 0x17fc16785f908ba 0x440028601008e 0x74c0b38678800b 0x53c36b401183fe) (w 0x117c190847a8063 0xb1415f850680f7 0x24e02385c2811b 0xac2053c2bb0675)) (q (w 0x1164090811b0aa6 0x11441ec873d0762 0xe0408386ca81b7 0x11c01585c481cb) (w 0xac2b741018baa 0xa4c1d541078afe 0x5740954111874e 0x17c2f4412b859e))) (q (q (w 0x18bc1754145800a 0xd9416780ad067e 0xda430385b70256 0x4ae0a280050bd2) (w 0xb3c19f825f05d5 0x142f4812b0a56 0x18342a085f48257 0x516052857f03aa)) (q (w 0x18342fa825d0bfd 0x189a0a2c57f028a 0xb4c317414f885e 0x54617882ed05a2) (w 0x186a0aec33f0b99 0x2ce18e80b305c6 0x12b403684650105 0x78e1c9849c82cf))))) (q (q (q (q (w 0x1cf20f3c2b9073d 0xae40bd41eb889e 0xe820ffc3a10e7e 0x5ee1a181fb02f6) (w 0x49c11f80d505e1 0x164428840d5867a 0x1a040b4816b0b06 0x161c06a845d08f6)) (q (w 0x162c024845d08f6 0xc5206ac58b0b72 0x165c2c382eb047a 0x21c142866e824f) (w 0x125c0c085830b22 0x49c2128421039a 0x162c02485b902d6 0x84c2ca80d50b2e))) (q (q (w 0x162c0248587067e 0x4d43a48596810f 0x21e2c580870b12 0x3562c5836902b1) (w 0x3cc2d4836502f5 0xc0c09a85970b06 0x3c206ac0d50b16 0x162c06a85890092)) (q (w 0x16640b9858c81e3 0x5ea043c58b010e 0x1ee03d83a10542 0x21c2cb812783f6) (w 0x161c19f80f10b06 0x162c06a85890092 0x1262c580f30b2a 0x21e024831f02cd)))) (q (q (q (w 0x16241bf831d0105 0x12b40438587000a 0x20e02480f90092 0x1662043c0f90091) (w 0x1be0fd808300de 0x38402e80230181 0x63c06883a50b62 0x1940308049063e)) (q (w 0x8c36385868047 0xb1c03980570d6a 0x7ec03780ef0a52 0x8e04185990092) (w 0x4d4257831d0339 0x8c2cb40498092 0x8e2b480870092 0x1652024c045026d))) (q (q (w 0x61c20d40238046 0xe0c20182bf0946 0x99c1a683550e2a 0x11a42a6866107c6) (w 0xd341aa871480bb 0xde41c1871480cb 0x1ce1d8811e80df 0x304061805703ad)) (q (w 0x21e01580928107 0x1732049c0b9039d 0x172a068c5db0256 0x173a06ac02b008e) (w 0x1712070c5dd000a 0x1742078c5d5000a 0x21c2e9411f8376 0x52412d8068810f)))))) (q (q (q (q (q (w 0x7740104135840a 0x5262118736826f 0xf40074159836e 0x84c00c86830372) (w 0x2e428a400f834a 0xe4200cc52507ee 0x7942d64167816e 0xa0c0de848e82d3)) (q (w 0x5ae235834f05ba 0xc3a0b9c1fb0afd 0xab414a417b855a 0x70c0bd418784aa) (w 0x1a7c0bb854e82f7 0x6c409b418f8252 0x9ec138835e826f 0x37e16780de833b))) (q (q (w 0x108404585bb0919 0x8042d9847b0b0a 0x185c2b7408b834a 0xeb41c1824a8363) (w 0xde41d341b98756 0x6e415f824b0bca 0x16c2ba406d80da 0xcc29b41b98aee)) (q (w 0x6ee14780ef0e0a 0x16618d82db00b1 0x18742c081730c3d 0x13442bf80590666) (w 0x1662d2831b05b6 0x127a0dec47502e5 0x1f20e1c4050396 0x8a03ec27b0712)))) (q (q (q (w 0x113c04041af835e 0x1cdc0b083f28103 0xce0f880330452 0x8a08ac1150045) (w 0x71401141c18382 0x2960528022838b 0x8a0dfc1bf0045 0x284011409b8136)) (q (w 0x72e22680228143 0x8a0e6c4530045 0x75401141cf88a2 0x46608c802283ab) (w 0x8a0d6c1ad0045 0x46c01141dd8406 0x48609080228237 0x8a0ebc1b303ad))) (q (q (w 0x110c01142038d5a 0x5be0b78022840b 0x8a116c3dd0045 0x10b4011423f8da6) (w 0x1460288022848b 0x8a065c0cb0045 0x3a401140138026 0x36606c802281d3)) (q (w 0x8a127c3730045 0x196c01142518b26 0x976145802284af 0x48a09ec13d0045) (w 0x6cc18441238366 0x5c60d9817084bf 0x8a118c2310045 0x36c011401f803e))))) (q (q (q (q (w 0x5160a2802281b7 0x8a0a7c14f0045 0x6cc041426184c2 0x1ce03980228107) (w 0x1f2011c16b0045 0xa441dc407d863a 0x3d20b5c3e5083e 0x22a07ac3c30d82)) (q (w 0xeea045c0030686 0xe2424e41b3848a 0x4aa137c45708de 0x10e40e2412b808e) (w 0x342d6427b8852 0x3619e866503ea 0x6060c081830cfd 0x3ae18f80eb0ba1))) (q (q (w 0x8b20c1c24704a1 0x3ac2ed81930c32 0x14b407c85d1068a 0x14642d080bf018a) (w 0x79414081830c42 0x15c408d80e9049e 0x1922075c0a50a9a 0x46c0748183847e)) (q (w 0x3ac0e781e50ae2 0x3ae0c9814a81d3 0x1744030865d0535 0x3bc079820b0a5a) (w 0x3ac114822301da 0x3a405082610c42 0x18612782810236 0x46c127828101d5)))) (q (q (q (w 0x65c372814081d7 0x65c0b1852c832f 0xa04074854d0152 0x7140d681a3049e) (w 0x3ac08d81cf00c2 0x58c33380be82c7 0xa04074806101d6 0x7fa030c571049e)) (q (w 0x2fe2b8857302e6 0xee2074c4350e2d 0x2fc2bf40eb8456 0x2fe2b980f30ad6) (w 0x58e1cb857f0686 0x722083c12b020d 0x41c0cbc493009a 0x12b407c806c8347))) (q (q (w 0x18b40d1806d8b02 0xb9c08385a90ae6 0x6e404085e48347 0x292040c5770aea) (w 0x10c2ae862503ae 0x3e41c080b700b2 0x9b42be40438632 0xccc0b9861f0b02)) (q (w 0x15c4083802b00d6 0x16607d82c10086 0x85a035c4ad0109 0x160430f83490672) (w 0x15f40ca820b00d6 0x5cc077803f044a 0xac14f856b0af2 0x149c0218571020e))))))) (q (q (q (q (q (q (w 0x6ec293405980b2 0xe940e98215058e 0x68c1b1847b01f2 0x15ac2bc845d02e6) (w 0x10c2b881070056 0x15f403680590496 0xc0c0b14043863e 0x16602185730056)) (q (w 0x125a035c0810af9 0x6a42c0406d8302 0xd0c23a81730c3e 0x1642b880430ae6) (w 0x16403585708087 0x123c0b8802280d7 0xec41a7846b07da 0x1ac1f184590482))) (q (q (w 0x112c2ba857d0aee 0x15c418d80430afe 0x17c2b7402380b2 0x10f428740438046) (w 0x15cc257807103be 0x15c422483e30086 0x15bc0cb812b0afe 0xdfc0ba40438046)) (q (w 0x86c22484ab08ae 0x6c202cc0230a72 0x12bc1d4406b8046 0x12b42a285e480e3) (w 0x15c402d83fd0566 0x206011856f000a 0x8c2b7833d0ead 0x76c040857f0ae6)))) (q (q (q (w 0x15f42bb80430b02 0x2160b086788087 0x3ee2c0804d0c75 0x3ec083c3fd0af9) (w 0x16020b0c3f90afe 0x58e34084770e1a 0xf7c0b8c0db0af9 0x4c40c4800d02c6)) (q (w 0x10c1b181610786 0x15fc19e84590762 0x1cb2098c0230ade 0x93412983170072) (w 0x5201cc4590606 0x3cc326403b8076 0x33425d8025004e 0x8c2b7856b00ea))) (q (q (w 0xbbc03b80ae804b 0x96418b82cd002a 0x99401d80250a06 0x8f410784590606) (w 0x139c26b84cf09ee 0xa1426084f30072 0x90401b80b70492 0xd9c2be83e3076a)) (q (w 0x8c2b785790ad6 0xdb409884490762 0x9629c804306c6 0xbac210804d092d) (w 0xed411e80250732 0x10c249857d07c6 0xfe422480230ade 0x1602012c3b10262))))) (q (q (q (q (w 0x960128027820e 0xcfc178809502e1 0xec422483b5047a 0x8c2b78131004a) (w 0x941f1857c804b 0x81c2c040258262 0x15f41f180810afe 0x15cc011856f07be)) (q (w 0xac42be4039804a 0xed41db80370aa6 0x11641d880230072 0x112430b857e806f) (w 0x8c2b78037039e 0x15f40918190806f 0x942b9806b0afe 0x1584004801e8073))) (q (q (w 0x61c12c80150152 0xec429c831d02f6 0x1642c083f908b2 0x942b9804306c6) (w 0x3ea00ac039006e 0x15fc01b83f90926 0x5601b8027002a 0x15da012c0950121)) (q (w 0x109407b4015802a 0x2fa013c09500fe 0x86c0028573067a 0x15bc00a85710256) (w 0x4242b740158046 0xde00a83330046 0xf7c1de81210471 0x11f411e84410aba)))) (q (q (q (w 0x2cc34d861d01f2 0x6f430f858106fe 0x73c01b8089063a 0x5419985390c2e) (w 0x8c2b780050ae2 0x141438570806f 0xd342f280230ade 0x5401b857f06aa)) (q (w 0xf418040378aee 0x11d413a40398cfe 0xee0118037002a 0x99c1f181c30459) (w 0xe8415b857d0952 0x54199853901e6 0x15fc23480370ae6 0xec095857108ae))) (q (q (w 0x24201dc0230ade 0x8c2b7809503e6 0x5600a83330076 0x29a01dc08f02a1) (w 0x15bc01b857301e6 0x1bbc0f4403d8046 0x6c3908043844e 0xf4079805f0426)) (q (w 0xdc2b9856b0af2 0x8c2b780150b02 0xaac37d40158aea 0x35425781348047) (w 0xac2a484490202 0xde0438015008e 0x11ea01ec21900d9 0x42c2a5404d8d52)))))) (q (q (q (q (q (w 0x1660fa81ef0d5e 0x173202fc21302f9 0x84402c406b84d2 0x1660d285b30cfe) (w 0x1772036c34302b9 0x8b203ac5cf008e 0x64c20d8027080e 0x153403282bf0452)) (q (w 0x9e0f284af07c6 0xb1403883630c85 0x11ac2cf871500e3 0x16fc013806908b6) (w 0x3fc257805d0bba 0x17403885dc804f 0x176257806908b6 0x11ac02e859f0e29))) (q (q (w 0x8b202ec4af00d2 0x3bc2968063004a 0xccc1aa8065057e 0x9c07f85bf00ba) (w 0x9607c81e50a9a 0x64403280e30029 0x9601284af04ce 0x52c00a4027810e)) (q (w 0x5402885de80bb 0x18e08d801480a3 0x19604d81af0389 0x17da038c0df0255) (w 0x5203bc5df0eb2 0x1342c2405380a6 0x1fe10080d2809b 0x78a040c1470029)))) (q (q (q (w 0x19da047c46908ae 0x2c11a40a988d2 0xc6c06e86ba815f 0x2ce285844b015e) (w 0x2cc05fc02b0a31 0x81405f40b38a16 0x2ce28580af0166 0x2fe22b80b702ad)) (q (w 0x2ce05982690a11 0x4aa037c37f00dd 0x112412d40cd8d7a 0x1f622b807c81a7) (w 0x6ca00cc00b0031 0x7d40ac40dd839e 0x38e366812a81bf 0x5207bc19f0029))) (q (q (w 0x68400a40fb822a 0x41e0cc801481ff 0x52084c13f0029 0x15400a405780ae) (w 0x42e08c801480ab 0x5208ac12d0029 0x45c00a4119825e 0x46e08e8014822f)) (q (w 0x5208ec1d50029 0x50400a41218286 0x14541f183b4802b 0x142c0e5823b015e) (w 0x1472059c5050166 0x18c1dd412382aa 0x2bc30b812d839e 0x4b2097c0b30476))))) (q (q (q (q (w 0x8341ef80af00fe 0x9e411d812f0a12 0x8dc09180b304fe 0x48e22783ba80ff) (w 0x43c1ef814909c9 0x2bc2278123076a 0x48e28280b30476 0x9fc17e821f0461)) (q (w 0x294005823904e6 0x11d40578123039a 0x4b428240b38166 0x1412057c0af0476) (w 0x38c286407f80fe 0x1464282851b04fa 0x2bc059850900fe 0x1fe28a800b046e))) (q (q (w 0x57a057c1270739 0x56a059c0f7020e 0x25c2ec40e385b6 0x113c07182710baa) (w 0x44a071c3510486 0x69c19181b70052 0x44e26c84bf03da 0x2d605a80b100fd)) (q (w 0x46e1d8811b0d39 0x6fa091c2470409 0x712050c0a10216 0x47400981af00c6) (w 0x1b440404013839a 0x3dc02e410b80ba 0x7ec1098232824f 0x47c2f485e30b46)))) (q (q (q (w 0x3342e0412d8606 0x122a066c089014a 0x8440d280390156 0x17841d785de8157) (w 0x1fa096c12d0bd6 0x334029805500a2 0x31c03185de80a3 0xc0c08f85e9021e)) (q (w 0x65401f40cd80ba 0x6940e880ad091a 0x15c028852f03ea 0x4a40d585a3019a) (w 0x146181811f0bd2 0x123402c80d70065 0x6943b581d1015a 0x6ac028811d03ea))) (q (q (w 0x178c2d1812d0252 0xce181811f0bd2 0xc0c08f803f0bd1 0xcc07f81930a5e) (w 0x70a01fc5e70067 0x2a4243822d0526 0x1460e5846907d2 0x1140af80fb00b9)) (q (w 0x46432c4045822a 0x74010807e80af 0xd541a68017802e 0x18d41108104803b) (w 0x78421d80b3076a 0xf8c005864b00d2 0xf8c06d40218892 0x1a615f819c80b3))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,15100207189),(3,3910970977696532963332),(4,9076811514592278274198),(5,163),(6,1031393040654835765),(7,572004437380735012),(8,69827377405997),(9,972894627433701428),(10,828759099600830600),(11,14631420108),(12,8855477608954795319428),(13,8523620412),(14,139103322218702),(15,76473007717344430653481012),(16,77380587593330983593279700),(17,1108012517094465743),(18,9335137994716412035158),(19,1139543211977130070),(21,16980287575),(22,1040455223410622626),(23,139649050722388),(24,16912982191),(25,132506184319063),(27,139103322161239),(28,4161183751),(29,982956431121395484359301439494),(30,69827176079407),(31,15033172055),(32,1135039063399170237),(33,14905541226988271280160),(34,56221839806624736249700404),(35,16979255381),(36,126455515504777),(38,604180029024783564175888056373),(40,633902378470275652668515172404),(41,1122439),(42,1122437),(43,1108018014988288175),(44,626470506440724837014913581108),(45,1085494519158989007),(46,101166882259080),(47,69827377512501),(48,1031441974760751156),(49,15369281588),(50,1098979475155214388),(51,9076798003793396162695),(52,633901471333094497890808266959),(53,138552693194805),(54,138552692973661),(55,1148541615004549206),(56,53332153114692),(57,1085494519158644788),(58,1144053407936053374),(59,1144039664710770773),(61,37782510959200007927332896),(62,1148544363917959383),(63,9798992004),(64,101166211170440),(65,7969714098256210960437),(66,32988906004525),(67,16980410582),(69,68725987008565),(70,1085492869623136465),(71,1153061709319880919),(72,414377898989232148),(73,1040450275608510599),(75,9408924972111030304974),(76,1130525566757953671),(77,10000425012),(79,8523538485),(80,103366442131508),(82,14295408692),(83,53332018831392),(85,391849455491915823),(87,563003285909815328),(89,132503634845858),(90,1237124),(93,8523825262),(95,140202162667718),(99,8389042212),(101,9408979020803176939572),(103,1148557009375387855),(104,138552828133500),(105,9335137995816192155860),(106,16980508759),(108,120960709206068),(109,596759038729724023150615363636),(110,8449491592452016078900),(111,68726724927508),(112,1144038014773264510),(113,9408870925615893160022),(114,9445746394417134674080),(115,563009333559468052),(116,1148548762098712766),(117,8449491581454282096700),(120,126458938441940),(122,5192905997880718358037614736834726),(123,16174686381),(125,11611185204),(126,1351733),(128,16980426966),(129,1148549861476131020),(131,16174686383),(132,12416589991),(133,1035929080371937414),(134,135255031472341),(136,9445746397715736666272),(137,14499703850166802300972),(138,11745419399),(139,15369347237),(140,15503581351),(141,127008962683013),(142,1515572),(144,101166882275492),(145,1031442526463107124),(146,9408924972110761820336),(147,1085468676877222024),(149,8322211925),(153,9445872500154771898583),(155,74357940935334443680751763),(156,6510313552),(157,8389492795),(158,9408979020804250681396),(162,16912449588),(166,1806001728584532012),(167,950360687451996212),(169,77380144857956366622785709),(170,15101255878),(175,102266259734690),(178,68727664525357),(179,118761685901510),(180,851249055560015940),(181,9445818459157326856356),(183,9445872477611964604468),(188,9445872508951535780027),(191,8449622214436684669076),(193,604183957996704776819896918068),(194,77078282337941328869294242),(197,1315084629853904900),(198,9445881521099398504670),(199,42207978933214619937091176740145127430),(205,6510190624),(212,17114521813),(214,12550823988),(223,846777896022474804),(224,9002857885867223318580),(226,9002839868169239298100),(227,1035947775090065607),(229,16980549684),(230,16443416628),(231,16443547700),(233,69827377856572),(238,139100906020916),(243,53332622827552),(245,1062976521022120100),(251,1040401339421220926),(252,499942443484299308),(254,1148544913740849359),(257,972894631594852404),(263,8523726907),(270,1148555359436914863),(272,1139543211977056432),(278,1139514621251829812),(279,1648387288914878542),(287,1022420481855488052),(288,1139543212379906212),(290,1022418281489924148),(299,9113723013287768260660),(302,633902378470167534938625310772),(303,9372085527150213128245),(308,696373),(311,1153061708313092311),(315,6510256181),(316,932334193106534532),(317,1112490274037334068),(318,1148550411634647238),(323,127008694264015),(324,572025879266869310),(345,1148550411634614491),(346,17114325164),(364,14757823148216879308818),(407,8523317296),(410,69825498669088),(471,1148550411634647206),(476,129757741613220),(493,77380661380308377741394082),(496,9408979023553701355727),(506,9408974517204422500559),(536,563009333223923780),(593,1153061708313116862),(594,1139536614974398628),(601,77078319285472674971369662),(603,53332622876704),(606,414377898519330836),(611,6510067772),(614,9445881516149381390512),(618,3252323),(628,1783483730447679532),(629,14942340130748496445506),(632,1148557009375518910),(634,14647120165776485146642),(638,8389115936),(640,9076770979996205965462),(643,125358956986572),(655,567041827846159105529970335794),(674,9445818464106740195533),(685,68726725189692),(688,549710667369995814319500083332),(727,131956026753228),(734,53332018855968),(770,140200551743650),(779,8389304373),(794,1139543212245663908),(797,69827377872958),(804,9003042556543971393685),(820,11879587902),(826,9445881522749001547998),(831,4161183782),(833,8523259942),(836,1153054011731607725),(837,1148555905367113890),(839,74357940935341591244529842),(841,8523849822),(845,563000536661000252),(849,122602056810528),(857,1148553160883421371),(859,8523849781),(860,11879309437),(869,9445746394417134698656),(871,139648111247486),(876,8523849813),(878,9335151509363249086587),(879,9002984002601856114836),(891,68725651120160),(911,77380661402830224773333190),(912,122408425186410819356295234),(913,119688342092277903713206338),(924,131407076188294),(932,69827377766487),(949,8389042196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2706102,get4 s2706102 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2706102 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x612054c0630771 0x2b61fe81250d12 0x7aa022c0450241 0x1fa066c11707ce) (w 0x174206bc05300aa 0x1ce418640ff807e 0x1284251843d0132 0x2c065409988ae)) (q (w 0x6fc11e8168820b 0x2a206ec06301ba 0x18208bc3df047a 0x11c134811d020a) (w 0x45c17840478bda 0x47406e808901ce 0x11c2ff833d001a 0x5a023c5fd0bda))) (q (q (w 0xd0c05740dd80a2 0x1734079859b015f 0x178402385c481cf 0x18608e8060808f) (w 0x32c0a241058ba6 0x32e13485fd0016 0x5c08880ed09f9 0x1f404c80690416)) (q (w 0xdfc2fe84ad063a 0x1a60658475008e 0x5ac00b82bf0999 0x41203ec4ad00c6) (w 0x11c1348069000a 0xe242d740478b8a 0x26607d812680d3 0x3aa065c1fb0ab5)))) (q (q (q (w 0x3ae0fd869b047a 0x13e040804f0215 0x7f412a8441017d 0x23e254808e817f) (w 0x2b40fe82c5002d 0x12b41bf818d0876 0x2c406b40ed8566 0x192424181be8163)) (q (w 0x72c1d88063076e 0xa6402081be8223 0x73c1db83bb0c92 0x10c2020c3b100c6) (w 0xedc1dd83df047a 0x45e1d88063039e 0x12a4028826f002d 0x6b40e24051819e))) (q (q (w 0x73c02b864902be 0x2c1d8807300c6 0x1294034825c819f 0x18c08881fd0c92) (w 0x702034c1cb0762 0x1a42f94111835a 0x11c134811d028a 0x11c08b85f280d3)) (q (w 0x1a6034833d04d2 0x179a08fc347022d 0x115438f406980d2 0xff40288144824b) (w 0x10ec10e412788aa 0x1ea096c45500ae 0x2f41ce81bf03ca 0x11402a856101e6))))) (q (q (q (q (w 0x2cc0af80fb0132 0xe4c05f86b3025a 0xcf4001811d016e 0x2c093845507fa) (w 0x1ee023806904d2 0xff4028811f0bd1 0x2c023845504d2 0x14603d80690bbe)) (q (w 0x144134812b0209 0x1c4131813880d3 0xcf408b85d3067a 0x1a4023805104d2) (w 0xb2028c05101fe 0x9a4023800b023a 0x14400285d900a2 0x12b41f080dc805b))) (q (q (w 0x1f408480ce80d3 0x1c61598455075e 0xb1420a83df0195 0x1c41fa8017095a) (w 0xacc076806901a2 0x1154005802d07fa 0xb60288269008e 0x23c07340518b96)) (q (w 0x14401685c107fa 0x4a407a4069808e 0xe541c6867f01ee 0x13c433a820b0c0a) (w 0x1c61fe84550952 0x2c038808b0b99 0x16fc02885c1008e 0x54a034c02d00d2)))) (q (q (q (w 0x1acc1ed81250166 0xacc1fe8455070e 0x1a40288071895a 0x142034c00b008e) (w 0x2c0238069027a 0x1c401685c101ce 0xb6005804700a2 0x5a023c1ad0d1d)) (q (w 0xff425682b30a8a 0x1a60d4802c80a3 0x13203dc34f002d 0x3cc057407d83ea) (w 0x3a402b868a811f 0x26600583fd0966 0x1b7a051c0a300fd 0x73416d831b014a))) (q (q (w 0x1a413b85ce815f 0x12f40c58090817b 0xe6401d8001012a 0x13ac39184dd0b7a) (w 0xd9c1b680a70006 0xf4405d4001817a 0x2f4000803b87aa 0x7cc00d4001896e)) (q (w 0x403485cf0037 0x3f4120400181e6 0x256005815e8123 0x9e2053c00b0459) (w 0x2c05940bb8016 0x11600580448167 0x1c2056c00b0159 0x2e4280400b8016)))))) (q (q (q (q (q (w 0x3940e340718176 0x2ee07c81550d96 0x126090804900b9 0x28a05ec3df03d5) (w 0x2f40e9409d813a 0x2f608085fe8147 0x184205fc6170b9d 0x32e18180e10056)) (q (w 0x3762e080010b7d 0x38630080690ba9 0x8625780d30041 0x39630880690bb5) (w 0x13d416c826b045d 0x174403485ea81cf 0x1c840f384ea81d3 0x3b6079819b066a))) (q (q (w 0x1354213807901cd 0x2540ec84e9029a 0xcba03cc2e7019a 0x1ea042c1f1010a) (w 0x1a42e9407b86ae 0x183a07ac5f701cf 0x173a07bc5d900d2 0x17c2ee40fb805a)) (q (w 0x3fc01385da81fb 0x41622c810c8203 0x19a41d641098ba6 0x5c162810d8442) (w 0x4cc1098287003a 0x170c30b85f5095e 0x17dc2f9831d0212 0x17b42ef85d300d2)))) (q (q (q (w 0x6d408780a28213 0x632051c1a503ea 0x1bc15f80ad815a 0x177404b84ad01c6) (w 0xb407e406f8146 0x3fc2ec810100de 0x4da037c1090006 0x24c04e807f02fe)) (q (w 0x46c06682db012a 0x15c02d831d089e 0x2fa049c4590762 0x27603480930d6e) (w 0xc04e805f01ed 0x15c03c876a80bf 0x144c0d284590762 0x4422e803d0226))) (q (q (w 0x372008c5e301d2 0x17c2f380110c2e 0x1aa008c06f0212 0x83a010c0930042) (w 0x4a40c783c307f2 0x84c04286830072 0xec4010860301ee 0x17a2010c45900d2)) (q (w 0x4401085e70122 0x1f2008c10900de 0xc7422782db08ba 0x8430b85c48043) (w 0x12bc09980ba8043 0x17f418e80210bfe 0x442f080e10baa 0xe0c05640118212))))) (q (q (q (q (w 0x1adc2fa4021857e 0x34201cc0110056 0xc0c01ec6b704be 0xe601c84930022) (w 0xfc01c800b0bed 0x42005c5f30022 0x840284039813e 0xb7c06b4021895a)) (q (w 0x3e436782fb0182 0x37c23e80890666 0xbc0fa81eb07be 0x113c00280210196) (w 0xb2a010c31f0236 0xccc1d280830046 0x11f408180f9016a 0x1dac1ef82430112))) (q (q (w 0x31c08781eb0776 0x183c306845503ea 0x46c227802b0762 0xfc0058021063e) (w 0x173a005c0390022 0x14005802d007a 0x2e0088303007e 0x1bdc00340218bda)) (q (w 0x134199846101de 0x35c29982df05f6 0x3e405a80c10106 0x147c0148089048e) (w 0x69406380ab0ed6 0xc0fa8021089e 0x3c418f80bd0bf2 0x4401f83030016)))) (q (q (q (w 0x2e045860c800f 0x33415782b50131 0x2c22a827d012e 0xc0c1cb808b0c22) (w 0x1a005c02b000e 0x2c2fa80118116 0xc047400b8056 0x3da011c0070043)) (q (w 0x6940da810f0482 0x2c01180e503e6 0x1a005c00b01ea 0x2e005801b8036) (w 0x1d242e7800d00ed 0x1772006c02d072e 0x1c016800d0d6e 0x9042e9400d8016))) (q (q (w 0x7dc06e800f021e 0x3406880750426 0x2c0038397005a 0x34406a85d8801f) (w 0x4005800f001a 0x17fa000c00b000e 0x1c01580010116 0x2f435b800101c2)) (q (w 0x4405e40078002 0x9a42df400b8002 0x1802003c0070016 0x1c03480010036) (w 0x1e12a81668003 0x474009827b00e1 0xb6c18d80a500c6 0x1ec005c0010246))))))) (q (q (q (q (q (w 0x36000814501b2 0x340a2802b00c1 0x4023400d8002 0x40ee8178801f) (w 0x1fc19280668023 0x48c13d8065002e 0x474005831b01b2 0x4030400b814a)) (q (w 0x18c0e7800a8027 0x2e00080af0002 0x14c00a804b0189 0x824123816d00fe) (w 0x7140328203035a 0x47418f81bf029e 0x3423a81cf014a 0x3fa00ac00100c6))) (q (q (w 0x3400580150042 0x36000811c8017 0x41c022809b00fd 0x91405381dd006a) (w 0xf8c31a80a9047e 0xc5a00ac00100c6 0x71432484410d46 0x13c05980f3035a)) (q (w 0x73c02980b900ba 0x18c12b80cf0686 0x42a00dc0010016 0x173a010c07f00aa) (w 0x6c010402381d6 0x73c0328257019e 0x51400080630016 0x4009800d002a)))) (q (q (q (w 0x29c08880948027 0x174040816f022a 0x29a00dc00100a6 0x15405080810232) (w 0x19400d807f0042 0x73c0a2801b8002 0x4c258800d00c6 0x17f2010c001072e)) (q (w 0x400584750082 0xb4009800d0042 0x1d2401140138016 0x3400a814500da) (w 0x4c005802d00c6 0x6c06840158002 0x18c181800b039e 0x183c3a48001023a))) (q (q (w 0x54258800b005a 0x2c0168013072e 0x73c0c181be8027 0x9a00ac0010016) (w 0x2542008059006e 0x2c0a284af0022 0xa24008c00100e6 0x170407d82130b8a)) (q (w 0xc00585c70b96 0x40e7401b8026 0x8e00080a68043 0x7a013c00104ad) (w 0x4052401f8002 0xbe00080da8053 0x1ca01ac0010289 0x403140378002))))) (q (q (q (q (w 0xf600080588073 0x33a020c0010081 0x8c36e40018002 0x34c1fc8401092e) (w 0x2c01083e3007a 0x3c0bb80948047 0xf9409d801703f2 0xfe4152802f07be)) (q (w 0x117431d869302ca 0x3a41098023006a 0xec401b805b08b2 0x17842f380ff0066) (w 0x3e009800b0042 0xc7409980110175 0x4ac0128035095e 0x1ae40244011806a))) (q (q (w 0x5400080310c02 0x2c01c800d004e 0x44005802d08ea 0x62000c01b001e) (w 0x2dc1c08009003e 0x1c22c831d0762 0x3c00285d9063a 0x1e00085fd0036)) (q (w 0x1c005800d0081 0x3a2000c0010bfa 0x10c2634007807e 0xec10980f301da) (w 0x2600085df0006 0x2e00080870be9 0x74283808d0219 0x12bc18e82870266)))) (q (q (w 0x2410985ed0002 0x17d400085d30be6 0xc0c005400f8002 0x1b642e1400b801e) (w 0x17b40008009020a 0x2e00085d30016 0x3e06180b10191 0x2418f800d01f2)) (q (w 0x2400285c30052 0x3a002c0010016 0x3407c831f0052 0x400285f68013) (w 0x600080e70017 0x23c00380090059 0x401580350006 0x2800b005a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h32 h36 h44 h52 h58 h60 h64 h76 h79 h91 h96 h100 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u52 (R u36 Z2655 36) 52) 60)
  have u50 := (R u60 (R u52 (R u36 Z2661 36) 52) 60)
  have u56 := (R u60 (R u52 (R u36 Z2664 36) 52) 60)
  have u20 := (R u60 (R u52 (R u36 Z2667 36) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2706102 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u14 Z1519 14),Z2839,(R Z4153 u51 51)⟩,⟨(R u65 Z440 65),(R u101 Z1901 101),Z3198,(R u65 Z440 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2169,Z3703,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1142 21),(R u79 Z2415 79),(R Z4033 u20 20),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z32 65),(R u32 Z1609 32),(R u57 Z2924 57),(R u65 Z32 65)⟩,⟨(R u76 Z499 76),(R u37 Z1960 37),Z3260,(R u76 Z499 76)⟩,⟨Z929,(R u37 Z2278 37),Z3870,Z929⟩,⟨Z1227,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4084,Z1227⟩⟩,⟨⟨(R u65 Z115 65),(R u36 Z1727 36),(R u121 Z2942 121),(R u65 Z115 65)⟩,⟨(R u76 Z613 76),Z2046,Z3325,(R u76 Z613 76)⟩,⟨Z1036,(R u14 Z2344 14),Z3990,Z1036⟩,⟨Z1336,(R Z2641 u116 116),Z4115,Z1336⟩⟩,⟨⟨(R u79 Z331 79),(R u52 (R u36 Z1824 36) 52),(R u57 Z3112 57),(R u79 Z331 79)⟩,⟨(R u79 Z768 79),(R u121 Z2102 121),Z3501,(R u79 Z768 79)⟩,⟨(R u21 Z1077 21),(R Z2381 u78 78),Z4013,(R u21 Z1077 21)⟩,⟨(R u85 Z1482 85),(R (R Z2776 u50 50) u56 56),(R Z4134 u51 51),(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R (R Z1550 u78 78) u96 96),Z2849,Z4159⟩,⟨Z459,(R u37 Z1907 37),Z3206,Z459⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3769,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1166 85),Z2420,Z4040,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u121 Z2930 121),(R u1 Z43 1)⟩,⟨Z512,(R u101 Z1986 101),Z3292,Z512⟩,⟨Z936,(R u101 Z2311 101),Z3901,Z936⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2485,(R Z4088 u50 50),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1760 u100 100),(R u121 Z2977 121),(R u65 Z127 65)⟩,⟨(R u76 Z617 76),(R Z2058 u100 100),Z3378,(R u76 Z617 76)⟩,⟨(R Z1040 u116 116),(R u14 Z2349 14),Z3996,(R Z1040 u116 116)⟩,⟨Z1340,(R Z2645 u116 116),Z4119,Z1340⟩⟩,⟨⟨Z369,(R u37 Z1878 37),(R u121 Z3132 121),Z369⟩,⟨(R u79 Z775 79),Z2135,Z3521,(R u79 Z775 79)⟩,⟨(R u21 Z1085 21),Z2387,(R Z4017 u20 20),(R u21 Z1085 21)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z2793,Z4139,(R u32 (R u14 Z1503 14) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 (R u27 Z1558 27) 32),Z2889,Z4167⟩,⟨(R u14 Z476 14),(R u101 Z1932 101),Z3210,(R u14 Z476 14)⟩,⟨Z900,Z2219,Z3816,Z900⟩,⟨(R u85 Z1171 85),(R u79 Z2426 79),Z4044,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u37 (R u1 Z1677 1) 37),(R u121 Z2934 121),(R u65 Z65 65)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u101 Z1996 101),(R (R Z3315 u96 96) u124 124),(R u79 (R u76 Z539 76) 79)⟩,⟨Z972,Z2325,(R Z3910 u50 50),Z972⟩,⟨(R u121 Z1280 121),(R u121 Z2516 121),Z4092,(R u121 Z1280 121)⟩⟩,⟨⟨Z141,(R u36 Z1774 36),(R u121 Z2981 121),Z141⟩,⟨(R u79 Z660 79),(R u57 Z2070 57),Z3425,(R u79 Z660 79)⟩,⟨(R u85 Z1061 85),Z2366,Z4000,(R u85 Z1061 85)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u37 (R u21 Z2716 21) 37),Z4124,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z404,(R u101 Z1889 101),(R u121 Z3144 121),Z404⟩,⟨(R u14 Z792 14),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3613,(R u14 Z792 14)⟩,⟨(R u85 Z1107 85),Z2399,(R Z4024 u20 20),(R u85 Z1107 85)⟩,⟨(R u32 Z1511 32),Z2797,(R Z4143 u50 50),(R u32 Z1511 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u27 Z1571 27),(R Z2908 u116 116),(R u65 Z25 65)⟩,⟨(R Z483 u12 12),(R u101 Z1937 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z483 u12 12)⟩,⟨Z923,Z2250,Z3854,Z923⟩,⟨Z1215,Z2437,Z4049,Z1215⟩⟩,⟨⟨Z88,(R u101 (R u65 Z1703 65) 101),(R u121 Z2938 121),Z88⟩,⟨(R u76 Z547 76),(R u36 Z2016 36),Z3319,(R u76 Z547 76)⟩,⟨Z1016,(R u14 Z2339 14),(R Z3982 u20 20),Z1016⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2590 u116 116),Z4100,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u14 Z261 14),Z1811,(R u121 Z3039 121),(R u14 Z261 14)⟩,⟨(R u14 Z690 14),Z2086,Z3489,(R u14 Z690 14)⟩,⟨(R u85 Z1068 85),(R Z2377 u78 78),(R Z4004 u51 51),(R u85 Z1068 85)⟩,⟨Z1447,(R u101 (R u85 Z2742 85) 101),(R Z4129 u56 56),Z1447⟩⟩,⟨⟨(R u1 Z415 1),(R u101 Z1894 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u1 Z415 1)⟩,⟨(R u79 (R u76 Z810 76) 79),Z2165,Z3666,(R u79 (R u76 Z810 76) 79)⟩,⟨(R u21 Z1130 21),Z2411,(R Z4028 u20 20),(R u21 Z1130 21)⟩,⟨(R u32 Z1515 32),Z2806,(R Z4148 u51 51),(R u32 Z1515 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1533,Z2840,(R Z4154 u56 56)⟩,⟨(R u65 Z446 65),(R u101 (R Z1904 u69 69) 101),Z3199,(R u65 Z446 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2170,Z3755,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1144 21),Z2416,Z4036,(R u21 Z1144 21)⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u57 Z2925 57),(R (R u65 Z34 65) u69 69)⟩,⟨(R u76 Z500 76),(R u37 Z1970 37),Z3261,(R u76 Z500 76)⟩,⟨Z930,(R u37 Z2287 37),Z3871,Z930⟩,⟨Z1235,Z2482,Z4085,Z1235⟩⟩,⟨⟨(R u65 Z116 65),Z1755,(R u121 Z2943 121),(R u65 Z116 65)⟩,⟨(R u76 Z614 76),Z2047,Z3327,(R u76 Z614 76)⟩,⟨(R Z1037 u116 116),(R u14 Z2345 14),Z3991,(R Z1037 u116 116)⟩,⟨Z1337,(R Z2642 u116 116),(R Z4116 u50 50),Z1337⟩⟩,⟨⟨(R u79 Z334 79),(R u52 (R u36 Z1830 36) 52),(R u57 Z3117 57),(R u79 Z334 79)⟩,⟨(R u79 Z772 79),(R u121 Z2106 121),Z3506,(R u79 Z772 79)⟩,⟨(R u21 Z1078 21),Z2382,Z4014,(R u21 Z1078 21)⟩,⟨(R u85 Z1487 85),Z2790,Z4135,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1553,Z2850,Z4161⟩,⟨(R u14 Z465 14),(R u37 Z1908 37),Z3207,(R u14 Z465 14)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3773,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1168 85),(R u79 Z2421 79),Z4041,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z62 65),Z1659,(R u121 Z2931 121),(R u65 Z62 65)⟩,⟨(R u27 Z528 27),(R u101 Z1987 101),Z3293,(R u27 Z528 27)⟩,⟨(R (R Z959 u20 20) u51 51),(R u101 Z2316 101),Z3904,(R (R Z959 u20 20) u51 51)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2486,(R Z4089 u51 51),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1761 u100 100),(R u121 Z2978 121),(R u65 Z128 65)⟩,⟨Z618,(R Z2060 u100 100),Z3412,Z618⟩,⟨(R Z1041 u116 116),Z2356,Z3997,(R Z1041 u116 116)⟩,⟨(R u27 Z1353 27),Z2646,(R Z4120 u56 56),(R u27 Z1353 27)⟩⟩,⟨⟨Z386,(R u37 Z1879 37),(R u121 Z3137 121),Z386⟩,⟨(R u79 Z776 79),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3522,(R u79 Z776 79)⟩,⟨(R u85 Z1103 85),Z2388,(R Z4020 u20 20),(R u85 Z1103 85)⟩,⟨(R u32 Z1504 32),Z2794,Z4140,(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 (R u27 Z1560 27) 32),Z2899,(R u65 Z21 65)⟩,⟨(R u14 Z477 14),(R u101 Z1933 101),Z3211,(R u14 Z477 14)⟩,⟨(R (R Z906 u20 20) u50 50),Z2220,Z3820,(R (R Z906 u20 20) u50 50)⟩,⟨Z1182,(R u79 Z2427 79),Z4045,Z1182⟩⟩,⟨⟨(R u65 Z69 65),(R u37 (R u1 Z1678 1) 37),(R u121 Z2935 121),(R u65 Z69 65)⟩,⟨(R u76 Z542 76),(R u101 Z1997 101),(R (R Z3316 u96 96) u124 124),(R u76 Z542 76)⟩,⟨Z981,Z2329,(R Z3911 u51 51),Z981⟩,⟨Z1288,Z2586,(R Z4095 u56 56),Z1288⟩⟩,⟨⟨(R u76 Z175 76),(R Z1791 u51 51),(R u121 Z2982 121),(R u76 Z175 76)⟩,⟨(R (R Z669 u69 69) u78 78),(R u57 Z2074 57),Z3427,(R (R Z669 u69 69) u78 78)⟩,⟨(R u85 Z1064 85),Z2367,(R Z4001 u50 50),(R u85 Z1064 85)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u37 (R u21 Z2719 21) 37),(R Z4125 u50 50),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z405,(R u101 Z1890 101),(R u121 Z3150 121),Z405⟩,⟨(R u32 (R u14 Z793 14) 32),Z2154,Z3644,(R u32 (R u14 Z793 14) 32)⟩,⟨(R u85 Z1109 85),(R Z2406 u15 15),(R Z4025 u20 20),(R u85 Z1109 85)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z2802,(R (R Z4144 u50 50) u56 56),(R u32 (R u14 Z1512 14) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u79 Z1595 79),Z2909,(R u65 Z26 65)⟩,⟨(R u76 Z488 76),(R u101 Z1938 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u76 Z488 76)⟩,⟨Z924,(R u76 Z2253 76),Z3865,Z924⟩,⟨Z1218,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4081,Z1218⟩⟩,⟨⟨(R u1 Z90 1),(R u101 (R u65 Z1704 65) 101),(R u121 Z2939 121),(R u1 Z90 1)⟩,⟨(R u79 Z551 79),(R u36 Z2022 36),Z3321,(R u79 Z551 79)⟩,⟨Z1017,Z2340,Z3983,Z1017⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2591 u116 116),Z4101,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1813 u100 100),Z3105,(R Z270 u5 5)⟩,⟨(R (R u14 Z692 14) u142 142),(R u121 Z2093 121),Z3491,(R (R u14 Z692 14) u142 142)⟩,⟨(R u85 Z1069 85),(R Z2378 u78 78),Z4008,(R u85 Z1069 85)⟩,⟨(R u21 Z1456 21),(R u101 (R u85 Z2745 85) 101),Z4131,(R u21 Z1456 21)⟩⟩,⟨⟨(R u1 Z420 1),(R u101 Z1895 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u1 Z420 1)⟩,⟨(R u76 Z821 76),Z2166,Z3668,(R u76 Z821 76)⟩,⟨(R u21 Z1131 21),(R u79 Z2412 79),(R Z4029 u20 20),(R u21 Z1131 21)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R (R Z2829 u51 51) u56 56),(R Z4149 u51 51),(R u32 (R u14 Z1516 14) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1544,Z2841,(R Z4155 u56 56)⟩,⟨(R u65 Z450 65),Z1905,Z3204,(R u65 Z450 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3756,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1156 85),(R u79 Z2417 79),Z4037,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z36 1),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u57 Z2928 57),(R u1 Z36 1)⟩,⟨(R u76 Z501 76),(R u37 Z1972 37),Z3262,(R u76 Z501 76)⟩,⟨Z933,(R u101 Z2304 101),Z3898,Z933⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2483,Z4086,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u65 Z117 65),Z1757,(R u121 Z2944 121),(R u65 Z117 65)⟩,⟨(R u76 Z615 76),Z2051,Z3328,(R u76 Z615 76)⟩,⟨(R Z1038 u116 116),Z2346,Z3992,(R Z1038 u116 116)⟩,⟨Z1338,(R Z2643 u116 116),(R Z4117 u51 51),Z1338⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u57 Z3118 57),(R u79 Z335 79)⟩,⟨(R u79 Z773 79),(R u121 Z2109 121),Z3517,(R u79 Z773 79)⟩,⟨(R u21 Z1080 21),Z2383,Z4015,(R u21 Z1080 21)⟩,⟨Z1500,Z2791,Z4136,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u32 (R u27 Z1554 27) 32),Z2851,(R Z4163 u56 56)⟩,⟨(R u14 Z466 14),(R u37 Z1911 37),Z3208,(R u14 Z466 14)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2217,Z3774,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1169 85),(R u79 Z2424 79),(R Z4042 u50 50),(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z63 65),(R u37 (R u1 Z1666 1) 37),(R u121 Z2932 121),(R u65 Z63 65)⟩,⟨(R u27 Z532 27),(R u101 Z1988 101),Z3298,(R u27 Z532 27)⟩,⟨Z968,(R u101 Z2320 101),Z3908,Z968⟩,⟨(R u121 Z1268 121),Z2487,(R Z4090 u51 51),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z129 65),Z1765,(R u121 Z2979 121),(R u65 Z129 65)⟩,⟨(R (R Z644 u5 5) u15 15),Z2064,Z3417,(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2358,Z3998,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2700,Z4122,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z400,(R u37 Z1882 37),(R u121 Z3138 121),Z400⟩,⟨Z777,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3524,Z777⟩,⟨(R u85 Z1104 85),Z2390,(R Z4021 u20 20),(R u85 Z1104 85)⟩,⟨Z1507,Z2795,(R (R Z4141 u50 50) u51 51),Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1562 32),(R Z2906 u116 116),(R u65 Z22 65)⟩,⟨(R u14 Z478 14),(R u101 Z1934 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u14 Z478 14)⟩,⟨Z920,Z2221,Z3823,Z920⟩,⟨(R u32 Z1196 32),(R u79 Z2428 79),(R Z4046 u56 56),(R u32 Z1196 32)⟩⟩,⟨⟨(R u65 Z70 65),(R u101 (R u65 Z1692 65) 101),(R u121 Z2936 121),(R u65 Z70 65)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u101 Z1998 101),Z3317,(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z983 u91 91),(R u14 Z2333 14),Z3917,(R Z983 u91 91)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2588 u116 116),(R Z4096 u56 56),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 Z181 76),Z1808,(R u121 Z3036 121),(R u76 Z181 76)⟩,⟨(R u14 Z683 14),(R u57 Z2076 57),Z3430,(R u14 Z683 14)⟩,⟨(R u85 Z1065 85),Z2369,(R Z4002 u50 50),(R u85 Z1065 85)⟩,⟨(R u76 Z1434 76),(R u37 (R u21 Z2720 21) 37),(R Z4126 u51 51),(R u76 Z1434 76)⟩⟩,⟨⟨Z406,(R u101 Z1891 101),Z3158,Z406⟩,⟨(R u32 Z797 32),Z2158,Z3663,(R u32 Z797 32)⟩,⟨(R u85 Z1111 85),(R Z2408 u15 15),(R (R Z4026 u20 20) u50 50),(R u85 Z1111 85)⟩,⟨(R u32 Z1513 32),Z2803,(R Z4146 u50 50),(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u79 Z1599 79),(R Z2910 u116 116),(R u65 Z27 65)⟩,⟨(R u76 Z489 76),(R u101 Z1939 101),Z3258,(R u76 Z489 76)⟩,⟨Z925,(R u76 Z2256 76),Z3866,Z925⟩,⟨Z1220,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4082,Z1220⟩⟩,⟨⟨(R u1 Z102 1),Z1712,(R u121 Z2940 121),(R u1 Z102 1)⟩,⟨(R u76 Z606 76),(R u36 Z2029 36),Z3322,(R u76 Z606 76)⟩,⟨Z1018,Z2341,Z3984,Z1018⟩,⟨Z1319,Z2592,Z4102,Z1319⟩⟩,⟨⟨Z286,(R Z1814 u100 100),(R u57 Z3106 57),Z286⟩,⟨(R (R u14 Z693 14) u142 142),(R u121 Z2096 121),Z3495,(R (R u14 Z693 14) u142 142)⟩,⟨(R u85 Z1073 85),(R Z2379 u78 78),(R Z4009 u56 56),(R u85 Z1073 85)⟩,⟨(R u85 Z1475 85),(R u101 (R u85 Z2746 85) 101),Z4132,(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1896 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z434 65)⟩,⟨Z830,Z2167,Z3670,Z830⟩,⟨(R u21 Z1133 21),Z2413,(R (R Z4030 u20 20) u56 56),(R u21 Z1133 21)⟩,⟨(R u14 Z1517 14),Z2837,(R (R Z4150 u51 51) u56 56),(R u14 Z1517 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z1547 u78 78) u96 96),Z2842,Z4158⟩,⟨Z455,(R u37 Z1906 37),Z3205,Z455⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3757,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1157 85),(R u79 Z2418 79),Z4039,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z37 1),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u1 Z37 1)⟩,⟨Z505,(R u101 Z1985 101),Z3263,Z505⟩,⟨Z934,(R u101 Z2310 101),(R Z3900 u20 20),Z934⟩,⟨(R u57 Z1242 57),Z2484,(R Z4087 u50 50),(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z118 65),Z1758,(R u121 Z2945 121),(R u65 Z118 65)⟩,⟨(R u76 Z616 76),Z2057,Z3372,(R u76 Z616 76)⟩,⟨(R Z1039 u116 116),(R u14 Z2348 14),Z3995,(R Z1039 u116 116)⟩,⟨Z1339,(R Z2644 u116 116),Z4118,Z1339⟩⟩,⟨⟨(R Z349 u69 69),(R u37 Z1874 37),Z3129,(R Z349 u69 69)⟩,⟨(R u79 Z774 79),Z2117,Z3519,(R u79 Z774 79)⟩,⟨(R u21 Z1083 21),Z2385,Z4016,(R u21 Z1083 21)⟩,⟨(R u32 Z1501 32),Z2792,(R Z4137 u56 56),(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1557 32),Z2856,(R Z4164 u56 56)⟩,⟨Z469,(R u37 Z1913 37),Z3209,Z469⟩,⟨Z883,Z2218,Z3810,Z883⟩,⟨(R u85 Z1170 85),Z2425,(R Z4043 u51 51),(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u37 (R u1 Z1672 1) 37),(R u121 Z2933 121),(R u65 Z64 65)⟩,⟨(R (R Z534 u12 12) u15 15),(R u101 Z1995 101),Z3304,(R (R Z534 u12 12) u15 15)⟩,⟨Z969,(R u101 Z2322 101),Z3909,Z969⟩,⟨(R u121 Z1271 121),(R (R Z2511 u50 50) u51 51),Z4091,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z130 65),(R u36 Z1770 36),(R u121 Z2980 121),(R u65 Z130 65)⟩,⟨(R u79 Z657 79),(R u57 Z2067 57),Z3424,(R u79 Z657 79)⟩,⟨(R u85 Z1060 85),Z2361,Z3999,(R u85 Z1060 85)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u37 (R u21 Z2710 21) 37),Z4123,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z403,(R u37 (R Z1888 u5 5) 37),(R u121 Z3143 121),Z403⟩,⟨(R u32 (R u14 Z791 14) 32),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3525,(R u32 (R u14 Z791 14) 32)⟩,⟨(R u85 Z1106 85),Z2394,(R Z4023 u20 20),(R u85 Z1106 85)⟩,⟨(R u14 Z1510 14),Z2796,(R Z4142 u50 50),(R u14 Z1510 14)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u27 Z1566 27),(R Z2907 u116 116),(R u65 Z23 65)⟩,⟨Z479,(R u101 Z1936 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z479⟩,⟨Z922,Z2222,Z3825,Z922⟩,⟨Z1214,Z2435,Z4048,Z1214⟩⟩,⟨⟨(R u65 Z71 65),(R u101 (R u65 Z1698 65) 101),(R u121 Z2937 121),(R u65 Z71 65)⟩,⟨(R u79 (R u76 Z545 76) 79),Z2011,Z3318,(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z988 u91 91),Z2335,(R Z3981 u20 20),(R Z988 u91 91)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2589 u116 116),Z4099,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 Z184 76),Z1810,(R u121 Z3037 121),(R u76 Z184 76)⟩,⟨(R u14 Z684 14),(R u57 Z2080 57),Z3446,(R u14 Z684 14)⟩,⟨(R u85 Z1066 85),Z2372,(R Z4003 u51 51),(R u85 Z1066 85)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R u101 (R u85 Z2736 85) 101),Z4128,(R (R (R Z1442 u91 91) u96 96) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1892 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z408 1)⟩,⟨(R u79 (R u76 Z808 76) 79),Z2164,Z3665,(R u79 (R u76 Z808 76) 79)⟩,⟨Z1129,Z2409,(R (R Z4027 u20 20) u51 51),Z1129⟩,⟨(R u32 (R u14 Z1514 14) 32),Z2804,(R Z4147 u50 50),(R u32 (R u14 Z1514 14) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1601 u91 91) u96 96),(R Z2911 u116 116),(R u65 Z31 65)⟩,⟨Z495,Z1958,Z3259,Z495⟩,⟨Z927,(R u76 Z2262 76),Z3868,Z927⟩,⟨Z1221,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4083,Z1221⟩⟩,⟨⟨(R u1 Z104 1),(R u36 Z1723 36),(R u121 Z2941 121),(R u1 Z104 1)⟩,⟨(R u76 Z612 76),Z2045,Z3323,(R u76 Z612 76)⟩,⟨Z1020,(R u14 Z2342 14),Z3989,Z1020⟩,⟨Z1335,(R Z2593 u116 116),Z4114,Z1335⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u52 (R u36 Z1821 36) 52),(R u57 Z3111 57),(R (R Z298 u69 69) u78 78)⟩,⟨(R (R u14 Z695 14) u142 142),(R u121 Z2100 121),Z3500,(R (R u14 Z695 14) u142 142)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2380 u78 78),(R Z4010 u56 56),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u85 Z1481 85),Z2753,(R Z4133 u50 50),(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1898 101),Z3197,(R u65 Z437 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2168,Z3701,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1140 21),Z2414,(R Z4032 u20 20),(R u21 Z1140 21)⟩,⟨Z1518,Z2838,(R Z4152 u51 51),Z1518⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
