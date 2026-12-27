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
private def s2706100 : Store4 := (node (node (node (node (node (lf 548869) (lf 12416614568) (lf 1639370194860736556) (lf 548869)) (node (lf 6493974569610265067656) (lf 1695949) (lf 17114816699) (lf 6493974569610265067656)) (node (lf 1843361) (lf 14295916691) (lf 9663963152) (lf 1843361)) (node (lf 7315267629) (lf 14967070935) (lf 2064564) (lf 7315267629))) (node (node (lf 4630814725) (lf 516143) (lf 110620845065368920025317422) (lf 4630814725)) (node (lf 117110136283283) (lf 14027432077) (lf 9445881521099734106334) (lf 117110136283283)) (node (lf 125905424130181) (lf 9076798002144061571270) (lf 11275624488) (lf 125905424130181)) (node (lf 7449600047) (lf 9445746397715736690848) (lf 16107724912) (lf 7449600047))) (node (node (lf 13355835527) (lf 1630403) (lf 62129856716849) (lf 13355835527)) (node (lf 12416458903) (lf 14027448519) (lf 3293443) (lf 12416458903)) (node (lf 1384489) (lf 14698569883) (lf 15436374118) (lf 1384489)) (node (lf 3288703017) (lf 9076870068535266394310) (lf 126458199326806) (lf 3288703017))) (node (node (lf 9887797121270329483268) (lf 127008023109831) (lf 2023635) (lf 9887797121270329483268)) (node (lf 4093911067) (lf 62128917192781) (lf 3195211) (lf 4093911067)) (node (lf 8560118009301034123400) (lf 69825498701915) (lf 15302197288) (lf 8560118009301034123400)) (node (lf 12148170899) (lf 132506789404901) (lf 16107995248) (lf 12148170899)))) (node (node (node (lf 1106053) (lf 12819325083) (lf 139104396091597) (lf 1106053)) (node (lf 7674638256168252850312) (lf 1794255) (lf 141304224522429) (lf 7674638256168252850312)) (node (lf 303139) (lf 119311307415701) (lf 9664225296) (lf 303139)) (node (lf 12685025453) (lf 17114587351) (lf 14362001475) (lf 12685025453))) (node (node (lf 13221568645) (lf 17114325167) (lf 132507192058063) (lf 13221568645)) (node (lf 117110136283269) (lf 15906611405) (lf 9445881518900173848766) (lf 117110136283269)) (node (lf 6641602578041397330052) (lf 9076798002144061472918) (lf 1597475) (lf 6641602578041397330052)) (node (lf 16040468655) (lf 130307497435301) (lf 17047249022) (lf 16040468655))) (node (node (lf 7305658333200028598407) (lf 1459208065340948484) (lf 508966138500743216) (lf 7305658333200028598407)) (node (lf 14564139145) (lf 16040714439) (lf 3293461) (lf 14564139145)) (node (lf 468400752277356552) (lf 6510321755) (lf 16107044899) (lf 468400752277356552)) (node (lf 7583703081) (lf 9076870068535266164902) (lf 16913186902) (lf 7583703081))) (node (node (lf 1171471) (lf 963883583311200390) (lf 2056371) (lf 1171471)) (node (lf 14966513807) (lf 7583965201) (lf 3211615) (lf 14966513807)) (node (lf 1433773) (lf 69825364451415) (lf 131952670539816) (lf 1433773)) (node (lf 103915996881045) (lf 131957033582820) (lf 131956831289446) (lf 103915996881045)))) (node (node (node (lf 1204359) (lf 499757) (lf 8855504637150434525356) (lf 1204359)) (node (lf 12013707411) (lf 1053962173398220994) (lf 1153060609606779068) (lf 12013707411)) (node (lf 1466531) (lf 972894631594852500) (lf 123154966773776) (lf 1466531)) (node (lf 15906218149) (lf 53332622934048) (lf 1867843) (lf 15906218149))) (node (node (lf 11074183301) (lf 4161241136) (lf 132507191861423) (lf 11074183301)) (node (lf 1252047976952643590) (lf 5436465223) (lf 141304358904033) (lf 1252047976952643590)) (node (lf 6912598055) (lf 15101272277) (lf 1736867) (lf 6912598055)) (node (lf 12819226767) (lf 1062975421309026468) (lf 15436775526) (lf 12819226767))) (node (node (lf 2751602697) (lf 125908377182341) (lf 9445818464107210014928) (lf 2751602697)) (node (lf 972878684649324680) (lf 8781650092566125265038) (lf 3227943) (lf 972878684649324680)) (node (lf 101716705222821) (lf 139103053766869) (lf 17046683683) (lf 101716705222821)) (node (lf 132503030849705) (lf 7584161895) (lf 15033262176) (lf 132503030849705))) (node (node (lf 13892722831) (lf 57179973926980) (lf 1126035161941164210) (lf 13892722831)) (node (lf 999903581619568782) (lf 132505178595473) (lf 3309933) (lf 999903581619568782)) (node (lf 1433763) (lf 140202833862875) (lf 1597620) (lf 1433763)) (node (lf 846776247694688404) (lf 1925227) (lf 16108052592) (lf 846776247694688404)))) (node (node (node (lf 1597587) (lf 138551150198956) (lf 62129856897103) (lf 1597587)) (node (lf 7748434236364146507923) (lf 7315497029) (lf 8523726942) (lf 7748434236364146507923)) (node (lf 99517413531813) (lf 52232641372183) (lf 131951059927056) (lf 99517413531813)) (node (lf 3288719399) (lf 9445746397716005191888) (lf 876611) (lf 3288719399))) (node (node (lf 10134560903) (lf 1597507) (lf 140203773255855) (lf 10134560903)) (node (lf 1761431) (lf 7449731143) (lf 141304157569248) (lf 1761431)) (node (lf 127004935774343) (lf 16846135515) (lf 15033720928) (lf 127004935774343)) (node (lf 1450033) (lf 60480119693350) (lf 2064596) (lf 1450033))) (node (node (lf 11342520455) (lf 5839118407) (lf 9445818464106941382832) (lf 11342520455)) (node (lf 12550627475) (lf 62128917192783) (lf 3326251) (lf 12550627475)) (node (lf 6789194545579406164104) (lf 139103053717709) (lf 13087604776) (lf 6789194545579406164104)) (node (lf 132503030800529) (lf 925801) (lf 139653010145376) (lf 132503030800529))) (node (node (lf 13892968591) (lf 630851) (lf 17114833147) (lf 13892968591)) (node (lf 270353) (lf 1080987069898670284) (lf 3342703) (lf 270353)) (node (lf 1925307) (lf 140202833862863) (lf 1867956) (lf 1925307)) (node (lf 507926) (lf 1958123) (lf 17047576702) (lf 507926))))) (node (node (node (node (lf 548871) (lf 4228358203) (lf 139104396091621) (lf 548871)) (node (lf 7674566190327676371080) (lf 1679555) (lf 141304224768221) (lf 7674566190327676371080)) (node (lf 15100813457) (lf 14698602707) (lf 10939924496) (lf 15100813457)) (node (lf 4094009381) (lf 17114587355) (lf 17047126142) (lf 4094009381))) (node (node (lf 9463472261) (lf 1040447) (lf 110621361578709332567638062) (lf 9463472261)) (node (lf 12147925125) (lf 14832738501) (lf 9445881521099734106302) (lf 12147925125)) (node (lf 99517413499013) (lf 8191327264458147414166) (lf 1474595) (lf 99517413499013)) (node (lf 11879702695) (lf 9445746396616225063072) (lf 2064451) (lf 11879702695))) (node (node (lf 11208417415) (lf 1728707) (lf 508967238281003088) (lf 11208417415)) (node (lf 12416376969) (lf 14966989007) (lf 3350935) (lf 12416376969)) (node (lf 468400752277372964) (lf 16846119067) (lf 876579) (lf 468400752277372964)) (node (lf 3288702993) (lf 9076870068535266394278) (lf 14362173526) (lf 3288702993))) (node (node (lf 95117487743109) (lf 118211393151111) (lf 2023603) (lf 95117487743109)) (node (lf 6241624097) (lf 53331750395921) (lf 3244363) (lf 6241624097)) (node (lf 8560118009301034107016) (lf 53332690001999) (lf 126455112319016) (lf 8560118009301034107016)) (node (lf 837768498751226002) (lf 128108608659625) (lf 2064612) (lf 837768498751226002)))) (node (node (node (lf 1204357) (lf 12550824091) (lf 139104396091565) (lf 1204357)) (node (lf 7674638256168252833928) (lf 1925327) (lf 139104127525053) (lf 7674638256168252833928)) (node (lf 319523) (lf 121510330671253) (lf 13087408144) (lf 319523)) (node (lf 11879686285) (lf 17114587343) (lf 14362894422) (lf 11879686285))) (node (node (lf 10000375941) (lf 139650796044462) (lf 132507192058031) (lf 10000375941)) (node (lf 1237015) (lf 14832738445) (lf 9408965512754617893054) (lf 1237015)) (node (lf 1368103) (lf 123709622509781) (lf 1335363) (lf 1368103)) (node (lf 12819226791) (lf 1062977070778040516) (lf 14363033686) (lf 12819226791))) (node (node (lf 1122313) (lf 125908377247941) (lf 141303419347177) (lf 1122313)) (node (lf 828750302433935496) (lf 16040845519) (lf 3227927) (lf 828750302433935496)) (node (lf 97318121824421) (lf 6510321741) (lf 16107462768) (lf 97318121824421)) (node (lf 62125695639569) (lf 9076870067985174806694) (lf 139652339056726) (lf 62125695639569))) (node (node (lf 9731956871) (lf 1035941177349128326) (lf 1859795) (lf 9731956871)) (node (lf 855771900466610318) (lf 62128917192721) (lf 3293535) (lf 855771900466610318)) (node (lf 1417379) (lf 69825364418639) (lf 16912810024) (lf 1417379)) (node (lf 846777897163571364) (lf 128108541542568) (lf 16913317990) (lf 846777897163571364)))) (node (node (node (lf 1335431) (lf 139100906021045) (lf 9298240007368015970476) (lf 1335431)) (node (lf 12013723795) (lf 1679437) (lf 1139548160517701820) (lf 12013723795)) (node (lf 1859747) (lf 990909030104334484) (lf 15302000656) (lf 1859747)) (node (lf 12684992653) (lf 53332622835744) (lf 1867971) (lf 12684992653))) (node (node (lf 13221666949) (lf 4161241120) (lf 140203773452495) (lf 13221666949)) (node (lf 1237139) (lf 6376005711) (lf 141304224686305) (lf 1237139)) (node (lf 88859811084653856798556166) (lf 6376104027) (lf 14362001443) (lf 88859811084653856798556166)) (node (lf 16040583343) (lf 1062977070777794724) (lf 1736811) (lf 16040583343))) (node (node (lf 9740061023700435124228) (lf 954875284410613892) (lf 9445818464107210014896) (lf 9740061023700435124228)) (node (lf 972878685320429704) (lf 1712209) (lf 3195179) (lf 972878685320429704)) (node (lf 97318121808009) (lf 123709890928845) (lf 17046986878) (lf 97318121808009)) (node (lf 132503030849681) (lf 860263) (lf 15772418144) (lf 132503030849681))) (node (node (lf 11745222791) (lf 57179302821896) (lf 17114783975) (lf 11745222791)) (node (lf 999903581619536014) (lf 132506252353741) (lf 3342701) (lf 999903581619536014)) (node (lf 1532079) (lf 15101321435) (lf 1736884) (lf 1532079)) (node (lf 846777897163456660) (lf 893035) (lf 2064491) (lf 846777897163456660)))) (node (node (node (lf 873787397950718084) (lf 1564735) (lf 62129856897071) (lf 873787397950718084)) (node (lf 151734014066692) (lf 14027432133) (lf 8523726910) (lf 151734014066692)) (node (lf 125905692598437) (lf 6308945990) (lf 16912613392) (lf 125905692598437)) (node (lf 4228259887) (lf 8302034753247350751392) (lf 1925187) (lf 4228259887))) (node (node (lf 11208302727) (lf 565315) (lf 8855513644349823500462) (lf 11208302727)) (node (lf 14429642887) (lf 5302181903) (lf 3195139) (lf 14429642887)) (node (lf 127005338427527) (lf 14832853147) (lf 1867811) (lf 127005338427527)) (node (lf 3288719401) (lf 57181517430822) (lf 17047388286) (lf 3288719401))) (node (node (lf 9731907717) (lf 6912925767) (lf 9445818463007429755056) (lf 9731907717)) (node (lf 14698111123) (lf 53331750412305) (lf 3178821) (lf 14698111123)) (node (lf 8560118009301034123428) (lf 1135030266232520908) (lf 14228455464) (lf 8560118009301034123428)) (node (lf 797232803100295312) (lf 7584161833) (lf 15436906598) (lf 797232803100295312))) (node (node (lf 927837190414786694) (lf 647235) (lf 16980599003) (lf 927837190414786694)) (node (lf 794657) (lf 1080978823360118928) (lf 3252619) (lf 794657)) (node (lf 1053944579064430754) (lf 15101321423) (lf 15436513382) (lf 1053944579064430754)) (node (lf 311318) (lf 1925347) (lf 16913399920) (lf 311318))))) (node (node (node (node (lf 548883) (lf 12819341499) (lf 132507057823949) (lf 548883)) (node (lf 7674638247921714299016) (lf 1794253) (lf 141304224653533) (lf 7674638247921714299016)) (node (lf 15100813457) (lf 14430134419) (lf 92368640737296) (lf 15100813457)) (node (lf 7315365933) (lf 140202699579599) (lf 1736771) (lf 7315365933))) (node (node (lf 10000343173) (lf 8523341871) (lf 110621361574202983892762670) (lf 10000343173)) (node (lf 14295408773) (lf 15906480325) (lf 9445881521099733975230) (lf 14295408773)) (node (lf 125906229502117) (lf 9076798002144061571222) (lf 1474723) (lf 125906229502117)) (node (lf 12819243183) (lf 15504023779) (lf 2064579) (lf 12819243183))) (node (node (lf 13355901063) (lf 1859779) (lf 508967238281003056) (lf 13355901063)) (node (lf 14564139159) (lf 16040730831) (lf 3211529) (lf 14564139159)) (node (lf 468396903785332744) (lf 9224371956933029675162) (lf 1925155) (lf 468396903785332744)) (node (lf 7583703085) (lf 8781695141208057757862) (lf 15772336214) (lf 7583703085))) (node (node (lf 112709673787525) (lf 127007486173319) (lf 2056419) (lf 112709673787525)) (node (lf 6241624077) (lf 7584096337) (lf 3293515) (lf 6241624077)) (node (lf 385069) (lf 69825498701911) (lf 11275165736) (lf 385069)) (node (lf 103915996995749) (lf 132506789404841) (lf 17047519358) (lf 103915996995749)))) (node (node (node (lf 1335429) (lf 1548349) (lf 139104127590605) (lf 1335429)) (node (lf 10134659219) (lf 1794243) (lf 1153060609606910172) (lf 10134659219)) (node (lf 1351843) (lf 990910679573217476) (lf 14228258832) (lf 1351843)) (node (lf 15906250925) (lf 9371954918371161194702) (lf 15033172035) (lf 15906250925))) (node (node (lf 11074117765) (lf 4228259873) (lf 140203907735759) (lf 11074117765)) (node (lf 5838659603) (lf 8707854109071898083468) (lf 141304359002353) (lf 5838659603)) (node (lf 3154452519) (lf 14564384981) (lf 1597603) (lf 3154452519)) (node (lf 11745419407) (lf 1062977070778040484) (lf 15034122336) (lf 11745419407))) (node (node (lf 2751537159) (lf 117111747289221) (lf 141303419314385) (lf 2751537159)) (node (lf 972865490509791368) (lf 14966972559) (lf 3227941) (lf 972865490509791368)) (node (lf 101716705222823) (lf 123709890978005) (lf 2064419) (lf 101716705222823)) (node (lf 7583703057) (lf 1908841) (lf 15302656096) (lf 7583703057))) (node (node (lf 113809185431687) (lf 7047094343) (lf 1859763) (lf 113809185431687)) (node (lf 999887088542466190) (lf 132506252353743) (lf 3318163) (lf 999887088542466190)) (node (lf 1532077) (lf 12913288357932669026382) (lf 139649252048936) (lf 1532077)) (node (lf 846777897163571348) (lf 131957033582760) (lf 139653412798566) (lf 846777897163571348)))) (node (node (node (lf 1597575) (lf 139100905971885) (lf 1957999) (lf 1597575)) (node (lf 12013756563) (lf 6241787981) (lf 1153060608667254972) (lf 12013756563)) (node (lf 1351717) (lf 990910679573102740) (lf 126453501706256) (lf 1351717)) (node (lf 15906349229) (lf 53332488618016) (lf 15435874371) (lf 15906349229))) (node (node (lf 13221798021) (lf 4161142816) (lf 140203773452463) (lf 13221798021)) (node (lf 14429642899) (lf 7449747535) (lf 141304291885296) (lf 14429642899)) (node (lf 96218610196615) (lf 51683221266458) (lf 14362632278) (lf 96218610196615)) (node (lf 16040452239) (lf 1892455) (lf 1925332) (lf 16040452239))) (node (node (lf 9731907719) (lf 1026932878448541828) (lf 8892402629997261095088) (lf 9731907719)) (node (lf 972878685320413320) (lf 6510223439) (lf 3244331) (lf 972878685320413320)) (node (lf 128104984289445) (lf 139103322218709) (lf 12080971816) (lf 128104984289445)) (node (lf 97318390276241) (lf 7047274537) (lf 131956428636256) (lf 97318390276241))) (node (node (lf 13892706439) (lf 57179973926920) (lf 17114783959) (lf 13892706439)) (node (lf 999903581216882830) (lf 123709085556881) (lf 3211631) (lf 999903581216882830)) (node (lf 1925295) (lf 140202833862871) (lf 14362771542) (lf 1925295)) (node (lf 4228177943) (lf 909419) (lf 2064619) (lf 4228177943)))) (node (node (node (lf 2483101701) (lf 516155) (lf 69826572574799) (lf 2483101701)) (node (lf 12147925139) (lf 14832771277) (lf 8523595838) (lf 12147925139)) (node (lf 99517145063557) (lf 6308945942) (lf 139647641436176) (lf 99517145063557)) (node (lf 7449485359) (lf 9445746397716005191840) (lf 1925315) (lf 7449485359))) (node (node (lf 13355786375) (lf 581699) (lf 9372026984762365821102) (lf 13355786375)) (node (lf 14429642899) (lf 7449862223) (lf 3227907) (lf 14429642899)) (node (lf 783718705347707014) (lf 16846151899) (lf 1867939) (lf 783718705347707014)) (node (lf 62125695688745) (lf 495453140528185382) (lf 123159664394326) (lf 62125695688745))) (node (node (lf 11342520453) (lf 5839052807) (lf 2056439) (lf 11342520453)) (node (lf 14698373275) (lf 6510223437) (lf 3293509) (lf 14698373275)) (node (lf 8560081976655523119240) (lf 1826911) (lf 117659019165736) (lf 8560081976655523119240)) (node (lf 1080961229026328744) (lf 7584161833) (lf 1867883) (lf 1080961229026328744))) (node (node (lf 2951695242168969052168) (lf 745539) (lf 16980598971) (lf 2951695242168969052168)) (node (lf 6509830161) (lf 14430150867) (lf 3187075) (lf 6509830161)) (node (lf 1417261) (lf 17114603743) (lf 1925300) (lf 1417261)) (node (lf 4161060886) (lf 2056427) (lf 139654083887216) (lf 4161060886))))) (node (node (node (node (lf 9518817198302440767492) (lf 12685107355) (lf 132507057823917) (lf 9518817198302440767492)) (node (lf 7674638256168252850316) (lf 1695939) (lf 141304224653501) (lf 7674638256168252850316)) (node (lf 1335331) (lf 121510599237829) (lf 12080775184) (lf 1335331)) (node (lf 11879686309) (lf 14967038159) (lf 1736899) (lf 11879686309))) (node (node (lf 11074084997) (lf 17114325179) (lf 140203907735783) (lf 11074084997)) (node (lf 14295670933) (lf 13758931085) (lf 9445881521099197104318) (lf 14295670933)) (node (lf 125906229436549) (lf 9076770979996205891734) (lf 548899) (lf 125906229436549)) (node (lf 11879702671) (lf 128108474179749) (lf 17046683715) (lf 11879702671))) (node (node (lf 13356032135) (lf 1613893) (lf 508967238012370992) (lf 13356032135)) (node (lf 14564139169) (lf 14966972615) (lf 3293453) (lf 14564139169)) (node (lf 468400752277372936) (lf 1810525) (lf 1925283) (lf 468400752277372936)) (node (lf 3288670225) (lf 9076843046387410583718) (lf 131955757547606) (lf 3288670225))) (node (node (lf 112161729912964) (lf 127008023044231) (lf 2056403) (lf 112161729912964)) (node (lf 414348759649124364) (lf 6510223377) (lf 3342667) (lf 414348759649124364)) (node (lf 10994736881380318609442) (lf 69825498701903) (lf 15771959336) (lf 10994736881380318609442)) (node (lf 103916265447589) (lf 132506789388457) (lf 15772467302) (lf 103916265447589)))) (node (node (node (lf 1597573) (lf 499771) (lf 139104127590573) (lf 1597573)) (node (lf 10403094675) (lf 1925339) (lf 1153060609606910140) (lf 10403094675)) (node (lf 1368227) (lf 990910679573217428) (lf 117657408552976) (lf 1368227)) (node (lf 12684992677) (lf 1843297) (lf 15033983072) (lf 12684992677))) (node (node (lf 13221601413) (lf 4094042145) (lf 140203907735727) (lf 13221601413)) (node (lf 5838659591) (lf 1695823) (lf 141304359002337) (lf 5838659591)) (node (lf 6912548903) (lf 15101272279) (lf 1736739) (lf 6912548903)) (node (lf 16040452263) (lf 1044961022799544484) (lf 1867988) (lf 16040452263))) (node (node (lf 2751537157) (lf 125907840311429) (lf 141303419314353) (lf 2751537157)) (node (lf 972878685320429716) (lf 16040714383) (lf 3309861) (lf 972878685320429716)) (node (lf 128104984289447) (lf 139103322218715) (lf 2064547) (lf 128104984289447)) (node (lf 97318524493969) (lf 7584161895) (lf 126458870415456) (lf 97318524493969))) (node (node (lf 11745239183) (lf 5436399625) (lf 1728691) (lf 11745239183)) (node (lf 999903581619568790) (lf 123709085573265) (lf 3342687) (lf 999903581619568790)) (node (lf 1925293) (lf 12913288357382577635406) (lf 1474627) (lf 1925293)) (node (lf 828761849185206420) (lf 131957033566376) (lf 16107044971) (lf 828761849185206420)))) (node (node (node (lf 1335443) (lf 103916332548268) (lf 69826572574823) (lf 1335443)) (node (lf 14161240211) (lf 7315529805) (lf 2089087) (lf 14161240211)) (node (lf 1315075282931302404) (lf 1761367) (lf 15771762704) (lf 1315075282931302404)) (node (lf 1433647) (lf 141302345441489) (lf 15436636262) (lf 1433647))) (node (node (lf 7231862348606289805445) (lf 4026925088) (lf 131407143362735) (lf 7231862348606289805445)) (node (lf 1237127) (lf 6375989319) (lf 141304291786976) (lf 1237127)) (node (lf 127005338443943) (lf 14967087323) (lf 15033172003) (lf 127005338443943)) (node (lf 8781505959783715618958) (lf 60480119693382) (lf 16107864176) (lf 8781505959783715618958))) (node (node (lf 92918464454791) (lf 1630279) (lf 9445818464107209818288) (lf 92918464454791)) (node (lf 1269787) (lf 7583965263) (lf 3309867) (lf 1269787)) (node (lf 128105521225897) (lf 139103322218701) (lf 11274838056) (lf 128105521225897)) (node (lf 132503030833321) (lf 7047274537) (lf 16913268832) (lf 132503030833321))) (node (node (lf 113811198697607) (lf 57179973910536) (lf 16577781975) (lf 113811198697607)) (node (lf 1318945) (lf 132506252353681) (lf 3244399) (lf 1318945)) (node (lf 1532067) (lf 15101321431) (lf 15033860192) (lf 1532067)) (node (lf 507942) (lf 1941739) (lf 17046683755) (lf 507942)))) (node (node (node (lf 4630585349) (lf 8523341883) (lf 69826572574767) (lf 4630585349)) (node (lf 14295408787) (lf 15906513101) (lf 69826371108926) (lf 14295408787)) (node (lf 125906229469349) (lf 5839044630) (lf 11274616867) (lf 125906229469349)) (node (lf 7449468967) (lf 9445746397716005126304) (lf 16107044931) (lf 7449468967))) (node (node (lf 11208351879) (lf 1614019) (lf 1974385) (lf 11208351879)) (node (lf 14429642887) (lf 4058707078566841466894) (lf 3252619) (lf 14429642887)) (node (lf 1035923583015338118) (lf 14967070875) (lf 15435874339) (lf 1035923583015338118)) (node (lf 7583703087) (lf 60480052314150) (lf 15302574166) (lf 7583703087))) (node (node (lf 11342585993) (lf 56630687883271) (lf 2023651) (lf 11342585993)) (node (lf 119859250946194) (lf 7583965261) (lf 3162443) (lf 119859250946194)) (node (lf 8560118005452542083208) (lf 53332690034775) (lf 123156577386536) (lf 8560118005452542083208)) (node (lf 12550840499) (lf 860201) (lf 1925348) (lf 12550840499))) (node (node (lf 2951695242168969035784) (lf 12175328519692063703106) (lf 17114816731) (lf 2951695242168969035784)) (node (lf 1319057) (lf 14698586323) (lf 3219847) (lf 1319057)) (node (lf 4094042157) (lf 140202699612375) (lf 16107602032) (lf 4094042157)) (node (lf 12416622761) (lf 1941613) (lf 17047715966) (lf 12416622761))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb42300c25b0635 0x6a41bd80f3008a 0x105c24d42d1834a 0x118423384a08c07) (w 0x100c01982548c0b 0x11ec246830d061e 0x119c187460785fe 0x11e42464609891a)) (q (w 0x183623a83248c17 0x2dc00d460f8172 0x118419446118166 0x100c2bc43238646) (w 0x16ba194c57f0b02 0x184e2db85b90806 0xc3a30ac10101a5 0x100c3054617814e))) (q (q (w 0x15a42b6856b0ac2 0x186e27f84e08c33 0x18762ad83310abd 0x5ea30fc4790921) (w 0x11e424746218452 0x47c2ef817a8c47 0x189e08686258232 0x187a314c2230939)) (q (w 0x86c11a462b895e 0xd1c1ff84928c5b 0x18c620184948c5f 0x18ce2c180a70b75) (w 0x18d62bf80a70b6d 0x9fc26b84ed09c9 0x7840f6463782ce 0xaec18d46398142)))) (q (q (q (w 0x59c26184d88577 0x136617e830e8987 0x132a307c3890c1d 0x88c11a44cb89f6) (w 0x434087815e8c77 0x18fe1bb83228c7b 0xe8226bc4d702cd 0xe72320c10106fa)) (q (w 0x105c1db46438676 0x14d42c586108c8b 0x3dc11b46118172 0x192612883108c8f) (w 0x1282325c22303ed 0x8540bd464d88f2 0x11bc24483128c9f 0x193a328c1ef03e6))) (q (q (w 0xd9418d464f8426 0x195620683ac8ca7 0x3cc07682090455 0x19660f080988caf) (w 0x5ea32dc2e50729 0x6e411b465d8902 0xb4c1ca465f88b2 0x12fc25e80068cc3)) (q (w 0x12fe26184f8897b 0x5ea331c1b90469 0xf7413a4665826e 0xb9c1ca466785ca) (w 0x19ae17282708cd3 0x9fa26ac4d502cd 0xd7425544e389c6 0x19be0c781ec8cdb))))) (q (q (q (q (w 0x1972338c40f0759 0x11e4251465d87fa 0x108410f84be8ce7 0x19d624c849d0342) (w 0xeba33bc08f01bd 0x94418a467984a2 0x15741b2856c8cf7 0x19fe11384aa8cfb)) (q (w 0x13a2340c05b0105 0x13a61b7827f0c36 0xc7a240c4810cfd 0x71c11b461b8156) (w 0x1a0e07b82328cff 0x7aa342c0f70115 0x6342478469030e 0x1a1e0378088831b))) (q (q (w 0x5ea344c4170931 0xdf4252468b886a 0x1a3e1d283c28d1b 0x28c06a802703dd) (w 0x34c01280ce8d23 0x14417482768d27 0x1a5e12d83ba8d2b 0x96012802703e5)) (q (w 0x16c234cc403091d 0xc7a34dc5b7082e 0xf41e3469d84b6 0x1a8605383108d3f) (w 0x7ba351c46d03d5 0xbf4350446d88da 0x1a9e23983c28d4b 0x1782354c05104ed)))) (q (q (q (w 0x5cc10c46ab87b6 0x19be33781ee8d5b 0x1462357c4170889 0xc3a358c1c9038e) (w 0xe941e046b386aa 0x1ade01483108d6b 0x1ae624684650761 0x19740bd82270949)) (q (w 0x129c22e84a88cbb 0x78e08881e2894f 0x9aa21dc3f90875 0x904134426b8482) (w 0x94e11f825284d3 0x4f212ac23f04a9 0x43c09f413d821e 0x10f61fc843c827f))) (q (q (w 0x104a208c3f70821 0x434094441387ee 0x12a619686a48253 0x4ca200c3f30801) (w 0x8ec12441338216 0x108e1fa84228493 0x1082212c3f50849 0x42408b442187ea)) (q (w 0x63610a818c822f 0xaea303c28d0c0d 0x69c16842bb86d6 0xb462608006834f) (w 0x59a003c4bb000d 0x137c13f416789a6 0x1306270827e8977 0x9fa269c4e504fd)))))) (q (q (q (q (q (w 0x13f425d427f89ce 0x1e27f80068977 0x13020b3c4ff02cd 0x13ec26644c189fe) (w 0x134627d84d0899b 0x1322263c4ed098d 0x13b426e44c989da 0x137e27684ea89bb)) (q (w 0x134a168c4ed05a1 0x167400d44d389da 0xa1e143801a89c3 0x6a121c2430035) (w 0x14a400d423f847e 0x8e611c801a89cb 0x6a120c2410035 0xa0c00d4245848a))) (q (q (w 0xa36146801a8507 0x6a273c5590035 0x161c00d44eb8b26 0x13ee2d2801a89db) (w 0x6a27ec5a90035 0x162c00d44ff8b42 0x15662cb801a8a53 0x6a2c3c58f0035)) (q (w 0x142c00d45718ae2 0x6600c82908037 0xa42285c52d0521 0x54148400f801e) (w 0xa462a3850a802b 0x1392270c54709c1 0x14ac11c44e5820e 0x91608982448473)))) (q (q (q (w 0x13aa273c52109cd 0x14c427644eb8a7a 0x13ee2a784fa89db 0x13fa27ec55309f9) (w 0x14d429444ff8a96 0x14a62a085588a17 0x15c2296c5390b0d 0x140c00d45598a4a)) (q (w 0x140e14286068037 0x8621eec3dd0d29 0x7bc1d681df080e 0xf9c08f846d03e6) (w 0x161e0ca84908ae3 0xa94233858b8822 0xd54304830f062a 0x47c0f081ee8b1f))) (q (q (w 0x27c05284e68b27 0x15fc20b857a8b2f 0x16860e682348b3b 0x12322d2c11d03dd) (w 0xc0411f458b8b16 0x162a2d4c3150c2e 0x182c23c830d054a 0x6c4040460786aa)) (q (w 0xb9413b41a5834a 0x1a5623c84a48363 0x1122352c3610939 0xb94317c3950c5e) (w 0x1af60e482368d77 0x1afe1f983f50889 0x1b0608581090285 0x13c626984f10801))))) (q (q (q (q (w 0x1a52361c3610721 0x1a52362c4750712 0x11f424846c788ea 0x1b0e1a486c28d93) (w 0x8da365c2a700cd 0x4bc1dd46cd8422 0x28405482388d9f 0x3c00a84fc8da3)) (q (w 0xffc22146d38bf2 0xfcc1fa84428dab 0x1b661c383228daf 0x1b6e0cd819d0935) (w 0x51236ec4ad0c99 0xeda084c10b0212 0x138a36fc2b7057a 0x11a424846e185aa))) (q (q (w 0xfd424c46e383e2 0x127610f849c8dcb 0x1262373c20d0465 0x1ba61b38393056a) (w 0x9da375c035047d 0x5427546ed85ce 0x12e2275c00f0032 0x1bbe25284ab084e)) (q (w 0x1baa378c4270955 0xa8c1ad46eb821a 0x12b430f46f38622 0x6ec0e084d68c3f) (w 0x1bde11282348deb 0x6400780150a15 0x11f424946f98b8a 0xc4415182548df7)))) (q (q (q (w 0x1bf600580a1061e 0x123a37fc28906b5 0x102c247470188fa 0x1baa381c17b0c9e) (w 0x3c12a46eb802a 0xd9c1b084d28e0b 0x17e400c86d28e0f 0x1c261c485ba8da7)) (q (w 0xe4a385c2c90955 0x4340f5470d85ce 0x99c193470f8222 0x6400a84fe8e23) (w 0xe1c19047138be2 0x1c5e11181f88e2b 0xf1c1e081af0279 0x1c660508310835f))) (q (q (w 0x90a38dc12f0285 0xd64305471d860a 0x8a4251471f8812 0xc2c0f84721885e) (w 0x9c415b83928617 0x42c0fd42b785aa 0x1c9626881328e47 0xe4a393c2a504a9)) (q (w 0x4c40fb46df8dbe 0xac41db41318442 0x9c215ac6df056a 0x19a36fc23d0476) (w 0x8e04380890046 0x1232043c2230465 0xd7418d47298966 0x1cb61aa83148e57))))))) (q (q (q (q (q (q (w 0x1a7a397c4030919 0xb941c9469f8076 0x3fc05b80d28e63 0xf4c2b1473380aa) (w 0x1cde12d82708e6b 0xe406a4739848e 0x11b41d7473b819e 0x1abe1e786ae8e7b)) (q (w 0x1cfe20381250759 0xeb23a0c3d90ad1 0x68c0404743874a 0xafa3a2c13d00de) (w 0xaee20e82590576 0x125215fc0df01e9 0x42c0fb474786aa 0x1d2e1d284708e93))) (q (q (w 0xc3a3a6c2230b4d 0xc3a3a7c30d0066 0x23c11c46d18da2 0x1d4e080839c8ea3) (w 0x129a3aac0fb0721 0x6d40794757885e 0x2943a84759894e 0x1d6e32985a68ea3)) (q (w 0x19aa3aec3310c2d 0x19ae11d823d07b2 0x12b43a6c74d0465 0x1d7e249848d041a) (w 0x1d7c3b0c4030b21 0x19ac2cf80fb0ebf 0x1d8e2d1833b0686 0xd0c25987610919)))) (q (q (q (w 0x1b442b747618676 0x12bc3a646d18b0a 0x1d36249848d041a 0x13bc2c4836d0635) (w 0x7142d384c30d8e 0x86c1108223043a 0x8342438233046e 0x1664293827b047a)) (q (w 0xe5c066427d84fa 0x8e404080890056 0x17c08280db00de 0xae11e831f0156) (w 0xdb616983d90dbd 0xdb419781030735 0x14240bd802b0b12 0x7240e6855701ba))) (q (q (w 0x169c11182350372 0x103c13e862b0922 0x166c295874d0b22 0x167c19d833f0686) (w 0x168c3b1858d0ec2 0x37619885848057 0xcec19f836d0736 0xdb41cd427d81ee)) (q (w 0x12cc17b839e86db 0x3e4284827d0b3e 0xcec19f802b01ee 0xae3b1858d0b46) (w 0xefc2ca84730de1 0x9ec11e859f0846 0x19ac2cf427b8b4e 0xe5e253827d895a))))) (q (q (q (q (w 0x7c21dfc23d0c35 0x81c2c8856f024e 0x82e00580df0416 0x7340e184bf04f5) (w 0x50a25fc5990a4e 0x13e42ab827b07b6 0x7c426181ff022a 0x8dc106821103da)) (q (w 0x8f418f81f5097e 0x88410d85990a4e 0x167a13dc21d0446 0x15ba25fc66b0ebe) (w 0x82c11c809504f6 0x88c2d384790ea2 0x12fa04ac5850b46 0x82e2cd801906b2))) (q (q (w 0x81c1ac827d0921 0x82c11c80df001e 0x142407f80f300e2 0x11e410d859b012a) (w 0x168c1df82230b4e 0x8f439580fb0b0a 0x82e23c84be812b 0x1324030809b01cd)) (q (w 0x149c37a81c7098e 0x9e400280010b32 0x77c0f080de8003 0x42ab81ff03da) (w 0x82c1a3820f0ade 0x8cc11a820d02fe 0x7ca000c75101ae 0x1282030c1ff023e)))) (q (q (q (w 0x194a04dc473084e 0x42c240d7847a 0x3ec04a80d70b4e 0x3ec11940018056) (w 0x600085a2812b 0x2c605884cb09a9 0x39e17e832d0c1d 0x4c40bf820f0161)) (q (w 0x1654119823503f2 0x641c3832304c2 0x1b4415182510472 0x15bc17e832d0952) (w 0x149c2cd85910b0a 0x2e400280030b32 0x39c2c240038b12 0x3ec00182230b4e))) (q (q (w 0x163400085890b1a 0x1d4418740018056 0xe2c2832f05fa 0x332002c23d063d) (w 0x16143a883150052 0x40400280ab01ba 0xe00080030b12 0x25c2c28331061d)) (q (w 0x40018239011e 0xae0a583c28007 0x23e00c800f0471 0x12c432040b185da) (w 0x168c1aa85848263 0x6000800302ff 0x4a2001c477064d 0x8f4367420b8322)))))) (q (q (q (q (q (w 0x2c617980b084f3 0x129a13dc3a90625 0xe2c253427d86fa 0xc9a25fc42d0943) (w 0x32a263c325058e 0xc42264c0ff00be 0xc3a265c30f0546 0x10ac22a44ef8de6)) (q (w 0x9e61eb827889f3 0x2c21ebc1c70469 0xd4c18a40b18b36 0xc8402283248b33) (w 0x2fc13183228c1f 0x1b1e1ab80150c37 0xc9a368c4030759 0xbcc00a46f18086))) (q (q (w 0xe741d1833f0586 0x62c10486208de7 0x1ac04180f30112 0xb9c025850901fe) (w 0x8f436f827305a6 0x62e11d859b0a56 0x11cc21381390d1d 0xf4c2ab85950b22)) (q (w 0xd740c583cd07be 0x167c002831b0156 0x8f43ad823d0cd6 0xd0c06f418b8002) (w 0x98c36c434388fa 0x185c265833b002a 0xbf4196856f014e 0x162405d859b0b0a)))) (q (q (q (w 0x8020c5c0010316 0xd043ae450980b2 0x81c0ca80df042e 0xd541a18491091a) (w 0x188607c82348687 0xd741b6468f839a 0xcc4080823d0636 0x441a184b30b3e)) (q (w 0x62c2c683550002 0x119c24843438b0a 0x1b7e25986f286db 0x12bc2cf86450b4d) (w 0x404363839d0dbe 0x16541e9859b047a 0x2ec197832304ce 0x161430b856e8c8b))) (q (q (w 0xddc32283410676 0x41a18589065e 0x8ca000c18b0b1a 0x42d1418b81f2) (w 0x9e613c85568003 0x2c219dc33f0c85 0x11ec17982ed002a 0x12cc201848d0746)) (q (w 0x37408085a30b36 0xf9c13c85948163 0xc1404c427987c2 0xcfe05a809d03c2) (w 0x16421a1c64f0c3d 0x5404740b18162 0x190e2018700811f 0x23a058c17f0161))))) (q (q (q (q (w 0xe941d7408f8b36 0x2ac02580cc82ff 0x1624080800504e6 0x8ec11e86b305fa) (w 0x3742c285a307b2 0x1612002c0b10b3e 0x8c2002c005014e 0x11fc1a240b18446)) (q (w 0xb1425340dd86e2 0x142b743718586 0xc34233848c800b 0x111a23fc29b053e) (w 0x111a322c1cd05d2 0x12a42b746c78392 0x114e21884528dbf 0xcfc14380bb0db1))) (q (q (w 0x1bce000852b0ade 0x98c11c833f0add 0x436f82510de6 0xd641a8808f065a) (w 0xcfe07d863a8473 0x164211cc2390b21 0x10b4228427984f2 0x9c42d382d3095a)) (q (w 0x163411d823d0ca6 0x8ee2c88403000a 0xe941d6811f0add 0xf7c1e985570b2a) (w 0x9e42c884030476 0x8e42c4866b0b3e 0xd4404780050b1a 0x294324408f86b2)))) (q (q (q (w 0x23e04785a28473 0x161211dc37108ad 0x4f41e1408f811e 0x6d41a1859e84f3) (w 0x14ac07a83970cd6 0x142c680010b36 0x1642000c5a3011e 0x193c0bd8493081e)) (q (w 0xd740008229044e 0x166c295823d0636 0x168c23c856f011e 0x163411e875b077e) (w 0xcb426c4001800a 0x16142b78005814e 0x60008589011e 0xc92047c0fd0b41))) (q (q (w 0xeaa07ac3030702 0x82e23583af0416 0x8f624983ff0891 0x8da181c62d0955) (w 0x12cc318434381fa 0x100c256848c872f 0xd5418643bf88f2 0xd54257860a89b3)) (q (w 0x15be05381ee8a57 0x1656014803301a1 0x168608f809d03dd 0x54007801909d9) (w 0x28c276462d8b6a 0x99c38e4649813a 0x19ae23b8323064a 0x1b7e08f81df03d5)))))))) (q (q (q (q (q (q (q (w 0x9a2379c4730781 0x1c061e183c508ee 0x37a38ec0350251 0x12bc346474d8412) (w 0xf4c1ec85e88d1b 0x654102817a8ea3 0x1c4a3adc491091a 0x3b2389c5f1001e)) (q (w 0xb3c21d474d8e9a 0xd9418e42cf836a 0x140402f851e863b 0x1a5a3afc1cd0392) (w 0x2a42d246978216 0x1d860e486c08b4b 0x1d8e04e80a309c9 0x2223b2c3df0a3d))) (q (q (w 0x192a3b3c2f7020a 0xf6c3b047698216 0x1dae32585508ec3 0x1d0a3b6c3550009) (w 0x14ec29f811f0806 0x14fa3b7c3cd07a6 0x11bc0f747718772 0x1dd605586148ee7)) (q (w 0x1c8c3ba804b0211 0x1d8c06747778a3e 0x2ac3ba80590202 0x1522391c7770e46) (w 0x1c8c3b7877587b2 0x1522391c7230eca 0x1dde25987658ec2 0x3c00a801909c9)))) (q (q (q (w 0xe8c16682ab066e 0xbdc3b3808b0742 0x6e40e38501020a 0x42436085490096) (w 0xf7c3bb85450ec2 0x22e39181ff0a3e 0x22e04583310a5d 0x19ca084c1250ce1)) (q (w 0x1a5a155c42708e6 0xaac29f84e587aa 0x1b1429987610a92 0x1d24325821b0aa2) (w 0x1b0608581ff0a3e 0x139428f876f0d2d 0x86c2a886c50a66 0x86c3a444e58e92))) (q (q (w 0x1544272853f0556 0x14ce3b284e58ed2 0x140409a87630991 0x6e43af81cd02b2) (w 0x83432780fb046e 0x22c29b8545020e 0x2ac27285490d82 0x14ec08f810b03f6)) (q (w 0x14ba272c5330a3e 0x147c2728061014e 0x124a272c53b0a66 0x8dc1a383ff041a) (w 0xbac07e83950892 0x1da42a842eb839a 0x47c05381f28a67 0x14bc29d87610a3e))))) (q (q (q (q (w 0x105421a87708a5f 0xd2c274453b8216 0xe4c1ca83190666 0xee41dd82b50882) (w 0x14ec0db81370a7e 0x8cc0fd821b00de 0x7240e6851f0a02 0x42c24b82370372)) (q (w 0x12dc07d85430a4e 0x41c297820d0c9e 0x139404585370a8a 0x7fc28f408b887e) (w 0x1daa045c08b0ec2 0x42c0458549095a 0x12b43ba408b89ca 0x22e272808b0a66))) (q (q (w 0x1054083c35d094d 0xad615282528217 0x132218cc35d0d11 0x22c2a644e583fe) (w 0x73c343408b8a46 0xd541b686b2839f 0xb0c1d1436d8662 0x1406169839289d3)) (q (w 0x9da28fc03504a5 0x12b415545238096 0x149e05386488557 0x168214ec29d08fd) (w 0xd44281447f83fe 0x14be25786068a07 0x13c2299c0a70b51 0xa0437f44f187e6)))) (q (q (q (w 0xaee1b582ba8503 0xf2229bc4730ddd 0x11fa1e2c3c508be 0xc0437e43c983c2) (w 0xaee16b82ba88ff 0x1254371846704f5 0x64375427b8922 0x14ee1ef873485af)) (q (w 0x7ea29fc4af0c99 0xa8c28f4543825e 0xd41d382548a3f 0x96c1db43a78996) (w 0x13ae2ef84ea8a8b 0x85620582150929 0x102e05d80b509f9 0x178227ec0ad03f5))) (q (q (w 0x10d4255454987b2 0xf2c1fc868a8a9b 0x13a41ce455188e6 0x111c0c084f089d3) (w 0x164c23f41818886 0x11c19145938142 0xf419145a18086 0xda424c40398072)) (q (w 0x3b608180ec8b53 0x181e17a82ef001d 0xa561c982950721 0x1a324c08b0ce9) (w 0x22c25e40078116 0xb4604582d0897b 0x130a26bc08b09ad 0x22c26a44c38116)))))) (q (q (q (q (q (w 0x59e045816689ab 0x1bd231bc08b0c6d 0x70c31b408b8116 0x19d6173851a8387) (w 0x61e0c8818708a9 0x14b20c8c2e5088d 0x174c00c800f002a 0x8dc10e808a8d0f)) (q (w 0x43c332468b8466 0x25c1a080de8ccb 0x2ec01c80cc812f 0x19ac13583228683) (w 0xdac12c831a8d2f 0x5a40b9821684b3 0x4e413383c686d7 0x67421046c188ee))) (q (q (w 0x1b8e05483128d8b 0x1bae1fb83fd091d 0xfec1fc81550055 0x1bbe13483ca8057) (w 0x4bc0a346f5827a 0x1bfe1aa85b48dfb 0xeaa391c4730945 0x138238ec3ad0e3a)) (q (w 0xafa39ac09d0146 0x1d2600880450082 0x44021803f057d 0xafe04e80de807f) (w 0x1d7e05a809f01a1 0xbdc22884b30be9 0x76c0ee83f907ee 0x195a0edc17502de)))) (q (q (q (w 0xfa020c0450082 0x11dc115813d071a 0xfe41e083c50de6 0xfec147828b02f2) (w 0x1d2201fc17503b6 0x5d40bc822b051e 0xe340958701008b 0xa2c1fc83170c96)) (q (w 0xfc0ed83fb051e 0x99c13c44518bf2 0xfe422885c508ee 0xfe01f83fb02ea) (w 0x8d410d82ab0be9 0x76c2e9803f01f6 0x5d40b781dd0372 0xfc1f085de807f))) (q (q (w 0xfe0ba816f03ba 0xfe41fe84730605 0x76e2e980fb0372 0x3ec0ed863b0bf1) (w 0x1cc20edc5d30372 0xff4246427981f6 0x189c1d6430387ee 0xfdc0bc81750bbe)) (q (w 0x3ec11a445187f6 0x11cc29f85f48c4f 0x3ba31dc1db07f2 0x3dc05581f30cee) (w 0x2c411a81fd041a 0x18ec2fc822b0446 0x5d4095814d0296 0xfc0dc828f02f2))))) (q (q (q (q (w 0x3dc02087008297 0x11cc2fc8223046a 0xfe40a583c3078a 0x6e41fd828b02ea) (w 0x17e423984aa8083 0xfe41fe821b0446 0x106020857c8297 0x27429f80450481)) (q (w 0x15f40f985f50146 0x151c1fc802b0796 0x55c0a781db07f6 0xfc0208231041a) (w 0x15f2015c14b0372 0xac0aa846303d6 0x1040ab8231041a 0xae0a5803f0372))) (q (q (w 0x171401582570e55 0xf8c2ef404184ce 0xe240154045807e 0x53632585f88057) (w 0xfec1e1812b0056 0x9a4022847707f2 0xf12015c28b0082 0x532020c3f9008a)) (q (w 0x104095814f0de6 0xac01f83fb07f2 0xac30185e68057 0x3e428b403f8446) (w 0x8d401f85f103b2 0x15f201fc1b90446 0x474270404188a2 0x4bc32540458166)))) (q (q (q (w 0xfdc1d685de829f 0x4bc0a1811507f6 0x179c2b383d50372 0xc7a020c0410056) (w 0x17120edc25f015e 0x129c23a835d0c02 0x179c1fc83fd0946 0x1bac2fa425f8056)) (q (w 0x97c10d8231041a 0x19b41c8425f8372 0x124c0f5834708c6 0x12e42be8237041a) (w 0x55c07d86630436 0x97c22781dd02aa 0xfe41fe816f071e 0x1040dc83f702ea))) (q (q (w 0x174c25785f48083 0x86c13e41558082 0x4bc0fb415787f2 0x97e106848e82df) (w 0x6e41fb83fd0462 0x1042e9815502ae 0xfc2fc40418bea 0x1040a6403f8082)) (q (w 0x179c01f8567025e 0x6e4058402b8056 0x10602386f0807f 0x1cc20a6c41b0c6d) (w 0x11442b3415586ca 0xb7e16f863682af 0xe52181c3550605 0xfee17083898696))))))) (q (q (q (q (q (q (w 0x87e112821f09ad 0xbdc106818b0a2d 0x17c425984570dd6 0x83437f84928317) (w 0x8961fb83fd0462 0x7fc30a83310b69 0x2ac0fc445180be 0x7342b3851708a2)) (q (w 0x88c2fa82250392 0xac1fb83f90316 0x12f20c5c5f50446 0x50c0a380af003a) (w 0x1b140cf81fd09fa 0x138c26084f50842 0x1ea0fec59b07e2 0x5d427280cb00b2))) (q (q (w 0x3bc15f81ff0516 0x5e4115828f0cae 0x62c2be407b82ea 0xc0c2da418b8ba6) (w 0x17e42e985f5095e 0xf7c0ab418b8316 0x97c2fa4157879a 0x12dc1fb83fd0162)) (q (w 0x62c2fc838f0392 0x3ec14a4225887e 0x194c15c81fd04bf 0x53c111849f0d4a) (w 0x8940c585f906ca 0x70c28b41fd8ace 0x3fc15c8295046a 0x1ec0cf865301ee)))) (q (q (q (w 0x2ac0fb849f0d4a 0xfc424e87170446 0xa2c1c7838d0b36 0x17e41b28317051e) (w 0x62a03dc1fd0316 0x1ec2be41c381f6 0x179c0c1871a80f7 0xd741af814b0c6e)) (q (w 0x18bc1a382d90722 0x8dc1fd820d0926 0xff410e82210386 0x62c2cd83f707e2) (w 0x62c0e486270392 0xd1c07d83948297 0x12b422b848d05a6 0xfe41fe814b0be2))) (q (q (w 0x62c03d802b07ee 0x60e1a486368297 0xfc41c9839105b2 0x7f60c583fb0b36) (w 0x7f41b1835f0c6d 0x8cc0cd81c5043a 0xfec2cd83f1046e 0x1140f941fd8316)) (q (w 0x224035873509ca 0x124c1a3839505a6 0x17c0e181fd041a 0x159c28b81ff01fe) (w 0xfdc1fe814b05d6 0x17d40c5857d0056 0x70c1ca40458be2 0x115c24682d3068e))))) (q (q (q (q (w 0xfdc1fc83fd095a 0x18da015c18b0056 0xac2fa414b843a 0x41a015c07b008a) (w 0xd1c3aa40458436 0xac2e285b5000a 0x25203dc57d0316 0x3f41eb4107841a)) (q (w 0x70e145826a8317 0x11dc0e1822b0e91 0xcb419183250c1a 0x5e40ba85b505fa) (w 0xd7401585c5051e 0xac2e280b900f6 0xac0ab857c8057 0xaf415984468057))) (q (q (w 0x8dc108821e80f7 0x5d625884a682af 0x8d20bcc1cd0891 0x19ca0abc08b02ae) (w 0x70e23984350452 0x1afa0fec1170285 0xae422142258392 0x1ac024426b8562)) (q (w 0xa2e0e086cc8093 0xa3e25784ad0ba9 0xc7a158c47b0da5 0x13413942b3815a) (w 0x4bc1de425d84ba 0xafe23283aa8573 0xc0e23984350a7d 0x7e21ebc3e10755)))) (q (q (q (w 0x72422443f1815a 0xf5e1d283d687ef 0x15e42bd83290afe 0x5ee015817a87f3) (w 0x19721fdc02b0c9d 0xac00743fd8056 0x560158014801f 0x1c0a00cc02b0031)) (q (w 0xac38244358056 0x1146015875a888f 0xb5a25ec02b0c0d 0xac33242d78056) (w 0xae612d82b88057 0x110c21281bd0891 0x138605984fa837b 0x135a271c00f0ab1))) (q (q (w 0x6427d44e58442 0x6400a85288a2f 0xf9c39e4529801e 0x542714547823e) (w 0x6427344e38032 0x8a43ab4567801e 0x5ea2cdc3fb0afb 0x1d3407945b58452)) (q (w 0x5fa03ac0b700ea 0x5428b417f87c6 0x3ec32d4517801e 0x44408681ee8b8b) (w 0x118c11486948ba7 0x3ca2efc1ef07f6 0x11cc11384a7059e 0x1d621fec3fd02f6)))))) (q (q (q (q (q (w 0x8a425345e78452 0x11cc114854c8be3 0x17d620a84a68a9b 0x187a1fec5e707f9) (w 0x5fa2cdc4ad0b36 0x75c0bd417f823e 0xf2400d41d783a2 0x16402f805d0a26)) (q (w 0xe0c1c586868a27 0x12bc25885fa8bcf 0x1754147872e8bf3 0x542b3428f88f2) (w 0x8840df82348acf 0x4d402c81588c0f 0x1856347850682b3 0x187e25982ed073d))) (q (q (w 0xafa20fc41f0889 0xafe39783e70806 0x19c231dc101019d 0x10ac1e1411b8236) (w 0x5d61be81748c97 0xeb2327c4b30e5d 0x5ea32bc40307ce 0xfec36f86a30ce2)) (q (w 0x19760af81630346 0x13ea2efc5df03e5 0xeb2331c05d00b2 0x174c2ef42b5856a) (w 0x126c20a83c28bbf 0x47c31e865c8ccb 0x7cc0ef86248c7b 0x10e4255462583da)))) (q (q (q (w 0x17402c82448cbb 0xf241f3863d0cae 0x11cc29f466d823e 0xe9432b46718866) (w 0x5ec015864a8cef 0x13fa015c46508fa 0x6fc20f44ff80b2 0x138605b84e0883f)) (q (w 0x12aa1e2c4150789 0xeba167c0f3059e 0x12040bd43af88be 0x4fe0d1813e8c97) (w 0xf12347c2f30745 0x87427243c584ae 0x43432b854a89cb 0x128c16586948caf))) (q (q (w 0xcdc27144a388f2 0x10e02183c68d4b 0x43408986d10a79 0x1aac2b046bf879a) (w 0x19de08f86768d57 0x1afe1ed86bf0a95 0x1b162f083cf0bb5 0x16d21e2c12b0789)) (q (w 0xf843a145b5844e 0x10ee21d86728d9b 0x19ce24684650e39 0x14a236fc29709e1) (w 0xa7c2c546eb8706 0x10ee251843a853f 0x1232102c205042d 0x10640a6429f853e))))) (q (q (q (q (w 0xf1e13283c6829b 0x1e403981b50ddd 0x6d601786ca80e7 0x89220cc32d0ebd) (w 0x44c32b422587b6 0x195e1ea86fc8947 0x1892336c1ff0cd9 0x4403a46258e1e)) (q (w 0x1d61fa814c8023 0x1922039c1ad00e5 0xa24008414d8dca 0x1a5418184508023) (w 0xc0e1138434835b 0x192623c853d0452 0x11e40e183030555 0x8a432e4695895a))) (q (q (w 0x6fc261465d8716 0xfec31246cb838a 0xf3c1ea85688c4b 0x157c1ed85d4879f) (w 0x1bbe1ef856087ab 0x1482378c3df0e81 0xf1424f46bf8d7e 0xd9432983c583ee)) (q (w 0x1bce14d82528ca7 0xe761a783730739 0xe94366818f0e39 0x1bfe1e985da8dfb) (w 0x8dc0dc866108b5 0x1c0e1e9857a8e03 0x1b261fd86c902f5 0x44c2a984270d4d)))) (q (q (q (w 0x1194248410f821e 0x1a9e1ec857e8227 0xe8c274829d0e25 0xd642b3439d873a) (w 0x161c305470586a2 0x1cc42b4458788f2 0x1bde0dd86f68e1f 0x1c6e25984ad0bb1)) (q (w 0xdec38ec07101e5 0xd3c1ab862c8e6b 0x103412583b086af 0x1d060e2821e8e7b) (w 0x4861d281210cf1 0x135e107821109ad 0x19e61198741046d 0x6b219ac3690669))) (q (q (w 0x11e423984af06fa 0xda602b8048835b 0x8be106822f0479 0x95211ec2ef0c59) (w 0xa6c16082fb097a 0x117423286648e83 0x1d0e0e381488ccb 0xa4400a8019047d)) (q (w 0xc4a3a4c2510496 0x3c22380190486 0x194a223c291002a 0x83432f474d8446) (w 0x1d5e17f87488cbf 0xe2c3acc35909c5 0x26c39084510706 0x11e429284ad0556))))))))) (q (q (q (q (q (q (q (q (w 0xd443ac472188e6 0x85e10382168eb3 0x20e01780290105 0xa541c986c30dc1) (w 0xffc16983f68dc3 0xe6a3adc48d0746 0x12f42238681059a 0xc54126802f04a2)) (q (w 0xb36198830f05fe 0x1d7e0e481cd0a09 0x9c417d825706d1 0x441cd82d30536) (w 0x25c1864761848e 0x3b407987610412 0x95c395806b0662 0x15fc1ec861506d2))) (q (q (w 0x2942ac82010272 0x8062c18223013e 0x164283875f0c41 0xd5410080d30e66) (w 0x2942ac857f0662 0x4042c18223013e 0xa428485588403 0xc0408080cd019e)) (q (w 0xcc410086b30e5a 0x8d411782308403 0x141c1ec81cd05d2 0x2943a782cd08ce) (w 0x40405980b70ab2 0x15fc19883550446 0x8062bb82010b06 0xa44121823f09b1)))) (q (q (q (w 0xbcc00a800f0032 0xd541d184e90a06 0x404104c4b30662 0x15da1b4c201045f) (w 0x1362100c201045e 0x3e4286450984aa 0x1cae10085728c2b 0x1bf620183e10df9)) (q (w 0x1cce28e82f108ad 0x12fa185c30b0761 0x8a42284227844e 0x11ec3a4476188f2) (w 0xc5215fc72f057e 0x11e4305858b054a 0x187c1658456854b 0xefc2c1461f85da))) (q (q (w 0xe2c2be476386aa 0x1d9e17885108ecb 0x1da60dc81c708ae 0xd5439784670eb9) (w 0xd441ac86868ed7 0x75c229817a8edf 0x100c232847d0236 0x102422341d787ce)) (q (w 0xcc405385030c12 0x134427b440986aa 0x13463b084a688a7 0x1cb423785a504a9) (w 0xcc43ae80a703fe 0x1d3c28444f786aa 0x75c15f450386aa 0xcc405382a4857f))))) (q (q (q (q (w 0x90c26c42a586aa 0x3743ae82168a13 0x3761aa862b05fe 0xdc4302875d0409) (w 0xde41988399058a 0x4ec13283ca842f 0xcc43204265886e 0xb161aa8479053e)) (q (w 0x18ac06e82170e25 0x140a1b8c3550b0e 0xd5414f829d08ce 0x8141b5843a886f) (w 0x8161aa862b0b0e 0x1b221b5c3790ce1 0xe2c3754215842a 0x10d4113852886f3))) (q (q (w 0xde42cd857d06a2 0x1c7c23c85410af6 0xd441c1859a844f 0x15e432484bf09d6) (w 0x8a1bcc71f0a7a 0x10ee0b4843583a6 0x1b84300819f0e49 0x3ec057849f03ee)) (q (w 0x15b433e87170446 0x1a2a275c3170aca 0xb741c4450389ae 0x8840dd82348713) (w 0x14a626985038a06 0x55e36184d302ad 0x1d0a0a6c6010299 0x135c11b45a580a2)))) (q (q (q (w 0x85404581970c0b 0x1b0c16a834709a6 0x127414a83930722 0x15e42f2836501f6) (w 0x177429e85910ac2 0x8a1bcc3790b9a 0x1d94181464180e2 0x55a181c479097e)) (q (w 0x19c614a86498dd2 0x115a045c08b0c09 0xe4c11b82d30372 0x1ae40f483128c0b) (w 0x6e40e3873283d3 0x7a43a48431046e 0x160c2a9821501f6 0xefc201843f0c32))) (q (q (w 0x834397847b08ce 0x3ec30246198c62 0x8342018499082a 0x126630c83650c62) (w 0x8ea30cc3650ea9 0x8dc11981b90436 0x100c2c184e3085a 0x114302423b841a)) (q (w 0xa441fd842f0466 0x11610684030da6 0x10c4216855307f5 0x6e43308456885b) (w 0x114216842f846e 0xd441a384030476 0x11624c820d06b2 0xd7c11dc2dd0c6d)))))) (q (q (q (q (q (w 0x8441078391072a 0x10c42d385f7085e 0xabc092817b032e 0x154c36985830616) (w 0x190c311846508d2 0x100c07d80450d32 0x12641ac8351068e 0xde424c83470c32)) (q (w 0x15dc29c8302808b 0xde421f828f0ede 0x1da4058428f808a 0xfec0f487490862) (w 0x1cbc233847b0aee 0x157c29c83790806 0x834022828f0bb2 0xc0e0a785ce83d3))) (q (q (w 0x10ea216c55f0dfa 0x3dc07c851105e2 0x10c43b48079046e 0xd643b7842d07f6) (w 0xde4201820d03d2 0xa3c2ec855f0a72 0xbc421a41e9808a 0x8d407b80f90a22)) (q (w 0x10c43b480790446 0x15dc185812502f6 0x119423483590ede 0x7a434c86430c62) (w 0x14e42af828f0bb2 0x1161bc8403008a 0x13920f4c1c90bc1 0xd7c2c5829309a6)))) (q (q (q (w 0x1c3c0e2847906c6 0x155c2b285690ada 0x114119823703d2 0x52a147c0fb041a) (w 0x15942b481c505c2 0x7a40a5c19b0aae 0xe441ca836306be 0x3ec10682370466)) (q (w 0x66e022828f068e 0x19e422085a909a5 0x55c2b441e9846e 0xe4c14a86e903d2) (w 0xd9424e86e501ae 0x114106819b01f6 0x8cc0df84d68337 0xb8426984e5046a))) (q (q (w 0x3ec1c8839506be 0x1c1420882af02fa 0x188c24882a9068e 0x15a42b2855708f2) (w 0x7a433e827883d3 0x135a0f4c3170ad2 0x169c0d0834909a6 0x12441ff8479088a)) (q (w 0xa541a382d9092a 0x8dc11283910726 0x22a13cc1c9046a 0x169c17081a109a6) (w 0xffc23c83f7088a 0x72411284950922 0x18dc0d084448117 0x8442c881a189e2))))) (q (q (q (q (w 0xd8c10181c9044a 0xd1c1ca82e106be 0x9e41b1835f0116 0x72411b82350406) (w 0x3ec0f486ab0bc2 0x35c33881e88117 0x22c1b2849d0dca 0x22e022819b01f6)) (q (w 0x1a2a011c0ff0045 0xa541a482d509a6 0x167c10683910726 0x35e02285690bde) (w 0x1ac405580ff07f9 0x17a4097823703f6 0x161c3b084a508e6 0x66e23c85690a96))) (q (q (w 0x15fc1fd84390be1 0x66c1a883590e26 0x152c10680d706ba 0x35e07d80450bfa) (w 0x8dc0e086e90299 0x3ec2b4820d06ca 0x182a06bc04501ae 0x158c1a383cf0daa)) (q (w 0x52c2398415072a 0xd8c1af84a5094e 0x8cc10d873106ba 0x1142b68479046e) (w 0x1af40aa80d7041a 0x35e07d80d7041a 0x6e435880710045 0x83c110823a8047)))) (q (q (q (w 0x8c11b82350422 0xabc07d85ef0b3e 0xe541c8835f05a6 0x1c4c1a3840f0ad2) (w 0x3ec311840d06a2 0x8e2fe84790922 0x12742f7859f02ad 0x15a41b286e9052a)) (q (w 0x11404580d70046 0xd1c2e2402381f6 0x52e2b684790922 0xd1c222810b0721) (w 0x11e4311849107fe 0xd7c17081a08217 0xd1c1c8839506c6 0x8442c1863304f6))) (q (q (w 0x86c0858203044a 0x8d435e80010392 0x22c0a580fb0392 0x114378802301ae) (w 0x22c07d81548117 0x22e2e680238046 0x173c06bc25b0d9d 0x14e42bb83fb0386)) (q (w 0x176402283d50abe 0xfb4339410b8046 0x52e1da86af07fe 0x157c0a6c1c90161) (w 0x1142ea820d0216 0x86c250410b8046 0x7408b41558462 0x195c26a8143099a))))))) (q (q (q (q (q (q (w 0x193200ec41b025e 0x742e784730716 0x10540aa8211041e 0x157c0e485d1088a) (w 0xffc02285d507aa 0x11e4248876f0c46 0x76011810b0bb2 0x14b413286af0b9d)) (q (w 0x28405486c90d0e 0x103c206845d08f6 0x1244089827b07fe 0xb7a050c539092a) (w 0x84410780e1066a 0x17442c68231046a 0x72420f83f7055e 0x3ca089c3ff0446))) (q (q (w 0x14440d280790166 0x3e4025835d050e 0x524314826501ee 0x14e40a785cf046a) (w 0x49c0bd80670446 0x11f41858115024a 0x123c22e846508d2 0xd1c1ac876f0226)) (q (w 0xf5429c85770142 0x17540e4801d0216 0x22c011855f008a 0x8cc0e284e4803b) (w 0x6fc3174023846e 0x134c011820d09ae 0xe241b1835f008b 0x15942ab82e50e62)))) (q (q (q (w 0x1aac033c56901f6 0x742b68479095a 0x155c2754079871e 0x1e603c84970117) (w 0x1922050c0550195 0x1b942fb40b3893a 0x44e11285ee8217 0x1aea08bc06f0875)) (q (w 0x2ca0aac6bd041a 0x1e4059c0fb06ca 0x12b42f285910bba 0x97a0abc38f003a) (w 0x17940ab819b86ca 0x55e1c7801d095a 0x12dc23c80fb02a9 0x17840e4838f003a))) (q (q (w 0x1e60ab86ab00f2 0x199c138804f0491 0x594278415785ca 0x55c12d81bd084a) (w 0x12ec26084db09ea 0x4172818107ea 0xecc1d283ec82af 0x91c1ff81150762)) (q (w 0x14435484490292 0x17bc29441658396 0xefc0d0c5690303 0x1cc41c4800100f2) (w 0xe4c16a83910692 0x134c281808a834b 0xd2416a81a50216 0xe2400083910726))))) (q (q (q (q (w 0xefc23c80668117 0x55c0c0406780f2 0x403c83bf00ce 0xd7c1b183650712) (w 0x17dc29440678116 0xd7c033810b8cfa 0xc5c045836506c6 0x682033c3890002)) (q (w 0xd7c0858001095a 0xe4417282d506ca 0xe240338347072a 0x41c7801d062e) (w 0xd7c1a4839080cf 0x19e07d80668117 0x5ea043c20d010d 0xbc4214843b030e))) (q (q (w 0x11f423d874900e2 0x1b3407f80870926 0x100c1d283ab0496 0xe4c1a382e70a0a) (w 0x1afc1e6853b0722 0x12b42b6807900ce 0xf7c07d838f003a 0x1e603386f100ce)) (q (w 0x19f2043c19b0165 0x1e437884ad07be 0xe3c00e831700ce 0x1c84087821480cf) (w 0x1e611383e50386 0x85402f80ff039d 0x1e42c185530a3a 0xb4c03382e70c02)))) (q (q (q (w 0x1e61c883470726 0x18cc059c1ff0c49 0x17c07f81cf0b06 0xb4c03382e70a3a) (w 0x1e425685530726 0x114c210407981f6 0x67c30082590266 0x1c5c0fb849f015e)) (q (w 0x10fc03381410446 0x18d4059407980f2 0x73c085c54b0afe 0xb9c28c805f01fe) (w 0x1e403387310267 0x135a03cc39305a6 0x55e26980230c0e 0x18f203cc0fb00f1))) (q (q (w 0x60602f81ff07c6 0x14f42bc80a70165 0x19c2f284ad0afa 0x2ce03c836506ba) (w 0xe2426984d70045 0xb941c480448047 0x17820c3c001008b 0x423c85dd008a)) (q (w 0x2cc03c835f06c6 0x18940cb80228337 0x18cc2fe855303fe 0x2cc0cd85f70b06) (w 0xd8c1b2800100ce 0x1c02011c07906be 0x2ce34c8347041a 0x100c23c83bf095a)))))) (q (q (q (q (q (w 0x9c400f8248832f 0x65c2c1419b84ea 0x19420cfc3e70cda 0x15342ef85e90e72) (w 0x18d4085811f03fe 0x61a085c4790afe 0x67c08586d708f2 0xd7c1ae83650046)) (q (w 0x42e033807906c6 0x4ce16982e50265 0x7fc0f784690089 0x160c31985fd023e) (w 0x67c099810b0bee 0xd9400080670046 0x8e03c835f06c6 0x14c26282b3000d))) (q (q (w 0x76c1388275003e 0x8a00fc00104b6 0x1161e9802381f6 0x11e420180b3077d) (w 0xf340cb86fe80a7 0x140422c40798046 0x86c1ae82350372 0x1e421382ab0136)) (q (w 0x11e401183cd095a 0x26e3a8802280f3 0x1a9a059c5490045 0xc6a03cc02300f2) (w 0x17b41b2839304da 0x160c3a6857a8217 0x11403c8023079a 0x4ce256822680f3)))) (q (q (q (w 0x125c099810f0d29 0x1792087c023079a 0x19dc01183cd0e9a 0x8c033810f0216) (w 0x18f2022c04500f2 0xf640ff83c909fe 0x2cc04d8121079a 0x11401183cd00ce)) (q (w 0x17b2011c0fb00f2 0x53c38d404587a6 0x8c2e7801d0abe 0xdb407b865e80cf) (w 0x29c10482ed0862 0x15e403384b30812 0x19c1aa84b3042a 0x1e61f5853d0af2))) (q (q (w 0x187c1cf82f309c5 0x2c431481b906ba 0x834111823301ee 0x1ca423d84b30e8e) (w 0x1e43b183550806 0x19c259876b00ce 0xb4426b406780f2 0x173c06b855e80f3)) (q (w 0x26e03386f10046 0x2ce344835d0ea5 0xe64085c35d0c01 0x19c1aa8331086e) (w 0xcc42c7410f8136 0x3742b34133814e 0x18ac2c3840d042e 0x15b20c3c3550a56))))) (q (q (q (q (w 0x15a419881870166 0x10341b840b386aa 0x4041ce41978a56 0x191a0cfc33106aa) (w 0x11e4315875b041a 0xa7415841a18392 0xd5427483a30eb6 0x16a40be86de834b)) (q (w 0xaec0a586af0d8e 0x7240d08583082e 0x2cc1aa8331033e 0x26c08786f10002) (w 0x3b43af40b380ce 0x1abc03b835d0156 0x180434e80df0e92 0xfec1ff8251047e))) (q (q (w 0xc0417f856d0426 0x61c1b686090e5a 0x15a405383310eba 0x17f203bc3550a42) (w 0x692076c197029e 0xdb40d0820d0c8e 0x7241aa80a70662 0xe7c0c286468297)) (q (w 0xd7414b82d309e2 0x1a2435786c70b52 0x7240a584170576 0xd54000807701da) (w 0x19c378810f0166 0x12bc2f240778136 0x53c04d80770167 0x105c2a240ed8ac2)))) (q (q (q (w 0x52e2b4856d021f 0x91c1d5846b09b1 0x5f61fb827107fe 0x1474082810b0735) (w 0xcc40be82d305d2 0x42e2fe825b06aa 0x42a0bec0a50415 0x12bc378814b029e)) (q (w 0x19c1f6807701da 0x3b62ed80778136 0x772085c0770af5 0x4141778089034e) (w 0x14cc28a806d00aa 0x944084874907ba 0x1cb423582ff048e 0xcc408580a70eba))) (q (q (w 0x15042b1835507da 0x19c04d80770bd2 0x1184102406781da 0x1b6257852f054a) (w 0x179203bc0230b99 0x8bc03685e1021e 0x1b12036c0770662 0x1b603b806d045e)) (q (w 0x128c1aa82bf0c9d 0x944296409b887e 0x3743a4872c81db 0x18ac2578331042e) (w 0x416295840f06aa 0x543a482910a11 0x85c06e809f014a 0x18ac2578331020a)))))))) (q (q (q (q (q (q (q (w 0x14ac207840d06aa 0xc7c0fa83bc81bb 0x26e259809a820b 0x12ac29681a902b1) (w 0x1a1c189838304a2 0x42e114865d0ede 0x11bc085810f0bb1 0x7bc312846308d2)) (q (w 0x7fc2ea846d0e7a 0xf24336811f014e 0x1b41e985390aee 0x1dca085c02300ce) (w 0x160c359811f03fe 0x18ea087c3310c66 0x180c2bf863503fe 0x43c111869d0156))) (q (q (w 0x42c04d833101ba 0xb12036c06700da 0x17b4117810b895e 0x43e03680230b9e) (w 0x1b4011822f0b9d 0x83401f81608297 0xa0c0f68059026a 0x1cb4312846f049a)) (q (w 0x1d740ff84f708fe 0x52c1f4857b014e 0xcc41aa854100ce 0x43c03680230b9e) (w 0x7fc237856e807f 0xfc2bd811f0eba 0x1b42e7835500ce 0x13e41fd403f8046)))) (q (q (q (w 0x42c1b44067890e 0x1dc01f8023045e 0x42e117807680db 0x1b408580b30265) (w 0x1a0c1cd40b380ee 0x7c43a082c7041a 0x93401a81af088e 0x118405383310012)) (q (w 0x1d7417f846b08de 0xc6a087c22307de 0x3dc1cd835d078a 0xa6c10682230466) (w 0x43c39382550926 0x29c396803f0166 0xd543ae84670662 0x42c1f7807700da))) (q (q (w 0xa0c080873a8167 0x11fc39685d3049a 0xcc405381ff09ee 0x1b6059806d00ee) (w 0x1de23c84730d19 0x7c2059c0230aed 0x202085c4930752 0x19c03782d30a46)) (q (w 0x3243a2406787f6 0x185c0f6817b0276 0x119c234847d0cca 0x144407f80670926) (w 0x157c29c81b9038e 0x13c03c40678e36 0x5241188079825a 0x6d412e80670286))))) (q (q (q (q (w 0xeac1f88115048e 0x100c1118109075a 0x1b41d2871b07c2 0x742e8858d007e) (w 0x8c2af83df0166 0x90c05b80ea80cf 0xc4c0938301012e 0xe0c34387490e7a)) (q (w 0x19742a6807301ee 0x84c1fd82370452 0x1b41d28317041a 0x11e401180b30a72) (w 0x192a064c03f08e6 0x111420a85e70a9a 0x124c1ff840d081e 0x72423c84730192))) (q (q (w 0xfc03385d5096e 0xf7c00e853900da 0x522033c0230abe 0xf7c058814300f2) (w 0x71c3b3845480f3 0x91c12e80790372 0x88c1d5811507e2 0x1c6c1f084290d9a)) (q (w 0xf7c2e8858d074a 0x440f080ec80f3 0x49407b830b0762 0x120410d817b046a) (w 0x10cc2f3865d0956 0x175425b81c908e6 0x1214244848300f2 0xe9403383590ede)))) (q (q (q (w 0x7429c803f00da 0x29c011855f0166 0x164296401d8166 0x2cc0ff83c90c7a) (w 0x8c00e83e30242 0xec200ec03f00da 0x374100406784a2 0x8e036803f0046)) (q (w 0x1e611f826507f5 0x14842a5814d0aa5 0x193c085820d00f2 0xc0417f82510e92) (w 0x1cb4230846708de 0xcc4053875d01ba 0x19a03cc355074a 0x1e40114067824e))) (q (q (w 0x1e601f806d003a 0xf1a011c0230039 0xbfc12187490272 0x1acc39684610602) (w 0x174c1f18121074a 0x8c19881ff014e 0xfc036801d00f2 0x8e07e870c803b)) (q (w 0x14ca01fc2230ad9 0x11ac23080290d3e 0x3f433f406d8c2e 0x1ad2058c20d00f3) (w 0xd341cd40b38852 0x5f418640c986e6 0x11c09e40dd862a 0x1d4a023c3c30782)))))) (q (q (q (q (q (w 0x1cbc2db40eb869e 0x16da076c5af07b2 0x166c1ff84150886 0x14c42b9848d09a2) (w 0x11ec075833101da 0xd3c080839f05a6 0xfdc0c0861c8213 0x1cac246829f07fe)) (q (w 0x10fc30182fb0b62 0xd3c23d82850512 0xb4c19785ab071e 0x16ba085c3310b76) (w 0x88c08585b70c9e 0x4041cf81090b76 0xd3c075833101da 0x7427640eb88f6))) (q (q (w 0x3ae1b980ea81db 0x14fa03fc0e500fd 0x107424f40e588ea 0xf4439b410986ce) (w 0xae1f2802a8217 0x43e12082430641 0x37c148838701dd 0x13b407383510456)) (q (w 0x5dc0b8816b0432 0x37e05c82a3047e 0x3dc07f867f0035 0x13b200dc20d01be) (w 0x139c285801b000a 0x37e17481648037 0x4ce26184f30801 0x138a09dc01d0b59)))) (q (q (q (w 0x15ca09ec38506fe 0x1b320a1c575003a 0x3b42a7414b8806 0x3961ba80e481db) (w 0x15ba0a6c2230935 0x586086811103fe 0x4c006801701d9 0x58400d81f081db)) (q (w 0xcb429285270d42 0x43408884ed05fa 0x4c00680170a16 0x10341d8400d81da) (w 0x11e425686988027 0xcbc05c863e802f 0xdec08080108037 0x2d411c824481db))) (q (q (w 0x117c19683250c1e 0x174285410d88d6 0xd8c269411180b2 0x2ce13080b282c3) (w 0x160a0b2c3a70621 0x5ae2dd85ff0eda 0xe5417380ff0a39 0xc3c1a380cd01ee)) (q (w 0xcb418880350816 0x17642dd863305fa 0xcdc16b417182d6 0x95c22a83230596) (w 0x9cc0dc85fd05a6 0x15b40a481b104ee 0x594265830f022a 0xd420583a9048e))))) (q (q (q (q (w 0x18cc17e832d0622 0x12c0b585d90b76 0x1bb428e416582e2 0xc44123816500be) (w 0x16ec31982fd065a 0x5c4025816b0bb2 0xcdc163874882cb 0x11dc0b5c66b064e)) (q (w 0xd42058165008a 0x154c1968311061e 0x11631985bb05fa 0x59623b82fd02d5) (w 0x5ae16482cb0645 0x6ba04cc4690131 0x1142f240438086 0x5c61a9868e808b))) (q (q (w 0x17fa0bbc3010e31 0x16ec02285cb003a 0x5f61bb8696808b 0x16020c0c0b5064d) (w 0x16620a1c3170286 0x2d42ac41878496 0x2f408740b58176 0x1a9205fc66b017e)) (q (w 0xecc30784c7080a 0x2d40948559075e 0xc4406e80a5013e 0x11c206ec2fd065a) (w 0x2340488325067a 0x5940498470811b 0x23418783110672 0x2361d2847705fa)))) (q (q (q (w 0xf5a048c4770165 0x138c049c749080a 0x4842ac808d0122 0xe942aa857f0d82) (w 0x149438183df07b2 0xd12059c579079a 0x1d241c080db0132 0x26617e8309060e)) (q (w 0x2f404883d307f2 0xf3436081210ab2 0xf642bf83df0aaa 0x2cc2bc8703074a) (w 0x2e005808c8167 0x11c421e817303c5 0x99c19e813d0796 0x11dc17e80410c1e))) (q (q (w 0x8e42ac4041850a 0xbf4292800b0082 0x2d4193400b874a 0x27c23b855904ce) (w 0xc3415483b10062 0x2c27187490996 0x1c52005c3a505fa 0x11dc17e800b04c2)) (q (w 0x2f404c400b865a 0x24421f83b507f2 0xf8436081210ab2 0xfe2018c3a50016) (w 0xed4018808d0e92 0x4842ac8091087e 0xe9400583e10d82 0x1d2418840318a4a))))))) (q (q (q (q (q (q (w 0xbf4196809f011a 0x104388828c8083 0x14941288749016a 0x372020c47705fa) (w 0x2361f083d7080e 0xc4046832d0081 0x2e00583e10122 0x15ea018c13d0c19)) (q (w 0x160c2aa800b029e 0xcb412880b50062 0x1062020c2fd0496 0xeb422a815302a2) (w 0x186c16085590652 0x434020843f02d6 0x94405a832d0646 0x88c3108506811b))) (q (q (w 0xea40ae81b903b2 0x15dc08384928133 0x160404d875908f6 0xcb401885830446) (w 0x2d43a482fd0496 0x26204dc2510082 0xe0434b85a100b2 0x160c29287490136)) (q (w 0xcb412880b50062 0xc602082fd0496 0xc601883870119 0x180a020c5b501e1) (w 0xe1c271408d8446 0x95c1db40998702 0x27e23a86dc8137 0xa048c3e10121)))) (q (q (q (w 0x29435b400384ce 0xc341258098816b 0xcb42c087590af2 0xf9c018409985fa) (w 0xedc097859d0aaa 0x2c2bd80b30776 0xc8c12b80318af2 0xbf43ac830d0132)) (q (w 0x39c2c180b9065a 0x26c19140998b02 0x15ec2bf859d0632 0xeac1f385548137) (w 0x2cc1dd8031025e 0x1604201800b0af6 0x117c19182570af2 0x26417e84c70136))) (q (q (w 0x39c2c185790016 0xe1c19680b90166 0x6cc326400b8132 0xc623c84a508a2) (w 0x46a04cc2230315 0x94a04dc3a507c6 0x1c2a017c02f054e 0xe4a059c269058e)) (q (w 0x8c137851b0d0a 0x4540168027028a 0x93403282ac804f 0xb41c58516805b) (w 0x146c07d8391068e 0x9c0f8820d00f2 0x112c1ae85d70636 0x4ac2fc844d089e))))) (q (q (q (q (w 0x109c1e587230956 0x2a41f783eb087e 0x11c417f83cd0ad6 0x3c1278012804f) (w 0xbbc0424013824e 0x1d241d5402d80e2 0xf5c28f814a810b 0x2dc05040a98806)) (q (w 0x2de1aa83568143 0x60205ec1030e69 0x340eb40dd860a 0x40e1f9813281e3) (w 0x2fa015c45d0055 0x341fe40bf88ee 0x37e0a080de820f 0x11a086c1c70c41))) (q (q (w 0x43e22a83c30346 0xe940bf811f0569 0x4861ef856a8237 0x43a094c1690d59) (w 0x11dc093811f0de6 0xf841eb86cd074a 0x34c01e817c821f 0x6c19781010d26)) (q (w 0x742d8403d8172 0x772099c5c101a7 0x156a09ec16d02e6 0x145a0a0c56b003a) (w 0x3bc25f81710676 0xdf408083310962 0x54619885b881df 0x178a01cc0390d2d)))) (q (q (q (w 0x40406a4153824e 0x54c2c0415d82a2 0x6240c9808082a7 0x2cc29b855101d2) (w 0x150c095821b0bd6 0x11a40ef81fb03f2 0x16e42ff856f08c6 0x2ac05c85c9063a)) (q (w 0x1e428d80ff0196 0x54c23681f3041a 0x241c7856b0a9e 0x2c428d40098146) (w 0x15ac004805b004a 0xd7c1a581568013 0xb94398839506c6 0x17cc2eb802581f6))) (q (q (w 0x572058c5fb0b46 0x16e40a885930cc6 0x178a058c0b103fe 0x2c60ff80b10ae2) (w 0x19bc103812902f5 0xc040f086590c72 0x2d423786908167 0x3a606a80b589c2)) (q (w 0x71c03c807f0729 0x15428d867500ff 0x2cc07d856b09f6 0x2ce025854f0162) (w 0x16e02d805509f5 0x36408b822b0179 0xc0432c81870a2e 0x16c23f81310192)))))) (w 0x32608080cd05ee 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,8523368657784918950023),(2,120960709206197),(3,1769950938648330244),(4,9297987774998127878241),(5,14430150836),(6,163),(7,119860593524869),(8,122059683528839),(9,76473007717344430653874309),(10,119860593524871),(11,1148557009375502524),(12,119860593524883),(13,15101255878),(14,16980287575),(15,3837386685927330742288),(17,6510329873),(18,508965038519410754),(19,1563334043309168010079463196050666938625529280622803066967),(21,76473819441644812828483746),(22,8301967175058919096456),(23,14228693133),(24,77380661434359819607441570),(28,549710667369995814319500107908),(30,1013428127484280994),(31,139649251532840),(32,77077212129509544016691342),(33,74357498236005667501834391),(34,17047003262),(35,74357719601440902301991080),(36,7305658333200229924999),(41,633902378470253129724186075168),(45,138548264181897),(48,1031427680908943508),(51,8707894651364685815941),(54,4706091022844227415662247502168201),(57,9076838540038198648975),(58,279808000370424893023302664236),(59,1148557008704381118),(60,53330340814865),(61,508963938873499696),(63,3579028660811978645512),(65,7674732831760427630725),(66,71335183677961896652873934),(67,4685950429614880342057),(69,53332421566496),(70,8523751527),(71,62128917037073),(72,1085494519158989007),(73,72846304058987637320040653),(74,6510067772),(75,14161494171),(76,69825498259473),(77,1139537714687090857),(79,9408979020804720935127),(80,828750302299693191),(84,9335137995816192155860),(88,1135006623242289239),(89,41875002476087071687317556479509930071),(90,623987069653232585772838871177),(91,139103322218702),(94,1013423728363749521),(95,8523395679932774629508),(100,5111763975229203806256178805244049),(105,139103656788055),(107,57181517570089),(110,1108004270018969747),(111,8855468541824639246353),(114,1148557009174143191),(115,17114521813),(116,623987069653232585772838871188),(117,140754468741339),(118,15101190279),(119,77078319244936979051692182),(120,77380587638373577205080233),(122,1108005919353659542),(129,490934144717930540),(130,4058752127208035762239),(131,77380661375799826956157078),(132,572019281593229374),(133,508963388580823108),(134,4161085457),(135,596759038729724023150615363765),(136,963863238788849750),(137,16107003945),(141,70126220964851420994281604),(144,16912810089),(152,1148550411231887568),(153,139103657705574),(157,139103254085719),(158,131953946140840),(159,126455716831366),(160,11275001896),(161,1474647),(165,1139543212379906212),(166,1040494),(167,8523669545),(168,16913277145),(170,626473221911560921771516698656),(172,6789194548878142374023),(174,1135030813504733320),(176,1002763471934474052089535889474),(179,1769972931565568044),(181,1076479072627450006),(183,6912720937),(186,1148550412104376510),(187,972894630655205523),(188,508966138500743185),(189,102266259734690),(191,1040457421158785193),(193,2150175606465101769137225524953132),(197,53330475032593),(198,9445872477612233072813),(200,508967238012510256),(205,1459223459242016838),(214,9408979015306290364578),(237,6912925703),(254,88255421970832235461656580),(260,1139543211977121952),(266,77380587593326032837787810),(271,1819524075560099884),(286,8302016734450324963473),(287,887298196832829572),(298,125358017388676),(309,508966138500735047),(318,1153061708313141438),(319,15053020595190753755202),(320,138553499295951),(323,932334193106534532),(325,3020234784),(347,468427692862636064),(348,495453140528324649),(349,69826572378191),(358,68010194880070014773371013),(359,5172633493308612027649046307143830),(360,1823994134176776196),(367,2292174755704786923710474099212332),(373,9335178463333262827537),(385,1035951068121137193),(398,69825498636310),(410,572007736318550042),(415,8523620400),(416,8191327264454791561351),(417,53330340872209),(437,1148557008704381135),(452,6510190624),(459,9335137994716412084412),(479,1148557009375502556),(484,125906229469331),(491,1085497268072390852),(504,5838979091),(509,1139514621721690274),(517,1144032512986611838),(521,1135039063399170220),(529,13503584177088541343790),(566,1022418282630906004),(575,1026939476591943827),(595,1153061708313116862),(596,118211795779765),(606,1013429776952729733),(611,9076770979996205965462),(612,828755250236260497),(613,972894631594926228),(617,14942340130748496445506),(619,222108462850094),(622,3318085),(623,3318111),(624,16912670852),(630,116558031536260),(631,76170591758970140204089492),(637,138548264091780),(638,5838782483),(641,222108462686240),(645,963850593599782998),(649,99517144834064),(651,138553096519884),(659,12147925126),(665,66498890031610684440100996),(667,77078319285472674971369662),(669,15436415081),(675,72846230123373860933148820),(691,981897982156013608),(713,7969952807730374058131),(714,972885833756622981),(715,959359089606967336),(722,57177356402705),(730,140200551743650),(738,7584096348),(762,1153061707239112815),(768,6912983127),(769,69826572509246),(771,7583686688),(776,10134519894),(777,15906537584),(778,14228258849),(785,1153061709319864508),(787,6510067760),(788,1040478),(789,1148557008301686972),(790,119860996194508),(795,262470492037476332793191841836),(796,959370087072440467),(800,62871780490838325389951121),(801,9445872508951535780027),(802,62129789796369),(809,8560329651540653170750),(810,9335097462319832735908),(811,56628070391816),(812,7748447747163028619411),(813,62128917282848),(817,138549807693961),(818,9261310487120478986302),(820,53332488224785),(822,1139543212245295273),(826,138548129570897),(829,8449599696438547349637),(832,7674566190327676371077),(842,9408979020804250837154),(844,9445872513900143747260),(845,1080990368634232943),(846,6912925718),(849,1022420481855627428),(857,9335065929974743187604),(862,62126433837088),(865,69825498669088),(869,1842034377115516977),(870,1085497268072390820),(872,9335137996365948010660),(876,972895730905170070),(877,8523227183),(881,8117526774614708363397),(883,12684083232),(887,15302197353),(888,16107503721),(890,4990062091780815740251608989368454),(891,69822142816288),(892,981902380337037398),(893,1139540462862303419),(898,9335047913926496157736),(899,122408425186410819356295234),(900,122609976639614),(907,1040406),(910,8191286718314249896081),(918,9335065929974743072916),(919,9445872513900143747292),(920,62128917299232),(927,8892375604550803300525),(932,1031444175731146949),(933,9224480049372071608498),(936,16108011625),(939,1031441426817859781),(946,1153061708514320559),(950,1139534415213011125),(953,950360688592978068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2706100,get4 s2706100 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2706100 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x86c11180ef0bfd 0x1a4174807c81b3 0x88c2ff837d01e6 0x72407c810d0436) (w 0x404066804b0bf6 0x7fc2b580a702a2 0x83409281f080d3 0x86c25a82310b6a)) (q (w 0xbbc1bd80bd0742 0x5dc32c80db0e92 0x16c23f830103c2 0x17ec0e480690a36) (w 0x3340ff856b0a9e 0x1a605381510202 0x1f605381510191 0x36403e810d0a35))) (q (q (w 0x5d203ec1ff0ad6 0x86c11185ff084e 0x71c32b85eb021a 0x1460ff856b00a2) (w 0xbdc09887170bfd 0x1f405580510a36 0x37c2f1405182a2 0x25c020407d8bf6)) (q (w 0x12d409e80630622 0xe8404486810106 0x145c25e837b00e2 0x146c1668353069a) (w 0x1a427080c300fa 0x15ac2a7810100a2 0x54405381ff0242 0x2d406740418bae)))) (q (q (q (w 0xcc4053810102ba 0x198a020c0410bae 0x29c0ff80d50b26 0x29c07480ce80a3) (w 0x1a612885e280c7 0x9c021407d89c2 0x49c12b85eb0b6a 0x7c418f869d0246)) (q (w 0x1184233846f08d6 0x29c2a7807d0622 0x172418e85ff09c2 0x10402880ab0172) (w 0xbfc032835a804f 0x1a41888315006e 0x8340f380790a36 0x29c06184e1004e))) (q (q (w 0x104028856b071e 0x36c277402780c6 0x1fa01bc3010cb2 0x16c28d867501fa) (w 0x9c066804b006e 0x1042b5838f014e 0x2c4004402780a2 0x30427080b90b92)) (q (w 0xde0138041014e 0xe4c199834b02c1 0x22c31b4043872a 0x10c17182db00a3) (w 0x83c0c585030442 0x168c2f982370422 0x15ac0e380f70082 0x3fc28d80a70162))))) (q (q (q (q (w 0x165401c4027804e 0x12a401b854f01a2 0xbf427783370502 0x140538041071e) (w 0x15aa01cc0270b92 0x17ac01c81ff029e 0x13bc2ff80f508ee 0x9c2e482fd01ce)) (q (w 0x1041c780a7006e 0x6ec16a8050804f 0xe2411a820f0086 0x3ec04a828b0a06) (w 0x17242d185f3006f 0x7fc2b58041065a 0x70432b4039804e 0x13d40038167009e))) (q (q (w 0x129c25c843f0846 0x180427e8415057a 0x96c09781db020a 0x17fc23985eb000f) (w 0x86c1118221043a 0xe3c2d185f30072 0x104090832d0b92 0x14601381ff0ad6)) (q (w 0x88c10d838f000d 0x178a003c21d0442 0x17ec213804707c2 0x17d2023c5eb0bfe) (w 0x11c21f81910972 0x17ac29b84650242 0x88c2ff821b071e 0x1c421386f4808f)))) (q (q (q (w 0x72428d85fb00d6 0x11940398047038e 0x17fc00385eb0a6e 0x17cc10d822301e6) (w 0x1724090838f0b46 0x17cc02880370ad6 0x172406380c50b46 0x7fc2b58041065a)) (q (w 0xb540c14007804e 0x140c021828b0722 0xe0c28b829301f6 0x88410e85ff0716) (w 0x1c1ae80390446 0x168c2f981ff0ad6 0x9c19685c90082 0x10c07f8674800f))) (q (q (w 0x138405985030196 0x2c407d856b0012 0x172405385a30be6 0x9c0208007065a) (w 0x2607f80a0800f 0xe4a003c0070b71 0x6741de402785aa 0x2c2b940378332)) (q (w 0x42005c1430aea 0x20415082f90586 0x4603580550112 0xe61d283e10e7d) (w 0xa020c01d0b5d 0x742db40038176 0x11e09d85bc8087 0x1cba020c0410b7d)))))) (q (q (q (q (q (w 0xae04d802b0152 0x124a028c0b90db1 0xd4417f874b03ca 0x2dc10a405588f6) (w 0x1bba02dc4290856 0x135a031c53b0122 0xde04a8235006e 0xcb417e86b30ad5)) (q (w 0x1d241eb40658b2e 0x78400540698806 0x17cc00e85b280e3 0x1f617a823c80e7) (w 0x2a03fc1190015 0x7bc005408183d6 0x22e053800a8107 0x2a04bc1f10015))) (q (q (w 0x274005409b83e6 0x28e051800a813b 0x2a053c1ff0015 0x79400540b1823a) (w 0x2d60ef800a8167 0x2a05ec2130015 0x49400540c1823e 0x316093800a8187)) (q (w 0x2a063c1e70015 0x63400540c98952 0x3661fd800a81ab 0x2a06fc6a30015) (w 0x14cc00540e988da 0x43623f800a81df 0x2a030c0610015 0x149c00541178eda)))) (q (q (q (w 0x47632c800a8233 0x2a002c0050015 0x1b8c005411f8792 0x48e0bf800a8243) (w 0x2a092c5470015 0x19b400541278a26 0x4c634a800a8253 0x2a033c0670015)) (q (w 0x18e4005406d80da 0x4e009800a8277 0x2a08dc11b0015 0x1c005410f821e) (w 0x4f63b9800a800f 0x2a01cc0390015 0x16c005405580aa 0xc4c15483b08017))) (q (q (w 0x16e125846f0166 0x87a052c0a50cf5 0x3ec26980950516 0x88c03b85ba8167) (w 0x29c04d40778436 0x46406741438146 0x54e0e9845682a3 0x4820abc4630105)) (q (w 0xe54308834704a2 0x4f408882e50196 0x1af42ae80c1023e 0x3620aec08b01f6) (w 0x14d425680170eca 0x58432d85c682c3 0xd1c1a883590df2 0x9ac0cd416181f6))))) (q (q (q (q (w 0xd2c26e84d30206 0xccc26b820f0422 0x1cc4303815d072a 0xefc2e383d905ca) (w 0x16242e180fb02c2 0xf7c2d241038b56 0x31428580090a1e 0x22c04d813b022a)) (q (w 0x16f403c850e8277 0x22c067810101fe 0xe320aec13b041a 0x6dc07981030862) (w 0x5ec10c85c700de 0x6e40e4812b0436 0x51404a820701b6 0x12c180811d0292))) (q (q (w 0x3fc05080cb0a16 0x16f41ef80790a1e 0x314308815d0662 0x22c29a8115031e) (w 0x16f2037c13b041a 0x16f203cc3310686 0x3dc08083470cd2 0x71c03c80cf061e)) (q (w 0x184428580090a1e 0x65424582188013 0x2412880670242 0x4f404180b500e2) (w 0x4ec106806f01d2 0x122c20940098116 0x19c0908125032a 0x20c02d813d04a2)))) (q (q (q (w 0x36202dc0c101d2 0x1e42e481b902b2 0x142c26480d10a1e 0x834088805b0c22) (w 0x15740608061023e 0x16ac04585350012 0x16e1aa80468013 0x1bbc03180930acd)) (q (w 0x22c1a040618a76 0xcac080837700ca 0x18c0a0855c80c7 0x19600e856a80c7) (w 0x15b2030c0610de1 0x1842ae406f81ce 0xdc2b1406180ca 0x134c23b8257007e))) (q (q (w 0x1c1415b84c700a2 0xbf40648005048e 0x125c1c4832d0ad6 0x159405c80fb0d86) (w 0x15742ab80630abe 0x1942ae806f00ca 0x11dc02a814a806f 0x1bc429d80610806)) (q (w 0x1942ae856b0dde 0x2ec0244037806e 0x8d436d84d6807f 0xde01b855a8093) (w 0x1561b580b70c55 0xbdc22b800b0265 0x10c309816f0966 0x14c40dc81c9045a))))))) (q (q (q (q (q (q (w 0x1dc0fc400b803a 0x7400586570266 0x18600e80f90a1a 0xaec19a82df04ed) (w 0x15416885bb0042 0x38c0708211041e 0x8c42db820d09ae 0x4cc09681f50296)) (q (w 0x52432b8147022a 0x1cc00e80410002 0x18405780ad07be 0x2e00e86150016) (w 0x10541f082b90265 0x12cc17b845708b6 0x71c02186130a1a 0x7402081b90392))) (q (q (w 0x35c099402187be 0x1561ef801d00ee 0x135c108812d03f9 0x13c02682d1099e) (w 0xfc411a82310016 0x41ef802100aa 0x50c08d400b80e6 0x8c4010c20d0182)) (q (w 0x13600e83e300ee 0xe5c34c80f1016d 0x103c083404f8966 0x16ec257837d0c46) (w 0x13c02ac5b70c06 0x8c434e820d0156 0x2c01b804d0266 0x9f2030c01d0082)))) (q (q (q (w 0x4142dd8415095e 0x184031c21b0446 0x104026813304b6 0x1360058037003a) (w 0x4cc02184b30055 0x7429883d307b2 0x3ac016862c80c3 0x46c32a802f0052)) (q (w 0x73428680c10246 0xe941f1802b0b6e 0xae0dc801d0a62 0x1f4044806b0231) (w 0x73428681270992 0x3ac09480a70b6e 0xac099869d0156 0x3dc02681b9003a))) (q (q (w 0x104005803700c2 0xa405381628057 0xf8c08d80c10246 0x16dc2dd86030266) (w 0x8b401584b3095e 0x7407b804d0372 0x104005803700c2 0x1dc01082328053)) (q (w 0x18a010c01d07c6 0x40402a402b803a 0x1a7410680ab009e 0x4cc12d802b0466) (w 0xdc03080290042 0x2e020801d0016 0x5e2008c0ff0021 0x8242d5402185d2))))) (q (q (q (q (w 0x3fc38e40298202 0xb60b180368057 0x20a017c0c1006d 0xda026c09d00e2) (w 0x57c01b404f80b2 0x166006823e80ab 0x164064801d0a15 0x75401b405989f6)) (q (w 0x18e03f803680c3 0xda032c3e7006d 0xf9401b406b87c6 0x1de0e8803680df) (w 0xda02fc05f006d 0x15c01b405d80ba 0x1e6058803680af 0xda03ec135006d))) (q (q (w 0x4e401b407f826e 0x24e05380368113 0x13b201bc15b006d 0x2c023405980b2) (w 0x94406440a1862e 0x28c03c809a814f 0x1c4017808280f3 0x152038c093021a)) (q (w 0x175a041c02d027e 0x26e18b8047808e 0xec0bd80630059 0x4bc1dc403b80fa) (w 0x5400c805880c7 0x100c087400f801e 0x19401783b2802b 0xde01d80368033)))) (q (q (q (w 0x4201dc6cb04fd 0xb3c08c85b500c2 0x143402f80ff0196 0x342dc847905d6) (w 0x2e42db87510126 0x4624b84750e12 0xd7c0c2821d00e9 0x19140478299046e)) (q (w 0x3f40e680230042 0x442d5801f0216 0x1d442d885b705ca 0x14a008c5ad0002) (w 0x3ec2d784ad00ca 0x462d680110b72 0x54200fc0930011 0x40405c803d04c6))) (q (q (w 0x3419780930036 0x2c2d5401b8022 0x4400d85b90043 0x6e05b80308023) (w 0x6a011c0b50101 0xdd423984af06d6 0x22402b803e8037 0x16cc012403184ce)) (q (w 0xf62db8585004b 0x3fc01881190195 0xbac286805f0172 0x441ec809308f2) (w 0xc62d685b90b6e 0xc42d5803d0b59 0xdac05b81ac8063 0x16e40188011001a)))))) (q (q (q (q (q (w 0x16e400680110262 0xc609885b88023 0x7241ed847902a9 0x16e407d80110b6e) (w 0x18c2d8403d8b5a 0x16e4072801b082a 0x442db83db001a 0xf4010801b807a)) (q (w 0x105403140218b72 0x4401085b9013e 0xf62d884970e12 0x16ac00880d70b61) (w 0x34018403d807a 0x441ef803d0042 0x3a010c0e70023 0x22c265400f86a2))) (q (q (w 0x532018c2fd065a 0x340bd403d87ea 0x14e00680d8807f 0x1b202bc00d050d) (w 0x3405f405f801a 0x18e00680ee80c3 0x131a006c00d006d 0x190201bc0570176)) (q (w 0x4cc2f5405785e2 0x1c1c01384d280db 0x9e07d83890d86 0x3a034c09100d1) (w 0x842df400f86b2 0x1cc2e140758bca 0x20600885ba80e7 0x22602380290b91)))) (q (q (q (w 0x142047c3650c01 0x1d5c359405184c2 0x3a436840918e5a 0x27e01780650126) (w 0x1b0c01384d70165 0xe5416e86f7007a 0xabc1a3800101f6 0xf60038005001e)) (q (w 0x25c244815300a5 0xb4c17384630a3a 0x3ec1ca84c702d6 0x22c01e80450816) (w 0x3c1a382fd065a 0x27c0108007000a 0x1c053808b0806 0x1c40ab8036808b))) (q (q (w 0xcb4045802f0126 0x176201bc0a705fa 0x45c03480450606 0x3c01b802106a2) (w 0x162022c007000a 0x11dc001826101ba 0xf42e285fc8007 0xf60108005068e)) (q (w 0x17642ea808d0b9d 0xdc08b8045007a 0x1c002800f0006 0x8419682fd014e) (w 0x3c0dc80568007 0x334025805f0292 0xaa010c0ff0116 0x21401f835d0356))))) (q (q (q (q (w 0x11ec23e86650c52 0x184401083070926 0x19c08a80c70496 0xe9401c814b07ae) (w 0x143c0a7806d07c2 0x100c04482230132 0x7400f83df0012 0x3a004c003000e)) (q (w 0x5c1df80530eca 0x7400485cb095a 0xdba004c003000e 0xe5426f833300f6) (w 0xcfc07d85030e62 0x171c0e483df05ca 0x3b40484017803a 0x16c19880a500c6))) (q (q (w 0x7c0048017008e 0x1c045801d00e6 0x2f432140038006 0x3404e80588013) (w 0x14c05e803300ee 0x1b4400c80df01d2 0x36032802f0806 0x5e02c805d0105)) (q (w 0x36049800d000d 0x1f40298023007d 0x13c016805501aa 0x15403f80528033) (w 0x16400b805d00f2 0xea00bc04d0032 0x8cc1b0834b041e 0x127c08483950322)))) (q (q (q (w 0x1a6c172822301f6 0x6600085b30b6e 0x1ac00185bb0006 0xbc0038017079a) (w 0xe3c00684b70126 0x7c00680030036 0x16ec0a785b08037 0x3ec0138502803f)) (q (w 0x8e37d803e8043 0x4420186cd003d 0x4400f402b8006 0x10ac0298022803f) (w 0x30c00f80a9002a 0xc00384030056 0x842e5401f8036 0xc00f85c30022))) (q (q (w 0x189a00fc01b0002 0x44c01040238392 0x16ec00f801b0002 0x34a00dc0030022) (w 0xf84111814f0ca6 0xc2dc814f01a6 0x6c001800d0102 0xf340358018803f)) (q (w 0xbc00185b9002e 0xc00885bb0126 0x16e40118042802f 0x5c2dd80030446) (w 0x6c1c7801f096e 0x3200bc0030022 0x360018081029e 0x10ac00a800b0051)))))))) (q (q (q (q (w 0x1c2598009007e 0x342d880390006 0x5c00185b70b5a 0x5c00185ac8013) (w 0x2404685b08017 0x3d400940098006 0x2e41bb805100c2 0x241978477074a)) (q (w 0x16e2004c0070016 0x2e00b80030142 0x2c00180090b55 0x25a001c0030102) (w 0xd423180fb0dce 0x2e40078255098e 0x140648031065a 0xc11182fd0116))) (q (q (w 0x9c0248094800b 0x1a004c22301f6 0x16cc0044005800a 0x22002c001000a) (w 0x1600080050b86 0x1600280030b99 0x1bc3294009811e 0x7400285b10446)) (q (w 0x10c00280070012 0x1a004c005000e 0x36002800b803a 0x342d98585010d) (w 0x92004c0050012 0x140048001001a 0x102000c0050136 0xc2d740058006)))) (q (w 0x1c0008005022e 0x1600185e50003 0x2c001800100e9 0x50022) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  intro h12 h14 h15 h27 h28 h32 h36 h44 h58 h60 h64 h76 h79 h91 h96 h100 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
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
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2706100 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z2778 u50 50) u62 62),(R u1 Z7 1)⟩,⟨Z400,(R u101 Z1889 101),(R u121 Z3144 121),Z400⟩,⟨(R u79 (R u76 Z810 76) 79),(R u121 Z2100 121),Z3898,(R u79 (R u76 Z810 76) 79)⟩,⟨(R u21 Z1080 21),(R u79 Z2421 79),(R (R Z4048 u26 26) u62 62),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u32 (R u27 Z1558 27) 32),Z2829,(R u1 Z45 1)⟩,⟨Z495,(R u101 Z1935 101),Z3258,Z495⟩,⟨Z925,Z2217,Z3982,Z925⟩,⟨(R u21 Z1144 21),Z2486,Z4096,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u101 (R u65 Z1698 65) 101),Z2869,(R u65 Z127 65)⟩,⟨(R u76 Z597 76),(R u101 Z1985 101),Z3325,(R u76 Z597 76)⟩,⟨Z989,(R u101 Z2320 101),Z4004,Z989⟩,⟨(R u32 Z1193 32),Z2641,Z4126,(R u32 Z1193 32)⟩⟩,⟨⟨(R Z270 u5 5),Z1808,(R u121 Z2937 121),(R Z270 u5 5)⟩,⟨(R u14 Z674 14),Z2025,Z3663,(R u14 Z674 14)⟩,⟨Z1040,Z2385,(R Z4026 u50 50),Z1040⟩,⟨(R u121 Z1271 121),Z2674,(R Z4144 u50 50),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1487 85),Z2793,(R u65 Z19 65)⟩,⟨Z404,(R u101 Z1895 101),Z3200,Z404⟩,⟨(R u21 (R u1 Z836 1) 21),Z2158,Z3904,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1104 85),(R u79 Z2427 79),Z4083,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u79 Z1599 79),Z2838,(R u65 Z65 65)⟩,⟨Z505,(R u101 Z1939 101),Z3262,Z505⟩,⟨Z930,Z2221,Z3990,Z930⟩,⟨(R u85 Z1159 85),Z2586,Z4102,(R u85 Z1159 85)⟩⟩,⟨⟨Z139,(R (R Z1737 u42 42) u50 50),(R (R Z2885 u64 64) u184 184),Z139⟩,⟨(R u76 Z611 76),(R u101 Z1996 101),Z3418,(R u76 Z611 76)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u14 Z2333 14),Z4009,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u32 Z1200 32),Z2645,(R Z4131 u62 62),(R u32 Z1200 32)⟩⟩,⟨⟨Z300,(R Z1813 u100 100),(R u121 Z2941 121),Z300⟩,⟨(R u79 Z768 79),(R u36 Z2030 36),Z3752,(R u79 Z768 79)⟩,⟨(R u85 Z1060 85),Z2394,Z4030,(R u85 Z1060 85)⟩,⟨Z1331,(R (R Z2694 u100 100) u124 124),Z4150,Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 (R u14 Z1514 14) 32),Z2802,(R u65 Z25 65)⟩,⟨(R u65 Z440 65),(R u101 (R Z1904 u69 69) 101),(R Z3207 u122 122),(R u65 Z440 65)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z2167 u122 122),Z3909,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1109 85),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4087 u50 50),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2842,(R u65 Z69 65)⟩,⟨(R (R Z534 u12 12) u15 15),(R u37 Z1959 37),Z3298,(R (R Z534 u12 12) u15 15)⟩,⟨(R u27 Z954 27),(R u76 Z2262 76),(R Z3996 u42 42),(R u27 Z954 27)⟩,⟨(R u85 Z1169 85),(R Z2592 u122 122),(R Z4117 u42 42),(R u85 Z1169 85)⟩⟩,⟨⟨(R u36 Z160 36),Z1758,Z2906,(R u36 Z160 36)⟩,⟨(R u76 Z615 76),Z2009,Z3501,(R u76 Z615 76)⟩,⟨Z1026,Z2361,Z4015,Z1026⟩,⟨Z1215,(R u36 Z2653 36),Z4135,Z1215⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R u121 Z2945 121) u122 122),(R u79 Z335 79)⟩,⟨(R u79 Z774 79),Z2047,Z3816,(R u79 Z774 79)⟩,⟨(R u85 Z1065 85),Z2411,(R Z4037 u26 26),(R u85 Z1065 85)⟩,⟨(R Z1339 u122 122),Z2700,Z4155,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1550 u78 78) u96 96),Z2812,(R u65 Z32 65)⟩,⟨Z455,(R u37 Z1911 37),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z455⟩,⟨Z920,Z2188,Z3914,Z920⟩,⟨(R u21 Z1130 21),Z2482,Z4091,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1659,Z2852,(R u65 Z116 65)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u37 Z1970 37),(R (R Z3316 u96 96) u124 124),(R u79 (R u76 Z545 76) 79)⟩,⟨Z972,(R u101 Z2310 101),Z4000,Z972⟩,⟨Z1182,(R (R (R Z2616 u49 49) u59 59) u179 179),(R (R Z4122 u42 42) u62 62),Z1182⟩⟩,⟨⟨(R u76 Z175 76),(R u36 Z1770 36),Z2910,(R u76 Z175 76)⟩,⟨(R u79 Z656 79),Z2019,Z3525,(R u79 Z656 79)⟩,⟨Z1036,Z2372,Z4021,Z1036⟩,⟨Z1227,(R u60 (R u36 Z2664 36) 60),Z4140,Z1227⟩⟩,⟨⟨(R u79 Z346 79),(R u37 Z1874 37),(R u121 Z3132 121),(R u79 Z346 79)⟩,⟨(R u32 (R u14 Z791 14) 32),(R Z2058 u100 100),Z3825,(R u32 (R u14 Z791 14) 32)⟩,⟨(R u85 Z1073 85),Z2416,(R (R Z4042 u26 26) u50 50),(R u85 Z1073 85)⟩,⟨(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),(R u101 (R u85 Z2742 85) 101),Z4161,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u21 Z1449 21),Z2790,(R u1 Z11 1)⟩,⟨Z401,(R u101 Z1890 101),Z3187,Z401⟩,⟨(R u79 Z812 79),(R u121 Z2102 121),Z3899,(R u79 Z812 79)⟩,⟨(R u21 Z1081 21),(R u79 Z2424 79),(R Z4049 u26 26),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z62 65),(R u32 (R u27 Z1560 27) 32),Z2830,(R u65 Z62 65)⟩,⟨(R u76 Z499 76),(R u101 Z1936 101),Z3259,(R u76 Z499 76)⟩,⟨Z926,Z2218,(R Z3983 u26 26),Z926⟩,⟨(R u85 Z1156 85),Z2487,(R Z4099 u62 62),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u101 (R u65 Z1703 65) 101),(R (R Z2880 u64 64) u184 184),(R u65 Z128 65)⟩,⟨(R u76 Z599 76),(R u101 Z1986 101),Z3328,(R u76 Z599 76)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z2322 101),Z4005,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u32 Z1196 32),Z2642,Z4127,(R u32 Z1196 32)⟩⟩,⟨⟨Z285,Z1809,(R u121 Z2938 121),Z285⟩,⟨(R u14 Z687 14),Z2026,Z3665,(R u14 Z687 14)⟩,⟨Z1041,Z2387,Z4027,Z1041⟩,⟨(R Z1282 u91 91),Z2677,(R (R Z4146 u50 50) u62 62),(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1490 85),Z2794,(R u65 Z21 65)⟩,⟨Z405,(R u101 Z1896 101),Z3204,Z405⟩,⟨(R u21 (R u1 Z842 1) 21),Z2161,Z3905,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1105 85),(R u79 Z2428 79),Z4084,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1601 u91 91) u96 96),Z2839,(R u65 Z66 65)⟩,⟨Z512,(R u101 Z1940 101),Z3263,Z512⟩,⟨Z936,Z2250,Z3991,Z936⟩,⟨(R u85 Z1166 85),(R Z2588 u122 122),(R Z4114 u42 42),(R u85 Z1166 85)⟩⟩,⟨⟨Z141,Z1755,Z2896,Z141⟩,⟨(R u76 Z612 76),(R u101 Z1998 101),Z3425,(R u76 Z612 76)⟩,⟨Z1016,(R u14 Z2344 14),Z4010,Z1016⟩,⟨Z1201,Z2646,Z4132,Z1201⟩⟩,⟨⟨(R u79 Z331 79),(R Z1814 u100 100),(R u121 Z2942 121),(R u79 Z331 79)⟩,⟨(R u79 Z771 79),Z2031,Z3755,(R u79 Z771 79)⟩,⟨(R u85 Z1061 85),Z2399,(R Z4032 u62 62),(R u85 Z1061 85)⟩,⟨(R Z1336 u122 122),(R (R Z2697 u100 100) u124 124),(R Z4152 u62 62),(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1533,Z2803,(R u65 Z26 65)⟩,⟨(R u65 Z446 65),Z1905,(R Z3209 u122 122),(R u65 Z446 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2168 u122 122),(R Z3910 u50 50),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1110 85),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4088 u50 50),(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2849,(R u65 Z70 65)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u37 Z1960 37),Z3304,(R u79 (R u76 Z539 76) 79)⟩,⟨Z959,(R u37 Z2278 37),Z3997,Z959⟩,⟨(R u85 Z1170 85),(R Z2593 u122 122),(R Z4118 u42 42),(R u85 Z1170 85)⟩⟩,⟨⟨(R Z162 u12 12),(R Z1760 u100 100),Z2907,(R Z162 u12 12)⟩,⟨(R u76 Z616 76),Z2011,Z3519,(R u76 Z616 76)⟩,⟨Z1027,Z2366,Z4016,Z1027⟩,⟨Z1218,(R u60 (R u36 Z2655 36) 60),Z4136,Z1218⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z3036 121),(R u79 Z343 79)⟩,⟨(R u79 Z775 79),Z2051,Z3817,(R u79 Z775 79)⟩,⟨(R u85 Z1066 85),(R u79 Z2412 79),(R (R Z4039 u26 26) u42 42),(R u85 Z1066 85)⟩,⟨(R Z1340 u122 122),(R u37 (R u21 Z2710 21) 37),(R Z4158 u62 62),(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1553,Z2813,(R (R u65 Z34 65) u69 69)⟩,⟨(R (R (R Z483 u12 12) u26 26) u42 42),(R u101 Z1932 101),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z922,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R Z3916 u62 62),Z922⟩,⟨(R u21 Z1131 21),Z2483,Z4092,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u37 (R u1 Z1666 1) 37),Z2855,(R u65 Z117 65)⟩,⟨(R u76 Z547 76),(R u37 Z1971 37),Z3319,(R u76 Z547 76)⟩,⟨Z981,(R u101 Z2311 101),(R Z4001 u50 50),Z981⟩,⟨(R u32 Z1187 32),(R (R (R Z2618 u49 49) u59 59) u179 179),(R Z4123 u42 42),(R u32 Z1187 32)⟩⟩,⟨⟨(R u76 Z178 76),(R u36 Z1773 36),Z2911,(R u76 Z178 76)⟩,⟨(R u79 Z657 79),Z2020,Z3632,(R u79 Z657 79)⟩,⟨Z1037,(R Z2379 u78 78),(R Z4023 u42 42),Z1037⟩,⟨(R Z1229 u96 96),(R u60 Z2665 60),(R Z4141 u50 50),(R Z1229 u96 96)⟩⟩,⟨⟨(R Z349 u69 69),(R u37 Z1878 37),(R u121 Z3137 121),(R Z349 u69 69)⟩,⟨(R u32 (R u14 Z793 14) 32),(R Z2060 u100 100),Z3854,(R u32 (R u14 Z793 14) 32)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u79 Z2417 79),(R Z4043 u26 26),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),(R u101 (R u85 Z2745 85) 101),(R Z4163 u62 62),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u85 Z1475 85),Z2791,(R u1 Z16 1)⟩,⟨Z402,(R u101 Z1891 101),Z3198,Z402⟩,⟨(R u76 Z821 76),(R u121 Z2106 121),Z3900,(R u76 Z821 76)⟩,⟨(R u21 Z1085 21),Z2425,(R Z4081 u42 42),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1562 32),Z2832,(R u65 Z63 65)⟩,⟨(R u76 Z500 76),(R u101 Z1937 101),Z3260,(R u76 Z500 76)⟩,⟨Z927,Z2219,(R Z3984 u26 26),Z927⟩,⟨(R u85 Z1157 85),(R u121 Z2516 121),(R Z4100 u62 62),(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 (R u65 Z1704 65) 101),(R (R Z2881 u64 64) u184 184),(R u65 Z129 65)⟩,⟨(R u76 Z601 76),(R u101 Z1987 101),Z3352,(R u76 Z601 76)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2325,Z4006,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u32 Z1197 32),Z2643,Z4128,(R u32 Z1197 32)⟩⟩,⟨⟨Z286,Z1810,(R u121 Z2939 121),Z286⟩,⟨(R u14 Z691 14),(R u36 Z2028 36),Z3668,(R u14 Z691 14)⟩,⟨(R u21 Z1044 21),Z2388,Z4028,(R u21 Z1044 21)⟩,⟨Z1319,Z2680,(R Z4147 u50 50),Z1319⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1500,Z2796,(R u65 Z22 65)⟩,⟨(R u65 Z434 65),(R u101 Z1898 101),(R Z3205 u122 122),(R u65 Z434 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2164 u122 122),(R Z3907 u42 42),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1106 85),Z2429,Z4085,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1614 32),Z2840,(R u65 Z67 65)⟩,⟨(R u27 Z528 27),Z1957,Z3292,(R u27 Z528 27)⟩,⟨(R u27 Z941 27),(R u76 Z2253 76),Z3992,(R u27 Z941 27)⟩,⟨(R u85 Z1167 85),(R Z2589 u122 122),(R Z4115 u42 42),(R u85 Z1167 85)⟩⟩,⟨⟨(R u36 Z151 36),Z1756,Z2902,(R u36 Z151 36)⟩,⟨(R u76 Z613 76),(R u101 Z1999 101),Z3491,(R u76 Z613 76)⟩,⟨Z1020,Z2356,(R Z4013 u62 62),Z1020⟩,⟨(R u32 Z1202 32),Z2647,(R Z4133 u50 50),(R u32 Z1202 32)⟩⟩,⟨⟨Z333,(R u36 Z1824 36),(R u121 Z2943 121),Z333⟩,⟨(R u79 Z772 79),Z2045,Z3756,(R u79 Z772 79)⟩,⟨(R u85 Z1062 85),(R Z2406 u15 15),Z4033,(R u85 Z1062 85)⟩,⟨(R Z1337 u122 122),(R (R Z2698 u100 100) u124 124),Z4153,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1544,Z2806,(R u65 Z27 65)⟩,⟨(R u65 Z449 65),(R u37 Z1907 37),(R Z3210 u122 122),(R u65 Z449 65)⟩,⟨Z883,(R Z2169 u122 122),Z3911,Z883⟩,⟨(R u85 Z1111 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4089,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2850,(R u65 Z71 65)⟩,⟨(R u76 Z542 76),(R u37 Z1961 37),(R (R Z3312 u96 96) u124 124),(R u76 Z542 76)⟩,⟨Z968,(R (R (R Z2299 u41 41) u61 61) u173 173),Z3998,Z968⟩,⟨(R u85 Z1171 85),Z2594,(R Z4119 u42 42),(R u85 Z1171 85)⟩⟩,⟨⟨(R u76 Z172 76),(R Z1761 u100 100),Z2908,(R u76 Z172 76)⟩,⟨(R u76 Z617 76),(R u36 Z2016 36),Z3521,(R u76 Z617 76)⟩,⟨Z1028,Z2367,(R Z4017 u26 26),Z1028⟩,⟨Z1220,(R u60 Z2656 60),Z4137,Z1220⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 Z3037 121),(R u79 Z344 79)⟩,⟨(R u79 Z776 79),Z2052,Z3820,(R u79 Z776 79)⟩,⟨(R u85 Z1068 85),Z2414,(R Z4040 u26 26),(R u85 Z1068 85)⟩,⟨(R u27 Z1358 27),(R u37 (R u21 Z2716 21) 37),(R Z4159 u62 62),(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 (R u27 Z1554 27) 32),Z2814,(R u1 Z38 1)⟩,⟨(R u76 Z488 76),(R u101 Z1933 101),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u76 Z488 76)⟩,⟨Z923,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3917,Z923⟩,⟨(R u21 Z1133 21),Z2484,Z4094,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u37 (R u1 Z1672 1) 37),Z2856,(R u65 Z118 65)⟩,⟨(R u79 Z551 79),(R u37 Z1972 37),Z3321,(R u79 Z551 79)⟩,⟨(R Z983 u91 91),(R u101 Z2316 101),(R Z4002 u50 50),(R Z983 u91 91)⟩,⟨Z1189,(R (R Z2619 u59 59) u179 179),Z4124,Z1189⟩⟩,⟨⟨(R u76 Z181 76),(R u36 Z1774 36),(R u121 Z2935 121),(R u76 Z181 76)⟩,⟨(R u79 Z660 79),(R u36 Z2022 36),Z3639,(R u79 Z660 79)⟩,⟨Z1038,Z2382,Z4024,Z1038⟩,⟨(R Z1230 u96 96),(R u36 Z2666 36),(R Z4142 u50 50),(R Z1230 u96 96)⟩⟩,⟨⟨(R Z378 u136 136),(R u37 Z1882 37),(R u121 Z3138 121),(R Z378 u136 136)⟩,⟨(R u32 Z797 32),(R u121 Z2093 121),Z3866,(R u32 Z797 32)⟩,⟨Z1076,(R u79 Z2418 79),(R Z4045 u26 26),Z1076⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u101 (R u85 Z2746 85) 101),Z4164,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1481 85),Z2792,(R (R u1 Z18 1) u5 5)⟩,⟨Z403,(R u101 Z1894 101),Z3199,Z403⟩,⟨Z830,Z2154,(R Z3901 u26 26),Z830⟩,⟨(R u85 Z1103 85),(R u79 Z2426 79),(R Z4082 u42 42),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u79 Z1595 79),Z2837,(R u65 Z64 65)⟩,⟨(R u76 Z501 76),(R u101 Z1938 101),Z3261,(R u76 Z501 76)⟩,⟨Z929,Z2220,Z3989,Z929⟩,⟨(R u85 Z1158 85),Z2583,Z4101,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1712,(R (R Z2884 u64 64) u184 184),(R u65 Z130 65)⟩,⟨(R u76 Z610 76),(R u101 Z1995 101),Z3378,(R u76 Z610 76)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2329,Z4008,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u32 Z1199 32),Z2644,Z4129,(R u32 Z1199 32)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1811,(R u121 Z2940 121),(R (R Z298 u69 69) u78 78)⟩,⟨(R (R u14 Z693 14) u142 142),(R u36 Z2029 36),Z3670,(R (R u14 Z693 14) u142 142)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2390,Z4029,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1325,Z2686,Z4149,Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 (R u14 Z1503 14) 32),Z2797,(R u65 Z23 65)⟩,⟨(R u65 Z437 65),(R u101 Z1901 101),(R Z3206 u122 122),(R u65 Z437 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2166 u122 122),Z3908,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1107 85),Z2435,Z4086,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1620 32),Z2841,(R u65 Z68 65)⟩,⟨(R u27 Z532 27),Z1958,Z3293,(R u27 Z532 27)⟩,⟨(R u27 Z945 27),(R u76 Z2256 76),(R Z3995 u42 42),(R u27 Z945 27)⟩,⟨(R u85 Z1168 85),(R Z2591 u122 122),(R (R Z4116 u42 42) u50 50),(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 Z157 36),Z1757,Z2903,(R u36 Z157 36)⟩,⟨(R u76 Z614 76),(R u101 Z2000 101),Z3495,(R u76 Z614 76)⟩,⟨Z1022,Z2358,(R Z4014 u62 62),Z1022⟩,⟨Z1214,(R u60 Z2652 60),Z4134,Z1214⟩⟩,⟨⟨(R u79 Z334 79),(R u36 Z1825 36),(R u121 Z2944 121),(R u79 Z334 79)⟩,⟨(R u79 Z773 79),Z2046,Z3757,(R u79 Z773 79)⟩,⟨(R u85 Z1064 85),(R Z2408 u15 15),(R Z4036 u26 26),(R u85 Z1064 85)⟩,⟨(R Z1338 u122 122),(R (R Z2699 u100 100) u124 124),Z4154,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1547 u78 78) u96 96),Z2811,(R u65 Z31 65)⟩,⟨(R u65 Z450 65),(R u37 Z1908 37),Z3211,(R u65 Z450 65)⟩,⟨(R (R Z908 u26 26) u50 50),Z2170,Z3913,(R (R Z908 u26 26) u50 50)⟩,⟨Z1129,Z2478,Z4090,Z1129⟩⟩,⟨⟨Z87,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2851,Z87⟩,⟨(R u79 (R u76 Z543 76) 79),(R u37 Z1969 37),(R (R Z3315 u96 96) u124 124),(R u79 (R u76 Z543 76) 79)⟩,⟨Z969,(R u101 Z2304 101),Z3999,Z969⟩,⟨Z1180,(R (R (R Z2615 u49 49) u59 59) u179 179),(R Z4120 u42 42),Z1180⟩⟩,⟨⟨Z173,Z1765,Z2909,Z173⟩,⟨Z618,(R u36 Z2017 36),Z3524,Z618⟩,⟨Z1033,Z2369,Z4020,Z1033⟩,⟨Z1221,(R u36 Z2657 36),(R Z4139 u62 62),Z1221⟩⟩,⟨⟨Z345,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z3039 121),Z345⟩,⟨Z777,Z2057,Z3821,Z777⟩,⟨(R u85 Z1069 85),(R u79 Z2415 79),(R Z4041 u26 26),(R u85 Z1069 85)⟩,⟨(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),(R u101 (R u85 Z2736 85) 101),Z4160,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1557 32),Z2815,(R u1 Z39 1)⟩,⟨(R u76 Z489 76),(R u101 Z1934 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u76 Z489 76)⟩,⟨Z924,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3981,Z924⟩,⟨(R u21 Z1142 21),Z2485,Z4095,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u101 (R u65 Z1692 65) 101),Z2859,(R u65 Z126 65)⟩,⟨(R u79 Z556 79),(R Z1983 u167 167),Z3322,(R u79 Z556 79)⟩,⟨(R Z988 u91 91),(R u101 Z2317 101),Z4003,(R Z988 u91 91)⟩,⟨(R u32 Z1191 32),(R (R (R Z2620 u49 49) u59 59) u179 179),(R Z4125 u50 50),(R u32 Z1191 32)⟩⟩,⟨⟨(R u76 Z184 76),Z1785,(R u121 Z2936 121),(R u76 Z184 76)⟩,⟨(R (R Z669 u69 69) u78 78),(R u36 Z2023 36),Z3661,(R (R Z669 u69 69) u78 78)⟩,⟨Z1039,Z2383,Z4025,Z1039⟩,⟨(R u121 Z1268 121),(R u60 (R u36 Z2667 36) 60),(R Z4143 u50 50),(R u121 Z1268 121)⟩⟩,⟨⟨(R Z379 u136 136),(R u37 (R Z1888 u5 5) 37),(R u121 Z3143 121),(R Z379 u136 136)⟩,⟨(R u79 (R u76 Z808 76) 79),(R u121 Z2096 121),Z3868,(R u79 (R u76 Z808 76) 79)⟩,⟨(R u21 Z1078 21),Z2420,(R Z4046 u26 26),(R u21 Z1078 21)⟩,⟨(R u76 Z1434 76),Z2753,(R Z4167 u62 62),(R u76 Z1434 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
