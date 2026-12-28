import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2743024 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 162730942447624) (lf 14698586323) (lf 3211615)) (node (lf 87420906365063) (lf 100617327796375) (lf 123710025195735) (lf 14228324376)) (node (lf 118208171548823) (lf 17248542905) (lf 130307833036972) (lf 100067638165556)) (node (lf 105014032031887) (lf 745551) (lf 17249050849) (lf 15772336214))) (node (node (lf 11074084997) (lf 12684992677) (lf 118211594469526) (lf 3285391)) (node (lf 7674638256168252833928) (lf 16711622809) (lf 1843297) (lf 109961632350236)) (node (lf 18143619751945) (lf 1597507) (lf 1859763) (lf 14228570166)) (node (lf 53328528744465) (lf 14027432133) (lf 3408153) (lf 138553901154406))) (node (node (lf 11208417415) (lf 16040452263) (lf 68725718605853) (lf 3375485)) (node (lf 10182836931262867980292) (lf 16980091067) (lf 59930162274341) (lf 117658348077086)) (node (lf 32437673631771) (lf 954875284410613892) (lf 2072827) (lf 15033983072)) (node (lf 15100813457) (lf 14966989007) (lf 3522857) (lf 15100813457))) (node (node (lf 110511187370119) (lf 6863008549520194945170) (lf 139103322218653) (lf 14228258832)) (node (lf 117110136283269) (lf 12819292319) (lf 15638249672) (lf 1736867)) (node (lf 103914386186389) (lf 8486466157489704943750) (lf 1139548160517701820) (lf 13422649416)) (node (lf 94569074278532) (lf 6510223433) (lf 3342663) (lf 94569074278532)))) (node (node (node (lf 1597573) (lf 1532077) (lf 14698569875) (lf 3440993)) (node (lf 927837190414786694) (lf 828762948696850582) (lf 15101321431) (lf 126454038577176)) (node (lf 100615985488019) (lf 12685090977) (lf 16040911023) (lf 14228553780)) (node (lf 8191210140627843104918) (lf 1794253) (lf 3252619) (lf 15033262176))) (node (node (lf 11074183301) (lf 15906218125) (lf 6376104027) (lf 3457393)) (node (lf 12013707411) (lf 12685107355) (lf 12986944728738600452128) (lf 10469802012)) (node (lf 1261025489527685128) (lf 1630403) (lf 991319) (lf 126456051843126)) (node (lf 88521357598865) (lf 14832738501) (lf 3522841) (lf 16913358972))) (node (node (lf 1122313) (lf 1450033) (lf 12839492372788972978204) (lf 3473789)) (node (lf 99516339626131) (lf 16980091061) (lf 1603340847750348836) (lf 136350046027806)) (node (lf 120407194837147) (lf 47833655336967) (lf 2056379) (lf 15436636262)) (node (lf 1351843) (lf 16040714439) (lf 3326251) (lf 1351843))) (node (node (lf 110511187435657) (lf 169328817643540) (lf 139103053652125) (lf 9664552976)) (node (lf 17044108140563) (lf 1564831) (lf 909419) (lf 15033720928)) (node (lf 103914386137229) (lf 1477220814650114056) (lf 140754267521214) (lf 14363033686)) (node (lf 3691307015) (lf 123709085573321) (lf 3490121) (lf 3691307015)))) (node (node (node (lf 1335443) (lf 1925295) (lf 990909030104334484) (lf 3539297)) (node (lf 97316511015053) (lf 101717107974297) (lf 15101321375) (lf 138548666662936)) (node (lf 118208171532423) (lf 17248493745) (lf 202317522370640) (lf 126455917625396)) (node (lf 18144022470681) (lf 1925327) (lf 3350935) (lf 15435874404))) (node (node (lf 2617434119) (lf 7449468967) (lf 14832853147) (lf 3408249)) (node (lf 14161240211) (lf 16845856923) (lf 1585320401323032608) (lf 138548935098396)) (node (lf 101715631349911) (lf 55530505183301) (lf 712759) (lf 138550679928886)) (node (lf 88521223381137) (lf 15906480269) (lf 3211559) (lf 88521223381137))) (node (node (lf 1677795333) (lf 11879702673) (lf 139103053766869) (lf 83572547584016)) (node (lf 99516339658901) (lf 139100905971885) (lf 131407143297191) (lf 12214255651)) (node (lf 981886983818403986) (lf 127007486189767) (lf 208915598770236) (lf 16644595832)) (node (lf 1351717) (lf 8781650092566125265038) (lf 3506485) (lf 1351717))) (node (node (lf 86321394720901) (lf 103916265447573) (lf 9298154428528259072156) (lf 86871619387416)) (node (lf 30238650343447) (lf 12819292319) (lf 2056427) (lf 15436374118)) (node (lf 8117414157133615939724) (lf 110514274869385) (lf 17249050873) (lf 1736811)) (node (lf 127005875298439) (lf 114912724066449) (lf 3244363) (lf 127005875298439)))) (node (node (node (lf 1409392645) (lf 4094042157) (lf 5839052823) (lf 3457381)) (node (lf 7674566190327676371080) (lf 136901614297241) (lf 122609976598687) (lf 98966515908636)) (node (lf 7895918115861830975622) (lf 1153025970829459616) (lf 2056419) (lf 138550545711156)) (node (lf 53328528793617) (lf 1679437) (lf 3490065) (lf 16912449636))) (node (node (lf 13355786375) (lf 11879702671) (lf 16846119067) (lf 3506553)) (node (lf 29138736029715) (lf 68723570810925) (lf 9445746397716005126304) (lf 10603749406)) (node (lf 828746454143238280) (lf 117111747322053) (lf 17181909224) (lf 1736899)) (node (lf 15100813469) (lf 6375989319) (lf 3408169) (lf 15100813469))) (node (node (lf 4899086345) (lf 12550840499) (lf 139103322218709) (lf 100065222246416)) (node (lf 117110136316053) (lf 12819325111) (lf 1071984270166769830) (lf 1597603)) (node (lf 51131384569877) (lf 127008023109831) (lf 1711436585126035516) (lf 117661166649416)) (node (lf 6778298373) (lf 6510223439) (lf 3547567) (lf 6778298373))) (node (node (lf 95118293049477) (lf 846776247694688404) (lf 53332690001999) (lf 100065759117336)) (node (lf 47832447000599) (lf 12819341473) (lf 8389500973) (lf 16643981347)) (node (lf 105014166282391) (lf 936859236700815496) (lf 2105593) (lf 123159664394326)) (node (lf 3288653833) (lf 941365585509941392) (lf 3359063) (lf 3288653833))))) (node (node (node (node (lf 1106053) (lf 162730942431240) (lf 14295916691) (lf 3318163)) (node (lf 96217938927759) (lf 105015642742935) (lf 15101321435) (lf 117657945423896)) (node (lf 100615582834823) (lf 17248542897) (lf 1957999) (lf 12080144436)) (node (lf 122606218043535) (lf 12175328519692063703106) (lf 17249018081) (lf 136353804124246))) (node (node (lf 13221568645) (lf 11611185293) (lf 122060220711062) (lf 3342703)) (node (lf 1543675923) (lf 1116994424628740248) (lf 53332690051153) (lf 14228357148)) (node (lf 10330320810210796666888) (lf 565315) (lf 1728691) (lf 117659958689846)) (node (lf 88521357631633) (lf 14832771277) (lf 3424537) (lf 16643981419))) (node (node (lf 13355901063) (lf 16040583343) (lf 68725987057741) (lf 3391869)) (node (lf 86321931657363) (lf 139100906021021) (lf 195720318328900) (lf 123155906297886)) (node (lf 50029859676187) (lf 1630279) (lf 16980599003) (lf 819267)) (node (lf 1335331) (lf 16040730831) (lf 3162411) (lf 1335331))) (node (node (lf 84122371432581) (lf 1482805) (lf 139103053717709) (lf 117657408552976)) (node (lf 6641530511650192507012) (lf 1564855) (lf 16644907208) (lf 14362001443)) (node (lf 103914386186381) (lf 1646665) (lf 1153060608667254972) (lf 15772221512)) (node (lf 98967120789636) (lf 53331750363153) (lf 3408201) (lf 98967120789636)))) (node (node (node (lf 1204359) (lf 1925293) (lf 120960574963908) (lf 3473761)) (node (lf 927837191354310790) (lf 855785096552431766) (lf 123710025162911) (lf 10201423896)) (node (lf 118208171532435) (lf 17248526521) (lf 16040714415) (lf 117659824472116)) (node (lf 8191210140627843104910) (lf 1925325) (lf 3260675) (lf 15772418144))) (node (node (lf 13221666949) (lf 8707709976289488437388) (lf 14967087323) (lf 3482023)) (node (lf 10403111059) (lf 16845873339) (lf 1585320401457348640) (lf 126454307012636)) (node (lf 1261025489527668744) (lf 1728707) (lf 991287) (lf 12214689846)) (node (lf 10805829785) (lf 15906480325) (lf 3440925) (lf 138555109113976))) (node (node (lf 1677795335) (lf 401455) (lf 123709890978005) (lf 3506557)) (node (lf 117108525670547) (lf 12684992669) (lf 1892455) (lf 138549069316126)) (node (lf 120407060603027) (lf 98531217785703672605851654) (lf 2072701) (lf 1925187)) (node (lf 1368227) (lf 13893165199) (lf 3391797) (lf 1368227))) (node (node (lf 900799099506311300) (lf 169328347742228) (lf 9298167940976811344076) (lf 136349106503696)) (node (lf 30238247673875) (lf 12819325111) (lf 1941739) (lf 819235)) (node (lf 6936696433977169445004) (lf 1477224663142154248) (lf 140754267390142) (lf 15034122336)) (node (lf 88859811120685952352403462) (lf 114912858284177) (lf 3539273) (lf 88859811120685952352403462)))) (node (node (node (lf 1597587) (lf 1532067) (lf 120960574849172) (lf 3375461)) (node (lf 114908697043081) (lf 136901614297269) (lf 14967070935) (lf 86871887822876)) (node (lf 118209782210711) (lf 17248493729) (lf 202317522370608) (lf 12080472116)) (node (lf 53328528793629) (lf 1794243) (lf 3547567) (lf 876644))) (node (node (lf 4765048839) (lf 7449468943) (lf 16846151899) (lf 3424633)) (node (lf 7748434236364146507923) (lf 1548349) (lf 123710025212065) (lf 10940039198)) (node (lf 6789122479188201341064) (lf 55530236715013) (lf 2039929) (lf 13422362691)) (node (lf 10805813401) (lf 8707854109071898083468) (lf 3227943) (lf 10805813401))) (node (node (lf 40133852209157) (lf 11879686289) (lf 121510733455517) (lf 86871082516496)) (node (lf 117108525703317) (lf 139100905971869) (lf 1071984270166999238) (lf 12215148598)) (node (lf 981886983952621714) (lf 127008023060679) (lf 208915598639164) (lf 16912449603)) (node (lf 3557138469) (lf 1712209) (lf 3522869) (lf 3557138469))) (node (node (lf 95117487743109) (lf 846777897163571364) (lf 1826911) (lf 10200834072)) (node (lf 47830836387863) (lf 12819226783) (lf 1941613) (lf 1925155)) (node (lf 8117414155484147122316) (lf 128107132035269) (lf 17249050849) (lf 1925332)) (node (lf 819750800901554310) (lf 123709085556881) (lf 3260747) (lf 819750800901554310)))) (node (node (node (lf 4630683653) (lf 11879686309) (lf 1540282755446259734) (lf 3506533)) (node (lf 7674638247921714299016) (lf 12416622745) (lf 14967038111) (lf 100066027552796)) (node (lf 7896026205551489900690) (lf 1153025970829394080) (lf 2056403) (lf 12214362166)) (node (lf 18143888220177) (lf 5436448837) (lf 3522833) (lf 15435915366))) (node (node (lf 10134610055) (lf 16040468655) (lf 9224371956933029675162) (lf 3539321)) (node (lf 15944596496389) (lf 68723570810909) (lf 1153045214564843680) (lf 13087522846)) (node (lf 828750302635278472) (lf 117111478853765) (lf 17181909176) (lf 14362001475)) (node (lf 10805780625) (lf 7449731143) (lf 3424553) (lf 10805780625))) (node (node (lf 4899151881) (lf 12148170899) (lf 123709890928797) (lf 9664225296)) (node (lf 99516339626117) (lf 12819325087) (lf 1071983720075411622) (lf 13422362659)) (node (lf 85837127663781805736280084) (lf 127008023044231) (lf 1153060609606910172) (lf 123158724870216)) (node (lf 55528894275589) (lf 53331750395977) (lf 3178821) (lf 55528894275589))) (node (node (lf 112710479093893) (lf 846777897163456660) (lf 53332690001951) (lf 10201096216)) (node (lf 100615582834835) (lf 17248542909) (lf 68726792429613) (lf 16644333688)) (node (lf 122606352326807) (lf 1044945627757707400) (lf 2105569) (lf 14362116182)) (node (lf 3288637449) (lf 1008921229322158224) (lf 3178845) (lf 3288637449))))) (node (node (node (node (lf 1204357) (lf 10994736881380318609442) (lf 14698602707) (lf 3375457)) (node (lf 113810124972175) (lf 855785096552530086) (lf 123710025195679) (lf 123155503644696)) (node (lf 118207768879239) (lf 17248542881) (lf 13503516619794991923246) (lf 13087703092)) (node (lf 7010483411371519295630) (lf 1695949) (lf 3195139) (lf 138552827412566))) (node (node (lf 11074117765) (lf 15906218149) (lf 999917328870719638) (lf 3408241)) (node (lf 10134659219) (lf 12819341499) (lf 53332690051105) (lf 117658213859356)) (node (lf 1261025489527685140) (lf 581699) (lf 137454121795762) (lf 123157516910646)) (node (lf 10805829789) (lf 15906513101) (lf 3473689) (lf 16644923512))) (node (node (lf 13356032135) (lf 16040452239) (lf 68725987057693) (lf 3416479)) (node (lf 99516071190675) (lf 12685058221) (lf 195720318328868) (lf 10604019742)) (node (lf 87421711769747) (lf 47834058006599) (lf 16980598971) (lf 1597540)) (node (lf 303139) (lf 14027448463) (lf 3244331) (lf 303139))) (node (node (lf 110510650499205) (lf 33538661720085) (lf 121510330736797) (lf 123154966773776)) (node (lf 7822122132367603810436) (lf 12819226783) (lf 1925227) (lf 14362632278)) (node (lf 121506572230797) (lf 1477224663142154308) (lf 17248936159) (lf 136352864600136)) (node (lf 1368103) (lf 5436416017) (lf 3424585) (lf 1368103)))) (node (node (node (lf 1335431) (lf 1433763) (lf 120960574963860) (lf 3490145)) (node (lf 82209907429036952849072136) (lf 855784546461073558) (lf 15101321423) (lf 15771828248)) (node (lf 118209782145171) (lf 17248526513) (lf 1076488969238724782) (lf 123157382692916)) (node (lf 8191210140627843072142) (lf 1695939) (lf 3293443) (lf 136354475212896))) (node (node (lf 13221798021) (lf 3288719399) (lf 14832853203) (lf 3539313)) (node (lf 12013723795) (lf 12819325083) (lf 12986944728738600452128) (lf 10469859356)) (node (lf 84122774184073) (lf 1859779) (lf 843863) (lf 15772074038)) (node (lf 10805829777) (lf 13758931085) (lf 3522845) (lf 10805829777))) (node (node (lf 40133852209159) (lf 401453) (lf 139103322218715) (lf 3539325)) (node (lf 117110136283283) (lf 16980091053) (lf 128108608643271) (lf 12080021539)) (node (lf 981871590655615122) (lf 98531217821735768159698950) (lf 68726792364093) (lf 1925315)) (node (lf 1466531) (lf 16040845519) (lf 3424565) (lf 1466531))) (node (node (lf 900803497552822404) (lf 1387141674136010772) (lf 8265136760400524181660) (lf 138548129792016)) (node (lf 47830433718291) (lf 12819325087) (lf 1958123) (lf 1335396)) (node (lf 8117288054694580748428) (lf 1477224663142137864) (lf 140753462083774) (lf 1736804)) (node (lf 100617059360903) (lf 123709085573265) (lf 3162443) (lf 100617059360903)))) (node (node (node (lf 873787397950718084) (lf 1925307) (lf 1761367) (lf 3391845)) (node (lf 114910844559501) (lf 12416639129) (lf 14967070879) (lf 10469269532)) (node (lf 118209782145159) (lf 17248428193) (lf 202317522141232) (lf 15772057652)) (node (lf 18144022437905) (lf 1925339) (lf 3383707) (lf 1925220))) (node (node (lf 10134560903) (lf 11879702695) (lf 14967070875) (lf 3449251)) (node (lf 1220629) (lf 68723570860085) (lf 1153045214564942032) (lf 98966650126366)) (node (lf 720660063086346376) (lf 11953832472922519257092) (lf 3080313) (lf 13423370312)) (node (lf 10805813393) (lf 5436465223) (lf 3309863) (lf 10805813393))) (node (node (lf 1677860873) (lf 97318457409680) (lf 139103053766813) (lf 10939924496)) (node (lf 99516071190661) (lf 139100905906333) (lf 1071984270166999206) (lf 1597475)) (node (lf 1286173) (lf 118210990497927) (lf 1711436585126035516) (lf 16913031292)) (node (lf 6778363941) (lf 53331750412361) (lf 3522871) (lf 6778363941))) (node (node (lf 95118293082253) (lf 846777897163571348) (lf 53332690034775) (lf 10939990040)) (node (lf 30238247673863) (lf 12819341497) (lf 8389501029) (lf 1335403)) (node (lf 8117414157133615890572) (lf 128106595131529) (lf 2105597) (lf 16644735096)) (node (lf 1035927981531652258) (lf 123709085524113) (lf 3293515) (lf 1035927981531652258)))) (node (node (node (lf 9463472261) (lf 12685025453) (lf 122060220809414) (lf 3539301)) (node (lf 7674638256168252850316) (lf 16711622837) (lf 14966972575) (lf 10469531676)) (node (lf 7896026205551489900678) (lf 1153025970560958624) (lf 2056371) (lf 13087719478)) (node (lf 53328528777241) (lf 6241787981) (lf 3277077) (lf 15772467302))) (node (node (lf 11208351879) (lf 12819226791) (lf 1810525) (lf 3187075)) (node (lf 29139004497941) (lf 12685107381) (lf 1153045214430625952) (lf 109961766567966)) (node (lf 828750302635262088) (lf 117111747289221) (lf 16712007864) (lf 14362894422)) (node (lf 123705863905425) (lf 7449862223) (lf 3457321) (lf 123705863905425))) (node (node (lf 84122371432583) (lf 12550856883) (lf 139103322218701) (lf 13087408144)) (node (lf 117108525670533) (lf 1564859) (lf 136904835915977) (lf 13423108168)) (node (lf 85837127663781805736280076) (lf 8486430125394151096454) (lf 1153060609606910140) (lf 13422592072)) (node (lf 88255274414894044026257412) (lf 5436448841) (lf 3227973) (lf 88255274414894044026257412))) (node (node (lf 112711552835717) (lf 1499191) (lf 53332689936415) (lf 13087473688)) (node (lf 118207768879251) (lf 12819308721) (lf 139104127393965) (lf 16912449571)) (node (lf 87421577519247) (lf 1044949476249747592) (lf 141304224751841) (lf 126458199326806)) (node (lf 162730942447652) (lf 1008921229187940496) (lf 3244381) (lf 162730942447652))))) (node (node (node (node (lf 1335429) (lf 1433773) (lf 14430134419) (lf 3408225)) (node (lf 113811198828687) (lf 855785096552530070) (lf 123710025162959) (lf 10201366552)) (node (lf 118209782161559) (lf 12685090993) (lf 16040911055) (lf 109963242962996)) (node (lf 8191075032088930599054) (lf 1679555) (lf 3227907) (lf 15033204832))) (node (node (lf 13221601413) (lf 15906349229) (lf 1794139) (lf 3441009)) (node (lf 10403094675) (lf 12685107379) (lf 1585320401457348688) (lf 123155772080156)) (node (lf 1261021641035644936) (lf 1614019) (lf 991335) (lf 12214632502)) (node (lf 123705863954589) (lf 14027432077) (lf 3490073) (lf 16912449643))) (node (node (lf 7305658333200028598407) (lf 8781505959783715618958) (lf 12839366271999406604316) (lf 3441021)) (node (lf 117108257235091) (lf 12685058205) (lf 195719848296484) (lf 15771877406)) (node (lf 102815008792731) (lf 56630687899719) (lf 2056411) (lf 15435874371)) (node (lf 319523) (lf 14966972615) (lf 3309867) (lf 319523))) (node (node (lf 110511187370117) (lf 169328817643556) (lf 139103053717661) (lf 9664495632)) (node (lf 1237015) (lf 1564847) (lf 893035) (lf 15033172003)) (node (lf 121508719730843) (lf 12101424440460528091144) (lf 140754267521246) (lf 138551887888456)) (node (lf 3691372583) (lf 6510223377) (lf 3457353) (lf 3691372583)))) (node (node (node (lf 1597575) (lf 1532079) (lf 117112082825364) (lf 3514795)) (node (lf 82209907429036952849055752) (lf 12416639157) (lf 123710025097375) (lf 136349643374616)) (node (lf 100615985488007) (lf 17248526497) (lf 7315529777) (lf 12080414772)) (node (lf 1318945) (lf 1794255) (lf 3326211) (lf 138553498501216))) (node (node (lf 1105927) (lf 7449485359) (lf 16846135515) (lf 3252619)) (node (lf 12013756563) (lf 12550824091) (lf 1585320401457250336) (lf 136349911810076)) (node (lf 88520954929289) (lf 1613893) (lf 843831) (lf 136351656640566)) (node (lf 15100813471) (lf 15906611405) (lf 3309861) (lf 15100813471))) (node (node (lf 4899020807) (lf 401425) (lf 123709890977949) (lf 3383707)) (node (lf 86321931657349) (lf 16980091037) (lf 131407277777095) (lf 12080930868)) (node (lf 981886983952629915) (lf 118211393167559) (lf 208915598770268) (lf 16643981379)) (node (lf 1859747) (lf 16040714383) (lf 3473717) (lf 1859747))) (node (node (lf 9887797121270329483268) (lf 101716973740181) (lf 9298167940976811278492) (lf 85772107743256)) (node (lf 17044108140551) (lf 12819292335) (lf 1925347) (lf 15435874339)) (node (lf 8117414157133615939732) (lf 128106595147973) (lf 137454927200446) (lf 15436775526)) (node (lf 127005875364007) (lf 123709085556937) (lf 3195211) (lf 127005875364007)))) (node (node (node (lf 4630585349) (lf 1053944579064430754) (lf 52232641372183) (lf 3424613)) (node (lf 6493974569610265067656) (lf 16711622839) (lf 14967038159) (lf 10940022812)) (node (lf 6715326495144419672198) (lf 855787295642878112) (lf 202317387923504) (lf 136351522422836)) (node (lf 53328528793625) (lf 1053962173398220994) (lf 3326221) (lf 16643981412))) (node (node (lf 11208302727) (lf 12819243183) (lf 14698569883) (lf 3473785)) (node (lf 15944596496403) (lf 68723570860061) (lf 1153045214564941984) (lf 100066161770526)) (node (lf 828750302635278484) (lf 11953940561512599404548) (lf 141303956185273) (lf 1736771)) (node (lf 123705863938193) (lf 7449747535) (lf 3326247) (lf 123705863938193))) (node (node (lf 40133852274697) (lf 12282405043) (lf 123709890928845) (lf 98965710602256)) (node (lf 117108257235077) (lf 1564735) (lf 1044962122311188646) (lf 1335363)) (node (lf 33537050976269) (lf 127007083520135) (lf 1711436585126035516) (lf 14228717640)) (node (lf 6778429477) (lf 5436465225) (lf 3350935) (lf 6778429477))) (node (node (lf 112710479126669) (lf 828761849185206420) (lf 53332690034719) (lf 98966247473176)) (node (lf 47830433718279) (lf 12819341489) (lf 8389501005) (lf 1925283)) (node (lf 1302559) (lf 1044949476249747652) (lf 17249018081) (lf 16913170556)) (node (lf 1035923583015338118) (lf 1008921229322191048) (lf 3342667) (lf 1035923583015338118)))) (node (node (node (lf 10000343173) (lf 15906250925) (lf 122060220809366) (lf 3211631)) (node (lf 7674638256168252850312) (lf 136901614280857) (lf 8265145767599913156766) (lf 13087506460)) (node (lf 1253401) (lf 1153024871049330848) (lf 1859795) (lf 109963377180726)) (node (lf 53328528777233) (lf 6241755205) (lf 3375385) (lf 136354877866086))) (node (node (lf 13355835527) (lf 11745419407) (lf 68725987057755) (lf 3219847)) (node (lf 29138736029701) (lf 12685107357) (lf 1053968771877191842) (lf 14228373534)) (node (lf 1269787) (lf 918844288368394372) (lf 140754200363192) (lf 15033172035)) (node (lf 15100813465) (lf 14027448519) (lf 3506473) (lf 15100813465))) (node (node (lf 110510650499207) (lf 12282388627) (lf 123709890863261) (lf 109960827043856)) (node (lf 117110136348821) (lf 12819292335) (lf 16644907238) (lf 1736739)) (node (lf 86322065875085) (lf 8486466154191170060422) (lf 1153060609606779068) (lf 126457259802696)) (node (lf 99517413499013) (lf 6510223437) (lf 3227975) (lf 99517413499013))) (node (node (lf 918828891648401540) (lf 1396149973036613654) (lf 12913148743045081579550) (lf 109961363914776)) (node (lf 100615985504407) (lf 12819308705) (lf 138554371817644) (lf 16912769148)) (node (lf 105014032031895) (lf 1044949476249731208) (lf 17249050873) (lf 14362173526)) (node (lf 162730271342600) (lf 14430150867) (lf 3277149) (lf 162730271342600))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eb62d186350c11 0x85a3d7c257050d 0x12f23d8c2dd05ce 0x191430a47b38af6) (w 0x16542fc841a8c2b 0x167e09485958b3e 0xeb403f47b588f6 0x1ee623d841a8f6f)) (q (w 0x17e23ddc4970839 0x191432147bd8c9e 0x153c3dfc6070c87 0x1f0e29084d48f83) (w 0x54a3e2c51b0acd 0x1f1e0b681750552 0x1f262ad851b0819 0x103a3e5c5410ab5))) (q (q (w 0x9a23e6c0e10676 0x15c43e547cf817a 0x1e3a3e8c7170e32 0x85a3e9c57f0b06) (w 0x157a3eac2db05ca 0x10323ebc5410aea 0x6bc36447d981b2 0x18d42d547db8f1a)) (q (w 0x18fc2f745ab8b9a 0x1f7e2a0855e8fbb 0x18123f0c2c90fad 0x15ec25b46058c9e) (w 0x1f8e0d784910c9f 0x1f9626e85710a71 0x107a2e6c6350b99 0x1c243f3c3ff0936)))) (q (q (q (w 0x1eaa3f4c70b0d6a 0xa2a3f5c5790aea 0xbc414347ed85e2 0x17e630285f88fdf) (w 0x1e0a302c60f0c19 0x1082306c7750fce 0xce420547f186a6 0x1fd62a0855c8fe7)) (q (w 0x126c3fbc3550845 0x1f7e2b987de8ff3 0x15823fdc3390825 0x17d23fec43d09e6) (w 0x8141c185c70c06 0x33412d82748beb 0x20061aa80148fff 0x172610285910b91))) (q (q (w 0xa1a401c3ff0819 0x151410b480584be 0x3440698708900f 0x202e233840c9013) (w 0x20361bd83a106f9 0x172a407c21b042d 0x1d4400a48118c8a 0x183c2e847518df6)) (q (w 0x20561aa84209027 0xce423280cb0825 0xbae1758216902f 0x1de2400c3291001) (w 0x18d43194819837e 0x206e29182888c67 0x81240ec5430875 0x11643ef45c78b8e))))) (q (q (q (q (w 0x10240a5843a8fbf 0x6cc068813c8297 0x1acc35d8014903f 0x73414486d28d77) (w 0xb3c18f48218396 0x15e429c48238366 0x17362e68646904b 0x111415d855304d2)) (q (w 0x18d43234827817a 0x17362e685529053 0x20ae22284f50ab1 0x1fea416c42f0a49) (w 0x1a409d482f88ca 0x172c32285b880d3 0x20ce067813c9063 0x1a1a41ac4f50aa1))) (q (q (w 0x1734133483783ae 0x17922e6c2bb088a 0x20ee30488398c6a 0x20fe257883d86d6) (w 0x1942420c5410acd 0x18d42dd484380b2 0x1042422c6270b77 0x1efc2a94847887a)) (q (w 0x9da425c4b11093 0xb5410b484d84ae 0x75c26342c38586 0x163e2c8858e85ab) (w 0x12ba2c8c1d703f9 0x1efc258484f87c2 0x21461f084b08f7f 0x1ed2429c549042d)))) (q (q (q (w 0x190c2d047b581e6 0x17a630785e890ab 0x164c2d448578b7e 0x1f5242cc12b0b53) (w 0x69418f831d0596 0x21761f384ae90b7 0x161e2c485870001 0x4a22c4c1470311)) (q (w 0x95c139485f80aa 0x17062c985c090c3 0xdaa2eac5930ba9 0x219602d886387c2) (w 0x174a433c14702e1 0xa4c42645938b26 0x21a641d84b0909b 0x812435c3e106c9))) (q (q (w 0x17c41c145c58b8a 0x21b615e82168be3 0x182c314c62b0c51 0x21c6258851710df) (w 0x1254439c1490875 0x12409548758a8e 0x172c32285a090ef 0x191630a85e28b97)) (q (w 0x179a43cc22104e9 0x21ee2d285e78c56 0x1eba057c0af04c1 0x5140c4487d8526) (w 0x16f631585bc90ff 0xb8c2b448818b4a 0x214e27888529107 0x168a3dac1970f69)))))) (q (q (q (q (q (w 0x2d409245a38c6a 0x221e2a08568910b 0x9aa444c2970e45 0x14c095488b8b96) (w 0x2d421e840c911b 0x2246178856e911f 0x7fa449c0bf0255 0x5140b7489583ae)) (q (w 0x169c4098268912f 0x106c2fc84ae9027 0x21ee43d81288bf3 0x2ca44cc05b1129) (w 0x15ba44dc0cb028a 0x2164308489d85da 0x25c1d383f690b3 0x5240b7489f813e))) (q (q (w 0x228e024836a9143 0x107a452c4f50a9d 0xabc29248a787fe 0xae42a848a98562) (w 0x1f7430048ab89f2 0x227223fc47f0706 0x8fc04446018a92 0x1f76162886c8113)) (q (w 0x103a436c5c103f9 0x174c135489d87fe 0x14f22e9c64d0bb2 0x16c100453d8542) (w 0xc6412887dc915b 0x94c3d848af863a 0x9ca458c319063e 0x87c2ae851d0436)))) (q (q (q (w 0x21e043818a9167 0x5060a081430be9 0x4620a1c5830a75 0x95208cc0050006) (w 0x20a430b48b5843a 0x22de243841c9053 0x1f40a982cb02e5 0x120420e407d8412)) (q (w 0x4343a848b9880a 0xc7c10d827a9177 0xb8c244856a917b 0x16c02a865e917f) (w 0xafc16582169183 0x2316248856a9187 0x82412c81e104e5 0x232631a8626918f))) (q (q (w 0x35409e802104ed 0xc7c16f88c29197 0xfbc25e48cd863a 0x185a468c45d119f) (w 0x8840f046178c6a 0x12ea110c27704ea 0x41c410448b8916 0x208603388328c6b)) (q (w 0x20ce0f280e70511 0x4da30cc62b0c31 0x1792315c13b003e 0x8d418e45e59192) (w 0xc7c12987d49193 0x7bc14248d38632 0x235e171828491ab 0x236600f802104f5))))) (q (q (q (q (w 0x7ca45fc57b117d 0x7ce11e82830082 0x964141c237101d 0x203e18f827504f6) (w 0xffc46dc0d9081d 0x237e1d284bc91bb 0x108a2c7c58f0001 0x1641b648e18912)) (q (w 0xb7c464828491c7 0x2396040809e9193 0xa12473c2ef05d5 0x8f414448e98482) (w 0xdaa475c2570f5e 0x21e413b45e58bca 0x23b6244841e90f3 0x1eba477c5030add))) (q (q (w 0x940ba48f191ce 0x23d6127865091e7 0xf423d7c2e30f5d 0x93c33048f7810a) (w 0xdc01e809691f3 0x474005811a91f7 0x47613e86348237 0x18d60e581cd11ad)) (q (w 0x214a47ec4590819 0xb0410b48ff8476 0x8ec4434901859a 0x14742b449039202) (w 0xb8c18e88c90476 0xc6445a831c920b 0x103a45ac2e3120a 0x3fc3f749058046)))) (q (q (q (w 0xbb42b5490784ae 0x1572484c853042e 0x9d4407851d09d6 0x782407c2c90632) (w 0x1eda485c0250446 0xf404447b7804e 0x7ce0e581f28113 0x7d2485c1c91215)) (q (w 0x73413041f58396 0xd86194836084c3 0xd72286c4ed0a19 0xcb425f435d8652) (w 0xd061938340865b 0x7da19fc327067d 0xca41af41f78396 0x12fe275850086bf))) (q (q (w 0x78227fc4eb09fd 0x7240f141e18392 0x2be15780ae83c7 0x241a157c28f0f5d) (w 0x72414145018522 0x7ae0e381ea8507 0xd3219bc323066d 0xc941a5434d864a)) (q (w 0xcd619183348697 0x772282c4e90a09 0x4443fc41dd838a 0x1fe614d881e8f5f) (w 0x231a168c2d11165 0x6b446942138426 0x1f61c4807c903f 0x2459c30d1205))))))) (q (q (q (q (q (q (w 0x1614000458d8b1a 0x62c580008b0b 0xe0a102c5c30409 0x17bc1c1458b8bda) (w 0x17b62f983828b87 0x16621c1c5f70705 0x183c2d345998c1e 0x16b62ec85ac8b4f)) (q (w 0x8122cdc5d90b35 0x18f42c542058c7a 0x161631f85848b17 0x16ca2e1c63f0b85) (w 0x18bc2ee45b38c5e 0x177631785de8bb3 0x17b2000c6210001 0x180c2c645df8c42))) (q (q (w 0x16de2eb85b68b1b 0x522cbc5d70b2d 0xe3400a45d78e9a 0xcae1958014871b) (w 0x52193c3270029 0xc8400a45ed8daa 0xca619480148643 0x521c3c3870029)) (q (w 0x1d1400a43938726 0x17ce39a80148bdf 0x522fbc7390029 0x1cf400a46038eaa) (w 0x188638e80148c1f 0x52317c7490029 0x1d0400a463d8cfa 0x19f638280148c7f)))) (q (q (q (w 0x5232ec65d0029 0x4c1cb40158d3e 0x1a7e36c83968027 0xe5a004c009072d) (w 0x1bdc34f400f801e 0x175e37b85d6872f 0x2ba196c1cf0659 0x70c2f640af839a)) (q (w 0xc8636b83208bdb 0x17ca2f7c6ed0bdd 0x1b842fb45f38dba 0x180e37f86028bef) (w 0x1882307c6e50c1d 0x1bc431746218da6 0x18f633a863c8c5f 0x19f231fc6e90c7d))) (q (q (w 0x195432e467d8d9e 0x5634b80148cab 0x22ca03ec00500f9 0x75c13542f785ee) (w 0x1a7e0eb84c88cbb 0x78236ac1d704cd 0x1b6613b88790042 0x1d4236ac8110da9)) (q (w 0x1e94004800f0026 0x40c07d83268def 0x19342c982668e0b 0x1c760eb84f50aa2) (w 0x12fc39ac2270abd 0x104c1d5851b0e73 0x116439ec7c9081a 0x1d16197840e8e83))))) (q (q (q (q (w 0xeac39cc7390ab5 0x1f2c2a087498816 0x145a3aac4590e9b 0xf9c10187c9908a) (w 0x87447f48b380aa 0xc7418c856b0ada 0x22ca463c49b05d2 0x186426248b3849e)) (q (w 0xb9c18e48d38b9e 0xbaa17bc90105ee 0xc7c18c825104a6 0x94416f831c85d7) (w 0xc6247fc2eb1202 0xacc38e42f785ee 0x241e01482729207 0x8dc10b821304b2))) (q (q (w 0x203c18f831905a2 0x9ec48581748427 0x203e30a84c485a3 0xdb2486c3e106d9) (w 0x89425f486990d2 0x87c403490f875e 0x15aa403c5630abe 0xb2410949118a82)) (q (w 0xb8c29587208427 0x63c25584731222 0xa411281e09227 0x157c28e827304ea) (w 0x244c21e82258ac6 0x1dcc37082c90426 0x244e29a86390c0a 0x24561298251042d)))) (q (q (q (w 0x242c10180490141 0x15d4489491783a2 0xf7c1c149138eea 0x14742b0491987b2) (w 0x1d403b8279097e 0x9fa48dc1751216 0x1ff428b41f983f2 0x11dc255427f8962)) (q (w 0x140c23985668ffb 0x13cc21e85130956 0x24762a087f50abe 0xa3c390852b0ee9) (w 0x13a428949139226 0x7140fe491f89ce 0x16a43164921838e 0x101c08580b29247))) (q (q (w 0x326064814504b6 0x1bec3d289150cd5 0x1c406485ee924b 0x19640da869a924f) (w 0x1fbe08987ee9253 0x18da495c257051e 0x492496c5350b7a 0x1ada419c1fd1066)) (q (w 0x12fa497c2e305d2 0x1b22498c55d075e 0x124c37b493385d2 0x24d64438911079a) (w 0x24de05a81d104f1 0x80a49cc0810319 0x16ec2d1812b126e 0x246c11487b68b47)))))) (q (q (q (q (q (w 0x37c2b081750822 0x242c13c456188ce 0x16ee23380df02ea 0x1ede23380df1235) (w 0x1a9248dc6930ca6 0x24423dbc6630f6e 0x24de2ba849b05d2 0x6740d081971236)) (q (w 0x6740d087b7031e 0x14742b0491b831e 0x42ce45618b76 0x167606f840c8003) (w 0x96c20f8111064d 0x86e10d81e08b77 0x11cc2dd8279122e 0x103c21e833b0956))) (q (q (w 0x18ec2e083ff081a 0xcd22ddc6390c0a 0x245e26184c503b2 0x9d40e880b51065) (w 0x20ce12b828f10c2 0x244c48d85751239 0x18dc31486390c0a 0x2dc092491b8a6a)) (q (w 0x38419040eb81d6 0x39c40a491d819a 0x6742b086ae9277 0xebc2af493d831e) (w 0x15043fa8935127f 0x25061a787ba926b 0x157c1d784510ded 0x1fca4a1c5410fea)))) (q (q (q (w 0x384400494588c6 0x10ec206841d014e 0x251437b84510926 0x15041ff86fb1282) (w 0x3c44998934928f 0x152c2d481290fd6 0x1844316827e9267 0x1d9402d83e11266)) (q (w 0xffc49e8541128e 0x2526070840c9267 0x168c304862704fd 0x251c3b2805b07c2) (w 0x24cc39782570a82 0x246c3c183ff127a 0x2dc2c6427f9226 0x80c26085168b47))) (q (q (w 0x246e02d83e106da 0x28213fc2c904fd 0xc6a032c07100ca 0x15d448849338aea) (w 0x252e0c78932927b 0x252a472c05f11c9 0x65c0ce869305d2 0x253614782869297)) (q (w 0x253e0ce892b0d35 0x12c24a8c92b0e4d 0x24bc499495387be 0xf3c045493382ee) (w 0x24ac32c495580be 0x13a42884957835a 0x1314375495989ce 0x15844a5495b838a))))) (q (q (q (q (w 0x63c0ce87b707fe 0x244c13f824f0492 0x1ede02d81288ac3 0x27438f89551081) (w 0xf4c1f084730142 0x12c425582290cb2 0x118c25f82e305ce 0x1f5c3fa831b087a)) (q (w 0x93c12489330aea 0x24ce29a86390c0a 0x211a3f3c1130fcd 0x4ac258832f016a) (w 0x211e02d83e106da 0x14924a5c43d0fad 0x45c2a0832d04b6 0x107c1a983550f3a))) (q (q (w 0x4a24aac3ff083a 0x252c25541f983f2 0x14ac499494b88e6 0x24ce2b0891304fe) (w 0x255426589410a19 0x210417182e70e3e 0xffc2a085750ad6 0x93c08f89571296)) (q (w 0x17a430283ff108e 0x14d431d85a90c72 0x176448b494b8a56 0xf7c23b89178be2) (w 0x12c425583e107b2 0x1f5c3fa843d09e6 0x198c0d686c10aea 0x252c39d877f0ef6)))) (q (q (q (w 0x9fc12785611266 0x18e430286310c2a 0x158616489130a6a 0x3343a881110fed) (w 0xffc205840d0676 0xd446c806c8fef 0x109404e809b05fe 0x21041e183c9079e)) (q (w 0x118c25f84970452 0x1f5c3fa89351286 0x1dd41ff87eb128e 0x15843c1866b0592) (w 0x152c13f8249049e 0x13d4261409b823e 0xc8c3a1875304ff 0x65c4a786928ac3))) (q (q (w 0x15443d34913833a 0xb8c18b47a789ce 0x4a40fd880e9267 0xabc49980e7031e) (w 0x1db439084f5051e 0x18ec2d486310eee 0x24d604d82490a6a 0x1ddc3b6882b0d45)) (q (w 0x190c49a82b3058e 0x20ae04d85350c62 0x5d40ef83af0455 0x249c10b800901b6) (w 0x20c0a481470bde 0x6340c48081010a 0x24d606487950dda 0x25a415c52b1055)))))))) (q (q (q (q (q (q (q (w 0x5ac13c817d0042 0x4442f7892701b6 0x15bc48a851d126a 0x3243ca86ed0c02) (w 0x5f6174849b058e 0xe0c28a83bd095d 0x245a493c91f1232 0xf641ef854f087e)) (q (w 0x24d627a891b0a2e 0x18ec2e087770eda 0x158431c85e90c86 0x247c04d86310c2a) (w 0x14d431b86291056 0x251e29587309057 0x252e0cb86cb1256 0x9e44a7c1d10989))) (q (q (w 0x255e29387a092ab 0x2d4206495d86a6 0x12ac447812492bf 0x1074210847301ce) (w 0x252c423876712ba 0x18142f4863b0b52 0x223e1ff85350c72 0x244e1ff859d1225)) (q (w 0xeb61d68027067d 0x153c21e852b1225 0x18c4321888f09ea 0xef448b49138a6a) (w 0x1854257851109d2 0x13d431b86290c62 0x16a42f483ff108e 0x14d431c86050c76)))) (q (q (q (w 0x252e1ff859c877b 0x245e1ec84f5122d 0x158448b894b0d59 0x111421f8443077a) (w 0x223c27a854f087a 0x18c432186150ac2 0x17a41ff8913108e 0x18e4302863b0b52)) (q (w 0x14ac4a843bd8a6a 0x12c2489c1970d8a 0x1aa248bc54f0a1e 0x10f4222840d01be) (w 0xef4489891712a3 0x18e43028643111e 0xffc04d85350c62 0x44440a43bd9056))) (q (q (w 0x324207833b0c06 0x65c35886cb01be 0x1072447c3ff033a 0x24ec301491392ba) (w 0x2d406680e1024a 0x11cc255843d081a 0x246c3b3888f1226 0x18ec2e085a90f32)) (q (w 0x18a431c86050bd2 0x223e1ff85350c6e 0x18c432186151269 0x18ec2e086390bd2) (w 0x14d431b8629123e 0x1454281817c9227 0x63c29a86370c52 0x684333819d0d52))))) (q (q (q (q (w 0x108a0bec1970d8a 0x4441aa800f0932 0x114c232833b0bde 0x1e541ff840d081e) (w 0x1d741f0817c922f 0x1b1406f80c9122e 0x5f60ce81970d52 0xb1c419852b0e4d)) (q (w 0x14d431d85a90b82 0x1ebc2f748338d52 0xacc2dd80cd01c2 0x18c432181ad0aa6) (w 0x181425883d30dda 0x154a2ddc5350c72 0x16ec3624917856e 0x24842e4892708ee))) (q (q (w 0x18a448f863b0b82 0x199c1ef84ab0c6e 0x181425884f907ce 0x18c432189170c72) (w 0x16342d745bb8a6a 0x804028804b03ba 0x248407581e703fa 0x12419d837e81d7)) (q (w 0xd4c09485ef09be 0x1074073810d022a 0x20ca0eec3ff083e 0x18c4321854f0b76) (w 0xffc0be88470eba 0x181431d85a90bd2 0x16be48985350c72 0x16ba27cc4f90a9d)))) (q (q (q (w 0x1c9c27c883301d6 0x12c423983d303ba 0x211c3ae86430956 0x17a41ff85c102fa) (w 0x18e4302863b0b52 0x20ac1de888f1226 0x14d431886150ac2 0x244c4a882630136)) (q (w 0x20ac1ff83bd111e 0x14d431886150ac2 0x148c20640eb8136 0x6d40ba890b04f2) (w 0x1da435280df058e 0x198c2a7843d088a 0x244c3bd84f5049e 0x1584075877b0f0a))) (q (q (w 0x14d431886150c86 0x2d44aa40eb8136 0x23943a8417d8f2e 0x114c37b406580ca) (w 0x1943fb83eb07e2 0x5f409341dd8192 0x10942b780e70a3a 0x16c432834305d2)) (q (w 0x11cc28181dd0eca 0x19ac12484a70a22 0x63c3ba83ff049e 0xb1c3c181970d92) (w 0x20e432685a90d5e 0x192431486470c2e 0x13d42a7864b0c0a 0x3ac3d58797033a)))))) (q (q (q (q (q (w 0x1943b2417d8136 0x5f2032c3d307c2 0x324032894b087a 0x6740cb86af0d92) (w 0x19ac1248783031e 0x1960758775049e 0x1bdc42389410ec9 0x11942d488390c0a)) (q (w 0x1934323864b08a6 0x13d4357854f1296 0x103a064c3ff0f2e 0x49419c817d816a) (w 0x250421380e70dee 0x1e8c364847f0c1a 0x1dd43c183ff0e9e 0x56c00c806e83bb))) (q (q (w 0x165c2e482b702ba 0x77423b81411232 0xf7c2d485ad0eca 0x12c432683e107b2) (w 0x1e8c37c854f0956 0x92c12784f50e9e 0x3d43974019849a 0x2dc0738587055e)) (q (w 0x7642e2812b0252 0x190c407891703f6 0x6430886070b52 0x1d3c3d186f90192) (w 0x1eac3cb84f50f06 0x1dd4126824b0136 0x1aba00cc06501d6 0x10f422280659296)))) (q (q (q (w 0x1ebc085875080df 0xffc3e686c90c1a 0x130a05bc7750f06 0xd543a880cd0e8a) (w 0x48a064c3ff0f9a 0x103c1bc80b50092 0x124c07386f70672 0xf4c4a0841d0842)) (q (w 0x1dd403780188283 0x26c07587ab0f06 0x1be45287968033 0x145c05b83e10ec9) (w 0x65c03786490c52 0x1e5c00c87ab09ea 0x21c2037c0eb0136 0x4443a840b787c2))) (q (q (w 0x45445d415d8216 0x3240a0851683bb 0x19242d486170c52 0x1d94452864d0c8e) (w 0x1dd41ff806f016e 0x1eac3cb84f50f06 0x6600c809b01d6 0x10f422280650ee9)) (q (w 0x3ac3c187ab0032 0x15d43fa40198136 0x6e00d84c880cb 0x9d2037c3530839) (w 0x244204dc257051e 0x43430140b785e2 0x7140ff40c9822a 0x406040eb838e))))) (q (q (q (q (w 0x306164809a8003 0x1b2a0a0c5a90c75 0xe6c19a42b78936 0xef602d81fe8737) (w 0x218200dc1d90035 0x14d21efc28f0592 0xd4c26944278282 0x13e61ff841088ff)) (q (w 0x15422cbc05b06d5 0x253210cc4fb0432 0x28c00044fb84ae 0x16be01683268b5b) (w 0xa322ddc05b0255 0x3c2f7460d83de 0x13e2325c0090026 0x3843014745865e))) (q (q (w 0x1fde2f486388f5f 0x16ba415c1a502a5 0xea423745af8392 0x4c1944833881e) (w 0x24007860e908f 0x882438c7810026 0x8863e6825b019a 0x223e1aa81150841)) (q (w 0x12c245dc3ff0849 0x179c1b6483d907a 0x37c04d45e78b4a 0xffc03748e5858e) (w 0x244e1a1842280df 0x103420783a9067d 0x246e00280cd122f 0xea4490c009067d)))) (q (q (q (w 0x12aa493c40d081e 0x126c35f49358a9a 0x252e24d86bc9277 0x1fd24a6c49b0d71) (w 0x220409449518ae2 0x145a4aec20112ab 0x10f4255496189ea 0x25961df83f692c7)) (q (w 0x9ca4b3c4f10acd 0x259a4b4c1cd0392 0x147413b496789da 0x25b6163869692d7) (w 0x10924b7c29d0a75 0x12ba4b8c0e70686 0x25d609589738f5a 0x14ea4bbc9730251))) (q (q (w 0x38400a49798af2 0xb1c4b4497b81be 0xd54423497d8d2e 0x159426c4847869e) (w 0x25fe066832889b3 0x12b628b886f0959 0x25ea4c0c3ff0f99 0x13bc196497b819a)) (q (w 0x260e066840e865b 0x1432483c90704e9 0x244442089858486 0x24fe49f8950930f) (w 0xcaa4a8c03506f1 0xd041bc4989880e 0x262e03b81748683 0xa7429d85790031))))))) (q (q (q (q (q (q (w 0xd0c20e40198032 0x263e1d5833e931b 0xc9419183650e65 0x27c00e809c9323) (w 0x265623e84ae9327 0xd724cbc4930839 0xca24ccc4cf0792 0x115c22580a50012)) (q (w 0x266e021840b081e 0x18e24cec0ab02a5 0xf8c257499f8c0a 0xfa425d49a18342) (w 0x26962be853a9347 0x15ec3d882c51179 0xbde17182f6917b 0x4da4d3c6170985))) (q (q (w 0x26642b349a9820e 0x26b6083841e9357 0xbda4d7c99f095d 0x13440fb42f78aea) (w 0x221a4d8c0450482 0x15fc29d49b38aea 0x41c40d8420936b 0xf24267850c936f)) (q (w 0x26ee1f385169373 0x4f2414c8290ab1 0x9ea4dec137006a 0x8c016813d061e) (w 0x270619d81e0937f 0x7822acc7bf0ab1 0x4ca3dfc27710f2 0x23a24e1c0cf00c6)))) (q (q (q (w 0xffc21048e98486 0x271e02081f6938b 0x216a3e0c4f50f81 0x1f5a42dc2bf122a) (w 0x207a4e4c2cf08ce 0x23a4429481f90b6 0x216e473856d0ad6 0x23a60d68915062d)) (q (w 0x15aa012c025012d 0x11642b149cb8af2 0x23fe0e088fe939b 0x10324e7c583096d) (w 0x16ba4e8c40b0056 0x274e13d827504b6 0x1eda4eac0bd0249 0x29c19049d78b52))) (q (q (w 0x10dc4e8840d13b3 0x21aa21bc7370862 0x2762435c323064a 0x66442e49d981ae) (w 0x37419d841290bb 0x21ae435873293b7 0x15b24eec52b0e9d 0x2419049df891a)) (q (w 0x116439b49e18026 0x27960d5813693c7 0x279e191832506d1 0x1d0c4f4c32305a9) (w 0x1cfa4f5c6310c2a 0xb3c2b1486b90d6 0x27be167855e93db 0x279c3fbc7f70a69))))) (q (q (q (q (w 0x14ac38d49e780b6 0x29c06e832093e3 0x24fc24e800893e7 0x82410782a91212) (w 0x1d2c36b8151029a 0x18720a6c5410ae2 0x119c39b486d90da 0x5d4013841093eb)) (q (w 0x54c0d2873713e6 0xc842af851b0a8a 0x10dc4fa82cf0afe 0x12ea4fac9f10e9e) (w 0x164c30e49f787da 0x5324fdc26b13f3 0x1d3c21b832113ea 0xf1c210414d93e2))) (q (q (w 0x27f639d89f5883e 0x1cea4ffc1bf026d 0x14c44fe4a018a62 0x157c2ae83af0026) (w 0x2ac058874b0afe 0x280e14f827493fb 0x56e13485ab02b5 0x200a2d5c29d04e9)) (q (w 0x15044fe4a0588c6 0x281e2b8891093fb 0x80a504c4dd0a71 0x12640094a0b8b72) (w 0x1cec39b841f140a 0xaa4167814f0a62 0x29c05880ab13fa 0x10dc38d874b029a)))) (q (q (q (w 0x56a0a6c9f10e9e 0x103a0adc2bb017a 0x20cc40149fd8752 0x27f42064a0587fe) (w 0x20ce419840c93fb 0x1c0c48e8a051401 0x1d4c222813f02b6 0x4fe34e873f033a)) (q (w 0xaec3a9871d0e85 0x5441548a030e06 0x276441985230162 0x1d4c34e813f0cf6) (w 0x56e1508978827f 0x103c154c3ff1401 0x27661ac87ba923b 0x14bc29887470e76))) (q (q (w 0xcf400482a9140b 0xc844f9874b123a 0x27c43a7814d027e 0x2812154c71b086e) (w 0x2c44fe80130162 0x1d2c09f89f30552 0x27c43a784370e36 0x15aa058c737029a)) (q (w 0x1cda09fc2b1055a 0xa8429d414d88b6 0x12e2156c5830553 0x15dc29c491d8372) (w 0x54422d89d093e7 0xffc47680ab0642 0x27a40eb89fa82a3 0x4fc0a8873693f7)))))) (q (q (q (q (q (w 0x2c450085770912 0x1c6c21b89f10e9e 0x54620281528163 0x10de20e8043083d) (w 0x28062f186150ac1 0x22a421a849b02a5 0x22a600583ff086e 0x1092502c3ff086d)) (q (w 0x10426c4a0d8222 0xd6c29c8421086e 0x159429c44d98a3e 0x135c26980410846) (w 0x1082269c35b09b2 0x16c41f44d78082 0x11cc4a6867b032e 0x147c2108437020a))) (q (q (w 0x1cda26cc35b064a 0x1ccc1f084d91152 0x542269c4d309ba 0x15dc0888437027e) (w 0x134c39f88e10912 0x1c6c297874706b6 0x12da058c0b10016 0x14c438d413f8372)) (q (w 0x12da058c0b10e76 0x15c0944151834e 0x159c4c2856a834f 0x1c6c05889dc89a7) (w 0x13661ff89448163 0x22a61ff80d31015 0xc4e09a83130271 0x10da4a6c51b0abd)))) (q (q (q (w 0x237c2b149858a36 0x16040df84b691bf 0x28461ff88ec941f 0x1f6225cc4910971) (w 0x101c0594a1387fe 0x285607e80c504b6 0x1fc250bc4030819 0x3c4f04a1987fe)) (q (w 0x279c33d49e18e96 0x120c2a3843a93cf 0xf041e1856c9437 0x287e1ff8940943b) (w 0xe94205851b0ab5 0x100440e4a218742 0xde240eca2113c2 0x6fc25e4a2380ce))) (q (q (w 0x6e40a684bc944b 0x2f4150867a829b 0x1c0c4fd814d0d3a 0x27c43a78743053a) (w 0x15dc4f8874f0a76 0x1cda0a6c9f10e9e 0x100450d49fb8896 0x286e4fd80b10e6e)) (q (w 0xc82513c405086d 0x136c3a34321818e 0x1704100852f03ca 0x93c02c83670bd6) (w 0xf0c1df87330cb6 0x286c4f083e907da 0xf4c38d8323064a 0x28041b34a1b829a))))) (q (q (q (q (w 0xfb4399865b00b2 0xc8c19289e107d2 0x10ea500c54b07a6 0x286c28c851f13f6) (w 0x27ee0a68a010162 0x1d1c26d85190e71 0x1704100852f03ca 0x93c02c83670bd6)) (q (w 0xf0c1df87330cb6 0xc944f083e907da 0x28062be83d30646 0x28041c7881d0e6d) (w 0x534058871b13c6 0x1d3c4fd87530afa 0x120c4f040b193e2 0x2c60a680b10782))) (q (q (w 0x15841d18a210e6d 0x1641b385e30c2a 0x1ccc1e98323064a 0x2c41f9865b07de) (w 0x27c43a78577029a 0x137429787468163 0x19ec2988018829b 0x2c439f871b053e)) (q (w 0x53438d43678a76 0x186c2f48990829b 0xd9c381874305aa 0x53439983e10646) (w 0x15e429c80b10e7e 0x53620387f08163 0x277216ac0d70641 0x12aa058c71b0162)))) (q (q (q (w 0x150445f432188f6 0x19ee3fb836886cf 0x6a439f847b0d71 0x14a43a741a9837a) (w 0x6f235cc979037b 0x6f605886b90532 0x185435cc6310a69 0xa64381874f13d2)) (q (w 0x1fde058871b8522 0x20760de889d0e75 0x1144eec2e30515 0xffc210881d05aa) (w 0x1cec3fb80b1020e 0x6f639b8743037a 0x1f2a3fbc4590815 0x9da40ec4590ae6))) (q (q (w 0x14a439d49e181b2 0x8c015813893c7 0xdc01c89b693e3 0x17a4476886a936f) (w 0x1d1c30d83ff0fe2 0x14a429385610e76 0x15844bc874e8ac3 0x158605882950a96)) (q (w 0x26dc1b881bb00d5 0x1d1e4f88139026e 0x23c2435c9eb0a69 0x95c14880d910f2) (w 0x1d2c36b886b0e06 0xa644da486b8162 0x1d4c058886b0e9e 0x1c6c3a145618ac2))))))))) (q (q (q (q (q (q (q (q (w 0x41c4f1471b8162 0x196a3a9c0b10ac2 0x106c1b481a900b2 0x184c30d87bd0bd2) (w 0x213409e870313d2 0x1ccc38d87530e9e 0xb54011833b0e86 0x3ec382873b0b5e)) (q (w 0x158407381070206 0x2c419186d7064a 0x1b6409c41a9837a 0x6a60d48736837b) (w 0xa3216ac5b303d5 0x6a44f3432385e2 0x2400985f68353 0x262220dc773001e))) (q (q (w 0x1586211841f06b6 0x231a1f5c3eb11ed 0x18f22d7c57b035e 0x1a34004800f0026) (w 0xfa41f7800e8c27 0x89c15282168cb7 0x982113c55f0ab6 0x2752054c0a904de)) (q (w 0x10144cb426f8322 0xf8c0cc84ae8e0b 0x1cee22b87f28e37 0x1d0e12283cf0a19) (w 0xdb23a9c4f50989 0x2942f6484d90ae 0xa4c4bc485784ea 0x21ae08384208527)))) (q (q (q (w 0xef2463c0610bd9 0x24b41dec1c5038e 0x215e483885691e3 0x1bba47bc5350df1) (w 0xb7c14281ef0a4e 0xa3c14986f904ae 0x235c020885683df 0x1bcc3ee828f04ae)) (q (w 0x70e15781c303de 0x4ea0f7c0550255 0x148c13b4293936e 0x3c00985ec90af) (w 0x14ac36849898012 0x14ea0e1c1c3132f 0x15e44b7429f853e 0x15bc28d842493ab))) (q (q (w 0x27540e186f893c7 0x88620182208387 0x279e37584f512b5 0x114c4c449e98c2a) (w 0xc824f5c6f308ca 0x9741424321832e 0xec411484be93e3 0xec628d84108453)) (q (w 0x157a4fdc2971369 0x253447e4a0188ce 0xf0425e494d88b2 0x3c0df8a0f1437) (w 0x150c2f687f70756 0x157c06b80c70a36 0x1bcc159894d139a 0x150c39c494d88b2))))) (q (q (q (q (w 0x283e17189b2939b 0x1b44514c29712f1 0x28ae29486f90a62 0xf8402d884d0779) (w 0x21344a086da909b 0xcbc4f5845b0dce 0x2f4207840d0d2a 0xffc0e186cd016a)) (q (w 0x7141358a2b0dc6 0x1bba426c1c30d9a 0xa5c26e86d10a5e 0x27ae2bf89b50a72) (w 0x1b6c4f589e70df9 0x173c30c85bd077a 0xa844da43bd909a 0xef40ad86728b7b))) (q (q (w 0x1bcc4c443bd8dbe 0x53607e814c8de7 0x21361de85270df1 0x7140e3804903fd) (w 0x26260838996838f 0xef437c8a2b0dc6 0x10141e086f293cf 0x20344f387f10846)) (q (w 0xd4c2e081c706fa 0x231a0e3ca2b0dc6 0x131c197837b00ce 0xd4c0a681c70c3a) (w 0x714375884d0dde 0x23da0e3ca2b0dc6 0xdf631d837b877a 0x714133894d0dbd)))) (q (q (q (w 0x228a202c1c30d9a 0x63c21181350686 0x10f425384b108e6 0x17a430285410abe) (w 0x1b9c1f0837b0c72 0x99c05a82b3080a 0xdf42c989e704d6 0x1b3451586e3038a)) (q (w 0x71c1bec6db0386 0xacc50086de838f 0x70c36681c504ce 0x156c279895a880b) (w 0x10142e7861908ce 0xdea202c6df0a82 0x9ac1bdc8110c62 0x1a5405e86eb838a))) (q (q (w 0x19cc0e186cd080a 0x1bac36641c7838e 0x1fc41be44058386 0xdf651586e31036) (w 0x71e0e383bd09c5 0x53409c80670bd9 0x1b8c1be81f1038e 0xa5420280b51456)) (q (w 0x26241de86f9132e 0xef437c8a2b0dc6 0x1b7c2338802838f 0x71c33980bd0d2a) (w 0x28ac3718405016a 0x1bba0e3c1c30d9a 0x237a0e3c1c7109a 0x71c37e437d88ba)))))) (q (q (q (q (q (w 0x5d41d68412838f 0x14d44f48630875b 0x71e1de86f9038e 0x71a202c4890839) (w 0x41c18945ed8af6 0x1b4451586e30627 0xdec13580b50a56 0x17040758049038a)) (q (w 0x1be40e385350c76 0x1bae0e186cd077a 0x256c23989350df9 0x1a541ff806f1016) (w 0x19cc09080bd0dbe 0x1b9c51586e30dd6 0x99c29386ef0bda 0x7141bd826b016a))) (q (q (w 0x18e430286310c2a 0x14d431d85c101d6 0x70c36683bd0df2 0x23c418986728243) (w 0x3ac02481210db6 0x2d429a863b0b82 0x14ac368837b04d6 0x71c51586e3038a)) (q (w 0x70c36683bd0df2 0x4861d18a2081d7 0x24fa0e1c0110441 0x15cc3aa41c58a82) (w 0x88601589be838f 0x1d1a189c58111fd 0xe141fd437b852a 0x100c48d43bd87fa)))) (q (q (q (w 0x7162b881c487f7 0xdea110c29b0441 0x2ec2d1437b820e 0x210c33f40bb81d6) (w 0x8a40ba43fd9182 0x76c13545a38ac6 0x17b62b9884083b7 0x12f21d5c3ab0ac5)) (q (w 0x27e4263467387ea 0x3e409344c784d6 0x192e3ca864a8d2b 0x13d4428880f0c0d) (w 0x1b46070897e8d9b 0x31409b46db881a 0x6fc09e40c581fa 0x14a429587228dbf))) (q (q (w 0x1b9e284856e8dc7 0x1b8c39785310f05 0x1bbe41484c48dd7 0x2102379ca1b096d) (w 0x8c428a46f98ae2 0xba446246fd845a 0x21e17980868e8f 0x1d5601a80390845)) (q (w 0x223f8c3531171 0x12aa406c3f307da 0x16121cec4af073a 0x3ac2c7458581d6) (w 0x161e07585868b1f 0x171a2c6c0eb0b19 0x3ac2e445c781d6 0x171607585c48b93))))) (q (q (q (q (w 0x17d2102c0eb0409 0x3ac00045f581d6 0x3ae07585ac8003 0x1d422d6c3d50be9) (w 0x17fa40dc0c3019e 0x16342e345df8bbe 0x17fe0eb877a8b8f 0x20a63b383e30cd9)) (q (w 0x4c004800f0c7d 0xf3430948438f16 0x15d44d989110856 0xb2403287e1075e) (w 0x228e4e4866e909b 0xb8c45cc52b0cf1 0x25bc347484d909a 0x19e2426c575109a))) (q (q (w 0x107a462c2e30a62 0xeaa463c407021a 0xe8c1bc43ab8752 0x23c605e86a291bf) (w 0x148c0838295050d 0x23fe08388a691ef 0x111e2c585fb088d 0x18c48a8073012d)) (q (w 0x17ee473856e8b17 0x104a48dc9670011 0xde249ac33b01ae 0x7e19d8413003e) (w 0xbf618182fd0a75 0x1cb2181c3e1094d 0x2536171893f8a56 0x15724adc2fd0f4a)))) (q (q (q (w 0x176a275c4eb09e2 0x5c1cd8231040a 0x80c26485170a26 0x170430a86290b22) (w 0xad431d86310c6e 0x13d438e85350572 0x75c101401783ae 0xe6e29587a4840b)) (q (w 0xd2e2f885dd0695 0x127a2aec35b1419 0xe541c8896705d2 0x17760eb864a8bb7) (w 0x25fe09d80a50279 0x4a24b3c48912cd 0x4142eb4989832a 0x15a24cbc97f0276))) (q (q (w 0x31c2eb49bf8af2 0x13b44ad856893cf 0x149c3d249e989e2 0x13c4276895b137e) (w 0x4f406b899693d7 0x13ae2bf84ea932f 0x280614289c7050d 0xa12436c86d0989)) (q (w 0x271e12b84fb138e 0x13bc27883ff0a49 0x20c41334a0d84ae 0x26fa418c1d70406) (w 0x286e27884ed12b6 0x75c3b9817d04d5 0x1c54271836f0c96 0x136c142852304ae))))))) (q (q (q (q (q (q (w 0x164c18884ef09da 0x27a44ad85350c76 0xe441ca8a1b0f4a 0x28864f5879d0716) (w 0x192c2c888610e29 0x28840f281fd03a2 0x1704188830d0492 0x1e944f485350c76)) (q (w 0xe2c1c883951436 0x1cb450d839a83fb 0x177438a41fd83fa 0x7940e887c304e6) (w 0x170402d82010406 0x13b412485350c76 0x1e944f48311061a 0xe441ca86131436))) (q (q (w 0x7f44f5879d0716 0x11fc294878084e7 0x13bc0fe82730ec6 0x1e944f5879d09da) (w 0x26fc3d241fd9436 0x256c27684f10a52 0x26dc12f85d684e7 0xc5409d82870c56)) (q (w 0x14ac3968569020e 0x7f44ad84ed09e2 0xe2c1c8839510e2 0xa541398a1b0f4a) (w 0x1e940fe852b0e5a 0xa544d441fd9436 0xac053832884e7 0x33c06183288057)))) (q (q (q (w 0x1fda053c1b1026a 0xffc4e8413587fe 0x35c4f3430d88b2 0xe2c1b983f6862b) (w 0x111425643738722 0x12b6083828a88ff 0x135a2eec05b0405 0x17243114045808a)) (q (w 0x16362c685b489af 0xd96261864506c9 0xdcc04f836f00d9 0x103c045842100fe) (w 0x2c056883302d6 0x2bc13080a9000a 0x176c3b983ff0a4a 0xe2c10a82110416))) (q (q (w 0x7f427783950722 0xa5c174829d05fe 0x15a417a84eb0542 0x13c441289790a6e) (w 0x13d4407406d89da 0x1e02054c1d700ff 0x1cb403689670a62 0x20944bc8537052e)) (q (w 0x2b642c885080db 0x220a057c1d70ea5 0x271a0fec4ed09e2 0x8642e3420b851e) (w 0x97c084889a8423 0xe7c25842198806 0xdb2130c3db06da 0x7a42c3437380b6))))) (q (q (q (q (w 0x14c439644eb8b8a 0x15ec4b381fd0f02 0x10fc48c44ef8f16 0x1e5229bc4ab095e) (w 0x7f449f4017802e 0x1b43d287a90aea 0x3b407b858e83fb 0x1b429487a48b93)) (q (w 0x12bc1f080168bb7 0x1b1c50681970e2a 0xb8c2b7849b0ee6 0x181427284ed09e2) (w 0x13bc29a81fd0c72 0x1e04346806d0f4a 0x1b43d2893f0bb6 0x11cc4a6856e802f))) (q (q (w 0x1e9427684f1002e 0xad42a8401780da 0x143c322c5f50c47 0x12bc1ce843f07b2) (w 0x1b1c38a81970956 0x15bc3b9849b141a 0x139427684f105c6 0x181431886430e96)) (q (w 0x13bc34685350c72 0x5c0fe824d0496 0x176c3c0806d0f4a 0x7f603687a5127e) (w 0x1b1c0cb80f103f1 0xb5c17182e90e5a 0x5c0fe84730ade 0x14d431d85d50b52)))) (q (q (q (w 0x1e9427684f109de 0xe6a00bc68d00da 0xa544ee41f980da 0x5a16bc01703fb) (w 0x258c2094315862a 0xc5409b837b031e 0xa5416b8421008a 0x11600b83ff09de)) (q (w 0x181402281f90e59 0x1b43d285350c72 0x1162ed87810ee6 0x5c0228107127d) (w 0x1b43d285db0f02 0x13b4278856e808b 0x1dca036c04508e6 0x11cc2ed8781114e))) (q (q (w 0x5ac23741f9808a 0x265c011801d0826 0x15d41828773062a 0x246c03682fb0602) (w 0x41407e899d0bae 0x11423981f90202 0xe2c10a85db0f02 0x128400b83950722)) (q (w 0x3dc093401789de 0x15cc488401d8096 0x80c11681ea808b 0xa4072406d83fe) (w 0x80a072c0c107be 0x160411241f980aa 0xba449e42158592 0xc06124831a85af)))))) (q (q (q (q (q (w 0x180a18ac1470309 0xb1c168437b80c2 0x1712068c29b01a2 0x213434842d185aa) (w 0x6cc06842d58cee 0xe2e171828681a3 0xabc3984391852a 0xb7c0e58216872b)) (q (w 0x5c143828905b2 0xe6e2d8806c85b3 0xed61da83bb0a21 0x4da272c081008d) (w 0x92c2e244ed852a 0xad413344ef849a 0xe0c2db81ea89e3 0x12e20f5c345068e))) (q (q (w 0xa6c13d44b98af6 0xf601e81f68b6f 0xa122eac2e31279 0x15aa2ebc1cd0396) (w 0x13c1b445db85c6 0xa5446b404f8692 0x6fc45e831886d3 0x1ec2346c0170536)) (q (w 0x5c10b46c7802e 0x1c5600b87d4842f 0x1f72161c0170585 0x5c461472d802e) (w 0x1d8e00b88cc8e97 0x239a141c0170505 0x5c4804773802e 0x1e2e00b89088f03)))) (q (q (q (w 0x223cac017115d 0x5c1094009802e 0xbae00b82ea8427 0x201a3cec0171161) (w 0x5c48a47a5802e 0x3e00b800e8f53 0x249a009c0170025 0x5c49047b1802e)) (q (w 0x1f5600b88bc8f87 0xbda3eec0171335 0x5c42342f7802e 0x211e00b885a900f) (w 0x207a426c01711d1 0x5c189481f802e 0x89e00b82268627 0x203232dc0170cb5))) (q (q (w 0x5c2fd480d802e 0x5e00b858a8bf7 0x144428b822f0a09 0xb5e16b86b48b17) (w 0x9ec147829b0cf1 0x232450048598e5a 0x19f242dc25705c6 0xda431048618012)) (q (w 0xb244b4821286d3 0x2400986209107 0x22be00986029137 0x2182458c2c50d8d) (w 0xda2430c013001e 0x734003800d0396 0x3c45743698022 0xbcc37348af8012))))) (q (q (q (q (w 0x132627a84c88dcf 0xbda45ec0ab02dd 0xf242b342f786d2 0x127a1e3c361078e) (w 0x230e4888887079a 0x24009800f0029 0x39c49782869193 0x3c44d48cd81e6)) (q (w 0x7241ef86fe9137 0x239e1e984ae87bf 0x42608781090ea1 0x23ba474c86f0a29) (w 0x3e409248ef88e6 0x242624786f69203 0x4a26ac50309a9 0x272a48ac44f08be))) (q (q (w 0xedc289491b85d2 0x179c09443b78a2e 0x248628385ec8bcf 0x249e241848d0ded) (w 0x195a49fc42b08d9 0x1d0c2b7494d80ae 0x185c4a74743831a 0xbb61768588929f)) (q (w 0x1bda2c4c1950cd5 0x14c4394495b8906 0x12440a849638a5a 0x1246159883482a3) (w 0x1bda4b3c54b0fd5 0x1d924cbc44d08ba 0x221a4cdc78d11a2 0x2da4d4c50905e6)))) (q (q (q (w 0x2de23d86c908e6 0x26de24a849d1135 0x12ba161c2c30abd 0x1e92437c51110de) (w 0x271e18c89bf846e 0x1d8a4eec2490405 0x234425f4763938e 0x15a41e68910897f)) (q (w 0x68442f49c78a82 0x151449887a490bf 0xc6c3d4825104a6 0x7be0d081ee8f4b) (w 0x199c362881f0d51 0x16cc277481f8dda 0xc4a2d9c06d0406 0x230602d88c10dba))) (q (q (w 0x1ea2498c2b304d9 0x6b4175831d0582 0x6e42d142c185c2 0x906120828a85d7) (w 0x279e14e82970e01 0x1fd418c821f0d8d 0x87e16781b31046 0x26ca3fac5cb024d)) (q (w 0x1e0416686c70a12 0x2400785f29047 0xb842eb49b38026 0x27ae312851293d3) (w 0x1ce2500c04b0251 0x264a506c55b074a 0x256c25b4a1b901a 0x74e0e9826692b7)))))))) (q (q (q (q (q (q (q (w 0x21a21ac43502a5 0x15ec3a34087893a 0xbde13e82f68e8f 0xd2a00bc007002d) (w 0x15ec346434b864a 0x216e147885a8d1b 0x233210fc575043d 0xd240f548cd84fa)) (q (w 0xbde14a82f683d7 0x7aa00bc1bb002d 0x15f450441eb864a 0x1a5602d8694864b) (w 0x89616984610449 0xa32169c2971349 0x12144844a218a3a 0x127428383ea9213))) (q (q (w 0x135e26b850487d7 0x256a282c1490311 0x12344d1495b8de6 0x266c4ad89971457) (w 0x256e3c685730eca 0x220e0df829b1105 0x19720a0c1410249 0x165409249979022)) (q (w 0x266e4cb89ea8b2b 0x12ba4f5c57d0a71 0x17c27248e991d2 0x17e0f88357021e) (w 0x21421abc4dd1049 0x265c2d044e5887a 0x16c517c12b145b 0x3b4199858c9463)))) (q (q (q (w 0x74093890d00da 0x16c2d085b90bc6 0x1c7c0eb89970b1b 0x1c82519c0b10e4e) (w 0xb8c4e34a3593f6 0x3cc16086bc946f 0x16840f781250cbe 0x28e651886dd132e)) (q (w 0x184425784730ba9 0x16c1f0812b0b52 0x15fc14b8a390eba 0xb0432f4a399466) (w 0x163232fc6dd0d7a 0xf844cb85e31322 0xa5c40f81d70cbe 0x6840ce8a330afe))) (q (q (w 0xb5a2c6ca39032e 0x195a16bc47308f6 0x65c0d086b50582 0x16c1f082d712ea) (w 0x1c0438382970afe 0x132c1ab858d0d9e 0x163614b853a85af 0x16343938a310e3d)) (q (w 0x1afc4f483128cbf 0x207e0cd81910cc2 0x265c18f85b913b9 0x230440f86a3059e) (w 0x63c3b6876b03ae 0x199416086c2903f 0x2306374819b0322 0x1a9c23382cf0ec5))))) (q (q (q (q (w 0x207c4d286e91182 0x226a3b1c18f052e 0x12f43798121139a 0x1d8c390872508b2) (w 0x152c3e9865f031e 0x1c04169870c8cbf 0x1f4c504865f0ec7 0x49216bc54b05ae)) (q (w 0x119c4f6465f8f5a 0x207e41187d68f5b 0xb5e16b89fb0cf1 0x164c0d689310f49) (w 0x12bc02a86110cd6 0x1e5c0eb86fb12ea 0x27c2d388769137 0xc1c13680830ba2))) (q (q (w 0x6b43d282b30f02 0xf4c1f3866b0582 0x75c37d82e11136 0x222c09242c18f2e) (w 0x75c16086c901e6 0x25d205bc0b70f2e 0x1c5a160c05b07c2 0x249205bc68f016e)) (q (w 0xb3c2af831b0a8a 0x1b2435782e108ce 0x63c0cb81a1033a 0x2de3478775016e) (w 0x2da014c0290825 0xb5c397854b0fd6 0x19ac3ed8672816f 0x4943b2805501e6)))) (q (q (q (w 0xb863c685bb0256 0x1b244688909096d 0xc1e3c685810fb6 0x16043ba845905c1) (w 0x265c3cb42e18f1a 0x1c5c17085a10a8b 0x6541fa866a8b77 0x160422c8307097a)) (q (w 0x1a7a183c18f0f1a 0xccc30c836d0a1e 0x16c413585850b9e 0x49c101806d01da) (w 0x16842dc85e3003a 0x1d3c3cb854503ae 0xc1c3b284cb00b6 0x1a3c05b85bb0eea))) (q (q (w 0x4aa00ec2d70e2e 0x3b602d80b7884e 0xb5e2a087350f95 0xa2200ec5290039) (w 0x184a183c1cd0396 0x5d21fac45108c6 0x632213c07101ba 0x117420d450f810a)) (q (w 0xfcc25e4545889a 0xc644df831e8b77 0x1cd611b82168ce7 0x146c2a189450ded) (w 0x1f6e2d488928f4b 0x21de22884631191 0x118622c84610d45 0x26da44dc3a1067d)))))) (q (q (q (q (q (w 0x24bc40f893d08c6 0x19f2369c6b70da6 0x14c400e48c18196 0x225e0658896803b) (w 0xfd2464c7e50ead 0xfd6462881f138e 0x136a161c4670585 0xcac20849098786)) (q (w 0x3c00487c30026 0xd242cf4931872e 0x6e4339404d809a 0xe6e2c2839a8b3f) (w 0x19ce29a83e1135d 0x13249ec0f71401 0x65c35a404d81ee 0xb3c2c0859e81ef))) (q (q (w 0x25162be87408b3f 0x25d629a89d70c75 0xb0e2a089a90585 0x272405e85290d5d) (w 0x14a43ba4991803a 0x275c30849919322 0xf844bb49af895e 0x65c23d897780b6)) (q (w 0x26de34986a101e6 0x1be6283849d0df1 0x2f434b8877103d 0x1a9a43bc6f91392) (w 0xe2424f49b7936e 0x27244db49bf870a 0x25142b88a0910ee 0x264400e80bd016a)))) (q (q (q (w 0x264413e8a3490ef 0x14c4390499190ee 0x218243bc8771322 0x14a438b499188c6) (w 0x21ba4ebc877136f 0x221c4eec4730a06 0xb5c11384f30f16 0x1504367854b0fa2)) (q (w 0x11444c8478b87c2 0x1a640ce878b0fa3 0x1b3c37c89a90586 0x15c450487070a66) (w 0x28244bb87068587 0x11ec0cb80f30ae2 0x251438682c30d6a 0x7405a870913ae))) (q (q (w 0x15d41fa401d90ee 0x7600e86810cea 0x1ce2161c33f0fed 0x26fc46183f588a2) (w 0x250c51b86ea8df3 0x263a3c5c4151046 0x1be450347f7800a 0x1be62a084a1082a)) (q (w 0x3cc13780bd1459 0x1adc33c869b0e4e 0x27242de82e30a62 0x14c436946f98df2) (w 0x5de0bb89fb12c6 0x156c4e8898f0815 0x221e23389ee8da7 0x184a43dc87b06d5))))) (q (q (q (q (w 0x146c20548c388a2 0x114423188429287 0x264617389de92ef 0xb0a0d3c19b034d) (w 0x1eca161c45913a2 0x142c4c849a9837e 0x26fe1f484b49323 0x8524ebc0a501c5)) (q (w 0x20ac0b949e9851e 0x222e44586949057 0x28344f6c3090979 0x27b41d549ef8abe) (w 0x146c161840b0242 0x282a4f6c45913de 0x24824fdc24f00aa 0xfc0c64921891a))) (q (q (w 0x28062938710807f 0x2402505c6cf103e 0x250c2af4901833a 0x25a64b486ce9287) (w 0x17222efc5df0891 0x1444494a3380a2 0x267e4cf8534946b 0x1a4a51cc5d50d6d)) (q (w 0x2e42c74a3b9392 0x100443a4a3d817e 0x28fe087828c90eb 0x2232520c0e10c79) (w 0x16c42da85850176 0x16d60c881288177 0x28fa0fcc24f03f1 0x14bc3cf488d83e2)))) (q (q (q (w 0x14fe270853e947f 0x14fa0bbc1770df1 0x1be63c68725052e 0x1be429681770f3d) (w 0x5de298852912ce 0x5dc38b89e70a7d 0x5de29489670a62 0x14b43cf84e113d5)) (q (w 0x1e7c4b781770a52 0x1e7c2b8852d0a52 0x1e2c0bbc5290a5a 0x259a29fc5290df6) (w 0x15e429fc53f0a52 0x1be44b7801c8df3 0x14fc2de81770a7e 0x1be61e4850c8a7f))) (q (q (w 0x146c51089b10849 0x10123c5c56b0ada 0x1e9a4b3c8bf0a36 0x7042ea831b0566) (w 0x1e2433484890af6 0x19a617183e107ca 0x6415781070d15 0x1e4c26281d70e26)) (q (w 0x1d841a989670f12 0x247c4ac82490cd2 0x18dc30a86430c52 0x1e6c27385350c62) (w 0x2562273c72b0efe 0xa644bc466987c2 0x1a2e514872a8533 0x149c34584e70f45))))))) (q (q (q (q (q (q (w 0x139c34587a289cf 0x1a2e1ff841c89cf 0x16323c4c1b9139d 0x79c27547938b06) (w 0x13ae083828c83cf 0x261a3cdc4f50a25 0x150c50647a78ae6 0x113622684b5089a)) (q (w 0x17a4094897106d5 0xdae31d86390b52 0xe0c07480ef0b1d 0x7340e7852481d3) (w 0x1dcc3068216923f 0x2566240844c8c1b 0x176a2b1c2cd0ac5 0x16042a189678906))) (q (q (w 0x84e147821292e3 0x12fa3b1c763136d 0x5dc2af855b059a 0x1dd2166c58108b2) (w 0x157e29484bf85a6 0x1604109801d059a 0x1dbc29384be859b 0x12fe2c08213003a)) (q (w 0x5dc16986f30f49 0x7425f852908b2 0x5de2c082cd0426 0xb3629482d30df5) (w 0x1d8c05e8a2d05c1 0x1e5c0dc86af04fa 0x5dc0c7868f0942 0x27a41698529059a)))) (q (q (q (w 0x3920bbc55f08b2 0x11642598769118e 0xa3c1098225042a 0x5dc2c0854b07be) (w 0x97c086838a81cb 0x8564cb89fa8427 0x167c3528225817a 0x198c3bd85ff08b2)) (q (w 0x84c38587690d06 0x84e18980e502ee 0x1da2166c34f0839 0xb860bb82d386ce) (w 0xffc18680e311f9 0x1a942ff822486cf 0x1c2c34186630ef6 0xb8422c859f06ce))) (q (q (w 0x3940bb83130426 0xeac37983968427 0xd9c22c82cf0372 0x4437286e1026a) (w 0x15044f742258b02 0x80a170c4590b02 0x75c02d8895045a 0x84c17082d2845b)) (q (w 0x25c40bb80e5044a 0x5de24389be81cb 0x107429284cd0659 0x896469865c8427) (w 0x268a166c4870599 0x1544c442d3890e 0x3940df82f685c3 0x107428f84da81cb))))) (q (q (q (q (w 0xefc007835c8627 0xb9c1e1850c86cf 0x12ec2c089110bda 0x1512173c1bf0b02) (w 0x1512173c2e7090e 0x1db2173c2e71242 0x16415988f91062 0x106c330870906fa)) (q (w 0x12dc24086f30eae 0xb9c1bec581037e 0x11642a2848713ee 0x4d2173c1bf0b02) (w 0x3c0098397064e 0xe2e1f9880d0836 0xe2c1be812107f1 0x289425b86f30902))) (q (q (w 0xb9e0df858105ce 0xb9a1bec48713ed 0x1012173c5811106 0x4c007832b100e) (w 0x234416983970012 0x16040df895905ce 0xd063aa834085cf 0x21d21efc003022d)) (q (w 0x43419344b388a6 0xaec3e744bf822a 0x1162448044899b 0x104c207842d08dd) (w 0x147e1508716885b 0x83e104820f04a9 0x27f20e9c2b903a5 0xcac20e42558a46)))) (q (q (q (w 0x164c2f5455f8652 0x2d4480897a8b3f 0x269c32385508ec7 0x125c24988608aa3) (w 0x1f3e294870a8f4b 0x21d62a083ff123d 0x15522f6c4890bd9 0xcbc2608413087a)) (q (w 0xf2c1e789e28983 0x11cc4c643cb831a 0x231e1df835c9107 0x112c22b83e9072d) (w 0x233a469c4b70976 0x120c1cb88cf88ae 0x234e2bd88d3091a 0xda633a852f06d1))) (q (q (w 0x240636782c912d1 0x1b3c14d89e10dc1 0x15ec24484ba923f 0x25c627a86ec9243) (w 0x1aec3a8819712e9 0x39c089863d052e 0x4414684eb0bae 0x72c0068007039a)) (q (w 0x1d4429486e489d7 0xa5c0068011000e 0x472275c4eb0c6a 0xb8c275411d852a) (w 0x3400380110c42 0x175e29f86e089d7 0x13aa31ac2bb0e39 0x14ac27549758a62)))))) (q (q (q (q (q (w 0x190c4b8855492f7 0xacc22284a70c0e 0x24044be89690dfe 0x1bec1f086cf053a) (w 0x167c1b9496992f6 0x200c19780b50cba 0x1c00885ef0816 0x103a2cfc3ff001a)) (q (w 0x118c233833f01c6 0x181c32188a50dfe 0xffc2cf843d094e 0xf841b1811f0dc2) (w 0x25a413189750c1e 0x3400380110bde 0x25a40ad867492d3 0xe5a4b4c97b0df6))) (q (q (w 0x10742a3846506b2 0x7341ff82130b3e 0xa7433e85790a72 0x44003800d12f2) (w 0x1ec405a899a8427 0x140c283851b0492 0x12cc2b689cb0636 0x1b9423d86b305d2)) (q (w 0x195434b81b50426 0x1c7445982b30576 0xa74270867d03ae 0xd8c2bc89790a72) (w 0x18f427a847307c2 0x25a437f85ef02b6 0x84e0068011000e 0x1d421b5c05b06d5)))) (q (q (q (w 0x1c00882130a56 0x1b92109c4eb001a 0xd8c10988750bae 0x21d430742138dc2) (w 0x3400880070a52 0x3400880070ea2 0x1b3c14d890089d7 0x13ae27586e08b3f)) (q (w 0x1554222896d04f1 0x73429a86310c86 0x1d4405a85d78392 0x13d40068011000e) (w 0x9e232ac4eb0dfe 0x73436786550566 0x154232ac0b50392 0x190c40782650982))) (q (q (w 0x19542fb85350c62 0x1d4427586ff09ea 0x2d40068011000e 0x265c35c44c18dda) (w 0x73433a891f0aa3 0xacc2eb46558392 0x175e0e481cd04f2 0x1884359c28f11ad)) (q (w 0x7342eb87630d73 0x14d431d85a90396 0x4400380190bee 0x19542a886cf001a) (w 0x1bfc26086ed09ea 0x44003875109d6 0x50429a44c1801a 0x13ae40881da8283))))) (q (q (q (q (w 0x1bc22a8c52f0c5d 0x1b742bc852f1412 0x235a109c4c10426 0x441098621052e) (w 0x72c0068007039a 0x27cc37442138982 0x13742a844c18426 0x1c14b86210982)) (q (w 0x1ba40a18011001a 0x2e42e344c18426 0x74c0f482b5017e 0x8b444a82670cba) (w 0x1bd436b85c10b26 0x104a0e9c05b03ae 0x171e34b855188b6 0x99c32e82bb016a))) (q (q (w 0x2f42e3426783ae 0x284430745c7816a 0x1ba4093869501ce 0x1c2fb805b0426) (w 0x169c2e3800d0022 0x1a7c19782670ba2 0x1bfc27a81d30c3a 0x84c374858313da)) (q (w 0x18f414b86210bee 0x25e414e867d0542 0x1c2f784c10be6 0x122a0e9c00d0022) (w 0x107408b88c7035e 0x18cc29a4267883e 0x4429586b88917 0x72c0068007039a)))) (q (q (q (w 0x169e22584b68983 0x7240e6829b13c1 0x74c2608750839b 0x13060068011000e) (w 0xe5e22b844b072d 0x73c0e583bf1211 0x74c29487508397 0x73e0068011000e)) (q (w 0x45c2e3c2e30ad9 0x1bc16681af0a1a 0x834006801111a6 0x15ec24488a707fe) (w 0x99c1e485c6841b 0x99e2bd848906ba 0x1aec0dc826f0029 0xd641cb87e3096e))) (q (q (w 0x14d431d85a904ce 0x130433e811f041a 0x229c073868b07fe 0x73c30786e10912) (w 0x4400381d30ea2 0x84c374857b001a 0x12dc0e58396802b 0xda40df89210de2)) (q (w 0x1b842bd80150cea 0x183c10986e90912 0x340088007039e 0x460898322801b) (w 0x10741bc847311cd 0xcac1948420802b 0x126c08b41cb801a 0x74e27b854e839f)))))))))) (q (q (q (w 0x83612b872d0b55 0x84e18c8283063d 0xa5c2af81cf0841 0x47c195832912f2) (w 0xaa430941cf801a 0xe4c1c68579039e 0x18820e7c00d070e 0xca421081070a56)) (q (w 0x73c3a8800d0656 0x4a4024801484df 0x18e407385a90c0a 0xc9c29a81cb0c76) (w 0x19cc4d9832b0652 0x11cc24d86bb032e 0x73c3a8826f0c7a 0xe341c984891086))) (q (w 0xca420e800d070e 0x21c200ac00d0656 0xe1c1c680150a52 0x22920e5c00d0726) (w 0x8920e7c1d70ba6 0x9be27a822583ae 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949194611137382822494212),(4,119860593524869),(6,163),(7,119860593524871),(8,968374537145335967),(9,119860593524883),(10,118207298977924),(11,6862968002277859770501),(12,99512312578073),(13,1603340847749963781),(14,1139537711398584407),(15,8117526773515532419205),(18,53198824209243672341971077),(20,990909029164556421),(21,7342691439533838475398),(30,126455515504783),(31,67102725648525156399890567),(34,139103322169534),(38,3468379739159299039239),(39,1477228511432835079),(47,8523301086194899755143),(50,16980476092),(52,7416419867933875028113),(54,89471357796394751366332422),(55,1040453574143418569),(62,66498484023084433015996549),(63,229256563826724),(67,932341340871843994),(68,113260906021007),(77,103366375415956),(83,492749102924242514252317917318),(84,229256563826741),(86,29319845655344686706098184),(87,195721459179573),(88,1491011),(91,544953148775759880),(93,5984004101564573910334227410468870),(96,139100503318676),(98,7932928713543084351635),(100,9298127387684947132540),(104,120958427046041),(114,16980385975),(116,2150158270771006118226982751887364),(117,19949194611138482535448580),(118,544975689233932308),(123,6641539488606366998553),(132,9150409306713055330424),(140,963857191877664901),(141,963870386419859607),(142,118209782243481),(144,1153060607123661005),(154,1139534415213011140),(159,1153045214564941981),(160,544953148775776276),(161,16711950520),(165,9224371956933029240979),(166,1040449724912705683),(168,1153045214430224541),(173,2039961),(174,9150553421901131186296),(187,9445746396616157946057),(190,117112082825237),(211,10330505459994743455761),(212,8120770627),(222,6789217068524472811668),(225,959377233898021011),(226,139104932700348),(227,139103322153170),(229,80273342496889),(230,117110136397977),(231,563005484932964372),(233,208915598639181),(237,1387164214124249093),(238,9150553435095270719608),(240,11544076420),(241,12080947332),(243,262463237744594294381683556356),(245,2150158273491089243907087965470759),(247,1261061223655571473),(249,12819161239),(250,126456052433063),(251,126455515504774),(252,162730137034769),(254,100616455266454),(258,1333121018596032520),(261,1035932380182257838),(262,9187302806956646088852),(263,12550807696),(264,517249969057446105599272303691146228449284),(265,9445579744736166846624),(266,3726481013462467248145),(267,102266259734690),(268,959367336615452819),(269,11879620740),(271,1139511871667413145),(272,1157533418277511301),(274,59380406329364),(275,77380587633858430155210914),(276,1941645),(278,10920927395334150545433),(288,8818399452329718177942),(298,117111747141780),(304,106397573627091220791820296),(307,4665511346845073956258185636626566),(311,68726255165460),(313,968374535937269908),(319,195721459179588),(329,64986552030352146263359623),(332,16711606425),(335,140754199945369),(342,16711950489),(343,12282405014),(347,1135029716073283614),(352,3579091728798947942420),(353,9335065928325274370248),(358,1013428127752904905),(360,262474118076966323544475885574),(361,9445746393866841956512),(362,83571205636120),(363,140754468700333),(364,828762948696899734),(368,1261024939771871249),(371,139103322169497),(373,77380587521268439269482644),(374,8191196629828961018006),(379,139100503146649),(382,16711671985),(384,1153025970829262897),(385,1585320401457348681),(387,101167352012950),(390,1139534415213011077),(393,8781690632659889864870),(394,57430876234641815261855886),(400,12986944727638752878617),(402,1139547610426384585),(403,887298196832829572),(404,896305396087570564),(405,950348591616016516),(406,1884387),(410,1459208065542299652),(411,1459221259950268420),(415,112163609419908),(416,4503227310308306751589344032645252),(421,262474119257666047147497807878),(422,12027736550504854511622),(427,16711999689),(430,1035941177416278150),(431,1035945575462789254),(432,1035945575865442438),(434,3984951627468992200772),(435,8486484173537817460935),(437,933473892937211090795355176985),(441,1477224663142137881),(445,76169742915970285777748092),(446,9445746393866841620625),(449,15053020595190753755202),(451,923326993851793540),(453,76472860107361394892587153),(454,932334193106534532),(456,100617260572822),(457,986377388634980484),(458,1135006621967024182),(461,6003845802398177097205290543136772),(462,1585320401457225760),(469,1153060606586691772),(470,66498779292603295183642772),(472,1130524467044843668),(474,202317387915335),(475,202317387915312),(478,123159329702032),(483,9445858992104333172870),(485,67103316020913201512439958),(495,6715326495144419672197),(501,8523328117690885988497),(506,9445872513898667221196),(509,117111411613843),(510,109961364504585),(514,123709488251078),(525,119860996194508),(531,66498779238544706290983045),(534,76170591736445543856177300),(538,1004404982089474194),(539,122060220809351),(547,262472305979671133941301526556),(550,1153060607929073883),(560,139103322218524),(575,309517654397566396360810561565),(581,3448953),(584,208919893876837),(598,7932955736791659626649),(601,120410818732189),(604,1013430876397371551),(607,7932987261437885997188),(611,454900949316829204),(612,1603350193599184932),(614,1387177408263856153),(617,1153058958997176526),(618,1044962122310926447),(619,33551602663459632861003820),(620,1139528917520589001),(626,1585388571379441696),(627,7181353014),(629,1878056573507633157),(630,824246703007907988),(631,217710416314417),(632,1387177408666705956),(636,990910129817288852),(637,104465887043734),(639,16913375404),(640,100617461948569),(642,67103463518288104782012566),(646,131407076245678),(647,67103020796430335752716433),(655,833264897378680884),(667,1010265462141159845005571407904),(670,16712007833),(671,139102516740183),(674,1139534415615656142),(680,1013427027301343380),(684,37782916796576829731733536),(686,8523395679382683246727),(688,8523395679379461947524),(689,1153060608667254957),(706,1769950938648330244),(707,1787965337157812228),(708,9150233644879191466009),(709,13578452015094321250382),(710,17181909175),(711,1842008532686258180),(712,1333121018596032550),(713,3547445),(714,28412966809682178847457300),(715,1477224663142154265),(716,3514641),(717,3547409),(718,990909030104211613),(719,139099160911924),(721,77380587498732847067537556),(723,9445746397715938058400),(724,3547417),(726,17614238560735380151456110419145769004),(727,1013428126007705759),(729,732892543554561939917777207302),(730,10330316308810393894920),(731,846776246755074196),(733,9445746396615486472337),(734,16980582553),(736,3547433),(737,14499618272979467206722),(738,1783483730447679532),(740,15089828501747556081668),(741,2531609),(742,563003283292323869),(745,209460522156052),(746,16980361399),(748,3252549),(749,140754267390135),(750,1333105625097601049),(751,307041169708493860410606764060),(754,1661872247864344584),(755,24181209923189713613799432),(756,3514697),(758,139104194666711),(759,80273342496868),(760,14610298737421724516418),(762,262470492037476332793191841836),(764,29319919505397767626555414),(765,9224444015624163000482),(767,117653515968549),(768,130856783405215),(769,1134987379439861884),(770,3514721),(774,69822329095796854680207510),(775,963850593599782998),(777,981897982155882520),(778,3416421),(779,3449189),(780,3481957),(784,819735405523927094),(785,1711436585125765173),(788,3481969),(789,828750302635278469),(794,68726255165469),(799,1008886589873487968),(801,3416445),(802,517249969098023311461261407400700556984364),(805,119860593524836),(807,123709958095008),(813,1013429776953188487),(814,169331569106964),(815,1589788262325731348),(820,202317320953929),(825,544988887534608416),(829,544975691784421384),(830,810728206269186100),(837,122060220833990),(838,8301881609415919083668),(857,100617462104230),(867,12819202210),(870,37782658542159797328052256),(872,7859209291242790887558),(873,77380587633858431631900872),(874,229254952878133),(876,828761849185075337),(877,66498779337645340180627590),(879,1013411081496985736),(881,14362787961),(883,1126026915335233695),(885,16644751542),(887,4612172462718655627300),(889,1153045214430617760),(891,1117012568181407864),(892,131407076188334),(894,202315508604967),(898,14698602694),(906,105014904504479),(909,12986944728737324982289),(910,68726255222837),(918,103915996954786),(922,860289795288826018),(924,1153060609606779084),(925,1013427028241260745),(926,1153060607593455764),(928,1153060607929000084),(929,75566350228091811432489110),(930,990910129816895557),(931,16779059359),(932,77380587633867777950523602),(933,103915527094429),(934,1153060607593455826),(937,195721459179556),(938,122060220211335),(953,105015642783906),(960,139100905914530),(964,1121520017173348509),(965,9445732883066818846870),(969,16711950519),(970,77378263046846124922241169),(973,1657393389731881008),(974,9445579743635178782865),(978,1004420928095289396),(979,1139537164663242958),(980,102266460979345),(982,1153060608667197597),(983,76170185763930494244798588),(985,123709823778976),(986,3579060201952221798408),(987,1261048029985841174),(988,12618009843414641926166),(989,118211594543302),(990,3383639),(991,828761849185075332),(992,194072191737948),(993,981897982156275909),(994,140753462083795),(995,544759509646406076895413289100),(996,163284725137456),(997,140754468831452),(998,959382182841196677),(999,117659824758836),(1000,9335047913926496256052),(1001,141303955292256),(1002,68009124838320896237371540),(1003,16980345020),(1004,990909030104211609),(1005,15975119076206586167301),(1006,557137400726875964603970633879),(1007,139103322153148),(1008,16980345013),(1009,15101296799),(1010,139104932913353),(1011,118211795673247),(1012,810730402070560798),(1013,17247993976),(1014,828762947891486870),(1015,968375087236792479),(1016,1040455223679312073),(1017,990909030104408265),(1018,1391626030229389320),(1019,130305551278227),(1020,99516339658888),(1021,990909029768831124),(1022,12986944727639021322271),(1023,959370087072440467),(1024,7933005284632488460420),(1025,120960709206164),(1026,855785096552300691),(1027,65894390187793823386845316),(1028,86321931657268),(1029,1139527817807241364),(1030,1013429776952729733),(1031,229255422976036),(1032,3416373),(1033,154485410668564),(1034,968389382095683719),(1035,959379434061930643),(1036,963858841211764822),(1037,9150292209824074612856),(1038,139104060448981),(1039,139103724863650),(1040,7416419867934143488133),(1041,139103724609698),(1042,2040040),(1043,563003283292266521),(1044,9298059812248247607377),(1045,4462669911486872354917104068214924),(1046,1017935026519163058),(1047,959379434061930644),(1048,454896551270416392),(1049,76170591758968490734878868),(1050,208915598712892),(1051,83566440783896),(1052,3449161),(1053,2892105),(1054,29319845686892427106058248),(1055,29319919473868721944264712),(1056,140754468847838),(1057,1008926177124515936),(1058,3023145),(1059,77379443638467942919012514),(1060,194072191664188),(1061,4612122918174146920480),(1062,57430913245237297223557265),(1063,1585320401457192992),(1064,1585320401322975264),(1065,138000387637410),(1066,3121433),(1067,950360688592978068),(1068,54710313543179030342582296),(1069,1153047960726446240),(1070,1585320401456848913),(1071,1261061223655587857),(1072,981897982156111924),(1073,1477234008990990344),(1074,1477234008990990361),(1075,66497856896837421320347788),(1076,29319845686892426971840520),(1077,968389381894627481),(1078,486444288314753060),(1079,4058770138308480204832),(1080,981902380337037398),(1081,75566055071195379098968221),(1083,76473081297118850762317849),(1084,828761849185280148),(1085,24181209932196912868540424),(1086,1121500773102297238),(1087,67102393472023290916814995),(1088,2433305),(1089,118211593625671),(1090,1261089811427696662),(1091,1153060609606721693),(1092,1121513967375269942),(1093,26296830048980065124032532),(1094,8523251546600273862791),(1095,968389382095954055),(1096,1126030763625996447),(1097,10330415389651463372805),(1098,1333121018595950600),(1099,66498779238544706425299091),(1100,10920927395334150471705),(1101,114912388489348),(1102,118211795779732),(1103,554659404659050867546205044872),(1104,66499000599473590939918484),(1105,1139527813913870360),(1106,208915598712924),(1107,122060220833942),(1108,1139528917520195737),(1109,208915598319661),(1110,1333105625097617433),(1111,1135026966690889852),(1112,105016045510818),(1113,486442088486084625),(1114,1153022671958835344),(1115,1013428127752904902),(1116,100065759666200),(1117,999917329072046230),(1118,66497856775238581576958099),(1119,137454054727863),(1120,64381941429492603098791988),(1121,76472712510885858941009944),(1122,105013561712664),(1124,1139547610426277960),(1125,6789217068524942598277),(1126,6789226075719297343511),(1127,9445746392767196111008),(1128,9445872500153832251552),(1130,8523251547150365376687),(1131,101167352135846),(1132,846777897163235461),(1133,959382182505652377),(1134,968391031027835033),(1135,8154384229017440518280),(1136,123709488152726),(1137,1477224663142137873),(1138,117110270763165),(1140,4058720597062371901472),(1141,828762948898250902),(1142,123709488251030),(1143,137451705065567),(1144,954848886466486293),(1145,66497856797758229383905413),(1146,83572547788824),(1147,968389931113570457),(1148,14228258865),(1149,6494006103054195196039),(1150,1139534415078768788),(1151,999917329071923353),(1153,103912238260277),(1154,959382179284066437),(1155,846777897163571333),(1157,1351821),(1158,1477234008990973960),(1159,15906611365),(1160,140754468716734),(1161,122060220317767),(1162,1013431426018943123),(1163,959382182773817476),(1164,15053020599039849799746),(1165,137455665397919),(1166,9445746397716005126301),(1169,3023129),(1170,1116994974048518160),(1171,1117016417612955768),(1172,819743646491574288),(1173,118209782390943),(1174,2433145),(1175,12818235422),(1176,66498963818600725992767636),(1177,846777897297772704),(1178,990909029500002437),(1179,16980304031),(1180,67102393472023290447011975),(1181,122609976639518),(1182,1261055726567235591),(1183,8265145769249046364316),(1184,118211594543305),(1185,9445872497405590012092),(1186,1139547610023633044),(1187,138550679928953),(1188,990909030104211589),(1189,1004420927825969182),(1190,6641476425017444212745),(1191,231458271494245),(1192,7674750867053080666247),(1193,1585320401323008032),(1194,1337586683192983560),(1195,138553901154425),(1196,1153060607929049303),(1197,9335169481973605072968),(1198,1771058585455820980232),(1199,120960574963733),(1200,1657393389127729200),(1201,15436529751),(1202,1008921229187940551),(1203,1153058958661607607),(1205,1130504673687797908),(1207,17181909173),(1209,1265564827913945120),(1211,9335061429123894853728),(1212,2039992),(1215,828750302635253896),(1216,968391031363379333),(1217,959382182505652371),(1218,138003609215111),(1221,66498484090639526938181777),(1223,130305551278212),(1224,140752589545647),(1225,7674638256168252850309),(1226,12986944721041146249247),(1227,229254952820756),(1228,1076488417469587590),(1230,981886983952621719),(1231,2891897),(1232,12986944728737324933137),(1234,139104932864184),(1235,231454446231620),(1236,123709823778969),(1237,77380476876833894348415110),(1238,999917328870596761),(1239,29319919473868719394070550),(1241,981897982156275784),(1242,16980582584),(1244,131407277514926),(1245,1657384043010195473),(1246,828750302635262087),(1247,9445746397716005118153),(1248,959377234770362533),(1249,55616491367525793297211525),(1250,118211795796118),(1251,140754468593854),(1252,16980287645),(1253,137455665397950),(1254,1153060607593504972),(1255,1121520017173348512),(1256,120960574963845),(1257,7268863942938726662278),(1258,2039989),(1259,6641530511650326749316),(1260,127008023134415),(1261,990909029500035205),(1262,8818548029330207408160),(1263,1153052361591742654),(1264,7859141737249454194841),(1266,828749752879464596),(1267,136901613240372),(1270,9445872500154369114297),(1272,855786745887121574),(1273,16712007905),(1274,118211594543254),(1276,2924853),(1278,117112082899092),(1279,1013411081497002132),(1280,126455917781044),(1281,9187325324955051303060),(1282,122060220833927),(1283,139104932839614),(1284,140754200355017),(1285,1139531664084377652),(1287,16980492471),(1288,123709488275606),(1289,990910129817165977),(1290,968373436022988947),(1291,120960574455955),(1292,1040449725718405270),(1293,68010120926460533521105029),(1294,140751515803838),(1295,118211795869897),(1296,1130507972356915350),(1297,7674750867053080682629),(1299,122060489285767),(1300,2039991),(1301,1153045213558153376),(1303,3726481011263443992584),(1304,3726571094801333297172),(1305,15089828501747556081673),(1306,1261037034869563397),(1307,140754468593847),(1308,1139532762119061534),(1309,1139527814316539932),(1310,15089733919008555704326),(1311,136354877866039),(1312,64381978300462753186365464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe3400a853110e1 0x560068393070e 0x1bdc00a8a290c41 0xe1c1c683930396) (w 0x6fc3274015801a 0xa0e2b9844c8397 0x235a154c0f110bd 0x95c14782af0082)) (q (w 0x3ec081860e8633 0xc8e06c8274863f 0x176031805d0c1d 0x5421b4c0b90b09) (w 0x2400a41518aee 0xfbc32d8013071b 0xe5e08c87be8727 0x12c2101c9550405))) (q (q (w 0xf6e1ed84c18886 0x25a014c02d0051 0x13de0da80a1078a 0x85a19ac5d90669) (w 0x108a16cc2d904ba 0x22521e6c3c9079a 0x222afc05b12aa 0x1616232845309ee)) (q (w 0x16ae23284530011 0x22722e3c359116d 0x2ac0b545d1805a 0xaec13640ab814a) (w 0x10c40a9426d817a 0x175e201898282a7 0xa4a2f9c2b503cd 0x75c2634293852a)))) (q (q (q (w 0x17de2c089ec898f 0x1542317c4530819 0xe3c237455181a6 0xd3c0044633870a) (w 0xe8c430463d900e 0x195621583c10c9f 0x218228fc51f12f1 0x22a32dc3f307da)) (q (w 0x3f433e4695848a 0xd8446f4697820a 0x147e299851e86c3 0x25043dd835909c1) (w 0xb5c0e2845110c2 0x14e436786c705ea 0xffc38c85710a76 0x136423186d285af))) (q (q (w 0x281c4e3849310c2 0x15c42a083ff05ae 0x14c44f342d78e32 0xb5c3858719136a) (w 0x5e60bc84ba85af 0x21ea16bc2d70e11 0x229c20e80e70686 0xc07142f587fe)) (q (w 0x27444c787ac81c7 0x15fc1ff84670816 0x273c1df864e8ae3 0x107429d82ff0976) (w 0x15b42b387c50a8e 0x1c2a327c5830912 0x112c384469f8a62 0x26144cc84048d73))))) (q (q (q (q (w 0x12ea202c4890a36 0xe8c1fc46bb85fe 0x273c25d87050cb6 0x138417f8507099e) (w 0x27cc0a184050ad6 0xfe632784890b06 0x1016504852f0e21 0x1e4c380858307f2)) (q (w 0x12a441d88e287f3 0x193e42484a6899f 0x25ca32dc9790e2d 0x1b4e0d0885f07ce) (w 0x1c5c32d869f13cd 0x1b7650e84ba8daf 0x1b4a28fc51f0e2d 0x1ad432b86d381e2))) (q (q (w 0x1524239849b0f52 0x15e436785690ada 0x19dc36b83f90e1a 0x1c5c32d89e70a3e) (w 0x14e44dc841c8de3 0x1c1a37ac56b0a36 0x1b4c35a47519412 0x1b4e37a84730936)) (q (w 0x18b42d487b70ea1 0x1bd43cd870e8deb 0x1ad4286819701e2 0x15242b5849b092e) (w 0x8ec36986570f52 0x196c4f386f10a06 0xfe438685790d9e 0x19dc38b82d70dae)))) (q (q (q (w 0x1c5c17e82490a3e 0x11cc17a87088477 0x101217ac05b135e 0x3c417a87070af2) (w 0x1c3428f8677032e 0xbd638b86d707f2 0xbd41f084050e0d 0x1b5c1fc870d0af2)) (q (w 0x279c4bc42f58e2e 0x1c2217ac71705ea 0x62c0b081671006 0x15b418d874b048a) (w 0x1ad4174849b034a 0x1b5c2bc86cf05ea 0x22920b0c23b0e2e 0x1c3c073812510aa))) (q (q (w 0xb5c2558473114e 0x39c07887e88477 0x8ee32f823a848b 0x151c513836f1355) (w 0x227441987a50e0a 0xffc16b854b13fa 0x2d411d42f58a72 0x15e4384824505ea)) (q (w 0x279c16b8445082a 0x196c1508677033a 0xfe438681610d32 0x1c5c4f3869f0e2e) (w 0x21820b0c71712f2 0x93428b423b8292 0xbd62198524848b 0x1a5217ec1130849)))))) (q (q (q (q (q (w 0x267c258436f879e 0x19542ba884087f3 0x6741fc44058786 0x10143e8870887f3) (w 0xfa43f88860880b 0x195403787ce8867 0x1a2c235450d8e12 0x19541fb8965071e)) (q (w 0x101628684050746 0x11ae2e386b910c1 0x11ac286c3ff0e11 0x10163e783a3080a) (w 0x2182235c7c10e1d 0x1014500451f9282 0x14963e287ba880b 0x5821e1c3c3077e))) (q (q (w 0x13d41b24405880a 0x1956085867c86cb 0x152c16b8a0b0e2d 0x148c14084248cb7) (w 0x197e03083788503 0x1e9a0e3c3ff038d 0x14343e746958912 0x14362a582d70e2e)) (q (w 0x1f3a34fc4d90e11 0xb5c38b850d0a3e 0xfd4384450d8a96 0x1f3c34f850d0a86) (w 0x15d42a582d70e2e 0x12ec20284b687eb 0x44417489388a1b 0x68435a86570936)))) (q (q (q (w 0x108228fc18f032e 0xffc40a469f86b6 0xde4202840a8d73 0xd421b87a50672) (w 0xffc38383550d72 0x1b5e06b89048da7 0x2272378c57b0a19 0x4b634b812d0046)) (q (w 0xe4234bc52b0e01 0xe421046f584be 0x11cc41f475187fe 0x1d8e210841f0686) (w 0x22744fe8371067d 0x108401c867d018e 0x4b609683ff0dae 0x17d219fc4890de1))) (q (q (w 0x14ac0b0447788ee 0x213a378c1070e02 0x195c05386990326 0xd4c1ad87070e36) (w 0x4b436785270e22 0x1c3421084150fd2 0xffc20f847311da 0x14d431c86050de2)) (q (w 0x37446040a782c2 0x229c0528328825b 0x19521adc68b140a 0x114c43944218222) (w 0x2e00580e28cab 0xae205802b0875 0x6340c480850475 0x604202809c81c7))))) (q (q (q (q (w 0x1d4165816b02ea 0x38c16d87150f52 0x65c0ce86b50d32 0x219a0c0c6cf031e) (w 0x8ee12887a90e96 0x19f404b802309f1 0x5b43a581450106 0x8ec09686cf02ea)) (q (w 0x65c35a851f0d9e 0x19dc0c7833f0e1a 0x10840c04097814e 0x126c04b807700e2) (w 0x147c09681970d6a 0x19dc0c7833f0e1a 0x195c0ce8699014e 0x63c19f870d0342))) (q (q (w 0x1c6204bc0a70cee 0x1a6421e84450cb6 0x1c1c02b887a8303 0x195c1e983430cee) (w 0x8ee2a384d280af 0x15c1f7843310c2 0x39c25a83bf0382 0x12242bd868b0a1a)) (q (w 0x25c05383ff11da 0x1b4c096840c80af 0x45a219c3ff06c6 0x189a21dc2e905c6) (w 0x15bc28185110916 0xc1445e843a8917 0xf8427a848b05f6 0x176c34b42fb82c2)))) (q (q (q (w 0xbec387430582c2 0x272438c80a7060a 0x10cc38380570e1a 0x12440b942fb825a) (w 0x44c4d3899d0c8e 0x4b4387869709ea 0x1c640b0867d004e 0xcbc2a385491392)) (q (w 0x9e09682fb09f2 0x584013810d0d2d 0xbee1ac8a00804f 0x151c0a5430582c2) (w 0x9c212830510c2 0x6d44a6430587fe 0x1e4078817510f6 0xb8c36387010596))) (q (q (w 0x1ad41f084f50916 0x25c36784b30a8e 0x272438c80a70cee 0x1c1c02b870d02c2) (w 0x4b438783430866 0x1e417d886080f3 0x9c21283050cfa 0xffc21b816107fe)) (q (w 0xf843a28364804f 0x15c38683430e1e 0xef41d940798e0e 0x1f43e384ff036a) (w 0x43433e807b067a 0x4b41c489c905fa 0x109402b8433140a 0x1e40b0869707fe))))))) (q (q (q (q (q (q (w 0x10cc0138a05025a 0x1832013c9c90e32 0xafc165810d04be 0x6d403b81750f8e) (w 0x195c4cf89a080f3 0x1c4433b86cf00f2 0x126c3d284930a4e 0x29c02b870d08e6)) (q (w 0x2d4076407982c2 0x29c33b809700f2 0x4b4209407982c2 0x1f638386d30672) (w 0x1e9403e80790d2d 0x15c3868181004e 0x2102013c43d02c2 0x15042b582270486))) (q (q (w 0x27441ad880280af 0xf544ca407987fe 0xcec25f8a1880fb 0x60605f8368825b) (w 0x876152821d0e69 0x10744708407022d 0xb6c18a42278912 0x1352152c1a30f52)) (q (w 0x806100851303ca 0x1c2c34180bd0d49 0xb2e204882c857f 0x24ca16dc05b0cf5) (w 0x119400542fb852a 0xc1629182550816 0x103c20584530015 0x33452043158802)))) (q (q (q (w 0xda60e0837c86cb 0x1b1a1bec4fd0ac5 0x10fc2d643b3801a 0xe761ce84ab095e) (w 0xef622584570ded 0x28da203c1470315 0x11642a244098aea 0x10ee22c89768867)) (q (w 0xc7a245c57b1321 0x120c141431f820e 0xd9606c83648507 0x259a00bc209002d) (w 0x125c1e142098a8e 0x124620086548787 0xe2a1e5c49d0795 0x40c149438b87da))) (q (q (w 0x135624b85248527 0x22a133c26706bd 0x26605080990472 0x247211cc77313e1) (w 0x21ac310435f8af6 0xa12194c3290656 0x18fa142c28f0ee6 0x16da27cc0fd020a)) (q (w 0x116c0a844fd81aa 0x13fe244843682a3 0x143622584571365 0xd7228fc0cb142d) (w 0x12d44c2841d07de 0x74a1aec51b070a 0x45414641d3873e 0xfbe24285a6851b))))) (q (q (q (q (w 0x22bc2b683c30d75 0x115c225863d1332 0x1a2c50285390a76 0x15dc37f877700f2) (w 0xb5a242c7850912 0x1f4c504452592de 0x151629787a10942 0x104c1d084011261)) (q (w 0x116c25e86f3081a 0x2d405e86b10372 0x158c44584848ac7 0x14943cc81d70eee) (w 0x15143b384a10fa6 0x1632242c2ad0d22 0x128424287310fa6 0xdee033837a890b))) (q (q (w 0x1843b38829099d 0x1f64301832f087a 0x148c12d86d711b6 0x19b4365847b037a) (w 0x4e40c781bb0356 0x27fc3c78777026e 0x1eac3f5829e837b 0x148c46544cf8a52)) (q (w 0x3f430145258dae 0x112c3ec4545820a 0xa6c3df45638802 0x115c12a8413067a) (w 0x1f5436e458d81b2 0x1bfc24681bf0af6 0x158c2c688af01b2 0x1e122b1c29b0f1e)))) (q (q (q (w 0x4f42928545099e 0x149614d80d9026e 0x36409c81c306f5 0x10ac3aa437b8536) (w 0xffc011883300d6 0x6f43c28a1311ba 0x158c25081bb0366 0xa6c06c81390a4a)) (q (w 0xbe42b5406b86f6 0x20cc4e9842f0856 0xffc08285450442 0x133c3c28a1311ba) (w 0x158c25080d90ff2 0x1494035812f0262 0x4be12b828880d7 0x1bba035c06b0eed))) (q (q (w 0x9d413b82b303a2 0x28cc095413189ea 0x24642604125824a 0x11e423a8383037b) (w 0x29c38542758a6e 0x1ea44c942898e12 0x38c0428421080e 0x195c24d82e910c2)) (q (w 0x1ad4202846508a6 0x63c0cb80970342 0x25e05386770d9e 0x11cc24d80f70955) (w 0x67404b869881c7 0x9c42880a70cee 0x1c1c0378a00812f 0x19dc01380e3012e)))))) (q (q (q (q (q (w 0x9c2358161014e 0x9c1f083f8812f 0x1a64053867702c2 0x1c641fa87071392) (w 0x6642584027812e 0x23bc28a409787ce 0x18a431c8605094e 0x6ec03440a78c6e)) (q (w 0x1c34013870880d3 0xb5c38b87cf01ca 0x14ac38b40e38e32 0x38e071870105ae) (w 0x7ec09581590001 0x1224386400183b2 0x1c243e7806f004e 0x229207bc1610e22))) (q (q (w 0x146410088350002 0x2ec386806d0e8e 0x172407586b504ea 0x1c4c49e80f901e6) (w 0x14cc27187110e06 0x18e430286430b82 0x185400d86370c52 0x4a405184f50c62)) (q (w 0x16c29a863b0b52 0x58407b870701da 0x2844386400181c6 0x39c000870b004e) (w 0x16c31d85a90252 0x58407b87070a6a 0xcfc38640018e12 0x40c787cf004e)))) (q (q (q (w 0x60b086770e12 0x4144852902c1 0x429381608003 0xcf420940018e1e) (w 0xfcc2bb84bc8037 0xf541a2883e804f 0x2ee02d883c8147 0x15ba071c57b0411)) (q (w 0x26b2075c42509a2 0xe3c11d40f791ee 0x5ac0a3884c81f3 0xa0c515841a82b3) (w 0xa0c438416191a2 0x207425e86f3074a 0x1cb400041d988b2 0x806241844c83f7))) (q (q (w 0x180a11dc2c90001 0x1cb43ff89070632 0x1cc412b828f0dfe 0x1cc412b86b284eb) (w 0x960d680248513 0x1a4402d81c30ecd 0x24b40ff41ad80d6 0x6b430142d783ca)) (q (w 0x9433641ad851e 0xb5c0248055035a 0x7b4035869103a2 0x1eba012c235047e) (w 0x9413b4055819a 0xa3c12b81ed00aa 0x95c14787be804b 0x941ca811900aa))))) (q (q (q (q (w 0x1ac13a828903da 0xe5a012c4150e62 0x1ac20a8257051e 0x5ec18e41ad80aa) (w 0x6b437f87eb108e 0xb7c47581ed046a 0x5ee12b828f040e 0x5ec106831900a9)) (q (w 0x9446b87ab0dfe 0x963988257051e 0x32402a85d104ed 0xabc3c28257022a) (w 0x14ac398828f004a 0x1562a3856a804b 0x3260cb847b135d 0x17bc20082a70165))) (q (q (w 0x20c040864b042e 0x5ee3768185010a 0x192c24882ab042d 0x1bb404281830106) (w 0x192a0c1c07700ea 0x83625981ad893a 0x5ec0c182358316 0x68c03a807102d2)) (q (w 0x1bb438a807702c6 0x24c1e8416380ea 0x594043864a8127 0x2541e8408788a6) (w 0x10c020850b048e 0x225c2f7800f02fe 0x58c0d18083010e 0x10e0a4807700e2)))) (q (q (q (w 0x27a049c0390125 0x8dc0498047077e 0x10c0c6823d0486 0x5bc2f78149001e) (w 0x1dc0d18087112e 0x10e041816300e2 0x10a043c4531141 0x62a021c077041a)) (q (w 0x85c0a38715093a 0x21403a86ed0086 0x68c0b180870c96 0x68c11a404380ee) (w 0x17bc040815f00ee 0x1c5403880430196 0x10e3b680750dda 0x1db2043c0cb0ed9))) (q (q (w 0x12cc3b6409388ca 0x5b404980958c96 0x10c0d18085010e 0xf04325409f828a) (w 0x874215809d0746 0x21c376816b02da 0x10c0d1809f030e 0xb943a5409d828a)) (q (w 0x68c376809d0156 0x10ac0d6409d8086 0x62c0428094813f 0x5b404981a3013e) (w 0x51402181a3014a 0x24c3254095813a 0x61404281890856 0x5b2049c1a3028a)))))))) (q (q (q (q (q (q (q (w 0x68c04a8093010e 0x10e04e81450086 0x1ea41298715080d 0x24e1ff82c2810f) (w 0x23f418680c70029 0x41434f409587fe 0x95c14889e0813b 0x29624980f8813f)) (q (w 0x2ae06e80cb0029 0x246a063c5d30a9d 0x14c43b441458936 0x20020a4c721028f) (w 0x52e2a384930296 0x57e0dc845b096d 0x5341a9865f0029 0x59622581ca82c7))) (q (q (w 0x22720b4c4570ff5 0x243c13d416d93a6 0x5be16480650fc2 0xdfa0bdc28f0001) (w 0x43400a417f89be 0x1a2c2384183822a 0xe3c1a7848702ee 0x23c40004177870a)) (q (w 0x14a4293877c830b 0xdc01a828a830f 0x6b647280008313 0xac420887f71055) (w 0x5ce0b9851b0872 0x7da012c0250eed 0x77c27e41cb829a 0x7de22286a283bf)))) (q (q (q (w 0x1df20e5c1cb0651 0x14a43bc420d8a52 0x87614c8680842f 0x256211ac4950a09) (w 0x12143c742378afa 0x1562418054847b 0x8fe21388970029 0x2fc27585e31219)) (q (w 0x1a6a121c0530666 0x91e05a80bd1016 0x544e884011019 0x160c22d851f097a) (w 0xbc01988650e4a 0x1964494869b0b66 0x22540fc826d09e2 0x186c2e085930bd2))) (q (q (w 0x40eb84c50c3a 0xa7402d84f50e56 0x1f240fc402f8e4e 0x75c407426d849e) (w 0xbe265802e84eb 0xbe01783570e3d 0x9ee01787e50e61 0x24c09a82710755)) (q (w 0x64392857d128a 0x67451740938e46 0x91c2b887250d36 0xffc04980010bee) (w 0x1c7c29f805b0e46 0xbc398872704f6 0x141c1ac84d4805f 0xbc15086788127))))) (q (q (q (q (w 0x1a7a017c9790e42 0xbbc46a41118222 0x26bc441887a826b 0xf8402d876301ce) (w 0x6600c8000848f 0x5ca064c0f30191 0x221c3d685a30452 0xafc2bf82cf08ce)) (q (w 0x5ce05a87690f0a 0x26f407d80630029 0x19ba09bc137027a 0x11ec2228671034a) (w 0x8a60c784af0962 0x20d2017ca29005d 0x16ac4e842718c86 0x48e409812284f7))) (q (q (w 0x75c32e89f90991 0x88611080008513 0x245a147c3ff0815 0x16ac00d429184f6) (w 0x10fc327401b8012 0xa8645586448533 0x1a12153c1050029 0x5c2155c9f30a7a)) (q (w 0xe9c10782b1886a 0x1bcc25e8613004e 0x116c28f815102be 0xacc15d831b0cde) (w 0xb7415840278b06 0x120c3098027074e 0x5440af86f3097a 0xaec337845b0a3e)))) (q (q (q (w 0xa74000871d0566 0x20c2013c5830a76 0xff447a866f0576 0x401381c10372) (w 0x1a04343853b053a 0x9e26e8583055a 0xaac013815b0d09 0x1a042fb89a4804f)) (q (w 0x8f42de8685064a 0x141c4ef4027804e 0x83e38e878682a3 0x2153c2a70ac1) (w 0xae42f9416d82da 0x1582155c27d0162 0x1e5207ec2a701fa 0xc02153c79d1162))) (q (q (w 0x8a428b8579118a 0xacc13a86070c4a 0x7434884f50e3a 0xf844bc829d0002) (w 0x56c343815b004e 0x5c41d786128453 0x1d421a84930456 0xba41ad80cb03c6)) (q (w 0xa4413d86c705ba 0x19d42bc89d90636 0x8a434183ff06c6 0x92447a815b036a) (w 0x9d433786250a2e 0x438e82b30576 0xf8427a868113aa 0x1a2a013c15b004e)))))) (q (q (q (q (q (w 0x230a03ac3590932 0x208c40f81c513b2 0x8a4341867507fe 0x9c340815b0d22) (w 0x20ac0ba402782b6 0x56c0138686838b 0x9c504867e804f 0x18ba013c57902b6)) (q (w 0xd441f541e38802 0x10e02180148453 0x62a115ca030001 0x215a13ac08305e6) (w 0xa64a480e10052 0x113c148c00f0719 0xa4214ec45f122a 0x6dc2dd40138026))) (q (q (w 0xa464ea8000836f 0x75612681d50bb9 0x7560ea88450489 0x91622a84690025) (w 0x14c44985cb03b5 0x7a42af41db817e 0x24dc3b440f581ea 0x47c148826310ee)) (q (w 0xbc07886bf004e 0x112425441e9804e 0xcc430883810772 0x21ec2f385a9069a) (w 0x17840f4805b0f6e 0x3d42c3858f0bfa 0x132c0ed8a310172 0x152c017827d0162)))) (q (q (q (w 0x47c148826310ee 0x5561f08155004e 0x1afa0f4c7f50cb9 0x1da40aa8197126e) (w 0x47c148826310ee 0x263a0aac8c9004e 0x1cf43d6894301ba 0x119c2bf82cf1412)) (q (w 0x24dc349415582aa 0x21dc0cb819d0d4a 0x9c08f829104c6 0x11442318012849b) (w 0xafe049881f0563 0xb5e2bf82c9801a 0xb5c3ac81731461 0x21dc2a5857f1412))) (q (q (w 0x9c08f829104c6 0x1d5a0b9c155049a 0x6142bf8a091462 0x1a8c0ce829104c6) (w 0x556013815502e6 0xda41c584330979 0x118417541738382 0x197405a80bd030a)) (q (w 0x20c42dc82b31022 0x5cc33088f903f2 0x15f43ab805b03ae 0x1da43b58237064a) (w 0x47c148826310ee 0x1de20b9c155004e 0x15fc50485f70592 0xa441318877136a))))) (q (q (q (q (w 0x5540b98027023e 0x15fc164877a82ab 0x47c148826310ee 0x91c3ae4173804e) (w 0x5540b9876c830b 0x2fc02881e882ab 0x9c413829080a3 0x7e60aa877702e7)) (q (w 0x173c30c80af0ed9 0x5540fc823d099a 0x1f0a0fcc291004e 0x1e43ee844b08ae) (w 0x341ab868b114e 0x8de24483ff0b8e 0x91e2ff87530ef5 0x173c30c81f9046e))) (q (q (w 0x7e60138291099a 0x13342e78619015d 0x55411e80270522 0x55411e81f90f0e) (w 0x2f4518879883f3 0x5cc3b3819d0522 0x7e4013815506ae 0x27d403a811682e7)) (q (w 0x9f4002800304f6 0xffc013811f005e 0x1b2c0cb8a3080eb 0x2d406586030222) (w 0x1d9c1488799122e 0xffc013815506ae 0x554358877700ea 0x7a602d81e883f3)))) (q (q (q (w 0xd5c48b80b50449 0x7e427a83ff0522 0x14441dc84d6844b 0x18941168865094e) (w 0xad42dc85e30c0e 0x75c38e81d5101e 0x10f435086ad07c2 0x13d411289d100ea)) (q (w 0xd5c01382910996 0x10a112c1f907fe 0x1d436286670222 0x61435481970342) (w 0xffc1ab8027044a 0x157c05c82aa8087 0x1b54078819703d2 0xd5c3ab41118b42))) (q (q (w 0x896021876c830b 0x198435f81110551 0x63c0da81a503b6 0x4443db41db8ee2) (w 0x146078819700a2 0x22cc18d87a90cc1 0x152428484f50e96 0x24ec0a282e90ada)) (q (w 0x1a8c0ed80510d7e 0x8940eb81850ee2 0xbc148800d0af2 0x5cc013804303f2) (w 0x4c2bc80928087 0xcbc18a828f08ca 0x2d406582890c7e 0x1e1c1ff8075122e))))))) (q (q (q (q (q (q (w 0x98c08f876b0d4e 0x8f41ab80270522 0x12243c4405182aa 0x1d62c18093053a) (w 0x14403a82370d45 0x198a021c1730086 0x104c0db80b5042a 0x183c44d8315001e)) (q (w 0x116c28f8263023e 0x100400d400f8ef6 0x17fc00789d101ba 0xa4422d84bd0de6) (w 0x1a940dc8357004e 0x1da42c181730086 0x924102400f8086 0xacc30e831b0b82))) (q (q (w 0x17fc02d871d098a 0x65c360857905d2 0x1e1427a8291031e 0x3c3bc877b02aa) (w 0x10c1ab8759004e 0x79c277886c8037 0x3d405c82b50b0e 0x75c518871d03aa)) (q (w 0x6c27a827d0162 0x1de43bd83e10486 0x1d643c2877f001e 0x9c01782910086) (w 0xbc298835702aa 0x6e2418012801f 0x70425e84b707e6 0xf0c0bc83cc804f)))) (q (q (q (w 0xbe24486950bda 0x270a021c00f0edd 0x1032028c1a301fe 0xae2a184510056) (w 0x7a03ac2c70001 0xffc166401f878e 0x4461c489cc81eb 0x516007848301f1)) (q (w 0x4420aac29f0001 0xf24420411188a2 0x24d20b9c4970f76 0x4044f241798746) (w 0x616069882e8203 0xba424d810b10fd 0x241c000410b834a 0x75624e850e836f))) (q (q (w 0x49a0edc51b081d 0x2029c053017e 0x4c400040df81be 0x79e43e80008263) (w 0x1efa0fcc25b0001 0xa620685230052 0xdb2112c29b0001 0x20e9c1d307ba)) (q (w 0xaf4000423784ee 0x90e1628000847b 0x206cc0d90001 0x36c000424d84f2) (w 0x336066800081b7 0x206ac0d50001 0x95c00040e181c2 0x96612c800084af))))) (q (q (q (q (w 0x212dc2630545 0xabc00042778ff2 0x9ee46c800084f3 0x2144c5010001) (w 0x21e4000429b91ba 0xa7e36c8000853b 0x2151c4fb0001 0x26c00040c18182)) (q (w 0xaa61fd80008137 0x20e1c1c30001 0x1f3400042ab9256 0xaf63f08000855f) (w 0x2162c7d50001 0x285400042c793a6 0xb364c080008593 0x216bca130001))) (q (q (w 0x31400042dd8db6 0xb963688000818b 0x2105c20b0001 0x34400042eb8d1a) (w 0xbce42d800081a3 0x2180c8590001 0x98c00e41cd839a 0xc3613189d6803b)) (q (w 0x218ac5b70001 0x175c000431d8646 0xc963ff80008647 0xc1218cc3190001) (w 0xd94000430584c6 0x2e131800a8653 0x2131c2850001 0x1ac000412f825e)))) (q (q (q (w 0xa164b5800080d7 0x2198c8570001 0x94000409f813e 0x77e0ef8000804b) (w 0x20b7c16f0001 0x167400042a7854e 0x601480008667 0x4a014c0430ee9)) (q (w 0x2222021c45308ca 0xcf6007877d0a5e 0x1b7219fc2491159 0xd3624682e30af6) (w 0x4c22b80271169 0xa542bd834d0412 0x9e40c87790ed2 0x14ec14b852f0cf1))) (q (q (w 0x1a3c2bb800f0d12 0x12144a281488413 0x1a5417f82d2852f 0x26943c98297008a) (w 0xa5e0078577090a 0x122411380030681 0xf241f48385005e 0x1142f685730d2a)) (q (w 0x15cc3a08774805f 0x1032022c2970f56 0x5a41de86f70802 0xacc15d809a844f) (w 0x130c30c86490aae 0x13d419785310e5e 0x1e0c4df843d0d5e 0x57c3cb822702ee)))))) (q (q (q (q (q (w 0x15ec2a58169124e 0x141c26f83768137 0x26c0ed85670792 0x249c2bd822707d2) (w 0x52022c04502d2 0xcec1ba80b3008e 0x76c1e483cf029e 0x15b428d851d0a92)) (q (w 0x122c17f81f51396 0x12ec29c853b001e 0x12344df845b07d2 0x15dc0b481450026) (w 0x51400980f50236 0x12ec0d7857702d2 0x514009848d07d2 0x1143c981690aee))) (q (q (w 0x11e1f48392808b 0x23204dc1d70429 0xacc138408d8b36 0x3d6218814e8167) (w 0x46e1a98a2302c5 0x141c18981f30add 0xd4c20e851b0846 0x276c0658386829f)) (q (w 0x12042bd80f882c7 0x1cec50f80130fe2 0x25444e240f987fe 0x7ce294876882ef) (w 0x9e20fac821063d 0x6ec18b4215863e 0xfdc04c422784a2 0x1c43e3838f0712)))) (q (q (q (w 0x1400180cf00a2 0xcf44bc40518362 0x33e29580998f06 0x9c634d82bb0e61) (w 0x198a14bc3a308dd 0xb4e29486830342 0x95c10581ed04c5 0x82e2bd84ba83db)) (q (w 0x24f451e4263924e 0x11944c54125824a 0xc4e02384b485ff 0x107425a835d06cd) (w 0xa0c18943418a36 0x4a189c4890ae6 0x17b4017845d0a0e 0xbe4ac80f90626))) (q (q (w 0xc4e08f858104fa 0x11643ef83090f65 0x50c14180470292 0x100c00f832a8287) (w 0x4840b4873b0016 0x1e04141848b0dee 0x1f7c4e482bd103e 0x16043ba86fb08b2)) (q (w 0x14ac08f81430a82 0x582005c31304fa 0x7e2c08681037e 0x14a4341881903b1) (w 0x7e2c084a1003e 0xbe2c082e7005d 0x256a090c01f0411 0x7c09081bf055a))))) (q (q (q (q (w 0x2c1b184a1005e 0x141ef400b84fa 0xb0c28d8738800b 0x160422c83850016) (w 0x2c29780288017 0x1b1c488400b8a56 0x106a00fc5810912 0xcf44d240298402)) (q (w 0x71c29585310f06 0xa41be801e805f 0x3400585810866 0x2e0178147005e) (w 0x7e1ce807d08ed 0xa61c2838f08d9 0x93c0f789231375 0x2c0728722805f))) (q (q (w 0x1b9441181868243 0xac420486ea8287 0x1da40a185330fae 0xa2406787228287) (w 0x11143e08096828f 0x85406a80c10f0a 0x6cc35286c10ef6 0x206437581bb0cc6)) (q (w 0x25e04c81470a66 0x11143b481ad0d49 0x191c4a783008183 0x95c0c3854f026a) (w 0x1e1406a84f50182 0x1c8c01382f7042a 0x26408f86e5019e 0x25e04b82250ef6)))) (q (q (q (w 0x3e419384f90d71 0x73411281c3055e 0x15aa060c3ff0536 0x8ec17c846f0856) (w 0x4f436f8277050a 0x1b5c0168221058e 0x36411289170006 0xb5c14d83a907fe)) (q (w 0xb22060c0970182 0xc9c03a823d01ea 0xa6c16b81cd058e 0x3d606c82250202) (w 0x89408287510271 0x15e40aa410181b2 0x51e060876a8273 0x12242bd82c50ad5))) (q (q (w 0x6fc09e8021050a 0x89400380d5028e 0x31400a4007812e 0x3043b58225037e) (w 0x192003c007012e 0x19611d82bd075e 0x6fc09d84890ea9 0x8940038105028e)) (q (w 0x1d418a4007812e 0x67c42540c19012 0x19640fb869b07c6 0x18c06082b30536) (w 0x894010827b0046 0x30607a87208047 0x9e2011c71f0046 0x8e01180c5820e))))))))) (q (q (q (q (q (q (q (q (w 0x40401b812f0e41 0x8e1128023020a 0xde03080670181 0x4bc15182df0395) (w 0x18401b811d020e 0x894295802300ce 0x77a011c007012e 0x85439040378486)) (q (w 0x18606c80d50a56 0x41408082790e41 0x306062872080cf 0x88417c82850ad5) (w 0x19c0b680f5005a 0x20cc215829b044a 0xb5c1ff8277027a 0x152c25082250182))) (q (q (w 0x25c01180610a56 0x4040b64023800e 0x3f2016c22501b2 0x29448883b3006e) (w 0x87c0148013127e 0xb42ba82bd00ca 0x8c035823b0b3e 0x1c2508097044a)) (q (w 0xcbc14d87748047 0x1554323861704fe 0x1ac159879709ea 0x1abc22281390476) (w 0x8ec035813900ea 0x1e0118097000e 0x4e4003802d0ee9 0xc5a003c0970046)))) (q (q (q (w 0x6ac11282e90436 0x9ec09e4023862a 0x8e0d582250046 0x11fa014c529000d) (w 0xf9c127806b09ea 0x1abc335816f0f2e 0x84c0c781b30376 0x8c364847b04b2)) (q (w 0x89409c878d000e 0xb618a81c905d6 0x111440786070955 0x1e34003847b0326) (w 0x34201bc79709ea 0x1abc0d9816b02a6 0xc540e8890b006e 0xb43f580230d92))) (q (q (w 0xbac12c81f90272 0x1dd2011c3150392 0x894011822b063a 0x8400a40238052) (w 0x1baa010c9bd027a 0x734370402d882a 0x10344e08330806f 0x55437540618826)) (q (w 0x1baa033c007082a 0x19c00384150af2 0x10f400081f680cf 0x47c10e87748003) (w 0x1b22052c02900ce 0x9e414480e70f72 0x19043de80071452 0x403382b30aa6))))) (q (q (q (q (w 0x1d411d806b0052 0x1c1a382250046 0xc3c07d80208003 0x27c112815503ce) (w 0x90c05281cd0ee6 0xd82010c0670046 0x10b414f81ed0c66 0x10543b280611382)) (q (w 0x27c03a823b000e 0x7ec09a82430ee6 0x89401180a5039a 0x84014806704ae) (w 0x84000879e800f 0x2940e681fb026a 0x19c12b82250046 0x843c680070052))) (q (q (w 0x15ec17940018052 0x6fc01b81fb026a 0x8c03382570002 0x3640524001844a) (w 0xf1404540018002 0x81c12980170142 0x156a003c0630376 0x11142aa40178e92)) (q (w 0xa5425640218576 0x1364015863c8047 0x22014c35507fe 0x13dc05084310746) (w 0xc2c188817502d6 0x20c01e400980e2 0xde20a80188057 0x4a01ec1a90e65)))) (q (q (q (w 0x12e2030c493092e 0x14c40674063835e 0x1ae00082d480cf 0x270a041c5770289) (w 0x125c0a7408b8362 0x28600784d2813f 0x3f2052c30705b1 0x13a426b40c1801a)) (q (w 0x1e0018006818b 0x1612067c1a3047d 0x69404340d180e2 0x28e23c80a2810f) (w 0x1ff206ac1a302b1 0xc410840f5887e 0x2264116820509e2 0x1a2a018c05b03ae))) (q (q (w 0x3e41ff848904ce 0x4060ce80ec81fb 0x7f41c8851d01d5 0x1344211410591ee) (w 0xbc420f851b0ade 0x67c0ab808e823b 0x119c03f87aa811f 0x1fac2d1407f8eea)) (q (w 0x1abc03f89610f56 0x18b432e80b5011e 0x170415988110b32 0x81441885b90b7e) (w 0x75c1f18059049e 0x4ec081801480ff 0x62400a408f92fe 0xf5c2f8408f811e)))))) (q (q (q (q (q (w 0x13c1b6858707ba 0x2d405c8413065e 0x13e029805b024e 0x18ac14980c30029) (w 0x41c14a81b304e6 0x112c22b86128187 0x4be22580128207 0x210a09ac0a90d0d)) (q (w 0xc8c31f41398e0a 0xbd431e413b859a 0x18fc4e2832d04be 0xce425f812d083e) (w 0xffc44786e90676 0x4f62d589da825b 0x37c41781e31085 0x1c14229814a828b))) (q (q (w 0x18c20a3ca1f027a 0x9142d141498152 0x1c920a5c2cf138e 0xa5c1bc414f8a56) (w 0x210c26c83390816 0x54e50f83ff0e0a 0x20cc1a9832d0595 0x2004172843b03f2)) (q (w 0xabc0a9835505ba 0x54e50f83ff0dd2 0x287c19c83710271 0xd5401a89c48273) (w 0xd60a981390276 0xffc447812d0275 0x1e6c1188590825b 0x1cc00341398496)))) (q (q (q (w 0x1ce02180ce800f 0x4ee0ad85290f19 0x1bd20a9c5d9066d 0x226c20940fb81f6) (w 0x55e0e082a682ab 0xb9420689fd025d 0xffc345809309fe 0x4a049c00d0912)) (q (w 0x60a02ac15100aa 0x4be1ff8a1113a2 0x5661f7848f0025 0x12ec25b844b008d) (w 0x584246801a82c3 0xbc43a1401b919e 0x19a43b041698936 0x4ee09d877882d7))) (q (q (w 0x126c17881130f15 0xf2c11a801282db 0x61e00685ae82df 0x1a420c4c3d91329) (w 0x1ca20cfc6cb032e 0x19820d1c5270a56 0x11cc0d4c93b10ba 0x1a608380f700d2)) (q (w 0x17ea07bc47b10b9 0x70e10382ef0482 0xa1c2b786f90501 0x2220e1c1c30516) (w 0xf2c0c68a210056 0xae178811302d2 0x2260e087a91435 0xbda0b4c1b11315))))) (q (q (q (q (w 0xb8c08241b18376 0x148c0754105820e 0x1fbc089851d0fda 0x36c479824c81d7) (w 0x6ee4cb876c81b7 0x2d447881b50295 0x6c434081bb0aea 0x18e4302885d0cc2)) (q (w 0x11cc17185350c62 0x24ec03080650baa 0x4140e140658baa 0xe4428e829505c6) (w 0x23ec00a4105820e 0x6a403b808b0f52 0x19cc253818f03ee 0xf84082847300c2))) (q (q (w 0x18e430280690eae 0xa541c8853504ba 0x1b8407d8023020e 0x8e032877705c6) (w 0x1dac3ab891310c9 0x6f42f840698d02 0x12c05c85870b1e 0x16a451a81290282)) (q (w 0x181407a81890c76 0x254a045c5350c72 0x3a4045414b8886 0x16a451a818901ea) (w 0x18e4302814b0c76 0x148c008408b8a6a 0xac1a9811d05fa 0x24ec08981a500d2)))) (q (q (q (w 0x65c04540118d7e 0x209c351801100d3 0x1943bb87370ee2 0x1a0429a86390bd2) (w 0x1a0400c876b0046 0x1c843b584150046 0x122437081048023 0xb8404486608047)) (q (w 0x39c08a818306de 0x1e2c2b685490d7e 0x22fc07182e302da 0x16a401186810af6) (w 0x1c8437085350c76 0x4629580110912 0x4e427a83b50541 0x196315808e8047))) (q (q (w 0x7ac15a84750531 0xd1c1f086fd05a2 0x440f940898692 0x22e00086788023) (w 0x38e39489ad0d11 0x1edc03e83db01d1 0x65c07a863b0b52 0x16c3ed86390c0a)) (q (w 0x1a2a03ec1970c76 0x3426c80610052 0x3a60da889e8053 0x3d639288270d35) (w 0x15c34d819309c9 0x24dc4e485751472 0x15e00687250e62 0x3044ec82b113a1))))))) (q (q (q (q (q (q (w 0x15d415f40c187fe 0x205c31e4105801a 0x287c09e81471002 0x3d433c4115801a) (w 0x476165883281eb 0x14ac39381490a69 0x68c06089470293 0x15c38f40c18022)) (q (w 0x14d429586390c0a 0x15e0d1801100de 0x1b9c13a81670761 0x37403880d50e96) (w 0xcbc0d080150cb2 0xdac2ae81a50216 0xf8435b892f06e6 0x1c7c33c80f500d2))) (q (q (w 0x14cc12d80b107fe 0x5ac31c85e900ae 0x30429a86370c52 0x3400881a300de) (w 0x67a02bc14f0a56 0x21941b5834305fa 0x17543b3869107c2 0x14d431c85e907fe)) (q (w 0x1c6008805711fe 0x44037802912ad 0x1c42ea878e8163 0x18c2038c0570162) (w 0x4447f8535026a 0xbf405786c48163 0x3061ff88650686 0x1af435081a50055)))) (q (q (q (w 0xcc1cd402b8182 0x2e436281d71132 0xbf40738053024e 0x16c4328343084a) (w 0x17042d4827d07fe 0x132c31c85e90c76 0x119403d81c48067 0xbb405580150616)) (q (w 0x69410c816f0966 0x5b4089855d01d6 0xac01986bd0d42 0xb8c058882700d2) (w 0x105413e84e707fe 0x18c430a803d00e2 0x15c29a86390bd2 0x149c344402b8022))) (q (q (w 0x1a7403486928067 0x107408a8033104e 0xffc015806f0fce 0x9f4273801111fe) (w 0xae038841500ae 0x185403880af0f0d 0xae01585350c62 0x1aa019c0190cfd)) (q (w 0x14e01584150032 0x64015852b0115 0x47202bc02b082a 0xb9416e81f9065a) (w 0x10dc20e8801022a 0x341ff806f059a 0x1a1c3e084b080d7 0x19c41f084450326))))) (q (q (q (q (w 0x23fc0d682ab0cde 0x44015805300ae 0xcc01584150032 0x152c035805711fe) (w 0xac008841500a6 0x1a9a029c14f0067 0xac0298011035a 0x39c2da40578066)) (q (w 0x15c15582790d86 0x14d431d85a900b6 0x14c00888ff0d0a 0x1d6a02bc0330056) (w 0xcc0298057025a 0x19e2015c0110056 0xffc27f8731012a 0xce008802b0a56))) (q (q (w 0xcc29580a90e4d 0x82a019c5350c62 0x4a42cb818f07a6 0x18ec31c85a90bd2) (w 0x39c019805b0a6a 0xac34583431422 0x171c0d140338022 0x103422589fd0026)) (q (w 0x1a2c27f803305ca 0x34015801107fe 0xcc295871e8067 0xce008802b01f2) (w 0x38c2e38103025d 0x14e1ff88ff04fa 0x3e402984cb04cd 0x13fc508810d0d16)))) (q (q (q (w 0xcc47f802b07fe 0x5f409340538022 0xcbc29a863b0b52 0xffc02982db00b6) (w 0x1a2c1a18a1101ce 0x2742029c02b0022 0xb8c07e81510a1a 0x43400a80f90af6)) (q (w 0x14c1ff84ff1422 0x44015803311fe 0xce0c988a28057 0x5a029c0d302d1) (w 0xffc2a084630aea 0x60c402801480af 0xffc06c89fc80d7 0xac239867280df))) (q (q (w 0xacc36a879880e3 0x19b4358804300a6 0x15c15b871b0326 0x125c249801308e6) (w 0x1a44019867080a7 0x126c008807100a6 0x18e430286310056 0x30c0a440338a6a)) (q (w 0x2a435440538066 0x22e222830280f7 0x22c318805300f5 0x14d431c86050066) (w 0xbfa029c02b08e6 0x1c7413582b3016a 0x1c6c328868703ae 0x22c02986710cde)))))) (q (q (q (q (q (w 0x440198071031e 0x124c009849b08e6 0x18ec2c9802b092e 0xce29a86390c0a) (w 0x6740cb8a3b033d 0x14e08f80110ce6 0x129c21f80230d89 0x14c03e83e110ca)) (q (w 0x1814314816b0066 0x18dc2e086430bd2 0xf431d86310c72 0xe6424d84730a6a) (w 0xac24b84930026 0xca44fe402386c6 0x124c00983ff0632 0x1d417f4033892e))) (q (q (w 0xcc45c405381be 0x124c009802300de 0x64008802b092e 0x1e1a011c4150046) (w 0x18c402b878f0152 0x4c03780338a6a 0x8c00884970926 0x8c342802b0912)) (q (w 0x1b2038c02b0912 0x16c43c381d70a4e 0x4a407880ef0302 0x126c361873f01da) (w 0x18ec2e085a900b6 0x122401180710a6a 0xcfc47d406d8056 0xacc0b8407b83ca)))) (q (q (q (w 0xa3412e8269086a 0x3c439282e300f6 0x2d405580cb024e 0x119402d849b0d86) (w 0x125c249801300ee 0xacc10740778912 0x27243c7807705fe 0x6440ca86a70cca)) (q (w 0x4c008806d031e 0x126c36184970926 0x18ec2c985c10b52 0x122401180710a6a) (w 0x9e4392406d8056 0x1b0c09480e701e2 0x18ec2d4805b0936 0x122401180710a6a))) (q (q (w 0x199203bc06d0056 0x6440ca86a700a6 0x1c40368077031e 0x122400880230d86) (w 0x125c24980130936 0x136433f40238056 0x5e400a40538d22 0xffc04e814d0236)) (q (w 0x1d9c4ab806d8672 0x124c00980570046 0x15e008802b092e 0xe4403580d704a9) (w 0x27408382e3052a 0x149c295875f0e3e 0x125c249801307fe 0x1ae01180110056))))) (q (q (q (q (w 0x1b438e85270f21 0xac24b84930026 0x149c35540718022 0x61403680710576) (w 0x125c249801300d6 0x15e02b80110056 0x60c2e6813d0cdd 0x1a2433c8a19106e)) (q (w 0x4c02985270a56 0x19fc01584970926 0x14e008802300ae 0xca4400829702ed) (w 0x27f4191840b01be 0x19fc16684d90672 0x441ff805300de 0x125c24980130912))) (q (q (w 0x14e00680230056 0x1d9c08285270ebd 0x1d84399894b00d2 0xac00880530046) (w 0x12450c817e80af 0x2d40a080b701ce 0x12bc21e83d30826 0x14d431c86050956)) (q (w 0xce402984730a66 0x125c249801300ae 0x5da024c0110056 0x454417816307e2) (w 0x1a4c329833908ca 0x6740d081971296 0x125c24980130936 0x12401b4057801a)))) (q (q (q (w 0x44011805300ae 0xcc00840378056 0xdc24b84930026 0xd2019c02b0912) (w 0xdc3ad8033028a 0xac24484970046 0xd0405040238022 0x122425a80470786)) (q (w 0x4a015c5770106 0xaa019c3ed07e6 0x14bc390402b801e 0x14e419c84e0806b) (w 0x1e4147857900c2 0xde006800f087a 0xdc3b78a290069 0x1fac3a64037801e))) (q (q (w 0x1dd42a5843d07fe 0xfc45d4047806e 0x42c0d2815d002a 0x7a01fc49b05d2) (w 0x188c4b08511045e 0x190c31486111156 0xf842d085a50b52 0x33c335401f89ea)) (q (w 0x75c38e826d0566 0xfc001879709ea 0xe0c51e812a8007 0x17ac077847d0b52) (w 0x16c432887b107e 0x1e5a01fc19707c2 0x22ec07387b7003e 0x7e0cb874f0f46)))))))) (q (q (q (q (q (q (w 0x190c018c0310f2d 0x2fc05c85c10b26 0xb044d786110c0e 0xd0c00f8473095e) (w 0xc3648197007e 0x1dd43a787a307c2 0x39c442882e803f 0x271437b85a100ae)) (q (w 0x51c3cb80a9083a 0x7c3b28115143e 0x343d5877507fe 0x1abc21f8443087a) (w 0x1a3c02387ab088a 0x1cba00fc0370f1a 0x552005c00b01ca 0x1f8c25a8005061a))) (q (q (w 0x1dd407c8a11025e 0x7c2bd8489087a 0xde38e8796800b 0x15ec0c3816d04b5) (w 0x15ec09f8004807f 0xac00f843d0912 0x1e5a002c43d003e 0x102c05a832f098e)) (q (w 0x10f43ba83ff081a 0x1712002c00502b6 0x2b200fc2b50572 0x1eaa015c76500b6) (w 0xac3cb86350052 0x14357819d017a 0x13ba023c78d0d1e 0x1b342ee81d302a6)))) (q (q (q (w 0x9942e086431072 0x18443038609056a 0x2144434884b017e 0xf8402d87a30056) (w 0xc43db40498eca 0x16a42e085930c86 0x2fc05c86110c0e 0x1e8c002802b10a2)) (q (w 0xc5a015c7650e9e 0x62c043825b02ce 0x10c0b780850226 0xba424d800308ca) (w 0x65c0d086c90cd6 0x27243d5802b031e 0x1e34347876507c2 0x45a001c00d008e))) (q (q (w 0x205c19c83f102ee 0x4f4009849b03ba 0x51c50f89c5083a 0x13d4459866b022a) (w 0x1e5c0eb80290f56 0x1a3c1ff80470006 0xe3ba800d0f1a 0xae15d80bd0245)) (q (w 0xaa018c9030f2d 0x1b2407386af0322 0x15ec01f8a1102be 0x16c00587ab0912) (w 0x1dd4001868f0eca 0xfe00688528057 0xa92023c00d1099 0x3406a4053801a))))) (q (q (q (q (w 0x186006808680af 0x55a034c00d028d 0x3411c406b801a 0xac07c8774801b) (w 0x5cc15840038006 0x1dd42a083ff002e 0x1e5a00bc54b0fd6 0x5c3d586af0c6a)) (q (w 0x30c51f872e802f 0xeb2015c003002e 0x1eac4ec80430062 0xac45480d307fe) (w 0x1dd400180170366 0x1b613281fe8063 0x1dd2037c1d7018d 0x27c38286f7030a))) (q (q (w 0xc41a98003002e 0xd43b740038056 0x3c2708824802f 0x14bc3b7402b8006) (w 0x28a40148721001e 0x1cc429787a08053 0x14bc3934031801e 0x257a01ac00f0f22)) (q (w 0x1be355806f0086 0x1a402187f30025 0x18d4037852f04e2 0xc401a84f50e3a) (w 0x5c0078a1f07fe 0x145148029001e 0x4a001c0030056 0x27745074005860a)))) (q (q (q (w 0x13cc298872f0baa 0x6743c1843d0f96 0xc3ba89c90d5e 0x1d94005878d07c2) (w 0xd1c0ce83e10176 0x2c3cf86af0f1a 0x1fac00e87751392 0xc3b287830f56)) (q (w 0x5e01b80138d1e 0x136a014c0030dd5 0xc6c07485650072 0x14c0c681d50a42) (w 0x20408481f1111a 0x6941718427019e 0x22cc132802e8057 0x324364802b0cd6))) (q (q (w 0x1d943c184a107c2 0xacc21e868f0006 0xbe15d86af0a9a 0xedc1a283d70bc9) (w 0xe6402d8249088e 0x15ec02a81b90636 0x1534357802f0f1a 0xb8c00b82b30576)) (q (w 0x1e0c3d1874f0052 0x4c34780030eca 0x2ac1d8402f8f3e 0x18c28e83a1111a) (w 0x15ec17180550e8e 0x49c13285dc8063 0xd602d85a90b82 0xf942b485491249)))))) (q (q (q (q (q (w 0x18b428985170a06 0xc436480f3006a 0xacc2a6831b0492 0x6e401482e3002e) (w 0x11043c686af0af6 0x1d943c1802f087e 0x1e7c009868f0006 0xec200bc775087a)) (q (w 0xbe2ed835f0742 0x13409488810735 0x2414004403580b6 0x42428d80470156) (w 0x15b42b78601021e 0xac021850703aa 0x122004c1a505c6 0x1b24004866b0342))) (q (q (w 0xc3c1878d08f6 0x1abc15984730d1e 0x73c3cb40098576 0x15422d802f016a) (w 0xaec35780090af6 0xb8c3cf8473006e 0x49c044806c8013 0x16c432841903a6)) (q (w 0x170432188390c52 0x181c304860b0b52 0x1e341f084a70c22 0xc3b287830f46) (w 0xdc15c827d0d1e 0x1d940f487968057 0xbfc2c48034805f 0x2d405f80b904ca)))) (q (q (q (w 0xc436480f3005e 0x15ec02a845b0372 0xacc15d86af0056 0x1e0c3a78009006e) (w 0x1e7c34780030eca 0xa43ba82e304fa 0x1e0a004c0170026 0x24009c0030a5a)) (q (w 0xeec1ec886e8013 0x494491858a802f 0x128c2e183830c3e 0x1e8c3a78443094a) (w 0x11e423a879709ea 0x492015c0030f06 0x156432689190b52 0x1d3c15d819d0042))) (q (q (w 0x8600187830f46 0xbe114805f00e5 0x1c7445982b30cd6 0xac01086af03ae) (w 0x1a3c23a847b0d92 0x243cb84f50052 0x1e0c3cf801d0f56 0x17c06740218006)) (q (w 0x1c7445982b30cd6 0x13d4014868f03ae 0x1abc21e80090f2e 0x1e7c00e87ab088a) (w 0x80a015c0030f06 0xd2c2fa804b0496 0x28f448c4017802e 0x1ed42fc85950096))))) (q (q (q (w 0x1b240798197002e 0x1d3c21f84430056 0x13d434783630f46 0xae415a81d70042) (w 0x1eac00487970e3a 0xc3c1879f003a 0xc8401786c8802f 0x22cc35786070cd6)) (q (w 0xacc00b8635101e 0x1e5c27a81d70e3a 0x743d580090d1e 0xc3c180290f3e) (w 0x26c33540178eea 0x1140e08797016a 0x15ec004868f0036 0x4c3ba80170f1a))) (q (w 0x4e00180668013 0x102408881ab093d 0x1cbc3f582f70baa 0x1dd425080090026) (w 0xdc00bc0030f56 0x43 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1253428),(1,14429388853),(2,539806240029261641171363487797),(3,779209607222534277),(4,136349643374645),(5,139104865755256),(6,842274297670369446),(7,2040039),(8,1736825),(9,8053514293),(10,9798992004),(11,1116960885362663477),(12,53332085735449),(13,1153045213960806560),(14,1139537709519003701),(15,14610384314609596538926),(16,1116958684795600949),(17,1761401),(18,138546787590196),(19,963870935839670358),(22,16644489303),(25,123709689569425),(30,13422764099),(31,16845750444),(33,121510330744989),(34,8301994210401048494200),(35,7010609527006505984145),(39,3657703365368063946092193456433865110356959254),(40,37222846507322080862869729226383229061),(43,470474041231084369820341379212),(46,7895895594564756512854),(48,8191151593282797183118),(50,57430765657760713921446034),(53,1153045212014190644),(58,12684861492),(63,614066620946006696100823998481),(70,130869171668525777130995720),(71,57430765657760713921413252),(73,9445773420962701287476),(75,117658012532788),(76,14362280022),(81,3579060206902842753032),(82,828762948428464278),(83,113950482726452916180877360),(84,229256563826741),(85,117108525670534),(89,229260858990693),(98,4095636594410358423596),(102,117107988783156),(104,66801010639403517983391877),(109,66497856856305024539598900),(111,117108525670452),(112,117107988668468),(118,544975689233932308),(123,1585320400987086865),(124,123709488275657),(125,12282175635),(126,69521536631065374918590598),(128,4464548955135687204884),(140,963857191877664901),(144,139103322161238),(152,55617155409764653743177780),(155,6789226065828122886289),(156,13578136772466186821679),(157,123159664861280),(161,139102583201878),(172,77379554494589265062920351),(176,9445746397715535306912),(178,1013431976647631001),(181,202323562160225),(189,12416639028),(207,9297870665461944557601),(211,10330505459994743455761),(214,117110270566452),(219,846777896961876020),(234,7637807818416556523665),(237,138003005079700),(240,11544076420),(250,497707513132654136691491266646),(262,126458199482470),(267,123159664599136),(275,7010609525906390327441),(283,828760198978109492),(285,16980090932),(291,1603399123477381173),(294,846774597487591476),(299,12282388532),(304,106397573627091220791820296),(305,9150598484838996770936),(311,68726255165460),(316,12282150964),(328,2039860),(334,828760199582089268),(340,117111411335220),(361,7895891089864006574113),(374,8191196629828961018006),(381,846777347072065689),(385,1585320401457348681),(396,12282028084),(399,824242854582845526),(402,959370087072161844),(409,990909030104014900),(410,1787970838340345860),(539,122060220809351),(601,120410818732189),(612,1603350193599184932),(630,824246703007907988),(680,1013427027301343385),(724,3547417),(736,3547433),(751,307041169708493860410606764060),(756,3514697),(770,3514721),(778,3416421),(788,3481969),(801,3416445),(825,544988887534608416),(881,14362787961),(885,16644751542),(910,68726255222837),(1031,229255422976036),(1037,9150292209824074612856),(1040,7416419867934143488133),(1048,454896551270416392),(1055,29319919473868721944264712),(1064,1585320401322975264),(1073,1477234008990990344),(1074,1477234008990990361),(1094,8523251546600273862791),(1096,1126030763625996447),(1126,6789226075719297343511),(1127,9445746392767196111008),(1131,101167352135846),(1140,4058720597062371901472),(1158,1477234008990973960),(1170,1116994974048518160),(1171,1117016417612955768),(1198,1771058585455820980232),(1200,1657393389127729200),(1201,15436529751),(1236,123709823778969),(1300,2039991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1e5a014c347107d 0x1baa015c66b00fe 0xbe0018009052a 0xaec35781b30055) (w 0x1d940048021002e 0x24440d80568057 0x11c03082ed0076 0xac0d982e9062e)) (q (w 0xc3c1847b0d92 0xaec357802f08e6 0x2401082b3002e 0x6cc07f80648057) (w 0x232018c2e301f6 0x23a430880c50466 0x66407b80a30052 0x1e0c02c80310d92))) (q (q (w 0x4da014c76507c2 0x3405280411036 0x19ac492822704a6 0xb8c17d82490052) (w 0xbc01580130e5e 0xae415a82b30006 0x5c15d86af0366 0x23a006c0090042)) (q (w 0xa5407d82e31042 0x1abc0d980130e5e 0x8400480170576 0xe84493400d801a) (w 0x26a2009c4b7097a 0x20c43cb401787e6 0x115c00b4021849e 0x116c0098550802f)))) (q (q (q (w 0x16401040138d5e 0x2c3d582bb0cd6 0x2e3b2800d0f1a 0x98c49381650065) (w 0x4a00bc1bf002e 0x240df80170016 0x1dd4006878d0af6 0x15ec00d87748017)) (q (w 0x343c68009037e 0xc04c40098016 0xe004800f12c6 0xe0018a290011) (w 0x2640782650aa9 0x2f421483b90bbd 0x3b4339885104c2 0x16c3028363007a))) (q (q (w 0x14d431c85e910ca 0x2f4080400b8006 0x14a4352400d8006 0x4e3718002801f) (w 0xc01185290285 0x141c0ed8890802f 0x13c0938043016a 0x442398475082e)) (q (w 0x5ac31d85a9007a 0x218c1b186370c52 0x17a402d890d065e 0x6e00185350c72) (w 0x43c44681d50009 0xc0c21e84130156 0x4c17884b30036 0x3c00b8785033e))))) (q (q (q (q (w 0x2c0c782d3041a 0x181400680230022 0xd8c31b862902d6 0x17a402d890d065e) (w 0x1600185350c72 0x1405485290ef5 0xc29a86310046 0x85a002c0030a4e)) (q (w 0x1600180050046 0x1401185290d05 0x4843c240058006 0x91c00180230017) (w 0x14d43188615000a 0x22002c0030046 0x14a400240098c86 0x8c34140058006))) (q (q (w 0x3e0118722801b 0x1dfa009c0230ef1 0x2c3bc40178046 0x8c3bd400b8046) (w 0x8601180028037 0x834001801d0285 0x1e1200ec0030042 0x7400180210a52)) (q (w 0x5844678158803b 0xc293801c8053 0xae0118758803b 0x1de42bd81af0051) (w 0xa601580230022 0x2405f839f0669 0x13d413784c9003e 0x170438e81d70272)))) (q (q (q (w 0x18a431886150c76 0x6c00185350c6e 0x740028003002e 0xc00680030a52) (w 0x142002c0030a52 0x84371400981a2 0x50c001400d8006 0x13b200bc0210f0a)) (q (w 0x34c0d9829503ea 0x10f401f80a68037 0x24028824904a2 0x4cc07f831f000e) (w 0x34c07d82e300ba 0xc29a81b3052a 0x3400d875907c2 0x1e00280210276))) (q (q (w 0x198c12789610ef5 0xf8431b8629000e 0xc00d87590a6a 0x4ec3528017001a) (w 0x843b480050042 0x1c2508026800f 0x160108005001a 0xaec010871d0ef5)) (q (w 0xc2948017000a 0xc2bd806a8007 0x60018000800b 0x1e001845b0665) (w 0x2600180970d05 0x5ea006c003046d 0xc12640178006 0x7600180de8037)))))) (q (q (q (q (w 0x38200fc0030199 0xc12b40218006 0xae001823a804f 0xa72017c00304f1) (w 0xc15440318006 0x6600180188067 0xc9201ac003036d 0xc18c40378006)) (q (w 0xee00181308073 0x6b2012c0030049 0xc03a403d8006 0x1060018290807f) (w 0x36a021c0030125 0x443ba40038006 0x4e009878c8023 0xd601b80350029))) (q (q (w 0x5600f80210029 0x1eaa00fc03103c1 0x88c0f04021804a 0x740ba80030036) (w 0x3600f800c8007 0x1a000c0010d1d 0x116c0dc80030a46 0x540064003807e)) (q (w 0x1e01780390232 0x22006c0190025 0x600080230a52 0x26000802d0019) (w 0xd2006c00d0001 0x5c010802b0072 0x4e0088009004e 0xd200cc03d0d51)))) (q (q (q (w 0x9c00b80390166 0x14a400640198032 0x54222803a801b 0x5c01e80390d5e) (w 0x9c006878d0f2e 0x2600880130012 0x36294852b001d 0x440148017000d)) (q (w 0x340138001023e 0x14a400484a10046 0x39c0d38662800f 0x640178023000a) (w 0x1284008800b002e 0x18ec2d48631001a 0x400480070a6a 0x10dc07e40078a52))) (q (q (w 0x12241ff80430066 0x1baa005c57b01f2 0x2c02280150072 0x44000811f0012) (w 0x2c375400d800e 0x4008811f0012 0x93c0cd895c801f 0x235c466866b03ca)) (q (w 0x3c0138017000a 0x1e0c006876500b6 0x1c00186af0016 0x44000811f0012) (w 0x82 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h42 h44 h52 h56 h59 h63 h64 h96 h108 h114 h122 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R u20 Z1014 20) u28 28) u52 52),(R u121 Z2096 121),Z3752⟩,⟨Z331,Z1381,Z2409,(R Z3929 u42 42)⟩,⟨Z545,(R u96 Z1639 96),(R (R Z2802 u114 114) u120 120),Z4034⟩,⟨Z764,(R u37 Z1879 37),(R u96 Z3306 96),Z4128⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1107 85),(R (R Z2220 u108 108) u123 123),Z3823⟩,⟨Z405,(R u96 Z1439 96),Z2435,Z3949⟩,⟨Z576,Z1659,(R u121 Z2943 121),(R Z4054 u42 42)⟩,⟨Z795,(R u101 Z1932 101),Z3433,Z4152⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1168 85),Z2339,Z3873⟩,⟨(R Z484 u42 42),(R u96 Z1530 96),Z2560,Z3971⟩,⟨Z621,(R Z1763 u114 114),(R u127 (R u121 Z3132 121) 127),Z4086⟩,⟨(R u96 Z823 96),(R u101 Z1986 101),Z3515,(R u96 Z823 96)⟩⟩,⟨⟨Z176,Z1282,Z2371,(R Z3907 u42 42)⟩,⟨Z505,(R u96 Z1585 96),(R (R (R Z2696 u84 84) u114 114) u120 120),(R Z3996 u42 42)⟩,⟨Z703,Z1817,(R Z3209 u122 122),Z4108⟩,⟨(R (R Z932 u84 84) u114 114),(R u56 Z2028 56),Z3651,(R (R Z932 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1062 85),(R u121 Z2109 121),Z3760⟩,⟨(R Z349 u69 69),(R Z1391 u123 123),(R u127 Z2414 127),Z3933⟩,⟨Z550,(R u96 Z1644 96),(R u127 Z2850 127),(R Z4039 u42 42)⟩,⟨Z773,(R u101 Z1891 101),Z3322,Z4135⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1112 85),(R u37 Z2278 37),Z3829⟩,⟨(R u65 Z440 65),(R u85 Z1481 85),(R Z2457 u44 44),(R Z3953 u114 114)⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),(R u59 (R u57 Z3002 57) 59),Z4058⟩,⟨Z808,(R u101 Z1936 101),Z3439,Z4159⟩⟩,⟨⟨Z141,Z1182,(R Z2354 u42 42),Z3877⟩,⟨Z491,(R u96 Z1539 96),(R (R Z2567 u52 52) u58 58),Z3978⟩,⟨Z648,Z1774,(R u127 (R u121 Z3144 121) 127),Z4090⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1996 101),Z3525,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨Z185,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2375,Z3912⟩,⟨Z513,(R u127 (R u96 Z1589 96) 127),(R u37 (R u21 Z2716 21) 37),Z4000⟩,⟨Z714,(R (R Z1842 u44 44) u52 52),(R u127 (R Z3259 u123 123) 127),(R Z4114 u42 42)⟩,⟨(R u20 Z944 20),Z2042,Z3658,(R u20 Z944 20)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1068 85),(R Z2168 u122 122),Z3764⟩,⟨Z382,Z1423,(R u127 Z2418 127),Z3938⟩,⟨Z556,(R u96 Z1650 96),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4043⟩,⟨Z778,(R u101 Z1896 101),Z3328,(R Z4141 u114 114)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1142 21),(R u101 Z2311 101),Z3859⟩,⟨(R u65 Z450 65),(R u85 Z1493 85),(R (R Z2461 u44 44) u64 64),Z3959⟩,⟨Z597,Z1724,(R u59 (R u57 Z3015 57) 59),Z4063⟩,⟨Z814,(R u101 Z1941 101),Z3500,Z814⟩⟩,⟨⟨(R u20 Z155 20),(R u96 Z1216 96),Z2361,Z3895⟩,⟨Z497,Z1544,Z2639,Z3985⟩,⟨(R Z669 u69 69),Z1797,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4098⟩,⟨Z883,Z2009,Z3569,Z883⟩⟩,⟨⟨Z284,Z1326,Z2380,Z3919⟩,⟨Z518,(R u127 Z1598 127),(R u101 (R u85 Z2746 85) 101),Z4004⟩,⟨Z721,Z1848,(R u127 Z3291 127),(R Z4118 u42 42)⟩,⟨Z982,Z2050,Z3665,Z982⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u21 Z1078 21),(R u59 Z2190 59),Z3780⟩,⟨Z401,Z1430,Z2426,Z3944⟩,⟨Z560,(R u96 Z1655 96),(R u121 Z2939 121),Z4048⟩,⟨Z786,Z1905,Z3397,(R Z4146 u114 114)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1158 85),(R u101 Z2322 101),Z3863⟩,⟨Z462,Z1518,Z2485,Z3967⟩,⟨(R Z615 u108 108),Z1749,(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z4082 u42 42)⟩,⟨(R u96 Z819 96),(R u37 Z1969 37),Z3509,(R u96 Z819 96)⟩⟩,⟨⟨(R u20 Z160 20),(R u121 Z1268 121),Z2367,Z3902⟩,⟨Z501,(R u96 Z1580 96),(R Z2645 u123 123),Z3992⟩,⟨Z690,Z1808,(R (R Z3184 u58 58) u64 64),Z4104⟩,⟨(R u20 Z899 20),(R u56 Z2019 56),Z3620,(R u20 Z899 20)⟩⟩,⟨⟨Z290,(R Z1339 u122 122),Z2387,Z3924⟩,⟨Z522,(R u96 Z1635 96),(R u56 Z2768 56),Z4011⟩,⟨Z756,(R Z1866 u108 108),(R u127 (R u96 Z3297 96) 127),Z4124⟩,⟨(R u20 Z995 20),(R Z2060 u120 120),Z3716,(R u20 Z995 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R u20 Z1015 20) u28 28) u52 52),(R u121 Z2100 121),Z3756⟩,⟨Z334,Z1384,(R u127 Z2411 127),Z3930⟩,⟨Z546,(R u96 Z1641 96),Z2806,Z4036⟩,⟨Z768,(R u37 (R Z1888 u5 5) 37),(R u96 Z3309 96),Z4130⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1108 85),(R (R Z2221 u108 108) u123 123),Z3825⟩,⟨(R u1 Z408 1),(R Z1444 u84 84),Z2437,(R Z3950 u42 42)⟩,⟨(R Z586 u28 28),(R u37 (R u1 Z1666 1) 37),(R u121 Z2944 121),Z4055⟩,⟨Z805,(R u101 Z1933 101),Z3434,Z4156⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1170 85),Z2343,Z3874⟩,⟨Z486,Z1536,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3972⟩,⟨Z622,Z1765,(R u121 Z3137 121),(R Z4087 u114 114)⟩,⟨Z830,(R u101 Z1987 101),Z3517,Z830⟩⟩,⟨⟨Z178,Z1288,Z2372,Z3908⟩,⟨Z506,(R u127 (R u96 Z1586 96) 127),(R (R (R Z2699 u84 84) u114 114) u120 120),Z3997⟩,⟨Z705,Z1818,(R Z3210 u122 122),Z4109⟩,⟨(R (R Z933 u84 84) u114 114),Z2029,Z3653,(R (R Z933 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1064 85),(R (R Z2164 u108 108) u122 122),Z3761⟩,⟨(R Z352 u69 69),(R Z1392 u123 123),Z2415,Z3934⟩,⟨Z551,(R u96 Z1645 96),(R u127 Z2852 127),Z4040⟩,⟨Z774,(R u101 Z1892 101),Z3323,Z4136⟩⟩,⟨⟨(R u65 Z70 65),Z1128,(R u101 Z2304 101),Z3830⟩,⟨(R u65 Z443 65),(R u85 Z1482 85),(R (R Z2458 u44 44) u64 64),Z3954⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),(R u59 (R u57 Z3003 57) 59),Z4059⟩,⟨(R u96 Z809 96),(R u101 Z1937 101),Z3454,Z4165⟩⟩,⟨⟨(R u20 Z149 20),(R u56 (R u20 Z1189 20) 56),Z2356,Z3878⟩,⟨Z492,(R u96 Z1540 96),Z2594,Z3979⟩,⟨Z651,Z1788,Z3158,Z4092⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1997 101),Z3564,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z1312 u25 25) u28 28) u58 58),Z2376,Z3915⟩,⟨Z515,(R u127 Z1592 127),(R u101 (R u85 Z2736 85) 101),(R Z4001 u114 114)⟩,⟨Z718,(R (R Z1843 u44 44) u52 52),(R u127 (R Z3260 u123 123) 127),(R Z4115 u42 42)⟩,⟨Z962,Z2044,Z3660,Z962⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1069 85),(R (R Z2169 u108 108) u122 122),Z3775⟩,⟨Z392,Z1424,(R u127 Z2420 127),Z3940⟩,⟨Z557,(R u96 Z1651 96),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4044⟩,⟨Z781,(R u101 Z1898 101),Z3339,(R Z4142 u114 114)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1145 21),(R u101 Z2316 101),Z3860⟩,⟨Z455,Z1500,Z2465,Z3962⟩,⟨Z612,Z1728,Z3052,Z4079⟩,⟨(R u96 Z815 96),Z1957,Z3501,(R u96 Z815 96)⟩⟩,⟨⟨Z156,(R u96 Z1222 96),Z2362,Z3897⟩,⟨Z498,Z1545,(R Z2641 u123 123),Z3986⟩,⟨(R Z670 u69 69),Z1799,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4099⟩,⟨(R u20 Z894 20),Z2011,Z3570,(R u20 Z894 20)⟩⟩,⟨⟨Z285,(R Z1336 u122 122),Z2382,Z3920⟩,⟨Z519,(R u127 Z1599 127),Z2753,Z4006⟩,⟨Z722,Z1856,(R u127 Z3293 127),(R Z4119 u42 42)⟩,⟨(R Z983 u84 84),Z2052,Z3666,(R Z983 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1103 85),(R (R Z2192 u41 41) u44 44),Z3782⟩,⟨Z402,(R u96 Z1432 96),(R u127 Z2427 127),Z3945⟩,⟨Z561,(R u96 Z1656 96),(R u121 Z2940 121),Z4051⟩,⟨Z788,(R u37 Z1906 37),Z3399,Z4148⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1159 85),Z2325,Z3864⟩,⟨Z470,Z1519,(R Z2486 u108 108),Z3968⟩,⟨(R Z616 u108 108),Z1753,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4083⟩,⟨(R u96 Z820 96),(R u37 Z1970 37),Z3510,(R u96 Z820 96)⟩⟩,⟨⟨(R u20 Z161 20),(R u121 Z1271 121),Z2368,Z3904⟩,⟨Z502,(R u96 Z1582 96),(R Z2646 u123 123),Z3993⟩,⟨Z694,Z1811,(R Z3205 u122 122),Z4105⟩,⟨Z903,Z2022,Z3632,Z903⟩⟩,⟨⟨Z291,(R Z1340 u122 122),Z2389,Z3926⟩,⟨Z541,(R u96 Z1636 96),Z2771,Z4012⟩,⟨Z757,(R Z1868 u108 108),(R u127 (R u96 Z3300 96) 127),(R Z4125 u114 114)⟩,⟨(R u20 Z1001 20),(R Z2062 u120 120),Z3742,(R u20 Z1001 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 (R Z1059 u5 5) 21),(R u121 Z2102 121),Z3758⟩,⟨Z335,(R Z1389 u123 123),Z2412,Z3931⟩,⟨Z547,(R u96 Z1642 96),(R Z2832 u63 63),Z4037⟩,⟨Z771,(R u101 Z1889 101),Z3319,Z4131⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1109 85),(R Z2222 u123 123),Z3827⟩,⟨(R u65 Z434 65),(R u85 Z1475 85),Z2439,Z3951⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4056⟩,⟨(R u96 Z806 96),(R u101 Z1934 101),Z3436,Z4157⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1171 85),Z2345,Z3875⟩,⟨Z488,(R u96 Z1537 96),(R (R (R Z2563 u49 49) u52 52) u58 58),(R Z3973 u114 114)⟩,⟨Z645,Z1770,(R u121 Z3138 121),(R Z4088 u114 114)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1988 101),Z3521,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨Z180,Z1305,Z2373,Z3909⟩,⟨Z507,(R u96 Z1587 96),Z2700,Z3998⟩,⟨Z706,(R (R Z1839 u44 44) u52 52),(R u127 Z3245 127),Z4111⟩,⟨Z936,(R u56 Z2030 56),Z3654,Z936⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1065 85),(R (R Z2166 u108 108) u122 122),Z3762⟩,⟨Z378,(R Z1393 u123 123),(R u127 Z2416 127),Z3935⟩,⟨Z554,(R u96 Z1647 96),(R Z2855 u120 120),Z4041⟩,⟨Z775,(R u101 Z1894 101),Z3325,Z4138⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1130 21),(R u101 Z2307 101),Z3832⟩,⟨(R u65 Z446 65),(R u85 Z1487 85),(R Z2459 u64 64),Z3955⟩,⟨Z593,(R u101 (R u65 Z1704 65) 101),(R u59 (R u57 Z3013 57) 59),Z4060⟩,⟨(R u96 Z811 96),(R u101 Z1938 101),Z3458,(R u96 Z811 96)⟩⟩,⟨⟨Z150,(R u56 (R u20 Z1195 20) 56),Z2358,Z3879⟩,⟨Z495,(R u96 Z1541 96),Z2623,Z3983⟩,⟨(R Z666 u69 69),Z1791,Z3178,Z4094⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1998 101),Z3566,(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z1314 u28 28) u58 58),Z2377,Z3916⟩,⟨Z516,(R u127 Z1595 127),(R u101 (R u85 Z2742 85) 101),(R Z4002 u114 114)⟩,⟨Z719,(R (R Z1844 u44 44) u52 52),(R u127 (R Z3262 u123 123) 127),(R (R Z4116 u42 42) u114 114)⟩,⟨Z979,Z2046,Z3661,Z979⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1073 85),Z2170,Z3776⟩,⟨Z395,(R u96 Z1426 96),(R u127 Z2424 127),Z3941⟩,⟨Z558,(R u96 Z1652 96),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4045⟩,⟨Z782,(R u101 Z1901 101),Z3341,(R Z4143 u114 114)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1156 85),(R u101 Z2317 101),Z3861⟩,⟨Z459,Z1507,(R Z2482 u108 108),Z3964⟩,⟨(R Z613 u108 108),(R Z1734 u42 42),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4080⟩,⟨(R u96 Z817 96),(R u37 Z1959 37),Z3505,(R u96 Z817 96)⟩⟩,⟨⟨(R u20 Z158 20),(R (R Z1231 u84 84) u120 120),Z2365,Z3899⟩,⟨Z499,Z1546,(R Z2642 u123 123),Z3990⟩,⟨Z671,Z1800,(R (R Z3182 u61 61) u64 64),Z4100⟩,⟨(R u20 Z896 20),Z2016,Z3579,(R u20 Z896 20)⟩⟩,⟨⟨Z287,(R Z1337 u122 122),Z2383,Z3921⟩,⟨Z520,(R u96 Z1633 96),(R u56 Z2764 56),Z4007⟩,⟨Z723,Z1860,(R u127 (R u96 Z3294 96) 127),(R Z4121 u42 42)⟩,⟨(R Z984 u84 84),Z2055,Z3668,(R Z984 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1104 85),(R (R Z2217 u108 108) u123 123),Z3783⟩,⟨Z403,(R u96 Z1433 96),(R u127 Z2428 127),Z3947⟩,⟨Z563,(R u96 Z1657 96),(R u121 Z2941 121),Z4052⟩,⟨Z790,(R u37 Z1907 37),Z3417,Z4149⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1166 85),Z2329,Z3866⟩,⟨Z471,(R u96 Z1527 96),(R Z2487 u108 108),Z3969⟩,⟨(R Z617 u108 108),Z1756,(R (R (R Z3102 u108 108) u122 122) u123 123),Z4084⟩,⟨Z821,(R u37 Z1972 37),Z3512,Z821⟩⟩,⟨⟨Z172,(R u121 Z1274 121),Z2369,Z3905⟩,⟨Z503,(R u127 (R u96 Z1583 96) 127),Z2681,Z3994⟩,⟨Z695,Z1814,(R Z3206 u122 122),(R Z4106 u114 114)⟩,⟨Z908,(R u56 Z2023 56),Z3635,Z908⟩⟩,⟨⟨Z292,Z1341,Z2391,Z3927⟩,⟨Z542,(R u96 Z1637 96),Z2799,Z4013⟩,⟨Z761,(R Z1869 u108 108),Z3302,Z4126⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R Z2063 u120 120),Z3745,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1060 85),(R u121 Z2106 121),Z3759⟩,⟨Z346,(R Z1390 u123 123),Z2413,(R Z3932 u114 114)⟩,⟨Z548,(R u96 Z1643 96),(R u127 Z2849 127),Z4038⟩,⟨Z772,(R u101 Z1890 101),Z3321,(R Z4133 u114 114)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1111 85),Z2276,Z3828⟩,⟨(R u65 Z437 65),(R u85 Z1478 85),(R (R Z2456 u44 44) u64 64),Z3952⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R u59 (R u57 Z3001 57) 59),(R Z4057 u114 114)⟩,⟨Z807,(R u101 Z1935 101),Z3437,Z4158⟩⟩,⟨⟨Z139,Z1180,(R Z2351 u42 42),Z3876⟩,⟨Z489,(R u96 Z1538 96),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3976⟩,⟨Z647,Z1773,(R u127 (R u121 Z3143 121) 127),Z4089⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1995 101),Z3524,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨Z182,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2374,(R Z3910 u114 114)⟩,⟨Z512,(R u127 (R u96 Z1588 96) 127),(R u37 (R u21 Z2710 21) 37),Z3999⟩,⟨Z707,(R Z1841 u52 52),(R u127 (R Z3258 u123 123) 127),Z4112⟩,⟨(R u20 Z941 20),(R u56 Z2031 56),Z3656,(R u20 Z941 20)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1066 85),(R (R Z2167 u108 108) u122 122),Z3763⟩,⟨Z379,(R u96 Z1421 96),Z2417,Z3937⟩,⟨Z555,(R u96 Z1648 96),(R u56 Z2875 56),(R Z4042 u114 114)⟩,⟨Z777,(R u101 Z1895 101),Z3327,Z4139⟩⟩,⟨⟨Z88,(R u21 Z1133 21),(R u101 Z2310 101),Z3854⟩,⟨(R u65 Z449 65),(R u85 Z1490 85),(R (R Z2460 u44 44) u64 64),Z3958⟩,⟨Z596,Z1712,(R u59 (R u57 Z3014 57) 59),Z4062⟩,⟨(R u96 Z813 96),(R u101 Z1939 101),Z3495,(R u96 Z813 96)⟩⟩,⟨⟨(R u20 Z151 20),(R u56 (R u20 Z1201 20) 56),Z2359,Z3881⟩,⟨Z496,(R u96 Z1542 96),Z2626,Z3984⟩,⟨(R Z668 u69 69),Z1796,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4097⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z2000 101),Z3568,(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1317,Z2379,Z3918⟩,⟨Z517,(R u127 Z1597 127),(R u101 (R u85 Z2745 85) 101),Z4003⟩,⟨Z720,Z1847,(R u127 (R Z3263 u123 123) 127),(R Z4117 u42 42)⟩,⟨Z980,Z2048,Z3663,Z980⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 (R Z1075 u69 69) 85),Z2188,Z3778⟩,⟨Z400,(R u96 Z1427 96),(R u127 Z2425 127),Z3942⟩,⟨Z559,(R u96 Z1653 96),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4047⟩,⟨Z784,(R u101 (R Z1904 u69 69) 101),Z3380,(R Z4145 u114 114)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1157 85),(R u101 Z2320 101),Z3862⟩,⟨Z460,Z1510,(R Z2484 u108 108),Z3965⟩,⟨(R Z614 u108 108),(R Z1737 u42 42),Z3096,(R Z4081 u42 42)⟩,⟨Z818,(R u37 Z1961 37),Z3506,Z818⟩⟩,⟨⟨Z159,(R u121 Z1265 121),Z2366,Z3901⟩,⟨Z500,Z1553,(R Z2644 u123 123),Z3991⟩,⟨Z688,Z1801,(R (R Z3183 u58 58) u61 61),(R Z4103 u42 42)⟩,⟨(R u20 Z898 20),(R u56 Z2017 56),Z3613,(R u20 Z898 20)⟩⟩,⟨⟨Z288,(R Z1338 u122 122),Z2386,Z3923⟩,⟨Z521,(R u96 Z1634 96),(R u56 Z2767 56),Z4008⟩,⟨Z724,(R Z1865 u108 108),(R u127 Z3296 127),(R Z4122 u42 42)⟩,⟨(R Z985 u84 84),(R Z2058 u120 120),Z3670,(R Z985 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1106 85),(R (R Z2219 u108 108) u123 123),Z3820⟩,⟨Z404,Z1436,Z2430,Z3948⟩,⟨Z565,(R u96 Z1658 96),(R u121 Z2942 121),Z4053⟩,⟨Z792,(R u37 Z1910 37),Z3432,Z4151⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1167 85),Z2332,Z3868⟩,⟨Z473,(R u96 Z1529 96),(R Z2537 u114 114),(R Z3970 u42 42)⟩,⟨Z618,(R Z1761 u114 114),(R (R Z3104 u108 108) u122 122),Z4085⟩,⟨(R u96 Z822 96),(R u101 Z1985 101),Z3514,(R u96 Z822 96)⟩⟩,⟨⟨Z174,(R u121 Z1277 121),Z2370,Z3906⟩,⟨Z504,(R u96 Z1584 96),(R (R (R Z2695 u84 84) u114 114) u120 120),(R Z3995 u42 42)⟩,⟨Z702,Z1815,(R Z3207 u122 122),Z4107⟩,⟨Z926,(R u56 Z2025 56),Z3645,Z926⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1362 u25 25) u28 28),(R Z2408 u63 63),Z3928⟩,⟨Z544,(R u96 Z1638 96),(R (R Z2801 u114 114) u120 120),Z4014⟩,⟨Z762,(R Z1870 u108 108),(R u96 Z3303 96),Z4127⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u121 Z2093 121),Z3746,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
