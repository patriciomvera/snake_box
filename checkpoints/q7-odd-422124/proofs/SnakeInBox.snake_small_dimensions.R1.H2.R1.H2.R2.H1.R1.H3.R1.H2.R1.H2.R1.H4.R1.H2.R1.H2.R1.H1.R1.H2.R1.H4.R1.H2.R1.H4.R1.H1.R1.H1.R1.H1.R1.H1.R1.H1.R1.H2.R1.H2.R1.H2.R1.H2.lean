import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2742574 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 7121298999747529801888) (lf 3490139) (lf 9518817198302440767492)) (node (lf 10537345173) (lf 6510223377) (lf 10469531676) (lf 10537345173)) (node (lf 1351843) (lf 1153045214564942032) (lf 12885737536) (lf 1351843)) (node (lf 3691405331) (lf 139104060407996) (lf 3691405331) (lf 3691405331))) (node (node (lf 13221568645) (lf 13490495621) (lf 3408241) (lf 13221568645)) (node (lf 87421443301523) (lf 6376054855) (lf 12080021539) (lf 87421443301523)) (node (lf 162730942447652) (lf 909419) (lf 16912449603) (lf 162730942447652)) (node (lf 106115288703129) (lf 3482023) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 1677860873) (lf 12175328519692063703106) (lf 3539325) (lf 1677860873)) (node (lf 981886983952629915) (lf 1810525) (lf 983075) (lf 981886983952629915)) (node (lf 15906250925) (lf 16040714415) (lf 15033204832) (lf 15906250925)) (node (lf 33538661785629) (lf 3162411) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 7674566190327676371080) (lf 13758931085) (lf 105563317338136) (lf 7674566190327676371080)) (node (lf 88521357631641) (lf 139103322218653) (lf 12885426230) (lf 88521357631641)) (node (lf 4362477615) (lf 8389566565) (lf 4362477615) (lf 4362477615)) (node (lf 35738356244535) (lf 3473729) (lf 35738356244535) (lf 35738356244535)))) (node (node (node (lf 1597573) (lf 9445602263833815416992) (lf 3539297) (lf 1597573)) (node (lf 99516339626117) (lf 123709085556937) (lf 10469802012) (lf 99516339626117)) (node (lf 3557072901) (lf 1153045214430625952) (lf 138551351017536) (lf 3557072901)) (node (lf 11363716799950764785684) (lf 17249050817) (lf 11363716799950764785684) (lf 11363716799950764785684))) (node (node (lf 1105927) (lf 56630687883271) (lf 3252619) (lf 1105927)) (node (lf 10330320810210796666888) (lf 8120967255) (lf 12886237248) (lf 10330320810210796666888)) (node (lf 10994736881380318609442) (lf 1941613) (lf 13422592072) (lf 10994736881380318609442)) (node (lf 12685107355) (lf 3326217) (lf 12685107355) (lf 12685107355))) (node (node (lf 110510650499207) (lf 1925327) (lf 98965710602256) (lf 110510650499207)) (node (lf 8191210140627843072142) (lf 53332555702301) (lf 105565196386356) (lf 8191210140627843072142)) (node (lf 15906349229) (lf 202317522370608) (lf 15033368672) (lf 15906349229)) (node (lf 106115557187765) (lf 3391789) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 82814444134824463330082835) (lf 5436465223) (lf 10201251864) (lf 82814444134824463330082835)) (node (lf 123705863954585) (lf 53332690001951) (lf 704566) (lf 123705863954585)) (node (lf 4362477585) (lf 8389615707) (lf 4362477585) (lf 4362477585)) (node (lf 34638307647519) (lf 3227973) (lf 34638307647519) (lf 34638307647519)))) (node (node (node (lf 1335443) (lf 680003) (lf 3457381) (lf 1335443)) (node (lf 30238650343447) (lf 941365585509941392) (lf 10940039198) (lf 30238650343447)) (node (lf 94569074278532) (lf 13134604257418382426148) (lf 1597526) (lf 94569074278532)) (node (lf 103366442524820) (lf 3187075) (lf 103366442524820) (lf 103366442524820))) (node (node (lf 4764917767) (lf 113263053914246) (lf 3449251) (lf 4764917767)) (node (lf 828750302635278484) (lf 8120885273) (lf 704547) (lf 828750302635278484)) (node (lf 1925295) (lf 8389501005) (lf 138551887888456) (lf 1925295)) (node (lf 33539064504349) (lf 3473689) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 110511187435657) (lf 6241787981) (lf 9664659472) (lf 110511187435657)) (node (lf 35736342749209) (lf 139103322218715) (lf 12080300084) (lf 35736342749209)) (node (lf 7449468967) (lf 958515) (lf 983140) (lf 7449468967)) (node (lf 139101174472885) (lf 3522869) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 15944596496403) (lf 14966989007) (lf 10201423896) (lf 15944596496403)) (node (lf 106113677861009) (lf 123710025195679) (lf 983094) (lf 106113677861009)) (node (lf 106114751783057) (lf 14020088513050675347548) (lf 106114751783057) (lf 106114751783057)) (node (lf 1581121) (lf 3342663) (lf 1581121) (lf 1581121)))) (node (node (node (lf 2483101701) (lf 1613893) (lf 3457383) (lf 2483101701)) (node (lf 30238650327047) (lf 1802388) (lf 10604019742) (lf 30238650327047)) (node (lf 6912663591) (lf 1612349146651181094) (lf 1597540) (lf 6912663591)) (node (lf 1396149973036711974) (lf 3293443) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 7305658333200028598407) (lf 936859236700815496) (lf 3391869) (lf 7305658333200028598407)) (node (lf 50029859676187) (lf 104576584825608357357961242) (lf 819235) (lf 50029859676187)) (node (lf 4094042157) (lf 1957999) (lf 876630) (lf 4094042157)) (node (lf 68723839311925) (lf 3408169) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 87420906365063) (lf 14832771277) (lf 10200834072) (lf 87420906365063)) (node (lf 53328528777233) (lf 15101305037) (lf 12080472116) (lf 53328528777233)) (node (lf 16040452239) (lf 679987) (lf 983147) (lf 16040452239)) (node (lf 139100905971869) (lf 3350935) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 10268876947) (lf 1712209) (lf 86871887822876) (lf 10268876947)) (node (lf 303139) (lf 14967070879) (lf 109964048269376) (lf 303139)) (node (lf 3691421747) (lf 14020088509751603462204) (lf 3691421747) (lf 3691421747)) (node (lf 1441187619047604256) (lf 3342667) (lf 1441187619047604256) (lf 1441187619047604256))))) (node (node (node (node (lf 1106053) (lf 9445602264933595545760) (lf 3318163) (lf 1106053)) (node (lf 99516071190661) (lf 101553310987325458780586000) (lf 109961632350236) (lf 99516071190661)) (node (lf 1351717) (lf 1013431976714698912) (lf 12885778496) (lf 1351717)) (node (lf 1482805) (lf 1153060608667254972) (lf 1482805) (lf 1482805))) (node (node (lf 11074117765) (lf 918844288368394372) (lf 3457393) (lf 11074117765)) (node (lf 87421443301511) (lf 5839052823) (lf 12080930868) (lf 87421443301511)) (node (lf 162730271342600) (lf 1007723) (lf 16913031292) (lf 162730271342600)) (node (lf 12886417588) (lf 3547567) (lf 12886417588) (lf 12886417588))) (node (node (lf 4899086345) (lf 1679555) (lf 3383707) (lf 4899086345)) (node (lf 981886983818403986) (lf 68725987057755) (lf 1335416) (lf 981886983818403986)) (node (lf 12684992677) (lf 131407344681134) (lf 15033221216) (lf 12684992677)) (node (lf 68723570810925) (lf 3244331) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 1204243) (lf 15906611405) (lf 10201096216) (lf 1204243)) (node (lf 123705863954589) (lf 16980353229) (lf 548918) (lf 123705863954589)) (node (lf 4362477613) (lf 8389566517) (lf 4362477613) (lf 4362477613)) (node (lf 35738356211759) (lf 3522881) (lf 35738356211759) (lf 35738356211759)))) (node (node (node (lf 1204359) (lf 1597507) (lf 3375461) (lf 1204359)) (node (lf 12147990677) (lf 114912724066449) (lf 15771861020) (lf 12147990677)) (node (lf 6778429477) (lf 6913040483) (lf 13422362691) (lf 6778429477)) (node (lf 11363716796102272647188) (lf 17248821441) (lf 11363716796102272647188) (lf 11363716796102272647188))) (node (node (lf 2617319431) (lf 98530627489893313900199942) (lf 3375481) (lf 2617319431)) (node (lf 101715094462601) (lf 6510272537) (lf 1335363) (lf 101715094462601)) (node (lf 1433773) (lf 8389501029) (lf 13422608456) (lf 1433773)) (node (lf 1548349) (lf 3358995) (lf 1548349) (lf 1548349))) (node (node (lf 110511187370119) (lf 1794243) (lf 13087408144) (lf 110511187370119)) (node (lf 1318945) (lf 68725987057693) (lf 12080144436) (lf 1318945)) (node (lf 3288719399) (lf 202317522141232) (lf 138553498501216) (lf 3288719399)) (node (lf 139101174472891) (lf 3375413) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 10403094675) (lf 7449747535) (lf 123155503644696) (lf 10403094675)) (node (lf 123708011454623) (lf 52232909938719) (lf 15033172022) (lf 123708011454623)) (node (lf 532529) (lf 8389615675) (lf 532529) (lf 532529)) (node (lf 12953575611) (lf 3293509) (lf 12953575611) (lf 12953575611)))) (node (node (node (lf 1597587) (lf 811075) (lf 3539301) (lf 1597587)) (node (lf 47830836387863) (lf 6107619411) (lf 10603749406) (lf 47830836387863)) (node (lf 1368103) (lf 13134604253569890156580) (lf 15033172035) (lf 1368103)) (node (lf 101167217803412) (lf 3227907) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 10134560903) (lf 1646665) (lf 3473785) (lf 10134560903)) (node (lf 828750302635278472) (lf 8120967241) (lf 1335382) (lf 828750302635278472)) (node (lf 1532067) (lf 8389500973) (lf 15033172054) (lf 1532067)) (node (lf 68723570860085) (lf 3522841) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 900799099506311300) (lf 6241755205) (lf 138548129792016) (lf 900799099506311300)) (node (lf 53330676293663) (lf 123709890977949) (lf 123157382692916) (lf 53330676293663)) (node (lf 7449600047) (lf 1007715) (lf 16912449636) (lf 7449600047)) (node (lf 106115557073053) (lf 3359031) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 29139004465171) (lf 16040730831) (lf 15771828248) (lf 29139004465171)) (node (lf 123705863905425) (lf 15101321423) (lf 16912449590) (lf 123705863905425)) (node (lf 106114751766673) (lf 14020088513050675347516) (lf 106114751766673) (lf 106114751766673)) (node (lf 11806208975238779502624) (lf 3162443) (lf 11806208975238779502624) (lf 11806208975238779502624)))) (node (node (node (lf 2483200005) (lf 55530505183301) (lf 3539303) (lf 2483200005)) (node (lf 47832447049751) (lf 1605780) (lf 15771877406) (lf 47832447049751)) (node (lf 6912532487) (lf 1612345298024710182) (lf 1925187) (lf 6912532487)) (node (lf 1396149973036711958) (lf 3326211) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 1122313) (lf 110514207752328) (lf 3416479) (lf 1122313)) (node (lf 120407194837147) (lf 14832853147) (lf 1335396) (lf 120407194837147)) (node (lf 7315267629) (lf 7449927759) (lf 1925206) (lf 7315267629)) (node (lf 35738221912093) (lf 3424553) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 113810124972175) (lf 15906513101) (lf 10939990040) (lf 113810124972175)) (node (lf 53330676293661) (lf 16980386013) (lf 15772057652) (lf 53330676293661)) (node (lf 1450033) (lf 8389599349) (lf 1925240) (lf 1450033)) (node (lf 7084401006900703232156) (lf 3375425) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 12147925139) (lf 5436448785) (lf 98966515908636) (lf 12147925139)) (node (lf 319523) (lf 14966972575) (lf 12885606464) (lf 319523)) (node (lf 3959857203) (lf 140754468831452) (lf 3959857203) (lf 3959857203)) (node (lf 1441187618913386528) (lf 3293521) (lf 1441187618913386528) (lf 1441187618913386528))))) (node (node (node (node (lf 1204357) (lf 9445602264933595480224) (lf 3408225) (lf 1204357)) (node (lf 10268876933) (lf 123709085573321) (lf 10469687324) (lf 10268876933)) (node (lf 3557138469) (lf 1153045214564941984) (lf 15772155968) (lf 3557138469)) (node (lf 11363464594523139899412) (lf 140753462083774) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 13221601413) (lf 1630279) (lf 3482023) (lf 13221601413)) (node (lf 86871553228934) (lf 12617996332616565440534) (lf 1335350) (lf 86871553228934)) (node (lf 162730942447624) (lf 1941739) (lf 13422477384) (lf 162730942447624)) (node (lf 12886417560) (lf 3383707) (lf 12886417560) (lf 12886417560))) (node (node (lf 79791760533807327459983364) (lf 1794253) (lf 83572547584016) (lf 79791760533807327459983364)) (node (lf 8117414157133615890572) (lf 53332555816989) (lf 16912449571) (lf 8117414157133615890572)) (node (lf 11611185293) (lf 7449976881) (lf 15033262176) (lf 11611185293)) (node (lf 68723570810909) (lf 3309867) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 1543675923) (lf 15906480269) (lf 13087473688) (lf 1543675923)) (node (lf 88521357598865) (lf 16980353181) (lf 1597494) (lf 88521357598865)) (node (lf 401453) (lf 7852564533) (lf 401453) (lf 401453)) (node (lf 35738356211743) (lf 3547567) (lf 35738356211743) (lf 35738356211743)))) (node (node (node (lf 1335431) (lf 565315) (lf 3391845) (lf 1335431)) (node (lf 12147925125) (lf 123709085556881) (lf 10469965852) (lf 12147925125)) (node (lf 6778298373) (lf 59930162274341) (lf 13423370312) (lf 6778298373)) (node (lf 11363716799950764670996) (lf 141304224555201) (lf 11363716799950764670996) (lf 11363716799950764670996))) (node (node (lf 4764803079) (lf 98531217785703672605851654) (lf 3408249) (lf 4764803079)) (node (lf 6789122479188201341064) (lf 8120885321) (lf 1597603) (lf 6789122479188201341064)) (node (lf 1417379) (lf 7315693645) (lf 15772221512) (lf 1417379)) (node (lf 35738222026781) (lf 3277079) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 84122371432581) (lf 1053962173398220994) (lf 9664380944) (lf 84122371432581)) (node (lf 35736342749213) (lf 68725718491165) (lf 13087703092) (lf 35736342749213)) (node (lf 4228259887) (lf 202317387923504) (lf 835684) (lf 4228259887)) (node (lf 106115557138605) (lf 3391797) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 10403111059) (lf 7449731143) (lf 10201366552) (lf 10403111059)) (node (lf 123705863938201) (lf 52232641437727) (lf 819254) (lf 123705863938201)) (node (lf 401425) (lf 2072701) (lf 401425) (lf 401425)) (node (lf 12953575599) (lf 3342661) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 873787397950718084) (lf 1614019) (lf 3359079) (lf 873787397950718084)) (node (lf 47832447000599) (lf 5839151123) (lf 10603905054) (lf 47832447000599)) (node (lf 3691372583) (lf 13134604257418382180388) (lf 15033983072) (lf 3691372583)) (node (lf 103366241058964) (lf 3252619) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 13355786375) (lf 5436416009) (lf 3539321) (lf 13355786375)) (node (lf 828750302635262088) (lf 8120967193) (lf 15033172003) (lf 828750302635262088)) (node (lf 1925307) (lf 68726792429645) (lf 819286) (lf 1925307)) (node (lf 68723570860061) (lf 3178789) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 24740957921293) (lf 7315497029) (lf 85772107743256) (lf 24740957921293)) (node (lf 35736342732825) (lf 16980353243) (lf 12080414772) (lf 35736342732825)) (node (lf 12819243183) (lf 1007667) (lf 1925222) (lf 12819243183)) (node (lf 139101174472877) (lf 3473719) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 29139004497941) (lf 14966972615) (lf 10201530392) (lf 29139004497941)) (node (lf 123708011454617) (lf 123710025097375) (lf 12885450816) (lf 123708011454617)) (node (lf 105564995961004) (lf 14020088513050675216444) (lf 105564995961004) (lf 105564995961004)) (node (lf 1441187619047702576) (lf 3244363) (lf 1441187619047702576) (lf 1441187619047702576)))) (node (node (node (lf 4630683653) (lf 11953832472922519257092) (lf 3285391) (lf 4630683653)) (node (lf 47832446984199) (lf 14765555860) (lf 10604183582) (lf 47832446984199)) (node (lf 56628540203047) (lf 1612349146650951718) (lf 983107) (lf 56628540203047)) (node (lf 1396146124410372118) (lf 3350935) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 1140924423) (lf 114362699792520) (lf 3441021) (lf 1140924423)) (node (lf 837756402579759250) (lf 14967070875) (lf 1335398) (lf 837756402579759250)) (node (lf 90673421238059478307602444) (lf 7449927727) (lf 983126) (lf 90673421238059478307602444)) (node (lf 68723839311917) (lf 3457321) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 113810124955783) (lf 14832738501) (lf 98966247473176) (lf 113810124955783)) (node (lf 53330676293657) (lf 15101304989) (lf 12080578612) (lf 53330676293657)) (node (lf 4362477615) (lf 8121131109) (lf 16913358972) (lf 4362477615)) (node (lf 9298023808194401632412) (lf 3408193) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 86321931657349) (lf 6510223433) (lf 10469425180) (lf 86321931657349)) (node (lf 417827) (lf 1843297) (lf 123158187999296) (lf 417827)) (node (lf 3557187603) (lf 140754468831420) (lf 3557187603) (lf 3557187603)) (node (lf 106115557105825) (lf 3359063) (lf 106115557105825) (lf 106115557105825))))) (node (node (node (node (lf 1335429) (lf 9445602264933327044768) (lf 3514795) (lf 1335429)) (node (lf 12147957909) (lf 123709085573265) (lf 123155772080156) (lf 12147957909)) (node (lf 6778363941) (lf 1153045214564843680) (lf 12885884992) (lf 6778363941)) (node (lf 11363716799950764785700) (lf 17249050849) (lf 11363716799950764785700) (lf 11363716799950764785700))) (node (node (lf 13221666949) (lf 56630687899719) (lf 3539313) (lf 13221666949)) (node (lf 1253401) (lf 6510272585) (lf 12885426211) (lf 1253401)) (node (lf 162730942431240) (lf 1958123) (lf 123158724870216) (lf 162730942431240)) (node (lf 4228358203) (lf 3178761) (lf 4228358203) (lf 4228358203))) (node (node (lf 84122371432583) (lf 1695939) (lf 10939924496) (lf 84122371432583)) (node (lf 8191210140627843104910) (lf 68725718605853) (lf 16912769148) (lf 8191210140627843104910)) (node (lf 15906218149) (lf 202317522370640) (lf 15772418144) (lf 15906218149)) (node (lf 68723570745373) (lf 3326251) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 3422724115) (lf 1695823) (lf 109961363914776) (lf 3422724115)) (node (lf 106113677910169) (lf 1826911) (lf 13422362678) (lf 106113677910169)) (node (lf 4362477613) (lf 25233924212) (lf 4362477613) (lf 4362477613)) (node (lf 34638576148511) (lf 3178821) (lf 34638576148511) (lf 34638576148511)))) (node (node (node (lf 1597575) (lf 581699) (lf 3424613) (lf 1597575)) (node (lf 1237015) (lf 123709085524113) (lf 138548935098396) (lf 1237015)) (node (lf 88255274414894044026257412) (lf 13134604257418382426180) (lf 704579) (lf 88255274414894044026257412)) (node (lf 103366442524836) (lf 3162371) (lf 103366442524836) (lf 103366442524836))) (node (node (lf 2617434119) (lf 113812943986823) (lf 3424633) (lf 2617434119)) (node (lf 720660063086346376) (lf 5839069209) (lf 13423108168) (lf 720660063086346376)) (node (lf 1925293) (lf 7315693613) (lf 13422755912) (lf 1925293)) (node (lf 68723839311931) (lf 3375385) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 110511187370117) (lf 5436448837) (lf 123154966773776) (lf 110511187370117)) (node (lf 18144022437905) (lf 15101305051) (lf 109963242962996) (lf 18144022437905)) (node (lf 7449485359) (lf 1007733) (lf 1925220) (lf 7449485359)) (node (lf 106115557138589) (lf 3473717) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 1220629) (lf 14027448519) (lf 10201382936) (lf 1220629)) (node (lf 123708011454621) (lf 15101321435) (lf 1925174) (lf 123708011454621)) (node (lf 4362477585) (lf 68726792364093) (lf 4362477585) (lf 4362477585)) (node (lf 12953575583) (lf 3293511) (lf 12953575583) (lf 12953575583)))) (node (node (node (lf 1409359877) (lf 1630403) (lf 3408231) (lf 1409359877)) (node (lf 47832446984211) (lf 1802436) (lf 123155906297886) (lf 47832446984211)) (node (lf 3691307015) (lf 1612349146651181126) (lf 819267) (lf 3691307015)) (node (lf 846777897163456660) (lf 3260675) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 13355835527) (lf 114362699792580) (lf 3187075) (lf 13355835527)) (node (lf 17044376608787) (lf 8120770585) (lf 15033720928) (lf 17044376608787)) (node (lf 1053944579064430754) (lf 130307833036972) (lf 835670) (lf 1053944579064430754)) (node (lf 35738221977629) (lf 3375401) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 918828892453707908) (lf 14027432133) (lf 86871619387416) (lf 918828892453707908)) (node (lf 35736342732817) (lf 14832853149) (lf 12080431156) (lf 35736342732817)) (node (lf 16040468655) (lf 811059) (lf 983142) (lf 16040468655)) (node (lf 139101174472861) (lf 3522871) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 29139004465157) (lf 16040714383) (lf 138548666662936) (lf 29139004465157)) (node (lf 123708011454609) (lf 15101321375) (lf 13087801408) (lf 123708011454609)) (node (lf 97318457409680) (lf 14020088513050138345532) (lf 97318457409680) (lf 97318457409680)) (node (lf 1441187619047702560) (lf 3293515) (lf 1441187619047702560) (lf 1441187619047702560)))) (node (node (node (lf 4630814725) (lf 13758963909) (lf 3342703) (lf 4630814725)) (node (lf 84023517438318590189256710) (lf 14765555860) (lf 138549069316126) (lf 84023517438318590189256710)) (node (lf 3288653861) (lf 893035) (lf 1597560) (lf 3288653861)) (node (lf 1396149973036613654) (lf 3416479) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 1677795333) (lf 114362699776136) (lf 3506557) (lf 1677795333)) (node (lf 981871590655615122) (lf 122060556427418) (lf 1925283) (lf 981871590655615122)) (node (lf 11879686309) (lf 13503516619794991923246) (lf 16912449622) (lf 11879686309)) (node (lf 68723839311901) (lf 3522857) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 1187857) (lf 15906480325) (lf 10200989720) (lf 1187857)) (node (lf 53330676293649) (lf 139103322218701) (lf 138550545711156) (lf 53330676293649)) (node (lf 401455) (lf 8121131061) (lf 16912449656) (lf 401455)) (node (lf 1564735) (lf 3440961) (lf 1564735) (lf 1564735))) (node (node (lf 99516339658901) (lf 5436416017) (lf 105563585773596) (lf 99516339658901)) (node (lf 811043) (lf 12986944728738600452128) (lf 12885721152) (lf 811043)) (node (lf 3959873587) (lf 140754468700348) (lf 3959873587) (lf 3959873587)) (node (lf 141300197728417) (lf 3539287) (lf 141300197728417) (lf 141300197728417))))))
set_option maxRecDepth 65536 in
private def p2742574 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158606681e503ed 0x158e27482a909d5 0x15960f581ed026d 0x10322b3c38b0611) (w 0x6840c8440d8876 0xff22b5c1cf0ad3 0xd5c0ce43fd8886 0x110c1e9456d8636)) (q (w 0x15c621d84388adf 0x26c2b9c1790335 0x234110829a8aeb 0x15e61c4837e8aef) (w 0x141a2bdc0870531 0x15f62a4849d01d6 0x125a2bfc43b07b9 0x15e22c0c0f501ce))) (q (q (w 0xe2c182458383a2 0x157c1c485068b0b 0x16262bf83cc8b0f 0xdfa2c5c21f052d) (w 0x15bc1ed458d870e 0x1646043847a8b1f 0x6622c9c21f053d 0x5e40c543d387a6)) (q (w 0x6341a881848b2b 0xf1420183f6830b 0x81a0c6c1290482 0xf1a2cbc0e703de) (w 0x10b21e3c129073a 0xc4a2ccc3cd0876 0x7641bf459b86ae 0x1646040859083b3)))) (q (q (q (w 0xf322cec13f026d 0x147c00a459f8876 0xb940ec451f8986 0x134c07a84c883b3) (w 0x14cc07a84fa8b43 0x3b407084968b47 0xe0e19483828b4b 0xf7c217c431085d)) (q (w 0x110c20a45a786ce 0x4a22d4c40b082b 0xb6c2c643c5878a 0x3a417b83068b57) (w 0x16be15d83048b5b 0x108c1b383a10865 0x16c602880ae8743 0x7ea2d9c16b03f5))) (q (q (w 0x36417f45b58196 0xbfe1ee85b281b3 0x4821cfc439073e 0x15fc21c45b782d6) (w 0xf3421d83b88873 0x1f603e80b4879b 0xffa2bfc32b06e5 0xffe1eb82a50746)) (q (w 0xe4a2dcc10b08d9 0x16ee00083c30852 0x61a1ddc4310775 0xd4c18845bd82f2) (w 0x17060bc81988b7f 0xe6a2e1c10b0625 0x42c090439b873a 0x6242c481f6873b))))) (q (q (q (q (w 0xece1d183b28b13 0xe4e1ca83930001 0x14a21cac3a507a5 0xe8c1df43a58656) (w 0xf4e1d183d6877f 0x4a21e8c3a307a1 0xf0c09443d78b76 0x16ee1a9830e8787)) (q (w 0x4da1fac3f50481 0x10e41bc45c58392 0x108e21284228b8f 0xbe617c80bb057d) (w 0x109a2e4c16b0739 0xe8e1f1834d0746 0x22e5c1430321 0xef21c7c391071e))) (q (q (w 0x7940cf4391884a 0x17360bc819c877b 0x6222e7c35506e9 0xcac1b845d186aa) (w 0x17160e685c48ba7 0x17560fc858f033d 0x4822ebc219053d 0xd5c18845d9877e)) (q (w 0x17122eec18b0bb7 0x177e103820302e2 0x80c10481730ac9 0x82409f81968bc3) (w 0x7442ae85c4827f 0x179614483088bc7 0x10c420745e785be 0x10662128418881f)))) (q (q (q (w 0x64c0c881430221 0x1f6027807c8287 0xa7a208c4250821 0x5542ce44258582) (w 0x10c6043829a82ab 0x11421cdc39b0001 0xc2c18c459d82da 0x172e2e581928bd3)) (q (w 0x17ae00280030149 0x3121f1c3e507c5 0xc2c18d43e58046 0x11122f7c2270bdb) (w 0xabc29745f182da 0x17ce16d8298855f 0x72e0ea81cb026d 0x11f20eac0210535))) (q (q (w 0x120a23ec4f3037e 0x15ea241c531037e 0x51408845f585b6 0x8c2011c1010046) (w 0xc9c1a14217842e 0x88e10a82228463 0x44219bc325066d 0x4040aa41118202)) (q (w 0x1fe03f856a82ab 0x8b2115c20f0455 0x83410e422d841e 0xcfe190833e843b) (w 0x1652087c0f9021d 0xd942e1434386be 0xef604d83bc8ad7 0x21ccc3990001)))))) (q (q (q (q (q (w 0xeac0344001872e 0x4a61e0812880d3 0x90209ec3c90279 0xfdc120439787e6) (w 0x9061fc82408757 0x1a215cc4010571 0x10ec09e40698886 0xae620382b8827b)) (q (w 0xe5a094c4370251 0x10a41f44397886e 0x620e80008783 0xfba1e4c40307d5) (w 0x100c1fd43e98806 0xe66201839887d7 0xea21d5c4030755 0x91c00a43a987b2))) (q (q (w 0x85610a8014848f 0x52105c20b0029 0x92c00a42438486 0xf6628c80148497) (w 0x521f7c50d0029 0x148c00a43f389ee 0xfe6288801487ef 0x521fdc4e50029)) (q (w 0x145400a440188ca 0x101e26680148807 0x93200ac44b0029 0x12b412640138026) (w 0x26004824c883b 0x1072007c00f0499 0x12ac105424d897e 0xf6625d83d88417)))) (q (q (q (w 0xfca1f7c4af07dd 0x131c1fb43f38952 0xfe625983f887ef 0x10021fdc4a507f5) (w 0x12dc201440188b6 0x101e25184068807 0x177200ac4470029 0x169c0fd441d8216)) (q (w 0x15d42c781f28853 0x42c18a41f383ca 0x42c2cd8186886f 0x6dc0dc848e8877) (w 0x167c206843a8887 0x4c28f443b86ca 0x111e2ad8009001e 0x103c225c5db030d))) (q (q (w 0xdcc220843d07a2 0x103e1b1810b0656 0x10f60f2809b0335 0xdfa220c3610afd) (w 0x622232c3370292 0x12960bc83670b32 0x12a617682eb0755 0x11ea255c5a70ac1)) (q (w 0xdea256c1b9037e 0xd742a9446588ca 0x135225dc35b095f 0x119225fc35d06be) (w 0xb6c1bd829704be 0x1a605b8068899b 0xc4205bc1b703e5 0x61c1a983cf0822))))) (q (q (q (q (w 0xcac0858365081e 0x8720f9c40f06aa 0x8c06243e787ce 0xd4c1b84023832e) (w 0xd8420685710622 0x98c0a38336881f 0xdf41bf818f09cb 0x5cc0b88136831f)) (q (w 0x5c608c85e8826f 0x5ce18f83210691 0x3ee07d80f90241 0x65227bc3910865) (w 0x22c14c450d8206 0x15e13080568a23 0xc2c28ac1190635 0x148e171858a8a33))) (q (q (w 0xfca2bfc2b50a79 0x1656004800f0026 0x12e22ccc1170339 0x3fe07c80ff0622) (w 0x88a2cdc32b061d 0x31414e8261004a 0xe241be40258116 0x169e00e831484c3)) (q (w 0x7410e839b07d9 0x5340cc439b841a 0x93c2dd837087db 0xc418d4335866a) (w 0x53c0a585e88bb7 0x53e20884328297 0xc3a017c02f0bb5 0x4342d345db8616)))) (q (q (q (w 0x16ee2dd83728b4f 0x49a00dc01b0245 0x49a01fc10d007e 0x131c2f1410d89ee) (w 0x14142ca44f783a2 0x5740b183c48b2b 0x2400783f882bb 0x50a2eec53b0026)) (q (w 0xc6a0a1c57700f6 0x464185817104da 0xa6c12e82228637 0x16002807b0532) (w 0x66a111c395076d 0xdc212ec3db0ade 0x171c0fd439586d2 0x17522bbc1bd0666))) (q (q (w 0x46409045c78232 0x178e0dc83728bab 0x85a2fbc285060d 0x20c05a427584ea) (w 0x73409f404f809e 0x2d209fc38b0aca 0xa041a645f9809a 0x2ce05180b28bf7)) (q (w 0x2d22fec04701ca 0x442019c0b10066 0x9f41a645cb8b96 0x75c172857884fb) (w 0xc2c1b0859a8bff 0x1806081840e8b37 0x7ca301c30b0621 0x9c14c46058372))))))) (q (q (q (q (q (q (w 0x1ac1054027852e 0xaec01382990c0f 0xaee0428606804f 0xc3e1b3814f061d) (w 0xcac109820d06ba 0x1474304c5170c0f 0x144c154850e8c17 0x183e30485208c1b)) (q (w 0x2fe07680e9017d 0x184615685930a15 0x17cc305c60b0a41 0x2c2035c0bf00d6) (w 0x82c2bd806d0346 0x2fe15d829f0442 0x143c05f82ad0a15 0x1ae013860d00d6))) (q (q (w 0x82a05fc2f30709 0x183a105c0130012 0x1834035860f85b6 0x6a40e780c280d7) (w 0x18360d082bb0322 0x6a406080e70161 0x1834036819100fe 0x170a036c2bb0342)) (q (w 0x1fe1af8213041a 0x1034060c42d06cd 0x132c1af851700fe 0x9e035802700da) (w 0x1ae23182b10a1d 0x17642094027804e 0x64607285b080db 0x15d2109c25d03ed)))) (q (q (q (w 0x143c0f2809b07fe 0x84410782f70926 0x9c28e420f85ce 0x79406981f8804f) (w 0x5e41b181888423 0x143c154851c8577 0x16c6158846287ff 0x6a40a481db0af6)) (q (w 0x7c416d837f06f6 0xffc289851d070e 0xaf407583048293 0xdfc0d480c3017a) (w 0xb6c0a484f5071a 0x9c00583ff0a26 0xb8404082988017 0x16c41ff85130016))) (q (q (w 0xc12005c50f0a3a 0x10f2013c38d01ea 0x124c24085610b1e 0x68a05ec0e901da) (w 0x2c30540c38306 0x5260bc81888017 0x7da0c4c2bd0b5d 0x143a0d1c1e501a2)) (q (w 0x3c10541a9855a 0x10ac1b341db8a36 0xaf617a83028417 0x145c30385f30a41) (w 0xb84043806a85c3 0x6a60d4850a85c3 0x9ce13882730709 0x12aa0d4c2850351))))) (q (q (q (q (w 0x120427a8493036e 0xd7c07680f501d2 0x6a4181806b0996 0x1792035c2f30c1e) (w 0x13d40ed838b01ea 0x142c231820f05de 0x132c30782ad0562 0x143c27182e100d6)) (q (w 0x83e12b82968353 0x2f20edc2bf03b5 0xc0c24084f5036e 0x118c1448081004e) (w 0xab415886110a16 0x76c287860f02f2 0x1ac0d486090a42 0xb84265860f0016))) (q (q (w 0x964107400b89c6 0x2e005851c804f 0x144a035c16b0695 0x143c28e800b0552) (w 0xb6c1c3837a8017 0x6a60438192817b 0x76e1428289001d 0x1662107c2d90b15)) (q (w 0xf141cc8297813a 0x56413b823085c3 0x8c6134822c82b3 0x3ea134c3db03e9) (w 0xd9c21a83bf02d6 0x9de207842c81f7 0x12c21a5c0cd03ed 0x13042fa84590562)))) (q (q (q (w 0x12d415484b087b7 0xe021edc4c107b6 0x3fa1c0c3290356 0x12e41958367029e) (w 0xf6c262814f86b6 0xec05a43db8982 0x53e0a784c087ff 0x175a1c1c1ab0705)) (q (w 0xaa425a445980de 0x120615484c088c7 0xdfa138c2710611 0x3fa249c2db0356) (w 0x12841af837b0652 0xf3c20882db07b6 0x120425a8493030e 0x53c26280f901fa))) (q (q (w 0xf6c25084c106be 0x12841af80fa81f3 0x13141c684a707b6 0x118c07c84c1029e) (w 0x10da07cc4b10982 0x33405b40fb86ca 0x3f60088142816f 0x107207fc3870999)) (q (w 0xd842dd414386ca 0xcd61b08334829f 0x12921edc1670aed 0x94419a441186be) (w 0x1076185856a866b 0x69c032802f07ad 0x4840c58187029a 0xefc1e885c1033a)))))) (q (q (q (q (q (w 0x3e408c817907a6 0x48409c8186829b 0x5e41df83d1029a 0x88c09041398232) (w 0x5c408c814b02a6 0xbc03283988297 0x62c189819d003a 0xedc2cf840d0ade)) (q (w 0x2c0bc83650772 0x3e408c810b0616 0x4e400b818a805f 0x196005817907a2) (w 0x19420983450621 0xbc091812100cb 0xc2c08c8365078a 0xc8408581790296))) (q (q (w 0x192017c0f902e2 0x4840b8832106ca 0x19618581190246 0x3e4190832f0785) (w 0x52e11383168273 0x53627581710a85 0x6720a5c30b0295 0x43a0b8c0970302)) (q (w 0x20c2fc410f876a 0x21c2e581a88107 0x88e07a80b4834f 0x1492113c5bf0881) (w 0xc12159c2a90566 0x10340a1427184e2 0x97612e81f48627 0x218bc0f9071d)))) (q (q (q (w 0x3e41c9400181f2 0xe3e07c8398868b 0xf1a1c9c0f90789 0x3e41e1439981f2) (w 0x4a607c8128876b 0x5720c6c0f90319 0x3e41cd415d81f2 0x3e607c82e08737)) (q (w 0xe9a170c10b0a69 0x3c2014317862e 0xe9e2a380130012 0x7dc0fd81e102b9) (w 0xede085818a83ef 0x126a1e1c1a1009d 0x17021e2c57503de 0x15c03043c78232))) (q (q (w 0xb7410b80370442 0x1442b3823d047e 0x4bc0bb80f1051e 0x14b42a382490262) (w 0xac423982ad0552 0x49201bc55b0a76 0x42c0c240578232 0x1b6036831082ef)) (q (w 0x5e409383cd030d 0x492124c3650216 0x4bc0ba428f8082 0x11201bc0370262) (w 0xd741b34131862e 0xc5e1cc841e82eb 0x9a21e6c33d0319 0xba134c56f02d6))))) (q (q (q (q (w 0x6cc08586030b52 0xd8c19581f30386 0x42c1b28186805f 0x100e0bd818687af) (w 0x49a20fc17f0331 0x17b221bc10702c6 0xd1208dc11b0452 0x7d2114c3b5022e)) (q (w 0xc9405e446382d6 0x11cc158853a864b 0x59c0fa44738ab6 0x9441a34167837a) (w 0x10b42b8833106e2 0x11ca128c4330846 0x14340914481810e 0x155416e811903ba))) (q (q (w 0x4d4097803b0532 0xd9c21a83bf0902 0x156c192855d06b6 0x6fc2b0412389de) (w 0x3a4076849b0916 0x48c057412f88e6 0x13bc097848108e6 0xd6c1b3843507c6)) (q (w 0x1414192855d0ab6 0x6740df85ce8247 0xb0416e81190916 0x48c04782990aaa) (w 0x15c421a83d30902 0x15741ad8367085a 0x13bc2ad8505064a 0x69c23941238a8e)))) (q (q (q (w 0x2c42f584730342 0x6841c585970902 0x11cc01b812301ea 0x77c1e240378a8e) (w 0x1574302854e8247 0x151c26d8505064a 0x26c0ce412f806e 0xbdc2aa849b0232)) (q (w 0xe2c1938123070a 0x82a091c4ef02f2 0x156c1af81230ade 0x151c01b84db025e) (w 0xaa42ad40378a76 0x2741a24037806e 0x170408f81868247 0xf8c1e983d103ea))) (q (q (w 0xde01b853a825f 0xe4a09ac2250bd9 0x49a0d3c3ab020e 0xdac1b9420b8082) (w 0xc9e0bf8392864b 0x5ca1b9c1af0649 0x5c00d417382d6 0x6e0d98402802f)) (q (w 0x65a1e2c35506e1 0x13dc0cb44038342 0x3a423c44738342 0xe241c384fc88f3) (w 0x122e01d81248903 0x159218ec1190639 0xdc2e24493806e 0x55601b81548937)))))))) (q (q (q (q (q (q (q (w 0x177a0e5c0370395 0xdc00444a1806e 0x129601b85e08013 0x3a09bc037026d) (w 0xdc009400f806e 0x4fe01b813e8027 0xfda01bc03703b5 0xcc05881db8142)) (q (w 0x11ac0758456894f 0x2420344ab8b02 0x12d60b5834c8963 0xfda25cc1e30725) (w 0xdc00484c18026 0x124a262c289050a 0x3c25844cd839a 0x3c26044b18026))) (q (q (w 0xce41c244c18012 0x169423c84868673 0xc56195831488f3 0x111a063c159018d) (w 0xc620acc287051a 0xd2208ec33d023a 0x7e218cc34d04d6 0xbcc223416182c2)) (q (w 0x28c0ed433d85de 0x8fc137821683b7 0x62406342178476 0xc1c12c8273088e) (w 0xbdc1c280eb060a 0xbbc22340c783de 0xb4416f84468313 0x15242f3852e84df)))) (q (q (q (w 0x12e60f084b885bf 0x102c1df841500c9 0xc2c08583110826 0x6141c181428817) (w 0x11606f80448287 0xe0e1bd825b08c9 0xc1219dc33b0799 0x4140c341898312)) (q (w 0x5261af8148879b 0x4c226dc35b06cd 0xd8418a41318016 0x138e1b185e2862b) (w 0x31a277c3610ba5 0xc8419d40c78716 0x19608580648677 0x8da205c3650815))) (q (q (w 0xcfa27ac219044a 0x9c40c44317862e 0x9bc17985f68313 0xe1c29782df0312) (w 0xa1415e41898a92 0x167c206814284df 0x167c18941438216 0x16e02d80c8857b)) (q (w 0x32616a82e3088d 0x6b60d681bb0725 0x6c60d881c10725 0xaba0ddc365076d) (w 0x41407c41c18562 0x63207cc00b02f2 0x9e425a418d8592 0xb261bd83090652))))) (q (q (q (q (w 0x61202cc05900c1 0x42c030c43b08b2 0x1dc1c742df8a82 0xf5a0d8c1b100e6) (w 0x5f41cd431382f2 0x1064032417d830a 0x50a032c3d50722 0x25422b414380de)) (q (w 0x86407d433f8136 0xede156852686cb 0x15a21eac1190bdd 0xb8c1d34419810e) (w 0x7b405f43a785aa 0xac41568466817f 0x11ce043847288b3 0x2fa27bc0f50acd))) (q (q (w 0xe0c27b40bf8682 0x1940ce434185b6 0x19604a81790232 0xe0a04ac15b0915) (w 0x148c232448b85b6 0x17bc0a881388a0b 0x741cd83450296 0xf5c0c2806702f6)) (q (w 0x95419482610356 0x42c08d841d0622 0x10d41e8807f0616 0x10ac20a842d081a) (w 0xeda00ec35f06ce 0x6b40fb40678552 0x1fc0f1816080ff 0x6ac194844a8273)))) (q (q (q (w 0x52e085837f06f6 0x17a200ec01d0a85 0x5861ae8603023e 0x5ee04082e50531) (w 0x6160f780e70409 0x134a0d6c2fb0671 0xa7200ec1d1003a 0x121c06a846b010e)) (q (w 0xdec269825f03b2 0x7662a0814b08ca 0x33424b81ad0299 0x76417283a7090e) (w 0x103420a81f503be 0x10b421583e307a2 0x5ac2148367086a 0x15041ae801d09fa))) (q (q (w 0x150a00ec1ab0552 0xca42a0810b0c06 0xd7c1b3842d081a 0x536154801d06fa) (w 0x13f423982b108d5 0x6920d6c4d306da 0x7c40c78195010e 0xcdc0958147035a)) (q (w 0x741bf837d04c6 0x760a682a909a6 0x42c1eb817d0875 0x51e040829e8257) (w 0x7204bc0970245 0x14a200ec2a90902 0xb6c15684cf0296 0x10b4206843507a2)))))) (q (q (q (q (q (w 0x48e03384bf06ce 0x19c09185f508b1 0xb240d585b48247 0xf8c16d816b0b1a) (w 0x52e2198423086a 0x48e03383870245 0x135a0a5c3870295 0xb6c2fa85f30286)) (q (w 0xe0430141438a9a 0x15041ae810b05be 0x15ec269414d881a 0x10b421a83d1029a) (w 0xaa42a0835d06ce 0xe3c06b807e829b 0x5c409080190262 0x13ac08c8057023a))) (q (q (w 0x5ac0a682e5090e 0xefc20a811b003a 0x10d421583e307a6 0x15041ae830b06ce) (w 0x11ac2a285130466 0x3fc15882a90246 0x50c158846e803b 0xd741b3842d071a)) (q (w 0xaa400e85430a9a 0x1fc0a5850080ff 0x150c2a6835d06ce 0xd2a00ec2a9003a) (w 0x5b4105407f836e 0x48e06a85b28237 0x50e2a482a70a5d 0x6c41eb414b803a)))) (q (q (q (w 0x3fc0a5414d8376 0x136427185028297 0x63e08a822882fb 0xe0a0d2c32b0691) (w 0x6b6168830105a2 0xf120ecc01d09f5 0xd3c1bc41f786a2 0xb5c17c420586ee)) (q (w 0x8a625c825c8417 0x9562248051099d 0x134212ec1c30799 0x4ec090425f803a) (w 0x10d41df81070c06 0x65209dc42d081a 0x6e40df84a30b22 0xfba14ec1010356))) (q (q (w 0xb0410242c9855a 0xec02b42d1853e 0x38400a80af02d2 0x674248808f0322) (w 0x7741fd8119087a 0x4cc080812d032a 0x3400e84bd07e6 0x101a00ac0070022)) (q (w 0xdd41aa801507ae 0xf6414e829f0582 0x10d41e883bf07a6 0xfcc1b3842d0ae2) (w 0x3400e84c706b6 0x176a00ac0070022 0x103400a82190656 0x12f41ec8367085a))))) (q (q (q (q (w 0x4400e84c706b6 0x5da00ac00d000e 0xf641b3843507a2 0x1bc14e8087080e) (w 0x74263835b002a 0x34003801107e6 0x1c00884c30592 0xb4200ac45b001a)) (q (w 0xfe2096c219061a 0x5400680070022 0xb64142824c802b 0x4ce1828307059e) (w 0x9340bbc2d90bc9 0xe2c09982f305de 0x6a60d081a88267 0xfe20eec1c503e5))) (q (q (w 0x1c008851f0552 0xb0c1ca424d801a 0xb0e16e829e853b 0x6a2168c2cf0609) (w 0xac420041018202 0x48e0df81228353 0x1c28f82b10029 0x6a200ac00d0022)) (q (w 0x4cc16442d781ea 0x147c12684b705ae 0x540068011000e 0x34008800707f2) (w 0x361988370800f 0xaf4207806f0849 0x10b41ec832b0216 0x56003821509b6)))) (q (q (q (w 0x4ce140816d0699 0x147c00e801507ed 0x92c12182470bba 0x10c40d44015800e) (w 0x91c12585dd042a 0x5420380070486 0x90c123824b088e 0x3d42c24015800e)) (q (w 0x6b61c381ac8353 0x5210ac4b903f1 0xdc00980098012 0x12402c40378512) (w 0x3541cf82048093 0x173c1eb4059837e 0x1b2121c59f0ae2 0x1732036c1190616))) (q (q (w 0xf0410e42478232 0x71c19982048497 0x4360868366849b 0xa260df80d703f5) (w 0xc0a161c0810585 0xb7414c42c985ba 0xa3414384b085af 0x5fe0bf818e85bf)) (q (w 0xa3a172c273060d 0x40c086428f82da 0xc3615484d085f3 0xa1426782ad09a1) (w 0x134c12c82cf0962 0x11ea186c4dd061a 0xa0406c4147828e 0xc1c186830481b3))))))) (q (q (q (q (q (q (w 0x75604281d4861b 0x53a186c38b0619 0x1220a7c40d0ae2 0x1d424240498516) (w 0xd8414e428b88d2 0xcce0f284f2853b 0xf7c21784af06cd 0xd2419981f88693)) (q (w 0xd2600e833382d6 0x14f422c82b70a49 0x5a4144434b8382 0xa26302855082d3) (w 0x111a003c0070925 0x2fa1a7c2cf05b2 0x19c0a140bf8716 0x50e17781ac80cf))) (q (q (w 0x9720d6c0a70695 0xd84121425d86c6 0x4ae2cf812a8487 0xc0a0bec31f02f9) (w 0x482181c2fd08f2 0x94c006431f87da 0x14404380b4801b 0x374022434b8342)) (q (w 0x37617882d0808b 0x9661828259060d 0x10ac1e984150ad9 0xb4c15f42d1886a) (w 0x3a405a40bb8176 0xb4e154853e857f 0xd0a1a8c1d503b5 0x6c61af85bd0362)))) (q (q (q (w 0x11e026804707ed 0xd9a026c3490abd 0xbe21a1c42f0976 0x16cc0d581950976) (w 0x5ac1a183df01ae 0x2bc01d81a10a12 0xbe62af808701d2 0x123a1a1c2ad0a61)) (q (w 0xbe604382f905ae 0x114c0c88005008d 0x21c07480af05f2 0x11e156855e800b) (w 0x88416784c5047d 0x2ac0ed80870532 0x11c2984005800a 0x157a002c53f000a))) (q (q (w 0xab429f40478666 0xb3c2bd40ab8abe 0x87c055853083b7 0x2ae16c8087053e) (w 0x1424f80cd0099 0xb7424781a10a12 0x1629f854b0af6 0x123c06680470a11)) (q (w 0x152c2bd82dd0a12 0xafc1a880b0808f 0x142a5808701d2 0xe2c09f82e4809b) (w 0x131c179804701ea 0x76c05584c1010e 0x13424f80050a96 0xc3a002c55f05a6))))) (q (q (q (q (w 0xc32023c35d0616 0x13626984c90b42 0x2ae26f825f09b9 0xc4210fc39707cd) (w 0xd4c1b48153034e 0xd84192844103ea 0x694135843507c6 0x108c25a833502d6)) (q (w 0x10342b8832b0866 0xac42684153885a 0x6a417782de834f 0x51a12fc0f10ace) (w 0xb0412f84d30596 0xcac26e80470432 0x6920a3c0ab09ae 0x8ea0b0c32b02c2))) (q (q (w 0x133c12a811f026a 0xcec19a821b069a 0x51c277836906d6 0x11c10c84cb00be) (w 0xcac30181070ae2 0x10cc211816106c2 0x10b4206842b082a 0x2ac26b84dd09b6)) (q (w 0x8fc01a827480bf 0x9fc267804d046e 0x5b42fd834d04f2 0x864211805f0892) (w 0x137426d80470866 0x135c055832b03e2 0xa7416184d2806b 0x12d40b083350676)))) (q (q (q (w 0x108c25681af037a 0x8642068571082a 0x10b4215843302a6 0x132c26c84db008e) (w 0xd426484d70656 0x137201ac4dd0156 0x135401a845d034e 0x1360f18128806b)) (q (w 0x17e17b80e30591 0x4541e983bf063d 0x96c0a185dc8157 0xb6c05e830904e2) (w 0x47e24d8034817b 0xd202ac0550279 0xbcc2ee412983a2 0x6040bf413585de))) (q (q (w 0x12e02580b2827b 0x12c050c0a10029 0x2a606780a88097 0xa7a059c2f10175) (w 0x2ee160836f06ca 0x164a067c2cf0351 0x54e043814785b2 0x9842c184e5032d)) (q (w 0x1423b416183a2 0x60600e853682ff 0x180a0d3c01d0a65 0x1034154853505c2) (w 0x6040d38367085a 0x7429a41a986be 0xaf403780ba83a3 0x2ee085840d081e)))))) (q (q (q (q (q (w 0xe6210dc08105ad 0x167c0304237837a 0xb0412140618216 0x3410e406180c2) (w 0x362068571062a 0xd842068571044d 0x5ac0d2421d8656 0x8ee05080b0844f)) (q (w 0x67a11fc1e3062d 0x90e005819b027a 0xc22097c179025d 0x53212ac2db0916) (w 0xf4c1e880ab052e 0x53608581790016 0x96e25284cd0941 0xcac0a7812d0439))) (q (q (w 0x20c11d412d8ae2 0xd2041c0e50bfa 0x6fc2424087810e 0x3c00440e589f6) (w 0xb5417180098026 0x8ee16584848027 0x3ee07d824f0699 0x1412127c2ef0011)) (q (w 0x4642db425f85b6 0x1360f0804c84d7 0xd210bc221042d 0x91423241cf839e) (w 0xbec02d422185aa 0x22e045803480b7 0xd20d0c1a10069 0x72401a41938326)))) (q (q (q (w 0x7360e680348393 0xd20cac1950069 0x22401a4197832e 0x1ee03d80348113) (w 0xd2046c08d0069 0x9401a42458af6 0x3f607e8034804b 0xd213ac5830069)) (q (w 0x8c01a413f827e 0x13e02780348047 0xd213fc3c30069 0x40401a42978832) (w 0xa7620180348203 0xd20bec18302f9 0xd2c01a418383b6 0x16002803483b7))) (q (q (w 0xd20bfc17f0069 0x58401a415382a6 0x96e12d803482c3 0xd2041c0830069) (w 0x5b408640358a22 0x81c04a80ac853f 0x79c0f48392812b 0x41c783ad013e)) (q (w 0x27e2f9855e8003 0x6fc2a8812d05fd 0x123423a850701aa 0xa62056c2d7013e) (w 0x10402b42bf869e 0x176c20983bf02da 0xa6c2ab84f10432 0xa1418380f708a2))))) (q (q (q (q (w 0xcac056838b057e 0x11d419e855106c2 0xda04fc147013e 0xb043004037850a) (w 0x872011c023032e 0x8e19580230356 0x8da056c1e503f1 0x3d413f4197835e)) (q (w 0x6641ab8514846f 0x10ac1e9827f882a 0xb3c2ca4285886a 0x464142429b85b2) (w 0x77c19c831c850b 0xa162158285082a 0x67212dc1a104b5 0xd9a04cc1170132))) (q (q (w 0x6dc10942bf86be 0x6dc242421382f2 0xb5e0f2849485a7 0xcac011823b081d) (w 0xe240ba853f085a 0x40c0aa82090a6a 0x12cc09f829d0a66 0x2c2011c1eb0a7a)) (q (w 0x10d41e98573011e 0x4fc15f853c827f 0x6c2011c02303be 0x170404c811505c2) (w 0xafc21a83d307a2 0x12540ef850f0a72 0x121429e817903de 0xf44170818a827f)))) (q (q (q (w 0xd7c0bc8367086a 0x8c037853d010e 0x47c0e9813e8047 0x1c25981ed0046) (w 0x3413e8532800f 0x8041e4838b02b6 0x169c1c983530406 0x2ac00d83110356)) (q (w 0x42c0f981bb0656 0x1034211825d0a6a 0x10d4216843307a2 0xd7c003853909b6) (w 0x252006c1790a7a 0x1bc08c85cd011e 0x80c0d584110a6e 0x10d41c483d3077e))) (q (q (w 0xd7c00683670a7e 0x14d2006c53d000e 0x10b40c98103043a 0x14fc0d5853d06ce) (w 0xffc086401b8252 0x80414e815b0206 0x21c00d853d000e 0xd7429a4007801a)) (q (w 0x2003c53d000e 0x10440c38017020a 0x14d2000c17906be 0xb140c6400d82ea) (w 0x6e16d81a6802f 0x8e19e838b060d 0x2560f2809b0425 0x111a01cc05d0071))))))))) (q (q (q (q (q (q (q (q (w 0x72c0a180bf041e 0x104202ec4c30b56 0x17fc13a81ab0516 0xac405fc2db0b56) (w 0x2f202ec0a700ba 0xbf400e84690b46 0x11d405ec38d03e2 0x41407a8188820b)) (q (w 0x17411982fd017a 0x2f600e80be80bb 0x2f429e805d055d 0xe341a080bd08ea) (w 0x8cc0a5853c80bb 0x3a416b81f8817b 0xe1c12a40bf8196 0x10d41f1816b017e))) (q (q (w 0x2f40ec801d001a 0x8cc0d6400d80ba 0xab400684690197 0x33404a400d817a) (w 0x2f6028814a812b 0x1252066c05d09d1 0x4c04c828505f6 0x1d403980010062)) (q (w 0x52408c83c7033a 0x143c29c84e902f2 0xf441df83d30712 0x75c24281ab086a) (w 0xca40d440018302 0xd7c1b3800106f6 0x1252000c0cd0712 0x2ac0d881850132)))) (q (q (q (w 0x14e419b82e10282 0x17fc24283890a1e 0x13a40bc826104c6 0xd9c21a83d107a6) (w 0x61af80010af2 0x14cc00082b508d1 0x1c2744001819a 0xcac1d085fa800f)) (q (w 0x21c0b0853f02da 0x14f40d0853506ba 0x13ec2d180f1089a 0x13ec0d080068027) (w 0x4e0f880078026 0xc6195827709b5 0xcc11b80fd0029 0x96a03ac1a101ea))) (q (q (w 0x2c401980a50022 0x68404180f50342 0x75401980528023 0x4407a81a10446) (w 0x1502008c38b00ea 0x14e26d842d025a 0x1403ac1ab0552 0x4c00882970252)) (q (w 0x81419585508107 0x36404cc4050ae2 0x114416582e9014b 0x20c2a4848d093a) (w 0x6842cb820701e2 0x140e781ab0026 0x73424980110252 0xa7a055c2970202))))) (q (q (q (q (w 0xd6c154844f07fe 0x4a400281a10026 0x292078c2970022 0x152424684510596) (w 0x140e781ab01e2 0x64c08180110252 0x6840e4813703fa 0x2ac0ab838505ce)) (q (w 0x7340808493023e 0x1d400940a5852e 0x4a400280110a92 0x76c0334075852e) (w 0x26400980d908a2 0x127424682e90596 0x73c0d580130106 0x7fc0088129000a))) (q (q (w 0x1603a8297014a 0x19c058804f0095 0x7fc00881a10026 0x21c0028297014a) (w 0xb8c16a800e800b 0x4600e84e8801f 0xc5a009c32302f9 0x344056404b8642)) (q (w 0x1d6106821e809f 0x3e2041c321047d 0xcb407d40998212 0x2ae0bc8228814b) (w 0xaea056c0bb00c1 0xc10b40b18372 0x2ee00e84768007 0x14ca056c32b0159)))) (q (q (q (w 0x2b421640d18562 0x282078c35d06ce 0x18406040a18146 0x1502030c35d0372) (w 0x28e0d3854b01e2 0xcac20781030329 0xd2060c12d0356 0xd9c21680c10582)) (q (w 0xd740d3854b0146 0x34423580810a82 0xeac04b80aa806b 0x8141b4833107ea) (w 0x25e0dc836306ea 0x4640f282690779 0xd601a85488157 0x14a051c0a30a91))) (q (q (w 0x15240d3854b037e 0x28c002808709fa 0x21a01ac035090e 0x4b4220806f0ba2) (w 0xac42a440538ae2 0xd601a846b0a66 0x57c0d281510739 0x30602582508147)) (q (w 0x58c0ae84b9083d 0x3e007837a81a3 0x3e606e82f50011 0x3ee18282cf006d) (w 0xc1a07ec2f30011 0xbcc12740fb81f6 0x13ea080c17701f6 0xf940ca40018002)))))) (q (q (q (q (q (w 0x7a41da40898112 0x1aa082c24303ce 0x1ae118822d04da 0x12a2084c3350505) (w 0x1ac15282ed0182 0x45c0cb839307e2 0xd541ac81150232 0xf4c04d843d077a)) (q (w 0x108c21583fd086a 0x117a035c1af0866 0x43a060c4e1000a 0x14236404d809a) (w 0x43e0fb8198821b 0x852086c10d09fd 0x6e409740d181a2 0x47e15a8034822f))) (q (q (w 0x1222094c0ad09fd 0x22097c46d0102 0x157a09bc287051a 0x174278413f8512) (w 0x5060f9855080bb 0x5260d981c30769 0x1542020c0410151 0x11d42ab853d00ca)) (q (w 0xdc02f406589e2 0x2a61d181fa80bf 0x92201cc22f0071 0x14f401d80bd0b3a) (w 0x155a05ec55100ca 0xc4c1e5856f048e 0x155a0a5c4f10aa2 0x15440a6841b07aa)))) (q (q (q (w 0x13c42ac85ff091a 0x14bc29e855f0a0e 0xca401c800e829b 0xa041ce834d0226) (w 0x994024403982da 0x114402d8447001e 0x161c0f782210072 0x2bc03c8085002a)) (q (w 0x1274073808f017a 0xe4429e814b0136 0x154418983cf0846 0x141c278855f029a) (w 0x19a007c14100ca 0x155a01cc53d05fa 0x98419484f10816 0x6ac283855f0aa2))) (q (q (w 0xbc2ab400f801e 0x3e278800f0aa2 0x6e40fd8439012d 0x49c015812a805f) (w 0xeec21180a50b92 0xf741ef83e1081a 0x5ac06d81b70b66 0x5ec246402b8216)) (q (w 0x1544302855f0056 0xe4119800f00ca 0xae1c58100801f 0x9c401381590521) (w 0xba013c2db0612 0x77c2c483db00ee 0x9cc1b180d702de 0xb042af845104ce))))) (q (q (q (q (w 0x16b40138159088e 0x147406e8259060a 0x3a40db81790ab2 0x14f404a849d05ee) (w 0x9e032800f0a92 0xc1418482570679 0xe614684f6805f 0x1260b682490aa1)) (q (w 0xb0a01cc2d90071 0xbe24682dd005e 0x71422880430091 0x3c2a4805d0abe) (w 0x33c09b40438a5e 0x3d401c8023067a 0x8c021802e8047 0x15241c5806501ea))) (q (q (w 0x4fa017c4f1001e 0x141c2788027070e 0x9e0078549005e 0x194013821b0919) (w 0x192013c00f0a92 0xbe00785490436 0x31c0c4813f0a0d 0x194013823301d2)) (q (w 0xaa01cc00f0a92 0x13c405b850701ea 0x3c2a480650a7a 0x5b401c849d004e) (w 0x141a01cc48d08a2 0x6242af80230512 0x1524032803901e6 0xbc0138233001e)))) (q (q (q (w 0x8e1558034801f 0x9e247801d0909 0x13ea000c01d0001 0x3a017c53f019a) (w 0xab42344039856e 0x13ca01cc00f0072 0x76428440118022 0xbe01785328087)) (q (w 0x154a024c20b00bd 0xac429f405b8626 0x17e15a800e80bb 0x1492032c01d005d) (w 0x83c09a4067803a 0x50c1c380370602 0x69c033801d0036 0x6e01c805f001e))) (q (q (w 0x17e07d817701f1 0x6e007801b00b9 0xe2c02ec0eb00bd 0x2202fc5250a66) (w 0xb740a3826f0166 0x13ec02f849480ef 0x1de071807680bf 0x14d203cc4990912)) (q (w 0x77429a40858c0a 0x13ec01580ef090a 0xe4292801b010a 0x216129824a8037) (w 0xac4007801b023d 0x23e234801b801e 0x52415e85a70109 0xcac18a80a30062))))))) (q (q (q (q (q (q (w 0x2ec238803903e6 0x103421a83bf0036 0xd9c2198423085a 0x11b4007835f011e) (w 0x104200dc01b0b72 0x3c03780810886 0xaa400740318036 0x14cc006853e8073)) (q (w 0x21607885348103 0x3c24a801d093d 0x2560b58210811f 0x69a021c043001d) (w 0x14fc01380950436 0x6c0f2843d00fe 0xd9c21a83d307c6 0x1fe0bc800f06be))) (q (q (w 0x14d40bd82d30625 0x129a04ac01b0a7e 0xc422180e100fa 0x6c04a801d00b6) (w 0x16e21a83d1001e 0x10c03f808f0566 0xd7c1b380110186 0xd0c29f407d801e)) (q (w 0x3c1af836700b6 0x19a04ac07f011e 0x1f404a801d0102 0x10c03f808f00b6) (w 0x441af83670186 0xe429f4043801e 0x10c0f8800f0002 0x3d401583428003)))) (q (q (q (w 0xbc032800f0036 0x10c0f88001006a 0xc4c29a4001801e 0x10d41e884fb0372) (w 0x41af83670552 0x3c17e8563001e 0x13ec03085348087 0xb0c244405b801e)) (q (w 0xcc05a80150042 0x264031807308f2 0x1840f181e10b7a 0x10f40dc80b10062) (w 0x10d41e883d3022e 0xdb4007835f06ce 0x4a40bc801b006a 0x15c400980c300b6))) (q (q (w 0x41af8367085a 0x13b2009c043001e 0x3c00984e100c2 0x21400740138002) (w 0x1e2018c0390043 0x14a2019c0a7025e 0xab400d80f50056 0xd9c21680ad0042)) (q (w 0x4c018803506be 0xd2000c001001e 0x1ac231400f8552 0xf8c00581e502ce) (w 0x15bc13f4013886a 0xb4404e81308037 0x8e422a822502d2 0x115c01d80190092))))) (q (q (q (q (w 0x5ac009826b00ae 0xf8c233835b08e2 0x10d41e98171077e 0x86234811909b6) (w 0x67c0cd8115064d 0x79c0f483988063 0x2c12083ab0062 0x14cc04580768063)) (q (w 0xe60008495090a 0x1e000800708d1 0x22a021c0010329 0x403d405b8002) (w 0x18e000808c80c3 0x92032c0010489 0x40bf40258002 0x1ce000815280d7))) (q (q (w 0x21a03bc0010305 0x40e740798002 0x16000800480f7 0x30203ec0010219) (w 0x4044407f8002 0x6000804c8103 0xe4a00dc1190035 0x52026c16502be)) (q (w 0x11d200ac06100c6 0x4427840618176 0x15440e885528023 0x1154002847e80c7) (w 0x11c40028502810b 0x10c0a28110810f 0x20602d80c50102 0x226283800508e9)))) (q (q (q (w 0x202045c00d0a49 0x1ee03d82dd01de 0x47a040c0c900c9 0x12540d181ab0b56) (w 0x236158853f09d2 0xbac27782b9087d 0x23e14983690172 0x23a04ac1b50649)) (q (w 0xa54034408f858e 0xf601e838e80d3 0x25e0f2809b0b8d 0x1cc01b80fd0591) (w 0xa6204cc0ed00ee 0x114068409b8536 0x8ac1f883e90752 0x146418d8019005a))) (q (q (w 0x4642ea813b00ae 0xf4c1f1835d0a72 0x10ac20a8435077e 0x13a429b853502ea) (w 0xc050402d82d6 0xd4154802c8007 0x1160698096805b 0x9ac09280190079)) (q (w 0xf4c1df813902e2 0xf608c816b07c6 0x3642e381e1002d 0x4cc15082a3065e) (w 0x106c2138519023a 0xc2c0b5803d0812 0xc0c8401781b6 0x1142001c07900a2)))))) (q (q (q (q (q (w 0x5ec2468003002e 0x5ac2ab8045093a 0x20413385510ab2 0x2a40d58042802f) (w 0xc228828101be 0x114036849d0206 0xd8403c816b0aae 0x5c03585510656)) (q (w 0x13c423a853d006a 0x5e016852f0016 0x97a016c0230afd 0x394096403d870e) (w 0x11a429a80790132 0xcc1268000808b 0x1942f6801b0582 0xec00c823d044a))) (q (q (w 0x46402b826b0026 0x15c421a83bf02d6 0x5cc2158415085a 0xdc26d84330846) (w 0x11f4096400180ee 0x1e404c800109da 0x136c216803d0976 0x86413c80208003)) (q (w 0x117c195859b096a 0x108c022800108da 0x136c2168433081a 0x60f8803d00d6) (w 0x120c02382190585 0x1ac216812d074a 0x119c033817500f2 0x5c00080170a52)))) (q (q (q (w 0x17cc03c84688003 0xb040874019803a 0x20c0258303022a 0x6f40d781bf0026) (w 0x14c195822708fa 0x2413382f30a9a 0x1dc0398099006e 0x15c421a83d107a6)) (q (w 0x262198423085a 0x8740fa81070105 0x115c0248455037e 0x89c00983730632) (w 0x24236845f0656 0x15c4022842302e6 0x10d4216843307c6 0x1ac0b581f109b6))) (q (q (w 0x400b80190976 0x182000c0010a56 0x2603585f300f2 0xf74001816908a1) (w 0x6fc055812d093a 0x2642a8848d09e2 0x14f4004847500f2 0x155c00b80010a5e)) (q (w 0xd401680018002 0xac42d5853e8007 0x9c06a84290356 0x10d41f1808d0092) (w 0x26031835d02ea 0x5ac00480ff0abd 0x14bc00e808a8013 0x4004853109ce))))) (q (q (q (q (w 0x13c01c40098006 0xac417e816b09d2 0x136c21a83e30246 0x7c18c80748027) (w 0xf840a7821d0846 0x48c16382cd07ba 0x16c24681bf00b2 0x15642a8809f0656)) (q (w 0x4053816b0026 0x1492001c0030012 0x4001852f0562 0xa9c159853c8003) (w 0xe0008233006a 0x42004c57f0a65 0x92006c06b001a 0x2fc0d580e505ba))) (q (q (w 0x10d421683e3025a 0x11a4274836700f2 0x14f41b0816b03e2 0xc00682330a6a) (w 0xab42a840118002 0x10da009c0110002 0xc640f08083046a 0x7d41ea8227069a)) (q (w 0xf741dc84170842 0x8640d5814f002f 0xb7416180ed004a 0x66195823302d6) (w 0x12340df812d002d 0x1e4195816b0032 0x4c156847509e2 0xc000800d0022)))) (q (q (q (w 0x119a000c0010196 0x1a001c4f9000a 0x360008089001e 0x3e03d809908c1) (w 0x105402384f50a31 0x461ae83670856 0x12c1f58109068d 0xcac0af816d009a)) (q (w 0x48408180428027 0x4c0d2804b022a 0x6ac0e382670022 0x1dc029809b006e) (w 0xbf4043800500f2 0x103421a83d1077e 0x21404a84330846 0x10b42b88003001e))) (q (q (w 0xcac1ae800d06ce 0x1c00e806b00fa 0x152002c0010112 0x9ec0188107038e) (w 0x17c42228319069a 0x12ac07b833f011e 0x1184015838b00ba 0xc0078085000a)) (q (w 0x74035832b010e 0x10d41e9842d05fa 0x341b384330846 0x1f4044835d000e) (w 0x22400382ad0002 0x403f40038002 0x8c00440038006 0xac401740058006)))))))) (q (q (q (w 0x1417e80030002 0x41c038818e800f 0x46c020828f007e 0x24407b844d02da) (w 0xc292805f0056 0x121429c853505fa 0x1400084fb00f6 0xefc2b88095056e)) (q (w 0x136c21a842d0766 0x13a403d832b090a 0xc00084fb0a6a 0x1c1ad800b000a) (w 0xd12003c0030562 0x41c09e810500d2 0xe4408d828f007e 0x13c41d783b10ade))) (q (w 0x24c014816d0082 0x15f4037801508a2 0xbf4015809f01ee 0x123428e85510ab2) (w 0x4283853d00f6 0x1c00180a7000a 0xc003853d0382 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2742574 : (runProg 5 (evenMask 217) (s2742574,get4 s2742574 0) p2742574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h42 h44 h52 h56 h63 h64 h106 h108 h114 h122 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R (R (R (R (R Z2695 u84 84) u114 114) u115 115) u120 120) u124 124)
  have good : Claims4 f s2742574 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1653,Z3739,(R (R u1 Z18 1) u5 5)⟩,⟨(R u106 Z498 106),(R u56 Z2031 56),Z3947,(R u106 Z498 106)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2482 u108 108),(R Z4072 u115 115),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u57 Z1251 57),(R (R Z3209 u122 122) u125 125),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z65 65),(R u106 Z1753 106),Z3827,(R u65 Z65 65)⟩,⟨Z539,(R u44 Z2175 44),Z3983,Z539⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u37 (R u21 Z2716 21) 37),Z4099,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩,⟨Z1432,Z3335,Z1432,Z1432⟩⟩,⟨⟨(R u20 Z158 20),(R u37 (R Z1888 u5 5) 37),Z3879,(R u20 Z158 20)⟩,⟨(R Z668 u69 69),Z2329,(R Z4011 u124 124),(R Z668 u69 69)⟩,⟨(R u85 Z1106 85),(R u127 Z2852 127),(R Z4133 u114 114),(R u85 Z1106 85)⟩,⟨Z1517,Z3517,Z1517,Z1517⟩⟩,⟨⟨Z401,(R u101 Z1938 101),Z3925,Z401⟩,⟨Z804,Z2371,(R Z4050 u91 91),Z804⟩,⟨(R u56 Z1191 56),(R u57 Z2951 57),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1554,Z3617,Z1554,Z1554⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1658,Z3764,(R u65 Z23 65)⟩,⟨Z502,Z2048,(R Z3953 u114 114),Z502⟩,⟨(R u20 Z897 20),(R Z2487 u108 108),Z4077,(R u20 Z897 20)⟩,⟨(R Z1311 u28 28),(R u127 Z3294 127),(R Z1311 u28 28),(R Z1311 u28 28)⟩⟩,⟨⟨Z88,Z1785,Z3854,Z88⟩,⟨(R Z586 u28 28),(R u44 Z2229 44),Z3988,(R Z586 u28 28)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2753,(R Z4106 u114 114),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u85 Z1481 85),Z3359,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z174,(R u101 Z1896 101),Z3901,Z174⟩,⟨Z775,Z2344,Z4035,Z775⟩,⟨(R u85 Z1111 85),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z4138 u124 124),(R u85 Z1111 85)⟩,⟨Z1527,Z3528,Z1527,Z1527⟩⟩,⟨⟨Z429,(R u37 Z1959 37),(R Z3930 u107 107),Z429⟩,⟨Z810,Z2389,(R (R Z4055 u91 91) u107 107),Z810⟩,⟨(R u20 Z1199 20),(R u57 Z3111 57),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1570,Z3635,Z1570,Z1570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 (R u1 Z1677 1) 37),Z3780,(R u65 Z31 65)⟩,⟨Z518,(R Z2060 u120 120),Z3962,Z518⟩,⟨(R (R Z932 u84 84) u114 114),(R Z2563 u52 52),(R Z4084 u107 107),(R (R Z932 u84 84) u114 114)⟩,⟨(R (R Z1337 u89 89) u122 122),Z3318,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1817 u107 107) u115 115),Z3861,(R u1 Z103 1)⟩,⟨(R Z614 u108 108),(R u44 Z2233 44),(R Z3997 u107 107),(R Z614 u108 108)⟩,⟨(R u85 Z1068 85),(R u56 Z2767 56),Z4112,(R u85 Z1068 85)⟩,⟨Z1506,Z3436,Z1506,Z1506⟩⟩,⟨⟨Z185,(R u37 Z1907 37),(R Z3915 u124 124),Z185⟩,⟨Z783,Z2358,(R Z4040 u107 107),Z783⟩,⟨(R u21 Z1142 21),(R u57 Z2918 57),(R (R Z4145 u114 114) u124 124),(R u21 Z1142 21)⟩,⟨Z1539,Z3570,Z1539,Z1539⟩⟩,⟨⟨Z460,(R u101 Z1986 101),Z3934,Z460⟩,⟨Z820,Z2412,(R (R Z4062 u91 91) u124 124),Z820⟩,⟨Z1216,(R Z3179 u64 64),Z1216,Z1216⟩,⟨Z1606,Z3651,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1712,Z3789,(R u1 Z38 1)⟩,⟨Z529,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R Z3973 u114 114),Z529⟩,⟨(R u20 Z945 20),(R (R Z2616 u52 52) u59 59),(R Z4088 u114 114),(R u20 Z945 20)⟩,⟨(R (R Z1363 u28 28) u59 59),Z3325,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z139,(R Z1866 u108 108),Z3874,Z139⟩,⟨Z622,Z2299,(R Z4001 u114 114),Z622⟩,⟨(R u21 Z1078 21),Z2806,(R Z4127 u107 107),(R u21 Z1078 21)⟩,⟨Z1513,Z3509,Z1513,Z1513⟩⟩,⟨⟨Z331,(R u101 Z1933 101),Z3920,Z331⟩,⟨Z792,(R u106 Z2366 106),Z4044,Z792⟩,⟨(R u85 Z1171 85),(R u57 Z2928 57),(R Z4156 u124 124),(R u85 Z1171 85)⟩,⟨Z1545,Z3613,Z1545,Z1545⟩⟩,⟨⟨(R u106 Z489 106),Z2011,Z3940,(R u106 Z489 106)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u127 Z2424 127),Z4067,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u57 Z1239 57),(R Z3184 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z1631 u28 28) u64 64),Z3670,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1655,Z3756,(R u65 Z19 65)⟩,⟨Z499,Z2033,Z3949,Z499⟩,⟨Z883,(R Z2483 u108 108),Z4073,Z883⟩,⟨Z1288,(R Z3210 u122 122),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z67 65),(R Z1761 u114 114),Z3829,(R u65 Z67 65)⟩,⟨Z543,(R u44 Z2179 44),Z3984,Z543⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u37 (R u21 Z2720 21) 37),Z4100,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩,⟨(R (R (R Z1442 u84 84) u91 91) u124 124),Z3339,(R (R (R Z1442 u84 84) u91 91) u124 124),(R (R (R Z1442 u84 84) u91 91) u124 124)⟩⟩,⟨⟨(R u20 Z160 20),(R u101 Z1890 101),Z3881,(R u20 Z160 20)⟩,⟨(R Z669 u69 69),Z2332,(R Z4012 u124 124),(R Z669 u69 69)⟩,⟨(R u85 Z1107 85),(R (R Z2855 u115 115) u120 120),(R Z4134 u115 115),(R u85 Z1107 85)⟩,⟨Z1518,Z3521,Z1518,Z1518⟩⟩,⟨⟨Z406,(R u101 Z1939 101),Z3926,Z406⟩,⟨Z807,(R u106 Z2372 106),(R Z4051 u91 91),Z807⟩,⟨(R u20 Z1193 20),(R u57 Z2953 57),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1558,Z3619,Z1558,Z1558⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1659,Z3775,(R u65 Z25 65)⟩,⟨(R u106 Z504 106),Z2050,Z3956,(R u106 Z504 106)⟩,⟨(R u20 Z898 20),(R u57 Z2490 57),Z4079,(R u20 Z898 20)⟩,⟨(R Z1312 u28 28),(R u127 Z3300 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩⟩,⟨⟨(R u1 Z91 1),Z1787,Z3858,(R u1 Z91 1)⟩,⟨Z599,(R u44 Z2230 44),Z3991,Z599⟩,⟨(R u85 Z1060 85),(R u56 Z2764 56),(R Z4107 u115 115),(R u85 Z1060 85)⟩,⟨Z1500,Z3401,Z1500,Z1500⟩⟩,⟨⟨Z176,(R u101 Z1898 101),Z3905,Z176⟩,⟨Z777,Z2345,Z4036,Z777⟩,⟨(R u21 Z1130 21),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4139,(R u21 Z1130 21)⟩,⟨Z1530,Z3563,Z1530,Z1530⟩⟩,⟨⟨(R u65 Z437 65),(R u37 Z1961 37),Z3931,(R u65 Z437 65)⟩,⟨Z813,Z2395,(R Z4056 u91 91),Z813⟩,⟨(R u56 (R u20 Z1200 20) 56),(R u57 Z3112 57),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u127 Z1583 127),Z3639,(R u127 Z1583 127),(R u127 Z1583 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 (R u1 Z1678 1) 37),Z3783,(R u65 Z32 65)⟩,⟨Z519,(R u57 Z2076 57),Z3967,Z519⟩,⟨Z936,(R Z2565 u52 52),Z4085,Z936⟩,⟨(R (R Z1338 u89 89) u122 122),Z3321,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z116 65),Z1818,Z3862,(R u65 Z116 65)⟩,⟨(R Z616 u108 108),(R u44 Z2240 44),(R Z3998 u107 107),(R Z616 u108 108)⟩,⟨(R u85 Z1069 85),(R u56 Z2768 56),(R Z4124 u107 107),(R u85 Z1069 85)⟩,⟨Z1507,Z3439,Z1507,Z1507⟩⟩,⟨⟨(R Z190 u84 84),(R u37 Z1910 37),Z3916,(R Z190 u84 84)⟩,⟨Z787,Z2359,Z4041,Z787⟩,⟨(R u21 Z1144 21),(R u57 Z2923 57),(R Z4146 u114 114),(R u21 Z1144 21)⟩,⟨Z1540,Z3572,Z1540,Z1540⟩⟩,⟨⟨Z465,(R u101 Z1987 101),Z3935,Z465⟩,⟨Z821,(R u127 Z2416 127),(R Z4063 u91 91),Z821⟩,⟨Z1222,(R Z3180 u64 64),Z1222,Z1222⟩,⟨(R Z1627 u28 28),Z3661,(R Z1627 u28 28),(R Z1627 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1724,Z3792,(R u1 Z43 1)⟩,⟨Z531,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3976,Z531⟩,⟨(R u20 Z946 20),(R (R Z2618 u52 52) u59 59),Z4092,(R u20 Z946 20)⟩,⟨(R (R Z1364 u28 28) u59 59),Z3327,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨Z141,(R (R Z1868 u108 108) u116 116),Z3875,Z141⟩,⟨Z648,(R u101 Z2311 101),(R Z4002 u114 114),Z648⟩,⟨(R u21 Z1080 21),(R u56 Z2812 56),(R Z4128 u107 107),(R u21 Z1080 21)⟩,⟨Z1514,Z3510,Z1514,Z1514⟩⟩,⟨⟨Z335,(R u101 Z1934 101),Z3921,Z335⟩,⟨Z793,(R u106 Z2367 106),Z4045,Z793⟩,⟨Z1182,(R u57 Z2947 57),(R Z4157 u124 124),Z1182⟩,⟨Z1547,Z3614,Z1547,Z1547⟩⟩,⟨⟨(R u106 Z495 106),(R u56 Z2027 56),Z3944,(R u106 Z495 106)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u127 Z2428 127),(R Z4069 u107 107),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u57 Z1242 57),(R (R Z3205 u122 122) u125 125),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z1632 u28 28) u64 64),Z3694,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1656,Z3759,(R u65 Z21 65)⟩,⟨(R u106 Z500 106),Z2042,(R Z3951 u107 107),(R u106 Z500 106)⟩,⟨(R u20 Z894 20),(R Z2484 u108 108),Z4074,(R u20 Z894 20)⟩,⟨(R Z1309 u28 28),(R u127 (R Z3261 u125 125) 127),(R Z1309 u28 28),(R Z1309 u28 28)⟩⟩,⟨⟨(R u65 Z68 65),Z1765,Z3830,(R u65 Z68 65)⟩,⟨(R (R Z564 u91 91) u107 107),(R Z2196 u59 59),(R Z3986 u91 91),(R (R Z564 u91 91) u107 107)⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u101 (R u85 Z2736 85) 101),(R Z4104 u107 107),(R (R (R u20 Z1014 20) u28 28) u52 52)⟩,⟨(R (R (R Z1445 u84 84) u91 91) u124 124),Z3341,(R (R (R Z1445 u84 84) u91 91) u124 124),(R (R (R Z1445 u84 84) u91 91) u124 124)⟩⟩,⟨⟨Z163,(R u101 Z1891 101),Z3895,Z163⟩,⟨Z723,Z2333,Z4013,Z723⟩,⟨(R u85 Z1108 85),(R u56 Z2863 56),Z4135,(R u85 Z1108 85)⟩,⟨Z1519,Z3524,Z1519,Z1519⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1941 101),Z3927,(R u1 Z408 1)⟩,⟨Z808,(R u106 Z2374 106),(R Z4052 u91 91),Z808⟩,⟨(R u56 (R u20 Z1195 20) 56),(R u57 Z2955 57),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z1559,Z3620,Z1559,Z1559⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u37 (R u1 Z1666 1) 37),Z3776,(R u65 Z26 65)⟩,⟨(R u106 Z505 106),Z2052,(R Z3958 u124 124),(R u106 Z505 106)⟩,⟨(R u20 Z899 20),Z2560,Z4080,(R u20 Z899 20)⟩,⟨(R Z1314 u28 28),Z3306,(R Z1314 u28 28),(R Z1314 u28 28)⟩⟩,⟨⟨(R u1 Z92 1),Z1788,Z3859,(R u1 Z92 1)⟩,⟨Z612,(R u44 Z2231 44),Z3992,Z612⟩,⟨(R u85 Z1061 85),(R u56 Z2765 56),Z4109,(R u85 Z1061 85)⟩,⟨Z1503,Z3427,Z1503,Z1503⟩⟩,⟨⟨Z178,(R u101 (R Z1904 u69 69) 101),(R Z3908 u107 107),Z178⟩,⟨Z780,Z2349,Z4037,Z780⟩,⟨(R u21 Z1131 21),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R (R Z4141 u114 114) u115 115),(R u21 Z1131 21)⟩,⟨Z1537,Z3564,Z1537,Z1537⟩⟩,⟨⟨(R u65 Z443 65),(R u37 Z1970 37),(R Z3932 u114 114),(R u65 Z443 65)⟩,⟨Z816,Z2400,(R (R Z4057 u91 91) u114 114),Z816⟩,⟨(R u56 (R u20 Z1201 20) 56),Z3158,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u127 Z1588 127),Z3641,(R u127 Z1588 127),(R u127 Z1588 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 (R u65 Z1692 65) 101),Z3784,(R (R u65 Z34 65) u69 69)⟩,⟨Z522,(R u57 Z2080 57),(R Z3971 u107 107),Z522⟩,⟨(R u20 Z941 20),(R Z2567 u52 52),Z4086,(R u20 Z941 20)⟩,⟨(R (R Z1339 u89 89) u122 122),Z3322,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z118 65),(R u44 Z1836 44),Z3864,(R u65 Z118 65)⟩,⟨(R Z617 u108 108),(R u44 Z2242 44),Z3999,(R Z617 u108 108)⟩,⟨(R u85 Z1073 85),Z2770,(R (R Z4125 u107 107) u114 114),(R u85 Z1073 85)⟩,⟨Z1510,Z3488,Z1510,Z1510⟩⟩,⟨⟨Z261,(R u37 Z1911 37),Z3918,Z261⟩,⟨Z789,(R u106 Z2361 106),(R Z4042 u114 114),Z789⟩,⟨(R u85 Z1157 85),(R u57 Z2925 57),(R Z4149 u115 115),(R u85 Z1157 85)⟩,⟨Z1541,Z3577,Z1541,Z1541⟩⟩,⟨⟨Z471,(R u101 Z1995 101),(R Z3937 u124 124),Z471⟩,⟨Z822,Z2417,Z4065,Z822⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z3181 u64 64),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z1628 u28 28) u64 64),Z3665,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1734 u42 42),Z3823,(R u1 Z44 1)⟩,⟨Z532,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R Z3978 u124 124),Z532⟩,⟨Z954,(R (R Z2619 u52 52) u59 59),(R Z4097 u124 124),Z954⟩,⟨(R (R Z1365 u28 28) u59 59),Z3328,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u20 Z147 20),(R (R Z1869 u108 108) u116 116),Z3876,(R u20 Z147 20)⟩,⟨(R Z665 u69 69),(R u101 Z2317 101),(R Z4004 u115 115),(R Z665 u69 69)⟩,⟨Z1102,(R u56 Z2813 56),(R (R Z4130 u107 107) u124 124),Z1102⟩,⟨Z1515,Z3512,Z1515,Z1515⟩⟩,⟨⟨Z344,(R u101 Z1936 101),Z3923,Z344⟩,⟨Z796,(R u106 Z2368 106),(R Z4047 u124 124),Z796⟩,⟨(R u20 Z1187 20),(R u57 Z2948 57),Z4159,(R u20 Z1187 20)⟩,⟨Z1550,Z3615,Z1550,Z1550⟩⟩,⟨⟨Z496,(R u56 Z2028 56),(R Z3945 u91 91),Z496⟩,⟨(R u21 (R u1 Z847 1) 21),Z2435,Z4070,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u57 Z1245 57),(R (R Z3206 u122 122) u125 125),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1646,Z3716,Z1646,Z1646⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1657,Z3763,(R u65 Z22 65)⟩,⟨(R u106 Z501 106),Z2046,Z3952,(R u106 Z501 106)⟩,⟨(R u20 Z896 20),(R Z2486 u108 108),(R Z4076 u124 124),(R u20 Z896 20)⟩,⟨(R Z1310 u28 28),(R u127 Z3293 127),(R Z1310 u28 28),(R Z1310 u28 28)⟩⟩,⟨⟨(R u65 Z70 65),Z1773,Z3832,(R u65 Z70 65)⟩,⟨Z565,(R u44 Z2228 44),Z3987,Z565⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R u101 (R u85 Z2742 85) 101),Z4105,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨(R u21 Z1449 21),Z3351,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z172,(R u101 Z1894 101),Z3899,Z172⟩,⟨Z774,Z2339,Z4014,Z774⟩,⟨(R u85 Z1109 85),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4136,(R u85 Z1109 85)⟩,⟨Z1520,Z3525,Z1520,Z1520⟩⟩,⟨⟨(R u1 Z414 1),Z1958,Z3928,(R u1 Z414 1)⟩,⟨Z809,Z2382,(R Z4053 u91 91),Z809⟩,⟨(R u56 Z1197 56),(R (R (R (R Z3074 u28 28) u52 52) u59 59) u64 64),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1565,Z3632,Z1565,Z1565⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u37 (R u1 Z1672 1) 37),Z3778,(R u65 Z27 65)⟩,⟨Z512,Z2055,Z3959,Z512⟩,⟨Z908,(R Z2562 u52 52),(R Z4083 u107 107),Z908⟩,⟨(R (R Z1336 u89 89) u122 122),Z3317,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z102 1),Z1798,Z3860,(R u1 Z102 1)⟩,⟨(R Z613 u108 108),(R u44 Z2232 44),Z3994,(R Z613 u108 108)⟩,⟨(R u85 Z1064 85),(R u56 Z2766 56),(R Z4111 u124 124),(R u85 Z1064 85)⟩,⟨Z1504,Z3432,Z1504,Z1504⟩⟩,⟨⟨Z182,(R u37 Z1906 37),Z3909,Z182⟩,⟨Z782,(R u106 Z2356 106),Z4038,Z782⟩,⟨(R u21 Z1133 21),(R u57 Z2915 57),(R Z4143 u114 114),(R u21 Z1133 21)⟩,⟨Z1538,Z3568,Z1538,Z1538⟩⟩,⟨⟨Z459,(R u101 Z1985 101),(R Z3933 u115 115),Z459⟩,⟨Z819,(R u127 Z2411 127),(R Z4060 u91 91),Z819⟩,⟨(R u56 Z1202 56),Z3178,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u127 Z1589 127),Z3649,(R u127 Z1589 127),(R u127 Z1589 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 (R u65 Z1698 65) 101),Z3786,(R u1 Z37 1)⟩,⟨Z528,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3972,Z528⟩,⟨(R u20 Z944 20),(R (R Z2615 u52 52) u59 59),(R Z4087 u114 114),(R u20 Z944 20)⟩,⟨(R Z1340 u122 122),Z3323,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1865 u108 108) u116 116),Z3866,(R u65 Z127 65)⟩,⟨Z619,(R u44 Z2243 44),Z4000,Z619⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2802 u114 114) u120 120),(R (R Z4126 u107 107) u115 115),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1512,Z3508,Z1512,Z1512⟩⟩,⟨⟨(R Z298 u69 69),(R u101 Z1932 101),Z3919,(R Z298 u69 69)⟩,⟨Z791,(R u106 Z2362 106),(R Z4043 u115 115),Z791⟩,⟨(R u85 Z1159 85),(R u57 Z2927 57),(R (R Z4151 u115 115) u124 124),(R u85 Z1159 85)⟩,⟨Z1542,Z3579,Z1542,Z1542⟩⟩,⟨⟨Z476,(R u101 Z2000 101),Z3938,Z476⟩,⟨Z823,(R u127 Z2418 127),Z4066,Z823⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z3182 u64 64),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z1629 u28 28) u64 64),Z3668,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u106 Z1749 106),Z3825,(R u1 Z45 1)⟩,⟨Z534,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3979,Z534⟩,⟨(R u20 Z990 20),(R u37 (R u21 Z2710 21) 37),(R Z4098 u124 124),(R u20 Z990 20)⟩,⟨(R (R Z1366 u28 28) u59 59),Z3331,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u20 Z155 20),(R (R Z1870 u108 108) u116 116),Z3878,(R u20 Z155 20)⟩,⟨(R Z666 u69 69),(R (R Z2325 u105 105) u125 125),Z4008,(R Z666 u69 69)⟩,⟨(R u85 Z1103 85),(R Z2832 u63 63),(R Z4131 u107 107),(R u85 Z1103 85)⟩,⟨Z1516,Z3515,Z1516,Z1516⟩⟩,⟨⟨Z353,(R u101 Z1937 101),(R Z3924 u91 91),Z353⟩,⟨Z797,Z2369,Z4048,Z797⟩,⟨(R u56 (R u20 Z1189 20) 56),(R u57 Z2950 57),(R Z4165 u124 124),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z1553,Z3616,Z1553,Z1553⟩⟩,⟨⟨Z497,(R u56 Z2030 56),Z3946,Z497⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z2459 u64 64),(R Z4071 u114 114),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u57 Z1248 57),(R (R Z3207 u122 122) u125 125),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1648,Z3724,Z1648,Z1648⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2742574 ok2742574)
