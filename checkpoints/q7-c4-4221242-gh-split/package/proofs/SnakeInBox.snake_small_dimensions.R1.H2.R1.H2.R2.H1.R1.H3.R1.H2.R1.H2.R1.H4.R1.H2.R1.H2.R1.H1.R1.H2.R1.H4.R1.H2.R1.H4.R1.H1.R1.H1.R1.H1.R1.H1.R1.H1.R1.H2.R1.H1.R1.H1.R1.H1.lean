import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2742959 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 127005875364007) (lf 14765670596) (lf 3195139)) (node (lf 918820095555379332) (lf 12148170899) (lf 123710025195735) (lf 3408201)) (node (lf 84022336846697872777953286) (lf 1135011022429913244) (lf 1941613) (lf 3375485)) (node (lf 103914654638229) (lf 5436448837) (lf 7986798647) (lf 103914654638229))) (node (node (lf 13221568645) (lf 163831125229612) (lf 999917328870719638) (lf 3211543)) (node (lf 7674638256168252850312) (lf 11437260579116744491030) (lf 1843297) (lf 3490135)) (node (lf 118209782210711) (lf 4899512325) (lf 131407143362735) (lf 98966247473176)) (node (lf 8191075032088930599054) (lf 7449747535) (lf 206716307161204) (lf 8191075032088930599054))) (node (node (lf 11208302727) (lf 15906349229) (lf 68725987057755) (lf 3375401)) (node (lf 29139004465157) (lf 101717107974297) (lf 1153045214564843680) (lf 3375461)) (node (lf 1261025489527685128) (lf 113812943986823) (lf 958515) (lf 126454441230366)) (node (lf 88521357631633) (lf 5436465225) (lf 2072701) (lf 88521357631633))) (node (node (lf 4899086345) (lf 16040452239) (lf 139103322218701) (lf 3359031)) (node (lf 12147990677) (lf 33539064504349) (lf 131407277777063) (lf 3408241)) (node (lf 120407194837147) (lf 1477224663142137864) (lf 2056403) (lf 2064508)) (node (lf 3557072901) (lf 123709085524113) (lf 17248936159) (lf 3557072901)))) (node (node (node (lf 9798992004) (lf 126456052433063) (lf 14765555860) (lf 3293443)) (node (lf 113809185431687) (lf 11363464594523139899412) (lf 123710025162911) (lf 3539273)) (node (lf 118207768879251) (lf 34638576148511) (lf 8389501005) (lf 3473789)) (node (lf 6936696433977169445004) (lf 7315628109) (lf 16712130775) (lf 6936696433977169445004))) (node (node (lf 11074183301) (lf 12483674284) (lf 9076798001593970114710) (lf 3408153)) (node (lf 10134659219) (lf 11437512784544503480342) (lf 1585320401457348688) (lf 3490139)) (node (lf 7896026205551489900690) (lf 13490495621) (lf 7449976881) (lf 126454038577176)) (node (lf 8191210140077751713934) (lf 14027448519) (lf 140754200477928) (lf 8191210140077751713934))) (node (node (lf 11208417415) (lf 4228259887) (lf 53332555702301) (lf 3522857)) (node (lf 10268876947) (lf 101717040857240) (lf 1884387) (lf 3506533)) (node (lf 101715631349909) (lf 127008023109831) (lf 974899) (lf 126455917625396)) (node (lf 123705863954577) (lf 53331750395921) (lf 14020088513050675216444) (lf 123705863954577))) (node (node (lf 110511187370119) (lf 401425) (lf 14832738461) (lf 3522871)) (node (lf 17044108140563) (lf 68723570810925) (lf 127008828350631) (lf 3506545)) (node (lf 981886983952621714) (lf 1044949476249747652) (lf 1728691) (lf 123159664394326)) (node (lf 11544076420) (lf 6107619411) (lf 1153058960071049406) (lf 11544076420)))) (node (node (node (lf 4630585349) (lf 3288653833) (lf 12618104422856248672326) (lf 3514795)) (node (lf 113811198828687) (lf 11363716799950764670996) (lf 14967070935) (lf 3260747)) (node (lf 100615582834823) (lf 12819325087) (lf 16913375436) (lf 83572547584016)) (node (lf 1302559) (lf 14832738501) (lf 2023607) (lf 1302559))) (node (node (lf 1543577607) (lf 7315365933) (lf 104576584825608357357961242) (lf 3522841)) (node (lf 7748434236364146507923) (lf 105015777091735) (lf 1585320401323032608) (lf 3318163)) (node (lf 1253401) (lf 47834058006599) (lf 202317522370608) (lf 1277980)) (node (lf 18144022437905) (lf 14966972615) (lf 2056315) (lf 18144022437905))) (node (node (lf 1122313) (lf 7449600047) (lf 12839492372788972978204) (lf 3309867)) (node (lf 86321931657349) (lf 8254890043) (lf 1603345245595533348) (lf 3424615)) (node (lf 828746454143238280) (lf 1035941177416278150) (lf 811091) (lf 126456051843126)) (node (lf 123705863905425) (lf 6510223377) (lf 1153060609606910172) (lf 123705863905425))) (node (node (lf 110511187435657) (lf 1466419) (lf 53332690034775) (lf 3350935)) (node (lf 30238650343447) (lf 103916399665309) (lf 8781695141208057757862) (lf 3408249)) (node (lf 51129505521685) (lf 1044949476249731208) (lf 8121131061) (lf 138553901154406)) (node (lf 6912598055) (lf 1728659) (lf 1126035162746568894) (lf 6912598055)))) (node (node (node (lf 4630814725) (lf 162730942447624) (lf 12618104422856248573974) (lf 3522833)) (node (lf 82209907429036952849055752) (lf 828761849185206420) (lf 122609976598687) (lf 3293521)) (node (lf 118208171532435) (lf 12819226783) (lf 7449927727) (lf 109960827043856)) (node (lf 122606352326811) (lf 14832738445) (lf 2039929) (lf 122606352326811))) (node (node (lf 4764917767) (lf 15906250925) (lf 16846151899) (lf 3211559)) (node (lf 29139004465171) (lf 9076653869361651925142) (lf 1153045214564942032) (lf 3473761)) (node (lf 18143619751945) (lf 56630687883271) (lf 974965) (lf 126454307012636)) (node (lf 53328528777241) (lf 16040714383) (lf 16980599003) (lf 53328528777241))) (node (node (lf 40133852209157) (lf 12819226791) (lf 14832853149) (lf 3424565)) (node (lf 10268876933) (lf 12819325083) (lf 13208400242012121219110) (lf 3211631)) (node (lf 10404369013426501156891) (lf 1477224663142154308) (lf 2023651) (lf 1753174)) (node (lf 1008894837687255184) (lf 123709085573265) (lf 1153060608667254972) (lf 1008894837687255184))) (node (node (lf 95118293082253) (lf 3959873587) (lf 53332689936415) (lf 3342661)) (node (lf 47832447000599) (lf 139100905971885) (lf 136904835915977) (lf 3506553)) (node (lf 85837127663781805736280084) (lf 1794253) (lf 8121147495) (lf 85837127663781805736280084)) (node (lf 56628540203047) (lf 14832787653) (lf 141304224751841) (lf 56628540203047))))) (node (node (node (node (lf 1106053) (lf 127005338427527) (lf 14765670548) (lf 3227907)) (node (lf 918828891648401540) (lf 12550856883) (lf 15101321435) (lf 3424585)) (node (lf 84023517546408279781031942) (lf 1135011022429847708) (lf 1024109) (lf 3391869)) (node (lf 121508719763613) (lf 6241787981) (lf 7986667575) (lf 121508719763613))) (node (node (lf 10000375941) (lf 1433773) (lf 1108007568553951382) (lf 3277079)) (node (lf 7674638256168252833928) (lf 11437512784544503578662) (lf 53332690051105) (lf 3539287)) (node (lf 118209782145159) (lf 1459208065542299652) (lf 16040714415) (lf 100065759117336)) (node (lf 8191210140627843104918) (lf 6375989319) (lf 25233924214) (lf 8191210140627843104918))) (node (node (lf 13355786375) (lf 15906218125) (lf 53332555816989) (lf 3408169)) (node (lf 10182728842672787832836) (lf 136901614297269) (lf 1153045214430625952) (lf 3391845)) (node (lf 1261025489527668744) (lf 127008023060679) (lf 1007735) (lf 138549069316126)) (node (lf 123705863954589) (lf 6510223439) (lf 68726792364093) (lf 123705863954589))) (node (node (lf 4899151881) (lf 1450033) (lf 123709890863261) (lf 3408183)) (node (lf 12147925125) (lf 68723570860085) (lf 128108608413863) (lf 3441009)) (node (lf 120407060603027) (lf 128106595147973) (lf 2056371) (lf 123158724870216)) (node (lf 434213) (lf 1008921229322191048) (lf 17248936127) (lf 434213)))) (node (node (node (lf 1089541) (lf 126455515504774) (lf 1761367) (lf 3326211)) (node (lf 96217938927759) (lf 11363716799950764785700) (lf 15101321423) (lf 3162443)) (node (lf 87421443301511) (lf 34638307647519) (lf 8389500973) (lf 3506557)) (node (lf 8117414157133615939732) (lf 14027432133) (lf 16712130743) (lf 8117414157133615939732))) (node (node (lf 13221666949) (lf 4094042157) (lf 1794139) (lf 3424537)) (node (lf 10403094675) (lf 93696104730988573316399126) (lf 1585320401457348640) (lf 3178845)) (node (lf 7896026202252887867526) (lf 13758931077) (lf 7449747505) (lf 138548666662936)) (node (lf 1318945) (lf 14966989007) (lf 1153058410315186360) (lf 1318945))) (node (node (lf 13355901063) (lf 7449485359) (lf 68725987057693) (lf 3162411)) (node (lf 99516339626131) (lf 136351858475160) (lf 7315431461) (lf 3539301)) (node (lf 101715094446217) (lf 127007486173319) (lf 1007715) (lf 1490998)) (node (lf 88521223381137) (lf 6510223433) (lf 14020088513050138345532) (lf 88521223381137))) (node (node (lf 84122371432581) (lf 11879694508) (lf 16980353181) (lf 3178813)) (node (lf 30238247673875) (lf 68723570810909) (lf 131407143297191) (lf 3539313)) (node (lf 1286173) (lf 936859236700815496) (lf 1126035161941164210) (lf 136353804124246)) (node (lf 12080947332) (lf 5839151123) (lf 1153058960070918334) (lf 12080947332)))) (node (node (node (lf 2483134469) (lf 3288637449) (lf 12617996332616565440534) (lf 3522821)) (node (lf 927837190414786694) (lf 103916265447573) (lf 122610245099679) (lf 3293515)) (node (lf 118207768879239) (lf 105015642808479) (lf 15906472108) (lf 85771570872336)) (node (lf 52229017165847) (lf 15906480325) (lf 16577781975) (lf 52229017165847))) (node (node (lf 2617319431) (lf 11879686309) (lf 14967087323) (lf 3277083)) (node (lf 1220629) (lf 101717107859607) (lf 123710025212113) (lf 3375457)) (node (lf 18143619768341) (lf 56630687899719) (lf 1657385143260282928) (lf 109961632350236)) (node (lf 53328528793625) (lf 16040714439) (lf 8389615707) (lf 53328528793625))) (node (node (lf 1677795335) (lf 11879702695) (lf 15101305051) (lf 3326251)) (node (lf 99516339658901) (lf 8254873627) (lf 1603345246266621988) (lf 3457383)) (node (lf 828750302635278472) (lf 1035945575865442438) (lf 811059) (lf 136351656640566)) (node (lf 725166411895472272) (lf 101553310987325458780586000) (lf 1153060609606910140) (lf 725166411895472272))) (node (node (lf 684626317392527492) (lf 3691421747) (lf 53332690034719) (lf 3547567)) (node (lf 47830836387863) (lf 139100906021045) (lf 9076843046387410583718) (lf 3424633)) (node (lf 51129505521677) (lf 745549) (lf 1024117) (lf 138555109113976)) (node (lf 3691307015) (lf 14698602707) (lf 17249050873) (lf 3691307015)))) (node (node (node (lf 78582687194285503361908741) (lf 162730942431240) (lf 103367511432038389123694614) (lf 3490067)) (node (lf 7674566190327676371080) (lf 846776247694688404) (lf 14967038111) (lf 3359063)) (node (lf 118209782145171) (lf 860289795624386718) (lf 1648378493358686254) (lf 117657408552976)) (node (lf 105014166282391) (lf 15906480269) (lf 206716307161204) (lf 105014166282391))) (node (node (lf 4765048839) (lf 12684992677) (lf 14698569883) (lf 3227943)) (node (lf 15944596496389) (lf 9076626847213796245654) (lf 1013431976714698912) (lf 3490145)) (node (lf 10330320810210796666888) (lf 12027736546106405347334) (lf 1007733) (lf 138548935098396)) (node (lf 53328528777233) (lf 8781650092566125265038) (lf 16980598971) (lf 53328528777233))) (node (node (lf 4899020805) (lf 11745419407) (lf 15101305037) (lf 3473717)) (node (lf 12147957909) (lf 16845889723) (lf 13208400238163494748198) (lf 3285391)) (node (lf 10404369013426501148690) (lf 12101424440460528091144) (lf 2023635) (lf 1835104)) (node (lf 1351717) (lf 123709085556937) (lf 17249034479) (lf 1351717))) (node (node (lf 112710479126669) (lf 3691405331) (lf 52232909938719) (lf 3227975)) (node (lf 47832446984211) (lf 139100905971869) (lf 16644907238) (lf 3539321)) (node (lf 85837127663781805736230924) (lf 1794255) (lf 8121147479) (lf 85837127663781805736230924)) (node (lf 56628540137479) (lf 14832787605) (lf 141304157634784) (lf 56628540137479))))) (node (node (node (node (lf 1204357) (lf 127005875298439) (lf 14094467220) (lf 3252619)) (node (lf 918828892453707908) (lf 12282388627) (lf 123710025162959) (lf 3457353)) (node (lf 87421443301523) (lf 1135011022027194524) (lf 893005) (lf 3416479)) (node (lf 121506572181645) (lf 7315529805) (lf 2040055) (lf 121506572181645))) (node (node (lf 11074117765) (lf 1532077) (lf 1108003719927611542) (lf 3326231)) (node (lf 1543675923) (lf 11437512784544503578646) (lf 53332689952801) (lf 3359067)) (node (lf 6715326495144419672198) (lf 13758963909) (lf 131407076245678) (lf 1245208)) (node (lf 8191210140627843104910) (lf 7449731143) (lf 25233924212) (lf 8191210140627843104910))) (node (node (lf 11208351879) (lf 8707709976289488437388) (lf 68725718605853) (lf 3424553)) (node (lf 10182836931262867980292) (lf 136901614297241) (lf 1859683) (lf 3424613)) (node (lf 101715094462613) (lf 118210990497927) (lf 974947) (lf 1474612)) (node (lf 88521357598865) (lf 5436448841) (lf 14020088513050675347548) (lf 88521357598865))) (node (node (lf 84122371432583) (lf 401455) (lf 139103322218653) (lf 3473719)) (node (lf 6641530511650192507012) (lf 68723570860061) (lf 131407143526599) (lf 3457393)) (node (lf 981886983952629915) (lf 110514274869385) (lf 1859795) (lf 126457259802696)) (node (lf 303109) (lf 1008921229322190992) (lf 17248805055) (lf 303109)))) (node (node (node (lf 872488965) (lf 3288653861) (lf 52232641470535) (lf 3350935)) (node (lf 113810124972175) (lf 11363716799950764785684) (lf 123710025097375) (lf 3195211)) (node (lf 100615985504407) (lf 1432179320012783646) (lf 8389501005) (lf 3539325)) (node (lf 8117414155484147122316) (lf 14832771277) (lf 2023655) (lf 8117414155484147122316))) (node (node (lf 13221798021) (lf 4094009381) (lf 6376104027) (lf 3473689)) (node (lf 14161191059) (lf 105015777091763) (lf 12986944728738600452128) (lf 3277149)) (node (lf 7896026205551489900678) (lf 112163609419908) (lf 7315529777) (lf 86871887822876)) (node (lf 18144022470681) (lf 16040730831) (lf 140754200477880) (lf 18144022470681))) (node (node (lf 13356032135) (lf 4228243495) (lf 68725718491165) (lf 3244331)) (node (lf 10537312403) (lf 136351858458776) (lf 1603345246266867780) (lf 3359079)) (node (lf 720660063086346376) (lf 127008023044231) (lf 1007699) (lf 117659958689846)) (node (lf 123705863938201) (lf 53331750363153) (lf 114852565098911132447113276) (lf 123705863938201))) (node (node (lf 110510650499205) (lf 11879694480) (lf 9298167940976811278492) (lf 3326269)) (node (lf 47830433718291) (lf 68723570745373) (lf 9076870068535266394310) (lf 3252619)) (node (lf 33537319477275) (lf 1044945627757707400) (lf 8389599349) (lf 136354475212896)) (node (lf 1368103) (lf 1761491) (lf 1153058959534047422) (lf 1368103)))) (node (node (node (lf 2483200005) (lf 162730942447652) (lf 12618104422856248672278) (lf 3547567)) (node (lf 927837191354310790) (lf 846777897163571364) (lf 14967070879) (lf 3342667)) (node (lf 118209782161559) (lf 12819292335) (lf 1957999) (lf 86871082516496)) (node (lf 52231030448159) (lf 13758931085) (lf 16577781943) (lf 52231030448159))) (node (node (lf 4764803079) (lf 12685025453) (lf 16846135515) (lf 3293467)) (node (lf 15944596496403) (lf 7010591510958326464662) (lf 123709890896033) (lf 3408225)) (node (lf 13745439023113) (lf 47833655336967) (lf 202317522141232) (lf 117658213859356)) (node (lf 53328528793617) (lf 13893165199) (lf 8389615675) (lf 53328528793617))) (node (node (lf 4899020807) (lf 12819243183) (lf 123709890977949) (lf 3375413)) (node (lf 10537345173) (lf 12819341499) (lf 1892455) (lf 3506535)) (node (lf 828750302635262088) (lf 1646665) (lf 679987) (lf 138550679928886)) (node (lf 1008894837821505688) (lf 123709085573321) (lf 1153060609606779068) (lf 1008894837821505688))) (node (node (lf 900803497552822404) (lf 3959857203) (lf 53332690001999) (lf 3178821)) (node (lf 30238247673863) (lf 139100906021021) (lf 9076870068535266164902) (lf 3449251)) (node (lf 51131384602653) (lf 181425459019852) (lf 8389566517) (lf 51131384602653)) (node (lf 6912663591) (lf 14430134419) (lf 17249050849) (lf 6912663591)))) (node (node (node (lf 10000343173) (lf 385069) (lf 122609976533143) (lf 3178773)) (node (lf 7674638247921714299016) (lf 846777897163456660) (lf 14966972575) (lf 3408215)) (node (lf 100615985488007) (lf 1613893) (lf 16040911055) (lf 126453501706256)) (node (lf 105014032031895) (lf 1695823) (lf 206716307161204) (lf 105014032031895))) (node (node (lf 9597689991) (lf 11611185293) (lf 9224371956933029675162) (lf 3309863)) (node (lf 29139004497941) (lf 9076653869361651826838) (lf 1153045214564941984) (lf 3514795)) (node (lf 1261025489527685140) (lf 118211393167559) (lf 958563) (lf 1294366)) (node (lf 53328528744465) (lf 1712209) (lf 2056411) (lf 53328528744465))) (node (node (lf 1677860873) (lf 16040452263) (lf 16980386013) (lf 3506485)) (node (lf 99516339626117) (lf 9224227824150620029082) (lf 13208400242012120989734) (lf 3309935)) (node (lf 87421711769747) (lf 1477220814650114056) (lf 2023603) (lf 1884262)) (node (lf 3557138469) (lf 114912724066449) (lf 17249034431) (lf 3557138469))) (node (node (lf 95118293049477) (lf 12282405043) (lf 52232641437727) (lf 3342663)) (node (lf 47832447049751) (lf 139100905906333) (lf 15638249672) (lf 3187075)) (node (lf 121506572230797) (lf 14631420108) (lf 8121147447) (lf 121506572230797)) (node (lf 10847144912193109417990) (lf 14161584277) (lf 3162371) (lf 10847144912193109417990))))) (node (node (node (node (lf 1204359) (lf 100067236438150) (lf 120960373522580) (lf 3260675)) (node (lf 87420906365063) (lf 1482805) (lf 15101321431) (lf 3490121)) (node (lf 100615582834835) (lf 1564735) (lf 892973) (lf 3441021)) (node (lf 121508719730829) (lf 6241755205) (lf 16712130791) (lf 121508719730829))) (node (node (lf 13221601413) (lf 1532079) (lf 1108007568553853078) (lf 3375385)) (node (lf 82814444134824463330082835) (lf 11437512780695877238806) (lf 53332555735073) (lf 3391835)) (node (lf 7895918115861830975622) (lf 112713432342661) (lf 7449976913) (lf 109961363914776)) (node (lf 8191210140627843072142) (lf 7449862223) (lf 141303956185273) (lf 8191210140627843072142))) (node (node (lf 13355835527) (lf 3288719399) (lf 68725987057741) (lf 3457321)) (node (lf 99516071190675) (lf 136901614280857) (lf 843875) (lf 3457381)) (node (lf 101715094462601) (lf 127007083520135) (lf 974931) (lf 109963242962996)) (node (lf 123705863954585) (lf 6510223437) (lf 14020088513050675347516) (lf 123705863954585))) (node (node (lf 110510650499207) (lf 401453) (lf 16980353229) (lf 3506487)) (node (lf 1237015) (lf 33538661785629) (lf 131407143526567) (lf 3482023)) (node (lf 981886983818403986) (lf 128106595131529) (lf 1859763) (lf 138551887888456)) (node (lf 3557072901) (lf 1728595) (lf 1153058960071049438) (lf 3557072901)))) (node (node (node (lf 1409359877) (lf 2617548809) (lf 52232641372183) (lf 3416479)) (node (lf 113810124955783) (lf 11363716796102272647188) (lf 15101321375) (lf 3244363)) (node (lf 118208171548823) (lf 12819325111) (lf 139104127393965) (lf 3383707)) (node (lf 8117414157133615890572) (lf 15906513101) (lf 2023639) (lf 8117414157133615890572))) (node (node (lf 1105927) (lf 7315234853) (lf 8255135771) (lf 3490073)) (node (lf 10403111059) (lf 105015777091751) (lf 1585320401457250336) (lf 3211615)) (node (lf 7896026205551422750854) (lf 1630279) (lf 202317522370640) (lf 100066027552796)) (node (lf 53328528793629) (lf 14027448463) (lf 136905708339384) (lf 53328528793629))) (node (node (lf 7305658333200028598407) (lf 7449468967) (lf 12839366271999406604316) (lf 3260715)) (node (lf 12147925139) (lf 4228358203) (lf 1603345246266867748) (lf 3408231)) (node (lf 828750302635278484) (lf 963883583378350214) (lf 1007667) (lf 123157516910646)) (node (lf 123705863938193) (lf 5436416017) (lf 14020088509751603462204) (lf 123705863938193))) (node (node (lf 110511187370117) (lf 11879678096) (lf 1826911) (lf 3277119)) (node (lf 17044108140551) (lf 11658617006051033448476) (lf 9076870068535266394278) (lf 3375481)) (node (lf 33537319477269) (lf 1044949476249747592) (lf 991349) (lf 138553498501216)) (node (lf 3691372583) (lf 1794259) (lf 1153056760510791870) (lf 3691372583)))) (node (node (node (lf 4630683653) (lf 162730271342600) (lf 12618104419007622332438) (lf 3383707)) (node (lf 1187857) (lf 846777897163571348) (lf 14967038159) (lf 3178833)) (node (lf 100615985488019) (lf 12819292319) (lf 7449927759) (lf 1179664)) (node (lf 105014166282395) (lf 15906611405) (lf 16577650871) (lf 105014166282395))) (node (node (lf 2617434119) (lf 11879686285) (lf 14832853147) (lf 3490077)) (node (lf 29138736029715) (lf 9076653869361651925158) (lf 141302345474209) (lf 3440993)) (node (lf 18143619768329) (lf 56630687948871) (lf 202317387923504) (lf 123155772080156)) (node (lf 18143888220177) (lf 16040845519) (lf 2072827) (lf 18143888220177))) (node (node (lf 1677795333) (lf 16040468655) (lf 16980353243) (lf 3391797)) (node (lf 99516071190661) (lf 12685107355) (lf 13208400242012121219142) (lf 3539303)) (node (lf 50029859676187) (lf 44535120453641) (lf 2056439) (lf 1638472)) (node (lf 1008894837821505680) (lf 114912858284177) (lf 1139548160517701820) (lf 1008894837821505680))) (node (node (lf 86321394720901) (lf 3557187603) (lf 53332690001951) (lf 3227973)) (node (lf 47830433718279) (lf 103915996946589) (lf 9076870067985174806694) (lf 3473785)) (node (lf 51131384569877) (lf 1695949) (lf 958517) (lf 51131384569877)) (node (lf 6912532487) (lf 14698569875) (lf 17249018081) (lf 6912532487)))) (node (node (node (lf 11074084997) (lf 483375) (lf 1108007568553951430) (lf 3277077)) (node (lf 7674638256168252850316) (lf 1499191) (lf 8265145767599913156766) (lf 3473751)) (node (lf 118208171532423) (lf 5167980613) (lf 16040911023) (lf 138548129792016)) (node (lf 7010483411371519295630) (lf 5436465223) (lf 206716307161204) (lf 7010483411371519295630))) (node (node (lf 10134560903) (lf 15906218149) (lf 1810525) (lf 3326247)) (node (lf 29138736029701) (lf 9076653868811560468630) (lf 9445746397716005126304) (lf 3539297)) (node (lf 1261021641035644936) (lf 127007486189767) (lf 958547) (lf 109961766567966)) (node (lf 88521357631641) (lf 53331750412361) (lf 2056379) (lf 88521357631641))) (node (node (lf 40133852274697) (lf 16040583343) (lf 15101304989) (lf 3522869)) (node (lf 10537312389) (lf 1548349) (lf 131407277777095) (lf 3342703)) (node (lf 102815008792731) (lf 1477224663142154248) (lf 2056419) (lf 2031736)) (node (lf 368677) (lf 123709085556881) (lf 17249001711) (lf 368677))) (node (node (lf 112711552966797) (lf 12550840499) (lf 12913153249393756454942) (lf 3375433)) (node (lf 47832446984199) (lf 851282596235411612) (lf 16644907208) (lf 3219847)) (node (lf 121508719730843) (lf 1679437) (lf 7986798679) (lf 121508719730843)) (node (lf 100617059360903) (lf 14832672917) (lf 3187075) (lf 100617059360903))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaf23bac3330821 0x127a15ac2b50aba 0xaf620183ed07de 0x18ae31586f50d6d) (w 0x223bbc27d0571 0x1b0a3bcc06900de 0x1dee37086c38e0a 0x104e20c85470825)) (q (w 0x50431386170d36 0xe54041441988ee 0x151e23b84128107 0x1df62c78497083d) (w 0x19fc3bfc70f0d35 0x136c2a982a68f03 0x1e1638786608f07 0x1ad43c3c7050e05))) (q (q (w 0x1e2e25585c50f13 0x13ba049c2610125 0x179a3c6c55d0ace 0x189a3c7c55b0ac2) (w 0x5043c8c4150efe 0x10523cac05f0f27 0x223cbc5490aaa 0x100c0158799819a)) (q (w 0x1584201479b8802 0x9cc152479d8ba2 0x17423d0c0fd0f3f 0x163c21147a38b6e) (w 0x109a087c10f0f4b 0xcf4210c4210ab6 0xca420247a7890a 0x1eae2b087a981c6)))) (q (q (q (w 0x59a3d6c0bd0519 0x151a141c2850506 0x16142d7454781e6 0x1e8a3d7c1490ebe) (w 0x17e43ad47b18be6 0x131c26b47b38ec2 0x1ede06d84028f6b 0x1a323dcc5f30ec1)) (q (w 0x16dc2ea47bb8dfe 0x1efe38786b28f7b 0x1f0627c85870b5d 0x16a23e1c1c70299) (w 0x161c27c87c58be6 0x196637a86588f8f 0x1a7a3e4c7b90ebd 0xae23e5c6d30dce))) (q (q (w 0x1a6a3e6c591062e 0x1f4620887cf8f7e 0x56a35dc6bd0d75 0x1d2a0adc42f05a6) (w 0xd0c21242d38f9a 0x1f4e1928400885f 0x109a3eac5b70ba5 0x109e2c7849b068a)) (q (w 0x4023ebc3450841 0xc9420446218c42 0x1f6e33082a28fb3 0x175a3eec273051d) (w 0xa223efc43f0a02 0x16b2144c2910a82 0x184431b42918b0a 0x194435886928c23))))) (q (q (q (q (w 0x16b231bc22106ea 0x162c2d647e18b12 0x33c14082968fc7 0x1f9e06780088fcb) (w 0x167a3f4c3450011 0x183432947eb8ade 0x1c1437846538442 0x1f742cf87ed8cae)) (q (w 0x1fc61f684028fdf 0x1fba3f9c5910571 0x154c26847ef8afa 0x1fde17d85d48feb) (w 0x1fba087c49b021d 0x11ac20147ef8ae2 0x1164234837c8ff3 0xdb41c5836e8ff7))) (q (q (w 0x189630686248ffb 0x10923ffc7050cad 0x3342044801868a 0x1fda401c32508d2) (w 0x167a3fbc46b0b6e 0xc3c11448058ae2 0x201e0e6875a861f 0x1bca404c5010bb1)) (q (w 0x1c3c366480b8dea 0x882407c6c1101b 0xe441be46518ca2 0xec4409c4331023) (w 0x10f240ac4c10986 0x220b1c3f702c6 0x5ea40bc1130212 0x1964383417b8896)))) (q (q (q (w 0xbac2e4828d0cb3 0x20662ba80bd0896 0x1c1a3cdc7fb0f35 0x19642e4481b8dea) (w 0x19660f185b10512 0xa6a40ec0e30fcd 0xe341818371003e 0x24192840908ce)) (q (w 0x15a41f783f106fa 0x208621a856a903f 0xc94004837d0502 0x207c20284030652) (w 0x37c204481f903a 0xdf40048469064a 0x208e3cd83ef07e2 0xdf4412c4690fb1))) (q (q (w 0xe34204482787de 0xdf43bc832506e2 0x17c23bcc3ef07e2 0xc941be8433086a) (w 0x1de63bc84050806 0x364414c0c90011 0x5323bcc7791057 0x10d4236482d80e2)) (q (w 0x1014201879b0656 0x20c62b085f0905f 0x204e20288130805 0x20bc2f8482b9056) (w 0x107408c800901c6 0x20ac211441d87da 0x20bc40b483387da 0x190a40bc3ed028a)))))) (q (q (q (q (q (w 0x552417c6570e0a 0x140c2e3483581a2 0x13419f8778906f 0x16ba3bcc4eb09c6) (w 0x20e627185870592 0x207c3cd80e1104d 0x207e1038223044e 0x207a413c29f0591)) (q (w 0x17c240fc5af0586 0x195c144483b860e 0x20fe0548008907b 0x100420184230056) (w 0x10e61f684350872 0x1eee1ba87bb0db1 0x1341a783ed0f35 0x19fc18e83589083))) (q (q (w 0x1adc37a86829087 0x12bc422c35f0d6f 0x21262db85e6908f 0x180a388c0610e21) (w 0x212e000864d0dda 0x1912426c2f90451 0x101a322c6e30dea 0xbcc426484f887e)) (q (w 0x6a40e0828285e7 0x17c20d4c2b9034e 0x1c0c2e4484d8ac6 0x1e242e447038c1e) (w 0x1efc33048518962 0x214e139828a8f7f 0x133a42ac6ed0d1d 0x9cc15148578a96)))) (q (q (q (w 0xbd417e822890b3 0x216e0f184d085fb 0x2c2305c60d0c15 0x1af4350460d8502) (w 0x85242ec6670d43 0x1e24258485f83c6 0x1f463e884aa90c3 0x16a2431c3cb0961)) (q (w 0x1e82432c58709c6 0x94c10347a18b06 0x21a62df822890cf 0x104c42ec85d054d) (w 0x21b628585c690d7 0x1a1a20cc0f30831 0x161c2d446878d7a 0x18c630a863090df))) (q (q (w 0xf4425748718286 0x1814301800090e7 0x181630b87da8c07 0xd7230bc05d0281) (w 0x9f414a47db80c6 0x192630a864890eb 0xd6a334c6150cd1 0xd7a1adc4b10d6e)) (q (w 0x21e603188778796 0x88230ac6150cbd 0x1adc258484b9096 0xf2c0de835a90f7) (w 0xd6e3ab871700c6 0x88243ec3cb06b1 0x15342e2464d8c9a 0x22062a584cc90ff))))) (q (q (q (q (w 0x8a2347c68f06e9 0x1cc4441c2f705e2 0x1b9637386e4910b 0x12c429b88878d72) (w 0x12540b0843c9113 0x1c14314488b8b7a 0x22360a186578cae 0x21dc3448649042d)) (q (w 0xa5a447c75700c6 0x8ec14b48918052 0x1a1637386849127 0xb0c43a48958c5a) (w 0x1dde1618776912f 0x244cc1b90e61 0x8522fec5ff0bfa 0x1b9c32345ff8c86))) (q (q (w 0x12aa44dc62d0c8f 0x217420b489d8372 0x228607a8140913f 0x4f220cc1b30831) (w 0x17a2451c0e70166 0x152415048a58b6e 0xaa618382a18552 0xa9a447c1e3111d)) (q (w 0x17cc43248a784e6 0x2cc21f84029153 0x223e44787449157 0x1342c3833f103d) (w 0xa9a40fc4e909c6 0xd6a456c4170aaa 0x61c0c1831d013e 0x15842018405087e)))) (q (q (q (w 0xd3c1d48725065e 0x161c18185f1009a 0x88c454881d09d6 0x94c12c825b044e) (w 0x13440f834f0762 0xd6e2aa841684a7 0x160c330869b1159 0xfb43cd83028cc3)) (q (w 0x22a402682530692 0x492129c2270446 0x10d42b58281083a 0x1014211839106fa) (w 0xd241f688130806 0x13a427584a10b0e 0x964026881d1152 0x20c4202441d8402))) (q (q (w 0x213414d81e9005a 0x88c40e84eb0b0e 0xd3c1d8825304b2 0x94e026881f083a) (w 0x94c10382c30b5d 0x94e271804d0b0e 0x50a20ec3170be1 0x78c10b44e9817e)) (q (w 0x1e6e0ae818a8d37 0x204e0268823069d 0x210240fc54f0b91 0x20e2409c8130686) (w 0x1f3c257483184a6 0x22540a048398826 0x223a44ac8791083 0x2264409888f867e))))))) (q (q (q (q (q (q (w 0x94c39281ed065e 0x223e197888e9153 0x20f232cc5750cb1 0x12ac35a860f03c6) (w 0xbac32c85f108de 0x204c39880bd0896 0x22a42d782af111e 0x13ac27181ed0b0e)) (q (w 0x1ee441882530e4a 0x19660ae80b08c1f 0x183c3a24813819a 0x1afa129c86504a6) (w 0x183e25580b310e2 0x16ba418c54f0519 0x1c3c320483d858a 0x223e07e873c90e3))) (q (q (w 0x227a454c1610315 0x1ee42d4489f8b06 0x552456c4e30b0e 0x140c2e248af8356) (w 0x22ce1f684229163 0x171a419c3491065 0x12a245ac50b05d2 0xbac39848b78f9e)) (q (w 0x101438788429173 0x198607381450cc2 0x1ebc0df846d0805 0x3f443547af834e) (w 0x19843d7873d08ee 0xec41e585f10ac2 0xd3c3ab837706f6 0x160c12d82590ef2)))) (q (q (q (w 0xb143a5820704e6 0x16640f687590b5e 0x138c026832f0b0e 0x170412984a109d6) (w 0x205c2f8425b915a 0x81c12c88331056 0x161c2d783ed058a 0x128427584e3009a)) (q (w 0xd2412988ad0b82 0xb1c2d7425b84b6 0x1986163874489d7 0x138c2d7825b04a6) (w 0x8ec18142538b0e 0xc04112830484b7 0xc1616185aa8603 0x862271c31d0811))) (q (q (w 0xfb420245ab8c8a 0x17dc129875a8ef3 0x151426647af90ca 0xb1408682b8902f) (w 0x20ce2a984ce9057 0x197c3628843851e 0x1c3438386730dea 0x219603182188cbf)) (q (w 0x692435c55109ad 0xf841b540918122 0x140018126915b 0x22ee03c818e824f) (w 0x1b1245ec51f0451 0x121420f48bf9036 0x9f444888969183 0x46c1fa84249123))))) (q (q (q (q (w 0x17438c48c38b2e 0x123c2f5471980c6 0x3cc169873c918b 0x13415d42d381ce) (w 0x76c14e48c78096 0x232e2a884da9193 0x16ba3c0c78106b9 0x1bd437148cd89f2)) (q (w 0x1b4636885310dc7 0x1362467c2590415 0x231c46746d18da2 0x45421282bb0572) (w 0x233e1ed84c2918f 0x1bd4362446188c2 0x1b2635e86c88d8b 0x1b4a37ac5010ba5))) (q (q (w 0x8ec0f446d38dce 0x234614c823b852e 0x20d2366c8710d99 0x22fc2e6483580de) (w 0x1b9c363487189a6 0x54c00e814e8d8f 0x234e21f84088dcf 0xa6414b82d504b5)) (q (w 0x14dc371868284b7 0x1a0e03083cf06c2 0x1bca46ac201056d 0x206e2cd85c91036) (w 0x1bba465c8cb082d 0x166c20a88d78efe 0xb760af82dc91b3 0x13ca46dc31d09a1)))) (q (q (q (w 0x36c20248dd8086 0x238618e836091bf 0x130a471c3ed11bd 0x182c00048e5871e) (w 0x239e24084208c17 0x69a474c2050575 0xc5418748eb8116 0x23b61138302861f)) (q (w 0xc542f4825d056d 0x1362477c5910b6e 0x165446a48f1898e 0x23d61a3836e91e7) (w 0x1bca449c8930531 0x121c3d246e38dc6 0x14001812e8de7 0x23e6134871691ef))) (q (q (w 0x63a464c2df1191 0x131c26d48fb804a 0x9aa47fc33311fb 0x15fc47f49018466) (w 0x240e04683ba91ff 0x23be13e88ef05e5 0x4a2364c6c90c5d 0xada094c12d000e)) (q (w 0x1174201412d8092 0x241e0108404920b 0x19da484c10d029d 0x1f3242ac37510aa) (w 0x17aa485c27d021a 0x243643482290622 0x17b62f685570bdd 0x9411ec23d03d1)))))) (q (q (q (q (q (w 0x24e1dc8092804b 0x1dda041c0270105 0x162c18245ef8b16 0x1dde160890a860b) (w 0x109a3eec5710fb9 0xb0c4484427823e 0x20ae2c5882a9123 0x216a3bac57f0ee9)) (q (w 0x3e4169485b8aee 0x197e2bb865e85a7 0x1a0a438c57310e1 0x1824000468384d2) (w 0x180630080008c13 0x6a000c6070001 0x186c053401b8c26 0x181e3258220814f))) (q (q (w 0xdd2110c64f0441 0x1a341ba46138d16 0x192e34883748c37 0xdd2327c69306e9) (w 0x1a9421843758d2a 0x1a3635384308d17 0x1a2a218c6a90861 0x1c14346468b8e1e)) (q (w 0x18be35e862e8d1b 0x10c2053c6bd014d 0x19cc30c44318d7a 0x6e339801a8c33) (w 0x184a303c6fd0c0d 0x1bfc30046138dfa 0x186e37f861a8c03 0x19da31dc6ed0c75)))) (q (q (q (w 0x1bb433d46738dda 0x636d80008cef 0x192a110c6db0441 0x1ac431a464b8db6) (w 0x19ee35886988c6b 0x193a304c6b10c11 0x19c431f464f8d62 0x19b6338866c8c7f)) (q (w 0x231a21cc5570871 0x78c42146718b2e 0x44408380088d23 0x1a560f184d28d27) (w 0x1a660f187f50515 0xa64449801f03d1 0x1ffc36186988d4b 0x20cc14546998aee))) (q (q (w 0x1c1c30a86c50d4f 0x78c28185c70e1a 0x15cc41b46a98aea 0x1af6245837c8d63) (w 0x9042ea46db8906 0x158437ec5130ddb 0x100c20486ff8726 0x1c3e22e87058f3a)) (q (w 0x16fc4498303052d 0xc3c3f947f58ac6 0x17ac12f831a9067 0x180a41bc5b71092) (w 0x105420983eb066a 0x1bf637e85d09087 0x1bf2463c3f10011 0x16dc485c4010726))))) (q (q (q (q (w 0x14da487c45d0f46 0x1b8e1e7859b0dc6 0xf4410d86450a6d 0x133a322c26900ba) (w 0x24462a5865b0d8e 0x78c2bb86a90516 0xc7420349138a06 0x1aa42a78912922b)) (q (w 0xa5601482948d53 0x63a489c6750645 0x152c2e24917804a 0x15cc3618787099e) (w 0x246e1e583609233 0x144a43dc87b06c1 0x7dc425491d847e 0x16dc2f5491f83e2))) (q (q (w 0x86c02880a29243 0xdd2491c1db004a 0x175a492c3c3078e 0x1ec14d85130ac6) (w 0x249e0c7802500f2 0x23c2494c0bb0285 0x1f7c29b492b83ea 0x11cc25547df8962)) (q (w 0xb7613f82dc925b 0x24be28a846f0bcd 0x2c2375c6310dd5 0x57414083f50232) (w 0x19c00449318196 0x40c00086229267 0x9ec1524103806e 0x24d62dd85d48c47)))) (q (q (q (w 0x20a49bc08d013d 0x63c20389270486 0x20e23580e10bae 0x47c08cc1190011) (w 0xd0c1b584250652 0x24e61f6856b0992 0x3840c780250535 0x384493493b88d6)) (q (w 0x1c6c39a893d88d6 0x226449e87168e37 0x20a39ac1bd0356 0x187a041c93b0ac6) (w 0x384201461f8002 0x2249ec46b1277 0x15741408423023e 0x248c11981e8927f))) (q (q (w 0x11bc49f829b1247 0x101421f83290956 0x1bec32483ed0806 0x40a49fc6f90d76) (w 0x50410c80b50176 0x40e32486310286 0x133426781e50645 0x14e42d249418ade)) (q (w 0x70439845398b46 0xb419645a38e2e 0x250e07180088b4b 0x1d5c49f84271039) (w 0xca4491493f8e2e 0x4f40598405053a 0x1d5c49f873d01e2 0x4c414f82cb0e2e)))))))) (q (q (q (q (q (q (q (w 0xfb437d86490c62 0x10fc05982bc9247 0x11bc07384ab027a 0xd0c20f84250efa) (w 0x1d2c13e856b0992 0x163c1f684a10eae 0x18c4491893f057b 0xf441e583bd0df6)) (q (w 0x1be435d85b70fbe 0x1cd429c86f70dca 0x168c49e81d49247 0xf44250813107da) (w 0x136a49fc5b70fbe 0x251e263894583ea 0x107c19783430eba 0x1bbc406857d0eae))) (q (q (w 0x24e24a4c3ed0a72 0x1443ab874b04fa 0x64424d89490206 0x248c49f816b03aa) (w 0x163c3ef83bd0796 0x1cd425081310b6e 0x1b9437d86f90d76 0x2002081c5390dee)) (q (w 0xd041b5419181ce 0x40e081875883ab 0x1df239ac3970ba9 0x119c3e94923867a) (w 0x24fe07184029273 0xdf2081c1030ebd 0x248c49c894b8922 0x163c1f683551292)))) (q (q (q (w 0x86c26585369293 0x253603183cb06c2 0x1b944a689490ead 0x192437c86870dee) (w 0x1e924a4c5390df6 0x16dc15e849b0242 0xfb44a689490e96 0x1a1c35d86e50eb2)) (q (w 0x1be437b86310c92 0xbec44c85390df6 0xa9a081c75f0206 0x1b4051494983e6) (w 0xf5c051494f80ee 0x254603b806d06fa 0x22624a9c3c70961 0x6e438d83ed0106))) (q (q (w 0x20e08182690356 0x1cf238dc0630281 0x126c45949558242 0x213a090c5970242) (w 0x50c258831d0166 0x213e03183cb06c2 0x1d2c2db81210579 0x1a1c35d83ed109e)) (q (w 0x14e437d86310df2 0x100c4518422857b 0x12c4257843f08de 0x252c20f48a387da) (w 0x14ac495875d0686 0x14ae2c789231146 0x1d5c49c82bd0afa 0xfb442786ef101a))))) (q (q (q (q (w 0x18c437c86870d76 0x40c3ac85390df6 0x24e429540838106 0xaf4427857d0eae) (w 0xbec3ac889907da 0x203434386bb0106 0x1bec37786f90c62 0x1f5a041c1030a72)) (q (w 0x20c3af4103823e 0xaf628184cc8107 0x14ae303866b05dd 0x194c492460785a2) (w 0x171425885b305a2 0x88433742d18b9e 0xc361678221861a 0xdd429a83a7095d))) (q (q (w 0x21544a043a7924a 0x1ed2335c54b0b66 0xcbc1a187710af2 0x1f5e05984028cdf) (w 0x181e2e786070b89 0x213e1f6893b1131 0x101c1ca80270659 0x213a42ac0e1031e)) (q (w 0x140c0dc8607087e 0xa1c2b7826504ce 0x14e437887870ec2 0x252e1f6893a909f) (w 0x255e1f6893b0e61 0x140c168843f0896 0x1e1c13282670ec2 0x1aec427856f0de2)))) (q (q (q (w 0xb4604185390df2 0xca4004811f1001 0x1d0c0708931080a 0xfb40dc81b30e76) (w 0x136c10784ce9003 0x149c0a08579098e 0xd0c33780e70ee2 0x163c20f8423065e)) (q (w 0x4f40c880088a4f 0x100c05980cf01c6 0x149c23784ab087e 0x163c3b388011146) (w 0x1924318856f129a 0x203437886c30df6 0x1be435d86870dde 0xfb429c86f70dca))) (q (q (w 0x134c02b83228323 0x87c17745278436 0x131c29381df0a36 0x19b433a86d91282) (w 0x129c1d386130c36 0x1ac42e284410896 0x14c41e183c70cd6 0x1b0c281894d0a6e)) (q (w 0x1aec34386f10f0e 0x1b9437d86490df2 0x172210fc5390dee 0xe9e17282ef8b6a) (w 0x642253c58f0be1 0x15bc14382d1043e 0x20e3af87590106 0xdf20c8c0b30809)))))) (q (q (q (q (q (w 0x87e22c84691246 0xdac168c0cf1265 0x9f41654527880a 0x134a335c29d0536) (w 0x184c34b466d802e 0x164c1a1841e8cdf 0xc8c30586788d2f 0x2482400c0170cf3)) (q (w 0x21c004484f862e 0x24c612482a29147 0xe04499c8810b89 0x187c062450d8a1a) (w 0x187e24d873c818b 0x23c24a0c03909b5 0x1bda4a6c24b048e 0x168426789598d8e))) (q (q (w 0x256e2b78579098e 0x1bea4a0c0371281 0x16840a0895d8c62 0x258624d874292bf) (w 0xa8a191c3810645 0x7943364963860e 0xe1c1c484d28cdb 0x1ab405a845092cb)) (q (w 0x259e347864b0c06 0x101a4b4c95d0a71 0x15e447e496b87da 0x25b628085d091fb) (w 0x171a4b7c06306bd 0x14c45048819102 0x25c600a82169143 0x86a4b9c5fb0bd5)))) (q (q (q (w 0x23c24bac1e500ae 0x83c15348f18af2 0x18b4323821892ef 0x50c44d821a92f3) (w 0x25f634386f892f7 0x245c335497f86c2 0x245e07882a68cd7 0x2606202839108d9)) (q (w 0xdaa10fc3ed043d 0x794268498380ce 0x261e35b8360930b 0x33c4684989895e) (w 0x10924c5c7a90502 0x26362cb83450246 0x24aa422c8450961 0x1b3410c498f8b02))) (q (q (w 0x16040fa892b0d9b 0x18b434283609257 0x133c2a585cc9323 0x1a5e1f686969327) (w 0x100c20283910659 0x265e00280cf132b 0x7a24ccc6c90285 0x21d616188751122)) (q (w 0x204620188110809 0x19024cdc6690dad 0x10fc30746058c0a 0x183e1f68401080a) (w 0xdf239fc49b0e7d 0x136a249c4930932 0x131c2c081f50d9a 0x26762f987d48d9b))))) (q (q (q (q (w 0x108c19780e71129 0x22562c483ed083e 0x86444dc89b0281 0x183c18e8988933f) (w 0x268603187568c1f 0x14da4d1c51b0a61 0x268444a49a58a06 0x183a44ac0830eae)) (q (w 0x1d5c44a83cb08de 0xea41f1460f9342 0xf261e484b0912b 0x10a24d0c5630531) (w 0x12ba4d3c0e7065e 0x26a60a1862b8c56 0x26a315c62b0281 0x1dc010808d0752))) (q (q (w 0x124c196837d083e 0x10143f8839108b2 0x124e2c483ed01c2 0x1c5a4c3c9870951) (w 0x6ac44c873d0926 0x183c04181bd0366 0x183e19e837c8927 0x131c4a2c5811289)) (q (w 0x940c449ab8d9e 0x1e1c49949ad8536 0x87c4ab49338d86 0x255e249821f8e62) (w 0xd0c34b85e109e9 0xdf421c856a935f 0x12c004837f0502 0x22cc20f86370992)))) (q (q (q (w 0x11bc23984790d2e 0x101221cc3ed0f52 0xdf4192837105a2 0x1ea41de89250856) (w 0x153c2a1891685a3 0x1e1c48c85c5041a 0x12b435f86b50cd2 0x99c329843905a2)) (q (w 0xc24281857307da 0x24644d5442b8616 0x107c0ef875d065e 0xfb423784390d2e) (w 0x1d7221cc30b0612 0x26ae0f681f5135e 0x26be29b88870959 0x194c0ef89190bfd))) (q (q (w 0x10ac21c89af05a2 0x140c1f683090616 0xd14033836c85a3 0xc7420280cf1286) (w 0x1e1c2e2854b099a 0xb4415086630d86 0x112c2b985031356 0x1d2c07887170ec2)) (q (w 0x169c2c485f31246 0x255c39e82c307da 0x1ea2168c0830926 0xc9c1b8442b87da) (w 0x10ac08c443987ba 0x16cc2e241199166 0x126c21381188bff 0xb4404184930b12))))))) (q (q (q (q (q (q (w 0xb46033836e8233 0x13cc276825d040d 0x10e60368438884f 0x1d2a039c03f00e5) (w 0xf924a1c0830586 0x1b324abc36f0ffa 0xcbc1a1875d04d2 0x1cc4ab46cd80ba)) (q (w 0x4c449186cd084a 0xfb404b85890942 0xeac1b740738856 0x169c039409792ae) (w 0x46404184931286 0x46640e840480e7 0xc94366c9830011 0x1c5c1be898b07ba))) (q (q (w 0x10ac2c4841f0922 0x10124a1c3ed1246 0x1f9e1a283630fce 0xfb42c485af1286) (w 0x33c20249438856 0x260e1e889ae92af 0x11bc3b085030896 0x17cc1348589083e)) (q (w 0x10ac1f6821f0fce 0x162403985af1286 0xa5a039c4930106 0x115c1be4295852a) (w 0x16dc49c86fd1287 0xc941ee85269317 0x10ac20f849106fa 0x1f9a293c3ed1246)))) (q (q (q (w 0x260a3f3c42b07da 0x149c237871704d2 0x140c22587e7083e 0x16241f68761043e) (w 0x16a41f689231316 0x97c29245278b12 0x1cd639a899c8fcf 0xa824c1c03f06d5)) (q (w 0xf741b5498b81ce 0x149a193c06d064e 0x1ce249808300e6 0x22041c2df0de9) (w 0x6e410f452787ea 0x63a039c49300e6 0x23bc43a421f80f6 0xc4c46a44938586))) (q (q (w 0x38444182968627 0x174c11f88968deb 0x17cc2db88ef0926 0x1f122e9c2c30927) (w 0x1cc3ac47c58b0a 0x21d6197841e80e7 0x12ba44bc3930659 0x124420f48d588f2)) (q (w 0x13b43d784ee91df 0xecc1a847af8b0a 0xdf24d5c4df133b 0x1be24d7c45b08a6) (w 0x26ce25589b18d76 0x16b24dac3d50981 0x17dc14849b78bf2 0xe640c280848523))))) (q (q (q (q (w 0x26c05082370046 0x2161d883528047 0x26da0c2c5911149 0xb40f442378b16) (w 0x23a62ca88e88733 0x202c36288170b35 0x202e4d585e68d8b 0x54240bc04111b9)) (q (w 0x105215dc2bb0082 0xad23e7c4ab0f9e 0x45421148dd8bca 0x26e64d884ae9357) (w 0x14da4ddc06b02a9 0x1a400449bd87a2 0x22fe45f85ce937f 0x27060a7803f02a9))) (q (q (w 0x173a4e1c32903d1 0x94c277486190c2 0xfb421249c589da 0x162c09685ee938f) (w 0x3dc305412d84fa 0xdd442185ef81da 0x15cc15e49c98d1e 0x1f2c26d42bd898e)) (q (w 0x272e18e84008f97 0xe624e6c5851241 0x11742ec49cf9126 0x274e26384ce93a3) (w 0x11c44eac3e90f9d 0x3e420b49d78882 0x1004015840293b3 0x27760dc84b093b7)))) (q (q (q (w 0x1c6a4efc0bd0279 0x15b42cd471b8c62 0x37c194840893c3 0x16744ac84cc93c7) (w 0x147419f84ec92b3 0x1ac0a649e58b1a 0x27a61f6810e93cf 0x10924f5c48b0bd9)) (q (w 0x1bc42ce49ed8b26 0x10be2c9842e93df 0xdb24bec97d0a71 0x11ac2eb49f18686) (w 0x27d630a86ca93e7 0x27de21183b10849 0x162421149f98b12 0x20b60e2882c93f7))) (q (q (w 0x21ba4e6c5f31399 0xe4420249fd89f2 0x260420149ff8806 0x28064fa828a9303) (w 0x1df2501c2870591 0x16142d44a058692 0x7242604a078bee 0x107c02584229413)) (q (w 0x28362c483ed1417 0x10841d583f306f9 0x16241b787fd084a 0x10923fec0410092) (w 0x73425e4a0f8092 0x13343bd852e9423 0x284e0e184bc8ef7 0x1f9e2f387e70bd5)))))) (q (q (q (q (q (w 0x3e40a04a158b0a 0x9cc2ba828c942f 0x826104804e9433 0x1fe250dc3ed1271) (w 0x100a50ec3ed01aa 0x282a21dc43b086e 0x40a50fc5570ac2 0xfb437941038912)) (q (w 0x18bc37c859e9443 0x28961f687b69447 0x31c14083f50161 0xfc420140b18212) (w 0x28a61f6842e944f 0x1c3a515c57d0b41 0xfb44914a2d8bea 0x10042b085d09247))) (q (q (w 0x2822517c38b071e 0xfd42174a09891e 0x109c3fe84f29463 0x1ff627c83430b12) (w 0x12aa519c0d50fe1 0xfcc2114a3588ee 0x25f64be835c946f 0xaea0a9c06902a5)) (q (w 0x17cc2d642bb8222 0x28ee22e84009473 0x54251ec0db0531 0x1bca51fc0210056) (w 0x162c41e46f387ea 0x29062cb88b2907b 0xafa20ec5910839 0xdaa521c591062e)))) (q (q (q (w 0x1e5c1534a4580da 0xb7618882dc948f 0x1084211834d0a4d 0x10b41ba45278b26) (w 0xbec39843898712 0x15bc28189589493 0x240e1eb89029497 0x4de1af8137095d)) (q (w 0x9f416180e10531 0xfc4067860c949b 0x59e16c8166949f 0xf5416cc3db06f9) (w 0x616187818494a3 0x160c529c7970549 0x29563bf878501f2 0x174412082d50451))) (q (q (w 0x6b44ef4a578baa 0x163c1f988ee93bf 0x29660b381a091df 0x252252dc45b0fa5) (w 0x8bc2e7494981fe 0x9841dc8524845f 0xba4117828a84c3 0x4f2117c7870ffe)) (q (w 0x17dc2d643b99446 0x1062511c2c30b16 0x211252ec0630666 0xb0c3f148458796) (w 0x297e28184ce8fc7 0x1052530c9190de1 0x11bc46c4a6388de 0x50a532c57b0be2))))) (q (q (q (q (w 0x1b4c26c4a6780ba 0x15a414c4a698cca 0x167c29f841494d7 0x1896312892494db) (w 0x16b2537c5610851 0x112c2584a71858e 0x29d60db814294e7 0x202251ac1b31469)) (q (w 0xb1411b480985be 0x29de2b08406846f 0x130a271c0b309c5 0x16e437e4a798756) (w 0x28c60848a3094f7 0x4b253ec3ed1209 0xfb44fd412d8586 0x28e62c28a3893f7))) (q (q (w 0xc4a4e2c5871389 0xfb44fc43138b2a 0x28be1c68a2e93f3 0x1fd234ac5770d29) (w 0x16dc39a47f58b6e 0x27662c189d88e6b 0x1b12487c5f5121d 0x15dc34846c58ade)) (q (w 0x22062b988808d23 0x291a286c5730a19 0x16344b94a478b06 0x9b4111826e92e7) (w 0x13c42ac84f484db 0x13c61f8899684df 0x143227ac5f30e69 0x78c3f7450d8706)))) (q (q (q (w 0x1cd6263885a8ab3 0x1c4638c87110e4d 0x144a4aac9550e95 0x250442549978736) (w 0xa2c12482cf014a 0x21641538215051e 0x9cc33486490c2a 0xa2a124c1f50b02)) (q (w 0x185412482150456 0x8ae0fa82730c92 0x253412886050429 0x9264c781f50b02) (w 0x5c4a080a50c11 0x1e1414784d1054e 0x190c32087ff0d86 0x160426382730aee))) (q (q (w 0xa3a00bc1f503c6 0x9cc30a822b001e 0x1b2c29484ce8457 0x85c10a82cf8456) (w 0x7d42bb8651002e 0x78c1398249098e 0x15dc1674017931e 0x7d410b8215131e)) (q (w 0x79c1474249898e 0x237c4e78a3c83cf 0x36c2d6855b0aba 0x119c4a142c7858e) (w 0x1e143bf8a46859f 0x18161f084c28a53 0x25061f580ed082d 0x213a4a1c57f0666))))))))) (q (q (q (q (q (q (q (q (w 0x140c430484f8b22 0xccc26b494d8796 0x24524e7c4c709af 0x1dfc208835907ce) (w 0x291e37c86870dde 0x15aa53fc0f9027d 0x3b420a4a818b22 0x166c4d884b09507)) (q (w 0x186c357847e9363 0x15fc199841688ff 0xc7c28284cc8d5f 0x100a29fc5510a7e) (w 0x9ec1534a85903a 0x35c4dd4a8781f6 0x36c11d8a3c9377 0x2a2628f826e8477))) (q (q (w 0x176e2ef85db0ad5 0x177e2bd857d0e99 0x17c23a6c97f0b35 0x160c3b5497f8a3e) (w 0x1ac22efc5df0ea6 0x22fc4e9475390ae 0x163445e84f68ed7 0x22f653c84bc90af)) (q (w 0x14d245fc5f31091 0x1a42127c247049e 0xc640484a798d86 0x29161948a448123) (w 0x2a2e079847b0829 0x213a33ec67d0675 0xe0c2554a8d8bea 0x10cc24f4383895e)))) (q (q (q (w 0x18dc18f84cc951f 0x192e32586ac9523 0x28a41a182b304dd 0x22fa159c4f90f82) (w 0x182c1ba46ad8b0a 0xefc1988358917f 0xa9c2a984d89527 0x1bec3778669101a)) (q (w 0x6340cc818e952b 0x2a5e0f1828e8333 0x9061218241031d 0x113a520c1151481) (w 0x1882227c6130d56 0x89c17f46218c02 0x11c434742278446 0x36420446ab88ea))) (q (q (w 0x741b54a998652 0xa9200ec3290812 0x2a6e139858301f2 0xcea54ec3cb0951) (w 0x216254fc68f0cee 0x1b24266485983ea 0x2a860d881408d93 0x18da337c66f07a5)) (q (w 0x82c15b4aa38a16 0x2a9e0fa8218954b 0x9cc10d882f0515 0x17a2554c57703c6) (w 0x3e42944aab8b1a 0x2abe02e8218955b 0x105233ec60b0cf9 0x1241034ab181f6))))) (q (q (q (q (w 0xac05580089567 0x9f4160823a8057 0x2ad61f68a3a8157 0x117455bc3ed13b5) (w 0x236e46d84069573 0x2aee1168231099d 0x232a55ec07106dd 0x2312465c33901fe)) (q (w 0x86a462c591062e 0x1345074abf80c6 0x2b0632986de941f 0x18da561c04d06a1) (w 0x203c00b4ac58a32 0xba417181e313a6 0x5e2ba85030d52 0x1332407c0f900e5))) (q (q (w 0x4dc20944cd8d82 0x18f209bc3cb0666 0xcb4200463d8c12 0x141c2828636958f) (w 0x2b2618e88d28a0f 0x2b2e0f185770515 0x297a566c04706a1 0x297e2ba84c703c6)) (q (w 0x136a567c4410951 0x45c409491f923e 0x23f2409c3f1050a 0xd820fbc1f70672) (w 0x7cc30148fd80c6 0x10b42e24ad18c9a 0x11044924ad38b66 0x227256ac4ab095e)))) (q (q (q (w 0x111c1e4489d8896 0x2b5e07f86028793 0x85a465c1fb1195 0x8ae0f184c70456) (w 0x2b6602980f7027d 0x2482546c48f1519 0x2a3439e4adb8bea 0x7f2546c75b0e96)) (q (w 0x91e10b821b048e 0x85a56ec05d0435 0x146c2974adf8076 0x2b8e13e8a4295c3) (w 0x1cf2572c5b50b8d 0x1cf2571c74b15c6 0x1942573c74b109e 0x3c4b84ae984f2))) (q (q (w 0xe7c1d2852e92e3 0x13e043804e874b 0x1932575c591057d 0x7f2576c26704ca) (w 0xcc419983750c7e 0x18fe2a785c483fb 0x85a56fc03515bd 0x2b7c20b80370062)) (q (w 0x2b7e2fa875a806f 0x16dc3a5841d0e79 0xcd402a835c95df 0x13760fa84dc80ab) (w 0x2bc639287770e79 0x85a311c0fb0c45 0x2a1c30580190022 0xcee0fa833a95e7)))))) (q (q (q (q (q (w 0x14bc29b824b0a35 0x41608280088497 0x173a578caf10e95 0x11fa464c9191192) (w 0x144a57ac6370612 0x63c2eb839b0482 0xe6e17d85b70483 0x179a069c0d3037e)) (q (w 0x1e1c4644af78abe 0x2326281859b0de2 0x69a57cc3190451 0x2966085808f14b2) (w 0x69a57dc335082d 0xc642f64afd84c2 0x163418c897e95ff 0x2c0628a85ec92ff))) (q (q (w 0x1c4a57dc0ff15f5 0x1c52389c1bf038a 0x1c4e389872d0396 0x277a581c50309a5) (w 0x6fc39e49df81e6 0x1e40af8228960b 0x57e17e818f0316 0xee20c5c1c30e79)) (q (w 0x15ec583c0f3035a 0x2c2e0e687309613 0x72c25783d10e2d 0x12741be4b0d8356) (w 0x9f41694b0f892a 0x16cc3464b118e4a 0x2c4e28c85348d1b 0xcd420b803106b9)))) (q (q (q (w 0x1be434386ef0efe 0x221e44385348063 0x2c5614b82f304b5 0x622130c2610349) (w 0x17cc3de407d80fa 0x2e00586088f7b 0xb76114886905b9 0x4f23e5c7cb13b1)) (q (w 0xe3c25f486981f2 0x17d424786fd0ba2 0x180c35544bf8b6e 0x1f3e0d987ce962f) (w 0x7e628c81f909b1 0xdf2551c5091545 0x1f3a231c45508c6 0xe8429847cf88ee))) (q (q (w 0x148c2f843a18a6e 0x1e063c089d89633 0xd7a4c8c9910281 0x23dc51f4b1b8d0a) (w 0x416085810491ef 0xdb41b883a906a5 0x28fe32b813c8217 0x936153824d0619)) (q (w 0x22de1e588b70ee9 0x2c760de83d10961 0x1d4258fc48306f9 0x284a590c57f0b06) (w 0xc5c4154a13891e 0xce419b88be9057 0x2c8e2e087c8917f 0x163428f83191149))))) (q (q (q (q (w 0x2c9e313813c964b 0x922594c2fd0ba9 0x217420a4b2b901a 0x1b4613186d090bb) (w 0x1b2c36086491655 0x1b0626381e3099e 0x16dc2f483b71241 0x2cb63018aec9657)) (q (w 0x299a30bc1bd0c2d 0x18ec5764a67837a 0xaa231dc2470436 0x202434842a98cd2) (w 0x15fc26b46918512 0x202632b813e89af 0xa9a597c0e70829 0x14f62a0853d14d2))) (q (q (w 0x15aa534c6570511 0x9d448f42ad855a 0xc4457c491f84ee 0x2be60f6826e8623) (w 0x2cc62c582c50b59 0x612599c3d70135 0x14944524b358a3e 0x174447286fc914b)) (q (w 0x2426162890891cb 0x1bf259bc0530281 0x2cac4524b39871e 0x2cee16a82fe914b) (w 0x15259ccb390ba1 0x147420e4b3d863a 0x2b1628b8ac4967f 0xc5c0868afd0839)))) (q (q (q (w 0x2bf658f84bc883b 0x1e3a145c1dd0515 0x16244db4b1f8a3a 0x24624e80909683) (w 0x28aa543c583150d 0x160c3114a2b8ae2 0x2a2e1f48a8a8c47 0x273a5a1c57703cd)) (q (w 0x160442c49cf8afe 0x13762c084dc90b3 0x22c245ac5751169 0x15cc5814b458ade) (w 0xb7644182dc9607 0x2bea458c5731161 0x16040fc4afb8b06 0x8be2ba822e83f3))) (q (q (w 0x2962465c5831195 0x160429e4a59800e 0x23662bd88d88a7b 0x217240dc56d1035) (w 0x78c124485d8b06 0x7f619a81fc8493 0x2322586cb0d100d 0x156c48548c98ade)) (q (w 0x16b42ab845d0ba2 0x15ec4f04b478bf2 0x29661bd8a589693 0x1f3a360c5770d81) (w 0x15cc4a647cf81e6 0x2d2e2fc89fc929b 0xda25a6c06314fd 0x9225a7c31d065e))))))) (q (q (q (q (q (q (w 0x136a5a8c80d0c8e 0x14744814b539336 0x2b0428d4b55893a 0x2b0645e8afc8a37) (w 0x227a4dac48b1369 0x3e42c187cb0aa6 0x249e17d89268f97 0x2bf624e83191631)) (q (w 0x12c258cc08d1665 0x257409e47bf8f7e 0xbcc49a822892bb 0xd5e1ab84ae926b) (w 0x78c3ff86c30d21 0x1e463c8813c8d23 0x9dc0768a3f051d 0xfac07687909667))) (q (q (w 0x19661f886588f23 0x272a53cc7ff14f1 0x15a418949cb8ac2 0x221e44384ae96af) (w 0x1fe25acc32506f9 0x13a5adc0cd07e2 0x8141a3811d00ce 0x12bc23881fc809f)) (q (w 0x1afc282869b10f2 0x99453c86470d0a 0x25ec314862d0c62 0x18c1e581e30286) (w 0x10fc43141fd8eae 0x18a431886910d7e 0x18f24bdc0630286 0x246c12380ed0642)))) (q (q (q (w 0x190c3408ad9027e 0x216a31ec0630c52 0xb7c2a989f31396 0x29e4144828f0a02) (w 0x11ac31e87ff0d86 0x1d5c44c857703c6 0x13543e3874503fa 0xef419088fc83fb)) (q (w 0x3b431c84c30c02 0x50c09f82470356 0x18a4321868115b2 0x117403181e30d22) (w 0x17043d9875b0eae 0x7f43d989fd0e8a 0x7f639284d50b82 0x91e03183cb1351))) (q (q (w 0x1d7a014c0290811 0x25a40a141fd83fa 0x1bb43d1428f80c6 0x1a4437846398b6e) (w 0x29b231ec7450a72 0x189c317877f0df2 0x15ec23b80f3027a 0xae414181a28ddb)) (q (w 0x4f425580e708de 0x1bec37c86310d76 0x6a4046837c8347 0x165425081a303b2) (w 0x1bec318813d01ce 0x1be435d84ab08de 0x119c2358457062e 0x166429c82cd087e))))) (q (q (q (q (w 0x6a64ed80088347 0xad42b48285040a 0xb34102c5950572 0x812141c3170b32) (w 0x4f407381a3062e 0xb3429c86fb0c62 0x1bb439e81fd0b32 0xa0a0d1c74b03fa)) (q (w 0x2d5c203420588d6 0x1d5c0c7832905fa 0x24031807701be 0x39c08e8117027e) (w 0x167c37d8631040a 0x1d1439e846b0ae2 0x15ec16688990e2e 0x6f40d981ab0b32))) (q (q (w 0x68e3a581a303fa 0x1c92102c0370c41 0x11743ad41a38346 0x7f40d18adf0c7a) (w 0x7f62808a788347 0x37e03b80df031d 0x1234141c08d034d 0x12361ef84c28573)) (q (w 0x18b2114c2550451 0xb9c32842559636 0x14fc34742e185c2 0xb9e20a884307d2) (w 0x1fba29fc38b0659 0x3e42c1827312ee 0x19a43188a7f0e8a 0x16560d185390df6)))) (q (q (q (w 0x2a5a310c0cd0f35 0x18a43ff863d8aee 0x1d5a376c273169a 0x1d7c2c386ed119a) (w 0x16540d1829f0592 0x11ac59441a38e8a 0x68e0d187248b2b 0x1fe420486ff0f39)) (q (w 0x1b0c17346ed88d6 0x14e41e589b88dff 0x1e7607b8b368f37 0x231a3e3c5f90e1d) (w 0xdc420183470652 0x223f7c4f906de 0x842b283f1102e 0x13e43f784030812))) (q (q (w 0x28b439b47ef8b0e 0x2cc2fa86ec9087 0x2c942ca485b8346 0x2cd42ca48cd8b6e) (w 0x25a62db846b0c72 0x2f4421885b0eb5 0x92a421c1a30166 0x105443186d90712)) (q (w 0x4d409c86010c16 0xc7448d8a930062 0xf2c3fc840907ce 0x11ac05b80bf0166) (w 0x1aec34386ef0efe 0x201437b86e50df2 0x4d61e1867c8063 0xc21c4c0bd0e61)))))) (q (q (q (q (q (w 0x210c1c484d50af6 0x57a018c75f0346 0x15a43fc43138626 0xc4a300c3170fe6) (w 0x101c38b85a30ad2 0x243ab83290c2e 0x39c08b811d08d6 0x2f405982cd0c02)) (q (w 0x201437d86310062 0x15ec0d188430712 0x12bc01a81348627 0x6cc23b85470282) (w 0x18c405b80bf0e7a 0x1aec377877f0df6 0x4d62bd88050df2 0x4d609a80f30e79))) (q (q (w 0x210c01884d50626 0xc9420343138346 0x25fc5328b0f07ce 0x1c5c2d1815f0a3e) (w 0x3e454d8617060e 0x2f405987570e96 0xc4235858d0b6e 0x1bec31886690ae2)) (q (w 0x68c4218389100a 0x135409a83130af6 0x1d7c01881a31086 0x12bc38d86be8063) (w 0x17cc4b48388826b 0x18c1e5862a82bf 0x3cc189c1b308ee 0xe22300c72d0e66)))) (q (q (q (w 0x1cda1c4c5f3119a 0xde424f46018c02 0x20dc37e862b86ee 0x180423585d505ea) (w 0x17cc4fe815f0712 0x2cc20587c70b6e 0xc42c381a3017a 0x26a0afc7450063)) (q (w 0x10520d1c0270042 0x187406142f587d2 0xfac55840c38bfa 0x57e0af87248713) (w 0xdf2043c0870135 0x1a9a2fec38b075a 0x2cc48a460183c6 0xa2230ec6910d32))) (q (q (w 0x182238dc69909c6 0x28ea399c0b90182 0x1ccc1704737865a 0x1fce33488588e67) (w 0x1fe614482771001 0x92241bc1f50a51 0x92633286470da6 0x236a41bc0fd106d)) (q (w 0x294a421c3e70aa2 0x1bec37786690efe 0x216e2b7857b0b42 0x14f629e8a950b41) (w 0x1f12466c0f90c2d 0x89418d47c589fa 0x225c20048db8446 0x1e5a48ac5d113b6))))) (q (q (q (q (w 0x18f24b4c6270efe 0x25de05e81b9147e 0x2b2a12ac2550285 0x20e13986c10106) (w 0x2c9a360ca690285 0x156c48a49a98a52 0x21041af455b8aae 0xa9c2a88b529083)) (q (w 0x1f2c2aa889f913e 0xa844cd898e8f97 0x273435683070a2a 0xc7434a46ad83ea) (w 0x23fe0fa88fe922b 0x266e0f2832109a1 0x1cde22e89db0e6d 0x232c0fc82791095))) (q (q (w 0x1dfc40682a7150e 0x1bec37781e50cd2 0x15bc2bd85a112b6 0x135a0fcc1f5098e) (w 0x135e28a87750aa2 0x7e23e5c0f90f95 0x36c38241f981f2 0x7d43e5484b88ba)) (q (w 0x7d419987ca9373 0x80c1a584f69397 0x12fc39e45218a42 0x2cc1dc8b070356) (w 0x1174398856f0e1e 0x12e225fc7f70af6 0x2a40724a3f87aa 0x26e62bf89b894a7)))) (q (q (q (w 0x29960fa8249054d 0x23960a485b711c9 0x29a63878b4708ba 0x28ea536c5610e6d) (w 0x27442ea88970ac2 0x28ee14980e313a3 0x28bc5364a9588ba 0x1bf2536c45d1672)) (q (w 0x185404149399272 0x1aba36bc8ff0dae 0x160c4e54a978aaa 0x19240fa822a9397) (w 0xc8402d801a8457 0xcd4347860303ca 0x5cc0b884430662 0x1bec2548a470892))) (q (q (w 0x12c200dc6f90d76 0x14b410d41738892 0x79402d84d306c2 0x193c18f80550c12) (w 0x5341f889be80ab 0x140435343618806 0x78c2ea87a305be 0x2a641b046a78b6e)) (q (w 0x26fe54c810506c3 0x23c2558ca990155 0x8362b789d3041a 0x1bec30a82df0c01) (w 0x140429c86f10d86 0x23c63d1856f0e8a 0x259a583c0db0811 0x3e4450813d0176)))))))) (q (q (q (q (q (q (q (w 0x14c4106875c9637 0x1bc436185150a3e 0x1bdc37286ef101a 0x2c1c58d8724841b) (w 0x12ac25784430786 0x17b418c873c9637 0x1c92593c46f08ee 0x2c9c58d8899160e)) (q (w 0xe4c10681850e96 0x1e8c37e850106fe 0x1bec31885c10b6e 0x1fdc29c86f90d76) (w 0x23c452482f9126a 0x2b2c1398ae6841b 0xb7c23784770e8a 0xbe629c86fb0c2a))) (q (q (w 0x9dc3cb80c10409 0x6bc144855504e6 0x1cc444c81e31596 0xbe425582058e8a) (w 0x185432482df0af6 0x1aec377877f0df6 0x2bfa17cc5390df2 0x12ac0d7873d161e)) (q (w 0xdf41798523164e 0x115c23382f91492 0x1aec106843f08d6 0x21a2106c5390df2) (w 0xf2c19142f98372 0x19b41c086ab0ce6 0xdfe3618a790d2a 0x29e40b784ab0962)))) (q (q (q (w 0x1b0c37d86150c02 0x166c37c86bb0de2 0x1cf21c0c57b0ade 0x6bc1de8717126e) (w 0x12ac25481ab0376 0x14450b872491e3 0x23404f809d038a 0x12c41de83d10e2e)) (q (w 0xa6c2ae8848926b 0x1c9429780db0a2a 0x1cf449a8899094a 0x23c4237847715ce) (w 0x1cc41be83810e8a 0x8e431886bb0dca 0x1bdc21f846b08ae 0x8fc12186fb0df2))) (q (q (w 0x175428083970a26 0x15bc2db87d50b36 0x1d12106c20d0af6 0xe2406142399492) (w 0x90e11a826a847f 0x1d6a135c3e7165d 0x15844b6420d841a 0xe5e361861d0c02)) (q (w 0xe6a0b9c3c702e5 0xc8a1cdc46b01c2 0xf9c3d445138182 0x1576073810511b2) (w 0x2594228c64b08a1 0x1d14070866a8c03 0x8e6398846b0472 0x78c34c85130511))))) (q (q (q (q (w 0x100c13583608a27 0x5dc0fe85d684d7 0x7f621f851305be 0xf9c0e2888f0829) (w 0x2ac43db826b0e96 0x19cc0fe874501b6 0x16dc3ab868f0e2e 0x110c3cd83c307a2)) (q (w 0xe0c25584af087e 0x1bec30a86f10af6 0x1be435d86ef0efe 0x5c414441fd8a72) (w 0x1fe434c436182ea 0x189230ec1e31596 0x9dc3cb81010d16 0x18f42ac854f0aaa))) (q (q (w 0xcc30e816f02da 0xf2c296885f0436 0xd842548381078e 0x1bec30a864903c6) (w 0x1aec377877f0de2 0xce0d785390df2 0x9ac1c4801b0ead 0x5d410280db15e2)) (q (w 0x19242bd84a9087e 0x1bbc3bf86fb0c2a 0x4c429c86f90d76 0x7f40d781ab02d6) (w 0x36c2ae814c8037 0x1cf43a2875700e2 0xcc00d83cb0e2e 0x6ec0d581310ade)))) (q (q (q (w 0x180a00dc1fd035e 0x9cc05c80c11292 0x2b2a019c57b0ab2 0x994170850704ea) (w 0x8a05cc5350a5e 0x175c06c80c91146 0xb7c038882d038a 0x140428987570e2e)) (q (w 0xef41bf83cb07a2 0x2bbc08685150172 0xcc39e874b0b6e 0x19a4347864f0ce6) (w 0x1b9437886fb0c2a 0x11d423785390dee 0x8e2b7847708e2 0x175c132850115c1))) (q (q (w 0x1d744bf82f30fbe 0xce258843f0b6e 0x2bcc5438985117d 0x131c0fb81f509b6) (w 0x291205cc56f0af6 0x115c233837d067e 0x71441689bf020a 0xf2c1e887570e2e)) (q (w 0x2e43ae8033077a 0x193c06d8af10dba 0x8c39e874506ea 0x1bec324866902e6) (w 0x1bbc40686f10d86 0x1bdc37286f90d76 0x11d423781310a72 0xe02019c47708e2)))))) (q (q (q (q (q (w 0xcc25180230a0a 0x94480809e8047 0x1e34137829b112a 0x23428e8a59040e) (w 0x36c22b846706fa 0x16dc4bf82f30eee 0x1541838622804b 0x92c28a86dd0be2)) (q (w 0x942eb85010a5e 0x1d742c6897f05e6 0x16dc1aa88ff09fe 0xdc419f84fa804b) (w 0xdf419483d706d6 0x20b422b8467020a 0x943ab89bf00e2 0x1d1438b80db15e2))) (q (q (w 0x6ec25280230e7a 0x16642b780330356 0x1b0c37d86490cd2 0x1a1c377880d0de2) (w 0x14e437b86e50df2 0x11d4237816b0262 0x128400d847708e2 0x16c190891a8037)) (q (w 0x15ec11f85588047 0xce1008a88804b 0x1d2c01982fd0481 0xccc3ae8023004a) (w 0xf2c523832f066a 0xe6c3ab84ff0e8a 0x11ac06a8b0d04d6 0x15ec2cc87310b6e)))) (q (q (q (w 0x1aec34386ef0efe 0x6c09885390df2 0x1562358240804b 0x2b2c14482770185) (w 0x210c01b805505be 0x1d143ab81e30046 0x35458280d3137e 0x1cc439e85b708d6)) (q (w 0x6c2b7802508ee 0x1854324857b0262 0x1dfc37886c30df6 0x14e437c86870dde) (w 0x9602b85ee8037 0xde1e384490951 0xee40a0805312cd 0x24a202ac57b0bde))) (q (q (w 0x249402a805b80ae 0x12ac25784430786 0xdc2b787250372 0x1aec2e086fb0c62) (w 0x13a201bc5390df2 0x14c305405580ae 0x17bc1dc8141016a 0x6e40b9837500b6)) (q (w 0x1bec318857b0e4a 0x15bc29c86f90d76 0xde01b847508e2 0x2e628b83370f69) (w 0x30623580e1124d 0x256c191852d12e9 0x57c0f1875d0e6a 0x6ac1e5839b0472))))) (q (q (q (q (w 0x184c25584a90cea 0x1bec32485c108a2 0x1be435d86f10d86 0xdc39885990a72) (w 0x57a069c01b0e4a 0x12bc3ae81ab0736 0x18f2080c3c30172 0x1cd409b82711002)) (q (w 0x57c166875d05a6 0x43639280ed0e8a 0xe6c0d588730b45 0x105439e8039021a) (w 0x34c1f48a8b0822 0x1bc436186fb0c2a 0x40439286870efe 0x6c2cc80370e62))) (q (q (w 0x1bbc40686f90d76 0x8e201cc57b0a72 0x12a40d5860103c6 0xe41b983c70706) (w 0x17042b787310202 0x203437886c30b32 0x6c01b86f90d76 0xe62bd85390dde)) (q (w 0x145416f89cf0c39 0x7dc2808aef13e6 0x78c3ae89d30456 0x168c060823902be) (w 0x18542288b1d0e2e 0x1cc4238847508de 0x16dc23b873d0e4a 0xdc01c85c10ade)))) (q (q (q (w 0x203437c86bb0036 0x1bec37886c30dde 0x1d72069c5990a72 0x168c0fc80c102be) (w 0x99c1348aef0e2e 0x141429785370a2a 0x1c9439e80d3078e 0x14e437b86e50e62)) (q (w 0x11dc237801b006e 0x110c492401b8072 0xb9a01bc4af0956 0x3ec56b40398662) (w 0x34e57c82a68183 0x243428e82cf0c71 0x16342db897f1092 0x4062af84f681f7))) (q (q (w 0x43605f80b70c15 0x4de00d8adf0419 0x222a0b6c6a70e89 0x2f41dc417587de) (w 0x7e61f58a8283ef 0x7f607981ad0281 0x27a100c26915b9 0xe4209420587ae)) (q (w 0x1d1456f86a68073 0x1bec30a845d0036 0x4dc2ce86f10d86 0x212a106c56f0af6) (w 0x8ae09b820d0bea 0x8e62eb891d0535 0x2b7c39280f9097d 0x8ac09b820d0036))))))) (q (q (q (q (q (q (w 0x6c56f870e847f 0x7f45464241826e 0x1c943ab873100c6 0x6c11f824101c2) (w 0x14e437d8631041a 0x16dc37e420d8456 0x3cc546423f88c2 0x8fc0d58869027a)) (q (w 0x6c56f870f0166 0x1bec318813708ba 0x83411587250a72 0x29605280c28037) (w 0x1b5a061c01b0ebd 0x16a43ae87450aae 0x6c59187570186 0x836598874a826f))) (q (q (w 0x8ae31e87331595 0x2c8c09b820d0ebd 0x1d7209bc4fd0036 0x2c8c3ab85b70dae) (w 0x272c3a3420d8036 0x4dc10687490e42 0x1b0c233816c841b 0x1a243408b0f0c2a)) (q (w 0x297443c873d15ce 0x2c8c09b87250aee 0x1d74199820d0036 0x4de3a287570eb6) (w 0x1174061855b0b51 0x4de09b84fd0bea 0x5b609b82c70e49 0xc140b689b90e95)))) (q (q (q (w 0xccc09b84fd0186 0x1d5c3ae801b1646 0x1ad430a8396826f 0x221a0b6c5770d7e) (w 0x2aac490851508de 0x2c8a106c58d0b6e 0x354376423f8036 0x8e2120c7f702be)) (q (w 0x15842b489f30726 0x38417d893d0812 0x3ec39e423988d6 0x1dfc173846f08ee) (w 0xcc431486270d86 0x264442081410642 0x174c3a5858301f2 0x1c941e581b900c6))) (q (q (w 0x9040af87570e62 0x9ae09b80c3047e 0x1ad419083310dfd 0x8442578989108e) (w 0xc1c490820d08de 0x1e143bf82a5054e 0x12c2106c3cb0b06 0x1acc565863d02ee)) (q (w 0xf2c139820d0caa 0x265c0a580a2841b 0x1e8c31c87050486 0x2c3c23384f5145e) (w 0x1cf438b8b2501f6 0x16b40d581af0376 0xb7c0b6414b8b0e 0x11bc23384f5095e))))) (q (q (q (q (w 0x3f439e80fb161e 0x1cc41e5814b041a 0x2cc43a2874b0eae 0x8fc120826b058e) (w 0x1d6c09b80c30b0e 0x2a54534815e81f7 0x4dc2fc8b470f8e 0xdf2061c0c301f6)) (q (w 0x17844fe40fb940a 0x107a09bc6970566 0x11e4256414b87da 0x5b60f78ad082bf) (w 0xd7a0ddc5030a61 0x18c43438141134e 0x182a106c6fb0df2 0x3a61ba80e901de))) (q (q (w 0x1c5a077c0e7027d 0xafa0d8c73d0362 0xcf420f423f809a 0x2ae407289048483) (w 0x1214120426b87da 0x9d602e8aa08483 0x18fa13bc3a906f9 0xbb418642898a82)) (q (w 0x172c29d85ce8567 0x5d622c8174857f 0x48e091811b0011 0x3e0a0800f0279) (w 0x160c0fd83390f95 0x163c2438ada83f7 0xa2e174828a859b 0x171c361854313dd)))) (q (q (q (w 0x1b14383856f1102 0x17242d98aa285a7 0x2292170c44b074e 0x20e2173c5850be6) (w 0xcb2179c3330796 0xafa17dc8df13fe 0xc742658409087e 0xc16237887485fb)) (q (w 0xc8625481951361 0x233a191c3a906a1 0xbac354433588b6 0x4e4470896a8673) (w 0x18c106433d8166 0xd8622085fe841b 0x196a1b9c95d0a71 0x10221bfc65516a2))) (q (q (w 0x6044e8438188be 0x1c3c53680e50986 0x2cf4062439388ba 0xe5e1f383eb080e) (w 0x109a1cdc5090b89 0x1e40c443b989f2 0x114605988d28893 0x11861e882690a6d)) (q (w 0xee223cc27d1501 0x153c40d43b98b0e 0xf2c23884a8897f 0x12162428a0a8997) (w 0x105a26dc4811415 0x2782280c5430a9a 0x36c14b45078afa 0x188c54d80c48a27)))))) (q (q (q (q (q (w 0x14c62fb8a128a5b 0x22f4261848305b1 0x21a16cc5f7097a 0x1694202408780ce) (w 0x14ee14e853593fe 0x1ffc3c3881f1595 0x2dc0f18b328a83 0x157622384b08ab7)) (q (w 0x3e42d2c1f5114d 0xa601680288b8f 0x227a0f5c28703d5 0x172e2c181f50666) (w 0x1082179c47705e5 0x1a6a1dbc3b3076e 0x23022e7c0631136 0xa22c9c5930692))) (q (q (w 0xfc44ab45d7935e 0x17d6171816c8bdf 0x214c14580b7017e 0x19a430a82a70fba) (w 0xafa2ffc2730ada 0xafa0b8c16f02e2 0xa92300c2ed0a16 0x1d404e424d849a)) (q (w 0x74c11a8007012a 0x60417f826b044e 0x17442ec88150b76 0x2ae444b890508ba) (w 0x1cdc1ca838b06ee 0x108c2448425156a 0x1d61f682c90b2e 0x100a0c0c481146d)))) (q (q (q (w 0xdfc565426b88b2 0x3541c042ff84e6 0x53e162814e86ff 0x100a1c0c45f0975) (w 0x231a244c3f1019e 0x27040aa84030042 0x16ee0e6845f06fe 0xc5415883b70a49)) (q (w 0xddc1bd846c876f 0xf7c1ec837c8a4b 0x346068814c8bb3 0xa4230ec5f7163d) (w 0x2bdc27b46258cc2 0x192e14482a68c7f 0x28d2335c3e70f9d 0x392339ca550d66))) (q (q (w 0x33452946758006 0x2ae403a870f0726 0x92a03acb410bf2 0x9a455743938f76) (w 0x1a6613385368d17 0x17c2353c5971355 0x1e3c3be426184c2 0x1b5e1d683a90d8b)) (q (w 0x282236ec5890295 0xd344f646ed87c2 0x1c1e06c89068dff 0x108c197846f108d) (w 0x20fc4fd4423884a 0x8b4269470f941a 0x134e0038674845b 0xae200802b0879))))) (q (q (q (q (w 0x1f6a21ec5bd0fcd 0x212233ac62d0d0a 0x16dc2f58a5704be 0x276c38787f084bf) (w 0x73c25d472187da 0xefe1df88d48e67 0x1cde36187871101 0x8a23a3c9b30a0d)) (q (w 0x21a114c2d5046a 0x15cc1b0408787ba 0x73c22f8604846b 0xd861fb882085ab) (w 0x290a1fbc06312f9 0x4444744605823a 0x9f444988328223 0x1c4447c82188e93))) (q (q (w 0x2341ec809c8e23 0x75e04e81d6811b 0x29d21ecc33f06d9 0x155457d478d817a) (w 0xae60e482b88f2f 0x136a1c4c5830711 0x122c30e43f387e6 0x187624b86d689b7)) (q (w 0x2e236bc5831291 0x15e42d040b98afe 0xa2e2ba828a8b43 0xbea362c4970d89) (w 0x160429e42fb81b6 0x7de2b881f68a7b 0x19ca3d1c0f91351 0x15cc2a0467388ee)))) (q (q (q (w 0x1ed611188ec8a83 0x1eb23ddc9310429 0x21a3d6c57505d6 0x117c298408780f6) (w 0x115622a8a108a63 0x1f2e2c784871415 0xd423eac0cd144d 0x12e450f841f07b6)) (q (w 0xd462b0855706ee 0xa421c3c3870735 0xa1c098829f0592 0x12f41c684c08737) (w 0x1be03780d08fb7 0x1bb2068c5f71189 0x117c4f146ed8bee 0x1f7e3ea80088fbb))) (q (q (w 0x1bbc334880d0f05 0x15e40fa85a10df6 0x1c7e0de871e8b43 0x9820fbc1b903ed) (w 0xda130c5bd02c2 0x314301860b0d56 0xbec2b4823a806f 0x114c3db423b8f82)) (q (w 0x79430442fb87de 0x54e08981528f07 0x2562379c1090de5 0x1daa3dbc56f098e) (w 0xa5c14c82df03b6 0x940a1476b8a06 0x24942ae4025827a 0x11d423883750abb)))))))))) (q (q (q (q (q (w 0x184c48947e795aa 0xb461a382d08c27 0x1d323fbc31d1605 0x15ec2b9831f0a1a) (w 0x1dfc1ad82a48e9b 0x10221adc5830f0a 0xf3c42047f98656 0x169c40543cf81e6)) (q (w 0xfb438789949003 0x1c0e2a687028e1f 0x1f4623883e90fa1 0xf2c405c44b13b9) (w 0x207e00788be902b 0x15e42cd88d70d5d 0x12a41c285c48d5f 0x7e440f4385888e))) (q (q (w 0x11dc0d9854701e6 0x1a662858698903f 0xe02399c45f0e65 0x10f20e1c48f0386) (w 0xed4566443d86f6 0x19a432487ba9043 0x1b944de47bb83de 0xfcc242837c905b)) (q (w 0x18c2b7895e87e7 0x17aa242c0f90afa 0x1b5a2c6c58d0b7a 0xb043a447978f2e) (w 0x20e622c88a89067 0x20a241fc6ff0011 0x20a61f689051572 0x1bfa421c45b0ff1)))) (q (q (q (w 0x20b4384484b8226 0xa5c16f82bf04d2 0x1d6c38b8569087e 0x71c0e284050812) (w 0x1d84281810501ae 0x35e08280d702aa 0x71e13e82c11479 0x209420183ef06f9)) (q (w 0xfbc5ac429781c2 0x1712416c4030812 0x195c3c6465f8cbe 0x160453248538f5a) (w 0x58c3f4485f84e6 0x17fa0b1c5bd0922 0x10222dec57d03c6 0x170e21f85c3122a))) (q (q (w 0x1f62080c1010be1 0x1f6606d85ff88b6 0x12fa434c0b5162d 0x1eb4175844b0a92) (w 0xd440f867c897f 0x151c2578383073e 0x1dfc2bd847713ae 0x50437c86bb0dde)) (q (w 0x6cc37d8631001e 0x28c41fa8670806b 0x54c3738009050a 0x1fb425f4153822a) (w 0x13ec1b8439f900a 0x230c0c0860e87eb 0x206208dc5970236 0xe7e1cf85490a86))))) (q (q (q (q (w 0x2225fc4830b19 0x170a2a1c0df0c42 0x1b0c48c8a790166 0xec43c454983c6) (w 0x190c340869b0c76 0x152401dc1e300c6 0x1f7a2cbc2e30b1b 0xd24362462193c6)) (q (w 0x51c04b46718a3a 0xd0c2b2841f084a 0x1e2a04bc5870ffa 0x1bfa0a3c5b308e2) (w 0x99431b411f823e 0xc7c19882ed05ca 0x211443081471112 0xf2c22581b910f6))) (q (q (w 0xc7e2b9850300c6 0x16ea31bca230e95 0xbac39885bb81aa 0x1c9233ec7250d52) (w 0x1d1433e86c5858a 0xb42373c74b0c6e 0x13e450346ff87c2 0x1d5c27c86fe8f17)) (q (w 0x24017863b00c6 0x190c100871701be 0x1aa416f82e30a92 0x1f540f1850309aa) (w 0x1a52017c6e708be 0x190c3618a7909c6 0xbc0e787170402 0x1b9c0f1850308be)))) (q (w 0x37e5118744805f 0x1d12017c74b005e 0x18dc01787310672 0x2d2c11b8074805f) (w 0x30c3ac85f90fc6 0x1d2c01787611696 0x5f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(5,222660030251014),(7,1261025489527685125),(11,68726389399605),(13,16979533911),(14,990906280721301637),(17,180326417113093),(18,15090697708020980457492),(20,14765301893),(21,75566055071195379098886278),(23,136904701648950),(24,76473081297118850762317849),(25,1044962120432017583),(26,62642404902175426137640327447937466386),(27,58487999423692390964632989722426261508),(28,881516675482622794116695769092),(29,1029996943872833706721938939929),(39,8523301086194899755143),(42,1261037034869563397),(45,1261025489796145157),(55,7416311779893550694533),(57,99512312578073),(62,56825896815999337094086789),(65,93096733982840337333674037),(66,1035950524204638342),(67,61964864567030738534408327),(70,68009715098090362155139208),(72,932341340871843994),(73,131401304367238),(75,41376927459829559660418733687952318608),(82,1033125767164584837124),(83,129660319644891343849947155),(85,100617461899396),(88,968373436022988947),(92,196819494297679),(96,1787976884513071108),(97,16980181079),(98,1918587496001439842308),(104,1126036811141275807),(105,6288136306716938497622646924394518),(107,623981023954209833457831567496),(111,136904298651700),(116,27203708975695270909239300),(119,1261090910469521416),(125,1040451375120138444),(128,74357719596932352993378470),(129,1013428127148531847),(130,87421443301508),(133,70126184003803232857030790),(134,1842001386330562566),(135,118211594150041),(136,8523224525002509590663),(140,115461875736710),(141,8302003219252859297939),(143,1040449725516734599),(144,14429905055),(145,118209782145156),(147,963857191877664901),(148,963870386419859607),(150,1121500773102297223),(154,29319919473868719394070550),(155,1121523315238314167),(163,309520072655047512639608119328),(165,135254830145734),(167,9187302795410364612756),(169,7933005276387560652953),(173,1270082716897075218),(175,106389051208812818512216095),(177,66499000721093323551645828),(179,981889732597473426),(182,2140070034721686568964),(184,14020088505348523270165),(185,1585320400316006429),(186,14698143901),(189,703187724824897537175839735820),(192,1108009218089869462),(194,1153060608801169580),(197,123705863938078),(200,14094467093),(204,67405731857672160349945996),(209,7674732831760427630725),(212,120960373112966),(216,86871082541081),(221,202318529019952),(225,123709018071197),(227,100617461989529),(234,7674777890300112208007),(235,4543774787472993519448473048547464),(243,11363716796102272516101),(245,11074043957),(251,36574359911822230848479254),(252,12618104422856248205331),(253,463918594066161671),(254,10330568511489306730504),(256,162730137034769),(258,62569327548896196110172300),(260,569512266614744402236087009415),(262,7647077554179324191286885519458329),(271,66498484090639526938181777),(272,283758665448914974),(275,103915929854108),(276,12819341489),(277,11363433067676212371462),(278,13134604257416167530541),(279,15385147558008279416877),(282,1711436585126076507),(284,16980025501),(285,9187518981388497002628),(286,11074117764),(287,74356280566225577106915463),(288,9076811512392852299977),(289,12685025454),(291,3579091728798947942420),(292,170980970782773),(293,13578452015094321250382),(294,767558489919364904460925255702),(295,202315508604967),(297,1121523314164293729),(298,24181209932196912868524040),(301,76169374120719644240347284),(303,1153060609338360028),(304,609136020754375697937693139101),(309,120410617389204),(310,1450128),(311,1071984270166769830),(314,1261024939771871249),(315,119860794851527),(321,67103020796430335752716433),(324,1711436585126035507),(325,1387177408264028205),(327,544975689233932308),(328,16711950520),(330,846777897163571333),(331,990905181209534621),(336,1396149973036613654),(340,1950163645703176214),(342,75566940541927565844488375),(345,4611969778742104145949),(346,855785096552431766),(348,8301967182756440096913),(349,74355727132375417971966087),(350,195721459195972),(351,1711436585126035516),(355,140754199945369),(358,139103322169534),(359,16980353230),(360,8560329696077853892743),(361,563016481123106876),(362,1153045213155139729),(364,1121520017038975136),(366,815247201609703581),(368,7707625169460326702093043853803549),(371,1139547610358988974),(375,14020088509750529458235),(377,31133418915280302805082134),(378,12618104422856517148694),(380,84628386433217747979804692),(381,123709756448921),(382,14020192097488217800741),(383,56628875812917),(384,138551150149788),(386,1108003719926767687),(390,283760314716356638),(391,12819292332),(392,12819202207),(393,3579060203601489240086),(399,4612122915424897835033),(400,7139707797642486811412366069587999),(401,1035942826683719814),(403,923348437818286213),(410,1153045213423935648),(412,8389042205),(413,98530332314965985953374214),(414,812155164623748544738120376341),(424,633901168695811224612172914893),(427,106389051217816168939388937),(429,15237402456538739040278),(432,9076816019291618295955),(441,544953148775776276),(442,224306412503116),(447,123708212748441),(448,1013431975908999325),(449,1585320401457225760),(450,940940819941250617650820399181),(451,14020088513050675093573),(452,1540282755446136851),(457,111225160360682450720505932),(459,54502810323750902984086845019232837636),(460,13221855397),(461,1121520005964800025),(463,4612231007312170688537),(464,202317387915312),(466,202317387915335),(467,14020088509750529450013),(475,8818579613357780181175),(476,75264155684696749931675782),(479,12986944720490987782175),(484,12987070831176427241489),(487,215423632314552437366407176200),(492,8560329695528098496648),(505,9076811512392852275335),(506,9150621002836932591752),(507,544975691784421401),(521,1540282755446259734),(524,3579060201952221798408),(526,75566350228087963141791897),(528,122060220711062),(529,4990005140189343627692524196593672),(531,74357498236005667501949062),(533,118210990350469),(535,1040449725517078678),(536,129661795582611912733114394),(540,1044947826981871749),(541,14698111124),(542,1153056759973920987),(548,56825896815999337094086801),(551,3542193746400837730332),(552,13154099221),(554,9445746397715937599641),(560,202317388062737),(561,123709890871453),(572,1126024165750923445),(575,3542202753600092471326),(578,4464503919141158387737),(580,14765432979),(582,9445746396615486472337),(585,1139547607271923893),(595,1126030763626258622),(607,1153048513301143742),(613,12986944727639021772873),(614,1855546825399615556),(617,810733705035423879),(619,108211479504872670568833097),(621,1121523315909484751),(622,1612349146650951735),(628,10330415389651463372805),(629,1121531562716209305),(632,13423255699),(634,139104932700348),(640,1540298698364862486),(643,206716575621175),(646,1711563579859804237),(649,846777897163571353),(653,4095636594410358423596),(656,9076838540037728886919),(658,1135030266232430748),(659,1040453574142902404),(660,15237433991081509568534),(661,2250764014361342476316),(662,6287762397439232959580875475959812),(664,136904298455197),(666,115462144041108),(668,3080313),(669,7748533334249928302740),(670,4464607518425262374934),(671,114912388489348),(672,1878069770264739893),(673,66497856775239681491214470),(675,12618009843414641926169),(676,1878069771338489909),(684,66524144902164),(685,4280036467407403032595),(686,123323420671523353120055328),(710,20771378186945592053370388685252894745),(713,1040455223410835663),(714,1153060609606402205),(715,2535568626336131842452439756611609),(720,4464634540024033370134),(721,88521356574736),(722,11437512807084491972630),(725,202863116861448),(733,123707407442073),(734,130870832204267830588416022),(737,13134748381951769944117),(739,93696104915653750560301081),(741,3800421132487614677014),(743,2693463346434713788438),(745,139104932520117),(747,123708883902597),(748,123709689569425),(749,1157556511042060466),(751,136353804632183),(758,140753462083774),(759,13154820243),(762,309503447969474754899869843460),(766,131406270963909),(767,123708817088660),(768,1711436584051908637),(769,218254266122244),(770,824256599485046919),(771,7707625169460289786072603707146268),(772,222652312633348),(773,224851335888900),(774,7748447747163028619411),(775,981902929958609095),(776,3514653),(777,3320765255824928448516),(778,3547445),(779,1261061223655587857),(780,3547409),(781,216060075294796),(782,140751918473423),(783,14967037982),(784,120959769223302),(785,1396163717401862163),(786,136904298405940),(789,1008928926440464542),(791,3514649),(792,3547417),(794,3318043),(796,140754468700333),(797,89464274048512063294210054),(798,169328347856916),(799,77380329325404252087566502),(802,486442088486084625),(803,3481897),(804,3547433),(805,7708083209995277477868291091644438),(806,217707194990636),(807,222657145061452),(808,222105241501740),(809,224854020571180),(811,2531609),(812,6567757048903082606739),(815,309521886338974379356073525268),(816,136901614051380),(820,3547447),(821,63775190853172831648473113),(822,1603345246266236933),(823,29017540449518823783596048),(824,140752992264399),(825,29319845718411576177057817),(826,1265551632163700761),(827,3252551),(828,2804229396311381688324),(829,3318097),(830,1013411079617159192),(833,59378527404049),(834,3481929),(835,3514697),(837,162730271252497),(838,126035128804232467466305562),(839,217709342736460),(840,15385737618081358192660),(841,100615582834820),(842,195720318058549),(843,127008492937417),(844,202318528774189),(845,162731277991944),(848,3514711),(850,828761849185075337),(851,999917328870596761),(852,8389099573),(853,1783478785128718412),(854,9335174019656951717910),(855,36574286151886229029330966),(856,208915598884924),(859,2892105),(861,3514721),(862,123710025187532),(864,18135842811238431282331656),(865,3416421),(866,136901614297112),(867,3481957),(868,1265575274214080580),(870,62871559102898836482433156),(872,53499321445004075986599974),(873,3481959),(875,1396163716932059143),(877,15101321420),(878,136904097587398),(881,36574359997420863291260945),(882,3481969),(885,3023129),(886,1121520015763562641),(889,123709487784083),(890,828761849185288349),(894,1153060609606779084),(897,15385147571205036466236),(898,140754468700308),(899,115458989695109),(903,1121518367435980932),(904,1333175451066171430),(905,725163654659670032),(908,109960826658825),(909,15385971787109302181924),(911,9297807599672186118169),(912,136904097628375),(921,1013431975908974737),(922,195719982514229),(923,1878069771338547260),(927,1004420927825969182),(931,37783396411923846496968736),(932,828762948898046100),(934,940942028867065712736106782728),(937,114861087508183985141809188),(949,455616644918064994845746585692),(954,12618036868861838114889),(955,100617461948569),(956,14430011540),(957,4280140080439831953476),(958,118211594543302),(959,3383639),(960,215426352508498191853126098952),(961,222653587800070),(962,3383607),(963,3416445),(964,3121505),(965,136904701649097),(966,10330415388002196004872),(967,140753462083795),(968,35666780058348179494699027),(969,292182262238213470250569220104),(970,2393557092255444932944096265420817),(971,12618969110135473364999),(972,86321663099012),(973,544988887534608416),(974,1261055726567235591),(975,11437512784544503603222),(976,11437373172956055117855),(977,28412966742131483441569812),(978,122060220809366),(979,1013428127551529110),(980,115462211281029),(981,138002199650437),(982,11363757328498918924313),(983,1121527164670107874),(984,139104932954332),(985,141303955292256),(986,138551150108828),(987,545000433346469956),(988,17249017980),(989,15975411822828427010084),(990,139104932823228),(991,1400672816600842272),(992,136904701452472),(993,8301750989632757203080),(994,139104932905160),(995,139104932864148),(996,17247993976),(997,123709488251015),(998,828762948696793238),(999,35666890761360860283920409),(1000,35666890761363059643039776),(1001,120960373596361),(1003,14765670421),(1004,1013422629590573209),(1005,1153045214564819104),(1006,123708548292741),(1008,140754200223928),(1009,140754199961781),(1010,103366442524819),(1011,15054128499941815541792),(1012,968384434159108228),(1013,25233924214),(1015,9187519001181518635156),(1016,14765711508),(1017,1950115267661455413),(1018,1130504673687732372),(1019,195726291214372),(1020,120960037585029),(1021,14832746653),(1022,9187519004480523280566),(1023,3416373),(1024,5071218969410016814310837276057734),(1025,112713432014995),(1027,88521223381088),(1028,1391626030229389320),(1029,12987070831176628543513),(1030,3383655),(1031,815204862559199255),(1032,119860861976724),(1033,100615985537171),(1034,12987070831176158781465),(1035,9076843046387410083975),(1036,37783433305389451108917273),(1037,4612235524110300184636),(1038,12147925126),(1040,126457260597391),(1041,113263187828870),(1042,112713432014996),(1043,101716906410039),(1044,1139534415212519558),(1045,1121496924475875481),(1046,120960105128084),(1047,2531625),(1048,11363748355934951743508),(1049,824258247879999636),(1050,7416419867934143488133),(1051,15237474527328594223135),(1052,8080520668986331078804),(1053,1126035162746568767),(1054,136904768413849),(1055,8523364151432485945476),(1056,24181209932196912868540424),(1057,123708816654469),(1059,29319919473868721944264712),(1060,1153060609338491102),(1061,1040449725516685447),(1062,1108016365116571827),(1063,1153060607727427743),(1064,309521886338924839761984585760),(1065,37780887443024900887027720),(1066,66498668612138854335643805),(1067,8523413684433733386406),(1068,1396172513494884405),(1069,4464535452035601326102),(1070,28412966863738020437475350),(1071,56628540252182),(1072,309520072655047512638869700640),(1073,1585320401322975264),(1074,1333105625097617433),(1075,100067437764742),(1076,1967628966458616865710637108477956),(1077,13208400242012121096262),(1078,14020088513050674954285),(1079,140754200363239),(1080,37783433354950488694947876),(1083,1477234008990990344),(1084,1477234008990990361),(1086,1477234008990990404),(1087,14020088509751603462227),(1089,103915996954781),(1090,103915996954652),(1094,1391629878721413128),(1096,1121499673590669445),(1097,828761849185280148),(1100,85768416796697),(1102,12987070831177568067609),(1104,1261038134381191175),(1106,9445872511700381974702),(1107,11437512780696078565398),(1109,14093623317),(1110,8301940165559205372040),(1111,828746454008922145),(1112,208915598884956),(1113,135254830145686),(1114,1711436586065240109),(1115,31133418946815949248544841),(1116,85770296074293),(1117,66497856833787026402869393),(1119,31133160660864922755940356),(1124,55617266090229097342877788),(1125,13209409044479287418887),(1126,10330613578273650843665),(1128,828761849185075332),(1130,12986944721041146249247),(1132,4464634535077372117014),(1133,105015575683230),(1134,9482630857770965188758),(1135,115461875736729),(1137,118210654806169),(1138,77380587521268439068123285),(1139,1013430327111630998),(1141,67102393539577835217404049),(1143,14698602694),(1145,8523251547150365376687),(1146,8560329696077853819015),(1147,64684800195310100008870021),(1148,1179697),(1149,66497856797758229383905413),(1150,1477224663142137881),(1151,1612345297286537271),(1153,71939277553794800009076881),(1156,9187302795410767290516),(1157,9445872513899875238098),(1158,9445840973305092604063),(1159,16980386002),(1160,1391679912608104484),(1163,93696104699460626340372505),(1164,1878069771338743844),(1165,1477234008990973960),(1167,7261394823090025093714254871494660),(1169,14430101705),(1170,224306882363473),(1173,495452587550965768),(1174,12986944727639021322271),(1175,1153058960070008927),(1177,15385147571206110281796),(1180,9445872513898734305481),(1181,120960373399709),(1183,120960373399685),(1184,12618104419006816657427),(1185,12618036865012607426579),(1186,1612345298024710199),(1187,1612353544697462839),(1189,120960708944029),(1190,4612122918173677158432),(1191,62871559003799854209179781),(1192,539803519761609985081052635269),(1193,1585320401323008032),(1194,118207633866782),(1199,36574359997379078627966984),(1200,1135029716073283614),(1201,11437841578103627202598),(1202,1603345245260062756),(1204,1265563178176503830),(1207,1477224663142154265),(1208,162730271219717),(1209,76171551124778208997392574),(1210,162730942341125),(1211,3578907068569640706070),(1212,154484605239304),(1213,633901768251202468255308652564),(1215,1126026915335233695),(1216,9298167939327006572692),(1217,7674750867053080666247),(1219,29319919527915765965029384),(1221,1396198901773951014),(1222,968389382095954055),(1223,196819964190775),(1224,24181209923189713613799432),(1225,940942028867043206283848548388),(1226,115462143901828),(1228,1607802660835196936),(1229,1603345245595574277),(1230,1076486768202145926),(1231,1771058585455820980232),(1232,1130504673687797908),(1233,111234678907652679548665902),(1234,202318528774192),(1235,9076798001593969074199),(1238,56826192044970959208398996),(1239,15101305038),(1240,36574359997414817252638752),(1242,1153045213558153376),(1243,1139547611433017528),(1244,463918595073040409),(1245,6789217058628868120709),(1246,1657384043010195473),(1247,8117472703928905965716),(1248,828750302635262087),(1249,110514140446885),(1250,9187550532977523703905),(1251,135254360244374),(1252,56826890376898315890425389822840610820),(1253,463918595274367001),(1254,139104932839614),(1257,1603345246266908708),(1258,292183169190877666690411528214),(1260,12617964804669589348377),(1261,14765670533),(1263,10330568523584068886553),(1264,206716575621238),(1265,120959769223301),(1266,1044962122311262409),(1267,5903647236803349586053),(1268,14429708441),(1269,1153052361591742654),(1272,8560329699926145007752),(1274,2924853),(1275,1108003719927685270),(1276,136903627759766),(1277,136904097587350),(1278,140754200355017),(1279,14094540948),(1280,13171497719174300844068),(1281,101717040627765),(1282,127008023134415),(1284,1153045213624918161),(1285,1108007568553951367),(1287,1108003719927357575),(1290,9445859002550767567054),(1292,11363757332347545362452),(1293,139102650998985),(1294,139102650605721),(1295,138003609215111),(1296,15101255830),(1298,120960708944025),(1300,127008023060630),(1301,206716306645045),(1302,16980385940),(1305,120960708747417),(1306,12986944727638752878617),(1307,1108007568822427798),(1308,16980582584),(1309,633901772974231061094550904981),(1311,9445746397716005118153),(1312,122060220588185),(1313,824256599485046934),(1314,936859236700397701),(1317,563016481794441284),(1318,1121496924677243037),(1319,99516138307731),(1320,123709689569481),(1321,6641530511650326749316),(1325,123709152665801),(1327,195721459195957),(1328,1697925786243924004),(1329,12618577314011262107670),(1331,1261061223655571473),(1333,950360688592978068),(1334,1153060607928967368),(1335,9261373532570748764310),(1336,1153058410314768537),(1337,12987070831176628568093),(1339,138003474841748),(1340,229255422582804),(1341,1153060607593504972),(1342,139103322169492),(1343,10330568524683177787400),(1346,120960373399686),(1347,1396163716931960851),(1349,12618104421206980812825),(1351,8265145769249180598430),(1352,59152998839367450426976544031336939564),(1353,12101501009351378804804),(1355,12618036865012607639574),(1356,120959769190533),(1358,1585320401457348681),(1359,30830929165428868883472390),(1361,4612176960270029504558),(1362,609136019573626447386241253510),(1363,1333122118241878024),(1364,270246217769156616),(1365,1153058959534121150),(1366,15237433991081509568537),(1369,100067236438167),(1371,14765711493),(1373,1603345245595476013),(1374,8560226109437932413073),(1375,1333105625097601049),(1376,1153045214430593184),(1377,1035941177416278183),(1378,4095641104608263618604),(1379,990907380434272388),(1380,9932873797),(1381,169328817643570),(1383,12987070831177568575568),(1385,14020088509751603486811),(1388,1261055726097432583),(1393,815242802085937182),(1394,14020088509751603200059),(1396,1819484489450373164),(1397,855784546461073558),(1398,26575585329),(1402,1947346557761733558664032065798188),(1405,12617964804669790674951),(1406,1126035160665809055),(1408,140752388079727),(1409,195721458909220),(1410,88521223381022),(1412,36574286079797845108662292),(1413,123705863905308),(1415,14966947999),(1416,6789226077372927369239),(1417,1657381293090275375),(1418,57732997103667068974366868),(1420,62569327476838052316414088),(1424,126456051982423),(1429,1153060609338237118),(1430,261235717630377988),(1437,860291444757594268),(1439,9224412490428382109855),(1441,1387137825643855877),(1442,1711436586065797212),(1443,139104932864184),(1444,206716575621207),(1445,1139547610426384585),(1446,10330568534580795744276),(1447,1044949476248707141),(1450,8523328117690885988497),(1453,16979828883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742959,get4 s2742959 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742959 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d60f187ff0e35 0x1d603a843f0a81 0x20fa11bc31511e5 0x2d6c4ed83158246) (w 0x140c2cb44e388d6 0x1d6401887610d52 0x1d1416284d50eae 0x1d2c362874b0586)) (q (w 0x165e30587e68a83 0x943f346378f3a 0xca41ec87fa8dcf 0x13c40980090c42) (w 0x14437381b30e7a 0x190c35a8ad90c76 0x13e426a8a790c52 0xbac39882e30a82))) (q (q (w 0x140c32287170d52 0xb143ac80310ec2 0x1d2c161874503c6 0x98c4a8800887b3) (w 0x86c027881302ea 0x6ac0d981390e7a 0x18a432186b50c6e 0x2fc05b8549104a)) (q (w 0x1cc438b83d90166 0x1aa428182eb0c8a 0x1d640f180310ec2 0x1d2c1618745058a) (w 0x4e63a586c50a82 0x1d2a10dc3ed09c5 0x91c3ab43d98d8a 0x91e4fd8a2908de)))) (q (q (q (w 0x1cc43ab80bd12f5 0x86c2f989fd1132 0x4e43a582c30e8a 0xb8c01d421b87b2) (w 0x78c35485031232 0x91a01dc7570ec2 0x48c18a80cd1132 0x10fc3f889db0166)) (q (w 0x13541f681370076 0x1d1409c83d90436 0x210201dc74b0586 0x108c0738135060a) (w 0x94c46e412380c6 0xfb43f089fb084a 0x4d601d874b0b0e 0x1d2c09a81150e49))) (q (q (w 0x4e6446863c826f 0x48a10dc0730e89 0xf2c4aa81b307da 0x4d409b85870eae) (w 0x163209ac03b0f82 0x1aa4171850309aa 0xa1c0188760826f 0x4d409b87590262)) (q (w 0x213441540318eae 0x1cf42378515062e 0x1b840d784a90a5e 0x112c48c894d0d6a) (w 0x253209bc5030796 0x265421f8707115e 0x1ac38b42478806 0x94e0d581b502aa))))) (q (q (q (q (w 0x1ad420486c30fed 0x94c4a684af087e 0x20ac004873d08ee 0x91c2b483f10222) (w 0x161c09b873101aa 0x170c48c41118796 0x1a4a09bc1e30d86 0x72c0a7815500d6)) (q (w 0x14dc134871700d7 0x1cc406a81370dc2 0x1d84281811105d6 0x78c51c87590e4a) (w 0xec09a87570796 0x1aa018c74b0062 0x1f04018406b81aa 0xc7c39840318076))) (q (q (w 0x17c2088c7250eae 0xadc2928a8f09c2 0x20f458a87f50052 0x71c06d80ab0eee) (w 0x161c3e086f50222 0x1d842e9827d046e 0xc43a287590ba6 0xbc3a5803b026a)) (q (w 0x1b0c3c387528063 0x1d6a01dc5030ae6 0x10ba017c031005e 0x1fec4ed40318aca) (w 0x9bc12b82428157 0x33c14d413590ce 0x38c16441378502 0x267a0a7ca990812)))) (q (q (q (w 0xbd211bc0f900ba 0x1b7c125424788e2 0x1eec549824b8ca6 0xb8c36586810dc2) (w 0x1aa4581854905d2 0xf2c2c181e30a06 0x27d4581425384e6 0x24ca12bc1e30c7a)) (q (w 0x264a17ac5030ae6 0xc162bb850305d6 0x265218ac3ed0801 0x1fec3fc43d98156) (w 0x65c0c6442386fa 0x1fe234807f031e 0x65e13785fd06dd 0x2aa2217c1130011))) (q (q (w 0x28ec16444af85d6 0x2d2c22e87c7168e 0x1386017829f0bf2 0xdfc3a284af0e61) (w 0x9a40308761058e 0xe3c3ab87170f62 0x12cc1ed838b07be 0x116c261437f8bee)) (q (w 0xbc1be87db06fe 0x14744f5437f8bee 0x198403084ae871f 0x1d844fe85ad0eae) (w 0x17dc0178587139a 0x12bc3b043db84d2 0x18416380c30e8a 0x1d644fe82690eae)))))) (q (q (q (q (q (w 0x2c2c38b83db090e 0x12fc017837f03a2 0x1d6c18385f7071e 0x13e406142c78e4a) (w 0x12be55d8a9087b7 0x12ce22e8a6d0985 0x12fe28e83a90c7d 0xdf2217c42f0a4d)) (q (w 0x115426087db0c3a 0x2b2c17587311616 0x78c26786cb0c2a 0x1d642fb84870a06) (w 0xbc13985450b06 0x117c25e44558aea 0xdfa271cb0b0e62 0x2c2c271848b0906))) (q (q (w 0x123c39e437f8bee 0x1d640a487a1097a 0xc7421f8a210812 0xa9434a85cd01ce) (w 0x18543c286c70e1a 0x2b2c33e86550cb6 0xb1c2fb837f05d6 0x11542ba802f04e6)) (q (w 0xb1e28187250eb6 0x78c26782eb1401 0xb1c2a5850306fe 0x1d6c01782730aea) (w 0x1c943ad86250e4a 0x1f1c0a484b2858f 0x1d843d98b4b136e 0x161c392875b058e)))) (q (q (q (w 0x115c23380fa858f 0x32441f40fb87da 0x3ec38289db028a 0x16b41ed875907da) (w 0x3ee3b0858710de 0x276c064884b0011 0x8aa0a2c3ed0fe2 0x19a430a87bb0dae)) (q (w 0x3ea115c1e304e6 0xdf207dc5990f92 0xdfe2b283ef13ca 0x194454389710c11) (w 0x1b2c13787bb03da 0x2c0c12b833f0a3a 0x101422c831d06fa 0x1b5c412837f0806))) (q (q (w 0x1cc4331864301aa 0xba417582e30a92 0x9cc28181e30d52 0x161c27c84eb0e8a) (w 0xbc3ac858301f6 0x26ec0e288f686ff 0x1a0c3a286610e2e 0x13542818253065a)) (q (w 0x1d643ab802f053e 0xb1c07d837f063a 0x1d14330823a87b7 0x13541ed832b04a6) (w 0x1d6416380fb005e 0x94e18e837f0eae 0x11a428d839d06f9 0x1014204826507de))))) (q (q (q (q (w 0x1b8406a85370a5e 0xbac17185490e62 0x140c26a86a905d2 0x54406b812e87b7) (w 0x8ec2b486a50006 0xa7c46f80db09e2 0xf6c3a28661005e 0xdfc3ab83cb04a6)) (q (w 0x35e16380fb0b82 0x4be16383cb07b5 0x1f0404b807113e1 0x1284017829f09f2) (w 0x4bc3a24253858e 0x3ec129875711c6 0x2814408412f81ae 0x5141f6873108b2))) (q (q (w 0x95c35480b305d6 0x552129c02f04e6 0x9c04a83e303ae 0x1c1c3da82430006) (w 0x27a41c88a0507b2 0xfb406d853b0476 0x1d1416384a1028a 0x35c07d85c104a6)) (q (w 0x2561aa812f063a 0x42621781090a4d 0x3ec04a82530cc1 0x256097831d01ae) (w 0x23bc55e83dd06f9 0xd0c04b85650efa 0x1d5c27c87c10ffa 0xbc14f80d7012a)))) (q (q (q (w 0x8aa04ac2c70942 0x126436e40978b06 0x25439240d78692 0x3ee1f7826a812b) (w 0xea097c33f16a9 0x1e1c281873705fa 0x1ebc28e83d8828b 0x5120ebc5670ad2)) (q (w 0x205c47a422b85be 0xa7c01887fc8477 0x80c42b4031805e 0x94e2f9825e8487) (w 0x69604583190349 0x69416e88830891 0xb72065c0cb02ba 0x1e60d2818900f2))) (q (q (w 0x1dea0c4c0730129 0x1cf212fc5030ae6 0x69c3ad87590832 0x1442f185e10126) (w 0xe340ec83710f5e 0xcfc211837d0872 0x241dc812b065e 0x254098802f053e)) (q (w 0xfbc2b284f913fa 0xfe41fd83f107da 0xd1c40b836c8127 0x13e42b283f90126) (w 0xd6c26640938b0e 0x15cc2f883070a06 0x161c01787590ec2 0x13142728a4f01ce))))))) (q (q (q (q (q (q (w 0x115c2198435086e 0x24140837d06c2 0xd1c08c831d064a 0x161c197833f0686) (w 0x1ee208cc0930f52 0x2262095c62905ea 0x1ee20d3c1ab135a 0x1441b783bd04be)) (q (w 0x3e427c812b0282 0x4ae28a8095005e 0x88c559826f034e 0x13e44fe81371386) (w 0x17bc18e80cf0502 0xa7c00383b9098a 0x2be0578095005e 0x25fc559812b04dd))) (q (q (w 0x4c409484f9161e 0x102c017829f012a 0x22c102837c834f 0x221407d81870e2e) (w 0x6ac0dc8899037a 0x4a40578135034e 0x13e44fe80950262 0xc9418e80cf087e)) (q (w 0xee4262855f0bde 0x102c017829f000e 0xbd435a8a34815f 0x270a09ac7c90e7a) (w 0x5fc10381370446 0x17cc28e898104de 0x2bc306843b06fa 0x33c192875b0312)))) (q (q (q (w 0xbc14f80070bde 0x46404984f913fa 0x17c415486be815f 0xdbc1de83ab0962) (w 0x157c13781ed0082 0x1efa0c3c9e50a3a 0xc1c1b782a1077a 0x9bc2f881ed0082)) (q (w 0xef43df82a6834f 0x139c2ed823b04e2 0x131409541d983da 0x10d40d381d909e6) (w 0x27fc18e837d0866 0x3e40c38583080a 0x13e44fe843f012a 0xf920d3c587005e))) (q (q (w 0xda41b6838d00ce 0x7641ff81a683b3 0xbc07c8009030e 0x24c3d4843f012a) (w 0x2bc27c85870232 0xb4208cc7450f16 0x11a438b837d07ae 0x6f400480e101f6)) (q (w 0x2540c481191132 0x2bc04987a909f2 0x1e2c3ad87450f16 0xc5401f81968127) (w 0x161c1f68031141e 0xca40a740af89f2 0x1c5c1eb87ee8233 0x22640de80e1052e))))) (q (q (q (q (w 0x9a411b414f812a 0x9bc38b875903da 0xdec1d683d7015e 0x2be27c8095005e) (w 0x18c435f8a730f91 0x1cc4059807305f2 0x16640578297105a 0x53c4fe8095005e)) (q (w 0x17f427640af877a 0x100c204856507de 0x1f24225812a830f 0xc413787310eb2) (w 0xc7401f804101c2 0xda41b787ef098a 0x27f42cc80af0476 0x1d6c0a7858709f2))) (q (q (w 0x16bc08c84890012 0xbc14f858709f2 0xc41a380088063 0x1e2c04984890232) (w 0xa7c2c384f90b5e 0x1e02018c745005e 0x1063b1876900c6 0xecc02088011389)) (q (w 0x29ac1a7831d0762 0xf9c2b283ed0812 0x24fc07180290ac2 0xbc2c3832f0012) (w 0x81a049c489012a 0x14742f484f704b2 0x109c19585a706fa 0x15941f7840914d6)))) (q (q (q (w 0x24fc07180290ac2 0x24c017829f0b0e 0x1d82049c4890012 0x4663ac80af8222) (w 0x446098811100e5 0x1d9c1e580631321 0x1d6c40788990222 0x38418e832d09ea)) (q (w 0xbc4ca84010526 0x16b40498003012a 0xbc412141118b0e 0x17aa095c88305ee) (w 0x8940b4807f0332 0x4ac0c6829b0732 0x384204832d072a 0x46203fc0030912))) (q (q (w 0x30c03941198262 0x1d6c03f81198232 0x15842b483ef07da 0x24c04a85870222) (w 0x283c2f084f680ff 0x4462c383ed0dba 0x2342095c1190129 0x1d6a0a7c9950ad2)) (q (w 0x53c07081698256 0xc03f85a70222 0x1cc3ad407f8126 0x38404a81690816) (w 0xc03f8565132a 0x191c388407f8126 0x27438c81410c5a 0xa6c0d581e90466)))))) (q (q (q (q (q (w 0x80c0228883031e 0xe54279881703da 0x61c2b48565065a 0x4ac07089950812) (w 0xbc3ad807301f2 0x24c00180950262 0x9ba022c07f0b0e 0xfb436e8a0f0bc2)) (q (w 0x21bc0498587008a 0x1c640a0404580fe 0x7a411981ab013a 0x1fe07c829b031e) (w 0x4ac03f851f1105 0x10c023858709de 0xe541c58565009a 0xc2b483fd06fa))) (q (q (w 0x1cc4ec86a30c62 0xd2c1f7831d0082 0x1141978093069a 0x13604a802f07ce) (w 0x1e3c17b8311093d 0x169c08c807f0bd2 0x1a8c318804d09be 0x104468807313b2)) (q (w 0xc741fe838b072a 0xc04a802f0b0e 0xd340218047065e 0xdf41f385690ac2) (w 0x24c022834b07de 0x1141a681688083 0x10420480e10126 0x1da433a8b4c8083)))) (q (q (q (w 0x254017812b0ec6 0x24c022834d065e 0x3840598401063a 0x1c5a020c0410806) (w 0x2b1a021c7570f2a 0x1041bb84db13b6 0x11bc0d58792808b 0xdf2023c4b90986)) (q (w 0x24fc07183ef1086 0x10c4978532809b 0x1cc431681b70dca 0x2cc0708269169a) (w 0x14fc1ef84090e2e 0xfbc023837d077a 0x134031856107ce 0x10e3ab80f90b06))) (q (q (w 0x11c5a685510d91 0x100c18e853f0166 0x160c07c80430802 0x10e026875700c6) (w 0x10c3ac84870e1d 0x161c2b98503009a 0x4c42708761005e 0x11402085f7012a)) (q (w 0x10e122890c8083 0x1063a280310081 0x24fc071802914d5 0xfe41ff853a808b) (w 0x1c5c2818682808f 0x23c0e9404d8eae 0x1fe26083bb0112 0x148402481a10635))))) (q (q (q (q (w 0x157c25a84bf075e 0x179c03f82db02ce 0x161c1a586db071e 0x254098802f053e) (w 0x23402640498a3a 0xa6c181822911b6 0x158c18e8021004e 0x179c202853505b6)) (q (w 0xa7c2c384db071e 0x38c28e8761005e 0x12424584f10012 0x117422f845b08a6) (w 0x114c1be85f709e2 0x1cc3b4404988b6 0x4c40578072809b 0x2812039c0950eb6))) (q (q (w 0x119c026837d07da 0x12403980c308ae 0x1d140188041012a 0x23623786dc80e7) (w 0x23e57e81350eb5 0xb4026829b1106 0x26542028a05063a 0x14743d7855f0aca)) (q (w 0x161c2cc886f03ae 0x132049c0e1012a 0x28144d08883011e 0xc741fc802d008e) (w 0x53c04a85870b32 0x10fc1be80930b4e 0x124070845908d2 0x1d6c3e7873c805b)))) (q (q (q (w 0xf9c2c186f515fa 0x101402685610ad2 0x161c2d3802d0ef2 0xdf4049802f012a) (w 0x124070845908d2 0x19cc39e402d887e 0x2aac57e8047860e 0xc4c39e408f8a3a)) (q (w 0x60c04880f90eae 0x158c29a829b02fe 0x10fc2c3808f0ac2 0xdf40168671009a) (w 0x12422c846901c2 0xa6a047c095005e 0x1e3c048c5630a6a 0x158404840938bce))) (q (q (w 0x2440238aaa8123 0x23c4418093093a 0x13428e843f0b0e 0x3841be802d0ce2) (w 0x254024845908d2 0x1cc024875b005e 0xb601887450082 0x312018c1cf0919)) (q (w 0x1062aa827b15f6 0x11e238844313a9 0x13d42ea843306f9 0x2d0a024c5b70be6) (w 0x13602c84e90cae 0x13202cc0630271 0x4cc153404d817e 0x19043ff87850c7a)))))))) (q (q (q (q (q (q (q (w 0x18c139869b0c86 0x23e404863c80e7 0xa7c2c382c90b59 0xa1c04a8131005e) (w 0x209a048c5f3005a 0xbc01682870262 0x13e42c385af012a 0x2fc02b808e8127)) (q (w 0x18cc0ad8818813b 0x3ac07a800d0002 0x4f40bd817901e2 0x197431786110286) (w 0x9cc3d682eb0896 0x6e401680bd005e 0x26bc3904001812a 0x3624383ed0b26))) (q (q (w 0x254017839b0059 0xc7421f8314815f 0x2f40f18257060a 0x1854386865b0d8e) (w 0xbc01682730f5a 0x1da40488761012a 0x25844fd40af815e 0xbc13980588187)) (q (w 0x1d9c0dc802d017a 0x25404880930002 0x35c0924001815e 0x1400180ab13ee) (w 0x4c4017829f0b0e 0x162002c3ed012a 0x2408f873d0366 0x9cc4ca80b3019a)))) (q (q (q (w 0x141f6802f005a 0x1cc404a80930eae 0x18c04740018002 0x4006875a800b) (w 0xba42fa40018eb2 0x3e435485cf0ab6 0x4139804d0aea 0x1d5c016802f012a)) (q (w 0x20bc55f400d8126 0x13613381dd0516 0x5b2018c0311581 0x27400282e3016e) (w 0x9cc3548073009a 0x25400080f90b06 0x6006802d005e 0x1d8400080930ead))) (q (q (w 0x26d423140018122 0x42a002c5f705b2 0xac201400d8652 0x902016c5b908ae) (w 0x29ea017c58907da 0x120c21e404d86f2 0x13202cc0010b0a 0xecc424404d88ae)) (q (w 0x1ce2c784970efa 0x23e1e184750951 0x112c0d784770e8d 0x24e06a88248123) (w 0x25619081930f3d 0x7e45a480f30069 0x27605b80a6806b 0x1bbc3bf857b0069))))) (q (q (q (q (w 0xa543a240359692 0x2ae24e8282814f 0xd2057c5610809 0x3843a2403588ee) (w 0x3862fb8a7081af 0x1f42075c76b0e89 0x7144f340f18882 0x42e140874481eb)) (q (w 0x1d12088c2c50575 0x3f42e541199122 0x4ae17b8744823f 0x1d1209ac2990e89) (w 0x36c3a241398586 0x50e14d874481b7 0x3920a7c29d0e89 0x3743a240e5850e))) (q (q (w 0x31e063874481bb 0x1d12067c0cf0e89 0xb043a240e381c6 0x59e13e874482b7) (w 0x1d120b4c27f0e89 0xa1c180416d8f56 0x5ee442874482f3 0x1d120bfc8830e89)) (q (w 0x237c3a2418789d6 0x63647187448313 0x1d120c9c8930e89 0x21543a2419784b6) (w 0x68627887448333 0x1d120d3c7a90e89 0x4b43a241c58dea 0x75e4a58744825b)))) (q (q (q (w 0x1d12058c0b10e89 0x10ac3a241d9949e 0x80e512874483f3 0x1d12102ca4d0e89) (w 0x26ec3a24207950a 0x8a640e87448447 0x1d12113c287044d 0x23243a2423395c6)) (q (w 0x8ee5888744846f 0x2cea120c2dd0e89 0x124c3a24243850e 0x95e3f18744848b) (w 0x1d1212cc28714a5 0x144c3a242398472 0x97e244874484b7 0x1d12135c4790e89))) (q (q (w 0x1f943a2426f8bde 0x9fe3a4874484fb 0x1d12140c28709a5 0x29ac3a2428385f6) (w 0x71e0e38744850f 0x1d12145c8330e89 0x1f643a24137826e 0xa5653887448527)) (q (w 0x1d12065c0cb0e89 0x1143a2407980f2 0xa5e49d8744808b 0x1e32070c0e10e89) (w 0x2fc0f3405f80be 0x79e3e38760817f 0x79e0f38a2d0ee5 0x5a62df81690ad5)))))) (q (q (q (q (q (w 0x1fc04485230411 0x5a40b281d90012 0xca41fc836306ce 0x130451f845f03a6) (w 0x1b3203fc48b07aa 0x5a63c783b3148a 0x74c03f840504de 0x16b400081291406)) (q (w 0x130401785850b52 0x122c51f845f07aa 0x17dc2ff805906fa 0x9a4495875c805f) (w 0xdac028874b0e2e 0x10143c785150766 0xdf424583d50002 0x1fe2fb85ff00b2))) (q (q (w 0x86432186c30579 0x23e402e874b03ea 0x1fc18e87170eba 0x4264802f0dda) (w 0x2040f58042805f 0x2bc2f683290a46 0x74c13680d1062e 0x117c1ea84c10b0a)) (q (w 0x1641be848b147e 0x10e2fb82570bfe 0xbac28181e310e1 0xab42f5407f8e62) (w 0xc741fc807f0b62 0x5a203fc43f0992 0x10c03f840507e2 0x117c017825702f2)))) (q (q (q (w 0xdf424583d5147e 0x17dc2c285ad00b2 0x17fc288875f0002 0xbe0f385c10e4a) (w 0x902021c2df0075 0x59203fc17f1176 0x6940bf4081886e 0x2d43c8407980f2)) (q (w 0x4a64f1879881a3 0x6a20b2c3ed14b5 0x46a0b4c3ed131a 0x2208dc16902ca) (w 0x260c4e34169956e 0x1e9c015837c82f3 0xfb42ab89db04b2 0x183c212402b82ca))) (q (q (w 0x4961f981250302 0xd143d388e706f9 0xfb42c781248303 0x28da08dc1650236) (w 0x1e9c1be84810056 0x594003825f0152 0x46c0818168800f 0xfcc0044007800e)) (q (w 0x2408981808057 0x2a60b28a990192 0x278c066858f0055 0x5941f680a9000e) (w 0xdf2003c3ed0806 0x1c22d84531246 0xa8c2a98944800f 0x1bec3778669101a))))) (q (q (q (q (w 0x1372015c1f50b02 0xac40683071602 0x42c32c402b8dde 0x1cbc17587548153) (w 0x3361c6846c8193 0x752081c2651625 0x1c7c395411b87ae 0x12e025823e824b)) (q (w 0x46a0b2c56d0b89 0x25e409d411b80ce 0x43209dc0f903ea 0x1042012c0250f3a) (w 0xcdc3bf880d10d6 0x165a086c4750a2e 0x5a631786bb001e 0x111c284887f0f9d))) (q (q (w 0x60623b83830f12 0x87a0d2c1390489 0x161412941a988d2 0x12e41a8827683a7) (w 0x8b20eac561083e 0x13f42d441d98462 0xa4349828a83cf 0x1752014c1c701b6)) (q (w 0x7ae2db88a5044e 0x133c00885050cf1 0x22ac2e4401189a2 0xac43c787a48413) (w 0xedc2fb8291090e 0x278210cc0010522 0x2210fc50314c2 0x7e4e08155003e)))) (q (q (q (w 0xb820aac1f50a79 0x8b622582bf011e 0x286211fc90b0ba1 0x15d43ff87870412) (w 0x90607e85288413 0xfb450d802d0c1d 0x54052402d868a 0x296205821a802b)) (q (w 0x916248849706f9 0x11dc545800f1391 0x162129c1b301e6 0x417340598bee) (w 0x97e2be879e84b3 0x229a043c1c1010d 0x450a426d8afa 0xa2e2bc87b684ef))) (q (q (w 0x442035c2c500d5 0x44b941118b16 0xa6e0e085428533 0x432018c1cf0061) (w 0x1254130410d8afe 0x51e220814684c3 0x60203cc1c100f1 0x166401741818366)) (q (w 0x1fe0e0807e805f 0x3aa0eac55703a9 0x152403a40eb8ae6 0xa762b9865e80eb) (w 0x24b2154c0b3072d 0x56c12d42ad8882 0x4cc2de425b82ce 0x6cc1df41338ab2))))))) (q (q (q (q (q (q (w 0x18c42bd803504a6 0x1aec377877f0df6 0x22fa01acb490df2 0x4ac03e42538706) (w 0x3740cd8311033a 0x4ae000875c80fb 0x320afc3c302bd 0xf404f400d8006)) (q (w 0xa1c203403d8146 0x1d62818074813f 0x22051c8ef06f9 0x278a0cdc1f904de) (w 0x3ec1be419d8ff6 0x58a158c0d7104a 0x248c0ce88ef08b2 0xb0603a86f082c7))) (q (q (w 0xb1e2b782c38b3a 0x16b2164c74f0afa 0x109456182b50bca 0x408a86a7058a) (w 0x40f342b58b0a 0x10e0ed804285a3 0x15a41f881110011 0x65c3da8aa48223)) (q (w 0x56c0b3825b0576 0x129a0cbc0db0b22 0x251428a855312c6 0x16043c2880d09ba) (w 0x20c406d42bb83ea 0x1e1c0a286b10166 0x1004066836a85b3 0x23bc1be8a1b064a)))) (q (q (q (w 0xd8216dc92307da 0x42c4c083430992 0x81c3f48229059e 0x163c0d382db068a) (w 0x28a0d3c92307da 0x28e491832506ca 0x66c1a2803f138d 0xfe2c781a70146)) (q (w 0x1052046c32f0119 0x92a051c4170746 0x76c01d419b8d32 0x69e23b82408077) (w 0x9063b889cb0ea9 0x15541f480bf1391 0x114c528424b8eea 0xcd436d84c1097a))) (q (q (w 0x41c063827e85b7 0x1bec3348094818f 0x26c451586f90d76 0x107a04ac5710afa) (w 0x17b42b08a1f133a 0x12a2083c58f0bd6 0x2241be4095812a 0xf601e80a100f6)) (q (w 0x235203dc1b712bd 0x6cc39540898786 0x15f43a840a18e86 0x6e40b942dd8af2) (w 0xcbc53785ea82e7 0x1694015830701ce 0x163c37d866910b2 0x22e045820a8057))))) (q (q (q (q (w 0x17c4575825d0415 0x1c92025c5690096 0x50a12ec61f0366 0x108206ec0dd11f6) (w 0x4542c786a70096 0x182c2ae868e8097 0xdcc02980b70c06 0x1bec31880550282)) (q (w 0x1be435d82ad0112 0x111c4a940b78a72 0xab407480b685c3 0x1bec31880550112) (w 0x14e437c86bb05c2 0x943f340558366 0x290c045819e804b 0xc9c004828502ba))) (q (q (w 0x2ac1be808706a6 0xc9a043c59104c2 0x1dc58c837d06a6 0x47408b800900da) (w 0x1de2c88261010e 0x21e24a816100f1 0x15b42bd81810069 0x128c2848164806b)) (q (w 0x15c0b488bf0a9e 0x26e45568a87054e 0x1be40fa88cb154e 0x1e1c37d86490cd2) (w 0x3e4123880d0de2 0x15ec29c86ef0efe 0xa9c13c822080af 0x14341e9408b8542)))) (q (q (q (w 0x206c11885c48157 0x3a617182ee816f 0x286c122802d0295 0x15e40fb415d8b1e) (w 0x5863b8873b0e56 0x42450282cf13b5 0x7b4080416587da 0x39c12f826d060e)) (q (w 0x163c28e83490852 0x200c307410187da 0x248c0ce81630fd2 0x6761b0898082d3) (w 0xaea0b0c1610edd 0x1d742c785a5134e 0x1bbc1f685b70e96 0x15c42ce86fb0cd2))) (q (q (w 0x1d720cfc76105ba 0x15c42ce874b0056 0x17042cc85fb05ba 0x2b2404a402b833e) (w 0x1be434386bb10fa 0x1d543a185390796 0xb0429c40958ece 0x5944f48095033f)) (q (w 0x3642c7814b065e 0x25601586970212 0x59404a82c90edd 0x36639280958056) (w 0xcbc19e80ef0851 0x36443c8063041a 0x18c41f6858f0796 0x40416786f90d0e)))))) (q (q (q (q (q (w 0xac29c86fb0cd2 0x1a5c3a587610eae 0x83206cc75b0056 0xfb42c783cb0266) (w 0x1c943ab85390df6 0x1a5c04a874b01b2 0x1c92015c75b0056 0x255421440959482)) (q (w 0x21e4106832f0366 0x1d5c37c86870796 0xa7c1f6858f012a 0x58206cc02b0a72) (w 0x22cc20f80e702d2 0xfb42c7869702ba 0x1d6a080c02b1482 0xb0a080c10101b2))) (q (q (w 0x4262b887290af2 0x4241cf80550e59 0x1a5c090841f02d2 0x29041f6858f01b2) (w 0xae3ad81010056 0x156398839f0211 0x634197831d10f9 0x1be4343858f0296)) (q (w 0x29401587250a72 0x1c9206cc7570056 0xb43b041018436 0xfb42c780d9083e) (w 0x42c264819c805b 0x1fa40b48229040e 0x1a5c0fc8a0b083e 0x170406c83ed0b1e)))) (q (q (q (w 0xae3ad802d0056 0x1f2c3aa88290e45 0xb343b0402d87da 0x39c016825f060e) (w 0x1bec334802b1442 0xb629c86f100ea 0x2f4204845f0e61 0x1bec318813f0166)) (q (w 0xfdc031831d0a72 0xcbc51080e7005a 0xb62c7802b0296 0x1bcc0e881a30011) (w 0x1d2c2d087290e3a 0x2884073835d00c2 0x1be434383a9076a 0xfdc3b0856d0b3a))) (q (q (w 0x29f41978779063a 0x27fc1be859305ba 0xb4114840308a6 0xfb42c7814b0f96) (w 0xac00387570056 0x64409f402d812a 0xc7429c86fb0c62 0xfb401683f700c6)) (q (w 0x52c1978a2101ce 0x1c3ab802b0b1e 0x36c4ff402b8056 0x11bc3cd402d87da) (w 0x287439840958056 0x25430f81af0ec2 0x14e437880750056 0x25412e879a812b))))) (q (q (q (q (w 0x40204ac02b08de 0xdf42058095005a 0x1d6c01584970922 0x1d8204ac02b090e) (w 0x12441be87571436 0x36604a802b092e 0x362080c0950ead 0x40404988b90d52)) (q (w 0xac24b849106fa 0x1cf2049c72501b2 0x5e206cc731035e 0x35c11487e9019a) (w 0xc944ff826f0802 0xb439381f91436 0x121c1f6858f0126 0xac24b849106fa))) (q (q (w 0x1543b0402d812a 0x39c514842502d2 0x10fc20480b306e6 0x14e437c86bb0956) (w 0x4c423783ed0b1e 0x4041928a1b005a 0xac24b849106fa 0x4a41ee817880ab)) (q (w 0xc942348169104a 0x6cc39f872d0e2a 0x126c2c781b9037a 0x24e24b849106fa) (w 0xb404980550149 0x1dba016c02b012a 0x2543b18a1b033e 0xb424b849106fa)))) (q (q (q (w 0xfa02ac02b090e 0xb43b180550562 0xac2438497012a 0x7ac28782428057) (w 0x74c3de85f3048a 0xb62c480010f62 0x12e430e81d504ed 0x42fb8059090e)) (q (w 0x2084191809a807f 0x1cd4031899880ab 0x2cc1be83250eae 0x9742488497063a) (w 0x1d7439083150fe2 0x1d6c3928001087e 0xfc3af40938ebe 0x1d82049c43f0126))) (q (q (w 0x10fc398844b005a 0x10fc519875f0eb6 0x10fc3af803f0126 0x8fc03982ce805b) (w 0x18f201fc5b707da 0x1584025407384e6 0x12e24d8317021e 0x40c25684731545)) (q (w 0x9a41e889bd02be 0x24440394093836a 0x1ce0f18575053a 0x40c13281f10b55) (w 0x21e404684a8812b 0x18b431886850d7e 0x43e2408d8796 0x21e435b84a88137))))))))) (q (q (q (q (q (q (q (q (w 0x271c4fd832f08de 0x23407783cb0b12 0x15438b408d80c6 0xc4c3846f0dba) (w 0x265418e8021004e 0x2cc0d581bd080a 0xf2c1f6808d0246 0xe03180010b12)) (q (w 0x16bc00b86c50e45 0x162404d872b09fa 0xb400180010e52 0x26c3af40038ebe) (w 0xe00187568043 0x1d6a013c29f1405 0x86450140038006 0x121c2fb81070fc2))) (q (q (w 0xe3af80030002 0xfb408a89f90569 0x16242f982d080ab 0x23400b8760811b) (w 0x1d2a046c0010eba 0x1d7c001808d00aa 0x245c07380c28007 0x7d42c0885f0492)) (q (w 0x43aa877104e6 0x1cc3fd87d680ab 0xdf2039c7510e72 0x3240b187fb0fa6) (w 0x1aa419c8073002e 0x248c1f680550a06 0x208a02ac15d0002 0x248c1f688b9131a)))) (q (q (q (w 0x57402a87610d52 0x1ce5018a3880ab 0x1c92003c0070eb5 0x1d7c001802d00aa) (w 0x1ee401f876080ab 0x24c0e58716807f 0x1b8407482bf1172 0x15dc0f189190d6a)) (q (w 0x297c36387090a06 0x54c148873d0eb6 0x5c3a582c50096 0x154000812b007e) (w 0xe3af802d0006 0xbca00cc0190c25 0x13c14d402d8366 0x12e1718ac4807f))) (q (q (w 0x247a027ca510385 0x154c0f081dd101a 0x17c42986c10c4e 0xbac05e8063036e) (w 0x25dc4b489de80ab 0xa3202fc47701e6 0x189c3ff877f152e 0x1ad2046c13f0c52)) (q (w 0xf2c25488b70e06 0x85c00a8a188127 0xd7c34486490c2a 0x5607f833303ea) (w 0x26e20e846f0125 0x1841e68333108d 0x11ec0ab868c80c3 0xbac2258850814b))))) (q (q (q (q (w 0xc3ac40c38aea 0xbac225894c8193 0xbfa077c761019b 0x84095876105d6) (w 0x1dc207fc74b0ebe 0x952066c001019a 0xf2c19980bd00c6 0x1b9412784d88203)) (q (w 0x11d45518ac5101a 0x142c28486b30d72 0x12c4049854b0b6a 0x112c06180f110c2) (w 0x404395857505d6 0xf2c066857f0666 0x24c0dc87248127 0x24e01080c90ebe))) (q (q (w 0x26a061c02101dd 0x15d4175844b0ac6 0x6ac06c87611056 0x3fc000812b0186) (w 0x843af80930192 0x863ad87570e62 0x1b2c3238011042d 0x25c32d8a870dae)) (q (w 0x131c04181e30492 0x1d842db81f50aee 0x9cc1aa812b0f72 0x324010874b0ebe) (w 0x2cac11380488023 0x1cf418b884f04b2 0x1d843dc858b00be 0x28e43b040218ebe)))) (q (q (q (w 0x443af80210d8a 0x92008c3390192 0x1cc2010c6290d6a 0x280a008c75b0022) (w 0x443b08b470262 0x2d343b240498ebe 0x19743c2862f0b4a 0x1d2c07c8a190caa)) (q (w 0x40648b21017a 0x12602482eb0ebe 0x128400087b303cd 0x1764504405f8b16) (w 0x1c5c39e85f700b2 0xccc046805501e6 0x1d5c3ae80630afe 0x17c17585750002))) (q (q (w 0x1243af80bd0192 0x239439240498022 0x1ecc22e8b470f8e 0x1563af84a10ec2) (w 0x1d7c041c0170255 0x4402480550e96 0x1d7c362829080ab 0x126008804900aa)) (q (w 0x7407280ad121d 0x12e40a48281010a 0x1f1c0268a510986 0xc000845d168e) (w 0x443af87610bf2 0x4639883390092 0x6143bf880d09ad 0x272c4b7874b0cfe)))))) (q (q (q (q (q (w 0x354382401d8666 0x18e4237801d0e4a 0xf2c3dc846b03a6 0x1d6c3ab875d0ec2) (w 0x1d7c3ac80110002 0x1814315401d8006 0x24e437e81ff0ad2 0x16dc0e980730b2a)) (q (w 0x188400181310f72 0x1d84235801d0ebe 0x1ee4382401d8022 0x11ac00e872501aa) (w 0x76008875f0ec2 0x2422024c3d706f9 0x278c088404d837e 0x1d2a02ac0d50806))) (q (q (w 0x80438b405f80be 0xb540f186910c86 0x44232802700be 0x2cc5a381310bf2) (w 0x1d7c00e87610f8e 0x1f1c06a8724804f 0x1d7c00e80270ec2 0x4ac3af401d8022)) (q (w 0x2fc07b8602804f 0x2a8c2e282890a02 0x9425180e90c9a 0x92a012c4710aea) (w 0x1a640128a9d088e 0x43437486b91286 0x18c430a87870efe 0x1a0433f86870d0a)))) (q (q (q (w 0x18c43c80950d12 0x15fc2ba83330796 0x32400e80270eae 0x9e2bf85c6804b) (w 0x272010c0750041 0x194431a860902b2 0x1b9405f80e90206 0x199c3ff8787045e)) (q (w 0x9c20686630cca 0x9cc07c89b903f6 0xc5c03b405f8aea 0x1ce3a5873d0e2e) (w 0x11c425284a300be 0x4ac0b580010006 0x840de81b30356 0x1d7c008801d0192))) (q (q (w 0x22d41c2804a80bf 0x1acc369820909b2 0xf9c2a883e90e02 0x2ab433186650a9a) (w 0x3e40fa802710ba 0x1cc2bf857504e6 0x4ac000800300be 0x840de81b30356)) (q (w 0x4400e80c9004a 0x47a010c75b0ebe 0x6d4030402584e6 0x12e0108724804f) (w 0xba418687f30d11 0x14400a8877012a 0x9cc2e580e7029a 0x1cf4582804d0e96))))) (q (q (q (q (w 0x4ac19983cb02d6 0x1ac0138716802b 0x5423b80250e96 0x4ac02580d50eae) (w 0x1d6c00e87590022 0x563af80030042 0x10fc48c86e11379 0x140c0f1871711f2)) (q (w 0x1c943a5806b00aa 0x74008875f0106 0x5600a80210eb6 0x1cf438b81b1079d) (w 0xccc2fb85310062 0x1d5c095845f00c6 0x5400880030eb2 0x201c39240218ebe))) (q (q (w 0x154420d846f097a 0x199c36986a1128a 0x1cf407e85a50cca 0x128419985f70a62) (w 0x96095857f08be 0x1d2c39286c50b75 0x843ac8757004a 0x4400a875f0006)) (q (w 0x1c5c0e780048007 0x297c36586490402 0xc00e812b03c6 0x163af8011002a) (w 0x5c3a580550e49 0x117c3af801d0256 0x140018011002a 0xa3c22888628007)))) (q (q (q (w 0x2bc59f87fa800b 0x103c09f80b30812 0x129447e835f063a 0x11fa008c06308de) (w 0xf044b74015832a 0x110426540178662 0xcc41e0835e803b 0xe2010c74d089e)) (q (w 0xac3ac4025885a 0xc60158768804f 0x11dc0d983570281 0x1dba025c0f30a8e) (w 0x5d4027404d8036 0x1460158002809f 0x262024c3dd0091 0x1740de826907a2))) (q (q (w 0x24033803c80ab 0x2b3a01ec049129e 0x5f458c404988e2 0x146028875880bf) (w 0x18641c81a906f9 0xb1a032c0650011 0x14400d87610af6 0x6c3b040038006)) (q (w 0x1ae00180a880a3 0x66a039c3191555 0x2a7a03ac53704ca 0x91c20981f3074a) (w 0x15f407e8477034e 0x11ec57a40778efe 0x104c185838708fa 0x1dfc1ad83590a02))))))) (q (q (q (q (q (q (w 0xe9c03a408381fa 0x2ba2042c509089a 0x23615082a503de 0x234184830b0ca5) (w 0x292046c3750c9e 0x232049c3e9088a 0x1a640418331010a 0x142c4d1408381fa)) (q (w 0x23436c821d04ce 0x20c1e283c10c36 0x20e3c380fd0126 0x2a1c4a080a30675) (w 0x3e433b860307d6 0x15c133808a810b 0x7d40aa81a70a32 0x19a437780f90afa))) (q (q (w 0xa2202bc5070df6 0x16c55188bf089a 0x23619b81ad1516 0x234159886d0115) (w 0xa9c28c854f04f2 0x26e40aa8a870542 0x3e42be856d03ea 0x1e1c37d86310cd2)) (q (w 0x141c377877f0de2 0x2361f38a628117 0x17040ad85bb032d 0x4c01b40938006) (w 0x299c1e4879d01da 0x6f430b80550402 0x21a437340138006 0x22740b9805b0f3a)))) (q (q (q (w 0x117c14b40378372 0x4b400440558006 0x59c18b87cd022e 0x1cf202dc0030272) (w 0x1d7411d805b005a 0x1092016c0030002 0x16e00487e90226 0x72c4e082230011)) (q (w 0x2204ac00301aa 0x4d2033c06700da 0xc0a140978006 0x26e001814e8133) (w 0x33a04ec00301ad 0xc07140a38006 0x2a6001810a814b 0x5b2056c00302cd))) (q (q (w 0xc0bd40bd8006 0x30e001817e817f 0x61a064c0030231 0xc0c440cd8006) (w 0x3560018192819f 0x68206bc0030331 0xc06240d98006 0x38e001821a818b)) (q (w 0x4b2072c0030389 0xc05340e98006 0x3be00181d6814f 0x7e2058c0030161) (w 0xc10140f18006 0x406001820481ff 0x8da081c0030465 0xc11d41078006))))) (q (q (q (q (w 0x42e001852a8213 0x95a086c0030349 0xc303410f8006 0x44e00182388223) (w 0xaa208ac00304d5 0xc13e41198006 0x37e00180de823f 0x3aa090c00304fd)) (q (w 0xc14340eb8006 0x4a600181c68247 0xa4a095c003026d 0xc141412d8006) (w 0x4d600182948267 0x4e209bc00302b5 0xc07041398006 0x50e001866081c3))) (q (q (w 0x36a03cc00300f1 0xc02240db8006 0x32e00180ca808b 0x1fa020c0030081) (w 0xc014407f8006 0x526001825a8053 0x65a063c003018d 0xc04f414b8006)) (q (w 0x1f6001807c813f 0x21a06ec00301b9 0x161407040038006 0x3861388098810f) (w 0x53e13382650ca1 0x1d7a018c0310ed9 0x1ed41054153804e 0xb5c0f4812a82ab)))) (q (q (q (w 0x3fc0588081044a 0x47c05380088103 0x28c0528008814f 0x146028875e814b) (w 0x11641a81830089 0x48c058c0d503d1 0x2a6420180ff8ad2 0x1e8c05d8252823f)) (q (w 0x6e407c80d1008e 0x259405b40478d66 0x15cc326868f03be 0x22840078084816f) (w 0x36c3e1408581f2 0x37411e809881a3 0x35c2b4809d031e 0x25e05880968133))) (q (q (w 0x3a415b8155014d 0x162c09c80ad0002 0x2c60a48724814f 0x106a06bc7fb01dd) (w 0x3761f386a108de 0x54206bc92301ad 0x2bf43fd40e981b6 0x274a057c0af0812)) (q (w 0x140c15e80b90032 0xb7c0ed809a8033 0x1b0c0a289d30137 0x5dc0a240b98a06) (w 0x1d62077c0b3020e 0x10c4385412380a2 0x16cc0ab847b1162 0x234399412b87d2)))))) (q (q (q (q (q (w 0x154c126408d80aa 0x15bc1698a4b03b2 0x9401041518a06 0x961728ae48043) (w 0x27a095c4450255 0x2cc21f81770076 0x246404d82be8077 0x2cc3c385030076)) (q (w 0x2403587148077 0x1bc0a6806900e2 0x1a60b58713013a 0x3c44f4808100b5) (w 0x25a02dc3ed01ae 0x1160a4814b008a 0x4b452886bd0701 0xe3a035c1cd0266))) (q (q (w 0x1434355406f896e 0x1cc4042889d1016 0x19a42cc889900a2 0x1e1c36186fb0c62) (w 0x1aec377877f0de2 0x38c2b7859f0df2 0xca405781268103 0x27407280970242)) (q (w 0x4ea04dc591015a 0x26bc416409f80ba 0x1860618060815f 0x154405b899b0c05) (w 0xe2418483310a9a 0x91c42d841311b2 0x69c07e847703de 0x1bc43c386c30ade)))) (q (q (q (w 0x19a4377877f0f2e 0x121205bc7eb0df6 0x30e3aa873b0372 0x35e3a589cb0eb9) (w 0x18628e851f00c1 0x19606880f500c9 0x42c285f703cd 0x175c187806e81a3)) (q (w 0x35404b8029003e 0x4a409b80c70126 0x41200fc0ad01b6 0x1c740348071001a) (w 0x1ca43a084fb0e72 0x2f403e8298801b 0x1a43fd8105093a 0x19c02f86208053))) (q (q (w 0x240c03c80cb0682 0x20941be849d0382 0x11202fc09d01f6 0x11605680db026e) (w 0x26fa018c0e30061 0x168c392809d0052 0x6403b873d001a 0x8d4377880d0d86)) (q (w 0x1b9423086f10f0e 0x15ec2b7859b0dee 0x6c3b085030eb6 0x1d7c3a5802b0eb2) (w 0x16d4085400d8e62 0x2d1415f826704ca 0x341e38447134a 0x1e1c00d87610a06))))) (q (q (q (q (w 0x166c37b86e50de2 0x1d642bd856f0eb6 0x2692006c75f0056 0x9341e380c115da) (w 0xafc14481e50c26 0x87c04782f50c02 0x19a4048844b004a 0x1b9437c86bb0df6)) (q (w 0x1bc43c382350dee 0x140c2bd856f0b36 0x1d843a5800d0053 0x1d7c01587590036) (w 0x8aa006c7570eb6 0x1a639880b1013a 0x24640ed81290e49 0x140c00680690896))) (q (q (w 0x166c378801b0ec2 0x1d642bd856f0eb6 0x2aaa006c75f0056 0x17ec3ae83190b62) (w 0x26416f80bf0d62 0x1cc408885a3087e 0xd5423086f10f0e 0x14544d282650d32)) (q (w 0x1b9428183cb0a5e 0x1bbc40688ff0dee 0x2dc39e856f0b36 0x1d6c00d87610af6) (w 0x343af802b0eb2 0x94047807480df 0x140c47f806f0896 0x1bc43c3801b0ec2)))) (q (q (q (w 0x1be435d86ef101a 0x15bc2cd86f70dca 0x1d7c01587590af6 0x1be3ad800d0796) (w 0x2d14047854b095d 0x1a42258025045a 0x2694132806f0e96 0x1b9411a800d0796)) (q (w 0x1bdc36187870d76 0x1d6c2cd86f10df2 0x1d84281857b0ade 0x1d7c01587590036) (w 0x1a60358724801b 0xa2c4a384fb169d 0x1674377880d09aa 0x2ac297406b8ade))) (q (q (w 0x9a40a7851b0cf6 0x382037c50304ca 0x94410a82a303b6 0x1bc0dd851b03de) (w 0xb7c176839d00d6 0x4cc16c80af14a2 0x192433484a101b6 0x1b9436186fb0c2a)) (q (w 0x1a439880250dee 0x167437887870eae 0x140c2b7857b001a 0xac3ac801b0ec2) (w 0x262034c7250ebe 0x1c9416c8b0b05be 0x412035c73108be 0x88403286230016)))))))) (q (q (q (q (q (q (w 0x36c132814f11f2 0x9444c580648017 0x1b8c28d871703de 0xbb400581bb0742) (w 0x185406d82d901b2 0x943bf879706aa 0x1bc404185030f0e 0x19a4377880d11fe)) (q (w 0x1b9437c86870df6 0x12842bd859d0dee 0x20c39e87250ade 0x1a41aa88ff00d6) (w 0x1bc4250801b0ec2 0x203437d86150cd2 0x1b9437c86870dde 0x15ec006859d0dee))) (q (q (w 0x1d7c2b7802b0eb2 0x1d2c00f87248017 0x6c3b0800d0016 0x2e3af802b0eb2) (w 0x3600580510061 0x1fa00fc0310015 0x10fc0308a7700e6 0x54408385a3063a)) (q (w 0x2743ae87170e7a 0xa40098057006a 0x1d6c2fd82cb0102 0x192431886690262) (w 0x1bc436186fb0c32 0x15bc2cd86f90d76 0x102c2ef800d0b82 0x4e005803101f2)))) (q (q (q (w 0xe8429b850d0cdd 0x17403d40298a06 0x214576802880af 0x18c433481ad0256) (w 0x1bbc3bf86c30df6 0x1e1c01286f70dca 0x15c281859b0de2 0x1d2a02ec56f01f2)) (q (w 0x184c58140138026 0x83c36186e50742 0x217434e869f0422 0x31413d83eb0712) (w 0x5043ce800f027a 0x2a7a032c0f90a06 0x1afc2a381f30112 0x18c43bf81a7106e))) (q (q (w 0x6040a380650c4e 0x15cc28181b308ee 0x2334375846080cb 0x249410989a480d3) (w 0x1ae430589190dca 0x4f401b80b50d6a 0x112c0a0879d001e 0x15cc28181b9028e)) (q (w 0x4e009875e801f 0x1d7416f843f007d 0x184c00c82d305ea 0x26941d08975078e) (w 0x204c0e0803d04c6 0xd404e873d0006 0x15bc00587310e2e 0x11843c382350d86))))) (q (q (q (q (w 0x2c01b87570a06 0x1bc437d86490c62 0x1be435d86ef101a 0x15bc2cd86f70dca) (w 0x4c006875b0af6 0x34a001c75f003e 0x2cc020832f00c2 0x6ac0dc80a1024a)) (q (w 0x29fc43c80230186 0x134120848501f2 0x13fc03181310eaa 0x6c20585df06aa) (w 0x1bec31886690062 0x1be434386ef0efe 0x4e00580030a72 0xccc281874d0725))) (q (q (w 0x18c00e83cb10f2 0x1aec37887870d86 0x1a1c00b86f70dca 0x6600585390df2) (w 0x5bc56980150a59 0x2cc33681450072 0x3e43cb8a7f12be 0x643a785030e9a)) (q (w 0x1dfc34380170026 0x19a431886c30f0e 0x1bc437786f90ade 0x177c03185390df6) (w 0x2c00180310816 0x444e440138ebe 0x8c3a687310eba 0xccc18e873d000a)))) (q (q (q (w 0x246c02588150092 0x4c03183cb10f2 0x1e1c36186fb0c62 0x1aec377877f0de2) (w 0x1a1c00b857b001a 0xc01885390df2 0xe3af875b0016 0x152002c051004d)) (q (w 0x1cc404e87dd01fe 0xc09887570596 0x26bc25d400d8016 0x123c0d583e10023) (w 0x1cf41b98717025e 0x17407780570eba 0x1d2c16580f90116 0xc25081310eae))) (q (q (w 0x15b4005859b0de2 0x340a9857b000a 0x19b40108106801b 0x1cc407c8b4d013a) (w 0x1284098874b0596 0x1e1c36186fb0c62 0x1a1c377877f0de2 0x15ec2b6859b0df2)) (q (w 0x2c006806302a6 0x4e00280030a06 0x2d340a8831d0075 0x4c43a582cb01f2) (w 0x7f437886c30cd2 0x166c37d86310026 0x18c2bd80050ada 0x160058153001a)))))) (q (q (q (q (w 0x3cc13a808d0e2d 0x13c07d873d14a2 0x14c596400d813a 0x7f401480bb016a) (w 0x3cc0958b0904ea 0x1b9436186fb0c62 0x1bc43c380250dee 0x140c2bd856d0b36)) (q (w 0xf8415c80108027 0x7b434587170392 0x123c056800b1486 0xfd2008c3170006) (w 0xca403683e1025e 0x2940048717015e 0x39c08e811700ae 0x1cc4009873d0022))) (q (q (w 0x19243188757001a 0x166c377877f0df6 0xac091856d0016 0x15ec00180050942) (w 0x23ac05f400982a6 0xabc04c848f0e22 0x40c0c5873d03da 0x4c4073810901e6)) (q (w 0x1bec3248355053e 0x2429c873108be 0xc00281530016 0x1d741978032801b) (w 0x2643578417017e 0x4fc0d5866d0232 0x1cc422f800d12be 0xd5427f80630a06)))) (q (w 0x1bc436186fb0c62 0x1be434386ef0efe 0x15ec00580090a72 0xc002840b0246) (w 0x1c1530ade 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,16643989532),(2,16644489337),(3,14430052448),(4,16643989576),(5,2031640),(7,84629419495939464174444566),(18,14020088509751603191837),(22,5050775608557687607600203860353049),(23,1121520015763505300),(30,65893873552836427145953425),(33,229260859318397),(34,1135033563424940185),(35,560804948887972793253476915840014191140889),(44,16711950555),(45,135254360268953),(47,1071967222904365201),(50,2535593383625391336151277373718553),(51,110510717673609),(52,3984933616917565087761),(67,16711950489),(74,828748653367804049),(77,7896111788240141525144),(78,1286293),(79,255041944258722993297797840913),(81,1220755),(82,1220742),(83,1135044008047206556),(84,1466515),(92,15385413301177452232807),(100,136901815623813),(101,8191075032089131901073),(102,136905708339353),(103,14094467225),(104,16711950536),(107,1035927975692410905),(109,1253525),(110,129665522351850251847516182),(111,16711950519),(113,6510264345),(116,101165338640520),(117,6789203541231036850268),(125,14698127508),(128,136901479923869),(129,91269531877406),(134,16980582583),(135,17181909175),(137,2072733),(138,137454121795767),(141,932355636938809479),(143,990902431289385108),(145,16644751484),(154,140754200477849),(156,16711622839),(161,16711622809),(167,27112456241),(169,2031702),(184,14020088505348523270165),(254,10330568511489306730504),(365,140752589496480),(399,4612122915424897835033),(560,202317388062737),(668,3080313),(721,88521356574736),(792,3547417),(804,3547433),(805,7708083209995277477868291091644438),(821,63775190853172831648473113),(854,9335174019656951717910),(872,53499321445004075986599974),(877,15101321420),(961,222653587800070),(962,3383607),(963,3416445),(996,17247993976),(1042,112713432014996),(1053,1126035162746568767),(1074,1333105625097617433),(1084,1477234008990990361),(1110,8301940165559205372040),(1148,1179697),(1187,1612353544697462839),(1199,36574359997379078627966984),(1216,9298167939327006572692),(1223,196819964190775),(1239,15101305038),(1244,463918595073040409),(1308,16980582584),(1311,9445746397716005118153),(1320,123709689569481),(1366,15237433991081509568537),(1415,14966947999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742959 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x219410b8783029d 0x3b407b810303da 0x7f4324829f01ce 0x9403186fb0c62) (w 0x1bc43c3856f0a06 0xc00580090a72 0x140a9840b0246 0x257c0b8813e800b)) (q (w 0x18c40318503000a 0x14e437887870df6 0x48c2bd800b0012 0xc0a9856f0816) (w 0x16c27e40038ebe 0x43ac8725019a 0x342002c0030b0a 0x1d64071875b000e))) (q (q (w 0xaaa002c0050006 0x260407384331076 0x1c5c1b3809501d2 0x263c23080cf0a2a) (w 0x9c42b185690152 0x3ac33186cf0dc2 0x15cc281843f0172 0x28e427e87c9023e)) (q (w 0x36c0a180cd026a 0x1d6c2bf85850b32 0x43ae81f5000a 0x1b4401e40078006) (w 0x2c3c02f80cb0a2a 0x1a439e87170b46 0x20943b0850300ca 0x1cc404e811301f6)))) (q (q (q (w 0x7d4002857f098e 0xc3ab80010eba 0x15fc55680468013 0x1e14325400b83ea) (w 0x3c31486270f0e 0x1ab43b085030896 0x26e4004800b08de 0x1c39280d701f2)) (q (w 0x1d742bf874b03ea 0x14001875b0002 0x33402284fc800f 0xc08685850002) (w 0x1cf433581148013 0x29c22583170bba 0x1d5c04d810f0e62 0x43ae857f0992))) (q (q (w 0x4e4002840b0eb6 0x1c94001810d0ec2 0x402005c0070012 0x1cc406486810086) (w 0xccc18f802d10f2 0x1d8400487250016 0x1d6c0038139021a 0xc000875d000a)) (q (w 0x23e404f8716800f 0xc000875d000a 0x100406e86d48013 0xcbc4d789470972) (w 0x1d742bf88ad0236 0x3e402c8a510002 0x2403380a5000a 0x17dc16d81ab0166))))) (q (q (w 0x28c06f874b0e4a 0xc04380d1005e 0x1b6c51f4001800e 0x419283ff06fa) (w 0x17dc02c80d1005e 0x18007010e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h32 h42 h44 h52 h56 h63 h64 h96 h108 h114 h122 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u106 := (R (R (R Z4068 u32 32) u42 42) u96 96)
  have u50 := (R (R (R Z4071 u32 32) u96 96) u114 114)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s2742959 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z980,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3319⟩,⟨(R Z295 u69 69),(R u121 Z1271 121),Z2409,Z3653⟩,⟨Z533,(R Z1549 u96 96),Z2753,Z3873⟩,⟨Z709,(R u37 Z1906 37),(R u57 Z3014 57),Z709⟩⟩,⟨⟨(R u65 Z65 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2218 u108 108),Z3424⟩,⟨Z404,(R Z1362 u28 28),Z2435,Z3722⟩,⟨Z557,(R u50 Z1728 50),Z2851,Z3923⟩,⟨Z772,(R u37 Z1961 37),(R (R (R Z3076 u28 28) u44 44) u52 52),Z772⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1111 85),Z2332,Z3508⟩,⟨Z476,Z1423,(R Z2486 u108 108),Z3775⟩,⟨(R (R Z590 u28 28) u44 44),Z1798,(R u57 Z2918 57),Z3974⟩,⟨Z805,(R u56 Z2017 56),Z3158,Z805⟩⟩,⟨⟨(R u20 Z160 20),(R u85 Z1171 85),Z2369,Z3572⟩,⟨(R u106 Z504 106),Z1506,Z2627,Z3827⟩,⟨Z648,(R (R Z1844 u44 44) u52 52),(R u121 Z2940 121),(R (R Z4077 u32 32) u96 96)⟩,⟨(R u20 Z897 20),Z2055,(R u127 Z3245 127),(R u20 Z897 20)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z984 u81 81) u84 84),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3325⟩,⟨Z333,(R Z1309 u28 28),Z2415,Z3660⟩,⟨Z542,Z1565,(R u56 Z2767 56),Z3877⟩,⟨Z718,(R u37 Z1913 37),(R u121 Z3028 121),Z718⟩⟩,⟨⟨(R u65 Z69 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2222,Z3433⟩,⟨(R u65 Z434 65),(R Z1366 u28 28),(R (R Z2456 u44 44) u64 64),Z3739⟩,⟨Z561,(R u106 Z1753 106),(R u56 Z2863 56),Z3933⟩,⟨Z776,(R u101 Z1985 101),(R (R Z3099 u108 108) u122 122),Z776⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1131 21),Z2344,Z3515⟩,⟨(R u106 Z489 106),(R (R Z1441 u84 84) u96 96),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3782⟩,⟨Z603,Z1808,(R u57 Z2922 57),Z4043⟩,⟨Z812,Z2026,(R Z3181 u64 64),Z812⟩⟩,⟨⟨Z176,(R u56 (R u20 Z1201 20) 56),(R u106 Z2373 106),Z3579⟩,⟨Z513,Z1518,Z2636,Z3831⟩,⟨(R Z670 u69 69),(R Z1865 u108 108),(R u121 Z2944 121),Z4124⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R u57 Z2076 57),(R u127 Z3259 127),(R (R (R Z932 u81 81) u84 84) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u20 Z995 20),(R Z2191 u44 44),Z3337⟩,⟨Z346,(R Z1314 u28 28),(R u127 Z2420 127),Z3666⟩,⟨Z546,(R u127 Z1595 127),(R (R (R Z2800 u114 114) u117 117) u120 120),Z3895⟩,⟨Z724,(R u101 Z1936 101),(R u127 (R u121 Z3038 121) 127),Z724⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1085 21),Z2299,Z3439⟩,⟨Z455,Z1373,(R (R Z2461 u44 44) u64 64),Z3756⟩,⟨Z565,Z1770,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R Z3946 u32 32) u96 96)⟩,⟨Z782,(R u101 Z1995 101),Z3105,Z782⟩⟩,⟨⟨Z141,(R u21 Z1144 21),(R Z2354 u42 42),Z3524⟩,⟨Z496,(R u21 Z1456 21),(R (R u50 Z2565 50) u52 52),Z3787⟩,⟨(R Z615 u108 108),(R Z1814 u97 97),(R u57 Z2926 57),Z4058⟩,⟨Z821,(R u56 Z2031 56),(R Z3205 u122 122),Z821⟩⟩,⟨⟨Z185,Z1235,Z2383,Z3613⟩,⟨Z518,Z1532,Z2643,Z3859⟩,⟨Z684,(R Z1870 u108 108),(R u57 Z2950 57),Z4152⟩,⟨(R u20 Z943 20),(R u121 (R u106 Z2100 106) 121),(R u127 Z3263 127),(R u20 Z943 20)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R u20 Z1014 20) u28 28) u52 52),(R Z2195 u44 44),Z3399⟩,⟨Z379,(R Z1338 u122 122),Z2426,Z3694⟩,⟨Z551,(R u127 Z1599 127),(R u56 Z2813 56),Z3906⟩,⟨Z754,(R u101 Z1940 101),Z3052,Z754⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1106 85),(R u101 Z2316 101),Z3500⟩,⟨Z465,Z1390,(R Z2482 u108 108),Z3761⟩,⟨Z576,Z1785,(R u57 Z2914 57),Z3954⟩,⟨Z790,(R u101 Z2000 101),(R u121 Z3137 121),Z790⟩⟩,⟨⟨Z156,(R u85 Z1166 85),(R u106 Z2362 106),Z3566⟩,⟨(R u106 Z500 106),(R u85 Z1487 85),(R Z2616 u52 52),Z3820⟩,⟨(R Z642 u5 5),(R (R Z1839 u44 44) u52 52),(R u121 Z2936 121),(R (R Z4069 u32 32) u96 96)⟩,⟨(R Z829 u96 96),Z2046,(R Z3210 u122 122),(R Z829 u96 96)⟩⟩,⟨⟨Z287,(R u57 Z1248 57),Z2391,Z3641⟩,⟨Z522,Z1544,Z2681,Z3863⟩,⟨Z694,(R u101 Z1891 101),(R u57 Z3001 57),Z694⟩,⟨Z954,(R u106 Z2148 106),Z3302,Z954⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z981,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3321⟩,⟨(R Z296 u69 69),(R u121 Z1274 121),(R u127 Z2411 127),Z3654⟩,⟨Z538,(R Z1550 u96 96),(R u56 (R u50 Z2764 50) 56),Z3874⟩,⟨Z713,(R u37 Z1907 37),(R u57 Z3015 57),Z713⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1060 85),(R Z2219 u108 108),Z3427⟩,⟨Z405,(R Z1363 u28 28),Z2439,Z3724⟩,⟨Z558,(R (R Z1734 u33 33) u42 42),(R u127 Z2852 127),Z3924⟩,⟨Z773,(R u37 Z1969 37),(R (R (R (R Z3077 u28 28) u44 44) u52 52) u64 64),Z773⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1112 85),Z2333,Z3509⟩,⟨(R Z481 u42 42),Z1424,(R Z2487 u108 108),Z3776⟩,⟨(R (R Z591 u28 28) u44 44),Z1799,(R u57 Z2919 57),Z3979⟩,⟨Z807,(R u56 Z2019 56),Z3178,Z807⟩⟩,⟨⟨(R u20 Z161 20),Z1182,Z2370,Z3574⟩,⟨(R u106 Z505 106),Z1507,Z2630,Z3828⟩,⟨Z651,Z1847,(R u121 Z2941 121),Z4105⟩,⟨(R u50 (R u20 Z898 20) 50),(R Z2058 u120 120),(R u127 Z3246 127),(R u50 (R u20 Z898 20) 50)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z985 u81 81) u84 84),Z2170,Z3327⟩,⟨Z334,(R Z1310 u28 28),(R u127 Z2416 127),Z3661⟩,⟨Z543,Z1570,(R u56 Z2768 56),Z3878⟩,⟨Z720,(R u101 Z1932 101),(R u121 Z3029 121),Z720⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1078 21),Z2276,Z3434⟩,⟨(R u65 Z437 65),Z1367,(R (R Z2458 u44 44) u64 64),Z3742⟩,⟨Z562,(R u106 Z1756 106),(R u56 Z2869 56),Z3938⟩,⟨Z777,(R u101 Z1986 101),(R Z3100 u122 122),Z777⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1133 21),Z2345,Z3517⟩,⟨Z491,(R (R Z1445 u84 84) u96 96),(R u50 Z2560 50),Z3783⟩,⟨Z605,Z1810,(R u57 Z2923 57),(R (R Z4050 u32 32) u96 96)⟩,⟨Z814,(R u56 Z2028 56),(R Z3182 u64 64),Z814⟩⟩,⟨⟨Z178,(R (R (R Z1230 u84 84) u96 96) u120 120),(R u106 Z2374 106),Z3598⟩,⟨Z515,Z1519,Z2639,Z3832⟩,⟨Z671,(R Z1866 u108 108),(R (R u121 Z2945 121) u122 122),Z4130⟩,⟨(R (R (R Z933 u81 81) u84 84) u114 114),(R u57 Z2080 57),(R u127 Z3260 127),(R (R (R Z933 u81 81) u84 84) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u20 Z1001 20),(R Z2192 u44 44),Z3338⟩,⟨(R Z349 u69 69),Z1326,Z2421,Z3668⟩,⟨Z547,Z1596,(R (R (R Z2802 u114 114) u117 117) u120 120),Z3896⟩,⟨Z731,(R u101 Z1937 101),(R u121 Z3039 121),Z731⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1103 85),(R u101 Z2304 101),Z3446⟩,⟨Z459,Z1375,Z2463,Z3758⟩,⟨Z566,Z1773,(R u56 (R Z2882 u52 52) 56),Z3949⟩,⟨Z784,(R u101 Z1996 101),(R u57 Z3111 57),Z784⟩⟩,⟨⟨(R u20 Z149 20),(R u85 Z1156 85),(R u106 Z2356 106),Z3525⟩,⟨Z497,(R u21 Z1467 21),(R (R u50 Z2567 50) u52 52),Z3789⟩,⟨(R Z616 u108 108),(R Z1817 u97 97),(R u57 Z2927 57),Z4062⟩,⟨(R Z824 u96 96),Z2033,(R Z3206 u122 122),(R Z824 u96 96)⟩⟩,⟨⟨(R Z188 u84 84),(R u57 Z1239 57),Z2386,Z3620⟩,⟨Z519,Z1533,Z2644,Z3860⟩,⟨Z686,(R u37 Z1875 37),(R u57 (R u50 Z2951 50) 57),Z4165⟩,⟨(R u20 Z944 20),(R u121 Z2102 121),(R u127 Z3291 127),(R u20 Z944 20)⟩⟩⟩,⟨⟨⟨Z61,(R (R (R u20 Z1015 20) u28 28) u52 52),Z2196,Z3408⟩,⟨Z401,(R Z1339 u122 122),(R u127 Z2427 127),Z3716⟩,⟨Z554,(R Z1600 u96 96),(R (R Z2832 u53 53) u63 63),Z3908⟩,⟨Z756,(R u101 Z1941 101),(R (R (R Z3073 u44 44) u52 52) u64 64),Z756⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1107 85),(R u101 Z2320 101),Z3501⟩,⟨Z470,Z1391,(R Z2483 u108 108),Z3762⟩,⟨(R Z586 u28 28),(R Z1788 u33 33),(R u57 Z2915 57),Z3959⟩,⟨Z792,Z2009,(R u121 Z3138 121),Z792⟩⟩,⟨⟨(R u20 Z157 20),(R u85 Z1167 85),(R u106 Z2366 106),Z3568⟩,⟨(R u106 Z501 106),(R u85 Z1488 85),(R Z2618 u52 52),Z3823⟩,⟨(R Z644 u5 5),(R Z1840 u44 44),(R u121 Z2937 121),(R (R Z4070 u32 32) u96 96)⟩,⟨Z883,Z2048,(R u127 Z3239 127),Z883⟩⟩,⟨⟨Z288,(R u57 Z1251 57),Z2395,Z3645⟩,⟨Z528,Z1545,(R (R (R Z2695 u84 84) u114 114) u120 120),Z3864⟩,⟨Z697,(R u101 Z1895 101),(R u57 Z3002 57),Z697⟩,⟨Z956,(R u106 Z2150 106),(R (R Z3316 u96 96) u120 120),Z956⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z982,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3322⟩,⟨(R Z298 u69 69),(R u121 Z1277 121),Z2413,Z3656⟩,⟨Z539,(R Z1552 u96 96),(R u56 (R u50 Z2765 50) 56),Z3875⟩,⟨Z715,(R u37 Z1908 37),(R u127 (R u121 Z3026 121) 127),Z715⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1062 85),(R Z2220 u108 108),Z3430⟩,⟨(R u1 Z408 1),(R Z1364 u28 28),Z2444,Z3733⟩,⟨Z559,(R u106 Z1749 106),(R (R Z2855 u117 117) u120 120),(R (R Z3925 u32 32) u96 96)⟩,⟨Z774,(R u37 Z1970 37),(R (R (R (R Z3078 u28 28) u44 44) u52 52) u64 64),Z774⟩⟩,⟨⟨(R u65 Z126 65),Z1128,Z2339,Z3510⟩,⟨(R Z484 u42 42),Z1430,Z2488,Z3778⟩,⟨Z594,Z1800,(R u57 Z2920 57),(R (R Z4035 u32 32) u96 96)⟩,⟨Z808,(R u56 Z2023 56),(R Z3179 u64 64),Z808⟩⟩,⟨⟨Z172,(R u56 (R u20 Z1189 20) 56),Z2371,Z3577⟩,⟨Z506,Z1510,Z2632,Z3829⟩,⟨(R Z668 u69 69),Z1848,(R u121 Z2942 121),Z4107⟩,⟨(R u50 (R u20 Z899 20) 50),(R Z2061 u120 120),(R u127 Z3247 127),(R u50 (R u20 Z899 20) 50)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u20 Z990 20),Z2181,Z3328⟩,⟨Z335,(R Z1311 u28 28),Z2417,Z3663⟩,⟨Z544,(R (R Z1577 u32 32) u63 63),(R u50 Z2770 50),Z3879⟩,⟨Z722,(R u101 Z1933 101),(R u127 (R u121 Z3036 121) 127),Z722⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1081 21),(R u37 Z2278 37),Z3436⟩,⟨(R u65 Z441 65),Z1368,(R Z2459 u64 64),Z3746⟩,⟨Z563,(R (R Z1761 u97 97) u114 114),(R u56 Z2875 56),Z3940⟩,⟨Z778,(R u101 Z1987 101),(R (R Z3101 u108 108) u122 122),Z778⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1140 21),Z2349,Z3521⟩,⟨(R u106 Z492 106),(R (R Z1446 u84 84) u96 96),(R (R u50 Z2562 50) u52 52),Z3784⟩,⟨(R Z613 u108 108),Z1811,(R u57 Z2924 57),Z4055⟩,⟨Z816,Z2029,Z3183,Z816⟩⟩,⟨⟨Z180,(R (R (R Z1233 u84 84) u96 96) u120 120),Z2379,Z3604⟩,⟨Z516,Z1520,Z2641,Z3854⟩,⟨Z674,(R Z1868 u108 108),(R u57 Z2947 57),Z4138⟩,⟨Z936,(R u121 (R u106 Z2093 106) 121),(R u127 Z3261 127),Z936⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R u20 Z1011 20) u28 28) u52 52),(R Z2193 u44 44),Z3339⟩,⟨(R Z352 u69 69),(R Z1336 u122 122),(R u127 Z2424 127),Z3670⟩,⟨Z548,(R u127 Z1597 127),Z2806,Z3897⟩,⟨Z734,(R u101 Z1938 101),(R u121 Z3040 121),Z734⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1104 85),(R u101 Z2310 101),Z3447⟩,⟨Z460,Z1388,Z2476,Z3759⟩,⟨Z567,Z1774,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3951⟩,⟨Z786,(R u101 Z1997 101),(R u57 Z3112 57),Z786⟩⟩,⟨⟨(R u20 Z151 20),(R u85 Z1157 85),Z2359,Z3563⟩,⟨(R u106 Z498 106),(R u85 Z1475 85),Z2594,Z3791⟩,⟨(R Z617 u108 108),Z1818,(R u57 Z2928 57),Z4063⟩,⟨(R Z826 u96 96),Z2042,(R Z3207 u122 122),(R Z826 u96 96)⟩⟩,⟨⟨(R Z191 u84 84),(R u57 Z1242 57),Z2387,Z3632⟩,⟨Z520,Z1536,Z2645,Z3861⟩,⟨Z687,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2953 57),Z687⟩,⟨(R u20 Z945 20),(R u121 Z2106 121),(R u127 Z3293 127),(R u20 Z945 20)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1044 21),Z2214,Z3412⟩,⟨Z402,(R Z1340 u122 122),(R u127 Z2428 127),Z3718⟩,⟨Z555,Z1712,(R u127 Z2849 127),Z3911⟩,⟨Z762,Z1958,(R (R (R Z3074 u28 28) u52 52) u64 64),Z762⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1108 85),Z2325,Z3505⟩,⟨Z471,Z1392,(R Z2484 u108 108),Z3763⟩,⟨(R (R Z588 u28 28) u44 44),Z1796,(R u57 Z2916 57),(R (R Z3966 u32 32) u96 96)⟩,⟨Z795,Z2011,(R u127 (R u121 Z3143 121) 127),Z795⟩⟩,⟨⟨(R u20 Z158 20),(R u85 Z1168 85),(R u106 Z2367 106),Z3569⟩,⟨Z502,Z1496,(R Z2619 u52 52),Z3824⟩,⟨Z645,(R (R Z1842 u44 44) u52 52),(R u121 Z2938 121),(R (R Z4072 u32 32) u96 96)⟩,⟨(R u20 Z894 20),Z2050,(R u127 Z3241 127),(R u20 Z894 20)⟩⟩,⟨⟨Z290,(R u121 Z1265 121),Z2400,Z3651⟩,⟨Z531,Z1546,(R (R (R Z2696 u84 84) u114 114) u120 120),Z3866⟩,⟨Z706,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3003 57),Z706⟩,⟨(R Z962 u17 17),(R u106 Z2152 106),Z3317,(R Z962 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z983 u81 81) u84 84),(R (R u106 Z2168 106) u122 122),Z3323⟩,⟨Z331,Z1288,(R u127 Z2414 127),Z3658⟩,⟨Z541,Z1553,(R u56 (R u50 Z2766 50) 56),Z3876⟩,⟨Z717,(R u37 Z1910 37),(R u121 Z3027 121),Z717⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1066 85),(R Z2221 u108 108),Z3432⟩,⟨Z429,(R Z1365 u28 28),Z2450,Z3735⟩,⟨Z560,Z1751,(R u56 Z2862 56),Z3928⟩,⟨Z775,(R u37 Z1972 37),Z3096,Z775⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1130 21),Z2343,Z3512⟩,⟨Z488,Z1436,(R u57 (R u50 Z2490 50) 57),Z3780⟩,⟨Z599,Z1801,(R u57 Z2921 57),Z4038⟩,⟨Z810,(R u56 Z2025 56),(R Z3180 u64 64),Z810⟩⟩,⟨⟨Z174,(R u56 (R u20 Z1195 20) 56),(R u106 Z2372 106),Z3578⟩,⟨Z512,Z1517,Z2633,Z3830⟩,⟨(R Z669 u69 69),Z1860,(R u121 Z2943 121),Z4112⟩,⟨(R u50 Z903 50),Z2064,(R u127 Z3258 127),(R u50 Z903 50)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u20 Z992 20),Z2188,Z3331⟩,⟨Z344,(R Z1312 u28 28),(R u127 Z2418 127),Z3665⟩,⟨Z545,(R u127 Z1592 127),Z2799,Z3881⟩,⟨Z723,(R u101 Z1934 101),(R u127 (R u121 Z3037 121) 127),Z723⟩⟩,⟨⟨Z88,(R u21 Z1083 21),(R u37 Z2296 37),Z3437⟩,⟨(R u65 Z443 65),Z1372,(R (R Z2460 u44 44) u64 64),Z3752⟩,⟨Z564,Z1765,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3945⟩,⟨Z781,(R u101 Z1988 101),(R (R Z3102 u108 108) u122 122),Z781⟩⟩,⟨⟨Z139,(R u21 Z1142 21),(R Z2351 u42 42),Z3522⟩,⟨(R u106 Z495 106),(R u21 Z1449 21),(R (R u50 Z2563 50) u52 52),Z3786⟩,⟨(R Z614 u108 108),(R Z1813 u97 97),(R u57 Z2925 57),Z4056⟩,⟨Z818,(R u56 Z2030 56),(R Z3184 u64 64),Z818⟩⟩,⟨⟨Z182,(R (R (R Z1234 u84 84) u96 96) u120 120),Z2382,Z3610⟩,⟨Z517,(R Z1521 u32 32),Z2642,Z3858⟩,⟨Z683,(R Z1869 u108 108),(R u57 (R u50 Z2948 50) 57),Z4139⟩,⟨(R u20 Z941 20),(R u121 (R u106 Z2096 106) 121),(R u127 Z3262 127),(R u20 Z941 20)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R u20 Z1013 20) u28 28) u52 52),(R Z2194 u44 44),Z3341⟩,⟨Z353,(R Z1337 u122 122),(R u127 Z2425 127),Z3689⟩,⟨Z550,(R u127 Z1598 127),(R u56 Z2812 56),(R (R Z3903 u32 32) u96 96)⟩,⟨Z753,(R u101 Z1939 101),(R u121 Z3041 121),Z753⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1105 85),(R u101 Z2311 101),Z3456⟩,⟨Z462,Z1389,Z2477,Z3760⟩,⟨Z570,Z1782,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3952⟩,⟨Z788,(R u101 Z1998 101),(R u127 (R u121 Z3132 121) 127),Z788⟩⟩,⟨⟨(R u20 Z155 20),(R u85 Z1159 85),(R u106 Z2361 106),Z3564⟩,⟨Z499,(R u85 Z1481 85),(R Z2615 u52 52),Z3792⟩,⟨Z622,Z1825,(R u121 Z2935 121),(R (R Z4067 u32 32) u96 96)⟩,⟨(R Z827 u96 96),Z2044,(R Z3209 u122 122),(R Z827 u96 96)⟩⟩,⟨⟨Z284,(R u57 Z1245 57),Z2389,Z3635⟩,⟨Z521,Z1543,Z2646,Z3862⟩,⟨Z690,(R u101 Z1889 101),(R u57 (R u50 Z2955 50) 57),Z690⟩,⟨(R u20 Z946 20),(R u121 Z2109 121),(R u127 Z3296 127),(R u20 Z946 20)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1050 21),(R Z2217 u108 108),Z3417⟩,⟨Z403,Z1341,Z2430,Z3721⟩,⟨Z556,(R u50 Z1724 50),(R u127 Z2850 127),Z3916⟩,⟨Z771,(R u37 Z1959 37),(R (R (R Z3075 u28 28) u44 44) u64 64),Z771⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1109 85),Z2329,Z3506⟩,⟨Z473,Z1393,Z2485,Z3764⟩,⟨(R (R Z589 u28 28) u44 44),Z1797,(R u57 Z2917 57),Z3969⟩,⟨Z804,Z2016,(R u127 (R u121 Z3144 121) 127),Z804⟩⟩,⟨⟨Z159,(R u85 Z1170 85),(R u106 Z2368 106),Z3570⟩,⟨(R u106 Z503 106),Z1500,Z2626,Z3825⟩,⟨Z647,(R (R Z1843 u44 44) u52 52),(R u121 Z2939 121),(R (R Z4076 u32 32) u96 96)⟩,⟨(R u50 (R u20 Z896 20) 50),Z2052,(R u127 Z3242 127),(R u50 (R u20 Z896 20) 50)⟩⟩,⟨⟨Z293,(R u121 Z1268 121),(R Z2406 u63 63),Z3652⟩,⟨Z532,(R Z1547 u96 96),(R (R (R Z2699 u84 84) u114 114) u120 120),Z3868⟩,⟨Z707,Z1905,(R u57 Z3013 57),Z707⟩,⟨Z979,(R u106 Z2161 106),Z3318,Z979⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
