import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2080911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087408144) (lf 57349) (lf 57349)) (lf 864779649611399312) (lf 7121298999747529801888) (lf 9445746396616225063072)) (node (node (lf 84122371432581) (lf 117659019165736) (lf 84122371432581) (lf 84122371432581)) (lf 1433773) (lf 972888033719779464) (lf 139104127590605)) (node (node (lf 29139004465157) (lf 15301640276) (lf 29139004465157) (lf 29139004465157)) (lf 7084346957107568115856) (lf 123709085556937) (lf 7852564533)) (node (lf 10404369013426366930962) (lf 35738221977629) (lf 14698569883) (lf 3350935))) (node (node (node (lf 2483101701) (lf 10201096216) (lf 2483101701) (lf 2483101701)) (lf 125905692598437) (lf 46734412161093) (lf 1099008066820014244)) (node (node (lf 112710479126669) (lf 126455917625396) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 1925339) (lf 16040714415)) (node (node (lf 1237015) (lf 15772418144) (lf 1237015) (lf 1237015)) (lf 522450545680990244) (lf 5704933395) (lf 2056411)) (node (lf 103914386186381) (lf 139100906021021) (lf 105181121517887267174711324) (lf 3162411))) (node (node (node (lf 1543577607) (lf 10469531676) (lf 1543577607) (lf 1543577607)) (lf 88859811084653856798556166) (lf 56630687883271) (lf 843817)) (node (node (lf 2951695242168969035784) (lf 138551351017536) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11879702671) (lf 14832738445) (lf 1007733)) (node (node (lf 118207768879239) (lf 138554572243056) (lf 118207768879239) (lf 118207768879239)) (lf 4161159206) (lf 51682885648406) (lf 9445872513899808129212)) (node (lf 279240770828025870) (lf 4362592315) (lf 53332690001999) (lf 3342661))) (node (node (node (lf 1122313) (lf 1597475) (lf 1122313) (lf 1122313)) (lf 101716168335525) (lf 4899528773) (lf 1925347)) (node (node (lf 14161207443) (lf 1925315) (lf 14161207443) (lf 14161207443)) (lf 62126769446953) (lf 8781650092566125265038) (lf 2056419)) (node (lf 101715631349911) (lf 8254890043) (lf 123709622509769) (lf 17249050817)) (node (lf 53328528777233) (lf 35738289045536) (lf 53332622934048) (lf 3228009)))) (node (node (node (node (lf 548871) (lf 123154966773776) (lf 548871) (lf 548871)) (lf 319523) (lf 9445602264933327044768) (lf 1876069)) (node (node (lf 110511187370117) (lf 11275165736) (lf 110511187370117) (lf 110511187370117)) (lf 1925295) (lf 745549) (lf 8855504637150434525356)) (node (node (lf 83417800140907063963435012) (lf 16107044948) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 434227) (lf 123709085556881) (lf 16443547829)) (node (lf 102265051635858) (lf 68723839311901) (lf 53332555817045) (lf 3211535))) (node (node (node (lf 4630814725) (lf 117657945423896) (lf 4630814725) (lf 4630814725)) (lf 99517413499013) (lf 55531042021381) (lf 131407143297191)) (node (node (lf 112711552966797) (lf 138550545711156) (lf 112711552966797) (lf 112711552966797)) (lf 12684992653) (lf 6241787981) (lf 7584194609)) (node (node (lf 1677910023) (lf 15301697636) (lf 1677910023) (lf 1677910023)) (lf 522450545680875540) (lf 14430134419) (lf 68727731888189)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 139103322218701) (lf 3309867))) (node (node (node (lf 4764917767) (lf 117658213859356) (lf 4764917767) (lf 4764917767)) (lf 127005338427527) (lf 113812943986823) (lf 827433)) (node (node (lf 7674638247921714299016) (lf 1597524) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452263) (lf 5436465223) (lf 1007667)) (node (lf 117657878806662) (lf 34088216215574) (lf 122610110881991) (lf 17248805055)) (node (lf 4362346525) (lf 4362592303) (lf 123710025195735) (lf 3162443))) (node (node (node (lf 13745036271621) (lf 15033172003) (lf 13745036271621) (lf 13745036271621)) (lf 97318121808009) (lf 360328107062231048) (lf 68727060930637)) (node (node (lf 1220629) (lf 16913031292) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 53331750395977) (lf 1859763)) (node (lf 88520954912905) (lf 12819325107) (lf 123159866687688) (lf 141304224686305)) (node (lf 53330676293657) (lf 106115691421857) (lf 123710025212113) (lf 3342701)))) (node (node (node (node (lf 1204357) (lf 15771762704) (lf 1204357) (lf 1204357)) (lf 29140078370853) (lf 581699) (lf 4280131069392286416932)) (node (node (lf 110512261177481) (lf 105565196386356) (lf 110512261177481) (lf 110512261177481)) (lf 3288703013) (lf 1695949) (lf 132507192058063)) (node (node (lf 99516339626131) (lf 126458199326806) (lf 99516339626131) (lf 99516339626131)) (lf 417811) (lf 132506252353681) (lf 16577781975)) (node (lf 119859250946194) (lf 95507501207548606221221916) (lf 53332555767885) (lf 3293467))) (node (node (node (lf 10000375941) (lf 10201423896) (lf 10000375941) (lf 10000375941)) (lf 1026915284316102788) (lf 125907571875973) (lf 1108012517094375590)) (node (node (lf 1171471) (lf 12885590080) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 14027432133) (lf 141303419347153)) (node (node (lf 47830433718279) (lf 15435915366) (lf 47830433718279) (lf 47830433718279)) (lf 103915996881045) (lf 522468140014780484) (lf 563017030879117372)) (node (lf 2214813719) (lf 139100905971885) (lf 1135030266232520908) (lf 3178813))) (node (node (node (lf 13355786375) (lf 10469859356) (lf 13355786375) (lf 13355786375)) (lf 26940786663461) (lf 127008023109831) (lf 598057)) (node (node (lf 1543675923) (lf 15033983072) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 14966989007) (lf 2056437)) (node (lf 17593863946260) (lf 106115288604825) (lf 135804250415255) (lf 1153058960071049438)) (node (lf 6509830169) (lf 12953575599) (lf 15101321423) (lf 3342667))) (node (node (node (lf 40133852274697) (lf 16107044899) (lf 40133852274697) (lf 40133852274697)) (lf 792726454291169416) (lf 119311039013063) (lf 110016382146554406048989228)) (node (node (lf 29139004465171) (lf 125357748158536) (lf 29139004465171) (lf 29139004465171)) (lf 97318390276241) (lf 53331750363153) (lf 1024117)) (node (lf 119307817394313) (lf 1548349) (lf 6376104027) (lf 1157563658807279808)) (node (lf 123705863938201) (lf 106115691323553) (lf 123709890896033) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 10200834072) (lf 1597587) (lf 1597587)) (lf 55528894275589) (lf 1630403) (lf 1099008066820260004)) (node (node (lf 1155085) (lf 12080283700) (lf 1155085) (lf 1155085)) (lf 7315234853) (lf 1695939) (lf 132507191861423)) (node (node (lf 99516339626117) (lf 138552827412566) (lf 99516339626117) (lf 99516339626117)) (lf 102266662445202) (lf 8855446076609906966672) (lf 13946297033705294348346)) (node (lf 88521223397525) (lf 106115557187741) (lf 53332555702301) (lf 3211559))) (node (node (node (lf 13221666949) (lf 10469269532) (lf 13221666949) (lf 13221666949)) (lf 2751782919) (lf 1026932878448541828) (lf 843877)) (node (node (lf 113261375774854) (lf 126456722931776) (lf 113261375774854) (lf 113261375774854)) (lf 4228243495) (lf 14832738501) (lf 1085498367919390896)) (node (node (lf 188423) (lf 16107044971) (lf 188423) (lf 188423)) (lf 9002839869819446395028) (lf 522468140014665748) (lf 139104127525053)) (node (lf 6375858209) (lf 9298023808194401697964) (lf 1135030266232406172) (lf 3350935))) (node (node (node (lf 11208417415) (lf 11274616867) (lf 11208417415) (lf 11208417415)) (lf 3288670247) (lf 8486430125394151096454) (lf 876643)) (node (node (lf 10134659219) (lf 15436636262) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 16040714439) (lf 2056439)) (node (lf 88520954929301) (lf 105565532782744) (lf 9076798002144061571222) (lf 1153056760510791870)) (node (lf 18143888220177) (lf 35738221944865) (lf 1843297) (lf 3195229))) (node (node (node (lf 84122371432583) (lf 11274838056) (lf 84122371432583) (lf 84122371432583)) (lf 483373) (lf 119310502109321) (lf 132507057823917)) (node (node (lf 46731190542357) (lf 131954818023496) (lf 46731190542357) (lf 46731190542357)) (lf 106114751733905) (lf 132505178595529) (lf 8389566565)) (node (lf 7969822186296669536392) (lf 33539064504349) (lf 14832853203) (lf 3227907)) (node (lf 106113677861009) (lf 141300197728417) (lf 8302034753247350751392) (lf 92368640737296))))) (node (node (node (node (node (lf 155653) (lf 109960827043856) (lf 155653) (lf 155653)) (lf 1008894837687255184) (lf 9445602264933595545776) (lf 106993846205060452603936802)) (node (node (lf 92918464454789) (lf 123156577386536) (lf 92918464454789) (lf 92918464454789)) (lf 1532077) (lf 972891882211819656) (lf 139104127590573)) (node (node (lf 46731190509573) (lf 15435874388) (lf 46731190509573) (lf 46731190509573)) (lf 8855301943827497320616) (lf 132505178579145) (lf 7852433461)) (node (lf 102814874558611) (lf 68723839311925) (lf 16846119067) (lf 3178761))) (node (node (node (lf 4630585349) (lf 13087473688) (lf 4630585349) (lf 4630585349)) (lf 99517145063557) (lf 55531042054213) (lf 1892455)) (node (node (lf 112711552868493) (lf 12080472116) (lf 112711552868493) (lf 112711552868493)) (lf 12684992677) (lf 1053962173398220994) (lf 8855513644349823500462)) (node (node (lf 1677910035) (lf 131956428636256) (lf 1677910035) (lf 1677910035)) (lf 522450545680990228) (lf 6107619411) (lf 2056379)) (node (lf 121506840682645) (lf 106115557138605) (lf 139103322218715) (lf 3195179))) (node (node (node (lf 2617319431) (lf 13087506460) (lf 2617319431) (lf 2617319431)) (lf 96218610196615) (lf 98531217785703672605851654) (lf 925797)) (node (node (lf 114910844690577) (lf 13422362691) (lf 114910844690577) (lf 114910844690577)) (lf 16040468655) (lf 15906480269) (lf 958547)) (node (lf 83573018345606) (lf 4161159190) (lf 47834259308566) (lf 9335178535360133824700)) (node (lf 423372451980984334) (lf 4362592315) (lf 6510338135) (lf 3227975))) (node (node (node (lf 13745036271623) (lf 13422362659) (lf 13745036271623) (lf 13745036271623)) (lf 101716705222823) (lf 40136939708425) (lf 2056427)) (node (node (lf 12013756563) (lf 16107044931) (lf 12013756563) (lf 12013756563)) (lf 62126769446929) (lf 1712209) (lf 2056403)) (node (lf 119307817394327) (lf 12819341499) (lf 123709622509721) (lf 17248952545)) (node (lf 53330676293661) (lf 35738154827808) (lf 436900847076114464) (lf 3342697)))) (node (node (node (node (lf 548883) (lf 125353990062096) (lf 548883) (lf 548883)) (lf 417827) (lf 9445602263833815416992) (lf 7315693637)) (node (node (lf 110512261111941) (lf 15771959336) (lf 110512261111941) (lf 110512261111941)) (lf 1925307) (lf 647235) (lf 9298240007368015970476)) (node (node (lf 83418980732527781374738436) (lf 16912449620) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959857203) (lf 132506252353737) (lf 138554908639412)) (node (lf 119857237680274) (lf 68723570810925) (lf 68725987057755) (lf 3178773))) (node (node (node (lf 10000343173) (lf 123155503644696) (lf 10000343173) (lf 10000343173)) (lf 125906229502117) (lf 97926681079912863791333380) (lf 1108016365720846534)) (node (node (lf 918828891648401540) (lf 12885450816) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906349229) (lf 7315529805) (lf 132507192107217)) (node (node (lf 204823) (lf 15772450916) (lf 204823) (lf 204823)) (lf 103916265447589) (lf 14698569875) (lf 563017031416119388)) (node (lf 8117414157133615939724) (lf 139101174472877) (lf 123709890863261) (lf 3326251))) (node (node (node (lf 4765048839) (lf 123155772080156) (lf 4765048839) (lf 4765048839)) (lf 95668787273862) (lf 127008023060679) (lf 6778593321)) (node (node (lf 7674638256168252850316) (lf 14362001475) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226767) (lf 6376005711) (lf 679987)) (node (lf 1253401) (lf 106115288703145) (lf 122610110881943) (lf 16577847487)) (node (lf 6509830173) (lf 516155) (lf 15101321435) (lf 3244363))) (node (node (node (lf 22541666164741) (lf 15301640227) (lf 22541666164741) (lf 22541666164741)) (lf 101716705222793) (lf 114912455614661) (lf 68727060930605)) (node (node (lf 15944596496403) (lf 13422461000) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783057) (lf 62128917192781) (lf 1728691)) (node (lf 119307817394325) (lf 12819325083) (lf 119311374549144) (lf 141304224686273)) (node (lf 53330676293649) (lf 141300197744829) (lf 123709890961617) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 131951059927056) (lf 1597573) (lf 1597573)) (lf 29139809902597) (lf 680003) (lf 130307497681093)) (node (node (lf 110512261243017) (lf 12080144436) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 1679555) (lf 132507192058031)) (node (node (lf 86321931657349) (lf 14362173526) (lf 86321931657349) (lf 86321931657349)) (lf 12550840499) (lf 8855446076609906966728) (lf 2056315)) (node (lf 1286173) (lf 95509714830349899919622172) (lf 68725987057749) (lf 3178789))) (node (node (node (lf 11074117765) (lf 15771828248) (lf 11074117765) (lf 11074117765)) (lf 1026919682631049348) (lf 125907840311429) (lf 1108016365720617126)) (node (node (lf 9961593105863934074886) (lf 117660629778496) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288719399) (lf 14832771277) (lf 141303419117745)) (node (node (lf 5838675991) (lf 15772467302) (lf 5838675991) (lf 5838675991)) (lf 6936804533563976614036) (lf 522468140014780436) (lf 563013732344234044)) (node (lf 4228128795) (lf 139100905971869) (lf 1008927827197264028) (lf 3277117))) (node (node (node (lf 10134610055) (lf 15771861020) (lf 10134610055) (lf 10134610055)) (lf 22542605918217) (lf 118211393151111) (lf 13282160192310947151912)) (node (node (lf 3422724115) (lf 15301640259) (lf 3422724115) (lf 3422724115)) (lf 35737416622121) (lf 16040730831) (lf 2007267)) (node (lf 13745371906056) (lf 105565532881064) (lf 122609976533143) (lf 1153058960071049406)) (node (lf 4362346513) (lf 105565935583406) (lf 14967070935) (lf 3178833))) (node (node (node (lf 40134926016521) (lf 16912449571) (lf 40134926016521) (lf 40134926016521)) (lf 828755251310133384) (lf 114912455614601) (lf 110016824881924623630434348)) (node (node (lf 46731190509587) (lf 126457259802696) (lf 46731190509587) (lf 46731190509587)) (lf 132503030833321) (lf 62128917192721) (lf 958565)) (node (lf 6789122479188201341064) (lf 35738222026805) (lf 6376087635) (lf 3162371)) (node (lf 106113677893777) (lf 141300197744817) (lf 141302345441489) (lf 3277179)))) (node (node (node (node (lf 106662426886276) (lf 92369177608216) (lf 106662426886276) (lf 106662426886276)) (lf 88255274378863047984037892) (lf 1728707) (lf 1062975421309026468)) (node (node (lf 86321394720901) (lf 117659824472116) (lf 86321394720901) (lf 86321394720901)) (lf 7315365933) (lf 1794255) (lf 16040911055)) (node (node (lf 702645114753925252) (lf 125359358771296) (lf 702645114753925252) (lf 702645114753925252)) (lf 1482805) (lf 1728595) (lf 2072827)) (node (lf 88521223397517) (lf 139101174472891) (lf 68725987057693) (lf 3227943))) (node (node (node (lf 13221798021) (lf 92369446043676) (lf 13221798021) (lf 13221798021)) (lf 6912548903) (lf 1630279) (lf 6913040425)) (node (node (lf 26939175854089) (lf 12885778496) (lf 26939175854089) (lf 26939175854089)) (lf 3154436111) (lf 15906480325) (lf 9445818464107209818288)) (node (node (lf 712727) (lf 16108052592) (lf 712727) (lf 712727)) (lf 9002857884217955877012) (lf 1761367) (lf 9445872513900345131228)) (node (lf 6375563287) (lf 9298023808194401632412) (lf 1826911) (lf 3178821))) (node (node (node (lf 13355901063) (lf 12080021539) (lf 13355901063) (lf 13355901063)) (lf 3288670245) (lf 8486466154191170060422) (lf 1007723)) (node (node (lf 10403094675) (lf 876611) (lf 10403094675) (lf 10403094675)) (lf 35737416605713) (lf 13893165199) (lf 2023651)) (node (lf 101715094462613) (lf 1531963) (lf 9076770979996205891734) (lf 1126035162746568894)) (node (lf 35736342732825) (lf 35738289143856) (lf 53332690051153) (lf 3277149))) (node (node (node (lf 92919001325703) (lf 13087604776) (lf 92919001325703) (lf 92919001325703)) (lf 483375) (lf 972891882211819716) (lf 139104396091597)) (node (node (lf 29138736029701) (lf 138551887888456) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607913) (lf 114912858284177) (lf 8389566549)) (node (lf 7969822190145161576584) (lf 68723570860085) (lf 16846135515) (lf 3252619)) (node (lf 123705863905425) (lf 106115288670369) (lf 9445746397716005191840) (lf 98965710602256))))) (node (node (node (node (node (lf 548869) (lf 9664364560) (lf 548869) (lf 548869)) (lf 1008911880453062800) (lf 9445602264933595545760) (lf 15504023779)) (node (node (lf 110510650499205) (lf 125355600674856) (lf 110510650499205) (lf 110510650499205)) (lf 1925293) (lf 972891882211803272) (lf 130307497500845)) (node (node (lf 46732801187861) (lf 876628) (lf 46732801187861) (lf 46732801187861)) (lf 8855234388183685070992) (lf 114912724066449) (lf 16980549861)) (node (lf 120407060603027) (lf 35738221912093) (lf 9224371956933029675162) (lf 3211529))) (node (node (node (lf 2483200005) (lf 109961363914776) (lf 2483200005) (lf 2483200005)) (lf 125906229469349) (lf 46734143692805) (lf 6912794663)) (node (node (lf 95118293049477) (lf 15772057652) (lf 95118293049477) (lf 95118293049477)) (lf 11611185293) (lf 1679437) (lf 1974385)) (node (node (lf 1677910035) (lf 138553498501216) (lf 1677910035) (lf 1677910035)) (lf 522446697188851732) (lf 5839151123) (lf 16846119099)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 123709890977949) (lf 3244331))) (node (node (node (lf 4764803079) (lf 109961632350236) (lf 4764803079) (lf 4764803079)) (lf 127005338443943) (lf 118211393167559) (lf 7584129097)) (node (node (lf 6493974569610265067656) (lf 13423370312) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226791) (lf 8707854109071898083468) (lf 958515)) (node (lf 117657945956498) (lf 3355754518) (lf 51682885550102) (lf 9445872510601273245884)) (node (lf 1318945) (lf 4362592303) (lf 6510338127) (lf 3293511))) (node (node (node (lf 22541666164743) (lf 688163) (lf 22541666164743) (lf 22541666164743)) (lf 97318121824393) (lf 44535120453641) (lf 1941613)) (node (node (lf 14161240211) (lf 16107724912) (lf 14161240211) (lf 14161240211)) (lf 91882494582086001678942224) (lf 53331750412361) (lf 2056371)) (node (lf 101715094462601) (lf 12685107355) (lf 119311441666201) (lf 17248952513)) (node (lf 35736342700049) (lf 106115691421881) (lf 53332622835744) (lf 3178861)))) (node (node (node (node (lf 9518817198302440767492) (lf 126453501706256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 811043) (lf 1597507) (lf 6778560549)) (node (node (lf 92919001391241) (lf 131952670539816) (lf 92919001391241) (lf 92919001391241)) (lf 128655344124076) (lf 745539) (lf 9298226494919463764140)) (node (node (lf 86321931657363) (lf 123159664394326) (lf 86321931657363) (lf 86321931657363)) (lf 3557187603) (lf 123709085524113) (lf 2023655)) (node (lf 119859250954395) (lf 68723570810909) (lf 53332555816989) (lf 3227925))) (node (node (node (lf 11074084997) (lf 125354526933016) (lf 11074084997) (lf 11074084997)) (lf 125906229436549) (lf 125907840344261) (lf 1108016365720846502)) (node (node (lf 918828892453732493) (lf 13087801408) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906218125) (lf 6241755205) (lf 132507192107185)) (node (node (lf 5838675991) (lf 131956697071716) (lf 5838675991) (lf 5838675991)) (lf 101716973625493) (lf 51132995624981) (lf 563017031416119356)) (node (lf 8117414155484147122316) (lf 139101174472861) (lf 139103322218653) (lf 3178801))) (node (node (node (lf 10134560903) (lf 125354795368476) (lf 10134560903) (lf 10134560903)) (lf 126455515504774) (lf 118210990497927) (lf 925769)) (node (node (lf 7674638256168252850312) (lf 14362894422) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040583343) (lf 6375989319) (lf 549502932790951986)) (node (lf 18143619768341) (lf 106115288703129) (lf 135804250415303) (lf 16577716415)) (node (lf 2214797329) (lf 516143) (lf 123710025162959) (lf 3260747))) (node (node (node (lf 40133852209157) (lf 15435874339) (lf 40133852209157) (lf 40133852209157)) (lf 6789194545579406164104) (lf 119310502125765) (lf 68726792429645)) (node (node (lf 29138736029715) (lf 117661166649416) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607919) (lf 53331750395921) (lf 9224480056518695862450)) (node (lf 119309428007061) (lf 12550824091) (lf 123159866572952) (lf 141304224555201)) (node (lf 88521223381137) (lf 106115691389105) (lf 123709890961569) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 138548129792016) (lf 1204359) (lf 1204359)) (lf 55528894308389) (lf 811075) (lf 130307497681061)) (node (node (lf 7379382255801213173892) (lf 13087703092) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315267629) (lf 1794253) (lf 16175194319)) (node (node (lf 99516339658901) (lf 15772336214) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 8265082710607389065360) (lf 8389615707)) (node (lf 33537319477269) (lf 95509714816837451367415836) (lf 53332555767837) (lf 3309861))) (node (node (node (lf 13221601413) (lf 131951596797976) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 1026932878649893058) (lf 9076870067985174806694)) (node (node (lf 113809185431687) (lf 123158187999296) (lf 113809185431687) (lf 113809185431687)) (lf 4228259887) (lf 15906513101) (lf 1153054011731837136)) (node (node (lf 188435) (lf 131956831289446) (lf 188435) (lf 188435)) (lf 9002857885867424759972) (lf 522464291522641940) (lf 139105067180253)) (node (lf 4228128791) (lf 139100905906333) (lf 1135030266232520860) (lf 3309885))) (node (node (node (lf 11208351879) (lf 131951865233436) (lf 11208351879) (lf 11208351879)) (lf 2751782949) (lf 127008023044231) (lf 1925227)) (node (node (lf 3422740499) (lf 15302418532) (lf 3422740499) (lf 3422740499)) (lf 35737416622097) (lf 14027448463) (lf 2007251)) (node (lf 17593863946248) (lf 105565532881048) (lf 9076798002144061571270) (lf 1153058960070918334)) (node (lf 6509830161) (lf 1581121) (lf 14967038159) (lf 3244369))) (node (node (node (lf 40134926082057) (lf 98967321215016) (lf 40134926082057) (lf 40134926082057)) (lf 828759099802173576) (lf 119311039013061) (lf 139104396091621)) (node (node (lf 46732801122323) (lf 13422649416) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766673) (lf 101553901283135817486237712) (lf 958549)) (node (lf 7969714099905612644488) (lf 35738222026781) (lf 4501428942933745877018) (lf 3187075)) (node (lf 123705863938193) (lf 106115557105825) (lf 123709622460577) (lf 83572547584016)))) (node (node (node (node (lf 1089541) (lf 98966247473176) (lf 1089541) (lf 1089541)) (lf 99517413531813) (lf 1859779) (lf 1099004218327990436)) (node (node (lf 95117487743109) (lf 123157382692916) (lf 95117487743109) (lf 95117487743109)) (lf 11879686309) (lf 1925327) (lf 16040911023)) (node (node (lf 810731505810817156) (lf 126458870415456) (lf 810731505810817156) (lf 810731505810817156)) (lf 33538661720085) (lf 5839167571) (lf 16980599003)) (node (lf 103914654638235) (lf 103916399665309) (lf 68725718556749) (lf 3309863))) (node (node (node (lf 7231862348606289805445) (lf 98966515908636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6912598055) (lf 56630687899719) (lf 925799)) (node (node (lf 44533509398543) (lf 15772155968) (lf 44533509398543) (lf 44533509398543)) (lf 11879702695) (lf 13758931085) (lf 1153054011731607728)) (node (node (lf 5838659591) (lf 16912449643) (lf 5838659591) (lf 5838659591)) (lf 9002857885867424645268) (lf 52232641372183) (lf 9445872513900345131196)) (node (lf 6375858203) (lf 9298010295745849426076) (lf 53332690034775) (lf 3227973))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (lf 216195324652584968) (lf 8486466157489704943750) (lf 1941739)) (node (node (lf 14161191059) (lf 1925187) (lf 14161191059) (lf 14161191059)) (lf 62126769446957) (lf 16040845519) (lf 2023635)) (node (lf 119307280507029) (lf 4228358203) (lf 9076798002144061472918) (lf 17249050865)) (node (lf 53328528777241) (lf 35738289143840) (lf 53332689952801) (lf 3318163))) (node (node (node (lf 110511187370119) (lf 109962437656616) (lf 110511187370119) (lf 110511187370119)) (lf 876591) (lf 7969930299079227113608) (lf 139104396091565)) (node (node (lf 46730922074117) (lf 14362001492) (lf 46730922074117) (lf 46730922074117)) (lf 132503030800529) (lf 132506252353743) (lf 8389566517)) (node (lf 7969822190145161560200) (lf 68723570860061) (lf 14832853147) (lf 3293443)) (node (lf 123708011454617) (lf 141300197695665) (lf 9445746397716005126304) (lf 105562780467216))))) (node (node (node (node (node (lf 155655) (lf 117657408552976) (lf 155655) (lf 155655)) (lf 303139) (lf 9445602264933595480224) (lf 1053968771944571074)) (node (node (lf 92919001325701) (lf 126455112319016) (lf 92919001325701) (lf 92919001325701)) (lf 1532079) (lf 630851) (lf 139104127393965)) (node (node (lf 46732801122309) (lf 1925204) (lf 46732801122309) (lf 46732801122309)) (lf 1466419) (lf 132506252353741) (lf 16980549813)) (node (lf 120409073885339) (lf 68723839311917) (lf 1810525) (lf 3326217))) (node (node (node (lf 4630683653) (lf 10201235480) (lf 4630683653) (lf 4630683653)) (lf 125905424130181) (lf 55531042086981) (lf 131407143526599)) (node (node (lf 112710479093893) (lf 131953475846196) (lf 112710479093893) (lf 112710479093893)) (lf 15906218149) (lf 5436448837) (lf 7584194641)) (node (node (lf 47830433718291) (lf 126459138850916) (lf 47830433718291) (lf 47830433718291)) (lf 4279914870218672078868) (lf 14698602707) (lf 2072701)) (node (lf 8117288054694580748428) (lf 139101174472885) (lf 139103053766813) (lf 3260715))) (node (node (node (lf 2617434119) (lf 10469670940) (lf 2617434119) (lf 2617434119)) (lf 127004935774343) (lf 127007486189767) (lf 827465)) (node (node (lf 7674566190327676371080) (lf 688195) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11745419407) (lf 1695823) (lf 1007699)) (node (lf 117657945956486) (lf 4161060886) (lf 119311441748167) (lf 17248936127)) (node (lf 2214830105) (lf 532543) (lf 6376087639) (lf 3342663))) (node (node (node (lf 40133852209159) (lf 14362001443) (lf 40133852209159) (lf 40133852209159)) (lf 101716705222821) (lf 5436416069) (lf 68727060930661)) (node (node (lf 7748434236364146507923) (lf 16912449603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783081) (lf 62128917192783) (lf 1859795)) (node (lf 119309428007063) (lf 16845873339) (lf 123709622395033) (lf 17248821441)) (node (lf 53328528744465) (lf 106115691421873) (lf 53332488618016) (lf 3309933)))) (node (node (node (node (lf 1106053) (lf 9664552976) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 565315) (lf 59930162274341)) (node (node (lf 110511187435657) (lf 138549740404776) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 12175328519692063703106) (lf 16175194343)) (node (node (lf 99516071190675) (lf 125358687682646) (lf 99516071190675) (lf 99516071190675)) (lf 483379) (lf 132505178546321) (lf 2023639)) (node (lf 981886983818403986) (lf 68723570745373) (lf 68725718605909) (lf 3293461))) (node (node (node (lf 13221568645) (lf 126454038577176) (lf 13221568645) (lf 13221568645)) (lf 810742502202318980) (lf 112713432342661) (lf 1071983720075411622)) (node (node (lf 918828892453707908) (lf 109964048269376) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488437388) (lf 7315497029) (lf 141303419363537)) (node (node (lf 1677910023) (lf 138553766936676) (lf 1677910023) (lf 1677910023)) (lf 134702591025301) (lf 51132995510293) (lf 563017031415988284)) (node (lf 8117414157133615890572) (lf 103915996946589) (lf 139103053652125) (lf 3244337))) (node (node (node (lf 11208302727) (lf 126454307012636) (lf 11208302727) (lf 11208302727)) (lf 1384489) (lf 127007083520135) (lf 925737)) (node (node (lf 7674638256168252833928) (lf 15033172035) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452239) (lf 14027448519) (lf 2023669)) (node (lf 144128933447761928) (lf 101716973658265) (lf 119311441649815) (lf 16040845503)) (node (lf 4362346521) (lf 12953575611) (lf 15101321431) (lf 3293515))) (node (node (node (lf 22541666230281) (lf 1925155) (lf 22541666230281) (lf 22541666230281)) (lf 828759099802173604) (lf 110514274869385) (lf 68726792429613)) (node (node (lf 46730922074131) (lf 123158724870216) (lf 46730922074131) (lf 46730922074131)) (lf 106114751766697) (lf 62128917192777) (lf 2007157)) (node (lf 101715631349897) (lf 9224227824150620029082) (lf 1794139) (lf 141303419248833)) (node (lf 106113677893785) (lf 106115691389089) (lf 141302345474257) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 85772107743256) (lf 1597575) (lf 1597575)) (lf 55528894341157) (lf 1614019) (lf 1099008066820260036)) (node (node (lf 7379454313395251101828) (lf 109963242962996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094009381) (lf 1925325) (lf 16175194287)) (node (node (lf 99516071190661) (lf 131955757547606) (lf 99516071190661) (lf 99516071190661)) (lf 12550824083) (lf 8855378520966094717072) (lf 8389615675)) (node (lf 3394345040695296950284) (lf 106115557187765) (lf 68725987057741) (lf 3162407))) (node (node (node (lf 11074183301) (lf 138548666662936) (lf 11074183301) (lf 11074183301)) (lf 3154452519) (lf 918844288368394372) (lf 7584145509)) (node (node (lf 95667176464518) (lf 125357211287616) (lf 95667176464518) (lf 95667176464518)) (lf 3288719375) (lf 14027432077) (lf 1153054011731837104)) (node (node (lf 5838659603) (lf 138553901154406) (lf 5838659603) (lf 5838659603)) (lf 9002857885867424759956) (lf 4280059003001081724948) (lf 141304224653501)) (node (lf 6375612439) (lf 7084401006900703232156) (lf 1135028616763637916) (lf 3326269))) (node (node (node (lf 13355835527) (lf 138548935098396) (lf 13355835527) (lf 13355835527)) (lf 26940786663433) (lf 7896134315035445444742) (lf 893035)) (node (node (lf 3025491222364862709779) (lf 15435874371) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 62126769446959) (lf 14966972615) (lf 2007219)) (node (lf 17593863929864) (lf 101716906541208) (lf 8191327264458147414166) (lf 1153058959534047422)) (node (lf 6510092321) (lf 35738356260897) (lf 1008928926708973774) (lf 3293521))) (node (node (node (lf 79791760605864921497911300) (lf 105564391079976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 828759099802157192) (lf 114912455598217) (lf 132507057823949)) (node (node (lf 29139004497941) (lf 15772221512) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607917) (lf 123709085573321) (lf 958517)) (node (lf 7969822190145161576596) (lf 68723839311931) (lf 14967087323) (lf 3195139)) (node (lf 123708011454621) (lf 141300197728433) (lf 9445746397716005191888) (lf 85771570872336)))) (node (node (node (node (lf 1409359877) (lf 105563317338136) (lf 1409359877) (lf 1409359877)) (lf 95119098552453) (lf 1613893) (lf 9003074083391570215076)) (node (node (lf 95118293082253) (lf 125356405981236) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 1794243) (lf 131407143362735)) (node (node (lf 810733704834072708) (lf 15033262176) (lf 810733704834072708) (lf 810733704834072708)) (lf 270245118056103956) (lf 6107603027) (lf 16980598971)) (node (lf 86322065875085) (lf 139100906021045) (lf 68725718556701) (lf 3326247))) (node (node (node (lf 1105927) (lf 105563585773596) (lf 1105927) (lf 1105927)) (lf 6912532487) (lf 56630687948871) (lf 843849)) (node (node (lf 44533509398537) (lf 131954281152576) (lf 44533509398537) (lf 44533509398537)) (lf 12819243183) (lf 15906611405) (lf 1153054011597390000)) (node (node (lf 118207768879251) (lf 16913358972) (lf 118207768879251) (lf 118207768879251)) (lf 4228276247) (lf 51682885648454) (lf 9445872513900345000124)) (node (lf 6375858199) (lf 1564735) (lf 6510338139) (lf 3293509))) (node (node (node (lf 7305658333200028598407) (lf 548899) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121824421) (lf 1646665) (lf 1958123)) (node (node (lf 10403111059) (lf 1597547) (lf 10403111059) (lf 10403111059)) (lf 35737416572945) (lf 16040714383) (lf 2023603)) (node (lf 88520954929289) (lf 4094124083) (lf 9076798001593970114710) (lf 17249050849)) (node (lf 35736342732817) (lf 292768064666468384) (lf 53332622934096) (lf 3342691))) (node (node (node (lf 110512261111943) (lf 11274977320) (lf 110512261111943) (lf 110512261111943)) (lf 10994736881380318609442) (lf 936859236700815496) (lf 132507057627309)) (node (node (lf 46732801155093) (lf 15033172052) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607889) (lf 123709085573265) (lf 7852564565)) (node (lf 1269787) (lf 35738221977645) (lf 14967070875) (lf 3326211)) (node (lf 123708011454609) (lf 141300197695649) (lf 9445746397715736690848) (lf 9664225296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf7238cc65b0e31 0x25160e48943878e 0x251e21f85c10a7d 0xcce19986d70679) (w 0x15024a4c1190446 0xa940d2494b8a3a 0x1b1c298494d8546 0xf44146494f8e56)) (q (w 0x1d9c3004951879e 0x255625e80aa92a7 0x1d063a286d10e81 0xc8a3a2c5c30a89) (w 0xc24381895781fe 0xe941a6833692b3 0x1c3c2ea855492b7 0x257e07f815092bb))) (q (q (w 0x186e30d86d30c41 0x188636f86e90c59 0x1d424b0c13302a1 0x6224b1c6dd0dc6) (w 0x6424b2c19901b6 0x259e0d381af06ca 0xd0a4b4c6cb0a81 0x25b609d896b8612)) (q (w 0x14ca4b7c71b0e75 0x1c3c2ac49718a3a 0x25d609d854292e7 0x1b742ae49778a3a) (w 0x173422285578aae 0x25e607b83228abb 0x227a3a2c12d0e89 0x25ee45388a90cea)))) (q (q (q (w 0x242448586751201 0xd3c1a6887692fb 0x1c6c3b0873e92ff 0x260e28e853e9303) (w 0x26024c2c71b0e7d 0x17ea4c3c3a70e0e 0x159c47549898ece 0x1594486498b91fe)) (q (w 0x159c476498d91de 0x17a4c6c98d0ac6 0x19d430b498f889a 0x264e22586309323) (w 0x14e24cac44b0ab5 0xd2c40f45398dea 0x1cf24cbc97f1036 0x24ac14649998e36))) (q (q (w 0x155a4cdc21d044a 0x267e2e7899d889a 0x246a4d0c75f1309 0x1b7c19b49a38c72) (w 0x269e177828c934b 0x26a641f83511075 0x18024d5c2fb0815 0xc2419249ad8a16)) (q (w 0xca4362831e935f 0xca633a8740863f 0x21d24d8c2350681 0x26ce4bf889106a2) (w 0x1f3a4dac7071131 0x9fc24787a90fba 0x26e634b828c936f 0x100a4ddc315066d))))) (q (q (q (q (w 0x113400d49bd85f6 0x270634b86b6937f 0xe9c39f49c38cea 0x1e043d549c58e0e) (w 0x17413947ab84fe 0x8744a88402938f 0x1c1c39f49c9874e 0x1c7c14649cb8766)) (q (w 0x273e1df83e0939b 0x22624e8c6f7135d 0x120a4e9c847022a 0xa324eac4810962) (w 0x1b5439f49d7853a 0x1d024edc55b13b3 0x277e2d789dd8cf6 0x20b24f0c51d0a69))) (q (q (w 0x22424f1c8350c86 0x26fa4f2c89d03fa 0x7f445849bf8832 0x7f445949e791fe) (w 0xbec13b49e9921a 0x7c40f788b493d7 0x278637a89e093db 0x16124cec5c91339)) (q (w 0x16a42fb49ef8e3a 0x27ce365853493e3 0x17ea3d4c7a904fd 0x91c13a49f58afa) (w 0x27e62d689ca93ef 0x135c2bb84b90945 0x16124fdc5ff0c02 0x9da4fec52b030a)))) (q (q (q (w 0x5f24ffc2ef043a 0x9d2500c1ef022a 0xeb42054a0385f6 0x111c4764a0583de) (w 0x23c0ba4a0788a2 0x178e0f085e29413 0xf8a505c08f02f5 0x3a40bc4a0d85c6)) (q (w 0x44c0be4a0f8242 0x1c9639286ec9423 0x284e37e838d0641 0x1d4250ac6cb0645) (w 0x1cc3fa4a178e36 0x28663f6877880e7 0x1a2a50dc00d0f4a 0x287630b861d054e))) (q (q (w 0x1a2c15082a704ed 0xe7c1d8828c943f 0x3450c87ca9443 0xc241904a19891e) (w 0x28963f687ca9447 0x185a513c1eb0bcd 0xdc41ef4a298d02 0x28ae340861887bf)) (q (w 0x28b618b871f0dd9 0xa32517c3090681 0x1dfa1dac3a1076a 0x107c30b477f8f02) (w 0x26ea518c5310f03 0x1c7437649bb8222 0x28d608285329467 0x101a51bc7030b2a)))))) (q (q (q (q (q (w 0x13bc2f34a3986e2 0x133c33f84a29477 0x28f620c86bd0d6e 0x28fe35e82a10d69) (w 0xa32520c6b50d1a 0x4cc2a24a438e46 0x291e2118530948b 0x179a524c0f91079)) (q (w 0x19943954a4b89c6 0x1dec3bc800c949b 0x1dee37d872e8ef3 0x293e16282bd0805) (w 0x294619286cb0a65 0x1adc35e84b50d19 0x2956037815494a7 0x1dea52bc5270e49))) (q (q (w 0x4840a84a598706 0x2976257872a94b7 0x1fea52fc0e90a71 0x9141464a6189e2) (w 0x26be07f89ae94c7 0x23c2532c2f9019d 0x9fa533c429084a 0x1b241914a1b9436)) (q (w 0x29641c180ff14d3 0x29ae37d887710ea 0x1bec52c838314d1 0xc8a534c0ff14b3) (w 0x7142004a6d8df6 0x1e963d2827e94df 0x29c629986c70e55 0xa323e5c7cb091d)))) (q (q (q (w 0xe741464a73872e 0x1b1c39743af875e 0x186253bc53114eb 0x14a451646858d0a) (w 0x29ee07c884494f3 0xc9253ec2a3066d 0x292253fc70301fe 0x38c18c4a4981fe)) (q (w 0x13bc27988028633 0x2a0e183833a9503 0x2a1603a80710ff1 0x14c2543c6830c31) (w 0x1dcc0064a898b22 0x165429947738eea 0x2a2e2ca85e08eeb 0x290a546c1330a85))) (q (q (w 0x82c53f4a438cc6 0x14ac3764a8f840e 0x2a4e2dd85e09523 0x55254ac41f0a61) (w 0x3a40a84a97825e 0x2a6e1e383469533 0xd1a54ec71b0ea5 0xc241a24a9f877e)) (q (w 0x2a8e36583449543 0x32a552c0fb02ad 0x1b243974aa7813e 0x2040634aa98646) (w 0x2ab609081729557 0x28da557c08d0199 0x4141914ab18a3a 0x2ad637e838d1567))))) (q (q (q (q (w 0x14ca55bc3c7145d 0x72c2f04ab981d2 0x2af6333872a9577 0xee2555c09b1555) (w 0x24c0be4abf86ca 0x2b0e1c6883e9583 0x29ca562c6c70a7d 0xbf45574a738746)) (q (w 0x2b1e26785f8955f 0x2b2635e84b50d6d 0x29ca163c2c70171 0x2b2e204840505d6) (w 0x1cf4202868312a1 0x2542566c71b074e 0x2b3e202840b05ea 0xcd2568c6e90c3d))) (q (q (w 0xa8439e86e5053a 0x2b562cf853295a7 0x155256bc5cd0aa9 0xcca56cc5270b92) (w 0x200a56dc40b053a 0xa3256ec07500de 0x14d256fc3990752 0x8c419a4ae18dfe)) (q (w 0x102a571c2830626 0x16dc2fb4ae583ee 0x2ba6027817a95cf 0x45c0be802d0671) (w 0x2bb6176840895d7 0x2bbe2d485010c01 0x2bc627e85cd0bfd 0x2bce2e485a50bf5)))) (q (q (q (w 0x18d257ac0891421 0xac0bb4af78876 0x4541994af982f6 0x2bf6372833695f7) (w 0x17b434482a10815 0x2bfe39e873f097e 0xae015802d0665 0x1d6a580c5cf0aa9)) (q (w 0x190447946298c52 0x1bd44854b038ca2 0x1641254b058de2 0x25c2584c2c5160f) (w 0x1cf2585c6f50b3e 0x10f42a14b0d8cea 0x2c463b689f8961f 0x18c24ebc2bf13ad))) (q (q (w 0xc4c4eb4b1380a2 0xcf62058337067a 0x2c5636986e90669 0xce258bc70d0c61) (w 0x1d4a58cc6d30dd2 0x12d43004b1b8586 0x2c7e28586bc963b 0x32057c4c3015d)) (q (w 0x1c34316477f8efe 0x2c8e2e785569643 0x2c9630287110c61 0x2c9e1b883bf0809) (w 0x2ca632786491259 0x2cae384822d0671 0xce2596c44f0905 0x173c4b94a7d94fa))))))) (q (q (q (q (q (q (w 0x440078148965f 0xb8416f88129663 0x2cd652187529667 0x51259bc50b0905) (w 0x46a0a2c147002a 0xa320a3c015001e 0x2b5259cc3ab0736 0x18aa59dc703020a)) (q (w 0x113c59b4b3d8c0a 0x1d5434b8a42967f 0xe244224b418eb2 0xefc3aa4b4391f6) (w 0x1b243898343168b 0x123c51287bc968f 0x193c47c4a258856 0xbdc2054b498ca2))) (q (q (w 0x1b8430f4b4b8746 0x1b9432e873c969b 0xe9c2028337067a 0x1d5c36c8758867b) (w 0xcc15282308eaf 0x255601a89548eb3 0x1172163c055058d 0x197c351445d8832)) (q (w 0x116620c84588d47 0x115a303c41d0c0d 0x105c21a44578832 0x10e620b8438886b) (w 0x157221bc417086d 0x106422d455d8ac2 0x1a2632e868888b7 0x1a32345c65d0d15)))) (q (q (q (w 0xdb418c468d8cba 0xdb608a895a8633 0x19c2339c6570ce5 0x82412046718cae) (w 0x10ae207842a8483 0x180a221c4110885 0x81c10d46038cb2 0x256e2b0899e8437)) (q (w 0x27da4cfc34d1401 0xd2c4ff49f780fe 0x26be38189ae93ff 0x2a1a500c7051455) (w 0x7b45554a2b8e0a 0x2aae09d8a9a950f 0x2b4a5a7c6fb15a9 0x105c4fd4ad38762))) (q (q (w 0x28f61428a3c93f7 0x2b3250fc65d143d 0x1db457f4acd8e0a 0x1df63be800c95ff) (w 0x9fa006c7770019 0x1e8c13f47778f42 0x9fe3d3827e8f43 0x123a3d1c7c9091d)) (q (w 0x1f3c24747a78f9a 0x123e3e8848e8f93 0x1c62301c7df0c05 0x1fbc3cb47198fe6) (w 0x1dde3f787768f2f 0x1f623d1c7ef0f45 0x1fc400647cd8fe2 0x1e863f887a0801b))))) (q (q (q (q (w 0x1e6a3c6c7ed0f19 0x1fb43de479b8fda 0x1f0e3f687c28f7b 0x9fa3e7c7ed0fc1) (w 0x1fac3d3427f8fd6 0x1e3e3ee878e8f4f 0x1efa3c8c7dd0f21 0x1f743e247bf8fba)) (q (w 0x1f463ee87d68f8b 0x1f223bec7dd0ef9 0x1ee43cf47c98fba 0x1e1e3dc87868f3f) (w 0x6a3dbc7b90f6d 0x126400d47b991c2 0x106e20d801a8933 0x6a20bc4170035))) (q (q (w 0x237c00d47d790c2 0x1036206801a8fb3 0x6a20cc4190035 0x124c00d441d883a) (w 0x127e24f801a8927 0x6a3eec87b0035 0x231400d47df91aa 0x1fae464801a8fc3)) (q (w 0x6a3f6c8ad0035 0x239400d47ef91d2 0x1fce466801a8fe3 0x6a430c8d90035) (w 0x234400d48239046 0x225644a801a90f7 0x6a400c8010035 0x64251401b9086)))) (q (q (q (w 0x4e00984a28033 0x180a00bc0170945 0x1c1c569420d841a 0x180e1a589c88947) (w 0x25b2421c7611599 0x1f459f48ad878e 0xe041c18856918b 0x194432488f09193)) (q (w 0xc341858a1a919b 0x142c218848491a3 0xf1c09d834291ab 0x1c7c17983b691b3) (w 0x19d43a0873b0d7e 0x19e41dd48df8e0a 0xccc19c86190626 0x238611287091632))) (q (q (w 0x239633b85070d69 0x23a62e585d1002d 0x272634482ab0e7d 0x27dc139829d0465) (w 0xeec19b4a1b848e 0xeee372872314fa 0xce253ec3090645 0xf8a566c225062a)) (q (w 0x41429a4ad38702 0x2d4634786b6967f 0x285c3aa82cd07a5 0xb8c1f04b538e36) (w 0x229c321889e96ab 0x190c32688f096af 0x240432388ea96b3 0x24bc321894096b7)))))) (q (q (q (q (q (w 0xeee36883ba96bb 0x2d7e48086431211 0x2d8631c86431269 0x2d8e1c183891079) (w 0x17da4e4c9c90e75 0x227a5b2c5d109fa 0x23ea5b3c8970c8e 0x25125b4c92f0c8e)) (q (w 0x1c041904b6b8712 0xf442044b6d842a 0x2dc6183834296df 0x2dce15f82cb0189) (w 0xc4c01bc0370669 0xafc1468ae395c6 0xcf420584050946 0xccc3ac81ae96eb))) (q (q (w 0x148428f8a1896ef 0x2de627585e69433 0x2dee25f82a70d11 0x1b7c39e873f066a) (w 0x27cc1914b7d8db2 0x1cfc15089cc96ff 0x1b2453649cd8e82 0x1c6c3aa477b8ef6)) (q (w 0x2e063528b5e94db 0x2dd61d3870716e9 0xf825c1c12b16e1 0x2b8c19b4b85878e) (w 0xbac1464ae38626 0x4943bc42eb85ea 0x139c275848e970f 0x2e2e371855a9713)))) (q (q (q (w 0x14e25c6c5bf0bc1 0x3bc0a84b8f895e 0xc441a14b91824a 0x14d25cac1251727) (w 0x71452d4b9781d2 0x2e6e2c485309733 0x5425cec70f14d9 0xa429c4b9f8246)) (q (w 0x2e8e2c48b8c9743 0x5425d2c4bf0d11 0x1b2c1a14ba78256 0x2eae38f873e9753) (w 0xe561ca827f0f65 0x5525bcc59116f1 0x12fc39f4bad8256 0x2ec6222895c975f))) (q (q (w 0x1fb25d9c4e70bcd 0x2ed600980170032 0x15625dbc09b019d 0x2140674bb98242) (w 0x1d845364bbb8136 0x2efe2c38532977b 0x2e1a032c065152d 0x1d40aa4b87825e)) (q (w 0x2f0e09583429783 0x24f25e2c5930bcd 0x2f1e32b865b0e5a 0x1ddc3d8c7b10721) (w 0x17142f24bc986c2 0x1ec25e6cb891797 0x196c5e44bcf8f46 0x1caa5e4c7330e56))))) (q (q (q (q (w 0xc3c3664bd18cb6 0x2f5638b872e97a7 0x1c3c3ad437d86fa 0x104c207853097af) (w 0x2f6e3b0899897b3 0xcca5eec06f1759 0x1ddc3d64bdf86b2 0x13d43d187d28f5b)) (q (w 0x19ce14a86728f47 0x2e723e9c75d142d 0xb245104be18eba 0xacc1a34be38cbe) (w 0x195c5e84be5856a 0x2f9e149873297a3 0x55a5f4c37717a9 0x215a5f5c06b01fa))) (q (q (w 0x1af25f6c3a7074a 0xe9c4cc4bef8d1e 0x3ac2d04bf18e0e 0x1e9c3bc87db01de) (w 0x1dac45540eb8f96 0x1cfa3d3c8e711c6 0x1fa23edc33b0dca 0x19ce32b86730f56)) (q (w 0x2fce49e89871175 0x2fd63ae8761117d 0x2fd44a087651181 0x1f6e38387da97ef) (w 0x1ae25fcc68f0ead 0x112c3154bfb8a1e 0x11fa5ffc68f17fb 0xdc41ee4c018a1e)))) (q (q (q (w 0x301601d84169807 0x301e1bb83c307b9 0x1b32604c67d0461 0x5c3ef4c0b8a5a) (w 0x2f9a606c0130032 0x1a3c3b84be7852a 0xf82607c7550eb6 0x94c1a24c118792)) (q (w 0x304e383890a84a7 0x3056387868f0c65 0x6a260bc0e9174d 0x6fc2f04c1981d2) (w 0x2ed645e8bb49837 0xd1260ec7130eb5 0x1a5450b4c1f8256 0x308e2bb85b29843))) (q (q (w 0xec4612c67d1331 0x1d744c24c278e0e 0x1062615c7071853 0x12ac4a74c2d8032) (w 0x1f9c3384c2f894e 0x2c242af4c318f92 0x164c2f04c338eb6 0x2a741628a20986b)) (q (w 0x30d4497875d1856 0x1b843738c330b76 0x93c60a868f0c56 0x2ca448087111256) (w 0x233432089270896 0x2a4c6194c378c92 0x1a3c31586e10dce 0x161c388824f182a)))))))) (q (q (q (q (q (q (q (w 0x249c2258b29186e 0x74446686490c82 0x30de38a872e9867 0x1ea261cc68f0c59) (w 0x30aa16cc2d305b2 0x19244874c3b8766 0x1fca619cc33187b 0x245400c8013002e)) (q (w 0x157c373862a987f 0x1d6a620c44b0d1e 0x18ac5848c438dc2 0x1c443478c151882) (w 0x147c2984b098896 0x31063c480b2982b 0x31163b289511681 0xbdc17689511669))) (q (q (w 0xc3c1a14b358eca 0x31263478ac8988f 0x312e3b2868f166a 0x1cf2626c44b0905) (w 0x1a4c3194c4f8e3e 0x288433e873c98a3 0x16c0a14c53851a 0x2fac3bc4c558aaa)) (q (w 0x3012032c0651722 0x147c5cd4beb802e 0x315e2c385e09737 0x179a62cc0f9174d) (w 0x166c2f04c5b89da 0xbdc176828c98bb 0x197c331875098bf 0x318e278880498c3)))) (q (q (q (w 0xce2613cc2712a1 0x68c08d4c658dca 0x31a60f9840a98cf 0x30b6222844d1859) (w 0x24ec00c80170fe1 0x31b6217848498d7 0x1202637c7150e55 0x92a638c9d50872)) (q (w 0x31ce318862b0592 0x181a63ac4d10905 0xbc23d46078cc2 0xdc43994c778906) (w 0xde01b833698f3 0x285c63dc2cd0d45 0x31544b94c7d973a 0x10bc282847c98ff))) (q (q (w 0x14a420d4085810a 0x320e34a8a409903 0xcd2642c6970ea5 0x1b7c39e80371812) (w 0xb546084c878db2 0x322607c8b4e9823 0xd12645cbe507c1 0x552646c2090416)) (q (w 0x2f64463446588ca 0x4ac1e38342991f 0x324e10782709923 0x19c421587bf0fcd) (w 0x14cc14d8027192b 0x19b4213894e992f 0x1eb4172494f8df2 0x326612682708f5b))))) (q (q (q (q (w 0x326e1e2823d0681 0x1df45c3823f0689 0x1ae264ec7a90f4a 0xb6c1f14c9f8d1e) (w 0x328e1c488469943 0x32962c9859b108d 0x9da653c5d30aa9 0x1a3c3154ca98446)) (q (w 0x2ffe3878bfe9957 0x1cb254dc12b1535 0x136422c4cad8706 0x32c606f8190995f) (w 0x16d62dc84950b69 0x2a2a2dcc08f10f9 0x45419b4cb383c6 0x32de27b85fe996b))) (q (q (w 0x117265cc0530171 0x45c0be4cbb89ae 0xe8c56d4cbd8112 0xcf256dc76712a2) (w 0x16ec29f433d8e0e 0x330633a873a997f 0x5ec08f8015012d 0x2cd257ccaf902ee)) (q (w 0x2c4a59ac70d0d1e 0x19dc35f4b13809e 0x33162e185409987 0x331e44286431119) (w 0x2ce420186ad17b5 0x2a72664ca9d0d2e 0x13bc2f24ccb8ec2 0x333e03e841a999b)))) (q (q (q (w 0x179a668c5c30bc1 0x16ec5454cd389e6 0x2d2c4a8840499ab 0x33662e1894a99af) (w 0x221a66dc13b1295 0x337e43e8cdd8c7e 0x5f25becc8716f9 0x1872643c177009a)) (q (w 0x1eec2154ce19632 0x3a44b84ce38ee6 0x339e2e185de99cb 0x33a633c822b0c31) (w 0x1792675c64d1119 0x1bfc5234ced8b86 0x33be3028618948f 0x1afa664cc271991))) (q (q (w 0x108c29c4cf18a16 0x162c2de85e099e7 0xe1c5f383e299eb 0x33e628585fe99ef) (w 0x15cc2994cfb8ac2 0x82c1a045738ae2 0x1c43ff4cfd8412 0x138c288846919ff)) (q (w 0x552680c40f0822 0x7140fa8cff99fe 0x1c41c387ac9a07 0xf840aa83dd04ae) (w 0x17f43b788ab039e 0x238c42f8d011a06 0x1ea43c8818084af 0xf8405d82db0382)))))) (q (q (q (q (q (w 0x7dc0aa87ff1156 0x210442f81c503ea 0x104c2088a8c8303 0x1eb632188d28f23) (w 0x1bd4682c0ff0a69 0x234a683c40f0826 0x83c33286750c22 0x103c3b587db0e82)) (q (w 0xd2c4d547db882a 0x10141b589d69357 0x7345d64d098816 0xbfc3ff806f1a17) (w 0x237415289509a1b 0x1c2432488d29a1f 0x4ac1a183070676 0x343420383bf1a1e))) (q (q (w 0x7dc0d789ab10f2 0x239c2c988cf0ede 0x3e442083a50fb6 0x323c29a858701d2) (w 0x103c20986f511c6 0x5423edcd071126 0x2f62686c0f903ba 0x542687c5930df6)) (q (w 0x165429c4d1181ee 0x167c5ec4d1381f2 0x1a5c3ab4d158df6 0x210451b88c69a2f) (w 0x15f44c08413075a 0x8b43444d1991ce 0xccc18a82a7081a 0x45c2064d1b866e)))) (q (q (q (w 0x1d0c3b58d1b021e 0x224c1a683a70e7e 0x15f42c184951a32 0x104c29a4d1991ce) (w 0x85443c4d1b881e 0x317c205861106a2 0x103c3a086650d12 0x1d8446e88d3082a)) (q (w 0xeb40d7840d014a 0x21040f78185030e 0x224c68d80e9020a 0x1bbc3828707118e) (w 0x15f424a88e71a32 0x346e68788c69a33 0x170c55d4d199a32 0x231c20889769a3b))) (q (q (w 0x158c690c8cb1a3f 0x233c0fe89891a47 0x34662bf857d1a32 0xcea692c1c7174d) (w 0xd4384868b15a2 0x6bc3d680a50066 0xe940fb8b11081a 0x3a407c8841030a)) (q (w 0x1bd43ed86a50a6a 0x160c24a840f0826 0x231a052c8c70afa 0x1bdc20784131a0a) (w 0x2084052889315a3 0x15842fb40a59a32 0x2b444104b118a16 0x239a682cd1915a3))))) (q (q (q (q (w 0x34144498d1b130e 0x29605288cf0afa 0xc7430886a90ce5 0xf74159829306e6) (w 0xf1c0eb8ab707c2 0x231c46988930a6a 0x104c37787050e0e 0x121c20a840f10be)) (q (w 0xc3c1ca46a991ce 0x7b44108d071922 0xdc43ff809b035e 0xf7414982d705c6) (w 0x10341e381d707c2 0x16540748841030a 0x231c37a8c8f0a6a 0x103c46d885f0826))) (q (q (w 0x9fc38c46ef8afa 0x34663ae873a9a0b 0x19d4693c64711a5 0x91417482709a53) (w 0x61c206828d0116 0x210446b8879030a 0x230c31c8649041e 0x323c69486110b2a)) (q (w 0x199433a867d11a6 0x238c46386f51a32 0x103c46e86a90dde 0x239c2be8583082a) (w 0x34ae31c88d68ddf 0x1cea696c6f5118d 0xdc44a14d2f8ebe 0x143432688c29a63)))) (q (q (q (w 0x15f469889a09a67 0x34d647386ef119e 0x1ffc2b18d330bf1 0x7140e781d31042) (w 0x15f42bf8d1f1196 0x34e628885fc9a6f 0x34dc4718d3b8ed2 0x34d40e281d30ffe)) (q (w 0x233c473857d0afe 0x158c2ac4d358dde 0x23641a188cb0242 0x22ac2c08d3d878e) (w 0x15fc68388210612 0x350632388c29a7f 0x224a6a1c50b1185 0x1b3c38388c71a7e))) (q (q (w 0x239c37788cf1a6a 0x2082377c0a51156 0x231c6838d359a7a 0x22ac2bf85810612) (w 0x34d269ec6cf014a 0x15844614d359922 0x232c159855904ae 0x1e4454d812b07c2)) (q (w 0x236c4108143039e 0x95e69a830f078e 0x10442b189771195 0x17e42858d409a7f) (w 0x61412b81f11a7e 0x15fc2c08d151082 0x238c46386cf0afa 0x224c38488d30c86))))))) (q (q (q (q (q (q (w 0x29445586ef1a7a 0x1ffc28888e284af 0xb641f081d31a6e 0x2bac3c7834f10f2) (w 0x14d469f81090bf2 0xc3c1848893118e 0x7c469a840d060e 0x52c5b58841030a)) (q (w 0x1446d885f0826 0x15fc2c0840f0016 0x161e386f10afa 0xe1c3d080bb1881) (w 0x301c5f281550382 0x217c24583e107ba 0x73c1e3800911b6 0x1441080bb8256))) (q (q (w 0x29445586ef02fe 0x1c3c465400584ae 0x233a002c0051a3e 0x1bbc00280a59a36) (w 0x1a6c223862a800b 0x89419942578e1a 0x1a3c3a842d9869e 0xdd442046ef8e1a)) (q (w 0x32406687a10336 0x1ffc059808d0f12 0x122c2f284e3017a 0xb4400488db10be) (w 0xadc05883dd0526 0xf1c1f0817f0386 0x16842f040b183ae 0xddc1ba86cd0dea)))) (q (q (q (w 0x1f343d08361061e 0x21e416f80b30f12 0x70c14982b70162 0x104c24583dd07c2) (w 0x105400488db10be 0xf1c0bf848d090e 0xb64469400983ae 0x238c170864310f2)) (q (w 0xacc68240b19856 0xc2451783730d9a 0x239c07480b11126 0x323c68785350b0e) (w 0xf741b88293118e 0xf1c0eb8d2d07c2 0x103c46d885f0826 0x22ac467848d082a))) (q (q (w 0x104c1b08bd28167 0x34a439d40bd882a 0xade2e68ac68387 0x4c1b0c0a712cd) (w 0x122e46e840d0316 0x2cbc2aa80df056e 0xade38785630b9e 0x7c40c580df165d)) (q (w 0x62a15bc563056e 0x2d5447145a183e2 0x17e43ff84fd03a6 0xf1c4b385cd0136) (w 0x106c2d0818b0916 0x2e5c2b182b70a52 0x231c37a840f0826 0x173427b85f8856f))))) (q (q (q (q (w 0x1e263888bfc8917 0x1e3e20984110a85 0x21c3e6c65110f1 0x19343b188e292cf) (w 0x2cc15b8d20958f 0x2f62059c0051156 0xade2c388c70dea 0x1d5a575c25f0c59)) (q (w 0x341634a8c418ba2 0x168407280df0ab1 0x232c2e7870f0bfe 0x4c2064d159a3e) (w 0x34de27e8d358032 0x34f608283810645 0x2ca69fc6f50612 0x161c5ec40b3856e))) (q (q (w 0x351e218847c9a8b 0x35126a4cd45118d 0x1c245664d458dea 0xd941d2818e9a97) (w 0x35364b388c2831f 0x31ca6a7c1ef0315 0x3546388844b0c0a 0x192446188d711a6)) (q (w 0x354e43c86510c82 0x34826aac3ad0e81 0x19444618d578aca 0x238c3b785fc9ab3) (w 0x184234864d09c6 0x7f409085bb02e6 0x232c2b485430a7e 0x230c20784130822)))) (q (q (q (w 0x356e17d8a0488d3 0x239c3d388e31082 0x233c687864d0b2a 0x355c46184690ac6) (w 0x231c647853501d2 0xd441ea840f0826 0x353a234cd5910f2 0x1e9e0bc817d01be)) (q (w 0x1e9a6abc09302f1 0x5f23d3c3510126 0x35662068d4f0112 0x21046aec595191d) (w 0x7f40f788cf1abf 0x35646a64d61918e 0x5dc0be80df081a 0x265638889949a9b))) (q (q (w 0x1cfa6acc5cf1311 0x21043b08705075a 0x233c6878a3711ce 0x232c38984131ab2) (w 0x192436688d31a3e 0xd4444988790612 0x10542098d4d069a 0xadc6b088c708d2)) (q (w 0x231c5cb80b3000a 0x34da059c40f0826 0x1b3c4c04d378a0e 0x342668483329a9b) (w 0x34241b283a50319 0x34b40594d5991ba 0x8941a583328167 0x1e446a988ca9ac7)))))) (q (q (q (q (q (w 0x2084199834b1acb 0x21e26b3c3a70166 0x10341118d698c92 0x35b61a58d689ad7) (w 0x234c6b580e3066e 0x238a6b5c3a70e0e 0x2f6c43c86750c9e 0xe9c6b38d6b1ac6)) (q (w 0x1e444654d678e0e 0x20841128d649ad7 0x190c4714d658166 0x21026b8c76f1adf) (w 0x35640e281f718b2 0x231c68788cf1ae2 0x234c32488790696 0x1405988211aca))) (q (q (w 0xcca6accd6711ce 0x3596469818f1ada 0x2926b6c63911a5 0x35b446b89950ac2) (w 0x349c4618d6b11ce 0x3966b280e501be 0x63c19d83130321 0x359c6ac80e50e12)) (q (w 0x63e0598821000a 0x38c19c834b1aa5 0x35640728709031e 0x2cc41080051ace) (w 0x1605988211ad6 0x3960748535118d 0x103c2098d2d000a 0x224c0598ad0800b)))) (q (q (q (w 0xeac39e4005800a 0xd0a0c7c7050e36 0x63a568c12b077e 0x5fc05d418f8d06) (w 0x350a693c8210177 0x1d8c2fe4d019a02 0x1405d88aa9a87 0x354e47380b31042)) (q (w 0x2f414986430ce5 0x217c1f083dd0c22 0x1bcc2438415081e 0x184638d89f8890f) (w 0xa3446982b1090d 0x8741e381cf044a 0xcdc19d8359041e 0x208446e83b30306))) (q (q (w 0x38c06d87271156 0x3e429a40e38e0e 0x103c20988c70dea 0x76c62c88c6890f) (w 0x2cc07188211082 0x38e00288ab1aa6 0x20842078d13118d 0x4ac4af88c68ce7)) (q (w 0x20840718893039e 0x1600288ab0166 0x161c42083b31341 0x1c1c29a8c8f01f2) (w 0x103c2098d071126 0x38e41088c70dea 0x18726accd530166 0x8b4218833b0dd2))))) (q (q (q (q (w 0x193432188c311a6 0x3a43838c2b11c6 0x323c2c384130a6a 0x1bd468988410766) (w 0x20846838893081e 0xe5614983949857 0x30ac4634d65817a 0x142068d59119e)) (q (w 0x17fa002c0b31aa6 0x135c2ad40b389fe 0xc245e14c2b8ab2 0x35663818ab29aa7) (w 0xf826b3c1d70bc1 0x237469b4d6d85be 0x173c45688ca9a6f 0x35ce0fb85fc9ae3))) (q (q (w 0x35d62aa805b0ab1 0x62a6bbc4530aad 0xf826bcc0150b5a 0x25626bdc3c703ae) (w 0x19d430c4d7d8706 0x360621b861c9aff 0x17ea6c1c0590ab5 0x1c40aa4d8583e2)) (q (w 0x1d4463d87549b0f 0x362617e86bc98f7 0x362e18486fd0645 0x363603d835104e9) (w 0x1d8468dcd1b11cd 0xaec1ca4d8f9156 0x70418783e107ba 0x217c54d8c91078e)))) (q (q (q (w 0x2f946b241c191b6 0x236c42f83e107ba 0x343468381c08577 0x7a40bf88c71a1e) (w 0x1b241a1417f9042 0x4ac0bf8d8e8383 0x2e5c0ba417f9042 0xe5637a840f0826)) (q (w 0x1f42ab857f1a9e 0x1934461844d0aca 0x5e25f2c141002a 0x1b321ffc17507fe) (w 0x10542098d0d8612 0x155c2dd80089a9f 0x1934461844d0aca 0x343c473875d11c6))) (q (q (w 0x238a004c8c70282 0x24455876517ca 0x347c465817f118e 0x1444ed4009800a) (w 0x11a44208175075a 0x35842c3859501d2 0x239c38d8bd90a6a 0x50420784131a1e)) (q (w 0x5fe46386f50e1e 0xe540bb807b06a5 0x3a400283b3033a 0x104c20786f50a6a) (w 0x234c22a8d2a93b7 0x261436787050ab6 0x261437189d8930b 0x161c002814113b6))))))))) (q (q (q (q (q (q (q (q (w 0x1cea4c2c6f517b2 0x238c694871b0d52 0x26142b288c30c9a 0x2f642c385951082) (w 0x231c37a8d0f11ce 0x24002817f1156 0x19cc420417f9a42 0x35244e5467382fe)) (q (w 0x231c37a8d071126 0x5fc410871b0ce6 0x3302004cd1b0012 0xd940c4417f8e0a) (w 0x224c38389a1002a 0x231c4208d45020a 0x231c37a8535119e 0x24002840f0826))) (q (q (w 0x17ec2b38d408ce7 0x1c14469853f0b76 0x7c42d684130822 0x1aa600488cf0ce6) (w 0x193438d81c311c5 0x16ec2fd85671186 0x233c20984110a7e 0x19cc0f885ad0d52)) (q (w 0x233c3af8009119e 0x91c58b41c38012 0x2082339c44f0c0a 0x62a0e1c1c30f22) (w 0x121c42046a98afe 0x26162c08b2e890f 0x233a4ecc4871041 0x35d2071c00901c6)))) (q (q (q (w 0x1d024edc6d90dc6 0x1d7c2fd4b1d963a 0x158c00a85a11af2 0x1db40fe85fa97b3) (w 0x173c4c28bd897cb 0x232c07185630282 0x2446780050386 0x158c0a0897281c7)) (q (w 0x26161718b848387 0x70c6904bd983a6 0x239c693857f0b02 0x330632688e28387) (w 0x224a68dc8c31a02 0x155c6b886a9022a 0x540a0844d02ea 0x1684690856700fa))) (q (q (w 0x5447380bb1042 0x2446780e30386 0x1e3c46546a9800a 0x231a3c7c1210282) (w 0x1ec3e64395872a 0x16843c783950f9b 0x348c05d8821002a 0x2ec41086a91186)) (q (w 0x1407188e70386 0x5d205dc009119e 0x70e207841301ca 0x1e3c0e18d4908d1) (w 0x70e3e681fd0de2 0x23a21cac57f13e9 0x1d9c4a985fb0a02 0x345427b801688d3))))) (q (q (q (q (w 0x1d9c1ca84690b56 0x230c2b381fd11ba 0xd3408f43958386 0x1e3c2d0c17b02ea) (w 0x230c03e8567072a 0x3c00a81fd0386 0xe560e381508387 0x231c09086a981f2)) (q (w 0x2ec45581c31042 0x2446780e311ce 0x35aa3c7c841000a 0x543c7818b133a) (w 0x2ec45581c31042 0x2446780e311ce 0x256c465478f800a 0x1e460e188210f22))) (q (q (w 0x11f23e6c5010bf1 0x5c4fac501085a 0x1eb429885870916 0x103c20988dd0fb6) (w 0x33ea68ac8e70de2 0x34544634d278b9e 0x15f42344d1583ee 0x208446e81451a2a)) (q (w 0x13402d81f70386 0x2ec455878f0f22 0x2446780e311ce 0x346c2fc4145800a) (w 0x33fa234c57d0afe 0x62c0e3846903fe 0x254a234c8c31082 0x11a40fb8d1b1a92)))) (q (q (q (w 0x1bc400a81450256 0x2ec45581c31042 0x2446780e311ce 0xe946b14145800a) (w 0x14d43d6889301d2 0x21e446387db1a0e 0x1bc420784130ca2 0x11a641088c311ce)) (q (w 0x11a43c7c5611ad5 0x70c0a289d91042 0x38c47380bb1156 0x160028009119e) (w 0x260fb83a50351 0xf7205dc12b1a05 0xdc4071c3c7039e 0x1405d81458352))) (q (q (w 0x104c072878f1186 0x121c6968d49081e 0x224c00488408177 0x341c2c380e901f2) (w 0x103c2098c8f0a6a 0x22ac0028009918e 0x208205dcd2d0176 0x25ba05dc0bb1a46)) (q (w 0x2782072c7050cea 0x17459b41c381d2 0x5a4206843704e6 0x19d4470810f022e) (w 0x89430c861d0976 0x7f40f88709069e 0x7c45b5884088d3 0x1ad2243c1fd1156)))))) (q (q (q (q (q (w 0x19d45108cf10586 0x121c47387690652 0x230a243c8dd0a16 0x121e43c84870ca2) (w 0x35b2234c0bb08d2 0x7d445587ff078e 0x54407c884103ee 0x1e3e0e288c70256)) (q (w 0x25541e38c030359 0x21040fb81f51156 0x4ac0a880e901f2 0x187446381c5000a) (w 0x21e411286190cf2 0x1c2423488210f1e 0x1e3e3b1860088d3 0x34da3c8c5cf0bf5))) (q (q (w 0x34043c747ad802e 0x13f42e587ac8fb7 0x237430085fb0a0e 0x11a605d84690ec6) (w 0x1ba409f810f01cd 0x113424147ad8dce 0x1eb63d6840d00fa 0x24c59b801708b9)) (q (w 0x1ad424385cb09ba 0x181446e86010bee 0x142c21887ad085a 0x11a430980050176) (w 0x135c2fc496f8ec6 0x24c3d6848708ba 0x11ec24280510112 0x1814002850b12de)))) (q (q (q (w 0x230a243c4690176 0x181446b84870c7e 0x2f40c0446988d2 0x4ac0718c11078e) (w 0x3e442081f50ffe 0x104c00485351156 0x1234207800b11b6 0x2e37a81c5000a)) (q (w 0x2ec23488210fb6 0x14a407340bd918e 0x60609f810f062a 0x11a62ae899d002d) (w 0x34aa243c5cf0bed 0x142c68f88cb189a 0x208400588c68f5b 0x1eb4285878f0126))) (q (q (w 0x35a405d80bd11a6 0x234c6a080bd11a6 0x34d205ec2b7017a 0x19d462747ad802e) (w 0x1eb646e87ac8fb7 0x35da4b7c2bf0d75 0x22446a499d8282 0x11344fa846891ab)) (q (w 0x3484234c07d0282 0xab434549d991ba 0x1212601c61b13eb 0x168c2c24c4f89ee) (w 0xf430e8c030dc2 0x17242068117045a 0x1c2400281810a4e 0x2f44ec8c4f0f5a))))) (q (q (q (q (w 0x1c343764c038176 0x1c7420683150a56 0x181430e8a1d045a 0x1eb42408c0308ba) (w 0x2764627870911ba 0x1212601c0bb017a 0x300e05d8c030a02 0x313e20681811a41)) (q (w 0x27640028c030862 0x2246274c038176 0x2ec00289d91806 0x22ac0a2884093b3) (w 0x2c29a800901f2 0x1bd4002840f0826 0x181430e40099a92 0x276400488208017))) (q (q (w 0x104c37a8b970dea 0x27ba004c8c7081e 0x26143ff41458b92 0x234c05e8d6e930b) (w 0x2f466040098012 0x2c32004c0091186 0x104c5cb40bd8e0a 0x231c44986f7081e)) (q (w 0x17ec6b888aa93b3 0x141c2d5878e961b 0xd445638b0c972f 0x19444b3887902fa) (w 0x142c28888c30156 0x2e5c3c781a90552 0x41442081f1034e 0x208464785350b0e)))) (q (q (q (w 0x1420784131a0e 0x276446388930dee 0x232a154c0bb0012 0x134429f87ad0b92) (w 0x17ec30085bb096e 0xf6a3c7c4130822 0x1ffc1718967878e 0x17242e687ac958f)) (q (w 0x17e42dd853f1196 0x104c2088ac71a66 0x12dc6b885f8961b 0x69c0d48371161a) (w 0x161c082884103e2 0x341c4108c8f0a6a 0x1bdc002840f0826 0x244ec88c71126))) (q (q (w 0xaa615488e30176 0x140d387670f1d 0x22ac05d800913b2 0x224c37b8d490552) (w 0x104c59f40bb8012 0x2ea3c7c6f7081e 0x22ac3c7884103ee 0x2444988c70552)) (q (w 0x172c39085848013 0x134426987568177 0x276604984828553 0x11f2586c71b0e85) (w 0x112c3194b3f8112 0xaac3454b978e22 0x313e2938d749807 0x2652660c3830641))))))) (q (q (q (q (q (q (w 0xecc05e4cff8a52 0x161c61d4d018e36 0x103c6898c8f1082 0x233c68788e70dea) (w 0x340e68388930012 0x231a68ac4f90d79 0x240524d039a06 0x14d42c38c18814b)) (q (w 0x21041d688c7191e 0x7140f481dd1156 0x239c002840f0826 0x306600488cf014a) (w 0x7cc43c8bdd0ffd 0xf1c15d4d1b9ac6 0x6a468d88ab0256 0x224c07488410766))) (q (q (w 0x341c29a8d130b0e 0x103c20988c7191e 0x233c05288e7000a 0xaee6968c190012) (w 0x35ba60cc5bb0bc9 0xaee15d88d31a06 0x1ada647c20f0c35 0x1f424c4d038d32)) (q (w 0x134436f848301ce 0x341e22285570ab6 0x346e0a0813f0819 0x156c073844d0819) (w 0xaec41080051a36 0x348e34a86bc9a43 0x1552694c07d0819 0x4540d44d2b88b2)))) (q (q (q (w 0x91c1394d3383de 0x29605288e69a6b 0x1612473c5930a61 0x13e43d685270ba6) (w 0x19ec0498565189a 0x190c32388e31186 0x18e4389887911ae 0x105420986cd0c92)) (q (w 0xadc15d8821000a 0x1bcc68f88cb014a 0x75c1ee4c4d8612 0x1a5c3a983bf1a6f) (w 0x21041d683b51156 0x1d0446383711ab2 0x237438d870f0eba 0x29415b8009119e))) (q (q (w 0x35061848d1f1196 0x7144a14c4d989a 0xadc00281a91a8b 0x31366268d6e9a93) (w 0x7141e380b107c1 0x141d981150352 0x29415b82bb1042 0x233a058cc4d1126)) (q (w 0x22aa6acc0091aba 0x141d980b11a66 0x29415b82bb1042 0x231c6af8c4d1126) (w 0x2446788d30de6 0x356461d88408013 0x238c05282b7118e 0x2c46a088928163))))) (q (q (q (q (w 0x29400488e30cea 0x2b1c04d8d208163 0x69c30e86db0dd2 0xdc41908d45041e) (w 0x1e3c4208309000a 0x231c207853501d2 0x230c15d88210aca 0x29438280b10c9a)) (q (w 0xadc68f88cb0012 0x9fa467c4131a5a 0xdfc3ff87191822 0x35240e281ed06e6) (w 0x236c42f88cf0352 0x353c3938005091a 0x14d4074878f1082 0xaec41088c7081e))) (q (q (w 0x104c69682b7014a 0x35841d681a8891b 0x14d4074848d1156 0x103c209878f1082) (w 0xaec41088c7000a 0x123615b80a51a5a 0xe9c6998d591081 0xaec41088c7000a)) (q (w 0x1c6615b80a51a5a 0x6a40e281ed1309 0x356442083b3022a 0x123444987191156) (w 0xaec41088c7000a 0xadc0528d2d0162 0x1eb42e98972856f 0x346c29a80e91a0e)))) (q (q (q (w 0x104c15b8431085a 0x15944638005081e 0x193446182bb1042 0x232c0048d2d0162) (w 0x31d42ab40059a3e 0x103461687ad00fa 0x2374218842d1a36 0x193446185650012)) (q (w 0xaec4108d2d0162 0x232c00285270a52 0x22469442b79a3e 0x1a043d684450902) (w 0x14a429382b70c2e 0x230c2b280050dce 0x1c1469680b10c9a 0x29468f88cb0012))) (q (q (w 0x1562002c2bb1042 0x1562004c5270ba6 0x7ac5aa40a58a4e 0xade28584848163) (w 0x17fa15dc07d02f5 0x1c144c8448d83f6 0x1e3e3b483288e33 0x1c1438d86751a31)) (q (w 0x1ffe04984848f5b 0x2086017803902f1 0x2cba420c3630e81 0x43c19c485f8a52) (w 0x5ea467c709044a 0x236e2b388d38126 0x30824c2c5cf0ea1 0xa9411749918ba2)))))) (q (q (q (q (q (w 0x30860c1836e958f 0x10e261dc38307b9 0x313623d8c770976 0x1d8c24884fd1905) (w 0x320e4b4834498eb 0x5c00980190fd5 0x45c3f54d07920e 0x11546404d19821e)) (q (w 0x320638885570ab2 0x346e08681130fd5 0x348611283130669 0x1ada4d3c2e7134d) (w 0x1d041da869305d2 0x91417482749a53 0x350628e85429a5b 0x121426c805108b9))) (q (q (w 0x1c343154d4988f6 0x18bc38884569a9f 0x1c34319462f8c5a 0x8ba6acc68f0c67) (w 0x41c3bf4d5d8076 0x164c53b4d5f81ea 0x5c00c88229ac3 0x5126b2c8330026)) (q (w 0x5a0a2c5a30a4e 0x24d26b4c4f70a02 0xd0a6b5c63f0c9a 0x35c60998d6f92d2) (w 0x1cec15583630519 0x3fc4844d778e7e 0xccc0d1840a9af3 0x24ec0098c6a8347)))) (q (q (q (w 0x363e0e38d1098d7 0x329a468c8d10645 0x1792653c70f0a4e 0x15026c8c4f103aa) (w 0x15a26c9c51d025a 0x36560b98177011e 0x1a8a6cbc2990e65 0xc826ccc2cf09be)) (q (w 0x150a6cbc38b1b2e 0x366e09e83450096 0x33026cec4c90885 0x367e37e82070416) (w 0x1ec0438acd0fad 0x368627180c8959b 0x1f5a6d1c1c907b9 0x5426d2c10f022e))) (q (q (w 0x3e45854da783b6 0x1d6c2dd85409b53 0x36b628586b89b57 0x31ca6d7c60517fd) (w 0x35444354db18e22 0x1904324886310da 0x25126a8c8590ca2 0x1bac19c4db386e2)) (q (w 0x36de09d83449b6b 0x219c6dcc20b0412 0x16a4344873c9b77 0x5c00c87d69b7b) (w 0x8ac5154dbf8026 0x82c1048c1e9b83 0x2a726e2c8191b87 0x33f26e3c68f0e1a))))) (q (q (q (q (w 0x1bd44b84dc9878e 0x1bb4313855e9b97 0x2ff63028bfc8c4f 0x21b2310c2c30c41) (w 0x12ec21b4dcd8c82 0x13c42cd85e69b9f 0x374e2c989709ba3 0x29ca6eac70d0ea9)) (q (w 0x8945668273048a 0x191c435870905b2 0x372442e834d10de 0x11546d2844b10c6) (w 0x2b326ebc4551aa2 0x9dc1238acd9b4a 0xbec5928709044a 0x1934323887110d6))) (q (q (w 0x21741a6865110b2 0x21a2592cdd71b92 0x7140fe88391516 0x22465e899f10ca) (w 0x50409f85bb0fae 0x218c2b289950aaa 0xd343888dd7164a 0x5a592cdc910ba)) (q (w 0x155c4ea8dd789ba 0xcdc6d2814100fa 0x18ac31882c914e6 0x21741a6871110de) (w 0x1b9c37586d51b92 0x112c2b28b250a4e 0xce41238da49bb3 0x216417d822504de)))) (q (q (q (w 0x21ac326865110e2 0x1bac6ec88630c8e 0x21741a68b250daa 0x179a592cdc51b92) (w 0x9146284da589e2 0x3766090855e98a3 0x31ca592cb251b75 0xe5c6904dbb8e1a)) (q (w 0x2b326edc34b0e12 0x21741a5870900f6 0x18f44364acd9b92 0x9dc5668dc49bbb) (w 0xd2c1128ddb134e 0x2b366e4885d10de 0x21b4566864110b1 0x25445764acd964a))) (q (q (w 0x2bb666b8b4b14e6 0x21b4566863910d5 0x7446684acd964a 0x2b346cf885a964b) (w 0x334634a8d149697 0x335e123844f0c61 0xc9a68ac4b50c2d 0x81c105838d020a)) (q (w 0xc9e566885b0dfa 0x216a6cfca8f1031 0x2a52547cacd151e 0x159c4d64ddf8b0e) (w 0x130c1568688935b 0x1d040d787051bc3 0x2b062b38ac09bc7 0x5dc0b980930ad1)))))))) (q (q (q (q (q (q (q (w 0x81c10583249bcb 0x100a6f3cacd10b6 0x16b439f4de986e2 0x37b634b8b389bd7) (w 0x18026f7c09302e9 0x138c2f24df189a2 0x37d615086889be7 0x12026fbc1e907c5)) (q (w 0x1446a84df98876 0x156c0bb817506a2 0x5f26a8cdb910ce 0x32326fdc351010e) (w 0x7bc6a88dfd8242 0x41441c8dc910ba 0x81c105832501d2 0x1b3c566885b0dee))) (q (q (w 0x36fa6a8c8650daa 0x2242404dbf90de 0x4fc67f4dc98862 0x27542938dd699ff) (w 0x50458989950aae 0x18ac6e48cff0fae 0x21bc38886050896 0x37743ebcdb910ce)) (q (w 0x375e09083449b93 0x37266e4864310d5 0x37246eec64d10c5 0x1f5c4314dc990e2) (w 0x1f5e324865110d6 0xc826ffc0e913a1 0x36fc33d899906e2 0x81c10585d50ba6)))) (q (q (q (w 0x216c37b8db910ce 0x2f846e48d51159a 0x36e44338cfd077e 0xec21b4be19b92) (w 0x186430b85af1aa3 0x36fe37087050e82 0x36e443385651bb9 0x2f26e4c87117c2)) (q (w 0x20e419083711b7e 0x372433a8de7020a 0x2194431864710d6 0x81c1058be10aca) (w 0x216c37b8db910ce 0x3fc432486b959a 0x37125f0c6f71bce 0x141c35f486b90d6))) (q (q (w 0x15944ca4dbf8cf6 0x2c762d48b1c9b93 0x37760fd85110bfd 0x21ca5f0cbe11031) (w 0x379e5a5886b90d6 0xbec20383bf19f9 0x2162700cde710ba 0x101c7008b351b9a)) (q (w 0x33f419083bf06e2 0x1bdc103886f0416 0x379c42e8acd10b6 0x20e4193886490df) (w 0x2174435886f03de 0x2b3442d8be11bce 0x33f45938320864f 0x216c37b82070416))))) (q (q (q (q (w 0x2162437c1ef159a 0x20e443783510c9e 0x216c1938871156a 0x379c42e820b159a) (w 0x2b3442d8d9f10d6 0x2d2c42e420b90ca 0x21745a58872864f 0x1d7432688709073)) (q (w 0x6d467e486b8416 0x1d94193486f991a 0x21bc2f384ef10e2 0x82c43988690b26) (w 0x158c432886b064f 0x36e44338dc31032 0x218c2b28be090d3 0x216c6dc886710d2))) (q (q (w 0x2adc42e4867959a 0x216c10582090ec2 0x1d9c41c4209959a 0xffa41cc20b0ebe) (w 0xc9c42e88630126 0x37f443387271696 0x27440748a8f1032 0x216c1058839040e)) (q (w 0x8244394207959a 0x21b2103c865040e 0x216443386410fae 0x832103cdc5040e) (w 0x130c4fa4209882a 0x63e3b0818e8417 0x33fa106c75d1b8d 0x159c46243278aca)))) (q (q (q (w 0x10563b18b6487ff 0x1f6a245c5610915 0x159c46a47d78e0a 0x20663ae8d008fb7) (w 0x348241cc3a51a65 0xd3c46748598e12 0xeee38d83ba90b7 0x304242ec59d129d)) (q (w 0x1594234486383a6 0x219624e8c7488d3 0x286a301c7610c05 0x1c0c5bf4867801e) (w 0x21ae37d8a7690d3 0x29d2436c70d1895 0x1c3c63e46c38d86 0x21c63678b7c90df))) (q (q (w 0x309a439c76515d9 0xe940d148c58eca 0x233e3838c528347 0x189a46ac6fb185d) (w 0x1c3460746278e22 0x27d63b28cc8929f 0x219a42dc31510b5 0x1bdc53e486780fe)) (q (w 0x21b624b886c9437 0x27d246ac59d11a9 0xe463849f58e0e 0x19244934a778902) (w 0x18e44064a7d8c82 0x8544e84a8f9016 0x3c00a8c66959b 0x16242c8848e95db)))))) (q (q (q (q (q (w 0x2d9600c8bea9697 0x20925becb0319bd 0x6ba039cadd00e6 0x1d4256ec7411bc2) (w 0x1b44367869b0ba2 0x2f8637b832296ff 0x2fae08381030721 0x338a10cc2190649)) (q (w 0x1d7c50b4c0f840e 0x309e3b18d389823 0x30be38e85a71395 0x1d023f3c7d10fcd) (w 0x12e46a84c4b8976 0x17f4285856a98a7 0xd7c1a04c678bf6 0x4cc0a94c7586ba))) (q (q (w 0x30364958c0c98fb 0xec633e83b10e81 0x32362d185a91819 0x1a5c1558d771681) (w 0x19ec60685cb142e 0x264464689a10e76 0x3772646c71b1256 0x32d2664c5cf0ac6)) (q (w 0x49c2a04cb5869e 0x1c3c293855e99bf 0x123c2c7853099c7 0x33f6103877f181e) (w 0x33fe09b83110689 0x29762ce8a5d0a61 0x81c3b9878b0211 0x34861a78de49a03)))) (q (q (q (w 0x34ce09f810f02ed 0x9b269cc1331905 0x191c47c4d9f8592 0x18ca6dccb59125a) (w 0x317448c4dc38d3a 0x7543fb4c5d9092 0x13c447c4dc58396 0x37c42fd4dc789e6)) (q (w 0x4dc09e8d009b9b 0x1d0a6f8c1331bcf 0x173c2af4dfd8b5a 0x16ac2fe4e018e1e) (w 0x172c61f4e038a0e 0x26340fe85fb15de 0x3816476890d0ec2 0x155a650c1e51941))) (q (q (w 0x155a703c05900ba 0x2b62028c04d00a2 0x1502704c7110896 0x110a2e3c12d0b8e) (w 0xc2c4ab4e0b8f8e 0x142427f801292af 0x2724341873a9c1b 0x38460e781549c1f)) (q (w 0x12a42f04e13825a 0x81c3b944a98bca 0x36103800c8ee7 0x1dfa50cc2071431) (w 0x81c3bc477f840e 0x1df6103877c8ef3 0x1eaa3d4c2070f51 0x81c3d247ab840e))))) (q (q (q (q (w 0x1dde10387768f4b 0x9fa3d0c2070f41 0x81c5e4427f840e 0x26de10389b69793) (w 0x3aa032c20700c9 0x81c5c340eb840e 0x32761038c9c970f 0x357a468c20711a1)) (q (w 0x15dc2eb4207840e 0x385627289b69abf 0x385e3be879d0481 0x26da70cc77d0f51) (w 0x220270dc7a305b6 0x9b270ec90f042a 0x81c2474e1f846a 0x1dc3b987829c43))) (q (q (w 0x86c3be87948f07 0x4c00b887a9c47 0x1ad2712c9210032 0x123a713c67b0a06) (w 0xc544114e298efe 0x2b92715c3350056 0x265c4de4ae595be 0x20ba716c3d51036)) (q (w 0x8347168e2f8c76 0xe9c3b08833118a 0x15dc6b24e2d905a 0x1c346658a6d0d36) (w 0x2f6c4c384bf0ec2 0x38b2718c3a70e0e 0xe9c38d8761017a 0x38ce0f984069c5b)))) (q (q (q (w 0x38b471ac63d1069 0x209a718ce31105e 0x38de09d85c31296 0x1c1c36f8ab90675) (w 0x17446b24e398a3a 0x209c71c85a3142e 0x161c3b08e371056 0x2f6c1538987097e)) (q (w 0x20b437983a70e0e 0x20cc7188951031e 0x15dc2ea8d649c73 0x20a271dc70f142e) (w 0x12fc3b08e3b1c72 0xe9c3838bdb130e 0xe9c67283329c73 0x265a672c8270b0e))) (q (q (w 0x20bc3798ce50c76 0x12fc1ea8d650d36 0x1c1c5ed82a7130e 0x25440c7882d074e) (w 0x33967188e391066 0x33942d18e371055 0x36842f34ce5930e 0x2bb424d80b91c56)) (q (w 0x2bfc41582030b66 0x714375831518fe 0x102c19a81a30666 0x12fc2c3871b0ec2) (w 0x20a415683d1130e 0x38e43a5874f19ca 0x1c1c5ed82a1054e 0x25440c78e2d074e))))))) (q (q (q (q (q (q (w 0x157a0d1c8331c62 0x1fd422580cb1972 0x138c27784f3104a 0x20ac40b81cb0bce) (w 0x168c2938c2f10de 0x32e41a85870936 0x32c6b2869b1c5d 0x20a40d1899707de)) (q (w 0x38e43a5874f19ca 0x63c15082ad105a 0x38b4718895107a2 0xe9c4c38bdb097e) (w 0x1d841ea88330e0e 0x68e1df896c8197 0x312a3a5c1cb1515 0x1c742d9474f8972))) (q (q (w 0x332a576c73d0e82 0xb41374aff9bda 0x3dc4234c4b84ea 0xaac0d74c7f81fe) (w 0x298c3194cb9855a 0x504028817499cb 0x381c028898e9b43 0x11642ab498f8282)) (q (w 0x947114ded9902 0x312703c3210646 0x388e04082eb013a 0x2582715c34d1979) (w 0x11543184e2d839e 0x2822717c711048e 0x3446804a098aca 0x17042de87ca9c63)))) (q (q (q (w 0x167c0828aa89c6f 0x38ee15680ac9c73 0x38a269ec7031a79 0xe40be4e3d8842) (w 0x359a71fc437005e 0x8d457b4e418b26 0x390e099834295ef 0x193449d4e458612)) (q (w 0x392644582fb1c8f 0x197c3c489711229 0x18d2725c6f70cc2 0xbec4454e4d8496) (w 0x190c3248e4f9276 0x37c05581a49ca3 0x5f40bb87b9011e 0x20cc4298af5190e))) (q (q (w 0xa1407480ff020a 0x8d41a44c87892e 0x18b448a813b0612 0x161c2fd874d0b9e) (w 0xefc330865f1c96 0x191c47b8c8707e6 0xd261f683f107ce 0xfcc2868bbf0c01)) (q (w 0xfc41f38c870dee 0x142c35a474d87da 0x18b2725c65d0cbe 0x186c30b825f0d9e) (w 0x392c1828535083e 0x1e2448a851d0e9a 0xa2432f8285190e 0xfc41f686610cba))))) (q (q (q (q (w 0x24ac37b83e707e6 0x5dc41943058692 0x252c07480ff0242 0x173c61f43499b96) (w 0x17fc2c385bb0692 0x127424b85170c02 0x354430c43498942 0x1944445474d8c2e)) (q (w 0xfc41f6834905f6 0xd261f9830511ee 0x198432e84970e99 0x392e11a86348e9b) (w 0xbe417f8b491115 0x3922182c3050692 0x392647b83498ca2 0x24fa729c5930a65))) (q (q (w 0x19742c385930e82 0x1e246e589149cab 0x38947248c871caa 0x127424b865f060a) (w 0xfc41f686610942 0xc1648383e707e6 0x18ac12f846d0c35 0x198432e865f0c5a)) (q (w 0x97c2368632990f 0x321c36786190c2e 0x321e330865d0cbe 0x11c430b86cf0c55) (w 0x193c49d86b508ea 0xd2447b8c871116 0x197432f8e511256 0xc161f983050cc2)))) (q (q (q (w 0x2baa1a4c235145d 0x18aa23ac6610cbe 0x197c575c62d00ba 0x3743dc4c878cc2) (w 0x198c01b83370dda 0x394460640dd8cc2 0x128418288a50e12 0x321c06e849d092e)) (q (w 0xc1445283ed07ce 0x1f2c3e1844281bb 0x37638680dc8f87 0x197c22a89b10c69) (w 0x336c48a49b18cc2 0xefc63085bb1362 0x1b7c1f98307120e 0x153c72643f381ba))) (q (q (w 0xccc0b9817d08ea 0x1984144865f022e 0x2b446b2454f8056 0x128424e84970a9e) (w 0x1ee41f383070dbe 0x229406e831507e6 0x153e1f683f1060a 0xccc23a824b0c59)) (q (w 0x24547218833022e 0xc541f987b90a9e 0x229406e86df060e 0x1984144865f060a) (w 0x3761f383ed077e 0xd02182c5bb19b5 0x25aa1f3c3090476 0x3640be43f38242)))))) (q (q (q (q (q (w 0x7542f3447582f6 0x26c621e89768a9f 0x318631e86411c9d 0x390e11d812b068d) (w 0x24ca726c1cd174d 0x179a06ec0dd18c2 0x7340aa4e4f8b2a 0x395607f81529ca3)) (q (w 0x395e2f38593120d 0x382a72cc70d0ea5 0x35044834e0b8efe 0x321e643824a9cb7) (w 0x39761a286cb1519 0x18ac21d81331cb5 0x197c3308789122a 0x397e3c488f69cb7))) (q (q (w 0x398630c8d5d0c2d 0x241a643cc870c59 0x1c346654e638a3a 0x8d41848db69ccb) (w 0x39a609b85409ccf 0x1d4c3ad87670bad 0x127432f86630e1a 0x318449980dd0942)) (q (w 0x3742258e4881bb 0x25da06ecc611266 0x197c6a74e498876 0x31844998e6b8cc2) (w 0x16457440dd81ba 0x14443b186b495d3 0x14fa630c65d0cbe 0x1c346434e6d9cc6)))) (q (q (q (w 0x321e14486610cbe 0x1d6a737c4cb1c51 0xb44331870d139e 0x75c06e88bd0cbe) (w 0x39c649080dd117a 0xa24495899b0c31 0x266e330865d0516 0x214c08c81110f71)) (q (w 0xf6c1b883890666 0x30443ad893f077e 0xb4432f86630e1a 0x91c73880dd117a) (w 0x321e643825f04c6 0x2ea60998ba91519 0x198432f8c871641 0x18b43678dfc9643))) (q (q (w 0xe0411a893f10a6 0xf6c51783710706 0x198432e865f0cc6 0x321e06e88bd05a2) (w 0x198c1df870d0eb5 0x321c4524dfd8cbe 0x2c866fe8e711642 0x321e21d85bb1cd9)) (q (w 0x39b622a89151642 0xb442e78d7b1241 0x115c06e88bd1642 0x2452736c49d1cda) (w 0x39b4590844b190e 0x18e44cd4b219cd6 0x2c863678b211266 0x321e06e88ad1179))))) (q (q (q (q (w 0x2292735c5870a61 0x1c3c48a8b21190e 0x198c2e7875a9643 0x321e0eb89210cbe) (w 0x266e49587091335 0x198c1e9813b1b55 0x37414582890cbe 0x39b60e783e09b57)) (q (w 0x23626d5ce631b55 0x36ac48a4e63860e 0xf4c6434dab9642 0xf1c1f0828b0512) (w 0x2c8406e88bd05a2 0x1c3c4c2428b9b56 0x1eaa4c2c65f0cc6 0x9ca590c37306fe))) (q (q (w 0x34aa643c0870446 0xe1c4db4dab9aea 0x24841688d7a9ce3 0xa2c180830318c2) (w 0x37445e8289050a 0xa1608687b881bb 0xa2e38a858f0e55 0x364a180c3831435)) (q (w 0x1b7c19a43038b76 0x1746c14c618d9e 0x39ce28d85329b07 0x1ada73ac05708b1) (w 0x197432f8e778eca 0x3b464e4e7981ba 0x39f64cd888a9cf7 0x39e649d8e791179)))) (q (q (q (w 0x197c35c84e31cad 0x7a449d80dd0cba 0x21a272bc8331cf2 0x305273cc0ff0846) (w 0x1d8c4904e7f8b1e 0x1ada72bc93b1cae 0x24ec32e865f01ba 0x1d7449d4e579cae)) (q (w 0x24ec72b86b7127e 0x395e06e865d0cbe 0x1de2740c50d0bf1 0x1d0a741c7a50472) (w 0xb841ed4e858e0a 0x395c327888a9d0f 0x3a2e0e88c349d13 0x49e09381310efd))) (q (q (w 0x3a361c382dd07b5 0x197c31e87891265 0x107c4f04e8f8cc2 0x3a4e0f48c3a9d23) (w 0x2e9a74ac5910bcd 0x10c72e4e9781fe 0x15aa74cc133008a 0x3a6e2fe85fb0a1a)) (q (w 0x123c3c381cd00ed 0x9043d087988f0f 0x278436787809d3b 0x245448380ff1cb6) (w 0x266c47b88a51d1e 0x190c32689331256 0x20cc330865d0c7a 0x29723c0ce571d12)))))))))) (q (q (q (w 0x3552419c6f10a3a 0x186a6aac76d0b5a 0x8d41a3446f88de 0x396e0e983dc9caf) (w 0x39f632886471cf9 0x18fc49d8dad11ed 0x37432e865f0c7a 0x25dc4834dad9242)) (q (w 0x24cc3308d4f0876 0x23da4bbc65f1b5a 0x26143c487631c8e 0x36b44998977122a) (w 0x2486330865f1242 0x143c2f281eb1021 0x34824bbc92109c6 0x197c5fd4985822a))) (q (q (w 0x23625fdc0dd0cba 0x36b62e1813b12d2 0x336262dc59718b5 0x4ec6414cd98276) (w 0x28bc12883209907 0x10da128c30907b6 0x15946ab4e47805e 0x7ac50488109aaf)) (q (w 0x3a264908781038a 0x156a74fc3c707cd 0xf1c4b54ea18e1e 0x3a1449f4ea38242) (w 0x198c42985b3071a 0x176432e84a1092e 0x250c3711242 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,1108005919353659542),(5,1099005318040944804),(6,1769950938648330244),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,846777897163235461),(27,9002857885867424759941),(40,999917878961578119),(50,14647097636780345917465),(57,900803498021822473),(66,7969916788280344584325),(82,9076798003793396162710),(87,1067447680156934276),(88,508960088569397265),(89,77379554490087314904318097),(93,1013430877135978650),(94,9445872513900143747260),(101,1139516820744765464),(110,1925297),(113,4362567705),(114,1153060609002873052),(117,168797668150216573936684183442075429158916),(147,15089828501747556081668),(162,1139534415481462938),(163,85772108734599),(191,9445872513900143747292),(192,968373436022988947),(199,139103590424749),(209,12818505781),(224,8254898198),(225,81919455436868),(259,15089819494550180372486),(260,224307217989731),(261,138554573168781),(262,139104396042430),(268,4280099517803394138117),(269,10773348923201055662084),(288,10847144907794660253702),(296,4279937393165282484265),(297,225202523840102409),(299,127008761307337),(319,1806001728584532012),(322,8670676863907626270852),(325,563013732344225877),(340,140751515803838),(347,8892344072204908527752),(349,65289410679057909309161607),(355,13825794191),(364,8449455562006065258644),(373,1053948428160475281),(384,68723839246356),(385,122601385664537),(386,14965989461),(396,12081062043),(399,32988905898004),(403,1040449724912705683),(404,9445872508951536042172),(409,846777897163456660),(414,77380587377133459514589332),(420,11207688245),(432,544759511306622050728527675525),(438,9002880402216092672153),(446,563013731270221853),(458,15944596504596),(471,1053946228801650845),(472,9445872508950931742893),(474,1139539361270186141),(477,9261130317297867784340),(495,851216067862069280),(499,56629010014249),(505,10133946421),(511,8892371098750474723463),(518,80273342496835),(522,1085491220020134095),(523,108311694327940),(524,109411205955716),(525,116008275722372),(526,124804368744580),(533,11953940561512800755716),(538,125358017413317),(539,112163609419908),(540,125358017388676),(545,12027736546106405347334),(555,963883583378350214),(556,1035941177416278150),(557,1035945575462789254),(558,1035945575865442438),(562,2988701341748555882518),(564,70730610069669692843434119),(567,8707894637619850805385),(570,7969822190145161552008),(579,9445746396616225120464),(581,8302025743298712903840),(582,77379554490087314971369617),(583,15053020595190753755202),(585,112709740839044),(588,113809252466820),(591,120406322233476),(592,1058471816982929461),(593,9445872477612233072813),(596,53332622811168),(668,50583239688212),(679,53332488618001),(683,999917878962077846),(686,1013428127551529110),(697,522469789684899860),(720,4381478367606713826228097866858628),(730,138553499295900),(732,6198795139233184546856),(739,50033618206745),(753,3579091739247529664529),(769,76473192036146037067686053),(771,15436906723),(776,1153060607928737949),(781,129757741613220),(784,1040429932092973222),(787,5071206587893929989214439466221718),(788,75566940564452161588019367),(791,71939609680759268614389894),(793,130857387475110),(824,13429734148748914294828),(825,1040457421494231175),(834,9003042556543501705380),(836,1080994217999302828),(837,1135039063399170220),(838,1135037413527748780),(849,1080995317645164718),(852,46731190542358),(865,68725651431484),(887,1153058959735447774),(908,1139543212245663940),(914,74357940935341590908985522),(928,1153060608667254972),(930,53332152991769),(933,53332622876701),(934,134156191047880),(935,1153060606586691772),(939,140753462083774),(940,125355601207437),(953,1751936540138848260),(954,4280081520999218257940),(955,1751958533056086060),(956,1787965337157812228),(957,4612100396326377136148),(958,1823994134176776196),(959,1842008532686258180),(960,1925272),(961,178283314408939000453610389508),(963,1182062010135729164664361580079936821027454980),(964,1071983720075550921),(966,3252501),(967,9335137994716412084412),(968,9445746396616225120416),(971,3186983),(973,3252519),(975,3350823),(976,1769972931565568044),(977,2271892346101135253292025345753104),(978,1783483730447679532),(979,539807146539145395109910225044),(980,1819512527466643500),(981,1842030525603495980),(982,139104396026076),(984,117268165960611931365933084),(987,3350845),(988,129202415255684),(990,3252549),(991,3318085),(993,2150187984958800258232302042628102),(994,3318087),(996,14942340130748496445506),(997,14610298737421724516418),(998,68010268698602297154412704),(999,3252585),(1000,3318097),(1001,1139545961830138078),(1003,9445872508951535780027),(1004,80273342496875),(1005,8892362091551219982469),(1006,756685010740740136),(1007,1026900988382969956),(1008,900800198816596040),(1011,2990417),(1013,80273342496852),(1014,864771401797632064),(1015,1134987379439861884),(1016,1080944183911415920),(1017,963850593599782998),(1023,7969930299079092674713),(1024,657604719426961424),(1036,1139543212245295261),(1040,7969880750134456926341),(1041,684627416702812184),(1049,563017029469773901),(1052,8117436686676624883865),(1056,9445872506202152755387),(1057,76473192198282221259759776),(1068,8449455565305607004329),(1069,1031423831812808851),(1070,68726255427661),(1071,1013428677843796115),(1072,1035908187637710950),(1073,4362461201),(1074,1135039612551176399),(1075,69823878703367138647023751),(1076,382843355748802580),(1077,563000536661000252),(1078,132506654974145),(1079,77380587588827933520355534),(1080,633901773785923822537653264552),(1081,8892384591956030169248),(1085,1008886589873487968),(1098,810728206269186100),(1110,5839003701),(1122,9335137997463043432629),(1124,1134992872366907445),(1126,15302459433),(1127,633901773896662859063968047278),(1128,19275956037725488262696618093675855876),(1129,65289410679062857581273238),(1130,68725181653069),(1132,5839003698),(1133,68009493773195773224362134),(1135,42540427911503349861769561325069213852),(1136,5111763976437244051550882002862228),(1138,9445818464106740195533),(1139,4612208489316181753924),(1140,1053966022829768839),(1168,1925216),(1185,4362567712),(1186,4362567709),(1187,463924093772251215),(1188,6936804533563372576901),(1189,51682885672982),(1190,6383316631413488566420),(1191,76171551048213166906933438),(1192,128655814025388),(1193,8302025743848535761056),(1194,108313439240333),(1195,4280027464058251157529),(1196,46733271146521),(1197,1013428127148458119),(1198,972895731106570438),(1199,382835107532316694),(1200,47830903496724),(1201,140753462083795),(1202,102265387180181),(1203,4362567728),(1204,51682885394454),(1205,4161183766),(1206,5838979125),(1207,77380144857966262831538351),(1208,522468140149022740),(1209,999917878962176150),(1210,5839142982),(1211,8892389104352890699841),(1212,4279914870218672021529),(1213,8744567407048492089396),(1214,1067421288924741716),(1215,833265447134036008),(1216,1139544860908855484),(1217,51682885673030),(1218,554661821809682296807005298838),(1219,139102986444981),(1220,8302034753247350628512),(1221,977365238222061640),(1222,977365238222078024),(1223,67103352950436192794558599),(1224,9445872511701120458959),(1225,9076838540038265970854),(1226,8523368657784919367830),(1227,833265441161150488),(1228,1153060609204256956),(1229,129204764352612),(1230,8191327264457945718919),(1231,7969862734086948462728),(1232,1139544861244620988),(1233,125359358795872),(1234,9113790554088039424148),(1235,1053948428160475305),(1236,6825997952931338715164),(1237,77380144655277889508679840),(1238,77380144799410671112683673),(1239,46732801245209),(1240,56630687998025),(1241,833250047998459944),(1242,139104663273524),(1243,262470492037476332793191841836),(1244,1085498917540806828),(1245,9002857885867424587923),(1246,77380144655278989490192553),(1247,968384434159108228),(1248,1153054011597127855),(1249,9445872508951535681711),(1250,9445872513898734166197),(1251,7342632896587577229447),(1252,633901773896676373164203933900),(1253,9445872513898734067869),(1254,633901773675270397285614624942),(1255,105007722922016),(1256,3557064724),(1257,689132662241525788),(1258,972890232944377992),(1259,1053947328648847525),(1260,7969930299079226892441),(1261,1130525566757953671),(1262,9445872508950931939516),(1263,9445872508949925167261),(1264,47834460618772),(1265,131956697399320),(1266,6641553030194527731764),(1267,725163659089313856),(1268,7895931627206777421888),(1269,8892199939422498881672),(1270,725165861937872960),(1271,9335052421375286984858),(1272,77380587521269540660576461),(1273,522464290582978580),(1274,76473634974205726409818293),(1275,8523301086745796616327),(1276,9445872513899069612189),(1277,633896030576569881606447734944),(1278,9224371956933029240979),(1279,869294245496037512),(1280,1139536614974398628),(1281,8892199939422498898056),(1282,77380587377133459179020441),(1283,1040445326731427912),(1284,64987179116064012466552977),(1285,65289410679057909309161617),(1286,508942496047562769),(1287,7969822186295728988181),(1288,65288783381671362859958405),(1289,562979093835186205),(1290,522463190534496276),(1291,1153060609338491102),(1292,262468981064678267941168398340),(1293,4026966036),(1294,623995533130319274531454812356),(1295,76171182140342292813521032),(1296,1139539361270243502),(1297,63775701377060),(1298,2150183033198643116711202311913476),(1299,436899746759057425),(1300,9335151505515361181892),(1301,1139536614974136484),(1302,76473634987712128386293907),(1303,4161183782),(1304,604186074244249500324689780818),(1305,76473634987712128990462130),(1306,4280059003001081602077),(1307,436895898602479645),(1308,9445602264932790042685),(1309,508960090381426720),(1310,77380144857956366622785709),(1311,1153054011731607725),(1312,633901471333153051283839123660),(1313,16845750444),(1314,51682885550105),(1315,454914145604223049),(1316,810733700538114069),(1317,114905475416096),(1318,1067421839351775324),(1319,9445602263833815408807),(1320,4280059002999135305748),(1321,633901471333153051283838861484),(1322,184665178586136593),(1323,74357940935341591244529842),(1324,4612100396326712680468),(1325,83015275585556),(1326,4612235521359306440781),(1327,81919790981188),(1328,6641476438213530296372),(1329,8634116660276118233255),(1330,62871263824369476659413128),(1331,1026930671908069381),(1332,4612100396326712680473),(1333,475423382946137693177195593753),(1334,1153060609338359998),(1335,7121298999747529801761),(1336,4612208495363965493268),(1337,1053948428361834670),(1338,563013731270418492),(1339,8412688185645274931336),(1340,76473634987712128721838227),(1341,7379400237759766667285),(1342,15436906537),(1343,382835108740366361),(1344,900799097895395409),(1345,9002857884217016221747),(1346,756683907134595081),(1347,7674552683927042113669),(1348,4280081520999218651204),(1349,436900846605959197),(1350,47834259308569),(1351,126459139194896),(1352,75566940623001157109170323),(1353,122602056810528),(1354,887272904441110610),(1355,17593863831559),(1356,81915763957782),(1357,4362387481),(1358,1153060609338491070),(1359,12818104342),(1360,3557081110),(1361,5570347030),(1362,238708374114467845),(1363,62870636653085369849487502),(1364,4612208486565724725268),(1365,5839003686),(1366,6789122479188067024919),(1367,72845455238512379174199438),(1368,436896998315434013),(1369,4280027464057848479773),(1370,562996686222671901),(1371,4362510374),(1372,671100122327326802),(1373,53332622934045),(1374,4612235521361185644636),(1375,9298023808193998979227),(1376,68009493773195773224362132),(1377,7084252354570109820981),(1378,67626274054214),(1379,810740302977540228),(1380,1153054011731583152),(1381,633896029395861154103377002641),(1382,55528894308372),(1383,77379886400860857776210065),(1384,12818202649),(1385,292763116058705949),(1386,4612208482718910226452),(1387,74357239914028594649227462),(1388,9076811514592278274246),(1389,579423947584214792691799818388),(1390,5192923328738667914020240177209492),(1391,1053948428361777309),(1392,454910297112084500),(1393,73752887558569537844977832),(1394,633896030576466285619334987933),(1395,5192920848324896149784143588851868),(1396,7969822193993922060423),(1397,1108016365720846471),(1398,633901773675279406684966453404),(1399,77380587521266241387438240),(1400,77380144799408473029337248),(1401,77379554476576516559077533),(1402,65289410679057909577621637),(1403,9076870067985173766183),(1404,35893212823729801220216850032530473104),(1405,6936804533563037032601),(1406,9261364506677715837076),(1407,76473634974205726409867453),(1408,9076811512942943682758),(1409,15436677161),(1410,2064501),(1411,95668787273879),(1412,8892371097102147199144),(1413,562997787881611284),(1414,1139544861982818492),(1415,463918595878494230),(1416,77380144799411771899830473),(1417,1108012517093875847),(1418,1022420481855627428),(1419,127008761233574),(1420,1022418282630906004),(1421,9445859000898815402159),(1422,77380587521266241387331744),(1423,9445818464106471563440),(1424,15089914069593136472110),(1425,1013428677844189334),(1426,53332488675353),(1427,9445602261633180622909),(1428,16107995177),(1429,8449437547608159715461),(1430,8523368653936024158343),(1431,1013428677844287638),(1432,14362534021),(1433,1080943079768596521),(1434,1085496168560468145),(1435,8892344072204908544136),(1436,1139539361538744494),(1437,562996688168853533),(1438,1108016365720871110),(1439,65289669010057028514816133),(1440,9445840983753674440876),(1441,9298059818841827450941),(1442,1153058960070918207),(1443,1153056759436238870),(1444,16107765801),(1445,123314344747336099095494722),(1446,9261364533069014925476),(1447,562996688168656916),(1448,1153054011597578416),(1449,9445872511699845120186),(1450,508942496181780497),(1451,131956697628724),(1452,15302459505),(1453,15302459476),(1454,138554573095036),(1455,16107995220),(1456,16108011621),(1457,810733703222796349),(1458,8634058124478226407589),(1459,125357748813876),(1460,138553767559292),(1461,8389140509),(1462,454896551270432809),(1463,9445602261634255282336),(1464,12012994582),(1465,7047444454062500708488),(1466,5192923326925279062998908862267552),(1467,4624934140076169162931527503552660),(1468,508960089911697440),(1469,1080994217999442085),(1470,15436677288),(1471,1153056210285240527),(1472,15301746772),(1473,12012994585),(1474,4362469408),(1475,1787965337627713540),(1476,123314603042287727034376258),(1477,9261373529272213880982),(1478,53332488708128),(1479,490942942623146004),(1480,46731391868947),(1481,4160929811),(1482,4160954387),(1483,1071983719337238694),(1484,88520819679252),(1485,522470889196527684),(1486,1153060607727689918),(1487,17593863929875),(1488,414377897445457925),(1489,53332421550112),(1490,1080994217999442092),(1491,2147688468),(1492,47833453936665),(1493,9445872510600199241915),(1494,2147688456),(1495,77380587633871627382005948),(1496,972895731106570441),(1497,508960090381475872),(1498,981897982156210240),(1499,62870636594536924620849285),(1500,9076798002144061571095),(1501,62871559003799854209179781),(1502,1139545960554700990),(1503,995359295028215828),(1504,328785314934104086),(1505,4161159193),(1506,563003285440167968),(1507,138546250604604),(1508,2535588435189964629980699823538204),(1509,53331683303456),(1510,1010193228122421059865476087840),(1511,144294678971646624732480153884450944811036),(1512,68727262240860),(1513,549502932790951995),(1514,563013731270230075),(1515,1126030763626258622),(1516,7583834129),(1517,1139544861982597308),(1518,22542136057873),(1519,58035376132517817715196052),(1520,32988906012692),(1521,1139542110049312935),(1522,76472860125378542650794137),(1523,563013731270139949),(1524,563013731270271035),(1525,782403796863485137507091390469),(1526,869298644079050780),(1527,1153054011261845680),(1528,1153060608667033781),(1529,990891432146198592),(1530,141304223629376),(1531,141295566585920),(1532,1153054011261960382),(1533,132506923376785),(1534,9076870067985376272585),(1535,1085494518957662409),(1536,8892235975917911023752),(1537,1135039063399170237),(1538,108312969494662),(1539,68723839295520),(1540,76473450488747290592059524),(1541,36876517584275186922176533),(1542,1026940575633997924),(1543,247610980104290664207699984388),(1544,1139545961628704990),(1545,134702322122836),(1546,522468140417458244),(1547,9999482905),(1548,122602056712224),(1549,436899745617936407),(1550,1108016365116571771),(1551,3355754521),(1552,75564874335441879278264467),(1553,1008928926910218396),(1554,9445872510601608528045),(1555,8892344075504718184593),(1556,1139544862318362812),(1557,9076770979996205965462),(1558,70730204196258027646017668),(1559,1153060607526084765),(1560,2271899778577775274351287710793772),(1561,8412530502476195242009),(1562,563003286044188704),(1563,563013731270484028),(1564,1108018014988288166),(1565,562985691710398496),(1566,125358687567913),(1567,981902380337037398),(1568,1153052361591742654),(1569,1108016365452378302),(1570,9076883580433055883436),(1571,4161232918),(1572,1153054011261821104),(1573,828759099802173573),(1574,8744783630414584029382),(1575,9076798003793396162695),(1576,9076883578782177681577),(1577,121509458256037),(1578,609133602681357536390898966674),(1579,121502545199136),(1580,46731391901721),(1581,563003284902903825),(1582,76170222544800060187263008),(1583,1085496166010273969),(1584,1112492474403037348),(1585,648571678293106761),(1586,9261364504478491115668),(1587,633898146196781235403343790232),(1588,77378373745326615895974033),(1589,1080983771162443888),(1590,7969930301278451204229),(1591,563013732344234075),(1592,8412688185645274824836),(1593,9076838540037124849798),(1594,4094124070),(1595,972891882211819653),(1596,851249056835272796),(1597,77380476935390587122335950),(1598,47830433693704),(1599,85765463941141),(1600,8523395679932774531204),(1601,6308945958),(1602,9445859000902238060719),(1603,6789217063577542926469),(1604,562996688168656921),(1605,292768063793922070),(1606,633901773749102421124283375716),(1607,129757741613093),(1608,4362485785),(1609,792726454290939941),(1610,277331515718200808123054522372),(1611,157909629654286698483545790378371950616637),(1612,69519728665474378209755270),(1613,56629211316271),(1614,17614360195764927892965315670062546948),(1615,1085497268072218800),(1616,292766964148019217),(1617,702630266984210493),(1618,85770296369245),(1619,120411020517574),(1620,6789217067426034811013),(1621,1108018014988288198),(1622,4612235521360849805365),(1623,1076486768202145926),(1624,119859250946199),(1625,436900846606229533),(1626,73751411787513494880100505),(1627,77379554490087314904653984),(1628,8744747577974843482260),(1629,1035950524204638342),(1630,65289410679069454651039877),(1631,122601385640006),(1632,4612208471721847963684),(1633,9445818459157528420528),(1634,53332153090070),(1635,131956697530408),(1636,9445818456958974501009),(1637,1139545961628442814),(1638,508960090515644448),(1639,7785431306752970793092),(1640,1153054009651175600),(1641,508960090381090833),(1642,1004356048922083357),(1643,9076838540037326184583),(1644,6510272597),(1645,6308946005),(1646,126455112081448),(1647,423386199231766547),(1648,73752924488084832814137492),(1649,999919528229519510),(1650,71939720383737310022566057),(1651,53332488675408),(1652,9003096601389706944685),(1653,131952670220328),(1654,53332153073696),(1655,1099008066954502308),(1656,9445818463006959935664),(1657,454914145604149268),(1658,563003285842878496),(1659,4612208486566060204064),(1660,77380144799411771631280288),(1661,77380144799411771564171424),(1662,11419275129165534473241578837830406115883382521860),(1663,5838782483),(1664,163423802254450952530827460612),(1665,9445818463005751771311),(1666,1153054010859184318),(1667,119860593524820),(1668,5192876272810820787438569567510676),(1669,1677860872),(1670,549502932790951989),(1671,68725986992195),(1672,238708374383042582),(1673,436895897662758937),(1674,9003042556543770403012),(1675,1153054010657718447),(1676,815235655193903188),(1677,707149264137011284),(1678,53332488675357),(1679,712771),(1680,554661821809682296806736838804),(1681,1153054009718333616),(1682,1946361876),(1683,9445818456958974894240),(1684,5192923329041194579903115133526173),(1685,4990042282019735149658621567631494),(1686,8892371076208741654664),(1687,9335178535360133865692),(1688,12684107808),(1689,65289927187903518518485139),(1690,8523224517304988532871),(1691,53330676531260),(1692,51682885287961),(1693,76473450434700800018350225),(1694,382841706011574301),(1695,46733606690845),(1696,47834460635158),(1697,8892344075504718577824),(1698,10805059644),(1699,69218973103236599478550661),(1700,72241804197143180798927044),(1701,8449437547607555735699),(1702,1139546510176297148),(1703,130857387704518),(1704,112163609419941),(1705,4161183769),(1706,1139540463197888669),(1707,64987179224159199817810068),(1708,132506654916774),(1709,633901773564405265466150592665),(1710,887308094182588581),(1711,1008928926910300366),(1712,4612208489316181639228),(1713,8449478083853298245780),(1714,981897982155882520),(1715,53332622934081),(1716,8634089656273023344775),(1717,16108011593),(1718,292768063391268881),(1719,51682885484566),(1720,51682885484569),(1721,77379554490089513994952861),(1722,9076798002144061571207),(1723,633901773896676369865131942062),(1724,1080925486777049109),(1725,6510092336),(1726,562996687028002841),(1727,9335151512112632447140),(1728,73752924623203818026598532),(1729,9076770979996205637767),(1730,77379554490089514531528857),(1731,328780366661992465),(1732,9445818464105330450577),(1733,68723503702036),(1734,7121235938906178003079),(1735,29139004497942),(1736,53332622778385),(1737,51682885672985),(1738,554661821920322225003855773841),(1739,4612208486565254938669),(1740,131957436235919),(1741,47834259144711),(1742,12027736547755672788998),(1743,72240106916522971331068040),(1744,67103352950413652806238343),(1745,35738289143837),(1746,436899746289025041),(1747,292749920375586836),(1748,562997787881611289),(1749,609136020754362200886062203080),(1750,6510272577),(1751,1085494519158989001),(1752,8523413693780387496070),(1753,12684107805),(1754,9002961468658854166676),(1755,5838880806),(1756,16107995336),(1757,1040455772025454726),(1758,42540427933790804778689814218281549996),(1759,9445872508951267483824),(1760,1139536614974202029),(1761,127006881996966),(1762,85771571437601),(1763,1080973868241920017),(1764,8523364151435908554902),(1765,50583374045204),(1766,9445746396616225054880),(1767,130305551278212),(1768,4612122907725564977169),(1769,4612208489316315996180),(1770,1153058959064285374),(1771,10133848102),(1772,9076798001593970114583),(1773,1031430430090764457),(1774,77380144799411771630887057),(1775,995403827329540178),(1776,131957302001805),(1777,5192923330250267910396295674830996),(1778,554661821920362761248994148500),(1779,215421516030267306864873218052),(1780,9445602264933327044669),(1781,77380587633871626576560285),(1782,549710667369995835210221011076),(1783,65289410611503914898604180),(1784,26296571781038489540403204),(1785,114905475432480),(1786,1080994217999302833),(1787,436884902009765913),(1788,972888033585070151),(1789,65289115463598735545761925),(1790,129208120229951),(1791,9999654948),(1792,1013428127752831126),(1793,77380144799411770892746909),(1794,5131994388026290461799486537252936),(1795,19275834343267866352692088810019897350),(1796,8523409192380991725769),(1797,252563344724350999821138575364),(1798,8634089656273022886021),(1799,633901773896676373163666931885),(1800,35735805804552),(1801,47833118089224),(1802,17614238560735380151456110419145769004),(1803,252559716987521837668862312452),(1804,262463237744553761983627837444),(1805,1248986025796747394734326425294449235749904430),(1806,8412679160296561352741),(1807,6789194545579271716903),(1808,2150158272886700134584118252052486),(1809,4746561748331088942179590742327429),(1810,1008926177124515936),(1811,9445872508952139899081),(1812,262470492037476332790507159556),(1813,65289410719601851297374341),(1814,47833118089236),(1815,1040455773166313607),(1816,163423802254450953630540414980),(1817,77378373754336014173970577),(1818,131951596724248),(1819,119687567288493311217205314),(1820,4612208482717434028061),(1821,1067465272343003277),(1822,17614096571487847391846150224063021060),(1823,65289521431600288649969817),(1824,563003286044188737),(1825,56629009915929),(1826,47832916992025),(1827,112163609419913),(1828,13355376725),(1829,9076870067985174806567),(1830,1677885457),(1831,436895898468089885),(1832,13745371881480),(1833,4612208489316181753876),(1834,382835107062530056),(1835,11207688214),(1836,1153058959534121150),(1837,35738289143825),(1838,391851653038546966),(1839,8781708652006940008520),(1840,73753182891143742128226472),(1841,12013199425),(1842,1139541563112169662),(1843,11207893045),(1844,51682885648403),(1845,995359295028215876),(1846,35738289045529),(1847,2150170653798360943369593620054020),(1848,20771337592410081520240230993746149422),(1849,950323299224297492),(1850,1035941177416278159),(1851,1085498367919268016),(1852,3726625148993857298457),(1853,144296838723706290206013813650359027146756),(1854,15772065865),(1855,563013731203326020),(1856,68010268698602296885641361),(1857,2150098843603384418182525842767876),(1859,508942496182009897),(1860,71032324907617157527380001),(1861,563003286044188697),(1862,563012080190865453),(1863,129207046316145),(1864,108307734503444),(1865,4612122903329531928601),(1866,436895898468458528),(1867,46732801212441),(1868,47830433603591),(1869,633893310382813301942974087313),(1870,262474118076930293647676858374),(1871,56629211340841),(1872,972895731106496662),(1873,10133970997)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080911,get4 s2080911 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080911 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa12331c56511a5 0x28da142c7810226 0x37ba469cd3d0d96 0xefc1a44e858aca) (w 0x25dc2dd8dfc8693 0x20440f582df07c2 0x24cc47b86b917f6 0x193c32086511276)) (q (w 0x37432e865f1116 0x36b448a48119242 0x190c49d49779242 0x2294271899b0d72) (w 0x78c2ca88d30bce 0x248406e865d0cbe 0x355c47b48d39022 0x1e0473e834f022a))) (q (q (w 0x274403d8c9297f7 0x1e0406e80e9050a 0x37f608387789927 0xdcc4e887a5026a) (w 0xf741078c9b0526 0x3a24138893307c2 0x195432f80930f12 0x1e0406e88dd0cc2)) (q (w 0x324c4b580470612 0x22941e38a2f046a 0x234c429897717f6 0x38bc31746559022) (w 0x195447b863f1266 0x2fec4528a2f046a 0x234c4298977078e 0x198424e865f1022)))) (q (q (q (w 0x195673b893a8c5f 0x37432e865f0c9e 0x17644c287809023 0x83c4e848d39242) (w 0xa1403d827711bb 0x1e041a880dd01d2 0x234c4528de5050b 0xd4449085d903de)) (q (w 0x22f43c088111116 0x190c32a48d38c5e 0x37432e865f1336 0x18bc45e88111116) (w 0x214c51b88a49023 0x234c40889210a3a 0x397c4994811922a 0x198432f86410ca2))) (q (q (w 0x23428a86b891a7 0xa1432681731276 0x2fec33188a511ee 0x127424b865f03de) (w 0x24842ec80dd0cba 0x1e04469888b06a2 0x197c7478654850b 0x24fa24bc0dd0cba)) (q (w 0x128408287050ef6 0x39f449588a50e9a 0x165424b88f70c8e 0x22f4408828510a6) (w 0x3312142c9210c5e 0x248428e82850242 0x3741a78ca8892f 0x50409f87b9010e))))) (q (q (q (q (w 0x2454469888b050a 0xa1224ec781092e 0x127624e88a51d46 0x1e24495864711ed) (w 0x312c13b824d044e 0x21c24e88bd06a2 0x50409f888b0f72 0xa1424b891511a6)) (q (w 0x37433082890cbe 0x2d5206ec9070f02 0x114709428583ca 0x125e09e877e8513) (w 0x150a24ec75f14d9 0x49c3bf84a18882 0x1da41d98dea824f 0x213c30889368c5f))) (q (q (w 0x367429f4611923a 0x1bd42c78c368cab 0x16942d58bb48cbb 0x10a474c87868cbf) (w 0x31f42b984ad0846 0x1bd4299853512c2 0x252c28e8a8d099a 0x319c56e46618266)) (q (w 0x1d360fb876d0b5a 0x179a3c0c5c31105 0x118c6074787894e 0x118c51247898046) (w 0x150c0a984cd0046 0x14d4256894b0ae6 0x118e096851d0a66 0xe4e1c9827f0f65)))) (q (q (q (w 0x1d323dcc0191129 0x4c055474d875a 0x1c742b584f70a1a 0x6bc2fd82ad0d02) (w 0xeb4382873f0bfa 0x7dc3b685ad1aaa 0x5c3dc481181ba 0xeb44c047b98026)) (q (w 0x222e2e18d9290a7 0x85e1bf8217063d 0x31aa452c50b08f5 0x32c41b48bd8a02) (w 0xe945bb48d3903a 0x1afa47bc34d022a 0x172c6b249078cea 0x229c3af80e4922b))) (q (q (w 0x248644e88a9113e 0x24ae1d3876d0815 0x1b3247bc1ef11ed 0x2292366c65b0cb2) (w 0x18146a749338ace 0x1c144c0493b8d1e 0x25de0f889ac927f 0x26162ce858f0f95)) (q (w 0x1e924cdc6750c35 0x303a5bbc3c30792 0x2fee2998535095a 0x37441b8b39127d) (w 0x41c10989d0927f 0x2fce5f988a2986f 0x22fa633c6c90e55 0x39646088b701ca)))))) (q (q (q (q (q (w 0x227c45487ad114d 0x32a61a683329927 0x2142662cd9d0bbd 0x26e26cec91f0b5a) (w 0x1b6c5a08a1706c6 0x1c144cd86170546 0x37438d80bd0cea 0x33e62b38cf89373)) (q (w 0x2b1a4bbc5ad12ed 0x37ae30f8ac78066 0x33e272fc68f1cb1 0x20fc45a88af13da) (w 0x181461c4e77903e 0x1da44534e7d8e1a 0x1efc3ca4e89913a 0x16a44c887b88f2b))) (q (q (w 0x1d7c49088a70b46 0x185a3dcc0dd113a 0x39f449c47bf8dc2 0x1c3434e8c109243) (w 0x2e4e09b8b929d1f 0x227c4508e7d114d 0x24a449089309d4b 0x7f456d84049243)) (q (w 0x8ba753c0dd069a 0x181430b422f8d06 0x254606e89509d53 0x27ea146c0dd0519) (w 0x37430149fb81ba 0x294e06e8a528c07 0xeba1dac0dd0769 0x37450e43af81ba)))) (q (q (q (w 0x29ce06e8a72943b 0x210a56fc0dd15bd 0x374520484381ba 0x275e06e89d69483) (w 0x288259cc0dd1671 0x3745654a2181ba 0x4e06e80129597 0x2b3a5bac0dd16e9)) (q (w 0x3744e64acf81ba 0xbae06e82ea939b 0x6200bc0dd002d 0x374474401981ba) (w 0x233e06e88ce91d3 0x2b6a622c0dd1889 0x3744fa4adb81ba 0x317e06e8c5e93eb))) (q (q (w 0x2312439c0dd10e5 0x37459a48c581ba 0x30b606e8c2c966b 0x3422234c0dd08d1) (w 0x3746bb4d0981ba 0x269e06e89a69aef 0x35a2694c0dd1a51 0x3747064d6981ba)) (q (w 0x2d9606e8b649c1b 0x3392572c0dd15c9 0x3747114ce581ba 0x298e06e8a629c47) (w 0x179a06ec0dd15fd 0x2f4449e4aff83c2 0x10241618a729d57 0x1d9c1a681fd1d4e))))) (q (q (q (q (w 0x2f4e38b8bd29d5b 0x3abe0f781fd1095 0x22526e5c5931b95 0x1c241b64eb18026) (w 0x379e0028de69d67 0x1ec275ac3c50f51 0x39dc45f47b18eee 0x1bd42cf87329cef)) (q (w 0x3ae600c87ee9d6f 0x4c00c801710c1 0x3af634b8a729d77 0x3afe3b387651245) (w 0x3b061d281f71355 0x81c761c3091b35 0x3af675e84029d8b 0x102c763c3a312a1))) (q (q (w 0x25442024ec98812 0xb9c1778a731d97 0x24c15b4ec99d92 0x3b3e3b38ec89d9b) (w 0x64758c0171d61 0x102c17789509da3 0x1ec1264ed3880a 0x9dc1378b511dab)) (q (w 0x227c4a882210cf2 0xf4417d876506a2 0x88433c861a9daf 0x199463c833a9db3) (w 0x31e630e861b0dd2 0x1b7c37286970ea1 0xb644708339075e 0x186276dc2250e12)))) (q (q (q (w 0x1d543ab86db0d5a 0xa34521885906c6 0x9cc13b824305e6 0x3b6c08b87ed00f6) (w 0x3b7642d82250e12 0x3a444e874d1491 0x180c18989a69dbf 0x1c1c1d38333066e)) (q (w 0x3b8646289bc8c07 0x3b8e00980190fb9 0x3b964a889a70811 0x1d8476983ab0736) (w 0xe9c3b08ee09dcf 0x3b844ff86889dc3 0x2f6c76984bf02d2 0x1c1c1d389870c06))) (q (q (w 0x3b9a774c3510ec2 0x25442014eeb83fa 0x3ba46ed818f134e 0x3ba61a88761074e) (w 0x27346ed871f1b79 0x26ac17384a3134e 0x128e38383a71256 0x24ae36f831316a5)) (q (w 0x1c1460886ab15b9 0x1c6c39f87410d9e 0x1b3c4d24add8bfa 0x36f628e8ec4934b) (w 0xc82762c3830e65 0x5c75c4eed8d92 0x159c6f74eb98026 0xdcc1bf87a89bdf))))))) (q (q (q (q (q (q (w 0x3bc61c4883a9ddf 0x2272779c1f11581 0x1cba77ac82b01fe 0x24c59b4ef79dda) (w 0x1a046b24ef98ace 0x3b362b38ecc9df7 0x229a4dcc75d1371 0x207277ec83501fe)) (q (w 0x3bfe5248817020a 0x4840b38df90a85 0x3c0e1da8adc9e03 0x3b22782c51d1519) (w 0x3c1e1a5876703ee 0x2a784c34f1581 0x3c363848f0b844a 0x5e2787c1211a81))) (q (q (w 0x3b92788c0930ace 0x1d9c76983990752 0x3b962e1889c8733 0x552781c75f1e05) (w 0x3bc3bf8f1380c6 0x44c43d4f1581fa 0xbcc1464f17821a 0x3c6e1388f1985d2)) (q (w 0x118e37a866108c5 0x86a330c3511dcd 0x234c40f4f1d8f26 0x3c8626c87509e3f) (w 0x29b454e84dd0bad 0x3c962d38bb49e47 0x1cf435f82c31441 0x1c1c33d85031c4e)))) (q (q (q (w 0x3c6434b86ba9e4f 0x1cf4259839f1442 0x1c1c38d867b0e76 0x6400b801a9e53) (w 0xd241064f2b8026 0x89467043499ab2 0x15d638a857499c3 0x2002796c2b30681)) (q (w 0x234043880b10b6 0xb444e7480b80f6 0x3cc621d853e9e5f 0x3c0a799c02917f5) (w 0x7ec3fb4e8f9d1e 0x16b47474f0383e2 0x3b8e00b8ee29d1f 0x3cd61e282d707c1))) (q (q (w 0x2e4c79bc2b90481 0x1db42514f3999fe 0x3bfc4088ede8947 0x3b7e40e889d01d2) (w 0x1c1c1d38afd1389 0x3b063b78ec095fb 0x8946ed89a704ed 0x90c03d826c9e77)) (q (w 0x229c4bd86b69e7b 0x38f62128e3c9e7f 0x3d0607780fd0efd 0x4227a1c3af0675) (w 0x1c143df40018002 0x356a084c17f0cea 0x23ec47c88450ed6 0x7c46f747bf915e))))) (q (q (q (q (w 0x3d1614b821a9ab7 0x3bca3a6c8110e99 0x12c5554811822a 0x161c55c86029de7) (w 0x3d26105803c9e8f 0x3e44154f4b8c36 0x8845154f4d9096 0x3d46349862c9e9f)) (q (w 0x7a454684650bcd 0x7ac6d244658266 0x3d4e2e18d669b4b 0x1d9417d8ebd0ead) (w 0xba434c86ba9d7b 0x5fa39cca210e72 0xecc57d4f558ed2 0x3d5e341828c95f7))) (q (q (w 0x3be27acca2b0519 0x128a4e3c093138e 0x113c53b4f5b83fa 0x3b34794843894ef) (w 0x2c547ac4f5d8ebe 0x9dc15e8a2110b2 0x894049885984e6 0x3d7e0f984009eb3)) (q (w 0xcca7b0cdcf0c31 0x2d4a7b1c115075e 0x1b7c199839f074e 0x89442c4f658672) (w 0x3d9e0258e0a90b3 0x187430c80391b9d 0x1b6c36f83390073 0x3da603f8d349b9f)))) (q (q (q (w 0xccc189821d0519 0x1bec7294f6b866e 0x33846a584169edb 0x16942d5801899c3) (w 0x2bd423a88949edf 0x3dce02187829ee3 0x31e6298841f18f1 0xed27bac0431c2d)) (q (w 0x13f439c4f77859a 0x21c03d841c8e73 0x89442d88591afe 0x208659888209ef3) (w 0x2cc634d870d1821 0x3dee34b82e9163d 0x3df633b842d0c35 0xe27bfc5bb0ddd))) (q (q (w 0x3b4a7c0cd63162a 0x3e0e1d3860302d6 0xea47c2c69714a5 0x3dbc7584f8795be) (w 0x1fea758c5ab0b4a 0x7140fa815500e2 0xa345318f509f13 0x3cfa7c5c6e10e3e)) (q (w 0xe841da8f190d2e 0x3b4279fc6a50e4e 0x54a7c6c5a30b52 0x36643ad4f8f80ce) (w 0x89c218861a9f23 0x89c2188f491f27 0x3e5601488689e93 0x3e5e36786db0c39)))))) (q (q (q (q (q (w 0x252c1a284cd1ecd 0x260a7b3c51d0a86 0x932662ce37198a 0x9dc1398f99857a) (w 0x3e7611a83449f37 0x3e7e2ce858f136d 0x3b32669c1e719a5 0x3e862858ef913f6)) (q (w 0x177a7d1c77916ed 0x79450646558caa 0x3e9e28386009f4b 0x25c27d4c5030d7d) (w 0x257a4b8c0ff0e06 0x7dc1cc4fab839e 0x3b4e56f8ed28733 0x3eb60f78adf0815))) (q (q (w 0x38da769c1ef1da5 0xb9c204479b8f36 0x38de0f78ed307a2 0x10fe220843f1c51) (w 0x14d2769c23f1c31 0x1c0c1928bfb0052 0xc941bf821a97f7 0xf0475a43258646)) (q (w 0x3d543708d7e9d6b 0xdc40d74faf8e0a 0xed478c8d029f63 0x141c5b243a18742) (w 0x237c084871d09fa 0xc7a084cf551f5e 0x340e38188691e66 0x28e2799c021063d)))) (q (q (q (w 0xa5c1c94fb3877e 0x3ed604882768727 0x1282792c5af1e49 0xafc4e644a1827a) (w 0x135c26785fc939b 0x3ee60c789509f6f 0x13745364fbb8eaa 0x29527dec71b0ea6)) (q (w 0x103c71e4fbf83ce 0x3ae27380ea9c7b 0x266420282a112a1 0x3f061d681ef140a) (w 0x11fa686c7031a19 0x19f44a844398872 0x3f160e289609f87 0x3f1e1068fc31331))) (q (q (w 0x1d3a7e4c6910d79 0xec6ae84370756 0x1c1433a86170c32 0xaf43194d5d8c0a) (w 0x185c117861c9f97 0x3f0c35b422f8e0a 0x3f0e59a868f041a 0x3f36218822d0c39)) (q (w 0x10da7e7c0590c61 0x3f4e1168fd18e9e 0x2ce42bb8efb1331 0x39947de869d127e) (w 0x1c140c7895114da 0x3f0c41a8643105a 0x24fe393882f0e1a 0x14cc32a82070f8d))))) (q (q (q (q (w 0x1afa32ac6f50a3a 0x317c2168b6509f2 0x2d9630c86170e3a 0x3bee44186491235) (w 0x331a7eac7051afd 0x2d2443e4cc79652 0x20ec32788549faf 0x3f6e4d382749fb3)) (q (w 0x2f43eb86e116c9 0x8ba5b2c6750e0a 0x5c00c8013082e 0x3ee45368fbd0aee) (w 0x1c344c08999097e 0x3f0c66387050c0a 0x399634e8e64845f 0x3f0c6638fb91672))) (q (q (w 0x28dc42a422f845e 0x28dc4264fdd8a3a 0x3f7628e8fdd0c86 0x248c7efc6431235) (w 0x3b9c0fe8fdd1fc3 0x3c8a7eec3511c6e 0x3ee44c08a6d0aee 0x248a791c7050e1a)) (q (w 0x3c8a7f1c3511dd6 0x3c8e1a88ee703fa 0x3f767e1853b1fba 0x1c347f2c69d0c59) (w 0x312c13782330c0a 0xe6c59c89a714c6 0x8bc1a88fdd0756 0x317c4e042338636)))) (q (q (q (w 0x19d405e839b1672 0x1c6c53e864f126a 0x7f451b891c9383 0xd4471b8ee7109e) (w 0x24fc11989c1110e 0x192441642338a3a 0x227c3248874927f 0x206c32788349897)) (q (w 0x229c32788749fbb 0x269c531826e9fcf 0x18146ed82251e9e 0x3ef40fe8d5e9fd3) (w 0x1c344c3884314da 0xd347e18cc71f72 0x2704443422f845e 0x2d5a117c22f1383))) (q (q (w 0x14ec7e18ee91e46 0x3b845b089269abf 0xd4447988a11eb2 0x225c04982749dd3) (w 0xe6c1d389a714c6 0xd447748d5f0756 0x14ec1198f1f045e 0xe9c7e9422f8e4e)) (q (w 0x19d46ae86190c2e 0x223444287050c0a 0x3f4430b423396fa 0x18146bf8675044e) (w 0x3c8c41a4d5d8e0a 0x357e29d8fc31b72 0x7e425984d30a29 0x102c35f86b703fa)))))))) (q (q (q (q (q (q (q (w 0xbec1a886750652 0x357c6b5882f124e 0x194432686470466 0x363422b4d5f88be) (w 0x339433a84cf105a 0x2ce434986bd0d6e 0xe6c1d58a6305f6 0x229c51b8fe29b1b)) (q (w 0x14ec6c6883510aa 0x36361d383ad0a3a 0x249c17d89c31671 0x8cc6af8d8d1ad6) (w 0x117c328864d0c8e 0x193c49a422f845e 0x89c0054d5f910e 0x298c7ed4d8d8862))) (q (q (w 0x8be3b0822e9dd3 0x3ba61a880931dd1 0x209441a8b651059 0x22345b288849e3f) (w 0x12cc35f4f2390fa 0x1c1433a832915da 0x9dc08288dc95db 0x213446280931dae)) (q (w 0x100c0fe8aed11e2 0xd4417d8a050816 0x281666c8fe291bb 0x2fdc78f8f2311ba) (w 0x1c9c320863d0c72 0x26a440b48dd845e 0x3f6c16486b69353 0x24c59c867515db)))) (q (q (q (w 0x21543df884d134e 0xeb41cd87271076 0x1adc33a891a8f7f 0x24c7ed82c9163e) (w 0x2ace1848ab29daf 0x23741d683711352 0x26a611786410dea 0x20b459c89a71385)) (q (w 0x3c7e1cd881b106a 0x23ba4e1c9c31109 0x270c5588ed71dd6 0x270e31c864118be) (w 0x2ce44e18a051119 0x1efc31e86410736 0x190446e89a91e3e 0x1efe11786390c7a))) (q (q (w 0x24c59c89a715d9 0x21d44d988a712f6 0x1c9c3df8897103a 0x190446e83a70736) (w 0x2fdc11786390c7a 0xe6e11787270c7a 0x2f42c386e11461 0x1efe38286750652)) (q (w 0x8be11789b10735 0x2ce41d589511cc9 0x237628589068737 0x24b43868fb914d9) (w 0x364c2dd89c11f86 0x19043278649049e 0x4c00b87e0920f 0x18e44e049a98032))))) (q (q (q (q (w 0x3b824d8cf231f86 0x3d144ac49c18696 0x3fc76f49c3935e 0x34344514a058296) (w 0x118c32cc65b0cb2 0x1474558cd1f1463 0x3436445822e95db 0x16ec6868a0515d9)) (q (w 0x8bc483853b1b26 0x161c6a68754940b 0x1c6c7228971077e 0x18244d88cc692e3) (w 0x3d1c4c349b18c86 0xd2c37a851d15db 0x37546af49b19362 0x1c6c352863d1f72))) (q (q (w 0x2bb2686cf23110a 0x14744d88d0d0696 0x364c50285bb0dea 0x229a4d8c22f120e) (w 0x228444e863d1ef6 0x225c41e839b0eea 0x1bd428e895910ea 0xe9c1d68a491672)) (q (w 0x8bc4d8890706e2 0x24b431e8926920f 0x241e3b089069363 0x357435b86931671) (w 0x229c450897b05f6 0x317a4bdc72716ce 0x8947c04a058fae 0x16ec4b84aed8696)))) (q (q (q (w 0x8cc31f897b1b26 0x19345fb86470ca2 0x8bc483845f0e4e 0x25c41b8895892e3) (w 0x8cc31f822f12f6 0x19443938bf70c8e 0x8be483845f0c9a 0xd2c5768ee11259)) (q (w 0x8cc1178707074e 0x1944326864717ee 0x8be393890708be 0x1adc38e86911769) (w 0xa8c14e874f017a 0x181430c8e610c2e 0x22fc45c87050cea 0x19243278641116e))) (q (q (w 0x34a446f4233849e 0x89c21b84b10972 0x1c143028d7f0c2e 0x22fc45b88b90cea) (w 0x117c32686470c7e 0x1bba46fc23310ee 0x25c638d8907860a 0x20fa1d0c3a11e49)) (q (w 0x2f42c383a1146a 0x18e445b80e50cea 0x1c9c28e89711172 0x8cc43b88910dea) (w 0x396352822f0e36 0x1c341468a631fc9 0x25c62168a288743 0xc5c376852b176a)))))) (q (q (q (q (q (w 0x3d3c12b83a112f7 0x1c343028d8d0fda 0x22dc45c87050ce6 0x39445f86430c7a) (w 0x21dc46f88af0e36 0x3f22072c22f0466 0x19ec35f423389f2 0x3c641198bb50a06)) (q (w 0x22e4483871d0e3e 0x191c31c8877115e 0x1ad2119c22f0c92 0xa345da869309f2) (w 0x19d405e87d70e3a 0x1adc2358fca8faf 0x1f5c51086930d6a 0x18146e08617085a))) (q (q (w 0x194432088af1172 0x3c6a3ebc6750e0e 0x1adc35f8be308ee 0xe7c31f82e9115e) (w 0x181405e88b91442 0x8944cd86190dc2 0x22dc33a87d710ee 0x394383822f0466)) (q (w 0x298c34f862c8467 0x1c7438f8bb5051a 0x39ac39f469f8db2 0x1c1c785841f0dea) (w 0x8945008a2b0d3e 0xe7c1d0469f8c0a 0x8943028a2b0d3e 0x18f443b88b71172)))) (q (q (q (w 0x8cc45f864f0c86 0x396117851d01ca 0x394393864317ed 0x1c9c3528bf68467) (w 0x25ec3f640e581ca 0x1c3433982570742 0x18146c68f4f0e36 0x18f443b88af1172)) (q (w 0x39445f864f0c9a 0x8bc11988b70e0a 0x8be03f8a7681cb 0x1b5436881870b09) (w 0xb2415e86b68467 0x1f5e0ed884a8d3f 0x237e730829d0c31 0x3bba483c6a31539))) (q (q (w 0x1c7c7ab497b8efa 0x1a042d7873a9453 0x28ae25a89c88d03 0xed439f8a290e81) (w 0x241e7de89069453 0x1cea51ac363076d 0xb5c7774a2b9456 0x28a62d68a2894ef)) (q (w 0x642108c2110641 0x130c71d4be38afe 0x34a62b08e089a1b 0x2ff2671c5d319c5) (w 0x1d7c4c84bfd8e22 0x33263b18cc89323 0x263a6a6c7691b7d 0xd3c643498f8aca))))) (q (q (q (q (w 0x18be383862e990f 0x20424bbc76912ed 0xd2c3014811869e 0x35763848fcc8c07) (w 0x1a0246ec76911b9 0x104c50c46818e0a 0x171e29185c69433 0x862680c0051a01)) (q (w 0x103c60742198e02 0x255e38189568e03 0x382a607c0051c61 0x10443c44d7f8822) (w 0x2af63798abc8f13 0x3b3a6dfc34b1e75 0xd2c7644dc18696 0x128e1a584a29bab))) (q (q (w 0x3b12656c6fd1959 0x4b46f34e098dfa 0x382e3ae8f289bcf 0x3d62718c3511eb5) (w 0xd4471b4e3b869e 0x39960458f489c6f 0x3dea762c34f1ef1 0x159c7d04ec98ec6)) (q (w 0x3b5e3b28fc29d9f 0x3582514c7051451 0x1bf46cb4d618df6 0x32363ae8c8c9b2f) (w 0x294252ec6fb14b9 0x1bf471c4a518e06 0x103e2078a249c73 0x1f0a3dcc7b91151)))) (q (q (q (w 0x1d9c75347c38822 0x3a9e1a58ebc944b 0x373a75ec7611f81 0x1c246704dcf8d9e) (w 0x10fe208843e99c3 0x2bb276fc12b1f55 0x1bc43974aed8e12 0x2b762d68adc9dc3)) (q (w 0x3e0a785c0071e71 0x1d7479f4f1b86a2 0x1ce63b487389e3f 0x3c02791c7651f0d) (w 0xd3c76e416582ca 0x3b6e1a78eda9dbb 0x3d9a67eca1919f9 0xecc4dd4f019a3e))) (q (q (w 0x1143c44f298e0e 0x3b163828ec48f13 0x38e2711c1f91c45 0xd2c7f44e39871a) (w 0x2b763af8adc9e73 0x3c7a78dc7611e35 0xeb47914f1f8766 0x3b767628edc9e47)) (q (w 0x33f2762cec51db5 0x108c5704cfd8df6 0x13e434c86bc95c3 0x3b6e03881568d33) (w 0x102a6a4cd490d69 0x1d0a6fac73d1bea 0x3cc477c47438dc2 0x13dc0094f3b8a3a))))))) (q (q (q (q (q (q (w 0x1a4c5104f3f8a02 0x10dc283874f0d6a 0x18146778617045a 0x1d3e33a87690e0e) (w 0x3b325d7cbaf1331 0xe827a2cf5d1042 0x32d410e86e90626 0x32d638383b315f6)) (q (w 0x32da7a3c5cb1ad1 0xb4470f4f498ba2 0xd3c71d8f449c3f 0x78c0f488169e8b) (w 0x3d66030847e9eaf 0x8ec49a4f5b82aa 0x3d9e1628e7c9ebb 0x16cc15f85770ead))) (q (q (w 0x5fc33a8f270d6e 0x2f451086971032 0x2092793c75d0e36 0x3e441d4a7b94f6) (w 0x41444b4f799036 0x4144274f7b908a 0x2dd27c1c8a11f03 0x35fa5bac1fd069a)) (q (w 0x4cc54683470096 0x3e1e5c9851d01fa 0x3e8641780f9109d 0x3eae16e82d70f55) (w 0x21f27e0ca211ed5 0x18e44434fc3919a 0x24727e4ca7d110a 0x3f364418fcb8c82)))) (q (q (q (w 0x223249fc93f1035 0x22127e8c63d0c82 0x3f4e4668fc30c8e 0x33ae5a48ceb1fad) (w 0x3f5e32386511109 0x3f8e23584b1086d 0x142c51086970d69 0x1c6c3ae8f27017a)) (q (w 0x3cc46a74f278cea 0x193c49c4f318b76 0x2aaa7f4c8891fcb 0x10ec3188feb846a) (w 0x1814386813b1a82 0x331c7e88d5f1fdb 0x5346804fef81ca 0x178401380d103c6))) (q (q (w 0x161c29885330caa 0x353c16286d31aee 0x104421d80491ab2 0x1bd428e85410a7e) (w 0x8347eb862301ca 0x1d7437785bb0d1e 0x3b8a0a6cfc90e36 0x26442e58c0d0c92)) (q (w 0x1c34713814d1df6 0x1c6c3ae868f0dde 0x5367eb8fc31f92 0x19d438288df16a1) (w 0x19563ae814d0c0a 0x1a7c0bf86d91ea1 0x1efc2988a210b0e 0x1c143028617083e))))) (q (q (q (q (w 0x147432a875d0cea 0x1c0234fc14d0dea 0x177c0688049094e 0x26e42dd85410a7e) (w 0x14cc2988027083e 0x3f3422f87ad0b0e 0x1bd428e869f16fa 0x3b8a34fc14d0c12)) (q (w 0x1a543dfcebb0c82 0x1eb435a85a30b52 0x1da433a8b7d0a16 0x1954793874e9373) (w 0x53634f814d1372 0x181467782a31cc1 0x5360a68fee8cab 0x1a7e78c8a3d0741))) (q (q (w 0x1d743478f310ddd 0x35fa3a7c51d0e36 0x3442308027098e 0x15dc29985310bae) (w 0x1246288d770b0e 0x16ec2a0853f0876 0x1b4c3ae820d0dde 0x14ec3a786db0dc2)) (q (w 0x1bd4311814d0a3a 0x35dc5178f8c8e9f 0x353c62882350da6 0x16ec29f843b1ab2) (w 0x1bbc3868991077e 0x1da438d820d0d1e 0x26e60a6851d0e9e 0x314644f86391141)))) (q (q (q (w 0x31424d1c9a31239 0x340607289b9115a 0x147429885870f59 0x3402798c6f51cc3) (w 0x288a730c6f51cc2 0x1d744cc8fc386e2 0x398420f899b041e 0x340433a87050dea)) (q (w 0xb4452586be9cc3 0x20f40f18fd787c6 0x266478f858706e2 0x3984649889d0eba) (w 0x1c1430480e50e4e 0x5343528d010cea 0x42434a8f8c9333 0x237435a82e91452))) (q (q (w 0x228431f88970a16 0x26e44cc87691cc2 0x3941ea8d010cea 0x3a646bf4109829a) (w 0x4cc54681550b82 0x3bc07e81e91b26 0x1c1c7e049998a3a 0x129c31c87009373)) (q (w 0x5542f380451332 0x7a40998a8d08ca 0x14cc298802701de 0x20ba232c6f50a3a) (w 0x268a649c82d0c72 0x1d3e072874f1b5a 0x3cc2680c6391099 0x424112899b083e)))))) (q (q (q (q (q (w 0xa323a7c14d0e9e 0x266e3838a211756 0x2eae323863911e5 0x2eac478863f124d) (w 0x107420c8d4e9cc3 0x174447480190026 0x1a3c3778e0b0b96 0x4240a687690e36)) (q (w 0x34043084e0b8e9e 0x18440ed89608c23 0x424393871b13f2 0x3943a787690bb2) (w 0x18ba4b0ce0b1926 0x176439386110e36 0x324c4b080f90ed2 0x18463a781091c16))) (q (q (w 0x323479d86471351 0x1bbc38685bb0ba2 0x5342d185a90e36 0x1d3c3b481090e0e) (w 0x13f422b462f8c22 0x339458f86bd00f6 0xa1c17486931a5a 0x14ec31783b11336)) (q (w 0x18441a7874f0ed2 0x3d12317c109029a 0x18bc73049618ace 0x53429d861112c2) (w 0x1072308c74f0212 0x18be00b80190026 0x16a437080bd0e72 0x8947d78fd50b46)))) (q (q (q (w 0x4243a787690c22 0x26647164109829a 0x36e422f80e50c46 0x26c2308c10913c6) (w 0x38b44f1473996c2 0x1cfa3a7c0e50212 0x12724b0c6e10da6 0x13347c383bf0e1a)) (q (w 0x1d3c6c98a8d0b76 0x14744f186111fc2 0x1ce43118db908be 0x22b45ab46118212) (w 0x26c607281090e9f 0x3236426864310a9 0x147465a85330b2a 0xd3c08487390dea))) (q (q (w 0x32d60a686111362 0x27846a0841f1bf1 0x32d47f085670276 0x4246dc86110126) (w 0x39246724cb5829a 0xa1c12282750586 0x26c41a789b90502 0x18440498cb501d2)) (q (w 0x4240a68db90e72 0x229c31e88a08c23 0x26e618b836e9363 0x32d613c83731c0d) (w 0x225418b8a910031 0x36344b882570ce6 0x225c38d870d0742 0x42438288a70c9a))))) (q (q (q (q (w 0x18440a686051e9e 0x26c2548c0e5115a 0x3945488ce5915a 0x3fb43084a918212) (w 0x172c63540e581ca 0x20d404988f89a03 0x118c71d88349bf3 0x534127893911f2)) (q (w 0x382e54886110212 0x3bc07e81271695 0x24d441a894708ca 0x49e28e89391246) (w 0x18f448e8999105d 0x20ba093cd6b024e 0x24c447984631c76 0x93c0028e0b0c7a))) (q (q (w 0x35ac0a686111522 0xd124ccc10901ca 0x215431283b31506 0x20d409980f9151a) (w 0x894382851d126a 0x1844548899901d2 0x2d2e08480e5029a 0x3f41d98a831e01)) (q (w 0x20bc7d080ef0266 0x8943828b4b0c7a 0x2a444cc80e91ad6 0x424072814d0c22) (w 0x23e431e88f29333 0x35ac4cc8e3b1507 0x1844084814d01ca 0xe6c4c040e59522)))) (q (q (q (w 0x53637b88988213 0x18461ee8a7707c1 0x26662d185a91a0d 0x273620289cd0815) (w 0x211a53bc2bf0519 0xe143d44a918b5a 0x1b343d0437586ea 0x90470b87990a4a)) (q (w 0x8474c829706ba 0xd1463e8a1b0572 0xc244e886f71c8a 0x94c120c133000a) (w 0x94e099830913a2 0x31f412980e51131 0xa441f142538c46 0x15121c2c37f063e))) (q (q (w 0x4f609e83450096 0x94e0728253104d 0xf723ccc1f51a75 0x7dc4e647a183d2) (w 0x135c26e862a9697 0x6bc2bf84c31a0e 0x35543a689610352 0x211c1d68a9103ee)) (q (w 0xeb43b68b4a89af 0x25860f28d868e9b 0x18042e585091a0d 0x20140fa8e8f1b9a) (w 0x135c4588e1300e2 0x15ac386875f1522 0x14ec22f884711fe 0x94c07b80e901ca))))))))) (q (q (q (q (q (q (q (q (w 0x218c77783e29697 0x34ee3be878305c6 0x2dda6aac9fd0031 0x7d474d4b7786fe) (w 0x18c2a288050b76 0xf82705c53b008a 0x34ec17083e316ee 0x73c7098e0b0ef2)) (q (w 0x22c448288c7025a 0x1c343af8a9109ae 0x2d2c42388ff1212 0x3dc07480e50a76) (w 0x135e12980ed01f6 0x35c25a5c3091921 0x83437783bf0b76 0x135c5bbc75d0e36))) (q (q (w 0x34ee15c8e1689af 0x1794254804501d5 0x1d142e38b2502aa 0x242409681d10b86) (w 0x39439388c7120a 0x2ddc26b825301f6 0x124424a85d681d7 0x394075889884a7)) (q (w 0x135e291854081d7 0x143b9878b0215 0x1e2e2928e688217 0x3ae07280eb104d) (w 0x5a5bbc3811435 0x33ba705c4b109a6 0xc245b64e138e0a 0x38ee1cd8fc696db)))) (q (q (q (w 0xd12734c6391251 0x280a747c3090476 0x100a777c3510126 0x23ca78fc2fb06a2) (w 0x1512798c80d09e2 0xd2c2014f3b8276 0x4cc7df4f4585f6 0xd2c10e83349f0f)) (q (w 0xeac4a880dc9f5f 0xa0414183d281bb 0x3f1e38e817e9f83 0x1bba7cecf9d0c61) (w 0x13e42414fed8b96 0x31061e88c409fdf 0x286a7f8c1d91b0d 0x1a846204ff381ee))) (q (q (w 0x2a0e6b58a829883 0x35ba6b5c4f70bed 0x17445984ff58276 0x23643658b0e9663) (w 0x552587c13b11b3 0xec44cd4ff78266 0xec634886931332 0x341a349c3511dd5)) (q (w 0x7f47674eeb8cf6 0x16662cc85e69d9f 0x3fe620884130a7d 0x3ad27fdc08f08f9) (w 0x3ff61f183dd05ba 0x125a2ccc4eb0b31 0x1f0a24bcff90f16 0x3fe629f85410092))))) (q (q (q (q (w 0x13ee28284fb1dc5 0x16362de858d0bc1 0x3d6e21d853d1eb5 0xdd254fc235153d) (w 0xdd63e48ffd1e6a 0x6ba7ffc2d107c5 0x14f47ce50018132 0x16641ba453d8876)) (q (w 0x3e761c083dc8b33 0x1fc23cec7c50f39 0x22da3e2c07f0116 0xdc47eb50038c8e) (w 0x19d43d680bd0b0e 0x185a7ebc75d0e36 0x3ef2802c4b50962 0x38d441750078db6))) (q (q (w 0x22e431c88b69c6b 0x213c31e8854a013 0x21143268854a017 0x228431f8896a01b) (w 0x20bc31f8824a01f 0x22e2809c1e92023 0x55a80ac8bf0c7a 0x190c45b4f339e66)) (q (w 0xe046d15017917e 0x13e428180129b47 0x14962928cdea033 0x340266fc1f51d01) (w 0xc2c65a4d018ba2 0x236609988d88617 0x32d609681c702a9 0x18ac316805d08ad)))) (q (q (q (w 0x346068810a9d03 0x17ac085c57d0b61 0x33c0d781a50966 0x173c2b08554a037) (w 0x407e0e88150a03b 0x1f62810c5931dc1 0x408e00b80130032 0x40964518cad1175)) (q (w 0x35ca348c6911679 0x1b542aa4b3d8ede 0x40a663b8416a04f 0x3a0a50aca150a65) (w 0x19946564e83846e 0x40b62578670a057 0x18b4315805d0495 0x1b3c36d8a1ca05f))) (q (q (w 0x40ce3af886ea063 0x37c1b2819d0311 0xa9c4b2803ca06b 0x11cc20c8283055a) (w 0x15546ba868908d6 0x1cfc3a086cf0e0a 0xf8a81bc0df206a 0x245a81cc73f06e2)) (q (w 0x190c48b503b941a 0x40dc052503d921e 0x1b3c36a8585207a 0x1c7407284951392) (w 0x6740a2903a9393 0x2724382873f06e2 0x142c07281c50e3a 0xf542fb850d0402)))))) (q (q (q (q (q (w 0x5e24e4c5a30bf6 0x18744b283b70656 0x1cfc5158e0f06ca 0x1b3c36d846b08e6) (w 0x51481b85590aae 0x142c38e84950a4e 0x168c2fd81f10bee 0x40de36790388657)) (q (w 0x2c6422e816f0901 0xedc30286150c26 0x1cec5158e0f0dda 0x1c7424a849b0e7e) (w 0x1c1c569889a82df 0x540b7461381ca 0xedc4b28189062a 0x125439f8e0f06ca))) (q (q (w 0x40dc30985810e3a 0xf540e285a30e3a 0x142c07281f11092 0x161436a903882df) (w 0xcac48b82e302de 0x71438e83d51392 0x17dc28580e50bf6 0xcac4f4416f8b46)) (q (w 0x168c2fd85d917ca 0xede1f48a6c8657 0x27140fb8a49174d 0x71438e88b31052) (w 0x160607285a30bf6 0x1604309cd2910dd 0x39424d816f0656 0x5be2d185f70a16)))) (q (q (q (w 0x14340b78613100d 0x168c2fb849b0a16 0x5422c416f81ca 0xd9481a81890aae) (w 0xd966ba84588657 0xcac39f86cf1b55 0x149c0a286ef0657 0x17ec0fd851703e2)) (q (w 0x168c38e849b0bee 0x243a2c0c16f092a 0x185647686138c8e 0x7ec28b8f550b02) (w 0x17dc38e84950936 0x5bc07285a30bf6 0x1b3c62a80a48b03 0x149c0a2819d0e7e))) (q (q (w 0x168c38e89fd0bf6 0x23b476d880690df 0x394414889b01fe 0x71410089cb10de) (w 0x1c742c0816f0bf6 0x25962d185f70a22 0x2946ba80df0285 0x149c0a2832b0e22)) (q (w 0x17ec0fb871d0936 0x259430a89c98b46 0x3942d1871d1eaa 0x21224b2c16f0b02) (w 0x272e072882918b2 0x1d0414187050d11 0x37c81a81890e7e 0x5141958711014a))))) (q (q (q (q (w 0x145c0fa89cb0a4e 0x126c0b7858112ca 0x7142fb871d092a 0x8020b7c5a30bf6) (w 0x1c1434485111392 0x62439f87410506 0x1c4405280df206a 0x1c7424a849b0656)) (q (w 0x149c2d185f70bf6 0x145a2c0c86f028a 0x7c40fd832b0dde 0x126c29381450b02) (w 0x17ec2fb871d092a 0x2d146d1432b8b46 0x1cfa2c0c6cf136a 0x211c45885811b66))) (q (q (w 0x17ec38e8be503e2 0x361a2c0c16f0b46 0x201447e88eb025a 0x34c439f486f904e) (w 0x7fc458871d136a 0x17ec0e2858110de 0x25960b7832b0b46 0x23f4423812d1a21)) (q (w 0x21bc0fa8965104e 0x168c2fd81c50b02 0x22c2195c32b02de 0x20140e28581941a) (w 0x209c7f9889890df 0x211c43789c517ca 0x24242fd8585033a 0xcac285816f0a1a)))) (q (q (q (w 0x168c39f83710bee 0xedc100419d8e3a 0xedc0fb8580876f 0xede1b88805038a) (w 0x1b741db8a0d13cd 0x1c7439f8371033a 0x20142fd81c50bb2 0xcac285850d1212)) (q (w 0x6760b785a30bee 0x142c0ce870516bd 0x168c2fb816f0656 0x1b2c1868d0282df) (w 0x73c0e687fc833b 0xcae1d58740861b 0x39444d43ab8cfa 0x1c447543b79132))) (q (q (w 0x3943f54581900a 0x21be22285548ffb 0x1aea4b2c5cd1ad5 0x158443749b589b2) (w 0x1cc43e486f8b9a 0x32da4e4c157150a 0x39424e5c5610b9a 0x30b4452406f80de)) (q (w 0x640098c6b082e 0x22024fec561002e 0x3946834a2b987a 0x25c0be4a6d987e) (w 0x1b9c2aa4ad3823e 0x30463878c1097cb 0x4c2e685ff09a6 0x2be40a0813f15a6))))))) (q (q (q (q (q (q (w 0x16a42b181fd0eda 0x1162569c5a30b5a 0x1a8a57cc4cf002e 0xf9426986d5184a) (w 0x30442aa895107a2 0x2be43b6870f173a 0x158c0fe876d0bfe 0x173c56985a30b52)) (q (w 0x106420d8b0087cb 0x158c00b80190026 0xf9438885a30b52 0x7f43c883e51662) (w 0x1e421f2c76d0ac6 0x1e463b6856303fa 0x106c569c70f0aa9 0x5c00c8af98832))) (q (q (w 0x158c27f85e91c1a 0x17fa2f4c5a30b52 0x158c0fe8b018b9e 0x17a41f24c3d8eda) (w 0x2ca1f2cc3d0f22 0xd3442140b38b9a 0x1db40fe83e516ea 0x17a62e4816e87cb)) (q (w 0xf923c8c1051435 0x1b3c81343e58d26 0x2dd6387901c8d27 0x6400b841b185a) (w 0xf9457789cb0026 0x1db40fe85630bd2 0x53637a814c87cb 0x15725c5c6d91715)))) (q (q (q (w 0x50a5ccc9cb1732 0x1b146334c3d801e 0x1cc436087328d8b 0x134c35785128d83) (w 0x353a357c75b0eaa 0x3fca398c69b08a2 0x7c0a84c55871a 0x2fa43d24c6782aa)) (q (w 0x33344534d0399ee 0x1c3c2e7849c9a23 0x18740178270893b 0x23c44b4d31844e) (w 0x17473e4d6b8ff6 0xe2c1084da39276 0x36ae33286c08423 0x14cc02080231431))) (q (q (w 0x28660a881570a72 0x383616a82d70f45 0x1bec4358be91ce1 0xc3c0218e189c1f) (w 0xd0c1a38c6702aa 0x155270ccb951916 0x1552738c6df0dd6 0x1faa76dc4190836)) (q (w 0x10b46634ff38b26 0x2b7c202501d99d6 0x40ac30d502783ee 0xc7c191820f0d92) (w 0x39447f502b8706 0x33063788cc0a06b 0x40de1a58a731ed5 0x40e62ea85d31da1))))) (q (q (q (q (w 0x159423d8d832051 0x360e2258711064e 0x40a62e7896316e9 0x384a81dc38307b5) (w 0x158c2ff4e138cea 0x40fe2e78c10a07b 0x155a3bac6f50ee9 0x1d7405e50418baa)) (q (w 0x16ac3e650438e36 0xb963d782e48f9b 0x1ebe0bb8e8506a5 0x14ca6fec0f51bf9) (w 0x6e42f34e858a42 0x133c22c50458bbe 0x4126074817ca08f 0x40f2825c6c30a65))) (q (q (w 0x2f0281ec7670b9e 0x50c2af4bc183a2 0x31be2c58c6ea09b 0x164c538c6f114e1) (w 0x414607c904aa09f 0x1b0c5a750538de2 0x1bd482546c38b3e 0x3ede7db8456a097)) (q (w 0x19941058fb10e59 0x158c0e788229f63 0x173c20d841915a6 0x2b4c0eb8e2495a7) (w 0x2b4e2498499093e 0x1fbc7fe83871d69 0x1df43ec83bf093a 0x3bc07e815500ce)))) (q (q (q (w 0x1f84700812102a2 0x208c569841b16ea 0x173c3f58edb0ac6 0x3ff6206870f0832) (w 0x1e9456e83770fdd 0xf7416e82d706e2 0x1de40fa8ffd07c2 0x55403880671002)) (q (w 0x3e407780fd1e56 0x158c411815101d2 0x3b6c09087e10fd6 0x1f642e78e0116ea) (w 0x126420c849f081a 0x1c3c569841b0926 0x171462389b686ef 0x157c0908b791746))) (q (q (w 0x10343ec8ccd0b76 0xb74387841b0832 0x389456983e105ae 0x127c249849906ee) (w 0x11f42dd8df2988f 0x1f6470c4ccd8aaa 0x1594411812b081a 0x311c4d48091199a)) (q (w 0x1c3c20d8419082e 0x1f7416e80b11002 0x389456983e105c2 0x127c249849906ee) (w 0x21821bbc3c70fd6 0x106420e863d0c62 0x3bc07e877c95a7 0x10144eb840a988f)))))) (q (q (q (q (q (w 0x190c50e8c0c999b 0x1c246064ffd8d4a 0x257a82ac6431ffa 0x164c2ef505783a2) (w 0x20042b28ffaa0b3 0x138c27784f31352 0x126420c8417093e 0x193c3ee4ffb8926)) (q (w 0x1fbc79587611c6e 0x2ed42ef85930b2a 0x38947fd85bb06ee 0x127c24984990b9e) (w 0x378c4c0505b8fd6 0x20041d6811d03e6 0x3cac38d8761138a 0x2a2c3f784f30b0e))) (q (q (w 0x1fac61a85e50bc2 0x389482d882303a2 0x2ed435285bb0b9e 0x124c24f849906ee) (w 0x106c20c904d1bc7 0x416e0a5904d8e1e 0x41145de85930fdd 0x210c50e505d877e)) (q (w 0xd0c18488950e12 0x59c0b187eb20ba 0x1a9482d8d651ff6 0xddc5da8417083a) (w 0x1554249849f0932 0x10646f1855f0242 0x50a0b1c70f0836 0x58c71281678ac6)))) (q (q (q (w 0x157c249849f0932 0x106c20c8de30aaa 0x19143f041638e1e 0x58c3ef904d0aca) (w 0x106c20c8de30aaa 0x399c56941638e1e 0x105c3528c0d2062 0x127c0b18a6d187e)) (q (w 0x3ff2569c4990926 0x29b420b841d0e16 0x1264249849f02c6 0x1c2e18d8ad30c12) (w 0x105c20e87fd20a9 0x126424f8163187e 0x58e38588950926 0x35d2385c5cd1ae9))) (q (q (w 0x7f44c447fd8b92 0x1c8c34f8d4e9313 0x1bbc34786e10e42 0x1d7c0b7469f8ec6) (w 0x11ec68a8a1c95a7 0x43c08b87f29a2b 0x20403c87f29bc7 0x1ec04387f29ff7)) (q (w 0x34f408289f29ffb 0x3c2c3cd878aa063 0xcdc3108f6a8f37 0x1a4622886908c43) (w 0x155a785c2e12075 0x31ca26ec4d909ba 0x114456b4f6b9f9e 0xd3c6ab4ad78e22))))) (q (q (q (q (w 0xa6c14a83e29f9f 0x2a5e0338a96a077 0x692826c76f1e89 0x64282ac0d901be) (w 0xdec74141918afa 0x84407680fb20b7 0x1bc41a289d11446 0xc24660505d8612)) (q (w 0x178426584f4a0bf 0x2afc0d750618bce 0x7846e841a7834e 0x37460ef83e2957f) (w 0x172405250638712 0xd2c17d826ea0cb 0x229622588a4a0cf 0x3e4c2428501143d))) (q (q (w 0x1b2c59d4a1f8862 0x300e1d38c02a0d3 0x2fba6b6c1d31ad9 0x23542f3506b8ec6) (w 0x19fc7d4506d8b26 0x41be09f855a9f53 0x30b661684450025 0x264c44a8a7914c5)) (q (w 0x363471787111e9e 0x3f9c4d887050c0a 0x1a941db8a7996ae 0x13442598ed0a0e3) (w 0x13fc76844d18aee 0x16ac1b050738a12 0x44c0ba4361892a 0xb3e16780b8a0eb)))) (q (q (q (w 0x41de0a0813f1129 0x3b4283cc2cd0519 0x17a45788f8d1f4e 0x13f42838ed09f4f) (w 0x1af41559078a0f7 0x101a83cc3630d7e 0xc3c741507d95be 0x7bc5b78faca0ff)) (q (w 0x42060e5883c96df 0x1d4a841cabd113d 0x92c76883d10e42 0x368c12b8c490d1e) (w 0x1814752870d166a 0x194432088971142 0x93c35286491896 0x22744f2903c9893))) (q (q (w 0x37142f04ea587aa 0x421e2818cc2a10b 0x28161768b391409 0x39a844d0631079) (w 0x1c44348508b862e 0x423633b8ea88d23 0x1162847d03912e5 0xb3a848cca7189e)) (q (w 0x19c3bc42cf89be 0x142c4d8406780da 0x1934453406da01e 0x14342889093912e) (w 0x2343288874a12b 0x75c4485097912e 0x134450b87612133 0x179c1db870f09a6)))))))) (q (q (q (q (q (q (q (w 0x227284dc58709c6 0x134c268909b1822 0x72c2f34c11876e 0x20f42c384e32137) (w 0x22742598ed10b4e 0x292a608cc111f1a 0x20727c6c89d0b0e 0x3e3644e8f8d03a2)) (q (w 0x303a84ecf531121 0xa32024c0270092 0x3b6408680e7062e 0x1d42607c437112a) (w 0x21d47c986b10d56 0x228462889b10c82 0x156465390770896 0x406a7c9c70f0aca))) (q (q (w 0x3b84089809b06e2 0x484364908f181e 0x8d412283470682 0x368c1df88750d66) (w 0x19440f686ef1cfa 0x403c5b390970d5e 0x3e4c44b85150a26 0x22a426885870e1e)) (q (w 0x15ec2bc8f8d0afa 0x16d425985b10936 0x368c22b45799822 0x403c5b384579276) (w 0x38dc43a46af8a26 0x289c44887651892 0x1ace271850f0ff6 0x25440b18adf1371)))) (q (q (q (w 0x88411382451dd2 0xbe41a8827704ea 0x2d5c84e86730122 0x229c28c8fe71362) (w 0x15e444d86af0d66 0x126c2bd857d1f1a 0x161c44e85b10b6a 0x37422bccc110966)) (q (w 0xb8c84446af96c6 0x142c76888a70b4a 0x42543fd84b309ee 0x1ace60888a90af2) (w 0x193443a869f114d 0x1acc4dcc8970ca2 0x1ace2bc806d09a2 0x10241b18ed90779))) (q (q (w 0xbec4d9840b1c7e 0x53a1dec89110ea 0x3bfc0ec8071025a 0x169441e83bd103a) (w 0x194432688a720f6 0x3044259889716ce 0x1fec2f885eb0bde 0x226444d8579212a)) (q (w 0x36a440e414f8d66 0x47c56043bd907a 0x24c4d98a1f08ea 0x2d5c2d2864f077a) (w 0x142c76888a71fce 0x226c359814f09ee 0x226460888a90966 0x53e2bc85f10bd6))))) (q (q (q (q (w 0xef627b8d291da1 0x15e4036814f1372 0x16c20a7c4b309a2 0x3a0c1a244d18936) (w 0x1bba2bcc6cb0a42 0x75c2f345ef8eca 0x26e65b189448d67 0x2572513d047194d)) (q (w 0x134c2678b6392c6 0x178e27985e296cf 0x2d92607d0390ddd 0x303a59cc76b1672) (w 0x1c6c3ae868f1c4e 0x303e62883b714f2 0x53c608cfc71da1 0x2ce484386bf0d32))) (q (q (w 0x303c33a876b140a 0x304234cc3b714f2 0x421c35f814f09f2 0xedc53c8c0f0cea) (w 0x13e61db8a790eba 0x237c32086051141 0x15842f448df90ea 0x2ce61db889d1d12)) (q (w 0x802608c1eb1fad 0x3e9c2d48c2d1df2 0x2ce42b08a291eaa 0x1a64838889d1d12) (w 0x3c6438f82e905fa 0x303c382867511be 0x304427c83b714f2 0x13e446f82fd0ff6)))) (q (q (q (w 0x1c1433a86991122 0x8061db8a79181e 0x103a27cc76b1409 0x3ee47de4699804e) (w 0x1c3c7dd48df8e1e 0x1a642994a058ec2 0x1d8446f4a298a62 0x2ce603e847c94f3)) (q (w 0x40ca607cc050901 0x2246674c118b9e 0x1f4e38787d2999f 0x38ca6c4c50f1b11) (w 0x17543e94dd185fe 0x10845444e338d2a 0x38fe1e38d369513 0x227c1008647112d))) (q (q (w 0x20e0418bb69d13 0x22744f288db201d 0x164123835107aa 0x540c9811e91b7) (w 0x16403d8173001e 0x1d944d84bb786a2 0x165468e4f8d848e 0x3e9e44c889b1f27)) (q (w 0x13c42f385951131 0x3eee0e58201112e 0x355a7e3cabf112d 0x3eec4548fc7023e) (w 0x545db81f90ff6 0x64c02c8351001e 0x166c68e4bb791b6 0x236c5db8fa69f77)))))) (q (q (q (q (q (w 0x236c71b883c91b7 0x280c4d848db9f1a 0x2ede46d807b06a2 0x2edc1a8867310cd) (w 0x219c326889690cf 0x1ec46d8a03114e 0x3d1c4c4486786a2 0x53c2fd48db92a6)) (q (w 0x1c3c622414f8bfe 0x280c06e8c249407 0x28a25dbc76b0e1e 0x20f2514c51d0b7a) (w 0x1d9c0a749b99372 0x29927a3c5cf184b 0xa4c1f04a6583fe 0x361e0f38d869f1b))) (q (q (w 0x3b447d3c72118f5 0x2fe63b28bf89f8f 0x1d546bb82cd142d 0x13945e54d778e36) (w 0x40ce1b58a76a037 0x15262a4854d0eb5 0x7c4008811306c1 0x15363028f4e86c3)) (q (w 0xd601a84bd086d 0x225c42281151049 0x24c2258c709e9f 0x1d443918f18a073) (w 0x112c60750478d7a 0x29da607c565064e 0x50a14fc363053e 0x173c2aa8b230a52)))) (q (q (q (w 0x1b3c61c4a778e1e 0x844e84c398da6 0x1312552caa501f6 0x3dc42444c59bd6) (w 0x41c644d8deb9052 0x3dc44b8ff10ff5 0x1be637c8c6e9fe3 0x48e09181291f45)) (q (w 0x22c2295c52b0e49 0xaac19d47259946 0x31be384822b0c32 0x1fc2651c70919d1) (w 0x149c51947f182c6 0x33a608c803c9467 0x1c2411684330c3d 0x42267bc86c29f47))) (q (q (w 0x1fc2829c59f20a5 0x20a2088c1110232 0x220208cc82701ca 0x230284ac87f01ca) (w 0xc844648ac39586 0x74c40450978dee 0x246455a8848a13b 0x211284fc8fd1136)) (q (w 0x428647588fb156a 0x21fc4478ab51075 0x147c2c78574956b 0x428e16f90628aeb) (w 0x429620c84170901 0x26da853c5030909 0xf7439982b50956 0x42a667b8be907c6))))) (q (q (q (q (w 0x110e221879d1e6d 0x26642e58eeb0e75 0x1c6c3868b310ea2 0x52c07583b11826) (w 0xec63b480e50e4e 0xcaa059c1ff0165 0x314c709432b8d0e 0xeba343c6751d52)) (q (w 0xb64470862d048a 0x1c2411280391b9e 0xe823cec34f0c0a 0x58a470c6e10e46) (w 0x1c241168337062a 0x7d46134c538666 0x1bbc15f8a429b9f 0x18941a34e13a0d6))) (q (q (w 0x3852775c1331752 0x12a42f085e50b16 0xd0c79b83449c2b 0x1c143af8d769e6f) (w 0x14a444a50ab8b5a 0xf6c14a872ca15b 0x3f446af50af870e 0x31063b38c409abf)) (q (w 0x388a569c5cb15a5 0x1c144b84e238506 0x3ebe1d18fae92e3 0x3b3a3ccc5ad0f31) (w 0x7f481e4ecf8ede 0x25962b08964a07b 0x41ba3fec5270ff9 0x1584452506f8a52)))) (q (q (q (w 0x2d9e2ea8b66914b 0x38ea145c6fb0515 0x1dac5b24e3b8ec2 0x1d362d6874c96cb) (w 0x3e2a108c6fd0421 0xa7c83c4f8b8db2 0xef628083bca0f3 0x110a5b1c5d516c5)) (q (w 0x1bf477b44438096 0x3d963838f649def 0x3832645c3c51915 0x15943d7427d84fa) (w 0x287e0458a1e8f5f 0x49a706c0711ca1 0x9f470d41279a3e 0x340e5e88d0284fb))) (q (q (w 0x15e24e4c14b1391 0x78c2cc44138826 0x16665e890a88af3 0x33c06382c10171) (w 0x24c2b38482818f 0x23ec31f89368583 0x386e6c690a49a3f 0x18e44974e518ce6)) (q (w 0x2c7c41250a9926e 0x20bc71a863f0ede 0xe8c5398a630592 0x41aa858cddb134e) (w 0x330c76850b38a16 0x26c403682fb19a2 0x386a85ac767201e 0xe6408f4e1b9ed2))))))) (q (q (q (q (q (q (w 0x2d5c59d8c8c9ed3 0x3da450f811316ba 0x24c1a8847502fa 0x7f42b3851d01ca) (w 0x223c3278940943f 0x42de21d8f0e9ed3 0x42dc0ba847312a5 0x113c3f8810d1ede)) (q (w 0x357c0fe8567088e 0x3da428e8b3b1fb2 0x11ce50f8fe701ca 0x331c30280151b75) (w 0x169446d49539abe 0x1fc403e84831ad2 0x7f42b3847312a6 0x3da428e8b3b1fb2))) (q (q (w 0x11ce50f8fe701ca 0x224089814902e9 0x3f642398011001e 0x287c7f38f691676) (w 0x159c28e80e50a76 0x3c3c0bb447383fa 0x10ec22787f1021e 0x2c5a46dcd5f0ace)) (q (w 0x236c4a987f115d2 0x159c6638d5f0c0a 0x1ce411787f091b7 0x24c5608dbf08ea) (w 0x11cc1a68e2b11b6 0x46a239c56703fa 0x18c246dc4730732 0x236c31089a50da6)))) (q (q (q (w 0x91c4fb8fdb072e 0x1fc6df8739089e 0x2b52310c34b0fe2 0x2d747838c8d01f2) (w 0x39467088db93c6 0xd2c239851d0dea 0x236a4a9c621002a 0x236e28e86f501ca)) (q (w 0x42c250fc63d126d 0x269c030826f18fa 0x8946ed8dbf066a 0x254c07488db0e12) (w 0xd2c2398621062a 0x22c6df88da8c43 0x3502310c4730c42 0x14cc25681530f12))) (q (q (w 0x1e264f086f50a3a 0x35c5c981bd0f15 0xc246cd8bfb026e 0x14744f1881d0c12) (w 0x35c28e8a3081af 0x93c31080e9000a 0x20da06bc45f08e6 0x6f600280e508c6)) (q (w 0x252c00184cd081d 0x4b4001cd410f12 0x93c3108ab08f17 0x3ec430d48db8a3a) (w 0x274450d820f0e52 0x278c40b881d03ee 0x161c0de8b0b11b6 0x39429a8533083e))))) (q (q (q (q (w 0x35c12784730dea 0x35e28e86210cb2 0x41c184813b1e01 0x3bf431e881d01ea) (w 0xd1c0dc81548e53 0x13346bf804b008a 0x3bc0998d93151a 0x18f428e872901fa)) (q (w 0x3fc45447299dfa 0x1ca406b48db906e 0x35e310847308be 0xd144e882550481) (w 0x188609980ff0612 0x133467e803f1b75 0x35046c988330876 0x3f40998d5f0c0a))) (q (q (w 0x182400286c901de 0x3fa40728f69198e 0x35c22f84731fba 0x4cc07e80ef1e02) (w 0x35c2398fdd1fa2 0x163c001472988be 0x1ca429a8533095a 0x1824099851d0dea)) (q (w 0x3947b484731fba 0x35c663845f1fd2 0x22fc327887681af 0x1ca6748902a88e7) (w 0x1e224a9c6f501fe 0xc1c188833701d2 0x1c3434e853d075e 0x364c546843b1a9e)))) (q (q (q (w 0x3f9c38483590266 0x52c6d48fd912a6 0x18240728f690a3a 0x11cc6638d5f0c0a) (w 0x1e3400380008a7b 0x167c2c789850f86 0x345420f85310b3a 0x35044a5843b099a)) (q (w 0x1bd422f851d01ca 0x12bc3804001800a 0x167c29886c1000f 0x23c4c3890206) (w 0x3da47e88fe90276 0x14f47ee856701ca 0x3f9c302870901ae 0x260a000cd5f198e))) (q (q (w 0x7c43e6843b0b76 0x107c7ec8a1d1a2a 0x1c2400089e1169e 0x3947b4851d1fce) (w 0x159c6638d5f0c0a 0x606b853d1fba 0x323a394c6f50e51 0x14bc7048ef70cca)) (q (w 0x6ba3c6c383083e 0xa8e56381a70546 0x82e1058cb9034d 0x5d24a9c955034d) (w 0x11ae23b846b1ed6 0x23a42e580190fe1 0x1b3c23585f904ae 0x186c30c901d0862)))))) (q (q (q (w 0x14c42c382a30416 0x7c439480e90f1a 0x418d8b3b1fb2 0x11cc29e8fdd0ace) (w 0x331c6af8f690c0a 0x1bd407280d70a3a 0x3f04351875a8003 0x1b446aa87f10ce6)) (q (w 0x4052151c2810d9e 0xa8c677446b99ca 0x405a151ce650442 0x254c23582a30e9e) (w 0x161c27b850d0416 0x16ec29882c113aa 0x35044a5841f0876 0x2b046f7812102ca))) (w 0x1bd407280d70a3a 0x440880930ace 0x547 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8855450575808936730709),(1,144296340750057511544846021669590103408660),(2,67),(3,32946918257610494450909188),(4,1108005919353659542),(5,1099005318040944804),(6,1769950938648330244),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(21,846777897163235461),(26,13423386765),(27,9002857885867424759941),(28,9003042556543166087317),(36,21460979183044415166013461),(40,999917878961578119),(50,14647097636780345917465),(51,14647043593583743614985),(54,1035951623380566068),(55,22541666271249),(57,900803498021822473),(65,62870636635070971340005509),(66,7969916788280344584325),(82,9076798003793396162710),(87,1067447680156934276),(88,508960088569397265),(89,77379554463065167384551569),(93,1013430877135978650),(94,9445872513900143747260),(99,62871743399174749788635270),(101,1139516820744765464),(104,25388475337674377253666820),(107,8855450575810614452309),(110,1139545961829769405),(113,4362567705),(114,16979255381),(117,1139537711398584407),(132,1139544861647274177),(133,1135030266232406171),(136,1080963426908545158),(140,139102583455768),(145,262463238002884740209696759812),(147,594280740356436313128825266197),(158,51682885386247),(162,1139534415481462938),(163,85772108734599),(166,1474677),(167,77379554490087313092378676),(177,80273342496881),(178,60755754392562064010436690),(179,8302012232496072245382),(183,9445872500154973249752),(191,9445872513900143747292),(192,968373436022988947),(199,139103590424749),(200,121508518387858),(206,2028451431934945550567630908325894),(209,12818505781),(211,5111711971772587458231506138464396),(222,45943756415315583569297428),(224,8254898198),(225,81919455436868),(256,139101711269940),(259,15089819494550180372486),(260,224307217989731),(261,5111761502976050173715964948095124),(262,139104396042430),(264,562979093835259945),(267,454899300049461268),(268,454892702778163205),(269,10773348923201055662084),(279,69823878770930478168055943),(281,9039904516195933970589),(288,3763527633344072458260),(296,4279937393165282484265),(297,123160269340877),(299,127008761307337),(318,152464114477142015958780081212701322723377),(319,1806001728584532012),(322,508942496181723153),(324,391852204606300167),(325,68726725238869),(326,12483674284),(335,12819341489),(337,4868335438648505423759012069564501),(340,140751515803838),(347,8892344072204908527752),(349,65289410679057909309161607),(355,13825794191),(359,16040190086),(364,8449455562006065258644),(370,119687788433222472697184272),(373,106115355779217),(384,68723839246356),(385,122601385664537),(386,14965989461),(389,2353007121981125211345342355881990),(390,105562780213273),(396,12081062043),(399,32988905898004),(402,5922750836580945777829956307550212),(403,1040449724912705683),(404,9445872508951536042172),(405,9445872497405053116589),(409,846777897163456660),(414,77380587377133459514589332),(420,1139543212379652149),(432,1013422626637553797),(434,4990042282019735149658621567631559),(438,9002880402216092672153),(442,2292174755704676234238833056808989),(443,7932757550916841644097),(446,563013731270221853),(450,292763115857379348),(457,307041168638452088749129244700),(458,15944596504596),(460,1013416031379857565),(461,139103724642493),(464,1040455771220181161),(469,9445872508950931841197),(471,103915996954781),(472,9335137995815922622489),(474,139100905914525),(475,139102583685172),(477,9261130317297867784340),(478,69823768085966836477624372),(495,851216067862069280),(498,1139534415212847257),(499,56629010014249),(505,10133946421),(511,8892371098750474723463),(518,80273342496835),(519,262473514794756239832910438404),(521,262468981064588178354757353476),(522,1085491220020134095),(523,108311694327940),(524,109411205955716),(525,116008275722372),(526,124804368744580),(533,11953940561512800755716),(538,125358017413317),(539,112163609419908),(540,68916446482413364322566276),(543,262474421489161483201370275844),(545,30830486416546752706707495),(555,8892371100950370828488),(556,1035941177416278150),(557,1035945575462789254),(558,1035945575865442438),(561,32039744336098753486462996),(562,3579082729299831693337),(564,8449622213886123122823),(567,8707894637619850805385),(570,7969822190145161552008),(579,9445746396616225120464),(581,8302025743298712903840),(582,77379554490087314971369617),(583,15053020595190753755202),(585,112709740839044),(587,1842023930479697924),(588,113809252466820),(590,139103322169534),(591,120406322233476),(592,56630687973383),(593,9335065917328211648672),(596,53332622811168),(610,40546241087151246336802813209816236200),(616,1135030266232430796),(619,51683154124822),(622,1076479072627450006),(636,1139543212245393585),(637,8043721778971679006760),(658,51682885181459),(661,74357940935341589365407891),(668,50583239688212),(676,9224444012877531635902),(678,1139537714687090857),(679,53332488618001),(683,999917878962077846),(686,1013428127551529110),(697,522469789684899860),(698,563001636575420442),(700,279806488991789446951831347229),(704,900799095948648457),(710,436899197472735261),(716,20771540421461505156066319936027852832),(720,4381478367606713826228097866858628),(730,138553499295900),(732,6198795139233184546856),(739,6107619353),(753,4169401061505434361873),(756,9445872500154771898583),(759,1126032413497737409),(769,1139516820744904852),(771,15436906723),(776,122105677222655503794348064),(777,125358687567945),(778,125358688501846),(781,129757741613220),(784,459414996452286489),(787,5071206587893929989214439466221718),(788,75566940564452161588019367),(791,124809201172684),(793,130857387475110),(810,73753182900152591254454440),(812,98963227844690),(814,68725584339004),(815,8302030241949530955840),(816,1139516819939524761),(817,64987179224159200287596694),(824,13429734148748914294828),(832,9445872513899338244253),(834,9003042556543501705380),(835,76473561187227784720392392),(836,1080994217999302828),(837,1135039063399170220),(838,1135037413527748780),(840,1085494519158989007),(841,1103503968993730758),(844,262473514794756239832910438421),(847,1085494518890610857),(849,1080995317645164718),(852,46731190542358),(855,54407417829795001012559889),(857,53332488618049),(864,68726725247036),(865,562996686692261908),(866,68726725247027),(870,63778855731250),(887,1153058959735447774),(892,563009333828001883),(896,30225949719762040749342724),(901,74357239914028594649227399),(908,1139543212245663940),(914,864776898751397949),(916,69215615250815848827756564),(920,127008761372879),(924,16108011748),(928,1153060608667254972),(929,9335151509363719110844),(930,53332152991769),(933,53332622876701),(934,9335151503314123161757),(939,140753462083774),(940,125355601207437),(953,1751936540138848260),(954,436895898602283028),(955,1751958533056086060),(956,1787965337157812228),(957,4612100396326377136148),(958,1823994134176776196),(959,1842008532686258180),(960,1008898681883779112),(961,178283314408939000453610389508),(963,436899746557763616),(964,170160459294859547969325891956148514471942),(965,17614299407966004827251711629588635668),(966,69215615241799853479993365),(967,9335137994716412084412),(968,46733271146525),(970,2662693),(971,3186983),(972,9335137992517186986129),(973,262474119515960996575674957843),(974,41875570517268612664475460622926291097),(975,3350823),(976,436884902144081945),(977,2271892346101135253292025345753104),(978,1783483730447679532),(979,539807146539145395109910225044),(980,1819512527466643500),(981,1842030525603495980),(982,139104396026076),(983,532374972499509613531246018708),(984,262462633392378466706752110620),(987,3350845),(988,74355579292674162839781428),(990,3252549),(991,1035947774888738984),(993,262474119257666047147497807878),(994,8855342471824217809008),(996,14942340130748496445506),(997,14610298737421724516418),(998,68010268680581851062206621),(999,3252585),(1000,3318097),(1001,1139543212849610967),(1003,8264843959344669401113),(1004,80273342496875),(1005,8892362091551219982469),(1006,756685010740740136),(1007,1026900988382969956),(1008,900800198816596040),(1011,2990417),(1013,80273342496852),(1014,864771401797632064),(1015,1134987379439861884),(1016,131951194325124),(1017,963850593599782998),(1022,9076811514592278274183),(1023,7969930299079092674713),(1024,657604719426961424),(1029,6678482547141717557264),(1032,8301940156211544694937),(1036,1139543212245295261),(1040,7969957318477028204677),(1041,684627416702812184),(1049,563017029469773901),(1052,8117436686676624883865),(1056,9445872506202152755387),(1057,9335083931726922555552),(1065,1139544860908855453),(1068,9335083926778918805640),(1069,1031423831812808851),(1070,68726255427661),(1071,1013428677843796115),(1072,1035908187637710950),(1073,4362461201),(1074,1135039612551176399),(1075,7121253953303814922292),(1076,382843355748802580),(1077,563000536661000252),(1078,132506654974145),(1079,9076811512392852299977),(1080,633901773785923822537653264552),(1081,1085473625417883808),(1085,1008886589873487968),(1093,53332153114649),(1098,810728206269186100),(1106,8892371098751414640836),(1110,5839003701),(1118,72543851193610551338541168),(1122,1139543209829458101),(1124,1134992872366907445),(1126,15302459433),(1127,77380587633869974691815598),(1128,19275956037725488262696618093675855876),(1129,869278299288141848),(1130,68725181653069),(1132,463918595274448921),(1133,9297969744653746610197),(1134,9335137994716411928752),(1135,9445872502353526644929),(1136,138004212842665),(1138,9445818464106740195533),(1139,4612208489316181753924),(1140,123710025072775),(1147,68916889154720540321357977),(1155,77380587615855029379383470),(1162,8302039249149590962200),(1168,747659117976141924),(1173,9445872498503692230835),(1177,8892344063958369992857),(1181,132506655170758),(1183,125355601100824),(1185,4362567712),(1186,4362567709),(1187,463924093772251215),(1188,6936804533563372576901),(1189,51682885672982),(1190,6383316631413488566420),(1191,76171551048213166906933438),(1192,12953575596),(1195,382838957635182617),(1196,46733271146521),(1197,1013428127148458119),(1198,972895731106570438),(1199,382835107532316694),(1200,328798508603850769),(1201,140753462083795),(1202,9445746396616157946057),(1203,4362567728),(1204,51682885394454),(1205,4161183766),(1206,5838979125),(1207,77380144857966262831538351),(1208,1139536614974398665),(1209,999917878962176150),(1210,5839142982),(1211,9335137992515777699993),(1212,4279914870218672021529),(1213,2150098845719558045365482201071620),(1214,1067421288924741716),(1215,833265447134036008),(1216,1139544860908855484),(1218,119688268305299409180672066),(1219,139102986444981),(1220,8302034753247350628505),(1221,977365238222061640),(1222,977365238222078024),(1223,8191322753158112985223),(1224,1139545961830031567),(1225,9076838540038265970854),(1226,8523368657784919367830),(1227,833265441161150488),(1228,1139534415615606868),(1229,9445872497403442348204),(1230,8191327264457945718919),(1231,7969862734086948462728),(1232,1139544861244620988),(1233,126459139850336),(1234,1112492474403037332),(1235,106115355779241),(1236,981897982156275784),(1237,77380144655277889508679840),(1238,77380144799410671112683673),(1239,46732801245209),(1240,131956831846452),(1241,833250047998459944),(1242,77380144848943670346965168),(1243,262470492037476332793191841836),(1244,810733703222796340),(1245,9002857885867424587923),(1246,77380144655278989490192553),(1247,968384434159108228),(1248,1139543209829376169),(1249,88255274563517779733061636),(1250,9445872513898734166197),(1251,596755108429326488274870673543),(1252,7379454313388203778068),(1253,9445746393866841956512),(1254,633901773675207332047424520352),(1255,105007722922016),(1256,3557064724),(1257,689132662241525788),(1258,972890232944377992),(1259,105015844151461),(1260,7969930299079226892441),(1261,1130525566757953671),(1262,9445872508950931939516),(1263,9445872508949925167261),(1264,47834460618772),(1265,131956697399320),(1266,6641553030194527731764),(1267,725163659089313856),(1268,7895931627206777421888),(1269,8892199939422498881672),(1270,725165861937872960),(1271,9335052421375286984858),(1272,77380587521269540660576461),(1273,522464290582978580),(1274,9335160519309470924981),(1275,8523301086745796616327),(1276,9445872513899069612189),(1277,77379554463061318557016224),(1278,68010121102126211715899504),(1279,869294245496037512),(1280,1139536614974398628),(1281,1085489570416959660),(1282,9335178527112857051329),(1283,1040445326731427912),(1284,64987179116064012466552977),(1285,65289410679057909309161617),(1286,508942496047562769),(1287,7969822186295728988181),(1288,65288783381671362859958405),(1289,562979093835186205),(1290,4280059002999605207060),(1291,1153060609338491102),(1292,2353021985120352418747715929972756),(1293,4026966036),(1294,76171329727819428086251716),(1295,138553901154417),(1296,139100905971886),(1297,63775701377060),(1298,8301904131263621701780),(1299,69521315274641193368617094),(1300,157908632550740746630493008076852240678984),(1301,125358688239702),(1302,76473634987712128386293907),(1303,4161183782),(1305,76473634987712128990503090),(1306,7084410015749225414812),(1307,436895898602479645),(1308,9445602264932790042685),(1309,508960090381426720),(1310,77380144857956366622785709),(1311,1153054011731607725),(1312,77380550699847784177729740),(1313,16845750444),(1314,51682885550105),(1315,454914145604223049),(1316,810733700538114069),(1317,114905475416096),(1318,1067421839351775324),(1319,9445602263833815408807),(1320,414377898519330836),(1321,77380550699847784177467564),(1322,184665178586136593),(1323,74357940935341591244529842),(1324,4612100396326712680468),(1325,83015275585556),(1326,563017029335531597),(1327,81919790981188),(1328,6641476438213530296372),(1329,1040433780048076967),(1330,68009752068145200797679752),(1331,1026930671908069381),(1332,4612100396326712680473),(1333,475423382946137693177195593753),(1334,1139530566855147724),(1335,7121298999747529801761),(1336,563009333223923732),(1337,106115557138606),(1338,563013731270418492),(1339,8302007728899599040646),(1340,1139536614236217537),(1341,7379400274594278998037),(1342,15436906537),(1343,382835108740366361),(1344,900799097895395409),(1345,16108011720),(1346,756683907134595081),(1347,7674552683927042113669),(1348,4280081520999218651209),(1349,436900846605959197),(1350,47834259308569),(1351,126459139194896),(1352,1139534415614607388),(1353,122602056810528),(1354,887272904441110610),(1355,40134322102279),(1356,81915763957782),(1357,4362387481),(1358,1153060609338491070),(1359,12819161110),(1360,3557081110),(1361,5570347030),(1362,29139205824517),(1363,62870636653085369849487502),(1364,4612208486565724725268),(1365,5839003686),(1366,6789122479188067024919),(1367,72845455238512379174199438),(1369,522464290046124061),(1370,9297915703652476403752),(1371,4362510374),(1372,671100122327326802),(1373,53332622934045),(1374,563017031214735452),(1375,563003284634443793),(1376,68009493773195773224362132),(1377,9298023790044271583285),(1378,67626274054214),(1380,1153054011731583152),(1381,77378373754333815486283921),(1382,55528894308372),(1383,9445602263833815285905),(1384,12818202649),(1385,139103322202328),(1386,4612208482718910226452),(1387,8523409190731657134287),(1388,9076811514592278274246),(1389,68009198656824039009681556),(1390,76472860125360946706358420),(1391,106115557081245),(1392,454910297112125460),(1393,73752887558569537844977832),(1394,77379554359465331444269213),(1395,5192920848324896149784143588851868),(1397,1108016365720846471),(1398,8449509611799938769065),(1399,77380587521266241387438240),(1400,77380144799408473029337248),(1401,77379554476576516559077533),(1402,65289410679057909577621637),(1403,9076870067985173766183),(1404,8191327264453851922564),(1405,9334881263145278742681),(1406,77380587498735597457416340),(1407,436899746758762513),(1408,9445746394417134698656),(1409,15436677161),(1410,2064501),(1411,95668787273879),(1412,8892371097102147199144),(1413,562997787881611284),(1414,1139544861982818492),(1415,56630687899713),(1416,77380144799411771899830473),(1417,1108012517093875847),(1418,1022420481855627428),(1420,1022418282630906004),(1421,9445859000898815402159),(1422,77380587521266241387331744),(1423,9445818464106471563440),(1424,15089914069593136472110),(1425,1013428677844189334),(1426,53332488675353),(1427,9445602261633180622909),(1428,16107995177),(1429,8449437547608159715461),(1430,8523368653936024158343),(1431,1013428677844287638),(1432,139103724904655),(1433,1080943079768596521),(1434,132506654875825),(1435,8892344072204908544136),(1436,65289669010057028514816135),(1437,562996688168853533),(1438,72846082666534654589804701),(1439,65289669010057028514816133),(1440,9445840983753674440876),(1441,9298059818841827450941),(1442,1153058960070918207),(1443,1153056759436238870),(1444,16107765801),(1445,4362510361),(1446,9261364533069014925476),(1447,562996688168656916),(1448,1153054011597578416),(1449,9445872511699845120186),(1450,508942496181780497),(1451,131956697628724),(1452,15302459505),(1453,15302459476),(1454,138554573095036),(1455,16107995220),(1456,16108011621),(1457,9445804941212290506950),(1458,9335137994714801250492),(1459,1153040266292764879),(1460,138553767559292),(1461,8389140509),(1462,55529364168745),(1463,9445602261634255134873),(1464,12012994582),(1465,7047444454062500708488),(1466,1013428127752855750),(1467,35737684910100),(1468,508960089911697440),(1469,1080994217999442085),(1470,15436677288),(1471,1153056210285240527),(1472,15301746772),(1473,12012994585),(1474,4362469408),(1475,1787965337627713540),(1476,123314603042287727034376258),(1477,1130522268155822230),(1478,53332488708128),(1479,490942942623146004),(1480,46731391868947),(1481,5838979091),(1482,4160954387),(1483,1071983719337238694),(1484,77379554458557169306640404),(1485,522470889196527684),(1486,1153060607727689918),(1487,17593863929875),(1488,414377897445457925),(1489,53332421550112),(1490,1080994217999442092),(1491,2147688468),(1492,47833453936665),(1493,15436677221),(1494,2147688456),(1495,9445872513900344877244),(1496,972895731106570441),(1497,508960090381475872),(1498,981897982156210240),(1499,9335151512112162595009),(1500,9076798002144061571095),(1501,62871559003799854209179781),(1502,1139545960554700990),(1503,995359295028215828),(1504,436889298781020182),(1505,4161159193),(1506,563003285440167968),(1507,138546250604604),(1508,2535588435189964629980699823538204),(1509,53331683303456),(1510,1010193228122421059865476087840),(1511,144294678971646624732480153884450944811036),(1512,68727262240860),(1513,563013731673063483),(1514,563013731270230075),(1515,1126030763626258622),(1516,7583834129),(1517,1139544861982597308),(1518,22542136057873),(1519,58035376132517817715196052),(1520,32988906012692),(1521,122608030015634),(1522,9076820523440800456902),(1523,563013731270139949),(1524,563013731270271035),(1525,782403796863485137507091390469),(1526,869298644079050780),(1527,1153054011261845680),(1528,1153060608667033781),(1529,990860094923604020),(1530,141304223629376),(1531,141295566585920),(1532,1085494518689046718),(1534,1071983720276877513),(1535,1085494518957662409),(1536,8892235975917911023752),(1537,8855504620655411175605),(1538,108312969494662),(1539,68723839295520),(1540,76473450488747290592059524),(1541,36876517584275186922176533),(1542,1026940575633997924),(1543,69823399088010775026008198),(1544,9335133491666540486862),(1545,134702322122836),(1546,522468140417458244),(1547,9999482905),(1548,122602056712224),(1549,436899745617936407),(1550,1108016365116571771),(1551,3355754521),(1552,75564874335441879278264467),(1553,1008928926910218396),(1554,68010268680575252583153716),(1555,8892344075504718184593),(1556,1139544862318362812),(1557,9076770979996205965462),(1558,981902929958609095),(1559,1153060607526084765),(1560,2271899778577775274351287710793772),(1561,8412530502476195242009),(1562,563003286044188704),(1563,46732801286149),(1564,134706349531302),(1565,562985691710398496),(1566,83573018345605),(1567,981902380337037398),(1568,123708951240879),(1569,1108016365452378302),(1570,1108018014384038060),(1571,14942245541958624911366),(1572,9445818439364438818857),(1573,125356406538292),(1574,8744783630414584029382),(1575,9076798003793396162695),(1576,126459139489844),(1577,69217939977471082215030897),(1578,68723033743385),(1579,121502545199136),(1580,46731391901721),(1581,563003284902903825),(1582,76170222544800060187263008),(1583,132504104681649),(1584,1112492474403037348),(1585,648571678293106761),(1586,9261364504478491115668),(1587,17593863946245),(1588,77378373745326615895974033),(1589,1080983771162443888),(1590,7969930301278451204229),(1591,8449626698792509481108),(1592,8412688185645274824836),(1593,9076838540037124849798),(1594,4094124070),(1595,972891882211819653),(1596,40546098991423035996804318118038642770),(1597,77380476935390587122335950),(1599,85765463941141),(1600,8523395679932774531204),(1601,6308945958),(1602,9445859000902238060719),(1603,815244452427931781),(1604,562996688168656921),(1605,35737282281494),(1606,131956697432092),(1608,4362485785),(1609,126459139260440),(1610,277331515718200808123054522372),(1611,157909629654286698483545790378371950616637),(1612,69519728665474378209755270),(1613,56629211316271),(1614,17614360195764927892965315670062546948),(1615,1085497268072218800),(1616,292766964148019217),(1617,1085493419445756077),(1618,85770296369245),(1619,120411020517574),(1620,7121289988698641997972),(1621,1108018014988288198),(1622,563017030878896181),(1623,1076486768202145926),(1624,119859250946199),(1625,436900846606229533),(1626,47830702170120),(1627,77379554490087314904653984),(1629,1035950524204638342),(1630,65289410679069454651039877),(1631,122601385640006),(1632,562985691106394148),(1633,9445818459157528420528),(1634,4415991295129868275898312370162379153788649478),(1635,16107995304),(1636,1085491219684073617),(1637,1139545961628442814),(1638,77378373745327715944538272),(1639,950370032562618505),(1640,1153054009651175600),(1641,508960090381033489),(1642,1004356048922083357),(1643,9076838540037326184583),(1644,6510272597),(1645,6308946005),(1646,126455112081448),(1647,68010268698602296885616785),(1649,120410953269398),(1651,53332488675408),(1652,59244043621148172366184581),(1653,16107765928),(1654,53332153073696),(1655,1099008066954502308),(1656,9445818463006959935664),(1657,454914145604149268),(1658,563003285842878496),(1659,4612208486566060204064),(1660,77380144799411770624311449),(1661,77380144799411771564171424),(1662,170158797759864815615706548080821821030404),(1663,5838782483),(1664,1080987620593991792),(1665,119688268350334854356123680),(1666,1153054010859184318),(1667,119860593524820),(1668,633883637721715640168799756436),(1669,1677860872),(1670,130302598054029),(1671,68725986992195),(1672,72542190441645131721768992),(1673,436895897662758937),(1675,1153054010657718447),(1676,815235655193903188),(1677,707149264137011284),(1678,53332488675357),(1679,138553901777020),(1680,554661821809682296806736838804),(1681,1153054009718333616),(1682,1946361876),(1683,9445818456958974894240),(1684,1040455223679312073),(1685,4990042282019735149658621567631494),(1686,8892371076208741654664),(1687,9335178535360133865692),(1688,73752924623188422783451269),(1689,65289927187903518518485139),(1690,8523224517304988532871),(1691,53330676531260),(1692,51682885287961),(1693,252559717614711136174987067396),(1694,382841706011574301),(1695,46733606690845),(1696,47834460635158),(1697,8892344075504718577824),(1698,10805059644),(1699,69218973103236599478550661),(1700,5192893616968873014255206624993476),(1701,8449437547607555735699),(1702,1139543211977056432),(1703,130857387704518),(1704,112163609419941),(1705,4161183769),(1706,75566055071188231870718099),(1707,64987179224159199817810068),(1708,132506654916774),(1709,68009493705635181274251412),(1710,1031448572972146821),(1711,16108011688),(1712,563003285440069692),(1713,8449478083853298245780),(1714,981897982155882520),(1715,53332622934081),(1716,1013429776953188487),(1717,6641516992599805034512),(1718,35738288988177),(1719,51682885484566),(1720,51682885484569),(1721,77379554490089513994952861),(1722,9076798002144061571207),(1723,9445872511701321760988),(1724,1080925486777049109),(1725,6510092336),(1726,562996687028002841),(1727,30830486416546749686530052),(1728,73752924623203818026598532),(1729,69823399128566814393819289),(1730,77379554490089514531528857),(1731,436889297707253777),(1732,9445818464104860688529),(1733,68723503702036),(1734,9003051565391755419781),(1735,29139004497942),(1736,53332622778385),(1737,51682885672985),(1738,554661821920322225003855773841),(1739,563000534513369133),(1740,131957436235919),(1741,47834259144711),(1742,1139532208941039644),(1743,72240106916522971331068040),(1744,67103352950413652806238343),(1745,132506655170695),(1746,436899746289295377),(1747,292749920375586836),(1748,562997787881611289),(1749,130300517253180),(1750,6510272577),(1751,1085494519158989001),(1752,8523413693780387496070),(1753,12684107805),(1754,9002961468658854166676),(1755,5838880806),(1756,16107995336),(1758,15089828512195668254741),(1759,1031430429688012936),(1760,1013416031178530976),(1761,127006881996966),(1762,85771571437601),(1763,1080973868241920017),(1764,8523364151435908554902),(1765,563003285574426644),(1766,9445746396616225054880),(1767,8892344075504718160017),(1768,77380144655278989489971345),(1769,4612208489316315996180),(1770,1153027619627016352),(1771,10133848102),(1772,9076798001593970114583),(1773,1031430430090764457),(1774,77380144799411771630887057),(1775,995403827329540178),(1776,131957302001805),(1777,7896021699202881994838),(1778,554661821920362761248994148500),(1779,3209967671400791711748),(1780,9445602264933327044669),(1781,7895909108658213396501),(1782,549710667369995835210221011076),(1783,68009493705636830541693076),(1784,26296571781038489540403204),(1785,114905475432480),(1786,348491185633614272747026863485177120096416),(1787,436884902009765913),(1788,8855198339041673674776),(1789,65289115463598735545761925),(1790,14647097636781151133702),(1791,9999654948),(1792,1013428127752831126),(1793,77380144799411770892746909),(1794,5131994388026290461799486537252936),(1795,19275834343267866352692088810019897350),(1796,563009333223759925),(1797,1076480171736342663),(1798,40133852315665),(1799,170158797597617920302580027809389938745390),(1800,35735805804552),(1801,633898146418155676185849749676),(1802,20771337609746077662833545067477958688),(1803,252559716987521837668862312452),(1804,262463238002880236610539167766),(1805,40546139675100205062817275915246125192),(1806,8412679160296561352741),(1807,6789163017631221293095),(1808,2150158272886700134584118252052486),(1809,7121222419309793493125),(1810,1008926177124515936),(1811,9445872508952139899081),(1812,262470492037476332790507159556),(1813,65289410719601851297374341),(1814,47833118089236),(1815,1040455773166313607),(1816,9335065917328211648665),(1817,139104395911375),(1818,131956831617048),(1819,1153027618821611673),(1820,68725181423645),(1821,1139544862318452929),(1822,262470492295739760873408970758),(1823,6510092348),(1824,563003286044188737),(1825,56629009915929),(1826,47832916992025),(1827,112163609419913),(1828,13355376725),(1829,9076870067985174806567),(1830,1677885457),(1831,436895898468089885),(1832,604184563086929992776359755912),(1833,4612208489316181753876),(1834,382835107062530056),(1835,11207688214),(1836,1153058959534121150),(1837,35738289143825),(1838,391851653038546966),(1839,1153058959735447742),(1840,15436906696),(1841,12013199425),(1843,11207893045),(1844,15301697639),(1845,995359295028215876),(1846,35738289045529),(1847,2150170653798360943369593620054020),(1848,999917878962077875),(1849,950323299224297492),(1850,1035941177416278159),(1851,5192846561944842181932413807198232),(1852,3726625148993857298457),(1853,144296838723706290206013813650359027146756),(1854,132506655170726),(1855,563013731203326020),(1856,74357719596934553090506952),(1857,262463237744544753136515039236),(1858,522468140014272531),(1859,508942496182009897),(1860,139103523209268),(1861,563003286044188697),(1862,563012080190865453),(1863,56628405936150),(1865,4612122903329531928601),(1866,436895898468458528),(1867,46732801212441),(1868,47830433603591),(1869,633893310382813301942974087313),(1870,262474118076930293647676858374),(1871,56629211340841),(1872,972895731106496662),(1873,10133970997),(1874,64987437519114675711377460),(1875,8892330548760904376489),(1876,1099008066954502340),(1877,138546250604636),(1878,72241619626106456322023572),(1879,869283249036984348),(1880,8302030241948725649460),(1881,8449478080004806123673),(1882,1819512527936544812),(1883,563009332753956893),(1884,1135026966690889852),(1885,1035947774888738918),(1886,9335151485721332916377),(1887,141300197097568),(1888,8892344059559182409885),(1889,47834259169287),(1890,5192893614852957573919890600042644),(1891,106115691421877),(1892,1085491218744729769),(1893,9445602263833815384224),(1894,8892344063958235553945),(1895,8892344063958034227353),(1896,981897982156111924),(1897,2150190453584585906418744278794244),(1898,8486285993161497190537),(1899,139104396042433),(1900,1085493417432424617),(1901,74357129233564148096352388),(1902,5192893614852957573919890600042560),(1903,46733606690841),(1904,68727664771132),(1905,981897982156013608),(1906,1008905278953545780),(1907,1139516820946231456),(1908,69822882543159460287029401),(1909,56630687809561),(1910,554006529867948068),(1911,8892235973167320187033),(1912,6198808639032118452264),(1913,47833521070087),(1914,8264952076524132671509),(1915,563000534983155748),(1916,8892344063958369771673),(1917,125359359328352),(1918,8855247886883912065045),(1919,810733705034899477),(1920,252566065287064973457032888324),(1921,1013398437112283152),(1922,47834460635161),(1924,68009493759684974342250644),(1925,4612194960923569856553),(1926,1040457421158785193),(1928,68009493773195772754575508),(1929,144128933447737351),(1930,1012660644244222222400554704913),(1931,8264848494286016135264),(1932,132503634845865),(1933,9335029888531192684697),(1934,14315123785353289572356),(1935,77380144655278989490069657),(1936,9445859000900963131591),(1937,8892357570358601449629),(1938,9335047910077265846336),(1939,1139543212245459125),(1940,1139511872942481555),(1941,981897982155915292),(1942,34088216305711),(1943,105015239254048),(1944,8486403073003550941265),(1945,2213847997219260760069),(1946,62126769430560),(1947,10847144909993683369990),(1948,9335092958717990576297),(1949,6308945990),(1950,55617081744409742328144007),(1951,1013429776953188485),(1952,15089819494548301324294),(1953,73751153519583464705466516),(1954,77380144655278989490167977),(1955,68010047315142768441163828),(1956,9445746394416597770400),(1957,623994323798500117755466940549),(1958,8264843990133075779605),(1959,7379368705414207340568),(1960,9076883578784056729766),(1961,53332488675393),(1962,9335178533710396661980),(1963,702645111263600673),(1964,936859236700815369),(1965,515043812096705396166329892889),(1966,1080990361922641959),(1967,58337681405931764137042065),(1968,73752924623201618802016388),(1969,6789217066326187810969),(1970,77380587507737848708366484),(1971,1085494519158792367),(1972,138554572603516),(1973,9076838540037124849815),(1974,563003285440184340),(1975,1013431426018943123),(1976,35893233106139404576725856351138398260),(1977,178283314409033577145766584324),(1978,252559716987521837668862337028),(1979,1139542110183596189),(1980,6198808653876867432469),(1981,7379508363184359145493),(1982,1085493418036633764),(1983,1153058959735447647),(1984,8486204891529061244949),(1985,8486313007608073199637),(1986,77380550699842283129659564),(1987,436896995362414609),(1988,557127425280862479029104746518),(1989,9335183037310157815977),(1990,292768064733552672),(1991,328776518169952263),(1992,75566940604988957824368783),(1993,53332153114653),(1994,3136216737647807332357),(1995,135805055565988),(1996,126455716831366),(1997,8486331029157569429638),(1998,292768064196575261),(1999,2535563671855448907461402672087084),(2000,8486204919017993052181),(2001,8707894651364148945029),(2002,508942496047505425),(2003,77380329334410901586665678),(2004,9445818445962918887597),(2005,15089945617330784911409),(2006,77378373727307819205763225),(2007,9002880402216092803241),(2009,9445602257235134111805),(2010,7416419876731041906833),(2011,633893310308999296356407574662),(2012,139103590424767),(2013,68725987008541),(2014,1153060609338237118),(2015,436871705521209361),(2016,12886466733),(2017,103911633887268),(2018,88516524711956),(2019,5192905997578191714689784240046132),(2020,15436906664),(2021,126458870366249),(2022,126458870956128),(2023,64987179210648400935698580),(2024,16107503719),(2025,15302459560),(2026,1139543212245663908),(2027,9335137994707820879904),(2031,125359358877792),(2032,131956697989216),(2033,114912321380484),(2034,16107003945),(2035,131953476304948),(2037,11207893057),(2038,9445858998152788189403),(2039,8892303534860459884680),(2040,60452932457132285111746581),(2041,5387052824449413554269),(2042,6308945982),(2043,47830903496712),(2044,2150187986168168849249794175631432),(2045,7895895594564756512854),(2046,7895967656007152246870),(2047,97311141625888),(2048,8117414157133615890445),(2049,125357211066432),(2050,1099004218328096973),(2051,1153060608063168702),(2052,126459139588160),(2053,131956831649820),(2054,131954818383900),(2055,126457260441652),(2056,126457260212248),(2057,8486403077401261645857),(2058,131956831944768),(2059,131956697727040),(2060,1085487370991116421),(2061,53331616145440),(2063,53327991848980),(2064,563017030140862524),(2065,119860593524843),(2066,7084360440965059412075),(2067,77379554359468630516023453),(2068,9445804946160092782790),(2070,13429734148748914237484),(2071,9076870067985174610088),(2072,4280027468456700321821),(2073,105015240130715),(2074,139103254085719),(2075,9002880402215824334996),(2076,571997214891525545141025841284),(2077,59927746158624),(2078,1013428127618572441),(2079,139104194666711),(2080,972895730905170070),(2081,139104396026044),(2082,53332488618047),(2083,77380329338918899260457129),(2084,7969822190145161461781),(2085,563000536660934676),(2086,72846082535913771379368105),(2087,563009333559468052),(2088,37783211921960161314578457),(2089,562996686692261913),(2090,6936696433976968110220),(2091,436895896656093206),(2092,563003286044188752),(2093,20771337532983820851159295846537904132),(2094,309517048790773787450226712598),(2095,68723839246372),(2096,831929559901807477600748306448),(2097,562985690770677777),(2098,9076811514592278274198),(2099,8892199937773231456420),(2100,562996686222680093),(2101,1085494518890496176),(2102,563003285440143392),(2103,9076770979995400216723),(2104,7896017197252722999317),(2105,8302016732799110881332),(2106,65287897924442826694787205),(2107,7932910683750807928884),(2108,1153054009718202557),(2109,8892344073304956895284),(2110,77378373754329416970010781),(2111,262463237486290336104581316612),(2112,810733701343641633),(2113,68915413108917429611495476),(2114,702640713217327196),(2115,9445818459157327061168),(2116,415995006915225937998315323421),(2117,7748474768760792842387),(2118,9003096602489420095684),(2119,65289927305009754555990068),(2120,609136020754375712235035672776),(2121,131954818580532),(2122,139102583586856),(2123,9298023790043533295652),(2124,864790091011620897),(2125,53332488618013),(2126,1008885487811174433),(2127,9298122882436387487794),(2128,9298059818841827352626),(2129,562985690300915729),(2130,7969898743641104498820),(2131,8892303533760948240520),(2132,138553902006396),(2133,9335160512714548953245),(2134,7933050310181522538548),(2135,4612235521357964099629),(2137,1085494518890438832),(2138,569521637376464587976867127348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080911 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ca4160ca1f1281 0x113c80a89b10e72 0x27843f8841f0902 0xa8c074810d0226) (w 0x159c07280d71022 0x3c22151c0010126 0x2cec58589b101d2 0x39428e900b0582)) (q (w 0x592235c2a30002 0x14c45608def083e 0x1474585859f01d2 0x58a0b2c0010dea) (w 0x89442d8d5d1a6a 0x20f442a8473869e 0x250223bc6050126 0x11dc0b288a908e6))) (q (q (w 0xa8c000809301ca 0x1e42239c46b0c0a 0x14f646088571192 0x37bc09083091e01) (w 0x1ca407480f5020e 0x11cc29e8e39107e 0x407280d708be 0x11ae23586230546)) (q (w 0x11ac5ae81651919 0x25d20b2c0e50546 0x14c420f84810876 0x159c37a851d0b3e) (w 0x2832151c0010126 0x215423b8f031192 0x71441f900b191a 0x216c70d446b83e2)))) (q (q (q (w 0x22a41a78709044a 0xa8c5ae82c10a7a 0x24c0b281f108d6 0x407280d70ace) (w 0x31bc1838f0082cb 0x3a407e80ef0547 0x10b40de868b0266 0x1c241128f0d0c32)) (q (w 0x24f441b824f08be 0xb0430289410c7a 0x38b2235c0e516ba 0x20dc460846b11b6) (w 0x1e2c40f446b81ca 0x1ca4256858f1176 0x1bd428e89e10a66 0x22b440f44738c12))) (q (q (w 0x11ac22f847301fe 0x11ce06b800102ca 0x18340ce81310005 0xc7c19189e1095a) (w 0x3fc534865d178e 0x11cc80b89e30706 0x1bd4072845f000a 0x35c000816508d6)) (q (w 0x1f0c286880e8263 0x18402281e508fe 0x12b42c7815302a2 0x14744f08533083e) (w 0x188c80b846b08be 0x252c266843b0e72 0x278c0998d410dea 0x67606b800102ca))))) (q (q (q (q (w 0x3f407782891afd 0x35044a584cd033a 0x278c39c86230266 0x35c0b2845f202e) (w 0x16741448cfc833b 0x278429880fd01de 0x252c26684110a3a 0x3b82144cd410dea)) (q (w 0x1b241a3815507ae 0x35fc780804b008a 0x118c07e80ef0a5e 0x1044304824f0512) (w 0x3504311894b099a 0x3bc151868a8513 0x186421680e901fa 0x1c241128f0d08c6))) (q (q (w 0x188c30282891122 0x594235824f08be 0x10440ce81310002 0xa2607280d71a82) (w 0x10442ce8ef319f9 0x3f40778c79099a 0x3504304851d01d2 0x89438486f51296)) (q (w 0x15cc25680028547 0x26c415189e10a66 0x14744a58289202a 0x59423586f508be) (w 0x182409880d70002 0x31ba001c12d033a 0x278434580e91cc6 0x3c3430c841f085a)))) (q (q (q (w 0x20743028709044a 0x594072881f1c6a 0x67409880d70002 0xcec20f81c281af) (w 0xdc418389310016 0x1b3431e8709044a 0xc49c88a3178e 0x4098819d01ae)) (q (w 0x628e86f501ca 0xeba001c2fb20d5 0x419a005c8571d92 0x328c1128ddb14c6) (w 0x95c48a40d78c0a 0x172c34f41318d3e 0xffc85284470032 0x159c0498ef90fb6))) (q (q (w 0x43028f7d0262 0x41ac12f8e7c8263 0x4c6000850b0262 0x1a7c21d85bb1489) (w 0x4c600081311276 0x6763b781fd19f1 0x14c42998bd10d31 0xa2632b90248387)) (q (w 0x3052151c42d2119 0x163c32e828b192e 0xf5e37a851d0912 0x4c235c4191275) (w 0x95c239c019002e 0x40ba23bc6050002 0x122635c862d057a 0x19dc15186cf0d1e)))))) (q (q (q (q (q (w 0x1814000850b08ee 0x1c847f641318262 0x409884778ec6 0x118c2208f408263) (w 0x110645d88b9091e 0xd14256c6c914b9 0x22e432086250882 0x4cc6a084cd0a3a)) (q (w 0xf1c77544419b26 0x14f61c38e188a5f 0x17f40e280e3078e 0x14bc498884f0b4a) (w 0x1d8c00281310a16 0x36a409985cb0002 0x18362d28b3c8ae7 0x20ec1df8ea71dfd))) (q (q (w 0x213c3208eeb08c6 0x15cc220860d10a2 0x4c4000850b1b52 0x52c2e580050ade) (w 0x213c7d08ad48ae7 0xc4c651828c8caf 0x224232ec33b0dd2 0x190443b8edd1676)) (q (w 0x1a9440f88b91cee 0xa346ed881c8ce7 0xbec35f86791676 0x205c320881b1d92) (w 0x142c0ce860d105e 0x1e2234cc5cb0ec6 0x14745a780f30942 0x2aac3128d408943)))) (q (q (q (w 0x271c7cd46cd8276 0x1b34417834f0126 0x15cc34c8673044a 0x409887630b96) (w 0x1d3e2ec851d08be 0x33e425081f11075 0x128622f881b110e 0x20340f890a3109d)) (q (w 0x20bc2b38ddd19f2 0x36f439447898c82 0x182432988a10fc6 0x1e24250874f0d9a) (w 0x17642b986990ce6 0x1a9422f851d0dea 0x1d8c00281310c12 0x17da250c5cb0002))) (q (q (w 0x14742b38ecd1bbe 0x89432e45738a16 0x3e446d800b0e12 0x17f2005c83701d2) (w 0x2c29985871f8a 0x223c7648573106e 0x39425089370c82 0x4c4285851d0dea)) (q (w 0x12862e580010ec6 0x197645c864110ed 0x15cc65d842d11d1 0x1d8c29d8ef91d9a) (w 0x15cc00581bc8ae7 0x24dc320888f1d92 0x437a80e5127a 0x417c40f400b8262))))) (q (q (q (q (w 0x11fc21d8f05103a 0x83c21682fb04d2 0x20decf7d044a 0x3fc85a45738ec6) (w 0xa3423187ed1bb6 0x408c00980170a5e 0x3b246688ebb0032 0x421c00284a10262)) (q (w 0x428586bf0cf2 0x1a666688d648ce7 0x128400090870ce6 0x1422046738ae6) (w 0x322c4c28d028883 0x203432981e50f9e 0x2a3429784cd1262 0x1bd428e81331b26))) (q (q (w 0xf5c00281310882 0x435286090016 0x74c1f0444188be 0x17443ab852f877e) (w 0x359440f87f50d2a 0xbec17e81bd0882 0x4285867305a2 0x6f62b9800b0942)) (q (w 0x3bc1a284ad087d 0x3504231862501fa 0x1106099851d07ae 0x334434a83ed0ead) (w 0x221c444844087db 0x435286090262 0x6f440d800b08be 0xe1c65041bd800a)))) (q (q (q (w 0x380c1f68eba870f 0x3e7a1f6c1f710e6 0xd1c1ad872b046e 0x199414681c1215e) (w 0x1ad451f83bf057e 0x7147ad42bf8eae 0x16ec285842d1c06 0x334434a82be86b7)) (q (w 0xfb432e835b1d76 0x13346d4884f0ae6 0x1bd46c98d410b76 0x93c25080010a16) (w 0x2c00286211142 0x190441781331262 0x33c20dec131037a 0x24ca15fc67905e6))) (q (q (w 0x14fc298843b083e 0x6744d685bb0b0e 0xd6e28e876f03fa 0x14c477185870829) (w 0x3be4499841f085a 0x428e853f0876 0x19040de85670942 0x1d8c2fb43ed8dea)) (q (w 0x159c000850b0b0e 0x379a220c5bb037a 0x70c25786c10712 0x1e346a0845d098e) (w 0xadc32e843b00fa 0x107c0138ecd1266 0xfb422085330a62 0x1bd429d83d706b6))))))) (q (q (q (q (q (q (w 0x4352845f0a3a 0x159c00581310c12 0x19dc6a4435b837a 0xd3c7c143ed885a) (w 0x4840748d5b1e22 0x10ec20f8d4113c2 0x4c40008ef91d9a 0x1e22220c35b037a)) (q (w 0x6f40a585bb0ec6 0x4c41ad8441110e 0x3fe2220c00b0002 0x14c475d859d098e) (w 0x10ec499841f085a 0x1bd41eb84410a7e 0x4352845f0a3a 0x6f400584a10c12))) (q (q (w 0x2e098835b1262 0x6741f685d11d75 0xd6c00588b90ede 0x4c425081bd0ace) (w 0x2e000850b0a76 0x400580e510c9 0x7dc79184068263 0x29cc826419d8ede)) (q (w 0x6744278e391142 0x42a433f869712a2 0xbec35f8b1f01ca 0x142c3b7800b1f92) (w 0x183432b419d8002 0x4c40ce8ebb0b96 0x394854851d0dea 0x2c7e4850b1d9e)))) (q (q (q (w 0x36a485441318002 0x3f247678c9301ca 0xd0a0cec0010016 0x4cc18489591f66) (w 0x21340fb8ec1113e 0x324c0988639033a 0x43b78ecf05f6 0x3d62098c00b1f92)) (q (w 0x10ec4f08153083e 0x244547419d9a82 0x3f247ad847f03ca 0x7146a141bd8876) (w 0x39a4247435b8a16 0x5540228f411afe 0x161c2c7859d06b6 0x3bc0de841f0a62))) (q (q (w 0x13342dd819d01fa 0x14746a0894b0822 0x4024000850b08be 0x39400590a90262) (w 0x182c60a41318dea 0x1bd42c7828b07ae 0x4c60968130833b 0x4c46498e491df1)) (q (w 0x4c60058fc90002 0x10ec29f85bb0d3d 0x4c4000851d1df2 0x74c4e78e58837b) (w 0x2cd43fa88e1103e 0x41ac6c48a3f05a2 0x6f4285868f0ec6 0x223a0dec1310002))))) (q (q (q (q (w 0x17da1adc92f0c92 0x313425f843b197e 0x1a3c3b18a410d6a 0x3940de893f0ace) (w 0x2c000850b0a3a 0x2cd4835400b8262 0x42858002837b 0xaf431640038262)) (q (w 0xaf638686e11486 0x41ac15e83030ddd 0x4285868f0ec6 0xf82181c1310016) (w 0x1d8c51f43d783ca 0x142c09883030d1e 0x191c60640018002 0x13f428389a908e6))) (q (q (w 0x1d8c3478477147e 0x3c0178c988263 0x88435f8507086e 0x398417986791db2) (w 0x1d8c140813116fa 0x3f4c7b38a428263 0x1a3c34f86ef0eae 0x13f427043038ec6)) (q (w 0x19dc12f8d8087db 0x2742208c6b50d7a 0x9840a7817b1dfe 0x17c42d2820f044a) (w 0x10dc05d861d0bd6 0xfb42088507002e 0xdac3a886cf0db6 0x13c02c805d00aa)))) (q (q (q (w 0x9341468a43001e 0x1d8c3ab8963058a 0x3942d2909680ab 0x330440f42618612) (w 0x6bc1f6c1f1106e 0x6244e880e901fe 0x98405d836b0772 0x83c112900f0612)) (q (w 0x2ac39087511f2e 0x141c2888017086e 0x39845be80e509fa 0x1d5c4a889630606) (w 0x409883050ec6 0x2ea0c4c00f002a 0xfb40d243b984c2 0x16dc4e880e901fe))) (q (q (w 0x7c484b43ed8612 0xfb420a85fd0ad6 0x403c18483b9002e 0x2ac30e820f044a) (w 0x40cc36786db086e 0x411c83c867705fa 0x3c0c486b50d7a 0x39845be80e50a76)) (q (w 0x1d5c4a889630606 0x409883050ec6 0x3aec31f89a88313 0xb2c17e80b68773) (w 0x2de27e84e10d7a 0xb2e18480e5212d 0x127c16582611aa9 0x83c1128227201e)))))) (q (q (q (q (q (w 0x41dc8e6116fa 0x40cc73580ba8597 0x187420f84371a62 0x1d4436786db0596) (w 0x239405b83b90e42 0x254402a818908b6 0x1bd429d875712c6 0x39845be87630a3a)) (q (w 0x409883050606 0x211431f884e80ab 0x22b459d88c0816f 0x62628e80e5016e) (w 0xe430e80350359 0x169411980bb0dce 0x2ea119c36306d6 0x3a401c86e7177e))) (q (q (w 0x62480787090676 0x398428e86f50466 0xc1418186950772 0xda41b1836b12a2) (w 0x4c402a8697051a 0x7c408e42338002 0x373c05581ab035a 0x403c00a818904c2)) (q (w 0x83c11282270596 0x25441b583630466 0x290c1468e6116fa 0x15434a83b90d2e) (w 0x409883050606 0x6240fe856a823b 0x15f40c385fd0bee 0x2da119c0010a76)))) (q (q (q (w 0x2ec2d289d1020a 0x10dc30b86ab0466 0x83c1128227201e 0x1a5c1468e6116fa) (w 0xc0c02a86950772 0x2d0436e86db0d9e 0x41828131023a 0x3c64c42338ec6)) (q (w 0x186421b802f0d5a 0x1b3c36d82331f2e 0x2df43b1811d1682 0x4c418283031cc2) (w 0x15602a86970002 0x3b140f88189201d 0x17f42fb856b02d6 0x141c66182fb0a76))) (q (q (w 0x2df402a8e610ec6 0x409883050606 0x403c08289d0823b 0x2dc30d820f044a) (w 0x19dc08e85ab0972 0xc0c5be8e6100aa 0x1560008131060a 0x47647d864d1281)) (q (w 0x3c320c4c7671ae5 0x33ac71c9093152a 0x8ce2cf8a831b72 0x1c343ab8a9f0c59) (w 0xb2e00987f084c3 0x1c2411281111e85 0x33ac18383092126 0x91c1228db71b72))))) (q (q (q (q (w 0x40347248631046a 0x1814386811d0466 0x1546758db91506 0x428e86f501ca) (w 0x3c341128f608003 0x223a02ac6050e12 0x9da119c8fb0ca2 0x1e7430c802f0d5a)) (q (w 0x1c24786822500aa 0xc0e1a780d70c0a 0x1a44694842d13f9 0x21fa182c6a5114a) (w 0x1cba1b4c9030c82 0x24021dcc7150ae2 0x3d021f6c90f01ca 0x10460ab8155025e))) (q (q (w 0x2e7a220c4e91d29 0x22ca22dc77f1e82 0x25e222ec8b10002 0x1872239c6fd071a) (w 0x50443d44a18862 0xd741a144ad827e 0x18144c9435f86be 0x45c65444e18e22)) (q (w 0x19d45a680bc8ae3 0x35d22b9c7050ed6 0x12222f8c70f0b9e 0x18ac11682251fc6) (w 0x3aa467786050e22 0x1894780460d8e12 0x1ac07e81528c43 0x54e2848eba80d7)))) (q (q (q (w 0x54a32bc0e51205 0x1244608415389fe 0x1e6232ec0e51222 0x394488865d0b9e) (w 0x17343af85fc8cbb 0x16b40a9865d1d76 0x54e072891103ea 0x126c2e487991821)) (q (w 0x240c072891102a6 0x195e32b891082a7 0x141c608465d8b9e 0x16b4248865d0bee) (w 0x2d9c2fb465d8cae 0x17a432e8ebb0b9a 0x19763af86570b5a 0x23cc339c0711a15))) (q (q (w 0x195c2b08563105e 0x54e0a9880d0cba 0x10640c2813f01cd 0x396a0c2cc2d089a) (w 0x754676465d8706 0x19a45e746ad89e6 0x1cbc395835f0536 0x242c00089188cd3)) (q (w 0x2c9c19146cd8ac6 0x17fa36ec3090686 0x12cc2ff472996ce 0xd94349474f8bf6) (w 0x1e262838eb886cb 0x392a3c5c08920e9 0x27ec15b47998dc2 0x1f0e3e68c2c8f3b)))))))) (q (q (q (q (q (q (q (w 0x8946ed89a704dd 0x395c64347cf8696 0xcca408c8c1078e 0x24da1efc3c707be) (w 0xeec2e786ef0c76 0x24bc5aa89410ec6 0x223c16f83df045a 0x448c83c71022)) (q (w 0x7ec40a81c50242 0x5f40f881fd1182 0x10221ddc6cd022e 0x1e6a1efc2fb06a2) (w 0x350431284431512 0x147409b8cff1726 0x466c89248887 0x1b360c181a48c4b))) (q (q (w 0x24623cdc76517dd 0x3da4485862517fe 0x190449b86050466 0x242a119c35b111e) (w 0x1fba1adc9190c4a 0x347a408c141027e 0x47608e8b690606 0x714545895b1249)) (q (w 0x11342ab85bb0cc6 0xd3c2b2810f0fde 0x242c31289191022 0xc0e08a8857022e) (w 0xfd47b180c30409 0xccc225824513b2 0x88c7cd8c8704ee 0x5f40a088110776)))) (q (q (q (w 0x159404983031f9e 0xd3c48586251232 0xc0e3688c648187 0x426a1ddc6d51b69) (w 0x30c08e481189de 0x47673985f08187 0x14cc28f85211c79 0x159415d48518a72)) (q (w 0x30c11942bb8282 0x8ce2e287ca8187 0x217e2b1813f10bd 0x1d52452c3c71ad9) (w 0x1b8c19b83e907f2 0x23a638785551ce2 0x120a48ac2251f69 0x41b451444498892))) (q (q (w 0x228c32485e10b82 0x24fe44d88990df6 0x254e15684c30d19 0x3dc24aac4f30a9d) (w 0x20f46b585650576 0x225c0e881cb103a 0x444c495b838a 0x22742e789759136)) (q (w 0x41ec51f8e1292f3 0x1d8c34784770eae 0x41dc20d908e9307 0x226c216844d10be) (w 0x21d400087ff1df2 0x19043ed88990ace 0x2284807806d18a2 0x2674768406d9306))))) (q (q (q (q (w 0x116456c49858ffa 0x279461249939da2 0x418a4d6c89d1122 0x7e450549c785c6) (w 0x27660f48bc4939f 0x1fc24f0c357159d 0x5ec57a847500b6 0x199c37c8b8893f7)) (q (w 0xd9636a83648df3 0x142427f87fd1325 0x311c3d44993a0e6 0x282e25a861a93fb) (w 0x30d2506c5c5136d 0x140c6364a1f83d2 0x333c2268c2d112a 0x15642ab80a50a52))) (q (q (w 0x134624884d09453 0x1fa424786710515 0x28c603187788fd3 0x1dc2314c6290abd) (w 0x1d9462447718e36 0x41b45068e409483 0x29160eb8ba3180e 0x123c3e580670821)) (q (w 0x1eb474440679722 0x161c72088a90823 0x19a52ec1d70bc2 0x19e5d184412036) (w 0x179a220ca610bcd 0x166c1c485998b32 0x10fe633843e94c3 0x165c2ef84ab0e55)))) (q (q (q (w 0x4b4292843e9513 0x10fe2e181d10e8a 0x21d2033c1d100cd 0x78c6f84a419482) (w 0x10ec49f8a8d9a82 0x14c445080271276 0x194462585930a66 0xedc312851d0c82)) (q (w 0x53444c88931136 0x36bc44b43b790ea 0x19043288c4b1142 0xf143bb493f90ea) (w 0x224449f83b6951f 0x1aca1dbc89d1482 0x1b1c0e1493f89de 0xa2e1458a418e56))) (q (q (w 0xf7a1dbc3b71fcd 0x1d9471b43df8eca 0x3b9466d8898952b 0x7544d9895a953f) (w 0xedc127889d03ae 0x117c2f08a9f1136 0x227410088a90b26 0x2974688495b9132)) (q (w 0x225c44c889d03ae 0x2a5441e4a5d92b6 0x178427781cb114e 0x198445485930bbe) (w 0xedc6c887fb03f2 0x22744ad88971132 0x225a4adca5d1122 0x224c451820100ce)))))) (q (q (q (q (q (w 0x297644e8899103a 0x226452e8e8b1151 0x256e4ad881d113a 0x2aae44e8fd71d11) (w 0x297445486a71789 0xa2a353c89d1132 0x28ec26586a70c86 0x164c4ad906d178a)) (q (w 0x53444c8a5d1152 0x227440e81d1113a 0x20740e8889c8517 0x123c78a87a28d4f) (w 0x28642df80670256 0x1a9c8368bc50996 0x53445485930516 0x228c40e8a5d1132))) (q (q (w 0xa2e4ad889d1126 0x15943318af520ed 0xedc1a88a9f1136 0x225a331c28b03de) (w 0x22a42c986631476 0x2a540f788a70cc2 0xa2c44c83b7113a 0x164c67b8a448cc7)) (q (w 0x228c84982011152 0x229c79a88991126 0x53441e86631122 0xf1c05846a7913a) (w 0x2e6c6458e0e8163 0x1ffc514841f0242 0xedc44988a30aca 0x138c83685bb0e1e)))) (q (q (q (w 0x22a42c985e70996 0x53444c86a71556 0x224454f889b0516 0x256c44e883d0cc6) (w 0x155c26d8ed08fff 0x2a7c44d870f014a 0x157a522c95b0b76 0x1c3c26d80b5215a)) (q (w 0x226c83b895b0b76 0x2e205ac28b153e 0x338c4db80570562 0x28405a8ed10ade) (w 0x2abc04180cf20ee 0x1fec04681ed05fa 0x132c3ff889709e2 0x33dc83685e709c6))) (q (q (w 0x2aac454859317d2 0x20f433188910d4e 0xedc44e88931146 0xa2c0a6889912b6) (w 0x2ba02bca9f1136 0x39d46714083855a 0x226c5228ed10aca 0x22a2057c28b153e)) (q (w 0x104444882ad96d6 0x2bc05184c11406 0x16ec05a8083193e 0x226c02b819312b6) (w 0xbf40678aaf153e 0x20e14583b7011a 0xee42f384cb14c1 0x28e55588a90712))))) (q (q (q (q (w 0xedc12788931366 0x15c2ca814d12b6 0x2be44e828b1132 0x33c041803102e5) (w 0xbf4145808d015e 0x2aac4544083876e 0x20c0fc889116d6 0x28a041c0570516)) (q (w 0x16540a6895b1126 0x28e44e889900ae 0x226c38785651451 0xa2c4ad85bb153e) (w 0x53617d879a816b 0x15c2ca80830881 0x2d444b889d1132 0x226402b85951496))) (q (q (w 0x87c13b4083913a 0x280c0419077010e 0x2bc051889105f6 0x16ec54f889b076e) (w 0x2252041c28b12b6 0x11d40be80cf0062 0x35ac2b281f905f2 0x13bc27988970ff6)) (q (w 0x2a7c44d889d09c6 0xedc145886706a2 0xc9c3498e508063 0x2d5c04985650896) (w 0x226c1db90931362 0xa2c4ad85bb153e 0x224410082ac8147 0x179c2778031112e)))) (q (q (q (w 0x15c2ca8083114e 0x4202018c899113a 0xa2c1db889d152a 0xc484c80a30062) (w 0x25e40364031913a 0x25d202bc0310bb2 0x226a036c0310ac6 0xc42dd85cf1ae2)) (q (w 0x15c40e80311306 0x2a6a041c891078e 0x20c450881d0476 0x20e02b889110ea) (w 0x1a942ec86390f71 0x14f2051c70f0062 0x2be071812b039e 0x224c4518b41077e))) (q (q (w 0x173c3b18057103a 0x2d6448870f0062 0x9bc13b804f0499 0x3144071c2f30442) (w 0x20c02b8355016a 0x28e45080a30d2e 0x226c45088d9112d 0xc40518974816b)) (q (w 0xb441eb87fa8147 0x207405a8b1f1b12 0x1d8c1e3808300ae 0x2d644880a30062) (w 0x1c8478c907b0d79 0x173c38787510e46 0xc43b180a3016a 0xb4473640838106))))))) (q (q (q (q (q (q (w 0x1a3c83d83c70d7a 0x2074041876308ee 0x15e018889100ae 0x1dbc09882bf18a1) (w 0x173c34f80571406 0xc444c80011136 0x28e0e28ba68107 0x1dbc624808310e9)) (q (w 0x3e3a02bc03100ae 0x2242041c851025e 0x20f47f881ff16d6 0xc40e28f8902a2) (w 0x3a3470c40b5912e 0xc210fc3c7039e 0x87c448428b92ea 0xc41de90928563))) (q (q (w 0x264a15fc0570516 0xa2c38780310a1a 0xedc5ec87fa876f 0x173c2ec806d135a) (w 0x229c15f828b0062 0x13dc7e343bd80ae 0x224444b87670a02 0xedc3fd8bd91c1a)) (q (w 0x1c3c01885cf114e 0x207402b82bf0516 0x383440e43b7877a 0xedc2b08897077a) (w 0x3e9a1dec28b0062 0xef43fd907309fe 0x15c15f83b70be6 0xa2c38780310b9e)))) (q (q (q (w 0xede24d8fa6857f 0xac21dec0571361 0x224c45185ff03fe 0xa2c2e78057114e) (w 0xe52158c2bf0062 0x9821ebc83d1492 0xf5a130c6050d36 0x161c84182611d62)) (q (w 0x158444c80b50bfa 0xc42e78b470562 0x15c453828b0e1e 0x1232158c3bd057e) (w 0x173c158881d00da 0xac615f80310516 0x10d21ebc6f10a61 0x1a2c01e86e70c32))) (q (q (w 0x99c4ae869318ee 0x33c26d835305e2 0x44c04d8a8702fa 0x261476888950102) (w 0x17e44dc85ab0b4a 0x15c036885f03f6 0xa2c38780310b9e 0x2072036c8910e4e)) (q (w 0x1d9c448806d043e 0xc444988a30562 0x1b615f8057114e 0x173c0c48bd91121) (w 0x15c45380310516 0x62603687fb057e 0x17f440e85610169 0x17643b38ea50bee))))) (q (q (q (q (w 0xafc018828b0b9e 0x224417186ae816b 0x229c0c4883d016a 0x2d603687fb00ae) (w 0x1fec02b8bd9114d 0x9841de418980da 0x227c2d585a51da2 0x1c3c2e78b47157a)) (q (w 0xa2c0c488910ece 0x229c05a85870062 0x7640a840b580ae 0x226405a883d1492) (w 0x6244488ea5103a 0x176415f806d0ff6 0x424a036c28b0062 0x15c03688a90402))) (q (q (w 0x2d6095881c80db 0x424a0c4c03103e2 0x1f0c591405780ae 0x62402b8561014a) (w 0xa2c38780310b9e 0xab20c4c06d0242 0x3d1c0a788910ebe 0x20f4018828b0b9e)) (q (w 0x158c05a414f8312 0xc4145806d029e 0x17644f280b4829f 0x80402b40318062) (w 0x1b40a78031055a 0x20d2018c189107a 0x212202bc85501f2 0x317a036c90d0e96)))) (q (q (q (w 0xe9c38384f915c6 0x5a413b40b585f6 0xd344a8821d1952 0x53e78f89ab05f6) (w 0x23f475385bb00d9 0x53c1d281fd07d2 0x53e3b2834d10e6 0x23720b4c34d10e5)) (q (w 0x3d24536418989f2 0x87e577820195a6 0x99e598863d1221 0x201c01880ff1c99) (w 0x172c2d18e9b130e 0x159c4148267187e 0x99e47e89170402 0x29940a881cd100d))) (q (q (w 0x101c6f0835704d6 0xe6c3828741080a 0x20a409589870212 0x101c17c880684d7) (w 0x5444408371039a 0x9ac4888e8f17c2 0xc418480ff0256 0x38144c389511052)) (q (w 0x12442d485010656 0x243422f88fd04ce 0x1d5c14f86ba839b 0x30fc2e8869509fa) (w 0x19d405e85a30b52 0xc2133c71b1eaa 0xe3450d426b82d2 0xab672189108517)))))) (q (q (q (q (q (w 0x1c343478605205d 0xafe53980308563 0xab644082b10559 0x286c424810511f9) (w 0xcae1b883ad05e3 0xef62d1871d1ea9 0x1a1c1df83e71221 0x13e40c4878f080e)) (q (w 0x2204515832b0e0a 0x104610689108313 0xc20dec50b0379 0x16a461f44359bb6) (w 0xe9c01844418b46 0x362a195c32b091b 0x29cc56f803120e2 0x30fa26dc3710296))) (q (q (w 0x5a27cc5cb0ba2 0x328a286c7fd0e16 0xbd4203453d8c0a 0x1c843aa45f38746) (w 0x165448545f98e1a 0x1a7e3b489f08cc7 0x3e9406083712001 0x794038815701d2)) (q (w 0xb5c618407185c6 0xf347ba40c1936e 0xb8e188907e85af 0x1a9e1d380b50815) (w 0x1abe6808cb718d5 0x22f2385c5ab0b4a 0x272c2fd86010b92 0x1dbe2e983b68b93)))) (q (q (q (w 0x1e3e38180ff1ba5 0x9323dcd02d0a71 0x4ac74747c3858a 0x2e1a3fdc935111a) (w 0x2c7463547ff954a 0x20762b085e91396 0x304241ec0e51211 0x12fc63548679732)) (q (w 0x219c80f892290eb 0x245c09583d517ea 0x24b2433cd79107a 0x14e420f860f0c36) (w 0x2744538820f0cca 0x1722448c9410b26 0x1c2e2b081f70e16 0x3afc3858c5510a9))) (q (q (w 0x242407f88911246 0x2422449c8671282 0x10fa001c9230006 0x150436385231512) (w 0x3b82291c1330dee 0x148a44ac37b0e2e 0x224c48b80030b86 0x24d43fd88671282)) (q (w 0x4172001c93911f2 0x174c6354215842a 0x1fee095901e8a47 0x4846c748679af2) (w 0x1c2c2b08b2310aa 0x4484470b8896 0x1c2c44bc9171127 0x23e443389231d7e))))) (q (q (q (q (w 0xae41c940038006 0xd0c1af8a370727 0x1554090851b068a 0xe4a385c3090aae) (w 0xe4e1a2834306be 0x183c433c4af1929 0xf5c6cb8ef70d82 0x40843bd86c7020e)) (q (w 0x24243bdc3090b26 0x37f44e848999282 0x8e412a889b8f4a 0xc244b583450572) (w 0xc9c09d8916913b 0x1e2c0ba807d0fe2 0x23e46af889d0242 0x20d41c6885503de))) (q (q (w 0xe2c484824f0006 0x238c4a0889906f6 0x4ec44e489f9272 0x23e444f8565122e) (w 0xc41a88e31272 0x250444c838b06f6 0x18846a0489d9212 0x15940908917068a)) (q (w 0x5f40b980f5020e 0x22341a88df91122 0x7bc18488f9113a 0x250444c838d10aa) (w 0x22464848003106a 0xa4307803f0e01 0x14e43f88521095e 0x44c4e88e5314e2)))) (q (q (q (w 0x164c37b80e9021a 0xa43078c948e03 0x22764e88a710a72 0x215448487011121) (w 0x20d44a08899071a 0x2ce43f848918006 0x22662b283270896 0x24b438287430989)) (q (w 0x223444c89350c76 0x130c25b80a70f4e 0x16bc0d781a9097a 0x41442a81ef075a) (w 0x12542b2831b01d2 0x7bc3308fd08353 0x1b540844495906a 0x48424a8935132a))) (q (q (w 0xf540c985af0726 0x245c2b287271272 0x2aea24ac835107a 0x112c38584b78b76) (w 0x16542b289390e22 0xd1415c8ed28987 0x3a82262c30912d6 0x25ca385ca370a36)) (q (w 0x24d42628121096e 0x146c29080290986 0x16541bc8a370a72 0x286c14b849510aa) (w 0x24e41ea81a913a2 0x1594393830911c6 0x6a641a883d122e 0x30b43878bf50edd))))))))) (q (q (q (q (q (q (q (q (w 0x1314090870b092b 0xde42618029126a 0x286c29c8521052e 0x4142ca8a3713a2) (w 0x159439388e31272 0x1fc225bc83d122e 0x130e3c5817500fa 0x113446f8ca718d5)) (q (w 0x43456687f1125a 0x20f448b856501d2 0x1c2e0f78661111a 0x1594193849520dd) (w 0x1c2c26144958e1e 0x12540f785650f16 0x12561ea883d122e 0xefc5de8fbd0a45))) (q (q (w 0x1c3c24a812112d6 0x6a425b885517ee 0x245c393883507aa 0x220d4c909107a) (w 0x6a444840098e1e 0x31aa0d4c00311f2 0x1c3c75f85010ede 0x112c2228923207a)) (q (w 0x245c0b28908888b 0x1116491844502cb 0x24240058ca7122d 0x1aba24ac8350ace) (w 0x245c75f903d0a02 0x12542b381fd0016 0x24244918835088a 0xe47c80030352)))) (q (q (q (w 0x32f469982bb0fe1 0x7f42b381650353 0x2dd20b2c031069a 0x4841ca4445985a) (w 0x15f442a805701ce 0x14a418a88350b4a 0x39e4848529088a 0x39e07387670b91)) (q (w 0x111628087671601 0x12561d3876d1039 0x111407380d9165d 0x272c63540e78a52) (w 0x2400944b795e6 0x1fc40a184450aba 0xc4449891701ce 0x39e47c800302ca))) (q (q (w 0x11162228767096d 0x1bc402b859f0239 0x2504222890910aa 0x225c0b28031092a) (w 0x39e47c800301ce 0x4ac484805702a1 0x20d407381c503ee 0x15e47c800302ca)) (q (w 0x23e402b8561112d 0x248c66c891680af 0x2152073c90900ae 0xe9c1d2894120a6) (w 0x4bc737411d86e2 0x148428f8023094e 0x2a2c0a885e702ae 0x165407c87751a26))))) (q (q (q (q (w 0x132c2f3416583ba 0x1a422d848e83bb 0x5545d185c500d3 0x3b9c4a08c3518b6) (w 0x75447189390696 0x29544464445807e 0x242409581d5088a 0xd342b281a8888b)) (q (w 0x1714031806888b7 0x17840aa8ba318b6 0x24e438389410b26 0x24240ea812b11c6) (w 0x88c619888c80d3 0x1a44dd87f1045a 0x1256088853b0666 0x125225bcfbf1119))) (q (q (w 0xe9422284b70696 0x111622d88350256 0x24e424ac1651211 0x116c41a84b791c6) (w 0x1116491844510aa 0x2f6c46f857710e9 0x2fd44c0871b140a 0x41b4830451f87aa)) (q (w 0x147c3ea89410b26 0x238c484811d00ca 0x116c41a81d1088a 0x15c49188f901ce) (w 0x223400180310e12 0xd2c17c8914823b 0x39c2228813023a 0x23e4001803100ae)))) (q (q (q (w 0x1cbc2cd8854823b 0x307c1b883a50d92 0x9d44a882350802 0x37545fb834b13fe) (w 0x223417c809107aa 0x4744968c330de6 0x116c41a84451026 0x248c001803111f2)) (q (w 0x476073853b00ae 0x7cc41a849510a9 0x248c471893903f2 0xdba222c11d00ae) (w 0x125614689511486 0x9d41218a99206d 0x1a44dd87c50fe2 0x4ac10183a51292))) (q (q (w 0xd2c0e289230296 0x18e449a451f9026 0x9dc49682232072 0x20d46fc85651b7e) (w 0x39c02b88f90a3e 0xc018834b023a 0x4fc6ab4445888a 0x33542ab451f821e)) (q (w 0x148e2b2844d0282 0x15940ac857f0149 0x20d40cc80db0316 0xcd4368806906de) (w 0x36e189833318c2 0x2424291c5230fe1 0x248c0f7851f10aa 0x12522bbc34b038a)))))) (q (q (q (q (q (w 0x80c03490370332 0x36c1118577106a 0xbbc17c83131026 0xfc41fa82e7134e) (w 0xc447c834b088a 0x39c02b89230006 0x2f744094069823a 0x215206dc1c503e6)) (q (w 0x36e44680db096e 0x16ec474844b1abd 0x1c240e289091516 0x45c08785228333) (w 0x71449180311212 0xd340cc81ef10aa 0x20d40f788550aca 0x36e018892301b6))) (q (q (w 0x2f6c4c38b7b0665 0x36c5944199874e 0x39c08e8069111a 0xe47c800300ae) (w 0x35fa02bc0931b7d 0x12a42648045087e 0x170c67a87450bca 0x1160e88c6702aa)) (q (w 0x30d483685c51431 0x74437b80ff0b26 0x36e41e894080d3 0x2592073c4bf0d19) (w 0x1994538411d8b6e 0x124424d811c87e3 0x111617b8fa8823b 0x2e413800b1051)))) (q (q (q (w 0x4b443f806f1009 0x442344b78002 0x468345239092 0x44814577987e) (w 0x1bc40345c99222 0x2f8225bc4b71102 0xc2346c38d20d2 0x1f9c33846af919e)) (q (w 0x20da255c4ab09ea 0x8a42b844f58186 0x15c665285e08453 0x5fa338d0351219) (w 0x15362a68f8b0d0e 0x62385c37312ad 0x10cc009452b8a56 0xc8c3648cac8867))) (q (q (w 0x1d162848ee28e87 0x1e2e42380e51091 0xc23d3c3af066d 0x1e9c7bc47c59866) (w 0x6440d247a781d2 0x16ac2d280128fab 0x1e76285879c8fcf 0x20760728dcb0c49)) (q (w 0x2982085c10b0349 0x16f426b483d8772 0x18cc705848289af 0x5043f845bd8902) (w 0x22460fc8ace90eb 0x141a182e3068d 0x240469e884c85c7 0x641bb8a6c9127))))) (q (q (q (q (w 0xdde2d48013002e 0x1d1244bc8751901 0x17ec3008dcd0b96 0xe2c82d45cb83f6) (w 0x4fc640438b800a 0x3b1c5654601912e 0x41c1c54745959e 0x2c4c596489781ea)) (q (w 0x22861b88d60913f 0x228e43e842310fd 0x1202453cf3f18ed 0x106a454c44f1626) (w 0x3bc444748bd8026 0x13402c85bc919f 0x236661988808b7b 0x212246ec8cf10ed))) (q (q (w 0xb2a474c8b30712 0x236448642cb802e 0x3dbc2d282ca91b3 0x6416549158b56) (w 0x25260958e108597 0x22ca38ec71d14d9 0x5524abc8b101ca 0x175450b495b9bb2)) (q (w 0x371c40949758d36 0x22f600b88bc92f3 0x19ac36249818a56 0xb2a4c1c34305c6) (w 0x3a724c2c5a70b5e 0x16040aa499386e6 0x265665382ca8b03 0xb2a295c3170a55)))) (q (q (q (w 0x4ac5e045018a02 0x26b617c8c689357 0x30ea4d8c2351ab1 0x3c841b249b9878e) (w 0x2b9a1b2c6d10d26 0x31ec3a8849109a6 0x7c42db49cb876e 0x126c24885f70bfe)) (q (w 0xb2c6b4844893cb 0x239e28e88e68893 0x21da4f8c3c1151d 0x1c3c1db4a29839e) (w 0xe961d28030948b 0x2452524c5d31dc5 0x173c63d4a5596ce 0x297636a86d11762))) (q (q (w 0x298611583a30669 0x17544ae84d9142d 0x19b43e5495d8e1e 0x4046cd87791c0e) (w 0x1b04363871501e2 0xe346cb8ee11436 0x2b12078c6f10612 0xe340788ee10992)) (q (w 0x13267dd86248203 0x13bc0fc81a910f9 0x72c4aa85e70ff2 0x19b644683d512fe) (w 0x3b845a78beb0ef1 0x1b2436580d50272 0x221c11e8341068e 0x1edc3d58b09079a))))))) (q (q (q (q (q (q (w 0x1f2c247887d051e 0x16fc2e284f11406 0x179c83687f90b76 0x5a40e281f91516) (w 0xc440d837d0cda 0x222443c8e3902ca 0x22042ca86f507aa 0x2edc66340d59f26)) (q (w 0x1c1c25f8c23140a 0x1d842ec8bf1130e 0x2ee44b5466d8e36 0x2ef451b83bf0a36) (w 0x72c3878a8b0b76 0x354447866d0062 0x64c43f8f931102 0x19b62dd874a81ab))) (q (q (w 0x132644090950991 0x206c2b28a3b10f9 0x1654444887902ca 0x63c67988848e2b) (w 0xc41848ab5020a 0x13c43fc81f902d2 0x15b42ca81930bce 0x223450185d908be)) (q (w 0x19b426481cb0e2a 0x206c7bc8ba68e2b 0x1c5443e85650e97 0x21fc0e584c90326) (w 0x38cc6af40d581aa 0x30bc2d78ee312ea 0x42543878761130e 0x7b417a8aa68993)))) (q (q (q (w 0x137c26987f91036 0x254450b89551aa6 0x3ef42ea888d077e 0x16bc2d38ee31c66) (w 0x425438787610b0e 0x2212264c4c90062 0x132442987050c86 0x19ec5248c448e2b)) (q (w 0x1c544468e330cfa 0xeb43b084c90e82 0x3f22264d0950e1e 0x1c842f78a030cf2) (w 0xcec5c1881a8e2b 0xabc0cd819f02d2 0x18e444287090456 0x280c01882f70752))) (q (q (w 0x1d541df85270b0a 0x1c3c39085ef110e 0x66e41d87150eca 0x67e2c984f10a9d) (w 0x27c43f887d0ff2 0x15640b681af0aca 0x206c0908b6f03de 0xefc0cd8d5312d6)) (q (w 0x223c29387210eaa 0xea438787650992 0x5b650182f71076 0x7bc4d98dff035d) (w 0x1f2a0cdc3d516de 0x2e442e287a31462 0x30d45e280671746 0x319c43f854f83a2))))) (q (q (q (q (w 0x744444887902aa 0x223c0cd881b0256 0x83c25287650992 0x19fc1d480a9055e) (w 0x2a64468a0305ee 0x1d9450182f719a1 0x7140a8881a8337 0x6b40d580e902ba)) (q (w 0x265a0aec1211962 0x27c19a87f91b0e 0x5745b141ad854a 0x4844b58031035a) (w 0x66c43e8a3d0abe 0x1d5c36886e5077e 0x3b8c34a89630ea2 0x1d941ea816d0152))) (q (q (w 0x20ec1d482830e1e 0x2a64468a0305ee 0x5762ec84b30b61 0x1d4435d87131499) (w 0x5b43478b7c82db 0x1c3c44786f102ba 0x3f220cdc587111a 0x1d9434a8ee3210e)) (q (w 0x5740b641ad85ee 0x161c387888f0de2 0x13240cd8b09035a 0x223450182f70eca) (w 0x26cc1f9800882bb 0x5b61ea8b6f0aca 0x5548368c670a9d 0x2df20cdc1d10256)))) (q (q (q (w 0xefc0cd881b02da 0x15ec43f87550bde 0x280c17b80a902ba 0x1324447888910f2) (w 0x22343b2870f1076 0x139471088508153 0x284067808f10fa 0x138c3fc857505fe)) (q (w 0x17842ef81d50362 0x129444488790b26 0x21fc378813903de 0x13942dc415d9dc6) (w 0x1f2417f80a1019e 0x138c3d487f90aea 0x177c6cb81d50366 0xf3443f85930bc2))) (q (q (w 0xc240ae896b0796 0x21e40f781690062 0x1294264888f1112 0x66c43f415d9dc6) (w 0x17542e9815d1036 0x21e444680a90b76 0x20ec264888f1112 0x319c01f8e288153)) (q (w 0x4ac0638ba31722 0x21fc252849103a2 0x139c3fc81f30142 0x222443c84e309e6) (w 0x57606a883b0152 0x223c43f81d11789 0x35441d84c902ba 0x1840e88bac82bb)))))) (q (q (q (q (q (w 0x162c714415d82ba 0x28ec54b901b18ce 0x21fa0b4c1d10256 0x1b2460f416d80ce) (w 0x25543c186690086 0x164c0348b911746 0x1bc40e88c6702aa 0x21e443f80698256)) (q (w 0x3b8c26383d51112 0x2a4444887902da 0x5b641d84c9111e 0xefc3118f910199) (w 0x34c5ca8f3705d6 0x16140b4879f030e 0x161c2cb81f3091e 0x2a5c542901b0a26))) (q (q (w 0x222443c845f1476 0x15bc24d86a50bb2 0x55403081510e42 0x4ac264888f03a2) (w 0x2f14265806881a7 0x744069887f186a 0x1c3c1ea888910f2 0x20ec264888f0152)) (q (w 0x5740b685d30a4e 0x6dc4b5406981aa 0x177c069c5e7208a 0x5a643e84ef02bb) (w 0x31c5dd80a10309 0x1c045d88da10aaa 0x117c2b284fb011e 0x25543fc82eb02d2)))) (q (q (q (w 0x1c3c264888f0b26 0x1c8437181ef0d4a 0x1b441b680310e46 0x3120b6c87f0dca) (w 0x1d543ad83fd059e 0x25ac3ee83bf0136 0x5f45048121027e 0x159404787011b42)) (q (w 0x1a94387816908be 0x164c4aa87f902da 0x132444781ef10fe 0xc1c0db8342818b) (w 0x3acc2ef85e7208a 0x190c43e888509de 0x164c062803108b6 0x1a94264888f10fe))) (q (q (w 0x1c0426140c583de 0x31c01880150282 0x2842b2845b011e 0x138c27787f910fa) (w 0x1a942c985df12aa 0x174c771887f03de 0x206c06285bb0baa 0x132444780a900d2)) (q (w 0x21fa034c0d51076 0x182c0e140a199b2 0x2a628e88330e56 0x2a436486210689) (w 0x20742218d41004e 0x2a6378859311ce 0x1a603480a11101 0x116292812d0089))))) (q (q (q (q (w 0x21fa01bc0370061 0x31644080a18002 0x1a444180c78b9e 0xf3411e834681ab) (w 0xd5c443831b0f62 0xa6c4428acf04c2 0x1cac55e87f906be 0x4ac5a38e0d1dc2)) (q (w 0x158c387887d1036 0x31044408adf0ac2 0x245400086f5111e 0x17f443f85870b5a) (w 0x1d9c1ea88890bfe 0x220c0fb81930d4a 0x1a444180c700d2 0x1bb43028884818f))) (q (q (w 0x1b2c074832f15c2 0x27c0d789e1060e 0xbac56f8ae51786 0x61c34e83bf12a2) (w 0x16143b787550ea2 0x13fc77185270e42 0x4ac70687f90a12 0x15842b1887d1036)) (q (w 0x3540fb87670bd6 0x220c00088810e1e 0x29542fd409f80d2 0x21fc0008881013e) (w 0x1a943b380c701aa 0x27e034888303ee 0x40f440d8f791a49 0x220c43f80011102)))) (q (q (q (w 0x31e04f883b00d2 0x265c06ac1c718b1 0x145c71c80310e8a 0x168c3b7888f1a52) (w 0x17ac2598b671dc6 0x20ec352876707aa 0x220438780c7013e 0x31e03488830002)) (q (w 0x3de404f8d251075 0x17ec2b1881b02d3 0x444085cf018e 0x27c03488830ece) (w 0x27c0b440c790fe 0x220c06381fd1036 0x21f204fc87f00d2 0xd5c20440c78ce6))) (q (q (w 0x8fc4fe41698be6 0x39f4443416d847a 0x291c0b68235110a 0xd1c365830f0a66) (w 0x4ac0b483bf1786 0x1fe40ff8c270b0e 0x1d9c4448879018e 0xbdc147887d0dea)) (q (w 0x444085cf1406 0x220c04f888d10fe 0x289a063c14b00d2 0x141c7718477189e) (w 0x158c0fe903d15e2 0x173c38780c71036 0x1d9c43f80011102 0x27c44680691106)))))))) (q (q (q (q (q (q (w 0x142c81e80c4818f 0x220c04f888d018e 0x349c44040c580d2 0x1d2a0b4c87f0002) (w 0x5a40fb81c5018a 0x1d9c04f888d018e 0x1a643f80691106 0x344c2ca87871431)) (q (w 0x206c444883b1ef2 0x3164cb8030813f 0x11204fc6f5013d 0x9f44ec40458b86) (w 0x21e431e887f20da 0x17142df88871112 0x2512063c1cf180e 0x5a641d887711ba))) (q (q (w 0x22020b6c3c7015d 0x141c34f41858002 0x6c60348876835b 0x6ce34b896f0ea5) (w 0xc20dbc6fd1551 0x174c8484115822a 0xc5401841d58936 0x3ac4cc898683e7)) (q (w 0x1dac1d542619662 0x2d943828654855f 0x192447583ed12fa 0x1a94393865106d2) (w 0xc3e072887f0a76 0xd3408c83b106d1 0xc3c3b580e50d4e 0x231420343158a76)))) (q (q (q (w 0x19c47c3880505fe 0x1a9c1a68119062a 0x14ec3b5830f074e 0x3944f380e510fe) (w 0xd3401842ff87aa 0x76c07b8384861f 0x32b41488eec862b 0xdfc37b903b07c6)) (q (w 0x40f43b38b66865f 0x9c41968274869b 0x87610e8030865b 0xc219ac3350061) (w 0xcdc01843398672 0xdb61cb8030866f 0xc21cbc3a30061 0xccc018433b8676))) (q (q (w 0x47e18d811e8667 0xc2087c10f0061 0x1c1c0184117822e 0xe9e38480308747) (w 0xc21a5c34b0061 0x88c018434f869e 0xc4e18980308447 0xc21cec39d0061)) (q (w 0x894018439f873e 0x8ae1158030844b 0xd5a116c22d0061 0xc6c1aa43578636) (w 0xd4e18d835286ab 0xc2198c3310061 0x267c01843ab8766 0xff64ff80308767))))) (q (q (q (q (w 0xc2221c31b14d5 0xc6c18c43af875e 0x130e42180308633 0xc2015c02b0061) (w 0x2cac01844c99442 0x144e56580308a13 0xc2292cb150061 0xcf4018454f9632)) (q (w 0x15be6a58030867b 0xc22bacc130061 0x261c018457b97be 0x16e65f680308b2f) (w 0xc22f5cadb0061 0x27d401845f393f2 0x188643880308bf7 0xc2334c8730061))) (q (q (w 0x358c01846a7918a 0xb6616c80308e03 0xc2383cd090061 0x6040184709938a) (w 0x1c5668c80308303 0xc23a5c8190061 0x216c018476b9072 0x1e7e61780308f0f)) (q (w 0xc23dbcd210061 0x38ac01848199a66 0x32e06580309067 0xc241cca250061) (w 0xc6c77a484391ee 0x21c6756803090b7 0xc2439c92b0061 0x36fc01848c59d66)))) (q (q (q (w 0x24ae18d8efe91ef 0xc24b7c31b1df9 0x3754018497d9b82 0x128e251803092ff) (w 0xc2405c80b0061 0x2694018498795fa 0x180e3018030932f 0xc24cfc9c10061)) (q (w 0x3c6c01849a59c62 0x27167b180309383 0xc24f0cf650061 0x26ec01849f595f6) (w 0x27e679c80309377 0x3dea4fecf290061 0x357401849ff8636 0x285e79380309413))) (q (q (w 0xc232ac31b0ca9 0xc6c51a499b9336 0x28967a280309443 0xc2513cfaf0061) (w 0xc6c075485990b2 0x28c6654803081d7 0x69a3d7c31b0f5d 0x300c01841a78636)) (q (w 0xa2618d8288946b 0xc246dc31b11b5 0x33a401840d781ae 0x28ee7d18030946f) (w 0xc232cc31b0cb1 0xc6c84f405580aa 0x4460888030947b 0x82a523cc530061)))))) (q (q (q (q (w 0x1834018420b8636 0x18363e780308637 0xc2061c0c30061 0xeec01843038606) (w 0x116e22d80308777 0xc227ac4f50061 0x378c01841a98352 0x53e0a780308f9f)) (q (w 0xc2114c2290061 0x1e9c01840b5816a 0x29265f880308f4f 0xc228fc51f0061) (w 0x14f4018405780ae 0x6660cc80308a7b 0xc23a2c7450061 0x298401848d991b2))) (q (q (w 0x29565768030949b 0x862018c32d0061 0x29fa10cc42913e6 0x8c01085350d96) (w 0x10a62b181d4865b 0x274409a82130715 0x14d64b58a2f1436 0x1cfa158c2b11221)) (q (w 0xcf238ecdcd0e3a 0x27ce0748105061e 0x8062d4876d0401 0x20e37a80f90105) (w 0xd1411f8b311221 0x214429986cb0272 0x1104263820111da 0x23f437a89130b0e)))) (q (q (w 0x23b4041882913e6 0x1db447e89130402 0x131c2d685230b0e 0xfc3e740838882) (w 0x26341878851067a 0x1282100c91313e6 0x35408c423f8c0a 0x1bd43b685d90402)) (w 0x16b4291858711fa 0x8060418441098e 0x20c2b380d50015 0x20e47e85ad0a46))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15100207189),(1,131954348261448),(2,67),(3,32946918257610494450909188),(4,120411020517526),(5,1013427577392660504),(6,1769950938648330244),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(21,846777894210412596),(24,6494015113552253222964),(26,13423386765),(27,9002857885867223064628),(28,9003042556543166087317),(34,4612163453320042184729),(36,21460979183044415166013461),(40,999917878961578119),(42,8523427196330985947188),(43,8449514115398290841652),(50,14647097636780345917465),(51,3911146639524423548953),(52,12953387048),(53,382828509992763397),(54,8265105201110352314453),(55,22541666271249),(56,4462526301070446559319323194892305),(57,900803498021822473),(65,626465670110180503403785093206),(66,7969916788280344584325),(79,415995006915099837209956909088),(80,123706333126696),(81,10804731924),(82,9076798003793396162710),(84,170158797699029968925559553162870994042902),(87,4612163436276135477273),(88,62128917061649),(89,77379554463065167384551569),(90,9335137974922450968628),(91,126457260245020),(93,1013430877135978650),(94,9445872513900143747260),(96,148380726276937133354443399985792811409452),(97,138548733771828),(98,833201118925619224),(99,38218712633144074604292068518945685529),(101,1139516818797789208),(104,25388475337674377253666820),(105,436901396831928373),(106,5704491033),(107,8892371100948961239092),(109,131949717749847),(110,1139545961829769405),(113,72846267165480795585749161),(114,16979255381),(115,1135037413527888044),(117,1139537709519003701),(120,2535563671553291239534039881023517),(128,20771337602317833480787848560290103325),(132,1139544861647274177),(133,5111721884058499449252898944483468),(135,84122639949876),(136,1080950232232017972),(138,86321931657268),(139,84122639835188),(140,139102583455768),(142,77380550627777544346738844),(143,702643465285042229),(145,262463238002884740209696759812),(147,594280740356436313128825266197),(152,132506252279981),(158,51682885386247),(162,1139534415481462938),(163,85772108734599),(166,1085494517749522601),(167,72845676707532602547552308),(169,1139537164662710374),(174,53332488618037),(177,80273342496881),(178,3911146639523953483801),(179,8302012232496072245382),(180,1135012670489198632),(182,563008231967301657),(183,9445872500154973249752),(191,9445872513900143747292),(192,968358592548855860),(194,1013427575177519144),(196,42540427911502140714521450621486940213),(199,139103590424749),(200,121508518387858),(204,626471413208862993689460506676),(205,37783064411064565169143833),(206,4612190471619271630920),(207,563003285440110609),(209,12818505781),(211,5111711971772292256281481385705525),(212,594276508784246998313030852660),(214,9335137992517187469517),(216,11274813480),(217,77380476935391137280688303),(219,563000534983155732),(222,1085494518890438849),(224,8254898198),(225,20771540441269150579615138970130284616),(230,5192923328738151319620532168294486),(234,9076834032590415126728),(238,436901396831920160),(249,12013690932),(256,626465670110180499003523383348),(259,15089819494550180372486),(260,224307217989731),(261,5111761502976050173704969630416949),(262,139104396042430),(264,562979093835259945),(266,309517050082104426002456453142),(267,454899300049461268),(268,4280099535395781509125),(269,10773348923201055662084),(270,95119098552372),(271,77380587521266241991418016),(273,92919806599220),(274,125905424130100),(276,7121289984299857125428),(277,125905692565556),(278,125905155432500),(279,69823878770930478168055943),(281,119687567288493311418531906),(287,9003051565391755378821),(288,3763527633344072458260),(296,4279937393165282484265),(297,123160269340877),(299,127008761307337),(304,76473081499803378344714324),(307,77380587593330983593230422),(309,1085473623807041588),(318,152464114477142015958780081212701322723377),(319,1806001728584532012),(322,508942496181723153),(324,864759856120029237),(325,68723033743380),(326,12483674284),(335,12819341489),(337,9003096602489420095689),(340,140751515803838),(342,596756317834716412269228965913),(343,1139543211641413805),(344,72846230204433155794714710),(347,8892344072204908527752),(349,7933005276386017091719),(350,1130534363857297580),(351,106115557081140),(352,138554573111420),(355,13825794191),(357,131956026753228),(359,16040190086),(363,252559717614711136174987091972),(364,8449455555407921709108),(369,3910988990995329368068),(370,119687788433222472697184272),(373,106115355779217),(376,963856087936106549),(383,76473450290555920631726167),(384,68723839246356),(385,1130504672546816052),(386,8892371100951109099721),(389,2353007121981125211345342355881990),(390,105562780213273),(391,106115288473652),(393,12550823988),(394,292763115857354777),(396,12013756469),(397,72846562344937014544752692),(399,32988905898004),(402,5922750836580945777829956307550212),(403,1040449724912705683),(404,9445872508951536042172),(405,1139528366422466646),(406,35061984954021302178488325),(407,562985691106353184),(408,103914923008052),(409,846777896022474804),(410,9002857885867223318580),(411,9002857885867223187508),(412,9002839868169239298100),(413,9002857882567748780084),(420,1139543212379652149),(421,106115288604724),(422,8302007728900203356313),(423,101716168220724),(425,105565532782645),(426,105565532651573),(427,101716101103669),(429,16913186940),(431,4094124054),(432,1013422626637553797),(434,633899658091961546534859497672),(436,15436415060),(438,106115557187636),(442,2292174755704676234238833056808989),(443,76472860120873842840051777),(446,563013731270221853),(450,292763115857379348),(451,562985690569318417),(453,309517048606306346713332465668),(457,307041168638452084350478680086),(458,15944596504596),(459,106115557072948),(460,1013416031379857565),(461,139103724642493),(462,103916399468596),(463,139100906020916),(464,1040455771220181161),(465,16980549684),(466,106115556941876),(467,16443547700),(469,139100905775156),(471,103915527053364),(472,9335137995815922622489),(473,7969862720892540354612),(474,139100905914525),(475,9445840983204455760091),(476,563013731471810620),(477,950360687451996212),(478,1139543212245655771),(491,563000536661114948),(495,8892199942721033732249),(498,1139534415212847257),(499,56629010014249),(502,139103523487844),(504,1067421837338255380),(505,10133946421),(510,869289847180820532),(511,8892371098750474723463),(518,80273342496835),(519,262473514794756239832910438404),(520,9335137986467725099094),(521,262468981064588178354757353476),(522,1085491220020134095),(523,108311694327940),(524,109411205955716),(525,116008275722372),(526,124804368744580),(532,74357424422003927749820569),(533,11953940561512800755716),(537,1031444175261311109),(538,1031430430090666036),(539,112163609419908),(540,68916446482413364322566276),(543,32040334685965505014628377),(544,9335065932723589333078),(545,475419754582110236312508629017),(546,9445818445962919026861),(548,594279228978089160663209410695),(555,8892371100950370828488),(556,1035941177416278150),(557,72543482182159084301787188),(558,123709420994624),(561,32039744336098753486462996),(562,3579082729299831693337),(564,8449622213886123122823),(565,8892371100945806835844),(567,8707894637619850805385),(569,562979093835128857),(570,7969822190145161552008),(571,132506655138011),(579,9445746396616225120464),(580,609139345890752032264712487080),(581,8302025743298712903840),(582,139101174472756),(583,15053020595190753755202),(585,112709740839044),(586,7121289987050045800602),(587,1842023930479697924),(588,113809252466820),(590,139103322169534),(591,120406322233476),(593,9335065917327406268468),(596,53332622811168),(597,277331515718223329419927584784),(598,8265109703064537825376),(603,8301998695858196127766),(609,9335083931726922383412),(610,2150190453584585937943940529537028),(612,139100905914420),(616,138553499295951),(619,53332421566486),(621,64684652643871108207656985),(622,1076479072627450006),(624,1040457422434017446),(634,138546787024920),(636,1013432526067826774),(637,8043721778971679006760),(640,8855450585157538005193),(644,8449437545956878884916),(646,74357239914028594649202823),(649,77378373754333814076874804),(655,64987179224159199817785396),(657,123709420699676),(658,1022420481855488052),(661,74357940935334443680751763),(663,105007722922001),(666,4612163434076306743316),(668,50583239688212),(670,1085494519158644788),(676,9224444012877531635902),(678,633901773675301928533071823017),(679,1022418281489924148),(683,999917878962077846),(686,1013428127551529110),(695,8449437541009076674612),(696,702630267856863264),(697,76473450452700903064961188),(698,134698496589876),(699,1013429777288773836),(700,279806488991789446951831347229),(701,58035376073968822730784820),(704,7379346194011798052886),(710,436899197472735261),(715,139102986444852),(716,20771540433841510343871323326378377248),(720,4381478367606713826228097866858628),(730,138553499295900),(732,869298640253255708),(734,69823509836049005923197063),(739,6107619353),(740,126458938441830),(741,633893310309008285960389140520),(753,4169401061505434361873),(756,9445872500154771898583),(757,68009198656824037600297012),(759,1126032413497737409),(760,1013428677844287623),(761,9445872513899069415476),(764,1153048513099817150),(765,9335160519309470924852),(768,72544072572557683256926340),(769,1139516819939426356),(771,15436906723),(774,1031430428882681908),(776,122105677222655503794348064),(777,125358687567945),(778,125358688501846),(781,129757741613220),(784,633901773785923822537653157940),(786,138546787311701),(787,5071206587893929989214439466221718),(788,5071211537235903418585006428446870),(791,124809201172684),(793,130857387475110),(810,73753182900152591254356021),(811,139103657705574),(812,58829577011253),(814,562985691710398481),(815,8302030241949530955840),(816,1139516819939524761),(817,1134975282328608797),(820,1085473625417711668),(822,122602056753181),(824,139103255052384),(825,4899151889),(832,9445872513899338244253),(834,9003042556543501705380),(835,76473561187227784720392392),(836,1080994217999302828),(837,1135039063399170220),(838,562996686222499860),(840,1085494519158989007),(841,1103503968993730758),(844,633898145938445743130206732312),(847,76473450434700799750308045),(849,1080995317645164718),(851,1139543209829457972),(852,46731190542358),(854,62128917241873),(855,77380587633869974691758132),(857,53332488618049),(864,68726725247036),(865,562996686692261908),(866,68726725247027),(870,56826413324833400558870668),(878,633883637574033565446756810772),(887,1153058959735447774),(892,1010196855158174859230102298690),(896,8449478083852492767284),(899,633883637721715628623592063028),(900,9445872513898734166068),(901,382841706414252057),(906,689132665597231156),(908,1139543212245663940),(910,42540427918929781171698269238546890912),(914,864776898751397949),(916,77379554490087315441574048),(920,127008761372879),(924,16108011748),(928,1153060608667254972),(929,37783211994006760236425236),(930,9445602261633181294644),(933,1139543212245098548),(934,9335151503314123161757),(935,9445746397715736666272),(939,140753462083774),(940,125355601207437),(949,8117436673482284015668),(951,9445840983204455735511),(952,1157563109051465920),(953,1751936540138848260),(954,436895898602283028),(955,1751958533056086060),(956,1787965337157812228),(957,37783064370525570580578357),(958,1823994134176776196),(959,1842008532686258180),(960,1008898681883779112),(961,178283314408939000453610389508),(963,1031417233669251124),(964,76171218979794942963597436),(965,139102583488540),(966,69215615241799853479993365),(967,4612122915425703338009),(968,46733271146525),(970,2662693),(971,3186983),(972,9261373541367915528231),(973,1085494517749522608),(974,633898146196754203359212470408),(975,1153060607525888052),(976,436884902144081945),(977,2271892346101135253292025345753104),(978,1783483730447679532),(979,40545186275566254488463338508478906389),(980,1819512527466643500),(981,1842030525603495980),(982,139104396026076),(983,532374972499419537690206568501),(984,262462633392378466706752110620),(987,554661821366919902792569225268),(988,901254202544546668358113001492),(990,3252549),(991,1035947774888738984),(993,126456656355462),(994,8412152194057900466201),(996,14942340130748496445506),(997,14610298737421724516418),(998,68010268680581851062206621),(999,7895895596213285339188),(1000,3318097),(1001,1139543212849610967),(1002,547226323740569426758552666252),(1003,8264843959344669401113),(1004,80273342496875),(1005,8892362091551219982469),(1006,756685010740740136),(1007,1026900988382969956),(1008,900800198816596040),(1011,1013431426018943109),(1012,67793163363561775000773786327532978220),(1013,80273342496852),(1014,864771401797632064),(1015,1134987379439861884),(1016,131951194325124),(1017,963850593599782998),(1021,6509764628),(1022,9076811514592278274183),(1023,14647012061239996260375),(1024,657604719426961424),(1029,6235688622980073947152),(1032,508960090381426717),(1036,65289927187891973176582196),(1038,53332153114644),(1040,7969957318477028204677),(1041,684627416702812184),(1049,65289410719590305955356724),(1052,8301904131261742612532),(1054,20771540433842416595460132783610134557),(1056,9445872506202152755387),(1057,68916889154713392757547060),(1065,1139544860908855453),(1068,9335083926778113228852),(1069,8264825944947502260245),(1070,68726255427661),(1071,123709487784083),(1072,1035908187637710950),(1073,4362461201),(1074,1135039612551176399),(1075,33853944789817235360546820),(1076,382843355748802580),(1077,563000536661000252),(1078,132506654974145),(1079,9076811512392852299977),(1080,72241619626106454442934324),(1081,9445872498503692214324),(1082,8855405513423243591812),(1085,1008886589873487968),(1093,53332153114649),(1096,9445602263833815228561),(1097,8412417914133369233458),(1098,68725651234869),(1099,309517049491786097645614063637),(1100,594281042256102087718092349572),(1101,2150145887743171664255145149235206),(1102,2535578526833688868117143112482836),(1103,74357461319994025059098759),(1104,851249055560015940),(1105,900812291229392936),(1106,4362412049),(1107,8302016736648811298949),(1108,74357461319994024589295751),(1110,5839003701),(1118,981900731069595794),(1122,8449478078354129362996),(1124,1134992872366907445),(1126,15302459433),(1127,9297915703653281800232),(1128,19275956037725488262696618093675855876),(1129,869278299288141848),(1130,68725181653069),(1132,68917036823241569843183641),(1133,9297843628468399939605),(1134,9298023796647515365416),(1135,9445872502353526644929),(1136,138004212842665),(1138,9445818464106740195533),(1139,4612208489316315996228),(1140,7896071240446439505981),(1147,1031430428882436148),(1155,77380587615855029379383470),(1162,1080987620459790493),(1168,747659117976141924),(1173,702645110458195989),(1177,8892344063958369992857),(1181,132506655170758),(1183,508960090381426753),(1185,4362567712),(1186,4362567709),(1187,463924093772251215),(1188,4362280968),(1189,51682885672982),(1190,6383316631413488566420),(1191,76171551048213166906933438),(1192,12953575596),(1193,138554371768461),(1194,62128917282833),(1195,139102583783488),(1196,46733271146521),(1197,609133602644441523640219148296),(1198,9445872495206701088975),(1199,382835107532316694),(1200,328798508603850769),(1201,140753462083795),(1202,9445746396616157946057),(1203,4362567728),(1204,51682885394454),(1205,4161183766),(1206,5838979125),(1207,8855121764102300934165),(1208,1139536614974398665),(1209,999917878962176150),(1210,9445872511700449288399),(1211,9335137992515777699993),(1212,8855337954478413062225),(1213,2150098845719558045365482201071620),(1214,1013416030373150772),(1215,1153027618821636148),(1216,4990076945549834728880645088960690),(1217,309519165886873290878721638404),(1218,1139542661952815261),(1219,77380587498735597457145908),(1220,8302034753247350628505),(1221,977365238222061640),(1222,977365238222078024),(1223,8191322753158112985223),(1224,1139545961830031567),(1225,17614339910880350967769306588158156806),(1226,8855410051111422886086),(1227,1112492474402766900),(1228,1139534415615606868),(1229,9445872497402972569652),(1230,8191327264457945718919),(1231,1139543209829277748),(1232,1139544861244620988),(1233,126459139850336),(1234,9335065917327406211124),(1235,106115355779241),(1236,981897982156275784),(1237,53331213230105),(1238,77378373745326615426211985),(1239,46732801245209),(1240,132506654916647),(1241,833250047998459944),(1242,77380144848943670346965168),(1243,262470492037476332793191841836),(1244,68723839246368),(1245,9002857885865813893172),(1246,77380144655278989490192553),(1247,968384434159108228),(1248,9335029888530387247156),(1249,88255274563517779733061636),(1250,6789185535630768283700),(1251,563012080190595089),(1252,7379454313388203778068),(1253,42540407651381805589938204784939696284),(1254,633901773675207332047424520352),(1255,65289410719603500095029393),(1256,3557064724),(1257,689132662241525788),(1258,972890232944377992),(1259,105015844151461),(1260,4612122914325856264217),(1261,1130525566757953671),(1262,9445872508950931939516),(1263,9445872508949925167261),(1264,77380587507737847567384628),(1265,131956697399320),(1266,633901470742785173434148708505),(1267,725163659089313856),(1268,7895931627206777421888),(1269,8892199939422498881672),(1270,725165861937872960),(1271,9335052421375286984858),(1272,1751958533525987372),(1274,9334881253798960111668),(1275,8523301086745796616327),(1276,9335092958717990477876),(1277,4868313155729237254552852064575624),(1278,1139511871331786804),(1279,7379400237759766896661),(1280,1139536614974398628),(1281,1085489570416959660),(1282,9335178527112857051329),(1283,1040445326731427912),(1284,1031448572971753524),(1285,1031439227391869092),(1286,2150175607070007400802309141545004),(1287,7969822186295728988181),(1288,65288783381671362859958405),(1289,562979093835186205),(1290,4280059002999605207060),(1291,1139543212245458996),(1292,2353021985120352418747715929972756),(1293,4026966036),(1294,76171329727819428086251716),(1295,4612122919273994133529),(1296,7084410015748688412725),(1297,63775701377060),(1298,77380144655278989490069556),(1299,9002880400566489784372),(1300,864783490116493337),(1301,125358688239702),(1302,76473634987712128386293907),(1303,4161183782),(1304,7121289979352054923316),(1305,76473634987712128990503090),(1306,8855504620655411175476),(1307,59243416400315122732539956),(1308,9445602264932790042685),(1309,8707894651364148551732),(1310,9298122869237550063666),(1311,1153054011731607725),(1312,20771540461078609133629948569108185160),(1313,16845750444),(1314,9445813956108596502743),(1315,69217939977452939333476404),(1316,1153060608667033652),(1317,114905475416096),(1318,73752924474574033730773044),(1319,9445602263833815408807),(1320,414377898519330836),(1321,77380550699847784177467564),(1322,8449509611799938670644),(1323,74357940935341591244529842),(1324,4612100396326712680468),(1325,83015275585556),(1326,5192905999089717960128788084482249),(1327,81919790981188),(1329,1040433780048076967),(1331,1026930671908069381),(1332,4612100396326712680473),(1334,1139530566855147724),(1335,7121298999747529801761),(1336,563009333223923732),(1338,563013731270418492),(1339,8302007728899599040646),(1340,1139536614236217537),(1341,7379400274594278998037),(1342,15436906537),(1343,382835108740366361),(1344,900799097895395409),(1345,16108011720),(1348,4612235521360111845453),(1349,436900846605959197),(1350,16118654228998587969906427055126519812),(1352,1139534415614607388),(1353,122602056810528),(1354,1085473624411054233),(1356,81915763957782),(1357,4362387481),(1358,1153060609338491070),(1360,3557081110),(1361,5570347030),(1362,29139205824517),(1366,6789122479188067024919),(1369,522464290046124061),(1371,4362510374),(1372,671100122327326802),(1373,53332622934045),(1375,563003284634443793),(1376,68009493773195773224362132),(1377,9298023790044271583285),(1380,1153054011731583152),(1384,12818202649),(1385,139103322202328),(1387,8523409190731657134287),(1390,76472860125360946706358420),(1391,106115557081245),(1397,1108016365720846471),(1400,77380144799408473029337248),(1402,65289410679057909577621637),(1403,9076870067985173766183),(1404,8191327264453851922564),(1407,436899746758762513),(1409,15436677161),(1410,2064501),(1411,95668787273879),(1412,8892371097102147199144),(1413,562997787881611284),(1414,1139544861982818492),(1415,56630687899713),(1416,77380144799411771899830473),(1417,1108012517093875847),(1421,9445859000898815402159),(1422,77380587521266241387331744),(1423,9445818464106471563440),(1424,15089914069593136472110),(1425,1013428677844189334),(1426,53332488675353),(1428,16107995177),(1431,1013428677844287638),(1432,139103724904655),(1433,1080943079768596521),(1434,132506654875825),(1435,8892344072204908544136),(1437,562996688168853533),(1439,65289669010057028514816133),(1440,9445840983753674440876),(1441,9298059818841827450941),(1442,1153058960070918207),(1444,16107765801),(1445,4362510361),(1447,562996688168656916),(1448,1153054011597578416),(1449,9445872511699845120186),(1452,15302459505),(1453,15302459476),(1455,16107995220),(1456,16108011621),(1457,9445804941212290506950),(1458,9335137994714801250492),(1459,1153040266292764879),(1461,8389140509),(1462,55529364168745),(1463,9445602261634255134873),(1464,12012994582),(1465,7047444454062500708488),(1466,1013428127752855750),(1467,35737684910100),(1468,508960089911697440),(1470,15436677288),(1471,1153056210285240527),(1472,15301746772),(1474,4362469408),(1475,1787965337627713540),(1477,1130522268155822230),(1478,53332488708128),(1479,490942942623146004),(1480,46731391868947),(1483,1071983719337238694),(1486,1153060607727689918),(1488,414377897445457925),(1489,53332421550112),(1490,1080994217999442092),(1491,2147688468),(1492,47833453936665),(1493,15436677221),(1494,2147688456),(1495,9445872513900344877244),(1496,972895731106570441),(1497,508960090381475872),(1498,981897982156210240),(1501,62871559003799854209179781),(1502,1139545960554700990),(1505,4161159193),(1506,563003285440167968),(1508,2535588435189964629980699823538204),(1509,53331683303456),(1510,1010193228122421059865476087840),(1512,68727262240860),(1513,563013731673063483),(1514,563013731270230075),(1515,1126030763626258622),(1516,7583834129),(1517,1139544861982597308),(1520,32988906012692),(1521,122608030015634),(1522,9076820523440800456902),(1523,563013731270139949),(1524,563013731270271035),(1525,782403796863485137507091390469),(1529,990860094923604020),(1531,141295566585920),(1532,1085494518689046718),(1534,1071983720276877513),(1535,1085494518957662409),(1536,8892235975917911023752),(1538,108312969494662),(1539,68723839295520),(1540,76473450488747290592059524),(1541,36876517584275186922176533),(1543,69823399088010775026008198),(1544,9335133491666540486862),(1547,9999482905),(1548,122602056712224),(1549,436899745617936407),(1550,1108016365116571771),(1551,3355754521),(1552,75564874335441879278264467),(1553,1008928926910218396),(1556,1139544862318362812),(1557,9076770979996205965462),(1558,981902929958609095),(1560,2271899778577775274351287710793772),(1562,563003286044188704),(1563,46732801286149),(1564,134706349531302),(1566,83573018345605),(1567,981902380337037398),(1569,1108016365452378302),(1571,14942245541958624911366),(1575,9076798003793396162695),(1578,68723033743385),(1579,121502545199136),(1582,76170222544800060187263008),(1583,132504104681649),(1585,648571678293106761),(1587,17593863946245),(1592,8412688185645274824836),(1593,9076838540037124849798),(1594,4094124070),(1595,972891882211819653),(1599,85765463941141),(1601,6308945958),(1602,9445859000902238060719),(1604,562996688168656921),(1605,35737282281494),(1606,131956697432092),(1608,4362485785),(1609,126459139260440),(1613,56629211316271),(1614,17614360195764927892965315670062546948),(1618,85770296369245),(1619,120411020517574),(1621,1108018014988288198),(1623,1076486768202145926),(1625,436900846606229533),(1626,47830702170120),(1634,4415991295129868275898312370162379153788649478),(1635,16107995304),(1636,1085491219684073617),(1637,1139545961628442814),(1638,77378373745327715944538272),(1639,950370032562618505),(1640,1153054009651175600),(1641,508960090381033489),(1643,9076838540037326184583),(1644,6510272597),(1646,126455112081448),(1647,68010268698602296885616785),(1649,120410953269398),(1651,53332488675408),(1653,16107765928),(1655,1099008066954502308),(1656,9445818463006959935664),(1659,4612208486566060204064),(1661,77380144799411771564171424),(1665,119688268350334854356123680),(1666,1153054010859184318),(1667,119860593524820),(1670,130302598054029),(1671,68725986992195),(1675,1153054010657718447),(1677,707149264137011284),(1678,53332488675357),(1679,138553901777020),(1681,1153054009718333616),(1684,1040455223679312073),(1685,4990042282019735149658621567631494),(1686,8892371076208741654664),(1687,9335178535360133865692),(1691,53330676531260),(1692,51682885287961),(1693,252559717614711136174987067396),(1694,382841706011574301),(1695,46733606690845),(1696,47834460635158),(1698,10805059644),(1699,69218973103236599478550661),(1702,1139543211977056432),(1703,130857387704518),(1704,112163609419941),(1705,4161183769),(1707,64987179224159199817810068),(1708,132506654916774),(1711,16108011688),(1712,563003285440069692),(1714,981897982155882520),(1715,53332622934081),(1719,51682885484566),(1722,9076798002144061571207),(1723,9445872511701321760988),(1725,6510092336),(1726,562996687028002841),(1729,69823399128566814393819289),(1730,77379554490089514531528857),(1734,9003051565391755419781),(1737,51682885672985),(1738,554661821920322225003855773841),(1739,563000534513369133),(1740,131957436235919),(1742,1139532208941039644),(1743,72240106916522971331068040),(1745,132506655170695),(1746,436899746289295377),(1747,292749920375586836),(1749,130300517253180),(1750,6510272577),(1751,1085494519158989001),(1752,8523413693780387496070),(1753,12684107805),(1756,16107995336),(1758,15089828512195668254741),(1761,127006881996966),(1762,85771571437601),(1764,8523364151435908554902),(1767,8892344075504718160017),(1768,77380144655278989489971345),(1771,10133848102),(1778,554661821920362761248994148500),(1780,9445602264933327044669),(1781,7895909108658213396501),(1782,549710667369995835210221011076),(1784,26296571781038489540403204),(1785,114905475432480),(1786,348491185633614272747026863485177120096416),(1787,436884902009765913),(1789,65289115463598735545761925),(1790,14647097636781151133702),(1792,1013428127752831126),(1793,77380144799411770892746909),(1795,19275834343267866352692088810019897350),(1796,563009333223759925),(1797,1076480171736342663),(1798,40133852315665),(1802,20771337609746077662833545067477958688),(1803,252559716987521837668862312452),(1804,262463238002880236610539167766),(1806,8412679160296561352741),(1807,6789163017631221293095),(1809,7121222419309793493125),(1810,1008926177124515936),(1811,9445872508952139899081),(1815,1040455773166313607),(1817,139104395911375),(1818,131956831617048),(1820,68725181423645),(1821,1139544862318452929),(1823,6510092348),(1824,563003286044188737),(1826,47832916992025),(1827,112163609419913),(1830,1677885457),(1831,436895898468089885),(1833,4612208489316181753876),(1834,382835107062530056),(1836,1153058959534121150),(1838,391851653038546966),(1839,1153058959735447742),(1840,15436906696),(1841,12013199425),(1843,11207893045),(1848,999917878962077875),(1849,950323299224297492),(1852,3726625148993857298457),(1853,144296838723706290206013813650359027146756),(1854,132506655170726),(1855,563013731203326020),(1856,74357719596934553090506952),(1857,262463237744544753136515039236),(1858,522468140014272531),(1859,508942496182009897),(1865,4612122903329531928601),(1867,46732801212441),(1868,47830433603591),(1871,56629211340841),(1873,10133970997),(1876,1099008066954502340),(1877,138546250604636),(1879,869283249036984348),(1882,1819512527936544812),(1883,563009332753956893),(1884,1135026966690889852),(1885,1035947774888738918),(1886,9335151485721332916377),(1887,141300197097568),(1889,47834259169287),(1893,9445602263833815384224),(1895,8892344063958034227353),(1898,8486285993161497190537),(1899,139104396042433),(1901,74357129233564148096352388),(1903,46733606690841),(1904,68727664771132),(1905,981897982156013608),(1907,1139516820946231456),(1908,69822882543159460287029401),(1911,8892235973167320187033),(1915,563000534983155748),(1917,125359359328352),(1922,47834460635161),(1925,4612194960923569856553),(1929,144128933447737351),(1931,8264848494286016135264),(1934,14315123785353289572356),(1935,77380144655278989490069657),(1938,9335047910077265846336),(1941,981897982155915292),(1942,34088216305711),(1943,105015239254048),(1944,8486403073003550941265),(1945,2213847997219260760069),(1946,62126769430560),(1947,10847144909993683369990),(1949,6308945990),(1950,55617081744409742328144007),(1952,15089819494548301324294),(1957,623994323798500117755466940549),(1958,8264843990133075779605),(1959,7379368705414207340568),(1960,9076883578784056729766),(1961,53332488675393),(1963,702645111263600673),(1966,1080990361922641959),(1967,58337681405931764137042065),(1973,9076838540037124849815),(1974,563003285440184340),(1977,178283314409033577145766584324),(1979,1139542110183596189),(1980,6198808653876867432469),(1982,1085493418036633764),(1983,1153058959735447647),(1984,8486204891529061244949),(1986,77380550699842283129659564),(1990,292768064733552672),(1994,3136216737647807332357),(1995,135805055565988),(1996,126455716831366),(1998,292768064196575261),(2000,8486204919017993052181),(2005,15089945617330784911409),(2006,77378373727307819205763225),(2011,633893310308999296356407574662),(2012,139103590424767),(2013,68725987008541),(2016,12886466733),(2017,103911633887268),(2020,15436906664),(2021,126458870366249),(2022,126458870956128),(2025,15302459560),(2026,1139543212245663908),(2031,125359358877792),(2032,131956697989216),(2033,114912321380484),(2034,16107003945),(2037,11207893057),(2039,8892303534860459884680),(2041,5387052824449413554269),(2042,6308945982),(2043,47830903496712),(2045,7895895594564756512854),(2046,7895967656007152246870),(2047,97311141625888),(2049,125357211066432),(2050,1099004218328096973),(2051,1153060608063168702),(2052,126459139588160),(2053,131956831649820),(2056,126457260212248),(2057,8486403077401261645857),(2058,131956831944768),(2059,131956697727040),(2060,1085487370991116421),(2061,53331616145440),(2064,563017030140862524),(2067,77379554359468630516023453),(2068,9445804946160092782790),(2070,13429734148748914237484),(2071,9076870067985174610088),(2072,4280027468456700321821),(2074,139103254085719),(2078,1013428127618572441),(2079,139104194666711),(2080,972895730905170070),(2081,139104396026044),(2082,53332488618047),(2084,7969822190145161461781),(2085,563000536660934676),(2087,563009333559468052),(2088,37783211921960161314578457),(2089,562996686692261913),(2090,6936696433976968110220),(2091,436895896656093206),(2092,563003286044188752),(2095,68723839246372),(2096,831929559901807477600748306448),(2098,9076811514592278274198),(2101,1085494518890496176),(2102,563003285440143392),(2103,9076770979995400216723),(2108,1153054009718202557),(2110,77378373754329416970010781),(2114,702640713217327196),(2115,9445818459157327061168),(2116,415995006915225937998315323421),(2117,7748474768760792842387),(2118,9003096602489420095684),(2122,139102583586856),(2126,1008885487811174433),(2128,9298059818841827352626),(2130,7969898743641104498820),(2131,8892303533760948240520),(2132,138553902006396),(2133,9335160512714548953245),(2137,1085494518890438832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080911 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15cc19ec64d122d 0x107c1078423121e 0x20c47644a18a72 0x294455983710942) (w 0x16b42918201020a 0x20e47e86f50b0e 0xabc17d8951080d 0x17640e6832b0312)) (q (w 0x20c2cb80830eda 0x15ac58e871c8313 0xe8c24689cd061e 0x191c1f641cd8eda) (w 0x624157c8ed0403 0xcac194833c8657 0x20c3b6818911da 0xeb455985228657))) (q (q (w 0x6240e6832b06e2 0x20e47e86f50106 0x7dc08c80d50a45 0x20e47e808303fa) (w 0x23f40fe80d51051 0x25f40c4c1f70a46 0xc241cc8a3c839b 0x7360418351039a)) (q (w 0x101c17c8e4d100d 0x3fc1b8876715a2 0x23f40c4830912b2 0x6244be81cd1052) (w 0x10141878828839b 0x187c11589510256 0xcae3b383a70c0a 0x108c48b81bd11d9)))) (q (q (q (w 0x107c195890f0cce 0x624041835b11fa 0x4ac414432b8cca 0x3a4211c8390733) (w 0x8ec488832b0a72 0xdec1af8c751792 0xf5413c827b06fa 0x23f437a808306b6)) (q (w 0x9e61b881cd1102 0x14e429081031d05 0xf543d8832b0a62 0x23f437a88cb1226) (w 0x8dc14d827906e2 0x734440823b1222 0xcae44b853484f7 0x23f4041835b04f6))) (q (q (w 0x9ee48981cd1102 0x1ec43658beb169d 0x9ec4b5834305c6 0xf5411b827f0f66) (w 0x23f4041835b1226 0xa6c13c81cd1102 0x311c3da839084f7 0x20e441480f9025e)) (q (w 0xd1c365853301d2 0xa6c13d8a2f0682 0x23f437a88cb07aa 0x108a13cc27906e2) (w 0x7040748341112e 0x9e43958a710d8a 0x1bd4041835b1226 0xdc40e6888111fa))))) (q (q (q (q (w 0x9ee08a883884f3 0xdc448983990656 0xd6c13c859f0a46 0x73444088fd0106) (w 0xcae327891684ff 0x2544203837d966a 0x25ac1af87b1051e 0x8ec11b891104fe)) (q (w 0x22040c4891307aa 0x167c1b88767039a 0x23f4041835b04f2 0xd1c13d839884ff) (w 0x167c291827f145e 0x20c1ad837104f2 0x3a4361427991fa 0xe6413d88390a46))) (q (q (w 0x9fe041835b11fa 0x8ec1618e591221 0x1c4c18783410812 0x414c39788290d92) (w 0xafc29183d10b3e 0x20c1ad827f074a 0x220447e86f50312 0x9fe13c8767039a)) (q (w 0x1c5c5e9852d1dc1 0x8e43bf8e830412 0x41c07a821116da 0xc2451783e71436) (w 0x6f422b435f8dea 0x123c48b890f098e 0xb8c3bf866b0cde 0xe9413d882900d6)))) (q (q (q (w 0x163c2ce89110a46 0xc4411c823b0b3e 0xd0c1a38ee10e5a 0x9e41af827f0382) (w 0x20c1ad88cb1226 0x73444088fd0dea 0x8ec1be891080d7 0x1d9c6e884b68383)) (q (w 0x9ec41482798656 0xd6c2cf8523074a 0x73444088fd0106 0x1ea213dc06b077e) (w 0x20a448b8c470cd6 0x244472c88710d1e 0x8e411d82b901d2 0x1b1c38b83450a66))) (q (q (w 0x1cbc36086c90e26 0xd6c465891304f6 0x220447e86f50106 0x1ac1df8767039a) (w 0x3b841048c0a84f7 0x8e411d8717040e 0x8445b683451d06 0xc2450d810701ea)) (q (w 0xd6c465891304f6 0x220447e86f50106 0x7044404207839a 0x81c1b88407039a) (w 0x1d9c0c4806b077e 0x322413c85228383 0x1b2c184830f1052 0xdc420281c1068a)))))) (q (q (q (q (q (w 0x624041835b040e 0x1d9c0e6888111fa 0x4ac0e0c06b077e 0xefc202830f1052) (w 0x81e3b3818900d6 0x20a418786690655 0xdc41d2852320a6 0x624041835b040e)) (q (w 0x6260e6888111fa 0x1df41e583cd0f51 0x82609a81c0840f 0x4e41048c37040d) (w 0x70419f81890422 0x244c0e6888100d6 0x20c1ad88fd1196 0x41c7ca831e80d7))) (q (q (w 0x1afc258861a8107 0x37ac19141898cee 0x23f20e0c371075a 0x73607483230e06) (w 0x190c4408225121d 0x1ac48642098c9e 0x1d6c3b8875684f3 0x166c078427b8e1a)) (q (w 0x170408085de81e3 0x166c770865b01e2 0x1b02078c38d000a 0x14422441018712) (w 0x12442f485cf14ee 0x1d7c2b08c1109b2 0xc4c376427fa07e 0x13dc28043118e46)))) (q (q (q (w 0xc4c1ce833a8647 0xc8c6948a44867f 0xd7e2e785ff19f6 0x22621bec54f0c39) (w 0x95a1c8c44b167e 0x112c38885550dce 0x18143868f6a8733 0x108e37e8742873b)) (q (w 0x156a224c0d90285 0x14340a19065185a 0xe340db44a18ac2 0xc45f44b181ee) (w 0x168c2d48c2c896f 0x209c76782fe89b3 0xbfe48185d90762 0x2b043a68475023d))) (q (q (w 0x279c4c583510126 0x21fc6c689f901d6 0x24245af864f0e0a 0x240c2ec845f05fe) (w 0x153443f40eb87aa 0x193432887051212 0x240c07588eb16b6 0x98448140eb8eda)) (q (w 0x3ae07588fc823f 0x1982130c6ad1211 0x161c2cb42ff83f2 0x201417f8827164a) (w 0x180a17fc8fd04c2 0x209c0e2812d1532 0x23f447f89a50946 0x240a096c99f05fe))))) (q (q (q (q (w 0x2404353820d0c76 0x267c43f848d16ca 0x343451d80ac85ff 0x153c0f781f9072e) (w 0x2242188a31007a 0xf6187822d1066 0xda2056c1f904d5 0x1754683824f10da)) (q (w 0xda64848a030ba6 0x1c3c39085d30ea1 0x11bc23c85548763 0x1bac0f984a088df) (w 0x39431244a18dbe 0x22bc32688be8a03 0x1b3c36f83388a1b 0x14b62e787288a43))) (q (q (w 0x15365388b8f1139 0x15ce6168fef1769 0xa0c1d487d5035d 0x187e3818a148b1f) (w 0x4e611c81390689 0x8e613b8ed504dd 0x173c81e84b31311 0x10b433b86168c4b)) (q (w 0x16c06f87f08c77 0x5d202dc47f02e6 0x19ae03e85650282 0x9e2337c0330155) (w 0xbb420142798b26 0x16fc3e446a78eca 0x1ab62f385e109d2 0x7e42f384f1100d)))) (q (q (q (w 0x27c478e44f1838a 0x41c69b8a230d87 0x2a7414f86b68dfb 0xe0c3c68d60853f) (w 0xcda38ec59314b2 0x245a394c3ab022a 0x8263348a310412 0x201a3a1c3091425)) (q (w 0x41542c389551b2a 0x1d0c424858f035e 0x1d9448c890d122e 0xa9420587610ece) (w 0xf3c4a8820f13ae 0x225c47e47438412 0x244c77b8a2f13a2 0xe2c5ea474d9102))) (q (q (w 0x28bc4b581351d06 0x244c440874d0426 0x201a109c6f71196 0x8d4136808d12aa) (w 0xbbc54a8917145e 0x254414783bf0426 0x84c13c88fc8427 0x28aa109c7430412)) (q (w 0x84c48c8661031e 0x84e4a8806b121a 0x2744330818f1c39 0xc2447e8105147a) (w 0x824109818f9092 0xac448b420992a2 0x220432786411456 0x14d47dc89188427))))))) (q (q (q (q (q (q (w 0xefc48988811c3a 0x3ff413642b193a2 0x28bc11a82b105de 0x63c4e8810d041e) (w 0x8240748951077e 0xd0c0dd81968563 0xbac06786cb0132 0x13cc40387751ff6)) (q (w 0x72c2f38a8b09c6 0x43c42489170b2a 0x243415881150cd2 0x82407488fd00d6) (w 0x63a04cc3cf077e 0xf4404c82bf0752 0x2b7c178409992a2 0x25520c7c371057e))) (q (q (w 0x23f448b891904f2 0x1d9c17c890d100e 0xf7c0c784050802 0x243a0c7cee70132) (w 0x6ee02b81978c86 0x41c6cb87170989 0x48413c902101ea 0x286c074817311fa)) (q (w 0x24c48881bb0612 0xdc446589131dd2 0x6e44b541bb921a 0x9e409085e70bbe) (w 0x73448688fd1bca 0x243427783710612 0x73648c81bb11da 0x191c825880b2091)))) (q (q (q (w 0x329447e8569157e 0x23b40e683a51092 0x1d9c1b8890d0376 0xa1c17384090802) (w 0x3b9c48c818f0502 0x63e04c83df122e 0x10240ddc2ed0425 0x220419580990eca)) (q (w 0x7ec2b44099831e 0x48403c817302f2 0xf1c4528343100e 0x8b418381f30fe6) (w 0xb6419983371102 0xf8203cc45f074e 0xc1c1e383411c3e 0xe9c112807b066a))) (q (q (w 0x45442481c90f9e 0x410c48b418f80f2 0x7241e383e105c2 0x24640c788811092) (w 0xf5403c811511d2 0x14c3f9407986e2 0x26ec5dd8173019a 0x2464474811503da)) (q (w 0x201c287808f142e 0xb4417082df122e 0x23b41b883d5074e 0x7cc19b405380f2) (w 0x73608a817c831f 0x26344038849011e 0x7140eb81d30392 0x1e603c8b8511da))))) (q (q (q (q (w 0x216408a88e91231 0xdc416c87871ffa 0x2204029807883f7 0x2122029c3d503f6) (w 0x7140e48173022a 0x1e1c7fe80531286 0x9b4168896680f3 0x3ff403c814900b2)) (q (w 0x16602982250f0e 0xf1c7438e7d122d 0x8ec488823500a6 0x4841a380591102) (w 0x14c4a14079878e 0x23c32888ec80a7 0x71402c888102e6 0x724424405980f2))) (q (q (w 0x1660298059022a 0x14c02c81d3100d 0x22cc0fc809880a7 0x264459405980a6) (w 0xe3c618407980a6 0x70c363872f0e56 0x13b448b8a171232 0x2e8c4aa85c511da)) (q (w 0x165403684f10bce 0x1e40e281ef1092 0x1ac4868059100e 0x23f437a80531166) (w 0x14e30488cb1226 0x1cb470e86650ca9 0x1b4438983710642 0x83472c84071232)))) (q (q (q (w 0x19044888b350d1e 0x220418486f70eca 0x1641e8821280b3 0x166135809906a2) (w 0x39645648721187d 0xf441768697140e 0x84c32889111276 0x1d9444086411456)) (q (w 0x166c39940799166 0x3b5c0e1c919071a 0xbec3b28b510cca 0x243a0e9c14f0dee) (w 0x82648881fb8c72 0x27a40f7884903a6 0x19d40e142799166 0x1d9413c86b70cca))) (q (q (w 0xbec0f7884913d2 0x70e459814f0dee 0x25441078fc31e3d 0xd443b280e30472) (w 0x74c0a786f705f6 0x7ec02c81ef1092 0x74c48881c30d2e 0x27a40f7884900f2)) (q (w 0x16648b88b300b2 0x1e626d81c11231 0x245c34786391221 0xc2403c8828829f) (w 0x24340cd88fc80f3 0x2464239884903ee 0x2b4403c84072086 0x245c3b288cb1226)))))) (q (q (q (q (q (w 0x1e618486f71052 0xd2c21a80e30519 0x1a5c0a7890f00f2 0x22cc17d80590d1e) (w 0xe9462e4079922e 0x25443ab8a250b76 0x1d944bf81c5133e 0xe5c60b833281c7)) (q (w 0x1ac48680e3043a 0x1d944bf81c50696 0x1792071c829122e 0x1af40a7c4e303a2) (w 0x53a0e0c7570b76 0x2b440e0414f8b76 0x1ac48680e30612 0x22cc3b282fb00f2))) (q (q (w 0x1e602c8829122e 0x13e2071c7650d79 0x1d5c0a7890d0a0e 0x354c15688d8829f) (w 0x4ac03788070a22 0x1d940a783bf07a2 0x6ec07188811052 0x1bc34b821280df)) (q (w 0x16448b88b300f2 0x17842e0883c80b3 0x220444188dd1076 0x166c0db406f8de2) (w 0x25444de4079871a 0x1b6c62140e38eca 0x6de6d5861a829f 0x32120ddc6f10e55)))) (q (q (q (w 0x25443a941c18eca 0x74e2e3843e8387 0x78c43c806f111d 0x1be44188771076) (w 0x17640c9888f0b36 0x8e63b18d048427 0x77c1ee888d077e 0x20ec43b88dd138e)) (q (w 0xa1e19185f684f3 0x21dc3d68e41111d 0x188c6af887f00d2 0x1c3c2e78d76855b) (w 0xac684a87050ebe 0x258407e8b870f49 0x2724603838710c6 0x21e44448dcf0ff2))) (q (q (w 0xb660e2887f10fa 0xb8641d88dd2111 0x17f42b1881b05b2 0x357c58885070bee) (w 0xac4447887710fe 0x21fa16cc6230b9e 0x2df2170c88f05c2 0xbb62e786231622)) (q (w 0x13fc2fa80710ff1 0x259443e84e316ce 0xe1c091896080e3 0x27243fc80fd050a) (w 0x1c42fe81c503ea 0x21f42e788791112 0x3612038c87f12ca 0x173c038881b0ac6))))) (q (q (q (q (w 0x158c2e587f880e3 0x3b8c03882e104f2 0xb64176888d0ede 0xac444788770c46) (w 0x22240b640718e1e 0x21dc0fac8790247 0x357a13cc2b1111e 0x1a431180710ec6)) (q (w 0x220c0c282ad1106 0x223a038c87f055a 0x9e2091c8790246 0x21fa142c81b00d2) (w 0x239477142ad943e 0x1a4434784770ec6 0xb6643f80011102 0x223c4418e4110fd))) (q (q (w 0x1a43d682d910ee 0x4162170c071110e 0xb8467542ed89de 0x252c024853e85c3) (w 0xab438e88e71ca6 0x147400088830426 0x1bd444090950a02 0x31ca024c87710fe)) (q (w 0x15841828323113e 0x112c38886051a52 0x1c4400a8c728427 0xb4505851885e3) (w 0x120427d84d32032 0x227a182c43118ee 0xc143ee88a91c16 0x2ff4388860505e2)))) (q (q (q (w 0x3b8a178c2130896 0x223c182c9710e62 0xbc42b2881b055a 0x84c44188770c0a) (w 0x221c17080690092 0xe7467142ad80e2 0x1a4024844b055a 0x126038888705c2)) (q (w 0x16ec2938f6b0abd 0x1c622587110c0a 0x12403886050609 0x146c3d38e52855b) (w 0x3dac1ac855f0dd6 0x164c0348443074e 0x159440d82ad111e 0xb24441807105e2))) (q (q (w 0x2ff4270844b0426 0x1c4430280490b76 0x33aa038c87f0dea 0x307439542138d1e) (w 0x33aa156c87f0dea 0x1c7415686650636 0x84c316902f058a 0x181402485bb10ee)) (q (w 0x223c2c980710e22 0x84a156c06910fe 0xb1481742e180e2 0x16ec03487ad04f6) (w 0xb84302862d0092 0x9ee38885d9055a 0x1a2c2b183610c01 0x1a4158828502d2)))))))) (q (q (q (q (q (q (q (w 0x92c14080490b76 0x18b4575827b1106 0x220c16c87110c0a 0x1224675427b84f6) (w 0x185c30c803b1fc6 0x1814315807104f6 0xb143ad403b8e22 0x18b401d86d10496)) (q (w 0x181402485bb15d6 0xee03882130e22 0xf72038c9fd1075 0x41430f427b9f1a) (w 0x12148028c2c850b 0x1b5430e802d0902 0xab621885270dce 0x55463382db0f05))) (q (q (w 0x28a45c883e11c32 0x4840a083c71036 0x106c01f844d0aae 0x21e44448529055a) (w 0x21dc02485bb10fe 0x223a01fc45f00d2 0x2bc76f86a900e2 0x4fc40d8359078e)) (q (w 0x21dc43f88791112 0x31c44140718242 0xeac1f1888f04f2 0x3fc116857b06e2) (w 0x1aa40a8883b01d2 0x1a443b80491452 0x117c01d887f1036 0x25cc03887dd0242)))) (q (q (q (w 0x16ec01f8d7500d2 0xcea057c70f0092 0x1c842c281a116e2 0x8b451b80a71dc6) (w 0x10c402485bb074e 0x4845d8811312d6 0x25cc03887dd0112 0x16ec1e3870f1aea)) (q (w 0x2bc03488770092 0xc1c19d40a7807e 0x45c1ee834306e2 0x7247ce83a7045a) (w 0x2bc1e380a71076 0x1a443b80710fba 0x25cc090870f1aea 0xfe02485bb007e))) (q (q (w 0x20ec04f859503b9 0x1eb46af407190fe 0xec43f89d9111e 0x220c40d806910ee) (w 0x27e01f85650ac2 0x235444687ad111d 0x18f43d140a789d6 0x3d045c3815500c6)) (q (w 0x123c3e58a1901fa 0x27c2ed80a70dea 0x12443c88890b7e 0x158444181e908be) (w 0x159440d806910ee 0xec443803f10fe 0x15842e2888280c7 0xfe0318049007e))))) (q (q (q (q (w 0xfc43e803b19b9 0xfe49f888c8077 0x220402480010f01 0x21da01dc87f0076) (w 0x12641d806916d6 0x76c29685631035 0x1d7c1df83dd038a 0x21fc0008881093a)) (q (w 0x16a42d18ee31076 0x18e01d8049111e 0x206c7bc81db174d 0x20ec034887710fe) (w 0x1bac0b08036813f 0x257426e852d0fba 0x267481f875f10be 0xe0404f85cd0ac6))) (q (q (w 0x1a443b806306e2 0x1c142d485a31dc6 0x44408049111e 0x12601d887f1076) (w 0x33aa031c22d0675 0x1694771852d0ec6 0x7c42b1803b0b56 0x27e02480a11102)) (q (w 0x206c01d85ad0245 0x25aa024c049013e 0x6c2023ca2f008e 0x365c37e40498092) (w 0xe0c52c86fb0612 0x1a438e8876813f 0x29e024888310fe 0x2be0248e3f1105)))) (q (q (q (w 0x220c2c3803f10f9 0x1f7201fc0490076 0x3a04575857d0302 0x187410985b1045a) (w 0x1c9c268803f211a 0xe9c40d80490076 0x42a01fc605014e 0x31e2da80350972)) (q (w 0xdc4063870d007d 0x1fe40f68115015e 0x161c43e80a71b4a 0xec39385b51106) (w 0x6c45be881b0092 0x220c43c888900ce 0xfe43f887d0092 0x1a443b85870d65))) (q (q (w 0x2234277803b014f 0x220c01f888f0e96 0x1322057c87d0092 0x1d7405e86750366) (w 0x179c27184ef111a 0x161c057883b03c6 0x21f402488830076 0x2204387888f0e36)) (q (w 0x21dc43f803f0a02 0xe0430f40af80d2 0x1a443b887f020a 0x223427780a6818f) (w 0x169c2d78ee31c66 0x161c05780c71076 0x21f402488830076 0xfc2808881111e)))))) (q (q (q (q (q (w 0x3f4207403f90fe 0x1262988533094e 0x29e29c84a71431 0x285c44685bf0af1) (w 0x2a2c2f384cb1a7e 0x222441d85b503c6 0xfc01d858710f2 0x1f72057c87f0bb2)) (q (w 0x41bc738899d00c6 0x1c3c2b28c2d1dc6 0x42542d385af0756 0x4541d3803f0076) (w 0x35ec0608a4080c7 0x33dc37a8be90b7e 0x1774031888f20da 0x21e444485bb0996))) (q (q (w 0x117c01d85870c12 0x21fc37a80af007e 0x18e01d85871ace 0x2a6c5c280bf1ee5) (w 0x29c07780fd1292 0x206c0f485e10996 0x161c43c888900c6 0x1bd401f845f0076)) (q (w 0xec2c386b310fe 0x2fe38e850080c7 0x31e031887f1102 0x242ab85af1859) (w 0x27c2b28ea3111e 0x161c30488891036 0x21fc057803f0076 0x29a057c0c700c6)))) (q (q (q (w 0x179c26580af01fe 0x161c44485bb03ae 0x18c43f86f50076 0x18e01d85871ace) (w 0x6c2057ca5f0675 0x284441406380c6 0x233c82840a180c6 0x31e393887f1076)) (q (w 0xec2d585a51dc5 0x3b8a077c0631106 0x4842d485a30aba 0x21dc0638da7111e) (w 0x161c41d8f7900d2 0x21fc37a881b0076 0x18c44180a11102 0x7d40d8410b807e))) (q (q (w 0xec08585ad111e 0x42e40d80631106 0x4fc3ee8431167d 0x3b8c091c4f70aba) (w 0xec2d485a309b2 0x220c08584690ac2 0xfc050888100c6 0x68403481688343)) (q (w 0x3bc616812282d3 0x11a40b485ab0b4a 0x28444085610216 0xec01f80631106) (w 0x360a01fccc70077 0x1754373862f0a06 0x2c246538d5917fe 0xfc031c44b0aca))))) (q (q (q (q (w 0x3bda050c03b1f92 0xe0c7048d610c1e 0x6cc1da40ef8b26 0x42e281867b13be) (w 0x18c7e441239dc6 0xec7e440638076 0x1d7438d812282d3 0x5a2091c70f1c66)) (q (w 0x7a461a85bb1612 0x5a643f806910ee 0x174c4f7818716a5 0x48c0c3c5a70a4e) (w 0x1c3c0b4888f0eba 0x28603480a11036 0x48e616869516c5 0x17dc2d585a51dc6))) (q (q (w 0x158428585cf0ec6 0x28601f80a11106 0x40fc24e8f770e81 0x8620b4c5ad0ebe) (w 0xdc471f41a1820e 0x76e01d8fd28393 0x21fc0c280a18142 0x252c2e080a8830b)) (q (w 0x2a6280881d1be2 0x164c0348f5310ed 0x220428081851106 0x1ba050c87f0142) (w 0x39429d83d50002 0x20ec43f85010b3e 0x34f2037c1b10142 0x3f220c2c5370d96)))) (q (q (q (w 0x220401d85cf1612 0x16a44c041f580de 0x35dc303831114ae 0xe8c439868f16a6) (w 0x173c3878991207e 0x23742cf886a8427 0x21dc8188213111e 0x28441d86ff00d2)) (q (w 0x2214451806f1102 0x1a60fa887f0076 0x1c20fac0631035 0x1bc4408cb300c6) (w 0x28441d81e310fe 0x6c4034888303b6 0x7d2034c76300c7 0x76c3ae888f018e))) (q (q (w 0x6c403488830b2a 0xec44286ff00c6 0x2204050883b10fe 0xa1a01dc03f00de) (w 0x15842e7875f15a6 0x18e2d18376807f 0xb2a034c5a913b9 0x40fc13f85a90d36)) (q (w 0x71c1c9406f807e 0x4ac4e88ba717c2 0x4c76d40718612 0x38cc34f8019002e) (w 0x17a4285870f0b9e 0x17a4037876d0ac2 0x2860a5876d0ac2 0x286a063c0e500d5))))))) (q (q (q (q (q (q (w 0x165c429837118fe 0x31fc1ca41b19342 0xbfc0968d5e83b7 0x4cc2d68a9103b6) (w 0x1ac063811f0c46 0xfb20edc14b0142 0x76c0d887050c72 0x284063806b023e)) (q (w 0x7f410f40a18296 0x31c3b688270ace 0x38cc34f8d64823f 0x173c2f4806f0a16) (w 0x47c3b683e50ac2 0x4461e406f8142 0x47e1a8803a8143 0x31c475863f01d5))) (q (q (w 0x20b20d8c06f07ca 0x237c41788350c6e 0x4643b68b311c66 0x1c444ba41db8362) (w 0xeb42e88adc83eb 0x1c40748c7f03ee 0x24140ed83d50e4e 0x13fc6ce85fc8433)) (q (w 0x2e9c40781c5038e 0x3fc2e680710ce6 0x1c9c2ec8219018e 0x8660ed876d07aa) (w 0x23d41ea872700e1 0x1bc10c88eb01fe 0x4c46dc407183b6 0x173c5ce8a0512a2)))) (q (q (q (w 0x394476876d0e36 0x76e03788eb00de 0x86638285a90211 0x87e0a283191465) (w 0x1c4410f82190595 0x36e454187050c0a 0x3b5c10cc07100de 0x39841de8eba843f)) (q (w 0x86417d8d4d043e 0xec31f807100de 0x3aa038c1db0ca2 0x76c31f8071018e) (w 0x26840e38a9080e3 0xe8c01d807502aa 0x3ae246882711d6 0x128c0e281ff0b01))) (q (q (w 0x1c40d8882701d6 0x6c4413812b00de 0x71e038859681d7 0x4c00c81431bd9) (w 0x137435e41db802e 0x2f4604873c8433 0x1cd44da8554843f 0xd2c1fd821f0db2)) (q (w 0xe8c24683370676 0x188213cc1f30a52 0x1b6405e821907f6 0x1af205ec48d0ab2) (w 0x36426e80bd05f6 0x13f4038852904f2 0x16a42e781db15e2 0x1bc0d885e9038e))))) (q (q (q (q (w 0xd2c10f40bd8eda 0x114c73883370676 0x2f408d849913b6 0x16b403883a3091a) (w 0x71c2d485cf03b6 0x1bc0d8876d0bd2 0x2d61fd80b4817b 0x3661a582230665)) (q (w 0x28426e80b50d79 0x76c27e8af1017a 0x1c40d8806f0b9e 0x71c2d4876d0bd2) (w 0x1cc5d680ca8143 0xec5b385ff038a 0x173403881b100de 0x17a405082cb0166))) (q (q (w 0x1ce3b681c70b52 0x3e40958e0d0fed 0x7144698ba714f6 0xb2c05980730946) (w 0x71c2d685a90142 0x1c43b687270bd2 0x1ce03781b101d6 0x266c04a8a4f04e9)) (q (w 0x1c7c5138037134e 0x261c38481470dca 0xd2c0fb81ff0bda 0xe8c246876d0946) (w 0x1cc03781b100e2 0x1db446f806f1fa6 0x359406a8f2a806f 0x16b42d485a3006e)))) (q (q (q (w 0x1c42cb80eb0362 0x268201bc0eb018e 0xea037cb311332 0xf2c4b640718ca2) (w 0x1cf45d2873e80e7 0x286004818c812b 0x207a059d01b0d59 0xea40418a230d86)) (q (w 0x2d6147883106e2 0xe8447083171841 0x298c30640bd92a2 0x4bc3b940c7886a) (w 0x10c79b40d5824a 0x1e5c06a8aa11caa 0x307a075c9c30f26 0xd444f540f9846a))) (q (q (w 0x329433188568237 0x6c62798afe828f 0x1b1c0dd41c7900a 0x112c5ba41bb87ae) (w 0x8662198f4a83b7 0xfb210fc30901d5 0x126c2d942798c92 0x1c6c69742878922)) (q (w 0xac63278058855b 0x99a0c2c1050309 0xe044a242678ed2 0xb864bb884905b3) (w 0xe8a157c267055d 0x30fc33d82ad05c2 0xabc2b38ad30882 0x2cc431c8656855b)))))) (q (q (q (q (q (w 0xab6133890f055a 0x201c2798e4f11f9 0x27a40f781f91092 0xabe4598059038a) (w 0xabc459830f0131 0x190c49142af87aa 0x1d4a170c7530d2e 0x662136c26d0592)) (q (w 0x3bea178c3a30bf6 0x1c3c17043058446 0xc0c15f83e907f2 0x5f448d83050666) (w 0x862170c117061e 0x1d5435086970ba6 0x9dc01d42198ea6 0xfa41fc821884ef))) (q (q (w 0x1b94199848d057e 0xb84284822d0dbe 0xb8608b830f02fa 0x156a182c64d1d7d) (w 0xb0c22c840902be 0xc143a986a10d3a 0xe5c15f88ef12a2 0x2241dd83030a42)) (q (w 0xc3c170802d0056 0x1934491402b822e 0xb860b8826b02bf 0x246c20f822d1e95) (w 0x45c135864710d6 0xe94425859f06e2 0x8b410c43058186 0x191c770891b0e26)))) (q (q (q (w 0xc141fc859f0e1e 0xafc1b8811705c2 0xe94425839712a2 0x8b477d42198186) (w 0x45c10c8a3101b2 0xbc41168a308433 0xc3c3878219091a 0x23fc015898d022e)) (q (w 0x17ac3aa402b855e 0xc0c29085cf0ece 0x7f42b1817d005a 0xabc18781170056) (w 0xec06b87de8057 0x18fc328864710c2 0x9ac3f840d78fe2 0x158c18781fd1032))) (q (q (w 0xec2b7891a8433 0xcda170c6510c8e 0x2632182c3a3091a 0x21ec087881905c2) (w 0xabc0158219061e 0x280c2fc83b68633 0x6342bf832b8e1e 0xe5c1b683e907f2)) (q (w 0x355c32388ee86a3 0x28c4256830f0462 0x87477d42319236 0x28c419b83a70462) (w 0xf5418c89ed06a2 0x21ec08781f30302 0xc3c01582af0432 0x165c25f8bda8057))))) (q (q (q (q (w 0x12d423e4219891a 0x1f44ea42318976 0x542ab85d5117a 0x504387855b0012) (w 0x1a7434b8a828633 0xafc1fc83e90ea6 0xd4455c833686a3 0x864061859f0632)) (q (w 0x1b54375851b117a 0x155c5c5855b0baa 0x1c3c75786f5061e 0x23fc00a81410012) (w 0xd4631f891c8633 0x23ba10cc3a30431 0x113422a835986a2 0xc66157802b0632))) (q (q (w 0x191c01d8a551235 0x1ba419b43778ca2 0x34b415f43878da6 0x19441bb89230076) (w 0x26340b883510c9a 0xabc18783190aca 0xe2e6e182be8633 0xc3c15d837711dd)) (q (w 0xafc124838a86ef 0x23bc1a8845506ee 0xea124c30f0576 0xc641244351844a) (w 0x142124c02b055e 0x7f42b1817b0b9e 0xc3c01581410492 0xe94518402b855e)))) (q (q (q (w 0x19dc7234051822a 0xe9c3028cef0c3a 0x194425b88cd1606 0x31ca124c3d50c9e) (w 0x1c44193844b083a 0x43c0f983388633 0x3f2443083a706ef 0x924044807d0632)) (q (w 0x22601d8641061e 0x231419b836d0141 0x4fc08781f30302 0xc647e48861074e) (w 0x1904187856500fa 0x1f6044802d0076 0x1c4458980ad012d 0x1f44668b030c0a))) (q (q (w 0x194425b8089005a 0xec15783d50c9e 0x1f61cb8228805b 0x45c2b2803d1f91) (w 0x292c23e403d855e 0x106420b8ca50396 0x15941d9803d0036 0x50409f802b005a)) (q (w 0x303c2a7401b855e 0x45c225871118e6 0x4fc0a0801b214a 0xabc0168565061e) (w 0x26fc54985568037 0x45c0878ca5007b 0x6c4e781791b8a 0xabc18785650766))))))))) (q (q (q (q (q (q (q (q (w 0x3aa200dc02d0056 0x107c4668b03074e 0x3a453886650a72 0x2260158115194a) (w 0x9ac47588111211 0x329455f880503f2 0x22447589d3022a 0x22600d803b0056)) (q (w 0x7140fc8c630bcd 0x13bc8228982812f 0x1fac00e807d06d2 0x5cc090813f0282) (w 0x25e482830f012e 0x8b40a080df0fd5 0x7bc028884302e6 0x25c2c381470ed6))) (q (q (w 0x1c9c01d830f11d6 0x334167875a812f 0x144c271830307ee 0x200c822822d148e) (w 0x190c4aa898311e2 0x1f413589510006 0x152c03887e1003a 0x4842a8813f0282)) (q (w 0x3aac187817302fa 0x1c9c04b85930076 0x2a044bc40718de2 0xccc15386be8143) (w 0x280c3b2839705ee 0x179c2dd84e30142 0x1c40e281f90bc2 0x22404b8593061e)))) (q (q (q (w 0xac157802d0036 0x1f40b586008037 0x28144a882f11bea 0xb2c611876f173a) (w 0x1c6c10c8ebd050e 0x1c3c2fd87610b2e 0x6c06183a3091a 0xac2ec82af061e)) (q (w 0xb2c61180a48037 0x86475e8159050e 0x180c77389c10b2e 0xb6387830f0746) (w 0xdbc0b980df10e9 0x269c13483130e46 0x36410e89510802 0x4541d281ef00a2))) (q (q (w 0x367c3ad4071861e 0xc0c2a582bf07ee 0x21c6fd80d912a2 0x5043f8807d0446) (w 0x25fc387830f027e 0x1a7435084588113 0x25e387875b0abe 0x632066c5bb2109)) (q (w 0xfac06680970b06 0x604294836d057e 0x100204bc45b0fe2 0xccc10e826912a2) (w 0x1ec043808d012e 0x3294187808902e6 0x25fc01680c300e2 0x189c30340898bb2))))) (q (q (q (q (w 0x1c8c189870f0622 0x38bc6cc805e812f 0x1d6c04b86e70a8e 0x62a02fc7230e1e) (w 0x97c02f40978ba6 0x1a8a02fc313066a 0x1b542af845308aa 0xdbc04b875b00be)) (q (w 0xb9c21a83130e46 0x17e3878401134e 0x3cf204bc3fd12a1 0x17c15f833107ee) (w 0x50403d85a1012e 0x22408b810f0fe2 0x17e038830f12fe 0x2260e280a10bcd))) (q (q (w 0x28c401ec1590079 0x25441f4821d00fa 0x2242b2851f038a 0x1c4652805f03f2) (w 0xc3c2ec802d0186 0x71408b803c812f 0xf62b2830f0a3e 0xafc1fc83f504d9)) (q (w 0x1fc411180d90606 0x25c01e8d570282 0x7e4044851f0126 0x30c0388ca500be) (w 0x1c3c2ec830f005a 0x88c4df8c70805b 0x1594049811b11ee 0x33201ec30f0a3e)))) (q (q (q (w 0x2b454a8a03194a 0x267c061821d00bf 0xabc016811b005a 0x2002038c02b0036) (w 0x2263f087eb033e 0x11641e787231cbd 0x41bc0048c2b031a 0x6041358a9502e2)) (q (w 0x234044813f0a52 0x1d94387807100f6 0xb401e899f0186 0xf6157801b0056) (w 0x30c01e807d00bd 0x6c157802d133e 0x1654422401b8056 0xc4c4eb402b91d6))) (q (q (w 0x144462840b080a 0x63a016c30f03de 0x26fc2ad403d821e 0x17e012825c80a3) (w 0xcda038c8e70a01 0x347203ec6d10dca 0x2267f08c8d028e 0x36405e8cd70fbd)) (q (w 0x1ce46dc8cc7043a 0x190c3238002811b 0x265c0f7826b011a 0xcdc1d38a31070e) (w 0x874071408d861e 0x192425b803b012f 0x2f618783d50c8e 0x51c05e8d1d1099)))))) (q (q (q (q (q (w 0x25c77d40bd8036 0x25e18780bd1246 0x23404b86a50111 0xc1451888390036) (w 0x2361878337074e 0x25441468b1b0805 0x2f41158096817b 0x17ec135876503de)) (q (w 0xc3c03e89970d4a 0x2341898a311072 0x248c7dd8854819b 0x1c9c115808881b3) (w 0x1c9c380808881c7 0x5ae00d8839019a 0x1c9c47f81472109 0x5ce327803a82e3))) (q (q (w 0x6c0b5c0d902d6 0x19ba0c0c0cd1072 0x10040d2894d05d6 0x33343a4825317c6) (w 0x2544152858e8317 0x14ec0f7818b0eb6 0xc3c03e89970036 0x7cc1898a311072)) (q (w 0x3ee4665418b811a 0x62c0c0418d8332 0x1b5c066818d0186 0x6061878997011a) (w 0x5aa0c5c5c311fd 0x1d8420080c303de 0x265c14680bd0586 0x6c41c830f00fa)))) (q (q (q (w 0x604066808d0626 0x30c0f780e280fb 0x8ac14e82f10802 0xc3c4cb801b00fa) (w 0x1f60668a311072 0x3eb417880e30185 0xf444eb87470456 0x3340c0807d12a2)) (q (w 0x6c41c808d0626 0x1f6518830f132e 0x1d6426089ad0155 0xa0c3b581a50066) (w 0xc3c0168ccd0e0e 0x2422016c1ef1462 0x40fe826b02e6 0xce0fe897d0036))) (q (q (w 0x36e2046c0d70fc1 0x3cf404640ab9f0a 0x8942b7837d1042 0x14ec18780ab074e) (w 0x1f41cb848d0036 0x1f44bf83f5057e 0x6c29d80330ad2 0x1af41548514811b)) (q (w 0x2b462f86971592 0x2344a882bf19d6 0xcc03e836d072e 0x15c7748738811b) (w 0x12dc0b9836d072e 0x1cca055c45f07aa 0x1c8472c8fcd194a 0x1adc2eb80570cca))))) (q (q (q (q (w 0xafc34b8d1714a6 0x123406183a506e2 0x2544668801b0a76 0x2340558c5f072e) (w 0x1234061836d0df6 0x5c2046c03300fa 0x25440568d170b76 0x30c1cb83a5057e)) (q (w 0x234019807d091a 0x23fc0c585708157 0x123406183a50036 0xcc1878409038a) (w 0x1f4046839712a2 0x242465285e2815b 0x16ec47f8847100a 0x2b417582c30eae))) (q (q (w 0x23415f89510156 0x30c1b68397074a 0x236019807d091a 0x8942b78f3d0291) (w 0x14ec18787b70112 0xcc24683a50036 0x1d9415f83f907ee 0x362044c07d011a)) (q (w 0xe94044803b0c9e 0x6c019848d0186 0xce03e808d0eca 0x1d9c135897f1abd) (w 0xea03ec1fd0c46 0x3eec06140898c82 0x2aea046c8ff05fe 0x23fc096818b028e)))) (q (q (q (w 0x45400d853b13a6 0x2ae044803300fa 0xcc405580e5012d 0x6c1ea84b70236) (w 0x117c03e8033022a 0x18f404480570126 0x22631f88ea80fb 0x2df403d82250235)) (q (w 0x45c3f08a831cc2 0x1f43118033021e 0x91c493407d8c7e 0xbec08d8031044a) (w 0xc603d807d0066 0xc454180551b71 0x191c32880d70076 0xcc087811708be))) (q (q (w 0x31c5a7884c8063 0x1474019811501d2 0xec03d83fd0a02 0x249a02ac01b0c9e) (w 0xec02a8a8300ae 0x1fc4001864f0c86 0x1f4019810f022e 0x329468e40558062)) (q (w 0xcc08a891d109e 0x6c000850100fa 0x2ae1238eee812f 0x2ac40e893b1df5) (w 0x401980e9089e 0x15602a80970036 0x3d3a03dc07b0075 0x3a40a58055169e))))))) (q (q (q (q (q (q (w 0xc4280851d0066 0x207443d40558036 0x45c074800100aa 0x15600d8033021e) (w 0x240c38a8057045d 0x159c0b9807d0066 0x27dc17c81c680af 0xc3c652864f0076)) (q (w 0x240c38a89d3022a 0xcc02a88ff00fa 0x8642618df4812f 0x15d424687610e36) (w 0xc3c02b80970186 0x201202bc6a500aa 0x15c0fc89e704c2 0x1a9402a801b07aa))) (q (q (w 0x25e32688ea80af 0x23aa02bc05500ae 0x232018c0550062 0x15c484803107fe) (w 0x1544e987151206 0x6e03e80330036 0x388c06784d50171 0x2040fc828105ea)) (q (w 0xce139803a8063 0x1562b283272149 0x115c59a84cf0d79 0x15e3b2893b0d1e) (w 0x175439886e10bdd 0x53425a8e2500fb 0x1d941d88b3516a2 0x2c1c31a408d8d1e)))) (q (q (q (w 0x258c1e886e10abe 0x17542288bf90bde 0x2ae3b2870d0d1e 0x234055886d1c49) (w 0x23634787650762 0x10ec2f78799068d 0x20ac6b78ba90b76 0x1c34347896d0036)) (q (w 0x234486813b077e 0x1e6c1548e24811b 0x1d4c3908b351592 0x1d94347870d011a) (w 0x2ae25986b4811b 0x18b421d82351cb9 0x26c2056c1330c56 0xefc5d483470876))) (q (q (w 0x1a3c09980ad029e 0x112c5f240ad8e1a 0x2b2205cc70d17fe 0x389205ec7531e5e) (w 0x158c1a640c793aa 0xc5415a88d0819b 0x5441f1804107ba 0x3dc1c086f702ae)) (q (w 0x11c01280d0819f 0x373c08840d192d6 0x73c41540d7835e 0x1f5c41540d983ae) (w 0x75c84e40e39eae 0x201c0008804821f 0x1fd40f488088223 0x7940f5882a8237))))) (q (q (q (q (w 0x1a63b48068825b 0x14485890502d9 0x53638d8bae8293 0xdfc5908bcd136d) (w 0x434366414f83ae 0x24c2b290a482d7 0x10646d887be82e3 0x124c24f8499083a)) (q (w 0x6063b1848682e7 0x164c6b08371015d 0x29b40b88172815f 0x1fbc24c8493093e) (w 0x2dd43fd887a82e3 0x208c07f84190836 0x127c53689a902e2 0x1fac3f784990926))) (q (q (w 0x191c38c87de82e7 0x63620b841d0fe2 0xc8a0b9c7ef02e6 0x6c065418f8a16) (w 0x66600d88d28197 0x29220cfc5cf09f1 0x4b408d41c78ec2 0x4b658585008237)) (q (w 0x1dba0f2c65b0511 0x1e3c28041eb8e1e 0x75638781d4844b 0xe62114c3a71499) (w 0x15841af422b8baa 0x8be37d8e7e845b 0x1892124c3a30e51 0xf4435342538ac6)))) (q (q (q (w 0x7061e881c084c3 0x1a1a134cc350a01 0x1c6c502426b8e0a 0x6a62b281a884db) (w 0xe42139c70f0851 0xe9c1be42818aca 0xc600780308507 0x6820cec19d0a01)) (q (w 0x1b3c1b241a18e06 0xa261c18422850f 0x18a214ec9510655 0x1d7414f42a58e1a) (w 0x84e3af8212853f 0x302093c001024d 0x3f419640c1852a 0x81e0028206852b))) (q (q (w 0xea154c2ef0075 0x87401d42af85e6 0xad6173803a843b 0xea161c2f90075) (w 0xd2c01d42cf85f6 0xbae17e803a85cf 0xea12fc25f0075 0x98c01d42e985d2)) (q (w 0x996132803a84c7 0xea048c0910075 0x21c01d40938126 0x1fe03f803a810f) (w 0xea111c2230075 0x91401d42438486 0x91e123803a848b 0xea110c2210075)))))) (q (q (q (q (q (w 0x22c01d4227844e 0xbbe1a7803a8117 0xea137c26f0075 0x9c401d427584ea) (w 0x92e127824a8077 0xd4a138c24f06ad 0x6343f0424f849e 0x1fb20b8c7ef02e2)) (q (w 0x1abc18381c11922 0x1c6c3ae83110dda 0xe8c3f8841d0e1e 0x127c536841b02e6) (w 0x208c3f784930932 0xa4c70c417182e2 0x38520b9c3e107ba 0x6d41e581bf079a))) (q (q (w 0xf9c5508211031b 0x2e320dfc23b0612 0x63c23d41c18b16 0xd4430e423b8ac2) (w 0x24ec4304293874e 0x218217ac63f05e7 0x194432087e117fe 0x38040b3855485f3)) (q (w 0x59e29d870f033e 0xbd63f8841905e9 0x124c20d841902cd 0x1fac0cd8e2482cf) (w 0x1f6417a87e10476 0x5c420b8163081a 0x126424f84930832 0x107417c42fb9046)))) (q (q (q (w 0x24c24042f98fe2 0xbd43f082fd8aca 0x106420b82fb05f2 0x208c20d895a85eb) (w 0x105c20c87e105fa 0x1fac61a85bb0e1e 0x179c271847f00c2 0x127c11d8e2502e2)) (q (w 0x10643f084930932 0x24460042fb882e 0x79c7f982fa85ff 0xbf441182ff1002) (w 0x105c3f0823b1c4a 0x124c20c81710fe2 0x1fb211dc499093e 0x1f0c2f3837114de))) (q (q (w 0x164c0b1877b20be 0x138c43d820f02e2 0x11fc499827704ea 0x1f7c3f082930126) (w 0x107420b86390c7e 0x1fac31187f10832 0xbee3868caa82c7 0x58a17fc6390fbd)) (q (w 0x1c743f6811f059e 0x1fac0b882ff0c82 0x19041a843038fe2 0xbec430830305fe) (w 0xbfe3f8841d0832 0x18e432082930fbd 0x106417d8861082e 0x70a181c7f1083a))))) (q (q (q (q (w 0x1b4433c86b10d56 0x186c7cb847f0fda 0x1f7c049871d0c3a 0x105c0b886390c82) (w 0x107420c82fb10c2 0x1fac18182ff0fe2 0xbfe08f8b6e8387 0x1f82125c2c50495)) (q (w 0x191c3f042c58386 0x1f7c43d83038386 0xc1620b841d0526 0x15dc187c6470475) (w 0x126424f8493060a 0x105c20e82930fbe 0xbca188c649060b 0xc1418887df0c82))) (q (q (w 0xb12182c7f10832 0xbd43f942c58ca2 0x1f7c162887b0002 0x173c57c42c58fd6) (w 0x10410343118ac6 0x81e32482c48083 0x47c167816305e5 0xc0c3ef871d0fda)) (q (w 0x106418287eb02e2 0x15da0b1c7f1040e 0x12640b1887b0622 0x1f7a0b1c493093e) (w 0x10643154171861e 0x81e20e87f10d1e 0x5c617a82f902e1 0x21ea103c70d040d)))) (q (q (q (w 0x58c4118001044a 0x58e3f581710fe6 0x179c26583b90b31 0x2182112c5e102e3) (w 0x1fc4149864108d6 0xb160b1841d082e 0x1f7c31c820710c1 0x1bd474242c5858a)) (q (w 0xbd611a8c8285e7 0x33a08dc11b02ad 0x33e07b83811e66 0x1bbc34786e10c55) (w 0xbe6173840281ef 0x1e1427484ed00ed 0x10c7a0800d091e 0xba4146400d81fa))) (q (q (w 0x164c7044043855e 0x5d4127809280ef 0x10c47a5424f82ee 0x24c2414303844e) (w 0x8ac65380c6860b 0x18f4049891d0896 0x60c84540c78c9e 0x30b48208e248307)) (q (w 0x24ec48d430f8012 0xc4632786491246 0xc5622782470c65 0x121416384bd0191) (w 0x141424882eb04ea 0x142163c2050193 0xcd408b81590dd6 0x43a028c03d0666)))))))) (q (q (q (q (q (q (w 0x10b4853415985d6 0xc8e09a897a8633 0xc9e08b82230665 0x5dc0bd807b1e2d) (w 0x9dc7cc803282ef 0xcb615782768657 0x45447f812d1095 0x2cec425412d81d2)) (q (w 0x16c18b84948663 0xc604e803080b7 0x276014802713a1 0x18c421d8d4111fd) (w 0x4ec7f0870d0c0a 0xc5e00d8e67011a 0xcde2a184cd0a81 0xcc21a3c3171f95))) (q (q (w 0xb3c47f8b6f0a3a 0x249431e89231d7e 0x247400d853b0ce2 0xc5e1a3811f062e) (w 0xb1482f812d05c1 0x24c043820f11de 0x249413a826f00f6 0xc5c45a853b0ce2)) (q (w 0x247473e891a85c3 0x24c477863f0c8e 0xbbc82f820f0076 0x14ec338892505c2) (w 0x22d47f58317116a 0x43c5c242e1862e 0xbac1688317116a 0x3fac73e410f85c2)))) (q (q (q (w 0x1924320891b123a 0xb8618b88b5021e 0xcc618b88ad1169 0xd441778e630671) (w 0xe9c18b88b5025a 0x248c327891b0662 0xb84491864305c2 0xb8611a8aa0825b)) (q (w 0x9b40a685d31c49 0xc5e1cd81f50e0a 0x1b2c2c38f4d0a65 0x25ac5e187090f3e) (w 0x4844c683bf1056 0x174c6718ca7173a 0xcc6338871b206a 0x1c3c55082350c61))) (q (q (w 0x20aa1a3c6710896 0xd1c090812b1b92 0x53436a86d30432 0x117c22583311c4a) (w 0x7d418b891b0de6 0x37218bc39b0ce2 0x12cc0d940dd8e1e 0x19ec0a6873b0992)) (q (w 0x61a0d9c3a30e36 0x410c30341878e1e 0x2ed434b83b08663 0x38cc38781b30992) (w 0xa14458434781ba 0x3c9441f83710b0e 0xd1c06e8e330f5a 0xa7c3a04285a086))))) (q (q (q (q (w 0x1a3c1d88bb50cf6 0x338a14fce330e1e 0x3a5a1a3c00908e2 0x22c440f834b83a2) (w 0x28840558740869b 0x16bc14f40ab8cf6 0x1a3c1068fc10156 0x2542055c70f0366)) (q (w 0x19e421c429f843a 0x174c6718a03009a 0x5400789bf002e 0x1a3c18a40158d56) (w 0xa3410e8276809b 0x2d9a027c243009e 0x2b2475c8cd10ada 0xb3c347879b0762))) (q (q (w 0xa7c199431586b6 0x3d421a7c2e705f2 0x117c6dc4353848a 0x3f041b1809486af) (w 0x351c162409587a6 0xd7e294898f199e 0x4c00b801902cd 0x35420b3c5a90b46)) (q (w 0x10c30b8fd51a9a 0xca40bf83670dc2 0x22c20bfc7050cea 0x12d44204329806e) (w 0x17a42fb801316a6 0x12742b183e50c02 0x173c38781f502ce 0x3341af809486cb)))) (q (q (q (w 0x25745b382cd0e36 0x1a4c81f816709be 0xfc26c85610b9e 0xf43f64095893a) (w 0x1e2201ec9b3064e 0x158c1398181082a 0x19e415786be859b 0xd7e27e89e4855f)) (q (w 0x34aa1b3c3510c35 0xda638785cf0be2 0xdb63ed84690589 0x16dc05281610655) (w 0x26fc15b8c05085e 0x173c1828093089a 0x217c28585610e1e 0x1a54814416183e2))) (q (q (w 0x16ac2d28eb9185a 0x380a1b7c5cf1622 0xd7c42b8eb903e2 0x242c46d81050ac6) (w 0x28fc15e410586b6 0xdf6347906b057b 0xe2e0f582530595 0x8a21c6c64b1259)) (q (w 0x7fc3a2422985ce 0xa34110868483ff 0x1b4439182cb0d3a 0x18143aa85f90eae) (w 0xafc15484028723 0x1d5c391869d051a 0xa721c9c2e70eaa 0x180416585170062)))))) (q (w 0x3342b1903d04a6 0x3341c540318b9e 0x6400b816284a7 0x8e43aa87210026) (w 0x213a14ec70f0b9e 0xe5649b882f18aa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15100207189),(1,131954348261448),(2,67),(3,32946918257610494450909188),(4,120411020517526),(5,1013427577392660504),(6,9683530055975137350383154567711822560226164490249),(9,119860593524869),(10,4888652521455618823914849964662919),(11,119860593524871),(12,119860593524883),(13,12953264180),(21,900805693891387464),(22,77378373745311770945421364),(24,633897844186700768679728521369),(25,828753601908244520),(26,13423386765),(27,16980385985),(28,9003042556543166087317),(29,792724804889280552),(30,604172774547271972480512065576),(31,9335133488917425873097),(32,32038858707711989729271812),(33,132503634845736),(34,4612163453320042184729),(35,4161183751),(36,157908632550728365718684602818587687190553),(38,1085494517279285288),(39,56221839806624734437081128),(40,334878394885607737343196945078344387600436),(41,8449572657244570042420),(42,69823399088004176815374468),(43,8892371100950370779329),(44,117655261069376),(45,12053310518656389534427889588777391797181278532995044548345988),(47,1771072099552969424901),(49,9335065932723051700289),(50,14647097636780345917465),(51,3911146639524423548953),(52,1139543211977056444),(53,123709421002838),(54,8265105201110352314453),(55,9335151506614805561428),(56,522470888928092228),(57,5838954549),(59,4612172460519162650677),(60,563003283292266516),(61,84121834545192),(62,1085494518219399361),(63,110510113611816),(65,46733271146501),(66,7969916788280344584325),(67,84121834528808),(68,13422616660),(69,110510113595432),(70,1085494518823264352),(72,110510650499112),(73,110511187370024),(74,77380587588825184271409305),(75,13422698580),(76,7896075759441579024470),(78,4630945797),(79,2535563673971511876705613370531880),(80,1080973871396167761),(81,10804731924),(82,9076798003793396162710),(83,2353021985120352432259614323712020),(84,144295842289559092201246081758410215489540),(85,633901773564576419296837107776),(86,1085494518688178201),(87,604168542421333484611220045876),(88,62128917061649),(89,122407650382624576653246496),(90,257282217132353003791856260688977592647704),(91,126457260245020),(92,8892371097102214422729),(93,1013430877135978650),(94,633900867054724197702707978272),(95,8449045682757290172469),(96,18112881625602677411431079099828224049),(97,138548733771828),(98,833201118925619224),(99,67707815860243507381674080),(100,596752388493882877387631296552),(101,139101173350424),(102,1013428127551463577),(103,32038969482768517775466521),(104,25389729846883475748225045),(105,436901396831928373),(106,1751936540608749572),(107,37389040621133212299008146839539073076),(108,123155503390753),(109,131949717749847),(110,1139543211305869501),(113,1008892088639037473),(114,16979255381),(115,1135037413527888044),(117,2069053393272436335044469805228036),(119,4612140935321771057205),(120,4612122915423555747869),(123,9445840983754278682822),(124,11207589913),(128,563009333223759901),(130,5192920853160710126722594927714325),(132,1139544861647274177),(133,633901773896685380911670829213),(135,8892339533963617558568),(136,123709420601360),(138,86321931657268),(139,84122639835188),(140,139102583455768),(141,67705454357171723634376712),(142,77380550627777544346738844),(143,106115288473640),(145,633898145938499794024397373641),(147,72544035363746634697023509),(150,123155570753623),(152,132506252279981),(156,3355779079),(158,51682885386247),(162,1139534415481462938),(163,138548934877277),(164,138544102776857),(166,1153060609204003004),(167,153825244086824919354070533238271919956014),(169,1139537164662710374),(172,8892339547155676332065),(174,53332488618037),(175,131956428505161),(176,41875570497459758352099608042295992360),(177,80273342496821),(178,3911146639523953483801),(179,1139534415615680718),(180,1139540463198068893),(181,56826413324833400894414988),(182,563008231967301657),(183,9445872500154973249752),(184,2535588431865529432613399273373728),(185,32038969482773465577758742),(187,4543794596931436826768734006542376),(191,633901773564567417596147204136),(192,8892344074404938571984),(193,7748474770410060284051),(194,35062243352577164708323357),(195,9445872496855968383133),(196,9445818459157326856356),(197,123151678365780),(198,309517049934562005758473764887),(199,123709689569481),(200,121508518387858),(203,125358687789142),(204,106111194005528),(205,37783064411064565169143833),(206,504453191883726920),(207,123710025072726),(208,55531041890309),(209,12818505781),(211,5111711971772292256281481385705525),(212,72543482182154136499462196),(214,9335137992517187469517),(216,508960090381066257),(217,9445872511701120294964),(219,8449491581454282096700),(221,563009333223923780),(222,1085494518890438849),(223,309517050156031024882537373737),(224,68725987041312),(225,7416280248647569932385),(227,139104060186676),(228,12684369985),(230,65288783381671362859958324),(233,3911173667720197144601),(234,1035948325315731656),(237,1040455223410835657),(238,436901396831920160),(242,105561505751093),(245,1153053461439013079),(249,12013690932),(250,1153060608331669711),(253,125358687707222),(255,9445746381770670088244),(256,139103523487817),(259,127003392000132),(260,126459139768406),(261,5111761502976050173704969630416949),(262,139104396042430),(264,562979093835259945),(265,76473450448213247832621108),(266,309517050082104426002456453142),(267,454899300049461268),(268,139101979811892),(269,10773348923201055662084),(270,95118829191208),(271,252569994295951701054561918980),(272,125905692565544),(273,90718635196456),(274,309520072249196610724464918560),(275,125905155432488),(276,8449478078355202277416),(277,1040450275608486089),(278,1153045214095024288),(279,68725584339012),(280,8744729581171271843976),(281,119687567288493311418531906),(284,132506252337342),(285,7932757550916841308200),(287,9003051565391755378821),(288,3763527633344072458260),(289,96218475716648),(290,127005338427432),(291,127004801294376),(292,9334881261495541506100),(293,105014568730665),(295,534850852577990298240004816949),(296,4279937393165282484265),(297,77380107928443271549296793),(299,127008761307337),(303,97317987590184),(304,1085473625686343855),(305,101716705206312),(306,97317987360808),(307,9335137994716412035158),(308,436900846740611104),(309,9335137995816192155848),(310,1139536614706045121),(311,828759099600830504),(312,101715026550825),(313,8486515704233505390745),(314,828759099600601128),(315,828759099466383400),(316,139103523487785),(317,35738289020960),(318,152464114477142015958780081212701322723377),(319,76473413563732299668332696),(320,72544072541028086879649945),(321,8449491592452016078900),(322,9445872508951536001088),(323,77380292395882359444660424),(324,563009331411722260),(325,68723033743380),(326,12483674284),(329,1031448572635545640),(330,4280027460207678398469),(334,77380144799407922535186485),(335,869299742516346920),(337,9003096602489420095689),(338,619039843300095640392799936662),(340,106114751766568),(342,76473450434696397474938945),(343,9445818459157528158248),(344,117653516058665),(346,106114751782952),(347,8892344072204908527752),(349,7933005276386017091719),(350,77380513806359636959953073),(351,106115557081140),(352,138554573111420),(353,106114751537192),(354,9798992004),(355,328069424477174746983609059757500413313064),(357,131956026753228),(358,5111763976740693153711684490305660),(359,132504104607784),(363,252559717614711136174987091972),(364,4362510365),(368,11207614486),(369,3910988990995329368068),(370,119687788433222472697184272),(371,106115287646248),(372,132503030849576),(373,132503030603816),(374,4612194978517903646793),(375,101715093651496),(376,76473634915636390661357620),(377,50583239294995),(378,11207950423),(380,77378373754336014173110312),(381,132506655146182),(382,7933005284085014405160),(383,9445602257234933522472),(384,68723839246356),(385,623994323798522626956705439784),(386,7969930299079226761256),(389,2353007121981125211345342355881990),(390,105562780213273),(391,67707815860245159870644320),(392,1040454672513237033),(393,12550823988),(394,5192920853160931496644936681357352),(395,633901773195610004927866994773),(396,8892362086603686486152),(397,72846562344937014544752692),(399,32988905898004),(401,2150098845719558045365482536615940),(402,5922750836580945777829956307550212),(403,6936804518167793008680),(404,139103321096256),(405,8486331026406911295528),(406,8892159400978202820648),(407,562985691106353184),(408,1139543212312780988),(409,846777896022474804),(410,9002857885867223318580),(411,47834259382294),(412,9002839868169239298100),(413,9002857882567748780084),(414,131955757334601),(415,9002853371271070253108),(419,986406529921523862),(420,1139543212379652149),(421,53332018634777),(422,864774697848930357),(423,77378373745322215969554472),(424,125905154768936),(425,9076883578784056729640),(426,105565532651573),(427,16107995209),(428,126458871218272),(429,16913186940),(431,633901471333094497890808225945),(432,1013422626637553797),(434,77380587588828483477495961),(435,1062975419294580776),(436,69521536635570077950394568),(438,72846230253995293899169938),(439,633901471333094494041510486140),(442,2292174755704676234238833056808989),(443,9002839860471919697972),(446,9445863501752415559888),(450,292763115857379348),(451,1022420481855356980),(453,633897844149807280532712071321),(454,1080989262411276329),(456,5192905997578228639711925278064680),(457,633899657575416667729308319784),(458,9298194926836017578037),(459,106115557072948),(461,139103724642493),(463,139100906020916),(465,16980549684),(466,106115556941876),(467,16443547700),(469,139100905775156),(471,103915527053364),(472,140753462059223),(491,563000536661114948),(502,139103523487844),(504,1067421837338255380),(505,10133946421),(519,262473514794756239832910438404),(520,9335137986467725099094),(521,262468981064588178354757353476),(525,116008275722372),(533,11953940561512800755716),(537,1031444175261311109),(539,112163609419908),(544,9335065932723589333078),(546,9445818445962919026861),(548,83573018370182),(555,8892371100950370828488),(558,123709420994624),(561,32039744336098753486462996),(562,3579082729299831693337),(564,8449622213886123122823),(567,40878548086096266194750714608914563209),(570,7969822190145161552008),(571,132506655138011),(581,8302025743298712903840),(582,139101174472756),(583,15053020595190753755202),(587,1842023930479697924),(590,139103322169534),(592,68010010372119423100321844),(596,53332622811168),(597,277331515718223329419927584784),(598,8265109703064537825376),(600,563000534513197081),(603,131948912115776),(610,2150190453584585937943940529537028),(612,139100905914420),(619,53332421566486),(620,9335065932723656401095),(624,1040457422434017446),(634,138546787024920),(640,8322211925),(646,131954818678848),(657,123709420699676),(658,1022420481855488052),(661,74357940935334443680751763),(663,105007722922001),(668,50583239688212),(670,1085494519158644788),(676,9224444012877531635902),(678,309518863138878033458532548628),(683,999917878962077846),(697,4888600521627108275957651907608640),(699,1013429777288773836),(704,7379346194011798052886),(710,436899197472735261),(715,139102986444852),(732,869298640253255708),(734,69823509836049005923197063),(740,126458938441830),(759,1126032413497737409),(761,9445872513899069415476),(765,9335160519309470924852),(768,72544072572557683256926340),(771,15436906723),(776,122105677222655503794348064),(777,125358687567945),(778,125358688501846),(781,129757741613220),(783,414377898989232148),(797,9003096601389707141321),(811,139103657705574),(812,58829577011253),(814,562985691710398481),(815,8302030241949530955840),(820,1085473625417711668),(821,7933005263191407755399),(822,122602056753181),(824,139103255052384),(825,4899151889),(832,9445872513899338244253),(836,1080994217999302828),(837,1135039063399170220),(838,562996686222499860),(844,633898145938445743130206732312),(864,68726725247036),(865,262473513872351464558688509956),(866,68726725247027),(878,633883637574033565446756810772),(887,1153058959735447774),(892,1010196855158174859230102298690),(894,157908632550740743607182213245514581082133),(901,382841706414252057),(910,8449171789044414685237),(914,864776898751397949),(920,127008761372879),(924,16108011748),(928,1153060608667254972),(933,1139543212245098548),(935,9445746397715736666272),(939,140753462083774),(953,1751936540138848260),(955,1751958533056086060),(956,1787965337157812228),(957,37783064370525570580578357),(958,1823994134176776196),(959,1842008532686258180),(961,178283314408939000453610389508),(965,139102583488540),(967,4612122915425703338009),(968,46733271146525),(970,2662693),(973,1085494517749522608),(974,633898146196754203359212470408),(975,1153060607525888052),(976,436884902144081945),(978,1783483730447679532),(980,1819512527466643500),(981,1842030525603495980),(982,139104396026076),(983,532374972499419537690206568501),(984,262462633392378466706752110620),(988,901254202544546668358113001492),(990,3252549),(994,8412152194057900466201),(996,14942340130748496445506),(997,14610298737421724516418),(998,68010268680581851062206621),(1000,3318097),(1001,1139543212849610967),(1011,1013431426018943109),(1012,67793163363561775000773786327532978220),(1021,6509764628),(1022,9076811514592278274183),(1023,14647012061239996260375),(1038,53332153114644),(1069,8264825944947502260245),(1070,68726255427661),(1071,123709487784083),(1073,4362461201),(1074,1135039612551176399),(1075,33853944789817235360546820),(1076,382843355748802580),(1077,563000536661000252),(1078,132506654974145),(1079,9076811512392852299977),(1081,9445872498503692214324),(1093,53332153114649),(1096,9445602263833815228561),(1097,8412417914133369233458),(1098,68725651234869),(1099,309517049491786097645614063637),(1101,2150145887743171664255145149235206),(1104,851249055560015940),(1106,4362412049),(1107,8302016736648811298949),(1110,5839003701),(1124,1134992872366907445),(1126,15302459433),(1130,68725181653069),(1138,9445818464106740195533),(1140,7896071240446439505981),(1155,77380587615855029379383470),(1162,1080987620459790493),(1168,747659117976141924),(1173,702645110458195989),(1181,132506655170758),(1187,463924093772251215),(1191,76171551048213166906933438),(1192,12953575596),(1193,138554371768461),(1194,62128917282833),(1195,139102583783488),(1196,46733271146521),(1199,382835107532316694),(1204,51682885394454),(1205,4161183766),(1206,5838979125),(1207,8855121764102300934165),(1208,1139536614974398665),(1218,1139542661952815261),(1221,977365238222061640),(1224,1139545961830031567),(1225,17614339910880350967769306588158156806),(1226,8855410051111422886086),(1232,1139544861244620988),(1233,126459139850336),(1237,53331213230105),(1239,46732801245209),(1243,262470492037476332793191841836),(1244,68723839246368),(1245,9002857885865813893172),(1247,968384434159108228),(1250,6789185535630768283700),(1253,42540407651381805589938204784939696284),(1256,3557064724),(1258,972890232944377992),(1260,4612122914325856264217),(1261,1130525566757953671),(1264,77380587507737847567384628),(1265,131956697399320),(1267,725163659089313856),(1274,9334881253798960111668),(1277,4868313155729237254552852064575624),(1278,1139511871331786804),(1279,7379400237759766896661),(1280,1139536614974398628),(1281,1085489570416959660),(1284,1031448572971753524),(1286,2150175607070007400802309141545004),(1287,7969822186295728988181),(1288,65288783381671362859958405),(1291,1139543212245458996),(1293,4026966036),(1294,76171329727819428086251716),(1297,63775701377060),(1302,76473634987712128386293907),(1303,4161183782),(1305,76473634987712128990503090),(1306,8855504620655411175476),(1308,9445602264932790042685),(1310,9298122869237550063666),(1311,1153054011731607725),(1313,16845750444),(1325,83015275585556),(1326,5192905999089717960128788084482249),(1331,1026930671908069381),(1332,4612100396326712680473),(1338,563013731270418492),(1340,1139536614236217537),(1342,15436906537),(1343,382835108740366361),(1345,16108011720),(1348,4612235521360111845453),(1349,436900846605959197),(1350,16118654228998587969906427055126519812),(1357,4362387481),(1360,3557081110),(1361,5570347030),(1362,29139205824517),(1366,6789122479188067024919),(1371,4362510374),(1377,9298023790044271583285),(1380,1153054011731583152),(1385,139103322202328),(1387,8523409190731657134287),(1391,106115557081245),(1397,1108016365720846471),(1402,65289410679057909577621637),(1403,9076870067985173766183),(1409,15436677161),(1410,2064501),(1414,1139544861982818492),(1415,56630687899713),(1416,77380144799411771899830473),(1423,9445818464106471563440),(1425,1013428677844189334),(1426,53332488675353),(1428,16107995177),(1431,1013428677844287638),(1432,139103724904655),(1433,1080943079768596521),(1434,132506654875825),(1435,8892344072204908544136),(1440,9445840983753674440876),(1441,9298059818841827450941),(1442,1153058960070918207),(1444,16107765801),(1445,4362510361),(1449,9445872511699845120186),(1452,15302459505),(1455,16107995220),(1456,16108011621),(1458,9335137994714801250492),(1461,8389140509),(1462,55529364168745),(1463,9445602261634255134873),(1465,7047444454062500708488),(1467,35737684910100),(1468,508960089911697440),(1471,1153056210285240527),(1472,15301746772),(1475,1787965337627713540),(1480,46731391868947),(1483,1071983719337238694),(1488,414377897445457925),(1489,53332421550112),(1491,2147688468),(1493,15436677221),(1496,972895731106570441),(1497,508960090381475872),(1498,981897982156210240),(1502,1139545960554700990),(1506,563003285440167968),(1509,53331683303456),(1512,68727262240860),(1515,1126030763626258622),(1516,7583834129),(1523,563013731270139949),(1524,563013731270271035),(1529,990860094923604020),(1531,141295566585920),(1532,1085494518689046718),(1535,1085494518957662409),(1544,9335133491666540486862),(1548,122602056712224),(1549,436899745617936407),(1551,3355754521),(1556,1139544862318362812),(1558,981902929958609095),(1562,563003286044188704),(1563,46732801286149),(1564,134706349531302),(1575,9076798003793396162695),(1578,68723033743385),(1579,121502545199136),(1587,17593863946245),(1601,6308945958),(1605,35737282281494),(1609,126459139260440),(1613,56629211316271),(1614,17614360195764927892965315670062546948),(1618,85770296369245),(1619,120411020517574),(1623,1076486768202145926),(1625,436900846606229533),(1626,47830702170120),(1634,4415991295129868275898312370162379153788649478),(1636,1085491219684073617),(1640,1153054009651175600),(1641,508960090381033489),(1644,6510272597),(1647,68010268698602296885616785),(1649,120410953269398),(1651,53332488675408),(1656,9445818463006959935664),(1659,4612208486566060204064),(1665,119688268350334854356123680),(1671,68725986992195),(1677,707149264137011284),(1678,53332488675357),(1679,138553901777020),(1681,1153054009718333616),(1684,1040455223679312073),(1691,53330676531260),(1692,51682885287961),(1693,252559717614711136174987067396),(1694,382841706011574301),(1695,46733606690845),(1696,47834460635158),(1698,10805059644),(1703,130857387704518),(1705,4161183769),(1708,132506654916774),(1712,563003285440069692),(1723,9445872511701321760988),(1725,6510092336),(1726,562996687028002841),(1729,69823399128566814393819289),(1737,51682885672985),(1739,563000534513369133),(1745,132506655170695),(1750,6510272577),(1751,1085494519158989001),(1753,12684107805),(1756,16107995336),(1758,15089828512195668254741),(1771,10133848102),(1780,9445602264933327044669),(1784,26296571781038489540403204),(1785,114905475432480),(1786,348491185633614272747026863485177120096416),(1787,436884902009765913),(1790,14647097636781151133702),(1793,77380144799411770892746909),(1795,19275834343267866352692088810019897350),(1803,252559716987521837668862312452),(1804,262463238002880236610539167766),(1811,9445872508952139899081),(1817,139104395911375),(1818,131956831617048),(1820,68725181423645),(1821,1139544862318452929),(1823,6510092348),(1824,563003286044188737),(1826,47832916992025),(1831,436895898468089885),(1836,1153058959534121150),(1839,1153058959735447742),(1840,15436906696),(1849,950323299224297492),(1852,3726625148993857298457),(1853,144296838723706290206013813650359027146756),(1854,132506655170726),(1857,262463237744544753136515039236),(1865,4612122903329531928601),(1868,47830433603591),(1871,56629211340841),(1873,10133970997),(1877,138546250604636),(1882,1819512527936544812),(1883,563009332753956893),(1887,141300197097568),(1889,47834259169287),(1893,9445602263833815384224),(1899,139104396042433),(1903,46733606690841),(1922,47834460635161),(1925,4612194960923569856553),(1929,144128933447737351),(1942,34088216305711),(1944,8486403073003550941265),(1946,62126769430560),(1949,6308945990),(1958,8264843990133075779605),(1966,1080990361922641959),(1967,58337681405931764137042065),(1974,563003285440184340),(1982,1085493418036633764),(1983,1153058959735447647),(1984,8486204891529061244949),(2000,8486204919017993052181),(2005,15089945617330784911409),(2011,633893310308999296356407574662),(2012,139103590424767),(2017,103911633887268),(2026,1139543212245663908),(2031,125359358877792),(2032,131956697989216),(2034,16107003945),(2042,6308945982),(2043,47830903496712),(2047,97311141625888),(2049,125357211066432),(2051,1153060608063168702),(2052,126459139588160),(2053,131956831649820),(2056,126457260212248),(2057,8486403077401261645857),(2058,131956831944768),(2059,131956697727040),(2060,1085487370991116421),(2061,53331616145440),(2064,563017030140862524),(2067,77379554359468630516023453),(2070,13429734148748914237484),(2079,139104194666711),(2081,139104396026044),(2087,563009333559468052),(2091,436895896656093206),(2095,68723839246372),(2096,831929559901807477600748306448),(2098,9076811514592278274198),(2101,1085494518890496176),(2102,563003285440143392),(2108,1153054009718202557),(2110,77378373754329416970010781),(2115,9445818459157327061168),(2128,9298059818841827352626),(2132,138553902006396),(2133,9335160512714548953245),(2137,1085494518890438832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2080911 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ba1ccc1f720f9 0x4c162404f809e 0x13f4009c019002e 0x11dc167879b1592) (w 0x1c3407b40178d1e 0x19fc35d40198b9e 0x114407bc0130a0e 0x114400c439d8032)) (q (w 0xcd41f785ff0ad6 0x1aec37782a70dca 0x1a3c27e85d116fe 0x3dc1cb82f70036) (w 0x205c495868c8033 0x9341f7826e81ef 0x11141538015053a 0x33c40de85cf1406))) (q (q (w 0xb3c35e869719a2 0x88430c40158a16 0x58a17bc7050d06 0x9da03dc07b010e) (w 0x20ba0b1c2a1054e 0x23cc481806780ce 0x415c40f42a791ae 0x4b448643a19162)) (q (w 0xea67d5848e825b 0x27e0778593013d 0x164c27780d305d9 0xbb65a5882681a7) (w 0x141e3812b02e5 0x3f4215822e82e7 0x8be0f4817281fb 0xf1c09582dd1c31)))) (q (q (q (w 0xece0f480051af6 0x1b8c4ed8caf0aa9 0xed638787550eae 0x22d4415891f02e5) (w 0xcc21dbc8b501b2 0x21cc5a986ed073e 0x6cc00985d30a4e 0x1c6c71983a30eba)) (q (w 0x79449e43318e1e 0xccc20f88a0873f 0xd9a141c3510506 0x4a1b3c665083e) (w 0x169c7ea83bf200e 0x2dc1078d370d02 0x1c6c37a8d3f1446 0x410c1b887ad0eba))) (q (q (w 0xcc402943b99cc2 0x398407283b905de 0x413c1b385388663 0x1c74177828301d2) (w 0x39841988d1f0b26 0x6cc00942839506 0x1c3c71981d50663 0x16ec5a043678eba)) (q (w 0x2dc15790791966 0x38cc00986810966 0x1c6c3ae87ad2086 0x7560ea870f1cc2) (w 0x24441dcc63f11d9 0x1c7468f850103aa 0xe419d41d59cc2 0x4842ac86eb0dce))))) (q (q (q (q (w 0x1fa41b887ab1916 0x179c2dd84cb02e2 0xe9c2f0906d19ee 0x164c37a8bd117d2) (w 0xd9c68f800501b2 0xd445d586a50e1e 0xeee730856d03aa 0xef607283b90cad)) (q (w 0x1b1405784670955 0xb541598341060e 0x1fa43d583c507c2 0x41b467b85e70996) (w 0x2f445f48d0f0bc2 0x404c057c6f50b26 0xe9c1dd83bd1a3e 0x39845d581d506a2))) (q (q (w 0x2a0c35282830ada 0xa0e044890283ab 0x21c16241d583aa 0xcfc174804f04ee) (w 0xe9c1bb8115138a 0x892027c35105de 0x21e4638ca50e4a 0x5ca16acdad11f9)) (q (w 0xcfe41381e9120a 0xdde457863f1171 0x66c40f41d583aa 0xf7431c86c28777) (w 0xef682f8383065e 0xf3e0278b6b1095 0x67a0eac1d506b1 0x1c6c3af90ab0d02)))) (q (q (q (w 0x213c7c08b7687a3 0x5ca1e9c93702a6 0xbbc02943df839e 0xf965b5885480a7) (w 0x3a47518d4502e9 0x217c2b1807b1436 0x6b60d6801280f7 0xf9e6bb899102cd)) (q (w 0x158c1398287020a 0x41638785cf0ec6 0x5a40c3867b0025 0x41441b88171322) (w 0x1d8c69f89591436 0x41638781d51506 0xab408c8e7907d9 0x414476835b04ce))) (q (q (w 0x4160ea80011506 0x38cc33e81670e81 0xdac0a241198ec6 0x46434b8013051a) (w 0x127481f8e3300d2 0xd7c2d5801280d3 0x1d8c2b18273059a 0x3b7c41b41198b9e)) (q (w 0xdc403488c90232 0x1a60ea8a83020a 0xd6c082c2670401 0x4541806911da) (w 0x1d3c009406983aa 0x158c139835f03e2 0x197208cc5cf0ec6 0x4641da87f7077e)))))) (q (q (q (q (q (w 0x1c9c3b185631992 0xb920a2ce390b9e 0x11c1488dfd0cba 0xa741df816987b6) (w 0x326c1de81c51c06 0x288c0a2882f102e 0x7941848d7d1436 0x1d8c3528083000a)) (q (w 0x173c1c186f51506 0x5160348e3903aa 0xf1c82f838302d1 0x1a941848a1b1936) (w 0x172400088cb0706 0x7545418069028a 0x38cc0b3817e80d3 0x13d20a2c7630426))) (q (q (w 0x7540a2893d07be 0x21320a2c0691506 0xf741c48b430c8e 0x6040e284b90526) (w 0x4c37385070e9e 0xed41af83bf06d2 0x1d8c2b182730232 0x7542e780691506)) (q (w 0x348a034c1450e4e 0xd440c4801309fa 0x24c41ef41458ec6 0x18fc47a83de82d3) (w 0x1a6034901102d2 0x17220bfc3df1051 0x75400080690772 0x6260b38d7680d3)))) (q (q (q (w 0x1c3c2e7876307cd 0x211c0ef83dc8403 0x80448581190e4a 0xa1c1da8805077e) (w 0x173c3b185631992 0x4641ef88268233 0x1a448281d51506 0x46458788fc8233)) (q (w 0xddc03488eb1206 0x4661548eca80d3 0x47c17f83ad03de 0x8d413741d58ec2) (w 0x87c04e853883bf 0x1e4442b420181fe 0x393a06ec37101ba 0x2832109c84f1e62))) (q (q (w 0x2a2c1bc88f1084e 0xa145d18a1b0a72 0x23ec4ff88450056 0x84c11e863f11ea) (w 0x28bc20581c507aa 0x100c4a8828f077e 0x7e41ac876501ba 0x1400d80dd0816)) (q (w 0x1d94167811f16de 0x2da06ec0691506 0x47c5b7801b1c72 0x1a45418765059e) (w 0x24c403340dd81ba 0xd9a033c0050c7e 0x19c47d88250696 0x2f4431f82a680cf))))) (q (q (q (q (w 0x15b403385930dea 0x66a109ca8301ba 0x66c412423d9262 0x19c10988c311ea) (w 0x2a0c06e856d0d4a 0x464205406786b2 0xb9c3b381f7074a 0x173c0988a0281bb)) (q (w 0xa0c03480671506 0x4660f78a1080cf 0x43c17f80f1016d 0x2de2808765059e) (w 0x404407f881d06b1 0x2a0c3528059016e 0x2de033806907aa 0x23ac21e818b1e75))) (q (q (w 0x19c05b890311fa 0xad44a89026816f 0x47c3b38b6f0552 0x17240008088821f) (w 0x19c03480b700d6 0x7140308ff68113 0x40441a8866904ee 0x1a9416780591cc2)) (q (w 0x6c03383d51506 0x19e034808905ce 0x2bd423a82bb0385 0x42c00940698aca) (w 0x1c6c3ae8e33030e 0x26141188b0c8113 0x156c2ea86d50596 0x244df83710aae)))) (q (q (q (w 0x56c08681131436 0x2de2b2870f01d2 0x222085cea30f5d 0x83c44d40898e1e) (w 0xc246cb854c821b 0x1a405b810a8263 0x43401d410ba02a 0x8d409a830b021b)) (q (w 0xb6c168896b008e 0x204c6bd83c7156e 0x1bdc31e8c9b1272 0x2c4406415b8612) (w 0x42c0f6815b126a 0x14049871d0582 0x34fc8058b610e72 0x31c49140b1a02a))) (q (q (w 0x432058c5650162 0x8d409a830b06fe 0xb444b5804707ba 0x75c6bd83c7156e) (w 0x27c49b86391936 0xc2400280930dee 0x41c09084c4818f 0x4c41bd800901ea)) (q (w 0x164c3bd85731b2e 0x22e480488c10632 0x24c22f839f018e 0x1a9418480050aca) (w 0xf741b89042818f 0x213c31c83c71126 0x42e1848d3f03ae 0x22408582852011))))))) (q (q (q (q (q (q (w 0x19c05880c70eba 0xc64751830e818f 0x2c406388b51346 0x2c603380930aca) (w 0xf8a063c4e71795 0xf241e1814f0752 0x2de406387c90c22 0x1ea2085cba3000a)) (q (w 0xa543be878310c6 0x2e440ab83850252 0x20d44b7870b12be 0x43600286f70216) (w 0x55c3e58295170d 0x7445d180c716f2 0x3fc00286f70742 0x218c3d24135903e))) (q (q (w 0x2e440948b870f06 0x20c40eb810c8253 0x27c0448836821b 0x34fc4188e35102e) (w 0xf844988eb4829f 0x9dc19282d10c72 0x49403087930efa 0x55c06a820f025e)) (q (w 0x2a944d7895f070a 0x1bdc0a781e901fe 0x3561aa80050612 0xd320a7c5930261) (w 0x54206ac06701aa 0x20aa0adc0050ffe 0x2c406a88b51696 0x2563af80948163)))) (q (q (q (w 0x8ec80581130605 0x1ce416084691c72 0x217c049845f012a 0xc1426c816081ab) (w 0x142c3b18b110bfe 0x2c42b085cf01aa 0x24ac73940d580ce 0xfc2d6886f0b0e)) (q (w 0x86a089c70f1822 0xa64307842b0f2a 0x20c18f88690b3a 0x3fc1c18a690512) (w 0x61e71981668107 0x215a0e1c1c51371 0x61c69f81c306de 0x142c3b18b110bfe))) (q (q (w 0x9fc6be82c08427 0x35410980671c6a 0x19c05885610b9e 0x14cc28d886e8427) (w 0x54210dc5870cbe 0xb2c8328121061a 0x1f343878cdf0916 0x86c05185cf0ac2)) (q (w 0x44c4608e39107e 0x1bdc40f80ff0e1e 0x86c561861e8147 0x1d8c5888587030e) (w 0x35440f80ff0146 0x1c3c37b80670426 0x17fa051c0b10b9e 0x61c2b0850b02c2))))) (q (q (q (q (w 0x2c62e787631622 0x286c0748d450f5d 0x93a06ac8b11d46 0x2de2b2817b016e) (w 0x2dc0f68bd91009 0x242a05bc9091162 0x35405b81138706 0x24c75182d9108e)) (q (w 0xb7473d40b79162 0x1e846fb8a1b0782 0x7a45528f350612 0x1e94076815a82c3) (w 0x5841bf8373193a 0x7a41848f35154a 0x19c48480b7104e 0x240c45888c7120a))) (q (q (w 0x211a05bc0a311fe 0xe0c1c0890b0112 0x1de206ac0d51162 0xef4485415b9e26) (w 0x33c4238aa50112 0x241406a882703d2 0x23fc05b88b1118e 0x226051890300ce)) (q (w 0xbb404a811300f5 0x28c03388b10112 0xefc2d5829c816f 0x1d8c25883dd108e) (w 0x61c48583830b0e 0x6041168827038a 0x2dc28587630162 0x28c45880890ac2)))) (q (q (q (w 0x75c085408980ce 0x1bdc31c86fc8147 0x33e48980a2816f 0x2fe49180bf122d) (w 0x247432b871d126d 0x35639c80bf0c7a 0x1404134859302e1 0xa4448980b68217)) (q (w 0xf8c0858a1b1446 0x2de0eb80050dee 0x14041ad9043121d 0x2de05b83710706) (w 0x4b449280831055 0x18e405b41138ce2 0x3bc38e8926816f 0x44c05b8657126e))) (q (q (w 0x224033845f01aa 0x148c2c38184816f 0x107c0cf81f10bee 0xc1415b83190f3a) (w 0x142c37b85670126 0x20a206ac0010ec6 0x99c1ad80d50106 0x18f431c8917121e)) (q (w 0x117c05b85c90002 0x339a05bc08900ce 0x251c013840f11aa 0x117c0ce8071103a) (w 0x164c28e88bb0dee 0x22d431e863906b6 0x22e422e89571166 0x2de0448067016e)))))) (q (q (q (q (q (w 0x22c442381e3010d 0x35645688fc810f 0x22605b80891162 0x28ca05bc5d30595) (w 0x181c00985d310e6 0x38cc3ae8a170366 0xb120b0c70f0746 0x50409f832b0446)) (q (w 0x874196414185de 0x6161ef882a8303 0x3ffa0c3c3df1069 0x14413b81c506e2) (w 0x24c2b282ef0352 0xbbc0a0817a80a3 0x6120d4c0930aca 0x15ca0c2c91f079e))) (q (q (w 0x5e40048115058e 0x24c2b281a90282 0x9fa062c81f018a 0xcaa04ac067012a) (w 0xbbc049835108d2 0x86e49e83de8427 0x22403381610129 0x169409180128447)) (q (w 0x1d8c58885610b56 0x23a475b41238b9e 0x7c40e642318a46 0x11e40b1868a839b) (w 0xd441498619085a 0x1c6c2f9423b874e 0x1c3c0288066849f 0x1ce41d38351202a)))) (q (q (q (w 0x5a480a40518112 0x14471a863d0d4a 0x14471a42698d4a 0x4540a0817880a3) (w 0x5e6049856505de 0xe9c139c0d9015d 0x20bc649863906a2 0x13d413481791056)) (q (w 0x224033805102c2 0x32461683048507 0x50400482050a1e 0x24c2b282ef0352) (w 0xe240b88cb28193 0x20ac07188170b26 0x1437a82830192 0x19c028816109ea))) (q (q (w 0x19c02880c50112 0x24e40b940518112 0x31680a892303d2 0x326492893d045d) (w 0xd441d380af0309 0x268c494819a8283 0x5060a580d90282 0x182431c823d1345)) (q (w 0x58400280c90282 0x19c0448269018a 0x59442b40c980a2 0x5060028925127a) (w 0x66a0b8c165109d 0x3db20b9c8bb1156 0x23020c2c59314ea 0x58406488b502e6))))) (q (q (q (q (w 0x19c1348051018a 0x18f449c40518112 0x38d4002816902da 0x31639c82c10426) (w 0x1ff400484490675 0x2d0425085b720f2 0xd441d382af1efa 0x48c28585610e1e)) (q (w 0x3262e787631622 0x324c8548bd102d9 0x2c442c380050192 0x22406280b10ec6) (w 0x88c03385cf0dea 0x84c06440c580a2 0x88c0629009202a 0x146044806700a2))) (q (q (w 0x271401982430655 0x245a062c09305de 0x5a607286570c7a 0x2474488859308c9) (w 0x24e4093846282e7 0x38d40b9863d122e 0x1ce41a88005018a 0x21ac20f81b6818b)) (q (w 0x402c2cf8389024f 0xd440b4835b018a 0x14404480670e72 0x195c3a581fa818b) (w 0x9cc415417381ca 0x18241a883a7009e 0x9c054404f8d4a 0x1bd40ce8071103a)))) (q (q (q (w 0x164c5e882090353 0x6de00286f51346 0xf7a102c1e9015d 0xe9c0278205123e) (w 0x117c0db860906a2 0x5cc1ad81930d4a 0x314028808900ce 0x195c50b81fa809f)) (q (w 0xdc4093417381ca 0x51c0218313066a 0x24c09682ef04ee 0x7ee1d3835106b6) (w 0x118a057c0af1055 0x81448f890d1e9a 0xe9c0fd80e3015e 0xd6c352860906a2))) (q (q (w 0x78c11240af800a 0x268c0db81470712 0x1bd422f8005015e 0x13c0b9835b0d4a) (w 0x1440448067018a 0x22ec45581a8809f 0x31622f8193015f 0x164c0628d1d107d)) (q (w 0x22cc45a88c10c7a 0x19c02788b912ae 0x2a027c0510112 0x5cc029835b02da) (w 0x18f431c8917121e 0x11742e489131196 0x19c028804f0002 0x5b4413400b8112)))))))) (q (q (q (q (q (q (q (w 0x240c31e8908809f 0x21c48540518016 0x5e419f40c5960a 0x2c03380891162) (w 0x5844858b05010e 0x2c033808900a2 0x2402071c00b11fe 0x2c406481478c72)) (q (w 0x19c028816101c6 0x2c600589030112 0x23f447f8dad1161 0x732058c0b10016) (w 0x3262b3809305de 0xcaa071c1e30b19 0x51a02ec03300ba 0x159c182805d06a2))) (q (q (w 0x2c48180b10a16 0xbbc033809300a2 0xf7c45840518112 0x2c0288827120a) (w 0x1a425681768017 0x47c04981ef0232 0xb2413a40518aca 0x3ee44838753056a)) (q (w 0x6c202ec7610e36 0x7e442488070b2a 0x117c31e800280d3 0x24da044c00b00ce) (w 0x1747c0884f00f2 0x47c049870f00a2 0x33644884051923a 0x19c044891d00a2)))) (q (q (q (w 0x1aa028c7390016 0x1443b3800104a6 0x74441b40518016 0x7ac340801280bb) (w 0x1e63b0871b14f2 0x247441785930401 0x2c03c8089126e 0x2c63048051000a)) (q (w 0x1c140f5814d0025 0x20ba08cc76114f2 0x14044893102e2 0x2492044c0b100a2) (w 0x286c71c83710232 0x2c449580891096 0x22639c80510016 0x2442058c34b1051))) (q (q (w 0x5a41608e350f1e 0x117c00580030c7a 0x226044805100ce 0x2240b0c63d1239) (w 0x19c22f800b0006 0x54407b88368113 0x272c3718b2f0242 0x8b40e281f71256)) (q (w 0x1c3c13f85cf0ac2 0x2243b3800100d6 0x146005806700a2 0x1aa044c2c31ebd) (w 0x123408c406b8002 0x26fc5d8899481ef 0x282411d86eb085a 0x14944dd83350526))))) (q (q (q (q (w 0xe9c1a882e7074a 0xb0c04882768233 0x8744a8808882d3 0x59408c900a82e3) (w 0x38d448e893101ee 0xc002863d0e72 0x14400d806708be 0x185c39c40f78016)) (q (w 0xb2c2fb84bf0972 0x297408e818f0dc2 0x158404a81eb1396 0x3dc3b380dd0b9e) (w 0x2c02880670e1e 0x38d44458910812b 0x584028801b0c7a 0x117c0058003012a))) (q (q (w 0x2c04a806b00ce 0x14431e890280a3 0x19c22f800b0006 0x1f2c5c3815a80a3) (w 0x1fea04ac1e7018e 0x12a40e940c781d2 0x23fc482818b03a2 0x9dc237861a81ef)) (q (w 0x149c50182210cf2 0x334484380130ba6 0x4763878765059e 0x8d44e88a0f0689) (w 0x159413b8275041e 0x47464983090126 0xfcc1a3411d859e 0x280c3aa82af077e)))) (q (q (q (w 0x421c00985d30e42 0x1c3c3b282cf19a2 0x47408f8c9302b7 0x476005805100ce) (w 0x1dea0b9ccd90259 0x5cc41581a31bd2 0x5ce1ea80590a02 0x5cc08f8cd91055)) (q (w 0xf5422f811d00b2 0x1d9416780670d4a 0x93208ec00b00a2 0x98413b826f00fe) (w 0xd2c4d14173859e 0x2c028806702b6 0x19642314177823a 0x3fc0bb80590a3a))) (q (q (w 0x2c1ea8005023a 0x8b208ec0510d4a 0x4740358015802a 0x2c028876500ce) (w 0x19c0ad8146823b 0x474481800b00a2 0x9d40c582f4828f 0x209a0adc093023e)) (q (w 0x51c47e815b01ee 0x2c02882cf00ce 0x2cda07bc11d1206 0x24c2b381fd0f3a) (w 0xefc1cc8846828f 0x51c4138e4518aa 0x1af448588fd0d2e 0x3dc2858329002a)))))) (q (q (q (q (q (w 0x1d94167806707aa 0x5608e800b00a2 0xb3c17c829f02e5 0x80a07bc2e70eca) (w 0x1a5c35e8b1f0a1e 0x6c3b28669057e 0xb3c17380f7074a 0x19c0058051002a)) (q (w 0x11c13d89928017 0xf1c6bd8e3f0566 0x22fc00acab703ae 0x23d405188ae80a3) (w 0x24e402840678c9a 0x146005862300ce 0x144033c15f11dd 0x1c7428080ce80a3))) (q (q (w 0x4b441540bf817e 0x1b54219861c819f 0xd92004cb2f0012 0x3a8c00440f78ebe) (w 0x262b18601044e 0xa3c05a80471c0d 0x186c01a81a7035e 0x3a407a820f0416)) (q (w 0x70c180905f0706 0x205c1e88915106e 0x1bd438683091a7e 0x182400280510002) (w 0x1442e780090016 0x36e400586050e62 0x23b2004c50d1dbe 0x1440008009067a)))) (q (q (q (w 0x55c09481508013 0xc1c6eb4035839e 0x1c140098a3319c6 0x10c402a404792e2) (w 0x91c225809305fa 0x11c41b405189c2 0x8fa023c82b0e3a 0x149c5168207044e)) (q (w 0x1c1417b8013051a 0x914123860512e2 0x840ab40b589c2 0x24944e8821f03d2) (w 0x20c010c0ff000a 0x8d40288047016a 0x182430284e104ae 0x112c22f870d0c46))) (q (q (w 0x8ac4ea82ca808f 0x112c0498565194e 0x117c086882a80a3 0x24408d410d80a2) (w 0x24e475a406180c2 0x1df410f8a2f0c86 0x4940978295046a 0x83c0a881570066)) (q (w 0x27440f48061052e 0x43407f8fe112b2 0x188c002804706aa 0x22d2023c0510dea) (w 0x11c45d88bf026a 0x11e005800900a2 0x2422f80bf0225 0x41c0034061808e))))) (q (q (q (q (w 0x1c403b8ec301ea 0x243c280851d103a 0x36c48b40078dea 0x184003864301de) (w 0x11c004845f0226 0x22d466c88b2800f 0x106a003c047000e 0x2c8c45385290b7a)) (q (w 0x1584694844b03b6 0x2b4c4b88576808f 0x10b405d857680c3 0x81c30d80e101be) (w 0x7c4181820b02ea 0x148c074820f122a 0x1bd469e83010642 0xd6c1c183090126))) (q (q (w 0x159c302825700c2 0x2c0048007008e 0x1c34318844f00c3 0x1de004800b0c0a) (w 0x2c03b824700c1 0x240238917032e 0x18600380010016 0x18c4b8819f1aed)) (q (w 0xd6a031c75f0e0a 0x181412b80630106 0x11c000845f0e1a 0x232c01a40638016) (w 0x85c0d080011226 0x3fc031890f0e16 0x245c22f80611052 0x40058009008e)))) (q (q (q (w 0x1c023845d000e 0x1eb2003c00b0012 0x8d455b400984d6 0x2c0038e7d006b) (w 0x2b240ac80bc80c3 0x38cc3ae83b10026 0x24f400a40638e36 0x1c343118063124a)) (q (w 0x246a03bc00b0d1e 0x27c47780838c8e 0x18403b809183ca 0x35f40104061800e) (w 0x2c31186090012 0x2a840c683408043 0x230418485931b2e 0x1c73e8009046a))) (q (q (w 0x22bc45d88ab0016 0x2ac1d88bb480ef 0x1a944608bf71c66 0x1dc801409f8d1e) (w 0x18603088af116a 0x1a3c0308035172d 0x406201ac00b000e 0x15946c18055194e)) (q (w 0x1a3c5cb804d0126 0x1de5ff86e70896 0x22d407f814f013d 0x117c03b8035103e) (w 0x2c00386a500c2 0x23b40048612806b 0x186005850106b6 0x23bc06780210105))))))) (q (q (q (q (q (q (w 0x8438e80908043 0x8601a800700c2 0x169c61483711a6d 0x111c3c58c390026) (w 0x28bc1a48d3f046a 0x1d741068e27077e 0x1a3c280835b121a 0x1dec08940918016)) (q (w 0x8422f80910706 0x8601a80070d4a 0x4dc6cb877f0fd1 0xf5c6a084250842) (w 0x10ec26383091d86 0x191c45b893b08ae 0x22ec45586a5115e 0x3312048c8b30a3a))) (q (q (w 0x1f1c3f18653084e 0xf5c0988dbd1bfa 0x164c048845f1d86 0x255c45988c10a3a) (w 0x8445588bb116a 0x1a940058623006a 0x141c0094021800e 0x1bbc370837d0e62)) (q (w 0xd623b87630b9e 0x24ec09385871f6d 0x7c430987631b46 0x417c6be820f1052) (w 0x41451e835b0706 0xc2401a800111da 0x1d4c29788068123 0x42cc1be82d105d6)))) (q (q (q (w 0x1a3c38680910a16 0x8401a80010ec6 0xd422e800b000e 0x1e00580070042) (w 0x1d6c2a4855302f5 0x100415482651486 0x18ac1228adf023e 0x860f7870d0c5a)) (q (w 0xac0d888911005 0x25bc3fd402b908a 0x19b442a4091906a 0xd5c0ea809f84da) (w 0x2ae003864d1282 0x5342e989850b65 0xe6c382826d0212 0x24205dc76103ea))) (q (q (w 0xaa048c0ab0c9a 0xd2c412811f03aa 0x23e447d87610736 0xae003800b0122) (w 0x2b7c04480a102b9 0x24608f80210d3a 0x28bc154822103bd 0x244050c3bf12a2)) (q (w 0x87a048c605023e 0x25bc055ca7f1742 0x36e43238091106a 0x2c31180d310aa) (w 0x38e40028309000e 0x2aa048c02b0b26 0x200a055c82501fe 0x1a7456f808912aa))))) (q (q (q (q (w 0x47c050811f0042 0x2d6432180ab0c0a 0x164c04888f92142 0x2c311802b0e4e) (w 0x19c0028309000e 0x8d460f88368043 0x14400384e10176 0xae184800b0042)) (q (w 0x144015834b13c5 0x3aa015c00b0042 0x6d460d4089813a 0x8d41a283410123) (w 0x276184859309c2 0x413c29c86670111 0x226184859301fe 0x188c015809d13c6))) (q (q (w 0x1c002845f0006 0xae005802100a2 0x3f7c18480f909c1 0x144001802b1056) (w 0x1c005802108be 0x75403480988043 0x243448b80b1023e 0x84003850106b6)) (q (w 0x2640f78a3c8057 0x47c0968cd90612 0x22441440698e4e 0x22666c8005122e) (w 0x20ac42d82411219 0x8401580690112 0x86003800b0c46 0x1d941d8807d0025)))) (q (q (q (w 0x16ec2f7402b8d1e 0x164c39585df0e26 0x138c332802b06b6 0x1e6c35b8ac91dae) (w 0xb3c3b2868f011a 0x1c37a800b0042 0x5c02880308043 0x193441240698ece)) (q (w 0xefc4b5812b106a 0x36e430287310722 0x5c2e78069008e 0x1c010876700d6) (w 0xcca003c00b0e1a 0xd4430c80390e6e 0x2baa010c3a30c0a 0x874103828d0d3a))) (q (q (w 0x27d419383870626 0xeac08a824913fa 0x2d203ec2ef0e1a 0x226386860504ae) (w 0x1874332841f0375 0x18141a883a70c32 0x6cc1d880128133 0xce204ece330eba)) (q (w 0xd4c01c828d0626 0x181429e8351074e 0x280405b89e08143 0xd4401087310072) (w 0x30c6dc83a30c0a 0x1c00582ef00a2 0x29400881428043 0xb2c21b85d3189e)))))) (q (q (q (q (q (w 0xd4430e87311402 0x36e41d1870d0c0a 0x2c00380210ada 0x13d410d88c08023) (w 0x460038011014b 0x2ae49483b31059 0x1fe03f808b040d 0x165465981dd06e9)) (q (w 0x2aa045cb79000a 0x2c00880890c86 0x24e40c340ab8042 0x22480b80210156) (w 0x841db800b0022 0x3f2008c007014a 0x29c4db87bd0df2 0x33dc2738d030f56))) (q (q (w 0x7a44ec8f3520da 0x3aac5f4800513c6 0x8637a87270b26 0x144010819b1069) (w 0x3aac04c8db908be 0x1400386f50016 0x405a010c5930e4e 0x164c01080898132)) (q (w 0x8600880070016 0x5b441540a780ce 0x247c45a80a700a2 0x1400580110042) (w 0x1a3c04e80a48023 0x1b1479640218e1a 0x41b467b80c10f52 0x2e8c6bd80b32036)))) (q (q (q (w 0x1447881d7078e 0x2962c986f517d2 0x35ec2e2827d0bcd 0x75c053ce411746) (w 0x14052885d0c8e 0x1a942c986f517d2 0x2742c98eab0132 0x29637a870d0d1e)) (q (w 0x3aac35280050335 0x29a055c6f50b26 0x21742c9800501b2 0x29422f8077105a) (w 0x2647558be90156 0x1a3c04e86a50dea 0x29601085930e1a 0x29e45780992005))) (q (q (w 0x1dc1dd40b18b26 0x8405288bb0162 0x443528005000e 0x2a6c41540218016) (w 0x39f41e780a5846a 0x1c347809d124a 0xe1a058c00b0e1a 0x35646a78245075e)) (q (w 0x91413a40b38d1e 0x2c404140b585d2 0x8445a801111de 0x2e5c03b80a48107) (w 0x1a3c01088b50106 0x22a008c00b0022 0x1f442481e31746 0x5fc4598913122e))))) (q (q (q (q (w 0x14041ad88b31226 0x8600880070016 0x1de2c980991b71 0x20e6f884d70151) (w 0x20c0f180e30115 0x24b4038881d004e 0x42a045c6f5121e 0x2960d481e30712)) (q (w 0x1c9c2c98eab122e 0x3aac04586430dea 0x164c39386f50132 0x1dc002808908be) (w 0x1c00580210b26 0xf7c06740218022 0x44010891f116a 0x1f43cf86988043))) (q (q (w 0xf8403682d107be 0x1bbc1df85bb03ae 0x1d7410680610366 0xd6c45989130e36) (w 0x44003870d0a02 0x81a030c00b0042 0xd4c12b828d0a56 0xd441d382a3047e)) (q (w 0x13438686050a7a 0x118454685e680db 0x40203bc00508ce 0x1dc47880830c16) (w 0x14038881d14ce 0x1bd439385931d56 0x1de2c980990c2a 0xefc1f08ba304f9)))) (q (q (q (w 0x179c2dd84cb129e 0x243c0eb885d0bc2 0x1c9c75580050d4a 0x117c2c986f517d2) (w 0x3aac00280a480fb 0x20e37a87270b26 0x60405a8a4300f9 0x2ac41482ef0126)) (q (w 0x26403b845f0106 0x843528011000e 0x1842c987270016 0x5ac4a986b880ef) (w 0x6540be883f08e2 0xbec12f85e1038a 0xccc1c382071872 0x1b041b88327007a))) (q (q (w 0x1c440e860b01d2 0x22dc02685930e4e 0x1a3c2e1809305de 0x24c0c080b5051a) (w 0x2ba01ec06d05de 0x117c01e881f02ca 0x22ac45d88b3014e 0x2c030859300ee)) (q (w 0x1a9400880070dea 0x16ec056403d8042 0xf448680cf1b26 0x4600580110042) (w 0xe425d8a350665 0xd441d386190c3a 0x36e4010c2e70c0a 0xf600580070022))))))))) (q (q (q (q (q (q (q (q (w 0x2c05d81190281 0x13600380110332 0x25419981711029 0x2e9c5c88c6701d2) (w 0x16e442b805d0256 0x16542c8859717e6 0x6c1ea85870b12 0x5a202ec19905ce)) (q (w 0x20541d2806182e2 0x1c60cc82e70282 0x3a40e28a5b19c5 0xbc46fa81f50026) (w 0x1c6c10c848d0746 0x17466980710ec2 0xb9c3868199009a 0x2c2258007000a))) (q (q (w 0x4401e845f0006 0x95c25d8994809b 0xe9c30c861d0476 0x176225860506a2) (w 0x554024800d1545 0x2e445d985e702a2 0x20b40e88ba30256 0x164c02e86431252)) (q (w 0x117c001804d0e4e 0xb9c00d86f5007a 0x2c0038011000a 0x1a3c564802a801b) (w 0x19a024c2cf0eca 0x2c0088049001a 0x24943b08316809b 0x2c0088049001a)))) (q (q (q (w 0xb9c0304067809a 0x1747f04061874a 0x3402680670e4e 0x1c00882e70092) (w 0x334c403400d8016 0x161c0b2884900c2 0x14040cc85971226 0x1fa026c00506b6)) (q (w 0x1a2c114816303e6 0xe9c30c861d0976 0x176173860506a2 0x1744878b251059) (w 0x13439385930c86 0x6c01e845f0006 0x3400580070022 0x3f8402e8020807b))) (q (q (w 0x1c005803d0ce2 0x2f12006c00d0022 0x1e6c0e2831509c6 0x1d9404686690bf6) (w 0x6c173800d059e 0x1c005870d0022 0x173c3af8188801b 0xe8c59881888023)) (q (w 0xf62e7870d0ebe 0xd141df81210549 0x1b9437582350682 0xbc19d803b060e) (w 0x1a2c15082ab086e 0x186430e80390976 0x2c3028351074e 0xbc0238db8805f))))) (q (q (q (q (w 0x2c2e78047007a 0x212201cc00d000e 0x110412789a11b66 0x2c3af83a31662) (w 0xee0068001000e 0x1c029816d1051 0xec1ad89131196 0x245c0cb800d0002)) (q (w 0x34000803908ba 0x1d8c4c883308073 0x1b413180a08077 0x11dc3868e7d028a) (w 0x7140d58230809b 0x1994000845d017a 0xd8c3b185070d6a 0x39c72f895306d6))) (q (q (w 0x28fc1be86b50086 0x219400985071592 0xd401d835b009a 0xe434784770ec6) (w 0x34003800b0e1a 0x20b432288248073 0x3a40e28ba7106a 0xaa41cb834f0816)) (q (w 0x11c1c9802112a2 0x1d9c03580170b9e 0x3401c801b05ce 0x1e005870d000e) (w 0x241400586230029 0x1c458800d91fe 0x5405d8b5e802b 0x2ef201cc0070016)))) (q (q (q (w 0x254427981e11832 0x56c16182a9100a 0xe447e864d11d6 0x2c38681d5108e) (w 0x54003890911fe 0x242402880968073 0x2ab2021c0070016 0x8d41238aa11a36)) (q (w 0x81c68d805a80a3 0x11c4236828d15be 0xad4113844f13f6 0x9d401986310552) (w 0x24c5af860500a2 0x211c0f7864d11d6 0x242c02188fd01e2 0x2c386811f0072))) (q (q (w 0x54003890911fe 0x55407682d6802b 0x354c0958c1f18ce 0x2c31181d10ff6) (w 0x541848827118e 0x34200ac00711fe 0xc0482f814b078e 0x18c06281931216)) (q (w 0x22c447f870d0d1e 0x2c00a8049000e 0x9bc5c382e08067 0xf141e082d10f4a) (w 0x7a47498df7065e 0x94019882706aa 0xe0c82f8301041e 0x12445880631216)))))) (q (q (q (q (q (w 0x23fc46389050e1a 0x2c00a868f000e 0x36003800c804b 0xbfc48580f1108d) (w 0x22c416787651dae 0x2c00a88ff001a 0x36003802511fa 0x3b4550813d1a75)) (q (w 0x4cc72285bb01f6 0x3441380ad0482 0x188c01288fd0612 0x2c00a8007118e) (w 0x2c07b80d4801b 0xbb4003800d0652 0x56003800d0652 0x1a4458838300f5))) (q (q (w 0x9600680070016 0x23ac4c5809302f9 0x148c14580e90c9a 0x22c44f3811f021e) (w 0x342ec802501aa 0x1c00a890b1212 0x1d5c34e8398804b 0x354c40283bf0586)) (q (w 0x1d9c003800b0ce6 0x23ac5a588b1001a 0x3400585cf008e 0x944138c55108e) (w 0x5600380151216 0x12c0aa81b90a89 0x2a8415c8e171d32 0x90409980fb01da)))) (q (q (q (w 0x209c00a88fd1c8a 0x231c0058623004a 0xd406a4015800e 0x543b180171162) (w 0x36003800b001a 0x209c48489050765 0x5600388ff0086 0x1a2415080c7069d)) (q (w 0x8640e3848d0176 0x6c41388ff0ec2 0x2c00680151162 0x845af4025800e) (w 0x3400a88b10016 0x1745af4021800e 0x5445880250042 0x56003800b001a))) (q (q (w 0x32c2cb81d118ad 0x342e18dad1162 0x1c47e88ff000e 0xb5447f4021802a) (w 0x2422012c007002a 0x117c0224033812e 0x22c400d88270066 0x23f4010890b004a)) (q (w 0x1c48288ff002a 0x19144844015801a 0x23ac01e802f1202 0x3400a85cf008e) (w 0x148a010c0070016 0xe8c127806f1b66 0x54006800b0ebe 0xca012c0070042))))) (q (q (q (q (w 0x524413402f800e 0x3245b585228067 0x94485802f0066 0x1c0108015001a) (w 0x160402e8b80804b 0x76401088fd0266 0x209c0ff8847100a 0x6c173876701ba)) (q (w 0x5401288b10652 0x34003800b1212 0x4fc0c1828c802b 0x81c10e83530a52) (w 0xbbc1938333070e 0x2cc22a81c9022a 0x12445882ef022a 0x3400a803511fe))) (q (q (w 0x13c003800b0e1a 0x22c404388c7120a 0xd447f8049160a 0x54347809d1216) (w 0x1c005870d001a 0xefc0c58ff48043 0x23fc01082d4804b 0x3dfc4b4402f800e)) (q (w 0xf1c283834306fa 0xec43285770276 0xbc23b8763009a 0x5401088fd0e1a) (w 0xbe003800b001a 0x138c47f8c190159 0x19a43cd8017038a 0xb9c1678765104e)))) (q (q (q (w 0x23f401788b10036 0x2c00680150042 0x28c7ae4007800e 0x2e0038fe5156e) (w 0x1c0058e9f1239 0x3632780068017 0x192c4968079013d 0xac400688bf096e)) (q (w 0x56005800701ca 0x250200bc0f505e5 0x24d449c84b7037e 0x1c00a800d11c6) (w 0x584491400b8016 0x1d9c1c5400b8016 0x19040034015819a 0x24dc1e38f0a8043))) (q (q (w 0x22e469f884f02a6 0xf4a00ac935002a 0x4ac36e402f9afa 0x1d9c1ca803383ee) (w 0x9c401788b9006e 0x8400a882f01fe 0x5600580070dea 0x2c00a86410b91)) (q (w 0x1c5c810400b800e 0x22543d2401586f6 0xbe00280170ef2 0x94201bc0bb06ad) (w 0xf1c11b896b0646 0xe61848139156e 0x250445f8037096d 0x1c37a8c370072))))))) (q (q (q (q (q (q (w 0x3449c88e30016 0x3a0c1e68a2e806f 0x365c09c8017005e 0x1c1848c37002a) (w 0xdc2c9893911c6 0xc2017c00d1246 0xc63b381fd045a 0xfc382838d11f1)) (q (w 0x1c3459881670022 0x22fc00e80388023 0x1bd42b180310c02 0x3449c88e30b9e) (w 0x76005802f000e 0x35f445f8ebf0065 0x25bc71c885504e2 0x444a0801d106a))) (q (q (w 0x1bd401785d9001a 0x12da005c00b000e 0x248c3288b290e3a 0x3448b80010a02) (w 0x152005c0070016 0x46047866b010a 0xb8c1e583cd0f49 0x1c8c1b58bd6803b)) (q (w 0x6943f381910d36 0x26c00785cf01ae 0x1c8456b8012801f 0x2dcc5eb402f8dc6) (w 0x26c00783af0d3a 0x45c42f85cf0102 0x3e2b18361005e 0x24d2017c8a51025)))) (q (q (q (w 0x7b400840318c82 0x329c1658d7b1666 0x2d242b2844b0456 0xc445f8923022a) (w 0x46003800b001a 0x1804653842f0595 0x1594225822b0502 0x179c2dd84e31692)) (q (w 0x21542ca81e31966 0x22fc49180310022 0x22fc0c38007001a 0xa008c00d1272) (w 0x1c00880038ca2 0x3c0174011801a 0x173c2b1860103e2 0x2c00680110062))) (q (q (w 0xf44a083e5000e 0x44006800b0062 0x24e445f8187000e 0x1c0068003001a) (w 0xcdc24b87c08007 0x1294207842b0b82 0x107c40e8a1d004e 0xe9c302819d07ae)) (q (w 0x19245948593126a 0x39449186410ca2 0x245c00085010a3a 0x2c001800d1272) (w 0x193c4844003800e 0xd6a001c003000e 0x83447d400b8822 0x1c32880031606))))) (q (q (q (q (w 0x29f4106892e801b 0x3e00386490006 0x3c6d78285126d 0x2fdc0038641001a) (w 0x4a008c0030d4a 0x704119402f8c76 0x7440328c3520da 0x40b436040319a1e)) (q (w 0x162019c5931ac2 0xc35285010022 0x102008c3bf078e 0xc241088017186e) (w 0x1dec18e8130806f 0x2a8401b825d0ca2 0x5400b82111d06 0x3aac0028c370612))) (q (q (w 0x5637a87270b26 0x5e2c987b9209d 0x3584360802710cd 0x10aa01bc593030a) (w 0x1ef40e583d720da 0x24400e87b10826 0x1c9c2c98eab079a 0xdc00a835d0dea)) (q (w 0x7637a86510c92 0x1ec43f28103002d 0x8c12e40178eee 0x7c02f40238052) (w 0x5c11b80230a72 0x3aac01b835d003a 0x5437a87270b26 0xb200bc6490ca2)))) (q (q (q (w 0x20bc4278765074a 0x2e5c466401d9172 0x74347801f9cfa 0xd143b9823501e6) (w 0x1eec01880910272 0x1b2407484af0856 0x1cbc0c28d610d82 0x164c75580050006)) (q (w 0x194432086f50e4e 0x7a011c0070c92 0x741a2868f046a 0x3aac00180310122) (w 0x190437a87270b26 0x413c36280e9000e 0x164c011838f0536 0x6140138d60803b))) (q (q (w 0x413c01381ba803f 0x5c00e801f0536 0x1c00186a5002a 0x442c983c70dea) (w 0x5666c80588023 0xc35283c70022 0x243478280ce8023 0x246c1888daf0876)) (q (w 0x1944324891d11de 0x5e00180070c82 0xaf485940118022 0x142c3b1868f1cbe) (w 0x1b84390802e803b 0x1d5453e8b030da2 0x1c38785cf006a 0x7e00182390ec6)))))) (q (q (q (q (q (w 0x7c2e4801d11d9 0xc00386410ca2 0xefc0088001003b 0x6c095882e8023) (w 0x368c125401f9172 0xc2410840239cfa 0x26440b781ac804f 0xa62e7870f0ec6)) (q (w 0xc0068daf001d 0x36bc00488fa801b 0x3e6bd80168013 0xdc444b8b65126d) (w 0x28bc12a8a2313a2 0x24c45818a7d0dea 0x66c417402d8c82 0x285c00d8937005f))) (q (q (w 0x2c0c49888b9005a 0x4400186a514fa 0x1c00280170c82 0x38ec1ad4031801e) (w 0x22dc22586d3112e 0x18b451189d1119a 0x95473e89211ab2 0x443528a2f046a)) (q (w 0x1bd400386490c82 0xc4347870d001e 0x19dc01540378006 0x1a3c6d7831b115e) (w 0x1f1400d882c8057 0xc29d802b116e 0xae00386490ca2 0xc401b8039802a)))) (q (q (q (w 0xc3528017001e 0xc642f836c801f 0x54409883e1003d 0x24dc018882f1f42) (w 0x2c4401481c50b0e 0x173c0918561045a 0x1a942e48a7d1606 0x1d8c32886410022)) (q (w 0x4600780070006 0xd400fc023121d 0x3c000801d0022 0x3e00180070c92) (w 0x179c83084e50fd1 0x1f9401983d920da 0x1ea43bb87ab0fa2 0x1bd4687859317d2))) (q (q (w 0x27434b84c88023 0x2a8200ec70f2086 0x6c01740298122 0x1400186a51172) (w 0x410c7e1801c800b 0x7628089371222 0x2f9c16f82d30021 0xb2008c6f50b26)) (q (w 0x1c3c00285d3168a 0x334484380130e42 0x7400888b90eca 0x1924498825b14fa) (w 0xb4432086a50dea 0x1c5818003001e 0x24c400e8011002a 0x192412d8a7d002e))))) (q (q (q (q (w 0xc35280070c82 0x1aea002c00f0dea 0x94433d83d91be6 0xec41df85bb0026) (w 0x38cc106809d0fa6 0x1a3c38682d10eba 0x2a004c009125e 0xaa005c623003e)) (q (w 0x3400483bf145e 0x1bd400185010016 0x9643248651000a 0x28ba004c007001e) (w 0x3aac00880390052 0x1a9400487270b26 0x192400286f50006 0x5c003800f04b2))) (q (q (w 0xd400e8926800b 0xc320864904b6 0x3c00380050dea 0xd6c13382788013) (w 0x1400180010012 0x11dc1ce4009800e 0x33c2005c7630d1e 0x161c1f8400d8cf2)) (q (w 0x48c5888cf11f42 0xd440688f31992 0xb442e786410ca2 0x2400280030ec6) (w 0x26007800705be 0x1444320906b0b91 0x1c16f80090222 0x1400782d10006)))) (q (q (q (w 0x173c0058a028013 0x2401a80588017 0x1400080030d4a 0x22e40068a028023) (w 0x443208a7d1606 0x1d8c00480590b9e 0x3c16880050002 0x600186a5000e)) (q (w 0xb52002c5650171 0xc32489011b5e 0x1904481865111d6 0x4a004c001000e) (w 0x1a3c3b1847711ca 0x3400488fe801b 0x23ac480893b088e 0x190432886491206))) (q (q (w 0x260008003000e 0x3600080211205 0xec42ea886d0025 0x2332007c7650d1e) (w 0x3c3ab80050046 0x343478765000e 0x400488b10006 0x2ffc4d588ea800b)) (q (w 0x3c3b286ef0dc2 0x22c400688ff000e 0x1441380030012 0x131c4db40058002) (w 0x320c2eb84d70572 0x16ec09d896d00e6 0x1c4c39080271512 0x2fe472c890b0b76)))))))) (q (q (q (w 0x6c37b81a3041a 0x22c43b288c7120a 0x1a3c47f80070012 0x1447e8003001a) (w 0x9447e400f8002 0x1512008c001000a 0x16ec3708d3915ee 0x4cc0088bf91cb2)) (q (w 0x22c43b2800f104e 0x34347870d0012 0x400288fd0006 0x68c51c8b6c800b) (w 0x3e45889e70036 0x101c1d28cb5108d 0x4400c89508023 0x4cc10a8155038a))) (q (q (w 0x2414007882700ea 0x242c2ec8765118e 0x23f423b868f0652 0x2cd400580571202) (w 0xc00681bd11d6 0x400488b1000a 0xe 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h27 h28 h44 h52 h60 h64 h81 h91 h106 h127 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3905,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z824 u79 79),Z1653,Z2487⟩,⟨⟨Z178,Z4024,Z178,Z178⟩,(R u85 Z1060 85),(R Z1868 u116 116),Z2796⟩,⟨⟨Z476,(R Z4116 u106 106),Z476,Z476⟩,Z1229,Z2048,(R u57 Z2955 57)⟩,⟨(R Z643 u5 5),Z1512,(R u101 Z2320 101),Z3328⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3926,(R u1 Z38 1),(R u1 Z38 1)⟩,Z922,Z1723,(R Z2593 u116 116)⟩,⟨⟨Z288,Z4043,Z288,Z288⟩,(R u85 Z1106 85),(R u101 Z1901 101),(R u127 Z2852 127)⟩,⟨⟨Z512,Z4136,Z512,Z512⟩,(R (R Z1310 u28 28) u154 154),(R u57 Z2074 57),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z705,Z1536,Z2354,Z3517⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3947,(R u1 Z90 1),(R u1 Z90 1)⟩,Z959,Z1785,(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨(R Z379 u136 136),Z4077,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u85 Z1158 85),(R u101 Z1940 101),(R u57 Z2915 57)⟩,⟨⟨Z547,Z4163,Z547,Z547⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3208⟩,⟨(R (R u15 Z745 15) u143 143),(R u27 Z1554 27),Z2387,Z3641⟩⟩,⟨⟨⟨Z141,Z3990,Z141,Z141⟩,Z1017,(R u52 Z1821 52),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z447 65),Z4094,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1200,Z2009,(R u121 Z2939 121)⟩,⟨Z597,(R u21 Z1456 21),Z2254,(R u127 Z3294 127)⟩,⟨Z792,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3909,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 (R u1 Z842 1) 21),Z1657,Z2541⟩,⟨⟨Z182,Z4028,Z182,Z182⟩,(R u85 Z1068 85),(R u37 Z1875 37),Z2802⟩,⟨⟨Z480,(R Z4120 u106 106),Z480,Z480⟩,(R u57 (R u27 Z1239 27) 57),Z2052,(R u121 Z2981 121)⟩,⟨(R (R Z665 u69 69) u79 79),Z1516,Z2330,Z3384⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3930,(R u1 Z45 1),(R u1 Z45 1)⟩,Z926,Z1732,Z2639⟩,⟨⟨Z293,Z4048,Z293,Z293⟩,(R u85 Z1110 85),(R u37 Z1907 37),(R u52 Z2872 52)⟩,⟨⟨(R u15 Z517 15),Z4142,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1314 u28 28) u154 154),(R u121 Z2106 121),Z3168⟩,⟨Z720,Z1540,Z2369,Z3524⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3951,(R u1 Z103 1),(R u1 Z103 1)⟩,Z981,Z1798,(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z402,(R Z4082 u106 106),Z402,Z402⟩,(R u85 Z1168 85),(R u37 Z1959 37),(R u57 Z2925 57)⟩,⟨(R (R Z564 u79 79) u91 91),(R (R (R u27 Z1367 27) u59 59) u155 155),Z2201,(R u127 Z3247 127)⟩,⟨(R u15 Z780 15),(R u15 Z1561 15),Z2409,Z3661⟩⟩,⟨⟨⟨Z152,Z3999,Z152,Z152⟩,Z1027,(R (R Z1840 u44 44) u164 164),Z2767⟩,⟨⟨Z459,Z4100,Z459,Z459⟩,Z1215,Z2022,(R u121 Z2943 121)⟩,⟨Z602,(R u85 Z1484 85),(R (R Z2270 u106 106) u124 124),Z3304⟩,⟨Z796,Z1635,Z2463,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3913,(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,(R u37 (R u1 Z1672 1) 37),(R Z2566 u178 178)⟩,⟨⟨Z186,Z4035,Z186,Z186⟩,(R u21 Z1077 21),(R u101 Z1889 101),Z2838⟩,⟨⟨Z491,Z4126,Z491,Z491⟩,(R u57 (R u27 Z1251 27) 57),Z2057,(R u121 Z3039 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1521,Z2340,Z3447⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3934,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z932 u81 81),Z1754,(R Z2644 u116 116)⟩,⟨⟨Z300,(R Z4068 u106 106),Z300,Z300⟩,Z1129,(R u101 Z1932 101),Z2899⟩,⟨⟨Z521,Z4148,Z521,Z521⟩,Z1331,(R (R Z2138 u44 44) u170 170),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u15 Z725 15),Z1544,(R Z2376 u106 106),Z3598⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3955,(R u65 Z118 65),(R u65 Z118 65)⟩,Z990,Z1808,(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨(R u1 Z408 1),Z4086,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,(R u101 Z1986 101),(R u121 Z2931 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1437,Z2206,(R u127 Z3258 127)⟩,⟨(R u15 Z784 15),(R u127 Z1588 127),(R u127 Z2416 127),Z3670⟩⟩,⟨⟨⟨Z159,Z4009,Z159,Z159⟩,(R Z1038 u116 116),Z1849,Z2776⟩,⟨⟨Z465,Z4106,Z465,Z465⟩,Z1220,Z2029,(R u60 (R u57 Z2947 57) 60)⟩,⟨Z609,Z1500,(R u37 Z2278 37),(R Z3316 u124 124)⟩,⟨Z816,Z1640,Z2476,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3920,(R u65 Z32 65),(R u65 Z32 65)⟩,Z903,(R u101 (R u65 Z1698 65) 101),(R Z2589 u116 116)⟩,⟨⟨Z247,(R Z4039 u106 106),Z247,Z247⟩,(R u21 Z1083 21),(R u101 Z1894 101),Z2842⟩,⟨⟨Z502,Z4131,Z502,Z502⟩,(R (R Z1282 u81 81) u91 91),Z2061,(R Z3129 u63 63)⟩,⟨Z698,Z1529,Z2344,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3941,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u27 Z944 27),(R Z1763 u106 106),(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4072,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1140 21),(R u101 Z1936 101),(R Z2908 u116 116)⟩,⟨⟨(R u27 (R u15 Z529 15) 27),Z4154,(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,Z1338,(R (R Z2143 u44 44) u170 170),Z3204⟩,⟨(R u15 Z734 15),Z1548,(R Z2381 u106 106),Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3981,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u52 Z996 52),Z1814,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z434 65),Z4090,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1193,(R u101 Z1996 101),(R u121 Z2935 121)⟩,⟨Z592,(R (R Z1445 u91 91) u124 124),Z2219,(R u127 Z3262 127)⟩,⟨Z788,Z1620,Z2435,Z3743⟩⟩,⟨⟨⟨Z172,Z4020,Z172,Z172⟩,(R u21 Z1046 21),Z1859,Z2792⟩,⟨⟨Z472,Z4110,Z472,Z472⟩,Z1225,Z2043,(R u57 Z2951 57)⟩,⟨Z615,Z1506,(R u101 Z2307 101),Z3321⟩,⟨Z820,Z1648,Z2483,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3906,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z825 u79 79),Z1654,Z2511⟩,⟨⟨Z179,Z4025,Z179,Z179⟩,(R u85 Z1062 85),(R Z1869 u116 116),Z2797⟩,⟨⟨Z477,(R Z4117 u106 106),Z477,Z477⟩,Z1230,Z2049,(R u57 Z2956 57)⟩,⟨Z650,Z1513,(R u101 Z2322 101),Z3351⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3927,(R u1 Z39 1),(R u1 Z39 1)⟩,Z923,Z1726,Z2594⟩,⟨⟨Z289,Z4044,Z289,Z289⟩,(R u85 Z1107 85),(R u101 (R Z1904 u69 69) 101),Z2855⟩,⟨⟨(R u15 Z513 15),Z4137,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1311 u28 28) u154 154),(R u57 Z2076 57),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z710,Z1537,Z2358,Z3519⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3948,(R u1 Z91 1),(R u1 Z91 1)⟩,Z968,Z1788,(R u60 (R u52 Z2658 52) 60)⟩,⟨⟨Z399,Z4079,Z399,Z399⟩,(R u85 Z1159 85),(R u101 Z1941 101),(R u57 Z2917 57)⟩,⟨(R (R Z559 u79 79) u91 91),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3209⟩,⟨(R (R u15 Z748 15) u143 143),(R u15 Z1556 15),(R u15 Z2389 15),Z3645⟩⟩,⟨⟨⟨Z146,Z3993,Z146,Z146⟩,Z1020,Z1822,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z449 65),Z4095,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1202,Z2011,(R u121 Z2940 121)⟩,⟨Z598,(R u85 Z1475 85),Z2256,(R u127 Z3298 127)⟩,⟨Z793,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2459 u64 64) u176 176),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3910,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 (R u1 Z847 1) 21),Z1658,(R u52 Z2553 52)⟩,⟨⟨Z183,Z4029,Z183,Z183⟩,(R u85 Z1073 85),(R u37 Z1878 37),Z2803⟩,⟨⟨Z481,(R Z4122 u106 106),Z481,Z481⟩,(R u57 Z1242 57),Z2054,(R (R Z2998 u106 106) u124 124)⟩,⟨(R (R Z666 u69 69) u79 79),Z1518,Z2332,Z3412⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3931,(R u65 Z63 65),(R u65 Z63 65)⟩,Z927,Z1735,(R Z2641 u116 116)⟩,⟨⟨(R Z296 u69 69),Z4065,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1111 85),(R u37 Z1908 37),Z2888⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z4143,(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,Z1325,(R u121 Z2109 121),(R (R Z3179 u64 64) u190 190)⟩,⟨Z721,Z1541,Z2370,Z3525⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3952,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z983 u81 81) u91 91),Z1799,(R u52 Z2663 52)⟩,⟨⟨Z403,Z4083,Z403,Z403⟩,(R u85 Z1169 85),(R u37 Z1960 37),(R u57 Z2928 57)⟩,⟨Z565,Z1431,Z2203,(R u127 Z3255 127)⟩,⟨(R u15 Z781 15),(R u27 (R u15 Z1565 15) 27),(R u127 Z2411 127),Z3665⟩⟩,⟨⟨⟨Z155,Z4001,Z155,Z155⟩,Z1032,Z1845,Z2768⟩,⟨⟨Z460,(R Z4103 u106 106),Z460,Z460⟩,Z1216,Z2025,(R u121 Z2944 121)⟩,⟨Z604,(R u85 Z1487 85),(R (R Z2273 u106 106) u124 124),Z3305⟩,⟨Z797,Z1636,Z2472,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3914,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,(R u37 (R u1 Z1677 1) 37),Z2573⟩,⟨⟨Z187,Z4036,Z187,Z187⟩,(R u21 Z1078 21),(R u101 Z1890 101),Z2839⟩,⟨⟨Z496,Z4127,Z496,Z496⟩,(R u121 Z1268 121),Z2058,Z3105⟩,⟨Z671,Z1524,Z2341,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3935,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z934 u81 81),Z1757,(R Z2645 u116 116)⟩,⟨⟨(R Z323 u5 5),Z4069,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1130 21),(R u101 Z1933 101),Z2905⟩,⟨⟨(R u27 Z522 27),Z4149,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1335,(R (R Z2140 u44 44) u170 170),(R (R Z3184 u64 64) u190 190)⟩,⟨(R u15 Z727 15),Z1545,(R Z2377 u106 106),Z3602⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3956,(R u65 Z125 65),(R u65 Z125 65)⟩,Z992,Z1809,(R u52 Z2670 52)⟩,⟨⟨(R u1 Z414 1),Z4087,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1187,(R u101 Z1987 101),(R u121 Z2932 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1442 u91 91) u124 124),Z2214,(R u127 Z3259 127)⟩,⟨(R u15 Z785 15),(R (R Z1600 u79 79) u91 91),(R u127 Z2420 127),Z3689⟩⟩,⟨⟨⟨Z160,Z4013,Z160,Z160⟩,(R Z1039 u116 116),Z1851,Z2777⟩,⟨⟨Z466,Z4107,Z466,Z466⟩,Z1221,Z2031,(R u60 (R u57 Z2948 57) 60)⟩,⟨Z612,Z1501,(R u37 Z2287 37),Z3317⟩,⟨Z817,Z1641,Z2478,Z3870⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3922,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z906,(R u101 (R u65 Z1703 65) 101),(R Z2590 u116 116)⟩,⟨⟨Z284,Z4040,Z284,Z284⟩,(R u21 Z1085 21),(R u101 Z1895 101),(R u127 Z2849 127)⟩,⟨⟨(R Z507 u106 106),Z4133,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1288,Z2064,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z699,Z1530,Z2345,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3943,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u27 Z945 27),Z1765,(R u52 Z2651 52)⟩,⟨⟨Z359,Z4073,Z359,Z359⟩,(R u21 Z1141 21),(R u101 Z1937 101),Z2909⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z4155,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,Z1339,Z2170,Z3205⟩,⟨(R u15 Z737 15),Z1550,Z2382,Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3983,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u52 Z1002 52),Z1815,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z437 65),Z4091,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1196,(R u101 Z1997 101),(R u121 Z2936 121)⟩,⟨Z594,Z1447,Z2220,(R u127 Z3263 127)⟩,⟨Z789,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2437,Z3746⟩⟩,⟨⟨⟨Z175,Z4021,Z175,Z175⟩,(R u21 Z1050 21),(R Z1865 u116 116),Z2793⟩,⟨⟨Z473,Z4112,Z473,Z473⟩,Z1226,Z2044,(R u57 Z2952 57)⟩,⟨Z616,Z1507,(R u101 Z2310 101),Z3322⟩,⟨Z821,Z1649,Z2484,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3907 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z827 u79 79),Z1655,(R u121 Z2516 121)⟩,⟨⟨Z180,Z4026,Z180,Z180⟩,(R u85 Z1064 85),(R Z1870 u116 116),Z2798⟩,⟨⟨Z478,(R Z4118 u106 106),Z478,Z478⟩,Z1231,Z2050,(R u121 Z2977 121)⟩,⟨Z651,Z1514,Z2325,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3928,(R u1 Z43 1),(R u1 Z43 1)⟩,Z924,Z1727,(R u52 Z2604 52)⟩,⟨⟨Z290,Z4045,Z290,Z290⟩,(R u85 Z1108 85),Z1905,Z2859⟩,⟨⟨(R u27 Z515 27),Z4139,(R u27 Z515 27),(R u27 Z515 27)⟩,(R (R Z1312 u28 28) u154 154),(R u57 Z2080 57),(R u121 Z3150 121)⟩,⟨Z718,Z1538,Z2359,Z3521⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3949,(R u1 Z92 1),(R u1 Z92 1)⟩,Z969,Z1796,(R u52 Z2659 52)⟩,⟨⟨Z400,Z4080,Z400,Z400⟩,(R u85 Z1166 85),Z1957,(R u57 Z2918 57)⟩,⟨(R (R Z561 u79 79) u91 91),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3210⟩,⟨Z777,(R u27 Z1558 27),(R u15 Z2391 15),Z3649⟩⟩,⟨⟨⟨Z149,(R Z3995 u106 106),Z149,Z149⟩,Z1021,Z1825,Z2753⟩,⟨⟨(R u65 Z450 65),Z4096,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1205,Z2016,(R u121 Z2941 121)⟩,⟨Z599,(R u85 Z1481 85),Z2258,(R u127 Z3299 127)⟩,⟨Z794,Z1633,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z849 1) 21),Z1659,(R u52 Z2557 52)⟩,⟨⟨Z184,Z4030,Z184,Z184⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1882 37),Z2804⟩,⟨⟨Z486,Z4124,Z486,Z486⟩,(R u57 Z1245 57),Z2055,(R u127 (R u121 Z3036 121) 127)⟩,⟨(R (R Z668 u69 69) u79 79),Z1519,Z2333,Z3415⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3932,(R u65 Z64 65),(R u65 Z64 65)⟩,Z929,Z1750,(R Z2642 u116 116)⟩,⟨⟨(R Z297 u69 69),Z4066,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1112 85),(R u37 Z1910 37),Z2889⟩,⟨⟨(R u15 Z519 15),Z4144,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1328,Z2124,(R (R Z3180 u64 64) u190 190)⟩,⟨Z722,Z1542,Z2371,Z3545⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3953,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z988 u81 81) u91 91),Z1800,(R u60 (R u52 Z2664 52) 60)⟩,⟨⟨Z404,Z4084,Z404,Z404⟩,(R u85 Z1170 85),(R u37 Z1969 37),(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨Z566,Z1432,Z2204,(R u127 Z3256 127)⟩,⟨(R u15 Z782 15),(R u27 (R u15 Z1570 15) 27),Z2413,Z3666⟩⟩,⟨⟨⟨Z156,Z4003,Z156,Z156⟩,Z1036,Z1846,Z2770⟩,⟨⟨Z462,Z4104,Z462,Z462⟩,Z1217,Z2026,(R u121 Z2945 121)⟩,⟨Z607,(R u85 Z1490 85),(R (R Z2275 u106 106) u124 124),Z3306⟩,⟨Z814,Z1637,Z2474,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,Z898,(R u37 (R u1 Z1678 1) 37),Z2574⟩,⟨⟨Z189,Z4037,Z189,Z189⟩,(R u21 Z1080 21),(R u101 Z1891 101),(R u127 Z2840 127)⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,(R u121 Z1271 121),Z2059,(R u57 Z3111 57)⟩,⟨Z683,Z1525,Z2342,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3936,(R u65 Z68 65),(R u65 Z68 65)⟩,Z936,(R Z1759 u106 106),Z2646⟩,⟨⟨Z333,Z4070,Z333,Z333⟩,(R u21 Z1131 21),(R u101 Z1934 101),(R Z2906 u116 116)⟩,⟨⟨(R u27 (R u15 Z524 15) 27),Z4150,(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,Z1336,(R (R Z2141 u44 44) u170 170),Z3192⟩,⟨(R u15 Z730 15),Z1546,(R Z2378 u106 106),Z3603⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3957,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u52 Z993 52),Z1811,Z2700⟩,⟨⟨(R u1 Z420 1),Z4088,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1190,(R u101 Z1988 101),(R u121 Z2933 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1443 u91 91) u124 124),Z2217,(R u127 Z3260 127)⟩,⟨(R u15 Z786 15),Z1606,(R u127 Z2425 127),Z3691⟩⟩,⟨⟨⟨Z161,Z4017,Z161,Z161⟩,(R Z1040 u116 116),Z1855,Z2790⟩,⟨⟨Z469,Z4108,Z469,Z469⟩,Z1222,Z2034,(R u60 (R u57 Z2949 57) 60)⟩,⟨Z613,Z1503,(R Z2299 u173 173),Z3318⟩,⟨Z818,Z1646,Z2479,Z3895⟩⟩⟩,⟨⟨⟨⟨Z35,Z3923,Z35,Z35⟩,Z920,(R u101 (R u65 Z1704 65) 101),(R Z2591 u116 116)⟩,⟨⟨Z285,Z4041,Z285,Z285⟩,(R u85 Z1103 85),(R u101 Z1896 101),(R u127 Z2850 127)⟩,⟨⟨(R Z509 u106 106),Z4134,(R Z509 u106 106),(R Z509 u106 106)⟩,Z1305,(R u57 Z2067 57),(R u121 Z3137 121)⟩,⟨Z700,Z1532,Z2346,Z3505⟩⟩,⟨⟨⟨Z87,Z3944,Z87,Z87⟩,(R u27 Z954 27),Z1773,(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨Z363,Z4074,Z363,Z363⟩,(R u85 Z1156 85),(R u101 Z1938 101),(R Z2910 u116 116)⟩,⟨⟨(R u27 Z532 27),Z4158,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1340,Z2188,Z3206⟩,⟨(R u15 Z740 15),Z1551,Z2383,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3987,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1010 u28 28) u148 148),Z1817,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z441 65),Z4092,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1197,(R u101 Z1998 101),(R u121 Z2937 121)⟩,⟨Z595,(R u21 Z1449 21),Z2221,(R u127 Z3292 127)⟩,⟨Z790,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2444,Z3756⟩⟩,⟨⟨⟨Z176,Z4022,Z176,Z176⟩,(R u21 Z1052 21),Z1866,Z2794⟩,⟨⟨Z474,(R Z4114 u106 106),Z474,Z474⟩,Z1227,Z2045,(R u57 Z2953 57)⟩,⟨Z617,Z1510,(R u101 Z2311 101),Z3325⟩,⟨Z822,Z1650,Z2485,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3908,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z836 1) 21),Z1656,(R Z2537 u81 81)⟩,⟨⟨Z181,Z4027,Z181,Z181⟩,(R u85 Z1066 85),(R u37 Z1874 37),Z2799⟩,⟨⟨Z479,(R Z4119 u106 106),Z479,Z479⟩,Z1235,Z2051,(R u121 Z2979 121)⟩,⟨Z654,Z1515,Z2329,Z3359⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3929 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,Z925,Z1729,Z2632⟩,⟨⟨Z291,Z4046,Z291,Z291⟩,(R u85 Z1109 85),(R u37 Z1906 37),(R u52 Z2871 52)⟩,⟨⟨Z516,Z4141,Z516,Z516⟩,(R Z1313 u154 154),(R u121 Z2102 121),Z3158⟩,⟨Z719,Z1539,Z2365,Z3522⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3950 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,Z972,Z1797,(R u60 (R u52 Z2661 52) 60)⟩,⟨⟨Z401,(R Z4081 u106 106),Z401,Z401⟩,(R u85 Z1167 85),Z1958,(R u57 Z2924 57)⟩,⟨(R (R Z563 u79 79) u91 91),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2198,(R u127 Z3246 127)⟩,⟨(R u15 Z778 15),(R u27 (R u15 Z1559 15) 27),(R u15 Z2395 15),Z3651⟩⟩,⟨⟨⟨Z150,Z3997,Z150,Z150⟩,Z1026,(R u52 Z1830 52),Z2764⟩,⟨⟨Z455,Z4099,Z455,Z455⟩,Z1213,Z2019,(R u121 Z2942 121)⟩,⟨Z601,(R u85 Z1482 85),Z2267,(R u127 Z3300 127)⟩,⟨Z795,Z1634,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3912,(R u65 Z19 65),(R u65 Z19 65)⟩,Z883,(R u37 (R u1 Z1666 1) 37),Z2560⟩,⟨⟨Z185,Z4032,Z185,Z185⟩,Z1076,(R u37 (R Z1888 u5 5) 37),(R u127 Z2837 127)⟩,⟨⟨Z488,Z4125,Z488,Z488⟩,(R u57 (R u27 Z1248 27) 57),Z2056,(R u127 (R u121 Z3037 121) 127)⟩,⟨(R Z669 u69 69),Z1520,Z2335,Z3418⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3933,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z930 u81 81),Z1751,(R Z2643 u116 116)⟩,⟨⟨(R Z298 u69 69),Z4067,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1128,(R u37 Z1911 37),Z2893⟩,⟨⟨(R u27 Z520 27),Z4146,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1330,Z2135,(R (R Z3181 u64 64) u190 190)⟩,⟨Z723,Z1543,Z2375,Z3547⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3954,(R u65 Z117 65),(R u65 Z117 65)⟩,Z989,Z1801,(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨Z405,Z4085,Z405,Z405⟩,(R u85 Z1171 85),(R u101 Z1985 101),(R u121 Z2930 121)⟩,⟨(R (R Z587 u44 44) u140 140),Z1434,Z2205,(R u127 Z3257 127)⟩,⟨(R u15 Z783 15),(R u127 Z1583 127),(R u127 Z2414 127),Z3668⟩⟩,⟨⟨⟨Z158,Z4006,Z158,Z158⟩,(R Z1037 u116 116),Z1848,Z2771⟩,⟨⟨Z463,Z4105,Z463,Z463⟩,Z1219,Z2028,Z2946⟩,⟨Z608,Z1496,Z2276,Z3310⟩,⟨Z815,Z1638,Z2475,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3918,(R u65 Z27 65),(R u65 Z27 65)⟩,Z901,(R u101 (R u65 Z1692 65) 101),(R Z2588 u116 116)⟩,⟨⟨Z190,Z4038,Z190,Z190⟩,(R u21 Z1081 21),(R u101 Z1892 101),(R u127 Z2841 127)⟩,⟨⟨Z499,Z4129,Z499,Z499⟩,(R u121 Z1280 121),Z2060,(R u57 Z3112 57)⟩,⟨(R Z693 u142 142),Z1527,Z2343,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3938,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u27 Z941 27),(R Z1760 u106 106),(R u52 Z2648 52)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4071,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u21 Z1132 21),(R u101 Z1935 101),(R Z2907 u116 116)⟩,⟨⟨(R u27 Z528 27),Z4152,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1337,(R Z2142 u170 170),Z3199⟩,⟨(R u15 Z731 15),Z1547,(R Z2380 u106 106),Z3604⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3959,(R u65 Z127 65),(R u65 Z127 65)⟩,Z995,Z1813,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z429 u137 137),Z4089,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1191,(R u101 Z1995 101),(R u121 Z2934 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1444 u91 91) u124 124),Z2218,(R u127 Z3261 127)⟩,⟨(R u15 Z787 15),Z1609,(R Z2430 u79 79),Z3694⟩⟩,⟨⟨⟨Z164,Z4019,Z164,Z164⟩,(R Z1041 u116 116),Z1857,Z2791⟩,⟨⟨Z471,Z4109,Z471,Z471⟩,Z1223,Z2042,(R u60 (R u57 Z2950 57) 60)⟩,⟨Z614,Z1504,(R u101 Z2304 101),Z3319⟩,⟨Z819,Z1647,Z2482,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3925,(R u1 Z37 1),(R u1 Z37 1)⟩,Z921,Z1712,Z2592⟩,⟨⟨Z287,Z4042,Z287,Z287⟩,(R u85 Z1104 85),(R u101 Z1898 101),Z2851⟩,⟨⟨(R Z510 u106 106),Z4135,(R Z510 u106 106),(R Z510 u106 106)⟩,(R (R Z1309 u28 28) u154 154),(R u57 Z2070 57),(R u121 Z3138 121)⟩,⟨Z702,Z1533,Z2348,Z3506⟩⟩,⟨⟨⟨Z88,Z3946,Z88,Z88⟩,(R u27 Z956 27),Z1782,(R u60 (R u52 Z2655 52) 60)⟩,⟨⟨Z372,Z4075,Z372,Z372⟩,(R u85 Z1157 85),(R u101 Z1939 101),(R Z2911 u116 116)⟩,⟨⟨Z542,Z4159,Z542,Z542⟩,(R u27 Z1353 27),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3207⟩,⟨(R u15 Z743 15),Z1553,(R u15 Z2386 15),Z3639⟩⟩,⟨⟨⟨Z139,Z3989,Z139,Z139⟩,Z1016,Z1818,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z443 65),Z4093,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1199,(R u101 Z2000 101),(R u121 Z2938 121)⟩,⟨Z596,(R u21 Z1452 21),Z2222,(R u127 Z3293 127)⟩,⟨Z791,(R (R Z1630 u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3774⟩⟩,⟨⟨⟨Z177,(R Z4023 u106 106),Z177,Z177⟩,(R u21 (R Z1059 u5 5) 21),(R Z1867 u116 116),Z2795⟩,⟨⟨Z475,(R Z4115 u106 106),Z475,Z475⟩,Z1228,Z2046,(R u57 Z2954 57)⟩,⟨Z618,Z1511,(R u101 Z2317 101),Z3327⟩,⟨Z823,Z1651,Z2486,Z3904⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
