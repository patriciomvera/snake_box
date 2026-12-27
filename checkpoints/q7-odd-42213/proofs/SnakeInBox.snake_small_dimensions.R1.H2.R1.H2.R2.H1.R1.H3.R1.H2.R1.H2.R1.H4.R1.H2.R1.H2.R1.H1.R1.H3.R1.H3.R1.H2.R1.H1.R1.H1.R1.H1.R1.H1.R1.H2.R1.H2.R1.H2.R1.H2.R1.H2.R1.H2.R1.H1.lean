import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2596744 : Store4 := (node (node (node (node (node (lf 57349) (lf 828761849185206420) (lf 12913288357382577635406) (lf 3178821)) (node (lf 7674638256168252850312) (lf 5704818693) (lf 66528037642343) (lf 138549740404776)) (node (lf 99517413531813) (lf 14966989007) (lf 62129856946225) (lf 99517413531813)) (node (lf 4228259887) (lf 51682885648406) (lf 68726725247036) (lf 4228259887))) (node (node (lf 13221568645) (lf 4228358203) (lf 17114587343) (lf 3293533)) (node (lf 5704687637) (lf 118211393151111) (lf 16712081641) (lf 123159664394326)) (node (lf 6912532487) (lf 62128917192781) (lf 1007699) (lf 6912532487)) (node (lf 16040452239) (lf 136904298930389) (lf 1148555360443678910) (lf 16040452239))) (node (node (lf 13355835527) (lf 1423205656064114732) (lf 1013430876934635680) (lf 3260783)) (node (lf 2214780949) (lf 57179973910536) (lf 132507057627309) (lf 138554572243056)) (node (lf 101716168335525) (lf 1080987069898653840) (lf 1126035161941164210) (lf 101716168335525)) (node (lf 132503030833321) (lf 16846119067) (lf 3195163) (lf 132503030833321))) (node (node (lf 335881) (lf 2089151) (lf 56631493189671) (lf 1474612)) (node (lf 999903581619536014) (lf 15906513101) (lf 140203907735783) (lf 999903581619536014)) (node (lf 3288703013) (lf 50583239802900) (lf 8389615707) (lf 3288703013)) (node (lf 12148170899) (lf 123709890928845) (lf 3162411) (lf 12148170899)))) (node (node (node (lf 1106053) (lf 3422871575) (lf 123710025162959) (lf 3227975)) (node (lf 10134659219) (lf 14295801989) (lf 66527500754985) (lf 126455917625396)) (node (lf 11342749829) (lf 13893165199) (lf 508967238012370992) (lf 11342749829)) (node (lf 7449468967) (lf 122610110881991) (lf 139104999932092) (lf 7449468967))) (node (node (lf 13221798021) (lf 12819341499) (lf 53332622934096) (lf 3342687)) (node (lf 117110136283269) (lf 126457663250566) (lf 1117024664621465768) (lf 138552827412566)) (node (lf 127004935774343) (lf 62128917192721) (lf 679987) (lf 127004935774343)) (node (lf 26941055115281) (lf 136354476007636) (lf 9408965512754617893054) (lf 26941055115281))) (node (node (lf 1122313) (lf 12685058221) (lf 15906709701) (lf 3187075)) (node (lf 2147663892) (lf 1794253) (lf 1135039063399170220) (lf 2147663892)) (node (lf 8560081976655523119240) (lf 5704933395) (lf 17114783975) (lf 8560081976655523119240)) (node (lf 11879653521) (lf 68725987057755) (lf 3244321) (lf 11879653521))) (node (node (lf 1216014783430647814) (lf 12819308721) (lf 468430992672604198) (lf 1884262)) (node (lf 158336117121040) (lf 13758931085) (lf 140203907735727) (lf 158336117121040)) (node (lf 3020201997) (lf 121510599237829) (lf 17114833147) (lf 3020201997)) (node (lf 29140480991253) (lf 1008927827197329612) (lf 3309867) (lf 29140480991253)))) (node (node (node (lf 1089541) (lf 3355754518) (lf 15101321423) (lf 3260747)) (node (lf 14161240211) (lf 6912860231) (lf 7584161833) (lf 139650057355316)) (node (lf 1368103) (lf 8781650092566125265038) (lf 132507057660081) (lf 1368103)) (node (lf 11879702695) (lf 8191327264458147414166) (lf 69827243663455) (lf 11879702695))) (node (node (lf 4764803079) (lf 12819325083) (lf 123710025212121) (lf 3309923)) (node (lf 188423) (lf 4765294601) (lf 62129722466349) (lf 136354475212896)) (node (lf 1384489) (lf 132506252353741) (lf 2023635) (lf 1384489)) (node (lf 11216124826914795126800) (lf 8255152219) (lf 3227907) (lf 11216124826914795126800))) (node (node (lf 2751537159) (lf 1564735) (lf 129757943185572) (lf 116557896908816)) (node (lf 155037179535378) (lf 5436448837) (lf 62129856897071) (lf 155037179535378)) (node (lf 483373) (lf 14430150867) (lf 136904835801273) (lf 483373)) (node (lf 8855234388183685070992) (lf 68725987057741) (lf 3195173) (lf 8855234388183685070992))) (node (node (lf 113811198713999) (lf 104466222612656) (lf 131407143297191) (lf 2080894)) (node (lf 15100813457) (lf 7449747535) (lf 131407143362735) (lf 15100813457)) (node (lf 12685025453) (lf 990910679573217428) (lf 17114816699) (lf 12685025453)) (node (lf 29140413874196) (lf 69825498701915) (lf 3178813) (lf 29140413874196)))) (node (node (node (lf 2483200005) (lf 136901614280873) (lf 17114587355) (lf 3227987)) (node (lf 5704425491) (lf 56630687948871) (lf 15638257833) (lf 131955623329876)) (node (lf 6912548903) (lf 62128917192783) (lf 1085498367919390896) (lf 6912548903)) (node (lf 12819226791) (lf 9076798001593970114710) (lf 69827176546366) (lf 12819226791))) (node (node (lf 10134560903) (lf 1548349) (lf 1013431976714764496) (lf 3309933)) (node (lf 5838659591) (lf 57179973926980) (lf 16175177933) (lf 136354877866086)) (node (lf 468400752277372964) (lf 1080987069898670284) (lf 2056371) (lf 468400752277372964)) (node (lf 11879702673) (lf 6376087579) (lf 3326211) (lf 11879702673))) (node (node (lf 2751537157) (lf 1564859) (lf 1892455) (lf 131951059927056)) (node (lf 855771900466610318) (lf 7315497029) (lf 69826438291503) (lf 855771900466610318)) (node (lf 1532077) (lf 981902380739747986) (lf 1121531562716496056) (lf 1532077)) (node (lf 3557187603) (lf 12839492372788973043788) (lf 3162407) (lf 3557187603))) (node (node (lf 44533509529617) (lf 103366442483872) (lf 9076843046387410583718) (lf 123156577386536)) (node (lf 29139809902597) (lf 7449862223) (lf 1144046262788145326) (lf 29139809902597)) (node (lf 15906218149) (lf 1761367) (lf 68726792364093) (lf 15906218149)) (node (lf 103916265447573) (lf 69825364451415) (lf 3211583) (lf 103916265447573))))) (node (node (node (node (lf 155653) (lf 846776247694688404) (lf 123710025195735) (lf 3227973)) (node (lf 7674638256168252833928) (lf 1459212463857246212) (lf 7584161895) (lf 139649252048936)) (node (lf 11611218085) (lf 16040730831) (lf 508967238281003088) (lf 11611218085)) (node (lf 7449485359) (lf 47834259308566) (lf 139105067180253) (lf 7449485359))) (node (node (lf 13221601413) (lf 4094124083) (lf 1843297) (lf 3211615)) (node (lf 46732801122309) (lf 127007486173319) (lf 16175145129) (lf 126458199326806)) (node (lf 10847144907794660253702) (lf 7584096337) (lf 1007667) (lf 10847144907794660253702)) (node (lf 8781505959783715618958) (lf 123159866687700) (lf 1148555360443547838) (lf 8781505959783715618958))) (node (node (lf 11208417415) (lf 12685107381) (lf 1859683) (lf 3285391)) (node (lf 1543675913) (lf 745551) (lf 16980484301) (lf 139654083887216)) (node (lf 101716705222823) (lf 1728595) (lf 17114800375) (lf 101716705222823)) (node (lf 11879686289) (lf 9224371956933029675162) (lf 3244315) (lf 11879686289))) (node (node (lf 92918464454789) (lf 17114325179) (lf 61029808136231) (lf 1736788)) (node (lf 999903581216882830) (lf 14027432077) (lf 132507192058063) (lf 999903581216882830)) (node (lf 4094042157) (lf 46734747664404) (lf 8389615675) (lf 4094042157)) (node (lf 12550824083) (lf 139103322218709) (lf 3195179) (lf 12550824083)))) (node (node (node (lf 1204357) (lf 4228177943) (lf 140202833862871) (lf 3162443)) (node (lf 10403094675) (lf 116561924366468) (lf 7047274537) (lf 131953475846196)) (node (lf 12148121765) (lf 16040845519) (lf 508966138500743216) (lf 12148121765)) (node (lf 4228243471) (lf 119311441649815) (lf 1139548160517701820) (lf 4228243471))) (node (node (lf 1105927) (lf 12685107379) (lf 53332622934048) (lf 3162467)) (node (lf 1237015) (lf 126458200121478) (lf 1941613) (lf 139652339056726)) (node (lf 127005338427527) (lf 132506252353743) (lf 67076786634802) (lf 127005338427527)) (node (lf 62125695672361) (lf 1794139) (lf 3162371) (lf 62125695672361))) (node (node (lf 1140924423) (lf 16980091061) (lf 15906709669) (lf 3219847)) (node (lf 1476558856) (lf 1794255) (lf 1957999) (lf 1476558856)) (node (lf 8560118005452542083208) (lf 6107619411) (lf 17114783959) (lf 8560118005452542083208)) (node (lf 16174686377) (lf 68725718605909) (lf 3293473) (lf 16174686377))) (node (node (lf 9731956871) (lf 12819308705) (lf 495453140528185382) (lf 1966192)) (node (lf 1319057) (lf 15906611405) (lf 132507191861423) (lf 1319057)) (node (lf 7315234853) (lf 119311307415701) (lf 16980599003) (lf 7315234853)) (node (lf 33538661720085) (lf 1135030266232520908) (lf 3326251) (lf 33538661720085)))) (node (node (node (lf 1409359877) (lf 4161060886) (lf 17114603743) (lf 3293515)) (node (lf 7748434236364146507923) (lf 6912925767) (lf 8121032745) (lf 117661971955796)) (node (lf 3154452519) (lf 1712209) (lf 1085498367919587536) (lf 3154452519)) (node (lf 12819243183) (lf 9076798002144061571222) (lf 69827243532351) (lf 12819243183))) (node (node (lf 2617434119) (lf 12550824091) (lf 123710025179297) (lf 3342691)) (node (lf 5838659591) (lf 5436399625) (lf 1639371844329504812) (lf 138553498501216)) (node (lf 26940786663461) (lf 123709085556881) (lf 2023603) (lf 26940786663461)) (node (lf 11879702697) (lf 6241869851) (lf 3252619) (lf 11879702697))) (node (node (lf 1140924421) (lf 8523341883) (lf 127558517031076) (lf 117657408552976)) (node (lf 155037179789339) (lf 6241787981) (lf 69826572574799) (lf 155037179789339)) (node (lf 483375) (lf 14698586323) (lf 136905708339416) (lf 483375)) (node (lf 1466419) (lf 68725718556749) (lf 3227941) (lf 1466419))) (node (node (lf 113811198697607) (lf 104466222612640) (lf 9076870068535266394310) (lf 98967321215016)) (node (lf 1351717) (lf 6375989319) (lf 140203773255855) (lf 1351717)) (node (lf 15906250925) (lf 972894631594852500) (lf 16846119099) (lf 15906250925)) (node (lf 32988905898004) (lf 53332690001999) (lf 3244349) (lf 32988905898004)))) (node (node (node (lf 4630683653) (lf 16711622825) (lf 140202699579599) (lf 3277139)) (node (lf 46732801122323) (lf 56630687883271) (lf 136905372803303) (lf 136353669906516)) (node (lf 56627600613383) (lf 6510223437) (lf 1085498367650955440) (lf 56627600613383)) (node (lf 11745419407) (lf 123709622509781) (lf 69827176415294) (lf 11745419407))) (node (node (lf 11208302727) (lf 68723570860085) (lf 1013431976714764448) (lf 3342701)) (node (lf 14429642899) (lf 43985163288584) (lf 16175177901) (lf 138553901154406)) (node (lf 468396903785332744) (lf 1008921229322190992) (lf 1859795) (lf 468396903785332744)) (node (lf 16174686383) (lf 14967087323) (lf 3350935) (lf 16174686383))) (node (node (lf 2751602697) (lf 17114325179) (lf 57731273482279) (lf 136349106503696)) (node (lf 999887088542466190) (lf 7315628109) (lf 13503521126143398363182) (lf 999887088542466190)) (node (lf 1532079) (lf 1744981) (lf 136904768684216) (lf 1532079)) (node (lf 483379) (lf 123709890978005) (lf 3211559) (lf 483379))) (node (node (lf 2951695233922430500872) (lf 1613893) (lf 9076870068535266164902) (lf 126455112319016)) (node (lf 29140078338053) (lf 7449731087) (lf 1144045712428351662) (lf 29140078338053)) (node (lf 15906349229) (lf 52232641470535) (lf 68727664902236) (lf 15906349229)) (node (lf 101716973625493) (lf 69825364418639) (lf 3277119) (lf 101716973625493))))) (node (node (node (node (lf 155655) (lf 846777897163456660) (lf 140202833862875) (lf 3293509)) (node (lf 1543675923) (lf 14295867589) (lf 62129454243881) (lf 116560312827956)) (node (lf 99517145063557) (lf 14966972615) (lf 508967238281003056) (lf 99517145063557)) (node (lf 4228243495) (lf 51682885550102) (lf 139105000063196) (lf 4228243495))) (node (node (lf 11074183301) (lf 8254890043) (lf 53332690051105) (lf 3244383)) (node (lf 10182981059645083369476) (lf 127008023044231) (lf 16712016041) (lf 131955757547606)) (node (lf 96218610196615) (lf 6510223377) (lf 811091) (lf 96218610196615)) (node (lf 1450033) (lf 136354006221012) (lf 1148555359906676926) (lf 1450033))) (node (node (lf 13355901063) (lf 16980091067) (lf 23757373539) (lf 3342703)) (node (lf 2214780937) (lf 181425459019852) (lf 16980484269) (lf 139654620758136)) (node (lf 6789194545579406164104) (lf 5839167571) (lf 16712130791) (lf 6789194545579406164104)) (node (lf 16174686381) (lf 1810525) (lf 3277083) (lf 16174686381))) (node (node (lf 95117487743109) (lf 17114325167) (lf 495453140528414790) (lf 1753174)) (node (lf 1318945) (lf 14832738501) (lf 132507192058031) (lf 1318945)) (node (lf 7315267629) (lf 50583239688212) (lf 8523833435) (lf 7315267629)) (node (lf 102266662445202) (lf 139103322218701) (lf 3244331) (lf 102266662445202)))) (node (node (node (lf 1204359) (lf 4161159206) (lf 15101321431) (lf 3195211)) (node (lf 10403111059) (lf 1630279) (lf 8121098345) (lf 136351522422836)) (node (lf 12148056197) (lf 14966972559) (lf 132507192107185) (lf 12148056197)) (node (lf 7449600047) (lf 118211661586583) (lf 139104060407996) (lf 7449600047))) (node (node (lf 1543577607) (lf 16845873339) (lf 53332622835744) (lf 3195235)) (node (lf 188435) (lf 5436399685) (lf 68727060930637) (lf 126458870415456)) (node (lf 95668787273862) (lf 123709085573265) (lf 2056439) (lf 95668787273862)) (node (lf 62125695639569) (lf 6376104027) (lf 3187075) (lf 62125695639569))) (node (node (lf 2751537159) (lf 16980091053) (lf 15906414757) (lf 1179664)) (node (lf 2147663880) (lf 14631420108) (lf 69826572574823) (lf 2147663880)) (node (lf 8560118009301034107016) (lf 5839151123) (lf 16577781975) (lf 8560118009301034107016)) (node (lf 132503030800529) (lf 53332555767885) (lf 3326241) (lf 132503030800529))) (node (node (lf 11745239183) (lf 12685090977) (lf 128108608413863) (lf 2031736)) (node (lf 15100813457) (lf 1695823) (lf 140203773452495) (lf 15100813457)) (node (lf 7315365933) (lf 121510330671253) (lf 16980598971) (lf 7315365933)) (node (lf 32988906012708) (lf 1826911) (lf 3178801) (lf 32988906012708)))) (node (node (node (lf 2483101701) (lf 12416622761) (lf 140202699612375) (lf 3342667)) (node (lf 1220629) (lf 5839052807) (lf 16175145191) (lf 123159530176596)) (node (lf 56628003282983) (lf 6510223439) (lf 1085498367919587504) (lf 56628003282983)) (node (lf 11879702671) (lf 9076770979996205891734) (lf 69826438225983) (lf 11879702671))) (node (node (lf 4764917767) (lf 16845856923) (lf 123709890961617) (lf 3178861)) (node (lf 712727) (lf 7047012361) (lf 1639378441399271468) (lf 139653010145376)) (node (lf 22542605918217) (lf 132505178579089) (lf 2056419) (lf 22542605918217)) (node (lf 97318524493969) (lf 6376087635) (lf 3260675) (lf 97318524493969))) (node (node (lf 2751537157) (lf 8523341871) (lf 129757540286628) (lf 123154966773776)) (node (lf 12550627475) (lf 7315529805) (lf 69826572574767) (lf 12550627475)) (node (lf 163831125229612) (lf 14698602707) (lf 136905708339384) (lf 163831125229612)) (node (lf 434227) (lf 12839366271999406669900) (lf 3309861) (lf 434227))) (node (node (lf 13892968591) (lf 104466222547104) (lf 9076870068535266394278) (lf 116559507521576)) (node (lf 29140078370853) (lf 7449731143) (lf 1144046262788341966) (lf 29140078370853)) (node (lf 12684992677) (lf 990909030104334484) (lf 1144052860663316666) (lf 12684992677)) (node (lf 101716973740197) (lf 69825498701911) (lf 3277117) (lf 101716973740197)))) (node (node (node (lf 4630814725) (lf 136351858458792) (lf 14967038159) (lf 3178845)) (node (lf 3556941829) (lf 12027736550504854511622) (lf 132506789404841) (lf 138552693194836)) (node (lf 3154436103) (lf 7583965261) (lf 1085497268139327664) (lf 3154436103)) (node (lf 16040452263) (lf 136903762043093) (lf 69826371108926) (lf 16040452263))) (node (node (lf 13355786375) (lf 68723570810925) (lf 1013431976714698912) (lf 3211631)) (node (lf 14429642887) (lf 57179302821896) (lf 139104396091597) (lf 139653412798566)) (node (lf 468400752277372936) (lf 1080978823360118928) (lf 1859763) (lf 468400752277372936)) (node (lf 11879686313) (lf 14967070931) (lf 3211535) (lf 11879686313))) (node (node (lf 139273) (lf 1564847) (lf 57731273252903) (lf 139647641436176)) (node (lf 999903581619568790) (lf 14027432133) (lf 13503584177088541343790) (lf 999903581619568790)) (node (lf 12483674284) (lf 51132995510293) (lf 2056315) (lf 12483674284)) (node (lf 417811) (lf 139103322218715) (lf 3309863) (lf 417811))) (node (node (lf 6493974569610265067656) (lf 5704884293) (lf 9076870067985174806694) (lf 131952670539816)) (node (lf 1315075283132653572) (lf 4058707078566841466894) (lf 1974385) (lf 1315075283132653572)) (node (lf 8707709976289488437388) (lf 52232641372183) (lf 68727664902204) (lf 8707709976289488437388)) (node (lf 846777897163571364) (lf 12913153249393756520526) (lf 3309887) (lf 846777897163571364))))) (node (node (node (node (lf 141838207991812) (lf 4228276263) (lf 15101321435) (lf 3342661)) (node (lf 3025491222364862709779) (lf 13758931077) (lf 8121032807) (lf 123157382692916)) (node (lf 12148088997) (lf 16040714439) (lf 4169459615997977296944) (lf 12148088997)) (node (lf 3154436111) (lf 119311441748167) (lf 139105000063164) (lf 3154436111))) (node (node (lf 13221666949) (lf 4501284810151336230938) (lf 53332555735073) (lf 3318163)) (node (lf 117110136283283) (lf 117661570228358) (lf 136905372803241) (lf 136353804124246)) (node (lf 127005338443943) (lf 7583965201) (lf 811059) (lf 127005338443943)) (node (lf 62125695688745) (lf 136354476007638) (lf 1148553160883421374) (lf 62125695688745))) (node (node (lf 13356032135) (lf 139100906021045) (lf 1892579) (lf 3252619)) (node (lf 2214764553) (lf 1695949) (lf 15906480301) (lf 139654889193596)) (node (lf 8560118009301034123428) (lf 6107603027) (lf 16712130775) (lf 8560118009301034123428)) (node (lf 132503030833297) (lf 53332555817045) (lf 3211553) (lf 132503030833297))) (node (node (lf 112161729912964) (lf 12819341497) (lf 495453140528414758) (lf 1835104)) (node (lf 6509830161) (lf 15906480325) (lf 140203907735759) (lf 6509830161)) (node (lf 4094009381) (lf 119311307530437) (lf 8523833403) (lf 4094009381)) (node (lf 1482805) (lf 139103053717709) (lf 3260715) (lf 1482805)))) (node (node (node (lf 9798992004) (lf 4161159190) (lf 140202833862863) (lf 3244363)) (node (lf 12013756563) (lf 5839118407) (lf 66528037642281) (lf 138550545711156)) (node (lf 810742502202318980) (lf 16040714383) (lf 132507191877809) (lf 810742502202318980)) (node (lf 4058562945784431820814) (lf 9076798002144061571270) (lf 2089087) (lf 4058562945784431820814))) (node (node (lf 2617319431) (lf 12819325107) (lf 53332488618016) (lf 3228003)) (node (lf 5838659603) (lf 7047012421) (lf 68727060930605) (lf 131956428636256)) (node (lf 126455515504774) (lf 132505178595473) (lf 2023651) (lf 126455515504774)) (node (lf 11215841098488869093392) (lf 6241869907) (lf 3195139) (lf 11215841098488869093392))) (node (node (lf 73735) (lf 139100905971885) (lf 129757943185604) (lf 92368640737296)) (node (lf 2147647496) (lf 1679437) (lf 62129856897103) (lf 2147647496)) (node (lf 385069) (lf 12470404365078758055954) (lf 2039929) (lf 385069)) (node (lf 16174686353) (lf 68725987057749) (lf 3178789) (lf 16174686353))) (node (node (lf 13892722831) (lf 855787295642878112) (lf 127008828350631) (lf 2064508)) (node (lf 1843361) (lf 6376005711) (lf 140203773452463) (lf 1843361)) (node (lf 11879686309) (lf 990910679573217476) (lf 17114816731) (lf 11879686309)) (node (lf 32988906012692) (lf 53332690034775) (lf 3211569) (lf 32988906012692)))) (node (node (node (lf 4630585349) (lf 16711622837) (lf 14967070935) (lf 3162451)) (node (lf 3556941843) (lf 6912794631) (lf 16712016103) (lf 126458065109076)) (node (lf 2751782919) (lf 7583965263) (lf 8892402629997261095088) (lf 2751782919)) (node (lf 16040468655) (lf 9076798002144061472918) (lf 69827176546398) (lf 16040468655))) (node (node (lf 4765048839) (lf 9224227824150620029082) (lf 123709890961569) (lf 3244397)) (node (lf 5838659603) (lf 5436383241) (lf 16980517101) (lf 131956831289446)) (node (lf 57727112241189) (lf 132506252353681) (lf 2056403) (lf 57727112241189)) (node (lf 132503030849705) (lf 8255168603) (lf 3293443) (lf 132503030849705))) (node (node (lf 73733) (lf 1432213954964701230) (lf 129757942939812) (lf 126453501706256)) (node (lf 119859250946194) (lf 6241755205) (lf 69826438291535) (lf 119859250946194)) (node (lf 1433773) (lf 14430134419) (lf 136905708208312) (lf 1433773)) (node (lf 3959857203) (lf 12839492374438441861196) (lf 3326245) (lf 3959857203))) (node (node (lf 927837190414786694) (lf 104465954111648) (lf 8781695141208057757862) (lf 117659019165736)) (node (lf 24741763391493) (lf 5302181903) (lf 1080995317645164718) (lf 24741763391493)) (node (lf 11611185293) (lf 990910679573102740) (lf 2072701) (lf 11611185293)) (node (lf 103916265447589) (lf 69825498701903) (lf 3309885) (lf 103916265447589)))) (node (node (node (lf 9463472261) (lf 1531963) (lf 17114587351) (lf 3277149)) (node (lf 5704425477) (lf 127008023109831) (lf 136904835915945) (lf 139652204838996)) (node (lf 6912598055) (lf 5436448785) (lf 1007715) (lf 6912598055)) (node (lf 16040583343) (lf 136904298930391) (lf 1148555360443678942) (lf 16040583343))) (node (node (lf 10134610055) (lf 1423171021246464044) (lf 1013431976446263456) (lf 3244399)) (node (lf 117657878806662) (lf 57179973926920) (lf 139104396091565) (lf 136355548954736)) (node (lf 468400752277356552) (lf 1080987069898670224) (lf 1728691) (lf 468400752277356552)) (node (lf 97318390276241) (lf 14698569883) (lf 3277077) (lf 97318390276241))) (node (node (lf 2751602697) (lf 17114325167) (lf 61029808365639) (lf 1376296)) (node (lf 999903581619568782) (lf 14832771277) (lf 13503584176538181550126) (lf 999903581619568782)) (node (lf 1417261) (lf 50583239802948) (lf 8523849851) (lf 1417261)) (node (lf 12550840499) (lf 139103053766869) (lf 3326247) (lf 12550840499))) (node (node (lf 7674638256168252850316) (lf 5167947781) (lf 1908841) (lf 136350717116456)) (node (lf 1315079681447600132) (lf 14027448519) (lf 62129856946257) (lf 1315079681447600132)) (node (lf 3288719399) (lf 51682885648454) (lf 68727664771132) (lf 3288719399)) (node (lf 846777897163571348) (lf 12913288357932669026382) (lf 3350935) (lf 846777897163571348))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x166a364c29306fd 0xd141c046cb8abe 0x15ec290835e8d9b 0x96c12f815c8d9f) (w 0x1b46290859a84b7 0x1b4e0ea80a103dd 0x1b562a5841b071d 0x1b5e23485270421)) (q (w 0x83236cc2930709 0x3f40aa82550226 0x16b42d985cf0bca 0x1b6e00385ab0b62) (w 0x167a36ec0b50191 0x161236fc5310a6e 0x1b8e2b586e1896e 0xb32372c523041d))) (q (q (w 0xe02373c411080e 0x14dc1b846e98a52 0x75410746eb8b0a 0x1bbe2b485848ddb) (w 0xe5a378c34506c1 0x1a3a1c8c3910a62 0x1a721cbc68b096e 0x1612379c699096e)) (q (w 0x3bc35946f58a5a 0x96412e815c8def 0x1bee2b485888df3 0x183237ec0ef0d61) (w 0x92c37d46ff8c96 0x107c13085a28e03 0x1c1629085968e07 0x15a42c3470786fe)))) (q (q (q (w 0x170632585c08e13 0x832385c1bd02b9 0x7c20c3c18b030e 0x12dc2c6418b83aa) (w 0x1c3e29c85868e1b 0x184a388c10703f9 0x55416285e90c4e 0x1c562a385568e27)) (q (w 0x1c5e05381e103fd 0xbde17b82fb0e0d 0x162217dc1cb04e1 0x16ec2f547078496) (w 0x96c13845eb82aa 0x57238cc24b0202 0x5bc0ae471b8ada 0x1c7e2a185548e3b))) (q (q (w 0xf0a390c5650b35 0x12dc28a43c38ad6 0x1c9629483628e47 0x155a2f4c5e902a9) (w 0xb9416647278a86 0x10fc22083050776 0x4b40ad81e48e53 0x1142395c21b042e)) (q (w 0x157c2bf472d8956 0xb74170844e8e5f 0xc4c25c85168e63 0x1cd60ea81ec8e67) (w 0x15fa2b9c5730a81 0x14a40f747378a46 0x1cee191842c8e73 0x18f239ec0e501c1))))) (q (q (q (q (w 0x1cfe26d82c50dfe 0x167a3a0c1d50419 0x191c2d847438ad2 0x1d1e00385e50e8b) (w 0x16b43a4c6010505 0x5323a5c2c50c16 0x5e6264817302f2 0x1d36123824f02b9)) (q (w 0xb1400387450c1d 0x1d3e128820c8e8b 0x16e23a8c1110421 0x86c0bc45b98b76) (w 0x16ee04a836482f3 0x15ea3a9c72d0af5 0x15d23aac55f0956 0x156439585410782))) (q (q (w 0x384046838b071a 0x15ea1c6c04701be 0xc8c21447578abe 0x1d6e2b585408eb3) (w 0x7c23aec5230419 0x86c2aa475f81e6 0x1d8e23685450ec3 0x10ba3b2c2510e81)) (q (w 0x5cc28947678646 0xe242cf47698a36 0x169c1c485528ed7 0x1dbe1ce85528edb) (w 0x6643b8c21b0259 0x1dce02385550eda 0xa9c18282610b4d 0xe123b9c0470ee6)))) (q (q (q (w 0x11c43b9477587da 0x4b23b9c54508da 0x5720a1c1910286 0xc8c15f47778ae2) (w 0x1dee03087798922 0x49c28d86770d4a 0xa9c17f87710322 0x11b42388047051a)) (q (w 0x1df6146877a8ee3 0xfd43bfc0b50709 0x1e0e0ea82108f03 0x1df43394785816a) (w 0x1e0436147878f0a 0x1e1c15382ff0a36 0xa3410b812d0322 0x4f23c4c0470222))) (q (q (w 0x11c43c4478b8922 0x1dc610d877108da 0x15143b8876f0cc5 0x3323b8c77308da) (w 0x15142aa47898156 0x1dc63b8846d0f1b 0x16c62d985b1000d 0x7540f880f30ea5)) (q (w 0x14841b045b38142 0xf3c237846d0b66 0x9d22d9c7710142 0x24a3a9c1990322) (w 0x150400785750782 0x56c0fa81fb021a 0x15d41e080e28127 0x43c005872b0a82)))))) (q (q (q (q (q (w 0x56c0cd81990126 0x15542bb812d02ae 0x157c2bd84ab08a2 0x12ac13d86ce83eb) (w 0x4b4049845108a6 0xf3c2bb81f50d22 0xe8c1c383890716 0x11bc21185450aa6)) (q (w 0x1dc43b185b306b6 0x1554023846d0ee6 0xe0a049c46d0a8a 0xf061a281f5816a) (w 0x15ea2b9c3550ae5 0x18d4259457585b2 0x16ce162860b0b5a 0x62a3b8c12702b9))) (q (q (w 0x1d1c0aa478f8142 0x1e4603082be8e8f 0x7ba3c9c77b0ce5 0xf3c217479583aa) (w 0xc8c15c47978646 0x17962f281548f33 0x15ea3cdc5270419 0xaf23cec3610a42)) (q (w 0x183c162479f80c2 0x1de07580768c1f 0x15fa3d0c24302b9 0x1e961af87a38a42) (w 0x1dae2b4876b0aa5 0x5743d3c4c708a1 0x15bc2b88141059a 0xe240cc859f025a)))) (q (q (q (w 0x11c2a985550eda 0xa2c01081788edb 0x5e6228845305ce 0x11b42a2876d0d8d) (w 0x1db614f846f08e2 0x15ac005872b0a81 0x114c26182cd0516 0x1a42395c04708a2)) (q (w 0x1cac07982170f1e 0x154c2aa876b070e 0x11c423685450eda 0xe1e14f835b08de) (w 0x33a395c72503e1 0x5d40ff476b8142 0x1ea605081f08edb 0x7923d5c0a10cc1))) (q (q (w 0x13142c5408f811e 0x18402e864e8f5b 0x38407580cf0f5f 0x6643c9873d0142) (w 0xe2c10b812d0336 0xa342a985550712 0x1d8c23680470a8a 0x1ec602d80ce8f27)) (q (w 0x1daa3d9c4c508a1 0x18410b868b0e7a 0xe241c587230cfa 0x6440cc819b08e2) (w 0x1e4c3c68047025a 0x15142a9846d0ec6 0x16ac003472388da 0x3ac1c645ab8b5a))))) (q (q (q (q (w 0x145428d84b90676 0x56c0cd81990322 0x15541c4821b025a 0x11c21185450aa6) (w 0xa7c237847108da 0x66e36083870b1e 0x35406e807701c5 0x40c007815d0df2)) (q (w 0x11b402381790212 0x13f414f835b08de 0xe2c1c481270336 0x1de23685450ab2) (w 0x1dc0bcc77b0d01 0x5e203bc19b051a 0x66c14680770436 0x1bc203bc0930e46))) (q (q (w 0x3320bcc3cf0142 0x15a42d0419b8162 0x15141d185528677 0x108c1ad807708da) (w 0xe1e04e80ce80ef 0xe3628d82ff054d 0x1dfc3a183f50d85 0xe3414682a7060a)) (q (w 0xe34352446f86f2 0x1dec33b438d88de 0xa341ce838d0f0e 0x1bcc28a438d8aa6) (w 0xe3433a877b0d32 0x15543b082170286 0x11c0888545051a 0x15dc03b847108da)))) (q (q (q (w 0x2541e28370871b 0xe0c294821088df 0x12e6144845288e3 0x15522d6c0b508e1) (w 0x6b409e4677842e 0x24c34e472380c2 0x7ba03bc38d00ee 0x4442d647378e6e)) (q (w 0xa3414f80930d52 0x1dbc1534093871a 0x11c23680770126 0xb8c19c40778a8a) (w 0x36a03ec08100fa 0xd441c9408b8116 0x8d411985408127 0x12bc11e857c846b))) (q (q (w 0xb1437f862285c7 0x10ba1c6c4010673 0x8d406b44018652 0x1cf612487a08dff) (w 0x154a3b0c3c10d3d 0x1d8435547638a8a 0xa343b1839f0742 0x11b403b87730d6a)) (q (w 0x1d86030878a88db 0x142a3b1c2e708a1 0xd441b9476b864e 0x146c17085148ee7) (w 0x1e2e14f83a28f0f 0xe0c3c9c52508c9 0x9cc0dc873c8f43 0x70c12d47b584ee))))))) (q (q (q (q (q (q (w 0x1c523dbc27304f2 0x5bc0fe4715873e 0x5be0b985870a72 0x165a3dcc327057d) (w 0xe842ab47bb899a 0x125c22384788f7b 0x10241c747bf8a8a 0xd54201838e8f83)) (q (w 0x1f1624b85548f87 0x1f123e3c4130b45 0xc1c27c47c58a8a 0x1f2e08c846a8f93) (w 0x165a3e6c1bb04ed 0x71437c47cf8abe 0x10fa3e8c27304f2 0x102421f47d3881a))) (q (q (w 0xa3423e47d58656 0x1f661e283768faf 0x17c3edc3270581 0x1be40c882768fbb) (w 0x1be23efc2490e7a 0x1f8613982790386 0x6e43f1c06d0345 0x92439e87df0df2)) (q (w 0xe6c04947df8fc2 0x1f9625584548127 0x1c723f3c4b70b0d 0xf423c471d8326) (w 0x8140ef871c8fd3 0x1f3a38ec27903fe 0x14f40fe47eb899a 0x1fbe13d82c08fdb)))) (q (q (q (w 0x11023f8c53d0401 0x16e400347f385c2 0x12542a684788b73 0x17c16047f5888e) (w 0x1fe614983828fef 0x8023fdc29308d5 0x1334282476d8eda 0x12ac2ae858a8ffb)) (q (w 0x1ffe3bb85a08b17 0x200635b81ad0cad 0x200e32881ad0d31 0x201607786f904ed) (w 0xdc2403c4a10aa9 0x65c3bb480987c6 0x934122815c9017 0x203e2238472901b))) (q (q (w 0x1dda408c55f0b31 0x204e2d385a309d2 0x205612481c504f1 0x168a40bc53508a9) (w 0x20663bb815d04c6 0x1c76125871d04e5 0x16962d2852d0b4d 0x23a2d3c5470edd)) (q (w 0x93c0b7408f8466 0x8ce07587e082df 0x1f7a17bc3fb05ed 0x16dc003476f81d6) (w 0x16be2d780068b6f 0x552003c5b5000d 0x178c0aa45b58bc2 0x5562f381548bc3))))) (q (q (q (q (w 0xb122f1c60b0589 0x184416245e78c1a 0x183630982c48c17 0xd3a162c6150589) (w 0x186c1a746118c32 0xd3e30b834e8c27 0x111230ac62f0889 0x18b422246178c66)) (q (w 0x186e31884448c33 0x1762222c62b0889 0x19242da45d98c92 0x178e32485e28b6b) (w 0x11121a7c649069d 0x192c2e844458c92 0x16be32585ae8ba3 0x179a2f0c64b0bc1))) (q (q (w 0x192c30c45e78c96 0x174e32385d28c33 0x1822301c6470c05 0x191c30846098c8e) (w 0x185632386148c23 0x1a315c6430c81 0x190c0aa40078c86 0x182e321860a82ab)) (q (w 0x18122e5c6270b95 0x189c31046058c4e 0x16de31385b68c43 0x175a306c6270c19) (w 0x17fc2ef45d78bfe 0x17362ff85cc8bbf 0x1c622ffc4910fb9 0x5ec2c44627842a)))) (q (q (q (w 0x18be14986888c5b 0xd34318c2950b61 0x1daa319c381070a 0x16c09f4641891a) (w 0x5c60b8880a80b7 0x9dc13985a30b4a 0x190e2a5841f04c2 0x1d1202dc1ad00b5)) (q (w 0xb02323c349068e 0x1c940f746498646 0x16240b9871a8c97 0xe742ab47198b1a) (w 0x15a42d145578a8e 0x1c9626585048e37 0x1dae0e181b902b9 0x1c823eec0ad0b61))) (q (q (w 0x304107472187e2 0x183431c84b48fbf 0x2b40ee820e896b 0xf1c1f8842a8c73) (w 0x152c20f871a8fc3 0x206e2a5871a9017 0x162240ec529041d 0x98440d481f8ada)) (q (w 0x16fa411c41f1043 0x4642344007800e 0x209617585888b7f 0x209e20e84170599) (w 0x8422c5c58b0b2d 0xf141b04829822e 0x20b613082749057 0x1f72417c321085d)))))) (q (q (q (q (q (w 0x18406647dd8162 0x20ce26685029063 0x17c62da85f1047d 0x5542fd4225844a) (w 0x20d611085fb84ae 0x8962c082250af5 0x14aa41bc25104e9 0x158c2bf483983b6)) (q (w 0x20f62db85d49077 0x152c2d4483f81fe 0x2ec05e800e9083 0x6040c185989087) (w 0x211e37c8274908b 0x6040bf875d1089 0x17b62da85ec8ebb 0x94c10641b18362))) (q (q (w 0x149c234484983b6 0x6040bf82129097 0x213e0c0820c909b 0x20b2428c1630b01) (w 0x1c052485381d6 0xd601a8468800f 0x33a052c4e10d75 0x19ba02ac055013e)) (q (w 0xcc01a48558496 0x215e270851a806b 0xf6242cc0610275 0x182c2d8861f0132) (w 0x14e42c443d98c1e 0x2176125885b8406 0xdd242fc5670b35 0xbc42cb486186a2)))) (q (q (q (w 0xafa431c3f7085a 0x2140034865862a 0x21a6014800e90cf 0xb02435c061019d) (w 0x1340cd486d864a 0x21c600c813a90df 0x2182428c16510a1 0x4d4108487384f6)) (q (w 0x21de054800e90eb 0x136a43cc0ab0721 0xfdc2cd487b8c7e 0x21fe2b3859890fb) (w 0x22061b982e507d5 0x220e12784bf0e11 0xe62442c5610afd 0xd1c1af488786a2))) (q (q (w 0x222e12d88129113 0x7140dd825b0ffd 0x73c07582748fff 0x223e1468390911b) (w 0x161a1f5c2cb07d5 0xfc430748918ada 0x107c34f489387ee 0xd441ce8370912b)) (q (w 0x1ed40cf873c912f 0x1dbe07582330ede 0x1ed60e281bb02b9 0x802441c88304b5) (w 0xa341cc48998a72 0x21da44ec0ab1137 0x15842bd489f817a 0x21de05388769143))))) (q (q (q (q (w 0x11e4239819d0259 0x22960cf84f69147 0x1c22453c81b0e86 0xd5c0074825904a) (w 0x12f41f386ee86af 0xdb61b682029153 0xa72436c05d10d9 0xaea455c2b9009e)) (q (w 0x22ac16048ad851a 0x22be02481489157 0x1f74458c1210421 0x22ce2f485e50b6e) (w 0x11d245ac415071d 0x150c2c7847308da 0x22de18382a888db 0x22e607383250859))) (q (q (w 0x1fc040801f00cd 0x19e1f18376803f 0x22ee2a484e10ffd 0x10a23f4c03b0fd1) (w 0x9ec3f248bd87da 0xe4c18282a8917f 0xa4423248c1872a 0x13342ce48c3899e)) (q (w 0x205412d82728b3b 0x231e243867a918b 0x1142464c10b0409 0x19f2465c4bb0216) (w 0x11341ba48cd891a 0x11cc03b8474919f 0x2346223845080ef 0x234e24b8447089d)))) (q (q (q (w 0x14121cac3510729 0x111c03b48d5834a 0xd8203bc545092e 0x134c2cb48d78142) (w 0xa3c17b82fc91b3 0x1bd440342f789a6 0x150c38d42fd896e 0x236e02e87da8deb)) (q (w 0xd8246ec3e30b19 0x150246fc3ad076a 0x9c1b848e1888e 0x46410848e386de) (w 0x7fc0f0886891cb 0x14aa434c375040a 0x13a42d248e783aa 0x16940d080e091d3))) (q (q (w 0x23b6077843a91d7 0x167a477c07501c1 0x1692478c54909c2 0x23d627388f3881e) (w 0x81247bc4930579 0x23ba47cc107042a 0x10842d248ef8822 0x161a47ec4e711f7)) (q (w 0x23fe2628569049a 0x33a480c5d301f9 0xcb421f490380ba 0x151c1ce8392920b) (w 0x242605086dc920f 0xf94485c4c30b19 0x20261d08808921b 0x243e1b882e506e5)))))))) (q (q (q (q (q (q (q (w 0x154a440c88106e1 0x154a24dc5450936 0x1141c94911892e 0xa841c84913871e) (w 0xe744894915817a 0xe6248bc54706a2 0xe7c2a94919817a 0x12dc228491b8a8e)) (q (w 0x247e00680d6923b 0x43a488c5451221 0x41c1004921898e 0x7de0fb84509247) (w 0x19c29884490aa5 0x332033c8090dd6 0x22942d146eb80ba 0x2d410748098b3e))) (q (q (w 0x249605a80cc914b 0x244a493c2a10731 0x1632494c52d0a6e 0x133440847f38fe6) (w 0x24b6209843c9257 0x248a497c1cb0a39 0x12dc448492383a6 0x24c620183c29123)) (q (w 0x154a499c5370b09 0x5ec2644935894a 0x24e61aa8912926f 0x156249dc54511c1) (w 0x15a43f3493d893e 0x25061818514927f 0xe3a4a1c4eb0a29 0xd541c949458552)))) (q (q (q (w 0x25262b486e0928f 0x1bba4a5c3e306dd 0x35411b494d87c6 0x8de1b5845281ab) (w 0xd5a4a7c6e90421 0x15341c88393054a 0x41c0ef81fc86af 0x1c2e0d9870a92a3)) (q (w 0x1c4a4a9c54908e5 0x154a4aac25304aa 0x2d436649578742 0x256e014810e92b3) (w 0x11444aec44f02ea 0x12dc38685850a6a 0x15ec16b82b892bf 0x10b24b0c4ad063a))) (q (q (w 0x230a4b1c2bf018a 0x3bc41648c38906 0x259e077864292cb 0x22a3d2c3cf0f49) (w 0xd54498408b8112 0x8c406b493187ba 0x121c24686b68463 0x2d4374820e92d3)) (q (w 0x5ec114815c8dd3 0x22d2114c5890b0a 0x36a45ac54b06aa 0x131c22a496b8462) (w 0x2e441480fc898f 0x17a42f285b70ba6 0x25be0b5858092db 0x25c60d0830f09ed))))) (q (q (q (q (w 0x25be11e896f03d9 0x2e410880370705 0x25d61fa86cc92e7 0x1552382c7050701) (w 0x92c3884977894a 0x25e62a4833a8e23 0xb6415c497b89c2 0x132c1f685a492fb)) (q (w 0x1566252855892ff 0xe624c0c2e70515 0x26162d489838a6e 0x165a4c3c3ed0f75) (w 0x25d24c4c55f07ea 0x15242d14975816a 0x263605583989317 0x254610a824312a1))) (q (q (w 0x205439e825b0f99 0xc1c15347cd918a 0x140a4c7c475118b 0x2d44a749918996) (w 0xfd4149877e9327 0x13a6274880c8eff 0x154a4cac3010881 0xc0c27d45538942)) (q (w 0xa2a4cbc5150a3a 0xcc428e49998052 0xf943f9499b897a 0x26762ae85a28fe7) (w 0x214a483c351120d 0x150c2d141cf839e 0x20962b4882490a7 0x229a44fc089113d)))) (q (q (q (w 0xb1c1f548a78a96 0xbde1fd82f687d7 0xcfe1a082c7067d 0xd0623b852f08f5) (w 0xbda23bc4a112bd 0xf3416242f7862e 0x14dc467447b878e 0x216e2c4858d10b6)) (q (w 0x14aa463c493118d 0x71c28e48cf8c2e 0xb9c2c641c7897e 0x2d403080ca92bf) (w 0x26861728998933f 0x12dc17e844f08a2 0xd3405783829347 0xe9421d49a58526))) (q (q (w 0x884111820c934f 0x1e6e3cd84669353 0x11924d5c1830302 0x2d406549ad8526) (w 0x262e2b4898a935f 0xffa4d8c52506c1 0xd7a311c5e70c46 0x3fa4d9c3d30aea)) (q (w 0x26441f49b582c2 0x32c0b0809f0142 0x20fe030813d0276 0x10a24cac9950875) (w 0x102c1cc49b7879e 0xed421449b98a96 0x62428449bb875e 0x148446c49bd82fe)))))) (q (q (q (q (q (w 0x1f1e13087c691b3 0x140c28481650969 0x184e1da8612937f 0x270602180470721) (w 0x270e01c803d0721 0x2c20680bb06ad 0x15941fc8596938b 0x36e07680da938f)) (q (w 0x48a372c6e50b31 0x3f22eec5b70bba 0x150c3a1483d907a 0x272e19185089393) (w 0x27362a185450d79 0x273e108852708cd 0x9543a049d18232 0xb944af49d3823e))) (q (q (w 0x13a6274833a92bf 0x198a4eac53d0fc9 0x18741ea49d78142 0xece1d989d98bc6) (w 0x7b40f780191079 0x5ec0b9827493b7 0x165c177850282f7 0xa9423c49dd89a6)) (q (w 0x27862a6812913bf 0x278e1f983ef0c1d 0xdd24f2c27d0e89 0x4443eb49e78152) (w 0x22960ea88a48faf 0xd824f4c99908a1 0xfd436549eb879e 0x27be12888a493db)))) (q (q (q (w 0x11d24f8c0950315 0x11c23949f3892a 0x185430749f588ea 0xa96152891893ef) (w 0x4f248cc1190419 0x75448c49f98232 0x100607384009233 0x32a4fdc1190ec1)) (q (w 0xd444a249fd8142 0x1c4a4ffc547122e 0x4643c14a01895e 0xae2502c0b51407) (w 0x9c1454a078526 0x11444ad844e9413 0x283605b83809417 0x283e05a881d03e9))) (q (q (w 0x15ea508c39f054d 0x832509c5610796 0x7f2425c1191096 0x18409f4a158a66) (w 0x28662f58644942f 0x1c4a50dc0470551 0x157c2be4a1d89a2 0x288605a87a0943f)) (q (w 0xa4c24189630709 0xd0c1b049638646 0xc8c1fa84289447 0x289e02082a8944b) (w 0x28a604e80971165 0x43a515c7dd0bc9 0x2b40644025804a 0x1d1604b8744945b))))) (q (q (q (q (w 0xa72517c1d703d9 0x21240d8429d8c12 0xfdc26b85968363 0x28c600d88669093) (w 0x18d2444c3cb1111 0x2640654a338b6a 0xb0416b842e946b 0x1f740644a378636)) (q (w 0x28ee2e580e89473 0x142251ec11910b1 0x79c10e4a3f89a6 0x290e03082c09483) (w 0x16c2522c1850279 0x21fa523c5e5022e 0xeb42bd487f84a6 0x2cc2dc4a498ac2))) (q (q (w 0x9842d440af815e 0x158c11d857c9497 0x1792527c713149b 0x58c3894a5189aa) (w 0x2956257895494a7 0x295e28481650a05 0x10ba52cc0f30f1d 0xbc2384a5b879a)) (q (w 0x176a238c0b50062 0xb4c2814a5d8bc2 0xae252fc4ad0af6 0x9ec530c2ef05e6) (w 0x297652e812294c7 0x26ca532c4ad0a05 0xf145124a67868a 0x29ae28f846694d3)))) (q (q (q (w 0xafa536c4cd0f76 0x6342844a6f80be 0x240648085e494e3 0x142a539c3cf0afd) (w 0x14fc1cc4a7582da 0xc401b813c94ef 0x29e600e813e8063 0x1f3a1d8c3b10a55)) (q (w 0x187c1eb4a7b85ea 0xc41c143d78c16 0x2212018c0af0b72 0x2bc23d460b8796) (w 0xd8421283f30192 0x134065461f868a 0xe0c01b813a94fb 0x262a026c0b3009a))) (q (q (w 0x69413a498b84c2 0x16e44da804c94ff 0xb12018c5d70062 0xd741d68a4305a6) (w 0x264018838305e6 0x1361a281e7013e 0x1ea540c3f90589 0x17a40d4813f02d2)) (q (w 0xffc1db852b03b6 0x3a408980691502 0x16dc41f85bd0b8e 0xa5406686170b5e) (w 0x184149827d055a 0xe0c179804d06be 0x27c04c80310c52 0x4f2026c34503ce))))))) (q (q (q (q (q (q (w 0xb12034c13b136a 0xfbc23d835f04fa 0xe0c1798031009a 0x267c04f8099016a) (w 0xc60f3834512b2 0x1361c182b10195 0x187c2128017019d 0x1ee1a2836306c2)) (q (w 0x1361a2804d06c5 0x53c12b4169816a 0x16dc2fc85f7047e 0xc432f41a98b5e) (w 0x9040aa85f48063 0x157c53382c48483 0x5a2156c3f907f6 0xc601882b18f56))) (q (q (w 0x29e21dbc24b04f1 0x4c438447b802e 0x4c00c813e8b7b 0x17de2ea80688beb) (w 0x217a2fcc165027d 0x3d436d461f84a6 0x131422a462983aa 0x4f40c485068db7)) (q (w 0x111c4a94507834e 0x14aa41fc49509c2 0x69c2f2485f8c36 0x8ec51748718356) (w 0x28c07c818a936b 0x28be291857a8147 0x233a533c0b7010d 0x152433448cf8b26)))) (q (q (q (w 0x111c27089f294f3 0x133442f49f38a92 0x18142ea45918b22 0x217e29a844e8bab) (w 0x43a540c495089d 0x1d3c2d24a83898a 0x1f2c23484cb0a4e 0x111c5404a858232)) (q (w 0x1a444c586889503 0x20e62b188389317 0x2042543c1310061 0x188a544c189030a) (w 0x262c3474a8b92aa 0x2a3e075864c951b 0x25ca548c28d0705 0x27542c04a9383aa))) (q (q (w 0x23e408382390402 0x215447c49d5842a 0x2a5e0778666952b 0xd141af827b13a9) (w 0x25454a80950062 0x1bc43d586f10062 0x12e02582be8de3 0x7fc31381df0e15)) (q (w 0xbea313c24b040a 0x1c2a17dc24b1106 0x23a2441c3b712a2 0x118409148e984ca) (w 0x2a6614a838293ab 0x98c2d2897101c1 0x98e40c815d0a92 0x169240cc26511d5))))) (q (q (q (q (w 0x206413148eb8996 0x2a6605c8a9884c7 0x27c066847107b1 0x10941e783ad016a) (w 0x1ec37883f3079a 0x188c17981f4879b 0x1bc41e983ad068a 0x2a642d843d98cde)) (q (w 0x18941b1809f0132 0xbcc1eb83ff05ae 0x1bc41d683450782 0xf061e683d90aee) (w 0xf360db81c102b9 0xd8a1ebc9d50a55 0xf044ac43d985ae 0xffe0ba858c8783))) (q (q (w 0xcce19683330599 0x48a238c4d10a11 0xa0415e44d1830a 0x16e449189728c4b) (w 0xc41a28099013e 0x5a41e082ad012a 0x226044800e855b 0x1982156c2ad0cc1)) (q (w 0xc415686f1842a 0x5a404a8a94855b 0xc61588031055a 0x8442c9825507ad) (w 0xc44ac42ad841e 0xac60de86f88063 0x934122870b1009 0x4600885b887af)))) (q (q (q (w 0xa041b180130579 0x25ce14089e49247 0x275604c809f0b71 0xb024f2c4d50b31) (w 0xcac21e4a9585a6 0x128c25b885e9537 0x59c07e485f8dc2 0x83c2ef88ce953b)) (q (w 0xd141be8293055a 0xb4c15c42ad83aa 0x16e44b982c505a7 0xab41c18923016e) (w 0xc41a28a93150e 0x25641e083fb07f2 0xc6018834511ae 0x2de24f898f08f1))) (q (q (w 0x17c2156c7c908e9 0xf060c6837d82da 0x1eca24fc49f0f19 0x139423a45df8206) (w 0x233e2088a9a8f1b 0x1462170c2e10879 0x128c22848d789d6 0x129c2ad4923896e)) (q (w 0x24f62a2893c931f 0x114c22880271301 0x14bc2998201004f 0x1c1c29685549303) (w 0x28062568a00950f 0x1fe254dc7e9016d 0x2a8605a8a9f868a 0xfb4551c26110a5)))))) (q (q (q (q (q (w 0x2a9e0c48598954b 0x16a2554c9bd0bb9 0x103c1664aab89e6 0x111c491440f880a) (w 0x2abe1dd83e8955b 0x23e647c87ed004d 0x15b40ae87710f19 0xf941664ab18a6a)) (q (w 0x131437c4ab387ba 0xf5c55ac58704e6 0x13c0654ab781de 0x2aee26583409573) (w 0x25c607089710b51 0x2af626682930f41 0x2afe1e983cb0e25 0x844560c1851069))) (q (q (w 0x12ca562c8a51587 0xcc42204a339466 0x2b2611c86d2958f 0x2da565c3a30ab5) (w 0x2a5c13940b78a8a 0x9440728272959b 0x6140b38834959f 0x4843a34ad18422)) (q (w 0x2aee1468aba8e8f 0x269a569c3130571 0x3bc1f6837906b6 0x2841a2882b0d62) (w 0x2b560b382409057 0xc9415f4ad78442 0x2cc14d87a095b3 0xac615882728537)))) (q (q (q (w 0x168a03dc07b12b1 0x150c36683ed13de 0x2b242c44adb8ad2 0xf5c15882789593) (w 0x2b3c45242b181de 0x18a21ebc6dd0472 0x64c38c462981f2 0x2b3e18d82c08327)) (q (w 0x10f2548ca9108e5 0x96a182c30505fe 0x13bc2d04add91fe 0x934334880d04b6) (w 0xc2c38d4adf8ad2 0x1be22d0c5690b42 0x5be1db827302de 0x1ec21dbc8c51145))) (q (q (w 0x4d406547b181ce 0x2d40ea82110f1e 0x2d43fc48c58142 0x125c33b87aa95c3) (w 0x9344ad4ae3933e 0x2b963f3844f08a2 0x25406480e51569 0x3d441a4ae7816a)) (q (w 0x83c369878f0226 0x2ba605a81d50422 0x2b6e34180b515b5 0x1a1a575c7b10cb9) (w 0x1f1a343c5690f8e 0x1a0c33c85690a86 0x2bb603089fc8f8f 0x2b6a577c4bf04b5))))) (q (q (q (q (w 0x155410d897515d2 0x1b3256dc03108fe 0x1a442b480b5154a 0x11fc33b897515b6) (w 0x2b8c3444aa58062 0x12dc3e44adb8ce6 0x9d43df8451032e 0x94408880f301de)) (q (w 0x8e445282110f1e 0x2d436984471522 0x231433c867b03aa 0x86c33b834515b6) (w 0xc423f8aa50aaa 0x2a461a28ae10b1e 0x4de3c281370f1d 0x155410d8a910f8e))) (q (q (w 0x1e160188aa508fe 0x19dc3c286870d21 0x2a44018847f154a 0x9c425f86f88d0f) (w 0x25d44e647858b0e 0x1a24462867a8f8f 0x19ea4bac2170436 0x268c35b8491156e)) (q (w 0xd6c3e386ad12ea 0x1514297852d08fe 0x1a2c1cb8ae48f8f 0x11fc2bb8485026e) (w 0x85c3e3852f0a5a 0x116c47341378436 0x1b3445282110b26 0x1a0c33980b503aa)))) (q (q (q (w 0xd1410b821b026e 0x1f1a09bc7c70a86 0xf5c0f7445b8916 0x1a1c09b80a103aa) (w 0x2b9c0ff43d78062 0x14cc29686730496 0x1c44241868a8b27 0x11fc1ad85931346)) (q (w 0xf5c299852f0062 0xc43e3813708b6 0x2bbc38441378d0e 0xeec16643d792f6) (w 0x116e38486fb05d6 0x256c145824d12bd 0x125422784510052 0x114a2c9c447096e))) (q (q (w 0xa2a343c44f1506 0x1f1e086871192be 0x1ed2473c80d04e9 0x13bc4bc495b9122) (w 0x2ab24bacadd101a 0x1dc40a34979820e 0x254408385df0e16 0x92c3e349cd888e)) (q (w 0x12dc2c98451089e 0x11fc463867d088e 0x424388844e8b27 0x1c462238923096e) (w 0x11e23e3c11914d9 0xfd441542ad855a 0x1b4a366c0b50d9a 0x5a2415c78f153a))))))))) (q (q (q (q (q (q (q (q (w 0x2b4445241698142 0x75405a86d30f1e 0x29b61f68577151a 0x1a3609b86cd0d19) (w 0x1c4428a84e51019 0x1a2c34483970396 0x164c0b4847f0aee 0xc4249848d090e)) (q (w 0x19b20b4c35b0d1a 0x41c47c4137826e 0xd6c2c98397842a 0x11fc24684930496) (w 0x5a60b481370062 0x2562346c7f90d71 0x4dc018848714da 0x92c1cb416982d2))) (q (q (w 0x123423f859302d2 0xd6c09b80310926 0x5a605580e2826f 0xb322c9c4bd0a39) (w 0x12fc0ae46cd89c6 0x23e6004810e8e23 0x2662536c1111575 0x14d4227845112be)) (q (w 0x2a0e25084b70fce 0x282a468c49511a1 0x7b2546c5850a6a 0xa2c3434a918c52) (w 0x1eca556c009154b 0x11521ffc4c507fe 0x12444e5417582ea 0x28762678a1c956f)))) (q (q (q (w 0xd6255dc0f503d9 0x4f2048c091077e 0x854313405180a2 0xbee10a82fa877f) (w 0x1ff2313c217150d 0x12244fc47fd8902 0x27fe1ce89fe93f3 0x220a533c1dd14cd)) (q (w 0x12844d14883842a 0x273624c89cc9347 0x6a24d5c11f1355 0x11242ad41a98442) (w 0x16141d0853106de 0x14c63de852d07c6 0x27323dec34d14cd 0x14bc4d149cd842a))) (q (q (w 0x122c35b49a3900e 0x15b43884a678922 0x248a388c5890b1a 0x5b42824923820e) (w 0x144c272874c950f 0x434145833112be 0x125422388d1089e 0x286426f4513896e)) (q (w 0x286607c81f092bf 0x2aae21082651555 0x111c24b84ed08d9 0x1204244867c88db) (w 0x233624988cc8903 0x234216ec2dd0515 0x5724aec44712ba 0x16223a6c74d103e))))) (q (q (q (q (w 0x7640f8481f8a6a 0x2ce059838083b3 0x2b461ef83e70599 0x1c6256dc9750df5) (w 0x1bba0dcc2750372 0x9d2316c5690c5a 0x131446e47198376 0x2b8e03780e095c3)) (q (w 0xc040404ae58822 0x1152180c06f01c2 0x142a573c4c3050a 0x9e2574c16b02c2) (w 0x127a0c9c2730326 0x42425c4aef8436 0xf8c3314af1888e 0xee42e080d295e7))) (q (q (w 0x17060eb81ee8773 0x1ef42ed83b90701 0x8842ee8123069a 0x1e540c2804f00ae) (w 0x7544528211135e 0xd342ee43b9816a 0x11641dc86608f7b 0x29b43824af58262)) (q (w 0xee2536c781129e 0x2d40ea818b10ea 0x21d44cf867290eb 0x21d622c8af5135e) (w 0x253c1c082550f79 0x29b23dec0b50dd2 0x2442536c3f5016a 0xf8c56d4af58742)))) (q (q (q (w 0x29b624b8a6c95ef 0x84457cc0370709 0xffc5464afb8172 0x2bf62468502951b) (w 0x21ea57fc2850599 0xe14382863305ea 0x16ac16b87488c67 0xc8c51282951486)) (q (w 0x123c04b809d0ef6 0x21ee16882bc8e93 0x1c141c0818d0da1 0x45c00346338c66) (w 0xdd413d82ba9603 0x2bcc21e83130cc6 0xe1407283ed0cce 0xdc1a180cd0f02))) (q (q (w 0x4c42ee8a93005e 0x75405a8211026e 0x25b2581c8a504aa 0x8e40f6865f01ea) (w 0x1d24319496d83aa 0x2b341fa8afb0f7a 0x94c581821d12da 0x4dc452825104aa)) (q (w 0x2740ea80b5012a 0x11643368749812e 0x2be43de487590ea 0x19823dec0b5129e) (w 0x2bd4333487590ea 0x198c43a8a6d10ea 0x12445214875826e 0x19c457b866692db)))))) (q (q (q (q (q (w 0x2bde43a8670959b 0x13b421089ef0b51 0x2b6c1ef83e7059a 0x198c57b85490ad2) (w 0x10844e449ef826e 0x21d456d869095ef 0x10844c54af993de 0x2be41ef83e7059a)) (q (w 0x1a1443a869108b2 0x12a342c9ef026e 0xd2c1c0404b864e 0x29424c5c3f910eb) (w 0xc7428585090962 0x2832258c60f10e2 0x44c3a04a0d869a 0x2e44144a5184aa))) (q (q (w 0x2be656e85a09053 0xf5a57dc8eb0f41 0x139c28a43d792ea 0x252425b84a315a2) (w 0x19a4501865f0396 0x25724a4c3d7016a 0x9c24aec4b7092a 0x23a2582c1cb042a)) (q (w 0x914166815d0832 0x24fc13088fd049a 0x4643fd48e99152 0x254433e84810ff7) (w 0x13cc35b88ff02ba 0x16842d285490996 0xf7c1f382cd0842 0x984474868b0e02)))) (q (q (q (w 0x85408081fc8d17 0x19741928a6e91d3 0xdb422a465d911a 0x197437c810b06db) (w 0x14d429c89230d06 0x12dc38687e70526 0x1976348824b090e 0x1e1437c853911d1)) (q (w 0x92c0e58215160a 0xf7c1f386cc8f0b 0x1254386895b0a2a 0x92c32e86bd096e) (w 0x196a32ec68b0d22 0x96c274465b80ba 0xd4c2a044e9849a 0x13a6274893e8d9b))) (q (q (w 0xb32474c4e715ed 0xda422748ff8986 0x2bfa491c4b705fa 0x24fe370885f0ad6) (w 0x138c1b486e315fd 0x126c25b807711a6 0x254602e8ad88937 0xdd2537c53706dd)) (q (w 0x235a012c455004a 0x235e122880d0f6a 0x1c4256cc40511e1 0x98447e4711901a) (w 0x2bde568893e91fb 0x177c1e6894302b9 0x128c25b85350ada 0x97e12f88f2879b))))) (q (q (q (q (w 0xf8c37083cd127d 0x23ce26588fa879b 0x19a247dca050cbd 0x23ee2c788fb159a) (w 0x1a2431781190b59 0x1c0447d867315b6 0xa4c2d6467387c6 0x13cc12f48fb8232)) (q (w 0x37c04680d684bf 0xa8c23e408d81c2 0xaf2095c4f10256 0xa4c3858111115e) (w 0x84413d8449089a 0x2541ba8acd0cd2 0xa8e05a81d503de 0x96c344862f15f5))) (q (q (w 0x163c05a82a315b6 0x25a212dc7010c5a 0xd4c202825b15b6 0x1bec11c824511fe) (w 0x7f212dc3e3129a 0x85438381070a72 0x97c40642158496 0x23aa151c3e30df6)) (q (w 0x2d450787a104a2 0x11dc29a81f6889b 0x12dc37082fd0e1a 0x14dc4a541f78942) (w 0x11de296895685fb 0x19e1d083e300cd 0x23742c4844905f9 0x24cc4a542fd87c6)))) (q (q (q (w 0x11261f18aff11fe 0xf8c2c482fd08ed 0x120c33d42fd8742 0x113223bca670cfa) (w 0x1efa226c0b50eea 0x94c2f444f38282 0x1dd6128897e8c5b 0x1a2a32ec4fd0cb9)) (q (w 0x252433848af89fa 0x23ac457869091d7 0x22bc0f3865c915f 0x28341298a908cbb) (w 0x1c3411c81d51052 0xfd4370855d0b36 0x18bc56948af8cba 0x943da827b0a32))) (q (q (w 0x12dc125824d12ba 0x15b429b85350e1a 0x165c26588af0dc2 0x19741fa86e10aba) (w 0x22be46b8ad08c5f 0x165c265895b0a31 0x12dc45787e70aba 0x22be214831307ea)) (q (w 0x19741fa862f078a 0x9341258a0a8c5f 0x12dc370870d0a6a 0xf141fa88ae91af) (w 0x1974317847f11ae 0xa4c3cf462f8cbe 0x18be31786668cbb 0x9c23cfc0e51059))))))) (q (q (q (q (q (q (w 0xe9c1b8421d843a 0x19a4266866a905b 0x2d41c048af8d0a 0x29e456f48eb8696) (w 0x250e12586609267 0x19c44a18a051265 0x235413a49338cbe 0x193c2d280eb0996)) (q (w 0x10bc215832907da 0x69447985048653 0x1204194879f0c9f 0x2b442d085490cf6) (w 0x1c2437d84ab078a 0xca633e868315ba 0x120608c80ab139d 0x132c28281a50439))) (q (q (w 0x79c2a782610b4a 0x19ac247842b07da 0x1adc05588e4843b 0x1524210826303aa) (w 0x3941668add0b42 0x2b7432782748df7 0x162438484ab15a2 0x193e24780e50ad2)) (q (w 0x18bc194821d0df6 0x1c2426184c50956 0x15a42c483df078a 0x200210ec68b1266) (w 0x69413a80eb0ff6 0x16942a484cb0a0a 0x10ac1f682610e36 0x16241e287090956)))) (q (q (q (w 0xca410e848f0ad2 0x872345c62f1266 0x18bc49983290c9e 0x19aa10ec6710d16) (w 0x7ba194c3f50e76 0x165c38285230182 0x92c11c83f5115e 0x18bc10e83291286)) (q (w 0x1eec29086c88653 0x20b404a86dc8c9f 0x10ac1e285890a6e 0x8741fa854f06f2) (w 0x1be453f468b8652 0x166c0d288368df7 0x1624255855d0a16 0xc8c51283c50b1a))) (q (q (w 0x19ac32f848f07ea 0x394194821d0c5e 0x4ac166421d8d16 0x1d34296856b10ee) (w 0x4ae223858910b6 0x274210ec21d0ccd 0x2544cf4329899a 0x165c0c684da8c5f)) (q (w 0x1c2629086d10d17 0x12a23fdc4230439 0x3cc22a8457088e 0x142c09f827b0956) (w 0x17e0d6805f0fee 0x1eea3fbc3f50ce1 0x39413b47bb8a42 0xae400b82829003))))) (q (q (q (q (w 0x14d423e482d857e 0x22be00c80fc906f 0x19a446ac2930899 0x16e2472c1e70d0a) (w 0x1982479c09d012e 0x2d40648095077e 0x179c00d8ace877f 0x48c02b85db135e)) (q (w 0xdc149828f0bba 0x9d40e4864c8247 0x394073894304c2 0xefe3fd88e5077e) (w 0xe040c2834b0245 0x1ba44a78a0d070a 0x1fdc05a87fb0262 0xdec2324123877e))) (q (q (w 0x25c581437b8a4a 0x25a21dfc095013a 0x11741c246e9939a 0x121c334445d929e) (w 0x1a12472c1230fef 0x24ce3fd88e512f2 0x1a124a4c48d0cd5 0x48c3fd88e50dd2)) (q (w 0x233c57f41239266 0x237412680ef004a 0x161429b856b0a6a 0x92c10e83e3096e) (w 0x1ba610e84b711ba 0x2bf2012c1750049 0x110c1898a8d0956 0xfb44d680ef087a)))) (q (q (q (w 0x1134341864f099a 0x233433d867d0526 0xf8c2a786e90952 0x48c3394175843a) (w 0xb1400886868ce7 0x26b423584430236 0x1e4413d82d105ee 0x271c149865d134a)) (q (w 0x19cc338866b099a 0x1d244cf4011919a 0x1a2433986bd0a9e 0x153c37484a90022) (w 0x37a008c175043a 0x16641f680ef04a2 0x1d34266864f00e6 0xf8c34182cd10ee))) (q (q (w 0x114c0fd819280e7 0x1974435827b01ca 0x1cc04a824b103e 0x131433580a701ae) (w 0x153c254885b0986 0x15ac2b6855d0e02 0xf8c383824b11ba 0x1ba4466821d0022)) (q (w 0x19ec317885a80e7 0x8741f1824b00e6 0x48c33340118022 0x46e40e87f880e7) (w 0xaf20bac1610ff9 0xa8c12d41fb8036 0x1e84105846a843b 0x24bc4a08af684b7)))))) (q (q (q (q (q (w 0x18be22686708547 0x197636c85950f41 0x18bc14980b5114a 0x854348462f8526) (w 0xf341f18123043a 0x18be008862f00e6 0x197605a865d141d 0xf344b4862f0526)) (q (w 0xee2317c01100e6 0x1a2435e8131077e 0xf341f18215043a 0x44091862f0d5a) (w 0xc3c18580de8023 0x35c088825108fa 0x7840ef8211041e 0x48e29981d30a7a))) (q (q (w 0x1a1210ec6850021 0x131409543bf939a 0xf8c125858d0986 0x460088073043a) (w 0xe3a039c1970291 0x32a095c3510736 0x138c40741498156 0x87624b8472832f)) (q (w 0xe62317caff06dd 0x1ce41b046738686 0x1a0e04e85b08cf7 0x12ca343c113148d) (w 0x1f74108468985b2 0x75404b809d0d0e 0x11cc023812c8d23 0x90c3da46e988ea)))) (q (q (q (w 0x1ce640a87d1100a 0xb2416586e10679 0x10ec07684390ad6 0x15ac2c4474987ba) (w 0x1b8e1ee86e28e9b 0x1ed6066889d057d 0x441ee854f134d 0x198a3e8c0ef0cca)) (q (w 0x1f463a487d10736 0x12fe25f824d0b19 0x1f423fdc05d0ca1 0x29ac2cc47d1880e) (w 0xe3c29d847c8ffb 0xbfc166453b8a9a 0x203e2048904900b 0x281a3a4c4030e91))) (q (q (w 0xe2c15548158906 0x13b414f89528557 0x33400980c8903b 0x152c205871a8027) (w 0x1514223821c90b7 0x15b412280d4843b 0x5640ad81d081ab 0x20fc02389f291cb)) (q (w 0x24be1f0836e920b 0x2ac2499c23d1575 0x1fc425c4941893a 0xf24162494b821a) (w 0xb400b864692a7 0x324067836506c2 0x14cc29f838e805b 0x17e193805e8a7f))))) (q (q (q (q (w 0x114a4aec3f50c9d 0x15845004979892e 0x287428149a78ac6 0xd2c1fc86c8935b) (w 0x4dc00886948d93 0x281625b88d0938f 0xff2169c2d705a5 0xa4415c43398672)) (q (w 0xc24187898487fb 0x11aa503c0e10a96 0xd82507c121052e 0x26e04d8a1d8692) (w 0x25406387ef10c1 0x17b62f681ae8fdf 0x1b3e13e84ad0d9d 0xbe453088bf0a05))) (q (q (w 0x9ec3f2857a944b 0xf3c1b083650a42 0x291e20580928fcb 0x10ea53cc0ef0fa5) (w 0xf6c21d4a8d85be 0xd2c1fc80b29523 0x28404b83d50b6e 0xa9a059c621013a)) (q (w 0x3bc4964305860a 0x24b605886ec87f3 0x2ac62a3839f071d 0x16da1e9c3d30d9d) (w 0xdca367c099013e 0x67427c43738736 0x1c5255dc47908e6 0x12143e34acd842e)))) (q (q (q (w 0x2a8e20f8aa28f8f 0x169413b817104e5 0x1f6604a87d882e3 0xdd61e2887706e9) (w 0xe0a567c4031225 0x15bc36643838a42 0x2b4e24886be8d9b 0x1af256fc0970b5d)) (q (w 0xf442174af791f6 0xa7c0cb4afb8636 0x2c0e1f98384832f 0x24be57f892f0599) (w 0x10fc1ed83e11009 0xcc0664b058876 0x25c3414033809e 0x2c1e03087b48d07))) (q (q (w 0xa7c3e04b0987da 0xf6c1b847c18a9a 0xf845634b0b86a2 0x66e027819a958f) (w 0x1a1a586c2510dd9 0x124c50b4b0f8476 0x2c4e16882829623 0x25e24a3c403128d)) (q (w 0x105c57f4979888e 0x2c5e1258936962b 0x7ce0b1816103e5 0x164a58cc3db0599) (w 0x2ec0074593866a 0xd5e42183569637 0xcac421c3310599 0x2c761cf89108657)))))))) (q (q (q (q (q (q (q (w 0x10ec22084030655 0xc261848a268657 0xcac3ea8ac71631 0x1a1a220c39b0657) (w 0x9542f847d583b6 0x107458a4a2784a6 0x12440d5850a958f 0x11d40238304962b)) (q (w 0x151424b8447043a 0x6ec406895a808f 0x65e2a681968377 0x2b3c1b888e30111) (w 0x1f0449783db128e 0xaa210ec54d06a2 0xe42182c8b51272 0x13c2d843db900a))) (q (q (w 0x241415348b580ae 0x176c268483f907e 0x1b52497c211041e 0x1b5618182ff0dbe) (w 0x151c1ce8351071d 0x22c601a88b09273 0x11924adc54b15f1 0xd0c292838f051a)) (q (w 0xa0400c836288cb 0x12540cb4af981fe 0x166e345859a832f 0xc542cb82f50571) (w 0xc5421442b987ee 0xf043e7468b87ee 0x1b2c39782210af6 0x12644f043c18abe)))) (q (q (q (w 0x191c1af49e1888e 0x152c4454b1f813e 0x245c04489069643 0x241e1f082cc8113) (w 0x1baa591c6030505 0x2c4c15e46eb81ce 0x15bc4044b13857e 0x2c9614488609013)) (q (w 0x168c114819f0e85 0x22444b42298ad2 0x2261a8839d11c6 0x183a44bc0bd124d) (w 0x67c27c48e3916a 0x111c24c85de833f 0x8c174828a8bbf 0xba604e8ade8047))) (q (q (w 0x249e04e80150315 0x1ebc0654387870e 0x2b7e25c800e8f5f 0x2b7e56f810d001d) (w 0x1d6a47bc06111ed 0x93c101475b86aa 0x42c263424f8216 0x13b436682cc898f)) (q (w 0x1b6e08586da8d9b 0x19fa593caff089d 0x1a9a33fc8cd15a6 0x25e2466c69b026e) (w 0x111c57f8b271242 0x8841be4921892e 0x44289437d8afe 0x3c440745138d0a))))) (q (q (q (q (w 0x3bc125816e901f 0x7440ca808c82df 0x2684502408d91ca 0x2a620cac4b71502) (w 0x152c52341d18a52 0x83c268821091cb 0x268658f836489a3 0xb4c3ab82d512f9)) (q (w 0x1b2c0c687ce85a7 0x291e24c8af092fb 0x2b92155c0450555 0x2a44a540ed81da) (w 0x35612c80d49297 0xdca12cc355159d 0xe6c585435586a2 0x1b5620d86d486e7))) (q (q (w 0x2502210c421140d 0x12243e549418a5a 0x2a661478b02940f 0x762245c48b1479) (w 0x121419441d9812e 0x12c624884b08653 0x17a091c2cb0245 0x121c35d405f8262)) (q (w 0x5ee0bd844e947b 0x145c23a81910dd1 0x2b3e2b78ad88a2f 0x2b4e11c84ab143d) (w 0x14d43bb819108e9 0x123436041918a92 0x27de4fb852a95b3 0xd7c07283c50875)))) (q (q (q (w 0xad415783ed019a 0xd140fa80b512b2 0xd6c157c3a50062 0x1cd215ac54f06f2) (w 0xd7e11e8a1f02d6 0x187450083d50ead 0xeb42bf45e38bc6 0x2c44ea49598ac2)) (q (w 0x296a572c0cf019a 0x27545164a5b8636 0x2b9402b804f0b72 0x213e4278138945b) (w 0x88e1118221041d 0x2b9625b88170fcd 0x2bc62a5840b1225 0x43408382dd0a2d))) (q (q (w 0x2a0446884470a9a 0x128448d42dd892a 0x103454687d28a2f 0x4dc00886968fa7) (w 0x246e46f833891a3 0x14b416389291289 0xbcc53d4a8d8a6e 0xbc417787ce94f7)) (q (w 0xbc61ef82cc85df 0x72c23f84b70545 0x19d2151c969118e 0x11aa463c6810022) (w 0x2a42581c185031a 0x1b5421f4407880e 0x10ec16f843e9523 0x2c7e05a86a89617)))))) (q (q (q (q (q (w 0x1a0454f849f0d75 0x127e3548b1f0d3a 0x120c327837b0ff1 0x1c9c36384cd0d52) (w 0x263c360893d0d76 0x2c7c340849f0742 0x151c1cf855886f7 0x1a0410d868106f6)) (q (w 0x127e277877686f7 0xf6e53c87d307b5 0x2ac4a386f7081a 0x1a3c0ea82110846) (w 0x1aa42a3839f159a 0x1a061bd811911f6 0x1a3e34089110d75 0x24f633082170f89))) (q (q (w 0xe84354869d118a 0x1a0435d868f073e 0x46436b437b86f6 0x118c38246818912) (w 0x2d432e83f508c7 0x1b5e15388a28d1f 0x251e2b784190b45 0x25de10d854312ed)) (q (w 0xd841a3834912e5 0xfd44be434786ca 0x22d443d82be92fb 0x137431e863f0bce) (w 0x2196147886490f7 0x150254fc46d107d 0x16a2048c091011e 0x1d5a2a0c4f70eee)))) (q (q (q (w 0x1e421bec55f06fa 0x8c0be4b1f8926 0x1d561e287549653 0xf4421482d50af5) (w 0x2cb613e8a429657 0x113c22a81090951 0x2cbe1f687ea88ab 0x11a2596c31b1659)) (q (w 0xd0c2928211113a 0x76c1134b318a52 0x2c52599c56704a6 0x23f441f4b15895e) (w 0x2cd658a8954907f 0x117622e868f129d 0x4ba347c3f11401 0x15c160412f8076))) (q (q (w 0x2ae60588ab8966f 0xb2c4044b39868e 0x14ee088853a9013 0x140c28481650bd9) (w 0x19040748a2c82cb 0xd8a2e6c5cd02c6 0x92c13945ed8c8e 0x213e089884e8c83)) (q (w 0x15d2516c73d0cc1 0x1cf4464457585ae 0x232a39ec25d0df2 0x1f8a464c447092a) (w 0x70c13a47e389ca 0x15bc2d141c38492 0x74441448cb8a92 0x1fb411b820483a3))))) (q (q (q (q (w 0x2cee116815c846f 0x1b4636888d912a9 0x20223eac1dd0fa9 0x12ec4cb4809882a) (w 0x236613486f904ba 0x263a4cbc7dd1125 0x30c09d498f8436 0x2b405886290316)) (q (w 0x4643a08a0304a6 0x27c607989f0967b 0x136408f89ab031d 0x1f7226cc255030e) (w 0x1d740c74b3f870e 0x1d7611d883a831f 0x83c111818515a9 0x20dc2d44b418422))) (q (q (w 0x8440c28746906f 0x3623a3c1d50dda 0xd8206ec0dd061a 0x1eac331430d957e) (w 0x1aac15a869e8f57 0x199415a86629687 0x2d1e1e78662968b 0x1a82468c8d10d45)) (q (w 0x345084b49938e 0x114414284c89697 0x43c24b844712f2 0x2d360f2875a850b) (w 0x177c4a081950dc1 0x7de0ca81f69283 0x276a3a2c09d0e89 0x1d224edc1ef012e)))) (q (q (q (w 0xa1c1664b4f873e 0xdee1bd86b2850f 0x2d32202c4051195 0x2a9655282cd0016) (w 0x13e445182c71559 0x19823e4c4470f92 0x29c10148a3959a 0xfbc43a4aad83c2)) (q (w 0x2b361ce891090eb 0xdbe1a8839d06dd 0x2e605c82950709 0x293a1abc41f06ad) (w 0x8bc37a4a4f85c6 0x11d237ac4150eb6 0x1ce3b8815d00e6 0x2d3610787d50425))) (q (q (w 0x2c3a5a8c4f90dd1 0x7b60f68b0f847a 0x248636682c91241 0x151423684f10f91) (w 0x1d8c4bc446d892e 0x1f262b283388ec7 0x1d8e24b84470ec5 0x1d0e276841b0e85)) (q (w 0x83c5a684af145d 0x2d4e2698a00945f 0x21bc02a89d51471 0x844128816880ab) (w 0x103a0b4c1d50e82 0x28e637782290986 0x2aec1158b4b03c9 0xef437085891276))))))) (q (q (q (q (q (q (w 0x11c18582cd0ad6 0x28e424b84470866 0x151449e81e70746 0x1040cf80e2877b) (w 0x2aec508804513ea 0xb342b586e10122 0xe8c51c8497088e 0xef42a2893d03ce)) (q (w 0x27bc56486928083 0x11a0cfc93d03ce 0x15b40ae84f101de 0x111c1ff8041033e) (w 0x192a020c3a3092e 0x234c2c6827b0472 0x1a4c05080410986 0x10649e81e713de))) (q (q (w 0x125c22389e911a5 0x27bc52c8692808f 0x3720cfc93d03ce 0x2fc49d81e5045e) (w 0xa2c005800906b2 0x160c048819f12f2 0xf9421b8ab3008e 0x15141d1804107ba)) (q (w 0x2e223893d03ce 0x1efc0a088f90259 0xc1c27887c50083 0x234c4bc82cd098a) (w 0x1dc1b483df07ce 0x27bc00583a10d42 0x102023c93d03ce 0x24f40f3830709e2)))) (q (q (q (w 0x2452386d68083 0x8ac3664091888e 0x1bbc114845b0986 0xffc2a2815d09f2) (w 0x238205fc497088e 0x2c9a06ec3530ad6 0x56c0f280dd11fe 0x50405b800d017e)) (q (w 0xffc0208091021e 0x24f40f385450f8a 0x126c03b8497088e 0x27bc00583a10d42) (w 0x106023893d03ce 0x574088823502d1 0xc1c18784f10f7e 0x1a8403b85450616))) (q (q (w 0x24f40f389ef0742 0xd9c22384970f66 0x246005804112f2 0x340f282450b11) (w 0x24f40f385450dae 0x13e205fc497088e 0x5060ad822b08b6 0x5043b88a9b00e5)) (q (w 0x37404783c3017e 0xd9c04882cd0ad6 0x1043b189790f66 0x1a8403b849b008e) (w 0x111c24b800b0742 0x24f40f389ef0a8a 0xe744a081f68017 0x1bbc5a840418016))))) (q (q (q (q (w 0x234c50582e502ae 0x15145778aa50986 0x2c1ce893d03ce 0x11e0208497088e) (w 0x130c27c86f50599 0x79c2a28a0b0dd2 0x56424b8447127a 0x1040238aef02b6)) (q (w 0x2bbc23640478016 0x15141cf878b08e6 0x2c1ce8497088e 0x104023893d03ce) (w 0x1065688ada8017 0x332005c00b1221 0x3bc3e940478ff6 0x7540f6821080e7))) (q (q (w 0x2fe005866e8123 0x394067805d151d 0x506566866281bb 0xd9413d875f12f1) (w 0xf3c49e80a103aa 0x9ba05fc0bf0282 0x2c74333414181ba 0x248205fc665017e)) (q (w 0x55c3df82ad060e 0x24142815903ca 0x3449e81e70016 0x2fc1bc8497076e) (w 0x1dc3a88545088e 0x7540bc8aef0cea 0x2fc27e80b5127a 0x2bd448486748013)))) (q (q (q (w 0x3605f893d0cf2 0x13442ed82e90191 0x84408880b70056 0xde449e81d508b2) (w 0x3422380bf016a 0x1a444cf40098012 0x2d410881130bca 0x20c4004400d83aa)) (q (w 0xa0a004c0bf016a 0x12442ff850b05b2 0xae07481ad064e 0x219426f8a650c1d) (w 0x20e41a5802b0646 0x171c31e861b0c02 0xba42d885b70b56 0x754452882904a6))) (q (q (w 0x2d4576849100c2 0x54c4cf809d012e 0x11640ea8933001a 0x26004893d017e) (w 0x19bc0048aef0cbd 0x29b405f40098016 0xae004866a8017 0xa9c3e284f312f1)) (q (w 0x204271802300d6 0x73419b851b0106 0x2fc1bc86750ff6 0x134024854512ae) (w 0x267c06580c901ca 0x79c3d580bf016a 0x1362a28957127a 0x360ea89330019)))))) (q (q (q (q (q (w 0x24cc3ca86910bc9 0x134333407783aa 0x1a62026c6710016 0x24f42a288c512ae) (w 0x20600486af017e 0x1340408aef0cf9 0x125c338800b0012 0xde454f802a8013)) (q (w 0x1982004c0bf0012 0x151c3e1400b8432 0x13610b86608057 0x133414984831441) (w 0xe7c58289388103 0x2fe4228508816f 0x2220a9c4ad1059 0xa243b94089958e))) (q (q (w 0x5a61ba866082b7 0x32a0bcc84d14e1 0xb20cfc057013a 0xc446341cd8142) (w 0x7b620f888a83cb 0xc120fbc9a511c5 0x198210bc2cb082a 0x135405f41e183c2)) (q (w 0x8ec0eb89da817f 0x29fa10cc55f05c6 0xfb439d8ab701ca 0xcec38d86990996) (w 0x8ae2a4897512f6 0x2acc117c90b0599 0x16841158b49080a 0xde44ba854915ba)))) (q (q (q (w 0x48a115c0310022 0x1044101843f05fe 0x4fc04a82cd01e6 0x2d44cf87f3034a) (w 0x92c1d2827500c2 0x2d2434287d101de 0xc400883790a9e 0x11ec0d586d0827f)) (q (w 0x16c402c864904fe 0xd0424a86990962 0xa3417a84cb0222 0xe1443a8705129e) (w 0x2e401880110702 0x2d41fa861f141a 0x44115869f027e 0x74c12740598062))) (q (q (w 0x2d44cf820f012a 0x16412886f90d0a 0x1644e681e480b3 0x197202cc6850aee) (w 0xb0209fc293090e 0x19820f2c575063a 0x7f433041018202 0x806100866083fb)) (q (w 0x19820ffc1ff0cc1 0x924330422b8486 0x80e1018660846b 0x1982102c2050cc1) (w 0x7e433040a7814e 0x2a6054866083f3 0x1982082c1050cc1 0x91c33041df83be))))) (q (q (q (q (w 0x41e08386608487 0x1982085c10b0cc1 0x79c087410d821a 0x23e0f3808e821f) (w 0x1982123c76d0cc1 0x1fc433042498fda 0x93e38e86608497 0x198213fc7010cc1)) (q (w 0x2174330428590aa 0xab643b8660854f 0x1982182c76f0cc1 0x227c330430b8f9a) (w 0xcde4348660861f 0x198219dc7070cc1 0x279c33043418cee 0xd6650a866086a7))) (q (q (w 0x19821b3c8830cc1 0x189c33042fb85f6 0xdd64c0866086d3 0x19821c0c3970cc1) (w 0x79c4f74215842a 0xdb61b68660872f 0x921d1c7850cc1 0x48c330402583ce)) (q (w 0x79e4a586608247 0x19821d2c7390cc1 0x1c5c33043b7962e 0x5be0b78660877b) (w 0x19821e1cadf0cc1 0x1b6c33043e7898e 0xb7616e866087ff 0x1982202c8990cc1)))) (q (q (q (w 0x1cf433041c38386 0x10fe32086608867 0x198211bc2370cc1 0x2324330445b955a) (w 0x5c00a872a88db 0x1a6c0048696802b 0x125e0988a40802f 0x55c24b8a2d12c9)) (q (w 0x102c2a5888b038a 0x12c60588a7c8937 0x1fc0bb81e10405 0x36c13486f90462) (w 0x1c3203fc0ed00de 0xbe419c40db9286 0x5de2af85990d96 0x8c61778a7b057d))) (q (q (w 0x17a263c7dd0195 0x137e24684fd0a9e 0x138e09e87d7057d 0x7541088a511455) (w 0x13e6129862889e7 0x13ca2a2c09d1431 0x3e407a874104a6 0x8844228a5281f3)) (q (w 0x287c4ee85051492 0x157c52f87cf1022 0x5c09b86a289e7 0xe6c1a8862e8a0b) (w 0x16862a588868b07 0x144e34b8513002d 0x1a6424783bf0ce9 0x16434b80170a26)))))))))) (q (q (q (q (q (q (w 0xefe34980170d2e 0x1a5c34c848d00b1 0x20421d1c13f0746 0x2254590451392aa) (w 0x167a2edc69f0d32 0x17fe2a5856f082a 0xb9429c8a090405 0x250c38687e715ca)) (q (w 0x18be09b866e8c4f 0x2a42320c5330401 0x3d42fc464b8816 0x17e616d84b281eb) (w 0xd6c1e78b450d41 0x198605f868e8cbb 0x1d0233ac1d30401 0x240233bc189031a))) (q (q (w 0x19e62bf896f0ac6 0x123c0d386770a11 0xd4e14483528cfb 0x17e60a885f91499) (w 0xe9220cc4190599 0x69c23843a581de 0x1e0423187bc88e3 0x118e1fa80b51326)) (q (w 0x217c46b4685813a 0xa643c9837e8d1f 0x1cfa14cc3f3099e 0x150c114437f91d6) (w 0x1c4c55f888487e7 0x26da348ca1f095e 0xc8c57e46cd8646 0x9ec079872a8da3)))) (q (q (q (w 0x1b5e050844f08a2 0xe7c01582590551 0x26f4535402b8a8e 0x201212cc4cd017e) (w 0x14dc1c78439151a 0x21140bf8a6a8873 0x24165802a82ff 0x1b6e08682028057)) (q (w 0x88c109811d0be1 0xb44016411d8162 0x16ec101402d86ca 0x14844c384648447) (w 0xbb416642d1899a 0xf141f283dd068e 0x146249805088cb 0x131408588170b0d))) (q (q (w 0x6ec13a89430df2 0xd6c5a245bb9286 0x8e44eb87948be3 0xf8c07789948dd3) (w 0x120c32d82be8ddf 0x10f435f83130666 0x1ae414986e7119e 0xb2c16386a7072e)) (q (w 0x1bbc1d0839b07c6 0x44332465b81de 0x1bbc1cd865b0dcf 0x23ec158865e8cb7) (w 0x23ec32f46ef8cca 0x233437786650436 0x200c3b046ef8cb6 0x2ac237ac1190d32))))) (q (q (q (q (w 0x10ec17f83c51446 0xe7c20480ef14f2 0x203c37a843b8142 0x3e43c746f5873e) (w 0x86c37a865e81f3 0x1bd6336865b0a2e 0x1bbc37a87150cd9 0x2421d86a28ddf)) (q (w 0x1be4477443b826e 0x14dc55a824d101a 0x2bb237ac4090732 0x290437a87018156) (w 0x50c47346f58cbe 0x11cc23c86f909e2 0xac44f084990bbe 0x153414f86fd0dea))) (q (q (w 0x10ec46686b9088e 0x196c21186ef002e 0x37c05d80d68287 0x914406807511de) (w 0x1d620482cb04ea 0x198a06bc21b0561 0x28423240df8cb6 0x1be438580748597)) (q (w 0x162452084c50ada 0x2ae416581930b1a 0x153c0ea81ef0472 0x37c05081430be2) (w 0xe2421e407581de 0x113c55d826d0e52 0x1cc42618adb0b1a 0x37e2a6844707ca)))) (q (q (q (w 0x23e498808f0eb5 0x23c16680df0561 0x25a4047c4470a9a 0x124c32f847f00ea) (w 0x266c37182cc81bf 0x11fc03a80df0396 0xefa06fc4930cbe 0x37e24380df0be2)) (q (w 0x50e00883cd0d49 0x64e1cd87490891 0x123432f80df0286 0xa2a06fc0750926) (w 0x1a3c2b5899b050e 0x12dc55985850376 0x50e03a819308fe 0x19fc241808f0d71))) (q (q (w 0x1d406f847f0d7e 0x24d423b408f8286 0x23c0048547073e 0x35c23b408f8286) (w 0xe5c35c41438012 0x50c35f86a70906 0x235a0a1c0df011e 0xa1e4668ab3127e)) (q (w 0xb2e23f8ab311ad 0xe2610d83cd1345 0x50c23f82870596 0x23e03a80df011e) (w 0x37e09b88fb002d 0x14dc2b58aff0049 0x12dc38686e10a6a 0x199432f8ab301be)))))) (q (q (q (q (w 0x24fc466402580ea 0x1d455980250712 0x9428b866c804b 0x12f4374858c804b) (w 0x1f4416640df87ca 0xd9413d8ae48287 0x14444234287878a 0xa1c25f858d087a)) (q (w 0x8e407980ef081a 0x17c436980a10f1e 0x9403a80df0286 0x440c9866481bf) (w 0x9603a802501be 0x4433280750325 0x1afc55e86b881bf 0xe842244287872e))) (q (q (w 0x1d405a82870597 0xb2406f8025011e 0x1b14261894c850f 0x1d416482cb050e) (w 0x2642143c0df0cca 0x103c21e85a50626 0x1b419e843c8593 0x1b140d1864f07da)) (q (w 0x9b413382c909ea 0xa4c2d681110d7e 0x197c38582b10d72 0xe5c04786b911f6) (w 0x161425580df0cca 0x15ac2c4880d048a 0xf8c03a8287059a 0x9b420340df804a)))) (q (q (q (w 0x162406f85310742 0x1d414382cd0ad6 0x37e03a819307c6 0xe7c5a780730599) (w 0x1d32039c0750cda 0x8e403a82cd07ba 0x1b4c11c890d0da6 0xf94170858c8327)) (q (w 0x3bc20686e9050f 0x1d403981930286 0x35c466407381be 0x197c226869f027e) (w 0x1a4c1df88fb0526 0x23c06f80730326 0xa4c24187b880e7 0x129c21b836880eb))) (q (w 0x1a7c1d188cd131e 0x1fec03a869905f6 0x197c1b380f10ca2 0x1cc34983bf11f6) (w 0xeb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,3099287203109908037636),(4,2040039),(5,136901614182452),(6,562997786069868585),(8,139102516093015),(9,2147663877),(10,382835106726879237),(11,116556286443604),(15,62871669684270893737582734),(17,14228693133),(18,139104395993141),(19,1044959372592316565),(21,136904298946775),(22,3394583760066339667988),(24,6980034645),(25,2617507847),(26,468430992672219143),(32,1148557008704282830),(35,954842291477151766),(37,508963937195270151),(38,16711622708),(40,544961945942671367),(42,1842190506357235744),(44,1139537707438768215),(45,508963935249268753),(47,9150665986599893147665),(51,1139547610023633044),(52,88255421988844984502124548),(57,16980385845),(58,1139534415145893972),(59,4611956266294424485929),(61,53332153114644),(62,594278926303732231058777817224),(63,2509136041802203035678843470086550566168830004),(64,69826572509271),(68,1121517267924459717),(69,999887088206897294),(70,4868328016147311339566398491066512),(72,37780887402496352330072068),(73,9076811516241478590614),(77,50583239565331),(81,46732801286149),(82,9408974517205159870566),(83,117107988783156),(84,117107988668468),(87,224855966539780),(89,1002769818758124531896023425045),(91,9187491980683735900320),(92,6308945927),(95,4686022496006152257583),(106,139100771729555),(109,139104395952180),(110,1318932),(118,1013423728363749521),(122,4021858611570007154696),(124,572003885477339174),(128,95119098552372),(130,92919806599220),(131,11342749748),(133,11611185204),(134,11074052148),(135,774711505958502453),(141,56630687809558),(142,279256715491639303),(145,69823103926602493841539094),(149,9076811516241478590662),(151,126455515504777),(155,16979255381),(159,69827109380183),(160,855787295642877972),(164,10133602312),(169,802222928558244485494326558790),(170,220455974060076),(173,972895731307413637),(178,279807698175818431620207411216),(180,7859258839083149664308),(183,139103321915444),(184,9408970003156884193440),(186,38387859393796452441759781),(187,38388006891177951707627582),(188,4169432579004298551318),(189,8560307171481909305504),(191,4685968447862754123823),(195,3355828239),(197,3557064724),(199,4685968424769251753998),(200,77078282337941882249027756),(202,1139543212379840724),(203,132506655056079),(205,262151),(207,3556950021),(212,38083487882362272186679300),(216,38387527064138660698177552),(220,9335043397681277042833),(221,16980517041),(225,855779047694802996),(227,9335137996364538290321),(230,3394583758416938180640),(231,140203907317905),(232,5838807047),(236,3557064723),(239,12550823988),(240,12013690932),(242,4612235519711314026504),(243,1044952223887433780),(246,1148553161084690604),(249,29140346839060),(250,5839142982),(251,3800434650984621899785),(252,103916265185332),(253,468412845562855429),(254,846777896962129972),(255,846777896961998900),(256,828760198978109492),(257,846774597487591476),(258,846777896022474804),(266,139102986248244),(267,9408947489558740271319),(268,38388006967722100727808006),(270,1040455223477985493),(273,56826081301418733940015156),(274,4612172457768168833068),(276,1148557009710989532),(277,12685107252),(279,1139531666635210940),(280,572025879132758024),(281,12617973905),(282,12684992564),(283,70125704383946569150660660),(288,558479892791279660),(289,139100906020916),(291,828760199582089268),(292,1022420481855488052),(293,1022418281489924148),(295,1139511871533121588),(300,4685981958661636489263),(301,4058752127208035762239),(303,140202833731759),(305,9408920463559774961814),(319,140204712886324),(322,12684591156),(323,9335065933272741019808),(332,4169432591650964299855),(333,495453140528324615),(334,14647174208971610841094),(337,1139537163857109097),(338,9076838537839242788999),(339,1139531663010857012),(341,126458401448087),(342,117107988676660),(343,9150598488138067927125),(346,123703179010133),(348,4686022491057880162372),(354,224306412503116),(360,609131789255338256202973634643),(361,572025879132741702),(366,72846562344937013605204020),(369,563017031214342189),(372,216057591799814),(375,69827377635407),(376,1139532216055480524),(379,69826572378191),(382,1139547610023633084),(384,62568921720526574835605640),(386,12349218868),(388,15436669071),(389,1148550408479965236),(390,309510702520629220342969499668),(391,968391028007673908),(404,572019281995571222),(405,8892344072205848191136),(409,123709689569425),(411,544758000333941088812128059444),(412,3542202753600629358668),(413,139104999931956),(415,131956429430928),(416,136905708339252),(419,414377900196921350),(423,14351972260597132320786),(425,990909030103818292),(426,1013428127954141332),(427,1148544913069760644),(428,1112492474402897972),(431,69827377405997),(435,139099563622452),(438,584376011005927966967048994868),(439,1121517267924459716),(441,1013430327111753876),(442,9113736524086650372148),(445,138555176222816),(446,4686035995257410584622),(447,277332120254978664772714201134),(448,1044951674400350260),(449,67625804152854),(451,3557031941),(454,4649007398023202455628),(456,999917878962077846),(458,9076770979996407218326),(459,139103723774005),(466,132506252148788),(472,441403896880578610),(473,3542193743102302847003),(475,1080994216388567092),(476,459414994304696340),(478,959370087072161844),(480,572025878461775924),(481,8560307180824805031988),(489,68727060734029),(491,140204713058535),(492,418881500093194260),(493,68010268689595098570424470),(499,1017926228882333748),(501,138553499295951),(505,1148557009912316124),(508,140202833838288),(510,468430991464718404),(511,1139534963693428788),(512,62128917282833),(514,1130504672546816052),(524,140202699505868),(528,9408807865323961450646),(537,105015709696052),(540,5091493946537434346100435472548055),(543,1139515171678715956),(544,1085491219684565152),(546,26106183779),(550,1148475086497046598),(554,74962256316238360481398917),(557,959370085729984564),(558,4685936918816468164630),(561,572010484828798980),(566,132506654711860),(567,972894631594008597),(568,4169432591649823121449),(573,468412297619251205),(576,680104023852638249),(581,6912548900),(587,136351857418281),(589,77078171670984389509455913),(591,1148555909729673388),(600,2751627271),(602,4575283472122610548780),(604,1044959372659425413),(607,139104395952301),(611,218254400356356),(616,10847144909993683369990),(620,572014334193319983),(623,66528037117969),(625,4990062091780815244786372289306632),(628,140204713099505),(633,4686036006805437251688),(636,38385719301231086422605830),(642,9335088446873300566118),(643,34156139369251540314693640),(649,38388006954228345953943596),(651,136905372737751),(664,1139547610023633080),(669,71939609662750368669941799),(671,999917878962077875),(672,5172623587974540044265836049186988),(674,29140413915141),(681,136905708413144),(683,136903627808952),(684,1121531561642492073),(697,9076816018191838306482),(698,68727664648261),(705,8302025744948517314766),(709,76472675504764283819761758),(712,122106193763040056035655730),(713,9335137996364336988305),(717,110621398517234025747955790),(718,572019281996005438),(720,9408839394920943370390),(722,140203706269886),(723,136904768676053),(725,213856219611140),(726,5839044646),(727,216055242866692),(728,218254266122244),(729,4132561614353581309996),(730,213858904293420),(731,222652312633348),(732,224851335888900),(733,1139543210030530612),(734,468396903785209861),(735,468430992672604201),(736,32989308690452),(741,3318049),(742,1012671526310935009600396042285),(744,3219749),(745,3252517),(746,2662693),(747,3350821),(748,3186983),(749,7933054809382566363220),(750,30829305680793252013326340),(752,216057927548972),(753,21104030014089462360109902238228889646),(754,217707194990636),(755,216060075294796),(756,222105241501740),(757,224854020571180),(758,25692551701197325070286852),(760,123709420413013),(762,468400752277233669),(763,122105344938054601393897476),(764,13429792697192867651637),(765,567488191557648428),(767,140203706245335),(769,3252549),(770,3318085),(772,3252551),(773,68725584339004),(774,222657145061452),(775,217709342736460),(776,14647120165776485146642),(777,14757823148216879308818),(778,26643054691),(779,27381252195),(780,26374619235),(781,27112816739),(783,8523595835),(784,3318109),(785,4649011904371877331020),(786,468421095188398085),(787,1139543211104305204),(788,38385534833790349327089670),(789,3285359),(790,1819524072674279468),(791,8322211925),(792,1787976885586771972),(793,38387527302855832113430532),(796,507923),(800,1112490274037334068),(801,140202162454688),(803,3136320334185749331972),(804,508963939007627272),(805,9408852906269715587232),(814,7895769480027804713045),(816,172884214058004657791356654391719614857274),(825,9076798001593164415059),(826,828752501322186803),(827,7449518127),(828,2535528999559530187260511503294468),(829,414377898989232148),(830,4464621016579626623017),(832,544992184458616854),(833,218256615055366),(834,4685909891718393954325),(835,2140020493476518051844),(836,1639371844329447468),(837,69825498677327),(838,9150620954450769625110),(840,2576175538828874190838386907365422),(868,69825901322327),(869,69827377741886),(870,563012082338611285),(871,222656809050118),(872,544997684701659233),(873,5704745013),(874,1148536666665394383),(875,1062977070575558709),(876,56631157776406),(877,846774596413726772),(878,5838733332),(879,140203706269907),(880,139105000104156),(882,69826370846742),(883,139102583955577),(885,6509740049),(886,4161183766),(888,12416524340),(889,1067469668241768532),(891,138549270642784),(892,1564844),(893,103365637046321),(895,9076816017641746686098),(896,83018832584745),(897,140204511772887),(900,110621398472192531379150926),(902,139104395952316),(903,139104060145843),(904,139104395952302),(905,3320765255823988736044),(906,136904298913976),(908,1085471976418828448),(911,140204444549304),(912,69825498669118),(913,508963935249285137),(914,1076422440597127216),(915,140204444418232),(918,127558516768877),(919,69827377725500),(920,127558517137613),(921,8892402627796425637969),(922,4026966052),(923,563000534983155732),(925,62128917299232),(928,4161183782),(929,9408979023553030185167),(930,3320765255823652986886),(931,31131979916104222539661316),(932,1139534415481471191),(933,3320792278522472734724),(935,12818202662),(937,103365838430368),(938,130306959990909),(939,69827377856604),(940,62128917299292),(942,68725651234869),(944,62125628530726),(946,12818227238),(947,62128917282848),(948,1085498367650955437),(949,12483698833),(953,972895731307806868),(954,140195182403647),(955,140204578291884),(956,508960088904769544),(957,62128917102633),(958,109408991060009),(959,69825901371479),(960,69825498636358),(961,3557081110),(963,1085498367650930864),(964,10133700616),(966,74357830281905344559308966),(967,5704687652),(968,57179973926953),(970,4026966036),(971,563012082338537504),(972,508963939007643716),(973,495453140528119846),(974,563009333223923732),(975,140200350449697),(976,4058752127208035762198),(977,68725651431484),(978,563003285440069692),(979,1044959372122628260),(980,46732801359908),(982,1139548159443697837),(983,92368640589844),(984,53329065574417),(986,609133602644441471966393925640),(987,1148521271421829265),(989,572019281996005459),(992,8523409190731657134287),(995,572019281996005417),(996,38387933104204405648506956),(997,495453140528185385),(999,69827377872990),(1000,1139534415480692820),(1002,229707773003489284),(1004,972894630654484501),(1005,508963937061052424),(1006,26642407428),(1007,34088216174613),(1008,572010485097603104),(1009,72846303883324159557943441),(1010,8338666980381593083924),(1011,139105000104124),(1012,9076843046387410083975),(1013,572025879736934494),(1015,66498853138080200319574037),(1018,1085494518219325606),(1019,15436030057),(1020,56630687973398),(1022,4685968447862754230310),(1023,1148553161084879025),(1024,104465954111521),(1027,136905708413112),(1028,9408947495057036632279),(1029,140204712845502),(1030,16980091054),(1032,69827377872958),(1033,9408947495606255337644),(1034,508963388580823108),(1036,1148539962515521686),(1037,1148557008100319422),(1038,9408884439714182652111),(1039,139103456428220),(1040,140204712902871),(1041,17114833111),(1042,140204712763580),(1043,14967038156),(1045,1315097823993462788),(1046,11953958580309893677126),(1047,508960090381459488),(1048,2751725590),(1049,4685981960860727042128),(1050,567488191758975020),(1051,631423777755140872551546732710),(1053,68725651243067),(1054,1623493642813708484612),(1055,140203907670230),(1056,9408965508355497582782),(1057,1085491219885859022),(1058,69827176046639),(1059,103365905580192),(1060,572024229798355023),(1061,468430990793490473),(1063,468401852191678500),(1064,68725651152941),(1065,1148555360644874430),(1067,9408924972660920287408),(1068,57177356419108),(1069,1148557008301646014),(1072,990910129817288852),(1073,572024229395554336),(1074,468427693399597064),(1075,3099287204209620992004),(1077,2751725588),(1078,57181114761233),(1079,2751725575),(1080,1783487578738401321),(1081,990910129816895557),(1082,53332421566486),(1084,999917878962077719),(1085,2555860942180439221039074365521938),(1086,572024229395554366),(1087,8523726907),(1088,76170591758970140204089492),(1092,68725584339012),(1093,1148553161084747948),(1094,132503903371409),(1095,999917878961684551),(1096,139104395690171),(1097,1783495277937418316),(1098,1004420928631717972),(1099,9076798001593970188423),(1101,9076798001593969721415),(1102,9076798001593969074199),(1104,68726725247067),(1105,136904298913844),(1106,5838979125),(1107,77078356133924276226678990),(1108,1148557009375371469),(1109,98531291680774055686422596),(1110,109406776229896),(1111,1315075283132653589),(1112,468430992672440327),(1113,31131979902594524645572612),(1114,26642366473),(1115,131407076188294),(1116,6510329873),(1117,140203907670193),(1118,122602056810576),(1119,124255820685381),(1120,74357424381469331744276614),(1121,62129319985231),(1125,1148544913472446654),(1126,1139547059529613432),(1127,1085491220020060320),(1128,1139537163924217958),(1130,140194712707159),(1132,9372031484513433936057),(1133,62129386848273),(1134,1139540463198052540),(1135,52232909922324),(1136,1126035162276708530),(1138,1148541614467752086),(1140,1148557009912471759),(1142,123709958095064),(1144,1148555360108077278),(1145,224853684822022),(1146,1148550411231813822),(1147,66525151658025),(1149,6912925737),(1150,17114734799),(1151,139104127500494),(1152,2140029502325107499012),(1153,2147647505),(1154,140203907670151),(1155,1013431426824708302),(1159,972894631594926228),(1161,9076798002144061571207),(1162,999917878962151559),(1163,1121518367436087431),(1164,56629010014249),(1165,29017724939481407440912404),(1166,1139543212446990500),(1167,119859250946183),(1169,626472924403049032666014458040),(1170,5838733320),(1171,3556843525),(1172,1130525566757953671),(1173,572025879736934462),(1174,4161183751),(1175,14462706748440755486726),(1177,562979093835259945),(1179,1135039063399170237),(1185,16980090932),(1186,609136020754362200886062203014),(1187,140204243116222),(1188,16107118697),(1192,57181114777617),(1193,15053106167432971141196),(1194,4685878361574743728172),(1196,68725852823612),(1197,140204712845519),(1198,572019281996030039),(1199,38085258954455229361668140),(1200,4612235519711314026566),(1201,508963389252026455),(1203,140202833797304),(1204,131956831363177),(1205,67103426629303556386209934),(1206,62127776235561),(1207,563000534513369133),(1208,5172633493308612027649046307143830),(1209,3320796782121629925382),(1210,140204712976573),(1211,17114800297),(1214,572025878663061551),(1215,140200484135007),(1217,9261373532570748764310),(1218,631423777755100336306609701014),(1220,572025879535558743),(1221,69825095983126),(1222,9076798001593970114583),(1225,6308945958),(1227,4685909896117983830020),(1228,116561924366501),(1229,9335137996365679403184),(1230,1148553159809417339),(1231,5838807060),(1232,3394583758416938303494),(1234,6912925715),(1235,4612240023311276949550),(1236,4094124070),(1237,57181517258799),(1238,2292179711696996144672912345350188),(1239,5838635016),(1240,54432000286740),(1241,563017029335531597),(1242,68723436593188),(1244,9408852905719624155286),(1245,53332421533776),(1246,508963937866604583),(1247,307043285955930541509908742220),(1248,999917878961823879),(1249,999917878961578119),(1250,1040455223477985427),(1251,1139533859148005463),(1252,1148557009912447198),(1253,508967238012510256),(1255,495453140527923222),(1256,495453140527947798),(1257,69825901010991),(1258,224855832305670),(1259,14227513365),(1260,3542193746401240399948),(1261,2213848007116140642310),(1263,74357498236005668642668679),(1265,1783478785128718412),(1266,572024230469156911),(1269,563003285440184340),(1270,572025878663061566),(1272,11074183221),(1273,140203907670182),(1274,9076870068535266394247),(1275,36876001039406278252265522),(1276,544992182982221832),(1277,62129319575593),(1278,46732801130504),(1279,9187514498681872752846),(1280,37783101318059662709833774),(1281,56628405936150),(1282,139104396042404),(1283,544996034964144169),(1287,60480119693319),(1289,68726725238869),(1291,57177826205732),(1293,126457663250599),(1294,50583239294995),(1295,69827377856572),(1298,68310359849246663977336911),(1299,571991791386394668),(1300,31131979916107522685370389),(1302,12685000756),(1303,37783101241483073398423556),(1304,3099363781346339233798),(1305,4132561606655657492524),(1306,46730720731144),(1307,468427692728123400),(1309,222657547345936),(1310,1135033558257049705),(1311,4685981958660092977200),(1313,57179973910569),(1314,3837206520499544596488),(1316,68726725271643),(1317,1148555360443678942),(1318,68726724976693),(1319,2535603291982183741980529763196974),(1320,69822545518633),(1322,314474553079804649487087534143),(1323,508967238012370989),(1325,53332018831392),(1326,30829748429675369062522886),(1327,4612235519711716900941),(1328,57180980633668),(1329,108308875436111),(1331,131956831232041),(1332,995365344221339735),(1335,1130524467246309572),(1337,563017030140862524),(1338,4169432579004164341805),(1339,9076798001593164652694),(1340,123709555400912),(1341,69827377619015),(1344,132506990731460),(1345,1139547611097366716),(1346,9408839333890665005097),(1347,4169459613796068098093),(1348,69827377356839),(1349,29017724957491957525372972),(1351,1318928),(1353,47834259169287),(1354,468425493705162760),(1355,1319008),(1356,53332153065494),(1358,1315084628981489668),(1360,6912925781),(1361,140204511797463),(1363,572024227046481959),(1364,2292169807571370176393482675994628),(1365,1148555360443424943),(1367,1008928926910283980),(1371,508967237542346793),(1372,163847),(1375,37782363340203724858834988),(1376,567488191758958631),(1377,4648863266889791799318),(1378,38084373326078362148765718),(1379,122609976647877),(1381,9187523506980572004536),(1383,1148550411634614491),(1384,139103053717710),(1385,130304812507261),(1386,558479892791279653),(1387,558480992504234021),(1388,1135039055815188585),(1389,140204712976604),(1392,1139534415078588589),(1393,8191286718314249896081),(1395,1139534964834541732),(1396,508963937866588197),(1397,9371594577066536017940),(1398,46732801286166),(1400,9408852906269715611783),(1401,139103322218580),(1403,1144040757645729833),(1404,10773281390098171396133),(1405,68725986926624),(1407,119861063303365),(1408,25389360857959905070563332),(1409,468430990793498671),(1411,609133602644441471966393999392),(1412,609131486839312319119939149856),(1413,1013431976446238880),(1414,12818227222),(1415,37781182604447477131264004),(1416,66523675041828),(1417,11953958580309222031364),(1418,563012081197359145),(1420,1013431426489106636),(1421,118207634522244),(1423,66525822763049),(1424,1148550411030552748),(1425,1787975236655292420),(1426,990910129816895621),(1427,8707908162163903733966),(1428,71334445664062866655125668),(1429,563017030140936269),(1430,468427693265362985),(1431,1004372544281518183),(1432,74357129228999522687541286),(1433,69823015378970),(1434,2576175538829058667287423843033129),(1435,57179973910533),(1436,50583239770132),(1437,138001394286764),(1438,572014334193344553),(1439,218256615145495),(1440,558479892254334998),(1441,9371959417022582866041),(1442,123709421158521),(1443,116556621946973),(1446,279247368904425476),(1449,314474553079813667132507897902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596744,get4 s2596744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124c32f847f0701 0x1a6402d8650811f 0x10f446780f3065a 0x250c14382cd054e) (w 0x2542068af30fa2 0x18406680cb01ca 0x228c34d808f0cbe 0x3c4023405b9286)) (q (w 0x1d402d836701ca 0x434145404780e6 0x103414386270b76 0x1cc03a80ef1286) (w 0x1a6402f865080b7 0x1fc045896a81af 0x35c199806f01da 0xa1c32f82cd00b6))) (q (q (w 0x5bc20687d106ce 0x23c02380ab01de 0x250c03a88a30d36 0x250c570404780e6) (w 0x104447f405b80e6 0x1be413a81b9011a 0x15ac4a188dd00b6 0x3bc1b383e30676)) (q (w 0x1cc4a1870d00e6 0x10e2023c04707c6 0x14dc29684090f82 0x1d64a1822e80b7) (w 0x1cc19d805b00e6 0x25436d405b8e92 0x2ec00780610196 0x197c29f83910156)))) (q (q (q (w 0x29e448a836705fe 0x1024039894301de 0x16c1f28749059a 0xd9c21b821480b7) (w 0xc42045c05b00e6 0x228c336408f8996 0x1c40ae40d780e6 0xffa00fc2c7003e)) (q (w 0x1dac00f810b1652 0x250c2c385350ada 0x12ac3928310803f 0x1bc03f801f0716) (w 0x9d40dd866b011a 0x10d421883dd04a2 0x35c045865f0926 0x16c21b8095049e))) (q (q (w 0x1cc4a1804706b6 0xe2c04786e4803f 0x234037807f0156 0x10c41ee81bb04d2) (w 0x19c40af808b086a 0x10dc04a824f12b6 0x211c039894300b6 0x250c02d8437003e)) (q (w 0x14200fc15f00e6 0x7c1a38051822e 0x197c02382ed078a 0x2ce200fc0d70116) (w 0x1bea037c047078a 0x1cc4a1805b086e 0x2641a3407182be 0x1442d54005800a))))) (q (q (q (q (w 0x7c50b80ff0b9e 0x22c32f8493000a 0x1cc06b83c505da 0x3cc42c401f808e) (w 0x14610681d30406 0x153430b86730a55 0x19a42dc8567053e 0x46408b86870faa)) (q (w 0x2ac04a867100a2 0x9d4128806f169a 0x10dc00f81a500e2 0x250c4ad805b0862) (w 0x22c32f8493000a 0x1cc06b83c505da 0x27c1a34005808e 0xbb41e280050002))) (q (q (w 0xf941ee82cd008e 0xcec2b580748003 0x19a2002c0730002 0xbfc239801f8916) (w 0x112c077843d0606 0x163404a82a701e6 0xcec2968943103e 0x22c32f80730002)) (q (w 0x1eba028c0050812 0x10f419682ff131a 0xcec29b852d01de 0x102404580730002) (w 0x5ba000c051000a 0x1cc2f888cd009a 0x6000804706b6 0x1612a8aa70e81)))) (q (q (q (w 0x1e72023c46f0afd 0x2c42d54051879e 0xbc268406f815a 0x1764037878313fa) (w 0x18b2017c82b0b9e 0x19ba038c25506be 0x7540174073968e 0x1d6083865e805f)) (q (w 0x1fe3b580eb04ed 0x802045c14d0cbd 0x14e40ff408d83c2 0x37e2ac865e81af) (w 0x214a076c48f0061 0x25dc32f410782e2 0x11e02387948287 0x197a0a6c4a50cbd))) (q (q (w 0x1e1c166414b8296 0x23c20b7c197092a 0x5c620d881d0a6a 0x22ec27085ff02dd) (w 0x5f20c9c83f02df 0x9544f2417d838a 0x74e25688328373 0x32a0ffc0090d45)) (q (w 0x183c1a388b5006a 0x237c461834904fa 0x12344d8836106ca 0x8be378865e842b) (w 0x352127c54b09d1 0xab433140d583c6 0x9a6468850483c7 0x2022143c00913fd)))))) (q (q (q (q (q (w 0x13421f428b8a96 0xac62a48742854f 0x7b210bc54b042d 0x121423841ed8a96) (w 0x5fe0c1817e858f 0x520c1c4d516a5 0x2cec06b4015813e 0x197a06bc539048e)) (q (w 0x6f432f4247894e 0x6fe0df865e837b 0x197a0e0c1c10cbd 0x6cc32f41018202) (w 0x7260e4865e8367 0x197a0e5c1cb0cbd 0x126432f42c98946 0xb8624e865e8597))) (q (q (w 0x197a10dc21b0cbd 0x6d432f41b7836e 0x18e031865e836b 0x197a082c1050cbd) (w 0x49c32f4125824a 0x4a6094865e824f 0x197a081c1030cbd 0x2c32f41098212)) (q (w 0x51e0a3865e8017 0x4b20a2c1450cbd 0x4c4087412d8262 0x4c609884a8821f) (w 0x122a02fc4fd00bd 0x3d450f42fb81e6 0x1d422940f5847a 0x6660cc812c85ff)))) (q (q (q (w 0x84a188c2c905fd 0xbd41bf432d8eea 0x25f44c487811656 0x4f219dc55f07ea) (w 0x234219ec5f51602 0x177202cc37900b2 0xd9e01b8293033e 0x20a1b4c06f1681)) (q (w 0x18e03281bf00c6 0x11cc23e812d05c1 0x19647884e10a6a 0x20e3678a1d0b6d) (w 0x6de0e081b702b9 0x20b20dfc6071625 0x16e43078607062e 0x70602b804f116a))) (q (q (w 0xdfe2d2849f0b45 0x2d40fa84610f05 0x4413443818a4a 0x7ba134c379072e) (w 0x8ec0eb89b5115e 0xd521c4c5d10bc2 0x1d3c4204355812a 0x1f2c2df84cb0a4e)) (q (w 0x42425c438b8232 0x1c9a084c2cb088e 0x2cbc48b4391809a 0xe8e50286b2872f) (w 0xefe0f080750401 0x5721e6c14d0aa9 0x6c0c543dd8366 0x8ec2e043e3803a))))) (q (q (q (q (w 0x2c544af850287cb 0x103e4b08a8a880f 0x1c7a208c2db1465 0x269445a441b848e) (w 0x1ad40b786ac8863 0x121c356416f8d5e 0x4c43785ae886b 0x137413a863d01ca)) (q (w 0x6340ee82510ffe 0x84410984cb05ea 0x46427e868113a2 0x6364e886968027) (w 0x22a21bc2811079 0x49401d815d0202 0x139c36a851a8203 0xb84093878c8873))) (q (q (w 0x10fe4a185868877 0x1e6a020c2b10081 0x266c4cc42b18232 0x14d40db844f123a) (w 0x12dc38686e1045a 0x149401a422d8592 0x1840658361068e 0xa6014810e806b)) (q (w 0x152c2058af11289 0x215c3b48190821f 0xb9421e419189c2 0x57408187a685cb) (w 0x16942b882cd09de 0x112622385a31196 0x167a225c0f10385 0xc1c156825f01ae)))) (q (q (q (w 0xe6c095810f15e2 0x35e205854b06a2 0x2c6212fc8fb0d75 0xc1e1568371121e) (w 0x132c05586df1371 0x2a141588213051a 0x51a230c40b0232 0x10c4dc41018202)) (q (w 0x1b7c2a4806508fa 0x102c478853509c2 0xcc4260851880cb 0x196032829f059a) (w 0xcae1cd80ef0655 0x1196262810308a1 0x512237c16314e9 0xda42e7447180ea))) (q (q (w 0x22dc1c743699056 0x168c2d285371252 0xebc1d8438f8a96 0x11ce28f88b08763) (w 0x38429b83091371 0x11de2a5840b12e2 0xd9223cc2150d99 0x107c1c7447d87c6)) (q (w 0x153c1d4849984c2 0x1b4c0ea8368893b 0x8bc4b343698f1e 0x15c40de83dc893f) (w 0x1f6a251c5a304ea 0x984251405380a6 0x1b4c050823901ba 0x15fc130899c81bb))))))) (q (q (q (q (q (q (w 0x37424f44a38472 0x37624e840b0a96 0x272c3bb84cb1081 0x9bc0d281bd0366) (w 0xf8c493864884df 0xf442bc89ac893f 0x37433144a58792 0x11e632e847881bb)) (q (w 0xc4050807b0869 0x113203dc0dd0cca 0x1a5c3498293090e 0x2d1406e807b086b) (w 0xc4332407b81ba 0x2492226c0dd12d2 0xc2c04580e50092 0x1994018847f00ea))) (q (q (w 0x8bc06e844d0396 0x15d40fb407b80f6 0xc8c14c8815057e 0x1ec21a41f78526) (w 0x2cfc064407b81ba 0x9ec29e82228193 0x376255845708a2 0xba111c4430e59)) (q (w 0xa661e780a108fa 0x256c14588250599 0x8e406e428b9286 0x15fc23989da81bb) (w 0x2402185c1d512de 0x1e540c583e5047a 0xfe61e283f8886b 0x14d40c8881d1085)))) (q (q (q (w 0x646567840b11e2 0x113624f83231551 0xfa2239c2cb00f5 0x208456d8825082a) (w 0x127c01743e992ea 0x19ac03d8459091a 0x5c416644a78cce 0x129a0b8c4e10bfe)) (q (w 0x1122253c07b0326 0x102c223881d04c2 0x1ec2538b450a92 0xedc102444988e6) (w 0x1144229802705ce 0x8bc22382cb00ea 0x112603d844908e7 0x1384170878702e1))) (q (q (w 0x64c22441718396 0xa0c455407b80f6 0xc8c30786030c12 0x2bec4f1873a8327) (w 0x1ee03d86628893 0x99403681b50345 0x24da0d1c4ef024e 0x260c2d141b585ce)) (q (w 0x2a1412880ab051a 0x9962a589191406 0x129e2a7849712cd 0x29ca254c46f1069) (w 0x19ba25cc23b0ac6 0x3140e644bd9046 0x19f409e83190642 0x1d043c185fb034e))))) (q (q (q (q (w 0x12e4499809b0d0e 0x123c2c784bd079e 0x73603d80a303aa 0x2bb43b080ad161d) (w 0x19ac0e686668633 0x21c20e6c07b094e 0xc6657683190fba 0x1ec07681cd0cc9)) (q (w 0x1ec07686648643 0x1a94249803081db 0x1ec0e68321094f 0xfa4337828b039b) (w 0x140411243218cde 0x3040d381ab13a2 0x46459889eb13f6 0x1e5c33483cf091e))) (q (q (w 0xc842a581cd00f6 0x22fc50943e9883e 0x28941c644bd9112 0xea41ab810d097a) (w 0xde42c7854f07a6 0x10a4223807b091e 0x7341f48321079e 0xb32190c6670646)) (q (w 0x192c16643e98f82 0x9841bf44c39616 0x1aec03089f886ff 0x132c2408476898b) (w 0x102c23082510b4a 0x1ec190848f0cd2 0x12060ef857288ef 0x137c32682610895)))) (q (q (q (w 0x1ec205854b06fe 0x7360e6832108ee 0x19ac0e680ef0641 0x21bc367886a839b) (w 0x129c0e680ec8643 0x1dea076c07b039a 0xf4441741cd911e 0x3b607686628897)) (q (w 0x1bc06185cf00d1 0x141c20344778b7a 0x269c1a689f6880f 0x219408987d505b2) (w 0x2c5428585f5000e 0x1840e887611486 0x2d443a8323133e 0xd36000869c800f))) (q (q (w 0x18bc332824f0cdd 0x1a242c0424f81da 0x19ba253c3cf0f4a 0x94431786651016) (w 0x184249813c89a3 0x12e404d89330d0e 0x13761e780a303aa 0x16d42eb8af9109d)) (q (w 0x148c2b186350c76 0xf3c2bf84a70f46 0x174c2f9823e894f 0x884560813901fe) (w 0x17d41b240ff894e 0x137407f422188f6 0x17f207fc3cf0442 0x4e408b82570106)))))) (q (q (q (q (q (w 0xf3c110858102d6 0x6a2041c14f02a2 0x4e402881170132 0x884041816702da) (w 0x124c26e80ff079e 0x20e249807a80a3 0x3b427e858f00a1 0x14633384d100f6)) (q (w 0x1ea04cc02302f9 0x39402a40ff898a 0x12cc21e863b0c6e 0x13f42bf857d078a) (w 0x26202ac331059e 0x26626083e70216 0x8e40e28271092e 0x14d403d854f00aa))) (q (q (w 0x168c2b782cd0aba 0x102c2a5881311ea 0x15607682b50cca 0x102c2d284e101fe) (w 0x14415a866510b6 0x204a07fc25101da 0x2d1409cc54b0816 0x94402880ff02be)) (q (w 0x2ac4c2405181da 0x212c10984cb051a 0x3fe2a581190562 0x206c07f80a50b49) (w 0x1ec076841f014b 0x12e404d8686829f 0xb320d4c3cf0e82 0x139c29a856f0132)))) (q (q (q (w 0x2c8425185a50b46 0x8840d4854b01da 0x163c07f816f079e 0x53c03d80ed09fa) (w 0x66204cc41f00a2 0x26207fc9f3120a 0x266018866504c2 0x15ea0a7c1d51265)) (q (w 0x19920b6c57f02da 0x107c0b7c0ed1642 0xc404c815f0cca 0x2940af80548133) (w 0xc4332840b0272 0x14413080ed00f6 0x1992028c0830132 0x17ea04cc031093a))) (q (q (w 0x28c25c81a90302 0x262051c3cf10a2 0x1ccc16640838106 0x5bc1f684150852) (w 0x69424a819708da 0x19941e7808309c2 0x144127858f0146 0x14601880ed00f6)) (q (w 0x199a041c4c70bc9 0x14603d849300a2 0x55c2708acf00c9 0x57c130805480cb) (w 0x1994205824f1642 0x14602882b501da 0x15620580651641 0x1962c7889504c9))))) (q (q (q (q (w 0x11dc3d881cf0ca1 0x176c03282350026 0x3b427e858f0a96 0x1ec08c80510912) (w 0x2744130897e8027 0x4c34980b51326 0x1ec34b84890232 0x1692009c0510d2a)) (q (w 0x138403d809981fe 0x28e009841f01da 0x4a04cc4e10131 0x4e05180ed107e) (w 0x8d412881c504e1 0x19423085db0936 0x3b427e858f0a9e 0x1ec02886970912))) (q (q (w 0x264c196818c80cb 0x4640328693016a 0x4c03d86970912 0x15441f405180a2) (w 0x4c07680511176 0xe4c0558b0c8027 0x4c1a8854b071e 0xacc3c485a080a3)) (q (w 0x10c1cc4055851a 0x1540fd40659436 0x33406787b510ce 0x4c1a8854b06b6) (w 0x1e541f284a480ab 0x6cc130854080f7 0xf423840a3837a 0x11c201ec2a91436)))) (q (q (q (w 0xf41cc80650072 0x272c19f808e80cb 0xe423881a50392 0xa841cc8043007e) (w 0x25a400983510a96 0x229c3374039845e 0x199c4a8864c807f 0x11413080e101d6)) (q (w 0x25a414683090552 0xf1404a8b248087 0x2f41858435001e 0x47c19184a90176) (w 0x19a437687830cce 0x10c1cc80ab033e 0x4c1a8858f007e 0xfe335854b12d2))) (q (q (w 0x10e01f895b0cdd 0x30c0f9807b0ecd 0x54c15f850b018a 0x1bc1cc8601051a) (w 0xd441ad854b0156 0x11624f83230026 0xb140c981210b71 0x25c33c83d10792)) (q (w 0x5e425484350e6a 0xd6c2c786ed0f06 0x127c19181d50026 0x1bc022866880df) (w 0x199c176896906f2 0xfe335803f0086 0x4c01f839b00a1 0x10e05383be807f)))))))) (q (q (q (q (q (q (q (w 0x514255802108a9 0x16a4265819d0a06 0x814202824b145a 0x2ec00780a9020a) (w 0x28c01e80650732 0x25a41a8854b0a9e 0x86130822f0026 0xa3415688730f31)) (q (w 0x10145558a2c808b 0x3c0548105066e 0xfac02283990176 0x152c19180210072) (w 0xa2c06b896906a2 0xe601f8013045e 0x8419383050ca9 0x86009822f01ae))) (q (q (w 0x225c1f58353001d 0x152c01c80430042 0x8bc14580d706a2 0x863358013007e) (w 0x18e43a0892d0899 0x140c2658a4a8073 0x21844f88452807f 0x2c9c17582cb15fe)) (q (w 0x14d42b782cd0596 0x94408888368087 0xe6405586ed0f06 0xd442a584ed053e) (w 0x10433740458026 0x19601080518026 0x17bc05886eb035d 0x604254838913b6)))) (q (q (q (w 0x16a425784cb0a12 0xc8c0ea858f007e 0x10c01fc03904a2 0x116402280130a96) (w 0x199c33580650042 0x4241ab40439292 0x10c010839b0026 0x298c1c640438026)) (q (w 0x10bc22583ad02d2 0x28b2022c3230e76 0x39c137864d0346 0xde4337804501ca) (w 0x104021822f0b1e 0xd4401082a504c2 0x19ac333854b0026 0x2bc43e083068083))) (q (q (w 0x277a022c3510736 0x23840f0800f0252 0x20742298aff0ade 0x11fc0848075088e) (w 0x8402180450082 0x8600983510a96 0xaac154891f01c5 0xcd403140418612)) (q (w 0x1bac007864d151e 0xe6405580bd0176 0x12644a382cd0082 0x4c1a8826111fa) (w 0x842a5888b02b2 0x1f743c140418cce 0x840b880408087 0x6dc16484388083))))) (q (q (q (q (w 0x43c273859f0ae2 0x1162a5839b06a2 0x10402282e10321 0xe2a010c0130042) (w 0x15a42a58a03113a 0x229a020c6b30d5a 0x22743bd404592b6 0x11435d86c11406)) (q (w 0x4c1a8854b0082 0x1d72020c0210926 0x32c2fd87ef078a 0x19f41cc80ab0dda) (w 0xc8c030828d160e 0xd442a5858f0ef6 0x84249814f0026 0x18dc2fc875c808b))) (q (q (w 0x2b43ee89ab1166 0x4645018061027a 0x53c2a280450d6e 0x199c010849303aa) (w 0x19ac02280510082 0x99433440418cce 0x26401084930042 0x19ba020c0410042)) (q (w 0x5e42fd40459042 0x20d441d85fa80a3 0x6c1e28b4d02f2 0x2ac18780cb10c2) (w 0x2c54146827b0732 0x163c191877b0c92 0x18400983510a96 0x21bc02a40638042)))) (q (q (q (w 0x19aa02ac02100c2 0x84249804500c6 0x1e7c02a40458082 0x124c44581c5046a) (w 0x11402080210a96 0xd5406540418cce 0x8447b806104f6 0x4ac14688e50156)) (q (w 0x107c009854b0082 0x22d454e81d88043 0x5600a88930ba6 0x10b418a82b70bd9) (w 0x62c56a87948083 0x296c00a8794808b 0x19c402080a1019e 0x33c02b804f14b6))) (q (q (w 0x56331802113ae 0xda2020c32f0599 0x2d0406282c10502 0x1b4c0ea8427079e) (w 0x10dc1b240558f1e 0x133401c40638136 0x18a032c87f04a6 0x1ea402a8ab902ce)) (q (w 0x540ea89d70da6 0x8c22b40158cc6 0x8e25d810302fa 0x2814017807308f9) (w 0x11644eb87a901e6 0x540ea89490fee 0x198436640158cc6 0x1b4202ac55f0646)))))) (q (q (q (q (q (w 0xbd425a406f8b16 0x4cc3bc8ab70a16 0x11423789a9026a 0xc8c33e87950316) (w 0x10a41b288df04fa 0x15203dc0a10646 0x1a2c03d87570eba 0x69c55b40558cd6)) (q (w 0x2b5c0f8407b89aa 0x107c1f9408f83de 0x26e39882cc8133 0x147428a853509d6) (w 0x29616584508147 0xf14044c08906dd 0xb32067c0730163 0x12dc36b40d7859e))) (q (q (w 0x113a071c447092a 0x1b8429a891d0052 0x240a014c4a1096e 0x151c2a940ff81ce) (w 0x41610d855a8207 0x12dc051410f848e 0x1cc33340a38dc2 0x246412a808e823f)) (q (w 0x120c15f412183aa 0x15dc09086688257 0x2c433180a10012 0x4ce10d83cc8243) (w 0x3e2090c5470242 0x4d634a80f98232 0x1c4a06fc21b01bd 0x4e63ca83e5047a)))) (q (q (q (w 0x53e15f805d02c9 0x2c609080b1023d 0x2661e280990ce1 0x47e14882970e89) (w 0x199c0588099019d 0x2c612e82748133 0xa0a051c56b0145 0x26433640cf803a)) (q (w 0xa94084800e8133 0xa92090c3510a9a 0x2740f841578a9a 0x160a067c283019e) (w 0x2cda0afc4030812 0x151c09941698502 0xf141cf88ec82df 0x26420680990cda))) (q (q (w 0x574036807c8133 0x3c37c80d50602 0xb2c223810908ca 0x26f40c7407d8392) (w 0x17920b8c255030e 0x1f740bec23b047a 0x61e050867a8303 0xafa0c6c54b0e05)) (q (w 0x18a43c7418f806e 0x8ec5768ab9015a 0x2ada0c8c0a10e6e 0xc541fe4193899a) (w 0x64e0d681928333 0x19b20cec23b1401 0x23c48c416f82de 0x19a40d1c2c703aa))))) (q (q (q (q (w 0x2842bb83230012 0x1aea0d4c39d0cc6 0x68c0d6c0090322 0x6720d1c3230142) (w 0x20cc39b884907e2 0xb1c0d1855f0fd6 0x299c05081a9035a 0x24191839d0cc6)) (q (w 0x4540bf813c8347 0x5fe0d1866a822b 0x4ae0958297068d 0x18409582910f21) (w 0x1a5400486ad0142 0x246a095c39f073a 0x68e34a80a106f2 0xc740d187bb06c1))) (q (q (w 0x1a5435680a1062e 0x24533812b073a 0x19c40bf839f0d5e 0x4ae336809902de) (w 0x5fe0568ac30c71 0x5ea0d1c39d0cc5 0x190c13185350aa2 0x5ee0c6841f04c2)) (q (w 0x20642d2842109ed 0x5ea0c6c41f04c2 0x3941b2827b0e02 0x5ee0d180a110d6) (w 0x8440558a970319 0x2435681d50232 0x4ac0bd816e831b 0x37a095c66d0132)))) (q (q (q (w 0x37e095866d0a8e 0x10a41fb84b1068d 0x5ee19186bd0d2e 0x46410880ab0399) (w 0xc8c0bd88bd03aa 0x5ee33180a10012 0x68e2a3877d0729 0x10a41f689171635)) (q (w 0x2ac065809502b6 0x6a619180610346 0x52603081490345 0x6a4004849902f5) (w 0x280c2a2818082f7 0x6060ea879513a6 0x26406f817b0cd5 0x2da0bdc12b0cda))) (q (q (w 0x241c0af40b7952e 0xac33680b70812 0x2de336817b0cce 0x4d635681350d69) (w 0x2dc02d815f8012 0x19b4095817b01be 0x1af40c8869680b7 0x103407783da8323)) (q (w 0x75408c82110156 0xdec01580090322 0x4ac04c815f00b6 0x2dc33680df02f6) (w 0x5ec06f818d0057 0x9ac261405b8cda 0x85c205838f0e2a 0x4ac015805b0012))))))) (q (q (q (q (q (q (w 0x8e40c3402b8cda 0x4bc045405b9506 0x128401540b7828e 0x16c34b40df8cda) (w 0x223432b405b8012 0x21ac39b80e70472 0x28446c805b0d76 0x38202dc0090d2e)) (q (w 0xa40d082df155e 0x1454126880d04da 0x23640dd8a830a3a 0x13f400486f30d3a) (w 0xa62a388070b4e 0x108c01480f90ce1 0x4640ea82110156 0x169c2a3880700b6))) (q (q (w 0x4ae0c0869e8053 0x19ec11c888d15d5 0xa409580f911b2 0x151c403805b0012) (w 0x37c2d389d70b4e 0x19b4015816f0132 0x2428b81348053 0x19b401484a10b4e)) (q (w 0x1472014c16f0056 0x12ec29a856f0136 0x7b447e8aa3038a 0x19b401580290942) (w 0x134c1fd87ce8053 0x22d414a82be8057 0x1b74162809711e6 0xc8c2128a9913c6)))) (q (q (q (w 0x2a64162405b816a 0x2d43ca80b911e6 0x2d40ea8ac48133 0x111c052409b847a) (w 0x1c6205cc4ab014b 0x37e25f87110df2 0x22c22881bd0991 0x19a44ae867081f3)) (q (w 0x204356412b8cd6 0xa409586648103 0x4be333866d0012 0xa4c19187910285) (w 0x199400486690906 0x4bc335866d0052 0x5342ad412f8cce 0x19a447d83a10436))) (q (q (w 0x2a8433441358012 0x199409a86630012 0x4be097866d0052 0xfdc527819d0f29) (w 0xc8c24181d307e2 0x4d63f5855f13a6 0x47c419860302a5 0x120c0e983f11126)) (q (w 0x47e09a87eb0646 0x19a2014c0290cc9 0x117209ac66d0012 0x944400415387ea) (w 0x199a0afc8a50dba 0x4d601481350efe 0x4bc10d841b0ce1 0x57a09ac1350cda))))) (q (q (q (q (w 0x72c10d83a113ae 0x4bc3368029021e 0x28c370410f826a 0x8a427382f08147) (w 0x4be45485431392 0xa409ac8fb0cd1 0xa6087866d0012 0x11a2057c0af037d)) (q (w 0x248c2ad410f8312 0x10620afc8070a5e 0x4be454812f11d2 0x193402480bb00f9) (w 0x19240908157151e 0x114c13d8ac710da 0x19a44a482cb088e 0xa403ec3510cd6))) (q (q (w 0x153c1d386670cde 0x5ee014873501e6 0x2b6432480c70ecd 0x9ec1e2807d0d82) (w 0x2541a8877306e2 0x5ec33280290cce 0x7540f7873501e6 0x19a405c8a1e80fb)) (q (w 0x2e639a80f30ce2 0x1f20bdc2551201 0x29a4359407d8172 0x11c1b886c10d8e) (w 0xdc54983830686 0xe9c10881850bba 0xde413480b5114a 0x1cd400c854f00fa)))) (q (q (q (w 0x7540f78097012a 0x63c10840478052 0x17943ee88b50b62 0x194191803904aa) (w 0x1940bd407d83aa 0x57205cc039093e 0x35407580e100da 0x21b409086590176)) (q (w 0x119413d8ac70df2 0x1a94165844708a6 0x252407980b90d6e 0xa40ea81f102ce) (w 0xc8c237807c80db 0x123403ec097013a 0x1b6014806d0cd6 0x1f423780b903e1))) (q (q (w 0x1b456c86c10646 0xee2036c02903aa 0x184c38440d58d0a 0xc1f1852b0572) (w 0x10d405c86150c8a 0x3542f281550bd6 0x7c42af800506be 0xa41ad894903aa)) (q (w 0x5ee01b8b128173 0x16c43ee88b50422 0x25240c0c5e50c06 0x1405c809d012e) (w 0x1b41af855f0476 0xa40ea867101aa 0x10a036c66706b6 0x5c2021c5e514ba)))))) (q (q (q (q (q (w 0x11a05cc1d50cee 0x64231404780da 0x1cd40f786930d3e 0x23a036c1d50da6) (w 0xe403e82990172 0x1a94349848d0646 0xa400a81d501aa 0xa400a806d0ce2)) (q (w 0x22ca023c667008e 0xc8c03284cd14ae 0x1cd400c848709b2 0xa40ea81ef012e) (w 0x3443ee85c280db 0x94c11383f10dda 0x1cd400c85670c3e 0x1f60ea81ef012e))) (q (q (w 0x902036c06d0cd5 0x47c191806508de 0xa40ea848709b2 0x1f7451b8892811f) (w 0xd6c047866a8173 0x11e456a408f80da 0x1a4c03280a10f52 0x1b404780150d4a)) (q (w 0x121c0ea84d9027e 0x5d2032c6710052 0x6404b88b302d6 0xa40ea873503de) (w 0x121c26c80448033 0xa4266887f03aa 0x236c10a80ce80db 0x13cc0748a5f0af2)))) (q (q (q (w 0x324036855f0fd6 0x172c2f286030032 0x1364266887f0bd2 0x1a0c01481d5090e) (w 0x283c0ea84d90bca 0xa4266887f090e 0x23e0b18a8680db 0x136443f801900da)) (q (w 0x19435786b5099a 0xa4023848703aa 0x14ac4dd834e808f 0x19607e85cf088a) (w 0x33e26983f70b2d 0x34602b801d0c91 0x3f645c83ed0f69 0xa5c08fc04f057d))) (q (q (w 0x20c405c873a82c7 0x1fa05cc0610926 0x8cc122824d0df2 0x25c52b868680ff) (w 0x83c06582530b2a 0xd441cc80ab0422 0xfb421280550cc6 0x1dec146832300c2)) (q (w 0x124c24f80b903aa 0x21844eb40558052 0x187c1e28045012a 0x19a42a680550eb2) (w 0x1ec030864904f6 0x16433280290926 0x11c33780290926 0x15603e8076808b))))) (q (q (q (q (w 0x8ec0be83191645 0x1142af81e500aa 0x1842498649093e 0x116014804700f6) (w 0xc8c2498b090e75 0x19ac022867080ab 0xa42498b3c808b 0x11c022867100b3)) (q (w 0x5ec09d40458cce 0x17a40f586050b6e 0xa4249875d0afe 0x69c52289e4808f) (w 0xa401086e680f7 0x11341b3811e82d7 0x2d404b821102f2 0x1aa40ea80390772))) (q (q (w 0xc8c246802102d6 0xa402280ed0052 0xfc13d8a6e823f 0x1a8c1c6854914c2) (w 0x123401080ed0b1e 0xf1439d83ed15f6 0xfe01487670792 0x1cec57d848d00b5)) (q (w 0xfc01487670792 0x842a7811f074e 0x199201fc029008a 0x14202dc0290042) (w 0x75401c80b512de 0xa43ae8323091a 0xfc02d858f084a 0x26201cc045023e)))) (q (q (q (w 0x1d641e483d10136 0x47c2c7805b0072 0x19ba01cc66b008a 0x84076803f8dce) (w 0x602028c029008a 0xa4249807702fe 0x1f643ae407783aa 0x127c03b409987ca)) (q (w 0xa458a84930cfa 0x9ec02880990646 0x3b41ad858f0c92 0x153c0228021074e) (w 0xa401c849300c2 0x3141c140398cd6 0xfbc21881f70892 0x121c1918963057e))) (q (q (w 0x199433582930052 0xe4022802100a2 0xba449740398052 0x7541dc80b50336) (w 0xc741a58622808b 0xafc0fa8385062e 0x31c3c1818506ce 0xee405a88a5012e)) (q (w 0x2c7a028c029091a 0x199a03bc28f062e 0xb8c20740398072 0x1b641c188c30696) (w 0x2d4452838103ea 0x2661498029091a 0x26e4e2840d0241 0xe2063c0010d51))))))))) (q (q (q (q (q (q (q (q (w 0x10a08fc66f0002 0x66c1c380050432 0x486338855f05c6 0x172c1f1805301d1) (w 0xf9455c85e90086 0x157c002835f091a 0x12c51d40538052 0x83c2ee8071006e)) (q (w 0x27404b80c10f06 0x12342af800500a6 0x19c4025c02903aa 0x10a029c1210846) (w 0x10e3ca8ab9047a 0x14e01c8053023d 0x19a2090c35106e1 0xdcc09083e107d2))) (q (q (w 0x2544eb839b06a2 0xf94041412190d6 0x24408b84f88107 0x25c0608783041e) (w 0x2460ea85450106 0x1842af807b05c6 0x47c02980390242 0x14e3388029091a)) (q (w 0xf5409d81e90761 0x16c43108b13006e 0x17942f486030c2a 0x25c0308029091a) (w 0x1840f282e3008e 0xde04b8029091a 0x1b2029c0530cc9 0x23c00c40c18846)))) (q (q (q (w 0xa424680c102a2 0x1f242ce4019899a 0x9540dc8317063a 0x108c00c848d04b2) (w 0x6602980390052 0xe400c80010d8d 0x157c171806c8033 0xe400c84230ce2)) (q (w 0xee400cc05b00a6 0x1b1a029c019133e 0x1b1a02dc001027e 0x1b61bc8b430022) (w 0x6401c805b00a5 0x267c1dc40538052 0xe402984230132 0x9a433740538032))) (q (q (w 0x3060148019011f 0x1e8447980c3037d 0x30414984cd0536 0x64018803900da) (w 0x14c04e8029091a 0x12e025804480db 0x1d2c30786310579 0x123401881e50183)) (q (w 0x186c1d8411f8052 0x47c01b80b303ae 0x25c04e8031008e 0x79403d82e305ee) (w 0xa4246855f00c2 0x14402240378096 0xc742568406808b 0xc408f80c10ac6))))) (q (q (q (q (w 0xa403b8061091a 0x108c01b8670808f 0x64029806d0072 0xb4c0e0811e806f) (w 0xc42af82f70d92 0x19c40148293091a 0x27404b806d006e 0xfa01bc01900a6)) (q (w 0x6401b80ed06f2 0x108c022404b8052 0x6401b80390b1e 0xa426f864c808b) (w 0xfe42bf4051808a 0x11c1d585610666 0x153c24b87b70472 0x25c04e80290b1e))) (q (q (w 0x11402880f1133e 0xe400c80370096 0x108c04c804a806f 0x6600c80370072) (w 0x3a01bc0c3015d 0x2944048403982ae 0x6600c866a808b 0x15d4074831f0575)) (q (w 0x1d7431d85f8808f 0x267c0e8800d11e6 0xf7c02081c6801b 0x3ac44680df0df2) (w 0x3cc502866e8083 0xc9407e404b8316 0xd442a6805181ce 0x14e02e86650cce)))) (q (q (q (w 0x203413381270fc5 0x72c2c9804100fe 0x1934337804185c2 0x14e00c866900a6) (w 0xa435680150d45 0x1a5400a869280db 0x2814354407f8052 0x641d18029002a)) (q (w 0x1fc3c780f300da 0x9435d405380a6 0x26619586648123 0x1be2057c01900a6) (w 0x1b4c11c82750046 0x72c012834d0dee 0x2bc04882e10846 0x1a8a029c0530032))) (q (q (w 0x19c2057c6bd0042 0x199401480b38042 0xa4151806c8183 0x1b60148a3d0122) (w 0x224c1cc82d71159 0x10bc05587dd07da 0x39c19286eb1172 0x104326866700ba)) (q (w 0x12c04e83510a9a 0x19bc00c805300da 0x38c35940418cca 0x5407186a88097) (w 0xa4020807f0096 0x10600c805300da 0x4354839b0135 0x2460ca822c8097)))))) (q (q (q (q (q (w 0x574002821f0481 0x8e41b180230a42 0x1b4c3c783e301f6 0x10ec050847f005e) (w 0x1aa434e854d088e 0x1b4020804b0122 0x19c2011c0530032 0x84354402f87ae)) (q (w 0xa401780418d8e 0x640118029015e 0x1fd2011c029011e 0x4ec47b8111051a) (w 0x281454080f304f6 0xbe0308493096e 0x19a401480230032 0x18ca011c66f0cca))) (q (q (w 0x23c011404b833e 0xfc428940238052 0x2bec431859b09b6 0x109c03240538abe) (w 0x1cd4397809d012e 0xd7c0ea855f0f2a 0x184c161870880cb 0x25c021406d8c22)) (q (w 0x1854295806d0006 0x19411d817d02aa 0x7541c4863d00a6 0xe2af800506be) (w 0x18f431f82e90191 0x141af80530336 0xd6c00140438abe 0xf3c55c80628007)))) (q (q (q (w 0xc03f80a10f1e 0x13f4011866706be 0x11402140038032 0xa4249806101ea) (w 0xc011801909fa 0x2a2409e40038cce 0x1d92021c55f108a 0x2ae411c827514ba)) (q (w 0x1b4c0e58a9707ca 0x108c00c866313ae 0x8c2af800506be 0x199400c80030656) (w 0x15144eb8082808b 0x10c07a832b03aa 0xc01180190cca 0x11403080290926))) (q (q (w 0x172c02780468007 0xcc1b383fb1516 0x1e0c02580710b6e 0x1404e80971316) (w 0xee41af80b5114a 0x6427e855f01aa 0x32002c0030046 0xc011800509fa)) (q (w 0x17402840038032 0x360598664800b 0x62011c0030181 0x8c1bc8669107e) (w 0x13ea001c0030ce2 0x14741818ad10146 0x19bc16484b70a2a 0x540e5858f08b2))))) (q (q (q (q (w 0x199401480030032 0x236413c40158cce 0x1b4c11c82c904ea 0x9404c86f70d3a) (w 0x72c211858f08b2 0x3400a80030032 0x8ec03e40158052 0x960ea8a288047)) (q (w 0xd7c012819f0869 0xa40ea848709b2 0x109c51987568067 0x3141f182c10636) (w 0x9406480330fba 0x75424384d90bca 0x8e014802306be 0x1d5c3e7845f0761))) (q (q (w 0xc7c3068a331492 0xf8c15e82c10522 0x3243ee80c501d2 0x17a42f280330b96) (w 0x75424384d907ca 0xeca019c02906be 0x21fc59982db09ae 0x9411d8a4d0eba)) (q (w 0xd7c01180330142 0xa424381d509b2 0x6400a800309fa 0x4e425988a0802b) (w 0x664160831b084e 0xe1c1f180570c76 0xf9424388b30bd6 0x1e540c5816703aa)))) (q (q (q (w 0x5406040238052 0x964e386b2802b 0x1e52019c13f0051 0x75405a818b1682) (w 0x229458180228087 0xa414989a5090e 0x16a011c4fd0086 0xa4243802511aa)) (q (w 0x67c0b38746804b 0x269405a818b0f2a 0x8c012404387ca 0x43c43d40238086) (w 0x1e84292834b05f2 0xa4c24386d90ff2 0x27401b8029134a 0xa4c27e80330046))) (q (q (w 0x5401484870062 0x30200ac0030032 0x6600a800300b2 0x62011c6130a55) (w 0xe001801511f6 0x1ad200ac0c70d41 0x10400a80210002 0x6620e8ae2802b)) (q (w 0x254a010c0130d3d 0xd24043402587a2 0xce00184808053 0x10ec1888aff02ba) (w 0x1534223846d032e 0x23400740378006 0x22c01d8041855a 0xb240e581e7028e))))))) (q (q (q (q (q (q (w 0xee001822f00ea 0x3e41de87e9001d 0x42417f82e7126e 0x153422382cb014a) (w 0x10e001822f00ea 0x104c13081c306fd 0xf41ff83dc808b 0x244c44b839906d6)) (q (w 0xd641a88827017a 0x7f40ef824915ce 0x8bc10280a9001e 0xc03a894308b6) (w 0x4a43f4814a807b 0x2a4007803d0596 0x116c1248359040a 0xc03a8943045e))) (q (q (w 0x1f1a01ec03f0cde 0xe2023c329132e 0xe61a88289158e 0x107400c81571635) (w 0x36420b86fe8097 0xdb4079801e809f 0x1c343f3870f0a6a 0xbc00184b71286)) (q (w 0x11a00fc03d0cde 0x192406886d105b2 0x184245866b099a 0x48c101402f8926) (w 0x12c00c810d0156 0xc1a8886115a2 0x12e035804e8033 0x29c18781e30732)))) (q (q (q (w 0x9ec1ff86f90032 0x1dec32480eb051a 0x111c002866b0c9a 0x250c01786690a9a) (w 0x124c030835106b6 0x4400f800d0006 0xf0a002c03d0cde 0x110c22d80e100d6)) (q (w 0x3cc05583ed04a2 0x1f1c09882b108ce 0x133408c848b0652 0xc249854f08b2) (w 0x23dc05d889a805f 0xd4413d8ac70072 0x12c0ab404f8a9a 0x2a4065800f0156))) (q (q (w 0x15341a88095014e 0xa7c568404b8006 0x1be4025801910c2 0x1ab4223804f07fe) (w 0x17c32a80eb005e 0x153c00089430d5e 0xf424980610cde 0x54001801f000a)) (q (w 0xfc3378011000a 0x46054815a800b 0x155a002c0050cd9 0x560018005009a) (w 0xafc08880490295 0x257436340198b5a 0x199401d81430d82 0x2435d837b002a))))) (q (q (q (q (w 0x97c332401f800a 0x7c0028009002a 0x534005815e803f 0x7e417e402f8006) (w 0xee00180670a62 0x1aba01ec58f0255 0x24017803d0102 0x1401d80150cca)) (q (w 0x90c448403d803e 0x2409a403f8006 0x1400a8665007a 0xbc0978af6807b) (w 0xc8c00c402f8012 0x53438f86c30906 0xbc47d80750016 0x7c01e80030526))) (q (q (w 0x6600280150cca 0x150c47d800b0799 0xf401d80190d6a 0x1400a8665003e) (w 0x1400486690006 0x5600183a4800b 0xb2c05281b508a5 0xc03a80050aee)) (q (w 0x7e0d98a2c8033 0x270c4e08359028a 0xe2017c0031226 0xe600c82ff08b6) (w 0xee0f080a70401 0x51c05b81250081 0xb2411781cb03ce 0x19ac01ec00300ea)))) (q (q (q (w 0xdc01e404188b2 0xdc02186b6806f 0x199402080050aee 0x1bac51880fe806f) (w 0x94c0b2800310da 0x2fc49584cd02c6 0xf62af848d0646 0x19a422382cb0071)) (q (w 0x1403a835b007a 0x1994333800309fa 0xcea01bc00d006e 0x19d201cc0b502a6) (w 0x4444d78211012a 0x72c04581470092 0x8bc05a80750592 0x193201ec66b0006))) (q (q (w 0x2d4375822f060a 0xde3338003006e 0xc04982ad0c81 0x4600180108083) (w 0xbc02080bb001e 0x1061a8839b081a 0xdc03a822f0cca 0xdc201ec03d0006)) (q (w 0xe6c1e2802f03c6 0x19941be822f06a2 0x9541f6800306b6 0x1403a892b0fd6) (w 0x10c332402f8006 0xbc00285770cd2 0x1d4020402f89fa 0x9ca020c003045e)))))) (q (q (q (q (q (w 0x1aac1308277003e 0xbc11780ef0082 0x27640b6401f8006 0x25841a584cf1516) (w 0x46c3fc825b0706 0xbe24682930db2 0x5640b9822f0201 0xb9c22d84c90786)) (q (w 0xb2c052801905fe 0x1d40028577088e 0x19a200cc00309fa 0x2d400c835b005e) (w 0xdc211803d003e 0xea00cc66d000a 0xb542d9401f8006 0x18ac30c8022805f))) (q (q (w 0x204436584db0c7a 0x2bc011c55f0462 0x82c10481190226 0x21ac066808508ee) (w 0xde00180610926 0x27e408a81610361 0x18424981190916 0x1a42ea82828077)) (q (w 0x1e4521801d0aea 0x46424589f90076 0xc2af80610926 0x1401b8669003b) (w 0x19c201dc00d06b6 0x82c10489f30046 0x21423b81110226 0x141ad886b019a)))) (q (q (q (w 0xec22c80610926 0x1d5443040238006 0x1be4027804b1502 0x111c03080050c9a) (w 0xc07380e508da 0x1104333403d8cca 0x34072803d0cca 0xda011c03b0046)) (q (w 0xe6c10e401d803a 0x8e011866a806f 0x123c24580d1008d 0x13cc11184668077) (w 0x46424584cd01e6 0x8c334803d891e 0x8c27e8131000a 0xa7444940418032))) (q (q (w 0x1cbc1e0837d023a 0x187c2f540438006 0x2c540218425004a 0x8c402a83230ef6) (w 0x1842af81e500f6 0xdc3334025891e 0x8c1a8854d004a 0xcf2011c459000a)) (q (w 0x1b2c0bb8a490a02 0x21423b820b1022 0x157c0f2886b019a 0x96001848f00c2) (w 0x6402080230cc9 0x15d454a4023801a 0x15d4521403793b2 0x1d5c0b685b305aa))))) (q (q (q (q (w 0xdc020c4930abe 0x124c03082310072 0x2d44c5855f06b6 0xc8c59a4037800a) (w 0x179c2e3403993da 0x3340f2803901d2 0x123c015806100be 0x642af898b006e)) (q (w 0xae0028023016a 0x19ac1bc883f0ce1 0x6401588fb0cd2 0x12b411240378046) (w 0xddc0d3874b078a 0x2c54003827b0036 0x21d41918649074e 0x2d41bc835b0846))) (q (q (w 0x1dc47d8061091e 0x199c001899f012a 0x1400c8023006e 0x1524022864c800f) (w 0xac00386690ce2 0x394247805f11f6 0xdc05a8061019a 0x19b400180190046)) (q (w 0xf041f88040800f 0xc24980610462 0x1cbc2088a1e8033 0xe5c58d88c08037) (w 0x1c1ce81028047 0x6cc080402b8cca 0x41411b822b145a 0x53400f81e7001e)))) (q (q (q (w 0xc00380750016 0xd44011866a8017 0xe7400880090a8e 0x243348005000e) (w 0x524361400f800e 0xeec44080950722 0x108c04483eb050e 0x1c1ce83510aee)) (q (w 0x16001800f000a 0x4600183910d69 0x7e00188a3000d 0x3c00f80050021) (w 0x1c1ce800b0056 0xc143918652800b 0x1a94242804d0232 0xc00380090d46))) (q (q (w 0x23ec015800b000a 0x1c00486690016 0x29cc06e8756800b 0x2e0028072800f) (w 0x10ac21783f1005d 0x14331400f90c6 0x7e313866e8023 0x1d40028011079e)) (q (w 0x157c00340238006 0xb24011801f0006 0xc002801100ea 0xf1406d800a800f) (w 0x14a43ef400b8006 0x16cc16c89b306ca 0x289c007872110fa 0x157c539816d0eae)))))))) (q (q (q (q (q (q (w 0x2c00884fd0cde 0x35c162400f8006 0xb428c89d509d6 0x10bc43788630626) (w 0x394058401f8fc2 0x15ac00f80031286 0xfc21f815d0aba 0x12dc31381bb0216)) (q (w 0x44003800b001e 0x1f92003c003000a 0x8bc1028249012a 0x19c2005c00300ea) (w 0x1e0028013000e 0x157c53982390015 0x4c33880110cde 0x11ec4d0400b800a))) (q (q (w 0x204408e85b10a02 0xf0451388930c72 0x5b424780cf095a 0x157c39787570032) (w 0x14008866f168e 0x4c33880030016 0x1be40a0400b800a 0x77c3d6815d0366)) (q (w 0x8140fe80950a72 0x1d41e28943045e 0xb44334400f8006 0xb2c1d4866b0cca) (w 0xd8413d82ff08fe 0xd64124809506ca 0x3c4a1822f040a 0x1d409b80050846)))) (q (q (q (w 0x1400986710006 0x1bc2698972801f 0x12c40658425015a 0x25b40b4835d0172) (w 0xf1c1e280610646 0xc4a1866b091e 0x132c29d80688033 0xec4df85d30cd2)) (q (w 0xfb41f88893051a 0x1a2c59683a902d2 0x18419187590ef2 0x4dc2bb84230cca) (w 0x3c00c866b091e 0x1c00880050016 0x1400986710006 0x151c56540078cda))) (q (q (w 0x1284001804d0682 0x2e0038423000a 0x1d40a683750681 0xc003804d000a) (w 0x2e005866a801f 0x74c28183f114a9 0x133419188490fd6 0x8cc32640198abe)) (q (w 0x1341e782850326 0x2a3c153401f8006 0xd1c04a84330cde 0x1343bd8291052e) (w 0xc008801f0802 0x157c00c8598803f 0x2453384cd003e 0x66004866909fa))))) (q (q (q (q (w 0xd4367809f0bed 0x4643bd8291052e 0x1ca00fc00300c2 0xc1e2867104fe) (w 0x299c0088005003e 0x19a400c84fd0012 0x2c0038009001e 0x2e001804c800f)) (q (w 0x28b2007c0030405 0xc12440118006 0x7e00183748033 0xeda011c003144d) (w 0xc451402b8006 0xbe00182dc805b 0x11b201ac00306f9 0xc03a40378006))) (q (q (w 0xee001822e8073 0x11da01fc00308e5 0x2c00a40038006 0x27d43a9812c8083) (w 0xf641b0404388ea 0x94c011801a808b 0x76c001830c8037 0x11e10682130a52)) (q (w 0x1892024c0070ccd 0x179414885b7116a 0x1a9a025cabf0bd2 0xec00a404d855e) (w 0x19ba027c049002b 0x72028c0490002 0x6c023401d88b2 0x8c44fc811502c2)))) (q (q (q (w 0x46424480610916 0x1440278379003a 0xbc56980428037 0x153424a8447000a) (w 0xb341728a80803b 0x9d4019850d0a1e 0x74272801102ba 0x153420680ef0df2)) (q (w 0x19a42238037032e 0x13c02880490036 0x145c3368379001a 0x145a240118092) (w 0x10447d86a68037 0x124008801b002a 0x140268016802b 0x4400d80150082))) (q (q (w 0x9c00740118092 0x56002852f0a66 0xce2008c0110cd5 0x237c1798525008a) (w 0x13343e38a0708ce 0x4641948003091e 0x18744ac83d4802f 0x12bc2da8023006a)) (q (w 0x1f3c43f800709e6 0x954266855f14be 0xa200dc0111256 0x12c06980ad03ba) (w 0x283c36788df042a 0x12bc0aa85c50bd2 0x13343e7887f09e6 0x14400d892b04aa)))))) (q (q (q (q (w 0x6e00884fd12d2 0x182c25e82390031 0xb142e686908033 0x94c269818312aa) (w 0xbbc0a7401d84aa 0x743e7833914f6 0x640bb825304aa 0x401d86bb07a6)) (q (w 0x144b4801b0d2e 0x12400884fd000e 0xfc0b7803906f2 0x600884fd000a) (w 0x149c14688790421 0xe7c206846708d6 0x6e18b8a3e8033 0x762e580e90641))) (q (q (w 0x8e0d581a70bd1 0x3a429582090199 0x191c30785c90aca 0x2ba407b831d0b62) (w 0x1d8408b81130bd2 0x184011801b1622 0x28d200dc48f003a 0x123c00b4029815a)) (q (w 0x1b2c269891a802f 0xf434b402f9022 0x13f42a78131000a 0x164410480028067) (w 0xf2c1da801d145e 0x1b2c0178177013e 0xe1e9848f1022 0x6e00e861b0035)))) (q (q (w 0x184014800304a6 0x1c02f8033002e 0x44247854f06f2 0x138a001c00100a2) (w 0x132c52484ff0a02 0x79440886cb02ee 0x4f200bc48f0abe 0x1864011852b040e)) (q (w 0x3a41d785c70b96 0x157c247807b006a 0x5c12985e304a6 0x9403d81e50462) (w 0xde4003805f00c2 0x144247854f0abe 0x153422384590002 0xec0110006)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14429446184),(1,126458266640505),(2,213),(3,97),(4,2040039),(5,2039993),(6,8456708182),(7,103366039732372),(8,112),(9,17114497145),(10,135805256827044),(11,2743306117879568650014254674134370935959265288),(12,75263934274178235428036646),(13,21103948884452861363523049879662379024),(14,118206023802964),(15,1112516665537921188),(16,116556689252436),(19,1044959372592316565),(20,5704409096),(21,131957301805245),(22,16711950551),(24,6980034645),(28,1351720),(31,131956899217448),(36,224),(38,9150598488138068197461),(40,124),(47,1116954836974510097),(118,140203840405625),(131,9408960995957629452448),(152,1117024664621465641),(153,16712122408),(154,15435751465),(166,16712015912),(255,136903559790678),(269,16711622696),(381,11073806377),(838,9150620954450769625110),(944,62125628530726),(1022,4685968447862754230310),(1255,495453140527923222),(1339,9076798001593164652694),(1441,9371959417022582866041),(1442,123709421158521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x94c03080290035 0x7402f8061002e 0xc22c84470a9a 0xde4003854f091e) (w 0xe00880510002 0x29da00bc02d0d71 0xb9c015800f002a 0xbec2298451004e)) (q (w 0x11ac0558443051a 0x13f400289cf08ce 0x103408c80110922 0x5c26684fd0262) (w 0x4400080490006 0x5c08c84cd0032 0x4424880030092 0x2433640018002))) (q (q (w 0x4ca000c0030002 0xe0a6821b003e 0x122007c1ff0d4d 0x560028001168a) (w 0x2d41a2803f0d19 0x1400a86a70d36 0xc000801109fa 0x1a9a001c0050072)) (q (w 0x198a00ac001002a 0xc24880150062 0x1d8200ac0050022 0x2c0778277034a) (w 0x46426687fd04a2 0x4d42a78491001e 0x4400180150012 0x1a6a000c0010092)))) (q (q (w 0x400640038042 0x360098b428013 0x3e35a80ed0d61 0x2633683790011) (w 0x3c006804d0005 0x14003801109fa 0x19c2001c0090002 0x3bc08340018002)) (w 0x4209800b04c2 0x30092 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h36 h44 h58 h59 h64 h76 h78 h79 h96 h100 h114 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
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
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596744 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1338 u122 122),(R Z2408 u15 15),Z3632⟩,⟨Z404,(R u36 Z1727 36),Z2652,Z4032⟩,⟨Z920,(R u101 Z1986 101),Z2863,Z920⟩,⟨(R u21 Z1131 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1449 21),(R u79 Z2428 79),Z3747⟩,⟨(R u12 Z475 12),Z1809,(R u114 Z2684 114),Z4124⟩,⟨(R u27 Z956 27),Z2025,(R u57 Z2924 57),(R u27 Z956 27)⟩,⟨(R u85 Z1171 85),Z2261,(R Z3259 u128 128),(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1524 u14 14) u32 32),(R Z2487 u128 128),Z3822⟩,⟨(R u12 Z566 12),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2795,Z4163⟩,⟨Z1017,(R Z2063 u100 100),(R (R u121 Z2945 121) u122 122),Z1017⟩,⟨Z1221,(R u101 Z2322 101),Z3443,Z1221⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u96 (R u79 Z1589 79) 96),Z2610,(R (R Z3944 u14 14) u78 78)⟩,⟨(R u79 Z775 79),(R u101 Z1934 101),Z2837,(R u79 Z775 79)⟩,⟨(R u21 Z1077 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3111 57),(R u21 Z1077 21)⟩,⟨(R u121 Z1271 121),Z2366,Z3517,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u27 Z1355 27),Z2413,Z3645⟩,⟨(R u65 Z434 65),(R u114 Z1758 114),Z2656,Z4043⟩,⟨(R u114 Z925 114),(R u101 Z1997 101),(R (R Z2884 u64 64) u184 184),(R u114 Z925 114)⟩,⟨(R u21 Z1142 21),Z2201,(R (R Z3207 u122 122) u128 128),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1475 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3757⟩,⟨Z505,(R (R Z1814 u97 97) u100 100),(R Z2698 u100 100),Z4131⟩,⟨Z972,Z2031,(R u57 Z2928 57),Z972⟩,⟨Z1194,(R (R Z2275 u76 76) u100 100),Z3263,Z1194⟩⟩,⟨⟨Z141,(R u96 Z1537 96),(R u114 Z2579 114),Z3866⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u101 Z1891 101),(R Z2803 u117 117),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z1038,(R u57 Z2074 57),(R u121 Z3036 121),Z1038⟩,⟨(R u96 Z1225 96),Z2332,Z3471,(R u96 Z1225 96)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u96 Z1637 96),(R (R Z2618 u59 59) u179 179),(R (R Z3954 u14 14) u78 78)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z1938 101),Z2841,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u21 Z1082 21),Z2154,(R u121 Z3132 121),(R u21 Z1082 21)⟩,⟨Z1296,(R Z2377 u78 78),Z3524,Z1296⟩⟩⟩,⟨⟨⟨Z35,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u79 Z2417 79),Z3666⟩,⟨(R u65 Z450 65),(R u36 Z1771 36),(R u36 Z2666 36),Z4049⟩,⟨Z936,Z2009,Z2901,Z936⟩,⟨(R u85 Z1156 85),Z2218,Z3225,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1487 85),Z2462,Z3773⟩,⟨(R u27 (R u12 Z520 12) 27),(R u36 Z1822 36),Z2769,Z4138⟩,⟨Z989,Z2051,(R u121 Z2937 121),Z989⟩,⟨(R Z1206 u32 32),(R u37 Z2284 37),Z3321,(R Z1206 u32 32)⟩⟩,⟨⟨(R u36 Z151 36),Z1553,(R (R u114 Z2589 114) u122 122),Z3907⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1906 37),Z2813,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1046 21),(R u121 Z2093 121),Z3098,(R u21 Z1046 21)⟩,⟨Z1231,Z2343,Z3489,Z1231⟩⟩,⟨⟨Z336,(R (R u96 Z1654 96) u128 128),Z2639,(R (R Z3960 u14 14) u78 78)⟩,⟨(R u96 Z823 96),(R u37 Z1961 37),Z2851,(R u96 Z823 96)⟩,⟨(R u85 Z1104 85),(R Z2166 u122 122),(R u121 Z3144 121),(R u85 Z1104 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2385,Z3598,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1435,(R u79 Z2424 79),Z3701⟩,⟨(R u12 Z463 12),Z1782,(R u114 Z2677 114),Z4120⟩,⟨(R u27 Z945 27),Z2019,(R Z2909 u128 128),(R u27 Z945 27)⟩,⟨(R u85 Z1166 85),Z2222,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1500,(R Z2482 u128 128),Z3816⟩,⟨(R u27 Z532 27),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u114 Z2791 114),Z4151⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z2058 u100 100),(R u121 Z2941 121),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u96 Z1216 96),(R u37 Z2291 37),Z3327,(R u96 Z1216 96)⟩⟩,⟨⟨(R u36 Z157 36),(R u96 (R u79 Z1582 79) 96),Z2594,Z3914⟩,⟨(R u79 Z771 79),(R u37 Z1911 37),Z2824,(R u79 Z771 79)⟩,⟨(R u85 Z1062 85),(R Z2112 u97 97),(R Z3102 u122 122),(R u85 Z1062 85)⟩,⟨(R u57 Z1245 57),(R Z2354 u14 14),Z3498,(R u57 Z1245 57)⟩⟩,⟨⟨Z373,(R (R u96 Z1658 96) u128 128),Z2644,Z4025⟩,⟨Z897,(R u37 Z1972 37),(R Z2856 u117 117),Z897⟩,⟨(R u85 Z1109 85),Z2170,Z3178,(R u85 Z1109 85)⟩,⟨Z1326,Z2394,Z3608,Z1326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1339 u122 122),Z2409,Z3635⟩,⟨Z405,(R (R Z1737 u33 33) u50 50),(R u36 Z2653 36),Z4033⟩,⟨(R u114 Z922 114),(R u101 Z1987 101),(R (R Z2880 u64 64) u184 184),(R u114 Z922 114)⟩,⟨(R u21 Z1133 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3192,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1452 21),Z2435,Z3752⟩,⟨Z479,Z1810,(R u114 Z2686 114),Z4126⟩,⟨(R Z959 u17 17),(R u36 Z2028 36),(R u57 Z2925 57),(R Z959 u17 17)⟩,⟨Z1180,(R (R Z2271 u76 76) u100 100),(R Z3260 u128 128),Z1180⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1527 96),Z2488,Z3823⟩,⟨(R u12 Z567 12),(R u37 Z1879 37),(R u114 Z2796 114),Z4164⟩,⟨Z1020,Z2064,(R u121 Z3026 121),Z1020⟩,⟨(R u96 Z1222 96),Z2325,Z3445,(R u96 Z1222 96)⟩⟩,⟨⟨Z179,(R u79 Z1595 79),Z2613,(R (R Z3950 u14 14) u78 78)⟩,⟨(R u79 Z776 79),(R u101 Z1935 101),Z2838,(R u79 Z776 79)⟩,⟨(R u21 Z1078 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3112 57),(R u21 Z1078 21)⟩,⟨(R u121 Z1280 121),Z2367,Z3519,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u27 Z1358 27),Z2414,Z3661⟩,⟨(R u65 Z437 65),(R (R Z1760 u97 97) u100 100),(R u36 Z2657 36),Z4046⟩,⟨(R u114 Z927 114),(R u101 Z1998 101),(R (R Z2885 u64 64) u184 184),(R u114 Z927 114)⟩,⟨(R u21 Z1143 21),Z2205,(R Z3209 u122 122),(R u21 Z1143 21)⟩⟩,⟨⟨Z88,(R u85 Z1478 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3765⟩,⟨Z512,(R (R Z1815 u97 97) u100 100),Z2753,Z4132⟩,⟨Z981,Z2045,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z981⟩,⟨Z1195,Z2276,Z3317,Z1195⟩⟩,⟨⟨(R u36 Z148 36),(R u96 Z1539 96),(R u114 Z2580 114),Z3868⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 Z1895 101),Z2806,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z1039,(R u57 Z2076 57),(R u121 Z3037 121),Z1039⟩,⟨(R u96 Z1226 96),Z2335,Z3473,(R u96 Z1226 96)⟩⟩,⟨⟨(R u79 Z331 79),(R u96 Z1638 96),(R (R Z2619 u59 59) u179 179),(R (R Z3957 u14 14) u78 78)⟩,⟨(R u96 (R u79 Z811 79) 96),(R u101 Z1939 101),Z2842,(R u96 (R u79 Z811 79) 96)⟩,⟨(R u21 Z1083 21),Z2158,(R u121 Z3137 121),(R u21 Z1083 21)⟩,⟨Z1305,(R Z2379 u78 78),Z3525,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u79 Z2418 79),Z3668⟩,⟨Z455,(R u36 Z1773 36),(R u36 Z2667 36),Z4114⟩,⟨(R u27 Z941 27),Z2011,(R Z2906 u128 128),(R u27 Z941 27)⟩,⟨(R u85 Z1157 85),Z2219,Z3227,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1490 85),Z2468,Z3774⟩,⟨(R u12 Z521 12),(R u36 Z1825 36),(R (R Z2776 u50 50) u53 53),Z4139⟩,⟨Z990,Z2052,(R u121 Z2938 121),Z990⟩,⟨(R u96 Z1213 96),(R u37 Z2285 37),Z3322,(R u96 Z1213 96)⟩⟩,⟨⟨(R u36 Z154 36),(R u27 Z1566 27),(R (R u114 Z2591 114) u122 122),Z3908⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1907 37),Z2814,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1050 21),(R u121 Z2096 121),(R (R Z3099 u122 122) u128 128),(R u21 Z1050 21)⟩,⟨Z1235,Z2346,Z3491,Z1235⟩⟩,⟨⟨Z345,(R (R u96 Z1655 96) u128 128),Z2641,Z4017⟩,⟨Z883,(R u37 Z1969 37),Z2852,Z883⟩,⟨(R u85 Z1106 85),(R Z2167 u122 122),(R u121 Z3150 121),(R u85 Z1106 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2387,Z3601,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u96 Z1438 96),Z2425,Z3703⟩,⟨Z469,Z1785,Z2678,Z4121⟩,⟨Z946,(R u36 Z2022 36),(R Z2910 u128 128),Z946⟩,⟨(R u85 Z1167 85),Z2250,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1507,(R Z2484 u128 128),Z3817⟩,⟨(R u79 Z551 79),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u114 Z2792 114),Z4152⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2059 u100 100),(R u121 Z2942 121),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u96 Z1217 96),(R u101 Z2304 101),Z3328,(R u96 Z1217 96)⟩⟩,⟨⟨(R u12 Z158 12),(R u96 Z1583 96),Z2598,Z3915⟩,⟨(R u79 Z772 79),(R u37 Z1913 37),(R Z2829 u53 53),(R u79 Z772 79)⟩,⟨(R u85 Z1066 85),Z2117,(R (R Z3104 u122 122) u128 128),(R u85 Z1066 85)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2356,Z3500,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R Z376 u136 136),Z1712,Z2645,Z4027⟩,⟨Z900,(R u37 Z1974 37),(R Z2858 u117 117),Z900⟩,⟨(R u85 Z1111 85),Z2181,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1111 85)⟩,⟨Z1328,Z2399,Z3610,Z1328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1340 u122 122),Z2411,Z3639⟩,⟨(R u1 Z408 1),(R u114 Z1755 114),Z2654,Z4039⟩,⟨Z923,(R u101 Z1995 101),(R (R Z2881 u64 64) u184 184),Z923⟩,⟨(R u21 Z1140 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3205 u122 122) u128 128),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1456 21),Z2439,Z3753⟩,⟨(R Z484 u14 14),Z1811,(R u114 Z2688 114),Z4129⟩,⟨Z968,(R u36 Z2029 36),(R u57 Z2926 57),Z968⟩,⟨Z1182,(R (R Z2273 u76 76) u100 100),(R Z3261 u128 128),Z1182⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1530 96),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3825⟩,⟨(R u12 Z570 12),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u114 Z2797 114),Z4166⟩,⟨Z1036,(R u57 Z2067 57),(R u121 Z3027 121),Z1036⟩,⟨(R u96 Z1223 96),Z2329,Z3446,(R u96 Z1223 96)⟩⟩,⟨⟨Z285,(R u79 Z1599 79),(R (R Z2615 u59 59) u179 179),(R (R Z3951 u14 14) u78 78)⟩,⟨Z777,(R u101 Z1936 101),Z2839,Z777⟩,⟨(R u21 Z1080 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3117 57),(R u21 Z1080 21)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2369,Z3521,(R (R Z1282 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u79 Z2415 79),Z3663⟩,⟨(R u65 Z443 65),Z1765,(R u36 Z2664 36),Z4047⟩,⟨(R u114 Z929 114),(R u101 Z1999 101),Z2889,(R u114 Z929 114)⟩,⟨(R u21 Z1144 21),Z2211,(R (R Z3210 u122 122) u128 128),(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1482 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3767⟩,⟨(R u27 (R u12 Z515 12) 27),(R u36 Z1819 36),Z2767,Z4134⟩,⟨(R (R Z983 u81 81) u91 91),Z2046,(R u121 Z2935 121),(R (R Z983 u81 81) u91 91)⟩,⟨Z1201,(R u37 Z2278 37),Z3318,Z1201⟩⟩,⟨⟨(R u12 Z149 12),(R u96 Z1541 96),(R u114 Z2586 114),(R (R Z3896 u14 14) u78 78)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2811,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z1041,(R u57 Z2080 57),(R u121 Z3039 121),Z1041⟩,⟨Z1227,Z2340,Z3475,Z1227⟩⟩,⟨⟨(R u79 Z334 79),(R u96 Z1644 96),Z2630,(R (R Z3958 u14 14) u78 78)⟩,⟨(R u79 Z812 79),Z1958,Z2849,(R u79 Z812 79)⟩,⟨(R u21 Z1085 21),Z2161,(R u121 Z3138 121),(R u21 Z1085 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2382,Z3545,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1431 96),Z2420,Z3670⟩,⟨Z459,(R u36 Z1774 36),(R u114 Z2674 114),Z4115⟩,⟨Z943,(R u36 Z2016 36),(R Z2907 u128 128),Z943⟩,⟨(R u85 Z1158 85),Z2220,Z3231,(R u85 Z1158 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1493 85),Z2472,Z3810⟩,⟨(R u27 (R u12 Z522 12) 27),(R u36 Z1828 36),(R (R Z2778 u50 50) u53 53),Z4140⟩,⟨Z992,Z2053,(R u121 Z2939 121),Z992⟩,⟨Z1214,(R u37 Z2287 37),Z3323,Z1214⟩⟩,⟨⟨(R u12 Z155 12),(R u27 Z1571 27),(R (R u114 Z2592 114) u122 122),Z3909⟩,⟨(R u79 Z656 79),(R u37 Z1908 37),Z2815,(R u79 Z656 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2102 121),(R (R Z3100 u122 122) u128 128),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2351 u14 14),Z3495,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u79 Z346 79),(R (R u96 Z1656 96) u128 128),Z2642,Z4023⟩,⟨Z894,(R u37 Z1970 37),(R Z2853 u117 117),Z894⟩,⟨(R u85 Z1107 85),(R Z2168 u122 122),(R Z3155 u117 117),(R u85 Z1107 85)⟩,⟨Z1316,Z2388,Z3602,Z1316⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1444 u76 76) u91 91),(R u79 Z2426 79),Z3742⟩,⟨(R u12 Z473 12),(R Z1791 u33 33),Z2680,Z4122⟩,⟨(R u27 Z953 27),(R u36 Z2023 36),(R Z2911 u128 128),(R u27 Z953 27)⟩,⟨(R u85 Z1168 85),Z2252,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1518,(R Z2485 u128 128),Z3820⟩,⟨(R u79 Z556 79),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2793,Z4153⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2060 u100 100),(R u121 Z2943 121),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u96 Z1219 96),(R u101 Z2313 101),Z3384,(R u96 Z1219 96)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u96 (R u79 Z1587 79) 96),Z2604,Z3917⟩,⟨(R u79 Z773 79),(R u101 Z1932 101),(R Z2830 u53 53),(R u79 Z773 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2135,Z3105,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2358,Z3505,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z400,(R u36 Z1723 36),Z2646,Z4030⟩,⟨(R (R Z906 u17 17) u50 50),(R Z1983 u167 167),Z2859,(R (R Z906 u17 17) u50 50)⟩,⟨Z1128,Z2188,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1128⟩,⟨(R Z1336 u122 122),(R Z2404 u15 15),Z3611,(R Z1336 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u27 Z1352 27),(R u79 Z2412 79),Z3641⟩,⟨(R Z429 u137 137),(R u114 Z1757 114),(R u36 Z2655 36),Z4041⟩,⟨(R u114 Z924 114),(R u101 Z1996 101),(R Z2882 u184 184),(R u114 Z924 114)⟩,⟨(R u21 Z1141 21),Z2198,(R (R Z3206 u122 122) u128 128),(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1470 u157 157),Z2450,Z3756⟩,⟨Z495,(R (R Z1813 u97 97) u100 100),Z2691,Z4130⟩,⟨Z969,(R u36 Z2030 36),(R u57 Z2927 57),Z969⟩,⟨Z1189,(R (R Z2274 u76 76) u100 100),(R Z3262 u128 128),Z1189⟩⟩,⟨⟨(R u65 Z130 65),Z1533,(R u121 (R u114 Z2516 114) 121),Z3854⟩,⟨(R u12 Z576 12),(R u101 Z1889 101),(R u114 Z2798 114),Z4167⟩,⟨Z1037,(R u57 Z2070 57),(R u121 Z3028 121),Z1037⟩,⟨Z1224,Z2330,Z3470,Z1224⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u96 Z1633 96),(R (R Z2616 u59 59) u179 179),(R (R Z3952 u14 14) u78 78)⟩,⟨(R u12 Z795 12),(R u101 Z1937 101),Z2840,(R u12 Z795 12)⟩,⟨(R u21 Z1081 21),Z2145,(R u57 Z3118 57),(R u21 Z1081 21)⟩,⟨Z1288,Z2372,Z3522,Z1288⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2416,Z3665⟩,⟨(R u65 Z449 65),(R u36 Z1770 36),Z2665,Z4048⟩,⟨(R Z930 u81 81),(R u101 Z2000 101),Z2895,(R Z930 u81 81)⟩,⟨(R Z1154 u151 151),Z2217,Z3211,(R Z1154 u151 151)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1484 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3769⟩,⟨(R u12 Z516 12),(R u36 Z1821 36),Z2768,Z4137⟩,⟨(R (R Z988 u81 81) u91 91),Z2047,(R u121 Z2936 121),(R (R Z988 u81 81) u91 91)⟩,⟨(R Z1203 u32 32),(R u37 Z2281 37),Z3319,(R Z1203 u32 32)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1544,(R (R u114 Z2588 114) u122 122),Z3900⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1905,Z2812,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1044 21),(R Z2086 u33 33),Z3052,(R u21 Z1044 21)⟩,⟨(R u96 Z1228 96),Z2341,Z3488,(R u96 Z1228 96)⟩⟩,⟨⟨(R u79 Z335 79),(R u96 Z1653 96),Z2636,(R (R Z3959 u14 14) u78 78)⟩,⟨(R u96 (R u79 Z813 79) 96),(R u37 Z1960 37),Z2850,(R u96 (R u79 Z813 79) 96)⟩,⟨(R u85 Z1103 85),(R Z2164 u122 122),(R u121 Z3143 121),(R u85 Z1103 85)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2383,Z3546,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1433 96),(R u79 Z2421 79),Z3697⟩,⟨(R u12 Z462 12),(R u36 Z1775 36),(R u114 Z2675 114),Z4117⟩,⟨(R u27 Z944 27),(R u36 Z2017 36),Z2908,(R u27 Z944 27)⟩,⟨(R u85 Z1159 85),Z2221,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1496,Z2474,Z3813⟩,⟨(R u27 Z528 27),(R u36 Z1831 36),(R u114 Z2790 114),Z4150⟩,⟨Z993,Z2057,(R u121 Z2940 121),Z993⟩,⟨Z1215,(R u37 Z2290 37),Z3325,Z1215⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R Z1577 u15 15) u32 32),(R (R u114 Z2593 114) u122 122),Z3911⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1910 37),Z2823,(R (R Z669 u69 69) u78 78)⟩,⟨(R u85 Z1060 85),(R u121 Z2106 121),(R (R Z3101 u122 122) u128 128),(R u85 Z1060 85)⟩,⟨(R u57 Z1242 57),(R Z2353 u14 14),Z3496,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z349 u69 69),(R (R u96 Z1657 96) u128 128),Z2643,Z4024⟩,⟨Z895,(R u37 Z1971 37),(R Z2855 u117 117),Z895⟩,⟨(R u85 Z1108 85),(R Z2169 u122 122),Z3158,(R u85 Z1108 85)⟩,⟨Z1325,Z2390,Z3603,Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1447,(R u79 Z2427 79),Z3746⟩,⟨(R u12 Z474 12),Z1808,Z2682,Z4123⟩,⟨(R u27 Z954 27),(R u36 Z2024 36),(R u57 Z2923 57),(R u27 Z954 27)⟩,⟨(R u85 Z1170 85),Z2255,(R Z3258 u128 128),(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1521 u14 14) u32 32),(R Z2486 u128 128),Z3821⟩,⟨(R (R Z562 u76 76) u91 91),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2794,Z4162⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z2062 u100 100),(R u121 Z2944 121),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1220,(R u101 Z2320 101),Z3417,Z1220⟩⟩,⟨⟨(R u36 Z160 36),(R u96 Z1588 96),Z2606,(R (R Z3943 u14 14) u78 78)⟩,⟨(R u79 Z774 79),(R u101 Z1933 101),(R Z2832 u53 53),(R u79 Z774 79)⟩,⟨Z1076,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3106 57),Z1076⟩,⟨(R u121 Z1268 121),Z2361,Z3506,(R u121 Z1268 121)⟩⟩,⟨⟨Z403,(R u36 Z1725 36),Z2647,Z4031⟩,⟨(R (R Z908 u17 17) u50 50),(R u101 Z1985 101),Z2862,(R (R Z908 u17 17) u50 50)⟩,⟨(R u21 Z1130 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1130 21)⟩,⟨(R Z1337 u122 122),(R Z2406 u15 15),Z3613,(R Z1337 u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
