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
private def s2596744 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136354475212896) (lf 155655) (lf 155655)) (lf 12684992653) (lf 1080987069898670224) (lf 9372022478413690945710)) (node (lf 9731956871) (lf 103916265447589) (lf 4501428942933745877018) (lf 139105000063196)) (node (lf 1543675913) (lf 12819308705) (lf 14967038159) (lf 3277139)) (node (lf 2751782919) (lf 1794243) (lf 8121032745) (lf 11274838056))) (node (node (node (lf 2483200005) (lf 17047576702) (lf 2483200005) (lf 2483200005)) (lf 11879702671) (lf 51132995624981) (lf 1085498367919587536)) (node (lf 7674638256168252833928) (lf 4161060886) (lf 8389369947) (lf 140203706269886)) (node (lf 4093911061) (lf 1630403) (lf 123709622460577) (lf 3285391)) (node (lf 468400752277372964) (lf 15906480325) (lf 1007723) (lf 123157382692916))) (node (node (lf 2617434119) (lf 97318524493969) (lf 990910679573102740) (lf 1859795)) (node (lf 172051) (lf 12550824091) (lf 139103322218701) (lf 3326245)) (node (lf 6509830161) (lf 6912925767) (lf 129757943185572) (lf 9664552976)) (node (lf 8560081976655523119240) (lf 14027448519) (lf 139104396091565) (lf 1925187))) (node (node (lf 2751537159) (lf 3959857203) (lf 999917878962176150) (lf 8523833403)) (node (lf 117110136283283) (lf 16980091053) (lf 12913153249393756520526) (lf 3309887)) (node (lf 29140078370853) (lf 5436383241) (lf 131407143297191) (lf 15033172003)) (node (lf 1925307) (lf 62128917192781) (lf 110621361578709332567638062) (lf 131955623329876)))) (node (node (node (node (lf 1335429) (lf 15772467302) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 6107603027) (lf 62129856716849)) (node (lf 11745222791) (lf 846777897163571364) (lf 14832853147) (lf 139104060407996)) (node (lf 2147663892) (lf 855787295642878112) (lf 53332690051153) (lf 3342687)) (node (lf 6912532487) (lf 5436448837) (lf 136905372803303) (lf 123156577386536))) (node (node (node (lf 10000343173) (lf 138555109113976) (lf 10000343173) (lf 10000343173)) (lf 16040452263) (lf 46734747664404) (lf 1085498367650955440)) (node (lf 3422740499) (lf 16711622825) (lf 68725987057741) (lf 3195139)) (node (lf 6241624085) (lf 5704884293) (lf 1013431976714698912) (lf 3187075)) (node (lf 97318121824421) (lf 15906480269) (lf 2056427) (lf 131953475846196))) (node (node (lf 11208302727) (lf 132503030849681) (lf 52232641372183) (lf 2039929)) (node (lf 5704425491) (lf 4094124085) (lf 1135030266232520916) (lf 3309863)) (node (lf 1843361) (lf 56630687883271) (lf 1892455) (lf 138548129792016)) (node (lf 483373) (lf 16040714439) (lf 15906480301) (lf 16107724912))) (node (node (lf 2751602697) (lf 12550840499) (lf 123709622509781) (lf 17114816731)) (node (lf 1237015) (lf 8523341871) (lf 140202833862875) (lf 3293509)) (node (lf 99517413531813) (lf 57179973926920) (lf 1071984270166769830) (lf 1925155)) (node (lf 4094042157) (lf 62128917192721) (lf 132507192058031) (lf 123159664394326)))) (node (node (node (node (lf 1597575) (lf 139653412798566) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 102157552558725185994768402) (lf 508967238012370992)) (node (lf 1187857) (lf 846777897163456660) (lf 16846119067) (lf 69826438225983)) (node (lf 1270064576834265106) (lf 104465954111648) (lf 53332622835744) (lf 3342691)) (node (lf 127004935774343) (lf 7315497029) (lf 16175145129) (lf 131952670539816))) (node (node (lf 13221601413) (lf 1450033) (lf 121510599237829) (lf 1007667)) (node (lf 12013707411) (lf 4228341811) (lf 6241820749) (lf 3293443)) (node (lf 999887088542466190) (lf 11953868503918561476612) (lf 13060772241828601151522) (lf 92368640737296)) (node (lf 128105521160359) (lf 6376005711) (lf 62129722466349) (lf 14227767363))) (node (node (lf 13355835527) (lf 16174686381) (lf 51682885550102) (lf 16711876792)) (node (lf 696341) (lf 68723570810925) (lf 1826911) (lf 3244331)) (node (lf 319523) (lf 127007486173319) (lf 61029808136231) (lf 12080021539)) (node (lf 1433773) (lf 16040714383) (lf 69826572574823) (lf 16913031292))) (node (node (lf 92918464454791) (lf 1482805) (lf 123159866687700) (lf 2072701)) (node (lf 5838659591) (lf 1564847) (lf 15101321431) (lf 3293511)) (node (lf 11342749829) (lf 12175328519692063703106) (lf 7584161895) (lf 16107462768)) (node (lf 7315365933) (lf 132505178595473) (lf 140203773452495) (lf 131955757547606)))) (node (node (node (node (lf 1089541) (lf 16644923512) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 14698602707) (lf 132507192107185)) (node (lf 7674566190327676371080) (lf 4228177943) (lf 68725987057755) (lf 69826371108926)) (node (lf 2214813717) (lf 581699) (lf 123710025179297) (lf 3342701)) (node (lf 1384489) (lf 14832771277) (lf 1925227) (lf 12080144436))) (node (node (lf 1105927) (lf 62125695639569) (lf 990910679573217476) (lf 67076786634802)) (node (lf 12013756563) (lf 12685107379) (lf 139103322218715) (lf 3277083)) (node (lf 999903581216882830) (lf 954875284410613892) (lf 15906709669) (lf 116557896908816)) (node (lf 128105521225897) (lf 5302181903) (lf 16980517101) (lf 15033172035))) (node (node (lf 1122313) (lf 16174686353) (lf 122610110881991) (lf 8523849851)) (node (lf 3556941829) (lf 16980091067) (lf 69825498701911) (lf 3178801)) (node (lf 1368227) (lf 1035945575395639430) (lf 495453140528185382) (lf 1597603)) (node (lf 1433763) (lf 7583965263) (lf 69826572574767) (lf 123159530176596))) (node (node (lf 9887797121270329483268) (lf 29140413874196) (lf 1794139) (lf 68727664771132)) (node (lf 14429642899) (lf 17114325167) (lf 140202699612375) (lf 3260747)) (node (lf 6641602578041397330052) (lf 1925325) (lf 7047274537) (lf 16912769148)) (node (lf 15906250925) (lf 132506252353681) (lf 9372026984762366017742) (lf 126458870415456))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138553498501216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906349229) (lf 1080987069898653840) (lf 1974385)) (node (lf 11745239183) (lf 103916265447573) (lf 14967087323) (lf 139105000063164)) (node (lf 2214780937) (lf 12819243169) (lf 17114587351) (lf 3211615)) (node (lf 6912548903) (lf 1925339) (lf 16175145191) (lf 13087604776))) (node (node (node (lf 4630683653) (lf 136355548954736) (lf 4630683653) (lf 4630683653)) (lf 16040468655) (lf 51132995510293) (lf 1085498367919587504)) (node (lf 1204243) (lf 12416622761) (lf 53332555767885) (lf 1148555359906676926)) (node (lf 6241394709) (lf 1728707) (lf 1013431976714764496) (lf 3309935)) (node (lf 468396903785332744) (lf 13758931085) (lf 1941739) (lf 126455917625396))) (node (node (lf 4764917767) (lf 132503030849705) (lf 1761367) (lf 1859763)) (node (lf 3556941843) (lf 16845856923) (lf 139103053717709) (lf 3162407)) (node (lf 6509830161) (lf 5839052807) (lf 127558517031076) (lf 15771762704)) (node (lf 8560118005452542083208) (lf 14966989007) (lf 132507057627309) (lf 1597547))) (node (node (lf 2751537157) (lf 3557187603) (lf 972895731106496662) (lf 17114833147)) (node (lf 117110136283269) (lf 139100905971885) (lf 12913288357932669026382) (lf 3350935)) (node (lf 29139809902597) (lf 57179973926980) (lf 1071984270166999238) (lf 15033720928)) (node (lf 1053944579064430754) (lf 7584096337) (lf 110621361574202983892762670) (lf 136353669906516)))) (node (node (node (node (lf 1597573) (lf 131956831289446) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 5704933395) (lf 62129722499121)) (node (lf 113811198697607) (lf 846777897163571348) (lf 14967070931) (lf 2089087)) (node (lf 1476558856) (lf 104466222612656) (lf 53332690051105) (lf 3195235)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 132506789404841) (lf 126455112319016))) (node (node (node (lf 13221568645) (lf 139654620758136) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 50583239688212) (lf 1085497268139327664)) (node (lf 3025491222364862709779) (lf 136351858458792) (lf 6510321741) (lf 3227907)) (node (lf 414364153214615564) (lf 5167947781) (lf 1013431976446263456) (lf 3219847)) (node (lf 101716168335525) (lf 8707854109071898083468) (lf 1941613) (lf 136351522422836))) (node (node (lf 13355786375) (lf 11879686313) (lf 51682885648454) (lf 136904835801273)) (node (lf 46732801122323) (lf 68723570860085) (lf 1135030266232520908) (lf 3326247)) (node (lf 15100813457) (lf 98531217821735768159698950) (lf 57731273252903) (lf 139647641436176)) (node (lf 876589) (lf 13893165199) (lf 139104127393965) (lf 16643981379))) (node (node (lf 139273) (lf 12148170899) (lf 136903762043093) (lf 17114816699)) (node (lf 188435) (lf 1432213954964701230) (lf 15101321435) (lf 3342661)) (node (lf 11611218085) (lf 57179973910536) (lf 1071983720075411622) (lf 1335403)) (node (lf 7315267629) (lf 101553901350691461298487312) (lf 140203907735759) (lf 126458199326806)))) (node (node (node (node (lf 1335443) (lf 16107044971) (lf 1335443) (lf 1335443)) (lf 3154436111) (lf 14430150867) (lf 508966138500743216)) (node (lf 26940249612297) (lf 4228276263) (lf 9224371956933029675162) (lf 69827176546398)) (node (lf 12550627475) (lf 103366442483872) (lf 53332488618016) (lf 3178861)) (node (lf 127005338427527) (lf 7315628109) (lf 16712016041) (lf 136350717116456))) (node (node (lf 11074183301) (lf 62125695688745) (lf 121510599237781) (lf 811091)) (node (lf 14161191059) (lf 4228341787) (lf 8389369941) (lf 3326211)) (node (lf 999903581619568790) (lf 14295867589) (lf 1892579) (lf 98965710602256)) (node (lf 128104984289445) (lf 7449747535) (lf 13429788193594314408012) (lf 14228676692))) (node (node (lf 11208417415) (lf 11879653521) (lf 423386199232135190) (lf 136904768684216)) (node (lf 3556941829) (lf 8389107765) (lf 53332690034775) (lf 3260715)) (node (lf 417827) (lf 127008023044231) (lf 495453140528414790) (lf 12080930868)) (node (lf 1417379) (lf 8781650092566125265038) (lf 62129856897103) (lf 17046683715))) (node (node (lf 92918464454789) (lf 33538661720085) (lf 136354006221012) (lf 68726792364093)) (node (lf 712727) (lf 17114325167) (lf 140202833862863) (lf 3162443)) (node (lf 12148121765) (lf 1695949) (lf 62129454243881) (lf 16643981347)) (node (lf 11879686309) (lf 132506252353741) (lf 140203773452463) (lf 136353804124246)))) (node (node (node (node (lf 1409359877) (lf 16912449643) (lf 1409359877) (lf 1409359877)) (lf 4058562945784431820814) (lf 14430134419) (lf 132507191877809)) (node (lf 7674638247921714299016) (lf 4161159206) (lf 6510321755) (lf 140204511707358)) (node (lf 4093911067) (lf 680003) (lf 123709890961617) (lf 3211631)) (node (lf 26940786663461) (lf 15906513101) (lf 893035) (lf 13087703092))) (node (node (lf 1543577607) (lf 11215841098488869093392) (lf 990910679573217428) (lf 2056419)) (node (lf 14161240211) (lf 16845873339) (lf 139103053766869) (lf 3178789)) (node (lf 1318945) (lf 1630279) (lf 15637979301) (lf 117657408552976)) (node (lf 128105521160329) (lf 7449862223) (lf 16175177933) (lf 15033983072))) (node (node (lf 1140924423) (lf 8855234388183685070992) (lf 119311441649815) (lf 8389615707)) (node (lf 5704425477) (lf 139100906021045) (lf 69825498701903) (lf 3211569)) (node (lf 1466531) (lf 5436399685) (lf 131407277777095) (lf 14228414548)) (node (lf 1532079) (lf 62128917192783) (lf 69826438291535) (lf 126458065109076))) (node (node (lf 112711552868493) (lf 32988905898004) (lf 6376104027) (lf 68726725247036)) (node (lf 14429642887) (lf 12819341497) (lf 14967070935) (lf 3293515)) (node (lf 1368103) (lf 1695939) (lf 8121098345) (lf 17046683683)) (node (lf 12684992677) (lf 1080987069898670284) (lf 9372026984762366017710) (lf 15033262176))))) (node (node (node (node (node (lf 1106053) (lf 139653010145376) (lf 1106053) (lf 1106053)) (lf 15906218125) (lf 1728595) (lf 62129856946257)) (node (lf 13892722831) (lf 101716973625493) (lf 14832853203) (lf 139104999932092)) (node (lf 2214764553) (lf 12685090993) (lf 17114587343) (lf 3244383)) (node (lf 56627600613383) (lf 1053962173398220994) (lf 16712016103) (lf 116559507521576))) (node (node (node (lf 4630814725) (lf 138554572243056) (lf 4630814725) (lf 4630814725)) (lf 12819226791) (lf 50583239802948) (lf 8892402629997261095088)) (node (lf 1543675923) (lf 16711622837) (lf 68725987057749) (lf 3162371)) (node (lf 4093911053) (lf 1859779) (lf 8302034753247350751392) (lf 3342703)) (node (lf 468400752277372936) (lf 15906611405) (lf 1958123) (lf 12080472116))) (node (node (lf 4765048839) (lf 11879702673) (lf 52232641470535) (lf 1728691)) (node (lf 5704425491) (lf 9224227824150620029082) (lf 9298167940976811344076) (lf 3211559)) (node (lf 1319057) (lf 6912794631) (lf 129757540286628) (lf 131951059927056)) (node (lf 8560118009301034107016) (lf 16040730831) (lf 16980484301) (lf 1925315))) (node (node (lf 73733) (lf 483379) (lf 999917878962077846) (lf 16980599003)) (node (lf 98966046916740) (lf 1564735) (lf 12913288357382577635406) (lf 3178821)) (node (lf 10773096719422698307588) (lf 43985163288584) (lf 1071984270166999206) (lf 15435874339)) (node (lf 1417261) (lf 6510223377) (lf 140203907735783) (lf 138552693194836)))) (node (node (node (node (lf 1204359) (lf 136354877866086) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 6107619411) (lf 508967238281003088)) (node (lf 13892968591) (lf 828761849185206420) (lf 16846151899) (lf 69827243663455)) (node (lf 2147663880) (lf 104466222612640) (lf 53332622934096) (lf 3228003)) (node (lf 96218610196615) (lf 7315529805) (lf 136904835915945) (lf 11275165736))) (node (node (node (lf 10000375941) (lf 139654889193596) (lf 10000375941) (lf 10000375941)) (lf 16040452239) (lf 121510599237843) (lf 1007715)) (node (lf 10134659219) (lf 4228358203) (lf 8389402717) (lf 3252619)) (node (lf 12819062935) (lf 5704818693) (lf 1013430876934635680) (lf 9663963152)) (node (lf 101716705222823) (lf 1695823) (lf 68727060930637) (lf 138550545711156))) (node (node (lf 10134610055) (lf 132503030833321) (lf 51682885648406) (lf 16712007896)) (node (lf 172037) (lf 8389107771) (lf 1135028616763703500) (lf 3162411)) (node (lf 1335331) (lf 127008023109831) (lf 61029808365639) (lf 11274616867)) (node (lf 876603) (lf 16040845519) (lf 9298240007368015970476) (lf 16644595832))) (node (node (lf 2751602697) (lf 12550824083) (lf 136904298930391) (lf 16846119099)) (node (lf 5838659603) (lf 1564859) (lf 123710025162959) (lf 3211591)) (node (lf 99517145063557) (lf 745549) (lf 1908841) (lf 1925283)) (node (lf 4094009381) (lf 132506252353743) (lf 140203907735727) (lf 14362173526)))) (node (node (node (node (lf 1597587) (lf 16108052592) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 14698586323) (lf 132507192107241)) (node (lf 44533509529617) (lf 4228276247) (lf 1810525) (lf 69827176546366)) (node (lf 14698111123) (lf 1597507) (lf 123710025212121) (lf 3244397)) (node (lf 783718705347707014) (lf 3984911095072614285324) (lf 136905372803241) (lf 138549740404776))) (node (node (lf 13221666949) (lf 62125695688721) (lf 119311307415701) (lf 811059)) (node (lf 10403111059) (lf 4501284810151336230938) (lf 8389369933) (lf 3350935)) (node (lf 999903581619568782) (lf 13758931077) (lf 15235326117) (lf 9664225296)) (node (lf 101716168319113) (lf 6375989319) (lf 13429734148749316948012) (lf 14362001475))) (node (node (lf 13355901063) (lf 16174686377) (lf 119311441748167) (lf 136904768684216)) (node (lf 5704425477) (lf 8389107757) (lf 69825498701915) (lf 3309867)) (node (lf 811043) (lf 963883583311200390) (lf 495453140528414758) (lf 1597475)) (node (lf 1532077) (lf 1712209) (lf 62129856897071) (lf 17047249022))) (node (node (lf 79174032212100) (lf 32988906012708) (lf 136354476007638) (lf 68727664902236)) (node (lf 5838659603) (lf 2089151) (lf 15101321423) (lf 3195211)) (node (lf 11611185285) (lf 1679555) (lf 8121032807) (lf 16644333688)) (node (lf 12685025453) (lf 123709085556881) (lf 131407143362735) (lf 138552827412566)))) (node (node (node (node (lf 2483101701) (lf 16913358972) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 8043744303020015894674) (lf 132507057856721)) (node (lf 7674638256168252850316) (lf 4161159190) (lf 68725718605909) (lf 140204511707326)) (node (lf 6241394715) (lf 811075) (lf 123709890961569) (lf 3244399)) (node (lf 22542605918217) (lf 14027432077) (lf 909419) (lf 116560312827956))) (node (node (lf 2617319431) (lf 11216124826914795126800) (lf 972894631594852500) (lf 2056403)) (node (lf 7748434236364146507923) (lf 12819325107) (lf 123709890928845) (lf 3227941)) (node (lf 270353) (lf 5839118407) (lf 15906414757) (lf 123154966773776)) (node (lf 6789194545579406164104) (lf 7449731087) (lf 16175177901) (lf 15435874371))) (node (node (lf 2751537159) (lf 1466419) (lf 118211661586583) (lf 8389615675)) (node (lf 5704687637) (lf 12685058221) (lf 69825364451415) (lf 3244351)) (node (lf 1859747) (lf 4765294601) (lf 128108608413863) (lf 14362001443)) (node (lf 1925295) (lf 6510223437) (lf 69826438291503) (lf 14227955796))) (node (node (lf 94567664820356) (lf 101716973740197) (lf 6241869907) (lf 139105067180253)) (node (lf 117657878806662) (lf 12819341489) (lf 17114587355) (lf 3342667)) (node (lf 3154452519) (lf 1794255) (lf 66528037642281) (lf 17046986878)) (node (lf 11611185293) (lf 1008921229322190992) (lf 8855513644349823500462) (lf 15772418144))))) (node (node (node (node (node (lf 1204357) (lf 15435915366) (lf 1204357) (lf 1204357)) (lf 8707709976289488437388) (lf 5839167571) (lf 62129856946225)) (node (lf 113811198713999) (lf 103915996881045) (lf 16846135515) (lf 1139548160517701820)) (node (lf 17593662603272) (lf 12685090977) (lf 1843297) (lf 3318163)) (node (lf 6912598055) (lf 1679437) (lf 15638257833) (lf 117659019165736))) (node (node (node (lf 9463472261) (lf 139654083887216) (lf 9463472261) (lf 9463472261)) (lf 11745419407) (lf 50583239802900) (lf 1085498367919390896)) (node (lf 5570207763) (lf 136901614280873) (lf 6510321749) (lf 3187075)) (node (lf 6241624097) (lf 1613893) (lf 1013431976714764448) (lf 3252619)) (node (lf 468400752277356552) (lf 14832738445) (lf 1925347) (lf 15772057652))) (node (node (lf 10134560903) (lf 16174686383) (lf 52232641470487) (lf 137454121795762)) (node (lf 3556941843) (lf 1548349) (lf 1008927827197329612) (lf 3227943)) (node (lf 15100813457) (lf 56630687948871) (lf 129757942939812) (lf 136349106503696)) (node (lf 385069) (lf 14966972615) (lf 16980484269) (lf 16107044931))) (node (node (lf 2751537157) (lf 417811) (lf 999917328870719638) (lf 16980598971)) (node (lf 116558232961156) (lf 8523341883) (lf 123710025195735) (lf 3227973)) (node (lf 10773132750418740527108) (lf 57179302821896) (lf 1044962122311188646) (lf 15436374118)) (node (lf 3288703013) (lf 7583965201) (lf 132507192058063) (lf 139652204838996)))) (node (node (node (node (lf 1335431) (lf 138553901154406) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 5839151123) (lf 508967238281003056)) (node (lf 927837190414786694) (lf 846776247694688404) (lf 14698569883) (lf 69827243532351)) (node (lf 2147647496) (lf 104466222547104) (lf 53332622934048) (lf 3309923)) (node (lf 127005338443943) (lf 6241755205) (lf 16712081641) (lf 15771959336))) (node (node (lf 11074117765) (lf 8781505959783715618958) (lf 119311307530437) (lf 1007699)) (node (lf 10403094675) (lf 4094124083) (lf 68725718556749) (lf 3260675)) (node (lf 855771900466610318) (lf 46734412128261) (lf 1859683) (lf 10939924496)) (node (lf 128104984289447) (lf 5436465223) (lf 68727060930605) (lf 139650057355316))) (node (node (lf 11208351879) (lf 11879686289) (lf 47834259308566) (lf 16712007864)) (node (lf 434197) (lf 4094074925) (lf 1135030266232471756) (lf 3195179)) (node (lf 303139) (lf 118211393151111) (lf 56631493189671) (lf 11275624488)) (node (lf 10994736881380318609442) (lf 14966972559) (lf 1957999) (lf 16912449603))) (node (node (lf 335881) (lf 837768498751226002) (lf 136904298930389) (lf 9372081034554964132026)) (node (lf 188423) (lf 17114325179) (lf 140202833862871) (lf 3227975)) (node (lf 12148088997) (lf 876623) (lf 66528037642343) (lf 16107044899)) (node (lf 7315234853) (lf 123709085573265) (lf 132507191861423) (lf 15772336214)))) (node (node (node (node (lf 873787397950718084) (lf 16643981419) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243471) (lf 14295916691) (lf 132507192107217)) (node (lf 6493974569610265067656) (lf 3422871575) (lf 53332555817045) (lf 69827176415294)) (node (lf 119859250946194) (lf 565315) (lf 123710025179345) (lf 3309933)) (node (lf 1035923583015338118) (lf 14027432133) (lf 1117024664621465768) (lf 139649252048936))) (node (node (lf 13221798021) (lf 62125695672361) (lf 121510330671253) (lf 679987)) (node (lf 12013723795) (lf 12819341499) (lf 123709890978005) (lf 3178765)) (node (lf 999903581619536014) (lf 14295801989) (lf 15906709701) (lf 13087408144)) (node (lf 128105521160357) (lf 7449731143) (lf 13429788191944845393964) (lf 14362894422))) (node (node (lf 13356032135) (lf 132503030800529) (lf 119311441748119) (lf 2056315)) (node (lf 5704687637) (lf 12685107381) (lf 53332690001999) (lf 3326251)) (node (lf 1351843) (lf 1035941177349128326) (lf 468430992672604198) (lf 1335363)) (node (lf 1925293) (lf 6510223439) (lf 69826572574799) (lf 117661971955796))) (node (node (lf 92368171745412) (lf 32988906012692) (lf 136354476007636) (lf 68727664902204)) (node (lf 5838659591) (lf 17114325179) (lf 17114603743) (lf 3244363)) (node (lf 12148056197) (lf 1794253) (lf 66527500754985) (lf 16912449571)) (node (lf 11879686285) (lf 132505178579089) (lf 140203773255855) (lf 139652339056726)))) (node (node (node (node (lf 4630585349) (lf 17046683755) (lf 4630585349) (lf 4630585349)) (lf 12819243183) (lf 1744981) (lf 132507057660081)) (node (lf 7674638256168252850312) (lf 3355754518) (lf 6241869909) (lf 140204511576254)) (node (lf 4093861909) (lf 1614019) (lf 123709890896033) (lf 3260783)) (node (lf 26940786663433) (lf 14832738501) (lf 876643) (lf 117659824472116))) (node (node (lf 4764803079) (lf 11879702697) (lf 990909030104334484) (lf 2056371)) (node (lf 1220629) (lf 12819325083) (lf 139103322218709) (lf 3309861)) (node (lf 794657) (lf 6912860231) (lf 129757943185604) (lf 126453501706256)) (node (lf 8560118009301034123428) (lf 4058707078566841466894) (lf 139104396091597) (lf 15436636262))) (node (node (lf 73735) (lf 434227) (lf 999917878962176198) (lf 8523833435)) (node (lf 46732801122309) (lf 16980091061) (lf 69825364418639) (lf 3277119)) (node (lf 1351717) (lf 5436399625) (lf 127008828350631) (lf 14362632278)) (node (lf 1532067) (lf 7583965261) (lf 110620845065368920025317422) (lf 15772319828))) (node (node (lf 112161729912964) (lf 99517816152213) (lf 6376087635) (lf 139105067180221)) (node (lf 2214780949) (lf 12819308721) (lf 140202699579599) (lf 3178833)) (node (lf 56628003282983) (lf 1925327) (lf 7584161833) (lf 98967321215016)) (node (lf 15906218149) (lf 1080978823360118928) (lf 9372026984762365821102) (lf 131956428636256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x422417c3410895 0x196434b483181ae 0x20d6203844c9067 0x20de33a862f0849) (w 0x20e617782f303c5 0x9da41dc62f0d2d 0x20fe12f883d81ae 0xa7a420c4ff08bd)) (q (w 0x1142421c5570c6a 0x5f414d48458682 0x1b440b281cf05d2 0x1aac35386ad0d76) (w 0x23a423c0030d4a 0x3cc0844849845a 0x21362e886949097 0x1a02427c63d0d35))) (q (q (w 0x214e33288518b72 0xe1242ac6310539 0x113242bc4f509d6 0x18f421d48598c6e) (w 0x97c14e485b8d02 0x217e331868090bb 0x9da430c407084d 0x16e43d64863819e)) (q (w 0x16e43f248658f52 0x52440148678fc2 0xbb417881e290d3 0x21b6331868490d7) (w 0x112a437c1491001 0x1cac37a4871880e 0x21d616f886c90e7 0x21de0a484f70a4d)))) (q (q (q (w 0x1ebc209850308c1 0x184243cc79f0f3a 0xbd434f487b8ade 0x21fe317869290fb) (w 0x198c34148818896 0x221612581e29107 0x84e10b82130535 0x9e210bc2550625)) (q (w 0x16e4344488784be 0x222e31f86829113 0x1bea446c17b0535 0x73c1b886d50e0e) (w 0x16942f681e2911f 0xa2a448c2d905c2 0x2202449c0e104d6 0xc2a1dcc3b9077a))) (q (q (w 0xb7c34243bd84aa 0x73c35a86d69103 0x225617a81368daf 0xb7c0b488390615) (w 0x226633381e2912f 0x5a44dc1f303c5 0x193a3e6c7750f9a 0x197c34b489d854e)) (q (w 0x22863328492913f 0x148a451c0af025d 0x16e431148a58982 0x22a631b8428914f) (w 0x21b236ac6d5039d 0xe7c1c248ab897e 0x14ac29683c70906 0x52427b8894915b))))) (q (q (q (q (w 0x6540ed826e912b 0x22be0ac82a9054a 0x22c625682d30cf1 0x19e2459c5ab0a81) (w 0xe6c29f48b58cb2 0x16ec31248b7872e 0xccc21c48b987aa 0x22f612f82749177)) (q (w 0x19e2336c66d0c8d 0x18dc13b48bf8c62 0x230e26c844a9183 0x1364462c3e30a21) (w 0x232609d8136918f 0x177c1b888730e35 0x233619383629197 0x1a6a467c25f0535))) (q (q (w 0x1c9c35548d18cc6 0x235600186d111a7 0x1bcc35386e50661 0x7fc2e648d786e2) (w 0x71246cc53f0a86 0x7fe2e681f903fe 0x236e16d82e303c5 0x1bda46ec33b06c5)) (q (w 0x234e1b8800311a6 0xa6a46fc0250345 0x12b428948e185ca 0x239608b813891c7) (w 0xa22473c5c50a81 0x1ad435948e982e6 0x1ad613580bc8d67 0x10aa475c2a903fd)))) (q (q (q (w 0x22cc33a48ed817e 0x23c62d5867491df 0x124433748f38cb2 0x117432988af0c8e) (w 0x4d409b80b508b6 0x4ec289445d80ae 0x23de32c867491eb 0x191a47cc3e30a19)) (q (w 0x37421348fb8cca 0xc9c2a148fd894e 0x2406318829a91ff 0x19d2481c3e50a25) (w 0xaa43274905894a 0x9e2484c55d120f 0x242e21380d70c6e 0xe12486c3e30a25))) (q (q (w 0x18a431183c10b86 0x7e4310490f8642 0x116434d49118c52 0x1a8422c864c9227) (w 0x245e235864c922b 0x89448cc2a90329 0x15c0ac864f122a 0x247617a86a09237)) (q (w 0xc8448d8355078e 0x5ec150491b80ae 0x24862688450923f 0x246e2ae85611235) (w 0x6b610e81ad0329 0x2462491c66b03c5 0xf8c1b4491982b2 0x1fc4492c06f0afe)))))) (q (q (q (q (q (w 0x8740c786290f0e 0xc841aa83c11232 0x15742b080570676 0x249e19d89249233) (w 0x1364494c0f308a1 0x24b612f829e9257 0x249c3bf492f81e6 0x24ac413492f925e)) (q (w 0x24bc1aa83c10c52 0xc841528195043a 0x15c0bd81590676 0x24ce2d786769263) (w 0x24c249ac57f0349 0xaa448c855d0ac2 0xa94458879c9233 0x246448b87e70cb2))) (q (q (w 0x43248cc91b0aba 0xfa4288493181d2 0x24642ae864e926f 0x1ab435580029233) (w 0x9e40af88ee8d57 0x109a356c0d704be 0x157c2ae86ad0c5e 0x1ab648c80d7094a)) (q (w 0xc3a49cc3fd0c41 0x2f249dc225043a 0x191c00b866f0922 0x76c13e828502ee) (w 0x124409c427d83ba 0x1c45786470cde 0x89c112827d02f2 0x6540e881db03ba)))) (q (q (q (w 0x1504327867102b2 0x24f632c86750b56 0x150c2d58327106d 0x1ebc0ca827d0a82) (w 0x12943388159127a 0x11c422a845908b6 0x157c28383210c9a 0x246448486ad083e)) (q (w 0x193c02b855d1236 0x3cc227427d8aba 0x19b248cc4070d5b 0x3a4084466d8832) (w 0x24fe1c88674927b 0x1bcc35387130b69 0x63c0f1494186e2 0x251606b88869287))) (q (q (w 0x73a4a3c0d70855 0x1bc1b448d591aa 0x252e492877e9293 0x242a4a6c90d0f21) (w 0x57c47f490b81ae 0x253e12f827691ff 0x2546335826d0c8d 0xf8c4a9c4a50a25)) (q (w 0x255e1f1836292ab 0xa6a368c6d1039d 0x18bc33a49598c6a 0x1bc1b3495b884e) (w 0x257e09d810e92bb 0x23a37bc6f706e1 0xb5c0f14961828a 0x2596317867892c7))))) (q (q (q (q (w 0x244c3264967884a 0x17242a049138cc6 0x6ac1c281e312d3 0x1a6c0ca86690cd6) (w 0x193c48a8459044a 0x15c0ac83210c9a 0xce401588ea922b 0x23ae2a085430742)) (q (w 0x157440e89151059 0x24561a6855f0ac2 0x199400388af0c8d 0x150c2e283850672) (w 0x208402b83210a82 0xa944a287ae915f 0x244c22a88af02be 0x157448a864d0c9e))) (q (q (w 0xd3420f855f0ac2 0x22be454827888ab 0x10aa489c0d7021d 0xa2a48ac4a701a2) (w 0x35c13c496b83f6 0x25be068810e92db 0x25ba05cc0b904dd 0x1cc24b8c06f027e)) (q (w 0x43c4b9c06f00d6 0x35c09b814512eb 0x89c112894b1192 0x116422d82a5032a) (w 0x56419d864d0c9e 0x252e484855d00ae 0x15024bbc069021d 0x232448949798b8e)))) (q (q (q (w 0x1e4403782a50f52 0x158422c845b114e 0x65410e8225044e 0x252c327805702b2) (w 0x1a5a453c55d1212 0x229c32648c98c62 0x128c21248a78aba 0x1a9c35280029213)) (q (w 0xff40a2845c8d4b 0x87431186290b76 0x6540ed8227044a 0x193432784590552) (w 0x157402b81590a0e 0x1a2c1a6855f0ac2 0x1156412881d08aa 0x44c09989610271))) (q (q (w 0x5ac00b81e310d6 0x56419088eb02e2 0x107c2af855d00ae 0x1154301881d069a) (w 0x194c22d8459031e 0x24943ca445d8aba 0x115419d845d0abf 0x1174154855e88bb)) (q (w 0x9f445384550676 0x1176253842688ab 0x143a2afc2c70611 0x4fc28746a7894e) (w 0x23ae06b8860914f 0x143a489c5a91245 0x1a439d4923894a 0x2586077810c9297))))))) (q (q (q (q (q (q (w 0x4224bdc1450611 0x101c227497d817e 0x2606331869c92ff 0x19320d6c1590359) (w 0x107c22a855d08e2 0xb9415044558a0e 0x23f620388fc9307 0xd524c2c1450e75)) (q (w 0x34c08749878642 0x262e032810e9313 0xc8431483c106a9 0x234426c8826931b) (w 0xc841aa83c71252 0x263e221898d0676 0x26364c7898d0fe1 0x263449789250f0d))) (q (q (w 0x24be326833b08d6 0x24943f088670c45 0xa940d6892f0f0a 0x5ec19d864f120e) (w 0x11542b0855d00ae 0x125421d45618ce2 0x3cc14f4907817e 0x113c31b829e925f)) (q (w 0x263e19b8542931b 0x193a4c8c0f31319 0x8e40d24993854a 0x265e2bf899580de) (w 0x158422a827d0fc9 0x2666268846088ab 0xa7a4cdc8bf04ed 0xb4c13b499d81d2)))) (q (q (q (w 0x97c4d0c0cf133f 0x269632c88b09347 0x1e5a4d3c0e9026d 0x1a8a4d4c78709b2) (w 0x5ec4c849ab85ee 0xcec1a6827d0fea 0x245c1aa427d8ac2 0x157422a827d0642)) (q (w 0xe741fd427d80ae 0x20f21aac09f012e 0x2bc098445585a6 0x26b620984608ac3) (w 0x191a4d7c4950ce9 0x19da161c2c30582 0x1c0a4d8c5af05a2 0x1394439c37110e6))) (q (q (w 0x26ae33589aa9367 0x144a047c227011d 0xb0c08b49b587d2 0x258e16e8962936f) (w 0x1cf24dcc1770519 0x24643f349bb80d2 0x1934236846f0fee 0x9f448d88050676)) (q (w 0x1bc49a455d8aba 0x24d61d085409237 0xf0429249bd8a86 0x270603781a4937f) (w 0x24b24e1c4130879 0x12cc33c49c582f6 0x21824e4c2d3138f 0xe6c31149cb8966))))) (q (q (q (q (w 0x11ac32949cd8c52 0x27461a68470939f 0x274e22786330aa5 0xc44186824512c5) (w 0x272e06889ca93ab 0xc34189824f1071 0x2766236865093af 0x1a0c31f81f30511)) (q (w 0xf9c1b449db83f2 0x277e259842693bb 0x1a4a4f0c083013d 0x11bc32849e38ba2) (w 0x279e2c4864e93cb 0x27a62c285330acd 0x117a4f5c5f303c5 0x139c22f49ed89da))) (q (q (w 0x3a408349ef8832 0xb7c40e8962820f 0x27ce2c2864e93e3 0x15124fac4f70d3d) (w 0x163c3d449f7864e 0x27ee06889de93f3 0x155a4fec3c90bfd 0x60c2ac49ff8c66)) (q (w 0xc42501c5d11403 0x19643494a05848e 0x1e6c3d38856940f 0xc4c128886a90af) (w 0x13c42954a09861a 0xfb4276852a9417 0x283e29d843c941b 0x194a508c33b0ad5)))) (q (q (q (w 0xf9c1b54a138b0a 0x285e10e8310942b 0x286616e896310d6 0xc34189824f10d5) (w 0x914041822e9437 0xb744b18a1910d6 0x27fc2274a199436 0x287e25988b4943b)) (q (w 0x1512510c4691359 0x16e43414a238b56 0x289e1a087f0944b 0x226a514c5830c45) (w 0x12c2b3489b843e 0xa44134889a9457 0x281a44dc3130516 0x14cc2b54a2d8ba2))) (q (q (w 0x28c60158542945f 0xdaa519c6430511 0x190c1464a35864e 0x28e61cd852c946f) (w 0xa51dc3a900fd 0x160c2b346b38d66 0x1b41b54a3d8a66 0x209c11c874a947f)) (q (w 0x290e1a0844e9483 0x1562522c58f0ca9 0x17443084a478682 0x25ac1464a4987ce) (w 0x292e2e8860e92d7 0x1f82526c9130d39 0xc42527c7390472 0x193a528c14910d6)))))) (q (q (q (q (q (w 0x12fc21d4a538b1e 0x295e111891294ab 0x296617082d903c5 0x1a0252dc5330ac5) (w 0x196434a4a5d8a6e 0x1a7c2f6891294bf 0xb9434f4a618d42 0x298e3188657053a)) (q (w 0x299616e82510625 0x1a7a533c63b0a89 0xbde48981e305ee 0x226c31f85a30d05) (w 0x226e16f830d0516 0x23a424c3d11091 0x56c137408f809e 0x19be2d4866e84df))) (q (q (w 0x17e2300c5a50c01 0x16942fe45f98b4a 0x17ee2d285fa8bfb 0x10721abc32106ad) (w 0xc7c19c441d8646 0x6560ac81948673 0xd620cbc159032d 0x16942ff43598642)) (q (w 0x17362d185cc8bff 0x2e20bcc15702f1 0x16944fe40b98582 0x16ce2cd85b28583) (w 0x16d22dbc59b0b6d 0x5440c545b58b36 0x104618d84108317 0xd2a198c3170661)))) (q (q (q (w 0x16742f0434b8632 0x178e2ce85e28bc3 0x14c22efc59d0bbd 0x53c0b245318b3e) (w 0x59e0a7816682cb 0x22b24edc2e313b5 0x75c48748ad863e 0x7fe2d181fe921f)) (q (w 0xee24fec1451435 0x51450c43b989be 0x225e0ab88969433 0x280a50dc5711491) (w 0x53c4234a038ae6 0x1ac63588002908f 0xa354c6a90005 0x1b340e740038d5e))) (q (q (w 0x1b3636781ce8d5f 0xdc20e7c6d3039d 0x1bd41b846cf8de6 0x1bce37c83708da7) (w 0xdc237ac6fb06e1 0x1c0420843718dfa 0x1be638685308823 0x14c237dc7110a61)) (q (w 0x1c3c29846fd8e16 0x1b0e39486c28a63 0x1b3a357c7290d5d 0x1cac35446cf8e52) (w 0x1b3639586cc8d53 0x1bf2369c72b0da5 0x1c9c35e46fd8e56 0x1b1e39386c68d7b))))) (q (q (q (q (w 0x1bba373c7270dcd 0x1c9c37c46ef8e4e 0x1c06390871e8df3 0x73a001c7210005) (w 0x1c8437941cf8e42 0x1ba638386e88de7 0x1ac2378c7070de1 0x1c1c37a46b18e0e)) (q (w 0x1b0637186c08deb 0x5a365c6e30d95 0xdec00b46e38f8a 0xc8e191801686f7) (w 0x5a18fc31f002d 0x1f0c00b47078eaa 0xc5618a80168e17 0x5a190c321002d))) (q (q (w 0xdd400b4325864a 0xe061c0801686eb 0x5a386c783002d 0x1f4400b470f8f66) (w 0x1c7e3ea80168e23 0x5a390c7c9002d 0x1efc00b47278f6e 0x1cae3dd80168e53)) (q (w 0x5a3aac79b002d 0x541c240178e6e 0x1cde3ac8384802b 0xe12005c00b0709) (w 0x1db439b40118022 0x1b8e3b686e2870b 0x1c1a05cc15b0171 0x1dac3854707829a)))) (q (q (q (w 0xc563ab83148e17 0x1bea192c15d0649 0x55429846fb82aa 0x1bf60aa86fc8a63) (w 0x1c3237cc1550df1 0x1d6c387470d8e9e 0x1c463bc87108e1f 0x1c8238fc77d0e3d)) (q (w 0x1d7c39347218ee2 0x1ca63b387288e4f 0x1d52395c7630e55 0x1cbc00b47378ea6) (w 0x1cbe1518896802f 0x1d56131826111a9 0x1d6613d827702c6 0x2c00880150f99))) (q (q (w 0xfcc31047839032 0x80c342479b8b76 0x5bc135828c8f67 0x1eee1a087a28f6f) (w 0x1efe3d485d10f45 0x148a3e1c16d0519 0x1a40d347c587da 0x1a840fa8a568f93)) (q (w 0x7d6188830d0d3e 0x1f223e8c50305ea 0xc9c21f47c98472 0x15ac2e786948fab) (w 0xa7244bc63b0cae 0xcc1444a4984ba 0x102c20488d294d3 0x29ae1f1836a91a7)))))))) (q (q (q (q (q (q (q (w 0x2262454c8a904ed 0x2266344868503f2 0x2352536c46b0ca1 0x1a7a46ac17f030a) (w 0x9140f14a6f8cc6 0x3ac3554a71849e 0x29d6172830894e7 0xdc244fc4d5113d)) (q (w 0x43a53bc3db07c2 0xa640d24a79819a 0x134434d4a7b821a 0x68253fc5cf14fb) (w 0x2f2540c151029e 0x16da541c41b01f2 0x109a542c6f50e2e 0x99c14e4a878812))) (q (q (w 0x143a545c0eb1513 0x125e24b8a8d89aa 0x1e0a547c50314dd 0x18dc14e4a9189f2) (w 0x2a5633386849527 0x140c54bc2f514dd 0x2a3624d8a8c9533 0x117a54dc3a300fd)) (q (w 0x3040844a9d8a06 0x60c2ab4a9f81d6 0x38407183149543 0x2a961d286849547) (w 0x2a9e28084fb0f05 0xa7a554c0c10d61 0x4438f4aab8302 0x109a556c8210016)))) (q (q (q (w 0x16ac3064aaf892a 0x2ace17a830e9563 0x183255ac5d10aa5 0x29ca55bc59b0b3a) (w 0x1bc0864a7381de 0x2aee2e8860c9573 0x166c2d086771035 0xbac0e786de957b)) (q (w 0xb941874abf855a 0x2b0e2d086749583 0x19e2562c2650c71 0x1f32563c2cd0cba) (w 0x1a52564c0f901f6 0xc3a565c20d041e 0x24045654acd90d6 0x1b62480c20d0416))) (q (q (w 0x1bfa567c23d0d5e 0xb9c14d46ff8d9e 0x18d42ab4ad184ca 0x83410582a095a7) (w 0x2b5e106829a95ab 0x68a561c59b1585 0x19ea56cc151029e 0x5145594adb83d2)) (q (w 0x2b7e202846095bb 0x203a570c0430aad 0x3540874ae38bca 0xeec2a94ae580c6) (w 0x2b860208ae095cf 0x20b2574c5030d3d 0x5145664aeb8a06 0x2b363be88210e96))))) (q (q (q (q (w 0x68a576c5e50c51 0xf5c37b4aef80de 0x1bdc06086aa95e3 0x2bd614c81a295e7) (w 0x2bde147863f0d09 0x16743494af985be 0x198434b4afb8b42 0x2bfe2f286a095fb)) (q (w 0x1a4a580c413087d 0x2c0e26d85110766 0xc7a582c3d706d1 0x1bc0874b07806e) (w 0x2c2e1f2836a9613 0x68a586c05d12c1 0x16d433a4b0f8042 0x2b6e0f58ada9623))) (q (q (w 0xa7a589c3271601 0x38c3884b15833a 0xb7c3bc89f0962f 0x2c66268883293e3) (w 0x1192583c157160d 0x15c2334b1b81d2 0xcec2688464963b 0x20b4575887c963f)) (q (w 0x1d2c12c88269643 0x2c9633086949647 0x132a088c1110255 0x220a095c43d073e) (w 0x20da593c2e30b82 0x2502594c389071a 0x1c942ef4b2b83e2 0x2cbe32d8678965b)))) (q (q (q (w 0x5400580110e4d 0x18ec3514b318fde 0x2cd620984669667 0x298259bc4090849) (w 0x20e45264b399072 0xc3a526c251048e 0x2cf612c8b3b828a 0x132a59fc33b08c9)) (q (w 0x199c3414b4186fa 0x236c2e086829687 0xc9c1b34b4583c6 0x2d260088b06968f) (w 0x1bd25a5c4ad0a1d 0x1bda5a6c4db09aa 0x2ab25a7c4db09aa 0x1f9a556c821002a))) (q (q (w 0x11ac21d4b518a06 0x140c3e94b538826 0x2d5e2f1860e96ab 0x258a5acc3c107f5) (w 0x27f450c89d50456 0x91c0f14a19828a 0x1a6c4104b5b84a2 0x55c1444b5d8b52)) (q (w 0x16945ae4b5f82b6 0x2c9e593883896c3 0x119a5b1c63f0519 0x2d9e0748b658676) (w 0x1ce25b4c2950c71 0x2dae3ad87df1432 0x2db640a8a190e89 0x205400a80110e41)))))) (q (q (q (q (q (w 0x2dc6070832096df 0xe125b9c50108bd 0xc94190815b11f6 0x158c114819496eb) (w 0x13442884b778ace 0x29a6534828a96f3 0x23445bdc22b0bf9 0x2a944414b7d94de)) (q (w 0x2dfe243866e954b 0x217a5c0c41b0645 0x2725c1c5bf0986 0x60c2f14b858106) (w 0x2e2621b828e970f 0x2c2a5c5c3c50bfd 0xed42884b0b80d6 0x4325c6c3d706c6))) (q (q (w 0xcfc5734b8f80be 0xd8c02f834a95cf 0x61c14d4b9186d6 0x29cc0c4829e9727) (w 0x2e5636a86d10d62 0x2e5e18c831706c5 0x2e6604f80270139 0x15525cdc4f908bd)) (q (w 0x195c31686a30b9e 0x15742b24b9d8cf2 0xd5a2aec68b0ac6 0x156e2ad8b9f8792) (w 0x132626783770991 0x133e0a183e50a21 0x27404f802700fd 0xb41d3807e804f)))) (q (q (q (w 0xb604c809f03ee 0x29320fbc4bf0881 0x1245154ba18bca 0xc2c30c88829457) (w 0x2e8e4c085ed14b2 0x14325d2c3e90c25 0xc9c5114ba789a2 0x11841e383569753)) (q (w 0x154a5d6c4631757 0x1a625d7c5d3067e 0x20e41864bb18ba2 0x15d43c54bb394ca) (w 0x2ede20a843e976b 0xa424ffc9ff105d 0x5cc2a04bb982e6 0x15ec3c84bbb8b7a))) (q (q (w 0x2efe29e843e977b 0x9f62b1827d0ac9 0x14fa5e0c5330a81 0x26e25e1c5850a66) (w 0x104c23149b981c6 0x38c070870c978b 0x2e8e5938ba2978f 0x2f262c2853304f9)) (q (w 0xefa5e5c5d70d25 0xee62eb833d0772 0xda21dfc6bd0ded 0xb744744bcd8682) (w 0x5145388308979f 0x28560358a1497a3 0x143a5e9c4bf0d11 0x109a5eac49909a6))))) (q (q (q (q (w 0xa6a5ebc47b08fe 0x1cd25ecc15102a6 0xf541fc836500d6 0x1ab25edc3170632) (w 0x297a5eec31b0632 0x10a25efc5cf05ca 0x2f8618b831b01ae 0x10a210bc2a3042d)) (q (w 0xc5c18d8be381a2 0x2f9e299864697cb 0x10ea5f4c0cf129d 0x144a5f5c439006a) (w 0x9ac5834bed827e 0x4225f7c2910516 0x10fa5f8c13f019e 0xf541b24bef97de))) (q (q (w 0x2fd621487b097e7 0x18e25fbcbdd0f69 0x2fe618e831b04be 0x1a825fdc5cf1791) (w 0x8b409b4bfd8bda 0x11a45fb4bff8d42 0x300e35687b49803 0x255a602c1490a4d)) (q (w 0x301e18b83190af6 0x1a14431c2c710c5 0x21f43e94c098f9e 0x51c2924c0b8cb2) (w 0x303e1fc8528981b 0x1a6a608c08d026d 0xc644614c138bca 0x13b44df4c158636)))) (q (q (q (w 0xc6c18c844e937f 0x6a60d48564982f 0x17ac60cc4f30d41 0x5400583149837) (w 0x307e2c08366983b 0x1b4610c3170632 0xc7418c8aa09847 0x309e5f08798984b)) (q (w 0x30a60b782a30521 0x2f4a610c06f1841 0x3042615c4bf177e 0xd345bb4c1189ea) (w 0x30be6108780985b 0x13dc3504c318546 0x30d628286a09867 0xb843414c378bd6))) (q (q (w 0x59261cc5c70cc6 0x26843e74c3b8d7a 0x11a45f187b0987b 0x1f1a5f1c3170636) (w 0x2f943d84c3f980e 0x310e035810e9883 0x1952622c3ef0a55 0x31261548c478b26)) (q (w 0x312e23083c708c5 0x1a22626c46b08c1 0x31462608c4f8b8a 0x1e02229c0f308a5) (w 0x4fc4254c538b26 0x10ec1cf843c98ab 0x4ae095843a98af 0x1a7a481c9030e69))))))) (q (q (q (q (q (q (w 0x15e4612412d825a 0x316e2368c0298b3 0x193262ecc250f01 0x16143264c5f8b12) (w 0xc6c18c845298c3 0x114c27887b488a7 0x16143de445389a2 0x15b42c98c5c98c7)) (q (w 0x14aa62ec5850f7a 0x1542304c65828e 0x30946314c6788be 0x3ec1a78464984b) (w 0x227644e8c2698c7 0x31a6209846b18cd 0x1ec262ccc590f01 0x95c0e04c27984e))) (q (q (w 0x25c43c04c6b80b2 0x1ee448b87b1113a 0x119a44ec64d08da 0x11b43264c6d81f6) (w 0x31c62dc854098df 0x118a44ecc5d1139 0x22745fb4c5d80a6 0x2fde1408540913b)) (q (w 0x31ce002800d01c9 0x216c0fb85370c99 0x1a6c5bd869e83ef 0x2dee152865090b7) (w 0x43263ac0f30539 0xd3c2334c7781e6 0x31ee24a88a698f3 0x1a2263ec63d18cd)))) (q (q (q (w 0x15ec3e34a399472 0x2f6e1ea8bdb172e 0x297a4cfc25f133d 0x186c1874c7f8ba2) (w 0x30045f184729903 0x300627b852897c7 0x18aa5f1c64917c5 0x3444bb4c8384aa)) (q (w 0x164462c87bc990b 0x199c5ad4c598b06 0x30760088c1c990f 0x90c0df82250621) (w 0x5bc151821712c6 0xfe439a8c230f02 0x1f043ab84530a56 0x85e62c814917c6))) (q (q (w 0x30725a1c5b91685 0x8142e64c1d8f82 0x322629985429847 0x300a645c4e71141) (w 0x2f943d88a550826 0x300e5f1831b0632 0x154c420834d0f79 0x19ec45a86050fa6)) (q (w 0x30a23dec31d0632 0x12dc60e87bd058e 0x104c21d8c57092a 0x1ed43c08b971882) (w 0x300c3e78bdd1842 0x85c3e3857b17c6 0xc5c18c83668f7b 0x6f4027809e972f))))) (q (q (q (q (w 0x2f6c151814b04a6 0x1ac3c0873502de 0x15ec5cb8c2100b2 0x1ef405f8bf51546) (w 0xc5c18d82170f8e 0x124a10bcc27009f 0x1a8239ac4e90cd2 0x29523dec3c3078a)) (q (w 0x1ef405f8c1d082a 0xe6c163883904ee 0x1d5c42f886d0406 0x2a8e12f8c3d0f82) (w 0x2a8c3e986591811 0x2a8e5fc865704be 0x2f8c55184530a45 0x114e0278799042e))) (q (q (w 0x85c22984bf1879 0x13e027879904be 0x10e410bc63d0d01 0x1152229c3970736) (w 0x30943e54aa384be 0x1f2c629856d009e 0x13c3e5864d009e 0x2f6e27b8c64972f)) (q (w 0x319a5f1c2030b99 0xc1c3424bf58832 0x30262c686529807 0x13c3e58c5b172d) (w 0x2892027c31b0632 0x16446174b978cc6 0x309e1e28622984b 0x2d6c60e8c250c56)))) (q (q (q (w 0x22245a186650986 0x1f043ab85b9144a 0x2f943d8889d0f96 0x30765f4879897cb) (w 0x1f3c5f282c705be 0x7445aa8b3897cb 0x2d563e987c10eae 0xb1c5aa89631839)) (q (w 0x2f743da87c10eae 0x195c2688c0a96ab 0x12b409f86790a1e 0x240a605c04f0f72) (w 0x2ce41288b5515ba 0x4fc256850f09a2 0x13c3dc87d30f82 0x1ee2481c75717ca))) (q (q (w 0xa2a5aac04f027e 0x97460582c71862 0x1e6418e831b0c72 0x2f94481865917f2) (w 0x18825fcc89d0f96 0x173c1ea85ab18b2 0x12b452f85130cea 0x2fe405f8109052a)) (q (w 0x240c32c863916aa 0x13c3dc831d0636 0x13c3dc8c3f17ca 0x188a027c89d0f96) (w 0xd5c22f489d8bde 0x106427d84609207 0x2f9620c846096ab 0x2ad618e83191569)))))) (q (q (q (q (q (w 0x10e25fcc66310a1 0x12fc42f4c0b897e 0x3096277869a983b 0x154a617c50708e9) (w 0x44c1624c318aea 0x30fe0a48528987b 0xa7a620c4350a85 0x543874c5390b2)) (q (w 0x31663ef80110016 0x119423083531701 0x316e11185fe9703 0x31960b782690511) (w 0xdc2442c23f1109 0x15a2646c39308f6 0xba44474c8f8bca 0x11bc3264c9185ce))) (q (q (w 0x325607988349927 0x7ec64bc03702f1 0x18ec2a08c998a7e 0x326e2dc88890d02) (w 0xf7c33a838f06c5 0x15c45d74c9d8b5a 0x2ace0a48ab2975f 0x259a64fc1490fa1)) (q (w 0x38435a4967894a 0x2b42b046b5882e 0x12e420c8c8a8ac3 0xafe15f81169917) (w 0x32862ba857b1015 0x328e07988590539 0x1a0410182b703c5 0x2c5b742038d0a)))) (q (q (q (w 0x1d5413b42b7902a 0x2dbe20c8b9a8eab 0x19e25cdc2bf0261 0x17242a24ca585a2) (w 0x8b41e885fc994f 0xa7c022844e9953 0x136441a4cab81ee 0x2b660378ad8906b)) (q (w 0x1552656c3270a8d 0x5560aa81510ba2 0x22d2657c4d913c5 0x38c3e14cb1892a) (w 0x32ce56c874c8f87 0x113265ac5810e99 0x1914146487f90fe 0x32e62c9864e996f))) (q (q (w 0x5444974cbb854e 0x5cc4bc4cbd82a6 0x15b465d8cb2997f 0x2cec3964cb39326) (w 0x68c54080690462 0x1d3465a814f02a2 0x1dcc17282df0546 0x289259dcbd91966)) (q (w 0x17944c04cb585be 0x33061728bd89977 0x53465a8c870615 0x330416f8b3b0ed2) (w 0x2214660830a990f 0x2cec3b4814d18ca 0x8c41854cb585be 0x15f45ec8a8105ca))))) (q (q (q (q (w 0x2cec16f8cb50e9a 0x32cc3b98c870ede 0x2cee1c883629503 0x1a82379c6f30821) (w 0x32d62e78c8789a2 0x119a661c3a10671 0x331e3518cc58c7a 0x32ba664c4d113c5)) (q (w 0x13643494caf8cb2 0x3cc41a4ccb8cb2 0x33361f288e2906b 0x15dc2aa472d8e5a) (w 0x258c63281e2999f 0x15040c785bd19a3 0x14cc151816f037e 0x16043b7874d04aa))) (q (q (w 0x1da40a6856d0af6 0x3342669ccb30ee6 0x9542de81bf031e 0x15041518769029a) (w 0x33462c3853302de 0x28ac0158bd100e9 0x17340ff81d505ba 0x15042a183a119a2)) (q (w 0x534299858702de 0xa8c5ec82e50ed2 0x334c5408ad90e9a 0x514396876083ff) (w 0x1ddc184813b0292 0x3a4233472d9502 0xa8c16b8c6497b3 0x334609e810e98cb)))) (q (q (q (w 0x140c5ce84ad0ec1 0x1cb43bd82c7193e 0x54465e875d02aa 0x15bc5408777029a) (w 0x7fc3b28cb30ee6 0x319444282a31982 0x228a0a8c769029a 0xa408787070276)) (q (w 0x1c1a0aac059017e 0x1243db8a371462 0x1dbc2c881bf038a 0x534632888502a2) (w 0x1cb60b782a30ed2 0xa438380ad02a9 0x65c11282270e5a 0x16440e281bf0092))) (q (q (w 0x319444281510ede 0x1da40a682a302de 0x15dc56c414d83fe 0x32cc3b9814d0e9a) (w 0x28120a6c1ff0eca 0x2ecc53289631072 0x556204863882a3 0x7fe2b283c9130d)) (q (w 0x9e2383c5cf0c19 0x3cc629472d819e 0x53c0a9872c8e9b 0x24a20a6c14d0ea2) (w 0xd04492414f8682 0x1cb62f68a5882a7 0x14b23a8c24113c1 0x163c326475d8786))))))))) (q (q (q (q (q (q (q (q (w 0x1d96252899a8ec3 0x188c31583c50c01 0x1dbe01b83388ed3 0x1dce2df83f30c55) (w 0x1a7a3bbc4c11471 0xb1c186477b8cae 0x24a624a8bea9147 0x1be2298c31d0a61)) (q (w 0xc7437d46f9863a 0x1bf618e86fc8df7 0x31324f0c3a91845 0x96456e4a058826) (w 0x114e1cc84529463 0x214a51cc59b1919 0x198c5524a818976 0x2a162cd8a84954b))) (q (q (w 0x2d0256cc77116d9 0x137c1dc4add86e6 0x2d0609f86a68773 0x100620183730801) (w 0x2ca2201c58f1935 0xf641dc4b29895e 0x5340668aa88773 0x2bdc31e8bbe9553)) (q (w 0x2d2257bc6850d12 0x16045da4b49802a 0x1acc37d863896db 0xd0c1a080f5052a) (w 0x13c225844d1066 0x1094203832d029a 0x1740d146fb880e 0xe843444bb3830a)))) (q (q (q (w 0x2efe1ea8368976b 0x42a3dbc0e10f6d 0x31360798c2380de 0x113a646c39f0edd) (w 0xd0464dc40f01da 0x32f623985269967 0x330615682af0535 0x8344acc9590aa9)) (q (w 0xd042a94cd3841e 0x335e079810a99ab 0x138a66cc633084d 0x2dc266dc6d30e06) (w 0x10642334b7181c6 0x3d4133829e99bb 0x12bc49f842499bf 0x338e10a85e299c3))) (q (q (w 0x1a8a672c1e702cd 0x16944f54ce78be6 0x5400b49eb8ad6 0x33a63a180110016) (w 0x14323aec75d0a4d 0xcb44694ceb894a 0x19cc2d684270856 0x13bc2334ced829a)) (q (w 0x82c10a861099df 0x2f2e3178bca99e3 0x27d2679c4691815 0x7ac54249f585ea) (w 0x104267ac60d0c22 0x12c232441188fe 0x3e45c04cf7808e 0x33e6009800709e2))))) (q (q (q (q (w 0x33ee32f84dd0d25 0x1a5267ec1470261 0xcbc2144cff90aa 0x137426f888e865f) (w 0x98441e4d01829a 0xfd41f7800a907b 0x3416320843e9a07 0x341e288838b0a1d)) (q (w 0x23523acc14d0eb1 0x53435248d5829a 0xe0a680028d4b 0x234a354c14d0d51) (w 0x53435948d3829a 0x1aae0a686aa8d67 0x1b52358c14d0d61 0x53436b46d5829a))) (q (q (w 0x1b460a686d08daf 0x1b32357c14d0d5d 0x5340e746cd829a 0x223e0a6888e839f) (w 0x2bca567c14d159d 0x53455f4af3829a 0x29ce0a68a72957f 0x32425cac14d1729)) (q (w 0x5343aa4c91829a 0x175c2ed880a829b 0x1ac4364818a8eab 0x342e35886d49a13) (w 0x26a686c3450aad 0x1ac435f4d0f87a2 0xf8c3084d1182ca 0x2c008872a9a27)))) (q (q (q (w 0xdc268ac7fd002a 0x18d42aa4d178d66 0x346e0c18d19853e 0x233a68ec5910c45) (w 0x18aa68fc18705d2 0xe7c5da4d218b72 0x1cb63968980976b 0x11924a1c1591285)) (q (w 0x3442691cb8106ae 0x344613a82770042 0x223c52f8215119d 0xb2c257849d1922) (w 0xec43064d2585a2 0x159a693c5d70d26 0x34ae0c88d2986a6 0x34b626b84d30ded))) (q (q (w 0x10fa697c3291a2d 0x5ec5084d3181c6 0x34d617f89f29a67 0x15aa69bc25f18e9) (w 0x9543c74d39832a 0x16a43414d3b902a 0x13bc5984d3d8b46 0x1344419882111d6)) (q (w 0x23ae296852b092a 0xe0c1bf837907fe 0x35063b785409a7f 0x34fc2c18d438a7e) (w 0xb942d385a306f2 0x34f440e841f0606 0xde46a14d3f85fa 0x246a6a2c5a70b46)))))) (q (q (q (q (q (w 0x169c2d289491a66 0x1fba6a4c78f1a8f 0xf546a44d4b9a6e 0x20542c088eb0462) (w 0x34fc12982590f1e 0xdfc1bc8d3d103a 0xbf418182e50706 0x223a475cd351032)) (q (w 0x176445a84d50596 0x2d841dd87c10b32 0x16b42d7850d09a2 0x5ec2b24d3f894a) (w 0x34fc69e881c9a93 0x20541f18d130c26 0x188269fc2fd0462 0x9646a6c3fd0b06))) (q (q (w 0x34542d185a51a7e 0x34fe1c1837906fe 0x353e2c0857b1a75 0x34fe69a88191a7e) (w 0x1fba6a8c4a5084d 0x23ac69f4d5390c2 0x208426c883291d7 0x20526aac2e505ea)) (q (w 0xf8c6abc74304b2 0x1184268850d07ca 0x104c12f829d01d2 0xb946aa8b31095a) (w 0xdfc68a88eb0fbe 0x34f440e838306f2 0x12c4c34d5585fa 0x356e1728d369ab3)))) (q (q (q (w 0x35760f08cf904dd 0x357e4108b1908c1 0x2cc42098d5d0c8d 0xdfc1bc85a91ab6) (w 0x355413885a70706 0x2372475c8eb0fbe 0x14fc2b488dd864e 0x169412f829b02f6)) (q (w 0x161c1f385a70b46 0x34d440c8d4f05ca 0xe0c1bf825319d2 0x355612a881506f2) (w 0x35126aec2fd1a79 0x21c43f74d618b06 0xcec5b084d108b2 0x18144d7852890e3))) (q (q (w 0x19644198a5f09a2 0xcec1b483d510e2 0xb942d385a50ad6 0x1bc0d2817b10e3) (w 0x107c69f8d61102a 0x23ac6a783030462 0x34d440c8d550f1e 0x20824d7cd5d103a)) (q (w 0x1ff44f585291632 0xd9c1ea83e30676 0x1514193843106d6 0x1bc0bd81a702be) (w 0x7843b681d71236 0x2c6617285a70b46 0x352a69fc5830ac9 0x205412c8d4d08d2))))) (q (q (q (q (w 0x20744d787df1632 0x353c6aa878f1aba 0xde42d2823111d6 0xc0c17285a306fe) (w 0x11d2475cd351032 0x38c2b586e306a6 0x5ec144829104d6 0x16940d381a502be)) (q (w 0x97463a49af8b4e 0x69c0af8b198512 0x1a44d784690fde 0x96412a8ce90f1e) (w 0xe0c1bf83790462 0x23ac3d382ff05ca 0x34d440c8d4f05fa 0x1bc0d9878e935f))) (q (q (w 0x2fc19d810b0ad2 0x18dc0bd828b0d5a 0x3cc14e82a104ba 0x11a43f78b190b4a) (w 0x5bc2c385409a97 0x8c41f18d470f1e 0x352c68a85a70b46 0xde41bf82e505fe)) (q (w 0x205447587a70706 0x20646a782fd135e 0x6cc0d449af9a6a 0x158a0d4c5a70b4a) (w 0x14ec6a5c56500ae 0x1914135843d160e 0x169c2d282910516 0x169c2d28d4a9a9b)))) (q (q (q (w 0x2236172888c9aab 0x2c661a98b190fdd 0x9fc58c888d0ad5 0xb942d385a504ba) (w 0x104c62687ee84ff 0x16a40d486470f1e 0x2fc13f82890b4e 0x353407080e30dc6)) (q (w 0x1e9c17f82fd135e 0x57c14441a991d6 0x5ec0d7878f0342 0x9fe2b687a70462) (w 0x15ac1a9841d0c8d 0x16a40068d5504fe 0x9fe2d383830b4a 0xa2c32380b30dc5))) (q (q (w 0x9fc2d385a914d2 0x23ac3d382fd05fe 0x1be437b40b38352 0x137431c8ce104ff) (w 0x15243e08599080e 0x20cc32c86950776 0x26be1a98c6c911b 0x20cc268888d1662)) (q (w 0xb941c1837f06f2 0x29a617a8820911b 0x9740d487df111a 0xbf4341881d0c8a) (w 0x223605985a30b52 0x62c2ef806f10e1 0x297c23b83bb042a 0x1c7436488211066))))))) (q (q (q (q (q (q (w 0x10453986b105ea 0xa6c14e8a8b02f6 0x152417287c11a9e 0x1a0c40e825d0fbe) (w 0x642d185a905fa 0x6a4135888d0dc6 0x2cc69a88190606 0x357a0d4c8eb0f4e)) (q (w 0xb9414e80e905ea 0x2074322825d0352 0x168c2d482fd0d06 0x31d43f741a98166) (w 0xb94059825d0352 0x6a66a987de8167 0x69217ec1830535 0x97c17e43038306))) (q (q (w 0x169412c893885fb 0x21c62d1837f06f2 0x22362b785771a75 0x355a475c1431369) (w 0x297c0d285d100d2 0x8c417a88210306 0x1e3c059880905ca 0x208463f881504aa)) (q (w 0x2cc40482e505ea 0x20244468d5d103a 0xbfc65c49398166 0x246a4dac9391032) (w 0x11bc6a24b198306 0x188432a83fd18db 0x2c6440a82590b1e 0x24e440c89b50f1e)))) (q (q (q (w 0x8c417f80b31012 0x168c1bf83790b4a 0x195463688708167 0x14fc2a08c97054a) (w 0x169c2d181d70b1e 0x24e60af89f690e3 0x169c2d181a706d6 0x8c40368302936b)) (q (w 0xdfc12c8ce90f1e 0x206444683790706 0x35c085487190e2 0x31a42098902911b) (w 0x168c2cb854093ef 0x16bc4474c6d8b4e 0x34ee0c1892c9a6b 0xd045014d4581e6))) (q (q (w 0x1e3c1188b189407 0xa82438c871102a 0x27c469e4b198d22 0x1a726a6c1dd103a) (w 0x2cc6a9c5a90b4a 0x33a41188a1a8167 0xde41c1837f04a6 0x95440a80b31042)) (q (w 0x6b432a40b390e2 0x21c60a5852c8707 0x286e05985851011 0x261c3fe846d0705) (w 0x15942b18d5504fa 0x169c1bf85a51436 0x15a213ec0b31012 0x94c3a143838676))))) (q (q (q (q (w 0x25241b4878f00d6 0x286e13e88191a9e 0x32b24e0c9c10f1d 0x1bc0d3836702be) (w 0xf9c3a182530f1e 0x286c1ea8621102a 0xcec2d285a30462 0x158c13e88191a9e)) (q (w 0x169405988090b4e 0x32b609e810c84fb 0x6bc4e04d4f80d6 0x169c118856b02f6) (w 0x15b42d280b31012 0x160c40441af84fa 0x228c41f40b38166 0x69c49c83669147))) (q (q (w 0x94c3c7893980de 0x2cc40a83e70e86 0x8c40d7833b1436 0x9f42b685a70b46) (w 0x6be03789b48167 0x15b42d385a31271 0xd419c427d8f1e 0x168c2d486809273)) (q (w 0x150464b853e936b 0x169c2d181d71383 0x325e34786389437 0x23926aac0f50899) (w 0x14c0ca48e580a2 0xb1c50f89f09aaf 0xd405783209abb 0x35861d88d169abf)))) (q (q (q (w 0x1ab26b1c8c90535 0x359e0798d659526 0x33ca6b4c46d130d 0x104c5f54cf38826) (w 0x13bc3514d6b897e 0x112a6b6c5a50b52 0x16a46124d6f881a 0x13dc34d4c258b4a)) (q (w 0x35ce4da881c9ae3 0x28724ffc34113fd 0x35ca50ec34901ee 0x27fa6b9c495094a) (w 0x1af43684d758306 0x196c24e86749aef 0x60c569829a9af3 0x35ee03781a695a7))) (q (q (w 0x1c9262ec05718b9 0x15c1ab4d7d8dae 0x36062ea888e9aff 0x286e15282a91435) (w 0x35c62d285a91ae1 0x193a6c1c6590ced 0x10142134a1b9436 0x361e1a089489b0b)) (q (w 0x6a26c4c13f021d 0x36243fe846f08da 0x33c2c9878f00de 0x1a0424a8a1b0ca2) (w 0xb7c3d385a90b46 0x29a434e41a99a7a 0x29a62d285a91042 0x20542c28809195e)))))) (q (q (q (q (q (w 0x6a440e8a1b0b1e 0x32be09f890c8353 0x32ba6c5c9c90f4d 0x1fbc23587df1ae6) (w 0x286c2c788150352 0x35c441041a98ca2 0x1ff44ec87ef1406 0x20542c9878f0352)) (q (w 0x286c2c288090b1e 0x286c2c788148353 0x35c6156888e9407 0xf8c6b9c4d90a19) (w 0x363e26584389b1b 0x16a43408495195d 0x2072501ca030b46 0xa943d38a03134a))) (q (q (w 0x1f7a4d2c1a914d2 0x1a0416384bf107e 0x168c2d48a039a7a 0x29a60d482a50f4e) (w 0x1f7c24a80d71335 0x1fbc27889f70a4e 0x52418782c7125e 0x29a440e82fd05ca)) (q (w 0x20240c189a50ffa 0x1e9c3c7825f0b0a 0x2cc1bf82a50552 0x6a650d81a90c96) (w 0x28a2497c05106ad 0x169468e49a58b4a 0x354a50dc0b30b46 0x269440a4a2985ea)))) (q (q (q (w 0x29ca4d2c0b30b46 0x2a2c3544a6980ca 0x9456786db05ce 0xd140f38cd3047a) (w 0x25240d281a306d6 0x286c3c7818300de 0xdfc1bc83fd0122 0x189c1ea87c10b32)) (q (w 0x2cc311856d1012 0x28a441085a30b4a 0x57c2a2423d902a 0x286c3c781830346) (w 0xdac19388090b4e 0xfe43a1806b07aa 0x169431386230ada 0x1b421bcc0b30b46))) (q (q (w 0xcc0bc437f94e6 0x26941bc823c87fb 0x3ac084423d902a 0x1d0e19d836886f3) (w 0x205607780eb108d 0xcc24d2cad1159d 0x149250dc6b30dd6 0x2cda514c4f108d2)) (q (w 0x1abc3894ad1893a 0xfae37f83ea9aa7 0x144a37fc0c50215 0x36461ee836b071e) (w 0x1e9a6c9ca730211 0x16a43388d4d1406 0x3442134a038b46 0x19d409386769b2b))))) (q (q (q (q (w 0x366613386389b2f 0x57c2a08a1104f9 0x246c037817b034e 0x169c2d185a51012) (w 0x8f40d488190afa 0x57c6bd427d8f1e 0x180c13e854918da 0x8f40d488190afa)) (q (w 0x3445eb427d8f1e 0x366e1da89489423 0x36762d684af0ce9 0x10fc24a81211169) (w 0x5ec2b54d9f817e 0xc9c2a2815f0346 0x1bc4a4836b0676 0x168c2d28da19012))) (q (q (w 0x6a440c857d0b4e 0x60c5774da3847a 0x31b43c7815f1b4b 0x15f43018da30a92) (w 0x8f43c781a91032 0x31b43058d9698db 0x280c40e865904fa 0x19d213ec23d0ffa)) (q (w 0x175c3084c6d8966 0x18140d74da38762 0x6a440c823d0afa 0x1bc094810e835f) (w 0x1a4c0d786750cee 0x1e3c501881d0cb2 0x297c0378a7a8253 0x9f4501881d035e)))) (q (q (q (w 0x20643c7857d0ffa 0x223a53dc23d0352 0x17641c582cd05aa 0x19dc307861308f6) (w 0x4a46d18a7b0cea 0x207432c87c10b32 0x20642be87fd1406 0x9f43c7823d0352)) (q (w 0x18e422289488253 0xac42708d870a62 0x1bd4369888f0e06 0x1f042cc88b508f6) (w 0x16b430582370466 0x4a4303869314be 0x1ff4501881d0cb2 0x206411e878f0afa))) (q (q (w 0x18c3584a7b8352 0x2c345548a9f021e 0x166453d82ad0daa 0x8dc119827d0f82) (w 0x2074094860714be 0x1e3c11e87fd1406 0x181c30586931b36 0x1ff4501881d0cb2)) (q (w 0x8f40d488190afa 0xaaa13ec78f0252 0x128433a4a7b84e2 0x2a7e501881d0cb2) (w 0xe3c6c3c06f06d5 0x182436a8a9f0dea 0x16644198693055a 0x349c11b82330f82)))))))) (q (q (q (q (q (q (q (w 0x207432c86770cea 0x6a440c857d1406 0x223a54fc78f047a 0x366e3e08599059a) (w 0x366c1c7838b1b0d 0x19d433b8a9f08f6 0x8cc11b827d1a4e 0x280c40e86590252)) (q (w 0x206411e878f0afa 0x692094c7fd0352 0x604355427d8422 0x218c3d34a038da2) (w 0x1a1c34989f10c62 0x143c28884950c0a 0x8f42d181dd0b52 0x202254fc81d027e))) (q (q (w 0x15f430885d11a8e 0xf8c0d48819047a 0xac44314d47847a 0x223c4f88b250f4e) (w 0x144c24a83930d0e 0x8cc11b86070c16 0x2a7c26a84db1a8e 0x16640ee85a9027e)) (q (w 0x1e3c09487c10b46 0x184a158c81d047a 0x206411e857d07c6 0x19844474a9f8352) (w 0xf6c30486930cbe 0x351e3e0859907c2 0x351c6cdc13f0a21 0x8f454f82370466)))) (q (q (q (w 0x18342e88da09a8f 0x15f42d385a30b4a 0x36860d48819047a 0x223c592c2e71649) (w 0x136c6d083e10c12 0x8cc11b8d4709aa 0x8f43e08599153e 0xac63c781290562)) (q (w 0x8f43498607035d 0x6bc6894a9f8cb2 0x6a440c823d0afa 0x223c1738a5e835f) (w 0x136c0d782330c0e 0x16bc2d68a9f09aa 0x6be11e87c10b32 0x6bc54fc4ad0ce9))) (q (q (w 0x1e3c09482b10cb2 0x328c172869c8253 0x16942d48c250fde 0x6be3fe81291042) (w 0xac632d847b0ce9 0x6bc268812916c1 0x29da3c7c13f035f 0x351e28785110932)) (q (w 0x97c43182f50615 0x2cc6a687a70556 0x36860d481291042 0x368e07680f10d65) (w 0x6bc6d0878f1695 0x20842d285a914fa 0xb2c33b41298252 0x1e3e44781af8cba))))) (q (q (q (q (w 0x1f7a4dac4bf1369 0x20743fe89b5192a 0xb1c0a4830e94fb 0x26d43d387df107e) (w 0x207405982e51a9a 0x32562ec86d09697 0x9dc24a82c70d11 0x35c41d88c9084e)) (q (w 0x26d441087a70fbe 0x1fbc5a58c251a9a 0x20743fe85a314fa 0x26d60f4888e9193) (w 0x278c40485870ad1 0x5ec094823d0b4a 0x21144044a7d8c5e 0xcec53e882113d6))) (q (q (w 0x314c228844d02f6 0x7843b681d701e6 0x16bc64841d78b4e 0x22d433b84af093a) (w 0x78632c87c10b32 0x1b5c20485ad06e1 0x349416884270cea 0xc2415187a701ae)) (q (w 0x1f042cc81e1058e 0x8f417281290166 0x78617382e90cb2 0x1e9a3b6c9291169) (w 0xb1c18482a305a6 0x33e463386e30eda 0x7843ef841308d2 0x52417281290166)))) (q (q (q (w 0x1a4c40485d709e2 0x1fbc3fe865913c6 0x2084464823d03ae 0x1fbc3fe82e51ada) (w 0x97432341e183ae 0x104c51080e9053a 0x15122d4c5a70b52 0x309441046e382de)) (q (w 0x23243fe88330edb 0x75e0f081d70fde 0x18440f0c1eb0c19 0x23260af89449013) (w 0x75c494c13f1189 0xb1c49941d7847a 0x27ae25688a69267 0x34f253ec3430d55))) (q (q (w 0x35343d3825f10c6 0x128c289481d903a 0x3096539829c9697 0x3cc01f803d1319) (w 0x2cdc19386e2807f 0x4a42d385a308f6 0x1b3436246e383ae 0x32444998308966f)) (q (w 0x2cc3e0859905ca 0x24ce40e8659047a 0xa842ec80450315 0x24cc6b38c7f14be) (w 0x1f042cc83710d96 0x8f440e81290332 0x24ce0eb84dd09be 0xc2414582e51491)))))) (q (q (q (q (q (w 0x24cc2d68d969493 0x4ec11e881d0cb2 0x2d7409482a301e6 0x2d760eb84d10b4a) (w 0x24cc16385ad0ced 0x2cc32c81491492 0x4a4151823d103a 0x42405f8b6101e6)) (q (w 0x13443d38b5d01e6 0x24ce3f787fd03ae 0x16b433a838b0c19 0x29244d88c909493) (w 0x196426f84dd0d22 0x20740eb87c10b32 0x20825aecd37047a 0x34dc1728b5d0d42))) (q (q (w 0x13442d287ef1266 0x7746ae45a583ae 0x1c0c6ce86d283bb 0xb9434a85d709c2) (w 0x166437181dd0612 0x8f40eb80b30f82 0x207432c81290546 0x1b8e1da836283bb)) (q (w 0x7763fe814903b9 0xc9c371c3b10dc5 0x11ec2a2888f0fdf 0x19dc33c816f0b5e) (w 0x29240a48309058e 0xb9417482e70d22 0x1f042d385a30b32 0x196411e81d70166)))) (q (q (q (w 0x16a409482a3103a 0x75c26881dd0fbe 0x1db42d284430ffa 0x62a059c5a50ffa) (w 0x2fc21d4129966e 0x19e4483827683af 0x2cc6c541dd903a 0x7722ccc81d0cb2)) (q (w 0x11a4209825f05a6 0x207432c85990fbe 0x2cc3d385a50ffa 0x2ce3fe85a50eda) (w 0x4fc0eec4ad1219 0x8f440e80b30b33 0x6a440c823d0af6 0x6a604781368167))) (q (q (w 0x155211ec3f90c4d 0x17444f185a38c5a 0x169e03683688b4b 0x1aaa2d4c2190c21) (w 0x30ec368476d81ee 0x1f060c48a1c8f4f 0x1f7e10882190aa9 0x184a3fec4a50cf1)) (q (w 0x1914233481983e2 0x174078810a903b 0xeec1d886109043 0x287601281a69267) (w 0x2cba59bc3b7140d 0x11ec5794b5d893a 0x30ee02e810a96c3 0x204a692c65d0ced))))) (q (q (q (q (w 0x8c41874d3d8c1a 0x35760f486129a9b 0x33960d18ce50349 0x113c6b6c35d0215) (w 0x34407984070852 0x365e16f83129b17 0x2c3a50ec01f1439 0x840d34b0f8036)) (q (w 0x167c31c4d9d8036 0x1afc6724da18b42 0xb9c57e4da78d62 0x97c0b0884695fb) (w 0x36ae2e385449b53 0x36b633082ad0d2d 0x36be2c185e514b5 0x36c619e834104fd))) (q (q (w 0x1b426d9c5310c71 0x16da6dac2370466 0x127437b4db78726 0x58c4434db9895e) (w 0x200a6dec0df1b77 0x36fe40287a110ea 0x1ea26e0c6310ce9 0x370e3d787ad17f2)) (q (w 0x37160b082cf04f5 0x34fa055c0f50155 0x36ca69fc5330bca 0x1afa346c68d0ba2) (w 0x18ec29f4db38dd2 0x37262c1853e9b8f 0x1ea2544c0f51511 0x372e3d787a31a7e)))) (q (q (q (w 0x1a826e6c5c702f1 0x155c2e7863511c2 0x37226e7c1831402 0x21943d48dc98a66) (w 0x2cc41c4dd18f46 0x78e05981e29073 0x21aa456c0b31159 0x2cc397486b8166)) (q (w 0x236605988d88e5f 0x28224b1c0b312c5 0x2cc4fe4a098166 0x29460598a5093fb) (w 0x236a52cc0b314b1 0x2cc17b48db8166 0x275605989d485ef 0x275a005c0b30015))) (q (q (w 0x2cc44c49d78166 0x29c60598a709133 0x52008c0b30021 0x2cc52640158166) (w 0x2d160598b44949b 0x2e8a59cc0b31671 0x2cc50c4ba38166 0x2d6e0598b5a9433)) (q (w 0x2c9a0a8c0b302a1 0x2cc5d04b278166 0x2f460598bd09743 0x2212101c0b30405) (w 0x2cc68148858166 0x2d260598b489a07 0x1cb24a1c0b31285 0x2a5c3d740b38166))))))) (q (q (q (q (q (q (w 0x374e14986388e5b 0x59a6eacac31035 0x34fc3b34dd783de 0x37660ac877d0ee2) (w 0x1a8418685f313e1 0x19745624ddb85ea 0x3776090867a958b 0x1cda6efc2310611)) (q (w 0x12cc5614de18016 0x37966488cda9bc7 0x1ca26f3c0150e21 0x37a600580150022) (w 0xc4418682d71109 0x97c6554deb85ea 0x9545328a509957 0x37be16e88389bdb))) (q (q (w 0x378600a80111bc1 0x37c60b585bd0a81 0xa3202dc05b06d1 0x22126f9c15b02ae) (w 0xa44145872f04d2 0xef2397c2df16be 0x5438643bd964e 0x2d7c1de4b278016)) (q (w 0x319444243bd85be 0xbe45fe4df59b2e 0x37e65cd81369bef 0x379a644c5871911) (w 0x113a6f3c00b0022 0xbe45ff4dfb8686 0x339e17c8ce697ff 0xbda6fec5cf0d41)))) (q (q (q (w 0x3dc6fd4dff97fe 0x38060b78c889bf7 0x25a701c8390621 0x9340f14e058106) (w 0xe3c2144e078486 0x382e04087329c13 0x1202706c1fb0d11 0xfd46f34e0f8cb6)) (q (w 0x445934e1187de 0x384e108818a964f 0x1cda70accdf1512 0x1640de4e17815a) (w 0x386e125886a9c33 0xb8416c888514a1 0x37d65af8df49c3b 0x34763d488651a39))) (q (q (w 0x34ba70fc0190d65 0x3543594d2f865a 0x176434a4e21818a 0x38961f685289c47) (w 0x21442c885b91b8d 0x389e0f681649b8f 0x159a1c5c38b06c5 0x38a62c681ff83fe)) (q (w 0x1e8a2c6c58d0c9d 0x278c3498bfb97f6 0x38b60b589789c57 0x1e0a717c5e90ac9) (w 0x1e0a718c3ef07ea 0x13d47124e3389ea 0xe6e1cd85289c6b 0x1f3271bc5ef0c4d))))) (q (q (q (q (w 0x16442a04e398092 0x239c19c4e3b8b72 0x1942ec8d0891cf 0x79c3074e3d8d2a) (w 0x150401a8cc29c7f 0x174466a40358a86 0x135c1a384509987 0x34d62d68d349c83)) (q (w 0x290a721ca2b1c51 0x85434a4e45880e 0x39266788d089c8f 0x392e30983b30c1d) (w 0x6ee0dd81b9013d 0x2362726c5f70d45 0x5c419c4e4f8672 0x394e2f888d09ca3))) (q (q (w 0x395627484f30f05 0xd272bc483098d 0x38ba72ccc291466 0x18ec33381e31286) (w 0x12e42608de09cb7 0xc342e3886a9cbb 0x17c0854e5f8d06 0x398e2e785689cc3)) (q (w 0x399609b8ca90d45 0x399e2e8834113a5 0x39a6257849d111d 0x16d2735c211157d) (w 0x161c52d4d539aa6 0x39be1f9852c9cdb 0x27d2738c2c7107d 0x1ef43c18e738cd2)))) (q (q (q (w 0x524293852b0732 0x18aa73ac2f509ee 0xb447354e778b7a 0x55c0ac81be9cf3) (w 0xb9409d830c9cf7 0xd241a38d169cfb 0x39fe0c48d0a868f 0x1e0a731c33b1cc5)) (q (w 0xd8a740c4b90982 0x261c2b54e8387aa 0x3a1e11f88989d0b 0x2f22744c3e506d1) (w 0x38ec3b84e8b8582 0x21ac1864e8d82ae 0x386e70d830c9d1f 0xc4a748ce710d09))) (q (q (w 0x386e0a48e1d1c36 0x22626d4c1631b51 0xf04294421f843e 0x30e441c4e1d878e) (w 0x2012749c69f1873 0xf3453748fd91fa 0x21aa74ac6630d3a 0x276e6cb830d13b6)) (q (w 0x25da6cbca71061d 0x21ac18749778286 0x25140ce810a9d2f 0x35c079825f053e) (w 0xc5e18b8d2e9d33 0x1d2a3accdc50eb1 0x198c4fa4d2f92ee 0x3a762e286809d37)))))) (q (q (q (q (q (w 0x3a3a74fc06f1119 0x170441c4e8f8292 0xc2c2e0886a9d43 0x3a844414ea38d06) (w 0x1dd44354ea59976 0x14fc6e685429d4f 0x32ec75086229b9b 0x159a750cba10bca)) (q (w 0x29641874ea980a6 0x3ab6170886a9d57 0x209a757cb4316b5 0x2602758c7970afa) (w 0x3ace61c8a590be6 0x6fa75ac5f30ac9 0x5bc71688851286 0x169275bc53318ca))) (q (q (w 0x1a466845a58306 0x3aee07887589d73 0x20fa743ce87061d 0x296275ec9451c4e) (w 0x42a75fc6230bd2 0x3962760c06f01a2 0x203272cc2a302de 0x3a409c4ec39486)) (q (w 0x78c4a18eb49d8b 0x17942f38aac9d6b 0x3b262e081e29d8f 0x398a765c00502f1) (w 0x2ed43b74e6382f6 0x289431d853f0a82 0x2c9a3b7c58f0b72 0x160c5e04ecd8cca)))) (q (q (q (w 0x3b3e2fe89809783 0x3b46340863b1381 0x432769cda904e9 0x3a54767405d80ba) (w 0x55c4738dcc9d9f 0xce46e648e78012 0x25e276bc0051dab 0x1512706c5c71c1a)) (q (w 0x15fc68941fb83f6 0x36062e98d809db3 0x107276dc16104e9 0x69205dc0bb091e) (w 0x8b4742448f80c2 0x2a6a044c08d0112 0x13e466e4a9b8062 0x35ae2348d6a99bb))) (q (q (w 0xef2397c2a30e5d 0x57474643bd8546 0x234e18d88d29d0b 0xc0a525c56f1495) (w 0x11ac4fb43038aee 0x37463388dd093ef 0x37aa055c2670155 0xa8c6fa4deb8546)) (q (w 0xc7618e8db09beb 0x34d26d8c2a31bd9 0xc641a34d358b36 0xd1e2c38eb68633) (w 0x2226c0c59d1b01 0x196437d4089844e 0x334e0c38cd28df7 0x38526edc1491bb5))))) (q (q (q (q (w 0x103c05540018002 0x37b616f8df48157 0x36c218ec59f0639 0xa8c1a34db18292) (w 0x376e27b8dda868f 0x1a22676c59b19d9 0x19c68b4df58a72 0x15e44054e1587be)) (q (w 0x199c7644e8d8afe 0x38ea75bc6850d12 0x13ac7194ec982de 0x3b760f8860e9c67) (w 0x2ed431085e911b5 0x14fc0bb833907e6 0x16e42c185331782 0xd8c70a83669dbf))) (q (q (w 0x58c13c4e158afe 0x141417c8e4c9dc3 0x16142f8855c9c9b 0xfbc294455d8a66) (w 0x15bc2bb87909dc7 0x1e242be87fe9dcb 0x2ef62c08bbc9dcf 0x230c6b18e630d31)) (q (w 0xe5c19c48c389b2 0x14cc64c8bc09dd3 0x381c4878eb49933 0x3bae2608338921f) (w 0x78a776c5750f45 0x159246dc8db152a 0x5640ae877d0bca 0x3bbe31d8684952b)))) (q (q (q (w 0x3bc63d4856f0f45 0x9e2779c57b0f51 0x130c5934ef584c6 0x12544864ef78976) (w 0x134426c872c9df3 0x3bf6759886c9df7 0x3bfe18782451131 0x217a780c13d0e8d)) (q (w 0x2f4a3d9c6630f66 0x2c243bf4f038b8e 0x3c1e04281369e0b 0x130462c4f0989ea) (w 0xccc2a24f0b8972 0x26ec0874f0d8b8a 0xc4a787c13b028a 0x1e0a10fc30d043e))) (q (q (w 0x3a72788c4bb0986 0xf042b54e9d8986 0xaa42c64f139716 0x14cc0b8898e9e2b) (w 0x103432f84809e2f 0xb3c36a448189ba 0x98413b4f198592 0x2a2471e8cd69e37)) (q (w 0x13c6b383430542 0x359a42ac0f310aa 0x3cc67f85cf0706 0x162c1c1c0f3123e) (w 0x2aa42ac8550f52 0x17c0328d090236 0x335c084894f0422 0x13c12f8d37053e)))))))))) (q (q (q (q (q (q (w 0x1407e491f81e6 0x215c03f8137000e 0x20c3a8809707ea 0x1d4c77f82e114b2) (w 0x247c42a409784a6 0x25a42ac5490332 0x103c6844097897e 0x3bec629844d1c7b)) (q (w 0xb9417480970f42 0x1ac09d873310aa 0x42402c805f00ca 0x3cc027844319ae) (w 0x15240cc891f0f3a 0x4fc3d040979b16 0x42477e84bf10ab 0x1e743a980970f5e))) (q (q (w 0x3cc2a48d8b123e 0x398c43f40978332 0x3c764958c531cc7 0x97c4438b15123d) (w 0x31343bf4b1581e6 0x152404b8cd7162a 0x2c561f78c58812f 0x314c22682e91c79)) (q (w 0x38f6079804f1946 0x3c7626c80f31e39 0x3bf278fc46f18c1 0x3c7c3ce4f21897e) (w 0x136441d88c29e47 0x3c9602284509187 0x3b42793c0f7053e 0xf142b54f299c1a)))) (q (q (q (w 0x3cb600889869e57 0x3cb2797c57b0c19 0xccc2b385650792 0x199c332843f1286) (w 0x3cb62c385330c7a 0xe140088015063d 0xdaa798c3370666 0x1b941984f33820a)) (q (w 0x3cde1c483669e6b 0x24aa02ec0f100b9 0x3cc6298e3d008a 0x33c04b4f3989b2) (w 0xe0c0d88f129e77 0x3a1c29482e505e2 0x2ed46f0814909ea 0x1a1431e8665087e))) (q (q (w 0x12fc3a9868b1dde 0x34220d8cd8b0f3a 0x328c22282a11bf6 0x2ed602780f31ace) (w 0x3cbc2d58f2d0d01 0x1344348852907aa 0x362c3ce84bf0886 0x314c7928e3c9e27)) (q (w 0x3c4c5da4e3d81e6 0x6c41708a590412 0x33471e8e1b0292 0x1d4c05f85490182) (w 0x29aa0d8c7a90332 0x3c74011801b0ada 0x1e840cc85491e72 0x37820d8c7a90362))))) (q (q (q (q (w 0x12fc0a48e3510a6 0x9543b98d8b0f3a 0x162c78e87a10b16 0x4f439941b18362) (w 0xb640868a5114e2 0x52410f806f05c2 0x2ed63bf8753097e 0x3cc789c13f1571)) (q (w 0x3c945da87a09e4b 0x1e740d882ab0efe 0x362c0798f3b0f56 0x15fc6c34097812e) (w 0x231e09f88c68363 0x362c3ce8f1f0f42 0x1ea42c48f1c976b 0x1e7478f87a1176a))) (q (q (w 0x25e79d80971b16 0x37825dac3af15e5 0x45439b4e9d9d3a 0x25c77e87ae9e3f) (w 0x1cb2796cf3b0ea6 0x12ec2618de10a0a 0x1e7404b87af1e5a 0x378204bcf3b1b16)) (q (w 0xd9a396c4bb0986 0xf9c02d4f2d8662 0x3ce6206844c80b7 0x16c464a4f3d89ba) (w 0x36d41ef86130c22 0x103c6aa4c958dee 0x14445468af0881f 0x5f44674af19a0e)))) (q (q (q (w 0x20404c4d5585d2 0x2aae07b8aaa8133 0x2cb279fc6b10d19 0x105421c4b2d8dae) (w 0x30e474a4f418976 0xb3e1678abe9e87 0x212a7a2cdfd13a5 0x3d2609f8f47819e)) (q (w 0x1a82752ceb31d49 0x3bdc27e886d1122 0xbd461b8b83164e 0x3d2e1e389869123) (w 0x3c0ac815d0ad6 0x17943318c131d4a 0x16e42c18c989d4b 0x3aee0678eba9933))) (q (q (w 0x4fc7a6c0cf0212 0x1df41638a590412 0xc2a7a7c7d3103e 0x37da7a8c2550546) (w 0x1d4c6f081e309fa 0x30dc16f82e105b2 0x37de5c18b9705ea 0x12ec2618e95056d)) (q (w 0xbd46fb87a910ea 0xa8c0b482889ea7 0x1d2c1f285a69eab 0x2e242a245a7967a) (w 0x169c43581731713 0x18ec31f8ec90f2e 0x16e44448a250682 0x1ebc16f877d0aea)))))) (q (q (q (q (w 0x21ac31f8f548b4f 0x9541518f511d46 0x130c7634ea385be 0x222475786230976) (w 0x169c40885b90b06 0x3d4c3d7877d05be 0x3b2603587468b4f 0x3d4617088390165)) (q (w 0xe147a9c4150c8d 0x32e27aac15b02ba 0x3d445cb4f578552 0x3d6e072843e9eb3) (w 0x5400580110646 0x3d762e28f31070a 0x21446e386651e61 0x10c44298f309ebf))) (q (q (w 0x16e45e48bc30bce 0x1ac7444f6198be 0x33c41087589d13 0xc4409d8f4c8eb3) (w 0x1e243fd87b910d6 0x2d6c17082c70f42 0x1d8c52c820905b2 0x3abc6ad830a9043)) (q (w 0x1e843b182ab1042 0x15141fe843e9043 0x29645ad8e3687fb 0x13a46094d5b85b2) (w 0xf545e687f89ec7 0x17bc31186270b06 0x2e240b9876303c6 0x19942618d1500de)))) (q (q (q (w 0x22242c0863b0c7e 0xb7c5128eaf1686 0x3ada5e6c5b90ec6 0xbd461b4eb794b2) (w 0x12ec2618d14986f 0x78a7b3cf5f1ecb 0x199c7168e07113a 0x22762c885b90c76)) (q (w 0xa22703c2f31831 0x55c0ad82df0546 0x3dae684829e9ed3 0x3a14428889d1ebd) (w 0x9946854f6d897e 0x174c3ea8e149a17 0x253c5008cdf017e 0xd0412f81831556))) (q (w 0x3bf43fc87fb0f72 0x11e443682c70ec6 0x217c2e28d15082a 0x20143388f651b7e) (w 0x1ffc7738e950f12 0x1f5640287631872 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1324114371378741267),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(19,62871669684270893737582734),(22,66800826099900788803485832),(26,1044959372592316565),(31,5838544903),(39,67),(45,508963937195270151),(46,47831507533831),(68,1040455773099253903),(71,113260906021007),(75,139103724535895),(76,7674566190327542120583),(85,47830500802579),(89,9408979020801499439266),(92,12081062043),(93,117661972979867),(131,83015275544584),(136,698225990771489792647470661644),(148,262474118076930293647676858374),(149,76170591758970140204089492),(150,1148555358832386199),(166,2150098844208105591415719610859524),(167,6912983127),(168,9408924946269285400736),(169,508963389251969065),(170,549493036716564530),(178,1315075283132653572),(179,1315079681447600132),(188,810742502202318980),(197,10847144907794660253702),(202,95668787273862),(203,126455515504774),(212,67102983902946036691419280),(214,101716705206406),(215,68726724976693),(216,62127776235561),(221,70427603671345663134802062),(231,1806001728584532012),(235,990910679573217301),(238,68727060832288),(240,4169459613797343174701),(241,102266259734690),(250,9408839381175101571232),(251,76473745582604879591547028),(253,1062973770028261549),(255,8560329705974331129990),(257,9335178522162974015650),(265,3355828239),(267,139104060408019),(271,9335043396581496996000),(286,8892402629996791070865),(311,102266662445202),(318,3837206520499544596488),(319,32040297801484556246286402),(344,68726725271643),(347,1080983771162443888),(351,119859586490514),(352,1144046262788087982),(353,124258908332187),(359,4649056922774018629678),(379,1148539962448511138),(382,56629010014249),(385,544992182982221832),(394,80273342496835),(395,32039855016569794759639046),(396,262474421489161483201370275844),(398,445905846972022855),(399,887298196832829572),(400,896305396087570564),(401,950348591616016516),(402,124804368744580),(407,382851053470777349),(408,1459212463857246212),(412,116561924366468),(419,1139537711465832610),(421,12027736550504854511622),(426,594278926303732231058777817224),(427,126457663250566),(428,126458200121478),(440,15053020595190753755202),(442,923326993851793540),(444,2147647507),(445,932334193106534532),(447,32038969451239472898433028),(448,986377388634980484),(449,1044962115666501694),(450,119860593524899),(453,468425493705179204),(461,8744770122915042140320),(476,69826572378191),(478,1148557009375109289),(479,10810269458237556883522),(501,2271892347914856037619194541916176),(510,4787208281858330549579496553808040),(512,131956429430928),(513,9335174030110164943016),(519,6308945939),(520,14757823148216879308818),(526,981902380739747986),(553,1139529467276435661),(554,68725181423666),(558,53332018872340),(576,572007736318550042),(583,468400752277372935),(587,572010485097603104),(612,138553499295956),(615,6510329873),(664,27112816739),(685,131407277514886),(686,140204444541135),(687,855785096082620477),(688,999887088206897294),(710,136904701313193),(716,8389533793),(721,554003234286264358),(722,4685981958661636603945),(723,5132046381202757189533868386607156),(724,4169432579004298559535),(729,1639378441600868428),(730,1639371844329504812),(731,1639378441399271468),(742,1135039063399170220),(751,13503521126143398363182),(752,13503584177088541343790),(753,13503584176538181550126),(764,1144046262788341966),(765,1144046262788341934),(766,1080995317645164718),(767,1144046262788145326),(768,1144045712428351662),(822,1017933926738911410),(823,1144052860663316666),(838,122106193763040056035655730),(850,1751936540138848260),(851,53332622876704),(852,1769950938648330244),(853,1787965337157812228),(854,5839142982),(855,1751958533056086060),(856,1823994134176776196),(857,1842008532686258180),(858,959366236768223379),(862,3252517),(864,3350821),(865,3186983),(867,3252519),(869,3350823),(870,1769972931565568044),(871,14352044320389790793794),(872,1783483730447679532),(873,14499618272979467206722),(874,1819512527466643500),(875,1842030525603495980),(881,57180980633668),(883,3252549),(884,3318085),(887,3252551),(888,3318087),(889,2150158273189152981948456065581074),(890,14942340130748496445506),(891,14610298737421724516418),(892,26643054691),(893,4686035996358868656213),(894,26374619235),(895,46730720731144),(896,3285359),(899,1076422440597127248),(901,80273342496875),(902,756685010740740136),(903,954843394345042004),(904,1134987379439861884),(911,1143994578694602878),(912,1080944183911415920),(915,963850593599782998),(916,1035908187637710950),(917,1008886589873487968),(918,9335047913926496256052),(919,1148557005348479124),(922,9408852908469007302810),(923,810728206269186100),(929,109408386940936),(934,6308945958),(936,7674633757517434462344),(938,1080990362929848399),(940,32039744250527062904127529),(942,1013430876934627488),(944,16712081624),(946,4612122914324513988628),(948,76775681939149551442460846),(950,14647106643978392584196),(951,1139547611097366716),(953,9335137996365679403184),(955,9335065929974206136480),(957,140202632265851),(961,1117012568181407864),(967,20771378196846996932004104412875571244),(973,1085498367651094733),(979,32038674249289998237212676),(985,140204712886445),(987,959367887847760019),(989,1035926876180766772),(990,140201759989950),(991,8855473082259450224692),(992,57181517570055),(993,7859141737249454235781),(994,8892344075504718643407),(996,508963935249268753),(998,1116972980930379896),(1000,1148536114828820640),(1002,5132043908650434567859254959276119),(1007,468430992672546863),(1015,108308875436111),(1022,563017030140862524),(1028,508967238012370989),(1034,2576128482901506715617684325851140),(1036,4169432579004164341805),(1038,999917328065257622),(1040,626472622171558074919645085783),(1047,56631157776466),(1048,46732801212438),(1049,69827377741886),(1050,69825498636373),(1051,563009333223923780),(1052,140200551743650),(1053,69825297276990),(1054,46733271195701),(1055,5704745013),(1056,9408812373322977894598),(1057,468430990793293846),(1058,56631157776406),(1059,21103644531929143014340069997037010948),(1060,131401304367238),(1061,5838733332),(1062,572024230469492798),(1063,140203706269907),(1064,139105000104156),(1065,139104395952347),(1066,123157382332449),(1067,1013432525396541492),(1068,51682885394454),(1069,9408965509455546138830),(1070,4161183766),(1071,140204713017564),(1072,50583374045204),(1073,12684009522),(1074,1067452076055724084),(1075,1067469668241768532),(1076,138549270642784),(1077,12819202210),(1078,140204712886460),(1079,136350247354464),(1080,1013430876934635665),(1081,12950091770787864870978),(1082,140204712886453),(1083,140202833838296),(1084,65288635762665729982890036),(1085,4464621033075656753200),(1086,17114808542),(1087,572017632124526614),(1088,139104999932085),(1089,140204713017532),(1090,102266461036706),(1091,3557064724),(1092,139104395952316),(1093,139104060145843),(1094,46732801130504),(1095,262470492037476332793191841836),(1096,77078356138418526380900392),(1097,959370087072440467),(1098,140202833264782),(1099,9261305965378909757502),(1100,9335043396581027332258),(1101,9334881263145144549524),(1102,9335183037308547178658),(1103,69825498669118),(1104,9335052421375286984858),(1105,855785095008264245),(1106,9335065933273479381197),(1107,6510329948),(1108,382843355748802580),(1109,1148557008301629628),(1110,8302007725051375820960),(1111,382843355278901268),(1112,68727664812085),(1113,127558516768877),(1114,69827377725500),(1115,127558517137613),(1116,8892402627796425637969),(1117,990910679573217485),(1118,4026966052),(1119,68725651243059),(1120,45633759518740),(1121,8560329651540653170750),(1122,62128917299232),(1123,69826572460119),(1124,11073658933),(1125,2271904730338006202848682145497134),(1126,108308875313222),(1127,4161183782),(1128,140204713033950),(1129,32039670540121858879045636),(1130,2150190453584585897409895756611588),(1131,262470492258846274375257702404),(1132,9298240004618700030148),(1133,9335043392732535292066),(1134,109414628261968),(1135,3837233538248413872133),(1136,12818202662),(1137,68725986951200),(1138,549711271242537766875483488391),(1139,76473118397805572631363747),(1140,846777897163571373),(1141,62128917282833),(1142,81919790981188),(1143,8560307153885360767068),(1144,130300517498972),(1145,130300651741276),(1146,88517196349520),(1147,69827377856604),(1148,62128917299292),(1149,1139534965237235890),(1150,9371954865036054929461),(1151,127558515990565),(1152,8523227183),(1153,69521425955105635693084806),(1154,563017030879158357),(1155,972894631594008597),(1156,436895898602676292),(1157,50583239565348),(1158,62128917282848),(1159,347128062080518212994444297075377734754466),(1160,1085498367650955437),(1161,1148555905367113890),(1162,6510256196),(1163,136904768676053),(1164,5839167558),(1165,62125628530726),(1166,17114710238),(1167,459414994304696340),(1168,122601385541654),(1169,563003286044188704),(1170,62128917102633),(1171,109408991060009),(1172,7584096350),(1173,69825498636358),(1174,3557081110),(1175,126457663250575),(1176,10133700616),(1177,508963938873499696),(1178,1044959372122824868),(1179,508960090515308561),(1180,116561924366485),(1181,103365838430368),(1182,10133700628),(1183,563017029805252677),(1184,277331515939624790701357154348),(1185,1040433780048076967),(1186,5704687652),(1187,50583239688245),(1188,57179973926953),(1189,963849490866184201),(1190,8855193813450471309344),(1191,4026966036),(1192,1148542163887808659),(1193,563003285440167968),(1194,563012082338537504),(1195,508963939007643716),(1196,495453140528119846),(1197,563009333223923732),(1198,57179302821929),(1199,10804690952),(1200,2147549191),(1201,103915996954786),(1202,68725651431484),(1203,563003285440069692),(1204,1044959372122628260),(1205,828761849185280148),(1206,46732801359908),(1207,5704515592),(1208,6510256169),(1209,11275468809),(1210,92368640671764),(1211,53329065574417),(1212,1139538264241578148),(1213,855787295642878097),(1214,9999482902),(1215,47834460635158),(1216,140204713033918),(1217,12818104342),(1218,117658549403664),(1219,117661570228358),(1220,29139205685253),(1221,2147647493),(1222,47833453740054),(1223,1044959372659425413),(1224,5839044646),(1225,16712007861),(1226,508963935249285137),(1227,62125158744081),(1228,972895731106103391),(1229,563000534983155732),(1230,10133848102),(1231,8389042196),(1232,8389042226),(1233,1024053),(1234,314470623812366244741155962896),(1235,999903581619470359),(1236,9371909852130196578344),(1237,140203706269883),(1238,999917878962200726),(1239,1040453574143393927),(1240,563017031214342189),(1241,311992929939422362203222278210),(1242,2150158270771006118243477641109550),(1243,1017933376647291026),(1244,959367887847833733),(1245,1008885487810977801),(1246,127558517104804),(1247,68010194893611054185111712),(1248,8707908162161353261224),(1249,972895731307806868),(1250,11207614486),(1251,68727664713788),(1252,68727664713781),(1253,8389320789),(1254,1085498367650930864),(1255,1121523864994226360),(1256,8523404687681584226503),(1257,4058752127208035762198),(1258,7010591509857741045905),(1259,9408686255487759679633),(1260,136904298913976),(1261,9334899279194196557984),(1262,508963937195270152),(1263,68725181661204),(1264,138554573168781),(1265,572024230469492830),(1266,136904298897592),(1267,136905372786872),(1268,136904701427878),(1269,8389402718),(1270,8302007728900404797638),(1271,1013430327178879174),(1272,103915996954748),(1273,16711999672),(1274,17114808545),(1275,9187514498681872752846),(1276,1121524412400402484),(1277,8389304402),(1278,103366442369169),(1279,468430992404308006),(1280,495453140528185385),(1281,2150098843603384418182525842767876),(1282,1121518367436087446),(1283,69827377872990),(1284,1085470876638658720),(1285,1013428677844271264),(1286,8892344072205848141984),(1287,8597155632980245651604),(1288,6376087637),(1289,136904701575352),(1290,62129386848273),(1291,855785096015569056),(1292,101167217787025),(1293,25390246427791075900964868),(1294,468412297619251205),(1295,69827377668156),(1296,1013431976379195542),(1297,124257968619629),(1298,139105000104124),(1299,1080981565830127687),(1300,8302025743299115614368),(1301,1044962122310688903),(1302,572025879736934494),(1303,130857387475110),(1304,140203907317905),(1305,1022420481855627428),(1306,108308875313160),(1307,1022418282630906004),(1308,15053034108739421585474),(1309,130303671771268),(1310,132506654916774),(1311,468418346275381265),(1312,9372026932528314458153),(1313,56630687973398),(1314,136905372663992),(1315,495453140528324646),(1316,4612235519711716900941),(1317,4686017992406793510960),(1318,1148550412103983266),(1319,8855391997672062066729),(1320,1013411083040686242),(1321,16712081592),(1322,9335065929974743187604),(1323,9408970012501860516002),(1324,139100905914530),(1325,130857454854342),(1326,1139548160316375237),(1327,69827377872958),(1328,9408924967160610390178),(1329,140202631716886),(1330,1085468677414166688),(1331,138004548583588),(1332,218257487486985),(1333,508963939007627272),(1334,136903627808952),(1335,140204712902846),(1336,102266460979345),(1337,218257487486980),(1338,846777896827879487),(1339,123314603042287727034376258),(1340,2147549189),(1341,136351858360373),(1342,14647106646730057334788),(1343,140204510666847),(1344,139104395944149),(1345,968371786755506323),(1346,37480722203628425615786028),(1347,50583642480660),(1348,5838979091),(1349,507923),(1350,69825498669088),(1351,140204712845502),(1352,77078171589914098054824056),(1353,5570543638),(1354,1085495069048594558),(1355,17114833118),(1356,17114833111),(1357,13221855373),(1358,1148536666665402566),(1359,68727664902241),(1360,468430992672604201),(1361,8389304373),(1362,140204712763580),(1363,1117015317564457080),(1364,222655533981702),(1365,47832111587335),(1366,1144034165945630846),(1367,121501739794452),(1368,1067415241476603984),(1369,140202833576112),(1370,572019282063188035),(1371,62129588469840),(1372,2751725590),(1373,4685981960860727042128),(1374,16912310332),(1375,4649056922774018572332),(1376,103365905481791),(1377,8389484636),(1378,68726054076475),(1379,8389361723),(1380,1117010915222388856),(1381,69827176046639),(1382,9371792762942964875280),(1383,33853833920188962826453008),(1384,68725584339012),(1385,468430990793490473),(1386,3288719382),(1387,27491079413798),(1388,1080965077786296336),(1389,68725651152941),(1390,138553499295951),(1391,999917878961684563),(1392,468430992672219143),(1393,9408974517205159870566),(1394,46731995906053),(1395,468430992672809039),(1396,140204511518910),(1397,1135029716073300092),(1398,9408924972660920287408),(1399,57177356419108),(1400,119688342092277903646015520),(1401,262470492037476332790708486148),(1402,3837206516650515554312),(1403,9335043410325660934292),(1404,1139531664151838868),(1405,8523702366),(1406,8523595835),(1407,1148550411634589886),(1408,990910129817288852),(1409,572024229395554336),(1410,468427692862652424),(1411,108312969494662),(1412,2751725588),(1413,57181114761233),(1414,2751725575),(1415,468396903785209861),(1416,110016861820450415651160108),(1417,990910129816895557),(1418,68010121088617062100770900),(1419,76170185763930494244798588),(1420,572018181947047958),(1421,999917878962077719),(1422,8191322758106854899847),(1423,972895727079120967),(1424,1135044559480275068),(1425,1144011620587798544),(1426,8523726907),(1427,981897982156013608),(1428,68725181653069),(1429,277331515939624790701357154365),(1430,277332120402588641210264829996),(1431,68725651497020),(1432,981902380337037398),(1433,1148548762098712766),(1434,999917329072046230),(1435,572025878461669447),(1436,1148550411030200482),(1437,490949539357368390),(1438,132503903371409),(1439,999917878961684551),(1440,6510329941),(1441,139104395690171),(1442,76473782548131927001776290),(1443,108308875231240),(1444,981897982156251301),(1445,436895898468458528),(1446,122408425186410819356295234),(1447,119688342092277903713206338),(1448,1004420928631717972),(1449,1121517267924459668),(1450,120411020517526),(1451,7423673909982550660257605573017646),(1452,1080987069898653895),(1453,132503634845858),(1454,68725584339004),(1455,103366442524835),(1456,2150170654704944627616123445100548),(1457,1130504673687797908),(1458,999917328870326343),(1459,999917328869679127),(1460,549493036112404503),(1461,954864288219693072),(1462,126455112474729),(1463,1148538315999994054),(1464,7859209291242790887558),(1465,972895731106570438),(1466,626461136084909589234153734276),(1467,8560329705973257404550),(1468,122602056712224),(1469,16711876789),(1470,9408979020254428250318),(1471,1144052860663341242),(1472,69823657410009289765077124),(1473,1148557009375371469),(1474,7674638264415596716172),(1475,110621361574187586971574311),(1476,584376011005927966967250436260),(1477,1144046262788169902),(1478,468427692862636064),(1479,2147663879),(1480,98531291680774055686422596),(1481,56629009989679),(1482,2150190453584585924434242635448324),(1483,140204713058492),(1484,7674638256168252850309),(1485,67103426629303556386209934),(1486,5172564151737207253092909745405990),(1487,131407076188294),(1488,1148550411634221218),(1489,9408979020801096720546),(1490,4169450606599229276177),(1491,122602056810576),(1492,124255820685381),(1493,69521204589670402033369222),(1494,8486475169637499846790),(1495,62129319985231),(1496,572019281996005438),(1497,468430988847120391),(1498,2150158271677700505475193954680836),(1499,990912328840544404),(1500,846777897163530388),(1501,1085495068713197741),(1502,131952670613609),(1503,114905944997896),(1504,132506990731428),(1505,136905037242564),(1506,972895731307823254),(1507,7859128219301800099880),(1508,136905171460193),(1509,572019281391935567),(1510,5132046384530513197163849456476201),(1511,101167217918125),(1512,7010609527006506008721),(1513,1139540463198052540),(1514,563003285842878496),(1515,52232909922324),(1516,999917328870719511),(1517,1148541614534819985),(1518,712771),(1519,131404458352765),(1520,5704802357),(1521,1135039063399170237),(1522,999919528296767638),(1523,137454457340082),(1524,491573),(1525,990910679573217413),(1526,6510313552),(1527,544758000333941088814342766726),(1528,6509994006),(1529,114903663280136),(1530,999919528296767623),(1531,8707908162161957347509),(1532,140204713058524),(1533,9187289257670024634420),(1534,1148550411030347951),(1535,1148539962515521686),(1536,1148541614803255456),(1537,1139548159443673249),(1538,123709958095064),(1539,66528037576771),(1540,1121523315305283753),(1541,9335065929974743187652),(1542,8302034753247350751377),(1543,8892344075504718184593),(1544,8301967182757513920662),(1545,1148555360108077278),(1546,69825498636355),(1547,5839020054),(1548,1148548761964372158),(1549,1148550411231813822),(1550,1148557009039925461),(1551,544974042382540808),(1552,8120721449),(1553,2751643668),(1554,1787965340110962692),(1555,8892393620597439586480),(1556,103366241099924),(1557,76472860084840646567043220),(1558,70126220951342273124434054),(1559,136354006220897),(1560,544996034964373574),(1561,140203706294462),(1562,140203706147006),(1563,17114734799),(1564,140204712648866),(1565,22541464928263),(1566,9224227824150620029075),(1567,123709958095056),(1568,8560307183028324827285),(1569,2147647505),(1570,8302034751047723122833),(1571,136903694680233),(1572,16711876777),(1573,972895731106570390),(1574,5838807060),(1575,139102986543292),(1576,139103322087612),(1577,51682885287958),(1578,6510272532),(1579,972894631594926228),(1580,981901280825409620),(1581,1144046262788145329),(1582,972895731106242695),(1583,136905372786904),(1584,16711999704),(1585,999917878962151559),(1586,12550840489),(1587,999917878962176135),(1588,1121518367436087431),(1589,72846340682231216505757705),(1590,68727664902229),(1591,136904768757975),(1592,1139543212446990500),(1593,12080816263),(1594,5838979122),(1595,5838733320),(1596,8191322758109539254407),(1597,14831853662),(1598,1130525566757953671),(1599,572025879736934462),(1600,8892407118750662754464),(1601,1085497268139327657),(1602,46731995906065),(1603,140203706007647),(1604,127006747730084),(1605,1139534415481462938),(1606,121510263562405),(1607,9408924972660920205478),(1608,314468809833471633322033012780),(1609,136904768757973),(1610,65799361937179488720926154768555393065),(1611,4685914399718014181426),(1612,9335137995813507465384),(1613,5839044627),(1614,4612235519711314026566),(1615,1148541614467514530),(1616,131956831363177),(1617,6308945982),(1618,563017029805056045),(1619,1017926228882333860),(1620,131957436235919),(1621,47834259169287),(1622,1476534280),(1623,7584096348),(1624,121504558719036),(1625,6912925715),(1626,140200484135007),(1627,950360688592978068),(1628,16711614633),(1629,1148557009375518910),(1630,74961702850860256048349344),(1631,1139538264241643693),(1632,4094124070),(1633,4685981958661636636759),(1634,1130525566690705558),(1635,77077802650529023699435670),(1636,1004372544080191591),(1637,572025879535558743),(1638,68725986557969),(1639,4464607518428148080678),(1640,1342316552),(1641,57181517258799),(1642,495453140528414807),(1643,5838635016),(1644,54432000286740),(1645,311992929976338370547801489474),(1646,1148538315932745878),(1647,5838782483),(1648,563017029335531597),(1649,13503584176538181550119),(1650,88255421988844984502124548),(1651,1148555359436914863),(1652,981897982155816976),(1653,563003286044188752),(1654,2535581007851702181243768159764486),(1655,9408852905719624155286),(1656,508963937866604583),(1657,1139534415213011140),(1658,2515298598550982996049172416266306),(1659,999917878961578119),(1660,1040455223477985427),(1661,69826371084375),(1662,8302034716959037333646),(1663,69826370846742),(1664,2576128491667288936085707345477676),(1665,1013429776952729733),(1666,1022438075987951764),(1667,53332622811168),(1668,252559716987521837668862312452),(1669,262463237486299344951694114820),(1670,468430992672342023),(1671,72240992499850645983035528),(1672,163426221028544491710826299398),(1673,508967238012510256),(1674,1008926177124515936),(1675,262470492037476332790507159556),(1676,495453140527923222),(1677,495453140527947798),(1678,71937727887663422805770292),(1679,69825901010991),(1680,1139543212446843056),(1681,549710667369995814319500083332),(1682,68726724984891),(1683,4686022496006420889679),(1684,8560329705974398238855),(1685,8560329705974398263431),(1686,119687567288493311217205314),(1687,9371594577066536017940),(1688,8117526774614708363397),(1689,1071983720074371111),(1690,309519165997544756919495245870),(1691,5838979125),(1692,71939609680754868823064710),(1693,56628405936150),(1694,8854932610720404930640),(1695,140203907670182),(1696,8707908162163501007045),(1697,1062977070576599244),(1698,56630687735849),(1699,1010196855158174857030877593632),(1700,1071984270166999079),(1701,1071984270166999175),(1702,104466222415921),(1703,180241),(1704,563003285440184340),(1705,33853944816841031409844268),(1706,69822545518633),(1707,95668787273879),(1708,117661570228361),(1709,76473450484232698465853602),(1710,4169450606598088532013),(1711,7342691439533838475398),(1712,2150170653798360943369593620054020),(1713,69825297104934),(1714,47833453936662),(1715,5839044670),(1716,9187491977934352736390),(1717,1139534415213011077),(1718,39037293477908),(1719,51683154124870),(1720,2150158270771006118244577354039340),(1721,572010485164728400),(1722,468430992404308009),(1723,1319612968828518444),(1724,68726725238869),(1725,57177826205732),(1726,1652879341253935148),(1727,126457663250599),(1728,279808000370424893023302664236),(1729,69827377856572),(1730,116004651442196),(1731,57179973910569),(1732,6509723656),(1733,712789),(1734,572019281593335895),(1735,623989487689483388551901577412),(1736,468427692728123400),(1737,1787965338097451012),(1738,6174711890),(1739,7010609527005029597329),(1740,67076786634771),(1741,6510329936),(1742,468400752277233669),(1743,64383048409765315906641941),(1744,7181320242),(1745,1842020080779714564),(1746,57181517193252),(1747,2109534022582507853437706254204932),(1748,2576128482901506729126833940480006),(1749,1139534963693428900),(1750,69825297096763),(1751,140203907670214),(1752,1085491217402503330),(1753,2662693),(1754,14610330271413866733609),(1755,1639378441399410732),(1756,119688268305299409180672066),(1757,29139809763333),(1758,46732801286149),(1760,68726725247027),(1761,8117378109642684366900),(1762,29140078370836),(1763,1139543211641438377),(1764,132506990731460),(1765,6641575533350331662388),(1766,76473118397796776538341508),(1767,9408839333890665005097),(1768,9334935305787561263156),(1769,549493036112404519),(1770,16912310364),(1771,1315111018065862660),(1772,89618654298214),(1773,9408879932813201547388),(1774,563009333223497749),(1775,855787295642746929),(1776,981897982156111924),(1777,8389484629),(1778,2150173131189928839054456693186604),(1779,1135026966690889852),(1780,1035947774888738918),(1781,1148517422124515488),(1782,139100369002656),(1783,1148522921024987298),(1784,1085495068713132201),(1785,101167217795220),(1786,1139538813594861733),(1787,1148557009375371316),(1788,8191336241416805433486),(1789,5839142919),(1790,140202632265839),(1791,9408839371278020509846),(1792,127006747828393),(1793,9408668236691874791584),(1794,6494042131851214160008),(1795,1148548761964372143),(1796,418881500093194260),(1797,810726557068197904),(1798,1139538264241963181),(1799,4612109407376003186714),(1800,9298172442926566744188),(1801,10847144917140509089798),(1803,6641507992001781465140),(1804,6789194545579406163977),(1805,1139534413132275874),(1806,1013430876330582176),(1807,1842045369547112454),(1808,1842018981268070406),(1809,572024230469156911),(1810,8892344075504718569632),(1811,1315084628981489668),(1812,75264155684703894810968198),(1813,616548545912024531218308251700),(1814,1139538264241578153),(1815,8892375605650314879142),(1816,9150598490336890331256),(1817,1117016417612955768),(1818,1085491220020060320),(1819,8892393607403165581487),(1820,9150337241971252297848),(1821,1139543212043870372),(1822,4685932413567103205380),(1823,4169459615997977010213),(1824,463924093772226582),(1825,616564265785070718620582330505),(1826,56630687997974),(1827,572024227046481959),(1828,18777455063624665444250617059949461508),(1829,508966138500735024),(1830,140204511453359),(1831,76171182117836391183908996),(1832,954875284410409125),(1833,1148557008704356559),(1834,9408956494009484279928),(1835,1008928926910283980),(1836,1044951674400448681),(1837,626473528865958842726360621218),(1838,9335065932723052249140),(1839,9335178504570318110880),(1840,1476558855),(1841,574473998380395573308752715798),(1842,631424986754742959875395158166),(1843,4685981958661636546582),(1844,2535563671855448907461402672087084),(1845,4649056922774018555943),(1846,130857387475113),(1847,8892344074404938490016),(1848,12684271669),(1849,17114603739),(1850,1148554259522584696),(1851,1085495067505197229),(1852,38085775481295445602770983),(1853,1044936280432255139),(1854,103366441558049),(1855,2150190453584585906418744278794244),(1856,9335169517714511872120),(1857,114905944997956),(1858,139099563647088),(1859,76472675513805022139007136),(1860,57181114777617),(1861,76775977105068577468563553),(1862,131956831232041),(1863,1013413282600812706),(1864,1139548159442853941),(1865,1148557009979424930),(1866,140204712779966),(1867,846773498512949408),(1868,47834460495913),(1869,17114833121),(1870,76473782444563980657000500),(1871,46732801286166),(1872,9408979020804318355618),(1873,1139543209023971490),(1874,1148557009375518934),(1875,136352261046392),(1876,8560329705973257265287),(1877,9334908281994935025824),(1878,139101040255138),(1879,1139543209493799074),(1880,9372026945722454581353),(1881,1148557008704086178),(1882,631419546256495266526410383522),(1883,1139543211641258146),(1884,2751627281),(1885,262469584900317699310612717591),(1886,1315097823993462788),(1887,626470506366942365417469247650),(1888,5704589334),(1889,9150620954450769625110),(1890,999903581216817175),(1891,8892407130847169839230),(1892,136349106503689),(1893,810742502202318983),(1894,9335183018066892357672),(1895,9408979020254427988142),(1896,76473265998784158118543528),(1897,21103644531929747772438322035992707078),(1898,626467785914823264191076696196),(1899,626467785914823264191076696199),(1900,508967237542346793),(1901,270245118056177705),(1902,4169459613796068098093),(1903,76473450461724046513316002),(1904,238718270792957957),(1905,8302034753246746378385),(1906,1080956277666685031),(1907,8855446054064213532768),(1908,116562259910788),(1909,9335065932723455041668),(1910,1035926878462746676),(1911,139103456428220),(1912,8855473082259047522356),(1913,1080962874736451636),(1914,29139474219027),(1915,9335047913926496157736),(1916,121503618965536),(1917,9334863202562649808948),(1918,1148557008704340130),(1919,76472675513805021669228689),(1920,136349106503713),(1921,1139534415078588589),(1922,810740295393345556),(1923,8191286718314249896081),(1924,8301967182756507205777),(1925,9335065932723455115348),(1926,1139534964834541732),(1927,1008894833659813908),(1928,9335169515514951745656),(1929,6509895702),(1930,16711999657),(1931,1044962121438535813),(1932,1819512527668027438),(1933,32989308690452),(1934,1044962115666583639),(1935,8080484637438855118900),(1936,9408979015306290307234),(1937,9187519003928417697844),(1938,6510272553),(1939,51682885386247),(1940,76473265998787459337846952),(1941,8523413690482456838310),(1942,97926828689896449576599556),(1943,544997684701659216),(1944,119861063303365),(1945,468418346275315733),(1946,1747442840008957956),(1947,468418896635412488),(1948,51683154124822),(1949,1139537711398051893),(1950,69825095983126),(1951,21103786620222155856239404744622260228),(1952,1139531116745236676),(1953,140204712779938),(1954,631416522428763731119313567766),(1955,5838905376),(1956,6510272565),(1957,122609909424262),(1958,262469584900317699310612717600),(1959,628950011488500571691467317289),(1960,1148557009375174818),(1961,1126024166355148978),(1962,1126017018657079459),(1963,2039977),(1964,140204713058466),(1965,66498779337643690845945988),(1966,76473302838228012712444084),(1967,9335137989767804338345),(1968,9335174030110903410785),(1969,9408965510005369086171),(1970,9335061429123894853728),(1971,76473450430192251649204320),(1972,139100369002659),(1973,2068969202770926079232633208881156),(1974,9335137992516583104624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596744,get4 s2596744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b46dfc2c717d1 0x26427b7c4bf1c2b 0x3dc63d187bb0306 0x3dbc3a9877f1dfa) (w 0x26427b7c4bf10ea 0x3dd60c18f738682 0x29643d482090eb1 0x19943428881058e)) (q (w 0x204c3e38791097e 0x18f41fe47598ee2 0x1a0417082df0c76 0xadc79885c517a6) (w 0x381a15bc4bf0eb2 0x2d408b47598bee 0x23405ac137026a 0x29640a484f510d6))) (q (q (w 0x1dc41be82e105b2 0x1dc41558e8e9c0f 0x26427bbcbd30b8e 0x289e2218183144e) (w 0x1a1431e8c2b15f1 0xd442b54c2b897e 0x202a0c9c5f50326 0x3841bd8193144e)) (q (w 0x78c7bb8c2b01c6 0x1a1477785c70cce 0x1e443b88e0717a6 0x3aec0854351897e) (w 0x29643d78209019e 0x1f4c40f82c705be 0x39f40864a278efa 0x1ebc0798d370556)))) (q (q (q (w 0x289e3cb806f144e 0x20e43d187bb1e89 0x3cc5f487531dfa 0x3bf23d9c8750f66) (w 0x13a43d98ca11eaa 0x21d416385c51eba 0x12fc3318c1d10da 0x5bc31f82888f67)) (q (w 0x30ae16f82a31102 0xb1c52c8be90ea5 0x12fc43688750eb2 0x274c1728dfc9c0f) (w 0x3926fec0f31ace 0x18ec5fb4e7d815a 0x214452988890806 0x302a201c58f0b72))) (q (q (w 0x26c3984bf78c7a 0x3d162c78c929d77 0x7de23784bf03ed 0x29763328a5d1e81) (w 0x2f4c342853717ed 0x85c6054537897e 0x85e25f8f311eba 0x14de23785371925)) (q (w 0x3a343c885710f15 0xfb427a852a97ef 0x394e2798e529817 0x248607989211bf9) (w 0x22426fec24714b1 0xb9465a48918e9e 0x3dde10a888e9e83 0x9a2d3c6030b4d))))) (q (q (q (q (w 0x144a7bcc1d10492 0x3df61ee8f7b8956 0x1e5a7bfc085004d 0xd0474148919122) (w 0xc9c798856d1ab6 0x32641fe8ed10f16 0x18f433282e105be 0x16e442888890c76)) (q (w 0x224426c8c7b0e9e 0x3d246fb87ae9123 0x37dc13885a69bef 0x103c1738ed28b4f) (w 0x2bec60a825f1556 0x195c34b8889058e 0x37de2d384d910a2 0xc9c31387bb1d05))) (q (q (w 0x32643a983fd16b6 0x22242dc82df05c2 0x2144333863d0c76 0x195c34985cf1bee) (w 0x37de2d384d910a2 0x80604e8201004d 0x169c26c8c7b1bed 0xb8416f89c09bef)) (q (w 0x16e442888890c76 0x125426c88a69d07 0x169c6fb856d1d06 0xd044ae45a79122) (w 0x19245e688209123 0x30d22d3c5a70f12 0x9a179c2f30bee 0xf543988a71010e)))) (q (q (q (w 0x143c286813b0282 0xb8452c82f31352 0x110c3a78ef705b2 0x1a82179c4c3092a) (w 0xb8452c88390bee 0x208623a843a8bef 0x9d40638e3f1a21 0x97c4a787c10b9e)) (q (w 0x16ac46284d10d42 0x1e2c77282f310be 0xb7c61c8eb30efe 0x1e043a787910f2e) (w 0x3d243d442f3858e 0x3d324aec5a705be 0x8025e6ca590412 0x3cc2264c35828a))) (q (q (w 0x3d3c3d74d11881a 0x173c48e4df785be 0x44271fc57d0c1a 0x1ae453b8079039a) (w 0x1a9400186b30d6e 0x2aac06c80c702c2 0xf8412f894f04ea 0x29c461a400387d2)) (q (w 0x38fc284800280f3 0x134402784d3058e 0x217c2d582df1df6 0xbcc4ae88c51bee) (w 0x2f7400141118b4e 0x143c2698513058e 0x1d4c2fb8de08007 0x143c268800305be)))))) (q (q (q (q (q (w 0xb6404280788007 0xc3be8aad0e96 0x130c28983d507d2 0x257408884950976) (w 0xe09f85a705e6 0x30e44368e951ded 0x2a5a03cc74f0f2e 0x1254287811189a2)) (q (w 0x4fc00186630d0a 0x29045d2874a839b 0x51477f42f3904e 0x16ac2e3886b05e6) (w 0x3ac477c877d0d12 0x28d203cc079104e 0x4fc03c42f387c6 0xe2d38003039a))) (q (q (w 0x2f3203cc8c70f21 0x30541638afb0ee2 0x73626c88c509b2 0x13640e688c50f51) (w 0xc09f82df00f2 0x18bc41740798b4e 0x2fc42541cd93c6 0x1254342863d1042)) (q (w 0x136432484430a1e 0x184a001c0790006 0x2b0203cc3e90472 0x4fc00145f78462) (w 0x1ade5af87528007 0x2c9a35ccab110bd 0x236c3328bc70326 0x14cc3a7868515ee)))) (q (q (q (w 0xc2d387d49043 0x16ac2cb8ed08fab 0x20be32485491496 0x66e45e819b148d) (w 0x25c3fc85d1105e 0x1f5417082df0f42 0x169c77387ff058e 0x1aca417c0030f12)) (q (w 0x68406380d9030a 0xdc454281611b8a 0x292c67d8611071a 0x1fe42e8819b0ba2) (w 0x20bc7b283ad012e 0x1ee433882df0f42 0x1ffc77387890ff6 0x1f5416385a70006))) (q (q (w 0x5144dd810c818f 0x35143fc40d98276 0xc3c48271012e 0x64c52587f88337) (w 0x38c46d8d150e56 0x171c2e2866501c2 0x1a147778af70b56 0x346a0c9c7630d12)) (q (w 0x2fc626482f8ba2 0x11424aec28f118f 0x14cc0798c531a66 0x14e412e895c9377) (w 0x26ec3488383053a 0x1fe42d5860f0b9e 0x1cf24aec0f3105e 0x78c034830f048a))))) (q (q (q (q (w 0x57c0b981a710d6 0x1a0c31f86671712 0x20bc3fc853312ba 0x64c3b180f301b2) (w 0x2e2434441938f42 0xa742e3817304ba 0x14cc18782e510d6 0x3cc41787f901b2)) (q (w 0x1e840c982310ec6 0x1ffc77387890336 0xc3ea80c70b4e 0x31e1f08f7a8007) (w 0x207a06cc06314f1 0x20c7bc419395f6 0x1a4c10c85de8337 0x1f5628380028b4f))) (q (q (w 0x15142a385330b2d 0x69c19385ab02be 0x8e40368a3f0c26 0x257635286e480db) (w 0x260a4ddc62f13c5 0x48c4a7498382f6 0x126c53b4a35824e 0x1db251fc5110a1e)) (q (w 0x3b1c31440f581ea 0x166c2ce8d3c8edb 0xd8c00f83309483 0x18ec2b54a4786d2) (w 0x2a161a0892094f3 0x2a5e288835f08a1 0x2a5a397c72f0f49 0x1aac54bcf7d1a5a)))) (q (q (q (w 0x1cbc57dc01b0182 0x42408680bf007e 0x3d2409f80f3009e 0x10345da472f8faa) (w 0x114422685111a0e 0x207c57d47d58326 0xfc00d87d509b2 0x13c0798109021a)) (q (w 0x154a397c13f0e5e 0x247a3eac633088a 0x152c2284afb819e 0x15ec413454b98a6) (w 0x44192853e974b 0xf1400a8f310016 0x320c3118a8108a6 0x2042229c5b904aa))) (q (q (w 0x38d47984a818aea 0x2f4c170814907fa 0x1a0431e86650c76 0xb7c00184bf0b72) (w 0x2ed600185b917a6 0x7320fdc1fb07f9 0x16ac79743fd89a2 0x14a429783d51e52)) (q (w 0x17442688cd50292 0xd044908797039a 0x165c5de878b0f22 0xc25f8649176a) (w 0x19241a882b6979b 0xdc470f8dcc856f 0x15642cf852f030a 0xc9c1c483b919aa))))))) (q (q (q (q (q (q (w 0xd044488cb31292 0xadc2e88cfb1842 0x2ef43248f6f144e 0xd460678c4c830b) (w 0x2ed42cb81850f46 0x6165e680030c92 0x13440a482e50269 0x17440e6808b0d2a)) (q (w 0x1e5c5938bc711b6 0x87a045c4bf0e9e 0x4ec2a18157050a 0x3bbc4488b09064e) (w 0x45c04580bf05be 0x17142e382b701c2 0x21d4324859715ee 0x2f4c33286670cae))) (q (q (w 0x61425f888105be 0x22e5da8bbd0006 0x22c3c588c715ed 0x61400184bf05be) (w 0x6160a385288117 0x1d4a15bc7bb1241 0xb3c4a74a279ed2 0x1cbc3fd868b019e)) (q (w 0x1a3c6e94bb59a6e 0x2a4c5214bcd99fe 0x30560f38a4a9527 0x3db255acab50f8d) (w 0x381c3d94c358c06 0x274c14c85588f67 0x320c6138f669a7b 0x309e2c885b904aa)))) (q (q (q (w 0x21fc2a78445192d 0x2ed440285d11a7a 0x34dc12f829f030e 0x309c3ff872f01e6) (w 0x5ec70c4bb58e5e 0x2fc1a0899119ae 0xb7c15188851852 0x2ed43d0816f18ca)) (q (w 0x2ed62ba872f0ec6 0x218c743813b1e8d 0x34dc49082e50efa 0x309e5da84bf04be) (w 0x30a6422869113a5 0x309c1a080f31a6e 0x30ac3d74c278682 0x2ed461a84bf0f66))) (q (q (w 0x359a3d9c08b184e 0xd04613c0f31852 0x30d465087b31853 0xd9a3d9c08b176a) (w 0x1c0c354832b00ca 0x16741dd84e319b6 0x13c4e98451081a 0xd0407987c10d5a)) (q (w 0x66457d47c19966 0x1fe425f8c2b0f46 0x22e045872f0f66 0x15ac1e883cd0269) (w 0xa7408b817b05ca 0x190c1358269053e 0x262c35847b384ba 0x25c045498b9552))))) (q (q (q (q (w 0x22c1a38096976b 0xe001872f0ec6 0x2ed425f82df15ed 0x3134410472f8006) (w 0xb7c34485c50b8e 0x2ed425f872f017e 0x1512045c08b0006 0x702397c177066e)) (q (w 0x30ac5da48218446 0xe00184bf0116 0x2902045c6af0db1 0x1832520c81307c6) (w 0x543854af787c6 0x117a5dac0110016 0x333a64bc41308d2 0x42a667c59f0b3a))) (q (q (w 0x179c52d4d4581d2 0x296e2c285628bcf 0x10e26e9c35708cd 0x16746184df79e62) (w 0x23042134c318b3e 0x381e06986aa9183 0x1492501c17d1405 0x16d270cc4eb096e)) (q (w 0x15c0ca4e1f8722 0x2d6a71fc5650ac6 0x29945048a5105ae 0x3a1e196842894cb) (w 0xffa50bc225142d 0x19941bb837d10a2 0x12e429381470a46 0x3b1e33286849d63)))) (q (q (q (w 0xda2768c4b910a5 0x253a769c10d16ce 0x3b9e3428ee5858e 0x12e4332879f019e) (w 0x12e43248cbc9ddf 0x22040a48eef0006 0x1e72777c4b90cca 0x1e7406788811dce)) (q (w 0x199477784691102 0x32f2773ceb10972 0x5743234cbd828e 0xb843444eef82b6) (w 0x1e7a794c5c11df7 0x1ce27a6c79d1b16 0x362c3874f4f80d6 0x3c3af8f658006))) (q (q (w 0x3b9a7b3c0130012 0x3446684ee789d6 0x35ac0728a549edb 0x1d6c7b7c41308d2) (w 0x1a227bcc0130ebe 0x43a7bdc5c5060e 0x168c34a4f819e9e 0x3e161e486269f07)) (q (w 0x25d27c3c5c51661 0x1d6a7c4c13b0296 0x3e363af8f8b9b16 0x3e3e5988d8b18b1) (w 0x3e4622f86410ad5 0x3e4e1e0801106ad 0x211a7cac4f10a4d 0xc7c6794f978592)))))) (q (q (q (q (q (w 0x31640088015070a 0x31127ccc3f51a06 0x139c7584c4589da 0x3e6e09f8f7c9d63) (w 0x1a627cec2d5157d 0x158a7cfc4db0bae 0x4227d0c5f1069a 0x26427d1c10d0036)) (q (w 0x29ba1a4c1890692 0x11ec4d94fa589de 0x3ea60a5809e9f4f 0x30f252dc53314b5) (w 0x96a61ec66705b2 0x34fa7d5c1d503b6 0x10e27d6cdaf00ae 0x3ec67988faf897a))) (q (q (w 0x396a76dc2d11db5 0x28dc4c74e5b8b16 0x2da42264fb382ee 0x34d4368847d0df2) (w 0x278c57e85d70432 0x16bc32c8a071066 0x2b14223829c88fb 0x31fc37c86d504ca)) (q (w 0x324437b86f51c46 0x196423e84df08f6 0x234a23ec5af0726 0x10ac213803b003e) (w 0x117a01dc109021e 0xc8c22f4b698c8a 0xf9c0364fb58642 0x1b5c38c85b680db)))) (q (q (q (w 0x3ee626c81cc9f6f 0x34d27ddc5850a85 0x18327dec65d0cb6 0x29fc2284fbf9b02) (w 0xf9c39e4a7f93a6 0x362c00187d89f83 0x5640ae85669f87 0x13fc27c8de09f8b)) (q (w 0x1e7c0018f4c9f8f 0x3f2e55c870c9f93 0x3e364f289d91f19 0x1ca273dc2551cf5) (w 0x5642b54fcd8ba2 0x3a2c4f44fcf82ba 0x2f02745c1d902b2 0x104c7774fd18b72))) (q (q (w 0x56400781fe9fa7 0x45c09a41ff82ba 0xe2e1c7838a9fab 0x13827e9c6631fa5) (w 0x19a47aa487390e6 0x5740ab85409eab 0x3f6614c88449faf 0xe127edc6571ddd)) (q (w 0x16e42a24fdd8832 0x165c7efc15d02ae 0x331a7f0c15d11ce 0x3f8e09b83cb07a2) (w 0x3f960c483450ab1 0x32c7f3c40b084d 0x3fae26885a49fd3 0x325a7f6c5930e9d))))) (q (q (q (q (w 0x17ac6e94fef86ae 0x374e34f86a10c7a 0x109a7f8c3c106ad 0xb7c35b4ff392ca) (w 0x28047f64ff58ea6 0x55c4de4fed8ada 0x15042e689bd82ba 0x424534810e9fef)) (q (w 0xd347ee8b7494d3 0x1d9c3938b758ad6 0x23443be85d109b2 0x3c00480130b9e) (w 0x3f76268815d02b2 0x3c004801316e9 0x1c325bac15d02b2 0x2ac42a24ff99eea))) (q (q (w 0x27a42ae89869ff7 0x3a2e0ac800f1d16 0x5740ab81d31fed 0x3d9474587749fef) (w 0x110c00780090026 0xcec46685449d17 0x8ea7fec5c5119b 0x3d5c3a7408b8116)) (q (w 0x150c48b83389fff 0x55c004856d137a 0x16b44d9500182ba 0x2a7c801c76b0eae) (w 0x104c77786571252 0x3c00980090e4e 0x3cc47fd50058ef2 0x5740ab83ad0776)))) (q (q (q (w 0x2a2c685829c9ff7 0xdac032805f0206 0x16bc55f8545064e 0xac428986790b56) (w 0x5740ab90050932 0x195c345876b0eae 0x104c77786691ff6 0x3c00980090e4e)) (q (w 0x1de43018ff70ada 0x2fb2685c3e31252 0x83c30650058932 0x342c80290030c26) (w 0x1de449483e31ff6 0x1a2c3018ff70ada 0x1c9c2098eef0cd2 0x342e00780130012))) (q (q (w 0x3fee22f855b1239 0x400e209800f08d6 0x214802cf310a89 0x4dc33a80170b56) (w 0x4c09d850b0286 0x5740ab800f0012 0x241c425500789a2 0x195c33490070a26)) (q (w 0x16ac80249079dde 0x1d9c802c60d0be2 0x10543518a430b9e 0x3cc483863d080a) (w 0x3c009847501fa 0xf8c283815d02ae 0x180c7fb856d09a2 0x192449482f50886)))))))) (q (q (q (q (q (q (q (w 0x3d52483c7791a16 0x40127aac37d06ee 0x40160ae81570b9e 0x16142c98ff90e51) (w 0x4c68589070eea 0x180c7fb800f0012 0x3bbc1be866e920f 0x27de20981df13ee)) (q (w 0xb9c1748d351e5d 0x17444fb87cd14be 0x3c00480130e52 0x342e3be87790eae) (w 0x17fc2e688cd0ad5 0x3bbc337837d06ee 0x136c39384131a16 0x241c3be84d509b2))) (q (q (w 0x74c3018ff70ada 0x55c00780090026 0x77c0ec815d02b2 0x233649484d107c6) (w 0x161c074813f1f95 0x2dd41608fc508ce 0x3c3426881d90c06 0x104c466815d02ae)) (q (w 0x24a43be84d90e4e 0x241e00780130012 0x33fc36d82ad0d99 0x40c11d8a27129e) (w 0xdac6c38597020a 0xe4448688eb1fae 0x334c1c985b10b56 0x192443d8cf51e5e)))) (q (q (q (w 0xf8c3b587570c06 0x136c26a88cd0ce2 0x1ca42e885711252 0x3c0048013120e) (w 0xcec7f645b18efa 0x1dd4235891708be 0x241c39485d10b62 0x1df426c87270826)) (q (w 0x134400780090026 0xbd476745b19252 0x7647e9875f1d16 0x16c630188cd0b62) (w 0x2dd2466c06f1ffd 0x1d6a483c56b1ffa 0x241a685c5b1094e 0x241e0ae815902ae))) (q (q (w 0x241c39485d109c9 0x33d436985cf0e06 0x24a41f1876b0eae 0x3c00980090e4e) (w 0x41421544e58ef2 0x144c6c584e50652 0x1d6c2bd83e31a16 0x4443be44e58b62)) (q (w 0x2a643be411189b6 0x444272490789aa 0x362c3938779120e 0x4c00485b10eb6) (w 0xd8a088c929001e 0xcec2058061062e 0x161c2b58ac50e1a 0x1be42e78d350aca))))) (q (q (q (q (w 0x31fc34a8e230ece 0x16bc2d686f71922 0x2400988f70cb2 0x1d5c0ae8159001e) (w 0x20da030c57b0ed6 0x26ca272c3290b5a 0x362c3b5875700c2 0x2ea4306406189ca)) (q (w 0x5740ab83bb0dc6 0x1f342bd892907c6 0x20de00780130012 0x20dc030810517ad) (w 0x4c3e685130222 0x24a41f1800f0012 0x233468585b10eb6 0x4462d88f8a80c3))) (q (q (w 0x1d5c47b82b11365 0x55c2528a230ed6 0xca4193811102ba 0x1d6c1b483b506d6) (w 0x1f342bd80610b62 0xf8c00780130012 0x3af451348379252 0x173c7e785970332)) (q (w 0x150c37b8cf50d7a 0xed441b8779120e 0xc9c194832d0676 0x1f342bd836b06d2) (w 0x1d5c0ae81570c06 0x1d6c49483e30ed6 0x44439380610b62 0x16c600780130012)))) (q (q (q (w 0x16c4800806105e5 0x4c00481110e4e 0x400457b4837801e 0x3f742d581110e4e) (w 0x20dc49485450b8a 0x4c2d8815d02ae 0x247241bc00f0012 0x2aec1b9877d0bfa)) (q (w 0x74c30185ab0b9a 0x24009872903b2 0xbcc2a248cd801e 0x20dc7fb8585119a) (w 0x44439385b12002 0x180c49484d100c2 0x55c00780090026 0x3fd2030c3e302ba))) (q (q (w 0x2882088c271054a 0x139c33742f389de 0x104c77781df13ee 0x245c27790028b63) (w 0x20dc7bc85b0906f 0x3dd43938a6d054a 0x31843948c490e1a 0x1843b1841f08de)) (q (w 0x16c6009800f0012 0x282a41bcc030a4d 0x117c7f888cd8292 0x10145578836920f) (w 0x192c27889070c7a 0x34415488e70e4e 0x5747c681111b16 0x3c00480610ec6)))))) (q (q (q (q (q (w 0x4462d8875b0026 0x1de4483840513bd 0x1cdc06b846d0222 0x1843b189d9054a) (w 0x2400985b10eb6 0x1843b184f1001e 0x16c47ba875e8b63 0x4447fb85930e1a)) (q (w 0x3c00486030e52 0xd346b441118026 0x16144f48c6103fe 0x1d8c0ac800f0222) (w 0xe64293411180c2 0x1d7409d8b0883ff 0x12fc6798eb11e62 0xa3c05f80e708d2))) (q (q (w 0x56c7b489f10e1a 0x1843b181d902ae 0x1f347b287270ce2 0x3c00980090222) (w 0x20de0688ff28b63 0x1d6c473c4b3058e 0x3fda4fbc5b10ef2 0xf545144a278ada)) (q (w 0x1c345848d870276 0x2fc1938ff70b0e 0x19e424a843b0872 0x1d8c23482c70ef2) (w 0x242d88a2700c2 0x195c301800f0026 0x2abe4fb84131dde 0x3fba57bc4b70a4d)))) (q (q (q (w 0x241a601c37d09ce 0x300c337890789de 0x1843b1846903be 0x2abc777800f0826) (w 0x77e2d889f70826 0xa7c1da817d1f79 0x2594318844d0d5a 0x3cc3ab86790cf6)) (q (w 0x1df42688a6293ef 0x2abe3178659089a 0x1bc62681230219 0xa8c38680f313ee) (w 0x1de40ef875f058e 0x3c00980090b62 0x21dc23e877c93ef 0x19e424a876b0eae))) (q (q (w 0xa3421a80610ec6 0x55c2a2815b13ee 0xb1c33b85ab02ba 0x16c43bc81df0ebe) (w 0x27dc0798aae93ef 0x77c3af85b10ef2 0xa8c626870c93ef 0xa3c05f82710d6e)) (q (w 0x4c004815702b6 0x362c38789f7001e 0x1ade00780130012 0x11a4278800f1ff5) (w 0xf546c349f78826 0x15142928aaf864e 0x1df447b85ab1712 0x39c2348ff713ee))))) (q (q (q (q (w 0x5740ab815b051e 0x13c409d8a270ef2 0x1843b180090026 0x16c435b872703be) (w 0x24009800f0c06 0x28a4557843893ef 0x12cc38784690826 0x1d8c09d89f7092a)) (q (w 0x1de435b872700c2 0x2430185b1144e 0xa3a2d8c00f0026 0x27de0ab815b017e) (w 0xa8c38685b11611 0x1c9c0ef89f716be 0x3c00980090d6e 0x4442bd87cc83bf))) (q (q (w 0x16c600780130012 0x1d5c33c847d0ced 0x1de43be86590ed6 0x2408887cd1eca) (w 0x1cdc169800f0026 0x1f347b2877903be 0x3c00980090222 0x27de2b78a848d6f)) (q (w 0x4c00781110f9a 0x261a557c6b70012 0x3d548024b5f9c3a 0x12f425b83849807) (w 0x38760a48c009a17 0x14ac33c842d1fb5 0x387424a8d0b09e6 0x5247b2877905a6)))) (q (q (q (w 0x10b6009800f0012 0x5740ac83c11e55 0x261c601856a9d17 0x1d9c21683d51d16) (w 0x5643018a27155e 0x1cdc030876302ba 0x1f347b2844303be 0x3c00980090222)) (q (w 0x1de2088cf8b0d6e 0x4443938a991546 0x2400781df0e6e 0x21da216c75b0026) (w 0x11a4483834d1a16 0x10b42778c970826 0x4c00481110e4e 0x10b60308763001e))) (q (q (w 0x240ef89a30e6d 0x151235bc00f0026 0x21723b3c6891dd6 0x211c6488a2781de) (w 0xca401283ad0592 0x10ac1c284090816 0x1d5c24a84b9084e 0x7b406b825f0ed6)) (q (w 0x1d5e3be883f128a 0x2e2c3068b751f99 0x17143ab852907aa 0x20fc16387670b56) (w 0x7640ae81570eb6 0x16c4216877d09e2 0x2439b81110e4e 0x1d8c0ef800f0026))))))) (q (q (q (q (q (q (w 0x1de47b7860300c2 0x1843b181490d6e 0x24088872703be 0x117a030c00f0026) (w 0x15ac394411188da 0xa842e785d102f6 0xc9423380e919fe 0x57603083230642)) (q (w 0x77e19183211539 0x8ea216c4af09c9 0x25241b485b180d6 0x379436683b50db6) (w 0x183443d839303d6 0x15bc2e882e905ce 0xf6443946b788f6 0x11ec35b875787be))) (q (q (w 0x31406a86b08d6f 0x42c1ae85528ecf 0x1dae068842b19b2 0x35c41f81270211) (w 0x37b438787370ed6 0xe0468a814919e6 0x1c441ba837b063e 0x23ac26d8a38953b)) (q (w 0x237c5394a39899e 0x20bc0c1806f1b0e 0x1b5c36d8a390476 0x18340f586d10d9a) (w 0x237e2e883e31a26 0x1dac35b8a2d1539 0x1c3c074882f0e1a 0x34542788c9708ce)))) (q (q (q (w 0xc5438585d111be 0xdec22183230642 0xb9c03083750702 0x4fc08646b785d2) (w 0x8dc01288468ed7 0x3bc075891b0346 0xb9c3b582950532 0x1bc53583150e16)) (q (w 0x28e6234843c908f 0x28e454ec0d10e1d 0x13c42334aaf817e 0x3454557810b01d2) (w 0x161c386806f108e 0xc8c190831f0ada 0x1841ba838106f6 0x158c11485fe908f))) (q (q (w 0x11ac21e4aaf8ace 0x180c4238aae96eb 0x1841bd8321064a 0xa944ec48478d16) (w 0x211c30185971717 0x1c342b986b69807 0x1e0a685c8470e52 0xdec6018d0b1326)) (q (w 0x300e03083750702 0x1f3435bc56f0d6d 0x1ca460182a313b2 0x7ac6484c03908e) (w 0x21ec23d839309b6 0x15bc47589370c1a 0xfa61f481430ba2 0x5c1f48cb90f05))))) (q (q (q (q (w 0xc5438582a31432 0x300c68a88470e52 0x1841c0837506f6 0x3a47f5846687d3) (w 0x1841918321105e 0x1ca41f4870d0ae6 0x1adc39443e9908e 0x15cc2d246b7908e)) (q (w 0x13447ab870d0b4b 0x1adc3c188470e52 0x1841ba838106f6 0x60c7ab870c926f) (w 0x24dc23380e9053e 0x211c39483230642 0xe041bd86b70f06 0x1cdc12f806106ea))) (q (q (w 0x180c46c43e987d2 0x10e235bc31f064a 0x13440ae484788d2 0x5ec6b1415d87d2) (w 0x1a6439485cf0ad6 0xc84192815d1762 0x216a0aec06107d2 0xdec30189f30a06)) (q (w 0xfa6030815d0e3e 0xa9413782ef15d1 0xc8c192864707d2 0xbbe0ae871f00c2) (w 0x23621f4c46b03bd 0x180c281845f0c96 0xc8c190831f064a 0xbbc331806106ea)))) (q (q (q (w 0x243234cc15d0e3e 0x1c7c03087d10276 0x1c4434c84a502ba 0xfa438782ef0cc6) (w 0xbbe030815d0e3e 0x4421f4c50310f9 0xbbc68a469989de 0xdec19183210d32)) (q (w 0x1c7c03083750702 0x140c38f42ef82ba 0x3be421f493782ba 0x2a740308323063e) (w 0x119c0748109017e 0x1841918321126e 0x39c439b4ae9827e 0x6e60dc8deb061e))) (q (q (w 0x17cc00b89631b2d 0x1c34155859700da 0x11a438786030372 0xbd435089f50cd6) (w 0x34542bd81490fa2 0xbbc3e6845f15d2 0x24dc1c0837b06ea 0x1c7c03083230642)) (q (w 0x2a6446c41b982ba 0xc7c19286030372 0x57438f806106ea 0x6e62c28b7682bb) (w 0x1ada177c2a70b19 0x1ade2c9806106ea 0x211433184d110b5 0x279468a8fb90e3e)))))) (q (q (q (q (q (w 0xa9c30180f30d6e 0x362c38782ef0e52 0xdd41bd815d1662 0x6e2177c0610702) (w 0x1841778321064a 0x6e47ba87288373 0x57459882ef0e1a 0x1841c0837506f6)) (q (w 0x5746c58b308373 0x1841c0837506f6 0x6e4072843c85df 0xc8c177870f08de) (w 0x1ca2177c061063e 0x23640a9c58502a6 0xc7c19286030ce2 0x57459882ef1a2a))) (q (q (w 0xdec1ba8f570e1a 0x373235bc0610702 0x345435b871102a6 0x6e47ab870d05de) (w 0x574598831f064a 0x1841c0837506f6 0xc7c23a8d8e82a7 0x3d946c5870f0646)) (q (w 0xdd41bd815d1662 0x54c3e680610702 0xb4c067899a8373 0x9c47ad849505df) (w 0x362c3878323063e 0x5745988f650e22 0x1841c0837506f6 0x30a235bc1530f9a)))) (q (q (q (w 0x2cc40a987cd0af6 0xe041ba837b02ba 0x3804394493780c2 0x18418f893715d3) (w 0x18418f8ae8926f 0x141c3e04ae98e1a 0x1adc39b893715d2 0x574598857b0e1a)) (q (w 0x1841c0837506f6 0x1ade0dc81530f9a 0x298c49bc1210cf1 0x10f421f84950a2a) (w 0x3cc626810d017e 0x362c3878f650e22 0x2cc4191831f00de 0xe041ba837b02ba))) (q (q (w 0x6e40a987cd00c2 0x367c08641b98d6e 0x6e438f80f3189a 0xc8c18f86b700de) (w 0x3d943888d8b0e1e 0xdd41bd815d1662 0x54c3e680610702 0x5762768c6682a7)) (q (w 0x158a0dcc4e718cd 0x18ec334866b121e 0x1ade60985e50b16 0x3d4a487c62f089d) (w 0x15fc4114ae98cd2 0x24cc2eb8a069807 0x34d416a86769853 0xfe443846d78dae))))) (q (q (q (q (w 0x342e06186a890e3 0x2ab26b1ca0f0521 0x194a6c7c3ef07ea 0x1eba329c6451ac6) (w 0x1bc63b4d9782de 0x20ac14089f29b3f 0x1fdc7ba88109b9b 0x20ac1408dcd14da)) (q (w 0x31dc3fb42818f2e 0x37363cb806f08d6 0xf74700c4a90a25 0x201409f8dcc9d17) (w 0xd342f34dcd88de 0x10f429d864c8bcf 0x1e5a767c7f70826 0xa1476780f31572))) (q (q (w 0x3b3e3f387af1b9a 0x3cc4be86530515 0x194e3f3882b0f5e 0x358c4bec0bf1611) (w 0x194c3fb89cf0826 0xa047678dcd0f2e 0x1f9c41587af1b2e 0xa944f24281827e)) (q (w 0x20ac3d78281100a 0xb4c13d42818fce 0x33c6c44653819e 0x16ec29f49cf80de) (w 0x57c4434d638b1e 0x104c5ba4d89819e 0x3e407d871e96eb 0xa066c482809b2f)))) (q (q (q (w 0x1e5a6e6c1710e3d 0x2a042c085331a56 0x3ebc5564ecf8ada 0x104c27684e71e62) (w 0x3b3c6e687969dd7 0x21ac6ef4dcd8b02 0x1df4584813b034e 0x1e5c6e6806f02be)) (q (w 0x5cc0708285050e 0xa0405f87e702de 0xa1444387ae850b 0x3e4a142c0bf02be) (w 0x149c29584b7097a 0x120c1e38f30850f 0xf1e2098b8108c6 0x191c24385e71e61))) (q (q (w 0x2e946e683c7016e 0xdc209877d1502 0x23144134a818a6a 0x5bc03787969b9b) (w 0x10f401b8d969bbf 0x3b3e3f382850826 0x3bbe3018b230c49 0x3be61e483cd08c9)) (q (w 0xfc63a583f11ddd 0x2c7e1b18b1f0a19 0x348c03f8cf70135 0x120c0e88249045a) (w 0x3bbc77c8b490c02 0x2c7c1ea83e3104e 0xc9c62b8b0b0e96 0x283c54084950a7a))))))))) (q (q (q (q (q (q (q (q (w 0xdc76783c70502 0xa14209843d0876 0x1eba04dc77d0fce 0xcec4d183671bbe) (w 0x3bac52a8465105a 0x2a04767809b100a 0x10f421d8a0f064e 0xa0414287e70826)) (q (w 0x9266d287968137 0x104c1938b6506cd 0x33c443477d8fce 0x1e5c0b787af1503) (w 0x57c3be806f163f 0xfc61e683f08efb 0xfc61f884fb1691 0x14f41f8813f1b99))) (q (q (w 0x201426883271616 0x1f9c19984690efa 0x18fc05e43f18136 0x1df62c08b1e817b) (w 0xfc6140815f07e2 0x2bba3bec15f0ef9 0x5bc447879702fa 0x143c28987af0762)) (q (w 0x4fc1698f7d05aa 0x19740af87d3103e 0x20b433a867b0cb6 0x1df424a85ab0b72) (w 0x20141f882851602 0x1f9c140809b08d2 0x17c020810c95df 0x221c0618e06963f)))) (q (q (q (w 0x8542f0871d163e 0x119c19d85570aa6 0x4fc28784d115ce 0x57c3e9816f0f5e) (w 0x92430184950826 0x14fc6e4852f1022 0x2c043be815f15de 0x11a440283f1050a)) (q (w 0x9263f382810136 0x12541248caf104d 0x201414283f11602 0x9263f3809b08d2) (w 0x11a41f8c13f1009 0x286a3bec7e70136 0xd9c0868023014a 0xcec0378b091766))) (q (q (w 0x13442c884670f2e 0x243428783dd104e 0x104c0af87d30a26 0x15b404d8469100a) (w 0x92429d8b01092a 0xa163be82850fce 0x1344577c06f1da5 0x37343cb83e3163f)) (q (w 0x15b42c18587104e 0x2d2414288109693 0x201420982490efa 0x9263f3809b08d2) (w 0x5c43d78d3b0f2d 0x9240748d9702ee 0x1ebc4e28566850b 0x116c074816f0b0e))))) (q (q (q (q (w 0x2044299809b0492 0x3aa45bb477d850a 0x271409f8b48938b 0x1df429988050826) (w 0x92422d82851022 0x26e3f3809b08d2 0x39ba124c34d13d9 0x2de47694285897a)) (q (w 0x25821adc35d06b6 0xb9442e435d80be 0xa7c73c88bc8efb 0x97c079881f1a6e) (w 0x1ebc0af8003105a 0x26c3fb87e702de 0xb2c50149618502 0x3b6c06180d313db))) (q (q (w 0x97c14f8887117a 0x57c3e9881f0f5e 0x1e5c0798003105a 0x2ece25b8bb69693) (w 0x2b325dbc5810f2d 0x37242d5867b058e 0x18aa67bc6031646 0xc9c29e8d8707aa)) (q (w 0x125467b453d8b06 0x20b432484750882 0x1db2220c7f70006 0x1d2c2208bb307f2) (w 0x353c6e485bb0b06 0x8c405f81730a7a 0x3dd46bd8c4d1022 0x2d243cb80f302be)))) (q (q (q (w 0x2ab2220c7f7176e 0x3cc086813b1efe 0x3f5223acbb31b1e 0x17fc0ed822b045a) (w 0x113c268833b0ad6 0x10fc2028417089a 0x2ecc23a8373097a 0x5cc079810d0276)) (q (w 0x48c6ee44758a66 0x11d41938d870c16 0x20443e4874b07e2 0xc416810d1eea) (w 0x209c6bd80f30462 0x5ec62680bf0882 0x1e5c5a4806f0346 0x1fdc4b08bb702be))) (q (q (w 0x26e3f382810136 0xa0616a85af0cf5 0x35ea000ccb30001 0x7f454d44418b02) (w 0x5060a08ccc88eb 0x372229ec3890661 0x2f923b6cfd11ca2 0x14cc7dd47c989ce)) (q (w 0x2ab627d8f3092c3 0x2d261518255037d 0x9ea5d9c2df17c5 0x1f225dbc1e903ce) (w 0x11a421d8beb1cfa 0x144a666c419096e 0x18aa594c4a51652 0x33de1f985bb0b22)))))) (q (q (q (q (q (w 0x37826c7c2c71461 0x120c1e18dcd8732 0x377e25b8de09bbb 0x381e1fa83ef1bc1) (w 0x1e8c3dd857114fd 0x1eb4331809701e6 0x3784261843894ff 0x29bc74a84f91e62)) (q (w 0x30e4209846b0f5a 0x370a728c7ad0ea6 0x39443cf868b14fe 0x29fc7a1872c94ff) (w 0x3d32396c7ad0ea6 0x1cb63d6872d1532 0x29fe18083c50a55 0x3ee46e1c0970f45))) (q (q (w 0x1cb43d78a530f52 0x31ec2014e518f5a 0x1ebc26c8fb90f52 0x1eb46e187ad0e5a) (w 0x2dca6e1ce510552 0x3e47da4b73869a 0x3c125c0cb8101f6 0x3946068813f1eae)) (q (w 0x104c235874308bd 0x1ea42bf83e316f2 0x1e7c7ab877f00de 0x1e7423587611b86) (w 0x370c3cf813f1ca2 0xfb41f98de08e87 0x134418385269b87 0x3d1429b87a9039a)))) (q (q (q (w 0x3d3423784bf13ca 0x1eb439687af0f3e 0x3e52396c7430f42 0x11b43d681491cba) (w 0x39463a187a10e5a 0x394462289970e65 0x163c3d481830292 0x11b432685930efe)) (q (w 0x1cb63a187a10e5a 0x25c3cf846d18c1 0x1d0c3d0872d0f46 0x139c6e1472d8f5a) (w 0x1efa3a1c5270a5a 0x31841ab4e5198c2 0x381c20c81b90222 0x1ccc0a58c450a56))) (q (q (w 0x39be2bf86110472 0xf9c295814b0e65 0x39447374e7987aa 0x1ea473c82a90efe) (w 0x149c1e08dcc9ca3 0x44432883010a56 0x1a8434d884f0cd2 0x31843d14dcd89de)) (q (w 0x13c47284e6f9eea 0x3946301846d13b2 0x18f463e855b0d31 0x1a7a2adc4ef08da) (w 0x19442ad885b14fe 0x1d84277846d0c9a 0x156e2368dcd18c2 0x11b43268e5113f1))))) (q (q (q (q (w 0x27e61fc88cc8d33 0x1dfa53fc9cb0f39 0x1e8c34c879f1eea 0x1e72728c5931b9b) (w 0x1eec32a846f1232 0x394434c879f0552 0x153c5e649199b9a 0x14a25e6cd19088a)) (q (w 0xf2c4974cb19962 0x28341428dde925f 0x18023a1c4690e86 0x1cca6e6c621048e) (w 0x377e09d814b190a 0x280a728c13f1245 0x294c3d54e7984ca 0x3aa465787a89d53))) (q (q (w 0x1cb42ad87a1095a 0x3a443c4ea98f56 0x4fc0ee872c90f3 0x1eac2ad81dd8f42) (w 0x3b3c3b087a89d9f 0x25c43ce4ecf8f56 0x1dfc767846b1dd7 0x156c3d08ea90552)) (q (w 0x272c396455b8f56 0x1e742ad879f0f56 0x3aa423781dc9d53 0x367c3bf41dd8f56) (w 0x4fc2ad879f0552 0x1eac754846f0f42 0x1eac0ee87a914a6 0x156c737879e83bb)))) (q (q (q (w 0x1eac154877f03ba 0x7760ee87ab0ca2 0x1e8a2adc0bf18a9 0x39bc3bf4ea99e3a) (w 0x1ea2737c7ab0552 0x1cb432c87611c56 0x38ae3d581dd0f5e 0x2ab26e6cdcd0c55)) (q (w 0x12b43964aad8a02 0x7442d589c09d9f 0x17fc1f1857f0c1a 0x1ea45bb85cf0792) (w 0x1d842c285331792 0x1d4c2688b81000a 0x1dfc737879f1c56 0x39be3d581dd0552))) (q (q (w 0xb9c1748d350ce9 0x1d843d487bf0d2a 0x38ac26a84db1cde 0x1ebc32c87991d9e) (w 0x38ae3d5872d03ba 0x136c69a83e31575 0xba4173879909aa 0x1ea439686590d2a)) (q (w 0x1eac76787a911f2 0x1eac52281dd0f5e 0x29143df4abb9c56 0x38ac3d585491576) (w 0x1e8a522c1dd0f5e 0x38ac3d58a451426 0x284c2b686549427 0xdea509ce2b0f56))))))) (q (q (q (q (q (q (w 0x3d5c3d54a4581f2 0x1dfc4f38f709577 0x284c235879f1576 0x3dd475449e78f56) (w 0x11ac3cf89e70c96 0x1eac50981dd0f5e 0x25ba325cabb0efe 0x192c775496f80de)) (q (w 0x1a52325cabb0efe 0x1cb432c8c7f17f6 0x15fc11b861293cf 0x1e7c2568d8c9577) (w 0x1eac3968a1308d6 0x192c3d481dd0f5e 0x284c482879c9427 0x1ea43cc8d350cb2))) (q (q (w 0x1eac39682e90c96 0x24160ee87af05ce 0x1cb424c84d511f1 0x136c50348f98f56) (w 0x284e3d5872d0bae 0x1ea450988f91209 0x279c0ee87af0c96 0x7743d7864b0f52)) (q (w 0x1bec396464b8f56 0x1bee3d581dd0f5e 0x7743d789f31231 0x23e632587a10f56) (w 0x296c2b2805716bd 0x1bea02bc5850a66 0x3c8c3d5872d0966 0x1eac32587a11232)))) (q (q (q (w 0x1e8237dc1dd0f5e 0x7743d7864b0d32 0xb0471f46998f56 0x4cc09a89c50112) (w 0xf444e281308113 0xbc471f85ff0582 0x124433740898112 0x2e4098c2c30c8e)) (q (w 0x161429980890176 0x5242688671083e 0x1cb434c879f0df6 0x1e8448c88f90552) (w 0x1eac0ee87af0c96 0x192c3d089191e46 0x2263d581dd0f5e 0x2242c48c9314fd))) (q (q (w 0x1e8448c86990f3e 0x1cb40ee87af0c96 0x140c3cf40898f56 0x2e720eec7af1b16) (w 0x1e84252892309a2 0x2cc09d8ddf0f5a 0xbd41858311058e 0x1ebc3a982ab0306)) (q (w 0x1e8c32481990aee 0x77459c40b38112 0x1ebc3a980b304a2 0x17940ee891c8167) (w 0x3aba059c7af0166 0x37820eec24714b2 0x2b421d42479f62 0x1cdc12384b70f92))))) (q (q (q (q (w 0x9243bf8d2b1e2e 0x11a477685810a66 0x191a248c56d0826 0x2b40588461091a) (w 0xf1c05b86468163 0x2c421d843d090e 0x3722058c5330826 0x378405bcf310b76)) (q (w 0x3c5c39b80b10bce 0x14cc3bf87a91a56 0x1d4c77685810af6 0x2f424943c78ada) (w 0x10c479884fb022a 0x2a7a05ec413086a 0x1eb42c4c5ab0cb2 0x2f4325cdd10a7e))) (q (q (w 0x1cdc07c85e70aea 0x1dfc2b68d2b1e2e 0x14cc2bd87a90b02 0x3ad21e3c3c71dda) (w 0xf1c3d7466f92a2 0x3c5c39b8df10cde 0x14cc3bf87a91a56 0x1d4c77685810af6)) (q (w 0x1e821e3c56d0826 0x385a1e3c3c70922 0x1f240dc843b17d6 0x104c1248247096e) (w 0x124600380b0848f 0x191c2ff81db04dd 0xd4c2468fc70ad6 0xddc2098c5d18ce)))) (q (q (q (w 0x1a6609f8f04891b 0x10f405f80331912 0x12442468737066e 0x1e8429984130ea6) (w 0x4fc584448d848e 0x14fc2c386988df7 0x315c21c80bf074a 0x104c2468de11e62)) (q (w 0x2dcc12387a10a66 0x4fc1ad448d8826 0x1dfc037892514d6 0x11a43d083c70826) (w 0x17fa1adc7a9091a 0x158c0c783cd0a06 0x161c29984590ace 0xe1c3368de08d33))) (q (q (w 0x1b944a18a4704da 0x17c2e786a50aca 0x1e641b48f2f00ca 0x1ea41f183c7083e) (w 0x32240b5833b0146 0xd3405e853f0b56 0x1a6407c841308ce 0x3c5c39b84690f42)) (q (w 0x161c299848d1a56 0x3e405e40a386b6 0x11a43d0864b017b 0x1ebc2f386030a92) (w 0x3c5c39b84130cde 0x28c2c18df11a56 0x192a1adc7530a66 0x91c05887a11e62)))))) (q (q (q (q (q (w 0x179c301854906b6 0x1cdc209866f0f5e 0x160c6f88d2b1e2e 0x2c63a985330146) (w 0x378405ec0bd0921 0x27040bc85bb0a86 0x160c2f385330ea6 0x91e00380b10146)) (q (w 0x16f429f80bd1e61 0x179c2998753048e 0xd9a05ec0a30b06 0xcec03781a311fe) (w 0x1ebc6e58daf02f6 0x160c30185330a92 0x1254019843e848f 0x16ac2de88f702f2))) (q (q (w 0x37446e485430f5a 0x160c30185330a92 0x79c48086d08067 0x6940d18b250dde) (w 0xebc0bd85cf0696 0xd9c6c38a3d0ac6 0x1cdc01c835300de 0x1e940198327066e)) (q (w 0x14cc2a484130886 0x1dfc12380bd0b06 0xce1e380a30162 0x28e5b78bf506ad) (w 0x1daa058c0f90e6d 0xcec23280bd81d2 0x1bc19383c706ce 0xd2e7c98464848f)))) (q (q (q (w 0xd6e032805f0d55 0x2fb2246c3f91de5 0x192e24a849187aa 0x3a4337c13d0211) (w 0x11943ce80d10e66 0x1e8428d84bf07de 0x3f241e08ddd0c96 0x16e43b6877e8d33)) (q (w 0x1e82377ceed0b02 0x1a6472e873797da 0x261a34cc49507aa 0x3bb447ccdaf1f5a) (w 0x1a6426448ff87f6 0x1eb44e5879e8993 0x353a482c79d0d32 0x1ea46e18be501d2))) (q (q (w 0x123439989050af6 0x12366ee84c90a36 0x123425b8dc31de5 0x1a641cc84ca8993) (w 0x35cc3d744cb8992 0xf54265837d11fe 0x13243d08399092a 0x123624683c70f3e)) (q (w 0xfec1be80330989 0x384a262c6990732 0x132614f829d0d8a 0x17c31b840b0d52) (w 0x34408584271292 0xcec07484b70f3a 0x92422f84611bc2 0x642a484950f32))))) (q (q (q (q (w 0x285a265c7531702 0x11942c38d570556 0xf141e08f910ac6 0x132c32084191bc2) (w 0xf54262851b0a3e 0x123432483991bba 0x132e0798d4e898b 0x1e7425b8e070e66)) (q (w 0x1316262879f1b16 0x13141fdcadd07f5 0xda2262c6990732 0x241619d88ff80d6) (w 0x1e746c5879f08be 0x370c39984b7090a 0x37741ea851b07f2 0x1e82242c4c5091a))) (q (q (w 0xc5a242c4850c96 0xda42058345067e 0x34403584270856 0x1d0c39984790f3a) (w 0x1e8428f83f91b86 0x12541ea87a50c96 0x131624287a3091a 0xcec2a980d119b1)) (q (w 0x31fc1638ac08c97 0x192c5b787af116a 0xa046c086110462 0x12dc3ce84e5158e) (w 0x12541ea879908f2 0x1e8c26287a9091a 0x147c34c87ad090a 0x192e427884089cb)))) (q (q (q (w 0x31fc16385f70c21 0x192c3d788b50f7e 0x13946f08f93078a 0x377424a83d50a3e) (w 0x13143d4848d0732 0x1a643d684850f46 0x1a64262839907f6 0x139428d83fa89cb)) (q (w 0xfee34c8399098a 0x12dc6f082f50f79 0x1e7c6c5879d0732 0x12541ea873707f6) (w 0x139625b8dc2898b 0x16b430882351a01 0x1efc563873313c6 0x12dc2728e070f52))) (q (q (w 0x23dc0f88d730f42 0x13143d78659116a 0xfec3cf8d8b0f3a 0x1eb424684850f46) (w 0xf543d287990d32 0xf043254235892a 0x8d404443fb878a 0x11ac209845e846b)) (q (w 0x13ec2808de0890b 0x13162538bec891b 0x9140a280830401 0x1eba272ca590403) (w 0xcec2a9451b9532 0x147e202863308be 0x2342325c4951b29 0x1cde2f5869989fe)))))))) (q (q (q (q (q (q (w 0x59c19680210851 0x242619489088e87 0x1a5a2f3c5830bcd 0xf5c28645a78b4e) (w 0x161c695491989b6 0x8d4293491d8a66 0x29c37949238a56 0x51404f40a788fe)) (q (w 0x160448e877e8de7 0x164422949519dda 0xf546cd44538f52 0x133c3998145013e) (w 0x1acc7cd8370938b 0xb941b48a8b00ca 0x51404f813707aa 0x1cca4e5c7a50f32))) (q (q (w 0x135426d89cb1d12 0x14419d803909a2 0x9544e280550096 0x2716025805112a2) (w 0x15645928cf111bd 0x27143d487bf07c6 0xcec4a887a50f32 0x1bca46fc3530f46)) (q (w 0xf943d4873304b2 0x1bc1b4892507aa 0xcec4a888df0efe 0x8f2379c04b00a2) (w 0x2de4230423d84b2 0x2546277892291bf 0x31a450280ad0641 0x192404449c5890a)))) (q (q (q (w 0x279e2688c7a9397 0x13b4502c4bd1bc1 0x279e24189e70f42 0x2a0a058c0fb0161) (w 0x279c21d41138226 0xf8c22949e78826 0x114e24a87ad17da 0x3be423286f306ad)) (q (w 0x95c2c886250162 0x35c2379c7a10f56 0x31fc2d684d5041a 0x1ea43df8a2d1a26) (w 0x23dc2d581f10de6 0x1dfc3998453116a 0x1e8c1238b0b1232 0x1e943cc8033066e))) (q (q (w 0xc9c4e587ab078e 0x279c3d08235092a 0x3dda019c4130876 0x297c14e82a104ca) (w 0x91e45384d51922 0xce20980330879 0x10ec01982351199 0x3a412340338826)) (q (w 0x134423087a50f32 0x22d416a850f1606 0x1e843d68659027e 0x104c24a84bd0986) (w 0x104c45d4247870e 0x29cc37b4247848e 0x124a379c06508a7 0x26b2249c4391abe))))) (q (q (q (q (w 0x2fc09f810901d2 0x1236123848d0066 0x229e27384ed1bc1 0x381c042802d1451) (w 0x4ec09e80590e66 0x22ee05f81090216 0x1ccc0a3802d137d 0xf2c1e0805900d6)) (q (w 0x4ec2b08df8935b 0x11941e589ad021e 0x378405f88bb01d2 0x12343d088a70066) (w 0x12343d08ccd048e 0x3df45c684528067 0x19409f8a8d0212 0xf1c3d2879906d6))) (q (q (w 0x11a43d0846b0f56 0x1b9c19842478066 0x43c2888b4f00ca 0x1e943cc813f1efa) (w 0xcc23487a1083e 0x1bcc0874247848e 0x1e6409f8a8d0212 0x91c1eb83dd0f4a)) (q (w 0x91e01984690f42 0x1aac1e5cb4f15e1 0x43402f80c11efa 0x1e943cc813f1f46) (w 0xcc23487a1048e 0x123608a8a8288a7 0x14f61b4853d06cd 0x2d3c37386ab0086)))) (q (q (q (w 0x29420f87a50f32 0x114c07f81011b22 0xf1c23487a1048e 0x1bce019846b0f56) (w 0x1aac0218b471601 0x1e642878af1092a 0x11a43d083c70f4a 0x1bcc019846b0f56)) (q (w 0x40405280bf019a 0xce123845301fe 0xf8c63f8f9f19e9 0x1e8c3cc87a90f7e) (w 0x13e47ae40ff913e 0xb8441c8a6f1d2a 0x1eb4331886d0d02 0xcc3d78753095a))) (q (q (w 0xf544824247892a 0x19a442d44538e66 0x148c0a584528de7 0x11a42778c971246) (w 0x2241e380330f5e 0xf1e19b8b008113 0x125404482470f41 0x80c11588d08113)) (q (w 0x2d4a101c6630d3e 0x104c2358beb138a 0x114e07d8c78848f 0x17fa42dc4b71409) (w 0x161c71648a78456 0xe8c19c48bb8a66 0x34c68540318062 0x34c00e88868747)))))) (q (q (q (q (w 0x28ba4c4c989120b 0x182419d81a502f6 0x1bc2bf8d8706ce 0x279e4b9810a935b) (w 0x1cca502c0cf0f3d 0x285e0678a139a9e 0x28be3e780030f61 0x55c0308fd10ee1)) (q (w 0x148a53fc77914b7 0x263c18f46178c2e 0x54c3904a838a86 0x2a0e54181770e43) (w 0x1dc254fc06f183d 0x106447d477180c2 0x5dc19a854491f7 0x2bc663687949583))) (q (q (w 0xa3a5a3c3a517c5 0x329a171c17305c6 0x2ba40084b5f82e6 0x12cc41b4ae98be2) (w 0x2dbe0b98daa906f 0x1fd25b9cf310a7d 0x11563eb879f08aa 0x2e365de8c030f25)) (q (w 0x1f8c5cecd8b0fe5 0x102424e8e0e97cb 0x12dc25e8b2697eb 0xbac15980aa97f7) (w 0x144c36381050dba 0x844659835f1c26 0x103c26c8cdf1512 0xc3ad8ede8157)))) (q (q (w 0x3112159c0971b16 0xb7c4ed46dd8296 0x88405a49db8292 0x334205acfab04b6) (w 0x172c77d4c03819e 0x37246468fd08b97 0x9ac0a94c1f8b72 0x311614881770516)) (w 0xa7462ec6371bf5 0x3d654480f50d62 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,161634048081939),(1,139102516093015),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(19,62871669684270893737582734),(22,66800826099900788803485832),(24,14228693133),(25,968391029953650740),(26,1044959372592316565),(29,32039928803546090067722260),(31,5838544903),(39,67),(43,75264413961644975618441376),(45,508963937195270151),(46,47831507533831),(48,1335409),(54,74962256009929256201429009),(60,4169450606599229218833),(68,968391029953372212),(69,32038674262801896899411984),(71,113260906021007),(75,139103724535895),(76,7674566190327542120583),(77,139649050722388),(81,77077507502626044578029774),(83,2150170652589545835751205056823317),(85,240188176125268156191961325574),(88,968372886065676340),(89,8892141360735867797545),(90,4868328016147311339566398491066512),(91,8892371094902989766861),(92,12081062043),(93,117661972979867),(94,10134233096),(99,62128917159968),(108,2751725573),(122,14943650676589988397060),(127,4868347811700820000754521654935604),(131,83015275544584),(136,9187491980683735875782),(137,968376736168444051),(148,262474118076930293647676858374),(149,76170591758970140204089492),(150,1148555358832386199),(152,9372081020809457844379),(160,8389402641),(166,2150098844208105591415719610859524),(167,6912983127),(168,9408924946269285400736),(169,80273342496881),(170,549493036716564530),(174,8302007728900404797575),(178,1315075283132653572),(179,1315079681447600132),(188,810742502202318980),(194,1013431976714698897),(197,10847144907794660253702),(201,17046528094),(202,95668787273862),(203,126455515504774),(205,8892267504412428337297),(212,67102983902946036691419280),(214,101716705206406),(215,68726724976693),(216,62127776235561),(220,8302021240249378291847),(221,70427603671345663134802062),(230,572019281996005463),(231,1806001728584532012),(235,990910679573217301),(238,139104395600034),(239,77076990962235442539315332),(240,4169459613797343174701),(241,102266259734690),(250,9408839381175101571232),(251,1139547610023633044),(253,4787208281858330549579497157853352),(255,8302034751047857709216),(256,936860885364105361),(257,1148557008100360354),(265,3355828239),(267,76472860107361944916836532),(271,9335043396581496996000),(282,121510062096436),(286,1085498367919530129),(291,9187478468785342161058),(292,8523409190731657134287),(311,102266662445202),(318,3837206520499544596488),(319,32040297801484556246286402),(320,68727060791341),(322,8892344072205713907872),(323,69521536662592225671700640),(344,68726725271643),(345,9335137995815922901079),(347,77077507313411630725521460),(351,119859586490514),(352,1144046262788087982),(353,124258908332187),(359,4649056922774018629678),(369,1139510223473844372),(375,8389361717),(377,1148541614467752086),(379,1148539962448511138),(382,56629010014249),(385,544992182982221832),(394,80273342496835),(395,32039855016569794759639046),(396,262474421489161483201370275844),(398,445905846972022855),(399,887298196832829572),(400,896305396087570564),(401,950348591616016516),(402,124804368744580),(407,382851053470777349),(408,1459212463857246212),(412,116561924366468),(419,1139537711465832610),(420,6912925703),(421,569519521498016850241197277334),(424,5838905385),(426,594278926303732231058777817224),(427,126457663250566),(428,126458200121478),(429,218257487446025),(430,262151),(440,15053020595190753755202),(442,923326993851793540),(444,2147647507),(445,932334193106534532),(447,32038969451239472898433028),(448,986377388634980484),(449,1044962115666501694),(450,119860593524899),(453,57180846399558),(461,8744770122915042140320),(465,1769950940997263366),(476,69826572378191),(478,1148557009375109289),(479,10810269458237556883522),(483,990910129816895621),(485,119688342092277902438055968),(500,17114808535),(501,2271892347914856037619194541916176),(504,139653010145313),(509,9408839395470833492175),(510,1004372543476129879),(512,131956429430928),(513,1139547611097432232),(519,6308945939),(520,14757823148216879308818),(526,981902380739747986),(534,68727060734029),(544,66523675041828),(553,999917328870793351),(554,9298122900030184144946),(558,53332018872340),(570,13221798029),(574,314474553079804658284187279426),(576,572007736318550042),(578,1121518367436087494),(582,986406527840714899),(583,468400752277372935),(584,14026547292),(585,340319257460493890709275695937201821098118),(587,572010485097603104),(610,6510256208),(612,14462706748440755486726),(613,712721),(615,6510329873),(626,9334989362182397116561),(653,1139528915305349172),(655,67103352950386161726840915),(664,27112816739),(667,1139547610023633084),(670,11953958580309222031364),(677,472934592031678486),(685,10000015447),(686,140204444541135),(687,855785096082620477),(688,999887088206897294),(708,130300651741281),(710,136904701313193),(716,8389533793),(721,554003234286264358),(722,572019281996005417),(723,110621398517234025747955790),(724,4169432579004298559535),(728,11215841098488869093385),(729,1639378441600868428),(730,1639371844329504812),(731,1639378441399271468),(741,139102986543277),(742,1135039063399170220),(751,13503521126143398363182),(752,13503584177088541343790),(753,13503584176538181550126),(755,132506655056079),(763,103364830945329),(764,1144046262788341966),(765,1144046262788341934),(766,1080995317645164718),(767,1144046262788145326),(768,1144045712428351662),(779,72846599242925462586622168),(805,14831755346),(809,8389042212),(822,1017933926738911410),(823,1476558865),(838,122106193763040056035655730),(844,1148557009174061263),(850,1751936540138848260),(851,53332622876704),(852,1769950938648330244),(853,1787965337157812228),(854,5839142982),(855,1751958533056086060),(856,1823994134176776196),(857,1842008532686258180),(858,959366236768223379),(859,9408924972110560174242),(860,77078356043787954731941968),(862,3252517),(864,3350821),(865,3186983),(867,3252519),(869,3350823),(870,1769972931565568044),(871,14352044320389790793794),(872,1783483730447679532),(873,14499618272979467206722),(874,1819512527466643500),(875,67959316887795806112162140191086559278),(878,1013428677844263057),(881,57180980633668),(883,3252549),(884,3318085),(887,626470505481372521047733903412),(888,3318087),(889,9408920467961177399502),(890,14942340130748496445506),(891,14610298737421724516418),(892,26643054691),(893,6509895700),(894,26374619235),(895,46730720731144),(896,3285359),(899,1076422440597127248),(901,80273342496875),(902,756685010740740136),(903,954843394345042004),(904,1134987379439861884),(911,1143994578694602878),(912,131951194325124),(915,963850593599782998),(916,1035908187637710950),(917,1008886589873487968),(918,136901278269492),(919,1062973771169046661),(922,9408852908469007302810),(923,1148557009375387855),(929,10773281390098171396133),(934,6308945958),(936,7674633757517434462344),(938,1080990362929848399),(939,279806488954918483400961171522),(940,140202833731759),(942,1013430876934627488),(944,16712081624),(946,4612122914324513988628),(947,1824004582758588422),(948,76775681939149551442460846),(949,6509740040),(950,76473450484245343185240233),(951,1139547611097366716),(952,1966243),(953,9335137996365679403184),(955,9335065929974206136480),(957,140202632265851),(958,12818227222),(961,1117012568181407864),(967,20771378196846996932004104412875571244),(973,1085498367651094733),(979,32038674249289998237212676),(985,571994192244858543053206716438),(987,959367887847760019),(989,1035926876180766772),(990,140201759989950),(991,8855473082259450224692),(992,567510734566326359),(993,7859141737249454235781),(994,8892344075504718643407),(996,1013430327178879126),(998,1116972980930379896),(1000,1148536114828820640),(1002,4058752127208572772435),(1007,468430992672546863),(1015,108308875436111),(1022,563017030140862524),(1028,508967238012370989),(1034,2576128482901506715617684325851140),(1036,4169432579004164341805),(1038,999917328065257622),(1040,72241877799447149084442760),(1047,4685981958661636169750),(1048,46732801212438),(1049,69827377741886),(1050,69825498636373),(1051,8389304380),(1052,140200551743650),(1053,69825297276990),(1054,46733271195701),(1055,5704745013),(1056,9408812373322977894598),(1057,468430990793293846),(1058,56631157776406),(1059,8302025743299115630788),(1060,131401304367238),(1061,5838733332),(1062,572024230469492798),(1063,140203706269907),(1064,139105000104156),(1065,139104395952347),(1066,123157382332449),(1067,1013432525396541492),(1068,51682885394454),(1069,8302030245798761365556),(1070,4161183766),(1071,140204713017564),(1072,50583374045204),(1073,12684009522),(1074,1067452076055724084),(1075,1067469668241768532),(1076,138549270642784),(1077,12819202210),(1078,140204712886460),(1079,136350247354464),(1080,1085491220020134033),(1081,262472306053458114634320543810),(1082,140204712886453),(1083,140202833838296),(1084,65288635654557348558962711),(1085,4464621033075656753200),(1086,17114808542),(1087,572017632124526614),(1088,139104999932085),(1089,140204713017532),(1090,102266461036706),(1091,3557064724),(1092,139104395952316),(1093,139104060145843),(1094,46732801130504),(1095,262470492037476332793191841836),(1096,468430991934390313),(1097,959370087072440467),(1098,140202833264782),(1099,9261305965378909757502),(1100,9335043396581027332258),(1101,9334881263145144549524),(1102,9335183037308547178658),(1103,69825498669118),(1104,9335052421375286984858),(1105,855785095008264245),(1106,9335065933273479381197),(1107,1144046262788145343),(1108,382843355748802580),(1109,1148557008301629628),(1110,8302007725051375820960),(1111,382843355278901268),(1112,68727664812085),(1113,127558516768877),(1114,69827377725500),(1115,127558517137613),(1116,8892402627796425637969),(1117,139103724478633),(1118,4026966052),(1119,68725651243059),(1120,414377898989232148),(1121,8560329651540653170750),(1122,62128917299232),(1123,9999933481),(1124,11073658933),(1125,2271904730338006202848682145497134),(1126,123709555400912),(1127,4161183782),(1128,140204713033950),(1129,32039670540121858879045636),(1130,2150190453584585897409895756611588),(1131,262470492258846274375257702404),(1132,9298240004618700030148),(1133,9335043392732535292066),(1134,109414628261968),(1135,65289927304980062171430944),(1136,12818202662),(1137,68725986951200),(1138,549711271242537766875483488391),(1139,12684599381),(1140,846777897163571373),(1141,62128917282833),(1142,81919790981188),(1143,8560307153885360767068),(1144,130300517498972),(1145,130300651741276),(1146,88517196349520),(1147,69827377856604),(1148,1148550411634524366),(1149,1139534965237276850),(1150,9371954865036054929461),(1151,57179973926929),(1152,8523227183),(1153,69521425955105635693084806),(1154,3556843525),(1155,77077507516135194125549702),(1156,53332018872397),(1157,50583239565348),(1158,62128917282848),(1159,67625804152854),(1160,1085498367650955437),(1161,1148555905367113890),(1162,6510256196),(1163,136904768676053),(1164,69825498677327),(1165,62125628530726),(1166,127008022798471),(1167,459414994304696340),(1168,1148475086497046598),(1169,8302034751045911183412),(1170,62128917102633),(1171,109408991060009),(1172,7584096350),(1173,69825498636358),(1174,3557081110),(1175,15436669071),(1176,10133700616),(1177,508963938873499696),(1178,1044959372122824868),(1179,563017029804892181),(1180,116561924366485),(1181,103365838430368),(1182,10133700628),(1183,563017029805252677),(1184,277331515939624790701357154348),(1185,1040433780048076967),(1186,5704687652),(1187,50583239688245),(1188,57179973926953),(1189,963849490866184201),(1190,8855193813450471309344),(1191,4026966036),(1192,77077323008161508278665268),(1193,563003285440167968),(1194,563012082338537504),(1195,508963939007643716),(1196,495453140528119846),(1197,563009333223923732),(1198,1463706163987136516),(1199,10804690952),(1200,136904701411492),(1201,103915996954786),(1202,68725651431484),(1203,563003285440069692),(1204,1044959372122628260),(1205,828761849185280148),(1206,46732801359908),(1207,5704589344),(1208,6510256169),(1209,11275468809),(1210,92368640671764),(1211,53329065574417),(1212,1139538264241578148),(1213,855787295642878097),(1214,9999556640),(1215,47834460635158),(1216,140204713033918),(1217,12819161110),(1218,117658549403664),(1219,117661570228358),(1220,3557031941),(1221,1823994135116398598),(1222,47833453740054),(1223,1044959372659425413),(1224,5839044646),(1225,16712007861),(1226,508963935249285137),(1227,62125158744081),(1228,972895731106103391),(1229,563000534983155732),(1230,10133848102),(1231,8389042196),(1232,8389042226),(1233,1024053),(1234,314470623812366244741155962896),(1235,999903581619470359),(1236,9371909852130196578344),(1237,140203706269883),(1238,8781690572729525764137),(1239,1040453574143393927),(1240,563017031214342189),(1241,311992929939422362203222278210),(1242,2150158270771006118243477641109550),(1243,1017933376647291026),(1244,959367887847833733),(1245,572019281996005459),(1246,15570935971),(1247,68010194893611054185111712),(1248,8707908162161353261224),(1249,972895731307806868),(1250,75263823593770421912248452),(1251,68727664713788),(1252,68727664713781),(1253,16711581748),(1254,1085498367650930864),(1255,6509994025),(1256,8523404687681584226503),(1257,4058752127208035762198),(1258,7010591509857741045905),(1259,9408686255487759679633),(1260,136904298913976),(1261,1139534413132374178),(1262,508963937195270152),(1263,68725181661204),(1264,138554573168781),(1265,572024230469492830),(1266,136904298897592),(1267,92368640589844),(1268,136904701427878),(1269,8389402718),(1270,20771337532983820851159295846537904132),(1271,1013430327178879174),(1272,103915996954748),(1273,16711999672),(1274,17114808545),(1275,1148484433017102423),(1276,1085491219751690385),(1277,8389304402),(1278,103366442369169),(1279,468430992404308006),(1280,495453140528185385),(1281,262463237744544753136515039236),(1282,117659824472085),(1283,69827377872990),(1284,1085470876638658720),(1285,1013428677844271264),(1286,8892344072205848141984),(1287,8597155632980245651604),(1288,6376087637),(1289,98965710602262),(1290,62129386848273),(1291,98965710356501),(1292,101167217787025),(1293,25390246427791075900964868),(1294,468412297619251205),(1295,69827377668156),(1296,1013431976379195542),(1297,124257968619629),(1298,139105000104124),(1299,4161183751),(1300,8302025743299115614368),(1301,1044962122310688903),(1302,572025879736934494),(1303,558512880086581315),(1304,140203907317905),(1305,1022420481855627428),(1306,6241558561),(1307,1022418282630906004),(1308,8302003224201265709204),(1309,130303671771268),(1310,132506654916774),(1311,123314603042287727302688800),(1312,131948576833633),(1313,56630687973398),(1314,7933032285888549273732),(1315,11953958580309893677126),(1316,4612235519711716900941),(1317,4686017992406793510960),(1318,1148550412103983266),(1319,8855391997672062066729),(1320,1013411083040686242),(1321,16712081592),(1322,9335065929974743187604),(1323,9408970012501860516002),(1324,139100905914530),(1325,16980435107),(1326,9335101960971188109525),(1327,69827377872958),(1328,9408924967160610390178),(1329,140202631716886),(1330,8892344054611380027552),(1331,138004548583588),(1332,218257487560724),(1333,508963939007627272),(1334,136903627808952),(1335,140204712902846),(1336,102266460979345),(1337,218257487486980),(1338,846777896827879487),(1339,123314603042287727034376258),(1340,1130534363857469606),(1341,136351858360373),(1342,14647106646730057334788),(1343,15503483004),(1344,434212),(1345,594281344893407867997734977670),(1346,140194712707159),(1347,50583642480660),(1349,507923),(1350,69825498669088),(1351,140204712845502),(1352,77078171589914098054824056),(1353,56630687809558),(1354,1085495069048594558),(1355,980480551227301165146501726217),(1356,17114833111),(1357,13221855373),(1358,954843394345041941),(1359,66525151658025),(1360,468430992672604201),(1361,8389304373),(1362,140204712763580),(1363,1117015317564457080),(1364,222655533981702),(1365,47832111587335),(1366,122609976647877),(1367,76775645027646455489872070),(1368,1067415241476603984),(1369,140202833576112),(1370,1080933736537448515),(1371,62129588469840),(1372,2751725590),(1373,508966136889843753),(1374,16912310332),(1375,4649056922774018572332),(1376,1062973770632175749),(1377,8389484636),(1378,68726054076475),(1379,8389361723),(1380,1117010915222388856),(1381,69827176046639),(1382,9371792762942964875280),(1383,33853833920188962826453008),(1384,68725584339012),(1385,468430990793490473),(1386,3288719382),(1387,27491079413798),(1388,1080965077786296336),(1389,68725651152941),(1390,138553499295951),(1391,999917878961684563),(1392,468430992672219143),(1393,9408974517205159870566),(1394,46731995906053),(1395,468430992672809039),(1396,631421661876679606973020651655),(1397,1135029716073300092),(1398,9408924972660920287408),(1399,67103316034376716024881184),(1400,9297915684964470005800),(1401,262470492037476332790708486148),(1402,3837206516650515554312),(1403,8302034752697594978464),(1404,1139531664151838868),(1405,56080931921960),(1406,8523595835),(1407,1148550411634589886),(1408,990910129817288852),(1409,572024229395554336),(1410,468427692862652424),(1411,108312969494662),(1412,2751725588),(1413,57181114761233),(1414,2751725575),(1415,468396903785209861),(1416,110016861820450415651160108),(1417,990910129816895557),(1418,68010121088617062100770900),(1419,76170185763930494244798588),(1420,572018181947047958),(1421,999917878962077719),(1422,8191322758106854899847),(1423,64987510905223869570031648),(1424,1135044559480275068),(1425,1144011620587798544),(1426,8523726907),(1427,981897982156013608),(1428,563003285440143392),(1429,277331515939624790701357154365),(1430,277332120402588641210264829996),(1431,68725651497020),(1432,981902380337037398),(1433,1148548762098712766),(1434,999917329072046230),(1435,572025878461669447),(1436,1148550411030200482),(1437,490949539357368390),(1438,132503903371409),(1439,999917878961684551),(1440,6510329941),(1441,139104395690171),(1442,76473782548131927001776290),(1443,1135039063399309501),(1444,8892375578158698905764),(1445,436895898468458528),(1446,122408425186410819356295234),(1447,119688342092277903713206338),(1448,1004420928631717972),(1449,1121517267924459668),(1450,120411020517526),(1451,7423673909982550660257605573017646),(1452,1080987069898653895),(1453,132503634845858),(1454,68725584339004),(1455,1017926228882399405),(1456,2150170654704944627616123445100548),(1457,1130504673687797908),(1458,999917328870326343),(1459,999917328869679127),(1460,999917878962077875),(1461,954864288219693072),(1462,126455112474729),(1463,1139534963693494445),(1464,7859209291242790887558),(1465,8707908162163903733966),(1466,1121514519011033236),(1467,8560329705973257404550),(1468,122602056712224),(1469,16711876789),(1470,9408979020254428250318),(1471,1144052860663341242),(1472,8523395679932774629508),(1473,1148557009375371469),(1474,7674638264415596716172),(1475,110621361574187586971574311),(1476,584376011005927966967250436260),(1477,136904298913973),(1478,136355549347945),(1479,2147663879),(1480,98531291680774055686422596),(1481,56629009989679),(1482,2150190453584585924434242635448324),(1483,140204713058492),(1484,7674638256168252850309),(1485,67103426629303556386209934),(1486,136353804124245),(1487,131407076188294),(1488,1148550411634221218),(1489,9408979020801096720546),(1490,1144046255204147305),(1491,122602056810576),(1492,124255820685381),(1493,69521204589670402033369222),(1494,8486475169637499846790),(1495,62129319985231),(1496,572019281996005438),(1497,1080994216388567221),(1498,119860593524843),(1499,29140346839060),(1500,846777897163530388),(1501,1085495068713197741),(1502,131952670613609),(1503,114905944997896),(1504,132506990731428),(1505,136905037242564),(1506,972895731307823254),(1507,7859128219301800099880),(1508,136905171460193),(1509,572019281391935567),(1510,314470019275912682452529242134),(1511,101167217918125),(1512,7010609527006506008721),(1513,1139540463198052540),(1514,563003285842878496),(1515,52232909922324),(1516,999917328870719511),(1517,1148541614534819985),(1518,712771),(1519,131404458352765),(1520,5704802357),(1521,1135039063399170237),(1522,136353804877944),(1523,137454457340082),(1524,491573),(1525,990910679573217413),(1526,6510313552),(1527,544758000333941088814342766726),(1528,6509994006),(1529,114903663280136),(1530,563001636575420442),(1531,131956831748201),(1532,140204713058524),(1533,8302030245798761267240),(1534,1148550411030347951),(1535,1148539962515521686),(1536,1148541614803255456),(1537,3556909064),(1538,123709958095064),(1539,66528037576771),(1540,1121523315305283753),(1541,1085491219751624864),(1542,8302034753247350751377),(1543,8892344075504718184593),(1544,8301967182757513920662),(1545,1148555360108077278),(1546,38387859393796452441759781),(1547,5839020054),(1548,1148548761964372158),(1549,1148550411231813822),(1550,1148557009039925461),(1551,1139543212379840724),(1552,8120721449),(1553,2751643668),(1554,1787965340110962692),(1555,572014334193623110),(1556,4686036006805034360880),(1557,139102986346665),(1558,70126220951342273124434054),(1559,136354006220897),(1560,66527634972742),(1561,140203706294462),(1562,1139543211977121961),(1563,17114734799),(1564,140204712648866),(1565,22541464928263),(1566,1139515171880190099),(1567,123709958095056),(1568,8560307183028324827285),(1569,2147647505),(1570,6936804533561963102321),(1571,136903694680233),(1572,16711876777),(1573,972895731106570390),(1574,5838807060),(1575,139102986543292),(1576,139103322087612),(1577,51682885287958),(1578,6510272532),(1579,972894631594926228),(1580,981901280825409620),(1581,1144046262788145329),(1582,5838888967),(1583,136905372786904),(1584,16711999704),(1585,999917878962151559),(1586,12550840489),(1587,999917878962176135),(1588,1121518367436087431),(1589,72846340682231216505757705),(1591,136904768757975),(1592,1139543212446990500),(1593,12080816263),(1594,5838979122),(1595,5838733320),(1598,1130525566757953671),(1599,572025879736934462),(1600,8892407118750662754464),(1601,1085497268139327657),(1602,46731995906065),(1603,140203706007647),(1604,127006747730084),(1605,1139534415481462938),(1607,9408924972660920205478),(1608,314468809833471633322033012780),(1610,65799361937179488720926154768555393065),(1611,1013431976379195590),(1612,9335137995813507465384),(1613,5839044627),(1614,4612235519711314026566),(1615,1148541614467514530),(1616,131956831363177),(1617,6308945982),(1618,563017029805056045),(1620,131957436235919),(1621,47834259169287),(1622,1476534280),(1623,7584096348),(1624,68010268644528310065274940),(1625,6912925715),(1626,140200484135007),(1627,950360688592978068),(1628,16711614633),(1629,1148557009375518910),(1630,74961702850860256048349329),(1631,1139538264241643693),(1632,4094124070),(1633,4685981958661636636759),(1634,1130525566690705558),(1635,77077802650529023699435670),(1636,1004372544080191591),(1637,572025879535558743),(1639,544994385696464934),(1640,1342316552),(1641,57181517258799),(1642,495453140528414807),(1643,5838635016),(1644,54432000286740),(1645,311992929976338370547801489474),(1646,1148538315932745878),(1647,5838782483),(1648,563017029335531597),(1649,13503584176538181550119),(1650,88255421988844984502124548),(1651,1148555359436914863),(1652,981897982155816976),(1653,563003286044188752),(1654,2535581007851702181243768159764486),(1655,9408852905719624155286),(1656,508963937866604583),(1657,1139534415213011140),(1658,2515298598550982996049172416266306),(1659,1085491219013173417),(1660,1040455223477985427),(1661,69826371084375),(1662,8302034716959037333646),(1663,69826370846742),(1664,2576128491667288936085707345477676),(1665,1013429776952729733),(1666,1022438075987951764),(1667,53332622811168),(1668,252559716987521837668862312452),(1670,468430992672342023),(1671,72240992499850645983035528),(1672,6308978775),(1673,508967238012510256),(1674,1008926177124515936),(1675,262470492037476332790507159556),(1676,495453140527923222),(1677,495453140527947798),(1678,71937727887663422805770292),(1679,69825901010991),(1680,1139543212446843056),(1681,549710667369995814319500083332),(1682,68726724984891),(1683,4686022496006420889679),(1684,8560329705974398238855),(1686,119687567288493311217205314),(1687,9371594577066536017940),(1688,8117526774614708363397),(1689,1071983720074371111),(1690,309519165997544756919495245870),(1691,5838979125),(1692,71939609680754868823064710),(1693,56628405936150),(1694,4058752127208035762239),(1695,140203907670182),(1696,8707908162163501007045),(1697,1062977070576599244),(1698,10133602312),(1699,1010196855158174857030877593632),(1700,1071984270166999079),(1701,1071984270166999175),(1702,104466222415921),(1703,180241),(1704,563003285440184340),(1705,33853944816841031409844268),(1706,69822545518633),(1708,117661570228361),(1709,76473450484232698465853602),(1710,4169450606598088532013),(1712,2150170653798360943369593620054020),(1713,1121528813534683332),(1714,47833453936662),(1715,5839044670),(1716,9187491977934352736390),(1717,1139534415213011077),(1718,39037293477908),(1719,51683154124870),(1721,572010485164728400),(1722,468430992404308009),(1723,1319612968828518444),(1724,68726725238869),(1725,57177826205732),(1726,1652879341253935148),(1727,126457663250599),(1728,279808000370424893023302664236),(1729,69827377856572),(1730,116004651442196),(1731,57179973910569),(1732,1351733),(1733,712789),(1735,140203906965565),(1736,468427692728123400),(1737,1787965338097451012),(1738,6174711890),(1739,1144032512986611838),(1740,67076786634771),(1742,468400752277233669),(1743,5838807072),(1744,7181320242),(1745,1842020080779714564),(1746,57181517193252),(1747,2109534022582507853437706254204932),(1748,2576128482901506729126833940480006),(1750,69825297096763),(1751,140203907670214),(1752,1085491217402503330),(1753,2662693),(1754,14610330271413866733609),(1755,1639378441399410732),(1756,119688268305299409180672066),(1757,29139809763333),(1758,46732801286149),(1759,1548341),(1760,68726725247027),(1761,8892344073304956895284),(1762,29140078370836),(1763,1139543211641438377),(1764,132506990731460),(1765,6641575533350331662388),(1766,76775681939149551442723022),(1767,9408839333890665005097),(1768,9334935305787561263156),(1769,631422266302677912840251293830),(1770,16912310364),(1771,1315111018065862660),(1772,89618654298214),(1773,9408879932813201547388),(1776,981897982156111924),(1777,8389484629),(1778,2150173131189928839054456693186604),(1779,1135026966690889852),(1780,1035947774888738918),(1781,1148517422124515488),(1782,139100369002656),(1783,1148522921024987298),(1785,101167217795220),(1786,1139538813594861733),(1787,8117549295912521187534),(1790,1139543209560907938),(1791,9408839371278020509846),(1792,563003285104599072),(1793,9408668236691874791584),(1794,6494042131851214160008),(1795,8302016732799110881332),(1796,418881500093194260),(1797,810726557068197904),(1798,1139538264241963181),(1800,9298172442926566744188),(1801,10847144917140509089798),(1802,140204712886325),(1804,8302021240249244057760),(1805,1139534413132275874),(1806,140202833838288),(1807,1639371844329447468),(1808,1842018981268070406),(1809,572024230469156911),(1810,8892344075504718569632),(1811,1315084628981489668),(1812,75264155684703894810968198),(1815,8892375605650314879142),(1816,9150598490336890331256),(1817,1117016417612955768),(1818,1085491220020060320),(1819,8892393607403165581487),(1820,9150337241971252297848),(1821,1139543212043870372),(1822,4685932413567103205380),(1823,8781695141208057561256),(1824,463924093772226582),(1825,616564265785070718620582330505),(1826,56630687997974),(1827,572024227046481959),(1828,18777455063624665444250617059949461508),(1829,508966138500735024),(1830,140204511453359),(1831,76171182117836391183908996),(1832,68725987065941),(1833,1148557008704381135),(1834,9408956494009484279928),(1835,1008928926910283980),(1836,1044951674400448681),(1837,76473819441644812828483746),(1838,9335065932723052249140),(1839,9335178504570318110880),(1840,1476558855),(1841,574473998380395573308752715798),(1842,631424986754742959875395158166),(1843,4685981958661636546582),(1844,2535563671855448907461402672087084),(1845,4649056922774018555943),(1846,130857387475113),(1848,12684271669),(1849,17114603739),(1850,1148554259522584696),(1851,1085495067505197229),(1852,262463237486290336104581316612),(1853,1085495065894527139),(1854,98966181159044),(1855,2150190453584585906418744278794244),(1856,9335169517714511872120),(1857,1139543212446941352),(1858,139099563647088),(1859,46734747271173),(1861,68725986926624),(1862,131956831232041),(1863,1013413282600812706),(1864,1139548159442853941),(1865,1148557009979424930),(1866,140204712779966),(1867,846773498512949408),(1868,47834460495913),(1869,17114833121),(1870,76473782444563980657000500),(1871,46732801286166),(1872,9408979020804318355618),(1873,1139543209023971490),(1874,1148557009375518934),(1875,136352261046392),(1877,9334908281994935025824),(1878,139101040255138),(1880,1139534415481471191),(1881,1148557008704086178),(1883,1139543211641258146),(1884,2751627281),(1885,515036255277526834930159779856),(1886,1315097823993462788),(1887,626470506366942365417469247650),(1888,5704589334),(1889,9150620954450769625110),(1890,999903581216817175),(1891,139102986657980),(1892,136349106503689),(1893,810742502202318983),(1894,9335183018066892357672),(1896,139104395993307),(1897,67103316034376716024807432),(1898,626467785914823264191076696196),(1899,626467785914823264191076696199),(1900,508967237542346793),(1901,562979093835259945),(1902,4169459613796068098093),(1904,238718270792957957),(1905,8302034753246746378385),(1906,12684009492),(1907,1139534415480692820),(1908,116562259910788),(1909,954862083559030825),(1910,1035926878462746676),(1912,8855473082259047522356),(1913,1080962874736451636),(1914,29139474219027),(1915,9335047913926496157736),(1918,1148557008704340130),(1919,76472675513805021669228689),(1920,136349106503713),(1921,1139534415078588589),(1923,8191286718314249896081),(1924,8301967182756507205777),(1925,9335065932723455115348),(1926,1139534964834541732),(1927,1008894833659813908),(1928,9335169515514951745656),(1929,6509895702),(1930,16711999657),(1931,1044962121438535813),(1932,1819512527668027438),(1933,32989308690452),(1934,1044962115666583639),(1935,8080484637438855118900),(1936,9408979015306290307234),(1938,6510272553),(1939,51682885386247),(1940,139104395952301),(1942,97926828689896449576599556),(1943,544997684701659216),(1944,119861063303365),(1945,468418346275315733),(1946,1747442840008957956),(1947,468418896635412488),(1948,51683154124822),(1949,1139537711398051893),(1950,69825095983126),(1951,21103786620222155856239404744622260228),(1952,140195182403647),(1953,140204712779938),(1954,136905372737749),(1955,5838905376),(1956,6510272565),(1957,122609909424262),(1958,117661972725812),(1959,116557896908809),(1960,1148557009375174818),(1963,2039977),(1964,140204713058466),(1967,9335137989767804338345),(1968,9335174030110903410785),(1969,9408965510005369086171),(1971,139102583545977),(1973,2068969202770926079232633208881156),(1974,5704392712),(1977,6912925734),(1978,6912925737),(1981,1139531665762623649),(1982,6510190624),(1984,954842291477151764),(1985,4685968447862754230310),(1986,8892393607403165769904),(1987,9335119974269850337366),(1988,123706333732884),(1990,136904298660003),(1991,981902380739707084),(1993,1035947775090065607),(1995,172881056005570968120625322872876541460484),(1996,626465669999504546960073957460),(1998,4649142514806572949550),(2000,9408884439714182652111),(2001,2147663877),(2002,1148557008301646014),(2003,311992929939435873002104389698),(2004,8301971678658546483336),(2006,140203907670151),(2008,68010121106633660036661453),(2009,8560248618089079537797),(2010,67103352950414751847989380),(2011,37480722275684918933962796),(2012,572019281996030039),(2015,18777536198221792417160497933645725740),(2016,1008885488952279121),(2017,1139533859148005463),(2020,1139528365549494324),(2024,139104396042404),(2025,1148557007630540963),(2027,15839592611),(2028,463922444504653863),(2029,14094196859),(2031,139104395755683),(2032,626472621765675670899405422755),(2033,77077212323189069018562710),(2034,60480119693319),(2035,50583239294995),(2036,50583239565331),(2040,126457864577158),(2041,563000536660934676),(2042,139100570279988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a2603085751bb1 0x31b614e8e13053d 0xe2c47b838d1675 0x2cee10c8a068717) (w 0x12f43c14c799066 0x1846ec4c7b896e 0x1860308e84991b 0x1dc254aca950ee1)) (q (w 0x12fc7854c939fbe 0x33362c38f16994f 0x44a685ce7b0ee1 0x296c1a3411384da) (w 0x34ae0a38f08868f 0x30f26abc0e31f65 0x10640dc42ed85da 0x28e62098a388373))) (q (q (w 0x22721fdc4ff07f5 0x12ec52e406180c2 0x14162828fe2913b 0x3eda52ec3ef1f31) (w 0x15e44484c3d8b36 0x330e2b88cc29123 0x37fa596c59d1659 0x15dc5004d5f8ee2)) (q (w 0x1db62dc876c9ae3 0x3bd26c6c5791b49 0x296c7f04d9b8186 0x20be2b9882e9b4b) (w 0x32521acc90706b1 0xdf43d949078afe 0x1b60cc806c8f67 0x2d2264ac575101d)))) (q (q (q (w 0x2eec0b78c651286 0x87471f4dab8a66 0x3d8a6ecc6250aca 0x16ac6c14ddd8cd2) (w 0x2e845764ddf858e 0x244c10e85649be3 0x15ec4124df98c76 0x1a844c185649bf7)) (q (w 0x37fe00587209307 0x9fe6d0827f0c71 0x22f26d0c5810f29 0x383e1688d8303de) (w 0x1b5e1b886590dad 0x19e2709c2d51b05 0x388270bc65b08f6 0x38ae087810d01de))) (q (q (w 0xde25a5c3dd1695 0x19402f86b31c42 0x3403b4e2b9c56 0x2b5c0d04e2d800e) (w 0xabc156829c95af 0x16e45338a249cdf 0x3a162778c669cf7 0x5dc0b78ee91bb1)) (q (w 0x160c6e48bc10a66 0x31be2c78c6e9d13 0x3aa603180d50215 0x7fe27881ff1415) (w 0x282e6c580030fb5 0x21ca757cc3d0c19 0x8ac2fd4eb597ae 0x3ec1a7813707a6))))) (q (q (q (q (w 0xfbc27685249d9f 0xdcc63e89029dbf 0xed459b4eef8c7a 0x48409188b4966f) (w 0xecc1d88a069deb 0x1e5400187849df3 0x2bde2758af69df7 0x14aa782c3fb0a55)) (q (w 0x1fd2784c5270732 0x16344074f0b81e6 0x3c2c3f287951c8a 0x311a2c6c9e50fea) (w 0xaa43ca858d08da 0x17cc489458d8f2a 0x23340ff834a9c8b 0x1f2443484f10697))) (q (q (w 0x97c14f850701d2 0x1fd42368b8b0f5a 0x16340c185491eea 0x3c2c630880e9e17) (w 0x3c8e15289f29e2f 0x1fd43f28e990e5a 0x203c78b846d08de 0x210a2c6c58d1e16)) (q (w 0x6fa396c5770306 0xa8c0b78c65110a 0x3a662a8887e9087 0x3c2e0798c2709b2) (w 0x2ddc1b980051c9d 0x2dda727c533155e 0x13f434f4987930e 0xe9c04e4f178cd2)))) (q (q (q (w 0x28fe6968a3e9e57 0x38fa7a9c6ab0d66 0x102c18b4f558b06 0x3d6e21584270812) (w 0x2d7a7aec4a70fc9 0x34fc4074f638666 0xde27b2c17b0306 0x34401d43799552)) (q (w 0x29dc7004f69827e 0x351c26b84d306e2 0x143c08d88b494ef 0x351e26c84990902) (w 0x2cba700c4d918f1 0x1ea439989b31b1e 0x1e9448683dd07ca 0xcc3d784430f32))) (q (q (w 0x4fc289850f0762 0x13e474e40898112 0x198c3a98e931e86 0x2243d680330f5e) (w 0xd6c79b83688113 0x178438d871d0da6 0x17540bf85548e3b 0x14a424a89368bab)) (q (w 0x3cc085810d0276 0x2c1249bc69b0cae 0x2e43234b05867a 0xf5c28840bb8176) (w 0x17f448986a29b1f 0xdc42da8d789d3b 0x16044a44f378e32 0x3dc66bc88729edf)))))) (q (q (q (q (q (w 0x2fb2292c3f90a49 0xc41034f77895a 0x23ce24a88f29ef3 0x12a4286838d0ce9) (w 0x3dfe0448fc8871b 0x14fc2a281710b2d 0x3bae775877e9f17 0xca47c8c1210855)) (q (w 0x3e662528f959652 0x155a775ceeb0f41 0x1014319829f16ce 0x99415a4f9b8c6e) (w 0x241c15ac66105ce 0x2aee2d78aba8cc3 0x1c8c52383410bc5 0x134c69686f50dce))) (q (q (w 0x2e1c66045e389ae 0x223c37a8d250e46 0x1c8c19e89248e47 0x83c2f1850d0932) (w 0x1e643d286130c1a 0x178e1f18abb083e 0xfc033840f12b9 0xcf458284d7148e)) (q (w 0xf8c256850c8e47 0x344c10c82a092bb 0x2b1469a823302fa 0x291c222831d0892) (w 0x25742698d2d0dce 0x1e643d285e30e46 0xc761f1877f083e 0x3e741ca832b01e9)))) (q (q (q (w 0x8cc36881250daa 0x19d433d86130cba 0xc7425485ad0a26 0x1e643d283e31576) (w 0x173c6b840f58efe 0x23e435087a30f76 0x1eac2688c3705ea 0x1eea092c79f1396)) (q (w 0x23e218ec33b1b5e 0x2a843d18395986e 0x49418e844b0c66 0x1ebc3bf80f50f52) (w 0x1e8477580890f3e 0x49659b88ca81eb 0xf8c2eb8abb1921 0x232c1eb8722863b))) (q (q (w 0x20cc1c6831d1aea 0x13647008ccb1a8e 0x3d401986590f3e 0x1dfc3d087990f4a) (w 0x1eaa07aceeb083e 0x3d218ec9cb1efe 0x3bac18e87ad0b02 0x272c3d587a10efe)) (q (w 0x152c7858c5281eb 0x223c08d8bf4863b 0x20cc28683b305d2 0x143c1c68afd140e) (w 0x23dc0f887990f4a 0x46e32c87fd094a 0x324459483911f21 0x23dc0f887990f4a))))) (q (q (q (q (w 0x135432c87fd094a 0x250208dc11b09b6 0x7c448c87990f4a 0x3e6432c867911ee) (w 0x196433c879d0c06 0x33021d9c7a10066 0x34d429985871a92 0xecc3d487bf0bb2)) (q (w 0x19e447b8a5f0b9e 0x246407a87990cb2 0x14fa1d9c7a1113e 0x1efc299856311ba) (w 0x18bc48444458b9e 0x111467a84498d2a 0x227c019879d0f32 0x3fa222c7a907c6))) (q (q (w 0x11142c387bf0892 0x24643ce80f51de6 0x1e844e587ab0066 0x347207fc5ab0766) (w 0x18bc34a85cf04aa 0xecc07f860301ea 0x1b3c38985b28893 0x3fc30184491212)) (q (w 0x24643ce87990f4a 0xecc3d08033113e 0x294570831681ff 0x62413383168893) (w 0x14bc22482a1053a 0x16446e8853f0aea 0x109c2128865064e 0x1eac3ce80f50f4a)))) (q (q (q (w 0x112630187ad1396 0xd9c1ee801b11a5 0x28f43d1401b86c6 0x112e0bd833b0aa2) (w 0x1bbc2ba83871195 0x272c3d587990f4a 0x112c00d454b8c06 0x10418b8f5b0a96)) (q (w 0xa6c14e8695042a 0x112431b862f0816 0x227c48c879d0f4a 0xecc3d687a10066) (w 0xa6c12e88fa8037 0x17141a6817b1bc2 0x161c22285630aca 0x3cbc2e787bf0a66))) (q (q (w 0x6c3d48ef307c6 0x3d41d987ad01fe 0x1e844e587ab1232 0x29ac049823a8037) (w 0x30f436683290db6 0x1a446898f2f03d6 0x3fe1f185130a1a 0x21942c884911905)) (q (w 0xece07a87a90f42 0x3d40cc87a501fe 0xba417389cb0f56 0xeca07fc7a10236) (w 0x6c08d80ff0af6 0x1eac019879d0f42 0xcc3ce84a71396 0x35746c1401b8f42))))))) (q (q (q (q (q (q (w 0xee41c68d351922 0x20cc6a382e705d2 0x1e943d48ef307c6 0x1eac32c84d90f32) (w 0x3f644ff40ff9396 0x1e8c2c58f1c8237 0x20cc07f811b01ea 0x1e7c26c8fc90f5a)) (q (w 0x272c3d587a10036 0x189424c88f08237 0xba466585cf1196 0xf5c46186030cb2) (w 0x1e643d283d507ba 0x15d42b680ff04aa 0x6c3cf8fc90f5a 0x46c77680f50f42))) (q (q (w 0x35ca07fc9cb0f56 0x3f243d680ff095a 0x1eac3d0801b0f3e 0xcf4228401b9396) (w 0x3fe3d084d701e6 0x3e8c35980ab1935 0x2ae079810d007e 0x1e9405583dd06e1)) (q (w 0x3fc07a81990f32 0x3f243d687a117aa 0x4fc4e587ab0886 0x12b43d08bed0f42) (w 0x1eac2218fc90f5a 0x146a055c7a11396 0x6e055879f0036 0x1e7400d8e510f59)))) (q (q (q (w 0x2ac3cf87a10112 0x254c1d88f6881eb 0x1eb425288551652 0x1e94044801b0f3a) (w 0x3d4055879f0f42 0x2261028a3a8037 0x2ae12a858b15d9 0x71407ac049032d)) (q (w 0x9342c8816b037e 0x46e3b9876c81ff 0x272c3d58eed056d 0x1941b542058f46) (w 0x6c7398dc2856f 0x2ce41288e768767 0x6c3d784ef0ea6 0x52c50b8108888b))) (q (q (w 0x254443c84498276 0x1ebc00d844308d2 0x30dc42d444b883e 0x112429444918036) (w 0x146e00d83ed09e6 0x81403786b70efd 0xc646e5454b8ea6 0x37840bd840d070e)) (q (w 0x103c6298451089a 0x3e8c2a584d109d2 0x146c00d87a5021a 0x112c3cf80f30922) (w 0x380a18cc6030f5e 0x189c05585c30556 0x37742f28dc31bc2 0xc6409d82051742))))) (q (q (q (q (w 0x124428d801b0ea6 0x112c3cf80f31396 0x164422240ab8f5e 0x1dfc6c5879f046a) (w 0x2ce055879d0166 0x13bc05983b3187d 0x2ac3ce8d8b0f3e 0x6a055c01b0f5e)) (q (w 0x2ce00d84f1187e 0x31e41c3840d0249 0x11342288a07108a 0x52429484d110ae) (w 0x1e7c7e480f30f5a 0x180c3cc87a50166 0x272c3d580ab0036 0x1bdc5398d4e8167))) (q (q (w 0x1e643d28329065a 0xcc265879e824b 0x1eb459b81250f3a 0x1ac1b5836910a6) (w 0xfe46e1873308f2 0x2ac00d80b307aa 0x95467b88568167 0x1eac00d85810efe)) (q (w 0x284a059c0b31396 0x3cc0a4852907f2 0x49600d80b30f3e 0xfe4399806b1ed9) (w 0x1e7405981490a52 0x49400d80ab0066 0x4960778e608167 0xeb418cc0d11eb6)))) (q (q (q (w 0x125400d87a51cba 0xc3a1d9c79d0166 0x16ac12a862717be 0xb1c50488f70556) (w 0xecc3d686590cf2 0x2ac00d87530292 0x272c0598235092a 0x2140dd862a8767)) (q (w 0x1ccc2d582ab04ae 0x5246a788f71412 0x3cc32c8679058e 0x12fc42d879f0f5a) (w 0x125411a83b30066 0x272c3a980ab0166 0x21dc00d40ab8036 0x14aa1d9c2350167))) (q (q (w 0x2cc42d84f30292 0x1e7c6c5879d0766 0x161c4c143b38036 0x1a6c037863b0efe) (w 0x145410285f1126e 0x362c3ce80f310b6 0x1eb41d9879f0036 0x11164e587ab1f92)) (q (w 0x3002224c4490035 0x1e7c0798449088a 0x31b2222c7af0036 0x1ccc1b882390d96) (w 0x173c7038a490c22 0x103434f86a10cd2 0x11341728343067a 0x1e94651845110b2)))))) (q (q (q (q (q (w 0x298c1ea801b0f32 0x124607980ab0f52 0x78c52481e51bc9 0x1a8433585cf0be6) (w 0x1e943a982e50d3e 0x1ea400d85070f32 0x7a46be45158156 0x19dc306861319c6)) (q (w 0xa7467882651a6a 0x1e643d285150542 0x12440798a6307aa 0x145c3d482050a92) (w 0x6c0558ef3088a 0x1eac7e487ad0766 0x14563d7879f1396 0x18dc01f80651ed5))) (q (q (w 0x326c7b7836915aa 0x3cc19e8933089e 0x19ac44282aa8a37 0xbd44fa830f061a) (w 0x1b42c3877e8a97 0x285429983270a7e 0xac470385ab0e66 0x124428d851508f2)) (q (w 0xf5428b82050a92 0x1eb41d98ef3088a 0x1eac3cc879f1f92 0x2ac3d4801b1396) (w 0x5ac17b42058f5e 0x6c27787530a8e 0x337217bc7af040a 0x19a420c8735025a)))) (q (q (q (w 0xe5c1b18de10676 0x18342d582f7064e 0x260c7d085cf0be6 0x1dfc11a85330b0e) (w 0x248c234879d1d82 0x1ea43d784ef0892 0x2ac4e587ab1de6 0x4b61ea801b040a)) (q (w 0x2ce11a80b30f5d 0x19e411ac2c70a95 0x1ac50a810b0846 0x11a43ce85210ea6) (w 0x6c27780b314c6 0x4b477887af040a 0x272c3d580ab0f52 0x381c1f786f28167))) (q (q (w 0x2ac09680b30e66 0x1ebc102801b09de 0x4b61be86f28167 0x1ebc0598bdb0035) (w 0x12cc11a8ff28167 0x6c3a980d1046b 0x1e7422487af1396 0x81400d80b308d2)) (q (w 0x1e74068866e8167 0x81405987330896 0x13bc3a98e928167 0x1ebc331801b040a) (w 0x8d2059c0b30f5a 0x1e7406889cb0ea6 0x6c3d780e905e6 0x1eb2059c0b3040a))))) (q (q (q (q (w 0x1ebc10280b31532 0x2cc0a4801a8167 0x18440f585b68167 0x1c541ec85d70c1a) (w 0xcb424f8a73062e 0x3bc2148427071e 0x1014233420581d6 0x1e9406884f1040a)) (q (w 0x1e743d4801b0f32 0x3bcc0598fc90066 0x2ac4e587ab0f5a 0x99c636420581d2) (w 0x1bd41b886c90d66 0x175c7ad849f0962 0x7ac04542358ba2 0xbde30686110117))) (q (q (w 0xc3c52c875107aa 0x33fc59282e505d2 0x4ec3bf8253046a 0x164032805f00de) (w 0x353c08581090e66 0x1e943a9820501a2 0xcc3ce87a90f32 0x1eb477980b31f92)) (q (w 0x81605589cb0f56 0x246c18b86071af1 0x5ec2c3877f135a 0x119c32085630ad6) (w 0x1e9407480ef01d6 0x2ac3d485d70b9e 0x2cc019879d040a 0xcc760879c846b)))) (q (q (q (w 0x39b43bf43b38166 0x8d62e782350766 0x2ac4e58ef30f55 0x6c27882348767) (w 0x313477a810c846b 0x1dfc211c06f0833 0x2cc2e785690b0e 0x8d43cf80f3040a)) (q (w 0x112658c874c888b 0x1e7c079844502f6 0x112211ac0b3046a 0xeb47b8444581e6) (w 0x5c42a08aaf0b56 0x3bd408544498b0e 0x11243bf806f021a 0x2e0422f80e90c82))) (q (q (w 0x1e643d2875308ca 0x1964524868b0a0e 0x1ea450384d11b16 0x6c20f8f4d0156) (w 0x8141d980b3046a 0x20c2ff8d388893 0x1b409b8733010a 0x2cc1d9868b08ae)) (q (w 0x14cc4e580ab0f52 0x3a4760444b8332 0xb94002844b08ce 0x134420f8f4d0892) (w 0x297c00d8149140e 0x12460598205046a 0x4dc225806d1c15 0xb9424880b108ce)))))))) (q (q (q (q (q (q (q (w 0x2ac3d48a0709a2 0x6c20f8f4d0292 0x2cc4e5823514be 0x2c622482050766) (w 0x2abc1d68a1110e5 0x14cc058877f0b0e 0x141c3cc87a51b16 0x6c32c8a490d16)) (q (w 0x2ac3d483b3140e 0x2c611a82050166 0x1e7c68085af1c25 0x2c4224c79d0066) (w 0x292417382e9140e 0x1e9411a83b314be 0x196405587a90f32 0x1122058c0b3040a))) (q (q (w 0x292411ac7990f4a 0x297c17482e70cb2 0x1efc3d48ef1140e 0x272c3d580b30156) (w 0x42c04981088893 0x1b5436d87670476 0x16bc14c81890d9a 0x349c4998d710ab2)) (q (w 0x362c5088873166e 0xb9c1748a070892 0x1efc7788a5f1492 0x1e643d280b10f46) (w 0x2ac3d4801b0a0e 0x81432c89cb0f56 0x99413f40938166 0xe2c6b286d7088e)))) (q (q (q (w 0x1e643d2879f09ba 0x19642a480930676 0x2ac3d485d70bb2 0x1b42058c0b31066) (w 0x2a2c1ad81011cde 0x385c2d7860506d2 0x1e944398d7917ae 0x176400d85070f32)) (q (w 0x20cc05587a90bae 0xcc3ce838b0886 0x2c4049833b0166 0x22d408f84268163) (w 0x34d4734840917ea 0x17643cc87a50b5e 0x2ac3d480b30bae 0x62625988f6823f))) (q (q (w 0x1e7a08fc0b3023e 0x1e7436b80331ade 0x1e643d2838b023e 0x175c2ec80930676) (w 0xb9c05587a90166 0x3bcc05980b10d22 0x2c605589cb0f56 0x2ac3d48235140d)) (q (w 0x2844503411f8166 0x297c17382e9023e 0x2cc1d986591492 0x81605880ab0f52) (w 0x1b3436d806f0b61 0x349c49983690b5e 0x362c10288731df2 0xb9c1748a07023e))))) (q (q (q (q (w 0x19640588a5f1492 0x6c28387990f4a 0xcec05587a90166 0x322a058c3b30126) (w 0x322470381711e3e 0x1ac193877f0e66 0xf541b483631ede 0xcec27881490a52)) (q (w 0x24c1a68e5d06a6 0x272c3d583b31f92 0x2c605887ad0036 0x22a08fc8d30851) (w 0x2c9443d860d19e2 0x1e940488d710ab2 0x1efc3d1833b0f52 0x2ac0588ef10166))) (q (q (w 0x24c1ea89cb0f56 0x1ccc1ea88fe8117 0x3bc4049833b0116 0x272c3d580ab0162) (w 0x1e7432585288117 0x13443cf81490066 0x18cc34a89e31a7a 0x3bc404585530c5a)) (q (w 0xcec05887a30f7e 0x2ac3d480b30126 0x6e4e587ab0036 0x1a0a019c17d15ad) (w 0x3d2c57f408b9ab6 0x3d52048cdaf1f5a 0xc0a049c5e50a66 0x2ae11882591296)))) (q (q (q (w 0x1faa058c9630035 0xc3c60f82e505fa 0x16e40ee888917a6 0x2ce3c38dbf0ebe) (w 0x2892102cdbf1111 0x12e42608f8f00c2 0x30d40598dbf040a 0x319400d42058166)) (q (w 0x12e42608b30846b 0xece16f801a84ff 0x253a1c7c38f127d 0x1d7c4b1801b140a) (w 0x13cc5984447858e 0x1a8c416444989d2 0x1f546138b630b9e 0xd0405f82e509a2))) (q (q (w 0x335c5498a43108a 0x6f42c38059101e 0x5bc15180f31086 0x112e3bc8c65110a) (w 0x27c4070818d0e21 0x974144828d0f86 0x3cc225817b053e 0x112e0b782a30006)) (q (w 0x71402487b70e21 0x112c2b68d571086 0x1de40b78c65110a 0x2c5a225c2a30006) (w 0x1bec401449181c2 0x1fd2279c0bf08d2 0x13ce05f84f3189a 0xbc4435896311d1)))))) (q (q (q (q (q (w 0x3d8c00845158ef2 0x3a4625886b16aa 0x1de405f84f31846 0x21ac4b18bb889e7) (w 0x13cc28dc77905e2 0x13cc63a87f489e7 0x124428d44f385ca 0x974321864509e6)) (q (w 0x2d1a279c7950a2a 0x1cbc1e382910b06 0x1fd440781771aae 0xa7414d80f30306) (w 0xb9c0758b94878f 0xc0c416829f03ce 0x1a7403781831b1a 0x2f8c2c18615101e))) (q (q (w 0x34c44f883a50412 0xcdc6ab872f0522 0x1c4400c83c702ee 0x18fc321864504d6) (w 0x12443e7881b04ba 0x200a28ac9b9078f 0x20945078469195e 0x14cc0bd8f650aca)) (q (w 0x2f9c5bf85f30346 0x57c14589f105ae 0x146e0378495051a 0x4ec09e89d50e91) (w 0x1fd4079810d0ef2 0x1bc6c6880f0a36 0x57c28a8711082e 0x368427983c7051a)))) (q (q (q (w 0x381228ac4910f2a 0x4ec09e874914e2 0x30b4798451b8ef2 0x3cc35a87f5022a) (w 0x203c28d810d01d2 0x14ec29a84751b1a 0x1c4420b843f1c5a 0xa340af82d71372)) (q (w 0x13cc1e3828b13e2 0x1bc28a84910f2a 0x57400843c78f2a 0x13c4633415d8372) (w 0x11d620983c708d2 0x14f2279cd910795 0x13cc57584670676 0x33453986b30dd6))) (q (q (w 0x206c20f813f1612 0x1bc20980390f9e 0x3c4c07580e91006 0x36843ca84751006) (w 0x3c944014475878e 0x120433045158f2a 0x209435583b90903 0x4640918121105a)) (q (w 0x376c53280c1019a 0x206c086813b189a 0x1bc07987790f9e 0x1e5428a8f75101e) (w 0x11d43fa83c70072 0x14cc2c18bba878f 0xb74127830e88eb 0x1456334869e849f))))) (q (q (q (q (w 0x2ae228dcc5d1555 0x13cc58480cd14e6 0xa42279c06f027e 0x78a290ca331882) (w 0x388c4a042bb8576 0x20cc34a83bb111e 0x20ec5e58c908a6b 0x152e27f8a908a77)) (q (w 0x1f922a8c2671cf1 0x4b22d8c7f51b16 0x35c3b2412d89f2 0x178e4bb873a8b67) (w 0x1da230ace1f0855 0xbfc43582f10b7a 0x1e1448b87868c4b 0x65e11281968c97))) (q (q (w 0x68a330cf470035 0x3bc6d488870202 0x233c69d82e701d6 0x268c412466f8306) (w 0x61c669821a8d6b 0x61e17482130bba 0x4fc4c488150211 0x9cc0f6825f0592)) (q (w 0x86e53c86a28427 0x217414f82111cfd 0x3bc6b0427384be 0x102c204801f0712) (w 0x1a9c0848513021e 0x129c068845d122a 0x12b445f445d827e 0x20942eec9a105a6)))) (q (q (q (w 0x4cc1e7812e8d4f 0x1ade7348426879f 0x1cea364c2d31b05 0x1b2e3eb8787190a) (w 0x1b3e3fb8d8b0fcd 0x1fac377cd8b0fb5 0x2cf46ef823c8de7 0x1bd65a2801a847b)) (q (w 0xb446c181ef04f5 0x16c422583c68e47 0x282c3f543c78fea 0x1cce7e187e88897) (w 0x35a239acc030e71 0x9bc47d4751801a 0x396c60f88508ea7 0x307c20147659176))) (q (q (w 0x1db62368eb08ed3 0x200a3bfc3350015 0x13a428a458d8b1a 0x1e663598a7689d3) (w 0x1e761a6850108cd 0x1e7e46f80e91571 0x1c3a947a187c6 0x2ddc1b98ed68ea7)) (q (w 0xb0629982c10bfe 0xa3a3d1cb8b0035 0x3ce23d2c26b01c2 0x12b433d44d389a6) (w 0x30223d5c2d30f53 0x11ac21c47ad8552 0xd0c22847af8826 0x16b433d40f781ee))))))) (q (q (q (q (q (q (w 0x1eee2818b808f6f 0x29ba3c7c9b10f1d 0x1efe27c88fb057a 0x250c0f188210ac9) (w 0x1f560a281368f87 0xa822fbc5f70c25 0x1546027829d0aa2 0x306240ac5ff1c7d)) (q (w 0xb444f648218be2 0x37bc4ea4843809e 0x17d4160485393ae 0x210a160c5850aba) (w 0x2582065c0cb01be 0x24ac54a40df926a 0xcec190872b0e4e 0x540088dfe8abb))) (q (q (w 0x215632f88729087 0x37e2c2853301bd 0x1a6242bc6651f1d 0x3c8c00d46998be2) (w 0x15442d78dc090b3 0x175c69a485b853a 0x2b947108d9290cb 0x210a43cc04f161a)) (q (w 0x198c55286850906 0x1d4e3a98ed490f7 0x233c14f82e51d89 0x171422448bf84be) (w 0x230e3af885f0406 0x2abc15c875104dd 0x122c428868517ce 0x15c1e68f8f0cca)))) (q (q (q (w 0x230c2c285330a32 0x21641388f3b08e2 0x14445381388917 0x2abc6b480551a96) (w 0x3e3c33288510176 0x11c446185850a66 0x122c42c82711e76 0x3cec74887d680a3)) (q (w 0x15a02ac85904e2 0x199c0f185f50292 0x38343af805100aa 0x3cec23885850a66) (w 0x22a2028c85904e2 0x2f0c3448327058e 0x1f5c06b80510b8a 0x14642c82711e76))) (q (q (w 0x16142998d411785 0x3cec46487d680ab 0xf3a02bc85904e2 0x3f45f3826f057a) (w 0xce40038005083a 0x19f405d805712c2 0x130428e827f00aa 0x3cec23880510972)) (q (w 0x1e299885904e2 0x27a40d58ecb0329 0xf242fa89f300a3 0x2f0c4b08b310b8e) (w 0x2f2421884bb0986 0x3cec003846f0fd2 0x14202ac85904e2 0x216413883c90bea))))) (q (q (q (q (w 0x14666898680a3 0xae457440058a66 0x217c101887b0b8a 0x14cc70681e30bfe) (w 0x19945f340578b0a 0x3e1c5b940bb882a 0x15c0ed826f0176 0x5e40d58e29001a)) (q (w 0x27cc7068051000a 0x21641388f3b0ebe 0x3d845e485850a66 0x3cec003846f0fd2) (w 0x1602a885904e2 0x78c0bd82c3117d 0xf241e885f513d2 0x1fa45e4875f079a))) (q (q (w 0x21641388f3b08de 0x10bc299858512f2 0x146003800512c2 0x3413782d90d09) (w 0x14cc42c8271130e 0x21ec2ff40578b0a 0x1f0a07ec1db0572 0x15c07e89431c86)) (q (w 0x199405d80b91142 0x25e421780511662 0x15400280df12c2 0x11bc3f48bc91ec2) (w 0x1d7c2998585000e 0x1642c82711e76 0x1423587650ed1 0x1d4c421400794b6)))) (q (q (q (w 0x74442f881480a3 0x17145e189c1073e 0x21641388f1500a2 0x1614299800508d6) (w 0x1efc4214051800e 0x270471f85c50bfe 0x1614299885904e2 0x14478a81db03aa)) (q (w 0xb02028c005000e 0x11b44e885631e2a 0x1423585850a66 0x1c028885904e2) (w 0x12ec2618842800b 0x14b2028cefd000f 0x52c36e8a5d194e 0x160028c6080ab))) (q (q (w 0x7fa02bcf4f0219 0x20fc3eb40bb8292 0x3f64d1885881bf 0x43c21583610a25) (w 0x4fc07e87e5094e 0x4e642c80cf000a 0x4e40d5c9a10b19 0x4e642c825f000a)) (q (w 0x216412f80050355 0x1407e87f48357 0x1eb43cf879484df 0x104c235813f07c6) (w 0x209215cc00501fa 0x11ac07e82b918be 0x1409c81ab04de 0x6ae0bd8c8e8273)))))) (q (q (q (q (q (w 0x216478a83510f29 0x1607e8139000a 0x118207ec2a70035 0x1e1a09cc41b01f2) (w 0x9be26884f1039a 0x199425d84930875 0x358c1cb862a854f 0x2ce45938b5b0b7a)) (q (w 0xbd478b863b0cd6 0x1d3c1f48503186e 0x3cc4bf87848573 0x264a15ec7870682) (w 0x4fc33082c18b1e 0xaf21e6c7870f12 0xf34002878b1e8a 0xf342c782b8879b))) (q (q (w 0xf36152801a8573 0x245c32589a9029d 0xae4002878b0b1e 0xb0400d414f883e) (w 0x53c3c28aa30583 0xc1c09a414f8f12 0x1dbc529822b045a 0x3bdc30084830912)) (q (w 0x188c1cc83c5164e 0x100c2dc81dd0c56 0x143a787950b1e 0xaf20a7c14f0572) (w 0x143c5841f18de 0x302c593422b829e 0xae60a48af7050a 0x53c115878508de)))) (q (q (q (w 0x362c4f28784829f 0xf164d087948457 0x1e5a1e7c527097e 0x11bc1e784f704de) (w 0xa9400d82bd04be 0x143c584430456 0x8ae0a4814f0f22 0x11b400282870909)) (q (w 0x3a436e89e684df 0x35c4f78465164e 0xaf65c5801b08da 0xaf47c981b91fe1) (w 0x13c405d826f0f0a 0x8ac3c3846d119a 0x1842115c149000a 0x32bc3c4426f9596))) (q (q (w 0x129c0a787910456 0x1e1c23582bd8f0a 0x1e2c11587891f72 0xf3e0a78791000a) (w 0x3a542e780070d71 0x1d3c3318c390d3a 0x145fb83cf0f2e 0x1e44115878907c6)) (q (w 0x16643ca43d1829e 0x53c3c8878507a2 0x362c1e8c22b0f12 0x88c47a83108807) (w 0x1a7c31f8bcf1226 0xf8c28182f50d42 0xf3c3cb84030f0e 0x12940a787910e9e))))) (q (q (q (q (w 0x88e1e8822b0f12 0xf441118aa30035 0x105654c87948447 0x1e1c1e787970446) (w 0x2a643cb42238806 0x10762018787079e 0x1cc41f4866b14e1 0x255409d8143061e)) (q (w 0x1e542d982f5058e 0x88c152801b083a 0x1e5c1e884030f0e 0x53c3c8874f079e) (w 0x1e22111c22b0f12 0x25321e7c22b027e 0x8ac3c484a5029e 0x24343c443cf879e))) (q (q (w 0xf460a787910456 0x3cc72083491a2d 0x2fc0618b530f0e 0x1e0413a82770042) (w 0x97c002878b0f1a 0xb441658fbe84eb 0x143c587810ce6 0x9d41f184a90932)) (q (w 0x12a424c84950ada 0x1e44115878907a2 0xa9400d864d029e 0x88c1e787850ca2) (w 0x9d61158789027e 0x1eba152caad048d 0x2fb21a4c0071e62 0xd242808247092a)))) (q (q (q (w 0xf8c326874f113a 0x9d43ca82bd0f22 0x53c11587890446 0x18cc5d78f5a829f) (w 0x53c7a4878684eb 0x1e241118b7b0036 0xf24468414f8456 0x3cc2111c4ff1082)) (q (w 0x3bdc101843909f2 0xc3c384130446 0x88e0a787930e9e 0x1e52115c5030f2d) (w 0x121c43e42bd8bba 0x6c5e3812b0876 0x319c1118507057a 0xcdc4e142bd8826))) (q (q (w 0x1e5c11582bc8693 0x18f4334812a8457 0xbd428380bf0d3e 0x27aa095cc550446) (w 0x8ac3c3812b09a2 0x4ae3cb82230f2a 0x88e3c6878108b9 0x30ba095c12b0f0a)) (q (w 0xb74518422b829e 0x1e441f28b390e62 0x2434289801b09a2 0x1d3c25685dd13d6) (w 0x4ac1158415027e 0x2b542d4412b8f2e 0x194069810a8457 0x2d7c52b830e857b))))))))) (q (q (q (q (q (q (q (q (w 0xe7c00d8ff3058e 0x1e1426689c901a2 0x125431d86570cd2 0x1a8434f879508d2) (w 0x13bc7d2852b0a52 0x1e5c09587890e9e 0x335429788d8879f 0x2ef4410878b0b2e)) (q (w 0x14a425e8bfb0862 0x19c43c286030a56 0xf463c98d8b1df6 0x4ac3c484f70f2d) (w 0x1a842e783d08807 0xf3c3c387970806 0xbd40a7812b0f12 0x4f476943cf8f2e))) (q (q (w 0x2c9c1fa873112e6 0x27d43de8f170c7a 0x1e1c2778bbd05ea 0x1e240a787931b16) (w 0xf5430187970256 0x2a143c543d1879e 0x1d3c4b185f30807 0xc3c18882ab0f2e)) (q (w 0x1a842e786110462 0xf3c28b83d50f2e 0x11a43c38603177a 0x4ac3c4814f0f26) (w 0x1e5c17a83d10f0a 0x1ef45fd8876882b 0xf3c095878905ea 0x1e5c1e88785082a)))) (q (q (q (w 0xf3e09587890292 0x1e2c2948341177d 0xbd461b8aff17f6 0x1e443cb814909ee) (w 0x1e242348787079e 0x2421e8c12b12e6 0x2db469f8093044a 0xfe42c18df08123)) (q (w 0xf3c3c8809107a2 0x1e24234874f0f2e 0x100c0a787930256 0x1e4c23487870122) (w 0x1e5c0958789029e 0x1e2415c83cf0f22 0x2461e787910256 0x1f4455982dd0555))) (q (q (w 0x1d3c59c82510292 0x1e146c5878709de 0x4ac3c4814f0122 0x2461e787910f2e) (w 0x4ae1888dfd0619 0x1e440488c7f0f15 0x278c5e68c268557 0x1b5a15cc0f30ba2)) (q (w 0x2c9452484df05d2 0x196467d8a0714be 0x2bcc5398b8e879f 0x31c5a78a69019a) (w 0x136c3c68781027e 0x2db21e8c09109aa 0x2e6403b44038bce 0x362c3c3409f813e))))) (q (q (q (q (w 0x2cac47b44158f0a 0x1964252838b0ffa 0x169a20ec4db09aa 0xf5c28486d30e36) (w 0x121606b803a885f 0x2292243cd8b1df5 0x253c00d448b87e6 0x34434482c705be)) (q (w 0x38aa249c4c10b7e 0x127c71283710276 0x4947ad84950962 0xeb43c6878101a2) (w 0x140c59c44cd89da 0x135e26b8d8e8a13 0x28e1be84f90145 0x143a135c26b0035))) (q (q (w 0x176413745178932 0x206c00187dc84df 0x3b6409d8d4c8a33 0x1f842e784d1118a) (w 0x3acc65d898114de 0x1d6c61c452d8eb6 0x169e62788428b0b 0x14b439984e9194e)) (q (w 0x3acc2c28cbb1d2a 0x362c001875b0886 0x14ac1e087b28a5b 0x210c0af84f5051e) (w 0x1ddc11881a7017e 0x1bc0798c4d0566 0x52416f8473061e 0x192439980971dce)))) (q (q (q (w 0x69e6c580030886 0xcac50e82370a75 0x241c355806714d6 0x5ec2b485830fc2) (w 0x314c19d83b70b9e 0x113422884d310fe 0x19c451785190006 0x2bf420780f71b16)) (q (w 0x1f9c0d380f309b2 0x19e6c580030a5a 0xa7405f825d05c5 0x21ac04b80f3189a) (w 0xc3ad806705ca 0xd1c24340679b16 0x19e04b867100ce 0x309a04bc347012d))) (q (q (w 0x2c520d3c3410aea 0xf7c1b542df87ea 0x5a400d42e3871e 0xa26144801a82d3) (w 0x6a146c28d0035 0xb5c00d428b8516 0xb7616e801a85af 0x6a147c28f0035)) (q (w 0x9c407242918522 0x386070801a81cb 0x6a141c2830035 0xa8c00d40e381c6) (w 0x5b60b6801a8547 0x6a134c2690035 0x5bc00d42db85b6 0x5ce0b9801a82df)))))) (q (q (q (q (q (w 0x5e20bbc1770035 0x9c405c417984e2 0xcae4b5801a8173 0x6a1a3ca330035) (w 0x226c00d440f946e 0x15a643a801a8a5b 0x6a2c2caf90035 0x2e8c00d45a996d6)) (q (w 0x192e50c801a8b67 0x6a326cad90035 0x2fbc00d415182a2 0x1986440801a8ca3) (w 0x6a35cc9930035 0x34c400d475196e2 0x1d966f5801a8ea7 0x6a3b4cded0035))) (q (q (w 0xef400d479f9b62 0x1eb66f9801a877b 0x6a3dfccbf0035 0x30ac00d47c39cb2) (w 0x21061388f3a902b 0x326242ccb890035 0x236c00d487584e2 0x21f6751801a90ef)) (q (w 0x85a0fdc27103f5 0x1ecc00d421784e2 0x1cbe397801a8f67 0x6a43fc2711b49) (w 0x299400d48819aae 0x22761388e7c9137 0x6a452cbb30035 0x224c00d48a79692)))) (q (q (q (w 0x22a64ed801a9127 0x6a45fcdab0035 0x2a0c00d48c39582 0x23665af801a91a3) (w 0x31ca22ac27108a9 0x311400d427184e2 0x23765b7801a91b7 0x6a46fce890035)) (q (w 0x32dc00d48e996c6 0xf1e1e3801a91e3 0x6a127c24f0035 0x1e9400d45218a42) (w 0x1246248801a8f4b 0x6a23ac4750035 0x74457401b90a6 0x143ed401d803e))) (q (q (w 0x66453d401f8fc6 0x214c0588ab290a7 0x1d6c59c825103a2 0x24c3f548f589de) (w 0x1d7442b86848127 0x1f5c3f6831890af 0x9fe13f83ad092a 0xa3a47fc0ef1875)) (q (w 0xafc04e81fd04d6 0x21467e82ff10d6 0x4f436542bf9a56 0xecc44446cb8e76) (w 0x11cc3bb8856920f 0x9fc42b47778766 0x1a242e2864908e6 0x9fc3bb8e7104fe))))) (q (q (q (q (w 0x9fe0a487d70c92 0x1dde13f825f08a9 0x215e07484f71abd 0xc9c0b783470a89) (w 0x23dc21582c70b56 0x21ca489c4b3106e 0x1a5441989158776 0x34448949238cb2)) (q (w 0x1ddc3b282a30d9e 0x52413f85b10ebe 0x12cc2d847658fae 0x30923bbc7d704fe) (w 0x10ac31b870501aa 0xdb41c78ce109c2 0x3bc7108f3686db 0x248c5eb80d50aa2))) (q (q (w 0x1ed43f6850706da 0x23dc0f887650f0e 0x20cc1dd87770cf2 0x16c432c87d70d2a) (w 0x964365436d84fe 0x1fc41b682e5061e 0x19e416387650292 0x9fc2d886590eee)) (q (w 0x18c0128af486db 0x23fc20586b11d52 0x1b2e06889fb0856 0x1d943c3857d0f6a) (w 0x1fb417386d506da 0x1ddc33c88f703e2 0x1f5c13f85b10cb2 0x2cdc1b4470585d2)))) (q (q (q (w 0x10244fd49139df2 0x19643da87ed0a6a 0x234c79f493583e2 0x33b42eb8d9d014a) (w 0x39bc1578cc10302 0x20cc30385d7126a 0x15f42d687050d2a 0x1ddc33c88f706da)) (q (w 0x16c43da87ed0cb2 0x1d943c387d704fe 0x15140b98856855f 0x5241938d3f0a66) (w 0xdb62d582af0d9e 0x16b613f8ac70b61 0x10ac20580db1405 0x1ed43f6836d084a))) (q (q (w 0x5ec0f885ad0fae 0x1d943c381830fd6 0x221c0b18a7286db 0x16c43da836d0196) (w 0x5f436887d704fe 0x7c43f687650f0e 0x36c4ef40cb8b5a 0x32c14e85510c6e)) (q (w 0x1f5c13f85b10fda 0x32e0f887650f0e 0x32c14d86371b29 0x195c4fa40cb8fae) (w 0x9fc2d880cb0cea 0x16c425982af0d9e 0x1f5a065c7d704fe 0x32c13f85b1106e))))))) (q (q (q (q (q (q (w 0x1d9c2d786d48197 0x1fac34e85e50fe2 0x109c0c081830422 0x195c317865d053e) (w 0x1ddc33c867b0c62 0x9fc2d887b50fda 0x1b3c3b287870fae 0x36e06582e5055e)) (q (w 0x1b521b6c1ed0881 0x15f43bb836d0d96 0x8443f58ba10fe2 0x1ed43af87ed0306) (w 0x1e1c3eb827f0b62 0xc3c11882ad0eca 0x32c17280db058e 0x36e15786cf0292))) (q (q (w 0xa7c1b6c63713f5 0x1f5c13f85b101b6 0x694127894a81b7 0x1e1c301857d10ae) (w 0x8c406d82990eca 0x52406582e5061e 0x1faa212c2af0d9e 0x1fc4055cba10156)) (q (w 0x5243af830f084a 0xabc36787650f0e 0x16c447380cb05ca 0xa5422a87d704fe) (w 0x32e13f80cb01b6 0x15ec301864900d9 0x694699836881b7 0x35e4693878e84ff)))) (q (q (q (w 0x58413d42af8cb2 0x16b60358c02884b 0xc4418982f1088d 0x1b2e3f882550292) (w 0x814382c9a10fe9 0x1b2c151825f0fe2 0x1c12102c1490f0e 0x1fc412f81490166)) (q (w 0x37a059c2050332 0x3a5442f82c7000e 0x24343f840df9106 0xa7c6aa837e8d97) (w 0x21ec34f437f84be 0x198c61c8e95144a 0xf323b2c75f0fee 0x1dde15487871b76))) (q (q (w 0x1ed43f682c906fd 0x371400287eb0306 0xaa43c383cd0eca 0x171406f42c98eee) (w 0x3c5c5988aa51ea2 0xf343af82f51d2a 0xb1c16440df8fee 0xb9c6d480cf04f6)) (q (w 0x1fb407580df119e 0x97c14f80ef0f6a 0xaa43c38183079a 0x151a06fc0050fd6) (w 0xb262dd862b072e 0xf3412f80df0e09 0x1d960698ee081bf 0x1dde06f88630619))))) (q (q (q (q (w 0x58446782e706fd 0x265c39d437f82c6 0x143f58183028a 0x1ed43f6837e8f1f) (w 0x215e00287eb0306 0x268c3fa8c390eed 0x1d7c3c788570fee 0x294c3f8477784be)) (q (w 0x1dde54080df0eee 0x1d7c6248e1b08e1 0x11bc22a447181be 0x19c43bb87871892) (w 0x2794238445584be 0x1ddc3c3447181be 0x115622a87f508e2 0x37c3bb8cb90f0d))) (q (q (w 0xab456589b488e3 0x360c693860f0562 0x19645248a0714be 0x7c6c587ea8eef) (w 0x19ac13486468f1f 0x11a42098df68c8f 0x80610080b090af 0x123e501848f0d61)) (q (w 0x21ee2d78d771bad 0x120e24183990f05 0x1e7a473c90d1045 0x1f7454b479f8eb6) (w 0x41ad49358f62 0x1ec408689350d8e 0x609f87d701e6 0x60c3ed85831e39)))) (q (q (q (w 0x1f5c26c80f318a6 0x398c22840018002 0x10643f246c798a6 0x3dd403787db0566) (w 0x43ec87d701e6 0xae62b782b88833 0x34d436b84b511ed 0xba417384df09ba)) (q (w 0x1f742b683830d8e 0xae43ed80f30f62 0x15be3eb87e10cb2 0x3cc1c186910d8d) (w 0x108a49bc587126b 0x24dc3c2842381e6 0x1f6c3ee87b1079e 0x180c2b786590572))) (q (q (w 0xd0c5f942b98fae 0x4a4295835b071e 0x52414f86d11bca 0x97c48f8e0f0186) (w 0xb9c26884df09ba 0xe0c363879f05d2 0x11cc0d387db0b16 0x420c87d90f0a)) (q (w 0x1f7407982b90fc2 0x196432487d70f62 0x1f6c159801e8003 0x15f404b87848567) (w 0x1f6c00f82b30fc2 0x1f5c00f87db00ce 0x1f842bd8066812f 0x1d6c0d3887d0fb6)))))) (q (q (q (q (q (w 0x1d6c5a88b3880cf 0x1a6a159c7e70fc2 0xa3a15cc66909f2 0x39ec1cf863f1272) (w 0x10661d98889144a 0x3c12239c60b1235 0x3ab4504452b89de 0x974146412b8256)) (q (w 0x1e7e06f8a528adf 0x15f42bb80930fe1 0x86446740938f0e 0x1b7c175487d842a) (w 0x21f430841cf839e 0x1d4a36fc57d0466 0x2e5c3824753866e 0x111e12f87f1088e))) (q (q (w 0xa8c11a80ff03c5 0x1d7c2f285ed088e 0x13f459840ff8fe2 0x18a44e682358f7a) (w 0xfdc11a44fd8d42 0xbd42c884fc846b 0x3fe3f8825501fe 0x192453d88630615)) (q (w 0x1bdc0108a7287ef 0x363455c8b0907ae 0x160c3fa87eb0932 0x1e1c3da87ed0ad2) (w 0x97c1fb44fd892a 0x1444683850f09fa 0xbd409f86a109a2 0x16ec22443f78c52)))) (q (q (q (w 0xfdc3f486270d42 0x133c39d43f785ea 0x112211ac4d1046a 0x1a8411a87e907e6) (w 0x1d7c055423585ea 0x8d41fb40ab8f0e 0x1a46d342358156 0x28c409d873b01b2)) (q (w 0xbd422380b1061e 0x60c68c80ef01d6 0x17942f687eb0126 0x1e1c05582350b9e) (w 0x1fc43da875f01fe 0x1a43cf87f280d3 0x84c44340698fe2 0x226a049c0cf129e))) (q (q (w 0x160427940ab8292 0x84e3da87ed01ff 0x58c31a85d50299 0x53613d827702c2) (w 0x38f211ac6c91055 0x3cc3a6892b1d32 0x3a0a1fbc0d309b2 0x20e434e44479b8e)) (q (w 0x9140418f2a8893 0x13ce0a280b10402 0x1e6227ec4ad1051 0x53c3c9450f9f46) (w 0x17b634580908bab 0xe0c26f8e171bc9 0x1e2c3c885830d8e 0xe4c07981a708fa))))) (q (q (q (q (w 0x2446c186590cf2 0x107c77d87810f1a 0x11f626587308727 0x20cc2e782e5047a) (w 0x27ac3c48091140e 0x2dc593423d890e 0x3ed2265cb6d0806 0x139c5f5843b015a)) (q (w 0x132c5fd87c90372 0x104c3a78bbd0806 0x4ec292440388d2 0x148a265c10913ce) (w 0x1cc2292c3f308d2 0x3a42348d4f0dba 0x2fec2928b268d3b 0x132a292c4f10d3a))) (q (q (w 0x149425b84e703ae 0x75e234841301d2 0x2882265c3d51819 0xf120ebc4f103ae) (w 0x319c3a882a704be 0x28a41fa8843192e 0x1d3c08489e70276 0x2fc5fd84690826)) (q (w 0x132c39842a789e2 0x10e41938a1506c6 0xa9c07484650676 0x1e44234841309e2) (w 0x10ec0eb840317f6 0xa9e234841317f6 0x34ac0428ecf1489 0x52c155868b05ca)))) (q (q (q (w 0xfbc276874f0122 0xcdc50a87310557 0x29543ca8a39064e 0x9240eb87910806) (w 0xf162098469054e 0x132e398813d12e9 0xa604280290059 0x132c76f83ef0556)) (q (w 0x9240eb80bf0292 0xf14153841308d2 0x1cc40a38ede805b 0x33cc25f8327142a) (w 0x1e44153802d0f2a 0xb6234840303ae 0x176422282d50251 0x3cc73781a7079e))) (q (q (w 0xa8410a8b2c828f 0x137c59e82e514be 0x1e4411e847d05aa 0xb1c3c0878d028e) (w 0x69c24380f31cde 0x51e048802d0f0e 0xe0c1728b3d08f9 0x69c3c5856d177a)) (q (w 0x75e048802d0f0e 0x137c64881f11c25 0x3dc1c58d6709ba 0x1e340eb81470686) (w 0xb43c384870f02 0x232a07bc2c70122 0xfe423e41479a22 0x75e24a84d10a52)))))))) (q (q (q (q (q (q (w 0x360c28385af0725 0x1e1c243809101ee 0x75c11e42a7805a 0x19e40a482a70f22) (w 0x121c04880f70cb2 0x227a016c02d0f0e 0x25043578b4d1676 0x16d448c87130e2e)) (q (w 0x243407bc1f10ce6 0x2b1c7be88f70cf2 0x1e043c684ad027e 0xb43c480910cb2) (w 0x1e4453d812a83af 0x16b439881450e9e 0x38dc0f1423d8c92 0x3bdc289817307aa))) (q (q (w 0x18ec31f849510b2 0x7745128b431112 0x1e243a787910b72 0x75c3ca83b3005a) (w 0x4fc1e888c4854f 0x1e52155c02d0f12 0xaac15381d7047a 0x17540168789027e)) (q (w 0x1e147488660805b 0x8f632b81d7805a 0xa9e516879513c6 0x3b320c2c3f90309) (w 0x1e144288493099a 0x3447c442ab805a 0x13b41f685290707 0xe4e01684150f0a)))) (q (q (q (w 0x1e1429480d112bd 0x2a44f343c5805a 0xdc418b86391c42 0xca41a2854d11a6) (w 0x11e41b58369065a 0xfcc1fc8b2712e6 0x1e143c0878d07aa 0x52c4b940a9805a)) (q (w 0x13c41e2c529078a 0x281c2ed83930152 0x105415587950cb2 0xa9c3c8854916da) (w 0x2a60a78793005a 0x23dc1c682ad01ed 0x196441987fd094a 0x2a45a0878881ef))) (q (q (w 0x2a6048802d0f0a 0x2cba153c5c5164d 0x1e121e8c88f1cd2 0xf42201c02d1546) (w 0x2a1c4324445907a 0xabc2228dad0ce6 0x10b439185d90bae 0x87a157c0d7140e)) (q (w 0xabc16387950292 0x1d3c3c68a7b107e 0x1401687850f02 0x17da157c0a90f16) (w 0x14a434b85ab07aa 0x11160eb86570d12 0x175c0c486730631 0x5242228795140e))))) (q (q (q (q (w 0x10543c284f10f1a 0x1e5223ec2c7005a 0x8f64198697047a 0x195c32c81d70f29) (w 0x11161d98444890f 0xf466c185af07a1 0x175c2228795085a 0x8f417484870d26)) (q (w 0x13c4157814908fa 0x1e342f6879715fa 0x1e445c684150f02 0x1e2c002802d0f0a) (w 0x24a43c4423d8152 0x3a0a11ec791047a 0x2a43c5823d0b06 0x1e3407b8090855f))) (q (q (w 0x105601687850f02 0x1e146c584f10f0d 0x116c0d44445805a 0xb942e785630aca) (w 0x14a41fc8833140e 0x111429980910a4e 0x1e246c587870bce 0xabc3ca8603082a)) (q (w 0xb43c2823d0b06 0x2c9a054c0a90f16 0x160c2f28ddd0f36 0x1e146c587870bce) (w 0xe0c05441a9805a 0xabc3ca84150f12 0xb43c2823d0c06 0x8f61f18cea8153)))) (q (q (q (w 0xabe3c88b8d12ad 0x4ec31b899d026d 0x33044478b291212 0x1e3410482f1044e) (w 0x19643fe81f10f02 0x1e1404884a511ee 0x159471f817b005a 0x3e5464842098a66)) (q (w 0x7c410485cf14be 0x135426d88f70ffa 0x1e5425280910cb2 0x2a426887810f1a) (w 0x350a104c02d0f0a 0x3cbc67a85ab070e 0x136c3c88b8d07c6 0x1e040488e8309aa))) (q (q (w 0x19c401687930152 0x10561f18f2e8707 0x1429985cf0705 0x237c15743838412) (w 0xc9c253842b01ba 0x14cc2b1833b0a7e 0xb43c280050706 0x974348829a855f)) (q (w 0x2c9c3c888fb082a 0xabc2d585c50b72 0x15941a6817b0122 0x2a410483830ac6) (w 0x82600287930a66 0x1714593866503ad 0x1ddc6bc8914855f 0x1e3415787950716)))))) (q (q (q (q (w 0x16ac22180a90f02 0xb43c28791171a 0xcec1048091000a 0xabe2998563069a) (w 0x6a43ca81890f2d 0x1e142d582af0b72 0x6261048789005a 0xd9c1f380591d75)) (q (w 0x89c3c88b8d06c6 0x140ca8dd9043a 0x158c19d85651a96 0xc9c01880371dd2) (w 0xb40c4853f0a82 0x21d444441898a66 0xc9c0af88ae8353 0x87606b853f0a82))) (q (q (w 0x8742d587570c19 0x1e043c680d717ae 0x1e445c6802d0f0a 0x2a420187950352) (w 0x82400285330886 0xa9a0d4c1890b9e 0x21dc34486650bea 0x1d3c3df83b303ae)) (q (w 0xa9e0d481890a66 0xabe2f3834d1c9d 0x14fc2a080f9160d 0xd4c11685ab026e) (w 0x2e3472785ff0eee 0x14cc3c0878d0f22 0x1e542e78a5f05ca 0xb434582af000a)))) (q (w 0x2c46408528855f 0xb940a482af0bd2 0x2a4268874f14be 0x6242e782090f12) (w 0x24415387950352 0x313 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7896161296496068599892),(1,139102516093015),(2,2040039),(3,1139542661952872654),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(13,9408668228994487951412),(14,382835106726879237),(15,116556286443604),(19,62871669684270893737582734),(20,66800826311576018872311941),(22,14295564328),(24,14228693133),(25,468401852191678500),(26,1044959372592316565),(29,32039928803546090067722260),(31,5838544903),(39,67),(40,77078356133924825378439330),(42,76472860107361945050554452),(43,954842291477151766),(45,508963937195270151),(46,47831507533831),(48,1139548710608953513),(51,626461739182413515038013423668),(52,140202094755926),(54,9150665986599893147665),(60,4169450606599229218833),(68,15905955972),(69,76473782548159416604680354),(71,113260906021007),(72,11275321384),(73,572015433302425653),(75,9335065928875163566164),(76,7674566190327542120583),(77,139649050722388),(79,62870636630567370907304070),(81,1148544363515281623),(83,2150170652589545835751205056823317),(84,120957554114600),(85,1085491217603772468),(88,103915527094324),(89,1013427571419430965),(90,4868328016147311339566398491066512),(91,8892371094902989766861),(92,12013756469),(93,123709555400909),(94,10134233096),(99,62128917159968),(101,1013427578130604118),(108,2751725573),(109,66528037117969),(111,136903560470614),(112,117107988783156),(113,117107988668468),(114,81923415244853),(122,126455515504777),(123,314474553042897654390150832194),(126,136901614182452),(127,4686017988557764313129),(131,83015275544584),(136,9187491980683735875782),(137,118210050556051),(141,626470506219363905931174084777),(143,262468980880201815603684622340),(146,163847),(148,262474118076930293647676858374),(149,1139543209225240736),(150,1148549861811642583),(152,9372081020809457844379),(156,122060287959187),(160,8389402641),(163,18611443550928946961350890222418149422),(166,18777495633402584228285849862475513862),(167,16711483432),(168,9408924946268010315828),(169,80273342496881),(170,549493036716564530),(174,8302007728900404772999),(178,1315075283132653572),(179,1315079681447600132),(180,95119098552372),(182,92919806599220),(183,11342749748),(185,11611185204),(187,11074052148),(188,774711505958502453),(194,1085491220154384529),(195,572014334193319983),(196,8560329702675863371816),(197,10847144907794660253702),(201,17046528094),(202,95668787273862),(203,126456656355462),(205,8892267504412428337297),(211,69827109380183),(213,9408924972660920205351),(214,101716705206406),(215,68726724976693),(216,62127776235561),(220,1013430327178879111),(221,70427603671345663134802062),(230,572019281996005463),(231,4649056922773817245740),(235,1139548159443533864),(238,139104395600034),(239,77076990962235442539315332),(240,4169459613797343174701),(241,102266259734690),(250,9408839381175101571232),(251,1139547610023633044),(253,4787208281858330549579497157754933),(255,1013428677844246688),(256,7674764372901878702132),(257,1148557008100360354),(258,1013427571419430952),(265,7895778487227327889449),(267,76472860107361944916836405),(269,77077802691065268636467366),(270,1062977070575558709),(271,9335043396581496996000),(273,92365486989352),(277,4169432579004298551318),(282,9372062950879570788405),(286,563012082338611285),(291,9187478468785342161058),(292,8523409190731657134287),(295,855779047694802996),(308,12550823988),(309,12013690932),(311,4686022496006152257583),(312,10000326709),(313,2150190453584585937943940529537028),(314,279806489213159386885031886854),(318,3837206520499544596488),(319,589329282504320495348472946696),(320,68727060791341),(321,103916265185332),(322,8892344072205713907872),(323,69521536662592225671700640),(324,846777896962129972),(325,846777896961998900),(326,828760198978109492),(327,846774597487591476),(328,846777896022474804),(337,12416524340),(338,9187469458837174001826),(341,76473450434699700171243560),(344,68726725271643),(345,7933054809382566363220),(346,69823015378970),(347,57179973910533),(348,140203706245335),(349,1130507421997170850),(350,3556950021),(351,20554842454443647268281085707022854251445881020468),(352,16712081460),(353,124258908332187),(356,1085495067303870628),(359,4649056922774018629678),(363,12685107252),(365,139100906020916),(366,12684992564),(367,8302016734450324480084),(369,4612235519711314026504),(374,139100771729555),(375,8389361717),(377,1148541614467752086),(379,2292184664061653044441381033279504),(382,56629010014249),(385,544992182982221832),(394,80273342496835),(395,32039855016569794759639046),(396,58280290984014),(398,4685936918816468164630),(399,887298196832829572),(400,896305396087570564),(401,950348591616016516),(402,124804368744580),(405,828760199582089268),(407,382851053470777349),(408,1459212463857246212),(412,116561924366468),(419,1022420481855488052),(420,972895731307413637),(421,569520428339964521552167567510),(424,5838905385),(426,594278926303732231058777817224),(427,126457663250566),(428,77077507516135193789915270),(429,218257487446025),(430,262151),(438,8389304371),(440,15053020595190753755202),(442,923326993851793540),(444,1823994135116406790),(445,932334193106534532),(447,38387305779774817938227237),(448,986377388634980484),(450,119860593524899),(454,563017030140936269),(455,68727664648261),(457,8892344074404334207016),(458,140203907670230),(461,8744770122915042140320),(465,1769950940997263366),(473,16980090932),(476,69826572378191),(478,1148557009375010868),(479,10810269458237556883522),(482,8302034753246813552680),(483,9298122884633263546420),(485,119688342092277902438055968),(486,16711622708),(487,314474553079809161884552847426),(488,172884213875445632943427382281201384898606),(500,17114808535),(501,2271892347914856037619194541916176),(504,139653010145313),(507,4685909891718393954325),(509,1148536666665394383),(510,1004372543476129879),(512,131956429430928),(519,1022418281489924148),(520,14757823148216879308818),(522,544997684701659233),(524,1139543211104305204),(526,21104030011616605112655568466843582530),(529,69827377684521),(530,270245117720600596),(534,68727060734029),(535,172883715394664809134959159140970698211394),(544,66523675041828),(547,1139543212446941380),(548,1148555359906267298),(549,1139537163924217958),(553,999917328870793351),(554,1121520016635379765),(558,58280626528322),(568,136903559659573),(569,508966686712733734),(570,132506654711860),(576,539028372989374367974938920555676132778010),(577,9150589484786903531640),(578,32039928803546090067894304),(579,990884285522075688),(581,9335137992517187469517),(582,986406527840714899),(583,67294317479540830730241418920158445572),(584,9298118361792853803060),(587,572010485097603104),(610,6510256208),(612,14462706748440755486726),(615,6510329873),(617,53332421566486),(619,53332153065504),(626,9334989362182397116561),(628,140202833830078),(633,8154397733216836526132),(638,1135043453593067613),(642,9408807865323961450646),(644,1148550410560438434),(647,20771479608897131142536888386907684870),(650,140202632503486),(651,563003286044237856),(652,558512881428783188),(653,5838807047),(655,67103352950386161726840915),(656,70125704383946569150660660),(661,9408852906269715587232),(662,9334881252699649769524),(664,27112816739),(666,172884214057994753363831403212948371882028),(667,1139547610023633084),(669,2576145826152643252826559937527852),(670,11953958580309222031364),(677,9408956492909435781240),(680,3910988990995329368068),(685,10000015447),(686,574474001959604417141375287428),(687,855785096082620477),(688,999887088206897294),(692,140204712886324),(695,828752501322186803),(706,1139531663010857012),(708,130300651741281),(710,138555176222816),(716,8389533793),(721,554003234286264358),(722,572019281996005417),(723,9335133486168512512188),(724,954864281709871120),(726,434193),(728,138552828133500),(729,9408979020801096564788),(730,1639371844329504812),(731,1639378441399271468),(741,139102986543277),(742,1135039063399170220),(750,8389402677),(751,13503521126143398363182),(752,13503584177088541343790),(753,7895855035226115088404),(755,132506655056079),(764,1144046262788341966),(765,1144046262788341934),(766,1080995317645164718),(768,1144045712428351662),(778,110016382146546708460699668),(779,72846599242925462586622168),(786,76775681921134050804179106),(803,1148542163887808564),(805,101165942579252),(806,1080965073155293200),(808,544758000333941088812128059444),(809,8389042212),(816,139104999931956),(822,1017933926738911410),(823,38387305950939093246844969),(838,122106193763040056035655730),(844,1148557008704299215),(850,1751936540138848260),(851,1135039055009685557),(852,1769950938648330244),(853,1787965337157812228),(854,5839142982),(855,1751958533056086060),(856,1823994134176776196),(857,1842008532686258180),(858,138554572144693),(859,20771337580031890126993015319470374932),(860,16712007732),(862,3252517),(864,3350821),(865,3186983),(867,8560329651540451844118),(868,69827377856565),(869,8855400979033330728992),(870,1769972931565568044),(871,139652339761278),(872,1783483730447679532),(873,14499618272979467206722),(874,1819512527466643500),(875,21104030014092484674631916113218715694),(878,1013428677844263057),(879,4464621016579626623017),(881,57180980633668),(883,3252549),(884,3318085),(887,126458065109079),(888,3318087),(889,126458200227942),(890,76473782548131926531915828),(891,14610298737421724516418),(892,26643054691),(893,6509895700),(894,26374619235),(895,46730720731144),(896,3285359),(899,1076422440597127248),(901,80273342496875),(902,756685010740740136),(903,954843394345042004),(904,1134987379439861884),(910,171520924371703915136817448353763143565330),(911,1143994578694602878),(912,131951194325124),(915,963850593599782998),(916,1035908187637710950),(917,1008886589873487968),(918,544992184458616854),(919,1062973771168653364),(921,1139533865389334624),(922,954842291477323784),(923,1148557009375387855),(929,10773281390098171396133),(934,6308945958),(936,7859209280796557885492),(937,990909030103818292),(938,1080990362929848399),(940,140202833731759),(942,1013430876934627488),(944,16712081624),(946,29140413915141),(947,1824004582758588422),(948,139099563622452),(949,6509740040),(950,1139547610023682263),(951,1139547611097366716),(952,1966243),(953,9335137996365679403184),(955,314474553079809162984198832194),(957,140202632265851),(958,12818227222),(959,119860593467525),(961,1117012568181407864),(967,1035945576267448422),(974,1040449725517127830),(975,136905372647510),(976,65289927304959721205997600),(977,136904298913844),(978,959370085729984564),(979,32038674249289998237212676),(980,68726725287996),(981,68726725287989),(982,101166009712692),(983,1121517267924459716),(985,69823103926602493841539094),(987,563012082002927676),(989,9408879927867479441540),(992,567510734566326359),(993,1044951674400350260),(994,8892344075504718643407),(998,1116972980930379896),(1000,1148536114828820640),(1002,999903580948406414),(1007,468430992672546863),(1015,108308875436111),(1022,563017030140862524),(1028,508967238012370989),(1034,139102986248244),(1036,4169432579004164341805),(1038,999917328065257622),(1040,1148544913673674942),(1047,572019281995571222),(1048,46732801212438),(1049,69827377741886),(1050,69825498636373),(1051,8389304380),(1053,69825297276990),(1055,5704745013),(1056,139103723774005),(1057,131956026753228),(1058,56631157776406),(1059,8302025743299115630788),(1060,131401304367238),(1061,5838733332),(1062,572024230469492798),(1063,140203706269907),(1064,139105000104156),(1065,136351857418281),(1066,2576170584953502769928000296812610),(1067,8302025744948517314766),(1068,584376011005927966967048994868),(1069,309519165886873290878721638404),(1070,4161183766),(1071,140204713017564),(1072,50583374045204),(1073,12684009522),(1075,1067469668241768532),(1076,138549270642784),(1077,12819202210),(1078,140204712886460),(1079,136350247354464),(1080,1085491220020134033),(1081,262472306053458114634320543810),(1083,9335043388884110295092),(1084,1842190506357235744),(1085,2535581007852476854415173825634308),(1086,7449518127),(1087,76473708630556739655458869),(1088,1044952223887433780),(1089,140204713017532),(1090,102266461036706),(1091,3557064724),(1092,139104395952316),(1093,139104060145843),(1094,46732801130504),(1095,262470492037476332793191841836),(1096,56630687858729),(1097,959370087072161844),(1098,140202833264782),(1099,9261305965378909757502),(1100,9335043396581027332258),(1102,83023128199221),(1104,9335052421375286984858),(1105,855785095008264245),(1106,1080994216388567092),(1107,8892375571561427796020),(1108,1139534413132218420),(1109,1148557008301629628),(1110,8302007725051375820960),(1112,68727664812085),(1113,127558516768877),(1114,69827377725500),(1115,127558517137613),(1116,8892402627796425637969),(1117,139103724478633),(1118,4026966052),(1119,1085495069048643636),(1120,414377898989232148),(1121,1062973770631782452),(1122,62128917299232),(1123,9999933481),(1124,11073658933),(1125,2271904730338006202848682145497134),(1126,123709555400912),(1127,4161183782),(1128,594281344893407857551300673588),(1130,2150190453584585897409895756611588),(1131,262470492258846274375257702404),(1132,1017926228882333748),(1133,6936804515419081547828),(1134,1139534963693428788),(1135,8892402629997194018868),(1136,12818202662),(1137,68725986951200),(1138,549711271242537766875483488391),(1139,9150665990447714500640),(1140,1130504672546816052),(1141,62128917282833),(1142,81919790981188),(1143,8560307153885360767068),(1144,950360687451996212),(1145,130306959990909),(1146,5172628540036744141727956650852393),(1147,69827377856604),(1148,1148550411634524366),(1149,1139534965237276850),(1150,9371954865036054929461),(1151,2751627271),(1152,8523227183),(1153,69521425955105635693084806),(1154,3556843525),(1155,139104395952180),(1157,50583239565348),(1158,62128917282848),(1159,67625804152854),(1160,1085498367650955437),(1161,572025879132758024),(1163,136904768676053),(1165,62125628530726),(1166,127008022798471),(1167,459414994304696340),(1168,1148475086497046598),(1169,2576175536713659888931101622157374),(1170,62128917102633),(1171,109408991060009),(1173,69825498636358),(1174,3557081110),(1175,15436669071),(1176,10133700616),(1177,508963938873499696),(1178,1044962115666698327),(1181,103365838430368),(1182,10133700628),(1184,277331515939624790701357154348),(1186,5704687652),(1187,50583239688245),(1188,57179973926953),(1191,4026966036),(1194,563012082338537504),(1195,508963939007643716),(1196,495453140528119846),(1197,563009333223923732),(1202,68725651431484),(1203,563003285440069692),(1204,1044959372122628260),(1206,46732801359908),(1207,5704589344),(1208,6510256169),(1209,11275468809),(1211,53329065574417),(1213,855787295642878097),(1214,9999556640),(1218,117658549403664),(1220,3557031941),(1221,1823994135116398598),(1222,47833453740054),(1223,1044959372659425413),(1224,5839044646),(1226,508963935249285137),(1227,62125158744081),(1228,972895731106103391),(1229,563000534983155732),(1231,8389042196),(1232,8389042226),(1233,1024053),(1234,314470623812366244741155962896),(1235,999903581619470359),(1237,140203706269883),(1239,1040453574143393927),(1240,563017031214342189),(1241,311992929939422362203222278210),(1243,1017933376647291026),(1245,572019281996005459),(1246,15570935971),(1247,68010194893611054185111712),(1250,75263823593770421912248452),(1251,68727664713788),(1254,1085498367650930864),(1255,6509994025),(1257,4058752127208035762198),(1260,136904298913976),(1262,508963937195270152),(1263,68725181661204),(1264,138554573168781),(1265,572024230469492830),(1266,136904298897592),(1267,92368640589844),(1269,8389402718),(1271,1013430327178879174),(1274,17114808545),(1275,1148484433017102423),(1276,1085491219751690385),(1277,8389304402),(1278,103366442369169),(1280,495453140528185385),(1281,262463237744544753136515039236),(1283,69827377872990),(1284,1085470876638658720),(1286,8892344072205848141984),(1288,6376087637),(1290,62129386848273),(1293,25390246427791075900964868),(1294,468412297619251205),(1295,69827377668156),(1296,1013431976379195542),(1297,124257968619629),(1298,139105000104124),(1299,4161183751),(1300,8302025743299115614368),(1301,1044962122310688903),(1302,572025879736934494),(1304,140203907317905),(1306,6241558561),(1308,1013428127954141332),(1310,132506654916774),(1311,8276203600957061104902096953032736),(1312,131948576833633),(1313,56630687973398),(1316,4612235519711716900941),(1317,4686017992406793510960),(1318,1148550412103983266),(1319,8855391997672062066729),(1320,1013411083040686242),(1321,16712081592),(1322,9335065929974743187604),(1324,139100905914530),(1327,69827377872958),(1328,9408924967160610390178),(1331,138004548583588),(1333,508963939007627272),(1334,136903627808952),(1335,140204712902846),(1336,102266460979345),(1337,218257487486980),(1338,846777896827879487),(1341,136351858360373),(1342,14647106646730057334788),(1343,15503483004),(1346,140194712707159),(1348,89618654371945),(1349,507923),(1350,69825498669088),(1351,140204712845502),(1353,56630687809558),(1354,127558852305022),(1356,17114833111),(1357,13221855373),(1358,954843394345041941),(1359,66525151658025),(1360,468430992672604201),(1361,8389304373),(1362,140204712763580),(1363,1117015317564457080),(1364,222655533981702),(1366,122609976647877),(1367,76775645027646455489872070),(1368,1067415241476603984),(1369,140202833576112),(1370,1080933736537448515),(1371,62129588469840),(1372,2751725590),(1374,16912310332),(1375,4649056922774018572332),(1377,8389484636),(1379,8389361723),(1380,1117010915222388856),(1381,69827176046639),(1382,9371792762942964875280),(1383,33853833920188962826453008),(1384,68725584339012),(1385,468430990793490473),(1389,68725651152941),(1390,138553499295951),(1391,999917878961684563),(1392,468430992672219143),(1393,9408974517205159870566),(1395,468430992672809039),(1397,1135029716073300092),(1398,9408924972660920287408),(1399,67103316034376716024881184),(1400,9297915684964470005800),(1401,262470492037476332790708486148),(1403,1013430327178862752),(1405,56080931921960),(1406,8523595835),(1407,1148550411634589886),(1408,990910129817288852),(1409,572024229395554336),(1411,108312969494662),(1412,2751725588),(1413,57181114761233),(1414,2751725575),(1415,468396903785209861),(1416,110016861820450415651160108),(1417,990910129816895557),(1421,999917878962077719),(1422,8191322758106854899847),(1423,64987510905223869570031648),(1424,1135044559480275068),(1425,1144011620587798544),(1426,8523726907),(1427,981897982156013608),(1432,981902380337037398),(1433,1148548762098712766),(1434,999917329072046230),(1435,69827377619015),(1436,1148550411030200482),(1438,132503903371409),(1439,999917878961684551),(1441,139104395690171),(1445,53332018831392),(1447,119688342092277903713206338),(1448,1004420928631717972),(1449,1121517267924459668),(1450,120411020517526),(1451,7423673909982550660257605573017646),(1452,1080987069898653895),(1454,68725584339004),(1456,2150170654704944627616123445100548),(1458,999917328870326343),(1459,999917328869679127),(1460,999917878962077875),(1462,126455112474729),(1465,8707908162163903733966),(1466,1121514519011033236),(1468,122602056712224),(1470,9408979020254428250318),(1472,8523395679932774629508),(1473,1148557009375371469),(1474,7674638264415596716172),(1478,136355549347945),(1480,98531291680774055686422596),(1481,56629009989679),(1482,2150190453584585924434242635448324),(1484,7674638256168252850309),(1485,67103426629303556386209934),(1486,136353804124245),(1487,131407076188294),(1488,1148550411634221218),(1490,1144046255204147305),(1491,122602056810576),(1492,124255820685381),(1493,69521204589670402033369222),(1494,8486475169637499846790),(1495,62129319985231),(1496,572019281996005438),(1498,119860593524843),(1499,29140346839060),(1504,132506990731428),(1506,972895731307823254),(1512,7010609527006506008721),(1513,1139540463198052540),(1515,52232909922324),(1516,999917328870719511),(1518,712771),(1520,5704802357),(1521,1135039063399170237),(1522,136353804877944),(1523,137454457340082),(1524,491573),(1525,990910679573217413),(1528,6509994006),(1531,131956831748201),(1532,140204713058524),(1534,1148550411030347951),(1535,1148539962515521686),(1537,3556909064),(1538,123709958095064),(1539,66528037576771),(1543,8892344075504718184593),(1544,8301967182757513920662),(1545,1148555360108077278),(1546,38387859393796452441759781),(1547,5839020054),(1549,1148550411231813822),(1550,1148557009039925461),(1551,1139543212379840724),(1552,8120721449),(1553,2751643668),(1556,4686036006805034360880),(1560,66527634972742),(1561,140203706294462),(1562,1139543211977121961),(1563,17114734799),(1566,4575283464424686731308),(1569,2147647505),(1571,136903694680233),(1572,16711876777),(1573,972895731106570390),(1574,5838807060),(1576,139103322087612),(1578,6510272532),(1579,972894631594926228),(1580,981901280825409620),(1581,1144046262788145329),(1585,999917878962151559),(1587,999917878962176135),(1588,1121518367436087431),(1589,72846340682231216505757705),(1590,10847144909993683369990),(1591,136905372737751),(1592,1139543212446990500),(1595,5838733320),(1597,9150598491986426708088),(1598,1130525566757953671),(1599,572025879736934462),(1603,140203706007647),(1605,1139534415481462938),(1606,10939777126),(1608,314468809833471633322033012780),(1609,16980148387),(1610,1135033558257049705),(1611,1013431976379195590),(1614,4612235519711314026566),(1615,1148541614467514530),(1616,131956831363177),(1617,6308945982),(1618,563017029805056045),(1619,1139534415615606868),(1620,131957436235919),(1621,47834259169287),(1622,1476534280),(1623,7584096348),(1624,68010268644528310065274940),(1625,6912925715),(1626,140200484135007),(1630,74961702850860256048349329),(1633,572019281996038231),(1634,1130525566690705558),(1635,77077802650529023699435670),(1636,1004372544080191591),(1637,572025879535558743),(1639,544994385696464934),(1640,1342316552),(1641,57181517258799),(1642,495453140528414807),(1643,5838635016),(1644,54432000286740),(1645,311992929976338370547801489474),(1647,5838782483),(1650,88255421988844984502124548),(1651,1148555359436914863),(1652,981897982155816976),(1654,2535581007851702181243768159764486),(1655,9408852905719624155286),(1656,508963937866604583),(1658,2515298598550982996049172416266306),(1660,1040455223477985427),(1663,69826370846742),(1665,1013429776952729733),(1666,1022438075987951764),(1668,252559716987521837668862312452),(1669,127555698237603),(1670,468430992672342023),(1671,72240992499850645983035528),(1673,508967238012510256),(1674,1008926177124515936),(1676,495453140527923222),(1677,495453140527947798),(1679,69825901010991),(1680,1139543212446843056),(1681,549710667369995814319500083332),(1684,8560329705974398238855),(1685,1013423728363749521),(1687,9371594577066536017940),(1690,309519165997544756919495245870),(1691,5838979125),(1693,56628405936150),(1694,4058752127208035762239),(1695,140203907670182),(1698,10133602312),(1701,1071984270166999175),(1703,180241),(1704,563003285440184340),(1705,33853944816841031409844268),(1708,117661570228361),(1714,47833453936662),(1715,5839044670),(1717,1139534415213011077),(1718,39037293477908),(1720,544996034964144169),(1724,68726725238869),(1725,57177826205732),(1727,126457663250599),(1728,279808000370424893023302664236),(1729,69827377856572),(1730,116004651442196),(1731,57179973910569),(1732,1351733),(1733,712789),(1734,6912548900),(1736,468427692728123400),(1739,1144032512986611838),(1740,67076786634771),(1741,3557064723),(1742,468400752277233669),(1743,5838807072),(1745,1842020080779714564),(1748,2576128482901506729126833940480006),(1751,140203907670214),(1753,2662693),(1754,14610330271413866733609),(1755,1639378441399410732),(1756,119688268305299409180672066),(1758,46732801286149),(1759,1548341),(1762,29140078370836),(1764,132506990731460),(1766,76775681939149551442723022),(1767,9408839333890665005097),(1769,631422266302677912840251293830),(1770,16912310364),(1774,1148550411634614491),(1775,130304812507261),(1777,8389484629),(1778,2150173131189928839054456693186604),(1779,1135026966690889852),(1780,1035947774888738918),(1786,1139538813594861733),(1787,8117549295912521187534),(1788,631425288912419899384035377314),(1789,1135039055815188585),(1792,572025878663061551),(1796,418881500093194260),(1798,1139538264241963181),(1799,69827377405997),(1800,9298172442926566744188),(1802,140204712886325),(1803,68725852823612),(1804,8302021240249244057760),(1805,1139534413132275874),(1806,140202833838288),(1807,1639371844329447468),(1808,1842018981268070406),(1809,572024230469156911),(1811,1315084628981489668),(1813,224855832674336),(1815,8892375605650314879142),(1816,9150598490336890331256),(1817,1117016417612955768),(1818,1085491220020060320),(1820,9150337241971252297848),(1821,1139543212043870372),(1826,9408970012505484394658),(1827,572024227046481959),(1828,18777455063624665444250617059949461508),(1829,508966138500735024),(1830,140204511453359),(1833,1148557008704381135),(1834,9408956494009484279928),(1835,1008928926910283980),(1839,9335178504570318110880),(1842,631424986754742959875395158166),(1843,4685981958661636546582),(1845,4649056922774018555943),(1850,1148554259522584696),(1853,1139543210030760100),(1856,9335169517714511872120),(1857,1139543212446941352),(1858,9408852906269715611783),(1859,46734747271173),(1861,68725986926624),(1862,131956831232041),(1863,1013413282600812706),(1864,1139548159442853941),(1865,1148557009979424930),(1866,140204712779966),(1867,846773498512949408),(1869,17114833121),(1870,5172608729671458850694393765396642),(1871,46732801286166),(1872,9408979020804318355618),(1874,1148557009375518934),(1875,136352261046392),(1877,9334908281994935025824),(1879,2515298598550982951010975776882732),(1880,1139534415481471191),(1881,1148557008704086178),(1882,2150173131189781296628164591108116),(1883,1139543211641258146),(1884,2751627281),(1886,1315097823993462788),(1887,626470506366942365417469247650),(1888,5704589334),(1889,9150620954450769625110),(1891,139102986657980),(1892,136349106503689),(1896,139104395993307),(1897,67103316034376716024807432),(1900,508967237542346793),(1901,562979093835259945),(1902,4169459613796068098093),(1905,8302034753246746378385),(1906,12684009492),(1907,1139534415480692820),(1911,9261301474976778084557),(1914,69827377242133),(1916,69827377635407),(1918,1148557008704340130),(1919,76472675513805021669228689),(1920,136349106503713),(1921,1139534415078588589),(1923,8191286718314249896081),(1924,1013431976446238880),(1926,1139534964834541732),(1927,1008894833659813908),(1928,9335169515514951745656),(1929,6509895702),(1931,17114554558),(1932,1819512527668027438),(1933,32989308690452),(1934,1044962115666583639),(1936,9408979015306290307234),(1938,6510272553),(1939,51682885386247),(1940,139104395952301),(1942,97926828689896449576599556),(1944,119861063303365),(1945,468418346275315733),(1946,1747442840008957956),(1950,69825095983126),(1952,140195182403647),(1953,140204712779938),(1956,6510272565),(1959,116557896908809),(1961,18777495616066588343973959022728495108),(1963,2039977),(1964,140204713058466),(1965,3911124121526621863942),(1966,1135023662652203101),(1967,9335137989767804338345),(1971,139102583545977),(1974,5704392712),(1975,66525822763049),(1977,6912925734),(1978,6912925737),(1979,8389402704),(1980,71334445664062866655125668),(1981,1139531665762623649),(1982,6510190624),(1984,954842291477151764),(1985,4685968447862754230310),(1986,8892393607403165769904),(1989,74962256316238360481398917),(1990,136904298660003),(1993,1035947775090065607),(1995,172881056005570968120625322872876541460484),(1997,8191322699828443111462),(2000,9408884439714182652111),(2001,2147663877),(2002,1148557008301646014),(2003,311992929939435873002104389698),(2004,8301971678658546483336),(2006,140203907670151),(2008,68010121106633660036661453),(2010,67103352950414751847989380),(2016,1008885488952279121),(2017,1139533859148005463),(2024,139104396042404),(2025,1148557007630540963),(2027,15839592611),(2029,14094196859),(2034,60480119693319),(2035,50583239294995),(2036,50583239565331),(2042,139100570279988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223405f81770b09 0x1994681897313ce 0x13440a481d70a52 0x6a601687850152) (w 0x1e340d4845d0f11 0x6a601687850f02 0x2bc42598ba90855 0xb43c2817701a2)) (q (w 0x49409442098f2a 0x35c70782e905ce 0x1964104885d125a 0x3ec38681a90f2a) (w 0x14cc2a4878d01f2 0x3a4048802d0f0a 0xb41b687848253 0x1bf40aa86d28353))) (q (q (w 0xa74020818b0d8a 0xeec0d481558536 0x10b432c8a5f1c46 0x152405487810f1a) (w 0x1e140c485830f22 0xa3a0c5c091005a 0x2f5c05f81a99bea 0xecc054802d0f0a)) (q (w 0x6a61d981a8854f 0x2fc2148125062d 0x1a541dd82a70352 0x974318863704ce) (w 0x1e140c480a90f1a 0x62c3ca8091005a 0x17141a68b268353 0x23ec0eb8689112e)))) (q (q (q (w 0x62c3ca83b30a66 0x2440d4829b02f6 0x6a431f86608353 0x5520d4c18b0f2a) (w 0xd341dd8b27070e 0x199444b86951c46 0x233c0bd81d7090e 0x62c3ca81a904be)) (q (w 0x152405487810f1a 0x1e140c485830f22 0x228a0aac091005a 0x62e016878514f6) (w 0xcec614805b0475 0x101420484671a6a 0x824191405b8b5e 0x18e412e81310836))) (q (q (w 0x14cc3a7803900b6 0x4cc345802d0f0a 0x5240c5812909a2 0x1b3436d82e50d1e) (w 0x1ddc2d786d10df2 0x1a442b68781000a 0x160c3c887950152 0xb9c174878d0312)) (q (w 0x16e2a4809102aa 0x6a63718ad11921 0xcb4355840b1b31 0x1b4437c805b0352) (w 0x1e5421687770b5e 0x1e442a487810f1a 0x1e140c4856d0b06 0x2a43478691005a))))) (q (q (q (q (w 0x2440aa82e705d2 0xc3c110889880b7 0x4dc0c5805b0766 0x14268874f0292) (w 0x55405482e50252 0xca43768b9080b7 0x34d40f58cf50d9a 0x135426d84151a26)) (q (w 0xb9c02d878907c6 0x2440aa869105d2 0x6242b685830f22 0x1e3400285490f26) (w 0x2a401687850f02 0x414535405b8886 0x128c1948b4b0856 0x1e4c20a8d3519ea))) (q (q (w 0xf8c26a84db029e 0x15c401687850f02 0x1b32094c78b0ba2 0x1c0c308860d03d6) (w 0x1e3443984e107be 0x17442b884430f02 0x1e1450880a882ab 0x4a40aa8189805a)) (q (w 0x4a602d878b0152 0x14bc30685ab0a7d 0x1b8c57383d9064e 0x180c05485970252) (w 0x16c3c585d10ae2 0x27bc0dc83568253 0x53c094415588da 0x1e2c2e88b248253)))) (q (q (q (w 0x9bc67885a28317 0x17442b883e30353 0x17440d441d78f16 0xf7c0c488728353) (w 0x1e043c681a90762 0x75c3c585710886 0x2a402d818b0252 0x62606e88c08253)) (q (w 0x222425382c70766 0x4a43c8802d0f0a 0x148c7778f928317 0x1e220ebc63d08be) (w 0x4a43c8818b0556 0xed419488728317 0x25cc23c836906d6 0xf541f983f9164e))) (q (q (w 0x1e043c68393078a 0x15d422180a909a2 0x4a43c8814f0f26 0xb43c2805b0f16) (w 0x3ccc5a541eb8a0e 0x3d6c4a0832907ba 0x107447b834503e2 0x135426d84a50ffa)) (q (w 0x1e22104c6590aea 0x62c3ca820903d6 0x1e34094814f0f26 0x2a401687850f02) (w 0x168a02dc05b0f16 0x24ca054cacb0416 0x242094c3b103c2 0x362c3c2405b80b6)))))) (q (q (q (q (q (w 0x16e02d8787005a 0x556002837d02a9 0x354c3c58b6d0fbd 0x16ac3c686031b92) (w 0x1b441ad83688317 0x32441748b371df2 0xca429a818b171a 0x18cc2058409064e)) (q (w 0xb5416689df0856 0x256c04886590cf2 0x16c24a87810f1a 0xb43c2814f0f26) (w 0x246016878501a2 0xb43c2878d0631 0x130425c8b27075a 0x16c24a80910f2a))) (q (q (w 0x2460bb828e80b7 0x5942048329077d 0x242c213842b004a 0x88c3c4414f81ae) (w 0xb6016878500b6 0xee21583890075 0x147a02dc8ed051d 0x5962e8862f1992)) (q (w 0x210a0c5c0bf051d 0x130425c8f5b075a 0x299c72f41e1892a 0x3a3c18985c703e6) (w 0x7ae3248a7b1dca 0x12e46958bb503c1 0x21dc12d80410982 0x4dc1188221034a)))) (q (q (q (w 0x3a4016886b061e 0x1a0a020c3b30ee2 0x7ce2e3817314ce 0x13c40f583b30082) (w 0x1bc0858581064e 0x43c09d8771005a 0x21aa020c02d00de 0xc3c1d98c9303e6)) (q (w 0xecc64981f383ba 0x21fc0f54209864e 0x43c09d80410412 0x107c193802d00de) (w 0xecc0f940418c92 0x7ce6c580ca83d7 0x5243ae4209883e 0x3b241b4420b897e))) (q (q (w 0x208c1ea8e310ae2 0xd047198e350a52 0xdcc3f98841101a 0x11bc23484bf06fa) (w 0x3b8a110c1490416 0xc2d6873b09ea 0x82c23484bf0442 0x21143f9420b8292)) (q (w 0x3dd470d802c8443 0xb2111cf8d08e2 0x88c06f82a91eea 0x246a111c20b17ca) (w 0x96e0c187e1149e 0xf0424a8d850221 0x13b40a488cd0a4e 0x96c088c0d708da))))) (q (q (q (q (w 0x251212dc46d0dba 0x96c016426f86fe 0x96e1058c6f0552 0xa9e3a38ec91805) (w 0xc40da80890a8d 0x2747d481bb1732 0x6d61f7808504a6 0x82c283886f054e)) (q (w 0x18404541bb94f6 0x22e12d81ba80c3 0x1d1c1f784e513f9 0x22c4ec87750b5a) (w 0x1faa045c3730446 0x4466c580050222 0xb8452c886b1821 0x13b4233863d1cbe))) (q (q (w 0x6ec0748e9e8377 0x3aaa0ddc02d14f6 0x159c43585f5035a 0x24742c388bb0ac6) (w 0xd3443781bb1c36 0x2f943ba880d0a66 0x141c045801f0222 0x3e408b408b8416)) (q (w 0x29640468c11026a 0x13b41be830f05b2 0x6b61548e1a8223 0x5244fe81b514f5) (w 0x6d47a78734836b 0x1d6c3248277058e 0x22c105825f019e 0x7842d687408377)))) (q (q (q (w 0x221408841e181ae 0x29ec2e3866710d6 0x78410f86890d0a 0x9dc16381b5024a) (w 0x1924105825f0c06 0x6ec06b808b0412 0x6ee2d687448223 0x4ac2dc806114f5)) (q (w 0x13940da406187da 0x44403081bb07de 0x22c324820b06e6 0x2419c8c9280c3) (w 0x5241b9820b00c2 0x22b422c852880c3 0x1a2429f8aaf060e 0x130445b85c51dfa))) (q (q (w 0x23ea045c5330ee2 0x386a05ccc8b0172 0x2e4421808b8116 0x1843b88ca10a66) (w 0x4462c0802d0ada 0x160401682550235 0x37a208dc1110ada 0x9543b9811b1da2)) (q (w 0x15d42b680610222 0x25a088c581005a 0x4462ba81110412 0x46e0018c350fe1) (w 0x4ae2348eb1042d 0x15ec01681110236 0x37a2088c0610b02 0xce208dc783000a))))))) (q (q (q (q (q (q (w 0x111c33287730efe 0x1dd4740868103ba 0x4ac2b68c6f0b72 0x1e0a0dac0610222) (w 0x203429980b90116 0x15b44118b8d0ae2 0x6d43b880610222 0x11b46248bf68117)) (q (w 0x22e0da808b000a 0x1dc400281ad17ed 0x15c4420880c8173 0x22c05c88230fe6) (w 0x3d7c74140b98222 0x46a0dacbe51d02 0x3a0c2bc84c10972 0x294a0ddc56d005a))) (q (q (w 0x6d40dd81e18552 0x44404580b90ada 0x3dd400f408b80c2 0x3cc40fd40b99b16) (w 0x214431d863d0cca 0x329c05c85b91112 0x1fca05cc02d1b16 0x18405c811188aa)) (q (w 0x6d63ba8e1a8173 0x2e40f08f5f17c9 0x4440308d8b194e 0x13c40c282a68173) (w 0x31bc05c80611d02 0x36fc34440b98172 0x3162088c4c10b7e 0xc9c73d41bb9dce)))) (q (q (q (w 0x7020fdc4950856 0x24007815900ea 0xc4c1878a7b10d6 0x14a4607861d0c3e) (w 0x13c40fd8f290d12 0x2514163815f0292 0x2e4324883f01ae 0x18408881bb0412)) (q (w 0x4ac05941118172 0x180c05c81110006 0x18409540b380c2 0x22142e58e968173) (w 0x3b9c3338a7b1662 0x5244318685043e 0x97c32480030172 0x107c059877100c2))) (q (q (w 0x399c40640b9897e 0x85a088c8411046 0x3cc08881fb88de 0x2e4059808b00c2) (w 0x37c4f2411186ee 0x171460e420b8fe6 0xddc0fd81111056 0x44605c820b00c2)) (q (w 0x14a435083d50e0d 0xffc29441fb9caa 0x8bc0e684d10106 0xbec0fd85f91056) (w 0x26440bd8823060e 0x22140da880d0682 0x22c4068f75005a 0x16ac05c820b1082))))) (q (q (q (q (w 0x1a1452c82d90d02 0x18408888430cca 0x2e60598771097e 0x2794237830715ed) (w 0x210c33286850172 0x12fc05980610222 0x276205cc0610256 0x141c43784c11ef6)) (q (w 0x210c0aa886e8223 0x2cc03085070222 0x1db405d88428223 0x3a443f140bb88da) (w 0x2e405d8e810cca 0x4ae05980611086 0x14a409583f5054d 0x44427880bb1d02))) (q (q (w 0x3b1a05dc0b300c2 0x2cc03088430972 0xb1c628883f058e 0xe6c3444111907e) (w 0x13c46df812b8982 0x2ec08881bb0292 0x2f92030c0b900c2 0x24843f381a7035a)) (q (w 0x25c7ba8341005a 0x2e403081110fae 0x18605987710116 0x22e1a0857113b9) (w 0x19c5f285950d71 0x22c3f083bd0fce 0x1da40a587391e9e 0x1f5c04b8f75005a)))) (q (q (q (w 0x15b43e1406780c2 0x17ea045c581005a 0x91409a82c30a66 0xf4c17f825914e2) (w 0x3ec22d8457013e 0x15416f8085057e 0x4ac62c8d4f0e72 0x14b454c84f11dce)) (q (w 0x434085813b017e 0x1f8c3ad802d00de 0x15a02ac3b30f46 0x1543b4813b0296) (w 0xce202ac06100ce 0x1d6c20c81eb02ee 0x5241d984f10256 0x1ce202bc06100ce))) (q (q (w 0x2e6a04bc7e100da 0x21469582bf0ac2 0x316402b809705be 0x3b9c3b4812b005a) (w 0x3a40a488a909e2 0x1e8c3f1808b00aa 0x1841d9875b00ce 0x1841d98f0280ab)) (q (w 0x19e2e2884280af 0xc3c77f80b509ea 0x2f4c3b8805710d6 0x12fc33086650766) (w 0x222403081490ed2 0x15425f80610766 0x13b412481d680ab 0xecc2d340578c7a)))))) (q (q (q (q (q (w 0x13c47da408580c2 0x5740058015070a 0x18f402b80850b7e 0x1841d986610d12) (w 0x1bc7b640579d62 0xfe40168ce9010b 0x5244668769141a 0x1304758805500c2)) (q (w 0x2fc048408b80ae 0x3e4390806f0216 0xb45b4846501d2 0x233463187690782) (w 0x13b403083b30292 0x1304758808b1086 0x147440a405780ae 0x22e02b80610ed2))) (q (q (w 0xb2048c5cf07a5 0x22c3d187471d72 0x27e02a80d100c2 0xdcc013808703c5) (w 0x21e7bc88dc804f 0x199c538802702e6 0x9e1d986830c76 0xa6057802901cd)) (q (w 0xa3c0bb8ac9057d 0x29c413482c50052 0x171c753830f061a 0xfbc29480270cfa) (w 0x107c1d9837d09da 0x27c0a5877500aa 0x19a013c0610f46 0x198434488890cca)))) (q (q (q (w 0x1e8c1d980271d02 0x123c36a402780c2 0x34402a4029809e 0x344020842a813f) (w 0x15424a80270116 0x1a244838066804f 0x9c33086650766 0x2f644f3404180c2)) (q (w 0x52429483ef0782 0x18401386610c7a 0x27c02084ed0116 0x2f941e688a8804f) (w 0x362c3af80610412 0x9e0138055083e 0x1061748e47119d 0x58c0a688d51a19))) (q (q (w 0x9ec31a826104c6 0x256a02ac57904ee 0x3bc3524061894a 0xf4636408b81d6) (w 0x1b0c045892d111a 0x3d7201ecebd0d76 0x97c01e409f895a 0x19453983ca807b)) (q (w 0x2d608781091efa 0x1e205cc16f0059 0x27f439d40798ae6 0x1d7c34485ab00f2) (w 0x1e7c3f880050fd6 0x514188407981be 0x21ac2f180bb94e2 0xb6406780df0ebe))))) (q (q (q (q (w 0x1fa403c82e10766 0x1e7c3654079805a 0x1e424a87e9027e 0xc3203ccf57004e) (w 0x29ec17a88eb130a 0x19240cc886d092a 0x36fc03480270fd2 0x4460e2802c81bf)) (q (w 0x160439488bf0059 0x4ae390856d0aea 0x220a0a6c2c7143d 0x5761d98569074a) (w 0xa320b7c57515a5 0x50400b41ad84d6 0x6ee31f828a836b 0xb20e2cc470059))) (q (q (w 0x3ec408d41cd9eae 0x7ae2c9802c83af 0x200a0e1c1c30059 0xf0431441fb933e) (w 0x36bc2f288f91742 0x273468a42098b06 0x304a105c5e70b06 0x85e27f8fa10c76)) (q (w 0x2e842f282b90415 0x1d8c104420b8ec6 0x5ec4c6421f8416 0x3cc2b185650676) (w 0xa8419d81aa8447 0x88c59982e51ace 0x34520d5c5e501e6 0x81a111c50109f6)))) (q (q (q (w 0xba4711420784a2 0x96e00287ea848b 0x9862b8857b1019 0x98e39d8d8b0e71) (w 0x9ee27c84ff1085 0x53c7ad8ae11d3d 0x230466c81ed175e 0x15ec02780d71216)) (q (w 0xd6c570810a829f 0x102c19486f71eb6 0x109c2158bd7175e 0x1a1a145c57b19b2) (w 0x13b41c242a794ce 0x11a446642ab89ce 0xfac04a8e2a855f 0xce4568838706e2))) (q (q (w 0x1ca418182af0e1e 0xf541d7833b147a 0x1f342c08d8706ce 0x54c390806f18de) (w 0xc9c01683150e16 0xabe283831f02b2 0x4346268ef51919 0xc7c0168f7500de)) (q (w 0xdaa15fc72701e6 0x148c00b83d500d6 0x16ac33a849510e2 0xaac19c84691fae) (w 0x1c8432c831f064e 0xe5c30086208587 0x1c7c16183730b76 0x1ca42ba831f03b2)))))))) (q (q (q (q (q (q (q (w 0xb0e3908c6f0f9a 0x325a162c9bd063d 0xce4209846906b2 0x185a162c4ef058a) (w 0xb0c47b8565092a 0x31c438881590e3e 0xc942a085ab0e42 0xce423482ab160e)) (q (w 0xb12155c31f137a 0xc7c0ac87211a7e 0xabc38842ab8556 0x1c841558591004e) (w 0x1ca41a08a9e8557 0x16442c187cd005a 0xabe19387210b1e 0xaac01382bf0e21))) (q (q (w 0xafc4d188a6857f 0x1c8418f8159160e 0x1c9c0138711055e 0x31ac1b342ab8556) (w 0xcec00b8a9f005a 0xc9439085671616 0xc7c0ac8b07064e 0x145a157c2ab0e56)) (q (w 0x2cdc44742bf9c2e 0x70402c804106ca 0x4ac12a81af05a2 0x12a424c8d83085e) (w 0x15d42c0802d11ee 0xc9c18a870b02a6 0x1964155872b02b2 0xc945838c710e22)))) (q (q (q (w 0xc7c7eb85ab0e42 0xaa468540418ada 0x6be2bc802d0257 0x1043ba80050e52) (w 0x2a24020c56d063e 0x6bc3ba41c1863e 0x15b40208c8d0382 0x4ac18f4041863e)) (q (w 0x1c9a095c7210b1e 0x4ac0168f75122e 0x1439487210b1e 0x1c842c789bd0672) (w 0xb1c02d412b863e 0x12944a384a512ce 0x25c401641af82b6 0xc9439087791c76))) (q (q (w 0xc7c155872b160e 0xc9c38781af0e1e 0xc7c155872b160e 0x1c842c182ae835f) (w 0x70609587cd0082 0x33c14782c70f51 0x1cac05f815b0b56 0xabe583831f0556)) (q (w 0xb0e15584ad0e55 0xb1c1618fdb0cf1 0xc7c0ad8b07051e 0x2c420adc1af0826) (w 0xdc424c865b194a 0x30c06986b30e32 0xcfc1a283dd02b6 0x224454f8d870e4e))))) (q (q (q (q (w 0xabc7eb8591005a 0x1c8405f81c10e52 0xc9c18a870b02a6 0x4ac3e682ab0e56) (w 0x1caa0adc041063e 0xb20e0c2ab0bba 0x164445342a38546 0x1bec016415982b2)) (q (w 0x2c1c39081c102b2 0x56c155872b063e 0x2a6c687860082b3 0x5c1ea82590c4e) (w 0x3f4c03b8b0b1b0e 0x38ec2dc8f67005a 0x1c840ac877914fe 0x74c5838327064a))) (q (q (w 0xc7c0d7804103b2 0x4ac3e682ab0e56 0x4ae0f0802c8083 0xbb20accd8b0a31) (w 0x1404631415b84da 0x7061e18482835f 0x88a0ecc44b0f1d 0xdcc05b41e189e2)) (q (w 0x88e7fa85b2816f 0x354a136c6631d25 0x1dc446842ab8b36 0x29e18d80a6855f) (w 0x2502161c59d1195 0x83c05442c58b36 0x83e2cd887a8153 0x14ea00ec0d50039)))) (q (q (q (w 0xaec0dd42ed8636 0xb20ddc63f0656 0x934016424b8496 0x5a60b4802c849b) (w 0xb211fc23f0059 0x954016425384a6 0xaee2c8802c84ab 0xb217dc5870059)) (q (w 0xaa401642ff8b16 0x95e12b802c8553 0xb2121c2430059 0x6cc01642418482) (w 0x1ce039802c8367 0xb2038c0710059 0x6dc016416d82da 0x6360c6802c836f))) (q (q (w 0xb20c7c18f0059 0x5ac01641918322 0x5c60b8802c82d7 0xb207ec0fd0059) (w 0x6f401641bf837e 0x6560cc8194805b 0x165a0bcc19902f1 0x66403b41bd8332)) (q (w 0x1b6301806c80ef 0x36320ccc59d0e39 0xaec2a2831982be 0x16e429f8dc90e52) (w 0x1c4419280410e42 0x134407b81e08637 0x42c0af818a81ef 0x19bc0378d8d029a)))))) (q (q (q (q (q (w 0x3dc2328b6901d2 0xc5438581df0e3e 0xc6c1ba832102a6 0x23dc38f40f78e52) (w 0x14a4284814d892a 0x2a8c18d418b8b7a 0x16ac30e818a83bf 0x13c40a4815f0a8a)) (q (w 0x10419284771b1a 0x160c39482bb01ee 0x163c387856d0636 0x39451c40f78e42) (w 0x10e4234872a8317 0x1c7c47b8495095a 0x15142d585bd0a12 0x1ca407b8d8d02be))) (q (q (w 0x10419282bb0b06 0x3de191831b0e42 0xc946c6815f0a85 0x65218ac0f70082) (w 0xc942b385630452 0x1ca218fc0f70642 0x150a18ac31f062a 0x104551831f8172)) (q (w 0xc7a195c31b064a 0x2dcc2d580410f56 0xdec192832b0e1e 0xcae18d80f70702) (w 0x1cac0c58aa30e1d 0xc9418a831f0656 0x3de07b831b0082 0xc7a0c5c2250329)))) (q (q (q (w 0x10439083158576 0xc842b1432b864a 0xc9439085e5152a 0x3945ba43398e3e) (w 0x3960ef870f0082 0x77e39082ff0671 0xcac19cc9a30635 0x43c5108a9c8657)) (q (w 0xd4e08684f101d2 0xd6617a8aff1ba5 0x104390806f0629 0xd4e1a98339064a) (w 0x107c05580e70f59 0x1fa073c3390e42 0x61407b83a703a6 0x13c41fc82590142))) (q (q (w 0xd4c09d813d002e 0xce415180770e42 0x27e400b407f81ce 0x1fc3878469027a) (w 0x1caa00bc72106a6 0x151203fc017027e 0x9640a280a10112 0x3dc0da807702ae)) (q (w 0x104390831b0656 0xf5400b872b064a 0xc6c256807f0a26 0x1c9a03bc0170e56) (w 0xa8203fc0771b16 0xedc0a340e79e82 0x3804665892b071a 0x53207bc65909b2))))) (q (q (q (q (w 0xc8c190843f1b5e 0x160c2d5854302ae 0x313439480bf1b92 0x1fc38783151eea) (w 0xc9419c80770e4e 0x10618d87210082 0x1202000c0010fc9 0x48408c80c10d56)) (q (w 0x1cca03bc04f019a 0xf1a08cc443004e 0xaf468441478546 0x3f9a0a6c0450682) (w 0x22c3528109024e 0x65417f4157824a 0x179431d85630ad6 0x3f9c35841b59826))) (q (q (w 0xa8c18541d38ece 0x93412181e284b3 0x93627887d68487 0xc6e2dd83330a8d) (w 0x18aa190c413108d 0xc961f985bb04aa 0x194a195c5810ada 0x20942a1831f02be)) (q (w 0x1fc440580030a66 0x15d42bd85810656 0x15b425e83330642 0x150c06780b88657) (w 0x15fc2b683330a66 0xcac1bb80b71046 0x2e40af888708de 0x2dc411857f0a86)))) (q (q (q (w 0xccc2b6853306ee 0x208a19cc32b08de 0x20341308579064a 0x11bc2b6832b0672) (w 0x95415d862a864b 0x20ac2e784488657 0x1fcc3ba8cc319aa 0x277219cc52f0c76)) (q (w 0xce21a9c7471d92 0xdcc5b9854702d6 0xc84406832506ee 0xcac41184bd0666) (w 0xd8e23783a9073a 0x1ec3a38ec919a1 0xc9468280bf0672 0x208c25e83330642))) (q (q (w 0x11bc1d4839d0656 0x6cc0b58a5080f7 0x1dd403d8545036e 0x11bc1d48333101a) (w 0xff4099407b86c6 0x1dd470e886b1056 0x105c21f80af015a 0x16ec2e480411046)) (q (w 0x2841d5807300e2 0x1fcc0a5825307ea 0x11bc25e83330642 0xfcc2dd832a815b) (w 0x12f403d83aa815f 0x38c41a9407b8666 0xd04192837700f6 0xccc19087f3101a))))))) (q (q (q (q (q (q (w 0x11bc0578823097a 0x20341a0835280f7 0x1ec2e289e1015a 0x1fcc19280af1046) (w 0x203425e83330642 0xc843f98f7508de 0x11bc40684bd0666 0x2b6375853c80f7)) (q (w 0x29d2057c2411709 0x974134829d14e2 0x8b4113856a8367 0xc14050809d1ab2) (w 0x31dc3f9409d8162 0x1bc25e83330642 0x391434f40a188de 0x36242a141b78d42))) (q (q (w 0xccc05082fb063e 0x3cb2050c07b0a66 0x1acc2b386eb0676 0x105c19180390322) (w 0x41406980c3087e 0x97c13c841f017e 0x57c0b887cb0eea 0xe1c17d831f0a86)) (q (w 0x8d201cc5330666 0x16ac23782359c3a 0x1fcc42088290756 0x11bc25e83330642) (w 0x7f40bc425d80f6 0x14cc12e83a90a8a 0xc9403d80a10072 0x7f625e833308de)))) (q (q (q (w 0xbe1d4802f0a89 0xbc1d585ab0469 0x2104414853303fa 0x12f419983210fe6) (w 0x3c02017c07b08de 0xddc01781fd9c62 0x3c02017c46f0142 0x1914478828f013a)) (q (w 0x27609d8775087e 0x4ec09e80990e8d 0x5dc29c80411456 0x231c21f809d082e) (w 0x1fcc1b985c513c2 0x28401c8377016e 0x1ec0178533064a 0x12f4199832108de))) (q (q (w 0x15ac62d8fa88133 0x134409b8053008e 0x3cc356844d0676 0x48c03b409d8102) (w 0x105c04e832280ef 0x10fa04ec13b080a 0x3874435809d118e 0x1fcc3ba837300fa)) (q (w 0x28401c8377016e 0xc8423788d9064a 0x12f41d5802f1186 0xccc03d85330132) (w 0x11bc1bb80a103fa 0x1ab42a7892c805f 0x201cc63301e6 0xc0ec40019b16))))) (q (q (q (q (w 0x210a03dc4431082 0x2fc51c407d896e 0x18d447086a28133 0x60c5008aa10b9e) (w 0x2865d58bc4813b 0xbec2998171131d 0x7665f5889c82e3 0x7f6232892f026d)) (q (w 0xa3211ac3df1879 0x104c050425d8172 0x11c0258bc48143 0x976135825c853b) (w 0x221a182c1eb0c9d 0x3c6a011c0250046 0xed422643218596 0x32746f24323889e))) (q (q (w 0x201410587f8864b 0x15d43fc420b8ffe 0x2a9427c8d148657 0x1d8c759869904da) (w 0x3d0c68a43338e66 0x1cca19cc76302ba 0xf047c243539532 0x1d8c16e850886c7)) (q (w 0x9621b2c8031346 0xdae12a825985ea 0x4ec7d18b0d0d51 0x29342f0830f0e36) (w 0xedc10c826705ca 0x346c14f82a10b9e 0x8660c186030e5a 0x1a7c6e7863d16c9)))) (q (q (q (w 0x864074850305ea 0x1d8c3dc89a306d6 0x200c1b2821f0ff2 0xd9668d87da84cf) (w 0x1240f181690221 0x239459a4169831a 0xbd478b80fb0cd6 0x360068b2115d6)) (q (w 0xd660748aeb06b1 0x27346f3847707f5 0x179417f8aed0572 0x18a21b5c5b104aa) (w 0x22221b9c5eb07f6 0xdd62dc8ebf183e 0xdd21bbc09b1fa1 0xb21bac1dd0b06))) (q (q (w 0x1bd40c68433053a 0x18fc13480410d0a 0x1e94148828901c6 0xa7612a83b30546) (w 0xdf617f818f1c5d 0x217a1bfc3b30d05 0x9b400384f900ce 0x1a6402840679e86)) (q (w 0xe060c1895880a3 0x2c0088015002d 0x2fe41c1c4c10972 0x13b43e243858e6e) (w 0x5e601b81788713 0xe2e15d80b90a8d 0xe362778e851205 0x179457689111bf1)))))) (q (q (q (q (q (w 0xe6e1cf85288727 0x25a21cec14b0035 0x210c2f981e302d6 0x1a7c28a86a10cd6) (w 0x93a1d2c5330ee2 0xcd453343a78296 0x1a6a0bac5c902ea 0xf243a887590376)) (q (w 0x11a464b838d1d0a 0x203a0ddc4ef0826 0x94c18843359eea 0x10ec62b807c8753) (w 0x13a4421407d8ea2 0x268c40743ab9042 0x3a44278cee875f 0xe04150833b0b9e))) (q (q (w 0xede27781831b9e 0x1021dec169037d 0x2e00a80110016 0x95457689cd07da) (w 0x462f28ddd05fe 0x6d42b5805319dd 0x304c31d85e5109e 0x170c313401589de)) (q (w 0x541a6800b07e6 0x2bdc506800a802b 0x11a40a481b583fe 0x6d623481b483ff) (w 0xefe0b585bd1781 0x6fc015819100e9 0x14cc05c83150222 0x5ac2a043c185fe)))) (q (q (q (w 0x7a440c43c38b8e 0xf1e05c802c878b 0x55e75e81570d75 0x18f463e8b9f08bd) (w 0x33ba1e4c69f0d42 0x399409b863d125e 0x3c00b43cb89de 0x80a00bc0130012)) (q (w 0x2a6440143838706 0xbd428183c887a7 0xfae324847707bb 0x55e41f804f02ad) (w 0x26240118a350855 0x327a1f6c0dd02ae 0xfbe00b83ed0546 0xb1c33c82f50ef5))) (q (q (w 0x5e00b8c9e87eb 0xfbc1f543fb8546 0xff616e825887df 0x29aa1ffc5cf0d45) (w 0x1f92201c023120a 0xfac01384159346 0xfbe1f583fb07de 0x55e20180d702ad)) (q (w 0x32846c587e90fe2 0x362c03443fb87de 0xfee1f783fb0c06 0x106e1a085751241) (w 0xfec20ec7db0fae 0x106c06543fb87de 0xfee1f783fb0de6 0x1fa43f687b508b9))))) (q (q (q (q (w 0x10741f7841b9b16 0x3cc656441d87de 0x1d6c1ce82631e9e 0xa8c20e80cb1b16) (w 0x3992131c3ef07f6 0xc8c27143ef81d2 0x16a191c65b089a 0x151c2a083270c86)) (q (w 0x3c03f405b8b56 0x117203fc0130012 0xfee02788031036 0x2a20ec52f1165) (w 0x1dc47a1812d154a 0x10e65518802885f 0x16a222c3b3085d 0x7b433d405b858e))) (q (q (w 0x112609f80c6888f 0x1d6a225c5dd0fc9 0xfcc005407f80fe 0x304c31d83931f42) (w 0x39221c9cddd09de 0x1136027840307c6 0x131a227c2fb04c5 0x9b477e8aa509f2)) (q (w 0x98c136c07f1d66 0x55e2bd815688ab 0x98c0ab826d1049 0xccc21c41579546) (w 0x106c13181570667 0xae410b800a82af 0x134460942178bca 0x129433a850d0cae)))) (q (q (q (w 0xf542d582170b62 0x2bb431189cd1d42 0x9542f282ff043e 0x55e131807f02ae) (w 0x14cc7d082f50749 0x55c0f9801109de 0xa320abc44f04c6 0xdf401a81e304d2)) (q (w 0x1fc29984750172 0x18ec67342b985fe 0x229414843a586fa 0x15042a180350742) (w 0xa8c29982fb0172 0x115e1318157089f 0x179417f89cd042d 0xb1c12c421784aa))) (q (q (w 0xdac2d584a50cf6 0xbfc10f82230c46 0xa8c22b82550bca 0x87e0ab82630c92) (w 0x88e2778e530705 0x55c10f8011089d 0x1154225415784c6 0x39aa10fc1570fb2)) (q (w 0x18bc2858679194a 0xfc6558f27021a 0x30c49682111a12 0x3cc69b87e501a6) (w 0x87c3eb8841123e 0x98c2a4868b04be 0x55c3ec87b10fba 0x87e0ab8415004e))))))))) (q (q (q (q (q (q (q (q (w 0xbe40418241045d 0x98a117c5f3031e 0x2f8a120c21f089e 0x85c12042598742) (w 0x2de40d5421784c6 0x4409d83d50fb2 0xa8c12a815115da 0x90410b87d705fe)) (q (w 0x55c03f8263043e 0x54611a860e8023 0x3a419d8cc50d3d 0xbf469d8dcf05ca) (w 0x6ae6c08eae82af 0x446c58a9901bd 0x134411e8aea842f 0x8d6551880e843f))) (q (q (w 0x119431e833b0139 0x192410f847708c2 0x3a4008857d0d16 0x8d400882171a76) (w 0x12940a7421f842e 0x87c2d887eb0fda 0x20920a7c2171b16 0x53e10b814f1546)) (q (w 0x53e0a783530871 0x85e3248853002d 0x53c0f9814f0022 0x87e1e28abe829f) (w 0x8d6165865d0ff9 0x252454f83d9062d 0xfea120c57d047b 0x40c24242639532)))) (q (q (q (w 0x1b7c0d283db07c2 0x233c49681cf0466 0x3b6c5618fe91406 0x1a2c13184a5046a) (w 0x36f412f857d17c2 0x40e0a783330022 0x354428180e915bd 0x98c06e84771d3e)) (q (w 0x4432481030ffe 0x37c081c011042e 0x16c206fc0111b16 0x37e08180df1546) (w 0xa8468d82e507fd 0x191c0f141038306 0x85e06f8444829f 0x40a096c12d0671))) (q (q (w 0x85c1fd410387de 0x255210bc3fb04da 0x35e2131c217027e 0x27ea136cad11752) (w 0x1fe417cc1831f36 0x98c10b80110afa 0x5dc23b87ba84c7 0x16ac19385330a8a)) (q (w 0x344259895b0856 0x37c03f864904c6 0x83c2234217842e 0xa62be84410052) (w 0x2a107c503042d 0x6da10bcf090a56 0xd1c01a41b785ea 0x203c037830284c7))))) (q (q (q (q (w 0xbd46a283ca8667 0x4410780d100de 0xd4e134866c8673 0xdae3a482f5074d) (w 0x10240748b650481 0x2b0c120cfe7080a 0x12cc4fd88ff0216 0x1bc06d836b01a2)) (q (w 0x4427781b709de 0x37c10783390446 0x524107422380fe 0x25c43ff420f8446) (w 0xbe2111c20f0022 0x3db43a242f98b02 0x202c0db82f5074e 0x9c037882505f2))) (q (q (w 0x1fc107822309de 0x106c06fc0df0022 0x249206fc0df03e6 0x1f6423b820f967e) (w 0x88c03780bc8447 0x1f843ec8b510c92 0x2f634580df0022 0x22c08086bb19c9)) (q (w 0x5c05e4223961e 0xbe6008864910a6 0x29c429484f3061d 0x19a4335809705be) (w 0x19240a489f505ea 0x2f4277857d00fe 0x37c00887e105f2 0x1f647a487d6812f)))) (q (q (q (w 0x131a05ec09701be 0x15a417a8e570a2a 0x37c05e87e502ba 0x143c0ce8cde817b) (w 0x4fc079805d021a 0x1f843d887dd0022 0x2f404b87d90fae 0x176008844101be)) (q (w 0xa8414f8265039d 0x2f40cf876a817b 0x3cc02e8233046e 0x1f843ee868b0fb2) (w 0x37c04b87d70022 0x57601387e480bb 0xc8a0cec0df00ba 0x1aa44b286790e06))) (q (q (w 0xb7e4d1819c833f 0xbe60318d9d19ad 0x38740db839f11b1 0xd941ea83ab0a66) (w 0x13dc61985cf0c22 0x3cc16f857d00fe 0x443f080970fae 0xb7e172805d01be)) (q (w 0x16bc0c1871b16ad 0xed402286a9038e 0x328c54585510542 0x1a2c17c82df1ace) (w 0x6742be87b10fba 0x1f5c07980110fc2 0x2b1a16fc0df012e 0x73c27b8cbd092a)))))) (q (q (q (q (q (w 0x293c11b82330c92 0x1f8404b819d05be 0x37c34580110fba 0x33466b405d80ba) (w 0x8dc02e855100c6 0x1f5c3ee80f305be 0x4406f87e1012e 0x18e4b8801080bb)) (q (w 0x18c04bcf591005 0x19ea031c05d00fe 0x37e25289671c3e 0x362c0348a8f07f5) (w 0x676172805d0c06 0x280c03785810349 0x97c11a8fe91db6 0x12946ea804f1b7a))) (q (q (w 0x1d0c01942df8ce2 0x1c4c38c86af0d82 0x37c4b286310cba 0x19c42528dd50cf2) (w 0x129430a80608067 0x184064848e80c3 0x59c35f86c10e32 0x37540278e6b0342)) (q (w 0xcc1568671094a 0x28746ce842a8067 0x18416f803280c3 0x74c3704033894a) (w 0x7bc0d0818105d6 0x1294030804f0cf6 0xcc16a81c70392 0x160400840338b02)))) (q (q (q (w 0x180c34580328193 0xce0ce801100ba 0x25e02e807f012d 0x1fa406fc68b04cd) (w 0x19c40648d8b02cf 0xce02e8033012e 0x4204bc031040d 0x4ec43c419d8666)) (q (w 0x16d429487190e2a 0x180c33c8677092a 0x25a0d0c3f3070e 0x25e2e188d902e6) (w 0xb1c128830b10a6 0x18ec00886490342 0x1a7c334800b0cae 0x13bc03f8a611836))) (q (q (w 0x1746c5860300d2 0x1a842f2819d0343 0x180c0348fa509de 0xb9402e80331b16) (w 0x71e2778a60833b 0xcc0ce81e503e6 0xce02e807f05ca 0x173c19d80e9198d)) (q (w 0x60c1c08ad30542 0x67457186a0833b 0x17428181c994de 0x3fa450141d38022) (w 0x375402788cf046a 0x2a0f9c671094a 0x17ac31d8669012e 0x2ce41fa86a10d3e))))) (q (q (q (q (w 0x1840f9805d00fe 0x1a2c0ce820b094a 0x74c008805d0c06 0x62a030c5030066) (w 0x18204bcd3f1f5a 0x174301806905ea 0x7c433a40619b16 0x1fc59c418b8cf2)) (q (w 0x1a4281819d80ba 0x1840f2805d0c06 0x7940d040619b16 0x13bc03f81c70392) (w 0x446c5860300d2 0x18401982f500ba 0xfac03440338192 0x18602e86031b16))) (q (q (w 0x8d40f9820d039d 0x2b6c3388dd51b7a 0x22e400540c9894a 0x67426884f90a1a) (w 0x8c42c185e708ea 0x1a425280610bca 0xcc031868b0192 0x362c02e86030022)) (q (w 0x362c031867102ce 0x186008858100ba 0xb9416e8869061d 0xcc11883b702ae) (w 0x13bc1c28b390a0e 0x362c02e860300d2 0x18e008806100fe 0x7442f28ddd0029)))) (q (q (q (w 0x203c2bb8062802b 0x13bc1c28b39002a 0x180c008807f00d2 0x362c019823100ba) (w 0xbd40d0403380c2 0xcc03f8b3903ca 0x174301806909de 0x2ce2019c0611b16)) (q (w 0x55a00ac4ef002a 0x1ce2030c68b16a2 0x86411189771462 0x1a2c159806105ba) (w 0x1743d8860300fe 0x440c180330aee 0x346c17a8cb480c7 0x18c3eb80f30e9a))) (q (q (w 0x443ed85770306 0x1a82031c0330fb2 0x17940088097812e 0x326031850300ba) (w 0x82204bc5e5012d 0x32402e806300fe 0xb94128830a80c7 0xedc15988f505ba)) (q (w 0x180c345864900c2 0xcc3ed857700ba 0x39c1b240618022 0x1843eb80f30e9a) (w 0x443ed85770306 0x822008c03300c6 0x1740088ba1002a 0x1df2008c07f00c6))))))) (q (q (q (q (q (q (w 0x104c1e4846101d2 0x24c459a40158022 0x1c82019c33b06be 0x2a030c07100e6) (w 0x1cdc10180638976 0x14c23340719706 0x3e402040739afe 0x24007804080ff)) (q (w 0x3e7a180098026 0x92c11f82f51d39 0x12c1e340138012 0xf1a064c3571afe) (w 0x3242338073008e 0x344c200809080e7 0x11c1e3823104a6 0xd3c2338053009a))) (q (q (w 0xa8c65080110826 0x13600481ba808f 0x1ac3a4814506a9 0x24bc1ab83690096) (w 0x328440183e30676 0x119c0748bf08097 0x4420988030096 0x12e4d1801316fa)) (q (w 0x12c029c6a70ffd 0x3e9c486404b96fa 0x206c09f80c7118a 0x13c34584431006) (w 0x268c025800f075a 0x12e025800f00a6 0x4402584690029 0x12e070825c802b)))) (q (q (q (w 0xb42d5802b1f15 0x1a8c2e782290c1a 0xa44474840f0162 0x3e439080e302da) (w 0x4c064807308ce 0x4465084130c92 0x4e00482f50546 0xcec3a88b1312ad)) (q (w 0x3934058402b8012 0x38c0b6865111d2 0xac23380f90e42 0xf8c009804715ba) (w 0x11140268ca10826 0x2400a80110546 0xf9c325873c8057 0x44151804d0026))) (q (q (w 0x1d4c39040138012 0x12c009845315ba 0x111402684130056 0x4e00880150546) (w 0x94c0a2855f057d 0x238c3a283b11366 0x4fc0a089eb1efa 0x204c3ff882505ea)) (q (w 0x13434584430026 0x4402782a3088a 0x289c2264013802a 0x14200aca8b119e) (w 0x5ec10d402b8012 0x3a442e892d05ca 0x104c2f8834d08ce 0x87c5f440478022))))) (q (q (q (q (w 0x1a8c2e78611041a 0x24ca028c2f50d16 0x126c4d982cf041a 0x33c48688c5129e) (w 0x19a44218387027e 0x110c1f1801500a2 0x15240238a410d16 0xac02786a70026)) (q (w 0x200a023c0110026 0x4c01580471346 0x268c6fd40478022 0x4400980470056) (w 0x440b887ba808f 0x11c00984690012 0x1fbc4d940478022 0x11ec24a84ab1602))) (q (q (w 0x124409f88c50a26 0x4434584431036 0xf8c7bb83e3009e 0x4c4d7802b008e) (w 0xc22028c0110826 0x94c0a2822f0162 0x14e00482f50546 0x1ac09e83e71da5)) (q (w 0x4420980510e7a 0x146009804700a6 0x1d143ff81411049 0x4c015805300a2) (w 0x1f2028c0470022 0x11a47428c970492 0x34a2029c0090826 0x9ac0ef80738322)))) (q (q (q (w 0x150c798866917ce 0x5c405c85331f42 0x11c02980510ada 0x44209868b0026) (w 0x341ac8bf08027 0x195c45880110d16 0x4403882f50d3e 0x1c406f80090026)) (q (w 0x3600480110026 0x4c12a83fd1671 0x262a006c009001a 0x177464a404786f2) (w 0x4c008832b00e2 0x1482028c00d0012 0x2ce415183dd05ba 0x4c00880510172))) (q (q (w 0x36004800d0ada 0xe944d583bf03c5 0x2400680130bca 0x11d40c7814e801b) (w 0x1460048d3f0a66 0x19ac12182bb06e5 0x104c1c685eb0d36 0xe4a029c00908d2)) (q (w 0x34029800905fe 0x272006c0110026 0x1fe43318d3b16ce 0x3c5be40139006) (w 0x34ec5b38924801f 0x4c007880f104a 0x342c080110826 0x4fc577400f9346)))))) (q (q (q (q (q (w 0x442c0841307c6 0xac4124013801a 0x4e008800f0026 0x3c009802b1005) (w 0xeba007c9a30022 0x44038800d02ae 0x25c00685810012 0x73a007c00f001a)) (q (w 0x54c00c885b0456 0x286a009c0e901f2 0xcc0758a9f01b2 0x2bbc55c8d91161a) (w 0x1bc0088413083e 0x1604027813f001a 0x23640a74053801a 0x20c798800b0a66))) (q (q (w 0x119c09b8505125e 0x4b203ec0090826 0x3c00880710056 0x2a7a015c00900a6) (w 0xf7c019808b1e6a 0x107c577810d01b2 0x1ffc03787b90826 0x44015858101be)) (q (w 0x1f2019c053001a 0x79c11980bd01d2 0x60c6c683030cd2 0x1fec34587f90206) (w 0x1cf4037814505ea 0x160406f87ff01b6 0x44007802b001a 0x122403e407180a6)))) (q (q (q (w 0x1d4454f83271602 0xbd423381330676 0x1ffc06d873d028a 0x1c44d7858101be) (w 0x14c006802b001e 0x3e00480110826 0x19ec0098a0308e5 0x48c0908ac70502)) (q (w 0x3a408580c1019a 0xcc03889af001e 0x160403780df0ffe 0x104c345802b1006) (w 0x1ee43fd800d0022 0x264085400f80a6 0x3454f806f064e 0x325c19d82f301d2))) (q (q (w 0x362818011001e 0x1f9a007cf311601 0x389c6cd4013894e 0x745a786bd06b6) (w 0xf5c1b0811e803b 0x30c401e402b8a22 0x11944a7833b003a 0x3a45a58be109a2)) (q (w 0x35c08780651062 0x740c9802a803b 0x3d6c1eb8512803b 0x2d2c00e881f0026) (w 0x11dc087806500be 0x141c0068649019e 0x1ec406780b4803b 0x3400e87e70fba))))) (q (q (q (q (w 0xb9c2e88014803b 0x4fc00e402b964a 0x81c0188546803b 0x80a018c5bd02d6) (w 0x6aa019c0090a06 0x18fc34340539012 0x1f645b800a80e3 0x241018b830a95)) (q (w 0x24605b87828117 0x217c10185c504f5 0x26607c80e4812f 0x2fac44e82710141) (w 0x276209846b16a6 0x1eba050c2fb0a81 0x36e24a8009054a 0xe1c00540df813e))) (q (q (w 0x2462f3809081cb 0x14cc2c185b90439 0x40e25387e281cf 0x18ec63881790a7d) (w 0x47e2c785b910a2 0x383204ec0050139 0x1704340858f0c76 0xe24005412d823e)) (q (w 0x10ea0a7c48b1d62 0x50c621415383b2 0x59e154865482af 0x4ae24a812d0255) (w 0x151a0b5c46b013d 0x16ec6e683971192 0x1f642c781e10a02 0x4ac345800502d6)))) (q (q (q (w 0x1f620b5c76108d6 0x12cc2c6416d813e 0x91c095816d013e 0x27e004849502d6) (w 0x3242095c57106d1 0x33c255849b1b8a 0x1f7417e8925067e 0x129c00f87e10f62)) (q (w 0x27e0e6809f01b6 0x1fec0b5c18304dd 0x143fc87d90f72 0x27e06d809f039a) (w 0x109206dc2a90389 0x1ac17b416d85a2 0x2404b417986d2 0x4b404e84950026))) (q (q (w 0x27c06f81cd092a 0x27425987d88027 0x4c40280330b1a 0x2d2009c495013e) (w 0x33c09f87cb102e 0x25e178830e8067 0x200204ec0250661 0x19a019c0130066)) (q (w 0x1254019882b0116 0x200408180090026 0x5c402040338026 0x13f2033c413135e) (w 0x4e00988010066 0x1194691886f137d 0x2fac21d815304e2 0x11a42098507092a)))))))) (q (q (q (q (q (q (w 0x9c41484b30fc6 0x215a019c0090026 0x1254045c4e709da 0x9c41484b30fc6) (w 0xada019c0130066 0x11b4602409f865a 0x13c40098033092a 0x4fc48680138026)) (q (w 0x3482019c8011046 0x4fc28983d50576 0x20a206fc2550026 0x200412f80df1342) (w 0xb4436840338066 0xca06fca730596 0x33c400813f1612 0x102419482c48067))) (q (q (w 0x40e213842b0cea 0x20a2096c04506d1 0xce01980271346 0x4940758da91289) (w 0x35c4cd82cb1d3e 0x63e00481e282a7 0x2c20c9c00910d5 0x2450440b18012)) (q (w 0x68600489fc833b 0x1f420ddc00914b1 0x241bd41c58012 0x7260048bd0838f) (w 0x3c820e8c0090ea1 0x2475b41d38012 0x77e0048b8083b3 0x2ce20f1c0091389)))) (q (q (q (w 0x240ee41f18012 0x7ce004862483bb 0x192a101c0090a11 0x2400d42078012) (w 0x2ae00480aa8037 0x802104c00909e5 0x240fa42018012 0x2ee00480ba83eb)) (q (w 0xef20d9c0090365 0x241ba420b8012 0x86e004829c8433 0x5a210ec0090739) (w 0x240db41698012 0x12fc045814e8013 0x174476c414f88d2 0x2d540038df6836f))) (q (q (w 0x6da114c4131896 0x73401941b78472 0x8d665787e0845f 0x2a60bf80a90349) (w 0x5fe23589710469 0x4ae09583451eb5 0x1bc095833f1291 0x143fc87fb01ae)) (q (w 0x4ae236846b0fb2 0x1fec3dc84431d69 0x109a11cc7d901ae 0xf641ef82391376) (w 0x11ac3ec87f901ae 0x1ffc0028e8d0256 0x1bea095c17f08da 0x20143f3817f81ae))))) (q (q (q (q (w 0x11ac009822f0256 0x17f2095c03308da 0xbd45ff86a10a0a 0x26841e942398a06) (w 0x8bc4e7824384be 0x4ae019846d0256 0x91e09580db0065 0x2ab409c81af038d)) (q (w 0xd2421e8b53000e 0x8a4074810b017e 0x3d6a003c41300de 0x143426d813991fe) (w 0xf8c40388110fb6 0xa7c074820e838f 0x71c5d3825f0306 0x8d406b800507c6))) (q (q (w 0x1e54c8007038f 0x60c14f80e90451 0x14405820f84be 0x8a40bf87e08453) (w 0x249c5e24007800e 0x1344634809882ff 0x42c05f83490a1a 0xf8c037817f01d2)) (q (w 0x141ee81c68133 0x1d9406f40998132 0x97c4a78d1f1a76 0x1f1c002880b01bf) (w 0xf720bfc0cf1026 0x20940bf8827000a 0x4c12380070132 0x1fe2003c12b0066)))) (q (q (q (w 0x78a04cc005041e 0x29546b584bf0116 0x1632045c4130132 0x2a045c08b1346) (w 0x4ac0454099897a 0x22e1238033000e 0x1fe4402816b0fb1 0x140bfc7b90ff6)) (q (w 0x91c0458057038f 0x78e019812b000e 0x201c40881530fb5 0x5241a54153809e) (w 0x60c14f80e909e2 0x554002815304be 0x4c0e381e30b1a 0xcc12380070256))) (q (q (w 0x1c121808b8116 0x27641808216800f 0x1405184ef0792 0xcc095808b000e) (w 0x1dbc1638188800f 0x6fc07a81108117 0x37e02780de8147 0x3d6019858f000d)) (q (w 0x4ae002808b0fb5 0x50c1638b3d0e7d 0x4ac4078b091336 0x143ed80d703e6) (w 0xe6472b813681af 0x6ec183811f045a 0x1dbc315862305c2 0x219c3f281f303ba)))))) (q (q (q (q (w 0x294c48b8603000a 0x4ae027816a823f 0x54e2ce859f0aa9 0x54c095808b1059) (w 0x3a42bc8507023e 0x35c0c1825f053e 0x1f9a045c91714a6 0x40a06fc7dd01be)) (q (w 0x4ac32c836f0396 0x2cf4697411f809e 0x47c0f988c1058e 0x180c002808b01be) (w 0x33c48b8a5301ae 0x1c117801301ea 0x31bc0bf40138066 0x4c2c78917000a))) (q (q (w 0x4e11780070066 0x18ec334807d0c55 0x30dc1f482510b7a 0x1c009858f0406) (w 0x33c61140078066 0x368c0b186528027 0x128425a83710026 0x75c01787828027)) (q (w 0x1c7a487f28067 0x1f641480271002 0x22e17a802f0755 0x28203ec9a300f9) (w 0x35e2d580a18a66 0x281a017c02f0509 0x92c2e640df8586 0x73207ac1110a82)))) (q (q (q (w 0x1f409f80cf1612 0x1cf415483a8823f 0x34dc09d813d05ca 0x143fc8f751096) (w 0x1c08f87e9019e 0x1aac51f400780fa 0x31c07880ed1b46 0x141c013858c818f)) (q (w 0x1e4d1807d000e 0x1f62e88d3d18fd 0x269a03cc0790fe9 0x23f43f340ed9952) (w 0x47e26c831c81e3 0x155a056cda30159 0xba43d3412b842a 0x1aac096829e82a7))) (q (q (w 0xba43688a7306b6 0x97c01583e3002a 0xac0a9412d809e 0x63a015c0150806) (w 0x56c0a281370106 0x2c2c033874501f2 0xf0c1938aad0326 0x1fc417d85330a86)) (w 0x57c520802b1016 0x107 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9298122900026627661911),(1,139102516093015),(2,2040039),(3,983093),(4,140203236507820),(5,14631420108),(6,17114521721),(7,8117549295362765340820),(8,17114497145),(9,309517049787051110160851705897),(10,34155991786301098239107112),(11,140202833797304),(13,1148519070787838004),(14,7933054781343073214504),(15,116556286443604),(17,4630945797),(19,2072801),(20,1393961290351249284240721018753697148932603908),(21,21103786607845476284489111099117207589),(22,6789194543930004275240),(23,8892344070555909226616),(24,8892375595202404261928),(25,614086269606641737561583583334),(26,1044959372592316565),(28,56631493320757),(29,32039928803547739469381652),(30,3763518633292515835908),(31,5838544903),(32,9798992004),(35,222655534071814),(37,959367885565100072),(38,77077507516134644235305012),(39,67),(40,9408924972109753909288),(41,168798831569548518877554306631985181179950),(42,2292174759633242354063866572644372),(43,139103322177751),(45,70123748560647611488903220),(46,140203840405625),(48,1080944184649654312),(49,1139532216055480524),(51,8523395679382884466728),(52,140202094755926),(54,1116954836974510097),(56,1139540462862303411),(57,8560329705974397984808),(59,2576145826152384944343239845126150),(60,136903559970902),(61,1139477233024032821),(62,38388006967746843095261254),(63,118207634522244),(65,2821370974079639439644601438135815739457994789),(66,5704589329),(67,5132034005734546391235706762854452),(68,15905955972),(69,77077876478043214017372280),(71,113260906021007),(72,74962293187201911955824760),(73,572015433302425653),(75,103365905604768),(76,1013431426824708302),(77,139649050722388),(78,1459212463857246245),(79,57180309553157),(80,129757875568680),(81,70126183868681498664402984),(83,262472003489934794403223273493),(84,4685941425711475925000),(85,132506252148788),(86,257517825407304008006115590148),(87,7674633752568625463336),(88,12685000756),(89,139104395993141),(90,4685950429613470777364),(91,1085494518420775117),(92,11073388584),(93,104466088394897),(94,4649056913427028819990),(99,279806488991775929553597423620),(100,69520835582717038608941096),(101,1013427578130604118),(107,127004599754792),(108,2751725573),(109,16711876648),(111,21104030011615395817869537819633401902),(112,117107988783156),(113,117107988668468),(114,14631419981),(115,1139543212378726453),(118,72544367756494956485935127),(120,9371954912317672185909),(122,5111761501465114314171957814296616),(123,314474553042897657139131244610),(126,136901613223976),(127,4686017988557764313129),(129,2535603291679361968748514955853844),(131,83015275544584),(136,8560118009300698333224),(137,118210050556051),(140,139096341872727),(141,981897982155620454),(143,572013784035155990),(146,163847),(148,4169459613798350053421),(149,4095645615356193062959),(150,172882219891470141722534798123968164413444),(152,9372081020809457844379),(156,3911124121526622035988),(160,8389402641),(163,9298122851647712821288),(166,1764745442952505436583216841670674),(167,1139543211977138389),(168,2515298598550982955504679128514604),(171,6509723665),(172,68177841971287),(174,123709286219860),(178,65289926931160952604516435),(179,136904768684072),(180,574460400068223072287630721064),(182,562979093499682836),(183,544992184458788905),(184,127007888285736),(185,11611185204),(186,138002468020357),(187,11074052148),(188,2292184664061653044447978908401704),(194,1085491220154384529),(195,572014334193319983),(197,68727664771117),(198,96218475716648),(199,12483674284),(200,127004801294376),(201,1564844),(202,95668719894569),(203,126456656355462),(204,20937612838342158098752097203698122770),(205,8892267504412428337297),(206,132503769120928),(207,171523084062926254110415611864433310089220),(208,12617973905),(211,69827109380183),(212,4685981958661636489263),(213,168798831447851581446187846678836261797932),(214,828752501322965044),(215,118761685901447),(216,62127776235561),(217,56826302729939000286937110),(218,1085491219684565152),(219,4685981958111477702673),(220,1013430327178879111),(222,1117024664621465641),(223,8560118009300832780328),(224,1117015317967151224),(225,8560118003803140194344),(226,140202162454688),(228,855787295777161361),(230,2039848),(231,4649056922773817245740),(232,959376132037197876),(233,1148557008704381141),(236,139104395952302),(238,16980517041),(239,1040453574210543748),(240,122609976574048),(245,16712015912),(248,140203907596460),(249,9372031484513433936057),(250,1148539963522351264),(251,1139547610023633044),(253,1135030257842561044),(254,69521425955105634350530710),(255,132506252402901),(256,936860885363859508),(258,1013427571419430952),(259,12349218868),(260,995409879542931508),(261,574460400068223070638363279400),(265,7895778487227327889449),(268,139104396042452),(269,76473450389659852183339048),(270,1148541612386820148),(271,311995045965498104521129697326),(272,9150548896857805537302),(273,31434506514407811365134357),(277,4169432579004298551318),(284,9408920467960707154070),(286,20106865611006788937035364184996593670),(287,11879702568),(288,2475675379979316786792205205526415864821350406),(290,69827176570927),(292,8523409190731657134287),(293,11879686184),(294,1013432525932642388),(295,855779047694802996),(297,11879456808),(298,16174686248),(299,132503030603816),(300,1135039063399112893),(301,136903559790678),(304,136354877808745),(305,70125519803913641005326388),(308,12550823988),(309,12013690932),(310,1017903684128563285),(313,2150190453584585937943940529537028),(314,279806489213159386885031886854),(318,3837206520499544596488),(319,589329282504320495348472946696),(320,68727060791341),(321,103916265185332),(323,69521536662592225671700640),(324,846777896962129972),(325,2454451368531065294199149744898068),(326,828760198978109492),(327,846774597487591476),(328,846777896022474804),(337,12415565864),(339,9335115471768526487716),(341,4132561606655657492524),(343,72544109484058575287402548),(344,68726725271643),(346,69823015378970),(348,8892371091602507464744),(349,16175145000),(350,3556950021),(352,16712081460),(356,1085495067303870628),(363,12685107252),(365,139100906020916),(366,12684992564),(369,4612235519711314026504),(374,314470926044023834573554679852),(375,8389361717),(377,1148541614467752086),(379,2292184664061653044441381033279504),(381,15638257704),(382,56629010014249),(383,132506789404712),(385,544992182982221832),(386,16711614504),(394,1085491768163991592),(395,32039855016569794759639046),(396,11073806377),(397,1085495067840979108),(399,1044959371517657128),(400,68723436593172),(402,11419342040930033645294569037797388847085439672364),(405,1035951067718557792),(407,382851053470777349),(408,1459212463857246212),(409,9298194909241750716457),(410,1135033558256771113),(419,1022420481855488052),(420,972895731307413637),(424,5838905385),(425,1017933926738911284),(429,218257487446025),(430,262151),(433,1085497266461532336),(438,8389304371),(440,15053020595190753755202),(443,9372085532656831283284),(446,1085494518957334568),(447,139105000063028),(448,495453140528119849),(453,1085497265722130472),(455,68727664648261),(458,140203907670230),(461,8302034746649542697120),(465,1769950940997263366),(467,1013414381374021684),(469,9408920468511134417086),(473,16980090932),(476,69826572378191),(479,132506654711848),(480,72846303856302559712411688),(481,1139538264241578024),(482,508963937866719277),(486,16711622708),(487,314474553079809161884552847426),(488,172884213875445632943427382281201384898606),(502,5704687656),(504,139653010145313),(507,4685909891718393954325),(509,138553498501205),(513,508963939007504389),(520,14757823148216879308818),(524,1139543211104305204),(526,127554355568739),(529,69827377684521),(534,68727060734029),(535,9408979020254428192956),(546,9408979020254428192820),(548,7584096333),(550,2292169807571997424239335121764358),(551,1080990918389432360),(553,999917328870793351),(558,58280626528322),(570,132506654711860),(582,986406527840714899),(584,9298118361792853803060),(587,572010485097603104),(610,6510256208),(612,14462706748440755486726),(615,6510329873),(617,53332421566486),(619,53332153065504),(653,5838807047),(656,70125704383946569150660660),(664,27112816739),(667,1139547610023633084),(670,11953958580309222031364),(677,9408956492909435781240),(685,10000015447),(686,574474001959604417141375287428),(692,140204712886324),(695,828752501322186803),(708,130300651741281),(710,138555176222816),(716,8389533793),(721,554003234286264358),(722,572019281996005417),(724,954864281709871120),(726,434193),(731,1639378441399271468),(742,1135039063399170220),(750,8389402677),(751,13503521126143398363182),(755,132506655056079),(806,1080965073155293200),(823,38387305950939093246844969),(838,122106193763040056035655730),(850,1751936540138848260),(851,1135039055009685557),(852,1769950938648330244),(853,1787965337157812228),(854,5839142982),(855,1751958533056086060),(856,1823994134176776196),(858,138554572144693),(859,20771337580031890126993015319470374932),(867,8560329651540451844118),(868,69827377856565),(870,1769972931565568044),(871,139652339761278),(872,1783483730447679532),(874,1819512527466643500),(875,21104030014092484674631916113218715694),(883,3252549),(884,3318085),(887,126458065109079),(888,3318087),(891,14610298737421724516418),(894,26374619235),(895,46730720731144),(896,3285359),(919,1062973771168653364),(921,1139533865389334624),(938,1080990362929848399),(944,16712081624),(946,29140413915141),(947,1824004582758588422),(955,314474553079809162984198832194),(974,1040449725517127830),(976,65289927304959721205997600),(977,136904298913844),(978,959370085729984564),(985,69823103926602493841539094),(987,563012082002927676),(992,567510734566326359),(998,1116972980930379896),(1002,999903580948406414),(1022,563017030140862524),(1028,508967238012370989),(1038,999917328065257622),(1047,572019281995571222),(1049,69827377741886),(1050,69825498636373),(1051,8389304380),(1053,69825297276990),(1055,5704745013),(1058,56631157776406),(1060,131401304367238),(1062,572024230469492798),(1065,136351857418281),(1066,2576170584953502769928000296812610),(1068,584376011005927966967048994868),(1072,50583374045204),(1076,138549270642784),(1079,136350247354464),(1081,262472306053458114634320543810),(1086,7449518127),(1088,1044952223887433780),(1091,3557064724),(1092,139104395952316),(1093,139104060145843),(1097,959370087072161844),(1098,140202833264782),(1104,9335052421375286984858),(1106,1080994216388567092),(1109,1148557008301629628),(1114,69827377725500),(1118,4026966052),(1122,62128917299232),(1131,262470492258846274375257702404),(1133,6936804515419081547828),(1134,1139534963693428788),(1135,8892402629997194018868),(1139,9150665990447714500640),(1141,62128917282833),(1143,8560307153885360767068),(1145,130306959990909),(1147,69827377856604),(1151,2751627271),(1152,8523227183),(1158,62128917282848),(1159,67625804152854),(1161,572025879132758024),(1165,62125628530726),(1167,459414994304696340),(1169,2576175536713659888931101622157374),(1170,62128917102633),(1174,3557081110),(1178,1044962115666698327),(1181,103365838430368),(1182,10133700628),(1188,57179973926953),(1191,4026966036),(1197,563009333223923732),(1206,46732801359908),(1207,5704589344),(1208,6510256169),(1213,855787295642878097),(1214,9999556640),(1223,1044959372659425413),(1226,508963935249285137),(1227,62125158744081),(1228,972895731106103391),(1233,1024053),(1234,314470623812366244741155962896),(1239,1040453574143393927),(1240,563017031214342189),(1243,1017933376647291026),(1251,68727664713788),(1255,6509994025),(1257,4058752127208035762198),(1263,68725181661204),(1265,572024230469492830),(1266,136904298897592),(1271,1013430327178879174),(1274,17114808545),(1275,1148484433017102423),(1277,8389304402),(1281,262463237744544753136515039236),(1283,69827377872990),(1290,62129386848273),(1294,468412297619251205),(1296,1013431976379195542),(1297,124257968619629),(1298,139105000104124),(1299,4161183751),(1300,8302025743299115614368),(1301,1044962122310688903),(1302,572025879736934494),(1310,132506654916774),(1312,131948576833633),(1313,56630687973398),(1316,4612235519711716900941),(1317,4686017992406793510960),(1327,69827377872958),(1333,508963939007627272),(1334,136903627808952),(1335,140204712902846),(1337,218257487486980),(1342,14647106646730057334788),(1346,140194712707159),(1349,507923),(1350,69825498669088),(1353,56630687809558),(1359,66525151658025),(1363,1117015317564457080),(1364,222655533981702),(1366,122609976647877),(1368,1067415241476603984),(1369,140202833576112),(1370,1080933736537448515),(1371,62129588469840),(1372,2751725590),(1374,16912310332),(1375,4649056922774018572332),(1377,8389484636),(1379,8389361723),(1380,1117010915222388856),(1382,9371792762942964875280),(1383,33853833920188962826453008),(1399,67103316034376716024881184),(1401,262470492037476332790708486148),(1405,56080931921960),(1406,8523595835),(1408,990910129817288852),(1409,572024229395554336),(1412,2751725588),(1414,2751725575),(1421,999917878962077719),(1422,8191322758106854899847),(1423,64987510905223869570031648),(1425,1144011620587798544),(1426,8523726907),(1435,69827377619015),(1438,132503903371409),(1441,139104395690171),(1452,1080987069898653895),(1454,68725584339004),(1456,2150170654704944627616123445100548),(1458,999917328870326343),(1480,98531291680774055686422596),(1481,56629009989679),(1482,2150190453584585924434242635448324),(1486,136353804124245),(1490,1144046255204147305),(1494,8486475169637499846790),(1495,62129319985231),(1496,572019281996005438),(1499,29140346839060),(1515,52232909922324),(1518,712771),(1521,1135039063399170237),(1523,137454457340082),(1524,491573),(1528,6509994006),(1534,1148550411030347951),(1539,66528037576771),(1546,38387859393796452441759781),(1547,5839020054),(1552,8120721449),(1553,2751643668),(1556,4686036006805034360880),(1560,66527634972742),(1561,140203706294462),(1569,2147647505),(1574,5838807060),(1578,6510272532),(1587,999917878962176135),(1591,136905372737751),(1592,1139543212446990500),(1597,9150598491986426708088),(1599,572025879736934462),(1603,140203706007647),(1608,314468809833471633322033012780),(1610,1135033558257049705),(1614,4612235519711314026566),(1616,131956831363177),(1620,131957436235919),(1622,1476534280),(1624,68010268644528310065274940),(1625,6912925715),(1637,572025879535558743),(1639,544994385696464934),(1640,1342316552),(1641,57181517258799),(1643,5838635016),(1644,54432000286740),(1645,311992929976338370547801489474),(1650,88255421988844984502124548),(1654,2535581007851702181243768159764486),(1660,1040455223477985427),(1663,69826370846742),(1673,508967238012510256),(1676,495453140527923222),(1685,1013423728363749521),(1691,5838979125),(1694,4058752127208035762239),(1695,140203907670182),(1701,1071984270166999175),(1703,180241),(1714,47833453936662),(1718,39037293477908),(1720,544996034964144169),(1725,57177826205732),(1729,69827377856572),(1731,57179973910569),(1733,712789),(1734,6912548900),(1739,1144032512986611838),(1743,5838807072),(1751,140203907670214),(1753,2662693),(1754,14610330271413866733609),(1755,1639378441399410732),(1756,119688268305299409180672066),(1762,29140078370836),(1764,132506990731460),(1770,16912310364),(1775,130304812507261),(1777,8389484629),(1778,2150173131189928839054456693186604),(1789,1135039055815188585),(1796,418881500093194260),(1800,9298172442926566744188),(1802,140204712886325),(1803,68725852823612),(1804,8302021240249244057760),(1808,1842018981268070406),(1809,572024230469156911),(1815,8892375605650314879142),(1820,9150337241971252297848),(1829,508966138500735024),(1850,1148554259522584696),(1859,46734747271173),(1861,68725986926624),(1866,140204712779966),(1869,17114833121),(1874,1148557009375518934),(1882,2150173131189781296628164591108116),(1888,5704589334),(1889,9150620954450769625110),(1897,67103316034376716024807432),(1902,4169459613796068098093),(1906,12684009492),(1914,69827377242133),(1916,69827377635407),(1923,8191286718314249896081),(1926,1139534964834541732),(1927,1008894833659813908),(1928,9335169515514951745656),(1929,6509895702),(1932,1819512527668027438),(1934,1044962115666583639),(1938,6510272553),(1944,119861063303365),(1950,69825095983126),(1961,18777495616066588343973959022728495108),(1965,3911124121526621863942),(1974,5704392712),(1975,66525822763049),(1977,6912925734),(1978,6912925737),(1979,8389402704),(1982,6510190624),(1984,954842291477151764),(1985,4685968447862754230310),(1995,172881056005570968120625322872876541460484),(2006,140203907670151),(2016,1008885488952279121),(2017,1139533859148005463),(2024,139104396042404),(2034,60480119693319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2596744 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204c05ac13f0169 0x9e40f680830af6 0x20e003804f04be 0x34c1f183c50259) (w 0x33c041412d8186 0xf1401582788107 0x37ec41283e3025a 0x1c12f80831036)) (q (w 0x16ac10686128057 0xbec2998541043e 0x207c04d83e3002a 0x1c5d288271022) (w 0x4b61fb891e8107 0xd6c14f80450a79 0x1b4437386ab14e6 0xaa022c04f1482))) (q (q (w 0x107c041812d1346 0x2bc1e1818e8057 0x44c0448b5903f6 0x3e421a814508ce) (w 0x285403381df0e7a 0x150c1d08327155a 0x1fa40af84130a82 0x15ec12f891f04f2)) (q (w 0x14cc0b882fb0ffe 0xac06780070ff2 0x20e02780b48057 0x1f5a015c02b17d1) (w 0x13c09687ed08ba 0x1fda044c007003a 0x1c00e808901e2 0x102417640898056)))) (q (q (q (w 0x77c21483df09a2 0xf400c8023013e 0x20fc4b687e903da 0x1fe43fd857b1b16) (w 0x1ffc3ec880501ba 0x11dc027825f0112 0x8e00386490056 0x2904015c04f0125)) (q (w 0x344a01ec0070aea 0x1c2ba887d19a6 0x2a2c3588f188113 0x2fa41e28abf144e) (w 0x209c1f184030112 0x15d4520804f007a 0x7bc60a403d800e 0x9dc01080c3172a))) (q (q (w 0x13c003825f117a 0xbdc11d81508043 0x61c35786d90b5a 0x1744592825f0aea) (w 0x3b72044c9a3000e 0x2c94010808903d2 0x1fec2e881870043 0x97c01e87ff100a)) (q (w 0x8e00380230aea 0xf6032802514d5 0x22626784d11da5 0x2ea049c05f06d1) (w 0x68416c82e10326 0x2d661080fe815f 0x231205dc5811482 0x3761f18581163e))))) (q (q (q (q (w 0x19ba078c9cf0045 0x1d947cb41139842 0x253c44380eb01de 0x42c0678dc504be) (w 0x4b6610806f019e 0x1fec0964151800e 0x3c44028023000e 0x8cc13e8e228047)) (q (w 0x23142688a6e81e3 0x1c2bd801505ca 0x534049412d827e 0x30c14f822b089a) (w 0x97c00a891f01e6 0x15ec006812d0fea 0x5600383e3180e 0x2fc40878065018d))) (q (q (w 0x24e0038c07019e 0x562ee80150045 0x543f8807b0d4d 0x273c0038023001a) (w 0x3470a87f4802b 0x24c003890d092a 0x542ba8a410046 0x209200ac13f000e)) (q (w 0x17400a87f10006 0x17740038023001a 0xd741d184c8802b 0x1ee412f891f01e6) (w 0x1ee003800d0fd2 0xf641ef840d19b5 0x5341b486ad08a2 0x30c082892d0422)))) (q (q (q (w 0x15ec48f80f31a6e 0x1ffc345807b000e 0x343f487b90ff6 0x1ee00a80070046) (w 0x24e19e83d91edd 0x1ee43fd801305dd 0x1ec04987331006 0x1ffc011800d0fd2)) (q (w 0xc92009c007002a 0x243c5d7840d1362 0x34dc01c86ad108a 0xd04003857b01e6) (w 0x1fa439988030073 0x1ffc3fd87b9001a 0x540118013000e 0x28a470c80988027))) (q (q (w 0x13c40ef40158296 0x33e427880668047 0x4c2348057101e 0x9c1f687e480af) (w 0x1fd202bc0570026 0x4c02b807b804e 0x266013881a80af 0x27ba061c0270025)) (q (w 0xf547088f6f0676 0x15c0a8882c818f 0x15e06180130132 0x15a061c4f11441) (w 0x15ec01040579346 0x2ec2010c5d1000e 0x9141ec83df10aa 0x4162bd81a905d2)))))) (q (q (q (q (q (w 0x4c00385070042 0x15c003857b156a 0x4b6013882c8043 0x864d180130042) (w 0x4b4003857b0225 0x268c01080570026 0x207c36480988043 0x8600980210b36)) (q (w 0x1c00681d30fe9 0x4c003805d1346 0x8400687eb0042 0x3b944554057800e) (w 0x44e003800d0fea 0x1cec1298ee5061d 0x2254074810b00d6 0x52417a8c331952))) (q (q (w 0x4b62a48007001a 0x4b40b682d300a9 0x1fb402e80130226 0x15c010800d0f6a) (w 0x247c010c0cf000e 0x20b202ac021189a 0x15402bc027034e 0x44e00380210026)) (q (w 0xe2096cc4d123d 0xd0461880f3182e 0x44c283812d000e 0xd9a01cc0210026) (w 0x44e46b86f714fa 0x30ca01cc0cf0071 0x27dc003412d85ea 0x33c010803900aa)))) (q (q (q (w 0x2adc1f387408043 0x15608080ac8073 0x1ad2056c9af0081 0x4e0108013004e) (w 0x200a010c02b0ff1 0x221c0af8fd10056 0x50c1f280888203 0x8406781008113)) (q (w 0x743eb40218026 0x203a080c0070fb2 0x7fc102414d8166 0x4c01081518c06) (w 0xc3c018819282a7 0x574434883f058e 0xbfc28382550166 0x840098153029a))) (q (q (w 0x204400687ea8043 0x1a603487f68063 0x3a9205bc0b70015 0x1fd20a9c377001a) (w 0x20120aac82d001a 0x107c00886cf003a 0x76003815502a6 0xc400e802702a9)) (q (w 0x10c40ef401d800e 0x372401b810103b2 0x39c04c84d106fa 0x1a4c29985b91fa2) (w 0x167440387ed1036 0x4c00e80210b42 0x864e7801d95f6 0x4c010814d0ff1))))) (q (q (q (q (w 0x5ec19d8a3c8043 0x57c19381a3153e 0x16042dc8fd11b92 0x74009803780de) (w 0x200a010c021000e 0x39e00e8021139e 0x7fc163883f0fc9 0x19244298869033a)) (q (w 0x4c3fa8507000e 0x8600e802101ce 0x268c01083510039 0x167466587fa803b) (w 0x1ae03580888043 0x2263f4800d1009 0x2bc59e82bb03e5 0x16b413b873d058e))) (q (q (w 0xac401825f019e 0x7434585490026 0x155414c8bf08057 0x16742cf87fb0d2a) (w 0x742ba802b0b42 0x7cc189402b800e 0x20fc16382bb061e 0x2cc0a888690fca)) (q (w 0x954283868b0a92 0xae015801d0026 0xc3c1728b931e31 0x3ac16386b1028a) (w 0x207c3e9825f129e 0x43c3a5805f00ca 0x33c09f81570212 0x9540068027100a)))) (q (q (q (w 0x180c015815500d2 0x268c003801d0026 0x1fb4006881e8057 0x1967e1880280bf) (w 0x15a059c1a7000d 0x1c2ba8065150a 0xaf40f6827280af 0x32cc0798887129e)) (q (w 0x1c19083411862 0x19462a805680cb 0xeec095819880af 0x290c4e98633081a) (w 0x32cc1a08575108a 0x15c0698055000e 0x362c1a086030166 0xac5ee80070aea))) (q (q (w 0x19ba015c01d0026 0x1560038183199e 0x15e0b08bb71af5 0x1c2ba8c2100a9) (w 0x3401383f080ab 0x196003860300d2 0xbf41818cd3039d 0x1940aa8321000e)) (q (w 0x15d402b8b0900de 0x4c003805500be 0x18e2003c02b003a 0x33c00340138822) (w 0x1e00e802b1eea 0x1fa200ec4c300c5 0x5743ec402b80f6 0x34013880480ab))))))) (q (q (q (q (q (q (w 0x209a02bc1550056 0x3c1a031c7f1001a 0x5643f640658a02 0x26604c87fa80f7) (w 0xac6c5800302b9 0x443f340b38e66 0x34e0038352819f 0xdf418a8f31031e)) (q (w 0x1c29984750bce 0x14420b855c81cf 0x3eb46d782bb02e2 0x16040734051800e) (w 0x102080cdfb192a 0x4440248491035a 0xaec12a8881037e 0x4ae00382a30172))) (q (q (w 0x2a3422481a900a5 0x14e2e8813f07c6 0x3ec104849111b5 0xf9c0fe8a290e92) (w 0x794404819307aa 0x53600384f108d2 0xbdc52583df0b6d 0x1b6c389813d0476)) (q (w 0x1b5436686af008e 0x200c4348105029a 0x17447f28b2500a6 0x55440d87cf0a92) (w 0x20943fa82a30202 0x102029c0070256 0x2f8c07a88931456 0x2840b8831f0742)))) (q (q (q (w 0xa8c05c853305f6 0x14c40740f5800e 0x3fa029c12b01ea 0x200a080c81b0f9e) (w 0x5543fa810103fe 0xf4022410580a6 0xccc4018d8d046e 0xcec174846508d2)) (q (w 0x3a4075829509a2 0x16945928d710702 0x107c2a485d1105e 0x5201ec8250afa) (w 0x200c2348249018e 0x203c03687490202 0x414412857d007a 0x1fd420981550c92))) (q (q (w 0x82459e401580a6 0x353c3a483f9030a 0x1b1c0c9880309a2 0x11d41ca882d1e3a) (w 0x3cc0a383350b06 0xf600380150886 0x24c28d881b00ed 0x51c037810d189a)) (q (w 0x116003844301e6 0x542218f25028d 0x93c0044053800e 0x14c40184f705ea) (w 0x1d2409d8045105a 0xcd4037806d021a 0x3cc01e88250afa 0x192400a8443028e))))) (q (q (q (q (w 0x10dc1474015800e 0x1e9433f8be6807b 0xf4343404584d6 0x18ec32183b3000e) (w 0x16e41c582bb18e2 0x14e003803d8172 0xaba022c0070089 0x14cc050804500e6)) (q (w 0x104c05c856d1942 0x2fc0414045800e 0x29041d982a30522 0x1ce00380450172) (w 0x32446e823f031d 0x319c2298467086a 0x3c3420981e101f6 0x1041448269068e))) (q (q (w 0x1e94151829101c6 0x1de00380b90766 0xbec0c88a2b0385 0x38c02080770127) (w 0xa8c3d283470522 0x1cc00380b90766 0xb2039c01500a6 0x18426880e9163a)) (q (w 0x104462810904a6 0x2fc071813f0e96 0xa8c3d2829100d6 0x1cc03180570766) (w 0x540018053008a 0x1c00684130172 0x1c01e8014808b 0x1fdc24a8568807b)))) (q (q (q (w 0x2fc09f8083121a 0x2cc1d982a30522 0x54001803d0fe2 0x1c022807b0172) (w 0xcdc55680ac807b 0x26bc03f40458826 0x6ba029c50100ca 0x38c020801d0866)) (q (w 0x26da039c00701c2 0x3fa03bc12f09f6 0x21640af8d8d100e 0x2224512888b0c76) (w 0x1c2dc8c210766 0x2c241118ab880ff 0x4fc00385811842 0xdc03f88110306))) (q (q (w 0x1fe01e800d002a 0x5dc07487b3051d 0x2c0400e805300ca 0x1da029c0070826) (w 0xed45b040658102 0x2ae4462890d0086 0x4fc06c8f7d1612 0x290405d8063124a)) (q (w 0x308400a800300fe 0x2162021c03d0b02 0x289444586890c76 0x16e46c6815f0766) (w 0x53c01b87f9000e 0xde00a803d0086 0x1e9409b8081055d 0x3a426882e50a5e)))))) (q (q (q (q (q (w 0x6f41c0855502be 0x60c6c6882f0b4a 0x160432485490ba2 0x3e45b24077800e) (w 0xc9c5568045153e 0x1944d7407f8826 0x38c085804101d2 0x1c20980bf01c2)) (q (w 0x2c041a6801c80cb 0x23740c9806500a6 0x1dc3fc853300fe 0x1ffc036873d028a) (w 0x5432480270766 0x10c01e858100de 0x10c02b8007006e 0x3fa01bc0150006))) (q (q (w 0x1ec01e80030f6a 0x7201ec037002a 0x1fdc2b482f51d2a 0xdc00a8003007a) (w 0xc01b802b000e 0x1c10d4003802a 0xa245588070802b 0xae00380b90766)) (q (w 0x1d84412813f0f41 0x11ac06d858d0826 0x36a01bc0031052 0x38c1a4403d88d6) (w 0x1744039802a8087 0x2034130842f1056 0xa4400a882307c6 0x2e41d9803d0546)))) (q (q (q (w 0x38c3e68093000e 0xa8c3d283470522 0x2e401b80030766 0x200200ac007007a) (w 0xc01e8015004e 0x2b242334015806e 0x63c2f786270382 0xd8c397885902e6)) (q (w 0xdfc445801d0c76 0x16e40ee88891686 0xae00383b30826 0x3c3407d8aa708cd) (w 0x1c2098643055e 0xf44be828e807b 0xcec6c6815f0f4a 0x20340de83b3124a))) (q (q (w 0x9c400802b1046 0x1c0018037002a 0xdc0138801027e 0x51409a403d8006) (w 0x23ac08b808d0e8e 0x12ec00e8193031e 0x9a421f88dd092a 0x3c341478045154e)) (q (w 0x20041d984130f4a 0x760038533004e 0x112007cf11001d 0x2c0427d88a1022a) (w 0x2b243ce8f11001e 0x1c209801d02ee 0x4fc015882312fa 0x540138801007a))))) (q (q (q (q (w 0x29b2007c003006e 0x1c0078015879a 0xa8c2ad8290801f 0x9c40083b30172) (w 0x9c4008f25000e 0x3c00188290fe6 0x1e200ec1cd0007 0xc002800f066a)) (q (w 0xa0c29b401d803a 0xae00381f713ca 0xde00382db1685 0xc1201ec0070581) (w 0x1c7ba804581fa 0x14e001800f00f2 0x4fc0798ab90399 0x7401580530ff2))) (q (q (w 0x3c001800500f2 0x16ac1a385408007 0x1c055400f858e 0xae135848c803b) (w 0x14e27a84eb016d 0xbec05082590a85 0x1c05c80030ce2 0x1ce11f80b080e3)) (q (w 0x1de0038177131d 0x13dc17a83a70011 0xf540a2819a80f3 0x1ee0c68f7700ea) (w 0x20613580e10519 0x6fc051818d0082 0xaec15182551102 0x1932041c0070172)))) (q (q (q (w 0xc04182a30282 0x4da046c0070a92 0x1d4020814501f2 0x4440c68227044a) (w 0x95444081bf0146 0xaec18d81e10546 0x152405c808d0ffe 0x1ec088408d800e)) (q (w 0x95444081bf0146 0x1fc415d831b0546 0x2e42a4808d0fd2 0x20a03dc0070006) (w 0x3d4405408381ce 0x1ec00186710106 0x1fac2c480a08107 0x2e403d80830fd2))) (q (q (w 0x1e9203dc0070006 0x3ddc02083d50402 0x22040df80a3031a 0x1ac3a582570546) (w 0xc209800d01ce 0x18c15d831b0112 0x1a400380b900f6 0x1443fb408380f6)) (q (w 0x20c2ba803101ce 0xa03dc07b00c6 0x2aa462140838b32 0x81c36a873d027a) (w 0x3f943bb85af0546 0x31fc2e882e705d2 0x1c3fd857b009e 0x1e940f08066811b)))))))) (q (q (q (q (q (q (q (w 0x284038831f0742 0x2343fc853305f6 0x180c00180b90106 0x16643f44067800e) (w 0x19e03d800300ce 0x1ec03385990111 0x47c07b40678006 0xf0203dc0f3009e)) (q (w 0xa8c12a82c712f6 0xefc2d581931b06 0x1ffc0d387f90142 0xc05c802100f6) (w 0x2fc2b74021800e 0x1640bd8cd7053e 0xaec12a8111037e 0x1c15180f30172))) (q (q (w 0x135c1ae8af280f7 0x4fc62a80cd1d16 0x13c269807b1026 0x23603380f30006) (w 0x14419587c10ff1 0x8404688050ffe 0x3d4a010c0670886 0x4346ea80c1007e)) (q (w 0x12b42248c55019a 0x3cc0278671027e 0xfe01080670006 0xbec0bd8f730ff1) (w 0x94c0308111005a 0xa8c0258d4f0e7a 0x3cc0108603007e 0x8600380b900ce)))) (q (q (q (w 0x104016c0070085 0x13c46338a2101f2 0x81401fc41308d2 0x6cc14440438042) (w 0x35c405404b800e 0x2e400181a71b06 0x6c4134051800e 0x52c02582c700a2)) (q (w 0x1ec1518d4f0e8a 0x8405c804301e6 0x9a40c7401b800e 0xc24144823f0496) (w 0x30a46f28e17058e 0x1b6c09d813d0476 0x16bc36a86cd008e 0xb9c172804f0eee))) (q (q (w 0x15ec32c8a4905d2 0x12a021c0070546 0x155416381490532 0x10c2cf8abd0072) (w 0x17445168fe50546 0xc05c867118fe 0x146003857b0a0e 0x14407a803f0fd5)) (q (w 0xfe30180030ce2 0x13c40168d971441 0x186006805188d2 0xbd418880730619) (w 0xa8c0a480610fee 0x24d201fc007007e 0xa8c103406185f6 0x18603080070e7e))))) (q (q (q (q (w 0xa8c0a482c70095 0x1841e78abd0072 0x19c42bd81a71a9e 0xfc07980b9009e) (w 0x82a01cc0070006 0xabc0ea81f90546 0xc7c1d087a50b9a 0x14cc17d80a100e2)) (q (w 0x12e05c80030ce2 0x336a030c0070c06 0x243c64e840d0ba6 0x2a4c5218c311a7a) (w 0x3cc0278341108a 0xa8c10e40678af6 0x353c03388110e7e 0xfc079803900c2))) (q (q (w 0xc01085070036 0x1f5403a401b800e 0x5a41138ac9154e 0x220408881db05e2) (w 0xa8c12a80a3037e 0x2e415d831b0036 0x86411800701ce 0xc40085990036)) (q (w 0x843f940398036 0x2b2417940218036 0x2b240fe403f9056 0x141c172886f09e2) (w 0x1344158c7f00c3 0x180c15180f5101a 0xe4234802d0042 0x6c00186710fe6)))) (q (q (q (w 0x1c0404021800e 0x44471c81be8073 0xe415d82551102 0x13600380b90546) (w 0xb942e78c871055 0x35944e9807d0442 0x110c130880d0682 0x1c025406781e6)) (q (w 0x84026882300ce 0x4a00dc0030036 0x177c38d87010dfa 0x19644898a5f1066) (w 0x60c0be80310027 0x2941118299052e 0x16040278b09021a 0x2692010c00700de))) (q (q (w 0xc0c0548ccf03ce 0x1bc2c081831b1a 0x33946d983308097 0x2546c38025071e) (w 0x60c6c683030096 0x1c32c806f0b02 0x1fac0da87f8804b 0x1a40da8088809b)) (q (w 0x4fc09e804d0096 0xc20f80210276 0x26c03f8542809b 0x34fc009806900cf) (w 0x5ec0be8299052e 0x2c2408680a50446 0x1604001804f083e 0x160c299854900de)))))) (q (q (q (q (q (w 0x2c02038c007009a 0x1fc0328dc911e6 0x1bc001873d0326 0x6d400384750a66) (w 0x2cf41638cb080cb 0xfe40c9805300e7 0x4f403287e90e76 0x4ec23a8003027e)) (q (w 0x340334053800e 0x160c038805300d2 0x13620f804d0a66 0x202c010c0250041) (w 0xa5c009402580c6 0x294111817d0532 0x16040278b09021a 0x2d2009c00700de))) (q (q (w 0xb401140539026 0x9402987ff08d2 0x107c02680630fe2 0x11c34640238006) (w 0x297c41980a7004b 0x60c14c8297100e 0xd74584810d0446 0xb8c489804f083e)) (q (w 0x1c2be806f0cb2 0xc011813f008f 0x1ddc20e8554809b 0x36342e88ccf02be) (w 0x14e2be804f0306 0x13c4074828708c9 0x1fe42348ef50216 0x1bc023813b009a)))) (q (q (q (w 0x1fac001802300a6 0xc30181bd00a6 0x372023c01b0046 0x1814158404d827e) (w 0x1674268887315de 0x88c14c8a5f1066 0x244c0278b09021a 0x15f4037865905c6)) (q (w 0x28740144065800e 0x125447b8ac70c16 0x74454f89491602 0x3c423389af0676) (w 0x104c037857d0cb2 0x181c47b4067800e 0xa6436b891b0942 0x13444198a0715fa))) (q (q (w 0x30c3fd807f00ce 0x3bd408580e901d6 0x13c209804d00ca 0x196417180f11226) (w 0xc011857d00de 0x248c23f8024809b 0xa6414b8a5f1066 0xd74584810d0446)) (q (w 0x1bc32c82e3009e 0x361a012c0070afa 0x18143038029143a 0x385c158847b059a) (w 0x13c52f88331246 0x1bc32c82e301e2 0x23da014c0070afa 0x12840af8f311446))))) (q (q (q (q (w 0x34ac36b81a308f2 0xa417282e70532 0x3bd408580e901d6 0x1cec10987e9004a) (w 0x11c299804d0fda 0x196448980f105c6 0x15f4036806f009e 0x11e00d80230006)) (q (w 0x3404180510111 0x36023801b0046 0xbd409684f701d9 0x20c044814b017a) (w 0x363418181e70466 0x1bc30180310306 0x1cec02387f700be 0x8c2be806d001a))) (q (q (w 0x1e404440318036 0x1fdc39d80310b32 0x15f40368047001a 0x1c00d80030046) (w 0x6c2118002801b 0x3c4c00d4023801a 0x67a018c00d01e6 0x30406681230242)) (q (w 0x146c626810d0062 0x3cc00d804f00de 0x360118003001a 0x1bc0278223021d) (w 0x1c2bc8183027e 0x8e09f806f021a 0xac02040318036 0x2b244d7846703a2)))) (q (q (q (w 0x160c048807709f6 0x239c00385330826 0x203400184ad027e 0xae00687f30062) (w 0x1840ff884d1045 0xfc2a484690cb2 0x2004234802d0006 0xb600687f30056)) (q (w 0x10ec0dc81d113dd 0x20341248c7b0066 0xac4008469005a 0x1c00687f30826) (w 0xfe41008b3c8057 0x20040798d4f0e8e 0x160c23a81931e3a 0x6c0158f75101a))) (q (q (w 0x21bc0178007001a 0x20342c18f1d1002 0x34015801b1eea 0xb41ca882a805b) (w 0xac7ba880d0886 0xaa016c00d0036 0xcc2017c01b1b3e 0x48435286e50f6e)) (q (w 0x313406080cd0246 0x107c0d889490686 0x44a018c57f009e 0x313406080cd1e7a) (w 0x107c017803107be 0x15fc1dc8817009e 0xc016882300de 0x3401580f30036))))))) (q (q (q (q (q (q (w 0x20040458e748007 0xc415802f027e 0xac7ba880d005a 0x102001c01b001a) (w 0x4440df88810092 0xaec15182550072 0x1d82006c0070172 0x1fa200dc00308d6)) (q (w 0xf3432a846f0046 0x163c006801b0fd6 0x360038003000a 0xb5c058823f0415) (w 0x220402081670a42 0x2e407e81eb0072 0xa00dc0070006 0x1cea00ac007002a))) (q (q (w 0xf340c18207132a 0x143f587f10ae6 0x6c00a80070006 0x6c7ba800d801a) (w 0x81c656873e802b 0x6c00a83cd00de 0x34001800501e6 0x16c47b4003800e)) (q (w 0x3c47b400d8ffa 0x10643f284ad116a 0x1f9c05c82bb0546 0x3e00380030022) (w 0x563f387dd01fd 0x3e00780030022 0x141c252841907f5 0x2e4001804f001e)))) (q (q (q (w 0x1964006401b800e 0x141c1fd400d800e 0xaec00d800d0832 0xc027800f0172) (w 0x129c007400d800e 0x375422e401b809e 0x8e00d804f001e 0x38842f780e506e1)) (q (w 0x2c0c1ea803b0c4e 0xae24b8513161a 0x1c1d9813b012d 0x201c035804a805b) (w 0x1994016802b0fda 0x16040c7863d0cae 0x5cc10c803706fe 0x8c2dc841903ba))) (q (q (w 0x180c41a800d0036 0x1c001804f001e 0x3440f845c801b 0xc008804f001e) (w 0x16a425688ea801b 0xa8c3f0800f8fca 0x50c7c0401b800e 0xc0c981c90e72)) (q (w 0xa241348291017e 0x8e00382a30172 0x8c2e3824b010d 0xa8c00d83b3068e) (w 0x5400380030172 0x13c0018011001a 0x12b4561845c802b 0x54283804f07f6))))) (q (q (q (q (w 0x15b4520845c8037 0x2fc2158327063e 0xecc1518291068e 0x25c400380b9094e) (w 0x13c00680150036 0x1c1a388ee801b 0x6e7108f5a802b 0x57c05c8d8d1019)) (q (w 0x1c00184190432 0x1240838bac8047 0x6fc320853300b2 0x95415188ef0222) (w 0x2c2400380b90576 0x11dc01188290cb2 0x208c2838d8b0fe6 0x1f8c068813f094e))) (q (q (w 0x1fca011c00d0006 0x65c4308bfd0a96 0x6fc02482b90146 0x95415182c90222) (w 0xc3f180b90576 0x8c4158b09000e 0x34409f84a71046 0x8e00680030fc6)) (q (w 0x8c015c3e30989 0x3600680030fc6 0x52011c2630521 0xf40064015858e) (w 0x1c022800c805b 0xb400187e112de 0xc011402d827e 0x2e407e81eb000e)))) (q (q (q (w 0x6dc2d44023800e 0x180c00284450fce 0x7c7ba87d7079a 0x1c00181cd0c92) (w 0x1c00183cd001e 0x36016800d0056 0xf32007c0070511 0x1c16e402b800e)) (q (w 0xbe003828e805b 0x9aa018c0070521 0x1c1344033800e 0xe600382da806f) (w 0xeca01dc00702ed 0x1c058403f800e 0x11e0038346808b 0x1e8a024c0071149))) (q (q (w 0x1c46e404d800e 0x16600388de80a3 0x11d202dc007049d 0x1c20c4061800e) (w 0x19e003820880cb 0xa8a034c0070171 0x1c227406b800e 0x1e003822280db)) (q (w 0x63a038c02b0039 0xc03080590bd2 0x352c49d819480eb 0x382421340778aca) (w 0x57c6c6806880f3 0x19e2032c00300ca 0xaec03584b3002a 0x5600187d900d2)))))) (q (q (q (q (q (w 0x18dc1c881870555 0x23dc0c58ac70856 0x196406884b313f6 0x99400386b680f7) (w 0x1f614d82a10c6e 0x196400a857700f5 0x20143ff80651006 0xc00687d90022)) (q (w 0x1a1c1cf800a80cb 0x1d401c866701a6 0x1fa42dc85e71b92 0x343ec8d8b1006) (w 0x40a01cc5330006 0x244c06884b30316 0x13c00a806f0b02 0x1fe401c86590fb2))) (q (q (w 0x4440287ff00ca 0x1ffa00ac00d0006 0x3400a8801007a 0xe66c587d8802b) (w 0xf63f48003001a 0x248a00ec06b0039 0x52032ca5f0b3a 0x2140254075803a)) (q (w 0x3400180550097 0x2cf4033818480f7 0x3db43a4806787f2 0x203c030806f0326) (w 0x15c03d84f1004e 0x110c00a800d00aa 0x8203dc00300ea 0x1d4221804b0a92)))) (q (q (q (w 0xfe4039402180f6 0x9340c9813d0e72 0x1f6c00980610276 0xc03a8443002a) (w 0x3ad2009c02100f6 0x1c9400d8e21095e 0x6e0c0817d0bbe 0x68c48081e700f9)) (q (w 0x297c419801b034a 0x4e200dc06f1226 0x1bc48980d10966 0x6a039c581100e) (w 0x1da00dca5f0b3a 0x14cc00180591bbe 0xe6c6e440598b06 0x186430d800b00ef))) (q (q (w 0x1140c7830f01a6 0x5240c980590bd2 0x14cc03085e709e2 0x54010801300e6) (w 0x1f2005c07500f6 0x334c0c1816f067e 0x1bc18181e70b02 0x2afc41b40139b1a)) (q (w 0xc0c66981e70026 0x1604037805f1b1a 0xb1c5918acc8027 0x204403088371eda) (w 0x2c067806f0026 0x13c001801100f6 0xa6a005c0750886 0x2b3a009c18306da))))) (q (q (q (q (w 0x36340d281e719a2 0xba42bc818300de 0x205c068801305ce 0x1f8c03a80271052) (w 0x5463780030016 0x186c03b811a8027 0x63c18780d30c32 0x14cc7178565008a)) (q (w 0x20342f3858300c2 0x24f409b402198de 0x19c3a3808f027a 0x21bc27881930042) (w 0x203403085e701a2 0x2c3f1800d0026 0x4e00a8c6f0006 0x7c4128802d1565))) (q (q (w 0x2c009882b09de 0x32a005c01518de 0x4436780270002 0x3dd43f940138006) (w 0x2c009801d00e2 0x2e7400f401d802a 0x4c00e80710006 0x154a005c0150016)) (q (w 0x3d6c66c8b370eaa 0x328406884b3024a 0x2094409806d1016 0x208c00187e1004e) (w 0x21cc06f4013809a 0x40a00ec4af093a 0xba400e818b01a2 0x12c2c089130036)))) (q (q (q (w 0x209432c801300de 0x13c02680271046 0x1f844098015001a 0x4e22180030016) (w 0x4c031804d1045 0x4e00580150886 0x1fc40018d8b0fc1 0x1832005c00b0026)) (q (w 0x64c2d581c91f82 0xc9c24a8051054e 0x17440b28429084e 0x8c3fc826108ee) (w 0x3c05f803700da 0xfc03580470062 0x1f64005860300d2 0x21ca007c00d0006))) (q (q (w 0x2f5c1da863300f2 0x17442d28d710aaa 0x60c41780070afa 0x10144cc883a800f) (w 0x392c4048db68027 0x1c4c6da83d90bae 0x1a9435582b5062e 0xcb4093811d093e)) (q (w 0x562bf8429084e 0x246c34986091edd 0x118c14c84d10676 0x18bc202801308c2) (w 0x42c07480eb002a 0x11dc0688b0911fe 0xc3ec804f0c92 0x3c005806f0ff6))))))))) (q (q (q (q (q (q (w 0x1cf2009c00d1006 0x1fe40c180af132e 0x4c40080050056 0x340058803001e) (w 0x4e7f28042801f 0x1fe42e88c7f13c6 0xc301857b00da 0x2c00786590ff6)) (q (w 0x271a00dc00d00d2 0x6c4008023058e 0x1964001800d0fb2 0xec0ef401b801e) (w 0x1a5c49184d104da 0x1fec00187d9009e 0x3429986590886 0x256c47f8cec803b))) (q (q (w 0x7e1e880d10966 0x244c00e802185ce 0x11dc037842d01e2 0x19242be80070ff2) (w 0x1f6422187fb009e 0x3c32c8003001a 0x2e5200dc01b0016 0xa0431b840b065a)) (q (w 0x7625989fb0856 0x1a5417382e901a2 0x200400287f90ba2 0x13c00786590036) (w 0x1fec00187d90016 0xe43f4400f801a 0x3e001800f001a 0xcba00dc1290355)))) (q (q (q (w 0x1c0c38486a91c42 0x154c1da887309c2 0x3bc316862f0cbe 0x33fc34a8a8b1762) (w 0x35b421440238ba2 0xf6400d402d81a2 0x2f5c14584b11d6a 0xa64016401b81a2)) (q (w 0x18b431785a30aa6 0x6c4f1402d8ba2 0xba42e88b25005a 0x13c02a80990046) (w 0x180c6508003001a 0x4a00dc4430016 0x281c034800d0fba 0x2c0018c7f0ba2))) (q (q (w 0x3f943b3801c8027 0x2c943bb85af0daa 0x378c63f82e90ba2 0x3284027801b0026) (w 0x11a009c00b0c06 0x6e5ae826d058e 0xf4200ec8071245 0xb9c2eb8c9105aa)) (q (w 0x3be40bc402385d2 0x8c5038873166e 0x6c00e82e705d2 0x9c035880f085a) (w 0x328400987db100e 0x180c006804f0006 0x1a4221800f0016 0x4c01388288027))))) (q (q (q (q (w 0x277a00dc00f039a 0x3ad200ec4b304ea 0x10ac3198329175e 0x28b406884b313be) (w 0x205c221800d009e 0xc3f1800b0036 0x1b400981cd101a 0x4e00586030006)) (q (w 0xa7a00dc58d1051 0x156431a833b1636 0x8e23684f10aaa 0x1bfa016c0270035) (w 0xcec11e403181d6 0x3a4202840908ce 0x2c2447f810b002a 0x1bc278803101a2))) (q (q (w 0x4c027857d0132 0x2c007800300aa 0x3c006802d001a 0x60c6678006802b) (w 0x14c3ed40078afa 0x180c32481bd0006 0x1bc0188028805b 0x201c07889130042)) (q (w 0xb4216800700de 0x1964221800d009e 0x4c00a800b0afa 0x1814303827e800f) (w 0x20cc03285cf0562 0x15f432c82e314be 0x182c04e8b908043 0x246c0d186e90de2)))) (q (q (q (w 0x19d414082990daa 0x1b5c77a84a10216 0xb8c489802105ce 0x1f74037802501e2) (w 0x110c006804f0006 0x4c00a857d0cb2 0x2c00385330a92 0x3c4216801e804b)) (q (w 0x15f403789130cb2 0x1bc01082e71bc6 0x13c0038533004a 0x540098443001a) (w 0x1343f140078016 0x86026880c803f 0xe84024881d005d 0xc642a18541006a))) (q (q (w 0x1564074852f0676 0x180c0018d190aaa 0x13c40c1800b0afe 0x842e88603037a) (w 0x2c009800f000e 0x840c185d10046 0x2c2bf8007001e 0x27c50140218026)) (q (w 0x12cc33a82810c0a 0x205c005857f009e 0x12cc5634023800a 0x19645458a5f0046) (w 0x54001800f003e 0x8e00980070042 0x16bc31c84210ce9 0x3143b38a030a62)))))) (q (q (q (q (q (w 0xa4c0c08c2301aa 0x13c01182e70532 0x152400580150cb2 0xc007801f102e) (w 0x4c0038021000a 0x36e42d786748047 0x9635886ab0daa 0x94014c0d51d0d)) (q (w 0x175c077863704ca 0x297c71182a10536 0x2c32c804f1516 0x840028817002a) (w 0xc0078007003e 0xcc02040238046 0x101409989af0262 0x6600c80291592))) (q (q (w 0x3bc0124029800a 0x2c0278ec101d6 0x175c0148025902e 0x5432c86710d16) (w 0xc00f85330016 0x13c4006886f0026 0x3c0038021000a 0x8c17482e705ca)) (q (w 0x19c434580188053 0x21bc001801f0a66 0x8400284f1001a 0x8c172800f000e) (w 0xed41b44019802a 0x15fc00c802507b2 0x1bc001800f003e 0x1c01080050026)))) (q (q (q (w 0x1a4c01182e905ce 0x2c00a86590052 0x4e12d87f2800f 0xc00380cb001d) (w 0x5408c8000802b 0x66003800d0006 0x3cc203806d1d85 0xc00c87f30fc6)) (q (w 0x734003800b0c06 0x1c00a87f28033 0x46c587e2802b 0xc0078015004e) (w 0x8c448d4001800e 0xb9401581490622 0x4c0c185d11f06 0x1bba009c6490afe))) (q (q (w 0x400280131eea 0x3c00580030032 0x33c3f14001800e 0x1e0448800800b) (w 0x204406881250039 0x4402f805700da 0xc002800b0c06 0x5a007c00d0002)) (q (w 0x3c3f9882b00d6 0x1e000800d000e 0xc0008d8b0009 0x1b3a003c1cd000e) (w 0x174400400f8022 0x9044ef4011900a 0x344092810b0966 0x1402f84f100ae))))) (q (q (q (w 0x3430180010022 0x1bc00580030886 0xec5644013800e 0x560de823911de) (w 0x5d44248ac91129 0x241d589af00b6 0x18ec31e8657002a 0x21bc09682f513ea)) (q (w 0x13bc00380050966 0x444158e9b0036 0xc00586030002 0x12004c00d0026) (w 0x4001800f173a 0x34478740058012 0x1f64402802b038a 0x1c000800d0006))) (q (w 0x1e002804d000a 0x26003800d0079 0x1c00080030d9d 0xbd40a481f48003) (w 0x2400084f70056 0xa 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  intro h12 h14 h15 h27 h28 h36 h44 h58 h59 h64 h76 h78 h79 h96 h100 h114 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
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
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596744 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4138,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1110 85),(R Z2062 u100 100),Z2858⟩,⟨(R u79 Z331 79),Z1325,(R Z2299 u173 173),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u12 Z567 12),(R u96 Z1638 96),(R u79 Z2426 79),Z3703⟩,⟨(R u27 Z944 27),(R u101 Z1898 101),(R u36 Z2667 36),Z4020⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4161,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1158 85),Z2124,(R Z2906 u128 128)⟩,⟨Z405,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u14 Z2339 14),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u14 Z683 14),(R u101 (R u65 Z1698 65) 101),Z2479,Z3823⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1937 101),(R u37 (R u21 Z2720 21) 37),Z4041⟩⟩,⟨⟨(R u1 Z102 1),Z1214,(R Z2169 u122 122),(R u121 Z2942 121)⟩,⟨(R u14 (R u12 Z460 12) 14),(R u85 Z1490 85),Z2369,Z3496⟩,⟨(R u14 Z792 14),(R u36 Z1773 36),(R (R u114 Z2589 114) u122 122),Z3912⟩,⟨Z1038,(R u101 Z1985 101),Z2794,Z4092⟩⟩,⟨⟨(R u36 Z151 36),(R u57 Z1242 57),(R Z2219 u123 123),(R u57 Z3118 57)⟩,⟨Z495,(R u96 Z1541 96),(R Z2404 u15 15),Z3611⟩,⟨Z894,(R u36 Z1831 36),Z2639,Z3999⟩,⟨(R u85 Z1073 85),Z2025,Z2830,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4149,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1129,(R u57 Z2070 57),Z2869⟩,⟨(R u79 Z343 79),(R Z1336 u122 122),(R u101 Z2311 101),(R (R Z3210 u122 122) u128 128)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u96 Z1653 96),Z2437,Z3757⟩,⟨(R u27 Z956 27),(R u37 Z1906 37),Z2678,Z4025⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4165,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1168 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z2910 u128 128)⟩,⟨(R u1 Z420 1),(R u96 Z1438 96),Z2343,Z3319⟩,⟨(R u14 Z690 14),(R u36 Z1723 36),(R Z2485 u128 128),Z3866⟩,⟨Z1016,(R u101 Z1941 101),(R u101 (R u85 Z2746 85) 101),Z4046⟩⟩,⟨⟨(R u65 Z117 65),Z1218,Z2188,Z3052⟩,⟨(R u14 Z466 14),(R u14 Z1506 14),(R Z2378 u78 78),Z3505⟩,⟨(R u96 (R u79 Z813 79) 96),Z1785,Z2594,Z3916⟩,⟨(R u21 Z1046 21),(R u101 Z1996 101),(R u114 Z2798 114),Z4096⟩⟩,⟨⟨(R u12 Z158 12),(R u121 Z1268 121),Z2250,(R u121 Z3143 121)⟩,⟨Z512,(R u27 Z1571 27),Z2411,Z3639⟩,⟨Z920,(R (R (R u36 Z1843 36) u44 44) u164 164),(R Z2645 u123 123),Z4006⟩,⟨(R u21 Z1078 21),Z2031,Z2839,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4153,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1140 21),Z2086,(R (R Z2884 u64 64) u184 184)⟩,⟨Z353,(R Z1340 u122 122),(R u101 Z2322 101),Z3231⟩,⟨(R (R Z644 u5 5) u15 15),(R (R u96 Z1657 96) u128 128),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3774⟩,⟨Z972,(R u37 Z1911 37),(R u114 Z2686 114),Z4030⟩⟩,⟨⟨(R u65 Z68 65),Z1182,Z2154,(R u57 Z2925 57)⟩,⟨(R u65 Z440 65),(R u21 Z1458 21),(R u14 Z2347 14),Z3325⟩,⟨(R u79 Z772 79),(R Z1737 u50 50),(R Z2511 u50 50),Z3900⟩,⟨Z1024,(R u37 Z1960 37),Z2769,Z4081⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1223 96),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨(R u14 (R u12 Z472 12) 14),Z1518,Z2382,Z3521⟩,⟨(R u21 (R u1 Z842 1) 21),Z1810,Z2613,Z3983⟩,⟨(R u85 Z1060 85),(R u101 Z2000 101),Z2811,Z4100⟩⟩,⟨⟨Z173,Z1288,(R (R Z2271 u76 76) u100 100),Z3158⟩,⟨(R u12 Z521 12),(R u96 (R u79 Z1587 79) 96),(R u79 Z2415 79),Z3649⟩,⟨(R u114 Z925 114),(R u37 (R Z1888 u5 5) 37),(R u36 Z2653 36),Z4010⟩,⟨(R u21 Z1085 21),Z2047,Z2849,Z4129⟩⟩⟩,⟨⟨⟨⟨Z35,Z4157,Z35,Z35⟩,(R u21 Z1144 21),(R u121 Z2102 121),Z2889⟩,⟨Z401,(R u27 Z1358 27),Z2332,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z672 14),(R u37 (R u1 Z1672 1) 37),Z2468,Z3817⟩,⟨Z989,(R u101 Z1933 101),Z2700,Z4036⟩⟩,⟨⟨Z88,Z1201,(R Z2164 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u65 Z449 65),(R u85 Z1478 85),Z2358,Z3446⟩,⟨(R u79 Z776 79),(R Z1760 u100 100),(R u114 Z2580 114),Z3907⟩,⟨Z1033,(R u37 Z1971 37),(R u114 Z2790 114),Z4085⟩⟩,⟨⟨Z141,(R u96 Z1228 96),Z2201,(R u57 Z3106 57)⟩,⟨(R u14 Z476 14),(R u96 Z1530 96),Z2388,Z3545⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1815 u100 100),(R (R Z2619 u59 59) u179 179),Z3992⟩,⟨(R u85 Z1065 85),(R u36 Z2017 36),Z2815,Z4115⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2276,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z551 79),(R u79 Z1599 79),Z2420,Z3666⟩,⟨Z930,(R u101 Z1892 101),(R u36 Z2657 36),Z4014⟩,⟨(R u85 Z1106 85),Z2057,Z2853,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4139,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1111 85),(R Z2063 u100 100),Z2859⟩,⟨(R u79 Z334 79),Z1326,(R u101 Z2304 101),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u12 Z570 12),(R u96 Z1640 96),(R u79 Z2427 79),Z3752⟩,⟨(R u27 Z945 27),(R u101 Z1901 101),(R u114 Z2674 114),Z4021⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4162,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1159 85),Z2135,(R Z2907 u128 128)⟩,⟨Z406,(R u96 Z1431 96),Z2340,(R Z3263 u123 123)⟩,⟨(R u14 Z684 14),(R u101 (R u65 Z1703 65) 101),(R Z2482 u128 128),Z3824⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1938 101),(R u101 (R u85 Z2736 85) 101),Z4043⟩⟩,⟨⟨(R u1 Z103 1),Z1215,Z2170,(R u121 Z2943 121)⟩,⟨(R u12 Z462 12),(R u85 Z1493 85),Z2372,Z3498⟩,⟨(R u12 Z795 12),(R u36 Z1774 36),(R (R u114 Z2591 114) u122 122),Z3913⟩,⟨Z1039,(R u101 Z1986 101),Z2795,Z4093⟩⟩,⟨⟨(R u12 Z155 12),(R u57 Z1245 57),(R Z2220 u123 123),(R u121 Z3132 121)⟩,⟨Z505,Z1544,(R Z2406 u15 15),Z3613⟩,⟨Z897,(R (R (R u36 Z1839 36) u44 44) u164 164),(R Z2641 u123 123),Z4000⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2028 36),Z2832,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4150,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1130 21),(R u57 Z2074 57),Z2875⟩,⟨Z345,(R Z1337 u122 122),(R u101 Z2313 101),Z3211⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R u96 Z1654 96) u128 128),Z2439,Z3767⟩,⟨Z959,(R u37 Z1907 37),Z2680,Z4027⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4166,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1170 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2911 u128 128)⟩,⟨(R Z429 u137 137),(R (R Z1444 u76 76) u91 91),(R u14 Z2344 14),Z3321⟩,⟨(R (R u14 Z695 14) u142 142),(R u36 Z1725 36),(R Z2486 u128 128),Z3868⟩,⟨Z1017,Z1957,Z2753,Z4047⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1219 96),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3098⟩,⟨Z469,Z1507,(R Z2379 u78 78),Z3506⟩,⟨(R u96 Z823 96),Z1791,Z2604,Z3917⟩,⟨(R u21 Z1048 21),(R u101 Z1997 101),Z2799,Z4097⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u121 Z1271 121),Z2252,(R u121 Z3144 121)⟩,⟨(R u27 (R u12 Z515 12) 27),(R (R Z1577 u15 15) u32 32),(R u79 Z2412 79),Z3641⟩,⟨(R u114 Z922 114),(R (R (R u36 Z1844 36) u44 44) u164 164),(R Z2646 u123 123),Z4007⟩,⟨(R u21 Z1080 21),Z2035,Z2840,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4154,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1141 21),(R u121 Z2093 121),(R (R Z2885 u64 64) u184 184)⟩,⟨Z370,(R u27 Z1352 27),Z2325,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z656 79),(R (R u96 Z1658 96) u128 128),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3810⟩,⟨Z981,(R u37 Z1913 37),(R u114 Z2688 114),Z4031⟩⟩,⟨⟨(R u65 Z69 65),Z1189,Z2156,(R u57 Z2926 57)⟩,⟨(R u65 Z441 65),(R u21 Z1461 21),(R u14 Z2348 14),Z3327⟩,⟨(R u79 Z773 79),(R u114 Z1755 114),(R u121 (R u114 Z2516 114) 121),Z3901⟩,⟨Z1028,(R u37 Z1961 37),(R Z2774 u50 50),Z4082⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1225 96),(R (R Z2196 u59 59) u171 171),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u12 Z473 12),(R u14 Z1519 14),Z2383,Z3522⟩,⟨(R u21 (R u1 Z847 1) 21),Z1811,(R (R Z2615 u59 59) u179 179),Z3984⟩,⟨(R u85 Z1061 85),Z2009,Z2812,Z4101⟩⟩,⟨⟨Z179,Z1305,(R (R Z2273 u76 76) u100 100),Z3178⟩,⟨(R u27 (R u12 Z522 12) 27),(R u96 Z1588 96),Z2416,Z3661⟩,⟨(R u114 Z927 114),(R u101 Z1889 101),Z2654,Z4011⟩,⟨(R u85 Z1103 85),Z2051,Z2850,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4158,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1154 u151 151),(R u121 Z2106 121),Z2895⟩,⟨Z402,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u14 Z2333 14),(R (R Z3258 u123 123) u128 128)⟩,⟨(R u14 Z674 14),(R u37 (R u1 Z1677 1) 37),Z2472,Z3820⟩,⟨Z990,(R u101 Z1934 101),(R u37 (R u21 Z2710 21) 37),Z4037⟩⟩,⟨⟨(R u1 Z90 1),(R Z1203 u32 32),(R Z2166 u122 122),(R u121 Z2939 121)⟩,⟨(R u65 Z450 65),(R u85 Z1482 85),Z2361,Z3488⟩,⟨Z777,Z1765,(R u114 Z2583 114),Z3908⟩,⟨Z1035,(R u37 Z1972 37),(R u114 Z2791 114),Z4086⟩⟩,⟨⟨(R u36 Z148 36),Z1231,Z2205,(R u57 Z3111 57)⟩,⟨(R u14 Z477 14),Z1533,Z2390,Z3546⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1819 36),Z2626,Z3996⟩,⟨(R u85 Z1066 85),Z2019,Z2823,Z4117⟩⟩,⟨⟨Z289,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2278 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z556 79),(R u96 Z1633 96),(R u79 Z2421 79),Z3668⟩,⟨Z936,(R u101 Z1894 101),(R u36 Z2664 36),Z4015⟩,⟨(R u85 Z1107 85),(R Z2058 u100 100),Z2854,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4140,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1112 85),Z2064,Z2862⟩,⟨(R u79 Z335 79),Z1328,(R u101 Z2307 101),(R (R Z3207 u122 122) u128 128)⟩,⟨(R u12 Z576 12),(R u96 Z1643 96),(R u79 Z2428 79),Z3753⟩,⟨Z946,(R u101 (R Z1904 u69 69) 101),(R u114 Z2675 114),Z4023⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4163,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1166 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2908⟩,⟨(R u1 Z408 1),(R u96 Z1433 96),Z2341,Z3317⟩,⟨(R u14 Z685 14),(R u101 (R u65 Z1704 65) 101),Z2483,Z3825⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1939 101),(R u101 (R u85 Z2742 85) 101),Z4044⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1216 96),Z2181,(R u121 Z2944 121)⟩,⟨(R u12 Z463 12),Z1496,Z2376,Z3500⟩,⟨(R u96 (R u79 Z811 79) 96),(R u36 Z1775 36),(R (R u114 Z2592 114) u122 122),Z3914⟩,⟨Z1041,(R u101 Z1987 101),(R u114 Z2796 114),Z4094⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u57 (R u27 Z1248 27) 57),(R Z2221 u123 123),(R u121 Z3137 121)⟩,⟨(R (R Z506 u76 76) u78 78),Z1553,(R Z2408 u15 15),Z3632⟩,⟨(R Z906 u50 50),(R (R (R u36 Z1840 36) u44 44) u164 164),(R Z2642 u123 123),Z4003⟩,⟨Z1076,(R u36 Z2029 36),Z2837,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1131 21),(R u57 Z2076 57),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u79 Z346 79),(R Z1338 u122 122),(R u101 Z2316 101),Z3225⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R u96 Z1655 96) u128 128),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3769⟩,⟨Z968,(R u37 Z1908 37),Z2682,Z4028⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4167,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1171 85),Z2144,(R u57 Z2923 57)⟩,⟨(R u65 Z434 65),(R u21 Z1449 21),(R u14 Z2345 14),Z3322⟩,⟨(R u79 Z762 79),(R u36 Z1727 36),(R Z2487 u128 128),Z3898⟩,⟨Z1020,Z1958,Z2767,Z4048⟩⟩,⟨⟨(R u65 Z125 65),Z1221,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨(R u14 (R u12 Z470 12) 14),(R u14 Z1510 14),(R Z2380 u78 78),Z3517⟩,⟨Z830,Z1808,Z2606,Z3981⟩,⟨(R u21 Z1057 21),(R u101 Z1998 101),Z2803,Z4098⟩⟩,⟨⟨(R u36 Z160 36),(R u121 Z1280 121),Z2255,(R u121 Z3150 121)⟩,⟨(R u12 Z516 12),(R u96 (R u79 Z1582 79) 96),Z2413,Z3644⟩,⟨Z923,(R u37 Z1875 37),Z2647,Z4008⟩,⟨(R u21 Z1081 21),Z2045,Z2841,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4155,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1142 21),(R u121 Z2096 121),Z2886⟩,⟨Z373,(R u27 Z1353 27),Z2329,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z657 79),Z1659,Z2462,Z3813⟩,⟨(R Z983 u91 91),(R Z1931 u166 166),Z2691,Z4032⟩⟩,⟨⟨(R u65 Z70 65),Z1192,Z2158,(R u57 Z2927 57)⟩,⟨(R u65 Z443 65),(R Z1470 u157 157),(R u14 Z2349 14),Z3328⟩,⟨(R u79 Z774 79),(R u114 Z1757 114),(R u114 Z2577 114),Z3904⟩,⟨Z1029,(R u37 Z1969 37),(R Z2776 u50 50),Z4083⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1226 96),Z2198,(R (R Z3104 u122 122) u128 128)⟩,⟨(R u12 Z474 12),(R u14 Z1520 14),Z2385,Z3524⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1813 u100 100),(R (R Z2616 u59 59) u179 179),Z3990⟩,⟨(R u85 Z1062 85),Z2011,Z2813,Z4102⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2274 u76 76) u100 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z528 27),(R u96 (R u79 Z1589 79) 96),(R u79 Z2417 79),Z3663⟩,⟨(R u114 Z928 114),(R u101 Z1890 101),(R u36 Z2655 36),Z4012⟩,⟨(R u85 Z1104 85),Z2052,Z2851,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4159,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1156 85),Z2112,Z2897⟩,⟨Z403,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2335,(R (R Z3259 u123 123) u128 128)⟩,⟨(R u14 Z675 14),(R u37 (R u1 Z1678 1) 37),Z2474,Z3821⟩,⟨Z992,(R u101 Z1935 101),(R u37 (R u21 Z2716 21) 37),Z4039⟩⟩,⟨⟨(R u1 Z91 1),(R Z1206 u32 32),(R Z2167 u122 122),(R u121 Z2940 121)⟩,⟨Z455,(R u85 Z1484 85),Z2366,Z3491⟩,⟨(R u14 (R u12 Z788 12) 14),(R u36 Z1770 36),(R u114 Z2586 114),Z3909⟩,⟨Z1036,(R u37 Z1974 37),(R u114 Z2792 114),Z4089⟩⟩,⟨⟨(R u12 Z149 12),Z1235,Z2211,(R u57 Z3112 57)⟩,⟨(R u14 Z478 14),(R u96 Z1537 96),Z2394,Z3609⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1822 36),Z2630,Z3997⟩,⟨(R u85 Z1068 85),(R u36 Z2022 36),Z2824,Z4118⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z1316,(R u37 Z2281 37),Z3192⟩,⟨(R (R Z562 u76 76) u91 91),(R u96 Z1634 96),(R u79 Z2424 79),Z3670⟩,⟨(R u27 Z941 27),(R u101 Z1895 101),Z2665,Z4016⟩,⟨(R u85 Z1108 85),(R Z2059 u100 100),Z2855,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4148,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1128,(R u57 Z2067 57),Z2863⟩,⟨Z336,Z1331,(R u101 Z2310 101),(R Z3209 u122 122)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u96 Z1644 96),Z2435,Z3756⟩,⟨(R u27 Z954 27),Z1905,(R u114 Z2677 114),Z4024⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4164,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1167 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z2909 u128 128)⟩,⟨(R u1 Z415 1),Z1435,(R u14 Z2342 14),Z3318⟩,⟨(R u14 Z687 14),Z1712,(R Z2484 u128 128),Z3854⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1940 101),(R u101 (R u85 Z2745 85) 101),Z4045⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1217 96),Z2183,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u14 Z465 14),Z1500,(R Z2377 u78 78),Z3501⟩,⟨(R u79 Z812 79),Z1782,(R (R u114 Z2593 114) u122 122),Z3915⟩,⟨(R u21 Z1044 21),(R u101 Z1995 101),(R u114 Z2797 114),Z4095⟩⟩,⟨⟨(R u36 Z157 36),(R u57 (R u27 Z1251 27) 57),(R Z2222 u123 123),(R u121 Z3138 121)⟩,⟨(R (R Z507 u76 76) u78 78),(R u27 Z1566 27),Z2409,Z3635⟩,⟨(R Z908 u50 50),(R (R (R u36 Z1842 36) u44 44) u164 164),(R Z2644 u123 123),Z4004⟩,⟨(R u21 Z1077 21),(R u36 Z2030 36),Z2838,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4152,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1133 21),(R u57 Z2080 57),(R (R Z2881 u64 64) u184 184)⟩,⟨(R Z349 u69 69),(R Z1339 u122 122),(R u101 Z2320 101),Z3227⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R u96 Z1656 96) u128 128),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3773⟩,⟨Z969,(R u37 Z1910 37),(R u114 Z2684 114),Z4029⟩⟩,⟨⟨(R u65 Z67 65),Z1180,Z2145,(R u57 Z2924 57)⟩,⟨(R u65 Z437 65),(R u21 Z1452 21),Z2346,Z3323⟩,⟨(R u79 Z771 79),Z1730,Z2488,Z3899⟩,⟨Z1022,(R u37 Z1959 37),Z2768,Z4049⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1222 96),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨(R u14 (R u12 Z471 12) 14),(R u14 Z1517 14),(R Z2381 u78 78),Z3519⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,Z2610,Z3982⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1999 101),Z2806,Z4099⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R Z1282 u91 91),Z2261,Z3155⟩,⟨(R u27 (R u12 Z520 12) 27),(R u96 Z1583 96),Z2414,Z3645⟩,⟨(R u114 Z924 114),(R u37 Z1880 37),Z2652,Z4009⟩,⟨(R u21 Z1083 21),Z2046,Z2842,Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4156,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1143 21),(R u121 Z2100 121),Z2888⟩,⟨Z400,(R u27 Z1355 27),Z2330,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 (R u1 Z1666 1) 37),Z2466,Z3816⟩,⟨(R Z988 u91 91),(R u101 Z1932 101),(R Z2698 u100 100),Z4033⟩⟩,⟨⟨(R u65 Z71 65),Z1195,Z2161,(R u57 Z2928 57)⟩,⟨(R u65 Z446 65),(R u85 Z1475 85),Z2356,Z3372⟩,⟨(R u79 Z775 79),(R u114 Z1758 114),(R u114 Z2579 114),Z3905⟩,⟨Z1030,(R u37 Z1970 37),(R Z2778 u50 50),Z4084⟩⟩,⟨⟨(R u65 Z130 65),Z1227,Z2200,Z3105⟩,⟨(R u12 Z475 12),(R u96 Z1527 96),Z2387,Z3525⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1814 u100 100),(R (R Z2618 u59 59) u179 179),Z3991⟩,⟨(R u85 Z1064 85),(R u36 Z2016 36),Z2814,Z4114⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2275 u76 76) u100 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z532 27),(R u79 Z1595 79),(R u79 Z2418 79),Z3665⟩,⟨(R u114 Z929 114),(R u101 Z1891 101),Z2656,Z4013⟩,⟨(R u85 Z1105 85),Z2053,Z2852,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4160,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1157 85),Z2117,Z2901⟩,⟨Z404,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u14 Z2336 14),(R (R Z3260 u123 123) u128 128)⟩,⟨(R u14 Z677 14),(R u101 (R u65 Z1692 65) 101),Z2476,Z3822⟩,⟨Z995,(R u101 Z1936 101),(R u37 (R u21 Z2719 21) 37),Z4040⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1213 96),(R Z2168 u122 122),(R u121 Z2941 121)⟩,⟨Z459,(R u85 Z1487 85),Z2367,Z3495⟩,⟨(R u14 (R u12 Z790 12) 14),(R u36 Z1771 36),(R (R u114 Z2588 114) u122 122),Z3911⟩,⟨Z1037,(R Z1983 u167 167),Z2793,Z4090⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u57 (R u27 Z1239 27) 57),(R Z2217 u123 123),(R u57 Z3117 57)⟩,⟨Z479,(R u96 Z1539 96),Z2399,Z3610⟩,⟨Z883,(R u36 Z1825 36),Z2636,Z3998⟩,⟨(R u85 Z1069 85),(R u36 Z2023 36),Z2829,Z4119⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1322,(R u37 Z2287 37),Z3193⟩,⟨(R u12 Z566 12),(R u96 Z1637 96),Z2425,Z3689⟩,⟨Z943,(R u101 Z1896 101),(R u36 Z2666 36),Z4017⟩,⟨(R u85 Z1109 85),(R Z2060 u100 100),Z2856,Z4137⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
