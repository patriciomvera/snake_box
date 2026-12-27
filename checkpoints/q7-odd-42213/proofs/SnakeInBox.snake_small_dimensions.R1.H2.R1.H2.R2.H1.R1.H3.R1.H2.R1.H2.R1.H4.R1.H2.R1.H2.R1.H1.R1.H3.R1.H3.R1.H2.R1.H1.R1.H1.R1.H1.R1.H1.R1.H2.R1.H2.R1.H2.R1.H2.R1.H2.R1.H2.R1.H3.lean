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
private def s2596744 : Store4 := (node (node (node (node (node (lf 548869) (lf 11879686313) (lf 139103322218715) (lf 10939924496)) (node (lf 927837190414786694) (lf 139100905971885) (lf 468430992672604198) (lf 14228676692)) (node (lf 6241624085) (lf 1695939) (lf 140203773452495) (lf 6241624085)) (node (lf 128105521160329) (lf 5704933395) (lf 140203706269886) (lf 128105521160329))) (node (node (lf 4630585349) (lf 32988906012708) (lf 12913153249393756520526) (lf 11275624488)) (node (lf 10403094675) (lf 104466222612656) (lf 16712016103) (lf 17047249022)) (node (lf 1843361) (lf 14832738501) (lf 1085498367919587536) (lf 1843361)) (node (lf 1925295) (lf 118761551593620) (lf 3162407) (lf 1925295))) (node (node (lf 4765048839) (lf 4161159206) (lf 53332690051153) (lf 16107462768)) (node (lf 117110136283269) (lf 46734412128261) (lf 68727060930637) (lf 138552827412566)) (node (lf 99517145063557) (lf 4058707078566841466894) (lf 2089191) (lf 99517145063557)) (node (lf 15906218125) (lf 136904298930391) (lf 3178821) (lf 15906218125))) (node (node (lf 2751602697) (lf 12819325083) (lf 15906709701) (lf 136350717116456)) (node (lf 2214780937) (lf 5436399685) (lf 69826572574823) (lf 16108052592)) (node (lf 127005338443943) (lf 7584096337) (lf 68727664771132) (lf 127005338443943)) (node (lf 16040583343) (lf 68725987057755) (lf 3342687) (lf 16040583343)))) (node (node (node (lf 1204357) (lf 11879653521) (lf 139103322218701) (lf 13087408144)) (node (lf 44533509529617) (lf 1432213954964701230) (lf 1908841) (lf 15033983072)) (node (lf 855771900466610318) (lf 1925339) (lf 8855513644349823500462) (lf 855771900466610318)) (node (lf 8560118005452542083208) (lf 1744981) (lf 3227907) (lf 8560118005452542083208))) (node (node (lf 9463472261) (lf 103916265447573) (lf 140202833862875) (lf 1335363)) (node (lf 3556941843) (lf 103366442483872) (lf 16175145129) (lf 14227955796)) (node (lf 319523) (lf 14832738445) (lf 1085498367650955440) (lf 319523)) (node (lf 4094042157) (lf 52232641470535) (lf 3326247) (lf 4094042157))) (node (node (lf 11208351879) (lf 12416622761) (lf 53332488618016) (lf 17046683683)) (node (lf 188435) (lf 954875284410613892) (lf 13429734148749316948012) (lf 15772418144)) (node (lf 12148056197) (lf 16040714439) (lf 16712016057) (lf 12148056197)) (node (lf 4228259887) (lf 136354476007638) (lf 3162443) (lf 4228259887))) (node (node (lf 92918464454791) (lf 68723570860085) (lf 15839592644) (lf 13087703092)) (node (lf 2147663880) (lf 57179973926980) (lf 69826572574767) (lf 16913358972)) (node (lf 1384489) (lf 101553901350691461298487312) (lf 16980476092) (lf 1384489)) (node (lf 62125695688745) (lf 8389369947) (lf 3178861) (lf 62125695688745)))) (node (node (node (lf 1335431) (lf 8855234388183685070992) (lf 1826911) (lf 126453501706256)) (node (lf 7674638256168252850316) (lf 17114325167) (lf 8121032807) (lf 1597547)) (node (lf 999903581619536014) (lf 6241787981) (lf 62129856946225) (lf 999903581619536014)) (node (lf 876603) (lf 414377900465750036) (lf 3326211) (lf 876603))) (node (node (lf 13221601413) (lf 103366442524820) (lf 140202833862863) (lf 14362632278)) (node (lf 434197) (lf 680003) (lf 1925227) (lf 138552693194836)) (node (lf 1368227) (lf 5436465223) (lf 1007667) (lf 1368227)) (node (lf 7315365933) (lf 51682885648406) (lf 3260715) (lf 7315365933))) (node (node (lf 13356032135) (lf 136351858458792) (lf 123709890896033) (lf 13087604776)) (node (lf 712727) (lf 6912925767) (lf 16175177901) (lf 139653010145376)) (node (lf 56628003282983) (lf 8781650092566125265038) (lf 8389615707) (lf 56628003282983)) (node (lf 7449468967) (lf 6241869907) (lf 3293515) (lf 7449468967))) (node (node (lf 9887797121270329483268) (lf 8389107765) (lf 129757942939812) (lf 126455917625396)) (node (lf 14698111123) (lf 57179973910536) (lf 110621361578709332567638062) (lf 138554572243056)) (node (lf 468400752277372964) (lf 123709085556881) (lf 2089087) (lf 468400752277372964)) (node (lf 11215841098488869093392) (lf 68725987057741) (lf 3211631) (lf 11215841098488869093392)))) (node (node (node (lf 873787397950718084) (lf 483379) (lf 69825498701911) (lf 136349106503696)) (node (lf 5570207763) (lf 12819341489) (lf 66528037642281) (lf 16644595832)) (node (lf 6509830161) (lf 7315628109) (lf 508967238281003056) (lf 6509830161)) (node (lf 1532077) (lf 119311307415701) (lf 3277083) (lf 1532077))) (node (node (lf 2617319431) (lf 4228276263) (lf 17114587355) (lf 1925155)) (node (lf 5704687637) (lf 1613893) (lf 1007723) (lf 14362173526)) (node (lf 10773096719422698307588) (lf 7449731143) (lf 67076786634802) (lf 10773096719422698307588)) (node (lf 11611185293) (lf 14564384919) (lf 3211569) (lf 11611185293))) (node (node (lf 2751537159) (lf 4228341787) (lf 1013431976714698912) (lf 126455112319016)) (node (lf 14429642887) (lf 127008023109831) (lf 16980484269) (lf 136354877866086)) (node (lf 6912598055) (lf 62128917192783) (lf 2072701) (lf 6912598055)) (node (lf 11879702695) (lf 14832853147) (lf 3211615) (lf 11879702695))) (node (node (lf 13892722831) (lf 139100906021045) (lf 56631493189671) (lf 136351522422836)) (node (lf 4093861909) (lf 1695949) (lf 132507192058031) (lf 139654889193596)) (node (lf 128104984289445) (lf 1008921229322190992) (lf 69827176546398) (lf 128104984289445)) (node (lf 132503030849705) (lf 6241820749) (lf 3342703) (lf 132503030849705))))) (node (node (node (node (lf 155655) (lf 132503030833321) (lf 139103053766869) (lf 92368640737296)) (node (lf 1187857) (lf 1564735) (lf 495453140528185382) (lf 14362001475)) (node (lf 270233571573268492) (lf 1794255) (lf 140203773452463) (lf 270233571573268492)) (node (lf 6789194545579406164104) (lf 6107619411) (lf 3162371) (lf 6789194545579406164104))) (node (node (lf 2483200005) (lf 32988906012692) (lf 12913288357932669026382) (lf 12080021539)) (node (lf 10403111059) (lf 104466222612640) (lf 15638257833) (lf 117661971955796)) (node (lf 15100813457) (lf 15906480325) (lf 1085498367919587504) (lf 15100813457)) (node (lf 1053944579064430754) (lf 120960574849172) (lf 3211559) (lf 1053944579064430754))) (node (node (lf 10134560903) (lf 4161159190) (lf 53332622934096) (lf 16643981347)) (node (lf 98966046916740) (lf 11953868503918561476612) (lf 68727060930605) (lf 139652339056726)) (node (lf 12148088997) (lf 14027448519) (lf 2089175) (lf 12148088997)) (node (lf 8707709976289488437388) (lf 136904298930389) (lf 3227973) (lf 8707709976289488437388))) (node (node (lf 139273) (lf 104466222637210) (lf 15906709669) (lf 138549740404776)) (node (lf 2214764553) (lf 4765294601) (lf 62129856897103) (lf 16643981419)) (node (lf 127004935774343) (lf 6510223377) (lf 68726725247036) (lf 127004935774343)) (node (lf 16040452239) (lf 6510321755) (lf 3195235) (lf 16040452239)))) (node (node (node (lf 1335429) (lf 16174686377) (lf 139103053717709) (lf 116557896908816)) (node (lf 6493974569610265067656) (lf 1564859) (lf 66528037642343) (lf 15435874371)) (node (lf 999887088542466190) (lf 1053962173398220994) (lf 9372022478413690945710) (lf 999887088542466190)) (node (lf 8560118009301034123400) (lf 50583239802948) (lf 3252619) (lf 8560118009301034123400))) (node (node (lf 10000343173) (lf 101716973625493) (lf 15101321435) (lf 1597603)) (node (lf 5704425491) (lf 1597507) (lf 16712016041) (lf 15772319828)) (node (lf 417827) (lf 15906480269) (lf 1085497268139327664) (lf 417827)) (node (lf 7315267629) (lf 52232641470487) (lf 3162411) (lf 7315267629))) (node (node (lf 13355835527) (lf 16711622837) (lf 123710025179345) (lf 17046986878)) (node (lf 5838659603) (lf 1630279) (lf 13429788191944845393964) (lf 131956428636256)) (node (lf 6641602578041397330052) (lf 13893165199) (lf 16711884985) (lf 6641602578041397330052)) (node (lf 7449485359) (lf 136354476007636) (lf 3195211) (lf 7449485359))) (node (node (lf 92918464454789) (lf 8389107771) (lf 15839592612) (lf 116560312827956)) (node (lf 2147647496) (lf 43985163288584) (lf 69826438291535) (lf 17046683755)) (node (lf 26940786663461) (lf 132506252353743) (lf 16980345020) (lf 26940786663461)) (node (lf 62125695688721) (lf 53332555767885) (lf 3244397) (lf 62125695688721)))) (node (node (node (lf 1597575) (lf 434227) (lf 53332690034775) (lf 9664552976)) (node (lf 7674638256168252850312) (lf 2089151) (lf 66527500754985) (lf 16107044931)) (node (lf 1318945) (lf 7315529805) (lf 62129856716849) (lf 1318945)) (node (lf 10994736881380318609442) (lf 50583239688212) (lf 3350935) (lf 10994736881380318609442))) (node (node (lf 13221666949) (lf 101167217803412) (lf 15101321423) (lf 15033720928)) (node (lf 696341) (lf 811075) (lf 893035) (lf 139652204838996)) (node (lf 1351717) (lf 6376005711) (lf 811091) (lf 1351717)) (node (lf 11879686309) (lf 47834259308566) (lf 3309867) (lf 11879686309))) (node (node (lf 1122313) (lf 4228358203) (lf 1013431976714764496) (lf 116559507521576)) (node (lf 5838659603) (lf 5839052807) (lf 139104396091597) (lf 15435915366)) (node (lf 2751782919) (lf 1712209) (lf 8389615675) (lf 2751782919)) (node (lf 4228243471) (lf 6376087635) (lf 3342667) (lf 4228243471))) (node (node (lf 112161729912964) (lf 8389107757) (lf 1892455) (lf 12080472116)) (node (lf 119859250946194) (lf 630851) (lf 110621361574202983892762670) (lf 139654083887216)) (node (lf 468396903785332744) (lf 132505178579089) (lf 69827243663455) (lf 468396903785332744)) (node (lf 11216124826914795126800) (lf 6510321741) (lf 3244399) (lf 11216124826914795126800)))) (node (node (node (lf 1089541) (lf 417811) (lf 69825498701903) (lf 138548129792016)) (node (lf 3422740499) (lf 12819308721) (lf 7584161833) (lf 16912449603)) (node (lf 6509830161) (lf 14027432133) (lf 508967238012370992) (lf 6509830161)) (node (lf 1925293) (lf 121510330671253) (lf 3178789) (lf 1925293))) (node (node (lf 4764803079) (lf 4228276247) (lf 14967038159) (lf 1335403)) (node (lf 3556941829) (lf 5704884293) (lf 1941739) (lf 15772336214)) (node (lf 10773132750418740527108) (lf 5302181903) (lf 2089209) (lf 10773132750418740527108)) (node (lf 15906218149) (lf 999917878962077846) (lf 3244351) (lf 15906218149))) (node (node (lf 2751537157) (lf 8254906427) (lf 1013431976446263456) (lf 11275165736)) (node (lf 117657878806662) (lf 118211393151111) (lf 15906480301) (lf 138553901154406)) (node (lf 6912532487) (lf 6510223437) (lf 68726792364093) (lf 6912532487)) (node (lf 11879702671) (lf 14967070875) (lf 3244383) (lf 11879702671))) (node (node (lf 113811198713999) (lf 12685058221) (lf 61029808136231) (lf 138550545711156)) (node (lf 4093911061) (lf 1679555) (lf 140203907735759) (lf 4093911061)) (node (lf 101716168319113) (lf 1080978823360118928) (lf 69827176546366) (lf 101716168319113)) (node (lf 11879702673) (lf 8389369941) (lf 3252619) (lf 11879702673))))) (node (node (node (node (lf 9518817198302440767492) (lf 11879686289) (lf 123709890928845) (lf 98965710602256)) (node (lf 44531361882121) (lf 8523341883) (lf 495452590436827174) (lf 14362894422)) (node (lf 414348759649124364) (lf 1925327) (lf 140203773255855) (lf 414348759649124364)) (node (lf 8560118009301034123428) (lf 5839151123) (lf 3187075) (lf 8560118009301034123428))) (node (node (lf 4630683653) (lf 29140413874196) (lf 12913288357382577635406) (lf 12080930868)) (node (lf 1220629) (lf 104466222547104) (lf 132506789404841) (lf 123159530176596)) (node (lf 1335331) (lf 13758931085) (lf 8892402629997261095088) (lf 1335331)) (node (lf 1417261) (lf 990910679573102740) (lf 3227943) (lf 1417261))) (node (node (lf 11208302727) (lf 3355754518) (lf 53332622934048) (lf 16644333688)) (node (lf 116558232961156) (lf 14295867589) (lf 62129722466349) (lf 126458870415456)) (node (lf 11342749829) (lf 14966989007) (lf 1892567) (lf 11342749829)) (node (lf 1433647) (lf 123159866687700) (lf 3293509) (lf 1433647))) (node (node (lf 2751602697) (lf 1548349) (lf 15637979301) (lf 139649252048936)) (node (lf 2147663892) (lf 5436399625) (lf 62129856897071) (lf 16644923512)) (node (lf 783718705347707014) (lf 7583965201) (lf 139104127525053) (lf 783718705347707014)) (node (lf 8781505959783715618958) (lf 68725718605909) (lf 3228003) (lf 8781505959783715618958)))) (node (node (node (lf 1597573) (lf 132503030800529) (lf 1008927827197329612) (lf 117657408552976)) (node (lf 7674566190327676371080) (lf 17114325179) (lf 7584161895) (lf 15436636262)) (node (lf 999903581619568790) (lf 1679437) (lf 1974385) (lf 999903581619568790)) (node (lf 8560118009301034107016) (lf 50583239802900) (lf 3260675) (lf 8560118009301034107016))) (node (node (lf 13221568645) (lf 103915996881045) (lf 123710025162959) (lf 14228414548)) (node (lf 3556941843) (lf 565315) (lf 136905372803241) (lf 131955623329876)) (node (lf 811043) (lf 8707854109071898083468) (lf 1007715) (lf 811043)) (node (lf 4094009381) (lf 52232641372183) (lf 3195179) (lf 4094009381))) (node (node (lf 11208417415) (lf 136901614280873) (lf 123709890961617) (lf 98967321215016)) (node (lf 188423) (lf 5839118407) (lf 16980517101) (lf 136354475212896)) (node (lf 1368103) (lf 16040845519) (lf 136904768684216) (lf 1368103)) (node (lf 4228243495) (lf 1794139) (lf 3244363) (lf 4228243495))) (node (node (lf 79174032212100) (lf 4094074925) (lf 15570862244) (lf 117659824472116)) (node (lf 1269787) (lf 57179302821896) (lf 69826438291503) (lf 17047576702)) (node (lf 22542605918217) (lf 123709085573265) (lf 139104060407996) (lf 22542605918217)) (node (lf 62125695672361) (lf 68725987057749) (lf 3309933) (lf 62125695672361)))) (node (node (node (lf 1335443) (lf 3959857203) (lf 69825498701915) (lf 15771762704)) (node (lf 7674638256168252833928) (lf 17114325179) (lf 7047274537) (lf 16107724912)) (node (lf 270353) (lf 6241755205) (lf 62129722499121) (lf 270353)) (node (lf 1433773) (lf 121510599237829) (lf 3178765) (lf 1433773))) (node (node (lf 13221798021) (lf 103366241058964) (lf 17114603743) (lf 15435874339)) (node (lf 3556941829) (lf 1614019) (lf 909419) (lf 123159664394326)) (node (lf 29140078370853) (lf 7449747535) (lf 811059) (lf 29140078370853)) (node (lf 11879686285) (lf 51682885550102) (lf 3326251) (lf 11879686285))) (node (node (lf 2751537159) (lf 4094124083) (lf 8302034753247350751392) (lf 117659019165736)) (node (lf 5838659591) (lf 6912794631) (lf 139104396091565) (lf 15772467302)) (node (lf 6912548903) (lf 6510223439) (lf 8523833435) (lf 6912548903)) (node (lf 7449600047) (lf 4501428942933745877018) (lf 3178833) (lf 7449600047))) (node (node (lf 9731956871) (lf 12685107381) (lf 57731273252903) (lf 15772057652)) (node (lf 2214813717) (lf 745549) (lf 140203907735783) (lf 138555109113976)) (node (lf 468400752277372936) (lf 132506252353681) (lf 69827243532351) (lf 468400752277372936)) (node (lf 11879702697) (lf 8389402717) (lf 3260783) (lf 11879702697)))) (node (node (node (lf 1409359877) (lf 1482805) (lf 69825364451415) (lf 139647641436176)) (node (lf 3025491222364862709779) (lf 12685090993) (lf 8121032745) (lf 16913031292)) (node (lf 1319057) (lf 14832771277) (lf 508966138500743216) (lf 1319057)) (node (lf 1433763) (lf 120960776315076) (lf 3227941) (lf 1433763))) (node (node (lf 2617434119) (lf 3422871575) (lf 17114587343) (lf 1925283)) (node (lf 5704687637) (lf 5167947781) (lf 1958123) (lf 131955757547606)) (node (lf 99517413531813) (lf 7449862223) (lf 2040039) (lf 99517413531813)) (node (lf 12684992653) (lf 123709622509781) (lf 3277119) (lf 12684992653))) (node (node (lf 73733) (lf 4501284810151336230938) (lf 1013430876934635680) (lf 15771959336)) (node (lf 2214780949) (lf 127008023044231) (lf 9298240007368015970476) (lf 139653412798566)) (node (lf 88859811084653856798556166) (lf 7583965261) (lf 68727664902236) (lf 88859811084653856798556166)) (node (lf 12819226791) (lf 122060556427418) (lf 3293535) (lf 12819226791))) (node (node (lf 11745222791) (lf 16980091061) (lf 495453140528414790) (lf 139650057355316)) (node (lf 6241394709) (lf 1794253) (lf 140203907735727) (lf 6241394709)) (node (lf 128105521160357) (lf 5839167571) (lf 69827176415294) (lf 128105521160357)) (node (lf 16174686383) (lf 8389369933) (lf 3187075) (lf 16174686383))))) (node (node (node (node (lf 1106053) (lf 16174686381) (lf 139103322218709) (lf 9664225296)) (node (lf 26940249612297) (lf 8523341871) (lf 1071984270166769830) (lf 15033172035)) (node (lf 414364153214615564) (lf 1794243) (lf 9372026984762366017710) (lf 414364153214615564)) (node (lf 8560081976655523119240) (lf 102157552558725185994768402) (lf 3195139) (lf 8560081976655523119240))) (node (node (lf 4630814725) (lf 32988905898004) (lf 123710025195735) (lf 1597475)) (node (lf 172051) (lf 104465954111648) (lf 16712081641) (lf 126458065109076)) (node (lf 303139) (lf 15906611405) (lf 1085498367919390896) (lf 303139)) (node (lf 3288703013) (lf 1761367) (lf 3309863) (lf 3288703013))) (node (node (lf 13355786375) (lf 4161060886) (lf 53332622835744) (lf 16912769148)) (node (lf 1237015) (lf 14295801989) (lf 13429788193594314408012) (lf 15033262176)) (node (lf 12148121765) (lf 16040730831) (lf 2039929) (lf 12148121765)) (node (lf 3288719399) (lf 136354006221012) (lf 3342661) (lf 3288719399))) (node (node (lf 335881) (lf 4094124085) (lf 15906414757) (lf 12080144436)) (node (lf 1476558856) (lf 5436383241) (lf 69826572574799) (lf 16912449643)) (node (lf 1035923583015338118) (lf 62128917192721) (lf 16980476124) (lf 1035923583015338118)) (node (lf 1450033) (lf 6241869909) (lf 3309923) (lf 1450033)))) (node (node (node (lf 1204359) (lf 16174686353) (lf 1135030266232520908) (lf 123154966773776)) (node (lf 7674638247921714299016) (lf 1564847) (lf 62129454243881) (lf 1925187)) (node (lf 999903581619568782) (lf 5436448837) (lf 62129856946257) (lf 999903581619568782)) (node (lf 385069) (lf 46734747664404) (lf 3293443) (lf 385069))) (node (node (lf 10000375941) (lf 103366442524836) (lf 15101321431) (lf 14362001443)) (node (lf 172037) (lf 581699) (lf 1117024664621465768) (lf 136353669906516)) (node (lf 1351843) (lf 1695823) (lf 1007699) (lf 1351843)) (node (lf 7315234853) (lf 51682885648454) (lf 3244331) (lf 7315234853))) (node (node (lf 13355901063) (lf 16711622825) (lf 123709890961569) (lf 11274838056)) (node (lf 5838659591) (lf 6912860231) (lf 16175177933) (lf 138553498501216)) (node (lf 3154452519) (lf 16040714383) (lf 8523849851) (lf 3154452519)) (node (lf 3154436111) (lf 6376104027) (lf 3260747) (lf 3154436111))) (node (node (lf 92368171745412) (lf 68723570810925) (lf 15839297700) (lf 123157382692916)) (node (lf 1270064576834265106) (lf 57179973926920) (lf 110620845065368920025317422) (lf 136355548954736)) (node (lf 26940786663433) (lf 132506252353741) (lf 139104060407996) (lf 26940786663433)) (node (lf 62125695639569) (lf 6510321749) (lf 3342701) (lf 62125695639569)))) (node (node (node (lf 1597587) (lf 3557187603) (lf 53332690001999) (lf 131951059927056)) (node (lf 1543675923) (lf 17114325167) (lf 8121098345) (lf 16643981379)) (node (lf 794657) (lf 7315497029) (lf 508967238281003088) (lf 794657)) (node (lf 1417379) (lf 121510599237781) (lf 3244301) (lf 1417379))) (node (node (lf 1105927) (lf 846777897163456660) (lf 14967070935) (lf 15436374118)) (node (lf 5704425477) (lf 1630403) (lf 876643) (lf 126458199326806)) (node (lf 29139809902597) (lf 6375989319) (lf 679987) (lf 29139809902597)) (node (lf 15906250925) (lf 423386199232135190) (lf 3178801) (lf 15906250925))) (node (node (lf 73735) (lf 4228341811) (lf 1013431976714764448) (lf 123156577386536)) (node (lf 14429642899) (lf 56630687883271) (lf 16980484301) (lf 131956831289446)) (node (lf 56627600613383) (lf 7583965263) (lf 8523833403) (lf 56627600613383)) (node (lf 4058562945784431820814) (lf 14967087323) (lf 3277139) (lf 4058562945784431820814))) (node (node (lf 11745239183) (lf 16980091067) (lf 61029808365639) (lf 131953475846196)) (node (lf 4093911067) (lf 12175328519692063703106) (lf 132507192058063) (lf 139654620758136)) (node (lf 468400752277356552) (lf 1080987069898670284) (lf 69826438225983) (lf 468400752277356552)) (node (lf 97318524493969) (lf 68725718556749) (lf 3285391) (lf 97318524493969)))) (node (node (node (lf 2483101701) (lf 33538661720085) (lf 69825364418639) (lf 11274616867)) (node (lf 10134659219) (lf 855787295642878112) (lf 16175145191) (lf 17046683715)) (node (lf 15100813457) (lf 15906513101) (lf 132507057856721) (lf 15100813457)) (node (lf 1532079) (lf 120960776315028) (lf 3309861) (lf 1532079))) (node (node (lf 4764917767) (lf 4228177943) (lf 1843297) (lf 16107044899)) (node (lf 117110136283283) (lf 5704818693) (lf 1941613) (lf 136353804124246)) (node (lf 11611218085) (lf 7449731087) (lf 2040023) (lf 11611218085)) (node (lf 15906349229) (lf 136903762043093) (lf 3350935) (lf 15906349229))) (node (node (lf 2751537157) (lf 12685107355) (lf 13060772241828601151522) (lf 131952670539816)) (node (lf 1543675913) (lf 1035941177349128326) (lf 1957999) (lf 16107044971)) (node (lf 96218610196615) (lf 62128917192781) (lf 68727664902204) (lf 96218610196615)) (node (lf 11745419407) (lf 1810525) (lf 3318163) (lf 11745419407))) (node (node (lf 13892706439) (lf 16980091053) (lf 495453140528414758) (lf 14227767363)) (node (lf 6241624097) (lf 1925325) (lf 132507191861423) (lf 6241624097)) (node (lf 128105521225897) (lf 6107603027) (lf 69826371108926) (lf 128105521225897)) (node (lf 132503030849681) (lf 123709890978005) (lf 3219847) (lf 132503030849681))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x39237dc2d1075d 0x153c2be46fd8172 0x1c061be83b08dff 0x1c0e2ae852f0715) (w 0xa3614682910345 0x88a382c52f0af9 0x1c2610987078172 0x902385c2d10769)) (q (w 0x4e40c98287029e 0x16142c5859b0b5e 0x1c3600285830b12 0x15ea387c0d101c9) (w 0x13342b3471189c2 0x1c5629882428e27 0x1c5e219842b0615 0x90a38cc5370761))) (q (q (w 0xdf41c6471b8426 0x1c7e05882228e3b 0x1c8633b84cd0cf5 0x68a391c1210d9d) (w 0x1b32145c28b051e 0x17fc2e547258242 0x1ca613e856a8e4f 0x1cae090843508ad)) (q (w 0x146a396c5430cf9 0x14bc2bc472f8916 0x68a399c3af0e63 0x73c12047358402) (w 0x82c15441cf83a6 0x1cde109822483a7 0x1ce629d853f0d85 0x8ba39dc4cd0add)))) (q (q (q (w 0x177c2e8473d8286 0x1cfe0c982f70b66 0xcee19d833f0e65 0x15aa19fc20b0541) (w 0x41408183df04ca 0x64c2c985b48207 0x16d61498110820b 0x1a6632286990031)) (q (w 0x632399c419088d 0x15f23a0c1430416 0x28408447438aaa 0x1d1629b838e8213) (w 0x15aa2d9c5b30325 0x10d42da4747880e 0x9c42b045b58242 0x12fc235474987ea))) (q (q (w 0x1d362a785608e97 0x8823a7c2c50739 0x14c42b047518426 0x1d5620c83ae8ea7) (w 0x10643abc361088d 0xbdc39385f08eb3 0x84c120475b89de 0x1d7e2fd85888ebb)) (q (w 0xb0a3b0c0050b5e 0xbdc2e485850b82 0x11b40dd84dc8ec7 0xa040d1476588d2) (w 0x1d7c2e6427984f2 0x5ca3afc2f7000a 0xfd42244767804e 0x1dae26b846a8ed3))))) (q (q (q (q (w 0x16423b6c147045d 0x1d2c2ae45918b26 0x1dbe25f855c8b27 0x1572051c0a301b5) (w 0x2f41c647718a9e 0xae4236477387de 0x1dde29882408eeb 0x11223bcc3630891)) (q (w 0x534123477b86c2 0x1dfe20883b48efb 0x19c24d836105dd 0x1e0e06883b48f03) (w 0x84c12247858832 0x1e26261855e8f0f 0x123c5c49b02e9 0x14822c4c58b0b12))) (q (q (w 0x9942b0458b86f2 0x1e3e03080e88f1b 0xdf43c8c0d10765 0x1e5606382468f27) (w 0x13223cbc3170ab9 0xbdc2e485850bd2 0x5860b081a28f33 0x64a3cdc0b90e6d)) (q (w 0x19c17747618ec2 0x1e7e10982228f3b 0x64a3d0c36105d1 0x14d412045af8b5e) (w 0xe34297855c8f47 0x1e9e03382ec8f4b 0xbda3d4c11301d5 0x9d40d145cd8b9a)))) (q (q (q (w 0x1eb629785608f57 0xe4a3a2c7450449 0x3aa3d7c3ef0166 0x19c08b87b18166) (w 0x19c03186028f67 0x3aa3dbc0eb0f6b 0x136423547b980c2 0x1ef6298857c8f77)) (q (w 0x123dfc3eb0715 0xe322c1c5850b06 0xfbc222458587de 0x1f0e08b84448f83) (w 0x3a23e2c0610c19 0x47414f47c7819a 0x1f2e1be83b28f93 0x3aa3b9c37d0ee5))) (q (q (w 0x17407547cd816a 0x2941ef839e8f9f 0x1f4e06882448fa3 0x1f561d985370489) (w 0x1f523ebc2c708d9 0x7bc0ba47d981a2 0x1f7624d87db80ce 0x88a3efc7530445)) (q (w 0x84c3f0c0b104e2 0x1d262a787488fc7 0x19923f2c0c70221 0x4423f3c6550832) (w 0x1c1a051c10f0146 0x284085410f84e2 0x130c137855e8e0f 0xbdc39385d88fd3)))))) (q (q (q (q (q (w 0x1122212c4250e4f 0x9ec3d547eb86ce 0x1fb6030860e8f57 0x11aa3c5c0670f15) (w 0x11523f7c46d0646 0x19c0ba47f18686 0x1fd61fd85608fe7 0xfec38e47f784e2)) (q (w 0x14a418f85228e3b 0xecc299847c8ff3 0xa8c0fd87aa8ff7 0x2cc38e47fd854e) (w 0x15a4231822e8e3b 0x81414647ff8a9a 0x15a2400c2a30552 0xd941774803836e))) (q (q (w 0x201e1fd838c900b 0x15e2404c0770125 0x1ba43d5480b89c2 0xae4237480d84fa) (w 0x20460598806901f 0x204e27584ed0e7d 0x120a40ac5330901 0x9f43ff481782aa)) (q (w 0x20662a785788fff 0x1c5e33486750e2d 0xa8c15482070515 0x2076217845a9037) (w 0x207e1b5842d08b5 0xbc2410c4650741 0x764153482386ca 0x209613d87ab0516)))) (q (q (q (w 0xa8c15482050515 0x7ec03b81e4904f 0x9ec3d588250516 0x20541d941e5904e) (w 0x20a61fd874c904b 0x15a2415c4bf08dd 0x127c291482d899a 0x20c62708818905f)) (q (w 0x12419c32b00e5 0x19417845918b22 0x20de16883b2906b 0x120a41cc4a70a99) (w 0x138428d483b85a2 0x138428c483d86ca 0x2106270883a907f 0x210e36b81ef0c21))) (q (q (w 0x2116090828b054d 0x68a423c407073d 0x15ea424c27f04ee 0x81c154484b8a9e) (w 0x9f4118484d84f6 0x142e25e850a909f 0x141a284c4bd0a11 0xadc16f4507897a)) (q (w 0xb2615a82c885bf 0x59a0b2c13102c9 0x12ec26e41678262 0x52e097814a89bb) (w 0x132a263c4b3098d 0x12cc26444cb8966 0x576094815c8993 0xb0a1c3c2b1070d))))) (q (q (q (q (w 0x12d427842c3855a 0x13ce25a84f289e3 0x117a277c4b509dd 0x49c09c445f896e) (w 0x4ee093813a8273 0x209a401c2811005 0x107c19d4827823a 0x204e25a88128677)) (q (w 0x20f20f2c11d03c9 0x49c386483d891a 0x163e2c780048e1b 0x122c3c5870009) (w 0x16ac0c940058b1a 0x16ae2d681928b1b 0xbda0c9c5b10325 0x172c17b45ad8b92))) (q (q (w 0x17262e782f68b63 0xbda2e5c5d105ed 0x175c1c342f78ba6 0x173e2f2845e870f) (w 0x117a2e8c5e308bd 0x17f42d0445f8bce 0x16362fe858c8b43 0x161a2d6c5fd0b59)) (q (w 0x17fc2d545878bfe 0x16c62ff85b08b57 0x16722e8c5ff0ba1 0x17ec2d2459d8bf6) (w 0x170e2fd85c28b4b 0x17d22e7c5fb0b9d 0x17dc00245d38bee 0x64e2fb8192800b)))) (q (q (q (w 0x17122e4c5f70b91 0x177c2ee45c58bbe 0x163e2ef858e8baf 0x16a22e5c5df0b95) (w 0xc0400c45a98b7e 0xad615a80188603 0x622dfc6270031 0xaac00c45dd8d22)) (q (w 0xade15b80188557 0x6217dc2fb0031 0x194400c4307860e 0x178e34080188bbf) (w 0x622f2c69d0031 0x1a5400c45e78d42 0x17de34280188beb 0x622fdc68d0031))) (q (q (w 0x19a400c45fd8d12 0x6630480188bff 0xc2a00bc0170615 0x3418546098c56) (w 0x4e009830a801b 0x16fa185c63d0c11 0x18ec2ee45bf824a 0xaae31482aa8bbb)) (q (w 0x174222fc12d08bd 0x4b42e745d1825a 0x177e31085de8b9f 0x17922f1c62d0bc5) (w 0x192c2f345e58c8e 0x17d632085f48bcf 0x17ea2fbc6310bed 0x18cc2fe45fb8c6e))))))) (q (q (q (q (q (q (w 0x17fe31285fe8bfb 0x1d8200cc6010031 0x4dc300c217042a 0x1a62304c2270446) (w 0x1b940068013002e 0x18ae0df856a8c4f 0x19c231ec1430465 0x1384338465185a2)) (q (w 0x50411946698cee 0x7bc03081768283 0x1a1615c83a28d03 0x1a261c0837f0ebd) (w 0x1d82346c36105e1 0x68a348c15102ae 0x162234ac20503f6 0x10543a1469d8192))) (q (q (w 0xd641af82f68d43 0x1d7e05780ea8e87 0x1d86074823f02e9 0x21462e585ed0995) (w 0x90a429c3170725 0x215e06488558436 0x90a42cc4150889 0xf8c42c485b8a6e)) (q (w 0x2176192807290b3 0x217e06480a701c9 0xaaa430c1550901 0x189a431c0bf0182) (w 0x163a432c43b086e 0x54c1224867814e 0x3400985e690d3 0xa4c152486b8dda)))) (q (q (q (w 0x21be270847c90db 0x3a234ec0cd0d39 0x157c373487180ce 0x16f2439c4b30972) (w 0x21d612982890326 0x157243bc2830549 0x86429c48798972 0x9ac2a9856090f7)) (q (w 0x35c06c869890fb 0x7240e5857a90ff 0xac4156838a9103 0x221614582a49107) (w 0x7240e387771101 0x7cc2c685b68eef 0x17562d685d4910f 0x222610c82850481))) (q (q (w 0x91a445c5350901 0x21e2446c1c9038e 0x49c0b948798966 0x474436488f8252) (w 0xf401f84809123 0x187408e88849127 0x5ca442c64b0dda 0xd542e6489580ce)) (q (w 0x226613e8568912f 0x226e2e680a70b11 0x15e244ec23f02e5 0x15f244fc4b9096a) (w 0xcd42bc48a18aae 0xbba451c41b088e 0xd415a48a586aa 0x22a603380ea914f))))) (q (q (q (q (w 0x1f1a455c36305e1 0x8c0b948ad80aa 0x22c6264855c915f 0x1792459c16d0489) (w 0x191c40648b58182 0x4bc453480d84fa 0x22de06383ba914f 0x22e616584110775)) (q (w 0x22ee30e820f0de5 0x41a45ec5570af5 0xc8420740ef81de 0x13542b441078742) (w 0xc4c38148bf8502 0x6c43cc48c1861e 0x23162fc84ee9187 0x17da463c5510ac1))) (q (q (w 0x1aec00b800d0026 0x232e1bf838a9193 0xa92466c2930b01 0x103a467c20f023a) (w 0xae417648d18606 0x235600988a691a7 0x172a46bc3f50889 0x173246cc41b082a)) (q (w 0x21aa46dc41b082a 0x1462435c6ed002e 0x7843d544f389e6 0x47441381e50ffa) (w 0x81c0fe81a283cb 0x237e097822e91bb 0x14e245fc8bf0519 0x79430548e18476)))) (q (q (q (w 0x185a471c62d0d56 0x17d2472c6e103ca 0x239e37080170026 0xeea474c0bf056d) (w 0x102c2b347958f2a 0xe6c11a48eb89a6 0x22ae03188aa8737 0xd541748337088d)) (q (w 0x23be02b80e891db 0x912478c1590481 0x16bc2c7869d02b6 0xab417448f38b66) (w 0xa404848f5855e 0xd8c22348f78126 0xa403948f98236 0x1ca014c0910126))) (q (q (w 0x24c0da802f0652 0x97c079402f811a 0x6d615c882a811b 0x23ee27182cf08f9) (w 0x196247ec4e10afd 0x205437d48ff8922 0x13440a3846a902b 0x240e24b865e9203)) (q (w 0x241606080bf0bbd 0x15e2483c1e70a31 0xcec1a0490989ce 0x208a19dc4e7059a) (w 0x101c2b7434180c6 0x242e2a787f69047 0x24361f084130889 0x243e1e783d30719)))))) (q (q (q (q (q (w 0xdd417580630c0d 0x244615682af06a6 0x244e15882af0f21 0x245626f82831095) (w 0xab415880b9071d 0x74e12481d2922f 0xac448cc0b3071d 0x2c43cf491b855a)) (q (w 0xe74019839e923b 0x248615687ae923f 0x19fa491c1170891 0xfb444149219242) (w 0x45c05880e4924b 0x24a61a982ea924f 0x1a0a495c38f0cfd 0x84c29c492d9226))) (q (q (w 0x153c497c2b30562 0x220e1fd88829263 0x442499c4fd0b01 0x1a4a49ac58103c6) (w 0x125c029864f0e82 0xba41758489093a 0x24b23a0c2ad055e 0x218c1cf8937877a)) (q (w 0x24e61ec891b0cfe 0x115a49dc7910d05 0x245c33f89370242 0xf6c49c8667127b) (w 0x125c3d043db87b2 0x1c7a3d0c2ad055e 0x1a6c2b5871f84ca 0x24fe2a1869e9273)))) (q (q (q (w 0x250e49c89418a9e 0x84c48986830a72 0x25161ec82b30562 0x229c1fa878d0469) (w 0x218c1d1894101e2 0x2494489867f0d06 0x1ca434d478d87b2 0xf644a286670f1a)) (q (w 0x1c4a1edc3db0d0e 0x47c22a478d87b2 0x251624888f4924b 0x251e15882af0ea9) (w 0xeca3f8c42d0fe1 0x16024a4c2b1055e 0x34155494b8862 0x253e1b5894d802e))) (q (q (w 0xabc4a8c49d05d9 0x25560328953855a 0x255e15982af10c1 0x253a4acc9170ccd) (w 0x92411b494f86de 0x19c4a9495b8286 0x50c4aec64f12a7 0x2576124895c92bf)) (q (w 0x16024afc95f0466 0x218c4954961886a 0xab4158895f014a 0x258e21e858092bf) (w 0x9fc2b444fb89f6 0x24f4343496589b2 0x1a4c00b87a10876 0x97c26684d701e6))))) (q (q (q (q (w 0x1a0c347856b0ace 0x167409c493d9226 0x1d742cb816d12cf 0x9b4042857500e2) (w 0x88c08184450892 0x45c39b853901d6 0x24f41ef84070d0e 0xbcc15980010562)) (q (w 0x1a0c2a1869f01da 0x245c33f80b11226 0x122c23e40018426 0x1a6a042c68b09c2) (w 0x84c00080ed8fc2 0x61ed895f0cce 0xac41de89190cfd 0x15140424103855a))) (q (q (w 0xacc15789130d06 0xbce3d08692810b 0x247a1edc91b0cfd 0x135c2b64597880e) (w 0x24f605e83909233 0x116a4afc06301d5 0x12ac2a6496986da 0x14fc496496b849e)) (q (w 0x2466204891892db 0x8c21dbc0d1076d 0x12ac327496f8496 0x25ce08b870e92e3) (w 0x1a5a4bac3c3108d 0xe82000c00112da 0xe7a4bbc39f0642 0x1de43034107820e)))) (q (q (q (w 0x25ee24a895692f3 0x1a2a4a7c68f129d 0x93c327497d92f6 0x24ee1e0893a92ff) (w 0xede15882af076d 0x10441db842f0d05 0x255c250868a876f 0x36416d83ba92af)) (q (w 0x260e20480131303 0x193a4c2c48d08f9 0x256433f497b92f6 0x261e266846a92b3) (w 0x2626003800f0185 0x90a3ffc24b0ffd 0x344074498b81a2 0x263e1ec839e931b))) (q (q (w 0x79430383630e81 0x193c34786290492 0xf7c3e1474192a6 0x244c34189431323) (w 0x1d043338213125e 0xf6404685688e83 0x1e843498939099a 0x84c49789410d36)) (q (w 0x4744bc408d801e 0x4c130807f0222 0xf7c1ec840b01e6 0x3c34781170e52) (w 0x79249cc41101b2 0x1de432786070492 0x45c347862912a6 0x199c49c869b07ea)))))))) (q (q (q (q (q (q (q (w 0x24843a0892d011a 0x236000896d0d2e 0x364130807f0221 0x113c20480f30026) (w 0x3c21783d91306 0xb6c26b801280ff 0x97c08183bb0ada 0x3c21780f301b2)) (q (w 0x1a4a007c68f00fe 0x150c34f878d010a 0x1a1c4898683001e 0x44b68697011a) (w 0xd4c4a2868a801f 0x1fe1dd845505ba 0x244447a84970d25 0x1014009408586a6))) (q (q (w 0x1d06270884a84bf 0xb6c33f83d904bd 0x10bc1dd888300fe 0x1a3c489868301b2) (w 0x1a1c007869b0242 0x25b434b8001011a 0x24dc08183c68003 0x2343438001001f)) (q (w 0x10d422c400192da 0x3e2a3800e80ff 0x1ee2046c20b0a55 0x4c4a741038166) (w 0x12a44bd868a84bf 0x4c4a643d9893e 0x6140ee82a68ef3 0x9240e987ab03f2)))) (q (q (q (w 0x181c4aa864f0286 0x18a41db845b06ea 0xf64090800f0d1e 0xdac347825e83a7) (w 0x97e347877883f3 0xf723bcc1c109b9 0x211c33f478d884e 0x24fa441c00f1236)) (q (w 0x9944ad48f58e9a 0xf6c1cf83df11ea 0x244c4a986830c9e 0xf6e00788830d36) (w 0x220e15682af05d9 0x8240c180490125 0x50c04282490246 0x14c031864f0c0e))) (q (q (w 0x218c24b888312a6 0x1a4c1ed80a51256 0x21615682b103a6 0xd1c2c041d392b2) (w 0x29442343db868a 0x3b42b582650446 0x10ac12f46078426 0x181a431c43304bf)) (q (w 0x21433381d3001e 0x3c20380ec801f 0x214333821303a6 0x216109810e801f) (w 0x3b634f89310d35 0x101433f80b30721 0xac41db845307be 0x255c34b41d3855a))))) (q (q (q (q (w 0x1a5c4b88489001e 0x5544bf4391801e 0x1a7c34584e1090a 0xacc157853b0a7a) (w 0x3c34b83910a9a 0x101c29d80ec8723 0x3b449e867e81db 0x3c34b82ad0562)) (q (w 0x114c125866707be 0x3c34b81d310c6 0x1a5c1c886931072 0x6fc26e40ed801e) (w 0x1a5c29e897c837f 0xd1412f41d3801e 0xacc157898484bf 0x1a2c29d869f09c2))) (q (q (w 0x242c33343b78a7a 0xffc126869b0cfe 0x12b41ee854d0802 0x41c8869303f2) (w 0x1a7c0e9864f01da 0x97c00786970a76 0xedc349400181da 0x41b7800f0d2e)) (q (w 0x3c34b893b01da 0x8c2000c2b1055e 0xd1c291400f8a96 0x9f448e866681db) (w 0x74e34d882d04ca 0x244c34183f511e9 0x1a0a0fcc0010d0e 0x1a1a12fc913127e)))) (q (q (q (w 0x8c21c8c001022e 0x199c0fc826512ba 0x74c12f854f125e 0x14820fcc96d0d2e) (w 0x137c1a984bf07b2 0xfd442584490aba 0x7e405280e50476 0x97c2a785390722)) (q (w 0x434382b30562 0x434382f303a6 0x21ba000c96d0d2e 0xe720e9c2b3055e) (w 0x101c2b341f9880e 0xabe21f83c884bf 0x1162179c49108f9 0xe6423643918242))) (q (q (w 0xf6638c8244876f 0x4c00680170bc5 0x7d439a44858d56 0xc641e782f68a97) (w 0xa14143873e8c0f 0x1c0606887008d17 0x62239ac0350295 0xba20ecc18d03b2)) (q (w 0x13041ae855d062a 0x218e24688fa9073 0x1e32383c09f0e0d 0x984079478d8802) (w 0x124424b86d681e7 0x34438c824284c3 0x1b8400688e68e33 0x1806300822290df)))))) (q (q (q (q (q (w 0x1582079c0f30215 0x21a409c410b84de 0x16bc2c7859d01aa 0x6bc2b148838b66) (w 0x78c1a7850891cf 0x9bc473822091eb 0x91402083b291cf 0x19c44748fb81aa)) (q (w 0x242e15c8470911f 0x4b409484e108fd 0x24461ef874c825b 0x3aa0a0c0c10281) (w 0x1cc41d8491b80a6 0x2486124873c8e63 0x4a609581290fa5 0xba23e9c27d1059))) (q (q (w 0x17241c3492b862e 0x24b620885808b93 0xc8c164492f89be 0x153c20c85789263) (w 0x24e6094862e926f 0xd8c3b4493b8a7e 0x24f6249847e8ed3 0x1cf249cc5451271)) (q (w 0x3aa39ec24904ea 0x150c324493f822a 0x122c094862f025a 0x24e431a893b0c86) (w 0x16fc08981088253 0x14c052802b01d6 0x4b6124863c8213 0xac2df809f0211)))) (q (q (q (w 0x59c0ee81df025a 0x12a40c68185008a 0x1cf42a581290c7e 0x18e409282490286) (w 0x124c44741099272 0x24ec32181090c3e 0x892084c9390c6a 0x3441ec41258162)) (q (w 0x49c09581248253 0x1e0a084c1090c46 0x49e20c812585a2 0x2022095c2d10f01) (w 0xd1422e412d83ee 0x14ac1a3850a83ef 0xd416445bf8a46 0x134c1b7852a8c3f))) (q (q (w 0x117e159845e8c47 0x17422e7c2b30b9d 0xcac3bc42b38566 0x18be10788908ba3) (w 0x1c4a303c4b30c0d 0x12cc42846358806 0x18fe32088e48c73 0xcea321c2f911a1)) (q (w 0x45c3e0433b883e 0x1de61fb88c08c93 0x219a19dc3570675 0x23523c1c109015e) (w 0x127447f4809802e 0x219e191856e90a3 0x344447c06701cd 0x2306190861e9123))))) (q (q (q (q (w 0x1334389846908d6 0xe1406583b291a3 0x115a472c2d111ab 0x95412048ff878e) (w 0x1e8c23f493984a6 0x24ee0e581c90f47 0x39a4a0c2d108f9 0x14cc1c6494381a2)) (q (w 0x16c42ec8422928b 0x23a606088e8929b 0x253e069821b0489 0x25561fb87970715) (w 0x624abc1a70275 0x1854009800d002e 0x7de0fb845692b3 0xe341c982bf0d11))) (q (q (w 0x2576084855b0982 0x25b60e381d10a35 0x7e2484c52f1211 0x6ac31c4971877a) (w 0xe1a4bcc5170a36 0x1441dd438787a6 0x11c1dd4051809a 0x10742bc40438086)) (q (w 0x1c542bd497b8aaa 0xb06160838e92fb 0x42420e841f0e7d 0xdc41b6800c92ff) (w 0x111c18884449307 0x204e0848812930b 0x1a42304c1090c11 0x4242c146918212)))) (q (q (q (w 0x1608480048b07 0x1a222c3c1090b0d 0x4242c846898212 0x162608485888b23) (w 0x16ca2c7c1090b1d 0x42408245b38212 0x16be08485ae820b 0x16aa2c6c1090b19)) (q (w 0x4240c945ab8212 0x1cfe084873e8327 0x226a443c109110d 0x42443a489b8212) (w 0x1a76084869c90eb 0x1a2a479c10911e5 0x424300468b8212 0x42608488828c03))) (q (q (w 0x220e27384eb0dad 0x264e2c785a702b9 0x12024cac58f0b65 0xd3c047499785aa) (w 0x4e42c7859e869f 0x266e1b0851a9333 0x267629d853d0db9 0x5c00680130bf9)) (q (w 0x164417b499f8d92 0x91429a847e9343 0x148a4d2c1551347 0xc8443349a78952) (w 0x58609881608643 0x219e2a282df0775 0x88411180231331 0x15e419985169333))))))) (q (q (q (q (q (q (w 0x104c2e649a989ce 0xaec4d049ab882e 0x262e109898a935b 0x26be370820b0cb9) (w 0x11aa4d8c4bb0ad1 0x12ec17f84690c3e 0x26ce4c586ba8c3f 0x26ba4dac2830a8a)) (q (w 0x1bfa4dbc49d092e 0x83c37049b98832 0x151446449bb8c2a 0x26fe14c89b0937b) (w 0x121c03381790cb9 0x1e4405282cb01ce 0x91c29b814d0462 0x8bc25e80d10486))) (q (q (w 0xa6414185450d76 0xa664da86750536 0x9024dac5cf0b99 0x5540ba49c182aa) (w 0x270610989c09387 0x162a409c8130af5 0xc1417f84bd041e 0x124c4d7458b8976)) (q (w 0x46c3f549af8916 0x138403089ba8fd7 0x1bb40aa884b02ea 0x1b5414181e70526) (w 0x1b84105865d0532 0xa0c14986ed0e82 0x26fc37482990daa 0x26ee14c86d5135e)))) (q (q (q (w 0x50c29f89b30ce9 0xa0c25d84ab08d6 0x1e2a4d9c9bb0dca 0xf0c30f49bf82aa) (w 0x14842a683790c3f 0x26fc370820f094e 0x26ec37289b30cba 0x79c14d82990daa)) (q (w 0x12ec18282ff097a 0x153430f858a8533 0x11a423587350496 0x66e25d819b094e) (w 0xbc42c5c133101d 0x270a30fc4bb02ee 0x256432e81e700ca 0xbfc1848305041e))) (q (q (w 0x66e0cd86e5135e 0x11aa407c0b901cd 0x1cfa4d7c4bb095e 0x5543c349b38986) (w 0x26fa4e2c0d11377 0x66c370865d03ce 0x26fe2bb82468337 0x684374880d1361)) (q (w 0x104409286ba938f 0xa6425e85810a86 0x25640f3883c9393 0xbfc18483050412) (w 0x82c37089c90dda 0x48c22e419b8336 0x66c29e86d4907b 0x82404080a29393))))) (q (q (q (q (w 0xa6418281a102ca 0x12402681108103 0x12620881210102 0x4a2026c2cb090d) (w 0x5342a286bb0832 0x1852040c4bd090e 0xbbc32e80630412 0x272437289b70f3a)) (q (w 0x5963f9865c8147 0x5dc17681331215 0x1854104865d00ce 0xd4c29086e106ca) (w 0x12f425d81e70146 0x272437289b70596 0xf6402486c88147 0x151435d80d10102))) (q (q (w 0x1bb40518487029a 0xa640cd86d50a82 0xa741194049897a 0xa140844081846a) (w 0x84c4c581350152 0x29401180810cea 0x19c0bb89430266 0x79c104865d029e)) (q (w 0x1504376868f0962 0x206244819b0daa 0x18c051c11501d1 0x20604080488213) (w 0xc14184810912b1 0x2040b2429985fe 0x79c06882990412 0x1b544de80490912)))) (q (q (q (w 0xbfc18283090336 0x5dc2c582ec8093 0x19c30f408180ce 0x66e2a286d482cb) (w 0x197424484bb0101 0xa6625d85668103 0xa76235873508d1 0xec2184c5750a71)) (q (w 0x28415b458b81a6 0xccc4d0461f8066 0x242e3de82408fe7 0x3444dbc85b0f21) (w 0x27261c183ae937b 0x209240ac2d11029 0x205216bc2d701aa 0x104435d882582aa))) (q (q (w 0x272e25e85810a86 0x15724e6c59d0b5d 0x9024e7c55107ca 0x5da445c1551116) (w 0x139439f49d180ce 0x27562a7855e93a7 0x13844ebc0d10ff5 0x123437686bb05a2)) (q (w 0x14f436a853b0a7e 0x12f402485230dc2 0xb443ce49d98976 0x277608b80ea93b7) (w 0x1dea420c1551081 0x1fdc33a49df822e 0x1bb442086ba8fef 0x1974244853b0a7e)))))) (q (q (q (q (q (w 0x1b5425386e10956 0x1cfa420c9d90942 0x106422149d984a6 0x103e207839c93c3) (w 0x99420387090d55 0xb7a4f1c9b10ace 0x12f441749e58096 0x279e02484bb105f)) (q (w 0x12425d84bd134d 0x122414989ca93d3 0x12ec25e80490a46 0x279c36a89e90cba) (w 0x12ec41786e09397 0x17434e482f8092 0xa1442b858693cf 0x7cc01388870b72))) (q (q (w 0xbc416a81a71276 0x19c3ce817502e6 0x20c4f4865d02aa 0x12c418282ff06f2) (w 0x1b5429383530d1e 0x12f402485230912 0x1b844e586ed0976 0xbfe099846e83e7)) (q (w 0x27a432e815502e6 0xd4c17882b90daa 0x12241ba861500c6 0x12ec25e85270a46) (w 0x1a742d743058092 0x20bc18281f286f3 0x32407241f38dc2 0x334064870c860b)))) (q (q (q (w 0x1b8644488868c2b 0x20be21783bd08a9 0x17a2444c3e51195 0x17541b449cb8b1a) (w 0x175605580e686d3 0xd6c17883150891 0x271c4f1867493d3 0xe324f1c4bb0ab2)) (q (w 0x12640b249eb8166 0x27b60f988410dca 0x27be2ae80ff0abd 0x153c2bc89ed0a1e) (w 0x7cc36489e30dd2 0x86c29c49f18cba 0x172c17b859108be 0x250c20e83a90046))) (q (q (w 0x20402085450d76 0xd740bb813308d6 0x27b4199878b00ce 0x12ec25886d513e2) (w 0x278c374854f0d1e 0x210437284990d92 0x2742040c65d03e6 0x20423989af0266)) (q (w 0x210437284990a1a 0x2762040c65d03e6 0x15742af83e507ee 0x1bfc2bc84e70a22) (w 0x27b62a7868f0962 0x1cfc4f8c0b3121d 0x27ce34784b104a6 0x212c28880ff0ab9))))) (q (q (q (q (w 0x27b42a7882913e6 0x278c37481e903da 0x1e724f9c1f30d92 0xfdc2ae49f5866e) (w 0x27b44fa89f30982 0x1b244f186e90a9e 0x7a442086e50932 0x1d324f6c1f303da)) (q (w 0x2941d183df01f6 0x151435d894313e7 0x1aac03382f10572 0x278c37486d513da) (w 0x210437284990d92 0x55444a49ed83e6 0x26bc32e813313ef 0x126428689ed08e6))) (q (q (w 0x197404088410dca 0x14544f749af83e6 0x1ba42a78081135e 0x2060f986c913c6) (w 0x26be19984e70a35 0x7cc24c850f02c9 0x3aa0b2c8410dca 0x15742af80670202)) (q (w 0x1ba42a7857902ca 0x1d82080c65d13c6 0x1ba40b2884b00ce 0x1264364808113c6) (w 0x7cc42086e50cba 0x9ac139873e8ec3 0x14741e784e90622 0x1d842ae855f0a32)))) (q (q (q (w 0x1a3c2588101135e 0x1b244f186e90a9e 0x7cc42086e50932 0x1e72080c0810cba) (w 0x276c22f85390752 0x1cfc2ec82570842 0x1d341e785cb0b62 0x7b40f4868f0962)) (q (w 0x15e442584c10a2a 0x1ba42a781010a22 0x197424c86c913c6 0x1d8642086e503e6) (w 0x217c075805b0b1d 0x94c2d988ad0f06 0x20434784b10ec2 0x144442581ed03d2))) (q (q (w 0x1b244f186e90202 0x15e44fa865d03e6 0x1ba42a785110a2a 0x1b9424c86c913c6) (w 0x197408081f31082 0x1d8610e82508103 0x1ba42a783e90ab9 0x19c178485f93c6)) (q (w 0x217c2e58315115b 0x15e412985130b66 0x7a434784b10dfe 0x157c2ae89a903da) (w 0x12644f186e90a9e 0x19740f988410dca 0x12c4135873e90bf 0xc4445649af8d1e))))))))) (q (q (q (q (q (q (q (q (w 0x217c1e789af062a 0x2044d4855d0abe 0x153c08081e903da 0x197424c89e30dd2) (w 0x1b2442086e503e6 0x4060e681748103 0x217e2d781530b11 0x2034298871f0ce9)) (q (w 0xf7c287856d0af2 0x12ec0d08445088e 0x26be374811703e6 0x146c4edc4e10335) (w 0x210437281f30932 0x26bc20c86bb06c2 0x95c38f49e383e6 0x1cfc40688bd0cea))) (q (q (w 0x11241ef83190ada 0x7a40f685110a2a 0x26bc20a841b13c6 0x12ec25881a1022e) (w 0x7cc32e80810d1e 0xd8428e41a18dd2 0x210437281f30932 0x15542ab873e84af)) (q (w 0xd7c1ac85130af2 0x111a1acc68f0962 0x7a41ac856d822e 0xd660f9825703da) (w 0x7cc24c89db0a2d 0x22f24d7c8410dca 0x144c39f89db850a 0x106435d89af06be)))) (q (q (q (w 0x7b41ac84150836 0x1a3c258825703d2 0x197404081a103e6 0x15e428881648343) (w 0x266a12bc54f03e6 0x1b940f9849902ca 0xa1442541659082 0x5940f485110e7e)) (q (w 0x130412b84150836 0x7cc34784b10986 0x95e1fa855c82cb 0x2040d0854f02ca) (w 0x150436a40818cba 0x1aec06883d902aa 0x204376865d0a86 0x91c0aa86d482cb))) (q (q (w 0x12f414185808343 0x59420880810dda 0x15441e7855c82cb 0x150406881a086b3) (w 0x1bb40b285430d76 0x1d0a040c65d0102 0x596222844707c2 0x68606580cf0b21)) (q (w 0x144e2a982690abd 0x1aaa14cc4070531 0x1ba436482990e02 0x99409082a48cbb) (w 0xa6433a86ab0e12 0x1ba40248283138e 0x26be27485ae8e03 0x88c1ef82650add))))) (q (q (q (q (w 0x2e438287bd071a 0xa6437686750d56 0x1aec3808543138e 0x1ba436484bb0cba) (w 0x19760d4873e8533 0x202c36a84a3090d 0x53404081f3097a 0x1c2c36a47018a5e)) (q (w 0xb2c38086ed0a82 0x3441ec83b50762 0x153c405819a8dab 0xa640f986d50d76) (w 0x1b5435d85430dda 0x1b562a186ec8533 0x146c380c1ab0a2d 0x278e08b87568f7b))) (q (q (w 0x1e2214cc1f30532 0xfd43e1478984ca 0x27d6169858893db 0x19d4109871f1361) (w 0x1122374c6e9138e 0x1a7412149b187d6 0xec01c87d4938f 0x16ac2d1403b81a2)) (q (w 0x1a2c3c4829e8fab 0x12434784b10506 0x1e26374854f03e6 0x91c274804102b9) (w 0x1e244de87411096 0x1a3c25882f70b52 0x7cc374808102d2 0x16a614c841d083e)))) (q (q (q (w 0x153c2d484c113dd 0x34408981f30dd2 0x1bb22d4c0810492 0x104425e85a9119a) (w 0x29431e45a98532 0x16a412480d101ca 0x16a635d80810cea 0x13042ae83110a2d)) (q (w 0x18f43f4868a8c7b 0x153c20f841d0aee 0x1ba414c868f0962 0x1bb23c4c98b03e6) (w 0x262c14187890b02 0x104425e86bb0b52 0xcdc17444bd8532 0x66e3a0819a8b53))) (q (q (w 0xae42d4c3330b51 0xf3c237873f0d77 0x157c2b081430986 0x18f4090829f04ca) (w 0xa0c14382850aee 0x12434784bb0962 0x1ba42a781f30532 0x1ba40cd80810492)) (q (w 0x1b5425e86c903e6 0x1f540ae4049897a 0x66e052839e8103 0x1ba42b087d10445) (w 0x153c02487f68533 0x9c414c44b18dd2 0x12c435583bd0426 0x12f436486e90a9e)))))) (q (q (q (q (q (w 0x12f436a80490cea 0xa661fa877a8093 0x1ba402484b1822e 0x1b940f9849703e6) (w 0xdd429340499082 0x12ee296847e83e7 0x146a25ec4e11016 0x259c2d7467583aa)) (q (w 0xb5e0ad82d68d1f 0x1aae0e681d508fd 0x1472364c3ed0ac1 0x33c07346d58362) (w 0xccc28d46e580aa 0x9c0bb46e9867a 0x1e2619c88188ddb 0x226a3e8c3e5118d))) (q (q (w 0x15407347d5879e 0x210628b86de8fef 0x5d24b3c1a90a39 0x39a4abc17312ae) (w 0xe3c1d989ef85c6 0x27e605980d106fa 0x1bb24fdc27d0551 0x7445746ed8042)) (q (w 0x740118176915f 0x12e425b853893fb 0x163c2cf895693ff 0x228614288a09403) (w 0x280e10981350e19 0x16ba22fc45f0a71 0x1cda502c1ed03d2 0x1ca43674a07826e)))) (q (q (q (w 0x9b41134a098cde 0x34c04e4a0b826a 0x15cc270845e813b 0x15ce2e2859e88bf) (w 0x21522cfc49f08d1 0x150433840d381a6 0x52a42ac67d0b8b 0x124146414b89b2)) (q (w 0x68e02481a2851b 0x1d92145c0490515 0x1243d547658092 0x206e024881a8f57) (w 0x2112413c049104d 0x12442448458092 0x9e602482789093 0x323fec0490ff9))) (q (q (w 0x124400400d8092 0x1a5602486949003 0x5a009c0490025 0x1240f240178092) (w 0x237602488dc83cb 0x152a45fc049117d 0x1244c1454b8092 0x202602488089307)) (q (w 0x14e2024c04902c1 0x21e437341618472 0x4ee0d7813a8473 0x192c31bc5410c6d) (w 0xa8c281880c941b 0x21ea507c2930b02 0x3ec2b1487b8aa6 0xa7e0f3829e9423))))) (q (q (q (q (w 0x21e2509c00d0bfd 0x1a2c4a64a1587f6 0x5c00985fa942f 0x9d42a54a19801a) (w 0x286e14982a70546 0x2876105884d1089 0x284a50fc27b0519 0x8ca509c0170026)) (q (w 0x22fc19f4a21825e 0x3400b85de867f 0x9f446f833e917f 0x27ec39e854a867f) (w 0x289614b89329447 0x11b2513c0f30221 0xb4c1d94a298946 0x160447a81109457))) (q (q (w 0xa560d18541052a 0x160214bc2971269 0xa5c14a493589be 0xa5e06a8a2a852b) (w 0xe3a515c1431451 0x15441ea4a2d862a 0x22fe00988be945f 0x34c0aec1cd02b9)) (q (w 0x14c0c14a31929e 0x806100828a9467 0x9fc13b854b1089 0x288e46f8a22946b) (w 0x269e33b8721134d 0x26b200dc01b0b21 0x2dc2c849ad857e 0x13a42bd4a378156)))) (q (q (q (w 0x28ee1b584589473 0x4e251ec4e90a31 0xc441744139835a 0x1eee09f87ba8623) (w 0x28fe1b683710c4d 0x28ea520c4330c4d 0xc7c22c4a3b8866 0x13fe27f8526863f)) (q (w 0x11aa521c0450d31 0x1532522c4cd0952 0x1dac1644a47895a 0x28f64408a3c8ed7) (w 0x15ec02e84e91325 0x292e0d385189493 0x11b423580331261 0x50c498c2330067))) (q (q (w 0x1a2c4094a4d8956 0x13940ac847e9027 0x26ce26089b2949f 0x15ea528c37d106d) (w 0x25b44c94a5383a2 0x6040bf809294ab 0x6060a282c882ff 0x256a52bc3d70819)) (q (w 0x9345264a598066 0x10042048a12949b 0xa8c26c828a94b7 0x15c0734a5d8ad2) (w 0x298626f848694bf 0x298e1fb83e50e7d 0x1322532c1cd10e9 0xdbc22e49cb9396))))))) (q (q (q (q (q (q (w 0x29a6132870894cf 0x1532532c26f14c9 0x4c40c24a6b878a 0x44c1514a6d825e) (w 0x56c4ca4a6f8506 0x29861658a60932b 0x189e20084090c4d 0xa8a538c36305dd)) (q (w 0x29a42b542018402 0x28d410082a894e7 0x4dc50142018242 0x28d64b2828c9407) (w 0xa2a3b9c7730da1 0x200e4fd82a31006 0x1ee23c7c11b0f1d 0xab44d647b98236))) (q (q (w 0x11ac13f8734855b 0x182239ac82d08d2 0x135414546099416 0xa2a26ac5690542) (w 0x52c23649ad8c8a 0x9fc145414b88d2 0x152c024818493f7 0x1eee39e81430f76)) (q (w 0x24fa53ac1550979 0x33c3044a7780c2 0x1e6c09c870894f3 0x29660a18a5894f7) (w 0x21aa53ec8370db1 0x1cd227bc4f509ee 0x298239ac4a7099a 0x127c2354a61829a)))) (q (q (q (w 0x15602a80e894ff 0x2c097876b0295 0x2a0624d899a8ed7 0x8824e9c4e313a5) (w 0x1640ba4a83826a 0x2176018885c80b3 0x213a2cbc3bd0b2d 0x92419f4a858492)) (q (w 0x1a261588688867f 0x270a41fc48b107d 0x86c04e49c38926 0x286e1248a1a813b) (w 0x2872511c2491445 0x12cc4d94a1d8492 0x234625388d09367 0x274a3ddc4a30f75))) (q (q (w 0x56449d49d3896a 0x283e0908a0e9277 0x1532001c0031461 0x159c1e1839d08c2) (w 0xe1404e4461880e 0x288e13e8a22813b 0x1eea50ec1211439 0x10d450747bb8492)) (q (w 0x2576259895c941f 0x26861ae805f1341 0x1b5a518c2ad071d 0x2902543c49b092a) (w 0x6c428c4a418856 0x148427c82789513 0x524164836f0642 0x133424f8a7f08d2))))) (q (q (q (q (w 0xba44d082ec8643 0x4dc11244f98936 0x2a2e1b684589343 0x2a3624584930cbd) (w 0x2a3e32b84990d95 0x15fa481c49d1205 0x10643aa890b14c2 0x1d5620482c88aff)) (q (w 0x15aa485c4910ce1 0x1504325427984f2 0x19dc24586709523 0x2a5624b86769527) (w 0x22fa54bc2170449 0x1dea54cc4030816 0x106442a4a9b87be 0x18ae315856690ab))) (q (q (w 0x2a7621980790221 0x2a7e20084090909 0x10741c1855507a9 0x99c13685b287ab) (w 0x2a8e10a82229543 0x91c0698a491285 0x1c5400089bd05a6 0x1344de471581a2)) (q (w 0x1df4068897d09be 0x19dc252804d81a2 0x3dc04e47158e2a 0x73402b805d1326) (w 0x9144a180e50f3e 0x34400082131316 0x2400380da8efb 0xdc438b80730222)))) (q (q (q (w 0x212403b812d0116 0x824312856b04fe 0x5a43be8714800f 0x101c003400988e6) (w 0x22e1c28992800f 0x19bc42a83d90762 0x241418287000e 0x17403181130c0a)) (q (w 0x250c072805300ae 0x19ac0688001074e 0x27e423981690efa 0x262a0867c800f) (w 0x5a4239877d000e 0x36e5308730800f 0x1df238ac78507b2 0x34410987371166))) (q (q (w 0x22cc448864c9167 0x1e23980071286 0x22a459c36d0909 0x1c641ec83b1050e) (w 0x1c52045c0d10002 0x15fa38ac41901a2 0xed22bfc4190e0a 0x125c28b4a498082)) (q (w 0x4c00b82b494c3 0x2a9616382c50616 0xbb2553c0e305e1 0x33c02a4aa9861e) (w 0x22c020878480ab 0x2aae20c80d107b2 0x19aa556c0b1000d 0x264a557c9f90e8e)))))) (q (q (q (q (q (w 0x1c641d48247052e 0x2ac600080d1137a 0x2984559c4bf0acd 0x15dc55ac45906a6) (w 0x27e433584070822 0xf64524808a956f 0x2adc558408b81a2 0x4845578849038a)) (q (w 0x11cc05380af0116 0x292633b81690c4a 0x9400e84890d19 0x5a42398aab0e2a) (w 0x292633b8a490cde 0x19ac555c4070e25 0x129438a866f13f2 0x4543024a499492))) (q (q (w 0x9dc07488450d2a 0x101c2b5806704fe 0x21c2557c64d0c4a 0x2ade0688ab1822e) (w 0x193455b8aaf0cdd 0x19e43358a4904a2 0x1c4fc80d1155a 0x292624d88ac800f)) (q (w 0x1a3acc1170eb1 0x3c42ff40078a7a 0x2ab4003800881e3 0x100c2058a12800f) (w 0x2abe1c183b08013 0x13144d74ab9883a 0x28141ae851d0a36 0xe142c549af8b9a)))) (q (q (q (w 0x111c42c8896870b 0x53c3ae458b930a 0x3544344897850e 0x28162c7845e90d3) (w 0x2122462c1051189 0x2aee15382a903ba 0x1fea136c26d10e9 0x2c43874abd926a)) (q (w 0x29e2560c117157f 0x2c40728a798162 0x21240e281171587 0x1a7c375864b04ca) (w 0x68c21c8a24958b 0x9fc13b86251426 0x20b414984fb04fa 0x55441d44fb91d6))) (q (q (w 0x1cf432f8a8d11d7 0x141436b89650346 0x10f42c0854109be 0x1ca4201840b10de) (w 0xa4c27d86770c82 0x13ee068878e887b 0x19f21cdc39b08dd 0x92426a478f8fa6)) (q (w 0x1e3a26ac27d0416 0x18c30c478f887a 0x259606183a290df 0x135c5528017001a) (w 0x1c4c1ca8468944b 0x18c5384ac7899a 0x2c4372860894e3 0xa9c0898ac28c13))))) (q (q (q (q (w 0x195c36386870516 0x237413f82650cde 0x18cc42481c504ee 0x13fa372c251105a) (w 0x13fe13b884911ba 0x2b26201840b133d 0xa444a54acb8e26 0x9f4124822e959b)) (q (w 0x1a1427c4acf825e 0x205c4a780a509c6 0x84c0aa88690f3e 0x1b14363868705a2) (w 0xf342b582650a82 0x28242b384d7133e 0x195c36885591592 0x1a1626f896289f3))) (q (q (w 0x55454780d11346 0x13e432b85410d8a 0x18cc51a86cb151e 0x9f449044f98da2) (w 0x2b46132891c9413 0x2b562038ad38ad6 0x19c432881550fb1 0x1ca456a864d0a82)) (q (w 0xb443ec4ad7880e 0x182256dc15515b3 0x9944248677038a 0x197c203856b0e52) (w 0x182632086df0d26 0x39a566c5051599 0x19f40e280b114f2 0x1bac132827d1092)))) (q (q (q (w 0x3a253cc64b0d3e 0x3444c5825114de 0x19940338a790cfa 0x19c43288abc94df) (w 0x24743128541051a 0x18ae394862b01a2 0x10a4315854104c1 0x15ac3948265144a)) (q (w 0x189212fc40704be 0x2b341328849123a 0x18ae203856b0e52 0x26f43fd82831269) (w 0x27c061493581a2 0x29e655281f8944b 0x2a1c32f848d0cb1 0xdac219845a950f))) (q (q (w 0x3443bf8934957b 0x24d60fe88488eff 0xa23c7c50d0f1d 0x1122566c19503fe) (w 0x2b761ad83f387e6 0xa256fc50d0879 0x26443894ae180f2 0x2b7c33e4ae38832)) (q (w 0x8743c74adf9582 0x6f4014478f95be 0x2b8c3c741bd8122 0x1e9e16887a68f1f) (w 0x1e3c2a387d30dc9 0xa4428289628dcb 0x1a5403d80288523 0x44c08c83530c06)))))))) (q (q (q (q (q (q (q (w 0xa443f384450886 0x2a6413b827f1092 0x102c1ef83a70c42 0xa3428285808053) (w 0x21b203dc27f1092 0x292c4cc428d8226 0xb5c26f8221015a 0x10442c082130f3e)) (q (w 0xa42b384bf0eae 0x15043268659151a 0x197c332827d146a 0xa6132864f0c42) (w 0x1b9413e8ac10ced 0x21240e28ac28523 0x141608e81bc838b 0x1e3e1c180d10761))) (q (q (w 0x1f4e13e8ac50cf9 0x126428b84df1199 0x1c40c880ee90db 0x16442ca85990e86) (w 0x2b409a8583000a 0x1e7c11088690176 0x161b3835f0426 0x12038c6950a09)) (q (w 0x104c132886d0882 0x268a077c4110002 0x160426f8817075a 0x189442a8a3502aa) (w 0x9f4208849901de 0x1d5c3e98567097e 0x3be37280290522 0x112413289130009)))) (q (q (q (w 0x284a002c4450826 0x1413e862500f6 0x1c2002c4450822 0x21ac30e827700f2) (w 0xd4c1b380050c96 0xf7c201840b0892 0x1b94014829101de 0x241c1524005822e)) (q (w 0x180c2c0811d09be 0x112422283670822 0x79c34285188053 0x19645468029051a) (w 0x12fc1ef8a990a82 0x199451a85690ad6 0x10f2014c6210cbe 0x23ac42140719582))) (q (q (w 0x14640f382a5023a 0xa4c2c0854109be 0x15a425f84450822 0x1c424c856b07be) (w 0x45c37280050052 0x1bcc54d856a8053 0x1b940028029022e 0xa63ac865e800b)) (q (w 0x99444f86410389 0x10643ab8419128e 0x1c43ab867680e3 0x45c13e80290832) (w 0x1bea014c6e5000a 0x15aa038c80b0a5e 0x1420c844507be 0x7bc28e40058052))))) (q (q (q (q (w 0x79c43b402986ce 0x1608b800480f7 0x13e2077c8df0c49 0x20fa0c8c0050dca) (w 0x5ac41d41c59566 0x13840e2816b8ea2 0x9f433780070d8a 0x2a3c36582650322)) (q (w 0x71600286570dca 0x2b405d81570b21 0x18e409a8a0b02e2 0x25ec28d831305ee) (w 0x13840b584e1107e 0x2b2419780070d8a 0x156413e866f038a 0x2a3c32b86c70d0e))) (q (q (w 0x99437280050d96 0x1fb407440bb8322 0x1b120b5c113023a 0x195c10e8007138a) (w 0x13844d24171800a 0x8860528890838b 0x121c146c463046a 0xf641da814d0596)) (q (w 0xa34026429181a2 0x146426f82910aee 0x3440e286c5097e 0x15ba146c66f0ad2) (w 0xa2c26c81470736 0x18cc068816b054a 0x5c4337828d03ce 0x1b943658a8f0cae)))) (q (q (q (w 0x1600281910176 0x1d7a05dc35f07e5 0x227c375416b80b6 0x64603b8acc82e3) (w 0xa362bc81d509dd 0xbfa148c43f0009 0x14740bb82b9097e 0x1960f78065106a)) (q (w 0xa9a17fc5830b81 0x8240c1435f8226 0x3f43cf43678032 0xf8c3a143ad81fe) (w 0x14a21f1c447088a 0x12d442043f389ee 0x8416144038966 0x26aa21ec2ef05d2))) (q (q (w 0xba418a843d0b86 0xb443bf44638892 0x111c17283b489ef 0x1416542867289f3) (w 0x13e656e89ab09f1 0x141400e80a70b12 0x39407480a50076 0x2b0408b80d10002)) (q (w 0x423142918522 0xea423e446385a2 0x2c43be45058a66 0xf6423a83b48af3) (w 0x165624b86f288eb 0xd1c2cccaa508d1 0x82c04685230c6a 0x124436e4347899a)))))) (q (q (q (q (q (w 0x18d655580048a47 0x2ad231cc41100e1 0x1c427084110242 0x197c168877f0cca) (w 0x101c31a89030cb2 0x6c0a54685800a 0x120c25b815705ee 0xae4187833b1282)) (q (w 0xb443d388e50f3a 0x1824270897b12a6 0x240c2a38ad714de 0x55e05888908037) (w 0x18d4257801b0ce2 0x6e34280050a8e 0x6c304c4070e51 0x47c22c401b800a))) (q (q (w 0x1a16328877e8c6b 0x1e7a372cacf0c49 0x1b1c2b880b104da 0x582136c98b0522) (w 0x20da0b0c97d0aea 0x69c41f457590b6 0x74e0e986928df7 0x120a12fc62b04bd)) (q (w 0x2b2a315c7fb047e 0x1334105808d01da 0xea418440ed8952 0x1384315873108f2) (w 0x9140ac826d0da2 0xa44068898b0426 0x3b614880ed0d96 0x1f644a1814d1465)))) (q (q (q (w 0x152c4ad80a505a2 0x50c39e827d0492 0xa4431980ed0cde 0x9b656a80ed8922) (w 0xc2638585770ff5 0x101c12f87290cf9 0x6c13680ed1556 0x34418489bc84bf)) (q (w 0x97c184c2d104db 0x6c0768aab04c2 0xaf402e82ec81db 0x108c4a685d90b0e) (w 0xed41c184b5067a 0xb5c3c880010ff6 0x97e47282d101a2 0x1ca433881690af1))) (q (q (w 0xa4407686c5080e 0x1f3c2c7401b8036 0x1c00d40ed8f06 0x6c3dd800685af) (w 0x1600282910c66 0x16002860905ad 0x100a00dc58d0b6d 0x145a148c6df06c2)) (q (w 0x177216bc48d06c2 0x100e009800d002e 0x182625b84b51279 0xbce25b84b505e5) (w 0x2372349c14f10bd 0x213440d884504ea 0xc0c389837a8eb3 0x115c08f845305fa))))) (q (q (q (q (w 0x1004389437b8802 0x1f3e132879e8ebf 0x2b4c33647d38ad6 0x151c47f47ed8802) (w 0x4843f680050802 0x19aa3f6c4010e52 0x19ac05887290fa6 0x10043f683bd0e52)) (q (w 0x27e433647d386f6 0x18c30547ed8cd6 0x144fc85e2906b 0x2c00886311077) (w 0x10ac3e94841802a 0x210e059893e8fa7 0xef42cb80c3108d 0x213625d857a8b2f))) (q (q (w 0x215608981230f6d 0x18c442dc9f90c59 0xd0c00982de90bf 0x21de133870c90db) (w 0x5c18582b512e1 0xdc44c184850026 0x23ae216896891bb 0x2b721bdc42706f5)) (q (w 0x7407248ff822e 0x48c049490781d2 0x2506202839c927b 0x1f5a4a3c26f1505) (w 0x23841d8495b8292 0x26cc2d783d10b9e 0x202c45084e703aa 0x130c2a788190dfe)))) (q (q (q (w 0x21ec1d5824287a3 0x1d042e785b30432 0x1a2c2e685cb1472 0x153c1e8841f079e) (w 0x1921e8c4c30632 0x17bc265406586ca 0x106403845cf820a 0x154c2a889b290f7)) (q (w 0x27e400286a491c3 0x9243d5823092c7 0x19b400287ec92d3 0x118429f885e8fdb) (w 0x260e1058a6c90bf 0xc424e2c4cd14fd 0x1c9c2104311862a 0x28ce097846a8e4f))) (q (q (w 0x11ba525c23f0e15 0x12bc536c12f099a 0xb542414a6f8ed6 0xe041c64a8382b6) (w 0x2a363d6838c950b 0x2a3e312827d01dd 0x11ac26e812f0fdd 0x3944f380ea8fdf)) (q (w 0x2a662a285f693cf 0x1fbe09781970fdd 0x17da00dc01b03e1 0x540058a9b8a86) (w 0x45c2314ab38022 0x2c00a85410bf6 0xe241b0863b0022 0x2acc28687ef0912))))))) (q (q (q (q (q (q (w 0x26cc530446393c6 0x1a644258285050e 0x542fd84e10a7e 0x191c31480110016) (w 0x106c2fb85450c96 0x118c32584150832 0xd84008800b002a 0x106454c446393c6)) (q (w 0x5400589e30c96 0x94c2d54a998022 0x1b943cf897d0b72 0x12bc07180e103e2) (w 0x1fac51982f1115a 0x131425f83170ef6 0x25e4530893b0632 0x18a428685470e5e))) (q (q (w 0x118c2ac83610c76 0x12344f1841b082a 0x5454c85fb09c2 0x38632580110016) (w 0x17dc070853f0c89 0x2c00a864b0832 0x1912070c9e30022 0x150c31880050a76)) (q (w 0x18b2070c46301c2 0x192a231c0e107de 0x2a6620a84c58a86 0x38c28b885312f1) (w 0x17ec325841b09c2 0x18a454c85450a86 0xd84231844913c6 0x5400589f90bee)))) (q (q (q (w 0x38431684970022 0xa1414389b290a7 0x1d0420a841b0ee2 0x15142a185fb0c96) (w 0x18a4008800b002a 0xaec26087029567 0x17dc55988528e07 0x2c00a869913f2)) (q (w 0x38431689e30022 0x27e4318446388c6 0x38431684630a7e 0x214e070885a88c7) (w 0x18a43b883590849 0x4bc1f6882b0c76 0xbc415d82b910a6 0x38431682ef066e))) (q (q (w 0x2c34c849708c6 0x278c1b08011002a 0x5a453d86e4884b 0x17342ce8545095e) (w 0x10943238a9908da 0xae415d82bf066e 0x1a6424b82f105de 0x18ec314812f0a1a)) (q (w 0x38431689e306c2 0x2c42985f708c6 0x17dc29f8011002a 0x4400a800b10a6) (w 0x109629f85f681c3 0x118e10e824b151d 0x10962ef8adb0849 0xf0c29e85fb12d6))))) (q (q (q (q (w 0x4400580e10c66 0x48440e46e5802a 0x93c2a4876a90a7 0x384319885f08c6) (w 0x2b6c31844638dca 0x1fbc25585df0a7e 0x2c28685fb08c6 0x118e29e80150022)) (q (w 0x22a22a4c31d08ad 0xdec55281f70226 0x3141de840712e2 0x20342ef8235014a) (w 0x18cc0ce812f159e 0x20ec2fb855901c2 0x5400584630d32 0x2cc54646e58022))) (q (q (w 0x216e1fd82650ed7 0x2a3637286470c5a 0x115a3f7c4890fdd 0x1aec1ce4a8f87fe) (w 0xa141ef83e91366 0x20c42b0855f050e 0x150c325854f0e82 0x17ec1de82650c52)) (q (w 0x191c07086330a8a 0x14343728a8d0fde 0x1aee00880150016 0x91419b814f11c1) (w 0x1eb429883b10f22 0x34431485610ac6 0x192c0aa863691c3 0x2a36298854f048a)))) (q (q (q (w 0x19c44880fd01d1 0x9242ef80d111c2 0x191c35d863104ca 0x4400a800b0dca) (w 0x1cac1e8864a91c3 0x15841ef863b0c52 0x8cc1cc80e10c66 0x12fc097846f11c2)) (q (w 0x1aec31882650abe 0x18821ccc6e50c8e 0x2a34029811506ce 0xe6406889430e1e) (w 0x4bc4708233014a 0x2c37286470262 0x1aec3188011002a 0x92444885de86cf))) (q (q (w 0x8d4052821d01de 0x4400a800b025e 0x2c4fc85e306ce 0x22b2077c011002a) (w 0x11541b3c2b906a6 0x1dc425f839b08de 0x3141de85430c96 0x1fbc323812f046a)) (q (w 0x2c00a842f0226 0x17dc35d80e10c66 0x4428686e501de 0xe721ccc00b002a) (w 0x178c1de882f06ce 0x44c1cc83df07f6 0x3bc2fb80e10c66 0x143437287ef0c8e)))))) (q (q (q (q (q (w 0xd9e00880150016 0xe6609780a50469 0x9242ef83671151 0x17dc35d839911be) (w 0x4400a800b01de 0x15841e8855e81df 0x192c2a7863b0c52 0x118c34c883b0c8e)) (q (w 0x9c400880150016 0x20ec32380ef0bfe 0x5400584630d32 0x122c27b43678022) (w 0x4423186990733 0xe6e1b3800b002a 0x18da03fc12100fd 0x2a6c1b3c3670736))) (q (q (w 0xe6e00a800b0022 0x2c07787e30bfd 0x11ba231c011002a 0x1c6a31bc56f0eaa) (w 0x1c3434586bb819a 0xaec013832f04ce 0xe4c185837f0702 0x18a41ef8401071a)) (q (w 0x6b405c82130c76 0x15ac32587090f36 0x1c24132863709ae 0x17fc1cd812f0c5a) (w 0x3bc00880150016 0x191c2cb80e10c66 0x3bc070863308c6 0x5400583670bee)))) (q (q (q (w 0x15142fd40e18022 0xd9e1fb870281df 0x96c0d588630e7d 0x202c28b81cd0a5a) (w 0x125c27084bd0e5e 0x5a43f581f084b7 0x41425785b90c0e 0x12fc0d584690b56)) (q (w 0x14341b0899b0a2e 0x38415a82ab0bba 0x1a642fd848b09c2 0xa1c142839b8836) (w 0x7c2231c53f0a8a 0x1e74177859780c6 0x285c2d583370b72 0x145c39783190356))) (q (q (w 0x122c2708287050a 0xd5c3934629879e 0x18a61e7862906ba 0x17fc40b89690bbd) (w 0x232c05280b905c2 0x6403b8727121e 0x17741ae836506ae 0x122c07083a70556)) (q (w 0x2ac05b858e85c3 0x251443184208157 0x16cc2eb80ab121e 0xb8428b872f0356) (w 0x178c0888a830c52 0x118c4cf83bd0242 0xe9c15585dd0772 0x38417d83070602))))) (q (q (q (q (w 0x122c14382850506 0x17ec270853f0d32 0x11f2170c4110a8a 0xe4c4a280e705c6) (w 0x99449042e38166 0xe842f2874d144a 0x177c17185e312e2 0xe6c0e2899f0c52)) (q (w 0xe9c15a82ab0bba 0xa1417d83070602 0x14fc34c848b050e 0x31c2a285fb09c2) (w 0x38415b82e10776 0x3fc07242e18822 0x17fc17180b90e12 0x4844b88a230bc6))) (q (q (w 0xc0415a8307133e 0x110a171c5e505f6 0xd8428b825b0632 0x8fc2ef855505c6) (w 0x12f453a88311016 0x17ec24584e105c2 0x177429f85450d32 0x181a12dc0e10556)) (q (w 0xb8647c87eb0836 0x19c45687670d39 0xb840f881c502aa 0x16bc2d581050b72) (w 0xd844cd85170356 0x45c07442e189c2 0xe6e1de83a085c7 0x29d2231c0b30bc5)))) (q (q (q (w 0x14343b244bd891e 0xef41ce45d7856a 0x17943a080ee8c0f 0x1384077462984b6) (w 0x177a319c25b0af6 0x9042fd81551412 0x14c412d86290a8a 0x122c07746298c66)) (q (w 0x267a319c53f0d32 0xaac2ee83bd05c2 0xeec2968a4f117a 0x15ec2988243018e) (w 0x138447e8411056e 0xc1c18082fb0c66 0x96c2a285fb01c2 0x215c05c8a308c6f))) (q (q (w 0x56c19b86370bc6 0x14bc2aa875d08fa 0x23f42bd85ff0a5a 0x15142fd84e10c52) (w 0x96e319825b0bba 0x96e12d85430bcd 0x12ac07082fb0bad 0x18a625587648baf)) (q (w 0x267c43d853b0bcd 0x17ec12685d708c2 0x23244fc85e30a7a 0xc1c17d830104b6) (w 0x2b6c2fd45d781c2 0x23242eb85df0a7a 0xc1c17d830104b6 0x27e446445d781c2)))))))))) (q (q (q (w 0xc1c17d830104b6 0x1564314463381c2 0x38417d82b50a1a 0x267c1e181f88c53) (w 0x17ec29d85e710f6 0xad431485e5000e 0xbec180825b1192 0x178c2eb80e1060e)) (q (w 0x30c1d041f98c66 0x18cc2f183c30bae 0x17ea314c0e1056a 0x1d94095c4a10256) (w 0x267c15a850d0ab2 0x177c12d88c90c52 0xc1c18082fb03f2 0x4ac0a544a181c2))) (w 0x18a44cf84a10bca 0xad42eb81f90bbe 0xbec180825b1192 0x95c0e1060e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,1324114371378741267),(2,139102516093015),(3,139103724535895),(4,9335047913926496256052),(6,119860593524869),(7,1121515616844816532),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(13,32038674262801896899411984),(20,4169450606599229218833),(23,66800826099900788803485832),(25,127557577244821),(29,5838544903),(33,999917878961578119),(36,1040433780048076967),(38,1044962115666501694),(40,999917878961823879),(42,47831507533831),(44,468400752277372935),(50,62129386627089),(56,572019281996005463),(61,103364830945329),(63,140202833838288),(64,262474118076930293647676858374),(66,8389304373),(69,4685932413567103205380),(70,1085497268139327657),(78,47830500802579),(81,1476534280),(85,1824004582758588422),(93,62128917159968),(105,5838979091),(109,574473998380395573308752715798),(112,1335409),(118,1823994135116398598),(119,968354193227153510),(120,8080484637438855118900),(121,67103426629303556386209934),(128,3837206520499544596488),(129,46731995906065),(130,1842030525603495980),(131,9298167939327409692820),(132,180241),(133,563017029805056045),(135,68725181423666),(146,6912983127),(147,69825901371479),(148,6308945958),(149,1121476580557750385),(150,7674633757517434462344),(156,1315084628981489668),(157,1315111018065862660),(160,959367887847760005),(171,5838905385),(174,10847144917140509089798),(176,38387453497865688186150934),(178,1010196855158174857030877593632),(179,126455515504774),(181,2751725573),(184,17046528094),(191,70427603671345663134802062),(192,954875284410409125),(200,8892267504412428337297),(201,1806001728584532012),(205,120960776314901),(208,1842020080779714564),(209,102266259734690),(218,11006746693),(222,62871669742819887916654734),(223,1135039063399170237),(226,4685981958661636169750),(231,3355828239),(233,1080933736537448515),(236,8560118008751278293128),(242,101167217787025),(249,8892402629996791070865),(251,1013430876934627488),(256,1139534413132275874),(272,9999933481),(284,16912310364),(299,68727664902241),(301,968354193227153521),(303,567510734566326359),(304,131956831363177),(310,572014334193623110),(316,1139531664151920802),(325,12819202210),(326,906210496653181138927253831743),(328,131948576833633),(330,77077876437481676621480086),(331,5839142919),(332,68727060832288),(334,1062977067489263784),(335,855787295642746929),(341,80273342496835),(342,32039855016569794759639046),(343,136354006220897),(345,26374619235),(346,887298196832829572),(347,896305396087570564),(352,382851053470777349),(353,1459212463857246212),(356,116561924366468),(363,508967238280994913),(367,126457663250566),(368,2576145826153012246262525194616878),(369,6509740040),(377,66527634972742),(379,15053020595190753755202),(381,923326993851793540),(383,1463706163987136516),(384,932334193106534532),(386,2147647507),(387,986377388634980484),(388,69825968529495),(389,119860593524899),(392,57180846399558),(399,8744770122915042140320),(400,76473450461724046513316002),(413,69826572378191),(415,1148557009375109289),(416,62129386848273),(419,1139543212446884009),(423,72240992499850645983035528),(428,68726725271643),(431,104465954111521),(435,68727060734029),(436,2271892347914856037619194541916176),(444,32038969451239472898433028),(445,1139534415481471191),(450,6308945939),(451,14757823148216879308818),(456,123709958095056),(460,1148484433017102423),(461,1013428127954141332),(470,6241558561),(475,1044954424857100437),(488,314474553079804658284187279426),(490,572007736318550042),(492,51682885287958),(493,140201759989950),(497,123314603042287727302688800),(505,596757225156468602128991387774),(513,119860593524843),(519,76170591758970140204040388),(530,9187235233718097444967),(542,11953958580309893677126),(559,122106193763040056035655730),(560,1139547610023633080),(561,954843394345041941),(570,472934592031678486),(578,981901280825409620),(600,8389533793),(605,554003234286264358),(606,572019281996005417),(610,14429741182),(611,1639378441600868428),(612,1639371844329504812),(613,1639378441399271468),(618,1139543209023971490),(622,1135039063399170220),(631,13503521126143398363182),(632,13503584177088541343790),(633,7423673909982550660257605573017646),(635,140194712707159),(636,980480551227301165146501726217),(637,53332152754193),(639,76473450484232698465853602),(642,4058752127208572772435),(643,1144046262788341934),(644,1080995317645164718),(645,1144045712428351662),(649,68726724976693),(657,1144040757646008425),(676,8302034751047857709216),(677,102266461036706),(694,6510329936),(697,2662693),(698,56630687809558),(700,56080931921960),(703,8560329651540653170750),(705,1751936540138848260),(706,53332018872340),(707,1769950938648330244),(708,1787965337157812228),(709,119688342092277903646015520),(710,1751958533056086060),(711,1823994134176776196),(712,1842008532686258180),(713,1044925281893040220),(714,1144046255204147305),(715,11215841098488869093385),(716,1062977070039736526),(718,3252517),(719,132506990731460),(720,3186983),(722,3252519),(724,57180980633668),(725,1769972931565568044),(726,14352044320389790793794),(727,1783483730447679532),(728,14499618272979467206722),(729,1819512527466643500),(730,140202833264782),(735,76775681939149551442460846),(737,3252549),(738,140199812972596),(740,2150158273189152981948456065581074),(741,14942340130748496445506),(742,14610298737421724516418),(743,37480722275684918933962796),(744,138554573168781),(745,3285359),(746,46730720731144),(750,80273342496875),(751,756685010740740136),(753,954843394345042004),(754,1134987379439861884),(755,1143994578694602878),(762,1080944183911415920),(763,963850593599782998),(765,1035908187637710950),(766,1008886589873487968),(767,810728206269186100),(768,2150098844208105591415719610859524),(771,1013430876867567812),(772,544994385696464934),(778,2576128482901506715617684325851140),(783,7342691439533838475398),(785,9335137996365679403184),(787,9335169517714511872120),(789,4058752127208035762239),(791,140203907317905),(794,1013431976714698897),(796,1004372543476129879),(798,4612235519711716900941),(799,1080965077786296336),(801,138553499295951),(804,6510329941),(808,1035926876180766772),(814,2150158270771006118243477641109550),(820,8855473082259450224692),(826,4169432579004298559535),(832,508963935249268753),(834,77077507313411630725521460),(836,32039670540121858879045636),(837,314468809833471633322033012780),(838,508963939007627272),(839,32038674249289998237212676),(840,2150190453584585897409895756611588),(841,262463237744544753136515039236),(842,102266460979345),(844,1116972980930379896),(846,218257487486980),(848,69825498669118),(853,468430992672546863),(861,4161183751),(868,563017030140862524),(874,4169432579004164341805),(880,314470623812366244741155962896),(884,508963938873499696),(886,468412297619251205),(893,38387859393796452441759781),(894,46732801212438),(895,69827377741886),(896,4169459613797343174701),(898,69825297276990),(899,999887088206897294),(900,5704745013),(901,56631157776406),(903,5838733332),(904,572024230469492798),(905,16980517084),(906,1044962115666583639),(907,1013432525396541492),(908,6308945982),(909,4161183766),(910,8389320789),(911,12684009522),(912,1067452076055724084),(913,138549270642784),(914,136350247354464),(915,262472306053458114634320543810),(916,16980345013),(917,140202833838296),(918,118209580613684),(919,4464621033075656753200),(920,572017632124526614),(921,572010484829126688),(922,1139547611097104552),(923,3557064724),(924,16711139414),(925,139104395952316),(926,12550840489),(927,262470492037476332793191841836),(928,572025879736934462),(929,123314603042287727034376258),(930,382843355278901268),(931,139103322153148),(932,69827377766453),(933,15570600045),(934,69827377725500),(935,120960776315085),(936,4026966052),(937,68725651243059),(939,62128917299232),(940,8892344054611380027552),(941,2271904730338006202848682145497134),(942,4161183782),(943,139104395993307),(944,136351858360373),(945,262470492258846274375257702404),(946,1135039063063625924),(948,68725986557969),(949,68725651447868),(950,103366442524845),(951,130300517498972),(952,69827377856604),(953,9371954865036054929461),(954,15570600005),(955,8523227183),(956,68725181653069),(957,62128917282848),(958,459414994304696340),(959,1148475086497046598),(960,62128917102633),(961,222655533981702),(962,69825498636358),(963,3557081110),(964,572025878461669447),(965,62125628530726),(966,1139534415481462938),(967,6308978775),(968,5839142982),(969,5839167558),(970,8191327264457340993574),(971,563017029805252677),(972,277331515939624790701357154348),(974,57179973926953),(975,4026966036),(976,66528037576771),(977,495453140528119846),(978,563009333223923732),(979,468430991934390313),(980,10804690952),(981,103915996954786),(982,68725651431484),(983,6510256196),(984,5704515592),(985,6510256169),(986,11275468809),(987,92368640671764),(988,53329065574417),(989,1139537711465832610),(990,508967238012370989),(991,436895898602676292),(992,53332622876704),(993,6510329948),(994,963849490866184201),(995,2147549191),(996,855787295642878097),(997,47834460635158),(998,29139205685253),(999,12684009492),(1000,68725584339004),(1001,1139534415480692820),(1002,2150170654704944627616123445100548),(1003,127557644353669),(1004,5839044646),(1005,508963935249285137),(1006,62125158744081),(1007,563000534983155732),(1008,8389042226),(1009,1024053),(1010,999903581619470359),(1011,9371909852130196578344),(1012,563017031214342189),(1013,62128917282833),(1014,1139528365549494324),(1016,68010194893611054185111712),(1017,2150170653798360943369593620054020),(1018,68727664713788),(1019,22541464928263),(1020,1085498367650930864),(1021,4058752127208035762198),(1022,7010591509857741045905),(1023,139104932790453),(1024,9408686255487759679633),(1025,9334899279194196557984),(1026,508963937195270152),(1027,68725181661204),(1028,981897982156251301),(1029,572024230469492830),(1030,103915996954748),(1031,46732801130504),(1032,8389304402),(1033,21103969149531606475260609450996088876),(1034,468430992404308006),(1035,495453140528185385),(1036,69827377872990),(1037,1085470876638658720),(1038,1013428677844271264),(1039,8892344072205848141984),(1040,1049457474728665236),(1041,1139540463198052540),(1042,468430992404308009),(1043,103366442369169),(1044,69827377668156),(1045,13154680941),(1046,16980517052),(1047,8302025743299115614368),(1048,572025879736934494),(1049,130303671771268),(1050,116557896908809),(1051,56630687973398),(1052,4612235519711314026566),(1053,9334710100518767632471),(1054,1013430876934635665),(1055,4686017992406793510960),(1056,139102583545977),(1057,5704392712),(1058,1013411083040686242),(1059,1139534415280119956),(1060,139100905914530),(1061,69827377872958),(1062,4685968447862754230310),(1063,139100570427540),(1064,126455112474729),(1065,123709555400912),(1066,123706333732884),(1067,507923),(1068,69825498669088),(1069,12684599381),(1070,13221855373),(1071,1139547610023395491),(1072,468430992672604201),(1073,62129319985231),(1074,1117015317564457080),(1075,8191327264457878585478),(1076,47832111587335),(1077,1144034165945630846),(1078,1035947775090065607),(1079,136349106503689),(1080,2751725590),(1081,16912310332),(1082,4649056922774018572332),(1083,172881056005570968120625322872876541460484),(1084,8389484636),(1085,572019281996030039),(1086,8389361723),(1087,1117010915222388856),(1088,69827176046639),(1089,1080990362929848399),(1090,9371792762942964875280),(1091,33853833920188962826453008),(1092,68725584339012),(1093,468430990793490473),(1094,3288719382),(1095,2751643668),(1096,5838807060),(1097,468430992672219143),(1098,57177356419108),(1099,69822545518633),(1100,16980476085),(1101,262470492037476332790708486148),(1102,3837206516650515554312),(1103,8523702366),(1104,8523595835),(1105,572024229395554336),(1106,468427692862652424),(1107,108312969494662),(1108,2751725588),(1109,57181114761233),(1110,57179973910569),(1111,468396903785209861),(1112,110016861820450415651160108),(1113,68010121088617062100770900),(1114,76170185763930494244798588),(1115,999917878962077719),(1116,972895727079120967),(1117,1144011620587798544),(1119,981897982156013608),(1120,121510263562405),(1121,277331515939624790701357154365),(1122,277332120402588641210264829996),(1123,68725651497020),(1124,981902380337037398),(1126,17114710238),(1127,132503903371409),(1128,139104932995284),(1129,108308875231240),(1130,5839044627),(1131,68725987065888),(1132,122408425186410819356295234),(1133,119688342092277903713206338),(1134,626465669999504546960073957460),(1137,954864288219693072),(1138,6912925715),(1139,563000534513369133),(1140,7859209291242790887558),(1141,8302007728900203085969),(1142,468427692862636064),(1143,2147663879),(1144,56629009989679),(1145,2150190453584585924434242635448324),(1146,131957436235919),(1147,7674638256168252850309),(1148,6510329873),(1149,47834259144711),(1150,572019281996005438),(1151,794701),(1152,132506721886381),(1153,131952670613609),(1154,7859128219301800099880),(1155,2147663877),(1156,572019281391935567),(1157,1035926878462746676),(1158,563003285842878496),(1159,52232909922324),(1160,121504558719036),(1161,712771),(1162,131404458352765),(1163,5704802357),(1164,139103322087612),(1165,9194176532),(1166,491573),(1167,120960776315013),(1169,6510313552),(1170,8302034753247350751377),(1171,6509994006),(1172,114903663280136),(1173,490949539357368390),(1174,140203706007647),(1175,140200484135007),(1176,1044951674132013220),(1177,1148550411030347951),(1178,1139543209560907938),(1179,572025879535558743),(1180,4094124070),(1181,57181517258799),(1182,8301971678658546483336),(1183,1342316552),(1184,1013428677710028996),(1185,5838635016),(1186,54432000286740),(1187,562979093835259945),(1188,5839020054),(1189,1148548761964372158),(1190,311992929976338370547801489474),(1191,5838782483),(1192,544974042382540808),(1193,8120721449),(1194,563017029335531597),(1195,88255421988844984502124548),(1196,981897982155816976),(1197,127557644492933),(1198,2535581007851702181243768159764486),(1199,2147647505),(1200,140203706294462),(1201,1139533859148005463),(1202,8117526766917052940420),(1203,4169450606598088532013),(1205,16711876777),(1206,508963937866604583),(1207,136901815607444),(1208,1139534415213011140),(1209,6510272532),(1210,1139547610023633044),(1211,118761551667348),(1212,2515298598550982996049172416266306),(1213,69826371084375),(1214,69826370846742),(1215,2576128491667288936085707345477676),(1216,999917878962151559),(1217,1085495065894527139),(1218,53332622811168),(1219,139104396050596),(1220,12080816263),(1221,5838979125),(1222,5838733320),(1223,986407079945396372),(1224,14831853662),(1225,252559716987521837668862312452),(1226,2150190453584585906418744278794244),(1227,468430992672342023),(1228,163426221028544491710826299398),(1229,508967238012510256),(1230,16711139430),(1231,1008926177124515936),(1232,238718270792957957),(1233,495453140527923222),(1234,495453140527947798),(1235,71937727887663422805770292),(1236,4686022496006420889679),(1237,119687567288493311217205314),(1238,136352261046392),(1239,65799361937179488720926154768555393065),(1240,436895898468458528),(1241,309519165997544756919495245870),(1242,32040297801484556246286402),(1243,47833453936662),(1244,572025878663061566),(1245,56628405936150),(1246,5839044670),(1247,572018181947047958),(1248,56629010014249),(1249,544992182982221832),(1250,139104396042404),(1251,1787965340110962692),(1252,51683154124870),(1253,33853944816841031409844268),(1254,1319612968828518444),(1255,68726725238869),(1256,57177826205732),(1257,279808000370424893023302664236),(1258,69827377856572),(1259,495453140528324678),(1260,2150158270771006118244577354039340),(1261,8523726907),(1262,6509723656),(1263,7584096348),(1264,572010485164728400),(1265,7584096350),(1266,126457663250575),(1267,218257487560724),(1268,468427692728123400),(1269,6174711890),(1270,8389402718),(1271,39037293477908),(1272,6376087637),(1273,7859195750754610847765),(1274,14647106646730057334788),(1275,57181517193252),(1276,712789),(1277,139101040255138),(1278,468400752277233669),(1279,7181320242),(1280,2109534022582507853437706254204932),(1281,2576128482901506729126833940480006),(1282,21103786620222155856239404744622260228),(1283,29139809763333),(1285,29140078370836),(1286,10939777126),(1287,9408879932813201547388),(1288,563009333223497749),(1289,981897982156111924),(1290,8389484629),(1291,2150173131189928839054456693186604),(1292,1035947774888738918),(1293,1148517422124515488),(1294,1085491217402503330),(1295,1148522921024987298),(1296,101167217795220),(1297,139100369002656),(1299,8191336241416805433486),(1300,127006747730084),(1301,127006747828393),(1302,418881500093194260),(1303,4612109407376003186714),(1305,15839592611),(1306,140204712648866),(1307,1842018981268070406),(1308,572024230469156911),(1309,1085491220020060320),(1310,4686022496006420889647),(1311,9150598490336890331256),(1312,1117016417612955768),(1313,9150337241971252297848),(1314,139104395534500),(1315,1121528812863422633),(1316,62127776235561),(1317,463922444504653863),(1318,136903426220201),(1320,56630687997974),(1321,572024227046481959),(1322,18777455063624665444250617059949461508),(1323,1008928926910283980),(1324,1044951674400448681),(1325,9335065932723052249140),(1326,1139514072167104672),(1327,1476558855),(1328,544997684701659216),(1329,2535563671855448907461402672087084),(1330,38085775481295445602770983),(1331,8892344074404938490016),(1332,12684271669),(1333,9187523506980572004536),(1334,139104395755683),(1335,626472621765675670899405422755),(1336,57181114777617),(1337,139102985560117),(1339,2751627281),(1340,9335065931074456166606),(1341,1315097823993462788),(1342,9150620954450769625110),(1343,132506990731428),(1344,508967237542346793),(1345,60480119693319),(1346,50583239294995),(1347,131956831748201),(1348,4169459613796068098093),(1349,8302034753246746378385),(1351,8302034752697594978464),(1352,15503483006),(1353,8855473082259047522356),(1354,1080962874736451636),(1355,29139474219027),(1358,8301967182756507205777),(1359,9335065932723455115348),(1360,1819512527668027438),(1361,32989308690452),(1362,119861063303365),(1363,468418346275315733),(1364,468418896635412488),(1365,139104395993301),(1366,1139537711398051893),(1367,51683154124822),(1368,6509895702),(1371,6510272553),(1372,69825095983126),(1373,9334881260396701040800),(1374,1085491219751624864),(1375,5838905376),(1376,6510272565),(1379,1139543212446916821),(1384,1548341),(1385,16980344885),(1386,139103322153013),(1388,6912925734),(1389,6912925737),(1390,6510190624),(1392,62871780490838325389951121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596744,get4 s2596744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178c15a83c9081d 0x96c464883b13f2 0x38418382fb0602 0x1f7a0a5c12b0d32) (w 0xf7c0fcc2710162 0x178c15a821d12ca 0x232441d85e513f2 0xc1c17d830104b6)) (q (w 0x103e095869901c2 0x4ac34c84970611 0xbec180825b1192 0x17ea184c0e1060e) (w 0xad418484a19456 0xad4250430981c2 0x97a250c5df01c2 0x17fc18484a1087e))) (q (q (w 0x232424b85df081e 0xc1c17d830104b6 0x52c095869901c2 0x2b6c2a085fa8297) (w 0xbec180825b1192 0xc260a580e1060e 0x34444889f301d1 0x52c03383090bce)) (q (w 0x17944fc85e3056a 0xc0412d88c91076 0x1a64070830705f6 0x14bc1d9412b8256) (w 0x96e24d86ee8297 0xc2637484e71031 0x4144d982730abd 0x103e1ba883c820b)))) (q (q (q (w 0x21aa250c0a90b0d 0x1cfa2afc36d06e2 0x9ac13983e907fa 0x177e0a1867c8baf) (w 0x1b72314c0671319 0xfc4224463395b6 0x16fa31dc35b0c6f 0x6ce0ca81b30376)) (q (w 0x22a20ddcadb1339 0x6ec36146e5814a 0x1bdc2ef86650a7e 0x2c413882268377) (w 0x19c05889dc8bbf 0x2c409987368e07 0x35c06c85e68e1b 0x6ee38681ba8eab))) (q (q (w 0x21aa291c5450a45 0x10b42138aa51282 0x5dc145829e8e1b 0x4cc32588a90226) (w 0x8b4332852300ce 0x2940a181470456 0x1cdc33e422b8376 0x8ae05281330456)) (q (w 0x116c1ff840510d9 0x19c332422d88ae 0xd43aa429f8286 0x192e359822b0742) (w 0x1d9e28688bb0a49 0xd261a4834d0775 0xd3617488b90885 0x219c0398043011d))))) (q (q (q (q (w 0xf5c0ca81ff03c6 0x1d9c1a488090a16 0xd341a983610de6 0xae44bb88ab0c3a) (w 0x208429183df08ce 0xd432585450376 0x1acc11583a1073e 0xbb414f867c806b)) (q (w 0xeec37c82cb0fc6 0xd4368870d108e 0xe8415c85230c96 0xd60dd822b0d66) (w 0x19f40a189f70cc9 0x151409986dd0fc6 0x119c2b3408f8df2 0x23c3598035072a))) (q (q (w 0x6560588736811f 0x127433281430cfa 0x6ec099808f03c7 0x78e09981e2811f) (w 0x1cfc332814f1129 0x112433e83330286 0x9c456e8273088a 0x4cc34f86eb022e)) (q (w 0x15742b185510aa6 0xf7c25f84cd0df2 0x23c11583a303c6 0x6ec01a83bd0da2) (w 0x78e04784690d66 0xf7c0f189df0de5 0x1b44115808f0746 0x23e3598035077a)))) (q (q (q (w 0xef40f1c1170da1 0x1bca0ffc6b3006a 0x27dc33284a90ef6 0x4cc2a286dd0912) (w 0xf7c01a83bd0da2 0x1acc04784650746 0xe7a01ac1ff0456 0x1014533408f87fe)) (q (w 0x8ae02b87c683ff 0x262c1228a650ea1 0x1be410980d10dd6 0x50c33e8133000a) (w 0x6ec01a86c30d66 0x2d41348692853f 0x1cdc3a889470152 0x1bac33e8213048a))) (q (q (w 0x1437c81330d3e 0xe8a1a6c66501a2 0x1274332446587fe 0x158c13288848a47) (w 0x143445d859f097e 0x22b41a9852a8aa7 0x119e24f82b908ce 0xf241d283df0aa5)) (q (w 0x1b0c00286f90a8e 0x11941ba83f2874b 0x133c24f861d074a 0x51c23381090b3e) (w 0x224436e81e7014a 0x3440998adb13a2 0x1b0c291834d0cca 0x44c570886a874b)))))) (q (q (q (q (q (w 0x11942af80d101d2 0xf2420283a28793 0x3f450843c9828e 0xf2415c88ad0a2a) (w 0x3a4340861d03c6 0x3440f380050df2 0x2941d286f313a2 0x19941a680671122)) (q (w 0x1b0c14f85230266 0xd635981bb006a 0x6ee13984c30ac5 0x2742001c8e50005) (w 0x4643b4429f893a 0xd3618782c28233 0x6064e281810b3d 0xe96124820b0309))) (q (q (w 0x23c21380a107b9 0xf2613e81be811f 0xfce0d481a7044d 0xe7c48f808f0185) (w 0x1122047c3ff077a 0x14aa232c3ed0ef2 0x119e1b784cf0952 0xf5c1a2831d1425)) (q (w 0x14561ff8a12868b 0x148e1b8836d1425 0x154e1b5836f1425 0x115e22b845d084e) (w 0x19322afc37510a5 0x19c429f866d15b6 0x19aa340c4ab0c97 0x19442a683c30f26)))) (q (q (q (w 0x1a0429f866d049e 0x11e40b0464b8c96 0x11620b0c9a30752 0xd2c4f243a99222) (w 0x207c0ff85148d03 0x1a4a22bc3bd08ae 0x14ec33c45158432 0x1d9e3d9866a8e1b)) (q (w 0xc023b4c0a512e5 0x49c336477981ae 0x19f429e853f0ce2 0x1ec2386c6790e1a) (w 0x7b428e479380ce 0x14f4325479b8936 0x192e33c870d0cde 0x7f60fe88491059))) (q (q (w 0x167a386c5451215 0x95a3d8caa5099e 0x22a212bc4bf0a9e 0x35c2ff47c7822e) (w 0xeec06382e28bff 0xae438682ed0596 0x15c2c447df80ce 0xd4c49147ef80ba)) (q (w 0x39241dc3df1013 0x2cc30280c7022a 0x101c1b683bb0cd6 0xd1441d866f089a) (w 0x19321a2c7ed0686 0x242c24e84cd0302 0x20f6491866e889b 0xf7c1a9834514b6))))) (q (q (q (q (w 0x219e2a0890a868b 0xd1433d871d0cd9 0x1c7648585450cd6 0x1c741ff85531529) (w 0x219c4f0867c8e3b 0x1c7433783df06a6 0x57238ec70d0cda 0x168e12282430b46)) (q (w 0x1814433c0d10211 0x27e433583ff0a46 0xdda435c5450cda 0xc7443583778c86) (w 0x18c1774643868a 0x27e42a2866c90d7 0x154c1ff866b10db 0x20ec33746438c86))) (q (q (w 0xb3c15646438c86 0xe4c177838105aa 0x19ac0598063071a 0x154c22b8605079a) (w 0x20ec337845106ea 0x1c741ef83530ce6 0x146a22bc6430ce2 0x19a43a0826500f6)) (q (w 0x11442a1867d0e9a 0x19dc38e83df06a6 0x19ec321867108ae 0x115c18e8377068a) (w 0xa4c1ed407b868a 0x19ac18e83ff1426 0x20f403d866d13f2 0x154a18ec3df06a6)))) (q (q (q (w 0x7ac4bf437787fe 0x181440584c10a36 0x148c33b866910fa 0x278433783ff06ee) (w 0x153c3a687710362 0x27e4335831d0cfa 0x190c338807b0cda 0x199c1a2867b0e3a)) (q (w 0x192c1ef83530ce6 0x10dc21d8a1280f7 0xc761f7892283d7 0x7ec08e80770379) (w 0x27aa1a2c849037b 0xaec3df437787be 0xa36146857c88a3 0x115e20d83550885))) (q (q (w 0x2661e980990b91 0xd1a2bec11d0125 0x15b21a3c6770952 0x181408e809306a6) (w 0x23fc17b456d91f2 0xbbc42b805d0b22 0x24c08883530506 0x24e3398667023a)) (q (w 0x106c0498a710c09 0xb2c01b8411082a 0x15b402780470096 0x11c025870d0416) (w 0x276c4b682e0809f 0x19dc33483610906 0x1c343398667009e 0x13e16e86710596))))))) (q (q (q (q (q (q (w 0x19dc302820f0af9 0xbbc3c0835306c6 0x1c34027864d00ce 0x11e023804b0596) (w 0x192a025c20f03e5 0x10444c8404f8a8e 0x7ce2028a128127 0xf5c049866f085a)) (q (w 0xb8606c85fe8127 0xd1a049c093073d 0xf7c33d892306c2 0xeec02382de868f) (w 0x12a429282e10692 0x11e3378679041a 0x130420a81c913b1 0x19a4418899b0e82))) (q (q (w 0x12fc0d880470cee 0x18141a3874d0ee2 0x1f7c45584570c9a 0x199c2a282c70ce2) (w 0x13c33c870d0ce6 0x19bc03d83df0572 0x11e1d0839f0126 0xe7c023807b10a5)) (q (w 0x15144098670808f 0x9ac13988a310b2 0x19ec2a781170e9a 0xf7c202840b0cde) (w 0x24e18686730cce 0x212c33884e10991 0x236434585ed0a8a 0x1dc43e181b1082a)))) (q (q (q (w 0xfd43a686730cce 0x24e049874e85bf 0x174170c69d0b99 0x284c1978add068f) (w 0xf5e08b86730cce 0x106c3b8831305bd 0x2422289230cf6 0x3ac1eb830307be)) (q (w 0x216402380a501ca 0xf72004c093022e 0xf5c004839d0c3e 0x216404986250776) (w 0x45c07280c701d6 0x7ac0238989014a 0x10b450940098126 0xbc41741eb884e))) (q (q (w 0x14c302852300f2 0x3940738113022a 0xbc3f842df814a 0x14c0318605023e) (w 0x289a1ebc34b0686 0xf5c07581130e0e 0xb7c06383bb0696 0x7ac0238a13014a)) (q (w 0x23c04980090cde 0xeea004c0090cde 0x11e17482cb01b2 0x39456e88ed05c1) (w 0xbc402e811710b2 0x19e438686730cce 0x241de866f077e 0x1742e182c2811f))))) (q (q (q (q (w 0x2b74075844711b6 0xe243398667022e 0x23c00483bd0cde 0x3941a380ea811f) (w 0x19cc333811710b2 0x19bc047835506b6 0x162a047c009077a 0x2b742c4809391b6)) (q (w 0x241c0748057014e 0x23c3398667022e 0x7ae00483bd0cde 0xb7e177834d05d9) (w 0x236c2e18589007e 0x25c1c486730cce 0x7ac06e80df13d2 0x1c341de866f011e))) (q (q (w 0xb8600483bf0cf2 0x162401f88d30745 0x199c222858b07be 0xef4337870d0ce6) (w 0xb8400483bf0cf2 0x37c04b80a5015e 0x2604781eb01ba 0xffc0f9408f8e5a)) (q (w 0xc419282c881bb 0x7ae05a84a08063 0x7ce05a801f0e6d 0x1ed407342e18f9a) (w 0xd1e058866c864b 0x19fa1a5c1090c09 0x19021a6c69b000a 0xefe09780e1138a)))) (q (q (q (w 0x1f5c15a43d78c8e 0x4ac2fa440b88da 0x102e20581490943 0x19022b6c06712a1) (w 0xa0411a40e181c2 0xfec3b54281828e 0x19b408786c08afb 0x96c330410f8d46)) (q (w 0x27e435f425b9206 0x28ba2e4c6af0b17 0x22fa2fac37f07ca 0x2722ffc3ff080a) (w 0x38c2dd828904b2 0xb940ae84490b4a 0x253c06981cd11ca 0xc8204ec3850832))) (q (q (w 0x1c4fc80050c5a 0x96609188ea81a7 0xb96090827d1005 0x2712190c0b1127d) (w 0x16ee266859f1182 0x283214bc537052d 0x574122461f8922 0xc4c495415d8486)) (q (w 0x2062188c3110ee2 0x190e37f864183aa 0x2a7a325ca6d01c1 0x260c070470d880e) (w 0x1d3e1df87ba8e3b 0x2aea3b5c11f1539 0xdb446e47bb8262 0x173e25985ce8f7f)))))) (q (q (q (q (q (w 0x23123d3c4950f4d 0x38414a47c3896a 0x1f362498816852b 0x27da0c0c4cd0301) (w 0x2a454b47d7892a 0xefe1df8a6e8fbf 0x26ba0e2c48f0389 0x124436d47f18936)) (q (w 0x1cf402483a49007 0x2752024c9010286 0x1282409c265097e 0x26d429c4817801a) (w 0x1274331483b93fe 0x27540d78750907b 0x153c082489584de 0x9cc4ea410585ee))) (q (q (w 0x15441e785609147 0x3a40668a369173 0xd6c4d848bd81d6 0x164451b83049183) (w 0x22f645e805d00ae 0x231612a82530485 0x232e02d80b701cd 0x152621785491039)) (q (w 0x20764fc80050d4d 0x1c9a469c5cf0a2d 0x78428348dd921e 0x36416d811106a2) (w 0xdb4216845483c3 0x141e19b878886a3 0x1e2607d80fd0e99 0x237e19a83331031)))) (q (q (q (w 0x238633180050ca5 0x1b02475c42b151d 0x14f436d48ed81a2 0x23b43588a5111ff) (w 0x141441b49118d82 0x1384360848d00e2 0x14f436d853b0df2 0x24441e18a470de2)) (q (w 0x93c29f88ed0cc6 0x14fc36040718cc6 0x1c647f807115b6 0x1064282c47b0e61) (w 0x1b6a476c0d104da 0xca404848ff90f6 0xf8e4d583e29223 0xab2490c5890b22))) (q (q (w 0xe4c1c6837f0702 0x25061f786b09257 0x18da182c7830609 0x105c20982f70e86) (w 0x3dc3a6416582ca 0x10641f083d5088a 0x1d0e20c86428c6f 0x16c43f78aa905dd)) (q (w 0x13c627885f10be6 0x1396272815108fd 0x111a2f9c2cd1149 0x13244e748a586aa) (w 0x1e724a3c5ef05ee 0xdd422a4951893a 0x25961fa892288ab 0xfc422183130ab9))))) (q (q (q (q (w 0x25a604787ec8627 0xe4a3b3c7670c99 0x119415d897781f6 0x1d9c337498387da) (w 0xa1410c825c8ecf 0x1e6a12ec7f10aae 0xe1417f45578986 0x105c21e803b00be)) (q (w 0x1f3217fc2cd0be6 0x1604338865109be 0x19e420882930a82 0x194221ec66d009e) (w 0x21842e245f38a82 0x10f42f983af0a66 0x23c336867d0c9a 0x141c3ad408f8ece))) (q (q (w 0x139c2ab868a875f 0xd5417f443d86c2 0xc4c21e88250eb6 0x1d0c49b86370dfe) (w 0x242a7866d0832 0x19bc3338673011e 0x23e3b383890c9a 0xbfe02789690cf1)) (q (w 0xbfc33d849d011d 0x13c33c864d0ece 0x11d447683d8811f 0x1cfc07b85f485ff) (w 0x1bfc2218335050e 0x111418988a11032 0x1dc40d886670ce6 0x3de2a786c907da)))) (q (q (q (w 0x1a2c232831712ed 0x1dc40d886670ce6 0x10542a786c907da 0x1e6207bc0f70836) (w 0x6c422b86670ce6 0x260c2a785610ee2 0x153c2b0866b0a1a 0x19a219ac66f0012)) (q (w 0x212c19a843d8a8a 0x114219ac66f0d42 0x10f44bc857b0a5e 0x1a84004866b0cce) (w 0x115c54a867706c2 0xcd4337804f0cf2 0x137c10589a688cb 0x1434047852f0af6))) (q (q (w 0x131a23ac33508ca 0x11d422885ad0bd2 0x199c33984650a1a 0x2435084570cd6) (w 0x11a2228c3350cde 0xe2c39082b90952 0xe2e286866b011e 0xbb41ad801d0d11)) (q (w 0x1514338401d85d2 0xc343ad446588f6 0x199c339844d0922 0x1136286804f0cf2) (w 0x24ac22684650039 0x15ec0e8803d055a 0x14bc1c082410486 0x19ac339838b0a6e)))))))) (q (q (q (q (q (q (q (w 0x19bc00486a108ae 0x298200ec3350cf6 0x7433b8361087a 0x19bc027867908a2) (w 0x1a3404381f0803b 0x173c2d582bb0b72 0x15dc4cd8a610356 0xcd61b084490886)) (q (w 0x1c8425488090119 0x23604786770cde 0x23c0b48673066a 0xa1c142804f0cf2) (w 0x23219ac66f01ee 0x7407b8335092e 0x19e4004866b0cde 0x2433583ef009e))) (q (q (w 0x259c4ea401d8cde 0xcec18989b30d16 0x1bfc31b8285050e 0x19cc33b8a9506c2) (w 0x19e42a784190cce 0x292c40a408d809e 0x19c4252871481ef 0x1bfc04680f7011e)) (q (w 0x19b420c87ed0cf6 0x13c33c866f003a 0x14941f0876e81ef 0xa1c49b84df0eb6) (w 0xd542bf850d0a9e 0x199c339835306b6 0x1244244808d0416 0x7433687ed0cf6)))) (q (q (q (w 0x3dc485808f0cde 0x2782046c04f0cf2 0x1fb433d808d07ea 0x19e4337801d0cda) (w 0xb341da401d809e 0x236337841701a2 0x241c2c8809d11a9 0x27606880e90076)) (q (w 0x19cc04e835b05ed 0x23404781690cce 0x1fb433d866f121a 0x45c0278679074e) (w 0xfd433789230cde 0x19e41d387ed0cf6 0x1cb2046c66f009e 0x76046866d003a))) (q (q (w 0x59a046c1c11065 0x6140c6808f808a 0x27610184a9027e 0x1a1207bc6230301) (w 0x19c402786791216 0x19f4396866d0a82 0x10bc1c8801c82cf 0xe0c1d74181803a)) (q (w 0x20643858643061a 0x104438b83b1076a 0x34433d812108b2 0x19cc0c0866d0fda) (w 0x59c00e850d0cce 0x4220c0c04f0cf2 0xaec15f85cd0d3a 0x19b20e0c6670ce6))))) (q (q (q (q (w 0x704335800910ce 0xbbc389867b0a0e 0x18141e6806305e2 0x6041a983750aa6) (w 0x1c5a0c0c167003a 0x1274326820b08ce 0x6040278679003a 0x11641ba834a8303)) (q (w 0x60433680d10242 0x18c42141c1803a 0x48422c83750c0a 0x59c004866b0302) (w 0x297a0c0c1c1003a 0x2cc49581c1819a 0x19cc52d832f0407 0x19ac0c083df003a))) (q (q (w 0x149c48a82a4866b 0x1dc412884bf0416 0x153c2b082651036 0x189409083350cf6) (w 0x1ec1ef8167003a 0x14aa19ac04f0302 0x944106807902fe 0x1dc440d8605097e)) (q (w 0x158413281210212 0x19b433d80d10a9e 0xcd4004840701ba 0x59c0c083df00f6) (w 0x1ee00e804f0c4a 0x145c28d81ab0995 0xab42f5835709ce 0xc5415f83e70d3a)))) (q (q (q (w 0x324066838f071a 0x15ec11f847e81bb 0x14cc2a286710cd2 0x19cc05980dd0a5e) (w 0x2433586770cce 0x19ec54a81670fda 0x37603d804f0cf2 0x169c2c8821b02b9)) (q (w 0xf9c1fc85cb05ee 0x60627084e71256 0x146c00dc1ab0035 0x4b41a983358a2e) (w 0xa0c14382a51092 0x8240c0897d13b6 0x15c03381130c9a 0x394302805300ba))) (q (q (w 0x374059810901ce 0x19dc33386730c4a 0x59c3f680090cd6 0x13c33c867b152a) (w 0x2a5433c40dd80f6 0x3a2096c07b009e 0x19c0c0c8910f12 0x121c251864d0697)) (q (w 0x34406e816709be 0x4a21c5c5450cda 0xe2c0a68391937e 0x59c2a2866d01a2) (w 0xe4606883908717 0x19b44bf84c31145 0x21b41d7c66b0012 0x18f414282871032)))))) (q (q (q (q (q (w 0x19cc1c5812d1096 0x153c03d86770cce 0xeba1c5c16701ba 0x18f41d7c6670ce6) (w 0x212c14382850a9e 0x19a433b8a931032 0x13c33c816700f6 0x39c04380e487cf)) (q (w 0x16cc2dc80ab03e2 0x130c11f815b0b56 0x26a437487cd0906 0x27e44f887270a0e) (w 0xa14143881907ce 0x19a4549884b0c7a 0x199c339838b0ce2 0x1ec33b801d087e))) (q (q (w 0x3742a7804f0cf2 0x86441d408782ce 0xc444db81050756 0x199c339866d083a) (w 0x153c23980870596 0x1ec33b84e709d2 0x16ba06ec1670dfe 0x215c3f780df118a)) (q (w 0x22e4261850f05de 0x19cc39389cf121e 0x13a400e843f0cce 0x1bfc03d867709ce) (w 0x243358311074e 0x37404382cb02ce 0x1d3407c838c81bb 0x26cc531837f0bea)))) (q (q (q (w 0x13a433386730986 0x1ec33b816709ce 0x3e41fd877081f3 0x272433640f982ce) (w 0x3e433581050012 0xb2c33386730622 0x59c27384e9010e 0x15dc142807b0cee)) (q (w 0x19e454a816701ba 0x206206ec07b009e 0x59c03d8677075e 0x3e44f8881881f3) (w 0x18f44258285050e 0x19dc0b3812d0a9e 0x165a0adc0dd00f6 0x130c2d585b900ce))) (q (q (w 0x237c4d486e905de 0x3e44fc815b0e4e 0x18f414282871032 0x19cc2a780dd1096) (w 0x59c00e843f0cce 0x21c165807b0cee 0x3c43c640dd825a 0x18145148523028a)) (q (w 0x254403182b90c9a 0x11641a982ef05d2 0xb74165842f0242 0x1fb404382d914b6) (w 0x740278679025a 0xe3a06ec0dd0cf6 0x25b400d40f18d12 0x120c4ed872f0a2e))))) (q (q (q (q (w 0x19dc33980830f9a 0x59c33486710596 0x19e403d80dd1526 0x6e0438353009e) (w 0x6c302835310d5 0x37454980870596 0x6e027867900f6 0x24335837708b1)) (q (w 0x18ac208866d0242 0x14b4299857b1016 0x19a4549801b08fa 0x21c16580dd0ce2) (w 0x7403d867702ce 0x15a2004c04f0cf2 0x1f144e1401b89fe 0x2200ec1e7041e))) (q (q (w 0x270435b404f8f56 0x208c15285bb0506 0x18c426681fd0e76 0x20b203dc65515a2) (w 0x1cf4004408395a2 0x100420488c8810f 0x3e613e800881bb 0x1e7a096c3150f2d)) (q (w 0x18c43d58009068e 0x10c4464414584ca 0x294119415b8852 0x9240c180531286) (w 0x191c39e854b0286 0x2fc0af85e482cf 0x8bc1198141101a 0x50c124800502ce)))) (q (q (q (w 0x59e05f88b48283 0xa3c14587ab0ed9 0x1ff430d42d98c8e 0x3a43238113022a) (w 0x1b6c2a286c101a2 0x8cc09980670fae 0xb760b3866305b2 0x1c8c03e842f0221)) (q (w 0x2034052888f018e 0x1f5c099822f0466 0xb6433185450db6 0x24a03ec2dd087e) (w 0x150c37c42d993d2 0x22a4057869d05b2 0x19c34d86e7022e 0x1f43678ab10d9e))) (q (q (w 0x1b3a03ec83d0cc6 0x97218ac663156e 0x162419d825d87aa 0x3f407d86f90de2) (w 0x1d6405380af01ea 0x3a40898891141e 0x344323869b0dce 0xc5456d86db00ce)) (q (w 0x1b0416e80370cc6 0x127c480403780fa 0x9ec10282a480fb 0x9ee14b8868840b) (w 0x22a4057869d10e1 0xa5e033811705b2 0x1e6216cc3b7046d 0x15ec19e873f1472))))))) (q (q (q (q (q (q (w 0x242434542dd8dfe 0x86c28a43158e0a 0x1b044fc86b08437 0xdde3dc860c868f) (w 0xa2c14784d10b7d 0x14fc32a438b8536 0xebe1278a468757 0x280c39b80df02e5)) (q (w 0x26ec14280c9019a 0x1bc21dbc1550eba 0x24ec0eb43d58fc6 0xa1c0e784ed02b2) (w 0xb8430a80e482b3 0x6b41098267022e 0x7344ca41cf843e 0x75e109871b048a))) (q (q (w 0x8418780cd0fe5 0x1124075838106fe 0x16143d787c101ca 0x87e08b83ef0166) (w 0xc3e0d1829304c5 0x1f8413883f50ea5 0xe32214c6f107cf 0x9c44ea443194c6)) (q (w 0x1954081860c887b 0x27e435941038d46 0x27e435344438d86 0x12a228c6b7089b) (w 0xda025c8cf1026 0xde36083470282 0x1ad20a0c81d0d6d 0xc84305446592c6)))) (q (q (q (w 0x11d61e0837a88cf 0x592038c0710d9d 0x2fc11a41658b22 0x104e2098aae898f) (w 0x9c427fc3f50ac5 0x35416983b48a2b 0x148e260856281ab 0x91a292c11d0221)) (q (w 0x86e00082430436 0x1ff2121c5011295 0x205a280c801143e 0x1c9a2a5c0170026) (w 0xd8c30b45538aaa 0x1efc386845c86c7 0x3a222ec12304b2 0x4842a44557906a))) (q (q (w 0xf7405082b48aff 0x221eec39d123e 0x1f2c329424d849a 0x161632a82d101a2) (w 0x11aa125c24b0011 0x14f4253829d0366 0xeac3f381248367 0x14ec29e86590a7e)) (q (w 0x14fc2c241258cae 0xa7629e86590712 0x23ac0ff8abd117d 0x194c1e185858242) (w 0x275a092c125053a 0xa7627082d1091a 0x14ec332853d0cb2 0x4961d581250cbe))))) (q (q (q (q (w 0x19921d5c8810a35 0x218c49545978a86 0x150c32a45a78a66 0x49433080050b5b) (w 0xe8616383a08b77 0x14bc05688fb1331 0x9c447385610f3e 0x12c432f40ad8426)) (q (w 0x2b22dfc5bb0cc6 0x51c18740ad87ea 0x2b400487ab046a 0x16fc4998107131e) (w 0x198c21f86210c9e 0x25cc14980a50b76 0x2b420889ec815b 0x16ec33185970caa))) (q (q (w 0x193c10f40ad8cca 0x2b432981078cb6 0x150c09282ae815b 0x19d2056c665015a) (w 0x2d40734147911a 0x12bc3b242af80ba 0x10142ff83950486 0x194c286845b08b2)) (q (w 0x19844fc88e10ab2 0x195c21a86648487 0x19543328243015a 0x49405686570b2e) (w 0x16b2121c6650526 0x165e332830f93f2 0x140c2d6c4f70cb1 0x94433286210f56)))) (q (q (q (w 0x146c0f382a5054e 0xd4c332858109be 0x143448182430896 0x49433083bd0caa) (w 0x165c32980ad0cae 0x1caa128c6650526 0x195c14983db0bfe 0x194c1288243015a)) (q (w 0x195c09086650b2e 0x15044284243815a 0x16b42a0866484a3 0x19841de865504a2) (w 0x19940568657024a 0x197c05686570b0a 0xc3c32940ad8486 0xa8a056c665015a))) (q (q (w 0x1962121c2a7126a 0x94632f80ad0e82 0x1384405816104d9 0xa1c082416181a2) (w 0x212c4ed863d083e 0xc3e2a7897b1032 0x2bc44d869d11dd 0x45c05d88db13ce)) (q (w 0x105420d865b0c9e 0x1514428444b815a 0x194c4fc86548a07 0x1b2446187708b0b) (w 0x10542a783ed0622 0x17c414645978836 0xa361aa84410b62 0x2292220c9f911c1)))))) (q (q (q (q (q (w 0x13a41d54417882e 0x1b9c00286a88757 0x29409982348b5b 0x19c44881e702ee) (w 0x1c090827d054a 0xc520bbc3a708ca 0x1a3415e86ed03da 0x1ab43f8858900be)) (q (w 0x137c0a68487093e 0x1cc41ec82cb0672 0x141d883b50826 0x27e42ac834d0b5a) (w 0x1064450838501aa 0x1504359817701a2 0xa0202fc9f9000a 0xa2c0038891014a))) (q (q (w 0x27e4002862d00be 0x17c3a7844080bf 0x1a02fc0070ab2 0x124413640078e9e) (w 0xdc4459417785a2 0x4b41ae82f084db 0x4f609e800884fb 0x22117c22f0011)) (q (w 0x9d400442338466 0x8d611a800884eb 0x30a11bc2370011 0x2fc00440c3843a) (w 0x8a61148008817f 0x22060c0c10011 0x50c00442498492 0x5260a480088287)))) (q (q (q (w 0x22140c84f0011 0x241400442bd8e52 0xd364718008862b 0x220f2c1e50011) (w 0x25bc00443858c7e 0x3e0078008890f 0x222d6c8e90011 0x288c00445b19436)) (q (w 0x16fe50e80088b77 0x2219fc33f0011 0x24c400445c59442 0x17ae52680088b97) (w 0x1cd22f9ca590011 0x1ffc00445f5843a 0x185610e8aac8c0b 0x2213cc2790011))) (q (q (w 0x8741df44d589aa 0x18964ad8008877f 0x2231bc7590011 0xe9400443c98792) (w 0xb961728008874b 0x22024c0490011 0x874087440b8816 0x8c61188008821f)) (q (w 0x2201bc0370011 0xb640044205840a 0x131e263800885b3 0x220b3c1670011) (w 0x1f4004463f9132 0x26280800880fb 0x1d120d9c21d0365 0x1a9a00fc021003e))))) (q (q (q (q (w 0x1d82010c6af0a7a 0x150435b421d82d2 0x1a8c35c82028a03 0x37606e832f07be) (w 0x8d2321c0cd0fed 0xa6c14580910372 0x40a0dcc76b00f2 0x15aa081c60d022a)) (q (w 0x37415e8a6901ba 0x43a14dc6a301bb 0xa52326c29b0426 0x11ba14ac0c7086a) (w 0xe4c25f82b90286 0x1c9a328c3fb0ee2 0x153c2bd86ff067a 0x110c05986508ccf))) (q (q (w 0xd1c318864d0b62 0x16c635181210536 0x1a8c14d83fb068d 0x176c05b89c68c9b) (w 0x255421083930a6e 0x251a17ac2f5025a 0x2dc10d80cd146e 0x10fc17a8667121e)) (q (w 0x16c432a86830d72 0x19342b087710362 0x1a8c2bd86ff067a 0xbd614d83470a9e) (w 0xa0c152820f0205 0x16c409086bd05ea 0x153c326856104ca 0x2272081c29b068e)))) (q (q (q (w 0x163c465805b004e 0x20441c986430702 0x195424c86830166 0xa142d981030b62) (w 0x15843b881b10d72 0xa6c1a3854f0c9a 0xbba17ac2870d46 0x20422edc8df0a0e)) (q (w 0x1a0c35c82dd06fe 0x2812328c1b10a9e 0x139c4fe80970d12 0x95449c815312ba) (w 0x14442738651118a 0x130417a857b0dfe 0x15843b881030932 0x1a0c35c854f0c9a))) (q (q (w 0x1954351829b068e 0x150422141038b62 0x19540aa86b70206 0x14dc4f542558b62) (w 0xfec35182550482 0xbd6351829b068e 0x914260c5371021 0x1a8c14d834704aa)) (q (w 0x5d410287c484ab 0x19542868499052a 0x79c12a823f0b62 0x48417a8283054a) (w 0x1ada102c1030886 0x1af400ec541003a 0x195409082a5040a 0xa0c08184430b62))))))))) (q (q (q (q (q (q (q (q (w 0xa6c1a3885b05ea 0x95411d810f0d46 0x89a081c29b05ea 0x18c1904205826a) (w 0x51214ac60d04ab 0x48415382a9051e 0x1b0214dc6bd0416 0x1af404182f58fc2)) (q (w 0x195414d82490426 0x48403d82f48107 0x20c0b486bd0426 0xa6e3bd86bc80f7) (w 0x84c122889706f1 0x1954503824a868f 0x99c1a34379849e 0x1adc0aa86830d72))) (q (q (w 0x92c39c8a0b0a7a 0x89c1bc824f0caa 0x1d741428a030162 0x1a0c35c80c90e72) (w 0x92c1098245019a 0x1adc127865502aa 0x2d44d042678a7a 0x99c38f82a286f3)) (q (w 0x1d7414283468b63 0x18321a3c137026a 0x1adc0aa811d0fba 0x1ae41a3464d8a7a) (w 0x14f435b81550d06 0x1b0451a85b0868f 0x19341a386c30fc6 0xbd21a3c2130c62)))) (q (q (q (w 0x84c1a386bd0bea 0x21221a3c19502d2 0x1a342b5805303b2 0x12ac23682b9072a) (w 0x18c423086b512d6 0x4cc1a3865504ce 0x14f435b848d032a 0x25ac10083c4832b)) (q (w 0x62a0ecc2670c62 0x47414a418b9236 0x1ad408b818b0f76 0x18c43f086c10402) (w 0x12b4133820b0426 0x1af405883470caa 0x25ac1e1810e8317 0x84c2ac83470caa))) (q (q (w 0x99c23081d8821f 0xe541a38654872b 0x762087c10f0d82 0x62c1a38655032a) (w 0x62e39c87490d82 0x62e0c5810f0d69 0xd6412988810cb9 0x212c4ea89a90a32)) (q (w 0x6562a7863d1032 0x76601089f90d6d 0x163a0dec1bd009d 0x4ea02cc69300b2) (w 0x16fa09dc4c3139a 0x1aa427c43958c5a 0xc3f744f98cfe 0x19fc07484f90b4a))))) (q (q (q (q (w 0xe08b86a301a2 0x554353849f0e29 0x1a8c20c80d107b2 0x36c1da40038006) (w 0x60435840db87b2 0x2b6c03386a701a6 0xc35286a301a2 0x58624581608303)) (q (w 0x26cc08283fd0ee1 0xa1c142841f083a 0x1aa4244804d01b6 0x58435380d10cfe) (w 0xf6635186ad0a9e 0x344026857701b5 0xd2a27cc4a30917 0x13e4329834b81a2))) (q (q (w 0x1a9c354867f061e 0x14341ec854f02c2 0xb4c49441618d46 0x20422d87ef025a) (w 0x48412285af142e 0x84c3be88950152 0xa14208841f083a 0x13406d8395050e)) (q (w 0xf1c0bb86a7094a 0xc0c086a50ca6 0x1aa406881610d5a 0x153c2a386a30cfe) (w 0x1a9c06980208007 0x1264003865281a7 0x1a9c01080d30d5a 0x1a8c01086a700be)))) (q (q (q (w 0x1ab424b805e800f 0x18b40bb84d50d4e 0x34e07c882c80bf 0x586165847b0f29) (w 0x60612189fb1035 0x90e32a84930a01 0x7560e881d50eb9 0x64e0c985bd0511)) (q (w 0x1af40a2882d05e9 0x2740d141458426 0x13f40a28249010e 0x21e35e863109ea) (w 0x2761ed84391191 0xa262c085290ff2 0xa2204ec3730139 0x82c04382930952))) (q (q (w 0x1c7c15040878d7a 0x1a72144c5470ec2 0x22a41aa85cd0046 0x1adc1f087d710e2) (w 0x1ae415e849f0d82 0xa861ef86550d06 0x111415082130511 0x16042088447130a)) (q (w 0xa262948293022e 0x149c2c084cf02b5 0xa2614982890d6a 0x104404e88f90c19) (w 0x1ad41b7815a813b 0x2761498581013a 0xa2200ec01d0ca9 0x280204ec01d013a)))))) (q (q (q (q (q (w 0x44c306816b00c2 0x51402782a50c5e 0x268c06680c90526 0x13f435b824302aa) (w 0x7404e84df09ea 0x1a0c31880870caa 0x14ec35f401d8d7a 0x73c39b401d803a)) (q (w 0x1ad4030c0b10f3e 0x21e34186b900f6 0xa5a04ec1210c6d 0x1a0c35c8145893a) (w 0x14d4272860082b7 0x89c1118135026e 0x141c23d875a839f 0x4a43c2889f0e62))) (q (q (w 0x1dc414383f107c2 0x34420c80011372 0x1e14282808a8487 0x2d420c80d10252) (w 0x7ec03b89108117 0x1de08e804f037a 0x19820b2c90702c9 0x22e450b4289824a)) (q (w 0x127c06d804d083e 0x5dc1e886590cbe 0x153c2b0831901a2 0x193c32d80ad13aa) (w 0x180a14bc38911c2 0xa0c02582a190ce 0x2b440c86ff09be 0x12e22089ed0cae)))) (q (q (q (w 0x394192811308a9 0xdbc1de845285eb 0x42412c86028633 0x22fa12cc0c7077a) (w 0x10bc12c85ff0632 0x109c0cd82f484b3 0xef4063825907fe 0x9661a989248337)) (q (w 0xae417682e90f6a 0x208429042f5873a 0x12fc1328315046a 0x198c3b8874d0fc6) (w 0x101c1b5834905b6 0xb2c17a83df0bfe 0x199428183bd0776 0x66e217819b0a86))) (q (q (w 0xe741ee82b9008d 0x20bc1a983710a96 0x188407283250226 0x10bc05285ff077a) (w 0xba412c8602808f 0xb2c1ce82b90682 0x10bc02380c70776 0x140c2ff865f077a)) (q (w 0xef42ff839f0336 0x1e40f08778808f 0x9442b882830ed6 0x10b431080ad0246) (w 0xd0430181e186da 0x198c1cd82b9058e 0x66c32f8503108e 0x9461de80470a8a))))) (q (q (q (q (w 0x96630181150f6d 0xae03c802b005d 0x9641a8836d03c2 0x15140cd80a50242) (w 0xbe1288047077a 0xd04301811f06a1 0x198c4b884070572 0x66c32f8047005e)) (q (w 0x202017c3bd0a06 0xc3c274839104e6 0x11e06888c502ee 0x212c12381d10f85) (w 0x9cc20f88cf0506 0x11c32f804b0542 0x2314132864f0cb6 0x19540bb844101a2))) (q (q (w 0xa82023c0ad005e 0x240c0268283119e 0x19540bb86590912 0x228a026c0ad005e) (w 0x107420f868b0362 0xb4c06a8311137a 0x193c32d804d008e 0x2b401786550882)) (q (w 0x1e3c3ad404784ca 0x11641ba82a0809b 0xa5a040c3df0822 0x11c4ea843f0986) (w 0xbc32a8441015a 0x197c040804a81ab 0x153c2b0812101aa 0x195422080ad008e)))) (q (q (q (w 0x1904350402f805e 0x17b43cc858d11b2 0x156c26484570bd2 0x15843bd80478362) (w 0x45c43e8add0ee2 0x153c327865b07ea 0x12e0178657015a 0x188432f87610301)) (q (w 0x151c12a8603023a 0x3e4416865e8103 0x1d5a06ac04b0cc6 0xbc32b81170896) (w 0x12c0408662805f 0xbe144802f01aa 0xbc3298a730579 0x18d2025c8310cc6))) (q (q (w 0x2cc42a408186ea 0x194c216836b08b2 0x1ea206ac02f0b0a 0xbc32984590166) (w 0x28dc04d8324823f 0x1a2417b82ad0a72 0xafc15d82d508ee 0x1ed41e682f105de)) (q (w 0xd4c1b78375117e 0xbc329864f0cb6 0x47c09187b48137 0x26c217811f88b2) (w 0x153c40c84eb01aa 0x21442c287130cc6 0xbc025865f08e6 0x11a025c1250cc2))))))) (q (q (q (q (q (q (w 0xfb43b8831304a6 0x11e2a786ff0d92 0x194c02586490cad 0x231a025c0ad005e) (w 0x2754261873f14c6 0x27e42a286548137 0x12c32c802f0ca6 0x6061b08a608097)) (q (w 0x23041c980e30d19 0x26cc4bc83eb0576 0x106c09286610302 0x194c3278361082a) (w 0x1964270848d005e 0x145c0d585aa8303 0x10841ae85d90a36 0xe9c327865b0e4e))) (q (q (w 0x12a0cdc4e1091a 0x6ae017865313e2 0x196402581810336 0x12fc23441818a8a) (w 0x16a41ab82b90a2e 0x143402584af0302 0x151432c84e1091a 0x13844ed4181824a)) (q (w 0x25b425d419b8cb2 0x12341b081e18756 0x782128c65909c2 0x6ac39341e189c2) (w 0x196c0f0833306ba 0x196424683a70c9e 0x15140cd818104a2 0x1c4c32f41818096)))) (q (q (q (w 0xaec393419b8302 0xf3417782f1066e 0xdbc1ba88bf0f6a 0x196c06a811f06a6) (w 0xe9c02584110c9e 0x197c09286610922 0x194c2a286590302 0x230206ac43f005e)) (q (w 0x1e6415d835b154e 0x1dc416a81b11256 0x106c1f686c90b2e 0x47e2a78491082a) (w 0x198c08f80d50cad 0x60409286610336 0xbc329864f0cb6 0x12e2a286590096))) (q (q (w 0x35644081c70975 0x47e19987010dd1 0x194a025c04b0159 0x12c32a802f13f2) (w 0x196442886aa8097 0x196c286859f1396 0x1fbc1774181897e 0xa1c28388df0b5e)) (q (w 0xb740c0825b0d16 0xe041bf82b90576 0x9ac40383930a66 0x2b42a7856104e6) (w 0xf7c327865b0f4a 0x194c09286610096 0xbc32980b3005e 0x194c32d8202815b))))) (q (q (q (q (w 0x100445f832f005e 0xf7c05686630812 0x52411a404b8096 0x12c0838656815b) (w 0x8d2017c02f0ca6 0xcbc2a5404b814a 0xf7c20484011256 0x1d843e78a5c820f)) (q (w 0x100c08341258a8e 0xf420484010ed6 0x76c0ba82790422 0xa2c152811103ce) (w 0x3e407080c7005e 0x60626c8568807b 0x10bc09280f9007a 0xbc03380e7093a))) (q (q (w 0x19c075811301c2 0x604145403d805e 0x7f415280f90c96 0x60615c80f90c96) (w 0xf40c083bf0249 0xbc03380eb0226 0xf62a383890572 0xe24092c9f90205)) (q (w 0x101c09081f68303 0x123443782ee8337 0x11643778353147e 0x1b641688a411476) (w 0xc0c17c86bf0c2a 0x66c1e183bd080e 0x10cc54541ab8242 0x6ac00282550c1a)))) (q (q (q (w 0x4840cd83bd080e 0x6ae38586be8337 0x62c56d8201005d 0x2b6c01741c790be) (w 0x17240e38267049e 0x21bc19041c78336 0x23423841db8c32 0x5fc47b803102f6)) (q (w 0x1e41048091127a 0x1c940ed809186da 0x14fc3b0819b087e 0xdb41a2882682f7) (w 0x14fc32282550c32 0x5ee17c81c702f6 0x27e429e853f0d6d 0x71e2a286d882ff))) (q (q (w 0x5ec010817f0b92 0x93c100417b8336 0x209c048876082ff 0x20d423340918242) (w 0x151c11182650122 0x66c10980b10c5a 0x95430941f782f6 0x7042b580b9020e)) (q (w 0x143411182650122 0x5ec2a3819b0426 0x185a083c1f70172 0x133400d41f784aa) (w 0xd14048401b86d6 0x41c00d81f706da 0x5ec2a3819b05f2 0x2c164864a8037)))))) (q (q (q (q (q (w 0x6e17c819b0036 0x3da048c54504c1 0x122424e802f0416 0x1d7c50c40f78122) (w 0x244105862301ee 0xbc24884890036 0x6040034091893a 0x1af2048c4910122)) (q (w 0x29e207bc0051556 0x3dc083c3bd06f6 0x24600d84970122 0x3de26686270acd) (w 0x5ee00d80910a7e 0x244377848d038d 0x2a1a0bdc53f02f6 0x606070853d02fe))) (q (q (w 0x1afc24686150db1 0x2440bd81810dde 0x3dc55588d082f7 0x24600d809102f6) (w 0x3de4fc870d0e25 0x6c07b810f0d7d 0x10bc04081da81ef 0x14fc07b801b0c4e)) (q (w 0x2b442b740f781ee 0x1212087c40909a6 0x994416417b8fa6 0x6c087817b0e12) (w 0x41c03d410f81ee 0x143407b810f000a 0x15fc2a5407b8036 0x1aba07bc3c108ea)))) (q (q (q (w 0x2b5407b862714e6 0x15aa07bc07b0036 0x1ec00d854b0802 0x99448c870904ca) (w 0xc7c2b741078e12 0x10bc568810f8812 0x3dc083817b0242 0x172200dcad50036)) (q (w 0x1dfc359817702fe 0x1c56d82d1005e 0x2b5400d81070d46 0x6e03d80e10122) (w 0x246168848d1009 0xebc07bc44f0579 0xcfc359805f0b92 0x182c41a80910d5a))) (q (q (w 0x2b6c01785bb0246 0x1e00d86a3000e 0x127401784890be5 0x9b41dc81b880bf) (w 0x1214084860b08ba 0xa0421787d3021e 0x3a40738113014a 0x1abc316802f00ce)) (q (w 0x155a048c0f90a7e 0x2442dd81130246 0x34a048c01b000e 0x19430541078036) (w 0x1c1c079417b8d5a 0x9b403c876b0372 0xbc242810702f6 0x10bc3e985bb021e))))) (q (q (q (q (w 0x244063812105ca 0x1c29f86af00be 0x1e00d80f90c5a 0x1c00d84070579) (w 0x17e00d82bc800f 0x256403cc0671085 0x16ec40f8375005e 0x1c00d812110a6)) (q (w 0x24602f840906f6 0x19c07380a50159 0xeec06380d70942 0x26042dd8343005e) (w 0x6c07c812110a6 0xdec048854b085a 0x16ea02fc05f0812 0x24602f801b01ee))) (q (q (w 0x14fc30c8a77005d 0x2b600380b30122 0xae050802b0189 0x8d40a4887f0371) (w 0xa8c34a82630056 0x18fc26c89ad054a 0x3e4216836d08b2 0x48c32280070712)) (q (w 0xae00d853f015a 0x14fc01586270579 0x1642d9402b8036 0xf41c940598002) (w 0xf7c01580910166 0x6e00d82bd000e 0x1c1c489f901b9 0x294c3ae40078036)))) (q (q (q (w 0x1a444cb401b850e 0x85410b8137039e 0x125411182270a6a 0x32406685828057) (w 0x203c01c815c807b 0x166c2d0803d0f0e 0xfd44a0403994f6 0xe610980388123)) (q (w 0x2b7402e869d0125 0x15aa049c0eb01ca 0xba007c00f072e 0xc0c20640ad8286) (w 0x3e424340dd85f2 0x291c1e283970316 0x3ce3898267000e 0x7407c85650365))) (q (q (w 0x3ce07987130a1a 0xf12043c50d010d 0x3cc0438605001e 0x1c286801d0d86) (w 0xa62478028801f 0x12fc01488270c19 0x14f435b86310ade 0xa6133800f0d7a)) (q (w 0x21e34a811d054d 0x99c318828b06ee 0x9fc07c82770162 0xa601786b50052) (w 0x1ad408b800f0535 0xa6003802907be 0x1af423089df0d69 0xf7c014824d001e)))))))) (q (q (q (q (q (q (w 0xa2079c0290bd6 0xb5c35a40f78bd6 0x159c25f80f708c2 0x14ec36184e101e6) (w 0x14f435b800f0d7a 0x21a007c029049a 0x99c12a860d0516 0x3c318827704fe)) (q (w 0x18c441382948053 0x3e1338029001e 0xba014c18d005d 0x124424e85fb0092) (w 0x20a2024c4a10912 0xc9c2b440f384ca 0x222a07bc0f9057a 0xd841b141078922))) (q (q (w 0x50e08c8018821f 0xba0a4c4ab005d 0x10dc4cf415d8312 0x81c0e1417b8876) (w 0x6061438a3882ff 0x1b620c4c53d0d6d 0x182a0c5c48d092e 0x39a0c6c60d13f2)) (q (w 0x173449587ef1126 0x243c43183810576 0x125c4a2838d0726 0x6ce165888a8337) (w 0x6e6213842d0615 0x22f20e1c3bd10a5 0xc3417b83690112 0x70c2f182c91112)))) (q (q (q (w 0xcc42a285fb1386 0x127445682ed06a6 0x4ac033853f0d32 0xae401782ab0bba) (w 0x1e2450641c3887e 0x2b6c03380e91122 0x17dc06882b5005e 0xd4c03182f0839f)) (q (w 0xf7c20784530032 0xef451984bf0aba 0xad415c81b90592 0x14820dcc4a10a9e) (w 0xbe4267831b0a16 0xad40ce85e70372 0x14fc34c85fb0922 0x261c2f285450942))) (q (q (w 0x6e62a188a70942 0x12a400381c30bc9 0x15b20dcc4a10372 0x1a6401785fb05a2) (w 0x128425384a9093e 0x73c2f241c38572 0xe920e7c1b9000e 0x4c445381cf0fc6)) (q (w 0x17940e184a1056a 0x6e60dc85f7000e 0x6c17585070e7d 0x144c137818700a6) (w 0x275414680490416 0xbc3b883f107c2 0x17740958491093a 0x17f409882b90556))))) (q (q (q (q (w 0x261c2f2854f0372 0x28cc25f84a1114e 0x1c7200dc489056a 0x12540178187849e) (w 0x191429e85fb0387 0x6e24482b50036 0x19120e7c2b50c3e 0x6c50681cf0386)) (q (w 0xad200dc2b50912 0x109425084a7030e 0x17da0c3c53d0bf6 0x2a4425f85450486) (w 0x229c09584a114fe 0x70e0dc85fd056a 0x2c411a826509fd 0x6e42fe80a5097e))) (q (q (w 0xfd42fe41cf914e 0x1d3426241db8372 0x229c11a826503b6 0x42c45841db856a) (w 0x17bc17b83e10aa2 0x76c05480b50b22 0x17dc16782d506b6 0xbc3d3856d115a)) (q (w 0x17ec0e78a330952 0x4ac25080a50386 0x17f415c82ab0bba 0xad40c386990372) (w 0xf9c2fe410b8036 0x92401741c38372 0x4c425483a4839f 0x4c43e3802e8263)))) (q (q (q (w 0xad445384a10386 0x42e08581b90bfa 0x149c42e834f0a15 0x22b400c8353041e) (w 0xbc2a1806f1156 0xf5c52284cd1082 0xae4250810b0c8e 0x6c0ce8197114e)) (q (w 0x1a640dc85fd056a 0x5040ec401b830e 0x4c6217817a8217 0x272a0bdc2f90f61) (w 0x38420541878966 0x266158809881c3 0x1e620cec4b50eb5 0x72c06a41b98966))) (q (q (w 0x4ee259813a81ab 0xba00fc0b7003d 0x4f401740b7895a 0x70e0fa802e827b) (w 0xba0e5c209005d 0x12a401741d98416 0x7d6251802e83b7 0xba0fbc4a5005d)) (q (w 0x83401741fd849e 0x5e60bc802e8403 0xba035c06b005d 0x5f4017406980d2) (w 0x57e0af802e82fb 0xba0b1c163005d 0x934017413f827e 0x6160c2802e8407)))))) (q (q (q (q (q (w 0x12ba017c183005d 0x5a4037418382d2 0x5a625a84f080df 0x11bc103c1330fad) (w 0x11a42cf85fb03b6 0x179400d84a1099a 0x104402381308413 0x39c099804a808f)) (q (w 0xedc03387d701e6 0x179c02383bb018e 0x4ac15585dd0a86 0x17ec10482fb056e) (w 0xf7c3b885e6808f 0x147c22c85430097 0x484099846f097e 0x6c1e587d7085e))) (q (q (w 0x127c2fd81db008e 0x129c2f184890412 0x30c1cd40478942 0xe741de85fc8187) (w 0x179c3b883df07ea 0x4cc23784bf0a86 0x127c2fd80470fae 0x824250801b03b6)) (q (w 0x1f5c099846c808f 0x15142fd80470036 0x4ae056846c81e7 0x82e104801b010a) (w 0x12fc00d85150255 0xc0410585e30b32 0x82e1048047060e 0x17f406180850bc5)))) (q (q (q (w 0x6c079812b0416 0x4aa023c0470412 0x6c25080c383b6 0x82e3f1820881e7) (w 0x17ec56d80f381e6 0x11b2106c6990a7a 0x128402384a7025e 0x8342fb86990036)) (q (w 0xeec1de8462841b 0x48408884730d02 0x3ac0778283085e 0x1f42108c0e9018e) (w 0x16cc33389cf0362 0xef42f180ab12aa 0xaac24084ed02c2 0x10bc21f83a70bba))) (q (q (w 0x15ec10c85370a6a 0x3bc10482410a62 0x12407585430bce 0x8341058247019a) (w 0x55406140498422 0x6c25085450bf6 0x30a024c0490416 0x82c00d84a100ce)) (q (w 0x3142e240498092 0x82c2508389013a 0xca40cb8072818b 0x83c04a8081008e) (w 0x45400c842f06ea 0x1bc25080490226 0x1ce062820b039e 0xef408a855f0031))))) (q (w 0x128402480730bc6 0x6408b85fc8033 0x254046846e8093 0x1bc097820f023a) (w 0x82407980470286 0x642fe801b0942 0xfd4024844906a6 0x6600c85fd0412))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,7896161296496068599892),(2,139102516093015),(3,2072801),(4,9408668228994487951412),(6,119860593524869),(7,139104932773974),(9,119860593524871),(11,119860593524883),(12,118207298977924),(13,108311694327940),(14,140202094755926),(15,46732801024005),(16,116556286443604),(20,8560118009300698333224),(21,2292174759633242354063866572644372),(23,6789194543930004275240),(24,14228693133),(25,127557577244821),(26,139649050722388),(27,9298122884633263546420),(28,3763518633292515835908),(29,5838544903),(30,213859440975876),(33,999917878961578119),(37,76774943664008753950204012),(38,18611443550928946961350890222418149422),(39,103915527094324),(40,999917878961823879),(42,47831507533831),(44,2150192927046443903068561670815748),(47,139103322177751),(48,572015433302425653),(50,62129386627089),(52,79723788034088),(53,79723788017704),(56,138555176222816),(59,8154397733216836526132),(60,5704589329),(61,139104395993141),(62,132506654711860),(63,140202833838288),(64,1085491220154384529),(65,1013427571419430952),(66,8389304373),(67,855786196131135633),(69,4685909891718393954325),(71,126455515504777),(72,138552692973661),(73,4685950429613470777364),(76,262472003489934794403223273493),(77,172884213875445632943427382281201384898606),(78,1085491217603772468),(81,1476534280),(85,1824004582758588422),(86,11073388584),(91,136905372803112),(93,62128917159968),(95,117107988783156),(96,117107988668468),(97,132504304910376),(105,16980516916),(106,572014334193311791),(109,8560329651540451844118),(110,123160135106767),(112,8855482107601922080820),(118,1823994135116398598),(120,262468980880201815603684622340),(123,16980222004),(124,16980090932),(128,3837206520499544596488),(129,1013427578130604118),(130,21104030014092484674631916113218715694),(131,544992184458788905),(132,180241),(133,1139537163924963430),(135,131951059804241),(140,8389402641),(143,4169459613798350053421),(146,1013427578130604117),(147,69825901371479),(148,6308945958),(149,127556502585384),(150,68727664648261),(152,122609976574048),(156,1315084628981489668),(157,309519165997400627436425879556),(158,95118829191208),(159,11611185192),(160,1139537163924217958),(162,4686017988557764313129),(163,4169432579004298551318),(164,16712015912),(165,67625804152854),(171,5838905385),(172,572014334193319983),(173,7895778487227327889449),(174,8560118003803140194344),(175,96218475716648),(177,127004801294376),(178,20771479608897131142536888386907684870),(179,9298118361792853803060),(180,20937612838342158098752097203698122770),(181,2751725573),(184,17046528094),(187,69827109380183),(188,128104984256552),(189,1085494518420775117),(190,128105521127464),(191,8892393596405767504012),(192,69827176570927),(193,1117024664621465641),(194,8560118009300832780328),(195,4132561606655657492524),(196,136903559790678),(197,136354877808745),(198,117661972430864),(200,8892267504412428337297),(201,4649056922773817245740),(202,314474553079809162984198832194),(205,2454451368531065294199149744898068),(206,277332120254960645426268094510),(208,1842020080779714564),(209,102266259734690),(213,9150548896857805537302),(217,896273507364093993),(218,11006746693),(220,33853944744784538091667500),(221,68727060791341),(222,7674764372901878702132),(223,1135039063399170237),(224,163847),(225,11879702568),(226,572019281995571222),(227,136353871233126),(229,11879456808),(231,12415565864),(233,1080933736537448515),(234,7449518127),(235,2150190453584585937943940529537028),(236,16174686248),(237,16175145000),(240,4685981958661636489263),(241,139653010145313),(242,101165942579252),(245,1769950940997263366),(249,3556843525),(250,15638257704),(251,132506789404712),(252,8389361717),(254,16711622696),(255,8892344072205713907872),(256,132503030603816),(257,136901613223976),(258,270245117720600596),(259,11073806377),(260,80273342496892),(261,80273342496821),(269,3910988990995329368068),(270,136351857418281),(271,58280626528322),(272,9999933481),(276,103916265185332),(277,262151),(278,69521536662592225671700640),(279,103366442385460),(280,103366442254388),(281,101166076821556),(282,103365100077108),(283,846777896022474804),(284,16912310364),(293,16711622708),(298,434193),(299,130300651741281),(302,539028372989374367974938920555676132778010),(303,567510734566326359),(304,131956831363177),(314,12685107252),(317,5838807047),(318,4612235519711314026504),(325,12819202210),(328,131948576833633),(332,68727060832288),(334,69826572509271),(335,66523675041828),(343,3556950021),(345,26374619235),(350,16980344884),(352,382851053470777349),(353,1459212463857246212),(364,70125704383946569150660660),(367,11953958580309222031364),(368,3557031941),(369,6509740040),(377,66527634972742),(379,15053020595190753755202),(383,4685936918816468164630),(386,1823994135116406790),(388,4686036006805034360880),(391,314474553079809161884552847426),(393,563017030140936269),(398,6510256208),(410,2292184664061653044441381033279504),(413,69826572378191),(419,1121513960731222057),(421,69827377684521),(422,954864281709871120),(428,68726725271643),(431,104465954111521),(435,68727060734029),(444,29140413915141),(450,1080965073155293200),(451,14757823148216879308818),(453,76775681921134050804179106),(460,1148484433017102423),(464,118761551200389),(468,68010268644528310065274940),(470,6241558561),(475,38387305950939093246844969),(484,1080994216388567092),(490,138554572144693),(497,8276203600957061104902096953032736),(499,8389402677),(505,29140346839060),(521,53332421566486),(523,53332153065504),(532,1135039055009685557),(536,20771337580031890126993015319470374932),(542,69827377856565),(545,139652339761278),(550,126458065109079),(552,126458200227942),(559,122106193763040056035655730),(560,1139547610023633080),(562,1139533865389334624),(581,1044962115666698327),(592,131951194325124),(600,8389533793),(605,554003234286264358),(606,572019281996005417),(608,8389304371),(611,959370085729984564),(613,1639378441399271468),(622,1135039063399170220),(631,13503521126143398363182),(633,7423673909982550660257605573017646),(635,140194712707159),(637,53332152754193),(643,69827377619015),(644,1080995317645164718),(657,563012082002927676),(658,999903580948406414),(676,1013428677844246688),(681,2576170584953502769928000296812610),(697,2662693),(698,56630687809558),(700,56080931921960),(702,8389304380),(705,1751936540138848260),(707,1769950938648330244),(708,1787965337157812228),(709,136353804124245),(710,1751958533056086060),(711,1823994134176776196),(713,1044925281893040220),(714,1144046255204147305),(716,1062977070039736526),(718,3252517),(719,132506990731460),(721,14462706748440755486726),(723,279806489213159386885031886854),(725,1769972931565568044),(726,7859209280796557885492),(727,1783483730447679532),(729,1819512527466643500),(730,140202833264782),(737,3252549),(741,1044951674131873844),(742,14610298737421724516418),(743,4575283464424686731308),(744,138554573168781),(745,3285359),(746,46730720731144),(747,37782842991578438863134766),(749,572025879132758024),(751,8389042212),(753,954843394345042004),(763,963850593599782998),(765,1035908187637710950),(771,1013430876867567812),(772,544994385696464934),(778,139103723774005),(786,127557644099636),(788,5838807072),(789,4058752127208035762239),(793,1144040757645729833),(796,1004372543476129879),(797,68725986926624),(798,4612235519711716900941),(801,2751627271),(819,2576175536713659888931101622157374),(832,15436669071),(837,314468809833471633322033012780),(838,508963939007627272),(839,32038674249289998237212676),(846,218257487486980),(861,4161183751),(874,4169432579004164341805),(880,314470623812366244741155962896),(882,9999556640),(886,468412297619251205),(893,38387859393796452441759781),(894,46732801212438),(895,69827377741886),(897,6509994025),(900,5704745013),(901,56631157776406),(903,5838733332),(904,572024230469492798),(906,1044962115666583639),(908,6308945982),(913,138549270642784),(914,136350247354464),(915,262472306053458114634320543810),(921,572010484829126688),(923,3557064724),(928,572025879736934462),(929,572025878663061551),(931,139103322153148),(932,69827377766453),(933,15570600045),(936,4026966052),(938,1144032512986611838),(939,62128917299232),(942,4161183782),(945,262470492258846274375257702404),(948,10000015447),(949,1013423728363749521),(952,69827377856604),(953,9371954865036054929461),(954,15570600005),(955,8523227183),(957,62128917282848),(958,459414994304696340),(959,1148475086497046598),(960,62128917102633),(961,222655533981702),(962,69825498636358),(963,3557081110),(964,69827377242133),(965,62125628530726),(968,5839142982),(969,5704589344),(974,57179973926953),(975,4026966036),(976,66528037576771),(977,495453140528119846),(978,563009333223923732),(982,68725651431484),(985,6510256169),(990,508967238012370989),(996,855787295642878097),(998,544996034964144169),(999,12684009492),(1002,2150170654704944627616123445100548),(1003,6912548900),(1004,5839044646),(1005,508963935249285137),(1006,62125158744081),(1007,3557064723),(1009,1024053),(1010,999903581619470359),(1012,563017031214342189),(1013,62128917282833),(1015,218257487446025),(1018,68727664713788),(1021,4058752127208035762198),(1025,1135033558257049705),(1026,508963937195270152),(1027,68725181661204),(1029,572024230469492830),(1032,8389304402),(1036,69827377872990),(1037,1085470876638658720),(1039,8892344072205848141984),(1043,103366442369169),(1045,13154680941),(1047,8302025743299115614368),(1048,572025879736934494),(1050,116557896908809),(1051,56630687973398),(1052,4612235519711314026566),(1055,4686017992406793510960),(1057,5704392712),(1058,1013411083040686242),(1060,139100905914530),(1061,69827377872958),(1062,4685968447862754230310),(1067,507923),(1068,69825498669088),(1073,62129319985231),(1074,1117015317564457080),(1079,136349106503689),(1080,2751725590),(1081,16912310332),(1082,4649056922774018572332),(1083,172881056005570968120625322872876541460484),(1084,8389484636),(1085,572019281996030039),(1086,8389361723),(1087,1117010915222388856),(1089,1080990362929848399),(1090,9371792762942964875280),(1091,33853833920188962826453008),(1092,68725584339012),(1095,2751643668),(1096,5838807060),(1101,262470492037476332790708486148),(1108,2751725588),(1109,57181114761233),(1110,57179973910569),(1111,468396903785209861),(1115,999917878962077719),(1116,68725852823612),(1117,1144011620587798544),(1120,53332018831392),(1126,17114710238),(1127,132503903371409),(1129,2515298598550982951010975776882732),(1131,68725987065888),(1133,119688342092277903713206338),(1134,2150173131189781296628164591108116),(1135,69827377635407),(1138,6912925715),(1141,1013430327178862752),(1144,56629009989679),(1145,2150190453584585924434242635448324),(1146,131957436235919),(1150,572019281996005438),(1151,76170812710020874381303895),(1159,52232909922324),(1161,712771),(1163,5704802357),(1166,491573),(1168,18777495616066588343973959022728495108),(1171,6509994006),(1173,3911124121526621863942),(1174,140203706007647),(1175,140200484135007),(1179,572025879535558743),(1181,57181517258799),(1183,1342316552),(1185,5838635016),(1186,54432000286740),(1188,5839020054),(1190,311992929976338370547801489474),(1191,5838782483),(1192,66525822763049),(1193,8120721449),(1195,88255421988844984502124548),(1198,2535581007851702181243768159764486),(1199,2147647505),(1200,140203706294462),(1201,1139533859148005463),(1202,8389402704),(1209,6510272532),(1210,1139547610023633044),(1214,69826370846742),(1221,5838979125),(1225,252559716987521837668862312452),(1229,508967238012510256),(1230,16711139430),(1234,495453140527947798),(1236,4686022496006420889679),(1243,47833453936662),(1246,5839044670),(1248,56629010014249),(1249,544992182982221832),(1250,139104396042404),(1255,68726725238869),(1256,57177826205732),(1257,279808000370424893023302664236),(1258,69827377856572),(1261,8523726907),(1263,7584096348),(1265,7584096350),(1271,39037293477908),(1274,14647106646730057334788),(1276,712789),(1278,468400752277233669),(1285,29140078370836),(1290,8389484629),(1291,2150173131189928839054456693186604),(1302,418881500093194260),(1307,1842018981268070406),(1308,572024230469156911),(1310,4686022496006420889647),(1311,9150598490336890331256),(1313,9150337241971252297848),(1316,62127776235561),(1322,18777455063624665444250617059949461508),(1323,1008928926910283980),(1333,9187523506980572004536),(1341,1315097823993462788),(1342,9150620954450769625110),(1343,132506990731428),(1344,508967237542346793),(1345,60480119693319),(1346,50583239294995),(1348,4169459613796068098093),(1360,1819512527668027438),(1361,32989308690452),(1362,119861063303365),(1368,6509895702),(1371,6510272553),(1372,69825095983126),(1375,5838905376),(1376,6510272565),(1379,1139543212446916821),(1385,16980344885),(1388,6912925734),(1389,6912925737),(1390,6510190624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11e00c89f90bed 0x1e1418983390099 0x153c20c8743126e 0xe8c2a0804a8093) (w 0x17ec052859f097e 0x178c0618adb1122 0x82c00c85f7008e 0x6610484a10036)) (q (w 0x972001c0030d61 0x3ec07a80a70b12 0x119200dc001015e 0xda023c3a7000e) (w 0xabc4c94037839e 0x2a12025c04105a2 0xf42c180e501fe 0x10bc351404d8382))) (q (q (w 0x133c162847080df 0x133c0ec852a80e7 0x1274244808d86de 0x4ac09985de818b) (w 0x1af400286f108da 0x181c24b849d018a 0x3162448405058a 0xb1423680b10159)) (q (w 0x5ec377849b0912 0x1cdc1e180c505fa 0x126c23680ad0266 0x122417e817b0dde) (w 0x3be06283c3058a 0x62c24a808d0ddd 0x122406280ef0db2 0x76c295408d8786)))) (q (q (q (w 0x21bc40240c583b2 0xbe42cc40ef8c32 0x2112079c32b05fa 0x11bc0be8179027e) (w 0xf0c19582c50c8a 0x18e408640f381e6 0x191403f828b0dee 0x1bbc1d180a1013e)) (q (w 0x1a426784db0032 0xdc404a832d00d6 0x181c35f81230396 0x1fe1e18405058a) (w 0x2561b784cf0189 0xb1420280f30659 0x27c51f80ee813f 0x1b64168808d05fa))) (q (q (w 0x101416286070d7e 0x27e1e180950dde 0x1fc36c82d101dd 0x1bbc04f84d70ba2) (w 0x181c35f808d012a 0xf0c36c8405058a 0xb1430386bf15b6 0x1fe1e186d9080a)) (q (w 0xe8a046c5c705bd 0x4cc1098225014a 0xb140fa812b08da 0x1afc11083a2812b) (w 0x181c1e1807f012a 0x6a03fc405058a 0x11e43c3401b81fa 0x25629980d10f22))))) (q (q (q (q (w 0x42a001c9f90005 0x27e1d38615000a 0x2861dd86810221 0x8ca062c35d0b9d) (w 0x9439b40ef815a 0x9a45514025804e 0xecc19b83b081e7 0x3fe41c8a1681eb)) (q (w 0x1b12085c5450d89 0x2694353410d8922 0x68c09e8028825f 0x271209ec15f008a) (w 0x5543d14143806a 0x5e6091800882c3 0x6120becadb0db5 0x3400c4197827a))) (q (q (w 0x207c006c0170026 0x484009c54911d6 0xef40094017877a 0x4fc2688a7e8027) (w 0xb40b1806c8347 0x2b40618029030a 0x6a436a402d83ee 0x29ec026859a8187)) (q (w 0xe4a026c7090002 0x1341708025075a 0x7cc34640bd817a 0x2444ef4025804a) (w 0x9405c804c8123 0x9844fc86b50d7a 0x27e400e404d8a86 0x1362a1804d0a1a)))) (q (q (q (w 0x58e16884910efd 0x1340f9c6a70d46 0x58c081404d8a86 0x1362a1804d08a2) (w 0x1ad435c8683043d 0x7cc0b1c54313f2 0x34405141f38a86 0x18b40bc818d106a)) (q (w 0x73c0f9810313f2 0x108a026c543009a 0x3d62a883b101ea 0x436786e7043d) (w 0x7ce0d68562831b 0x2952104c1170175 0x82e000802506c2 0x8da026c5410099))) (q (q (w 0x11b401983230792 0x73c0fa80ad08d6 0x6fe19181be841b 0x234a062c0c50a31) (w 0x30c43a420f93a6 0x22240da89ce8423 0x16409d81f2836b 0x270a02cc499053e)) (q (w 0x58a09dc6db00ce 0x255a092c543024a 0x22bc01e80df0b36 0x1a9456086a2807b) (w 0x14220b1c543024a 0x3740fd88cd0a82 0xa4c08e82a514ae 0x182c07b82bd01f2)))))) (q (q (q (q (q (w 0x1a9435186b109f6 0x134092854302c6 0x5940b6894e81bb 0x45c068805501d2) (w 0x1ab433f86a9009a 0x3742a186a50d46 0x156026829f024a 0x91c12282190325)) (q (w 0x3740b782e281bb 0x34402a81e903da 0x1ab435485710d4a 0x4942a186a3009a) (w 0x3de00386b080ab 0x3d20b1c12500aa 0x161c3d685610bb2 0x16c4fe894281eb))) (q (q (w 0x137c2a0812e82cb 0x1a8c068849912c2 0x49402686ad0a86 0x13ca02ac28300aa) (w 0x63c26181550be2 0x91c19b80410b0e 0x26f438c88570436 0x1aa42b8816500aa)) (q (w 0x1ab40b184990cfe 0x150c35180d1009a 0x2bc4a1412f824a 0x7b402a821b00b6) (w 0x1a8c35480d1025e 0x13409286ad0a86 0x15840d8855c80ab 0x2694149892e80b7)))) (q (q (q (w 0x150c35180d10252 0x134353849302aa 0x1282026c541024a 0x62034c06900d6) (w 0x2e00a800b0022 0x82a008c0bf01dd 0x5642b875d0d76 0x1aca035c30501d9)) (q (w 0x4e43ef40ed87de 0x7c46d859d0fde 0xd5417380f0803f 0xbcc01c40ef888e) (w 0xeec3cf82cb003e 0x31c46089170822 0x2e4075805d0dfa 0x7c0b880ee803f))) (q (q (w 0x24ac1aa8448803f 0x230400f86eb01da 0xf2c075805d00ae 0x10fc2a185470162) (w 0x19fc0588092803f 0x150c00f86b30d52 0xa142708014803f 0x45c00f403993b6)) (q (w 0x5fc0188470803f 0x83a018c4d1027e 0x7d423540b98f7a 0x3be08d895e81db) (w 0x2dc078c1fd0a99 0x46e24682ee816f 0xcd2092c26f0409 0x24a094c2ef00c6))))) (q (q (q (q (w 0x2c408b86970dc6 0x1bda097c53f0d9a 0x4be09781398a86 0x15741bf82bb0371) (w 0x1bd209fc38d0726 0x4be09780070fc6 0x13a0b1c00b0515 0x2c40d404f8016)) (q (w 0x5b6005882682cb 0x16b20b7c00b1091 0x2c1c541718016 0x63e00581e482ff) (w 0x272004c00b0011 0x2c03b409d8016 0x6c600581bc80ef 0x65a043c00b010d))) (q (q (w 0x2c0bc41978016 0x2e005813c82f3 0x4f60f784e11501 0x5d2097c53f025d) (w 0x24aa06ac15101aa 0x150c37941518c86 0x6f63f180708373 0x23e0c2808f0051)) (q (w 0x177a0f2c0b1111d 0xbdc0f281a1026e 0x1afa09bc3e907fa 0x1c366812f1582) (w 0x3b20f2c7e30dea 0x1fc0ff41ef897e 0x6760ce881880ff 0xa8c15381c302dd)))) (q (q (q (w 0x7ce14e86c482df 0x46a0fdc6cb0da2 0x1d24361411b85a2 0x1ccc08e810e83ff) (w 0x794097800f0226 0x43c031811a840b 0x47436e86f30c3a 0x4bc007853d040a)) (q (w 0x14f40fd410f83ca 0x794097810f001e 0x46e0ff86c0821f 0x106446b88ff0de1) (w 0x4bc08d81e50a7a 0x1bcc14c86f88237 0x2afc35a411b8236 0x44c097810f0236))) (q (q (w 0x4bc55f800e821f 0x7fe08b81fb83ca 0x5bc0b6827f02c5 0x4543078adb03fa) (w 0x3c0ff86c503f6 0x43c0f2853d025e 0x6f408b811b021f 0x79429d81e5021e)) (q (w 0x6842c483e2821f 0x2ee05d80cf0196 0x43c21f800700e1 0x1d02065c7e303ca) (w 0x1b02067c4e10c56 0x23d43f2400f801e 0x7940978346821f 0x5be3b986b28237))))))) (q (q (q (q (q (q (w 0x2dc1e187490d69 0x3c286801d0d86 0x1a8c0f280cb025e 0x3a05bc11b025e) (w 0x2dc0f2812f010a 0x2de20c82fe810b 0x262c387828306bd 0x32c0ec80850162)) (q (w 0x18a408dc1e503fa 0x1b12097c117010a 0x32c0f2853d00f6 0x32e08d808515b6) (w 0x4bc06587e302f9 0x46c0f2853d010a 0x2360d0808c810b 0x1532065c1d10901))) (q (q (w 0xa1c347411b958e 0xe600a80250072 0xe436b85450d79 0x45c04940398522) (w 0x6b401c84970dbe 0x2140008213044a 0x72428e40398162 0x7d42358211097e)) (q (w 0x1bac01a8361002a 0x2142ca86f30dba 0x22e045877c806b 0x1fbc122804105bd) (w 0x16bc2e185890d3a 0xe2020c0010522 0xd61c480350116 0x1df401cc5450d69)))) (q (q (q (w 0x247401a80b10d8a 0x1ae410f86a2806b 0x21400f80010116 0x22c0b786c28117) (w 0x22e01a8085003e 0x1b1401cc9f90071 0xd601a808b0d4a 0xa44030c00100c1)) (q (w 0x266a045c0850922 0x21424881d51276 0x215c2c78aa08127 0x247406188750d76) (w 0x1bcc1b080250126 0x124414880010116 0x6bc37d4025810a 0x88c01180a911e6))) (q (q (w 0x404282130ea2 0xcd40f880c48047 0x5642c685b704aa 0x13844ed82130922) (w 0x2a22045c7e3010a 0x276c011808b0352 0x1b1c27081590047 0x84c01286cb0da2)) (q (w 0x9604280350922 0xd602e80270d19 0x21a045c05705dd 0x5b413b827f02c6) (w 0xa444a98144810f 0x1c0c0124093893a 0x3164a983b68187 0x324066837910ed))))) (q (q (q (q (w 0x282c109879f0e6e 0x19c05880e70162 0x5b6042812f92a6 0x9404286c7025d) (w 0x28e2012c0c30da2 0x502061c1e90202 0x40604285430a82 0x51c105804b0115)) (q (w 0x1df406880a9048a 0x4043608213002a 0xd843d084970a86 0x17405d4015810a) (w 0x1e84058892701d6 0x54012408b810a 0x27c214401587ce 0x942a180150d7a))) (q (q (w 0x1b0200ac703010a 0x1dec1ef854315a6 0x124414880250116 0x5608b8085002a) (w 0x5435e80050de1 0x214012854300aa 0x7ac2d1401587ce 0x84c3be80d10456)) (q (w 0x22e2a186b50d0e 0xd5c1ae83831299 0x12c1778791076a 0x2a40718787039a) (w 0x125c3be80d11316 0x1b2c2b8808b010a 0x150c35a86870d8e 0x2542025c015004a)))) (q (q (q (w 0x7e2045c2cd06ae 0x1b3c34386c7026e 0x1ad4025808b08ca 0x5436580250a86) (w 0x1fa407f404b810a 0x1c2c0a588630706 0x3444c580950f22 0x2561688085092e)) (q (w 0x150c35a84650d9e 0x21436586c70d0e 0x5600a80250096 0x17c012c5450db5) (w 0x1ac2025c015077a 0x12c00a8007017a 0x17e00386c08097 0x1b9a025c0150096))) (q (q (w 0x1c00a409f800e 0x12c0b686f88153 0x1f8c0548015013e 0x21424b80228097) (w 0x154c47e402389c2 0xa1c0c0835706ba 0x8c054c49703c2 0x74c00a8085087e)) (q (w 0x8e0258085092e 0x8c05dc0070df1 0x312011c7e3002a 0x5405d8085092e) (w 0x8e3f180230096 0x12cc375843d013d 0x1504011c0150046 0x12e01185430d6e)))))) (q (q (q (q (q (w 0x150c36087cf0e8d 0x72c3e782a48177 0x31c07380630c1a 0xa4c4b088f50b6a) (w 0x18e23985430242 0x18c09282710055 0x1ae402a80150176 0x12c01185430d06)) (q (w 0x1df4011c0b1010a 0x1be2015c0231122 0xac025c00702ee 0x1560428023002a) (w 0x252031c8910ef9 0xb4417980d11292 0x15421f8063010a 0xbb202ac023002a))) (q (q (w 0x18e3b185cd13ea 0x258202ac0b100a9 0xe6404240958526 0x2c401180550056) (w 0xae06f808c8047 0x8c00a800707a9 0x8e03086c4802b 0x4cc4e280610d9d)) (q (w 0x5401180b10e6e 0x15603d86da8047 0x23628680170105 0x58a05dc0150046) (w 0x1c2413282a50062 0x76403d80f70e46 0x2ec02a81f7087e 0x1ada011c023002a)))) (q (q (q (w 0x1b0a018c6dd0a86 0x5ec006401d803a 0x2ee2a08142801b 0x2f637c85430d81) (w 0x134221801f0da1 0x21405e80bb0712 0x7c00380bc803f 0x151435c401f8062)) (q (w 0x5400f80230da6 0x8e381801f8af2 0x5401180550d89 0x1c0c23240238a8a) (w 0x1c00f80850046 0x8c38186ce8047 0x1c243584055803e 0x1c8c0b2801704ca))) (q (q (w 0x10fc0428547043a 0x8c02a80150d82 0x55c00f4023803e 0x1b1a00fc7e30046) (w 0x1b42011c4b5126e 0x5fa02ac6b50a86 0x99404388cf03b6 0x2c412a82230c1e)) (q (w 0x5403086cf0426 0x18600f857108e6 0x15ec23f823f124d 0x12e425a84b70d8e) (w 0x21400f849100c2 0xa940bf82a880c3 0x1ac4384826503b6 0x11cc03d808d0e46))))) (q (q (q (q (w 0x540ec843f0ae2 0x2a82030c061003e 0x474152828311e2 0x1e7c06482650b1e) (w 0x174375869f0426 0x394075861d00ae 0x1b44058811701de 0x740ec8543000e)) (q (w 0x542868061017a 0x1baa02bc7e3003e 0x1b3a02ec6b90a86 0x5dc042406192c6) (w 0x18427b804a80f7 0x75a025c0850922 0x1cdc3cf82af035a 0xb4417988e501a2))) (q (q (w 0x12a030c08501e6 0x5a2025c06112e6 0x14cc1c1833d0196 0x124438588370ff6) (w 0xac04288e505a2 0x143403d804b016a 0x21424889f905a2 0x7c00a80571226)) (q (w 0x55430483b68057 0xfcc4e8404b810a 0x254c0254057826a 0x78a025c0850922) (w 0x143400e8543000e 0x270c49d819280c3 0x2f407980851382 0x15c454806700c2)))) (q (q (q (w 0x214025805d0922 0x56015801f002a 0x52025c3870a71 0x7c0158adb0162) (w 0x7e02f86b4802b 0x1b42015c0f70d49 0x2f400f8543000e 0x17e0dc86bc80af)) (q (w 0x1aca030c09f0d8d 0x1514401407b809a 0x1140b38232810b 0x76c0ec81850052) (w 0x23600a81cf015a 0x216410481e10171 0x27e270811706c2 0x36403b81670461))) (q (q (w 0xd94050882f0c36 0x6943de816306a6 0x2c600a842f077a 0xcd441f835d0995) (w 0x16e42f4811503e2 0x16cc2d5858d00d6 0x1b3c39180a90162 0x138454189db013e)) (q (w 0x2f4373869b08e6 0x1bc436081cf010a 0x151436d8015011a 0x1a6c0a240858d82) (w 0x5c367409f8dce 0x21405e86c1013e 0x7b401a8040813f 0xef409d86cf0fae)))))))) (q (q (q (q (q (q (q (w 0x104416582870776 0x58406380c90476 0x71425e89db0f9a 0x12641c4847309c2) (w 0x2f404f80250de2 0x233a012c0850d82 0x186c1ba808100ee 0x58c36784110212)) (q (w 0x150437c871501b6 0xdc0be849f00fa 0x5401283a701a2 0x9ec373801a806b) (w 0x19c07488910116 0x541d380d1006e 0x6c2a086f88037 0xdc01a86f102fa))) (q (q (w 0x6e00a8025074e 0x9607c81cf045d 0xde00a8035815a 0x5406940418036) (w 0x1f52045c01b010b 0x1d5c3bd803f066e 0x5ac56e88a910e2 0x24c02f8781022e)) (q (w 0x6c002808b0522 0xfe020849d12a6 0x131c088807501c1 0x4cc06384110506) (w 0x71425e818302c2 0x151c23984e10fae 0x4740858015093a 0x3e436580650c1e)))) (q (q (q (w 0x10424e801b000e 0x15c00a808b007e 0x10600d8005007e 0x14020803f003d) (w 0x14fc37a40058036 0x3041d0401b800a 0x2b4012801a803f 0x1b9411a4025802a)) (q (w 0x1b6407c87d70266 0x54002801b004a 0x6c00386cd022e 0x6e29f8545000a) (w 0x2b40e78769046d 0x5400386cd01f2 0x1afc00386cd156e 0x1600d80050dea))) (q (q (w 0xbbc0a6805302b9 0x21ec37c40258fb2 0x3c046853b0de2 0x14f436d80710036) (w 0x5f4007403f800a 0xfc002853d0036 0x524101811a807f 0x8a43a34041802a)) (q (w 0x1d600a897508c2 0x45c09387570dad 0x7cc365408b8832 0x3c29e80410116) (w 0xfc00280750036 0x129c125811a8117 0x278c36b408d802a 0x24e29e841915b6))))) (q (q (q (q (w 0x2340498adb0d89 0x6c007853d0116 0x22e01f800500ea 0x14f4020853b0c65) (w 0x12341b080248083 0x80c0a4853b0de6 0xb440208adb015a 0x3c01f808b002a)) (q (w 0x1b42007c0050036 0x22c03a800f0a76 0x22c4ce8005007e 0x3e41174005800a) (w 0x5404e400f802a 0x9614181b28037 0x36219842b0019 0x7d407681bf08d9))) (q (q (w 0x5405680050ab2 0x1060e1804e807f 0x10c028822f005e 0x4740c84043802a) (w 0x57c4b2806d06a6 0x1d63ba88aa80a3 0x64045c0bf0465 0x18940c2808f02be)) (q (w 0x2b40ed81cf03b2 0x4641c2408d802a 0x11cc002808d039e 0x35c0884093802a) (w 0x7740368019023a 0x23c014815f03be 0x73c0ec8625030a 0x1b2c0ed80730262)))) (q (q (q (w 0x5423980ad0126 0x23c02880288127 0x73c0ec8625030a 0x1ad435e81db00e6) (w 0x1405684730126 0x15140464051802a 0x2342a286d6811b 0x95c076408d80a2)) (q (w 0x14404686b50d6e 0x14600a8005015a 0x641a981b1098d 0x614047815f12ca) (w 0x187410081cf0c4a 0x142a1854500ea 0x17c0ed807300aa 0x7400a80ad00a2))) (q (q (w 0x1504361407580a2 0x1d424880310a8a 0x12c4002405180a2 0x4543c1895e80eb) (w 0x73c0c785b30c1e 0xa1c54181950986 0x43a084e1050a 0x42c00a86c7092e)) (q (w 0x1ad2046c00500ea 0x144002808d0962 0x2342588054811b 0x122028c00500a2) (w 0x1260688001016e 0x76413287c90059 0x12fc0b189d5039e 0x5dc36280ed0346)))))) (q (q (q (q (q (w 0x2b401180490d96 0x8ca011c015000a 0xa40298943014a 0x73c05681db03b2) (w 0x8ac44d402d802a 0x25cc057863b082e 0x104c01686df022e 0x14406880050002)) (q (w 0x43412f86c48093 0x8c02486d10a82 0xec490402380a2 0x2bc0748239014e) (w 0x45c1fa820912e6 0x1406880010ab2 0x1b1201dc02300a2 0xbc0fa814d15b2))) (q (q (w 0x183c0e580690052 0xec0e780110212 0x14406880230a1a 0x8ca008c015015a) (w 0x541de83bb02e2 0x7e00a801e8047 0x10c01180d70032 0x20c017c3bd085e)) (q (w 0x5400880ad039e 0x12600a822e8077 0x5dc4ea81ef0dad 0x14600a80ad000a) (w 0x99402880090de5 0x42430b81230092 0xec068802d039e 0x2600a8011015a)))) (q (q (q (w 0x285c45c8265045d 0x16e408a81f10612 0x130c2d985ab00d6 0xa1c1428001032a) (w 0x73c24b854f0c7a 0x994024402d802a 0x73c01688730077 0x1d0427088311506)) (q (w 0x10fc00280ad0ab2 0x1ada024c015092e 0x540e780ad005e 0x28f44d485d6805f) (w 0x1ae425f877113aa 0x124017854501da 0x125c00280010a9e 0x8a017c015015a))) (q (q (w 0x10bc00f80430eaa 0x73c0568543077a 0x1041514023802a 0x8c3618293054e) (w 0x5401781cf0242 0xbe0fa848a8047 0x5430881cf031d 0x73c01d402f805e)) (q (w 0x424017830f10e6 0x42ac849702ee 0x1401180d1015a 0x73c0cb402f802a) (w 0x13740708199036e 0xfc0958323098e 0x142ac81f501da 0x54286803b815a))))) (q (q (q (q (w 0xe0c271894c807f 0xbcc315814b1072 0xb443858575106e 0x10624b80d10002) (w 0x1b7430881cf02f1 0xbc01f81090082 0x10fc004802301a2 0x2600a80050022)) (q (w 0x21fc432852500d9 0x67c147800b03be 0x23c0c286250052 0x1cc00481cf03b2) (w 0x542a280ad03b6 0x12c4004800b8dde 0x4600480050d9a 0x2e004800b0d7d))) (q (q (w 0x1c94217887f0141 0x1d04011c43f0506 0x151436c85430dee 0x441de801f0016) (w 0x2e00480050d7e 0x612008c0150115 0x76431280291486 0x2b40e7801103b6)) (q (w 0x24b437b402f802a 0x33c0d5828309be 0x1b6416889b70ff6 0xfe06883a70316) (w 0x1bbc01f80150075 0x14004800b005e 0x174c159804a8013 0x212c37f84ef0be2)))) (q (q (q (w 0xc4005c54f0bb6 0x8fc11e8155029e 0x22a40748097007a 0x54033849d0002) (w 0x18240d386e0805f 0x5543eb89c301aa 0xb0a01dc067093a 0x9c09689570ae6)) (q (w 0x270c01d8089115a 0x19c24e81550fae 0x1b12013c0150a9e 0x15201fc6b70026) (w 0xfc01d801d0026 0xbc0898117022a 0x72009c0050712 0x8f4005801d8a8a))) (q (q (w 0x25c01e814f047e 0x41c488a901d2 0x11cc033849d000a 0xea201fc0150026) (w 0x34020c8cf04ca 0x1ad4306837502c6 0x1408b81150a8a 0x7400a811300fa)) (q (w 0xba006c013007e 0x17c36b8013804e 0x8fc11e800a803b 0x3a404b803d029e) (w 0x19c24e80011152 0x151400e400b802a 0x141c4800d0d7a 0x76035845e801b))))))) (q (q (q (q (q (q (w 0x1b4c42586ff0132 0xf40aa823f047a 0xe2411588a901d2 0x153c13e85db0002) (w 0x9e00a849900ce 0xbe002800d022e 0x1824099874b0329 0x40aa87d709c2)) (q (w 0x8b41dd403f8932 0x1e24073842f018e 0x44c01786c5077a 0x3401f8067004e) (w 0x60c01f86b7000a 0x2400680050a1a 0x199c1e9801c804f 0x8fc11e884b0dfe))) (q (q (w 0x8ac45480e9007a 0x19c2a7827d0002 0x22b200ec0150932 0x143c28880590dda) (w 0x22e41ac83cf04d6 0x442586ff0cce 0x19c2a7827d0186 0x1dc2017c0150932)) (q (w 0xfa40998aa51056 0x1dac0828173079a 0xbc1418285047e 0x1e2407380c70192) (w 0x18340ad86b5003a 0x9f401385450d72 0x42a785db0186 0x1424c806500ce)))) (q (q (q (w 0xeea00ec009001a 0x1d5421780a1004a 0x1541de8123003e 0x150c30e803100ea) (w 0x24006849900ca 0x43a012c545003a 0x3741498095086a 0x7a403a80550246)) (q (w 0x5543eb89c3034e 0x174033850d0062 0x94306801d0d86 0x24006849900ca) (w 0x7401286c30a82 0x241a58004801b 0x2ac4004401d801a 0x3d2012c00d01a2))) (q (q (w 0x29c05780fd01f6 0x9ec44880e9004a 0x344004800100ce 0x3600e8005001a) (w 0x19c000803d01d5 0x5424a8155022e 0x7608b806701d2 0x3435f81c70012)) (q (w 0x5c38886ee804b 0x11cc1de854f0046 0xef400f80050272 0x3435f80250d9a) (w 0x5e00686bf038e 0x18641ba81b1119d 0x1c5436680d10212 0x1b6424f807d02c6))))) (q (q (q (q (w 0x34004801715b6 0x1b34392807f002a 0x2b6c36c849f0e2a 0x7e00680170012) (w 0x7c011c5410ded 0x2400b8adb0db2 0x18a400b401f801a 0x148c16140258012)) (q (w 0x3f407d85830b82 0xb4c44880a7015e 0x41c48a490f3a 0x2ae403140278936) (w 0xd7444880a7015e 0x41c48025004e 0x19c24d833b0dc6 0x24002801f0dde))) (q (q (w 0x8c006801701a2 0x3400b8adb0db2 0x11400c40058012 0x4401481850c4a) (w 0x2b40ed81cf03b2 0x14fc0024009802a 0xf0c00e86b4801b 0x3435b824b0a9a)) (q (w 0x1429e84a70012 0x70c0cb4009802a 0x3c416c8275009e 0x52400886250032) (w 0x5400280ad0406 0x63c3ed860c8023 0x1af4247824b02aa 0x54002853d0d6e)))) (q (q (q (w 0x260048011001a 0x1842006c01115b6 0x92c033818f0146 0x14f40688011001a) (w 0x1600a8009000a 0x1ac41fa874b0ee1 0x1acc05681db01a6 0x2600a8005009a)) (q (w 0x3635986a90289 0x260048005009a 0x10fc1f680d30319 0x4600a80010012) (w 0x40048239043d 0x2600a80d30022 0x1ac41a683f50fd5 0xd400a81cf0d5a))) (q (q (w 0x240068015000a 0x360008005009a 0x6341fa8879043d 0x46006843f0002) (w 0x4ac2448291043d 0x8dc05283930572 0x2b41f780f9039e 0x3400887b3002a)) (q (w 0x24aa004c0010012 0x73c2e5400d946e 0x5400280ad03b6 0x2cc08b86ef1152) (w 0x4600480050d5e 0x4400bc3610639 0x2600480050d5e 0x29aa008c033046d)))))) (q (q (q (q (q (w 0x129c00a824b0a7e 0x66004843f000a 0x1405681490b95 0x1e4c00a80090496) (w 0x45c00c80050d5a 0x5400280108033 0x5405682030292 0x2b400780908023)) (q (w 0x3e00a824b000a 0x150c359813d0699 0x8456d86a30496 0x54002800f0a8e) (w 0x2600c8009002e 0x8d2007c0150495 0x542e54017802a 0x7600a83c88033))) (q (q (w 0x1da00fc01500f9 0x540564023802a 0x9e00a81ce804b 0xf2014c0150419) (w 0x3c00d4015802a 0xd6516838c8063 0x940ed83fb0b25 0x61a01ec0050d4a)) (q (w 0xe4c29b831702b2 0x20443b8805b10fa 0x10e2a780b307f6 0x14dc10c80150861) (w 0x10a022c241048e 0x1b3c2a7803d0926 0x13436886cb010a 0xf600280090d4a)))) (q (q (q (w 0x1400480390d49 0xe6004803d0d8a 0x2401c853f0d99 0xf64fc86a48073) (w 0xe435a80050012 0x9c00d40398012 0xea013c0390037 0x14015803b80f2)) (q (w 0x8c04040438012 0x210c30d8375119e 0x1b6c00f806702c6 0x15c021842f000e) (w 0xe9c01c80090056 0x4a011c005004e 0x9c1d3803b08e6 0xdd402040138046))) (q (q (w 0x1bc0b181150c16 0x1a9c005801f0226 0x1401383a70072 0x2372005c0130046) (w 0x17e40068a3707ee 0x360a9814f09de 0x5cc3bb81a70089 0x212c37f800d02ea)) (q (w 0x542006c0670bb6 0x19c2ed80b307f6 0x32020c49d0da6 0x102006c84b096a) (w 0x8c009800b0a8a 0xb3c022400b804e 0x127449d8155020e 0x1f5c03389c3034e))))) (q (q (q (q (w 0x4c43a857c8027 0x1f5c4e1893b034e 0x4e24e806700ba 0x210c13288bb1109) (w 0x4c36e801f0afa 0x8c005807b00ce 0xe9c0008005009a 0x1304120400b804e)) (q (w 0x24fc443401382aa 0x19c3eb8175034e 0xa14143849502aa 0x1bd437180b30026) (w 0x2c3578027000e 0x4e01c853f000a 0x2c009853f038d 0x2e29f800b0272))) (q (q (w 0x110c00380030205 0x1afa009c005009a 0x4c00d803115b6 0x8200dc0390016) (w 0x6c01880050b16 0x2e01c800b0026 0x2514283888308f9 0x2cc1fd81c11256)) (q (w 0x1b7c01486d704c2 0x1435680070de2 0x672009c53f0dde 0x6e1fb83e50e4e) (w 0x6c02d80b3027d 0x12742ed800d050e 0x153c00980670076 0x14fc00386ef0de2)))) (q (q (q (w 0x1b7c01c80090002 0xe9c002800b0d5a 0x3600583a700be 0x1af400289f90d59) (w 0x1c9a005c00b001a 0x243c19b8533006a 0x138425e87cd08fe 0x5540e280150932)) (q (w 0x4009c10b001b 0xe9c36380050d4a 0x1b3c01b800b0936 0x1f7430740158012) (w 0x3c3628155010e 0xdc00a86cd0a7a 0x56004800b0d9e 0x202c00dca830059))) (q (q (w 0xa436284e10e82 0x1b1c002850d092e 0x9400580150a9e 0x9943fa401f8012) (w 0x1a9400f86cd0022 0x542a780050012 0x1e94321895c8023 0xa1404d80b307f6)) (q (w 0x424c8012803f 0x2435283a70d8e 0x46008800b000a 0x14dc1c082bf11e5) (w 0xfec40883930376 0xa1414380b30027 0x14f436284e10af6 0x542a780110d9a))))))))) (q (q (q (q (q (w 0x14352800b0002 0x1ad2008c0090d8e 0x140088009007a 0x5608f820e8023) (w 0x17842c38a370581 0xcdc39384210bb2 0x14b4297855508fa 0x15ec42b88fd019a)) (q (w 0xe3a010c4e112fa 0x52011c0b313de 0x66c1fc88dd06ae 0x8a00ac0b3121e) (w 0x14bc25d847d047e 0x202a011c4e10a5a 0x13844ed8023002a 0xac0308021050e))) (q (q (w 0x98400280090002 0x561d3800b0a1a 0x9400486a90035 0x143a084e11032) (w 0x2ac009401b8016 0x65426185b31506 0x1d0414384e113b6 0x400a801b142a)) (q (w 0x4e005850d04c2 0x26a00ac6d30ccd 0xa14273868b04e6 0x237c094401b850e) (w 0x6c40c87270a0e 0x6d400a8285050e 0x1b4c00386db06ce 0x1413080130d4e)))) (q (q (q (w 0x2c28680090002 0x4e01283a70022 0x14fc00980070de9 0x169c40340158022) (w 0x218c46e401b87f6 0x201c1c985330576 0x441880b307f6 0x5437183a70012)) (q (w 0x1b6400286af0016 0x1401480130a7e 0x1b6a009c00b0a1a 0xac030800d000e) (w 0x2400080050932 0x4400983a70016 0x8603886f4802b 0x14d416588b70489))) (q (q (w 0xf04217847f0906 0x5400380208047 0x175200ac0110012 0x151400a40218192) (w 0x554304800c802b 0xfc353400d8932 0x14342a38183000a 0x19c010802e804f)) (q (w 0x1b4c06185db003e 0x9c1b3800d00ce 0x153c1d380090002 0x4c00a800b0932) (w 0x14fc36c40018a8a 0xc8c00e8016801b 0x81c236846b0066 0x60c005850d000a))))) (q (q (q (q (w 0x4c000800d0a1a 0x55427080230016 0x126c0008011001a 0x62a280130016) (w 0x360a481fd0031 0x42009c1890d7d 0x5600280010206 0x1400a80470005)) (q (w 0x29f200bc0010012 0x1abc068837d0052 0x143400280170d7e 0x9400680010016) (w 0x5435f400d800a 0x27e435740158002 0x4400a80070006 0x1e2a001c001000a))) (q (q (w 0x3c09082a703ce 0x554270884d0506 0x1e2a3849b0026 0x14f40038adb0899) (w 0x2c002800d0006 0x1aba000c0010022 0x134221400380f6 0x6c2a286dc800f)) (q (w 0x17402b80b30382 0x240008003009a 0x260058005074e 0x2600480010271) (w 0x14003858b0005 0x14fc001c0090002 0x40028442800f 0x1853b000e)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596744 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u96 Z1219 96),Z2358,Z3899⟩,⟨(R Z349 u69 69),Z1544,(R (R Z2618 u59 59) u179 179),Z4082⟩,⟨(R u14 Z690 14),(R u101 Z1894 101),Z2849,(R u14 Z690 14)⟩,⟨Z1035,(R u57 Z2074 57),(R (R Z3261 u125 125) u128 128),Z1035⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2404 u15 15),Z3982⟩,⟨(R u65 Z437 65),(R (R u96 Z1654 96) u128 128),(R u114 Z2675 114),Z4102⟩,⟨(R u96 (R u79 Z813 79) 96),(R u101 Z1936 101),(R Z2906 u128 128),(R u96 (R u79 Z813 79) 96)⟩,⟨(R u85 Z1068 85),(R (R Z2167 u105 105) u122 122),Z3498,(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2437,Z4010⟩,⟨Z505,Z1730,Z2767,Z4131⟩,⟨Z923,(R Z1983 u167 167),(R u123 (R u121 Z3036 121) 123),Z923⟩,⟨(R u85 Z1112 85),Z2255,Z3632,(R u85 Z1112 85)⟩⟩,⟨⟨(R u12 Z158 12),(R u85 Z1487 85),(R u114 Z2579 114),Z4031⟩,⟨(R u12 Z570 12),(R u36 Z1819 36),Z2811,Z4155⟩,⟨Z969,(R u36 Z2028 36),(R (R (R Z3181 u58 58) u64 64) u190 190),Z969⟩,⟨(R u85 Z1170 85),Z2332,Z3757,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u96 Z1225 96),Z2369,Z3905⟩,⟨Z373,(R (R Z1577 u15 15) u32 32),Z2647,Z4086⟩,⟨(R u79 Z771 79),(R u101 Z1901 101),Z2855,(R u79 Z771 79)⟩,⟨Z1039,Z2117,Z3321,Z1039⟩⟩,⟨⟨(R u65 Z62 65),Z1326,Z2411,Z3991⟩,⟨(R u12 Z462 12),(R (R u96 Z1658 96) u128 128),(R u114 Z2686 114),Z4118⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1940 101),(R Z2910 u128 128),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1078 21),Z2181,Z3506,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1431 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4015⟩,⟨(R u27 (R u12 Z515 12) 27),(R Z1760 u100 100),(R Z2776 u50 50),Z4136⟩,⟨(R u114 Z929 114),(R u101 Z1996 101),(R u123 Z3087 123),(R u114 Z929 114)⟩,⟨(R u21 Z1131 21),(R (R Z2274 u76 76) u100 100),Z3661,(R u21 Z1131 21)⟩⟩,⟨⟨Z173,Z1507,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z4037⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2815,Z4159⟩,⟨Z989,Z2035,(R (R (R Z3206 u122 122) u125 125) u128 128),Z989⟩,⟨Z1189,(R u14 Z2339 14),Z3810,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1231,Z2382,Z3911⟩,⟨Z403,(R u96 Z1588 96),(R u36 Z2655 36),Z4093⟩,⟨(R u79 Z775 79),(R u37 Z1907 37),Z2863,(R u79 Z775 79)⟩,⟨(R u21 Z1057 21),(R (R Z2142 u58 58) u170 170),Z3327,(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1337 u89 89) u122 122),Z2416,Z3998⟩,⟨(R u14 (R u12 Z471 12) 14),(R u37 (R u1 Z1677 1) 37),Z2700,Z4122⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1959 37),(R u57 Z2925 57),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1085 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3522,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1444 u76 76) u91 91),Z2476,Z4021⟩,⟨(R u27 (R u12 Z522 12) 27),(R u36 Z1773 36),(R u114 Z2792 114),Z4140⟩,⟨Z943,Z2009,(R u57 Z3111 57),Z943⟩,⟨(R u21 Z1142 21),(R u37 Z2281 37),Z3668,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z270 u5 5),(R u14 Z1519 14),(R (R u114 Z2593 114) u122 122),Z4043⟩,⟨(R u79 Z657 79),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2830,Z4163⟩,⟨(R (R Z1011 u28 28) u148 148),Z2052,Z3211,(R (R Z1011 u28 28) u148 148)⟩,⟨(R Z1203 u32 32),Z2343,Z3820,(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 (R u27 Z1248 27) 57),Z2388,Z3915⟩,⟨(R u1 Z415 1),(R u96 Z1634 96),Z2665,Z4098⟩,⟨(R u14 Z792 14),(R u37 Z1913 37),(R (R Z2881 u64 64) u184 184),(R u14 Z792 14)⟩,⟨(R u85 Z1062 85),Z2158,Z3446,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u27 Z1352 27),(R u79 Z2424 79),Z4006⟩,⟨(R u12 Z475 12),Z1712,(R u37 (R u21 Z2720 21) 37),Z4127⟩,⟨(R Z906 u50 50),(R u37 Z1970 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z906 u50 50)⟩,⟨(R u85 Z1108 85),(R u123 Z2206 123),Z3546,(R u85 Z1108 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u21 Z1461 21),(R Z2485 u128 128),Z4027⟩,⟨(R u79 Z556 79),Z1808,(R u114 Z2797 114),Z4151⟩,⟨(R u27 Z954 27),Z2019,Z3158,(R u27 Z954 27)⟩,⟨(R u85 Z1156 85),(R u101 Z2311 101),Z3752,(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1533,Z2610,Z4047⟩,⟨(R u14 Z677 14),(R u101 Z1889 101),Z2839,Z4167⟩,⟨Z1028,(R Z2059 u100 100),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1028⟩,⟨Z1215,(R u14 Z2347 14),Z3825,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1221,Z2361,Z3900⟩,⟨Z353,Z1553,(R (R Z2619 u59 59) u179 179),Z4083⟩,⟨(R (R u14 Z692 14) u142 142),(R u101 Z1895 101),Z2850,(R (R u14 Z692 14) u142 142)⟩,⟨Z1036,(R u57 Z2076 57),Z3317,Z1036⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2406 u15 15),Z3983⟩,⟨(R u65 Z443 65),(R (R u96 Z1655 96) u128 128),(R u114 Z2677 114),Z4114⟩,⟨(R u96 Z823 96),(R u101 Z1937 101),(R Z2907 u128 128),(R u96 Z823 96)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2168 u105 105) u122 122),Z3500,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4011⟩,⟨(R (R Z506 u76 76) u78 78),(R Z1737 u50 50),Z2768,Z4132⟩,⟨(R u114 Z924 114),(R u101 Z1985 101),(R u123 (R u121 Z3037 121) 123),(R u114 Z924 114)⟩,⟨Z1128,Z2261,Z3635,Z1128⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z1496 u89 89) u125 125),(R u114 Z2580 114),Z4032⟩,⟨(R u12 Z576 12),(R u36 Z1822 36),Z2812,Z4156⟩,⟨Z972,(R u36 Z2029 36),(R (R (R Z3184 u58 58) u64 64) u190 190),Z972⟩,⟨(R u85 Z1171 85),(R u14 Z2333 14),Z3767,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u96 Z1226 96),Z2372,Z3907⟩,⟨Z400,(R u96 (R u79 Z1582 79) 96),Z2652,Z4089⟩,⟨(R u79 Z772 79),(R u101 (R Z1904 u69 69) 101),Z2858,(R u79 Z772 79)⟩,⟨Z1040,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3322,Z1040⟩⟩,⟨⟨(R u65 Z63 65),Z1328,(R u79 Z2412 79),Z3992⟩,⟨(R u12 Z463 12),Z1659,(R u114 Z2688 114),Z4119⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1941 101),(R Z2911 u128 128),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1080 21),Z2183,Z3517,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1433 96),Z2466,Z4016⟩,⟨(R u12 Z516 12),Z1765,(R Z2778 u50 50),Z4137⟩,⟨Z930,(R u101 Z1997 101),(R u123 Z3088 123),Z930⟩,⟨(R u21 Z1133 21),(R (R Z2275 u76 76) u100 100),Z3663,(R u21 Z1133 21)⟩⟩,⟨⟨Z179,(R u14 Z1510 14),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z4039⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2823,Z4160⟩,⟨Z990,Z2045,(R (R (R Z3207 u122 122) u125 125) u128 128),Z990⟩,⟨Z1192,Z2340,Z3813,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 (R u27 Z1239 27) 57),Z2383,Z3912⟩,⟨Z404,(R u96 (R u79 Z1589 79) 96),Z2656,Z4095⟩,⟨Z777,(R u37 Z1908 37),Z2869,Z777⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3328,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1338 u89 89) u122 122),(R u79 Z2417 79),Z4000⟩,⟨(R u14 (R u12 Z472 12) 14),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37),Z4123⟩,⟨Z883,(R u37 Z1960 37),(R u57 Z2926 57),Z883⟩,⟨(R u85 Z1103 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3524,(R u85 Z1103 85)⟩⟩,⟨⟨Z141,(R u21 Z1449 21),(R Z2482 u128 128),Z4023⟩,⟨(R u27 Z528 27),(R u36 Z1774 36),Z2793,Z4148⟩,⟨(R u27 Z944 27),Z2011,(R u57 Z3112 57),(R u27 Z944 27)⟩,⟨(R u21 Z1143 21),(R u37 Z2287 37),Z3670,(R u21 Z1143 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u14 Z1520 14),Z2594,Z4044⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1874 37),Z2832,Z4164⟩,⟨(R (R Z1013 u28 28) u148 148),Z2053,Z3225,(R (R Z1013 u28 28) u148 148)⟩,⟨(R Z1206 u32 32),(R u14 Z2344 14),Z3821,(R Z1206 u32 32)⟩⟩⟩,⟨⟨⟨Z35,(R u57 (R u27 Z1251 27) 57),Z2390,Z3916⟩,⟨(R u1 Z420 1),(R u96 Z1637 96),(R u36 Z2666 36),Z4099⟩,⟨(R u12 Z795 12),(R u101 Z1932 101),(R (R Z2884 u64 64) u184 184),(R u12 Z795 12)⟩,⟨(R u85 Z1064 85),Z2161,Z3488,(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u27 Z1353 27),(R u79 Z2426 79),Z4007⟩,⟨(R u14 Z476 14),(R u36 Z1723 36),(R u101 (R u85 Z2736 85) 101),Z4128⟩,⟨(R Z908 u50 50),(R u37 Z1971 37),(R u123 (R u121 Z3026 121) 123),(R Z908 u50 50)⟩,⟨(R u85 Z1109 85),(R Z2218 u105 105),Z3609,(R u85 Z1109 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u21 Z1462 21),(R Z2486 u128 128),Z4028⟩,⟨(R (R Z562 u76 76) u91 91),Z1809,(R u114 Z2798 114),Z4152⟩,⟨(R u27 Z956 27),(R u36 Z2022 36),Z3178,(R u27 Z956 27)⟩,⟨(R u85 Z1158 85),(R u101 Z2317 101),Z3753,(R u85 Z1158 85)⟩⟩,⟨⟨Z336,(R u96 Z1537 96),Z2613,Z4048⟩,⟨(R u14 Z683 14),(R u101 Z1890 101),Z2840,(R u14 Z683 14)⟩,⟨Z1029,(R Z2060 u100 100),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1029⟩,⟨(R u96 Z1216 96),(R u14 Z2348 14),Z3854,(R u96 Z1216 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1222 96),Z2366,Z3901⟩,⟨Z366,(R u27 Z1566 27),(R (R Z2620 u59 59) u179 179),Z4084⟩,⟨(R (R u14 Z693 14) u142 142),(R u101 Z1896 101),Z2852,(R (R u14 Z693 14) u142 142)⟩,⟨Z1037,(R u57 Z2080 57),Z3318,Z1037⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2408 u15 15),Z3984⟩,⟨Z459,(R (R u96 Z1656 96) u128 128),Z2680,Z4115⟩,⟨Z830,(R u101 Z1938 101),Z2908,Z830⟩,⟨Z1076,(R Z2169 u122 122),Z3501,Z1076⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4012⟩,⟨(R (R Z507 u76 76) u78 78),(R u114 Z1755 114),Z2769,Z4134⟩,⟨(R u114 Z925 114),(R u101 Z1986 101),(R u123 (R u121 Z3039 121) 123),(R u114 Z925 114)⟩,⟨Z1129,(R (R Z2271 u76 76) u100 100),Z3639,Z1129⟩⟩,⟨⟨(R u36 Z160 36),Z1500,(R u114 Z2583 114),Z4033⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u36 Z1825 36),Z2813,Z4157⟩,⟨(R Z983 u91 91),(R u36 Z2030 36),Z3204,(R Z983 u91 91)⟩,⟨Z1180,Z2335,Z3769,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1227,(R Z2377 u78 78),Z3908⟩,⟨Z401,(R u96 Z1583 96),(R u36 Z2653 36),Z4090⟩,⟨(R u79 Z773 79),Z1905,Z2859,(R u79 Z773 79)⟩,⟨Z1041,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3323,Z1041⟩⟩,⟨⟨(R u65 Z65 65),Z1331,Z2413,Z3996⟩,⟨(R u14 Z465 14),(R u37 (R u1 Z1666 1) 37),Z2691,Z4120⟩,⟨(R u21 (R u1 Z849 1) 21),Z1957,(R u57 Z2923 57),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1081 21),Z2188,Z3519,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1435,Z2472,Z4017⟩,⟨(R u27 (R u12 Z520 12) 27),(R u36 Z1770 36),(R u114 Z2790 114),Z4138⟩,⟨Z936,(R u101 Z1998 101),(R (R Z3104 u122 122) u128 128),Z936⟩,⟨(R u21 Z1140 21),Z2276,Z3665,(R u21 Z1140 21)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u14 Z1517 14),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z4040⟩,⟨Z618,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2824,Z4161⟩,⟨Z992,Z2046,(R (R Z3209 u122 122) u125 125),Z992⟩,⟨Z1195,Z2341,Z3816,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1242 57),Z2385,Z3913⟩,⟨Z405,(R u79 Z1595 79),(R u36 Z2657 36),Z4096⟩,⟨(R u14 (R u12 Z788 12) 14),(R u37 Z1910 37),Z2875,(R u14 (R u12 Z788 12) 14)⟩,⟨(R u85 Z1060 85),Z2154,Z3372,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1339 u89 89) u122 122),(R u79 Z2418 79),Z4003⟩,⟨(R u12 Z473 12),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z4124⟩,⟨Z894,(R u37 Z1961 37),(R u57 Z2927 57),Z894⟩,⟨(R u85 Z1105 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3525,(R u85 Z1105 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u21 Z1452 21),Z2483,Z4024⟩,⟨(R u27 Z532 27),(R u36 Z1775 36),Z2794,Z4149⟩,⟨(R u27 Z945 27),(R u36 Z2016 36),(R u57 Z3117 57),(R u27 Z945 27)⟩,⟨(R u21 Z1144 21),(R Z2299 u173 173),Z3689,(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u96 Z1527 96),Z2604,Z4045⟩,⟨(R u14 Z672 14),(R u37 Z1875 37),Z2837,Z4165⟩,⟨(R (R Z1014 u28 28) u148 148),Z2057,Z3227,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u96 Z1213 96),(R u14 Z2345 14),Z3822,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1288,Z2394,Z3917⟩,⟨(R Z429 u137 137),(R u96 Z1643 96),(R u36 Z2667 36),Z4100⟩,⟨(R u96 (R u79 Z811 79) 96),(R u101 Z1933 101),(R (R Z2885 u64 64) u184 184),(R u96 (R u79 Z811 79) 96)⟩,⟨(R u85 Z1065 85),(R (R Z2164 u105 105) u122 122),Z3491,(R u85 Z1065 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u27 Z1355 27),(R u79 Z2428 79),Z4008⟩,⟨(R u14 Z478 14),(R u36 Z1725 36),(R u101 (R u85 Z2742 85) 101),Z4129⟩,⟨Z920,(R u37 Z1972 37),(R u123 (R u121 Z3027 121) 123),Z920⟩,⟨(R u85 Z1110 85),Z2250,Z3610,(R u85 Z1110 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R Z1470 u157 157),(R Z2487 u128 128),Z4029⟩,⟨(R u12 Z566 12),Z1811,Z2803,Z4153⟩,⟨Z959,(R u36 Z2023 36),(R (R (R Z3179 u58 58) u64 64) u190 190),Z959⟩,⟨(R u85 Z1166 85),(R (R Z2325 u105 105) u125 125),Z3755,(R u85 Z1166 85)⟩⟩,⟨⟨(R u79 Z343 79),(R u96 Z1539 96),(R (R Z2615 u59 59) u179 179),Z4049⟩,⟨(R u14 Z684 14),(R u101 Z1891 101),Z2841,(R u14 Z684 14)⟩,⟨Z1030,(R u57 Z2067 57),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1030⟩,⟨(R u96 Z1217 96),(R u14 Z2349 14),Z3866,(R u96 Z1217 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1223 96),Z2367,Z3904⟩,⟨Z370,(R u27 Z1571 27),(R Z2643 u113 113),Z4085⟩,⟨(R (R u14 Z695 14) u142 142),(R u101 Z1898 101),Z2854,(R (R u14 Z695 14) u142 142)⟩,⟨Z1038,Z2086,Z3319,Z1038⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2409,Z3990⟩,⟨(R u14 (R u12 Z460 12) 14),(R (R u96 Z1657 96) u128 128),(R u114 Z2684 114),Z4117⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1939 101),(R Z2909 u128 128),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1077 21),Z2170,Z3505,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4014⟩,⟨Z512,(R u114 Z1758 114),(R Z2774 u50 50),Z4135⟩,⟨(R u114 Z927 114),(R u101 Z1987 101),Z3052,(R u114 Z927 114)⟩,⟨(R u21 Z1130 21),(R (R Z2273 u76 76) u100 100),Z3641,(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u14 Z1506 14),(R u114 Z2586 114),Z4036⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u36 Z1831 36),Z2814,Z4158⟩,⟨(R Z988 u91 91),Z2031,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z988 u91 91)⟩,⟨Z1182,(R u14 Z2336 14),Z3773,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1228 96),(R Z2379 u78 78),Z3909⟩,⟨Z402,(R u96 (R u79 Z1587 79) 96),Z2654,Z4092⟩,⟨(R u79 Z774 79),(R u37 Z1906 37),Z2862,(R u79 Z774 79)⟩,⟨(R u21 Z1044 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3325,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1336 u89 89) u122 122),(R u79 Z2415 79),Z3997⟩,⟨(R u14 (R u12 Z470 12) 14),(R u37 (R u1 Z1672 1) 37),(R Z2698 u100 100),Z4121⟩,⟨(R u85 (R u65 Z862 65) 85),Z1958,(R u57 Z2924 57),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1083 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3521,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1438 96),Z2474,Z4020⟩,⟨(R u12 Z521 12),(R u36 Z1771 36),(R u114 Z2791 114),Z4139⟩,⟨(R u27 Z941 27),(R u101 Z2000 101),(R u57 Z3106 57),(R u27 Z941 27)⟩,⟨(R u21 Z1141 21),(R u37 Z2278 37),Z3666,(R u21 Z1141 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1518,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z4041⟩,⟨(R (R Z644 u5 5) u15 15),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2829,Z4162⟩,⟨Z995,Z2051,(R (R Z3210 u122 122) u128 128),Z995⟩,⟨Z1201,(R u14 Z2342 14),Z3817,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1245 57),Z2387,Z3914⟩,⟨(R u1 Z408 1),(R u79 Z1599 79),(R u36 Z2664 36),Z4097⟩,⟨(R u14 (R u12 Z790 12) 14),(R u37 Z1911 37),(R (R Z2880 u64 64) u184 184),(R u14 (R u12 Z790 12) 14)⟩,⟨(R u85 Z1061 85),Z2156,Z3375,(R u85 Z1061 85)⟩⟩,⟨⟨Z88,(R Z1340 u122 122),(R u79 Z2421 79),Z4004⟩,⟨(R u12 Z474 12),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),Z4126⟩,⟨Z897,(R u37 Z1969 37),(R u57 Z2928 57),Z897⟩,⟨(R u85 Z1106 85),(R (R Z2196 u59 59) u171 171),Z3545,(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u21 Z1458 21),(R Z2484 u128 128),Z4025⟩,⟨(R u79 Z551 79),Z1785,(R u114 Z2796 114),Z4150⟩,⟨Z946,(R u36 Z2017 36),(R u57 Z3118 57),Z946⟩,⟨(R Z1154 u151 151),(R u101 Z2304 101),Z3703,(R Z1154 u151 151)⟩⟩,⟨⟨(R u79 Z334 79),(R u96 Z1530 96),Z2606,Z4046⟩,⟨(R u14 Z674 14),(R u37 (R Z1888 u5 5) 37),Z2838,Z4166⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z2058 u100 100),Z3231,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1214,Z2346,Z3823,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1305,Z2399,Z3981⟩,⟨(R u65 Z434 65),(R u96 Z1653 96),(R u114 Z2674 114),Z4101⟩,⟨(R u79 Z812 79),(R u101 Z1934 101),Z2897,(R u79 Z812 79)⟩,⟨(R u85 Z1066 85),(R (R Z2166 u105 105) u122 122),Z3495,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u27 Z1358 27),Z2435,Z4009⟩,⟨Z495,(R u36 Z1727 36),Z2753,Z4130⟩,⟨(R u114 Z922 114),(R u37 Z1974 37),(R u123 (R u121 Z3028 121) 123),(R u114 Z922 114)⟩,⟨(R u85 Z1111 85),Z2252,Z3613,(R u85 Z1111 85)⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1481 85),(R Z2511 u50 50),Z4030⟩,⟨(R u12 Z567 12),(R Z1814 u100 100),Z2806,Z4154⟩,⟨Z968,Z2025,(R (R (R Z3180 u58 58) u64 64) u190 190),Z968⟩,⟨(R u85 Z1167 85),Z2329,Z3756,(R u85 Z1167 85)⟩⟩,⟨⟨(R u79 Z344 79),(R u96 Z1541 96),(R (R Z2616 u59 59) u179 179),Z4081⟩,⟨(R u14 Z687 14),(R u101 Z1892 101),Z2842,(R u14 Z687 14)⟩,⟨Z1033,(R u57 Z2070 57),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1033⟩,⟨Z1218,Z2356,Z3868,Z1218⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
