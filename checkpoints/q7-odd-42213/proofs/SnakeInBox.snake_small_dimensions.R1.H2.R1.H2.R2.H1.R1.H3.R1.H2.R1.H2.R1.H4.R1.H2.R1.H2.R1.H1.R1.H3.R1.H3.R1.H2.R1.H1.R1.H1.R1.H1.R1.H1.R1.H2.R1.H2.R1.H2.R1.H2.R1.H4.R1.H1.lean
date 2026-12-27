import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s2613987 : Store4 := (node (node (node (node (node (lf 57349) (lf 181425459019852) (lf 3195173) (lf 57349)) (node (lf 47832446984211) (lf 9076798001593970114710) (lf 123159530176596) (lf 47832446984211)) (node (lf 1532077) (lf 127008828350631) (lf 1532077) (lf 1532077)) (node (lf 105015777091751) (lf 2056371) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 13221666949) (lf 7449862223) (lf 3211591) (lf 13221666949)) (node (lf 1318945) (lf 6510321741) (lf 1318945) (lf 1318945)) (node (lf 4228243495) (lf 132506789404841) (lf 4228243495) (lf 4228243495)) (node (lf 16711622837) (lf 16577781975) (lf 16711622837) (lf 16711622837))) (node (node (lf 2751602697) (lf 5704933395) (lf 3178861) (lf 2751602697)) (node (lf 12148121765) (lf 12913153249393756520526) (lf 12148121765) (lf 12148121765)) (node (lf 16174686377) (lf 69826438291535) (lf 16174686377) (lf 16174686377)) (node (lf 12685107381) (lf 139654822838458) (lf 12685107381) (lf 12685107381))) (node (node (lf 172037) (lf 9003002018649834406036) (lf 139650057355316) (lf 172037)) (node (lf 127005875364007) (lf 23757373539) (lf 127005875364007) (lf 127005875364007)) (node (lf 32988905898004) (lf 16175194349) (lf 32988905898004) (lf 32988905898004)) (node (lf 855787295642878112) (lf 17114734817) (lf 855787295642878112) (lf 855787295642878112)))) (node (node (node (lf 1204357) (lf 14631420108) (lf 3211559) (lf 1204357)) (node (lf 118209782145171) (lf 136354476007636) (lf 139652204838996) (lf 118209782145171)) (node (lf 4094009381) (lf 8781695141208057757862) (lf 4094009381) (lf 4094009381)) (node (lf 9076653869361651925158) (lf 2040053) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 4764803079) (lf 16040714439) (lf 3162443) (lf 4764803079)) (node (lf 1319057) (lf 761933) (lf 1319057) (lf 1319057)) (node (lf 4058562945784431820814) (lf 1941613) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 12819341499) (lf 16712114393) (lf 12819341499) (lf 12819341499))) (node (node (lf 7674638256168252850316) (lf 14698586323) (lf 3342703) (lf 7674638256168252850316)) (node (lf 30239724216359) (lf 123710025162959) (lf 30239724216359) (lf 30239724216359)) (node (lf 3557187603) (lf 132507192058063) (lf 3557187603) (lf 3557187603)) (node (lf 69823216672815) (lf 7248511036) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 5704425477) (lf 52232641372183) (lf 123157516910646) (lf 5704425477)) (node (lf 22542605918217) (lf 1062977070576468132) (lf 22542605918217) (lf 22542605918217)) (node (lf 6936804533563976614036) (lf 1007667) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 13758931077) (lf 2040033) (lf 13758931077) (lf 13758931077)))) (node (node (node (lf 2483101701) (lf 14832738501) (lf 3260715) (lf 2483101701)) (node (lf 118209782145159) (lf 14967087323) (lf 136353804124246) (lf 118209782145159)) (node (lf 15906250925) (lf 1908841) (lf 15906250925) (lf 15906250925)) (node (lf 9076653868811560468630) (lf 2007221) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 13355786375) (lf 1712209) (lf 3342667) (lf 13355786375)) (node (lf 29139809902597) (lf 1826911) (lf 29139809902597) (lf 29139809902597)) (node (lf 16040583343) (lf 16175177933) (lf 16040583343) (lf 16040583343)) (node (lf 16845856923) (lf 1040507) (lf 16845856923) (lf 16845856923))) (node (node (lf 14161191059) (lf 981902380739747986) (lf 1179664) (lf 14161191059)) (node (lf 56628540203047) (lf 14967038159) (lf 56628540203047) (lf 56628540203047)) (node (lf 12550840499) (lf 1144046262788145326) (lf 12550840499) (lf 12550840499)) (node (lf 1564855) (lf 69827176546398) (lf 1564855) (lf 1564855))) (node (node (lf 117110136283283) (lf 51682885550102) (lf 1736788) (lf 117110136283283)) (node (lf 468400752277356552) (lf 57731273252903) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 9002857884217955877012) (lf 67076786634802) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 56630687948871) (lf 3187075) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 9463472261) (lf 7449747535) (lf 3277119) (lf 9463472261)) (node (lf 2147647496) (lf 6241869909) (lf 139653010145376) (lf 2147647496)) (node (lf 1433647) (lf 66528037642281) (lf 1433647) (lf 1433647)) (node (lf 12416639145) (lf 16712130775) (lf 12416639145) (lf 12416639145))) (node (node (lf 13356032135) (lf 12396644407632502292496) (lf 3293535) (lf 13356032135)) (node (lf 11611218085) (lf 69825498701911) (lf 11611218085) (lf 11611218085)) (node (lf 132503030849681) (lf 1957999) (lf 132503030849681) (lf 132503030849681)) (node (lf 499771) (lf 8523833403) (lf 499771) (lf 499771))) (node (node (lf 1220629) (lf 50583239688212) (lf 126455112319016) (lf 1220629)) (node (lf 96218610196615) (lf 53332622934096) (lf 96218610196615) (lf 96218610196615)) (node (lf 1482805) (lf 62129722499121) (lf 1482805) (lf 1482805)) (node (lf 140200551866551) (lf 17114718399) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 5838659603) (lf 8191327264458147414166) (lf 1966192) (lf 5838659603)) (node (lf 8560118009301034123400) (lf 495453140528414758) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 34088551858214) (lf 2023651) (lf 34088551858214) (lf 34088551858214)) (node (lf 127008023109831) (lf 3326211) (lf 127008023109831) (lf 127008023109831))))) (node (node (node (node (lf 155653) (lf 1695949) (lf 3227941) (lf 155653)) (node (lf 10256777044238822162438) (lf 123709622509781) (lf 126458065109076) (lf 10256777044238822162438)) (node (lf 1532079) (lf 131407143297191) (lf 1532079) (lf 1532079)) (node (lf 101717107859607) (lf 1859763) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 13221798021) (lf 7449731087) (lf 3227975) (lf 13221798021)) (node (lf 270353) (lf 6510321741) (lf 270353) (lf 270353)) (node (lf 3154436111) (lf 136904835915945) (lf 3154436111) (lf 3154436111)) (node (lf 136901614280873) (lf 16577781943) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 79174032212100) (lf 6107619411) (lf 3342701) (lf 79174032212100)) (node (lf 12148056197) (lf 12913288357932669026382) (lf 12148056197) (lf 12148056197)) (node (lf 1466419) (lf 69826438291503) (lf 1466419) (lf 1466419)) (node (lf 12685058221) (lf 8188166236) (lf 12685058221) (lf 12685058221))) (node (node (lf 434197) (lf 9002984002601856041108) (lf 1490998) (lf 434197)) (node (lf 127005875298439) (lf 1892579) (lf 127005875298439) (lf 127005875298439)) (node (lf 103915996995749) (lf 16175177905) (lf 103915996995749) (lf 103915996995749)) (node (lf 1613893) (lf 2089201) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1204359) (lf 5436448837) (lf 3227943) (lf 1204359)) (node (lf 12282159239) (lf 1794139) (lf 123159664394326) (lf 12282159239)) (node (lf 7315234853) (lf 9076843046387410583718) (lf 7315234853) (lf 7315234853)) (node (lf 9076653869361651925142) (lf 16712114389) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 4764917767) (lf 13893165199) (lf 3195211) (lf 4764917767)) (node (lf 1843361) (lf 123709890978005) (lf 1843361) (lf 1843361)) (node (lf 16040468655) (lf 7584194637) (lf 16040468655) (lf 16040468655)) (node (lf 16845873339) (lf 16712016089) (lf 16845873339) (lf 16845873339))) (node (node (lf 7674638256168252850312) (lf 14295916691) (lf 3252619) (lf 7674638256168252850312)) (node (lf 30239321546759) (lf 140202833862871) (lf 30239321546759) (lf 30239321546759)) (node (lf 3959873587) (lf 132507192058031) (lf 3959873587) (lf 3959873587)) (node (lf 1432179320012849198) (lf 2089087) (lf 1432179320012849198) (lf 1432179320012849198))) (node (node (lf 5704687637) (lf 51682885648454) (lf 126456051843126) (lf 5704687637)) (node (lf 468400752277372964) (lf 1099005867595432100) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 9002857885867424759972) (lf 811091) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295801989) (lf 1974497) (lf 14295801989) (lf 14295801989)))) (node (node (node (lf 4630585349) (lf 15906480325) (lf 3309867) (lf 4630585349)) (node (lf 2147663892) (lf 14698569883) (lf 139652339056726) (lf 2147663892)) (node (lf 12684992677) (lf 66528037642343) (lf 12684992677) (lf 12684992677)) (node (lf 12416639157) (lf 16443416757) (lf 12416639157) (lf 12416639157))) (node (node (lf 13355835527) (lf 62128917192783) (lf 3178833) (lf 13355835527)) (node (lf 1315075283132653572) (lf 53332690034775) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1450033) (lf 16175177901) (lf 1450033) (lf 1450033)) (node (lf 9224227824150620029082) (lf 1007707) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 14161207443) (lf 1744981) (lf 131951059927056) (lf 14161207443)) (node (lf 56628540137479) (lf 17114587351) (lf 56628540137479) (lf 56628540137479)) (node (lf 12148170899) (lf 1974385) (lf 12148170899) (lf 12148170899)) (node (lf 17114325175) (lf 69827176546366) (lf 17114325175) (lf 17114325175))) (node (node (lf 117110136283269) (lf 119311441748167) (lf 1753174) (lf 117110136283269)) (node (lf 101716168319113) (lf 56631493189671) (lf 101716168319113) (lf 101716168319113)) (node (lf 9002857885867424645268) (lf 2023669) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 56630687883271) (lf 3227907) (lf 56630687883271) (lf 56630687883271)))) (node (node (node (lf 11074084997) (lf 6375989319) (lf 3326271) (lf 11074084997)) (node (lf 4093911061) (lf 761947) (lf 131956831289446) (lf 4093911061)) (node (lf 3288719399) (lf 16175145191) (lf 3288719399) (lf 3288719399)) (node (lf 16711622839) (lf 16712130743) (lf 16711622839) (lf 16711622839))) (node (node (lf 1122313) (lf 1728595) (lf 3318163) (lf 1122313)) (node (lf 99517145063557) (lf 69825498701903) (lf 99517145063557) (lf 99517145063557)) (node (lf 11879686313) (lf 69826572574823) (lf 11879686313) (lf 11879686313)) (node (lf 4094074925) (lf 17114816731) (lf 4094074925) (lf 4094074925))) (node (node (lf 172051) (lf 117112149942421) (lf 131952670539816) (lf 172051)) (node (lf 127005338443943) (lf 53332622934048) (lf 127005338443943) (lf 127005338443943)) (node (lf 32988906012708) (lf 508967238281003088) (lf 32988906012708) (lf 32988906012708)) (node (lf 12819292335) (lf 140204578824383) (lf 12819292335) (lf 12819292335))) (node (node (lf 3691175943) (lf 9076798002144061571222) (lf 2031736) (lf 3691175943)) (node (lf 8560118009301034107016) (lf 468430992672604198) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 34088551858198) (lf 2023635) (lf 34088551858198) (lf 34088551858198)) (node (lf 127008023044231) (lf 3350935) (lf 127008023044231) (lf 127008023044231))))) (node (node (node (node (lf 141838207991812) (lf 1794253) (lf 3309861) (lf 141838207991812)) (node (lf 12282159251) (lf 136903762043093) (lf 131955623329876) (lf 12282159251)) (node (lf 12483674284) (lf 9076870068535266394310) (lf 12483674284) (lf 12483674284)) (node (lf 100617327796375) (lf 1728691) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 1543577607) (lf 4058707078566841466894) (lf 3293511) (lf 1543577607)) (node (lf 794657) (lf 794717) (lf 794657) (lf 794657)) (node (lf 4228243471) (lf 16175145129) (lf 4228243471) (lf 4228243471)) (node (lf 4228358203) (lf 16577650871) (lf 4228358203) (lf 4228358203))) (node (node (lf 112161729912964) (lf 5839151123) (lf 3211631) (lf 112161729912964)) (node (lf 810742502202318980) (lf 12913288357382577635406) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 3691421747) (lf 13503521126143398363182) (lf 3691421747) (lf 3691421747)) (node (lf 1564735) (lf 8188166204) (lf 1564735) (lf 1564735))) (node (node (lf 696341) (lf 9003002017000365523092) (lf 116560447045686) (lf 696341)) (node (lf 819750800968704134) (lf 1099008067021586628) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 103916265447589) (lf 1007715) (lf 103916265447589) (lf 103916265447589)) (node (lf 178125984538628) (lf 2089185) (lf 178125984538628) (lf 178125984538628)))) (node (node (node (lf 9798992004) (lf 6241787981) (lf 3195179) (lf 9798992004)) (node (lf 14429642887) (lf 6376104027) (lf 126458199326806) (lf 14429642887)) (node (lf 7315365933) (lf 9076870068535266164902) (lf 7315365933) (lf 7315365933)) (node (lf 9076626847213796245654) (lf 16712114357) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 10134560903) (lf 16040845519) (lf 3244363) (lf 10134560903)) (node (lf 1351717) (lf 123709890928845) (lf 1351717) (lf 1351717)) (node (lf 11745419407) (lf 7584194605) (lf 11745419407) (lf 11745419407)) (node (lf 16845889723) (lf 9187586568371679461560) (lf 16845889723) (lf 16845889723))) (node (node (lf 1543675923) (lf 14698602707) (lf 3187075) (lf 1543675923)) (node (lf 56628540153895) (lf 15101321431) (lf 56628540153895) (lf 56628540153895)) (node (lf 3691405331) (lf 140203773452495) (lf 3691405331) (lf 3691405331)) (node (lf 1432213954964701230) (lf 69827243663455) (lf 1432213954964701230) (lf 1432213954964701230))) (node (node (lf 5704687637) (lf 51682885648406) (lf 136351656640566) (lf 5704687637)) (node (lf 468396903785332744) (lf 1099008066618687652) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 9002857885867424759956) (lf 811059) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 116561924366468) (lf 139654621692128) (lf 116561924366468) (lf 116561924366468)))) (node (node (node (lf 2483200005) (lf 1695823) (lf 3326251) (lf 2483200005)) (node (lf 1476558856) (lf 6510321755) (lf 126458870415456) (lf 1476558856)) (node (lf 15906218149) (lf 62129454243881) (lf 15906218149) (lf 15906218149)) (node (lf 101717107974313) (lf 17114800375) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 11208417415) (lf 62128917192781) (lf 3211601) (lf 11208417415)) (node (lf 1315079681447600132) (lf 69825498701915) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 62125695688745) (lf 15906480301) (lf 62125695688745) (lf 62125695688745)) (node (lf 1548349) (lf 1007675) (lf 1548349) (lf 1548349))) (node (node (lf 14161240211) (lf 50583239802948) (lf 1376296) (lf 14161240211)) (node (lf 10847144907794660253702) (lf 17114587343) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12550856883) (lf 62129856946281) (lf 12550856883) (lf 12550856883)) (node (lf 2089151) (lf 69827176415294) (lf 2089151) (lf 2089151))) (node (node (lf 1237015) (lf 119311441649815) (lf 1835104) (lf 1237015)) (node (lf 6789194545579406164104) (lf 61029808136231) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1499191) (lf 2007267) (lf 1499191) (lf 1499191)) (node (lf 1468220762757849094) (lf 3252619) (lf 1468220762757849094) (lf 1468220762757849094)))) (node (node (node (lf 13221568645) (lf 7449731143) (lf 3350935) (lf 13221568645)) (node (lf 6241394709) (lf 6510321749) (lf 136354877866086) (lf 6241394709)) (node (lf 4228259887) (lf 16712016103) (lf 4228259887) (lf 4228259887)) (node (lf 136901614297257) (lf 17114783959) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 2751537159) (lf 5839167571) (lf 3309923) (lf 2751537159)) (node (lf 12148088997) (lf 69825364451415) (lf 12148088997) (lf 12148088997)) (node (lf 132503030833321) (lf 69826572574799) (lf 132503030833321) (lf 132503030833321)) (node (lf 499765) (lf 17114816699) (lf 499765) (lf 499765))) (node (node (lf 3556941843) (lf 119311307415701) (lf 1474612) (lf 3556941843)) (node (lf 100616656707719) (lf 53332622835744) (lf 100616656707719) (lf 100616656707719)) (node (lf 32988906012692) (lf 508967238281003056) (lf 32988906012692) (lf 32988906012692)) (node (lf 140200551833775) (lf 9408965512754617893054) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 5838659591) (lf 9076770979996205891734) (lf 2080894) (lf 5838659591)) (node (lf 163831125229612) (lf 495453140528185382) (lf 163831125229612) (lf 163831125229612)) (node (lf 30239925518358) (lf 2023603) (lf 30239925518358) (lf 30239925518358)) (node (lf 117661570228358) (lf 3162391) (lf 117661570228358) (lf 117661570228358))))) (node (node (node (node (lf 1106053) (lf 1794255) (lf 3326245) (lf 1106053)) (node (lf 14429642899) (lf 123159866687700) (lf 136353669906516) (lf 14429642899)) (node (lf 4094042157) (lf 9076870068535266394278) (lf 4094042157) (lf 4094042157)) (node (lf 7010591510958326464662) (lf 9224480056518695862450) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 2617319431) (lf 14966972615) (lf 3342663) (lf 2617319431)) (node (lf 6509830161) (lf 761941) (lf 6509830161) (lf 6509830161)) (node (lf 7449600047) (lf 16712016041) (lf 7449600047) (lf 7449600047)) (node (lf 4094124083) (lf 2039929) (lf 4094124083) (lf 4094124083))) (node (node (lf 11745239183) (lf 14430150867) (lf 3285391) (lf 11745239183)) (node (lf 1368103) (lf 123710025195735) (lf 1368103) (lf 1368103)) (node (lf 3959857203) (lf 140203907735783) (lf 3959857203) (lf 3959857203)) (node (lf 69823216705591) (lf 8188035132) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 3556941829) (lf 1761367) (lf 117659958689846) (lf 3556941829)) (node (lf 1035927981531652230) (lf 1099008067021586596) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 101716973625493) (lf 1007699) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295867589) (lf 2040049) (lf 14295867589) (lf 14295867589)))) (node (node (node (lf 1409359877) (lf 7315529805) (lf 3244331) (lf 1409359877)) (node (lf 14429905047) (lf 6376087635) (lf 131955757547606) (lf 14429905047)) (node (lf 12685025453) (lf 9076870067985174806694) (lf 12685025453) (lf 12685025453)) (node (lf 9076653869361651826838) (lf 2007253) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 11208302727) (lf 16040714383) (lf 3293515) (lf 11208302727)) (node (lf 29140078370853) (lf 123160135155916) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040452263) (lf 1639371844329504812) (lf 16040452263) (lf 16040452263)) (node (lf 12550824091) (lf 2056315) (lf 12550824091) (lf 12550824091))) (node (node (lf 10134659219) (lf 14430134419) (lf 3219847) (lf 10134659219)) (node (lf 56627600613383) (lf 14967070935) (lf 56627600613383) (lf 56627600613383)) (node (lf 12282405043) (lf 131407143362735) (lf 12282405043) (lf 12282405043)) (node (lf 12819292335) (lf 69826438225983) (lf 12819292335) (lf 12819292335))) (node (node (lf 46732801122309) (lf 47834259308566) (lf 139650191573046) (lf 46732801122309)) (node (lf 468400752277372936) (lf 1099008067021340836) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 9002839869819446395028) (lf 679987) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1630279) (lf 3162371) (lf 1630279) (lf 1630279)))) (node (node (node (lf 4630814725) (lf 6376005711) (lf 3211583) (lf 4630814725)) (node (lf 2147663880) (lf 6510321755) (lf 131956428636256) (lf 2147663880)) (node (lf 15906349229) (lf 66527500754985) (lf 15906349229) (lf 15906349229)) (node (lf 136901614297269) (lf 16712130791) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 13355901063) (lf 62128917192721) (lf 3211615) (lf 13355901063)) (node (lf 99517413531813) (lf 53332690001999) (lf 99517413531813) (lf 99517413531813)) (node (lf 11879702697) (lf 131957301805228) (lf 11879702697) (lf 11879702697)) (node (lf 4094124085) (lf 8523833435) (lf 4094124085) (lf 4094124085))) (node (node (lf 7748434236364146507923) (lf 50583239802900) (lf 117659019165736) (lf 7748434236364146507923)) (node (lf 10847144912193109417990) (lf 1843297) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12282388627) (lf 62129856946225) (lf 12282388627) (lf 12282388627)) (node (lf 12819325111) (lf 69826371108926) (lf 12819325111) (lf 12819325111))) (node (node (lf 3691175955) (lf 9076798002144061571270) (lf 1884262) (lf 3691175955)) (node (lf 8560118009301034123428) (lf 495453140528414790) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 34638307581975) (lf 2007219) (lf 34638307581975) (lf 34638307581975)) (node (lf 1468229558850871302) (lf 3293443) (lf 1468229558850871302) (lf 1468229558850871302)))) (node (node (node (lf 11074183301) (lf 5302181903) (lf 3178821) (lf 11074183301)) (node (lf 999903581619536014) (lf 6510321749) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 7449485359) (lf 15638257833) (lf 7449485359) (lf 7449485359)) (node (lf 12416622761) (lf 17114783927) (lf 12416622761) (lf 12416622761))) (node (node (lf 2751537157) (lf 6107603027) (lf 3342691) (lf 2751537157)) (node (lf 11342749829) (lf 69825364418639) (lf 11342749829) (lf 11342749829)) (node (lf 11879653521) (lf 69826572574767) (lf 11879653521) (lf 11879653521)) (node (lf 499757) (lf 16846119099) (lf 499757) (lf 499757))) (node (node (lf 5704425491) (lf 9003002018649834406084) (lf 117659824472116) (lf 5704425491)) (node (lf 127005875314855) (lf 53332488618016) (lf 127005875314855) (lf 127005875314855)) (node (lf 29140413874196) (lf 508967238012370992) (lf 29140413874196) (lf 29140413874196)) (node (lf 17114325175) (lf 2089209) (lf 17114325175) (lf 17114325175))) (node (node (lf 5838921751) (lf 9076798002144061472918) (lf 117661971955796) (lf 5838921751)) (node (lf 1433773) (lf 128108608413863) (lf 1433773) (lf 1433773)) (node (lf 34088551759894) (lf 2056403) (lf 34088551759894) (lf 34088551759894)) (node (lf 126457663250566) (lf 3326231) (lf 126457663250566) (lf 126457663250566))))))
set_option maxRecDepth 65536 in
private def p2613987 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61e0c3837d031d 0x5a60b4837702e5 0xf520c7c14f0315 0x8f4136449f8762) (w 0x128e035815c8943 0x129617d836d02f9 0xba6174837505dd 0xbbe1be8383060d)) (q (w 0x5ea253c07f0125 0xdbc13644a986d2 0x12b611e82568957 0x9e613c837b04fd) (w 0x62a13fc44f0855 0x62a1bdc39f03be 0xd9c1e844af874a 0x412135c26b0963))) (q (q (w 0x48c0bc44b3816e 0x5140af4123824a 0x104c21d842e824b 0x5b2217c0fd0402) (w 0x3225ac07102a6 0x88c13544b780e2 0xfec20a421f843e 0xfec1ff422381fa)) (q (w 0x7660ec810484d7 0x8221ffc41301f9 0x11ca108c2910422 0x6f41e3429183f2) (w 0x12da20ac2a50827 0x79c10444b780e6 0x12ee0f582628973 0x846131821104c1)))) (q (q (q (w 0x21c00680730975 0xec41e344bb848e 0x12fe1c483ac897b 0x56a260c3df0911) (w 0x84c19b44c3828a 0xefe1df8386898b 0xf02263c369078d 0x9fc22244c98206)) (q (w 0x5e2222c3450402 0x112c1f944cb828a 0xbac08a8336899b 0x45407d44cf85ca) (w 0x10b2268c3370222 0x13361008005099a 0xe1c0c581ad0781 0x12cc0b744d382ae))) (q (q (w 0x13560f584ce8967 0x41226bc14f02dd 0xfec1fc44d982a2 0x15e0a9805687f3) (w 0xbac08883630989 0x68c05e82e701f6 0xe1c1d783c28223 0xebe19483c286c7)) (q (w 0x62a1fdc155070d 0x107c0f244c583a2 0x80421481e587e2 0x136e0aa8104883f) (w 0x5e226ec3b10785 0xdbc0af44df86d2 0x1386056825700d6 0x412271c0c702fd))))) (q (q (q (q (w 0x1fc13844e5877a 0x13a60a2817c89cf 0x12273c2b909cd 0xb921f9c3f507e6) (w 0x78c12c43f58712 0x9ba275c38905d6 0xb5c14344ed80fe 0xefe12683be89df)) (q (w 0x10a41f88441065d 0x136c0c543f18402 0xebc1fa44db81c2 0x7b410284d289e3) (w 0xfd41738023001a 0x13ce0a7816a89a7 0x134a27ac1530019 0xeb413a82730712))) (q (q (w 0x7141e944d38712 0x13de099835703c2 0x13c227cc06b0249 0x962278c29d0762) (w 0x78c14e845d00d6 0x13c618082ff09e2 0x7427dc21303d9 0x2f408882e705d6)) (q (w 0x65c2694111871a 0xe1c1e0810301ca 0x7b41278153040a 0xfd41738023001a) (w 0x135a269c3890072 0xa741d744d7832e 0x2f426943af8762 0xf2c27883af05ce)))) (q (q (q (w 0x94c18082ff072e 0xf7c26943af8712 0x134e1c482e7017a 0x34127815306c5) (w 0xca41c480390186 0x3fc1f3833686c7 0x7b401084d701ca 0x4441b182eb0426)) (q (w 0x4461c4803909a6 0x13aa1b1c14502b9 0xf7c230806b09c2 0xbfc1cb83af0222) (w 0x44614e82530602 0xf0a1d7c40f01f9 0x802207c25706ce 0x704082442d885a))) (q (q (w 0x5b405d84f488c3 0x6ac259417382e6 0xd9c1e344b38702 0x134e00f816c86cf) (w 0x138614f806504b1 0x1142275c11302d9 0x65c27944f1846e 0x13f60cb818e89eb)) (q (w 0xeb227fc29f04ad 0x7941f74501850e 0x6d40f041e5800a 0x140e14f82da87df) (w 0x95a282c0a505b5 0x8f611e829d00ca 0xf7c24983b10825 0x104e088823d053a)))))) (q (q (q (q (q (w 0xb5c1cb81a10a01 0x117c1c4825305fe 0x446088823d0826 0x72a129c07b012d) (w 0x740064413882e 0x3ec1c2815304ca 0x5cc05b810f02de 0x92c00640b7896e)) (q (w 0x12dc0b783870176 0x81c15780b709b2 0x12cc14281fd0406 0x36c0d18173075a) (w 0xe3418082ff072e 0x3205bc039096e 0xe1c12580bb8186 0xf020b9c38d021f))) (q (q (w 0xdbc0be41a387be 0x7ac175441784de 0x5bc0a9800d0967 0x5ca26cc38d096e) (w 0xc040d084d902c6 0x68c1cb803905fe 0xe40fe82070206 0xa140d083ac82c7)) (q (w 0xe3417f839702c6 0x84425d827a82c7 0xe5c0fc8285048e 0x5ce01c84b7071a) (w 0x3401182af04c9 0x5b40b4838502a6 0x7f410182070342 0x12dc1c6816302e6)))) (q (q (q (w 0x43a0b1c2d70072 0x5b408981050356 0x3940cb814f09ae 0xe5c25b80b702c6) (w 0xe34180803905ae 0x43e15c82da816f 0x2de08880b708e1 0x11c2089c1df07b9)) (q (w 0xec420a41118222 0x5ce263815c82c7 0x68e0b183df08dd 0x572108c07502f9) (w 0xabe0318265837a 0x68e0d18301828a 0x11f414882a5021d 0xeb414281fd014a))) (q (q (w 0xe41cb83df0336 0x68c088838b05fe 0x92c0ab8386821f 0x2dc087845c8223) (w 0x43e0de84a2816f 0xe1a0d1c24704f5 0xf120d7c1b1035e 0x10da0d8c32d0376)) (q (w 0xb1413fc20104fe 0xb1611b82de8523 0x5ba20ac1c308c1 0x84c17344618186) (w 0x2dc1f484988947 0x91c13144bb87be 0x135e15383c684c7 0xeb2256c2a70959))))) (q (q (q (q (w 0xbda1c5c38b050a 0x12b217bc26f06d6 0xa9c12b44ad80ca 0x140619d83d089b3) (w 0xe5c18e82e30615 0xb2616482768a0f 0x134e0a784d309e9 0x63226cc06509b1)) (q (w 0xd4227ac0370072 0xb8c18345098452 0x14361d883d08a17 0x12fe1cb831d097d) (w 0x11da0d1c2830345 0xc4185450f862e 0x144e19d850c8a23 0x14561ba838302d5))) (q (q (w 0xdd61ba838302dd 0x11821fcc3f90009 0x7740ec44618722 0x776097818883b3) (w 0x5ba28bc3a3031d 0x7140c344eb89d6 0x6ac1c34519818e 0x61c096809e8a37)) (q (w 0xe7c0c7412d83b6 0xd40c4418f83a6 0x147e17183048a3b 0x107a290c3b107a5) (w 0xc6423c441f8656 0x13f61cd84fc8a47 0x63a1c5c3990715 0x65c269418f8326)))) (q (q (q (w 0x12ce1c784b289a7 0x87a26dc3a309b5 0xe3c26a421f857e 0x161fb800489ab) (w 0x3f21fbc40d01f9 0x10a410040fd8822 0x10462158200881b 0xb82100c4310401)) (q (w 0x10f41704429887e 0xff622683fc85c3 0x1002206c44d0819 0x113c1fb4401889e) (w 0x1046227841087ef 0x102a201c44b0805 0x112c211440b8896 0x3f622380fc8847))) (q (q (w 0x10e2212c43b0849 0x10ec002442b8876 0x106e20e841a800b 0x134a203c41d080d) (w 0x136c0c3441d871a 0x10e61d1830a8863 0x7c0b5443b81be 0x90411f84cc803f)) (q (w 0x2b406380ea887b 0x1de03b83f2815b 0x10fe11982350401 0x1312223c0610131) (w 0xe940a78193011e 0xb6a226c46d0897 0x64c279444f856a 0x134e1b7817a88db))))))) (q (q (q (q (q (q (w 0x1214bc297089d 0x64c0c5444f80b6 0x1de03d80768317 0x6940e680fd0831) (w 0x6e41da83c681fb 0x21c046800c8373 0x47408f83d2839b 0x47408d84df023f)) (q (w 0xed62068432823b 0x10360a7819302d9 0x106601f80690131 0xf52219c17701d9) (w 0x8641e844db8772 0x62a26fc2bb05ba 0x8c006418b829e 0x94e01e82528a4b))) (q (q (w 0xf4a293c3a50315 0x38418343b98772 0x91c14045298696 0x14b6047837a8a57) (w 0x14be03a81ef0501 0xc2c182812f01c9 0x7e00f816c8a63 0x14b2299c24f0019)) (q (w 0x34c0be452d829e 0xffc1d7800500ee 0xc1425d830681a7 0x1121cac3950796) (w 0x66024804b0032 0x7fa022c02f0a21 0x12613e827b044e 0xb9a025c33b07ad)))) (q (q (q (w 0xc1a113c3330182 0xfd205bc305016e 0x77213ec31d05c6 0x1cc23041dd8262) (w 0xfd6071850687af 0x53c1cd851d09f9 0x87e10f82248977 0x896146828f04ad)) (q (w 0xa3e1c482e3070d 0x13f603280a50125 0x2ca288c0a505bd 0x294253451d8806) (w 0x9dc01b827a894f 0xe6412382850a6b 0x23604682808a6f 0x5ea29cc3350189))) (q (q (w 0x514132453b80fe 0x14f619d852084cb 0xcda29fc2e305d5 0xe5c1474541822e) (w 0x44e1cf8112851f 0xbaa2a1c0df0319 0x12ac0be425d84ba 0x9ec0fd85328957)) (q (w 0xd42299c3a104f2 0xe8c0c4412b8256 0xfee1d183fa8313 0x15160e381c9085d) (w 0x10ea011c0230189 0xcd4176454785c6 0x151e18f8546866b 0x142a250c2b90941))))) (q (q (q (q (w 0x12c4136450b81c2 0x152606181ec8963 0xf761ee837f0501 0x152e1d882b907a1) (w 0xc1c2a6c22903f9 0x154603f84aa8a9f 0xeb61cd819d0759 0x12ea285c3a30a15)) (q (w 0xe5c05b44bb832e 0xc241bc830c816f 0xc36030844e8613 0xde6122807904dd) (w 0x5e60d281a702f1 0xb0a227c07f0129 0x952161c411086e 0xfe40f282010532))) (q (q (w 0x2040a6817c886f 0x8de11b84788103 0xd601a803904f1 0xb6016803104f1) (w 0x2416680870a65 0xedc15e83d08aa7 0x12a625483d28aab 0x632193c3270759)) (q (w 0xc7c18343ad85de 0x10122abc2e301be 0xbe22acc0b3000a 0x132a2adc17d06da) (w 0x15622aec0d10392 0x56e0ad815d002a 0xcf41e8821706b5 0x13ce0ca84f28ab3)))) (q (q (q (w 0x157e15b82b30859 0x1b6153806d02e5 0x14ea2a1c3a30a85 0xe8c2ab453b828a) (w 0x158615c849e8aaf 0x232018c03103f9 0x29c162408d83f6 0xb161da8238814f)) (q (w 0x5fa1dac32d085d 0x7bc1844563879e 0xb9c01182e48acb 0x159e12283708047) (w 0x13b2266c2170999 0xf0a269c07f09a6 0x5aa14cc3b30532 0xf122b4c37306fa))) (q (q (w 0xcc0ff456b8762 0x15b603b83ae8067 0xfca2b7c12101dd 0xf0a2b8c3af0196) (w 0x10fa2b9c3b3051a 0xb7616d82dd052a 0x1e603c807d07f1 0x7f2083c107085d)) (q (w 0xa942824575806e 0xa401384168a0b 0x8341ad402780fe 0x68a106c32b0786) (w 0xbe21adc3a5011e 0xd9619d850106ca 0xbe220bc51d075d 0x25228ec121024e)))))) (q (q (q (q (q (w 0xd7a2bbc03d00fa 0x3c22bcc221042e 0x874286457b802e 0xe8c0e8818a8afb) (w 0x3c408d80d68aff 0xf404a40d781da 0x46e009857a81db 0x12e1b285190095)) (q (w 0x3c228cc0e30615 0x802007c00f002a 0x71c26d4015876e 0xb86170837081e3) (w 0x1be03780b10249 0xb821b8c3690785 0x7da170c3cd0676 0x4cc0f041f7819a))) (q (q (w 0x136e0458186879b 0xc9405c833305cd 0x14fe18f853e8173 0x14fa279c0bd09e5) (w 0xdea29fc391017a 0xe44279437b80ea 0x76c0eb810489e7 0x76e19f83d283af)) (q (w 0x57a209c3f70825 0x214006457b8166 0x153c18545818116 0x1424183454f8646) (w 0x4f401880f88b07 0x4c42848229020a 0x61c19182ef0876 0xe6c0c681550706)))) (q (q (q (w 0x4f61a583068063 0x157a1a5c4fb05cd 0x8427d443b87e6 0xed2010c2eb05ce) (w 0x7b426743b58656 0xc2619c830889f7 0xbba2a7c0df0a9d 0x37c2a1818707b2)) (q (w 0x48407e42ef8646 0x22c1cd854e87b3 0xc260f783088a87 0xede15e83b70a01) (w 0x7ce03e81f305ed 0x116622c83190935 0xeb224dc5830615 0x31c18443ad8746))) (q (q (w 0x140601e80968613 0x6cc02a829304a1 0x14a202ac15507f6 0x67417741b38746) (w 0xbbe21e84368527 0xe52036c1bd00d9 0xd36171831d069a 0xe56189831708b5)) (q (w 0xfee23c831308ed 0x35a21bc0e10209 0xa4c01840d78162 0x572018c0df033a) (w 0x1594269445b828e 0x138c03f84a90672 0xfdc204433980fe 0x9c08481a501aa))))) (q (q (q (q (w 0x5f422783630242 0x1fc0a281250a76 0x12ac18484b081ab 0x42615c807f09ce) (w 0x1402184c037030d 0x90c136407d80fa 0x3242654409857a 0x1417044a98392)) (q (w 0x138e0e383fe85c3 0x6607f81390031 0x8d409cc2a305bd 0x1e601f80788547) (w 0x62223c03f088d 0x49c1a24019808e 0x1741fc434587a2 0x7bc17e450180ce))) (q (q (w 0x12ac17882708a53 0x22e045819085e3 0x134c17b83cf04e1 0x38c045427180fe) (w 0x91c14182768117 0xbde1a4851e84ef 0x15c2262c19b0989 0xe2419340c98192)) (q (w 0x9d427a81fc864f 0xc1c185818d0692 0xc1401c80e489a7 0xe40c840e5860e) (w 0xb8c21b830e8073 0x12be0e884ae886f 0x82425c82ad04bd 0xdd4259425f871e)))) (q (q (q (w 0x4c21e43758186 0x26412c8257004a 0xc7417540258126 0x10c409883ac89eb) (w 0x134228fc0ff01c2 0x9fc160401d803a 0x8ac11783dc84ff 0x95a117c09f073a)) (q (w 0xd9c12b43dd8482 0xd9e0e383b884af 0x95a1dcc2cb0345 0xa9c12b44d180ca) (w 0xc14097835084af 0xac4289412f8616 0x7760ee84368a9f 0x5ce0de806302e5))) (q (q (w 0x1432163c2c70a69 0xf1221bc579067a 0x159611183b5037e 0xb9217bc1f905ed) (w 0x7e416445718662 0xcb41e442c98742 0xb8c27a41bf837e 0xb3c25c43c98712)) (q (w 0x92c0388260859f 0x14241d644f58726 0x321d6c2750a3e 0x734299451f810e) (w 0xce1158032839b 0xb9c17582130039 0x52c064401d817e 0x52e16882ce8193)))))))) (q (q (q (q (q (q (q (w 0x1312115c3b50785 0xbda167c39b011e 0x61414042d18742 0xc6c1684185870a) (w 0xbde1a283d485a3 0x956034843d04a9 0xe940ab80890319 0xd16098835082af)) (q (w 0x53c0b6818300ad 0x142c098819080af 0x10e20c1c3a301c2 0x93c00582e30a9a) (w 0x6a40c0816c87ab 0xd2c175416d829e 0xb8c02a851702ca 0x92c1bf80090722))) (q (q (w 0xc1a004c053049e 0x144004816d07aa 0x261c882e30746 0x644114808903f9) (w 0x6b40058439060e 0xb8c0a78009070e 0x82005c3910746 0x1c4027851702ce)) (q (w 0x6ac0d6800b00ae 0xe8c0048387035e 0x261c8814f05c6 0x45c0b880710041) (w 0x38408280c105ce 0x241c8814f05c6 0xb9c19983448017 0xe1c082816707b6)))) (q (q (q (w 0x1440c18191031a 0x241c8814f009e 0x2c18384390452 0x5c2005c3a305c6) (w 0xe4406082e7022e 0x414042818280a3 0xb8c004800b00a2 0x94428d4009829e)) (q (w 0xccc1038171020a 0x30c17381fd0042 0xcda005c391000e 0xb9c01081e900a2) (w 0x34061800b05d6 0xc1c182850b01c6 0xe440a782e30746 0x1524173400b8012))) (q (q (w 0x9441028337099e 0xb8c1d184e5070e 0xd1c0048391029e 0x8402840538016) (w 0xe440a782e30182 0x15e1b082e480ab 0xe1c128820503da 0xdc2848191035a)) (q (w 0xb8c1d180e30872 0x2c0048391029e 0x14c0828009001a 0xd8419b405380aa) (w 0x30c17582e703d2 0x2c1c882e300a6 0x15d421c405380aa 0x14c070834f0306))))) (q (q (q (q (w 0x2e005814f05c6 0x822029c391044d 0xe1c12484b90ae2 0x7f401b8191035a) (w 0x4141c8814f0606 0x2c17181b300a6 0x3208bc3490746 0x149402b41658966)) (q (w 0x45c18580e302ca 0x2c004839105c6 0x30c0b240578746 0xc1c0718117801a) (w 0xe8c005800905c6 0x14412d82ea82cb 0xf6c0ec83870182 0xdc0c181910a12))) (q (q (w 0xb8c08b80e30872 0x2c0048391029e 0x59402b81650746 0xb8c00481168017) (w 0xe8c0fd851880a3 0x8241a4833680af 0x3429281e905ce 0xbaa08bc39105c6)) (q (w 0x4141df81170176 0xc2c18280e100aa 0x241c8814f0746 0xb8c005805700a2) (w 0x38409e83368177 0x7a410483bf020a 0x3406182eb05ce 0xe440a783a300aa)))) (q (q (q (w 0xb8c02b80510012 0x2600580bb03f2 0x53c0c981d10311 0x1052004c00905fe) (w 0x103427581c103ba 0xe440a783a30326 0x81c1a8400b8012 0xe8c04540518782)) (q (w 0xe44060833480ab 0x1054060846c8117 0x4c405dc39103ae 0xb8c1d180e3061e) (w 0x1560a780550012 0x70420a81c303b9 0x15fc027800d003e 0xe8c0c9800b00aa))) (q (q (w 0x260048391029e 0xb92005c2a709a1 0x43c22f404f8972 0xe3c027405588fe) (w 0x13c29c83c8809f 0x13e18e82e30972 0x822060c4c90a11 0xfca087c2ab055a)) (q (w 0xee208bc44700fa 0x95412c4165873a 0x127c093850c82cf 0x6061ca845882db) (w 0xd6a0c1c3930969 0x1cc1ba4189859a 0x64604784ae831b 0x2ea0d4c24d058d)))))) (q (q (q (q (q (w 0xb5411740bb839e 0x6b61d184d28357 0xe4429f80bd0695 0xaf417b41af85c6) (w 0x5600a84490402 0x6ec2b5810b0985 0x8041d885648383 0xecc14683c68387)) (q (w 0x69c0d2817a839f 0xe74165853483b3 0x7a60d084be83bb 0x1a601f80690129) (w 0x15f20f6c22504fd 0x27425e42278436 0x85c286409b8136 0x2e4082409d8432))) (q (q (w 0xbf205cc38302aa 0x4ba090c121024e 0x334252412783fa 0xae417a84b082ab) (w 0x6b210cc07f04e2 0x1c27d41ad81be 0xb8c09785310406 0xfe42af82dc825f)) (q (w 0x1e404c422f87e6 0x10fc09c40798126 0xb7415b82b30402 0x2e61bb80b88273) (w 0x151a124c2b902d9 0x1442125c29304ea 0x83c1e1424d854a 0x9e2127c2a105b2)))) (q (q (q (w 0x14bc17d42518512 0xdbc11d836b02fa 0xbc410c84aa8477 0x95615a83b48433) (w 0x1542017c02f01cd 0x1172073c07f0ac6 0xc6c029425b882a 0x9740b4405385c6)) (q (w 0xfc212ec3930a2a 0xf4c110842f03b6 0x2422e4271893e 0x3260a680c884eb) (w 0xd0c068811d0251 0x10ea068c1c90246 0x1ec266411d80b6 0x90411f80130416))) (q (q (w 0x140c04982df0132 0xa7c03284ff09c2 0xa942634013814a 0x117204cc2af037a) (w 0x5242b341238326 0x244044800c8253 0x2460de856a8113 0x53624984ad0911)) (q (w 0x11720c9c3eb08f1 0x42c0b0420b8896 0xa360dd856b0217 0x64c149c09908e9) (w 0x141415c8472853f 0x11741f1847d0896 0x64c23c8475053e 0xf9c1ef8350853f))))) (q (q (q (q (w 0xb9c0f383368543 0xc7417183890792 0xc740d742ab818a 0x67405c81ac835f) (w 0x2e6171831d0366 0x6b6071830907e9 0x1760ae805d02b5 0x822018c5430061)) (q (w 0x1441dd834d009e 0xb8c1c483970222 0x24155810101fe 0x8e19b8022809f) (w 0x151c018824b0759 0xb8c0ce80df064e 0x2e41934031863a 0x1354027800c80a3))) (q (q (w 0xa84284820307ea 0x13e1ef831d05c6 0x4c428381ad03f9 0xa1402780e1069e) (w 0x7f2027c19b097e 0x4c428381ad075a 0xf7c25f80e1069e 0xc7417180b70336)) (q (w 0x66c27784be8173 0x3840c282ce81c3 0xa84284822d0616 0x2dc1cb804f0172) (w 0xf7c1f3831d05c6 0x1c09340b788c6 0x133c08a80c50406 0xe241cb827d0792)))) (q (q (q (w 0x2da003c31d05c6 0x2de23183e70062 0x117405cc06d0901 0x442062c3e90012) (w 0x3410381010782 0x7ac07181fd0046 0x1c183830503ce 0xe241cb80c5009e)) (q (w 0xf9c004831d05c6 0xe2c05c400787be 0x2422e831d000e 0x118c05b819b07d2) (w 0x1c0288030800f 0x1e409c400788c6 0x8e0e884da8013 0xc60a9807102e1))) (q (q (w 0xf240f3854104b9 0x2f41c682e305ce 0x1461ef847c809f 0xc8c171801d035d) (w 0xb4c0e6401d8752 0x5ec064817e816f 0x31625183c88173 0x392064c1e908b9)) (q (w 0xa3c06083c10206 0x3427d8153040a 0x5d41c6812f05c6 0x312060c397000e) (w 0x322062c31d05c6 0x11741f381a1009e 0xb9c2a08168809f 0x3040618021018a))))))) (q (q (q (q (q (q (w 0x306097827303f6 0xa1a062c3e908e9 0x1c0ba83970182 0x31416b80c9071a) (w 0xc741ef82e307ce 0x322060c45d0342 0x11741f381a1003a 0x114a00ec323009e)) (q (w 0xcb41b8404f846e 0x32205cc17b0172 0x31402881090756 0xcf41da40e1800e) (w 0x396142847281c7 0x384072801d0181 0x7940b3401d8192 0x7418080068183))) (q (q (w 0x761ac80ee800f 0xd7a064c0a508e9 0x7ac13140e1823e 0x7e00f845c81cb) (w 0x83415f81c90385 0x1554286852106ce 0x54c22e40ef8762 0x40e14a82da8203)) (q (w 0x382084c41d08b9 0x51c02e40e1867e 0x1761d881b1036e 0x1172088c16b08b9) (w 0x65c22e411582de 0x4be0b4845c824f 0x1172098c39108b9 0x1cc22e407180e2)))) (q (q (q (w 0x4e61c9845c80e7 0x11720a3c19f08b9 0x53c22e4153832a 0x5460a8845c829f) (w 0x117205ec0bd08b9 0x63c22e40c38186 0x59e230845c82b7 0x11720b4c51508b9)) (q (w 0x62c22e416b889a 0x5c6293845c82df 0x11720bdc4bb08b9 0x12dc22e417f8a5a) (w 0x63e2b4845c8317 0x11720cac51708b9 0x63422e419789e6 0x66e27a845c831b))) (q (q (w 0x11720c1c18308b9 0x22c22e40bb8176 0x1560ac80548117 0x11720acc3d708b9) (w 0x14c22e40318062 0x3b603d80ec80a7 0x156233814500a9 0x4c405e816905d9)) (q (w 0x9640da832903c6 0x5a6153800b09ba 0xf4c24f822104fd 0x1940b4419d8762) (w 0x1541f28147029a 0xa9c23f405588fe 0x67e1f5848e82d3 0x1a401f80170865))))) (q (q (q (q (w 0x3b41208005002f 0xc6403284d904b2 0xffc0cf805508ae 0xf1c26e810d038e) (w 0x72423f83b102d2 0x1dc04a406988ce 0x9c411f84d880ef 0xb820d0c10d0762)) (q (w 0xcf4007804d087a 0x89408d841e801f 0x5e4065800f04b2 0xcf40d081d9034e) (w 0x1a41e9849f06ae 0x13740cf83190656 0x119c1d88169078e 0x3e02a845708fe))) (q (q (w 0x3e00783e50299 0x11fa026c05904ad 0x4cc056405580da 0x61c0c0811108ae) (w 0x9d4098819703c2 0x96c091814f0176 0x123428982b1025a 0x56c0a681d1032a)) (q (w 0x15409183530156 0x6d40264069801e 0x1604098801f02ce 0x1540a7812300d2) (w 0x3e0cf800f08fe 0x15b200fc09b012d 0x71c0a2817d0952 0x13605880af0996)))) (q (q (q (w 0x15cc0d2811f020d 0x14842b5855906ba 0x1561d8820d0a1a 0x1a61de8151070d) (w 0x156a04dc39d0a55 0x452056c0cd01ce 0x452057c37306fa 0xda41e240b18286)) (q (w 0xe601b80388197 0x2b603f83170159 0x1e2044c08902e1 0x12c203cc11700b6) (w 0x72a073c2b90676 0x90c20d826d00fe 0x87a00ac445002a 0x27604e8341057e))) (q (q (w 0x138a083c55708a9 0x1192088c1c90382 0x2f422a4117853a 0x3ee07d8454817b) (w 0x1262027c4f1009d 0x4ce1f4811b87be 0x1152081c1cf0205 0x4e40184147828e)) (q (w 0x5361be81848063 0x272071c33f01c5 0x4ec22a409d83e2 0x4de09b84548277) (w 0x115209fc13f08a9 0xc9422a41418282 0x5a618f845482cf 0x11520b8c32108a9)))))) (q (q (q (q (q (w 0x54c22a41798332 0x36606c845482a7 0x115206dc0db08a9 0x2fc22a40df81be) (w 0x3ce0798454817f 0x115206ec0dd08a9 0x3d422a40f781ee 0x3e607c845481eb)) (q (w 0xbaa0b7c0bb02dd 0x3e20c0c131017a 0x37c18540f98282 0x6560b38180830b) (w 0x104a0c2c3a30309 0x87400a4197851a 0x152c273824f01e2 0xec415c85610492))) (q (q (w 0x254008815e802b 0x55c006406780ce 0x3e200dc01b01e6 0x79c17440f182f2) (w 0xdc21840f38662 0x6140eb817903fa 0x13b417984e8806f 0x3da07cc36b00fe)) (q (w 0xac04a4199817e 0x2fc25940298052 0x222015c16905c6 0x86c0fa408983a6) (w 0x153c29b40bf80f6 0x9e4019809e8343 0x69e0db845a834b 0x6b6137821b04d9)))) (q (q (q (w 0x26e0ff809b04a1 0x36e0b880db0279 0xe1411480390135 0x77c13d811304f2) (w 0x23c1c0839f05a6 0xa2423181790322 0x4c23a4039874e 0xe623883e50072)) (q (w 0xe404dc4ad08e5 0x12b4007403988e2 0x69c0dd84168227 0xa8a09ec363024a) (w 0x150409741af814a 0xb9c17580210426 0xb8c0b480bd0262 0xe40368021828e))) (q (q (w 0x264240412f87c6 0xe2097c3e5025e 0x150201cc12f0042 0xf8c01c412f8426) (w 0x3f409a80ea8073 0x3a409240eb87b2 0x1a6034810481fb 0xa64067803d0039)) (q (w 0x106402f829105de 0x8cc13383cb004a 0xc6416d82df046a 0x48c0bf401d853a) (w 0x30200ec01d08d6 0x9420c825300be 0xb6c16f8217046a 0x1b4052829d003a))))) (q (q (q (q (w 0x94c231401d8072 0x1064012805f05de 0x9d416f8233046a 0x7414e803900da) (w 0x82c234401d814a 0x33411d84d8804b 0xe740368495004a 0x7600e80390632)) (q (w 0xbb40618289016d 0xca40f182e30262 0x194153840f04b2 0xb4c03683a7003a) (w 0x5441df401d87ca 0x7600e8478804b 0x122c0ad807509f9 0x740368467095a))) (q (q (w 0x12b42458013095a 0x11c400e8113003a 0x4341e1401d87c6 0x1dc1d74039878e) (w 0x1de1f2829280bf 0x4fc05483ef0205 0xb7c22882330522 0x141415282a3014e)) (q (w 0x11e423a81d5014a 0x99c03b814707ca 0x39203bc3e30796 0x22c03440a7871e) (w 0x11c25c820905c6 0xa0404f81ab0066 0xce09c8247073a 0xc3407584050169)))) (q (q (q (w 0xcc03a80930172 0xa44054828b0206 0x111c0df8233009e 0x754152824d0a0a) (w 0x741e582a304a6 0x1dc13384790a46 0xf8c1498463014a 0x48c0ac80888067)) (q (w 0xa4c00e8033029e 0xf84291403388ea 0x11da023c03300ee 0x98408782c902aa) (w 0x118c18081390316 0xa0c12381dd00ee 0x9dc0f7816500ea 0x11c00e8033073a))) (q (q (w 0xb4c019801d0312 0xf3c1e6835e8067 0x6c07b4047838a 0x5e40a080f100ae) (w 0x5a4173401b85c6 0x234015800c809f 0x232034c2470742 0x4ac0cc40778742)) (q (w 0x55c18381f9001a 0xb8c06f818500ae 0x11f202bc169074a 0x22623d83df02c6) (w 0x312045c3e908f5 0x7d2044c47b0112 0xbc07d407b80f6 0xd3c01b402f81ee))))))))) (q (q (q (q (q (q (q (w 0x37c24d830701fe 0xde17181690746 0x23619e82bf0a19 0xaf424f816d0825) (w 0xb8c1c7804e8127 0x27e09480d2809f 0xb9c05ac13b066d 0xae410c40b781f6)) (q (w 0xcf415d83d08173 0xdc0bc80568183 0x31c294814c806f 0x23c02581870562) (w 0x12e19d81d10322 0x15e09a856f03b5 0x1a2047c2cd0399 0x9fa034c553059a))) (q (q (w 0x104c286811f0af2 0xcac14d819d01c6 0x18c0488173034e 0x69c02f40918762) (w 0x102c06b83f280bf 0xa3409084128187 0x572067c1a70a7a 0x1dc00640cb8196)) (q (w 0x37c0b8801a80ef 0x1a614180688037 0x32e0dd810b0195 0x252069c10708c5) (w 0x52400080110106 0x18c0b0815d0166 0xc04180668023 0x6e00d84628007)))) (q (q (q (w 0x113a019c03308f9 0x20e03f84e901fa 0x11ca04ac1a7032d 0x7424440338066) (w 0x246180809081af 0x125424681890905 0x8541a880d308c6 0x143404a827f0232)) (q (w 0xd54195829b0a42 0xc04048856b097a 0x32c1e5806d037a 0x2641a980890066) (w 0xff4203801080db 0x4619784410886 0xc04239801b08ed 0x11c200dc06d08f2))) (q (q (w 0x11dc23a847300d2 0x6e00d806b0132 0x5dc17e822703e9 0x4440008067084a) (w 0x60a280d1027a 0x100413580030165 0xdb4210842702be 0x89c014851d03ea)) (q (w 0x32c00080cf012a 0x224189833b0a7a 0x42000c0890066 0x99425e856b0552) (w 0xcc00080cb037a 0x600d80630112 0xd4c23b803708c5 0x11f2001c0d50796))))) (q (q (q (q (w 0x6e23a801187ca 0x64c23a40038006 0x403180030053 0x19c04f40038132) (w 0x3e42ae81c1038e 0xec40a2853b00fe 0xdb4033857a806f 0x88c067851d04d2)) (q (w 0x80402e84030a02 0x6c410681f3085a 0x14f41db833b0a26 0x22404e83b10626) (w 0x9b201bc029006e 0xaa41bd81ad0586 0x5cc0a1836f0536 0x11f42318179055e))) (q (q (w 0x400180370602 0xd8c23140018132 0x11cc03181bd0312 0x17c074804c8007) (w 0x89419e82c0806f 0xffc24f85210856 0x8340f6404d8826 0x4d419f84370a1a)) (q (w 0xec40148319009a 0xa604481a70196 0x1bc254803709f1 0x1ac014806b0196) (w 0x416b800308e2 0xfc06140038526 0x14f42148129000a 0x2541ff8223075e)))) (q (q (q (w 0x6c42bb81a70632 0xb12002c0890762 0x38415f8041041a 0x140b68057067e) (w 0x6c418c81a70126 0xb5c04183b10112 0x4001819300c6 0x614980110526)) (q (w 0x65425c8105004a 0xb8c02982d101b6 0xe00081310742 0x2dc0c180450019) (w 0xac0c082130a82 0xe841718169009e 0x40a380bd0262 0x7ac0a58076800b))) (q (q (w 0x1cc0534025848e 0xae19d80ee8053 0x5a4027812f05d5 0xde00080bd0262) (w 0x63c07a813704b5 0x429a802d006a 0x8c40548018805b 0x3ec06c824d0086)) (q (w 0x5040c680f7005e 0x2f40b380f3028e 0x11cc23a80030002 0x952001c47902ea) (w 0xec423a80550182 0xcec28981c70392 0x1423b40198a7a 0xc1a9801908e6)))))) (q (q (q (q (q (w 0x60401880248033 0x11cc23b82e3006e 0x2f400c83110626 0xcc000800306a6) (w 0x40403881148007 0x1fc05c80148033 0xf8c23e402588ea 0xc012802f88f2)) (q (w 0x5f402c80b0804b 0x3dc01d80c7089e 0x4c40b3814101f6 0x40a3807f017a) (w 0x16c013822e8063 0x6bc2538061012e 0xc013c07f014a 0x2ba001c475004a))) (q (q (w 0x9600081a30316 0x34014c0010051 0xb340168025010e 0x51c0cf82470506) (w 0x960008003017a 0x96012803108f1 0xb340d2802d0a3d 0x11dc29e81c50156)) (q (w 0xa0c0148147000a 0x2f42398033048e 0xaa002c00106a6 0x2d40f0402b8626) (w 0xdc0c08213038a 0xb8c0b4804f0672 0x51c055802b08ee 0x40028353017a)))) (q (q (q (w 0x11ec00180250022 0x1600080188007 0x2041bc81ad03ed 0x1fc21183f3048a) (w 0x6610783f08023 0x93414b84dd0072 0x961d884df054a 0x94015c3eb08e9)) (q (w 0x322012c4790066 0x9623c802507d6 0xb61418029011d 0xe40dc854504e1) (w 0xa8c152829709ba 0xc601283b109be 0xbe40d2836d0421 0xb340558035838a))) (q (q (w 0x11dc066853d0676 0xc6401884750506 0x108403d4037804a 0x89c1b683f702fa) (w 0x15417e82f9065a 0x14f419d81c70392 0xe618c848d019a 0x14f419d82cd0069)) (q (w 0x11d41418477019a 0xe401b80a1014a 0x9601980250632 0x97c0cd81a90019) (w 0xa0c1648029021e 0x91c1d0803108ea 0x11d2018c001004a 0x11cc01880a5005a))))) (q (q (q (q (w 0x960198003004a 0x7e03f801f089d 0x2b423c80150055 0xcac15484dc802b) (w 0xfc008842d0057 0x1fc204801f007a 0x940018015011a 0x92008c02f0007)) (q (w 0xc00d8011004e 0x22001c46308f6 0x6bc223807d023a 0x8a004c0a50a0a) (w 0x4c4002800d01ba 0x2f40a7815302b2 0xd4c14f40058002 0xcc091804a8023))) (q (q (w 0x11e413a847308ee 0x5600180010022 0x4423c80090009 0x7e00883ec8013) (w 0x4b2011c3cb0006 0x8e4023825b0b02 0x10d405580790146 0x10b410082b102b2)) (q (w 0x14f428981230822 0xac0118477076e 0x140a78275011a 0x5400884790012) (w 0x2400d80010006 0x1428780150006 0x11ec000800304ea 0x68428f80488007)))) (q (q (q (w 0x261f38002800b 0x11e41ef800508f9 0xa14123800708ee 0xc14280290732) (w 0x11f2002c4730012 0x1403f83df0172 0xc00384770006 0x140628002800b)) (q (w 0x5ec006400588c6 0xe6c05d816f010a 0xc093814f02b2 0x62001c001000a) (w 0x137c16d82df056a 0x260018470800b 0x294002400d8026 0xec425e84dd021a))) (q (q (w 0x742378353022e 0xfb2002c003001a 0x14001801d05ae 0x11e41f3800588f6) (w 0xaec15a822a801b 0x2940e381c905b6 0xec414e833b07a6 0x14400384770012)) (q (w 0x16231800d000a 0x422006c001029d 0x40b540118002 0x5600082748027) (w 0x51a00cc0010415 0x40b7401b8002 0x600080208047 0xfac010c00508e9))))))) (q (q (q (q (w 0x6d426b402588f2 0x6d427b8436804f 0x2ac032800b03da 0x83428680550036) (w 0x14004833b0762 0xd4c1fd82670042 0x82005c477004a 0xc000800b0116)) (q (w 0x11ea000c02506a6 0xcf40f64007800e 0x792005c521093e 0x2c1ee8259002e) (w 0x194153802b01da 0x99c002800308e2 0x2e01280010632 0x127200bc3e9090d))) (q (q (w 0x2fc17e401b87d2 0x109c19d83650ab6 0x71c13381bf0446 0xec406683d30392) (w 0x418a833b054e 0x840058017004a 0x1c00d40018006 0x600580210002)) (q (w 0x6000809b0011 0xca003c0d7090d 0x1c256847b0002 0x46a003c0030002) (w 0xfa400280070002 0x11fa000c463000e 0x1600080030032 0xc00c800f003d)))) (q (q (q (w 0x5d40098490800f 0x74003400b8002 0x1e00080030016 0x1e00384ad0011) (w 0x160400883b1004d 0x1c1cd8023000a 0xf7c24940058002 0x40068005059e)) (q (w 0x128424b4005800e 0x1d41f38003090a 0x1c1cd8023000a 0x39c24040098002) (w 0x8c03a80150906 0x1c00080090736 0x1425680050006 0x1302000c00707d2))) (w 0x140038133047a 0x10006 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2613987 : (runProg 5 (evenMask 217) (s2613987,get4 s2613987 0) p2613987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  intro h12 h15 h28 h36 h44 h58 h59 h62 h64 h76 h78 h79 h96 h100 h114 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u14 := (R (R (R Z3949 u36 36) u78 78) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613987 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3489,(R u1 Z3 1)⟩,⟨Z528,Z2222,Z4115,Z528⟩,⟨(R u85 Z1062 85),Z2636,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1372,(R u121 Z2941 121),Z1372,Z1372⟩⟩,⟨⟨(R u65 Z70 65),(R u37 Z1972 37),Z3644,(R u65 Z70 65)⟩,⟨Z777,(R u62 Z2343 62),Z777,Z777⟩,⟨(R u21 Z1140 21),Z2680,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u96 Z1433 96),(R u121 Z3039 121),(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨(R u12 Z158 12),(R u57 Z2074 57),Z3810,(R u12 Z158 12)⟩,⟨(R u114 Z927 114),(R Z2404 u15 15),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R u96 Z1226 96),Z2823,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u96 Z1527 96),(R (R Z3155 u117 117) u126 126),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z2166,Z4049,(R u14 (R u12 Z470 12) 14)⟩,⟨Z980,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z980,Z980⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u128 Z2887 128),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R u96 Z1653 96),(R u128 Z3298 128),(R u96 Z1653 96),(R u96 Z1653 96)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3500,(R u65 Z21 65)⟩,⟨Z554,(R (R Z2275 u76 76) u100 100),Z4123,Z554⟩,⟨(R u21 Z1081 21),Z2643,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1389,(R u121 (R u114 Z2974 114) 121),Z1389,Z1389⟩⟩,⟨⟨(R u1 Z92 1),(R u101 Z1996 101),Z3661,(R u1 Z92 1)⟩,⟨(R u96 (R u79 Z811 79) 96),(R u62 (R u14 Z2349 14) 62),(R u96 (R u79 Z811 79) 96),(R u96 (R u79 Z811 79) 96)⟩,⟨(R Z1154 u151 151),Z2753,(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R u85 Z1475 85),(R u128 Z3090 128),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z403,(R u121 Z2096 121),Z3825,Z403⟩,⟨Z941,Z2413,Z941,Z941⟩,⟨(R u57 Z1245 57),Z2838,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1571,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z1571,Z1571⟩⟩,⟨⟨(R u12 Z474 12),Z2188,Z4056,(R u12 Z474 12)⟩,⟨Z992,(R u114 Z2590 114),Z992,Z992⟩,⟨Z1335,(R u57 Z2925 57),Z1335,Z1335⟩,⟨(R u114 Z1757 114),(R u128 (R u96 Z3309 96) 128),(R u114 Z1757 114),(R u114 Z1757 114)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 Z1936 101),Z3522,(R u1 Z38 1)⟩,⟨Z558,(R u101 Z2304 101),Z4130,Z558⟩,⟨(R u85 Z1106 85),Z2647,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1393,(R u121 (R u114 Z2981 114) 121),Z1393,Z1393⟩⟩,⟨⟨(R u65 Z118 65),Z2011,Z3670,(R u65 Z118 65)⟩,⟨Z897,Z2382,Z897,Z897⟩,⟨(R u85 Z1170 85),(R u114 Z2791 114),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u85 Z1493 85),(R u62 (R u57 Z3106 57) 62),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u65 Z441 65),(R Z2112 u97 97),(R (R Z3906 u36 36) u100 100),(R u65 Z441 65)⟩,⟨Z954,(R u79 Z2426 79),Z954,Z954⟩,⟨(R u121 Z1268 121),(R Z2856 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩⟩,⟨⟨Z495,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z4103 u36 36) u100 100),Z495⟩,⟨(R (R Z1015 u28 28) u148 148),Z2604,(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1339,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1339,Z1339⟩,⟨Z1782,Z3318,Z1782,Z1782⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u37 Z1961 37),Z3610,(R u65 Z62 65)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u62 Z2335 62),Z4140,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z1129,Z2665,Z1129,Z1129⟩,⟨(R u96 Z1425 96),(R u121 Z3028 121),(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨(R u65 Z130 65),(R Z2033 u36 36),Z3755,(R u65 Z130 65)⟩,⟨(R u114 Z922 114),Z2388,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1218,Z2806,Z1218,Z1218⟩,⟨(R u62 (R u14 Z1510 14) 62),(R u57 Z3118 57),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩⟩,⟨⟨Z459,(R (R (R Z2143 u44 44) u58 58) u170 170),Z4027,Z459⟩,⟨Z968,(R (R (R Z2456 u44 44) u64 64) u176 176),Z968,Z968⟩,⟨Z1288,Z2875,Z1288,Z1288⟩,⟨Z1592,(R u128 Z3246 128),Z1592,Z1592⟩⟩,⟨⟨(R u12 Z516 12),Z2218,(R (R Z4110 u36 36) u100 100),(R u12 Z516 12)⟩,⟨Z1040,(R (R Z2616 u59 59) u179 179),Z1040,Z1040⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2936 121),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨Z1808,Z3327,Z1808,Z1808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u101 Z1889 101),Z3491,(R u1 Z5 1)⟩,⟨(R Z538 u15 15),Z2250,Z4117,(R Z538 u15 15)⟩,⟨(R u85 Z1066 85),Z2639,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1375,(R u121 Z2943 121),Z1375,Z1375⟩⟩,⟨⟨(R u65 Z71 65),(R u37 Z1974 37),Z3645,(R u65 Z71 65)⟩,⟨(R u14 (R u12 Z788 12) 14),(R u14 Z2344 14),(R u14 (R u12 Z788 12) 14),(R u14 (R u12 Z788 12) 14)⟩,⟨(R u21 Z1141 21),Z2682,(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨Z1435,(R u121 Z3040 121),Z1435,Z1435⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u57 Z2076 57),Z3817,(R (R Z189 u76 76) u100 100)⟩,⟨(R u114 Z929 114),(R Z2406 u15 15),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨Z1235,Z2824,Z1235,Z1235⟩,⟨(R u96 Z1537 96),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u96 Z1537 96),(R u96 Z1537 96)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z2167,(R (R Z4053 u36 36) u100 100),(R u14 (R u12 Z471 12) 14)⟩,⟨Z982,(R u121 (R u114 Z2516 114) 121),Z982,Z982⟩,⟨Z1319,(R u128 Z2900 128),Z1319,Z1319⟩,⟨Z1712,(R u128 (R u96 Z3299 96) 128),Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u37 Z1906 37),Z3501,(R u65 Z25 65)⟩,⟨(R u79 Z555 79),Z2276,Z4124,(R u79 Z555 79)⟩,⟨(R u21 Z1083 21),Z2644,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1390,(R u121 Z2975 121),Z1390,Z1390⟩⟩,⟨⟨(R u1 Z103 1),(R u101 Z1997 101),Z3663,(R u1 Z103 1)⟩,⟨(R u96 (R u79 Z813 79) 96),Z2356,(R u96 (R u79 Z813 79) 96),(R u96 (R u79 Z813 79) 96)⟩,⟨(R u85 Z1159 85),(R u62 Z2767 62),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u85 Z1482 85),(R u128 Z3095 128),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨Z404,(R u121 Z2100 121),Z3854,Z404⟩,⟨Z944,Z2414,Z944,Z944⟩,⟨(R u57 Z1248 57),Z2839,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z1574 u15 15) u32 32),Z3211,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩⟩,⟨⟨(R u12 Z475 12),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4058,(R u12 Z475 12)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u114 Z2591 114),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨Z1336,(R u57 Z2926 57),Z1336,Z1336⟩,⟨(R u114 Z1758 114),(R u128 (R u96 Z3310 96) 128),(R u114 Z1758 114),(R u114 Z1758 114)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 Z1937 101),Z3524,(R u1 Z39 1)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u101 Z2320 101),Z4132,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1107 85),Z2652,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u96 Z1421 96),(R u121 Z2982 121),(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨(R u65 Z127 65),Z2019,Z3689,(R u65 Z127 65)⟩,⟨(R (R Z906 u17 17) u50 50),Z2383,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1182,(R u114 Z2792 114),Z1182,Z1182⟩,⟨Z1496,(R u62 (R u57 Z3111 57) 62),Z1496,Z1496⟩⟩,⟨⟨(R u65 Z447 65),Z2117,Z3914,(R u65 Z447 65)⟩,⟨Z956,(R u79 Z2427 79),Z956,Z956⟩,⟨(R u121 Z1271 121),Z2859,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u96 Z1586 96),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u96 Z1586 96),(R u96 Z1586 96)⟩⟩,⟨⟨Z505,Z2198,(R (R Z4104 u36 36) u100 100),Z505⟩,⟨Z1029,Z2610,Z1029,Z1029⟩,⟨Z1340,(R u121 Z2930 121),Z1340,Z1340⟩,⟨Z1785,Z3321,Z1785,Z1785⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u37 Z1969 37),Z3612,(R u65 Z64 65)⟩,⟨(R u14 Z683 14),(R u62 (R u14 Z2339 14) 62),Z4150,(R u14 Z683 14)⟩,⟨(R u21 Z1130 21),(R u114 Z2674 114),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u96 Z1427 96),(R u121 Z3029 121),(R u96 Z1427 96),(R u96 Z1427 96)⟩⟩,⟨⟨Z141,Z2064,Z3756,Z141⟩,⟨Z923,Z2390,Z923,Z923⟩,⟨(R u96 Z1219 96),Z2811,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u62 Z1518 62),(R u121 Z3143 121),(R u62 Z1518 62),(R u62 Z1518 62)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z2152,Z4030,(R u14 (R u12 Z460 12) 14)⟩,⟨Z969,(R (R (R Z2458 u44 44) u64 64) u176 176),Z969,Z969⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2880 u64 64) u184 184),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u79 Z1596 79),Z3252,(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩,⟨⟨(R u12 Z520 12),Z2219,(R (R Z4111 u36 36) u100 100),(R u12 Z520 12)⟩,⟨Z1041,(R (R Z2618 u59 59) u179 179),Z1041,Z1041⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2937 121),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨Z1811,Z3328,Z1811,Z1811⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u101 Z1891 101),Z3495,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u79 Z550 79),Z2252,Z4120,(R u79 Z550 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2641,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1381,(R u121 Z2944 121),Z1381,Z1381⟩⟩,⟨⟨(R u1 Z90 1),(R Z1983 u167 167),Z3649,(R u1 Z90 1)⟩,⟨(R u14 (R u12 Z790 12) 14),(R u62 (R u14 Z2345 14) 62),(R u14 (R u12 Z790 12) 14),(R u14 (R u12 Z790 12) 14)⟩,⟨(R u21 Z1143 21),(R u114 Z2686 114),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R u21 Z1449 21),(R u121 Z3041 121),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u57 Z2080 57),Z3820,(R (R Z298 u69 69) u78 78)⟩,⟨(R Z930 u81 81),(R Z2408 u15 15),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u57 Z1239 57),(R Z2829 u53 53),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1553,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z1553,Z1553⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z2168,Z4054,(R u14 (R u12 Z472 12) 14)⟩,⟨(R Z983 u81 81),(R u114 Z2588 114),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1325,(R u57 Z2923 57),Z1325,Z1325⟩,⟨(R (R (R Z1735 u33 33) u36 36) u50 50),(R u128 (R u96 Z3300 96) 128),(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R (R Z1735 u33 33) u36 36) u50 50)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u37 Z1907 37),Z3519,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u79 Z556 79),(R u37 Z2278 37),Z4126,(R u79 Z556 79)⟩,⟨(R u21 Z1085 21),Z2645,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1391,(R u121 Z2976 121),Z1391,Z1391⟩⟩,⟨⟨(R u65 Z116 65),(R u101 Z1998 101),Z3665,(R u65 Z116 65)⟩,⟨Z883,Z2366,Z883,Z883⟩,⟨(R u85 Z1167 85),(R u62 Z2768 62),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u85 Z1488 85),Z3102,(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨(R u1 Z408 1),(R u121 Z2102 121),Z3866,(R u1 Z408 1)⟩,⟨Z945,(R u79 Z2415 79),Z945,Z945⟩,⟨(R u57 Z1251 57),Z2849,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z1577 u15 15) u32 32),Z3225,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩⟩,⟨⟨(R u14 Z478 14),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4062,(R u14 Z478 14)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u114 Z2592 114),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1337,(R u57 Z2927 57),Z1337,Z1337⟩,⟨(R (R Z1760 u97 97) u100 100),(R u128 (R Z3311 u126 126) 128),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1958,Z3525,(R u1 Z43 1)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u62 Z2332 62),Z4134,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1109 85),Z2654,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1422,(R u121 Z3026 121),Z1422,Z1422⟩⟩,⟨⟨(R u65 Z128 65),Z2025,Z3690,(R u65 Z128 65)⟩,⟨(R (R Z908 u17 17) u50 50),Z2385,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1189,(R u114 Z2798 114),Z1189,Z1189⟩,⟨Z1500,(R u62 (R u57 Z3112 57) 62),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z4022 u36 36) u100 100),(R u65 Z450 65)⟩,⟨(R Z959 u17 17),(R u79 Z2428 79),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u121 Z1274 121),Z2860,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩⟩,⟨⟨Z512,Z2205,(R (R Z4105 u36 36) u100 100),Z512⟩,⟨Z1036,Z2613,Z1036,Z1036⟩,⟨Z1341,(R u121 Z2932 121),Z1341,Z1341⟩,⟨(R (R Z1787 u33 33) u36 36),Z3322,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u37 Z1970 37),Z3613,(R u65 Z65 65)⟩,⟨(R u14 Z684 14),(R u62 Z2341 62),Z4151,(R u14 Z684 14)⟩,⟨(R u21 Z1131 21),(R u114 Z2675 114),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1429,(R u121 Z3037 121),Z1429,Z1429⟩⟩,⟨⟨(R u12 Z149 12),(R u57 Z2067 57),Z3773,(R u12 Z149 12)⟩,⟨(R u114 Z924 114),Z2394,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1221,Z2814,Z1221,Z1221⟩,⟨(R u62 (R u14 Z1519 14) 62),(R u121 Z3144 121),(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩⟩,⟨⟨(R u12 Z462 12),Z2158,(R (R Z4038 u36 36) u100 100),(R u12 Z462 12)⟩,⟨Z970,(R (R (R Z2460 u44 44) u64 64) u176 176),Z970,Z970⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2881 u64 64) u184 184),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨Z1597,Z3263,Z1597,Z1597⟩⟩,⟨⟨(R u12 Z521 12),Z2220,(R (R Z4113 u36 36) u100 100),(R u12 Z521 12)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2619 u59 59) u179 179),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2938 121),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R (R Z1813 u97 97) u100 100),Z3422,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1895 101),Z3496,(R u65 Z19 65)⟩,⟨(R u79 Z551 79),(R (R Z2271 u76 76) u100 100),Z4121,(R u79 Z551 79)⟩,⟨(R u21 Z1078 21),Z2642,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1388,(R u121 Z2945 121),Z1388,Z1388⟩⟩,⟨⟨(R u1 Z91 1),(R u101 Z1995 101),Z3651,(R u1 Z91 1)⟩,⟨(R u12 Z795 12),(R u62 (R u14 Z2348 14) 62),(R u12 Z795 12),(R u12 Z795 12)⟩,⟨(R u21 Z1144 21),(R u114 Z2688 114),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u21 Z1452 21),Z3052,(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨(R u79 Z334 79),(R u121 Z2093 121),Z3823,(R u79 Z334 79)⟩,⟨Z936,Z2409,Z936,Z936⟩,⟨(R u57 Z1242 57),Z2837,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1566,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z1566,Z1566⟩⟩,⟨⟨(R u12 Z473 12),Z2170,Z4055,(R u12 Z473 12)⟩,⟨(R Z988 u81 81),(R u114 Z2589 114),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1328,(R u57 Z2924 57),Z1328,Z1328⟩,⟨(R u114 Z1755 114),(R u128 (R u96 Z3308 96) 128),(R u114 Z1755 114),(R u114 Z1755 114)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u37 Z1908 37),Z3521,(R u1 Z37 1)⟩,⟨(R u79 Z557 79),(R u37 Z2287 37),Z4129,(R u79 Z557 79)⟩,⟨(R u85 Z1104 85),Z2646,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1392,(R u121 (R u114 Z2980 114) 121),Z1392,Z1392⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z2000 101),Z3668,(R u65 Z117 65)⟩,⟨Z894,(R (R Z2379 u78 78) u126 126),Z894,Z894⟩,⟨(R u85 Z1168 85),(R (R Z2776 u50 50) u53 53),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u85 Z1490 85),Z3105,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u65 Z434 65),(R u121 Z2106 121),Z3868,(R u65 Z434 65)⟩,⟨Z946,(R u79 Z2421 79),Z946,Z946⟩,⟨(R u121 Z1265 121),Z2851,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u96 Z1584 96),Z3231,(R u96 Z1584 96),(R u96 Z1584 96)⟩⟩,⟨⟨Z479,(R (R (R Z2194 u44 44) u59 59) u171 171),Z4064,Z479⟩,⟨(R (R Z1014 u28 28) u148 148),(R u114 Z2593 114),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1338,(R u57 Z2928 57),Z1338,Z1338⟩,⟨Z1765,Z3317,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z1960 37),Z3608,(R u1 Z45 1)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u14 Z2333 14),Z4137,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1111 85),Z2656,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1424,(R u121 Z3027 121),Z1424,Z1424⟩⟩,⟨⟨(R u65 Z129 65),Z2031,Z3752,(R u65 Z129 65)⟩,⟨Z920,Z2387,Z920,Z920⟩,⟨(R u96 Z1213 96),(R (R Z2803 u117 117) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u62 Z1507 62),(R u57 Z3117 57),(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩,⟨⟨Z455,(R (R (R Z2140 u44 44) u58 58) u170 170),Z4024,Z455⟩,⟨(R Z962 u17 17),Z2435,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u121 Z1277 121),Z2863,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u79 Z1591 79),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩,⟨⟨(R u12 Z515 12),Z2217,(R (R Z4107 u36 36) u100 100),(R u12 Z515 12)⟩,⟨Z1037,(R (R Z2615 u59 59) u179 179),Z1037,Z1037⟩,⟨Z1358,(R u121 Z2934 121),Z1358,Z1358⟩,⟨(R (R Z1788 u33 33) u36 36),Z3325,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u37 Z1971 37),Z3632,(R u65 Z69 65)⟩,⟨(R u79 Z775 79),(R u14 Z2342 14),(R u79 Z775 79),(R u79 Z775 79)⟩,⟨(R u21 Z1133 21),(R u114 Z2677 114),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u96 Z1431 96),(R u121 Z3038 121),(R u96 Z1431 96),(R u96 Z1431 96)⟩⟩,⟨⟨(R u12 Z155 12),(R u57 Z2070 57),Z3774,(R u12 Z155 12)⟩,⟨(R u114 Z925 114),Z2399,(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R u96 Z1225 96),Z2815,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R u121 Z3150 121),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩⟩,⟨⟨(R u12 Z463 12),Z2164,Z4040,(R u12 Z463 12)⟩,⟨Z971,(R (R (R Z2461 u44 44) u64 64) u176 176),Z971,Z971⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2884 u64 64) u184 184),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u79 Z1598 79),(R u128 (R u96 Z3297 96) 128),(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩,⟨⟨(R u12 Z522 12),Z2221,Z4114,(R u12 Z522 12)⟩,⟨(R u85 Z1060 85),Z2630,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2940 121),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨(R (R Z1814 u97 97) u100 100),Z3430,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2613987 ok2613987)
