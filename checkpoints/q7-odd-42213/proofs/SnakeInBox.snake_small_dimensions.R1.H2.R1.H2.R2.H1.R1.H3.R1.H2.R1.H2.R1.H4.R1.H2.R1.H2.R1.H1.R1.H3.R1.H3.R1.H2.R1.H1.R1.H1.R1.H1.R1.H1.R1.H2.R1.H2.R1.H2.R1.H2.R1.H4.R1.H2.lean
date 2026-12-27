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
private def s2613987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643981340) (lf 57349) (lf 57349)) (lf 1433773) (lf 15906513101) (lf 69826572574767)) (node (node (lf 92368171745412) (lf 14227767363) (lf 92368171745412) (lf 92368171745412)) (lf 8855234388183685070992) (lf 50583239802900) (lf 16712130775)) (node (lf 47832446984199) (lf 16711622837) (lf 6241869853) (lf 3318163)) (node (lf 99517413531813) (lf 1630403) (lf 1892455) (lf 3342667))) (node (node (node (lf 1409359877) (lf 15033720928) (lf 1409359877) (lf 1409359877)) (lf 7315365933) (lf 7449862223) (lf 9372022478413690945710)) (node (node (lf 2951695233922430500872) (lf 17047249022) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 29140480991253) (lf 52232641372183) (lf 2056315)) (node (lf 1476558856) (lf 12550824091) (lf 69825498701915) (lf 3293473)) (node (lf 56627600613383) (lf 6912925767) (lf 9076870068535266394278) (lf 3162467))) (node (node (node (lf 1105927) (lf 116559507521576) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 7583965261) (lf 8892402629997261095088)) (node (node (lf 12013723795) (lf 126458870415456) (lf 12013723795) (lf 12013723795)) (lf 9002857885867424759956) (lf 9076798001593970114710) (lf 7248511036)) (node (lf 51131384569877) (lf 69823216705591) (lf 14967070935) (lf 3260715)) (node (lf 6715398561535624495238) (lf 57179973926980) (lf 16175145191) (lf 3219847))) (node (node (node (lf 1122313) (lf 12080472116) (lf 1122313) (lf 1122313)) (lf 26941055115281) (lf 5839167571) (lf 2023603)) (node (node (lf 5704687637) (lf 17047576702) (lf 5704687637) (lf 5704687637)) (lf 100617327796375) (lf 4501428942933745877018) (lf 2089209)) (node (lf 15100813457) (lf 17114325167) (lf 15101305041) (lf 3277119)) (node (lf 128104984289445) (lf 1925325) (lf 1925347) (lf 136349106503696)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080021539) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433763) (lf 13758931085) (lf 110621361578709332567638062)) (node (node (lf 112161729912964) (lf 15033172035) (lf 112161729912964) (lf 112161729912964)) (lf 3557187603) (lf 121510599237829) (lf 17114783927)) (node (lf 118209782145171) (lf 1531963) (lf 6510321741) (lf 3277077)) (node (lf 12148088997) (lf 5704884293) (lf 56631493189671) (lf 3277139))) (node (node (node (lf 4630683653) (lf 1335403) (lf 4630683653) (lf 4630683653)) (lf 12684992677) (lf 14966972615) (lf 62129856716849)) (node (node (lf 7674638256168252850312) (lf 14227955796) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 29140413874196) (lf 51682885550102) (lf 8523833435)) (node (lf 1270046982634954770) (lf 33539064504349) (lf 69825364451415) (lf 3227941)) (node (lf 88858040197222780681601030) (lf 56630687883271) (lf 9076870067985174806694) (lf 3342691))) (node (node (node (lf 2617434119) (lf 11275165736) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 6510223377) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 136354475212896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499191) (lf 136904298930389) (lf 69826438225983)) (node (lf 999903581619568782) (lf 12819325111) (lf 17114587343) (lf 3211569)) (node (lf 26940786663461) (lf 57179973910536) (lf 136904835915945) (lf 92368640737296))) (node (node (node (lf 2751537159) (lf 139650057355316) (lf 2751537159) (lf 2751537159)) (lf 11216124826914795126800) (lf 5839151123) (lf 1859795)) (node (lf 83418980840616371454885892) (lf 9076653869361651925158) (lf 14832853147) (lf 16712081633)) (node (lf 417827) (lf 12685090993) (lf 13060772241828601151522) (lf 3178821)) (node (lf 6789194545579406164104) (lf 1794243) (lf 7584194605) (lf 11274616860)))) (node (node (node (node (lf 1597573) (lf 1597475) (lf 1597573) (lf 1597573)) (lf 1925307) (lf 8707854109071898083468) (lf 132507192058031)) (node (node (lf 11745239183) (lf 1925187) (lf 11745239183) (lf 11745239183)) (lf 12282405043) (lf 8117540287063797563540) (lf 2039929)) (node (lf 118209782145159) (lf 4228341811) (lf 6241820701) (lf 3293463)) (node (lf 12148056197) (lf 14295867589) (lf 468430992672604198) (lf 3244381))) (node (node (node (lf 11074084997) (lf 16643981347) (lf 11074084997) (lf 11074084997)) (lf 15906349229) (lf 16040714383) (lf 4169459615997977296944)) (node (node (lf 3422724115) (lf 139652204838996) (lf 3422724115) (lf 3422724115)) (lf 103915996995749) (lf 119311441649815) (lf 16846119099)) (node (lf 119859250946194) (lf 4094074925) (lf 12913288357382577635406) (lf 3211559)) (node (lf 96218610196615) (lf 127008023044231) (lf 62129454243881) (lf 3211631))) (node (node (node (lf 11208302727) (lf 139649252048936) (lf 11208302727) (lf 11208302727)) (lf 11745419407) (lf 123709085573265) (lf 2023669)) (node (node (lf 5704425491) (lf 131956831289446) (lf 5704425491) (lf 5704425491)) (lf 34638307581975) (lf 136354476007636) (lf 69826371108926)) (node (lf 2214830097) (lf 17114325175) (lf 53332690051105) (lf 3277107)) (node (lf 468396903785332744) (lf 647235) (lf 1117024664621465768) (lf 13087408144))) (node (node (node (lf 2751537157) (lf 117659958689846) (lf 2751537157) (lf 2751537157)) (lf 132503030849681) (lf 14295916691) (lf 2040053)) (node (lf 116558232961156) (lf 9076653868811560468630) (lf 16846119067) (lf 139654621692128)) (node (lf 1466531) (lf 1515681) (lf 15637979301) (lf 3162439)) (node (lf 8560118009301034123400) (lf 5436448837) (lf 16175177901) (lf 1597468)))) (node (node (node (node (lf 1335443) (lf 14228414548) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 7449747535) (lf 140203773255855)) (node (node (lf 927837190414786694) (lf 16107724912) (lf 927837190414786694) (lf 927837190414786694)) (lf 12282388627) (lf 9003002018649834291348) (lf 16712016057)) (node (lf 2214780937) (lf 12685107355) (lf 123709890928845) (lf 3326235)) (node (lf 25841275035655) (lf 954875284410613892) (lf 128108608413863) (lf 3277151))) (node (node (node (lf 13221601413) (lf 98967321215016) (lf 13221601413) (lf 13221601413)) (lf 4228259887) (lf 7583965263) (lf 16175194289)) (node (node (lf 10403094675) (lf 15772336214) (lf 10403094675) (lf 10403094675)) (lf 101716973625493) (lf 8191327264458147414166) (lf 7315628093)) (node (lf 33537319477269) (lf 12685107381) (lf 15101321431) (lf 3326247)) (node (lf 127004935774343) (lf 5436399685) (lf 8121098345) (lf 3309935))) (node (node (node (lf 13355835527) (lf 116560312827956) (lf 13355835527) (lf 13355835527)) (lf 8781505959783715618958) (lf 132506252353681) (lf 2007219)) (node (node (lf 3557007381) (lf 16108052592) (lf 3557007381) (lf 3557007381)) (lf 34088551759894) (lf 8255152219) (lf 140204578824383)) (node (lf 1297089471455658000) (lf 140200551866551) (lf 53332622934048) (lf 3309885)) (node (lf 101716168335525) (lf 12175328519692063703106) (lf 876643) (lf 126453501706256))) (node (node (node (lf 335881) (lf 15772074038) (lf 335881) (lf 335881)) (lf 11879653521) (lf 1744981) (lf 2007221)) (node (lf 3691175943) (lf 12416639145) (lf 6510321755) (lf 3227907)) (node (lf 24741763391493) (lf 581699) (lf 1062977070576468132) (lf 3195211)) (node (lf 876589) (lf 7315497029) (lf 69826572574823) (lf 15435874332))))) (node (node (node (node (node (lf 155653) (lf 17046683676) (lf 155653) (lf 155653)) (lf 1417379) (lf 14027432077) (lf 69826438291535)) (node (node (lf 112709673787525) (lf 14228676692) (lf 112709673787525) (lf 112709673787525)) (lf 1466419) (lf 46734747664404) (lf 16712130743)) (node (lf 10256777044238822162438) (lf 136901614280873) (lf 53332555767885) (lf 3326211)) (node (lf 95119098552453) (lf 1728707) (lf 57731273252903) (lf 3178833))) (node (node (node (lf 2483101701) (lf 15435874339) (lf 2483101701) (lf 2483101701)) (lf 12685025453) (lf 7449731087) (lf 1974385)) (node (node (lf 7674566190327676371080) (lf 117661971955796) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 33538661720085) (lf 51682885648454) (lf 1040507)) (node (lf 2147663880) (lf 16845856923) (lf 53332690001999) (lf 3326241)) (node (lf 30239724199943) (lf 5839052807) (lf 8781695141208057757862) (lf 3195235))) (node (node (node (lf 1543577607) (lf 117659019165736) (lf 1543577607) (lf 1543577607)) (lf 4228243471) (lf 5436448785) (lf 1007715)) (node (node (lf 14161207443) (lf 15033262176) (lf 14161207443) (lf 14161207443)) (lf 9002839869819446395028) (lf 123709622509781) (lf 2089087)) (node (lf 855771900466610318) (lf 69823216672815) (lf 140202699579599) (lf 3309867)) (node (lf 8486285992611741450374) (lf 43985163288584) (lf 16712016103) (lf 9663905808))) (node (node (node (lf 1140924423) (lf 15772057652) (lf 1140924423) (lf 1140924423)) (lf 62125695672361) (lf 6107603027) (lf 2056419)) (node (node (lf 46731190509573) (lf 136355548954736) (lf 46731190509573) (lf 46731190509573)) (lf 105015642742935) (lf 14967087323) (lf 17114734817)) (node (lf 1335331) (lf 1564861) (lf 15101272225) (lf 3309887)) (node (lf 101716168319113) (lf 1695939) (lf 2056427) (lf 139647641436176)))) (node (node (node (node (lf 1106053) (lf 12080930868) (lf 1106053) (lf 1106053)) (lf 1532079) (lf 15906611405) (lf 110621361574202983892762670)) (node (node (lf 1216014783430647814) (lf 15033983072) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3959873587) (lf 119311307415701) (lf 16577781975)) (node (lf 12282159239) (lf 4228358203) (lf 53332555702301) (lf 3162391)) (node (lf 11342749829) (lf 5167947781) (lf 61029808136231) (lf 3342675))) (node (node (node (lf 4630814725) (lf 1925283) (lf 4630814725) (lf 4630814725)) (lf 11611185293) (lf 16040714439) (lf 62129722499121)) (node (node (lf 7674638256168252833928) (lf 15772319828) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 270245118056103956) (lf 119311441748167) (lf 8523833403)) (node (lf 1270064574820999186) (lf 4094124085) (lf 69825364418639) (lf 3309861)) (node (lf 88859811084653856798556166) (lf 98531217821735768159698950) (lf 1908841) (lf 3178861))) (node (node (node (lf 4764917767) (lf 15771959336) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 7583965201) (lf 811059)) (node (node (lf 1220629) (lf 139653010145376) (lf 1220629) (lf 1220629)) (lf 34638307680295) (lf 123159866687700) (lf 69827176546398)) (node (lf 999903581619536014) (lf 1564859) (lf 9371954918371161194702) (lf 3244337)) (node (lf 22542605918217) (lf 647245) (lf 16712081641) (lf 98965710602256))) (node (node (node (lf 1140924421) (lf 12214362166) (lf 1140924421) (lf 1140924421)) (lf 11879702697) (lf 102157552558725185994768402) (lf 1859763)) (node (lf 117110136283283) (lf 9076653869361651925142) (lf 16846151899) (lf 2040049)) (node (lf 811043) (lf 1548465) (lf 1892579) (lf 3227973)) (node (lf 8560118009301034123428) (lf 1925339) (lf 62129722466349) (lf 12080021532)))) (node (node (node (node (lf 1204359) (lf 1335363) (lf 1204359) (lf 1204359)) (lf 1053944579064430754) (lf 1695823) (lf 140203773452495)) (node (node (lf 13892722831) (lf 1597547) (lf 13892722831) (lf 13892722831)) (lf 12550840499) (lf 9003002018649834406036) (lf 16712130777)) (node (lf 963870385950048390) (lf 4228341787) (lf 6241755165) (lf 3244315)) (node (lf 6641602578041397330052) (lf 117111747289221) (lf 495453140528185382) (lf 3293533))) (node (node (node (lf 13221568645) (lf 16644333688) (lf 13221568645) (lf 13221568645)) (lf 15906218125) (lf 8781650092566125265038) (lf 508967238012370992)) (node (node (lf 5570207763) (lf 123159664394326) (lf 5570207763) (lf 5570207763)) (lf 99517816152213) (lf 135804250415255) (lf 1144052309766652090)) (node (lf 18143888236565) (lf 4094074909) (lf 123710025195735) (lf 3227943)) (node (lf 127005338443943) (lf 963883583311200390) (lf 8121032807) (lf 3244399))) (node (node (node (lf 13355786375) (lf 100067638165556) (lf 13355786375) (lf 13355786375)) (lf 16040452263) (lf 132505178595473) (lf 2056437)) (node (node (lf 46731190509587) (lf 136354877866086) (lf 46731190509587) (lf 46731190509587)) (lf 34088551858214) (lf 1794139) (lf 17114816751)) (node (lf 6509830173) (lf 1564847) (lf 53332689952801) (lf 3309875)) (node (lf 468400752277372936) (lf 745551) (lf 1925227) (lf 116557896908816))) (node (node (node (lf 2751602697) (lf 123157516910646) (lf 2751602697) (lf 2751602697)) (lf 11879686313) (lf 14698602707) (lf 16712114389)) (node (lf 1237015) (lf 12416639157) (lf 9224371956933029675162) (lf 3162371)) (node (lf 1859747) (lf 855787295642878112) (lf 15906414757) (lf 3227975)) (node (lf 8560118009301034107016) (lf 6241787981) (lf 15906480301) (lf 14227767324)))) (node (node (node (node (lf 1597587) (lf 14362001443) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 6375989319) (lf 9372026984762366017710)) (node (node (lf 1187857) (lf 16643981379) (lf 1187857) (lf 1187857)) (lf 12550824083) (lf 1761367) (lf 16711884985)) (node (lf 2214764553) (lf 16845873339) (lf 123160135155916) (lf 3178785)) (node (lf 56628003282983) (lf 1630279) (lf 127008828350631) (lf 3293535))) (node (node (node (lf 11074183301) (lf 100066832859176) (lf 11074183301) (lf 11074183301)) (lf 7449485359) (lf 5436465169) (lf 16175177961)) (node (node (lf 12013707411) (lf 131955757547606) (lf 12013707411) (lf 12013707411)) (lf 103915996881045) (lf 9076798002144061571222) (lf 8188166236)) (node (lf 51129505521685) (lf 12685058221) (lf 15101321423) (lf 3162411)) (node (lf 127005875364007) (lf 4765294601) (lf 66528037642281) (lf 3342703))) (node (node (node (lf 11208417415) (lf 117659824472116) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 1080987069898670224) (lf 2056439)) (node (node (lf 5704491029) (lf 16643981419) (lf 5704491029) (lf 5704491029)) (lf 101717107957927) (lf 6241869851) (lf 9408965512754617893054)) (node (lf 1319057) (lf 12819292335) (lf 53332622835744) (lf 3162431)) (node (lf 128104447402149) (lf 1695949) (lf 1007723) (lf 9664552976))) (node (node (node (lf 92918464454791) (lf 131953610063926) (lf 92918464454791) (lf 92918464454791)) (lf 16174686377) (lf 51132995624981) (lf 16443416757)) (node (lf 5838659591) (lf 16711622839) (lf 53332555816989) (lf 3252619)) (node (lf 29139809902597) (lf 680003) (lf 1099005867595432100) (lf 3244363)) (node (lf 876591) (lf 7315628109) (lf 62129856897103) (lf 876572))))) (node (node (node (node (node (lf 155655) (lf 11274616867) (lf 155655) (lf 155655)) (lf 1532077) (lf 14832738501) (lf 69826438291503)) (node (node (lf 112711552868493) (lf 14362001475) (lf 112711552868493) (lf 112711552868493)) (lf 3691421747) (lf 50583239688212) (lf 17114783975)) (node (lf 12282159251) (lf 16711622825) (lf 6510321749) (lf 3350935)) (node (lf 11611218085) (lf 1859779) (lf 61029808365639) (lf 3162451))) (node (node (node (lf 4630585349) (lf 15436374118) (lf 4630585349) (lf 4630585349)) (lf 11879686285) (lf 4058707078566841466894) (lf 62129856946257)) (node (node (lf 7674638247921714299016) (lf 123159530176596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32988906012708) (lf 51682885648406) (lf 1007707)) (node (lf 2147647496) (lf 9224227824150620029082) (lf 69825498701911) (lf 3178789)) (node (lf 56628540203047) (lf 6912794631) (lf 9076843046387410583718) (lf 3228003))) (node (node (node (lf 2617319431) (lf 123156577386536) (lf 2617319431) (lf 2617319431)) (lf 7449600047) (lf 62128917192781) (lf 1007699)) (node (node (lf 12013756563) (lf 15772418144) (lf 12013756563) (lf 12013756563)) (lf 9002857884217955877012) (lf 136903762043093) (lf 69827243663455)) (node (lf 999887088542466190) (lf 1432179320012849198) (lf 14967038159) (lf 3326251)) (node (lf 8486322024707295297670) (lf 57179302821896) (lf 15638257833) (lf 9663963152))) (node (node (node (lf 2751537159) (lf 131953475846196) (lf 2751537159) (lf 2751537159)) (lf 62125695639569) (lf 5704933395) (lf 2056403)) (node (node (lf 46732801187861) (lf 139654083887216) (lf 46732801187861) (lf 46732801187861)) (lf 135801968320663) (lf 14832853203) (lf 2089201)) (node (lf 303139) (lf 1564857) (lf 8302034753247350751392) (lf 3326271)) (node (lf 128105521160357) (lf 1794255) (lf 1941613) (lf 286748)))) (node (node (node (node (lf 1204357) (lf 12214255651) (lf 1204357) (lf 1204357)) (lf 1925295) (lf 14832738445) (lf 140203907735783)) (node (node (lf 9731956871) (lf 15435874371) (lf 9731956871) (lf 9731956871)) (lf 3691405331) (lf 121510330671253) (lf 16577781943)) (node (lf 14429642887) (lf 4094124083) (lf 6510321693) (lf 3227927)) (node (lf 12148121765) (lf 5704818693) (lf 495453140528414790) (lf 3178845))) (node (node (node (lf 9463472261) (lf 16107044899) (lf 9463472261) (lf 9463472261)) (lf 15906218149) (lf 13893165199) (lf 508967238281003088)) (node (node (lf 1204243) (lf 131955623329876) (lf 1204243) (lf 1204243)) (lf 32988905898004) (lf 119311441748119) (lf 17114816731)) (node (lf 1270064576834273307) (lf 4094124061) (lf 12913153249393756520526) (lf 3326245)) (node (lf 88859811120685952352403462) (lf 127008023109831) (lf 66528037642343) (lf 3309933))) (node (node (node (lf 4765048839) (lf 131952670539816) (lf 4765048839) (lf 4765048839)) (lf 16040468655) (lf 62128917192721) (lf 679987)) (node (node (lf 1946329107) (lf 15435915366) (lf 1946329107) (lf 1946329107)) (lf 34638307680279) (lf 136354006221012) (lf 69827176546366)) (node (lf 999903581216882830) (lf 12819292335) (lf 1843297) (lf 3260721)) (node (lf 26940786663433) (lf 745549) (lf 16175145129) (lf 100065222246416))) (node (node (node (lf 2751537157) (lf 13087719478) (lf 2751537157) (lf 2751537157)) (lf 97318524493969) (lf 14430150867) (lf 1728691)) (node (lf 117110136283269) (lf 9076626847213796245654) (lf 14967070875) (lf 2040033)) (node (lf 1351843) (lf 1548449) (lf 15235326117) (lf 3293509)) (node (lf 8560081976655523119240) (lf 1053962173398220994) (lf 13429734148749316948012) (lf 12214255644)))) (node (node (node (node (lf 1335431) (lf 1597603) (lf 1335431) (lf 1335431)) (lf 3288703013) (lf 5436465223) (lf 140203773452463)) (node (node (lf 11745222791) (lf 1925315) (lf 11745222791) (lf 11745222791)) (lf 12148170899) (lf 9002984002601856041108) (lf 16712114393)) (node (lf 2214780949) (lf 4501284810151336230938) (lf 105180088500219139439820828) (lf 3277083)) (node (lf 1368103) (lf 13758931077) (lf 495452590436827174) (lf 3342685))) (node (node (node (lf 10000375941) (lf 17046683683) (lf 10000375941) (lf 10000375941)) (lf 1433647) (lf 1712209) (lf 508966138500743216)) (node (node (lf 3025491222364862709779) (lf 126458199326806) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 103916265447589) (lf 118211661586583) (lf 8255283261)) (node (lf 33537319477275) (lf 4094009373) (lf 123710025162959) (lf 3260711)) (node (lf 100616656707719) (lf 1035941177349128326) (lf 66527500754985) (lf 3260783))) (node (node (node (lf 10134610055) (lf 12080144436) (lf 10134610055) (lf 10134610055)) (lf 16040583343) (lf 132506252353741) (lf 2007267)) (node (node (lf 46732801122323) (lf 139653412798566) (lf 46732801122323) (lf 46732801122323)) (lf 34088551858198) (lf 6376104027) (lf 17114783983)) (node (lf 53328528777233) (lf 2089151) (lf 53332555735073) (lf 3178813)) (node (lf 468400752277356552) (lf 876623) (lf 893035) (lf 117657408552976))) (node (node (node (lf 139273) (lf 126456051843126) (lf 139273) (lf 139273)) (lf 132503030833321) (lf 14430134419) (lf 16712114357)) (node (lf 3691175955) (lf 101717107974313) (lf 1810525) (lf 3187075)) (node (lf 1351717) (lf 1597507) (lf 1099008067021586628) (lf 3293511)) (node (lf 385069) (lf 7315529805) (lf 1080994218401956012) (lf 14362001436)))) (node (node (node (node (lf 873787397950718084) (lf 14362632278) (lf 873787397950718084) (lf 873787397950718084)) (lf 3020201997) (lf 7449731143) (lf 8855513644349823500462)) (node (node (lf 26940249612297) (lf 16644595832) (lf 26940249612297) (lf 26940249612297)) (lf 6863008549520194945170) (lf 52232641470535) (lf 136904835801273)) (node (lf 17593662603272) (lf 12819325083) (lf 1826911) (lf 3211553)) (node (lf 30239321546759) (lf 5839118407) (lf 131407143297191) (lf 3318163))) (node (node (node (lf 13221666949) (lf 11274838056) (lf 13221666949) (lf 13221666949)) (lf 4228243495) (lf 62128917192783) (lf 16175177905)) (node (node (lf 14161191059) (lf 136353804124246) (lf 14161191059) (lf 14161191059)) (lf 6936804533563976614036) (lf 9076770979996205891734) (lf 8188166204)) (node (lf 33537319477261) (lf 103916332548268) (lf 17114603743) (lf 3195179)) (node (lf 127005338427527) (lf 5436399625) (lf 7584161833) (lf 3252619))) (node (node (node (lf 13355901063) (lf 123157382692916) (lf 13355901063) (lf 13355901063)) (lf 26941189333009) (lf 1080987069898653840) (lf 2023651)) (node (node (lf 3556941829) (lf 16644923512) (lf 3556941829) (lf 3556941829)) (lf 105015777091751) (lf 6376087635) (lf 17114800369)) (node (lf 15100813457) (lf 140200551833775) (lf 53332488618016) (lf 3211583)) (node (lf 128104984289447) (lf 1679555) (lf 1941739) (lf 15771762704))) (node (node (node (lf 92918464454789) (lf 136351656640566) (lf 92918464454789) (lf 92918464454789)) (lf 132503030800529) (lf 51132995510293) (lf 17114800375)) (node (lf 5838921751) (lf 136901614297257) (lf 6241869909) (lf 3260675)) (node (lf 10773096719422698307588) (lf 811075) (lf 1099008066618687652) (lf 3260747)) (node (lf 876603) (lf 3984911095072614285324) (lf 62129856897071) (lf 1925148))))) (node (node (node (node (node (lf 548871) (lf 11275624488) (lf 548871) (lf 548871)) (lf 1925293) (lf 15906480325) (lf 110620845065368920025317422)) (node (node (lf 94567664820356) (lf 14362894422) (lf 94567664820356) (lf 94567664820356)) (lf 3959857203) (lf 117112149942421) (lf 17114783959)) (node (lf 14429642899) (lf 1116994424628740264) (lf 53332555767837) (lf 3211535)) (node (lf 99517145063557) (lf 1613893) (lf 61029808365607) (lf 3227987))) (node (node (node (lf 2483200005) (lf 1925155) (lf 2483200005) (lf 2483200005)) (lf 15906250925) (lf 14027448519) (lf 62129856946225)) (node (node (lf 7674638256168252850316) (lf 126458065109076) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32988906012692) (lf 47834259308566) (lf 1007675)) (node (lf 1269787) (lf 1548349) (lf 69825498701903) (lf 3195173)) (node (lf 56628540137479) (lf 56630687948871) (lf 9076870068535266164902) (lf 3309923))) (node (node (node (lf 4764803079) (lf 126455112319016) (lf 4764803079) (lf 4764803079)) (lf 4058562945784431820814) (lf 7584096337) (lf 1007667)) (node (node (lf 14161240211) (lf 131956428636256) (lf 14161240211) (lf 14161240211)) (lf 9002857885867424645268) (lf 136904298930391) (lf 69827243532351)) (node (lf 999903581619568790) (lf 1432213954964701230) (lf 17114587351) (lf 3178801)) (node (lf 1384489) (lf 57179973926920) (lf 132506789404841) (lf 10939924496))) (node (node (node (lf 73735) (lf 136351522422836) (lf 73735) (lf 73735)) (lf 11215841098488869093392) (lf 6107619411) (lf 2056371)) (node (node (lf 46732801122309) (lf 139654620758136) (lf 46732801122309) (lf 46732801122309)) (lf 7010591510958326464662) (lf 16846135515) (lf 2089185)) (node (lf 319523) (lf 1564849) (lf 1859683) (lf 3350935)) (node (lf 128104447385737) (lf 1925327) (lf 7584194637) (lf 1335324)))) (node (node (node (node (lf 1335429) (lf 12215148598) (lf 1335429) (lf 1335429)) (lf 1532067) (lf 15906480269) (lf 132507192058063)) (node (node (lf 96216999387271) (lf 15436636262) (lf 96216999387271) (lf 96216999387271)) (lf 92484965266054652776169490) (lf 9003002018649834406084) (lf 16577650871)) (node (lf 14429905047) (lf 8254890043) (lf 6241820749) (lf 3277079)) (node (lf 11611185285) (lf 11953868503918561476612) (lf 495453140528414758) (lf 3195229))) (node (node (node (lf 10000343173) (lf 16107462768) (lf 10000343173) (lf 10000343173)) (lf 12684992653) (lf 16040845519) (lf 508967238281003056)) (node (node (lf 1543675923) (lf 136353669906516) (lf 1543675923) (lf 1543675923)) (lf 101716973740197) (lf 122610110881991) (lf 17114816699)) (node (lf 14698111123) (lf 33538661785629) (lf 12913288357932669026382) (lf 3162407)) (node (lf 100617059377319) (lf 118211393151111) (lf 7584161895) (lf 3342701))) (node (node (node (lf 10134560903) (lf 136350717116456) (lf 10134560903) (lf 10134560903)) (lf 12819226791) (lf 101553901350691461298487312) (lf 67076786634802)) (node (node (lf 3556941843) (lf 15772467302) (lf 3556941843) (lf 3556941843)) (lf 30239992635415) (lf 136354476007638) (lf 69827176415294)) (node (lf 1318945) (lf 1564855) (lf 53332690051153) (lf 3227955)) (node (lf 468400752277372964) (lf 876621) (lf 16712016041) (lf 9664225296))) (node (node (node (lf 73733) (lf 116560447045686) (lf 73733) (lf 73733)) (lf 11879702673) (lf 14698586323) (lf 9224480056518695862450)) (node (lf 98966046916740) (lf 9076653869361651826838) (lf 14698569883) (lf 1974497)) (node (lf 1368227) (lf 1515697) (lf 15906709669) (lf 3342661)) (node (lf 8560118005452542083208) (lf 1679437) (lf 16175177933) (lf 548892)))) (node (node (node (node (lf 1597575) (lf 14227767331) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 6376005711) (lf 131407143362735)) (node (node (lf 13892968591) (lf 16107044931) (lf 13892968591) (lf 13892968591)) (lf 12550856883) (lf 9003002017000365523092) (lf 16712016089)) (node (lf 1543675913) (lf 12819341499) (lf 123709890978005) (lf 3293467)) (node (lf 30239724216359) (lf 14295801989) (lf 131407277777095) (lf 3211615))) (node (node (node (lf 11074117765) (lf 17046986878) (lf 11074117765) (lf 11074117765)) (lf 3288719399) (lf 6510223439) (lf 16175194349)) (node (node (lf 10134659219) (lf 14362173526) (lf 10134659219) (lf 10134659219)) (lf 103916265447573) (lf 9076798002144061571270) (lf 8255152189)) (node (lf 33537051025429) (lf 11658617006051033448476) (lf 140202833862871) (lf 3309863)) (node (lf 127005875314855) (lf 1035945575395639430) (lf 7047274537) (lf 3285391))) (node (node (node (lf 11208351879) (lf 13087703092) (lf 11208351879) (lf 11208351879)) (lf 16040452239) (lf 123709085556881) (lf 2007251)) (node (node (lf 1946329093) (lf 16107044971) (lf 1946329093) (lf 1946329093)) (lf 30239925518358) (lf 6241869907) (lf 17114718399)) (node (lf 6509830161) (lf 12819325111) (lf 53332622934096) (lf 3244349)) (node (lf 97318121824421) (lf 876635) (lf 909419) (lf 123154966773776))) (node (node (node (lf 2751602697) (lf 12214689846) (lf 2751602697) (lf 2751602697)) (lf 11879686289) (lf 8043744303020015894674) (lf 2007253)) (node (lf 5838659603) (lf 136901614297269) (lf 53332555817045) (lf 3195139)) (node (lf 29140078370853) (lf 565315) (lf 1099008067021586596) (lf 3162443)) (node (lf 483373) (lf 6241755205) (lf 1957999) (lf 15033171996)))) (node (node (node (node (lf 1089541) (lf 15033172003) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 5302181903) (lf 9372026984762365821102)) (node (node (lf 44533509529617) (lf 17046683715) (lf 44533509529617) (lf 44533509529617)) (lf 1482805) (lf 52232641470487) (lf 9187586568371679461560)) (node (lf 2147663892) (lf 16845889723) (lf 53332690034775) (lf 3244321)) (node (lf 56628540153895) (lf 6912860231) (lf 9076870068535266394310) (lf 3342687))) (node (node (node (lf 13221798021) (lf 13087604776) (lf 13221798021) (lf 13221798021)) (lf 3154436111) (lf 6510223437) (lf 16175145137)) (node (node (lf 10403111059) (lf 139652339056726) (lf 10403111059) (lf 10403111059)) (lf 9002857885867424759972) (lf 9076798002144061472918) (lf 8188035132)) (node (lf 51131384602653) (lf 1564735) (lf 140202699612375) (lf 3244331)) (node (lf 127005875298439) (lf 5436383241) (lf 8121032745) (lf 3187075))) (node (node (node (lf 13356032135) (lf 126455917625396) (lf 13356032135) (lf 13356032135)) (lf 62125695688745) (lf 1728595) (lf 2023635)) (node (node (lf 5704425477) (lf 17046683755) (lf 5704425477) (lf 5704425477)) (lf 101717107859607) (lf 8255168603) (lf 17114800353)) (node (lf 1843361) (lf 17114325175) (lf 15101321433) (lf 3244351)) (node (lf 101716168335497) (lf 1794253) (lf 1958123) (lf 131951059927056))) (node (node (node (lf 79174032212100) (lf 139650191573046) (lf 79174032212100) (lf 79174032212100)) (lf 16174686353) (lf 50583239802948) (lf 16712130791)) (node (lf 47832446984211) (lf 12416622761) (lf 51133398294557) (lf 3293443)) (node (lf 10773132750418740527108) (lf 1614019) (lf 1099008067021340836) (lf 3293515)) (node (lf 10994736881380318609442) (lf 14027432133) (lf 69826572574799) (lf 16107044892))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbba474c3a10945 0x47a173c2e70cc2 0x196416342ef81c2 0xa4417542bd857a) (w 0x23b635186ce91d7 0x11fa477c4610949 0x1b3a478c6bb0c8a 0x38415348f38c8a)) (q (w 0x12da47bc28511eb 0x12a247cc6870a86 0x19542bf48fb8742 0x65c16945798af2) (w 0x1cfc0be81ff0686 0x1be437a86fb0e4a 0x16822bfc0090de6 0x47a47ec6610cd6))) (q (q (w 0x17e436648ff81fa 0x240e32382d49203 0x1242482c64d0949 0xb52248c4990cae) (w 0x11842404499850a 0x242634384ba920f 0x12e425d868b0769 0x12e432f84be9217)) (q (w 0xa6414b81308973 0x1cd63db8734897f 0xd2e1a583530425 0x2322486c18903dd) (w 0x1f043bc490f82be 0x244e2d686329223 0x2456344835f05d5 0x1b2a48bc68f05d5)))) (q (q (q (w 0x246e25189198c8a 0xb0248ec1810425 0x9cc109491f8cc2 0x90c11f82d29243) (w 0x90e14282a8847f 0x248e33e8681117d 0xafa380c7010e21 0x1e743bf47118312)) (q (w 0x24960ff83d90e86 0xb02493c1b505d9 0x72494c0eb052a 0x108c48d492b81d6) (w 0x1c143a2441f883e 0x1a24175442383fe 0xd3c0da82e68e8b 0x1c363de870c9237))) (q (q (w 0x2276419889d0039 0x84a496c1af05cd 0x9ec0f9435986b2 0x5bc0f7492f8312) (w 0x1184241493182da 0x24d635486ce9267 0x120a49bc0b90285 0x1d0c0ff49398c9a)) (q (w 0x24ee21586208e87 0x24f6271840507d9 0xa7249fc68f05d9 0xc1418081c10416) (w 0xccc35f494182de 0x3b449549438a1a 0x25162f285769257 0x124a4a3c3970929))))) (q (q (q (q (w 0x251a49ec495127a 0xe04083801d01da 0x1a8c35f494788da 0x252e338869e9293) (w 0x2536127824906e5 0x242a4a7c6e11161 0xa141524951927a 0x255620385f492a7)) (q (w 0x50c21484ed0a95 0x1ac433749578296 0x256619982a48d63 0xa9a4adc6470d7d) (w 0x1494251495d8c9a 0x2586223855a92bf 0x12ec01e80b70039 0x139c275848f0926))) (q (q (w 0x2ec4a8496388da 0x19cc16d89410182 0x82c35942db88da 0x25460b781c10dc2) (w 0x181c1ec89110f61 0x259e1c383c092cb 0x1be24b4c28505a5 0x2439f896b8f7a)) (q (w 0x1bd43b4838e92db 0x17d24b7c3d90eee 0x25c62ba857b045a 0x17d4113822d03e5) (w 0x25d627a849692e7 0xf64004896b0ef5 0x53625f814c92d7 0x2924bbc02b03a1)))) (q (q (q (w 0xc7c35949798112 0x25ee14c866f05d6 0xb4a4bec6670db5 0x14342ae497f867e) (w 0x247648e82c29303 0x25c24c1c19505ad 0xa441614985872e 0x26262f28574930f)) (q (w 0x84a4c5c38708fd 0x63415f498d8526 0x26460c48576931f 0x322381c7050e05) (w 0x18f44aa4705852a 0x15dc0f9857b044e 0x25ca31ec3030312 0x32c2424955860a))) (q (q (w 0x26564a286ba9327 0x265e33786a10d75 0x1a8c4ccc5e50d75 0xd5c11482129337) (w 0xa4447582c30582 0x267e14b866e933b 0x250433784f10d65 0x2fc25884b50d3e)) (q (w 0x12d602f81490296 0x84a4a0c34f05d5 0x1a8c35d49a1852e 0x269622385569347) (w 0x269e28380e50901 0xb4a4d4c3870af5 0x5d415449ab8c8e 0x26be28286ba935b)))))) (q (q (q (q (q (w 0x1204070864d0551 0x15724d9c1751363 0x65416c49b5888e 0x26e628687f2936f) (w 0xf1a4ddc6af0425 0x26f603c85bd088e 0x3f425449bf8736 0x270e14282d69383)) (q (w 0x14944e049c581fa 0x1af24e3c87b1383 0x16f40e949c98bd2 0x273606c88029397) (w 0x48a4e7c9430fe5 0x36c3f549d181e6 0x1bec37c800893a7 0x1bee33885748df3))) (q (q (w 0x12124eac64d0901 0x275e338857b070e 0x48a4ecc3270d7d 0x3f425349db80e6) (w 0x277e2a684ca93bb 0x1aea358c4730d61 0x1eac2f649e187f2 0x278e1ec87770dea)) (q (w 0x5bc0dd89a105d5 0x279e4cc86fa93cb 0x25ea4f4c0db0fd9 0x741cc83df07c2) (w 0x25ee37d8577007e 0x19ba4f5c291057d 0x84c4f28297063e 0x724f6c1bb02de)))) (q (q (q (w 0x6cc10949ef852a 0x12ac338897a93e3 0xe04338869f0962 0x27ce0a987ec92f7) (w 0x1faa4fac0e10485 0x21944da89f782a6 0x141435189e693f3 0x141437589f893cf)) (q (w 0x27ee070848493f3 0x279c1c3850513f2 0x25b64b681fe93cf 0x279e2cd859913cd) (w 0x27aa4fcc079078d 0x27b41b189fd831a 0x101c1cc49ed91d6 0x18f42bb857b0066))) (q (q (w 0x25ea4ffc6750312 0x1acc10581c105ee 0x11d414a83df0cde 0x15dc01f801d0732) (w 0x17c0b783810df6 0xbdc4c3497b8ce2 0x1a8c2828998930f 0xe641f0897a9333)) (q (w 0x1bec2bb803f0312 0xe0436189e71332 0x11e42cd85990cfe 0x26d442649998ce2) (w 0xf84370897a93cf 0x15dc01f81890732 0x25ee33883810df6 0x7423a8295132d))))) (q (q (q (q (w 0x17c0b783810322 0x17d24cbc5e50ce2 0x261c0e082010dd6 0x15ec2038399007a) (w 0x25ec2ee89ff132e 0x19c402f816f0702 0x265e07089b092f7 0xa9a4d4c1751351)) (q (w 0xa6c3374a01850a 0x14142ae4a038d5e 0x3844d989d6940b 0x26644bd86e110d2) (w 0x11e42cd85990cfe 0x111c1e0497b8a0a 0x1cfe39f81fe9333 0x1aea4d9c64b05a5))) (q (q (w 0xf124ebc4810c8a 0x1dec1ec4a0780f2 0x282619c82128ef7 0xb1c160818713dd) (w 0x199c18d891c858f 0x191435f491d8bc6 0x200a505c47f13df 0x101c4aa4a0d82a6)) (q (w 0x7640ef85770af6 0xcc4aa41d98ce2 0x15dc2bd84070732 0x24e415441df8ce2) (w 0xb024aac0e11273 0x141c3f44a0f8076 0x141c06d84849423 0x285611482c09427)))) (q (q (q (w 0x1ffa50bc0e10551 0x3844e94a1981b6 0x54c06d812493a7 0xbdc4f54a1b80f2) (w 0x1e403a87c8943b 0x28860398124943f 0x1b3a511c2f711d5 0x140c23f4a258c8e)) (q (w 0x1bd43798008944f 0x12d60ad84b48de7 0x1a7a37ac5070901 0xc9c1b94a298996) (w 0x28b628385589457 0x12a2517c1530ab1 0x3844834a3181e6 0x27a42404a338a0a))) (q (q (w 0x28de28e8558946b 0x12024ddc5e31375 0x141451cc80301b6 0xe6c4af84610dc2) (w 0xccc3fa495f88c2 0x1b8445f86a30d7e 0x28ee4bd895f0a0a 0x153433f83011451)) (q (w 0x216c33884790b32 0x257e4bd895f1476 0xdca4bdc0f90245 0x1d741a24a3b82b6) (w 0xf643bc87c1147b 0x2906065811e947f 0x200a521c461094d 0x1faa522c461134e))))))) (q (q (q (q (q (q (w 0xe041d94a478dea 0x292e06c87fe9493 0x492526c0dd0249 0x13d42494a4f80de) (w 0x3f416b4a518196 0x125c019801c94a7 0xb0c0f9866d052a 0x24ac16381810446)) (q (w 0x61c238801c94ab 0x263449582c30cde 0xf941f3851b14aa 0x247426283b307b6) (w 0x6cc18182c70d3e 0x19d42cd85990cfe 0xe040b7805f1256 0x11c40c8801c858f))) (q (q (w 0x19d41c0891d8cde 0x295637086b2931b 0x295e253864d05ad 0x7452cc3970af5) (w 0xe0449582c3052a 0xac44c64a5b8cea 0x16642cd830114b6 0x263633f816f00be)) (q (w 0x263252dc0fd14ad 0xecc1f2820b14aa 0x263602f820d0702 0x263426283010d3d) (w 0x263633a85990cfe 0x11b449e89470975 0x19d433f83ad098a 0xe040b7805f1256)))) (q (q (q (w 0x146c24b493d841a 0x19b414a801d007e 0xf9418082c1057a 0x263449e83b307b6) (w 0x5bc02f892b0cea 0x247249ec54d0702 0xecc1f382130636 0x1a7c1608229098a)) (q (w 0x70417b8291130e 0xe0449582c7127a 0x17c0b7854d0cfe 0x8a633a859b0b32) (w 0x74a163c5250ab1 0x1f4c2de807904ca 0x65445184af096a 0x1a7c37088ab0b36))) (q (q (w 0x19d42cc867f0602 0x94410586eb115a 0x6ec0d98841049e 0x21bc52d895f0452) (w 0x257c0ca839b0376 0x22ac4ff44b58452 0x24744f681c0923b 0xe0445184b10956)) (q (w 0x22ac2cd805f02de 0x166433f83010d3e 0x12d44af82290cea 0x12d424d84ca896b) (w 0x19d411483010d3e 0x8a62cc854d0cfe 0x19fc33882fb1451 0x296c437849b0a9a))))) (q (q (q (q (w 0x257c1cd81950b32 0x24761af86da896b 0x257c4df86eb1159 0x19bc35089ce9257) (w 0x7410984ab0536 0x7640c581850d3e 0x5bc1c0867103be 0x6cc37588ab00be)) (q (w 0x12d4451892b1082 0x166c2cc867f10b2 0x1ffa0ecc22912be 0xc1437587e9137a) (w 0x25420efc9430736 0xc1416d866f12c6 0x1a7c35181de85b7 0x19cc2cc867f098a))) (q (q (w 0x250c3fa41df83b2 0xe6c0ef86a31382 0x1a8c4a187ec83bf 0x256c15341df83be) (w 0x24ae14182a6896b 0x77c49ec6e110fd 0x254607982d6928f 0x257e06c8333054d)) (q (w 0x26364018963850a 0x77e0ef89470dc2 0x255a4a3c39b1461 0x1fd42928947069e) (w 0x10b40a781531006 0x153402f83810766 0x250e3518942928f 0x27b647289cf8ffe)))) (q (q (q (w 0xb1c28689bd0fd1 0x28a64de885093ff 0x28a44ff89bd1085 0x1a7c262894713da) (w 0xe6c37086eb05f6 0x76433985990cfe 0x125a4a3c1df036e 0x27fe15389ed8196)) (q (w 0x28a6421852510a1 0x28c623882990cdd 0x219252ac50d0fd5 0x251c41c86eb137a) (w 0x214a52ec2290736 0x6dc0ef885b14b6 0x8a41cd819514ba 0x28dc48541df875a))) (q (q (w 0xecc262846d05be 0x143416d805f0702 0x251c43187eb02a6 0xecc23684c50d3e) (w 0x8a42cd838102de 0x16640ec81df0ce6 0x1ff20ecc67f00be 0x39415341df8a1a)) (q (w 0x2e40a242298666 0xece23684ba85b7 0xc8619183210cdd 0x166e2f483310d79) (w 0x1e5a485c2291005 0x14c4488c3d91222 0x26612880988a63 0x4c24a3c44d0ab9)))))) (q (q (q (q (q (w 0xcec5044a378642 0x29760c882c29413 0x24ca4e5c0791395 0x27341534a5f81c2) (w 0x298e203857694c3 0x109c2b24a658af6 0x29a637688ca94cf 0x112c31a4a6b83b2)) (q (w 0x29be03c81d294db 0x1252535c6e114d5 0x6544e14a7188da 0x29d628886be94e7) (w 0x14444834a778666 0x1a7a53dc0e514f3 0x84a53ec673098a 0x16324feca0913fa))) (q (q (w 0x2a062538a7f8c92 0xf1a541c0db14f1 0x14442404a858896 0x2a2604880a8950f) (w 0x1692545c5f90d95 0x2a3633f85c30ad6 0x12da547c6150425 0x283c50e4a918a6a)) (q (w 0x14cc25b4a0f8522 0x11d425e4a1d88e6 0x2272549c68f0212 0x3cc08e4a958212) (w 0x2a5e1c3857c823b 0x27f254cc0db150d 0x27f61748349069a 0x2a6e02e805f05d9)))) (q (q (q (w 0x249254ec42b0c3d 0x164254fc6030c0a 0x15ac2d04aa18c92 0x2a960cf85929547) (w 0x1252553c6a30d95 0xe6c2d44aa98ae2 0x2ab627a84909557 0x2abe33f85c31295)) (q (w 0x962558c44b0791 0x2a842534ab38122 0x2ade2888948956b 0xba255cc3490425) (w 0xeca55dc68906a2 0x17942be43b38986 0x2afe02985a4957b 0x16a2560c5f9154d))) (q (q (w 0x16a42e84ac38ad6 0x2b1e019857a958b 0xafa544c36b1511 0x15dc564c6550cd6) (w 0x2b361c383c89597 0x2b3e32a866b0585 0x22568c40f0111 0x1a142d047038e06)) (q (w 0x170434585a495a7 0x1dc1e44ad58ad6 0x297633c8a5c95af 0x164a56cc3a1094d) (w 0x2340544adb8742 0xd661ae835895bb 0xbb256fc25305d1 0x2b8614888eb049e))))) (q (q (q (q (w 0x2b8e22585f90c65 0xb0a572c68d11d5 0xcfc1734a15942a 0x17e43174ae7832a) (w 0x2bae18d866e95d3 0xd6c17382510295 0x2676570899c95db 0x23ae1a8868911d5)) (q (w 0xba2577c5f915b5 0x15ac2cf4af180b6 0x2bd635186cc95e7 0xa7204cc0570131) (w 0x178c359429d82e2 0x18862ef86208d67 0x186a30ec5df0c39 0xe041da461b8bbe))) (q (q (w 0x11de1c18476876b 0x7021ccc37f0731 0x5bc0e241c182de 0x70e0b781c2838b) (w 0x187a1dbc381076d 0x17742fa461f8bbe 0x64e0b681928beb 0x288a49dc5df1275)) (q (w 0x19d44c34a238d06 0x29f63408a7c930f 0x2a72475c2f311d5 0x17542f64a9d8bbe) (w 0x6a60b381a88bdb 0x6aa0d6c1670359 0x5a414741ab82ce 0x11ae1bd846a851f)))) (q (q (q (w 0xeaa1c7c377071d 0x175c30443ab86f2 0x182e2eb860a8c13 0x15a2303c5d70c0d) (w 0x5940be45698bb2 0x5fe0b2817e82fb 0x283a48dc10b1235 0x19dc52c4a0f85ee)) (q (w 0x279634689e494b3 0x107a4b9c5dd12e5 0x19dc4c2441f8a56 0x2a7e2eb8a9e930b) (w 0x2b8a31ec6750c79 0x5942bf4ae38b5e 0x1bfe37f80088aff 0x2237bc6f70011))) (q (q (w 0x1cec0ff40098dfa 0x1cee39e81fe8dfb 0xa3a0ffc74103fd 0x1d44147473d8e9e) (w 0xa3e3a9828e8e83 0xf623a7c77707b1 0x1df41ec47518ef2 0x1dde3bf83d88ea7)) (q (w 0x11aa1ecc78107b1 0x1e2423547798f0e 0x1dfe3c5846a8efb 0x15a2235c78508d5) (w 0x1ea42b447818f4a 0x1e1e3d185688f0b 0x15a23c4c7a70ad1 0x1efc3ad45698f42)))))))) (q (q (q (q (q (q (q (w 0x1c2e3df870a8eb7 0x1dc2397c7bf0e5d 0x1efc37e47718f7e 0x1d3e3df874e8dfb) (w 0x15a2235c7bf08d5 0x1f0439345698f7e 0x1e2e3e0878e8e4f 0x1cea37bc7c10ded)) (q (w 0x1f043a8473b8f82 0x1e1e3e087868ea3 0x1cca394c7bd0e51 0x1ef43b547338f7a) (w 0x1dce3de87728ed7 0x1de239ec7bd0e79 0x1ef43c047798f7a 0x1e3e3db87b48f03))) (q (q (w 0x223a6c7b70e99 0x1edc0ff40098f6e 0x1d4e3db875283ff 0x1c8238bc79d0e2d) (w 0x1e743b647218f3a 0x1dd63ce87748edb 0x1e6a3c9c79d0f25 0x1e7437f479b8f3a)) (q (w 0x1dde3ce87768dff 0x1cb23b2c7670ec9 0x1d9c38c472d8ece 0x1ce63b387388e33) (w 0x72391c7670e45 0xf8c00e4767912a 0xe0e1c1801c87c7 0x721bfc37f0039)))) (q (q (q (w 0x224c00e479d9022 0xdd61ba801c8f43 0x721c0c3810039 0xf7400e4385870a) (w 0xfa61f4801c87bb 0x723d1c83f0039 0x228400e47a59106 0x1ea644c801c8f4f)) (q (w 0x723dac8870039 0x223c00e47b790da 0x1efe445801c8f7b 0x723e0c8570039) (w 0x1fc400e47d18fa2 0x6e00d83ec803b 0xfb23f8c81507d9 0x5c1f640118022))) (q (q (w 0xfb641587f0802f 0x1e723b3c82b0ecd 0x20a43d0479d82c6 0xdd640983748f43) (w 0x246a1c2c1730709 0x19d450747f185f2 0x1e160b587849023 0x15a23c4c16b0f11)) (q (w 0x5ac3c3456982d6 0x1e060b587808f0f 0x1e923d1c8070f45 0x20dc3d347a59032) (w 0x1ea641787a88f4f 0x1eda3dac81d0f69 0x20943de47b7901e 0x1efe41087be8f7b))))) (q (q (q (q (w 0x1f423e0c80b0f81 0x1f9c00e47c78f8e 0x1f464f282e6803b 0x1b0231ec5cf0c79) (w 0xa1c4b64815957a 0xab4153817b0512 0x5c00d889c907f 0x169242bc8dd0022)) (q (w 0x220e0db886d8d1a 0x221e0c482950585 0x1be2445c3a110bd 0x129425484690746) (w 0x21942fc885e911f 0x22560c382c29127 0x168244cc5b914d9 0x1cc0ea48a1836e))) (q (q (w 0xb5248dc26500e7 0xec15f49e58506 0x1194231896a941f 0x29b622383c892d7) (w 0x25b60cd81a112d9 0x2bde0ba8195039d 0x9de13b826f0425 0xdca57cc0f50df1)) (q (w 0x148449a4afb867e 0x10f422283d8926b 0x2bfe06b812495fb 0x2c0609182d103a5) (w 0x2c0e2ea85d70c5d 0x11d4582c1070191 0x40c004870e960f 0x2c2608a82d48e1f)))) (q (q (q (w 0xb52585c4630901 0x2c3e07a8b0d851a 0xa44179810f1281 0x2c4e43e8b118d1e) (w 0x21fa58ac5210ab1 0x27aa58bc34f06aa 0x193416a4b1985e6 0x1c2600487089637)) (q (w 0x22258ac4fb1629 0x151c25b4b1d8812 0x3d4066811e963f 0x2c8e0cf85909643) (w 0x2c9607580ed06e9 0x2c9e2a2854110ad 0xb5a594c0cd0dfd 0x5c3d34b2b833a))) (q (q (w 0x18b2596c8e10022 0x17e42c64b2f8bca 0x2cce17982ea9663 0x18b259ac4450ab9) (w 0x2be259bc5d50bae 0x1e40914af981f2 0x25d606589749673 0x1af259dc5f90c59)) (q (w 0xcda59ec5d50bb6 0xc3c37e8b3f8eaa 0xdcc1a886f0861f 0xd1c0ff87609683) (w 0x176c1874b438616 0x1aea187c6c10d76 0xa2c3274b458bb6 0x2d2635386be968f)))))) (q (q (q (q (q (w 0x1bfc3954b4b865a 0x1a1c36d4b4d82fe 0x41c086889c969f 0x2a560888a9496a3) (w 0x2d4e11c823b0d99 0x2d561bd837708fd 0x2d4a5abc0cb0249 0x26ae11c82371356)) (q (w 0x9a613486fd0e8d 0xb4a3c1c74f0f05 0xb025acc28b0682 0x16425adc29105e6) (w 0x8dc16c4b5d8c96 0x17545a24b5f8472 0x59c0b281d0968b 0x2d8e10b86c096c3))) (q (q (w 0x2422074c70901d1 0x12c2c8470988be 0x1b406f81249213 0x2d9e210858c96cb) (w 0x742484c0491211 0x10dc3bd4b6980f2 0x2db61a286cc96d7 0x1b2a5b7c2d103a1)) (q (w 0x1b3a5b8c5db0bae 0x11b424b4b738d56 0x156c20c86ca96eb 0xa445994b778a4e) (w 0x2de621b83c69667 0xdfa5bdc0af01d1 0x1e40924b7d807e 0x2e0622483c896ff)))) (q (q (q (w 0x7425c1c06512f5 0x17b435d4b85804e 0x2d8e10c8b62970f 0x2cca5c4c38716e9) (w 0x56c56e4b8b8d1e 0x2df60b68b7c95bb 0x12e25c6c0f30971 0x181a5c7c39b0a3a)) (q (w 0x149c3674b918f66 0x1f8c13f88e49727 0x2e5e35586cc972b 0x2e6624a84050a35) (w 0x2e6e1f883f511e1 0x181a5cec22113c5 0x1a9435f4b9f8f76 0x18440dd85a09743))) (q (q (w 0x4400b87b49747 0x13025d2c8b90036 0x6540e84ba788da 0x2eae231847e9753) (w 0x146a5d6c39b0971 0x5c5be4baf87ca 0x2ece28685589763 0x2ed629385210eed)) (q (w 0x2ede29385210ef5 0x2cb6470801b1659 0x124a5dcc5471161 0xafa5ddc46d098a) (w 0xb0a5dec17102da 0xe6c2604bbf8cce 0x193a5e1c0f31783 0x3b400e4bc5859a))))) (q (q (q (q (w 0xe025e4c10d178f 0x151425b4bcb81d6 0x2f1e0758bc6979b 0x16942cf82530381) (w 0x2f4628e855a979f 0xb025e9c0eb0929 0x11d41c14a0f941e 0x2f5e04880a697ab)) (q (w 0xb125ecc19f0c15 0x1d45c0448d891a 0xf0420d855a9703 0xe7c5b34bdb886e) (w 0xf0403383aa96cf 0x1db43d64bdd8792 0x2f860d382d697bf 0x1d0c39f86ff15f2))) (q (q (w 0x106420a858c97c7 0xde41bb83c097cb 0x2a401680a697cf 0x1b6c2fb858e97d3) (w 0x2fae35f86a10c86 0x29ae2cf8a6b0b41 0xed25f6c67d0d86 0x156a2cbc5970856)) (q (w 0x2225f7c1570892 0xb605380a9005a 0x1fa25f8c0f305cd 0x10340444bf38a22) (w 0x28c0548225006a 0x10363398494844b 0x15e25fac3190261 0x14455f4bf78bca)))) (q (q (q (w 0x2fe633b8494957f 0x2af25fdc51d0aad 0x10a41da4bfd870e 0x300625e8bff8976) (w 0x300e2fd839f0b19 0x211a602c5f90da1 0x19742bd4c078b66 0x11bc24b4c098ca2)) (q (w 0x2a8655088e89817 0xcfc07982e7032a 0xe842d988ed11f6 0x17c40c68576981b) (w 0x30462dc884c981f 0x304e2cf81d90b41 0x1bea60ac56b0aed 0x179437dc5c30ad6))) (q (q (w 0x2b7e12a8ade982f 0x3066082810b0f45 0x12f260dc0ed14b9 0x6fc5464c1d88da) (w 0x1a0c5788a22983f 0x16c0e14af18522 0x170c2b58c129843 0x3842404c238cfe)) (q (w 0x309e2ff86ca984b 0x223c07b80fb0e05 0x1092614c77b07b2 0x17fc1ce841f883e) (w 0x30ae394877a884b 0xdca4c7c33b131d 0x2ac2616c15b04ee 0x1a8c53b4c2f80ea))))))) (q (q (q (q (q (q (w 0x30ce03a8a849863 0x156261ac1111839 0x120261bc4f90a3e 0xb4a61cc4d509ba) (w 0x1f3a61dc16702d2 0x10d422c83c300ea 0x277222cc37706f2 0x120a61ec37b06f2)) (q (w 0x30fe1bb837b01c2 0xdec24180db0fdd 0x1a8c44f4c4186ee 0x15ac3374c438dce) (w 0x193a623c671188b 0xf42494c498d46 0x31363398c4b891e 0x47a627c30110a9))) (q (q (w 0x2222628c0db02a6 0x3cc3f78c510dda 0x2fc1ba8c4d1102 0x13a434084ed0976) (w 0x284c3f740bf89de 0x54c2ae44ed86ee 0x3156276888098a7 0x131c2628c579112)) (q (w 0xa545be40bf817e 0x316624b82bd0582 0x221262dc4831101 0xa143274c5d987a) (w 0x31861be837b18bf 0x21aa631c5f71845 0x2fe05f8c6598ba 0x124a5aac51116a9)))) (q (q (q (w 0x310c3274c678cee 0x225a621c37d06f6 0x16e4030883d125e 0xf041e185ab0b7e) (w 0x3172497c37706f2 0x19ec2498c698986 0x13bc6208881164a 0xa146214c6b89d2)) (q (w 0x21ac6358c4390aa 0x12ec328849298d7 0xde42dc899898db 0x1b9444f4c6f86ee) (w 0x31bc44b8c718d46 0xdf41bd82850c9e 0x226c635888910d6 0x27641624c73817e))) (q (q (w 0x4bc3f78b7d0a1a 0xdf41bd864f0506 0x125c637889718e2 0x13b44408b250cf6) (w 0x31cc42a84e909de 0x2fc44d8c6b1112 0x27660ae8564817f 0x299a635c5b317cd)) (q (w 0xde42534a678a6a 0x441ba4c7186f6 0x16fc1e24c738036 0x31de1bb837918eb) (w 0x319a63cc68b0979 0xde45914c7b88da 0xbfc15e4c7d86fa 0x1e463b4c7f8312))))) (q (q (q (q (w 0x624640c83d18ef 0xb1414981309907 0x2fc641867917ea 0xb0c17f8c80990b) (w 0x320c33c8c85018a 0x320633c8a0e818b 0x3140658b2518b5 0x5f2062c37706f6)) (q (w 0x257c3f74c838e52 0x21ac0628855050a 0x220406d8482818b 0x32161bb837b0986) (w 0x2202643cc6f112d 0x1d40924c899882 0x12ec21484bc9917 0x1a0426284ba991b))) (q (q (w 0x324661f8880991f 0x23fa649c3010581 0x101424a4c9582a6 0x2eec2628b98880b) (w 0x124a64bc67308da 0x2e642494405880a 0x2c9464b8c5c9733 0x21ac3f7896310aa)) (q (w 0x2fe062889b017e 0x315a62ec4ed1111 0x31f441e40bf817e 0x226c37680be98af) (w 0x173c62b40bf818a 0x170c446886b0b56 0x12dc02e84ba818b 0x31f62d7858c98af)))) (q (q (q (w 0x1a0423684c518ad 0x31762638c5c992f 0x195c34f8c3f189d 0x220462e868118ae) (w 0x2b0444f4c4f992e 0x147437586e1112e 0x9f40f64c4f989e 0x313c05f4c5d80c2)) (q (w 0x16f441e4c4f818a 0xec45464c998372 0x326637588971932 0x281a64dc10d0981) (w 0x15ea64ec37706f2 0x327441e4c9f8732 0x32642b585a50372 0x314627888d0762))) (q (q (w 0x12f2062c681017e 0x17cc0c94c4f80b6 0x327661e886a9933 0x20f2062c0c518c9) (w 0x1bac1828897137a 0x6241614c6586f2 0x2c00980ee9943 0x329603a81229947)) (q (w 0xb52649c6751925 0x3f40914ca781fa 0x1f3c03d8adc9953 0xbfc49784350892) (w 0x1a8c327828510aa 0x225c13d86e5113e 0xdec63b8c6f107a 0xebc260492f86fa)))))) (q (q (q (q (q (w 0x226c49780be95bb 0x124a655c86b018a 0x2232656c4ef09d2 0x15941d8843518d6) (w 0x16e444b4c6b8972 0x116621a845917ce 0x2bd2657c519002d 0x13a46574cb18bf2)) (q (w 0x2d5463583af1102 0x221408685390972 0x57c3f78891187a 0x226c05f8cab1112) (w 0x133205fc86b018a 0x2d563f78c69190a 0x3146558889017e 0x1a445aa40bf90d6))) (q (q (w 0x19e465040c590d6 0x5c6394b558506 0x8cc2fa4c699122 0x31ce2b5857a98d7) (w 0x163447c83ad1119 0x1b044a48625113e 0x31fa47cc37d06f2 0x145c63488f9064e)) (q (w 0x11b4249840509ea 0x20f45f38c890cf2 0x21ac61e8c77110a 0x1bbc44b85b9018a) (w 0xddc1bc83c4818b 0x7a402b80a891f3 0x116417f816104f2 0x1d441e87cf0312)))) (q (q (q (w 0x16e447c8c7700c2 0x3140658c5b164a 0xddc1bd86ef112e 0x3122062c86b1886) (w 0x8a222cc37d06f6 0x5fc0ea47cf850a 0x312611885f49887 0x1a7a623c67f188d)) (q (w 0xde463e4c5b8b92 0x226a634c5f906fa 0x2f9a062c0c50dda 0x31944444be78b56) (w 0x29f462a4c65818a 0x3144448be718ca 0x22242238c9d110a 0x1bac44b4be7818a))) (q (q (w 0x24bc4354be797ce 0x2f9c44d80c51112 0x20f417f8894925f 0x2c94582837518ee) (w 0x2154141867b125e 0x227c3518c610c9e 0x30f4442846d0dca 0x21ac05f837d06f6)) (q (w 0x31044408be71136 0x226c0628889190e 0xed425b40bf97ce 0x21ae0e085a0818b) (w 0xbc2497c4730975 0xde45984b0586be 0x1a3c1784b2586fa 0x2476344891c9663))))) (q (q (q (q (w 0xbb25f3c66d05d5 0x19e41614c41836e 0x16cc2c64c558522 0x2c163448b0498cb) (w 0x31f617a818918a9 0x2c12642c48b0af5 0x16340ca85f712fa 0x241416b497d8b22)) (q (w 0x12ec1d88bd4960b 0x187a5eac68b0972 0xa4c15f4c87849a 0x9ac4904c898312) (w 0x327634682e89243 0x2922650c6850b3d 0x32ae2d085a30d16 0x32be1fd84d507b1))) (q (q (w 0x24924cfc68d133d 0x23ba659c3410686 0xfc0c94cb581fa 0x164412081a8996f) (w 0x15ac4414cb98b1a 0x1aec1fb83c09977 0x156a65ec5e70882 0x300a65fc3c70232)) (q (w 0x14145054c038b5e 0xb6e05b82da9417 0x234218ec31d0261 0xb52660c5b30b72) (w 0x32ba482c0fd120a 0xa9c35e80270e06 0x7a2661c2a50d7e 0x512662c03b005e)))) (q (q (q (w 0xcc435f4145863a 0x331e2f9857c863b 0x5f265dc5c51975 0x1bfc39481011656) (w 0x1b02664c7430e7e 0x10c430e4ccb843e 0x332c1524ccd84ae 0x1342534ccb8662)) (q (w 0x23ba667c10105ae 0x63455c4cd18a4a 0x334e082879c9573 0x2d8266ac10b0f39) (w 0x6446694b6180f2 0x206a4c3c98700b6 0x3b440b8a79021e 0x261c06580b70f3a))) (q (q (w 0x58c4fe805b0fca 0x1a0c33a8291104e 0xe1c2bc498785ee 0x209c0b18a0893fb) (w 0x261c17b868315c2 0x209c0b18ab899a7 0x19d41488cd3057e 0x288c17b868315c2)) (q (w 0x17e42c74987930e 0x2ae60b581671447 0x2a2a669c5c31046 0x288c4114cd78a4a) (w 0x20142e285cd105a 0x16ac0b5816716c2 0x19ec076889482d7 0x249e0888926912b))))))))) (q (q (q (q (q (q (q (q (w 0xbd4511cb611009 0x282415f4cd98b56 0x58c0d781db19b7 0x20d466c8abb104e) (w 0x19e4511829102d6 0x19e466d416b8b56 0x2b8441381630312 0x7ba0edc2f50522)) (q (w 0x3354570c187005e 0x2dc17a816b05c6 0x1e745048c8085c7 0xb8c174805b035e) (w 0x209c0b181db016e 0x24320edc2f50522 0xb94570879d009e 0x76c17a816b016e))) (q (q (w 0x28241a6892c82d7 0x209c0b18189057e 0x76c32882f50522 0x2a8a0b5cc7d02d6) (w 0x43c26041db8376 0x16fc40242e38a3a 0xb964c3883102d6 0x288a486c9190949)) (q (w 0xb0a0b5c2e502d6 0xbfc38842e58cda 0x24660c883988e23 0x261e0b4816714a5) (w 0x30ea529c16b101a 0x10c430f4aa3867e 0xf02570c14b04ae 0x1d4c3be4c8187f2)))) (q (q (q (w 0x33662f28c1499ab 0x130266dc4070731 0x288a66ec6db0cca 0x2d82511c5ab0b9e) (w 0x17945654cdf8b7a 0x62435f86bb064e 0x1bac4168cdf100a 0x131440b85051446)) (q (w 0x20d435183010cea 0x334c41a48178dc2 0x20b434f85ab0dc2 0x19d418088170dd6) (w 0x147454548178d02 0x205c376881e9447 0x2b2e3518cd6902f 0x334e35185250d95))) (q (q (w 0x203440b89871035 0x11244c0481782d6 0x1f163e287e5130f 0x1af266bc505120d) (w 0x16d42c74cdf8bda 0x2824644821299c3 0x15dc0d985f119c7 0x15ac17f818903d6)) (q (w 0x20b4402827b0cf2 0x58c2d585b90b7e 0x339640b8831104e 0x17c40f581b319c5) (w 0xbfc413816304f6 0x15ac33c81890aee 0x30b403f4ce38b8a 0x81419d8abf0066))))) (q (q (q (q (w 0x101c67185f512e6 0x17140c485770af6 0x209c0b186790ad6 0xbfc61d833f0d16) (w 0x5ac4068b61100a 0x1f1440f4c3b99ca 0xdcc0a7815f02b6 0x30ec529881a8f8b)) (q (w 0x19e419c8c889877 0x5440924c8985fe 0x2fac286881e99c7 0x1a1c37385470fca) (w 0x2ae43e28835064e 0x16b40b38a531036 0x30ec41188171062 0xbfc0b5880d1546))) (q (q (w 0x209c0b18c891242 0x1e740a7893682cf 0x184065802f024a 0x2b3c563879c8f8b) (w 0x7cc0288679110e 0x59c41685cd03d6 0x209c0b18c891242 0x1f12406c18905fe)) (q (w 0x2034017879d016e 0x1440e2824f04a2 0x20b42e681f303d6 0x624644892102ce) (w 0x5ac413816305fe 0x16d45b041639876 0x205c4188163100a 0x193a0b1cc3b1046)))) (q (q (q (w 0x10ac524416788c6 0x1f92127c5a102d7 0x220a3cec2a901b2 0x3f458247c5849e) (w 0x1a0c17e869e8fcb 0x5940b4879c900b 0x26f20b1c1631012 0x1a340ed41658742)) (q (w 0x76e01f839882d3 0x1e7633b84f51895 0x1e023c4c37d0f11 0xdf43c2478186fa) (w 0x15a61be85688f0b 0x31aa3c3c37d0f0d 0x19cc5dd4809881e 0x205e17b8af0901b))) (q (q (w 0x304a40dc46d191d 0x1a3c61a481f8cfe 0x209e34789269047 0x2f22416c5d5195d) (w 0x19ec62c4831816e 0x221e1ed8bae906b 0x28b2212c52b0849 0xf6c22d492782a6)) (q (w 0x19742d3445b88ba 0x143c5cd445d8b46 0x109621c84248b47 0x13de27b850307b1) (w 0x140e0b180d71651 0x301a2d3c01b1761 0x1940e849378b7e 0x67c5824a538342)))))) (q (q (q (q (q (w 0x2ae603c81209547 0x3dc2534ac781fa 0x2ca61d08af188d2 0xb540d2830b17c5) (w 0xb4a5b0c16305ae 0x163a5cdc30b061a 0x26ce11d82391366 0x4825d7c3a10b19)) (q (w 0x19242404bb181fa 0x2f2602281a89777 0x14ba5f5c0f70949 0x2f2a603c7510f2e) (w 0xa3416b4bcb81da 0x278423f4c1381fe 0x8540bf4c358a1e 0x3840688b4c9877))) (q (q (w 0x744090821501be 0x2d360b1807903a6 0x1b4e36a86d30cdd 0x1a142d485df151d) (w 0x4400d87c68dab 0x155a547c7dd002e 0xe344b54c598a0a 0x1ae42f38481090a)) (q (w 0x14dc2604c6b82c6 0xbe41734c8f8d0e 0x13742ab4caf869e 0x9043194ce589ae) (w 0x19146134ce7846e 0x1df626e877c984f 0x33a602d805f0971 0x33ae02780530971)))) (q (q (q (w 0x3429c810717a9 0x14a43654ced8032 0x240c3664cef8d52 0x14a429589249207) (w 0xa1c47a4cf182c6 0x1954334849691eb 0x156c1f9855899e7 0x2a7e0b18a9e99eb)) (q (w 0x25b241fc163107d 0x58c379496d82c6 0x260b180088de7 0x25aa37bc1630ded) (w 0x58c381496b82c6 0x1be60b186f88e07 0x1d0a37fc1630dfd 0x58c211474382c6))) (q (q (w 0x1cfe0b1873e8847 0x1cea37ec1630df9 0x58c0ff473b82c6 0x223e0b1888e83ff) (w 0x1c3a187c163061d 0x58c492470f82c6 0x9a60b18268924b 0x2dea074c16301d1)) (q (w 0x58c5a14b7b82c6 0x2be60b18af89687 0x30a25f1c16317c5 0x58c6594c2982c6) (w 0x330e0b18cc29967 0x20120b1c1631991 0x180c46848058b9e 0x1cdc0d54cc98bfe))))) (q (q (q (q (w 0x1bfc3a14cf78dfe 0x33ee39b81a899f3 0x168267ec8fd05d9 0x33fe2b581b70b8a) (w 0x34060be86ff0e55 0x6a639f87330351 0x2352681c4470c65 0x1efa33ec67d0cfe)) (q (w 0x231400d8011002e 0x341e38183d89a0b 0x342616b864b0b1d 0xd0c4b44d0b833e) (w 0x196455e4d0d834a 0x3643f94abd8cd6 0x5bc4f84d0f81c2 0x1d3c3c6851493e3))) (q (q (w 0x12e226dc4db1a23 0x3402689cbd5076a 0x345615282a7004e 0x249457a824112d1) (w 0xcac28784fd1966 0x105c3164d178662 0x27aa68cc5ff0d96 0xec42d249eb85ea)) (q (w 0x347634581b91a37 0x347e291851f0ef5 0xb9c17581af1341 0x12d24d0c2fd0d06) (w 0x1b6a690c51101ca 0xe246834d2386b2 0x31063468c409a4b 0x125a44ac2f51129)))) (q (q (q (w 0x2aaa693c67b01da 0xa146534d29832a 0x34ae0db85a8994f 0x212a696c1c10b51) (w 0x15da697c8d904f6 0x17741f0857503b6 0xd4447041db8bc2 0x16fc2dc8d2e9a63)) (q (w 0x34d63468cfe9a67 0x23b269bc5050901 0x9fc46c4d398a4a 0x34ee22484470fba) (w 0x292269ec3330ff9 0x1a344504d3f80a6 0x350606582429143 0x167a6a1c5c10b41))) (q (q (w 0x1d9a6a2c5a100be 0x283c160866f017a 0x351e33c85e10bc6 0x1dea6a4ca870ff9) (w 0xec464d4d4b8f02 0x35360cf82d29937 0x35326a7c19f03a5 0x16d46974d4d850a)) (q (w 0x55c4a34d2f8b5a 0x2a5e0ba8a969aa3 0x17842ee81d50792 0x355603b84491aa7) (w 0xe846abc10f1749 0x21e41c382e7078a 0x5d40ca819f0afa 0xf9c1f081d503a6))))))) (q (q (q (q (q (q (w 0x1dc2f085dd07d6 0x2a3c425836704b6 0xf841f583e704fe 0x356637588dd1a5e) (w 0x2d6c24180e110c5 0x67c0d0887912d6 0x354c21d844303a6 0xe6403b801f007a)) (q (w 0x212c44885d3070e 0xf841f583e7151e 0x5d4039443b9156 0x177421d80738afa) (w 0xf9c547884b0bc2 0x1ca21dc3e107d6 0x2a3c2f085dd04b6 0xf841f583e704fe))) (q (q (w 0x208c549876680e7 0xe8443c8ba50986 0x74c1e2819f0736 0x1dc1f583e707c2) (w 0xe1c6aa8397118a 0x35641b4843b00e6 0x9fc547884b04b6 0x34bc1f083eb07ce)) (q (w 0x482039c6eb11ba 0xbc4079843b81c2 0x74c0ca819f10f2 0xba443c4a9380ee) (w 0x22aa6aac195033e 0x19e433b88631526 0x34bc03986510cb2 0x9fc54786eb11ba)))) (q (q (q (w 0xfac1f383e104b6 0x2692039c84b06ce 0x1bc428286db0a3a 0xef42c94a939a0a) (w 0x1b9c47085f90c66 0xf842ef85e31526 0x74c46c83eb07ce 0x19dc3388d551156)) (q (w 0xd9c12d86510cb2 0x1cc42588d90b62 0x272c46c4a9386de 0x1e44254d2f9096) (w 0x2a9c2928d569aab 0x1b8468288e10bf2 0xf9c1f085d10dda 0x15dc46c858107d6))) (q (q (w 0xb9c6aa81d502ea 0x34bc0ca819f10f2 0x17842ee825b1526 0x1cc46c85b106ce) (w 0x76a039c36f1096 0x3120edc67114fa 0x3163408c9708da 0x17842ee85d10aed)) (q (w 0x17a44924a938cee 0x35560cf89c29a5f 0x355e1748c2105d5 0xa445998c2105d1) (w 0x356636482d89843 0x28026adc6510aed 0x3f46524d5d8656 0x1a1c34488b910f2))))) (q (q (q (q (w 0x55c2ad851d0db6 0x2a3c3738d05089a 0xf841f583e704f2 0xd9c039827b11b2) (w 0x2b8a226c5e30bbe 0xf9c13c8a8f04b6 0x113447083e107d6 0x1ce039827b11b2)) (q (w 0x19ba226c3a10781 0x17842f1846d0d1e 0x233a6afc67b0522 0x23126b0c0730b86) (w 0x177c6b0881f0dda 0x358603988cf0bc2 0x1f926b1c39b08b9 0x65434588b90a4a))) (q (q (w 0x17842ef845d0b3e 0x1d413c87dc9acb 0x34cc4fc83c71096 0x27f26b3cd6111ba) (w 0x57c0a549fd82ea 0x33c1a081629ad3 0x35ae2e088ce82c7 0x359a6a9c0791aa5)) (q (w 0x1a2c2d4839b1a76 0x1cc46785e10bbe 0x2a3c2258d669a77 0xfac1f383e104f2) (w 0x75454b83c49adb 0x16ac2f085dd00f2 0x19646b68a979096 0x96c2d48c9d0736)))) (q (q (q (w 0x23641b785e10bbe 0x233c34683670c7e 0x272c425436780e6 0x96c1b3819503ba) (w 0xe620eec63f11b2 0x19e415e857d007a 0xd9e2f085dd07c2 0x1cfc69d832902b1)) (q (w 0x49457c8ba50e3e 0x5ec07081211762 0xd9c43188f702ee 0xdac44885d31156) (w 0x81c140809b06de 0x272c0cb8195041a 0x77443c863f11b2 0xfac03c81d502ea))) (q (q (w 0x212c12d83e107ce 0x5ec0b142818b56 0x329c5d8828502ee 0x238415f88b910c6) (w 0x16a436a86610d16 0xa0433b8a970736 0x6540cb81d502ea 0x96c42589cb00f2)) (q (w 0x84441585df040e 0xdac44885e10ba6 0x233c31f88d906de 0x77443c85ab00e6) (w 0x58e03988cf0b8a 0xafc45c89c510c5 0x1944330868b10f2 0x167c441819503ae)))))) (q (q (q (q (q (w 0x112c6b3839b08ba 0x9e413d8a8f11b2 0xdbc1b585e10bbe 0xfac03988cf02c6) (w 0x16820ebc3e107ce 0x7540ca81751ab6 0x75c425807903a6 0x17742ef825b1a66)) (q (w 0x233c6b088dd0bc2 0x15d2039c16300e6 0x81c0b1c577196e 0x193a0ebc5e10bba) (w 0x1e0432741dd88d2 0xd9e53b87fc8503 0x12921f0c9430ff9 0xc9c55b43eb81fe))) (q (q (w 0xf405c83808c7f 0x21ae1d8886a938b 0x264253bc4171a0d 0x22824c8c5e10bba) (w 0x2772450c5e10bbe 0x32de07e8a8f9636 0x34aa699c4c71491 0x34ae2f085df0d1a)) (q (w 0x177c2f185370db5 0x264633c89909a77 0xb9a6adc4670945 0x14443fe4d61821e) (w 0x35b632c82e89acf 0x12e20edc1db1171 0x19dc2bb4d6f821e 0x35ce06d87fc9ae3)))) (q (q (q (w 0x35d619f80f305e1 0x2ad2550c3a11541 0x2a8255ac3a90202 0x1ca439f4d77833e) (w 0x1a9427e86ba9af3 0x14f629e86da9af7 0x2d760cf8b5d05a5 0x35f63288661057d)) (q (w 0x2fc26bfc07903a9 0x17c6274bf1867e 0x360621187ba989f 0xed26c1c49d0c9d) (w 0x17f44924d8580be 0xc1433881d69b0f 0x1a8c35e41d78602 0xf861f088629b13))) (q (q (w 0xe842d78cbf0951 0x2b2c4674d8b888e 0x177c37688c5103e 0x238437588d90bc2) (w 0x75e0eb81db0dc2 0x1cda0edc3a113f1 0x4926c6ccb90dfe 0x54c3fe4d8f82a6)) (q (w 0x218a6c9c9b51b23 0x288c062436786ce 0x22e4351869707ce 0x172c46c85f919a6) (w 0x1b8447086ed118a 0x36560eb85c3119e 0x364a6cbc51d154d 0x23146ca88ab0a0a))))) (q (q (q (q (w 0x75c2e588d90dda 0x364e185892483af 0x365622385250aad 0x26d26ccc51b091d) (w 0x1641da4d9b82a6 0x2f8a6cfc14b1b3b 0x22aa6d0c0dd019e 0x15e433b817513ea)) (q (w 0x368e2f085dd0aea 0x90c153821b0e7d 0x174c037811715f2 0x368a6d2c2851122) (w 0xd046d283c3070e 0x6544b482d70686 0x218c1428d1d1956 0x17841f385df1322))) (q (q (w 0x1a2c435839b086a 0x35941cd89c11172 0x1cc32085e1041a 0x238416485dd0bbe) (w 0x13e42ab486b8dca 0x359607a811e9957 0x357608b8d5d1b49 0xa94067833116c1)) (q (w 0x6540f681750486 0x1840378d5d05ae 0x16cc6d183870792 0x264443182851a1a) (w 0x190421a88910ba6 0x23842ee85df00e6 0x237443588cf0dca 0x27f40e84b6183ae)))) (q (q (q (w 0x16d40cf80790792 0x21ac4678b611096 0x190421a81d711ba 0x21ae2ee85df00e6) (w 0x16fc03c839b078d 0x2284346884b0b3e 0x75c46e85e10bbe 0x27f62928c0c9143)) (q (w 0x23824c8c99107c1 0x1bbc46286e507c2 0xbcc61043e191b2 0xe8445c868f07c2) (w 0xd3c4c8884b13f2 0x21e445088cf0b66 0x177c320843510d6 0x238403985dd041a))) (q (q (w 0x236437788c50dca 0x341a435c1d711ba 0x25ac24048a1819e 0x2d8614382a49323) (w 0x22e2606c7730755 0xbcc61089fd0d1e 0x75c46e820d069e 0x2d64134420d8b02)) (q (w 0x15f41c38b8116b3 0x26cc0e88175042a 0x83443c819f1a9e 0x17842ee85d30cf2) (w 0x16ac46c86e511c2 0xf846b5884b00f2 0x1bbc462886b0b9a 0x180c365420d91b2)))))))) (q (q (q (q (q (q (q (w 0x1dbc1c743e18a4e 0x130c2b2486b8e06 0x13f45d548d98a72 0x119c29484a29843) (w 0x35ae37e87aa9abb 0x113a6d1c2890e1d 0x344090444f8f06 0xf241fb855c8f07)) (q (w 0x19dc6a94da5887e 0x1a8c6b386be9b4f 0x34406d81289b53 0x1c5c231848109c2) (w 0xc2c35c8743124a 0x369c45581299b52 0x174c31a85e90bce 0x17fc30088ed1122))) (q (q (w 0x23742dd86a30d96 0x35fa38bc20d03ae 0x174c27e89250436 0x5626d5c3f31122) (w 0x36be3a18dad8e42 0x1e444c81d50436 0x1aec35e813f0616 0x1b2c30087170c4a)) (q (w 0x16ec35185d311da 0x212c10681d711ba 0x249419588f48e2f 0x19e443180e11872) (w 0x18042ff88ab1aa6 0x18cc6d385e90bce 0x16ec44885d30c6a 0x354e0eb88dd041a)))) (q (q (q (w 0xa408d80e11885 0x1bf45d58c390e4a 0x310e44885d3124a 0x1b4032811b1321) (w 0x1ae4621823d03a6 0x1b24185862f0bd2 0x8342dd88910ba6 0x14b24c8c1d711ba)) (q (w 0x1e243cb864f08c2 0x36ac3bb8751061a 0x180431286bb09aa 0x168c6d4899115ea) (w 0x105c35188910ba6 0x75c46e85bb1aa6 0xa343274c43841a 0xf6438187891b63))) (q (q (w 0x14a424e80270eee 0x1a2c43c88b91762 0xe6c02685a90d1a 0x7540ba8577152e) (w 0x272c03c8441032a 0x105c62188ab0cee 0x177c46787171aa6 0x22442f085dd0ba6)) (q (w 0x75c46e85bb0d46 0x36a238bc84b041a 0x35fa4c8c4171322 0x26444558a9302ea) (w 0x2a2c4898cb10bce 0x1c5c2c085f915d2 0x23742dd86a30c46 0x1c5e425820d03ae))))) (q (q (q (q (w 0x1af427e850f1b25 0x1b2c2ff86270d76 0x1a8c44885d311da 0x2a5e39181589323) (w 0x252435e882d0a22 0x310e4c886a31122 0x30e439080db02b1 0x174c18589250e86)) (q (w 0x2a5c1ec4d539122 0x189c35d813f09aa 0x174c6218d5315ea 0x264413286a31122) (w 0x2a5e106825f04c6 0x1aea6d9c41b13f1 0x2a5c6dac5e70a1e 0x16ec35189911b66))) (q (q (w 0x98c12f81d711ba 0x4e43fe4a97841a 0x32c24b84f51292 0x1a2c43c88b91762) (w 0x6542d4865f0d1a 0xe1c2be817503a2 0x1e44fc83c90736 0x233c54b88ab0cee)) (q (w 0x16ec2f085dd0bbe 0x2a5e10681d711ba 0x97c1328d531885 0x218a621c20d04c6) (w 0x67c50b88791622 0x16342c9864b0392 0x310c295841b1172 0x1a8c5458cb10bf2)))) (q (q (q (w 0x8340eb88dd0b76 0x1e5c0ed852c8393 0x174c4a484d50ea2 0x2da2621c84b1122) (w 0x1d741a28db7833e 0x174c621830b0e76 0x2a4c6d9884b02ea 0x18b42f381c91156)) (q (w 0x16042fc8a8b1962 0x16ec3518623152e 0x98c12f81d711ba 0x726106884b0e2e) (w 0xfcc26a8d531a21 0x346435d86bd027e 0x18a43158af50d96 0x99412f82630392))) (q (q (w 0x1a8c44885d30e2e 0x8340eb88dd0b76 0x17a409441c99096 0x180447688910ba6) (w 0x83435186cb0bfe 0x18d41858daa8253 0x8342dd86bb0d7a 0x4a238bc1d711ba)) (q (w 0x18042ff87170bce 0x83435188ed0d96 0x1d5407083368253 0x174c49286fd1872) (w 0x30e449247179122 0x1ae43fe8b4b01b6 0x18cc2f486011b52 0x16ec44885d30c6a)))))) (q (q (q (q (q (w 0x4a40eb88dd041a 0x1c5c06d8c389527 0x1c5e44885d3124a 0x1c5c54bc23d1395) (w 0x189457a8da90616 0x1aea621c20d0bd2 0x2a4c6218d539ace 0x18ca549c1290d46)) (q (w 0x2a4a621c4170bfe 0x1a8c0948c431b6a 0x8340eb88dd0b76 0x16ec3128da68253) (w 0x2a4e0eb88dd041a 0x9c0a082a316f5 0x48c09281d50092 0x1aec35e89cb00f2))) (q (q (w 0x1a8c44886cb1526 0x8340eb88dd0b76 0x5fa0a0c8ab1096 0x4940ea802701b2) (w 0x20b4688872d00f2 0x359e44885d309aa 0x1d741a280791601 0xc2c54b85d30e76)) (q (w 0x2a4c57a8d671292 0x310c45585e90bce 0x16ec0e481290282 0x8340eb88dd1096) (w 0xcb419a89249527 0x135430083f31a22 0x1aec35e862f0c6a 0x4a40a08c431526)))) (q (q (q (w 0x16ec35188910ba6 0x212c10681d711ba 0xc2c38b41298392 0x179c57a8db31b52) (w 0x97c4c886270c56 0x75c46e85bb04c6 0x5063518d53041a 0x1e24327849d13f1)) (q (w 0x1e5c188852d03b6 0x13543bb8751124a 0x97c44885d31292 0x2bd42f3862b04c6) (w 0x1a8c09486270d96 0x2374106884b0b76 0x1b437f41db83ae 0xcdc2818b21024a))) (q (q (w 0xb245c18307053e 0x1bf43ae8755068a 0xc2c1b987430e76 0x22442e981db064e) (w 0x98c12f81c900e6 0xcfc13287dd02c2 0x2314094862715ea 0x36cc0eb884b041a)) (q (w 0x1a8c313862b0d96 0x8340eb88dd0b76 0xd120e4c84b0252 0xcdc14f83070592) (w 0x1cec3ae86bb0a02 0x1af418586fd0eaa 0x76e2e981d70d46 0xfdc38bc0790791))))) (q (q (q (q (w 0xdcc3a181db0eee 0x1b2c19f830b0c52 0x1cc44885d311da 0x1f740b0826304be) (w 0xc9c35d8d1904ca 0x23742dd86a30d7a 0x76e425820d03ae 0x174c492832d1a21)) (q (w 0xfcc38b47559122 0x76c26a875507ee 0x72468c86bb0d7a 0x4a412f82630282) (w 0x83442585bb0d46 0x4a646281d711ba 0x1be20a0c23d03a5 0x1bc20e4c73f033a))) (q (q (w 0x188c2a681db8d86 0x4a609481d7041a 0x34ea29ec35f0a79 0x1b9c47047558d0e) (w 0x233a4c8c1290fbb 0x2312549c2d9033e 0x135435d49919322 0x3f45494a978d4a)) (q (w 0x2642549c8790d0a 0x13e457e4b019b22 0x1c0a590c5590ab6 0x1562621c0f701f6) (w 0x2c064c88b0103be 0x354e431867b0cdd 0x18d4122821f0e85 0x192c1458afd0b1e)))) (q (q (q (w 0x304c16b86ff0e06 0x67c0368065039e 0x233c28f80fd1a9e 0x1a2434288b910f2) (w 0x178c19f86db0d0e 0x238444885d30bbe 0x264442585bb0252 0x147410681d711ba)) (q (w 0x1a245494d679602 0x177c2f183550db6 0xd5436d4a938a3a 0x36a645c86871b4f) (w 0x2c0428e8d671526 0x4a447085df0bc6 0xc2c35e4d679096 0x1a9c19586bc9b57))) (q (q (w 0x24926dcc9251b67 0x191c14586bf0a12 0x233c07e819f05ae 0x1b6c344868510f2) (w 0x147c5498b43067e 0x174c2ef85e30a46 0x36a428e88e11122 0x97c1318b010a3a)) (q (w 0x4a447089911ace 0x8342ef85e31096 0x212e67f88ce8253 0x24924c8c6010e7d) (w 0x178c29e4a93842e 0x292229ec6890bbe 0x34ac1738b0180ba 0x23821f3c3e7036e))))))) (q (q (q (q (q (q (w 0x233c560853d8a7a 0x231409482f907ce 0x11721f3c49b041a 0x177c54588cf0b8a) (w 0x19140ca8129041a 0x1b5447d88ce9a57 0x6541cd8d2b11c2 0x3f458284a9094a)) (q (w 0x81c19f83e710f2 0x1b562f082111056 0x1b541f388ed1a61 0xf9c482887887cf) (w 0x2a2c42543e78daa 0x1a8c10681290bbe 0x1a3c19f8d3b11c2 0x177e1f388b9118a))) (q (q (w 0x177c46288ed0a79 0x177e2f48cb28a7b 0x252435e850f09fa 0x1b5635188910ba6) (w 0x108c23185e707b1 0x345c19884810d76 0xdcc17f886301c2 0x22442e986d5064e)) (q (w 0x83419f812900e6 0x1b561a083430d46 0x218a3cec79d1291 0xc9c1b982ff1a7a) (w 0x33b462b87670f3a 0x1b54455846d0986 0x57c19f812900e6 0x233c2ff868b0a72)))) (q (q (q (w 0x23143518a8b0d96 0x21e410683e71172 0xcfc3aa88e10a7a 0xf9e1f388b9118a) (w 0xb5414182851aa5 0x178c23683b301e6 0x19e42be453d8bc2 0x23b43ee45e38312)) (q (w 0x18b21f3c3e7118a 0x258236ac6330432 0xf9e10683e71b22 0x28ba3aac3271391) (w 0xe8c37c479d8a1a 0x11c0228a569057 0x32c63e484b81fa 0x22e42308d490252))) (q (q (w 0x2eac1c385e291c3 0x4a42f085dd09aa 0xc4c09645e387ce 0x1c0c587828d016a) (w 0x212c01283d90e32 0x24cc4838bb10a1e 0x277420d8d73150e 0x174c470887901fa)) (q (w 0x178c23083e71122 0x4a238cc8631172 0x1cec39848e198fa 0x32cc3aa83729267) (w 0x1cc44885d3067e 0x6aa3aac6a3041a 0x2bd416c8601009a 0x1ce43aa8cb71962))))) (q (q (q (q (w 0x71c44885d307b2 0x14a4295820d0252 0xcfc4f2475587ce 0x1d9a4e4c3730582) (w 0x238444a80eb0fe2 0x1ff23b3c1290522 0x179c35e86bb027e 0x53c10686a30eaa)) (q (w 0x1f7409482ff01fa 0x2256462876710f2 0x1d5419385e70d79 0x1cc351815f1392) (w 0x3f409482ff041a 0x3f408f80cb0fba 0x19ec44a876710f2 0x231443187191156))) (q (q (w 0xcf41b947199172 0xfcc3164755869e 0x32ca3b3c5e70d76 0x14a436487670b36) (w 0x22442e986a30a56 0x1f74653820d07ce 0x57c3aa489590f2 0x1cc108820705f2)) (q (w 0x1c6414f88c50252 0x231445c8719112a 0x84631f87fc840f 0x14b43cb8db50ea1) (w 0xdcc19f86cd0bfe 0x22442e985e30422 0xbfc10683e700e6 0xf022f1c6a30252)))) (q (q (q (w 0x1a2c467463f8836 0x351a29eccb10a7a 0x1a3c41388ab0422 0x4a417f82911abe) (w 0x23140af85e28423 0x18fe20b863e8bc7 0x15f44928719870e 0x1afc0c485e909aa)) (q (w 0x57c1b983270d7a 0xd0c1a086c90ece 0x17842ee85d3067e 0x8341f380731122) (w 0x19ec09482ff0d46 0x21e42f188ab0a7a 0x8341f3851d0422 0x1f74103849b118a))) (q (q (w 0x43c1d94073918a 0x84649981aa8253 0xa9c27a80cb18cd 0xc9c495453d8d7e) (w 0x1a8c03983668ba7 0x4a6347812886cf 0x22ac46283e70a3a 0xa1469e853c87cf)) (q (w 0x130c23683e710f2 0x231435183671156 0x1f740398863040e 0x77c4da4073918a) (w 0x16e410680731b22 0x1ce0eb88dd041a 0x339a0ebc4611869 0x190c2c741df8896)))))) (q (q (q (q (q (w 0x8362fc8a8b040f 0x18ca1b3c6510b51 0x40437c43e7848a 0x1776641873e8a7b) (w 0x163a2f0c1a71569 0x1afa2f1c23d048a 0x88431a47558a0a 0x1ff633684c08fbb)) (q (w 0x482413c0e70df1 0x74a431c06501f6 0x18ca43cc047009a 0x752448c421082e) (w 0xea425348958056 0x193a455cc430e06 0x1d062ed81fd0e82 0x2a9a45cc4d90c9d))) (q (q (w 0x21e425348c5883a 0x1d0243ccc430e06 0x13f45d047418bb2 0x200c47587ec919f) (w 0x1a341a78b3291bb 0x75411b81ac91c3 0x310c27b492b83a2 0x12042a88523023e)) (q (w 0x194090493388c2 0x129c02681d09393 0xa3a4f2c0fb00ca 0x24ac327817f03ee) (w 0x30a4398872b09b2 0x1bfc3c28079073a 0x3dc07e8c430dee 0xfdc251837901f6)))) (q (q (q (w 0x3dc07e80090e82 0xa3e251837901f6 0x24943d586a719bd 0x1af226cc4fd0e9e) (w 0x7d40d64ab58d4e 0x24ac61d817f03a6 0x128c1d0828e9907 0x337e55388dc851f)) (q (w 0x10741ec87391255 0x13f466f85d70b16 0x9401581d114f2 0x120424183f7051e) (w 0x3ec07e80f3053e 0x1184251837911de 0x1cac1d08c82851f 0x45c37b86ff0e62))) (q (q (w 0xde41478cdf81be 0x128c07e80f701f6 0xa3e14f846111de 0x1d044fc841707b1) (w 0x3f41bb8c430012 0x193a68bc4a101ee 0xc2c1868af50b0e 0x984351892509b2)) (q (w 0x24ac0ac852f04ca 0x1d4c39c87230f32 0x8dc2a8846107b2 0x14ac3fd81d503a2) (w 0xac5b28a8711ba 0x3cc07e8d17004a 0x218c1478c39053e 0x120424183f706ee))))) (q (q (q (q (w 0x18b446b44d988c2 0x136626c8ab88b0f 0x13541ec852b11b9 0x345c29488dc9a57) (w 0xa7c2308d2b08fe 0x237607d80fd01e6 0x143c4d183f908fd 0xf341e584610a5e)) (q (w 0x11fc1f8855c9a2f 0x23741e58d1709ee 0x2438187970e82 0xa3c14f84610dee) (w 0x3f406880df01b6 0x1fbc26c811501f6 0x2792004c4d901b6 0x1cb443c87031876))) (q (q (w 0x1d0610b86348797 0x7f40fc83370d79 0xfcc3ac83d90bb6 0x20b41d187170dfe) (w 0x106c06d847d09aa 0x34463883cb094e 0x21e6230829f01be 0x14a446ec7fb07b1)) (q (w 0x75410e80a093cb 0x193c145874304c2 0x279429783d709be 0x56464181970116) (w 0x1c1c38e87310e56 0x1e1437b86ff169a 0xe241dc83a30246 0x21e423f80790742)))) (q (q (q (w 0x1e7c253841b01b6 0x37c0688c710796 0x230a045c461053e 0x30ec0e940a18aca) (w 0xe2446e421d83a2 0x22c28f850508fe 0x31c4253841b0796 0x36c06f80d10012)) (q (w 0xa7c230828f09b2 0x129c1dd81208013 0x154401281248117 0x118424184811266) (w 0x1184045848284c3 0x118454387e88117 0x7d41a3428f8012 0x1bfc3ae8759066e))) (q (q (w 0x36c3f443cb8dee 0x26004828f09b3 0x230c55386e711bd 0x13f41ce8c290bae) (w 0xde4240848307ee 0xd12147c4610946 0x2a9c476830b048a 0xa3a383c94909bf)) (q (w 0x1074492428f93a6 0x1e161bc8aa716e2 0x237c46a83a71249 0xc1c178868d0d12) (w 0xcc43c28b1706e6 0xab41418287064e 0x29e427e87eb142e 0x7540ca825b046e)))))))))) (q (w 0x53c1fb802b03a2 0x1b45b284810906 0x3f41bc828f01be 0x118447784a301e6) (w 0x147c6910012 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,815243898510827605),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,80273342496796),(22,62871669684270893737582734),(57,235),(69,47834460241940),(76,113260906021007),(80,67103500528896230858514528),(95,1491011),(98,75264118773202451481403598),(116,207993875794555023565875363844),(142,83015275544584),(148,1013431976379195575),(160,3837206520499544596488),(162,67103426629303556386209934),(166,67103426624812603088748686),(177,73753182904654541010337960),(178,508963389251969065),(179,549493036716564530),(180,1071984270166646959),(181,131406002446470),(190,1315075283132653572),(191,1315079681447600132),(201,810742502202318980),(212,262460819745340580137078677510),(213,10847144907794660253702),(214,10847144912193109417990),(224,819750800968704134),(225,1035923583082487942),(226,1035927981531652230),(228,17613609726801645310645872814238875652),(235,67076048461901),(236,1121523314164293729),(237,136355549806719),(238,549493036447842323),(239,508963935651946513),(255,1806001728584532012),(259,554003234286264358),(262,4685981958661636603942),(264,262474118076930293647676858374),(270,88255421988844984502124548),(274,66800826099900788803485832),(276,46732801359901),(287,30239925592079),(289,30240126828564),(295,609136625549358436973200851078),(304,32040113316027771843526676),(308,33853833920188962826453008),(315,1053944579265675409),(320,1787996129121157170),(327,415984427043286279477340577833),(334,837769598330101906),(350,846777897163456660),(355,572010485164728352),(365,999887088206897294),(369,9076766473646994022495),(370,9002961468658854166676),(371,855785096552431766),(375,46732801212438),(391,3984911079677370925084),(398,67076383744045),(400,9076897086833086128283),(421,128655679652002),(428,9408893424920318804130),(435,9039976579837755703462),(442,80273342496835),(447,887298196832829572),(448,896305396087570564),(449,950348591616016516),(450,124804368744580),(455,1459212463857246212),(460,116561924366468),(469,12027736550504854511622),(473,9076811516241478590614),(474,126457663250566),(475,126458200121478),(485,20936679728645149217246494575506276356),(492,15053020595190753755202),(494,923326993851793540),(496,572024229798355023),(497,932334193106534532),(499,4169432579004298559535),(500,986377388634980484),(501,423386199232012307),(502,119860593524899),(514,9002984002601856114836),(518,9187451443338951557268),(527,38387453479846891496267846),(529,1842030525603495980),(530,69826572378191),(541,46732801130504),(550,468430991934488644),(551,2271892347914856037619194541916176),(556,8523374642),(557,131956429430928),(558,1071984270166769830),(565,14351972260597132320786),(571,981902380739747986),(582,604181540181999570305777287332),(584,990910679573102740),(588,34088551882774),(602,50581561843732),(604,999917878962077846),(607,119859049816219),(620,92364681314325),(621,2150173130585244568318257590927387),(623,1432214506800914486),(630,6510256195),(635,123314344747336099095494722),(641,1823994134915096582),(664,311992929939422362203222278210),(670,119989097627488584571437060),(692,26106183779),(700,129757942939812),(703,172881056005563541084852520398541734068228),(707,8854932610720404930640),(715,131407277514886),(717,67077793030189),(721,5704917069),(723,8634058124478226407589),(745,103915861745684),(750,32038674249289998237212676),(751,21103786615273720540303786547010330679),(752,468430991934283783),(753,468430992672546863),(758,1639371844329504812),(762,131957301805228),(771,13503521126143398363182),(772,13503584177088541343790),(773,13503584176538181550126),(781,1144046262788341934),(782,1080995317645164718),(783,1144046262788145326),(784,1144045712428351662),(798,9187532515277123428488),(799,57180980633668),(830,136905774579814),(856,74357940935341591244529842),(857,139654822838458),(873,9408938487307757568178),(874,508967238012370989),(889,1751936540138848260),(890,436895898602283028),(891,1769950938648330244),(892,1787965337157812228),(893,136905037242564),(894,1751958533056086060),(895,1823994134176776196),(896,3318039),(897,1842008532686258180),(898,7748447747163028619411),(899,1432214506801168438),(900,9408839395470833008723),(901,3186967),(902,3252503),(903,25994340335139282386731012),(904,1098981675319574697),(907,57179973910569),(908,108308875436111),(912,3318049),(913,3350817),(915,3219749),(916,3252517),(918,3350821),(919,3186983),(921,3252519),(922,3285287),(924,3350823),(925,1769972931565568044),(926,14646976032994075500562),(927,1783483730447679532),(928,4169450606598088532013),(929,1819512527466643500),(930,9408695262688423854230),(934,3285297),(935,14352044320389790793794),(936,14499618272979467206722),(937,14794766178158820032578),(938,67076719550524),(941,3187007),(946,3350847),(947,549501284328996941),(949,3252549),(950,3318085),(952,3187015),(953,3252551),(954,3318087),(955,14942340130748496445506),(956,14647120165776485146642),(957,14610298737421724516418),(958,14757823148216879308818),(959,15052948535398095282194),(960,26643054691),(961,46730720731144),(963,26374619235),(964,27112816739),(965,3219805),(967,3285359),(969,3318109),(973,3318111),(974,6510329885),(976,80273342496875),(977,756685010740740136),(978,954843394345042004),(979,1143994578694602878),(980,1080944183911415920),(986,963850593599782998),(987,819735405523927094),(990,1035908187637710950),(991,1008886589873487968),(992,810728206269186100),(994,4990047236500344315675665480597638),(995,657604719426961424),(999,46732935602205),(1000,70730683699002957085638806),(1006,4169432579004164341805),(1010,51682885427238),(1016,12282306695),(1022,9076798001593164652694),(1026,1121530462130856105),(1028,16108069005),(1030,1121517267924459668),(1032,1121499673590669445),(1034,9003029029249193050172),(1035,1121500773102297223),(1037,1121518367436087446),(1039,9187550532977523703905),(1041,7969961830873688367239),(1043,119989023840511190087385094),(1045,14647106646730057334788),(1046,15053034108739421585474),(1048,7933059317931674083356),(1050,544758000333941088814342766726),(1055,2150098844208105591415721020260358),(1061,47832446869511),(1067,1117012568181407864),(1073,47831507435527),(1077,25390246427791075900964868),(1078,8560329705973257527462),(1089,8560329705973257527465),(1091,15034196175),(1093,1035926876180766772),(1095,14647138180723541983236),(1096,508963938873499696),(1097,8855473082259450224692),(1098,3837233542096905895941),(1100,544997684566949905),(1102,1116972980930379896),(1104,2150158270771006118239077111218180),(1109,123616465476733269268643844),(1116,441403896880578610),(1122,69825297244231),(1127,6107603004),(1132,8302025743299115614368),(1136,127005875413142),(1140,56631157776466),(1141,140200014946454),(1142,8523595838),(1143,51682885672982),(1144,59379802611780),(1145,69825297276990),(1146,46733271195701),(1147,46733271162933),(1148,6979870728),(1149,56631157776406),(1150,1071984270166614182),(1151,47832447057940),(1152,572024230469492798),(1153,572017629976780822),(1154,51682885484599),(1155,50583374045204),(1156,468430992672219143),(1157,1143983580289343538),(1158,572017632124526614),(1159,136350247354464),(1160,12950091770787864870978),(1161,4464621033075656753200),(1162,1148519072331612310),(1163,7932955736791659724950),(1164,954875284410507429),(1165,508963935249268753),(1166,1148555359906676919),(1167,9113790554088039424148),(1168,1053944579265732770),(1169,136905774579798),(1170,262470492037476332793191841836),(1171,53332622876701),(1172,9002970478057333629075),(1173,727940178934492589958258294790),(1174,7010591510958125162646),(1175,9076798003793396162710),(1176,1044936279962443912),(1178,69825498669118),(1179,126455112474729),(1180,382843355278901268),(1181,1144045712428294318),(1182,136901412503606),(1183,7932928714643804045462),(1184,1107986675685277846),(1185,69825498357789),(1186,1099005867595169901),(1187,508960090381090833),(1188,8523579452),(1189,1121531562716496056),(1190,846777896760828064),(1191,136903425769556),(1192,83016819294246),(1193,32989040255012),(1194,46733808017444),(1195,628941247698974383220416757902),(1196,29140413874205),(1197,6174507059),(1198,45633759518740),(1199,3557179421),(1200,62128917299232),(1201,3691421725),(1202,2271904730338006202848682145497134),(1203,108308875313222),(1204,34088551882790),(1205,262468981064678267941168398340),(1206,2150190453584585897409895756611588),(1207,262470492258846274375257702404),(1208,73753330487617631563645124),(1209,72544293978515964895240328),(1210,9002970490152766119957),(1211,3837233538248413872133),(1212,515044718053547153251739172996),(1213,30238717313031),(1214,42374132388109499931057606114581168198),(1215,105007051849766),(1216,53331682918429),(1217,91812912316438),(1218,72544183298063619212279941),(1219,53328461668369),(1220,1099005867595432045),(1221,108308070047826),(1222,139646432895029),(1223,1098979476296319149),(1224,119688342123810798424244268),(1225,81919790981188),(1226,9003056067339631935580),(1227,50583239565348),(1228,508963939007643716),(1229,15905841244),(1230,4990076947966431863398354908266644),(1231,75566866777478066511241399),(1232,616564868735153834017265303702),(1233,8523710556),(1234,62128917299292),(1235,436895898602479645),(1236,1099005867594391589),(1237,69822679752751),(1238,90713266470932),(1239,67077457846357),(1240,414377898519330836),(1241,3837386668333064380454),(1242,62128917282848),(1243,91813382119446),(1244,116554742866004),(1245,1148555905367113890),(1246,62128917102633),(1247,109408991060009),(1248,572010484829044791),(1249,30240126844950),(1250,7342691439533838475398),(1251,72542264363739312596639814),(1252,22541464928263),(1253,62125628530726),(1254,139646432878613),(1255,1080933737074270261),(1256,10133700616),(1257,12080291861),(1258,50583239548948),(1259,59379802611732),(1260,8302034753247350751377),(1261,22542136033297),(1262,47834259308599),(1263,119311374647393),(1264,67076383940677),(1265,277331515939624790701357154348),(1267,8855193813450471309344),(1268,100061262823445),(1269,9002857885317668872356),(1270,9003002017000365522965),(1271,6174695484),(1272,8634116660276118233255),(1273,100062068129825),(1274,46732935602212),(1275,98962556485665),(1276,57179973926953),(1277,50583239688245),(1278,55617339782627599774916695),(1279,604181237950603217833564741682),(1280,32989040254996),(1281,77078097897519442973646995),(1282,53332018855968),(1283,57179302821929),(1284,1053946228801650850),(1285,53332018757692),(1286,139646433239073),(1287,9002857885867424759941),(1288,756658069954011176),(1289,53332018757661),(1290,9002839869819446468756),(1291,46732801359908),(1292,131948912222229),(1293,53332018536477),(1294,9076811514592278274246),(1295,11275468809),(1296,22542136016913),(1297,1004372544080191591),(1298,69825297104947),(1299,436895898602676292),(1300,9371909852130196578344),(1301,855785096082620477),(1302,436900846605959197),(1303,53332622934045),(1304,75566940623001156706558099),(1305,53332153114677),(1306,819705715421233206),(1307,74357940935341041152909458),(1308,1143983580759367762),(1309,855787295642878097),(1310,1765445692438265902),(1311,2150158270771006118244577152778286),(1312,9999482902),(1313,47834460635158),(1314,9371513496329654018101),(1315,6641264762434041053204),(1316,117661570228358),(1317,131948911960085),(1318,29139205685253),(1319,2147647493),(1320,9002984002601855197205),(1321,468430988847120391),(1322,98962556821556),(1323,391851654179504150),(1324,1044959372659425413),(1325,47833453879334),(1326,828761849185075333),(1327,47834460618805),(1328,1143983578611621938),(1329,9003056067342384013476),(1330,1099005867595505828),(1331,68010194893611054185111712),(1332,139654687866976),(1333,75264709141079201391853694),(1334,508963939007627272),(1335,57177826205734),(1336,9002984003701568995476),(1337,91812912341014),(1338,67075914039325),(1339,2150170653798360943369593620054020),(1340,47834460299284),(1341,47834460495901),(1342,1121523864994226360),(1343,495453140528291910),(1344,4058752127208035762198),(1345,5839167517),(1346,508963937195270152),(1347,46734747344916),(1348,7674696811210752532616),(1349,572024230469492830),(1350,136904701427878),(1351,391851654649405462),(1352,74357239914028594649227462),(1353,2150158270771006118243477641109550),(1354,9150553435095270719608),(1355,7248535643),(1356,5704925213),(1357,9076694401758298259591),(1358,1144046262788087982),(1359,314470321470415540720478142508),(1360,468430992404308006),(1361,3800452665381587591190),(1362,4058752127206894788649),(1363,8523726942),(1364,73753072152125359902728340),(1365,9076870067985174544455),(1366,972894630654935133),(1367,136904701575352),(1368,508963937061052424),(1369,8781505959783715618961),(1370,7248248891),(1371,69824693108765),(1372,2751643668),(1373,1148519072331612326),(1374,107764153352301),(1375,9076843046387410083975),(1376,69826572509278),(1377,1108016365720617126),(1378,5030646720749273548753976197185702),(1379,47832447131668),(1380,1022420481855627428),(1381,572019281996030039),(1382,108308875313160),(1383,1022418282630906004),(1384,130303671771268),(1385,9408911461862038323366),(1386,1085494518219325606),(1387,468418346275381265),(1388,56630687973398),(1389,495453140528324646),(1390,74357129229057803783684231),(1391,9076874545743393079471),(1392,76775645059166702662844566),(1393,572019281995628561),(1394,8523251547150365401238),(1395,828762946816958503),(1396,4685981960860727042096),(1397,74357940935336641697374386),(1398,8191183131675536392342),(1399,4685981958661636546598),(1400,5839044627),(1401,1108016365787996358),(1402,8523726910),(1403,752191854459879465),(1404,1787965339640979460),(1405,846777896827879487),(1406,123314603042287727034376258),(1407,17594132267013),(1408,117661570228375),(1409,62129588469808),(1410,423386197419933718),(1411,968371786755506323),(1412,279253416822448149),(1413,50583642480660),(1414,34088551628819),(1415,4161200147),(1416,14429905077),(1417,1117010917235556406),(1418,572010485097168925),(1419,12818825270),(1420,1098981675453816996),(1421,45633893752854),(1422,108313439215748),(1423,9408947481861890392262),(1424,123314603042287727302688800),(1425,3837386691973973729321),(1426,572019282063188035),(1427,1117015317564457080),(1428,6912925715),(1429,247725470047715335),(1430,1144034165945630846),(1431,1067415241476603984),(1432,7932955736241568268438),(1433,1107989974220185750),(1434,508960090381459488),(1435,62129588469840),(1436,2751725590),(1437,4685981960860727042128),(1438,876604),(1439,14314948152665208881180),(1440,614090803299713617019624882336),(1441,4649056922774018572332),(1442,876636),(1443,549493036112371767),(1444,6174507067),(1445,6174498845),(1447,9408965508355497582782),(1448,1117010915222388856),(1449,69827176046639),(1450,828761848581095475),(1451,9999482888),(1452,2576143350271125651360332959236112),(1453,1098981675453816980),(1454,3837386676580274069545),(1455,30239858483222),(1456,32989308690468),(1457,6174416941),(1459,468430992672809039),(1460,57177356419108),(1461,119687567288490562035482690),(1462,96114288681857373186736174),(1463,31434395847454167855718408),(1464,8523702366),(1465,69825297104955),(1466,9003002018100078477460),(1467,572024229395554336),(1468,468427692862652424),(1469,207993875794555024665588318212),(1470,108312969494662),(1471,2751725588),(1472,57181114761233),(1473,30239321489415),(1474,3837107435808439205893),(1475,13429779186393918570540),(1476,9003002018100078084165),(1477,968378385771700374),(1478,999917878962077719),(1479,972895727079120967),(1480,14610325770565971460142),(1481,572024229395554366),(1482,1144011620587798544),(1483,69826370846779),(1484,73752740119740881854677140),(1485,33539064520742),(1486,277331515939624790701357154365),(1487,15053047628335000698926),(1488,6174761020),(1489,74357830281905344559374511),(1490,981902380337037398),(1491,9076798001594171441302),(1492,752158315127275528),(1493,50583642480708),(1494,999917878961684551),(1495,495453140528414807),(1496,47832446959624),(1497,53332622442525),(1498,122408425186410819356295234),(1499,119688342092277903713206338),(1500,1004420928631717972),(1501,54432000286740),(1502,1098981675520925859),(1503,9261364504478491115668),(1504,9076798001593969721415),(1505,9076798001593969074199),(1506,4501446951832817950743),(1507,959366236432547868),(1508,10846928735012546469897),(1509,7859209291242790887558),(1510,9076770979996205965510),(1511,609136625549358428175966994566),(1512,122602056712224),(1513,73752444949314404689027219),(1514,69823657410009289765077124),(1515,7674638264415596716172),(1516,906210194015744717419274641447),(1517,468427692862636064),(1518,98531291680774055686422596),(1519,2990405),(1520,463901001544548359),(1521,17614360195764928077450771906454241284),(1522,468430992672694351),(1523,9076748448252428738710),(1524,7674638256168252850309),(1525,51682885648403),(1526,9408961004756541432034),(1527,6510329873),(1528,828762947890700311),(1529,92365218553896),(1530,119859452272786),(1531,127556503502957),(1532,972894631594852500),(1533,122602056810576),(1534,1099002564899086405),(1535,609136020532996765652402487430),(1536,74357424381469331744276614),(1537,62129319985231),(1538,572019281996005438),(1539,311992929976338370547801489474),(1540,135805256892580),(1541,9003002020299101733012),(1542,14647174208971610841094),(1543,9003096603038974386349),(1544,1080956277666684968),(1545,47832447107091),(1546,1099008067021627556),(1547,136904701411437),(1548,824251100920053800),(1549,959367887847833733),(1550,9076770979996407218326),(1551,1121523314097315975),(1552,6107603012),(1553,136905171460193),(1554,50583239802933),(1555,572019281391935567),(1556,262471701406067351385574752260),(1557,10810269458237556883522),(1558,70729171056982813226320017),(1559,62129386848273),(1560,69824693051421),(1561,62129386864657),(1562,67075914219597),(1563,53332421566496),(1564,52232909922324),(1566,5839020087),(1567,5704802357),(1568,8523224525002509721750),(1569,1842020080779714564),(1570,9224480056519031406770),(1571,1126036811544150194),(1572,131957301805245),(1573,9003002018649834406021),(1574,9187469459386929922181),(1575,9076770979996205637767),(1576,53332018438166),(1577,53332488618013),(1578,828762948898160788),(1579,9076798002144061571207),(1580,53332622876752),(1581,75264709168100248393285801),(1582,72846340682231216505757705),(1583,549493036112338997),(1584,67074706038837),(1585,136904700715105),(1586,544996034964373574),(1587,990910679573217428),(1588,69826572509251),(1589,2292182188180873488403230070308870),(1590,549711876332749477534313398420),(1591,66528037576771),(1592,5839020054),(1593,1099005867930976420),(1594,544974042382540808),(1595,8120721449),(1596,8523368657784919343254),(1597,990910679707459732),(1598,100617462030484),(1599,103366241099924),(1600,490949539357368390),(1602,73753035303675407981904021),(1603,1144046262788145329),(1604,12550840489),(1605,2147647505),(1606,9076770979996205965462),(1607,9408852905719624155286),(1608,14227628085),(1609,1121499673456427156),(1610,436896996301971476),(1611,1121518367436087431),(1612,8744680027829260558468),(1613,9076838537839242788999),(1614,8523251547150365376678),(1615,73753035303672658598854788),(1616,9408911461862038323398),(1617,12080816263),(1618,2147663889),(1619,47832917008437),(1620,47832447057928),(1621,53332622925904),(1622,9002997515050206584980),(1623,100616656699542),(1624,69826572509246),(1625,2576128490155799620174094440783916),(1626,51682885673015),(1627,47833453936695),(1628,727940178971584252433408524294),(1629,127006882062505),(1630,549501283926122566),(1631,3837359668177857462295),(1632,131956831363177),(1633,20272877106370138091793196425368715270),(1634,6789194545579406041221),(1635,9003029034199143522468),(1636,1080990362929848399),(1637,50581092057133),(1638,131957436235919),(1639,391858251249369095),(1640,572010484829167638),(1641,69826371133527),(1642,2150158273189152981948456065581074),(1643,53332153114644),(1644,1099005867930714221),(1645,130306356584580),(1646,631423777755100336306609701014),(1647,1159757182711768559666140625625189000820178950),(1648,4464607518428148080678),(1649,15944260919304),(1650,53332421533776),(1651,508963937866604583),(1652,999917878961823879),(1653,999917878961578119),(1654,1040455223477985427),(1655,69826371084375),(1656,2576128491667288936085707345477676),(1657,1022438075987951764),(1658,53332622811168),(1659,252559716987521837668862312452),(1660,262463237744553761983627837444),(1661,14905212431228647825414),(1662,609138438975003848568770707606),(1663,1108016365720494249),(1664,19948899517284195091136516),(1665,508967238012510256),(1666,1008926177124515936),(1667,262470492037476332790507159556),(1668,4058752127205888016406),(1669,4058752127205888040982),(1670,572013781216305199),(1671,14227513365),(1672,2150173130585465956269840052797468),(1673,549710667369995814319500083332),(1674,163426221028544491710826299398),(1676,4686022496006420889679),(1677,74357498236005668642668679),(1678,8560329705974398263431),(1679,119687567288493311217205314),(1680,46733271146525),(1681,5172633493308538258687149508755618),(1682,2150158272886700103058918511525892),(1683,8117526774614708363397),(1684,9076870067985173766183),(1686,4990062091780815668180820811907206),(1687,2292182188181057955849465059819566),(1689,9187491977934352736390),(1690,130857387352233),(1691,53332018872340),(1692,69825498636350),(1695,117661570228361),(1696,81917307691044),(1697,9076883582632683389094),(1698,9076870068535266394247),(1701,32040297801484556246286402),(1702,463904850171043881),(1703,3837386668332997222408),(1704,62128917282833),(1706,463901001746030614),(1707,609136019573626447386241253544),(1708,4685972946511357853718),(1709,51683154124870),(1710,69825095983174),(1712,968378385838825638),(1713,1071984270166507591),(1714,30238717411347),(1716,1013431974700957838),(1717,1643872141999194156),(1718,9076901570639759335590),(1719,999917878962077879),(1720,1062977070576607396),(1722,9076622340864583655447),(1723,3837386689776091324457),(1724,1319612968828518444),(1725,7248502869),(1726,1112492474403037348),(1727,57177826205732),(1728,1652879341253935148),(1729,4501446958981254275122),(1730,126457663250599),(1731,18777597050402363529304283675741339692),(1732,8523710524),(1733,508963389252026455),(1734,17282053276050488806794382342292029444),(1735,53328260268040),(1737,2150158270771006118244577354039340),(1738,572019281593335895),(1739,14966317166),(1740,604182447060917304153515589828),(1741,62128917282845),(1742,126457663250575),(1743,69521425910060841983803542),(1744,17614360195764928077464284904494039061),(1745,212945636025596127444004290564),(1746,468427692728123400),(1747,1148555360443678942),(1749,67077457567803),(1750,1824010627858006032),(1751,262472304688200871703444946960),(1752,549493036112338963),(1753,7248240693),(1755,468430989786685476),(1756,2190762707686417882119095995187244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613987,get4 s2613987 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613987 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105c0a780a107b1 0x27e42668125086a 0x126c2508c4300f2 0x11e404583770a3a) (w 0x120c1fb84f51872 0xa3c34884610902 0x1a8c0eb83d88143 0x282147c5290a56)) (q (w 0x120a050c00913a6 0x1184266c0df071a 0x118452340a18142 0x3ec07b80fd19be) (w 0x1184251837911de 0x310c1ce83d88f0b 0x38469b487986f2 0x9823c2c4610f0a))) (q (q (w 0x1e1442a886113a6 0x98246ec0a10012 0x269c61f80e10ff6 0x1184050878511ba) (w 0x13fc3f440a18012 0x9861fb884910f2 0x4fe156813f0fd1 0xeec09282610056)) (q (w 0x120424188ef0946 0x24230883901c2 0x4fc52642618142 0x20f462180250056) (w 0x1b9c428413f81c2 0x22c09f83d90a56 0x20f442282611872 0x120424183f71092)))) (q (q (q (w 0x1184050883901c2 0x91451f413f8012 0x1204282813e84c3 0x24050883901c2) (w 0xe74683400988c2 0x9444a40a1871a 0x8345738c04827f 0x1e160df85a489ff)) (q (w 0xd241a6816f0425 0xd2603982eb05da 0x75243cc0211709 0x193a44ac021004e) (w 0x18b246ec5db0bb2 0x872499c415083a 0x279637f89a78e56 0x75251fc6a907b1))) (q (q (w 0xd045b94a478432 0xa140bb857e95cf 0x2d9607287f6969b 0x2dce355830b0d9d) (w 0x97c0e982410c61 0x18342b58ca08c63 0xe846a54b858b82 0x1e243274c05873a)) (q (w 0x320e34482f09877 0x337e131825f0e7d 0x345e28784fd0ef5 0x6b25b0c32b16c1) (w 0xe741d083d90e72 0x39c0bd82429a57 0x34ee32386ba9a63 0x28269ec0570385))))) (q (q (q (q (w 0x18d2050c3890746 0x351e57e83d907f2 0xba24b6c96d0b1d 0x2d26a4c17102de) (w 0x18346a14d5381fe 0x30ea6a1c6850ad6 0x1caa362c6c50bf2 0x17042ba4c3b8eda)) (q (w 0x2c3607f8b0c9abf 0x21a442f8d4310c9 0x357e2b58d5e9acf 0xd2a109c0730425) (w 0x1cc4c2434b80e6 0x1f4603987d0930b 0x18f24cec0731339 0x1cc4b8463d80e6))) (q (q (w 0x28260398a0892e3 0x421acc07306b1 0x1cc13b401180e6 0x5e039801684ef) (w 0x30b200dc0730035 0x1cc4904c2d80e6 0x169e03985a69243 0x348a4d0c0731341)) (q (w 0x1cc4f84d2380e6 0x27c6165864e80e7 0x20926b9c21f02fd 0x5bc41b882f1a86) (w 0x2d1e3538b469b23 0x1b026d4c5110ff5 0xc9c4674db58272 0x36f612d83729b77)))) (q (q (q (w 0xb9a6dfc0110f81 0x36a45a24dc18216 0x90411e8af49b53 0x2cfe37e8b3e9b87) (w 0x1eda6e2ccb3180d 0x1ef26e3c0110036 0x3726008801b002e 0x231a6e5c15b0f85)) (q (w 0x1b026e6c6e70dca 0x19e419382c3157a 0x2af617f8c7f0312 0x1fda63fc15f0fed) (w 0x1a9c59f4dcf81b6 0x11fc1c38abc9ba3 0x2af6065800908c2 0x241a6e9c0db1005))) (q (q (w 0x5c6df4abd957a 0x2af44e94dbf8036 0x6142f88576957b 0x241a6ebc5cd1bab) (w 0x3943f44abd957a 0x18e03183c69bb3 0x2052072c0e50ffd 0x6c3d14815864e)) (q (w 0x5140a54ddb8022 0x247e328891e828b 0x32e26eec0e110a5 0x191c1524ddf9212) (w 0x31ce2e28c729bc3 0x129a6f0cde10d7d 0x27aa6f1c1010746 0x62463949eb8312)))))) (q (q (q (q (q (w 0x3cc48a4de58cf2 0x379e28887f6922b 0x22a6f4cabd0a0a 0x1b9c6f4408b81fa) (w 0x27ae33c89ea9bd3 0xd5e1ad83570425 0x200a6f5ccbb11a9 0x2af66f48abd0a22)) (q (w 0x120a6f4c5071005 0x2343e54ded87ee 0x6c00b801c9bdf 0x1a942704df18022) (w 0x28d62308a349be7 0x28d651a85110fd9 0x371a6edc0171bb5 0x17f43194dc7802e))) (q (q (w 0x37de11e81aa9beb 0xf126fccc13161a 0x30143274dfb871a 0x6dc64e4dfd89fa) (w 0xa443fc834f1bff 0xde414788ab13d2 0x2a0c06f80d108c2 0xa3a455cabd0012)) (q (w 0x31f405f4e019886 0x37c45584a71c02 0x32c55e800908c2 0x1c0c5aa8cce9157) (w 0x2423080d101be 0x22ac61e828f0196 0x31f43f6428f957a 0x72455ca790012)))) (q (q (q (w 0x6bc6578cc5016e 0x27ac19c8a091242 0x22ac3f687e70fe2 0x22c1478a790012) (w 0x2dc3e0408b851e 0x22ae54187ea851f 0xbfc455408b8116 0x1c1a004c0090116)) (q (w 0x37c37c875f1a2e 0x23bc0258379015e 0x128c35186cb083a 0x2465a8461157a) (w 0x193c2c287888117 0x1c1e35186cb0622 0x1b2c20e837704c1 0x282130c4610946))) (q (q (w 0x1ddc383826101fe 0x128c3658377083a 0x23bc28784fd0906 0x118435188ed120e) (w 0x26004808b157a 0x1efa045c38d1a49 0x1c0a130c1050216 0x1b32455c0d101be)) (q (w 0xfcc1e44a798c02 0x11843518dfc96ab 0x2a7467f4c7d86f2 0x22662c68d1976) (w 0xa2463e4a5f94be 0x129a050c3770142 0x14a41c680a11c02 0xddc23086a303ae))))) (q (q (q (q (w 0x31f6300862e8143 0x2af400480a114bd 0x11840048c250143 0x1d74383834494bf) (w 0x75c27e87510eee 0x2a9c20e82450d46 0x75e2308c3f0946 0x2dcc06a80e719f1)) (q (w 0x75c4a48481063a 0x128c553804b048a 0x1a8c4768c3f11de 0x297c0048abd08c2) (w 0x5c4620882483af 0x23be39d8a3c8e0f 0xf0251ec21b02f9 0x28465a4a5f87e6))) (q (q (w 0x242308c2503ae 0x6dc2c788cc8013 0x2862ec85d7032a 0x2372004cda90011) (w 0x41444e41d7850a 0x93c2d24abd8216 0x1682612c5c9049f 0x36c4004cb5953a)) (q (w 0x33fe1108b3e999f 0x14141634d25848a 0x118469b87f69bfb 0x9d469f81f09c03) (w 0x95454e842b0426 0xb9c2e488fd1106 0x1a0c17682970cd6 0x220e631885e84eb)))) (q (q (q (w 0x1682701ca8b0d96 0x115c42b4e058c22 0x14444e4e0788a2 0x382e66d85769c13) (w 0x316a63ecb5318f9 0xf466d4c5b8cfe 0x2eba01ec57b0aee 0xf41614cdb8bf2)) (q (w 0x84a706c65d0cc2 0xb0415e82930302 0x384637088d49c1f 0x2cba697c5e71a5d) (w 0x9043664e138bee 0x385e6738cf69c2b 0x25c230cc6190db5 0x19c0904e198732))) (q (q (w 0x38762fb845c9c37 0x2fda70fcc4307b1 0x184c5244bf7870e 0x52c66686da9c43) (w 0x388e0db8c24999b 0x23f24d0c3571341 0x6dc62082e70dae 0x9240e246d78b92)) (q (w 0x143c27e89249883 0x252e2e7894a9c4b 0x2d0a713c3331001 0x38ae16b8e29847a) (w 0x35ac2f64e2d994e 0x38be2e28af29ad7 0x3314718c35b05e1 0x1a0c7114e33836e))))))) (q (q (q (q (q (q (w 0xcc47144e238216 0x5b40b781ea9c53 0x309633f8c249c6b 0x387271bc1a719f1) (w 0x1a347194e1d8736 0x38e652485a89c67 0x19ac14b8e050425 0x38ee346835705e2)) (q (w 0x308a71ec449078d 0xea45404e3f953a 0x5ec5a643a981f6 0x291652288ca969b) (w 0x276a720c16b179d 0x55c51049db82ae 0x7543998cde9c87 0xddc0454e459256))) (q (q (w 0x391e0c683568117 0x214a724c25305cd 0x10ea725c30105f6 0x16c2d24e4d80f2) (w 0x24c449081f09c9f 0x394630a85a09263 0x394e43285bb1071 0x395642385bb11a1)) (q (w 0x169272bc19f0419 0x28f447b4e59996a 0xd3c6a44e5b93ea 0x397656c88d29a93) (w 0x1a1410980731ca1 0x18343078b2c9ca3 0x33f63468cfc9cbf 0x305270ec1951c39)))) (q (q (q (w 0x1940914c158b82 0x38c60dd8e3080cb 0x361a730c5bd1a05 0x5dc1524d878bf6) (w 0x38c63468e309cc7 0xc9406384ef08ed 0x74a063c297133e 0x95c71c44ef80d2)) (q (w 0x2c7204bc097012a 0x1a345d14b1d8072 0x25ae1bd896a9747 0x353a71cc5ad15d1) (w 0x1a246914d4f8b6a 0x31626280c49a47 0x1b5a6a9c28d1aa5 0x2ef470746d785fa))) (q (q (w 0x30161be8c049c1f 0x34ba706c6511c19 0x175c6c34d2f8baa 0x25e12880969b0f) (w 0x37e24d9c1a51365 0xe8c6954005800a 0x351e1bb8d469a57 0x354a1e5c30b0795)) (q (w 0xccc6904d5388d2 0x30162ec8c049a43 0x351a695c3791a55 0x17546354d479606) (w 0x16f42db88d098d7 0x196c33382f09bf3 0x399e110862e9ccb 0xaa26c0cd810c15))))) (q (q (q (q (w 0xd8430c4e6982f6 0x184c5f646198a92 0x21325f6c56b0b86 0x2352735c5ad0b6a) (w 0x3042736c8510b6a 0xffc1cc4c118b7e 0x39be08587a687ff 0x2b4a738c5b310bd)) (q (w 0x5bc0b988370c1a 0x39ce12a8cc495a7 0x39d643285ad10bd 0x219273bc5b910f5) (w 0xa241544e798b72 0x39f607d84a49cf7 0x124273fc4f51369 0x3a061cb8a590076))) (q (q (w 0x3a0e3f081511001 0x391672282870551 0x84a742c1530fd1 0x5ec4954e878376) (w 0x14ec049814a9d13 0x87c10a86348a77 0x1b5c38382749d17 0x9d60db858105fa)) (q (w 0x1f12125c24b0425 0x2962383c1b70d1a 0x1c1a3e2c56b0316 0x39cc69a4707957e) (w 0x119c35484e09ce7 0xcbc3a144e18a52 0xa1c15343298652 0x16a43358c9c865f)))) (q (q (q (w 0x23cc1cd85f7067e 0x1a3425284a9121a 0x17dc55584a29d1b 0x32da555c6d111e6) (w 0x3f448185f71ac6 0x33da4dbc0fd136e 0x237439d4d6388d2 0x6ac67b873108d2)) (q (w 0x8c425821b0616 0xb5c5d88a01047a 0x2fc1428243194e 0x2432747c0fd0592) (w 0x27045828e1d9c3a 0x12941a18d629d23 0xb2405f8905160a 0x3f47484d6381fa))) (q (q (w 0x3a4e2e18e918a4a 0x18b274ac04d0951 0x6c1bf4e978b72 0xe5c1c883ed002e) (w 0x3a6608b8c7087db 0x2434447841d1721 0x174173488f8952 0x3a6e06c88009723)) (q (w 0xe3a74ec11b0791 0xfc41e24e9f8ed2 0x19607d80649d43 0x2434252824511e5) (w 0x674074488f911e 0x2c1474a8d629d47 0x16f438b4d6381fa 0x3a961c783c49d2b)))))) (q (q (q (q (q (w 0x1292031c44b00c5 0x3aa62948ea788ce 0x18d431985eb1321 0x17ae3bd8cdf0882) (w 0x2daa1f5c46907d5 0x264667a855b162a 0x2dae1a1819712d1 0x2caa051c08d0145)) (q (w 0x1bfc3624b2b8202 0x2e7e2118b9e99eb 0x3aae32f866d05d1 0x15f2756c6490945) (w 0x1d43f0448d891a 0x3ac6237866e9d5f 0x38f2759c0ef092d 0x19942474e3d80ea))) (q (q (w 0x3ade0a88ca49d6b 0x296a75cc28b19f1 0xe8452d4ebb833e 0x3ba75fc19f1d7b) (w 0x2943e44ec1816e 0x3b161a087429d87 0x1fe2763c2411249 0x142c2ae4ec982a6)) (q (w 0xb2765c43f0a17 0x54c3f34ecd8126 0x29c117802c9d9f 0x281e1d08a06805b) (w 0x2b32768c1530ffd 0x19144744ed3888e 0x2ef44054ed59516 0x3b5e2fc8d0a977b)))) (q (q (q (w 0x1d1276cc0cb158d 0x142a76dc28301e6 0x1b4621450b888a 0x2bfe0368afe9dbb) (w 0x237a76fc06d1499 0x9143034ee196e2 0x19144798ee38d96 0x15e42b585d09dcb)) (q (w 0xe1c2f281750afa 0x1dc56b863503aa 0x1be438f4ad784ca 0x3ba637987689dcf) (w 0x12a2775c6451515 0x23a41d086491bbe 0xf6462181229ddb 0x15f2777c07915fe))) (q (q (w 0x13ec57e4ef1831e 0x21fa27dc55b0ab2 0x3fc29e4deb9bd6 0x17542eb858681ff) (w 0xf04012838e8a7b 0x1dac68f4587878e 0x15741e083f70b0e 0x3bd633185a89de7)) (q (w 0x1c0a77bc02702f9 0x12a277cc0dd019e 0x3b2c68f855b077a 0xb2405f8ef29df7) (w 0x12742c64ef38742 0xe6c2c94efd8c92 0x39be0828e6e9dff 0x160e58285830951))))) (q (q (q (q (w 0x1ffa780c5b911c9 0x16cc46a4f038b72 0x3c1e28e8ed49e0b 0x11040d0802b10d5) (w 0x281c4fc89cb03aa 0x6861d08b2900f2 0x27c2784c10b05e1 0x2b624f8c9030d8e)) (q (w 0x85471c4b1b9636 0x3c2e01483c49c73 0x36325f5c46917d5 0x225a6c6c3a11652) (w 0xb442c94b25964a 0x1b242544f0d9502 0x3c3e07e8cb71502 0x1e641e387351791))) (q (q (w 0x1644603852f0882 0x23ec56c864908ce 0x1bc1e247358742 0x301c3cb86f70716) (w 0x119c2eb84210a5e 0x277405f8a810952 0xe8416480fd0bc2 0x17ec39a45e19652)) (q (w 0x2a041bd85d70bfa 0x28ea2fec3a115b2 0x293c37f473584f2 0x6fc7844a4f8a06) (w 0x3c2637e87469793 0x235a788c42b0c39 0x230a789c6e50b72 0x235c29e84470dce)))) (q (q (q (w 0x3c4e37288df1e26 0x14f646b84470a79 0x237a789cf1311bd 0x3c4c46d4f158dc2) (w 0x36141734f139e2a 0x11b426184b69e2b 0x2f9e5f384ba9e2f 0x33862ec85d719c1)) (q (w 0x48278cc0d90ff5 0x183c5794f1b81e6 0x3c7632b84b695e7 0x1e7a78fc33f1665) (w 0xf5429683450eca 0x3b841eb81fb03fa 0x1b0c2eb85db0d9a 0x123a2edcf130a9a))) (q (q (w 0x141c454479f87da 0x43c78f8af49e43 0x3c7e45b868f0bae 0x6dc05085b31199) (w 0x17642eb8c648143 0x43c0508cae98cb 0x154c78c8b7e8143 0x16fc3618ee113f2)) (q (w 0x130423684d0995f 0x2124657839b0972 0x3b8428e810f0142 0x230c361868f0d22) (w 0x22dc2ed8f1f10c2 0x12f2050c8771e26 0xbec4a04caf821e 0x131479085589283)))))))) (q (q (q (q (q (q (q (w 0x54c26084bd0a3a 0x43c4a087fb0cda 0x2332789c8db0d1e 0xb9c0ca81d90b2a) (w 0x17642eb82fb069e 0x257424045958736 0x3c4c087859492bb 0x14746b7459591b6)) (q (w 0x230c05085949adf 0x28643b88b70bb6 0x7222cac0dd0df1 0x34843f641c9832e) (w 0x5d42b385768bb7 0x17b2789c1cf0b1e 0x105c7564f1987f2 0x19c44024be597ca))) (q (q (w 0x12c454d8a48900b 0x16842d282ed0c1e 0x72457c82d69537 0x3ab614280cf01ba) (w 0x16842cf805f0381 0x3c8662b83b49e3f 0x3c8e0918bc3078d 0x10c03782851b45)) (q (w 0x368e08f8125054e 0xd6c17882511ad1 0x5c40b9866e86b7 0x3c9602f82f09ad3) (w 0x2b126b6c6511ad9 0x3a1a562c39b0bee 0x3a1e2b585a902de 0x1f2a793ca1f0249)))) (q (q (q (w 0x194478e4f298a76 0x3cae0a98eca9e3b 0x1b42796c3351685 0x1132368c5270bfe) (w 0x12c41db444d8b5e 0x184c1d68ca0876f 0x444084837e9943 0x3cc62f48d149e5f)) (q (w 0x860918021023d 0x62c2bd803303d9 0x3cd60b080a89e67 0x124424a84e50a35) (w 0xd3c48b44e58cf6 0x2e1402f8d428a37 0x245e28c848e80bf 0xcc47314f3787da))) (q (q (w 0x196433684049cc7 0x6445678a589e73 0x1e045e284a49e77 0x914697873f09ae) (w 0x23b45458ae70bfe 0x2f162f486a3154e 0xa2c5a3849f05a9 0x29e465887810e86)) (q (w 0x1354659877b0eee 0xfec3518bc50a56 0x13e41ec4bc58bd2 0x10c012896a9e7b) (w 0x47c09284850902 0x198433684b69e7f 0xe041c184b69e83 0x3d16286801c9e87))))) (q (q (q (q (w 0x37463608dd10d75 0x15ea56bc44b15ad 0x95467e4f478b86 0x3d2610081bb0fa2) (w 0x1afc7a5c6a51a5d 0x3d2a7a6c50d1696 0x361c3164f4b8d4e 0x119c29488e89e9f)) (q (w 0x25ce01989729ea3 0x383e17f8a091c1d 0x3d4e0b781730b49 0x14fe2a1853f1b7d) (w 0x2a322a1c27b1c69 0x38fe104816f1c7e 0x111c3168bf70781 0x541274bf782da))) (q (q (w 0x522127c17302de 0x135425141318262 0xfdc52f4f5588ce 0x3d5e315858694bf) (w 0x35c2488c9110a59 0x35a26b8c17302da 0x33727acc6a10d0e 0x52c343842d0862)) (q (w 0x209e06a88268863 0x33760d383a50b25 0x3547adc4650901 0x3d7e199801c9ebb) (w 0x12da7b0c5cf100d 0x26027b1c5570a3a 0xed478b4981888e 0x32c45f88a809ecb)))) (q (q (q (w 0x27bc2404bf18bf2 0x5cc0b68a649ecf 0x3da62bb85f514cb 0x207a7b5cebf0f45) (w 0x19cc0b981710da6 0x207c7a98a9d08da 0x3db633f820902e6 0x5c47b7c10f1661)) (q (w 0x2cbc2be4f7182de 0x16a42fb8677165f 0xe841c388250d1a 0x1e8c4de87170736) (w 0x5cc0b7816d05f2 0x16e400487a5088e 0x64007889d103a 0x2b2c41b4f73802a))) (q (q (w 0x6464e8abb0f7a 0x5bc00a800f02e2 0x3dca7bacf71103a 0xd3c7b88f7505f6) (w 0x5400780190f6e 0x2a345f68a489ee3 0x38fe0b780151c7e 0x5cc0b682031ed1)) (q (w 0x46c5668b749ed3 0x3b3c4b04acd8196 0xe6c4b3857c9ee7 0x3dd628387e692cf) (w 0xe62784cf0904cd 0x29942bd88251eda 0x3c31185ab0b5e 0x3db6338817302da)))))) (q (q (q (q (q (w 0x36cc4058bc70589 0xc9c2868509124a 0x540b886bd0d76 0x3dde414881302da) (w 0x20a440985e70a61 0x1af43a08f769ef3 0x16ac7b984471ef2 0x35a435086231ed2)) (q (w 0x6400787b508da 0x2cba3a0c677002a 0x5b4209842107da 0xb52597c67702e6) (w 0x19c08c8b0f1d72 0x15f41c383c900de 0x1afc2f285e91686 0x1d0427c8a970aba))) (q (q (w 0x20a4409817302da 0x3dc459786a10d86 0x1a1c2368d690d5a 0x5400c800f0f6a) (w 0x188c33b8f690b56 0xf2a3a0c4471ee6 0xb5c16c8285051a 0x1bc03381530232)) (q (w 0x17942be83870792 0x13e454b855d0d7e 0x1b0c409817302da 0x1a1c2368d690d42) (w 0x8ec31643cb8cee 0x339c1e58f790c6a 0x3dc42238b2f0e82 0x188c7b485ab1ee6)))) (q (q (q (w 0x11b46b486ad0d86 0x6400787b50d0e 0x15f21e5c677002a 0x1794049874187da) (w 0x55c0a586bb0f8e 0x3c00c814f0aa2 0x14740b9816d002a 0x294447f4b2f8cee)) (q (w 0x1a843568b2f0aba 0x1d02528c6771ad2 0x209431686130bca 0x11bc36d8ad90bee) (w 0x3f4528866508be 0x5400c84cf0226 0x111c2a6817302da 0x3da42d5851d0592))) (q (q (w 0xd5424d86230cee 0x3dc41e586911ee6 0x1ef47678ef28e83 0x3c00c87410d0a) (w 0x11e42238829002a 0x188c33b8f690b56 0x1d067b983cb1ee2 0x29462e78f6b0f79)) (q (w 0xf2c3a088330b86 0x3dc400a800f0032 0xf2e31186771ed2 0x3146b483e50d65) (w 0x1d06236820f0d02 0xd041a18d2f1d2d 0x17e43a0889d15ea 0x5400780190f7a))))) (q (q (q (q (w 0x16a23a0c8371026 0xf7c30f85f512ce 0x1a2c6b486b307ca 0x149c3da846d0e82) (w 0xf2c41b85210a4a 0x188c33b8f690b56 0x5400780190406 0x8240b9816f02da)) (q (w 0x14747b88447041e 0xd045cb42039ee6 0x80c7ba88188797 0xd041a18d2e8e83) (w 0x32c429085271346 0x1a2c34387bd106e 0x204c00a800f0032 0x1a404583c092cf))) (q (q (w 0x2d1c3d1839b08ca 0x34bc2d085c50b52 0x29e441287810bee 0x1dec6598cb10d9a) (w 0x268c35185e90bce 0x5bc00a800f0032 0x16e4414881302e6 0xe242f388f0965f)) (q (w 0x204c597853091e3 0x16e447880091052 0x165c26884b6965f 0x15f432986570db6) (w 0x20dc1c385e506aa 0x149c31f862d17ee 0x5cc0b684210836 0x3dcc28e84470a9a)))) (q (q (q (w 0x20642dc80090f6a 0x64007889d0406 0x46c61c4597802a 0x1ed44b38597165e) (w 0x22742dc80090aba 0x111c00a800f0032 0x80c40c8f731ee2 0x1e47b045978e82)) (q (w 0x188c2cb86711ed2 0x38fc5288f688b2f 0x5400780190ce2 0x16e400447418936) (w 0x643118741113a 0x20647b88015001e 0x2a5c29847418406 0x259e41488131346))) (q (q (w 0x17942be84d11e39 0x5cc0b6850512ce 0x1d043da851d0a9a 0xe6c1e48389070e) (w 0x80c40c83c70836 0x3c44e85b90b2e 0x3dcc22380150032 0x2cec37088368407)) (q (w 0x3c00c87bd0bca 0x3b4c2be4967802a 0x3db47b485c312ce 0x1d043da82030ce2) (w 0x3c00c86230b2e 0x111c0b9816d002a 0x191c35b82a68407 0x1a341798d488b2f))))))) (q (q (q (q (q (q (w 0x1d0629b83b28d6f 0x259e10186ed1041 0xc9c528c0db1ecd 0x5400e88190a22) (w 0x3da2597c00f0032 0x10d446c4bf78b56 0x1e8c5bf8717029e 0x32c1c38f690b8a)) (q (w 0x1afc27a8493091e 0x80c41084c3064e 0x5400c800f17ee 0x1a2c6b486a10c46) (w 0x1a86597846d0cf6 0x35261f285331ec9 0x196c6a486e70d65 0x541018821041e))) (q (q (w 0x34bc38c848e841f 0xd0c1a084f50a02 0x32c456086bf0d7a 0x1a1c3db88370d46) (w 0xc9c00e88130d1e 0x1a843de846d0986 0x19ec5fb82031042 0x640078623165e)) (q (w 0x83c6b44d49802a 0x19ec23686a11a92 0x65c7a5420f965e 0x12944ee82d70836) (w 0x1afc36089ef0c8e 0x48a350c0fd1026 0x1a8403c8ac70276 0xbcc3d187b701fa)))) (q (q (q (w 0x2074193801d05fe 0x5400c800f041e 0x1ef41d08bf08d43 0x20dc5e287b70d6e) (w 0x20a4409816f0dce 0x1a8410188210d7e 0x83c40e83270d7a 0x3c311867b17ee)) (q (w 0x20da350c019002a 0x208435086a30dce 0x19e45fb46a18406 0x1edc56387a28d6f) (w 0xa7c5de8b1905fe 0x1e9433d82c50196 0x2274004816d02e2 0x5400c800f12ce))) (q (q (w 0x1adc00487a50d42 0x640078967113a 0x1c5a350c623002a 0x1594597c387086a) (w 0x268c2f2848d0afa 0x3c426186e7106e 0x5cc0b68171058a 0x6429c814f0d6e)) (q (w 0x80c4108679001e 0x188c35087b5041e 0x12360078019002a 0x11b446c8b2f091d) (w 0x14443d284c30cf6 0x20840a7848d09ea 0x1a843da801d0406 0x6400786230d6e))))) (q (q (q (q (w 0x19ec3d2448d802a 0x6406580db058a 0x5b400a800f02e2 0xaf433d80f08d6f) (w 0x5b40078019177a 0x12345bf40f1853e 0x1adc07882ff0f46 0x1a843da820f003a)) (q (w 0x3c600a8019001e 0x83e28889ef150d 0x39f2246c9630fcd 0x145437f84670a52) (w 0x37407080d9019e 0x32d47a946a18f26 0x16b45fb88250ca2 0x5cc0b786230b56))) (q (q (w 0x3c4b3889d0412 0x34aa35bc0150032 0xf1457a8cef047a 0x1e4315862503a6) (w 0x188c66287a30e2e 0xe1c2f388290412 0x5cc0b686770afa 0x1edc00487a50bca)) (q (w 0x259c44e86b7106e 0x82600a8019001e 0x17441d082f917e1 0x2f143db82090f7a) (w 0x1afc35e85e51ae2 0x20a4409816f0c46 0x243d288370d46 0x3c4b3889d0d6e)))) (q (q (q (w 0x1f9a104c0150032 0x3c43e082090666 0x1b9c00a8019001e 0x1f02101c2031042) (w 0x6400780f1091a 0x3e424c40f1802a 0x43c1a782f08413 0x3c43db848d8d1e)) (q (w 0x5c40b782030f6a 0x3c60078019002a 0x17e40ca85a90f79 0x1edc48182d90bee) (w 0xe1426080f3021e 0x80e07883830702 0x258235bc0db1be1 0xe0c1c084c10a3a))) (q (q (w 0xe0458f47e781e2 0x23c2409c6870706 0x354413348218a1e 0x17443a4882d038e) (w 0x8642ba873b0846 0x111c681862d0bca 0xdd43d083850c46 0x16b42fc80f106fe)) (q (w 0x2096293889d0f7a 0x1edc1a183410ca2 0x20a6340868b0d1e 0xf1c478c07504cd) (w 0x1cec20d874913f2 0x244c1fd82191b8a 0x17e41a183410c5a 0x2442481c4d50b5a)))))) (q (q (q (q (q (w 0x135448184410872 0x2a9470787a29207 0x32c07083b90f82 0x2444888c391756) (w 0x110422584390f8e 0x3c424d83750f42 0x37c37f49678b5a 0x300c2964b1f81a2)) (q (w 0x1e6c58f8c391776 0x18b448982190e86 0x52c66e890312ce 0x3414261815f0f4a) (w 0xdd43d084b31052 0xf741f483e30936 0xd04328833f01e2 0x1a0444e85ad0686))) (q (q (w 0x1edc34587bd0bf2 0x1632414c51d0d1e 0x12145dd81210776 0xf741f183e90d6e) (w 0x3b04193871092cf 0x259c3d284951292 0x209476b89030f46 0xe0c1bf83750f42)) (q (w 0xd0433086510936 0x1a0444e85ad0686 0x1edc34587bd0bf2 0x20a425c80f30d1e) (w 0x2b0428e80f10702 0x20b2388c68b0f7a 0x20965f78d510a4e 0x1e438b897715f1)))) (q (q (q (w 0x20941338ed7033e 0x1cfc39d84230e92 0x111c681862d0432 0x240c56048258bf2) (w 0x13043d280f312ce 0x209468285391e2e 0xe041ba87a10bf2 0xfa41f1849b0706)) (q (w 0xd0438880f107ba 0x13447b148298686 0x20b62a6847908fa 0x48c481c1531be1) (w 0x3c41ee83e307d2 0x98c015857e92cf 0x3e407a89cb03a2 0xd044b382cd05a2))) (q (q (w 0x1e453683750f42 0x24cc3b883aa859b 0x15f41c785e50ed2 0xfdc72281750056) (w 0x1f9c33b8557022a 0x134428e87c108f2 0x12c25e84c11666 0xdfc3d0838501e6)) (q (w 0x3c424d83830702 0x1edc223854d00f2 0x13d45fd84c08ee3 0x1e9433b8acd021e) (w 0x1dc40908123105a 0x26f453682cd0f6e 0x3c41c18381088e 0xb3603c8711067e))))) (q (q (q (q (w 0x1e923b8c4c317f1 0x32c3b886b78d6e 0x3cc29c84c08fcf 0xb3468287e70242) (w 0x170c2e287a300f2 0xe0c1c0837f0b56 0x3c41ee83e907c6 0x187a166c5810e22)) (q (w 0x1f9e2d2859f04a6 0x324a416c4c50819 0x1f9a4b3c2911412 0xe041c28623059a) (w 0x1c4436180f107c6 0x20a458887b6859b 0xb343de87a30b62 0x25dc376885692ef))) (q (q (w 0x3c41ee83e907c6 0x15f4624837292ef 0x158c64481891242 0x188c553851d1e86) (w 0x1c4419f837f070a 0xbfc16687bd0bf2 0x19e407883dd12ee 0x25de34b89709243)) (q (w 0xe0c1c08a23096d 0xb343de871101e2 0xe1431189770d46 0x1bc407883dd06fe) (w 0x19e449086c30c46 0x1edc1718aa69243 0x22742d688299052 0x3c41c183810ce2)))) (q (q (q (w 0xb343de85f90e22 0xe0c1c0882892ef 0x16b42fc871101e2 0x395a414c2cd0f7a) (w 0x14745604a238b62 0x2cbe16687bd159b 0x1e8c5d5c5cf12e1 0x3cc16b819f177b)) (q (w 0xe143118b2f0982 0x1c441c1838106fe 0x215c4bb82cd0f7a 0xf741f483e31052) (w 0x1f043db828501e2 0x6546b049219242 0x1ef419f85b1041a 0x215c49082fb059a))) (q (q (w 0xfa41ee83e31052 0xe143118bbd01e2 0x25dc414885706fe 0x3c41f483dd07c6) (w 0xe04388892105c6 0x1f9a106c0f10706 0x188c4b842cd8b86 0x123a171c37f070a)) (q (w 0x1a2c10147118986 0x23b428e8cb10f7a 0x37943d14203841a 0x80c2a387a6841b) (w 0x19dc73f84969053 0x1adc078838306fe 0xfa41f1811f0196 0x20a426080f307ba))))))))) (q (q (q (q (q (q (q (q (w 0x1a1c07883830702 0x240a35bc2030f4e 0x1adc1ee83e907c6 0x1b9c68246b781e2) (w 0xfa41f183dd0d6e 0x80e10187a701e2 0x2ab235bc5c3179d 0x2f1c24b48298196)) (q (w 0x240e33d84f50a1a 0x1ef2490c51f1c3d 0xdfc2d785bd041a 0x19d4171420d81e2) (w 0xb8e2e780f107ba 0x25de1c286231755 0xb8c1c083850d6d 0x3a1a35bc67f01e2))) (q (q (w 0x5945d24aad95be 0xfa41ee83e30406 0xc7c6ab4b2f81e2 0x1b7c3594bab8416) (w 0x1ef45978d051756 0xf741f482e30f46 0xa4433782f707c6 0xe1407883830d06)) (q (w 0x318c3164b2f8cea 0x1b7c1664bab888e 0x2cbc60b8bab1a0a 0xdfc1c286230d06) (w 0xf741f4820d0702 0x1adc106c0f107c6 0xb3475f87bc859b 0xb8c3d1820d0f6e)))) (q (q (q (w 0xf741f18203174a 0x37c2106c0f107d2 0x2e9410687c114f6 0xfa41ee83e30406) (w 0xdfc4bb42cd81e2 0x1e9433980f107ba 0x3bc20642e3859a 0xb343d284c9041a)) (q (w 0x836078837f0706 0x25c42e181650f79 0x19cc1bf83850c46 0x80c5d2820d1a0a) (w 0xb343d282e30f46 0x3c41f483e307ba 0xdfc2678d98841b 0x16e400487a50706))) (q (q (w 0xf741f18203174a 0x83444e80f107d2 0xccc06c84b4859b 0x1ade27a801d05c7) (w 0xe0c1bf829f1d66 0x2e942dc80090f4a 0xfa41ee83e30406 0x25de106889d01e2)) (q (w 0xcfc3db82f505cd 0x32c478780f3032a 0x2a2c77e8ad90b26 0x1a8c2dc83a10bf2) (w 0x80c5d2820d113a 0x3c41f483dd07c6 0x2cbe6f287bc94f7 0x29ee078837f14f6))))) (q (q (q (q (w 0x1e8c078837f165d 0x2eae2a685e0965f 0x2e942dc89150bf9 0xfa41ee83e30406) (w 0x1e9c106889d01e2 0x1edc14882f50f6e 0x1f0453d8b2f1756 0x2e942dc87a312ee)) (q (w 0xfa41ee83e30406 0x1534106889d01e2 0x1b9c16645fd859a 0x1ef40ca8aee859b) (w 0xbcc0798ae505ce 0x16e406580ef0242 0x1e416687a7069e 0xf8c1018ba50bfa))) (q (q (w 0x227407883e907ba 0xc9c5ad4977841a 0x13d435b89490f82 0xe0c1bf8977092e) (w 0x1e9c2dc80090f4a 0x2e94106889d059a 0xfa41ee83e30406 0x4e400e46b781e2)) (q (w 0x32c24b84f51292 0x1edc07e8ac70246 0x1e416687a70d6e 0x1e941c1837f0bfa) (w 0x80c5d285b90012 0x3c41f483dd07c6 0x128a166c20d113a 0xb322fec467152e)))) (q (q (q (w 0x16e400487a50cee 0xf741f18203174a 0x83444e80f107d2 0x2d8c11d8dd0841b) (w 0xb3635a862d0c6a 0x129a35ac53318ad 0x1ab475846b78c8a 0x29ee2de88e292ef)) (q (w 0x2a9a597c67b1815 0x1af25b1c8910bfe 0x2e962118d2f066a 0xbcc475805b1575) (w 0x33c37b4bab8522 0x19f475f887e977b 0x10325fbc6831246 0xaaa206c2bd0ae2))) (q (q (w 0x115c59642ab93aa 0x103434f49d588a2 0x144c4924bfb8cda 0x302e19683350a02) (w 0x305e03780671b19 0x268641b8e6f1341 0x32a2631c18910d1 0x131445f8c9380f2)) (q (w 0xad442888e7155e 0x308c56f8966996b 0xaec33f88370562 0x239c65a887f056a) (w 0x29a24b3c8e714d2 0x259e4738967141a 0x94404a82e90225 0xf6c2a58149028e)))))) (q (q (q (q (q (w 0xd8c1b68bf509ca 0x11b4238846f1412 0x19cc41b84950cbe 0x15c45fb869e812b) (w 0x1bb44288673012a 0x25615a82bb0562 0x21fc4ce8f3b1cdd 0x1a4c45f83a11d76)) (q (w 0x20dc04a84c50d2e 0x259c46a88510ce6 0x25647382b50576 0x24a43d38e47102d) (w 0x3aec43f82f71022 0x22fc33988370742 0x21fa089c851098a 0xac60df8149992a))) (q (q (w 0xac40a48e6f05d9 0xacc40187a71196 0x32c07580ed0572 0x52626288bf0992) (w 0xbdc158cca910fd 0xa4415842b380f2 0x22fc33982b30582 0x5244288079098a)) (q (w 0x44e08988d50cfa 0x10fc0a4c5090ab9 0x232c50681128563 0xeb457941138992) (w 0x19bc2738b988567 0x203423684950ada 0x153433988bf1246 0x3f459c885089cb)))) (q (q (q (w 0xae417b887f09ca 0x3afc46a42af855e 0x21a408982ae89cb 0x2fec16042af9162) (w 0x3f45208673123e 0x152e45888e710d2 0x11b420680cb16fd 0x205a206c8bf14fa)) (q (w 0x21fc40887a7162e 0x44c428840d0a96 0x318c04a82af1252 0x22c4473867310d2) (w 0x2564738a69141a 0x44e06c83330559 0x200a157c1751006 0x3646c7440d8666))) (q (q (w 0x1a4e03c88030a97 0x239c37688cb10a2 0x152e03c854a8d2f 0x15d248fc6931195) (w 0x148c25449238bde 0x26760c589a092cf 0x25024d0c33312a5 0x60c73787a70532)) (q (w 0x21fc34187f1133a 0x1a5c0ba88031342 0x11b4416469791ce 0x41c08687a6933b) (w 0xfc01d882c9343 0x1a5c04a482d88da 0x1a5e0c587a6812b 0x16fc2b58d1d10a1))))) (q (q (q (q (w 0x2cb2520c5ab1e0a 0x14d429983ed122e 0x214248bc67708da 0x1a5e2df8a410d2e) (w 0x6dc109831f1661 0x4245d182991462 0xd2c6de4a418d16 0x20dc5bf814f03aa)) (q (w 0x214434b807902ea 0x63407582b90576 0x25406588b10312 0xab420688688577) (w 0x32c0ba82bb10d2 0x138c21483ec8577 0x1a2c2368bd5097a 0x139c15983ec881b))) (q (q (w 0x1a2c20680c10cde 0x20dc7828f010d2e 0x15b401f867708da 0x167c21784b68853) (w 0x25844724a698d16 0x62403c885095bf 0x125401f89a095e7 0x22c433b82bb08da)) (q (w 0x188c5ca864097eb 0x10ac21784b8972b 0x1f8c2298b9497ef 0xf045c7855688a7) (w 0x22467580a4971f 0x80413882571a26 0x2fdc2d3862109c6 0x10d422388e5172a)))) (q (q (q (w 0x10145c087e3171e 0x10a427a8573070e 0x2fd420680951552 0x11b424a8493007e) (w 0x20dc45886770576 0xf1457988688c43 0x1a3c1cd887f12c6 0x245c1d984b91006)) (q (w 0x10a45fa86211196 0x12542498aa9070e 0xaec458867708da 0x1844bc4429812a) (w 0xf14100827104ae 0x2142138c39b1276 0x258c43481891b6e 0x9c4260868f10fe))) (q (q (w 0x9c6401817511aa 0x19c03780ad0df1 0xec43bd83c50f4e 0x397c26084d30736) (w 0x23945ca82710d16 0x26d45ed8ecb086a 0x200c0a9850d0aba 0x2e043f1889f11be)) (q (w 0x15cc01f83871196 0x11b421484c30722 0x273412142719162 0x114e21784528c43) (w 0x114e22985410b4d 0x15cc2298a0d15bd 0x232c28e83871702 0x22c41c884c304e2))))))) (q (q (q (q (q (q (w 0x199c06442718852 0x2904310887e8193 0x6240c2845390d2 0x3c0434b85bf10a2) (w 0x20dc2b682711e0a 0x22c404a867702ea 0x8b40c4845284e3 0x16fc2b58d5f10a2)) (q (w 0x20dc7828f010d2e 0x2da2229c67702ea 0x2494428887f032e 0x21a420b818916b6) (w 0x3b2c19a85590aba 0x227c46f81530666 0x1a9c401832702ea 0x179435d86c10d4a))) (q (q (w 0x19dc5ba845309ea 0x130c46582710576 0x15b645880950852 0x169e03380490245) (w 0x90c2cac0cf0b29 0x1ecc39c85a71972 0x163412086090f76 0x2d9c260839b0b22)) (q (w 0x21a450685590a3a 0x5d444f81c70312 0x188631184f508da 0x21fc598836505d9) (w 0x1e40e88195033e 0x159c46a862110a2 0x15d46af865d0cd6 0x2dd422981750ada)))) (q (q (q (w 0x232c13882bb0cee 0x22c404a84290986 0x111c506855c88a7 0x13d422988e50adb) (w 0xaec33b827116ea 0x22c421484c31196 0x114e50688ca84e3 0x188645884290986)) (q (w 0x21442e689b511c9 0x235443f85ab1b6e 0x232c0ba868b0d1e 0x2dd427a84290986) (w 0x22c433b82710ae2 0x21aa34bc6210576 0xf140918029015e 0xe6c03c8b7f14a6))) (q (q (w 0x14742e684c110a2 0x26d42ac843f11ca 0x11b40ba889f0aba 0x16ac21484c31196) (w 0x9c42b88b7509ea 0x188415d88b10cee 0x1e479142bb8d2e 0x111c48bc51d0ae3)) (q (w 0x17144728adf10a2 0x235249dc5ab0b82 0x188434b893b0576 0x130c465846d04e2) (w 0x2142138c8b10852 0x62c43f88691aaa 0x3cc4d0810f0322 0x29cc2d242bb84e2))))) (q (q (q (q (w 0x6242e28deb10d2 0x9c425884b301e6 0xaec46a856b0852 0x1a5e7278bce8c43) (w 0x11b434b8a0d1275 0x1884087856b1196 0x12cc25882bb11aa 0x22c421484c304e2)) (q (w 0x1a2c1d68a9084e3 0x14cc28b8c6c8577 0x19ec5e9442988da 0xee45e88f228967) (w 0x19c4bd43bb8776 0x24a40da87a68c43 0x25e60c88e6e9277 0x37fa4bdc56b10d9))) (q (q (w 0xbe40db8931052e 0xabe15788689263 0x6545b4497992f2 0x2c5c57282e71cda) (w 0xabc17982c902ea 0x282449d4a4190a2 0x61c1ab892d05ce 0x19ec1798a410302)) (q (w 0x22c441b8979055e 0x11c425942af812a 0xb5c71489528967 0xa1407e88df194e) (w 0x22fc0c4886902ea 0x24b6157887f04e2 0x37449dc32b0391 0x90c4a98e63019e)))) (q (q (q (w 0x237c434828505ae 0x214407e8175113e 0x290628b8b2e92f3 0x2142539c63708b9) (w 0x6545394a918b7e 0x34ec35b82d70736 0x29ce6af85e50d76 0xb0465683650649)) (q (w 0x19842678a090426 0x1bbc3088e5f0cb6 0x10d41cd86410b4a 0xe442b98717078a) (w 0x63403c867b070e 0x29ca192c56b0b82 0x1a44267849109ea 0x1bbc2e088bf01fa))) (q (q (w 0x32c0ca83250cf6 0x2b1c46a81d104b6 0x20dc75f80791afe 0x25e4428869102ea) (w 0x2cb2192c8bf1522 0x3f4091814f1d9a 0x4c22b9ca4113aa 0x187c105825504ae)) (q (w 0x129c28e839b0b52 0x197c22f8471094a 0x15cc1ed8519092e 0x48c0a7867b1482) (w 0x4c62b5818d01fa 0x12922b9cdb51ba1 0x4ec6888467152e 0x105431584410ae6)))))) (q (q (q (q (q (w 0x4c41c38717078a 0x227c46f84530a9a 0x235448d87e3053e 0x2d7c12d81231d7e) (w 0x23946bf826301fa 0x65456380cb064a 0x21444bc807903a2 0x21fc4968a9102ea)) (q (w 0x25413888bf055e 0x17a436040959162 0x2ca40024131866a 0x9c62df8d7e800b) (w 0xe3a0aac155130d 0x14cc49742af87e2 0x19c42b58f46864b 0x15ce2a083ec88a7))) (q (q (w 0x184617f827b03d5 0x14cc05c865b09e5 0x246e2368429064a 0x24b610b82150559) (w 0x19f62b5867d14d5 0x312c760891b01dd 0x19dc28b84c30926 0x103c2bc491b88e6)) (q (w 0x1572044c089163a 0x36fa2d1c5050b46 0x2a8a497c45708a2 0x28bc3f549798a4a) (w 0x2f324eac4f5130f 0x2a7467e4a41875a 0x3d0a535c4b11e92 0x29ce5ea810d020e)))) (q (q (q (w 0x2a4610e8729176d 0x342424e858913e1 0x3f4787890d13e3 0x2fc2551c2f910a6) (w 0x222c554c593032a 0x1af42f48cb310a6 0x2184560852b0d9a 0x217c3b3885519de)) (q (w 0x1a8c73a889310ca 0x96c57187ca95bf 0x2b7c19383730e6a 0x2a8c366833f02be) (w 0x224c43286a310be 0x1bb443386ef1cea 0x3d5c6d583448e6b 0x222c0d08ebf04be))) (q (q (w 0x1dec3b58af50012 0x2b0429583d90eca 0x217c3b3886119de 0x1cd441c88550d46) (w 0x1bbc43288931cea 0x214a0d0c6ed10ce 0x147420d8aa50252 0x96c18383728e6b)) (q (w 0x4a4429819f1e26 0x179435f815f064e 0x1cd44888a9709aa 0x153443088550cee) (w 0xcfc351876710b6 0x2b0428e85b515ea 0x2f8a39ac8671072 0x3d42f4848110f2))))) (q (q (q (q (w 0x244416b8a9709aa 0x163c20d864b0c92 0x67c55283430682 0x2bd42a6886110aa) (w 0x2b0435185b50ece 0x10b46ce488b9072 0xbc41ad8d3c9547 0x52c55184c10cda)) (q (w 0x222c429868f021e 0x2bd419f885b02be 0x219c560851d1126 0x2164432885f0dda) (w 0x224c42f81a10e6a 0xd6e37786ed10ca 0x5843e589d31441 0x101c4b94735829e))) (q (q (w 0x222e0c585770af6 0x125a4b9c44718b1 0x43c4294a21816e 0x249e49387ea95bf) (w 0x722571c6e110cd 0x3a4442f4af38516 0x21a434c8e90963b 0x392c75f885f15c6)) (q (w 0x1a6643383051072 0x2cb61a08343167d 0x1a8c3758e0310c9 0x2cbe4338ae310d2) (w 0x58a2b9c5450ae5 0x16f431682010bca 0x17dc215861f088e 0x15ac6118865179e)))) (q (q (q (w 0x2c17d86eb0b86 0x202c340851d14e6 0x20e434c885b165e 0x19c44338ae3060a) (w 0x34bc35d469990ce 0x224c36683410686 0x149c34c86eb10ca 0x392c52a8b2f0a42)) (q (w 0x2b8c43486a310aa 0x111c59d469990ce 0x215429085271a5e 0x1a8c36683430682) (w 0x295443289a510ca 0x2da6669885a965f 0x1bac5718b2f10d1 0x1bac4494b2f90ce))) (q (q (w 0x21a44338581165e 0x2abc42f4b2f95c6 0x1a644338b2f171f 0xd3c0878be6965f) (w 0x43c4a04b958a3a 0x25cc42c4bcd8d06 0x1664560885e97a7 0x1964336869f097a)) (q (w 0x43c1a7894105ce 0x1a645718869172a 0x219c59788530d06 0x188c4498cd2897b) (w 0x12f442d8699155e 0x12f64338ae310d2 0x12f44a0c6eb10c9 0x16c45c744bd90ce)))))))) (q (q (q (q (q (q (q (w 0x219c25e86eb10ca 0x1a045b444bd8d32 0x2cbe557869f1126 0x2cba5b4c10707c5) (w 0x219c31186710b9e 0x20e434c8ae310d2 0x12f64338941097a 0x1b3234cc6eb10cd)) (q (w 0x220e3518cb11106 0x1aec2f385e91966 0x1414351886110aa 0x25064b985270a42) (w 0x2c72597c2630c69 0x2164262885b1596 0x21a4725869d1282 0x219425e886715c6))) (q (q (w 0x16f4597469d8d32 0x216c52a8d949283 0x219c25e84c5163b 0x1a644328ae310d2) (w 0x2cbc4d78858965f 0x219442a8d2f0d46 0x21a41a083430d32 0x14844d249af95c6)) (q (w 0x149c5534b2f89f2 0x2cbc4d74b8f8bfe 0x21a434c8865171e 0x27dc2ae49af95c6) (w 0x21944d78882965f 0x219c57188690d32 0xf94216814c9107 0xb9c26081d91b0a)))) (q (q (q (w 0x2f341a7810f0cda 0x12f42628bd30a3a 0x1a0c34e869910ca 0x2c74433888310a6) (w 0x1a644328ae310d2 0x19bc27886b2829b 0x1bb442e41d98642 0x36fa0a6c867029a)) (q (w 0x124a25ec6771e6e 0x12f428b8325016e 0x20e468e87c50f82 0x1a2c2b582bb0cee) (w 0x11b42618e710b7e 0x13ac33744f18b56 0x2ee05b80bb0976 0x139c20680c10cdd))) (q (q (w 0x11b405d8493092a 0x2ee2b5868b0cee 0x357a060c68b0565 0x36fc159c3ed0bde) (w 0x1f143e080bb0182 0x15ac41c88651a3a 0x202c73885bf0b72 0x13ca206c6770b56)) (q (w 0xfb42a0812f0192 0x326236848b0912 0x17943518a550d75 0x324244c6770aea) (w 0x1f143e081070182 0x16fc41c85ab1a3a 0x39c42b585b910ca 0x280c728440d881a))))) (q (q (q (q (w 0x139c206886889cf 0x34743e287c11baa 0x15ac33b883910ca 0x39c42df85b90d16) (w 0x10362d5846d1016 0x103620684f110b9 0x1ad42498c4b051d 0xaec25e8517064a)) (q (w 0xa3e345867708da 0xa72278c00d0175 0x208c337861f0416 0xec4275853f0b52) (w 0x1a2c2368c4f18ae 0x2dfc41c44eb87be 0x1fac639853f82a6 0xe5c24a80cb0076))) (q (q (w 0x202c27884eb0f82 0x21742b5867708da 0x171429f4495851e 0x32c20587eb0aea) (w 0x36fc1f68405091e 0x15ac33b846d092a 0x11b4520828f10ba 0x27dc1dd44958d16)) (q (w 0x20e403c89bd14da 0x2174345840d08da 0xeee43284950986 0x6cc21785470c3d) (w 0x1a2c25785a50b3e 0x36fa257c5c50ad6 0x161c14d83ef0d62 0x1bcc2d0876900e6)))) (q (q (q (w 0x3a5c03780670bee 0x103423c8855078e 0xe6c0568865088e 0x15d42f28c73030a) (w 0x1a2c26083ad0192 0x2174257810708da 0x34743e287c10986 0x171433b856b092a)) (q (w 0x41c064429b8776 0x130c42e84890193 0x1a2c27388690182 0x34743e287c108da) (w 0xa6c33b85c11baa 0x12221ddc80b0ad6 0xa3c05d885d07da 0x139c43480c10776))) (q (q (w 0x1f143e0846d0d16 0x19dc2e08dd51a3a 0xa3e405856b0536 0x36fc064c0c909e1) (w 0x58c0c985ef0af6 0x3042b586771016 0x34147829b0b82 0x15d406483ec8777)) (q (w 0x19dc40583bb0be2 0xa6c2e080c10ad6 0x7444d483c48193 0x2e140ca839b00f2) (w 0x15ac2c088691ace 0x125a1ddc5c10c46 0x268c0c984f50076 0x357c2bd85e50be2)))))) (q (q (q (q (q (w 0xee2e0856b0cee 0x1dcc10a89ab0e7d 0x74c0e888530796 0x6540df85f70756) (w 0x1c5c56a859f082a 0x1041d88079078a 0xec1c383970f82 0x1604236849b10c2)) (q (w 0x3242e0856b0d16 0xa6c14788390776 0x1f0201dc40d0cee 0xa3407440c9820e) (w 0x54c0cf82d710f2 0x3cbc090812310a6 0x12e4405885501e6 0x11e41e2839b074a))) (q (q (w 0xa3e03c8387081a 0xa6e087868f0981 0xeae03780670df1 0x2cba1ddc9f710b9) (w 0x2922244c4f5086a 0x37da24acb8500be 0x12be16b82d50e62 0x6542b5836715ad)) (q (w 0x20e4132807703a6 0xf1a1b3c8650d22 0x158442e44e780ea 0x11b425b44898912) (w 0x357a275c681098a 0x1dac2c344f18be2 0x15866c3858c8a7f 0x36fa34cc90917c1)))) (q (q (q (w 0x314a34ec5410a8a 0x24401647c58a0e 0x1302016c26f02b6 0x289a137c66d05c2) (w 0x170406042e18712 0x208e77186ce8183 0x10dc365841d0781 0x10dc2ab48838a4e)) (q (w 0x349455349a98a4e 0x23b44a4830b0d76 0x171468e49af8d46 0x25ac23f4a038ad6) (w 0x2cc66a447f81be 0x56c05440b389ba 0x29061d88c78944f 0x39c42df8a031071))) (q (q (w 0x2b8e4fb855a95ab 0x1f2c0ad80a9086a 0x3cac1ec4b1d97de 0x2c3c03787030fd6) (w 0x52c21a833f078e 0x218442a815b0152 0x2e3c71e87ca971f 0x148429387f110a6)) (q (w 0x1641cd80410a3a 0x9ec58e805d00a6 0x2c76029805915aa 0x164c1e58ce71049) (w 0x224c22387f110a6 0x218442a8b1d10ca 0xec442f839b15aa 0x1f2c13f8a268fe3))))) (q (q (q (q (w 0x26f421a844910ca 0x1fc441c8079078e 0x14c02c839b15aa 0xa6408482ec80b3) (w 0x2f4425d47f18d1e 0x206c05b8380904b 0x532275c4eb192e 0x14744ea414d8d22)) (q (w 0x14d428c8dbe944f 0x289e2718a2710ba 0x319a064c10d0191 0xed2513c46d144e) (w 0x3245fb84b900b2 0x219c13e85cd0c82 0x8e46c9405990ba 0x340c65885e70a42))) (q (q (w 0x16443288931582 0x25244d185e50442 0x2e044d488390f96 0xec1cb885f051e) (w 0x219c206886110aa 0x122427a8387029a 0x11b46338a2710ba 0x15640a989ae8077)) (q (w 0xb641458ec680b3 0x14846598af505aa 0xec5fc428f80b2 0x324794403b88da) (w 0x1dc41c38397185e 0x1bbc4328cb1067e 0x11b415d885f02be 0x36fc0a68867081a)))) (q (q (q (w 0x1f2a244c03b0a2e 0xf0403a843513b2 0x3c741c3839b078a 0xec24484930922) (w 0x534433840d08da 0xa3c56f403b944e 0x27544a48527066a 0x13d428c885d0fd6)) (q (w 0x194425d80f318f6 0x289c01d83ef080a 0xee236886110aa 0x2bd442f85f90bd9) (w 0x12ec65987ad0d16 0x88428e8521176a 0x218442a89a300b2 0xa3e52a894908da))) (q (q (w 0x12263bb876309bd 0x12ec28e8a5500b1 0x218414788530d1e 0x137e42e83ef08da) (w 0x1a8c26f89f716ed 0xf6c23684bd10ba 0x11b425e44df87be 0x16225ec3df07b6)) (q (w 0x27dc08f47638a1a 0x137c07984bd10ba 0x1dea25ec03b0196 0x3b2c03784df95f2) (w 0x218442a8dbf0826 0xfd414749d582a6 0x156462985271346 0x12ec347885309ea))))))) (w 0x32c08f80f308da 0xa3e3f581530076 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1324106122894049299),(4,66527433515093),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496796),(16,2147663877),(22,936860885364105361),(29,65289927318507357150896180),(30,9003056067342853505173),(44,4685950429615350317108),(47,140203907670151),(49,508963937195270151),(50,47831507533831),(57,1040433780048076967),(68,1044929682556952708),(69,32039855016569794759639046),(74,139649050722388),(75,9076838540038198648975),(76,113260906021007),(80,7181353014),(81,7674566190327542120583),(89,2150170652589545835751205056823317),(93,571994494808431418821982707844),(95,1491011),(96,132506655056079),(98,9187514498681872752846),(99,41543324348218522390642658449754120375),(100,968372886065676340),(114,1080925488924762133),(116,207993875794555023565875363844),(120,1335409),(127,14647106643980540108804),(137,3557064733),(142,83015275544584),(148,1013431976379195575),(152,62128581353501),(159,468412297619251205),(160,3837206520499544596488),(162,8191336241416805433486),(164,53331683287072),(166,16711581748),(170,6509797393),(177,73753182904654541010337960),(178,508963389251969065),(179,549493036716564530),(180,1071984270166646959),(181,131406002446470),(190,1315075283132653572),(191,1315079681447600132),(201,810742502202318980),(208,8486515682787122143284),(212,262460819745340580137078677510),(213,10847144907794660253702),(214,10847144912193109417990),(224,819750800968704134),(225,1035923583082487942),(226,1035927981531652230),(228,2150098843603716459575852614696964),(235,58829375463477),(236,76775866442615785679896731),(237,136355549806719),(238,549493036447842323),(239,508963935651946513),(255,1806001728584532012),(257,968354193227153521),(259,554003234286264358),(260,34088551882759),(262,80273342496881),(263,46733270949908),(264,262474118076930293647676858374),(265,102266259734690),(270,88255421988844984502124548),(274,66800826099900788803485832),(276,46732801359901),(287,30239925592079),(289,30240126828564),(293,860289795288826018),(295,1108013067185864867),(304,1008906931979452512),(308,33853833920188962826453008),(311,74357129229051205103542439),(312,66523675041828),(314,9187518997881305768086),(315,102266460979345),(320,1787996129121157170),(327,4503242166797962290705150939766836),(333,999917328870719671),(334,837769598330101906),(341,3394583748519789887508),(343,1459212464192790532),(344,6510190624),(345,73753367367587282646843597),(349,8523409190731657134287),(350,846777897163456660),(355,572010485164728352),(358,2495016187738405515017794103967772),(365,999887088206897294),(368,53332018872397),(369,6174449693),(370,9002961468658854166676),(371,855785096552431766),(375,46732801212438),(391,3984911079677370925084),(398,67076383744045),(400,9076897086833086128283),(402,9076811514592278274198),(404,14905446626656480772125),(407,32989308690452),(420,9076626847213796294806),(421,12819202210),(427,105015642783906),(428,1148522920622260386),(429,70126184053331282006892596),(435,39881667659021291904176260202029809681),(442,80273342496835),(447,887298196832829572),(448,896305396087570564),(449,950348591616016516),(450,124804368744580),(455,1459212463857246212),(460,116561924366468),(468,495453140528324615),(469,218257487446025),(473,9076811516241478590614),(474,126457663250566),(475,1035947224662728838),(477,123157382332449),(485,69826370822199),(492,15053020595190753755202),(494,923326993851793540),(496,572024229798355023),(497,932334193106534532),(499,4169432579004298559535),(500,986377388634980484),(501,51682885427219),(502,119861063303365),(511,116562259910788),(514,9002984002601856114836),(518,7933059317379904643124),(527,38387453479846891496267846),(529,1842030525603495980),(530,69826572378191),(532,68010158000122907168260244),(536,77077212323189069018562710),(541,46732801130504),(550,508963388580823108),(551,2271892347914856037619194541916176),(553,136904701411492),(556,8523374642),(557,131956429430928),(558,1071984270166769830),(565,14351972260597132320786),(571,981902380739747986),(575,262471096758649569837196681222),(580,2576128491365168170659189658984502),(582,118209782366374),(584,990910679573102740),(586,1148550411634524366),(588,34088551882774),(599,118478493705750165850341382),(601,972894630655205523),(602,50581561843732),(604,999917878962077846),(606,65289927318521103193727028),(607,119859049816219),(614,5704925189),(620,92364681314325),(621,2150173130585244568318257590927387),(623,262470492037476332792990326788),(624,572007736318550042),(626,9371981886633818906665),(627,57179973926929),(629,75263823593770421912248452),(630,6510256195),(631,468400752277372935),(632,1099010815733301421),(635,123314344747336099095494722),(637,1010193228122421062063626649629),(639,455617248347862551842549194846),(641,1823994134915096582),(645,508960089374457885),(653,968375087236792470),(664,311992929939422362203222278210),(669,8301967182756507205777),(670,131948576833633),(671,14647183215071488213062),(673,1085495065894527139),(677,53329871052829),(688,18777455066105986574615505611329585196),(692,26106183779),(694,1143983582168752220),(696,609133602644441471966393999392),(697,122609976647877),(700,129757942939812),(703,172881056005563541084852520398541734068228),(705,3874280177923510427670),(707,11953958580309893677126),(714,1787965339506745350),(715,67626206666772),(717,67077793030189),(721,53332018831392),(723,2617507847),(745,103915861745684),(749,100061262823477),(750,32038674249289998237212676),(751,21103786615273720540303786547010330679),(752,4649047937567345532983),(753,468430992672546863),(757,65799361937179488720926154768555393065),(758,1639371844329504812),(762,131957301805228),(766,59379735519302),(771,13503521126143398363182),(772,13503584177088541343790),(773,13503584176538181550126),(776,8892375578158698905764),(780,1148555360443424943),(781,1144046262788341934),(782,1080995317645164718),(783,1144046262788145326),(784,3691249671),(792,34156139369251540314693640),(798,1121520564177281160),(799,57180980633668),(830,9187550532977522884710),(841,1143983581094649897),(843,609136625549358428175966994583),(844,3837386691972967055367),(846,1004420928095289396),(848,8214690355266556165292224770646037),(856,74357940935341591244529842),(857,139654822838458),(858,74357239927539943622721671),(859,67625804152854),(866,122106193763040056035655730),(872,572019281593229374),(873,9408938487307757568178),(874,508967238012370989),(875,9408961000904961892502),(889,1751936540138848260),(890,436895898602283028),(891,1769950938648330244),(892,1787965337157812228),(893,136905037242564),(894,1751958533056086060),(895,1823994134176776196),(896,3318039),(897,1842008532686258180),(898,7748447747163028619411),(899,609136625549358436972127133833),(900,9408839395470833008723),(901,3186967),(902,3252503),(903,25994340335139282386731012),(904,73752777022235678772707524),(907,57179973910569),(908,108308875436111),(912,3318049),(913,3350817),(915,3219749),(916,3252517),(918,3350821),(919,3186983),(921,3252519),(922,8301845569618615631913),(924,3350823),(925,1769972931565568044),(926,14646976032994075500562),(927,1783483730447679532),(928,9408947486809692741782),(929,1819512527466643500),(930,9408695262688423854230),(934,3285297),(935,14352044320389790793794),(936,14499618272979467206722),(937,14794766178158820032578),(938,67076719550524),(941,3187007),(945,4685950429615349989405),(946,3350847),(947,549501284328996941),(949,3252549),(950,3318085),(952,8302003224201265709204),(953,3252551),(954,3318087),(955,14942340130748496445506),(956,14647120165776485146642),(957,14610298737421724516418),(958,14757823148216879308818),(959,15052948535398095282194),(960,26643054691),(961,46730720731144),(962,74357498236005667501957255),(963,26374619235),(964,27112816739),(965,3219805),(967,3285359),(969,3318109),(973,3318111),(974,6510329885),(975,73752592545788292178264270),(976,80273342496875),(977,756685010740740136),(978,954843394345042004),(979,1143994578694602878),(980,1080944183911415920),(986,963850593599782998),(987,819735405523927094),(990,1035908187637710950),(991,1008886589873487968),(992,810728206269186100),(994,53332018855965),(995,657604719426961424),(999,46732935602205),(1000,8523251547150365327510),(1006,4169432579004164341805),(1010,51682885427238),(1011,628947897750361596845895565510),(1016,968375087236694163),(1022,9076798001593164652694),(1026,136903694672041),(1028,16108069005),(1030,1121517267924459668),(1032,1121499673590669445),(1033,77076990962235442539315332),(1034,9003029029250871361628),(1035,1121500773102297223),(1037,1121518367436087446),(1039,9187550532977523703905),(1040,7583998029),(1041,110621398517234025747955790),(1042,609131789255712075312540549152),(1043,14647097636781151133702),(1044,972894630654484501),(1045,14647106646730057334788),(1046,1121514519010779269),(1048,7933059317931674083356),(1050,544758000333941088814342766726),(1055,2150098844208105591415721020260358),(1061,47832446869511),(1067,1117012568181407864),(1073,47831507435527),(1077,25390246427791075900964868),(1078,8560329705973257527462),(1084,468396903785209861),(1089,4686022491057880162372),(1091,15034196175),(1093,73753330478607130955161733),(1095,314470623664994976676175855620),(1096,508963938873499696),(1097,8855473082259450224692),(1098,468400752277233669),(1100,544997684566949905),(1102,1116972980930379896),(1104,2150158270771006118239077111218180),(1109,1842018981268070406),(1116,441403896880578610),(1122,69825297244231),(1127,6107603004),(1132,8302025743299115614368),(1134,7181320242),(1136,127005875413142),(1140,56631157776466),(1141,140200014946454),(1142,8523595838),(1143,3910993502292410744876),(1144,11215841098488869093385),(1145,69825297276990),(1146,46733271195701),(1147,46733271162933),(1148,6979870728),(1149,56631157776406),(1150,1071984270166614182),(1151,47832447057940),(1152,572024230469492798),(1153,64383048409795003325096029),(1154,51682885484599),(1155,50583374045204),(1156,468430992672219143),(1157,1143983580289343538),(1158,572017632124526614),(1159,136350247354464),(1160,262472306053458114634320543810),(1161,4464621033075656753200),(1162,1148519072331612183),(1163,609131486839312319119939149856),(1164,954875284410507429),(1165,1013430327111753908),(1166,1148555359906676919),(1167,1144037459110567977),(1168,2150175607069896729350564233797636),(1169,9003096603038974582980),(1170,262470492037476332793191841836),(1171,810701265549566004),(1172,9002970478057333629075),(1173,727940178934492589958258294790),(1174,29140346839060),(1175,8302016732799110881332),(1176,8560329686181041479816),(1177,508966138500735047),(1178,69825498669118),(1179,126455112474729),(1180,382843355278901268),(1181,17613609734229285804612571495567343620),(1182,136901412503606),(1183,7932928714643804045462),(1184,508966136889843753),(1185,69825498357789),(1186,1099005867595169901),(1187,508960090381090833),(1188,8523579452),(1189,1121531561642492073),(1190,846777896760828064),(1191,136903425769556),(1192,83016819294246),(1193,32989040255012),(1194,46733808017444),(1195,628941247698974383220416757902),(1196,29140413874205),(1197,6174507059),(1198,414377898989232148),(1199,3557179421),(1200,62128917299232),(1201,3691421725),(1202,2271904730338006202848682145497134),(1203,436896997912920086),(1204,34088551882790),(1205,32039670540121858879045636),(1206,149741855825782718108185127149784916967428),(1207,262470492258846274375257702404),(1208,9003092099439347204292),(1209,62128917299285),(1210,9002970490152766119957),(1211,77078097897519443577839794),(1212,38387195238940656766623766),(1213,1044962120432017574),(1214,42374132388109499931057606114581168198),(1215,105007051849766),(1216,62128916791325),(1217,91812912316438),(1218,8855482114753244528773),(1219,810701265549623348),(1220,1099005867595432045),(1221,108308070047826),(1222,139646432895029),(1223,1098979476296319149),(1224,980486898419940586668159139869),(1225,81919790981188),(1226,9003056067339631935580),(1227,50583239565348),(1228,508963939007643716),(1229,15905841244),(1230,1121514519011033236),(1231,75566866777478066511241399),(1232,1144032512986611838),(1233,8523710556),(1234,62128917299292),(1235,122105344938054601393897476),(1236,69825498677327),(1237,69822679752751),(1238,90713266470932),(1239,4685950427965948330012),(1240,414377898519330836),(1241,468430989786751023),(1242,62128917282848),(1243,8560329651539981877303),(1244,116554742866004),(1245,1148555905367113890),(1246,62128917102633),(1247,109408991060009),(1248,572010484829044791),(1249,30240126844950),(1250,7342691439533838475398),(1251,72542264363739312596639814),(1252,22541464928263),(1253,62125628530726),(1254,139646432878613),(1255,1080933737074270261),(1256,10133700616),(1257,12080291861),(1258,36225600942385836391919441189546418185),(1259,59379802611732),(1260,8302034753247350751377),(1261,53329065590801),(1262,47834259308599),(1263,119311374647393),(1264,67076383940677),(1265,277331515939624790701357154348),(1266,2109534022582507853437706254204932),(1267,8855193813450471309344),(1268,100061262823445),(1269,103366375415977),(1270,9003002017000365522965),(1271,6174695484),(1272,2576138397908276694651119551832086),(1273,100062068129825),(1274,46732935602212),(1275,98962556485665),(1276,57179973926953),(1277,50583239688245),(1278,55617339782627599774916695),(1279,604181237950603217833564741682),(1280,32989040254996),(1281,127008022798471),(1282,53332018855968),(1283,468430991934390313),(1284,103915996954786),(1285,53332018757692),(1286,139646433239073),(1287,9002857885867424759941),(1288,756658069954011176),(1289,53332018757661),(1290,9002839869819446468756),(1291,46732801359908),(1292,131948912222229),(1293,53332018536477),(1294,9076811514592278274246),(1295,11275468809),(1296,73752592523266994365194387),(1297,4685981958111276490793),(1298,69825297104947),(1300,9371909852130196578344),(1301,855785096082620477),(1302,436900846605959197),(1303,53332622934045),(1304,75566940623001156706558099),(1305,53332153114677),(1306,100061397295158),(1307,74357940935341041152909458),(1308,1143983580759367762),(1309,855787295642878097),(1310,1315084628981489668),(1311,123315119627687931564097602),(1312,8523368657784918950023),(1313,47834460635158),(1314,9371954865036054929461),(1315,4021858607171692167176),(1316,117661570228358),(1317,131948911960085),(1318,29139205685253),(1319,14942159954874275610630),(1320,50583239622685),(1321,468430988847120391),(1322,98962556821556),(1323,391851654179504150),(1324,1044959372659425413),(1325,47833453879334),(1326,828761849185075333),(1327,57180846399558),(1328,1143983578611621938),(1329,9003056067342384013476),(1330,134155989524643),(1331,68010194893611054185111712),(1332,574474002033400409435856822470),(1333,42207857218949957066952125215829057702),(1334,508963939007627272),(1335,57177826205734),(1336,9002984003701568995476),(1337,74357461301979627019059332),(1338,67075914039325),(1339,2150170653798360943369593620054020),(1340,572024230469156911),(1341,1117024657037140009),(1342,1121523864994226360),(1343,495453140528291910),(1344,4058752127208035762198),(1345,5839167517),(1346,508963937195270152),(1347,46734747344916),(1348,7674696811210752532616),(1349,572024230469492830),(1350,136904701427878),(1351,391851654649405462),(1352,1416241617112200621563066630926694330346307588),(1353,2150158270771006118243477641109550),(1354,9150553435095270719608),(1355,7248535643),(1356,5704925213),(1357,40878649505574645177769134382422311078),(1358,1144046262788087982),(1359,314470321470415540720478142508),(1360,468430992404308006),(1361,15436669071),(1362,4058752127206894788649),(1363,8523726942),(1364,3732416491513850039565182500003910),(1365,609136323133165828765366542398),(1366,4990044750645151858460540009832620),(1367,136904701575352),(1368,508963937061052424),(1369,8781505959783715618961),(1370,7248248891),(1371,69824693108765),(1372,2751643668),(1373,1148519072331612326),(1374,1116993323036344440),(1375,9076843046387410083975),(1376,69826572509278),(1377,1108016365720617126),(1378,5030646720749089049756153724919879),(1379,47832447131668),(1380,1022420481855627428),(1381,572019281996030039),(1382,122604070248551),(1383,1022418282630906004),(1384,130303671771268),(1385,1085495069048594558),(1387,614092012815738930976992337937),(1388,56630687973398),(1389,495453140528324646),(1390,74357129229057803783684231),(1392,76775645059166702662844566),(1393,810701265549525044),(1394,8523251547150365401238),(1395,69825297080375),(1396,4685981960860727042096),(1397,74357940935336641697374386),(1398,8191183131675536392342),(1399,4685981958661636546598),(1400,5839044627),(1401,2150098842696874520912291057254404),(1402,8523726910),(1403,752191854459879465),(1404,1787965339640979460),(1405,846777896827879487),(1406,123314603042287727034376258),(1407,22542136090629),(1408,117661570228375),(1409,62129588469808),(1410,423386197419933718),(1411,968371786755506323),(1412,279253416822448149),(1413,50583642480660),(1414,47832917008403),(1415,4161200147),(1416,14429905077),(1417,1117010917235556406),(1418,572010485097168925),(1419,12818825270),(1420,1098981675453816996),(1421,463918594536169494),(1423,1824004582758588422),(1424,123314603042287727302688800),(1425,3837386691973973729321),(1426,1080933736537448515),(1427,1117015317564457080),(1428,6912925715),(1429,391843407506776071),(1430,314468808837270880602240155676),(1431,810701265415307316),(1432,7932955736241568268438),(1433,1107989974220185750),(1434,508960090381459488),(1435,62129588469840),(1436,2751725590),(1437,4685981960860727042128),(1438,876604),(1439,32038784983802034472189980),(1440,614090803299713617019624882336),(1441,4649056922774018572332),(1442,876636),(1443,53881573171255),(1444,6174507067),(1445,6174498845),(1446,21103644531929143198848045331077283846),(1447,9408965508355497582782),(1448,1117010915222388856),(1449,69827176046639),(1450,468425493705162760),(1451,9999482888),(1452,2576143350271125651360332959236112),(1453,1098981675453816980),(1454,3837386676580274069545),(1455,30239858483222),(1456,3959857188),(1457,572019282062991408),(1458,1008859098793811989),(1459,468430992672809039),(1460,7933032285888549273732),(1461,571987392802971689),(1462,96114288681857373186736174),(1463,31434395847454167855718408),(1464,8523702366),(1465,69825297096763),(1466,9003002018100078477460),(1467,572024229395554336),(1468,468427692862652424),(1469,207993875794555024665588318212),(1470,108312969494662),(1471,2751725588),(1472,57181114761233),(1473,30239321489415),(1474,140203907670214),(1475,13429779186393918570540),(1476,9003002018100078084165),(1477,968378385771700374),(1478,999917878962077719),(1480,7342659926432953974919),(1481,572024229395554366),(1483,69826370846779),(1484,73752740119740881854677140),(1485,33539064520742),(1486,277331515939624790701357154365),(1487,277332120402588641210264829996),(1488,6174761020),(1489,8892375605650314944687),(1490,67959256018281958239479837648251895837),(1491,9076798001594171441302),(1492,752158315127275528),(1493,140200014946439),(1494,999917878961684551),(1495,495453140528414807),(1496,47832446959624),(1497,53332622442525),(1498,122408425186410819356295234),(1499,119688342092277903713206338),(1500,1004420928631717972),(1501,54432000286740),(1502,14499438108649581494276),(1503,9261364504478491115668),(1504,9076798001593969721415),(1505,9076798001593969074199),(1506,314470926154758343860876230711),(1507,959366236432547868),(1508,9076838520244908998791),(1509,7859209291242790887558),(1510,136903627563186),(1511,609136625549358428175966994566),(1515,7674638264415596716172),(1516,906210194015744717419274641447),(1517,468427692862636064),(1518,98531291680774055686422596),(1519,2990405),(1521,17614360195764928077450771906454241284),(1522,3837386685927398170694),(1524,7674638256168252850309),(1525,6308945939),(1526,140204444541135),(1527,6510329873),(1529,92365218553896),(1531,1076479072627450006),(1534,1099002564899086405),(1535,609136020532996765652402487430),(1536,74357424381469331744276614),(1537,62129319985231),(1538,445905846972022855),(1539,311992929976338370547801489474),(1540,135805256892580),(1541,32039965665502442018947101),(1542,14647174208971610841094),(1543,9003096603038974386349),(1544,131952670613609),(1545,47832447107091),(1546,1099010816069132452),(1547,257522661627167861782427795465),(1548,824251100920053800),(1549,959367887847833733),(1550,9076770979996407218326),(1551,1121523314097315975),(1552,6107603012),(1553,136905171460193),(1554,75264155684703894810968198),(1555,572019281391935567),(1556,262471701406067351385574752260),(1557,10810269458237556883522),(1558,7010609527006506008721),(1559,62129386848273),(1560,69824693051421),(1561,62129386864657),(1562,67075914219597),(1563,53332421566496),(1564,52232909922324),(1565,2662693),(1566,5839020087),(1567,5704802357),(1568,1035927981732978822),(1569,1842020080779714564),(1570,9224480056519031406770),(1571,1126036811544150194),(1572,131957301805245),(1573,9003002018649834406021),(1574,9187469459386929922181),(1576,53332018438166),(1577,53332488618013),(1578,828762948898160788),(1579,9076798002144061571207),(1581,9187577554024525136041),(1582,72846340682231216505757705),(1583,549493036112338997),(1584,67074706038837),(1586,66527634972742),(1587,990910679573217428),(1588,69826572509251),(1589,279807395243378250361749012486),(1591,66528037576771),(1592,5839020054),(1594,544974042382540808),(1595,8120721449),(1598,4686022496006420889647),(1599,10805313564),(1600,490949539357368390),(1601,9408695262138332397718),(1602,73753035303675407981904021),(1603,1144046262788145329),(1604,12550840489),(1605,2147647505),(1606,9076770979996205965462),(1607,9408852905719624155286),(1608,14227628085),(1609,47832447131680),(1610,436896996301971476),(1611,1121518367436087431),(1612,8744680027829260558468),(1613,9076838537839242788999),(1614,8523251547150365376678),(1615,73753035303672658598854788),(1616,9408884439714182652111),(1617,12080816263),(1618,2147663889),(1619,47832917008437),(1620,47832447057928),(1621,53332622925904),(1623,9076770979996205891767),(1624,69826572509246),(1625,2576128490155799620174094440783916),(1627,47833453936695),(1629,127006882062505),(1630,549501283926122566),(1631,3837359668177857462295),(1632,131956831363177),(1633,20272877106370138091793196425368715270),(1634,9372026980360896495785),(1635,9003029034199143522468),(1636,1080990362929848399),(1637,50581092057133),(1638,5172633493308612027649046307143830),(1639,136347495604245),(1640,572010484829167638),(1641,69826371133527),(1643,53332153114644),(1644,1099005867930714221),(1645,4685981958661636636759),(1646,495453140528062471),(1647,14610330271413866733609),(1648,544994385696464934),(1649,15944260919304),(1650,53332421533776),(1651,508963937866604583),(1652,999917878961823879),(1653,999917878961578119),(1654,1040455223477985427),(1655,69826371084375),(1656,2576128491667288936085707345477676),(1657,1022438075987951764),(1658,21103786620222155856239404744622260228),(1659,252559716987521837668862312452),(1660,262463237744553761983627837444),(1661,14905212431228647825414),(1663,32947139568993738032529436),(1664,19948899517284195091136516),(1665,508967238012510256),(1666,1008926177124515936),(1667,262470492037476332790507159556),(1668,4058752127205888016406),(1669,4058752127205888040982),(1670,572013781216305199),(1671,14227513365),(1672,2150173130585465956269840052797468),(1673,549710667369995814319500083332),(1674,163426221028544491710826299398),(1675,14610298739071461736514),(1676,4686022496006420889679),(1677,74357498236005668642668679),(1679,119687567288493311217205314),(1680,5704687645),(1681,77078245444448234050519202),(1683,8117526774614708363397),(1684,9076870067985173766183),(1685,262470492369517728868474404903),(1686,4990062091780815668180820811907206),(1687,34156176199688194714189870),(1688,382836208453361669),(1689,9187491977934352736390),(1690,130857387352233),(1691,53332018872340),(1692,69825498636350),(1693,7248511027),(1695,117661570228361),(1696,81917307691044),(1697,140203907670182),(1698,9076870068535266394247),(1699,1010193228048634083570570797104),(1701,32040297801484556246286402),(1702,463904850171043881),(1703,4464575966839121977352),(1705,391843405895991315),(1706,463901001746030614),(1708,4685972946511357853718),(1709,51683154124870),(1710,69825095983174),(1711,1099010816069132484),(1713,38387158331941710465400836),(1714,30238717411347),(1717,33853944816841031409844268),(1718,1103486374659940518),(1719,972895730301067359),(1720,129757943079075),(1721,1315111018065862660),(1722,9076622340864583655447),(1723,3837386689776091324457),(1724,1319612968828518444),(1725,7248502869),(1726,1112492474403037348),(1727,57177826205732),(1728,311994441502579288907440308268),(1729,4501446958981254275122),(1730,126457663250599),(1731,279808000370424893023302664236),(1732,8523710524),(1733,508963389252026455),(1736,89618654298214),(1738,572019281593335895),(1739,14966317166),(1741,62128917282845),(1743,69521425910060841983803542),(1744,17614360195764928077464284904494039061),(1745,3173137251242355195924),(1746,468427692728123400),(1747,1148555360443678942),(1748,876629),(1750,1824010627858006032),(1751,262472304688200871703444946960),(1752,549493036112338963),(1753,7248240693),(1755,468430989786685476),(1756,2190762707686417882119095995187244),(1757,12684320853),(1759,981897982156111924),(1760,855785096552431751),(1761,8523210791),(1762,17614218290707897049534109230584750124),(1763,981897982156128310),(1764,1035947774888738918),(1765,10804756496),(1766,17113677920),(1767,123151745458197),(1769,139646433140757),(1771,1099010815397568681),(1772,756651470199521301),(1773,981897982156013608),(1774,819754093932625941),(1775,727940178971584252433408524311),(1776,50581561843748),(1777,47834259185671),(1778,127006747828393),(1779,123151745523797),(1780,1143983581094977621),(1782,418881500093194260),(1783,810726557068197904),(1785,423388948615282714),(1786,4169432591649823129647),(1787,10847144917140509089798),(1788,131956831232041),(1789,468421095188398085),(1790,572010484829167648),(1792,1008854150991282196),(1794,74357830281905344559308966),(1795,9150598490336890331256),(1796,9150337241971252297848),(1797,73753035303672658129092740),(1798,9113736524086650511524),(1799,9002826355171669590164),(1800,136904633729126),(1801,1076490610653593680),(1802,572024227046481959),(1803,18777455063624665444250617059949461508),(1804,73753330478607132834496644),(1805,1476558855),(1806,574473998380395573308752715798),(1808,9408915964910768808070),(1809,75264155684703895750516887),(1810,262471398990104467996261335084),(1811,136347495407669),(1813,311992928758700120052307689494),(1814,2555846079644826301157929310846998),(1815,1108016365720617129),(1816,1040432131183337622),(1817,76775645023116464361906326),(1818,1044936280432255139),(1819,17614360195764928077432756408097587204),(1820,38387859393796452441759781),(1821,596757225156310956348273868950),(1822,57181114777617),(1824,4990064567963310287404147288637574),(1825,53329065574417),(1828,8818399452329718177942),(1830,46732801286166),(1833,8855247895680609230900),(1834,8855473075661977755750),(1836,628947897750361596845895303334),(1837,10773281375254831497220),(1838,9150620954450769625110),(1840,508967237542346793),(1841,29140413947945),(1842,1130507972356915350),(1843,4169459613796068098093),(1844,238718270792957957),(1845,1080956277666685031),(1847,1144014920800567422),(1849,9372026980361433440425),(1850,8855473082259047522356),(1851,1080963974248079414),(1852,1080962874736451636),(1853,29139474219027),(1856,8560307184677793996933),(1857,136349106503713),(1858,92365486620705),(1860,5963285945831363350983996258435077),(1861,508963937866588197),(1862,571983915489803958286568579094),(1863,3763527634444456624148),(1864,8560329651540653170743),(1865,9187518950046777925687),(1866,62127776235561),(1867,544997684701659216),(1868,47833252274185),(1869,136347495342101),(1870,468418346275315733),(1871,1747442840008957956),(1872,468418896635412488),(1873,13958232730964579545593444893926244356),(1874,97926828689896449576599556),(1875,51683154124822),(1876,69825095983126),(1877,950363987329343654),(1878,8052379075887457752606388582162453),(1879,136349106503689),(1882,9261364524272049627332),(1883,1946337297),(1886,56630687752230),(1887,56630687752233),(1888,98966181159044),(1889,515036255277526834930159779856),(1890,122106193731488467680346156),(1892,126450683093025),(1893,53331481591837),(1896,131948912320545),(1898,572019281996005463),(1899,38387564205356124442271766),(1900,81919455191081),(1901,9408695262688422813719),(1902,15089828501748629823497),(1903,29139809861637),(1904,17046528094),(1906,110621398472192531379150926),(1907,1301576577401798660),(1908,1463706163987136516),(1909,572019281996005459),(1910,88859885128365020432220200),(1911,2150158273491163044391432034189341),(1912,9003074081740289319045),(1914,9261373541367915528358),(1915,1315075283132653589),(1916,1842008535035191302),(1917,8032096675654051144880142611038217),(1919,896276805966422054),(1920,1144046255204147305),(1921,131949516365852),(1923,1004372543476129879),(1924,32038674262801896899411984),(1925,468412845562855429),(1926,33249297426088228964261943),(1927,4685941425714160517175),(1928,1080995317645107374),(1930,69520835582720337681768598),(1931,9076811516241478590662),(1932,1639371844329447468),(1933,10133602312),(1934,1103503968993730758),(1935,609138438975003871658447847592),(1936,609136020754362200886062203079),(1937,609133602644441471966393925640),(1938,74356280566225577106915463),(1939,92368640671764),(1942,4649056922774018572317),(1944,2292182176090692842454464659079174),(1945,73753035303652865040760965),(1946,8301971678658546483336),(1947,604182749292372207810809282765),(1948,972894631259168916),(1949,8560248618089079537797),(1950,123314344747336098625716290),(1951,32039928803546090067722260),(1952,999917878962077875),(1953,609133602681357510002217107588),(1954,657599221734318173),(1957,4538408008819061309486),(1958,279807395686100108130711355421),(1959,18777536198221792417160497933645725740),(1960,69825901322327),(1961,1108013067185733795),(1962,51133398310982),(1964,9408938474112543907963),(1965,50583239294995),(1966,50583239565331),(1967,657599221734023221),(1975,968378385771675814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613987 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3c24789c509e5 0x196c347885313aa 0x202c25c84bb0ca2 0x49458a84bd08da) (w 0x1fac0a9811f01e6 0x1a7401d8ca30196 0x14d46df428f897a 0x89446c469d8a66)) (q (w 0x1843e5892f0126 0x47c090814f02a2 0x894533492f8196 0x18403a87cb02ba) (w 0x512213c42d084e 0x109c092814f05b6 0x24bc07984b9085a 0x1a7401d8dbf0196))) (q (q (w 0x246c25e828f10ba 0x12e201dc28f10ba 0x5161e0839b021a 0x137a01dc03b0fd5) (w 0x2c5408f8ecb17b6 0xa6c42987eb02a6 0xf241e0806f0736 0x1034236886110aa)) (q (w 0x130c42e84c510ce 0x6dc0f6428f8076 0x1dac1c742db8b8e 0x156c5db806f084f) (w 0x21540a98ecb024a 0x130c42e847910c2 0xa3e3f5828f0076 0x1f041da803705b5)))) (q (q (q (w 0x2ac054808d0126 0x214c14d815b04fa 0x1bc37c8af9015a 0x1dec41c804300c2) (w 0x2c545bf811f024a 0x218442a87eb02a6 0x10dc21f843508da 0x11243e5844710ca)) (q (w 0xec261885d051e 0x2b60ab8ca48153 0x1be4147cbb71321 0x19c3f580cd1d96) (w 0x21544fb80210246 0x130c42e80a910c2 0x4bc58342db8076 0xf1c15783c4825f))) (q (q (w 0x1dac37c804b085b 0x11e44308855176e 0x45408b8da5015e 0x130c42e80a905b6) (w 0xec2628867081a 0x2174430876285b7 0x35c16d803b0986 0x2dd2054c7eb0152)) (q (w 0x295442e42db8cee 0x261c01d84c3081b 0x147401d84c310ba 0x1b9c434403b8152) (w 0x2dd225ec03b0153 0x103226fc677072e 0x13ac406440d897a 0x12f623684c5189a))))) (q (q (q (q (w 0x1dea275c10d15b9 0x95430f469d8756 0xe420483988ec7 0x102606e8bbc8073) (w 0x2dc017804f0f49 0x105620a8be4901b 0x88e18b82230495 0x92e06e80230485)) (q (w 0x654561491b949a 0xf14314839b03a6 0x24be03c85bd0e2e 0x4824c3c1530fe5) (w 0x2f7c1574991943e 0xabe015821f1e32 0x12a425186491bbd 0xe4c0418410938b))) (q (q (w 0xb0416f87048107 0x95417842df8522 0xe4e34681bb02d2 0x4c2b5816b10d9) (w 0xb74160416b88ea 0x15ea16ec291062e 0x31c57282b51c16 0x199400686790ad6)) (q (w 0x30e061847508e2 0x30c16e816b0b41 0x19e42b5868d017a 0x10ac0848a488187) (w 0x4c43685a105e2 0xa44061866f063e 0x31e33c868d0ad6 0x2dc57282b90079)))) (q (q (q (w 0xc7c06382df01d6 0x30c33783210636 0x19e4148856b0d1a 0xb14075803c8187) (w 0x84c0c685770462 0x19e4148856b0376 0x1d8a063c0c30032 0xae436c85770be2)) (q (w 0xbc4176866f0426 0xa4405b80bd0726 0x10ac06180190cf2 0x15ac06385a110da) (w 0x8c416240bd8d1a 0x31e33c818d0aee 0x31c10981050725 0x15ac00c80c3017a))) (q (q (w 0x11dc57540bd8522 0x17c41f282c50426 0x6442bb8a49007a 0x22061c6790016) (w 0x8c6473816b8b7e 0xf41ca80c70be9 0x644061857b0aee 0x5a40b781bf0702)) (q (w 0x15ac34685a10b3e 0x30e05e86790522 0x17d44b889190aed 0x26ec337847707be) (w 0x19e4148856b0d1a 0xad6061860d017a 0x15ac0c6803d018d 0x15d215cc6790522)))))) (q (q (q (q (q (w 0xf7c1cc82dd8c6e 0xbc418f866f08ee 0x6fc436805d153a 0x19e4148856b0d1a) (w 0x1f9a16fc0c3017a 0xe041f1837f05ba 0x19e42b5868d05be 0xad410980c3017a)) (q (w 0x18dc2fa42b58572 0x6442bd8577072a 0x30c33c856b056a 0x2c0443642b58572) (w 0xad40dd86170726 0xad606182910ad6 0xe6c57a8d751485 0x364440e88191ea6))) (q (q (w 0x17dc15a816f01e2 0xa4434685810186 0xad633c8c0e8187 0x11bc1f68923002d) (w 0x174178831f0cde 0x19e4148859d1492 0x15ac5d182b50426 0x183c34680c3049e)) (q (w 0x15ec52c837e85bf 0xc5c5be82dc862f 0x15ac16f85a5037e 0x30c12780bd0cf2) (w 0x64418b42dd8d1a 0x16842cf81bf0702 0x93c05e86790ad6 0x1ea216fc68d0186)))) (q (q (q (w 0xc5c0c8831b841a 0x121c2bd431f8cf2 0xd64337818d018e 0xe4c1788a9d0db2) (w 0xc7c0df886d00ba 0x2f433c82910ad6 0xb7c34680c3049e 0x167a061c2df05ba)) (q (w 0x2df41c085750c6e 0x2f418b831f0322 0x31e33c868d0ad6 0x168216ec07918e9) (w 0x3c44178d710c6e 0x1a342b580c702de 0x1a341d88784818f 0x4430785f485bf))) (q (q (w 0xdfc5be83950aee 0x1ea218bc6790ad6 0x15d40c882030c6e 0x84c35883170af6) (w 0x167c7a981bb0572 0x19e4148868d0b4a 0x30c16f80c7017a 0x38142fa42038ad6)) (q (w 0x4435882130376 0x6442bd8577072a 0xa4434682b90702 0xb7c06380bd0cf2) (w 0x30c10183ad0ad6 0x5b45328c9e817b 0xb7c06380bd001e 0x2f633c856b0186))))) (q (q (q (q (w 0x15f2061c0f1105d 0x31e33c8191072a 0x80e3f485110d75 0xa44179834f1939) (w 0x24aa15cc0bd0b32 0x1da41c780010056 0xc5e3a8874f0e62 0x285419c8aad1411)) (q (w 0xa4434682f316b6 0x2f42e080c30cf2 0xf9430f43218572 0x1a345e443598d66) (w 0x19e40c68cc6872b 0x28240c68b1888df 0x9540c6c67906ae 0x6fc2d485c10186))) (q (q (w 0x2f415c856b0d1a 0x5a1cac291072a 0x2ab223bc61312ee 0x283c19c8a090676) (w 0xe5447080b70636 0xa4434682f30642 0x2f42e080c30cf2 0x144452840bd8572)) (q (w 0xc861f685748573 0x228c42d82290fe9 0x304453d884e8453 0x219c004885a872b) (w 0x19dc190448790b2 0x16666518f388643 0xfb41908c9908a5 0x1aca307c5c30ad6)))) (q (q (q (w 0x37ca36cca9d0416 0x376a382c46309fa 0x33fa3c2c5170a32 0x1aec35f87a98616) (w 0x1f94252823d0c8a 0x354a417c0fd120a 0x46c3af83470626 0xef46fb855d0e66)) (q (w 0x304c586823d1652 0x338a189c3eb0a4a 0x19437c475f81b2 0x170c33e486d95fe) (w 0x23863268de28cfb 0x2c3407f86ff05aa 0x3c42d98d9081ff 0x19e440a82c49233))) (q (q (w 0x32c070847d1016 0xe1c0b9816d02e2 0x205633b8c4482e7 0xb5a3a0c6870e81) (w 0x20e2491c2d51bee 0xf1c3148d3514de 0x37c38780490096 0x2442a812501a2)) (q (w 0x18a62fb82c90b72 0xe2431284890d79 0x25de2ff83c5078e 0x20e46bd86271395) (w 0x16a46628911032a 0x117c3348e31186a 0x2184087829b0cda 0x1a3c2a6862310aa))))))) (q (q (q (q (q (q (w 0x48a4eac51d0bee 0x18a631188930c52 0x2a2a23fc47f0909 0x3cc64788691222) (w 0x217442a88610242 0x120c322845f09ae 0x1a4423c84870012 0x11041cf839b0b72)) (q (w 0x191622383b9077a 0x345c06880df0df1 0x11041dc847f0c8a 0xe7c1d2885510c2) (w 0x268c1fa8c808773 0x914553447f94be 0x215a50ac8ed0c8b 0x364250fc5170a32))) (q (q (w 0x2b4c06140f181e2 0x290e7358e54944f 0xeda2a1c5430185 0x160433e43b780ba) (w 0x24a633d89288cfb 0x14ea094c5390251 0x3b479d415d82ba 0x146e087851a8a77)) (q (w 0x1dc235ac4730d69 0x130c214477188da 0x6361a6818c8853 0x29a21a6c5490861) (w 0x1a2c5394431875a 0x281e2db8a068a93 0x1ea2526c5af19b5 0x175c5cf47a98baa)))) (q (q (q (w 0x297e2da8aa494a3 0x36da4b3c39d12cd 0x33c73d4a698b6e 0x29ce2d88ed694df) (w 0x305a53dc68d1535 0x16f42f54a9b80f2 0x12265b884888bd7 0x2b5a166cb370599)) (q (w 0x16cc43a4aad838e 0x322403986109587 0x1ce2b582b50312 0x2b4e13d82f903d5) (w 0x19042d082491e3d 0x39e44c58de48c83 0x330434883951a42 0xc6a4c5cf030a22))) (q (q (w 0x352c3274ad58022 0x262c0044ad791ba 0x624705498b88c2 0x2b762b586791bca) (w 0x16fc41d80bd1071 0xf64294882295bf 0x1bbc4c54aeb8f76 0x28fe51f8aea9603)) (q (w 0x254a575cd210ff1 0x2c1e1988d89043e 0x34bc5d285151345 0x1d3c3c683d90d46) (w 0x362419a8d10961b 0x135435f4b1d9346 0x3e44554b5b8d4a 0x35925c7c1250246))))) (q (q (q (q (w 0x1bc03387031156 0xd5c1744b8f971e 0xc2c16a4b9585e6 0x14dc62b4b9f861a) (w 0xc0455745378d0e 0x1b406f8120974b 0x2f263478874977b 0x186a5e8cc391221)) (q (w 0xebc0a5843304aa 0x14d42b2461b821a 0x106c4624bd388a2 0x4e409d8948918b) (w 0x106420b8aa697ab 0x2f6e679857a8833 0x19ac14b8dd70425 0x8f4122859297bf))) (q (q (w 0x2f967908f1c97c3 0x1f9a5f3c40b0df5 0x162c4864bf19492 0x3f4787852517eb) (w 0x29ee0db8a7a97f3 0x255a498ce731261 0x25c12a8a4900ba 0x386204bca9d0856)) (q (w 0x1f9c5e783db0016 0x3f44bc49578ad6 0x130414d869692f3 0x2fee239868b0a82) (w 0x1be43818d1f09f5 0x194c5df44fb81d2 0xb9632b82e4977f 0x120423184650115)))) (q (q (q (w 0xa4449f4c0f890a 0x305e2818d64927f 0x31160a980db1e7d 0x313608f8edd0249) (w 0x147c1ec8afd0291 0x2f7a0a4cb210a46 0x4d44d74afd8cb2 0x13e427085591292)) (q (w 0x149450a41358a4a 0x2c86372886489c3 0x27dc01d8869136a 0x1b94434440d881a) (w 0x1625efc8650a4a 0x27143048b7f0aaa 0xf1439987b90052 0x9043bd87771852))) (q (q (w 0x163420a843f1536 0x19242338cbf01fa 0x2f7c47484a91542 0xe842d9885510c2) (w 0xeac75083c6938b 0x18243d887b30ea2 0x2a862fe8d069537 0x2f925bcc39d16f1)) (q (w 0x2fb424a4bdf8cae 0x1b5c2588cba892b 0x1b5e21b855a8963 0x187630e89bb0db5) (w 0x1ebc1ec85ed1af5 0x208c3128d8897cb 0x14943518cd30912 0x1ddc3dc850909f2)))))) (q (q (q (q (q (w 0x2154430855b16ee 0x149435185810592 0x14942ac850909f2 0x268c3d486be989f) (w 0x19dc60a4c598d46 0x21a44fb8c4e98c7 0x31b62df89f8989f 0x31ce42e86ef10c9)) (q (w 0x15ac2e287071261 0x31cc311849b0d1a 0x2c439e4707989e 0x1dec56b81210622) (w 0x1b343b3849d0942 0x16a42fb8aa719de 0x160442a88610736 0xc5a058c56b0d46))) (q (q (w 0x1e416e847f1aba 0x24bc01589e4862f 0x21545f58aa70bee 0x219c2dc807903a2) (w 0x36b4395473d829a 0x48443c8bd5043a 0x65439e84a10246 0x2ab418b83a30162)) (q (w 0x1c1c41c80790cee 0x215443085b9084a 0x216434685810592 0x534433885d1602) (w 0x21a46278c730c46 0xa6479987c08163 0x280c719824d0cb2 0x15ac69a8cc50b8a)))) (q (q (q (w 0x2c442d810f036e 0xcfc57e8f6e862f 0x34d470285f715ea 0x6dc18b85c70ad6) (w 0x2c442d868d1016 0x1964278431790d2 0xe1c087848d1c76 0x2b7c1cd8079078a)) (q (w 0x219c164880b12f6 0x13c62e0814d1072 0x1f040b1818f1829 0x36fc32b84750bde) (w 0xb7c0608bfb0536 0x2a9c28e856b0b82 0x13c62fb84f10b3a 0x26f41cd8d6f154d))) (q (q (w 0x53401d885d09a2 0x14740878ae08cb3 0x1cd457a8aa7067e 0x17dc27888650cb2) (w 0x2c442d803b10b2 0x13c618b883910d2 0x10e448884d3097d 0x16a4246839b18da)) (q (w 0x15ac346885510c2 0x216c41c814d10ce 0x35ec48844bf8a9a 0x1cf621c862b0e0f) (w 0x179414d86570af9 0x1c5c316839b070e 0x7440ba873d078e 0x51c25f81951396))))) (q (q (q (q (w 0x1cd419f851d021e 0x196457a8aa70a9a 0x1e42b5885510c2 0xb2456f88211072) (w 0x219c42d803b10b2 0x189463644bf829a 0x24444ea8d7b0736 0x1a8c41c885510c2)) (q (w 0x216c01d88591042 0x12fc2ff814d10ce 0x21a4058831709e2 0x14440ac46598a9a) (w 0xe6c391894906ce 0x1c144bb83d90912 0x43c29c8147024e 0x18a432c88ed067e))) (q (q (w 0x2154430854d0e6a 0x17fc41086a300f2 0x2b7c4328839097e 0xec42c84f10592) (w 0x219c43480b110b6 0x35ba093c14d062e 0x14144de80590736 0x2184093885d09a2)) (q (w 0x216c01d88591072 0x53418b88690162 0x10645f2412790ca 0xe241c6817f0e5a) (w 0x74c63683c5042a 0x167c0ca839b03a2 0x49c31185c10b42 0x15ac2788adf00f2)))) (q (q (q (w 0x1a34164885510c2 0x2c442d803b10b2 0xc5c41c886710d2 0x143462940b1829a) (w 0x1fac0bfc447024f 0x1b9443286e710ba 0x267a058c0b1062f 0x266a1b3c2131376)) (q (w 0x8ec2c944bf89ea 0x1a244be44f1846e 0x155c1fa86ba8c53 0x5543f546598a12) (w 0x219a396c15b0f96 0x2c442f814d138a 0x1cf626884b88e6b 0x52c049808d076a))) (q (q (w 0x1cd442d840d021e 0x147422484470f96 0x2c452a85590aba 0x1cb41a7814d0a9a) (w 0x322c3e5472d93ee 0x1cd60a7816113a6 0x1f0639686ef10b9 0x2c401d81a110b5)) (q (w 0x2174054872d10ba 0x1cd442e41a18e5a 0x1cd60d088590e5a 0x4c45a584630ac1) (w 0x274c2888a871776 0x158641088550fd6 0x1cb442e88930151 0x1742498c0b10f82)))))))) (q (q (q (q (q (q (q (w 0x25de2ba857d0316 0x1f0473a856110c9 0x2c442f81a110b2 0x24422b0c14d10ce) (w 0x21a44a48ac109fa 0x21841b986e7064e 0x1cd4410800910aa 0xee4319825b073e)) (q (w 0x2164396885d0ac2 0x2194498885f0342 0x219c05887c11cea 0x2bd443441a1829a) (w 0x24c40d0833f06a2 0x17441ad80a88343 0x1cb442e81a105f2 0x2a60a680b10f82))) (q (q (w 0x149c290885513c5 0x2164282886100b2 0x12145968b088163 0x30d41fc81530c9a) (w 0x2a442988610b46 0x2c411086a30a0a 0x1a8c35f86bb0442 0x21a431188590a0a)) (q (w 0x1642058c85d0dca 0x117c32482d71786 0x1a454841a18c9a 0x303c1c4838d033a) (w 0x214c42a8861090a 0x1a410e435b8152 0x215439486f9033a 0xc521dcc0a910a6)))) (q (q (q (w 0x158635583410516 0x38c09983b90bd6 0x14841ad813901a6 0x218428389a90aae) (w 0x111c054885310aa 0x20e472988590fd6 0x219442e814d10ce 0x2e3c27b41338162)) (q (w 0x4cc4b0855d0a4e 0x214c42a8861088e 0x2174058886510b2 0x97c4e541338152) (w 0x214c4308b9b167e 0x4545cf435b8152 0x4e41ad8197167e 0x214c4308b5b1872))) (q (q (w 0x111c28285570aba 0x2184298435b8152 0x26f227bc55710aa 0x241ad84f70836) (w 0x219c22385050aae 0x17a44a0435b829a 0x2084223835b09ef 0x2c44328e530266)) (q (w 0x20e4433885d10b2 0xe8430540b1829a 0x1ddc3b587b90b0e 0x4ce291851f1a3e) (w 0x2ad43dc8bd91735 0x26f21adc9250eee 0x155c27c835b073a 0x18d4316823b0266))))) (q (q (q (q (w 0x13dc23c885510c2 0x4ce0548853088e 0x212c03883eb1dd1 0xe745bc85230b0e) (w 0xd6e2238ae280e3 0x65c681824505b1 0x12845a38d2f04be 0x1dac2c3849d180a)) (q (w 0x1c41ad851f1a3e 0x11e442a88610266 0x111c054883910a6 0xff41c580fe8267) (w 0x1cfc09e87431e5a 0x18d435382cd04be 0x179c2ae86bb0d82 0x111c27b81330a12))) (q (q (w 0x20e4429885510c2 0x216c4348b210152 0x3fe42e80b1081a 0x17fc099c4f71965) (w 0x10dc038413d888e 0x196409e8d7712ca 0x1384669813511da 0xec351885b0a4a)) (q (w 0x214c42a886101fe 0x11e4054883910ba 0x219c41c85bf0162 0x2fe45824071829a) (w 0x148469740b18b06 0x10f4291855681ff 0x3f41ce84a8826b 0x217405488530a46)))) (q (q (q (w 0x1c0c1898af0859b 0x3f4091884b0042 0xc4c21f83d88627 0x1c40e3885510c2) (w 0x214c42e8c37059a 0x54c41740718152 0x217443080710aa6 0x217459780a910a6)) (q (w 0x2162038c85d14aa 0x216c42e840d124e 0x31143f542cd80e2 0xeec2d18a05082e) (w 0x218420688590a0a 0xb34038885b10ba 0x8ce1198ad080e3 0xf220e2c0510389))) (q (q (w 0xc5c43442cd80de 0xc5e07c8e1a8627 0x1bbc038435b981e 0x1d5c5cf83368717) (w 0x36c23e83b90d7e 0x13dc38b812101a2 0x2a44298079177a 0x3c221ddc38b10ca)) (q (w 0x18b431983eb8432 0x22c3138d7a87fb 0x171441c892f1396 0x19a42cf85a9032a) (w 0x3cc07c80f50982 0x1a2c2ff85f710c2 0xe2c43280a910a6 0x1036189803b10b2)))))) (q (q (q (q (q (w 0x484312847d1345 0x1a8c03c892f0776 0xe2c432868b0bee 0x11f6189803b10b2) (w 0x103423e8e2f1071 0x219a206c68b0bee 0x11f61c5814d1cf2 0x1c423e85390819)) (q (w 0x48c5ea87ea881b 0x171441c8079158e 0x3f418985f708ba 0x2a4429840d10b6) (w 0x12766ac87e488bb 0x216c07e845d032a 0xc4c0548853081a 0x117607e849c881b))) (q (q (w 0x1f9c2f284130e0d 0x12762e2818b0aee 0x56406883b90e3d 0x48c09083b997aa) (w 0x127441c8079155a 0x12dc079801f0cd2 0x202c25c8f1d0a92 0x1b0c2a6885510c2)) (q (w 0x1a2c58086a30ece 0xe2c4328aa70a3a 0x10340388479090e 0x11f4189814d10ce) (w 0x24430f8d2c893b 0x2ab40a587cb0126 0x11f43618657095a 0xe2c43283130152)))) (q (q (q (w 0x71c2b5868b029a 0x48422583b8895b 0x130407983bb0246 0x1534005801f095a) (w 0x1274345833f0d46 0x147423c848700f2 0x57c1c58865154e 0x103423e8af500e2)) (q (w 0x37ba1dcc313029a 0x52c32b84ad155a 0xcfc1dc80c90982 0x2194553851d0d16) (w 0x11e4243815f0716 0x5342068af500e2 0x32624e847d0626 0x13f461c80db18b1))) (q (q (w 0x1f9c20989110773 0x15ac06488390b8a 0x11e458084870d16 0x1b0c2a6885510c2) (w 0x2bd41a186a30ece 0x219423e8aa700e2 0x214c20683130716 0x3260a688670152)) (q (w 0x33bc29585e91639 0x216401d885b19e2 0xd0c55380c90777 0x11f457a87670682) (w 0x214c42a8861081a 0x2194038854d0152 0x32618986a30716 0x153442a88610775))))) (q (q (q (q (w 0x1a8c3b383bb80e2 0x2a9c57a83430682 0xe2c44988651cea 0x219c05488530626) (w 0xd0c1dc440d829a 0xee618980a910a6 0x99c090809d023d 0x1cec3a18749163e)) (q (w 0x164c2f482d1034e 0x231468c889114be 0x103458083b91222 0x1d9c1a08343154e) (w 0x217c4498e7515ea 0x214c42a88610192 0x2194038854d0152 0x1a8c0a688670716))) (q (q (w 0xa2c56b409d8626 0x11fc5478b0d093e 0x218442d8b010a52 0xe6c038854d10aa) (w 0x18043518581013a 0x219405488530bfe 0x53443388ed0716 0x2e7c39f40c98626)) (q (w 0xf1c58783ab022e 0x30e45ad85e90c4a 0x215443089111af6 0x17fc30080710a9a) (w 0xe2c43280a910a6 0x216423f849b11da 0x2741cd83130076 0x4dc24040c98192)))) (q (q (q (w 0x118c3828949135e 0x21842f48d2f1c4a 0xc4c2ff860110aa 0x2e3a09bc38b10ca) (w 0x85c44c840d82b2 0xf6449285110e46 0x4dc6c48d7b1346 0x18042a6885510c2)) (q (w 0x219405488530bfe 0x219c23f80710716 0x2741cd8313029a 0xec6ad885a826f) (w 0x11fc09b8859161a 0x1c42a6885510c2 0x17fc300809d0736 0xd041c588650626))) (q (q (w 0x2a442980c90d92 0x5344338e790626 0xeec55340c98716 0x4de189838b10ca) (w 0xd0c09b83b9154d 0x1a8c3b38af50682 0xc4c054885308fa 0xee6064838b10ca)) (q (w 0x1cec3a4807911e1 0x346444883c70bd2 0x2c041dc89110832 0xd041a18aa7026e) (w 0x1a8c0648af50ece 0x2a4429885510c2 0x219c18980710a9a 0xe6c1c58865029a))))))) (q (q (q (q (q (q (w 0x120a064c47d013a 0x339c1f5413792d6 0x164c1e589130c5a 0x214c430809b14be) (w 0x217c1cd88650152 0x32473a83131126 0x10d40a688670716 0x10d4273409b813a)) (q (w 0x2741cd809b0f96 0x219c1c580c91cea 0x34c67c409b829a 0x31645dd822101c6) (w 0x215443089491346 0x164c0d281a70796 0x3c3442d803b10b2 0xe6c2c686430d9a))) (q (q (w 0x39d442f8893013a 0x534433838b0192 0x34e18980a910a6 0x24441db84131b3d) (w 0x34c27a84fd0aca 0x153442a886108fe 0x2a2c28e833f0136 0xec42c807102be)) (q (w 0x190c3668f0d10b6 0x224c04e839b0b1a 0x21940648e7510be 0x214c0a688670716) (w 0x282201dc3130152 0x282401d40719512 0x2761fb89e08137 0xad2054cda5051d)))) (q (q (q (w 0x2caa064c56b0b82 0x2be459c40d391c2 0x54c0548b7f01ae 0x321415e40a980f2) (w 0x2492071c67b1592 0x29e44f1414d813a 0x23b43668421124a 0x23cc6138cb2856b)) (q (w 0xe2e05e803a8627 0x2eda1dbc28d15e5 0x2a0c3fb43b995f2 0x90c08b81d08777) (w 0xd0407a80f9169a 0xfae0cf89691aaa 0x91a23ec1751a81 0x8fc30281a51366))) (q (q (w 0x246c57c423f8686 0x121e1958b48848f 0x127635f8ccb1685 0x38da24fcef50db5) (w 0xa1424c82d7047a 0x12de28687fe895b 0x941f880f914ed 0x1574092846508c6)) (q (w 0x1bd45098a2d023e 0x139e0a9850701b6 0x257c199850d12b5 0x160e69087fe8acb) (w 0xea2f5c5650ffd 0xa240ee460b85e6 0x195e326895e83bb 0x1bd608881090635))))) (q (q (q (q (w 0x3622382ce250901 0x10ec45847078666 0x1cd669087f48e5b 0x1d5e45f8b011161) (w 0x1ee63fa8b010fe5 0x1f06028804f05cd 0x121404e846313c5 0x275c35f82210902)) (q (w 0x2c4401d47cb8d46 0x1fae10f82ac8fcf 0x26e2405c3311b12 0x23bc476482f8a0a) (w 0x1bac370861e9073 0x15dc1c885f490a7 0x170c2b5867108a6 0x21661828aae90ab))) (q (q (w 0x1fb242ac19310a9 0x1b8443f85250f3a 0x21fa42dc87110e6 0x1bb442d485d99a6) (w 0xec434b8a4090b7 0xfb4259860e90bf 0x203c3db80bb1b8e 0x2164236885f0862)) (q (w 0x2ee33f856b0b86 0x15ac05d882d14b1 0x207c43940bb8b86 0x170c2b586e90c6e) (w 0x187c14e86d28863 0x2e9410082051e3e 0x371c23984310bea 0x19c42298577080e)))) (q (q (q (w 0x2c5e783ad001a 0x216433f856b0b86 0xeb4429400d90b6 0x170c0058bcf10b6) (w 0x11ce42c867f0ad6 0x2943e682650c5d 0x17dc239824d04ae 0x16f42f280370062)) (q (w 0x17d4200883b10f6 0x19c40c781630862 0x6442b585c310b2 0x1bb4439400d801a) (w 0x15ac006881f014b 0x33b43db400d8b86 0x3c7c2d08873037a 0x170c2b5867f103e))) (q (q (w 0x63e006885910b6 0x2a744ca82010325 0x21fc4ab85050d46 0x1bb4370830110e6) (w 0x15ac338867f0c46 0x21bc42c8aaf0b86 0x63c006885b0176 0x63e50d87ec801b)) (q (w 0x21ec37488731076 0x216c05d886f001a 0x1ba4439400d90b2 0x15dc0c881628177) (w 0xf6c4b885f50732 0x167c10081bd1492 0x6f62b58f1f0b42 0x34cc12b805d0295)))))) (q (q (q (q (q (w 0x255c2158a9d0ec6 0x6f436f855f0ac6 0x170c338867f0176 0x3443984c9098e) (w 0x2b742ed803a8177 0x15ac338869b1116 0x21cc264886f0b86 0x21cc37480bb001a)) (q (w 0x6f62e18adc8177 0xe1c2828ddd0909 0x1a6c44580bb037a 0x19c443786eb001a) (w 0x1bea126c5c30ad6 0x1b84126887f1336 0x93605d886f0a0a 0x17dc1ccc6e110b9))) (q (q (w 0x170c2b580bb103e 0x3412684c510e2 0x10c606e88a0849b 0x34262818f10dd) (w 0x36126883b0176 0x17dc006839910e1 0x170c05d856b103e 0x38d457e8a7a801b)) (q (w 0x170c5d182fd0c72 0x2e4460f40bb8ad6 0xe5c5f3418f837e 0x170c2b58e81130a) (w 0xa9c0678d14849b 0x9d671182748733 0x1ab45f6860f0035 0x19c433f8a3106b2)))) (q (q (q (w 0x215410282010ad6 0x17d40b14359817a 0x9d42588a6a82c7 0xbf40db88051976) (w 0x201213ac5c30ad6 0xd641f140bb8176 0x2a741ed8c1f130a 0x30c2e1856b10a6)) (q (w 0x63c52442fd8dc2 0x6ec30b8255151a 0xbec55784c505fa 0x63c5358a4885fb) (w 0x6ec30b8255151a 0x207c17d86e1155e 0x2aba0c7c5c30ad6 0x2f3212ac2fb13be))) (q (q (w 0x10bc2d2825504de 0xbf40c78853153a 0x170c2b5881f0cfe 0x63e00686e10dd6) (w 0x64c1ed800b17e1 0x1bec2298971045a 0x170c2b586710cfe 0x1bac13a818e84ab)) (q (w 0x34843fb418f801a 0xec217c8a506b3 0x28c2239c6ed017a 0xc6c1f282050d66) (w 0xe5c0df8a4902c6 0x9542d0859f0722 0x19c433f847305fa 0x1bac05e85c30ad6))))) (q (q (q (q (w 0x29f421741638dc2 0x2f401d85c302c6 0x340c782fb0dda 0x34d405d8274817b) (w 0x522006c00d017a 0x31340a440bb8e06 0x20940798b38817b 0xd3c6e04149888e)) (q (w 0x63e506812482c7 0x95600682851215 0x2b746f280330c79 0x214213ac5c30ad6) (w 0xec23c82751436 0x1bb4465880304aa 0xa5407582c484ab 0xf9628f8ea685fb))) (q (q (w 0x170c33e8e130aed 0x22c433980950ad6 0x232c22385bd04aa 0x1b02217c8e50dda) (w 0x200c239c3330a1a 0x2542b585770bca 0x19cc37688cb0b92 0x7aa258c2551162)) (q (w 0xec70781b304d6 0xc1462d848b0962 0x20dc21788510b92 0x9544588673012a) (w 0xc1462d442f8dd6 0x11b4262848e8917 0x10bc22944b18ce6 0x38a12ac255012a)))) (q (q (q (w 0x15dc22983911892 0x624217c6750ad6 0x18de37082548967 0x17242b5888b0379) (w 0xe8c25441bd8d2a 0x179c36041018202 0x18f62a385488c73 0x52a33ec59b1b71)) (q (w 0xedc16c469582b6 0x1a6e16480bf05aa 0xb2405f83311275 0x183a37dc2a50da7) (w 0x215223bc47707be 0x39c369460f8402 0x298c22940d581aa 0x1d8e54187e881cf))) (q (q (w 0x1efc3da89c1144d 0x7523e6c39b0702 0x2e9401d41d584ca 0x6c00b8ad4900b) (w 0x1acc1058f1e901f 0xa541ef8c470db2 0x255c2b5831b1c32 0x19fc00682c90cea)) (q (w 0xeb434b8bf68db3 0x170c2b580e68d2f 0xc040ba842e81cf 0x201401d86eb0b86) (w 0x169404b85a0885f 0x1e424d8ba9012f 0x1f5c0ad856b0b7a 0x1e42de842f03aa))))))))) (q (q (q (q (q (q (q (q (w 0x1b8433f86eb118e 0x12cc422442f8b86 0x1bac1808805085e 0x2012217c5c30076) (w 0xec37583010966 0x207e54c87f68967 0x10bc1ddc3bb1149 0x15dc62482bc885f)) (q (w 0x1b640c8803d01ce 0x39e4ab84ab0762 0x15ac2e182750dc2 0x19fc21788b3098a) (w 0x201433a800d0592 0x1bb401d86eb0602 0x19fc07384ca84eb 0x201433a800d0592))) (q (q (w 0x15ac37582750a9a 0xec18085c30dc2 0x1484697862c81cf 0xf2c55383430a4e) (w 0x1a8c22385bd0d9a 0x95407384c51176 0x71c61186e10bee 0x201400682c9017e)) (q (w 0x39a217c6eb04ea 0x10bc4028843098a 0xc040de880481cf 0x1724259803b0dd6) (w 0x3a4412a40e781ce 0x9d407381bd8dc2 0x1f7a073c5c3001a 0x147c65542758892)))) (q (q (q (w 0x1a6c2f48d3a885f 0x17fc69744ab85aa 0x13cc05c837e8967 0x14343fa44cb9896) (w 0x132e265848e89e7 0x19d614286fb05ad 0x1b6607389630019 0x93434b860f10a5)) (q (w 0x19fc2b585c31846 0x39c14f800d0592 0x19cc262848b0dd6 0x26b4229424d8fe6) (w 0x341428485070e 0x93428280e701c2 0x1bb43fb424d8db2 0x1fd2126c6d9049a))) (q (q (w 0x11da126c24d0db2 0x19c45468e590856 0x2154102829d0402 0x4c073829f0016) (w 0x93424d85c31c82 0x34164867f0ad6 0x342e481bc8017 0x260c0054013849a)) (q (w 0x28cc00988411846 0x3407e80e7050a 0x2112005c24d0c46 0x102408f40138dda) (w 0x309402089230e62 0x2fc2c082d7032a 0x126c07382850592 0x15ac006824d01fa))))) (q (q (q (q (w 0x2b1a005c00b0026 0xb2405f873f1d5a 0xa1407e82d7032e 0x3f459c800a8027) (w 0x1fda005c00d049a 0x260c04b41bd92be 0x39c142867f0dda 0x3412680fd0936)) (q (w 0x18dc36185c30ad6 0x2e005814f0c46 0x93204bc5151689 0x1ffa14ec00d1d26) (w 0x4a229c6d90016 0x1cfa009c2851cc6 0x2fc7318a011d5a 0x6f223bc2850592))) (q (q (w 0x3407382850dd2 0x231a006c255053a 0xa74005800d0dda 0x1254229400b84aa) (w 0x2e126800b0936 0x361a006c3030075 0x39e317863507e6 0x1fa2126c3010075)) (q (w 0x2d4c319425592be 0xc062f38586853b 0x2112181cd210fd1 0x279a1f9c6ed1d0a) (w 0x1bb442285050dd6 0x15cc25e445387e6 0x12f444380c48917 0x14342ac851d1452)))) (q (q (q (w 0x2c42288070fd2 0x210437686e107e6 0x300c60743f388a6 0x5fc42644538c92) (w 0xe5c53844958dca 0x125624a8850897b 0xf9a2e1c9030075 0x2d0c4b443e796be)) (q (w 0x125624a87e88b93 0x482307ca0f0075 0x211231bc06f01ba 0x125642884950dce) (w 0x213424a8cb1108d 0x2a2c4f88f0e8ce3 0x2c32339c0fd0bf2 0xf2c3b3852b0686))) (q (q (w 0x1a8c6778aa715ea 0x1a5e06089368cff 0x268a36cce8512c1 0x141423f8755173a) (w 0x1ba629385210d46 0x153c3a887b11045 0x38479f46fb886e 0xef45788aa0900b)) (q (w 0x772412c06f00ce 0x2ca434e41dd8d4e 0x1b5e29186d68d3b 0x156214ac2950075) (w 0x204401d482d89f2 0xace33b82b29023 0x1804294876707b1 0x5f45b08743142a)))))) (q (q (q (q (q (w 0x3dc62186ff0e56 0x214e351859b01f6 0xac38e811302b1 0x18cc1e287510896) (w 0x2d4c29484a10ece 0x1a8c2128a150c02 0x11fc678485580de 0x1d841a288ed0942)) (q (w 0xa1c798485983fe 0x215442c832b156a 0x166c429806f024a 0x3f435184250b72) (w 0x211a42ac0fb01ee 0xb9c572819515de 0x213c2dc849505e6 0x37442a42f387e6))) (q (q (w 0xd3c179803b10a6 0x20f407980fd1076 0x125421285b91092 0xa72429c3f3109e) (w 0xa1c1cc429d8c02 0x1a8c2cd832b10ab 0xe842d98f0e90b3 0x18946c1858690b7)) (q (w 0x1afc35d876b061a 0x1ddc688877b0f12 0x16e4212852919e2 0x217635186010bf2) (w 0x217e300813d1619 0x2494586844709ed 0x27422083c890c3 0x7dc196885c90cb)))) (q (q (q (w 0x1494212860110c2 0x60401d485d8a52 0xafe15f803a8303 0xea161c2c30075) (w 0xbdc01d42c18582 0xce619c803a85ef 0xea19dc33b0075 0xaf401d42c5858a)) (q (w 0x3be14f80ee857b 0xea33cc6790075 0xadc01d40eb81d6 0x3b6076803a856f) (w 0xea33dc67b0075 0x61c01d42ff85fe 0xbd617a803a830f 0xcf2148c2910075))) (q (q (w 0xa4c01d433d853e 0x6260c4803a8527 0xc1a0c8c1910075 0xa7c0c94307853e) (w 0x2186475803a8327 0xea433ca5d0075 0x2b3c01d48699592 0x224e589803a9117)) (q (w 0xea450cb330075 0x2c6401d48e19716 0x23c65e3803a91d7 0xea40bc8170075) (w 0x20d401d48319062 0x23ce62a803a906b 0xea481cbcb0075 0x35f401d490b9a4e))))) (q (q (q (q (w 0x249e572803a9227 0xea497c9eb0075 0x14ec01d49319c1a 0x24ee14f8ec08a77) (w 0xea308c6110075 0x2eac01d49299252 0x6360c6803a9283 0x1662039c0730075)) (q (w 0x31c01d4599853e 0xc7e18f803a818f 0x8a2237c46f0075 0xa7c6514229853e) (w 0x256e60d803a853f 0xea4b8cb950075 0x2efc01d493f927e 0xb96172803a92f7))) (q (q (w 0xea038c0710075 0xbf401d40e381c6 0x326064803a85fb 0xea4bec98f0075) (w 0x8c49c403b85e6 0x5d44ac4023804a 0xbce2ba85790cf2 0xd6a0eac5bb03a9)) (q (w 0x3e44e4435b81b6 0x256628887b89273 0x8a24c1cc390569 0x1ee2114c871050a) (w 0x21a42be498581b6 0x17941c386790312 0xae44d18485064e 0x1084488498f8a22)))) (q (q (q (w 0x1a8c36688ed1337 0x26144c787b8933f 0x8a437382ff0eae 0x256445142299146) (w 0x261637788ba92b3 0x2ef4036802b16dd 0x121449c84650dfe 0x221459680db1532)) (q (w 0x261411488430b76 0x88445b83410e86 0x1a8c4ac86bf1346 0x1b643883431146) (w 0x354413804305ad 0x1a45a64043850a 0x10c240824308ca 0xf1a021c6a30d7e))) (q (q (w 0x742034c419118a 0x4824c7c24301aa 0x5ec15189ad95f2 0x1cfc0368043131e) (w 0x221445b83430682 0x1a8c35f822110e2 0x261411488430b76 0x10e45189591346)) (q (w 0x25a419580d51305 0x1b647682210d46 0xad459f84631531 0x8843518885116e) (w 0x2bc4b58cf481ab 0x67463585ff112a 0x3545cf830d1736 0x29e431385ff00da))))))) (q (q (q (q (q (q (w 0x179c02186cd11da 0x1afc4d189850b76 0x221445b86a312b2 0x8a442188a310e2) (w 0x1b637387568087 0x32c10740438086 0x34843dc40d58f72 0x2b142bc420f9146)) (q (w 0x18cc1e38655032a 0x74c1c381750bca 0x75444c844b155a 0x1a4413280771562) (w 0x1de0e385b90c46 0x7560e98d29078d 0x1a8c6bd8d190cf9 0x9960bb82ac8453))) (q (q (w 0x42e08581050f69 0xafc421825b15ed 0x24bc1b982e71486 0x20740c6838b0cf2) (w 0x2bb404d860b0522 0x249c45a8ac10a3a 0x20744308757069e 0x83c305862302be)) (q (w 0xc9c06a430d8086 0x42c33c860f10ce 0x83c148860b061a 0x10e4c280431146) (w 0x48a06ac0750ebd 0xd045a6420f97aa 0x195606e8e68861b 0x2a5c1858b531525)))) (q (q (q (w 0x2bd46c48d190c5e 0x18be3518767154e 0x19be35782930cdd 0x1abe6c3817b12d9) (w 0x130c23686770f3d 0xb6016809a8ebf 0x1bfa3cfc687174d 0x35ca277c1c909de)) (q (w 0x238a40ec5e91af2 0x3bec3f94927936a 0xeaa4acc8811152 0x48c4ac8733000a) (w 0x261c45180fd1102 0x229c2e08e90800b 0x149407e8b05033e 0x12a2002c0051146))) (q (q (w 0x19ca4accb051c3a 0x144c3dc46738b5a 0x14a46978b0d1346 0x25641a183410a56) (w 0x220445485ab136e 0x19cc45380fd0a9a 0x25b645188ad0d46 0x3f44db86c912b1)) (q (w 0x19fa4c7c5c51307 0x344435f49af99a6 0x17fc351852910ba 0x2b9c233885e90bb) (w 0x2f5442e8905094a 0x1e4563812310ca 0x26bc2ff80fd0d46 0x22044d7898f1082))))) (q (q (q (q (w 0x1a8c33988a71152 0x19641f2813c90bb 0x210442e85251a72 0x220445489af131e) (w 0x1a8c33988a701fa 0x3a444b688a4827b 0x19cc453813d0b56 0x4f635188a30c46)) (q (w 0x22b400286ef1149 0x32cc57a4005827a 0x142427c89e2827b 0x1a8c35f86bd07c2) (w 0x217631589ca8ce7 0x217e32886610585 0x291a3dcc7b91001 0x1794631490582ee))) (q (q (w 0x263e1fd85ec92db 0x11e428280431165 0x3fe14e80fe9373 0x25a24e2c2830585) (w 0x17724e4c241048a 0x274e35f8ccb0d4e 0xd1e0ff8761068d 0x16ec12f89c90c65)) (q (w 0x242e1cb890a93ab 0x263e0fb898f1b65 0x22ea4efc5650fe9 0x16fc05449e18dca) (w 0x279632386bc8153 0x239a4f3c25f1be9 0x3c924f5c8010e0e 0x162c4b249f180ba)))) (q (q (q (w 0x27045b8890d118a 0xd0c28484f90fca 0xb2405f8d391346 0x268a4fbc0fd0a4a) (w 0x2fd46b144f389e6 0x149407e87e51382 0x15943f647e581ba 0x282628688009407)) (q (w 0x28360c6860b05cd 0x3be2507c6f511c1 0x128a509cc4d00ca 0x148c2fd83a714fe) (w 0x8601080ba8947 0x2ee29285f91219 0x1252291c3f3109d 0xec426490d8d86))) (q (q (w 0x6344ad86ef1832 0xee40382910c16 0x26dc2958b5b1b89 0x211c42685c112b2) (w 0x20ec07e885b178a 0x1a8c35f83fb0076 0x20f442484951b12 0x1bbc4224959908a)) (q (w 0x1a5c1598dda936f 0x2dc7a14a29926e 0x1ad42998c4b0926 0x1a2c33b8785064a) (w 0x24dc60886971452 0xc96261846d100e 0x276234bc65117bd 0xe1c0a24937886a)))))) (q (q (q (q (q (w 0x194432d848f0996 0xa1412a414588da 0x51478b8c571206 0x236421a8457101e) (w 0x201c08f8991029e 0x32c3c284c308da 0x516094883b0a72 0x30bc1e089370f91)) (q (w 0xe6c328848f070e 0x51407984b90766 0x2134261846d0a72 0x319c37783250f0a) (w 0x516261846d0f0a 0x574049861b16d1 0x58433886c3067e 0x114429a8807092a))) (q (q (w 0xe5c61787c904ab 0x21341928771070e 0x130c0a282bb0dde 0x5443f4432588da) (w 0x892247c7c91e4e 0x114412a8093005e 0x32c0af848f17a6 0x11b426182bb0dde)) (q (w 0x48a049c325028a 0x18d40ac8441104a 0x17a419a87211132 0x6ac1088737042e) (w 0x109433f860108ba 0x51607e8b9f10b6 0x514112c6ef1099 0x153423c883d1092)))) (q (q (q (w 0x125404988431076 0x9563778c10828b 0x14ac65982211639 0x40423f8cb70a52) (w 0x20ec12a81450746 0x153423c883d1092 0x51624a80931086 0x5143f483330075)) (q (w 0xd1201dc0931086 0x119c3b284a501fa 0x2c320a2c965147e 0x2a9c0a288531d4e) (w 0xe74424883d092a 0x2c3411242558742 0x1afc1fd825516b6 0x125401d8d890d46))) (q (q (w 0x212441e84790a9a 0x9560498843073a 0x7dc112885912b1 0x20f42a684950076) (w 0xc9604988430746 0x25641de80d90241 0x12840fa85b9053a 0x212450a8b5b1a22)) (q (w 0xfec2a68479073a 0xec6c486a30d7e 0x20f40498843092a 0x7d450a8b5b13c6) (w 0xfec1ce832504aa 0xec6c486a30d7e 0x20f40498843092a 0x1d6c3c641f59092))))) (q (q (q (q (w 0x195c4ac4255868a 0x10942f484a71a22 0x11e441e884910a6 0x3d546c483fb0a9a) (w 0x1254351803b0d7e 0x894192c0931086 0xe8c42c41f583ea 0x180419289590e86)) (q (w 0x1bbc3bb884d0bd2 0x23b43668b5b0a56 0x362435f83fb03ea 0x210c24a86a30076) (w 0x20f4424854d0126 0x2ed432289348077 0x1eac3d689e30dfa 0x88435c85ed1352))) (q (q (w 0x268c35f89b50127 0x14340a98b4b1d96 0x1254351883d1092 0x148c01d88450fd2) (w 0x7d656082248077 0x268c32c830b0125 0x1a8c47687550a0a 0x284451787e88127)) (q (w 0xec42081f5108a 0x38945d041f5892a 0xc0c4204325924a 0x23d419244518076) (w 0x1ae458584b2891f 0x17fc114848f16e6 0x2a9c410880b0c02 0x21241c5822981c2)))) (q (q (q (w 0x211c01d8841107a 0x20f44248228891f 0x3892114c03b1082 0x132e4d18635042e) (w 0xd6e35c835b0f51 0xf6422587230819 0x268c6bd84cb0a22 0x20841a185ff06b6)) (q (w 0x20f442488ed154e 0xec4208ae70a9a 0x36242f4832486b7 0x1b2c2ff8821064b) (w 0xd6c47683430d46 0x123c41d8ae70452 0x20f4424890d10a2 0xec420884d072a))) (q (q (w 0x7d60fa88470016 0x21340fa86d91089 0x2124049849483eb 0x26dc01d8841107a) (w 0xe2a0fac1f50c46 0x8a601d88410606 0x53c32689510295 0x2e6c49285a305c2)) (q (w 0x5a41a982511076 0x88441e8849046a 0x14144d186a30eaa 0x65401d8841092a) (w 0x8a42b585a11e3e 0x121409c87e882d3 0x2bd465985a30712 0x8a441d81690bee)))))))) (q (q (q (q (q (q (w 0x149c4d187550442 0x141424a86a30a42 0x7d428e883d1092 0x5a601d88410d16) (w 0x266a170c4471d2d 0x212423f862f1af6 0x179424d81f5107a 0xec420884d072a)) (q (w 0x18b21adc4950016 0x5a41ad440d8872 0x1a2c2b5859f0736 0x21445f989a286b7) (w 0x21042f2835b0dc6 0xd6e0b488450076 0xf1422580611d85 0x94442683950782))) (q (q (w 0x2c0e086410492 0x167c1cd85a11a8a 0x9244aa838a8493 0xe40ba803f07fe) (w 0xd6c2ba8577070e 0x1a2c2b5803b1082 0xfe18186788073 0xe601d88410072)) (q (w 0xfe01d803f1081 0x1a2c06083ad12ad 0x15dc0838b7c8493 0x95c2f2814b0aea) (w 0x255c30f862f0762 0x20f4424884d072a 0x2bd419f868b0ad6 0x1b0c124800b0bee)))) (q (q (q (w 0x14740af86ef0076 0xe40b4884503ea 0x1254228838b007e 0x14445fe84848073) (w 0x6443f484d90406 0xfe01d88410cf2 0xd0c1a083170421 0x12644e180e1160e)) (q (w 0x4343d186a3007e 0x15ac2c08849020e 0x20ec24a803b1082 0x1fa20b4c0f30452) (w 0xec420864d1532 0x1e1c0b387508407 0xb5402481ab0e62 0x29e4210820305a6))) (q (q (w 0x212441086a315ea 0x21342c081f5107a 0xec42080390b82 0x59e114883b092a) (w 0x31ac2bf838d0c7d 0xa144138a010486 0x38418b41ab960e 0x1e0462f84650356)) (q (w 0x21243178b070e7e 0x20ec01d8841107a 0x2d8c03182668357 0x118c2608d2f0736) (w 0xe0a101c5e908be 0xa0c0ec8475007e 0x201c02082030c9e 0x1b0c01d88410ad6))))) (q (q (q (q (w 0x19e40b4851d028e 0xcfc363815f0356 0x1e0439d87490d16 0x20f431785e90e7e) (w 0x21340fa86c90b56 0xd0c42480390b82 0x8a441d81670682 0x32ca01fc581092a)) (q (w 0x36c20b4c63f1842 0x5a41c686f908ca 0x17a439f8781007e 0x20f442488210c5e) (w 0x16ac2e0884d0b02 0x1b2401d88410072 0xd041a181f50d8e 0x1254114883b02ce))) (q (q (w 0x5a669782e0807f 0xfc42285210a4e 0x59c36483430682 0x213424a82291076) (w 0x2c42780390b82 0x213a01cc1f5107a 0x148429383f302d2 0xfe42385f9107a)) (q (w 0x18cc31682190e75 0x244429684410f2e 0x16bc24d883d1092 0x136461c41678bf2) (w 0x5a601d884103ea 0x211c0fa803f02ce 0x209c05a403f8072 0xbcc1688679025a)))) (q (q (q (w 0x6a437c85750e2a 0x1b342f281ff0e7e 0x159c3168219008a 0xe3432586430c92) (w 0x22442c983c7070e 0x106c31f8b670872 0x21242e8803f07a6 0x7d401d8841107a)) (q (w 0x211c2fc85af0c46 0xa9a01fc3f30072 0xc2c18887e71bb2 0x21041e58b971076) (w 0x59e42385f90076 0x6ae14e8ce7040d 0x211c2fc85af088e 0x6ae2fc81aa8407))) (q (q (w 0x105c22081691221 0x126c41e88490356 0xfc10188470b5e 0xfe0fa803902ce) (w 0x3a742d14167844a 0x303c4f18389087e 0x1ba44d183a50442 0x148429385050eaa)) (q (w 0x21120b4c6a30b66 0xfcc427816902ce 0x210441e8849007e 0xe442381f50076) (w 0x2d4c11b82068073 0xe601c8494807f 0x210c01d87631081 0xe2461540398072)))))) (q (q (q (q (w 0x1214015817d08c6 0xee07089970902 0x2e7c16c81a3167d 0x264c162416781f2) (w 0x68e06582c482d3 0x7d642b800b1b91 0x10ca101c0db19c5 0x13bc3a142078bee)) (q (w 0x25a210cc2c9017e 0x14fa112c3431c2a 0x107a114c77b089e 0x8de20c86030a56) (w 0xe2124cd350071 0x14144eb42e1925e 0x3d407c86f285e7 0x10ec02289228607))) (q (q (w 0x1c9439783031386 0x2c1c76240459cb6 0x141443743118686 0x168471085a486b7) (w 0x1161428044872b 0x3b2c0378af9051d 0xe2147c125023e 0x7cc01c41898312)) (q (w 0x1ef4039803883e7 0xc6c2d585b30b7e 0xc9c55b801c80e7 0x9d622382748783) (w 0x1f1a1f9c35711c1 0xe21ffc01d02aa 0x4d47a6441f9296 0x2209ac50d0d82)))) (q (q (q (w 0xe8455444338b76 0x16b4004443b8bf2 0x114637088ca889f 0x3cdc0fa44758dda) (w 0x123e2e7803883eb 0x295a0f7c1ef0071 0x167c2d0839b032a 0xc2c5cb449581fa)) (q (w 0x15142a08d048997 0x13be2108a5089b3 0x234a291c5e71675 0x393229fc5af0b72) (w 0x300c01d8c0f1212 0x265c4ae8bbb0436 0x15162dc80bf01c2 0x303c1d589090241))) (w 0x300c23283890ef6 0x2eec24084851872 0x57f8b72 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,7896161296495799861303),(4,66527433515093),(5,2040039),(6,136901614182452),(8,119860593524869),(9,3911101588683534802985),(11,119860593524871),(13,119860593524883),(14,80273342496796),(16,2292174757820628414903070027300870),(17,382835106726879237),(22,7674764372901878702132),(28,1376296),(29,262471096758649564338632097832),(30,9003056067342853505173),(31,4685968447862754123823),(33,1013427578130604118),(34,30830744643933390112096260),(44,4685950429615350317108),(47,140203907670151),(49,508963937195270151),(50,47831507533831),(52,69825968332808),(54,1013427578130645113),(56,62871116218891689591373876),(57,5387052824449145184308),(59,1107952036370259985),(65,71334740884036637108084869),(68,1044929682556952708),(69,32039855016569794759639046),(73,38387527320871880360632386),(74,139649050722388),(75,105180494342099559932067868),(76,113260906021007),(77,103915527094324),(78,8187912261),(80,7181353014),(81,7674566190327542120583),(82,136901412257846),(84,314473343895676561434767335453),(86,6509740049),(88,38387195238944507204919318),(89,2150170652589545835751205056823317),(93,4685981958111478079510),(94,279806488991775929554201477140),(95,1491011),(96,132506655056079),(97,1966243),(98,9187514498681872752846),(99,1062973770631782452),(100,132506654711860),(105,47832447131655),(106,3557007377),(113,70125704383946569150660660),(114,1080925488924762133),(115,18777536198221792527885992874081648684),(116,207993875794555023565875363844),(117,117107988783156),(118,117107988668468),(119,81923415244853),(120,10939777126),(127,172883715414954646983309460655583426789434),(128,51682885427207),(133,963870935705747542),(137,3557064733),(142,83015275544584),(147,6510215197),(148,123709488275639),(151,986406527840714899),(152,62128581353501),(153,172882219891435472751641926915897166323753),(154,34155733464313029330321437),(155,262468980880201815603684622340),(158,2576138398512259912545276376047660),(159,468412297619251205),(160,3837206520499544596488),(162,11601918239148144881017040869833711657860798562350),(164,609131789255712054971575115808),(166,2474716442137541236529160457142316),(170,6509797393),(174,1013423728363749521),(177,101167352037511),(178,508963389251969065),(179,262462028929455148593148297223),(180,604171565252566992884712636468),(181,66526292647977),(185,89615902482453),(190,1315075283132653572),(191,7584096285),(192,95119098552372),(195,92919806599220),(196,11073388584),(198,105015642701876),(199,1143983581094379528),(200,11074052148),(201,774711505958502453),(208,609133602643964089856338354214),(209,9002857882567747993621),(212,262460819745340580137078677510),(213,4685981958661636489263),(214,10847144912193109417990),(222,123151745196082),(224,819750800968704134),(225,1035923583082487942),(226,1035927981531652233),(228,2150098843603716459575852614696964),(234,4990062091780815244786372289306632),(235,58829375463477),(236,76775866442615785679896731),(237,136355549806719),(238,441400596197974035),(239,508963935651946513),(247,8560118003803140194344),(249,8560118009300698333224),(250,4949465082203113126386149643714662),(255,1806001728584532012),(257,46731190476808),(259,8191291231262276173935),(260,34088551882759),(262,80273342496881),(263,571973097071222792),(264,262474118076930293647676858374),(265,102266259734690),(268,17614380458366584147917967953282351108),(270,88255421988844984502124548),(273,105016045478050),(274,572024226576769071),(276,152464114761132892238154662332372349370384),(280,9372062951427111821353),(281,15905955972),(283,572013783364001862),(287,4685941425712012869679),(289,30240126828564),(291,14647012062340917231639),(292,130857387352104),(293,30240126607365),(294,16711622708),(295,1108013067185864867),(298,1571790908461334574),(304,1008906931979452512),(306,270245117720600596),(308,33853833920188962826453008),(311,74357129229051205103542439),(312,66523675041828),(314,131951059804241),(315,102266460979345),(320,1787996129121157170),(327,314468810091671995611284217876),(328,12282388532),(329,12550823988),(330,12013690932),(333,999917328870719671),(334,4686022496006152257583),(335,10000326709),(341,3394583748519789887508),(343,4132561611055247695909),(344,6510190624),(345,8892371094902989766861),(346,21103969156960153405328589375190548524),(347,103916265185332),(348,5704744989),(349,8523409190731657134287),(350,846777896022474804),(351,9002857885867223318580),(352,9002857885867223187508),(353,9002839868169239298100),(354,9002857882567748780084),(355,572010485164728352),(358,57179973910533),(365,990910129817288852),(366,66525151658025),(367,8560329705974398378119),(368,103366374359080),(369,6174449693),(370,950360687451996212),(371,855785096552431766),(375,46732801212438),(377,59380138156052),(378,101717107875892),(379,136901614297140),(382,9002970478055991173172),(383,12416524340),(384,97927160843895161135693894),(385,1751936542622015492),(387,1116994424628641845),(390,21103644531930654356122563617545666566),(391,3984911079677370925084),(392,14905541226988338339893),(393,21103786607842453527155179008228253740),(395,3691151367),(397,131951194325124),(398,67076383744045),(399,594281344893407857551300673588),(400,8707908162163903733966),(402,21103786607839733001307657628203565102),(404,14905446626656480772125),(407,32989308690452),(412,12685107252),(413,12684992564),(414,103916332482613),(419,4649056922773817245740),(420,9076626847213796294806),(421,12819202210),(422,9408807865323961450646),(427,105015642783906),(428,123151745458229),(429,954863183070994486),(435,5172618633494152180603390147264674),(442,80273342496835),(447,887298196832829572),(448,896305396087570564),(449,950348591616016516),(450,124804368744580),(453,15503646772),(455,1459212463857246212),(457,8560329682332415287446),(458,631423777533779945867128914054),(460,19949489871648497523294214),(468,495453140528324615),(469,218257487446025),(473,9076811516241478590614),(474,126457663250566),(475,262463237633895815541051154436),(476,2576128492272046993798201084141572),(477,123159530176599),(480,6973526859083945074773),(485,69826370822199),(492,15053020595190753755202),(494,923326993851793540),(496,572024229798355023),(497,932334193106534532),(498,53332421566486),(499,34155991687203214269472790),(500,986377388634980484),(501,314468810350093051878288302121),(502,119861063303365),(505,7932924204995788849204),(510,2292184664061653044441381033279504),(511,657604719426961505),(514,9002984002601856114836),(516,1769950940997263366),(518,508967238281003087),(522,468430991934496847),(524,8523489359),(527,1121531561642491944),(529,1842030525603495980),(530,69826572378191),(531,1787975236655292420),(532,8302021239699487768724),(534,11953958580309222031364),(535,53332421566544),(536,262470492037476332792856092678),(537,544997683157966889),(541,55617339782623201795563607),(550,508963388580823108),(551,544997684231725141),(552,136904231075936),(553,279806489213159386885031886854),(556,8523374642),(557,131956429430928),(558,572018181410316326),(565,14351972260597132320786),(567,1017926228882333748),(569,59380137893917),(570,16711139424),(571,32038748090315536790306857),(574,90719708962869),(575,69825968316486),(579,6174498869),(580,314465183056012789434508877878),(581,9187469458837174001826),(582,118209782366374),(583,16712015912),(584,990910679573102740),(586,74357719601440902301278263),(588,34088551882774),(590,311997766048538184894724325422),(591,631423777755140872551546732710),(593,4169432591650964299855),(597,279806488807195892779107663876),(598,17614360195764928077464281604348329988),(599,118478493705750165850341382),(600,1121517267924459716),(601,314470926228558829303919755310),(602,50581561843732),(603,131948912320605),(604,999917878962077846),(606,9002984003701568602245),(607,15906611327),(613,69826370838587),(614,5704925189),(620,1008928926507565152),(621,2150173130585244568318257590927387),(623,990910129816895621),(624,69825498636335),(626,9371981886633818906665),(627,3911146639523953696797),(629,9076798001593970188423),(630,6510256195),(631,33854018585813373099032620),(632,468430990793383983),(633,963840146494201942),(635,62127776047145),(637,10323037385189039406528903849940698339921562222596),(639,455617248347862551842549194846),(641,1823994134915096582),(645,508960089374457885),(653,118209849516210),(657,4685981958661636489293),(664,311992929939422362203222278210),(667,9408852906269715611783),(669,1044952223887433780),(670,131948576833633),(671,136354877808745),(673,127555698237603),(674,450646748475363361445699559477),(676,8523395679932774629508),(677,53329871052829),(688,571990141984759834),(690,6509994013),(692,26106183779),(694,1143983582168752220),(696,609133602644441471966393999392),(697,122609976647877),(700,129757942939812),(703,2454451368531065294199149744898068),(705,131948912222261),(707,11953958580309893677126),(714,1787965339506745350),(715,67626206666772),(716,7969952819275111653429),(717,67077793030189),(721,53332018831392),(723,2617507847),(737,64383048409769162318782516),(740,311992928684886121059925196838),(745,103915861745684),(749,100061262823477),(750,32038674249289998237212676),(751,21103786615273720540303786547010330679),(752,4649047937567345532983),(753,468430992672546863),(757,131948912320565),(762,131957301805228),(766,59379735519302),(771,13503521126143398363182),(772,13503584177088541343790),(773,12416639028),(775,9002857885867223064628),(776,8892375571561427796020),(780,1148555360443424943),(782,42374132432687432042625728914939805858),(783,1144046262788145326),(784,3691249671),(788,5172564151739347282571593406758982),(791,38387564232380474408632386),(792,34156139369251540314693640),(795,3556950021),(796,62128581615676),(798,9408879927867479441540),(799,57180980633668),(810,29140413915141),(812,67076719624269),(823,77078097897519442973646900),(825,314470623812609467160057053228),(826,262459913014059858620387049476),(828,2007092),(829,16443416628),(830,20273019115432268041168146584536784942),(841,1143983581094649897),(842,999903580948406414),(843,9039940546092263465166),(844,3837386691972967055367),(845,32038821863774984626946052),(846,262474421489161484301217841161),(848,8214690355266556165292224770646037),(855,84566322337542999411057872516837757148457970239315986),(856,74357940935341591244529842),(857,139654822838458),(858,9076811514592278274183),(859,67625804152854),(866,122106193763040056035655730),(872,572019281593229374),(873,262461726476630302804435681284),(874,508967238012370989),(875,53332153065504),(889,1751936540138848260),(890,1080982120351064196),(891,1769950938648330244),(892,1787965337157812228),(893,172883715394664809134959159140970698211394),(894,1751958533056086060),(895,1823994134176776196),(896,3318039),(897,1842008532686258180),(898,2150145892579612871030002589990932),(899,69826236555293),(900,9408839395470833008723),(901,3186967),(902,3252503),(903,25994340335139282386731012),(904,73752777022235678772707524),(907,57179973910569),(908,108308875436111),(912,3318049),(913,3350817),(915,3219749),(916,3252517),(918,9371900821838244265992),(921,3252519),(922,117653516230709),(924,3350823),(925,1769972931565568044),(926,74961665957369359715844246),(927,1783483730447679532),(928,1148541614467752086),(929,1819512527466643500),(930,9408695262688423854230),(934,3285297),(935,14352044320389790793794),(936,14499618272979467206722),(937,14794766178158820032578),(938,67076719550524),(939,9371959417022582866041),(943,8302025744948517314766),(947,549501284328996941),(949,3252549),(950,3318085),(952,1013428127954141332),(953,3252551),(954,3318087),(955,14942340130748496445506),(956,14647120165776485146642),(957,14610298737421724516418),(958,14757823148216879308818),(959,15052948535398095282194),(960,26643054691),(961,46730720731144),(963,26374619235),(964,27112816739),(965,3219805),(967,3285359),(969,3318109),(973,3318111),(974,6510329885),(975,9408839394920943370390),(976,80273342496875),(978,954843394345042004),(979,1143994578694602878),(986,963850593599782998),(987,819735405523927094),(988,1117016417009041436),(990,1035908187637710950),(991,1008886589873487968),(992,855785096552194183),(994,53332018855965),(995,657604719426961424),(997,314470623812559920967891566612),(998,4706091024053079385222146354610231),(999,46732935602205),(1000,8523251547150365327510),(1006,4169432579004164341805),(1010,38386973832958183658029077),(1011,14429904948),(1013,490925348289355796),(1016,968375087236694163),(1022,9076798001593164652694),(1026,32039928803546090067894304),(1028,16108069005),(1029,69822545502228),(1030,954846144130785364),(1031,131956026753228),(1032,1121499673590276148),(1033,77076990962235442539315332),(1034,9224480049370997866674),(1035,1121500773101920308),(1037,1121518367436087446),(1038,279807396018051421767414882308),(1039,123151745458258),(1040,7583998029),(1041,110621398517234025747955790),(1044,972894630654484501),(1045,14647106646730057334788),(1046,53332622925856),(1047,14227873885),(1048,7933059301438864654364),(1050,544758000333941088812128059444),(1052,38387305905878357156151340),(1055,2150098844208105591415721020260358),(1061,47832446869511),(1066,19949489898671744554958854),(1067,1117012568181407864),(1068,38387564034195149212155910),(1069,572023680042459191),(1070,508966686712733734),(1071,1112490274037334068),(1072,140200014692404),(1073,47831507435527),(1074,549501283926122504),(1075,828760197904244788),(1076,1022420481855488052),(1077,25390246427791075900964868),(1078,119989097627480888594112530),(1084,468396903785209861),(1089,4686022491057880162372),(1091,15034196175),(1093,1022418281489924148),(1095,314470623664994976676175855620),(1096,508963938873499696),(1097,1117010913141375028),(1098,468400752277233669),(1100,544997684566949905),(1102,1116972980930379896),(1104,1107989974219931700),(1109,1842018981268070406),(1116,441403896880578610),(1122,8523472967),(1127,6107603004),(1134,7181320242),(1140,56631157776466),(1141,1098981675453677620),(1142,8523595838),(1143,3910993502292410744876),(1144,959348643239198748),(1145,828762947757178932),(1146,46733271195701),(1147,46733271162933),(1148,6979870728),(1149,56631157776406),(1150,1071984270166614182),(1151,47832447057940),(1152,572024230469492798),(1153,7859209280796557885492),(1154,4021858611570007154696),(1155,50583374045204),(1156,468430992672219143),(1157,990909030103818292),(1159,136350247354464),(1160,262472306053458114634320543810),(1161,1112492474402897972),(1162,1148519072331612183),(1163,609131486839312319119939149856),(1164,89618654371945),(1165,30240126795781),(1166,1148555359906676919),(1167,1144037459110567977),(1168,2150175607069896729350564233797636),(1170,262470492037476332793191841836),(1171,9150665990447714500640),(1172,959370087072161844),(1173,727940178934492589958258294790),(1174,29140346839060),(1176,9113736524086650372148),(1177,508966138500735047),(1178,69825498669118),(1180,30239321391111),(1181,83023128199221),(1182,136901412503606),(1183,7932928714642998607924),(1184,140200014569524),(1185,69825498357789),(1186,1099005867595169901),(1187,508960090381090833),(1188,8523579452),(1190,846777896760828064),(1191,136903425769556),(1193,32989040255012),(1197,959367887646138420),(1199,3557179421),(1200,62128917299232),(1201,3691421725),(1202,2271904730338006202848682145497134),(1203,53332153065494),(1204,34088551882790),(1205,32039670540121858879045636),(1206,1085494518084829293),(1207,262470492258846274375257702404),(1208,74355690216365974753656884),(1209,62128917299285),(1210,9002970490152766119957),(1211,614092012816045240081272307845),(1212,4685936918815998140457),(1213,1130504672546816052),(1214,1098979476094951476),(1215,105007051849766),(1216,62128916791325),(1217,8560329651541592694839),(1218,123709420339286),(1219,116554742792225),(1220,1099005867595432045),(1221,131949516218453),(1222,139646432895029),(1223,1639371843255623733),(1226,9003056067339631935580),(1227,50583239565348),(1228,508963939007643716),(1230,1121514519011033236),(1231,314468810054886610900305330238),(1232,1144032512986611838),(1233,8523710556),(1234,62128917299292),(1235,122105344938054601393897476),(1236,69825498677327),(1237,69822679752751),(1238,14647012062338702442500),(1239,2576145827362011857351552484786231),(1240,414377898519330836),(1241,468430989786751023),(1242,62128917282848),(1244,963836846952595541),(1245,1148555905367113890),(1246,62128917102633),(1247,109408991060009),(1248,572010484829044791),(1249,30240126844950),(1250,9002839860471583375411),(1251,72542264363739312596639814),(1252,61026586763311),(1253,62125628530726),(1254,139646432878613),(1255,1080933737074270261),(1256,10133700616),(1257,2150163217090148449205513728860164),(1258,36574175367821401210085417),(1259,59379802611732),(1261,53329065590801),(1262,47834259308599),(1263,117654254436405),(1264,140202094755926),(1265,277331515939624790701357154348),(1266,7248248883),(1267,4169432591649823121449),(1268,100061262823445),(1269,1144050652847898677),(1270,9003002017000365522965),(1271,6174695484),(1272,9076694405056833142919),(1273,100062068129825),(1274,46732935602212),(1275,4685977457260629778487),(1276,57179973926953),(1277,50583239688245),(1278,55617339782627599774916695),(1279,604181237950603217833564741682),(1280,32989040254996),(1281,100062068129845),(1282,53332018855968),(1283,56630687858729),(1284,136347495702621),(1285,53332018757692),(1286,824250002146770996),(1287,8855405533766356074548),(1289,15089828501749435277344),(1290,8523595823),(1291,46732801359908),(1292,131948912222229),(1293,53332018536477),(1294,9076811514592278274246),(1295,9150598491986426708088),(1296,73752592523266994365194387),(1297,4685981958111276490793),(1298,69825297104947),(1299,127558852305022),(1301,855785096082620477),(1304,75566940623001156706558099),(1305,53332153114677),(1306,100061397295158),(1307,74357940935341041152909458),(1308,1143983580759367762),(1309,855787295642878097),(1310,1315084628981489668),(1314,9371954865036054929461),(1316,117661570228358),(1317,131948911960085),(1318,572019281996038231),(1319,14942159954874275610630),(1321,468430988847120391),(1324,1044959372659425413),(1325,47833453879334),(1327,4464607518426269147177),(1328,1143983578611621938),(1330,134155989524643),(1331,68010194893611054185111712),(1332,56628540153892),(1334,508963939007627272),(1335,3557064723),(1337,4685981958108659130390),(1338,67075914039325),(1340,572024230469156911),(1344,4058752127208035762198),(1345,5839167517),(1346,508963937195270152),(1347,46734747344916),(1349,572024230469492830),(1354,9150553435095270719608),(1355,7248535643),(1356,5704925213),(1357,171520924371703915136817448353763143565330),(1359,314470321470415540720478142508),(1361,15436669071),(1362,4058752127206894788649),(1363,8523726942),(1365,609136323133165828765366542398),(1366,74962403908141019048517649),(1368,508963937061052424),(1369,8781505959783715618961),(1370,7248248891),(1372,2751643668),(1373,1148519072331612326),(1374,1116993323036344440),(1375,9076843046387410083975),(1376,69826572509278),(1377,1035927977974374454),(1379,47832447131668),(1381,572019281996030039),(1382,122604070248551),(1385,8892375579258210533540),(1387,302088200514816231442559287346),(1388,56630687973398),(1389,495453140528324646),(1395,69825297080375),(1396,4685981960860727042096),(1397,126450682994741),(1398,8191183131675536392342),(1400,5839044627),(1402,8523726910),(1404,1787965339640979460),(1405,846777896827879487),(1407,22542136090629),(1408,123703179010133),(1409,62129588469808),(1411,69822679785517),(1412,279253416822448149),(1414,172882219891450331054649270457350421430318),(1415,4161200147),(1418,572010485097168925),(1419,12818825270),(1421,463918594536169494),(1423,1824004582758588422),(1425,3837386691973973729321),(1426,1080933736537448515),(1427,1117015317564457080),(1428,6912925715),(1430,314468808837270880602240155676),(1432,7932955736241568268438),(1434,508960090381459488),(1435,62129588469840),(1436,2751725590),(1437,4685981960860727042128),(1438,876604),(1440,614090803299713617019624882336),(1441,4649056922774018572332),(1442,876636),(1444,6174507067),(1445,6174498845),(1446,21103644531929143198848045331077283846),(1447,9408965508355497582782),(1448,1117010915222388856),(1449,69827176046639),(1450,468425493705162760),(1451,9999482888),(1452,2576143350271125651360332959236112),(1453,6376087612),(1454,3837386676580274069545),(1456,3959857188),(1457,572019282062991408),(1458,1008859098793811989),(1459,468430992672809039),(1461,571987392802971689),(1462,96114288681857373186736174),(1464,8523702366),(1466,9003002018100078477460),(1467,572024229395554336),(1468,468427693399597064),(1469,207993875794555024665588318212),(1470,108312969494662),(1471,2751725588),(1472,57181114761233),(1473,30239321489415),(1474,140203907670214),(1475,13429779186393918570540),(1476,9003002018100078084165),(1478,999917878962077719),(1479,1842018981268348960),(1481,572024229395554366),(1484,73752740119740881854677140),(1494,999917878961684551),(1495,495453140528414807),(1496,47832446959624),(1497,53332622442525),(1498,122408425186410819356295234),(1499,119688342092277903713206338),(1500,1004420928631717972),(1501,54432000286740),(1504,9076798001593969721415),(1508,1112515566226948150),(1510,136903627563186),(1512,2150173131189781296628164591108116),(1514,69821203193877),(1515,7674638264415596716172),(1517,73753035276651610053574804),(1518,98531291680774055686422596),(1520,468430990793498671),(1521,17614360195764928077450771906454241284),(1524,7674638256168252850309),(1527,6510329873),(1534,1099002564899086405),(1535,609136020532996765652402487430),(1536,74357424381469331744276614),(1537,62129319985231),(1539,311992929976338370547801489474),(1540,135805256892580),(1541,32039965665502442018947101),(1542,14647174208971610841094),(1543,3911124121526621863942),(1545,47832447107091),(1547,122406174453914507237548038),(1550,9076770979996407218326),(1552,6107603012),(1556,262471701406067351385574752260),(1558,7010609527006506008721),(1559,62129386848273),(1560,69824693051421),(1561,62129386864657),(1562,67075914219597),(1563,53332421566496),(1564,52232909922324),(1565,2662693),(1566,5839020087),(1567,5704802357),(1568,1035927981732978822),(1569,1842020080779714564),(1572,131957301805245),(1573,9003002018649834406021),(1576,53332018438166),(1579,9076798002144061571207),(1580,4685887360526050508828),(1582,72846340682231216505757705),(1584,67074706038837),(1585,1085497268072259748),(1586,66527634972742),(1588,69826572509251),(1589,279807395243378250361749012486),(1590,66525822763049),(1591,66528037576771),(1592,5839020054),(1595,8120721449),(1598,4686022496006420889647),(1599,10805313564),(1601,9408695262138332397718),(1603,1144046262788145329),(1605,2147647505),(1606,9076770979996205965462),(1608,14227628085),(1609,47832447131680),(1610,436896996301971476),(1611,1121518367436087431),(1613,9076838537839242788999),(1614,8523251547150365376678),(1616,9408884439714182652111),(1619,47832917008437),(1620,47832447057928),(1621,53332622925904),(1623,9076770979996205891767),(1624,69826572509246),(1625,2576128490155799620174094440783916),(1630,549501283926122566),(1632,131956831363177),(1633,20272877106370138091793196425368715270),(1636,1080990362929848399),(1637,50581092057133),(1638,5172633493308612027649046307143830),(1639,136347495604245),(1640,572010484829167638),(1641,69826371133527),(1643,53332153114644),(1644,1099005867930714221),(1646,495453140528062471),(1647,14610330271413866733609),(1648,544994385696464934),(1650,53332421533776),(1651,508963937866604583),(1652,999917878961823879),(1653,999917878961578119),(1657,1022438075987951764),(1659,252559716987521837668862312452),(1661,14905212431228647825414),(1664,19948899517284195091136516),(1665,508967238012510256),(1666,1008926177124515936),(1667,262470492037476332790507159556),(1668,4058752127205888016406),(1669,4058752127205888040982),(1670,572013781216305199),(1671,14227513365),(1672,2150173130585465956269840052797468),(1673,549710667369995814319500083332),(1675,14610298739071461736514),(1676,4686022496006420889679),(1677,74357498236005668642668679),(1679,119687567288493311217205314),(1680,5704687645),(1681,77078245444448234050519202),(1685,262470492369517728868474404903),(1687,34156176199688194714189870),(1688,382836208453361669),(1691,53332018872340),(1692,69825498636350),(1695,117661570228361),(1697,140203907670182),(1699,1010193228048634083570570797104),(1702,463904850171043881),(1703,4464575966839121977352),(1706,463901001746030614),(1711,1099010816069132484),(1717,33853944816841031409844268),(1718,1103486374659940518),(1720,129757943079075),(1725,7248502869),(1727,57177826205732),(1728,311994441502579288907440308268),(1730,126457663250599),(1731,279808000370424893023302664236),(1732,8523710524),(1733,508963389252026455),(1738,572019281593335895),(1739,14966317166),(1741,62128917282845),(1744,17614360195764928077464284904494039061),(1745,3173137251242355195924),(1746,468427692728123400),(1747,1148555360443678942),(1748,876629),(1750,1824010627858006032),(1751,262472304688200871703444946960),(1753,7248240693),(1757,12684320853),(1761,8523210791),(1762,17614218290707897049534109230584750124),(1765,10804756496),(1766,17113677920),(1767,123151745458197),(1769,139646433140757),(1775,727940178971584252433408524311),(1776,50581561843748),(1779,123151745523797),(1780,1143983581094977621),(1782,418881500093194260),(1788,131956831232041),(1789,468421095188398085),(1790,572010484829167648),(1792,1008854150991282196),(1794,74357830281905344559308966),(1795,9150598490336890331256),(1796,9150337241971252297848),(1800,136904633729126),(1803,18777455063624665444250617059949461508),(1810,262471398990104467996261335084),(1811,136347495407669),(1813,311992928758700120052307689494),(1814,2555846079644826301157929310846998),(1820,38387859393796452441759781),(1822,57181114777617),(1825,53329065574417),(1828,8818399452329718177942),(1830,46732801286166),(1836,628947897750361596845895303334),(1838,9150620954450769625110),(1840,508967237542346793),(1841,29140413947945),(1842,1130507972356915350),(1843,4169459613796068098093),(1847,1144014920800567422),(1851,1080963974248079414),(1857,136349106503713),(1860,5963285945831363350983996258435077),(1861,508963937866588197),(1862,571983915489803958286568579094),(1863,3763527634444456624148),(1864,8560329651540653170743),(1866,62127776235561),(1868,47833252274185),(1869,136347495342101),(1870,468418346275315733),(1871,1747442840008957956),(1873,13958232730964579545593444893926244356),(1874,97926828689896449576599556),(1876,69825095983126),(1877,950363987329343654),(1879,136349106503689),(1882,9261364524272049627332),(1883,1946337297),(1886,56630687752230),(1887,56630687752233),(1892,126450683093025),(1893,53331481591837),(1896,131948912320545),(1898,572019281996005463),(1900,81919455191081),(1901,9408695262688422813719),(1903,29139809861637),(1904,17046528094),(1906,110621398472192531379150926),(1907,1301576577401798660),(1909,572019281996005459),(1910,88859885128365020432220200),(1911,2150158273491163044391432034189341),(1912,9003074081740289319045),(1915,1315075283132653589),(1916,1842008535035191302),(1919,896276805966422054),(1920,1144046255204147305),(1921,131949516365852),(1923,1004372543476129879),(1925,468412845562855429),(1926,33249297426088228964261943),(1928,1080995317645107374),(1930,69520835582720337681768598),(1931,9076811516241478590662),(1932,1639371844329447468),(1933,10133602312),(1934,1103503968993730758),(1937,609133602644441471966393925640),(1946,8301971678658546483336),(1950,123314344747336098625716290),(1952,999917878962077875),(1954,657599221734318173),(1957,4538408008819061309486),(1959,18777536198221792417160497933645725740),(1960,69825901322327),(1964,9408938474112543907963),(1965,50583239294995),(1966,50583239565331),(1967,657599221734023221)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613987 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6c22389f30ab9 0x173e1cd8b5c8b5b 0xf122f6c6ef0635 0x1f1c16e803918ba) (w 0xc6c2d28b810736 0x5bc5be8387070a 0x186e2f687bf06fe 0x2492320cb5b1059)) (q (w 0x18411283c3118a 0x36cc19881ed0f6e 0x1bec039827b15a6 0x268c28484f91b12) (w 0x8342d985bf0072 0x5bc1c383750f42 0x2df435185ed0f7e 0xdfc6b885e50636))) (q (q (w 0xc142a141ed8b56 0x1ef42a1c5b70072 0xdfc0f688330016 0x38433c41ed8b56) (w 0x268c2f28577090a 0xe1c0f687a50a0a 0x2df42d585ed0f7e 0xdfc48c81ed870a)) (q (w 0x19142a188328c8b 0xdfc2d581ed01e2 0x7b6375831a81e3 0x1414505832702d1) (w 0x5a60b8850513f6 0x5a433c8f5f1415 0x1efc5be83870f4a 0x1ed22a1c37f0bda)))) (q (q (q (w 0x1a3434587b713ee 0x318c513861b0bca 0x2df4106831b0b82 0x1efc1bf854301e2) (w 0x186e0f6889d0bda 0x1b02322c0d90039 0x191416283271e8a 0x32c33b81710bca)) (q (w 0xdfc2f687bf0a86 0x3d143df464596fa 0x3d6441b46578bda 0xc9c32b89490d7e) (w 0x19dc0b88b7d058a 0x5c62a1846d06fe 0x13e4352831d170d 0x37438187af07b2))) (q (q (w 0xe9421f8171019e 0xb7438b87b5073e 0x35c42e68039140e 0x32c30d87bd0c8a) (w 0xdd43d0820d0636 0x17b43df8543070e 0x3c41bf81ed113a 0x1efc2b2801c81e3)) (q (w 0xbfc01c46458bda 0x5bc2e6861085ff 0x54c478817082df 0xe45038b7f0f6a) (w 0x186c3de864502de 0x150c5be83870636 0x3c42f687bf06fe 0x5be0058e1081e3))))) (q (q (q (q (w 0x1fca0b8c67b05f9 0x43c08542fd91e2 0xdfe29c84d88217 0x9ba062c00b0189) (w 0xf6c159426f8cc2 0x136633c897c8567 0x36022a1c29112e1 0x17546b546118bae)) (q (w 0x16c62d889e68c37 0x2ca18fc0c3063d 0x175c4b240b386f6 0x196e2ea89e28caf) (w 0x12ca01fc23b007d 0x175440e423b8c02 0xe5634283948967 0x8da038c36d00e1))) (q (q (w 0x19dc0fa4237874e 0x8e06f802283eb 0xe2189c37b0625 0x60c01c427384e6) (w 0x6060c080388307 0xe2135c26b0071 0x9ec01c427984f2 0xdee2e6803884f7)) (q (w 0xe21d3c5c50071 0xc1401c45c58b8e 0xbe617c8038860b 0xe213ec27d0071) (w 0x78401c426d84da 0x1f603e803883c3 0xe203dc07b0071 0xbd401c4187830e)))) (q (q (q (w 0x7960f2803885eb 0xe20d7c1af0071 0x6cc01c41b18362 0x6e60dc80388367) (w 0xe20dbc1b70071 0x62c01c4185830a 0x79e0f380388317 0xe20f1c1e30071)) (q (w 0x3401c41b5836a 0x7ae0f58038801b 0xe20f4c1e90071 0x71c0e0403983e2) (w 0x70e0e381c28383 0x17420c9c1c70325 0x71c04041f1838e 0x71e0e383068103))) (q (q (w 0x2ab2183c009135d 0x175c54d45c78c46 0xad62ea82b48b9b 0x24e28e809306fd) (w 0xf0409081750345 0x3cc1f5807914d2 0x24c34b84b91e82 0xdd43d088130f4e)) (q (w 0xf8c1ee8381041a 0x1a3c65740938f7a 0xe0c1c080930f6e 0x68e0c688a08127) (w 0x13d41e0c9a30f4d 0x19c63e7801c8ba3 0xdec04986ef09a1 0x172c3d285ab0b82)))))) (q (q (q (q (q (w 0x3bc3b840938636 0x19cc18588ee8b97 0xcc44828d888ce7 0x2a9c12286730cff) (w 0x151c28e87a711da 0x8341ba87a10536 0x341416483830702 0x3c403c87e70b96)) (q (w 0x16ac1f183e907ba 0xc6c2e087bd06f6 0x18ec2be42458126 0x9143db8a6902ea) (w 0x17043de80930cee 0xc6c078838506f6 0x23dc1f585c88127 0x15ec33b86790f4a))) (q (q (w 0x353c0ba82151366 0xdd43d0819f14d2 0x91603c80f1070a 0x14741bf879d0039) (w 0xe0412287b70536 0x91604983dd0706 0x94c0e08d970535 0x16942cf87a70bee)) (q (w 0xc6c1c28b850d16 0x70604983830702 0x7060e082450f79 0x91633c81890af5) (w 0x9142e4cd210039 0x19ce1c280f10c77 0x3c412284730039 0x19cc3d283210bca)))) (q (q (q (w 0x24c1f483e3070a 0x1edc33887a488e7 0x1efc1bf829b0b96 0xe140e0824508e6) (w 0xf741c1838101e2 0x24c31d41c18126 0x90a1eec38501e2 0x268c3db84f513da)) (q (w 0x1a2c2d287a7036e 0x5d42d987bd170a 0x19dc190857b0bca 0xe0418d83dd0f4a) (w 0x9141f183e90706 0x16fc1c280f10126 0x7b444e40938382 0x64a049c0930383))) (q (q (w 0x7b62bd8575045a 0x169201cc27b0071 0x178c366422d836e 0x25d415643dd8c0a) (w 0x191c4ff43e39bc2 0x179436086bd09ea 0x19dc1f181750afa 0xfa61bd824487c7)) (q (w 0x11ce1c280f10636 0x8b21e0cb850781 0xe042cf422d8d1a 0xe1418d860d144e) (w 0x3bc4ce459f8f4e 0x3be2e487a501e2 0xd3c0db82f905cd 0xc6c2e2859e8b93))))) (q (q (q (q (w 0x172e33b857c8b3f 0x1a142cf463b8bca 0x11ce32284728ce3 0x17b43df81530039) (w 0x2ac11985ca8ce7 0x2040b6827f02b6 0xc6c239809307fe 0x17b43df838501e2)) (q (w 0x3d14339855d086a 0x2063d285ed0f7e 0x15f42f2817305e5 0x19e4049816d02d2) (w 0x1efc322838501e2 0xf02040c0810bda 0x5b42f287bd0702 0xfa42bd85750b6a))) (q (q (w 0xe14078831b0cf2 0x141400485ab0c8a 0x1ed40e08b010f7e 0x19c43d340938102) (w 0x8b4127838082d3 0x171404083850d1a 0x10740a241738636 0x334c4e0865915ce)) (q (w 0x1a8c2928d3909c2 0x8a40a8886c828b 0x1e9c4fe8f510ef6 0x1054305801d0dca) (w 0x281c59483c707e2 0xdd41c587bd0742 0x16fc03c820d0f42 0xe1432283e90126)))) (q (q (q (w 0x2043da831b01e2 0x2e142e8401d8382 0x5b41c18381092e 0x357c2e085e50af6) (w 0x3afc56387bd0196 0x19ec1f4801d0f6e 0x2043da80930f4a 0xc6c07883850c8a)) (q (w 0x225475181d2803b 0x562078c2c9017e 0x18dc67b416d8e3a 0x202119c04d0742) (w 0x20601881e30fe2 0x2aea01cc2f90071 0x15e20f1c1b705f2 0x1c42127c5ef0722))) (q (q (w 0x44c3ff427f88da 0x15ac2bd824502ea 0x16e42df86ef11a2 0x19dc2d583910b66) (w 0x15ec74d818886eb 0x16ac1c886770ad6 0xf7c15988e30b7a 0x1f421c0c4c906ea)) (q (w 0xd5c17c8a4900ba 0xe041214385845a 0x29941ed838510fa 0x5d42f9851904fe) (w 0x238c2de857b0312 0x15ac2ba83df0566 0x13241c886770b56 0x1bbc471438186ea))))))) (q (q (q (q (q (q (w 0x13241ba83810a7e 0x1b9c52688e686eb 0x2a121c0c56711a6 0xc821e0c7e11d5e) (w 0x22f41ef83db0702 0x14641c8867704fe 0x132420786ef11c6 0x51c2388a208703)) (q (w 0xcf40468319003a 0x19dc1c885191e6a 0xd2c1b980870806 0x7940f081e7030a) (w 0xe0441985cb12ee 0x103c37785630abe 0x78626483910cee 0x239c0f085671499))) (q (q (w 0x9fc45e88d30dce 0x238c28c83910cee 0x51a0f0c4c90dde 0x1b9c1a588e71e0e) (w 0x2de05c80b71066 0x744718471092e 0x1f403d85ef0be6 0x9e422b80ab0822)) (q (w 0x19dc13f88bd02c2 0x2e626485190722 0x704047807b1e69 0x26c075826b010e) (w 0x21a444584d912b6 0x62417f857d0cd6 0xe4428c841103c2 0x23e26488330cee)))) (q (q (q (w 0xf7c0478e070781 0x22f446983a106ea 0x14641c8867704fe 0x23e26486ef11c6) (w 0x2e446983a10781 0x1bbc471808f1012 0x19dc13f88bd06ea 0x132446985190722)) (q (w 0x2e604681c2811f 0x2af4576814b141a 0xa44305895b0abe 0x234c75f887d1066) (w 0x720e0c1610992 0x33cc14f8161016e 0x19dc13f88bd03da 0xc40178bda816f))) (q (q (w 0x2ba447340318cee 0xc405586e704b6 0xd5c0b081c1016e 0x234c75f887d1066) (w 0x132433b827f117a 0x17cc47181f10782 0x17942f784011012 0x234c04783a106ea)) (q (w 0xe4433b827f117a 0x21a018c4c90a32 0xd404340b7806e 0x19dc05b857d19e6) (w 0x200406a88ea806b 0x104401a822b045e 0x1f841e088e308aa 0x3afc43e83a106ea))))) (q (q (q (q (w 0x9fc45e88d3011e 0x132428c83910cee 0x1bbc0f840358062 0x70205bc4c90af2) (w 0x2141ab80b70326 0xd422b80830822 0x23c75f887d0062 0x19dc13f88bd1066)) (q (w 0x132446985190722 0xd63b7842c8063 0x161a041c5fb0819 0x1c0c3bd876f0872) (w 0x21603780670756 0xb9a047c26d17ad 0x2bea05bc1b5157a 0xa0c14982d504ee))) (q (q (w 0x95c12885a881ab 0x2ac053865f1a7e 0xadc04d8369092e 0xe2c654887c814f) (w 0x19dc13f88bd0062 0x132403c85190722 0xa144af88008157 0xc8c2af81468383)) (q (w 0x272a0f0c34f0d66 0x79646d830919be 0x79410985f31de1 0x6ec00e801f0df2) (w 0x20cc1c88195037e 0xf7c15988e31136 0x15ac34686771462 0x19b45ab84968377)))) (q (q (q (w 0xd3c0f081bb05e2 0x3cc07d80f7121e 0x21f434680790a9a 0x9fc45e80ab0382) (w 0xc428c83910cee 0x1b9c09184c907be 0x3a6c12140ab80f2 0x17cc0ba838510fa)) (q (w 0xe9c19082450af6 0x9fc41983db0156 0x132428c83910cee 0x2ae018856b07be) (w 0x16943b7839b1d49 0xe0c02081b90e06 0x33c24b865f08e2 0x11e4065811b01ba))) (q (q (w 0x226c41982850552 0x1041c2887c8083 0x15ec2f981750316 0xf6c1d38321048a) (w 0x20cc33b839107de 0x27aa020c56b07be 0x179426481bb8dce 0x6fe28c83910822)) (q (w 0x103c2be822b0325 0x2ac020856b037e 0x9fc26483750062 0x64e28c83910cee) (w 0xde20780370af9 0xdc20885e50375 0xe4433b856b0326 0xde01884c90a32)))))) (q (q (q (q (q (w 0xdc0c9ce071d05 0xde26480ab07be 0xb9416280a71d05 0x53c41984970cda) (w 0x54405187e0814f 0x7455f8801029e 0x197c23881910ade 0x202476c8497014e)) (q (w 0xf7c15988bd07b6 0x15ac1ba80ab0082 0xc401b838b10fa 0xe4433b827f0992) (w 0x321c79a40a38a32 0x52c02d804f0b52 0x2774252839b0a3a 0x11c41c1808d01fa))) (q (q (w 0x29e0a7865f08be 0xd2c0538ed9092d 0x20cc1ed80870dce 0x1041ef82b3117a) (w 0x21f423783750156 0x31c13f84c90716 0x28c28c8411006e 0xe44018856b0cee)) (q (w 0x13241ef80ab0326 0x27742c489c28063 0x1201bc64901fa 0x20fc42c40419602) (w 0x21e195800101ba 0xbb419f866b1555 0x6dc74680f305ce 0x3bdc15340a38d1a)))) (q (q (q (w 0x1cec195828716c2 0x62c0f540a78e4e 0x31e28b880e8157 0x64e0da811105cd) (w 0x11b460e8c8d1e29 0x32c3b841bb8d1e 0x11c0258120837f 0x192c4bf8b4e808f)) (q (w 0x67c5528b230bee 0x7865ff8c1c8097 0xe9c2b5818b14b1 0x7961a88a0e8317) (w 0x325a0f3cc4b1275 0xa140de422b959a 0x12e4551814a837b 0x95e0c482c2845f))) (q (q (w 0x95a0f0c46d03c1 0x31040f74257852a 0x624479427783e6 0xac014824284ff) (w 0xb96195832e856f 0xbb6253841b0949 0xbc627b86110c59 0x186a184ccbd1b89)) (q (w 0x2ca41d5431987f6 0xcbe37288ca8647 0x150a19ec5b31181 0xd5e19d809b035e) (w 0xda61da879f0e79 0xdd61a882f90325 0x7ca1c0c38d1a01 0x6c402882130302))))) (q (q (q (q (w 0x17140d98e048303 0x303c32489088707 0xe4603c81210902 0x31a1edc1b903d5) (w 0x31e4818493080a 0x7aa1efc9630ff1 0x4400e43ef8302 0x2e2008c01b002e)) (q (w 0x195461440178122 0x6e474864d08ce 0x318a05cc35705c1 0x1fa0c2c1850be2) (w 0x7cc0f580330372 0x17142b5818907d2 0x10060c382c287ff 0x100e43985ad10f5))) (q (q (w 0x10160da807b03d1 0x1a242a3835f1999 0x10ac4f88368881b 0x12ec48e84b90cda) (w 0xd7e344854706be 0xbd40da8111127d 0x21bc004887086d3 0x104610b87dc881f)) (q (w 0x22e220ec18903d1 0x190c34c442b89ae 0x20c35c8bba88ab 0x35ec07340839806) (w 0xc5c0418c6b181e 0x303a073c2c9017e 0x144406d83170106 0x11ce12081a888af)))) (q (q (q (w 0x146c087866706bd 0x1a44268840305f2 0x125e2bf897286bf 0x2eec21b8b670aad) (w 0x141466580e10076 0xa1416480bf0a7a 0x39c4d98e248077 0xc5c0418331181e)) (q (w 0x231c5b288f705ca 0xb2405f803b1186 0x22c6dd82c08077 0xe941cf8f1d1e82) (w 0x46c53683c70736 0x14742bf80cb01a2 0x14142238973136a 0x2fc29e84e70ffe))) (q (q (w 0xae2041c2ff0592 0x230c46387f708ae 0x1a44268803b0106 0x141476489b48077) (w 0xec46088d10107 0xee3728cc106be 0xea035c06b1561 0x17dc5a7403b8dce)) (q (w 0x9ac68189bb0117 0x39e1b9825b04e6 0x92e15b824b14d9 0x13e428486b91e9d) (w 0x1fcc4178d9a8583 0x229422bc8ad06bf 0xee37386e50076 0x38445b89b9092d)))))))) (q (q (q (q (q (q (q (w 0x22ec45a8c3f092f 0x22cc01d8cc10012 0x129e01d8cc10012 0x240708cd70679) (w 0xec253862313c2 0x99c08d892c894f 0x351c1fb84f1136a 0x147c381874b1a3e)) (q (w 0x2bc403a832300ce 0x11341e380251b16 0x220445484470946 0x962d983a1114a) (w 0x228c01286e51159 0x1b9c01d84a7114e 0x2e634480b8804b 0x103c1fbc4e70fe9))) (q (q (w 0x22cc45b88850172 0xec0618cc10012 0x2e2061c6e5004a 0x27434e44a79032) (w 0x111c251844d078e 0x10842e6444d8742 0xf9435b84a9089a 0x296c0d28a811652)) (q (w 0x16cc253886f01fa 0x229c45188a50742 0x1b0c06188a91102 0x9637380250076) (w 0x47a01dc0f31999 0x30e16480bf048e 0x1a9425282ed0a5d 0x3c00a8092848f)))) (q (q (q (w 0x159c4a240938032 0x265c015848485db 0x128e28280e1008a 0x1b02252cb010085) (w 0x11541cc44a78436 0x11561428ccb0d7e 0x13261538edb023d 0x90c17283310bb9)) (q (w 0x54c28544f19402 0x145e2b287f28a17 0x103a049c0931031 0x60c0f5440f9cee) (w 0x23f430a836704e6 0x3aac3358169074e 0x78c1ba87f11ada 0x176c1a882f9036e))) (q (q (w 0x5a601280930d86 0x2fc12584471c2d 0x92c02241838592 0x2fc01285810b72) (w 0xd640b485830592 0x78c335822c82d3 0xd9c02e839486cf 0xbe40db835105ce)) (q (w 0x78e1d381e30cd6 0xd9e0b48025081e 0xdd616480bf0945 0xdd45b28e8f1165) (w 0x942c0816906ce 0xd9e07082f282d3 0x5a637386e502d1 0x15ac1c5849510e5))))) (q (q (q (q (w 0x101c62482bc872b 0x19e42bb857b007a 0xbfc2b583a70312 0x1b940128169081f) (w 0x1dcc1c78bdc82d3 0x1256223877b0ed6 0x128e1588d1f12c1 0x5a428bc5171149)) (q (w 0x9b412c41698dce 0x18540d983610122 0x5a4207802484b3 0x5a62038c48804b) (w 0x348a012c6e50049 0x9b6100835d1c92 0x1d145a78f1104dd 0x25ca136c26d05ce))) (q (q (w 0x199c136435d8a3a 0x192423186ae84db 0x26c47ad85e90bce 0x38417982e51a6e) (w 0x2842dd8c3f06b6 0x5c04c42f38866 0x10341a6814b1cca 0x251c6e54017821e)) (q (w 0x14146908017029e 0x151c01286c3162e 0x10cc39a802505e6 0x12a00bcaeb004a) (w 0x12ec25c86650736 0x1a441ae84d10d0e 0x355407980250b76 0x12e5758017004a)))) (q (q (q (w 0x22d445b85050a89 0x10cc00b82c90096 0x1b9c1ac8583004a 0x12e12881c2802f) (w 0x1d5204cc4111685 0x1cfa0e1c32b0d4e 0x30fc7ae86f9090e 0x1b6c2ce848c85e7)) (q (w 0x12e425d86650cda 0x1a442688403021e 0x1b0c58b85470d0a 0x4644024017802e) (w 0x27540e9843d088a 0x25a44e1834704be 0x398c5a28f5d0392 0x30fc36185050386))) (q (q (w 0x5c69882850b76 0x3d43694017804a 0xd621aece4d1396 0x3cc3844017802e) (w 0x13447268d370a8e 0x1a4400b88c701ca 0x337a00bc6e7004a 0x2fc726835d15f2)) (q (w 0x10cc39a43598592 0x22ea1aec017004a 0x5c1ae836182d6 0xcfc0454017804a) (w 0x22e0cf82d91a16 0x22a1aec66f0425 0x272a01dc6870076 0x14144da408b833e)))))) (q (q (q (q (q (w 0x342c313830e8807 0x22c08a825f04c6 0x22e0cf81a11a6e 0x5c0a987e70fd9) (w 0x16ec045440d8806 0x103476481530a0a 0x1a1c00b80250806 0x2ff46bd408b8a8e)) (q (w 0x2ff431644039842 0x100c29884210c7e 0x2084268863d0322 0x126c04986c30d22) (w 0x19e42b580250b76 0x14145a284ed0aae 0x22e22380170116 0x207a206c7e710e5))) (q (q (w 0x2304206819f0342 0x942dd8687002e 0x134431e41a18116 0x15ac33c857d0322) (w 0x275c24285e5070e 0x6846e787f70a22 0x22c00b80930d22 0x86425984a68117)) (q (w 0x22a0d0c5bb04e2 0xaec008408b8a8e 0x1036434803c8433 0x1ac2045c6e70115) (w 0x286c3ff443d8526 0x22c01288c7088b 0x15340458dcc891b 0x2c7c5bf408b891a)))) (q (q (q (w 0x31443fa448d9706 0x10cc459886101e6 0x10cc045801710e2 0x221445983f7004a) (w 0x22c0128433116e 0x22c1b0808b094a 0x2eb44de4017804a 0x2cd2045c8a509a2)) (q (w 0x5c28b43618a12 0x10ce4c3812287ef 0x1a44045807901e6 0x9445688a51772) (w 0x872045c6c3002e 0x21e418181170e4a 0x22e373808a894f 0x111c673842f1a55))) (q (q (w 0x15a40ee86f2885f 0x5ec1c787690dfa 0x10bc4e581d104be 0xe8422384f700f2) (w 0x18c417841dd8746 0xe840ee85e71b66 0x1e44de871716f2 0x5c3f941dd888e)) (q (w 0xc9c09a87f285e3 0x4d64408235129a 0x32c17e81530179 0x10be30588f2817b) (w 0x56c09a809b1681 0x10bc0ba81cf04b6 0x6544ed87d3017a 0x182c4a082e901e6))))) (q (q (q (q (w 0x1a24148835110c2 0xfdc2dd80930d22 0x22b404588a3114a 0x5c01288a91102) (w 0x3d2c2348ad68127 0x2de40cb83b707f2 0x13dc31a889501d2 0x1e406989cb0e2e)) (q (w 0x3f41f28447158e 0x840e58c12817b 0x8607e80650246 0x94010815305e1) (w 0x228c45688811152 0x24c437808b114a 0x860128271002e 0xb6416b828b068d))) (q (q (w 0x1940e6843280cb 0x3f4010825f04c6 0x1b0c452809310de 0x228c01288ad1152) (w 0x12a00bc0170116 0x1e5c123402180ae 0x9637b89ef0d7e 0x1aea00bc6e7002d)) (q (w 0x21b2025c9331a22 0x1b9400b4057819a 0x24e1428e628117 0x3a635f82210d75) (w 0x1e7a09ac9ad0e7d 0x72e1cd83bd13a2 0x1ee03d807d0635 0x130203ec4b70ab9)))) (q (q (q (w 0x3c2a0e6cd8500b6 0x4947918b7b0396 0x11b434384790246 0x41c00e41cf8116) (w 0x3c00a801c848f 0xbd4200400f8032 0xb0200ac6f50522 0x187200cca0105ca)) (q (w 0x3c139826b06aa 0x3614029841c8583 0x13c20e4053876a 0x73602984c1039a) (w 0x9e4681845b040d 0x154027841d04b6 0x1a1c1d784c100b6 0xbfc660808b08da))) (q (q (w 0xd5c30781e4809f 0x280c43940558522 0x1fdc71e87c280b7 0x52c0ad805b12c6) (w 0x2a8c1da805d06aa 0x137a02eccc10736 0x13c418d84f50196 0x264083810d08aa)) (q (w 0x1fdc3fd81a5088e 0x258c1ef84991386 0x1304079863700b6 0x22c23686c300ba) (w 0x17634380bf1982 0x174086c5eb118d 0x24b400c89b480bb 0xf1c31a8119022e))))))) (q (q (q (q (q (q (w 0x13043b4839b0602 0x11e434380f30606 0x92c223808b08da 0x12540d387028033) (w 0x274c28484f907b2 0x2642788953019e 0x1b0c24c89c307ce 0x111c142808b08f2)) (q (w 0x641ef41a58496 0x330424d853d034a 0x258c3fb8413017e 0x1b9c086805d00b6) (w 0x1a1c13682ea8033 0xbe4087805d801e 0x95a00cc01906a2 0x25da086c67b01d6))) (q (q (w 0x18b40f485e50066 0x26c36d85f704a6 0x61c15e897b1116 0x1304083831b01da) (w 0x1a441608053039a 0x19ec660846d0d0e 0x3c1aa82ff0116 0x240c5c489988067)) (q (w 0x14e007867b0736 0x20d44bd86190135 0x41c18d80ed030e 0x13c44380530982) (w 0x11b434384470066 0x22c17f86e71982 0x1c2027c00f0032 0x61c3eb82bd00f6)))) (q (q (q (w 0xc6c21a844b01da 0x1a1c16081cd0066 0x22c17f86e708da 0x242c18d4033801e) (w 0x43401984eb110e 0x1b9c2368687009e 0xce045801905fe 0x3c17f868700a9)) (q (w 0x56c5158640809f 0x1f7c20b853104f2 0x5543ce8ecb00fa 0x231c1aa87ff02a6) (w 0x1b0c24d803311ae 0x13c05f82ff0dce 0x6600c808b0cf6 0x2c3c4b482090305))) (q (q (w 0x18b42fb8da68067 0xb6c23e857a809f 0xc8420583a707da 0x198c356880f074e) (w 0x65424f40538ca6 0x3cc24c89c3067e 0x1a1c30983ad0982 0x99a02ac08b08da)) (q (w 0xe643a480f9015a 0x18cc11c8099014e 0x13c36d85e90bee 0xcfc22382850d86) (w 0x1a1c029804f8066 0x160402a808b0a7a 0x2fc02d85eb0032 0x1560de887280a7))))) (q (q (q (q (w 0x258c781405380a6 0x18f2029c0531cee 0x130c007808b0316 0x14e04580530032) (w 0x320c1d8829902e5 0x6dc34386f50982 0x1f61d583c480e3 0x7a2038c18b00e1)) (q (w 0x1c20c1c25b00c2 0x14c00c846d06a2 0x1c6429840538116 0x15741b084d50b86) (w 0x26a038c44712c2 0x55c07387c304b2 0x49c29e8071029e 0x2fc361849b088e))) (q (q (w 0x326c1aa805305fe 0x1a1c045846d0032 0x26c1b94071801e 0xbfc13c815b04b2) (w 0x3c8a073c00f06aa 0x1f5c03a81510896 0x11b434380710fee 0x6402980e70116)) (q (w 0x231c0aa87fe80e3 0x6407380710fbe 0x3b400a407180a6 0xda43f8893f02e6) (w 0x5633d81b705ea 0x14dc78b82bb018d 0x19ec23686870986 0x6e468d40c7801e)))) (q (q (q (w 0x1ab440a82950b3e 0x15ac650857b07da 0x1c42d5818b0312 0x14c33d8015018e) (w 0x11b434386c30032 0x270a00ac6e50116 0x305c527401995f2 0x3240d9835c80a7)) (q (w 0x1c60078d430ad6 0x31e0fb865b1b65 0xe3a0aac6770979 0x1bcc353876910ca) (w 0x270c0678347033a 0x130407981210932 0x1e44de8e950736 0x1b0c223824b13aa))) (q (q (w 0x14f423684790d0e 0x5404585bf0126 0x1542f5805b017e 0x26f41cd829a8127) (w 0x61e5258b7e82e7 0x5ca0d2c56b07c5 0x54045809308da 0x2fa40f641738bd6)) (q (w 0x18a421a83870ace 0xdbc1b88c6d05ba 0x130402e839b1546 0x540f8846d0d0e) (w 0xd4404586770d22 0x230403b87d7021e 0x5446385bb0d0e 0x69202ec09302e6)))))) (q (q (q (q (q (w 0xb741c387f70666 0x11b434384c10736 0x1740b980150116 0x1763728093021e) (w 0x12ac049c3e7068d 0x3cc083820d003e 0x111c09387ec82e7 0xd1a0d3c87b034b)) (q (w 0x1a6c1f38b431692 0x4845ba802909ea 0xe1c26080f31062 0x29b409384f70736) (w 0x1a1c3618447137a 0x1e4045867b08da 0x2bfc43541b3802a 0x72c07a81cf05ba))) (q (q (w 0x15c459c8da51706 0x22c23684790d0e 0x6cc768801500f2 0x16fc05f853d034e) (w 0xd720d3c05d002a 0xfb4008856b08de 0x52c1a68aa30122 0x19ec23686870982)) (q (w 0x1b940d34011801e 0x1b944ad81e48123 0x22c04882910c16 0x3a7c16e409180ba) (w 0x2bfc22081cb0606 0x11e434385710246 0x1e4439888908da 0x22c2df86e5118e)))) (q (q (q (w 0x69e04887f7002a 0x97c03280f30021 0x29a46a786ad042a 0x1b0c460803b033e) (w 0x1e40ad83551186 0x1b9446380770fae 0x1a1c00a88730b7e 0xee048808b00ba)) (q (w 0xe1c5ba84e90021 0x51c1cd890305ba 0x56c1aa867b0982 0x1b9446380770fae) (w 0x5402e803b1936 0x1a1c045846d0122 0x72442e4011801e 0x2d2c09886c102e6))) (q (q (w 0x33406b813b0272 0x326c00880f30242 0x231c3fb81a70076 0x21cc2df80790dca) (w 0x22c23686870d86 0x24444488c3002a 0x482008c05d0fce 0xb7403c8387037e)) (q (w 0xe6c3a080f3002a 0x22c34380111e2e 0x37a445840118a8e 0xeac51e8a6e802b) (w 0x8e0118bb70e52 0x156c21b83bf026d 0x1761a781928077 0x8c63280450141))))) (q (q (q (q (w 0x147425c8da30736 0x3cc2d18c3f0936 0x384092806f05de 0x8c770803a8047) (w 0x303c21b855c8047 0x168c01188df002a 0x1344092806f00ce 0x153400886911a1e)) (q (w 0x22c44a187f2802b 0x121200ac011002a 0x8e61f8f5d0702 0xf2c1a085f90065) (w 0x19b40db8c008077 0x174347810f05ce 0x1fb417c834f0a36 0x1534348815309a2))) (q (q (w 0x86c011405d802a 0x23dc50b8505062e 0x261c02e82851a1e 0x2040f54015802a) (w 0xbe413d803905be 0x3fc4b940398ad6 0x1f2a02ec6a3088e 0x268c4d4805d01ca)) (q (w 0xf6202ec5050386 0x97c73040658e46 0xe3c44140818c02 0x1eb40bd865b0eda) (w 0x7dc6d9898f16c2 0x24627c85090d46 0x40a072cc691119 0xacc42b40ff9212)))) (q (q (q (w 0x3be08380ee826f 0x12c20adc3a70aed 0x13d40b9c00f0916 0x4de06081368327) (w 0x124a0d3c12910f9 0xe4c72c41b383ce 0x6fe0ab8c8a8373 0x379a0e5c82f1149)) (q (w 0xf1a0e5c1cb105e 0xc1420f41cd8b5e 0x79628288ac839f 0xff20f3c33104c9) (w 0x72a0f6c3c700ea 0xe9421841938326 0xac1c741cb873e 0x8363458c9a840f))) (q (q (w 0xe3c10380dd0551 0x64c50488c884a7 0x344c4878a668327 0x124c0d9829f0972) (w 0x11b42a684f51896 0x200428888af0986 0x22bc33b800f0326 0x1d7a0d9c8010a22)) (q (w 0x22bc27a85330a6a 0x64c40081b30a22 0x7464380aa8367 0xb7c3f885a1075a) (w 0x1a3c2b581b7045a 0x8b61c682cc8157 0x6ca055c3a70155 0x26d40c9c1930dda))))))))) (q (q (q (q (q (q (q (q (w 0x232440088e302a6 0x95e37288e68367 0x6cc40088c91286 0xcac198873e8367) (w 0x196a132caf904b3 0x121435d84630712 0x28040d3426d8902 0x20040d9833301b2)) (q (w 0x22bc6908800834f 0x2d344fa41a7834e 0xcac726831701ea 0x2cc20d9c0e1096a) (w 0x2a8c14d866d0042 0x84e00782128043 0x26a14dc00f0695 0x3c616409b801e))) (q (q (w 0xace0078902853f 0x632160c00f0a91 0x3c111418d801e 0xb360078a0c8447) (w 0xfca016c00f0059 0x3c0d142db801e 0xb7e00783848347 0x35205cc00f0171)) (q (w 0x3c1f740d5801e 0xbc6007835685df 0x3982007c00f0301 0x840a541818bf2) (w 0x121c41089248043 0xc6e1958d2e8607 0x28120c1c1950305 0x34343f643219d92)))) (q (q (q (w 0xcac1b98d2f069e 0x1cac0be82ab064e 0xf842908bb50bd2 0x2b042918b3b04f2) (w 0xc143fd87c30d46 0x26d40a7815302ae 0x111c19085af045a 0x2c0c980e50016)) (q (w 0x115c68789cf034e 0x1fda155c1a7098a 0x131415588a51862 0x200a155c1a7098e) (w 0x239445884470f8a 0x131c26282ab1196 0x366c3f942ab834e 0xa5c14f4305915a))) (q (q (w 0xa7e1a78bcd05f6 0x6cc25a8875064e 0x38400588cd0fb2 0xf84290831a8643) (w 0x1a8c5608b3b096a 0x38472183210b62 0x39426283051bf2 0x82072c00b088e)) (q (w 0xfc0e9434b821e 0x394222403f8336 0x303a072c4c5060a 0x27e20cdc1cd074a) (w 0x38403c819b073e 0x229400588c11186 0x2f420cdc4c7098a 0x38446188890936))))) (q (q (q (q (w 0x3bac24041cd914a 0x38421c8441039a 0x66c26288a51182 0x131c463800b1bf2) (w 0x365c01040e581ca 0x494079814f069e 0x23042fc80791c9a 0x230c44481b310e6)) (q (w 0x1e40c7402181c2 0x39446588b101c2 0x131c26281930556 0x38ac58740e5834e) (w 0x1b84072418f81ea 0x1b0c23a40e5834e 0xd3c08781ba8337 0x69c34081ce8367))) (q (q (w 0x26fc60e41bb81ca 0x325c07741cd8d02 0x32c0aa85570a3a 0x1e40e680f30242) (w 0x3c6c0e640ef888e 0xc8446a41cd80f2 0xe7c4de41cf8016 0x5dc2318b450606)) (q (w 0x384240864d0552 0x390c1bb81cf0b62 0x111c18280e1090a 0x992077c0ef0dc2) (w 0x28046868d550caa 0xbec0d941cf850a 0x2c46881cf10f6 0x6ce52588d7112e)))) (q (q (q (w 0x6cc132c6e111c9 0xc9c14f887a8367 0x55c25a87df039e 0x38437088e516fe) (w 0x225c46b81b3115a 0x6ec00580ef11a2 0x3be07281a70326 0xdfa0d9c12910f5)) (q (w 0x206c0f089f10b32 0x32c4087833f183a 0x231c46581bd10e6 0x73e340800b1182) (w 0x3940e786ed034d 0x2292072c1a701de 0x2c46388cb0042 0x6ec07781930dda))) (q (q (w 0x3bc0cd80e5034e 0x860d386eb034e 0x3960f581c503e5 0x3be460812910e9) (w 0x44c144820700f9 0x144c3bd876b12be 0x80430b82de8327 0x1a340db8e590b42)) (q (w 0x10ea0cdc56b074e 0x22f40cd88d30a7e 0xbe447188e70042 0x2ae20d3c1c110fa) (w 0x5ec08941bb81b2 0xf64089c1bb1886 0x20040ddc5010a26 0x22f447188e7084a)))))) (q (q (q (q (q (w 0x69c44d88db0042 0x7d40188856834f 0x284c08981588063 0x280417283448227) (w 0x28544768c2901ba 0x4820e0c7530ec2 0x69c35f41c58942 0x69e71388e70d46)) (q (w 0x14a44768a1511dd 0xeac1d183c6839f 0x23fc1ec80cf1df2 0x111c2a889671a3e) (w 0x1b9c46441e181fa 0x3be44b383d883eb 0x80607e8a010202 0xcc407e82851c59))) (q (q (w 0x69c50481f4853f 0x69c1718800834f 0x15ac33b815a834f 0x69a155c5e502b7) (w 0x232216fc8c90dde 0xb1c12b43038dde 0x69c400850d02a6 0x69e16f8021117a)) (q (w 0x22f4163ca831001 0xbe40db81ea85bf 0xc8632b8aa6860b 0x30221a2c2730425) (w 0x9cc2fa434d870e 0x200a1aac1f30aee 0xd5e3ff87f91596 0xd7645f89430fe9)))) (q (q (q (w 0x841ae8bb306ad 0xd7429281a70016 0x260447243618042 0x841ae835706c2) (w 0x10ea1b0c1a70016 0x54c1b042fb85f6 0x2c010835d06ae 0xbec439435d834e)) (q (w 0x22cc3fb85af12c6 0xd7446388cb1182 0x1b840d3800b0042 0xa0c4af4021834e) (w 0x8437681a685f7 0x17e47868cb08043 0x19f418d8a0086bb 0x16bc29185210a4e))) (q (q (w 0x2b043518d0d088e 0x2cec3b583008637 0x148c2908bb70396 0xc6c56084470b5e) (w 0xc6e52288b08603 0x860d386eb0041 0x2c20d3c6ed1165 0x1b9c43f40b18a4a)) (q (w 0xd6621803486c3 0x33621b7c2410b21 0x200c1ef8d89074e 0xdc633b895302ea) (w 0xdc21bbc3430bb9 0xec1bb437192c6 0xa3a01dc0330496 0x8e431a428f82a6))))) (q (q (q (q (w 0x15ac2bb80990bca 0x2542238033074e 0x3c0447288d511be 0x1f9474740998042) (w 0x220c3be8ee48473 0x1eec00182b70c9e 0x108c278803b0f02 0x8e429e873f03fe)) (q (w 0xaa43518225160e 0x258c23c8f03050a 0x134216403b8042 0x2be41d582d706ef) (w 0x14f439f876b0df2 0x3c0c1bfc2c9017e 0x89401d80dd019e 0x258c58386a30656))) (q (q (w 0x8414286770132 0x6201dc1bd08f2 0xb2405f873f0422 0xee01d83708033) (w 0x5411c83751145 0xc6c45f40998042 0xec01080150132 0x147423183128133)) (q (w 0x8b416084830882 0x86c022801f056e 0x262c47b8a171166 0x2d9446088c30b72) (w 0x26446388a51196 0x134416480bf050a 0xee01086910076 0x12640958af90e25)))) (q (q (q (w 0x2b9c1a083150a42 0x9c16480bf0d56 0xa9c06780d912a6 0x2fc1804099850a) (w 0x364147412b8592 0x2ed20dec2c9017e 0x4ac3ff421188fe 0x16cc29e81bd08f2)) (q (w 0x125c451412b8042 0x216c09580151176 0x4ae01082c9017e 0x340a0dec28514c1) (w 0x842d989c91366 0x1bfc1948802851f 0x10445a18209161e 0x111c125828f037a))) (q (q (w 0xb2405f812b11ca 0x4ae01085b30a7a 0x33c5f1821f1c71 0xa144a982a7004e) (w 0x6f616480bf0042 0x1ae4617857f04a5 0x2b0431781590ece 0x2fc06189630d46)) (q (w 0x1cfc3b581bd0592 0x17e41e587430e42 0x8414285b3047e 0xb2405f873f0b2a) (w 0x16cc66e8285047e 0x82601085f90796 0x6f410482171ccd 0x230c2fc823f0796))))))) (q (q (q (q (q (q (w 0xa1409588c71196 0xee010803b0b66 0x4841e380470205 0xa2451283ab0a4a) (w 0x842238c6f054e 0x99c6a3412b8e1a 0xeac6d28a6d02ae 0x1b443bb812b019e)) (q (w 0x1bf44778747126a 0x31bc39f87430846 0x3394235412b8042 0x5f439285690c9e) (w 0xa9c01380cf037b 0x1aac14388f5054a 0x1b2a013c4470256 0x70210fc5ff0a4e))) (q (q (w 0x14946ca8cab0a12 0x4ac355821f004e 0x9e223802118de 0x111c01386a30539) (w 0x1fe412487ec804f 0x22d40cd8870843f 0xab406c821e8493 0x9c36a85f71d16)) (q (w 0xac5364027888e 0x11c1e3425380de 0x5345ee404780ce 0x23bc3b989351a72) (w 0x17fc351832b04b2 0x9c2088c6f0c02 0x23ba0a6c021088e 0x132c3518af5053a)))) (q (q (q (w 0x111c0138411029a 0x53608785c8804f 0x9e01d8027139d 0x2ae0cd82f90155) (w 0x9a0cdccc11cee 0x8401d819b0a7a 0x2fbc28e8f22804f 0x21fc05588d48337)) (q (w 0xf1a013c0270076 0x4aa147c3a500ce 0x17e436a81ab10aa 0x842d98447051e) (w 0x132c4778cb08257 0x17e40d586d50256 0x273c01085b3088e 0x842d98b250a7a))) (q (q (w 0xc062b288028257 0x9e01d80270256 0x9c01d80ab10e5 0x9ba095c0271182) (w 0xb9c28e81951dfe 0xd3c28d810f09fe 0x16e421d88b30bf2 0x4ac46382f90042)) (q (w 0xec01388731196 0xee04c8476804f 0xcac12c8359084d 0x92c35188650076) (w 0x1e42df8a6d0a7a 0xee01080270102 0x111c2df891712c1 0xee01d805a8257))))) (q (q (q (q (w 0x23bc043c08712dd 0x31dc4d288ed09f2 0x111c27b808114da 0x1a8c2df807910ca) (w 0xc4e01089bd118a 0xc4c29080871249 0x13dc02e8865118a 0x31dc01d82c90d46)) (q (w 0x29b422389bd0a7a 0x9c04080790b7e 0x1ffa01dc3010042 0x3b440c3405d8152) (w 0x50201dc0270076 0x140415a88ef04be 0x258c171870705ca 0x21942cd8c7701b2))) (q (q (w 0x842df80790d46 0x231c46187f70103 0x1bfc1bb81d0810f 0x1afc3a182a30eda) (w 0x8463b85bf090e 0x97c0a08a78830f 0x3841728dae8283 0x1a8c0a080810b36)) (q (w 0xad601085bf00f2 0x72c688841918d9 0x384067818709aa 0x1e463b8edf16fe) (w 0x232a189c6a30042 0x9e013803b010e 0x13c1c386531d69 0x21c429886850c7e)))) (q (q (q (w 0x4400b86c3116a 0xac42dc853d18de 0x13e427a89610a3a 0x78201dc021136a) (w 0x25841588c6f0b72 0x16c01089b509f2 0x16e429e84cf0076 0x8401380110d22)) (q (w 0x159400887f48077 0x332c049404f8042 0x16e4142803301fa 0x16c0108487088e) (w 0x16e429e86c30aa2 0x9c01d804f0042 0x31bc14f82008067 0x844d284f90a12))) (q (q (w 0x1b0c027803300b6 0x8401385b90a7a 0xee00881e28067 0x842b280270ff2) (w 0x154424e40338066 0x8cc08085a70d6e 0x374067823d19ee 0x3a3c07e8ca705ae)) (q (w 0xcc2f5404f850a 0x11dc0c7837e8067 0xa1401085bf0a7a 0xb944148486810f) (w 0x275412580868127 0x111c01084f70b7e 0x21c0ee8870810f 0x842df853d18ee)))))) (q (q (q (q (q (w 0xb240ee87f4810f 0x29b41c38093010e 0x133c00b84790d86 0x31dc34880270022) (w 0x16fc29e854b00f2 0x152c3ff80210066 0x46435b40338066 0x147c191844d0946)) (q (w 0x31bc2238d8b078e 0x1ffc1d080210b66 0x9c008856513be 0x8401985b30a7a) (w 0xc08186368067 0x188420484ae810f 0x4061428e8f01fa 0xee439803b0041))) (q (q (w 0x4445988890202 0x301a081c8c10042 0x12a421c844108ce 0x8f411983c713ba) (w 0x329c067811b1386 0x842dc8e8f01fa 0x231c36181030076 0x4445988891186)) (q (w 0xcc4608021004e 0x40e77381588077 0x63e1ce843918d9 0x1fdc0ddc1bb05c5) (w 0xec0c788891186 0x231c01380111166 0xf6201dc0210066 0x1adc6018467197a)))) (q (q (q (w 0x23fc01b89dd1df2 0x842dc862101fa 0xccc26441dd8742 0xbe41a887f701b2) (w 0x222446181dd10e6 0x8446380111166 0x119c2cd830883bb 0x277447d86b71806)) (q (w 0x16e407e8ca7006e 0x2b6201bc3a10042 0x786141864d122a 0x1adc1e386250d79) (w 0xa9c08a811b1502 0xbe45a0832703c2 0x30cc3eb869104f2 0xdc43985b90742))) (q (q (w 0x230c44480111166 0x7740a78021118e 0x46e01980270076 0x1fdc17185010325) (w 0xec1d0811b031e 0x230c44488b30b72 0x5c23c8033118e 0x9e01080270022)) (q (w 0xb02019c68b1791 0xe6c60e403b8a72 0x3641998da28237 0x89442c801883bb) (w 0x1a8c2cd86211236 0x78e29c83b283c3 0x80611a861f043d 0x78410fc1290fd9))))) (q (q (q (q (w 0x8d60ee880303ba 0x223211ec0ab10fd 0x8d611a80bf0156 0x1c8415b806b02b1) (w 0xb9418b87430032 0x89458389630b72 0x36b2125c0210d46 0x33dc188804d00c6)) (q (w 0x33c08a89c305aa 0x1a8c112824b01ba 0x844b182850b72 0x15344b1880300c7) (w 0x2d4c44889108497 0x267c11d88ef154e 0xb8c17285e70a02 0xa7e35180d90e0e))) (q (q (w 0x1474619839b1e2d 0x23bc39088ed02b2 0xc262dc854d0e86 0xe1c0538c2f02d9) (w 0xa7c10083090126 0x842dc86a30b36 0x92c07782bb0066 0x130c236854d046a)) (q (w 0x24c0a6887e8127 0x8d42a6824b01de 0xc5c19880188127 0x1bd40dc40199402) (w 0x62c2b583a70506 0x227c34781b708b2 0x24e04980bf111a 0x22fc44281e10491)))) (q (q (q (w 0x18c12440ef8126 0x24c07788bf110a 0x5343f640938a9a 0x7840ee80ef8ff2) (w 0x53601380931922 0x49403780450479 0x53446a88b101c2 0x53601380931922)) (q (w 0x11c4628e2505e5 0x112c619822d053a 0xb94351859b0b72 0x3ba023c02101c2) (w 0x324403185b9053e 0x24c01086a30b36 0x3be013854d029a 0x30840ac843900c9))) (q (q (w 0x11415b806b045a 0x208469080ab10fe 0x53407788d51162 0x24c64885b90a9a) (w 0x24c0218021004e 0xb72022c021004e 0x124c1c386510236 0x1fe2032c46d0922)) (q (w 0x10a403285190432 0x343c032c4c308da 0x48c06580d901e6 0x1ae03c802116fe) (w 0xc32049c2e50269 0x270c16a8675033a 0x195404980cf022a 0x166c10f8093850a)))))))) (q (q (q (q (q (q (w 0x31dc35180810282 0x114013806b00f2 0x21fa077c0210b72 0x9c077898d0252) (w 0x31dc02382b481df 0x2043f940478042 0x456013854d008e 0x14540e882a10855)) (q (w 0x1be43c9842d009a 0x1cfc3a1876b0f02 0x1e40108c770b72 0x21942cd8187019e) (w 0x33c01085b900f2 0x34c41ac88f6809b 0xa0208dc0e105ca 0x345c4b585970512))) (q (q (w 0x12421c8c0f0e1e 0x9c44e5817b19ce 0x16e403b8daf04be 0x79c690882118ee) (w 0x46c01080e105ca 0x2354458872d0d16 0x153403580ef022a 0x1ae0228079004e)) (q (w 0x1ac45f80810fe9 0x71c1334045808a 0x31fc3cc83730e9a 0xc9c12d852d067e) (w 0x2a9c57a82c90896 0x2cdc59e8b030e0e 0xf5c2eb80a111be 0x17541ea81f903f6)))) (q (q (q (w 0x9c2a68691008a 0x10b2022c0210b72 0x1de37f806b874a 0x23bc0d583bd17c1) (w 0x16e417281250412 0x84351859b1962 0x106404283c681df 0x1d9c56089110396)) (q (w 0x842dc85f90d46 0x48a08ac0cf01c2 0x2f841d283bd0e1e 0x2d6c19588ef0356) (w 0x3740678209022a 0x2b0465885b901de 0x3be01086a30b36 0x1c2c043c08702f9))) (q (q (w 0xaa438e871b0e4e 0x112c32583a502b2 0xa7c0d585e317c2 0x166c658820911de) (w 0xb942dc80ef0d46 0xe94081411b8042 0x23bc0d58be10896 0x33c08a8b5b0656)) (q (w 0x82408d829f01ba 0x2b04351859b01de 0x842dc8b251962 0x227c0ee880281df) (w 0x9ba081c54d01de 0x52c17382eb1546 0x2c5c34782f9021e 0x53c2c0898d10fe))))) (q (q (q (q (w 0x3bc45f81030a72 0x3be02280270a9a 0x61a081c2e511dd 0x374067811509aa) (w 0x1d9c18980470206 0x2042fc859b0282 0x32c456083eb0d46 0x8403c8c770b72)) (q (w 0x14e41a5887e808f 0x53c2c0898d162e 0x11c45f89cd16fe 0x114013854d01de) (w 0x237c38387fa808b 0x9a022c0450baa 0x11602280478dce 0x2063998e890df1))) (q (q (w 0x7040c983ab0389 0x179c1448d110ef6 0x244a48d89054e 0x3be01084250b72) (w 0x73c07783330ff1 0x153446a888d1016 0x12a081ce8f05ca 0x30cc14e88651a5e)) (q (w 0x842dc844b00ea 0x9ac1a2404b8d46 0xd3c1748373052e 0x1a340db810f85f2) (w 0xccc02587ed1b96 0x202c0e780ef064e 0x16e4004854d084a 0xba2025c02105ca)))) (q (q (q (w 0xbe41a7810f0ba6 0x3be34681b702be 0x2ac05f411590fe 0x3a3c08181150096) (w 0x57c193810e8097 0x21dc59e868d036e 0x12e747804b119a 0x337c0ac81df1395)) (q (w 0x31dc2dc81bb0e7e 0x2ae38f8021031e 0x237c5a287070a29 0x40e2ea83cf07ae) (w 0x3dc04087910156 0x79c56388630242 0x12c63b807916fe 0xb942dc80090a9a))) (q (q (w 0x31c401b404b8042 0x841d08c6501fa 0x202c5f088ee806f 0x361a055c2e51962) (w 0x192c2cd8baf113e 0xb8c28985010c8e 0xb94055880312be 0x842dc83a118ca)) (q (w 0x9c2a6804b006e 0x18c0804037808a 0x1dec41583c48097 0x3ec42c406392de) (w 0x1a8c2cd8ea9039e 0x2443280628157 0x31f207dc0210b72 0x21643bd873f0bce)))))) (q (q (q (w 0x166c2dc80670756 0x2ac07d80210d46 0x12e21286a30096 0x1a8414387890855) (w 0x240c380fb009a 0x109406780d901ba 0x1e443281410b36 0x12c01085b90d46)) (q (w 0x23e2025c0cf01ba 0x16e4025804d9d32 0x200c06c87fb0042 0xdc06c80270a9a) (w 0x21407d404b808a 0x1a8c2128f5108fe 0xe8463285b90012 0x13402588030042))) (w 0xdc06e80d9019e 0x11c01085b9008a 0x1160ad8874806f 0x23c9e5054d)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,7896161296495799861303),(4,66527433515093),(5,2040039),(6,136901613223976),(7,574460400068223072287630721064),(8,17114521721),(9,3911101588683534802985),(10,7933054781343073214504),(11,140203840405625),(12,2150187975286545047490790844170244),(13,2150190462048136699010205729857577),(14,9798992004),(16,983093),(17,227806658857729833640933883910),(18,20937288272741639358922694704666558468),(19,16107962421),(22,936860885363859508),(24,614086269606641737561583583334),(25,135804115271734),(26,257517825407304008006115590148),(27,16107053109),(28,72846340961481332712849448),(29,1040455223477985412),(30,9003056067342853505173),(31,4685941425711475925000),(32,68009973514619386877108279),(33,1013427578130604118),(34,71334482489983820557107240),(35,59377654865940),(38,57180443664405),(39,2555846084179626434408431040765992),(41,14942159967518860746758),(42,123157516910645),(43,119989097627480888594112533),(44,4685950429615350317108),(45,123157516566581),(46,4868092778220517979787099405475881),(47,140203907670151),(49,144297005364055403700624823658506560274436),(50,4564074539419353143206726731112476),(52,69825968332808),(53,97926828775469236382392324),(54,1013427578130645113),(56,631423777976546842380941557800),(57,5387052824449145184308),(59,8215178106060255165714967904190468),(61,1080944184649654312),(62,14647183207374101430290),(64,65965048913984947249303806623428444166),(65,1035890043548082261),(67,5923151924922028044014901367447558),(68,1044929682556952708),(69,17114497145),(71,7674633752568625463336),(72,21103766320481996523392907477118263337),(73,21103644531928236430664834516502454280),(74,139649050722388),(75,105180494342099559932067868),(76,4685909876875389755445),(77,12685000756),(78,8187912261),(80,7181353014),(81,69822255308792517060386856),(82,136901412257846),(83,14499618252636354347048),(84,314473343895676561434767335453),(86,6509740049),(88,4685936918815998140438),(89,262472003489934794403223273493),(91,614075690251206363318582181928),(92,140200013889576),(93,4685981958111478079510),(94,10323037394719438246505842513195676563342172168220),(95,1491011),(96,132506655056079),(97,1787959292192882708),(98,1121518367436087502),(99,33853243714465441417486389),(100,132506654711860),(105,47832447131655),(106,465521071963660290350790377494),(113,70125704383946569150660660),(114,574473698252265859756737200168),(115,1148544908303695912),(116,8188035117),(117,117107988783156),(118,117107988668468),(119,8523409172578842247188),(120,17281667803799735216184017826338717704),(127,688326097714452092432729432082),(129,12840077848437515255861),(133,100615448461398),(134,959367885565100072),(137,1012721998336620029775318425616),(142,83015275544584),(147,6510215197),(149,609131486839388890210349948960),(151,986406527840714899),(152,62128581353501),(153,172882219891435472751641926915897166323753),(155,74962293187201911955824760),(158,2576138398512259912545276376047660),(159,468412297619251205),(160,38387896287282397079478280),(162,314470623812604963561839018039),(164,609131789255712054971575115808),(170,972895731307413637),(173,1062976519947976744),(174,1013423728363749521),(177,101167352037511),(178,508963389251969065),(179,262462028929455148593148297223),(180,131957301747901),(181,66526292647977),(183,16711139430),(184,959370085729984564),(185,136903963369685),(190,1315075283132653572),(191,7584096285),(192,4685981958111477760041),(193,6789140436404723310601),(194,1085494518084902952),(195,1360489752121768294710974998848508875977588740),(196,11073388584),(197,127007888285736),(198,12819292212),(199,544997683157917737),(200,11074052148),(205,4990005140187646527237740166258696),(208,1349348909755088033699736876273626505053093892),(209,135252212367412),(210,100063142223926),(211,136903559741526),(212,262460819745340580137078677510),(214,10847144912193109417990),(215,100617059360808),(216,96218475716648),(217,8855450583508538228790),(218,100616522227752),(219,127005875298344),(222,1360484308434705698642897835295268796627042308),(223,6509723665),(225,53332018683957),(228,2150098843603716459575852614696964),(229,262474421489111940856354873365),(230,616559429491437847419851972628),(231,38387305892383501461143596),(234,4990062091780815244786372289306632),(235,58829375463477),(236,76775866442615785679896731),(237,136355549806719),(241,1108009217821417622),(242,1080980466318450781),(243,29140078370836),(244,6789194543930004275240),(245,8560118009300832780328),(246,2292184664061653044447978908401704),(247,8560118003803140194344),(248,1117024664621465641),(249,8560118009300698333224),(250,140204376522848),(255,1806001728584532012),(257,46731190476808),(259,1459212463857246245),(262,1040453574143393927),(263,571973097071222792),(264,1002769819127108958464948879426),(265,12483674284),(270,88255421988844984502124548),(273,12819341489),(274,572024226576769071),(276,152464114761132892238154662332372349370384),(277,75263565330303307421196391),(278,57180309553157),(279,69521425955105634350530710),(280,9372062951427111821353),(281,1764745442952505436583216841670674),(283,69825901289551),(284,38387158345452509347618856),(285,38387564236884622717763642),(287,4685941425712012869679),(289,30240126828564),(290,1044959371517657128),(291,118207634522244),(294,16711622708),(295,1085495067840979108),(297,508963939007373317),(298,1571790908461334574),(299,136355616112760),(300,1783483730649063470),(304,1008906931979452512),(306,136905304817776),(308,33853833920188962826453008),(309,11879702568),(310,302091222903165755108545101844),(312,66523675041828),(313,11879686184),(314,131951059804241),(315,574473698252265853157117050920),(316,11879456808),(317,16174686248),(318,132503030603816),(319,828762946682650664),(327,57181517512711),(328,12282388532),(329,12550823988),(330,12013690932),(333,1564844),(341,1040448622917689384),(343,4132561611055247695909),(344,6510190624),(345,959376132037197876),(347,37936842579973),(348,5704744989),(349,8523409190731657134287),(350,846777896022474804),(351,9002857885867223318580),(352,1040453574210543748),(353,9002839868169239298100),(354,9002857882567748780084),(355,136347495620693),(358,100616455241780),(365,968374536742551604),(366,66525151658025),(367,136353804124245),(368,103366374359080),(370,3959857172),(374,1099005863433969763),(375,574460400068223070638363279400),(376,1107989424463314984),(378,101717106917416),(379,136901614297140),(380,12416639016),(381,12012920861),(382,671110017394835484),(383,12415565864),(384,139646433239093),(385,136355616063584),(386,8560329682332280979496),(387,2576165635309482371116057733120055),(391,3984911079677370925084),(392,14905541226988338339893),(395,3691151367),(396,4132561616001506328620),(398,67076383744045),(399,72544109484058575287402548),(400,2576143349063638862448632185503790),(401,1787985682753929225),(402,21103786607839733001307657628203565102),(407,132506184564832),(412,12685107252),(413,12684992564),(414,1035951067718557792),(419,4649056922773817245740),(420,9076626847213796294806),(421,69521425950588290358050857),(422,135805256630341),(426,4949502224635900950780379804008488),(427,9372026979805368606748),(429,954863183070994486),(430,38387564205356126589993015),(431,116555816640596),(432,123707272970294),(435,59380138156085),(436,968374534258720808),(439,4095645615356193062959),(445,16175145000),(449,9076883578784056729640),(453,15503646772),(455,1459212463857246212),(456,262474724200254255721521422356),(458,609138438975003870553164144692),(467,15638257704),(468,495453140528324615),(469,218257487446025),(473,9076811516241478590614),(476,2576128492272046993798201084141572),(477,123159530176599),(480,9150233644884560773190),(485,69826370822199),(492,15053020595190753755202),(493,70126220762169645412180008),(494,4686022491058282971183),(496,572024229798355023),(498,53332421566486),(500,1085491768163991592),(501,314468810350093051878288302121),(502,119861063303365),(511,72846303856302559712411688),(513,1099002564898938965),(514,55617340003327623834951720),(516,1769950940997263366),(518,604184864691069487791777947700),(519,1080990918389432360),(522,468430991934496847),(524,8523489359),(529,1842030525603495980),(530,69826572378191),(533,53882311630898),(534,11953958580309222031364),(541,55617339782623201795563607),(542,74357940935341591244529716),(550,2474733778134753894142790549037122),(551,544997684231725141),(552,136904231075936),(553,279806489213159386885031886854),(558,572018181410316326),(569,274854727395639739822861770758),(570,16711139424),(575,69825968316486),(579,6174498869),(580,314465183056012789434508877878),(582,14942245541960638341152),(583,16712015912),(584,990910679573102740),(594,1013427578130604117),(595,257511477476758796391613128725),(597,279806488807195892779107663876),(598,17614360195764928077464281604348329988),(604,999917878962077846),(607,15906611327),(614,5704925189),(620,101167016550452),(621,2150173130585244568318257590927387),(624,69825498636335),(626,9371981886633818906665),(627,3911146639523953696797),(631,33854018585813373099032620),(632,32038563600351852882984964),(633,963840146494201942),(635,62127776047145),(637,10323037385189039406528903849940698339921562222596),(641,1823994134915096582),(645,62128917159965),(653,118209849516210),(657,4685981958661636489293),(669,1044952223887433780),(670,131948576833633),(671,136354877808745),(688,571990141984759834),(690,6509994013),(694,1143983582168752220),(696,609133602644441471966393999392),(697,122609976647877),(703,2454451368531065294199149744898068),(723,2617507847),(738,132506789404712),(739,9150684000998402629649),(742,20937612838342158098752097203698122770),(743,7342272572326658105385),(751,21103786615273720540303786547010330679),(752,4649047937567345532983),(762,131957301805228),(766,59379735519302),(771,13503521126143398363182),(772,13503584177088541343790),(773,12416639028),(781,4132561606655657492524),(784,3691249671),(791,38387564232380474408632386),(795,3556950021),(796,62128581615676),(797,1017930626928771181),(811,277332120254960645426268094510),(812,67076719624269),(813,33853944744784538091667500),(828,2007092),(831,4685941398223551012872),(841,1143983581094649897),(842,999903580948406414),(848,8214690355266556165292224770646037),(858,9076811514592278274183),(859,67625804152854),(866,122106193763040056035655730),(875,53332153065504),(889,1751936540138848260),(892,1787965337157812228),(894,1751958533056086060),(895,1823994134176776196),(896,3318039),(898,2150145892579612871030002589990932),(907,57179973910569),(912,3318049),(913,3350817),(916,3252517),(924,3350823),(925,1769972931565568044),(927,1783483730447679532),(928,1148541614467752086),(929,1819512527466643500),(935,14352044320389790793794),(936,14499618272979467206722),(938,67076719550524),(939,9371959417022582866041),(947,549501284328996941),(950,3318085),(954,3318087),(955,14942340130748496445506),(956,14647120165776485146642),(957,14610298737421724516418),(958,14757823148216879308818),(959,15052948535398095282194),(960,26643054691),(961,46730720731144),(963,26374619235),(964,27112816739),(965,3219805),(967,3285359),(973,3318111),(974,6510329885),(988,1117016417009041436),(992,855785096552194183),(994,53332018855965),(998,4706091024053079385222146354610231),(1011,14429904948),(1013,490925348289355796),(1022,9076798001593164652694),(1029,69822545502228),(1030,954846144130785364),(1032,1121499673590276148),(1035,1121500773101920308),(1040,7583998029),(1041,110621398517234025747955790),(1047,14227873885),(1052,38387305905878357156151340),(1055,2150098844208105591415721020260358),(1061,47832446869511),(1069,572023680042459191),(1071,1112490274037334068),(1072,140200014692404),(1073,47831507435527),(1074,549501283926122504),(1075,828760197904244788),(1076,1022420481855488052),(1091,15034196175),(1093,1022418281489924148),(1095,314470623664994976676175855620),(1097,1117010913141375028),(1100,544997684566949905),(1102,1116972980930379896),(1109,1842018981268070406),(1122,8523472967),(1127,6107603004),(1134,7181320242),(1142,8523595838),(1143,3910993502292410744876),(1146,46733271195701),(1149,56631157776406),(1152,572024230469492798),(1155,50583374045204),(1156,468430992672219143),(1159,136350247354464),(1160,262472306053458114634320543810),(1161,1112492474402897972),(1167,1144037459110567977),(1168,2150175607069896729350564233797636),(1170,262470492037476332793191841836),(1171,9150665990447714500640),(1172,959370087072161844),(1173,727940178934492589958258294790),(1174,29140346839060),(1176,9113736524086650372148),(1178,69825498669118),(1180,30239321391111),(1182,136901412503606),(1185,69825498357789),(1188,8523579452),(1191,136903425769556),(1193,32989040255012),(1197,959367887646138420),(1200,62128917299232),(1201,3691421725),(1205,32039670540121858879045636),(1206,1085494518084829293),(1207,262470492258846274375257702404),(1212,4685936918815998140457),(1216,62128916791325),(1217,8560329651541592694839),(1218,123709420339286),(1220,1099005867595432045),(1222,139646432895029),(1223,1639371843255623733),(1226,9003056067339631935580),(1231,314468810054886610900305330238),(1232,1144032512986611838),(1233,8523710556),(1235,122105344938054601393897476),(1237,69822679752751),(1241,468430989786751023),(1242,62128917282848),(1244,963836846952595541),(1246,62128917102633),(1249,30240126844950),(1250,9002839860471583375411),(1251,72542264363739312596639814),(1253,62125628530726),(1259,59379802611732),(1264,140202094755926),(1268,100061262823445),(1273,100062068129825),(1274,46732935602212),(1276,57179973926953),(1278,55617339782627599774916695),(1280,32989040254996),(1283,56630687858729),(1290,8523595823),(1292,131948912222229),(1293,53332018536477),(1294,9076811514592278274246),(1295,9150598491986426708088),(1297,4685981958111276490793),(1305,53332153114677),(1306,100061397295158),(1307,74357940935341041152909458),(1308,1143983580759367762),(1309,855787295642878097),(1317,131948911960085),(1318,572019281996038231),(1321,468430988847120391),(1324,1044959372659425413),(1325,47833453879334),(1327,4464607518426269147177),(1332,56628540153892),(1334,508963939007627272),(1335,3557064723),(1337,4685981958108659130390),(1338,67075914039325),(1340,572024230469156911),(1344,4058752127208035762198),(1345,5839167517),(1347,46734747344916),(1349,572024230469492830),(1354,9150553435095270719608),(1355,7248535643),(1356,5704925213),(1359,314470321470415540720478142508),(1363,8523726942),(1369,8781505959783715618961),(1370,7248248891),(1372,2751643668),(1374,1116993323036344440),(1375,9076843046387410083975),(1376,69826572509278),(1377,1035927977974374454),(1379,47832447131668),(1381,572019281996030039),(1388,56630687973398),(1389,495453140528324646),(1395,69825297080375),(1402,8523726910),(1404,1787965339640979460),(1407,22542136090629),(1408,123703179010133),(1411,69822679785517),(1412,279253416822448149),(1414,172882219891450331054649270457350421430318),(1415,4161200147),(1418,572010485097168925),(1419,12818825270),(1421,463918594536169494),(1423,1824004582758588422),(1427,1117015317564457080),(1428,6912925715),(1430,314468808837270880602240155676),(1435,62129588469840),(1436,2751725590),(1438,876604),(1442,876636),(1445,6174498845),(1448,1117010915222388856),(1449,69827176046639),(1450,468425493705162760),(1452,2576143350271125651360332959236112),(1453,6376087612),(1456,3959857188),(1457,572019282062991408),(1461,571987392802971689),(1462,96114288681857373186736174),(1464,8523702366),(1466,9003002018100078477460),(1467,572024229395554336),(1468,468427693399597064),(1471,2751725588),(1472,57181114761233),(1474,140203907670214),(1478,999917878962077719),(1479,1842018981268348960),(1481,572024229395554366),(1484,73752740119740881854677140),(1495,495453140528414807),(1496,47832446959624),(1498,122408425186410819356295234),(1499,119688342092277903713206338),(1501,54432000286740),(1504,9076798001593969721415),(1510,136903627563186),(1512,2150173131189781296628164591108116),(1514,69821203193877),(1518,98531291680774055686422596),(1520,468430990793498671),(1521,17614360195764928077450771906454241284),(1536,74357424381469331744276614),(1537,62129319985231),(1539,311992929976338370547801489474),(1540,135805256892580),(1541,32039965665502442018947101),(1542,14647174208971610841094),(1543,3911124121526621863942),(1562,67075914219597),(1563,53332421566496),(1564,52232909922324),(1565,2662693),(1566,5839020087),(1572,131957301805245),(1579,9076798002144061571207),(1580,4685887360526050508828),(1584,67074706038837),(1585,1085497268072259748),(1586,66527634972742),(1589,279807395243378250361749012486),(1590,66525822763049),(1592,5839020054),(1595,8120721449),(1598,4686022496006420889647),(1609,47832447131680),(1610,436896996301971476),(1613,9076838537839242788999),(1614,8523251547150365376678),(1619,47832917008437),(1624,69826572509246),(1625,2576128490155799620174094440783916),(1630,549501283926122566),(1632,131956831363177),(1633,20272877106370138091793196425368715270),(1636,1080990362929848399),(1639,136347495604245),(1640,572010484829167638),(1641,69826371133527),(1643,53332153114644),(1646,495453140528062471),(1648,544994385696464934),(1652,999917878961823879),(1653,999917878961578119),(1661,14905212431228647825414),(1667,262470492037476332790507159556),(1668,4058752127205888016406),(1672,2150173130585465956269840052797468),(1675,14610298739071461736514),(1676,4686022496006420889679),(1679,119687567288493311217205314),(1680,5704687645),(1692,69825498636350),(1697,140203907670182),(1702,463904850171043881),(1703,4464575966839121977352),(1711,1099010816069132484),(1727,57177826205732),(1732,8523710524),(1744,17614360195764928077464284904494039061),(1748,876629),(1753,7248240693),(1761,8523210791),(1762,17614218290707897049534109230584750124),(1765,10804756496),(1766,17113677920),(1767,123151745458197),(1769,139646433140757),(1775,727940178971584252433408524311),(1782,418881500093194260),(1788,131956831232041),(1789,468421095188398085),(1790,572010484829167648),(1792,1008854150991282196),(1796,9150337241971252297848),(1810,262471398990104467996261335084),(1838,9150620954450769625110),(1847,1144014920800567422),(1851,1080963974248079414),(1861,508963937866588197),(1863,3763527634444456624148),(1864,8560329651540653170743),(1866,62127776235561),(1870,468418346275315733),(1876,69825095983126),(1883,1946337297),(1886,56630687752230),(1887,56630687752233),(1892,126450683093025),(1893,53331481591837),(1896,131948912320545),(1898,572019281996005463),(1906,110621398472192531379150926),(1910,88859885128365020432220200),(1911,2150158273491163044391432034189341),(1916,1842008535035191302),(1926,33249297426088228964261943),(1932,1639371844329447468),(1950,123314344747336098625716290),(1960,69825901322327)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613987 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e59b844b0fb5 0x37401ac1170069 0x2ae106801c810b 0x34844b181b31159) (w 0x24e5b5809281f7 0x23bc47684ef15e9 0x3ee07d87fe8203 0x21ea087c037004e)) (q (w 0x3be4688e8f01de 0x2740ac84430785 0x22ec52580ee822b 0x3be0138037021e) (w 0x3be424387af131d 0x4e56380d30026 0x14ac250847f0ef5 0x45e39f81cf142a))) (q (q (w 0x45c08dc6e711c9 0x79c09080f70102 0x1e42df886305ca 0x225c46b80210026) (w 0xa840cc8cc28103 0x14ac13881d30546 0x842df8a1516a6 0x3de35180cf00f2)) (q (w 0x263c1fd86a10f59 0x1e40c381011b66 0x1a8c06780dd0026 0x842df867f01ee) (w 0x292c04040f780f2 0x9c08788bb01de 0x3ec45d4081806e 0x2bd2077c037004e)))) (q (q (q (w 0x202c54f892517c2 0x16cc11b8f5108fe 0x3ee01082e50742 0x1dec06e832300c5) (w 0x8dc7a8847f01f6 0x8459483a10b66 0x3bc580811b01f7 0xdc46b8897004e)) (q (w 0x66a013c0210102 0x228a01bc1570892 0x5601088a5002a 0x22d2040c6ef004d) (w 0x22fa077c8d50022 0x4443f410f93c2 0x171401c411790e2 0x18dc4474039836e))) (q (q (w 0x181c290813c8253 0x1a8c1588b771046 0x33c2aa81bc826b 0x28044a9894901ba) (w 0x4f658382850d46 0x1de43be83d31dc9 0xc06780188297 0x7fc3c0864f0296)) (q (w 0x4d409e832b04b2 0x2c1c14280a70f62 0x30a001c6a3044a 0x18843d887b30812) (w 0x1a8c1128b07026a 0x258c3fd80028033 0xc5c011400388f2 0x5407089f50a0a))))) (q (q (q (q (w 0x1fdc58380bf0006 0x16c013862312c6 0x1fe401c87f48007 0xe445940159286) (w 0x9c00180151182 0x5604980188007 0x19fc63b88cd10ea 0x6601085bf00f2)) (q (w 0x1e433f8c770029 0x15c200ac0210b7e 0x14742a8854f08be 0x2d145b888dd0d16) (w 0x16fc1428015116e 0x188c00c805b0042 0x5602a8003004e 0x1a8c5a98dc303a5))) (q (q (w 0x121c0e180908033 0x6433f8c770202 0x8e01085bf00f2 0x5d42f28c631149) (w 0xcac5b08db311ea 0x1e400c867f0202 0x8c46080210b7e 0x9c16480238c46)) (q (w 0xc00a82c90142 0x19c08a40038102 0x8cc2958dc50e42 0x4a418886ff0b4e) (w 0x3740678ea91386 0x3f465382251186 0x8e44b18e8f160e 0x9c311805b0d46)))) (q (q (q (w 0x40200ac0bf0006 0x5202ac80b05ca 0x28a00ac0270dde 0xbe43fb87f90a4a) (w 0x6dc17d8c9c8123 0xbe427088c10fee 0x334c4614093869e 0x36404840a38bae)) (q (w 0xb24311809300aa 0x5401380030146 0x8a00ac0270dde 0x31dc31180a30026) (w 0x1e5408140238042 0x34c0098ac71df2 0x842df800918ee 0x31dc07b80548027))) (q (q (w 0x16fc03c80190012 0x15636180210026 0x175c081825515e9 0x1534009805503fa) (w 0x1e400480190046 0x8436180150b7e 0xe01386230006 0x4e3728039117d)) (q (w 0x45a00ac075006d 0x43c0088013131a 0x1a4a009c0210c46 0x188c00cc10f0022) (w 0x232a009c0210026 0x43c00880130102 0xc07780270c46 0x4446540138042)))))) (q (q (q (q (q (w 0x25418240239166 0x23540278a3310fe 0x232a01bc8df113e 0x9ec01b80398dde) (w 0x9a01bc8d50b8a 0x9c01b804f8dca 0x247a01bc0130006 0x13e01b8003009e)) (q (w 0x11a02ac6e311a9 0x200c06c833312da 0x1b9c0108757012a 0xc013804f00aa) (w 0xdc2df80090936 0x262001c0130042 0xa146d040138656 0xdc31b84f0806f))) (q (q (w 0x8fc58386a318c2 0x13e01082850b66 0x10fc2aa861b1345 0x2be408c82b70792) (w 0x1cfc01b80c3009e 0x2c1c14285b3047e 0x8400986a318c2 0x3be41b3877e8027)) (q (w 0x1544168811f019e 0x75c57a8cdd0b1e 0x175c2ec8b4516e2 0x16cc00985d507ae) (w 0x4e01086a318c2 0x268c55385850855 0x110c3bb861b152e 0xadc1e283c9073e)))) (q (q (q (w 0x30c57c811902b2 0x1d0c39f804f0e42 0xa142d9823f05ca 0x1a8c6308963160e) (w 0x180c26d404f8042 0x121c1e5856107f6 0x38401b832b1b66 0x318400988c3009e)) (q (w 0xa1411f8b0712c6 0x4e35180210b66 0x2ed421f828f010d 0x23bc380872911da) (w 0x2842d987430e7e 0xde010880b05ca 0x1c041d580ff0241 0x192c1ee87430e7e))) (q (q (w 0x842d98a6f0552 0xbe402d404f8142 0xcfc153832706e6 0x18141ee8af50c96) (w 0x16cc6e5804f006e 0x188c009827b0d46 0xb940df8565004e 0xde01080031016)) (q (w 0xdf42c883dd0351 0x202c01b8379000e 0x1a8c01085b305ca 0x188c00180130142) (w 0xe941084037804e 0x1d0c47786ff11da 0x27474e404f8b66 0x72a02ac43f0562))))) (q (q (q (q (w 0x2bd45538be10a42 0x16cc35180550c0a 0x13e4063405b8042 0x25bc03e4075890e) (w 0xc7427c81cb0ef6 0x33c06e80e107c2 0x842d986a300aa 0x28402d8075009e)) (q (w 0x15406780dd07c2 0x1fbc01085b30d46 0xc0098565006e 0x1fda01bc0270c46) (w 0x21cc17c851b05f6 0x188c00980371166 0x9c37780270006 0x8400883008027))) (q (q (w 0x188c08780110072 0x4e01380130042 0x200a01bc76d00ed 0x4446f40398022) (w 0xe43fa404f916e 0x15600480fa8073 0x841d08c650b66 0x1db4033842c80b7)) (q (w 0x19e392872b0de6 0x164456c804908e5 0xaa4325864d175e 0xe8463285b302fa) (w 0x86c25640498042 0x3f41218a010c6e 0xb941d08c651652 0x11cc2c840758042)))) (q (q (q (w 0xaa4198864b175e 0x1bc1e2802b055a 0xe8463285b30002 0x11a000c02105ca) (w 0x19c02483310fd6 0xe8417280750002 0x8459485b30012 0x10841b785cc8003)) (q (w 0x2b64540864908ce 0x2ca41d085b311f6 0x37401a80478042 0xe84311805b0002) (w 0x601085b30012 0x6a43dd880b0c11 0x377c17282410e72 0x31c40268baf0b22))) (q (q (w 0xf44003837d187a 0x4c1d08c650002 0xc2d980270c46 0x33841f540018042) (w 0x2bd2003c021033e 0x9a447781d30b16 0x1c05082e503ce 0x16cc03c803f18ee)) (q (w 0x35fa009c021037e 0x20e2024c177125a 0x4c636855305ca 0x1c050804916fe) (w 0x16cc03c803f18ee 0x192c48440138042 0x2a5a026c83f054e 0x180c29683cd0c36))))))) (q (q (q (q (q (q (w 0x23bc36786cd0f36 0x13419586a30e86 0x1c050803f0026 0x12403c812118ee) (w 0xd1a009c0210b66 0x846a68d4f1366 0x188c0098018809b 0x14e41a540198042)) (q (w 0x232c0268117162e 0x43c00882e50032 0x2dfc0a780790b02 0x4c02785b30092) (w 0xc01380210c46 0x1df432740138002 0x16cc01b87428033 0x38403c802118ee))) (q (q (w 0x1aa01bc0cf01ba 0x1eac3d686f30eda 0x188c01b8487131e 0xfc06780dd01c2) (w 0x31dc00380a100f2 0x2db201bc0210b66 0x1d74323842d0b16 0x3be420482a50ede)) (q (w 0x35fc52981d1042e 0x38401b81f702ee 0xfc63b800701ba 0x1e01085b300f2) (w 0x8400380d90071 0x400180270026 0x16cc63b8054800f 0x4e01083a118ca)))) (q (q (q (w 0x186c391825d0225 0xabc3d78d7f05ca 0x31dc31185fd1e32 0x1241f880210012) (w 0x6c5bf8553180e 0x31b420a8a0707e2 0x4c1d08c650b66 0x11c042802118ee)) (q (w 0x1c1d080090026 0xc2d9800118ee 0x601386230042 0x1a3c08482990691) (w 0x22ec00888e48007 0x4e2738802800f 0x3cf200dc08b1161 0x119405a40218a12))) (q (q (w 0x84c000843c804f 0x3041c183e907da 0x19e4345856b0192 0x11c43e640378002) (w 0x19e41bd818b00e2 0x402f8b850d0a 0x48c0148034808f 0x1e45038b7f0742)) (q (w 0x24a455f801c806b 0x9142038c4906aa 0x15ac1d3815b0316 0xbfc0c486790d16) (w 0x3ac00e40498002 0xbd41b4827f12b6 0x288a026c0010522 0xb2405f8a730772))))) (q (q (q (q (w 0xe5c2b980aa80ab 0x150451b405b88da 0x68a02fc08d0286 0x41c5e040678d1e) (w 0xe1c2b9805b05ba 0x83202dc68b08da 0x48400e80f300be 0x11b406580eb01da)) (q (w 0x1fd202fc0010d16 0x552035c8850152 0x5d4534406f81da 0x65403081ee80e3) (w 0x271a03aca5b078e 0x1de2928ed50742 0x54c03b896111a1 0x1de361852506ae))) (q (q (w 0x1d62d7844700e9 0xc9c2f288690aed 0x20619f85ce80fb 0x15ea042c295025d) (w 0x19e41d3815b02d2 0x26a043c0010312 0x33a448981e904d6 0x2360008c5719d6)) (q (w 0x246000819114b1 0x5600a834d1701 0x24e14a80eb0585 0x7ac07281b1003a) (w 0xdec17f827b0a76 0x40c482c90cf2 0x160436186f10133 0x26601b8098814f)))) (q (q (q (w 0x29c04c804911a1 0x56c2f284f28133 0x29c04c88b3116a 0x5c204cc0010312) (w 0x49c00e8435005a 0x7ac07280390362 0x1f8c13e82ff0a76 0x11b40088037002a)) (q (w 0xdec12780230592 0x40c48099000e 0x22fa00ac099021e 0x16cc0778037008e) (w 0x5604c8007002a 0xb600a862303b5 0x26622381270071 0x5600a802d0046))) (q (q (w 0xb2405f80b10289 0x28ec1ff402d81fa 0x362417f827b064e 0x56c0c285e50536) (w 0xb4463885b1182 0x29e00081890146 0x2ec416b80cb1389 0x7cc0f58061032a)) (q (w 0x62433c837b04f6 0x2ae00082ff01fa 0x1b5c31080cd1a0d 0x54c64a80d70562) (w 0xf9405588d70ffe 0x5407e82c9017e 0xcf42f088c08163 0x2c446588c7008e)))))) (q (q (q (q (q (w 0x11e00a849b014e 0x2d14066884b09f5 0x142c64a80d70246 0xb2405f81530a1a) (w 0x1132053c00101fa 0x39c3fc83a10d6e 0x16e429e87c30de2 0x11e41f280a7015a)) (q (w 0x5407e82c9017e 0x2b600080470c46 0xe9c0ca8ebd1181 0x9e403d81f303d2) (w 0x4343fb8eb70fae 0x11c31180ad05fe 0x40c4801501fa 0x11e23f8228802b))) (q (q (w 0xecc25c82b310bd 0x1ba03dc0010986 0x41c00e806f8002 0x130c29c808d00f6) (w 0xbfc4c280ad88da 0x2c600080150312 0x2d600080d5057d 0x216c6c482ab11a1)) (q (w 0x2392060c0010312 0x2d419380c11b9a 0x1ffc75b87df02c2 0x2c407e80ab05fe) (w 0x542a681890cf2 0xbf424940ab8002 0x11b426184f5011a 0x11e43fa8c5905fe)))) (q (q (q (w 0xa4c10940b18002 0xdcc15f826b04e6 0x2d8c6e28b5b064e 0x1d240a7815104ce) (w 0x17a43a1873b00a6 0xcfc16480bf0c5e 0x1a8c3b383430682 0x30600082ff0b72)) (q (w 0xc9c0af82d10169 0x176459e804b0b1e 0x147405882ff0182 0x17e4560834319ba) (w 0x15340c486791962 0x1fd2058c0010b72 0x22d2061c7f90092 0x417f8189015a))) (q (q (w 0x31f468c8c0a815b 0x22dc2f289a31b12 0x30c056804902b6 0xb2405f86a30162) (w 0x40c485b90c46 0x2344d0807a815b 0x44261853900de 0x417f818908da)) (q (w 0x1ec37388be80f7 0x1fec183407b815a 0x2fc3fc83a71306 0x2b642d85b90592) (w 0x26a058c3a71305 0x9e405a83631566 0x43ec82ff02be 0x17dc22e81950162))))) (q (q (q (q (w 0x407e81890cf2 0x57c19380b48163 0xc1c59e804b05fe 0x216c0568eb70162) (w 0xb2405f86790b72 0x403d80fd0312 0x89c17f82ee8097 0x5c42fa831f040a)) (q (w 0x56c0438245080e 0x21e0c4856b074e 0x301a056c0010c46 0x1adc65e84670bf6) (w 0x2c6c56c8c651e1a 0xb2405f83a111f6 0x2352058c5b901fa 0x2b405880b58dce))) (q (q (w 0x1534055807b0096 0x1a5403f4015802a 0x3c1288b51164e 0x14ec0f9820b06a6) (w 0xbfc13d80e503d6 0xdec12780150592 0x238c00080370312 0x200201bc015001f)) (q (w 0x232401b8447024e 0x3c45e4037802a 0x2d443a0400f802a 0x2d44117404b91ce) (w 0x153419f890f0a72 0x1b9c4738cb100f7 0x3c311804911a6 0x22f401b84c300de)))) (q (q (q (w 0x4049400f802a 0x7cc70481ea806f 0xdc1bd827b0a76 0x433c818905fe) (w 0x54c286892700ff 0x24e00a88c91002 0xd74055c6e711cd 0x2c629f88d30742)) (q (w 0x238c0588001010d 0x54007809300fe 0x1a143068394801f 0x5600085c11196) (w 0x5600a86e31005 0x3a403fc3f50cb5 0x14340938b151346 0x62043c6a316ee))) (q (q (w 0x181c3d8878f0f0e 0x1a8c0348af511da 0x67c0cb80ef0033 0x2bc25382d1059e) (w 0xb2405f8b7f0246 0x24e00080790b7e 0xfc670821516b1 0x16fc0cf8a691a9e)) (q (w 0x30ec1c740b180f2 0x1c5c015809d043a 0x29a46a780b1013e 0x1a8c03c85bf033e) (w 0x24c3fc802b8002 0x230204fc03908f2 0x1bbc01140c38dde 0x54c0a880c30162)))))))) (q (q (q (q (q (q (q (w 0x27e23c8093013e 0x30e04a805b0af5 0xb3c6a18019021e 0x129c0ca819705a2) (w 0x19e45bf8123015e 0x16fc16480bf08f2 0x17042b5858100f2 0x2dd200cc001013e)) (q (w 0x16c02f8d5f097e 0x19e43e1805f8536 0x53c064856b00f2 0x31e3fa800102ae) (w 0x31e06386ef0fed 0x1e433c805f0fad 0x1bbc00080c90ad6 0x32637788b280bf))) (q (q (w 0x31c0a9815100be 0x44061405f829e 0x170400c805f021e 0x11e433c809f0ad6) (w 0xac04940198002 0x172015c00711a2 0x17646b82c9017e 0xee261806f0075)) (q (w 0x22ec015805d118e 0x6623c8019000e 0x14c5da80651181 0x2bd447680b30d8a) (w 0x67c16882cf119a 0x48c06580f3094e 0x2fc23c862116fe 0x1a8c43280690592)))) (q (q (q (w 0xae00085bb00f2 0x16ec534825300a9 0x2194311853d1d92 0xac2dd80790d46) (w 0xbb42c740558032 0x17e467081750c5e 0x2fc33c819f14d2 0x17600085bb0592)) (q (w 0x198414d836509b1 0x14e407983b3045e 0x130c3fc8bd50242 0xac0a780551182) (w 0x400c805d00f2 0x188c0f8805d116a 0x2eda015c00f0032 0x16462c8167181a))) (q (q (w 0x416480bf1292 0x84573842280ab 0x54c27b80550aa2 0x14f40958447137a) (w 0x1a431182c9017e 0x1e435188650282 0x189454b40558b76 0x175c28e89110ae2)) (q (w 0x129c1688af511da 0xb2405f8b7f0246 0x1e4351886500d2 0x1fda02fc0010b76) (w 0x4fc0d0403b8076 0x13d44d18b4b0c56 0xacc16e89f916ea 0x504260820d0736))))) (q (q (q (q (w 0x11b403c85bb0d46 0x268a032c0010d16 0x2c344e585010c4e 0x23b45538ae705a2) (w 0x230c02d80650a3a 0x48407980f503c6 0x15402f803b17aa 0x11e433c846d0d16)) (q (w 0x50403482c9017e 0x16ec03c86a310ca 0xee00085810032 0x3c202ac8b700d5) (w 0x137431386c500a6 0x2bd4476899f152e 0x2bc25382d1059e 0x2fc3108b7f0246))) (q (q (w 0x1e435188650592 0x1c5a029c0010b76 0x189431381a1027e 0x2d6c54b84d5065a) (w 0x2fc57a88ed133e 0x1a8c43281410592 0x16e00085bb00f2 0x5d41f6863b1345)) (q (w 0x2c340e884d30a02 0xcfc1a082d102ba 0x48407980f500b6 0x22cc02987f517aa) (w 0xec45b87d500aa 0x504432802b0ad6 0x2fc23c86a300d2 0x16ec2e380790592)))) (q (q (q (w 0x400780190cf2 0x111c09388028057 0x8bc04084b88077 0x58403789a10a72) (w 0x3bc01d80230986 0x16ec2e380110fc6 0xac00780190cf2 0x1bc4d040558002)) (q (w 0xec01184c303c6 0x6400880550d16 0x8a008c02b001e 0xac45f80990dce) (w 0x4600780190022 0x6607e820f1761 0xae2a680a30059 0xb6688809d16a9))) (q (q (w 0x196c1fa809d0e2d 0x16fc35189a301d2 0xec3fd802c8077 0x1e403480190056) (w 0xb2405f84790b7e 0xae07e8ea90d46 0xb62f385131345 0x34e4223853d0265)) (q (w 0x15631182c9017e 0x1c743c580970ea1 0x219400c805502b2 0x109403c85c70246) (w 0x1a8c754802b0b76 0xb2405f84790cf2 0x400880fd001e 0x1ffc37288028033)))))) (q (q (q (q (q (w 0x6403c812302a6 0xae00880fd001e 0x15646886e511a9 0x3afc02a80150ffd) (w 0x4ec09c8024802b 0xac00a80cd01ae 0x1e40698ac70246 0x3f400782c9017e)) (q (w 0xc3a00ac0190022 0x97c4b784f50bce 0x2f41c380290922 0x14f453684cf09ee) (w 0x15341f280a7088e 0x126c16480bf08f2 0x1e42dd862301fa 0x2b1c065818f1d7e))) (q (q (w 0x4400a87f70002 0x1b9c4014025801e 0x6600c80250053 0x2d2c39581c90439) (w 0x4ec2818b450262 0x48c00c80cd01ae 0x16ec03c80d3158e 0x2fc00880fd002a)) (q (w 0x46000800f0592 0x200200ac4a70249 0x2fc00a40198022 0x67c0a980790592) (w 0x1e409180010b6e 0x3c00c801582a6 0xacc042801c804b 0x15045a88c9b0982)))) (q (q (q (w 0x11b42e081370122 0x249c000868b0ad6 0x234c00c850d02a6 0x6600888bd004a) (w 0x1ec377890111c5 0x12c2c084c30d46 0x6446484c300de 0x2872012c011117a)) (q (w 0xc424986b50566 0x234c34582bb143e 0x6446484c3004a 0x4433c88bd08da) (w 0x3a4418140198002 0x6475f88d30b82 0x4412b8011001e 0xae3158716804b))) (q (q (w 0xc60078c930031 0x1bcc3b48639071d 0x33406b813b0272 0x3a544fc83a3158e) (w 0x16f416480bf08f2 0x35c75480628097 0x12c2208ac7019a 0xb2405f84790062)) (q (w 0x1e42de842511b6 0x2004007802511c6 0x3e008801901fa 0x239c018815303e9) (w 0x3e0088801001e 0x1ce432b85b31dd9 0x1384051802109f2 0x334c32c85590dae))))) (q (q (q (q (w 0x46351854d0a4a 0x14340a989b5010d 0x21cc05f81170fda 0x25840084019801e) (w 0x1b9443f40118a4a 0x54c4da801110f6 0x2fc00c87ed0a1a 0xea008c00f10e6)) (q (w 0x1e403480590a42 0x2ce2010c0010b7e 0x1e7421f8aff1242 0x2de43f6812702a6) (w 0x4400c85bf00f2 0x3c43b80bf10e6 0x66377887a8023 0x74545851d0119))) (q (q (w 0xbfc024803710ea 0x62433c80190c46 0x130c037846d0d46 0x3c08b801110e2) (w 0x14400e40258002 0xc60f981eb0a76 0xdec17f827b006e 0xee00081890cf2)) (q (w 0x2f841d48cfb15b5 0xe8465885f90eee 0xb405688751ea2 0x2fc01d887b084a) (w 0xee1b087ed10ee 0x1cc17f827b07b5 0x21fc6c4832702e2 0x1140c586e30bca)))) (q (q (q (w 0x16ac2d98e771586 0x3c0c480250076 0x23ba012c0010022 0x24442f485011696) (w 0x32c42fc8a8b0c5e 0x48201dc02d0d46 0xcc0f180f3041e 0x1bbc43d81410076)) (q (w 0x1fb42df807900d2 0x2fc08b88710d46 0x442a6800f10ee 0x5440234033804a) (w 0x1a401a83a11ea2 0x159c4c4403580f2 0x29340f883870c5e 0x19e42c08a070bf2))) (q (q (w 0x15c5bf40458002 0x272c103802a808f 0x2f5443181ad1256 0x1da41968ab5008e) (w 0x1d3c3bd8b0d0e6e 0x504016818f0eee 0x23ba015c0790d46 0x14044768b4b01d2)) (q (w 0x504022802b0a52 0x21dc05f84790d46 0x1bbc43d80790a9a 0xcc00787ed0022) (w 0x440078361004a 0x1f02008c0250b7e 0xbd40f581ef0446 0x58a012c001036a))))))) (q (q (q (q (q (q (w 0x19e401b801d036a 0x62414882f512b6 0x44400e402d8002 0x136416d800312b6) (w 0xa443fa80038c16 0x19c08740338002 0x54c59c802101e6 0x860008c770a1a)) (q (w 0xe00082910005 0x12631180210192 0xea010c17f0041 0x1b9c45f8069007e) (w 0xc45a88bb1166 0x31dc01980490042 0xb41c580a100f2 0xe000800f0022))) (q (q (w 0x864a483191b11 0x182c37289fd1005 0xce00087f90ffe 0x11c7658b451a3d) (w 0x31dc286879d02a6 0x1fe40b280328077 0xe2c01680030076 0x1ffa019c0010022)) (q (w 0xcba01dc7f70dde 0x230446188c7006a 0x11e41c5803b18ee 0x12637780478002) (w 0x234446b80350235 0x11e401d80470092 0xd60008c770716 0x1fec3fb80450051)))) (q (q (q (w 0x188c63b838b0ff2 0x98443040298002 0x182c022895b1196 0x31dc14888c11186) (w 0xe2c01980350c46 0x40018011005a 0x2d2c09881ce8077 0x10ec466802b0a02)) (q (w 0xd40148c770c16 0xc23c838b0066 0x4008800f005a 0x39bc60481a28053) (w 0x281c1c386e7012a 0x182c4ad80b50002 0x188c0f8803b0052 0x11e40018033006a))) (q (q (w 0x4401682910716 0x4401685bf0002 0xdec13d80308007 0x433c8189006e) (w 0x2dc11184048023 0x16ac1bd88e30782 0x22f444e83a1004a 0x134170803712b6)) (q (w 0xa4433c818905ea 0x3c43e838b11a6 0x2a52012c0010006 0x182c26c834912b6) (w 0x21f414888bd0d1e 0xa6000800f0006 0xf8461b82b11ddd 0x238a015c6a302a6))))) (q (q (q (q (w 0xac46486ef0876 0x942db889b11b6 0x20041c588d30052 0x3c001887d0c16) (w 0x2af443040258002 0x182c4ad802511ce 0xc007887d0522 0x91c60040038002)) (q (w 0x1bac001400f8456 0xdac19c82ee804b 0x3434f89130053 0xa4071402d8002) (w 0xdc29d801d005a 0x19e40c4800d091e 0x1ffa016c0010006 0x1a04236800f002a))) (q (q (w 0xc262806f0016 0x5400788c6802b 0x1314037868108da 0x522007c0030016) (w 0x3c46888c11d92 0x1314005868108da 0x3e00186ed0006 0x32c37081cd11c9)) (q (w 0x221c06284e31732 0x1314236854d02e6 0x400786790006 0xc63768002802b) (w 0x3c018801508a1 0x3e001802d004a 0x21ec05289f30291 0x11b42628681001e)))) (q (q (q (w 0x3e01680250006 0x1fd40a985030249 0x6041d282630e86 0xd0403c88b7137a) (w 0x1a8c2fc86cd0686 0x22ec37088bf034e 0x21c4001800b116a 0x2fc012802d001e)) (q (w 0x1dc03a8264801f 0x94007800b0742 0xc0c4848f001a 0x1dc0b740158002) (w 0x3c001800b002a 0x1b842724015804a 0x3c001800b12f2 0x3b244c04015802a))) (q (q (w 0x9400a88d10ff2 0x3a00ac0030016 0x2302012c02d1d7e 0x2c00a80250dda) (w 0xac3f640158006 0x2fc00886dd10fe 0x934005887510ee 0x400a800f0006)) (q (w 0x21ec565893c8023 0x2c43a800f0022 0x540528003002a 0x205c00e400f8006) (w 0x1a0c0c681a3020a 0xc17b829112b6 0xa2001c001001e 0x1f44d1400f8002)))))) (q (q (q (q (q (w 0xdec17f882f1292 0x22c45886790312 0x20ba008c0010006 0x148403f40158006) (w 0x965bb85590aba 0x22c445480a90fe5 0x4600880030116 0x30d4242864d1611)) (q (w 0x24d45c9865b07f2 0x3a44d18b2d004a 0x2d1427386a30eaa 0x5405f80110c46) (w 0x237c00940158002 0x22c05f8011002a 0x27cc01240118006 0x1a8c4a489a30442))) (q (q (w 0x21fc31180bf06b6 0x4600180110116 0xc045854d0de1 0x21a44ca40118022) (w 0x303a009c0010cf2 0x47460040159156 0x19a42b5806100a2 0x26540f981eb1262)) (q (w 0x6241bd827b05fe 0x2dfc00080030cf2 0x37f445e84d10d46 0x54c28388e30a9a) (w 0x200400188af199e 0x4447182570022 0x111c3e28800804b 0x4400188af004a)))) (q (q (q (w 0x9620682bc8023 0x42014c3270025 0x224047402b8dd6 0x9dc017843504ea) (w 0x3c1b6888b0aba 0x4c4ca833b0136 0x62424782650d46 0x22b4282800b0cf2)) (q (w 0x44015824d0006 0x28645bf400f8002 0xac00188ad001e 0x92007c02b1da2) (w 0x123c00080030cf2 0x360008189001a 0x2522009c00306bd 0xc0068327105e))) (q (q (w 0x1414370856c804b 0x440078013004a 0x18b429085de804b 0x111c1f08ac10a46) (w 0x1a8c36686a30bf2 0x2c6fc85f90a7a 0x4c00580830c46 0x2c7c06f89a68057)) (q (w 0x26f41cf83a50722 0x14f40008079033e 0x37e40098003105e 0xac0b786230016) (w 0x3c00880bf004a 0x440d2800e8023 0x46000860a801f 0xa52009c0010589))))) (q (q (q (q (w 0x419b40258002 0xb600086788057 0x642017c0010521 0x440840318002) (w 0xd6000809a8067 0x21a201bc00110cd 0x4449403b8002 0x1260008816808f)) (q (w 0x632025c0011659 0x41c5404d8002 0x1560008c5880a3 0xbda02bc0010fcd) (w 0x416640598002 0x186000818880bf 0x68a031c00105fd 0x405c40658002))) (q (q (w 0x1ae00082e080cf 0xbc2037c00104fd 0x420740738002 0x600084a680eb) (w 0x1afa03bcded0901 0x18c3fb85110052 0xc452806106f6 0xd0402580208053)) (q (w 0xa2c00087048043 0x1ee16982d90c9a 0x373c28880e904d9 0x1e42df80690fee) (w 0x1a8c45280bf0052 0xc04588cb118e 0x1bac4634029801e 0xa600780291192)))) (q (q (q (w 0xe7c37f83ab1bf5 0x1f671287430e7e 0x22f403fca830f71 0x2bd42eb899e8103) (w 0x21637780288107 0xfc10a802100f5 0x29a410180691a9e 0x33842da80b100f2)) (q (w 0x143c5e84021833e 0x181c3dd80151156 0x1ea00ac19d032e 0x74c0e889ab042a) (w 0x1a457a88ed002a 0x5657a85d700f2 0x1974330803d0025 0x163203dc003005a))) (q (q (w 0x303c5dd88c51992 0x1ffc50c8511062e 0x235c03a88d11982 0x1bb44718003115a) (w 0x13f44888320810f 0x36c13640898a1e 0xd0c044805501d2 0x842df8069002a)) (q (w 0x238c351808700f2 0xa400780bf0dda 0xc04288ad11ae 0x1bb447140158936) (w 0xa424d8015000e 0x2a0c3ff4007810a 0x1c45d8003115a 0x644394007810a))))))))) (q (q (q (q (q (q (q (w 0x2442003c00f000e 0x30e420d864900ee 0x17e45118a5f0b1e 0x67c53980010b76) (w 0x337406087f6802b 0x23042fc8cb11516 0x188c01685b900ea 0x1c35188c30006)) (q (w 0x1fda00cc00f00c2 0x2324006832714ea 0xc00788a50032 0xc4160400d8d46) (w 0x1b3c4cf851d0806 0xc45280bf005a 0x15ac351849b1186 0x24e46354019801e))) (q (q (w 0x373c010c51113ae 0x641a083250fee 0x1e4410814100d2 0x16ec00a88c109a2) (w 0x126c46180bf0d22 0x1a8c001800f114a 0x2f8a006c00d000e 0x4c43268465071a)) (q (w 0x662888a99090a 0xd041a187f71b9e 0x2c46085f90d9a 0x2fc351800d1192) (w 0x230c00188a5000e 0xeec459400d801e 0x36001800d001e 0x1543c68b5b0a29)))) (q (q (q (w 0x17a406086fd0096 0xb4454862f19ba 0xf2c030800f017e 0x17e43518767154e) (w 0x1c0018cb10686 0x3d414680268053 0x15fc00c807d025a 0x1d0c66e8b1f1872)) (q (w 0x18bc2f481ff0e2a 0xd0c2fc8aa70796 0x2fc0148da91962 0x6600386231982) (w 0x233c20183270075 0x23344cf4027805a 0xcd444c81588053 0xc9410b8723171e))) (q (q (w 0x17fc11d8cb307b2 0x7b2018c3430682 0x2a9c48888c50832 0xa41a083430062) (w 0x23340318821004e 0xc6608019114e 0x1c311800f017e 0x2a1a00cc0610936)) (q (w 0x2f42014c51108a6 0x121432483891806 0x20046678511150e 0x126c00780bf1582) (w 0xc457800711b6 0x6400686ed11a6 0x1c311800300ea 0xe6c5c682d68033))))) (q (q (q (q (w 0x14e42c785930c96 0x5642464031898e 0x97c3a1403b8e42 0xb3c091404b84c6) (w 0x1c7c35481590c9e 0x110437c896b0ef6 0x65c3a18e8b02f2 0x2d8c13889cb033a)) (q (w 0x16ec01d80790096 0x1f607a878280ef 0x16ec0cf8ce10029 0x23b42ff8bd0802b) (w 0x174453408595ea 0x188c34881f10006 0x1b14167800080bb 0x13f426e803b0956))) (q (q (w 0x214041805b01be 0x20842dd8af511da 0x1da000c07900fa 0x8202dc03b0f12) (w 0x86192805b01b6 0x1f403480010682 0x5403c88cd0282 0xb42e3805d1042)) (q (w 0x1a8c24d800f017e 0x6400385bb0d22 0x189431381d48003 0x23b404185f7152e) (w 0x16ec351886515ea 0x193c16581d2802b 0x1c7439087870096 0x50402a815909ae)))) (q (q (q (w 0x12e1a086a30b76 0x1dd4315820717b9 0x1d0c4e581d10eda 0x48435d813105a2) (w 0x2c340258bd50a02 0x219403480150682 0x171c03c80530282 0x2fc001802d1152)) (q (w 0x1a44351849b001e 0x15ac2c080190b76 0x12e00380010d16 0x1a8c0a088210041) (w 0x16ec03c806900fa 0xec3ac802a8043 0x7e45a28b3d0a22 0x1e400a83410042))) (q (q (w 0x15ac345804b0b8e 0x1a442dd80010b02 0x126c00780bf005a 0x22ba000c0070032) (w 0x1bb446940158dda 0x4c03d87fc8043 0x15dc01e84071892 0x159c1cd80710af6)) (q (w 0x34242c7859301e6 0x16f43118003005a 0x7c429c819f000e 0x401085f90c46) (w 0xc40038019001a 0x34010819f0bf2 0x6400385bd0002 0x189411681c88027)))))) (q (q (q (q (q (w 0x200428886bb0262 0x236c00385bd017e 0x14445a540218016 0x2c3c57a80211002) (w 0xc00680150d46 0x6400080130016 0x193c23d86ba8043 0x2c7c0e487890bd2)) (q (w 0x67455c80df01a2 0x841a082d10596 0x160400386a3017e 0xc006801511b6) (w 0x6400080130016 0x345c2f486ba8043 0xae37f86f90e86 0x3e4326828b099a))) (q (q (w 0x29e416c82d30bfe 0x1a8c05f8b0f15ea 0x4c00588db000e 0xc0068001002a) (w 0x9400e40218042 0x117c0a38c9b03b2 0x7e00f84cd16a2 0xaa012c68b0016)) (q (w 0x2ae2015c0f501f2 0x1c05f802b199e 0x17fc012802b91b6 0x1c35186c3005a) (w 0x6400180150ad6 0x2c29c800f121e 0xcfc00680010026 0x9601083430682)))) (q (q (q (w 0x15ac361802d003d 0x243c00180150d16 0x4c0058539001e 0x8419f800d0002) (w 0x10e420d83c6803f 0x542de801f0056 0x6403c8003001a 0xd0400080130016)) (q (w 0x9436580210686 0x32000c0070d46 0x4e00180010086 0x400680030082) (w 0x118403a8e5c802b 0x5445e88af01fa 0x400386230006 0x22f200ac00d0dda))) (q (q (w 0x12009c0010026 0x1fc45740058012 0x542de8013000a 0x4001800d000e) (w 0x22ba000c00d0dda 0x8c46440058036 0x22c58088ca8013 0x3403f88c8801b)) (q (w 0xc5c014400d8936 0x1d446a8dd30072 0x1c311808b009e 0x2ac0008003000a) (w 0x26000800f0012 0x3c000800d0009 0x1142004c0090006 0x1bb400780090002))))) (q (q (q (q (w 0x5c46440098012 0x2f04636400d9196 0x117c46a84390d16 0x2a1c01480f3181e) (w 0xe418b81210a22 0x22c02785391ba6 0x188c000800d000a 0x1c001849b001e)) (q (w 0x32004c00900f2 0x1c31180010156 0x2600780090006 0x3403680810009) (w 0xc00780070c46 0x1142004c0090002 0x1bb40048001001e 0x60c2c940018012))) (q (q (w 0x2444462806916c6 0x2b0441080270bf2 0x39dc031807510ea 0x184376887d022e) (w 0x21bc0038623017e 0x443988770006 0x233a004c49b001e 0x1a448888ef0616)) (q (w 0x2b04410862f0bd2 0x21dc05f803f1962 0xc437800f0936 0x400480790b7a) (w 0x21f2006c0070bf2 0x3443f81170dbe 0x126c007800110e6 0x2f442318488801b)))) (q (q (q (w 0x1fb44f482b91532 0x21f408b80691042 0x1e400688750016 0x2fc24d80090b7a) (w 0x21dc001886f000e 0x21c2003c00f0002 0xc003886f146a 0x6bc0f540018002)) (q (w 0xdec003c27b006a 0xbe40308003115a 0x1ca004c00100d6 0x2e000806b0d1e) (w 0x1841bd82f9000d 0x241a003c00100d6 0x1c46388bb03ca 0xbe403780cb0006))) (q (q (w 0x3600580090002 0x2c04039868311c5 0x2c00680071176 0x1e000806b0012) (w 0x6bc0f4880d00bd 0x184001803504d6 0x417c806f00d6 0x22fc4dc89488013)) (q (w 0x2b2c473400d917a 0x2302007c44f1192 0x36006800f19ae 0x32007c0670001) (w 0x32c035832700a2 0x1c00082f900de 0x1e00780090016 0xc00384a505bd))))))) (q (q (q (q (w 0x1ca003c0090016 0x403580070d06 0xc0028231000f 0xc02b88a2800b) (w 0x286c3fa40098002 0x10c45980070012 0x2e00080570006 0x416480471179)) (q (w 0x27f4452400b8016 0x1400888ad0dde 0x14400188a70116 0x112006c00b0002) (w 0x229c2da800d0c46 0x402888a91102 0xc0458005000e 0x2c003816b0016))) (q (q (w 0x1416388ae800b 0x1fd2002c00b0006 0xcc351832714ea 0x1945e680090216) (w 0x401780050d06 0x2f3437088be800f 0x14000802f000e 0x22b466888c6800f)) (q (w 0x1c07986eb0006 0x4002868300ca 0x229c05d88a48013 0x1a0c03280f300a2) (w 0xc00280010012 0x2a0c7004009800e 0xdc06580070012 0x1a0c0328105003a)))) (q (w 0x164017804d0092 0x143768001000a 0x14142308a388003 0x1423a86e1129e) (w 0x8003000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h15 h28 h36 h44 h58 h59 h62 h64 h76 h78 h79 h96 h100 h114 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3958 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1060 85),(R u101 Z1934 101),Z2815⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4081,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1231,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3028 121)⟩,⟨Z532,(R u96 Z1433 96),(R u62 Z2339 62),Z3326⟩,⟨Z920,(R u101 (R u65 Z1698 65) 101),Z2594,Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4000,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1085 21),(R u37 Z1972 37),Z2858⟩,⟨⟨(R Z376 u136 136),Z4102,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1296,Z2188,Z3105⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u85 Z1490 85),Z2385,Z3473⟩,⟨Z946,(R u36 Z1773 36),Z2642,Z3765⟩⟩,⟨⟨⟨Z88,Z4023,Z88,Z88⟩,(R u21 Z1142 21),(R u36 Z2023 36),Z2908⟩,⟨⟨(R u65 Z446 65),Z4134,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1337,Z2222,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z690,Z1566,(R u79 Z2421 79),Z3522⟩,⟨Z983,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u114 Z2674 114),Z3868⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,Z1194,(R u57 Z2067 57),(R u121 Z2938 121)⟩,⟨⟨(R u12 Z475 12),Z4161,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1381,(R Z2299 u173 173),(R u128 (R u96 Z3297 96) 128)⟩,⟨(R u96 Z823 96),(R u79 Z1599 79),(R u128 Z2475 128),Z3610⟩,⟨Z1028,(R u101 Z1892 101),(R u101 (R u85 Z2745 85) 101),Z3915⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3983,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1065 85),(R u101 Z1938 101),Z2830⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4085,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u57 Z1245 57),Z2154,(R u121 Z3038 121)⟩,⟨Z554,Z1447,(R u62 Z2343 62),Z3417⟩,⟨(R u114 Z924 114),(R u36 Z1723 36),Z2610,Z3703⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4007,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1107 85),(R u101 Z1995 101),Z2869⟩,⟨⟨Z404,Z4118,Z404,Z404⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R (R Z639 u5 5) u15 15),Z1506,Z2394,Z3491⟩,⟨Z957,Z1785,Z2646,Z3774⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4028,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),(R u36 Z2029 36),(R u57 Z2926 57)⟩,⟨⟨Z455,Z4138,Z455,Z455⟩,Z1341,Z2261,Z3231⟩,⟨(R u79 Z774 79),(R u96 Z1580 96),(R u79 Z2428 79),Z3546⟩,⟨Z990,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2682,Z3900⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4049,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1206 u32 32),(R u57 Z2080 57),(R u121 Z2942 121)⟩,⟨Z484,Z1389,(R u101 Z2311 101),(R u128 Z3307 128)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u96 Z1643 96),(R Z2511 u50 50),Z3632⟩,⟨Z1036,(R u101 Z1898 101),(R u62 Z2768 62),(R Z3943 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1073 85),Z1957,Z2839⟩,⟨⟨(R u79 Z334 79),Z4092,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1265 121),Z2165,Z3052⟩,⟨Z558,(R u21 Z1458 21),(R u62 Z2348 62),Z3428⟩,⟨(R u114 Z929 114),(R u114 Z1755 114),(R (R Z2618 u59 59) u179 179),Z3745⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4011,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1111 85),(R u101 Z2000 101),(R Z2882 u184 184)⟩,⟨⟨(R u1 Z414 1),Z4123,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1319,Z2205,(R u121 Z3150 121)⟩,⟨(R (R Z669 u69 69) u78 78),(R u62 Z1518 62),(R Z2408 u15 15),Z3500⟩,⟨Z968,Z1811,Z2654,Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4033,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1167 85),Z2046,(R u121 Z2930 121)⟩,⟨⟨(R u12 Z463 12),Z4150,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1358,(R (R Z2275 u76 76) u100 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z788 12),(R u96 Z1586 96),Z2439,Z3559⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1878 37),(R Z2698 u100 100),Z3905⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4055,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1218,(R u121 Z2100 121),(R u121 (R u114 Z2974 114) 121)⟩,⟨(R (R Z507 u76 76) u78 78),Z1393,(R u101 Z2322 101),(R u128 (R Z3311 u126 126) 128)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u128 (R u96 Z1651 96) 128),(R u114 Z2583 114),Z3642⟩,⟨Z1040,(R u37 Z1906 37),(R u114 Z2792 114),(R Z3948 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3996,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1080 21),(R u37 Z1961 37),Z2852⟩,⟨⟨(R Z349 u69 69),Z4096,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1277 121),Z2169,(R u128 Z3096 128)⟩,⟨(R u12 Z570 12),(R u85 Z1481 85),Z2366,Z3449⟩,⟨Z942,(R Z1760 u100 100),Z2630,Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4017,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1131 21),(R u36 Z2017 36),(R u128 Z2894 128)⟩,⟨⟨(R u65 Z437 65),Z4128,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1328,Z2218,(R u62 Z3178 62)⟩,⟨Z683,(R u96 Z1527 96),(R u79 Z2415 79),Z3506⟩,⟨Z972,(R u36 Z1819 36),(R u36 Z2664 36),Z3824⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4039,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1180,Z2057,(R u121 Z2934 121)⟩,⟨⟨(R u12 Z471 12),Z4155,(R u12 Z471 12),(R u12 Z471 12)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3252⟩,⟨(R (R Z801 u15 15) u32 32),Z1592,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3603⟩,⟨Z1017,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2719 21) 37),Z3911⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4060,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u96 Z1225 96),Z2117,(R u121 (R u114 Z2981 114) 121)⟩,⟨(R u12 Z520 12),(R u96 Z1425 96),(R u62 Z2332 62),Z3321⟩,⟨Z895,(R u37 (R u1 Z1672 1) 37),(R u114 Z2590 114),Z3663⟩,⟨(R u21 Z1048 21),(R u37 Z1911 37),Z2811,(R Z3954 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3960 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1061 85),(R u101 Z1935 101),Z2823⟩,⟨⟨Z286,Z4082,Z286,Z286⟩,Z1235,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3029 121)⟩,⟨(R Z538 u15 15),Z1435,Z2340,Z3327⟩,⟨Z921,(R u101 (R u65 Z1703 65) 101),Z2604,Z3689⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4003,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1104 85),(R u37 Z1974 37),Z2859⟩,⟨⟨Z401,Z4114,Z401,Z401⟩,Z1305,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u85 Z1493 85),Z2387,Z3475⟩,⟨Z953,(R u36 Z1774 36),Z2643,Z3767⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4024,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1143 21),(R u36 Z2024 36),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z447 65),Z4135,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1338,Z2250,Z3211⟩,⟨(R u79 Z771 79),Z1571,Z2425,Z3524⟩,⟨Z985,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u114 Z2675 114),(R Z3896 u78 78)⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4045,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1195,(R u57 Z2070 57),(R u121 Z2939 121)⟩,⟨⟨Z477,Z4162,Z477,Z477⟩,Z1384,(R u101 Z2304 101),(R u128 Z3298 128)⟩,⟨Z830,(R u128 (R u96 Z1636 96) 128),(R u128 Z2480 128),Z3611⟩,⟨Z1029,(R u101 Z1894 101),(R u101 (R u85 Z2746 85) 101),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1066 85),(R u101 Z1939 101),Z2832⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4086,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u57 Z1248 57),Z2158,(R u121 Z3039 121)⟩,⟨(R u79 Z555 79),(R u21 Z1449 21),Z2344,Z3422⟩,⟨(R u114 Z925 114),(R u36 Z1725 36),Z2613,Z3706⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1108 85),(R u101 Z1996 101),Z2875⟩,⟨⟨Z405,Z4119,Z405,Z405⟩,(R (R Z1313 u58 58) u154 154),Z2198,(R u57 Z3118 57)⟩,⟨(R (R Z640 u5 5) u15 15),(R u62 Z1507 62),Z2399,Z3495⟩,⟨Z959,Z1791,Z2647,Z3810⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4029,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1157 85),(R u36 Z2030 36),(R u57 Z2927 57)⟩,⟨⟨Z459,Z4140,Z459,Z459⟩,Z1352,(R (R Z2271 u76 76) u100 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z775 79),(R u96 (R u79 Z1582 79) 96),Z2429,Z3547⟩,⟨Z992,(R u37 Z1873 37),(R u114 Z2684 114),Z3901⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4051,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u96 Z1213 96),Z2086,(R u121 Z2943 121)⟩,⟨Z495,Z1390,(R u101 Z2316 101),(R u128 (R u96 Z3308 96) 128)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u128 (R u96 Z1647 96) 128),(R u121 (R u114 Z2516 114) 121),Z3635⟩,⟨Z1037,(R u101 Z1901 101),Z2769,(R Z3944 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3991,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1958,Z2849⟩,⟨⟨(R u79 Z335 79),Z4093,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1268 121),Z2166,(R u128 Z3084 128)⟩,⟨(R Z562 u76 76),(R u21 Z1461 21),(R u62 Z2349 62),Z3445⟩,⟨Z930,Z1756,(R (R Z2619 u59 59) u179 179),Z3747⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4012,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1112 85),Z2009,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u1 Z415 1),Z4124,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1322,Z2206,(R Z3155 u126 126)⟩,⟨Z672,(R u62 Z1519 62),Z2409,Z3501⟩,⟨Z969,(R Z1813 u100 100),(R u36 Z2655 36),Z3821⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1168 85),Z2047,(R u121 Z2931 121)⟩,⟨⟨Z466,Z4151,Z466,Z466⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2276,(R u128 Z3239 128)⟩,⟨(R u12 Z790 12),(R u96 (R u79 Z1587 79) 96),Z2444,Z3560⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1879 37),Z2700,Z3907⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4056,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u96 Z1219 96),(R u121 Z2102 121),(R u121 Z2975 121)⟩,⟨Z512,(R u96 Z1421 96),Z2325,Z3317⟩,⟨(R u85 (R u65 Z875 65) 85),(R u96 Z1653 96),(R u114 Z2586 114),Z3645⟩,⟨Z1041,(R u37 Z1907 37),(R u114 Z2798 114),(R Z3950 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3997,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1081 21),(R u37 Z1969 37),Z2854⟩,⟨⟨Z353,Z4097,Z353,Z353⟩,(R u121 Z1280 121),Z2170,(R u128 Z3097 128)⟩,⟨(R u12 Z576 12),(R u85 Z1482 85),(R (R Z2379 u78 78) u126 126),Z3469⟩,⟨Z943,Z1765,Z2636,Z3755⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4018,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1133 21),(R u36 Z2018 36),(R u128 Z2896 128)⟩,⟨⟨(R u65 Z440 65),Z4129,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1331,Z2219,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z684,(R u96 Z1537 96),(R u79 Z2417 79),Z3517⟩,⟨Z980,(R u36 Z1822 36),Z2665,Z3825⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R Z2062 u100 100),(R u121 Z2935 121)⟩,⟨⟨(R u12 Z472 12),Z4156,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1369,(R u37 Z2285 37),Z3263⟩,⟨(R u96 (R u79 Z811 79) 96),(R u79 Z1596 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3606⟩,⟨Z1019,(R u101 Z1889 101),(R u37 (R u21 Z2720 21) 37),Z3912⟩⟩,⟨⟨⟨Z173,Z4061,Z173,Z173⟩,(R u96 Z1226 96),Z2124,(R u121 Z2982 121)⟩,⟨(R u12 Z521 12),(R u96 Z1427 96),Z2333,Z3322⟩,⟨Z897,(R u37 (R u1 Z1677 1) 37),(R u114 Z2591 114),Z3665⟩,⟨(R u21 Z1052 21),(R u37 Z1913 37),Z2812,(R Z3955 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3981,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1062 85),(R u101 Z1936 101),Z2824⟩,⟨⟨Z289,Z4083,Z289,Z289⟩,(R u57 Z1239 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨(R u79 Z550 79),(R u96 Z1438 96),(R u62 Z2341 62),Z3328⟩,⟨(R u114 Z922 114),(R u101 (R u65 Z1704 65) 101),Z2606,Z3697⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4004,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1105 85),(R Z1983 u167 167),Z2862⟩,⟨⟨Z402,Z4115,Z402,Z402⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1496,Z2388,Z3488⟩,⟨Z954,(R u36 Z1775 36),Z2644,Z3769⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4025,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1144 21),Z2025,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z449 65),Z4136,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1339,Z2252,Z3225⟩,⟨(R u79 Z772 79),(R (R Z1574 u15 15) u32 32),(R u79 Z2426 79),Z3525⟩,⟨Z988,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u114 Z2677 114),Z3898⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4046,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1201,(R u57 Z2074 57),(R u121 Z2940 121)⟩,⟨⟨Z478,Z4164,Z478,Z478⟩,Z1387,(R u101 Z2307 101),(R u128 (R u96 Z3299 96) 128)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u128 (R u96 Z1639 96) 128),Z2483,Z3612⟩,⟨Z1030,(R u101 Z1895 101),Z2753,(R Z3941 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3985,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1068 85),(R u101 Z1940 101),Z2837⟩,⟨⟨(R u79 Z331 79),Z4089,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u57 Z1251 57),Z2161,(R u121 Z3040 121)⟩,⟨(R u79 Z556 79),(R u21 Z1452 21),(R u62 Z2345 62),Z3425⟩,⟨(R u114 Z927 114),(R u36 Z1727 36),(R (R Z2615 u59 59) u179 179),Z3742⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4009,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1109 85),(R u101 Z1997 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2200,(R u121 Z3143 121)⟩,⟨(R (R Z642 u5 5) u15 15),(R u62 Z1510 62),(R Z2404 u15 15),Z3496⟩,⟨Z962,Z1808,Z2652,Z3816⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4030,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1159 85),Z2031,(R u57 Z2928 57)⟩,⟨⟨(R u12 Z460 12),Z4148,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1353,(R (R Z2273 u76 76) u100 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z776 79),(R u96 Z1584 96),Z2435,Z3548⟩,⟨Z995,(R u37 Z1875 37),(R u114 Z2686 114),Z3902⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4052,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1214,(R u121 Z2093 121),(R u121 Z2944 121)⟩,⟨Z505,Z1391,(R u101 Z2317 101),(R u128 (R u96 Z3309 96) 128)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u128 (R u96 Z1648 96) 128),(R u114 Z2577 114),Z3639⟩,⟨Z1038,(R u101 (R Z1904 u69 69) 101),(R Z2776 u50 50),(R Z3945 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3992,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1077 21),(R u37 Z1959 37),Z2850⟩,⟨⟨(R u79 Z343 79),Z4094,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1271 121),Z2167,(R u128 Z3090 128)⟩,⟨(R u12 Z566 12),(R Z1470 u157 157),Z2351,Z3446⟩,⟨Z936,(R u114 Z1757 114),(R (R Z2620 u59 59) u179 179),Z3749⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4015,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1129,Z2011,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z429 u137 137),Z4126,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1325,Z2211,(R u62 Z3167 62)⟩,⟨Z674,(R u62 Z1520 62),Z2413,Z3503⟩,⟨Z970,(R Z1814 u100 100),Z2656,Z3822⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4036,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1170 85),Z2051,(R u121 Z2932 121)⟩,⟨⟨Z469,Z4153,Z469,Z469⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2278 37),(R u128 Z3242 128)⟩,⟨Z792,(R u96 (R u79 Z1589 79) 96),Z2450,Z3598⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1880 37),(R u37 (R u21 Z2710 21) 37),Z3908⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4058,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1221,(R u121 Z2106 121),(R u121 Z2976 121)⟩,⟨(R u12 Z515 12),Z1422,Z2329,Z3318⟩,⟨Z883,Z1659,(R u114 Z2588 114),Z3649⟩,⟨(R u21 Z1044 21),(R u37 Z1908 37),(R Z2803 u126 126),(R Z3951 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3998,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1082 21),(R u37 Z1970 37),Z2855⟩,⟨⟨Z370,Z4098,Z370,Z370⟩,Z1282,Z2181,Z3098⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u85 Z1487 85),Z2382,Z3470⟩,⟨Z944,(R u36 Z1770 36),Z2639,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4020,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1140 21),Z2019,(R u128 Z2900 128)⟩,⟨⟨(R u65 Z441 65),Z4130,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1335,Z2220,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z685,(R (R Z1551 u78 78) u126 126),(R u79 Z2418 79),Z3519⟩,⟨Z981,(R u36 Z1825 36),(R u36 Z2666 36),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4041,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1188,(R Z2063 u100 100),(R u121 Z2936 121)⟩,⟨⟨(R u12 Z473 12),Z4157,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1372,(R u37 Z2287 37),(R u128 Z3295 128)⟩,⟨(R u79 Z812 79),Z1597,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3608⟩,⟨Z1022,(R u101 Z1890 101),(R u101 (R u85 Z2736 85) 101),Z3913⟩⟩,⟨⟨⟨Z179,Z4062,Z179,Z179⟩,Z1227,Z2135,(R u121 Z3026 121)⟩,⟨(R u12 Z522 12),Z1429,(R u62 Z2335 62),Z3323⟩,⟨(R Z906 u50 50),(R u37 (R u1 Z1678 1) 37),(R u114 Z2592 114),Z3666⟩,⟨(R u21 Z1057 21),(R Z1931 u166 166),Z2813,(R Z3956 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3982,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1064 85),(R u101 Z1937 101),Z2829⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4084,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R u57 Z1242 57),Z2152,(R u121 Z3037 121)⟩,⟨(R u79 Z551 79),(R Z1444 u76 76),Z2342,Z3384⟩,⟨Z923,Z1712,Z2607,Z3701⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1106 85),(R u101 Z1985 101),Z2863⟩,⟨⟨Z403,Z4117,Z403,Z403⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z618,Z1500,Z2390,Z3489⟩,⟨Z956,Z1782,Z2645,Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4027,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1154 u151 151),(R u36 Z2028 36),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z450 65),Z4137,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1340,Z2255,Z3227⟩,⟨(R u79 Z773 79),(R (R Z1577 u15 15) u32 32),(R u79 Z2427 79),Z3545⟩,⟨Z989,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2680,Z3899⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4047,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R Z1203 u32 32),(R u57 Z2076 57),(R u121 Z2941 121)⟩,⟨⟨Z479,Z4166,Z479,Z479⟩,Z1388,(R u101 Z2310 101),(R u128 (R u96 Z3300 96) 128)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u128 (R u96 Z1641 96) 128),Z2488,Z3613⟩,⟨Z1031,(R u101 Z1896 101),(R u62 Z2767 62),(R Z3942 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3986,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1069 85),(R u101 Z1941 101),Z2838⟩,⟨⟨Z332,Z4090,Z332,Z332⟩,Z1256,Z2164,(R u121 Z3041 121)⟩,⟨(R u79 Z557 79),(R u21 Z1456 21),(R u62 Z2346 62),Z3427⟩,⟨(R u114 Z928 114),(R Z1737 u50 50),(R (R Z2616 u59 59) u179 179),Z3743⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4010,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1110 85),(R u101 Z1998 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u1 Z408 1),Z4121,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1316,Z2201,(R u121 Z3144 121)⟩,⟨(R u79 Z657 79),Z1517,(R Z2406 u15 15),Z3498⟩,⟨Z967,Z1809,(R u36 Z2653 36),Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4031,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1166 85),Z2035,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u12 Z462 12),Z4149,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1355,(R (R Z2274 u76 76) u100 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z777,(R u96 (R u79 Z1585 79) 96),Z2437,Z3557⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1876 37),(R u114 Z2688 114),Z3904⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4054,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u96 Z1216 96),(R u121 Z2096 121),(R u121 Z2945 121)⟩,⟨(R (R Z506 u76 76) u78 78),Z1392,(R u101 Z2320 101),(R u128 (R u96 Z3310 96) 128)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u128 (R u96 Z1650 96) 128),(R u114 Z2580 114),Z3641⟩,⟨Z1039,Z1905,(R u114 Z2791 114),(R Z3947 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3995,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1078 21),(R u37 Z1960 37),Z2851⟩,⟨⟨(R u79 Z346 79),Z4095,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u121 Z1274 121),Z2168,(R u128 Z3095 128)⟩,⟨(R u12 Z567 12),(R u85 Z1475 85),Z2356,Z3447⟩,⟨Z941,(R u114 Z1758 114),Z2626,Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4016,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1130 21),(R u36 Z2016 36),(R u128 Z2887 128)⟩,⟨⟨(R u65 Z434 65),Z4127,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1326,Z2217,(R u62 Z3168 62)⟩,⟨Z677,(R Z1521 u32 32),Z2414,Z3505⟩,⟨Z971,(R Z1815 u100 100),(R u36 Z2657 36),Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4037,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1171 85),Z2052,(R u121 Z2933 121)⟩,⟨⟨(R u12 Z470 12),Z4154,(R u12 Z470 12),(R u12 Z470 12)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2281 37),(R u128 Z3246 128)⟩,⟨(R u12 Z795 12),(R u79 Z1591 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3601⟩,⟨Z1016,(R u37 Z1885 37),(R u37 (R u21 Z2716 21) 37),Z3909⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4059,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u96 Z1222 96),Z2112,(R u121 (R u114 Z2980 114) 121)⟩,⟨(R u12 Z516 12),Z1424,Z2330,Z3319⟩,⟨Z894,(R u37 (R u1 Z1666 1) 37),(R u114 Z2589 114),Z3661⟩,⟨(R u21 Z1046 21),(R u37 Z1910 37),Z2806,(R Z3952 u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3999,Z35,Z35⟩,(R u21 Z1083 21),(R u37 Z1971 37),Z2856⟩,⟨⟨Z373,Z4101,Z373,Z373⟩,Z1288,Z2183,Z3102⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u85 Z1488 85),Z2383,Z3471⟩,⟨Z945,(R u36 Z1771 36),Z2641,Z3757⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4021,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1141 21),(R u36 Z2022 36),(R u128 Z2903 128)⟩,⟨⟨(R u65 Z443 65),Z4132,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1336,Z2221,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z687,Z1553,Z2420,Z3521⟩,⟨Z982,(R u36 Z1831 36),(R u36 Z2667 36),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1189,Z2064,(R u121 Z2937 121)⟩,⟨⟨(R u12 Z474 12),Z4160,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1375,(R u37 Z2290 37),(R u128 Z3296 128)⟩,⟨(R u96 (R u79 Z813 79) 96),(R u79 Z1598 79),(R u128 Z2467 128),Z3609⟩,⟨Z1023,(R u101 Z1891 101),(R u101 (R u85 Z2742 85) 101),Z3914⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4064,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u96 Z1228 96),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3027 121)⟩,⟨Z528,(R u96 Z1431 96),Z2336,Z3325⟩,⟨(R Z908 u50 50),(R u101 (R u65 Z1692 65) 101),(R u114 Z2593 114),Z3668⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),Z2814,(R Z3957 u78 78)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
