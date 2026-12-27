import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2613806 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925315) (lf 57349) (lf 57349)) (lf 7315234853) (lf 14832738501) (lf 140753462198448)) (node (lf 1155085) (lf 101716973625493) (lf 121510599237829) (lf 69826371108926)) (node (lf 2214780937) (lf 864795044787683500) (lf 123709890928845) (lf 3309875)) (node (lf 11342749829) (lf 1745093) (lf 129757540286628) (lf 14227767331))) (node (node (node (lf 1089541) (lf 126458199326806) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 16040730831) (lf 1859763)) (node (lf 97317584773257) (lf 104465551376534) (lf 999917878962176198) (lf 17249067233)) (node (lf 270233571573268492) (lf 1581247) (lf 69825364418639) (lf 3342667)) (node (lf 15503581351) (lf 15503777927) (lf 130857387475110) (lf 17046986878))) (node (node (node (lf 11074183301) (lf 16643981419) (lf 11074183301) (lf 11074183301)) (lf 11215841098488869093392) (lf 123709085573265) (lf 114248139091603012690067514)) (node (lf 14161240211) (lf 4228341787) (lf 1794139) (lf 3195139)) (node (lf 794657) (lf 35738221944865) (lf 14967038159) (lf 3285391)) (node (lf 101716705222823) (lf 118761216065672) (lf 1941709) (lf 13087703092))) (node (node (lf 13355901063) (lf 3959857203) (lf 102157552558725185994768402) (lf 141304224653533)) (node (lf 117110136283269) (lf 4362575925) (lf 68725718605909) (lf 3309861)) (node (lf 417827) (lf 9445602264933595480224) (lf 141302345474209) (lf 126453501706256)) (node (lf 876603) (lf 1794243) (lf 16040911023) (lf 12885778496)))) (node (node (node (node (lf 548871) (lf 16913031292) (lf 548871) (lf 548871)) (lf 15906250925) (lf 1695823) (lf 140753327751344)) (node (lf 112161729912964) (lf 828761849185206420) (lf 990910679573217428) (lf 1153061709118554334)) (node (lf 1476558856) (lf 1135012671898681516) (lf 1008927827197329612) (lf 3350935)) (node (lf 6641602578041397330052) (lf 13758931077) (lf 61029808136231) (lf 15033172003))) (node (node (node (lf 4630585349) (lf 138552827412566) (lf 4630585349) (lf 4630585349)) (lf 12819226791) (lf 16040845519) (lf 141303956054201)) (node (lf 7674638256168252850316) (lf 12953526441) (lf 999917328870719638) (lf 141304224751841)) (node (lf 10805797015) (lf 17114341567) (lf 140202833862875) (lf 3195219)) (node (lf 22542605918217) (lf 14564253893) (lf 893035) (lf 13087604776))) (node (node (node (lf 1543577607) (lf 17046683755) (lf 1543577607) (lf 1543577607)) (lf 12953460911) (lf 14027432081) (lf 17114816731)) (node (lf 3556941843) (lf 16845889723) (lf 6376087579) (lf 3293443)) (node (lf 4362346513) (lf 35738289045536) (lf 1843297) (lf 3187075)) (node (lf 101716168319113) (lf 745551) (lf 15906480301) (lf 126455917625396))) (node (node (lf 1140924423) (lf 12550840499) (lf 14698602707) (lf 1153060609606910172)) (node (lf 5838659603) (lf 8389140541) (lf 68725987057749) (lf 3260711)) (node (lf 1466531) (lf 565315) (lf 9445746397716005126304) (lf 138548129792016)) (node (lf 1532077) (lf 5436448837) (lf 140203773452495) (lf 139650862661696)))) (node (node (node (node (lf 1335429) (lf 123159530176596) (lf 1335429) (lf 1335429)) (lf 15906349229) (lf 6375989319) (lf 811091)) (node (lf 11745222791) (lf 12819308711) (lf 1761367) (lf 1148555359906676926)) (node (lf 1270064576834265106) (lf 1432179870104240174) (lf 1135030266232471756) (lf 3211591)) (node (lf 10846892702916925472774) (lf 56630687883271) (lf 495453140528185382) (lf 1925155))) (node (node (node (lf 4630814725) (lf 15772418144) (lf 4630814725) (lf 4630814725)) (lf 16040452239) (lf 1712209) (lf 16711876792)) (node (lf 1543675923) (lf 136902151184565) (lf 15101272279) (lf 141304224555201)) (node (lf 999887088542466190) (lf 1564847) (lf 15101321431) (lf 3195235)) (node (lf 216195324652584968) (lf 14564253833) (lf 1941739) (lf 126455112319016))) (node (node (node (lf 4764917767) (lf 139654889193596) (lf 4764917767) (lf 4764917767)) (lf 106114751766673) (lf 1712273) (lf 2072701)) (node (lf 434197) (lf 1548349) (lf 16846151899) (lf 3244301)) (node (lf 12953329809) (lf 106115557171377) (lf 436900847076114464) (lf 10939924496)) (node (lf 828755251310133384) (lf 12175328519692063703106) (lf 139104127393965) (lf 138550545711156))) (node (node (lf 2751602697) (lf 1482805) (lf 1744981) (lf 1153060608667254972)) (node (lf 14429642899) (lf 8389107757) (lf 8389402717) (lf 3244331)) (node (lf 29139809902597) (lf 1614019) (lf 13060772241828601151522) (lf 12080021539)) (node (lf 1532067) (lf 6241755205) (lf 16040960209) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 136353669906516) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 7449731087) (lf 2056419)) (node (lf 2951695242168969052168) (lf 104465954128038) (lf 51682885648406) (lf 141304359002305)) (node (lf 119859250946194) (lf 12953575611) (lf 53332690001999) (lf 3162443)) (node (lf 11342766215) (lf 15503843527) (lf 131407143297191) (lf 16644333688))) (node (node (node (lf 13221568645) (lf 15435915366) (lf 13221568645) (lf 13221568645)) (lf 35737416622097) (lf 15101206735) (lf 8389615707)) (node (lf 10403094675) (lf 4228358203) (lf 136904298930389) (lf 17248821441)) (node (lf 999903581216882830) (lf 1581121) (lf 140202699612375) (lf 3309933)) (node (lf 468400752277356552) (lf 118761216065732) (lf 1941613) (lf 138549740404776))) (node (node (lf 11208302727) (lf 11879653521) (lf 6107603027) (lf 68726725247036)) (node (lf 5704687637) (lf 4094124085) (lf 1810525) (lf 3293467)) (node (lf 123158188531856) (lf 141300197695649) (lf 141302345490653) (lf 13087408144)) (node (lf 483373) (lf 1925325) (lf 13503516619794991923246) (lf 116561118134336))) (node (node (lf 9731907717) (lf 29140413874196) (lf 46734747664404) (lf 69826438225983)) (node (lf 1761431) (lf 106115557138605) (lf 8389369933) (lf 3211569)) (node (lf 95119098552453) (lf 1613893) (lf 15906414757) (lf 548899)) (node (lf 4094042157) (lf 6241755149) (lf 17248919761) (lf 15436636262))))) (node (node (node (node (node (lf 155653) (lf 16643981379) (lf 155653) (lf 155653)) (lf 7315365933) (lf 15906480325) (lf 130857723101360)) (node (lf 9887797121270329483268) (lf 103915996881045) (lf 121510599237781) (lf 141304358985919)) (node (lf 17593662603272) (lf 1135012671898730676) (lf 139103322218709) (lf 3211583)) (node (lf 12148121765) (lf 14295801989) (lf 15839297700) (lf 14228414548))) (node (node (node (lf 872488965) (lf 14362173526) (lf 872488965) (lf 872488965)) (lf 11879702695) (lf 14966972615) (lf 1728691)) (node (lf 6493974569610265067656) (lf 12953526453) (lf 999917878962176150) (lf 17249067201)) (node (lf 414348759649124364) (lf 17114341567) (lf 12913153249393756520526) (lf 3178833)) (node (lf 15503515783) (lf 127008023044231) (lf 66527500754985) (lf 98967321215016))) (node (node (node (lf 13221666949) (lf 16644923512) (lf 13221666949) (lf 13221666949)) (lf 106114751783081) (lf 14027448465) (lf 17114833147)) (node (lf 7748434236364146507923) (lf 12819341499) (lf 6376104027) (lf 3227907)) (node (lf 4362346513) (lf 292768064666468384) (lf 17114587351) (lf 3309935)) (node (lf 101716168335497) (lf 118761216049288) (lf 1941677) (lf 116560312827956))) (node (node (lf 13356032135) (lf 3557187603) (lf 14430150867) (lf 141304224653501)) (node (lf 98966046916740) (lf 68723839311925) (lf 6241869909) (lf 3326245)) (node (lf 811043) (lf 9445602264933327044768) (lf 9445746397716005191888) (lf 9664552976)) (node (lf 10994736881380318609442) (lf 1925339) (lf 17114718415) (lf 15772155968)))) (node (node (node (node (lf 548883) (lf 17046683715) (lf 548883) (lf 548883)) (lf 12684992677) (lf 5436465223) (lf 1007715)) (node (lf 9731956871) (lf 846776247694688404) (lf 972894631594852500) (lf 1153061709118554302)) (node (lf 2147663880) (lf 1564735) (lf 1135030266232520916) (lf 3178821)) (node (lf 1368103) (lf 14295801989) (lf 495453140528414790) (lf 15033720928))) (node (node (node (lf 1409392645) (lf 139652339056726) (lf 1409392645) (lf 1409392645)) (lf 11745419407) (lf 14966972559) (lf 17181909208)) (node (lf 7674638256168252850312) (lf 16711688377) (lf 123709622509781) (lf 141304224751809)) (node (lf 10805764239) (lf 1564859) (lf 15101321435) (lf 3211615)) (node (lf 26940786647049) (lf 13356277897) (lf 909419) (lf 116559507521576))) (node (node (node (lf 2617319431) (lf 17047576702) (lf 2617319431) (lf 2617319431)) (lf 11879702673) (lf 15101206733) (lf 17114816699)) (node (lf 5704425491) (lf 12550824091) (lf 14967087323) (lf 3326211)) (node (lf 6509830161) (lf 35738154827808) (lf 53332690051153) (lf 3219847)) (node (lf 6789194545579406164104) (lf 876623) (lf 16980484301) (lf 12080472116))) (node (node (lf 2751537159) (lf 12148170899) (lf 14430134419) (lf 1153060609606910140)) (node (lf 5838659591) (lf 4094074925) (lf 6510321749) (lf 3326247)) (node (lf 1859747) (lf 581699) (lf 9445746397715736690848) (lf 139647641436176)) (node (lf 1925293) (lf 6241787981) (lf 140203773452463) (lf 14227767363)))) (node (node (node (node (lf 1597573) (lf 126458065109076) (lf 1597573) (lf 1597573)) (lf 8707709976289488437388) (lf 7449731143) (lf 811059)) (node (lf 13892968591) (lf 12416508055) (lf 52232641470535) (lf 141304359002361)) (node (lf 12550627475) (lf 1432213955031851066) (lf 1826911) (lf 3227975)) (node (lf 10847144907794593103878) (lf 12027664488512300269574) (lf 495452590436827174) (lf 1335403))) (node (node (node (lf 9463472261) (lf 136354475212896) (lf 9463472261) (lf 9463472261)) (lf 8781505959783715618958) (lf 53331750412305) (lf 140754200232120)) (node (lf 5570224147) (lf 136901614280873) (lf 136904298930391) (lf 17249018081)) (node (lf 999903581619568790) (lf 17114325167) (lf 140202833862863) (lf 3228003)) (node (lf 468400752277372964) (lf 14564335813) (lf 1958123) (lf 11275165736))) (node (node (lf 4765048839) (lf 12953460909) (lf 15101206673) (lf 68727664902236)) (node (lf 696341) (lf 35738222026805) (lf 14967070875) (lf 3162391)) (node (lf 15100813457) (lf 106115557171361) (lf 53332622934048) (lf 92368640737296)) (node (lf 828759099802173576) (lf 1695949) (lf 1957999) (lf 139650057355316))) (node (node (lf 9740061023700435124228) (lf 33538661720085) (lf 51132995510293) (lf 2089087)) (node (lf 14429642899) (lf 106115557187765) (lf 68725718556749) (lf 3260715)) (node (lf 10773096719422698307588) (lf 1630403) (lf 1892579) (lf 12080930868)) (node (lf 1053944579064430754) (lf 7315497029) (lf 16040960177) (lf 15033172035)))) (node (node (node (node (lf 1335443) (lf 138552693194836) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 4058707078566841466894) (lf 2056403)) (node (lf 2951695242168969035784) (lf 104465954128022) (lf 47834259308566) (lf 17249067257)) (node (lf 6241394709) (lf 12953575611) (lf 69825498701911) (lf 3195211)) (node (lf 15503532199) (lf 13893165191) (lf 130857387704518) (lf 16912449571))) (node (node (node (lf 10000375941) (lf 15772467302) (lf 10000375941) (lf 10000375941)) (lf 35737416605737) (lf 1712335) (lf 8389615675)) (node (lf 14161191059) (lf 4094124083) (lf 16711885013) (lf 9482770506747171569856)) (node (lf 1318945) (lf 35738356260913) (lf 14967070935) (lf 3342701)) (node (lf 97318121824421) (lf 972891882010476680) (lf 68726792233005) (lf 139649252048936))) (node (node (lf 13355786375) (lf 12953460881) (lf 5704933395) (lf 141304224768237)) (node (lf 5704687637) (lf 68723570860085) (lf 53332555817045) (lf 3178789)) (node (lf 1335331) (lf 7121298999747529801888) (lf 141302345490649) (lf 116557896908816)) (node (lf 385059) (lf 1695939) (lf 13503584176538449985582) (lf 117660629778496))) (node (node (lf 11342520453) (lf 32988905898004) (lf 50583239688212) (lf 69827176546398)) (node (lf 14429642887) (lf 139101174472885) (lf 123709890978005) (lf 3195187)) (node (lf 11611218085) (lf 1459208065340948484) (lf 15839543492) (lf 1597475)) (node (lf 7315267629) (lf 14027432133) (lf 17248919729) (lf 876611))))) (node (node (node (node (node (lf 548869) (lf 16644595832) (lf 548869) (lf 548869)) (lf 11879686309) (lf 15906611405) (lf 1153052362329948336)) (node (lf 95117487743109) (lf 846777897163571364) (lf 121510330671253) (lf 141304358887647)) (node (lf 17593662603272) (lf 1135012671898730668) (lf 139103322218701) (lf 3277119)) (node (lf 11611185285) (lf 1613957) (lf 1892455) (lf 14362001443))) (node (node (node (lf 1409359877) (lf 15772336214) (lf 1409359877) (lf 1409359877)) (lf 12819243183) (lf 16040714439) (lf 137454121795762)) (node (lf 7674566190327676371080) (lf 12416622761) (lf 972895731106496662) (lf 141304358772929)) (node (lf 414364153214615572) (lf 12953575599) (lf 12913288357932669026382) (lf 3244369)) (node (lf 8486285992611741450374) (lf 8486466157489704943750) (lf 197919140266024) (lf 105564391079976))) (node (node (node (lf 13221798021) (lf 16912449643) (lf 13221798021) (lf 13221798021)) (lf 11879702697) (lf 15101206733) (lf 16980599003)) (node (lf 1220629) (lf 12685107355) (lf 8255152219) (lf 3252619)) (node (lf 6509830161) (lf 35738289143856) (lf 17114587343) (lf 3342703)) (node (lf 101716705222821) (lf 745549) (lf 16980484301) (lf 117659824472116))) (node (node (lf 7305658333200028598407) (lf 11289668610479358230546) (lf 14698586323) (lf 141304224522429)) (node (lf 116558232961156) (lf 4362575917) (lf 8389369947) (lf 3211559)) (node (lf 1351843) (lf 9445602263833815416992) (lf 8302034753247350751392) (lf 15771762704)) (node (lf 1433773) (lf 1053962173398220994) (lf 17114718383) (lf 136352327729216)))) (node (node (node (node (lf 9518817198302440767492) (lf 17047249022) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185293) (lf 6376005711) (lf 1007699)) (node (lf 11745239183) (lf 846777897163456660) (lf 990909030104334484) (lf 1153061709118423230)) (node (lf 2147647496) (lf 69823350956091) (lf 1135030266232520908) (lf 3227973)) (node (lf 56628003282983) (lf 1630279) (lf 495453140528414758) (lf 15435874339))) (node (node (node (lf 2483200005) (lf 126458870415456) (lf 2483200005) (lf 2483200005)) (lf 16040452263) (lf 16040714383) (lf 17181909176)) (node (lf 7674638256168252833928) (lf 16711622825) (lf 14564384981) (lf 17249050849)) (node (lf 14966595735) (lf 17114325179) (lf 123710025162959) (lf 3318163)) (node (lf 57727649128485) (lf 14564335815) (lf 876643) (lf 117659019165736))) (node (node (node (lf 4764803079) (lf 138555109113976) (lf 4764803079) (lf 4764803079)) (lf 106114751766697) (lf 1843409) (lf 16846119099)) (node (lf 46732801122323) (lf 16845856923) (lf 16846135515) (lf 3350935)) (node (lf 6510092321) (lf 106115691421857) (lf 53332690051105) (lf 3277179)) (node (lf 828759099802173604) (lf 745539) (lf 16980484269) (lf 15772057652))) (node (node (lf 1140924421) (lf 1532083) (lf 14698569875) (lf 1153060609606779068)) (node (lf 1252047976952643590) (lf 68723570810925) (lf 68725987057741) (lf 3162411)) (node (lf 1351717) (lf 680003) (lf 9445746396616225063072) (lf 11274616867)) (node (lf 1532079) (lf 7315529805) (lf 9372022478413690945710) (lf 14228676692)))) (node (node (node (node (lf 1204359) (lf 14227955796) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 5302181903) (lf 679987)) (node (lf 1187857) (lf 12013854871) (lf 52232641372183) (lf 17249067261)) (node (lf 14698111123) (lf 1432213955031851054) (lf 53332690034775) (lf 3293511)) (node (lf 11745435815) (lf 12027736546106338197510) (lf 131407143526599) (lf 1925283))) (node (node (node (lf 10000343173) (lf 138553498501216) (lf 10000343173) (lf 10000343173)) (lf 1450033) (lf 53331750395921) (lf 2056315)) (node (lf 3025491222364862709779) (lf 1116998273120764072) (lf 16711885015) (lf 17249018049)) (node (lf 999903581619568782) (lf 2089151) (lf 15101321423) (lf 3211625)) (node (lf 468396903785332744) (lf 14027366537) (lf 1925347) (lf 15771959336))) (node (node (lf 9597689991) (lf 11879686289) (lf 1728595) (lf 68727664902204)) (node (lf 3556941829) (lf 4362575931) (lf 14698569883) (lf 3277079)) (node (lf 15101075617) (lf 141300197728433) (lf 53332622835744) (lf 98965710602256)) (node (lf 828759099802157192) (lf 1679555) (lf 69826438291535) (lf 12885450816))) (node (node (lf 9731907719) (lf 32988906012708) (lf 50583239802948) (lf 69827243663455)) (node (lf 1237127) (lf 139101174472891) (lf 6241820749) (lf 3309867)) (node (lf 10773132750418740527108) (lf 1728707) (lf 15906660517) (lf 12885426211)) (node (lf 1417261) (lf 5167947789) (lf 17248936113) (lf 15033983072)))) (node (node (node (node (lf 1597587) (lf 139652204838996) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 14027448519) (lf 2056371)) (node (lf 88520417992845) (lf 101167016493206) (lf 51682885550102) (lf 141304358969569)) (node (lf 6241624097) (lf 140200686117051) (lf 69825498701903) (lf 3244363)) (node (lf 127004935774343) (lf 15503909063) (lf 130857387704486) (lf 16912769148))) (node (node (node (lf 11074117765) (lf 138553901154406) (lf 11074117765) (lf 11074117765)) (lf 35737416605713) (lf 14027448465) (lf 8523833435)) (node (lf 10403111059) (lf 8254890043) (lf 16711950553) (lf 3162371)) (node (lf 270353) (lf 35738356260897) (lf 17114587355) (lf 3211631)) (node (lf 101716168335525) (lf 114362498449544) (lf 1639370194860736556) (lf 105565196386356))) (node (node (lf 13355835527) (lf 7084346957107568115856) (lf 6107619411) (lf 141304224768221)) (node (lf 46732801122309) (lf 8389107771) (lf 68725987057755) (lf 3195173)) (node (lf 303139) (lf 9445602264933595545776) (lf 141302345490641) (lf 117657408552976)) (node (lf 483375) (lf 1794255) (lf 17114718439) (lf 123158187999296))) (node (node (lf 11342585993) (lf 103916265447589) (lf 121510599237843) (lf 69827176546366)) (node (lf 2214780949) (lf 139101174472877) (lf 139103322218715) (lf 3227955)) (node (lf 99517145063557) (lf 14295867589) (lf 15839543460) (lf 1335363)) (node (lf 4094009381) (lf 14832771277) (lf 15906513073) (lf 1925187))))) (node (node (node (node (node (lf 286727) (lf 16912449603) (lf 286727) (lf 286727)) (lf 12685025453) (lf 8707854109071898083468) (lf 140753461969072)) (node (lf 112709673787525) (lf 846777897163571348) (lf 990910679573217476) (lf 141304358887615)) (node (lf 2147663892) (lf 1135011022429913260) (lf 139103053717709) (lf 3326271)) (node (lf 12148056197) (lf 14295867589) (lf 61029942616135) (lf 14362632278))) (node (node (node (lf 2483101701) (lf 136353804124246) (lf 2483101701) (lf 2483101701)) (lf 16040468655) (lf 13893165199) (lf 2039929)) (node (lf 7674638247921714299016) (lf 16711622837) (lf 999917878962077846) (lf 17249050873)) (node (lf 414364153214566412) (lf 140200686117039) (lf 123710025195735) (lf 3293521)) (node (lf 1384489) (lf 14027382981) (lf 1925227) (lf 11274838056))) (node (node (node (lf 1105927) (lf 16913358972) (lf 1105927) (lf 1105927)) (lf 106114751783057) (lf 1712333) (lf 16980598971)) (node (lf 172051) (lf 16845873339) (lf 6376087635) (lf 3260675)) (node (lf 6510092321) (lf 35738289143840) (lf 9371954918371161194702) (lf 3252619)) (node (lf 97318121808009) (lf 876621) (lf 16980484269) (lf 123157382692916))) (node (node (lf 1122313) (lf 1482931) (lf 14295916691) (lf 139104127525053)) (node (lf 1237015) (lf 68723839311917) (lf 53332555767885) (lf 3227943)) (node (lf 1368227) (lf 1597507) (lf 9445746397716005191840) (lf 136349106503696)) (node (lf 1417379) (lf 1679437) (lf 16040714415) (lf 138551351017536)))) (node (node (node (node (lf 1106053) (lf 117661971955796) (lf 1106053) (lf 1106053)) (lf 15906218149) (lf 7449747535) (lf 1007667)) (node (lf 13892722831) (lf 12416606375) (lf 990910679573102740) (lf 1153061708313116862)) (node (lf 1269787) (lf 69823350956079) (lf 1135028616763703500) (lf 3293509)) (node (lf 56627600613383) (lf 56630687948871) (lf 468430992672604198) (lf 15436374118))) (node (node (node (lf 4630683653) (lf 15033262176) (lf 4630683653) (lf 4630683653)) (lf 16040583343) (lf 8781650092566125265038) (lf 140754200232120)) (node (lf 1204243) (lf 106115288703145) (lf 136903762043093) (lf 17249050817)) (node (lf 855771900466610318) (lf 17114325179) (lf 140202833862871) (lf 3342687)) (node (lf 57727649128457) (lf 14027382921) (lf 1007723) (lf 123156577386536))) (node (node (node (lf 2617368583) (lf 139654620758136) (lf 2617368583) (lf 2617368583)) (lf 11879686313) (lf 15101206673) (lf 9372081034554964132026)) (node (lf 172037) (lf 9224227824150620029082) (lf 14832853147) (lf 3211529)) (node (lf 53330676293649) (lf 106115691323553) (lf 53332622934096) (lf 9663963152)) (node (lf 792726454291169416) (lf 876635) (lf 15906480301) (lf 136351522422836))) (node (node (lf 2751537157) (lf 1466515) (lf 8043744303020015894674) (lf 1139548160517701820)) (node (lf 1237139) (lf 8389107765) (lf 6510321741) (lf 3195179)) (node (lf 29140078370853) (lf 811075) (lf 1859683) (lf 11275624488)) (node (lf 1925295) (lf 5436448781) (lf 17248936173) (lf 14362001475)))) (node (node (node (node (lf 1335431) (lf 15772319828) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 7449862223) (lf 67076786634802)) (node (lf 26939175837705) (lf 12819161239) (lf 51682885648454) (lf 141304359002337)) (node (lf 14698373275) (lf 1432213954964701230) (lf 69825498701915) (lf 3342663)) (node (lf 127005338443943) (lf 14430101703) (lf 127008828350631) (lf 16643981347))) (node (node (node (lf 11074084997) (lf 139653010145376) (lf 11074084997) (lf 11074084997)) (lf 35737416622121) (lf 1513254010252525584) (lf 8523849851)) (node (lf 10134659219) (lf 1531963) (lf 15101272277) (lf 141303956119745)) (node (lf 999903581619536014) (lf 17114325167) (lf 17114603743) (lf 3178861)) (node (lf 468400752277372936) (lf 14564335753) (lf 2056427) (lf 136350717116456))) (node (node (lf 10134560903) (lf 12953460905) (lf 5839167571) (lf 68727664771132)) (node (lf 5704425477) (lf 68723839311931) (lf 9224371956933029675162) (lf 3244315)) (node (lf 123708011454609) (lf 141300197695665) (lf 53332488618016) (lf 105562780467216)) (node (lf 385069) (lf 1794253) (lf 69826438291503) (lf 13087801408))) (node (node (lf 11342520455) (lf 32988906012692) (lf 50583239802900) (lf 69827243663423)) (node (lf 14429642887) (lf 139100906021045) (lf 8389369941) (lf 3326251)) (node (lf 99517413531813) (lf 1859779) (lf 15235326117) (lf 12886237248)) (node (lf 3288703013) (lf 7315628109) (lf 16040730801) (lf 15435874371)))) (node (node (node (node (lf 873787397950718084) (lf 123159664394326) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 14966989007) (lf 1859795)) (node (lf 97317584773263) (lf 104465954029718) (lf 118211661586583) (lf 141304358969537)) (node (lf 6241624085) (lf 12953575599) (lf 69825364451415) (lf 3293515)) (node (lf 11745419399) (lf 14430036103) (lf 127008761233574) (lf 17046683683))) (node (node (node (lf 13221601413) (lf 139653412798566) (lf 13221601413) (lf 13221601413)) (lf 35737416572945) (lf 15101206735) (lf 8523833403)) (node (lf 14161207443) (lf 4228341811) (lf 1117015867454570708) (lf 3187075)) (node (lf 532513) (lf 35738356162593) (lf 140202699579599) (lf 3244399)) (node (lf 92919941079177) (lf 118760544960648) (lf 2072813) (lf 12080144436))) (node (node (lf 11208417415) (lf 1466419) (lf 5839151123) (lf 141304224768189)) (node (lf 117110136283283) (lf 35738221977645) (lf 6510321755) (lf 3227941)) (node (lf 319523) (lf 9445602264933595545760) (lf 123709890961617) (lf 123154966773776)) (node (lf 876591) (lf 1925327) (lf 16040911055) (lf 126456722931776))) (node (node (lf 756683911430455428) (lf 103916265447573) (lf 119311307530389) (lf 69827176415294)) (node (lf 1543675913) (lf 139100905971885) (lf 139103053766869) (lf 3277107)) (node (lf 12148088997) (lf 1679557) (lf 15168209060) (lf 1597603)) (node (lf 3020201997) (lf 15906513101) (lf 140753462198480) (lf 1597547))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x41a320c5af0c81 0x99c14d485381b2 0x215e31b867e90ab 0x11d242cc4570931) (w 0x7ca42dc6530c1a 0x19fa18ec31d064e 0x36413b485d8c1a 0x218629f84a090bf)) (q (w 0x218e035806f0019 0x1a22432c6210b39 0x16fc33448678c36 0xf92435c64510d3) (w 0x1262436c5350a56 0x190c334486f8c2a 0x21ce22b847690e3 0x21d62968397094d))) (q (q (w 0x21de07083830915 0x185417080d104ed 0x9bc136811890f3 0x1ba63a086e88233) (w 0x206a43dc5bf0fa1 0x1aa43ee487d8b7e 0x1adc3f3487f8d56 0x1f9a440c87f106a)) (q (w 0x7ca441c83502aa 0x1f0a18dc31b064a 0x1f62192c7cf0976 0x221e3f288858976) (w 0x222632186990cd9 0x222e34f86930fcd 0x222c42886ab0fd1 0x223e2df8870911b)))) (q (q (q (w 0x1ee2448c7e70fd2 0x1c6a447c7bb111e 0x190c33648938e96 0x225e17d8888912b) (w 0x55429b86a50acd 0x226e349862a9133 0xa7a44ec39f00c9 0xcd414d489f866a)) (q (w 0x228e2df857a9143 0xe74452c19b0b3d 0x22a645087e8914f 0x19ea455c39d0949) (w 0x22be24b88ad8c1a 0x19aa458c37d090d 0x99c45048b38c86 0x22de1cf84a6916b))) (q (q (w 0x7ca45cc647059d 0x19ec18b48bb849a 0x19c245ec60f04c2 0x1cb438f48bf8b7e) (w 0x23060f183d10dea 0x16cc461c5e503e5 0x231e17a82fd118b 0xa1a464c1990539)) (q (w 0x22ba465c0df04d6 0x7a20ac4150832 0xc2c14d4419873e 0x233617d866c915f) (w 0x1bde0f186cd0ded 0x233e1908199053d 0x7ca468c64703e5 0x201400f48d3840a))))) (q (q (q (q (w 0xe7c25248058f32 0x235e28d855491ab 0xa7a46cc26f003d 0xcb40f948db832a) (w 0x10661b98418865b 0x23760b2816703a1 0x17fa46fc45708f1 0x188c14e48e18b7e)) (q (w 0x2396282856291c7 0x11e2473c5bf0c01 0x1bd40f148e98c2a 0x23ae21285ec8deb) (w 0x66c1d088d90539 0x23b612b836291b3 0x23be2e3824f0c11 0x23c60b381690539))) (q (q (w 0x195a479c25703a5 0x1f6a47ac4f105de 0xbbc17088290d56 0x119420283e491ef) (w 0x624020848b091e 0x15ec2bf81bd041e 0x18c441281670702 0x23ee31882a711f3)) (q (w 0x15f247ec3810915 0x19c1e148ff8b72 0x136432b49018862 0x2416266850c9207) (w 0x15ea483c6370cad 0x195a1fdc3fb07fe 0x1a7c40e49098c6a 0xb8c483490b8fb2)))) (q (q (q (w 0x243e11f875a921b 0x15fa269c4d30a8d 0x11941f245478702 0x123c02085469223) (w 0x245632686249227 0x9d248bc0c504f5 0x183c32b491985de 0x12ec15386309237)) (q (w 0x247e30a8276923b 0x1cf2490c51b092d 0x1764449c3d11126 0xd2a492c30f1247) (w 0x190c344492785c2 0x24ae3a386c29253 0x15ea496c00d0de2 0xbfc0f9492f86f2))) (q (q (w 0x24ac38e493185ee 0x24ce1e8800d1257 0x24d614d81190271 0x1a4249bc5b90ca9) (w 0x13c42ab49398c3a 0x24ae49583d09277 0xa2249ec2d10ca9 0x16e42bd493f84ce)) (q (w 0x250e22b89209283 0x15ea4a2c37908e9 0x5fc2be49478b96 0x1b2e36686ca9293) (w 0x11ea061c26b0185 0x23fc32946cd818a 0x25362dc86529297 0xa1c195820b03e5)))))) (q (q (q (q (q (w 0x253e13388550512 0xa6a4a8c26d0c49 0x24bc23a49538642 0x255603c83c2925f) (w 0x1c2e35f870b06f5 0x7ca4abc3d10e32 0x18dc329495984da 0x2576289849692b7)) (q (w 0x11da4afc6450c49 0x258e275896181b6 0x15fa4b2c9410ca5 0x8d41a5496786f2) (w 0x25ae0a6855292d3 0x11dc06c861504f1 0x25be171865692db 0x180420e85c907c9))) (q (q (w 0x17fa4b8c3730c0e 0x18aa4b9c6070412 0x5341a34975895e 0x18aa4bcc2e312ef) (w 0x250432a497b8976 0x25f6171834a9283 0x18ac4bfc3ad0c0d 0x8241d685fe9303)) (q (w 0x192c0f9862b1302 0x18b24c0c68b0b6e 0x59c0d089810522 0x192c0f949818b32) (w 0x261625d880e9307 0x25fa442c8850c55 0x189c19282e312d2 0xa9c442814d0b32)))) (q (q (q (w 0x2072442c62b0556 0x2214316497f8976 0x261e2188556910b 0x1b0e36286c30019) (w 0x183c362c16d1295 0x13a4171827704f6 0x2626155862c9297 0x26042cb894b0fd2)) (q (w 0x15ea4a5c88501b2 0x88c1ae4405880a 0x13a44b6498b8452 0x165c362888501b2) (w 0x252c31b888509d2 0x252e16886568d8b 0x1f144c6c0d310e5 0x42a4c7c4e9073a))) (q (q (w 0xa9c4c7499180e2 0x1b1644286c50c5a 0x1d12442c4691229 0x39c083498f8dee) (w 0x26561f986529327 0x16f24cbc1bb0b05 0xf4438c86bf0e6e 0x6844ac829a9333)) (q (w 0x99c142499b82ce 0x267e1648624933b 0x59c0f9899b04da 0x65c0f949a18342) (w 0x268e185867c832f 0x78a4d2c0d908f5 0x60c4ce492d925a 0x26a6153893e934f))))) (q (q (q (q (w 0x25b24d5c14b0aad 0x5b44b349ad81b2 0x259e06c89ad08f6 0x3644d7c60f04ed) (w 0x1e8c4b7c96f05c6 0x13a42ab49b18f4a 0x26d637881e29367 0x26de23b860d0ca5)) (q (w 0xf424dcc13b0219 0xbcc0f9471d8e3a 0x26f630686569377 0x1a9c42849bf88ea) (w 0x23a413c49c18d36 0x271606c810c9387 0x155a4e3c041050d 0x34c23d49c989d6))) (q (q (w 0x82c14349cb89d6 0x273e0c189a0939b 0x18924e8c0d904f1 0x267232fc2850cbe) (w 0x1c408649d3854e 0x275e153885493ab 0x19fa4ecc5cd0af9 0x1af400649db8c1e)) (q (w 0x13ac23b46bf8d7e 0x2ec05b89ce93bb 0x274c1438041003e 0x211c15382670b2e) (w 0x273e1b9816700c6 0xb1c4eb80bf0c49 0x60c00f81f30586 0xea44e7857f030e)))) (q (q (q (w 0x68415382670c62 0x165c031816706e6 0x1c2c35e49cf908e 0x13ac43946bd801a) (w 0x1f444efc0d90e17 0x273e1ce8829139e 0x154a4f0c4eb0aa5 0x39c24e49e38282)) (q (w 0x279e06c887293cb 0x1a444f4c5130aa5 0x39c18589d693d7 0x260e2db898293db) (w 0x11da4f7c4e90aa5 0x115c27489f181a6 0x27d629e869093e7 0x20ac31b88f70cad))) (q (q (w 0x13a44b787db0d3e 0x23de1ce86c513e6 0xea423b860d12c9 0x13a42cb82a70c62) (w 0x273c4f988f70f8a 0xc4247bc0d3073a 0x1c6c3a589658e06 0x250c44649cf87a2)) (q (w 0xe74328838d0fb6 0x259a4f9c8f70d56 0x9b416749678b2e 0x259e275896693ef) (w 0xe343e289430fa5 0x39c06281069287 0x27ee22b849a93f3 0x7cc17f818313a5))))))) (q (q (q (q (q (q (w 0x27ec07389d70656 0x115c490884b0342 0x259c4a18167071a 0x27f61ce88f70d26) (w 0xf924ffc0d313b9 0xeb41d48399080e 0x191432d865d041a 0x2684312865f0c62)) (q (w 0x27fc22a8267054e 0x259c4a1859706e6 0xe744fe8693104a 0x27cc0a6899311ee) (w 0x190c345465b81a6 0xeb42cc88e08cbf 0xeb647b865b0c56 0x261232dc2ab0fb5))) (q (q (w 0xc344c748f7873a 0x19ec33f82210bb2 0xea42e8857a9287 0x7cc322837307ca) (w 0x4322e8c5b70c8e 0xe642e8496781aa 0x146c24b84550c4a 0xa3c3158597071a)) (q (w 0xeb44bf862d02ce 0x684148865f0c56 0xeb447b85990c5a 0x21e449045d18c56) (w 0x1f0c1ce880f071a 0x1aac3ec8693103a 0x203a43cc3ad0ba2 0xa9c43c497f873a)))) (q (q (q (w 0x12744f6885c90f3 0x1b0a4c2c51b1242 0x78c00f86f10042 0x268414d81f504de) (w 0x3ac185830d061e 0x217422a845f01ce 0x23dc28d8921093a 0x18c0b3838d06e6)) (q (w 0x20543f587810b2e 0x18c4349881d102e 0x174435587d910f2 0xe6447d46f1875a) (w 0x1bc243cc59706e6 0x22c41f248fb8976 0x197631286450cba 0x16dc32e49119222))) (q (q (w 0x21e449084550c4a 0x18c4147839d0732 0x165c1c6837311f6 0x7a43cc5d10de2) (w 0x119c283837d1226 0x18c4147865d1222 0x21e442583990976 0x165c031816706e6)) (q (w 0x174637885d10d26 0x146c32ec4d913c5 0x21e625d86308de3 0xd2a47dc38b0afd) (w 0x146c2a94911829a 0x53434d881d131f 0x206c362897f09e2 0x27b62e883ad123a))))) (q (q (q (q (w 0x1f6415888f70c61 0x23de1d6891d13da 0x27b4485838d1309 0x174448e881b0d8a) (w 0x1a4247bc8f7075a 0x2616289890b866a 0x8ec4a1840f0aa9 0x1e042c2867b12fa)) (q (w 0x1ad43ec814d102a 0x146c34d881d0c6e 0x66c3d5869b103a 0x206c36288f70f86) (w 0x24da362c5d1075a 0x1b144bf493785c6 0x246c13b43ad875a 0x25fe12f82768d8b))) (q (q (w 0x27b623286490c4a 0x15f24f9c2e304ed 0xbbc13b41bb8376 0xe344f249fd81a2) (w 0x27fe30a892093cb 0xa6a47ac63711e9 0xaac43c4a0184be 0x1fa2502c3ad1407)) (q (w 0x27aa502ca0511ea 0xa4427882ef1212 0x28140a084bb0c62 0x1f9a484c3ad0b32) (w 0xeb42e889091406 0x27ae1c083c29213 0x19c038876908a2 0x34425d814d021a)))) (q (q (q (w 0x66c3dc8909075a 0xe042434a038ba2 0x1eb428d87ba940b 0x28261978690940f) (w 0xf941be8405090d 0x1f4c348861b0c92 0x1f3425d85130a36 0x1ef40a684f10aa6)) (q (w 0x16642cb83730f8a 0xaac1ce839911ee 0xeb425d86310522 0x202c4958862880b) (w 0x27b450388490f3e 0x14641e1837d07ca 0x3a426483ef0862 0x49c2ab855300ce))) (q (q (w 0x23d40868107024a 0xdcc06884f111f2 0xab41ce88f70b2e 0xe6448482e3029a) (w 0x10141d684bb0c62 0x248434d884a824b 0x16dc412862508aa 0x25ec2cb838d024a)) (q (w 0x12ec318828f073a 0x280c3e84125875a 0x4962e888f7024a 0x18921d6c4630945) (w 0xd2a165c2cd0596 0x192c50442cd847e 0x101617c89ba87df 0xc12264c1870511)))))) (q (q (q (q (q (w 0x19622cbc1e503da 0x2fc23745d18b72 0xc0c0f4830890c7 0xc26038875e8607) (w 0x23de26c813b0ad1 0x18b247cc4bd0c55 0x5b413d4909854e 0x20da4ddc57f1257)) (q (w 0x2606092898111f2 0x237a4f6c13f0695 0x1acc41b4a0381b2 0xf0a504c981024a) (w 0x1a6c5044a0b806e 0x118c24549819302 0x283617489ec9413 0xcac07781130271))) (q (q (w 0xbbc27b8656941f 0x284e27b88729423 0xffc3004a1581b6 0x12f431843ff8c0e) (w 0x10144d381f2942f 0x200443186249433 0x218e2db83e30b6a 0xd8c1af82470809)) (q (w 0x28760698a129437 0x18ba50fc4f708ed 0x15cc2cf4a218972 0x99c4e389d29447) (w 0x11a429384a0938f 0x289e23584a4944b 0x39c0824a2981e6 0xc8c297868c820b)))) (q (q (q (w 0x28b605b82869457 0x28be17d88470809 0x22a2518c5370d19 0x34c50f4a3381ce) (w 0xc6418f8a18946b 0x18c14e4a198532 0x175c4604a3780c2 0x15cc2ce4a398baa)) (q (w 0xa6c11481a49477 0xd8a51ec62311c6 0x11142b64a3f8492 0x19ea521c5051483) (w 0x1f344364a458c6e 0x14c42b5486d8f82 0x10fc296856a948f 0x292e26c848e9493))) (q (q (w 0xd7c1b282510635 0x293e0468232949b 0xd92528c0e70535 0xc9c18e840504a2) (w 0x7ca50dc1571436 0xd9418c831f04a6 0x68414c4a5386be 0x295e27b890694ab)) (q (w 0xa6252cc44d0c0d 0x12ac1d64a5b8646 0x297e2e9859a94bb 0x19aa515c6a51455) (w 0x8944694a618b7e 0x298e02d859e91a7 0xa1c146826911a5 0x18841444a6586ca))))) (q (q (q (q (w 0x1b2e365800c94cf 0x1012534c52f094d 0xc7c2024a6b8492 0xcb2536c36506c6) (w 0x8b414c432d8666 0x2154114829c94df 0xe3424b4a7184ce 0x27364e6828894e7)) (q (w 0x215253ac52f0945 0x18d43374a77865a 0x253e538894e94f3 0x1a2a53dc32310a9) (w 0x3c0724a7d9306 0x17c14c4a7f802a 0x2a0e28184889503 0x2a162e0837f0af5))) (q (q (w 0x7ca543c2271305 0x297a544c2fd05ea 0x36c50f4a5f871a 0x7940f683069517) (w 0x2a3630e868a860f 0xa7a547c5730b35 0x18dc33e4a918642 0x1a342f289829527)) (q (w 0xba441e4a958d1e 0x29b45358a52952f 0xbe4129836494d7 0x19a430c858094db) (w 0x7cc197868c9533 0x16c43354a9b9306 0xd7c1438a650c3a 0x16dc3274a6585f6)))) (q (q (q (w 0x17b62d985ec8c9f 0x11ba1d2c3730749 0x12c443a446f86ea 0x6960b381a490eb) (w 0x23aa0c4c1650311 0xa8c53d48eb8b66 0x234e0b288d294f7 0x6422dec5a90b79)) (q (w 0x57c0c9419182be 0x9960b082648327 0xdea230c36d08c1 0xdac1c9437b86d2) (w 0xe561b583948727 0x17622edc5ab0bb5 0x16b42b845d98b56 0x5ce0ae81728ae3))) (q (q (w 0x233a0bac15d02e9 0xa9c4e348cf81ea 0x2a761568630938f 0x25c254fc4b50c61) (w 0x1a9450d497183d6 0x23661b988d89437 0x28e220ac5210829 0x1b240064a398b56)) (q (w 0x1b06360800c8d93 0x78a006c6c70019 0x1bbc0f146c78dda 0x78e37981e28ddb) (w 0x992377c6fd04c9 0x1bec13246f38dfe 0x99638082648df7 0xf4237ec71907a1)))))))) (q (q (q (q (q (q (q (w 0x1c7c1e846ff8e36 0xf4639083d08e03 0x15c2230c72908c1 0x1cc42b847198e66) (w 0x19063a686408ae3 0x1b1a369c7490da5 0x1d2437e46c78e92 0x1b763a586dc8dfb)) (q (w 0x1bb2360c74b0d81 0x1d2c37d46ed8e96 0x1bfe3a586fe8df7 0x15c2230c74b08c1) (w 0x1d1c36f45718e96 0x1b9e3a386e68dbf 0x1c4a386c7470e19 0x1d1c37747138e8e))) (q (q (w 0x1c663a387188ddf 0x78a006c7410019 0x1cb436c41e38e82 0x1c3e396870e8db3) (w 0x1c9a38ac72d0e29 0x1cb4364471b8e5a 0x1c0639687008d93 0x1b8a383c7090e0d)) (q (w 0x1c2437546e38e12 0x1c26400801e8dd7 0x7a1edc3db003d 0xdc400f437586ea) (w 0x1c7e3bd801e86e3 0x7a390c7ff003d 0xdcc00f436786ce 0xdde1bb801e86e7)))) (q (q (q (w 0x7a1eac3d5003d 0x1ea400f43e187c2 0x1ca63f6801e8e4f 0x7a396c7d7003d) (w 0x203400f47319012 0x1d063f8801e8e67 0x7a3a3c7f9003d 0x1f0400f47498fea)) (q (w 0x7e3ac801e8e97 0xf9200ec01d07c9 0x4c1f2474d8efe 0x6600c83e48027) (w 0x1c221f2c7950e99 0x56c38f47098f2a 0x1c863c987208e3f 0xdda1b3c77d06cd))) (q (q (w 0xaa4467437782d6 0x15c60b185708e9b 0x1c9a38cc1630e31 0x1e0c39447278ede) (w 0x1cb63bb872c8e53 0x1cca398c79d0e61 0x1e1c3a047338f42 0x1d1e3c787468e83)) (q (w 0x1d2a3a4c78b0e91 0x1d4400f474b8ee6 0x1d464cd829e803f 0x1d6613182611259) (w 0x1dee13d827702e2 0x20123bfc44d13d5 0x210c0098019003a 0x11341c283c28f53))))) (q (q (q (q (w 0x191c12783008f83 0x16fc33886690c12 0x170422585fe8faf 0x1fc6108866c8fdb) (w 0x192c4e68305050d 0xcb414d47f58c3a 0x1ffe22683c08ff3 0xa22400c5dd0c01)) (q (w 0x2036133880982fa 0x233e471819906e9 0x16724cdc43f0ac5 0x2a862ee89cd8336) (w 0xc7c1b14aa38ae6 0x29345448247154b 0x2aa60208284954f 0x2aae22d84591265))) (q (q (w 0x2342474c8e904ed 0x2346338866d0412 0x24b60c6818f1259 0x2152556c6430d19) (w 0x62c0d94aaf81f2 0x91c0f94ab182da 0x33c086425184a2 0x57c0ae81b29567)) (q (w 0x3b400686d4956b 0xa8c07c8952801b 0x4ec4c946d584ce 0x2ade28b855292a7) (w 0x77418a4ab989b6 0xa8c4ce41dd8626 0xc56323866c8627 0x150c55dc3291559)))) (q (q (q (w 0x137c55b4abd8d32 0x2afe28388b0956f 0x2b062a0853b0f51 0x1cb2561c0c70d91) (w 0x2b160098019003a 0x212c00980190e65 0x2b2634c8aac958f 0xd82565c4d908ed)) (q (w 0xa8c1ad4acd8652 0x2b46151829a959f 0x1cca567c321159d 0x3dc45b4ad381f6) (w 0x16bc32a8844916f 0x3142444ad58b52 0x2b662d7865295af 0x235256dc4ad0911))) (q (q (w 0x150425348d581ee 0x2b7e31d865695bb 0x3dc4024ae185ba 0x86c33e4ae381e2) (w 0xda423a4ae58432 0x86c3404ae786da 0x1a644594ae98432 0x2bb6062810c95d7)) (q (w 0x2ab2577c2670515 0x2bce34a8af1866a 0x1c8a566c6a31599 0x1282391c4370dfa) (w 0xa8c1434af5873a 0x12b42514af784ce 0xcc45274af988c6 0x2bee34a8928949f)))))) (q (q (q (q (q (w 0x26d257ec6951559 0x2c0615f8aff8dde 0x59c2d9822d1261 0xd7417c8a949607) (w 0x2c1635182a30646 0x2c1e07d80f30e61 0x196256cc5a915b1 0xb5c56f4b0983f2)) (q (w 0x2c2e0a88acc95bf 0x432586c5430fd1 0x162a587c06f01ae 0x2bda588c411082e) (w 0x150c3464b1385f6 0x1fa458ac643066a 0x17743034b178fce 0xa8c17d899c9633))) (q (q (w 0x2c6c53d88509637 0x2c7e191835c963b 0x2c8638e80c70d85 0x2c8e40386af0fa9) (w 0xc6a56dc46315b5 0x16ac33d4b258b8e 0x18fc33f4b278b5e 0x1abc3f44b29861a)) (q (w 0x1a8c4284b2b8d2a 0x180a595cb2b0fce 0xe742cd4b2d88a2 0x19ea598c5dd165f) (w 0x2cce28e8555081e 0x2b4259ac30d068d 0x1141b84ad184ce 0x32c0598476966f)))) (q (q (q (w 0x2c260fd8b089673 0x22aa59dc5dd0d21 0x1cc2455c463095a 0x1e745174b3d81c2) (w 0xc2c33f4a2f85f6 0x2cde0b28b36967f 0x129a5a0c0f90541 0x2b125a1c0e70a26)) (q (w 0x18fc33e4ac58fc6 0x2d162f189288c7f 0xbfc5a3c5c71165 0x2d2e1b8848a9693) (w 0x22525a6c5d31345 0x741b948958d2a 0xfa41f6885a969f 0x2d4639c85bc90b7))) (q (q (w 0x18225a9c7450bb1 0x195a592c361164a 0x17742ce4b558c72 0x2cd616b8b3496af) (w 0x2d6611b823b0de9 0x16725adc30f0691 0x2a525aec5e10342 0x1a8c1918b0504a6)) (q (w 0x4c00c8740960b 0xc5a5afc825003a 0x186434847058e0a 0x2d8e06f88fc96c3) (w 0x1a545a4832d0d19 0x62c0da4b498c86 0x2d9e59488c096cb 0x7ca5b4c45908e9))))) (q (q (q (q (w 0xc7454a4b6b8656 0xc7453e4b6d8d46 0x29f635182530492 0x2dbe12d815106c1) (w 0x96c22881511649 0x118c57a4b258d5e 0x174c33d4af5895a 0x2b409580a696e3)) (q (w 0x2dce1ce83c0814f 0x2dd621d84470f51 0x19aa5bbc3dd0a19 0x171c3354b798c8e) (w 0x2cda5bdc1f31262 0x13c42a94b7d8032 0x2e0619b8a9496ff 0x13c45c1c2e90cad))) (q (q (w 0x147428b8700970b 0x147428b871c970f 0x212c00e8ac69713 0x2e2e30f84a8958f) (w 0x12225c6c4d90aa5 0x22825c7c463095e 0x10d42ab4b9181f2 0x94c12481f2886b)) (q (w 0x5a40b282849727 0xe5c1cf8b4e972b 0x2e5e06f8372969f 0xd2a5ccc46310ed) (w 0x257c1f24b9b85ce 0x2e761bb837302d2 0x2e7e22880790781 0x2e8603a84510781)))) (q (q (q (w 0x2e8e1e080390771 0xa1a5d2c0df0915 0x11ac1ba4aa99552 0x17142838870974f) (w 0x2eae1988a549753 0xa2a5d6c69b0c55 0x27a45b64baf890a 0x1faa5d8c35d05f2)) (q (w 0x2c442aa4ae795ce 0x2ece02983929623 0x16f41bd870f0e71 0x11dc101802f176b) (w 0x103c205858a976f 0xd2a588cb111773 0x65414c4bbb847a 0x1a442e9858c977b))) (q (q (w 0x2efe32b86350c16 0x19cc2cd89810b39 0x2f0617186549303 0x1a0e34182c90c9d) (w 0xf5e28883d70a15 0x18ca285c7370b79 0x16fc33745118d6a 0x2ac01980888c67)) (q (w 0x51c4f040338152 0x14d421c856a8113 0x2f0e21183a48153 0x29925e2c39d1451) (w 0x1ab43344a658d62 0x2f26281848e978f 0xbd45448b931549 0x177453e4a5394a6))))))) (q (q (q (q (q (q (w 0x2f362dc85829797 0x1822531c05914c5 0x17cc5754bcf8b82 0x197c2f28a8906ba) (w 0x8b42cc81a48be7 0x1a6432f4aeb80c6 0x294e3578a5297a3 0x1c9a5e9c6ab0c5d)) (q (w 0xc741af4bd580b6 0xb442e84bd794da 0x2f6621883bc8ba3 0x15f25edc4650919) (w 0x16725eec5c30306 0x15f2092c59b024a 0x1a6c3164bdf8ae6 0x2f8e2b9857a97c3))) (q (q (w 0x1c9a537c22f14dd 0x13225f2c0ef01ea 0x37c3934be781c2 0x68c5114be981c2) (w 0x99c54089d697d7 0x2fb6353862c9503 0x106a5f7c05f0349 0x118c2434415882a)) (q (w 0x2fc601e80a28837 0x28125f9c6d5140d 0x88c0d24bf5896e 0x2fe6281867097ef) (w 0x2a9a5fdc44d0c11 0x14542a94aa782ae 0x2c241a54bfd89ba 0xd642b24bff85ce)))) (q (q (q (w 0xd6629684390ac6 0x3006258844d0ad5 0x131e26184c708ed 0xda41b680d908f1) (w 0x301606984789807 0x1892603c36906da 0x18dc30b4c098ae6 0x121c02184889817)) (q (w 0x303e0a08106981b 0xba452b4c1181a6 0x30560a085569827 0x50460bc0d1020d) (w 0x306e0a681069833 0x1a3a60ec51b0111 0x12c42b14c1f8bca 0x78c3204c21889a))) (q (q (w 0x308e22985688c83 0xe642cd4c258d5a 0x1a222f4c5e9184f 0xdac4904c298bba) (w 0x15cc5974c2b86da 0x178c299868e985b 0x36c1708276985f 0x30ce10781889863)) (q (w 0x30d62f185450d1d 0x173432182fd0cd5 0x30e636f8172986f 0x41a603cc070fd5) (w 0x11042b54c3b81a6 0x128c21184a4987b 0x310625784a2987f 0x19c2621cc030fd5))))) (q (q (q (q (w 0xac41434c458b96 0x311e61587f28563 0x312624484010915 0x162a625c23f0691) (w 0xb141824c4d8ba6 0x128403084a2989f 0x314e23184af18a3 0x12cc62ac6b30c55)) (q (w 0x31662df857c98af 0x316e1b6836b092d 0x38a62ec27d0af9 0x15ea62fc00f002a) (w 0x12b455f4c618702 0x6742cf4abf88c6 0xd1a631c3a10ae6 0x319e1748c65827e))) (q (q (w 0x19a2634c531116d 0x1822635c5bf09b2 0x89c2ff4c6d84ae 0x31c606989d498df) (w 0x2de2639c1430695 0x8943024c758b7e 0x31e623388fc98ef 0x1a3a466c6b11199)) (q (w 0xdca63dc41f0842 0xe041dc4c7d98a2 0xdbc1b68c0a98ff 0x320e30d86689903) (w 0x155a642c2e304e9 0x190c5304c8789b2 0x322e21d86069913 0x1824646c4210c01)))) (q (q (q (w 0x32461688346991f 0x240608689010aad 0x31fe1cb843b18fd 0xeea649c5e70c01) (w 0x31ec3024c95883e 0x106e1c0841a992f 0x3266234853b0945 0x15ea64dc4690945)) (q (w 0x30cc2bd4c9d8c3e 0xf0a619c61f0afe 0xb841a34c9f889a 0x328e19a82a09943) (w 0x1ff43be832d0ea1 0x329e35688be994b 0x185c654c25f0541 0xdb418586771957))) (q (q (w 0x1a54334467786de 0x121a656c6430b7e 0x66c14e4caf8a06 0x32ce26c866e9963) (w 0x622299c5331689 0x9bc1b3420d841a 0x22940c082a10742 0x83c65282b5037a)) (q (w 0x2d162b9857f0af6 0xb8c16f82150c81 0x185c13a81f3057a 0x1ff43be825f04da) (w 0xdbc3fd877906da 0x6f415a42bd879a 0x83c15e829b0542 0xce42bf857b02da)))))) (q (q (q (q (q (w 0x62c2c942bd84e2 0x188434882a10ba6 0xf361b7836b0c32 0xcd45a287f7057a) (w 0xce4490880b0702 0x125c28980e704e2 0x1fbc1b5836d0936 0x190625b87f2857b)) (q (w 0x300c3f58627057a 0x19d4485880a857b 0x19d62e985130c6a 0x2c041a382bb15fd) (w 0xaee00587fb0ef2 0x8ec1a48677062d 0x1bec37487030322 0x2415d81d90de6))) (q (q (w 0x2610f818b0016 0x1fcc23c84b70fd5 0x185c004814d01fa 0xdac2c5858f0cea) (w 0x39c1b7836906da 0x146c32087ea8013 0x2284062880b08f2 0x1e9c152817f127e)) (q (w 0x125c07380090b46 0xda41b6836b0936 0xaf43df82670fde 0x76606988de8013) (w 0x1fcc25b821f8fd6 0xaee3f783691856 0x87e3f78369043d 0x260c1b38113059d)))) (q (q (q (w 0x60c0c3827d03e6 0x1ff43be85730a8e 0x68c10f833504ce 0xcd414d8ca30342) (w 0x99c07382bb1016 0x243fb82bd0f7e 0x1fbc1b6836b0936 0x87e15282868013)) (q (w 0x2215dc5bf0d75 0x5fc49f4009895a 0x30143f542bd854a 0x261b4836d0012) (w 0x1fda18bc3211591 0x2db21b3c573079a 0x1df42a3857b041e 0x328a1e6c3810ffa))) (q (q (w 0x162c0c585d31272 0xd9c1e646418b1e 0x39c289880b0642 0x1fcc24d84971242) (w 0xdac25684b70fde 0x301c00487d506da 0xd9e2b98b308013 0x64009801d0e51)) (q (w 0xe8c5d343cd902e 0xa1233ac4a70946 0x22ea33bc17f04d2 0x16c1d247798486) (w 0x1df61dc83c3084a 0x22ee1fb84c307a1 0x62249cc4b90c55 0x15ec1058ac9808a))))) (q (q (q (q (w 0x19a430c857d15ff 0x2c0635385bf117e 0x26fa5a2c5731149 0x37c0614ba789d2) (w 0x111400c4c0788ce 0xcb432f4ca58872 0x84416181f2996b 0x72a65bc66d0cd2)) (q (w 0x9da65cc041006a 0x173c2c047598eb2 0x32ee28088b08b9f 0x185a65ec51b10b1) (w 0xaf43b64cbf88aa 0x146c4f04cc18b46 0x247460e87809987 0xa1c05b871e923b))) (q (q (w 0x2dae0c18b6a998b 0x1c7a663c2a717d9 0x3d438f4cc981de 0x333609f81069997) (w 0x1e7a667c2a7142d 0x12d43c2891d0d36 0x333c3c489090c62 0x61c664491d854e)) (q (w 0x1e124d4c9a900be 0x3843c08a1301f2 0x26a406280b70e3e 0x286402f8cc70f36) (w 0xa9c133879102b6 0x2ef248ec91d0eea 0xde42c149a9863e 0x101463287749433)))) (q (q (q (w 0x29c43c8815b05a2 0x24744eb830b054e 0x1e440ad8b6a977b 0x29c41338bbd050a) (w 0x247648e89d7054e 0x20225b5c4d9120d 0x3ec464480981c2 0x2e662568b989193)) (q (w 0x33125d8c6a31761 0x4ec4fc4bbd9552 0x33160bf8b1a93f3 0x6d253cc4d914f1) (w 0x1d3c0ae815f00e2 0x1e440ad86b1154e 0x4fc033810c9993 0x81c3ba81d5199f))) (q (q (w 0xcac0f98285080a 0x3143c8815b02fe 0xa94133885514e2 0x5f401a81d0850b) (w 0xa9414b8ccb19a3 0x10145544297816e 0x65438f8ccd0eea 0x2dc14b829900be)) (q (w 0x1e440ad828501ce 0xa1606282a504ce 0xa5e28d814b0aa9 0xaf2665c2250399) (w 0xe042464285850a 0x241c66ac4d919a7 0x2c4c3cd8a570f02 0x180c2bc83bc99af))))))))) (q (q (q (q (q (q (q (q (w 0x19c1c6874f08a2 0x2ad40da858f047e 0x1db40b1815d02be 0x336466b877499b3) (w 0x1e5c66082d1050a 0x11441e14cd7923a 0x28ee0d08a3a99b7 0x8d45378cd90ee9)) (q (w 0xa24142876d156a 0x5045d84cd984ce 0x56c50d878909e2 0x335a50dc2350f22) (w 0x286c3cf8637197e 0xa2466c8b130f36 0x99c5378161050e 0x1c43a78ab5046a))) (q (q (w 0x1db40b1815d036a 0x8a6114815f050a 0x1e3250dca6f149d 0x1d3c50d81a10452) (w 0x2ad40da823500e2 0x1db4133815d02be 0x28ec3c64229850a 0x99c53782290b46)) (q (w 0xa143b6891d0f2e 0x286e596874e8453 0x4f44fc80a30e9d 0x1c7c01d8035020e) (w 0x3141158223033e 0x29c411480b701ce 0xc7c66687748077 0x29c4073803b0532)))) (q (q (q (w 0xee11480c504ce 0x163c033838d00c9 0x1d3c22883bc8453 0x244114810c93f3) (w 0x58c0af810701ce 0x37c38f813f033e 0x314151877501c2 0x24743cb85a30076)) (q (w 0x27e2048c2850eda 0x8fc0338379071a 0x2ad40da84790b1e 0x168c048878108ae) (w 0x1db40b1815d02be 0x3141518775050a 0x24648e87970076 0x1e34114c5e11475))) (q (q (w 0x288a048c09113f3 0x1c4c39f4a4f873a 0x163420985db0726 0x1c0af86730b1e) (w 0x1e5c2d181db02c6 0x1e142876d123a 0x181c1e084b10575 0x174c3a784510c06)) (q (w 0x8d411f8067071a 0x2ad40da858f0b1a 0x1dd40b1815d02be 0xa8c00387970b46) (w 0x1e14142876d123a 0xec04882290f1a 0x1e003878c8123 0x12c435d41db8452))))) (q (q (q (q (w 0x1d3c22886070782 0x8fc033838d0ba6 0x6d42c7858d046a 0x58c0ae815f156a) (w 0x8fc50d42bb8eea 0x1db42df8ab5046a 0x286e1518775050a 0xaea470c6ad11c1)) (q (w 0x1e5c66081db1436 0x1e14114878d0122 0xa143b6803b0546 0x57c2c685d3123a) (w 0x8a43c68cc102c6 0x76e48e87970122 0x1a8430b86370f3d 0x1e6c3c084bf08ae))) (q (q (w 0xef41e085bf0702 0x1d3c22886070c06 0x8fc033838d0ba6 0x6d42c7858d046a) (w 0x5740b0815f156a 0x3304114c49102c6 0x76c04882850eda 0x1e5c01d82a30eea)) (q (w 0x7201dc9f9123a 0x2cdc1bf846b12be 0x2462df857d0af6 0x144c0edc0f90951) (w 0x18dc30b867b08aa 0x174c2ef80910f36 0x2cc40d1859b0f3e 0x1e440b08a4f073a)))) (q (q (q (w 0x168c3c6857302c6 0x15ec26c894c8577 0x1e241c08bf513f3 0x115422b851b0f02) (w 0x1e7c31b86170cf6 0x58c0b085d30bba 0x193400e4a1b8ae6 0x60c2e0871f03e6)) (q (w 0xe042a3857b030e 0x18d430b84570f02 0x58c3c8815b02c2 0xe642ce81a30076) (w 0x168c3c685730b36 0xa143b6891d0f2e 0x144c485879e9763 0x115430b84970c6e))) (q (q (w 0x166c1c68bb10c4a 0x15cc0b181611436 0xaec3c285a30f1a 0x24743cb82850eda) (w 0x32cc23a4bb184ce 0x7cc3c0864708ae 0x15ec0c183790702 0x1e6c49885bf0afa)) (q (w 0x56c15d87851762 0x15cc01d82670f22 0xa143b685a30f1a 0x2ef215dc91d0f2e) (w 0x1014151826701ea 0x1e5e0ad803b0f22 0x2542456c8ad0931 0x185c2ca864d08aa)))))) (q (q (q (q (q (w 0x18dc1de801303e6 0x1e6c01f8087010a 0x1e240a986ad015a 0x3d438f88ad0a36) (w 0x17742ef879f01de 0x114430186090ba6 0x1e5c3ba82290f1a 0x1e440ad816101ce)) (q (w 0x2ad411a803b02c6 0x6d4038874f00ce 0x1db415d815d02be 0x27aa01fc91d050a) (w 0x21622b8781096e 0x24c433d8a790aa5 0x1e2435d851b029a 0x182401d879102b6))) (q (q (w 0x180c2ee879f0ba6 0x6d4038874f08a2 0x2ad411a815d02be 0xaec3ba82290f1a) (w 0x21e48e82850eda 0x1ab4056cc0b0f35 0x17743cf8087010a 0x1e3422886030c12)) (q (w 0x58c0b087750452 0x1d3c0338ab5046a 0x5740af81b500e2 0x2474142876d0576) (w 0x21466480ac810f 0x2b60b18161089e 0xa8c33f830b10a9 0x19ba2caca7b0f3e)))) (q (q (q (w 0x12643cd8101171a 0x165431a860d0c6e 0x1e7c05687890a36 0x21c151840514f6) (w 0xec3c8815b007e 0x6d4038874f00ce 0x1db415d815d02be 0x2f642aa403f850a)) (q (w 0xc4c1c681010af2 0x165430689210932 0x1e7c05687890a36 0xa8c202879714f6) (w 0x19c01d879102b6 0x57c0da80710e9e 0xa143b682bb02ba 0x16fc3cd4087807e))) (q (q (w 0x1c6c3a140ad8c6e 0x19ec59985d9086e 0x5342aa855307d6 0x260c35d41018a36) (w 0x56c22a80850c4a 0x144c1f7879e810b 0x21430b84970c6e 0x286c303859b071a)) (q (w 0x16fc2b981f30f36 0x8a43c684510b86 0x58401f80870eea 0x99c0b1879102b6) (w 0x19c55a82350076 0x24740da80710e9e 0x1db415d815d02be 0xd9c003403f850a))))) (q (q (q (q (w 0xfc3c280ad0f3e 0x2b4407d8bbc800f 0x83c042c1f30632 0x101415182670626) (w 0x21e0ad803b0f22 0x1e6c056c2e90ca9 0x1c04387750b7e 0x1e01f87850b72)) (q (w 0x12c40d180910d75 0x2dcc59885df1446 0x1e32043c39d0ae6 0x180c2e980870b1a) (w 0x1e440af84510c12 0x212043c23502c6 0xa8c20283130306 0x99c3c8815b010e))) (q (q (w 0x1c15d803b123a 0x1c43a7803f0f0a 0x57c55a81b500ce 0xaec142876d02ba) (w 0xee0c189d8800f 0xfe23184ad11f9 0x197a042c61f0a8d 0x144c34740878bba)) (q (w 0x18dc28d867a8123 0x57e2d1858c82b7 0x2d8a0b1c4b10945 0xbcc33b422988ce) (w 0x4f40864285855e 0x15e609d89e88577 0x29b4202831d147d 0xc8c476459597ae)))) (q (q (q (w 0x1c7e06882788cef 0x18aa3a7c5e31915 0x7523b6c4bb0d3e 0xe043be47758302) (w 0x1e162ee89808f03 0x25123c4c26d0531 0x1ab4434478d89b2 0x11d426c86328f23)) (q (w 0x1e5e34a8a608c67 0x18b23cdc2d106b9 0xb4448b479f855a 0x5740b0871e91db) (w 0x2a22003c0070ee2 0x107c2b6415d8bca 0x1dc628d896a82c3 0x245e22684b70ad9))) (q (q (w 0x2ccc205860d1241 0x229e2b988a6923b 0x180430484210bd9 0x17142258608928b) (w 0x1c661b787189303 0x2a022b8c36f0ae1 0x118c62049e9854e 0x286e2588c6893d7)) (q (w 0x21a51fc699186d 0x12b420d40878d2a 0x1dfe25b877e8837 0x2c2a406c2a51019) (w 0x12b463f4a6d84b6 0x22ee2d488ba94f3 0xd623fac6430fe9 0x2cac44843598962))))))) (q (q (q (q (q (q (w 0x29ae1518a6a9123 0x2a9a2cac6a30b29 0xf4c5bb4a818d62 0x2ad60a089e0954f) (w 0x216a2f9c6990be5 0x2dc513485b89e6 0x2c2e0bb8b1a944f 0x2cc626d84e707a1)) (q (w 0x2b0e00380cf1585 0x6d25b1c01d16f9 0x1af25b9c18f00d6 0x1a5c49446bd800e) (w 0x2df63508c2296ef 0x171c5d8c2550c11 0x2f5e5658668977b 0x15a25ecc71b0e71))) (q (q (w 0x190c3124c0b889a 0x171c17f8670986f 0x113425b85629883 0x31fe074849898d3) (w 0x125c074838f1265 0x1492499c00710b2 0x2124292c6ff0e56 0x3845cb472b9016)) (q (w 0x12341d48488972f 0x138423a4b97972e 0x1c36586bd07a2 0x13cc4ca84749917) (w 0x33060fb8174997f 0x7a664c4f10ed1 0x1d9400c8013003a 0x5860b0856699af)))) (q (q (q (w 0xa7a349c6931251 0x87a66cc3210552 0xb9c32b421f84ce 0x2eee0a48bba99bb) (w 0x19ea66fc39d1449 0xe5231ec63d0a3e 0x14844604ce18e2e 0x217a671c0070a3e)) (q (w 0x1a5c578485f84c2 0x339e2e6866899cb 0x154a674c61f0919 0x18aa1f5c55507d6) (w 0x1c4a14ceb8d4e 0x28e60038a389287 0x24b23bdc0070ef5 0x1c35f492d800e))) (q (q (w 0x1b0600386c08d7f 0x1b2a555c0071555 0x1c36146cb800e 0x1b2600386c88d87) (w 0x1bda37ac0070de9 0x1c4da46f7800e 0x1b1e00386c6936b 0x78a376c0070dd9)) (q (w 0x1c00641e3800e 0x2d9e0038b66801b 0x2d62460c0071181 0x1c5904b59800e) (w 0x1e00387589643 0x1e7a3acc6a71035 0x15cc4e64ced8d4e 0xa740ca81f2939b))))) (q (q (q (q (w 0x180a677c61d0c8e 0x1d22678c20f040a 0x20c400e80130032 0x171422385fe99e7) (w 0x33de36583d099eb 0x128a67cc14716fd 0x182267dc46b01e6 0x33fe2268cfd8b7e)) (q (w 0xeea0aec15d17a1 0x3124606803507fa 0xdc0e64d0186fa 0x18743344d0383a6) (w 0x65e0b381969a0b 0x183c31b82770fa5 0x78c3824d078cae 0x1c16152899c83c7))) (q (q (w 0x6760ce83a30b3d 0x267628c85150e39 0x256210dc21b0bb1 0x1fe614f87f9032a) (w 0x256627b80db0d89 0x2022684c32d0d21 0x3842464809854a 0x186431082ce9a17)) (q (w 0x16cc22685fe9a1b 0x13a423b4d0f8b62 0x16d42d88c609a23 0x1674031859a98c3) (w 0x1c22689c5b50b66 0x2aa414386250176 0xe5268ac5b50b6e 0x1c7268bc71d0e26)))) (q (q (q (w 0x28e433e47198e32 0x33cc0a289c89a33 0x205c1f183d907be 0x17fc2188d0f18c2) (w 0x96c66b85b10b66 0x343e1ec83e307be 0x13a423d80c515ed 0xde45648381102e)) (q (w 0x33cc423857b0afa 0x343c35c86af06aa 0xf7c2da85b103d6 0xa621aac3d907c6) (w 0x12dc2b543d98316 0xa645f7829a9a1f 0x2b445f782989a37 0x95c1aa4bef84ce))) (q (q (w 0x3476068827a86ab 0x205a68fc6b711f1 0x125c22b8d2198c2 0x34960b68a189a47) (w 0xa82670c6cb19c1 0x16dc33449e593ca 0x2b242bd4d278b62 0x16c40f58d298afa)) (q (w 0x14243374d2b8b6a 0x1acc22985fe9a5b 0x11543124d2f9062 0x144c2988825092e) (w 0x195c09d84d90aca 0x8d42da85b70696 0x34c631b83550fc6 0x1a84425838d05d2)))))) (q (q (q (q (q (w 0x114c2ff86ad108e 0x9743f185b30b62 0xa3c0f781eb06aa 0x34ce2d985b50b3a) (w 0x99c69882d11a29 0x2b5c40b4d15871a 0x185422a845704ee 0x13642b28513092e)) (q (w 0x34543e682e30cae 0x34cc1ce882502a6 0x1ab442386371a26 0x17fc350884b0fc6) (w 0x9742d985b108a6 0xe340f781eb06aa 0x16cc2da859a95af 0x11e401881b09a27))) (q (q (w 0xf4436580d700de 0x3a407585210a3e 0x115c4fd8cbf092e 0x1ff42d384b7102e) (w 0x20920d8c38d0c6e 0x16740c581b1073a 0x211c4258d1315ae 0x114c2ff86ad0d42)) (q (w 0x8d42da85b10b66 0x7bc0f5825d0f6a 0x16c450c41b186aa 0x217418781009433) (w 0x209428d89210c1a 0x1614425839d071a 0x9740d88831012a 0x7bc1aa87e303d6)))) (q (q (q (w 0x16cc2db8984812b 0x2cbc69188248203 0x25408085b30b6a 0x2e41b94095871a) (w 0x25468941018086 0x16d42d88948812b 0x140c2318c0c8363 0x2542d989cc9293)) (q (w 0x1e363c6866e812b 0x71413a825f0531 0xd14185857d02da 0x8d42da85b105c2) (w 0x1f324c2c3550fc6 0x26164c281b18362 0x218e13388630539 0x24b256bcd27108d))) (q (q (w 0x25ba689c26104c6 0xa9c6954d1589d2 0x349e4c286311a47 0x1f32698c14d0691) (w 0x211c43184e912de 0x114440b85ff0d4e 0x16c42d984bb096a 0xd540f5825d0fc6)) (q (w 0x26146938d2303de 0x9742d885b31a5e 0x7bc1aa81eb130a 0x349e07c84a690c7) (w 0x2e7c5148ba106e1 0x14c467d4a298772 0x12c41d587c0973f 0x1c244aa839f0e12))))) (q (q (q (q (w 0x12c4514839f173e 0x7ac12e84530f2a 0xd544c2883103de 0xe941c283bc8f2b) (w 0x2541ef800f00f2 0x12dc0ec881692ab 0x16d42d8857c9453 0x19c0dc8b9f82da)) (q (w 0x8d41bc8a290782 0x2e8604a883b0b46 0xc422b8cbf0d79 0x6dc0dc8817031e) (w 0xee403384b71452 0x1c240578ba1077a 0x1ff411a83df074a 0x20ec2d18637104a))) (q (q (w 0x23021efc955012a 0x147c2eb82d705ce 0x215c33e83450a42 0x205c1858457197e) (w 0x169c2ad84b7026e 0x25441d82350ffa 0x156e1aa87e30c6e 0x3a406b85211915)) (q (w 0x32fc4fd88df092e 0x1ff42d3881708ae 0x327c63083790c6e 0x22c032838d0ab6) (w 0xf7c02380f500ea 0x211c3ca882502a6 0x20c422985ff0d5a 0x7ac12e85b10b66)))) (q (q (q (w 0x210c4c287b503de 0x205a1efc35510c6 0x1f8c1ef8c61183a 0x34aa2adc82506aa) (w 0xc2c07c82a104ce 0x8d42ad814d0692 0xf7c1aa87e3130a 0x156e07382a087bf)) (q (w 0x1a842ff47098616 0x16c42d984530f2b 0x5344f78d2090c7 0x1a4428983550fc6) (w 0x1a5442385b7066a 0x16cc2d884510bfe 0xf7c42588631062 0x7bc0f5898504ba))) (q (q (w 0x13a456b43df86aa 0x1b7c4da486389b2 0x18e4270865292ab 0x28a619a8a30930b) (w 0xad256bc13f0691 0x16c40dd4ba184ce 0x31861ef81bb8b6a 0x1ed2697c3810775)) (q (w 0x25441d85a30376 0x36c47441bb87be 0x1ed45cf81b29a67 0x318411a83df0316) (w 0x286423d41bb8376 0x17fc229883110c6 0xd5412e85b10b66 0x69400782710312)))))))) (q (q (q (q (q (q (q (w 0x318404a83df03de 0x211a0f5c0d903d6 0x1acc35388311a2a 0x6ec42187e303d6) (w 0x2a7c23741eb86aa 0x1f3415382670c4a 0xf8c2db847103d6 0x31840d280150b6a)) (q (w 0x210c04a83df03de 0x21e440b40158376 0x348c0dd8843002a 0x5663081bb1086) (w 0x195204ac2ad1a55 0xa9c04a41bb8c6e 0x7ae22a8476812b 0x180a0f7c4e9120d))) (q (q (w 0x16c42d9857b0766 0x25431880150b6a 0x97626e8a38812b 0x18021aac1410219) (w 0xf7e2d885b3002a 0x34821f1c0410311 0x1d940a5855709d2 0x54301843108a2)) (q (w 0x2fba3e6c5b10b66 0x1f3441848638546 0x1f8c35788470d72 0x14742ea867a8f9b) (w 0xf7e3e683de8fc7 0x24ea3e6c6c70e6d 0x10c4301493b829a 0x542d885b31276)))) (q (q (q (w 0x286629083d09277 0x24ec418844d0c05 0xf7c00a85b10b66 0x20c422987649277) (w 0x180a5cfc14d0292 0x2fbe00a85b10b66 0x13c01583f91641 0x26404d81b7021a)) (q (w 0x130c28e823f00e2 0x11442ab85550eca 0x1ff42d38bef0862 0x53434a884b0f6a) (w 0x211c356883107be 0x235c412402b9276 0x180c41d8431165e 0x16c42d9802b0b46))) (q (q (w 0x212c3da80150b6a 0x20c41ef814d0d2a 0x210c49d88470d5a 0x1134302402b812a) (w 0x542d885b30056 0x20c46358556809f 0x18142188b9f009e 0x16c42d985b70056)) (q (w 0x24ec42383df002a 0x205c06c81b08057 0x136408680c515b6 0x2be423c8816809f) (w 0x41c05980e706f6 0x2e24590870d0d86 0x144c26187fd0b4e 0x25628d88250a3a))))) (q (q (q (q (w 0x1a404a84e71a41 0x146c412804f00da 0x11442ab85550eca 0x16c42d986030862) (w 0x53434a884b002a 0x180442386ad1062 0x16cc1ef893b0056 0x18fa00ac0150b62)) (q (w 0x2ce4006402b861a 0x2563768964809f 0x6ca04cc0cb0d79 0x106a025c1b90096) (w 0x1b0a04dc55709b2 0x3f443941b188be 0x3ac36543df90b2 0xb6c32a43f981d2))) (q (q (w 0x294408345a78c76 0xa9442a45b184be 0x13a41ef89ee8b67 0x16de27889e28b6b) (w 0x3a407580290d95 0xd8a3b2c107021a 0xd1a3dac2a90642 0x2eec03947fd8616)) (q (w 0x205e07c8a5c80e7 0x2096187830d0de9 0xf42418c457197d 0x182c2c6483b8826) (w 0x10d627684349087 0x26d2048c30b0121 0x8842c648479872 0x13a432b484b843a)))) (q (q (q (w 0x24ee21883ba91af 0x258a4b2c14f1895 0x4c2528cc310c2a 0x3ac084405d80ba) (w 0x14dc6724a5d80d6 0x2e7e01881b8965f 0x1bd25f7c6971559 0x1b2410e82b903fa)) (q (w 0xd241a581b70372 0xae607e80ff01d6 0xfe436583910935 0x78437986169873) (w 0x104c52246f38b5e 0x318629084971897 0x2ac213808b0749 0x113425f4c6b877a))) (q (q (w 0x43265fc3bf077a 0x14dc5be4ce5827e 0x348635087ba96fb 0x1bca691c335010d) (w 0x13845aa46f38b5a 0x34ae33f87e896ab 0x34d63ee8b2f0fd1 0x64a69bc32115a1)) (q (w 0x34e60da81b9042e 0x2c4c58d804101c9 0x41c1fc8b309a77 0x115c23b854d0a32) (w 0x34fe07486bc9a7b 0x125c6a0c36b01d6 0x62c2cf4d4387e2 0x350c0148031036a)))))) (q (q (q (q (q (w 0x125c1c687df0ae6 0x18d433d4d4588ae 0x1ab467e4d478cde 0x4f43ee8757089e) (w 0x6e411a8b0f09d6 0x3a435e80290062 0xdac23b83f101d6 0x216422b8479092e)) (q (w 0x352452287e69a93 0x62c2c48ca30fd2 0x1af40148031036a 0x3a407382671a8a) (w 0x125c1b5885901d6 0x115c23b847907e2 0x352609f8b0e9a8b 0x85c373823b1369))) (q (q (w 0xc40da8d390372 0x2c9c5948d430052 0x35246a146e781d6 0x352e1338ca29a93) (w 0x35126a6c63b0ca9 0x115c23b84791a92 0x75c0c94d4590b2 0x34e46608175036e)) (q (w 0x2ca45ac82b88327 0x75e07480eb0d92 0x2b3a15cc0d31a89 0xa8c5484acf85f6) (w 0x34e60da818b1523 0x11e46a180290062 0x115c42c80e708ee 0x1af215cc2b901a6)))) (q (q (q (w 0x35260748d4586d2 0x1f743f38c250ead 0x144c09f8a1f027a 0x2c3c2a6813b09b2) (w 0x11e452e83f11a92 0x309615c845708ee 0x30926a5cd4b0fd1 0x352401480311a72)) (q (w 0x11e41f88a5d01ce 0xef2612c45708ee 0x255c4178763089e 0x19c03780710a9a) (w 0x424083838d0822 0xda41f88c250936 0x11dc23c84c706f2 0x1fa215cc2b908ae))) (q (q (w 0xfa42ab4c2595e2 0x6da6a7c4751a73 0xae26a8c1b51982 0xa435e42b981a6) (w 0x3ac6aacce51aa7 0xfc43d3885901d2 0xae422b847708f2 0x104401489569aaf)) (q (w 0x4326acc49b0212 0x34f42a68d5b8052 0x34f622b847908ee 0x2cbc1fc8a190f75) (w 0x287c08687b90052 0x356469e87af027e 0x1ecc3d38d57098e 0x115c23b847907e2))))) (q (q (q (q (w 0x131c6ac4d578572 0x11dc23c83f110b2 0x39c69b4d5d88ae 0x1e9c6ab87a51aba) (w 0xae606982b90f66 0x1f4a6abc8a10fa5 0x357e3e887c7165e 0x21626b0c2e104f5)) (q (w 0x115c23b84791a86 0x1b9c2c486809a87 0xcfc1a0827b1abe 0x47413d4589892e) (w 0x21642c487bd0dcf 0x162622b847908ee 0x227c307830b1a55 0x34ae3de89d1053e))) (q (q (w 0x1f4c3e38b7d0ea9 0xcfc1a0885704f6 0x62c2c48d2b0292 0x2c3c0da81b90276) (w 0x13646a180290062 0x39c22b847708f2 0x1a84518433f90b2 0x355c3e9861d066a)) (q (w 0x1f2c3de87c703ae 0xad419f80d901ae 0x125c1b5885901ce 0x75e31382b908ae) (w 0x350a19fc01d0e95 0x14ac19f458981a6 0xcc2b4842b0116 0x2a643aa85cb089e)))) (q (q (q (w 0xd8417e8189027a 0x1f1c3e883210d62 0x1b9c19fc0150276 0xa82215c23509b2) (w 0x284c2154a318642 0x11e41bc80310372 0x35c0378b0f08ee 0x115c0eb85890042)) (q (w 0x35246ac41d78572 0x10ae1b48a5d0f96 0x16bc2d682630c2d 0x16260848d5d1aa6) (w 0x16241b48a5d1a7d 0xda42638a5d0856 0x115c23b847907e2 0xfe450c8d5e8857))) (q (q (w 0xae421545898f96 0x1b24132442b83ae 0x10ae069842a84cb 0xcfa50cc13f0f79) (w 0x2c3c0108a191426 0x8d423b837909b2 0x35c23c80310372 0x10ac03782b908ae)) (q (w 0x28cc3f08ce2867f 0xd040fc8a31056a 0x274413d825f04c2 0x6e40c58217067e) (w 0xfc401880e7036a 0x2c3c23b84790212 0x10ac00280d700de 0x189c15c845703ae))))))) (q (q (q (q (q (q (w 0x15441f486bc800b 0x64c1c78b3108ea 0x1b0436486e50dc2 0x35c07e80ff07f2) (w 0x3ac07487cb0e16 0x115c24b836b10b2 0x155a07fc45712c6 0x34c69e4193829a)) (q (w 0xae407f87bf0f96 0x115c0028963000a 0x1a04262883a800b 0x27ca07fc8250cfe) (w 0x2cbc45087b904be 0x3fe36480fe836b 0x1b9a0ebc3f11a81 0x354c08681d70062))) (q (q (w 0x216424b80e901d6 0x11dc23c83f10f4e 0xae422b87a301b2 0x4fc4b341d7800a) (w 0x14841e883f90052 0x357407381b50f76 0x1ecc3d387a5056a 0x115c23b847907e2)) (q (w 0x3640eb84c70f5e 0x189c15c80050f46 0xc43738966836b 0x1e9c10bc3f90052) (w 0x1a94605433f81b2 0xcfc1e885210f76 0x131c0da8d5d02aa 0x1e9c3d781d70a26)))) (q (q (q (w 0x11e41f884d90f66 0x143d180d908ee 0x273a0dac2b908ae 0x19ec4ed84130442) (w 0x98416888890f76 0x274413d87a50c1e 0x35040868031029a 0x1ee407480eb1aa6)) (q (w 0x136c2748859092e 0x13641f881b51a7a 0x1ecc06c847708f2 0xae400287a30f4e) (w 0x1a8460541b588ae 0xae622683b883af 0xcfe17d86b106c9 0x2e7a07fc6cb01fd))) (q (q (w 0x68c2cf442b8052 0x18d459f829a898b 0xc7c0b381f28aa3 0x5414d829d0632) (w 0x9401681b88dcf 0x5bc16f827a805b 0x19604580649077 0x2a3a4e7c40b0aa9)) (q (w 0xc8c3bb49f38bba 0x286600a865f196a 0x5419187770659 0x13cc270871c9463) (w 0x28ce51882a08e3b 0x1af259fc5bf0b05 0x1af623b847907e2 0x2e7e3e98cad0fa1))))) (q (q (q (q (w 0x302e4288b130fa5 0x22fc168892b1531 0xb0c4614ce38b7e 0x5941058a951252) (w 0x543218a61167e 0x1ab435787dc9187 0x34fe57888369a57 0x1632106c03d0419)) (q (w 0x1ac441b4d41925a 0x5a40b382989a87 0x1a6434b87dc9a93 0x358c6a187e89ac7) (w 0x5bc175827a9a87 0x358e2ee868a85d7 0x2d5a6b2c18d0b21 0xc8c3464d678ae6))) (q (q (w 0x1f7458d87c69ad3 0x2d244244d6b906a 0x35be35687c69adb 0xdec387c70f0dc1) (w 0x35ce04181209ae3 0x35b600a87931ad9 0x2aee3e98abb0f79 0x2aea6bac6190af5)) (q (w 0x2aee3e987bd0d32 0xd1a6bbc5cd0311 0x2f8a08fc11f0236 0xc726bcc7c910f6) (w 0x540f9431d802a 0xc6e00a831a83e7 0x26823a8c0150ea1 0x544a749a1802a)))) (q (q (q (w 0x101600a8404929f 0x234a535c01514d5 0x5419648d3802a 0x2a2600a8a88865b) (w 0x2a6a498c0151261 0x5453b4a9b802a 0x4e00a801294ef 0x2342526c0151499)) (q (w 0x5412848d1802a 0x6600a801884a3 0x2c9200ec0150039 0x545a44b25802a) (w 0x29f600a8a7c9693 0x2db25bdc01516f5 0x542f94b6d802a 0x2e4e00a8b928be7))) (q (q (w 0x2f2a2cac0150b29 0x545294bcb802a 0x2d3e00a8b4e94a7 0x32da540c0151501) (w 0x5465a4cb7802a 0x1de600a8778996b 0x2d8a652c0151949 0x546844b63802a)) (q (w 0x65e00a81969a13 0x1fe20aec01502b9 0x5467747f9802a 0x33be56c8844802b) (w 0x59c3d08d670f1d 0x35f635c8a6a9af7 0xa7a6bfc0130e95 0x69c0024d8181ea)))))) (q (q (q (q (q (w 0x360e55d87d0800b 0x4c6c2c01d0e61 0x361e2228439194a 0x4c00e80190e8d) (w 0x362e12b87b49b13 0xd8c1af82f30ef1 0x1f4a6c6c3290d4a 0x646bf4d8f92c2)) (q (w 0x170c2be4d7f803a 0x160a6c9c17b1b23 0x1f4a6cac17b0b86 0xcd43fc4d9781b6) (w 0x28c65188a949b33 0x366e190815506bd 0x1c9a6cec2f50ef1 0x1de26cfc013003a))) (q (q (w 0x1de219fc33f050a 0xc661b2835f0632 0xbd454487791549 0xcdc60f43198632) (w 0xb3a552c93106cb 0x1fe40f9826d0252 0x1fe617186588253 0x42c365804d0935)) (q (w 0x115c0a680cb07f2 0x368e30782749b43 0xef26d2c2a50369 0x646c24da780fa) (w 0xb7c37a4d858026 0x36c3e84da985a6 0x36b615e81b49b57 0x3643e34daf818a)))) (q (q (q (w 0x368e6d186569b63 0x230a6d9c2151261 0x59414448c38d2a 0x35c6d04db582d2) (w 0x1a5455288949b43 0x2a960bf8704912b 0x36326dbc4eb1319 0x20b26c6c8970f3a)) (q (w 0xa640c5819b0b22 0x149419a8411082e 0x263426184f50fe6 0x143d78da504ce) (w 0x39c4504db99b6e 0x99c09d8dbb820e 0x1f9c09f8dba9b7b 0x34c5978dbd1b1a))) (q (q (w 0x28740da8da504ce 0x36364c684d91b72 0x14926dcc4eb0f8d 0x368469e4dbb8986) (w 0x36fe034810a9b7b 0x32da6ddcdbb1319 0x1a5c6e0c68d0666 0x28743e88dc38c86)) (q (w 0x36343b98db70f8e 0x36364c684d90a26 0x36de122824f03e5 0x3646c64dc5839e) (w 0x371c6018d3c9b8f 0x1a5469f4dc79b1a 0x28746e388350a26 0x1f9c3a687309a7f))))) (q (q (q (q (w 0x55469a4dc78f72 0x75e0eb85491106 0x1c0418239124d 0x1b5c088812103fe) (w 0x9ec01886c30da2 0x75c170813f10be 0x104424d80eb01d2 0x115c60184790a4a)) (q (w 0x152426184d90a26 0x13dc6c680db1a7e 0x7ca11cc98d09ea 0x20fa195c3310656) (w 0x2dc69d4525968a 0x13ac41b88cd002a 0x11c43e98c0b1616 0xaa442887a109b2))) (q (q (w 0x36743da40158fd2 0x350c3dacd9b02aa 0x5406c8d3d106e 0x1eec4c687e90552) (w 0x21443d0880b000a 0x2cc200ac239143a 0x2a92466c5191b7a 0x1b942c881911b66)) (q (w 0xa465886c1107e 0x105c07380eb01d2 0x11e4083810d0822 0x13d4069813f1b76) (w 0x1eec22b82671b4a 0x287442887a1000a 0x8e44058015119a 0x25c04146e5931a)))) (q (q (q (w 0xc2c090834303fe 0x1b4436b82a10222 0xa441f86c30336 0x984086827b0b16) (w 0x4fc170825f0c26 0x39c07580e91862 0x36ec20884170936 0x1f4c06c847907e2)) (q (w 0x115c00a88cd0dca 0x143dd898d0986 0x154a00ac2391016 0x1ef2041c4eb07be) (w 0x11e204bcda50552 0x115c6d083f91ab6 0x20e00a808283ff 0xd74121824d0251))) (q (q (w 0xc449941298646 0x90e6a9810c8473 0x4342aa80671275 0x108c21286888687) (w 0xc435e43df874a 0x182411389308daf 0x17142238cf50cd6 0x14f42a28ac48dcb)) (q (w 0x249e1058670919b 0x5442c80e71169 0x322c3058830916b 0x174c010838f0b1a) (w 0x66c348874b0f92 0x227c19a818b0332 0x125c30e826f0a6e 0x3ac0748d5f1aae)))))))))) (q (q (q (q (w 0x1efc3e3885901ce 0x20c00a8457116a 0x113c6d3489f836a 0x369450e8d5e916b) (w 0x1d2a44fc083113e 0x1514679493b84de 0x1c744414c0b8a7a 0xc4444835b0d86)) (q (w 0x9dc13c838f05a2 0x66c126825f105a 0xaa466c8d991142 0x143d787f30fba) (w 0x11e44b084d90f16 0x1d7a1adc33508ae 0x19c03e810d0292 0xd6c23c8379077e))) (q (q (w 0x3ac0748497071a 0x12fc6d8885901ce 0x189c22b849108e2 0x1ebc44f8271002a) (w 0x227a041c083000a 0x14dc0eb435b942a 0x115c23b84d906b6 0x20e44f808301b2)) (q (w 0x35520ebc0d9113d 0x11dc23c83f101d2 0x125c0288c0303ae 0x227c041885908ae) (w 0x93c3004083802a 0x1b5c13d41d78bba 0x1b5e00c8d9e86b7 0x39c2da817f1639)))) (q (q (q (w 0x16d600287bb10b2 0x20dc2da84eb1b1d 0x16d6041801508ae 0x216407383210b65) (w 0x285400287bb0fa6 0x366a2d9c083002a 0x16cc4288d431512 0x21640738cd9032a)) (q (w 0x5415485b50a92 0x1fa43d080050f76 0x7fc59845b38106 0x24ca0ffc14d0aa6) (w 0x4fc271810d0052 0x34c23c847707e2 0x36941338cb1107e 0x143dd84570fa6))) (w 0x3ac07380831016 0x16d62d9801510b2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,544992735355641897),(3,2150098844208105591415719610859524),(4,14563614787),(6,3173137230899041058820),(9,119860593524869),(10,38085627907365398196707413),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(21,69826370871355),(22,468400752277233669),(25,62871669684270893737582734),(29,139103388999853),(31,14430150804),(37,468400752277356551),(39,27808467073959402814881796),(46,8191250673024153862279),(50,7305658333200229924999),(57,653651988001061495690041016324),(65,77073670124933020702662741),(66,14295916708),(67,140204712976574),(68,53332622876737),(72,1153061708312076351),(74,3910998008641085620268),(75,458088896116049907828725907508),(76,25692477882694733395968004),(77,968391024383229984),(83,7674638251220450508936),(84,1153045214162182304),(86,68727664902209),(97,7748447747163028619411),(127,1416241615450584450150274533054819426436694020),(128,7342691439533838475398),(130,83015275544584),(140,14631198875),(143,51131653275669),(146,1121527164602957921),(148,5192928283519848188375366546768033),(173,572025879535558743),(174,9408978994413220372642),(175,4464607518428148080678),(176,9445746396616225054880),(177,1013431976379170966),(185,1315075283132653572),(186,1315079681447600132),(196,810742502202318980),(200,1324083581899038726),(201,53332488618049),(203,1040433780048076967),(206,1040455773166313607),(210,1035923583082487942),(216,14647106653327127003140),(218,756671264831758421),(221,69827377856572),(235,9445881513402145546409),(236,5839167556),(237,122060220809414),(238,174830805057599),(241,4649056922773817245740),(245,116004651442196),(247,572025878663045180),(249,102266259734690),(255,2150175606767665305973203843686423),(262,98967322140813),(267,1012663062870791358482986754068),(269,1648378493358686257),(271,103366241099924),(276,118761551470739),(284,1182079707477549035912689670677831559267262470),(289,22972136520615295172362246),(296,869296994543485073),(302,21104030009139818081447655068085469228),(306,19949416080169151068422148),(322,106115422920873),(331,572010484829126673),(344,9187347846801680384148),(348,123709555261636),(349,1342316552),(350,12148088980),(357,124258908332187),(358,292766963879641105),(373,29140078370836),(385,138551351550132),(387,138551150149807),(388,1008885487810977801),(393,106115490029732),(394,1153060607593251003),(395,140204712902849),(396,77380587377133458709299360),(397,106115691282594),(398,1148524020670759074),(402,977380083239649332),(405,12819202210),(406,140200551743650),(415,626465669077027716290502213792),(417,65289300052602024003633172),(426,6509723656),(428,8302025743298712838329),(429,1724207859333240417215798782869510),(434,140754602934447),(435,17114652887),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(445,178125984538628),(457,1468220762757849094),(458,1468229558850871302),(466,1035945575865442438),(470,999917878962200726),(486,981901280825409620),(488,15053020595190753755202),(490,923326993851793540),(491,138553499295956),(492,104465954127911),(493,932334193106534532),(495,77380661420840224095264902),(496,986377388634980484),(497,810742502202318997),(498,119860593524899),(501,53332622811168),(503,140203706269883),(508,1842020080779714564),(509,15168315597),(511,140753461944496),(514,869298644079460514),(522,38387453479846891496267846),(524,968383332164452484),(525,14765711573),(533,468412297619251205),(538,563003284902903825),(560,14499546213186808733714),(567,981902380739747986),(610,127008761233543),(611,52232909922324),(612,828761849185075333),(617,9371954918370892693659),(645,213312571277356),(648,136903694753976),(658,1144023168345686118),(665,1153061709319774415),(675,15168348324),(680,9261094285200233324638),(685,104465551376407),(696,26374619235),(700,122606351818844),(708,245023909164356917651725326419315361243140),(714,9408708773487171616928),(715,138551351550127),(723,68726724976693),(728,855785087692963860),(729,38085627907365397659820096),(730,38085627907365397659820084),(731,8389402718),(734,200118431744044),(743,1017926228882333860),(744,130304812490844),(748,1648378493358686254),(749,1648386740299874350),(756,140203236540623),(758,1144045712428351662),(761,9408978994413220331682),(793,9335178504563673677892),(798,69826371084375),(799,69826370846779),(800,631416522428970897253002395718),(807,1144052860663316666),(813,1121513967375269952),(814,14831853662),(815,1153061709319880894),(826,69823657410009289765077124),(827,9445881489759491399840),(833,1157563659545428159),(841,1148557009912447198),(862,25692699230087530059710468),(863,1751936540138848260),(864,1769950938648330244),(865,1787965337157812228),(866,563000534983155732),(867,1751958533056086060),(868,1823994134176776196),(869,1842008532686258180),(870,81919790981188),(873,3186967),(874,14429986997),(875,981897982156013608),(876,3318043),(878,3219749),(879,3252517),(881,3350821),(882,9445872513897727434914),(883,869295895099048086),(884,3285287),(885,3350823),(886,1769972931565568044),(887,1787960941393371154),(888,121504558489687),(889,1801498680323637266),(890,1819512527466643500),(891,1842030525603495980),(893,1769946542883889170),(894,14352044320389790793794),(895,14499618272979467206722),(896,14942340130748496445506),(898,103366241099940),(899,3350847),(900,97867675459607),(901,53332153114644),(902,3252549),(903,2662693),(905,3252551),(906,3318087),(908,32040297801484556246286402),(909,3318097),(911,3557179428),(912,80273342496875),(913,32039854998555396720312336),(915,756685010740740136),(916,954843394345042004),(917,76771438557433324471173196),(918,864771401797632064),(920,1134987379439861884),(921,1143994578694602878),(928,963850593599782998),(931,1035908187637710950),(932,1008886589873487968),(933,810728206269186100),(934,12953395335),(935,140754602811568),(936,1040435979876663446),(940,1157562007659970644),(946,15089828503399575060500),(950,140204444393665),(952,572010485164728385),(954,828759099801927813),(956,869296994543542434),(957,2150098844208105591415721020260358),(958,8818579613909079687364),(959,15101239432),(960,8818579613909079728336),(962,140204444541154),(964,104466155503782),(966,76473782525619976647909458),(968,139104999973084),(970,1148548762702717136),(971,140204713132220),(973,9445602264933327044669),(975,17181909161),(980,1117012568181407864),(986,77380587521253595594170530),(992,123709554753669),(998,1643872141999194156),(1003,77380587498743844331487401),(1009,572024229798355023),(1014,140753462108365),(1016,9445872513899875238061),(1018,9408969986663807099028),(1020,563009333223759925),(1022,105007723020320),(1023,123709555261576),(1024,1153061708178972848),(1026,1116972980930379896),(1028,959366238378991749),(1030,99517144924293),(1035,123709958054101),(1042,14905541226988472623148),(1048,563017029469773901),(1053,292763115857453076),(1057,554003234286264358),(1059,32038674249289998237212676),(1061,468430992672546863),(1065,46732801212438),(1066,104465954152598),(1067,69827377741886),(1068,51682885672982),(1069,68725181653069),(1070,69825297276990),(1071,46733271195701),(1072,9408812373322977894598),(1073,8486371573100229017768),(1074,130857387319462),(1075,1153061708313116883),(1076,140754468946140),(1077,140754468700379),(1078,1013432525396541492),(1079,51682885394454),(1080,1153061709319864540),(1081,50583374045204),(1082,123709488226454),(1083,972894631594729605),(1084,16711852216),(1085,130304208502836),(1086,130306355986516),(1087,1157564209166024768),(1088,1157562001754161216),(1089,1134995625105686592),(1090,1017933926738911410),(1091,977386680309416000),(1092,1148557007965921468),(1093,1157565308677881920),(1094,1157562001888608320),(1095,9445723850024745402408),(1096,990897479594508352),(1097,13540387581146570522690),(1098,9408979010358152175778),(1099,1148557007965921461),(1100,1148541614803321025),(1101,140204713124056),(1102,7932847631706153353351),(1104,140200082030742),(1105,16980394180),(1106,127008761233577),(1107,15503909033),(1108,7084378484502506225728),(1109,127008023158934),(1110,572017632124526614),(1111,101167016362047),(1112,990910679573217485),(1113,1153061709319864508),(1114,1013418780964233361),(1115,122060287959175),(1116,9334908288592877338778),(1117,15053034108739421585474),(1118,96113661366432238636785710),(1119,140754468700348),(1120,262470492037476332793191841836),(1121,140204712902852),(1122,1148549309102653602),(1123,9408979019702189138082),(1124,968375086901174407),(1125,959370087072440467),(1126,1148540514217754688),(1127,63777626147688221615734916),(1128,77380587498732848208527522),(1129,105015844151461),(1130,118761685926023),(1131,563017030140862524),(1132,69822808715641422282408068),(1133,855785096015585430),(1134,101166412488840),(1135,47834460618772),(1136,139104194666704),(1137,116010826121366),(1138,77380587521269540660576461),(1139,140754468847792),(1140,382843355748802580),(1141,1144045712428294318),(1142,103913848479780),(1143,1153060606787821737),(1144,12349366422),(1145,869295894495019144),(1146,69827377766453),(1147,9445746397715198877729),(1148,17181909217),(1149,124259109470341),(1150,118761551708308),(1151,15167946861),(1152,7969876198701979140116),(1153,121504424476732),(1154,1135045109840847052),(1155,69827377725500),(1156,17181909173),(1157,140204511707358),(1158,572025878327337013),(1159,7822068051783042080809),(1160,53330676514864),(1161,8338919231996290433157),(1162,1017933926403367090),(1163,1153045214430666912),(1164,68723033915428),(1165,68725651243059),(1166,4685909891720273322016),(1167,45633759518740),(1168,572010484829143110),(1169,274854729019115366590001463342),(1170,21103746043025664075431042373938323519),(1171,9445872506202152607909),(1172,1153061709319880926),(1173,90713736257556),(1174,2150190453584585897409895756611588),(1175,1062973763048087634),(1176,1139514621721690274),(1177,144296839291692997547935750815164783443972),(1178,8191336257911761584270),(1179,1067421839351357493),(1180,140754200305877),(1181,810746348211044404),(1182,103912238432364),(1183,101167217803412),(1184,1017921276314861628),(1185,314473646127153998484904353836),(1186,9445877009802451091630),(1187,139103389196484),(1188,9335065929974877429893),(1189,103912238432348),(1190,130300517498972),(1191,828761848111349908),(1192,137454121795771),(1193,10805764116),(1194,1319612968828518444),(1195,32039854985043497856811012),(1196,68725181481013),(1197,69827377856604),(1198,122601385640006),(1199,1139534965237235890),(1200,50583239802933),(1201,53332018872373),(1202,436884902143926289),(1203,29139205685253),(1204,97311141625888),(1205,53332622934081),(1206,414377898519330836),(1207,563000536660975669),(1208,9445804942310728138925),(1209,140753461969069),(1210,140754200223957),(1211,53330676531260),(1212,563003284097843253),(1213,17181909205),(1214,562985691106377760),(1215,98410317651988),(1216,1153060607928934576),(1217,1148555905367113890),(1218,68726725238869),(1219,114905475416096),(1220,17181909185),(1221,9445602263833815408807),(1222,6174728277),(1223,572010485164728352),(1224,22542136033297),(1225,10133700628),(1226,563017029805252677),(1227,1062957276078612647),(1228,32947139699609123953328172),(1229,9445746397716005191887),(1230,119687567288493311217205314),(1231,1017928977325973682),(1232,69823804956923239918264470),(1233,105011884277870),(1234,50583239688245),(1235,103366442524845),(1236,869295895099072681),(1237,53332488618001),(1238,50583239565348),(1239,67623992074260),(1240,58035080926042198874169384),(1241,563003285440167968),(1242,1783483730447679532),(1243,563009333223923732),(1244,10804690952),(1245,1017921271952220180),(1246,68725651431484),(1247,563000536661000252),(1248,141303955308668),(1249,382843355278901268),(1250,46732801212424),(1251,136901815607429),(1252,53332018855968),(1253,6510256196),(1254,15973802153),(1255,436900846203625504),(1256,46732801359908),(1257,136901815607460),(1258,22542136016913),(1259,136901949825174),(1260,139103388934308),(1261,69825297104947),(1262,53332018872340),(1263,53332153114677),(1264,53332622876704),(1265,6510329948),(1266,7342659923133277651031),(1267,50583374045237),(1268,136901949825159),(1269,1121518367436087446),(1270,4362567728),(1271,563003286044188704),(1272,6174711890),(1273,17114652870),(1274,1148555359906652350),(1275,1126004373065261210),(1276,1017935024974962810),(1277,47834460635158),(1278,8389042226),(1279,572010484829044787),(1280,104465953898547),(1281,47834460618805),(1282,120960776315090),(1283,9371909852130196578344),(1284,972895731307806868),(1285,972891881876004997),(1286,8389140528),(1287,122058341245070),(1288,68727664713781),(1289,68725315903508),(1290,68725315903541),(1291,16711950520),(1292,9445881522748464136256),(1293,15101255815),(1294,8389320789),(1295,68725181661204),(1296,1153058408905744568),(1297,15503769766),(1298,1013430327178879174),(1299,972895730300788883),(1300,140754603163873),(1301,1148555359034204353),(1302,6936804533563976507539),(1303,869298644079460476),(1304,9445881505701604638784),(1305,9408641212894684561472),(1306,8389304402),(1307,109413756452999),(1308,314470321470415540720478142508),(1309,15973802159),(1310,69521019982594984262156422),(1311,140204712665261),(1312,9445746396616225038496),(1313,9445872500154570481824),(1314,69827377872990),(1315,9445746394417134698656),(1316,9445746394417134690464),(1317,972894630654935133),(1318,77378373745326614956474513),(1319,15503909030),(1320,53332018733109),(1321,1139516820946174112),(1322,1040435979876712623),(1323,69827377668156),(1324,140753462108336),(1325,1148524020201046182),(1326,47831507435527),(1327,127008760520775),(1328,140754468946108),(1329,127008760733831),(1330,626465669077027716290032435348),(1331,1022418282630906004),(1332,9408852906269715513494),(1333,1153027619626959008),(1334,140200686092433),(1335,131403989008559),(1336,101167217893526),(1337,109407715909714),(1338,9408852906269715611798),(1339,9408668239440653861014),(1340,14430150863),(1341,140200686035094),(1342,1148548759816642722),(1343,14228299911),(1344,9335065917328412917905),(1345,9335065929974743187604),(1346,1851597),(1347,9408970012501860516002),(1348,1139516821281816738),(1349,68725181661237),(1350,1153061708312854707),(1351,15973802182),(1352,106115020144790),(1353,69827377872958),(1354,9445881505702812680354),(1355,1135033556780195901),(1356,9445872506202152796324),(1357,9445881505701738938530),(1358,16711876777),(1359,16711868600),(1360,140203236540585),(1361,17114652841),(1362,12617949353),(1363,138553499295951),(1364,846777897163571333),(1365,262468981064678267941168398340),(1366,1153061709319749822),(1367,118210252177589),(1368,752191854459879465),(1369,2147549189),(1370,6510329941),(1371,69825498669088),(1372,572010485097603104),(1373,9335052399378812108852),(1374,140204712845505),(1375,139102651064525),(1376,1117015317564457080),(1377,222655533981702),(1378,981897982156210240),(1379,1144034165945630846),(1380,887308094182588581),(1381,121501739794452),(1382,1148524020469465248),(1383,1139516820744962208),(1384,106115624247446),(1385,9371914346387263750270),(1386,16912310332),(1387,4362584112),(1388,8389484636),(1389,120960709206164),(1390,972895730905170070),(1391,68725651284027),(1392,8389361723),(1393,1117010915222388856),(1394,69827176046639),(1395,14227832899),(1396,69825296998447),(1397,131404995559591),(1398,9999482888),(1399,103366241058964),(1400,140754603188446),(1401,17114833118),(1402,127008492937429),(1403,106115490029716),(1404,122060220833942),(1405,140204713033950),(1406,140204712902846),(1407,8707881120222623891621),(1408,1139547609687818408),(1409,1139542110049312935),(1410,1148539963723653282),(1411,1135025313731870844),(1412,68725651152941),(1413,1139516820744937641),(1414,1004420927289540672),(1415,46731995906053),(1416,3837386691975785865248),(1417,139101174407316),(1418,140754603188439),(1419,9445701345220748083264),(1420,1153061707843240112),(1421,139101174407332),(1423,9445881489759759958192),(1424,262470492037476332790708486148),(1425,141295566217280),(1426,1139516821214609553),(1427,8523702366),(1428,69825297129531),(1429,141295700901952),(1430,130857722839185),(1431,17114833121),(1432,123314344747336099095494722),(1433,572024229395554336),(1434,572025876515348512),(1435,108312969494662),(1436,50583239319571),(1437,1148555359436914878),(1438,76170185763930494244798588),(1439,16980148388),(1440,118210252128422),(1441,972895730300346391),(1442,15503769769),(1443,1153061709319471277),(1444,1148557008100040866),(1445,534854480019540933231279915140),(1446,131404458352762),(1447,8043748802220791185540),(1448,222108664299564),(1449,1837529677708247086),(1450,68725584339004),(1451,140203236540582),(1452,14905446628855839596585),(1453,571992890025566240),(1454,15503999151),(1455,981902380337037398),(1456,1148548762098712766),(1457,981897982156251301),(1458,752158315127275528),(1459,21103644601263457654040081686669410348),(1460,50583642480708),(1461,121504558719036),(1462,1148539963723579554),(1463,1153027620231151761),(1464,131400163344478),(1465,468430988847120391),(1466,136354073288824),(1467,1148557009174143198),(1468,1153060608666992827),(1469,77380587633839737786450082),(1470,1148541614802862225),(1471,68725987065888),(1472,9445881505701806047394),(1473,68727664771137),(1474,68727664812097),(1475,122408425186410819356295234),(1476,119688342092277903713206338),(1477,1022439175633813654),(1478,121502545199136),(1479,1121517267924459668),(1480,140202162454706),(1481,106115355779234),(1482,103366442524835),(1483,66498779337645340180627590),(1484,118211795656837),(1485,562985690770808864),(1486,626461136084909589234153734276),(1487,990890882524741684),(1488,1116998273120755880),(1489,118761216065669),(1490,7969952822025031950483),(1491,563003285440069692),(1492,1153061709319676109),(1493,127005942497455),(1494,17114800344),(1495,66801010733996155004666020),(1496,1153051260938985617),(1497,1468220762757849127),(1498,490934145456111620),(1499,32946623168259260972310589),(1500,468430992672694351),(1501,35738154803217),(1502,1153060606787821713),(1503,5172564151737207253092909745405990),(1504,563017030878896181),(1505,1035950524204638342),(1506,127008090284179),(1507,1139548160517742812),(1508,9335065929974743072916),(1509,1148544911525945506),(1510,13154680941),(1511,140751448678576),(1512,1148557009173881022),(1513,1139547609419489464),(1514,7342560826347343609896),(1515,77380587633867219133939732),(1516,2990417),(1517,990912328840544404),(1518,15168086189),(1519,15839584420),(1520,17114800312),(1521,15839584452),(1522,92369111253032),(1523,959367887847833733),(1524,7859128219301800099880),(1525,15503769735),(1526,16980582584),(1527,1148557008301703358),(1528,53198824209243672341971077),(1529,76773910803985302521897000),(1530,123709823819986),(1531,1035925232349929606),(1532,9445872506202488479932),(1533,140753327890608),(1534,563003285842878496),(1535,563000535318634528),(1536,1153045214564901024),(1537,5704802357),(1538,5704925252),(1539,959366236768223379),(1540,137454457340082),(1541,1148541065248735328),(1542,990910679573217413),(1543,6509740052),(1544,6510256150),(1545,69827377668161),(1546,6510313552),(1547,3557031958),(1548,6509994006),(1549,53330676203540),(1550,572010484829167681),(1551,1153061707239112879),(1552,1153045214564942039),(1553,9445746397716004733073),(1554,9445872498503691780160),(1555,130857387704527),(1556,1153061709118496990),(1557,69825498636355),(1558,15973802199),(1559,1153061707440578750),(1560,46733606690866),(1561,950367285595668612),(1562,140754602811582),(1563,1148557008368713906),(1564,123616465476733269268643844),(1565,5704515606),(1566,77379554490087314904318097),(1567,972895731106570390),(1568,1153060607593193645),(1569,14227628085),(1570,1153060607593390268),(1571,123153825849411),(1572,972894631594926228),(1573,572025878461669447),(1574,1076417492459208774),(1575,1135012671898615963),(1576,999917878962176135),(1577,1121518367436087431),(1578,16711950552),(1579,16711950551),(1580,16980394148),(1581,6308945987),(1582,1062973769558466741),(1583,12080816263),(1584,572025877991931983),(1585,15503532167),(1586,4362584124),(1587,8389140542),(1588,1153045214564942037),(1589,569517103277352646072343863432),(1590,1153051260939149481),(1591,1153051260939018415),(1592,46731995906065),(1593,35738154827793),(1594,140754468438203),(1595,9445804952206936891567),(1596,118761551200403),(1597,1153061706366836926),(1598,549710667370013849059780083844),(1599,51682885648403),(1600,69827377520690),(1601,1153060608667254995),(1602,562985691106394148),(1603,121502545084448),(1604,140754603188412),(1606,1153051261006373040),(1607,140753327743152),(1608,103908211408928),(1609,1153051260871901359),(1610,8228220748206714683528),(1611,77380661366800326631866544),(1612,120411020517526),(1613,999919528296767638),(1614,15839420612),(1615,123709555245192),(1616,35738289086496),(1617,140199679279254),(1618,123709689569415),(1619,139103322210492),(1620,104464745938995),(1621,7010510428019333283922),(1622,17114833116),(1623,9335065929974743187652),(1624,1040432680939102358),(1625,1139548160517439581),(1626,9445881522748464136354),(1627,77380587633858430155210914),(1628,6789194545579406041221),(1629,1013428677710069965),(1630,572010484829167638),(1631,9150548947441716592776),(1632,1315079681783144452),(1633,572010484829167648),(1634,139101174407337),(1635,16980582581),(1636,1134986277444886544),(1637,7047484994707095077028),(1638,4362256404),(1639,9194446868),(1640,6789217063577542893701),(1641,120960574963860),(1642,117112082432093),(1643,981897982155816976),(1644,106114214838422),(1645,118760410325128),(1646,563017029805154349),(1647,1040455223679320279),(1648,30830486412040401280090116),(1649,9445872497404447989780),(1650,4362240008),(1651,1153060609606779053),(1652,1022438075987951764),(1653,16980582616),(1654,16980582569),(1655,16912310364),(1656,130855843766437),(1657,1008926177124515936),(1659,262470492037476332790507159556),(1660,68725987065921),(1661,122060287959187),(1662,140754468602032),(1663,140754468741296),(1664,7969952822025636069509),(1665,828759099802173573),(1666,1153060608667254963),(1667,9371756706103030153236),(1668,9408965508355497230498),(1669,8117526774614708363397),(1670,1022421581635739802),(1671,9445746397715535364256),(1672,563003285440184340),(1673,2150190453584401461496005454520324),(1674,563003285440045109),(1675,262474119257666047147430658054),(1676,2576168108166508387948204992708652),(1677,8486358059002610696360),(1678,4026966052),(1679,16711950529),(1680,1157548810567663656),(1681,17114833127),(1682,15838257189),(1683,122060287959238),(1684,1062973768954380456),(1685,141304223498304),(1686,626473226450000462390811525308),(1687,972894631460651144),(1688,53330676531248),(1689,46733808074805),(1690,1139516267297505344),(1691,12953493654),(1692,436899746557763616),(1693,1139527266910773394),(1696,149741855825782718108185127149784916967428),(1697,1157564200911634496),(1698,342311506039324676),(1699,76473265944723366846775390),(1700,12752191651),(1701,7084364967106554347584),(1702,68726724984891),(1703,3579082728200118837280),(1704,88255421988844984502124548),(1705,2804215883863232159750),(1707,6789212564924643917876),(1708,17614197995917986458219125801606103060),(1709,37935298805765),(1710,3911101603527679721492),(1712,35737684967444),(1713,1153061709118496958),(1714,4058752127206894723113),(1715,17114652838),(1716,1153061709118423233),(1717,8264880003536931782708),(1718,1139532763663155307),(1719,1157564204535513140),(1720,161083554308100),(1721,5435873958800129803247055141994500),(1722,16846258372),(1723,9335119953376042066052),(1724,882804491333451828),(1725,10939777126),(1726,1013416031178473632),(1727,981897982156111924),(1728,104465954029703),(1729,8191165085937522180148),(1730,1135026966690889852),(1731,1135030815786934396),(1732,1035947774888738918),(1733,140750441750688),(1735,9371756706652786171986),(1736,15168020644),(1737,15168020649),(1738,13154754729),(1739,1144013269855019029),(1740,9408668234492650209430),(1745,563000534983155748),(1746,6826110525332521672789),(1748,14905446628856040955950),(1749,1135006070466060309),(1750,6678387953955142033493),(1751,6678266347418213326869),(1754,101167217795220),(1755,102266461036706),(1756,1008905278819311668),(1759,17593662578695),(1760,77380661434362018630697122),(1761,9408979012007554154658),(1762,6862949995027451101320),(1763,9297816611271299563560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613806,get4 s2613806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb84271823904f5 0x5442c80eb1016 0x36423c896107e2 0x16cc04184570b6a) (w 0x115c24b838d0a4a 0x20c00287bb002a 0x20e1338cb0802b 0x8e665886211149)) (q (w 0xfac1fc840b07a1 0x3f406b85551572 0x2164292c36b0a36 0x115c00a89210a36) (w 0x220a2d9c45713ba 0x2c4c41a45b59626 0x1b9c0778dc68e3b 0x5dc0be8a6504ce))) (q (q (w 0xa6244fc28d02ca 0x28bc18f819504ce 0x142da871d113e 0x95c3be8a588b6b) (w 0x227e66288828e3b 0x1d243bc80b91171 0x99c56782fb02fa 0x20d46b5874d0642)) (q (w 0x2c6c3ce474d8f16 0x2dc6e348b982ca 0x1de40ca8a911972 0xcfc55282f3145e) (w 0x227c002874d1172 0x6d42d98a1d0b6a 0x3d4077872c85e7 0x24c40ca8331053e)))) (q (q (q (w 0xcfe3bb880d043e 0xa7c05b8cd101c9 0x2a9449881950662 0xcfe19f877708e2) (w 0x1f9a2dac1991b01 0x28740da82f3067e 0xcfe35887b485e7 0x1dcc3e387bd0fa2)) (q (w 0x28742d981b505e6 0x75204bc1b5012e 0xbce0bf82850ef2 0x16ce07780f50e91) (w 0x1d3606580d70d95 0x11e443983f11ab1 0x5424d836b0a3e 0x4fc6ad47b588ae))) (q (q (w 0x255e1b48956913f 0xfc41e8813f0ec9 0xda4290851f10e6 0x5422b80c508f2) (w 0x256a3b2c0971b5a 0x1ce42398cdd0b7a 0x277631b88310e02 0x1c1638281770655)) (q (w 0x299649882250395 0x11e2382c9310e09 0x3392567c4571b5e 0x3fc36782e500e6) (w 0x125c028836b0d82 0xfc444f807388ae 0x1d9442c8daf10e6 0x2b3c0028015012e))))) (q (q (q (q (w 0x3fe3b2885901d2 0x7643df89dd1425 0x5404b851f0a42 0x22d43aa46cf81fe) (w 0xfc444f85888ecb 0x1b3c06988730f6a 0x25c28d851f03b2 0x162607f87bf002a)) (q (w 0xa408681490ec9 0xde41c687c700e6 0x3a43d18457092e 0x273a039c3f108e6) (w 0x115c24b81ff029a 0x7fc03989f083ff 0x115c2c4885903b2 0x3fc3df8015012e))) (q (q (w 0x25e5018073800a 0x3fe19f816719b1 0x76633e821b0689 0x7fe356843f0ad1) (w 0x86e35c86ad0fcd 0x1ca2c4cae50689 0x85c6ae46cf942a 0xfc41e8847300e6)) (q (w 0xda400a85210a3e 0x85e03989e7012e 0x1d960b48cb10f1d 0x21a43dac5bf1ae9) (w 0xc419e827a913f 0x3a46a986bd021a 0xfc4239836908ae 0xcf661889db00a2)))) (q (q (q (w 0x115c24b8073002a 0x1d5a45ac21710b2 0x19c03e810d027a 0x189c2488471197e) (w 0x115c24b838d06f2 0x220c10d8d8a939f 0xaa407f821b8a92 0x216445a80e7139e)) (q (w 0x25c23986cf042e 0x220e46c823881ff 0x8e409d85551059 0x125a3b2c76514a6) (w 0xcf642c8457067a 0x2a2412b86af06b9 0x1f74154832111b6 0x22d6073878b106a))) (q (q (w 0x1f7c41e840b0ec9 0x1d5a3b2c38d1a2e 0xd0c65f814b00fa 0xde4313849108e2) (w 0x1d5e22b8497071a 0x9844ed884b0621 0x24cc01889d10c26 0x1d941c78b310e0e)) (q (w 0x14407383690472 0x125c1c688b509b6 0x1b3c19e885908ae 0x25c1f880ff002a) (w 0x1d5c1548073042e 0x189c24884bf08e6 0x25c19e88b508e2 0x1b3c07f807310b2)))))) (q (q (q (q (q (w 0x1cc4f38015042e 0xb445524015836a 0x1f2c2d785a90caa 0x3bc041883880e7) (w 0x840c887210b1a 0x78437982650dd2 0x1fec2d685ab03be 0x3332041c7cb0f66)) (q (w 0x20e204bc0e90196 0x126c1c68391168a 0x20e3d9808301d6 0x211419f80970fc1) (w 0x20bc2da808300e6 0x19ec33e851b0616 0x16bc3c984570c2e 0x143d985ad0b56))) (q (q (w 0x1ce00a87cb1b4a 0x62c0cd858d1071 0xa62041c5ad0b56 0x1ecc0418097866a) (w 0x99c0398849000a 0x1ce00a87cb1b4a 0x216407380830539 0x3fe00280150f66)) (q (w 0x212433e830b0531 0x20c2d585af165e 0x25c42441b58f66 0x6d441740978a36) (w 0x20c5458845012e 0x185c12f80050f66 0x115c03985ad0b5e 0x185c12f80ff002a)))) (q (q (q (w 0x542d684570b5e 0xc2c2ad8ccc812f 0x20bc59788490cfa 0x364041825f0b56) (w 0xaa43f08bc1108a 0x16b422b8617012e 0x16bc03980050f66 0x328a04bc0150b52)) (q (w 0x1534424810701ce 0x20c12f80970a36 0x1406c87b312c2 0x16b422b85af0c2e) (w 0x2122039c01500e6 0x216433d80e71946 0x185c12f808300e6 0x16b42d585af08ae))) (q (q (w 0x1600280150f66 0x5607a80ef1009 0x115c42c8525092d 0x20e4d4840480e7) (w 0x263a04bc28314c9 0x99c04140ff89d2 0xd745a686008107 0x85e0bd89d8836b)) (q (w 0x7fa11cc5e10b39 0x179c30241ff8a6a 0x24c4333824504cb 0x11ce26c8872867b) (w 0x27ba292c6c31339 0x5dc0f9454d829a 0x9a6143828d04d2 0x172146c86d0ad1))))) (q (q (q (q (w 0xa423c405d80c2 0x184e2f187a88ab7 0x2a6a367c69d0c55 0x10fc19e46e99702) (w 0x17041bf8582867b 0x13f42828d7e8de7 0x162618785888eaf 0x1d9617189af1781)) (q (w 0xe92439ca73077d 0x22d61df83c3083a 0x23660c083850b05 0xdca018c03111d1) (w 0x3d43984933946e 0x138446049af81de 0x1f342de49cf89e6 0x274622386088f9b))) (q (q (w 0x276e0b281670399 0x66c45283b103a5 0xe441c78cf693bb 0x1e4430c8c5893cf) (w 0x9b411c81f293e3 0x284e19582a10c42 0x2d8a529c13f10a5 0x227c322843f0896)) (q (w 0x1f5e3c889f10fae 0x19a21adc35b11d1 0x27c62e5837f1aea 0xcfa532c02704f5) (w 0x190c094433f8552 0x31aa094c2a90632 0xb844954a7380fa 0x2a2e074835a9257)))) (q (q (q (w 0xc72567c2350371 0x10a45564a3f947e 0x2642572c6430d16 0x52c4ea49918296) (w 0x1aae3558988963b 0x2f5a4c4c2eb0ef5 0x21fc47c4b818b96 0x31ae35589df0fba)) (q (w 0x34c38588f90fb9 0x24c44d34c8b8d56 0x269e4eb8a710656 0xcdc4988b471535) (w 0x32f44464337955a 0x21fe645887f0ca2 0x21fc07382a7134d 0x1aac63587bd0eee))) (q (q (w 0x21fe0aa85668d57 0xcb24d3c1a11425 0x181a4ebc0870b8e 0x88c2d04a9b8bbe) (w 0x15ec6bb857e968f 0xe140c3857e98d7 0xdfc6478b629917 0x15f42bd86451726)) (q (w 0x239e2f088e6991f 0x316265ccc751725 0x239a65fc16502d6 0x1de40e948e79726) (w 0x186464748dd91ba 0x323e2df8a6118ea 0x2e4c5fd89631059 0x1e3c2df8c8f05ea))))))) (q (q (q (q (q (q (w 0x334665f8c8e8f1f 0x28fc54485eb17a1 0x33662f5859c947f 0x339635889631065) (w 0x24ba67accff0f5d 0x22fc53084d90c32 0x1e646474cf78b7e 0x1c415d4d178d56)) (q (w 0x34fe2e588b29a7b 0x33fa68bc6af1a2d 0x355617a87991726 0x20ca4c4c0eb1311) (w 0x345c069870b1aaa 0x254c46d4d558d56 0x33946aa4d598632 0x115c68b82fb0f9e))) (q (q (w 0x98c35e4ce58d56 0x239c3e446bd9806 0x115c473878e9a2f 0x2a2468b8a8905ea) (w 0x32fc66882f505f6 0x276a3c7c0050b46 0x1dbc473c2570552 0x237a668c78f191e)) (q (w 0x13d423b42438486 0x3ac07484570486 0x11344774243820e 0x237c1b482429a2f) (w 0xda61908d488487 0x33d2668ccd119c9 0x115c3d189631726 0xde4565889e99eb)))) (q (q (q (w 0x35626aac45711be 0x2a2467a82a90636 0xbec06982f505fa 0x3394668878f197e) (w 0x1364671478f8d5e 0x2cbc385883299a3 0x1ef406c8d5499cb 0x171c0eb4cf58f1e)) (q (w 0x7cc0cb8cd883af 0x251e1bf8946832f 0x17fa54dc43b1535 0x2b142f08cd98876) (w 0x298463a864503e6 0x2d1a6aac5bf0eee 0x17842ff8601074e 0x15ec1bf8d551262))) (q (q (w 0x168c3ef85730076 0x37125a3c5bf0eee 0x18043048b03076a 0x298449882f7048a) (w 0x5fc59f857d0c32 0x1ddc2df8b470f4a 0x1aac3c787e5000a 0xde460243b599ea)) (q (w 0x1e3e28d8ab48d57 0x19441da8b2b1a56 0x17742ef8ac6876b 0x19c42e381f2956b) (w 0x19b430c864716ba 0x2d1e19781f29607 0x30162e382070c01 0x309a67ac52b0025))))) (q (q (q (q (w 0x88c3004c278bbe 0x8143044d55845a 0x34a42be83b31ab3 0x2f5e3218bd68767) (w 0x15ea239c4731601 0x34c23943b38766 0x16fc22b8bd688e7 0x34a46ac857c97af)) (q (w 0x356e60e884e9ab3 0x15f25ebc3b517ae 0x346a6afcd29040a 0x81c18082c3056a) (w 0x1864310857314c2 0x11342ff82271abe 0xc062df883319fe 0xce418080db17ad))) (q (q (w 0xc0623987cf076a 0x1ab434a8d5b1065 0xc061da84730602 0x19fc33d830d1471) (w 0x191c5ae81f288e7 0x144c5784bd78c32 0x35de19587509ad7 0x34a2578cc0b15e1)) (q (w 0x9da6c0c6690c32 0xb841da4d8d84c6 0x22f645e82749b37 0x21b26cec06b0215) (w 0x2a43ab85671486 0x173449389d890db 0x27661058580924f 0x11ba6cfc5eb1475)))) (q (q (q (w 0xb3c060c0c109aa 0x337a237c26d12a2 0x99c40444d58962 0x252625589489013) (w 0x2602299c6970a65 0x54c5be49818d5a 0x337e3568cfe96fb 0x2d221b6c36d1555)) (q (w 0x19446bc4aab8a86 0x33861b58ce099ff 0x20a6a9c36b1aa5 0xabc1794083855e) (w 0x19de351867685e7 0x9a218cc2a90631 0x2cbc5784269972a 0x253e6da894e95e3))) (q (q (w 0x279a10dc3390435 0x18742a849e786d6 0x25e13f80968aa3 0xcf2094c6990251) (w 0x2c9c4a1427f8d5a 0x1a663548a20867b 0x19da4a1c04d1aa5 0xbbc4ac46778552)) (q (w 0x28de51b8bea9443 0xcda6a9c2d11221 0x331c18043378a6e 0x10ec2f386068603) (w 0x35e660e87c6998f 0x17fa180cced0601 0x3ac1ad4da18efa 0x294c180880308ae)))))) (q (q (q (q (q (w 0x1f3c1da8d9b1b1a 0x35d43374a538602 0x356a6bac4d906f2 0xc0441983b50602) (w 0x7cc30c803a9ab7 0x89c4988c7514c2 0x113466f85bf0bfe 0x294c18087991b1b)) (q (w 0xc046728d5b0d5a 0x294e02c83bc8603 0xef2180c0d30601 0x3512672c10b00ce) (w 0x132c3474d5b87d2 0x1b943008509044a 0x24c42f288690b7e 0x142634a864314c2))) (q (q (w 0x15ea134c93104d1 0x20fc2df85730d56 0x1422b87bb0b46 0x35d423b46ab8602) (w 0x20b2372c45711be 0x1e326bac7af0b46 0xec2bd827d17ae 0x1e362df857317be)) (q (w 0x1e3460ecc1d1ae9 0xed419c82b508ae 0xc040028cbf0c4e 0x366e65f85088f1b) (w 0xad46cd878d0d55 0xc0431383b50672 0x168c41f46ab88e2 0x1ab46c6478d8f76)))) (q (q (q (w 0xed419c82b5197e 0x1aae35583010c4e 0x15ec1bc8d9711bd 0xcf26c6c5bf0ae6) (w 0x146c4908d470826 0x19bc31a83b508ae 0x309c4a38cf29b2f 0x309c5634d9b8ae6)) (q (w 0x17942ff4da58c8a 0x1424530844d1262 0x369e2df86430d2a 0x16fc6af88011b19) (w 0x2f5c31948018ae6 0x15ec1bc803b1262 0x36b62b98b5d0b7e 0x20066c686951001))) (q (q (w 0x142665f8509106d 0x200428484eb08e9 0x11c42b9857b06f2 0x356a284c5bf08ae) (w 0x125c2a780b100a2 0xde446185130932 0x136423b8475005e 0x14246ba878d195a)) (q (w 0x1426180800508ae 0x18cc6cb86451b35 0x2f7c2c281f50416 0x15ec1bc847509b2) (w 0x142422b85bf0ae6 0x18cc6d68d288c67 0x115c65f85bf0ae6 0x356e310829a8c67))))) (q (q (q (q (w 0x142400286331839 0x1b5a284c301076a 0x14142f18d890b46 0x113465685ff09fa) (w 0x18ce35685bf0f1a 0x17fc5e384fd1569 0xdfc2268da71b4a 0x18cc2b988010af6)) (q (w 0xc040028cbf08e2 0xc0628486ad0b7e 0x18ce2b98aff17bd 0xc2c09d82c50269) (w 0xd141a581f30852 0x81c11385ed085a 0x113466f85ff046a 0x1ab42df8cbf0c66))) (q (q (w 0x337a09ac2d10ce6 0x4d4498844d18de 0x1424356830119ee 0x32fc1da84570b7e) (w 0x21c0eb832c826b 0x5ac55041d78d2a 0xc2c34041d783ae 0x168431085d30542)) (q (w 0x12641c680e70b3e 0x2a2a162c51b1242 0x43408382d10092 0x115c06c814d0dca) (w 0x16fc180c3b51806 0x2bc40698b808a13 0x142441b86430d2a 0x34c121450988ae)))) (q (q (q (w 0x8d44c386088487 0xb440a388018696 0x1a5445984d91517 0x14243e98b9f0f8e) (w 0x14262df83b50ca2 0x3ac07482d106b5 0x115c06c8d5d0dca 0x5b459f435b9806)) (q (w 0x11e4168837904f6 0x1b962df84570dca 0x16fc180882f06b5 0xed46bc85088603) (w 0x3d439943018602 0x142606c86e486b7 0x9643aa81430485 0xed4180850919be))) (q (q (w 0x250c4904243826a 0x154c07484e7021a 0x115c0a688df020e 0x2dc53842598a36) (w 0xaf4498804301ca 0x32fc59f82a5154a 0x90c09a847102fe 0x24c418a81f2826b)) (q (w 0x5ac5ab87a08487 0x4c1bb430182ce 0x19b218ac019003a 0x9b40cb43b58c32) (w 0x332c14c45098c42 0x198c3338243032a 0x5fc2bf858302d6 0x2a9417f82a504ce)))))))) (q (q (q (q (q (q (q (w 0x199e03887668cc7 0x217433d8b331249 0x249613182788dcb 0x41a550c8250691) (w 0x3ac0834af181d2 0x3d4077874a95ff 0x1a9c2df83b296af 0x228a5c0c57319d6)) (q (w 0x20645cfc5730702 0x1045e44bc7826a 0xe042a384b718d6 0x18cc6534bc98ae6) (w 0x11042b246338b7e 0x2f1e5c08bc6983b 0x31be27f85070dad 0x2f4a032c07500c9))) (q (q (w 0x146c55d4bd38556 0xaac34c4abb8a26 0x1d6c1b48a808d33 0xc5c5034ccb827a) (w 0x146c6124cf78a26 0x17843034c258a26 0x3576592825b1512 0x244a6bcc041091d)) (q (w 0x91c46849138716 0x348c40e424786c2 0x25cc1808d7691a3 0x234427f8507156a) (w 0x13643b885570862 0x2d645504d89826a 0xd2c0d5827a9543 0x309c2e283e48357)))) (q (q (q (w 0x191433883b51606 0x146c2a84d8d8cda 0x6ac1688d8c8aa3 0x43408380e71b12) (w 0x11445de8d769b13 0x2c74083875501ce 0x1eea6c4cd890ee6 0x35ae3b885531ad6)) (q (w 0x1fc632187f110e1 0x1eec438c55119cd 0x35dc6b584d90fe2 0x36243b7810701ce) (w 0x2f1c3138339056a 0x309661285528fe3 0xc5c3b587a11ab9 0x155c289851b0862))) (q (q (w 0x30966128b1d0aa6 0x39c6bb8573124d 0x189c3bb82b5020e 0x1e842288d5c99cf) (w 0x35ae19080870ed6 0x9dc303860f16e1 0x2dc66c682d106a2 0x1d442a882fd0cd9)) (q (w 0x2dc628d832116e2 0x2dc43b98d5d0ea9 0x35ac28d85550862 0x339c58e810701ce) (w 0x2f1c3f88c2509b2 0xbf44d38a8896e3 0x269e07384d91b1a 0x1e9467b81070aa6))))) (q (q (q (q (w 0x1fc42488b710ede 0x254423e83b88fe3 0x9442b983810c8e 0xd440194b7186c2) (w 0xe6421e8b7105fa 0x1fc25b8c08f0a0e 0x1dc446847f18282 0x4ca468c1350fb2)) (q (w 0x39c289829b0232 0x31aa08cc1070aa6 0x23c109801316c6 0x56449a809d013e) (w 0x39c2a481191ab6 0x2762a98513020e 0xcd43f48ca10fa5 0x2743a8409f8616))) (q (q (w 0x141c27f851b013e 0x199433088d10aa6 0x41c07382b509b2 0xb4c5ac409d8c4e) (w 0x202c1a38d310d92 0x15444548d571092 0x46619a830b0c3a 0x1734337820b17bd)) (q (w 0x82e14d861d0267 0x35dc10581190265 0x1bc52e87f1013a 0x39c47880e9021a) (w 0x2f1c31382b5020e 0x9dc1858a00813b 0x39c1708119868e 0x2743d187a5020e)))) (q (q (q (w 0x2765e38627056a 0x272099c91d0aa9 0x19204ec7f10d5e 0x3382032c1a30742) (w 0x50404e420b8826 0xc6c0d08ca8813b 0xb4417e8a8904ee 0x154611b8b5a8427)) (q (w 0x6ac5978da9103a 0x205440887d90d92 0xb840d546618fd6 0x1fc628187dd0ccb) (w 0x187414e85cd1341 0xed433686710c36 0x1fc467381ab05a2 0xad409a806f0cc2))) (q (q (w 0x43407580e901ce 0x17345fc43b58c4e 0xd1c68288ae8cc3 0x140c33082d10422) (w 0x1eac3d287af1aee 0x39c4788135076a 0x20da1dac627056a 0x350a330c6ad0d2a)) (q (w 0xb4c55046658cca 0x1fcc41d81ab0d92 0x19943568d2b105e 0xb4e5e487dc8357) (w 0x3ac074806f0355 0x1eba0d5c3b5021a 0x4d40d587ab1792 0x21b20d5cbc7013a)))))) (q (q (q (q (q (w 0x1c43aa81531ade 0x1e8c3e384b7021a 0x27409a81ab0f86 0x4fc3ec41ab820e) (w 0x19964788d76876b 0x33821dac1350769 0x98c437849b0822 0x4fc16947f18c2a)) (q (w 0x6ae0d5809d076a 0x4da169c13f0f49 0xf321dac535011e 0xf3241dc4fd0a0a) (w 0x20ec611852b13e2 0x1d6c0ab8321076a 0x434083807101ce 0x21b635881350f56))) (q (q (w 0x84c00d80110e51 0x14ac1e68065188a 0x1ac41da883b1846 0x4f43ad40658642) (w 0x4d43e180e700ca 0x21f42be40658276 0x1fc413c816d0ae6 0x21b4032810900de)) (q (w 0x1f0c3d5881114ba 0x19609a85850ca2 0x13fc2838b7119e5 0xc843c58a4d048e) (w 0x2040878122848f 0x10f404780a5025e 0x136427f850719e6 0x28c04780128103)))) (q (q (q (w 0x1994669835708ca 0x251c2e68041007a 0xe04635857b0a8e 0x1d7c12380810ae6) (w 0x1ebc086806700e2 0x1f1c3c580e70426 0x15cc2a340818642 0x4dc20f80aa8147)) (q (w 0x5b405140a5811e 0x1d7c35782468157 0x4f43e3878b0426 0x6ac03280e70102) (w 0x2ac13c4081813a 0x1614084806f0fe2 0xc24086410f94ba 0x43c040813b02a2))) (q (q (w 0x6ac03287af0f8e 0x1346704081813a 0x1945e48080809b 0x1ea2032c1ab013a) (w 0xa82040c4ff0a0e 0x8940f9409d8ffa 0x66c68b8a12821f 0x6ae28187d68247)) (q (w 0xc6c335820f0399 0x32c414f861d069e 0x89618c819b0552 0x2c0c0a6851b1719) (w 0x91e3b987c70fa6 0x4fc6668709068d 0xb84184c27704be 0x75c0cd8247069f))))) (q (q (q (q (w 0x1fa43788b02848f 0x75c12387770fba 0xc260cd8308848f 0x10c44778bd710d1) (w 0x146c3b8855509b2 0x1dcc3e387d3029a 0xb12184c1d70612 0x1ef43ee87e9123e)) (q (w 0x75c12382d10612 0x66c1a741d78336 0x50404f8ae4848f 0x19cc27f8507158a) (w 0x183422e86e4813f 0x53428d83eb058a 0x1f2c3df87c70fa6 0x66c2c28695048e))) (q (q (w 0x9b410b81968613 0x60447d43b58c42 0x328a3ebc5730dcb 0xc240eb43b5876a) (w 0x21944f241d780ca 0x19ec18585d30b42 0x146c162860d10ba 0x41c07383b4858b)) (q (w 0x66c16287e90eee 0x1940eb87dd0282 0x15a42fb85a083af 0x19c289838d039e) (w 0x1854084886f0936 0xddc1b988a48613 0x1ab43b98122876b 0x48c0738ccc8247)))) (q (q (q (w 0x2d346024123848e 0xc22123ca130542 0x91c07381070276 0x9ec12f860f02da) (w 0x1ab458182d104ee 0x4d43ec85030336 0x1ef42a48d350eee 0x48e0eb80650246)) (q (w 0x75e16a82e50de9 0x41c07382130449 0x84e35783190276 0xaa41b48a3f0251) (w 0x1f1c16287d28253 0x84e19f819b0426 0xa7c14c80611275 0x2d1410b87d70636))) (q (q (w 0x896154819b0ae6 0xaa41b481290425 0x9da032c0650246 0x7dc1a5412384c2) (w 0x24e2094c2df04f6 0x741b842138d52 0xe2c1c383e50032 0xb7e0cd82c4848f)) (q (w 0x82a184c0d100c9 0x42c24e88ad00d6 0x140c0d586328417 0x6ae09a83090f86) (w 0x39c26c88710cc9 0xad43d1820b0ee2 0x161406380cf05be 0x1f1c0a6851b00ca))))))) (q (q (q (q (q (q (w 0x6ae18487bd0356 0x20921b4c0eb1b39 0x47c3328ac303ea 0x82c3b880e701d6) (w 0x33c16f82b50f46 0x1f2c0328585018e 0x35bc0a6851b0f7e 0x47e18487bd0356)) (q (w 0x22b4209845d0e45 0x146c24e89910932 0x1dcc11287c28357 0x2f243e14225826a) (w 0x82a1c3c135044a 0x33c0a08553134e 0x1e8c3578773018e 0x161419c8abb044a))) (q (q (w 0xc2408f83870f8e 0xf941b9411f80ca 0xe0c1be846708ca 0xf0c24483990742) (w 0xdd2105c4bb0782 0x119c2cf8a6302ce 0x123c01c83ab0c3e 0xe625d820b0912)) (q (w 0x119c1d384c506e9 0x122401c83830c3e 0x5041928b8d091e 0x1f1c28d87730c4e) (w 0x31409a87c30426 0xd1c1868b588073 0xe408f420b8696 0x13201cc30900ca)))) (q (q (q (w 0x13624c849b0a32 0x1f4a032c5450d25 0xe618480391a46 0x47e27f85071afd) (w 0x147c109c45d0931 0xe1e37b8b52844b 0x23f21d3c465186d 0xeae2df8381193a)) (q (w 0x13fc24cc465090d 0x2224463868e8b43 0x2ea436b8c6f0a7a 0x1a322fbc329186a) (w 0x18ce3218ba9119a 0x2d2a0aec32902b9 0x4c00e837501c6 0x57444484ff0032))) (q (q (w 0x1a4e1948c351752 0x5a40b583a707c9 0xca461a8693074f 0x18ca349cba904e2) (w 0xa62319c693066a 0x1e8464746938c46 0x217630884968fe3 0x1812436c0d11311)) (q (w 0x41a438c76b0886 0x1daa436c0d110da 0x34458e832116de 0xe9c0ae8c889113) (w 0xe9e1948c351752 0x2a2410a814110d9 0x202c42487a105a2 0x4bc2698136915b))))) (q (q (q (q (w 0xd72097c08d014a 0xd92269c257055e 0x1dcc6bf81f30a7a 0x30d417d82fd05ea) (w 0x22be5d48c890652 0x1fc2463cbaf0b01 0x1fc645787d305f6 0x2dec562832f1869)) (q (w 0x171c1038604865f 0x178c03248d1883e 0xdd4071848c80cb 0xf9400e80130032) (w 0x91a477c5cb048e 0x24d6434889f0c8a 0x24ee17e85bf1b01 0x13fc2838c9319e5))) (q (q (w 0x16fc1a88a891276 0x24ee3c58c8f0f16 0xc6c1b1813b10d9 0x1f1c3d7882f0fe6) (w 0xbd45c982fd05a2 0x26263c58a89042a 0x262465c832106b9 0x338a49dc78b1276)) (q (w 0x12324c4c48d018a 0x9921f1c58107c6 0x99617a8a891726 0x178c65a88d11251) (w 0x24a62948c2891a3 0x269e3c582fb191d 0x1d7a4f2c54506c9 0x8d411f86050886)))) (q (q (q (w 0x28061948c3493e3 0x33ca51fc43b0781 0x24d4526c4ff0a0e 0x36dc64981f294c7) (w 0x16fc30c8647042e 0x32fc4348935042f 0x12dc4cd49358a06 0x2aee05b80e29543)) (q (w 0x3172572c1951511 0x2fb445f8b010c32 0x18ba580c5bf10d2 0x320c657462f8556) (w 0x2c0e281824711de 0x2c7a5a5c3e506e9 0x31041214b1f8552 0x2d3621f82648487))) (q (q (w 0x2d1a2fbc76f0bed 0x22224f2cc3513ca 0xca444c7e9115a 0x22b60f280338496) (w 0x1b2a5a3c0cf07f1 0x2d4e1e8872300da 0x3440868af115fe 0x146c2aa83eb156e)) (q (w 0x1ddc466889495ff 0xcba44acba9112e 0x225427f88cd06ca 0x22bc3bb8ba90c86) (w 0x2d1c58e432f84e2 0xd2c42581d686cb 0x1c04391823f12ca 0xb945dd4895828e)))))) (q (q (q (q (q (w 0x2adc48e87231182 0x146c594855507d6 0x1e942fb87ba912f 0xbec1c083e28bef) (w 0x22fc30c861b05fa 0x19742df8b4790d2 0x17de3d285f70a36 0x16fc3288b471121)) (q (w 0xe9c46688c2968f 0x222428386330902 0x22bc3e943a7968e 0x1fa21d3c3a70f7a) (w 0xe9c138832f0fe2 0x186c1c08988865f 0x10c42ff43a790d2 0x174c0a085550c67))) (q (q (w 0x16fc43486350cf6 0x146c32e832f0a36 0xbec694432f865e 0x21a445f861905fa) (w 0xcbc2fb465d8b7e 0x10c411a8604865f 0x5342fbc5550696 0x1fc628d867b0ba6)) (q (w 0x123654c82830919 0xd2c11a823f10e1 0x51c24682470bce 0x223c3e987a10486) (w 0x186c65685bf0ca2 0x22fc16888690c8a 0x18d416883a70fe2 0x1fc62df8869117e)))) (q (q (q (w 0x2a2a400c2d11001 0x21c63f884d90b7e 0xb841a5823710d9 0x1eec424880b028e) (w 0x1dc42df88711166 0x325a438c7f109b2 0xd2c1a382350616 0x16fc3e98d7f0bc6)) (q (w 0x2442fb488985a2 0xf9449885e5068e 0x24616885bf158e 0x179c2f187a11261) (w 0x8d44c386048bef 0x222404885f70696 0x141c27f84d90b7e 0x2463f8887105a2))) (q (q (w 0x7cc2f386330aad 0x2b1c3e988c70306 0x22cc30c861d0f42 0x51c0488a6118ea) (w 0x141c27f84d90b7e 0x13643b888710fe2 0x24ea048c32f0fe2 0x2932197c091134e)) (q (w 0x16fc65688b311a2 0x7ca2fbc0910f16 0x27c44f646338496 0x24c424682470bce) (w 0x186c32283a70f8e 0x1ebc3c585bf10d2 0xb44048832f0fba 0x1fcc2a8886c874f))))) (q (q (q (q (w 0x1f1c09f82d1105e 0x22b2246c7dd0f5e 0x4ec0a1875f0886 0x179c4f880930696) (w 0x141c526848d1262 0x1e2c2df82d1074e 0x20dc19787dd0f5e 0x18221d3c0910bee)) (q (w 0xd2c11a89f10842 0x35d42ef8cd8891b 0x22b45de81f28bef 0x50c3af8443011e) (w 0x16fc170848d0276 0x16cc150408f8f16 0x110c019448d8616 0xd2409d81430ebe))) (q (q (w 0x6cc0c58093091a 0x60c0f985e713e2 0x1f1c463816d030e 0x141c52685f7011e) (w 0x31d445f86190c3a 0xcbc3ee83a714c2 0x16fc048878b0f5e 0x155448e8afe8067)) (q (w 0x68c14c408f8a36 0x50e5ca87728123 0xfac55b891d0e01 0xd1c11d88250aaa) (w 0x34c2197c51b0696 0x281c44b830f15d2 0x1e9c24886950f76 0x4821d3c1470f66)))) (q (q (q (w 0x8e067810d0046 0xf440d583650e45 0x2adc1f58555123a 0x9ea067c51b0282) (w 0x2aca08dc11d0236 0x1bc4b3411d80de 0x6ae59388488243 0xb942a88ab716cd)) (q (w 0xd9628d832f0266 0x146c0994443828e 0xb9411d834a8267 0x146c0a383ea891b) (w 0xcc35787a48bef 0x1f8406747f18a92 0x19443578b231656 0x33e3f885490066))) (q (q (w 0x176633d82210bb1 0x31c0358c3919c1 0xfe424d81070216 0x21b61e887f1823a) (w 0x154a438c18d0bb5 0x225226fc51509be 0x15bc2b9883f1622 0xe9c0d5857b0886)) (q (w 0x316c1c086950b7e 0x1524019855507d6 0x2672221c0cf09be 0x47428c886d0362) (w 0x163c3a288708363 0x117c24986cb0b16 0xe3424a8ce48927 0x162c438858e892b))))))))) (q (q (q (q (q (q (q (q (w 0x124c3f88745092a 0x6c427785570862 0x15bc2b9883f16e6 0x21242bd816d023a) (w 0x16fc59f83a71016 0x146428d84df0d2a 0x152401984430702 0x6c6067814d019e)) (q (w 0x152401983a7019d 0x20e42fb8364874f 0x15ec2b9878d0fee 0xe9c0a685a30702) (w 0xcc34a81b1019e 0x20e2067c5bf0a92 0x31b20d8c849010e 0x136440043658d5e))) (q (q (w 0x190c656869514c2 0x32436543a78b7e 0xe041de444381aa 0x1f82277c07d0927) (w 0x3bc1ad45f7862e 0x1b2e19585b486b7 0x2cfa3a2cd5511e5 0x2b9464747f18702)) (q (w 0xaa4357831b0532 0x27c6564801997e 0x504047409f8d2a 0x1f843de809f0fd2) (w 0x15ec31088010faa 0x16fc1c08d950cc6 0x3441a7408f819e 0x7dc2e988bc813f)))) (q (q (q (w 0x2ba441287070c06 0xf443808431046a 0x15541f5834b068e 0x51c17084df0266) (w 0x7de28d8b271856 0x234400e801906ed 0x32b44598ba909fe 0x35821a7c5bf0d2a)) (q (w 0x198e3e984df81a2 0x18846ad81bd0541 0x7dc1958b571003 0x19ba0fbc16d0cc6) (w 0x198e30c8ce911da 0x7da436c0f506ed 0x365459f857b069e 0x16fc047838111b2))) (q (q (w 0x732047c0cf197e 0xbdc4988db7032a 0x23c152817f154a 0x1b9a047c0cf197e) (w 0x1b1a067c1f304da 0x5cc36d86bf0ff6 0x864130826301d6 0x9dc083812904f6)) (q (w 0xb84068834b068e 0xd3e532810c83ef 0x7de17080d103ee 0x1b2236dc16d0cc5) (w 0x2d64438cac315e2 0x4fc1a3834b061a 0x2dcc0b687f09113 0x222443881d68fe3))))) (q (q (q (q (w 0x1fc409f811d0aa2 0x1ebc6ba8d2b0cc2 0x1fcc417882d0066 0x27641f14033811e) (w 0x19860aa87a487c7 0x11342df83811b41 0x124401986ad096e 0x1fc601e81888067)) (q (w 0xee20ebcac303ad 0xa82438c3c300b6 0x4f43af488f81ea 0x225e0648af0912b) (w 0x1d2446d80df04d1 0xa9440485b50b66 0x111c00942698f16 0xcc438248ad8876))) (q (q (w 0x1272134c78b04d2 0x31fa198c0eb0722 0x1b2c399439188be 0x7de09f81f68d97) (w 0x298a382c6ad1269 0x34ac12b8365191a 0x22be04787dd0b7e 0x22be45781a703ed)) (q (w 0x23c45782690f8d 0x9a60e483c2811f 0xce0198705011d 0xca047c1a3111d) (w 0x12c42504033973e 0x25c40f9488f8a5e 0x19243258b5d0b36 0x17745e5868b0c32)))) (q (q (q (w 0x2052457c3230d46 0x33bc26c84e90836 0xba456a48bd908a 0xcd43f081b1108a) (w 0x20e43c988af1092 0x12d45d641b19092 0x23361538a9e918f 0x2e42468c0f914e9)) (q (w 0x234625888d10c46 0x1e4c3f083230be5 0x5341d345f39092 0x212445e85f311db) (w 0x208c42488d1105e 0x4c00e87208be7 0x12d444d48d18032 0x205244dcd15108a))) (q (q (w 0x1f8434d889b12ea 0x226e15382ab0f96 0x247642284f119dd 0x118406a86fb0c2d) (w 0x2c74058874d0d82 0xf3c0f085af1322 0xad2230c7fb0b5a 0x155428983171ada)) (q (w 0x6440d38461086e 0x1c5c38986eb0e4a 0x163402983930e22 0xf1c0ef83cb0b16) (w 0x226c48e85ad0b56 0x17cc0d888231092 0xaa41d387e080a7 0x247402985a30f66)))))) (q (q (q (q (q (w 0x208c424889b1082 0x17da029c5f30362 0x2474029814d0a86 0x223a029c8231092) (w 0x186c2d1858b071a 0xaa451588410f66 0x6462d685ab0556 0x141400c80130e41)) (q (w 0x1e4c67d8c9b196e 0xc5e2978aad0c86 0xc5a1e3c4b1105d 0x1a5c55684250666) (w 0xc5e534852f16ee 0x1ecc199c5a30b15 0x16ac15382a51082 0x2f043e544618b5a))) (q (q (w 0xe3418b884508c2 0x16bc2d483c714d2 0x64641781910fc2 0xc5e23184ab0941) (w 0x17cc02980f90321 0x14e0d888491046 0x57e2d685ab02bd 0x208c0c8c0f910e9)) (q (w 0xf1e2ef8a8e8363 0x20e2230c9a30541 0x62c2c985f3873a 0x128c1c686230542) (w 0x3e42d685ab094e 0x21142d58a930616 0x1b060418aa48bef 0x148c18887070e5d)))) (q (q (q (w 0xf3c0ef81e10796 0x14c25885f683bf 0x12c467d41e19046 0x65404b82988623) (w 0x2aa44068931006a 0xa9446483110e42 0x234204bc2670f26 0x90a188c4fd0a0a)) (q (w 0xc2c15081a10d5a 0x16ac2d787930cfa 0x62c230424384ce 0x16bc121883902be) (w 0x1ecc07c82670b56 0xa6a04bc311012e 0xad435685bf1a0a 0x90e19c8627034e))) (q (q (w 0x208c07c862302c5 0xe3425887fe82c7 0x62c0cd88390b26 0x58c14d82a10386) (w 0xc2c0ef82430f66 0x25c07c867d0356 0x19cc2d685ab0b5e 0xc4441180530a92)) (q (w 0x18aa04bc1b103c2 0x25c42084b30d52 0x208c298882303c2 0x3cc07d8720812f) (w 0xc2c07c829a82c7 0x6c62d585af0cfa 0x13fc0b18b4f0949 0x106c5cc8abf095a))))) (q (q (q (q (w 0x12a20b1c4630f26 0x20e41ce8dad08aa 0xa8440a818b02be 0x1ecc07c88bd02c6) (w 0x6ac152830b0a26 0x16bc3c981b10cfa 0x99c33988230b56 0x70e466882282c7)) (q (w 0x20bc0e181631081 0x12a40af85f282c7 0x6c414f86230316 0x16ac2d7867d0616) (w 0x19cc0d580f90a26 0x2345448b2482bf 0x57c15a8151026e 0x1ecc58e8763117a))) (q (q (w 0x19f418586270f26 0x205406c85ab0b5e 0x6ac07c851315f2 0x31620afc7cb0ce6) (w 0x20e42c9838d1716 0x16ac0c5819b037a 0x116c00641c38b5a 0x97c13c8617004e)) (q (w 0x211402481c30542 0x5345e08107021a 0x16b42d482a90fc2 0x16bc33e830b0ff6) (w 0x2be440a80d90b56 0x19cc0d580f90a26 0x20bc0b1815f0f96 0x70e4118053012e)))) (q (q (q (w 0x12a441c838d0b25 0xa7c311818b0336 0x16b40af81c30362 0x16ac2d7867d0616) (w 0x58c0d580f90a26 0x25c41780530ce6 0x247c23b415f9046 0x1d8c03c8cda8357)) (q (w 0x1a9c422897d047e 0x1ecc3f083850c56 0x12d454f82ad0556 0x144c59341b18282) (w 0xe7c0d8872119f6 0x144c69341b1896a 0x210425a81b1164e 0x20bc0b187cb02be))) (q (q (w 0x14e4118053012e 0xf4c22385ed19e1 0x1acc41a409783ca 0x14ac27d856482bf) (w 0x6c629a8c1c82c7 0x16340b6856f0af9 0x1dfc40d41c38366 0xfcc2de41df906a)) (q (w 0x2ee4206885c83c3 0xc4635c8d8a8487 0x1e421e5c44d0ac5 0x1f6a1e7c4fd0c8a) (w 0x236a230c7d90066 0x54c61145238552 0x159603182a08ac7 0x164e3e181350f89))))))) (q (q (q (q (q (q (w 0x2d32294c5291ad1 0x20ec3588a610b7e 0xd7a2d7c6b110d2 0xa8c17d81830636) (w 0x12dc0b0435f9636 0x16bc281866911de 0x58635883cf06be 0x5843238b9319bd)) (q (w 0xcc34c879882c3 0x1de41ae435f8f06 0xd7c0aa81608b5f 0xc6c65c835c82c3) (w 0x2c6c17d86b10306 0xd7e32888b90546 0x2a0a2f9c3970941 0x118c255894901c6))) (q (q (w 0x17de00d87870f06 0x55c3ad80710205 0x21d42b580e70276 0x20ec068852d0872) (w 0x19c2081c4b10d62 0xf3452185cb06a6 0xf3c358810306b2 0xbf43f841038962)) (q (w 0x172c20386711532 0xd4e358844506fe 0xf341acc52d1335 0x185e25886b106a6) (w 0x344665810510e9 0x1d6c03886171076 0x1eac1e781031502 0xd7c2fb880f0f86)))) (q (q (q (w 0x33ec63e410382c2 0x2524581852d062e 0x2a82082c4630956 0xc5e35885350a06) (w 0x2fe430c861b07c5 0x91c5af85cb0cd2 0x40c2818105062e 0xf3c358835f0bee)) (q (w 0x39c60b410382c2 0xaa41a68a8911b6 0x1f1435883190276 0xc6c2d74317998a) (w 0x2fe433685cd0c8e 0x33142fb8105062e 0xaa40b083cf0d62 0xf6a082c5030206))) (q (q (w 0xe5c1dd88b700f6 0xc5e2968cfb0872 0xf8e1e6883b1889 0xe1445b8cfb0e51) (w 0xf8c29684b1062e 0xc5e3588783079e 0x2a240ca897f0531 0x34418b82d1069a)) (q (w 0x1ac43c183190f86 0x3cc37343178552 0xc5c1338b0b1a76 0x40c1548105101e) (w 0x236c544410382c2 0x23c2082c2a9069a 0x586154833f01f2 0x40c09a8787067d))))) (q (q (q (q (w 0x2c4c3e2416182c2 0xc5e09a80c501b2 0x94219fc25b19f9 0xcfa128c35116f2) (w 0x1c43ae86b1089e 0x5843d68317021a 0x25b219fc103026a 0x2b2c54c411b8236)) (q (w 0x23a413b83790c2a 0x5b4128836105a2 0x1d7409d87870236 0x2a041908135027a) (w 0x1e1c358813d0eba 0x4d41af87c5062e 0x46e2df833f0206 0x94629684b10be5))) (q (q (w 0x22dc67d8ba306e9 0x12c421c839704a2 0x14141a943178a5a 0xd364ea8cd6867f) (w 0xd6412884d903d5 0xd3436b41eb8962 0xd7c069833f03d6 0x46c0b083cf0d62)) (q (w 0x40e0ab813b0206 0x12820b0c4b11491 0x4c5a783750a62 0xf940f5c019003a) (w 0x1ac40818a4302c2 0x40e08d84b1079e 0xf3208dc4b103d5 0x30f20f5cb5f026a)))) (q (q (q (w 0x132c5a7433f8a5a 0xdc21a6ca2715f2 0x41a1a8c0fb01e6 0x2e6a012c10b004a) (w 0x2b7c4da43538476 0x70414d435f97fe 0x70619580f90542 0xf1a1f1c52f17dd)) (q (w 0x299c47d43c78732 0x44c1824439830e 0xa41b64113980e 0x43423d84770092) (w 0x143ed436d820e 0x14b65f0881c889f 0xc420a4c1490599 0x24dc2c142cd82aa))) (q (q (w 0x9ec13b816d0c1e 0x344666431185c6 0x4d401988108b5f 0x59c0b5859e8be7) (w 0x1f1401985928bef 0x19b612b89da8c2f 0x1962338c5bf17bd 0x190c3cb469989b2)) (q (w 0x1b9e22d84768d63 0x5942a340cd819a 0x1404520416b82d6 0x1bee35a862c8dd7) (w 0x50a383c9bd08ed 0x19ea38bc77305f6 0x1c862c684110c16 0x162a0a1c3050285)))))) (q (q (q (q (q (w 0x25e2392c58d1766 0x554523472f8616 0x7c40f381428e9b 0x79e06987068287) (w 0x159a0f8c4f705a2 0x13dc383476389f6 0x1e5e07c8ca28f27 0x1f8628084fb07c9)) (q (w 0x1b223f8c4110725 0x122a3fdc0cb01ae 0x12bc24547ff8956 0x99c20282b0901b) (w 0x210613386248563 0x1b1242ec4bb090d 0xc9c182488f81a2 0x72a182c2c303ca))) (q (q (w 0xef20e5c2a50332 0x17c52d489b8892 0x22e613382a314f6 0x251245ec6351709) (w 0x23260f28205041e 0x213c43c82a70fa5 0xbbc13d48cd903a 0x23be0b688d181a2)) (q (w 0x1fa4477888d0c5d 0x18bc068892a8c5f 0x1146bc462f909e 0x24761c08c32911b) (w 0x1bea446c88d140a 0x12ec317491f8556 0xb8c6d1462f909e 0x247648e88fc926b)))) (q (q (q (w 0x2b4a406c4631019 0x18bc466493781e2 0x24dc43a462f903a 0x118c65d84fb158e) (w 0x2d0c08348cd895a 0x21421a1c1410686 0x2dc1a6850705de 0x1e8413d88d50e66)) (q (w 0xd3606284ad08c6 0x37c399839f0685 0x233441b834d0fa6 0x106c1c084ad02da) (w 0x207401f8041018a 0x80c0fd834a8687 0x141e0c3835a869b 0x20ac01988ef10a1))) (q (q (w 0xd0c28388cd8fa6 0x2332283c81d0c5e 0x18bc40e85071a6e 0x119c5d245078686) (w 0x334c1688698919b 0x22ee37b88ba8d33 0xa943d080df0d95 0x3ac6df82408d97)) (q (w 0x1bd437686c90df2 0x9061a583470432 0x126c20884c30e55 0x1be60a680fd10de) (w 0x2b5c15f821d03c5 0x1cae0b688490366 0x69c3c6838117c5 0xb5c15f8c649277))))) (q (q (q (q (w 0x21242de87370d8e 0x20ac40e803310a2 0x18bc28387e90686 0xe4424a849a857f) (w 0x1bbc1c0845101d2 0x195c4da82e30682 0x1dac15f83f715be 0x2124395823f046e)) (q (w 0xd0c415803310a2 0x185430785070fd2 0x207431785b91276 0x19c3bf8836857f) (w 0x8ec1a681b9029a 0x20740b6893b057e 0x16e431785070fd2 0x1be630a86f8857f))) (q (q (w 0xd2c1a3821903c5 0xfdc37c834d0e57 0xb8c130827b1b46 0xafc3dd817f0fa6) (w 0xcc428816d1092 0x1fa41a1882b103a 0x183c056862f0a0e 0x20ac40e803310a2)) (q (w 0x18bc28387e90686 0xcc1748850857f 0xd0c41585070fd2 0x1fa44f6881d0c5e) (w 0x103421b46f98a0e 0x2d423b5c5570aa6 0x1b0c3688d731586 0x117c06380b48da3)))) (q (q (q (w 0xfdc1b486d101d2 0x78c56f8d4d0582 0x1eec11f823b023a 0xd1c10c880b1092) (w 0xcc42882e9027e 0x1ccc089821e816b 0x5f42da86cb06b6 0xc2c05a82a502ee)) (q (w 0x1be409f82e9068e 0x1fa415f8c850fa6 0xcc428816d0a0e 0x18bc40e83431056) (w 0x44e1748c72816b 0x11e423b837919a1 0x5f62938c9a82ef 0x36446f83790621))) (q (q (w 0xafe2b9857e843f 0xae2160c53b048d 0xfd46a24343873a 0x49c23d8b3900d6) (w 0x34c083811d021a 0xfd625a8cea824f 0x155a22fc6a11631 0x2742283c4e910b6)) (q (w 0xe43e245b58b92 0xe5c009462f873a 0x2a743d146cb969e 0x107c1fe8d7e8da3) (w 0x13ec6bf441f8996 0x11c41fa85928df3 0x1b2c252493b8fa2 0x118c55f8af90a76)))))))) (q (q (q (q (q (q (q (w 0x259e353897a9293 0x1f0a4a4c0f91291 0x24ee3e8893b12ce 0x25b64e5837919fd) (w 0x25c621f844b1afd 0x25f62b3856d0a4e 0x1f4452285131a1d 0x143e184910c2e)) (q (w 0x1e8c2d185ff0ba6 0x256c26c828c92ff 0x11344bf85b90b82 0x185c3e887c902aa) (w 0xa3668f87cf0922 0x2a4c185893d06c1 0x182430385b90ba6 0x124430b87d10c6e))) (q (q (w 0xa3412b8d1f0f9e 0xa3635c8155089a 0x25f452486eb0df1 0x24f635c81550956) (w 0x28e4363884b1525 0x11640f083f30e6e 0x11ec57082f10c22 0x13dc3838a1f0ca6)) (q (w 0x18dc3e587bf01a6 0x24f43e187a30b46 0x1f3c3e4828d0f8a 0x32e4304484b9a3e) (w 0x19743ab843f04ca 0x1ae442587d110f6 0x31c43aa42658ee6 0x27ba32ec13b02ae)))) (q (q (q (w 0x1db43e1484b8282 0x304165476d8f9e 0x17942da89828183 0x2e4c3a786071afe) (w 0x21ee3b9864b0c92 0x1f3c25a8bad0f9d 0x1f144c687c2927b 0x1f3c34f88f892fb)) (q (w 0x11c43b6469f8f8e 0x24f434f84f112fa 0xb0234fc7cf1276 0xaac3e742c18a82) (w 0x1db428887ce8edb 0x1f1428d884a8a23 0x1a7c3e98325096a 0x144628887cf1276))) (q (q (w 0x14443e38d1f0f9d 0x4d450e87d08a23 0x291452f84968d3f 0x24f62238bce8edb) (w 0x1f4c34f85430f89 0x25f6069836c8d3f 0x4ec4f789b3081a 0x13a432b82d106c2)) (q (w 0x10044ec497f8f96 0x1974225856906c2 0xf9c2e4897f0f8e 0x18d432485e31afe) (w 0x35a46c1868f0c32 0x1dcc191869f1462 0x2db22e4c7d30672 0x1dcc2e482530d3e))))) (q (q (q (q (w 0x2a2465c45c98fa6 0x10cc2a7465d8492 0x1cdc39c86fd170e 0x32ec37c44338b7a) (w 0x1a7e231841b14f2 0x17045f146f98956 0xe7420f83b88dfb 0x51404d441f95ea)) (q (w 0x26e21884510eaa 0x1d540a2c14b0219 0x26c1e1806700fa 0x1e8c1c0803f018a) (w 0x106c20f87c90b46 0x1f1a03ec4ad0702 0x180a03ec07d0df2 0xff4286409b846a))) (q (q (w 0x64e0c987bc883f 0x11343aa89ab0f8d 0x1be626c843108a2 0x2e0a39cc86710c1) (w 0x1ce2430c63709b2 0x1282210c421083a 0x2f8a39cc4af08c6 0x2f3432c48678b86)) (q (w 0x13dc17481e692ff 0x1abc5448c8e930f 0x1f0c2c2896c9313 0x185c26a87c700fa) (w 0x25b6328893b0f9e 0x1be4435c86b1afd 0x262449e8609198e 0x1dcc357865d131b)))) (q (q (q (w 0x10ec435499b8b7e 0x16fc49e86090df2 0x1d540a789c890d7 0x266c3de843108a2) (w 0x1f43e18cdf0f8e 0x194449d87cf0c2e 0x4541cf8b9c80fb 0x14ec07c813903b6)) (q (w 0x1e8c46c846907ba 0x17b42d18231045e 0x1a541ee896d0f92 0x16fc03e860310d6) (w 0x194449d87cf0c2e 0x6f40e4889c822b 0x11ac4678c590e96 0x1dcc07c81db0c3e))) (q (q (w 0x1f3c30b85bf11b2 0x168c3d186511276 0x10a41e3842d0f92 0x1dcc08a86cb1afe) (w 0x185c2df807d0c06 0x456328893b0f9e 0x17b4116822f1681 0xf4c4a386210ae6)) (q (w 0x1a5403e8603022a 0x1f3c30b85bf10d6 0x35fa03ec6511276 0x1f2208ac53b0a82) (w 0x1e8c6af85a30ae6 0x1b2c51f8d7e829f 0x9b40e042318ee6 0x53c1278db70383)))))) (q (q (q (q (q (w 0x185c3b985bf00fa 0x1f6328893b0f9e 0x47a0a7c6af0cb9 0x1f3c30b841b14f2) (w 0x70a08fc6511276 0xc2c3e9867907b2 0x53469883a70aa6 0x9443ab41c38b7e)) (q (w 0x185c26c81c30f8e 0x188415a87a3046a 0x357c2b987c90c3e 0x1dcc0a787bd0b7e) (w 0x194449d87cf00fa 0x19bc6a987c68387 0x357c30c81c30f22 0x53c3de82350b7e))) (q (q (w 0x70430b41c38ee6 0x93c328893b0f9e 0x7060e187731b6e 0x1f1a0e1cab10af9) (w 0xf660e08cdf028e 0x70466f87c713c2 0x76a216c11f0f86 0xbc4ab465d88aa)) (q (w 0x11d423b83e9005f 0x144c3e5854b0cba 0x2ae430b89c90a3a 0x152e328893b0f9e) (w 0x1f0c0e08cdf1b71 0x15bc497465d823e 0x180c2e9858b0c22 0x1f2432e85570862)))) (q (q (q (w 0x10b42a5838d0c5e 0x1f41ec83a70fa6 0x70466f87c70b7e 0x263203ec11f0f86) (w 0x70403e87bd0d5e 0x2bea03ec7730b7e 0x19fa08fc5e30a7e 0x15cc0ce41c18bb2)) (q (w 0x1dc1cd8492833b 0x27ac05b8372874f 0x35fa1ecc73918a6 0x118c47e442d8a02) (w 0x152e07c84a28927 0x1f1c0a085530a26 0x162e23184d90a02 0x22c22ecc5130b6d))) (q (q (w 0x1baa2c5c58b08c6 0x39c1d6462f8d72 0x50424980c5020e 0x121c08084d6875b) (w 0x162c08a83ac8203 0x45434f87c6822b 0x7e41a44115895a 0x1f427887d083f3)) (q (w 0x124e34a8ba8875b 0x1f422c5c6431b81 0xf645c7465d80fa 0xf6623184af181a) (w 0x10b234fc8c51a11 0x102c121442d89f6 0xb0c103810e8487 0x11dc1f88d44821f))))) (q (q (q (q (w 0xcc3f5420788f2 0xe8426246eb900e 0x1d5e2b98bdc8e73 0x7cc3c8c46d1229) (w 0x1e746138b5d1b0a 0xa1c14980c290d7 0x170443540c384ce 0x1ce4645873104ce)) (q (w 0xa82435c7570ae6 0x8be0d08a3b045e 0x22762128a850039 0x22c623685730b3e) (w 0x99c1618291050d 0x100c613801c850f 0x9f4148c57f0afa 0x186c2b9846f10aa))) (q (q (w 0x11b405f846b08ce 0xa1c458859c8587 0x2ee2b980bb0586 0x19342cf889d0b39) (w 0x15cc13380bb0c4a 0x21541408290850f 0xb2414380c3016e 0x189416582c70c9a)) (q (w 0x2ee13385730176 0x7ca061c2e90fb1 0x2ec00d81a10eae 0x7cc1408d90850f) (w 0x99c05b822f053a 0x15cc14380bb0036 0x15f4108828a850f 0x3bc11742118306)))) (q (q (q (w 0x2ec143821103e6 0x2ee13385730036 0x1d02117c5730e71 0x2ec11787290d56) (w 0x5943384287854a 0x1d240738cbc8523 0x322c39487410e66 0xc84151809110aa)) (q (w 0x24605d82670ae6 0x1d22161c15b0e91 0x15cc0ad87391916 0x141c46042c98176) (w 0x195c28b851d05ce 0x13a44f7830d061e 0x1fbc40f814d1526 0xb24411880f0fb6))) (q (q (w 0x1cca164c0910c6e 0x15cc16487391916 0xa443ce42c98176 0x7cc5eb846e8523) (w 0xcac1338bab1262 0xa1a01dc5730076 0xee2b9803b1916 0x146c422807304b1)) (q (w 0x20a43f38073906a 0xa4401d88511036 0xdca048c0910592 0x166c0b381a31916) (w 0x96605d85730b3a 0x1ce41b842878bba 0x60c108857f0086 0x84605d82670ae6))))))) (q (q (q (w 0x1fc26c85130ac5 0x2441de895b0cf6 0x18dc2dc85ef0be2 0xdc439987310af6) (w 0x15cc11783b506e6 0xec12c85d30176 0xee2b98c8b050e 0xe34549870913f5)) (q (w 0x1e1c3c185f70522 0x174c01d81671af6 0xee133858504b2 0x61c2bf88fb06e1) (w 0x16742cd81a306e6 0xec0b580bb0ae6 0xee425b82c28123 0x15ec2df85f110d6))) (w 0x28c05a83730e82 0x177439c8c8b0702 0x11c40b580910ba6 0xee05d85730076)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,2150098844208105591415719610859524),(4,14563614787),(6,3173137230899041058820),(9,119860593524869),(10,136349576364152),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,32987496529925),(18,2147663877),(21,69826370871355),(22,468400752277233669),(23,3911115110478942609429),(24,3136216737647807332357),(25,139102516093015),(28,139103724535895),(29,15503900853),(31,14430150804),(37,468400752277356551),(38,252569087675446006927650267140),(39,27808467073959402814881796),(41,876630),(46,999908529421893767),(50,140204713124047),(57,76170591349091988121755713),(62,16980017204),(64,9335169515514951745656),(65,869298644079419554),(66,14295916708),(67,140204712976574),(68,53332622876737),(71,127006345150599),(74,3910998008641085620268),(75,1144040762948034725),(76,25692477882694733395968004),(77,130857723101233),(78,6567788570246478528544),(79,11140603957),(81,15503892644),(82,62568921720526574835605640),(83,7674638251220450508936),(84,1153045214162182304),(85,15503892517),(86,68727664902209),(90,139649050722388),(93,15503630483),(96,1017931177758515355),(97,954868682508107837),(102,50583239565331),(103,7121271970452378763414),(127,4686035998007800537120),(128,340319257460493890709275695937201821098118),(129,16980385985),(130,76471679385110996365615254),(135,105016045478050),(137,68723839205393),(138,118211795648564),(140,55616122018262019586916372),(141,8302016736099391078562),(142,2751725573),(143,140204712845519),(144,29139809861637),(145,32989308690452),(146,1121527164602957921),(147,414377898989133856),(148,292763115857379348),(151,42207532655818064223487422742362464392),(153,572010484829118496),(154,16979255381),(161,1135012671562997812),(162,53327656263688),(164,35738154770449),(167,139101174374562),(173,572025879535558743),(174,1148557006153949346),(175,1157563659410440288),(176,1153045214095073440),(177,8302021240249244057760),(181,1745059),(185,1315075283132653572),(186,1315079681447600132),(187,9445872423179762704404),(190,1013430327178879126),(196,810742502202318980),(200,15101255887),(201,7084360425569883127860),(203,77077544414110445611589794),(206,127008022798471),(210,1035923583082487942),(213,414377898989232148),(216,8302025743848468381841),(218,633896633858761954218373800058),(221,69827377856572),(224,13503588686185123004494),(225,8707881108122894729257),(229,6678514081137014407303),(235,32038969482772916761436166),(236,906210496653136089734894305340),(237,122060220809414),(238,174830805057599),(239,1134981881210339412),(240,200118431686700),(241,4649056922773817245740),(243,68725651447868),(245,9335034403677772824780),(247,572025878663045180),(248,12684599381),(249,102266259734690),(251,47833118318632),(252,292768064733552672),(255,1139534415548506272),(259,3136315798696392441860),(261,122106193731489567527477280),(262,98967322140813),(264,127005741129890),(265,51683154124822),(267,9445872514447617368226),(269,1135030814108885116),(271,562997787881906229),(274,69825095983126),(276,118761551470739),(280,65894427130823214699184180),(284,127008761045158),(288,144294180267732053650733324581469654499332),(289,468430991934496847),(291,119861063303365),(296,123709488251087),(302,21104030009139818081447655068085469228),(306,69521536531968042248167476),(308,7969930296329575407781),(319,626465670110148971608518500514),(322,106115422920873),(326,69521536531968039496376372),(328,15503483004),(331,572010484829126673),(344,9187347842952919793812),(348,123709555261636),(349,1342316552),(350,12148088980),(351,15503753380),(352,122609976647877),(354,1040422781911310423),(358,15101075625),(361,105564390883361),(367,1040424431178752087),(373,29140078370836),(377,869294245227544712),(384,15503483006),(385,138551351550132),(386,1148556456263917743),(387,138551150149807),(388,1139537711398051893),(392,882774250803863572),(393,106115490029732),(394,124809201172684),(395,123709488226466),(396,9445872482559229968544),(397,106115691282594),(398,1148524020670759074),(402,977380083239649332),(405,12819202210),(406,140200551743650),(407,2576128492271751800856476037488672),(408,56631157776391),(409,4464607518428148318249),(411,9445881522747591794850),(414,38387896237737305700835372),(415,77379554463065167384281233),(417,1040455223477985476),(422,59927746158624),(423,270245116848013317),(424,968382232652865668),(425,562985690569449504),(426,6509723656),(428,9445746396616225120463),(429,139648111247486),(431,119688268305298858082418720),(434,1139540462057037993),(435,17114652887),(436,47831507533831),(438,32039928803546090067722260),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(445,178125984538628),(451,33551602663459632861003820),(456,6308945939),(457,1468220762757849094),(458,1468229558850871302),(466,1035945575865442438),(467,959381083732123783),(469,139102718173332),(470,98962556821556),(473,9445795939510727901352),(483,1892559),(485,1153045214564942040),(486,981901280825409620),(487,16980386011),(488,15053020595190753755202),(490,923326993851793540),(491,138553499295956),(492,9187478468785342161058),(493,932334193106534532),(495,77380661420840224095264902),(496,986377388634980484),(497,1148557008301646014),(498,119860593524899),(501,53332622811168),(503,140203706269883),(506,16980582615),(508,1842020080779714564),(509,15168315597),(511,140753461944496),(514,869298644079460514),(522,38387453479846891496267846),(524,968383332164452484),(525,14765711573),(527,1135030266232520913),(528,77380661294731738014687439),(533,468412297619251205),(534,8302030245798761365556),(537,21103705478204945688656695683333849105),(538,563003284902903825),(540,959367887847587973),(545,1842008535035191302),(551,7896071221203576725568),(559,1148544913673683120),(560,9335016377178527531072),(569,2576168108166656024956687278940204),(582,35737148137504),(585,140204712829133),(586,7674728292422779461664),(588,990912329042010308),(610,127008761233543),(611,52232909922324),(612,828761849185075333),(617,9445602264933595521193),(618,127008694296791),(623,4362510372),(631,959381083128144017),(643,563003285440143392),(644,9408879907523628703906),(645,213312571277356),(648,106114952658996),(657,869299193432580246),(658,2150175607069896720337864199553028),(660,9445881521098324664513),(662,1121512867796861012),(665,140204712927439),(675,15168348324),(677,122060287959250),(678,563003286044188737),(680,571992889958408224),(685,382851049645481989),(690,896320791397974151),(696,26374619235),(700,122606351818844),(708,572024227247915055),(709,9445881522747390787746),(713,1139528367697461300),(714,9408708773487171616928),(715,138551351550127),(720,1139531116745236676),(723,68726724976693),(727,4362510358),(728,855785087692963860),(729,123155436830816),(730,140751247114413),(731,8389402718),(734,200118431744044),(740,77378373709265926932037673),(743,1017926228882333860),(744,130304812490844),(748,14966300769),(749,1648386740299874350),(756,140203236540623),(758,1144045712428351662),(761,1139533859148005463),(763,15503769763),(777,9408956501705730130040),(779,1139528365549494324),(791,8302007727800557510816),(793,837766849014022289),(798,69826371084375),(799,69826370846779),(800,631416522428970897253002395718),(807,1144052860663316666),(813,1121513967375269952),(814,12080611380),(815,1153061709319880894),(816,1013402285940146216),(817,626468994877572400713564594212),(818,127005942448278),(819,1116971880478482441),(822,106115221495971),(824,16980435108),(826,69823657410009289765077124),(827,140200685936800),(833,1157563659545428159),(841,116011228922022),(844,7859258835235798753388),(847,9408965499556988289186),(856,17114833084),(862,25692699171557777468342276),(863,1751936540138848260),(864,106115020169378),(865,1787965337157812228),(866,563000534983155732),(867,1751958533056086060),(868,1823994134176776196),(869,981902929958592674),(870,81919790981188),(871,140204444491992),(872,1121515066551074856),(873,3186967),(874,14429986997),(875,981897982156013608),(876,3318043),(877,626468994877572400713565511733),(878,3219749),(879,3252517),(881,3350821),(882,124259109511301),(883,50583239294995),(884,1153061707238965410),(885,558512880086581315),(886,1769972931565568044),(887,1787960941393371154),(888,121504558489687),(889,1679524),(890,1819512527466643500),(891,1842030525603495980),(892,121510062096436),(893,16711688376),(894,15503827140),(895,14499618272979467206722),(896,14942340130748496445506),(898,139103322153129),(899,563000536660934676),(901,53332153114644),(902,3252549),(903,2662693),(905,3252551),(906,3318087),(907,1139516820946182196),(908,32040297801484556246286402),(909,3318097),(910,5192866378962946214104366151377065),(911,3557179428),(912,38387453524891683795820582),(913,32039854998555396720312336),(914,98531513050719486512644174),(915,756685010740740136),(916,954843394345042004),(917,38085074320371410448777248),(918,864771401797632064),(919,860256254814593077),(920,1134987379439861884),(921,1143994578694602878),(924,15503999111),(928,963850593599782998),(930,77379960187834952987254920),(931,1035908187637710950),(932,1008886589873487968),(933,810728206269186100),(934,9445746394417134698689),(935,140754602811568),(936,1040435979876663446),(940,1157562007659970644),(945,77379554490088964776173728),(946,563009331411722260),(949,12396648917279309037584),(950,69823804583092030018347090),(952,572010485164728385),(954,828759099801927813),(956,869296994543542434),(957,2150098844208105591415721020260358),(958,8818579613909079687364),(959,15101239432),(960,8818579613909079728336),(962,140204444541154),(964,104466155503782),(966,9371981909726180876393),(967,69825498636373),(968,1017933924859789459),(969,68725181480980),(970,1148548762702717136),(971,140202162405542),(973,9445602264933327044669),(975,17181909161),(980,1117012568181407864),(986,16980598980),(992,123709554753669),(998,4021867631414518071340),(1003,127007888580741),(1008,1013431426489106595),(1009,572024229798355023),(1014,140753462108365),(1016,1468225711097044998),(1018,9408969986663807099028),(1020,563009333223759925),(1021,1824004582758588422),(1022,105007723020320),(1023,8302003224201265709204),(1024,1022421580360491158),(1026,1116972980930379896),(1028,117110136447109),(1030,1121514519011033236),(1035,123709958054101),(1042,14905541226988472623148),(1048,563017029469773901),(1053,9335065932723455115348),(1056,137454121795765),(1057,554003234286264358),(1059,32038674249289998237212676),(1061,68725987065941),(1065,46732801212438),(1066,104465954152598),(1067,69827377741886),(1068,51682885672982),(1069,68725181653069),(1070,1121517267790217412),(1071,46733271195701),(1072,121504558719041),(1073,8486371573100229017768),(1074,130857387319462),(1075,15503753389),(1076,140754468946140),(1078,124804704387204),(1079,51682885394454),(1080,118761216049287),(1081,7969876220142590550098),(1082,123709488226454),(1083,972894631594729605),(1084,16711852216),(1085,77380661425331727685287988),(1086,130306355986516),(1087,9445746397716005191873),(1088,1157562001754161216),(1089,8523224517304854429828),(1090,1017933926738911410),(1091,977386680309416000),(1092,2576128489248662484062457617760260),(1093,1157565308677881920),(1094,8117540287061784068261),(1095,68725651243061),(1096,990897479594508352),(1097,13540387581146570522690),(1098,123154966773793),(1099,47832312840211),(1100,1148541614803321025),(1101,923346788416626824),(1103,140754468700356),(1104,140200082030742),(1105,16980394180),(1106,127008761233577),(1107,15503909033),(1108,7084378484502506225728),(1109,127008023158934),(1110,14631444613),(1111,140203236270242),(1113,1153061709319864508),(1114,8486475169086804394118),(1115,122060287959175),(1116,140200686035079),(1117,2211045118801780238390740591689772),(1118,137997098688577),(1119,140754468700348),(1120,262470492037476332793191841836),(1121,140204712902852),(1123,17114800343),(1124,1153061158020030629),(1125,959370087072440467),(1126,972894630655205523),(1128,8389042212),(1129,105015844151461),(1130,118761685926023),(1131,563017030140862524),(1132,15839076485),(1133,855785096015585430),(1134,7121280983148990349448),(1135,47834460618772),(1136,139104194666704),(1137,116010826121366),(1138,77380587521269540660576461),(1139,12953395363),(1140,382843355748802580),(1141,1144045712428294318),(1142,140204711878721),(1143,11073986613),(1144,12349366422),(1145,869295894495019144),(1146,69827377766453),(1147,9445746397715198877729),(1148,17181909217),(1150,118761551708308),(1151,15167946861),(1152,7969876198701979140116),(1153,121504424476732),(1154,1135045109840847052),(1155,69827377725500),(1156,17181909173),(1157,140204511707358),(1158,572025878327337013),(1159,7822068051783042080809),(1160,53330676514864),(1161,1017934476562047109),(1163,1153045214430666912),(1164,68723033915428),(1165,68725651243059),(1166,7969952805530478215300),(1167,2040001),(1168,572010484829143110),(1169,274854729019115366590001463342),(1170,29139474219027),(1171,1153060607996166317),(1172,9445881521098727366875),(1173,90714071801876),(1174,2150190453584585897409895756611588),(1176,1139514621721690274),(1177,7342632901535245418628),(1178,563000535318700068),(1179,1144032512986611838),(1180,140754200305877),(1181,136901278269492),(1182,17181548720),(1183,101167217803412),(1184,1017921276314861628),(1185,342312608973602825),(1186,9445877009802451091630),(1188,1139529467410686114),(1189,103912238432348),(1190,130300517498972),(1191,101167217688724),(1192,137454121795771),(1193,10805764116),(1194,1319612968828518444),(1195,3911115110478942609412),(1196,68725181481013),(1197,69827377856604),(1198,122601385640006),(1199,1139534965237235890),(1200,50583239802933),(1201,53332018872373),(1202,436884902143926289),(1203,16980582613),(1204,97311141625888),(1205,53332622934081),(1207,563000536660975669),(1208,1013429776953016372),(1209,140753461969069),(1210,140754200223957),(1211,53330676531260),(1212,563003284097843253),(1213,17181909205),(1214,3911124121526622322720),(1215,882795695307456572),(1216,139103322087600),(1217,1148555905367113890),(1218,68726725238869),(1219,8389304385),(1220,139101174349986),(1221,9445602263833815408807),(1223,572010485164728352),(1224,53329065590801),(1225,10133700628),(1226,563017029805252677),(1227,1062957276078612647),(1228,32947139699609123953328172),(1230,119687567288493311217205314),(1231,1017928977325973682),(1232,69823804956923239918264470),(1234,50583239688245),(1236,869295895099072681),(1238,50583239565348),(1239,138548599619708),(1240,58035080926042198874169384),(1241,563003285440167968),(1242,1783483730447679532),(1243,563009333223923732),(1244,10804690952),(1245,1017921271952220180),(1246,68725651431484),(1247,563000536661000252),(1248,141303955308668),(1249,382843355278901268),(1250,46732801212424),(1251,136901815607429),(1253,6510256196),(1254,15973802153),(1255,2535563671855448907461402672087084),(1257,136901815607460),(1258,22542136016913),(1259,1148557009107083426),(1262,8523413694878959665321),(1263,53332153114677),(1264,53332622876704),(1265,6510329948),(1266,1153061706232332450),(1267,262474421489161483201370275844),(1268,136901949825159),(1269,1121518367436087446),(1271,563003286044188704),(1273,17114652870),(1274,1148555359906652350),(1275,1126004373065261210),(1276,1017935024974962810),(1277,47834460635158),(1278,8389042226),(1279,572010484829044787),(1280,140754602811585),(1281,47834460618805),(1283,9371909852130196578344),(1284,972895731307806868),(1285,972891881876004997),(1286,8389140528),(1287,122058341245070),(1288,68727664713781),(1289,1040426083063971990),(1290,68725315903541),(1291,16711950520),(1292,9445881522748464136256),(1293,15101255815),(1294,8389320789),(1295,68725181661204),(1296,8389304373),(1297,15503769766),(1298,1013430327178879174),(1299,972895730300788883),(1300,140754603163873),(1301,1148555359034204353),(1302,6936804533563976507539),(1303,869298644079460476),(1304,9445881505701604638784),(1305,9408641212894684561472),(1306,8389304402),(1307,127005942497415),(1308,314470321470415540720478142508),(1310,69521019982594984262156422),(1314,69827377872990),(1317,972894630654935133),(1318,9335061429123894853728),(1319,15503909030),(1320,53332018733109),(1321,936857587298918535),(1322,1040435979876712623),(1323,69827377668156),(1324,140753462108336),(1325,1148524020201046182),(1326,47831507435527),(1328,140754468946108),(1333,1153027619626959008),(1334,140200686092433),(1335,131403989008559),(1336,101167217893526),(1337,569517103277352646072947966097),(1339,9408668239440653861014),(1340,14430150863),(1341,140200686035094),(1342,1148548759816642722),(1343,14228299911),(1346,1851597),(1347,9408970012501860516002),(1348,1139516821281816738),(1350,1153061708312854707),(1352,106115020144790),(1353,69827377872958),(1354,9445881505702812680354),(1355,1135033556780195901),(1357,140752992198832),(1358,16711876777),(1359,16711868600),(1361,17114652841),(1362,12617949353),(1363,138553499295951),(1364,846777897163571333),(1365,1148557007630278818),(1367,118210252177589),(1370,1076487319165960318),(1371,69825498669088),(1373,98966181159044),(1374,140204712845505),(1375,139102651064525),(1376,1117015317564457080),(1378,981897982156210240),(1379,1144034165945630846),(1380,887308094182588581),(1382,1148524020469465248),(1383,797194311400980488),(1384,106115624247446),(1387,4362584112),(1388,8389484636),(1389,120960709206164),(1390,972895730905170070),(1391,68725651284027),(1392,8389361723),(1393,1117010915222388856),(1395,14227832899),(1397,131404995559591),(1398,9999482888),(1399,103366241058964),(1400,47830903455763),(1401,17114833118),(1402,127008492937429),(1403,106115490029716),(1404,122060220833942),(1406,140204712902846),(1408,1153060609539670184),(1410,1148539963723653282),(1411,1135025313731870844),(1412,68725651152941),(1414,1004420927289540672),(1415,46731995906053),(1416,3837386691975785865248),(1418,140754603188439),(1419,9445701345220748083264),(1422,53329065574417),(1423,9445881489759759892649),(1424,262470492037476332790708486148),(1428,69825297129531),(1429,141295700901952),(1430,130857722839185),(1431,17114833121),(1432,123314344747336099095494722),(1433,572024229395554336),(1434,572025876515348512),(1435,108312969494662),(1437,1148555359436914878),(1438,76170185763930494244798588),(1439,16980148388),(1440,118210252128422),(1442,15503769769),(1444,1148557008100040866),(1445,65894242622850078675615876),(1449,2150158271677774314969486728437766),(1450,68725584339004),(1452,14905446628855839596585),(1454,15503999151),(1455,981902380337037398),(1456,1148548762098712766),(1458,752158315127275528),(1460,50583642480708),(1461,121504558719036),(1462,1148539963723579554),(1465,468430988847120391),(1466,136354073288824),(1470,140202833838225),(1471,68725987065888),(1472,1139547610426015912),(1476,119688342092277903713206338),(1479,1121517267924459668),(1481,106115355779234),(1483,66498779337645340180627590),(1484,118211795656837),(1488,1116998273120755880),(1489,118761216065669),(1491,563003285440069692),(1494,17114800344),(1496,1153051260938985617),(1498,490934145456111620),(1499,32946623168259260972310589),(1501,35738154803217),(1503,5172564151737207253092909745405990),(1504,563017030878896181),(1505,1035950524204638342),(1506,127008090284179),(1509,1148544911525945506),(1510,13154680941),(1512,1148557009173881022),(1513,139104932790465),(1514,7342560826347343609896),(1516,2990417),(1517,990912328840544404),(1518,15168086189),(1519,15839584420),(1520,17114800312),(1521,15839584452),(1522,92369111253032),(1523,959367887847833733),(1524,7859128219301800099880),(1525,15503769735),(1526,16980582584),(1528,53198824209243672341971077),(1529,76773910803985302521897000),(1530,123709823819986),(1531,1035925232349929606),(1532,9445872506202488479932),(1533,140753327890608),(1534,563003285842878496),(1535,563000535318634528),(1536,1153045214564901024),(1537,5704802357),(1539,959366236768223379),(1540,137454457340082),(1541,1148541065248735328),(1543,6509740052),(1544,6510256150),(1545,69827377668161),(1546,6510313552),(1547,3557031958),(1548,6509994006),(1549,53330676203540),(1551,1153061707239112879),(1552,1153045214564942039),(1555,15503999183),(1557,69825498636355),(1558,15973802199),(1559,1153061707440578750),(1560,46733606690866),(1561,950367285595668612),(1562,140754602811582),(1564,123616465476733269268643844),(1565,5704515606),(1567,972895731106570390),(1569,14227628085),(1571,123153825849411),(1572,972894631594926228),(1573,572025878461669447),(1574,1076417492459208774),(1575,1135012671898615963),(1576,999917878962176135),(1577,1121518367436087431),(1578,16711950552),(1579,16711950551),(1580,16980394148),(1583,12080816263),(1584,572025877991931983),(1585,15503532167),(1587,8389140542),(1588,1153045214564942037),(1591,9335047913926496157736),(1592,46731995906065),(1594,140754468438203),(1595,9445804952206936891567),(1596,118761551200403),(1597,1153061706366836926),(1600,69827377520690),(1602,562985691106394148),(1603,121502545084448),(1605,15168086149),(1607,1153060605781311650),(1608,103908211408928),(1610,8228220748206714683528),(1612,120411020517526),(1613,999919528296767638),(1615,123709555245192),(1617,140199679279254),(1618,123709689569415),(1619,139103322210492),(1620,104464745938995),(1621,7010510428019333283922),(1622,17114833116),(1625,1139548160517439581),(1631,2072739),(1632,1315079681783144452),(1633,572010484829167648),(1635,140751381332143),(1636,1134986277444886544),(1638,4362256404),(1639,9194446868),(1641,120960574963860),(1642,117112082432093),(1646,563017029805154349),(1647,16980385968),(1652,1022438075987951764),(1653,16980582616),(1654,16980582569),(1655,16912310364),(1656,130855843766437),(1657,1008926177124515936),(1658,1013432525530955909),(1660,68725987065921),(1661,122060287959187),(1662,140754468602032),(1664,7969952822025636069509),(1665,828759099802173573),(1667,9371756706103030153236),(1668,9408965508355497230498),(1669,8117526774614708363397),(1670,1022421581635739802),(1671,9445746397715535364256),(1672,563003285440184340),(1673,2150190453584401461496005454520324),(1674,563003285440045109),(1676,2576168108166508387948204992708652),(1677,8486358059002610696360),(1678,4026966052),(1680,1157548810567663656),(1681,17114833127),(1682,15838257189),(1684,1062973768954380456),(1685,141304223498304),(1686,626473226450000462390811525308),(1687,972894631460651144),(1688,53330676531248),(1689,46733808074805),(1692,436899746557763616),(1694,2751627281),(1695,1153061709319610556),(1696,149741855825782718108185127149784916967428),(1698,342311506039324676),(1699,76473265944723366846775390),(1700,12752191651),(1701,7084364967106554347584),(1703,3579082728200118837280),(1704,88255421988844984502124548),(1706,140753327480999),(1708,9445795939510123921576),(1709,124807321944214),(1713,1153061709118496958),(1714,4058752127206894723113),(1715,17114652838),(1716,1153061709118423233),(1720,161083554308100),(1722,8486511172590022500448),(1726,1013416031178473632),(1727,981897982156111924),(1730,1135026966690889852),(1731,1135030815786934396),(1735,9371756706652786171986),(1737,15168020649),(1738,13154754729),(1740,9408668234492650209430),(1743,17114652847),(1745,563000534983155748),(1747,1148557007428952226),(1748,14905446628856040955950),(1749,1135006070466060309),(1755,102266461036706),(1761,9408979012007554154658)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a048c3a30989 0x8be1b883890bbe 0x46c3a484f112b5 0xf6c55a85bf0e62) (w 0x15ec0c385b907aa 0x7cc442822f0afe 0x166c2fb81a10422 0x24405d82670b3e)) (q (w 0xec1ce85730076 0x846234895e8077 0x8be0c383890b01 0xc4a12cc1830b9d) (w 0xa1e18d84050306 0x1eb2161c0d30f25 0x1f9a164c7ab026a 0x91c2bd42cb85de))) (q (q (w 0x1f3c00287c4848f 0x4d441343898f86 0x83420343a39032 0x119462f848a876b) (w 0xa845d0829e8807 0x13ec28086d688db 0x131613688d288df 0x219a089c23f0225)) (q (w 0xfb446045638702 0xd2c1a386590432 0xcfa2c0cbff15be 0x34415d433f82ae) (w 0x7641fb88928577 0x130c31b89070caa 0x215c20b86370cae 0x192c0cb41d99526)))) (q (q (q (w 0xc2c63341978c32 0x32fc3ce45cf8eee 0x26a22e7c5cf0bef 0x313434846ab8552) (w 0x2912384c6350c16 0x2802110c8570442 0x140c41d47578d46 0x1e4e2818a4c8eef)) (q (w 0x205a41dc5371815 0xc7c29148178a62 0x10e607084388a47 0xd0a294c6490a51) (w 0x118c3ff43438962 0x108629f84208fff 0x86a143c31f050d 0x1abc647421b8206))) (q (q (w 0x85e65f821690cf 0xe1a435c4bb1119 0xf9408d43878b56 0x223606489248237) (w 0x16021afcad906bd 0x113422f458195b2 0x4244a189fa88bf 0x237c22b847707e2)) (q (w 0xc20889569127 0xe4fd889310b2 0xe344fd80e71425 0x5940bd819b168a) (w 0x95c15481cc9127 0x1f4c428821f0fd2 0xec09a8aa30336 0x39c655421f9126))))) (q (q (q (q (w 0x18dc54989fb0616 0x3654509489388ae 0x237c4fd837901ce 0x1e745a2838d0336) (w 0x174c4498dab026a 0x2d140cd89cd071a 0x1cd42b8803b043e 0x1409a81a70b4a)) (q (w 0x27c3f3421f8b0a 0xdbc38c45718fa2 0x18dc44988310b5a 0x115c24b85210c7a) (w 0x16b62e18bfa8b4b 0x15c450986b904a6 0x27ec07385a50f3a 0xe3401d8585026a))) (q (q (w 0x15cc2ce85d31446 0x17041da86f28ae3 0x169603882ba876b 0x182412d81350ed2) (w 0x4d43e8844d0d72 0xde449585828c7b 0x18f43f38dab11be 0xec3e8821f0f72)) (q (w 0x39c001463d826a 0x237c23b83f10cca 0x115c31382b51b56 0x26ea001c135108a) (w 0xde432682cf05a2 0xc6c08b845708f2 0x1f4410f80031b56 0x17046c284c10076)))) (q (q (q (w 0x7cc1368c27026a 0x15cc5ae863d0b86 0xba001c57102ce 0xbe23a847715b2) (w 0x1db428f852109ee 0x115c00186371062 0xdfc37e40038ae6 0x26145db8b688ae3)) (q (w 0x115c1e284e116aa 0x4c1b989f2878b 0x18f6563801d0032 0x13646c785dd0f29) (w 0x18f41bf85c1076a 0x113422b803b184e 0xc180821f0ae6 0x1a843248928843f))) (q (q (w 0x4d450e88508c7b 0xe001821f0c7a 0x86e09a821b0fcd 0x3ac1f880291a89) (w 0x11dc23c810d01d2 0x115c069813f199a 0x168c3dc821b043f 0x1409a8a1d107a)) (q (w 0xcb43c440038006 0x19961738bba8437 0x1bf62e1824f17f5 0x173e19485cf0659) (w 0x1672017c831005d 0x1c6630c89830446 0x46a39ac5370dd1 0xd0c1e384d506fe)))))) (q (q (q (q (q (w 0x18e426186568687 0x13562978dc28987 0x1db6151831b0531 0x204a3c4c6ad17f1) (w 0x312a3cac1350066 0x103452248318822 0x364c0f9440f881e 0x22766ad88db1127)) (q (w 0x224e310826d1125 0x227614d826d1139 0x22c63dc80330f55 0x23e2295c52b0ec5) (w 0xa9c4a7469d8d3a 0x15240af88f88ec7 0x119427d8bf482bf 0x233e0a58768918b))) (q (q (w 0x2132469c2ad0df5 0x21ca46dc15f0006 0xa427386c3133a 0x11dc07480eb00ce) (w 0x237c1bc8107021a 0x12fc22b8807108a 0x236c41a849108e2 0x102c26d8b2089cf)) (q (w 0x155442c855300a2 0x201c422849707d6 0x35c46d883508ae 0x30e4026810a80a3) (w 0xf42026c45707f2 0x14540268b311a9e 0x35c06580510a32 0x115c403884509ce)))) (q (q (q (w 0x20d40a088db106a 0x236c039404d91b6 0x1ce1f4895680a3 0x81a205c3071315) (w 0x214c1b48b0f01d2 0x1f446d5814d08ae 0x226a26dc8db106a 0x222c31644e786fe)) (q (w 0x216602687e70556 0x278446d81411069 0x20d442c88510a36 0x242449d485991b6) (w 0x14442c4873809a 0x14602688731382 0x21ce324853d0d19 0x222e5758a530349))) (q (q (w 0x2164028827109b5 0x1ac0db40518f72 0x134469805089b7 0x14410f87e680a3) (w 0x1e401d818880a3 0x168c41e85630146 0xa3c604421f8f72 0x39c1958a130ea2)) (q (w 0x13340a080d1020e 0x1f440c4804119a6 0xe646c284650076 0x15c410f81df077a) (w 0x11c405183810ac6 0x11442d1883d0f3a 0x14ec0ed41df8f72 0x139c6c2821f88d2))))) (q (q (q (q (w 0xd523a8c3c7073a 0x1e439880bb1b56 0x20d43a8806700ea 0x206c02688290686) (w 0x168c41e862703be 0x1194604404d8f72 0x7cc6c2826d0c9a 0x15cc3ce8b5d184e)) (q (w 0x206c03ac5710ac6 0x1ee42d1883d00a2 0xec6d58b1c80f3 0xd0c41a80751036) (w 0x1343b480791052 0x1363dc85a3107a 0x25da03cca2f0625 0x13ac40d40bb8616))) (q (q (w 0x1cc402b81ca83bf 0xfa44d941cb8a46 0x14422b814d08ea 0xd563e187c50b26) (w 0x5343df83690131 0x11dc06b847506aa 0x2663e287c308ae 0x8821aac2e90b01)) (q (w 0x1a8463443e98a36 0x11c4274809888eb 0x164e08a87c28133 0x21cc12785b51afd) (w 0x1dcc34d8c35152a 0x216651a893a8ea3 0x216244dca6f1a35 0x23e242cc7c308ae)))) (q (q (q (w 0x95431948d38d66 0x1acc49c885884ab 0x18cc62b87c48c67 0x18cc67c87c68c67) (w 0x144c31385110f7a 0xe143a548599276 0x236e1cf885919f6 0x236c253838506a1)) (q (w 0x326a46dc8590ee6 0x282c37948df81f2 0x187c2a548fb888e 0x8c22a5c8590afe) (w 0x23ec2a5803711be 0x216467d88b70e96 0x12646bf423191b6 0x1d5437c841d0892))) (q (q (w 0x19c03883c3077e 0x14443de80990f86 0x1f1c49d82310c4e 0x21ac042441d8c66) (w 0xdc2a3408590ba 0x122a24cc61f1866 0x1be41e1849915da 0x1f0c0d3814d010a)) (q (w 0x189c28887bd0132 0x18cc3e3893b0462 0xe043e14085883a 0x1ef449d8099010a) (w 0x18cc3e386270a22 0x2ec2042c6d10462 0x15343de42318b86 0x18cc3e3893b0a22))))))) (q (q (q (q (q (q (w 0x10760428627064a 0x107428983350ea1 0x2643d180ff0fa6 0xc9425a87c5029a) (w 0x1ef431987c7010a 0x21649d86270a22 0x70207fc34d0375 0x1c043a1851b0c6e)) (q (w 0x16143df87cb1666 0x1f4427684dd0c6e 0x50428d85530072 0x55448b43258fa6) (w 0x11545fa441d8d72 0x10b401c87d118c2 0x1f3c00187c30812 0x8e44494511810a))) (q (q (w 0x152e0cd87730c42 0xe0c2a6c455090d 0x3bc3a5849b096e 0xc2c150808f01ce) (w 0x16741c685d30cfa 0x1f3c00187c3114a 0x1ef2319c19b010a 0x15cc31946d198ce)) (q (w 0x152c01c87d10c6e 0xc20e87c28a97 0x18ce04287cf0f8e 0x4fc08e83691111) (w 0x1d0e3df87cb05d2 0xc3418788bb0679 0x4fc24681bb0cae 0x18cc3de82e90da2)))) (q (q (q (w 0x1efc3e5854b0f46 0xe43e886370b0a 0x3562288c7c70a22 0x1ae44ad85b90ae6) (w 0x1f443d187430f7a 0x10b42ef89cd0072 0x1f0c28884d90df2 0x2143e787c70006)) (q (w 0xa8201cc7d3064a 0x11ac079826f133e 0x6040bd874b03e6 0x224c5a043258ee6) (w 0x19c43e88a930616 0x67411c85d3064a 0x1dcc0cd8573139a 0x6763e980390f8a))) (q (q (w 0x1d2c694818517bd 0x76c6bf846b0b82 0x15cc04883c7043e 0x1f43e88a450a26) (w 0x1f142e98a4f0b32 0x30b40ce87d30072 0x328a01cc0390f8a 0x66c01c826f01de)) (q (w 0x73c10488d8830b 0x318c3a5817900f6 0x1f0a0bcc19b030a 0x1f5c1c687c513f6) (w 0xa840738b45114e 0x5e4196819b0a12 0x30220c2c0390ee6 0x318c0c2874b017e))))) (q (q (q (q (w 0x66c28482a1032e 0xe43b98179065a 0x11544ae869082f3 0x1dcc45741858c36) (w 0x1fb46bf41978072 0x6762ee863d0d42 0x8260f9898312a1 0x1f1c04c87c30ac6)) (q (w 0x17a41c68185033a 0x1dcc4f98d9f0bba 0x1ef42b987a30072 0x1f3c30b87d1032e) (w 0x2660bc80850f8a 0x26604c83670071 0x5e633986a30b91 0xe601c83350131))) (q (q (w 0x1ba204cc8930535 0x65e35085370dfa 0x2fd20cec9870cb9 0x45430b87d110c2) (w 0x2143e7819d0f86 0x185c63387d0843f 0x8e608a80850f9e 0x1f443e2851b19f1)) (q (w 0x6743e181150c2e 0x1f1a192c0850f9e 0x2be210fc325043e 0x64a284c0f90a86) (w 0x1f440a687bf06aa 0x145428c833900fa 0x1f0c3e985090f8a 0x87c1d687c7033a)))) (q (q (q (w 0x1f43e88cf90f8e 0x16042ab41938f8e 0x370a1aac4f105d2 0x2ffc39545118a06) (w 0x1364174813f15be 0x144c28887d10f96 0x1f0c10f87d30326 0x64c5fa8773033a)) (q (w 0x1f0a288c19d0f86 0x152e0c9819d102e 0x19042d181970f45 0x125c07383350c22) (w 0xe43e48773093a 0x333a0cbc0850f9e 0x23f437c83bb018a 0xe3425b8bf50702))) (q (q (w 0x1f4c0ce87c3032e 0x1f142888193043e 0x87c3e985370a96 0x25c41e041938326) (w 0x126c1c684b708ca 0x115423187c501ce 0x65e0ce87c30326 0x19c10fc13f0215)) (q (w 0x28f20cbc0e7032e 0x1446007807b056a 0x1dc02c82b511c5 0x2143b985110e96) (w 0x64c23383390072 0x14460cb819d0f86 0x1dcc15a89331a5d 0x12dc04286230672)))))) (q (q (q (q (q (w 0x119c3a58ca50a22 0x6743e1819308ca 0xa8418582388a97 0x188c3a5854b0332) (w 0x1f0c0cb819308ce 0xe0c45a4197833a 0x12dc2888197001e 0x1f0c0c984630072)) (q (w 0x1b943a54197833a 0x119c30f81990473 0x14460ce87c30326 0x119c30f80f50471) (w 0x8e60ce87c30326 0x8e41928ca30fa5 0x65c3e381930c46 0x33e43e842398a22))) (q (q (w 0x1f0c0c984630c2e 0x1f3c0cb87c7033a 0xad444d4325810a 0x146c3e983351216) (w 0xce401c83250a26 0x118c3e286230c36 0x2140ce87c30326 0x64e11c81970f8e)) (q (w 0x13b42a783ed0ca5 0x6762338cd2832f 0x35a211cc45109dd 0x1f0a192c6a310f6) (w 0x10d43e5811512fa 0x4ec2a98557081a 0x1d5403e87d109e2 0x13be0c987bd02a2)))) (q (q (q (w 0x1f1428d83250fa5 0x10c42a9851309de 0x1f44278813b0aae 0xc960c987bd00fa) (w 0x94c31a894b1599 0x1f4c3518b6d1ad2 0x1ef43b985130a36 0x1f43e883250326)) (q (w 0xeb61d689e3075a 0x1f1408a884b0f85 0x13be03e87d1075a 0x195c10184330e45) (w 0x145c28e863712b6 0x10ce4d9885b09d2 0x1f4c33b81790f45 0x1f0c27781410866))) (q (q (w 0x1f2c1d687c5022a 0xc940c987bd0f7e 0x227203ec07d0fa2 0x2620bcc32101f2) (w 0x1ec3ba40998a46 0x64c16687bc8643 0xe43e485a30f46 0x15a2192c0850f9e)) (q (w 0x1ae429b8757085a 0x55422684910712 0x1f1c0c987bd064a 0x1f4a042c08500fa) (w 0x1ef401c8085051a 0x21603e87c70326 0x194c16885b90369 0xaa412b84f70cae))))) (q (q (q (q (w 0x18dc35c803904ca 0x1f43e381030fa2 0x4543e181930f7a 0x1e8a01cc0850f8a) (w 0x1ef435c85c91b26 0x186451885930326 0xe43e98a2b0a5e 0x1dcc35c80850f8a)) (q (w 0x64c3de807d0f8e 0x1f606989528073 0x192c32b87790f35 0x2161918d690c6a) (w 0x28aa08ac14706a9 0x12c43a641938c92 0x9960aa856a836b 0xe20a7c14f19bd))) (q (q (w 0x21c410428d880a 0xc96226871c810f 0xe2627e850516bd 0x26521d6c2fb0071) (w 0x37c0e543f187e2 0x1de415e880900f2 0xcc0bf879d050a 0x23146c383ba80f3)) (q (w 0x90c39141cb896e 0x1c42aa8ab707d6 0x20d428d8141021a 0x201c42283810396) (w 0x2bdc06287b9009a 0x16403188b910a2 0x2aa439881a3107a 0x1e7420288cb04ce)))) (q (q (q (w 0x26bc54841cb8546 0x101455481cb0487 0x72e13382a30f3a 0x99c1518be70485) (w 0xa160a88bf08487 0x12dc097442d935e 0x1c43b4822902a2 0xc7c39889af0f72)) (q (w 0xa143b4412f80ce 0x2d940338071025e 0x67c02687b902da 0x2cf2097c2230456) (w 0x10b453d428581be 0x19c111822b025e 0x5b45b280710ed2 0x99c0cf82850512))) (q (q (w 0x90c3dc82a3009a 0x26ba097c4910396 0x99c1518a7117ce 0xa1414389e8833f) (w 0x21343ce819f0562 0x72e1438298833f 0x2c1a097c12f033d 0x67e414826717ce)) (q (w 0x67c121c28715a1 0x4be3ce82a3025e 0x200a0cfc6ad11c9 0xec01c40098012) (w 0xa2638a8392850b 0xac641480511035 0x1d121c9c51b0b6d 0x95c3048945076e)))))))) (q (q (q (q (q (q (q (w 0xfce1f98bb4885b 0xee2219c5391935 0x10342ab44ef8736 0x141e283876a8a23) (w 0x27f417784f11235 0x153e25689488a97 0x14922c0c8550071 0x2c741b485530162)) (q (w 0x2c60a58991086a 0x6ec35f83f70a15 0xbbc52e8d0705d6 0xe221ac03901a2) (w 0x95c190450b8546 0x14bc37445938552 0xa7c20580ce8b33 0x6ea205c31b15a2))) (q (q (w 0x11340da45c985de 0x1c43ad41b58d72 0x16d612985b48c2f 0x203a319c8ef0de5) (w 0x18cc158463d9442 0x1d72325c103036a 0x197640787ad18e2 0x192c01c81551af9)) (q (w 0x140420e464b8022 0x4a325c64b083b 0x1ae41918529185e 0x123c01a8c9e8ce3) (w 0xe0c25b801309f6 0xe661cc82b889f7 0x113435c8bc304c9 0xe0c27d8399001e)))) (q (q (q (w 0x113425b8ba3096e 0x15ac0548cf484cb 0x132c2b6439982aa 0x1ae41cc44fb8ad6) (w 0xc40e4399889a 0x98c21a46bf9056 0x1eac21ac03913fa 0x29ac01c863d0006)) (q (w 0x1afc004859302aa 0x19c413282b10732 0x4401081b50c96 0x99635c8103123e) (w 0x1e1a1ccc5b91a49 0x10d22c9c7830006 0x1fac3d588d102e2 0x40c158863d0006))) (q (q (w 0x29ac01c82cd0d7e 0xb362c986b902aa 0x30bc5af80030799 0x1ae416683230a52) (w 0xdc41b982b8859b 0x12dc1f28019003a 0x10d65358038879b 0x108c1c084b70571)) (q (w 0x12dc22686b90ad6 0xee41cd807e8573 0x12dc22683810efe 0x2a6c3c0439b82ae) (w 0x1ae41cd825714b2 0xae41e684b7089a 0xb3446282cd079a 0xc1c2f642b984ca))))) (q (q (q (q (w 0x1bf418d859906ba 0x296418b86c1114e 0x40c15482570cda 0xdcc1dc42cd8d72) (w 0xc1e07d80f306a2 0x6400e83710771 0xc5c183817d0d96 0xcfc03f43178962)) (q (w 0x12c451283c107ca 0x1f40be433f802e 0xcfc1cb83e509f6 0x1ae416683170f06) (w 0xf92166c4b1089a 0x113418b433f82fa 0x1f842938c20862f 0xb34231825107ca))) (q (q (w 0x99435c82b9062e 0xb360b286f28573 0xaa42da83070815 0x12c422686b90206) (w 0x40c2da840a860f 0x62437943178d72 0xa8c1cdc6b90b6a 0xc1e1668307062e)) (q (w 0xc1c07d80f307a9 0xc40940fb859a 0x2c1401c42cd9042 0xc5e15488f2860f) (w 0x164c07a80ef07a9 0x36642f643c1883a 0x220c2918a590b6a 0xf4c35c82a904ae)))) (q (q (q (w 0x554535839a879b 0xf0435c8593079a 0x99415c80fb083a 0x55636a803881f7) (w 0x6ec132c20104f5 0x15e404242b985da 0x21615486a30cee 0x1654582812d14f5)) (q (w 0x1b021e0c2a30737 0x2f642de43cd91ce 0x2c741f2c3ed086e 0x2bdc062895b0aae) (w 0x2fcc32b82d105e2 0x5044f1851d079a 0x13c431b86730072 0xac403c812e879b))) (q (q (w 0xe41e686d51052 0xe0c0708a4a80f3 0xb4450e88110cae 0x99c1518aa90c6e) (w 0x28741148810825f 0x334a097c12f0e92 0x2dc46582d11206 0x17c1518749017e)) (q (w 0x2f9c133878b0eda 0xa8c248812f097e 0x1e2c3b6805f0c6e 0x7c455440bf84ce) (w 0x3cc3a48b991022 0x1db402f80bf103e 0x2fe3c582670546 0x4be13382a31459)))))) (q (q (q (q (q (w 0xa8c3a4805f0395 0x4bc554878b04ce 0x99c15180bf05f2 0x1e2c12140bf8072) (w 0x247c03c8835017e 0x2fda03cc03901f6 0x2fe1ae84d31796 0xa8c3c5839b106d)) (q (w 0x72e0b383c0825f 0x1cf437f85bb0dd9 0x16342c784130bb6 0x195c570860b0c72) (w 0x214441f84f10cb2 0x72c424880b0f1a 0xc6c10a8a55032a 0xa8c0c58167080a))) (q (q (w 0xbe4168812f04ce 0x296c3d0876c825f 0x99c15182f9025e 0x72e3d08286825f) (w 0x1e3210ac0b50625 0x8a601d87a10d82 0x72c5688aa9126d 0x85411480051056)) (q (w 0x3ec09782670546 0x296c6a480be8397 0x72c19186a31172 0xa8c07d8079025e) (w 0x219a03cc03904ce 0xa8c03c871705f6 0x1b2c25440798072 0x32fc18f8988825f)))) (q (q (q (w 0x8563ca88208397 0x1d6a114c5f3103d 0x4ac15042438576 0x17840d086210466) (w 0x185c164412b96ba 0x68601981350486 0x6843d685a50eb9 0x182431084511682)) (q (w 0x9c42df8d291aaa 0xbf40e586af00f2 0x6864338a890492 0x5e407783e103d5) (w 0x24f42168abb0756 0x4ac68180770b7e 0x4140ca88dd198e 0x9240d082a90632))) (q (q (w 0x9c44338a8905ea 0x32fc0e586af00f2 0x4ae276825c820b 0x82a0bcc6371781) (w 0x68636485511b52 0x18ac03a84b50561 0xdc425a8bc48397 0x15cc03a87390562)) (q (w 0x15ec2be80450522 0x15cc09281cb0bde 0x1e7c2fa89dc80eb 0x32120e5c573055a) (w 0x5b401d803904be 0x3bc397829a83d7 0x1140f58a3706e2 0x17bc314857b0afa))))) (q (q (q (q (w 0xec01c8573024a 0xec0e583b283d7 0x72105c573024a 0xe141b842338f22) (w 0x170c2e081f30466 0x4942ef8b5d0416 0x18404e420b8ae6 0xb8c10581a317d6)) (q (w 0x7ac01d8039029a 0x16e40bc80b4813b 0x1e1404e8be3057e 0xec01c8d150ae6) (w 0x15f40b68918813b 0x97c13681f30b86 0xe42b98b5d013a 0x5ac3c1409d8076))) (q (q (w 0xec01c8d15013a 0xe04407409d80ea 0x68e268864e82f3 0x9bc2358c090946) (w 0x5e40488351166e 0x7a468a80b502b6 0x15f46948165008a 0x2a7431585ef0af6)) (q (w 0xe43c28075013a 0x15cc09285d30076 0x1d46768b8080eb 0x11ac60440758076) (w 0x15cc0488b3704de 0x2760ad87da8123 0x12920bcc1cb1539 0x293c1ce84690526)))) (q (q (q (w 0x2b1404e84b5153e 0x5e45c085710fce 0x1e1448f85df0fd2 0x15cc09285d30076) (w 0x2884408407580ea 0xe419c8881013b 0xaac31686b70076 0x9ea092c2ab10f2)) (q (w 0x2720e5c2e301b2 0x20d20f5c4bd0976 0x4d440f420b82be 0x90e01d8b808467) (w 0x82c01d81eb0071 0x68c33a41eb8486 0x15f4022809106a2 0x1e140f485c30af6))) (q (q (w 0x221467940918ae6 0x34a40f985c104da 0x2d7401d83c70122 0x31543c582430ae6) (w 0xc0c167409183d6 0x9b419581170c9a 0x1d2448980c08347 0x108c2138a0f0272)) (q (w 0x23c14981a319e6 0x17bc136859d0b36 0x34a40f9832b0b82 0xec3c5857316ba) (w 0x280c1c08810811f 0x23c2e1857b06f2 0x24440f862b0c62 0xe409282430ae6))))))) (q (q (q (q (q (q (w 0x23e0f58c550076 0x82c1718b6b106d 0x7ac62a87dd011e 0x15cc09287850486) (w 0xee03a803b0072 0xee01d81791399 0xa2a03ac4c306a9 0x25a2047c26b01be)) (q (w 0x1454109409185c6 0x118c25784868183 0x4e61198810824b 0x1ee20bcc0131695) (w 0x7a63d281a385d2 0x1f6a0f5c2e90fb5 0x5e2109c7d9026a 0x12d43d641798032))) (q (q (w 0x90e15980388467 0x111c1bf82690de5 0x111429386d684bb 0x584258856d0ace) (w 0x13fc080848882c3 0x114c3a941018c8a 0xa46163864e84d3 0x14ac31780a90dad)) (q (w 0x1ee2054c3390cc2 0xe92155c135143a 0xb041ec405d80ba 0xafe28d89e28567) (w 0x2532160c5c316d9 0x115c01742c78c6a 0xb3e27887b8805f 0x2af43d680330591)))) (q (q (q (w 0x1c9a17ac91f0f6e 0x22e413380f317ce 0x152c01c82a315a2 0x30443d540f38646) (w 0xe456880e701e6 0xbd43dc83230a96 0x2fa42648be481e7 0xa8c45c826714f6)) (q (w 0x28742a587ab0072 0x3cc3d682f50f72 0xa8e30d848a81e7 0xd82079c0f30f75) (w 0x1c1c1688259150e 0x284406984010072 0x18d432487ab0a1e 0x1ee425584d90c32))) (q (q (w 0x15ac2b4868f0d1a 0x1a943b7852f07c6 0x9663dd80f30f5e 0x1edc0018d0f0f55) (w 0x1ebc29b87ba85eb 0x1eec35282f501e6 0x3cc3d782590f5a 0x9663dd8329123e)) (q (w 0xff421081930dad 0x1eb412c86a50abe 0x1edc07987af0006 0x1eb40b087bb123e) (w 0x1a9448f87b70006 0x5863dd80f30f5e 0x1eac07984b70f5d 0x11bc44c419382c2))))) (q (q (q (q (w 0x1ebc352832918f6 0x1eac0c9825901e6 0xce433087bb02c2 0x2a2079c0f30f5e) (w 0x1eb400187ab096e 0x6d448f87b70d72 0x13ac69c836c82c3 0x64e3d980d31396)) (q (w 0x1e408288f50f71 0x1edc0b087af0ce6 0x23420b0c0f3123e 0x34c08640ab8156) (w 0x1eac00287ac84b3 0x3fe07f882485eb 0xee41e1891317a9 0xe0424384670c3e))) (q (q (w 0xbf60a387a485f7 0x31246808a270e4d 0x325436b431388c6 0x23543938313006a) (w 0x118c2508a09144e 0x121401f4313895a 0x118c25084cb0626 0xc4e1cb841b095a)) (q (w 0x194418cc1e914ad 0xd460f48906863f 0x7a21aac38b0e4d 0x112c0cf436d8ca2) (w 0x179463b868a833f 0xe5e2a186e88717 0xb8c13d816d0de5 0x31448f87a50f72)))) (q (q (q (w 0xe6e25784631892 0x1eaa17ec91f05f9 0x1e94171839b03de 0x1ee446387bb123e) (w 0x2354466872683df 0xe6e231837d1732 0x1eec1cd831f0f55 0xe6e48f8039118e)) (q (w 0x241c17382d71a31 0x2aba1d9c4e90c6e 0x145c1d9830b054e 0x12bc3d584e90aa6) (w 0x7bc01c814d0736 0x1ee43d388c70f76 0x247c3d2803b0f62 0x124411941ef87ce))) (q (q (w 0xd1c18589e88467 0x1e941b68be9029a 0x1d8a1cdc039123e 0x1a6c34643b381ce) (w 0x7a43fa83470616 0x1e940a6891f0f4a 0x16dc2898a07123e 0x7bc01c87b90736)) (q (w 0x223a1e0c039054e 0x1e9417183c789e2 0xf063dc83c1123e 0x35c06589e70935) (w 0x26c41d9847717fa 0x247c3d287b3029a 0x115c01d87b107ce 0xf043d587b909d2)))))) (q (q (q (q (q (w 0x1eb2065c1ef0f5a 0xf3606283b38e16 0x32a1ecc2e30d89 0x7bc1e087ab079a) (w 0x30fc29d86d68197 0xc7e48f831e83df 0x1b5c29f86cb094d 0x5344c9876f0866)) (q (w 0x1eea1e0c91f0f4a 0x32c3dc83c1063e 0x7bc4f5431f818a 0x1eac06580f908c6) (w 0xe6c3d541ef863e 0xdb41e380c50766 0x12d40f7431f923e 0x2b720f7c7b9063e))) (q (q (w 0x1dbc64c86d70d96 0x32c11980d31326 0x1b5a119c2fd0f56 0xd5218fc4cb0a82) (w 0xc7c4f58c5301e2 0x8cc5c7880d0196 0x9ac01c41ef83de 0x144c17e8b7e8467)) (q (w 0xc7e26e855284d7 0x30d2135c26b0f71 0x22f434443558d36 0x154c50385e30d36) (w 0x1a321cdc91f0f4a 0x1e94324869b0176 0x263c3dd40bb923e 0x1eb41cd86d70176)))) (q (q (q (w 0x9ac16782fd03d2 0x247c3dc80cb03de 0x32e4e380388177 0x20520f7c33510e5) (w 0x4a2135c8450066 0x2df2094c13f01a2 0xa040e942cf89b2 0xa9c01c41cf839e)) (q (w 0xbe617c8038854f 0x38a145c28b0071 0x37c01c40e384e2 0x386070803881bf) (w 0xe2140c2810071 0xa9401c42af855e 0x99e1338038854b 0xe217bc2f70071))) (q (q (w 0x60c01c417f82fe 0x61e0c380388307 0x62215ac2710569 0x9c4181418984e2) (w 0x9f613e803885fb 0xe2141c2830071 0x274c01c42ff85fe 0xe6e13889b08607)) (q (w 0xe21d9c94f0071 0x29ec01c43c19212 0xf364988038878f 0xe21f1ca770071) (w 0x2b4401c440194e2 0x102e5a48038880b 0xe2209caab0071 0x21dc01c441d95de))))) (q (q (q (q (w 0x10b64f480388843 0x30ca219cc070071 0xaf401c443784e2 0x111649f8038857b) (w 0x2b22242cb970071 0x218c01c448984e2 0x126e68580388917 0xe2250cd4b0071)) (q (w 0xbcc01c40838106 0x1296552803885e7 0xe213fc27f0071 0x322c01c4337866e) (w 0xc2613883088957 0xe2257cda70071 0x9c455d44398872 0x130e4208038897f))) (q (q (w 0x832264c8cd0071 0x22e401c420d84e2 0xa1e143803889a3 0xe21dac2710769) (w 0x2f7401c422f845e 0x100e138840289a7 0xe227dc27118bd 0x9c424c450f8eda)) (q (w 0x23e04780388933 0x247205fc0bf0071 0x73c01c427184e2 0xa401389c28073) (w 0x206401d88128053 0x1d7409e865c839f 0x374018827a827b 0x145e51082b08063)))) (q (q (q (w 0x148e07a80ef0e81 0x196a293c7b514c1 0x4d441045298672 0xb4414541cf839e) (w 0x14fe2978c008a57 0x157e26583fd0f51 0x2bc2197c147065d 0xbbc36240c7818e)) (q (w 0x1bcc0be80128acf 0x15a625887c1006e 0x15b632485390d11 0x1422c9c0fb1069) (w 0x1a8c58f4051826a 0x2ccc460459584ae 0x16960bf85828b3b 0x16d6351824906b9))) (q (q (w 0x1bea2ddc8ad0785 0x43c30045298a52 0x2f8441545db8cbe 0x1786195829e8bbf) (w 0xb440f586b11051 0x17d62a588288be7 0x2a242fa46018d62 0x122c30086178f0e)) (q (w 0x122a300c3230bba 0xa12314c3230a96 0x2f4441486290a96 0x180640f83230c02) (w 0x180460f85d9103d 0x20a419186a301f6 0x18040f285e51432 0x17663ed80fb0d46))))))))) (q (q (q (q (q (q (q (q (w 0x185c2f28a8d0d55 0x207c2ec85950106 0x1a8c3c380fb0646 0x14a441340838fb6) (w 0x1f6a041c7db0106 0x146403a452985c2 0x1eb43d781e90aa6 0x1656307865480eb)) (q (w 0x1722b3c4f10acd 0x91a02ec5570276 0x91e28683150b7e 0x1da22ecc2ef0cb1) (w 0xaec3af46018576 0x19c2a586008c2f 0x10ec12384ff0c2e 0x19c1fe844d08a2))) (q (q (w 0x18061c083bf0772 0xc6c19084bf0131 0xe046ca816b0552 0x1684123461784ae) (w 0x18a653c8381157e 0xe0406881411201 0x140c114462f89b2 0x2a9c05583a48c7b)) (q (w 0x18bc31e8601106a 0x15862b081308157 0x1fa192c6b90649 0x12640ab88fd006a) (w 0xe045e183250ad6 0x55e35c877f089a 0x309c01b801d06e5 0xc960b585730146)))) (q (q (q (w 0x11342b089b90ad5 0x284303463d80ce 0x31431e40a18ad6 0xdcc63c80b9016e) (w 0xe942138bc302d6 0x1dfc4628501064a 0x23f2192c6010156 0xe0403d80350932)) (q (w 0x2ac3bf83250933 0xc960e381888157 0x140626586330a19 0xfc24c84bf15f2) (w 0x2ac40b8629106a 0x2dc57c46338c5e 0x172441b463d807e 0x16e42f885f90ada))) (q (q (w 0x18f41f080410b06 0x18cc1e1841f0996 0xfc40b8629106a 0xe040b5862f0156) (w 0x21342e4884e8157 0x17c42fc89750ada 0x16ec1e185830b72 0xfc1c080350082)) (q (w 0x16ec25f84a28b77 0x140201fc463007e 0x622280c8170c52 0x2eb4318809704ba) (w 0x140442640978de6 0x1bcc1e18037012e 0xfc265850d083e 0xe0440b839d0c52))))) (q (q (q (q (w 0xe9201fc0ab0c02 0x213204bc3d30ae2 0xe76055825d91de 0x22d467883250c05) (w 0xc245ba8041084a 0x16841d585bf0102 0x209c3008381073a 0x181a192c03f0156)) (q (w 0x1f9409f85610122 0xdcc0ab84bf0172 0x109c553842511fa 0x213430f83af0932) (w 0x151c45a8bc3074a 0x5ac19280a3167e 0xfc05586010702 0x2ae359897a8123))) (q (q (w 0x2a9c2df86a70bfd 0xe941d784250156 0xfc048803b116a 0x143201fc3810c02) (w 0x187c03b8a850efe 0x100c47e83ab04e2 0xe0401f800f09f6 0x119c48980e2807f)) (q (w 0xfc243848f0c3e 0x10ec1d3403f8702 0x119c0bc843706ea 0x13ba048c38102d6) (w 0x91a05cc0190876 0xdd41dc8487089a 0x5ac1b983d507b6 0x55e1c0803f0992)))) (q (q (q (w 0x2e605c844710e1 0x9c6255861f0841 0x9c41c080b902ad 0x34f43d740b9807e) (w 0x10c402e81578ebe 0x23f406288c507ba 0x21c422884cf09b2 0x9c41f08c510ae6)) (q (w 0x121c26584c902d6 0x2e42328381007e 0x16942fe803880bb 0x21c402d806300ba) (w 0x13240b5827107c2 0xfc05c846511fa 0x4ec098405b8702 0x19c02b8055021a))) (q (q (w 0x23f4062805b077e 0x119424384cf0996 0x5ac13880b907c2 0x1561c0803f0992) (w 0x20cc3b38b1d0f6d 0x5fc60a815680b7 0x10c422880550a8e 0x121c06284d910e2)) (q (w 0x231423283e111fa 0xfc26482710172 0x1ee201fc38102d6 0x13c46c2405593aa) (w 0x15202ec43b088e 0x2f6c0628cc909e2 0x305426c814100ba 0x15622884310702)))))) (q (q (q (q (q (w 0x13fc0a58aed19a5 0x2d7c3ae861f00e2 0x16fc019857b0f5a 0xfc256838100aa) (w 0x15621d844708a2 0x1766d180c519a9 0x5fa05cc2e30622 0x2e2098c05511de)) (q (w 0x17413d40b98702 0x55e26c85d880bb 0x55c66980c50acd 0x16e42fe81d5054a) (w 0x1541db81310b06 0x91a098c03f0702 0x52c3ae415789fe 0x15ea123c8cf0066))) (q (q (w 0x16fc59f85a50db6 0x17e42d242718702 0x1f9c0f981f7183e 0xcb426b8b6d022e) (w 0x361428d88510c92 0x136428982711052 0x10c40b585570aaa 0x36540d3843b088e)) (q (w 0x4c4123838100aa 0x15601f84ad08a2 0x4c6233846502f1 0x23cc19081990e91) (w 0x5e618887dd04ae 0xc440bc82a90fb9 0x20d41db838101a2 0x10ec09880550452)))) (q (q (q (w 0xfc25b84ad088e 0x17f415281d482f3 0xe040bc817f0b4a 0x1f720bcc03f076e) (w 0x11443af811300f2 0x1ebc2568229106a 0x111c21d813100aa 0x1c415d803f096e)) (q (w 0x154228875f0f5e 0x12dc223843b0262 0xaa40ea4247807e 0x1f7412b88d102da) (w 0x12dc1c080d10622 0x16e434c4271807e 0x5fc2d280df011e 0x8a441a838104e2))) (q (q (w 0x91c0bc83b7095a 0x111c21d813100aa 0x195202ac03f096e 0x2344307816d179a) (w 0x20d41c082ef13fa 0xfc25b84ad0452 0xe411a8a0c82f3 0xef417980630fba)) (q (w 0x126c06f874900ee 0x12dc1c0816b19a6 0x14ac32c4039807e 0xe426c848300c7) (w 0x12b4114883500aa 0x16942dc803f096e 0x5fc2a386210702 0x108c684403982f2))))) (q (q (q (q (w 0x24f2123c5e3077a 0x5fa138c2570d46 0x151c54286e50122 0xe601c861f08ca) (w 0x27d215dc3570531 0xa82179c8730bde 0x15e1de805900ae 0x10bc1f7809303e5)) (q (w 0x33ca02cc5e30a8a 0x24e30c8649150a 0x17040b68acf0c05 0xc96348883b0de6) (w 0x222c15080e7043d 0x16404983250bca 0x1ebc1c080670762 0x99c142803f096e))) (q (q (w 0x159210fc16b065a 0x18644fc406180c2 0x1c240c28691090a 0x1841d28bc30bc6) (w 0x1f7410f83bd071a 0x99c196882d1aea 0xe040b5828500f2 0x8a441a881f00aa)) (q (w 0xfc25b8039095a 0x60c2c1418582f2 0x5e40c2821f8b86 0x16e405641858702) (w 0x1f7411488350c6e 0x12b40c2883700f2 0x2b60bc803f096e 0x89c2d9888b08d9)))) (q (q (q (w 0x160c2ff8609030e 0x1e435d832b015a 0x15425d816b050a 0x87c01c84ad0452) (w 0x12dc0c2838102f2 0xd942944039807e 0x17bc34840ad9052 0x17fc214815682f3)) (q (w 0x124c4618695195a 0xfc25b83810b7e 0x246232809082af 0x2db434f82fd13ed) (w 0xcb432484cb099e 0x174c0ad85f4830b 0x95c4ad85b90c06 0x4ec53988ce85fb))) (q (q (w 0x20a428d82df0aa6 0x26216fc25705fa 0xc6c154832106b6 0xfc256816b05be) (w 0xe046ca803900aa 0x6146c2409984ae 0x1a8c138874f010a 0x136401c816b0132)) (q (w 0x21612b83811b2a 0x15404285bf06c9 0x5b40568d1c810b 0x19442df8b3f0066) (w 0x15401f84ad0702 0x91447583bc8133 0x1aec30485ff038e 0x265c0e28298815b))))))) (q (q (q (q (q (q (w 0x1c8c0348524838b 0x42c0128553081a 0x504060888d0aae 0x178c18a83e70bea) (w 0x714400860301ce 0x33bc056832d030a 0x2f8c2c1862102da 0x12dc256816b0af6)) (q (w 0xe046ca84d900aa 0x21401c80990012 0x1c7a012c03f0976 0x24142ba862504be) (w 0x942e0847d02da 0x1a601f84b70132 0x21641487710fcd 0xc5412383b100b1))) (q (q (w 0x2142056c619030a 0x5042a9851b0a96 0x136425680ad0bea 0x942e080690a8e) (w 0xe040b58d950132 0x9601c8055007e 0xc542f185451a11 0x20a43788851030a)) (q (w 0x170c30c84ad0a96 0x1bcc59f85470b06 0xfc01c838102d6 0x1aec18d82ba80d3) (w 0x180c2ff862117ee 0x12dc55340998af6 0xa544d040ad807e 0x15cc1628c09051e)))) (q (q (q (w 0x4c1d284cd0bea 0xe423880b5015a 0xdc1de809708fa 0xfc25680550702) (w 0x940348189001e 0x1ee44c88768815b 0x17ec07380a70ca6 0x18d42bd829b0b72)) (q (w 0x1a445b082b50c3a 0x10942118b6d0dd2 0x2b419681850026 0x3c01b83bd012e) (w 0x12b41c0816b0312 0x12ec26c803900aa 0x94034820d007e 0x1a1c15a8d1a812f))) (q (q (w 0x2a9c2f640a78d46 0x182431080a7015b 0x170c1028cf10af6 0xe0404b81e50ac6) (w 0xfc25d8055096e 0x1182012c02500d2 0x940ab810509be 0x15401f84ad08e2)) (q (w 0x2b2012c06902da 0x16e430485ff044e 0x136404284d912b6 0x160c2e8841c80d3) (w 0x136403480b510a2 0x174c04d40698d76 0x11b40c5858d0366 0x15bc2d185230656))))) (q (q (q (q (w 0x15ec0b681870f5a 0x16fc59f8033042a 0xa1403c82bd00d2 0x12ec256816b08e2) (w 0x120c01c8055096e 0xe04012821f007e 0x634389835e80d3 0x2d842e9858d0e4a)) (q (w 0xb1c26140858ade 0x103428980850af6 0x168c0a685570aa6 0x1eb404188291042) (w 0x24142614085850a 0xfc04bc47d096e 0x1540348157004a 0xbcc286409b8b82))) (q (q (w 0xcb425b809b0c32 0x1540ab816b043e 0xe0401f802500d2 0x1254384409b8b82) (w 0x168c0a085b70a26 0xba4056c7a50fbe 0x30626c86590ca6 0x10341f685151331)) (q (w 0x5342ab855317fe 0xf92085c4d915b2 0x4742ab8b110162 0x168c32b82030282) (w 0x42c3d287df015a 0x15bc26c8ad90182 0x144c24a8640815b 0x20f40a68553135e)))) (q (q (q (w 0x61c056804d0fce 0x26c2bd85830ade 0xcb423e84d9010a 0xa140b58381043e) (w 0x2424182bd095a 0x55c01c802500f2 0xfc25d805500d2 0x1362a58038804b)) (q (w 0xc5412d81510149 0x356c1798769056a 0x151c2c18b1d0c32 0x12ec1c081890f72) (w 0x26bc19a8039007e 0x2242034c05502ae 0x69c44e82a903ee 0x19cc012816b00d2))) (q (q (w 0x1540ab89af066a 0xfc1d880c5009a 0x135c08b869e80d3 0x3612042c6490a7a) (w 0x55c026806900b2 0xfc23f808500aa 0x21b2026c16b004a 0x1bcc1da8801016e)) (q (w 0x1541c0804d150a 0x2d82026c335004a 0xef40098bc30bc6 0xd405186f30a8e) (w 0x214026800f0082 0x154256838102d6 0xcd401f847f004a 0x33c40538608809b)))))) (q (q (q (q (q (w 0x15ec2c18621040a 0x7946ca85630b86 0x15401f84bb0702 0x20c188882880b3) (w 0xfc2568381009a 0x16402a8157018a 0x15e0308056809b 0x9e200fc145003d)) (q (w 0x17d41c6805993fe 0x7240df85e080c3 0x15405b8061077a 0x5b401f84ad018a) (w 0x11c402680b50b7e 0x15ec2e181890072 0x5ac2a380410702 0x8e4033801e80c3))) (q (q (w 0x5ac0308373077a 0x62401c80c500aa 0x1041c0857b0b86 0xc5c3ed401f8a8e) (w 0xe3402c88290172 0x7c0cc8077077a 0x2d42df85c30312 0x151c2bd816d0082)) (q (w 0xe402a838108e2 0x12b4026847f018a 0x198c2fa401f807e 0x5b401f84ad0072) (w 0x7c2ba80250702 0x33c4400818880b3 0x21bc2e9830b01ce 0x16428d867b0cfe)))) (q (q (q (w 0x31402a82790c1e 0x2d4020816d003e 0x10601c8471009a 0x4cc1f58b530aa9) (w 0xe440a08ab7021a 0xcac02b40598a36 0x162034c37700c3 0x214441e851b0662)) (q (w 0x152c0628829108a 0x15cc0208b3f0012 0x12b41c0804d003e 0x7e01c803f0976) (w 0xf440958d650ded 0x168c26e84ed05da 0x1eb42d3895b0376 0x248441188291042))) (q (q (w 0x109468480b50012 0xdc1de838d1786 0x170c2048c27001e 0x2440c085b90b7e) (w 0x2a1430d84550262 0x33a466985470af6 0xe040b58471003e 0x15401f84bb095a)) (q (w 0xdd2004c0250072 0x334c255846700c2 0x9402a816b19d2 0x241338381043e) (w 0x7e0b58060801f 0xcac2c080e7181d 0xe0410f816b0502 0x2401c800f018a))))) (q (q (q (q (w 0x940348546804b 0x99c00780df01c2 0x5ac02a8009043e 0x87c00f40098702) (w 0x3e2a386210702 0x23c62780150865 0x18a00fc651100a 0x188410f801f01c2)) (q (w 0x3c27885830b72 0x12dc25d80091066 0x3e2a38381007e 0x142c20284390029) (w 0xafc427401f850e 0x5ac00f800e804b 0x3e01f84bb0012 0x213a00fc32d0d15))) (q (q (w 0x17e43b3801f052e 0x3c21884510be2 0x5ac2a385830c32 0x2441384b71066) (w 0x87c01f84ad0976 0x31402d400f8702 0x7c6438cd2803f 0x10ec3b381310296)) (q (w 0x20cc2188451088e 0xfc25d8009096e 0x25a00fc00f02fe 0x67440240418ca2) (w 0x541f180570502 0x154c28d884f0656 0x87c256882702d6 0x53413381870702)))) (q (q (q (w 0x12dc25d80091066 0x7c5428041007e 0x20cc278803f001e 0xfc00484bb096e) (w 0x226c53e8606802b 0x142c1c9884f0d46 0x5ac00a87e5050e 0x3c0bf84b71066)) (q (w 0x24413828504ce 0x7c01f84bb095a 0x226c1248602802b 0xa14143850b0916) (w 0x2fdc301404184ce 0x25aa026c89b0532 0x5ac04c8d090a26 0x186425b88330702))) (q (q (w 0xfc25d8471110e 0x2f468640558012 0x2fdc0f9805988da 0x69402c405b844e) (w 0x1aec34285e50d3e 0x9f402a805b0c12 0x15c2788805009a 0x12dc25d80091066)) (q (w 0x19441c0821f007e 0x18641338285030e 0x7c00a85750082 0xcac0b5800f02fe) (w 0x3e1c0821f02d6 0x5666982830cdd 0x20421d81570049 0x187c00a84d9003f)))))))) (q (q (q (q (q (q (w 0x16fc59f857b0c32 0x20cc1c0800f109a 0x12ec0048827096e 0x20ca007c03f095a) (w 0x2441384b7003e 0x136401f84ad0976 0x7e2dc87f8802b 0x2db434584cb0c25)) (q (w 0x213a012c31d0d46 0x1f9401280418726 0x160c30c85c3003e 0xe040b586f30a8e) (w 0x12b441384b71066 0x2400a884d09b2 0x7e007803f0976 0x1d3c30c855f1ad1))) (q (q (w 0x170c102857b0c12 0x7c02086a30702 0x12b44138015109a 0x12ec00484b71066) (w 0x199c0864025807e 0x24f43db825b009b 0x14340a080d104e2 0x940c286a31066)) (q (w 0x12dc419816b0082 0x213400784ad104e 0xfc25d8009002a 0x9449a8886804b) (w 0x54426801f02da 0x12ec004847109b2 0x250200ac00f007e 0x9d402e860f0c3e)))) (q (q (q (w 0x3c171800f0702 0xfc0048471110e 0x16fc331857a803f 0x241c0801f109a) (w 0x54007803f0976 0x1abc44f401f82da 0x12ec004801504ba 0x7c1c0800f007e)) (q (w 0x240a08832803f 0x9601f84b70976 0x1a2c51985e51115 0x263c42786a3063a) (w 0x10619c80b709e2 0xef442786a307bd 0x38c2788035131e 0x209c020882709f6))) (q (q (w 0xd4228804c806b 0x12dc419816b004a 0x2cfc42680a3095a 0x160c2e186210c32) (w 0x7c2a38ce9018a 0x1edc00780150702 0x96004803f0976 0x9401ac765110d)) (q (w 0x2cfc426800f08e2 0x16e401f84bb0012 0x151c67480c50b06 0x9600a8381003e) (w 0x213400784710069 0xfc25d8009167e 0x33a406285830b72 0x541c0801f0a8e))))) (q (q (q (q (w 0x33a430b800e8013 0xe0400f80150a8e 0x9e2004c009004a 0x1ee2007c1a91a26) (w 0x1e940a387a700ea 0x15243dc84f10f5e 0x11cc0fd8a0c802b 0x195c0dd83f70f4e)) (q (w 0x144458401f8c6e 0x161c00482f4804b 0xd3445d40358922 0x68c09f86570376) (w 0x18dc32887a70f66 0x148401fc30d061e 0x7a020c025148a 0xd424b845d06da))) (q (q (w 0x9419c80410cf2 0xd1a00fc02518ce 0x1ae4054403581fe 0x7a44838d208083) (w 0x6c42b584d902c2 0xcc22081530a6a 0x13640b87ad004a 0x18dc00f803f0679)) (q (w 0x1a84617403f804a 0xc2c01f87bb00ab 0x5843d28c670cca 0x205c3d680250812) (w 0x8a01fc04d0ea6 0x8f459a82410222 0x31c01a834b0db2 0x13040b181530ea6)))) (q (q (q (w 0x7a401287a70f66 0x1e9440b87ad0066 0x153463040238082 0x195c01a84e50e02) (w 0x1b5c1f3837d0c6e 0x943d387b30046 0xcc0f4803f08de 0x1043d288170f5a)) (q (w 0x1041694023889a 0x14dc23a40238046 0xfc23780230f76 0xe4c0124023896e) (w 0x52012c0230f5e 0xcc248802501e6 0x167200ac0230f5e 0x13b426e81fb166a))) (q (q (w 0x2f040a685890696 0x9631b82e3120e 0x155c08a840d19f1 0x13c401ac6570c72) (w 0x5843d2814d03d2 0x194401187af0f4e 0x1eb41898c6e8047 0x106c01187b9002a)) (q (w 0x1eda00ac0150f5a 0x31a2011c01512ce 0xfe00a87b70d66 0x1edc48f81e916d6) (w 0x1b3a020c651002a 0x543db87bb0972 0x140c01f40418082 0x543db804102be)))))) (q (q (q (q (w 0x5425d87b6807f 0x1edc67580ba8083 0xfc3d78041002a 0x1063538b00807f) (w 0x8c05d89390f5d 0xbea026c0150f6e 0x1342ac855d0972 0x1edc01180bb0f5e)) (q (w 0x1eaa00ac03f002a 0x17fa011c0150112 0x273c2dc866504d2 0x1acc1e0839b1782) (w 0x2ec2e985d50f5e 0x1edc31b8a45061a 0x7c028822110ae 0x1e9c3d987ad0592))) (q (q (w 0x7e19c80150f56 0x1e9c3d989cf06a1 0x1ee400a87ab0672 0xfc27b8cdc807f) (w 0xc3418787b90c6e 0x29142ea80150f56 0x308201fc7b910ae 0x8c3d786ad0a62)) (q (w 0x1e9200fc01f007e 0x7e00f803f82c2 0x7c07980230f49 0x1dbc26a82c88047) (w 0x7a4161404d802a 0x15e3dc80150f56 0x7c3dd80f3009a 0x1eba00fc0230f5e)))) (q (q (w 0x33e43d740238112 0x1edc3d680510006 0x1e9400a87ab0076 0x5401187aa80b3) (w 0x1641a181610f4a 0x7e00f87b102c2 0xd1a011c14d0325 0x36c0d5405983f2)) (w 0x30c430a817680b7 0x1c44392405d81b6 0x18fc33e86ed0c16 0xc3))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123703179010133),(2,66527433515093),(3,2150098844208105591415719610859524),(4,213),(6,3173137230899041058820),(7,17614360195763416514307347751828004868),(9,119860593524869),(10,14295564328),(12,119860593524871),(14,119860593524883),(15,120957554114600),(17,6198542904664743485480),(18,38388006936217794929762357),(20,382835106726879237),(21,69826370871355),(22,468400752277233669),(23,37783433282891796420665422),(24,46733271146501),(25,139102516093015),(26,37782510945674915326951456),(28,14295179360),(29,2040039),(31,11274813480),(32,139104932823208),(37,468400752277356551),(38,9408979012007419510824),(39,27808467073959402814881796),(40,8322211925),(41,876630),(42,140202833731774),(43,138551351377960),(44,35738289020960),(45,50583239622709),(46,1153060598532546613),(48,21103725760616665366321801553984733228),(50,140204713124047),(57,3911115112128344268804),(60,12953002036),(62,10805764181),(65,140202094542912),(67,9408979005958091751510),(68,53332622876737),(73,1148555908722835552),(74,3910998008641085620268),(78,1008922873152929845),(79,11140603957),(80,633897239502416522232036728969),(85,16711950549),(95,42540468357468525186272939341230686260),(97,954868682508107837),(101,136901815214132),(102,50583239565331),(103,7121271970452378763414),(113,81923415244853),(121,106114147401768),(125,15101075577),(128,5131999341297973902823682334802054),(129,16980385985),(130,139654956851321),(135,105016045478050),(137,68723839148049),(140,55616122018262019586916372),(141,1013429777355882700),(142,2751725573),(143,140204712845519),(144,29139809861637),(145,32989308690452),(146,1121517267924459716),(147,414377898989133856),(148,4362510381),(151,67103426737417438857805974),(153,572010484829118496),(154,16979255381),(156,1139533865390080096),(158,963886879765299286),(161,1135012671562997812),(164,35738154770449),(167,139103321989282),(170,14429986868),(173,572025879535558743),(174,1148557006153949346),(176,12953387048),(181,1745059),(185,1315075283132653572),(186,1315079681447600132),(188,9482775009246549098686),(190,1013430327178879126),(191,11342749748),(193,11611185204),(195,11074052148),(196,774711505958502453),(200,15101255887),(201,6198542904664743280672),(203,563017030140936269),(207,1139534415682797773),(208,21103644531931258745191346492688875524),(209,1134999469436674088),(210,1035923583082487942),(213,414377898989232148),(218,15101255873),(221,69827377856572),(224,13503588686185123004494),(225,8707881108122894729257),(229,562996687028002852),(231,9335088446873300566118),(235,32038969482772916761436166),(236,314474552821518694062750154812),(237,122060220809414),(238,174830805057599),(239,1135023662652203101),(240,200118431686700),(241,4649056922773817245740),(243,68725651447868),(245,963875881762865213),(247,17181958363),(248,12684599381),(249,102266259734690),(251,47833118318632),(255,1139534415548506272),(259,3136315798696392441860),(260,9408857406568056324258),(261,138555176222816),(264,1139534965237276850),(265,1139528367697559616),(266,1139537163924217958),(267,1153060609673781417),(269,9408681751888803446946),(271,13154754612),(274,69825095983126),(276,1139533865389334624),(279,1062973770631782452),(280,140751448416401),(281,12013690932),(289,136901614182452),(296,123709488251087),(298,102266460979345),(300,5704515592),(306,490925348289355796),(307,1466420),(309,558512881428783188),(318,103916265316404),(319,626465670110148971607713136692),(322,1892404),(324,1824005133320118278),(325,846774597487591476),(326,869298643609600052),(328,1144052860663316669),(337,1130522268021588116),(338,12416524340),(339,16711622708),(341,92364815900712),(343,106115288604724),(344,138552828133500),(345,9187469458837174001826),(348,572025875709927444),(352,1148548212007116962),(353,8389304380),(357,1135012663509098549),(358,8486515701484524347494),(359,140202833223773),(373,29140078370836),(379,139100906020916),(380,106115557072948),(383,139100905906228),(384,15503483006),(385,136901815468084),(386,1148556456263917743),(387,1148539963723497524),(388,139103723774005),(396,76169410942120507250221096),(399,563003286044237856),(405,12819202210),(406,140200551743650),(407,314468810091766577252987797545),(408,56631157776391),(409,4464607518428148318249),(411,9445881522747591639092),(415,68010047315149916877381782),(417,15503990999),(423,270245116848013317),(425,562985690569449504),(426,140204444344510),(428,9445746396616225120463),(435,17114652887),(436,47831507533831),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(445,178125984538628),(451,4095636594410358423596),(452,9335065932723589333078),(453,9445881521099062771887),(456,6308945939),(458,1468229558850871302),(459,1153061706769203362),(460,7315431461),(465,1139547059529613432),(470,139101174472756),(473,101165137297460),(480,17181909044),(482,68725584355413),(483,140200685781044),(485,1153045214564942040),(486,1139514621251829812),(487,16980386011),(488,15053020595190753755202),(490,923326993851793540),(491,138553499295956),(492,563000535318700052),(496,986377388634980484),(500,572025878663061551),(504,68727664648261),(505,59928014585860),(506,16980582615),(508,1842020080779714564),(509,15168315597),(511,140753461944496),(512,101166815035444),(517,1148557008099885108),(519,69827377635407),(521,1148557007630123060),(522,38387453479846891496267846),(524,968383332164452484),(525,14765711573),(533,468412297619251205),(534,136901949448244),(538,1153027618351874100),(545,1842008535035191302),(546,101166076821556),(551,7896071221203576725568),(559,140203236532400),(580,887303695867617333),(582,35737148137504),(585,140204712829133),(592,7084297404314439647284),(594,12617850932),(597,15167692852),(599,1148557007428796468),(610,105015374389413),(611,52232909922324),(616,140200685658164),(617,15168020532),(621,468400752277372935),(627,112713230590088),(643,101554380970547025157554192),(644,17114521813),(645,12953526324),(647,7121244947754700259380),(648,436901396831920160),(651,1135024768069312565),(657,117657878691926),(659,140754468503740),(662,1121512867796861012),(665,140204712927439),(671,1153061707440644256),(677,8389402677),(679,139102651064482),(680,571992889958408224),(685,382851049645481989),(692,1013428127484002437),(694,1153061708313092311),(700,122606351818844),(708,572024227247915055),(709,9445881522747390787746),(713,1135013217291935840),(714,68726724984883),(715,138551351550127),(716,9445881507353757843618),(720,1139531116745236676),(726,140752589291693),(727,4362510358),(728,855785087692963860),(730,9408708776786176442543),(734,200118431744044),(743,17114325164),(749,77380661434355422500200610),(751,1121513967308488790),(756,140203236540623),(761,1148535565609254973),(763,1335420),(807,1144052860663316666),(814,7896161319037331750944),(833,1157563659545428159),(841,116011228922022),(846,17114800353),(856,17114833084),(862,25692699171557777468342276),(865,1787965337157812228),(867,1751958533056086060),(868,1823994134176776196),(869,981902929958592674),(870,81919790981188),(873,3186967),(875,981897982156013608),(878,3219749),(879,3252517),(881,3350821),(883,50583239294995),(885,558512880086581315),(887,1787960941393371154),(889,1679524),(890,1819512527466643500),(891,1842030525603495980),(898,139103322153129),(902,3252549),(903,2662693),(905,3252551),(906,3318087),(908,77078282337941328869294242),(909,3318097),(912,38387453524891683795820582),(916,954843394345042004),(918,864771401797632064),(920,1134987379439861884),(921,1143994578694602878),(922,1153061707440292002),(928,963850593599782998),(931,1035908187637710950),(932,1008886589873487968),(935,140754602811568),(940,1157562007659970644),(946,563009331411722260),(952,572010485164728385),(955,1139534415615606868),(957,2150098844208105591415721020260358),(958,8818579613909079687364),(964,1139540463198052540),(967,69825498636373),(969,1139532216055480416),(971,140202162405542),(998,4021867631414518071340),(1009,572024229798355023),(1016,1468225711097044998),(1021,1824004582758588422),(1022,105007723020320),(1023,1013428127954141332),(1026,1116972980930379896),(1035,15101255893),(1042,14905541226988472623148),(1048,69827377619015),(1057,554003234286264358),(1059,32038674249289998237212676),(1061,68725987065941),(1065,46732801212438),(1067,69827377741886),(1071,46733271195701),(1074,130857387319462),(1075,139101174464674),(1076,140754468946140),(1081,140754602909886),(1082,123709488226454),(1084,16711852216),(1086,130306355986516),(1087,9445746397716005191873),(1094,3557064723),(1098,123154966773793),(1099,47832312840211),(1104,140200082030742),(1105,16980394180),(1108,7084378484502506225728),(1109,127008023158934),(1111,140203236270242),(1113,1153061709319864508),(1115,122060287959175),(1119,140754468700348),(1124,1153061158020030629),(1129,2040033),(1131,563017030140862524),(1136,139104194666704),(1140,382843355748802580),(1142,140204711878721),(1144,12349366422),(1147,9445746397715198877729),(1148,17181909217),(1151,15167946861),(1155,69827377725500),(1158,572025878327337013),(1159,7822068051783042080809),(1160,53330676514864),(1167,2040001),(1169,274854729019115366590001463342),(1171,1153060607996166317),(1174,2150190453584585897409895756611588),(1182,17181548720),(1185,342312608973602825),(1194,1319612968828518444),(1195,3911115110478942609412),(1196,68725181481013),(1197,69827377856604),(1200,50583239802933),(1201,53332018872373),(1202,436884902143926289),(1204,97311141625888),(1207,563000536660975669),(1209,140753461969069),(1212,563003284097843253),(1213,17181909205),(1215,882795695307456572),(1216,139103322087600),(1219,8389304385),(1223,572010485164728352),(1234,50583239688245),(1238,50583239565348),(1242,1783483730447679532),(1243,563009333223923732),(1246,68725651431484),(1247,563000536661000252),(1248,141303955308668),(1249,382843355278901268),(1250,46732801212424),(1253,6510256196),(1259,1148557009107083426),(1263,53332153114677),(1264,53332622876704),(1266,1153061706232332450),(1267,262474421489161483201370275844),(1271,563003286044188704),(1273,17114652870),(1278,8389042226),(1286,8389140528),(1290,68725315903541),(1291,16711950520),(1293,15101255815),(1294,8389320789),(1295,68725181661204),(1296,8389304373),(1297,15503769766),(1300,140754603163873),(1306,8389304402),(1308,314470321470415540720478142508),(1320,53332018733109),(1325,1148524020201046182),(1326,47831507435527),(1328,140754468946108),(1334,140200686092433),(1343,14228299911),(1346,1851597),(1353,69827377872958),(1354,9445881505702812680354),(1355,1135033556780195901),(1359,16711868600),(1374,140204712845505),(1375,139102651064525),(1376,1117015317564457080),(1378,981897982156210240),(1387,4362584112),(1389,120960709206164),(1391,68725651284027),(1392,8389361723),(1393,1117010915222388856),(1395,14227832899),(1401,17114833118),(1402,127008492937429),(1406,140204712902846),(1412,68725651152941),(1414,1004420927289540672),(1415,46731995906053),(1418,140754603188439),(1419,9445701345220748083264),(1422,53329065574417),(1428,69825297129531),(1429,141295700901952),(1430,130857722839185),(1431,17114833121),(1432,123314344747336099095494722),(1434,572025876515348512),(1435,108312969494662),(1437,1148555359436914878),(1439,16980148388),(1440,118210252128422),(1452,14905446628855839596585),(1455,981902380337037398),(1456,1148548762098712766),(1465,468430988847120391),(1470,140202833838225),(1476,119688342092277903713206338),(1481,106115355779234),(1491,563003285440069692),(1494,17114800344),(1503,5172564151737207253092909745405990),(1505,1035950524204638342),(1513,139104932790465),(1520,17114800312),(1526,16980582584),(1536,1153045214564901024),(1537,5704802357),(1545,69827377668161),(1547,3557031958),(1548,6509994006),(1549,53330676203540),(1551,1153061707239112879),(1552,1153045214564942039),(1557,69825498636355),(1565,5704515606),(1569,14227628085),(1571,123153825849411),(1579,16711950551),(1580,16980394148),(1594,140754468438203),(1600,69827377520690),(1608,103908211408928),(1619,139103322210492),(1620,104464745938995),(1622,17114833116),(1625,1139548160517439581),(1631,2072739),(1632,1315079681783144452),(1633,572010484829167648),(1638,4362256404),(1647,16980385968),(1654,16980582569),(1657,1008926177124515936),(1661,122060287959187),(1662,140754468602032),(1672,563003285440184340),(1674,563003285440045109),(1681,17114833127),(1685,141304223498304),(1686,626473226450000462390811525308),(1688,53330676531248),(1689,46733808074805),(1695,1153061709319610556),(1696,149741855825782718108185127149784916967428),(1699,76473265944723366846775390),(1704,88255421988844984502124548),(1713,1153061709118496958),(1715,17114652838),(1716,1153061709118423233),(1720,161083554308100),(1730,1135026966690889852),(1743,17114652847),(1745,563000534983155748),(1755,102266461036706)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ee2031c6ad1841 0x543d580630632 0x1914542812e80c7 0x8a034c6190c36) (w 0x144c03187af0a3a 0x1eac0b087a5003e 0xfec3654023802a 0x15fc01b83bf0786)) (q (w 0x1dbc1c284690c3e 0xdc45b8374806f 0x7c289876f08d6 0x8c0798056806f) (w 0x1ebc0698c1a80af 0x39c3d28057009a 0x3cc25180150f56 0x1eec00f8513006e))) (q (q (w 0x13ac28840378046 0x13600a87ab0326 0x8c07987a5029a 0x7c01b84b10f5e) (w 0x5415587aa803f 0x7e00f87ad0047 0x6aa01bca1d00a1 0x278202bc0db05c2)) (q (w 0x543d5814d009a 0x18e366828a809b 0x14201fc04d007d 0x68c0f3402f805e) (w 0x13632880150f56 0x141427e88750dad 0x13466687b901ce 0x136406981610f4a)))) (q (q (q (w 0x1eb400a87ab003e 0x5601f87af0046 0x209a00fc7a1029d 0x4840d0402381f6) (w 0x17542908414807f 0x129400a404d881e 0x20627489b680eb 0x77a042c49f0541)) (q (w 0x4d43ae408f89e2 0x53464840918eb6 0x15f430c866a812f 0x122204cc5bf0d4e) (w 0x1ac404c85271192 0x69c16886a70076 0x26e068827b0133 0x136424081ab101d))) (q (q (w 0x5b42df80410b06 0x18ac04c80d10136 0x1a9c1e081a70d4e 0x2660bf80148083) (w 0x5204dca8516bd 0x1f6a020c04119da 0x5243ae40a3827e 0x140c45f82d102a6)) (q (w 0x40c05140a58d5a 0x1742f383cc8147 0x10fc1a582350c0a 0x40c3ed87870712) (w 0x29e16886ad0b7e 0x186432281ff0135 0x1ab440780a710d2 0x10441385490072))))) (q (q (q (q (w 0x6ac13f40398146 0x1e1c0a980d30cba 0xe2426c813b05a2 0x26e01c8503101e) (w 0x1f6c38280a50029 0x26045af40a38206 0x54c32e82171b6e 0x21a432286470146)) (q (w 0x1e1c01c813b0136 0x95466f40398d5a 0x85c63a8787027a 0x1ab45308ca70712) (w 0xe62df80390f12 0x5204dc1d50029 0x17a404940a383a2 0x1774191868b0c32))) (q (q (w 0x14ec67940938d46 0x40436540a58a82 0x29e1cf8463157e 0x1a054c417070d) (w 0x1241a381290432 0xb8408681070696 0xc3ad400781a2 0x20b2056c75d0ece)) (q (w 0x113447040b1850a 0x12c443a833e816b 0x1f6350853f00fa 0x1ccc27b88ff12b5) (w 0x32fc1bf873100fa 0x2cdc1bb88170e52 0x5ac1b8407d86e2 0xc4698798816f)))) (q (q (q (w 0x1f43a080b70e52 0xb44031407d86e2 0x269405bc4e9174e 0xdc205cc16909d2) (w 0xde439480b90bee 0xdc403e8749166e 0x1ac203ec37102d6 0xddc45140b982ba)) (q (w 0x1baa05dc73100fa 0x14413540bd80a2 0x31e07c85228183 0x29206fc215039d) (w 0x32fc43340a58a62 0x3ce19385b481c3 0x12ba07fc9ef00a1 0x99c28741018012))) (q (q (w 0x33e47880ce8217 0x1f32088c6a10b31 0x1a5c19b41158b52 0x4a61e28050822f) (w 0x1622095c5ab1245 0x114c050412f8c6e 0x4c634a85da8143 0x132034ccbf00d1)) (q (w 0x59c05f404d871e 0xa606b8028817f 0x5206bc24d0029 0x95c00a413d849e) (w 0x52e1568014828b 0x520a7c2a90029 0x1dc00a4151855e 0x55e152801480ef)))))) (q (q (q (q (q (w 0x520afc1950029 0x5ec00a41618336 0x1ee03d801482c7 0x520b3c1bd0029) (w 0x90c00a41698332 0x5de0e6801482d7 0x69200ac1d30029 0x69c0c4417b834e)) (q (w 0x1fe0d3807e82ff 0x1ffa0c0c95b0e65 0x212c052418581c6 0xdd41b981db0a26) (w 0x2439480bb07aa 0x63604c857e8313 0x1ca20c9ca210175 0x83c0bf41958012))) (q (q (w 0x167a0ccc57b0afe 0x59c43c419b82c2 0x27cc0c04167900a 0xc041b9859a8303) (w 0x67639983770bba 0x6120d0c54b0175 0x1ca40d0874900fa 0x14dc39941858326)) (q (w 0x136405d82ef120e 0x64e03e80e3091e 0x13644838d690e65 0x38c24782a305de) (w 0x1f405d86b90326 0x34426c83d88327 0x1f405d80e3091e 0x38e25b81930e5a)))) (q (q (q (w 0x38e07181a10e91 0x18b20c9c2b90129 0x1d2435981a18296 0x2ec48f872d1a2a) (w 0x1d220d1c0e30e52 0x6143a0800313be 0x282071c0e30e52 0x6640d140a19786)) (q (w 0xddc03e80e3100a 0xee4050807e81c7 0x12f40b583c30efa 0x38c03e8a17089a) (w 0x1fe24886b30076 0xa9c5f08cc30e65 0x247c396814d01c6 0xf0203fc07f0e92))) (q (q (w 0x5ec0b340a181c6 0xa4414c81ed0606 0xf8431286830c9e 0x1ad434d814306ea) (w 0x1ca413382a70142 0x2ec328837700fe 0x1fe07188050076 0x1f40c481650afd)) (q (w 0x1fc3a080a186ee 0x1d1c1b9818080ff 0x15ec2d181650b72 0xddc03e818d0afe) (w 0x1d24274800501c6 0x2843a0807f0006 0x1fe0ca807d8176 0x1a05dc6150d79))))) (q (q (q (q (w 0x1e06882e1069e 0x201c4228143827e 0x1fec37386c882cb 0x12a41d484a282cf) (w 0x160c1bf8ac102d7 0x6062c1838515c6 0x247c3f383f50fb5 0x5460a8835c830b)) (q (w 0x6260b0814f14b5 0x5ea0cac531101d 0xcc06f408b8116 0x204206fc4910612) (w 0x5ec14c41998012 0x52c31841a38b2e 0xa742628014834b 0x57c0f941a7853e))) (q (q (w 0x6c604c84448353 0x452091c2db0245 0x69c05141bd87ee 0x5da051c16900ee) (w 0x692087c299021e 0x146c19841698976 0x69e29c8cf2834b 0x25620dfc0e71951)) (q (w 0x20d403c819905a2 0x5141948150838b 0x134405f829882a3 0x2fe191850b04ce) (w 0x86c067805f02f5 0x3cc0a28b9304a6 0xe5a02fc32306ba 0x24c3c5817b03ca)))) (q (q (q (w 0x305c0df89fc819f 0x2fc02f814f019e 0x33e191878b0126 0x4ec1b08253072d) (w 0x2ec40840f38f16 0x48406889fd0012 0x53c07980cf008e 0x71419180bf00be)) (q (w 0x11e04988350f16 0xbe4146815f0215 0x8a43c584128177 0xff41c540bf906a) (w 0x171469f8669079a 0x13fc40840cf8c86 0x2042079ccad00ba 0x3cc679849300ba))) (q (q (w 0x1f7405f8229023e 0x69c2c540bf906a 0x47c3c584930f26 0x204402e87dc81e7) (w 0x17641a822901e6 0xf3456285e50ad9 0x3ce0ae811f019e 0x13fc085c05b0fb1)) (q (w 0x57465682d109b2 0x42a0d3c6b101e6 0x13640d38ac50926 0x57408f8cad05a2) (w 0x17a085c6b101e6 0x14e4160405f829e 0x24f43a786091b0a 0x2c743b4825b08a2))))))) (q (q (q (q (q (q (w 0xac403c80d90bee 0x13f408d41a788e2 0x47c656811b8a0a 0x71608187d8837f) (w 0x1822022c04502fd 0x160a09ec5c3027a 0x25cc38c41c78132 0x64009807e8393)) (q (w 0x5c0714013803a 0x22a00cc01b0022 0x58c2be401d811a 0x113c3ec408b8b9a) (w 0xe5c1968178811b 0x6340e3821f0c32 0x30c01a40e38a86 0xd60a387eb09e2))) (q (q (w 0x26b4040839908f5 0x1720a3c4e901b2 0xa6a02ec8350d2a 0xe415841638ffa) (w 0x71e439801282f3 0x32b20e6c6a100aa 0x20d20e7c5330eee 0x2cac08541d1957a)) (q (w 0x116c4b141d38fce 0x4340148049001a 0x2bcc0b241d590a6 0x74a0efc5431a2a) (w 0x51c0e9c0190ce6 0x8041f941df83be 0x1d940188d3304f6 0x1f7406d805d05c6)))) (q (q (q (w 0x1c3c0b940db83be 0x23a4279820106f6 0x25bc3b2803104f6 0x5940efc0d905c6) (w 0x79e08f811a83cb 0x14bc3508c2103ca 0xb2c0d541e581b6 0x1a8461084d903ce)) (q (w 0x36c29781e501b2 0x5343f5800681b7 0x36c3ec8811102a 0x1a8409e839681b7) (w 0x6406d813d889a 0x8a40ef883481b7 0xac20f2c0db14a2 0x36c0f281df165e))) (q (q (w 0x77c109851683bf 0xd43ec40db81b6 0x1fac40a8006806b 0x1e06d87d9027e) (w 0x206a0efc8ed1021 0x3dc0b54035806a 0x8cc0c684ab00fa 0x2da07bc6210c46)) (q (w 0x26407180f706f2 0x188403140b7961a 0x18e2c1857d06f2 0x5c03e40e38b72) (w 0x26a03ec01b0022 0xd2c086823500ce 0x1d40d882d1018a 0x1c09f81570132))))) (q (q (q (q (w 0x1f433980b68137 0x13a44de8d10816f 0x1f7405b87e681ef 0x1f400381010136) (w 0x2dc03e813c816f 0x26fc1bc897e816f 0x5ae03e8100827b 0x6c416880c501ed)) (q (w 0x1f743f3815700ea 0x2dc003809b0426 0x17cc27b813c81ef 0xc0b580990562) (w 0x1e00380b701ee 0x1e003809b0fb1 0x38a04dc5390025 0x16c413b40b785a2))) (q (q (w 0xd8c168813b01b2 0x514191814f00be 0x38e00c80070d46 0x204407bc54b1035) (w 0x38c07d805f02ba 0x6600386a30032 0x4a02fc6a302a1 0x179460f83ff0a7a)) (q (w 0x1a8c3a7828d060a 0x1f43c140e3875a 0x514071805e80fb 0x1e03e80070032) (w 0x173c10486230109 0x288c6cf85730116 0x4c4459401982c2 0x17e2ee869513ae)))) (q (q (q (w 0x2160c486210335 0x82403d80d70029 0x21941d085eb033a 0x214349862104de) (w 0xc8c0a781610312 0x36c003807d0ce6 0x2161428006802b 0x644074015802a)) (q (w 0x1c2c2807d01be 0x58404f4019802a 0x97c4fe408b800e 0x22c3ec814f14b6) (w 0x1c0b080191036 0x235a003c085002a 0x3200ac2db0c76 0x104419940198dce))) (q (q (w 0x22e1bd8478810b 0x5c406e842b1385 0x21e04382b0813f 0x21c08083671079) (w 0x244402e40878b46 0x2c5202ec2e10672 0x13ac0b340d78d2a 0x5d406ec6e101b7)) (q (w 0x6dc0d9806b03fa 0x201c13387970316 0x2c3c16886b10562 0x37e003814d1222) (w 0x38e40f84131069 0x174071808701bd 0x144185800700fa 0xd9c085883c80bb)))))) (q (q (q (q (q (w 0x2cac003807d0b46 0x1f408540878ce6 0x38e0d387e681bf 0x20c3398b2b0216) (w 0x406003807d00a2 0x40441a80f30d61 0x2cac028808300fa 0x37c0d340f38ce6)) (q (w 0x20c5958b1703a2 0x1c339805100ba 0x2a5a06fca2100bb 0x168c05841018b46) (w 0x42e506805c8163 0x1a8c18385790869 0xd9c3ef413180fa 0x5d20a7c5a300f2))) (q (q (w 0x6dc5df81fd00de 0x12843ef818b0366 0x4c407c8b0d050a 0x53c0a8c0070ce6) (w 0x77438186dd01be 0x42c18580070ce6 0x1f7a06fc05d09d2 0x168c4ef8079050a)) (q (w 0x1c06f8083000a 0x11c40f40df8216 0x1a8c41685a3000a 0x42c06f87dd0126) (w 0x176003805d0ca2 0x2bf408f80cf0135 0x78432c409b8d2a 0x11ea067c4e9174e)))) (q (q (q (w 0x11ea016c42b005a 0x206274808107e6 0x195c32a84f30229 0x42e351804681bf) (w 0x192400986191509 0x154350852f0d1a 0x17408fc30b022b 0x53e02e800302f2)) (q (w 0x5861a588f70cad 0x16f432984d91841 0x9c0ba86e30e76 0x78c10e81b3036e) (w 0x19cc0b082e305ae 0x53c0018053000e 0x4c22583e70c6a 0x1a84297868d0c92))) (q (q (w 0x15602e830b00aa 0x112c31a81eb02c1 0xc2c29b81cd1452 0xce402e86a10006) (w 0x358c0e4845e82d7 0x5c622686a10bba 0x1560a7805502d5 0x20a0a7c0fb0fcd)) (q (w 0x17402a8003023e 0x4540b882cc80ab 0x456003807d0b46 0x47e350852f1529) (w 0x1540fa86a10e69 0x1f4185805d022a 0x20d202ecad700ab 0x19cc595800701c6))))) (q (q (q (q (w 0x38c05c81d281c7 0x163a05cc07d01e6 0x183430883f11286 0x2efc139847708f6) (w 0x5449681b3036e 0x5627480cd013e 0x1b840c584db02cd 0xb407c81510942)) (q (w 0x14c0038673002a 0x5627487d5000a 0x194c6b385b90385 0x2d8431a84e9000e) (w 0x543ef85dd1676 0x5602e80b90fba 0x11c2748a210261 0x2e432880150d46))) (q (q (w 0x1f7200ac54300ba 0xcd400a409f8216 0x38e19187e6802b 0x2fe05f86951069) (w 0x540418d31103d 0x2fa00ac00500aa 0xce41a282e71a62 0x20a02ac01500aa)) (q (w 0x368a079c0050172 0x5bc07984e905da 0x194405c410b800e 0x20c3ee86a3008e) (w 0x7f45df4047800a 0x1f7c250818b0366 0x4c414280f9161a 0x42c27480070ce6)))) (q (q (q (w 0x14041804701e6 0x5619a801500aa 0x38c2978afd029d 0x1565108047837e) (w 0xb437386111a81 0x13dc51a8ae101a6 0x11c02987d50fbe 0x174c03e811f03ea)) (q (w 0x14bc350868f0bba 0x17400380050106 0x1f402a8307002a 0x1402e80830a5e) (w 0x21a00ac335002a 0xd9c3ef80791442 0x1e2016c0070b46 0x1c2d187df1442))) (q (q (w 0x156016808300a2 0x146459d8635005d 0x27cc1c684970a26 0x14445787dd09d2) (w 0x1f4094833508ae 0xb602a802d0106 0x452017c01500ba 0x560178015066a)) (q (w 0x288419c8a51017d 0x10342638072805f 0x155c2a989cb01a6 0x26c09f8b0f011e) (w 0xbc002805300fa 0xcd40038339017e 0x33c1a08506805f 0x1bd4363871b0e6e)))))))) (q (q (q (q (q (q (q (w 0xba02ec4e915be 0x474040402f930e 0x2c24003814101a6 0x5401780b909d2) (w 0xbc05c8651013e 0x224289840a805f 0x20c158807d14a2 0x8dc11d805d000a)) (q (w 0xbc041881f047e 0x54003800500a6 0xbe34a8cfc800b 0x1144017805d1079) (w 0x8fc11b823b0ec2 0x168c02a882d1072 0x5411a8007000a 0xac202ac367005f))) (q (q (w 0xbc03e805500be 0xbc68a828480ab 0xb6002802d00aa 0x207c05881cb00a1) (w 0xb404983670fba 0x1c0178005035a 0x32b40b24005802a 0xb426c8056805b)) (q (w 0x170c2298608805b 0x8d403e840b0ed2 0x1c11f80050d42 0x1f4088802d002a) (w 0xc0bc80050a5e 0x11c041402d800a 0xb601680050006 0xb2017c5ad0221)))) (q (q (q (w 0x1f4017402d930e 0x20c3508015046a 0x160028003005a 0x204419c803503be) (w 0x73c40d4015800a 0x243a016c015000a 0x112c26c816116fa 0xcd431a81cd0cae)) (q (w 0xb417185371452 0x1400380150d42 0x195c167875a805b 0x28a431a80c30226) (w 0x206c00386a10672 0x1f400a802d022e 0x2c743ad4015800a 0x1f40ae8a6d01a2))) (q (q (w 0x1c00a87d901ee 0x4b41e34007800a 0x1f40038307086a 0x543ec88110d46) (w 0x3ec3ec4007800a 0x1400a8007005b 0x4400b807e800b 0x306441a40078036)) (q (w 0x5628480048023 0x2072008c0e70021 0x13ac027401789d6 0x7d413681a88037) (w 0x492017c29b053e 0xd626c80070566 0x1c185802f1049 0x242758818805f))))) (q (q (q (q (w 0x3164022857a808f 0x1162df88690c32 0xfd4027c0091035 0x11202ac04709e2) (w 0xfd404740458d4e 0x156023805508e2 0x17620d8c571021 0x171c3348619124d)) (q (w 0x462022c6a7008a 0x82c022814b01f2 0x136409f84f705c2 0x14c41e5404581b2) (w 0x17e10586a90966 0x15426c804500b9 0x1542588832808b 0xd64009405d808a))) (q (q (w 0x1ce356819f079e 0x213427b88171031 0x14c402e807300fb 0x136402280551066) (w 0x1f7427587d8808b 0x176047881080ab 0x17404784f70415 0x15425a8bd280bb)) (q (w 0x17202ac045006a 0x20ca01ac055006a 0x1f201ac035008e 0xd402287e50206) (w 0x15627b8818808f 0x136435b84b310fd 0xd42988035008e 0x17e2a4805e80bb)))) (q (q (q (w 0x136420d84f70fb1 0x11c022805d00be 0x38201ac4d9006a 0xbb44da404585a2) (w 0x6ac40c404785b6 0xd417080d10012 0xd4022805a80bb 0x2064510884d0fca)) (q (w 0x5f400940458012 0x7ca02dc4b110ea 0x1c146405f800e 0x1f600383cc80e7) (w 0x952040c0070655 0x1c2a74087800e 0x23e00383968113 0x2792049c0070831))) (q (q (w 0x1c053409b800e 0x29e00380ba813f 0x112003c007021d 0x25bc408404580ba) (w 0x2c662b87dc80bb 0x2e64098d151079 0x247c00481470fb1 0x2c40228491030a)) (q (w 0x2072058c045123e 0x206a05dcd15121a 0x2ec00483f500ae 0x315c02e40578012) (w 0x2c402b820b0012 0x2eb402283f5006a 0x4da01ac045096a 0xe8a00ec293003a)))))) (q (q (q (q (q (w 0x152022c84d0012 0x258401a80450012 0x209c004881908ae 0x156c1fc4045806a) (w 0x115c06c89c5020e 0x1564b784f307a2 0x20a202bc06d0d91 0x10f400940418082)) (q (w 0x1ec03b807e80db 0x1ee07e849c80ef 0x2072058c0b91059 0x5a402240b98d3a) (w 0xd42a580408177 0x2ac40f40bf808a 0xd4022880f017e 0xd451080408157))) (q (q (w 0x1f62055c0ab008a 0x11448f80bf8012 0x38650a8050819f 0x112067c0cf0156) (w 0x2440e40e38342 0xd40b482b081e7 0x3de02280e30d4e 0xee01d81690161)) (q (w 0x35406489e70939 0x263c276831f1836 0x8403f40b18a36 0xbc14d86c904de) (w 0x39c07480eb0146 0x2ec40a87eb0162 0x52c68a89790616 0x1acc01d80f70156)))) (q (q (q (w 0x11406780e30d4e 0x138402680548043 0x20bc0b4881100ba 0x33c01d80210fe6) (w 0x11407186b30d4e 0x33c09f80f70156 0x34540b4881c8043 0x1acc01089c1106e)) (q (w 0x11406780e30d36 0x247c4ef80be8043 0x1dea017c0ab008a 0x205401f403b825e) (w 0x3fc1b488970fd6 0x146c017814d0012 0x1f72017c0ab0042 0xbc022891f11a6))) (q (q (w 0x3ac09f803e805f 0xbc01085af01d2 0x243f588150156 0x25ea017c0ab01c2) (w 0xbc079403f8d36 0xfe022803f009b 0x171417089690c11 0x7bc0328013088e)) (q (w 0x13434d80cf029a 0x152c158404d808a 0xd601f8035009a 0xd400480b91021) (w 0x20da01ac02f008a 0x3454017804511a6 0xd406780ab00a2 0x5fc01e8406805f))))) (q (q (q (q (w 0x1bcc1bf83d7040a 0x111c47c85c1127a 0xcd40f783550026 0x2ac09a84710042) (w 0x114017869b006a 0x8610a883c8027 0x206a017c1030fb5 0x211c13d4035838a)) (q (w 0xbc414403d90be 0xfe2ca8276805f 0x25442b80a91525 0x20fc00a8820808b) (w 0x156041882a809b 0x17642880151051 0x19639f8b890381 0x11615c81230089))) (q (q (w 0x20e2d5815b105d 0x2563f480150fb5 0x28e40f8015106d 0x2ae3f780151015) (w 0xfe1768265007d 0x401380ed0211 0x9ec13b817304c6 0xb6413b400181a2)) (q (w 0x124086402784c2 0xbc40f40b1820e 0x2e601a8810805f 0xbc00a801f106d) (w 0x4143ed401f80ba 0x31426c8ada80bb 0x39c28981070aa6 0x300205dc8ab15ea)))) (q (q (q (w 0x4143ec40bf8a62 0x3440a081d48193 0x11e427a8d70819f 0x223405980cd02e6) (w 0x4340248029001a 0x204a024c0d9020e 0x40c4168089019e 0x2045a040e18fbe)) (q (w 0x1fdc24880e081c7 0x124402987f70286 0x3b606780c881c3 0x4c62180150922) (w 0x1b6224806c81e7 0x3de00980150209 0x3cc07b83430fb9 0x53405d40f38112))) (q (q (w 0x3de3f981428177 0x124402988170176 0x16e07c805a8177 0x50a07dc0530285) (w 0x3cc05d80fd9886 0x2ee248805301c2 0x4645588170021 0x4440d8807019d)) (q (w 0x20f400985930922 0x201c07d80bb0fce 0x172008c4910176 0x84184805d8ce6) (w 0x1fbc0a180110026 0x4401083091046 0x348c41540bb8026 0x4401080bb0612))))))) (q (q (q (q (q (q (w 0x2415840218026 0x3b2008c0210022 0x4c0448c43002a 0x8402e80128043) (w 0x322010c02100aa 0x840288033000a 0x30402940218026 0x14404480fc80a3)) (q (w 0x50a02ac0130042 0x3f400980330fde 0x4c02880550042 0x15602881428043) (w 0x16840368895182d 0x1dc05083830776 0x22dc25380e701e2 0x2afc25680a5013e))) (q (q (w 0x7f4024405d902e 0x34131888d04ee 0x43401480b1182e 0x2fc3ee402981b2) (w 0x12609d81051a56 0x2e424886730052 0xd2014c01300ba 0x8a401780030066)) (q (w 0xa460180b8805f 0xa6009802f00ba 0x28e44ab87210b21 0x33423c84e309ea) (w 0x175c2c640338166 0x81c36486110dea 0x2c4090800f0066 0x9c1758c17021a)))) (q (q (q (w 0x12400985a301b2 0x22405c80510ce6 0x3e0098029005e 0x19cc00781050fa9) (w 0x7c04a400f8026 0x4c0178491001e 0x2c40748056801f 0x3a00fc107021a)) (q (w 0x44009802100aa 0x1fbc40b87ea801f 0x2f460187f30023 0x3e010800f0026) (w 0x1e3c0674021809e 0x8600788070042 0x50c3f385930025 0x3c0108845100e))) (q (q (w 0x4c00480048043 0x3e007802110a2 0x4ca010c1230325 0x9e28d883100f6) (w 0x3a014c0051039 0x1374483402f8a96 0x110c36183d1008e 0x215c0cb802101aa)) (q (w 0xfa428d80250722 0x69461587e30106 0x2010c5490c6e 0x1cdc39d86d30dc6) (w 0x8c3ed40018b7a 0x13e40004023903e 0xfc17789070376 0x2540da88368003))))) (q (q (q (q (w 0x189c0118001002a 0x3c01780d10026 0x5601b81988003 0x5400180090059) (w 0x601780010026 0x89424b80eb0729 0x8e1e4851f08ba 0xf2012c1f70001)) (q (w 0xc401f8053025e 0x4407d403185c6 0x34401280310023 0x3da012c00f0002) (w 0x40178025105e 0x14510881c8003 0x9600780130012 0x288400840018002))) (q (q (w 0x1f640da880e8023 0x3c0048a210022 0x152c004809c8023 0xea008c011001e) (w 0xbe52e803f05c6 0x205462181430059 0x4400480130006 0xfa401080448007)) (q (w 0x4e041802f002a 0x8a00ac0d90331 0x65c032812b0e26 0x56c28d8021004e) (w 0x4c00a863707d2 0x440018c470106 0x60128001001e 0xe00082f718e9)))) (q (q (q (w 0x3e48381bd0375 0x2284077842d00fd 0x41538267066a 0x465980628023) (w 0x16fc62c8619012e 0x4f405b895a8027 0x187c0c040158002 0x8e2df8c590043)) (q (w 0x134c2e7809b038d 0xa2a012c001150a 0x413340278002 0xbe0008174805b) (w 0x61a018c0010305 0x413e40338002 0xee00082fe806b 0x32a01ec0010765))) (q (q (w 0x4039403f8002 0x11e000807c808b 0x552024c0010801 0x4377404f8002) (w 0x1560008cc080a3 0x8ba02bc0011aa1 0x4142405d8002 0x196000807880c7)) (q (w 0x262036c001054d 0x40ab40738002 0x1d6000807480ef 0x29a03cc0010361) (w 0xb9c05440018002 0x76442b8a9305ae 0x244c3802880f7 0xc42e1802080fb)))))) (q (q (q (q (q (w 0x2062010c08f004a 0x28c41940258052 0x209c002882a8053 0x11c0af80068107) (w 0x41c0738162800f 0x31403a82d1005a 0x1e609f807700f2 0x5da044c4f1131d)) (q (w 0x1f640a2804502be 0x1d403b80730012 0x1c3f3404580f2 0x1dc039802d0002) (w 0x1d2000c07900ea 0x6000804503e2 0x3402180af01c9 0x41c058806f167e))) (q (q (w 0xb401380c5021a 0x2400087eb0922 0x1f8c1448b58800f 0x174c421802b0b22) (w 0x8fc3ad84510c06 0x38c0c581b3046a 0xb40b6803116e6 0x42d1849100a6)) (q (w 0x3603180091026 0x88c1168b2d0eb5 0xec023814901c6 0x2044006800705a2) (w 0x35c40e813f005a 0x942003c0090002 0x329c335811b0c36 0x72006c0070d5a)))) (q (q (q (w 0x38c3ad804902a6 0xc2c0ca814901f2 0xb4401d8047068e 0x40168007001a) (w 0x21f40318491027e 0x2fb2003c0091036 0x206c003881900da 0x1b454f40078012)) (q (w 0xd4c174800e801b 0x1c0128b350aa2 0x340048001027e 0x19f40c58842800f) (w 0x181c11885d301c6 0x259411a876908a2 0x42d1802d1a62 0x210c3f18b30803b))) (q (q (w 0x181c03585d302ce 0x1da436f845100ae 0x8fc5ac86f7136a 0x14c00082350476) (w 0x9e40380070922 0x6cc0fe8955005d 0x62c013803b8696 0x74185830d1682)) (q (w 0x15442488053005a 0x168c09f8007161e 0xce441a86bb0002 0x11440ac401d8ce6) (w 0x144c1158603026e 0xac594805f0ba6 0x38c07c8339056e 0x59a013c081005a))))) (q (q (q (q (w 0x9c5ac84eb15ce 0x8d40b6803116e6 0x14c0048d310026 0x4fc0038b0f0922) (w 0x9e2df80010b46 0x10e1b5836f0b1d 0x36c36f806b00ad 0x411d8b59136a)) (q (w 0x116003849100a6 0x1ac0fe80db1049 0x1141a581b70366 0x2d040c58043008f) (w 0x14c016830b061a 0x1c58785510922 0x10e00085a3027e 0x2d64022818f01b5))) (q (q (w 0x1c24880530002 0x74021802680bf 0x1a043058084804f 0x180c2e9867d00c2) (w 0x8d411f875f08a2 0x168c2a8834900b2 0x16443f8867a8087 0x180c03585d31086)) (q (w 0x1c5436f845100ae 0x8fc5ac89b50ebe 0x14c00082350476 0xc345a0818b0076) (w 0x14c01680430616 0x1c58785510922 0x16fc00085a3027e 0x11200ec01d004e)))) (q (q (q (w 0x180c0c585d30056 0x1d84018845101c6 0x34c44b28013046a 0x1c5878551005a) (w 0x18c3fb813f0002 0x62c02340138b7e 0x4c185830d1682 0x15442488053005a)) (q (w 0x4fc0008007161e 0x962009c0630fee 0x1c6988027835e 0x201dc001027e) (w 0x9e09f8007004e 0x36c069806b0219 0x2c3c2488053104a 0xb9409f80070002))) (q (q (w 0x4c01d80270696 0x20f441687f7027e 0x34b2009c01d00c6 0x15dc560821100d2) (w 0x16fc00483bd09ce 0x3e4016829b006a 0x114401180310102 0x92c1168602803b)) (q (w 0x114400e839f02f6 0x18c03380710ece 0xc407185bf0002 0x34c086802d0046) (w 0x4c4268007027e 0x5c16a81268027 0x168c055823700be 0x18c5878491009a))))))))) (q (q (q (q (q (w 0x40038009000a 0x3740174017827e 0x6dc0d9806b03fa 0xd2c1858b410316) (w 0x2ac01680171a62 0x2c3c248804d0b46 0x4fc000800700c6 0x5e24880130052)) (q (w 0x5c42680d7109d 0x33ec03f40138026 0x3e42988a1b0ad2 0x24a00bc4b10322) (w 0x33ec2e5861f00ba 0x12c402d84a3094e 0x4a00ec53101f2 0x13cc0454013802e))) (q (q (w 0x1fec364816708b6 0x1ea011cb73002f 0x5c5b9804b0676 0x1b7c017870d0dea) (w 0x2c3c2488053136a 0x2cd41a9863701be 0x409f80070aa2 0x2c0288c80802f)) (q (w 0xd4c2a889b5002e 0x14c000813f166a 0x194406f81010922 0x18c1a985510c6e) (w 0x409f8007166a 0x1a005c01300fa 0x49a00bc0131826 0x4274813f05d2)))) (q (q (q (w 0x1c009800b1066 0x1c3508020800f 0x340058017109e 0x12453f817a800f) (w 0x1b4004852c8017 0x5e03685de8027 0x1b7c06d805516e5 0x174c01589b50dea)) (q (w 0x8fc3ae84510c06 0x15442d182350476 0x20843f78053161e 0x20c413800100c6) (w 0x1c09f8009101e 0x6dc035801a8043 0xb407382a10316 0x20842d187ef161e))) (q (q (w 0x841a4830b00c6 0xac42df80390272 0x409f8009101e 0x203a00dc007104e) (w 0x1c09f80091876 0xbc011401b8036 0x26d437a86df0e1a 0x2c3c00d8353166a)) (q (w 0x209c04185a30aa2 0x14c004880f027e 0x1c03188210fde 0x2c01e401b8002) (w 0x18c0168009053a 0x52005c06d0002 0x13a400580c70066 0x5c31686b3103e))))) (q (q (q (q (w 0x203c00d806d0082 0x242005c0070012 0x8d404381b900e2 0x174c62c860302da) (w 0x19bc6a386190c8e 0xcba00ac0010012 0x1364218801505a2 0x205428d87710aaa)) (q (w 0x168c003813f0fd6 0x403180091026 0x1bd40eb801e802b 0x1234015834b015a) (w 0xc2e98235010e 0x204435680b519be 0x2054158887d002a 0xda401285510fd6))) (q (q (w 0x2c00480071032 0x3a001c001027e 0xc59a83530186 0xce400480250aa2) (w 0x2c01b8001027e 0x1acc04488108007 0x24009862d0eb2 0xc036800b027e)) (q (w 0xfa001c00b006e 0x4419a80f50346 0x1f942d1808c800f 0x13c407400b8fbe) (w 0x3e00180090fb2 0x13ac08380b10031 0x3c0a080d3023a 0x1f7400080030faa)))) (q (q (q (w 0x743f340118006 0xe3419940138006 0x11641f881db1472 0xbc423d84550c22) (w 0xb0c27b8a1f05ba 0x3c009863701a6 0x403187df0faa 0xc3ed80110a62)) (q (w 0x13c413400f80ca 0x20aa008c0030fca 0x1400787e9009e 0x1600180090022) (w 0x403180090015 0x19400284910006 0x2c01b88188017 0x34002c0050012))) (q (q (w 0x1f72005c0030fb6 0x1b431686b30f1e 0xc3ec800b000a 0x1c454400d8012) (w 0x2c09a800d0fd2 0x18c01680090fb2 0x1403680030002 0x5123e)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h44 h58 h59 h64 h76 h78 h79 h91 h100 h114 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u120 (R u114 (R u100 Z2685 100) 114) 120)
  have u56 := (R u120 Z2859 120)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613806 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4094,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1083 21),(R u101 Z1936 101),(R u120 (R Z2907 u116 116) 120)⟩,⟨Z247,Z1328,Z2154,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z570 12),(R Z1547 u78 78),Z2366,Z3560⟩,⟨(R u114 Z925 114),(R u114 (R u100 Z1752 100) 114),(R (R u114 Z2592 114) u122 122),Z3995⟩⟩,⟨⟨⟨Z35,Z4126,Z35,Z35⟩,(R u21 Z1144 21),(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨Z396,(R (R u91 Z1393 91) u123 123),(R Z2217 u123 123),(R u120 Z3298 120)⟩,⟨(R (R u14 Z692 14) u142 142),(R u91 (R u79 Z1585 79) 91),Z2399,Z3670⟩,⟨(R u91 Z980 91),(R u100 Z1801 100),(R (R Z2645 u116 116) u123 123),Z4016⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4156,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1205 u56 56),Z2046,Z3129⟩,⟨(R u65 Z450 65),(R u21 Z1461 21),Z2276,Z3319⟩,⟨(R u14 (R u12 Z790 12) 14),Z1620,(R u79 Z2426 79),Z3823⟩,⟨Z1020,(R (R u100 Z1869 100) u116 116),(R u120 (R u114 Z2791 114) 120),Z4037⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1242 57),Z2086,Z3198⟩,⟨Z505,(R u14 Z1512 14),Z2335,Z3495⟩,⟨(R u21 (R u1 Z847 1) 21),Z1656,Z2477,Z3911⟩,⟨(R u21 Z1057 21),(R u101 Z1898 101),(R u120 Z2839 120),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4100,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1106 85),Z1958,(R u120 (R Z2911 u116 116) 120)⟩,⟨(R (R Z298 u69 69) u78 78),(R Z1338 u122 122),(R Z2166 u122 122),(R Z3258 u123 123)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R Z1552 u78 78),(R Z2377 u78 78),Z3613⟩,⟨Z930,(R u114 Z1757 114),Z2613,Z3999⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4131,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1166 85),(R u101 Z1998 101),Z3097⟩,⟨Z403,(R u91 Z1425 91),(R Z2222 u123 123),Z3302⟩,⟨(R u79 Z751 79),(R u79 Z1589 79),Z2411,Z3699⟩,⟨Z992,(R u100 Z1846 100),(R u37 (R u21 Z2710 21) 37),Z4021⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4160,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u120 Z1217 120),(R u100 Z2050 100),(R u121 Z3143 121)⟩,⟨(R u12 Z462 12),(R u85 Z1488 85),(R u37 Z2291 37),Z3325⟩,⟨(R u12 Z794 12),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2435,Z3866⟩,⟨Z1029,(R u37 Z1879 37),(R u120 Z2795 120),Z4043⟩⟩,⟨⟨(R u12 Z146 12),(R u121 Z1268 121),(R u121 Z2102 121),(R Z3205 u122 122)⟩,⟨(R u12 Z516 12),(R u14 Z1516 14),Z2341,Z3503⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1666 1) 37),Z2485,Z3916⟩,⟨(R u85 Z1062 85),(R u37 Z1906 37),Z2849,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4115,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1111 85),(R u37 Z1969 37),(R u57 Z2926 57)⟩,⟨(R u79 Z343 79),(R u91 Z1372 91),Z2170,(R Z3263 u123 123)⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1574 u15 15) u27 27),(R Z2381 u78 78),Z3644⟩,⟨(R Z957 u27 27),Z1785,(R (R Z2619 u59 59) u179 179),Z4006⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4136,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1171 85),Z2011,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨(R u1 Z408 1),Z1433,(R u100 Z2254 100),Z3306⟩,⟨(R u79 Z772 79),(R u91 (R u79 Z1596 79) 91),(R u79 Z2415 79),Z3767⟩,⟨(R (R Z1010 u28 28) u148 148),(R u100 Z1853 100),(R u101 (R u85 Z2736 85) 101),Z4027⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4167,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1222,(R u120 (R u100 Z2056 100) 120),Z3158⟩,⟨(R u14 (R u12 Z471 12) 14),Z1500,(R u101 Z2316 101),Z3375⟩,⟨(R u79 Z811 79),Z1643,(R (R Z2457 u44 44) u176 176),Z3899⟩,⟨(R Z1039 u116 116),(R u37 (R Z1888 u5 5) 37),Z2799,Z4048⟩⟩,⟨⟨(R u12 Z158 12),Z1288,Z2117,(R Z3210 u122 122)⟩,⟨(R u79 Z551 79),(R u14 Z1520 14),(R u14 Z2345 14),Z3521⟩,⟨Z897,(R u101 (R u65 Z1692 65) 101),(R Z2511 u50 50),Z3983⟩,⟨(R u85 Z1069 85),(R u37 Z1910 37),(R u120 Z2888 120),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4121,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1131 21),(R u37 Z1974 37),(R u121 Z2939 121)⟩,⟨(R Z378 u136 136),(R (R u91 Z1389 91) u123 123),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3294⟩,⟨(R (R Z669 u69 69) u78 78),(R u91 Z1580 91),Z2387,Z3661⟩,⟨(R u91 Z970 91),(R u100 Z1797 100),Z2639,Z4012⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4148,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1190,(R u100 Z2042 100),(R u57 Z3111 57)⟩,⟨(R u65 Z437 65),(R u21 Z1449 21),Z2261,(R u120 Z3310 120)⟩,⟨(R u79 Z776 79),Z1606,Z2420,Z3816⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R u100 Z1865 100) u116 116),Z2753,Z4032⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1227 120),(R u57 Z2070 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z475 12),(R u14 Z1506 14),Z2329,Z3447⟩,⟨(R (R Z829 u76 76) u78 78),Z1651,Z2464,Z3905⟩,⟨(R u21 Z1046 21),(R u101 Z1892 101),(R Z2829 u56 56),Z4068⟩⟩,⟨⟨(R u100 Z180 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3231⟩,⟨(R u91 (R u79 Z557 79) 91),Z1537,(R u14 Z2349 14),Z3546⟩,⟨Z921,Z1712,(R u114 Z2586 114),Z3989⟩,⟨(R u21 Z1078 21),(R u37 Z1914 37),(R u120 Z2899 120),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4097,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1085 21),(R u101 Z1937 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨(R Z270 u5 5),Z1331,Z2156,Z3241⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R Z1549 u78 78),Z2367,Z3608⟩,⟨(R u114 Z927 114),(R u100 Z1753 100),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3996⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4127,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1156 85),(R u101 Z1995 101),(R u121 Z2944 121)⟩,⟨Z400,(R u91 Z1421 91),(R Z2219 u123 123),(R u120 Z3299 120)⟩,⟨(R (R u14 Z693 14) u142 142),(R u91 Z1586 91),(R Z2404 u15 15),Z3689⟩,⟨(R u91 Z982 91),Z1811,Z2656,Z4017⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4157,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1213,(R u120 Z2047 120),(R u121 Z3132 121)⟩,⟨Z455,(R u85 Z1475 85),(R u37 Z2278 37),Z3321⟩,⟨(R u14 Z791 14),(R (R Z1627 u28 28) u160 160),(R u79 Z2427 79),Z3824⟩,⟨Z1023,(R (R u100 Z1870 100) u116 116),(R u120 (R u114 Z2792 114) 120),Z4039⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1245 57),(R u121 Z2093 121),Z3199⟩,⟨(R (R Z506 u76 76) u78 78),Z1513,(R u14 Z2336 14),Z3496⟩,⟨(R u21 (R u1 Z849 1) 21),Z1657,Z2482,Z3912⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),(R u120 Z2840 120),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4101,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1107 85),(R u37 Z1959 37),(R u57 Z2923 57)⟩,⟨(R u79 Z331 79),(R Z1339 u122 122),(R Z2167 u122 122),(R Z3259 u123 123)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1553,(R Z2378 u78 78),Z3632⟩,⟨Z936,(R u114 Z1758 114),(R (R Z2615 u59 59) u179 179),Z4000⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4132,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1167 85),(R u101 Z1999 101),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨Z404,(R u91 Z1427 91),Z2250,Z3303⟩,⟨(R u79 Z755 79),(R u91 (R u79 Z1591 79) 91),(R u79 Z2412 79),Z3752⟩,⟨Z1001,(R u100 Z1848 100),(R u37 (R u21 Z2716 21) 37),Z4023⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4161,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u120 Z1218 120),(R u120 Z2051 120),(R u121 Z3144 121)⟩,⟨(R u12 Z463 12),(R u85 Z1490 85),(R u101 Z2304 101),Z3327⟩,⟨(R u12 Z795 12),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2437,Z3868⟩,⟨Z1036,(R u37 Z1880 37),(R u114 Z2796 114),Z4044⟩⟩,⟨⟨(R u12 Z149 12),(R u121 Z1271 121),(R u121 Z2106 121),(R Z3206 u122 122)⟩,⟨(R u12 Z521 12),(R u14 Z1517 14),(R u14 Z2342 14),Z3506⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1672 1) 37),Z2486,Z3917⟩,⟨(R u85 Z1064 85),(R u37 Z1907 37),Z2850,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4117,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1128,(R u37 Z1970 37),(R u57 Z2927 57)⟩,⟨(R u79 Z346 79),(R u91 Z1375 91),Z2181,Z3291⟩,⟨(R u79 Z656 79),(R (R Z1576 u15 15) u27 27),Z2382,Z3645⟩,⟨(R Z962 u27 27),(R Z1787 u36 36),(R (R Z2620 u59 59) u179 179),Z4007⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4138,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1180,Z2020,(R (R Z3103 u116 116) u123 123)⟩,⟨(R u1 Z421 1),Z1435,Z2255,(R u120 Z3307 120)⟩,⟨(R u79 Z773 79),(R u91 Z1597 91),Z2416,Z3769⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1855 100),(R u101 (R u85 Z2742 85) 101),Z4028⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1223 120),(R u120 Z2057 120),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u14 (R u12 Z472 12) 14),Z1501,(R u101 Z2317 101),Z3422⟩,⟨(R u79 Z812 79),Z1644,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3900⟩,⟨(R Z1040 u116 116),(R u101 Z1889 101),Z2806,Z4049⟩⟩,⟨⟨(R Z164 u36 36),Z1305,Z2135,Z3211⟩,⟨(R u91 Z554 91),Z1527,Z2346,Z3522⟩,⟨(R Z906 u50 50),(R u101 (R u65 Z1698 65) 101),(R u121 (R u114 Z2516 114) 121),Z3984⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1911 37),(R u120 Z2889 120),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4122,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1133 21),(R Z1983 u167 167),(R u121 Z2940 121)⟩,⟨(R Z379 u136 136),(R (R u91 Z1390 91) u123 123),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z3295 120)⟩,⟨(R u14 Z684 14),(R u79 Z1582 79),Z2388,Z3663⟩,⟨(R u91 Z971 91),(R u100 Z1798 100),(R (R Z2641 u116 116) u123 123),Z4013⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4149,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1193,(R u120 (R u100 Z2043 100) 120),(R u57 Z3112 57)⟩,⟨(R u65 Z441 65),(R u21 Z1452 21),(R u100 Z2263 100),Z3313⟩,⟨Z777,Z1608,(R u79 Z2421 79),Z3817⟩,⟨Z1016,(R u100 Z1866 100),Z2773,Z4033⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1228 120),(R u57 Z2074 57),Z3186⟩,⟨(R u14 Z478 14),Z1507,Z2330,Z3488⟩,⟨Z830,Z1653,Z2467,Z3907⟩,⟨(R u21 Z1049 21),(R u101 Z1894 101),(R Z2830 u56 56),Z4069⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u91 Z558 91),Z1539,Z2356,Z3555⟩,⟨(R u114 Z922 114),(R (R Z1735 u36 36) u50 50),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3990⟩,⟨(R u21 Z1080 21),(R u101 Z1932 101),(R u120 Z2900 120),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4098,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1103 85),(R u101 Z1939 101),(R u120 Z2909 120)⟩,⟨Z285,(R Z1336 u122 122),Z2161,Z3245⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R Z1550 u78 78),Z2369,Z3610⟩,⟨(R u114 Z928 114),(R u114 (R u100 Z1754 100) 114),Z2594,Z3997⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4128,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1157 85),(R u101 Z1996 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z401,(R u91 Z1422 91),(R Z2220 u123 123),Z3300⟩,⟨(R (R u14 Z694 14) u142 142),(R u79 Z1587 79),(R Z2406 u15 15),Z3691⟩,⟨Z985,Z1817,(R (R (R Z2670 u36 36) u50 50) u56 56),Z4019⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4158,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u120 Z1215 120),(R u100 Z2048 100),(R u121 Z3137 121)⟩,⟨Z459,(R u85 Z1481 85),(R u37 Z2284 37),Z3322⟩,⟨(R u14 Z792 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u79 Z2428 79),Z3825⟩,⟨Z1026,(R u37 Z1875 37),(R u120 Z2793 120),Z4040⟩⟩,⟨⟨Z139,(R Z1256 u27 27),(R u121 Z2096 121),Z3200⟩,⟨(R (R Z507 u76 76) u78 78),(R u14 Z1514 14),(R u14 Z2339 14),Z3500⟩,⟨(R u85 (R u65 Z862 65) 85),Z1658,Z2483,Z3913⟩,⟨(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2841 120),Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4102,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1108 85),(R u37 Z1960 37),(R u57 Z2924 57)⟩,⟨(R u79 Z334 79),(R Z1340 u122 122),(R Z2168 u122 122),(R Z3260 u123 123)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1557,(R Z2379 u78 78),Z3635⟩,⟨Z943,Z1765,(R (R Z2616 u59 59) u179 179),Z4003⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4134,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1168 85),(R u101 Z2000 101),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨Z405,(R u91 Z1429 91),(R u100 Z2251 100),(R u120 Z3304 120)⟩,⟨(R u79 Z757 79),(R u91 Z1592 91),Z2413,Z3756⟩,⟨Z1002,(R u100 Z1849 100),(R u37 (R u21 Z2719 21) 37),Z4024⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4165,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1219,(R u120 (R u100 Z2054 100) 120),(R u121 Z3150 121)⟩,⟨Z469,(R u85 Z1493 85),(R u101 Z2310 101),Z3328⟩,⟨(R u12 Z796 12),Z1635,Z2439,Z3870⟩,⟨(R Z1037 u116 116),(R u37 Z1882 37),(R u114 Z2797 114),Z4045⟩⟩,⟨⟨(R u12 Z152 12),(R u121 (R u91 Z1274 91) 121),(R u121 Z2109 121),(R Z3207 u122 122)⟩,⟨(R (R Z538 u15 15) u27 27),Z1518,Z2343,Z3517⟩,⟨Z883,(R u37 (R u1 Z1677 1) 37),Z2487,Z3981⟩,⟨(R u85 Z1066 85),(R u37 Z1908 37),Z2858,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4118,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,(R u37 Z1971 37),(R u57 Z2928 57)⟩,⟨Z353,(R u91 Z1381 91),Z2188,(R u120 Z3292 120)⟩,⟨(R u79 Z657 79),(R (R Z1578 u15 15) u27 27),Z2383,Z3649⟩,⟨(R u91 Z967 91),(R Z1788 u36 36),Z2632,Z4008⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4139,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1182,Z2026,Z3105⟩,⟨(R Z429 u137 137),(R Z1446 u76 76),(R u100 Z2257 100),(R u120 Z3308 120)⟩,⟨(R u79 Z774 79),(R u91 (R u79 Z1598 79) 91),(R u79 Z2417 79),Z3794⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z1857 100),(R u101 (R u85 Z2745 85) 101),Z4029⟩⟩,⟨⟨(R u65 Z115 65),(R u120 Z1224 120),Z2064,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z473 12),(R u14 Z1503 14),(R u101 Z2320 101),Z3427⟩,⟨(R u79 Z813 79),Z1647,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3901⟩,⟨(R Z1041 u116 116),(R u101 Z1890 101),Z2823,Z4065⟩⟩,⟨⟨(R u100 Z174 100),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3225⟩,⟨(R u91 (R u79 Z555 79) 91),Z1530,(R u14 Z2347 14),Z3524⟩,⟨(R Z908 u50 50),(R u101 (R u65 Z1703 65) 101),(R u114 Z2574 114),Z3987⟩,⟨Z1076,(R u37 Z1912 37),(R u120 Z2894 120),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4123,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1140 21),(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨Z381,(R (R u91 Z1391 91) u123 123),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3296⟩,⟨(R u14 Z687 14),Z1583,Z2390,Z3665⟩,⟨Z972,(R u100 Z1799 100),(R (R Z2642 u116 116) u123 123),Z4014⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4152,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1196,(R u100 Z2044 100),(R u57 Z3117 57)⟩,⟨(R u65 Z443 65),(R u21 Z1456 21),(R u100 Z2266 100),Z3317⟩,⟨(R u14 (R u12 Z788 12) 14),Z1609,(R u79 Z2424 79),Z3820⟩,⟨Z1017,(R (R u100 Z1867 100) u116 116),(R (R Z2776 u50 50) u56 56),Z4035⟩⟩,⟨⟨(R u65 Z127 65),Z1229,(R u57 Z2076 57),Z3187⟩,⟨Z479,(R u14 Z1510 14),Z2332,Z3489⟩,⟨(R u21 (R u1 Z836 1) 21),Z1654,Z2469,Z3908⟩,⟨(R u21 Z1050 21),(R u101 Z1895 101),(R u120 Z2837 120),Z4070⟩⟩,⟨⟨(R u100 Z186 100),Z1325,Z2144,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z566 12),Z1541,Z2358,Z3557⟩,⟨Z923,(R u100 Z1749 100),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3991⟩,⟨(R u21 Z1081 21),(R u101 Z1933 101),(R u120 Z2901 120),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4099,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1104 85),Z1957,(R u120 (R Z2910 u116 116) 120)⟩,⟨Z286,(R Z1337 u122 122),(R Z2164 u122 122),Z3246⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z1551 u78 78),Z2372,Z3612⟩,⟨(R u114 Z929 114),(R u114 Z1755 114),Z2600,Z3998⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4130,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1159 85),(R u101 Z1997 101),Z3052⟩,⟨Z402,(R u91 Z1424 91),(R Z2221 u123 123),(R u120 Z3301 120)⟩,⟨(R (R u14 Z697 14) u142 142),Z1588,Z2409,Z3694⟩,⟨Z989,(R u100 Z1845 100),Z2700,Z4020⟩⟩,⟨⟨⟨Z88,Z4159,Z88,Z88⟩,Z1216,(R u120 (R u100 Z2049 100) 120),(R u121 Z3138 121)⟩,⟨(R u14 (R u12 Z460 12) 14),(R u85 Z1482 85),(R u37 Z2287 37),Z3323⟩,⟨(R u14 Z793 14),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2429,Z3854⟩,⟨Z1027,(R u37 Z1876 37),(R u120 Z2794 120),Z4041⟩⟩,⟨⟨Z141,(R u121 (R u91 Z1265 91) 121),(R u121 Z2100 121),Z3204⟩,⟨Z512,Z1515,Z2340,Z3501⟩,⟨(R u85 (R u65 Z868 65) 85),Z1659,Z2484,Z3915⟩,⟨(R u85 Z1061 85),Z1905,(R u120 Z2842 120),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4114,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1109 85),(R u37 Z1961 37),(R u57 Z2925 57)⟩,⟨(R u79 Z335 79),(R u91 Z1369 91),(R Z2169 u122 122),(R Z3262 u123 123)⟩,⟨Z618,Z1562,(R Z2380 u78 78),Z3639⟩,⟨Z946,Z1782,(R (R Z2618 u59 59) u179 179),Z4004⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4135,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1170 85),Z2009,(R (R Z3101 u122 122) u123 123)⟩,⟨Z406,Z1431,Z2252,(R u120 Z3305 120)⟩,⟨(R u79 Z771 79),(R u79 Z1595 79),Z2414,Z3757⟩,⟨Z1008,(R u100 Z1851 100),(R u37 (R u21 Z2720 21) 37),Z4025⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4166,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u120 Z1221 120),(R u100 Z2055 100),Z3155⟩,⟨(R u14 (R u12 Z470 12) 14),Z1496,(R u101 Z2311 101),Z3352⟩,⟨Z797,Z1640,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3898⟩,⟨(R Z1038 u116 116),(R u37 Z1885 37),(R u114 Z2798 114),Z4047⟩⟩,⟨⟨(R u12 Z155 12),(R u121 (R u91 Z1277 91) 121),Z2112,(R Z3209 u122 122)⟩,⟨(R u91 (R u79 Z550 79) 91),(R u14 Z1519 14),(R u14 Z2344 14),Z3519⟩,⟨Z894,(R u37 (R u1 Z1678 1) 37),Z2488,Z3982⟩,⟨(R u85 Z1068 85),(R u37 Z1909 37),(R u120 Z2887 120),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4119,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1130 21),(R u37 Z1972 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z365,(R u91 Z1384 91),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3293⟩,⟨(R u79 Z660 79),(R (R Z1579 u15 15) u27 27),Z2385,Z3651⟩,⟨Z969,(R u100 Z1796 100),Z2636,Z4011⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4140,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1187,(R (R Z2034 u36 36) u56 56),(R u57 Z3106 57)⟩,⟨(R u65 Z434 65),Z1447,(R u100 Z2260 100),Z3309⟩,⟨(R u79 Z775 79),(R u79 Z1599 79),(R u79 Z2418 79),Z3810⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z1862 100),(R u101 (R u85 Z2746 85) 101),Z4031⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1226 120),(R u57 Z2067 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z474 12),Z1504,Z2325,Z3445⟩,⟨Z823,Z1650,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3903⟩,⟨(R u21 Z1044 21),(R u101 Z1891 101),Z2824,Z4066⟩⟩,⟨⟨(R u100 Z177 100),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3226⟩,⟨(R u79 Z556 79),Z1533,(R u14 Z2348 14),Z3525⟩,⟨Z920,(R u101 (R u65 Z1704 65) 101),(R u114 Z2577 114),Z3988⟩,⟨(R u21 Z1077 21),(R u37 Z1913 37),(R u120 Z2895 120),Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4124,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1142 21),(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨Z387,(R (R u91 Z1392 91) u123 123),Z2211,Z3297⟩,⟨(R u14 Z690 14),(R u91 Z1584 91),Z2394,Z3668⟩,⟨(R u91 Z979 91),(R u100 Z1800 100),(R (R Z2644 u116 116) u123 123),Z4015⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4153,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1199,(R u120 Z2045 120),(R u57 Z3118 57)⟩,⟨(R u65 Z447 65),(R u21 Z1458 21),(R Z2272 u76 76),Z3318⟩,⟨(R u14 (R u12 Z789 12) 14),Z1614,Z2425,Z3821⟩,⟨Z1018,(R (R u100 Z1868 100) u116 116),(R u120 (R u114 Z2790 114) 120),Z4036⟩⟩,⟨⟨(R u65 Z128 65),Z1235,(R u57 Z2080 57),Z3188⟩,⟨Z495,Z1511,(R u14 Z2333 14),Z3491⟩,⟨(R u21 (R u1 Z842 1) 21),Z1655,Z2472,Z3909⟩,⟨(R u21 Z1052 21),(R u101 Z1896 101),(R u120 Z2838 120),Z4072⟩⟩,⟨⟨(R Z188 u76 76),Z1326,Z2147,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z567 12),Z1544,Z2361,Z3559⟩,⟨(R u114 Z924 114),(R u114 (R u100 Z1750 100) 114),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3992⟩,⟨(R u21 Z1082 21),(R u101 Z1934 101),(R u120 (R Z2906 u116 116) 120),Z4093⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
