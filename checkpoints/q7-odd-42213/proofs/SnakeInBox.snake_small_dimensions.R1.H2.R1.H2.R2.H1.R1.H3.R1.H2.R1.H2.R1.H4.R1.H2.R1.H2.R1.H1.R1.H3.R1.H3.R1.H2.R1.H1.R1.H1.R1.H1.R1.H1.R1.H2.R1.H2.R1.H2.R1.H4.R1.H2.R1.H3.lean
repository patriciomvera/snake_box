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
private def s2561011 : Store4 := (node (node (node (node (node (lf 57349) (lf 56630687883271) (lf 3162371) (lf 57349)) (node (lf 1761431) (lf 123709085573265) (lf 9664692240) (lf 1761431)) (node (lf 8560081976655523119240) (lf 15101321435) (lf 1015875) (lf 8560081976655523119240)) (node (lf 4228358203) (lf 62129856897071) (lf 4228358203) (lf 4228358203))) (node (node (lf 4630683653) (lf 1044953874094915720) (lf 3309861) (lf 4630683653)) (node (lf 999903581619536014) (lf 50583239802900) (lf 105564391079976) (lf 999903581619536014)) (node (lf 7315234853) (lf 9445746397716005191888) (lf 14362280022) (lf 7315234853)) (node (lf 8389107757) (lf 62129856946281) (lf 8389107757) (lf 8389107757))) (node (node (lf 2751537157) (lf 6241787981) (lf 3227975) (lf 2751537157)) (node (lf 1351843) (lf 6376104027) (lf 688180) (lf 1351843)) (node (lf 35737416622097) (lf 1908841) (lf 1015915) (lf 35737416622097)) (node (lf 17114325179) (lf 1007699) (lf 17114325179) (lf 17114325179))) (node (node (lf 434197) (lf 16040730831) (lf 3342701) (lf 434197)) (node (lf 11745435815) (lf 6241820749) (lf 15772155968) (lf 11745435815)) (node (lf 132504104607889) (lf 893035) (lf 132504104607889) (lf 132504104607889)) (node (lf 9445602264933595545760) (lf 2089087) (lf 9445602264933595545760) (lf 9445602264933595545760)))) (node (node (node (lf 1106053) (lf 15503843527) (lf 3260675) (lf 1106053)) (node (lf 2147663892) (lf 132506252353741) (lf 12886237248) (lf 2147663892)) (node (lf 1433773) (lf 140202833862863) (lf 15033172052) (lf 1433773)) (node (lf 35738222026805) (lf 69826438291503) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 11074117765) (lf 745551) (lf 3162411) (lf 11074117765)) (node (lf 794657) (lf 52232641372183) (lf 117659019165736) (lf 794657)) (node (lf 1433647) (lf 9445746396616225063072) (lf 15033262176) (lf 1433647)) (node (lf 69823350956079) (lf 508967238281003088) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 11342585993) (lf 7315628109) (lf 3244363) (lf 11342585993)) (node (lf 29139809902597) (lf 1810525) (lf 876596) (lf 29139809902597)) (node (lf 35737416572945) (lf 66528037642281) (lf 1015928) (lf 35737416572945)) (node (lf 2089151) (lf 679987) (lf 2089151) (lf 2089151))) (node (node (lf 5704687637) (lf 16040714383) (lf 3309935) (lf 5704687637)) (node (lf 15503515783) (lf 1826911) (lf 139650862661696) (lf 15503515783)) (node (lf 33538661720085) (lf 1941739) (lf 33538661720085) (lf 33538661720085)) (node (lf 581699) (lf 69827176415294) (lf 581699) (lf 581699)))) (node (node (node (lf 1597575) (lf 127008023044231) (lf 3244301) (lf 1597575)) (node (lf 1270064576834265106) (lf 132506252353681) (lf 15033720928) (lf 1270064576834265106)) (node (lf 1925295) (lf 17114587351) (lf 16107044948) (lf 1925295)) (node (lf 35738221977645) (lf 132507192058031) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 4764917767) (lf 1925325) (lf 3326251) (lf 4764917767)) (node (lf 6510092321) (lf 51682885550102) (lf 15771959336) (lf 6510092321)) (node (lf 4228243495) (lf 495453140528414790) (lf 15435915366) (lf 4228243495)) (node (lf 140200686117051) (lf 141303419314353) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 1187857) (lf 6376005711) (lf 3211601) (lf 1187857)) (node (lf 11611218085) (lf 6241869909) (lf 1015860) (lf 11611218085)) (node (lf 106114751783057) (lf 16175145191) (lf 106114751783057) (lf 106114751783057)) (node (lf 35738289143856) (lf 8389615675) (lf 35738289143856) (lf 35738289143856))) (node (node (lf 5838659603) (lf 62127843434513) (lf 3219847) (lf 5838659603)) (node (lf 57727649128485) (lf 69825498701911) (lf 15033172035) (lf 57727649128485)) (node (lf 32988905898004) (lf 68727060930605) (lf 32988905898004) (lf 32988905898004)) (node (lf 1630403) (lf 140754602934462) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1089541) (lf 15638143185) (lf 3244315) (lf 1089541)) (node (lf 10403111055) (lf 6107619411) (lf 1335416) (lf 10403111055)) (node (lf 4094042157) (lf 53332622934096) (lf 123159664394326) (lf 4094042157)) (node (lf 8389140541) (lf 8855513644349823500462) (lf 8389140541) (lf 8389140541))) (node (node (lf 10134610055) (lf 1794243) (lf 3350935) (lf 10134610055)) (node (lf 303139) (lf 999917878962077846) (lf 139649252048936) (lf 303139)) (node (lf 16040452239) (lf 131407143297191) (lf 139653412798566) (lf 16040452239)) (node (lf 12953575599) (lf 9445818464107209818288) (lf 12953575599) (lf 12953575599))) (node (node (lf 3556941843) (lf 5302181903) (lf 3309923) (lf 3556941843)) (node (lf 56628003282983) (lf 6510321749) (lf 117660629778496) (lf 56628003282983)) (node (lf 106114751766673) (lf 16175145129) (lf 106114751766673) (lf 106114751766673)) (node (lf 106115288670369) (lf 68727664902236) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 14429642899) (lf 12396644407632502292496) (lf 105562780467216) (lf 14429642899)) (node (lf 468400752277356552) (lf 12913153249393756520526) (lf 1925187) (lf 468400752277356552)) (node (lf 104465954029718) (lf 132507057627309) (lf 104465954029718) (lf 104465954029718)) (node (lf 1613957) (lf 141304358904001) (lf 1613957) (lf 1613957))))) (node (node (node (node (lf 155653) (lf 12027664488512300269574) (lf 3187075) (lf 155653)) (node (lf 14429642887) (lf 15101206733) (lf 11275624488) (lf 14429642887)) (node (lf 8560118009301034123400) (lf 123710025162959) (lf 1597564) (lf 8560118009301034123400)) (node (lf 4094124083) (lf 69826572574799) (lf 4094124083) (lf 4094124083))) (node (node (lf 4630814725) (lf 1044953874766020744) (lf 3326245) (lf 4630814725)) (node (lf 1318945) (lf 46734747664404) (lf 11274838056) (lf 1318945)) (node (lf 7315365933) (lf 8302034753247350751392) (lf 14362312790) (lf 7315365933)) (node (lf 12685099180) (lf 62129856946257) (lf 12685099180) (lf 12685099180))) (node (node (lf 2751602697) (lf 7315529805) (lf 3342663) (lf 2751602697)) (node (lf 1368227) (lf 6376087635) (lf 14362001460) (lf 1368227)) (node (lf 35737416605737) (lf 66528037642343) (lf 1925244) (lf 35737416605737)) (node (lf 17114325179) (lf 1007667) (lf 17114325179) (lf 17114325179))) (node (node (lf 696341) (lf 14027448463) (lf 3211631) (lf 696341)) (node (lf 15503532199) (lf 8389369941) (lf 131954281152576) (lf 15503532199)) (node (lf 8855234388183685070992) (lf 909419) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9445602264933595480224) (lf 69826438225983) (lf 9445602264933595480224) (lf 9445602264933595480224)))) (node (node (node (lf 1335429) (lf 15503909063) (lf 3293443) (lf 1335429)) (node (lf 1476558856) (lf 16175079633) (lf 1597603) (lf 1476558856)) (node (lf 1925293) (lf 17114603743) (lf 15435874388) (lf 1925293)) (node (lf 68723839311931) (lf 110620845065368920025317422) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 1105927) (lf 12175328519692063703106) (lf 3195179) (lf 1105927)) (node (lf 6510092321) (lf 51682885648454) (lf 123156577386536) (lf 6510092321)) (node (lf 3288719399) (lf 13060772241828601151522) (lf 15772418144) (lf 3288719399)) (node (lf 1432179870104240174) (lf 508967238281003056) (lf 1432179870104240174) (lf 1432179870104240174))) (node (node (lf 756683911430455428) (lf 8707854109071898083468) (lf 3293515) (lf 756683911430455428)) (node (lf 10773096719422698307588) (lf 53332555817045) (lf 1925172) (lf 10773096719422698307588)) (node (lf 62126769446953) (lf 16175145191) (lf 17046683772) (lf 62126769446953)) (node (lf 1581121) (lf 67076786634802) (lf 1581121) (lf 1581121))) (node (node (lf 5704687637) (lf 1712209) (lf 3342703) (lf 5704687637)) (node (lf 8486285992611741450374) (lf 53332690034775) (lf 688195) (lf 8486285992611741450374)) (node (lf 32988906012708) (lf 1958123) (lf 32988906012708) (lf 32988906012708)) (node (lf 680003) (lf 69826371108926) (lf 680003) (lf 680003)))) (node (node (node (lf 1335443) (lf 14564253893) (lf 3162391) (lf 1335443)) (node (lf 14698373275) (lf 5839167571) (lf 15436374118) (lf 14698373275)) (node (lf 1925307) (lf 1843297) (lf 983124) (lf 1925307)) (node (lf 4362575925) (lf 140203907735759) (lf 4362575925) (lf 4362575925))) (node (node (lf 4765048839) (lf 1695939) (lf 3211583) (lf 4765048839)) (node (lf 12953329809) (lf 122060287959238) (lf 131952670539816) (lf 12953329809)) (node (lf 7449600047) (lf 495453140528414758) (lf 15772467302) (lf 7449600047)) (node (lf 12953575599) (lf 9445818464107210014928) (lf 12953575599) (lf 12953575599))) (node (node (lf 7674638256168252850312) (lf 7449747535) (lf 3293521) (lf 7674638256168252850312)) (node (lf 11342749829) (lf 8389369947) (lf 17046683700) (lf 11342749829)) (node (lf 132504104607919) (lf 132506789404841) (lf 132504104607919) (lf 132504104607919)) (node (lf 35738289143840) (lf 8523833435) (lf 35738289143840) (lf 35738289143840))) (node (node (lf 5838659591) (lf 62128917192781) (lf 10939924496) (lf 5838659591)) (node (lf 468400752277372964) (lf 69825498701903) (lf 15033983072) (lf 468400752277372964)) (node (lf 12752191654) (lf 13429734148749316948012) (lf 12752191654) (lf 12752191654)) (node (lf 1613893) (lf 1153061708313116862) (lf 1613893) (lf 1613893)))) (node (node (node (lf 2483101701) (lf 1044953874766020804) (lf 3178789) (lf 2483101701)) (node (lf 14966546575) (lf 5839151123) (lf 1335420) (lf 14966546575)) (node (lf 7315267629) (lf 53332622934048) (lf 126458199326806) (lf 7315267629)) (node (lf 4094074925) (lf 9372026984762365821102) (lf 4094074925) (lf 4094074925))) (node (node (lf 11208417415) (lf 1925339) (lf 3178821) (lf 11208417415)) (node (lf 319523) (lf 122060220711062) (lf 12885426228) (lf 319523)) (node (lf 1450033) (lf 130857454854342) (lf 16107044971) (lf 1450033)) (node (lf 140200686117039) (lf 9445818464106941382832) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 5704425491) (lf 7449862223) (lf 3342691) (lf 5704425491)) (node (lf 56627600613383) (lf 68725987057741) (lf 123158187999296) (lf 56627600613383)) (node (lf 132504104607917) (lf 1908905) (lf 132504104607917) (lf 132504104607917)) (node (lf 141300197695665) (lf 68727664902204) (lf 141300197695665) (lf 141300197695665))) (node (node (lf 14429642899) (lf 12396716465226540220432) (lf 13087408144) (lf 14429642899)) (node (lf 97318121824421) (lf 12913288357932669026382) (lf 16107044931) (lf 97318121824421)) (node (lf 12752044182) (lf 1957999) (lf 12752044182) (lf 12752044182)) (node (lf 1630279) (lf 141304358772929) (lf 1630279) (lf 1630279))))) (node (node (node (node (lf 548869) (lf 12027736546106338197510) (lf 3227907) (lf 548869)) (node (lf 2214780949) (lf 16174948557) (lf 426019) (lf 2214780949)) (node (lf 8560118009301034107016) (lf 140202833862871) (lf 17047249022) (lf 8560118009301034107016)) (node (lf 12685107355) (lf 69826572574767) (lf 12685107355) (lf 12685107355))) (node (node (lf 11074084997) (lf 647245) (lf 3227943) (lf 11074084997)) (node (lf 270353) (lf 50583239688212) (lf 13087604776) (lf 270353)) (node (lf 15906250925) (lf 9445746397716005126304) (lf 139652339056726) (lf 15906250925)) (node (lf 1564735) (lf 62129856946225) (lf 1564735) (lf 1564735))) (node (node (lf 9731907717) (lf 6241755205) (lf 3162443) (lf 9731907717)) (node (lf 1351717) (lf 14967087323) (lf 15033172020) (lf 1351717)) (node (lf 62125695672361) (lf 62129454243881) (lf 17047576702) (lf 62125695672361)) (node (lf 1564847) (lf 811091) (lf 1564847) (lf 1564847))) (node (node (lf 3556941829) (lf 16040714439) (lf 3244399) (lf 3556941829)) (node (lf 127004935774343) (lf 8389369933) (lf 12885884992) (lf 127004935774343)) (node (lf 3959857203) (lf 876643) (lf 3959857203) (lf 3959857203)) (node (lf 9445602264933327044768) (lf 69827176546398) (lf 9445602264933327044768) (lf 9445602264933327044768)))) (node (node (node (lf 1597573) (lf 14430036103) (lf 3326211) (lf 1597573)) (node (lf 2147663880) (lf 15101206673) (lf 1335380) (lf 2147663880)) (node (lf 1433763) (lf 140202699612375) (lf 876628) (lf 1433763)) (node (lf 68723570860085) (lf 140203907735783) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 1543577607) (lf 1695949) (lf 3244331) (lf 1543577607)) (node (lf 4362346513) (lf 51682885648406) (lf 126455112319016) (lf 4362346513)) (node (lf 4228259887) (lf 129757942939812) (lf 15033401440) (lf 4228259887)) (node (lf 12953575611) (lf 508967238012370992) (lf 12953575611) (lf 12953575611))) (node (node (lf 9887797121270329483268) (lf 1695823) (lf 3342667) (lf 9887797121270329483268)) (node (lf 10773132750418740527108) (lf 68725987057755) (lf 16107044916) (lf 10773132750418740527108)) (node (lf 62125695639569) (lf 1908967) (lf 62125695639569) (lf 62125695639569)) (node (lf 35738356260897) (lf 8523849851) (lf 35738356260897) (lf 35738356260897))) (node (node (lf 46732801122309) (lf 62128917192783) (lf 3252619) (lf 46732801122309)) (node (lf 1384489) (lf 69825498701915) (lf 1597524) (lf 1384489)) (node (lf 32988906012692) (lf 1941613) (lf 32988906012692) (lf 32988906012692)) (node (lf 811075) (lf 140754603065566) (lf 811075) (lf 811075)))) (node (node (node (lf 1597587) (lf 14564335815) (lf 3277079) (lf 1597587)) (node (lf 6241624097) (lf 6107603027) (lf 1925283) (lf 6241624097)) (node (lf 1053944579064430754) (lf 53332690051153) (lf 1015892) (lf 1053944579064430754)) (node (lf 68723839311925) (lf 140203773452495) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 11208302727) (lf 1794255) (lf 3309887) (lf 11208302727)) (node (lf 15101075617) (lf 122060287959190) (lf 11275272232) (lf 15101075617)) (node (lf 16040452263) (lf 495453140528185382) (lf 131956831289446) (lf 16040452263)) (node (lf 1581247) (lf 9445818464107210014896) (lf 1581247) (lf 1581247))) (node (node (lf 5570224147) (lf 6375989319) (lf 3211615) (lf 5570224147)) (node (lf 774711505958748292) (lf 53332555767885) (lf 13087801408) (lf 774711505958748292)) (node (lf 106114751766697) (lf 15638257833) (lf 106114751766697) (lf 106114751766697)) (node (lf 35738289045536) (lf 8523833403) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 1252047976952643590) (lf 53331750395921) (lf 92368640737296) (lf 1252047976952643590)) (node (lf 468396903785332744) (lf 69825364451415) (lf 15436636262) (lf 468396903785332744)) (node (lf 12752191638) (lf 16175177933) (lf 12752191638) (lf 12752191638)) (node (lf 1459208065340948484) (lf 140203706269886) (lf 1459208065340948484) (lf 1459208065340948484)))) (node (node (node (lf 4630585349) (lf 972891882010476680) (lf 3195173) (lf 4630585349)) (node (lf 999903581619568790) (lf 51132995510293) (lf 17046986878) (lf 999903581619568790)) (node (lf 4094009381) (lf 53332622835744) (lf 14362173526) (lf 4094009381)) (node (lf 68723570810925) (lf 9372022478413690945710) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 1122313) (lf 1053962173398220994) (lf 3293509) (lf 1122313)) (node (lf 417827) (lf 15101272279) (lf 548916) (lf 417827)) (node (lf 35737416622121) (lf 130857454854310) (lf 16108052592) (lf 35737416622121)) (node (lf 17114341567) (lf 9445818463007429755056) (lf 17114341567) (lf 17114341567))) (node (node (lf 46732801122323) (lf 7449731087) (lf 3178861) (lf 46732801122323)) (node (lf 10846892702916925472774) (lf 8389402717) (lf 126456722931776) (lf 10846892702916925472774)) (node (lf 106114751733905) (lf 16175145129) (lf 106114751733905) (lf 106114751733905)) (node (lf 7121298999747529801888) (lf 68727664771132) (lf 7121298999747529801888) (lf 7121298999747529801888))) (node (node (lf 1237127) (lf 15101206735) (lf 123154966773776) (lf 1237127)) (node (lf 101716168319113) (lf 123710025195735) (lf 16107724912) (lf 101716168319113)) (node (lf 12953526441) (lf 69826572574823) (lf 12953526441) (lf 12953526441)) (node (lf 56630687948871) (lf 141303419248833) (lf 56630687948871) (lf 56630687948871))))) (node (node (node (node (lf 9518817198302440767492) (lf 14430101703) (lf 3252619) (lf 9518817198302440767492)) (node (lf 2214764553) (lf 14027432081) (lf 1335348) (lf 2214764553)) (node (lf 10994736881380318609442) (lf 15101321431) (lf 14362001492) (lf 10994736881380318609442)) (node (lf 1548349) (lf 69826438291535) (lf 1548349) (lf 1548349))) (node (node (lf 13221568645) (lf 745549) (lf 3326247) (lf 13221568645)) (node (lf 532513) (lf 1761367) (lf 11274977320) (lf 532513)) (node (lf 11611185293) (lf 9445746397715736690848) (lf 126458870415456) (lf 11611185293)) (node (lf 69823350956091) (lf 62129722499121) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 11342520453) (lf 7315497029) (lf 3195211) (lf 11342520453)) (node (lf 29140078370853) (lf 122060556427418) (lf 15435874356) (lf 29140078370853)) (node (lf 62126769446957) (lf 66527500754985) (lf 16107143280) (lf 62126769446957)) (node (lf 17114325167) (lf 811059) (lf 17114325167) (lf 17114325167))) (node (node (lf 5704425477) (lf 16040845519) (lf 3285391) (lf 5704425477)) (node (lf 15503581351) (lf 14832845004) (lf 12885917760) (lf 15503581351)) (node (lf 3557187603) (lf 1007723) (lf 3557187603) (lf 3557187603)) (node (lf 565315) (lf 69827176546366) (lf 565315) (lf 565315)))) (node (node (node (lf 1335431) (lf 15503777927) (lf 3350935) (lf 1335431)) (node (lf 2147647496) (lf 16174948497) (lf 14362632278) (lf 2147647496)) (node (lf 1532079) (lf 14967070935) (lf 1925204) (lf 1532079)) (node (lf 8389107771) (lf 132507192058063) (lf 8389107771) (lf 8389107771))) (node (node (lf 4764803079) (lf 1679555) (lf 3309867) (lf 4764803079)) (node (lf 6509830161) (lf 47834259308566) (lf 11275165736) (lf 6509830161)) (node (lf 7449485359) (lf 1892455) (lf 139653010145376) (lf 7449485359)) (node (lf 12953575611) (lf 508966138500743216) (lf 12953575611) (lf 12953575611))) (node (node (lf 927837190414786694) (lf 5436465223) (lf 3178833) (lf 927837190414786694)) (node (lf 95119098552453) (lf 68725718605909) (lf 983092) (lf 95119098552453)) (node (lf 106114751783081) (lf 15638257833) (lf 106114751783081) (lf 106114751783081)) (node (lf 35738221944865) (lf 8389615707) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 1237015) (lf 53331750412305) (lf 3187075) (lf 1237015)) (node (lf 26940786663461) (lf 53332690001999) (lf 14362894422) (lf 26940786663461)) (node (lf 29140413874196) (lf 68727060930637) (lf 29140413874196) (lf 29140413874196)) (node (lf 1614019) (lf 140754603065534) (lf 1614019) (lf 1614019)))) (node (node (node (lf 873787397950718084) (lf 15638077639) (lf 3326231) (lf 873787397950718084)) (node (lf 270233571573268492) (lf 5704933395) (lf 16107462768) (lf 270233571573268492)) (node (lf 3288703013) (lf 53332690051105) (lf 17046683732) (lf 3288703013)) (node (lf 68723839311917) (lf 9372026984762366017742) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 13355786375) (lf 1925327) (lf 3326271) (lf 13355786375)) (node (lf 123708011454609) (lf 118761685827734) (lf 11275305000) (lf 123708011454609)) (node (lf 16040583343) (lf 131407277777063) (lf 15436054630) (lf 16040583343)) (node (lf 17114341567) (lf 8892402629997261095088) (lf 17114341567) (lf 17114341567))) (node (node (lf 172051) (lf 7449731143) (lf 3318163) (lf 172051)) (node (lf 1368103) (lf 68725987057749) (lf 12885590080) (lf 1368103)) (node (lf 132503030833321) (lf 1974505) (lf 132503030833321) (lf 132503030833321)) (node (lf 35738154827808) (lf 68726792364093) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 1237139) (lf 62128917192721) (lf 9664102416) (lf 1237139)) (node (lf 468400752277372936) (lf 69825364418639) (lf 876611) (lf 468400752277372936)) (node (lf 12349390998) (lf 16175177901) (lf 12349390998) (lf 12349390998)) (node (lf 1679557) (lf 141304358904033) (lf 1679557) (lf 1679557)))) (node (node (node (lf 2483200005) (lf 1044949476048404616) (lf 3227941) (lf 2483200005)) (node (lf 999903581619568782) (lf 50583239802948) (lf 11274715176) (lf 999903581619568782)) (node (lf 3020201997) (lf 53332488618016) (lf 15772336214) (lf 3020201997)) (node (lf 8389107765) (lf 1974385) (lf 8389107765) (lf 8389107765))) (node (node (lf 2751537159) (lf 5436448837) (lf 3211591) (lf 2751537159)) (node (lf 811043) (lf 15034163414) (lf 1597492) (lf 811043)) (node (lf 62125695688745) (lf 127558852591782) (lf 1925240) (lf 62125695688745)) (node (lf 1564859) (lf 1007715) (lf 1564859) (lf 1564859))) (node (node (lf 172037) (lf 4058707078566841466894) (lf 3309933) (lf 172037)) (node (lf 10847144907794593103878) (lf 68725718556749) (lf 12885778496) (lf 10847144907794593103878)) (node (lf 132504104607913) (lf 1925227) (lf 132504104607913) (lf 132504104607913)) (node (lf 9445602264933595545776) (lf 68726725247036) (lf 9445602264933595545776) (lf 9445602264933595545776))) (node (node (lf 14429642887) (lf 16174948559) (lf 15771762704) (lf 14429642887)) (node (lf 8560118009301034123428) (lf 140202833862875) (lf 1597560) (lf 8560118009301034123428)) (node (lf 12886417576) (lf 62129856897103) (lf 12886417576) (lf 12886417576)) (node (lf 56630151012359) (lf 141304291786976) (lf 56630151012359) (lf 56630151012359))))))
set_option maxRecDepth 65536 in
private def p2561011 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa22a6c0690111 0xa4c156454f879a 0xf641e0829e8aa3 0x6c40dd81148aa7) (w 0x1556034816c8363 0xae22abc2930541 0x139a2acc303040e 0x1576296855b816a)) (q (w 0x6be0d781b90229 0xeb20dcc471088d 0x7240ba455f8686 0x158e1ad84a08ac3) (w 0x82c2b2c0e3067d 0x15a6105833e8acf 0xf922b5c56109d1 0x15be155856d8782))) (q (q (w 0x4522b8c20d0571 0x115c225415582aa 0x15ce083822b085e 0x96612c825d0add) (w 0x976083840f0861 0x105a218c1bd0141 0x13fc00b4417881e 0x3840bc44998932)) (q (w 0x7060e0811481c3 0xfa227fc2930545 0xf24151456f87a6 0x10be21781068aeb) (w 0x10c22bbc0e302ed 0xf72218c0b50616 0xf722bcc2dd033e 0xf0c1ee457b879a)))) (q (q (q (w 0x15fe17882aa8afb 0xe2c11581b908c5 0x16060c981d688c7 0x10b42c1c46d0809) (w 0x160c2244585800e 0xf6a2c1c22b000e 0xb7418f458786da 0x162e0c383da8b13)) (q (w 0x10322c6c2930afd 0x10ec0fa440d881e 0x8ac222840f8806 0x163e1e683d88877) (w 0xb642c8c06b0541 0x16560a581d68b27 0xa8403483c902dd 0x16660ca83dc8b2f))) (q (q (w 0x166e0ca80b103a5 0x1a2cec37107b5 0xcb2202c407080a 0x7cc1524407818a) (w 0x168603185568b3f 0xf622d1c06f0111 0x11741b945a5848e 0x169e11584450806)) (q (w 0x41a2d4c1a507cd 0x2bc18f45858b0a 0x165e03485968b57 0x1a42d6c3c302d9) (w 0x127c2ccc599032a 0xb5c18f45af8942 0x10b621681068b63 0x16ce15083c107b1))))) (q (q (q (q (w 0xf72224c4490455 0x16de14f85b58782 0xa922dcc57502dd 0x5ba2ddc2d900c6) (w 0x10c04745bd80d2 0x17061e183e88b7f 0x100e2018401000d 0x10022e1c2d90541)) (q (w 0xc6a200c007081e 0x6dc1f7440f85b2 0x171e03485568b8b 0xba418d45c985ae) (w 0x173616b831a8b97 0x6aa2e7c0630541 0xa4c15744338866 0x174e032808e8ba3))) (q (q (w 0xf622eac0b103ad 0x6542c345d785ba 0x17662be816c8b0f 0x176e030819f02d9) (w 0xf6a2bcc3cd0af1 0x11522eec371033a 0xc7a0dcc22b0372 0x3140b845df84ee)) (q (w 0x178e18383228bc3 0x17960cc80a703ad 0x179e0cf82e307b9 0x1ac2f4c2e30aad) (w 0xabc1e283308bd7 0x17be03185e88bdb 0xf922f8c2e30541 0xbf415945f386fa)))) (q (q (q (w 0xade03d82b68beb 0xcde1dc83370779 0x6dc2fbc30507e1 0x17ee18583f08bf3) (w 0xe6a2b5c06f0ad5 0xe242b9426584ca 0xf341f245fd870e 0x180618383268bff)) (q (w 0x5ca301c06f02e9 0xb8c2bd460581ce 0x18260db81728c0f 0x17e2305c37b0675) (w 0xdc19f45f987f6 0x18361be85fe806f 0xef2206c40d000d 0x71c0e0460f86ae))) (q (q (w 0x71e0fd82aa8383 0x5e2308c20f0445 0xeaa309c0d7034a 0x7ec305461586fa) (w 0x185e03585f08c17 0x43e084810f0345 0xfc230cc3cd07cd 0x151a0e1c1150386)) (q (w 0xdac1ce461b8be2 0xe5e1b58396873b 0x15621ccc36b0731 0x30c0754559857a) (w 0xe6e1b5839a81d7 0x99206ac0c101a9 0xd841b9426586d6 0x37605d80dc86e7)))))) (q (q (q (q (q (w 0x7d205dc0bb01bd 0x7a410140df83ce 0x80e0f4820483eb 0xcaa102c3630715) (w 0x2e4065432b86ca 0x33605c80cc8197 0x17f212cc2f704b1 0x102c003438b86c6)) (q (w 0x1e20480068817 0x41a204c429020d 0x111411541078856 0x10ae223822a8853) (w 0x8aa222c44b0455 0x116c195422b889a 0xcae22c832a888f 0x1022209c46f0825))) (q (q (w 0x11bc214440988de 0x1076238841c8853 0x10aa083c471020d 0x11b420f442b88e2) (w 0x10962368424883f 0x1a220c46d0881 0x115c21e400788ce 0x112e22b8452887b)) (q (w 0x1112205c4570815 0x10e421b444588ae 0x108e21c8422886f 0x5a213c439084d) (w 0x7bc00b42338466 0x7c60f8801683df 0x5a117c22f002d 0x129400b42398472)))) (q (q (q (w 0x113627680168873 0x5a229c4d5002d 0x141400b44578a06 0x116e27e801688b3) (w 0x5a233c4ef002d 0x13cc00b446d89ea 0x11c625f801688df 0x8f200bc47b002d)) (q (w 0x122c11e4015802a 0x36006823c88f7 0x11ea008c0110479 0x2fc223423d892a) (w 0x2fe05f832a888f 0x1132195c4830871 0x12242294439891a 0x114e24d8456889b))) (q (q (w 0x116a22bc49d08b1 0x123c2334459892e 0x119e249846c88b7 0x11c2236c49108dd) (w 0x11cc00b446f890e 0x59c0b28584802f 0x5c40b680c908e3 0xdd414483b288e7)) (q (w 0x11ee0e081748513 0x1226266837d098d 0xe34245c0e30679 0xa542c1449586b2) (w 0x15d40b644a5852e 0x1356176856e897f 0x13b613682730455 0x105202fc05f011d))))) (q (q (q (q (w 0x168a003c075000e 0xbb418d44158146 0x4422b44ef8596 0xa82279c545001a) (w 0xf540d544f58592 0xdf419844fd886e 0x1416139831e8a07 0x78a2b7c07f0ae1)) (q (w 0xd9c1ec4571834a 0x16161e883dc8aeb 0x4bc1f3418f831e 0x4bc1f545a3825a) (w 0x10a4227412f825a 0x15d22fec27b089f 0x4641ef457586c2 0x16160c585848c3b))) (q (q (w 0x187e0208067011d 0x188612a825b0661 0x15e22480570809 0x188e1b3836307c9) (w 0x151c27383f90a95 0x189e105833a8c4b 0xf92314c38d06a2 0x18ae179831d04a6)) (q (w 0x1872316c1a703a5 0x2040bd461d8236 0x16a61bd85a88c5f 0x154a318c01503e1) (w 0x8122a9c23f0486 0xe3419e446b88d6 0x18b231ac3510c67 0x50c217418b8316)))) (q (q (q (w 0x6a40ea462d827a 0xe44073833c8c6f 0x34008845a81cf 0xa7a1c8c51f002a) (w 0x6c41f84639852a 0xb7418d41b187f2 0xbcc17684448c77 0xbcc17684488c7b)) (q (w 0x151400a84f28c7f 0x9d613a831e89e7 0x836103820d0c61 0x14f400a801108b1) (w 0x88c013821a8c63 0x4de09b8398804f 0xc72320c31107e9 0xcc0fa46218c42))) (q (q (w 0x37c21e845e8c87 0x93c198464586e6 0xf6a310c62104a6 0x11741b94647832a) (w 0x192e055840e8c93 0xef201ac035006d 0xdf41f5403786ea 0x193e01d80ea8c9b)) (q (w 0xfc212cc25904bd 0xa2c1de425f8382 0x65c30e81d68ca3 0xb0416182a08ca7) (w 0x7ac03482a28587 0x18c151465583ce 0x22232bc1e703d6 0x82419d465980c2))))))) (q (q (q (q (q (q (w 0xfb21cac3950413 0x7a42bf465b871a 0xc241f9465d83d6 0x64c0b643098726) (w 0xc2c1f9465f80d6 0x198e20f80ca8cc3 0xc9a32bc65709d5 0x195427542818502)) (q (w 0x13c632e84f08ccb 0x4de1f6813707e1 0x39610780e5067d 0x83e0cc80a703a5) (w 0xc92333c37d0c31 0xc0416346698616 0xc060cb859c858f 0xeea2cec0cd01f1))) (q (q (w 0x64c0e9427f84fe 0x19b60e4817a8cd7 0x19be174826b0649 0x140e0f681e90a05) (w 0x3521f6c30507d9 0x18c27f4127824e 0x3400a84388ce3 0x552339c50f0022)) (q (w 0xb5c2db4155829e 0x14f400686308ceb 0x11c6238816c8c63 0xe622b2c34f0ac9) (w 0x22209cc13904d2 0x7cc1964269814e 0x19de164857a8733 0xba433cc0810575)))) (q (q (q (w 0x15b62b682ac8cf7 0x19f61e682f107c9 0x5ba33fc0a5011d 0xe4c13f468180c2) (w 0x416069810484ff 0x1a021c9c2d50a09 0x2e624280b9017a 0x18ac12783c10afd)) (q (w 0x2fe0f680be817b 0x159a0f6c1ed088d 0x2a42074447869e 0x121616f8552881f) (w 0x141616582d50455 0xc92200c0b90801 0x1c415645538516 0x1c40fe85828acf))) (q (q (w 0x15fe05c85510556 0xbee215845505f5 0x100411582cf053d 0xa7a2c1c0b9081a) (w 0x5a340c2df0b4a 0x11fc008800d002a 0x6d40be8178802f 0x1a160de85fa8d07)) (q (w 0x17d2343c19707b9 0xbd41f246898416 0x110c101468b87a6 0xc8e27a83228d1b) (w 0x2e417a82f70ae5 0x15560b2855489eb 0x1a3e18e82410635 0x11ca1c5c0b90715))))) (q (q (q (q (w 0x2e420144738172 0x129605c84a48807 0x1012206c0b90819 0x2e420544058172) (w 0x10be05c842e8817 0x10b212ec0b904b9 0x2e4204442d8172 0x41e05c81068813)) (q (w 0x15ca003c0b9000d 0x2e431645738172 0x15e05c80568c5b 0x189a05cc0b908e1) (w 0xd3c19e4471869a 0x102c210469181c6 0x109406e46938196 0x442364695885a))) (q (q (w 0x11b62958015001a 0x16d234bc0ab0c75 0x1a6616b82a502d2 0x1a4a34dc07b0569) (w 0x7e0b5816d003e 0xf0c1e6816d09a5 0xbac224469387ba 0x1ac2ec469d85de)) (q (w 0x57c258469f85c6 0xa2c1d946a18a7a 0xa82351c36906d6 0xb5c2a146a585ae) (w 0x1aa6178854e8d4f 0xcec07d82130659 0x3ee1b4836b067a 0x14f41d982150675)))) (q (q (q (w 0xd0407d84b10692 0x3ca07dc36906d6 0xcec06b8213080e 0x84e1b4836b067a) (w 0x85622484410405 0x101e1a183470d41 0x16aa2efc0af0bbd 0x1a8c135846d05ae)) (q (w 0x8c41b583570766 0x16ae1b4823b046e 0xcb2350c0d702e5 0x3cc06281690b3e) (w 0x151416b857b0d42 0xfe41d881db08da 0x143c2a185ab07fa 0x5c29f84070996))) (q (q (w 0x8dc118813b02c2 0x12c40da83690476 0xb5c34c829e8763 0xa840b483dc880f) (w 0x101c21d8295079e 0xba418c827304da 0x11b41ff82d707ea 0x1144161842a82d3)) (q (w 0xf142c1827900ba 0xf941b78251005e 0xf341d683350666 0xfec2a2837d0c2a) (w 0x8c41b581690626 0x13e41af823b046e 0x3dc06485430a7a 0x1a84265850f01e6)))))) (q (q (q (q (q (w 0x14f41a281b50276 0xec40b180510962 0x1460ed81110216 0x78202ec44f04f1) (w 0x5a62bd81870166 0x5a413cc3ef0a89 0x150c287836b05ae 0x101e1b5866082d3)) (q (w 0xb9e11d823105cd 0xf341d6866f07c9 0xb9c203854506fa 0x5a429580b70a86) (w 0x8421d4169868a 0xa4c2ab868b053e 0x113e1be84f906be 0xb2422782bd0721))) (q (q (w 0xba41288327064a 0xeb41f2836f04d6 0x15141be83cd0c2a 0x8ec11b8231080e) (w 0x143c258853d068a 0xcd401f81f4880f 0x15cc22080d901ee 0x60413682ed0c7e)) (q (w 0xeb41f2836f06e2 0x199c30a857b0cfa 0x13e41af837d079a 0x11b43538279068a) (w 0x5a40ec8543080e 0x8c41b5813b0a1e 0x58c0da823b046e 0xec429e81110216)))) (q (q (q (w 0xfba028c0510962 0xdc42b940d986d6 0x5cc327817482d3 0xc7417483f483b3) (w 0xfec2368277015e 0x8dc0ae801701b2 0x57c29e82310476 0x3661b581b500a2)) (q (w 0x14ac05a82e70649 0x157c174826b04ee 0x14fc1e6837d0be6 0x57c29e80d90a8a) (w 0x8ec11b815d002e 0x150c09d80510462 0xb9e1a1853e84f3 0xf5c21d802302e1))) (q (q (w 0x115417c855709fe 0x132c03482c30856 0x157c1b782710a1e 0xffc18985f30c2a) (w 0x13e41af82e70a7e 0x151429e83cd06fa 0x5c06c854304f2 0x4ec028815d02be)) (q (w 0x5e11d82370462 0xba415582930a1d 0x58c14680b7064e 0xcf419d80e303f6) (w 0x147c088810b0d46 0x5c299836b0c4e 0x7ec2c6850e80a3 0x6d41f785450676))))) (q (q (q (q (w 0x14cc1b586270a3e 0x8ec028846d002e 0xe62028c231046e 0x84c25840d9818a) (w 0xdac09d833d01c6 0x14fc00b853301f6 0xd34299405180a2 0x14602880fb802e)) (q (w 0x172088c40d0d19 0x13e41af82cf05ae 0x143c30185d082c7 0xcec0fd86270a3e) (w 0x6d402881db06d6 0x5e00b853301f6 0xf2a028c36b0915 0xdac34840fb8536))) (q (q (w 0x143c34f85428427 0x5e00b84e10326 0x8c61b5830507e9 0xfb200bc0170995) (w 0x2c40ea423786d6 0x9c60fc821e8477 0x69413cc06f02f5 0xd161fb83b285cf)) (q (w 0x17ea1ccc30b07e9 0x3140b543b18392 0xe061c085728767 0x132a1f6c3cd07b5) (w 0x179c26544078af2 0x114617485fe889f 0x1712245c1810ae5 0xd5c1da458d86d6)))) (q (q (q (w 0xfe41b4836b002e 0xbc415c851e8b3f 0x23418e806f05d2 0x12c423f8043015e) (w 0xd7410b8219051e 0xdac1dc826b076a 0x1514295801706d2 0xa2c29e84e10b3e)) (q (w 0x5c1b4836b0772 0xb5c28742178a7a 0xa3c23f80af063e 0xdac00b83b704d6) (w 0x150c1fe852b06d2 0xa8210cc53d09c2 0x5940b542b9894a 0xbcc1c383e482d7))) (q (q (w 0x85c1ab82188773 0x102422e42178a7a 0xede1ab83b68433 0xeda2cfc0b10b11) (w 0xda41b5859f04d6 0xeda2cfc53d002e 0xdac2cf852b0516 0x85c29e801706d2)) (q (w 0xaf42f142178a86 0x52c2f2854286d3 0x14f610b84b1076f 0x167e2b981810c31) (w 0xf5c2b982950b9d 0x143c30385ab8302 0xd7c1d7837106de 0xe0c1c2854f09f2)))))))) (q (q (q (q (q (q (q (w 0x14fc1a483cd07ca 0x10c0b145c5842e 0xb3c2b9811d01f2 0x58e12084f906be) (w 0xf641ed81810a1e 0xe141c185c50746 0x150c1e6854f07ca 0x12c410b853f0692)) (q (w 0x15cc0c685548b8b 0x143c26580690586 0xdc41b783850706 0x13e41af83af075a) (w 0x178e29f82170692 0x16722f3c6070a85 0x106c010808700d2 0x15cc20486390586))) (q (q (w 0xae22cec4f906be 0x3dc020803f010e 0xdc41eb859d0262 0xd7c1f181810756) (w 0x14fc10b834909f2 0xf2c14982f88573 0x10ac0c180bf08aa 0xf641608163088a)) (q (w 0xae430c83850746 0x13e41af84850bce 0x150c2f18251079a 0x143c10b853f0692) (w 0x179a05fc4b10b8a 0x143c12885430572 0x17cc2af866706de 0xf3405f837d0c2a)))) (q (q (q (w 0x85c29f83490a86 0xb7c24540bf8962 0xe941ec83db059e 0xd7c2a783e50706) (w 0xb0a0c1c3cd09f2 0x60415cc57300c6 0xf621d5c4f906be 0xeac30c83a5012a)) (q (w 0x5140c183cd0c0e 0x10ae10b8543027e 0xdac17b84710a3d 0xdbc16f83d88917) (w 0x60c245842b0abf 0x51409f8543079a 0x10ae2878533042e 0x150c1d5c3ab0c0d))) (q (q (w 0x167610b8145027e 0xf1c07785bd0995 0x167412a8331066a 0xf342f9866706fa) (w 0x85c29f83490a86 0x10ce083843281df 0xea41b780ef0a1d 0xd242a1842b06fa)) (q (w 0x85c25880bf0a7e 0xf6404a83da81df 0xf3405f80ef074e 0x179a05fc2170a86) (w 0x13e41af83710b56 0xf941c183850a9e 0x3be10b8543079a 0xf6c1d7818102c5))))) (q (q (q (q (w 0x14fc10b834907b2 0x58c1b780ee82c7 0x153c1f283850706 0x3be10b8543079a) (w 0x179c1eb818f0571 0xebc1d68371070a 0xd242a184f906be 0x58e077853f042e)) (q (w 0xae627c835f0571 0x160c26580590541 0x4c407b803f094a 0x179c1eb81810572) (w 0xd7c1b883a30c32 0x85c1a4854309f2 0xb8c1ec42b98a7e 0xf340b182b9074f))) (q (q (w 0x58e077861f0a86 0xae612883830759 0x3bc15c855f02c5 0x14fc1a48543079a) (w 0x12c405f850f042e 0x58e02d840081df 0x36c1648323053e 0xa341b482bd078a)) (q (w 0x147c2998331066a 0xeac17b82550916 0x13e41d2836f0c32 0xba40a6847f016e) (w 0x150c0a2813f0306 0x85c29f834909c2 0x150c1e6861f074e 0x2fc077850f0a56)))) (q (q (q (w 0x13b205fc4b10a7a 0x69c0d4831f04ba 0x75427781230d4e 0x13e41af80b103ae) (w 0x19c21d40db842e 0xf041e9829f0542 0x9cc13683a307ca 0x85c27c835f0632)) (q (w 0x51609880f681df 0x11fc30c80b30ae1 0x13842f182770746 0xf841ff801701b6) (w 0x15ec0c3839f0626 0x36e10b82d701de 0x36c09f83a50b3d 0x15ec07782ed05e6))) (q (q (w 0xdc427c835f05ae 0x175c287821706de 0x12c405f8543079a 0xdac0e48398817f) (w 0xfec2c640db8a8a 0x6941b5839881df 0xedc270414d8a8a 0x2fc2a284b101de)) (q (w 0xfd20c1c2170a56 0x2fc2a2836b034a 0x2142ab41d585d2 0x190428f426d8aa2) (w 0xdac16b85cd04da 0x9de054818284e7 0xc6c18e82cd09d9 0x1c4039840c851b)))))) (q (q (q (q (q (w 0x150c13b863a8573 0x7560ea82778306 0xc8e1b581bd07e9 0x8ec270837185d2) (w 0x2fc2a2827703aa 0x6341ed41838306 0xdc42a241d587a2 0x60c0a5827709c2)) (q (w 0x2fe10b84b1017e 0x14ca0c1c6910a65 0x1461a0834300a2 0x8ee05f82170a7e) (w 0xcca13bc6030111 0x15b41df80730d2a 0x69c0c1837d0be6 0x3b410b835f06d6))) (q (q (w 0x6a4180823b017e 0x150c0a68217079a 0x153c06d414d8a56 0x150c295814d01b7) (w 0x18340778544829b 0x14ac05f82130a66 0x53427082170a86 0xdac2f9818281df)) (q (w 0x15141e68217017e 0x147c29581a50462 0x14aa077c54301de 0x36e077854301b6) (w 0x8dc1fd820f09c1 0x53610980be81df 0x13b41d6811b0751 0xcc34a80dd084e)))) (q (q (q (w 0xf5419983310262 0x17cc1be83bf07a6 0x13e41af814d0a66 0x36c11d80bf01da) (w 0x9cc28740dd842e 0x150c0d280dd0a8a 0x6dc27040dd81b6 0x143c2e682730162)) (q (w 0x150c06e854f0a8a 0x9241d440db81b6 0x75c0a384f50482 0xf8c0d481a7014e) (w 0x36c10b84f906be 0x5f40da81e481bb 0x6d40d181dc829b 0x44c085817d0307))) (q (q (w 0x138405180bf002e 0x9041d441a3814e 0x15ea0eec36f07b2 0x151206ec54301ba) (w 0x69406e820f87ea 0xba41b5819503a6 0x132c2a1851f01b6 0x2d40c140dd8346)) (q (w 0x42c06e84e102fa 0x14ac05f80170226 0x150c1e6844e802f 0x69407740dd8a1e) (w 0x5c06e85450462 0x150a00bc5430a56 0xdac0d2820f0af2 0x132c00b80db05d2))))) (q (q (q (q (w 0x5c203854281bb 0x3bc191854481df 0x132c06e859b09c2 0x150c06d82e9002e) (w 0x14fc10b80bf00a2 0x1461498680802f 0xdf42f983bf0665 0x36e16d8274817f)) (q (w 0xcca06ec6630859 0x872077c1310266 0xf242c9410b84d6 0x1cc04541138cbe) (w 0xcc07b4183807e 0x96c12883ac8067 0x103410082ae8347 0x95c2ff420f8572))) (q (q (w 0x85e17b82ab0427 0x88410f828b057d 0x8c6053808e843b 0x3d407c812b0175) (w 0x22415c85048177 0xa4c150831705de 0x8ee0388400846f 0xaac120c1e900e6)) (q (w 0x79c2004273848a 0x14ea180c07104eb 0x8fc18f43238752 0x74200435f853e) (w 0x10ea118c23106d7 0xabc0458255003a 0xc5c00e808e86e3 0xa4c15182a1046e)))) (q (q (q (w 0x15441618370846f 0xa4c15082a3048a 0xa8c1398550862f 0x5c2139c2930542) (w 0x18c1394095812a 0xe6604a84d084e7 0xe621d3c1b502f5 0xa8415180230bd2)) (q (w 0xa4c13980670c3e 0x1324180837084e7 0xf2a180c1e70306 0xdac1b3836502ce) (w 0x8ea1b2c08b062e 0xc041b281e70306 0x9140f382c30306 0x9cc14982a10546))) (q (q (w 0x17a4268423b80c6 0x13d2180c23b00ce 0xe9c0bf856b09be 0x5c40b281cf0232) (w 0x35c09583010b7a 0x8c03780f501f2 0xa84151808b048a 0x1403380410c3e)) (q (w 0x1614982730476 0x25207ac2450481 0xdac04780f50046 0x1544155807100e6) (w 0xa8415182450946 0x14149849f00d2 0x7405385d281eb 0x12e417b822b0572))))))) (q (q (q (q (q (q (w 0x5fc18b806f0ac2 0x91425784a30942 0xb0c14982a10546 0x1424f806901ea) (w 0x8c04a85d281f3 0x128c04ac2b9003a 0xfec1f8411980d2 0x8ac17b84b90257)) (q (w 0x3e418b81b50232 0x12ac07a82e90586 0xa8c12284af0946 0x1424f80690542) (w 0xb5c25b40f58526 0x127c03482a101ea 0x154a07ac293000a 0xa2c10d40f987ee))) (q (q (w 0x184c326411986a2 0x3a419f417f817e 0x6cc061811481d3 0x5c0ba8177035a) (w 0x93c12b83a882eb 0xf540c083e8835b 0xd2c1c6833a8477 0x5ae0c6816a8483)) (q (w 0xa8415182450801 0xa6014812684e7 0x31e063819b02e1 0xfc2093c38d07dd) (w 0x10f4210419b836e 0x45600b81148603 0x7020d7c017035d 0x5c0e141c1802e)))) (q (q (q (w 0xd2e00b847a8387 0x42006c0170019 0x5c00a4011802e 0x6c600b81b0802b) (w 0x97a106c0170419 0x5c0aa425f802e 0x5562ba8540802f 0x127424b86350925)) (q (w 0x3423743658186 0x16076800486cf 0x119a1b8c01508a5 0xe6600680150022) (w 0x134a0a6c15f0299 0x441b343a98b22 0xddc1964367802a 0xcb21acc35901a2))) (q (q (w 0xf741b683c30766 0xebe0ca83de8757 0xdc6006801106e1 0x6260c48191085d) (w 0x13121d9c06b09a1 0x38c09c43b780d2 0xf2e2f784d0877f 0x195411b43d180d2)) (q (w 0x17bc29683cb07a2 0x10c41df83f2846f 0x139c0e483fb0d06 0x160207cc55b01f2) (w 0x47c05c804d0282 0x104420c8091012e 0x15540b88023080a 0x1c407c8193014e))))) (q (q (q (q (w 0x954157806f00e6 0xa4c32a82a305f6 0xc4c16082c905d2 0xf2c03580f5046e) (w 0x1362d082e105c6 0x452035c56509b9 0x152a048c1c5037e 0x13602680978bde)) (q (w 0x13416c826d0635 0xc7401e810a823f 0xd741dd410b811e 0x5f42b041418516) (w 0x6fe00284ab09b6 0x12404780ad08f9 0x7cc1ad8221007a 0xaac0fd81bf0546))) (q (q (w 0xafc1db855100de 0x12ac0268293054e 0x3e2056c11f000a 0xb242f7806f0616) (w 0x1342a882930542 0xf2c05680f500d2 0x9140388230815b 0x19541e882a10546)) (q (w 0x154414982ab0062 0x13602683cb015a 0x152c02685eb09a5 0x1594233404d809a) (w 0x3e60f3843a815b 0x1a4208fc38507cd 0x139a0dfc56504ca 0x168c0e8423187fa)))) (q (q (q (w 0xf2c04a831683a3 0xbd4122822b053a 0x19c40f3804d05ee 0x5c204ac3cb0b8e) (w 0x9cc0478023039a 0x79c149807106d6 0x17040188245053a 0xf2c02681cd8cbe)) (q (w 0x2542a882930556 0xaac0fd806a846f 0x29423c406b8526 0x87401e8049011e) (w 0x7cc15384e30ac6 0x29614982ab03f6 0x151c2ae82310299 0x29605282318626))) (q (q (w 0x17cc115813109f9 0x1ac32681fd017e 0x19c412281e7009a 0x1ae04a82930556) (w 0x4bc08d83d50865 0x6b41d683e507d6 0x5fc10a824f04ae 0xb44052806b02fa)) (q (w 0x1bc1558031046e 0x13400282930aa2 0xa740f385ef012a 0x5ba052c671048a) (w 0x73415540bf8196 0x11e2097c5510526 0x42c10e80af0092 0x7cc15384e30ac6)))))) (q (q (q (q (q (w 0x12614982ab03f6 0x5942e080ef0355 0x15fc01185bd078e 0x14dc0fe8505086e) (w 0xc403781e70aee 0xa4c155852d0596 0x1342f7812f0aa2 0x2543388245014a)) (q (w 0x14024817d0796 0x14b415382bf053a 0x2941e58671025e 0x1602680950bde) (w 0x69409d83ff03c9 0xc741f583ad0146 0x5fc10a824f04ae 0x141cf806b02fa))) (q (q (w 0xf84097852d0596 0x1bc12281e70bde 0x154414982ab0062 0x25433880a50796) (w 0x3d41e585c7009a 0x1502024c4c9000b 0x1414980490c2e 0x126132833c800b)) (q (w 0x1360ef85a90769 0xcb2035c36f02d1 0x74204ac37503ee 0x16b432340a58352) (w 0x71c11040f5832a 0x28409c83f48217 0x34c0fc832c825f 0x8c25f40d386b6)))) (q (q (q (w 0xb7c16785728047 0x5a610c83728273 0x38c0df81c502f5 0x6b614283bc82ff) (w 0x6fe06080c301fd 0x71617a83d30be5 0x5ea072c35b01c9 0x6c0b840918122)) (q (w 0x7360c985e0838f 0x74603982010bd9 0xd920f3c0af0b7d 0x127a10ac4830692) (w 0x14d210cc4cd0692 0xcfa10ec4ad0692 0x59c13942218092 0x5f430442378caa))) (q (q (w 0x996178840e84af 0x1642104c38f0411 0xfc046426d8592 0xb061bf838084e7) (w 0x252167c2bd0d11 0xfec342409586ae 0x8261a8820885a3 0x4420f5c1eb0949)) (q (w 0x72c118411183d2 0x1ae1b0806a83d3 0x1a7a118c3630581 0x9f400642c1833e) (w 0xd1c25942e18506 0x18cc24e42fb8686 0xd0c26343178186 0x2f418e4365899a))))) (q (q (q (q (w 0xdae09e8636817b 0x44205dc0c90175 0xb9c0e94111805e 0xdfe0c980a704d2) (w 0x75a1c0c16502d9 0x45e0c88171022e 0x18b20c8c07304e5 0x9ce0eb81d3034e)) (q (w 0xab415782ef0221 0xab614c82ac8223 0x974235438f85ea 0xc5e1a88316876b) (w 0x95a1a8c2ff0cb5 0x10415c42578186 0x17e020805e876f 0x2f21dfc0410ba5))) (q (q (w 0x4cc10240bd85e2 0xd8c191420587ca 0x164206432386c2 0x1841bf43d180ca) (w 0x100c27b840886ff 0x59c03980cb0836 0x45c0b8812d02ca 0x75c0e9816d0112)) (q (w 0x23a1e9c19300c2 0x1841e981c7838e 0xe241f343d38326 0x80415843898352) (w 0xa6c2b3420180e6 0xf5628184fa8537 0xaca1e9c0a707a5 0x49a1ebc305057a)))) (q (q (q (w 0x1432093c1b707f2 0x14a42a0815505ae 0xf8e040855882ab 0xaf41f5c0810569) (w 0x1474183851d07df 0x91c1b9415582aa 0x5361fe814c87e3 0x66a070c17d01c1)) (q (w 0x83408c42ff85fe 0x34318839903de 0xe6615e8011002a 0x7ba140c3030501) (w 0x7aa181c08300f6 0xa94150802d003a 0xaca0f5c089011e 0x2d40a643f583e2))) (q (q (w 0xf0c2c3832c829b 0x6540b8816d018a 0x1006061833e87ff 0xbe20dfc15f037d) (w 0xa5c15041b98372 0x103e2da82a0880f 0x10460d280c30c5d 0x106619986430661)) (q (w 0x103a20dc0b50c01 0xb8c207442780c6 0x10c6040866c8857 0x11bc22680c306fd) (w 0x10de00780130016 0xd0c24980490801 0x434061839f0682 0x3c009800b0932))))))))) (q (q (q (q (q (q (q (q (w 0x43600284388093 0x3c009800b0092 0xfec05a86688093 0xd0c12b82148803) (w 0x1241f0848d000a 0x2c0078499086e 0x2041d340498026 0x30c024845b042b)) (q (w 0x95e0058013001e 0x95c237866b0899 0x29c00780130016 0x116c12b844d0822) (w 0x4c005800f0092 0x1240f8867a8093 0x10e42e6845284af 0x20415d830708da))) (q (q (w 0x8cc0f8823904ae 0x102a12bc049045e 0xe6a1d3c05b00ce 0x104619f833b026a) (w 0x8cc0f8839f069a 0x17fa21bc3e10092 0x1240f8843b8cf6 0x114c21b846706fa)) (q (w 0x11242208418886f 0x95e05482568833 0x8bc12b83d708d9 0x1240f882390466) (w 0xe4212bc43708ae 0x12641a48257021a 0x12411782330472 0x141a180ac821b)))) (q (q (q (w 0x43419581f10932 0x8e412b83910872 0x2b60248233045e 0x4360cf80610bb1) (w 0xc7a119c287043d 0x67c0b8423985b6 0x316062825780c2 0xc7c18d825104f5)) (q (w 0xa1e17e82b484f7 0x13fc1a081f307fd 0x46217ec069000a 0x121418f41198416) (w 0xde40d643ff85ae 0x834103800c835b 0xe4c3108418841b 0x1fc03c83f486f3))) (q (q (w 0x1ec2374079856a 0x9c237407f8106 0xfd600284c0856b 0x133c24f84c7068e) (w 0x6942c581e28833 0xeec1b6837b0c32 0x57c26883cd077a 0x13421ddc28b0832)) (q (w 0x98c02744378c32 0xba404f809d0072 0x57400b81850bfe 0x121c0f281e1029e) (w 0x114433b8324802f 0x5f40f08017030e 0xeec2448437034a 0x5e05a841909a2))))) (q (q (q (q (w 0x5c1fe836507e9 0x35c10a4017899e 0x20415d81fb066a 0xba424483470986) (w 0x131c267849f0c1a 0x5e2688017099a 0xe2c20480ef0c31 0xa541f8824708ba)) (q (w 0xa940c781a1078a 0xb8c20785f107b2 0xf3426484bd00c6 0x130424f8347073e) (w 0x134426784c7002e 0xe605485cc802f 0x17fa027c4890cf9 0x182c155409f86f6))) (q (q (w 0xa1401b414f8bfe 0xc44261403786ae 0x7aa0c2c4d30796 0x6140cd418f80c6) (w 0x9bc18c418589a6 0x117422f84290c7a 0x2bc047419b86e6 0x9f416783668343)) (q (w 0xb8c0cc842683c3 0x8601080f883d7 0xf1415981fb0661 0xd3409a833e842b) (w 0x4d61cb839b0416 0xfa2131c4ef06f1 0x1ec0bb4205840a 0x15cc0cb81aa82ef)))) (q (q (q (w 0xfa42ff81330476 0x65e2228435079a 0x11620d5c19909ad 0x84407440ad815a) (w 0x846024849681d3 0x139a11dc0630855 0x14261426f8582 0xa412542858982)) (q (w 0x1444031861a8053 0x4b412185728497 0x16140eb81d307be 0x2dc14042b38ca6) (w 0xa06030867e816f 0x1260248317092d 0xc5e2a781330bfd 0x84210ec2fb0439))) (q (q (w 0x6cc07041bf837e 0x46615e811881c3 0xed20f0c28303c1 0x8f41cc42fb86c6) (w 0x65e3118196864b 0x151a159c5750565 0x14da1bcc4b70692 0x17bc1bc438b8686)) (q (w 0xeac1d74379800a 0xa760ca81f3053a 0x5fa1c5c38b0a8d 0x7ec157806f0cda) (w 0x141c5856501c6 0x5fe1bc85ef0526 0x7ec2e8806f0121 0x30406880e30aca)))))) (q (q (q (q (q (w 0x57c0be80fe855f 0x134c2a582fd09d2 0x141a0849501c6 0x1742157c17f055e) (w 0x242173c61905ce 0x17440f9806f06b2 0x15940fd80e309fe 0xdec17383b30936)) (q (w 0x1594071869103f6 0x139a157c17f055e 0x194217ec4d106fe 0xff40ad835986ee) (w 0xb9c24d82fd0122 0x7ec0bf85d100de 0xd0419e837b067e 0xa404a4091800a))) (q (q (w 0x10c140402986ea 0xff419b81610902 0xa06268817f0516 0x13fc0f981cd0659) (w 0xd0414084e70766 0xabc25b8091000a 0xb2416341cd89a2 0xecc04982930542)) (q (w 0x454104837506e2 0x5fc07381cd06ee 0x24406180050682 0xa842ba80208123) (w 0xbdc1718021853e 0xf34028814f05ea 0x141a082930122 0x340f8824080a3)))) (q (q (q (w 0x24627980150022 0xb241d4838d0689 0x2440fb83750052 0x141a082930412) (w 0x124157817f0516 0xfdc1a8402980a2 0x5fc01480970093 0x7a4273402980a2)) (q (w 0x7413a4051873e 0x23c0388073048a 0x29c13482a10546 0x12dc028829300c6) (w 0x142f78537068e 0x5ca014c02902fe 0x55c32840518382 0x34056409186ee))) (q (q (w 0xb3c0fb83248127 0xe7c19781190412 0x135c01484d8812f 0xd342b440c389ca) (w 0x45612a821281cf 0x46612982510bfd 0x4c609881330669 0x42a099c0290a91)) (q (w 0x7416a84050d3a 0xa840388073007a 0x13fc0f98089011e 0xd0414985010a82) (w 0x14b400282a7057e 0xb2c02b40718266 0x154418d8031049e 0x1504155868f063a))))) (q (q (q (q (w 0x4cc29682930a02 0x444046405780ce 0x23614982b9041e 0x234282835f0455) (w 0x16c02b82ef05d6 0x14042a0807100ce 0x2a4099852d0526 0x3e202bc1330a5a)) (q (w 0x7dc119405b847e 0x236064840c80e3 0x145207cc30f0cf1 0x8fc2d8410b85b2) (w 0x15c14980b1053e 0x58a088c4c10986 0x44405884bd0322 0xa4c1508067053e))) (q (q (w 0x23a088c4c30982 0x8e2099c089076e 0xbbc175822b09da 0xbc418b414f851a) (w 0x11dc16e85de82c7 0x44616b811082ff 0x172a0e6c0b10b61 0xe8c1f641e985ae)) (q (w 0xf3433e8197040a 0x11a416d82cd05e2 0x132418e862b088a 0xbc41e6832f097a) (w 0xc6c26882db059a 0x65e26980a905e2 0x65c26280290981 0x10ec2684197899e)))) (q (q (q (w 0x130c1bd80e70672 0x130c23884d3032e 0xadc15a40e7832e 0x19b20cbc2bd03c2) (w 0x78607180e700ee 0x11c080812501a5 0x784072846f019e 0x1302067c35501c6)) (q (w 0x111c0fd84c30ba2 0x38c0bd806f0aca 0x39c24380cf0382 0x34e1fd82fe819f) (w 0x133c09382190509 0xd9a072c0cf01ce 0xe3402483f70512 0x131408884c08093))) (q (q (w 0xd0410c83950092 0x39425d849f01ce 0xa1406784cf09a2 0x33e31480e68093) (w 0x11403880f906cd 0x39c1ca85df08ee 0x241a68197098a 0x65c26282d70416)) (q (w 0x134406784cd069a 0x12426080090416 0xf841fc81848013 0xc4410582ba80e3) (w 0x124004807f01ce 0x13040f584d08013 0x664159831e8093 0x90c1ec407f85ba))))))) (q (q (q (q (q (q (w 0x1302067c2db0632 0x94406d84c9031e 0xb74051831b063e 0x12ec059847709a2) (w 0xe426040b38092 0x66c2fe403989a2 0xf342c783dd0246 0x121416b82ed05e6)) (q (w 0x1c426940db8b62 0x130401c80a901b6 0x12ec25e84c9099a 0x4ba01cc4d10092) (w 0xf141314071836a 0x134c176837d0042 0x16c41c9825100e2 0x12f426484c105ae))) (q (q (w 0x134405980490976 0x2426384cf0686 0x26404d8039073e 0x2409784d28043) (w 0x26c02484bb036a 0x8430640718132 0x242638071009e 0xe41cf84d10166)) (q (w 0x13040f4809c8043 0x12425d81b50102 0x18ea038c4d10166 0x1c4142409985d2) (w 0x133c01c83430042 0x1342010c009098e 0x9ac2c440718132 0x76c0ec405380a6)))) (q (q (q (w 0x5640a8815d0386 0x11bc243804500a6 0x13c269807700fa 0x1c405080810986) (w 0x2cc02484bb036a 0x242688039073e 0xe4268802102fe 0x11c08240218152)) (q (w 0x1240a684ba8073 0x242638347093e 0x8426283f5099e 0x61c1b6804c808f) (w 0x57c17183dd07b2 0xff4004801702fa 0x8426284d1079a 0xd5c26080490976))) (q (q (w 0x1362fc84d2802f 0x131402384c3002e 0x5e02484bb0042 0xba401083ef0989) (w 0x13e0318414808f 0xa12029c1b70255 0x2400b8365008e 0xfec2fb4047899e)) (q (w 0x11c306804c80e3 0x12425d84d1098e 0x5c1b28285099a 0x8426284cf0012) (w 0x5e055807e8013 0x4da010c2bd0835 0x9142d24047846a 0x15cc08f85a68093))))) (q (q (q (q (w 0x1362a783e704b6 0x1fe29180570a29 0x1912023c30d008d 0xffc13d4099848e) (w 0x67c16e857c8137 0x286004809d8bb6 0xfb420182490c91 0x67c0c18693018e)) (q (w 0x3ea059c00900c2 0xf242ed40c782ce 0x36e2a380090496 0x2b6041807b0159) (w 0x5f40af835d0071 0x396182825e8073 0x82073c19f07d9 0x6b2010c3fd0516))) (q (q (w 0x31404a40f982b6 0x3ee1608506818b 0x2401080c500fd 0xbfc184800c818b) (w 0xca2006c3fd036e 0x145a080c327058a 0x2ca082c5250052 0x2ce00485db02ce)) (q (w 0x2407d8029094e 0x1fc08286570072 0x6401080c5001a 0xdb406c400d81b6) (w 0x1234014848e8073 0x95c06480b2818b 0x3ec01484eb094e 0x240a6810500fe)))) (q (q (q (w 0xe4401486728167 0x2cc0db82ff0612 0xe72059c0db07fa 0x6bc07281df021e) (w 0x5041f184470122 0xff40be815f037e 0xc0c0f8821a8123 0x86a041c08300f6)) (q (w 0x834008801503de 0xaf41f18083050e 0x8f405b804a8193 0x3c15e85f50446) (w 0x40402782868097 0x12340258207047a 0xa2c1fe80910192 0xa1c106404b857a))) (q (q (w 0x13e15e807b056e 0x36c05983570095 0x30404a404b801a 0x3e4041817480f7) (w 0xa2c1fe817d06ba 0x35404a4083857a 0x2461fe835701f2 0x8ba03dc07b0106)) (q (w 0x1de062807d00ee 0x50407c834b0739 0x57c1ae857701c2 0x24411683fd02fa) (w 0x12c03d8077018a 0x5c2006c0db001a 0x6741f6804b8242 0x1ee10682ba80ef)))))) (q (q (q (q (q (w 0x102c1b5818904e5 0x5b402c801e80fb 0x16614e85b6803f 0x5c2041c2c10a11) (w 0xab2048c19500d2 0x1642ec409585d6 0x184202cc2d7032a 0xb840134035806a)) (q (w 0x12840cc84b6804f 0x5400880928167 0x561c1806a8023 0xeb2008c2830021) (w 0xddc0d840938b46 0x28605084b6816f 0x12a425b85ef094d 0x28403884aa8183))) (q (q (w 0xa425340718972 0x1c4062c4a9096a 0x12e40de80a10956 0x28601080c480e3) (w 0x12ac0048579096d 0x1ea050c0710142 0x68203dc483015a 0xf4022847500d2)) (q (w 0xf8c0fc84ab043e 0x8b411a800900f6 0x11c409a826704c2 0xf841a0821d0416) (w 0x12d425380710142 0x2bc031808e815b 0x129c01e804508ea 0x98403d84ab04e2)))) (q (q (q (w 0x8b411a83e304ce 0x2841f084110676 0x12a201ec20b00e2 0x181a022c4a7000a) (w 0x2cc2bd407b8166 0x316188825e815f 0x7a049c3850125 0xf342ee818d02ca)) (q (w 0x29c0308116803f 0x7400d85b88193 0x153c12d81b8803b 0x5c206ac3cd07ce) (w 0x1fa011c06d0046 0x24283806d8582 0x4613e801081b3 0x77a070c62b0ae5))) (q (q (w 0x148a07cc3f902a6 0x3428c8009013a 0xf6a07dc52109b2 0x6441e841018786) (w 0x382082c14f0266 0xb6c166811b0316 0x191c05880a503ae 0x3861e681950af6)) (q (w 0xc7c00b82510d2d 0x12da00bc3dd079e 0x4e4057410f8c1a 0x129c0e584a3095e) (w 0xb8c34340af896e 0x6a425b83cd015e 0x17fc1c384a7034e 0x12ca057c4b70a9e))))) (q (q (q (q (w 0x2bc250810f0142 0x129c059823a815f 0x2bc059c071096e 0x43e32584aa815f) (w 0x12dc038809f08e1 0x163c1d083e4813f 0x11401484ab05ae 0x12dc1e6809f0952)) (q (w 0x12d405080710966 0x1a5c2554045894e 0x12d425480570052 0x129a038c4a1094e) (w 0x12b402284a1021e 0x7dc027409f815e 0x9c01a821b0656 0xb3c15e80970022))) (q (q (w 0xd6105834d0906 0x12b40228071013e 0xf42d74045815e 0xd425584b705ae) (w 0x129a01ac4a7069a 0xf142e7403d85c6 0xfaa027c4a701de 0x18f425582bd05d2)) (q (w 0x199c0c0804f085e 0x128c257837d03ba 0x163c1e683dd0246 0x11540e682f8809f) (w 0x41c11282270486 0x161415384af02d2 0x129c25980a10942 0x12cc05084a10712)))) (q (q (q (w 0xf742c78123009e 0x12b402283cd007a 0x12da01ac4b7006a 0xd405684a700f6) (w 0x15a01ac0c10166 0x34290403d8bde 0x13e1df807c808b 0x4641c382f704b1)) (q (w 0x1ee348803480e3 0x42a03ec2d70b65 0x82c1eb409f85ba 0x2b61a180048143) (w 0x2e2057c25b05f5 0xb40e980c9025a 0x64c047808903ae 0xd7401a40b380c2))) (q (q (w 0x4614580108183 0x392064c1bb01f1 0xd8c23140e587ee 0x561c2801481f3) (w 0x1c2052c3cd0149 0x19c00e407183fa 0x19e0ab8034803b 0xd2083c15f0069)) (q (w 0xd6c01a410b869e 0x4461a98034821f 0xd208bc17d0069 0x34401a40e381c6) (w 0x3f607e803481a3 0xd207fc0ff0069 0x3b407540358206 0x1361b0804c81d7)))))))) (q (q (q (q (q (q (q (w 0xd2076c2c108a5 0x45c0bc4035820e 0x3b421c410381c6 0x46603b843281db) (w 0x22027c191009d 0x6c0b7411b81da 0x46a091c0650116 0x9601280fd02ee)) (q (w 0x8da01ac1170069 0x71c05940fd8792 0x29c059c0610326 0x4ae2808541024b) (w 0x1c02a85c30a29 0x23c044802d0082 0xa9c28080610152 0xe9c203840a80ab))) (q (q (w 0xc5404985728113 0x4ce1e682db05e6 0x38c09ac1170c11 0xbc018808a826f) (w 0xc60c68380805f 0xdbc0b5808d0455 0xbc4100408d80d6 0x14240c3869e8273)) (q (w 0x3aa0a0c52d0012 0x56c02881750076 0x6dc0ef80c9020e 0x3ac08480c48077) (w 0x1962064c1270922 0xec08b80c904f2 0x6dc24881270012 0x78c0ad80c48193)))) (q (q (q (w 0x1422075c4910146 0xefc03085db01fa 0x45c07580c90056 0x5040db80090076) (w 0xae093852d0922 0xef41b8830d016d 0x584147803704fe 0x126c1ab81e70902)) (q (w 0xde03f800900d2 0x3041bb80670779 0x2c00780ec8077 0xd5c1ac40678026) (w 0xc440e4812e816f 0xb740d580168183 0xa9200bc0ab09d6 0x1a42cb807d0072))) (q (q (w 0x7fc198403985ae 0x1c14b85928157 0x1534047801d005a 0x7601c84e6800f) (w 0x48406f83010195 0x8c0b884bf05be 0x1a40ca859901ea 0xda201cc12b005b)) (q (w 0xe4137408f8022 0x2c427580b28073 0xe426b85090a1a 0x8c4055806a8193) (w 0x2e416982e5078e 0x4342ed803101ea 0x75c096814700c2 0x3b400c80a703a6))))) (q (q (q (q (w 0x13ac286856f0d36 0xc1428a8343057a 0x135c28580c90a22 0xe426b81930072) (w 0xfdc01d80c48033 0x19c06480190516 0x44c016852c8033 0xb6016807e8073)) (q (w 0x135a00cc01900d9 0x14340594017802e 0x6426b80a709d6 0x5e00b85148033) (w 0x46a00cc0190011 0x2e009800b001e 0x3e16b85b50d49 0xd0c1c585c90a35))) (q (q (w 0x149c05685188027 0x35c06880508077 0x8c41b68333065a 0xf1414a804907b2) (w 0x6340ce81f30782 0xb5c00782a50d4a 0x1260548276801f 0x124028c2c10a59)) (q (w 0x6408b81b700d2 0x1fa024c0190bf2 0x8440878069001e 0x36c01d8655022e) (w 0x124002851b0032 0x12406d803b0026 0x3c01480d8801f 0x1452007c0090092)))) (q (q (q (w 0xee2848013813a 0xb242004049801e 0x14540698011021a 0x2400c800f0092) (w 0x28c0348276801f 0x41c0db811703ca 0x12600c800f07f2 0xe7c024800d0075)) (q (w 0x3e0048019001e 0x42c01c801d09b5 0x2840164019801e 0x2840618019001e) (w 0x3a00cc00f0032 0x660048019026e 0x7600780e306fd 0x38c00e813509ad))) (q (q (w 0x3e0048019001e 0x15200cc0810181 0x144036800f0582 0xb0409584e6803b) (w 0x8541368320805b 0xfcc1bd82bd0022 0x11c1a38305036e 0x3c016801d07f6)) (q (w 0x165405180188023 0x3c29a8537032a 0x17e426e40198022 0x1b4008801d0032) (w 0xc4410586788023 0x46004806d0022 0x145200cc0090076 0x6200ec5e50022)))))) (q (q (q (q (q (w 0xb4426b402d80a6 0x760088019003a 0x52c26b830b0059 0x640078511003a) (w 0x18a429b40118022 0x761a3807f0033 0xb60c985d50a59 0x33421082d90111)) (q (w 0x3dc079803f023a 0x1fc280843101ae 0x3c05885d50c3e 0x3c016852d003a) (w 0xd1c00c401d8022 0x139a00cc011001e 0xe7c1f08625006e 0xb6296800f0022))) (q (q (w 0x189427380370a59 0xe7c00783e1003a 0x7600482c10022 0xb5c33a83f107bd) (w 0x1f404c82a4806f 0xfe4015403985ae 0xee1fb83b08057 0x139a00ec01d0022)) (q (w 0xfe008839f001a 0x42015c02b09b5 0xb0400c40478c52 0xf407d40198012) (w 0x66008839f0032 0x18c12882c300b5 0x27c18f831b0b76 0x140aa80a70c3e)))) (q (q (q (w 0x26a024c00f0a5a 0x112c22e8037039e 0xb5c2c2842f0812 0x1260f58048806f) (w 0x2a4031805f0071 0x1874008839f001e 0x74024802d05ae 0xae00880490056)) (q (w 0x4f40a1803700fd 0xac07d85190292 0xe7c007800502aa 0x14da002c01d0022) (w 0x52409e8143006e 0xd1c00c85270a62 0x441cf800f000a 0x1fc023802b803a))) (q (q (w 0xd0402c8008805b 0x1400c802d000a 0x2404880568033 0x49c31484db0a32) (w 0xac00280f10032 0x1600e8011001e 0x12041bb82910c1d 0x4400283f70276)) (q (w 0x39400e800f0292 0x1fc00280110016 0x3c01f8004801f 0x6605b80e4801f) (w 0x62007c1eb001d 0xfdc00e813b0016 0x441cf800f01f6 0x5a002c0050052))))) (q (q (q (q (w 0xec00285090396 0x14009400f8022 0x4e00285090012 0x135c008839f0019) (w 0x16002800f0026 0xd4074802501fd 0x10b2007c117020e 0x1522008c18d033a)) (q (w 0xfaa009c5130582 0x2c03c4017860e 0x8840d986048017 0x17fa00cc0e30216) (w 0x10ca00ec38305ee 0x9617a854f062e 0x11ca015c0850561 0x51408f402d814a))) (q (q (w 0x68c0dc4035827e 0x5421985ff0b46 0xc41b782d301aa 0xf3403080e7021a) (w 0x155406e8170806f 0x109405d84048073 0x1dc09884328077 0x5b201fc0310cce)) (q (w 0x2bc30c40478202 0x14e2024c4330a9e 0x4440074051800a 0x142a5400f81c6) (w 0x119431f820480a7 0x1dc018804880ab 0x149c07181728093 0x15e0da811702c6)))) (q (q (q (w 0x1661b1867d0a51 0x14ba02dc00509d1 0x12c023405f800a 0x1d40454047833a) (w 0x32c0b380010036 0x6030817102da 0x4a025c0750245 0xc025405380a6)) (q (w 0x137401085268007 0x25c00784da8097 0x1840548006801f 0x18e0aa8124800f) (w 0xbc4058829b009d 0x19e0028516809f 0x140428a8265000d 0x1fc15e8016800f))) (q (q (w 0x1e02980070a5a 0x135400a81330b1d 0x46200ac6190a9e 0xac05e40178062) (w 0x1a015c2f1022a 0xb342bd4053813a 0xf44202822b0022 0x153c067801700ca)) (q (w 0x58c17880e10536 0x4e432e83b900b2 0x2a008c313079a 0xaf41058307004e) (w 0x142978525059e 0x142a005c0510216 0x4a4126839b00f6 0x18642ff80170372))))))) (q (q (q (q (q (w 0x15ec1d0836f05a6 0xb040cf803707da 0x2c02383e10cca 0x14c003839f0026) (w 0x104c21180008017 0x61b9845d08c2 0x1362013c04b0a35 0x3c022c519008a)) (q (w 0x14c00580db004e 0x3e08b80188017 0x32a005c0610015 0x5bc20e84170006) (w 0x7d41e3843f0886 0x5c08a802f01de 0xd0c3338047007e 0xb0403340038026))) (q (q (w 0xe00980030033 0x15ec1f682e50001 0x60018047033e 0x1402d80210a5d) (w 0xc06d80450002 0x1c02980610026 0x3c26d40018016 0x40c28540038a4e)) (q (w 0x32c00d808b00de 0x13422481a5083e 0x85c33280c3079a 0x15ec1f683c905ca) (w 0xa9c0cf85db04ae 0xa40238031004a 0xe7c1f080030026 0x1602f80128007)))) (q (q (q (w 0x16002802900cd 0x136a001c0130006 0x34061400b80ae 0x4c15380490016) (w 0x18400980050006 0xe0008053000e 0xaa41e38123017d 0xf4412e803f01de)) (q (w 0x1124115801f083e 0x17741ea81dd03a2 0x199c0e2837d0c1a 0x1c41e6839f0686) (w 0xf428440058026 0x3600684d68017 0x14009800b0052 0x4c01e8066800b))) (q (q (w 0x1c0008003000a 0xd0c298400180a6 0x23c13582cf0646 0x1a42d982c906d2) (w 0x1474010850d01b6 0x137c05a83610026 0xc014850c8007 0x1c00980010a52)) (q (w 0x1cc101400180a6 0xbd414c838f0556 0xf4c00040038452 0x5540528038800b) (w 0x3e0ca8023008e 0x3c00dc4eb00c5 0x1c0008061000a 0x1c00c80128003))))) (q (q (q (q (w 0x11c01b40018002 0x6a002c0db0692 0x84002400f8582 0x135c275850d0a0e) (w 0x18400783130026 0x1600380010582 0x20a007c4330029 0x160028007013a)) (q (w 0xea00ac1950059 0x7b4063840b0082 0x10bc12e842d0cce 0x540188349002e) (w 0x4c1e685dd0306 0x10c0ee805c8037 0xd41c2809305ee 0x54012801b062e))) (q (q (w 0x17741a481830062 0x5200dc3cd0026 0x3200ac183008e 0xa42868665024a) (w 0x18400d400d8026 0x143433283130037 0x14009800d0052 0x122006c0070002)) (q (w 0x5400581630022 0x1a4284400b80b2 0x3e42208002802b 0x4401580cf00aa) (w 0xf340b1867d05e2 0xe02c800b002a 0x13c400180590035 0x2341d280328017)))) (q (q (w 0x21c0ea80950562 0x5c007829b010a 0x19f4178804f0d52 0x164005810502c6) (w 0x741e685dd0692 0x3400984f10006 0x60008007000a 0x4c0008019000d)) (w 0x12 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2561011 : (runProg 5 (evenMask 217) (s2561011,get4 s2561011 0) p2561011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h44 h58 h59 h64 h76 h78 h79 h91 h100 h114 h122 h123 h188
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2561011 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1785,Z3317,(R u1 Z3 1)⟩,⟨(R u91 (R u79 Z557 79) 91),Z2046,(R Z3916 u126 126),(R u91 (R u79 Z557 79) 91)⟩,⟨Z1038,(R u79 Z2412 79),(R Z4099 u126 126),Z1038⟩,⟨(R u21 Z1449 21),Z2813,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u1 Z44 1),(R u100 Z1868 100),Z3495,(R u1 Z44 1)⟩,⟨(R u79 Z775 79),(R (R (R Z2140 u44 44) u58 58) u170 170),Z4019,(R u79 Z775 79)⟩,⟨(R u21 Z1083 21),Z2482,(R Z4130 u124 124),(R u21 Z1083 21)⟩,⟨(R u14 Z1520 14),Z2860,(R u14 Z1520 14),(R u14 Z1520 14)⟩⟩,⟨⟨(R u12 Z155 12),(R u37 Z1907 37),Z3645,(R u12 Z155 12)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z2278 37),(R (R Z4039 u90 90) u106 106),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1190,Z2647,(R Z4158 u126 126),Z1190⟩,⟨(R u91 Z1592 91),(R u57 Z2924 57),(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R u101 Z1987 101),Z3817,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u91 Z967 91),(R u14 Z2347 14),Z4074,(R u91 Z967 91)⟩,⟨Z1228,(R u37 (R u21 Z2710 21) 37),Z1228,Z1228⟩,⟨Z1655,Z3211,Z1655,Z1655⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u100 Z1797 100),Z3323,(R u65 Z19 65)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z2051,Z3988,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1060 85),Z2416,(R Z4115 u106 106),(R u85 Z1060 85)⟩,⟨Z1501,Z2824,Z1501,Z1501⟩⟩,⟨⟨(R u65 Z67 65),(R u37 Z1879 37),Z3517,(R u65 Z67 65)⟩,⟨(R u14 (R u12 Z790 12) 14),Z2188,Z4024,(R u14 (R u12 Z790 12) 14)⟩,⟨Z1129,Z2487,Z4135,Z1129⟩,⟨Z1562,(R (R Z2880 u64 64) u184 184),Z1562,Z1562⟩⟩,⟨⟨(R u100 Z186 100),(R u37 Z1913 37),Z3665,(R u100 Z186 100)⟩,⟨Z897,Z2329,(R Z4044 u90 90),Z897⟩,⟨Z1199,Z2665,(R (R Z4165 u124 124) u126 126),Z1199⟩,⟨(R u91 (R u79 Z1598 79) 91),(R u57 Z2928 57),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩⟩,⟨⟨(R u12 Z475 12),(R u101 Z2000 101),Z3824,(R u12 Z475 12)⟩,⟨(R u91 Z982 91),Z2382,Z4078,(R u91 Z982 91)⟩,⟨Z1305,(R u101 (R u85 Z2736 85) 101),Z1305,Z1305⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1811,Z3375,(R u65 Z27 65)⟩,⟨(R (R Z644 u5 5) u15 15),Z2057,Z4000,(R (R Z644 u5 5) u15 15)⟩,⟨(R u85 Z1068 85),(R u79 Z2427 79),(R Z4120 u106 106),(R u85 Z1068 85)⟩,⟨Z1511,Z2839,Z1511,Z1511⟩⟩,⟨⟨(R u1 Z103 1),(R u101 Z1892 101),Z3525,(R u1 Z103 1)⟩,⟨(R u12 Z796 12),(R (R (R Z2195 u44 44) u59 59) u171 171),Z4029,(R u12 Z796 12)⟩,⟨(R u21 Z1140 21),(R (R Z2615 u59 59) u179 179),Z4148,(R u21 Z1140 21)⟩,⟨Z1583,Z2903,Z1583,Z1583⟩⟩,⟨⟨Z353,(R u37 Z1960 37),Z3690,Z353⟩,⟨(R u114 Z922 114),(R u14 Z2336 14),(R (R Z4048 u90 90) u126 126),(R u114 Z922 114)⟩,⟨Z1216,(R u100 Z2679 100),Z1216,Z1216⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z3112 57),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u12 Z516 12),Z2021,Z3868,(R u12 Z516 12)⟩,⟨Z1002,Z2388,Z4085,Z1002⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2768,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z3260 u123 123) u125 125),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨Z35,(R u100 Z1861 100),Z3445,Z35⟩,⟨(R u79 Z761 79),(R u57 Z2076 57),(R Z4012 u124 124),(R u79 Z761 79)⟩,⟨(R u21 Z1078 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4124,(R u21 Z1078 21)⟩,⟨(R u14 Z1516 14),Z2855,(R u14 Z1516 14),(R u14 Z1516 14)⟩⟩,⟨⟨(R u65 Z125 65),(R u101 Z1898 101),Z3613,(R u65 Z125 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2221 u123 123),Z4033,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1171 85),Z2639,Z4153,(R u85 Z1171 85)⟩,⟨(R u79 Z1587 79),Z2909,(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩,⟨⟨(R u12 Z462 12),(R u37 Z1971 37),Z3773,(R u12 Z462 12)⟩,⟨Z943,(R u14 Z2342 14),Z4069,Z943⟩,⟨Z1222,(R u114 Z2686 114),Z1222,Z1222⟩,⟨Z1649,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1649,Z1649⟩⟩,⟨⟨(R u79 Z551 79),(R Z2033 u36 36),Z3903,(R u79 Z551 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z2404 u15 15),Z4092,(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R u91 Z1392 91) u123 123),Z2795,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u114 (R u100 Z1754 100) 114),Z3299,(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1787 u36 36),Z3318,(R u1 Z5 1)⟩,⟨(R u91 Z558 91),(R u100 Z2048 100),Z3982,(R u91 Z558 91)⟩,⟨Z1040,Z2413,(R Z4100 u126 126),Z1040⟩,⟨(R u21 Z1452 21),Z2814,(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u100 Z1869 100),Z3496,(R u1 Z45 1)⟩,⟨Z777,(R (R (R Z2141 u44 44) u58 58) u170 170),Z4020,Z777⟩,⟨(R u21 Z1085 21),Z2483,(R Z4131 u126 126),(R u21 Z1085 21)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),Z2862,(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩⟩,⟨⟨(R u12 Z158 12),(R u37 Z1908 37),Z3651,(R u12 Z158 12)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z2287 37),(R Z4040 u90 90),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1193,Z2652,(R Z4159 u126 126),Z1193⟩,⟨(R u79 Z1595 79),(R u57 Z2925 57),(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R u101 Z1988 101),Z3820,(R u14 (R u12 Z472 12) 14)⟩,⟨(R u91 Z971 91),(R u14 Z2348 14),Z4075,(R u91 Z971 91)⟩,⟨Z1231,(R u37 (R u21 Z2716 21) 37),Z1231,Z1231⟩,⟨Z1656,Z3231,Z1656,Z1656⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u100 Z1799 100),Z3325,(R u65 Z22 65)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u100 Z2054 100),Z3992,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1064 85),(R u79 Z2418 79),(R Z4117 u106 106),(R u85 Z1064 85)⟩,⟨Z1504,Z2829,Z1504,Z1504⟩⟩,⟨⟨Z88,(R u37 (R Z1888 u5 5) 37),Z3519,Z88⟩,⟨(R u14 Z793 14),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4025,(R u14 Z793 14)⟩,⟨(R u21 Z1130 21),(R Z2511 u50 50),Z4136,(R u21 Z1130 21)⟩,⟨(R (R Z1574 u15 15) u27 27),(R (R Z2881 u64 64) u184 184),(R (R Z1574 u15 15) u27 27),(R (R Z1574 u15 15) u27 27)⟩⟩,⟨⟨(R Z188 u76 76),Z1957,Z3668,(R Z188 u76 76)⟩,⟨(R Z906 u50 50),Z2330,(R Z4045 u90 90),(R Z906 u50 50)⟩,⟨Z1200,(R u114 Z2674 114),(R Z4167 u126 126),Z1200⟩,⟨Z1606,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1606,Z1606⟩⟩,⟨⟨(R u14 Z478 14),Z2011,Z3825,(R u14 Z478 14)⟩,⟨Z985,Z2383,(R Z4081 u106 106),Z985⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 (R u85 Z2742 85) 101),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u100 Z1846 100),Z3422,(R u65 Z31 65)⟩,⟨(R u79 Z660 79),(R u57 Z2067 57),Z4004,(R u79 Z660 79)⟩,⟨(R u85 Z1073 85),Z2435,(R (R Z4121 u106 106) u124 124),(R u85 Z1073 85)⟩,⟨(R u14 Z1512 14),Z2840,(R u14 Z1512 14),(R u14 Z1512 14)⟩⟩,⟨⟨(R u1 Z104 1),(R u101 Z1894 101),Z3608,(R u1 Z104 1)⟩,⟨(R u79 Z811 79),(R (R Z2217 u105 105) u123 123),Z4030,(R u79 Z811 79)⟩,⟨(R u21 Z1144 21),(R (R Z2616 u59 59) u179 179),Z4149,(R u21 Z1144 21)⟩,⟨(R u91 Z1584 91),Z2906,(R u91 Z1584 91),(R u91 Z1584 91)⟩⟩,⟨⟨Z404,(R u37 Z1961 37),Z3694,Z404⟩,⟨(R u114 Z925 114),(R u14 Z2339 14),(R Z4049 u90 90),(R u114 Z925 114)⟩,⟨Z1217,Z2680,Z1217,Z1217⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z3117 57),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u12 Z521 12),Z2025,Z3899,(R u12 Z521 12)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2390,Z4086,(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),(R Z2776 u50 50),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨Z1712,(R Z3262 u123 123),Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u100 Z1865 100),Z3488,(R u1 Z38 1)⟩,⟨(R u79 Z765 79),(R u57 Z2080 57),(R Z4014 u126 126),(R u79 Z765 79)⟩,⟨(R u21 Z1080 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4126,(R u21 Z1080 21)⟩,⟨(R u14 Z1517 14),Z2856,(R u14 Z1517 14),(R u14 Z1517 14)⟩⟩,⟨⟨(R u65 Z128 65),(R u101 Z1901 101),Z3632,(R u65 Z128 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2222 u105 105) u123 123),(R Z4035 u90 90),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1182,(R (R Z2641 u113 113) u123 123),Z4154,Z1182⟩,⟨Z1588,Z2910,Z1588,Z1588⟩⟩,⟨⟨(R u12 Z463 12),(R u37 Z1972 37),Z3774,(R u12 Z463 12)⟩,⟨Z946,Z2343,Z4070,Z946⟩,⟨Z1223,(R u114 (R u100 Z2689 100) 114),Z1223,Z1223⟩,⟨Z1650,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1650,Z1650⟩⟩,⟨⟨(R u91 Z554 91),(R Z2034 u36 36),Z3905,(R u91 Z554 91)⟩,⟨Z1016,(R Z2406 u15 15),Z4095,Z1016⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2806,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z1765,Z3300,Z1765,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z1788 u36 36),Z3321,(R u1 Z7 1)⟩,⟨(R u12 Z566 12),(R u100 Z2049 100),(R Z3983 u90 90),(R u12 Z566 12)⟩,⟨Z1041,Z2414,Z4102,Z1041⟩,⟨(R u85 Z1481 85),Z2815,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u37 Z1873 37),Z3501,(R u65 Z64 65)⟩,⟨(R u14 (R u12 Z788 12) 14),(R (R (R Z2143 u44 44) u58 58) u170 170),Z4021,(R u14 (R u12 Z788 12) 14)⟩,⟨(R u85 Z1106 85),Z2485,Z4132,(R u85 Z1106 85)⟩,⟨Z1553,Z2863,Z1553,Z1553⟩⟩,⟨⟨(R u100 Z180 100),(R u37 Z1910 37),Z3661,(R u100 Z180 100)⟩,⟨Z883,(R u101 Z2304 101),(R Z4041 u90 90),Z883⟩,⟨Z1195,Z2654,Z4161,Z1195⟩,⟨(R u91 (R u79 Z1596 79) 91),(R u57 Z2926 57),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩⟩,⟨⟨(R u12 Z473 12),(R u101 Z1996 101),Z3821,(R u12 Z473 12)⟩,⟨Z972,(R u14 Z2349 14),(R Z4076 u124 124),Z972⟩,⟨(R u57 Z1242 57),(R u37 (R u21 Z2719 21) 37),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1657,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1657,Z1657⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u100 Z1800 100),Z3327,(R u65 Z23 65)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u100 Z2055 100),(R Z3996 u106 106),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1065 85),Z2420,(R Z4118 u106 106),(R u85 Z1065 85)⟩,⟨Z1507,Z2837,Z1507,Z1507⟩⟩,⟨⟨(R u1 Z90 1),(R u101 Z1889 101),Z3521,(R u1 Z90 1)⟩,⟨(R u12 Z794 12),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4027,(R u12 Z794 12)⟩,⟨(R u21 Z1131 21),(R u114 (R Z2590 u113 113) 114),(R Z4139 u126 126),(R u21 Z1131 21)⟩,⟨(R u91 Z1580 91),(R (R Z2884 u64 64) u184 184),(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩,⟨⟨(R Z270 u5 5),Z1958,Z3670,(R Z270 u5 5)⟩,⟨(R Z908 u50 50),Z2332,(R Z4046 u90 90),(R Z908 u50 50)⟩,⟨Z1201,(R u114 (R u100 Z2676 100) 114),Z1201,Z1201⟩,⟨Z1609,(R u57 Z3106 57),Z1609,Z1609⟩⟩,⟨⟨Z479,Z2019,Z3854,Z479⟩,⟨Z989,Z2385,(R Z4082 u106 106),Z989⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2753,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z3258 u123 123) u125 125),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u100 Z1849 100),Z3427,(R u65 Z32 65)⟩,⟨(R u14 Z687 14),(R u57 Z2070 57),Z4008,(R u14 Z687 14)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2437,(R (R Z4122 u106 106) u126 126),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1513,Z2849,Z1513,Z1513⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1895 101),Z3611,(R u65 Z117 65)⟩,⟨(R u79 Z813 79),(R (R Z2219 u105 105) u123 123),(R Z4031 u124 124),(R u79 Z813 79)⟩,⟨(R u85 Z1168 85),(R (R Z2619 u59 59) u179 179),Z4150,(R u85 Z1168 85)⟩,⟨(R u91 (R u79 Z1585 79) 91),Z2907,(R u91 (R u79 Z1585 79) 91),(R u91 (R u79 Z1585 79) 91)⟩⟩,⟨⟨(R u1 Z421 1),(R u37 Z1969 37),Z3752,(R u1 Z421 1)⟩,⟨(R Z930 u90 90),Z2340,Z4066,(R Z930 u90 90)⟩,⟨Z1219,(R u100 Z2683 100),Z1219,Z1219⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z3118 57),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z2026,Z3900,(R (R Z538 u15 15) u27 27)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2394,Z4090,(R (R Z1013 u28 28) u148 148)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R u114 Z2791 114),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R (R Z1735 u36 36) u50 50),(R (R Z3263 u123 123) u125 125),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u100 Z1866 100),Z3489,(R u1 Z39 1)⟩,⟨(R u79 Z773 79),Z2135,Z4016,(R u79 Z773 79)⟩,⟨(R u21 Z1081 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4127,(R u21 Z1081 21)⟩,⟨Z1518,Z2858,Z1518,Z1518⟩⟩,⟨⟨Z141,(R u101 (R Z1904 u69 69) 101),Z3639,Z141⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z2254 100),(R Z4036 u90 90),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1187,(R (R Z2642 u113 113) u123 123),Z4155,Z1187⟩,⟨(R u79 Z1589 79),Z2911,(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩,⟨⟨Z469,(R u37 Z1974 37),Z3810,Z469⟩,⟨(R Z957 u27 27),(R u14 Z2345 14),Z4072,(R Z957 u27 27)⟩,⟨Z1225,(R u100 Z2692 100),Z1225,Z1225⟩,⟨Z1653,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1653,Z1653⟩⟩,⟨⟨(R u91 (R u79 Z555 79) 91),(R u100 Z2042 100),Z3909,(R u91 (R u79 Z555 79) 91)⟩,⟨Z1029,Z2409,Z4096,Z1029⟩,⟨(R u91 Z1425 91),Z2811,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z1782,Z3310,Z1782,Z1782⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u100 Z1796 100),Z3322,(R (R u1 Z18 1) u5 5)⟩,⟨(R u12 Z576 12),(R u100 Z2050 100),(R Z3984 u90 90),(R u12 Z576 12)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u79 Z2415 79),(R Z4114 u106 106),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1500,Z2823,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z65 65),(R u37 Z1875 37),Z3506,(R u65 Z65 65)⟩,⟨(R u14 (R u12 Z789 12) 14),Z2170,(R Z4023 u106 106),(R u14 (R u12 Z789 12) 14)⟩,⟨(R u85 Z1108 85),Z2486,Z4134,(R u85 Z1108 85)⟩,⟨Z1557,Z2875,Z1557,Z1557⟩⟩,⟨⟨(R u100 Z183 100),(R u37 Z1911 37),Z3663,(R u100 Z183 100)⟩,⟨Z894,(R (R Z2325 u105 105) u125 125),(R Z4043 u90 90),Z894⟩,⟨Z1197,Z2656,(R Z4163 u126 126),Z1197⟩,⟨(R u91 Z1597 91),(R u57 Z2927 57),(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨(R u12 Z474 12),(R u101 Z1998 101),Z3823,(R u12 Z474 12)⟩,⟨(R u91 Z980 91),(R (R (R Z2380 u78 78) u106 106) u126 126),(R Z4077 u126 126),(R u91 Z980 91)⟩,⟨(R u57 Z1245 57),(R u37 (R u21 Z2720 21) 37),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u100 Z1801 100),Z3328,(R u65 Z26 65)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u100 Z2056 100),Z3998,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1066 85),(R u79 Z2421 79),(R Z4119 u106 106),(R u85 Z1066 85)⟩,⟨(R u14 Z1510 14),Z2838,(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩,⟨⟨(R u1 Z92 1),(R u101 Z1890 101),Z3524,(R u1 Z92 1)⟩,⟨(R u12 Z795 12),(R (R (R Z2194 u44 44) u59 59) u171 171),Z4028,(R u12 Z795 12)⟩,⟨(R u21 Z1133 21),Z2594,Z4140,(R u21 Z1133 21)⟩,⟨(R u79 Z1582 79),(R (R Z2885 u64 64) u184 184),(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩,⟨⟨(R Z349 u69 69),(R u37 Z1959 37),Z3689,(R Z349 u69 69)⟩,⟨Z921,Z2335,(R (R Z4047 u90 90) u124 124),Z921⟩,⟨Z1213,(R u114 Z2677 114),Z1213,Z1213⟩,⟨Z1620,(R u57 Z3111 57),Z1620,Z1620⟩⟩,⟨⟨Z512,Z2020,Z3866,Z512⟩,⟨Z990,Z2387,Z4084,Z990⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2767,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z3259 u123 123) u125 125),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u100 Z1850 100),Z3430,(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u14 Z692 14) u142 142),(R u57 Z2074 57),Z4010,(R (R u14 Z692 14) u142 142)⟩,⟨(R u21 Z1077 21),Z2439,(R Z4123 u106 106),(R u21 Z1077 21)⟩,⟨Z1515,Z2853,Z1515,Z1515⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1896 101),Z3612,(R u65 Z118 65)⟩,⟨Z823,(R (R Z2220 u105 105) u123 123),(R Z4032 u126 126),Z823⟩,⟨(R u85 Z1170 85),Z2627,(R Z4152 u126 126),(R u85 Z1170 85)⟩,⟨(R u91 Z1586 91),Z2908,(R u91 Z1586 91),(R u91 Z1586 91)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R u37 Z1970 37),Z3756,(R u14 (R u12 Z460 12) 14)⟩,⟨Z936,Z2341,(R Z4068 u106 106),Z936⟩,⟨Z1221,(R u114 (R u100 Z2685 100) 114),Z1221,Z1221⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3178,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z2031,(R Z3901 u90 90),(R u91 (R u79 Z550 79) 91)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2399,Z4091,(R (R Z1014 u28 28) u148 148)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R u114 Z2792 114),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨(R u114 (R u100 Z1750 100) 114),Z3298,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u100 Z1867 100),Z3491,(R u1 Z43 1)⟩,⟨(R u79 Z774 79),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z4017 u90 90),(R u79 Z774 79)⟩,⟨(R u21 Z1082 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4128,(R u21 Z1082 21)⟩,⟨(R u14 Z1519 14),Z2859,(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩,⟨⟨(R u12 Z149 12),(R u37 Z1906 37),Z3644,(R u12 Z149 12)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z2272 u76 76) u106 106) u124 124),(R Z4037 u90 90),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1189,(R (R Z2644 u113 113) u123 123),(R Z4157 u124 124),Z1189⟩,⟨(R u91 (R u79 Z1591 79) 91),(R u57 Z2923 57),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R Z1983 u167 167),Z3816,(R u14 (R u12 Z470 12) 14)⟩,⟨(R Z962 u27 27),Z2346,Z4073,(R Z962 u27 27)⟩,⟨Z1226,Z2700,Z1226,Z1226⟩,⟨Z1654,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1654,Z1654⟩⟩,⟨⟨(R u79 Z556 79),(R u100 Z2043 100),Z3913,(R u79 Z556 79)⟩,⟨Z1037,Z2411,(R Z4098 u124 124),Z1037⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z2812,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z1784,(R (R Z3311 u124 124) u126 126),Z1784,Z1784⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2561011 ok2561011)
