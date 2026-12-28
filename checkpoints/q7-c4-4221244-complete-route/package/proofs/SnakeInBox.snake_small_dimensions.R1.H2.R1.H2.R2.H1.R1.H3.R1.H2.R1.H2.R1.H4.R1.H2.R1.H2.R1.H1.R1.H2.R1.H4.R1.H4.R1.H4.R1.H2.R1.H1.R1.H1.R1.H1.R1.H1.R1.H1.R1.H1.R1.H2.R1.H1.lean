import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2076024 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315267629) (lf 14027448519) (lf 3318163)) (node (lf 110512261243017) (lf 3691421747) (lf 14967070935) (lf 3342663)) (node (lf 100615582834823) (lf 4501284810151336230938) (lf 62129453998121) (lf 105565196386356)) (node (lf 99517145063557) (lf 112713432342661) (lf 1007667) (lf 99517145063557))) (node (node (lf 9463472261) (lf 3288719399) (lf 16174948557) (lf 3162395)) (node (lf 2951695233922430500872) (lf 32988906012692) (lf 55531981545509) (lf 3178861)) (node (lf 101715631349911) (lf 106115557187765) (lf 1941613) (lf 117661166649416)) (node (lf 56628540137479) (lf 12027664488512367419398) (lf 2056371) (lf 56628540137479))) (node (node (lf 10134560903) (lf 1450033) (lf 5503483924) (lf 3162407)) (node (lf 10403111059) (lf 531458844581576726) (lf 61029808136231) (lf 109960827043856)) (node (lf 10403094669) (lf 106115691405495) (lf 1648379043718479918) (lf 10403094669)) (node (lf 26940786663461) (lf 44535120437257) (lf 16577781943) (lf 26940786663461))) (node (node (lf 40134926016521) (lf 97318524493969) (lf 14564384969) (lf 3309875)) (node (lf 99516071190661) (lf 106115288719529) (lf 7047274597) (lf 1490998)) (node (lf 1581217) (lf 35738289045536) (lf 508967238012370992) (lf 1581217)) (node (lf 8560118009301034123428) (lf 14631420108) (lf 1153058960071049406) (lf 8560118009301034123428)))) (node (node (node (lf 1106053) (lf 4094009357) (lf 16040714383) (lf 3211529)) (node (lf 147337511018500) (lf 3691405331) (lf 140752388292816) (lf 3293515)) (node (lf 118209782145159) (lf 12819325083) (lf 128108608659657) (lf 131953475846196)) (node (lf 125906229502117) (lf 125357748953220) (lf 549504032302579762) (lf 125906229502117))) (node (node (lf 13221601413) (lf 7449600047) (lf 16174948497) (lf 3326235)) (node (lf 97317584773257) (lf 6936804533563976614036) (lf 486445941139456036) (lf 3342701)) (node (lf 6789122479188201341064) (lf 12953559221) (lf 7315693613) (lf 125358687682646)) (node (lf 96218610196615) (lf 127008023060679) (lf 9224480056518695862450) (lf 96218610196615))) (node (node (lf 13355835527) (lf 62126769446959) (lf 423386199232135190) (lf 3309863)) (node (lf 1677893651) (lf 101717107859607) (lf 4353927054535982366758) (lf 1245208)) (node (lf 103364831690892) (lf 12953575599) (lf 16175194319) (lf 103364831690892)) (node (lf 26940786647049) (lf 468418346611146760) (lf 2056411) (lf 26940786647049))) (node (node (lf 79791760605869319544422404) (lf 106114751766697) (lf 119311374549144) (lf 3244351)) (node (lf 30238247673875) (lf 106115288703129) (lf 62129454243913) (lf 1867876)) (node (lf 1351717) (lf 7121298999747529801888) (lf 132507192074449) (lf 1351717)) (node (lf 8560118009301034107016) (lf 13758931085) (lf 1126035162746568894) (lf 8560118009301034107016)))) (node (node (node (lf 1089541) (lf 11879686285) (lf 62127843385361) (lf 3293453)) (node (lf 13758472325) (lf 12148170899) (lf 1153043564894748832) (lf 3211615)) (node (lf 18143619768341) (lf 35738222026805) (lf 128108608430249) (lf 125356540198966)) (node (lf 1368103) (lf 56630151028807) (lf 2007251) (lf 1368103))) (node (node (lf 7231862348606289805445) (lf 16040468655) (lf 679955) (lf 3293473)) (node (lf 7674638256168252850312) (lf 9002857884217955877012) (lf 9003074085041039229092) (lf 3187075)) (node (lf 7969822190145161576584) (lf 1564735) (lf 132507057627309) (lf 131956697071716)) (node (lf 127004935774343) (lf 127008023044231) (lf 974903) (lf 127004935774343))) (node (node (lf 1122313) (lf 35737416605713) (lf 119311441649815) (lf 3244331)) (node (lf 3556974613) (lf 9076653869361651925158) (lf 131407143297191) (lf 105563317338136)) (node (lf 35736342700049) (lf 1581121) (lf 131407143362735) (lf 35736342700049)) (node (lf 468400752277356552) (lf 8560226109437932765320) (lf 1007677) (lf 468400752277356552))) (node (node (lf 110511187370119) (lf 132504104607917) (lf 1126021967331868826) (lf 3350935)) (node (lf 47832447000599) (lf 833265998702641304) (lf 7584161893) (lf 100066832859176)) (node (lf 55528894308389) (lf 9445602264933327044768) (lf 9445818464107209818288) (lf 55528894308389)) (node (lf 163831125229612) (lf 5436465223) (lf 17248952513) (lf 163831125229612)))) (node (node (node (lf 1409392645) (lf 15906218149) (lf 16174948559) (lf 3293461)) (node (lf 113809185431687) (lf 1482805) (lf 15504023779) (lf 3228003)) (node (lf 17593863946260) (lf 4362575925) (lf 132506789159081) (lf 117660629778496)) (node (lf 30239321546759) (lf 56629748359175) (lf 2023635) (lf 30239321546759))) (node (node (lf 2617434119) (lf 12819226767) (lf 14698569875) (lf 3227941)) (node (lf 3422740499) (lf 30239992635415) (lf 9003074085041038983332) (lf 92368640737296)) (node (lf 12550627475) (lf 1432179870104240182) (lf 1957999) (lf 12550627475)) (node (lf 819750800968704134) (lf 1035945575865442438) (lf 2023655) (lf 819750800968704134))) (node (node (lf 22541666164741) (lf 62125695639569) (lf 9076798002144061571222) (lf 3178801)) (node (lf 99516071190675) (lf 9076653868811560468630) (lf 9076870068535266164902) (lf 126454038577176)) (node (lf 12953329817) (lf 35738221944865) (lf 62129722499121) (lf 12953329817)) (node (lf 97318121824393) (lf 2703438) (lf 17248936127) (lf 97318121824393))) (node (node (lf 110511187370117) (lf 132504104607889) (lf 1827035) (lf 3293509)) (node (lf 10256777027746147745798) (lf 4094124083) (lf 7047258153) (lf 125355600674856)) (node (lf 10773348923201055662084) (lf 4899512325) (lf 974931) (lf 10773348923201055662084)) (node (lf 12483674284) (lf 7449731143) (lf 3227907) (lf 12483674284))))) (node (node (node (node (lf 155653) (lf 4094009381) (lf 16040730831) (lf 3326211)) (node (lf 7379454317793767399558) (lf 3959857203) (lf 14967038159) (lf 3162443)) (node (lf 118207768879239) (lf 12819341499) (lf 7047028777) (lf 109963242962996)) (node (lf 125906229469349) (lf 125907571875973) (lf 811091) (lf 125906229469349))) (node (node (lf 11074084997) (lf 4228259887) (lf 14027432081) (lf 3195163)) (node (lf 2951695242168969052172) (lf 29140413874196) (lf 57731139018789) (lf 3195245)) (node (lf 101715094462601) (lf 12953559227) (lf 7584194661) (lf 125357748158536)) (node (lf 10847144907794660253702) (lf 12027736546106405347334) (lf 1859795) (lf 10847144907794660253702))) (node (node (lf 11208302727) (lf 35737416622121) (lf 1761367) (lf 3211559)) (node (lf 14161207443) (lf 531454995955236886) (lf 4353927054535982596166) (lf 125353990062096)) (node (lf 12684796045) (lf 12953575611) (lf 16175194343) (lf 12684796045)) (node (lf 22542605918217) (lf 468418346611163204) (lf 16577650871) (lf 22542605918217))) (node (node (lf 40134926082057) (lf 132503030849705) (lf 14564384921) (lf 3244349)) (node (lf 12147925125) (lf 106115288719513) (lf 57731273498697) (lf 1572928)) (node (lf 10805780625) (lf 35738154827808) (lf 508966138500743216) (lf 10805780625)) (node (lf 8560081976655523119240) (lf 14027432133) (lf 1153058960070918334) (lf 8560081976655523119240)))) (node (node (node (lf 1204357) (lf 7315365933) (lf 8781650092566125265038) (lf 3293449)) (node (lf 9731940485) (lf 11289668611578937106450) (lf 122060287901856) (lf 3342667)) (node (lf 819738705199775878) (lf 16845856923) (lf 128108608659625) (lf 105565330604086)) (node (lf 125906229436549) (lf 125358017388676) (lf 2023669) (lf 125906229436549))) (node (node (lf 11074183301) (lf 4058562945784431820814) (lf 8855378520966094717072) (lf 3178785)) (node (lf 6493974569610265067656) (lf 9002857885867424759972) (lf 468429893160960036) (lf 3244399)) (node (lf 7969714099905612644488) (lf 12953559213) (lf 1639371844329701420) (lf 126458199326806)) (node (lf 127005338443943) (lf 118210990497927) (lf 16443547829) (lf 127005338443943))) (node (node (lf 11208417415) (lf 35737416605737) (lf 531476438915366934) (lf 3326247)) (node (lf 3556941843) (lf 135802102669479) (lf 131407277777095) (lf 92369177608216)) (node (lf 103364428988556) (lf 12819325111) (lf 16175194287) (lf 103364428988556)) (node (lf 468400752277372964) (lf 128107668971721) (lf 2056379) (lf 468400752277372964))) (node (node (lf 84122371432583) (lf 97318390276241) (lf 14967070875) (lf 3277119)) (node (lf 47830433718291) (lf 101716973658265) (lf 62129454243881) (lf 1884262)) (node (lf 29140078370853) (lf 9445602264933595545776) (lf 9445818464107210014928) (lf 29140078370853)) (node (lf 385069) (lf 15906480269) (lf 2105585) (lf 385069)))) (node (node (node (lf 1409359877) (lf 15906250925) (lf 1513271052884099088) (lf 3178773)) (node (lf 13758734477) (lf 12550856883) (lf 140751985574048) (lf 3318163)) (node (lf 13745439023113) (lf 4362575931) (lf 132506789388489) (lf 126456051843126)) (node (lf 30239724216359) (lf 43435608825863) (lf 2007219) (lf 30239724216359))) (node (node (lf 1543577607) (lf 12819226791) (lf 5839151123) (lf 3326241)) (node (lf 7674638256168252833928) (lf 9002857885867424645268) (lf 8707908163813707907236) (lf 3219847)) (node (lf 7969822190145161560200) (lf 35738356244535) (lf 130307497500845) (lf 131956831289446)) (node (lf 100617059360903) (lf 963883583378350214) (lf 7986798679) (lf 100617059360903))) (node (node (lf 22541666164743) (lf 62126769446957) (lf 122609976533143) (lf 3260715)) (node (lf 3556941829) (lf 9076653869361651925142) (lf 9076870068535266394310) (lf 109961363914776)) (node (lf 158331889188880) (lf 35738356260913) (lf 1080995317645164718) (lf 158331889188880)) (node (lf 97318121824421) (lf 8560262138234951729288) (lf 892989) (lf 97318121824421))) (node (node (lf 110512261111943) (lf 132503030833297) (lf 1826911) (lf 3178821)) (node (lf 47832446984211) (lf 864792845495894168) (lf 62129454227529) (lf 105564391079976)) (node (lf 55528088969221) (lf 9445602263833815416992) (lf 9445818464106941382832) (lf 55528088969221)) (node (lf 1433773) (lf 6376005711) (lf 3162371) (lf 1433773)))) (node (node (node (lf 2483200005) (lf 15906349229) (lf 14027448465) (lf 3211543)) (node (lf 95667176464518) (lf 29140480991253) (lf 1876069) (lf 3309923)) (node (lf 13745371906056) (lf 4362575917) (lf 1049465172316979368) (lf 125357211287616)) (node (lf 56628540153895) (lf 56630687948871) (lf 2023603) (lf 56628540153895))) (node (node (lf 4764917767) (lf 16040583343) (lf 119861130453138) (lf 3260709)) (node (lf 3025491222364862709779) (lf 34638307581975) (lf 1892455) (lf 98965710602256)) (node (lf 14698111123) (lf 1432179870104240174) (lf 62129856897103) (lf 14698111123)) (node (lf 1035923583082487942) (lf 1646665) (lf 2023639) (lf 1035923583082487942))) (node (node (lf 40133852209157) (lf 62126769446929) (lf 9076770979996205891734) (lf 3244337)) (node (lf 12147925139) (lf 106115288719541) (lf 9076870067985174806694) (lf 131951596797976)) (node (lf 1319065) (lf 292768064666468384) (lf 508967238281003088) (lf 1319065)) (node (lf 101716705222821) (lf 1695949) (lf 16846282943) (lf 101716705222821))) (node (node (lf 110512261111941) (lf 8855301943827497320616) (lf 14967038159) (lf 3342661)) (node (lf 10256777044238822162438) (lf 4228341811) (lf 57731139051561) (lf 126455112319016)) (node (lf 10773348927599370608644) (lf 6778560517) (lf 974899) (lf 10773348927599370608644)) (node (lf 1417261) (lf 5302181903) (lf 3252619) (lf 1417261))))) (node (node (node (node (lf 155655) (lf 3020201997) (lf 14966972615) (lf 3350935)) (node (lf 7379454317793767399556) (lf 3557187603) (lf 17248805081) (lf 3195211)) (node (lf 118209782161559) (lf 12685107355) (lf 108807456308923179341512744) (lf 125356405981236)) (node (lf 125905424130181) (lf 125907840311429) (lf 811059) (lf 125905424130181))) (node (node (lf 13221568645) (lf 7449485359) (lf 16174948553) (lf 3244315)) (node (lf 2951695242168969035784) (lf 32988905898004) (lf 59930162274341) (lf 3244397)) (node (lf 119309428007063) (lf 12685107381) (lf 62129722662957) (lf 126457259802696)) (node (lf 10847144912193109417990) (lf 118211393167559) (lf 1859763) (lf 10847144912193109417990))) (node (node (lf 13355786375) (lf 26941189333009) (lf 52232641372183) (lf 3227943)) (node (lf 14161240211) (lf 531458844581478422) (lf 4353927054535982596134) (lf 126453501706256)) (node (lf 87971266199692) (lf 106115691372719) (lf 132507192058063) (lf 87971266199692)) (node (lf 57727112241189) (lf 468414498119122952) (lf 2056315) (lf 57727112241189))) (node (node (lf 79790579942186610048679940) (lf 106114751783057) (lf 119311441666201) (lf 3162431)) (node (lf 810731505810817156) (lf 101717107875993) (lf 57731273498665) (lf 1638472)) (node (lf 12953329817) (lf 106115691389105) (lf 132507192107241) (lf 12953329817)) (node (lf 8560118005452542083208) (lf 15906513101) (lf 1153058959534047422) (lf 8560118005452542083208)))) (node (node (node (lf 1204359) (lf 11879686309) (lf 1712209) (lf 3178765)) (node (lf 11611021453) (lf 12282405043) (lf 140752388292768) (lf 3211601)) (node (lf 963853893275631750) (lf 9224227824150620029082) (lf 132506789404873) (lf 109963377180726)) (node (lf 810742502202318980) (lf 1630279) (lf 2056437) (lf 810742502202318980))) (node (node (lf 13221666949) (lf 11879702695) (lf 1728595) (lf 3211553)) (node (lf 7674566190327676371080) (lf 9002857885867424759956) (lf 486445941139210276) (lf 3285391)) (node (lf 7969822190145161576596) (lf 12685058221) (lf 132507057823949) (lf 131955757547606)) (node (lf 100616656707719) (lf 127007083520135) (lf 974951) (lf 100616656707719))) (node (node (lf 13355901063) (lf 26941055115281) (lf 531472590289027094) (lf 3162411)) (node (lf 29138736029701) (lf 105015642742935) (lf 131407277777063) (lf 98966247473176)) (node (lf 103364831641740) (lf 12819292335) (lf 16040911055) (lf 103364831641740)) (node (lf 468396903785332744) (lf 8560262142083443769540) (lf 16846119099) (lf 468396903785332744))) (node (node (lf 92918464454791) (lf 132503030833321) (lf 14698569883) (lf 3309887)) (node (lf 30238247673863) (lf 106115288604825) (lf 7047274569) (lf 1966192)) (node (lf 55528357437477) (lf 9445602264933595545760) (lf 9445818464107210014896) (lf 55528357437477)) (node (lf 483373) (lf 1062963875027648652) (lf 17248952513) (lf 483373)))) (node (node (node (lf 2483101701) (lf 12684992677) (lf 14027448521) (lf 3227925)) (node (lf 918828891648401540) (lf 12282388627) (lf 6913040483) (lf 3342687)) (node (lf 18143619768329) (lf 4094124085) (lf 132506789388457) (lf 131953610063926)) (node (lf 25841275035655) (lf 56630687899719) (lf 2056439) (lf 25841275035655))) (node (node (lf 2617319431) (lf 11745419407) (lf 14698602707) (lf 3178789)) (node (lf 1543675923) (lf 1499191) (lf 9003056068993060733092) (lf 83572547584016)) (node (lf 18924920850) (lf 35738356211759) (lf 131957301805228) (lf 18924920850)) (node (lf 127005875364007) (lf 1035941177416278150) (lf 7986798647) (lf 127005875364007))) (node (node (lf 40133852209159) (lf 35737416572945) (lf 9076798002144061571270) (lf 3309867)) (node (lf 10182836929063844724740) (lf 9076626847213796245654) (lf 9076870068535266394278) (lf 117657945423896)) (node (lf 158333969637400) (lf 35738356260897) (lf 1974385) (lf 158333969637400)) (node (lf 92919941079177) (lf 8560262142083443769480) (lf 8188166204) (lf 92919941079177))) (node (node (lf 84122371432581) (lf 132504104607913) (lf 23488880718) (lf 3195205)) (node (lf 47832446984199) (lf 1531963) (lf 62129454227497) (lf 109962437656616)) (node (lf 55528894341157) (lf 1613893) (lf 9445818463007429755056) (lf 55528894341157)) (node (lf 1532077) (lf 7449747535) (lf 3187075) (lf 1532077)))) (node (node (node (lf 4630683653) (lf 15906218125) (lf 14027432137) (lf 3277079)) (node (lf 113261375774854) (lf 33538661720085) (lf 59930162520133) (lf 3342691)) (node (lf 17593863946248) (lf 4094074925) (lf 1080992019110232232) (lf 126456722931776)) (node (lf 56627600613383) (lf 56630151012359) (lf 2056419) (lf 56627600613383))) (node (node (lf 4765048839) (lf 16040452239) (lf 679957) (lf 3309861)) (node (lf 10134659219) (lf 279253416822489110) (lf 57731273252903) (lf 100065222246416)) (node (lf 14698373275) (lf 1432179870104207406) (lf 62129856897071) (lf 14698373275)) (node (lf 1035927981531652230) (lf 44535120453701) (lf 2023607) (lf 1035927981531652230))) (node (node (lf 22541666230281) (lf 91882494649641645491191824) (lf 9076798002144061472918) (lf 3260721)) (node (lf 10268876933) (lf 101717107974313) (lf 1908841) (lf 1376296)) (node (lf 12953329809) (lf 35738289143856) (lf 508967238281003056) (lf 12953329809)) (node (lf 97318121808009) (lf 1794253) (lf 16040845503) (lf 97318121808009))) (node (node (lf 92919001391241) (lf 8855234388183685070992) (lf 1827031) (lf 3211591)) (node (lf 100615582834835) (lf 4228341787) (lf 7584161865) (lf 131952670539816)) (node (lf 99517413531813) (lf 1459221259681832964) (lf 1007715) (lf 99517413531813)) (node (lf 3288703013) (lf 7449862223) (lf 3260675) (lf 3288703013))))) (node (node (node (node (lf 141838207991812) (lf 7315234853) (lf 16040714439) (lf 3178761)) (node (lf 1155085) (lf 3959873587) (lf 17248755921) (lf 3244363)) (node (lf 118209782145171) (lf 16845873339) (lf 132506789404901) (lf 126455917625396)) (node (lf 99517413499013) (lf 112163609419908) (lf 679987) (lf 99517413499013))) (node (node (lf 11074117765) (lf 4228243495) (lf 14027399313) (lf 3277083)) (node (lf 88520417992841) (lf 103916265447589) (lf 486445941139456068) (lf 3309933)) (node (lf 119309428072601) (lf 106115557138605) (lf 7584194605) (lf 131954818023496)) (node (lf 100617059377319) (lf 127007486189767) (lf 1728691) (lf 100617059377319))) (node (node (lf 11208351879) (lf 62125695688745) (lf 531476438915366982) (lf 3260711)) (node (lf 1220629) (lf 105015777091751) (lf 4353900032388126785574) (lf 131951059927056)) (node (lf 103364831690900) (lf 12953575607) (lf 132507192058031) (lf 103364831690900)) (node (lf 26940786663433) (lf 468418346611163144) (lf 1007675) (lf 26940786663433))) (node (node (lf 79791760533807327459983364) (lf 132504104607919) (lf 14564270233) (lf 3211583)) (node (lf 1237015) (lf 106115288703145) (lf 7584161895) (lf 1753174)) (node (lf 12953329809) (lf 106115691389089) (lf 132507192107217) (lf 12953329809)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 1153056760510791870) (lf 8560118009301034123400)))) (node (node (node (lf 9798992004) (lf 12685025453) (lf 62127843434569) (lf 3244301)) (node (lf 13758505101) (lf 12550840499) (lf 140752388227232) (lf 3293521)) (node (lf 1253401) (lf 1548349) (lf 132506789404841) (lf 117659958689846)) (node (lf 1026915284316102788) (lf 47834058006599) (lf 2007267) (lf 1026915284316102788))) (node (node (lf 13221798021) (lf 12819243183) (lf 712787) (lf 3244321)) (node (lf 7674638256168252850316) (lf 9002839869819446395028) (lf 9003074085041039229124) (lf 3252619)) (node (lf 7969822186296669536392) (lf 864795044787683500) (lf 132507057823917) (lf 126459138850916)) (node (lf 127005875314855) (lf 127008023109831) (lf 974935) (lf 127005875314855))) (node (node (lf 13356032135) (lf 62125695672361) (lf 531476438915268630) (lf 3195179)) (node (lf 1677893637) (lf 7010591510958326464662) (lf 128108608413863) (lf 100065759117336)) (node (lf 1318945) (lf 864796144299327662) (lf 16040911023) (lf 1318945)) (node (lf 468400752277372936) (lf 7969930299079227113608) (lf 1007725) (lf 468400752277372936))) (node (node (lf 92919001325703) (lf 106114751766673) (lf 16846119067) (lf 3326271)) (node (lf 47830433718279) (lf 864792845495992488) (lf 7047274537) (lf 98967321215016)) (node (lf 29139809902597) (lf 9445602264933595480224) (lf 8892402629997261095088) (lf 29139809902597)) (node (lf 483375) (lf 1695823) (lf 2105537) (lf 483375)))) (node (node (node (lf 4630585349) (lf 11611185293) (lf 132505178595529) (lf 3277077)) (node (lf 96216999387271) (lf 12550824083) (lf 194620404039779) (lf 3162467)) (node (lf 18143619751945) (lf 35738221977645) (lf 128108474212521) (lf 109964048269376)) (node (lf 56628003282983) (lf 47833655336967) (lf 2023651) (lf 56628003282983))) (node (node (lf 4764803079) (lf 16040452263) (lf 14430134419) (lf 3195173)) (node (lf 1812127763) (lf 34638307680279) (lf 9003074083391570215076) (lf 1179664)) (node (lf 18925174811) (lf 11732417495893935570990) (lf 130307430383788) (lf 18925174811)) (node (lf 127005875298439) (lf 1035945575462789254) (lf 7986667575) (lf 127005875298439))) (node (node (lf 40134925950983) (lf 62126769446953) (lf 8191327264458147414166) (lf 3326251)) (node (lf 10268876947) (lf 9076653869361651826838) (lf 9076843046387410583718) (lf 125354526933016)) (node (lf 10805780625) (lf 35738356162593) (lf 62129856946225) (lf 10805780625)) (node (lf 101716705222823) (lf 8560262142083443753096) (lf 17249034479) (lf 101716705222823))) (node (node (lf 92919001325701) (lf 132503030800529) (lf 14967070935) (lf 3227973)) (node (lf 10256632912558071889926) (lf 4228358203) (lf 7047258185) (lf 117659019165736)) (node (lf 10773132750418941878276) (lf 6778593349) (lf 1007735) (lf 10773132750418941878276)) (node (lf 1532079) (lf 6375989319) (lf 3195139) (lf 1532079)))) (node (node (node (lf 4630814725) (lf 8707709976289488437388) (lf 132505178579145) (lf 3293463)) (node (lf 2951623176328392572936) (lf 32988906012708) (lf 59930162520101) (lf 3228009)) (node (lf 17593863929864) (lf 11658630518499585720364) (lf 1080992018976014504) (lf 131954281152576)) (node (lf 56628540203047) (lf 56630687883271) (lf 2056403) (lf 56628540203047))) (node (node (lf 9597689991) (lf 8781505959783715618958) (lf 565269) (lf 3326245)) (node (lf 14161191059) (lf 531458844581576742) (lf 56631493189671) (lf 105562780467216)) (node (lf 119859250946194) (lf 1432179320012849198) (lf 62129856700463) (lf 119859250946194)) (node (lf 1384489) (lf 40136939708425) (lf 16577781975) (lf 1384489))) (node (node (lf 40133852274697) (lf 106114751783081) (lf 9076798001593970114710) (lf 3227955)) (node (lf 12147957909) (lf 101717107974297) (lf 62129454243941) (lf 1474612)) (node (lf 1319057) (lf 35738289143840) (lf 4169459615997977296944) (lf 1319057)) (node (lf 6789194545579406164104) (lf 1794255) (lf 1153058960071049438) (lf 6789194545579406164104))) (node (node (lf 110511187435657) (lf 1466419) (lf 1827023) (lf 3227975)) (node (lf 118207768879251) (lf 8254906427) (lf 7584161833) (lf 100067638165556)) (node (lf 125905692598437) (lf 125907840344261) (lf 1007699) (lf 125905692598437)) (node (lf 4094042157) (lf 6375989263) (lf 3293443) (lf 4094042157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd638984e70e29 0xb3e167859b05ad 0xaa615485930565 0xace0718187065a) (w 0xaa216bc28d05a5 0x112a2c9c0e30302 0xd240fc4737885e 0x17bc24943438686)) (q (w 0x113c2bc84488e73 0x113e1f480948893 0xa0439dc0d10541 0x131c2c282c28e7b) (w 0x12cc2c784b88e7f 0x166c2d284d48967 0x16642cf85de8973 0x534182813e8e83))) (q (q (w 0x161c2254743828a 0xa0416047458af6 0x1d262dd84588e8f 0x115e22b859908b9) (w 0x6f21d2c47b074a 0x191a22ec233058e 0x125426146478d5a 0x1d362f7848c8e97)) (q (w 0x1d3e23184670e41 0x1d4637982e50e15 0x1d4417182ed0de1 0x1b2c17086d08ea3) (w 0x1c5a3a9c7510d9e 0x119c372475588ce 0x1d661d584568eaf 0x1acc311475b88fa)))) (q (q (q (w 0x1d7630d80f88c47 0x124a3afc26903f1 0xa041514493884a 0x1806300861e8ec3) (w 0xf6432a86930d11 0xeac007461f83e2 0x1d960be82a88ec7 0x195a3b3c33105a5)) (q (w 0xb4a32bc1f10c0a 0x161425547698b7a 0x1db619883608ed7 0x1bbe37782e50dfd) (w 0x1bbc17582df0de1 0xf4c1f183d48ddf 0x1dc610681f88edf 0x1b5a3b9c42f0881))) (q (q (w 0x7e23bac6db09e2 0x148c36b47778696 0x1d6623b87588ef3 0x1dee2cc85a705a9) (w 0x11023bec5bd05a9 0x19540f8477f8b0e 0x10e409d84708cab 0x40c07f800e8277)) (q (w 0x1e0e2e182d48f03 0xd8a03fc07f0255 0x374099478584b6 0x17362e685a88f0f) (w 0x1ad23c4c5870541 0x1abc2fc478b80c2 0x1e3e00386510f1b 0x12bc25a82190a69))))) (q (q (q (q (w 0x1c3c686868f23 0x1abc343478d87b2 0x1e5614082be8f27 0x180a3cbc08f0159) (w 0x17242d446038c0a 0x1e662c184a68c0b 0x72a3cdc2930b51 0xa4c0fc479d82e2)) (q (w 0x1e862c184408f3f 0x1e8e0b884fb0955 0x1c5a3d2c34106d9 0x111a3d3c71b06ee) (w 0x148c38a47a98b6e 0x10bc3d447ab8e22 0x100429883e08f53 0x15aa3d6c5730ada))) (q (q (w 0x14dc3d7c5730426 0x172c0fc47b18ad6 0x1ed629385d48f67 0x17e62fd85f9000d) (w 0x17322fdc4fb0789 0x18c2fd47b7886a 0x1c441bb870c8bf7 0x1eee01783888f73)) (q (w 0x7e23dec28d0555 0x3443b047bf8356 0x1e3e3c781f08f83 0x7c23e1c1890f79) (w 0x161415f46518ca2 0x1f1e2be84a68f8b 0x7e2343c68707b1 0xc940fc47c98642)))) (q (q (q (w 0x13cc1e147cb865a 0x14cc25847cd86ee 0x85610a82ac8f9f 0x1ae23e8c0d10545) (w 0x11023e9c06300be 0x17cc00347d586ea 0x3c422645f38bea 0x3b408e45f58b6e)) (q (w 0xb142bd82bc8faf 0xb1614082c2857b 0x17522bdc6b10c41 0xcba310c527063a) (w 0xd2c2f44305860a 0x1f660fb85cb0372 0x1f223edc0810265 0x53c24747c9864e))) (q (q (w 0xa8c2c284a88fbb 0x15cc1f2856c8fbf 0x15b611a809c87cb 0x14060318501039d) (w 0x1f223f0c063039d 0x1f8e1b8836d04ca 0xdb41b9826f0685 0x1f9e20883c68fcb)) (q (w 0x43600580090219 0x9f23f4c54f03f1 0xdc41b68231041e 0x1fb623d84548fd7) (w 0xdb4107832303f1 0x11dc22a47ef86e2 0x8341544477886a 0x11f42f147f186e6)))))) (q (q (q (q (q (w 0x1b023f9c5c3068e 0x7e23fac06300ba 0x19d23fbc3230656 0x5841b946758d66) (w 0x13402782d48ff3 0x1ff60b482a88ff7 0x13523ffc583098d 0x99c1b848018932)) (q (w 0xdcc1a287f69007 0x1fdc3d2480586e2 0x2014138826703f2 0x1e1e03c87868f4b) (w 0x177a403c5230ba9 0x10441e448098a72 0x203611683709017 0x7e23ffc7ff0899))) (q (q (w 0xd1c168480f8682 0x13442f448118b7a 0x1ff606387fc9027 0xb5a3f9c5ef0fe5) (w 0x13bc39248158b7a 0x12c0dc48178a06 0x113240cc233059a 0x8bc3b8481b872a)) (q (w 0x207602284d68ee3 0xd0a40fc5af0e6d 0x136c28e4821864e 0x163c2d282aa9047) (w 0x209e2dc84d6904b 0x16962c785a5055d 0xd0c1b882310bc1 0x180e30180069053)))) (q (q (q (w 0xf22415c47d08ad 0x10442b1482d80c2 0xd1440682d0905f 0x20c60db82d4901b) (w 0x1dda419c4270161 0x62c1574777869a 0x8dc16848358b56 0xb5c11982d4906f)) (q (w 0x12542624839851a 0x20f62e082d69077 0x1d2210ac215055d 0x954363474988fa) (w 0xc1c2d446c784ae 0x20fe11682ce860f 0x131a420c77705ad 0x16f44204843892a))) (q (q (w 0x1ad412c86da9083 0x20561a38814908b 0x2aa423c7b30bc1 0x1782424c043008e) (w 0x20fc1b8484b8b42 0x96438f483f868a 0x152c3d9484d8d7e 0x19da427c5e70bc6)) (q (w 0x1e4e1be83d90f26 0x9c41b948518a46 0x167425b4853864e 0x17942ca85e690ab) (w 0x9c10b818e8bcb 0x113e014844e8bcf 0xe922b6c0470ad9 0xb6c40a43a588c2))))) (q (q (q (q (w 0x1d6e230875a902b 0x1a40dc5b31035 0x17dc00345ff8bfe 0x1e2fe80068bef) (w 0x7c22fec64d03e1 0x194c0f8464d8c9e 0x193e32f828a83e3 0xf62145c6610515)) (q (w 0x1a141ec46538d06 0x198634483d88cbf 0x125a1ecc68b07b1 0x1a7424b46838d32) (w 0x1a2634d84968d0b 0x199224bc697092d 0x1ac432046658d62 0x17f635885fc8c83))) (q (q (w 0x125a329c6b10ca5 0x1acc31b44978d62 0x1a2e35986a28c6f 0x19322fbc6b30bed) (w 0x1acc32f464d8d66 0x185635786148cbf 0x191231cc6af0c71 0x1abc33b46458d5e)) (q (w 0x19fe357867e8cef 0x193a34bc6af0d3d 0x1abc341464f8d5e 0x18ee356863a8d07) (w 0x1a32ec6ad0cb9 0x1ab40f840078d5a 0x182e349860a83e3 0x1862308c6930c21)))) (q (q (q (w 0x1a4c31846198d26 0x19e634986788c63 0x17fa347c6930d1d 0x1a4c33045ff8d26) (w 0x19be338866e8cc3 0x18a231fc6710c7d 0x19c432546298ce2 0x18ce33886328c97)) (q (w 0x3a338c1710fbd 0x12b2349c10101fa 0x1dac14f469982e2 0x13e4391469b82e2) (w 0xa0c3c7469d8a06 0xa840b7869f850a 0xe0c1eb46a3854a 0x135a356c513084a))) (q (q (w 0x1ac60d786af8b82 0x1ace29684210ad5 0x11e43b5c47f07c1 0x215e14082a08fbf) (w 0x20ba3b4c7770ed1 0xf5242cc25b0a46 0x17e242dc4250a32 0x112c2248433072e)) (q (w 0x1c2427887048867 0x1c4427887148893 0x1ba427b86e48897 0x13c427e872290bb) (w 0x1384278873290bf 0x218e20c848890c3 0x13f4417486588fe 0x96402e81d0905f))))))) (q (q (q (q (q (q (w 0x994137880e90cf 0x2aa407c37306da 0xaaa434c22f0472 0x179c0a6402b8056) (w 0x1dfc15045e78552 0x65c0ce878e90d7 0x21be0c881ca90db 0x21c6137826503f1)) (q (w 0x4d2439c0e90bf1 0x66c41d40b7816e 0x1934333833e90eb 0x47415d81ce90ef) (w 0x21ee12b836290f3 0xb0243ec1110581 0x2206074887f8512 0xcf2441c1350601))) (q (q (w 0x1b8219cc33903de 0xb6c3de433d868e 0x221e24e8588910b 0xf22444c19b098d) (w 0xb0a445c06306ee 0x57435b488d8332 0x223e1fe855a82bb 0x129a439c0ed10e5)) (q (w 0x3242fc48918a46 0x22560f8866a9127 0x226617b88978676 0x162244dc33106dd) (w 0x17fc31e489d850e 0x22862dd85e8913f 0x1b92451c65f0d19 0x17f432c48a586ee)))) (q (q (q (w 0x74256465984ba 0xa3416d82ac914f 0xbec32786509153 0xdac193884e9157) (w 0x22b62f682db068e 0x22be0848107001d 0x47a458c03b098d 0x12a2459c059019e)) (q (w 0xff426148b5892a 0x22c601c88b0916f 0x15ca45cc331057d 0x125425348bb8a86) (w 0x229e0b988a6894f 0x1aa2449c8930d0d 0x125445848bd8cae 0x16b442148bf8b5a))) (q (q (w 0x230603183c69087 0x230e2e7849f0b11 0x3a3e3c7c70ba9 0x174c256402f805e) (w 0x231e031811e918b 0x1f5a464c0c70561 0x6c0e648cb80a6 0x16ec2a184d8919b)) (q (w 0x1c5413c86bc919f 0x1984353852a84f3 0x90c125865491a3 0x23562d8887491a7) (w 0xd1c4568271109d 0x134a456c5ed0b7a 0xea42a1845f0b46 0x16742f448d78a1a))))) (q (q (q (q (w 0x233c46b84d31032 0x233e1d485bf0a86 0x235e2f68343109d 0x9c41338343108d) (w 0x143446748478bda 0x21d41fc84c6919f 0x66c2da849509ca 0x23660ca81ce90eb)) (q (w 0x236e138826703f1 0x117a46ec5a1055d 0x238607388df871a 0x238e22f85a309ad) (w 0xf32444c5b51111 0xab2472c3d5004a 0x8ec2a9402b8056 0xeac084845691cf))) (q (q (w 0x23ae21b800e91d3 0x23223d8c5490f61 0x19e435348c9861e 0xafa476c52b06fa) (w 0x23be2da8335033e 0x21cc478c1a10585 0x23ce32a86510bfe 0x2ba47ac34d05a1)) (q (w 0xd8a010c0b10042 0x16d4479425184a2 0x23de18c85d491e7 0xeca47cc4070769) (w 0x114e026840508a6 0x23ee003861d01ed 0x4ca47ec071001d 0x1fc247fc07901c2)))) (q (q (q (w 0x1fc62f78343064e 0x20c2480c473088d 0x148c3e348318b82 0xd1c41f87ee9207) (w 0x150c42347ef8bde 0xddc1e2483f8b72 0x2076021881c908f 0x1162482c52d0ae9)) (q (w 0x20a43fb4907820a 0x85442048298656 0xe442614909851a 0xd0c1b6490b8a76) (w 0x1bea487c853121b 0xdf2488c6f509da 0x12c2489c5f30ce6 0x12c248ac52f0312))) (q (q (w 0x8ec41b49178932 0x246606d800e906f 0x6ea2d9c5b30e6d 0x3bc301491b8096) (w 0xf64219891d81d6 0x18e434344338d0e 0x178c41b87b2923f 0x6ea490c7770bca)) (q (w 0x10942ba4923845a 0x1f0e19687c2924b 0x1582493c0e31069 0x137c254492984b6) (w 0x38c48c44df892a 0x24b621284909257 0xc243b8492f88c2 0xb02498c37306da)))))) (q (q (q (q (q (w 0x1222499c2810b62 0x123a49ac42508c2 0xe9c26949378852 0x24e62dc854d074f) (w 0x24ee17581830551 0x24f62dc85430bbd 0x122a49fc0910e85 0x17924a0c47b082a)) (q (w 0xf124a1c54908fe 0x24c415449458a06 0x251e29c84c29263 0xc2e18583090bc5) (w 0x11624a4c161091d 0x1cf24a5c455009a 0xe1c25a494d8632 0x177c47385e2929f))) (q (q (w 0x16c42c082c091cf 0x12640d8882692a3 0x167c4a54827875a 0x107424549538b2a) (w 0x10741bf83ce92ab 0x256602e811e92af 0xe961d2875907c1 0x1ab23acc47d0911)) (q (w 0x255c1d246ad80f2 0xe9603881030756 0x11c21d5c21d0a69 0x10d44abc4790b92) (w 0x1ed618d87b492b7 0x252a4aec21b0a69 0x95c2b0495f886a 0x258e18c829e92c3)))) (q (q (q (w 0x15ca4b2c0df0259 0x6fc28d4417882e 0x25a62a4857292cf 0x25ae0ac80df028d) (w 0x25b621a848108b1 0x4c21ebc42507ad 0x170c16c496f80e2 0x25ce0d782d492e3)) (q (w 0xaba4bac4370e91 0xaba4bbc28d0b56 0x25e62d5818301b2 0x6924bdc0810261) (w 0x85c0c6497d8c8a 0x104c3478648831b 0xb740c18976842f 0x23941f3838a8d1f))) (q (q (w 0x10643d8497f879a 0xb0a3d8c5eb07b6 0xec447547458e8a 0x23ae2df845708b2) (w 0x1e3a4c0c08f0289 0x23bc1618333016a 0x97c3af48ef857e 0x260e2e082d08ebf)) (q (w 0x134a4c2c42f0899 0x17043cd49878b72 0x13662dc84d88f37 0x126435849898a86) (w 0x13a6274890a8d63 0x242e06580d30c05 0x262e20a841d07c1 0x263627684fd0e65))))) (q (q (q (q (w 0x11da34fc69f0541 0x7c47d498f8b76 0xa841528281050a 0x118c22b4991887e) (w 0x14cc25b4993820a 0x1ac628586b0932b 0x18e407a888d02f1 0x223632a86510bfe)) (q (w 0x265e11e84090aa5 0x20a44ccc5a11019 0xd1c2f7836d0fee 0x1132414c5bd05c6) (w 0x266e07a82c3007a 0x264a4cec3f10745 0x6d4400499f88fa 0x17040da88f49003))) (q (q (w 0x26863d985a891eb 0xe1a4d1c5a7055d 0x167c22f49a587ce 0x26a629585d4934f) (w 0x214c3e483431005 0x101c1d94803921e 0x1bc094485389aa 0x152420b490f8202)) (q (w 0x26ae14982d0882f 0x1f6a249c4670925 0x20409547db88ce 0x20062e08800935b) (w 0x1e524d7c38d07a5 0x10a424849b18b62 0xfac1d549b382c6 0x21962f588648757)))) (q (q (q (w 0x22fa421c4e11085 0x16ac3e148bf89c2 0x250623089408f87 0x25aa356c4670d59) (w 0x57c4c0496b8652 0x25e617589789303 0x2162487c2e5121d 0x138445a485989e6)) (q (w 0xe9623283a4936b 0x200a445c4fb1115 0x56441448038bda 0x224627888909053) (w 0x266a4c2c5af1309 0x5843f7499b8b6e 0x24862de89208fdf 0x2123a2c5b70e89))) (q (q (w 0x25e2041c0830012 0x139446a40858522 0x13bc27c872e8523 0x25e60b8876091ab) (w 0x1b4a488c8171221 0x15023c5c7f50f16 0x150635586510a4a 0x11a2355c5eb126d)) (q (w 0x1fd6246848f084a 0x24de17b82f9057d 0x88c3e2c7c50989 0x3c408d49b7844a) (w 0x11f423189b29373 0x26ee2c282a29367 0x3ac4dec39b0f19 0x11d22d9c5b3088e)))))))) (q (q (q (q (q (q (q (w 0x26fe32f86918d22 0x27062dd843508bd 0x270e07982890585 0x27162f9861301a9) (w 0xe3c3d483f3078d 0x271e0fe817a8f53 0x272607f80d90259 0x1c9a3a2c0f10e89)) (q (w 0x217e42f873109ee 0x1fa62dc87e909b5 0x3c407980f51389 0x16ec23e845e9397) (w 0x273e210848e939b 0x274620a847f091d 0x19c24e9c47907c1 0x54412849d581a2))) (q (q (w 0xafc01c80f884a3 0x13c22b40f98582 0x11422b49d78096 0xea423b49d98082) (w 0x1a041d144778b7e 0x1cee141873a93b7 0x2776211841b07c1 0x131a4efc07d0d79)) (q (w 0x17cc30349e18732 0x227e44f81788c0f 0xd7c1b1833311a5 0x1fe63fb87f893c7) (w 0x279616185850989 0x10dc2e1810708b1 0x87410d814c93cf 0x27ae16f883893d3)))) (q (q (q (w 0x27b608189d90255 0xa7c150801b113d 0xed42a1842a913f 0x7f434f49ef8802) (w 0x47c15280ef002a 0xb743de49f18232 0x27d605a89c493e7 0xb3c3b481a70f3d)) (q (w 0x38416f88348ed3 0x25ce2e0897293ef 0xa042db80f10581 0x27ee29184ac93f3) (w 0xe8a4fec50709a9 0x73a33fc6870cfe 0x66c15f49ff8336 0x46a500c5ad0502))) (q (q (w 0x66c3a24a0381a2 0xb4448d82d28e8b 0x28162dc85e09237 0x276a02ec05d039d) (w 0x161c2fa49db8c06 0x4140984a078586 0x282e2f5856a9413 0xb423bdc77b08b1)) (q (w 0x111415e4a0d851a 0x82c2544a0f9086 0x17dc3ae4a118406 0x181e30380668ebb) (w 0x1ffe1cf80f50ffd 0x1d12509c6390ca1 0x7423a2c19b141e 0x14f430f4a0f80c6))))) (q (q (q (q (w 0x148c0b884de942b 0x285e068886a89bf 0xa7a50cc05b10e5 0xa1c15f4a1b8506) (w 0x3441bb886a943b 0x22fe45f85fe943f 0x28860b6824b03a1 0x46a451c8a30825)) (q (w 0x12aa511c0eb0192 0x210a512c17306f6 0x462513c19d073e 0x193c2c44a2990e6) (w 0x176113805c8c9f 0x17e2515c4270915 0xd72516c6510332 0xcc42f24a2f84ae))) (q (q (w 0x28ce16e82d69463 0x224251ac0f1103d 0xd7251bc49506ee 0x1dca51cc31b04a6) (w 0xd45034a3b86ea 0x4da503c0f1006e 0x190a05dc0bb05fa 0x148c2ad41378c9a)) (q (w 0x4de09b81a285fb 0x131251ec061078d 0x278251fc2270452 0x70414f49e1833a) (w 0x2906140835d0f2a 0x3e607c80070c39 0x5c41bb89bb0f45 0x26ee23289ac8f47)))) (q (q (q (w 0x1582521c0d30bf1 0x19f44ce83a307f2 0x111c07580ef0bee 0x46a522c42f0e6e) (w 0x73a523c05301de 0xe8c01b8a49807a 0x19f448e844d0747 0x1582525c65f07b2)) (q (w 0x292c526c3fd07e6 0x111c01d89f49497 0x293e21785af103e 0x2946009817303a1) (w 0x29162178a4b1489 0x292e39b83f70899 0x89c17b82030ca9 0xd8c0e781d10bfe))) (q (q (w 0x44408980ef06c2 0x29341cf878c94a7 0x16bc5298737089a 0x95c06480cf085e) (w 0x180c1cf844c94ab 0xcc4c24a57923a 0x6760ce839f039e 0xa2c17d82f906b9)) (q (w 0x11341fb86868517 0x10bc2d78a530e6e 0x33c2fc80c9019e 0x292a0cec19d0192) (w 0xbec343835f0222 0x19542e383130b12 0x33c21785ff0bf2 0xe6c45b42f98192)))))) (q (q (q (q (q (w 0x10bc52b83d90b66 0x22de1fb89be8b67 0x295e39b8a4b889a 0x10bc2d785b301d6) (w 0x11041bd8a27092a 0xf422d9c6eb085e 0x17441ae4a59884a 0xa2c0d28589044e)) (q (w 0x12842fb85ff0c86 0x46c0e781d101de 0x296e1bd842f1446 0x128432a82270395) (w 0xbdc2e8831b0b12 0x17fc1b083630516 0xe3422680eb022a 0x296c028805314b2))) (q (q (w 0xdec1ba85af0a1a 0xa2e25d842f0882 0x16bc1458a450dd9 0x11041bd83770532) (w 0x1752145c4bb085e 0x6942e381cd094a 0x17dc2ff86430caa 0x46c08f80ef06b2)) (q (w 0x90c125837b1446 0x127417d85889447 0x171c18985d506be 0x3ac08a85ff0caa) (w 0x14c52c838d089a 0x16bc2868a2300a2 0x10bc220837b06ea 0x1bb4121824b0976)))) (q (q (q (w 0xa2e2d9828b04ae 0xa2c21788a50881 0x90c17c428b8dba 0x1254513819d0496) (w 0x29220cec28b0b5e 0x2474301844d00a6 0x11341fb83a285f7 0x1a04529842f0e6e)) (q (w 0x33c21785af05f6 0xe3c1ec43a38192 0xbec1d183770bf6 0x324067842f0b5e) (w 0x127c18985d48747 0xbe432881cd0afa 0x17e42fb8643034a 0x324067811301de))) (q (q (w 0x16bc52b82430496 0x224a1d1c3a3085e 0x127e1fb80cf072e 0x1b74145819d0745) (w 0x66c4e1878c833b 0xddc1bd8a070cfe 0x17d41fb84411372 0x16bc0788737085e)) (q (w 0x19440b689b48517 0x17e419983350a82 0xe8e51387450522 0x33c1fb849f13b5) (w 0xd5c0e7449f8192 0x232c0cc8053057a 0x33c06483a3093e 0x10bc2fa83f70516))))) (q (q (q (q (w 0x1b742d780f10e6e 0x2054370419d833a 0x39c0ce86e30747 0x8840d24541903e) (w 0x194a2d9c1cd03a2 0x39c1d145fb87ee 0x16bc1d1c3f7089a 0xf40e64893885e)) (q (w 0x3bc029844d007b 0x26d60ce86e2914b 0x16bc21783a3137d 0xcea1d1c541136a) (w 0x17dc11482870cce 0x289c3a282910586 0x33c2d780f10336 0x225a148c28b0192))) (q (q (w 0xa1c0e7816d0446 0x266c02988a5057a 0xa2c148849f0332 0x3c439b842f0bea) (w 0x1b740ce83a30b5e 0x220414480ba833b 0x281c1ec86290c06 0xfdc22089b906f6)) (q (w 0x3c439b842f0bea 0xe3c21940bb8b5e 0x3bc075828b9226 0x171c4d44291888e) (w 0x194c30f86a10677 0x65c12b824b0747 0x22cc0e681d106b2 0xe6c4898017003e)))) (q (q (q (w 0x171c2ea4433872a 0x1506295864d093f 0x190c12b824b0d16 0x16cc0e883590442) (w 0x5c00f88b3039a 0x110437184330522 0x3c421785af088e 0x10ce40f80ef01d6)) (q (w 0x5ec0e781eb0349 0xd6a0d2c5b3138e 0x7b40f58203067e 0xbe21adc9c702f6) (w 0x7440cb84bf0496 0x694371835b039a 0x17fc32186670c7a 0x33c08881130bee))) (q (q (w 0x3c40ce82990866 0x111c40f80ef01d6 0xdba17cc42f0b5e 0xd6e19e83290bde) (w 0x10ce0e8814f0482 0xa4400b801f1166 0x16bc40f80f10882 0x26f40d24291885e)) (q (w 0x17dc2ff86430c7a 0xbe414880cf0226 0x111c07880eb01de 0xa6421785af103e) (w 0xfcc1ec4291833a 0x3ac48e89131182 0x2dc18042f9888a 0x1a842bd85fd097f))))))) (q (q (q (q (q (q (w 0x16142be85d50a56 0xd5c1d183fd0986 0x1b8c1ac82570496 0x73411084450b5e) (w 0x22cc00b801f03a2 0x6742208a4705f2 0x15023a2c291085e 0x1b8c1ac82570496)) (q (w 0x1d142d986430d16 0x73411088b301e2 0xbe400b801f03a2 0x11040ce8291148e) (w 0x7c4598433085e 0x67407882f9002e 0x10bc2208a470522 0x18c02c87928867))) (q (q (w 0x10cc226811b07ee 0x67421785af0882 0xc4c19d44338522 0x294c469824b0677) (w 0x69435386e314aa 0x17dc32185ff0c7a 0x3c407780cf0192 0x67421981130532)) (q (w 0x1a462fb86908a83 0xaa42af82db04f1 0x2940b4817b040e 0x534120808703a2) (w 0xff4194816106b6 0x3c414c83d907e6 0x17fc301863d0a82 0x33c0638291033a)))) (q (q (q (w 0x44c08880ef0192 0x271c45240878866 0x29631f82fb0c06 0x324052869508e9) (w 0xfdc14c819d019e 0x10bc2d78087089a 0x692043c4330522 0x17dc2ff86430c7a)) (q (w 0x7344e381ce814b 0x5c1df89128227 0x5c1df8792833b 0x9e6226811b07ee) (w 0x1cda043c0870db9 0x9e6217844104f2 0xa92148c3f70d21 0x27540b882fb8ba6))) (q (q (w 0x3ac145835b8dbe 0x16bc223881f01de 0x1b7a145c42f0882 0x7443718359054a) (w 0xa2c00b801f1166 0x1b7a219c42f0882 0x21c219847581a2 0xa2e23a828a8867)) (q (w 0xbc42a0c5bd05b1 0x9fc187833d06d2 0x90436f87d1054a 0x7c0e681d10322) (w 0x1644598441029e 0x3c4219828b019e 0x21c217881f01ce 0x291c17c428b821e))))) (q (q (q (q (w 0xd6c13c842f0882 0xbe614580870b5e 0xbe617c808708e9 0x16ca043c0870dbd) (w 0x19341fe86430986 0x7340e882210c3e 0x161414181ff06b7 0x74404387d1054a)) (q (w 0x26e408d801f088a 0x406780590882 0x10bc2d7828b05f2 0x1baa145c6dd010f) (w 0xb7c14682d30b82 0xda614586c885f3 0x2592219c2df1081 0x1434375455f85be))) (q (q (w 0x1bb42338425079a 0x8a441d46918dca 0x234c1ae833f032e 0x162437185c70ba2) (w 0x198433786030172 0xec24a839b07b2 0x157e0ad855e8d2b 0x124a39bc7550e16)) (q (w 0xcb42f3474582b6 0x10cc0ad80df1077 0x1d1244bc70d05be 0x157c38a47458bd6) (w 0x258444b84670e8a 0x1cdc33f83f107f2 0x39c21785af0d2a 0xddc1bd849b0076)))) (q (q (q (w 0xe6c17e86908abf 0x180c1ec83f107f2 0xe341ba855f01e6 0x10bc2d784470076) (w 0x1b7c1bb837b103e 0x157e217844106d2 0xba406f83290bcd 0x157c36486df02ca)) (q (w 0x6922afc49b0516 0x194c34386350c8a 0x18d432581a48d2b 0x1df20d2c4970d0a) (w 0xb7c484464b85be 0x1c2c2d580df0e6f 0x72a380c7010e36 0xcfc0f5822702f6))) (q (q (w 0x171c2e888d306ba 0x199424b863f0b12 0x2e4339867b0cf2 0x1e4c489837d0736) (w 0xc4c1d147458076 0xc4c24f43a38c3e 0x1a2c19d864c8efb 0xe6c2d986430677)) (q (w 0x88412582570746 0x5c00f81d1039a 0xefc1ca86948d17 0x1c043458745071e) (w 0xec073842f0b5e 0x244c00f81cc8d2b 0x1d160ce83950336 0x225e1bc838f0f19)))))) (q (q (q (q (q (w 0xfe437189610d21 0x1d1444b867f07e2 0x11041ba869501e6 0x16bc223803b071a) (w 0x157c364881f085e 0x3cc44b467f8516 0x17bc49846918076 0x56c06f896b0652)) (q (w 0xb8c3f7469585d2 0xdc2171c6950dfe 0x17bc34ac3731042 0x1b7c3a2c2e902ca) (w 0x7c0e882410fdf 0xb8c07986911226 0x16bc223803b01ce 0xb8a348c81f085e))) (q (q (w 0x19fc348819d01e6 0x1104073828b0d92 0x10bc2d784470076 0x187a2afc55f103e) (w 0x194233fc39b032e 0x6dc26b469192fa 0xd041a281f8914b 0x2332169c2d30683)) (q (w 0x6c0e843458026 0xa3432548cd8026 0x1ddc4f485709213 0x1aac2f582d90bba) (w 0xa342de842902be 0x177636786b50db6 0xf22498c1911211 0x1c344b2c38f1146)))) (q (q (q (w 0x1c540ad85eb0926 0x95c0c885dd1262 0x23340e6824104aa 0x31c52780130036) (w 0x111c40f80e7087e 0x1b922eec42f0b5e 0x1bb4249c5eb0926 0x1b244b2893182b6)) (q (w 0x4c466825504ae 0x16bc223843f149e 0xfe42ad4965885e 0x914328496b87e2) (w 0x5ac18b82a492fb 0x5ac0ff82a49353 0x741bb80a4936b 0x109428983cc814b))) (q (q (w 0xe542d943cd88ce 0x28c30349c7877e 0x824511c1d113ab 0x19142d941ff83fe) (w 0x734328867f0413 0x150c24c89868cff 0x225c4894a278a0e 0x19c2522c16f02e2)) (q (w 0x190c4e389130ba6 0x111c01d84410bee 0xa9440f842f0b5e 0x26d4110867e938f) (w 0x271c00b81cd03a2 0x110452282a30506 0x10bc2d784470076 0x198434449b5903e))))) (q (q (q (q (w 0x125a4e3c38f072a 0xdf43c986730736 0x271e2e88589138e 0xa8c1508171085e) (w 0x11044da8003050a 0x157c21785af088e 0x93c1238650936b 0x936126897c948b)) (q (w 0x1c4436b88290e35 0x88430381cc92fb 0x9362fc8651049a 0x292303c3151435) (w 0x972052c395077e 0x27540e743bf813e 0x21b412681ca93ab 0x1a642e9869a90db))) (q (q (w 0x34c47d4699887e 0xec4da80b50516 0x207c21785af088e 0x95412b82169437) (w 0x6c46683c90b66 0xe540528a4f0026 0x2d447d40a5871e 0x16bc223803b042f)) (q (w 0x1fa523c81f085e 0x1c0c35d846702c6 0x233412a85dd0d9a 0x31c14580a5148e) (w 0xec4da80b501ce 0x207c21785af088e 0xb8c364407f9436 0x207c073828b0dc6)))) (q (q (q (w 0x110203fc07f1436 0x1942052c42f112e 0xb8e0e581638326 0x23ba2eec9130881) (w 0x93417146bb8336 0x34c0b7876091df 0x25e405285dc936b 0xb8a052c9b5085e)) (q (w 0xa7c18b831111a6 0x26d43c642e38502 0x25e61c780f301ea 0xefa50dc38f0d0d) (w 0x19421dfca23038e 0x16241ae82ff066a 0x1aec0a9868904aa 0xb8c18c816b13c6))) (q (q (w 0x2752171c62f0502 0x162404485c702c6 0x276c4ce868907f6 0x183c30186810bfe) (w 0x88c32841638bf2 0x16240e085c70f2a 0x1e341cd868902c6 0x17e4217828102d6)) (q (w 0x21b40b141c18bfe 0xa7c18a831d049a 0xa0417181550382 0x17e431785ff085e) (w 0x26d405289790d32 0x3d4079828b0b5e 0xae41158650814b 0x1b7a0b1c287056e))))))))) (q (q (q (q (q (q (q (q (w 0xbfc2c441c185d2 0xa2c52742b7857e 0x16bc22380a50abe 0xbfe03f881f085e) (w 0x259437187ef0d91 0xbfc46682410516 0x16bc22380a50abe 0x1fe217807f103e)) (q (w 0x24b2052c397112d 0xdc01e42ff88ce 0xe401981cc807b 0x1c5201ec03d089a) (w 0xe6e36d871f1052 0x180a013c0270319 0xa8c1bd83d9050a 0x11320c6c1710882))) (q (q (w 0x1a061fb855f91f6 0xa8c0c6837b050a 0x6360b8842f0882 0x14aa34cc5431409) (w 0x90c35083d9149a 0x26a435185f30c06 0xa8414282a502de 0x15c46988d88d47)) (q (w 0x1aee3c986610c3e 0x73c35082430bf9 0x258401980390a56 0xfdc1f983fd089a) (w 0xa0c2ea86a30d76 0xa94150816f0b02 0x1a8e2d783191352 0xa1448988970abd)))) (q (q (q (w 0xf1a2afc42f0b5e 0x1a141be84c90386 0x70c11546bb8cf6 0x65c26441c38392) (w 0xf1c1be8673092e 0x19bc32b83390386 0xfcc1ff83fd0d76 0x17444e38589137e)) (q (w 0xa8c150816b062a 0x110435185af0abe 0x91420941c3885e 0x6541e381cf048e) (w 0x187c1cb80570d1a 0x124a122c7930cbe 0x29141cd86c902b6 0xf1c0e7837d0cee))) (q (q (w 0xfcc22680330072 0x5ac141824507ee 0x1a22209c5af007a 0xf1c264837d0cf2) (w 0xfcc1fe80330072 0x271c1228589089a 0x104c15083150ba2 0x16bc0e1803d02d6)) (q (w 0x70e21784410d46 0xc74110867f06b5 0x7340e885850506 0x5bc00b82a3054a) (w 0x16bc22081c30002 0x1a0434341c3885e 0x34c217803d0bf2 0x16bc14d82458196))))) (q (q (q (q (w 0x56c17f429b8386 0x104e368871706b7 0x16e424c854313f9 0x16f41a385e28927) (w 0x178c2dc8712892f 0x104e209833d092e 0xa2c03f843f0385 0xfdc07b844c8abf)) (q (w 0x1c1ec861d0cdf 0x32c069842f1216 0xe5c02b83c48ce7 0x54c19f835e8cef) (w 0x19540f886310cd6 0x14ac34186a48cff 0x171c24f85890d03 0x132412a82430cfe))) (q (q (w 0x25840198039039e 0xfdc1f983fd089a 0x1a362d7842f137e 0x1a062c486810ba9) (w 0x1a042e285eb0825 0xce4441439b8736 0x1a0c33486250ca2 0x156c12385cf0b12)) (q (w 0xe40e784c90736 0xfcc1fe844d0066 0x19dc34689bf07ee 0x9140b5829d0ce6) (w 0x70c065829b0abe 0x1fc239828b0b5e 0x9140c641c3885e 0x16bc0e18171007a)))) (q (q (q (w 0x63603f828b085e 0xfcc1fe86030d75 0x162422689bf01e6 0x1d8415085d1138e) (w 0x266c2d789b50882 0x13220e1c42f0502 0x88c4ea42458336 0x22444681930f2a)) (q (w 0x17cc306828102d6 0x91c2e8829e848f 0x91434285890b8e 0xff41e182e302aa) (w 0x1a1c1fb83f307fe 0x17fc48585af087e 0x32c2f9862b0bf2 0x10bc140899b0386))) (q (q (w 0x63403f828b136a 0x1e7411187948387 0xc742ff86550326 0x1d8414f80cb062a) (w 0x26d44cd81c302e2 0x10bc2d7818d0502 0x70e3fa86da831b 0x18f2123c6470b65)) (q (w 0x44c1be828b8cf2 0x11340198039078e 0xa6e00083f707e6 0x15c08980390899) (w 0x19843c9863d072e 0x12ba14dc0010536 0x3cc43f42e38a0e 0x1c1c24987088737)))))) (q (q (q (q (q (w 0x1fc41b644138e0a 0x44a2afc2e902ca 0x3d40cc844d006e 0x1b7a0ccc6370bee) (w 0x95c2b1460d831a 0xb8e24c82e28c4b 0x5ea15bc287056d 0xcc0894647840e)) (q (w 0x1b3a089c44d0072 0x44a330c2db05d2 0x185c329863b07ee 0x1400080d50c26) (w 0x185e10b8a4a8227 0x192432f86010cdd 0x4c00d85b30c86 0x180608986170006))) (q (q (w 0xb7c38089270d25 0x185e38586d1051a 0x6342d7842f0c01 0x18060df807f010e) (w 0x157c1b882310f91 0x157e2f782e902ca 0x18ee0df89bf00fd 0x1b5c36d84930db1)) (q (w 0x12fc32b46438e8a 0x174c2c486850c52 0x93e127855b0b9e 0x1b8c12786430825) (w 0x6440c982b90576 0x272c46683450482 0xfcc1fe8087031a 0x1fc31d83f7089a)))) (q (q (q (w 0x10bc2d78601037e 0x104e2e3889c849f 0x246a25fc6170e35 0xa342de8347101a) (w 0xbfe2f582fe8c03 0x179230bc3291151 0x17bc0ac87f10abe 0x157c30b86ce8abf)) (q (w 0x25f425f85ab0cc2 0x11cc0c680870dbe 0x12fe06381bf00fe 0x4a43aa80e71035) (w 0xd144e2455f8266 0x1ffc0df818d010e 0x12fc127819b1386 0xf1c3ab424f8b5e))) (q (q (w 0xba4094812d00a2 0x113407380df02b2 0x16bc4df83f707e6 0x1b8c0df842f00fe) (w 0x15842cb880882b3 0xf8442287910b92 0x274420e84270796 0x123c246840d08d2)) (q (w 0x16ac0b081c30fea 0x110c0ac86d70bde 0x6fc03f8473010e 0x10bc22083750dc6) (w 0x6fc3064159849e 0x27d4525415982b2 0x21c0c685af085e 0x186a127c1bf00fe))))) (q (q (q (q (w 0x1134174c0f70676 0x92c12b83a307ee 0x93c00188cd0486 0x1fc2d7842f0226) (w 0x5640df8087031a 0x10bc4e58a4a8227 0x1fc089818d0b5e 0x1a0c2c4424f837e)) (q (w 0xcee18985d10ca2 0x171c0a9863111a5 0xaec19d868106be 0xfdc22682b98572) (w 0x95412b819b0746 0x23341a282430496 0x1fc2d7842f049e 0x44c0ac81bf010e))) (q (q (w 0x93e0a983608227 0xdf40e58061044e 0x18fc319867902f6 0xcec34286890486) (w 0x17442c4831b034a 0x1840e3824e834b 0x19ac1be833f078e 0x19540f8867b0c62)) (q (w 0x69426481970cae 0xff422688fb0172 0xa6c4df83f707e6 0x65e18d83130b5e) (w 0x69612182550cfd 0x19e40a9806106f9 0x73c0bd863d0c62 0x89c348417b8396)))) (q (q (q (w 0x6941ae836302f6 0xd8a0bdc6810b8e 0x1840e381f182a6 0x18cc33c837d078e) (w 0x175429586a90d4e 0x5ec26184c90afa 0xdf451e815282f7 0x199c33686750c62)) (q (w 0x92c1ae8363067e 0x2e40bd81ed03d6 0xff4226896111f6 0xa6c4df83f707e6) (w 0x21c0c681970b5e 0x10bc089807f0882 0xba20bdc1bf02b2 0x1134121824b04ae))) (q (q (w 0x7c00b868b03a2 0x44c220829b0006 0x21c03f818d02b2 0x5ec2d7842f037e) (w 0x65e19a865482f7 0x234c4f183610636 0x1a24030841302a6 0x6642ff87a90c5a)) (q (w 0x9140c6829b0bba 0xfdc22680f307fa 0x21c0898441137e 0x16bc0df815900fe) (w 0xae20ccc17b085e 0x734121824b04aa 0x66400f801703a2 0xff4226824512c2))))))) (q (q (q (q (q (q (w 0x16bc4df83f707e6 0x5640bd842f0882 0x6fc043807f0226 0x73c019844c8227) (w 0x5ee508831e82b3 0x73a0ccc0b51495 0x12542d941c78066 0x4009801b144a)) (q (w 0x173c443400181aa 0x1b7c44986e2839b 0x6fc0c6807f0c76 0xfdc0ca815883d7) (w 0x186432985fd11a6 0x56606a89c50c26 0x4ac16f84670e19 0x1b7c36480df0bce))) (q (q (w 0x89c1b08195829e 0x19542d981cb00a2 0x7b60df864911a6 0x14403381950145) (w 0x822051c1bf03a2 0x90c12a865100ce 0x182c30880890146 0xc3c189831b03da)) (q (w 0x126c254857d0baa 0x1c52033c37706f6 0x28e367870d05fe 0x65636d85eb0385) (w 0x28c0ca82f90dbd 0xd741b18331029e 0x16242e385d1034a 0x1d2c033816d0942)))) (q (q (q (w 0xbf407380b9039a 0xfcc1ff83fd089a 0x110c00289bf07ee 0x63404385af085e) (w 0x7ac0df807f08e6 0x692002c11306ee 0x193c3284067893e 0x90c03383130ba2)) (q (w 0x28840e784a1094a 0x23ec01c8033007a 0x144df83f7089a 0x6342d7842f06f6) (w 0x1fc0f58113010e 0x16bc0cc4005837e 0x1854322800080cf 0x4c123861c8003))) (q (q (w 0x28e01e89c501ee 0x230c0a988ab06bd 0xc4c0e787c704aa 0x56401c803303de) (w 0x28c00d816d138a 0xfdc1fe844d0e96 0x19c000862f0d0e 0x16bc21780050882)) (q (w 0x7ac0898087031a 0x292a000c1bf00fe 0x42d7842f01e6 0x58a002c1bf00fe) (w 0x14a40e68413049a 0x24da033c5f9093a 0xc7c04481ef077e 0x183c2ad85d503fe))))) (q (q (q (q (w 0x15f42fc86630cb6 0x11340aa80670952 0xfdc1f983ff07fa 0xf42fc862f0d0e) (w 0x403f85af085e 0x140df8087031a 0x19e089837706f6 0x88c15f85810ba9)) (q (w 0xffc0c9815513aa 0x1944044817b07e6 0x183c31786630d0e 0x21c0c6807f0bf2) (w 0xddc1bd8005037e 0x128420984a502da 0x16bc000811300ce 0x3d45254067885e))) (q (q (w 0x16bc21780670113 0x19e0df807f0002 0x18c404fc155013d 0x972051c6550cb2) (w 0x15ec32e862b013e 0x28c18080b70c4e 0xfcc1ff844d0576 0xd140c9863b07ee)) (q (w 0x2714009801914a2 0x14a429185d30b0a 0x12b4255803d0b9e 0x1fc043818d0b5e) (w 0x19c2208005037e 0x660898001085e 0x35422685fb0c25 0x110400c801b1396)))) (q (q (q (w 0x16bc217800500ce 0x6fc043818d00fe 0x104c47740198002 0x19e2fc849d0a52) (w 0x19a04fc5f911dd 0x19e2d784a5007a 0x1754189831b013d 0x16bc01e84a90afa)) (q (w 0x64c19a822a813f 0x194446983ff07fa 0x2242fc85ff0d0e 0x27c0b684a10826) (w 0x10bc1bd837700ce 0x44c00080870b5e 0x140df807f0032 0x188c441864c80cf))) (q (q (w 0xaec1af81530c5a 0x95431d83f7089a 0x271452883450486 0x16bc255803d0b0a) (w 0x1fc00c8087031a 0x19c2208005037e 0x14a42e78001085e 0x56201ec5d30226)) (q (w 0xf400d88c3050e 0x63404385af0a52 0x140df807f0032 0x421780670882) (w 0xc6c0ac40018226 0x43e388a70626 0x10bc00280670882 0x63403f80870b5e)))))) (q (q (q (q (q (w 0x600c8113037e 0xdc41b6825f0fed 0x1617083470bde 0x436e401982c2) (w 0x19e140899a807b 0x148c4df83f3111d 0xfdc1f983c280ff 0x9a43e4890c810f)) (q (w 0x1b22044c69504be 0x9a41a1409f88ea 0x12ca051c36d06e6 0x2de28a817f0a5e) (w 0x2e62de8777109d 0xdc206ac2e70dbd 0x1b3a07ac3430ebe 0x44e37f80f781a2))) (q (q (w 0xda20a9c581053d 0x26b20aac2df05ba 0x56c3ed415988ce 0x119c040885a82c7) (w 0x63624a84aa82f7 0x11320ccc1a903c9 0x4960738125135e 0x17d20d2c5390bc9)) (q (w 0x1b2437081a9885e 0x2220e1c9bf07ee 0x73617385ef02c2 0x4a402887a90dc9) (w 0x37c01e82eb0fb6 0xfdc4c280e702b6 0x70e37081c3137e 0x4b20c6c1690319)))) (q (q (q (w 0x7ae23388ff0d26 0x1bea0f6c7c31075 0x179c3e58a37036a 0x17ac49386fd0df2) (w 0x1ddc490869305a2 0x7ac37a81ed1082 0x41b480df02b6 0x7ae2de8155051a)) (q (w 0x25cc0c884c90dd5 0xff44c280e705aa 0x16f42d789bf07ee 0xa340aa847303d6) (w 0x1ddc3e5876483d7 0x7ac0e141ef869a 0x1f2c2c9800e8387 0x28cc16880fd034e))) (q (q (w 0x37c2de828d03de 0x55406f815b121e 0x7fe0d6864a83d7 0x4be0408467025d) (w 0x1b7a104c8b70351 0xcac07a41c38386 0x28e2f780a30646 0x3d6131826d03f1)) (q (w 0x9e2115c299013d 0x2ee2d780bb01e2 0x1b8a123c1610dc5 0xda4123824d800a) (w 0x88c4f8424f8dc2 0xd7c1b186c9013e 0x5e2111c299029e 0x1294103825d8c6a))))) (q (q (q (q (w 0x160400f85d50be6 0x3ac50b82a1054a 0x3ae00080d101de 0x93c18c89850d92) (w 0x9e60e189bf07ee 0xa6e37880a30e15 0x93415cc8290de5 0x9363a8815b0536)) (q (w 0xa6e3a8815b0535 0x1f6c38e86b10f4d 0x10bc03b80dd0abe 0xe54358871c85d3) (w 0x25ec38b42f98f4e 0xeec17c42fd8eaa 0xe34174869305fa 0x9e4000824c85d3))) (q (q (w 0x564043870c849b 0x12ca17cc0c7087e 0x1c4c38687110a12 0x130c1e38521094a) (w 0x16140b480330baa 0xa941ba89910b02 0x39c17c84410542 0xfdc1f983fd089a)) (q (w 0x43c2d7842f137e 0x4378827902b6 0xce12681c30632 0x1b9217cc087137d) (w 0x31c21f8159010e 0x25cc26186ea85fb 0xbf4150827f0b0a 0x113407386dd05ca)))) (q (q (q (w 0x10bc4df83f707fa 0x9e40ad80010b5e 0x9340e183190066 0x7c03f89128067) (w 0x17ac3b084410e3e 0x4c424680c705da 0xeec040846702b2 0xbb4051424d88e6)) (q (w 0xc7412e42798e2e 0xde44c887610be6 0x9e417c843f06ee 0x113407380f3049a) (w 0x42d789bf07ee 0x1b240ad842f00ce 0xf40e180330412 0x2934129889e849b))) (q (q (w 0x65203fc31900fe 0x82423984430446 0x1134079807f0632 0x26fc12685af07ee) (w 0xcc21780670502 0x1f1a0cac0010386 0x24c40ca42239186 0x2644079808700fe)) (q (w 0x9341fb8319089a 0x42d78209137e 0xcc140842f00ce 0x60c4f940338386) (w 0x34c10b407f8b56 0x65651a86c8810f 0x7ba0e1c7770ed1 0xb540d682b31232)))))))) (q (q (q (q (q (q (q (w 0x16f414681c305ae 0x207c07383690dc2 0x1b820e1c6df0066 0x6540e186df02aa) (w 0x7642b941558066 0x4a428785431312 0xf240ad8713081a 0x4bc1c6870d072a)) (q (w 0x10444ef41c38bd6 0xf240ad87150252 0x4bc0f5870d0386 0x7660ad81ec8387) (w 0x4c0e186f11082 0x43c063843f13ea 0x39c00086ef0076 0x210406f81d88027))) (q (q (w 0x142c26941c38de2 0x16943e585b90a9e 0xe540c1893b0e26 0x4bc0f5870d0f72) (w 0x70e00081c3071a 0x70a0ecc28d03fd 0x1bbc009844101be 0x4e0738001085e)) (q (w 0x261c4c481d50b49 0xe54375850f0a86 0x4bc1c686ed0dca 0x3a0e1c0e70252) (w 0x1f403b86c3010a 0x202c372407d80de 0x6c0e189fb00fa 0xec087843f13ea)))) (q (q (q (w 0x39c0948051025e 0x110444b86e480fb 0x39c217812f00fa 0x37c00980f30076) (w 0x1db2009c15b007a 0xbac36e403d8482 0x16bc22380010026 0x55436f881f085e)) (q (w 0xc6407540138066 0x21600f85dc80fb 0x17442c484a1138d 0xa842208447003e) (w 0x43c04340eb8ec2 0x175425285dc81e7 0x1604142801f014a 0x10bc15082a50882))) (q (q (w 0x7f405081f0814b 0xe3c44f8069040a 0x1a1c11183f107f6 0x3cc140829f1322) (w 0x17dc2fc86090c5a 0xc6405280b501a6 0x43c00085af085e 0x5d414f40698076)) (q (w 0x104449440a1862e 0xcc0ca824e81e7 0x1f404380a4825f 0x16bc223803b0632) (w 0x4c097881f085e 0x1f601981950066 0x1e32043c0050e2d 0x21c223838f072e))))) (q (q (q (q (w 0x1d4414d82b90fb6 0xcc00085af085e 0x56c06980cb018e 0x9e2043c07d0026) (w 0x1b740ac8a1b02b6 0x207c2fc80e7088e 0x16bc217808700ce 0x32c06380330002)) (q (w 0x1f4009815b01a6 0x11041748446810f 0x1d4400285af085e 0x40ad829b0572) (w 0x6043807d0066 0x10bc000828101d5 0x21c00980330b5e 0x207c03484468003))) (q (q (w 0x10bc009807d0002 0x25ca000c0330b5e 0x9241b04005851a 0x89c0d14013866a) (w 0x1a61bc83c48067 0x180a03ec3790f19 0x123a043c0c9019e 0x17c43d240a58832)) (q (w 0x4be101817881d7 0x135a0aac0df02c5 0xeac018416390a6 0x1dda0cac4b302eb) (w 0x16f416881df041e 0x10741c083ce8347 0x7562a384d48387 0x12d4258802d1349)))) (q (q (q (w 0x1ce039819883bf 0x66629e819f0989 0x7ae2b183f50ab9 0x12ca0f6c32d0561) (w 0x46a0f8c52d06fe 0x14e426c41ff80aa 0x6141c184b2840b 0x6141c181750a2e)) (q (w 0x82600f886a82eb 0x85e2c585970969 0x2262111c7fb001d 0x22f4295424d844e) (w 0x9e60a88784849f 0x28a14dc41f0ae9 0xe7c4de40a382c2 0xb5e0d0878e8573))) (q (q (w 0x1102102c38d0409 0xba615185dd003e 0x1822176c517104d 0xccc0cb42f98c6e) (w 0xbf6187814c832f 0x106417fc42107c1 0x21ac04282a4863f 0xc8e1c583d0810b)) (q (w 0xcae1c1818b0969 0x1b5a19dc54f09a9 0x4bc39e433f89f2 0x139c397412f8f82) (w 0x1efc19d43458e62 0x11c219dc5b903f2 0xda62c8858d027a 0x22d21bdc545074d)))))) (q (q (q (q (q (w 0x644102438b89ca 0xe3e4ee8020840b 0x28521cac54f1001 0x5ac14f43978a76) (w 0xe8e235813e82d7 0xc34062846d0875 0x73a1d3c2930f36 0x118423b405780ae)) (q (w 0xf0e24089c0877f 0x121e5c28d13ed 0x144c0f8400585ba 0xf3e2f589b283e3) (w 0xe6a1f9c5b71385 0xbac0aa439b8b6e 0xcae2d5832a82ab 0x27fa1bdc50d06f5))) (q (q (w 0x16fc47143fb89de 0xffe2e1877a87fb 0x222122c5b50489 0x584075408985ce) (w 0x6662da819881d7 0x18020bac07b02e9 0xb740f742e785b6 0x104e0cf89b683df)) (q (w 0x49220ec5b7140d 0xdc0ce41238246 0x6762da8412824b 0x12ca209c3770881) (w 0x17c08f444d870e 0xb62238c15108d7 0x72a23ac5950b42 0x1f4220447789d6)))) (q (q (q (w 0x5be0b782a280fb 0xf42151c4791315 0x124a24ec11d00a2 0x1d4095449f8466) (w 0x94c12486568943 0x12ae34e86f48953 0x1be219fc33f0d95 0x12ae34e84ab09ee)) (q (w 0x12fe37684ff0db9 0x1eb419d45298002 0x28d4370433b81ea 0x13dc27087248a8f) (w 0x1c8c276872e8abf 0x21841a2455f8abe 0x1c242738706868b 0x162627386ec8af7))) (q (q (w 0x164e39384e70e49 0x19c22cac1b503f1 0x8bc0fc45a589f2 0xa0e14182a08b67) (w 0x107410182f7026d 0xb0c4dc8857044e 0x16dc140876113f2 0x4ec1f0413781e2)) (q (w 0x107607886e08277 0x16de01480250159 0x173e1f1840307c1 0x17ee140819b0585) (w 0xd3a202c4050765 0x24f2300c1f303ea 0x26342c9460388f2 0x18263d787768b27))))) (q (q (q (q (w 0x226a305c1b71305 0x126428e460d8482 0x14840b484b70966 0x20b42b181d106ea) (w 0x14761dd825900c2 0x12722b1c5a3096d 0x1c32222c38d088a 0x1b6a24ec71509fa)) (q (w 0x1c0a307c6d909ce 0x1c72308c70709da 0x1c6a273c71f09ce 0x28fa309c71f09e2) (w 0x57c51546158b0a 0xb742e08a0c8c2f 0x101c2a94619835e 0x11d422f823709a2))) (q (q (w 0x16f42f185e50b3e 0x11f42308454880f 0x13460af848e88eb 0x115230ec5f11291) (w 0x64c51646238b22 0x18ae29088f68c53 0x13d629184f50ab9 0x1354269804f0371)) (q (w 0x161c14280848c5b 0xa160a886b6810b 0x13c16c462f8dc6 0x125e23c84968c63) (w 0x1ca2253c377094d 0x14e441145a58b4a 0x165426d4633871a 0x168c26d45958932)))) (q (q (q (w 0x188a31bc5bf08aa 0x16ec23a46238b16 0x18ee004810a88eb 0x190e2a683af130d) (w 0x17ac51384050bc9 0x12d401281e2880b 0x13c2494645830a 0xc740b54649944e)) (q (w 0x166c2d3845482d7 0x1476208851c8c97 0x5a42c0862b0965 0x18ae18c82a50542) (w 0xade33e82b70c99 0x13d2326c31906b9 0x34c07c44f584ae 0xbba07cc2810196))) (q (q (w 0x290a327c12d1376 0xe6426446578196 0x117a1ccc5b50342 0x286408f4659876a) (w 0x3443d1465b8232 0x42e085845e8cbb 0x197e2c085d10541 0x198629183770f8d)) (q (w 0x1752331c15112b1 0xbf629083ab05fa 0x199e06480cf0bfd 0x2334c0631405) (w 0xa743e3466b89fe 0xa761bb8413095a 0x261a336c1650e99 0x16742e485cb0676))))))) (q (q (q (q (q (q (w 0x17ac49e85430a1e 0x364070800e8677 0x76608081d88cdf 0x1fda035c06b001d) (w 0x95c23b426584ca 0x19c612b864c88ef 0xb4a339c581100d 0xebc3f642d38f3e)) (q (w 0x8041b146758b7e 0x1543eb46778416 0x19f624c86ae8cf3 0x258a33fc3150c51) (w 0x140c50746818502 0x514182814c8d07 0x1a162f588ba860b 0x24fa14dc5310535))) (q (q (w 0x374095468987ba 0x27611e809c8d17 0x11c211ec7eb0bc1 0x1fdc1b74471810e) (w 0x1a4614386288d1b 0x9964028265101d 0xb8a20fc41f1209 0x257c1da42e38a5a)) (q (w 0x102404e4693931e 0x16c02a85f8813b 0x17e62e189068813 0x1a5651386490765) (w 0xfb234ec8b111e1 0x19b2048c3810122 0x235a151c7390546 0x41c16a46a38b76)))) (q (q (q (w 0x12b214ac5c3052a 0x172447342038406 0x16ce18485b2895b 0x1a22353c4f301e5) (w 0x1ac60ad800b01ba 0x10cc06c818912ed 0xfa41c3443385be 0x1e6420940298052)) (q (w 0x5aa1f4c3770a46 0xb6235dc7b50b02 0x6bc25c84d908a6 0x1b6a229c5c10a1e) (w 0x12e636585030a3a 0x1b0e2e083ad1149 0xe9a2e6c4390b99 0x8ec16c46f98eee))) (q (q (w 0x17040da88010dfb 0xb6418186f88e03 0x16ac14684990b82 0x30c21b859f03ea) (w 0xc0c16382ac8df3 0xdec1f042c7851a 0x12c41f383870a6a 0xe9c41e82a7096a)) (q (w 0x2c2d584990b82 0x30c21b859f03ea 0xb1c37c40c38872 0x26842d580bf0186) (w 0x16ac2e08499051a 0xf82061c1f503ee 0x16a449c81f78b92 0x86c15880bf03be))))) (q (q (q (q (w 0x62425a84b107ce 0x12642e081b503f2 0xa9e06185ab051a 0x2fc16c85db0b51) (w 0x13542d5828d017a 0x2fe2e08499054e 0x624258821b0561 0xe540fc42a78b56)) (q (w 0x126406180bf054e 0x10ec18340bf851a 0x14bc1ef82b103f2 0xcac25883b303be) (w 0x30e2d580090316 0x77c1c282a70a69 0xcac06184b50962 0x20040db800f0316))) (q (q (w 0x12642e084d509a6 0x30e05f85ab051a 0x62c01786c3070d 0xf7429a87910962) (w 0x17043d985a90876 0x2fc2d5828d0932 0x3a163c0c30a86 0x12d401681df0d86)) (q (w 0xa3424c8189054e 0xb1c016c0bf0b56 0x3c19583b2854f 0x154438086af009a) (w 0xa3424c82a7036a 0x2452061c0c3017e 0x18c4a242a78b56 0x17041d888a4858f)))) (q (q (q (w 0xf842a28534860f 0x3c01783850962 0x3a017c5ab0932 0x1edc01784b50316) (w 0x134c0da802d03f2 0x16ac14685c109ae 0x12640618307017e 0x6d40ea8534805f)) (q (w 0xe141f087b703f2 0x3c0c584b50962 0x16ac14685c1005a 0xebc24c8307017e) (w 0x1dda016c0c3005e 0x141c376402f8a66 0x232413c40bf805a 0xca444240c38cc6))) (q (q (w 0x219c0b480c30e2e 0x30e14686d30dea 0xcae208878b078d 0xcac36587d3078d) (w 0x88a061c0c30822 0xcae1468295124e 0x25c21cac0e30061 0xe540078107005e)) (q (w 0x7440b484b70756 0x1e2c12b82c706ea 0x1b0435c86bf0d6a 0xa3424c80830186) (w 0x142c28484dd0b56 0xcac16d83b1071a 0x17040168507099e 0x1ddc0c481ec805f)))))) (q (q (q (q (w 0xa3408380db12e2 0x2a411f40838b56 0x1f2c3bb8743014e 0x38c1ca82b1065a) (w 0x20c007818b070a 0x16ac146802f011e 0xec401684cf0996 0x1ad2017c0bf07ba)) (q (w 0x1812041c6d30972 0x170401783e1086a 0xebc2d5828d0932 0x29e14a800e805f) (w 0xec401783cb05be 0x1c82017c02d099e 0x437b86d5141e 0x30e00086e68153))) (q (q (w 0xbe01684dd005e 0x7e42ca81b50df9 0x7b6017828d0b82 0x1f2411fc8370b29) (w 0xb6c45482150642 0xbc2d5828d0b82 0xe562e587e88657 0xe9e2d581891329)) (q (w 0xd043e481891109 0x40441843418b56 0x182c41b83408767 0x6dc26d828d05b6) (w 0x10e601784990b82 0x170441e88390681 0xc9c11f434185b6 0x3c01583210f92)))) (q (q (q (w 0xcac21c8341017a 0x16ac14685c105b6 0x10dc4e640bd805e 0xb6411d87ca847f) (w 0x5a40c882b109b6 0x8fc36a80a90a02 0x95c000828d0b82 0x8ec08386e68477)) (q (w 0x3f4219423b8002 0x13742d584990476 0xbc016850b0a12 0xecc007423b817e) (w 0x8fe14683cb05be 0x5a400781090151 0x16ac14682af106a 0xc8608486e68153))) (q (q (w 0x2742db862f0105 0x12dc187887b029e 0xc84007818b0562 0x25842ae840d0a42) (w 0x2a416484db0a72 0x142414684990b82 0x95c00080bd005e 0x2fc28384dd0b56)) (q (w 0x8ec11f802d0a16 0x6443bb82d88107 0x17040b481890396 0x2a601684dd051a) (w 0xac4192832d03d9 0x16ac14680830152 0x41c0bf04ae 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,852055),(2,1040432131384615062),(3,220453289377796),(9,508942495712141344),(12,12953510057),(16,7674638256168252850309),(19,98967322140813),(20,13423386765),(21,9002857885867424759941),(22,1044962122512392373),(23,1040457421360128181),(25,10847144917140509089798),(30,105015239254048),(43,3837251556495415623687),(46,31434395815932269334568977),(51,391858251249393671),(52,468414498118631429),(53,689131017068421252),(57,70125113957524673419051143),(62,3025617348992818102278),(63,1031427681043259561),(65,571997515905342188402657206313),(66,30225802091757461666168838),(67,224851805773830),(68,1153027619627016352),(72,1062963875027689605),(78,16040190086),(79,12080840725),(80,454899300049502253),(81,12953518249),(82,1153054010657857696),(83,7932928714642998476932),(91,1085493417432424617),(92,1153054010657661100),(93,47832447000596),(94,1040457420957474997),(95,1040457420286369904),(97,1753192),(106,106115288604724),(117,132504104665271),(121,4169459613796873543697),(122,132503634845865),(123,819738698689454101),(124,292179843464115451661608198150),(133,4990022472863264961743147158880390),(134,117657945956485),(137,819754098428919829),(145,4706016739187171406784137876136018),(146,450399000030494729),(151,88255274428409790911946756),(155,30830818381368988665061396),(157,1126021966459404435),(169,67623992074276),(170,110513066680473),(172,7416352313939464470676),(174,12953329680),(177,609136625549358436973267959942),(181,29140413947945),(183,238718270792957957),(186,8855468590207513821317),(189,1085478024403820697),(198,743151120033816644),(202,594281345004011761899538546821),(203,1819489987813892140),(204,4169432591651031146543),(206,468430989786751023),(209,467996952189886081485147242632),(210,140752388079727),(212,47833453879321),(224,106115288473652),(225,7969916788280344510597),(227,3837138962656239214599),(230,12953493673),(234,74357830281905344559308966),(236,824258248953766023),(239,73753035317191153793925269),(245,508966138500735024),(246,69823915529300741966889110),(247,860288146289795220),(248,1085493418036633764),(251,16846012620),(255,328776518169952263),(257,3984965149812410785837),(258,1044962114592628775),(260,270245117183557637),(266,9002839869819446468756),(267,1112516666678870180),(273,74356280539203979342659716),(277,10200981525),(286,42540367076657262849410783290076692624),(287,8523427186985942589586),(290,4058752127206894788649),(291,1318976),(294,288265014861987879),(295,4132561619849797025836),(296,292766964148019217),(302,14315123785353289572356),(306,9445602261634724921489),(316,508942496047505425),(321,32989308690452),(322,79169199546393),(325,2662693),(328,427880998470991876),(330,968375087236694163),(333,77380144830927622167199917),(334,3984965149813350408245),(337,972888033383940249),(339,8892375604550803300525),(340,846777897163456660),(345,101167217877125),(347,809648452620248495200854704166),(348,463918595139846148),(350,34088551759894),(354,531454996156563478),(355,328801260268757017),(359,855785096552431766),(361,74356059178275094559817878),(363,255033179546521786635035754500),(369,9003096602489420095684),(371,77379738826905519119466656),(372,247612793492948019761465409542),(374,1040457421494231175),(380,2400521),(381,59926940778516),(382,1080994213435441274),(383,132505782591694),(386,7084360466806133129356),(387,8560329705974398378119),(389,1153056759436763291),(399,16175022289),(401,574473094674898860917516206212),(412,174826644299830),(413,132506655113385),(414,12953575478),(415,1026913084218613784),(417,12953575596),(418,131956832239721),(429,1153054010657808537),(436,134705074364603),(445,9076883578784056991945),(453,486445391383175204),(455,8043573137642443882629),(458,9261305980774220398758),(459,508967787700895788),(460,4058752127207096115207),(461,47832917008403),(465,122608030015634),(466,1031442525657964679),(467,8449626711987857039533),(469,16108069005),(473,8523224525002509590663),(479,127008291610825),(481,120410953269398),(485,1031424932129742981),(486,8892362078356879474841),(487,132505580806289),(491,8892375597402300121224),(492,3342414),(498,9445818464106941358256),(500,508963939276103700),(505,47832447107091),(509,463901001410486280),(510,70126220933327874010955926),(511,67103352950426848959185046),(514,596759038545247566966921085062),(515,77380107892408975294390422),(516,1787969185918369801),(521,55530840727572),(523,9445818460806728720560),(526,100061396803607),(527,77380144830940816575373488),(546,4706034071859284243751928628248601),(548,1080989266974941236),(549,1080989267109158966),(550,71335183677949800816607364),(551,108313439240333),(553,596759038545220537671904321705),(555,999917878962077846),(558,1035932930072174726),(565,328780366661976081),(568,15089765450803017031686),(570,118211594494150),(571,4169428067156857503780),(585,132506655170726),(587,1153058958258741431),(590,1080973873946370102),(591,1085494519158792367),(592,65287897906426778783719557),(595,486445941273698377),(596,1842034374364053553),(597,125357748715625),(598,77380329334410901586665678),(601,1062977070777794724),(607,16107503721),(616,140752388227217),(620,1071984270166769830),(623,508963389520125993),(627,1080990367291875392),(628,4353940564784773193801),(634,508967237810921513),(640,4169292949822187552793),(654,4949502223727066353885304951480337),(660,16107503703),(672,855784546461073558),(675,100061867073561),(687,126459139653737),(689,9003074083390563582116),(694,13825794191),(701,1080990366486569012),(708,16106987623),(713,131956832010345),(722,68916667410933452959457300),(729,105015240130715),(731,7674732831760427630725),(742,74357940935341589365407891),(743,131406270963909),(750,30226171080663987229081604),(754,140753462083774),(755,68915708522567426263744660),(761,213856219611140),(762,391858252256043033),(763,216055242866692),(764,8191327264458147291289),(765,4353895502397200211990),(766,213858904293420),(767,222652312633348),(768,105565935550637),(769,1153058959735447771),(771,3959857188),(772,77380144857964063808282807),(774,9445602263832203878449),(775,1080990364607520792),(776,1035937877538447412),(777,1080989267780247616),(778,4353900032385777819695),(779,122060287844497),(780,1040435979809628329),(782,132506051018945),(783,42884846174252),(784,67077793030189),(785,1103503968993730758),(786,4169450606598088564777),(788,17531453724441157293981700),(789,8560320682272401825812),(790,609138438975003871658447847592),(791,105562780213273),(792,74356280566225577106915463),(793,4990067044145435728508737131765831),(795,71939609662750368669941926),(796,3252517),(797,819738705199775877),(799,3350821),(800,3186983),(801,1044962122311327951),(802,604184865318429918686031954053),(803,10773389486384832880644),(804,132506655170695),(805,999917878962077875),(806,35738289086512),(807,35893517101967444625033890730832216212),(808,217707194990636),(809,3186766),(810,222105241501740),(811,218256615055366),(812,4990042282019698233650276585357446),(813,14647043587536899481620),(814,454903698095939609),(815,8254824468),(816,508963939276103740),(818,3187007),(819,222652782518278),(820,328791912607850518),(821,7584014377),(822,122060287778969),(823,99516071190662),(824,508942496181952553),(825,62129185456179),(826,1040450275608510671),(827,59927746158624),(828,328793011515498503),(830,8560329707622524969126),(831,151045309478389147428267900932),(832,35737819324452),(833,328789163828871193),(834,1085495069048963248),(835,3244110),(836,923325894474481797),(837,7969714099905612546181),(838,9445602264932790157472),(839,1031424932129874068),(840,16624611785777595736539140),(841,609136020754375712235035672776),(842,8892371100950370828488),(843,3252585),(844,1153058959735447742),(845,3837377668281373466665),(846,35667149065323533620887559),(847,18135842856281024290144260),(849,1085489570416959660),(851,4169459612147606102033),(853,132506050625681),(854,1085493417767805061),(856,13758570629),(857,9445818464106941554893),(861,508942495577907241),(867,1080943079768596521),(887,833250047327371304),(922,1080990366620786742),(923,9002835366218141188244),(925,32989308690457),(926,32989040255001),(927,35667149065308140458000406),(928,140753462083795),(929,981872689630298252),(931,531458844581601302),(932,118761685926038),(933,4353927054535982620742),(935,119307279974472),(937,833201119059836952),(940,140751985631440),(941,118210990096519),(942,3172948079714691497988),(944,30240126828564),(945,968384434159108228),(947,9076626847213796114495),(949,14967062732),(950,105007722922016),(951,8560262140434176327816),(952,105015844151461),(953,5839028244),(954,1080989265095893016),(955,12819292332),(956,1026904285508378648),(958,7248289851),(959,4563820564),(960,118207768879236),(961,7932928714643804045462),(963,7969898764533436194949),(964,45633759518740),(965,900803498021822473),(966,42882161491972),(969,450402848522936324),(970,531458844581601318),(971,7674768860557446594696),(976,6644334612),(979,1026930679088717888),(981,1080989267109191734),(982,633898146676441616215547707565),(983,9445818464106941382829),(984,132506722271439),(985,16845750444),(986,67077793128493),(988,1026930678417629238),(989,125357748953253),(990,9002857885867559002276),(992,30240126828569),(994,35667370430758767011749926),(995,486445941139210300),(996,106115557138606),(997,12685058222),(998,508962288599375942),(999,73753035317191154129543332),(1000,29140413874201),(1002,13221117972),(1004,74357719556380712880103558),(1005,7416419872882147139732),(1006,140752388227105),(1007,1827020),(1008,3837251556495415623705),(1009,77378373754333815486283921),(1010,9445602263833815285905),(1011,4169432575156477370376),(1016,7121303501147932459156),(1017,137453383458999),(1019,12953559214),(1020,1153027619828400302),(1021,9076694401758298259591),(1022,846777897162416149),(1025,1085473625417883808),(1029,4169432575156343152648),(1032,869295895434641574),(1033,75566940564452161588019367),(1034,106115154485398),(1035,126457259827241),(1036,105014636109975),(1038,9076843046387410083975),(1039,6308945942),(1040,106115691421877),(1042,1022420481855627428),(1045,118761685827734),(1047,508966136420106257),(1049,7416383839136319127688),(1055,132506654875825),(1056,828762948898226326),(1057,56631627399206),(1059,468429891483254792),(1060,6494006103054195196039),(1061,1153056760510529715),(1062,8855301925678172479529),(1063,9445840983753674440876),(1064,4169455095903527936004),(1066,9261364533069014925476),(1067,32989040254996),(1068,508962288129548305),(1070,15302459497),(1071,131956697792617),(1073,1153054010657931471),(1074,16175005903),(1076,7047444454062500708488),(1077,37387422310420),(1079,752158315597078564),(1080,106115355779217),(1081,1787959290313760772),(1082,463926292258414633),(1083,283758665985802284),(1084,257510570782376071020819980296),(1085,508942496047636512),(1086,35665599322622170149101589),(1088,531458844581371923),(1092,3837386691973973729321),(1093,454907547728814105),(1096,62129185767492),(1098,175375997321260),(1103,247606143699950350403966746630),(1104,1126030763626258622),(1105,61578087612432),(1110,1085489568940482741),(1111,118209782145156),(1113,22542136057861),(1115,778311),(1116,860252403705200678),(1117,9445818460808339390640),(1119,14942326625993236824068),(1120,3837283095438648746009),(1121,4353922549285678104613),(1122,468429891147636772),(1123,328785314934104084),(1125,247720521641435143),(1127,8892371097102147199144),(1128,504463088360734764),(1129,1819489987478298665),(1130,126459138875433),(1133,132504104681649),(1134,9261364504478491115668),(1135,9076798001593969721415),(1136,9076798001593969074199),(1138,8560262142083443769477),(1140,8191327264457543311495),(1141,8523395679932774531204),(1142,33853944789817235360546820),(1145,2089231806845254059076751080964100),(1146,1040432681274720431),(1147,67077457584181),(1148,1076486768202145926),(1150,905307647540011140),(1151,65289410679069454651039877),(1152,1004367593928802374),(1153,508963939276062780),(1156,824258248752439446),(1158,9445602263833815384224),(1160,126457260343401),(1163,9003074085041173471396),(1166,1842020078028251140),(1167,2400334),(1169,1035925232349929606),(1170,9445818463007429697712),(1173,12147925126),(1175,9445818455309707452576),(1177,34088551882774),(1178,1153054010657923273),(1180,1044962122311262409),(1182,1153058959735447774),(1184,118211393167520),(1185,140753663287486),(1187,8818075149170713051206),(1188,140752388227265),(1189,9076798002144061571207),(1190,35737819324441),(1191,604184865318429934081275101316),(1192,67624126308374),(1193,1130525566757953671),(1194,999917878291013792),(1195,14698561690),(1197,14698602650),(1198,131957301805245),(1200,4169459613797343305769),(1201,35737685082148),(1203,1049465172316979241),(1204,9445818460806795878576),(1205,508966138500735047),(1206,1108005919353659542),(1207,65289410679057909309161607),(1208,7932955736241568268438),(1210,118761685434515),(1211,8449437548707872800916),(1215,71637415128356456089854150),(1216,112710277824657),(1217,8523251547150365376678),(1218,5839044630),(1221,14631444681),(1225,999917328065290393),(1227,131957436235919),(1228,633901169285962898889598427296),(1229,391858251249369095),(1231,118210789040281),(1233,9002961468658854166676),(1235,9261373532570748764310),(1237,9076653871010986516646),(1240,34088551882790),(1252,65289927187903518518485139),(1254,118211594469526),(1255,1153054010657841312),(1257,14966964428),(1259,999917878961823879),(1260,999917878961578119),(1262,14631444625),(1264,35667149065323534828773383),(1266,35667370430758766541848598),(1267,999917878961954963),(1268,130303739035796),(1269,9076622342514455814294),(1270,67103352950413652806238343),(1271,72241029379841192283472006),(1277,508963939276062756),(1280,463904850171043881),(1281,29138736037896),(1282,1153058959534121150),(1284,65289927187904618030112904),(1285,1085498367919587536),(1289,161082346160172),(1291,37387422310425),(1294,531458844850053158),(1295,454903698565799961),(1300,14646962510098753290244),(1303,508942496182009897),(1304,140753462083647),(1305,9076653868811761819798),(1306,51682885427225),(1307,62129320009801),(1308,62126769553453),(1309,13221158932),(1312,35665710034617308832768041),(1314,1783487578738401321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076024,get4 s2076024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c01685090dc9 0x6dc23e87d88107 0x7b43bb8971099a 0xb4285828d0b82) (w 0x142c04186dc8153 0x174c1ae4083805a 0xb6429c83310aba 0x170449581b709b6)) (q (w 0x8fa0f6c257051a 0x10b43ea423b81b2 0x176c1f085a9074e 0xb641e180a90a9a) (w 0x1bdc49581b709b6 0x12642e081ed0002 0xbc26e85ab051a 0x31c016850b017e))) (q (q (w 0x18c372402f8106 0x24aa054c0e70236 0x405486d50212 0x8ec01786dd018e) (w 0x142c28484dd0106 0x2f4371402d805a 0x1b1c426402d805a 0x20e3c581cf005f)) (q (w 0x1dc2013c02707d9 0xcec37940a98526 0x10a426840bd8e3e 0x7b60af86aa817f) (w 0xce16080330585 0x17cc33384310825 0x15402d86350c7a 0x16e07389cc80ab)))) (q (q (q (w 0x17142be89470bd1 0xd7410085d48477 0x172424b42018636 0xa4e289841e847f) (w 0x1a22190c4f7108d 0x16741ca432b8016 0xe5627886608683 0x101220fc5b513c9)) (q (w 0x16d434e44058c92 0x10e6232864e8867 0xf5221dc1bf0a39 0x1ba224bc08108ce) (w 0x1a1225bc6eb09c2 0x13b438944b9884a 0x119c15144cb8e1a 0x4944c242a382ca))) (q (q (w 0x1baa092c7730236 0xc7412644cd8b12 0xba442b83f30736 0x1d4c24d82811336) (w 0x421787750d9a 0xc20e8124849b 0x1dcc1dd879305d3 0x31c174439b818e)) (q (w 0xba6000844b0936 0x24744c283f7103d 0xe6c174837d0cf6 0x1dcc05d844b0936) (w 0x28c170824d0002 0xa8c0df81cd018e 0x1e4a126c3bb06a2 0x49440f800307ee))))) (q (q (q (q (w 0x126c20e8003930a 0xeec00080bb0896 0x12ca174c42f0882 0x215c0b485d105fa) (w 0x1b3436781610ec2 0x11041ba82e90eea 0x934151800109ba 0xa8c04f842f039a)) (q (w 0x4da00cc019039a 0xa041618761038a 0x3c400085af01a2 0x400c84be813f) (w 0x137451d862a8033 0x27a418241378002 0x113c18241c58756 0x93649c89d2839b))) (q (q (w 0xbb430085530bd1 0x162c2c6813b001e 0x19c14842a383e6 0x1cd4033c0cb01a6) (w 0x207c21780010af6 0x5fc151891685d3 0x19c225417582ea 0x73417481750892)) (q (w 0x1dbc20a8427038a 0xe342398773092e 0x48c4c2881f06ea 0x1f6c0ac82e501ce) (w 0x6400084dd085e 0x55404084670b5e 0x4dc1a240678a52 0xf4c1d684e70af6)))) (q (q (q (w 0x3743b9800f06ea 0x55403380c701ae 0x119c00c800109ba 0x1b7a033c5290102) (w 0x56c03340d785d6 0x8ac09b86e280cf 0xa091c01900ce 0x1dcc251808501de)) (q (w 0xc6406882a50542 0x409186130eea 0xe00c80670776 0x39c07880050895) (w 0x22dc40f4019868a 0x112400c80ef930a 0x14a403380010eea 0x1cc49540198006))) (q (q (w 0x1fc16e868f0f96 0x13742bd87350306 0x1cc016841c80e7 0x4294800301e2) (w 0xc07786df0032 0xc03386c88007 0x7c4126833a8007 0x426e80030932)) (q (w 0x1a140e984928033 0xc21284dd0032 0x9c0f840198002 0xdfc17140278a5a) (w 0x137449c83e080cf 0x18b2039c4990002 0x150c2b784d5045a 0x1cc29680670b16)))))) (q (q (q (q (q (w 0xc212800109ba 0x282a00cc0190932 0xdec1f0852d0a86 0x426e80190b82) (w 0x6624c8003084a 0x1ce2f585c90c05 0x21a00cc0030032 0x1c741ec80bb073e)) (q (w 0x28d4078898507ee 0xa44067812481df 0x425e839f07e6 0x48e0788985146a) (w 0x49600c849b0dd6 0x11e42f5835b0d91 0x4963708003024a 0x1bca0aac7dd06c1))) (q (q (w 0x5540acc71d09de 0x14bc492824104da 0x11e42f183310eee 0x17ac2de823f0b92) (w 0x109400084dd024a 0x26aa092c0190006 0x1a0436841558eee 0x1c2a0bac1a90d9a)) (q (w 0x5d408986ff026e 0x9d40ee83d1071a 0x5a41bf800109ba 0xa089c1f10306) (w 0x105c1f041378bd6 0x426e8293024a 0x1c2a0bac1370006 0x1a5c34340ef81de)))) (q (q (q (w 0x17d409183f70a0a 0x48e2178001146a 0x11fc0a8876d0bc9 0x48c1f086bd0a92) (w 0x126c092801901de 0x1b241dd80030aaa 0x90413a82770226 0x4dc001842502ea)) (q (w 0x33c06482b881df 0x2ee07889850176 0x105c2a483650bc9 0x6405d86fa8227) (w 0x2ee07786f10d96 0xf82077c31b04a1 0x58440189cf0226 0xbd40c9861e8227))) (q (q (w 0x7e44a88201057a 0x17943d78331045e 0x273c0a784448247 0x546239842506fe) (w 0xf8420b85490245 0x4dc089815902a2 0x28d44c2847307ee 0x494001842509ba)) (q (w 0x3c404f8707037e 0x2ec27786d90e26 0x1baa04fc0190002 0x7c41f040198032) (w 0x1ebc4928549041a 0x2e405dc4250a5e 0x26ac07a40f189ba 0x7c414981d303b6))))) (q (q (q (q (w 0x1b7407885bd0ed6 0xc26e80bb0eee 0x64277809f024a 0x6600185eb0002) (w 0xf341bf886507c1 0xc2178447071a 0x16bc00c8467024a 0x2ee2f58488813f)) (q (w 0x642338003084a 0x12dc00cc09f08e6 0x11cc19d409f8002 0x10bc0bd838d088e) (w 0x1b242d7809f0006 0xe34480848881e3 0x150c2f5856b12fe 0x16bc078833f08ce))) (q (q (w 0x109400084dd085e 0x6604f80190006 0x1352078c83f0d09 0x16e42ce87b3045a) (w 0x11cc3bb854681eb 0x1a1407a893d140a 0x426e85430bd6 0x27c00c8003084a)) (q (w 0x150c2f587ae8227 0xc212809f0226 0x1eba001c00109ba 0x13742a18073063e) (w 0xb2c2f1409f8bd6 0x78c0f481bd08ba 0xf8401285c908f2 0x106421083870012)))) (q (q (q (w 0x14bc05b817f0aea 0x27c488855f04da 0x27e2f584dd03e6 0x150c22984050955) (w 0x44e27686e4816f 0x1ddc05b81238dd6 0x27c2f584430172 0x205bc0010006)) (q (w 0x44e37580030226 0x11fc089869510b9 0x44e00080030886 0x1794255849f0f65) (w 0x17ac2a1833b127a 0x4de20c840a824b 0x15cc29681d3129d 0x255c1f041518ad6))) (q (q (w 0x165c09b81510842 0x11c18485df0b16 0x7e43d98009009e 0x17943a08233037a) (w 0x258c36841378bd6 0x31c068814d02b6 0x255c184832f0ec2 0x5a40c186110502)) (q (w 0x2542e485df042e 0x108421483e1070e 0x157c48884dd0832 0x1d0405b81250996) (w 0x44c2f585e50686 0x240008003013e 0x5660ad846882a3 0x255c1f08865091e))))))) (q (q (q (q (q (q (w 0x15ac2b9852d0b66 0x157c26e844302a2 0x17ac2f28741024a 0x4001809f0226) (w 0x8e413b809a82a3 0x26e20c840b0ae6 0x24440c2813b001d 0x5d600080030abe)) (q (w 0xe1c32285b312ad 0x162c2cb8175096a 0x26c1f085c90bbe 0x4dc0a883b70d66) (w 0x137422185e50e82 0x4942af89110bd6 0xc05b809f0226 0xa40a5409b8002))) (q (q (w 0x255c2d181df096a 0x1374181830906d2 0x4942a483e10abe 0x26c2a581f90226) (w 0x2de0008003013e 0x5240a5815b01c9 0x5d400681ed012a 0xc0c05b8183030a)) (q (w 0x7e42af89110612 0x26c2a4854b0f66 0xc04f8113024a 0x4f44ab40958002) (w 0x15241f0854b03f2 0x25442785990136 0x40018113013e 0x56424440958bd6)))) (q (q (q (w 0x17ac2108443091e 0x2560018113012a 0x1b9204dc5ef1291 0x25437640b78006) (w 0x25600080b709fa 0x2de37284fd0dd9 0xfb2072c41907c1 0x1962089c0930a62)) (q (w 0x4962e1800d020e 0x12d209bc0950e31 0x1eca0a5c5090706 0x1e434541518a9e) (w 0x13bc0cd873e82b3 0x266413e41758b5a 0xdc41b6820f047a 0x14341dc417b868e))) (q (q (w 0x6a62f688ba8327 0x88a0e6c98b11c9 0x74e14680e101b2 0x268a0edc58d11b9) (w 0x11944b741dd8b22 0xa343c141f18206 0x7c44e4800e8403 0x118c07f897483e3)) (q (w 0x83627d83e881ff 0x83e10e83eb0a6d 0x177a10bc78111d5 0x140c460421d8b1a) (w 0xebc23d89928447 0x156c2078652845b 0x8e6409845e845f 0x132211ec0dd0941))))) (q (q (q (q (w 0x2ba112c221044a 0x9940bd424d811e 0x131a051c5ef0146 0x10b42c182c311c2) (w 0xcd42fe417b8b0e 0x7fe07681fe84a3 0x292132c3df0959 0x1f2436f40a588fe)) (q (w 0x109428680f084ef 0x126428382a681e3 0xc9c137836e84fb 0x16e42e485e284df) (w 0xa4e2c887368523 0x992151c2890d21 0x89c16b42a78902 0xa042d887470586))) (q (q (w 0x56447e812a8573 0xb2e2dd896c82b3 0x1b7a0f8c8ff03e1 0x11f405c42d785b6) (w 0x17c423087588173 0x9c414d42db884a 0x3442d286f68537 0x24401385210006)) (q (w 0xb6c1c0842505c2 0x1b52001c0eb0532 0x64c0e140198032 0x24233807907ae) (w 0x2052013c38107b6 0x6400186df021a 0xf82001c2db004e 0xd1c00cc23f1286)))) (q (q (q (w 0xe37680030be2 0x1d6a013c5131249 0x41c4ba40918212 0x2462308091001e) (w 0x1b7a075c0950e55 0x254373410d915a 0xe00180910327 0x11f44e785f10031)) (q (w 0x1bb40b085f1068e 0xe00180950e42 0xf8200cc3110e75 0xe141f040918b9a) (w 0xb6e2c088f6847f 0xa82171c3190f11 0x58405142db85b6 0x1c6c32e87168147))) (q (q (w 0xb8c20942e98da2 0x8f403542e381a2 0x173c1ea406b8256 0x3e211ec3d309b2) (w 0xa0416082bf0072 0xfa421e829c81f3 0xaf214ec4f30a46 0x1232151c2c10546)) (q (w 0xc7433f42eb82b6 0x1f9441087e285db 0x104025823c85eb 0x27ec18787fc847b) (w 0x13cc1bb866107d2 0x22cc0438a2885fb 0xa5c04840879196 0x47c02f815c8123)))))) (q (q (q (q (q (w 0x108c247405f829e 0x1f1c21f82a082bb 0xc461cb855c852f 0xa5a18fc3750c55) (w 0x11da14bc5230ce6 0xccc128432f8336 0xcfe2dd826484a3 0x82194c3290dbd)) (q (w 0x14bc28d40218462 0x10041d787ad0ae2 0xae01586de8463 0x12221adc50d0971) (w 0x37c36f43659316 0xda6240869281bf 0x163442a436d87be 0x23dc0fe815286e3))) (q (q (w 0x54e18b867706c6 0x1b7a0fec32d0dbd 0x5f436f4187830e 0xaae15586de82fb) (w 0x1b7a157c2af0dbd 0xab436f42b38566 0xc9e19386de855b 0x1b7a158c2b10dbd)) (q (w 0x38c36f42a98552 0x36e06d86de81c7 0x1b7a06cc0d90dbd 0x16ac36f40e181c2) (w 0x6060c086de865b 0x1b7a16ec2dd0dbd 0xa3436f42df85be 0xa3e14786de851b)))) (q (q (q (w 0x1b7a192c3250dbd 0x62436f41838306 0x62e0c586de8313 0xbba178c29905e1) (w 0x1ef436f42ef8532 0xe063e586de86f7 0x1b7a10ac2150dbd 0x209436f43859082)) (q (w 0xe7e3f886de8737 0x1b7a1dbc5e70dbd 0x25dc36f43b99256 0xf464e486de879b) (w 0x1b7a1e9c9eb0dbd 0x28cc36f43cb8796 0xf5e48486de87ab 0x1b7a173c2e70dbd))) (q (q (w 0x1fc36f4005800a 0x22604486de80ff 0x1b7a0f7c1ef0dbd 0xa6421c43db8c32) (w 0xc1614c830487d7 0x1b7a0ecc1d90dbd 0xb436f43a7874e 0x71614c81c4805b)) (q (w 0x1b7a100c2010dbd 0x77436f41db83b6 0x74e0e986de83bb 0x1b7a0f8c1f10dbd) (w 0x9bc36f42998cde 0xa4e14986de84df 0x1b7a13ec27d0dbd 0xbf436f42f585ea))))) (q (q (q (q (w 0x11042c387d085fb 0xdb200bc017002a 0x49c24743f388c6 0x9640e841278912) (w 0x12640a543f789fe 0x34c10482a48297 0x64431984b28413 0x14842b083c70b1e)) (q (w 0x10ec0e7837502d2 0x202c1fb882f0822 0xeec2aa825900c2 0x992030c1bf09fa) (w 0x12ca1fbc13f0746 0xf8e296857507c6 0xa82066c0cd02dd 0x1dd4481416f818e))) (q (q (w 0x187a200c6d70db6 0x13d4312822907ea 0x7bc1ed42298a46 0xa3c19282b087b7) (w 0x262c1df833e87eb 0xcfe23e8491125e 0x144431b88190bd1 0x167c22b89390a9a)) (q (w 0xea42df84550b46 0x18a402b85fe880b 0x149c509864680af 0x31c08d440b8a46) (w 0x104e23c81ec8237 0x105615f85851111 0x107607080d70551 0x16ec2e484810bbd)))) (q (q (q (w 0xf842108488884f 0x167426d8451075e 0xcec49e85e51032 0x11f42a185eb00e6) (w 0x17e408282928677 0x162c2cd82ae8527 0xb0c219875c885f 0x1052218c5870862)) (q (w 0x91220ac19b0b6a 0x69620a8331034a 0x10ce22d848508bd 0x231221cc47d0cd9) (w 0x144c257444586ee 0x4aa1bfc37f0a5a 0x1c603884650206 0xdaa223c52b11ed))) (q (q (w 0x972133c5ed04ce 0xdfc1f0444984a2 0x18c2225c59d0b92 0x247c0bc444f809a) (w 0x114e2f5894288a3 0x61e0fe81870561 0x157222dc1890561 0xc5c129829f040e)) (q (w 0x34418f8a1684a7 0x38c0a6429f8632 0x103c2ad43178116 0x117623185f8863f) (w 0x3e217dc0d105f5 0x22bc20340f981a2 0x62c0c480b90eee 0x1e5401c874688bf)))))))) (q (q (q (q (q (q (q (w 0x2ee23e80ba88cf 0x80a234c461084a 0xfc419042038416 0x2c31d420b8792) (w 0x1b9423586b68017 0x15e02b865487e3 0x10ae1ef83dd0855 0x185a239c319052d)) (q (w 0x1fc36e447788c2 0xc4c21f828280ff 0x121627184a688f7 0x258c128820904b9) (w 0x17ca128c2810632 0xca12ec0e901da 0x9741628a03006a 0x16c409786350c82))) (q (q (w 0xd623e80bc8067 0x11d205ec46305d5 0x14e4129412f8752 0x9442f480b70dda) (w 0xa041dd82c10662 0x31c31542518b62 0x7a60f486dc84bb 0x11f42f7839f0bc5)) (q (w 0x4cc01181db085e 0x704070816508c6 0xf4400740238dce 0x8c23181c102ca) (w 0xddc0c640238dce 0x60e0c186dc831b 0x118c098847d13b1 0x704011810302ca)))) (q (q (q (w 0x169c15540238dce 0xa3c18641658b22 0x8e04a80228383 0xb9a175c19b083d) (w 0x1b72044c5ef0112 0x79436e406f80de 0xb9e21e88c283cb 0xf62f0803d07c9)) (q (w 0xe02186c271043d 0xb7414682d1034e 0x936211824c873f 0x1f7c0a4846f0bd1) (w 0x106c211855307c2 0x23442480ad04e6 0xf821e8c0470086 0x106e22984290f2e))) (q (q (w 0x107e0fe808d0299 0x4a40d182cd073d 0x3840c08077083a 0xb7c2de814f051a) (w 0xf5406c81ee81c3 0x16f4070800f01fa 0x64a06cc6c903b2 0xf5c0dd804f133e)) (q (w 0x2027c5bd07a6 0x3c1e586e909ca 0x41408080fd0dce 0x1b7436486eb009e) (w 0x144419404f81b2 0x95c28081cf0dca 0x3662f285eb0dda 0x11e423f824d07c1))))) (q (q (q (q (w 0x8d411b84ef01b2 0x6440dd8923069a 0x53206cc6eb0dba 0x1ddc0fe808d0772) (w 0xa140a780d90a82 0x2b206cc04f051a 0xf0c24380450092 0x13ac00086e71296)) (q (w 0x7b4132846d0dda 0x2340a483a3027e 0x16f43bb834b03fa 0x12600686eb0dba) (w 0x121c20d827b0161 0x11f44eb83c30bc6 0xf4400087b30dce 0x11c0d9838109de))) (q (q (w 0x12416c844f0086 0x1b7414286eb01b2 0x16f40a78351051a 0x36c0074043809e) (w 0xe140f781ad0566 0x10c16e83d505aa 0x82021c5bd051a 0xdb42f48487013a)) (q (w 0xe0419283f70b92 0x11dc0f681450e86 0x22c071847d062e 0x3c071841f0eee) (w 0xa140c981070212 0x53c02780430b7a 0x23d41c083b68043 0x10e1ed802d051a)))) (q (q (q (w 0x17241a083af07c1 0xc5c1c0854f0bd2 0x107c3bb80430592 0x3c14280e30656) (w 0x11f408381090d92 0x16f40a78193020a 0x4e400740438042 0x53404681f9062e)) (q (w 0x6d41dc8381028e 0x1d6c3724047836e 0xee404a86e7041a 0xe04046814d018e) (w 0x11c2a0834d0eee 0x1436e828d0dda 0x53c02186e9050a 0xf82023c021005a))) (q (q (w 0x273c13989cd0462 0x11f405c88cf0e82 0x64c2f580730a86 0x10c0028285008e) (w 0x16364814f0042 0xb7c09684630325 0xa640a78043000a 0x8400282df0766)) (q (w 0x2440074005851a 0x11e20483c68087 0x126451847107b1 0xa9a027c5190db9) (w 0x17ac05240918b76 0x3662418404814b 0x10e206dc461067d 0x16c416240e188c6)))))) (q (q (q (q (q (w 0x4061a4826681fb 0x74a083c4370249 0x11940f8412585be 0x2e62f580b88253) (w 0x119a096c5bb07e5 0x16d439f41398b62 0x51618c82da827f 0x8ea0a3c5b902c5)) (q (w 0x16e411c414d8aee 0x1ae0ab806a82c7 0x5a0abc4f70415 0x15e40bd4017819e) (w 0x5ee13486dc819f 0x1b720c0c26b0db9 0x5f436e41a384da 0x6ce12f86dc82fb))) (q (q (w 0x1b720dac2750db9 0x142c36e41b78a2a 0x76628b86dc83a7 0x1b720f7c50f0db9) (w 0xb8436e41f18a22 0x35606a86dc8417 0x1b72106c2630db9 0x75c36e423184c2)) (q (w 0x20604086dc83af 0x1b7203bc0770db9 0xb9436e406d80da 0x8e616e86dc846b) (w 0x1b720d3c1a70db9 0x6c436e41ab8356 0x6be0d786dc8363 0x1b720bfc17f0db9)))) (q (q (q (w 0x1ec36e4185830a 0x6b60d686dc80f7 0x1b7206bc0d70db9 0x79c36e41e183c2) (w 0x78e0f186dc83cf 0x6ea0dcc1bf0371 0x6fc0c741bb837e 0x8ee0df82f2831f)) (q (w 0xbc2126c1bf0a3d 0x6fc177425f837e 0x9862aa843a837f 0x98e2de884b05a1) (w 0x287a132c2330371 0x285a133c4850ba6 0x9a617d84a50ba6 0x9ae0d1817f03c5))) (q (q (w 0x29e11a8077014d 0x7ba00bc01700d1 0x167426984db0372 0x61a034c93d0a86) (w 0x38e2d0858d01c6 0x7e20c3c0d506d5 0x215a0dcc1a3041a 0xe0c0ca420d8632)) (q (w 0x82c408426d830a 0x14ec18f4273835e 0x2cc01f80ae84eb 0x17940a885e2807f) (w 0x5b429d861e815f 0x1254291838b098a 0xcd4275819b0b6a 0x22e445040b38666))))) (q (q (q (q (w 0x91444485390b0a 0x13620a8c19b0b6a 0x29a0d8c3ad0362 0x2a40f340a7835e) (w 0xf32054c2cf05aa 0x6cc0fc41e78306 0x7c00e87608367 0x7e18a8282803b)) (q (w 0x28720aac5bd02a9 0x91612588d3032e 0x6ea054c0a903c9 0x9c40aa82d30096) (w 0xdac08081b511b6 0xd0a080c20b068e 0x14bc191415582fa 0x12041e186a30082))) (q (q (w 0x34004876307c2 0x6c2004c5670aca 0x98a006c04f0a86 0xaa2020c54b034e) (w 0x55606a818702aa 0x61e0f781ab03a9 0xa4a0d3c19b0f89 0x219417f4125824a)) (q (w 0x6ae231812d0176 0x6c635683a5001d 0x3d20eac58b0439 0x150c34280f58f5e) (w 0x98e0b382f4843b 0x153c0fc817f0f9d 0x17942c685cb07c2 0x9ee24c85e30522)))) (q (q (q (w 0x7e413b817b06d5 0x178c2f285cb0a9e 0x59c137427781aa 0x1c4c133871084df) (w 0xa460b089ce8507 0x1143a5826b0dad 0x27bc2b48539071a 0x104c30e84270786)) (q (w 0xc3c186404588fa 0x12cc1ba802910d6 0xa0c0db817f0a5e 0x7dc2f1417f81ee) (w 0x16ec23e81f788a6 0xa4e3a089cc84d7 0xaf41c6853901ce 0x11f40cd81a5034e))) (q (q (w 0xa9e0b0868c8533 0x6d40d483e501c9 0x3962a1807303de 0x1a426d804b1399) (w 0x16742a187410b72 0x15c2025c47d127a 0xebc1f084210a62 0x113c4e6404b8096)) (q (w 0x782034c00f0212 0x2413581bd06ce 0x11f4351829b0432 0x152c20b892501e2) (w 0x13c21281b50ae6 0x13e03b800e8013 0x8640f4406f80de 0x1d9c1af40778426))))))) (q (q (q (q (q (q (w 0x6b4084820081e3 0x438741098472 0x6b625483d88353 0x115207cc33101f1) (w 0x17942cf895311f2 0x1a920dec5bb0bc6 0xae20f0c1790c72 0xccc0cb8449117e)) (q (w 0x1a0418c815306be 0x7a611a8a0882a7 0x1bc231815b0dc2 0xa5c388420181fe) (w 0x171412842198e2a 0xae437680a10c42 0x4ac07389330666 0xa042dd8153029e))) (q (q (w 0x1bac10680cb018e 0x3fc231806f0402 0x64c18c820908fa 0x118c0ad81e88143) (w 0x6841f7878c8403 0x39c35880fd07c2 0x32c4f6812b001e 0x118c1048857018e)) (q (w 0x8bc31a429b80de 0x174c00e8179072e 0x10b406384410ec2 0x28dc23187490256) (w 0xc5418e80ff00de 0x195c0bc8760803b 0x442fe86510c6a 0x24cc00782270342)))) (q (q (q (w 0x74073810301fa 0x56c14d831d062a 0x28dc03782010e16 0x1c7c23e80ff025a) (w 0x164c05081370e3a 0x1aa42748446803b 0x5e431a863f0ca6 0xa8415282070b0a)) (q (w 0x1b2406881450cbe 0x2862d683190412 0x126c1bb82670801 0x1582050c3190142) (w 0x17f420782490a7e 0x81c0bc86350ca6 0x34400c8145054a 0xc6439986d9072a))) (q (q (w 0x7418c82090142 0x13a422840a18b26 0xa942c085850c42 0xcda081c2090542) (w 0x174c13a41a1912a 0xef43d084c48403 0xc442ad8221044a 0x8042e9861f072e)) (q (w 0x28dc00f8103063a 0x1c7c36885ad01a2 0x164c00e80a10e3a 0x7a414d870c803b) (w 0x3fc096815b00de 0x254390847d0e9e 0x130a050c3190e4a 0x16140428397073a))))) (q (q (q (q (w 0xa84152820710a2 0x34400c8a17028a 0x11cc10480a10da6 0x16b42c983190e4e) (w 0x6600e87170e4a 0x56c4f6804f0265 0x3fc06b846301be 0x13e00c801d88fa)) (q (w 0x50c04b806d0155 0xf82042c3810772 0xfc058808f0132 0x25c0fc408f93ba) (w 0x121c01f80b1011a 0x23c1ef809106d2 0x42a01fc5bb00da 0x172421a83b50276))) (q (q (w 0x25e2dd83df07ba 0x3040628433091d 0xcac4c08423001e 0x1b8204cc3e1076a) (w 0x1ba2050c3b90212 0x284370823903ce 0x702050c6ed072a 0xfc04785cb027a)) (q (w 0xee4036815f010a 0x154c20180ac810b 0x7044508141132e 0x8c41c081f90f66) (w 0x57c03680850302 0x21635b83b908fa 0xfc047830912b5 0xde4003406d80da)))) (q (q (q (w 0x4d408a86270792 0xa1c18085590582 0x1e44085c70efa 0x6743288391008d) (w 0x6b420786c5008f 0x53c120806d000e 0x28e41af835d1102 0xee40ff80850662)) (q (w 0x9e405085b1018e 0x8c40fc406d8b26 0xcb41fa803f0302 0xfe37486b70306) (w 0x1582042c15f0d6d 0x23e1cb861f081e 0x5342ae84c10585 0x23c3da85270b02))) (q (q (w 0xcd419983310b62 0x11e2078046815b 0x1f2058c2790d6d 0x3b4074857f04ea) (w 0x2b43da85270222 0xcd41998363011e 0xfbc04b809880fb 0x11f4375807d035a)) (q (w 0x2c419982b50b76 0xfc2c98279010a 0x9e4042806d072a 0xe6201fc6c90142) (w 0x1e3be80070aae 0x28e400380470c3d 0x9242d8888106be 0x28401f86eb06ba)))))) (q (q (q (q (q (w 0x1e37685930d92 0x8e403f82fd0e5d 0x174c2ae403f8e26 0xc6c1a988770a7a) (w 0x1fc37440478626 0xc3c01f8a370dc2 0x1cc40c682a8807f 0x42411c807f0772)) (q (w 0x164c01f87330e2a 0x199c32d403f861e 0xd5433c81970ca2 0x102408f406d866a) (w 0x1f632a86510cce 0xc4203fc0130cf2 0x1fc1ac808f8ba6 0xc6c189806d1102))) (q (q (w 0x164c01f86eb0b62 0xd840ce807c807f 0x1f62d888810cf2 0x1b24003803f0dd9) (w 0x1e0c98019009e 0x1b8a00cc3c10881 0x3c2003c6e5000e 0x11740f485a7029e)) (q (w 0xfe2318235020a 0xfa027c4c10299 0x16ec23e80ff00de 0xdd40db862a807f) (w 0x1b3c07b8a170506 0x25e18c80070356 0x218c2d387fb0769 0x118c11a845d1326)))) (q (q (q (w 0x197c0f084468133 0x8240688a1f054a 0x7ec04c86c90632 0x1c2f585550172) (w 0x6f2050c5bb08fa 0x2542f5846301f2 0x9aa058c5b108fa 0x54c0a789cf01f2)) (q (w 0x215c06580b10db2 0x28404b85b1129a 0x25400385eb0412 0x1b4a04bc47d0632) (w 0x23b2050c73d0356 0x285c104814504d2 0x2640fd86d301a2 0x25c050870d0172))) (q (q (w 0x17ac2aa847d0b76 0x2543738319000e 0xf8421080ba812f 0x17ac231812d10c6) (w 0x87a04cc47d000e 0x17241f085310126 0x114c42785e302fa 0x24e2dd847d0bd6)) (q (w 0x255c2a5830b069d 0x11f42f58435084e 0x10644b440a18b76 0x6dc0c183e307c2) (w 0x7f404940b18bd6 0x68c1af83310177 0x4641da805a8183 0x16440ea80c70a92))))) (q (q (q (q (w 0x304187837b0552 0x42423e85eb0d92 0x2e40be80050472 0x26404b80070dc2) (w 0x14dc2a4857080b7 0x26604c86c88183 0x10a405880c107c1 0x53c1428241139e)) (q (w 0xcc4050835f06ba 0x16ec23e85eb109e 0x68c30080ba8183 0xad404b80070182) (w 0xa1205dc09900b6 0x1f437540c183da 0x1f623e83310182 0x1f442781a30125))) (q (q (w 0x1f62dd847d0bd6 0x1f2049c0a507c1 0x2ec187831b0626 0x16c04b80070132) (w 0x1e0c981230dca 0x2fc35f862f08d5 0x1c371405b81a2 0x1f60bd890c800f)) (q (w 0xd1c08080410fed 0x17b41a887530d9e 0x1d4c05186ce8083 0x10342ad409786a2) (w 0xc742e9809b072e 0x99c2d687150206 0x28a04cc0d1003e 0x16ec04c809b8416)))) (q (q (q (w 0x26c389409988fa 0x164c2dd80970132 0x1f41b9409781c2 0x3542f781610652) (w 0x6ca04bc09700fb 0x178c1b785cb02f6 0x67c100861e8133 0xcc43ca86ed0dd6)) (q (w 0xc7418a805f0132 0x1b2439e80d1061e 0x25c03e85b10bde 0x3842c9847d0b76) (w 0x10204bc6e5000e 0xd1c15340418b76 0x6d42f7804102fe 0x25c23e86a303e6))) (q (q (w 0x24a020c00701c2 0x1e540738191008a 0xa4415383311266 0x6d42f786d902c2) (w 0x38423e86a303e6 0x14bc22640458b62 0x23cc3748011036e 0x1bac0cf82670522)) (q (w 0x26419888810f2a 0xc3c0b4801f00be 0x114068873d0f82 0x16ec02085b10502) (w 0x1a8c04f81fb0bde 0x106003809708fa 0x1b92003c07d000d 0x2282003c0070082))))))))) (q (q (q (q (q (q (q (q (w 0x167c22a40418a72 0x1e0038192808b 0x1f600780dd04d9 0x20410c83a503b2) (w 0xfe07f8319007e 0xfc04bc5eb1269 0x13c129403f88fa 0xccc15c86ed0c42)) (q (w 0x39c49980fd0662 0x16ec0a9814f07d6 0x3a027c281056a 0x1cbc03881d904da) (w 0x13c399847302b6 0x83406380cb01a6 0xfc07f808108fa 0x17ac0ad8490807f))) (q (q (w 0x118423e803f084a 0xd141d2807c807f 0x25c26e80ff0102 0xfe003847d007e) (w 0x1ec136838304b9 0x279c36b800f03b2 0x1b6c367847311d2 0xdf41458178809f)) (q (w 0xa944358207094a 0x34418c81450412 0x118423e83bb009e 0x1c64a686c8809f) (w 0x13e23e8097009e 0x279c00783830c55 0x1374230847d11d2 0x253439a407b868a)))) (q (q (q (w 0x1c30780d100f6 0x11f401f804f012e 0x46201fc6e3000e 0xf844b680e70c5e) (w 0x25542dd86171282 0x64a027c47d08c2 0x185443b403f807e 0x267a03dc01f0542)) (q (w 0x56c094407d824a 0x1f2040c6c901ae 0x1a03ec47d0b76 0x187a01fc03f0102) (w 0xc4c047408183d6 0x1adc13c825b01de 0x11f401f84770dd6 0x1bb201fc6e3000e))) (q (q (w 0x30c01f800708d2 0xfc23484cc807f 0xd9201fc193000e 0x17bc23e84610122) (w 0x23e0c9803f000e 0x64c001800901b5 0x17b42aa80070776 0x272003c03f011e)) (q (w 0x15b426a84d70762 0xfe24e81a88013 0x41411a80a70151 0x74c24c8307035e) (w 0x12d2047c5b90d92 0x1d241658591047e 0x14842db84b2812f 0x15842ae86bd081a))))) (q (q (q (q (w 0x14e4090824101e6 0x126426a81e503c6 0x2aa04dc18503a6 0xf8421581d70052) (w 0x1ac42458133032a 0x1bc04d815b01ba 0x61404b800901fe 0x190c231847d042e)) (q (w 0x1c2dc81d30932 0x9ec2eb82508013 0x24cc0c8833109aa 0x25c073800901fa) (w 0x16e42318217030a 0x74c321849b08fa 0x227a004c0070932 0x1c436740978272))) (q (q (w 0x26c00486e48137 0x2427e86e48013 0x11cc37440098dda 0xb9c3e3409b90be) (w 0xddc10686810632 0x1c5439885b10502 0x2442f809b0e4e 0x26e0e9829e8013)) (q (w 0x217c4a684730e21 0x253438a409d8136 0x1b8c0038009013a 0x7ec22480968013) (w 0x7142598029060a 0x8240b780cb02b6 0xc6410686d502d2 0x126c0e9829f0d02)))) (q (q (q (w 0x4dc1408095000e 0x1ca201fc009007e 0x13f401f809788e6 0x2409b87210e5a) (w 0x26c0474009812a 0x4c201fc009000e 0x118c082823500de 0xa5c36b815b01fe)) (q (w 0x8d41ff406f8632 0x1b6a047c463020a 0x6bc23e808f00de 0xb8c374406f90be) (w 0x24003803f00de 0x1b5201fc6e30dca 0x1340548235053e 0x74c33e8147103a))) (q (q (w 0x1c0d785b90932 0x1cb427e8097012a 0x2401f81370e42 0x8f40074009812a) (w 0x4bc41581cd086e 0xfe23083bf0752 0x1c00481f10dce 0x190c17f4009812a)) (q (w 0x11f449e859d043a 0x64c026c0730bd6 0x26003800903de 0x1be13985a10fe5) (w 0x74c321833d04f5 0x1c341f487110932 0x3dc0b080db093a 0x17bc07285b90e2a)))))) (q (q (q (q (q (w 0x64c070806f08fa 0xfa037c0070012 0xa7436b408f83e2 0x1ba204bc6db0da6) (w 0x34437286ed07d2 0x39426e81d3012e 0x64c070808f0bde 0x1b2204bc0070012)) (q (w 0x5c019409b81c2 0x1bb41fe829d071a 0x26c43a3819101ce 0xc3c02f80990662) (w 0x26c068873d0dca 0x11f403782810b62 0x12ec2dc85ef01ca 0x1c0048193011e))) (q (q (w 0x39404780b7012e 0x1c00485ef0326 0x7e414782ae8013 0x60c196818703be) (w 0x5e0f7849904fa 0x1a9c0bb82f900c9 0x25ac1c983f90a4a 0x55c20780150f9a)) (q (w 0x10c0fc403386ee 0x19c0a581871272 0x126413e8183065a 0x3600681ef0b72) (w 0x77c1f3895d0551 0x60c19684b1096a 0x10e06a849903a6 0x1bbc1a7800b02c5)))) (q (q (q (w 0x1dc2e4843503c6 0x8fc0f981f50426 0xf9c29a8387004a 0xcb425884b50c86) (w 0x126401681d30306 0x1c004808f08fa 0x1540ab86528017 0x15600d81770c6a)) (q (w 0x1f1c18d844507d2 0x1eac388801d0d9e 0x1c5438587b90e1a 0xacc3bb401d90be) (w 0xa540848983001e 0x741468239035e 0x1c004800b011e 0xcc407381628017))) (q (q (w 0x169c0c882bf0586 0xac40f1827f0b42 0x84c10d8387004a 0x12d40ef83e70a6a) (w 0x74c0c1832d0962 0x762d880070932 0x1b9406b82fd0dd9 0x5da012c08f0dd2)) (q (w 0xc6c019801b123e 0xddc1ca83e913f6 0x21f403f401b8dae 0xc4c03680c90b0a) (w 0xe541f488910636 0x16c400d86e906ee 0x6e376808f10be 0xfa44fd820300a9))))) (q (q (q (q (w 0x1c6c3d386d1072a 0x23c42f801b006a 0x7404786e5004a 0x1c23e808f0016) (w 0x2e04a86e70012 0x2c400681d7002d 0x3603985b90926 0x4dc01e814f0291)) (q (w 0x83c18483030bd6 0x8742b581b90d32 0x1ec41f0842107ca 0x1cc2f5804d001a) (w 0x16e4005854303de 0x1b4a005c009000e 0xfc436d86d705fa 0x5541b980c7029e))) (q (q (w 0x10c1a1817b064e 0x98c23e808f04ee 0x3542f7819301ca 0x16e4004800b0046) (w 0x269c2f14007800e 0x69419880e7071a 0x262dd8a010bf6 0x115c2cf838d02a1)) (q (w 0x6ea005c5bb08b2 0x113c2f48541046e 0x1b8c1988670801b 0x4142cf85a7001a) (w 0x16ec370899f08ba 0x36070800708fa 0x1aec338822b00f5 0x1c27786e30632)))) (q (q (q (w 0x1ad200bc00d0b5a 0x280c36b86d300c2 0x21c41c7401b8f16 0x11841b2401d82ce) (w 0x22bc4cb801d0036 0x172c20385e501ce 0x11f42dd87f3068e 0x5c26f85ef0122)) (q (w 0x363708007001a 0x2c23180710dc5 0x17ec00480e70bde 0x13bc2d6847d001a) (w 0x39c005400d800e 0x1bac00686ec802f 0x195c34f400d8326 0xf0c1d8800e8037))) (q (q (w 0xf842e483e10276 0x140407482ec803b 0x1ac41f040258cd2 0x118c11681050596) (w 0xcd402b86e48067 0x29043c380cb0666 0xc6435d815b10ae 0x1b842d886e304ae)) (q (w 0x440708033037e 0x11f40068463042e 0x1b92006c00709fe 0x21dc23b82270a02) (w 0x21ec36482850e76 0x95c18c86bb0ce2 0x1b92008c00708fa 0x17bc0b080db0cd2))))))) (q (q (q (q (q (q (w 0xd1c20386c901ce 0x4437086e30bde 0x46006800708fa 0x18a42ff81c701f9) (w 0x8240658333032e 0x95c18c820d0ce2 0x13fc008828102d6 0x21cc5224033800e)) (q (w 0x1c5a012c669004a 0x33400f8025009e 0x1b4412380d10e7a 0x7c01240358502) (w 0x8ac372873d019a 0x17bc0b080db0d92 0x441408033006a 0x1b9c3768007001a))) (q (q (w 0x1b9a006c0070cd6 0x3437640118cd6 0xdc15b83a0801b 0x210c0b981990862) (w 0x66c0b6849510ea 0x1bac374832f07f6 0x10200fc25709fe 0x66c15e82eb0662)) (q (w 0xb0c14485dc804b 0x1640298115022e 0x66c2d683fb0a02 0x5420580808067) (w 0x69c19783fb0a7a 0xc4c27f8a3904ae 0xca00ac5ad145e 0xce12b80150166)))) (q (q (q (w 0xc6c18985d30101 0x13fc12b801310f6 0x172433a83e08027 0x21a445040358b3e) (w 0x22c18b83810a9e 0x1ac401a847d00ea 0x3641f0403588c6 0x1443f34037877e)) (q (w 0x118c03e86e0807b 0x167c23a4041801a 0x11f40ba8025071a 0x10e23e800b01ce) (w 0x1c94362838d0079 0x2c22b806b0256 0x95c05680148017 0x1bac37286e309fe))) (q (q (w 0x8c2dd800b01ce 0x37c00384ff0082 0x3fc23e8463001a 0x216403086e88017) (w 0x1b8c37280350d6e 0x1c01185bb0016 0x3406f89ed001e 0x2e07f847d08c6)) (q (w 0xe341d5856308e9 0xe0c0c5813f0062 0x1bac00f819b065a 0xeec27f85b10886) (w 0x1e407386e3006e 0x3c005895502b2 0x11f400380df13da 0x10407f8023021e))))) (q (q (q (q (w 0x2e0ad800d08c6 0x3e19681fd08b5 0x11f42a683af0525 0x7e1a180ae802b) (w 0xda011c11b083d 0x21ea018c46112aa 0x143758361008e 0x13fc00682570dc2)) (q (w 0x2243714035800e 0xd600680350dc2 0xbdc374831b0451 0x1b8c12b800506c2) (w 0x1ba417e839505ae 0x13fc370802d0dca 0xc40068035000e 0x1ad2016c47d006a))) (q (q (w 0xcb413085cb10e2 0xcc436b85e306de 0x1b643698299146e 0x13fc2d8847d0b76) (w 0x1b2201ac5ef000e 0xfec37540378016 0x1c016825700c6 0x33c019403d806e)) (q (w 0x4c01e87250336 0xb423e85bb001a 0x1b8c01b800709fe 0xa6430685008067) (w 0x17bc37586e50336 0x340198329006a 0x13fc01685b10016 0x10c3754033800e)))) (q (q (q (w 0x13fc016803308c2 0x640e84033800e 0x14e40b480c712c2 0x10b445082ab055a) (w 0x6612b859f0b4e 0x17640b4886f09b5 0x16ec2d380190556 0x57400e401984ae)) (q (w 0x6200ac47d002a 0xec407389cd0b22 0xe6c15483b90236 0x5a4031847d09fe) (w 0x76a00cc2570d06 0xcc415d88a10236 0xc3c1c08a2f0a9e 0x1f8434181690032))) (q (q (w 0xb423e800d00c6 0x1c12b803309fe 0x39c0b289cc8033 0xaa41dc811b0762) (w 0x28bc2a78a30803b 0x5a400e830f0702 0x1b9403186830032 0xcc23e800d04ae)) (q (w 0xb415a800b0476 0x663718037000e 0x96441780610ef1 0x31c1bc877e803b) (w 0x39c20f82a30582 0xcc40fd8317002a 0x1b4c00e86b504de 0xca42f785b10b76)))))) (q (q (q (q (q (w 0x15841268204803b 0x104403085010446 0x8a01ac4ff04b2 0x1adc18b801501ce) (w 0x17bc2dd8063006a 0x7c00e86e50652 0x11f42dd80190bde 0xcc003802d0016)) (q (w 0xcc23e8031001a 0xe422180fa802b 0x21e41b082468033 0xe42fb861b0032) (w 0x1e2c08e811f016a 0x22cc0af8083005e 0x2c00a86c9029e 0x540b0800709fe))) (q (q (w 0x21402e88768033 0x21ec1b083130636 0xbc12384ff029e 0x1c01b801502be) (w 0x53c009871c803b 0x642308043002a 0x4e00e800709fe 0x77410a81c3031d)) (q (w 0x46408e80c700a2 0x188c28483e101ce 0xefc06c84570c96 0x4c1d4803f025e) (w 0xdc00e82b50476 0x2c23e8007001a 0x642308015029e 0x2e376801502c2)))) (q (q (q (w 0x3627780170049 0x694006838d0089 0x1f2006c4ef0b76 0xec024401388c6) (w 0x222c08e832102ae 0x231a00ac06306ee 0x187a00bc8cb0cce 0x105415f83f9050e)) (q (w 0x91400b8357034e 0x66c3f082430496 0x10a00bc5b109de 0x4200cc4ef08c2) (w 0x1cb2008c0070016 0x2e0058011012a 0x1752008c4ef0dd5 0x1f741b1401d849e))) (q (q (w 0x49c0f6878a803f 0x73c0b482ab126a 0xc4c43b82270396 0x1c00f830f0632) (w 0xf8421085a10b1a 0x11f42dd85e30b92 0x2c19884530bd6 0x143407a40238326)) (q (w 0x17ac2a1869906b6 0xa443684025884a 0x1a843328338805b 0xbe2aa85d50a56) (w 0xdc4014c0290619 0x1634388870b06fe 0xb2018c5310b3a 0x1c5a019c00b0bd6))))) (q (q (q (q (w 0x18c001871b06fe 0x5a4018845d0066 0x68411381cb039e 0x1634017830f05ee) (w 0xf842e2859f0b3a 0x213c22985e30b92 0xcc42f585bb08fa 0x25400585550dce)) (q (w 0xe22001c0070046 0x84417483ed01c6 0x118c4b3857504e2 0x14c42108489126a) (w 0x1c001802f8936 0x114c2f185c907c2 0x11f442785e50a86 0x1b9c19885eb0b76))) (q (q (w 0xe01180950016 0xaac0c487bb0225 0x122449a84630476 0x7c18783190842) (w 0xf842108351056a 0x178c2c685a10b92 0x17ac2dd847d109e 0x1b9c003800b08a6)) (q (w 0x21c016401f8662 0x1aa43528463029e 0x17542958489091e 0x6f2011c4210aaa) (w 0x3fc231871b0362 0x11f42f2854301c2 0x624155402d8bd6 0x1c7438d823b0012)))) (q (q (q (w 0x6240144009856a 0xa62988967074e 0xa400c837f0e5d 0x9c42ba836b04be) (w 0x8c187802d0012 0x163400385b1056a 0x150c2e285a10b3a 0xf8429884210bca)) (q (w 0x213c22985e30b92 0x254373847d0b76 0x1a004c00b0bd6 0x17942a1884f005e) (w 0x16ec2f185c907c2 0x17ac04a86e708fa 0x26004800b08a6 0xcc404a8003003e))) (q (q (w 0x205c2c6844a8007 0x11f402685e311aa 0x114c2f580070b76 0x1c8200cc4dd0016) (w 0x140c00c80eb004a 0x66005800709de 0x17ac2dd847d109d 0xc0fd86e7003f)) (q (w 0x2c19880950032 0x124c32482648007 0x16ec2f581f68047 0x284049402588fa) (w 0x53c00289cf004a 0xd4400585eb06c2 0x30c001864d08fa 0xb623e80bc8053)))))))) (q (q (q (q (q (w 0xbe234805b0e2d 0xcc148847d0bd6 0x11f42f58025005a 0x41c034402d8016) (w 0x7c229846901c6 0x16842cf85e50a86 0x16ec2f5847d0bc6 0x4373802d0e16)) (q (w 0x9414880290016 0x4373847d0bd6 0x17ac05e40318016 0xbc368403388fa) (w 0x1fe2017c47d0bd6 0xd0c1a4827104be 0x17ac019802f068e 0x1b8a017c0070016))) (q (q (w 0xc419e80358052 0x7c0fd80088063 0x2600580010dce 0x12a00fc0330015) (w 0xd41a1883f0692 0x24375854300e6 0xc415a85b10532 0x42f580290dce)) (q (w 0x6001800b000e 0x1c42001c0070022 0x262c30440098046 0x13403980090e42) (w 0x140c26e80030a86 0x2c2f5800709f2 0x2600080950032 0xc02680230e51)))) (q (q (q (w 0x25400c8009056a 0x1c00084dd09f2 0xe441e240018016 0x11ec30388d10392) (w 0x2782001c24b0efa 0x194400e801b0afa 0x82412582430006 0x10fc15240038632)) (q (w 0x2618c81710d36 0x17ac2a180730095 0x2fc360401183e6 0x6623e800b0bd6) (w 0x1b12001c5ad0005 0x155400c8003017e 0x412a800b0bd6 0x9a001c00708fa))) (q (q (w 0x11a4001401b8a5e 0x2fc35e40038016 0x1ad200ec47d0bd6 0x87c063808d118e) (w 0x8400981fd001e 0x14bc23e845f051a 0x954001801d0172 0x2c00082410bd6)) (q (w 0x95400c4003800e 0xc007c001000e 0x2e42f5852f004e 0x9040038255003a) (w 0xe374800b0002 0x155400a81ed0d69 0x1c00082550016 0x54234800e802b))))) (q (q (q (q (w 0x2400e80130042 0x400382550016 0x1b92001c00308fa 0x740098005002a) (w 0x1c12a86e90012 0x11f4000824106b6 0xc005804d0a0e 0x1cbc00d80b88007)) (q (w 0x13e402687130e4a 0xc26e84ef0a06 0x17ac0008241000e 0x3436240038016) (w 0x2c2f583cf08c6 0x187a002c47d000e 0xa640d283330722 0x11f412582430db2))) (q (q (w 0x5c37540098b62 0x1400585eb0012 0x400382550006 0x1600584690dca) (w 0x8ec155802b031d 0x1754247815b061e 0x10842b8852111ee 0x8cc26d83af07c2)) (q (w 0x16742d085c50f66 0x440ea85e50a0e 0x150c0268073127a 0x2c2f58241000a) (w 0x16ec000800706a2 0xe00182b508fa 0x140c02689350e49 0x11f400184dd09de)))) (q (q (q (w 0x64c003800b0bd6 0x16017802c8007 0x11f4370810d0dc5 0xc04a86e7000a) (w 0xcc401240058016 0x91c37589cf0532 0x142d8847d0bd6 0x2c00186e7000e)) (q (w 0x443514005812a 0x11f42a185e5068e 0x237c16340098bd6 0x1c22e833b0d92) (w 0x17ac2a187410b76 0x243d3871708fa 0x141c000824106b6 0x2c04a86e7009a))) (q (q (w 0xe34163400d8006 0x8cc00f84db0da2 0x1e9c00680110f66 0x141c2ce80090e2e) (w 0x1341ad893d0bca 0x17ac00082410a86 0x1b9c23e85bb000e 0x2604a800b0006)) (q (w 0x205c38e801b0d45 0x2400284ef11aa 0x17ac00186e708fa 0x1c0008241012a) (w 0x16 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  intro h15 h28 h44 h46 h60 h64 h79 h81 h106 h126 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u42 := (R (R (R Z3970 u15 15) u79 79) u106 106)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u62 := (R (R (R Z3979 u15 15) u79 79) u126 126)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2341 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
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
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u112 := (R (R (R Z3972 u15 15) u48 48) u79 79)
  have good : Claims4 f s2076024 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1080 21),(R u101 Z1985 101),Z3326⟩,⟨Z187,(R u57 Z1239 57),(R u127 Z2420 127),Z3651⟩,⟨Z546,(R Z1470 u157 157),Z2666,Z4035⟩,⟨Z923,Z1751,(R u57 Z2925 57),Z923⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1130 21),(R u112 Z2051 112),Z3441⟩,⟨(R Z376 u136 136),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2551,Z3810⟩,⟨Z597,Z1527,Z2753,Z4104⟩,⟨Z956,(R Z1787 u33 33),(R u121 Z2941 121),Z956⟩⟩,⟨⟨(R u65 Z116 65),Z1182,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3498⟩,⟨(R u65 Z443 65),(R (R Z1364 u28 28) u155 155),Z2613,Z3906⟩,⟨(R u78 Z702 78),Z1580,(R (R Z2830 u53 53) u63 63),(R u78 Z702 78)⟩,⟨Z990,Z1831,(R u121 Z3040 121),Z990⟩⟩,⟨⟨Z160,Z1214,(R u112 Z2254 112),Z3560⟩,⟨Z499,Z1425,(R u60 Z2649 60),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u112 (R u78 Z819 78) 112),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2884 u64 64) u184 184),(R u112 (R u78 Z819 78) 112)⟩,⟨Z1037,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u127 Z3259 127),Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1084 21),(R u101 Z2000 101),Z3352⟩,⟨(R (R (R Z272 u5 5) u14 14) u38 38),(R u57 Z1251 57),(R u112 (R Z2482 u110 110) 112),Z3668⟩,⟨Z558,(R u85 Z1487 85),Z2676,Z4046⟩,⟨Z927,(R (R Z1762 u97 97) u106 106),(R (R (R u57 Z2929 57) u58 58) u185 185),Z927⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1144 21),(R u112 Z2057 112),Z3449⟩,⟨Z396,Z1335,(R (R Z2563 u58 58) u178 178),Z3817⟩,⟨Z612,(R u78 Z1538 78),(R u62 Z2771 62),Z4125⟩,⟨Z968,Z1799,(R u121 Z2945 121),Z968⟩⟩,⟨⟨(R u65 Z127 65),Z1191,(R (R Z2192 u44 44) u171 171),Z3505⟩,⟨(R u42 Z463 42),Z1375,(R Z2619 u179 179),(R (R Z3919 u15 15) u79 79)⟩,⟨(R (R u78 Z721 78) u110 110),(R u127 Z1588 127),(R u127 Z2840 127),(R (R u78 Z721 78) u110 110)⟩,⟨Z1001,(R (R Z1844 u44 44) u164 164),(R u127 (R u121 Z3143 121) 127),Z1001⟩⟩,⟨⟨Z165,Z1219,(R (R Z2273 u106 106) u124 124),Z3609⟩,⟨Z515,Z1432,Z2653,(R (R Z3973 u15 15) u79 79)⟩,⟨Z883,Z1653,Z2891,Z883⟩,⟨Z1041,(R u101 Z1938 101),(R u127 Z3263 127),Z1041⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1105 85),Z2030,Z3378⟩,⟨(R u78 Z291 78),(R u121 Z1271 121),(R u112 Z2486 112),Z3752⟩,⟨Z566,Z1501,Z2683,Z4057⟩,⟨Z936,Z1771,(R u121 Z2933 121),Z936⟩⟩,⟨⟨Z87,(R u85 Z1159 85),(R u57 (R u42 Z2074 42) 57),Z3473⟩,⟨Z404,Z1339,Z2589,Z3866⟩,⟨Z616,Z1553,Z2795,Z4144⟩,⟨Z972,Z1811,(R u60 (R u57 Z3003 57) 60),Z972⟩⟩,⟨⟨Z141,Z1196,Z2205,Z3521⟩,⟨(R u42 Z475 42),Z1389,Z2639,Z3925⟩,⟨Z794,Z1606,Z2851,Z794⟩,⟨(R (R Z1015 u28 28) u148 148),Z1867,(R u62 (R u46 Z3168 46) 62),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z176,Z1223,(R Z2325 u110 110),Z3613⟩,⟨Z522,(R Z1444 u124 124),(R u60 Z2658 60),Z4018⟩,⟨Z898,Z1657,Z2909,Z898⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1959 37),(R u112 Z3310 112),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1109 85),(R u112 Z2045 112),Z3418⟩,⟨Z333,Z1288,(R u121 Z2516 121),Z3769⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u62 Z1513 62),Z2692,Z4069⟩,⟨Z944,Z1775,(R u121 Z2937 121),Z944⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1169 85),(R u121 Z2109 121),Z3491⟩,⟨(R u1 Z420 1),Z1355,Z2593,Z3900⟩,⟨(R u78 Z650 78),(R (R Z1576 u15 15) u63 63),Z2806,(R u78 Z650 78)⟩,⟨(R Z983 u81 81),(R Z1817 u97 97),(R u127 (R u121 Z3036 121) 127),(R Z983 u81 81)⟩⟩,⟨⟨Z155,Z1201,Z2219,Z3545⟩,⟨Z488,Z1393,Z2645,Z3933⟩,⟨(R u78 Z815 78),Z1620,Z2875,(R u78 Z815 78)⟩,⟨Z1021,(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u45 45) u53 53),(R u127 Z3246 127),Z1021⟩⟩,⟨⟨Z182,Z1228,(R u127 (R u112 Z2411 112) 127),Z3639⟩,⟨(R Z534 u15 15),(R u21 Z1452 21),(R u60 Z2662 60),Z4026⟩,⟨(R Z906 u17 17),(R u42 Z1727 42),(R u57 Z2921 57),(R Z906 u17 17)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1970 37),Z3321,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1081 21),(R u101 Z1987 101),Z3327⟩,⟨Z192,(R u57 Z1242 57),(R u127 Z2425 127),Z3661⟩,⟨Z547,(R u85 Z1475 85),(R u60 Z2667 60),Z4038⟩,⟨Z924,Z1754,(R u57 Z2926 57),Z924⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1131 21),(R u112 Z2052 112),Z3443⟩,⟨(R Z377 u136 136),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2557,Z3811⟩,⟨Z599,(R u78 Z1529 78),(R u62 Z2764 62),Z4106⟩,⟨(R Z959 u17 17),(R Z1788 u33 33),(R u121 Z2942 121),(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z117 65),Z1187,Z2170,Z3500⟩,⟨(R u65 Z447 65),(R (R Z1365 u28 28) u155 155),(R Z2615 u179 179),Z3910⟩,⟨(R u78 Z714 78),(R u127 Z1583 127),(R u127 Z2837 127),(R u78 Z714 78)⟩,⟨Z992,(R (R Z1839 u44 44) u164 164),(R u121 Z3041 121),Z992⟩⟩,⟨⟨Z161,Z1215,(R u112 Z2256 112),Z3601⟩,⟨(R u78 Z502 78),Z1426,Z2650,(R (R Z3966 u15 15) u79 79)⟩,⟨(R u112 Z821 112),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2885 u64 64) u184 184),(R u112 Z821 112)⟩,⟨Z1038,(R u101 Z1932 101),(R u127 Z3260 127),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1085 21),Z2009,Z3357⟩,⟨(R u78 Z284 78),(R Z1256 u17 17),(R u112 (R Z2483 u110 110) 112),Z3670⟩,⟨(R Z559 u79 79),(R u85 Z1493 85),Z2677,Z4050⟩,⟨Z929,(R (R Z1763 u97 97) u106 106),(R u121 Z2930 121),Z929⟩⟩,⟨⟨(R u65 Z69 65),(R Z1154 u151 151),Z2060,Z3469⟩,⟨Z400,Z1336,(R (R Z2565 u58 58) u178 178),Z3821⟩,⟨Z613,(R u78 Z1540 78),(R (R Z2776 u38 38) u53 53),Z4126⟩,⟨Z969,Z1800,(R u121 Z2981 121),Z969⟩⟩,⟨⟨(R u65 Z128 65),Z1193,(R (R Z2193 u44 44) u171 171),Z3506⟩,⟨(R u42 Z469 42),Z1376,Z2626,Z3922⟩,⟨(R (R u78 Z722 78) u110 110),(R u127 Z1592 127),(R u127 Z2841 127),(R (R u78 Z722 78) u110 110)⟩,⟨(R (R Z1011 u28 28) u148 148),Z1861,(R u127 (R u121 Z3144 121) 127),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z172,Z1220,(R u101 Z2317 101),Z3610⟩,⟨Z516,Z1434,Z2654,(R (R Z3974 u15 15) u79 79)⟩,⟨Z894,Z1654,Z2906,Z894⟩,⟨(R u21 Z1044 21),(R u101 Z1941 101),(R u127 (R u112 Z3298 112) 127),(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1106 85),(R (R Z2035 u38 38) u48 48),Z3412⟩,⟨(R u78 Z293 78),(R u121 Z1274 121),(R u112 (R Z2487 u110 110) 112),Z3756⟩,⟨Z567,(R u62 Z1504 62),Z2685,Z4058⟩,⟨Z941,Z1772,(R u121 Z2934 121),Z941⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1166 85),(R u57 Z2080 57),Z3475⟩,⟨Z405,Z1340,Z2590,Z3868⟩,⟨Z617,Z1554,Z2798,Z4150⟩,⟨Z979,(R Z1813 u97 97),(R u57 Z3013 57),Z979⟩⟩,⟨⟨Z149,Z1197,Z2214,Z3522⟩,⟨(R u42 Z479 42),Z1390,Z2641,Z3928⟩,⟨(R (R (R Z799 u14 14) u15 15) u48 48),Z1608,(R Z2855 u117 117),(R (R (R Z799 u14 14) u15 15) u48 48)⟩,⟨Z1016,Z1868,(R u62 (R u46 Z3178 46) 62),Z1016⟩⟩,⟨⟨Z177,Z1224,Z2382,Z3632⟩,⟨Z528,(R Z1445 u124 124),Z2659,Z4019⟩,⟨Z899,Z1658,Z2910,Z899⟩,⟨(R u85 Z1060 85),(R u37 Z1960 37),Z3317,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1111 85),(R u112 Z2046 112),Z3424⟩,⟨(R (R Z347 u69 69) u79 79),Z1296,Z2541,Z3773⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u62 Z1515 62),(R Z2697 u124 124),Z4071⟩,⟨Z945,Z1782,(R u121 Z2938 121),Z945⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1170 85),(R (R Z2112 u97 97) u106 106),Z3493⟩,⟨(R Z429 u137 137),Z1358,Z2594,Z3901⟩,⟨(R u78 Z651 78),(R (R Z1577 u15 15) u63 63),Z2812,(R u78 Z651 78)⟩,⟨(R Z985 u81 81),Z1818,(R u127 (R u121 Z3037 121) 127),(R Z985 u81 81)⟩⟩,⟨⟨Z156,Z1202,Z2220,Z3547⟩,⟨(R u78 Z491 78),Z1421,Z2646,Z3936⟩,⟨(R u112 (R u78 Z816 78) 112),(R (R Z1627 u28 28) u160 160),(R (R Z2880 u64 64) u184 184),(R u112 (R u78 Z816 78) 112)⟩,⟨Z1026,(R u101 Z1889 101),(R u127 Z3252 127),Z1026⟩⟩,⟨⟨Z183,Z1230,(R u112 Z2413 112),Z3641⟩,⟨(R Z538 u15 15),(R u21 Z1458 21),Z2663,Z4027⟩,⟨(R Z908 u17 17),(R u42 Z1732 42),(R u57 Z2922 57),(R Z908 u17 17)⟩,⟨Z1076,(R u37 Z1971 37),Z3322,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1082 21),(R u101 Z1995 101),Z3328⟩,⟨Z193,(R u57 Z1245 57),(R u112 Z2467 112),Z3663⟩,⟨Z548,(R u85 Z1481 85),Z2670,Z4042⟩,⟨Z925,Z1757,(R u57 Z2927 57),Z925⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1133 21),(R u112 Z2054 112),Z3445⟩,⟨(R Z379 u136 136),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2560,Z3813⟩,⟨Z601,(R u78 Z1532 78),Z2766,Z4107⟩,⟨(R Z962 u17 17),Z1796,(R u121 Z2943 121),(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z118 65),Z1188,Z2188,Z3501⟩,⟨(R u65 Z450 65),(R (R Z1366 u28 28) u155 155),(R Z2616 u179 179),Z3911⟩,⟨(R (R u78 Z719 78) u110 110),Z1584,Z2838,(R (R u78 Z719 78) u110 110)⟩,⟨Z993,(R (R Z1842 u44 44) u164 164),Z3105,Z993⟩⟩,⟨⟨Z162,Z1216,Z2258,Z3606⟩,⟨(R Z509 u106 106),Z1428,Z2651,(R (R Z3969 u15 15) u79 79)⟩,⟨(R u112 Z822 112),Z1637,Z2886,(R u112 Z822 112)⟩,⟨Z1039,(R u101 Z1934 101),(R u127 Z3261 127),Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1103 85),Z2011,Z3372⟩,⟨(R u78 Z287 78),(R u121 Z1265 121),(R u112 (R Z2484 u110 110) 112),Z3690⟩,⟨(R Z560 u79 79),Z1496,Z2679,Z4053⟩,⟨(R Z930 u81 81),Z1765,(R u121 Z2931 121),(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1156 85),Z2064,Z3470⟩,⟨Z401,Z1337,(R (R Z2567 u58 58) u178 178),Z3823⟩,⟨Z614,(R u78 Z1543 78),Z2791,Z4129⟩,⟨Z970,Z1801,(R u60 (R u57 Z3001 57) 60),Z970⟩⟩,⟨⟨(R u65 Z129 65),Z1194,(R (R Z2194 u44 44) u171 171),Z3517⟩,⟨Z473,Z1384,Z2627,Z3923⟩,⟨(R (R u78 Z723 78) u110 110),(R u127 Z1597 127),(R u127 Z2849 127),(R (R u78 Z723 78) u110 110)⟩,⟨(R (R Z1013 u28 28) u148 148),Z1865,(R u121 Z3150 121),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z173,Z1221,(R u101 Z2320 101),Z3611⟩,⟨Z520,Z1437,(R u60 Z2655 60),(R (R Z3977 u15 15) u79 79)⟩,⟨Z896,Z1655,Z2907,Z896⟩,⟨(R u21 Z1046 21),(R Z1957 u110 110),(R u127 Z3299 127),(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1107 85),(R u112 Z2042 112),Z3415⟩,⟨(R Z296 u69 69),(R u121 Z1277 121),(R u57 Z2490 57),Z3757⟩,⟨Z570,(R u62 Z1507 62),Z2686,Z4061⟩,⟨Z942,Z1773,(R u121 Z2935 121),Z942⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1167 85),(R u121 Z2102 121),Z3488⟩,⟨(R u1 Z408 1),Z1341,Z2591,Z3895⟩,⟨(R (R (R (R Z640 u5 5) u14 14) u15 15) u45 45),Z1558,(R (R Z2803 u117 117) u126 126),(R (R (R (R Z640 u5 5) u14 14) u15 15) u45 45)⟩,⟨Z980,(R Z1814 u97 97),(R u57 Z3014 57),Z980⟩⟩,⟨⟨Z150,Z1199,Z2217,Z3524⟩,⟨(R Z480 u14 14),Z1391,Z2642,Z3930⟩,⟨(R (R (R Z800 u14 14) u15 15) u48 48),Z1609,Z2859,(R (R (R Z800 u14 14) u15 15) u48 48)⟩,⟨Z1018,Z1869,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z1018⟩⟩,⟨⟨Z178,Z1226,(R (R (R (R Z2406 u15 15) u45 45) u48 48) u63 63),Z3633⟩,⟨Z532,Z1447,Z2660,Z4022⟩,⟨Z901,Z1712,Z2911,Z901⟩,⟨(R u85 Z1062 85),(R u37 Z1961 37),Z3318,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1112 85),(R u112 Z2048 112),Z3427⟩,⟨(R (R Z352 u69 69) u79 79),Z1305,Z2547,Z3774⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u62 Z1518 62),(R Z2698 u124 124),Z4072⟩,⟨Z946,Z1784,(R u121 Z2939 121),Z946⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1171 85),(R u46 (R u42 Z2124 42) 46),Z3495⟩,⟨(R u65 Z434 65),(R (R Z1362 u28 28) u155 155),Z2604,Z3902⟩,⟨(R u78 Z654 78),(R (R Z1578 u15 15) u63 63),Z2813,(R u78 Z654 78)⟩,⟨(R Z988 u81 81),Z1819,(R u127 (R u121 Z3038 121) 127),(R Z988 u81 81)⟩⟩,⟨⟨Z158,Z1206,Z2221,Z3548⟩,⟨(R u78 Z496 78),Z1422,Z2647,(R (R Z3963 u15 15) u79 79)⟩,⟨(R u78 Z817 78),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2881 u64 64) u184 184),(R u78 Z817 78)⟩,⟨Z1027,(R u101 Z1891 101),(R u127 Z3257 127),Z1027⟩⟩,⟨⟨Z184,Z1231,(R u127 (R u112 Z2414 112) 127),Z3644⟩,⟨Z541,(R u21 Z1461 21),(R u60 Z2664 60),Z4030⟩,⟨Z920,(R (R Z1735 u33 33) u38 38),(R u57 Z2923 57),Z920⟩,⟨(R u21 Z1077 21),(R u37 Z1972 37),Z3323,(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1083 21),(R u101 Z1996 101),Z3351⟩,⟨Z247,(R u57 Z1248 57),(R u112 Z2478 112),Z3665⟩,⟨Z554,(R u85 Z1482 85),Z2674,Z4043⟩,⟨Z926,(R (R Z1760 u97 97) u106 106),(R u57 Z2928 57),Z926⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1140 21),(R u112 Z2055 112),Z3446⟩,⟨Z384,Z1325,(R (R Z2562 u58 58) u178 178),Z3816⟩,⟨Z610,Z1537,(R u62 Z2768 62),Z4110⟩,⟨Z967,Z1797,(R u121 Z2944 121),Z967⟩⟩,⟨⟨(R u65 Z126 65),Z1189,(R (R Z2191 u44 44) u171 171),Z3503⟩,⟨Z459,Z1372,(R Z2618 u179 179),Z3914⟩,⟨(R (R u78 Z720 78) u110 110),(R u127 Z1586 127),Z2839,(R (R u78 Z720 78) u110 110)⟩,⟨Z995,(R (R Z1843 u44 44) u164 164),(R u62 (R u57 Z3112 57) 62),Z995⟩⟩,⟨⟨Z163,Z1217,(R u112 Z2267 112),Z3608⟩,⟨Z512,Z1431,(R u60 Z2652 60),(R (R Z3971 u15 15) u79 79)⟩,⟨(R u112 Z823 112),Z1638,Z2888,(R u112 Z823 112)⟩,⟨Z1040,(R u101 Z1937 101),(R u127 Z3262 127),Z1040⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1104 85),Z2017,Z3375⟩,⟨(R u78 Z288 78),(R u121 Z1268 121),(R u112 (R Z2485 u110 110) 112),Z3694⟩,⟨Z565,Z1500,Z2680,Z4055⟩,⟨(R Z932 u81 81),Z1770,(R u121 Z2932 121),(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1157 85),(R u57 (R u42 Z2067 42) 57),Z3471⟩,⟨Z403,Z1338,Z2588,Z3854⟩,⟨Z615,(R Z1548 u126 126),Z2792,Z4141⟩,⟨Z971,Z1808,(R u60 (R u57 Z3002 57) 60),Z971⟩⟩,⟨⟨(R u65 Z130 65),Z1195,(R (R Z2195 u44 44) u171 171),Z3519⟩,⟨(R u42 Z474 42),Z1388,Z2630,Z3924⟩,⟨Z777,(R Z1600 u79 79),(R u127 Z2850 127),Z777⟩,⟨(R (R Z1014 u28 28) u148 148),Z1866,(R u62 (R u46 Z3166 46) 62),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z175,Z1222,(R u101 Z2322 101),Z3612⟩,⟨Z521,(R Z1442 u124 124),(R u60 Z2656 60),Z4017⟩,⟨Z897,Z1656,Z2908,Z897⟩,⟨(R u21 Z1050 21),Z1958,(R u127 (R u112 Z3300 112) 127),(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1108 85),Z2043,Z3417⟩,⟨Z332,(R u121 Z1280 121),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3765⟩,⟨Z576,Z1511,Z2689,Z4067⟩,⟨Z943,Z1774,(R u121 Z2936 121),Z943⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1168 85),(R u121 Z2106 121),Z3489⟩,⟨(R u1 Z417 1),Z1353,Z2592,(R (R Z3897 u15 15) u79 79)⟩,⟨(R (R (R (R Z642 u5 5) u14 14) u15 15) u45 45),(R Z1575 u63 63),(R (R Z2804 u117 117) u126 126),(R (R (R (R Z642 u5 5) u14 14) u15 15) u45 45)⟩,⟨Z982,(R Z1815 u97 97),(R u57 Z3015 57),Z982⟩⟩,⟨⟨Z151,Z1200,Z2218,Z3525⟩,⟨(R u78 Z486 78),Z1392,Z2644,Z3932⟩,⟨(R u78 Z814 78),Z1614,Z2863,(R u78 Z814 78)⟩,⟨Z1020,Z1870,(R u127 Z3239 127),Z1020⟩⟩,⟨⟨Z181,Z1227,(R u112 Z2409 112),Z3635⟩,⟨(R Z533 u15 15),(R u21 Z1449 21),(R u60 Z2661 60),Z4024⟩,⟨(R Z904 u17 17),(R u42 Z1726 42),(R u57 Z2919 57),(R Z904 u17 17)⟩,⟨(R u85 Z1066 85),(R u37 Z1969 37),Z3319,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1128,Z2049,Z3428⟩,⟨(R Z375 u136 136),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2548,Z3795⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1521 u14 14),(R Z2699 u124 124),Z4075⟩,⟨Z954,Z1785,(R u121 Z2940 121),Z954⟩⟩,⟨⟨(R u65 Z115 65),Z1180,(R u46 (R u42 Z2135 42) 46),Z3496⟩,⟨(R u65 Z441 65),(R (R Z1363 u28 28) u155 155),Z2610,Z3903⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1579 u15 15) u63 63),Z2816,(R (R Z670 u69 69) u79 79)⟩,⟨Z989,Z1822,(R u121 Z3039 121),Z989⟩⟩,⟨⟨Z159,Z1213,Z2222,Z3557⟩,⟨(R u78 Z497 78),Z1423,Z2648,(R (R Z3964 u15 15) u79 79)⟩,⟨(R u112 (R u78 Z818 78) 112),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2882 u184 184),(R u112 (R u78 Z818 78) 112)⟩,⟨Z1036,(R u101 Z1895 101),(R u127 Z3258 127),Z1036⟩⟩,⟨⟨Z185,Z1235,(R u127 (R u112 Z2416 112) 127),Z3645⟩,⟨Z542,(R u21 Z1462 21),(R u60 Z2665 60),Z4034⟩,⟨Z922,Z1750,(R u57 Z2924 57),Z922⟩,⟨(R u21 Z1078 21),(R u37 Z1973 37),Z3325,(R u21 Z1078 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
