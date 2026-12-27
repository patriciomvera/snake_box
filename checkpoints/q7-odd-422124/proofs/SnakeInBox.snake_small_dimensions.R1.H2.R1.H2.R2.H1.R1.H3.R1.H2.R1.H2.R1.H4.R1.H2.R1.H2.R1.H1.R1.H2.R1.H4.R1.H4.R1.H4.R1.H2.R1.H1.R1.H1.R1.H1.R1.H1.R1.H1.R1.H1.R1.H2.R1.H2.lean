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
private def s2074350 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126454307012636) (lf 57349) (lf 57349)) (lf 127005875364007) (lf 1630279) (lf 128108474212521)) (node (lf 110511187435657) (lf 11879702671) (lf 7449747535) (lf 2023635)) (node (lf 47832446984211) (lf 9002857885867424759956) (lf 531472590289027094) (lf 3178773)) (node (lf 53328528777241) (lf 106115557187741) (lf 15504023779) (lf 3178845))) (node (node (node (lf 9463472261) (lf 117659019165736) (lf 9463472261) (lf 9463472261)) (lf 128104984289447) (lf 127007083520135) (lf 15906676941)) (node (lf 2951695242168969052172) (lf 62125695672361) (lf 62127843434569) (lf 2023639)) (node (lf 13745439023113) (lf 105015777091735) (lf 123159866687688) (lf 3178789)) (node (lf 123708011454621) (lf 1564735) (lf 8707908163813707907236) (lf 3260781))) (node (node (node (lf 4765048839) (lf 123157516910646) (lf 4765048839) (lf 4765048839)) (lf 1532077) (lf 119311039013063) (lf 16040911023)) (node (lf 10403111059) (lf 106114751733905) (lf 132505178595473) (lf 140753999085790)) (node (lf 6789122479188201341064) (lf 106115288703145) (lf 1567305452923486236) (lf 3326251)) (node (lf 10773348927599370608644) (lf 35738356162593) (lf 9076870068535266394310) (lf 83572547584016))) (node (node (node (lf 22541666230281) (lf 125358687682646) (lf 22541666230281) (lf 22541666230281)) (lf 15906218149) (lf 1679437) (lf 8892402629997261095088)) (node (lf 86321931657363) (lf 12148170899) (lf 712787) (lf 3187075)) (node (lf 4093878299) (lf 12819341499) (lf 6510338081) (lf 3227973)) (node (lf 30239321546759) (lf 9445602264933595480224) (lf 62129454227497) (lf 105563317338136)))) (node (node (node (node (lf 1106053) (lf 1490998) (lf 1106053) (lf 1106053)) (lf 1035927981531652230) (lf 56630687899719) (lf 1080992018976014504)) (node (lf 9887797121270329483268) (lf 16040452263) (lf 6375989263) (lf 1728691)) (node (lf 10256777044238822162438) (lf 1499191) (lf 118211661586583) (lf 3227927)) (node (lf 35736342700049) (lf 12685107357) (lf 55531981545509) (lf 3342685))) (node (node (node (lf 11074117765) (lf 131952670539816) (lf 11074117765) (lf 11074117765)) (lf 128105521225897) (lf 1035941177416278150) (lf 1080994217999302828)) (node (lf 7674638256168252850316) (lf 62125695639569) (lf 62128917192777) (lf 16577650871)) (node (lf 17593863946248) (lf 7010591510958326464662) (lf 1794139) (lf 3326245)) (node (lf 1008911880453062800) (lf 1432179320012849198) (lf 1892455) (lf 3244399))) (node (node (node (lf 11208351879) (lf 109964048269376) (lf 11208351879) (lf 11208351879)) (lf 3288703013) (lf 8560226109437932765320) (lf 1974385)) (node (lf 1677893651) (lf 8855301943827497320592) (lf 132506252353741) (lf 135255903944894)) (node (lf 7969822190145161576584) (lf 864792845495992488) (lf 1576312652513886286) (lf 3195197)) (node (lf 99517145063557) (lf 35738289143840) (lf 9076870067985174806694) (lf 105562780467216))) (node (node (node (lf 79790579942186610048679940) (lf 126458870415456) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1433647) (lf 7315497029) (lf 974931)) (node (lf 99516339658901) (lf 1482805) (lf 14698602707) (lf 3260675)) (node (lf 4093878293) (lf 1548349) (lf 123710025113761) (lf 3162439)) (node (lf 56628540137479) (lf 5167980613) (lf 7584161865) (lf 125354526933016)))) (node (node (node (node (lf 1089541) (lf 1835104) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 12027664488512367419398) (lf 1639371844329504812)) (node (lf 112710479126669) (lf 1450033) (lf 14027448463) (lf 16443547829)) (node (lf 118207768879239) (lf 34638307581975) (lf 9076798002144061571222) (lf 3162395)) (node (lf 10625612834976674545680) (lf 106115557073053) (lf 486445941139456036) (lf 3318163))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (lf 8560118005452542083208) (lf 40136939708425) (lf 1648379043718676558)) (node (lf 1543675923) (lf 97318524493969) (lf 101553901350691461298487368) (lf 140753864851644)) (node (lf 119307280507029) (lf 9076653869361651826838) (lf 14967070875) (lf 3260711)) (node (lf 55528357437477) (lf 12953575607) (lf 56631493189671) (lf 3342703))) (node (node (node (lf 13356032135) (lf 126456722931776) (lf 13356032135) (lf 13356032135)) (lf 3020201997) (lf 647245) (lf 4169459615997977296944)) (node (lf 1946361877) (lf 3691421747) (lf 123709085524113) (lf 17248952545)) (node (lf 1270064576834265106) (lf 864792845361676440) (lf 123710025162959) (lf 3326269)) (node (lf 125906229502117) (lf 106115691389089) (lf 57731273498697) (lf 125353990062096))) (node (node (node (lf 92919001325703) (lf 131956831289446) (lf 92919001325703) (lf 92919001325703)) (lf 4228243495) (lf 15906513101) (lf 811059)) (node (lf 810731505810817156) (lf 32988906012708) (lf 679957) (lf 3350935)) (node (lf 720662262378037388) (lf 35738221977645) (lf 1013431976446263456) (lf 3342663)) (node (lf 10847144912193109417990) (lf 6778560517) (lf 132506789404901) (lf 92369446043676)))) (node (node (node (node (lf 4630618117) (lf 98967321215016) (lf 4630618117) (lf 4630618117)) (lf 468396903785332744) (lf 127007486189767) (lf 132507057823917)) (node (lf 113261375783055) (lf 35737416622097) (lf 14966972559) (lf 7986798679)) (node (lf 819738705199775878) (lf 531454995955236886) (lf 123709622509769) (lf 3211553)) (node (lf 106113677893785) (lf 12685058221) (lf 134705812644037) (lf 3309923))) (node (node (node (lf 2617319431) (lf 131953475846196) (lf 2617319431) (lf 2617319431)) (lf 483373) (lf 468414498119122952) (lf 132507192058031)) (node (lf 5570224147) (lf 97318390276241) (lf 132505178595529) (lf 17248936159)) (node (lf 101715094446217) (lf 101717107974297) (lf 745501) (lf 3195179)) (node (lf 55528894341157) (lf 864796144299327662) (lf 4353900032388126785574) (lf 3219847))) (node (node (node (lf 40133852209159) (lf 125357748158536) (lf 40133852209159) (lf 40133852209159)) (lf 12685025453) (lf 1695949) (lf 132507192107217)) (node (lf 1946329093) (lf 3691405331) (lf 8855378520966094717072) (lf 17248952513)) (node (lf 102265051635858) (lf 4228341811) (lf 14967038159) (lf 3309887)) (node (lf 1026919682631049348) (lf 141300197630113) (lf 7047274569) (lf 1245208))) (node (node (lf 110510650499205) (lf 7449600047) (lf 1062963875027648652) (lf 2007267)) (node (lf 47830433718291) (lf 134702591025301) (lf 52232641372183) (lf 3326217)) (node (lf 846764701413179532) (lf 11658630518499585654812) (lf 1153045214162190496) (lf 3293515)) (node (lf 100616656707719) (lf 125907571875973) (lf 132506789404841) (lf 109961632350236))))) (node (node (node (node (node (lf 155653) (lf 131951865233436) (lf 155653) (lf 155653)) (lf 127005875298439) (lf 47834058006599) (lf 132506789159081)) (node (lf 110512261177481) (lf 16040468655) (lf 6375989319) (lf 2023603)) (node (lf 47832446984199) (lf 9002839869819446395028) (lf 531476438915268630) (lf 3195157)) (node (lf 35736342732817) (lf 12953559227) (lf 15436906723) (lf 3195229))) (node (node (node (lf 10000343173) (lf 123156577386536) (lf 10000343173) (lf 10000343173)) (lf 128104447402121) (lf 127008023109831) (lf 15906676909)) (node (lf 6493974569610265067656) (lf 62126769446957) (lf 62128917192783) (lf 2023607)) (node (lf 18143619768329) (lf 101717107859607) (lf 123159866687640) (lf 3195173)) (node (lf 123705863905425) (lf 35738356244535) (lf 9003056068993060733092) (lf 3309933))) (node (node (node (lf 10134560903) (lf 125356540198966) (lf 10134560903) (lf 10134560903)) (lf 1532079) (lf 119310502125705) (lf 131407143362735)) (node (lf 14161207443) (lf 132504104607913) (lf 123709085556937) (lf 140753999085758)) (node (lf 7969714099905612644488) (lf 106115288703129) (lf 1826911) (lf 3244337)) (node (lf 99517413531813) (lf 35738221944865) (lf 9076870068535266394278) (lf 1179664))) (node (node (node (lf 40133852274697) (lf 126458199326806) (lf 40133852274697) (lf 40133852274697)) (lf 15906349229) (lf 663629) (lf 9445818464107209818288)) (node (lf 99516071190675) (lf 12550856883) (lf 745555) (lf 3195139)) (node (lf 33537319477269) (lf 12685107355) (lf 6510223393) (lf 3260741)) (node (lf 56628540153895) (lf 9445602264933327044768) (lf 7047258185) (lf 109961363914776)))) (node (node (node (node (lf 1204357) (lf 1572928) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 47833655336967) (lf 1941613)) (node (lf 9887797121271134789636) (lf 16040583343) (lf 14027448519) (lf 1108019663920054450)) (node (lf 100615582834835) (lf 34638307680295) (lf 122609976533143) (lf 3277079)) (node (lf 53328528744465) (lf 106115557138605) (lf 57731139018789) (lf 3211615))) (node (node (node (lf 13221601413) (lf 100067638165556) (lf 13221601413) (lf 13221601413)) (lf 6789194545579406164104) (lf 1035945575865442438) (lf 1957999)) (node (lf 7674638256168252850312) (lf 62126769446929) (lf 53331750363153) (lf 207815952777274)) (node (lf 17593863929864) (lf 9076653869361651925158) (lf 778331) (lf 3162407)) (node (lf 1008911880453030032) (lf 106115691405495) (lf 57731273252903) (lf 3260783))) (node (node (node (lf 13355835527) (lf 117660629778496) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 8560262138234951729288) (lf 62129722499121)) (node (lf 1946329107) (lf 8855301943827497287824) (lf 123709085556881) (lf 2105585)) (node (lf 7969822190145161560200) (lf 864792845495992472) (lf 1576312102422495310) (lf 3244349)) (node (lf 125906229469349) (lf 35738289045536) (lf 1908841) (lf 109960827043856))) (node (node (node (lf 79791760533807327459983364) (lf 131956428636256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719399) (lf 893005) (lf 974899)) (node (lf 99516071190661) (lf 33538661834789) (lf 14430134419) (lf 3293443)) (node (lf 2213753419977885646860) (lf 35738222026805) (lf 141302345490593) (lf 3211591)) (node (lf 10846928735012546469894) (lf 6778593349) (lf 7584161833) (lf 126454038577176)))) (node (node (node (node (lf 1409359877) (lf 1867876) (lf 1409359877) (lf 1409359877)) (lf 57727649128487) (lf 12027736546106405347334) (lf 1639370194458083372)) (node (lf 112710479093893) (lf 35737416622121) (lf 14966972615) (lf 974951)) (node (lf 118209782161559) (lf 279253416822489110) (lf 9076770979996205891734) (lf 3195163)) (node (lf 10625756967207516209176) (lf 12953559213) (lf 468429893160960036) (lf 3342687))) (node (node (node (lf 7231862348606289805445) (lf 123157382692916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034123400) (lf 44535120453641) (lf 1648379043718479918)) (node (lf 3422724115) (lf 132503030849705) (lf 101553310987325458780586000) (lf 17181868220)) (node (lf 101715631349911) (lf 9076653868811560468630) (lf 14698569883) (lf 3309863)) (node (lf 29139809902597) (lf 12953575599) (lf 61029808136231) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 131954281152576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234853) (lf 745549) (lf 508967238012370992)) (node (lf 29138736029701) (lf 3959857203) (lf 132505178546321) (lf 17248952513)) (node (lf 102814874558611) (lf 4228358203) (lf 15101321431) (lf 3162431)) (node (lf 125906229436549) (lf 141300197744801) (lf 57731273498665) (lf 126453501706256))) (node (node (lf 110511187370119) (lf 3154436111) (lf 15906480325) (lf 679987)) (node (lf 810733704834072708) (lf 32988906012692) (lf 565269) (lf 3178761)) (node (lf 846764701413228692) (lf 35738221977629) (lf 1153045214564909216) (lf 3162443)) (node (lf 100617059377319) (lf 11953940561512800755716) (lf 128108608659657) (lf 98966515908636)))) (node (node (node (node (lf 2483200005) (lf 100066832859176) (lf 2483200005) (lf 2483200005)) (lf 468400752277372936) (lf 113812943986823) (lf 16175177933)) (node (lf 113261375774854) (lf 62126769446959) (lf 16040714383) (lf 7986798647)) (node (lf 963853893275631750) (lf 531458844581478422) (lf 123709622509721) (lf 3244321)) (node (lf 123705863938201) (lf 12685058205) (lf 128108474179749) (lf 3342691))) (node (node (node (lf 4764803079) (lf 105565330604086) (lf 4764803079) (lf 4764803079)) (lf 483375) (lf 468418346611163144) (lf 16175194319)) (node (lf 3025491222364862709779) (lf 132503030833321) (lf 114912858284177) (lf 17248936127)) (node (lf 119307817394313) (lf 106115288719529) (lf 794701) (lf 3244331)) (node (lf 55528894275589) (lf 1581121) (lf 4353927054535982366758) (lf 3277179))) (node (node (node (lf 40134925950983) (lf 126457259802696) (lf 40134925950983) (lf 40134925950983)) (lf 15906250925) (lf 1794253) (lf 132507057856721)) (node (lf 3557007381) (lf 11289668611578937106450) (lf 8855446076609906933904) (lf 17248821441)) (node (lf 119857237680274) (lf 4228341787) (lf 1008928926708973774) (lf 3326271)) (node (lf 1368103) (lf 7121298999747529801888) (lf 7047274537) (lf 92369177608216))) (node (node (lf 92919001325701) (lf 4058562945784431820814) (lf 1695823) (lf 2007251)) (node (lf 30238247673863) (lf 103915996881045) (lf 531476438915366982) (lf 3178765)) (node (lf 1318945) (lf 11658617006051033448476) (lf 1859683) (lf 3342667)) (node (lf 127005875314855) (lf 125907840311429) (lf 128108608430249) (lf 117658213859356))))) (node (node (node (node (node (lf 155655) (lf 1376296) (lf 155655) (lf 155655)) (lf 819750800968704134) (lf 56630151028807) (lf 1080992019110461640)) (node (lf 110512261243017) (lf 12819226791) (lf 7449731143) (lf 1859795)) (node (lf 10256632912558071889926) (lf 9002857884217955877012) (lf 122609976631495) (lf 3326229)) (node (lf 53328528777233) (lf 103916399665309) (lf 1876069) (lf 3244381))) (node (node (node (lf 11074084997) (lf 125355600674856) (lf 11074084997) (lf 11074084997)) (lf 128104447385737) (lf 127008023044231) (lf 130307497500845)) (node (lf 7674566190327676371080) (lf 35737416572945) (lf 62127843418185) (lf 16577781975)) (node (lf 17593863946260) (lf 100617327796375) (lf 119311374549144) (lf 3227941)) (node (lf 123708011454617) (lf 35738356211759) (lf 9003074083391570215076) (lf 3342701))) (node (node (node (lf 11208302727) (lf 126456051843126) (lf 11208302727) (lf 11208302727)) (lf 12483674284) (lf 8560262142083443769540) (lf 16040714415)) (node (lf 14161240211) (lf 132503030800529) (lf 132505178579145) (lf 140753998954686)) (node (lf 7969822190145161576596) (lf 101716973658265) (lf 53332690034775) (lf 3309875)) (node (lf 95119098552453) (lf 292768064666468384) (lf 9076843046387410583718) (lf 98965710602256))) (node (node (node (lf 40134926016521) (lf 131955757547606) (lf 40134926016521) (lf 40134926016521)) (lf 15906218125) (lf 7315529805) (lf 9445818464106941382832)) (node (lf 99516339626131) (lf 12282388627) (lf 679955) (lf 3227907)) (node (lf 2214830101) (lf 12819325083) (lf 53332622835744) (lf 3293509)) (node (lf 56627600613383) (lf 9445602263833815416992) (lf 7047258153) (lf 117657945423896)))) (node (node (node (node (lf 1204359) (lf 1638472) (lf 1204359) (lf 1204359)) (lf 26940786663461) (lf 56630687948871) (lf 62129722662989)) (node (lf 86321394720901) (lf 16040452239) (lf 14966989007) (lf 2007269)) (node (lf 118207768879251) (lf 34638307680279) (lf 9076798002144061571270) (lf 3293463)) (node (lf 53330676293657) (lf 106115557138589) (lf 59930162274341) (lf 3277151))) (node (node (node (lf 11074183301) (lf 105565196386356) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123428) (lf 1646665) (lf 62129856897103)) (node (lf 7674638256168252833928) (lf 91882494649641645491191824) (lf 62127843385361) (lf 17248919741)) (node (lf 88520954929301) (lf 9076653869361651925142) (lf 1007707) (lf 3211559)) (node (lf 1351717) (lf 12953575611) (lf 61029808365639) (lf 3285391))) (node (node (node (lf 11208417415) (lf 123158187999296) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 8560262142083443769480) (lf 508967238281003088)) (node (lf 3556941843) (lf 8855301943827363070096) (lf 132505178579089) (lf 2105569)) (node (lf 1270064574820999186) (lf 833265998702641304) (lf 123710025195735) (lf 3277117)) (node (lf 125905424130181) (lf 35738154827808) (lf 62129454243941) (lf 117657408552976))) (node (node (node (lf 79791760605864921497911300) (lf 126459138850916) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228259887) (lf 630797) (lf 1007715)) (node (lf 99516339626117) (lf 29140480991253) (lf 14698569875) (lf 3318163)) (node (lf 103914654638235) (lf 35738222026781) (lf 141302345441489) (lf 3227975)) (node (lf 10847144907794660253702) (lf 4899512325) (lf 62129453998121) (lf 131951596797976)))) (node (node (node (node (lf 2483101701) (lf 1884262) (lf 2483101701) (lf 2483101701)) (lf 26940786647049) (lf 12027736550504854511622) (lf 16175177957)) (node (lf 918828891648401540) (lf 26941189333009) (lf 16040714439) (lf 974935)) (node (lf 118209782145171) (lf 531458844581576742) (lf 9076798002144061472918) (lf 3244315)) (node (lf 10625756967207516209168) (lf 12953559197) (lf 486445941139210276) (lf 3162467))) (node (node (node (lf 1105927) (lf 125356405981236) (lf 1105927) (lf 1105927)) (lf 8560118009301034107016) (lf 44535120437257) (lf 1648378493358686254)) (node (lf 1812127763) (lf 132504104607919) (lf 101553901350691461298487312) (lf 17181802684)) (node (lf 88520954912905) (lf 106115288719541) (lf 122060489244826) (lf 3326247)) (node (lf 55528894308389) (lf 12819325111) (lf 4353927054535982596166) (lf 3162491))) (node (node (node (lf 1122313) (lf 117661166649416) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 745551) (lf 508966138500743216)) (node (lf 1677893637) (lf 3557187603) (lf 132506252353681) (lf 17248821441)) (node (lf 120407060603027) (lf 4094124083) (lf 15101321423) (lf 3211583)) (node (lf 810742502202318980) (lf 141300197728433) (lf 7584161895) (lf 131951059927056))) (node (node (lf 110512261111943) (lf 7449468967) (lf 13758931085) (lf 549504032302579762)) (node (lf 1237015) (lf 29140413874196) (lf 5503483924) (lf 3211529)) (node (lf 846764701413228684) (lf 35738221912093) (lf 1153045214564843680) (lf 3195211)) (node (lf 96218610196615) (lf 125907840344261) (lf 128108608659625) (lf 100066027552796)))) (node (node (node (node (lf 4630683653) (lf 105564391079976) (lf 4630683653) (lf 4630683653)) (lf 468400752277356552) (lf 127008023060679) (lf 16175177901)) (node (lf 2951623176328392572936) (lf 35737416605737) (lf 1712209) (lf 7986667575)) (node (lf 1253401) (lf 105015777091763) (lf 119311441666201) (lf 3277089)) (node (lf 106113677893777) (lf 12684992669) (lf 9003074085041039229124) (lf 3178861))) (node (node (node (lf 2617434119) (lf 109963377180726) (lf 2617434119) (lf 2617434119)) (lf 163831125229612) (lf 468418346611146760) (lf 16175194287)) (node (lf 10134659219) (lf 132504104607917) (lf 132506252353743) (lf 17248805055)) (node (lf 119309428072601) (lf 106115288719513) (lf 794653) (lf 3260715)) (node (lf 10773132750418941878276) (lf 35738356260913) (lf 131407277777095) (lf 3309947))) (node (node (node (lf 22541666164741) (lf 131954818023496) (lf 22541666164741) (lf 22541666164741)) (lf 12684992677) (lf 1794255) (lf 132507057660081)) (node (lf 3556941829) (lf 12282405043) (lf 8855446076609772716176) (lf 141303419248833)) (node (lf 119859250946194) (lf 8254906427) (lf 1843297) (lf 3350935)) (node (lf 30239724216359) (lf 9445602264933595545776) (lf 7584161893) (lf 98966247473176))) (node (node (lf 110511187370117) (lf 11879702695) (lf 5436465223) (lf 2007219)) (node (lf 47830433718279) (lf 6936804533563976614036) (lf 423386199232135190) (lf 3244301)) (node (lf 18143888220177) (lf 11658630518499183001628) (lf 6913040483) (lf 3293521)) (node (lf 127004935774343) (lf 112163609419908) (lf 132506789388489) (lf 123155772080156))))) (node (node (node (node (node (lf 141838207991812) (lf 1474612) (lf 141838207991812) (lf 141838207991812)) (lf 1035923583082487942) (lf 43435608825863) (lf 1080992019110461608)) (node (lf 1155085) (lf 11745419407) (lf 7449862223) (lf 1859763)) (node (lf 10256777027746147745798) (lf 9002857885867424645268) (lf 122609976631447) (lf 3211543)) (node (lf 53330676293661) (lf 12685107381) (lf 59930162520133) (lf 3277149))) (node (node (node (lf 13221568645) (lf 126455112319016) (lf 13221568645) (lf 13221568645)) (lf 101716705222793) (lf 963883583378350214) (lf 15906480301)) (node (lf 7674638247921714299016) (lf 62126769446953) (lf 62128917192781) (lf 16577781943)) (node (lf 13745371906056) (lf 105015642742935) (lf 123159866572952) (lf 3309861)) (node (lf 864779649611399312) (lf 1432179870104240174) (lf 9003074085041038983332) (lf 3211631))) (node (node (node (lf 13355786375) (lf 131953610063926) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 7969930299079227113608) (lf 1080995317645164718)) (node (lf 1220629) (lf 8855301943827497320616) (lf 114912724066449) (lf 140753462083774)) (node (lf 7969822186296669536392) (lf 106115288604825) (lf 53332690001999) (lf 3178813)) (node (lf 125905692598437) (lf 35738289143856) (lf 9076870068535266164902) (lf 100065222246416))) (node (node (node (lf 40134926082057) (lf 125359358771296) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488437388) (lf 630853) (lf 9445818463007429755056)) (node (lf 86321931657349) (lf 12550824083) (lf 5839151123) (lf 3252619)) (node (lf 4093911069) (lf 855787295844221082) (lf 141302345490641) (lf 3342661)) (node (lf 56628540203047) (lf 1613893) (lf 57731139051561) (lf 123155503644696)))) (node (node (node (node (lf 9798992004) (lf 1753174) (lf 9798992004) (lf 9798992004)) (lf 22542605918217) (lf 56630687883271) (lf 62129722662957)) (node (lf 95118293082253) (lf 8781505959783715618958) (lf 16040730831) (lf 2007221)) (node (lf 100615582834823) (lf 30239992635415) (lf 8191327264458147414166) (lf 3326231)) (node (lf 53330676293649) (lf 12953559221) (lf 486445941139456068) (lf 3293535))) (node (node (node (lf 13221666949) (lf 109963242962996) (lf 13221666949) (lf 13221666949)) (lf 8560081976655523119240) (lf 44535120453701) (lf 62129856897071)) (node (lf 1204243) (lf 106114751783081) (lf 62128917192721) (lf 17181868268)) (node (lf 101715094462613) (lf 9076626847213796245654) (lf 8255168603) (lf 3227943)) (node (lf 29140078370853) (lf 106115691372719) (lf 61029808365607) (lf 3309935))) (node (node (node (lf 13355901063) (lf 125357211287616) (lf 13355901063) (lf 13355901063)) (lf 4094009381) (lf 8560262142083443753096) (lf 508967238281003056)) (node (lf 29139004497941) (lf 1466419) (lf 132506252353737) (lf 2105537)) (node (lf 1270064576834273307) (lf 864792845495894168) (lf 15101321435) (lf 3309885)) (node (lf 99517413499013) (lf 106115691421873) (lf 7047274597) (lf 123154966773776))) (node (node (node (lf 84122371432583) (lf 131956697071716) (lf 84122371432583) (lf 84122371432583)) (lf 7449485359) (lf 14027432133) (lf 811091)) (node (lf 702645114753925252) (lf 33538661720085) (lf 119861130453138) (lf 3326211)) (node (lf 103914654638229) (lf 33539064504349) (lf 1153045214564909264) (lf 3293511)) (node (lf 10847144912192706764806) (lf 6778626117) (lf 7047028777) (lf 1277980)))) (node (node (node (node (lf 4630585349) (lf 1966192) (lf 4630585349) (lf 4630585349)) (lf 468400752277372964) (lf 118211393167559) (lf 132507057823949)) (node (lf 1216014783430647814) (lf 62125695688745) (lf 16040845519) (lf 974903)) (node (lf 118209782145159) (lf 531458844581576726) (lf 9076798001593970114710) (lf 3326235)) (node (lf 88521223381137) (lf 103915996946589) (lf 130307766132933) (lf 3228003))) (node (node (node (lf 1543577607) (lf 126455917625396) (lf 1543577607) (lf 1543577607)) (lf 385069) (lf 468418346611163204) (lf 16175194343)) (node (lf 3422740499) (lf 106114751766697) (lf 123709085573321) (lf 16376496316)) (node (lf 101715631349909) (lf 101717107974313) (lf 794715) (lf 3162411)) (node (lf 55528088969221) (lf 12819292335) (lf 4353927054535982596134) (lf 3187075))) (node (node (node (lf 22541666164743) (lf 123158724870216) (lf 22541666164743) (lf 22541666164743)) (lf 11879686309) (lf 181425459019852) (lf 132507192107241)) (node (lf 3556974613) (lf 3959873587) (lf 8855446076609906966728) (lf 17248952545)) (node (lf 120409073885339) (lf 8254890043) (lf 14967070935) (lf 3277119)) (node (lf 1026915284316102788) (lf 141300197728417) (lf 62129454243881) (lf 85772107743256))) (node (node (lf 92918464454789) (lf 4228243471) (lf 15906480269) (lf 2023669)) (node (lf 30238247673875) (lf 32988905898004) (lf 1761367) (lf 3293449)) (node (lf 846763051944411276) (lf 33538661785629) (lf 9445746397715736690848) (lf 3244363)) (node (lf 127005338443943) (lf 112713432342661) (lf 132506789404873) (lf 105563585773596)))) (node (node (node (node (lf 4630814725) (lf 109962437656616) (lf 4630814725) (lf 4630814725)) (lf 128104447402149) (lf 118210990497927) (lf 132507057627309)) (node (lf 2951695233922430500872) (lf 26941055115281) (lf 53331750412361) (lf 2023655)) (node (lf 18143619768341) (lf 105015777091751) (lf 123709622395033) (lf 3326241)) (node (lf 123705863938193) (lf 7084401006900703232156) (lf 9003074085041039229092) (lf 3244397))) (node (node (node (lf 4764917767) (lf 117659958689846) (lf 4764917767) (lf 4764917767)) (lf 1433773) (lf 114912455614661) (lf 16040911055)) (node (lf 14161191059) (lf 132503030833297) (lf 123709085573265) (lf 16040845503)) (node (lf 119309428007049) (lf 101717107875993) (lf 630813) (lf 3309867)) (node (lf 10773348923201055662084) (lf 35738356260897) (lf 131407143297191) (lf 3342715))) (node (node (node (lf 40133852209157) (lf 123159664394326) (lf 40133852209157) (lf 40133852209157)) (lf 11611185293) (lf 14631420108) (lf 9445818464107210014896)) (node (lf 83417800140907063963435012) (lf 12550840499) (lf 1728595) (lf 3162371)) (node (lf 1286173) (lf 4501284810151336230938) (lf 6510338129) (lf 3178821)) (node (lf 56628003282983) (lf 9445602264933595545760) (lf 62129454227529) (lf 100065759117336))) (node (node (lf 92919001391241) (lf 12819243183) (lf 6376005711) (lf 2023651)) (node (lf 47832447000599) (lf 9002857885867424759972) (lf 531476438915366934) (lf 3244303)) (node (lf 35736342732825) (lf 106115557187765) (lf 194620404039779) (lf 3342673)) (node (lf 100617059360903) (lf 125358017388676) (lf 132506789388457) (lf 125354795368476))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ea439c40909f5 0x211a43ac40d0a8e 0xcc243bc8450baa 0xc1a194c3290d06) (w 0xe5c17ec2fd0cfa 0xcb20e7c0ed039e 0x72417e433185ba 0x138427f487981da)) (q (w 0xeb41d9824490f7 0x140c33484fc90fb 0x140e06b82f289fb 0x1564286487f85a2) (w 0x35c09248818d42 0x1b0c14483329107 0xe241ce8245076e 0x19e42d348858d6a))) (q (q (w 0x1a1c2e145a18b42 0x3fc09245a78d06 0x222634086c0910f 0x5c40bc836302b9) (w 0x19ac33984fe9117 0x223e1688316911b 0x1452448c6a10a21 0x105c287c50f0d02)) (q (w 0x1eb439845158aa2 0x20e430a88348e63 0xd141a1881c9127 0x225e2be85b4912b) (w 0x1dd244cc6cf0d65 0x1eb43d0489b8f72 0x22761c788988f43 0xe3c44fc68f1131)))) (q (q (q (w 0x1b341cc86b29143 0x215c28e885e9147 0x146c28f8854914b 0x19bc2c948a5914a) (w 0x2124300884e914f 0x18043f448a9903a 0x207419f883a9157 0xcf41a3881a915b)) (q (w 0xcec3f048ad915a 0x22be45687df0fb6 0x144a458c41d0b89 0x147c42648b3883a) (w 0x1b3435948b59092 0x1c4e3dc8712916f 0x41a45cc1990fdd 0xadc12248bb8e0e))) (q (q (w 0x1fdc1a387f0917b 0x9dc1398314917f 0x230623b86b684ef 0xbd2461c4cf0af1) (w 0x182c35b48c585a2 0x232630a86b4918f 0x2062376c6ed0e19 0x1c3644a882d068e)) (q (w 0x115c39f87910ef1 0x18f41224895847a 0x23360fc832e9197 0xf72467c2e10601) (w 0x107c00748d18586 0x23560e182fc91a7 0x185446bc63d0cbd 0x236e1d0832c91b3))))) (q (q (q (q (w 0x1d0246ec38f0d65 0xcb23a0c23d0de2 0x7e419448df8d46 0x238e338859291c3) (w 0xe6c472c68f0d65 0x23a61d083ca91cf 0x20aa384c7b30e11 0x206a475c819067e)) (q (w 0x23ae47583450672 0x23b63f8833f0fe9 0x23be225846f0899 0x912387c6f10e1d) (w 0x186c35a48f184ae 0x23d627084f491e7 0xc0247bc2e5001d 0x7cc19448f98736))) (q (q (w 0x23f61da824491f7 0x23fe41981a51059 0x24060cd81991099 0x1ad2481c19b1021) (w 0x1a2419749058c16 0x1a8c19749078d02 0x242e33984f49213 0xb2239fc73f0479)) (q (w 0x23dc197425784ae 0x8c41db82568593 0x1aba12bc3290466 0x221644288f78cfa) (w 0x55627681550a69 0x2436088810d001d 0x1a3c47c490f901e 0xe541f248f985ba)))) (q (q (q (w 0x2040a149118332 0x3d406381469227 0x245e073814a922b 0x246622b889b0f4d) (w 0x1b92032c0650f81 0x1c39d891b8f66 0xe1c1cc8244923b 0x1c48d8776923f)) (q (w 0xb44178491b88ae 0x248e3d987769243 0x167a492c6210b39 0xb9c34549278c42) (w 0x24ae16883149253 0x912496c0910149 0x1bba1c4c389073a 0x19bc2c746ef8de2))) (q (q (w 0x24be171868a8de3 0x23e2467c0e5119d 0x6d410b493181ca 0x9122f0c5e11267) (w 0x3b447c493585c6 0x6d42f38592926f 0x213c1f588489273 0x138434e84fa9277)) (q (w 0x24fe15383ca927b 0x1fca4a0c4af0ac9 0x1b94003494381a2 0x9f41f046e58dce) (w 0x13a434546e7850a 0x20bc1f58834928b 0x252607a8124928f 0x252e42183eb1079)))))) (q (q (q (q (q (w 0x9124a6c2dd05fd 0x35c462494f83ee 0x247648e823c92a3 0x168a4a9c1d11299) (w 0x8f24aac1ad07ce 0x19c418a473b8e76 0x1dde3bb845692af 0x9124acc37f0489)) (q (w 0x10da4adc397070a 0x17824aec3eb0bbe 0x97418045e1854e 0x258606b82f492bf) (w 0x1f2a4a1c0d71285 0x5e24b1c4a9095e 0xb3c1824965811a 0x25a6311859e92cf))) (q (q (w 0x1fda4b5c3e709e9 0x1a4b6c18d0302 0x140236fc6e10dbe 0x4a2370c69d01fe) (w 0x19ac189496f81f6 0x14f43fa43138636 0x19ae16883188637 0x2b24b8c0d30255)) (q (w 0x1c424b9c08f0572 0xb3c19647118f6e 0x20ec0fd881c92eb 0x2ac04884d692ef) (w 0xbca26bc1970146 0x226c3c5497981b6 0x52a44dc54b08ae 0x3d4280497b810a)))) (q (q (q (w 0x25661c5895892fb 0x25fe17a86710b21 0x260633284710cbd 0x86a4c1c2870135) (w 0x86a4c2c0670bda 0x3443fa498780ce 0x262e32082449313 0x2636274854d0a19)) (q (w 0x1aa408a84eb0a25 0xfac45384f4931f 0x26462a986c4914f 0x1f2a4c9c6a90762) (w 0x9124cac06700c2 0x13d24cbc3810722 0x75c17f493b9276 0xcba4ccc24105be))) (q (q (w 0x16e24cdc04f00a2 0x16042e1499d8cde 0x266c1428206933f 0x44c289832f065a) (w 0x52c01283029343 0x130c2bc49a381d6 0x10ce2198652934b 0x17224d3c07d122d)) (q (w 0x5124d4c62b0802 0xbf24d5c1490046 0x267428049ad81d2 0x26be20085b8933b) (w 0x26c635183b10655 0x264a2dfc5bf0d91 0x1a8c19849938daa 0x17bc2ed885a9367))))) (q (q (q (q (w 0xc9c0268204936b 0x146c0a449b7850a 0x26ee20485009373 0x1712478c27f11e1) (w 0xb7c47849bd808e 0xc1e1f28301060e 0x14d24dfc69510f5 0x1a1c17f49c182b2)) (q (w 0x1a7c2e249c38cf2 0x19e43438302938b 0x272614186c2938f 0x19924e5c87d07c6) (w 0x1a4e6c5fd099e 0x154c28746ef8dde 0x17ac2f2886e939f 0x274e101832e93a3))) (q (q (w 0x23f24eac4d10155 0x74c18148fd876e 0xa2419549d78d22 0x1a8c1db86c313b3) (w 0xcc4142832e93b7 0x15f42db49dd85ba 0x2786353833093bf 0x22424afc95f0605)) (q (w 0xe8419448918aa6 0xa9c15287d493c7 0x279e47e833093cb 0x279a4f4c57d0b71) (w 0xec44d949e78d46 0xb744ed891e9367 0x11402480a293d7 0x27be35186c293db)))) (q (q (q (w 0x27c61c983830489 0xaa442949f39392 0x248c3b049f58f92 0xf7a491c3f308ae) (w 0x75a183c38f060e 0x260a4fbc02904be 0x146428a49838092 0x26ce19a89b28a2b)) (q (w 0x249a451c68f1145 0x1a344b449278d1a 0x21ce34c887292d3 0x1aba43ac69910e9) (w 0xf544f949f98d1a 0x26ee34c89ba87ab 0x1a375c6eb000d 0x1ba400346e38dc6))) (q (q (w 0x1ba639b823c800f 0x8f239bc7390479 0x1d1416d423d8e7a 0x1ce63b9845685b7) (w 0x115a39ec77508ad 0x1dec22b47458ef2 0x1dce3cb857e88af 0x15fa3bac79b0afd)) (q (w 0x1e542bf47798f32 0x1dee3dd86aa8aff 0x1aaa3cac7bf0d55 0x1ed435547978f7a) (w 0x1d4e3db87528d57 0x1da2395c7b70e55 0x1edc37447698f6e 0x1ce63db87388dd3))))))) (q (q (q (q (q (q (w 0x1aaa2bfc7b70afd 0x1ee438146ab8f6e 0x1c8e3dc87228e07 0x1e0a3a4c7b90e91) (w 0x1ee437147838f72 0x1cde3dc87368dc7 0x1c9239ec7b90e79 0x1ecc39747258f66)) (q (w 0x1d863d987608e5f 0x1dca3b6c7b30ed9 0x1eb43d547738f66 0x1d8e3d687628f33) (w 0x8f2003c7ad000d 0x1e4437b423d8f5a 0x1d963c887648def 0x1df23b7c7910edd))) (q (q (w 0x1e443c7477d8f22 0x1bae3c886ea8f1f 0x1d6a3a2c7910e89 0x1d74394475b8eba) (w 0x1c5e3ae87168e53 0x1be239ac75d0e69 0x1d7438246f98eba 0x1d463ae87508e0b)) (q (w 0xf5238fc75d0e3d 0x1aa44d043cf879e 0x1d76351888487ab 0x3a3c8c1b512fd) (w 0x16523cdc10f0216 0x238c17847ab836a 0x179442c47ad836a 0xb4c48e47b38bde)))) (q (q (q (w 0x1a9c2e247b585aa 0x117a3dcc1fb0f6f 0x1aca3ddc54f0aaa 0xbca3dec62904c6) (w 0xb8418147bf85a2 0x23f446f48858396 0x25fe1b983cc91c7 0x11324d0c0db09e9)) (q (w 0x197a4f9c4cf0c06 0xee24fdc5f90c6e 0x27f636086c50516 0x13f4273840b0dc9) (w 0xaac1e544e789fe 0x13fe087800e89fb 0x1a3c16e81c90605 0x20e42ee883493ff))) (q (q (w 0x210c2ee88469403 0x204c2f1880c9407 0x17742f48858940b 0x173c2ee8870940f) (w 0x1ef63de86ae9413 0x12f62aa84bd0add 0x282e41785e31069 0x8c419583b511e1)) (q (w 0x18dc2fc85a70466 0xbc22d3c1fb0d46 0xecc1f14a0d836a 0xf8a1e7c9f1079e) (w 0xf3c1ef4a0f875e 0x284601682fe879f 0x5e24ccc99905be 0x246a509c2fd13ee))))) (q (q (q (q (w 0x10f250ac4e509c6 0x3440954a178952 0x286e48582f29433 0x28760ef81e51239) (w 0x266616f89990601 0x115a50fc0f70dc9 0x532253c4a3094e 0x78c4ef414d816a)) (q (w 0x1c38581089443 0x289646386549447 0x289e39b87550751 0x141c3454a2986a6) (w 0x76c2bd86c90666 0x193c10b85910c56 0x28ae354860f0362 0x28b609483110435))) (q (q (w 0x288a517c2a70799 0x86c06a80c9007a 0x184a518c12b0252 0x1bba519c7450f46) (w 0x4a406a80c901f6 0x3240924a358256 0x15c3774a3781ee 0x28e651b8a3500ba)) (q (w 0x3dc51dc2d9062d 0x28fe0bd8948947b 0x1b12520c1f1042d 0x14dc2534a438d42) (w 0xec44044a399472 0x291e19a894c948b 0x193a524c18d1015 0x28ac5144a4b918e)))) (q (q (q (w 0x202c40483cd05ba 0xe843478a4b04f2 0xc12514ca491026 0xf2c4054a2b835a) (w 0x28e44078a491452 0x227c3478a49144a 0x8f43a64a298bd6 0x16e2526c37b1473)) (q (w 0x105c4404a4f83c6 0x294e29e87f694a3 0xe6c4b68369079a 0x10f24b6ca29071e) (w 0x29560338a2987d6 0x1b1252bc1e10631 0x182c3264a598d9e 0x117c25d80ac94b7))) (q (q (w 0x1f0a03cc08d00f2 0xa9c4054a5d833a 0x294a44fc96d113e 0xa9c44f838f0736) (w 0x3ec50f489f92da 0x297e06486e492db 0x8f61d3823d0ead 0x29862c8857d03e1)) (q (w 0x1c9a531c2d70ce9 0x1a843644a658dd6 0x29a643e8a4294cf 0xbf418282dd069d) (w 0x4a401e821894d7 0x187443e4a6d80ae 0x29c61f5880c94df 0x29ce39c879d0c21)))))) (q (q (q (q (q (w 0x29ca53ac05d0431 0x742ca4a77849a 0x29ee126861094f3 0x29f616e83350601) (w 0x1b0253fc6cb0d81 0x1b2c5214a818c6e 0x2a16144891e9507 0x3a543c3b10d89)) (q (w 0x29aa544c117022a 0xfc2dc4a8b835a 0x9bc13589de951b 0x17406a812a951f) (w 0x2a4e2be85909523 0x120c54ac4870b69 0x4a405886ee952f 0x2a6610a81b70256))) (q (q (w 0x2a6e347838f14f9 0x2a3254ec3b107b9 0x119453d4a8d807a 0x2a7e1d0831488cb) (w 0x163a550c6370cc9 0x6dc53c4aa38afa 0x1b7c54c8a7494f3 0x253253ac79d0f4a)) (q (w 0x2a6619a868f071e 0x2a96233846b0b29 0x237252fca5f0eed 0x1d043d24aa78d1e) (w 0x1b3c4294aa994f6 0x13cc0924aab8d96 0x2abe1be835e955b 0x163a558c5370eed)))) (q (q (q (w 0x14ec22b4ab388d6 0x202a55bc537156b 0x2ae65558aa7954e 0x2ae255dca9b1015) (w 0x10742e04ab9913e 0x2afe31b85f7157b 0x2b06349857d1519 0x205a561c39b0fdd)) (q (w 0x2a143614ac58d96 0xda41e483a10666 0x202435482dd11ca 0x227c472cac501ea) (w 0x2ae40c682150252 0x29ec0648a74958f 0x49410884f30b2a 0x29d65528a6d0252))) (q (q (w 0x27a2564c4d30891 0xda41e449e98d26 0x6344728a749597 0x239655c889f158e) (w 0xda41e483a30e75 0x3ec06386e505fa 0x6dc094812b01ee 0xa7414981ad042a)) (q (w 0x844279812a958f 0x19c439f83a3062a 0x1e9453d85950b22 0xa7414986ef0dd6) (w 0x29d407b8a91154a 0x1a5c1a78ac714da 0x82c08e88e50612 0x2ae40c683bb113e))))) (q (q (q (q (w 0x29d6033843a91cb 0x4aa55cc031001d 0x15c4b74ac780ce 0x23964728812959b) (w 0x2982567c01b0431 0x6c412a821714da 0x1d543ab87370e62 0x8723abc3530752)) (q (w 0x277a530c1b700ba 0x3b40074a6d8d26 0x1b2c43888030406 0xccc3478a6b0d66) (w 0x2bc064812501ea 0x202436f86a905ba 0x29b43a38057035a 0x9c41bd8a31042e))) (q (q (w 0x4743ab823704f2 0xda41dd820b05d2 0xf341e583530742 0x227c472853d14c2) (w 0x16541888aac8eaf 0xdec0d88255042e 0x28dc56680070e9a 0xd4c530853d0eae)) (q (w 0x239417483cd0796 0x1fdc55588e68e9b 0x227c3a6853d1142 0x1d344508a488e9b) (w 0x1d5e31d86c08e9b 0x1a3c1cc861d0d61 0x239636586b2913f 0x1d344094a318d1e)))) (q (q (q (w 0x28de2f288128e9b 0x18dc2e1474d8e9a 0xa7439f4a498bee 0x8042e14a618526) (w 0x1a5c5104a6b8c72 0x2ab6365889e94db 0x1b223a6c74d101d 0x23f436249b7936e)) (q (w 0x2b4e365889f15a3 0x2b56369887d0d89 0x1b4c15e887d0d85 0x288424285b895af) (w 0x78c34d857d0ba6 0x2b6631c85c69443 0x152a4d7c9af0a2d 0xad4122454b8a56))) (q (q (w 0x227c43e4adb857a 0x145c34285c4913f 0x2b7e20b845e95bb 0x143a527c69b149d) (w 0xffc2254ae1883a 0x9c2224ae391de 0x28441804027889a 0x2b9614586469423)) (q (w 0x143a573ca430d82 0x5e2574c41f022e 0xb841824aeb8122 0x10dc241856495db) (w 0x2a3c1e5449f893e 0x2a5e54b856495df 0x1a6c1d281e70629 0x2bce0f4831895e3)))))))) (q (q (q (q (q (q (q (w 0x1cfc39d86eb12da 0x120423e85b495eb 0x10da54bca970903 0xedc1954af78802) (w 0x2ac01080a895f3 0x2bf60f9832a95f7 0x6f257fc5570a19 0x1a8455f4b0184a6)) (q (w 0x2bd634d8af4957f 0x13c249850b084d 0x1c38581049607 0x2c1e039800e960b) (w 0x2c2603e80eb0295 0x1aba183c68f060d 0x1a8c1e74b0b8c2a 0x1a9c4e943cf8762))) (q (q (w 0x1a7c31b8ad693a7 0x10e61f5843895af 0x1144de4b0d8812 0x2c3e305858e937b) (w 0x20a2588c1130a21 0xf3a589c8250bba 0x1b3c36143cf8d9e 0x2c5e2548564962b)) (q (w 0x2c6608989070a25 0x265a58dc4af0ca9 0x279a4e5c3911396 0xf7a58ec2dd12be) (w 0x17644134b1f90fa 0x271c2d14b21903e 0x1b7c3af83f29647 0x2c9e07a89be964b)))) (q (q (q (w 0x3a594c3b10659 0x167a595c0e101ce 0xa2c4ec4b2d8b02 0x2cbe072800e93b3) (w 0x29ca598c69910f5 0x3f43774b3384a6 0x115c2738b3581f2 0x96c1ee44e78eee)) (q (w 0x2ce613e8206966f 0x254a59dc4cf0ccd 0xaac3294953872e 0x2cbe0768b2e967b) (w 0x2cfe28c84cf0aed 0x2d061688697062d 0x15ba0c0c1811431 0x1aba50cc4cf0a32))) (q (q (w 0x13542ba4b438d96 0x10642e04b458dae 0xbf220cc69f0c7e 0x2a025a3c3450396) (w 0xd5c5314b498d3e 0x2d2e3528abc94c7 0x2d3631d85550d8d 0x2d3e06d837305e5)) (q (w 0x1a444424b5185a2 0x2d4e1ca86b4910b 0x22ca5aac2c31221 0x19dc44c48b38d4a) (w 0x72c1a082fc96af 0x1a341c986b096b3 0xe6c45b4b5b8c46 0x5e4010814296bb))))) (q (q (q (q (w 0x124c289402181ce 0xa941e54b5f8a22 0x2d8e0d0857496c3 0x2d96286804f0a21) (w 0x2d9e49383fd0b45 0x2b963608ae50d89 0x2da603883470465 0x19d25b5c18b1281)) (q (w 0x1a345854b6d85a2 0x16040fe89c49617 0x6942b94b6f8842 0x1840954b718db6) (w 0x2dd62a9857296e7 0x168a5bbc27f0cc5 0x153429a4b798b02 0x237636d88dc96f7))) (q (q (w 0x2d925bec54f0a69 0xa9c3294b7f89d2 0x2e0e27588b29703 0x133626680910159) (w 0x19925c2c39b1191 0x10a428644b98972 0x13a42ab8510970f 0x2e2e27485109713)) (q (w 0x113a5c6c18f09f9 0x1cc0a44b8f899e 0x2e4e1d083c69723 0xcca5cac6d71191) (w 0x18545a14b978d52 0xec41944b438d1a 0x2e6e0fd832e9733 0x22425cec3610d69)))) (q (q (q (w 0xb3c179489189d6 0x2cde59b86b0973f 0x2e8616e86910605 0x1a440e580e30605) (w 0x2e9604281489747 0xf1a3abc5550ead 0x97c0ea4ba786ba 0x12d43be87329753)) (q (w 0x1df619b8300896b 0x2eae19b81cb1741 0x2472446c88d0631 0x2bc418c83a30162) (w 0xb7c17f4bad862a 0xabc45e4baf8396 0x2ec6353832a917b 0x17025d9c4e10a01))) (q (q (w 0x14ac22b4bb58d3e 0x24ba5dcc46b176f 0x1a7c2e3492f8d4e 0x7525ddc6370b8f) (w 0xe6c3fb4bbd8062 0x16e413a81ea977f 0x16043dc41eb8b6a 0x48e09185648f73)) (q (w 0x1f625e0c18f0f85 0xe2435b4bc3831a 0x33406e86ee978b 0x2dee2748b7a978f) (w 0x2f2625b84c308bd 0x2f2e2ec85e910e1 0x9124f7c8fd13dd 0x1acc357826306c2)))))) (q (q (q (q (q (w 0x1ed63da82f2979b 0x2bfe35084e915fd 0x5040a280810a41 0xb5400f8b04979f) (w 0x13cc17982f705a2 0x44c28d850e97a3 0x1ee62fa87b897a7 0x1c940818a57037d)) (q (w 0x295e39f873b0dd6 0xec436a89cb07bd 0x14024e5c6a3067a 0x2f5608183190082) (w 0x1e5a5ebc47d0825 0x45c4664bd98e8a 0x2f4e2a98bd2919b 0x4925edc8e911bd))) (q (q (w 0x9fc1164bdd82fe 0x7e4060811a97bf 0x267e100899e8237 0x2be6353820115f1) (w 0xc0a5f0c581157d 0x7444b44be38d12 0x18dc34f86c297cb 0x182c1b486b697cf)) (q (w 0x63c5f4c655079a 0x2af25f5c2ab095e 0x11cc1fe4abd8b02 0x2b660fb8ad897db) (w 0x2fbe2e18495084d 0x2fc608780710281 0x12e25f9c62b0c99 0x10842e244b98c76)))) (q (q (q (w 0x2fde171832a97eb 0x2412461c51f1185 0x9943144bf986d2 0x147c4bd4bfb88ee) (w 0x504042852092f7 0x18f44f84bfd828a 0x3006042814297ff 0x267a246c48d0af1)) (q (w 0x12742b2499f8d4e 0x1a8c1d88b149807 0x301e0c683cc980b 0x24aa5c1c10d1705) (w 0x18dc4f74c098d2e 0x14744594c0b8c3a 0x30361ca88f29167 0x1192607c0550879))) (q (q (w 0x1b3c5ad44658c96 0x30463658be696b7 0x30325c1c51d1705 0xcdc4ff4c0d8db2) (w 0x12f636884bc93ff 0x2b024f4c5cf13d1 0x1a444a94ac18b9e 0x237634788dc92a7)) (q (w 0x2e12466c6a91199 0x1a445d74b858d96 0x2e8e1a28ba2975f 0x2fc256cc5f915b1) (w 0x173c5494bf1867e 0x2c663548b189827 0x2b4a52ac5e714a9 0x1a845734ad38d46))))) (q (q (q (q (w 0x227e369889e95cf 0x2eca4e5c1991395 0x1a745ea4bb38d2a 0x2b463518ad097ab) (w 0xb32446c69d1119 0x136a165c2cb047e 0x2e8a166c4dd08b2 0x174c53644db85c2)) (q (w 0x112c0178ae289bb 0x176c2f2886c94db 0x2e8e0da88c495c7 0x30562be81b50b25) (w 0x1f8a590c9b51641 0x1eaa032c99500ca 0x5e24cac7ad17f2 0x306635a8c1797f6))) (q (q (w 0xd4c0588a8d1239 0x85c17a82f104da 0x1a6c168892b0632 0x92c1784c1b83c6) (w 0x78c1688c1b042e 0x306c00982f49837 0x78c2e9821905a2 0x183c3194c1b8afa)) (q (w 0xbd23d4c7a90e76 0x1b343604c1d8376 0x308623986b4983f 0x308e27a8bc7156d) (w 0x30961a983550629 0x9b44abc9570b6d 0x3fc0934c2784de 0x30ae351868a9853)))) (q (q (q (w 0xbd2616c6cf16a5 0x7e41184c2f8ce2 0x11c43144c3180e2 0x3400480f29867) (w 0x3e4206891a986b 0x1522598cb3109f6 0x163a61bc73d0f16 0x13a428b4c398c1a)) (q (w 0xb6418c4c3b8d42 0x9d431a4c3d8202 0x1b7c38080de987f 0x2ff61a28bfc9883) (w 0x100c49e847f0875 0x310e12481c0927b 0x512622c7210381 0x2232623c10d01c6))) (q (q (w 0x178c42e488d81fe 0x20fa503ca0710de 0x1fba624c6950d2e 0x17220c2c7c3030a) (w 0x21724c5c69f1316 0x2e6a625c4af0956 0x313633e8677067e 0x164c2c782530c21)) (q (w 0x12342b94c4f8cde 0x4040818c40891b 0x154c28b4c5181fe 0x9d43294c538d42) (w 0x153c22f4c5584d6 0xcec0fd89b098af 0x316e06b879098b3 0x41a3bec2dd0ef9))))))) (q (q (q (q (q (q (w 0x317618b8315007a 0x317e02680510a1d 0x318602180470a1d 0x2636352841d1319) (w 0x140a631c7710825 0x188c357450385a6 0x319e231856498cb 0x31a6375873303d9)) (q (w 0x31ae42185cf1089 0x184255ec5f31579 0x15f460a859108d2 0x5740bb4469836a) (w 0x5de005802d0052 0x1b4636c6df0de5 0x299653281be98df 0x31c60cb807f0291))) (q (q (w 0x2f62639c4a90ca5 0x19d25ecc6750a5a 0xe8c5304c758ef6 0x144263bc3c9079a) (w 0x31e627586a9022a 0xbd263dc6150ccd 0x2ffc58a4c7d836a 0x8cc012822c97ff)) (q (w 0x9941318178804b 0x31fe4a785c684cb 0xcb2640c33913b9 0x1a243408113067a) (w 0xbcc00d8a649907 0x2f1c3ba4c8585e2 0xe7a643c4090816 0x25321cfc23f0486)))) (q (q (q (w 0x14744894c89866e 0x32360588c409917 0x323e2a385450eed 0xca447181f31269) (w 0x3ac19c89d69923 0x324e47e86c893af 0xc5a5cdc6a71735 0x3256168869d01fe)) (q (w 0x170264bc5f10b85 0x104a64cc5c300a2 0xcba64dc7770eda 0x78c10d4c9d8226) (w 0xb440f18314993f 0x52a651c6931943 0x49a652c149017a 0x78c4464ca781ae))) (q (q (w 0x318e3778c62911b 0x32a618c86730dc1 0x522655c69f1629 0x2cac0a14cad8226) (w 0x10044ae4caf832e 0x32ce48385109963 0xc4a65ac2dd0655 0x50265bc9e909f2)) (q (w 0x6c0de4cb9810a 0x93c12a85909977 0x32fe33e832a997b 0x2872660c0810899) (w 0x2e1a661c2d305aa 0x14746604b8796ca 0x33161f58c149983 0x87245dc6e31175))))) (q (q (q (q (w 0x3d41994cc78366 0x31b40354cc98742 0x103c081899c98db 0x332e0c683ca933b) (w 0x2232392c7250e75 0xca2446c1e3196e 0x19c10e4ccd8226 0x33463a087b0999f)) (q (w 0x2252669c0510851 0x35c50d4cd58c5e 0x336602f896c99af 0x163a66dc0f70249) (w 0x286a580c5931602 0x288a66ec0d707d6 0xa7410e4cdf85aa 0x16cc10d4ce18362))) (q (q (w 0x3e4064812699c7 0x6dc1f8859299cb 0x79420789e899cf 0x15c6268857099d3) (w 0x33ae39d81e10dc9 0x21ea676c2a7078d 0xcdc1984cef81fe 0x33ce07f89be99e3)) (q (w 0x194c67ac24d0c99 0x33e61f388f499ef 0x33ee1b5829b1129 0x3fc01d80391951) (w 0x33f61ad814e9953 0x1cdc3964cff8176 0x340e23186549a03 0x2eca680cd0103d9)))) (q (q (q (w 0x1b6c5a94d059582 0x341e0748bfc96a7 0x24aa684c3eb0f59 0x9e42db4d0b841a) (w 0x8341784d0d84e2 0xb441e38d0f9256 0x3174003870a9a23 0xfac61789388e17)) (q (w 0x14745d24939836a 0x344e28e8c0098bb 0x34561d081db1255 0x231268bc0dd0dc9) (w 0x12143294d19835a 0x1dac5eb84131a37 0x13ec07c80fd0dc6 0x49a68ec4e110f6))) (q (q (w 0x86a68fc05701fa 0x104c01d8d218082 0x1dac29c873c9a47 0x13ec68e8d230fae) (w 0x348c2804d2589c2 0x1cf422b876b166a 0x349423e8d1a9a4f 0x194a692c4e109f6)) (q (w 0x349c694c48708fe 0x62427e4d278a56 0x13ec01f8c8c9a57 0x32362708695137e) (w 0x34b600981b70439 0x13d42338d271a39 0x2f5c68d4d1d89c2 0xfc37787711a46)))))) (q (q (q (q (q (w 0x138434a89bf09f6 0xf2c0b183c69a37 0x349e1b488b682c7 0x1cfa697c6cd0d89) (w 0x1bac1388353049e 0xf2c1e6821b043a 0x34c608f812101fa 0x2cd4377840f0a01)) (q (w 0x86c01b8bb29a67 0xf1a69ac1e5081e 0xd6616d835906aa 0x1ddc1f78bb90b1d) (w 0x21ec28084830a5e 0x35427086951a62 0x1b941ac86750192 0x138434a8d330dd6))) (q (q (w 0x15f469a80c901aa 0x34d61f78ab28a5f 0x277c4f484850c65 0x1ec453d8c13041a) (w 0x34cc547ca8f0f4a 0x1b5c4734d378d2a 0x34ee31985b69a73 0x150469ec52d0ce9)) (q (w 0x34cc375878906b2 0x150439c87809a7f 0x140429584831a83 0x1a5469f80f910f6) (w 0x13d41f8846705d2 0x34fe674857d09c2 0x115c598840d1529 0x350e2708d33152b)))) (q (q (q (w 0x14e40928b351529 0x15f46748d3f02fe 0x13d41f884670d2a 0x341254ac81509c2) (w 0x29dc6094d05881e 0x140410a852b0906 0x34dc07c8ce510f6 0x13d41f884670d2a)) (q (w 0xa9c40a8d3f89c2 0x1e242a04a95952a 0x140427d8b350a56 0x351627084f508ce) (w 0x112c22484cf0a45 0x35263538a809a8f 0xf2c6a5c3a11821 0x351c2008d4502fe))) (q (q (w 0xf9c08e869509ee 0x35362fb84e109ea 0x348c6a7c4550a81 0x5fc3b887891a8a) (w 0x154093812b166a 0x13d423386951a9a 0xfc41f585a909c2 0x205a6a6c4e109ea)) (q (w 0xfac34a8d4d1a3a 0x16a427084f507e2 0x150422a84129a9b 0x2cd40bf87710f12) (w 0x154093812b01fa 0x47427b84011a8e 0xf241ad816a9a8f 0x1bec044873f06da))))) (q (q (q (q (w 0x3f40bf86eb0dbe 0x351c2808d4501f2 0xfac23383e70d2a 0x16a427084f507e2) (w 0x17dc149829d054a 0x2a546a682a7102e 0x138453884f4853b 0x8dc1d4429d853a)) (q (w 0x332c1e6835306f6 0x2f5c27d435b831a 0xd6c69f8c8f0aca 0x1b9429e83eb08ce) (w 0x1b8c3aa8b350ee2 0x3f407c86eb0e9e 0xfc434a818d024a 0x2ada1adc4e109ea))) (q (q (w 0xa9c68e8a7190ea 0x6340928b3506b6 0x13d41f883eb0d2a 0x2014174829d09c2) (w 0xd6e0338b0c853b 0x34d429782a71a6d 0xba4297c4e10afa 0x2a5614e80c901aa)) (q (w 0x1bbc28080571a41 0xdec1e24b0d966a 0x86c0f8823b04e2 0x347608f812119c2) (w 0x21ec28084831a45 0x2c343b88d3109c2 0x32406a84e10d2a 0x204469c87ee9a43)))) (q (q (q (w 0xa9c40b4d3781a2 0x3544df8d311a7f 0x34fc68e4d318192 0x1b94371874b0e5a) (w 0x14ac52f4d1d81fa 0x35452a840b08c6 0xe6c5454a558906 0x10440182190d1e)) (q (w 0x348463182a700ae 0x3474280848314aa 0xeec08e84e10d2a 0x34c406480d5018e) (w 0xa7454a8d3701a2 0x3542974a8b85d2 0x11f4558452f8192 0x1a542b284fb18ce))) (q (q (w 0x151c55b4a9589c2 0x2cd43728a951563 0x318a633c18d01fa 0x4a42a3805700ce) (w 0x1a54633887b0a02 0x2a2c297818d09c2 0xa7406480d505d2 0x1a3c5ae429d900a)) (q (w 0x78c61e891a8a5f 0xfc46548c9b1517 0x30a4295846707d6 0x1384370848309ea) (w 0x2d7634a80ff10f6 0x1ea439d81b11825 0x137437283a3074a 0x318a3d4cce9111a))))))))) (q (q (q (q (q (q (q (q (w 0x32406a848314aa 0xc4c1e0821a94ab 0x295456681e100ae 0x2d7406a80c90f52) (w 0x21ec27086e10906 0xa74402869501fe 0x1ea63038448853b 0x1fda566c38f177d)) (q (w 0x214a5dfc7f51366 0x1a3c51886b714b6 0x2b34347889918cf 0x1a3c44e880a9a3b) (w 0x34864d98808913b 0x26fc07a829d1016 0x87413581f09a63 0x13443d44d378432))) (q (q (w 0x24ec3e4884d168a 0x2a6401680ee8f53 0x13442ba4a999536 0x20f43e388410db6) (w 0x15040af8a9909a3 0x158439c87810f52 0x184200848302f6 0x3394280812500aa)) (q (w 0xf9c6a180af01f2 0x47434a84f50a56 0x34c42a1829d0b0a 0x339c1ad8ce90b52) (w 0x186270857d1a6a 0x184064852b1a85 0x15f46748ce71a6a 0x1ce2030cd310d2a)))) (q (q (q (w 0x15046a287810906 0x138427a84670a56 0x49459a8ab6815f 0x49a1adc5610a8e) (w 0x1ea659a86ef00ae 0x1dac28080050825 0x115c39e8b350f52 0x140407a8d209533)) (q (w 0x2a6427086950906 0x119c1f583f11016 0x138434a84f50a56 0x339602082189533) (w 0x348607e80570a02 0x140439681211a6d 0x13846908a550dc6 0x202a090c0c901aa))) (q (q (w 0x291452c4d3f853a 0x1a3c56683050d06 0x4840d68d3f0a86 0x18454c80c701a2) (w 0x18614e86951a62 0x9e416b8755074d 0x223426e83190dc6 0x1a5407f81e319d2)) (q (w 0x4865ae80c901aa 0x86c0d8826d0479 0x15c690831305ae 0x48452a81e117aa) (w 0x21ec27086e116ba 0xa74030869501fe 0x5f467f4061900a 0x1bbc0368a3d05b2))))) (q (q (q (q (w 0x32a422b87170df2 0x14ac23383eb07e2 0x120c27a88871852 0x3fc43d84e10dc2) (w 0x8e416d41218d2a 0x14b469b86750382 0x100c273872d0e4e 0x1b8c375877500ce)) (q (w 0x3e407f8b35164a 0x8f623384fb01fa 0xa7634788b71021 0x210c3fa8b85108d) (w 0xa76561829c85b7 0x2c94548818d02fe 0x5fc2a047558812 0x1e0c3b7841308aa))) (q (q (w 0x34dc0c6872d0e66 0xfb400b801f1522 0x13ec1748755047a 0x3f407c80ff09c2) (w 0x1a5427a880b08ce 0x7c23aac9bf09c2 0x310c0e0821b046e 0xea41e247839a6e)) (q (w 0x70411c8237049e 0x2a5414e488d9886 0x34406a811f0dca 0x3f407c80610eaa) (w 0x1b6c408411f937e 0x1d561c7833507ca 0x3e411e84091649 0x8f623384fb01fa)))) (q (q (q (w 0xf6c36a83351081 0x2efc522838d07c2 0x295639a8d36871b 0x115a08fc8a1023d) (w 0x2cd45928a7508fe 0xa7253ac4f901f2 0x5fc405429d8ac2 0x119c53a8a91053a)) (q (w 0x18427a852b1a3e 0xe3214ec11f09c2 0xa442b0817b0776 0x1d54268438d843a) (w 0xa4414e838d02fa 0x2a4410e817b0ac2 0x29d41f68017003e 0x150c03080f501fe))) (q (q (w 0x119c68f811f0a56 0x248a0bec4e109ea 0x49c241806700ba 0x14ac233817d0a02) (w 0x184270869509ea 0x323c2a0417d823e 0x1e0437280d1053b 0x3f406a80c90dbe)) (q (w 0x14ec2a4438d8a56 0x47c295838d08a2 0x35406486e30f16 0x20421c6c0fd02fa) (w 0xa441f044d18342 0x1bbc6218d208eab 0x152254cc729161a 0x3540648a990f26)))))) (q (q (q (q (q (w 0x140424182e900c2 0x14ac2708695071a 0x120c55b817d023e 0xe3454c811f0a02) (w 0x1840be80d50192 0x18634a84e105d2 0x1e0a08fc7970ce9 0x1b8c375872d0e4e)) (q (w 0x864621821a82fb 0x2a665f986c6871b 0x2c92586c279074d 0x248a5aec0170862) (w 0x49c24180170862 0x5c0954bf38a02 0x13d41ad85611887 0x184402435b89c2))) (q (q (w 0x21ec2958bf280c3 0x2fce27084f508ce 0xbdc1698cbd06f1 0x11a267fc82d036a) (w 0x11a60da82f706e2 0x11a41b88a1d0bc1 0x201c0da82f705a6 0x318c2be867519fe)) (q (w 0x1a542a084550a5a 0xfac234c6eb0e9e 0x1e2427a846701fa 0x1a5427d87a90f4a) (w 0x57c4df80f909c2 0x261c13883c699ff 0xbac39f880b14c2 0x1504296867505a6)))) (q (q (q (w 0x1de40af87a90f12 0x102469b81af0dd6 0x2d74371872d164a 0x119c27d80fd01f2) (w 0x26fc27a823d01fe 0xbae67f869509c2 0x33fe0da837305ed 0x119c234880b100e)) (q (w 0x1ea43d2878901fa 0x26fc07c869509f6 0x11a627084f507d6 0x100c273c53909cd) (w 0x2c943f784e109f6 0x3f407c82eb08d2 0x13d42338695137e 0x28e41bc42eb89c2))) (q (q (w 0xf0c17b880688d3 0x7c548821d1016 0x138427a82eb002e 0x28e606b880685d7) (w 0x3492175c06105d6 0x57c29c82971662 0xb4c30883790e7e 0x6d44b082f704aa)) (q (w 0x4741f5880718b6 0x1d3c59a87a50776 0x3f434a80f90dd6 0x138427a8467137e) (w 0x86c139809e9a43 0x19d4169873f052a 0x150404581950a5a 0x1de469b81af09ce))))) (q (q (q (q (w 0x4ac204842f0806 0x348411e8b5d164a 0x1e2437583bb01fe 0x1b8c3968719166a) (w 0x13ec07c86df0df6 0x119c4df80fd0d2a 0x8f651c84e109ea 0xd34139c6a30665)) (q (w 0xb3c1b48a4507b6 0xa44403896105ee 0x7c10c821d03b6 0x17454884f502f6) (w 0x3fc175823d01aa 0x18427089bf01ea 0x347c53a423d823a 0x138427a84670a56))) (q (q (w 0xa5c69442eb97e6 0x1cfc3d284570c22 0xb4c65e87a90dd6 0x161c4b082f705aa) (w 0x347c4038c5b036a 0x138427a84670a56 0x8f4030869505d6 0xbac0308a3885d7)) (q (w 0xf6e030880685d7 0x121c39685b51a6d 0x87413588950e6e 0x19c4169824b0432) (w 0x8741ed896105ee 0x49c233801f09f2 0x17427a852b1852 0x8f4175800101aa)))) (q (q (q (w 0x34da11ec4e10d2a 0x1cb4598847d0246 0x6d459a86e3156e 0x3f407c80ff07e2) (w 0x13d434a84fb137e 0x138406b853b0a6e 0x2c9420184568247 0xbae07e80f9166a)) (q (w 0xb4c125826b08d1 0x258417b8219043a 0x4ac0c682eb003e 0x14dc29d812316ba) (w 0x201c29e80d709ea 0x26fc27d80f901fa 0xd6a091c4e10d2a 0x8f409183db01ae))) (q (q (w 0x6e417b406180c2 0x184402412386e2 0x27dc576800e847b 0x840a1817900e6) (w 0x66c074868f159a 0x213442487f7116a 0x1f9c29787d68043 0xa9c54742eb8fba)) (q (w 0x2dc37586ef06b2 0xf1a1acc57d0cea 0x8dc13883db86f6 0xa9410b81f10476) (w 0x1be42c48d3700d6 0x1dc433a87490e6a 0x318c20980b70ed6 0x13ec1acc03f06b2))))))) (q (q (q (q (q (q (w 0xf6a273c4670d2a 0xb5c53082170362 0x15f40f18675061a 0x4043758c630e9e) (w 0xfc07a802109ce 0xbac2c2869509f6 0x12344d2845e8043 0x1fcc28f86cd0336)) (q (w 0xbac0108833128e 0x1154294852d0a72 0x16144df823d09c2 0x1f62010c3eb07e2) (w 0x8344ef43db847a 0xa9c53b86331826 0x8ec1b6835d078e 0x15f4405867517b2))) (q (q (w 0x1e9c05b84130a82 0x1cf4377876d0f02 0x1a5422b87770e72 0xfac1f8803f08ce) (w 0x279a273c4e109ea 0x239c3fa85878672 0x3d436688a30df7 0x11142fb88148e9f)) (q (w 0x203440b851f099e 0x1abc305864d0f53 0xfac1f3868f0d9a 0x1034242847d0802) (w 0x13d401083db09ce 0x138434a84fb137e 0x284a010c8071022 0x123462b44e7872e)))) (q (q (q (w 0x1b6c5b889a5091b 0x20cc4a388ff0a3e 0x161411e87d91142 0x138427a80210776) (w 0x1c8439787828043 0x23e247fc7390eee 0xe3247cc0e90672 0x1e0a4a3c675061e)) (q (w 0x15fc3ba87210e6a 0x14e456188b68e6b 0x1a3c233840d1246 0x223411d8a40934b) (w 0x1d3c15281830d56 0x1de422a806b0cea 0x13844d284130f06 0x4044038765016e))) (q (q (w 0x1cac3a9803f164a 0x1be4394875f0ed2 0x204423383f30ece 0x19d429688fe8d57) (w 0x2de0be80b70e6a 0x1dd4393852d128d 0x1bbc37584570df3 0x10c420480b70202)) (q (w 0x138440586ab0806 0x2422355c03f08ce 0x1d3e16d87358672 0x20e43a9c6cd1615) (w 0xb3c3a74783906a 0x1d3e29685390cea 0x1c263bb87090209 0x1dd23c1c7831065))))) (q (q (q (q (w 0x223610c85b114aa 0x1ccc47fc6ed0209 0x1d3c384840d1a6e 0xfc07a84e1111a) (w 0x874153821903b6 0x19d43b787788e13 0x1cce22a852d0826 0x2eea3a7c2a70f51)) (q (w 0x215c434886b0be6 0x1c240f1874f10ce 0x76c40582a70f06 0x5c00f821d0432) (w 0x26fc355800307da 0x13ec200846707ce 0x2c72355c4e10d2a 0x20ec34880e90672))) (q (q (w 0x1c26416884f177e 0x78c592801f0431 0x246a3a7cb5d0812 0x13d23b7c3ed0806) (w 0x843ec84e10d56 0xaa42594021847a 0x1bbc37586f88967 0x2d7427083ed0ede)) (q (w 0x119c01f81010e9e 0x1be619e8b988d57 0x201a3c1c8a11056 0x22361dd87a9913a) (w 0x6941c786db07c9 0x16044e249098686 0x223401049478be6 0x326c2d486068043)))) (q (q (q (w 0x195424e847d088a 0x1adc3f6860b054e 0x1f8c347839b1462 0x1f7429187d70fc2) (w 0xfc200823d09ee 0x26fc270869509f6 0x161429e85370aba 0x1fdc47c883a934b)) (q (w 0x10340ef8894938b 0x1b2c55686fa83bf 0x277e15386fb902e 0xd643cb8357174d) (w 0x2e0437d43598e8a 0x277c1ac847d090a 0xd6607a8695138a 0x16424efcacd18cd))) (q (q (w 0xd7c18a866d041a 0x29841e083c305ae 0x27de1ab8674841b 0xc3c2c4873f078e) (w 0x86c10e81dd0622 0x31b46708611041a 0x277c54a8b81031e 0x1c5423e8485029a)) (q (w 0x1b9437587a5156e 0x119c1ac81010dde 0x138434a84fb007e 0xfc429e8537137e) (w 0xfac4d2880707d6 0x83623383e7047a 0x248c38780030209 0x1aac05b4105956e)))))) (q (q (q (q (q (w 0x21cc1f684030862 0x2de01f846709c2 0x111c64d805519c5 0x1954327849d08fa) (w 0x1adc3f6860b054e 0x1a441cd87e3170a 0x1fa429187d70fc2 0x119c1f384f70fba)) (q (w 0x14dc2ae803f0802 0x138427d80b70a7a 0x4121acc695137e 0x296a082c53708ce) (w 0x1adc429847d090a 0x4043a78b851936 0x1c2456687f70d22 0xfc07a882d109e))) (q (q (w 0x1aae47c87ee87db 0x11f42428b8105b6 0xb6e29e803f020a 0x1b2c58588e70ffd) (w 0x21744a388708e13 0x1c26384870f90de 0x121410c8b8103b6 0x2c9464d801f08fa)) (q (w 0xb6c080874f16ba 0x14dc01f840108ce 0x224c2ce42db8a7a 0x20dc5c085810be6) (w 0x1a3443a847d090a 0xc3a74947906a 0x251c4918c9b020a 0xd641f682db105e)))) (q (q (q (w 0xf9c11e820d016e 0x1a5427d803f08ce 0x14f429b89bf09c2 0x83619e8b28816f) (w 0x1c7205bc88d016d 0x19340c886130f42 0x13d405b802085b7 0x27143f0402189c2)) (q (w 0xd6610185c4816f 0xebe1d583af0489 0x14fc48d43ed865a 0x2b3a38ec0d90a72) (w 0x6c10e474f8026 0x14bc3fa491b8026 0xb7439a452f9082 0x76c175852f128f))) (q (q (w 0x3234009801b0432 0x2c12297c9bf01ea 0xfc058852f01b2 0x26fc270869509f6) (w 0x22dc518886a8a5f 0x269634787ef0736 0x26924e2c5f71775 0x2906646891b054e)) (q (w 0x1dd252ac1a30f85 0x1c7439d81b1081a 0xc443cb82170cea 0xf141d183a5061a) (w 0x14e40b4816509c2 0x36437586e50dde 0x239a186c03f0162 0xf163eb87ed0d96))))) (q (q (q (q (w 0xa9c1e280f50df5 0x11f4242864c881b 0x69436d83068df7 0x2a6c3ef88410686) (w 0xa5614a873a860f 0xbda1a1c9091021 0xbda53ac1af06e2 0xde2547c1af0496)) (q (w 0x2a6e2ca87ad04aa 0x5f600e83eb02f9 0x1e4417b82550c21 0x102469b4aad836a) (w 0x2846364ac38862 0x2de05b882c959f 0x1cec0ef872f1a6d 0x21cc4914aed8432))) (q (q (w 0x2c2c423487390ea 0x302c3ae4b299296 0x2e663ff886d10de 0xe245d3c8b710d5) (w 0x1a344fc86151006 0x19424fccb291732 0x2e6614b821b04ea 0x17c431b85811769)) (q (w 0xfc0d98b049777 0x30a601f8b049817 0x5c10e88ff14c1 0x302c17a82d31852) (w 0x1a8c10648ff807e 0x2e6455589f8841b 0x184c169873b04d2 0x1de429685390cea)))) (q (q (q (w 0x10b4204876f085e 0x1bac5ae8b250f4a 0x6d40d786ef0dca 0x2e6623384e10366) (w 0x14e410b81df1a35 0x184439d8379052e 0x2b0c5928791197a 0x1b8c3d2874b0e5a)) (q (w 0x13d423386ef0dca 0x138434a84fb007e 0xb4c33882f7137e 0x14e41bc41df85ea) (w 0x9ac3748aed0e8e 0x5c10c821d151e 0xbd417b82d303be 0x119c07a88ff1732))) (q (q (w 0x1a5427d803f09ea 0x21aa0efc9bf09c2 0x10bc32a89f90d9a 0x2e9a3a3c42d0812) (w 0x1d1c39985ad0c9e 0x1a342d2860b0c2a 0x19d42bd83e71026 0x6d40d684e10a5a)) (q (w 0x1cce149826906d2 0x1ce43b1840307e5 0x119c2a087810f0e 0x1d8420483f28e8f) (w 0x1ccc33a873b0ee6 0x2d3c1b587470a5a 0x6bc0da846709c2 0x10243a287788e67)))))))) (q (q (q (q (q (q (q (w 0x12c405047618806 0x1ae10d864f00d6 0x204c050c68d1131 0x47a3b9c3691016) (w 0x27e620187610e8a 0xbcc0da87330ee5 0x77c00182d505ea 0x13ec01f84f501ea)) (q (w 0x844df84e10d2a 0x66c46141df847a 0x1dce23586128e67 0x86214ac29f0529) (w 0x1cec14a826b18da 0xcf43ee42958dca 0xa7e47e89b30652 0x5f6204843102f9))) (q (q (w 0x1e0e05b878305d5 0xce416e89eb0601 0x26ce2288d4e9187 0x12c6258809d0559) (w 0x12c625884b30c99 0x85a259cacf0435 0x318a50eca1d052a 0x36c2798c151366)) (q (w 0x2b0e5e3878901ba 0x2c411e80dd1609 0x1a5427d803f03be 0x12d2567c9bf09c2) (w 0x34dc15282a708c6 0x4c00d891b087a 0x10240be871d191a 0x2c4582417d8806)))) (q (q (q (w 0x1a5427d803f096b 0x244a5ccc9bf09c2 0x20bc3e2851f0346 0xa9429788330fba) (w 0x8f40be8b991236 0x77c05880f5018e 0x138434a84fb007e 0xab20becacf137e)) (q (w 0x1e0a04ec09d0c9a 0x4c00d821903b6 0x77c11e8b9901b2 0x5f456789bf01ea) (w 0x1dbc3bc8d3c82fb 0x231427a81b508ce 0x102434a84e105a2 0x24ac107843c83bf))) (q (q (w 0x15041d18463055b 0x321c33a852d0f2a 0x1e2416884e1036a 0x77439d452f89e6) (w 0x14bc0ef4783842e 0x2d3c37786eb0d2a 0x119c592452f85a2 0x78c5d647c589ea)) (q (w 0x14b41ab87949227 0x2b3e4f880a09237 0x23125ccc39507c1 0x1f125d3c0dd0366) (w 0x1bac2708ba303be 0x2e9c2974c0b974e 0x1e0a297c1010206 0xbc41b8836b14c2))))) (q (q (q (q (w 0x1b94297878385a2 0x4040818ba70dd6 0x118c1ae82ac8a5f 0x13cc29685410f2a) (w 0xbc2156c0db0f12 0x19d416882ad1236 0xab627082d1190e 0x10f2219c4330439)) (q (w 0x18d4219821108ca 0x2a6c308823b184a 0x34243d58aa504aa 0x14bc15681b507d6) (w 0x1e9434a84030812 0x1b943a586ef0f62 0x40c60580db174e 0x1e244d942118202))) (q (q (w 0x22c035423b8dde 0x11b423184b280d7 0x9dc13c806b055b 0x1b9437e86ef0efe) (w 0x1aa13bc6e30dea 0xd7415686750b5a 0x1dfc13b8a57012e 0x1b9437f86fd0dde)) (q (w 0x318c0f186e30dea 0x22e04584b080d7 0x22c23684630139 0x25c1ae86750b5a) (w 0x1ac613821514ae 0x1bbc3d2877f0ee6 0x78c3a186ff0dfa 0x1b9438d819318c6)))) (q (q (q (w 0x328416881af1226 0x138406d823b18c6 0x92c612829480d7 0x78c035821705e2) (w 0x36c168823b18c6 0x2e9c60582111586 0x40c080823d0d2a 0x22e585881680d7)) (q (w 0x20ca04bc8dd100d 0x202c04b809d9142 0xc541ae8674812f 0x21341a188328327) (w 0x242440342118fce 0x846108880b0fb2 0x84646830d012d 0x138434a84fb00d6))) (q (q (w 0x25e11e817d137e 0x5a40b28c770421 0x323437580970522 0x1a5427d806b0042) (w 0x26fc080810309c2 0x201a04bc23d02fa 0x25c06c87a91482 0x26fc27d806b0042)) (q (w 0x8f4270869502fa 0x27e44fb82f280d7 0x13843b0876f05aa 0x2adc5e384f5012f) (w 0x100c27085370a76 0x1a5427d803f02fb 0x31d2108c4e1137e 0x1d7c3b1836b0afe)))))) (q (q (q (q (q (w 0xb5443a83f305e6 0xfc47f81050006 0x26fc270869509f6 0x856279853b0a6e) (w 0x85401f81011815 0x138434a84fb137e 0x331a10ac4f30422 0x1de213bcb2516ba)) (q (w 0xde41ab867510e6 0x1d9c3b281af0ea2 0xb541f982f305ea 0x9ac57642ad8006) (w 0x2a3c17a821905a6 0x2d7413b81b3174e 0x13cc10a82ad164a 0x1a5427d803f0a7a))) (q (q (w 0x14dc10889bf09c2 0xc441e342158a76 0x31b43c1821b05de 0x1b9454a818f160a) (w 0xfc05880dd0dd6 0x26fc270869509f6 0xbc46858b0484ef 0x2a54169836b0782)) (q (w 0x37437586e514c2 0x1a5427d803f0162 0x8444df827709c2 0x9de270821509ea) (w 0x2c2c42c89c510d9 0x76c3288aab0e1e 0xd7411c892b0ee6 0x12d416886750f2a)))) (q (q (q (w 0x21d423e84850ef2 0x2c43d286eb0802 0xab634a84fb007e 0x1e5448d835d1a1d) (w 0x1de425a82d10cea 0x9dc55b8875055a 0x2c406e8bc70dd6 0xfc29b821509ea)) (q (w 0x26fc270869509f6 0x84611e806b0422 0x85641a8b431071 0x158c33a835718ed) (w 0x10f44fc87610e8a 0xc3c0f187090806 0x76c2008215081a 0x87410c84fb054e))) (q (q (w 0x26fc64680130036 0x14dc11e84e10d2a 0x13cc035853d0a76 0xa7a13bc2110042) (w 0x2284415883516b6 0x2a9c10a429f816e 0xb6c2b242159556 0x285c64d847d090a)) (q (w 0x78c10a82a10552 0x86427d81db053e 0x4009801b043a 0x1a544df8c8d01ea) (w 0x14ec29b823d09c2 0x9dc108802109e6 0x1fca108c06b0a7a 0x31545564215977e))))) (q (q (q (q (w 0x1dc43d2893317ae 0x1bac50e873f052a 0x95416a82d30dde 0xbdc29d83f107d6) (w 0x6d427a879105ea 0x1b943c18b04843b 0x1a5427d803f0dd6 0x64213bc9bf09c2)) (q (w 0x18442b286530552 0x1eb423e848504aa 0x14ec2798ab70f56 0x1c6c5e387a50a7a) (w 0x37406682770dca 0x13ec4df803f043a 0x8440da84e10d2a 0x159210ec23d00d6))) (q (q (w 0x5341af837d0786 0x1cac3a881f10622 0x11f43ce87a50e22 0xfc53b8a7b1552) (w 0x2da0f8c24d04d6 0x2aba05bc215185a 0x1c4c3a48737029a 0x2dc18881910e32)) (q (w 0xa9c154864b0aca 0x19b42be860b03e2 0x864135824d0ce2 0x6c6968ce714f2) (w 0x14ec29e8c8d0026 0x844035823d0a6e 0x26fc07a821d0042 0x6e270869509f6)))) (q (q (q (w 0x1abc423862315a1 0x21aa010c68d1616 0x84035c6cd0d96 0x25e2058096816f) (w 0x864098ac50041 0x102c3b7414d8a86 0x1ccc3f7419187d2 0x33920f8c80d1022)) (q (w 0x7c43ec42118076 0x265440b80db07d6 0x352440a41f180d6 0x33a410ac6cb1012) (w 0x26541f78c8f0dca 0x7c440b85430d96 0x8620f8c0cd01ba 0x844280803d006e))) (q (q (w 0x2ab4372879e8423 0xbd455283f105aa 0x8440f881b509ea 0x1a5400d814d036a) (w 0x15220a6c4e1047a 0x1cf432a878b0abe 0x14ac53a84671466 0x7c61538d2909ea)) (q (w 0x8766a0846b1a05 0x1a8c36283691725 0x1a341538809116e 0xa45d442779022) (w 0x1b3440840298b4a 0x9de409854304ee 0x876694852b0439 0x2f1c1e682ef0421))))))) (q (q (q (q (q (q (w 0xa9c6948ab70ac2 0x9dc34a84e103e2 0x29620a6c14d0036 0x213c0f8c6a30762) (w 0x1b3442642779086 0x1a8c40442958d9e 0xa7e4058a4514b2 0x534150c01b0a86)) (q (w 0x2ee416a86ee829b 0x13d43c882f507e2 0x2c1428042a9836a 0xaa41f882d50906) (w 0x6d427084f505ea 0x2a94295829c8553 0x3345e386e50f12 0x84415480db01ba))) (q (q (w 0x138434a814d036a 0x1b7a0a6c01b047a 0x1d1c3c085010202 0x2ea14ec4670a82) (w 0x16ec3bc42a98202 0x115c0ee8675090e 0x1bbc52b877b03be 0xaa400386eb0f8a)) (q (w 0x1a545d3836f02c2 0xb44179852b17aa 0x6bc27084f508ce 0x4042804007918a) (w 0x323c49186e5012e 0x119c003829d0a8e 0x1a545d384f50a56 0x1e27082d117aa)))) (q (q (q (w 0x25e3c9823b0a91 0x25c22a8453176d 0x1c0668bc701b6 0xb445ea8ba70036) (w 0x2f1c558814d09c2 0xb445ea801b000e 0x1502003c14d09c2 0x36c0da8aa50a56)) (q (w 0x2f1c5588bc70f12 0x2f5400381b5118a 0x6c270814d05a2 0x160431b8c96800f) (w 0x1a8c54340978d3e 0x77e0f185ba829b 0x30da04ec09d1099 0x2e0405b423b88ce))) (q (q (w 0x8ec23f84871026 0x13d400d852b0a86 0x1d9439340b789c2 0xf421d838d07e6) (w 0x120c23f8501006e 0xf4280423b8002 0x1c9c205805b071a 0x411d87451246)) (q (w 0x1c05b87a88477 0xa761538be8816f 0x201c3478021053e 0x2dc2a1855f0ac2) (w 0x58a05bc0070036 0x14fc10e41638742 0x20245698816855b 0x58c3f742db900e))))) (q (q (q (q (w 0x202436686a30d8a 0xa9c40886cd11ce 0x58e2a1880705b6 0x536415814d1059) (w 0xc1c41d88c30fc1 0x58c14a814d0d1e 0x1c720b1c0c70a86 0x8f40b142db8196)) (q (w 0x58e05b80070036 0x157c2b0829d0041 0x8f6403868f0a86 0x201c11e8abb1011) (w 0x1b3c0a6423d818e 0x8f40b1414d905a 0x2de003801b016e 0x58e34f8641183d))) (q (q (w 0x2c2c438823d923e 0xa7634786b31026 0xa744338b0b10d5 0x17c42ce429d80d6) (w 0xa741538d28860f 0x120c186c48703be 0x28ea187cc370a86 0x1a5418743438202)) (q (w 0x22dc11e8850861f 0x213211ec68f1142 0x121c0ef823d1142 0xd5e2a18c370906) (w 0x1bbc00f80170431 0xc3c1ab4219987a 0x119c2958695100e 0xe32187c4e109ea)))) (q (q (q (w 0x40c0f085010076 0x201a1abc7230dc6 0xa9c32a435d800e 0xa9c1568c3686bf) (w 0xe9469d42ad8a56 0x78c18c83130ce2 0x1e343cc82ad053a 0x1a5424184f90a92)) (q (w 0x269214ec52b0a86 0xab43c5835701b2 0x1404058852b0a92 0xc3c2708695053a) (w 0x150c34a829d061a 0xd7400d8007016e 0xab62c08306853b 0x82c003829d0f51))) (q (q (w 0x64e16b8192853b 0xc1e61e874f01bd 0x78c61f8d1d100d 0x1ebc3808307061b) (w 0x157c29d87450e72 0x18400386950a7a 0xa742a28547016e 0x862187c20b0036)) (q (w 0x8ec55b87af061a 0x14f42af853b0e8a 0x1a54270830f09ea 0x15142a380b7000e) (w 0xc36105801b053a 0x1e5c1e5830b0ce9 0xc1c185ca6314c2 0x1d14382877918ee)))))) (q (q (q (q (w 0x14f42b0853b156e 0x184003869509c2 0xa7418685450a8e 0xc3e105801b016e) (w 0x1de463b830b0431 0x14ec55b87450476 0x138418784f50ac2 0x151c05b80070d2a)) (q (w 0xc34105801b0a8a 0x14f4620423b853a 0x86422b430b8e9e 0x267418584f50a76) (w 0x151411d81e3187a 0x138405b829d0a8e 0x184003801b0d2a 0x104c28040b78416))) (q (q (w 0x8ee1d2873e8433 0x86214ec9d91925 0x86600281011516 0x6c4691826d0e7d) (w 0x33a428082d70626 0x40c5ea81e10422 0x1d143b682190dca 0x1a542a38545191e)) (q (w 0x64c5868cb68423 0x1a542be84dd03c6 0xa8610582a08433 0x18d431882971449) (w 0x22844ef868f159a 0x1d6c3d78219100e 0x157c29d8ab70e8a 0x1c27085470a7a)))) (q (q (q (w 0xa84105801b0a56 0xb6c27a4219816e 0x86446e809c85b7 0x1c403820b000e) (w 0x339c545430b8416 0x15f45108ce91a6a 0x20b2186c0b70d2a 0x1c04e830b047a)) (q (w 0xa8418682190a86 0x276105801b0a56 0x18a210cc8f91011 0x28c435b847704ca) (w 0x8643f7423d82f2 0x18429e88070fb2 0x84210cc20b000e 0x6c27083f107d6))) (q (q (w 0x14ec10c80b70416 0x34b453d8a7884cb 0x165412a837a8543 0x10f41a1820f0746) (w 0x2e04150821101be 0x99427a8307187e 0x1d443d187af18ee 0x14ec55b87450e0a)) (w 0xc3429e855f0ac2 0x13842a385450432 0x184003801b0d2a 0x186105809d016e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,756661917841793065),(13,756661918311833641),(16,122053307695158),(18,8560118009301034123397),(19,8560262142083443769477),(20,604186074244249544311061151885),(48,57181114916905),(50,900803498021822473),(53,17247895648),(60,539803519761609985081052635269),(69,17181745264),(75,132506655170726),(78,57180443639849),(80,15369511100),(87,292182866996293698543622979588),(130,2028481144309498530578001354219526),(141,64684283618913795192324247),(143,122105861654081189108465714),(144,3726634146296164982804),(145,454899300049461268),(166,999898077618159668),(170,122060488810643),(177,127008694321327),(187,8043627195132965789829),(190,292184075995900314209734795270),(192,53328260309000),(194,85771571437601),(200,3320805786572240232466),(201,4353872999242873102374),(231,828761848849604741),(239,35667370430758767548620841),(245,5963320608758734235036160794886150),(248,14899749047),(262,869295345343078550),(266,132506050150454),(270,4169432587802539065372),(285,14905261980171605827628),(286,73752887558566237699285140),(299,39881545868000115800210396658262999176),(313,855784546461073558),(315,1026942767542566966),(330,17247764544),(334,74357129089431369982271660),(335,14898692150),(340,26297162090371741957390355),(342,9003096605238333579460),(356,74355727132368820700758148),(357,1080969475564830864),(358,1080987069898621072),(365,369338054961504262),(373,684599923408338968),(382,846777897163456660),(390,3837386687577068068905),(393,34088551759894),(397,100066027905078),(404,855785096552431766),(408,9076653869361651949718),(417,531472588946726931),(428,74357498236005667501957255),(429,436901396495933460),(431,4169450606598088564777),(452,12685000861),(463,864795044384989340),(471,106115691372716),(482,815235102954192920),(487,106115221610656),(490,4665489063924366747346849066451097),(493,92369178132567),(502,74356059178275094828253334),(524,1044962122311262409),(540,468429891483254792),(555,224306412503116),(564,2361457992901016780828),(576,4353900032388126875727),(582,9445746398265492471968),(591,3837359659931050475552),(595,1837530776884428881),(602,1992356458997481521156),(604,9445818460806728720560),(606,132506252411087),(614,72845344589573134576918664),(616,106113677893728),(619,39881383643390443131807643919503704200),(621,1031423831812808851),(622,495452590638030889),(627,564556275180336248084145348756),(638,508942496181780497),(639,824242854582960260),(641,32989308690457),(647,999917878962077846),(650,1013428127551529110),(677,192420910907470),(696,8302034751047320469649),(707,824258249155092630),(720,1062977070777794724),(723,8892371076209278525576),(735,9076838537838168883367),(739,1071984270166769830),(752,4169419059958408093734),(821,531454996156563478),(853,100617461899292),(879,213856219611140),(880,391858252256043033),(881,216055242866692),(882,218254266122244),(883,9445602263833211363488),(884,213858904293420),(885,222652312633348),(886,3318039),(887,224851335888900),(888,486445941139333188),(891,3318025),(892,869295344537772182),(893,508966138500735047),(897,3219733),(901,2393537277658033766501095275806724),(902,833250047998459944),(904,3186971),(907,3350811),(911,3350817),(913,3219749),(914,161082346160172),(916,3350821),(917,3186983),(919,3252519),(920,3285287),(922,6752323580377926148246),(923,216057927548972),(925,217707194990636),(926,216060075294796),(927,222105241501740),(928,224854020571180),(930,222657145061452),(934,8412530502476195242009),(936,3350845),(937,16175112417),(938,9445602264933595349041),(939,1153056760712143055),(941,3350847),(942,1153051259261132950),(946,3318085),(948,3187015),(951,222855504012178968680335556614),(953,200118431940652),(954,224307217989731),(955,217709342736460),(958,9002857885317668872340),(967,3318111),(968,3984965149811403989012),(970,224308627193914),(972,3285359),(973,100615582834820),(976,3285357),(982,3837377668281373466665),(985,125357748199465),(986,18135842856281024290144260),(987,8560329705973257527462),(988,1040457421293019305),(989,15101321420),(990,1153055661133430988),(991,32989040254996),(994,30226171080663987229081604),(1082,463924093772251215),(1083,1080990366620786742),(1084,6936804533563372576901),(1085,64877494984726),(1086,12953575596),(1087,32989040255001),(1088,972895731106570438),(1089,29139205824534),(1090,8449437547607555735699),(1091,391843406298685460),(1092,140753462083795),(1093,8043501078399339872396),(1094,1581108),(1095,531458844581601302),(1096,1013428677843796115),(1097,1067452075250319412),(1098,3320765255823988736044),(1099,4353927054535982620742),(1100,16376144060),(1101,427891448395448396),(1102,1482816),(1103,132504104722613),(1104,1581237),(1105,15100977325),(1106,977365238222078024),(1107,468429891482976276),(1108,8597047484457519939624),(1109,8597088054792686436376),(1110,833250047998476328),(1111,833201119059836952),(1112,74357498236005668642955430),(1113,8523364151435908554902),(1114,8006751703237483102272),(1115,16376406204),(1116,106113677860892),(1117,3172948079714691497988),(1118,106115355779241),(1119,6825997952931338715164),(1120,134154177446029),(1122,30240126828564),(1123,16376103021),(1124,140753663467708),(1125,132507191689388),(1126,7932928714643804070023),(1127,9002857885867424587923),(1128,77380144655278989490192553),(1129,968384434159108228),(1130,6936804533563641110676),(1131,9445818463007429492911),(1132,9445818460808204910767),(1133,9076626847213796114495),(1135,855785096552530070),(1136,7010591510957722353799),(1137,828762948696899734),(1138,16376537276),(1139,17181352093),(1140,105007722922016),(1141,833250047327371304),(1142,6825997952930667626524),(1143,8560262140434176327816),(1144,105015844151461),(1145,140753663271100),(1146,5839028244),(1147,17181802675),(1148,100617461932185),(1149,7010591510958125162646),(1150,12819292332),(1152,725165861937872960),(1153,88521223381088),(1154,17181409389),(1155,950360688727212182),(1157,4563820564),(1158,118207768879236),(1159,84122774044758),(1160,9445602261634255134873),(1162,7969822186295728988181),(1163,65288783381671362859958405),(1164,201766424133708),(1165,27381424189),(1166,2140029502323630850052),(1167,12685058222),(1168,32989040255012),(1169,30226466255621554296102916),(1170,9003056068993060806852),(1171,1044961022799618212),(1172,9076897086833086128275),(1173,531458844581601318),(1174,62871706505693199774892168),(1175,9003051563743092105399),(1176,828762948898103443),(1177,3837377660034230853670),(1178,100617327853740),(1179,828762948898103429),(1180,454903698095939604),(1181,8412616123095649353748),(1182,3837314623934776664072),(1183,508942496181854240),(1184,508960090515308561),(1185,98966515687445),(1186,9076897086833690337458),(1187,824258248752439446),(1188,83015275585556),(1189,1026930678417629238),(1190,9002857885867559002276),(1191,1040433780048076967),(1192,30240126828569),(1193,8449437548707872874653),(1194,9003056068993059692581),(1195,35667370430758767011749926),(1196,106115557138606),(1197,103915996954781),(1198,508962288599375942),(1199,9002839869819446468756),(1200,29140413874201),(1201,900799097895395409),(1202,6936696433976766767237),(1203,9002857884217016221747),(1204,1044961022799356068),(1205,13221117972),(1206,1787959290313760772),(1207,247715573369208839),(1208,238708374114467845),(1209,62870525954606529082695816),(1210,9076653869361651695667),(1211,8523260544995784310824),(1212,32988906012701),(1213,68009493773195773224362132),(1214,680108420758126662),(1215,292763116058705949),(1216,9445818464106941358256),(1217,13825794191),(1218,4169292949822187552793),(1219,3837251556495415623705),(1220,819740897712480277),(1221,8523413684433733386406),(1222,8523409192380991725769),(1223,972895730301067411),(1224,1153056759638319294),(1225,123709488111799),(1227,106115557081245),(1228,73752887558569537844977832),(1229,9076694401758298259591),(1231,8781695141208258961583),(1232,45084540575773),(1233,604180027954741832651149353093),(1235,65289410679057909577621637),(1236,9076838540034976899143),(1237,7969822190145161576581),(1238,6936804533563037032601),(1239,40878264097695864795424173682114445350),(1240,869295895434641574),(1241,191321466331164),(1242,126457259827241),(1243,9076870063033479913623),(1244,68010010282024888819695752),(1245,463918595878494230),(1246,9076843046387410083975),(1247,6308945942),(1248,8191340772506639499410),(1249,1022420481855627428),(1250,1085494517279801510),(1251,1022418282630906004),(1252,1153056757289197743),(1253,1013416031312650393),(1254,77380144857962415681773744),(1255,1013428677844189334),(1256,131956697014313),(1257,8523224525002509566087),(1258,68009493737162027396350088),(1259,8449433044008532385925),(1260,9076874545743393079471),(1261,1153022671958982831),(1262,9076626847213997645974),(1264,8523251547150365401238),(1265,828762947891413055),(1266,1080943079768596521),(1267,828762948898226326),(1268,56631627399206),(1269,1153025420805202101),(1270,6494006103054195196039),(1271,140753461764268),(1272,12953559214),(1273,72846082639502610793832584),(1274,8855301925678172479529),(1277,9445818463007362384041),(1278,9445840973306300678326),(1279,824258248953725061),(1280,1080989266974941236),(1281,1080989267109158966),(1282,15302459497),(1283,131956697792617),(1284,131956831232101),(1285,1026930678283706420),(1286,454896551270432809),(1287,77378373727311667630825632),(1288,9002857885867424759941),(1289,564557484216872355952596328596),(1290,373841655125557252),(1291,4169432588350818648072),(1292,9445818456959444771017),(1293,37387422310420),(1295,14646962506250328260612),(1296,463926292258414633),(1297,3173083187703512612868),(1298,9002857846829593788464),(1299,283758665985802284),(1300,468429891953041416),(1301,9002857884217955745829),(1302,257510570782376071020819980296),(1303,508942496047636512),(1304,16174776501),(1305,4021840617514677665836),(1306,1842002486311985160),(1307,15301681193),(1308,12079800341),(1310,531458844581371923),(1311,88520819679252),(1313,140752388284606),(1314,12953575478),(1315,9002880406064719110308),(1316,9076883578784056942758),(1317,9002857846829996638256),(1318,2250764014361342476316),(1319,3837386691973973729321),(1320,972895731106570441),(1321,105563586043968),(1322,123705863905296),(1324,135254829965502),(1325,1067415241476603984),(1326,106113677893648),(1327,27203708975691972105781252),(1329,4353872999243007352887),(1330,30224768984008543076139012),(1331,130856783634622),(1332,1153043564827517100),(1333,74357830281905344559374511),(1334,70126110225834137407889544),(1335,132507057529023),(1336,1837525279326265426),(1337,4132561614353581309996),(1338,292763115857453076),(1342,9002880406064719110292),(1343,135256105402590),(1344,1153056760712192222),(1345,132506051076286),(1346,131404324577447),(1348,118209782145156),(1350,4353900032388126400519),(1352,22542136057861),(1353,486445941273698340),(1354,1783478785061609504),(1355,35667149065323536439697440),(1356,77379443665451053078085712),(1358,9445602263833815474352),(1359,860252403705200678),(1360,9445818460808339390640),(1361,486445941273698372),(1362,57181383270436),(1364,33853944681723146380099628),(1365,17247895616),(1369,468429893161033796),(1370,224306882363470),(1371,27381211214),(1372,108312969494662),(1374,9076870067985376272585),(1375,1085494518957662409),(1376,56631627014151),(1379,328785314934104084),(1380,72846340826363998915141768),(1381,103908211408928),(1382,103915996053532),(1383,15369511086),(1384,140752388022444),(1385,132506050814133),(1386,1108018014384038060),(1387,132506654875825),(1388,9076883578782177681577),(1389,132504104681649),(1390,609136625549340423124380074134),(1391,981902929958609095),(1392,8523395679932774949014),(1393,126459138875433),(1394,9445840983204455760078),(1395,9445813956108596469966),(1396,8191327264457543311495),(1397,7564011834922329342097),(1399,292185285143143903719556767776),(1400,463906499438460975),(1401,4353895502396998729735),(1402,2089231806845254059076751080964100),(1403,896273505820680260),(1404,1040432681274720431),(1405,7674638256168252850309),(1406,74355948497810652570968233),(1407,120411020517574),(1408,722988418740655753939327975428),(1409,122608969900183),(1411,905307647540011140),(1412,65289410679069454651039877),(1413,17181843685),(1415,1067410293070250052),(1416,74357129233564152391721113),(1417,1080989266169634856),(1418,135255903707326),(1419,508960090515644448),(1420,65289927250955564112724121),(1421,4169450606599229276177),(1422,9002839870919159234708),(1423,9445602263833815384224),(1424,126457260343401),(1425,604184865318294815096062640276),(1426,30225949719762040749342724),(1427,10134208599),(1428,9445633785727839412278),(1429,86321931657350),(1430,9003074085041173471396),(1431,99516339626118),(1432,19608202258776616674080447321509773316),(1433,4132561614353581309989),(1434,1842020078028251140),(1435,77380255335743431747502253),(1436,1035925232349929606),(1437,77380144848956865694474416),(1438,4169459613797343305745),(1439,77380144799411771564171424),(1440,34088551882774),(1441,1974501),(1442,1085491220153893009),(1443,8449455562006065258644),(1444,140753663484126),(1445,8781695141208057897161),(1446,1153054010859184318),(1447,35737685082141),(1448,35737819324445),(1449,129757473153181),(1450,77380144655275689680019609),(1451,16577470652),(1452,8449478083853298245780),(1453,15369511085),(1454,30225949715258441121996806),(1455,9076770979996205965462),(1456,292768063391268881),(1457,9445746397715199697053),(1458,9076798002144061571207),(1459,73753035317191153793925252),(1460,70124818773587398310961287),(1461,508960090515251217),(1462,4501537032622733451317),(1463,8560329707622726180999),(1464,1013431976446140569),(1465,184665178586120209),(1466,1153045214162247840),(1467,77380144857966262831538351),(1468,9003056070092773687460),(1469,123709756727450),(1470,123709756686490),(1471,9076798003793396162695),(1473,1040449724912705683),(1474,132506520559773),(1475,609136020754362200886062203080),(1476,1108005919353659542),(1477,9076798003793396162710),(1478,508960088569397265),(1479,72846340934460285912645768),(1480,65289410679057909309161607),(1482,132506520920252),(1483,7932955736241568268438),(1484,9445602264932790042781),(1485,8523224525002509721750),(1486,140753327612091),(1487,98410317651988),(1488,8449437548707872800916),(1489,454893802491289620),(1490,65289410679062857581273238),(1491,30240126869509),(1493,1031424932129874068),(1494,19608202186965514929376544240745627652),(1495,8449455565305607004329),(1496,8523251547150365376678),(1497,5839044630),(1498,1071984270166999238),(1501,132506655170758),(1502,887308094182588581),(1504,79171347292193),(1505,83569393803297),(1506,134156257706141),(1507,224853684822022),(1508,123709689569481),(1509,131956831232073),(1510,140753864482990),(1511,554661821920322225003855773841),(1512,2545920927288229289990),(1513,1013428126947401881),(1514,391858251249369095),(1515,12027736547755672788998),(1516,35666927609808063224561714),(1517,55617340012327121138876448),(1518,292749920375586836),(1519,70124745022643199228035236),(1520,1085494519158989001),(1521,9002961468658854166676),(1522,1044961022799421613),(1523,140753663484094),(1525,9002520071909268791313),(1526,130305551278212),(1527,4990047236500344315685013342699654),(1528,6752269527285920596103),(1529,4353882009188624941076),(1530,74357498236005667703144583),(1531,9076653871010986516646),(1532,17180762173),(1533,131957302001805),(1534,554661821809682296806736838804),(1535,1108018012437856445),(1536,65289410611503914898604180),(1537,114905475432480),(1538,15973490871),(1539,436884902009765913),(1540,34088551882790),(1542,132504910045341),(1543,617050328923709508),(1544,16175128766),(1545,59380540940324),(1547,72544293960492768682025108),(1548,77380107919415727638159508),(1549,3800484172986658922532),(1550,454892702778163205),(1551,135255903969502),(1552,140751247286460),(1553,3579037688354614714374),(1554,531458295094239270),(1557,1099002567986700466),(1558,15839273117),(1559,54429382639636),(1560,70124486763719268796407943),(1561,1080994217999343788),(1562,98966516703367),(1563,432397797070323788),(1564,4169432590551519699012),(1565,999919528229519510),(1569,310765968152494085),(1570,14315123789751604518916),(1571,65289927187903518518485139),(1572,14362787959),(1573,1080973868241920017),(1574,9039945028248259469462),(1575,110016382124033657992216644),(1576,26296165952668867930267652),(1577,1013428127752831126),(1578,508963937866604583),(1580,1040437629077045417),(1582,64987179224159200287596694),(1583,999917878961823879),(1584,999917878961578119),(1585,30830486416546749686530052),(1586,140753864794285),(1588,30829305680793252013326340),(1589,1035953270835454006),(1590,21761550277852453192908804),(1591,21762140573662811898560516),(1592,65288783422203759506407569),(1593,4169459613798484222000),(1596,999917878961954963),(1597,9445818460808205172912),(1598,454892702778335252),(1599,71939646596761015184359593),(1600,9076622342514455814294),(1601,7933050317332106633369),(1602,247606143699950350403966746630),(1604,9002857885317668872356),(1605,64987179116064012466552977),(1608,7010591510957923836054),(1609,1108016365116514476),(1610,391847256133115929),(1612,9076870068535266394247),(1613,30830929165428868883472390),(1614,74356870835014338048475289),(1615,3837386668332997222408),(1617,463904850171043881),(1618,7969822190145161552008),(1619,29138736037896),(1620,4353823444801282973703),(1621,130857387434174),(1622,65289927187904618030112904),(1623,65287787225962336325009542),(1624,896278455032348745),(1625,609133602681357522099328303254),(1626,9076653869361651949734),(1628,60755311598650549368701076),(1629,10773132750418941878293),(1630,468429893160902701),(1631,9076901570639759335590),(1632,70125630574459423940616337),(1633,31131795439656287464644612),(1634,3837386693623442481193),(1636,9076622340864583655447),(1637,436884902143983641),(1638,7932955736791659626649),(1639,3837251556495415607321),(1640,201764276387884),(1641,1035941177416278183),(1642,279808000370424894123485380652),(1643,37387422310425),(1644,14647043587536429703177),(1645,247715573369307155),(1646,454903698565799961),(1647,25993897608793307228454916),(1653,143617668984422448746939432964),(1654,508942496182009897),(1655,531476438915145753),(1656,9076653868811761819798),(1657,51682885427225),(1658,4169459613797343174701),(1659,508967238012370989),(1660,13221158932),(1661,2292135137996567806707508437196844),(1662,1270064577169817627),(1663,3726535066004918345748),(1664,30829748429675369062522886),(1666,56631627538439),(1667,554661821809682296807005298838),(1670,4353900032388126728239),(1672,35665710034617308832768041),(1673,64987179156600257604927636),(1674,860279345967980597),(1675,1787958190533656582),(1676,90713400713236),(1683,16376406077),(1684,508963938873499696),(1685,508942496181723153),(1687,135255031529662),(1689,1012670619247540833861540921348),(1692,132506252124317),(1696,432395047485931548),(1701,16175128639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2074350,get4 s2074350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2074350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2de36688a315a1 0x150c03088111012 0x1c403820b0036 0x303c0a042118416) (w 0xe6c347823c8433 0x99628f8572847b 0xe1c40a869f13f9 0xeec34786cd116e)) (q (w 0xc3403088110612 0x150c04e82110a56 0x1c403820b0036 0xabc4cb40078416) (w 0xec436a83e307be 0x1860d0801b8676 0x2f5204ec0071009 0x11fc21b421185a2))) (q (q (w 0x8445e342a18906 0x2143018b8e860f 0xc363488b228617 0x1f62187c4d10fdd) (w 0xadc43e43579472 0x8221aec3df07ca 0x8d411689fb00e2 0x17fc43e81c70c32)) (q (w 0xb0c3698347106a 0x201a1bdc3b30762 0x227c468437d8682 0x21f445e83e2871b) (w 0xd741c9838307d3 0x1b3c1c6440b8d9e 0x694205438d871e 0xd1c45c840a881b)))) (q (q (q (w 0xf7c1d588bc8827 0x22f450743e587ca 0xf961f2838313e2 0x1df2219c5af14c5) (w 0x27f221dc68f13d6 0x3062229c68305be 0x19dc3468c1f0cb2 0x11562ba86b30d6a)) (q (w 0x19640988b9b0c8d 0x15d42b986b5091e 0x20ac06b87de8263 0xd9c08d832a88cb) (w 0x1a8c648824505c6 0xc1e27083068237 0x252c03f86031591 0x1402236c3e70f8e))) (q (q (w 0x2cd409486ef0076 0x1a54270818d0192 0x72c300830c88ef 0xce419b83da861b) (w 0x120c37087d88963 0x17d45bc44b389c2 0x14be28f8c0089a3 0xbc46428249078d)) (q (w 0xe942d881ec8a8b 0x13e627c83170632 0x15fe1b583710e7d 0x16b63f380d71065) (w 0x307c36286411799 0x47a2d7c6cd0d3e 0xd0c28084f90746 0x37c62880050166))))) (q (q (q (q (w 0x2ce1cd8b46800b 0x164a06fc51f0615 0x1a8c14e411f8afa 0x20e214ec95f123e) (w 0x1f72185c7ed01ae 0x13e64a187d701b6 0x18a22d8c0d70fd1 0x5e435b808f0122)) (q (w 0x1b340cd82648c23 0x1b1a132c823103e 0x2f3454c46318c56 0x1abc1cf849d0c16) (w 0x194636688b70aea 0x205a336c9030fdd 0x65c3e14215842a 0xe2422a46ff8fde))) (q (q (w 0x99613287f088ab 0x3540948ca914bd 0x1a5441d87e101fe 0x11de06a84768e03) (w 0x14ac45087010fb2 0x151c55b853b0ac2 0x1f0c5f588168e03 0x1a3c1cd81971462)) (q (w 0x1c2644e87ef0e0b 0x1c3e11e8b471009 0x1fbc06387090736 0x1c0629e80070e02) (w 0xc52384c35b0fc1 0xe8c31a83c90866 0x182c3a0864d05ae 0x289435b829b0546)))) (q (q (q (w 0x1f7c3eb83c50736 0x1a3c450870906b6 0x15842af853d09c2 0x1d143d78ab70d2a) (w 0xb5e29d852b0a8e 0xe6c07487050e1d 0x1c0416b889d0fde 0x1df216bc53d000e)) (q (w 0xa7634782dd053a 0x23f400781f90655 0x24c449b8c890386 0x1a3c35182dd0736) (w 0xf141ad87d6878b 0x150c1ed829d018e 0xb5c35584b10a7a 0x1384370429d8a7a))) (q (q (w 0x324699863485af 0x13d43cc826f01aa 0x1e343c9864d043a 0x35042a4846308ce) (w 0x1ac16b860b0906 0xe6c47382eb0d6e 0x14ac34a84e102be 0x30da035c68f053a)) (q (w 0x1ac3f7853f0966 0x1ae14e852b1012 0x9943f780b30479 0x31c0028013087a) (w 0x1c0c398889d09ea 0x119c3c5878d0f1e 0x138461b854908c6 0x14ac2a180070d2a)))))) (q (q (q (q (q (w 0xa743368809023a 0x2ff4411400580d6 0x15449e880c8167 0x8f61a2897b0282) (w 0x13dc07480b3013a 0x2ecc07a866d000e 0xa7400287ef0906 0x22a002c80900d6)) (q (w 0x16ec409831109fa 0x1a7c2808815112e 0x1b3445b838713fa 0x69452a880b0d1e) (w 0x22e34a84e102f6 0x140407a823d1009 0x1c27086950906 0x117c3408b7c8167))) (q (q (w 0x11c41c3815913fa 0x1b3435786b30aea 0xeec05980e30d1e 0x121c408808b113a) (w 0x14fc61b847b0906 0x150c404800502be 0x16035829d0a56 0x1ae34881cb09a1)) (q (w 0x139a045c29d1021 0x23f457e40b392a6 0x23f44ad88d4847b 0x7e439a4265876e) (w 0x21428f8146853b 0x150c05b808a85af 0xfa2002c807000a 0x1b541ae83810722)))) (q (q (q (w 0x2de28f89f28117 0x4c4175c6cd08a9 0x2f3433e8c1f0712 0x1a8c36686c5076e) (w 0x43c4704131867e 0xd0c67e82a88623 0xbd427a801f0dca 0x138410882d1060e)) (q (w 0xd5a1c0c7170d2a 0xd6c3ec439185d2 0x2fca1adc0050722 0x48634a812101fe) (w 0x202a1adc35b1021 0xf3c40543e99172 0x8521f4c8ad07d2 0xea2219c0211a0a))) (q (q (w 0xf34329835304f2 0x10cc1d4c2ab09fa 0x231a22ac1970f86 0x190433e864d0712) (w 0x1a8c364832b0c56 0xf241238cfa8967 0x139e1d088fd0796 0x2032259c1fb0966)) (q (w 0x140421b80f51972 0xcfc2598815081e 0xfa422a88050866 0x15842af800709c2) (w 0x2f1c40484f30eb6 0x14ec3bb8381018e 0x14ac34a8547156e 0x150c002835b0a7a))))) (q (q (q (q (w 0x2f62340c53d0fde 0x1b9416a82f306d6 0x1aae27a83f10afa 0x14ec3bb83811011) (w 0x14ac29e8547156e 0x104c3fb4701800a 0x8435582148e07 0x11543e183a90043)) (q (w 0x15842af84e1032e 0x1c041f486810eb6 0x2adc29d87770702 0x1429e86950a8e) (w 0x1c2a1835b0a56 0x3c008892288ab 0x1aac07a810b1376 0x12cc3e18815179e))) (q (q (w 0x1a0427a80210752 0x11545f8833f09c2 0x1ddc1c083e9100a 0x1d6c29580050a76) (w 0x157c2b08547156e 0x13dc34a80070a7a 0x462a1835b0e02 0x20545e7840f12f9)) (q (w 0x10cc1d484b30f86 0x201419f84550022 0x15842af84e109ee 0xe0438083e90eb6) (w 0x151c55b853b0eee 0x14ac002853d0d2a 0x46003854306b6 0xd418884e70041)))) (q (q (q (w 0x39c402833f001e 0x1584270801101c2 0x1c38083e90d02 0x2adc29d87770702) (w 0x14f429586950a8e 0x1fbc002854306b6 0x13d2008c8110a7a 0x15242338793178e)) (q (w 0x1e12010c52b186e 0x844d987890702 0xd627082110a56 0xde2188c01b1015) (w 0x654169809f0496 0xbd417b87510e3e 0x7c00c87890256 0x11fc24489b3002e))) (q (q (w 0x2bc000802109ea 0x1434a84e101ae 0x9ea00cc0110aba 0xdc439586e903de) (w 0xb4c2da83c3077e 0x120c24484870f02 0x4ac17a8c2f05ee 0x7c0008d410a82)) (q (w 0x640578467002e 0x13843ec80d709ea 0x1429580070d2a 0x1f8200cc0110aba) (w 0x863eb87df00c2 0x224030c29912fd 0x5440b582510f6a 0x7c37286fd0e2a))))))) (q (q (q (q (q (q (w 0xdcc0bf850305ee 0x140407e80f9053e 0x1f6427a8c370906 0x14ac2a1869509c2) (w 0x1406d80110aba 0x20ea00cc0190a7e 0x22640d87f50116 0x27e3f889cb1039)) (q (w 0x22404f83110fdd 0x22b42ae80898cda 0x6940cd87f6813f 0x22d45d28848815f) (w 0x64003809e82a3 0x1574336409f8022 0x1e843b9864c832b 0x8743c384870546))) (q (q (w 0x2ca41f585411a82 0x7be41e852b08ce 0x102417581631089 0x7bc27a8437018e) (w 0x15d428f849d107a 0x150c27086cd0ae6 0x6404f81950aba 0x4c4402409f8022)) (q (w 0x6542a18007013e 0x27e3f780110032 0x313429a810b02b1 0x12dc261864708be) (w 0x22d4424856f099e 0x4c633d81a50aba 0x1a34098842d1275 0x1b141db83b5179a)))) (q (q (q (w 0x20ec36686a30d82 0x150c00384e1103a 0x27c00280db02be 0x4c600c8011034a) (w 0x16d41d084fd0429 0x1b3424184870d8a 0x202461b8a550d46 0x19c40bd855d0a86)) (q (w 0x14ac34a8131169e 0x14fc00280190022 0x102c41d4131813e 0x206c0f8881c832b) (w 0x2f34346893a83df 0x1b142b983b70a3e 0x65435186cd03e2 0x1c27088ad03de))) (q (q (w 0x36c00c80110a86 0x856098809f000a 0x2ca44a5868d0ca1 0xeec36685730a3e) (w 0x3d45cd8814843b 0x120c24385010b6a 0x27410e833f186e 0x26845a782cf0ce2)) (q (w 0x57c29f8131042a 0x1a542708019013e 0x14174852b0a86 0x22a00cc0110aba) (w 0x157401a408b868e 0x4600280190022 0x1c8433a8589037d 0xaa437786df0f2a))))) (q (q (q (q (w 0x7c1b7816106ee 0x36c46282f309ea 0x6410882d10022 0x1c34a84e1000a) (w 0x72c64440058a56 0x15f40f540118d22 0xbf40e586108033 0x20ea01ac68f0736)) (q (w 0x1fda04fc4b10682 0xf6c450883b078a 0x316432341318a7a 0x125c33e82af0586) (w 0xe5458a889907ba 0x1fcc35183b10d9e 0x4c40a6882b105a 0x20b2098c53d07b6))) (q (q (w 0x4c404f882b0676 0xf143eb409f87b6 0x310c27a41318fbe 0x5362708477166a) (w 0x1f743ef84b10261 0x11f455b413187b6 0x5360c6814d0aca 0x27c4df84fb0262)) (q (w 0x1434a84e10a7a 0xabc15b811a813f 0xe5408dc3b107ba 0x1f7c3f087d70d9e) (w 0x1dc45eb85648263 0x4ac00b8b351662 0x58607e876f02f6 0x3e4270869509f6)))) (q (q (q (w 0x7ac205880a83d7 0x4c406b89bf09ea 0x14dc1ed84e109ee 0x1404f853b0a7a) (w 0x22bc07c81608263 0x586270869509f6 0x8a41138a6d1831 0x22641f0868d0586)) (q (w 0x1fd441e83950d9e 0x21420f5ca450676 0x22a42fd83f11662 0x1f2210ac84909c2) (w 0x154041812b0316 0x7ac42482150896 0xf9c0c8840102c2 0x3f407c84f509f6))) (q (q (w 0x4c445789bf01ae 0x138429b853d0a76 0xf6c00280070d2a 0x27c2ae84f70a46) (w 0x58606e84b48263 0x326c22286ab1155 0x23d41f3842f0fc6 0x127423e8ab7178e)) (q (w 0x13dc2918565152a 0x1a5427d84010aba 0x7ae29d853709c2 0x5f634a83eb02f9) (w 0xfc1ed8bc303d5 0x26fc270869509f6 0x534002809f0262 0x138409889bf09f6)))))) (q (q (q (q (q (w 0x1f6204fc0050d2a 0x1404f813199e6 0x53624a86c0813f 0x32420f5c42b0926) (w 0x18743ae421591fa 0x159425787c8843b 0x19d2113c17b032e 0x92e37785891236)) (q (w 0x1efc27a801f0f8a 0x5f46114251918a 0x14f4209417d8806 0x1aba13dc09f013a) (w 0x13840be42998c36 0x946168825082fb 0x92a13dc27b1015 0x13d417a82f3183a))) (q (q (w 0x876365821c8497 0x201c2ae87051a0d 0x26fc07a880509ee 0x1c04f827b000a) (w 0x24aa14fc53d0fde 0x194c14d83c103da 0xbae0c789408553 0x11b4224818f1805)) (q (w 0xc46301808507ce 0x13ec1adc03f02c1 0xc421b7c4e10d2a 0x20f442386cb1616) (w 0x85410e88168623 0xdbc27a8311067e 0x13ec20080f5023a 0x3042188c4e10d2a)))) (q (q (q (w 0x20541bbc9c51a2a 0x1fc0a14379902e 0x63c1bc85210f96 0x2adc54a887502f6) (w 0x31c06e8bc70dca 0x13dc188810104a2 0x5f420080f50aba 0x1a5427d89bf007e)) (q (w 0x1413d829f09c2 0x210a188c09d013e 0x112464d86010d56 0x159454a849d08fa) (w 0xf9c34a84fb0802 0x4121bcc4e109ea 0x121464d87770d56 0x158c5e883c30ca6))) (q (q (w 0x13d429d8537007e 0x65c4b98214820b 0xcfc22486010fa2 0xf9c200808506f2) (w 0x326c355849d09ea 0x13ec2b2847d152a 0x31c21bcc4e10d2a 0x20f429087cb067e)) (q (w 0x13dc1b7810506f2 0x14ec29b80f50aba 0x13ec4df803f02fa 0x27c08e829f09c2) (w 0x1a5418882eb013a 0xaa2175c00504f6 0x2a543968875090a 0x1b943718ab7094e))))) (q (q (q (q (w 0x40412880dd178e 0x14dc003831105d6 0x13ec4df803f02fa 0x9ec14f84e10d2a) (w 0x97435a42eb800a 0x180c15d861d046a 0x1aac3ff43118d96 0x11f42248c9b0c02)) (q (w 0x4142b28a95093a 0x8541f383111006 0xdbc3fa88ed09ea 0x14dc20080f5000e) (w 0xbac3fc80850a76 0x26fc01f817d0a7a 0xa7c270869509f6 0x27c08e800504f6))) (q (q (w 0xaa4401409f813a 0x11f4242880106ee 0x2adc54a872d10ea 0x3745e386e50dc6) (w 0x1fe404f810104a2 0x14f414f817d05d6 0x26fc27d8401007e 0x1c34a84e104f6)) (q (w 0x26243ef409f800a 0x20244518214820b 0x20441ed89bf01ea 0x5f6403809f000a) (w 0x5f440384b11011 0xa720bec0050262 0xa44474425185ba 0x27745e6833084f7)))) (q (q (q (w 0x1a8c34786cd01ea 0xa76003881b137e 0xa7e26786030cc9 0xa74366843b1011) (w 0x23ac002809f1022 0x13ea154c00702fa 0xa0402982eb8802 0x3c03881f50456)) (q (w 0x1a3c45b82fb123e 0x3d415480e301d6 0x1384475829d137e 0x5f440880070d2a) (w 0xb6a0fac005013e 0x14fc29c84030ede 0x138416b87ef101a 0xa7636688e7068a))) (q (q (w 0x1fbc40685390321 0x1b3447380df0553 0x180461940df87ce 0x21428f844b088e) (w 0x13d41f380df0552 0x1abc473829d018e 0x201434786cd1146 0x40408184fb0802)) (q (w 0x20440fa89bf01ea 0x5f4003869509c2 0xb6a06fc005013e 0x14e427084030322) (w 0x37e06f88068207 0x20420bec01f0f89 0x92c0be4191813e 0xbc20bec4f505ea)))))))) (q (q (q (q (q (q (q (w 0x2cf20dcc3710372 0x36c01041f5895a 0x291446f402181ae 0x202a14ec0f51016) (w 0x6a154c8090676 0x202c40487ef061e 0x40c167817c8037 0xfc34a80f9053a)) (q (w 0xe4c08d429d89c2 0x85414e87e10daa 0x3d401084f71012 0x26fc04f801b0552) (w 0x37c0c883db000a 0x1434a84e109f6 0x58200dc0050262 0x1a5427d803f01ae))) (q (q (w 0x37c00289bf09c2 0x58634688b68043 0x1bd439f806100d9 0x2d7437186eb0246) (w 0xb4c17b812b003e 0x2d3c1b9810302fe 0x7ec2db881480c3 0x27bc199862b03b6)) (q (w 0x19c416786a311fa 0xa6c317864e8207 0xfc463186eb0e7e 0x91c40b88130df6) (w 0xb4c081861d0c46 0x40e30584f502fa 0xfac40a87b91025 0x1fbc3ae81030812)))) (q (q (q (w 0x100407a83db0d9a 0x13d434a84fb007e 0x20244df80f909c2 0x64400d80210fb2) (w 0x3e4030800501be 0x8427a84670fb2 0x1a5427d803f000e 0x37c00d89bf09c2)) (q (w 0x6e0028131000a 0x1c0c057808b1015 0x37c00380db100a 0xf8a010c01b0322) (w 0x18636a83b1056e 0xf3a044c8ad0111 0x22b440e881b034a 0x15a432386c08117))) (q (q (w 0x112c22385fb096e 0x8fc35180b712d6 0x2be28f8085042a 0x25dc2d385fb04ad) (w 0xb5c61a80af03d6 0x22b427084f7010a 0x20ec35181a3000e 0x1a3463240af834a)) (q (w 0x85405780b79276 0x69441d8295164e 0x1c04588ad09c2 0xa5421680b6815f) (w 0x3d410a806102a2 0x22c0578195137e 0x1384456808902be 0x92c5324061800e))))) (q (q (q (q (w 0xbcc27a801f049e 0x8444df8101118a 0x1384010806105a2 0x27c00280070d2a) (w 0x6c0c880df05d2 0x17140fb83888043 0x1a342fa8581116e 0x4741ad40618d3e)) (q (w 0x30641b28c108113 0x22e1c4824502e6 0x7b439f83a31255 0x1ad430e8c18815f) (w 0x2bc13483890116 0x205403088130372 0x203420486cd05a2 0x1b8c39686eb0802))) (q (q (w 0x14bc066803f01ba 0x31c07a8007100a 0x1a5427d80890cda 0x844df819109c2) (w 0x27c06f80db000a 0x37c06d87ef0036 0x19b41b98bd08113 0x138427a803f023a)) (q (w 0x52419f88088117 0x3d440680850a3e 0x204c1b48160815f 0x47405783eb17a2) (w 0x27427084f5007e 0x26fc34a84fb0116 0x27c0c8801b000a 0x37c01084e10112)))) (q (q (q (w 0x7c1b88a648037 0x2314179824b0117 0x13d400d82d10202 0x26fc27d803f0112) (w 0x1a5427080df0042 0x194a002c005000e 0xb745cd40078c5e 0xe9414d83ca8037)) (q (w 0xfe13881ec8043 0xd40e188c10129 0x21e434782fd02f2 0x22648f894c806b) (w 0x25606480d50ddd 0x195204ecad91799 0x764116409f84a6 0x1b645aa40af804a))) (q (q (w 0x2de424885d0ff2 0x171206fc24f037d 0x96447e410397de 0x1a8c098c32b0456) (w 0x1ff406887e682a3 0x130c1fb844682c3 0x1fbc06887d882fb 0x6560e389688323)) (q (w 0x167a0f5c6390b85 0x26b20f6c6150bfe 0x25a4122424b8736 0xa7636686c284af) (w 0x247c5d789c304ad 0x95e118823504fa 0xaa60e580850c02 0xb5e03d8071001d)))))) (q (q (q (q (q (w 0xbf41c3838f13f9 0x167a16dc3030d06 0xbee17e89c70d5a 0x318a12bc1cb04ad) (w 0xbc5f640418082 0x16da187c5a30b3e 0x20b20f3c62f03ce 0x3a188c7f3072a)) (q (w 0x31a21adc9a7194a 0xa2c1c4436f98aa 0xb5e16b825686ef 0xde631f869f183d) (w 0xe0631e82b31399 0xea65ac89c3061d 0x286a1e2c059024d 0x19fc2d143cf803e))) (q (q (w 0x120c02043db8cee 0x1384280887b0632 0xfa614886528083 0x199a201c58909e9) (w 0x265c1ae4409898a 0xabc1f1435d8332 0xd760cc835d0766 0x194a207c1e91239)) (q (w 0x7c27a4413895e 0x2dba215c2f50f8a 0x1c44390442f8c02 0xdac0df8537029e) (w 0xc08080bb06e2 0xb4421582f305ea 0x6fa05dc4e10a7a 0x40617982f506e2)))) (q (q (q (w 0x25820a7c7230de9 0x22e06b82f30116 0x10ce1d183a51239 0x8ea21dc2ab1635) (w 0xe2445b423b8746 0x1156264845e888b 0x11a2236c01505ed 0xcec08d4469849e)) (q (w 0x11de2528d408237 0x12262d6844509f1 0x1b12252cb5b10f9 0x2dca253c6c3092e) (w 0x2fe43c844b18316 0xa2432344b385ee 0x130e1ff8448896b 0x139e608861d11f9))) (q (q (w 0xe841ef817b110d 0xb441798c9506d2 0x9740ea43df81ae 0x304453786b083ab) (w 0xff41c98c208a03 0x16742cf8031177a 0x160434686150be2 0x3044537865e8a3f)) (q (w 0xff2291cad70c6e 0x157e0e985499842 0x21f46558641159d 0x17743f4856196b6) (w 0x172c3f585230fda 0x27445894569800a 0x169e45e82328b13 0x16222dbc5cb0a45))))) (q (q (q (q (w 0x32aa308c5b70142 0x12944f8862f8c82 0x162630885b70b12 0x1ffa308c53d1005) (w 0x18442ee86518a7a 0x21ac2ee88668ccf 0xd7420581a50cce 0x10344354667868e)) (q (w 0x2843334681868e 0x170a333c5cb0a46 0x160434f86ab8c82 0x253c012822d03b2) (w 0xe4c1c189f1117a 0x172c2c483470cce 0x2b6c46b402585d2 0x1854464838313e2))) (q (q (w 0x172c57185eb10e2 0x69429e886883b3 0xd1c1ae840b1002 0x15a401281d9104e) (w 0x7644134025800a 0x28021aec58903b3 0x172c29188a10142 0xe34504886c8817)) (q (w 0xd1c42d88370552 0x20bc04282328ad3 0xe0c1c788bd129e 0xd1c2b4840b0726) (w 0x172c01287d906ba 0xe3c2af4025800a 0x185428f859f0b3a 0x20a4412868d0b02)))) (q (q (q (w 0x1672205c5cb1642 0x7b430a81cd0a92 0x281a0f6c68d0b02 0x21b228fc5b70142) (w 0x178c28f8bcb1192 0x2da4213451f885a 0x31fc30a848b0fd2 0x27c431c86650cbe)) (q (w 0xe0c1c9894f0586 0x200c29e86808a93 0xe5427b85490fda 0xb0c46c89f08a93) (w 0x147c2a48bcb10da 0x17bc2f485e30816 0x142e58025085a 0xfe40e684d0804b))) (q (q (w 0x9636780248a3f 0x1fa22a4c2830c8d 0x20922afc7ed1192 0x34622b4c8291192) (w 0xdec421823501b6 0x1ffc44f83b1010a 0x24441ee88c910b2 0x15a440b83470586)) (q (w 0x2aac00285cb0abe 0x142ed85d50b9e 0x22fc3eb437b804a 0x169c144865e8abf) (w 0x2144f886150b13 0x200c05b87ff117a 0x2de1ca83830fe2 0xa7c32f861510cd))))))) (q (q (q (q (q (q (w 0xa7e04285a70512 0x157c2d3c2d112f1 0xdec1ca8369115e 0x157e01280050bb6) (w 0x1fa44f888bd11b1 0x199e1c187db0fda 0x215a340c8d91049 0x1a0429e829f081a)) (q (w 0x173c2ed85cb15b6 0xe0c4f88817000a 0x199c05b80050baa 0x176c2e5837b0abe) (w 0x9400285cf0baa 0x27c445e8588816f 0x1c3441c8893010a 0x2dc41787dd1032))) (q (q (w 0x172c1bd838f0706 0x142e785d50bb6 0x142ea8aab004a 0x176400240b7804a) (w 0x148a012c025016e 0x21f431740b78bee 0x23ea14fc9f10726 0x210a1bdc3e5147e)) (q (w 0xd721f2c8471192 0x1036002820b0bb6 0x157e47a8c431649 0x15a42db85cf03b1) (w 0x15a6291883683b3 0x2de41e80b71089 0x2dc19d8a4507b9 0x1434a85cf19de)))) (q (q (q (w 0x33bc1f245898586 0x47427b85890236 0x76600281d90d2a 0x20a408d8cef108d) (w 0x1a5408e84f703b2 0x254406f887e83b3 0x46c0508a0281bf 0x13dc1ae8cf30b13)) (q (w 0x7642ea8649023a 0x23d20ecc40d000a 0xf7a2c5c8c50b16 0x20640f781f1069a) (w 0x7642a1840d023a 0x35c09041d9804a 0x7be012840d100e 0x2da1a6c11b1405))) (q (q (w 0x173c0f7834d0236 0x1408e84f70b0a 0x1b121a6c1d9004a 0xf7e64a83a116ae) (w 0x16221f2c11b07c9 0xd340f783e50c92 0x94002811d09ee 0x2ba0ecc8a103b2)) (q (w 0x210c057c33b03e6 0xd3643f883483df 0xdee19d83af06f5 0x16142e585691401) (w 0x2dc50143e58b9e 0x22f405783e510fe 0x172c2c285cf06ba 0xe0441c40af800a))))) (q (q (q (q (w 0x14f441b88330baa 0x206441787f3053e 0x2bc002834d10fe 0xe0c1c7839513e2) (w 0x20a205bc3690726 0x206c2ea89ef0c7a 0xa7c43b434d86ba 0x22f40f788d906f6)) (q (w 0x27c405780b7069a 0xda420680050b96 0xe544a183830726 0x2be01281d9071e) (w 0x2de43785d510d9 0x27c2057c6cf015d 0x7660f6865f0c72 0x20e441b88930586))) (q (q (w 0x7620f6c5cb1416 0xb0c42188450c2a 0xd040e583a883b3 0x33bc2a183de83df) (w 0x102c2ec81ed0d2a 0x17a455585e30bde 0x94057842d000a 0x172c08d81d8869b)) (q (w 0x47427b834d0b12 0x178c20585d9004a 0x10b42f485ef1556 0x211a08dc005015e) (w 0x27c443f837b03b2 0x35c08d83690726 0x17642e5802503da 0x17bc55585e30816)))) (q (q (q (w 0x14057842d0bd2 0x7bc1c6886e804b 0x94347838f0682 0x178c2e58aab0816) (w 0x10b400285ef0bd2 0x162c0024025815e 0x96012880a815f 0x1a7c122894f0d55)) (q (w 0x7661fa89248237 0xb9c34584ed08be 0x10bc20c811b001e 0x55c29a41ed8d3e) (w 0x18f44f741ef8cf6 0x2a4a173c389073a 0x17c459643418ba6 0x27bc3208388869b))) (q (q (w 0x191c361435d873a 0xe0631086ae86f7 0xdea1c1c3890d65 0x189c35a437b894e) (w 0x15fa1c6c389048a 0x19044cf43a98536 0xf963168cd487bf 0xfd4263809108f1)) (q (w 0x39c4b243f58c42 0x1036298815c8817 0xd9c062853309dd 0x86a062c2e3125e) (w 0x14644c6405b80b6 0x15a62ab8c3a8a63 0x275a2c4c6a51579 0xcdc00d458b85ba)))))) (q (q (q (q (q (w 0x16de19f8c308037 0xd0a317c6cd0ead 0x1a9c53543438d3a 0xe0634683808ccf) (w 0x327a340c24d1551 0x1a8c64946ab8bb6 0x179e2f38cc48dfb 0x32ca380c6a515b9)) (q (w 0x1a6c0ef47038d52 0xaa61a282a883bf 0x148a0f3c69b03cd 0x1b2c17345238da6) (w 0xe0e346838285cf 0x992229c2dd08a5 0x1a746544265866e 0xd61cd80348e0b))) (q (q (w 0x34ca384c1b51835 0x89c48046998d32 0x1c3634d8bac844f 0x1c3e347839b119d) (w 0x102113c199044d 0xfac27a40418d3a 0x14f447387f88d3b 0x1c4e49184f48e23)) (q (w 0x62438ac0630255 0x1c662eb82168e2f 0x46a38dccd10c69 0x6343eb471d85be) (w 0x2c0c37e471f830e 0x19042f983330b92 0x31412283df0402 0x1c8e47e86a30b02)))) (q (q (q (w 0xe7c1bd83610771 0xfe403a800e873f 0xc36186888504ae 0x1cb63f580d11001) (w 0xc12398c2e30e45 0x90c08d471d8e3a 0x1cd63d9881e8e67 0x2b8c41285cf104d)) (q (w 0xf7c48f87228e73 0x16045f282dd0d1e 0x3e607c855e8e47 0x157e40b85eb1009) (w 0x1d0e2f185ef1049 0x10fe21f846f07f9 0x1ada398c7310489 0x1a341c487310c46))) (q (q (w 0x255417b473187be 0x172c06d837311ea 0xbac5da4747800a 0x157c00242eb8a86) (w 0x1d2633c8bcc8abf 0x10044e28bb5050a 0x172c34a84e109f6 0x18dc60887430e6a)) (q (w 0x1ce43658b490a86 0xcb239acb43000a 0x157a39cc67f0d0e 0xbac5a4455f8e6a) (w 0x172c27086cb0c6e 0x272175c695000a 0x2d242a184fb0802 0x19fc33c86cb1822))))) (q (q (q (q (w 0x1a542af84e105d6 0x142e78814813b 0x85619f821485d7 0x2d0c04e82eb1025) (w 0x151c3828c62813b 0x33cc07f86e10252 0x138406480d5031a 0x1fa42e787ea85d7)) (q (w 0x1a3c48f86b28a8f 0x178c2e7885a8cff 0x21642ec886c8e0b 0x177440b47058e0a) (w 0x2de50480b68e6b 0x27440987350009 0x1d0e33c86b28e6b 0x138405782110175))) (q (q (w 0x1a1c171811a815f 0x2ee0fd88fd1762 0x10433680f50a5d 0x1fba297c55d085a) (w 0x172c27b853d0e62 0x3e2398c735000a 0x1fac5f9818d01fa 0x3e647a869508ce)) (q (w 0x1fb4491818d1885 0x2f2c07c85d510ea 0x27400287310a6e 0x138423387350b0a) (w 0xd5c408802511ea 0xd5e04e881681fb 0x1cc61ab85d51029 0x175441b474b800a)))) (q (q (q (w 0x172c05d474f9072 0x172c2c08195000a 0x157c19f8735000a 0x2ee00280fd0e62) (w 0x3f643485d510d5 0x1a2c22f84ed001d 0x20f434f8419085e 0xbd442382cf0bd2)) (q (w 0x7340d6809d118a 0x1674310855f09a2 0x1a342c088f507ce 0x201c39a80050b96) (w 0x147c0f644ed8176 0x211c2f4883d03db 0x16040ca868d013a 0x142e587350abe))) (q (q (w 0x8e41b58c848e63 0x1d5e29b87948ea3 0xc1c3ba8b6d0ea2 0x33439882d10422) (w 0x16142af820b09c2 0x9434a80bb0e6a 0x20ba276c4ed0b52 0x1a3441c85e903da)) (q (w 0x157c2c08195013a 0x7b600285cb0e6a 0x7b60f684ed1021 0x2db2276c4e114e1) (w 0x1d4427687750eae 0x161405780cd060e 0x1a5427082d10422 0x2f2c3a7887701fa))))))))) (q (q (q (q (q (q (q (q (w 0x9400280bb03da 0x1cd404e855f0416 0x6b469382f6815f 0x2ee47a83e709a2) (w 0x150c057868d0b5d 0x157c3dc840109f6 0x1d2c34a84e10e6a 0x2bc05d855e81fb)) (q (w 0x122205dc7350d1a 0x90c22241ed8e66 0x2032183c7f50236 0x7b418382d10a5e) (w 0x33406e83570bd2 0x1a343a380bb018e 0x9407e80af0aba 0x157c2c081950b52))) (q (q (w 0x201c00285cb0e6a 0xfcc3b2823a8177 0x7c1b884670686 0x23d446287bf0856) (w 0x7b627082d10422 0x84642d852f0fd5 0x844183c5d5102d 0x31c06b80cd01ba)) (q (w 0x21dc1688b4f03da 0x1405d8bcb0e9e 0x1cd42c2809d0abe 0x2be01280fd015e) (w 0x1cd40578cf900d5 0x2f7c195406b8abe 0xf6c356867f03e6 0xcdc16e81cb0b42)))) (q (q (q (w 0x172c270896b0022 0x1405787350abe 0x48415487ec8177 0x2742af820b10ba) (w 0x3e207ec0af0e6a 0x1754434885b0552 0x2f2c05d887701fa 0x274002802500d6)) (q (w 0x157c39a80af0b0a 0x4141cd871c81f3 0x72c346883d0552 0x65405780c71756) (w 0x172c39a855f0b02 0x5540b041ed800a 0xbac2a1845f001e 0x10bc20c87d919e6))) (q (q (w 0x249c34685a90a3e 0x205c2f481ed0396 0x27405787350b02 0x3e400285cb0abe) (w 0xbac3f14161804a 0x7b42d4816110ae 0x9404e88170bd2 0x215a0b0c0f9000a)) (q (w 0xd1417d830d0e22 0x27440b85e902c2 0x142e580f9018e 0x2bc2af81cb0d1a) (w 0x1a6455b41618e6a 0x1fb443a80c901aa 0x7b6270886b10e2 0x175443482eb0fd5))))) (q (q (q (q (w 0x7b60028bcb03da 0x271c186807b16cd 0x21dc0f6834504ae 0x3e40638bab02c2) (w 0x27400285cb004a 0x1cd405781cb0d1a 0x253c5fa40258abe 0x1a0c16f82e1001e)) (q (w 0xe6c41e83050a3e 0x1a3442381050bd2 0x172c2c081950396 0x18207cc0c71756) (w 0x34437088030802 0x2bc07c84e10fda 0x142af809d0e6a 0xc141cd819080c3))) (q (q (w 0x3fc06a8041059e 0x72c34685a90192 0x1842f4809d01f2 0x157c39a80af018e) (w 0x1f64002802500d6 0x136c1a282d6804b 0x157c00285cb004a 0x1faa012c0af0e6a)) (q (w 0x175442d81210552 0x82c05d887701fa 0x2f2c2af8735015e 0x18604e8005004a) (w 0x16ac1cd89670631 0x3fc06886e11006 0x1a3427088710fda 0x31c5d588770396)))) (q (q (q (w 0x157c39a80af00c2 0x1a5404e8025000a 0xe6c4b3804080d7 0x1cb406480ff01aa) (w 0x1a3403585d50fd6 0x2eac43b8bcb0396 0x1cd40578061018e 0x27401280050abe)) (q (w 0x21742ea885a8083 0x2f2c02082a900c3 0x2742af8005004a 0x12ca012c0af0e6a) (w 0x6ec3da4041836a 0x129a035c12305ee 0xa7c44c409d8762 0x2ee1d08974815f))) (q (q (w 0xf2a07cc2010489 0x91207ec3c90752 0x33241e4410584fe 0x1642091c17f17ba) (w 0x2e7c09141618d02 0x15fc035412386e6 0xdb41ba873e80d7 0x23f41718332832b)) (q (w 0xda41e18a2483db 0xbdc12483cc8423 0xb9c479424986e2 0x11bc247845e84af) (w 0xaa61688a0c84ff 0x27216bc3691419 0xa7c280409d8d46 0xb440f1831885d7)))))) (q (q (q (q (q (w 0xe4c43e8bfe85f7 0x1865e58060861b 0xde21a1c5f50235 0x288431943578aaa) (w 0xc421b6c7a709ba 0x9641634311959a 0xde61018bb086eb 0xf341e482a30475)) (q (w 0xb3c07a88de8753 0xea4010819487b7 0x15fc1d441958e8a 0xdcc1e4442b8e8a) (w 0xe6411e891e885f 0x8f635182dd066e 0x119e3f585d50fd9 0x122642885cf109d))) (q (q (w 0x2142091c0cf0245 0x4aa259c8530baa 0x1774427446d88da 0x5fc21744db90a6) (w 0x13760cf8570885f 0x99a270c2d30ea1 0x109a276c08f073a 0x109e2e085c300a2)) (q (w 0x1ada27dccbd1499 0x1a9c65a450188e6 0x22ca28fc1fb066e 0x1464286452f8226) (w 0x1b4c5f3455f8aa6 0x1afc2e345718762 0xfac2c945918e02 0x16ae3668bcc8b43)))) (q (q (q (w 0x1432319c6dd16c5 0x137c28b467f8cf6 0x7760ee8cea8d03 0x15922f6c5ed18e5) (w 0x1441024699831e 0x2b9a36ec5c30b82 0x5b40ac46e18d9a 0x203a380c0c106c6)) (q (w 0x14c45734711804a 0x15bc267845d0e22 0x143c00684288e3b 0xd8e1b1870102b2) (w 0x2e1a398cb650851 0xd8e1b186b30cee 0x66c2748b7b1692 0x15bc2b981a309b2))) (q (q (w 0x1cce38e845b08ba 0x1cd606d83731435 0x21845a48aa310c5 0x1a3c357860b0ea6) (w 0x178c1f587351062 0x212c42a87fb10c2 0x68c26c87530e66 0x116c22e8b710336)) (q (w 0x1c7401285730ade 0x10a433382448347 0x2e2c2868b650232 0x1ad433b861d0cb6) (w 0x55c0b687430d66 0x15cc22e84e916f6 0x1f320b6c1550ade 0x20c406b88550e2a))))) (q (q (q (q (w 0x239c0b680250fca 0x1c742b9817b034e 0x5b62b784d50346 0xd8c3528af70a19) (w 0x13a45bd85e307d6 0x11743f187e50fd2 0x1c74012856f093a 0x15cc0b681a10ea6)) (q (w 0xc8c2e141a78346 0x197432d865907ba 0x5643a186b50756 0x2d9406087010232) (w 0x2dec1b186a51716 0x6842b7845d09d2 0x178c51443ab8ae6 0x1f34430885500c6))) (q (q (w 0x13540b681a70756 0x942b7849d0ea6 0x18a2031c71d0346 0x1ad4120816d8d1a) (w 0x30438081590d66 0x2dec1b186a51716 0x13640cf871109d2 0x116c22e871d00c6)) (q (w 0x337a031c5730ade 0xbcc01b805f05a2 0x1f0a060c1250256 0x14419941598312) (w 0x69e1c986b48347 0x19dc65f43638c3a 0x13661f58aa28757 0x3e62c080f90b91)))) (q (q (q (w 0x172232ec9930e21 0x199e352850d0d0a 0x2dd2380c6a1183d 0x69636d851b034a) (w 0x19fa38ac54d00c5 0x1a842af467f8cee 0x18fc2118bb48abf 0x1a842a98d2e8e3b)) (q (w 0x2eec02880968e67 0xe401d85b88e8f 0x14322dccac10252 0x1cca3a5c6830d12) (w 0x9441f474f8742 0x1d5e002884a8ea3 0x184e3a087a50c25 0x15643adc55708bd))) (q (q (w 0x1dac0c987368ebb 0xd0412682168327 0x154c380424d8362 0x120420284368683) (w 0x120631085a4880b 0x2322380c5590a1d 0x37438547618d96 0x1b22385c2d1019a)) (q (w 0xd223b1c6a10936 0x345a3b2c1451a26 0x122c2144767819a 0x49466c812a8edb) (w 0x1dc606b89388edf 0xff423a846f0159 0x19bc482858e8ee7 0x1de634e877586d2))))))) (q (q (q (q (q (q (w 0x1dee06480d50dd5 0x18223bec5eb0009 0x18262e485c103f6 0x18a3bfc54d16c9) (w 0x19e428040638d9a 0xbcc06e81be8a03 0x1e061b582d305e2 0x1e0e07180eb001d)) (q (w 0x2bba128c10f04a1 0x28a3c3c57d1a1a 0x1c62248c0ad0922 0x24d41f64719854e) (w 0x125424b850e87db 0x1e2602c896e892f 0x333a3c5c5810f6d 0x1dd427a478d8bde))) (q (q (w 0x128423b477599ae 0x1e463688aa088ef 0x26a204c61f0811 0x2b2c358428d851a) (w 0x17362e68aa28c3f 0x1526361854907b9 0x1e4e15a89f11191 0x1e5657f8b7f0851)) (q (w 0x1b92146c49b0519 0x2c4224dc05f00b2 0x1b4c5a446e58d52 0x122c44488808f2f) (w 0x2a34579448b891e 0x1e4e36c87928f33 0x129e35084a5094d 0xc9428b479d8d9e)))) (q (q (q (w 0x154c37043258d12 0x1e7e03e8b068dc3 0x15643d0c6a114fd 0x1a8456a463b8c76) (w 0xb9408a832e8f4b 0xa2c36047a78d52 0x1bf23d4c6c5179a 0x177c0fa47ab9196)) (q (w 0x38c0e88ba083eb 0xff23d7c3390b0e 0x412015c02b08ea 0x462082c36104b2) (w 0x154c28689cf09d6 0x19dc52447b18d42 0x5446247b78cf2 0x11e2069c97101a6))) (q (q (w 0x10841ac40298052 0x23f406247c58d4e 0x1604353833306c2 0x13ac120869105ba) (w 0xc7c18040c38186 0x31218fc2dd06c2 0x13ac3488581070e 0x31418f80c2818b)) (q (w 0xb743458691017e 0x30e34886a70b02 0x1a4416e80bf0d15 0xc1205fc6a70b02) (w 0x1a440e8859f04c6 0x3141ef8244818b 0xb742c080c3017e 0x217c0328180817f))))) (q (q (q (q (w 0x30e41087e50ff6 0xbc18787c5001d 0x16040e880c50b46 0x31605f869105ba) (w 0x606353842506b1 0xbc55c83870609 0x3a131c691001e 0x91413185a303a6)) (q (w 0x1a9c2e28201018a 0x60405f869105ba 0x117a062c5810e46 0x74c2d183fb128a) (w 0x1a4416e86a7001e 0x108c2c08181017e 0x30aa05fc723018a 0xfec24040c589d6))) (q (q (w 0x98e34881d308be 0x251413180c5001d 0x1a4416e85810d4e 0x3a18fc423084a) (w 0x333c42a43598f4e 0xa9c00288210fca 0x172c00288211096 0x203a211c5f50be6)) (q (w 0x172c18f8481800a 0xe64182431f817e 0x3e2391c69103a2 0xdfc4ac80f993b2) (w 0x1a9c19a8a7d12be 0x1f1618f869105ba 0xebc4ac81d1148d 0x43c4e941d18d22)))) (q (q (q (w 0xde44ec81d0875f 0x80c2e482dd066a 0xde618f85810d4e 0x1a9c4f089dd03a1) (w 0xe2c07c41d1866a 0x3c508837f12b2 0x1f141bc81d1017a 0x1a4416e86a7066a)) (q (w 0xebc00740f9863e 0x74616e858b0672 0x3d409380671019 0xde63d781d0824f) (w 0x22610083230111 0x169431183670489 0x2cbc017832102b6 0x190c48f830505fe))) (q (q (w 0x74c13180890b92 0x1a9c4a28117001e 0xc7c34882dd0b02 0x56e01287e48113) (w 0xa9c3c6839b1455 0x34443288550ff6 0xb7409380c7004a 0x2082093c15b0d22)) (q (w 0x49e3ab8127004a 0x17cc2e581d10112 0x3e405f85f50be2 0x45408581268113) (w 0x17c42f985cb0112 0x22607c80bf0bea 0x13ac34540f986f2 0x160416e86910e22)))))) (q (q (q (q (q (w 0x27944fa41278d4e 0xc8e032821b03a3 0x80c2e486bf0665 0x25142ac8263001e) (w 0x1a4418f80890e22 0x49c353858105ba 0x98c077872286cf 0xd5c36688e711fa)) (q (w 0xd9c28785270e66 0x3e43888945024e 0x2fc2f9831f0112 0x160435382dd0d22) (w 0x1afc35d87a88113 0x109427740bf8d1a 0x30ac19980bf0b92 0x1a3410185810d4e))) (q (q (w 0xedc2d5852081df 0xa7429040f98d1a 0x1a342c0859f0b7a 0x9741a141278c42) (w 0x3e409386b703aa 0x160435384250842 0x3e6310868d0112 0x9642d287730131)) (q (w 0x4fc02986b703aa 0x2d6c1948351027a 0x262c2f98641017e 0x3e42e287b90b92) (w 0x160435380ef05c6 0x188434682030112 0x17cc292405388be 0x13c08781170b8a)))) (q (q (q (w 0x80c2c086a700a6 0x7b41224053801e 0x13441ef81c70133 0x16da05fc6a70bea) (w 0x3e62fa8215038e 0x2240ea868d0d6d 0x117c312804f01f2 0x160422f8927001e)) (q (w 0x80c35383df0132 0x3ca04cc00f009e 0x159c0a180a50122 0xa3c165855b0ad6) (w 0x1b2436182e3048a 0x22435388fd0666 0x11c212805308be 0x13c37c80f90096))) (q (q (w 0x2642de800f0406 0x1094366855a824f 0x1a9c00786c30d92 0xbca09ec0990b7a) (w 0xb2c133413f86d2 0x51c079819702de 0x3c02780470292 0x75418e8c2a83ab)) (q (w 0x166c2cc847509de 0x3e421280890b02 0x3c101804f0df2 0x13c07741d58c4a) (w 0xb3401440ef801e 0x51c07981970336 0x3bc33e831d0292 0x49c312813d03aa))))) (q (q (q (q (w 0x2242c080f90132 0x11c210805308be 0x2192014c00f009e 0x169401281ad0846) (w 0x19f447e86250b3a 0x1604353899b0652 0xd4402784250406 0x2241a840538112)) (q (w 0x222c01280c28133 0x1b3447b40c38356 0xdd435b40c38186 0x19f41db80c3014e) (w 0x11d404c899b0652 0x1a9c029846f08e6 0x1084212845f0406 0x3c025804f008e))) (q (q (w 0xa6014808901e2 0xec4199867d015d 0x3c02786a70406 0x71c08d40298052) (w 0x1a2c23982e30b3e 0x17d42c086a7017e 0x13c01484ef0d1a 0x3c22f8203084a)) (q (w 0x14e17188f08053 0x2d1204cc627034d 0xfc18c40af833e 0x1b343d4403f862e) (w 0x272061c68d017f 0x153c031409d8d9e 0x3be0cb840a80c7 0x1d8a079c68d03b1)))) (q (q (q (w 0x13a43bf40f98932 0x49e2ac848a8237 0x10e209ec6cf05d5 0x174c12641a78bc6) (w 0x75634782da8357 0x1e620ecc6a70c11 0x14743b241ed8d36 0x9362e785b8842b)) (q (w 0x26a12ec0d70ee9 0x26e05680a50502 0x201a056c3071029 0x9f436e4263868a) (w 0x2fda13ec6610b86 0x1b442b7428191fa 0xa7656b8790851f 0xb2e40685e9102d))) (q (q (w 0x154c366867f0f51 0xb6e0128860859b 0x164377809519b5 0x1bf202fca3500be) (w 0x25612082430c8e 0x168a121c0251095 0xc5a175c5f307f2 0x22c2183c35506a6)) (q (w 0xc7635285810be6 0x74c0e5843f04f9 0xd342c086a50b82 0x9f634885f1055a) (w 0x1932156c18316c1 0x94431431f8c26 0xd1606b87168687 0x16ea1a6c36911e5)))))))) (q (q (q (q (q (q (q (w 0x15da1a8c27104f2 0x1cc433f4127824e 0xd9e06b869c86ab 0x1c921bac51d15c1) (w 0x9a1bcc10106e2 0x19ec5f140279792 0x44428e8b9086ff 0xe2c623800e8717)) (q (w 0x146c086889087f3 0x106e20d844c8817 0x28521c9c393166d 0xd6a210c69d08d6) (w 0xd521adc51d0716 0x20465743558cf6 0x10e62878423883e 0x1a9c0ec86bf0a2d))) (q (q (w 0x10fe20e859083b3 0x145a237c92f0489 0x147421c448b8b7e 0x12662be84fa8873) (w 0xf2c135826f0b75 0x2a2268c69306a2 0xe9437440a98122 0x1a74200868089df)) (q (w 0x3ec1e244fb92ba 0x156e22e8ae4878b 0x1a3c3c9899915b5 0x218a2b3c2c3071e) (w 0x17dc14e456b9822 0xe3c403429d899e 0x166607b8af48b23 0xd222cdc4251315)))) (q (q (q (w 0x16760a1814500fe 0x194a23cc61b08f1 0x156a2d5c4371352 0x34c4b645b78aae) (w 0xc1c13884688b73 0x103a183c319062e 0x1a5c447831904e2 0x1a845c4440f85a2)) (q (w 0xfe658483f888d3 0xf5209fc2cf027d 0x3c1728b8309d6 0x14741c58c5d1356) (w 0x154c568438b8226 0x1a54349886287ab 0x16f615e84088b77 0x2a722dfc0250ff5))) (q (q (w 0xcd436c838f0ace 0x145a19ac817100e 0xdac281438f95be 0x159e2848b968a07) (w 0x13d21fdc3fb08bd 0x252c37884651296 0x132c2bc44659086 0x213c3b888488af3)) (q (w 0xe4e1d883928b93 0x1f822f8c74d100d 0x9fc22645c98b92 0x1c2a13fc44b0b8e) (w 0xb4418b8315007a 0x3fe07f880e8b8f 0x9fe021804d04fd 0x1b022bcc19f0af1))))) (q (q (q (q (w 0x1f522fbc63f0ab2 0x309452646099896 0x15e424685728c4b 0x19fc0a68354891b) (w 0xf921aac553029b 0x118e327865508c6 0x106e22f8bc90835 0x13ba2b9c1e30e31)) (q (w 0x1a842ad44ef8746 0x1ad40b686b28af3 0x29442a98ae482db 0xa0c57d46278cf6) (w 0x198614680a28c87 0x2582340ca11100d 0x35c338866f0806 0x1b637b806c8807))) (q (q (w 0x46c348cbc90add 0x117c264828e8237 0x18f45bb86c28993 0x3a607488068d2b) (w 0x1aee22e85570f29 0x1d52170c2e1100d 0x1b641b146dd82f6 0x5fc067824886c7)) (q (w 0xe5e1cb88068db3 0x201a0e1c1c3100d 0xc0c40342ff85fe 0x73e0e788068607) (w 0x201a198c331100d 0xc1440343018602 0xbf617e8806860b 0x201a078c2e901e1)))) (q (q (q (w 0x39440340ed81da 0x38e071880681cb 0x201a075c0eb100d 0xbe4403468f8d1e) (w 0x7260e4880685f3 0x201a19bc337100d 0xb7440343398672 0xb7e16f880685bb)) (q (w 0x201a1c2c385100d 0x72c4034387870e 0x74e0e988068397 0xd221a5c2e90695) (w 0xe6c403434985d2 0xe661cc88068737 0x201a378c94d100d 0x257c40346f792b6))) (q (q (w 0x1c2e48f88068df3 0x201a38cc9eb100d 0x2774403472393ce 0x1cc64d188068e4b) (w 0x201a3a6c9ff100d 0x28c4403475595a6 0x1d9654288068ec7 0x201a3b8ca13100d)) (q (w 0x2e144034773965e 0x1dfe64088068eeb 0x201a2c5c58b100d 0x23e4403478d99e2) (w 0x161e2c388068f23 0x201a3c9cd39100d 0xba42d64795928e 0x114e22988068b5b)))))) (q (q (q (q (q (w 0x201a27cc2e909f1 0xba4185401b8036 0x4600888068617 0x201a01ac035100d) (w 0x99440340b38166 0x7560ea880684cb 0x201a125c24b100d 0xba41cf470f8e1e)) (q (w 0x147e28f8806873f 0x85211ec23d100d 0x944403421585d2 0x1e6658e880684a3) (w 0x201a044c089100d 0xdfc403427d84fa 0xfe61fc880686ff 0x16723c1c783100d))) (q (q (w 0xba4232459d85d2 0xfc44858c1c85d3 0x13d4339896088cb 0x1aea3d7c017002a) (w 0x160417547b98a36 0x3741e782f685d7 0x574206855a879f 0x1f5606382f28f8b)) (q (w 0x14523edc69f0d91 0xc8639986e10642 0x129c358839f0e15 0x106c22383ff0b2e) (w 0x154c3d8800918c2 0x125425b84590e2a 0x146431384450dc2 0xd0414586cd0d42)))) (q (q (q (w 0x99428f428b8e66 0xb7c1c28304873f 0x2f2429885788837 0x12de2a98577167e) (w 0x18fc2fd89b70ccd 0x1434342850f0832 0x293a286c41d0d4a 0xbf228fc3150ce2)) (q (w 0x1b222bbc0eb04c6 0x1b021e9c6c107a6 0x17c22bcc6a10aae 0x154c09345978112) (w 0xc640f688ba824f 0x147a313c67309ca 0x77a28fc1e30d36 0x147e28f83a10c62))) (q (q (w 0x50a1c9c6cf0725 0x50e039851d0222 0x13842a283711a01 0x1b4c15a83dc89c3) (w 0x1b0c082865e856b 0xe6c0748300820b 0x9d413c892a8a8b 0x17ac14b86530d2e)) (q (w 0x18c6170830084eb 0x1a333ca1506cd 0x13c0d14007852e 0x83c66182f48347) (w 0xa5e3688b4c841f 0x29a255c4ab0d31 0x3b40bc46738522 0x12843264699811a))))) (q (q (q (q (w 0x1b9628d86e48fbb 0x1be03781110281 0x34a2088c0d70b8d 0x223a23fc47f19ea) (w 0xe223f8c92b007a 0x131430d88f30d2a 0x154c14744c588be 0x1a560638304851f)) (q (w 0x1a223bc4a908ed 0x1ddc37a82a10956 0x1fce06687670dc6 0x121424f83c30ca5) (w 0x12a421b84211436 0x35c3f948038bbe 0x18342ef85371006 0x1ccc1bb86b48c1b))) (q (q (w 0x18321bbc6cd0682 0x177c25484370076 0x119606e84648bbf 0x14ec21b803b0fe5) (w 0x18362548537142e 0x1fce27a84e314e5 0x13c433a852d14e5 0xbb612987f305da)) (q (w 0x400a8415034d 0x1cf4394876b1602 0x19bc2d084e308ae 0x10f423e81a689e3) (w 0x1a8434787a8834f 0x18c348452d8aa6 0x19d628c85530d9a 0x1c4202dc5ef00b5)))) (q (q (q (w 0x23cc56f473d8cea 0x20123b5c5190e2a 0x6943884347868e 0x10845a984f88fe7) (w 0x173423287f10c16 0x1fb43f483a107d6 0x18ec2538a430fd6 0x1a5c23d86db06ae)) (q (w 0x56c2a8873d0fc6 0x1de42d3415b8fe6 0x15461f587d709f2 0x129a2e6c6a50bed) (w 0x1082253c7110db6 0x100c0dd858f078a 0x204c50283eb118a 0x2acc33343c581ae))) (q (q (w 0x6ee1f584030376 0x11ec0ad84a70789 0x56e39e880d0e7a 0x1cf4503856100c1) (w 0xf142e58522878b 0x129e3a987048843 0xf1639e83c50842 0x108636d855314d1)) (q (w 0x1ad41b484f90f7d 0x17de36d861b181a 0x204c1f584030b1d 0x2e543058667901a) (w 0xda439e86db0d6a 0x1faa352c3c510fe 0x136433b86e703d6 0x1d0c359865b048a))))))) (q (q (q (q (w 0xe5431981570c16 0x1fa42a881a116a6 0x15345bd83631616 0x1b6c35287e308be) (w 0x1c441e2815b0e7a 0x1f5a0adc7f30bee 0x15361b483950b4e 0x68460b80c70d39)) (q (w 0xfac2a8858f0cde 0x182c31081a18fd2 0x1f8c0ad86db0d6a 0x17de1e2873d0a9a) (w 0x5b430586230341 0x1f8c2a685f70d6a 0xf1439e815b0db6 0x108604c84208343))) (q (q (w 0x188c409454d8db6 0x163c2a6816d82da 0x13d433786b50c16 0x21fc1b4815b0db6) (w 0x15361e281a101ae 0x56c36d816d0d69 0x10840d0887f06d2 0x1614333415b8db6)) (q (w 0x5b42c6854c82db 0xf1439e895102b6 0x22343f987110342 0x254420281ba82b7) (w 0xb442be81ed07d6 0x6861b581dc82db 0x23f4322863f06f5 0x238a0ddc9ef0d46)))) (q (q (q (w 0x1bc434081c31512 0x7b634782dd047a 0x201211ec51909b9 0x174426c43c58022) (w 0x3dc07d86de8843 0x329c01c803e89b3 0x1c8439584d90cd6 0xe6168869701be)) (q (w 0x1f3201fc41d0abd 0x8d440244dd804a 0x11cc23884468a9b 0x19e4343830088e7) (w 0x72e0e588048abf 0xb8607182e10605 0xd22c6c9630c11 0x14f43fc403581d2))) (w 0x174607186308b1f 0x21f412289c907b9 0xbef 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,852055),(3,4169432591649823121449),(8,1031427681043161140),(12,5963320608758734248546959676997638),(13,1040432130579152948),(16,508942495712141344),(18,87),(19,70125999554385140944257157),(20,4868350302393597628638938247872644),(21,13423386765),(26,72542338339893184090546228),(28,30831297996714905113403396),(31,1040455223410835657),(32,9445201395629431267348),(41,860288146155643045),(45,328789163828887559),(47,1842012383460196377),(48,131956832010345),(49,15101288664),(50,900803498021822473),(53,122105234316143551899140102),(54,122406395747280599906304004),(55,64986551926765506207555719),(60,539803519761609985081052635269),(68,127008962437172),(69,2028411815737588573684171788140550),(74,8855473105354496630967),(75,132506655170726),(76,140751247253677),(77,62871743399174749788635270),(78,13893116087),(79,4169432579003291901989),(80,15369511100),(84,62871706577752443885592718),(86,16108011625),(87,1085491220153868433),(89,455617249196597452659991150644),(91,131956832239721),(93,9076626847211916353587),(95,135256306622686),(96,25994598616594405698773012),(97,135255299989726),(98,9003029039695829287059),(105,247727118711201797),(111,88255274428409790911946756),(113,84122639949876),(114,86321663205428),(116,86321931657268),(117,84122639835188),(118,86321663090740),(119,846763051877277829),(120,684629066775560245),(121,1044961022799618249),(124,118211393077391),(126,14905478154053499658272),(127,117651435364375),(128,722987208486467894123423760388),(129,609136625549358436973267959942),(130,77380329338918900200177853),(136,4353818945051959926805),(141,633899657354055751490856362119),(143,468430992873914404),(144,391843406835556372),(145,74355690162263947768733721),(147,9445746394417134690464),(152,4989940759450500810372508963602568),(158,134156593717441),(159,103915861745684),(161,7933005263191407755399),(166,633899658091961546534859497672),(167,2400521),(168,467996952189886081485147242632),(170,122060488810643),(172,79169199546393),(173,15101075511),(176,2271887397666151295992565701394468),(177,127008694321327),(182,292185285143143908117133565977),(187,8043627195132965789829),(190,68010047270111171421732997),(192,8560329705974398378119),(194,85771571437601),(200,10470227989),(201,809648452620248495200854704166),(202,279801652587471656091822325789),(208,1318507669546836966703999601491972),(209,9076694405056833142919),(210,123709488111769),(211,3837377674329559957512),(213,463926289976598566),(220,454899300049502253),(221,1153053459895214252),(225,95119098552372),(228,92919806599220),(229,125905154768936),(231,828757449729155124),(232,1080969473349263401),(233,125905155432500),(234,77379443638467392223477812),(236,326709458327428217888518906733656871985302),(238,17531453724441157293981700),(239,4058752127206894788649),(243,4169432591651031146543),(245,74357830281905344559308966),(246,968375087236718644),(247,1103503969194827933),(248,14899749047),(250,4169459612147606102033),(262,869295345343078550),(263,255031667983396377978766172164),(264,73748644429071384089960481),(266,4361215774716056541024262223462453),(268,3732359554131425969765865579159620),(270,1085468127121350806),(275,5940558740996196384832),(285,1819489987813892140),(286,8302034750497564631185),(289,14362869824),(292,292763115857379348),(293,828752501926993972),(294,35667112162828185403334663),(296,824251650810110004),(299,1153054009516810397),(302,9445201395630437998617),(305,101716168220724),(306,7047480487808127369268),(313,855784546461073558),(314,4169324478868675223593),(315,1026942767542566966),(317,105015239254048),(318,596759038729724023150615117876),(319,574474001738252496559116836999),(320,9076640358562769764518),(325,72544035692579784024834200),(326,16040190086),(327,1085491219751690448),(330,17247764544),(331,132506252337342),(332,140753864892621),(334,1085494518890438849),(335,15503728829),(336,468426593351049284),(340,454896551404675113),(342,292768063391244305),(346,8892199942722308997295),(356,74355727132368820700758148),(357,16107765865),(358,1108009217888542918),(363,851235858467405865),(365,15302574180),(366,12282388532),(367,12550823988),(368,9002839860471919697972),(371,132503836221597),(372,564561110920413586166980722741),(373,9003051565391755378821),(374,2393601664746541532867002079027237),(380,134702590763060),(381,4353895502397200211990),(382,846777896022474804),(383,9002857885867223318580),(384,9002857885867223187508),(385,9002839868169239298100),(386,9002857882567748780084),(387,292173194335214081405333241878),(389,1080947480969256981),(390,135256105033917),(391,73753035317191153793925269),(392,103908144218140),(393,34088551759894),(397,100066027905078),(398,1040457422434017446),(399,2292184663457042560691373179519020),(400,72544035692579784024858807),(401,594271672232197614029959929894),(402,74357129229051205103542439),(404,855785096552431766),(408,9076653869361651695668),(410,106115153920052),(411,101717107875892),(412,101717107744820),(416,15973753047),(417,15436791910),(418,328798510482923537),(419,106115288473640),(420,864792845495894069),(421,864792845495762997),(422,140753663270973),(424,4353900032386247680047),(426,633899658091961548184126939336),(427,15503990991),(428,7932928714642998476932),(429,64987179224154252283945096),(430,1153048510884929693),(431,4169450606598088564777),(433,16174817453),(435,454908647240540185),(438,118478862856832460708495401),(439,2292169807571370176393482675994628),(442,8523395679382079217814),(443,129757473333405),(444,16616668454981901942656027571597246468),(445,9445840983204455497902),(446,106115288604724),(447,950360687451996212),(448,17181745357),(449,140752857710749),(450,103916399468596),(451,12685107252),(452,12685000861),(453,7933005276387560652953),(454,1153034217032368285),(455,609133602755144512689227243670),(456,10200981525),(457,1098984424300011693),(459,103915459944500),(460,12684992564),(461,12684861492),(463,8523220013704891498548),(468,14905478154053365456928),(469,1103486374659940518),(471,8523224525002509590663),(482,1031427681042202664),(487,4026966021),(489,1108016365116596385),(490,1153045214094876844),(493,855785096551489559),(495,1044962122512392367),(498,34156250045217882449068076),(500,797199263834374224),(502,74356059178275094559817878),(506,1031437028099858577),(508,65289927264466361451225140),(509,1031444175261311109),(513,55531981414425),(514,35667149065323535231688772),(516,77380144830927622167199917),(517,123709487784083),(518,122608030015634),(519,255033179546553311831286497284),(521,4169459613798484017169),(524,1044962122311262409),(525,9002853371271070253108),(528,59380540940361),(529,534855084150575985353580265617),(531,609138438975003871660595593416),(533,2292135137996567806704209902288928),(535,292768064196550681),(537,19647369106213181461676036),(540,67103315993873461336522897),(541,4169450606599229415441),(543,70126220901794979568205974),(546,134155519508637),(553,1153043563283898420),(554,1085491219885859022),(555,224306412503116),(561,279807093713012224690040995884),(562,6778429445),(563,1080990364607520792),(564,120411020517526),(566,2213847997219260760069),(567,73752998410183410258919596),(569,8744729581171271843976),(571,508956241352531996),(572,1085481873164501132),(575,4169459613798350053421),(576,1753192),(580,1035953271506542656),(581,609136322985812598193606942870),(582,9445746394413443293329),(584,7637744768020833730696),(587,1076479072627450006),(588,257522661737731228236192792604),(589,1787969185918369801),(591,3837359659931050475552),(594,15369511103),(595,1085493969134616681),(597,436900845800923153),(600,436871705521192977),(601,1080990367291875392),(602,1080995317645164711),(603,9445746394417134641312),(604,9445818460806728720560),(606,132506252411087),(609,574473094674898860917516206212),(610,77380329338907903070380189),(612,8892344075504584425678),(614,72845344589573134576918664),(616,3837386676580475330592),(619,39881383643390443131807643919503704200),(620,1751930493294796804),(621,1080989267780247616),(622,14362476560),(624,138851822372200349363810093619856988585990),(627,132507057840311),(630,8707655931444088512657),(631,1751935993403334700),(632,141574414344792979221807949850351663218728),(636,85772107948053),(637,4990022472861050969603798632833044),(638,508942496181780497),(639,824242854582960260),(640,124808328683708),(641,35738087759897),(646,8523395679932774998217),(647,999917878962077846),(650,1013428127551529110),(655,77379443278135985015545897),(657,132506722296001),(662,140752589611060),(663,8523364151435908800665),(664,1040455223679312073),(674,9002839868168769577012),(675,1035953268822188056),(676,5192905997578191642625042437079224),(677,192420910907470),(678,8560118009300698333224),(680,5192683141770103190203203311804440),(685,9445840983204455760091),(687,1022420481855356980),(688,15504023745),(691,64987548226606215304986790),(692,120410953269398),(693,1085485170691981398),(696,132506654875831),(697,4169428067157797052452),(699,6936736970222039244852),(700,140753462059223),(703,1819489987679658030),(707,824253300077674548),(708,1071983720276877513),(709,1031424930250530868),(710,1080973871396167761),(711,109961632555080),(712,12953559092),(715,69822218027972258880102425),(716,2089231806845254059076751081005060),(717,69823804979442337566736519),(718,4381475898375874837300598340198453),(720,468429893161000996),(723,32989040255005),(725,40878446666603678975598469288791932976),(726,1008889885857587221),(727,134155922579678),(728,1026904284635504661),(731,9445840983204455735511),(732,14646962521644095184919),(733,15436791927),(734,77380144830927622167339181),(735,14362574876),(739,35666484797865655720411157),(740,68916151280438042413146153),(742,140752992264399),(744,9002857885865545457716),(751,153825742628470307366058971446480820314116),(752,4169419059958408093734),(755,463926291855745065),(758,4169459609948582707241),(760,8412152194057900466201),(763,77380329122718626939863212),(774,153824911779783880745878017585011828629508),(776,131951865233505),(777,4021840609816753848364),(783,9445831973795103490080),(786,292172287419474928551502069788),(787,19608222563471558847637949383503446020),(791,135256105296079),(797,16174997711),(801,72240992355726661814173829),(808,125354795368545),(814,15101075639),(816,72239811696543703319511174),(822,88520954478620),(825,7674498634683864121393),(826,15101255881),(831,1103503968993730758),(832,9002857885867223064628),(839,2007092),(840,9445746397715870974153),(842,9002857882567747993621),(844,6936696433976565342260),(846,55530840727572),(853,463901001410486280),(861,9076834032590415126728),(876,292763115857354777),(878,9445602264933594439713),(879,213856219611140),(880,1080990369507369166),(881,216055242866692),(882,8302034750498168823961),(884,213858904293420),(885,222652312633348),(886,3318039),(887,224851335888900),(888,9002857885867558862900),(891,103915527053364),(892,9002839868169843277876),(893,508966138500735047),(894,130856783372460),(895,88520953921552),(896,972895730905170070),(897,67103352950426848959185046),(898,126459139653737),(900,463926290647785513),(901,12685000756),(902,2089249138005804045390101610545156),(903,101165607051316),(904,214),(905,247615211713634734781830955012),(906,1153045214363582679),(907,328798508603834385),(908,1153025420805201972),(909,4095636594410358423596),(910,1044962122311327951),(911,702645111263600673),(913,828762948294066228),(914,9076626847213594787892),(916,3350821),(918,1035913686403563541),(919,3252519),(920,604180027954728311956192665652),(921,15101255870),(922,37387757854749),(923,216057927548972),(924,1022421581367271574),(925,217707194990636),(927,222105241501740),(928,224854020571180),(929,17181728956),(930,222657145061452),(931,132506655170695),(932,140752723632302),(933,999917878962077875),(934,824251650474549300),(935,15101255743),(936,14362787894),(938,132506050814004),(939,117660629925952),(941,122609976590540),(942,14967038156),(944,16175112380),(945,16174776372),(946,131404324462644),(947,218256615055366),(948,3187015),(949,77380144799407922333933756),(950,1035942826683719814),(951,14647043587536899481620),(952,564557484216813804759192600628),(953,86321663098932),(954,132506520363060),(955,217709342736460),(957,222652782518278),(958,7584014377),(959,9076622339214444511284),(960,88255274473449086593105960),(961,84122639843380),(963,35667149065325183559393312),(964,328793011515498503),(965,8560329707622524969126),(966,9076653868810956357684),(967,3318111),(968,100615851286580),(969,132506251927604),(970,824250001542791220),(971,132506655113409),(972,9002839870917078843444),(973,100615582834820),(974,125908511482049),(975,110511187443849),(976,132507124875479),(978,1085489570416959660),(979,968375087236694163),(980,140753999134942),(981,1085489568470720684),(982,3837377668281373466665),(983,238704525488234501),(984,68010047315145517354385542),(985,125357748199465),(986,18135842856281024290144260),(987,1103514415360712870),(988,74357424422003927749820569),(989,15101321420),(990,1153055661133430988),(991,32989040254996),(994,77380329334410899170222226),(1002,81917643235378),(1005,130857387671742),(1006,4169459615997977288777),(1016,531458844581601287),(1017,15101075609),(1083,1080990366620786742),(1086,12953575596),(1087,32989040255001),(1089,29139205824534),(1092,140753462083795),(1093,8043501078399339872396),(1094,1581108),(1098,3320765255823988736044),(1099,4353927054535982620742),(1101,427891448395448396),(1106,977365238222078024),(1107,468429891482976276),(1110,833250047998476328),(1115,16376406204),(1116,106113677860892),(1117,3172948079714691497988),(1122,30240126828564),(1126,7932928714643804070023),(1129,968384434159108228),(1133,9076626847213796114495),(1135,855785096552530070),(1137,828762948696899734),(1138,16376537276),(1140,105007722922016),(1141,833250047327371304),(1143,8560262140434176327816),(1145,140753663271100),(1147,17181802675),(1150,12819292332),(1154,17181409389),(1155,950360688727212182),(1158,118207768879236),(1159,84122774044758),(1160,9445602261634255134873),(1162,7969822186295728988181),(1163,65288783381671362859958405),(1164,201766424133708),(1168,32989040255012),(1169,30226466255621554296102916),(1171,1044961022799618212),(1172,9076897086833086128275),(1173,531458844581601318),(1174,62871706505693199774892168),(1177,3837377660034230853670),(1180,454903698095939604),(1183,508942496181854240),(1186,9076897086833690337458),(1188,83015275585556),(1189,1026930678417629238),(1192,30240126828569),(1195,35667370430758767011749926),(1198,508962288599375942),(1200,29140413874201),(1206,1787959290313760772),(1215,292763116058705949),(1216,9445818464106941358256),(1217,13825794191),(1218,4169292949822187552793),(1219,3837251556495415623705),(1221,8523413684433733386406),(1223,972895730301067411),(1224,1153056759638319294),(1225,123709488111799),(1239,40878264097695864795424173682114445350),(1240,869295895434641574),(1242,126457259827241),(1244,68010010282024888819695752),(1246,9076843046387410083975),(1248,8191340772506639499410),(1255,1013428677844189334),(1258,68009493737162027396350088),(1261,1153022671958982831),(1265,828762947891413055),(1266,1080943079768596521),(1268,56631627399206),(1270,6494006103054195196039),(1278,9445840973306300678326),(1283,131956697792617),(1286,454896551270432809),(1290,373841655125557252),(1291,4169432588350818648072),(1292,9445818456959444771017),(1295,14646962506250328260612),(1296,463926292258414633),(1297,3173083187703512612868),(1298,9002857846829593788464),(1299,283758665985802284),(1302,257510570782376071020819980296),(1303,508942496047636512),(1305,4021840617514677665836),(1307,15301681193),(1310,531458844581371923),(1314,12953575478),(1317,9002857846829996638256),(1318,2250764014361342476316),(1319,3837386691973973729321),(1320,972895731106570441),(1321,105563586043968),(1322,123705863905296),(1324,135254829965502),(1325,1067415241476603984),(1326,106113677893648),(1329,4353872999243007352887),(1331,130856783634622),(1334,70126110225834137407889544),(1337,4132561614353581309996),(1338,292763115857453076),(1344,1153056760712192222),(1345,132506051076286),(1348,118209782145156),(1350,4353900032388126400519),(1352,22542136057861),(1355,35667149065323536439697440),(1359,860252403705200678),(1362,57181383270436),(1365,17247895616),(1370,224306882363470),(1371,27381211214),(1375,1085494518957662409),(1379,328785314934104084),(1381,103908211408928),(1384,140752388022444),(1389,132504104681649),(1391,981902929958609095),(1393,126459138875433),(1394,9445840983204455760078),(1396,8191327264457543311495),(1397,7564011834922329342097),(1400,463906499438460975),(1404,1040432681274720431),(1407,120411020517574),(1415,1067410293070250052),(1419,508960090515644448),(1420,65289927250955564112724121),(1423,9445602263833815384224),(1429,86321931657350),(1433,4132561614353581309989),(1436,1035925232349929606),(1437,77380144848956865694474416),(1440,34088551882774),(1441,1974501),(1444,140753663484126),(1445,8781695141208057897161),(1447,35737685082141),(1448,35737819324445),(1455,9076770979996205965462),(1458,9076798002144061571207),(1461,508960090515251217),(1469,123709756727450),(1471,9076798003793396162695),(1473,1040449724912705683),(1477,9076798003793396162710),(1478,508960088569397265),(1483,7932955736241568268438),(1484,9445602264932790042781),(1486,140753327612091),(1489,454893802491289620),(1491,30240126869509),(1504,79171347292193),(1505,83569393803297),(1506,134156257706141),(1507,224853684822022),(1513,1013428126947401881),(1517,55617340012327121138876448),(1520,1085494519158989001),(1525,9002520071909268791313),(1532,17180762173),(1533,131957302001805),(1537,114905475432480),(1538,15973490871),(1539,436884902009765913),(1540,34088551882790),(1542,132504910045341),(1544,16175128766),(1545,59380540940324),(1547,72544293960492768682025108),(1548,77380107919415727638159508),(1551,135255903969502),(1552,140751247286460),(1558,15839273117),(1564,4169432590551519699012),(1570,14315123789751604518916),(1572,14362787959),(1575,110016382124033657992216644),(1577,1013428127752831126),(1583,999917878961823879),(1589,1035953270835454006),(1590,21761550277852453192908804),(1591,21762140573662811898560516),(1593,4169459613798484222000),(1596,999917878961954963),(1597,9445818460808205172912),(1598,454892702778335252),(1601,7933050317332106633369),(1605,64987179116064012466552977),(1612,9076870068535266394247),(1614,74356870835014338048475289),(1617,463904850171043881),(1618,7969822190145161552008),(1619,29138736037896),(1621,130857387434174),(1622,65289927187904618030112904),(1624,896278455032348745),(1629,10773132750418941878293),(1630,468429893160902701),(1632,70125630574459423940616337),(1637,436884902143983641),(1638,7932955736791659626649),(1641,1035941177416278183),(1646,454903698565799961),(1654,508942496182009897),(1659,508967238012370989),(1663,3726535066004918345748),(1672,35665710034617308832768041),(1684,508963938873499696),(1685,508942496181723153),(1696,432395047485931548),(1701,16175128639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2074350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120c2c1851021 0x1c440246098baa 0x1abc1eb86b680e3 0x8c6118880487af) (w 0xc12318c5590f2d 0x9ec4c0463381da 0xcf4666427b8d86 0x196e477845e867b)) (q (w 0x4ac07b80fb18dd 0x186c22f40fb824a 0x1b6413687b48ccf 0x4941e680370792) (w 0x9b606783730256 0x8c38581f30261 0xb74347874d0d02 0x1bda011c1c9066e))) (q (q (w 0xcdc16e832b03e6 0x2f0c3c887ee8263 0x132c054466b830e 0x191c3dd86c88153) (w 0x29415f84bf0996 0x124022808f13da 0x1354496845e857f 0x23c0bc4297852e)) (q (w 0x44c4dc44bf872e 0x172c4088005101e 0x5ec15c81c3046a 0x3a11ac07f0672) (w 0x42c12886a30046 0xce433582350e46 0x4c42df42358fb2 0x5040a88113064e)))) (q (q (q (w 0x3ac0e4807b0aee 0xce4351817b05ba 0x1e3413285be8263 0x146c0c241518d46) (w 0x38c0a2826502a2 0x4c4007810b0f1a 0x94419c86a302f6 0x4c40c187c28263)) (q (w 0x1c42098c7d9046a 0x1e54103805117a6 0x12028c6a30efe 0x3c2c588130ba6) (w 0x44c087810b101e 0x19ac408881500a2 0x14609888050fb2 0x4c6028817f0fdd))) (q (q (w 0x86c406805513a9 0x1b4440b82a7130a 0x2a422f41518d8e 0x176c0a8854f0aaa) (w 0x2ce41db82870512 0x205440281db040e 0x23c3b981788153 0x2a413988fd072e)) (q (w 0xb74098815902f6 0x12c05240a980a2 0x2d942b4856d008e 0x205c2eb8005101e) (w 0x574057855b0a66 0xe5c0478175081a 0x201435188fd076a 0x2aa023c00d102a))))) (q (q (q (q (w 0x1b142b68297058e 0x203c2a98c5f0ad2 0x7fc2ed82bf000a 0xccc0d180450092) (w 0x56440a80a9008e 0x5ec1dd82dd100a 0x11609880510d46 0x7e40e780e5001d)) (q (w 0x1e34197872304ca 0xb740988045066e 0x1440c688110d46 0x15b41468642808b) (w 0xe143e286bb0d92 0x2bc0b8888b0dee 0x3b42a98699047a 0x3b425f88fd011a))) (q (q (w 0x1c4408a8117001e 0x11440886a302b2 0x1fbc0bd8051031a 0x1f62022c05102fe) (w 0x1dc2023c7ef02fe 0x190436440498dee 0x12fc47e86990dee 0x1f64007815901da)) (q (w 0x154c08a8117008e 0x1a8c0bd87110226 0x2f0c408404b808a 0x122052c04b00a3) (w 0xce40748af9073e 0x2240bd82dd014a 0x61c3f74049808a 0x12c052c8110113)))) (q (q (q (w 0x54c00740498092 0x5e404782450d32 0x8043b986f702e6 0xbe4222404b8406) (w 0x23f437b808f02f2 0x12c1978273076e 0x1240ac86a305ba 0x11c3ec804502f6)) (q (w 0x2f04408404b80a2 0x29407480b28153 0x161c19c801b02f6 0x29602280490096) (w 0xce40a2851b0e21 0x5ec024804b014a 0x12c19c83af0f06 0x1f3a022c2dd008a))) (q (q (w 0x1f9a024c7c1031a 0x22da025c189031e 0x1cca052c39b0d1e 0x2014055c2a711d2) (w 0x1bc2057c045066e 0x23f438c86b104c2 0x2ce34786cd0e66 0x2a2419840af815e)) (q (w 0xda466586810742 0x7b44028a2f054e 0x1aa4347804505ba 0x1da4251841081cb) (w 0x289c390800706a2 0x5412780570382 0x16144c382170436 0x332c1a986930be2)))))) (q (q (q (q (q (w 0x1a52076c2a70bd6 0x3d4544812503a6 0xe8407681db172e 0x205451783691996) (w 0x201415385f10b2e 0x2bc40880e5066e 0x11416e830909ee 0x642057c7110d1e)) (q (w 0x137c1c740e58f26 0x17c43ba819081db 0x9408e80e51022 0xe6c35b40e5900a) (w 0x14f40a8c7ef0263 0x1a3c2f8861502a7 0xbc1824159804a 0x17f461083ff0062))) (q (q (w 0x14643b5844d088e 0x154033880d099e 0x11e2018c6d70d1e 0x5ac22f83e7010e) (w 0x2e405a871509ea 0x288c1b484cf0a32 0x174018880d0a2a 0x4ac56380f500ae)) (q (w 0x1b5c012880f024a 0x56440880a50fde 0xb74184880501ca 0xc60578817008a) (w 0x70c2c189290489 0x6c38586f10022 0x3c08a84eb0e4a 0xc419b88cd0046)))) (q (q (q (w 0x1a3c012880f0d52 0x1b5c479401185ba 0xa6c1f5831e8037 0xdac694849f090e) (w 0x159412480c11136 0x35c00284a9031a 0x65c01a40238bd2 0x10ec40288eb0f8e)) (q (w 0x20ec35b860b06be 0x1924446868f0736 0x2f1c03587808063 0x2adc3a288950e52) (w 0x285c21b803b0df6 0x193413785370a76 0xd625486550546 0x2adc44a87290f01))) (q (q (w 0x222a02ec5370a76 0x180c402406b88b6 0xf2417784f4810f 0x1e8c11d8595189e) (w 0x14ec24f874514e6 0xb440dc83eb0a6e 0x1260258048814b 0x16da025c6830649)) (q (w 0x1a8435d40af8d42 0x2e62ac850c816b 0x1512060c519096d 0xecc15a40e58d1e) (w 0x56628e83f8822b 0x1ee20aec6d107a9 0x1a5c3f8416b8d42 0x1e2eb800682e3))))) (q (q (q (q (w 0x108a0b9c6a10599 0x67c24641758a3a 0x53633b814c8307 0x40a0c2c6a106a9) (w 0x1a7c24541038d3e 0x46e28c811a8313 0x69a082c6cb0209 0x1b3429641918bc6)) (q (w 0x35606a87ae8347 0x20120d3c57d0499 0xae440241c1856e 0x74e15d8804839f) (w 0x20120e2c1c51009 0xabc40241c38386 0x7fe160880483db 0x201210dc2c31009))) (q (q (w 0x17d440242358bfe 0x9363008804847b 0x2012128c5f91009 0xcec40242658bf6) (w 0xa1e1be880484df 0x201214bc2c51009 0xac440242a38566 0x8a61148804855f)) (q (w 0x2012110c2211009 0x20c402407f80fe 0x21604288048107 0x201203dc07b1009) (w 0x1d4402407780ee 0x7260e4880480eb 0x2012158c33f1009 0x88c40242b3866e)))) (q (q (q (w 0x7ce0f988048447 0x20120fbc1f71009 0x7ec40241fd83fa 0x71e0e3880483f7) (w 0x20120e6c1cd1009 0x87c4024225844a 0x7e60fc8804843f 0x2012131c2631009)) (q (w 0x8ac402422d845a 0x8ce11988048457 0x812117c22f1009 0x82c10342058416) (w 0x75e10581d6840f 0x181a15ac20b069d 0x82c1a442b78416 0xae60fd85c48417))) (q (q (w 0xaee28e80850895 0x153215fc1f9001d 0x244209ac135026e 0xa1410242c1868e) (w 0xae635382b8840b 0xb0e158807b06b1 0xcca024c0490255 0xac464e42c5887e)) (q (w 0x59c18342c78d52 0x9b2166c4d9024a 0x33e067837308da 0xa1c1ee426d82fe) (w 0x31cc1e182f285df 0xb5420a849f090a 0x1bd437986e30ed2 0x12a421e803b00d2))))))) (q (q (q (q (q (q (w 0x1c8400181be85f3 0xdc437686e9020e 0xbcc17a857f06d6 0xc54088831703d2) (w 0x2c62083c2d10d36 0x88c16441e983f2 0x88e158807b00e2 0x26c212bc6cb04ad)) (q (w 0x1f72164c1fb04de 0x13fc0a442f58c5a 0x1c40074305994a 0x45c1944305860a) (w 0xedc103411783f2 0x2e0c17287a711be 0x1f40428073001e 0x2a2039c113028e))) (q (q (w 0x1f6089817b1916 0xf8414183831831 0xc1e1d083950d86 0xc5e05c8aff0cb5) (w 0x11a456f870108bd 0xc961678b4e863f 0x18ac3388a9f14cd 0x78c34d81df149e)) (q (w 0x260c23a80a6864f 0x21c14b8233089e 0xcb2198c4c708b2 0x1a841e483a1064a) (w 0xcc619881a8864b 0x123c01783d30295 0xc7c22f890d0a0e 0xd1c15d88ef089a)))) (q (q (q (w 0x4d2017c4e90d42 0x524572802d07b2 0x105c4698505028e 0x1a841a3802f0a12) (w 0x12d4115402f89d6 0x2b9401683d307b2 0x234c28281470292 0x1a841a38509082e)) (q (w 0xf5c0a4402d89d6 0x2b920a5c67b068e 0x52c3508507052a 0xb4274845f08e6) (w 0xa543de402d909a 0xbc126802d08b2 0x2a2016c84d0cf6 0x36c67f402f852e))) (q (q (w 0x52e46981e881b7 0xbf20f4c49319a5 0xb0a14ac0eb0392 0x1c459542bb83f6) (w 0x8ca0a2c1450292 0x14e194832f00a6 0xb8c19481f30489 0x8320a4c8e311fa)) (q (w 0x74462431f85ca 0x42c18f401d803e 0x894170800e803f 0xa02112c07100f6) (w 0x14c11842818d46 0xcce350830c863f 0xa041f6804d040d 0x45410d8adb057a))))) (q (q (q (q (w 0xa62026c3b107ba 0x7bc3d442078d1e 0x7be350855713fa 0x15e2140c7610b05) (w 0x81c385845f0c7a 0x4342b442998c76 0xaf605a84290a4e 0x117c30d81050d69)) (q (w 0x1a8431b82510af2 0x9bc02643378c76 0x202c19988f2809b 0x11a422085688677) (w 0x155c1b187a4867f 0x18ec405833b08be 0xd2638488128677 0x108408f84051665))) (q (q (w 0x95c529434f8afa 0x23cc16b833686a3 0x213c1a8883b05a2 0x70c43e42d7840e) (w 0x10c30c84c2866f 0x117c2ab85690f4a 0x195c006800911a6 0x15e422f40438cb2)) (q (w 0x155c15e89c086a3 0x31e215ec45d09d2 0xb0c007898f03d2 0x4ee038807b0276) (w 0x7a612881f703d5 0x7ae1dc83610d65 0x972161c1e312ad 0xd5642187df1296)))) (q (q (q (w 0x1fa427a8a3d0115 0x16d444b866f0b62 0x5c407a85170802 0x1a4c1aa82d11682) (w 0x15ec587865e8117 0x94431c81e90546 0x213c0ad827683d3 0x27f42388b9c84ef)) (q (w 0x1b9438a856f08be 0x19ec399851b034a 0x154c35085cd0f52 0x2403b8660834b) (w 0x5540788c1880ef 0xa542e8800e81e3 0xa3c25e84548547 0x2642147c51b02d6))) (q (q (w 0x222462943598d42 0xc4c200862b01ea 0x154c0f1851f0586 0xd862a98b488627) (w 0xd6410483d10459 0x1e942de82610086 0x12e459d829d0aa6 0x133c10d86650c7a)) (q (w 0x154c08d4043810e 0xe243fb411b8d42 0xf2214ec53d0d6e 0x1adc1b482f30176) (w 0x2221bec0a90177 0xdf40e780bb09da 0x99a05dc1490d42 0xe160e3808f039e)))))) (q (q (q (q (q (w 0x1ff205dc0bb1015 0xe844bf81171656 0x1f3c05484fd0556 0x2ec40841178562) (w 0x50431181c7018e 0xac408981490446 0x181434686a11012 0x88e18d88408177)) (q (w 0x44c1e2877f0e15 0x98c0e5824b0446 0x2ee35086050176 0xb1c35e81db135d) (w 0x1a1c342857b0e72 0x44c15886930d42 0x188c0e3859e8637 0xb94062438f8d1a))) (q (q (w 0x1c403d800e818b 0x96c130854c80e3 0x504063837d00f7 0x52435080c500e2) (w 0x172130c2b10226 0x76c4f484d108f6 0x145c163840119a6 0x150c130867b0cfa)) (q (w 0x91c35080a90aca 0x18415881130292 0x28a02ec80b0b1a 0x8cc12f84911306) (w 0x28e03f81cf0a9a 0x45c1f584ad0431 0x213443588670f9e 0xe3c030805d10ae)))) (q (q (q (w 0xac408981490146 0x2024030831b0176 0xe7435b405d902a 0x28e311868d0352) (w 0x3e4025876d014d 0xe841fd88df0ab2 0xda400783c9057a 0x65c115826703f2)) (q (w 0x5ec12080a3039e 0x5240e386230276 0xa7401582b10226 0x524311868d047e) (w 0x278a025c2b10226 0x1f3c13384fd0442 0x1cd43fe8197073a 0xac025884d10d6))) (q (q (w 0x71c06285a507ce 0x524302868d0c46 0xc6c0bd82b10226 0x71415f402b80c2) (w 0x96435b404b80a6 0x1a84062804b0a9a 0x204a029c14900f6 0x1af428b840113d2)) (q (w 0x19f4163832d03b6 0xe3c35080530cf6 0xc6c15881130292 0x205409d802b00c2) (w 0xae388880900ba 0x211c25480310445 0xc60308841107a 0x1c2c029c1c30de1))))) (q (q (q (q (w 0x1a84089877f0e46 0x1e6202ec2630d1e 0xc1203dc10b01c6 0x28e16e82630e62) (w 0x1e643ca80eb057d 0xc0a053c26300f6 0x43c096800f0392 0x148403d80a3014e)) (q (w 0x98c01882dd00ba 0xae01580318d1e 0x21b203dc8db0791 0x1a4c42d87eb06ce) (w 0x14ac01140a38cd2 0x14ec40b8b170047 0x202c5e187d9101a 0xae01580a79022))) (q (q (w 0x1a3c159839900a5 0xc0405e800e80a7 0x7cc38581f90d02 0x14c0a488fd0656) (w 0xac15982dd0d1e 0x152a015c8090d46 0xe343c7845f08f6 0x205c3f78b1701fa)) (q (w 0x14f412080af09ee 0x1a8411f837b0742 0x124422f40bb901a 0xe3403f81cf011e) (w 0x8fc0bd80890152 0x52440580bb0482 0x2bc40482b10226 0x2ee38888110056)))) (q (q (q (w 0xc205ec7190d65 0x2f2018c0a70176 0x202401882b30d1e 0xdac3df402b8056) (w 0x11fc2be84f30c26 0x2a5c24f862d05ea 0x1a5c58b852b0856 0xc61688af10a76)) (q (w 0x1844068815102e 0x41c2d9895c814f 0xf0c1df8c731812 0x2ee1688af10952) (w 0x1efc1e784f30c19 0x205c40688150176 0x47403084f7014e 0x10f2053c02b1016))) (q (q (w 0x13d400a84e308ee 0x2f606e801d118a 0x103a053c0a71021 0x3d41d183c1013e) (w 0x1efc2ce8111019a 0x2ec3ea84dd1242 0x2f4254817b031e 0x218c43288550062)) (q (w 0xc2434b80050a7a 0x1843ab82d1023a 0xac05385211022 0x1adc1d18aca813f) (w 0xfac326860b0c26 0x226c24f848708fe 0x14ec58b80210a56 0x542053c4a9000a)))))))) (q (q (q (q (q (q (q (w 0x1a3c1e086550c16 0x3a05dc1870952 0xe6c387806f052a 0x98c3f787c301d2) (w 0x2fac053817b030e 0x203c40b868f00c2 0xac4068061000a 0x1be408880b013e)) (q (w 0xc458b80230fd5 0x287c39d40238a76 0x34c4418af10492 0x21c418585030f12) (w 0x14416880230fda 0xdc42cc402380c2 0x63428180d31106 0x216c3f18af110fe))) (q (q (w 0x8e011803185a2 0x2f406f82cd0e41 0x14f406b896102da 0x212442987e110fe) (w 0x1bc34b802310a2 0x8e015806105a2 0x140c0b680bd06f1 0x16b45a78af110fe)) (q (w 0x215c426886b0fce 0x184168802310d2 0x8e037802b0d2e 0xac011868f014d) (w 0x205c037805100c2 0x120c44b4023901a 0x11ac30988950057 0x1b24315864d19ee)))) (q (q (q (w 0x150c1d083a3074a 0x8c405406f8a56 0xe1c14040239022 0x13a422989fd0d16) (w 0x1b2c103845f0aae 0x1a8431d868f00ba 0x27e29b834e80bb 0x21145a188431296)) (q (w 0x23dc46f40c58c92 0xda435a40dd8d96 0x187406e83a10792 0x1b2c15881130292) (w 0x20f429d80c481bb 0x37606e88450d26 0xfac2d08a9705d9 0x1d84430857d0842))) (q (q (w 0x21542df853b05ce 0x3742dd875110c6 0x37629e80050c92 0x1743a887190ec5) (w 0x8c06e82630d96 0x52410e808881bb 0x203c40482b10226 0x376011800501ba)) (q (w 0x37406fcb430e09 0x41c43640dd8046 0x30241e580a504d6 0x150c3628b430742) (w 0x1b2c00286490956 0x3ae266845e81c7 0x7bc14b807f032e 0x192405287ff0fa2))))) (q (q (q (q (w 0x38c31d86cb0612 0x1a845a88b43023a 0x29443040e3901a 0x1432480e310aa) (w 0xfac04f40e39686 0x2154430853b013f 0x2d0c071805d10c6 0x17600286970c92)) (q (w 0x38e14b807f01d5 0x17606e805d0045 0x41431e83890111 0x1a8411a86150ec2) (w 0x7bc14b80ea81f3 0x10f440087d300aa 0x192429d8563069e 0xfac31d86cb02f6))) (q (q (w 0x63c18488130a6e 0x3ae34b80f9030e 0x1740028023101e 0x7bc07140f981ba) (w 0x21543fc87cb0c76 0xc2401180f90d96 0x63c0bd800501ba 0x8c06f805d030e)) (q (w 0x31412b87ee80bb 0x95c3fc40c588c2 0xe0405140dd907a 0x2d422f80dd018a) (w 0x1440786cb0c76 0x1fa41a6887e8147 0x1b2c3248b43014a 0x18ec05a845f01d6)))) (q (q (q (w 0x2d0c43040a58062 0x2943f2886302da 0x14f405186970062 0x17400285270046) (w 0x2d4103845e8063 0xb6a051c6cb0c76 0x21545a1853b013e 0xc405185bb10c6)) (q (w 0x1429380230c92 0x202c01180df00ba 0x154c06140239022 0x44c0f540318d42) (w 0xd040a68645092e 0x146c36686e10e66 0xe043dd405d8aa6 0x203a04fc6cd0186))) (q (q (w 0x176011802500ba 0xd52052c2b11959 0x30e35086cd013e 0x3d427a84df18a5) (w 0x100409581250862 0xd042478574818b 0x3762a986cd0dc2 0x1f443f48d2b10dd)) (q (w 0xe84305819f0842 0xc4399837701ba 0x187a018c02300ba 0x6ec1d080470c46) (w 0x1b3437087330d1a 0x1ffc062889681bf 0x11c1e483730fae 0xd0406f83a10c56)))))) (q (q (q (q (q (w 0x1a4c01884f90e66 0x8c030805d0186 0x19ec3d44031902a 0xd041d0862b0116) (w 0x154c04f86cd0e66 0x205403083090d42 0xc602e80230062 0x16fa045c6cd0305)) (q (w 0xd1426e808b04da 0x9401885250fca 0x9da018c05d0046 0xddc04f860b0842) (w 0x62045c6a10aa6 0x9dc02f80c5034e 0x115c346817b0e5e 0x14e43d485750eee))) (q (q (w 0x123c04587f70a7e 0x1b34370834108f6 0x214434986a10aa6 0xc412187e101ae) (w 0x66030802300ba 0x12542ae88a502e5 0x9442a86e10682 0x1f2c0cf80dc8063)) (q (w 0x1f8c2178d2b0ff2 0xe8442e88490062 0x6401288550e66 0x68c38840198046) (w 0x91200cc0190046 0x1dec3b74031855e 0xefc3c4823b0e76 0x5ec03d405d874a)))) (q (q (q (w 0x44c37280a50d12 0x132203dc51b0562 0x30c317851b02d6 0x1ea045c6a10aa6) (w 0x1a842a9840b00e2 0x1645468ca680f7 0xb540df87210dbe 0x337417982f70ce2)) (q (w 0x1a4c03d87d901ae 0x20540ae8247079e 0xddc0f7866680b3 0x21fc14787d70c5e) (w 0x1b4402c808b16a2 0x16635080230032 0x1ee01184a70031 0x1c4403d80591019))) (q (q (w 0x1b4430e86b480b3 0x9141b28b7a80f7 0x6c03d863d08be 0x6e39983410c76) (w 0x6402c807b86d2 0x8a00cc7110046 0x6638880190346 0x1a842a986d10f51)) (q (w 0x6600c880a8047 0xe540cc81c1163d 0x16636783470582 0x2044045c53d0fdd) (w 0x16600c8059013f 0x1b3c04e83950a91 0x22c35080c58762 0x64404881104de))))) (q (q (q (q (w 0x38e1c0845e81bf 0x2d436788130f3a 0x2034030869702da 0x37c40a87d9111a) (w 0x16602c85270032 0xf74030c36310f9 0x1b4c10d83470666 0x153206fc01900b2)) (q (w 0x132075c1490096 0x1a843ef80f98666 0x3e440441078da6 0x154207cc6d30d42) (w 0x2d0c22f87e9181a 0x42e2ec86d30c76 0x5b4087cb431025 0x28c2ec86970216))) (q (q (w 0x203407c8815016a 0x6402c80df0a4e 0x28e522873280b3 0x6600c805902b6) (w 0x231202cc3330035 0x7450b80150026 0x760cc89168027 0x131200cc0190e21)) (q (w 0x2d6365863b03de 0x89c007854315d1 0x294c28e80e101ce 0x3a06fc84d10a6) (w 0x1cc07080e70296 0x14f43f7851d0562 0x65c08b40f98032 0x1ff41b983248217)))) (q (q (q (w 0x37c07c886b0216 0x5ec15880730226 0x6428e8085014a 0x3841988ade81bf) (w 0x4d40e3804b14da 0x11a406f808703a6 0x44c05280730292 0x21435088090562)) (q (w 0x21da025c0190a3a 0x1ada039cc6b1686 0x19ec22f80a588e6 0x37e28785130ab2) (w 0x39c0b7846911a6 0x1474350812d01c2 0x12bc037856481f3 0x3d45a086ff00df))) (q (q (w 0x147435080f9028e 0xd6c0bd815f0d2e 0x3e64058815102e 0x11a4469836901bd) (w 0x4bc07080e70f7e 0x37e28e86a1018e 0x1be34b806f0f85 0x127431583e900ed)) (q (w 0x105c285809b14ce 0x12ec1148cc08137 0x26c57f845f00f2 0x1474042808d00d6) (w 0x1ba03cc10d0286 0x2d041d080790152 0x37c10a80f5121e 0x21407c830909ee))))))) (q (q (q (q (q (q (w 0x205c00c86a10096 0x1bc5c640799016 0x1be40b817b0dfe 0x231442784f3023d) (w 0xfdc01981ad039a 0x2b7c275800f0126 0x150c2878511083e 0x11a40378853044e)) (q (w 0x1e40998197026e 0x3e40af851d0d42 0x205400c80850096 0x1e65a887ee80df) (w 0x2044025806f14a6 0x23635080b480df 0x1e4405409b8612 0x1bc02580190136))) (q (q (w 0x1e45a1848880df 0x1bc0568309011a 0x248a025c0190096 0x1e1c268865308fa) (w 0x1be3498a27077a 0x1bc5c6806d01f9 0xbcc27a853707ca 0xdc51182d509ca)) (q (w 0x4ac124853b01aa 0xe4440b85031106 0x1b602888150fb2 0x1b2037c2ab0825) (w 0x6440584f7085a 0x2b42036c8110096 0x117c35a85570c3a 0x95c17386cb0c76)))) (q (q (q (w 0x1eaa04dc7df00f3 0x155c274853502ae 0x95c31d845f043a 0x26c44180f51012) (w 0x202c29e80510fde 0x1b6025806d1022 0x1fba04dcb430a8d 0x26c0c68079019e)) (q (w 0x12ca039c073015a 0x204403984891686 0x2ada036c04b00da 0xb44080857d152e) (w 0x1cc010887080e7 0x1bbc12486970e76 0xdc07b896d0e42 0x140c095812509b2))) (q (q (w 0x1f640c680d701a6 0x26e04687d680e7 0x2d60398b510612 0x1bac148823b0795) (w 0x15401b80f70a9a 0x4ac0928249035a 0x63406b80d312a2 0x1cc04380b5019f)) (q (w 0x119a039c3090696 0x1cc5a883090136 0xd2c03985cb019e 0xac0df40738612) (w 0x2dac3908ab7090e 0x3dc07d84d90dde 0x4ac09280d3006e 0x254412780d70d2e))))) (q (q (q (q (w 0x1cc405402b90fe 0x16e409240738032 0x1b403988108137 0x12e00c86750096) (w 0xda4012876110c1 0x12e025871080db 0x299a039c6230709 0x91414282890eba)) (q (w 0x72c11783f500e6 0x1c2a05ac083049a 0x2a24195868103e6 0xacc02988e311fa) (w 0x202434786a105ba 0x2512067c04b00a7 0x117c2ab80df88a6 0x1b2c5a182070b06))) (q (q (w 0x386350868f0c76 0x98c0ac853d0dfd 0x64408868f17d6 0x298c39f40f78096) (w 0x3ec50a877b0752 0x47c60983f10c1e 0x1a5c0d380210afa 0x4ac00a80fa81fb)) (q (w 0x1cc01880b48203 0x156407640318736 0x5c2b484f508be 0x49407d841f01ea) (w 0x106c06387730256 0x204c0e583f50062 0x10b43e180510fb2 0x1a3c5f5868f0d42)))) (q (q (q (w 0x32f465d40178116 0x4043bd87270752 0x14ec54b81a701fa 0x15f434b80510fb2) (w 0x3dc00c842d002e 0x33c025868f17d6 0x205a00bc8151022 0x5e025801701c2)) (q (w 0x226c2438a5b0d6d 0xfbc61c40318a6e 0x120400b880a80e7 0x5c33a8018802f) (w 0x38405640178902 0x2192025c04b002e 0x2d601283430baa 0x2182067c04b002e))) (q (q (w 0x941a18b430b9e 0x5e0258017019e 0x66400e890d0289 0x7628e8347010a) (w 0x1b0c0f682890465 0x1a8436784a506f6 0x12e1268347010a 0x18244078019002e)) (q (w 0x2b400240cf902e 0x64067804b10c6 0x26422f404b802e 0x1b3c2a480af10fa) (w 0xb42d38a5106d2 0xeec404808b0ffa 0xd1c042851d0d42 0x203c00c8017003a)))))) (q (q (q (q (q (w 0x1fcc02580b7000a 0x62c3e1401d802e 0x38a015c7d90056 0xb6367879d015e) (w 0x20c248404b802e 0xecc047838d08be 0x6741f0887d075a 0xac1ca86cf03fe)) (q (w 0x10b440b86cf015e 0xae4088815016e 0x27a04cc53d0fad 0x5c02588090056) (w 0x1204015c01d0032 0x203a015c02b016a 0x7401580250516 0x191c602401d8032))) (q (q (w 0xcf40898b5f03e6 0x1a8c00c851d1906 0x312015c0170762 0x276a025c26f0d46) (w 0x2741bd8549027e 0x13e41d886a30d9e 0x5c137802b0096 0xae240801d803a)) (q (w 0x205c01585d50685 0x1644050401d803a 0x1a4c34b88448057 0x5c00e888c8097) (w 0x14640578690803b 0x49204ec6d50aa6 0x15a204fc2f307b6 0x117c11984690886)))) (q (q (q (w 0x2d0420481db01ea 0xf741d0887d1812 0x21c10d84b9072a 0x245418c40a18da6) (w 0x8cc0d681db118a 0xb44042851d0a9a 0x2b404c87e6815b 0x12c10d80870142)) (q (w 0x2641a387d88133 0x5c00e80191012 0x1d410440998e22 0x21c08a854d045a) (w 0xeec19d40758436 0x28600b801d0da6 0x28440781210ea1 0x3aa04cc09901ae))) (q (q (w 0x1a8c042801f0226 0x86c043810704de 0x7400c87110612 0x27a00fc0170132) (w 0xda40bd801f01ae 0xec4137804d07c6 0x1b4c10d80990d46 0x30200fc017003a)) (q (w 0x7c388865d0086 0x5c00e86d30032 0xbbc19b8074803f 0xcd414386d30436) (w 0x7400f85910c92 0xd200bc019002e 0x252c2328a170bbe 0x20ec42388411086))))) (q (q (q (q (w 0x14dc44d4019907a 0x204c58b83eb0542 0x7e29d801d901a 0xfac4ae860d05f1) (w 0x203440980bd0952 0x205c00f880b031e 0x14ec0188564806b 0x33421981108063)) (q (w 0x257427d8a170076 0x1a5c27b801307d6 0x14f401a40438372 0x8f427b85a9006b) (w 0x11da026c8110b96 0x1d627d869d09c6 0x172c11e804d0031 0x6b44c1822e8033))) (q (q (w 0x2f04490807f09ae 0x1a3425480a70422 0x1365a8880d0fde 0x170c2e284250519) (w 0x134405407f9306 0x182c1578bc4809b 0x12a405386551782 0x2d4440687ef0d1a)) (q (w 0x1c74026880b0522 0x5c00c88090b02 0x6616588170fb2 0x10e25482d10085) (w 0x16a400c8a070069 0x204400b880909ee 0x205c028801e8033 0x202a01ac11d1016)))) (q (q (q (w 0x13608e80d300a2 0x161450384f70069 0x5c2d4804d0072 0x1c4400c88091022) (w 0xac415d831e8033 0x16040c081fb0226 0x1a7c3ec8035847a 0x257406382f8809b)) (q (w 0x11941f584a90282 0x2e34409880d0dfe 0x1c41d088170a7a 0x44c15887a70652) (w 0x1343ec8a0709ee 0x204400b81fb0b52 0x213c65881d8809b 0xd419489070d0e))) (q (q (w 0x22b42548113058e 0x2124429884d0fc2 0x7ec184869f009a 0x159a01ac0170032) (w 0xe3c47e846f0d12 0x1e2c1ef85810d1a 0x13600b81fb047a 0x35c038c69d1025)) (q (w 0x13dc51184e5101a 0x49401b80d50612 0x13406b818d0256 0x1e1424d8190810f) (w 0x139427185411a82 0x100c1f5869d00e6 0x21c42b886b10ce 0x1a7c0268a070246))))))))) (q (q (q (q (q (q (q (q (w 0x202c06b801703f6 0x663888019006a 0x203201ac6cd0349 0xd43ec40878bd2) (w 0x30a04cc019002e 0x1b341c1409f823a 0x138405e82690ff2 0x406983bf1256)) (q (w 0xe443f8b510006 0x161404f869705a2 0x640b85a9010e 0x2d0401c80f500e9) (w 0x2d44281805d017a 0x35c462887f049e 0x1a7c2d480c3101a 0x4503811d0aa6))) (q (q (w 0xfac366825c8073 0x281c01c885d10de 0x6400b80990002 0x134000c7111016) (w 0x14a423b864c8073 0xe341bb845f0c16 0x1cd41da862b0fae 0x1ccc1a0835702c6)) (q (w 0xd43f483eb0d9a 0xac4381404d8aa6 0x1fb202ec51b0226 0x154c02e87e3009a) (w 0x972026ca0703f6 0x1dc078407587d6 0x67c04781cf08be 0x1ffc3e8835d071a)))) (q (q (q (w 0x58c1da88fd00ea 0x1b34399834106ae 0x48c0fd855300ba 0x13406b87170d3e) (w 0x5c0fd8039140e 0x202c40680190002 0xac429280628073 0x26f40278029063e)) (q (w 0x40c31f800d0012 0x160411e878b0b86 0x2600b81fb0d3e 0xcbc60b80e70f35) (w 0x1ad433e82b10336 0x9741ae88b70fca 0xfac39a86cd0b7e 0x21942f4800910c2))) (q (q (w 0x7ec01c824310aa 0x1a7c00c80250002 0x7341754001802e 0x9142748929001e) (w 0x3cc346838f08be 0x7dc0fe858104ca 0x147418b4009863a 0x3620e8265010a)) (q (w 0x20c02440198fb2 0x26c39d402980aa 0x30241d283bf0073 0x6b4014823103b6) (w 0x202443f88c5049e 0x6406b82650a06 0xb1200cc00d0696 0x1f6406b89490d3e))))) (q (q (q (q (w 0x7ec15c868700a2 0x3420e82650032 0x1c4400b80011016 0x13ac13f800e8033) (w 0x107401f89cf004e 0x203c013c5190a62 0x9400b800104ca 0xbc13d40018032)) (q (w 0x1b2c2bc845f1302 0x94431b869f0c76 0x139c08286b08033 0xa631b869f0d96) (w 0x6600b80190001 0x2aac31d82d706a1 0x202a017c6370c92 0x1d2421340198032))) (q (q (w 0x1f3414b86650982 0xfac2f181e90956 0x1b045a1854310c2 0x217c42a86cb1822) (w 0x94431b869f004a 0x12600c8001002e 0x9440fd87b70051 0xda42e387be809b)) (q (w 0x76c3db88e501fe 0x312441f8b411256 0x9460883a1009a 0x640008049002e) (w 0xd8200cc0190486 0x6438880498da2 0x17da000c0170002 0x1a7c367829f0726)))) (q (q (q (w 0x7ec16483ab05c6 0x5c40483b104de 0x139403840198002 0x12a41b7404d819a) (w 0x30240b8804d0026 0x1b7458b40138742 0x2964315854318e6 0x1b3c2f4869f1956)) (q (w 0x16a414f85610026 0x642f48001002e 0x4e408880d102e 0x202416486870571) (w 0x40098265083a 0x1584000404d802e 0x29741f0404f802e 0xc5425782910742))) (q (q (w 0x18ac0ed864d0c9e 0x1d0c3058b4b0b8a 0x205c20e869f185a 0xa7c04586cf05a2) (w 0x1774409405d8d2e 0x134027805d00c7 0x4c0008265102e 0x4e3888811002e)) (q (w 0x1b4c2bc863108bd 0x944291404d8c6e 0x4e00080170026 0x1b54174829f1209) (w 0x4c0ad8018809f 0x166c00740018002 0x157c16f81c3043e 0x394387824b052a)))))) (q (q (q (q (q (w 0x4e131839b01d2 0x167c18786ad05f9 0x6634785810396 0x3c12286411931) (w 0xa542af82df0386 0x3a4072870f0496 0x176131869f0736 0x22029c00100a5)) (q (w 0x99434f85810832 0x1fc24e86728013 0x182c5fd864d0c9e 0x2d2c20c862b0d6e) (w 0xe6c34782650d3e 0xd42038c0090106 0x1d631d86cb040e 0xc3c493875b03a9))) (q (q (w 0x8f40e580190e3a 0x1ada00cc68f0b02 0x1004305898b070e 0x11dc1f5895d0b2a) (w 0x1a3c29b853d0b1e 0x19440d681c3043e 0x98c00c8a070026 0x3400080530612)) (q (w 0xfac2d54077802e 0xb7c17f407f8952 0x73c157870b048a 0x8ac148807f0f96) (w 0x1c2c14a407f8d1e 0x1fc0fe81f7001e 0x1a7c5f5807705c2 0x19443478225140e)))) (q (q (q (w 0xc2413180190026 0x5c006800100a6 0x1cc044801c801f 0x1844007801d8af6) (w 0x6450384f70ca2 0x14c1848263001a 0x294c00b80010026 0x3e00b80010026)) (q (w 0x192c375840712b9 0x14e41e683a9032a 0x32c0b48165154a 0xfac453859501b2) (w 0x13c40b2869c80e7 0x14fc29c83eb032a 0x6f40a7806880ef 0x101c242860f03ea))) (q (q (w 0x128400a895d0df6 0x1cc03b83eb0322 0x21ac42b88670ffa 0x4c0078069909a) (w 0x281c08e84f70b52 0xc24131800d0032 0x3e00b800100a6 0x17140fe87650545)) (q (w 0x7434782630b82 0x1a7c254895d0802 0x5c000805d09ee 0x1fe40c3801e8027) (w 0x13dc32886110026 0x98c0068019140e 0x5c000805d0612 0x5c000805d14a6))))) (q (q (q (q (w 0x281c007805d00d2 0x474131800d0032 0x13dc00080170b52 0x29a006c0530612) (w 0x216443787e9031a 0x4e48c8634801f 0x195432686fb0536 0x6629d86b70c16)) (q (w 0x641cd871f014d 0x1a3c254895d0a6e 0x3c00cc5a9101a 0x762e5823d0d1e) (w 0x14dc24f805f1569 0x21743f683eb031a 0x172c007801d003f 0x2044405868f047a))) (q (q (w 0x2e2c0058118803b 0x117c1fe855716fe 0x72c2d1871d124e 0x2e347869f0b02) (w 0x1a3c0078019003d 0x2c408880b140e 0x34293801d0612 0x2e00b800100a6)) (q (w 0x4640e181fd045d 0xcfc0aa862904b6 0x131c22f86b70aae 0xe6c34782650976) (w 0x6b4319400f8106 0xf9c280859307fe 0x1a1c2bd800f0892 0x14c184808300e2)))) (q (q (q (w 0x1a3c20e8265001a 0xe6c00b800b0012 0x204c3e1800f8002 0x5c004868f17d6) (w 0x18c04580010016 0x205c00b800b0012 0x62c25780308033 0xc443fb800f0f92)) (q (w 0x1f6442784db0a7a 0x3427b801910a6 0x2c00480010d1e 0x1d2004c811002e) (w 0x24000800b8c6e 0x44468711002e 0x362a980be8013 0x3e2a9868f0b5d))) (q (q (w 0x203c0048001002e 0x79402d4001804a 0x1ddc3b38a748013 0x179c004862d1466) (w 0x195440a85370a76 0x26d415384a90bda 0x204440b8017901a 0x5dc01940198002)) (q (w 0x2541fb809306d2 0x234c3cf8b2b079a 0x2ba44f28adf082e 0x421c8c790a1e) (w 0x2a4089851d08d2 0x28ca00ec1130872 0x128c51384630f0e 0x15941b8836b0a6e))))))) (q (q (q (q (q (q (w 0x17ac1538a2f0796 0xadc536401f8d26 0xe2c09c817507ea 0x7c0bd807d1782) (w 0x150c2ac845f08c2 0x44c23487ef003a 0x1474000853d1012 0x1c4a00ec8150032)) (q (w 0x17842728d290a56 0x15c1078a23003e 0x4ac441853b14ea 0x1f6402883911522) (w 0x17ac1538025102a 0x642168001003a 0x944078811102e 0x184c228871a8033))) (q (q (w 0x3e44b687d8803b 0x6bc0d980550e76 0xbec2b986ab0746 0x20543f78af11946) (w 0xc2410582d10d2e 0xa9c00c8b510776 0x1cea00cc0010bd6 0x2a444b68a750042)) (q (w 0x35c281818d1106 0x400c8016803f 0x5e40888170e22 0x1a8465183a10d89) (w 0x22c52e8b988033 0xcf43ec83910962 0x30141bd82830512 0x202c40486cf148a)))) (q (q (q (w 0xc63508001002e 0x204a00bc0171015 0x944078709005a 0x203c0188017102a) (w 0xc9a00bc001004a 0x2042016c50f0802 0x6143d44017802e 0x154c35086cd0cea)) (q (w 0x11a018c0170a36 0x193c1e5860b06ee 0x307c399862b0742 0x176c15385530d42) (w 0xc400b880b0002 0xc405180168063 0xc436680188063 0x205c00080170aa6))) (q (q (w 0x1b8200bc711102a 0x9ca00cc6cd024e 0x1adc33d867d0312 0x1f6c315864f0c16) (w 0x18ac2f688108063 0xa9c67683a10fb6 0x31c49c88128067 0x11e35b81790d1a)) (q (w 0x2e343e186ff011e 0x1f6c37e83a10fde 0x17b41af862b0c16 0xa9c2f580170952) (w 0x20441b983690002 0x440480170066 0x20240f8880b101a 0x5c404811306ea))))) (q (q (q (q (w 0x193c1c4890480a7 0x15e31586410d72 0xb9417980c700d5 0x65c575405b859e) (w 0x80410183891656 0xe84048805b04e6 0x28bc676817b1782 0x244305804680b7)) (q (w 0x12a40bd8bc106be 0x204429e87ef162e 0x1e7c05240478bd6 0x14745c1852f0cf6) (w 0xda4023880d083a 0x204429e87ef00b6 0x20240898001002e 0x15642ab845f0a86))) (q (q (w 0x19f4359405380a6 0x202c14f86cf041a 0x2024089801700a6 0x16e3b387b480a7) (w 0xdac13a801d06bd 0xcc25485ed06e2 0x5c34f85a90086 0x42f582a700a6)) (q (w 0x7600b8375101a 0x1bc1c480ef0f85 0xe843ed862b0c82 0x3d44868b410fde) (w 0x14c5a88017003a 0x7640880010bd6 0xbc41d181af0c25 0xd7c1b48ced141a)))) (q (q (q (w 0xb44254804704ea 0x682019c5eb08c2 0x11942f081b9019a 0x10e1688ba30552) (w 0x15c01985891019 0xa9c00b87ef1026 0x156422f854316a2 0x42f580430aae)) (q (w 0x76029801d1022 0xce40585611025 0x44445c83070fdd 0x1b3c5d1853d018e) (w 0x5c34f880b0066 0x14c34b800109ee 0x1f6200ec811003a 0x10e3ed83a11996))) (q (q (w 0x10c2a18051162d 0x415385ed0c56 0xe8407a80308087 0x301c665888306d2) (w 0xc640487d900a2 0x162413885e11025 0x140c1248057144e 0x1441c887ef1996)) (q (w 0x10c018880d0fb2 0x17ac29e82a7002e 0x102018c001003a 0x202c1c880330d9e) (w 0x42f580170062 0x1f62018c811003a 0xc400e8001003e 0xe445d18032803f)))))) (q (q (q (q (q (w 0xc400e80170002 0x7640b8811003e 0x7e00e8035002d 0xa9c6768bf90c9d) (w 0x264c0ad804e8063 0x19d434680310b92 0x1ccc006862b0742 0x5c34f86cd0682)) (q (w 0x7c00085eb003a 0x43be880f102e 0x5e3be880e801b 0x2f6a006c00d102d) (w 0xb7419c80450226 0x94c3128cec803b 0x1c1af80bb030e 0x15cc0f184a9014e))) (q (q (w 0x17ac3478815101a 0xa9c00e804b1012 0x31b2003c00d0002 0x3d401d831905b2) (w 0x7e0f1802d064e 0x14f422f83f50fdd 0x5400f85590aae 0x20543e185730d56)) (q (w 0x147421682a70bd6 0x12c404811d000e 0x17ac5f582a7003a 0x7e006868f0002) (w 0x189c01d81930821 0x28844f481b703ce 0x1aac0f181b10afa 0x17ac40a88130ae6)))) (q (q (q (w 0x7c003842d054e 0x12c404811d09ee 0x400682a7003a 0x7440440079022) (w 0x760068001054e 0xd7c044860b0261 0x17ac34784a9014e 0x117c2398152803f)) (q (w 0x147405c808115fe 0x1f0c00f880d083a 0x42f5868f17d6 0x1e0068007003a) (w 0x204200ec16719d9 0x34446880b000e 0x1f640088808800f 0x193c12a8a4d0042))) (q (q (w 0xe841a98a670c56 0xa9c0288a2f0796 0x3400080070bd6 0x292a00fc53d0023) (w 0xda41d08a670c56 0x440bf8a2f0796 0xa9c003801f0fce 0x3434780010bd6)) (q (w 0x9e424c87ea8023 0x188432785f10fd2 0xda434786b70c16 0x28bc15383cb06a6) (w 0x144408853d0bd6 0x13dc00680110eba 0x202a00fc001000e 0x1f6427b85f10056))))) (q (q (q (q (w 0x7c0068001000e 0x1584405401f9022 0x400887d90be2 0x7c00384f7001a) (w 0x193c13c80128023 0x128c29b86b70c16 0x28bc1b48a250796 0x1a3c2f582a700a2)) (q (w 0x1d74446880b08c2 0x1c00680010022 0x1e408801f0b52 0x1c28d800f0031) (w 0x1d3c1564011801a 0x4452a866d1016 0x1c2ae800d111a 0x37400340118002))) (q (q (w 0x4e0068007001e 0x24fa00cc0110fb1 0xc4c4288801003a 0x1a5c36687330742) (w 0x13dc084401d8bd6 0x78c1e58850803f 0x1b8c383801f145a 0x4a409580b1007a)) (q (w 0x67c19181d100ca 0x17ac0bd87d91522 0x1fdc1538008803f 0x1cb406480d11446) (w 0x2a440338ac70252 0x13dc00f801d101a 0x4400987d902f6 0x340078001000e)))) (q (q (q (w 0x26006888d000e 0x2ac41d83210165 0x1c009800902f6 0xad2007c001001a) (w 0x154180817d1512 0x3d40928129018e 0x1d2c33f845f06d2 0x14c405c8a2f0a1e)) (q (w 0x34007880b083a 0x4c0bd80110aa6 0x1c00c80090a32 0x44145400f8002) (w 0x3c18480070012 0x1be40be81d6803b 0x4a4063805506fe 0x17cc22f80f5024a))) (q (q (w 0x2e4287874b0cfe 0x1074013803f0a62 0x3c18482b5003a 0x154c000800d0032) (w 0x1464009817b0022 0x1ec2006c0070012 0x146420e89930236 0x24006809d0daa)) (q (w 0x1e40b80070022 0x2192004c001002e 0x1e0038009004a 0x13d463e853b07e5) (w 0xc06684e505aa 0x1c60889b48007 0x304457140098002 0x1fba006c001000e)))))))) (q (q (q (q (q (w 0x203c007c80900f2 0x1c5a1800c8023 0x1c29e800e8027 0x3e012880f1022) (w 0x20f44228be11085 0x662ed8814802f 0x2f84424401d8002 0x7e40a8571109e)) (q (w 0x10c42b2848703bd 0xc27a8ab7086a 0x16c3af84e5077e 0x1cec3a0870d1176) (w 0xdc10b81af09de 0x1a5c35582fb03c6 0xb445d383a50746 0x8660888148007))) (q (q (w 0xe8400380010006 0x772013c4f7001e 0x29d401c402b819a 0x401380d7031a) (w 0x9e00783a50746 0x2a0c31d82070eb5 0x4c013802d8d96 0x3112013c3a1000e)) (q (w 0x6bc2cc403189de 0xe8c16882fb0006 0x78c10b8015074a 0xe34b86ab0bb6) (w 0xe8c39b836d0061 0x1dd43fd4031874a 0x6ac1e68861030e 0x540018031049e)))) (q (q (q (w 0x176c35581e3042e 0x1c32480250ad6 0x9c00780010742 0x5608780068007) (w 0x2e8c49983530055 0xe8400980150552 0x9e000800f174e 0x7843758759074d)) (q (w 0x6bc4628217019a 0x2e9c0138239046e 0xc009800f0002 0x94407802d0742) (w 0xe40883a1000e 0xc1d086d106b1 0x42001c711000e 0x1c40883cb030e))) (q (q (w 0x1ad2007c0050006 0x117c30d880b061a 0x2aac541863b0aae 0x3c35080070c92) (w 0x4e6518814801f 0xc0038c11005a 0x82007c00f0002 0xb400380011946)) (q (w 0x1e40444021800e 0x1c1e588111012 0x291440540278006 0x2052013c00f004e) (w 0x1e845a4862b0586 0x1c36580010d2e 0x155c479845e8057 0x1c365863b0056))))) (q (q (q (q (w 0x25c3a382048057 0xf1c1b4802a8063 0x2015c0270006 0x2aac3508a810026) (w 0xb0a009c0070c92 0x223442887a10c56 0x2c00386970002 0xba005c0070026)) (q (w 0x328c40a803100c2 0x1d400380010612 0x2e003800b0d7e 0xac013800f0006) (w 0x3e002880f1022 0x14407800b0041 0x1c03d83c68017 0x14407800f0006))) (q (q (w 0xa3c2e482988027 0x6c5a48b431432 0x1c2a986d100b2 0x1400dc80f0002) (w 0x32007c00f0026 0x26003800917c2 0x360008019001d 0x1ecc55f86790051)) (q (w 0x42e580071686 0x1c00b800d0027 0x3c2f285ef0bb6 0x1b41e340198002) (w 0x3c2f28003000e 0x5a00cc0190002 0x17bc2ed8007003e 0x7e38880010bca)))) (w 0xcc00f0032 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,40),(1,516144),(2,852055),(3,240),(4,127008022970473),(5,468427691855953975),(6,1884208),(7,852016),(8,132496922951708),(9,127008022913129),(10,100),(11,72845713551444316869165110),(12,442416),(13,15100198976),(14,1884265),(15,7046955062),(17,134156593668311),(18,87),(20,1099010815800697015),(22,132505581109300),(24,8892371100948827127849),(36,132506655138007),(38,1085494518219374785),(58,132507124817972),(61,132506252402749),(70,8892299027961693520029),(75,132506655170726),(109,454899300049428509),(111,5192905998786969960358971302215732),(158,134156593717441),(176,2271887397666151295992565701394468),(209,15101255732),(259,140753663270964),(318,596759038729724023150615117876),(420,1026877343580725289),(576,1753192),(693,1085485170691981398),(700,140753462059223),(755,463926291855745065),(797,16174997711),(839,2007092),(900,463926290647785513),(904,214),(938,132506050814004),(944,16175112380),(976,132507124875479),(982,3837377668281373466665),(1094,1581108),(1173,531458844581601318),(1242,126457259827241),(1286,454896551270432809),(1307,15301681193),(1393,126459138875433),(1441,1974501),(1520,1085494519158989001),(1537,114905475432480),(1544,16175128766),(1597,9445818460808205172912),(1672,35665710034617308832768041),(1701,16175128639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2074350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0xda43b08a370001 0x3c0018007078e 0x213c33c813c8043 0x24ac0ed80970b86) (w 0x3c2f285cb0006 0x8400c86970002 0x1c00686370d3e 0x212430b804c8007)) (q (w 0x9e31b8be104fa 0x1c013888d109d 0x9e00085e50bde 0x8400680030e22) (w 0xe00780190612 0x1a006c03110c1 0x204429e80050022 0x179c046883c801f))) (q (q (w 0x4642288430fea 0x19c416983ef02c1 0x660da8a0d0f5a 0x1d422f86bf01bd) (w 0x18ec016868f040e 0x1b2c63d40218d96 0x7c15287d309a6 0x172c2ed8ae3136a)) (q (w 0xa440038001001e 0x2d0c003401f8006 0x41a488148057 0xac2c18021005f) (w 0x12041dd80070d42 0x1c2440a4021803e 0xb4000801f002a 0x203c00f800b0742)))) (q (q (q (w 0x204400280070042 0x1a34014401d803a 0xf0c6018662803f 0x150c22f8d110c36) (w 0x1d43d085790742 0xa44365863b1822 0xc00380218c6e 0x40078697003a)) (q (w 0x2a002c005101e 0x1c00e80051a96 0x5a002c811001e 0x17bc2d480070026) (w 0x2182005c0010bca 0x1c005883f003e 0x2e00085e50b96 0x362d4800d0ad5))) (q (q (w 0x841d0892b004d 0xc2434b800d0012 0x7400380250016 0xc00282130bca) (w 0x42002c8110002 0x16141dd81a301b6 0x192403d80188013 0x1c00487550526)) (q (w 0x154c00a80030002 0x1c0028049000a 0x6a001c025101e 0x21b2004c005004a) (w 0x176c2f2800b1686 0x1c00080090006 0xbc3474001804a 0x1400380231686))))) (q (w 0x1c00280490002 0xe22 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u42 := (R (R (R Z3970 u15 15) u79 79) u106 106)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2074350 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3954,(R u1 Z3 1),(R u1 Z3 1)⟩,Z980,Z1765,Z2689⟩,⟨Z185,(R u85 Z1158 85),(R u37 Z1961 37),(R u121 Z2937 121)⟩,⟨Z528,Z1337,(R (R Z2194 u44 44) u171 171),Z3412⟩,⟨Z790,Z1529,(R u121 Z2516 121),Z3742⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4024,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1022,Z1801,(R u126 Z2796 126)⟩,⟨(R Z377 u136 136),Z1195,Z2017,(R u127 (R u121 Z3037 121) 127)⟩,⟨Z567,Z1373,(R (R Z2270 u106 106) u124 124),Z3488⟩,⟨Z819,Z1553,Z2590,Z3814⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4056,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1062 85),Z1849,(R u127 Z2850 127)⟩,⟨(R u65 Z443 65),Z1225,Z2047,(R u127 (R Z3258 u125 125) 127)⟩,⟨Z612,Z1431,(R (R u46 Z2353 46) u62 62),Z3525⟩,⟨(R Z908 u17 17),Z1614,Z2641,Z3895⟩⟩,⟨⟨⟨Z158,Z4125,Z158,Z158⟩,(R u85 Z1109 85),Z1905,Z2908⟩,⟨Z486,(R u121 Z1271 121),(R u57 (R u42 Z2067 42) 57),Z3318⟩,⟨(R u46 Z681 46),(R u85 Z1475 85),(R u46 Z2439 46),Z3635⟩,⟨Z944,Z1656,Z2660,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3965 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z988 u81 81),Z1773,(R Z2699 u124 124)⟩,⟨(R Z270 u5 5),(R u85 Z1168 85),(R u37 Z1973 37),(R u121 Z2944 121)⟩,⟨(R Z538 u15 15),Z1341,Z2211,Z3425⟩,⟨Z794,(R u126 Z1536 126),Z2551,Z3749⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4030,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1033,(R Z1814 u97 97),(R Z2802 u117 117)⟩,⟨Z403,Z1201,Z2028,(R u121 Z3041 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1388,Z2276,Z3496⟩,⟨(R Z827 u79 79),(R (R Z1579 u15 15) u63 63),Z2594,Z3821⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4067,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1077 21),Z1867,Z2859⟩,⟨(R u42 Z463 42),Z1232,Z2051,(R u127 (R Z3263 u125 125) 127)⟩,⟨Z616,(R Z1442 u124 124),(R (R Z2406 u15 15) u63 63),Z3599⟩,⟨Z923,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2646,Z3903⟩⟩,⟨⟨⟨Z162,Z4134,Z162,Z162⟩,Z1129,(R u37 Z1911 37),(R u57 Z2921 57)⟩,⟨Z497,Z1288,(R u121 Z2102 121),Z3323⟩,⟨(R u46 Z690 46),Z1500,Z2470,Z3642⟩,⟨Z956,(R u42 Z1723 42),(R u60 Z2664 60),Z3932⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3972 u15 15) u79 79),Z35,Z35⟩,Z995,(R Z1787 u33 33),(R (R Z2777 u53 53) u62 62)⟩,⟨Z288,Z1182,(R u101 Z1988 101),(R u121 Z2981 121)⟩,⟨Z547,Z1358,Z2219,Z3441⟩,⟨(R Z798 u15 15),Z1540,(R (R Z2563 u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1039,Z1822,(R (R Z2827 u53 53) u63 63)⟩,⟨(R u1 Z408 1),Z1214,Z2032,(R u126 (R Z3206 u125 125) 126)⟩,⟨Z595,Z1392,(R u101 Z2317 101),Z3503⟩,⟨Z896,(R u127 Z1586 127),Z2610,Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4072,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1082 21),(R u37 Z1873 37),(R Z2882 u184 184)⟩,⟨(R u42 Z472 42),(R u57 Z1239 57),Z2055,(R u127 Z3298 127)⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1446 u124 124),Z2413,Z3604⟩,⟨Z927,Z1638,Z2650,Z3910⟩⟩,⟨⟨⟨Z175,Z4150,Z175,Z175⟩,(R u21 Z1140 21),(R u101 Z1934 101),(R u57 Z2927 57)⟩,⟨(R Z509 u106 106),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u46 (R u42 Z2124 42) 46),Z3328⟩,⟨(R Z719 u110 110),Z1511,(R Z2483 u110 110),Z3651⟩,⟨(R Z962 u17 17),(R u42 Z1732 42),Z2674,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4017,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1013 u28 28) u148 148),Z1797,Z2792⟩,⟨(R (R Z350 u69 69) u79 79),Z1190,(R u101 Z1999 101),(R u57 Z3013 57)⟩,⟨(R Z559 u79 79),(R (R Z1365 u28 28) u155 155),Z2254,Z3470⟩,⟨Z815,(R u126 Z1544 126),Z2581,Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4046,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1046 21),(R (R Z1842 u44 44) u164 164),Z2839⟩,⟨(R u1 Z421 1),Z1220,Z2043,(R u127 Z3245 127)⟩,⟨Z605,Z1423,(R u46 (R u42 Z2336 42) 46),Z3519⟩,⟨Z901,(R Z1600 u79 79),(R Z2618 u179 179),Z3868⟩⟩,⟨⟨⟨Z150,Z4106,Z150,Z150⟩,(R u85 Z1104 85),(R u101 Z1889 101),Z2888⟩,⟨(R u42 Z477 42),(R u57 Z1251 57),Z2060,(R u126 Z3305 126)⟩,⟨(R (R Z665 u69 69) u79 79),(R u21 Z1458 21),(R u127 Z2425 127),Z3611⟩,⟨(R Z934 u81 81),Z1652,(R u60 Z2655 60),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨Z180,(R u21 Z1144 21),(R Z1957 u110 110),(R u121 Z2932 121)⟩,⟨Z516,Z1330,Z2188,Z3359⟩,⟨(R Z723 u110 110),(R Z1524 u62 62),(R Z2487 u110 110),Z3668⟩,⟨Z970,Z1754,Z2680,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3957,(R u1 Z5 1),(R u1 Z5 1)⟩,Z982,Z1770,Z2692⟩,⟨Z186,(R u85 Z1159 85),(R u37 Z1969 37),(R u121 Z2938 121)⟩,⟨Z532,Z1338,(R (R Z2195 u44 44) u171 171),Z3413⟩,⟨Z791,(R u126 Z1530 126),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3743⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4025,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1025,Z1808,(R u126 Z2797 126)⟩,⟨Z400,Z1197,Z2019,(R u127 (R u121 Z3038 121) 127)⟩,⟨Z570,Z1375,(R (R Z2272 u106 106) u124 124),Z3489⟩,⟨Z821,Z1554,Z2591,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4057,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1066 85),Z1853,Z2851⟩,⟨(R u65 Z447 65),Z1226,Z2048,(R u127 (R Z3259 u125 125) 127)⟩,⟨Z613,Z1432,Z2382,Z3547⟩,⟨Z920,Z1620,Z2642,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z159,Z4126,Z159,Z159⟩,(R u85 Z1111 85),(R u46 (R u37 Z1907 37) 46),Z2909⟩,⟨Z488,(R u121 Z1274 121),(R u57 (R u42 Z2070 42) 57),Z3319⟩,⟨Z683,(R u85 Z1481 85),(R u46 Z2450 46),Z3637⟩,⟨Z945,Z1657,(R u60 Z2661 60),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3966 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,Z989,Z1774,Z2753⟩,⟨(R Z272 u5 5),(R u85 Z1170 85),(R u101 Z1985 101),(R (R u121 Z2945 121) u125 125)⟩,⟨Z541,Z1352,Z2214,Z3427⟩,⟨Z795,Z1537,Z2557,Z3752⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4034,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1036,(R Z1817 u97 97),Z2806⟩,⟨Z404,Z1202,Z2029,(R (R (R Z3129 u53 53) u62 62) u63 63)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1389,(R u46 (R u37 Z2278 37) 46),Z3498⟩,⟨(R Z828 u79 79),Z1580,Z2604,Z3822⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4069,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1078 21),Z1868,Z2875⟩,⟨(R u42 Z466 42),Z1233,Z2052,(R u127 (R u126 Z3292 126) 127)⟩,⟨Z617,(R Z1443 u124 124),(R (R Z2408 u15 15) u63 63),Z3601⟩,⟨Z924,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2647,Z3906⟩⟩,⟨⟨⟨Z163,Z4137,Z163,Z163⟩,(R u21 Z1130 21),(R u46 (R u37 Z1913 37) 46),(R u57 Z2922 57)⟩,⟨Z499,Z1293,(R u121 Z2106 121),Z3325⟩,⟨(R Z692 u142 142),Z1501,Z2471,Z3644⟩,⟨(R Z957 u17 17),(R u42 Z1726 42),(R u60 Z2665 60),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z3973 u15 15) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,Z996,(R Z1788 u33 33),(R (R Z2778 u53 53) u62 62)⟩,⟨Z291,Z1187,(R u101 Z1995 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z548,(R (R Z1362 u28 28) u155 155),Z2220,Z3443⟩,⟨(R Z800 u15 15),(R u126 Z1541 126),(R (R Z2565 u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨Z87,Z4041,Z87,Z87⟩,Z1040,Z1825,(R (R Z2830 u53 53) u63 63)⟩,⟨(R u1 Z414 1),Z1215,Z2033,(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩,⟨Z597,Z1393,(R u101 Z2320 101),Z3505⟩,⟨Z897,(R u127 Z1588 127),Z2613,Z3854⟩⟩,⟨⟨⟨Z139,Z4075,Z139,Z139⟩,(R u21 Z1083 21),(R u37 Z1875 37),(R (R Z2884 u64 64) u184 184)⟩,⟨Z473,(R u57 Z1242 57),Z2056,(R u127 Z3299 127)⟩,⟨Z650,(R u21 Z1449 21),(R u127 Z2414 127),Z3606⟩,⟨Z929,Z1642,Z2651,Z3911⟩⟩,⟨⟨Z176,(R u21 Z1141 21),(R u101 Z1937 101),(R u57 Z2928 57)⟩,⟨(R Z510 u106 106),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u46 (R u42 Z2135 42) 46),Z3351⟩,⟨(R Z720 u110 110),Z1512,(R Z2484 u110 110),Z3661⟩,⟨Z967,(R Z1735 u33 33),Z2676,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4018,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1014 u28 28) u148 148),Z1798,(R u126 Z2793 126)⟩,⟨(R (R Z352 u69 69) u79 79),Z1191,(R u101 Z2000 101),(R u57 Z3014 57)⟩,⟨(R Z560 u79 79),(R (R Z1366 u28 28) u155 155),Z2256,Z3471⟩,⟨Z816,(R u126 Z1545 126),Z2583,Z3774⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4050,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1050 21),(R (R Z1843 u44 44) u164 164),(R u127 Z2840 127)⟩,⟨(R Z429 u137 137),Z1221,Z2044,(R u127 Z3246 127)⟩,⟨Z609,Z1425,(R u46 (R u42 Z2340 42) 46),Z3521⟩,⟨Z903,Z1606,(R Z2619 u179 179),Z3870⟩⟩,⟨⟨⟨Z151,Z4107,Z151,Z151⟩,(R u85 Z1106 85),(R u101 Z1891 101),Z2897⟩,⟨(R u42 Z478 42),(R Z1256 u17 17),Z2062,(R u126 Z3306 126)⟩,⟨(R (R Z666 u69 69) u79 79),(R u21 Z1461 21),(R Z2430 u79 79),Z3612⟩,⟨Z936,Z1653,(R u60 Z2656 60),Z3922⟩⟩,⟨⟨Z181,(R Z1154 u151 151),Z1958,(R u121 Z2933 121)⟩,⟨Z520,Z1331,(R (R Z2191 u44 44) u171 171),Z3372⟩,⟨Z777,(R Z1525 u62 62),Z2488,Z3670⟩,⟨Z971,Z1757,Z2683,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3963 u15 15) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z983 u81 81),Z1771,(R Z2694 u124 124)⟩,⟨Z187,(R u85 Z1166 85),(R u37 Z1970 37),(R u121 Z2942 121)⟩,⟨(R Z533 u15 15),Z1339,Z2207,Z3420⟩,⟨Z792,Z1532,Z2541,Z3745⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4026,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1031,Z1811,Z2798⟩,⟨Z401,Z1199,Z2023,(R u121 Z3039 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1381,(R (R Z2273 u106 106) u124 124),Z3491⟩,⟨Z822,Z1558,Z2592,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4058,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1865,(R u127 Z2852 127)⟩,⟨(R u65 Z450 65),Z1227,Z2049,(R u127 (R Z3260 u125 125) 127)⟩,⟨Z614,Z1434,Z2383,Z3560⟩,⟨Z921,(R (R Z1627 u28 28) u160 160),Z2644,Z3901⟩⟩,⟨⟨⟨Z160,Z4129,Z160,Z160⟩,(R u85 Z1112 85),(R u37 Z1908 37),Z2910⟩,⟨Z491,(R u121 Z1277 121),(R u57 (R u42 Z2074 42) 57),Z3321⟩,⟨(R u46 Z684 46),(R u85 Z1487 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3639⟩,⟨Z946,Z1658,(R u60 Z2662 60),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3969 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z990,Z1782,Z2765⟩,⟨Z284,(R u85 Z1171 85),(R u101 Z1986 101),(R u126 (R u121 Z2977 121) 126)⟩,⟨Z542,Z1353,Z2217,Z3428⟩,⟨Z796,Z1538,Z2560,Z3754⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4035,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1037,Z1818,Z2812⟩,⟨Z405,Z1206,Z2030,(R u126 Z3199 126)⟩,⟨Z592,Z1390,(R u46 (R u37 Z2284 37) 46),Z3500⟩,⟨Z883,(R u127 Z1583 127),Z2606,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1080 21),Z1869,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u42 Z469 42),Z1234,Z2053,(R u127 (R u126 Z3293 126) 127)⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1444 u124 124),Z2409,Z3602⟩,⟨Z925,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2648,Z3908⟩⟩,⟨⟨⟨Z164,Z4141,Z164,Z164⟩,(R u21 Z1131 21),(R u46 (R u37 Z1914 37) 46),(R u57 Z2923 57)⟩,⟨Z502,Z1296,(R u121 Z2109 121),Z3326⟩,⟨Z700,Z1503,Z2478,Z3645⟩,⟨(R Z959 u17 17),(R u42 Z1727 42),Z2666,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3974 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1001,(R Z1791 u33 33),(R u126 Z2790 126)⟩,⟨(R Z296 u69 69),Z1188,(R u101 Z1996 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z554,(R (R Z1363 u28 28) u155 155),Z2221,Z3445⟩,⟨(R Z801 u15 15),(R u126 Z1542 126),(R (R Z2567 u58 58) u178 178),Z3765⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,Z1041,Z1831,(R (R Z2832 u53 53) u63 63)⟩,⟨(R u1 Z417 1),Z1217,Z2035,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩,⟨Z602,Z1421,(R (R Z2325 u110 110) u125 125),Z3506⟩,⟨Z898,(R u127 Z1592 127),(R Z2615 u179 179),Z3865⟩⟩,⟨⟨⟨Z141,Z4104,Z141,Z141⟩,(R u21 Z1085 21),(R u37 Z1879 37),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u42 Z474 42),(R u57 Z1245 57),Z2057,(R u127 Z3300 127)⟩,⟨Z651,(R u21 Z1452 21),(R u127 Z2416 127),Z3608⟩,⟨(R Z930 u81 81),Z1647,(R u60 Z2652 60),Z3914⟩⟩,⟨⟨Z177,(R u21 Z1142 21),(R u101 Z1938 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z512,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3352⟩,⟨(R Z721 u110 110),Z1514,(R Z2485 u110 110),Z3663⟩,⟨Z968,Z1750,Z2677,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4019,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1015 u28 28) u148 148),Z1799,(R u126 Z2794 126)⟩,⟨(R Z375 u136 136),Z1193,Z2011,(R u57 Z3015 57)⟩,⟨Z565,Z1368,Z2258,Z3472⟩,⟨Z817,(R u126 Z1546 126),Z2588,Z3810⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4053,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z1844 u44 44) u164 164),(R u127 Z2841 127)⟩,⟨(R u65 Z434 65),Z1223,Z2045,(R u127 Z3247 127)⟩,⟨Z610,Z1426,(R u46 (R u42 Z2342 42) 46),Z3522⟩,⟨(R Z904 u17 17),Z1608,Z2626,Z3871⟩⟩,⟨⟨⟨Z155,Z4110,Z155,Z155⟩,(R u85 Z1107 85),(R u101 Z1895 101),Z2901⟩,⟨(R u42 Z479 42),(R u121 Z1265 121),Z2063,Z3310⟩,⟨(R (R Z670 u69 69) u79 79),(R u21 Z1462 21),Z2435,Z3613⟩,⟨Z941,Z1654,(R u60 Z2658 60),Z3923⟩⟩,⟨⟨Z182,(R u85 Z1156 85),(R u37 Z1959 37),(R u121 Z2934 121)⟩,⟨Z521,Z1335,(R (R Z2192 u44 44) u171 171),Z3375⟩,⟨Z788,(R Z1526 u62 62),(R u57 Z2490 57),Z3694⟩,⟨Z972,(R (R Z1760 u97 97) u106 106),Z2685,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3964 u15 15) u79 79),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z985 u81 81),Z1772,(R Z2695 u124 124)⟩,⟨Z247,(R u85 Z1167 85),(R u37 Z1972 37),(R u121 Z2943 121)⟩,⟨(R Z534 u15 15),Z1340,Z2209,Z3424⟩,⟨Z793,(R u126 Z1533 126),Z2547,Z3746⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4027,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1032,(R Z1813 u97 97),(R u126 Z2799 126)⟩,⟨Z402,Z1200,Z2025,(R u121 Z3040 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1384,(R (R Z2275 u106 106) u124 124),Z3495⟩,⟨(R Z824 u79 79),(R (R Z1577 u15 15) u63 63),Z2593,Z3820⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4061,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,Z1866,(R Z2855 u117 117)⟩,⟨Z459,Z1230,Z2050,(R u127 (R Z3261 u125 125) 127)⟩,⟨Z615,Z1437,Z2387,Z3598⟩,⟨Z922,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2645,Z3902⟩⟩,⟨⟨⟨Z161,Z4133,Z161,Z161⟩,Z1128,(R u46 (R u37 Z1910 37) 46),Z2911⟩,⟨Z496,(R u121 Z1280 121),(R u57 Z2080 57),Z3322⟩,⟨(R u46 Z687 46),(R Z1496 u125 125),Z2469,Z3641⟩,⟨Z954,Z1712,Z2663,Z3931⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3971 u15 15) u79 79),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z992,Z1785,Z2766⟩,⟨Z287,Z1180,(R u101 Z1987 101),(R u126 (R u121 Z2979 121) 126)⟩,⟨Z546,Z1355,Z2218,Z3430⟩,⟨Z797,(R u126 Z1539 126),(R (R Z2562 u58 58) u178 178),Z3755⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4038,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1038,Z1819,Z2813⟩,⟨Z406,Z1213,Z2031,(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩,⟨Z594,Z1391,(R u37 Z2290 37),Z3501⟩,⟨Z894,Z1584,Z2607,Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4071,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1081 21),Z1870,(R (R Z2881 u64 64) u184 184)⟩,⟨Z471,Z1235,Z2054,(R u127 (R u126 Z3294 126) 127)⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1445 u124 124),(R u127 Z2411 127),Z3603⟩,⟨Z926,Z1634,(R u60 Z2649 60),Z3909⟩⟩,⟨⟨⟨Z172,Z4144,Z172,Z172⟩,(R u21 Z1133 21),(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨(R Z507 u106 106),Z1305,(R (R Z2112 u97 97) u106 106),Z3327⟩,⟨Z709,Z1506,(R Z2482 u110 110),Z3649⟩,⟨(R Z960 u17 17),(R u42 Z1729 42),(R u60 Z2667 60),(R (R Z3940 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3977 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1011 u28 28) u148 148),Z1796,Z2791⟩,⟨(R (R Z326 u5 5) u15 15),Z1189,(R u101 Z1998 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z558,(R (R Z1364 u28 28) u155 155),Z2222,Z3449⟩,⟨Z814,Z1543,Z2579,Z3769⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4043,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1044 21),(R (R Z1839 u44 44) u164 164),(R u127 Z2837 127)⟩,⟨(R u1 Z420 1),Z1219,Z2042,(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩,⟨Z603,Z1422,(R u46 (R u42 Z2330 42) 46),Z3517⟩,⟨Z899,(R u127 Z1597 127),(R Z2616 u179 179),Z3866⟩⟩,⟨⟨⟨Z149,Z4105,Z149,Z149⟩,(R u85 Z1103 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2886⟩,⟨(R u42 Z475 42),(R u57 Z1248 57),Z2058,(R u126 Z3304 126)⟩,⟨Z654,(R u21 Z1456 21),(R u127 Z2420 127),Z3610⟩,⟨(R Z932 u81 81),Z1648,Z2654,Z3918⟩⟩,⟨⟨Z179,(R u21 Z1143 21),(R u101 Z1941 101),(R u121 Z2930 121)⟩,⟨Z515,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2170,Z3357⟩,⟨(R Z722 u110 110),Z1517,Z2486,Z3665⟩,⟨Z969,Z1751,Z2679,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4022,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1019,Z1800,Z2795⟩,⟨(R Z376 u136 136),Z1194,Z2016,(R u127 (R u121 Z3036 121) 127)⟩,⟨Z566,Z1372,Z2267,Z3475⟩,⟨Z818,Z1547,Z2589,Z3813⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4055,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1060 85),Z1845,(R u127 Z2849 127)⟩,⟨(R u65 Z441 65),Z1224,Z2046,(R u127 Z3257 127)⟩,⟨Z611,Z1428,(R u46 (R u42 Z2347 42) 46),Z3524⟩,⟨(R Z906 u17 17),Z1609,Z2639,Z3872⟩⟩,⟨⟨⟨Z156,Z4124,Z156,Z156⟩,(R u85 Z1108 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2907⟩,⟨Z480,(R u121 Z1268 121),Z2064,Z3317⟩,⟨Z671,(R Z1470 u157 157),(R u46 Z2437 46),Z3632⟩,⟨Z943,Z1655,Z2659,Z3924⟩⟩,⟨⟨Z184,(R u85 Z1157 85),(R u37 Z1960 37),(R u121 Z2936 121)⟩,⟨Z522,Z1336,(R (R Z2193 u44 44) u171 171),Z3385⟩,⟨Z789,Z1527,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3696⟩,⟨Z979,(R (R Z1763 u97 97) u106 106),Z2686,Z3953⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
