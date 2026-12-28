import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2566788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10940039198) (lf 57349) (lf 57349)) (lf 88858040197222780681601030) (lf 99135754527527676485861384) (lf 2023655)) (node (node (lf 110511187370119) (lf 12214362166) (lf 110511187370119) (lf 110511187370119)) (lf 3288719399) (lf 101553310987325458780586000) (lf 3326217)) (node (lf 99516339658901) (lf 1499191) (lf 1144037465621479582) (lf 3424585)) (node (lf 1302559) (lf 4228243487) (lf 15638241481) (lf 3219847))) (node (node (node (lf 1409359877) (lf 12080930868) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 1695949) (lf 17114833147)) (node (node (lf 95118293082253) (lf 15033983072) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 1531274456746983444) (lf 3227941)) (node (lf 87421443301523) (lf 9076653869361651925158) (lf 55531981545509) (lf 3490133)) (node (lf 6509797401) (lf 1144019321196232862) (lf 13429720636300764741676) (lf 92368640737296))) (node (node (node (lf 7231862348606289805445) (lf 876579) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118005452542083208) (lf 14027432133) (lf 1720444884832075838)) (node (node (lf 936828446616682632) (lf 15772221512) (lf 936828446616682632) (lf 936828446616682632)) (lf 97318457409704) (lf 6510288921) (lf 3522863)) (node (lf 101715094462601) (lf 8254890043) (lf 13208364209916567371846) (lf 3490145)) (node (lf 1466531) (lf 6778593349) (lf 131407143362735) (lf 92369177608216))) (node (node (node (lf 7305658333200028598407) (lf 11275165736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925307) (lf 14966972615) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 126459138850916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661834773) (lf 9224371956933029675162) (lf 3350935)) (node (lf 102814874558611) (lf 103916399665309) (lf 57731273498697) (lf 3309933)) (node (lf 125906229469349) (lf 56630687948871) (lf 1666398940121808946) (lf 10940022812)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087522846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617059377319) (lf 119311039013061) (lf 16577781943)) (node (node (lf 110510650499205) (lf 123157516910646) (lf 110510650499205) (lf 110510650499205)) (lf 7449468967) (lf 123709085556937) (lf 3277079)) (node (lf 810731505810817156) (lf 1396146124410372118) (lf 1585320401323098192) (lf 3195211)) (node (lf 855771350710796430) (lf 69823216705567) (lf 1049465172316979368) (lf 3359103))) (node (node (node (lf 4630683653) (lf 1597475) (lf 4630683653) (lf 4630683653)) (lf 10920688686960707141640) (lf 1695939) (lf 9372081034554964132026)) (node (node (lf 918828892453707908) (lf 15436636262) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719401) (lf 1540279456911376406) (lf 3309863)) (node (lf 100615582834823) (lf 9076653868811560468630) (lf 107598678076773038304280612) (lf 3424599)) (node (lf 204817) (lf 499761) (lf 1067481769849749676) (lf 109960827043856))) (node (node (node (lf 4764803079) (lf 2064547) (lf 4764803079) (lf 4764803079)) (lf 368675) (lf 13758931085) (lf 17114718399)) (node (node (lf 936845489248239752) (lf 15301640278) (lf 936845489248239752) (lf 936845489248239752)) (lf 3959857203) (lf 123709622395033) (lf 3506485)) (node (lf 119307280490633) (lf 16845873339) (lf 13208364209366475784230) (lf 3375461)) (node (lf 55528357437477) (lf 97926681079912863791333380) (lf 1657385143260479568) (lf 13087473688))) (node (node (node (lf 40134925950983) (lf 100067638165556) (lf 40134925950983) (lf 40134925950983)) (lf 4094042157) (lf 16040714383) (lf 3326211)) (node (node (lf 3556941843) (lf 139653278580836) (lf 3556941843) (lf 3556941843)) (lf 11363716799950764785700) (lf 6510321741) (lf 3473729)) (node (lf 1286173) (lf 139100905971885) (lf 57731273269289) (lf 3441009)) (node (lf 125906229436549) (lf 127007083520135) (lf 2023603) (lf 10469531676)))) (node (node (node (node (lf 1597573) (lf 125354929586206) (lf 1597573) (lf 1597573)) (lf 127005875314855) (lf 8560226109437932765320) (lf 1908921)) (node (node (lf 92919001391241) (lf 15772074038) (lf 92919001391241) (lf 92919001391241)) (lf 12819243183) (lf 1008921229322191048) (lf 3408153)) (node (lf 47830836387863) (lf 101717107957927) (lf 1013431976714764496) (lf 3342667)) (node (lf 999903581552427150) (lf 105015911309471) (lf 1007723) (lf 3473791))) (node (node (node (lf 11074084997) (lf 704547) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331913224) (lf 1925339) (lf 16980484317)) (node (node (lf 113810124972175) (lf 2064579) (lf 113810124972175) (lf 113810124972175)) (lf 3288703017) (lf 1777753) (lf 3424553)) (node (lf 819738705199775878) (lf 101717107875993) (lf 1062977070778040516) (lf 3440987)) (node (lf 10625756948515482959888) (lf 581699) (lf 7449927759) (lf 126453501706256))) (node (node (node (lf 10134560903) (lf 100066832859176) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 1695823) (lf 2089213)) (node (node (lf 10134659219) (lf 2064470) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 1794139) (lf 3424567)) (node (lf 7969822186296669536392) (lf 16845856923) (lf 9076870068535266394310) (lf 3539301)) (node (lf 55528894341157) (lf 1026932878649893058) (lf 1657385142991847472) (lf 125354526933016))) (node (node (node (lf 40134926016521) (lf 12080300084) (lf 40134926016521) (lf 40134926016521)) (lf 12685025453) (lf 6510223439) (lf 3482023)) (node (node (lf 1946329093) (lf 139653412798566) (lf 1946329093) (lf 1946329093)) (lf 103916265447589) (lf 123709890977949) (lf 3227973)) (node (lf 86322065875085) (lf 1135011022429847708) (lf 7047028777) (lf 3539313)) (node (lf 1368103) (lf 1646665) (lf 1859795) (lf 123155772080156)))) (node (node (node (node (lf 1335443) (lf 139648580960286) (lf 1335443) (lf 1335443)) (lf 127005875298439) (lf 647245) (lf 8523833435)) (node (node (lf 7379382255801213173892) (lf 13423370312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11745419407) (lf 5973254165) (lf 3244315)) (node (lf 47832447049751) (lf 105015642841255) (lf 15504023779) (lf 3375445)) (node (lf 6509813785) (lf 140200551833775) (lf 2056427) (lf 85771570872336))) (node (node (node (lf 13221601413) (lf 15301640227) (lf 13221601413) (lf 13221601413)) (lf 128104984289447) (lf 7315529805) (lf 210015244730478)) (node (node (lf 927837191354310790) (lf 123158724870216) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288670225) (lf 53332287348809) (lf 3195179)) (node (lf 10330573011789929414664) (lf 12416622761) (lf 1892455) (lf 3318163)) (node (lf 417827) (lf 1728707) (lf 69826438291535) (lf 85772107743256))) (node (node (node (lf 13355835527) (lf 11274993704) (lf 13355835527) (lf 13355835527)) (lf 1433763) (lf 12322920481182758518798) (lf 3162371)) (node (node (lf 12013723795) (lf 15033262176) (lf 12013723795) (lf 12013723795)) (lf 12282388627) (lf 14967087323) (lf 3277117)) (node (lf 10404369013426501156891) (lf 4094124061) (lf 9076870068535266164902) (lf 3457383)) (node (lf 99517413531813) (lf 1630279) (lf 958515) (lf 16912678936))) (node (node (node (lf 84122371432583) (lf 12080472116) (lf 84122371432583) (lf 84122371432583)) (lf 15906218149) (lf 6510223433) (lf 3178761)) (node (node (lf 86321931657363) (lf 17047576702) (lf 86321931657363) (lf 86321931657363)) (lf 846777897163571348) (lf 1135030266232520908) (lf 3227975)) (node (lf 990895282651873428) (lf 8523341883) (lf 128108608659625) (lf 3506547)) (node (lf 56628540153895) (lf 44535120437257) (lf 958565) (lf 15771861020))))) (node (node (node (node (node (lf 155653) (lf 92369580261406) (lf 155653) (lf 155653)) (lf 88859811084653856798556166) (lf 119310502125765) (lf 2023607)) (node (node (lf 110512261111943) (lf 13087719478) (lf 110512261111943) (lf 110512261111943)) (lf 4228259887) (lf 123709085573321) (lf 3391763)) (node (lf 99516071190661) (lf 34638307581975) (lf 1144037465621381278) (lf 3457353)) (node (lf 87421577519247) (lf 8523341871) (lf 15638241449) (lf 3244411))) (node (node (node (lf 2483101701) (lf 12214255651) (lf 2483101701) (lf 2483101701)) (lf 22542605918217) (lf 1679555) (lf 16980599003)) (node (node (lf 112710479126669) (lf 15301640259) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715618958) (lf 1531287651155116052) (lf 3309861)) (node (lf 100615582834835) (lf 9076653869361651925142) (lf 57731139018789) (lf 3539285)) (node (lf 237585) (lf 4228358193) (lf 139104127590605) (lf 98965710602256))) (node (node (node (lf 1105927) (lf 1925155) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 14832771277) (lf 17114816751)) (node (node (lf 7674638247921714299016) (lf 16913072200) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318457409680) (lf 5973286937) (lf 3375413)) (node (lf 119307280507017) (lf 8254906427) (lf 13208364209916567371814) (lf 3514795)) (node (lf 1859747) (lf 4899512325) (lf 1144045712696787118) (lf 98966247473176))) (node (node (node (lf 1122313) (lf 15771959336) (lf 1122313) (lf 1122313)) (lf 1053944579064430754) (lf 16040714439) (lf 3260675)) (node (node (lf 1220629) (lf 15301697636) (lf 1220629) (lf 1220629)) (lf 29140480991253) (lf 1810525) (lf 3375425)) (node (lf 120407060603027) (lf 139100906021045) (lf 57731273498665) (lf 3285391)) (node (lf 125905424130181) (lf 56630687883271) (lf 2056439) (lf 92369446043676)))) (node (node (node (node (lf 1106053) (lf 109961766567966) (lf 1106053) (lf 1106053)) (lf 96218610196615) (lf 119310502109321) (lf 2023641)) (node (node (lf 92919001325701) (lf 125356540198966) (lf 92919001325701) (lf 92919001325701)) (lf 7449600047) (lf 114912724066449) (lf 3293463)) (node (lf 810733704834072708) (lf 1396149973036613654) (lf 15101321437) (lf 3244363)) (node (lf 999886538786652302) (lf 69823216672815) (lf 893035) (lf 3383707))) (node (node (node (lf 4630814725) (lf 1335363) (lf 4630814725) (lf 4630814725)) (lf 10920940892388331929636) (lf 1794255) (lf 16980599021)) (node (node (lf 87420906365063) (lf 1925187) (lf 87420906365063) (lf 87420906365063)) (lf 401455) (lf 188022394642454) (lf 3326247)) (node (lf 100615985488019) (lf 101717107974313) (lf 107598678058756990325784612) (lf 3473751)) (node (lf 6509764625) (lf 175926021685296) (lf 1135037413930401964) (lf 9664380944))) (node (node (node (lf 2617434119) (lf 17046683683) (lf 2617434119) (lf 2617434119)) (lf 483373) (lf 14832738445) (lf 17114587327)) (node (node (lf 1204243) (lf 15435874390) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 15101272217) (lf 3522869)) (node (lf 828746454143238280) (lf 12819325083) (lf 131407277777063) (lf 3391845)) (node (lf 29139809902597) (lf 125907840344261) (lf 1657385143260479536) (lf 109961363914776))) (node (node (node (lf 22541666164741) (lf 12080144436) (lf 22541666164741) (lf 22541666164741)) (lf 7315267629) (lf 1712209) (lf 3350935)) (node (node (lf 1946361877) (lf 15435915366) (lf 1946361877) (lf 1946361877)) (lf 11363716799950764785684) (lf 6510321693) (lf 3522881)) (node (lf 4093878293) (lf 139100905971869) (lf 7047258185) (lf 3457393)) (node (lf 6641602578041397330052) (lf 127007486173319) (lf 2056419) (lf 13087506460)))) (node (node (node (node (lf 1204359) (lf 126454441230366) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 8560262138234951729288) (lf 1777849)) (node (node (lf 110511187435657) (lf 16912924726) (lf 110511187435657) (lf 110511187435657)) (lf 11879702671) (lf 1008921229322190992) (lf 3473689)) (node (lf 47830433718279) (lf 105015777091751) (lf 1859683) (lf 3359055)) (node (lf 253981) (lf 140200551866551) (lf 1941739) (lf 3506559))) (node (node (node (lf 13221568645) (lf 1335382) (lf 13221568645) (lf 13221568645)) (lf 97318121824421) (lf 1053962173398220994) (lf 16980484285)) (node (node (lf 96217938911367) (lf 17046683715) (lf 96217938911367) (lf 96217938911367)) (lf 401453) (lf 6510288983) (lf 3457321)) (node (lf 1253401) (lf 12416639145) (lf 1062977070778040484) (lf 3277149)) (node (lf 1335331) (lf 811075) (lf 7449927727) (lf 15771762704))) (node (node (node (lf 11208302727) (lf 11274838056) (lf 11208302727) (lf 11208302727)) (lf 1417379) (lf 5436465223) (lf 2089185)) (node (node (lf 10403094675) (lf 17046683734) (lf 10403094675) (lf 10403094675)) (lf 12550840499) (lf 8255152219) (lf 3473719)) (node (lf 972878684850667656) (lf 9224227824150620029082) (lf 9076870068535266394278) (lf 3359079)) (node (lf 55528357404677) (lf 918844288368394372) (lf 1657384043480219696) (lf 126454038577176))) (node (node (node (lf 40134926082057) (lf 123157382692916) (lf 40134926082057) (lf 40134926082057)) (lf 15906250925) (lf 53331750395977) (lf 3514795)) (node (node (lf 3557007381) (lf 2064491) (lf 3557007381) (lf 3557007381)) (lf 101716973625493) (lf 139103053766813) (lf 3293509)) (node (lf 103914386137229) (lf 1564735) (lf 13282128667113555558440) (lf 3359091)) (node (lf 30239724216359) (lf 57729259987013) (lf 1859763) (lf 125354795368476)))) (node (node (node (node (lf 1597587) (lf 11274616867) (lf 1597587) (lf 1597587)) (lf 6715398561535624495238) (lf 745549) (lf 8523833403)) (node (node (lf 7379454313395251101828) (lf 704579) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452263) (lf 6241689621) (lf 3178785)) (node (lf 47832446984199) (lf 100617327796375) (lf 8634112179769926238370) (lf 3391829)) (node (lf 253969) (lf 140200551833759) (lf 1941613) (lf 86871082516496))) (node (node (node (lf 11074183301) (lf 15302156388) (lf 11074183301) (lf 11074183301)) (lf 128104447385737) (lf 6241755205) (lf 1720444884832075838)) (node (node (lf 114908697059465) (lf 125357748158536) (lf 114908697059465) (lf 114908697059465)) (lf 401425) (lf 53332287348761) (lf 3244331)) (node (lf 84122774184073) (lf 12416622745) (lf 57731273252903) (lf 3375457)) (node (lf 811043) (lf 1859779) (lf 69826438291503) (lf 86871619387416))) (node (node (node (lf 11208417415) (lf 123156577386536) (lf 11208417415) (lf 11208417415)) (lf 1532079) (lf 14027448519) (lf 3187075)) (node (node (lf 14161207443) (lf 15772418144) (lf 14161207443) (lf 14161207443)) (lf 6863008549520194945170) (lf 14967070931) (lf 3309885)) (node (lf 87421711769747) (lf 4094074925) (lf 9076870067985174806694) (lf 3506535)) (node (lf 95119098552453) (lf 47834058006599) (lf 1007715) (lf 139648178307096))) (node (node (node (lf 92918464454791) (lf 15772057652) (lf 92918464454791) (lf 92918464454791)) (lf 15906349229) (lf 53331750363153) (lf 3211529)) (node (node (lf 99516071190675) (lf 17047715966) (lf 99516071190675) (lf 99516071190675)) (lf 828761849185206420) (lf 123710025195679) (lf 3342663)) (node (lf 990895282651873420) (lf 4228309039) (lf 15638257865) (lf 3252619)) (node (lf 56627600613383) (lf 99135754527527676485877828) (lf 7852564533) (lf 16912711708))))) (node (node (node (node (node (lf 286727) (lf 98966650126366) (lf 286727) (lf 286727)) (lf 88859811120682653817520134) (lf 110514274869385) (lf 17114783975)) (node (node (lf 84122371432581) (lf 109963377180726) (lf 84122371432581) (lf 84122371432581)) (lf 7449485359) (lf 114912858284177) (lf 3178773)) (node (lf 99516339626117) (lf 1396149973036711974) (lf 1843297) (lf 3490121)) (node (lf 105014032031895) (lf 8523341855) (lf 128108474212521) (lf 3342715))) (node (node (node (lf 4630585349) (lf 12215148598) (lf 4630585349) (lf 4630585349)) (lf 26940786663433) (lf 1794253) (lf 16980598971)) (node (node (lf 95118293049477) (lf 15302418532) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 1531287650886516756) (lf 3211559)) (node (lf 87421443301511) (lf 9076626847213796245654) (lf 59930162274341) (lf 3359063)) (node (lf 6509797393) (lf 516157) (lf 139104127590573) (lf 100065222246416))) (node (node (node (lf 1543577607) (lf 1925283) (lf 1543577607) (lf 1543577607)) (lf 8560118009301034107016) (lf 15906513101) (lf 17114816703)) (node (node (lf 936845489248256140) (lf 139651399532616) (lf 936845489248256140) (lf 936845489248256140)) (lf 1466419) (lf 53332287234073) (lf 3391797)) (node (lf 119309428007063) (lf 12819341499) (lf 13208337187768711561254) (lf 3539297)) (node (lf 1351717) (lf 6778626117) (lf 7449976913) (lf 100065759117336))) (node (node (node (lf 22541666164743) (lf 16912810024) (lf 22541666164743) (lf 22541666164743)) (lf 1417261) (lf 13893165199) (lf 3293443)) (node (node (lf 1677893651) (lf 15772450916) (lf 1677893651) (lf 1677893651)) (lf 33538661720085) (lf 6510321755) (lf 3408193)) (node (lf 120407194820755) (lf 139100906021021) (lf 7047274569) (lf 3375473)) (node (lf 125906229502117) (lf 98531217785703672605851654) (lf 2023651) (lf 98966515908636)))) (node (node (node (node (lf 1204357) (lf 10603905054) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 8560262142083443769540) (lf 2023609)) (node (node (lf 110511187370117) (lf 126456051843126) (lf 110511187370117) (lf 110511187370117)) (lf 91277957943850287122137102) (lf 123709085556881) (lf 3326231)) (node (lf 1237015) (lf 11437260579116744491030) (lf 15101321425) (lf 3260747)) (node (lf 999903581552459926) (lf 69823216672799) (lf 909419) (lf 3408255))) (node (node (node (lf 9463472261) (lf 13422362659) (lf 9463472261) (lf 9463472261)) (lf 10920940888539839889416) (lf 1925327) (lf 16980599005)) (node (node (lf 113809185431687) (lf 1925315) (lf 113809185431687) (lf 113809185431687)) (lf 3288703017) (lf 1540279456911376406) (lf 3375401)) (node (lf 100615985488007) (lf 101717107974297) (lf 107598678076771388835266596) (lf 3490135)) (node (lf 794649) (lf 1597507) (lf 1957999) (lf 123154966773776))) (node (node (node (lf 4764917767) (lf 17046986878) (lf 4764917767) (lf 4764917767)) (lf 483363) (lf 15906480269) (lf 140204578824383)) (node (node (lf 1543675923) (lf 876630) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 14564270233) (lf 3359031)) (node (lf 972861642219094152) (lf 16845889723) (lf 128108608413863) (lf 3457381)) (node (lf 55528894308389) (lf 125907571875973) (lf 13577299093589848621104) (lf 10201251864))) (node (node (node (lf 40134925950981) (lf 13087703092) (lf 40134925950981) (lf 40134925950981)) (lf 7315365933) (lf 53331750412361) (lf 3416479)) (node (node (lf 1677893637) (lf 15772467302) (lf 1677893637) (lf 1677893637)) (lf 11363716796102272647188) (lf 6241755165) (lf 3547567)) (node (lf 6241361941) (lf 139100905906333) (lf 7047258153) (lf 3482023)) (node (lf 8412490009117514285188) (lf 927851487757353094) (lf 2056403) (lf 109961632350236)))) (node (node (node (node (lf 1335431) (lf 15771877406) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 8560262142083443769480) (lf 135255501242552)) (node (node (lf 110512261177481) (lf 139650191573046) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 14698569875) (lf 3522841)) (node (lf 47832447000599) (lf 105015777091735) (lf 6913040483) (lf 3293521)) (node (lf 6509813789) (lf 140200551866527) (lf 1958123) (lf 3539327))) (node (node (node (lf 10000375941) (lf 15033172003) (lf 10000375941) (lf 10000375941)) (lf 128104447402149) (lf 1679437) (lf 1139548160517701820)) (node (node (lf 113811198828687) (lf 17047249022) (lf 113811198828687) (lf 113811198828687)) (lf 3288670225) (lf 5973401673) (lf 3506473)) (node (lf 1677910025) (lf 12416639129) (lf 1044961022799544484) (lf 3293533)) (node (lf 303139) (lf 1614019) (lf 8523735119) (lf 16912613392))) (node (node (node (lf 13355786375) (lf 13087604776) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 7449731143) (lf 2072801)) (node (node (lf 14161191059) (lf 125359358771296) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 6241869851) (lf 3506487)) (node (lf 972878684850651272) (lf 1548349) (lf 8781695141208057757862) (lf 3408231)) (node (lf 55528894275589) (lf 1026930679425286276) (lf 1007733) (lf 10201423896))) (node (node (node (lf 79790579942186610048679940) (lf 125356405981236) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12684992677) (lf 5436448841) (lf 3547567)) (node (node (lf 3556941829) (lf 2064619) (lf 3556941829) (lf 3556941829)) (lf 103915996881045) (lf 123709890863261) (lf 3342661)) (node (lf 846763051944411276) (lf 4228341815) (lf 15638257893) (lf 3391859)) (node (lf 56628003282983) (lf 40136939708425) (lf 1728691) (lf 126454307012636)))) (node (node (node (node (lf 873787397950718084) (lf 11275624488) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486285992611741450374) (lf 745551) (lf 8255135803)) (node (node (lf 86321394720901) (lf 1597526) (lf 86321394720901) (lf 86321394720901)) (lf 12819226767) (lf 7852498965) (lf 3244321)) (node (lf 84022336846697872777953286) (lf 105015642742935) (lf 1876069) (lf 3424597)) (node (lf 794655) (lf 140200551768223) (lf 7315693645) (lf 9663963152))) (node (node (node (lf 13221666949) (lf 15435874339) (lf 13221666949) (lf 13221666949)) (lf 6789194545579406164104) (lf 7315497029) (lf 210015244730430)) (node (node (lf 114910844559501) (lf 126457259802696) (lf 114910844559501) (lf 114910844559501)) (lf 97318524493969) (lf 48934106505241) (lf 3309867)) (node (lf 101715094462613) (lf 12416524441) (lf 61029808365639) (lf 3408225)) (node (lf 1351843) (lf 1613893) (lf 140203773452495) (lf 10200834072))) (node (node (node (lf 13355901063) (lf 125355600674856) (lf 13355901063) (lf 13355901063)) (lf 1925295) (lf 16040730831) (lf 3195139)) (node (node (lf 12013756563) (lf 16913268832) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 14967070875) (lf 3211583)) (node (lf 102815008792731) (lf 4094074909) (lf 1908841) (lf 3539303)) (node (lf 125905692598437) (lf 56630687899719) (lf 1007667) (lf 86871887822876))) (node (node (node (lf 110510650499207) (lf 16912908340) (lf 110510650499207) (lf 110510650499207)) (lf 15906218125) (lf 5436416017) (lf 3227913)) (node (lf 99516339626131) (lf 846776247694688404) (lf 123710025097375) (lf 3375433)) (node (lf 8117414155484147122316) (lf 4228309023) (lf 15638257833) (lf 3449251)) (node (lf 56628540203047) (lf 99135754527523827993837576) (lf 958517) (lf 139648446742556))))) (node (node (node (node (node (lf 286739) (lf 100066161770526) (lf 286739) (lf 286739)) (lf 88859811120685952352403462) (lf 119310502125705) (lf 17114783927)) (node (node (lf 92918464454789) (lf 12214517814) (lf 92918464454789) (lf 92918464454789)) (lf 4228243495) (lf 123709085573265) (lf 3211543)) (node (lf 702645114753925252) (lf 1396149973036711958) (lf 6510321745) (lf 3539273)) (node (lf 122606218076303) (lf 69823216705591) (lf 15638012073) (lf 3416479))) (node (node (node (lf 2483200005) (lf 548899) (lf 2483200005) (lf 2483200005)) (lf 57727649128487) (lf 1925325) (lf 17114816699)) (node (node (lf 918828891648401540) (lf 15435874371) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941189333009) (lf 188022394642502) (lf 3227943)) (node (lf 100615985504407) (lf 9076653869361651826838) (lf 107598678076773038304280644) (lf 3408215)) (node (lf 794653) (lf 516145) (lf 139104127393965) (lf 13087408144))) (node (node (node (lf 2617319431) (lf 2064419) (lf 2617319431) (lf 2617319431)) (lf 385069) (lf 15906480325) (lf 17114718431)) (node (node (lf 936845489248256136) (lf 15033172054) (lf 936845489248256136) (lf 936845489248256136)) (lf 3691421747) (lf 15101272265) (lf 3473717)) (node (lf 101715094446217) (lf 12685107355) (lf 13208364209916567142438) (lf 3342691)) (node (lf 29140078370853) (lf 6778560517) (lf 7449976881) (lf 10201096216))) (node (node (node (lf 40133852209159) (lf 139649252048936) (lf 40133852209159) (lf 40133852209159)) (lf 3288703013) (lf 16040845519) (lf 3318163)) (node (node (lf 1946329107) (lf 16913301604) (lf 1946329107) (lf 1946329107)) (lf 11363464594523139899412) (lf 6241869853) (lf 3440961)) (node (lf 981886983952621714) (lf 103915996946589) (lf 7047274537) (lf 3408241)) (node (lf 125905692565637) (lf 127007486189767) (lf 2023635) (lf 100066027552796)))) (node (node (node (node (lf 1335429) (lf 123155906297886) (lf 1335429) (lf 1335429)) (lf 100616656707719) (lf 7969930299079227113608) (lf 1908953)) (node (node (lf 110512261111941) (lf 12214689846) (lf 110512261111941) (lf 110512261111941)) (lf 11879702695) (lf 123709085524113) (lf 3375385)) (node (lf 47830433718291) (lf 105015777091763) (lf 15101305041) (lf 3293515)) (node (lf 999903581552459918) (lf 96114251522628260181950494) (lf 876643) (lf 3441023))) (node (node (node (lf 10000343173) (lf 13423108168) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331929608) (lf 1794243) (lf 16980598973)) (node (node (lf 96217938927759) (lf 2064451) (lf 96217938927759) (lf 96217938927759)) (lf 26941055115281) (lf 188022327394326) (lf 3408169)) (node (lf 711652314142883974) (lf 12416639157) (lf 107598678076773038304034852) (lf 3539287)) (node (lf 794641) (lf 565315) (lf 8523735143) (lf 125353990062096))) (node (node (node (lf 4765048839) (lf 98967321215016) (lf 4765048839) (lf 4765048839)) (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 9408965512754617893054)) (node (node (lf 10109040946669330530323) (lf 1925206) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 3691405331) (lf 123159866572952) (lf 3408183)) (node (lf 972878684850667668) (lf 12550824091) (lf 127008828350631) (lf 3506533)) (node (lf 55528088969221) (lf 125907840311429) (lf 1657385143260282928) (lf 123155503644696))) (node (node (node (lf 40133852274697) (lf 109963242962996) (lf 40133852274697) (lf 40133852274697)) (lf 11879686309) (lf 5436465225) (lf 3449251)) (node (node (lf 3556974613) (lf 16913317990) (lf 3556974613) (lf 3556974613)) (lf 11363716799950764670996) (lf 12839366271999406604316) (lf 3178821)) (node (lf 6241624093) (lf 1135011022429913260) (lf 57731139051561) (lf 3506545)) (node (lf 8412526040113556504708) (lf 1035941177349128326) (lf 2056371) (lf 10469687324)))) (node (node (node (node (lf 1597575) (lf 16912728094) (lf 1597575) (lf 1597575)) (lf 127005338427527) (lf 8560262142083443753096) (lf 2056315)) (node (node (lf 110512261243017) (lf 13422362691) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 119860928987282) (lf 3162395)) (node (lf 47832446984211) (lf 101717107859607) (lf 106993846205060452603936802) (lf 3342673)) (node (lf 253977) (lf 105015642808479) (lf 1925347) (lf 83572547584016))) (node (node (node (lf 11074117765) (lf 15033720928) (lf 11074117765) (lf 11074117765)) (lf 101716705222823) (lf 6241787981) (lf 2089087)) (node (node (lf 927837190414786694) (lf 13422477384) (lf 927837190414786694) (lf 927837190414786694)) (lf 401449) (lf 5973401625) (lf 3522857)) (node (lf 1677893641) (lf 101716973658265) (lf 1062977070777794724) (lf 3342685)) (node (lf 319523) (lf 1630403) (lf 8523735087) (lf 139647641436176))) (node (node (node (lf 11208351879) (lf 109962437656616) (lf 11208351879) (lf 11208351879)) (lf 1925293) (lf 5302181903) (lf 17047716064)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 1558312547454246938) (lf 3522871)) (node (lf 10404224882845128286226) (lf 4094124085) (lf 9076843046387410583718) (lf 3424615)) (node (lf 88255274378863047984037892) (lf 1026932878448541828) (lf 958563) (lf 15771828248))) (node (node (node (lf 79791760533807327459983364) (lf 126455917625396) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11611185293) (lf 6510223437) (lf 3383707)) (node (node (lf 83417800140907063963435012) (lf 17046683755) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846777897163571364) (lf 139103053652125) (lf 3211591)) (node (lf 990878240020267148) (lf 4228341791) (lf 128108608659657) (lf 3424627)) (node (lf 30239321546759) (lf 44535120453641) (lf 1126035161941164210) (lf 10469859356)))) (node (node (node (node (lf 1089541) (lf 12080021539) (lf 1089541) (lf 1089541)) (lf 8486322024707295297670) (lf 12175328519692063703106) (lf 13946306040904549089338)) (node (node (lf 95117487743109) (lf 15033172035) (lf 95117487743109) (lf 95117487743109)) (lf 16040583343) (lf 1531287651155116100) (lf 3178789)) (node (lf 84023517438318590189256710) (lf 7010591510958326464662) (lf 59930162520101) (lf 3473749)) (node (lf 237593) (lf 1144019321196298414) (lf 7315693613) (lf 10939924496))) (node (node (node (lf 13221798021) (lf 15436374118) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034123428) (lf 7315628109) (lf 210015244632126)) (node (node (lf 792713258540826760) (lf 13422649416) (lf 792713258540826760) (lf 792713258540826760)) (lf 97318390276241) (lf 6510288969) (lf 3326251)) (node (lf 119307280507029) (lf 4228358203) (lf 61029808136231) (lf 3440993)) (node (lf 1368227) (lf 5167980613) (lf 140203773452463) (lf 10939990040))) (node (node (node (lf 13356032135) (lf 126455112319016) (lf 13356032135) (lf 13356032135)) (lf 1532067) (lf 14027448463) (lf 3227907)) (node (node (lf 14161240211) (lf 139653010145376) (lf 14161240211) (lf 14161240211)) (lf 33538661834789) (lf 14698569883) (lf 3309887)) (node (lf 120407194837147) (lf 11658617006051033448476) (lf 7047274597) (lf 3342697)) (node (lf 99517145063557) (lf 47833655336967) (lf 811059) (lf 10469269532))) (node (node (node (lf 92919001325703) (lf 139650057355316) (lf 92919001325703) (lf 92919001325703)) (lf 1433647) (lf 6510223377) (lf 3293449)) (node (lf 86321931657349) (lf 846777897163456660) (lf 1144037465621479630) (lf 3408201)) (node (lf 990895282651824268) (lf 8523341879) (lf 128108608430249) (lf 3187075)) (node (lf 56628540137479) (lf 99135754527527676485877768) (lf 2089207) (lf 10603487262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x129a30fc5910c3d 0x129a47ec3dd0972 0x17a419348ff87c2 0xb44191431f863e) (w 0x4140ef82fe864f 0x240e2bf84109203 0x2416040808d0039 0x1d9c3a5c7870e95)) (q (w 0x19dc39284a8920f 0x17f407782ea9213 0x1e2c392490b858e 0xc22487c6fd121b) (w 0x1d6436a85450bbe 0x1cac39686710ce6 0xf742b481f90952 0x24463c586cc8ce3))) (q (q (w 0x93c1c581f30609 0x198434f86bb03ae 0x2432c865f0cb6 0x245615080b69227) (w 0x5e422584d90865 0x17cc2a9444b82ea 0x16bc31d44d98bd2 0x5fc1a38166922f)) (q (w 0x2434347491982ee 0x18f42ee83069237 0x19cc3c786d5123b 0x247e394872d0cde) (w 0x248627e84fb0865 0x248e08c82c7060d 0x72492c4b50945 0x1e22493c0fb0206)))) (q (q (q (w 0x49400e49298f16 0x24b604e892b8242 0x24be25a81190959 0x464498c91f0955) (w 0x21fa49ac4b51267 0x24e643e89378ca2 0x22e249dc5150a81 0x1f3a49ec4cd0996)) (q (w 0x24f649e87cb098e 0x21cc49fc65510f9 0x250e3c587189283 0x129c25089458e4a) (w 0x25264a284a6928f 0x1cea4a5c7870dc9 0x1dcc2f0494d8f16 0x194446e47738cee))) (q (q (w 0x1db4395494f91be 0x244436149518eb2 0x25561cd831e92a7 0x255e303839b0645) (w 0x1cf44acc7870e35 0x25764a6872492b7 0x1d0c3a0495f894e 0x252e4a586c48e83)) (q (w 0x213a38ec77d0e39 0x18f24b0c33b067a 0x84c030496386fe 0x259e343811c92cb) (w 0xbe24b4c1d904c5 0x13343f6496b8bd2 0x25be266886e92db 0xc124b8c44d0c69))))) (q (q (q (q (w 0x16bc31f49738d9a 0xb2431c838e92eb 0x1764173438f8bba 0x17fc46942e785de) (w 0x17663c5876485df 0x180c30a49778ea6 0x1a2a4bdc58712f3 0x1ce438746678cce)) (q (w 0x1a2e127841f0d7a 0x129a4bec2d505f1 0x161c30a497f88ae 0x93c33586be9303) (w 0x260e30383228d7f 0x10524c2c5df0a55 0x1a324c3c4130882 0x9bc131468d8cd6))) (q (q (w 0x262e3c386c49313 0x263639087430d91 0x2646252898f85da 0x22da4c9c5fd058e) (w 0x1db438f4995899a 0x14ac25289978e9a 0x84430485589333 0x26761b582f89337)) (q (w 0x98a4cfc209063d 0x1d0c39043938726 0x268e2fe89909343 0x26960de81bf0481) (w 0x18f24d3c78b0ea5 0x17d419249a98c32 0x188c27045e78bce 0x26ae27984328beb)))) (q (q (q (w 0x1e2235ec6bd049d 0x84c12145d98bb2 0x13824d7c57f135b 0x1b3a0b1c49502c6) (w 0x138636283070cda 0x200640088090039 0x20cc44e892b1019 0x24ae168899c9013)) (q (w 0x267609481230039 0x22da4d8c8b5112a 0x69c3f749b387ce 0x20324dbc0ff136b) (w 0x3e40c487ef0326 0x4f44db801d01a6 0xcd410d82970532 0x5324dbc1bf067a))) (q (q (w 0x1eac40489b98126 0x344ddc1af033a 0x12c43008615136e 0x17c2a684c10f9a) (w 0x27405f49bd876e 0x69c3d587ef137f 0x26f4482801d035e 0xcd410d8299051e)) (q (w 0x18041db8615067a 0x12c42a6805f037e 0x552260c4c10f9a 0x12fc45b49bd80c6) (w 0x1f0c19787c49383 0xcd419d88689387 0xdfc18249c39386 0x3fc07c801c938b)))))) (q (q (q (q (q (w 0x130626089c0938f 0x1b144e0c7870d5d 0x15b4174822b0d8b 0x5524e4c1cd056e) (w 0x1df437349cb81fe 0x111c2d549cd8d62 0x130625984c0939f 0x62423084dd09fd)) (q (w 0x6743dd49d18322 0x27560e2822a93a7 0x19ce339872d094d 0xdfc18289d78daa) (w 0x276e3be872893b3 0x277e25389dd8f1e 0x27664ec85dd12c6 0x1c024f0c19113a5))) (q (q (w 0x1cfe39f89e38efa 0x1b463c7877d0da1 0x197a4f2c63d060a 0x2435d89e78ef6) (w 0x14d413c85aa93d3 0x9e412249eb8a62 0x98a4f6c5ab04e6 0x1c94253436986d2)) (q (w 0x8ac35689ef8cee 0x1df435849f1839a 0x174c11587690d63 0x14c429a859b038a) (w 0xda61b1836893e7 0x279c38549f585f2 0x1b324f3c41f0012 0x25a417d494d929a)))) (q (q (q (w 0x27de16382e892d3 0xbea4fcc77b0e15 0x1e1c37f49fb85a2 0xc4c4f049fd8e36) (w 0x1f6c4ec87c5062e 0x119430a87d90ca2 0xf641db83ed099e 0x17c0f885050c02)) (q (w 0x27861f884c10a9a 0x14ca4ffc5a30a61 0xb1c1824a018b46 0xd941b682629407) (w 0x26ae27b89aa940b 0x742d3803d089d 0x574069843304c6 0x28140bf817b02be))) (q (q (w 0x188c0b14a079356 0x28c04e8433003a 0x14aa0b1c9ab140e 0xd2c1cf49ab839a) (w 0x19a2503c1910316 0xb5407046698cd6 0x14d413989ce8cd7 0xce40f08533048a)) (q (w 0x19b438d849e939f 0xe4413a82629413 0xb4419382fb05f2 0x283616b85f69417) (w 0x1f32507c7410a11 0x1d0c39649e193c2 0x4c2509c6d51423 0x8544e8818f01ae))))) (q (q (q (q (w 0x1eec0b18299052e 0x69c0ce87970f72 0xedc284846b08fe 0x1f5c02f81bf0a0a) (w 0x58e07e897c81af 0x27620c7c901003a 0x185c31e4a1587b2 0x35419185f706e6)) (q (w 0x5e250bc2d901a2 0x18f430b85f701be 0xc8c09587ba9433 0x285c50c8373070a) (w 0x56c0bc4a1785b2 0x28641c287bb1437 0x1f442b689f09433 0xef4315853113e3))) (q (q (w 0x38c06a84a50bee 0x285c4e185fd1432 0x19dc38c81f105b2 0x1ca4337878f0e4a) (w 0x1f1432887db094e 0xadc0df87d7140a 0xec29a89f0942f 0x73411549f1807a)) (q (w 0x17da50ec56d1433 0x18ac219817d09be 0x14d429885a3006e 0x28743e883cd143f) (w 0xedc4e1831113e2 0x1f143eb81f107b2 0x288e16b82629443 0x1f4429885a5143e)))) (q (q (q (w 0xf641db89f1143a 0x24aa50fc7d7140a 0x287c3e14a25820a 0x288430a8403144a) (w 0x281415b8a17003a 0x1f1410882150f82 0x138c27587b9142a 0x19dc356873b01ae)) (q (w 0x19443ed84a70e4a 0x7c40df83b70fb2 0x1f5c2a7854d00be 0x27843e587cd07ce) (w 0x35e1ec86010982 0x28124f0c37f1405 0x285422587c5042a 0x128c07181a70f72))) (q (q (w 0x129c39286770e32 0x19443ed84ff09ba 0x7c40df8505076e 0x1f3406b84610fae) (w 0xc9a225c3d90982 0x13763e287c31386 0x1f12225c44b0fb1 0x17dc3c782d112c6)) (q (w 0x1ca426d86230cde 0x1f343ed84a709fe 0x17f43e187d90ca2 0x19be23083d90baa) (w 0x9e420384030081 0xadc31a89f1014a 0x137400e82630c2a 0xb5c18887c1140a))))))) (q (q (q (q (q (q (w 0x85418c831b05b2 0x188c3e285f70422 0xfb427f8a1509b6 0x1f6432887db0f9a) (w 0x112c27184eb0f72 0xedc06b84610cde 0x6fc282860107b2 0x153c2a6805f03e2)) (q (w 0x128a06bc7d70982 0x100e2fe84eb01e6 0x86a225c0a10185 0x98a11bc28f046e) (w 0x284c18444db8c4e 0x1c12337c4a909bb 0x27c635a87298e86 0x15c423c822f07fe))) (q (q (w 0x19d434a4a15856e 0x285e1e0849e8d2b 0x2250fc0eb0fc9 0x25ca32fc6610cbe) (w 0x252425146618cee 0x25ce4e0871a8cef 0xff24e0c71b0945 0x5740c64a218ade)) (q (w 0x28860398a20944f 0x28a643783c110e9 0x28ae44583c11109 0x6fc10a8a230645) (w 0x28be01f83d4945b 0x17da518c2d105ed 0x19d435b4a33869a 0x1b5e33a86d68d6f)))) (q (q (q (w 0xb5400e4a35860a 0x28e61068262946f 0x1cc23c857107fd 0x3bc16382ec9477) (w 0x1b2e33a86ca947b 0x28c24f4c9e9049d 0xcbc4fd4a3f83ca 0x290e23c83fa9483)) (q (w 0xc1235dc6bb049d 0x1cc1fe4a458bbe 0x1c2e385841e948f 0xd861b3836104c5) (w 0xbfc17c81df146d 0x17bc1a48968946f 0x1db43b549698b32 0xf042b583fa8ed7))) (q (q (w 0x239c32888e89493 0x293623c8a489497 0x2872527c74b0dfd 0x19d43b84a51856e) (w 0xbe233ac6eb0ba6 0x9d417c4a538076 0x17f407782ec94ab 0x29663b6870294af)) (q (w 0xb6a50fc0ef143d 0x27f425240dd81ba 0x29761978a3094b7 0x14ca52fc32f064d) (w 0xef42524a618b4a 0x18f2532c53514c7 0x25643484a678bba 0x29ae274849e94d3))))) (q (q (q (q (w 0x196632d86590011 0x27020c7c339031d 0x6b406b465b8cda 0x1fec27584a281af) (w 0x27062b688e68cdb 0x129a536c76d0d65 0x1b2c52b4a6f87b2 0x136e2cc84da94e3)) (q (w 0x295e0da81b914ad 0x10ca539c65b0d9d 0x27643fe4a7582be 0x6fc11b4a778fce) (w 0x29e620187fc846f 0x283253dc5dd0c71 0x105a53ec2630c56 0xda451b4a7f88d6))) (q (q (w 0x28de0df820d0672 0x6fc10d82d113e9 0x8341b0818e93eb 0xe6c327418f837e) (w 0x2a0e08689d09503 0x2a16182830906e6 0x26ca34bc77f0d2d 0x56c070477f88f2)) (q (w 0x21fc4ec887081c3 0x270c19d887d0ca2 0x4cc26083d903e2 0xef44f949b381ae) (w 0xadc2b8887507f6 0x84437e884f1492 0x276439288690f16 0x194443f84a708f2)))) (q (q (q (w 0x7c44b7887d10e2 0x1854260854f07b2 0x35c2a686011366 0x1c406387a4950f) (w 0x2144544ca1500c6 0x1eda545c9d9110a 0x28540318071018e 0x2a2c4628867151b)) (q (w 0x1c406387aa9517 0x265442c8a1500c6 0x85432884cd1516 0x7c451b89f5051e) (w 0x116c21684c107b2 0x185426683ed08ca 0x6fc493854d0c02 0x28de1db80d700be))) (q (q (w 0x1c4545c0c70f69 0x21941478a1500c6 0x2a3e0df81f10436 0x63c548c1a70ff5) (w 0x17c1db83d9151e 0x125a0c7c8c30982 0xd2419385f70246 0xbe413a8263068a)) (q (w 0x63c16882151482 0x11945438927146e 0xfb4216842b08b6 0x6fc4d98615099a) (w 0x153402f83b70c02 0x19da0c7c0d70a9e 0x1fec079892789d6 0x234427c81790bfa)))))) (q (q (q (q (q (w 0x1414312834906a2 0x26ce1de89ea89f3 0x2922493c5fd124d 0x1d3c2974a378dfa) (w 0x1cac2534a878e86 0x1c0e381876d151f 0xf042b78a9387f6 0x26cc2b88a92952b)) (q (w 0x153c1ec8a9511ce 0x2194468854d0982 0x21406049b38422 0x230c23c89b2952f) (w 0x17c1db83ed0842 0x298424b8a7c9367 0xf4c01f800d0a66 0x125c2fb43d187a2))) (q (q (w 0x7ac16b800d14fb 0x14d431585a504c6 0x3cc493462b8a62 0x2a6646487f3124f) (w 0x1f8c4b684791529 0x1c450a4927924e 0x21644ca87ab12db 0x27c54c8927152b)) (q (w 0x17dc27c8263014a 0xb401a814b0636 0xd619a81bf03e2 0xc6418d89d102cd) (w 0x5fc31685f705ae 0x6fc50289c702ea 0x2a6204fc05f076e 0x2a5404f8167924e)))) (q (q (q (w 0x3424b8035152e 0x1854232845b0a0a 0x10841e8862b0ca2 0x7c41ec83351366) (w 0x35c02f83ed0856 0xb7410882150982 0xedc2a6854f031e 0xe8201ac1bf0c02)) (q (w 0x294204fc15b02c2 0x1dfc4648a4913e2 0x5861ec899510b2 0x285418cc19d1005) (w 0x13e60ce880a8637 0x62c0a580630636 0x5840b389c7013e 0x267400e82d90646))) (q (q (w 0x19441e8862b006a 0x85416e81bf1366 0x1194230842b0842 0x17c1db83ed0c2a) (w 0x13040c782110a9e 0x153430081f107b2 0x205a01ac0d7066a 0x133430a409f833a)) (q (w 0x153406b833502c3 0x10b41f641678c02 0x17c1db8167006a 0x27845268884806b) (w 0x1db43a186d30e0a 0x59e52886b30d6a 0x1b3418dc78b0d59 0x21444ec885887a3))))) (q (q (q (q (w 0x24449680c08c57 0x29dc3d2862d940e 0x6740d381af100e 0xf640df81f113b2) (w 0x1eaa359c637076e 0x6bc40687ef0c5a 0x6fc359819d034e 0xfb4232845b08c2)) (q (w 0x83431b805f076e 0x18b601a80d70982 0x1ace4ec8a891109 0x30c4f9803907a5) (w 0x1c40b387ab1192 0x1dfc50a857100c6 0xf6415b86b3116e 0x119422d8421076e))) (q (q (w 0x18b410d862b051e 0x15341ec81bf03e2 0xd40c784c10a9e 0x59e02f83b707da) (w 0x2062315c38d1269 0xb1c5018a8506fa 0x43450388188c5b 0x1d0c39684ad125e)) (q (w 0x22541ec862d0daa 0x14140f8820d11a6 0x1ace01a818f0982 0x86c433828f1519) (w 0x7c432888c50d66 0xd426083d9037e 0xfb4232845b08c2 0x59e0b3805f076e)))) (q (q (q (w 0x14141ec89d70c59 0x26fa316c89511a6 0x26ec3f787ab011a 0xedc4db81a7035e) (w 0xcf410d82370532 0x185402f81bf006a 0x180406b84cd0a9a 0x24c49680be8d67)) (q (w 0x6bc40387a513a2 0x29dc28283b7033a 0x1c943c587190806 0xf6435989d9094e) (w 0xa6414b82370c5a 0x194402f81bf0436 0x18042668615067a 0x63c01a81670a9a))) (q (q (w 0x59e0f884c101ae 0xf640f889d911a1 0x56c0c4462d9126 0x4640a68817120a) (w 0xf640f8866f021a 0x6fc1db805f138e 0x116c0318a8a8d67 0x230c1f68a1512da)) (q (w 0x219414c82970d66 0x185419e82370436 0xedc1ec81bf03e2 0x130406b82c700be) (w 0xd444986010a9a 0x8de0b388d1031e 0x3740ad864514f9 0x205c0c5819102ba)))))))) (q (q (q (q (q (q (q (w 0x1194337810d0232 0x13341f6842b08c2 0xf640df81f1046e 0xb1c16e805f076e) (w 0x130406b862d11f6 0xd444986010a9e 0x2a440b388d1031e 0x24c0a9403582ce)) (q (w 0x59e069818a81af 0x17da0c7c0e30945 0x19ba11bc351069e 0x25742844351821a) (w 0x1536031814a8983 0x27454b454f821a 0xd1e1a3836e8c5b 0x133419e809702a9))) (q (q (w 0xc3450984ac8d67 0x1c1619d86148d9b 0x21c23bfc27506e1 0xbaa482c7c3096e) (w 0x119453a492792a6 0xedc4908191031a 0x24b632a88fa9243 0x1c12497c03511be)) (q (w 0x1adc11549358996 0x25b63c5874892bb 0x19444cec65311b9 0x24be01a892f1367) (w 0xc8a4dbc3850c79 0x14a24ddc335024e 0x133a4e3c2ed0bbe 0x1cc11749f387ce)))) (q (q (q (w 0x190253ac571149b 0x4ba320c5410bb6 0x1f9a00ac019002a 0x11f41ff4a7781d6) (w 0x2a162d7863894fb 0x1742544c96d0f11 0x1df43c74a8b8bb2 0xe8412a82c0951b)) (q (w 0x9541d042c18522 0x14642ab4a9584a2 0x4ba54cc6010aea 0x100254dc00d0016) (w 0x294c52e49fd93fa 0xf042524a5385a2 0xc6c3924a9d8bf2 0x12ac4a284a2953f))) (q (q (w 0x2a8e2c086149543 0x25442564aa5898e 0xbda554c547154f 0x2aae12a82d303da) (w 0xc92556c7870ea9 0x170a557c05d00be 0x25dc2a04ab188c6 0x243c1fe4ab38b96)) (q (w 0x2ade28c8552956b 0x2ae6263857b0c29 0x172c55dc77d0ed1 0x1d942e84abd8eae) (w 0x2af655e8542957f 0x12b2560c05302a5 0xf7425a8925128a 0x55401882fa9587))))) (q (q (q (q (w 0x241c2e54ac58206 0x1d0c3ad8544958f 0x12b4366872d0bbe 0x1cb61fb85d08d9b) (w 0x1d5a3a1c9970a4d 0x250c3c44997951a 0x1d663b687588f13 0x129238dcaad0e35)) (q (w 0x250e1f88a29096a 0x272a18dc31b0ea5 0xf642ad4753811a 0x1c82546c1f10b5a) (w 0x1db43a64721950e 0x54c017814e8e9b 0x18042ba86148edb 0xbe41a2877e950f))) (q (q (w 0x40417f477f85f6 0x1c0655d8700955b 0x1c423e84010ba6 0xa8e05782a29577) (w 0xd4a564c2150641 0x27742554acb82ba 0x14ac4b6872493bb 0x14541ee83c1095a)) (q (w 0x25b614889888e4b 0xbda4c4c0550aad 0x11f42004acd8be6 0x2b462f982fa959f) (w 0xc92334c6690011 0x2bc0c84ad38432 0x2b5e1a283a095ab 0xbea1c9c3990725)))) (q (q (q (w 0xa6c1904ad983d2 0xc9c14b832495b7 0x18941318add85a2 0x1c041ff4adf8bc6) (w 0x1c0623e85af0ba2 0x2b22570c5150a85 0x18241934ae38c12 0xc9c56e8ad695cb)) (q (w 0x295652a82fa95af 0xc7a573ca5b07f9 0x2342574c1f106e6 0x1bb43754aeb8caa) (w 0x2bb61b983208dd7 0xe5c18f82990321 0x2bc61c9832695df 0x1512579c03702fd))) (q (q (w 0x26da57ac3dd0a2a 0x282c56b4af793ba 0x2b5e16882f915ba 0x2aa2578c60715e1) (w 0x1ed2554c5af07ba 0x15c05f4af98572 0x3542fb4afb80a6 0x4c005810695fb)) (q (w 0x2c0602d832095ff 0x151c581c9970c7d 0x12aa582c3dd0b5e 0x1df43ab4b07896a) (w 0x2c2632a87d88eaf 0x129a585c5190aa1 0x1c8424f4b0d87ba 0x12b41ec840e8e43)))))) (q (q (q (q (q (w 0x107c4fc86f0961f 0x49c4ab46f18792 0x46444949f985a2 0xf044734b11902e) (w 0x9dc0f64b139186 0x11a448a4b15806e 0x2c560de8b14922b 0x18a216dc1c105b5)) (q (w 0xedc1f745998b32 0x146e1dd851a87df 0x125a1f6c3b707d9 0xed41eb44978772) (w 0xf4e1da83d287af 0x86a1eac3b507a9 0x6fc10f421b837e 0x8760df821c843f))) (q (q (w 0x16a22e1c5950b85 0x164c2d545a98b26 0x7b60de81ec8b57 0x7ba0f5c1bd03d5) (w 0x180c52f41ef837a 0x28be1da8a2e8c53 0x27e206ec34f01b9 0x6f44b6434f865a)) (q (w 0x27e62ca8ab092db 0x8122d0c58b0b41 0x6dc1004205836e 0x81e0db82068403) (w 0xf22101c1b70405 0xec41f243c9875e 0x145e2c7851687cb 0x26ba0ebc1b503ad)))) (q (q (q (w 0x21344d849af8106 0x28f62fe8a3c9363 0x129a529c32f14a5 0x180c4dd4a5f8966) (w 0x2ac63008ab89377 0x25ea55cc56115e9 0x131451d497b8666 0x19de2598676898b)) (q (w 0x27b2516c6091459 0x97c55549ed8b26 0x2aae15c8aba9477 0x2aa255dc5651609) (w 0x2b745054aa98aca 0x1c062b287009417 0x244a1c7c2c7071d 0x19940044913836a))) (q (q (w 0x197632e80088ccb 0x33a004c6630011 0x1ae412740cf8d06 0xa36360828c849f) (w 0x107a331c709083d 0x1c3c20f46838e1a 0x107e388841e8d73 0x135a22cc71308b1)) (q (w 0x1d1c28b44d78e62 0x1b063ba85e08a2f 0x1782384c7770bc1 0x1e1430f45e18ef2) (w 0x187e3c1861e8e1b 0x33a22cc78b08b1 0x1e1c36040cf8f0e 0x1c263be87088d83))))) (q (q (q (q (w 0x1972146c6ed0519 0x1e04127465d8f02 0x198e3c08662849f 0x1a8233ec77b0cf9) (w 0x1dec35346a18ef6 0x1bb63bd86f88d4f 0x1a0a004c7630011 0x1ce433f46838ec6)) (q (w 0x1bce39c86f28cff 0x1cd237cc7390e29 0x1ce4332470f8e72 0x1ae639c86b88ccb) (w 0x1a02355c6e10d55 0x22b400e46818dc2 0x10a6214801c8dc3 0x721dcc3b90039))) (q (q (w 0x20a400e43b5876a 0xeb61d6801c8e23 0x721dbc3b70039 0x108c00e43bb8776) (w 0x10be217801c8847 0x72389c8550039 0x226400e4715914a 0x1cd6458801c8e63)) (q (w 0x7239cc8b50039 0x220c00e4747913a 0x1dd6454801c8ec7 0x723bbc7c90039) (w 0x21b400e47799142 0x1df63d3801c8ef7 0x10ca00ec7eb0039 0x44219401b8036)))) (q (q (q (w 0x5e00b84328023 0x146a219c8450dc1 0x70406e451b8386 0x1b860d9871081bb) (w 0xeea1d6c82b0759 0x6ec28b41c38386 0x145e40e87128777 0x1cc2388c83b0e29)) (q (w 0x212439a4713905e 0x1cc642687388e2b 0x1d8a39ac8330e8d 0x20fc3ba4739904a) (w 0x1d8e3df87768e8f 0x1dea3bac8370ef1 0x1e7c3be47779042 0x763f0801c8ef3))) (q (q (w 0x27223bdca2d063d 0x15c4555477d8bf6 0x1e0e2c189ce8f03 0x271a392c5610e49) (w 0x7342974785839a 0x7344c282e88f0f 0x1e7e1ae87fa8f17 0x1e9e16582c913d1)) (q (w 0x1f2617382eb0396 0xbec52a803103d9 0x262c3a5878a8fd7 0x48c1da478b8bf6) (w 0x46418348298252 0x18242ab484586fa 0xc1a436c21110ab 0x22663ca88838dae))))))) (q (q (q (q (q (q (w 0xb0a44ec77f0641 0x9bc0f748a18522 0x84c2bf89af0482 0x29541b882f8914b) (w 0xbea313c5ef0c4e 0x260a454c1e105aa 0xf7443b48ad8726 0x16bc43b48b190de)) (q (w 0x23a41e088c4916b 0xe141be88949307 0xb440ef82fa930b 0x179c10783b8938f) (w 0xb1c49389228bcf 0x48c28b492786fa 0x48c3bb49c98252 0x1d3429449cf8252))) (q (q (w 0xa7405f4a2d8d8e 0xec17b4aab8522 0x28ee51d82d315eb 0x2c1617f8b1502fd) (w 0x8c258bc4790801 0x17e424f4b198d6e 0x25642524b1b92b2 0x7d40fd89e8963b)) (q (w 0x2c860f8822a963f 0x28ee1698a3b05f1 0x14542d781f90a85 0x11c423b841e9647) (w 0x16a42f78634964b 0x2c5405080a305fa 0x7e45704b2782fe 0x2cae1698aca9653)))) (q (q (q (w 0x2cb62c5858d0b95 0x2cbe0db81b50455 0x1682598c4e5083d 0xc1a2d0c6b90ec2) (w 0x139424f4761859e 0x2cd62d685d09667 0x174a59bc38d0c7d 0x17741824b398a4a)) (q (w 0x186c274868a9677 0x18fc31e85090b6a 0xf042004b3d9352 0x7dc1844b3f80e6) (w 0x4400b87309683 0x2240644b4391f2 0x166c2e44b45813a 0x14542d78540968f))) (q (q (w 0x4424280c89693 0x2fa5a5c09d0112 0x18f25a6c0ab0142 0x14a441c43898712) (w 0x18ea5a7c1b50376 0xc125a8c283050a 0xa8a5a9c2cd070e 0x1a3420f42a3872e)) (q (w 0x2d5e2c7852896ab 0x6fc2ca829b06d1 0x2d6e2ef854496b3 0x2d760db81b50459) (w 0x2b825afc04d0a89 0x2d7a142c2850502 0x10fc2974b5f8096 0x39432f4b618876))))) (q (q (q (q (w 0x163431c4b638e16 0x10fc2934b658b22 0x2da603983fe96cf 0xed25abc58b16ad) (w 0x1ac1184b6b807e 0xdcc31e4b6d839e 0x2dae0de8b6a96df 0x2dc62c5858f0a4d)) (q (w 0x6c00880170e69 0x1cfc2004b73919e 0x27364e6822e8e7f 0x24725bac6250c69) (w 0x14a248ec9111252 0x16b431c4b7784d6 0xdac0f68a3096f3 0x294c0f64b7b944a))) (q (q (w 0x5ea5bec32f1462 0x1b5c3ae4b7f89c6 0x198633086ac9703 0x2d0e47c801b1685) (w 0x18fa5c1c7950c7d 0x60c0604b858b5a 0x2e26231864e970f 0x2e2e0e081bd05ed)) (q (w 0xc1a39fc73f0a11 0x29fa5c6c6e31222 0xf5c2094a7f877a 0xdfc48e4987930e) (w 0x154414d821a923b 0x165c28d4b8f8aae 0x1054019840c8a37 0x2e4e1eb840c9723)))) (q (q (q (w 0xbe24eac6b113a9 0x2e041854af595ea 0x29ae4ac8a6a9703 0x170a564c3971591) (w 0x268424f4b9588ba 0x7f4182474f8e9e 0xf641fd4b9786f6 0xebc1fd88969733)) (q (w 0x8241904b9b8762 0x15444978552973b 0xfb2497c5ff0c6e 0x12aa5cfc05d08c2) (w 0xb40544ba18232 0xbe2054c0c5018e 0xa7405b4ba38202 0x13ec14ec18d0316))) (q (q (w 0x1b043c64ba58856 0x2ea60498154974f 0x54c07c80810a2d 0x145e3a989c9029e) (w 0x18fa4e4c4cb029d 0x18245694bab8f26 0x2eb63b585d095a7 0x2622380c3dd0e01)) (q (w 0x2140aa498980a6 0x2ec648684aa975f 0x54a5d9c90d11f9 0x2ede03c8bb5824a) (w 0x5525dcc38512e9 0x14d25ddc14f00a2 0x1bbc1e44bbd95a2 0x29540f646ef8cb2)))))) (q (q (q (q (q (w 0x186c3454bbf85f6 0x18fc31e84550b6e 0x2f064868929094e 0x28262fc83c11411) (w 0x154a390c3c10e41 0x2eaa01ac551006a 0x23f42d78bc39422 0x2f1e1cb89ba978b)) (q (w 0x219a50bc5f9142d 0x2140a54bc98ca2 0x14642984bcb81fe 0xa3c05f4bcd8aea) (w 0x2b6a057c21b015e 0x86454c4adb853e 0x180c5808628979f 0x269c55c4b0185a2))) (q (q (w 0x15d428c803497a3 0x25fc22c4bd38c02 0x116648685b507b6 0x12a44bfc9510a81) (w 0x2f564a885448953 0x26625ebc5d90b91 0x14542b08bd98782 0x1bc38045618bf2)) (q (w 0x2f6e147821c80df 0x18ea5eec6fd07fd 0x1d0c2524bdf932e 0x28fe1b38a3e8e87) (w 0x17425f0c10515b1 0x157c2944be38576 0x6e41824be58a2a 0x4542564be7836e)))) (q (q (q (w 0x2fae28c85f697d3 0x22ba4e5c08b1395 0x17f42524bed8caa 0xdfc48f4bef81de) (w 0x45432888b317e3 0x2fce1d884bb17d2 0xebc1d8855d1485 0x19444574bf594b2)) (q (w 0x16b45e94bf79166 0x292431f88a317f3 0x2f1452c8793114e 0x2ff64c682ea97f7) (w 0xcdc5ffc1e105fd 0x300e22f81909803 0x7aa602c0f305d5 0x2e445c94c0784f2))) (q (q (w 0x220e441872e9727 0x226a4c0c33d1301 0xebc4d54c098966 0x25743a849ab8766) (w 0x302e365875092bb 0xbaa606c33b05f1 0x52a607c7730d86 0x265c2a04c118122)) (q (w 0xecc1d885af122e 0xec425f8a42932f 0x159c4cb4a43875e 0xdfc5818540932f) (w 0xec432888b30b5e 0xf4c29a4c138766 0x2fd45474c159402 0xec42bd88970972))))) (q (q (q (q (w 0x214c2b689aa951f 0x1c1419e88a310d6 0x4542d687c717a6 0x258c48f863f0baa) (w 0x28443a5879306fe 0x2a3c30086150e4e 0xebc5f749ab94be 0x2fd636b89c497df)) (q (w 0x265c2a485dd0eba 0x7e41d983b10b5e 0xdfc31f499786fe 0x13344c04c178b5e) (w 0x306608681529303 0x305c3c789db095e 0x1b0260bc33d0762 0x4340a64c1b858e))) (q (q (w 0x307e28c8534983b 0x1292610c4fd0a21 0x1d645a44bfd97fa 0x30961bf83069847) (w 0x1852613c27b0b55 0xadc2e84c298afa 0x214c04b8c169857 0x304c5e28567112e)) (q (w 0xdfc300860b114e 0x18dc32b8bf30f8e 0x305e4408bed113e 0x214c4cb89ab114d) (w 0x1f1c1d88615067a 0x227c31b865717e6 0x265e60b888117da 0x1cac508847917f5)))) (q (q (q (w 0x12c426684a7112e 0x304c45349ab8762 0x26ac4cb855d151e 0xdfc32b8bf30f8e) (w 0x22045f6889f0c6e 0x15944878b9a9103 0x225c23c84b911fa 0x22064408bf6932f)) (q (w 0x226a547c6d71705 0x25c3f548819102 0x2e6e53481389707 0x9025f9c0810299) (w 0xcd430a4bf78426 0x304e0f8822e97f7 0x14c260bc2d10649 0x2202603c535180e))) (q (q (w 0x8441204c2d866a 0x4a40408152985f 0x220461689789863 0x19544cb889e92f3) (w 0x1604453889b115e 0x220419a8979150e 0x14640f1853492f3 0x15742b888a710a6)) (q (w 0x227c44b8a43132e 0x1cac52c84cb099a 0x43425883b1095a 0x48c1d6889b12f2) (w 0x1dea1d6c8810252 0x2204455882b0726 0x30b413c8534985b 0x220419a8575179a))))))))) (q (q (q (q (q (q (q (q (w 0x26aa616c519075a 0x226c13c877b06e6 0x15d45e68535113e 0x25e445583350996) (w 0x22cc28c8881075a 0x265c44d43ad985a 0x229c26584cd113e 0x290a1d6c979075a)) (q (w 0x228c1d8856b0e06 0x308c39549798966 0x22cc2bd84a7114e 0xec445786510c2a) (w 0x12cc44086031146 0x18524cbc979112e 0x13344cb89ab8aba 0x22043018979112e))) (q (q (w 0xb8c36043ad875a 0x220419a83ac85c7 0x2fb444f43ad9136 0x84419243ad875a) (w 0x2fb4604889e92f3 0x290e521889e9813 0x3024611c3b1094d 0x29645f68a429813)) (q (w 0x226c44b8c090e56 0x290c26689969487 0x265e5f6889f1136 0x1334301858117f5) (w 0x2204521899717db 0x220430189ab132f 0x290e61788529357 0xf54517856f0066)))) (q (q (q (w 0x15741d688811146 0x133444b8565114e 0x290a1eac9971356 0x2204019803f0ae2) (w 0xa7c13148a38aba 0x774192831f05ae 0x2204455882b0422 0x22ac2b888529157)) (q (w 0x20a41e984470a66 0xf545e985191146 0x227c44b8565114e 0x15744d584cb099a) (w 0x22044158603132e 0x3ec17d43ad875a 0x25c0a943d583c2 0x542415c4c91053))) (q (q (w 0x9dc0f548979706 0x220419a83ac9147 0x229e3038a80875b 0x27ea455c32b05f1) (w 0x9024cbc32b03c2 0x27ee2bf89ab811e 0x28be46184b511a1 0x2592521c3951655)) (q (w 0x28c0bb49658156 0xa542e14a8189ea 0x78416982f69657 0x30261f08a5e9707) (w 0x582616c6090641 0xfb42aa41618c02 0x28363048a0c9867 0x30d61c3838b0d15))))) (q (q (q (q (w 0x9d461bc03f03d5 0x21b261cc5330a62 0x6743cd4c3b8a32 0x6b44e94c3d835e) (w 0x98c5028b74987f 0x3a407a866896eb 0x5c00d87629883 0x59a621c7d70022)) (q (w 0x122400b416781a2 0x4542554c458906 0xbc11e4c47921a 0x1e9c1754c498076) (w 0x312e0818a548f4f 0x75a61dc5791875 0x1994350811b1682 0xf92350c6bd0d76))) (q (q (w 0x19444234b4188a6 0x15ac2954c4d9096 0x16b45e988390782 0x6ec0da837f0c7e) (w 0x1b5c3ca86cf0e96 0x313c2ea8962989f 0x1b5450888fd107a 0x313e62686d70f2a)) (q (w 0x46436a8a11160d 0x28442554c519246 0x6ec0dc84b30bc2 0x210c0d98ad68bc3) (w 0x16d45aa4c538c06 0x18e427484e5023a 0x1cec3c7850912c6 0x6e43b987090bc2)))) (q (q (q (w 0x209c0dd8007000a 0x208a2f0c19d1082 0x142456b874517ea 0x6dc2fe849d103e) (w 0x38c42181b30372 0x2d7440d449d8c6e 0x20e41fa83f31876 0xfd61ec8a17093e)) (q (w 0x20e41c28b8517a5 0x166c343852d023a 0x13a424d86350cc6 0xba41aa83f509c6) (w 0x208c41e8c53103e 0x271452f88fd0956 0x1d2c486892908b2 0x1b5c35b86cb12b2))) (q (q (w 0x6dc3a2873d0e76 0x6d400380050372 0x38c42088270376 0x178430c86170c6e) (w 0x27c4200400588f2 0x304440d857116ba 0x6bc0a5879d00c6 0x127400285090936)) (q (w 0x1334416883108f2 0x4cc25886130c16 0x532002c0e3108e 0x1b4c536822900c6) (w 0x206c41182b7138a 0x6e40db833d066a 0x38c002814f036a 0x19544234005989a)))))) (q (q (q (q (q (w 0x160028007906a 0xdfc48886e30755 0xfd60dc81b7138a 0x12aa24ec19d0ffd) (w 0x313c416452d8966 0x284429645e1899a 0x6e40db83090daa 0x49c4118831000e)) (q (w 0x67441a4007821a 0x1c3ff88470caa 0x2a9c55c4005800a 0x1e3c31e400787ba) (w 0x31244e3452d8e12 0x20f425e80068c17 0x161c2be8839105a 0x1ef412188310b06))) (q (q (w 0x4340db812900a2 0x1c2632a88348c27 0x48c3a2c1970f79 0xcbc30586130dc2) (w 0x1b840818ad88c17 0x1d1416881290246 0x64c3ef4613865e 0x1ffc305861316f6)) (q (w 0x2b741cb82970522 0x182e197860304a2 0x1c22309c34d15f9 0x20d2370c7bd035a) (w 0x1d163ef8655034e 0xbe43a281010dc1 0x6cc421860b06d2 0x2ee20d9c32f05a2)))) (q (q (q (w 0x49c24e460b9252 0x195441a81ad0f7a 0x31220d9c1b30c52 0x2a9c2a2449d84e2) (w 0x1e761b989ba8e8b 0x14aa0d9c1b3108d 0x40c4e347df8782 0xbc12047ff8656)) (q (w 0x85455b484383be 0x2ade1ec8060954f 0x298226ec4dd0955 0x2c0c2a14ab983ca) (w 0xdfc5aac5af15fb 0x27120ddc1bb036e 0xdfc0dc81b7151e 0xd7a5aec1b31046))) (q (q (w 0x26a40d386b90db6 0x27141fa86d70f2a 0x93412481b9036e 0x20d416e8841104e) (w 0x6cc411837f0caa 0x16d45a785c70b3a 0x2d742d68bd31072 0x2f9a124c655106a)) (q (w 0xdfc12487510dae 0x6ec41e81b31046 0x6cc41186511096 0x212c1bf89e48377) (w 0x208c0dc81b70ca2 0x6ee0dd85d50366 0x178425581150f79 0x20d419c86151062))))) (q (q (q (q (w 0x1b54508855d0caa 0x1e544ba883d0c02 0x6dc0dc89c50dae 0x6ec0d9882306fe) (w 0x1ef426687048493 0x206c2b8882d035a 0x25d441e86010492 0x6dc4e286d70f2a)) (q (w 0x157432a88350372 0x6cc411837f0376 0x20c20d9c6511096 0x6cc32a88350966) (w 0x6ee22383d28367 0x111c4f642498066 0x30ca126c5330a6a 0x211a1fac55508b6))) (q (q (w 0x118c1f641b38366 0x1fc0a545e18aa6 0xccc30a46db8252 0x30ec41c48278c06) (w 0x143de4841907a 0x6d40dc8a5705da 0x6e60d9881f0bfa 0x2e540778a630821)) (q (w 0x2a645f682150f7a 0x18c41e882d17a6 0x15742b385711072 0x2874114882307b2) (w 0x26844f08a5f165e 0x1b24488890d14da 0xadc0dc86c30d8e 0x207c2fe81b5036e)))) (q (q (q (w 0x211a0dac84b0366 0x23f442046e18dc2 0x180c4c0882d0782 0x297c252882307b2) (w 0x244448689a113c2 0x6e400286c30d92 0x6cc40f85fd036e 0x212c0da881b0dc2)) (q (w 0x211c32a8651106a 0x211c2598708800b 0x180c5fd4005800a 0x6d630c86c08367) (w 0x2a9a0dbc453094d 0xb5c56541b98c12 0x1c261de8bcc8dc3 0x104a3dec98d0945))) (q (q (w 0x22c0aa481b87b2 0x208e01f83d2903f 0x3740af85990bed 0x123c5a24599846e) (w 0x160028830905b 0xeea1d6c3ad0f8d 0xcbc58043b38766 0x1f1e5f783ac8777)) (q (w 0xd2418c32b138d 0x182456440358c02 0x20e63008bea906b 0xf520b0c57b02c1) (w 0xcc436d43d5866e 0x20f62b38b228db7 0x1e1a420c55f1691 0x188431347878bf6))))))) (q (q (q (q (q (q (w 0x1c9625a87248c4f 0x2c72423c00b1149 0x15bc59f484b8bfa 0x16862c585a0914b) (w 0x1e124e3c4b51551 0x10ac28147858bf6 0x17942ac45018a02 0xb541ea45038aaa)) (q (w 0x15562b18b2887ab 0x211a2acc5f90e49 0x130c45247258106 0x11662378458908f) (w 0x2296209803d130d 0x1a46208b31093d 0xfec1fe847308da 0x13a420f4473800a))) (q (q (w 0x17ec2954a5789ca 0x1292553c515039a 0x2d7c4f442e385c6 0xba4141833f019a) (w 0x280c184822b05da 0xb1c36b86b70d96 0xba2141c00503f2 0x1b2c141822b04d2)) (q (w 0x9a60fc82c70d6e 0xa2c141c6610455 0x15540fc8563050a 0x2d7c0668664850b) (w 0xbb429583090052 0x1ab44c5874b1222 0x220416385fb0d5e 0x158c0e685150602)))) (q (q (q (w 0xbb2330c00503f2 0xb1c36582690042 0x14a2134c3011102 0x9a613487510b8e) (w 0x1af4330822d0456 0x14540fc85630bf6 0x16340e682c7050a 0x9a2142c0050aaa)) (q (w 0x8ac2aa858d0bf6 0x14540fc8563045a 0x171e0ea82ec84d3 0xf04330c9fd093d) (w 0x1437749e9896a 0x12946208a568ddf 0x27f600285fd142e 0x17ec1768c0b0a55))) (q (q (w 0x19942db86bc9553 0x177416582c90c72 0x142cf852505da 0x2b262c1823e8a4b) (w 0x1502522ca450a85 0x2c0628a854187ba 0x17da58ec1150271 0x205a591c6210c0e)) (q (w 0x1f6444988fb069e 0xcdc5d1434f90fa 0x1fc10782409653 0x4c005810a965f) (w 0x43c1f089e68217 0x279e00284ab094e 0xc22598c3dd0959 0x3da59fc117059e))))) (q (q (q (q (w 0x3de00286590d0a 0x140a342c103175d 0x46c07b4b458b7e 0x17425a4c115022e) (w 0x1e125a7c2810512 0x9ac2d04b5d8e96 0x22aa135c5c90ba2 0x2e341d548ab85a2)) (q (w 0x47a5bdc37f058e 0x47e18383050096 0x1a2a545ca8b0c7d 0x14ac294843d0b3e) (w 0x186431c443d800a 0x2e8e37d83e4971b 0x1f2259ec0051679 0x1458f47c9800a))) (q (q (w 0x19660028658963f 0x1972004c0050011 0x14334465d800a 0x197e002865e8cd3) (w 0x1af2332c0050cc9 0x1435f46bd800a 0x1aee00286ba8d7f 0x1a2a127c005049d)) (q (w 0x145b1468b800a 0x2ebe0028bc096c7 0x1e9a5e0c0051869 0x1462047a7800a) (w 0x1600286a097cf 0x1a8603f820f0485 0x2fae2be858311c1 0x18545f7c6011119)))) (q (q (q (w 0x2443d84bf5904e 0x1aa41014bfb8fa6 0x199435e4c0b8cca 0x30d626c83249867) (w 0x154a620c33502c1 0x313628c82110af2 0x912627c0ef0f89 0x107a629c587012e)) (q (w 0x8241924c5597ce 0x18d45ba85e30bde 0xc94104826296eb 0x315e2f185ef0c4a) (w 0x14542d7855f15f9 0x316e32c867898b3 0x1a8e0eb86650d45 0x2a2a62ec09102a5))) (q (q (w 0x11e42e84c5f88f2 0x2f6628a8bd898c3 0x6c00880170ee9 0x19a420f4c6391b6) (w 0x334026845318cb 0x12ac2848029078a 0x1d04251849f094e 0x1e3c3c9895913b6)) (q (w 0x310a014c5f90f1a 0xfea229c4f709e6 0x1f62236c46d07b6 0xbb2633c4e30c6a) (w 0x23c3b14c69839a 0x31ae2bf89af0486 0x31b61218031047d 0x17cc2f4857f0aa5)))))) (q (q (q (q (q (w 0x28e60df8a3898df 0x1a8a638c4b70955 0x1a8e17482eb004e 0xf741ef8be70765) (w 0x259e32e896698e7 0x3da195c32b1461 0x8245114c75819a 0x180c18f83231447)) (q (w 0x288c4564c778666 0xe4c3274a23863e 0x17f41ae8c048c9f 0x31e61df8c64980b) (w 0xc1a4bcc60912f1 0x14ca63dc2c7022a 0x164c21385311046 0x182462644278b2e))) (q (q (w 0x31f602a83ec9047 0xc1a63fc1cd0461 0xf922a7c2310a9e 0x552376c70b0dda) (w 0x280a640c15301a2 0x3bc09c4c8383f2 0x321e34a8138990b 0x1dba644c5df0a81)) (q (w 0x9b41424a0f941e 0xb1c64182e9070e 0x1ab44d389111316 0x734357874b0a52) (w 0x14a2142c5630a2a 0xa14115495d92ba 0x29ee53d82ea9917 0xba2646c3dd07f5)))) (q (q (q (w 0x73416382310d8a 0x19a45d146c58bf6 0x323e32a88f49747 0x30de2998c370a61) (w 0x95e2cb859304ae 0x12aa2c9c0ff0295 0x1640c84c91822e 0x4840a74c9380ba)) (q (w 0x16c5604c9581f6 0x323e64788da9583 0x53407f80f9076d 0x326626383ec992f) (w 0x132464dc12702a5 0x49c18f4c9d812e 0x138c24f4c9f8662 0x328e02e83ee9943))) (q (q (w 0x23d2652c37b0d15 0x212c3aa4ca78ca2 0x252e4a583aa9953 0x322a655c1270741) (w 0x158c0fc81cd0bf6 0x32b604984149917 0x32be16482cb163d 0x12b262dcc5b00ed)) (q (w 0x10ca658c3e30236 0x272c2194cb381f2 0x304265acc81176e 0x62a65bc0f90242) (w 0x52c0b881890c96 0x5c605581250182 0x2762325cb5b0609 0x17a417b49d983f2))))) (q (q (q (q (w 0x32e6039823096b7 0x14da65dcb1f0455 0xeaa119c2390466 0x16cc345423986f2) (w 0x32fe18d8ae0997b 0x243c5244cc19432 0x11e41ee88fd11ca 0x109e25988c1084e)) (q (w 0x1db406980810865 0x20540c6814f02a6 0x276c255810d0232 0xe7c1bf863f0f1e) (w 0x133430a86031122 0x98412e84b3084e 0x165401a88ed0b5e 0x10c421684ff0b2e))) (q (q (w 0x236c32888f9119e 0x322c47242618caa 0x218c12b887b056e 0xcd419e833b1122) (w 0x23b432888f904c2 0x165432a88db006a 0x226431f42578b2e 0x109e5f884aa84c3)) (q (w 0x12ee25d8431822a 0x236c12b81ad0fad 0x7c44f042578caa 0x224633286a890f7) (w 0x142212bc25711e9 0x150244cc4790972 0x293c1fd48e592ee 0x32d2645c52717e3)))) (q (q (q (w 0x1ecc40a87f90122 0x6bc0ce81a70fae 0x183c32a88db035a 0x218e47a825710c6) (w 0x2edc3a98c810865 0x1ecc40a87f90126 0x1f5c0d7819d034e 0x10ce12b860f035a)) (q (w 0x236e2cf859d0d15 0x49c0a7876d1965 0x2edc1f6855b0436 0x165c216825d0b2a) (w 0x218c11082570c1e 0x1ecc0d687d70866 0x1fe40ce8815035e 0x95c2c48601034e))) (q (q (w 0x97621988630442 0x16bc6308bb30ec9 0x157412e857511da 0x230443182b704ae) (w 0x329c47c88cf0866 0x277c542425d991e 0xba2219c3dd085b 0x9722cac1cd0bf6)) (q (w 0x212a12bc2570c22 0x8c212ec0ef0782 0x4e2156c1c9055a 0x14aa2cbc10f01ca) (w 0x197a3d9c1cf078e 0x19a23ebc6bb03ee 0x1aea3fcc10f0226 0xde435e467d8cfa)))))))) (q (q (q (q (q (q (q (w 0x16bc2a348158706 0x230607c8a1a90c7 0x2a14467c5db0a85 0x22c2c948ed8b5e) (w 0x23d608d865e8b27 0xa2e143828b0a85 0x2608f80090d11 0x103a344c1f70cc9)) (q (w 0x1af247cc3bd08d6 0x3f43884a1b8392 0x5ac1d54c8f820a 0x329e08d866882d7) (w 0x127a659c8150c7d 0x13ba5b3c3c516ce 0x13ba399c6830e66 0x2d042534cb5883a))) (q (q (w 0x330e027822c9683 0xc94304860711e1 0xd6c0e882e6998b 0x33261d28a66998f) (w 0xb4466281bf15e1 0x1dd2665c257065a 0x2954666c21901f6 0xb446658cc51896)) (q (w 0x331646b88df065a 0x1dca665c0810e29 0x134c5c683e50a7a 0x24aa1f2c929083a) (w 0x3192196c101065a 0x225229ec3c307b6 0x1dca667c7fd065a 0xc08e4cd18682)))) (q (q (q (w 0xeb452b86f10d1a 0x25d208ec4e50876 0x2b7a346c8ed15d2 0x2dbc19146f184ae) (w 0x31922f1c5e30c2e 0x3c607884e709da 0x185e01080270461 0x1aea56fcccf0fb5)) (q (w 0xd6c17342a7854e 0x186c1c44ae9838e 0x115430c841e8713 0x1dca22ac63f0c7a) (w 0xefc29e8c730c32 0x244a5b7c0e90782 0x31ce0e682c7038e 0x18f2667c0ab00c1))) (q (q (w 0x1aea19fc61b067e 0xa9a154c2b10552 0xd5c65d42a7855e 0x316c11642af86b6) (w 0x197c35d82a70502 0xe0435d42b1875a 0x106465a437786ee 0x2c7c158822a8703)) (q (w 0x18743b942b1875a 0x10ec377461d8d76 0x1c3258fc4a3094a 0x1dca386c4d30682) (w 0xeaa1a1c3050686 0xf7c29e43038606 0x124661453d877e 0x12c022822c996b))))) (q (q (q (q (w 0x228a65accb5095a 0xb7c3b948a3806e 0x7040df832085bf 0x32ee16482b08ee7) (w 0x330e1ef806907f9 0x3c2669c1290e29 0x45c3b040e781ce 0x33562d281ea8ec3)) (q (w 0x1dea131c25704c5 0x95c505477b84ae 0x1e0e12b87829417 0xd82502c2571409) (w 0x95c4f5436184ae 0x248612b892093d7 0x25b24fac25713e9 0x95c1c9496d84ae))) (q (q (w 0xda612b83688727 0x2bc256bc25715ad 0x95c4564af184ae 0x4612b8010915b) (w 0x6a00bc257002d 0x95c5a5401b84ae 0x311612b8c449697 0x2dd263bc25718ed)) (q (w 0x95c3274b7584ae 0x28e612b8a388c9f 0x315a511c2571445 0x2d4c153425784ae) (w 0xeb432f8c5b044a 0xa9e1668342844b 0x259a1a1c2cd19a1 0x1c525a9c3ad019a)))) (q (q (q (w 0x33460a78c578242 0x174a66bc12d063d 0xdec35e4cd9856e 0x337600d871499b7) (w 0x12242418c450022 0x286e3328a1a988b 0x14a266fc1e30481 0xe7413145298a2a)) (q (w 0x313e6278868873b 0x33863dd80ef1009 0x2ef60f085851779 0x338e159859f0ba5) (w 0x307a672c0910f51 0x5c66e4ce78af2 0x99c1d540178022 0x1af2351c2e90d46))) (q (q (w 0x21ca66ec35706b6 0x2402674c7cf01de 0x4ac104871506c2 0x255c3b98321025a) (w 0x33ae16886070736 0xbea676c3df0959 0x14aa677c1c1037a 0x3cc3e14cf18a2a)) (q (w 0x1f4250fca1f0f72 0x16a2679c87501de 0x5fc31a80a10146 0x51440d84ac99eb) (w 0xf9c4814145821a 0x3c39c481b890a 0x29439c4cf78032 0x5e40ae815b04c6)))))) (q (q (q (q (q (w 0x1d267bccf702fe 0x46c6764cf98576 0x11ac1528b3499db 0x15fc4818c6d0a06) (w 0x33ac3fd4b358422 0x7846734ceb902e 0x25c264815099f7 0x281415e80be99fb)) (q (w 0x2740bb817f0306 0xf6461d88b099ff 0x3e407f87749a03 0x20945028cf69a07) (w 0x34160f0832a99ef 0xe461cb839104c5 0xbfc2f781e119e9 0x2d4a683c36b05f2))) (q (q (w 0xe4c5114d0981ea 0x342e07c814e9447 0x21443f1832d109d 0xcae0ec832a9a1b) (w 0x3240bf82bd1409 0x1f12687c48b0146 0x4143b14a7794ee 0x2042688c7b901fa)) (q (w 0x224a689c80b142e 0xac58f4cd399a6 0xd6c0e882e89a2b 0x2f8e23e8be29a2f) (w 0x25e268cc0510479 0x2f8c0d84d1b85b2 0x347e1e38c649a3b 0x38c075892b0ff9)))) (q (q (q (w 0x348e22885c29a43 0x21b2692c2d112f1 0x349e2bf89790be6 0x76405385ef12e1) (w 0xbfc0bf82f91a0e 0x84461649719202 0x335e1078cd69a0f 0x52a694c35304c5)) (q (w 0x98a695c07f024a 0xa241014d2d8c4a 0x34c62648c309a5f 0x31e2264c4c917e5) (w 0x1aac1014bf38786 0x4ac09687748d57 0x34ce095876298f3 0xda41c88cd7133e))) (q (q (w 0x1f6441888ab14aa 0x1fca418c2d10f7e 0x1eea4cfc8e71256 0xe4464f48319062) (w 0x23bc1b48d049a6b 0x90269bc8e1107e 0x6d22bcc2130af2 0x14545b34d398766)) (q (w 0x307a5b3c74b12b2 0x18643994c1f83c2 0x313269dc3e1150a 0x31363048c3b13f2) (w 0x33de106821319ed 0x98a69ec0e30295 0xeaa513c391144e 0x16dc2e54b5196a2))))) (q (q (q (q (w 0x350655a84a69a7f 0x350e0e08979107d 0x1c4a6a2c3dd1a81 0x1a9c3854d4780fe) (w 0x34bc31f42018402 0x19a469c46a79406 0x1c2e1e183c117e6 0x10ec01585210ddd)) (q (w 0x2272290c4a505da 0x2904410489d85a2 0xe445ce4d2f837a 0x180c17c8a5506c2) (w 0x1c4374b9d85a2 0x15f42f085569a73 0x161c26386148bc3 0x352e4fc85529a93))) (q (q (w 0x3536402892b102d 0x273e26589cb139d 0x22c449d89511661 0x23ea4a8c3f110ee) (w 0x9c41c94d4f8ca6 0x35463038321047a 0x354e3fe80eb0fb5 0x38c1808ad71362)) (q (w 0x1f640cc88dc9aab 0x14ac58989811a92 0x18f46a688e70bb6 0xd84104832106e6) (w 0x265c697892b173a 0x71416882f90c06 0x1c520ccc0e31482 0x355e09481230caa)))) (q (q (q (w 0x35664738b130a55 0x1f726adc5db0caa 0x3ac1dd801d0256 0x26dc31e883106e6) (w 0x265c6a48d571ab6 0x66452081df038a 0x1c9c3a58a110f26 0x18dc56b810d0956)) (q (w 0x20c607186031a5e 0x356e3fd81a711b9 0x35763ee81a7101d 0x48c3ba81a70039) (w 0x3ac3e74d5f8252 0x357c61f8d618fe2 0xda41048321072e 0x1e4c0cc88311ab6))) (q (q (w 0x12ac3938a110e96 0xbe456b81df021a 0x34bc16886031482 0x24fc0ccc63701c6) (w 0x49c0ce88049063 0x357e0d687c29ab7 0x6bc3d14d5b9ab6 0x27e26b1c0e31822)) (q (w 0x31bc18f8d65853e 0x349e1088d2712f2 0x21cc6ad8d631abd 0x21ca0ccc1991062) (w 0x20c63f2893f034e 0x824190839911f5 0x24ac30182f906c2 0x36c1dc439985a2))))))) (q (q (q (q (q (q (w 0x84449fc51b0bee 0x2bc41c983bb0642 0x29540ef8d550c4e 0x265c1cc86031482) (w 0x66449c80e305a2 0x22720ccc0e31a5e 0x180c32a8935046a 0x1e4c31e42359482)) (q (w 0x355625583731422 0xcaa6adc43b0e65 0xcae1cb839106c2 0x77c56e812319a5) (w 0x2ca46978a4106c2 0xb441808101065a 0x65c6a64cd38c06 0x34bc4958b9d0fb2))) (q (q (w 0x34640974b9d99a6 0x824190832b0522 0x346630182d106c2 0x3f41b582f51092) (w 0x17dc1048d2c9a9b 0x70c38a83b90642 0x10f2696c12d0722 0x176c30c85b70b6a)) (q (w 0x1e4c4db83890c7e 0x12ac3938a110e96 0xe261d687d10f76 0x90c23582a51515) (w 0x16bc1de85870822 0x14545ec89991016 0x206a6b3c8111026 0x2284595842107ae)))) (q (q (q (w 0x90c2818655099e 0x359c6b4c57d0c2a 0xdcc1c48197102e 0xeec1078aaf00a2) (w 0x7140ec8d2d025e 0x353452e8d051716 0x4345ce80fd020a 0x334c30182d10332)) (q (w 0x70c5194b9d8c6e 0x3f408283a10bce 0x6fc1078ad70656 0x2e743148add064a) (w 0x179e30182d10c6e 0x34621cccd2f0731 0x136a519c0fd05ea 0xee419085f70412))) (q (q (w 0x4b41c887310386 0x23146a48656973b 0x35244c14d2d97b2 0x155c28986571332) (w 0x23a469688f10afa 0x2f45bf8aa09a5b 0x90c4b688a10696 0x23141de85870822)) (q (w 0x71428a8bd91332 0x2f46b488f0817b 0x1441c988e91a5a 0x4bc1dd820f155e) (w 0x34140e281d9173a 0x180c1688a3314ba 0x2f6086810501fa 0x213400a839b0ee5))))) (q (q (q (q (w 0x2bc200ac603017a 0xd843988a5d03b2 0x2b7419281bf041e 0xe6407e8105002a) (w 0xb440cc8cd30bce 0x6543ba40158c06 0x4a411a8801003a 0x29040ef81270246)) (q (w 0x146c31785f6817b 0xbe44cb8603032b 0x101c1f6423585a2 0x90c281865513e6) (w 0x8d41a5c57d0c2a 0x8d6301812f01b6 0x90c2be81971acd 0x2b6c11a8aaf00a2))) (q (q (w 0xd141b4896d0712 0xdcc18e83910efe 0xbe44cb810d0c06 0x29040e282d114aa) (w 0x2f60cc8015017a 0x8241088969127d 0x2f41dd8321046b 0x265c52082f903be)) (q (w 0x5a05ec60305a2 0x10a40d38c630caa 0x7600e842f0846 0xe2606881290206) (w 0xc7618e849d0721 0x23746a489c71185 0xda43fd88ef034e 0xc840f882090422)))) (q (q (q (w 0x41c5298a9b063a 0xb4405e80d10712 0x2f608680150c06 0x33bc3b98cab020d) (w 0x64007825904be 0x18dc00a8603017a 0x40c07d801c817b 0x9665f984a4803b)) (q (w 0x23746a48abb1185 0x180c3fd88ef034e 0x35437885f68713 0x341408381d90a36) (w 0xe241b48a5314ba 0x6fc1078ad7003a 0x2b74192837303e2 0x18dc05e8d250c52))) (q (q (w 0x7600a860305a2 0x189c0e183b90bed 0xc044d881230252 0xb440ca40bd85a2) (w 0x2b6c06d834b0c06 0xe4c1b4896d0e62 0x265c190889d068a 0x2f41688a5505f2)) (q (w 0x8d43018a4103be 0xb4417c89970c06 0x231205eca4103be 0x15f42c388f117b2) (w 0xe4c4b688e90486 0xeec1078051068a 0xbe452a81c5017a 0xb4469789971482)))))) (q (q (q (q (q (w 0x4ec6a88730817b 0xbd406882d10206 0x41c18e812e832b 0xe4a0cac0d1032a) (w 0x294c52e873103b2 0x180c1688321032a 0x67c675419581a2 0x2a6c0c088fb069e)) (q (w 0xc041b487150206 0x2f40ca820901a2 0x65600a801d0332 0x70c1dc8b230e29) (w 0xb440ca8a530e62 0x5400e80bd01a2 0x4a408341958332 0xdc211ac0d10016))) (q (q (w 0x97c4268b8b0ca2 0x2f411a819504a6 0x2f600e80150332 0x65617c83690efd) (w 0x1854122840b099d 0x94e2c186530a6e 0x205c4618111000d 0x97e3ec88ef11ce)) (q (w 0x94c28d86450bed 0xb4407d80d511f6 0x83c38a431d8c06 0xe6c12f434b864a) (w 0x9142c1858711f6 0xc741a58103005e 0xda4131827104f6 0x7c469282f5068a)))) (q (q (q (w 0x2b7419281bf032a 0x97e16886290c06 0x288c13186130e61 0x297468281d90a36) (w 0x83c0ca825f14a6 0x18a456e8325037e 0x5400e80bd1a4a 0x201200ac2d10c06)) (q (w 0x20841c8801d832e 0x6561b6887c817b 0x1f0c4e7819d10e5 0x6541c880bd100a) (w 0x2f1205ec0151042 0x20144398877070a 0x4a44e7886f0bc2 0x97e3018981024e))) (q (q (w 0x1c642c181e314c9 0x22c44a8890910ea 0x6b443942f590de 0xd2e17a8d49063b) (w 0xd2a00ec12d0039 0xa54636434b916a 0xd2e1a5857d09b2 0x97c3e1801d0eee)) (q (w 0x180c410819904c6 0xb642f9810d002a 0x2544437438985ae 0x15f42c38875116a) (w 0x9d4138823f1592 0x43430183210712 0x21f21c4c0bd002a 0xe241ccc209140a))))) (q (q (q (q (w 0xdba1c4c0151042 0xc8416b81950ca2 0xe2443f83990c06 0x2f600a8821017a) (w 0x160c2c38d3910e9 0x134c0ce8732832b 0x18fc31e843b0b6a 0x28444ac8793094a)) (q (w 0x21ac55084ab0e4e 0x1ddc052817486df 0x4b40958391030a 0x6641b9836f100a) (w 0x4340b480151042 0x17cc1a540a5817a 0xd2e2c389aa817b 0xd2c2f088b505e9))) (q (q (w 0x1ddc05e826303b6 0xb5c12f87c3003a 0x29419085f305b2 0x5430188210332) (w 0x7600a8939021a 0x28443ac879311d9 0x43425580a58e56 0x7c410888771272)) (q (w 0x1e8a00ec015003a 0xa9415f886f00de 0x4240ed8c490696 0x201409383910f86) (w 0x20840cc837306de 0x1be00a80d1021a 0x42401d834b05e9 0x1bc19085f304be)))) (q (q (q (w 0x5a43018877116a 0x66400e80d1021a 0xec4fd406f802a 0x4fc32a8109099e) (w 0x21f4037857d0c2a 0x7406880150c06 0x31c2037c0151272 0x24e43e18877014a)) (q (w 0x83c108877701fe 0x74068806f03e2 0x90a00ec015021a 0x3594436406f98fa) (w 0x17cc18f857d09b2 0x357a05ec603064a 0x6665e2886f1302 0x66412fc65510e5))) (q (q (w 0x21dc43e83730c06 0xc7c00a8637017a 0x192426c42f5803a 0x5417a893886df) (w 0xe26266882885eb 0x25bc32a831d0f85 0x180c0ca89c70c2a 0x8440f8887d10ee)) (q (w 0x21ca0cac01505ea 0x1d6c508865514be 0x21dc0f888b10a8e 0x19921ccc211116a) (w 0x9943bb8815003e 0xdcc1918c7705b2 0x21cc08781130332 0xe644c08d490f86)))))))))) (q (q (q (w 0x2084435887d032a 0x21dc107801d0c06 0x24e400a82f50422 0x1c6c420401d802a) (w 0x5400e8830832b 0x22e432a8a2e802b 0x12c430186150b0e 0x5600a84b50966)) (q (w 0x212200ec997133d 0x7846828d1906d6 0x20440ce88d48333 0x239c388812d0caa) (w 0x7408280fd0332 0x341464742f582d2 0xc940df820f06c2 0x7417a839995ba))) (q (q (w 0x180c168816919a6 0x127632a88e685eb 0x82410889c71a6d 0x344083884303e2) (w 0x12742c18997126a 0x235224ec10d0c06 0x146e3f984d3834e 0x4fc26745e78bf2)) (q (w 0x179c2c189970c2a 0x12762fc8603093a 0x15143ac8791122d 0xdcc69b81f107ba) (w 0x34943148add064a 0xb442eb82f5093a 0xbd62ea85f90c06 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,28317776298909169624835092882556359134184931999748),(3,31133566493744191441780758),(4,421964425521710937570674693505602948218884),(8,119860593524869),(10,455617249048789283199320252468),(11,138553096519884),(13,119860593524883),(14,55617340025848370951913500),(20,7768425352015874300990411818852418),(26,1071984270166999137),(55,574466445287720547932240683174),(79,16912728161),(82,1544804498156609574),(84,62871669684270893469147278),(87,450660955346230907172350394502),(94,76775312770053954499559574),(103,15384809751750262292499),(107,7969898764532966408337),(110,100067639189659),(112,63475173286816934754680979),(115,32039965665502439871258630),(120,262471398731795987425350795270),(123,163423802254450952530827460612),(133,98966516703367),(142,1182075624587667308012432321767702822859759622),(143,6288235297788053268561628361850898),(162,56829202836544340738044535966068834391),(176,127007083397273),(177,846777897163399315),(179,999886538451083406),(181,1441185968840482837),(184,5172529487603973150338552656101511),(199,1531305794707619928),(202,1535797298834743366),(204,4645127416485724276943709912883346),(217,127557845835929),(218,15385156578404693925938),(219,1540279456911466575),(220,8781695141208258961583),(221,130305551278212),(225,124804368744580),(235,10773348923201055662084),(245,810742502202318980),(246,1026915284316102788),(247,1026919682631049348),(256,17614096554156082120619037040904036358),(257,10847144907794660253702),(258,10847144912192706764806),(259,10847144912193109417990),(269,819750800968704134),(270,1035923583082487942),(271,1035927981531652230),(274,3456788386828373837507289138230258900228161540),(281,8707894634869595381927),(282,824244503850426503),(283,1108009767241474203),(284,1441221703773937712),(292,130305551278217),(294,623991905946996007482464436360),(295,1769972931565568044),(297,5172623586765577160009779531514008),(299,626473526762809309505936179350),(300,462803294968573465383741057093867868930054),(302,15385039469419541471257),(303,139100301295668),(304,4685968424769788723222),(305,102266259734690),(308,886454532439467932373360123940),(309,7464199112388218563836118896836674),(321,257510268550930178411675828260),(322,735374771010397199157640470569),(325,13208337187768711503919),(326,130870278536229392593764366),(334,67102983763327300746215558),(337,71937838568131166416920721),(339,124833028379007599015026726),(340,1783483730447704105),(342,10920940921525658525704),(343,3300654586388159899675400504979053442463055876),(344,27038962371691806019827908198121344988148683292676),(352,1144019320592203934),(365,837769598330101906),(367,124826092403235884357820453),(369,8458606640825978209645372193021989),(371,1387141674136010772),(375,16576921686),(378,272256469492782966680055347440803188908084),(385,11806186453391546572823),(396,92369580728360),(397,2941225),(398,123157382332441),(399,855785096552431766),(403,9076653869361651949718),(405,57732960210173972947656861),(406,1139511323186667673),(415,210015244230715),(417,15237533076321028497463),(419,1135011022027194523),(421,7416419872882549883013),(423,9297726496392966553624),(424,45640196709260878405845030),(432,851279847053607069),(436,1139514621721690274),(439,9408884439711833546918),(443,1783483730783207455),(448,1567305453124837404),(452,905324691513876630),(455,945882303675257345175426809886),(456,860288145685758111),(457,1148522920622260386),(460,40877493286893999838738900880448462948),(462,9408699767386824523935),(470,548888),(473,224307217989731),(474,887298196832829572),(475,896305396087570564),(476,950348591616016516),(477,104465887043719),(484,11953940561512800755716),(488,2548009),(489,112163609419908),(490,1031423831812808851),(491,125358017388676),(498,68628007662398904641976925224587116550),(502,113263121064070),(503,126457663250566),(506,589329584920792349826102902918),(513,1531277205525930013),(527,15053020595190753755202),(529,923326993851793540),(531,572005537026596886),(532,932334193106534532),(534,4686022490507520434246),(535,986377388634980484),(536,572005537026596889),(537,4686022490507520434249),(542,3969690553971082799482829887041415022196932644),(549,62870636653083719776714888),(553,9335047910074916995096),(554,1010274529158593919472804315198),(556,15237582610421116428361),(566,812120101421584155593287475268),(569,254448167103716382031002808170874315576725133909630997),(587,14631461010),(596,272378244514564321168350298134),(605,572010484828921881),(608,1544788004676763728),(610,12101501001654193168409),(612,8301940140817106763911),(617,125359358771229),(619,1891578919879663642),(620,1071984270166614182),(621,1148555905367113890),(622,3247018800380387835926),(624,1391646373409341462),(636,109961766772808),(640,139653010940062),(641,1071984270166769830),(651,534850852282945984098888523816),(653,125359359230052),(656,31060344265949730062037376926387542830872711544838),(658,34896786078918599300897513215550120766471017644036),(660,107598678076773038438522916),(662,4686022497655016898610),(670,262470492369504218070599090194),(672,108202919607636519910301769),(678,828746454143238153),(679,3457018430670028456262886737584653902069178404),(682,13208364209366676987945),(684,3800484190580187103254),(688,3800484191129942917140),(700,69823915520285844989608071),(713,6789163013784072274053),(714,11363649245956354228265),(715,10330573045874991194120),(716,42208100642526010571310295726876237979),(720,32946918338680239438708780),(724,130307430383788),(725,138554371571884),(737,139654017433774),(739,93091568209844249846513669),(748,3137905),(752,74357461319985226348544134),(753,115461676867485037076070527),(755,125359359230069),(762,9335052421375286984858),(773,227057674805279),(779,10920940892388331790341),(782,8377615649882013826238601996124204),(783,1783494729926393914),(788,104465887043734),(789,572004986331258911),(790,7674552683927042113669),(800,945894393560854487196821405758),(805,886458763716739087169086742566),(807,631424986976139917556459077794),(812,1751936540138848260),(813,1878064822462644244),(814,1769950938648330244),(815,1787965337157812228),(816,287233524580115474450269896712),(817,14499618272979467206722),(818,1823994134176776196),(819,3318039),(820,1842008532686258180),(821,7748447747163028619411),(822,102767992528881949518528532),(823,26599578080272881146970134),(824,31133086873886977576738838),(825,235851150450758),(826,1445714860993806384),(827,4280081524847844835348),(830,1193512179262144556),(831,3318025),(832,3350793),(833,14794766178158820032578),(834,7969822201690033627269),(836,122406174453919455710953476),(837,262470492037476332793191841836),(838,945894395664112099662886666343),(842,3547417),(843,3186971),(848,70124486763723117422649479),(849,3568538478916780642101172875009921033351348230),(851,63476925073653995206979621347039444998),(853,15089896044747857125382),(856,3449129),(857,110512261243028),(859,3547433),(860,14942340130748496445506),(861,1783483730447679532),(862,1819512527466643500),(863,1842030525603495980),(864,1878068122608222258),(866,257522055762161382530610438152),(869,3547445),(870,2109625641027444592703873126547478),(872,3137847),(875,3547447),(877,824251650810216583),(880,75564874335441879613825181),(885,3547457),(886,2150187984958800258232302042628102),(887,247610980104290664207699984388),(889,3318085),(892,3318097),(896,314467903065360476801484333064),(897,180875569061958),(898,1108013066178961561),(900,129757876101189),(901,4649878256611986888612248649553380266400169990),(902,1837537925454864445),(903,3318109),(904,1026900988382969956),(905,900800198816596040),(906,138548264091780),(910,3449173),(912,287234733948715500241706098724),(914,69823878703367138647023751),(916,3514697),(918,111225234156656598360391689),(920,1143994578694602878),(921,262472305979671133941301526556),(922,80273342496854),(924,819735405523927094),(927,257520848017082022251635179528),(928,3514721),(929,287234733948715503540240941076),(930,257522661627172376928000983062),(931,1035908187637710950),(933,3416421),(934,3481957),(935,1607848844820414532),(937,7969898764533234868357),(939,3449191),(940,3481959),(944,1396163717401862163),(945,684627416702812184),(949,3481969),(950,972878684850667653),(954,1008886589873487968),(956,657604719426961424),(957,8523251547150365327510),(958,3726512548007385571366),(960,3984893076825209905169),(961,9298190461721243885704),(962,881506399244266231986032812052),(963,107598382910851808959569961),(964,3137877),(965,126034354072493372836585513),(974,824256599015235647),(975,138548934582325),(979,419247152002633912475140212974032112369668),(985,107598678058756990325563397),(990,1391676062706630676),(995,186922882850869),(996,419247152002633912475140212974033521770502),(1003,17613609726801645310645872814238875652),(1007,107598678058756990325825572),(1013,68915560935102388437680265),(1020,15089828501747556081668),(1023,824258248953766021),(1028,689133764974657566),(1034,1819524075560099884),(1037,69823103940122639177228424),(1039,7969822195092963885189),(1041,1071983720276615337),(1043,127557845835945),(1045,8301940157860812103830),(1046,8301940153461960220805),(1050,8523224525002509770911),(1052,1126026915805282482),(1054,13208440770560342286377),(1056,1612358492500041798),(1057,70124486754712069675851909),(1058,1396163716932059167),(1059,12101519019901194674201),(1061,1878049427688955924),(1066,8560329705973257527462),(1073,13208440771110232440870),(1078,8560329705973257527465),(1085,1396207702229049397),(1088,1491011),(1089,1544768760739938326),(1096,1328598175166021636),(1099,4624924240484863793642370216673428),(1100,1585320401323089993),(1104,105015240130704),(1105,98967322140813),(1106,70126110225834137407889544),(1107,9408965508355497320607),(1108,8449437547607555735699),(1109,846777347407683732),(1110,77075810226508334890238102),(1112,8486403092793753395252),(1114,1035926878865449012),(1120,8117414156583860117651),(1127,13208422760010325221414),(1133,269902968825080357342314709038),(1138,111527465611576750140743753),(1142,14094924830806664601638),(1146,119989097627488584571437060),(1148,7969898772228406386757),(1150,1540287703919812681),(1151,1540287703315832911),(1152,6936804533563372576901),(1153,69823140833611887920095368),(1154,98966247776308),(1155,3023205),(1156,1860035030454681622),(1157,1387141674270367769),(1158,3383639),(1159,2810185),(1160,3383607),(1161,28318010464902690997973752619012672195767316824068),(1162,131401304367238),(1163,1720444884832018494),(1164,66498963570875804693971084),(1165,2810137),(1166,227057674412054),(1167,1544804495337644054),(1168,68009604521225754697244822),(1169,11437373172956055117855),(1170,12544308438262644023316),(1171,35062058772539289297477652),(1172,3383679),(1173,9334881264245931221140),(1174,17047494782),(1175,1148548762434330850),(1176,4685869359322351722518),(1177,4685869359322351722527),(1178,1108013066782941337),(1179,139100301541428),(1180,12080627764),(1181,13208364209916567396422),(1182,119303454654488),(1184,12080382004),(1185,841868142127126952720231464980),(1186,2810197),(1187,3394597274163220086804),(1188,187472638828614),(1189,169878707732528),(1190,2892087),(1191,15033417824),(1193,2548021),(1194,9408668240539762811030),(1195,9408668240540568117398),(1196,3416405),(1197,2892117),(1198,2353026940507877404979661744947236),(1199,194069708595270),(1200,101715093651496),(1201,210015244730423),(1202,571988146213632262875227684999),(1203,163424406791147737239764647940),(1205,1112492474403037332),(1207,977380085454143540),(1208,626464157735285757266938273940),(1209,2793769),(1210,210015244574782),(1211,3023207),(1212,8523224525002509721750),(1213,118760746180777),(1214,846777897163325587),(1215,12654961887705280823366),(1216,135253420482713),(1217,1144039663100477509),(1218,139650191056927),(1219,70126110225834137407783044),(1220,9076843046387410083975),(1221,3416373),(1222,2793781),(1223,12581201904967103053844),(1224,35062095702055134022631444),(1225,3246933231987669106708),(1226,119307279974472),(1227,1031424932129874068),(1228,287233524912201908171026235412),(1229,8781695141206178586793),(1230,17114824800),(1232,3514709),(1233,3246933230887956152340),(1234,1044936279962443912),(1235,3383655),(1236,210015244476478),(1238,70126220762169645747732615),(1239,8523301086745796616327),(1240,9371635123209427206198),(1241,2089056),(1242,10469777494),(1243,210015244730399),(1244,7969898747490334834833),(1245,855784546461016217),(1246,972878684850651145),(1247,6493961058811382923397),(1248,138553766780969),(1249,101708449873944),(1250,1396185707164614694),(1251,4685936913317500338198),(1252,1013411081497002132),(1253,7969822195093232361605),(1254,11843278096073809510408),(1256,76775054583194764595871886),(1257,86871619936280),(1258,15532901661179784798246),(1259,170979964411974),(1260,38387195198408261127036969),(1261,3449175),(1262,210562383011862),(1263,210562383011910),(1264,1396185707164639270),(1265,3449161),(1266,4686022467965317169190),(1267,465523892308099013135983967826780899819524),(1268,287233524912174886024311808008),(1269,9298203974172413624516),(1270,76171071437359852419358856),(1271,227055057428550),(1272,2695465),(1274,626453277144609765429198618758),(1275,11363716799950899028004),(1276,139654017376430),(1277,69822882502617717389164677),(1278,462801633332184017381191570540257448730630),(1279,9335097462319832735940),(1280,9335097462319832735908),(1281,1396149973036736550),(1282,1139514621251829917),(1283,76774980719648479999344782),(1284,1878056576125435977),(1285,609122116668432939773768941716),(1286,9224412492627606724791),(1287,1661881594988396624),(1288,3514711),(1289,2810167),(1290,29319698081412988824502280),(1291,1531279404817907785),(1292,89464348029142593159110694),(1293,17614319630945720442027993338986151940),(1294,10920927384338698674214),(1295,98966516727829),(1296,812119194395110487953636663321),(1297,77075810226505036154028182),(1298,9334881264245931221125),(1299,549700692219197857197899096214),(1300,1026930678283411508),(1301,1026930678417629238),(1302,93393799696301145501483044),(1303,16913072217),(1304,846777897297813668),(1306,1950092727203282982),(1307,15200572028682915881030),(1308,1040433780048076967),(1309,8412562077158187901096),(1310,1387138925356941337),(1311,8449437548707872874653),(1312,100617461989524),(1313,77078245219249011094184093),(1314,886458763938104537795170590758),(1315,812120101089475198925517692953),(1316,12101519024299711209542),(1317,15301853284),(1318,89464347903039054343880729),(1319,2924873),(1320,1333121018595975206),(1321,103366375415941),(1322,828761849185280148),(1323,15053020599040051101762),(1324,3481929),(1325,1481748054985441300),(1326,103366375415972),(1327,188022998622278),(1328,9335097462319832473764),(1329,1531332182986653716),(1330,841869352861222924866036629524),(1331,210015244238899),(1332,2793753),(1333,15385107028362761183300),(1334,3481897),(1335,188029843734615),(1336,1950087779065298969),(1337,1400683261961371668),(1338,10920801280799883444249),(1339,819740904289386517),(1340,102768066315863741914873909),(1341,945879281988136329225550864404),(1342,99135754527523827993419784),(1343,8560262138230790037573),(1344,8301958157414907936913),(1345,76775054583194764595806231),(1346,210015244730471),(1347,127008962707640),(1348,3137893),(1349,4685968447861210726448),(1350,9076838540031285583911),(1351,170982581846078),(1352,16912711777),(1353,31435318328794484369309764),(1354,139650795937950),(1355,7674534665130284777605),(1356,127008962560166),(1357,86871620378757),(1358,1531279404549349396),(1359,2810153),(1360,4280059004650684334100),(1361,1108011416911683768),(1362,1108011417515663544),(1363,107598235332395619655786537),(1364,257522057164172478927826354196),(1365,860283745827127432),(1366,6936804533563037032601),(1367,9076694401758298259591),(1368,127008694149304),(1369,33249445004553216240173104),(1370,103669226351078687398985736),(1371,6124994650490130194503),(1372,9335097462319832539309),(1374,33249445004553216239992870),(1375,1855543526596149296),(1376,972878685790216327),(1377,35062649212482429607133204),(1378,7969822201691711414405),(1379,1607845547359404080),(1381,75564874335441879278280861),(1382,1022420481855627428),(1383,99135754527523827859202056),(1384,1022418282630906004),(1385,8523224525002509566087),(1386,8191210148874180280465),(1387,628947895684105556716598509716),(1388,8449437547608159715461),(1389,9076874545743393079471),(1390,9076626847213997645974),(1391,76776124413251055037677592),(1392,13208364209916567396390),(1393,8523251547150365376687),(1394,8523251547150365401238),(1395,287233524432473962368288849928),(1396,1387137825308483604),(1397,1843286),(1398,9076626847213796245567),(1399,8191183131675536384150),(1401,8117414159882394960005),(1402,846777897163571333),(1403,4686022482261115658262),(1404,138548129177641),(1405,792725353370058887),(1406,38387453524891685070815270),(1407,85772108734599),(1408,108202919607636520111628361),(1409,197370860912702),(1410,564567155771016743521914953876),(1411,188022327418902),(1412,15100739608),(1413,9076870068535266418886),(1414,1540287703315832905),(1415,6937118937417401663127364347551766),(1416,1135007172259405847),(1417,138553767559237),(1418,125355601207437),(1419,99135754568064471178706952),(1420,15975348768584749056008),(1421,1878056576125435972),(1422,84628054391824420939399176),(1423,56494542827987555073916949950638374916),(1424,10921224649951651635236),(1425,9408979012556504359090),(1426,15053020599039849799746),(1427,5132014196879643620484230044352657),(1428,6936791021115223023769),(1429,139654017433777),(1430,202317321011248),(1431,70124486763719268796407943),(1432,12618036865563303157782),(1433,12544308441011691651140),(1434,500934029643254321497614672558290308735080),(1435,1720444884026318879),(1436,111225012782220763120140325),(1437,1396183508611162150),(1438,520009945263137000742232925061962292117548),(1439,1396163716931960851),(1440,846849518089030855946888871942),(1441,1144034165945630846),(1442,9408884439712303276198),(1443,1657454962383061072),(1444,215421516141055859897210675204),(1445,65893984345899656180539525),(1446,53199119352651849338519687),(1447,1657381842846081063),(1448,115464222261428487344062511),(1449,16321605477540953281576964),(1450,4685941425714898649126),(1451,13134604256868827963428),(1452,1139542110049312935),(1453,1112492474403037348),(1454,1032535084037082625523725967380),(1455,13208337187768711176199),(1456,107598678058756989990314020),(1457,2150158270771006118223683948429316),(1458,25636626539),(1459,126034796807881184953172045),(1460,812120101089506725772310945817),(1461,108312969494662),(1462,89464348029139843910148101),(1463,37726427268832670557712095669331400419815276584966),(1464,13134604256868827963460),(1465,119860593524822),(1466,344404972012461013918664546596960299360406),(1467,881448370657337264747552546852),(1468,210022760964218),(1469,4685743240939995267094),(1470,8412562074958963245224),(1472,1616826354777767958),(1473,8449455565305607004329),(1474,210022760964158),(1475,62870009382717121824391304),(1476,77078245480477032680317118),(1477,103366442524835),(1478,210015244632155),(1479,609136625549358428175966994566),(1480,8560262142083443769477),(1481,70126110225837986101665990),(1482,139654017458350),(1483,1396172513025081391),(1484,99139259480963673854910532),(1485,12581075788782494711816),(1487,122608969900183),(1488,1540279456911253535),(1489,252563344724350999821138575364),(1490,68010157743384189075587206),(1491,1724945735277625394),(1492,7969898764532966391953),(1493,235304012070974),(1494,1914090321751965744),(1495,68623971410886438107263640149265203244),(1496,227055057428502),(1497,1860043277463117897),(1498,7969822189595405648007),(1499,7969822189595405721735),(1500,210015244574751),(1501,972878684850651271),(1502,69218419646861845674139796),(1503,68915560935102388437680260),(1504,2576128490155799620174094440783916),(1505,188574767890494),(1506,4685936918815998287934),(1507,824256600089026713),(1508,139099496235048),(1509,6789108968389319204997),(1510,129757876101316),(1511,1040457421293019271),(1512,15237474531176885067814),(1513,130857387728993),(1514,12654934865557425012774),(1515,1724939137671037008),(1516,287233524986002395265082097684),(1517,1035925232349929606),(1518,124523196739434889154707464),(1519,1616862093402554430),(1520,8449437547608159789189),(1521,1657385142991790097),(1522,13134604257418516668452),(1523,1842008535035191302),(1524,12617969311017995788313),(1525,128104446869604),(1526,125907571761305),(1527,135801900679222),(1528,107900466719733738002497604),(1529,262470492037462823644113813510),(1530,8560262128887155966006),(1531,70126220762165797121491079),(1532,127008961847393),(1533,8486263457566811160592),(1534,35062095702058982514769940),(1535,8449455563656138137748),(1536,8449455562006065258644),(1537,8191295734861366812822),(1538,169328347856925),(1539,70126147164355531113824388),(1540,1540287703919812687),(1541,252559716987521837668862312452),(1542,846776247694598292),(1543,36876517584257042832834580),(1544,6789163011584847675537),(1545,10921224649951651635208),(1546,76473118411324069437014148),(1547,9076626847213997572246),(1548,972878684850552855),(1549,15385134060406556778549),(1550,972861642084778007),(1551,8560329707622390735017),(1552,8302025743848535875743),(1553,188022394642499),(1554,1396185707164614678),(1555,138554371571901),(1556,1108012516423172265),(1557,1657385142991847465),(1558,8523251547150365376678),(1559,70126220762173494038659208),(1560,7969898764534979698823),(1561,262463237744553761983627837444),(1562,609138438975003848568770707606),(1563,71335183677961894102401192),(1564,71335183677961894706446504),(1565,1040457421293019305),(1566,10604380257),(1567,10604445793),(1568,127007083389081),(1569,981897982155882520),(1570,1135030815786934473),(1571,1860035030454558745),(1573,6789217068525815013509),(1574,9371986446864738533545),(1575,819754098428919829),(1576,3210062265686811910175),(1577,7416419876731041906841),(1578,262470492037476332792856092678),(1579,9297875169613139984516),(1580,572013784303386662),(1581,178283313818643190094904737796),(1582,7969822195092963901585),(1583,38387453524888384858210352),(1584,13577299091390355546160),(1585,1008926177124515936),(1586,262470492037476332790507159556),(1587,9224434989731129565208),(1588,93091568209844249846685716),(1589,4685734325956410308188818986123288),(1590,8560118009301034123397),(1591,8781690621112601616550),(1592,188022327025686),(1593,3456788386828252150479121295447848218536230916),(1594,163423802254450953630540414980),(1595,7010587001310781128854),(1596,8264965591174996852832),(1597,11437373172956055117849),(1598,113263121064073),(1599,89464348029142593159110664),(1600,972878684850643080),(1601,11437445230550093045801),(1602,10330573027183293546504),(1603,15975276698345052209160),(1604,108202919607636519171989555),(1605,19275996696640531701773554442528407620),(1606,812120101642945084477869203524),(1607,8412530535465772695652),(1608,1540279456911253523),(1609,999908531435200647),(1610,7969822201690436346003),(1611,534850247008262335703962157190),(1612,1013429226996031622),(1613,7969822202789947973768),(1614,68009493773203470409785497),(1615,7010586999661312336025),(1616,1531345377126187076),(1617,126457663250583),(1618,2150158270771006118244577152786476),(1619,123615875086332472095555588),(1620,1616840649301467156),(1622,70125667467947571359719569),(1623,2150190453584401461496005454520324),(1624,12618036865563303010311),(1625,14906689656441344442412),(1626,846840451219170722520232132615),(1627,55616823417928518548480145),(1628,89464347903039054343864345),(1629,221503179748899274914328829243059228672316329710108676),(1630,2251609940426824538008949281472556),(1631,10957861432924002099238),(1632,272378244514577812723161440294),(1633,812120101089538250969568321543),(1634,554652452634508220337224466528),(1635,1387164214124453908),(1636,210015244230707),(1637,9298064320797154025604),(1638,4685791270896170439204197865914464),(1639,59847953106111429574983815),(1640,623987068583208824113032380548),(1642,76473302878739515617616004),(1643,7010591510957722427527),(1644,1657384043480219689),(1645,14905446627756328017964),(1646,1819512527668027438),(1647,70126146975189502417502341),(1648,810734804546076693),(1649,1657381844255637549),(1650,7379458821942680289296),(1651,1040457421158686884),(1652,1008905282778824725),(1654,12617969311018197114887),(1655,101167217795220),(1656,107598678058758090038738980),(1657,1026919681288339477),(1658,626473226154834526316583354513),(1659,42041521148065037662562302152787787830),(1660,79790912055641928905048068),(1661,1040457421158785193),(1662,68009493773195772754575508),(1663,344402312522002173861895009716831742132357),(1664,567036991036003969187728384052),(1665,8264848494286016135264),(1666,1031427681043259561),(1667,8523251547150365376681),(1668,16322454054790491575328774),(1669,7969822188495894134931),(1670,76470756885714495001133084),(1671,42041298004426938713246880876377284744),(1672,6678405983748827086872),(1673,102767107283347884472991774),(1674,462803294846874051165638541636100983767046),(1675,11363716822490753155117),(1677,8523224525001905586323),(1678,7464639820855740489606262675439640),(1679,2150185509078721687470102641000454),(1680,628950011304289882315237302293),(1681,139654017171535),(1682,8523224525002711048342),(1683,76775312846615698860220566),(1684,619027450555899340452879679642),(1685,6789163014883583885447),(1688,8301940157861751627911),(1689,55314222996614889862103064),(1690,55314702688530248192221337),(1691,69519986951419356649406564),(1693,519972560299817520364339758371625591390236),(1694,828746454143139861),(1695,13577375654783513657391),(1696,31435318328790635877269512),(1697,6789226070776596316262),(1698,31435871735624143573909512),(1699,60452526669359389095264328),(1700,1108009216881655977),(1701,628947897455209185316324098214),(1703,16913277054),(1705,1144000077460652053),(1706,7047228260385840357398),(1707,1013410531741196420),(1708,881489478710442558681867108388),(1709,262472305979671133940831764508),(1710,123155906789406),(1712,1008892088639291413),(1713,455616342354591229602437693461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566788,get4 s2566788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ffc1ea8b2f0385 0x195431984cf0a66 0x160c0f08d050c2a 0x180c17a88bb1186) (w 0x35541dd42f58bf2 0x3f40868199191e 0x741cc8169003a 0x7630182d102d2)) (q (w 0x210c10483690cad 0x34140688107001e 0xe6631b85e7132e 0xdcc69b81f116a9) (w 0x34943148add064a 0x35244c0801d0732 0xb442eb82f50b0e 0x762ea85f90c06))) (q (q (w 0x104217ac6531259 0x16ac210848b07de 0x8cc1b482710586 0xf41048211048a) (w 0x41c0078843011e 0x4fc0cc84cf046a 0x784682861501a2 0x180c5258583132e)) (q (w 0x524129410785ea 0x23ec138827b048a 0xd141b4836106e2 0x265c0f08d050c2a) (w 0xc940df8a4b0b06 0xb44083862915ba 0x762fc801d0c06 0x18544bd85831175)))) (q (q (q (w 0x7425884b50c06 0x2fe443b401d8bf2 0x2982083ca850c72 0xe442f9819983ba) (w 0x7c44028325063e 0x22d43e185430222 0x43461d898110ee 0x129c25583d91a02)) (q (w 0x41c3c789db0eae 0x1954328887310fe 0x180c2c186150962 0x74410887d10ea) (w 0x542ea85d70bf2 0x38c4cc40158666 0x7617b82f9038a 0xff2119cb9b0949))) (q (q (w 0x136c521425380c6 0x2f545f442f584c6 0xdc61e2873285ef 0x25c20b2c1651749) (w 0x295a1ccc36b0202 0x16d42db830d0d56 0xc3631f8a6712ea 0xff636a8a1118e1)) (q (w 0x2f7224ec07b1699 0x2ab22eac45907b6 0x298413145e786d6 0x189e2bf8bf68c27) (w 0x184a317c3e91149 0xa3c1b48b83159a 0x1614309c241048a 0x1ce2322c1e1012e))))) (q (q (q (q (w 0x1fc5da46ab8242 0x2e845da88168de3 0x1c5438c807f121a 0x38c07d8103094a) (w 0x16bc58188408e37 0x23bc3b9c37f07ba 0xbec2f487050afa 0x230c58988fb0e36)) (q (w 0x1dde26586530a3a 0x1804461855911dd 0x554086823b0c2a 0x7142658101029e) (w 0x1dfe6958cd08477 0x1c6c3bf8193102d 0x77c11d8b130ff6 0x5426588930eee))) (q (q (w 0x54449423b8a3a 0x15f42df892e8e37 0x107c65886688eef 0x1fc38a47ff91fe) (w 0x18dc32b48018116 0x2cc40138b489053 0x1d2c48684a50a56 0xfec37f86fd12b2)) (q (w 0xd82013c51507ba 0x20c617f8ad10eee 0xd8413182d31651 0x35641ec8bf09087) (w 0x1ddc1068513168a 0x20c40e281d91086 0x11e401388ef0afa 0x5a4080882911f6)))) (q (q (q (w 0x2c4c46188491102 0x22623bbc8dd0a3a 0x256439e883189d6 0x1fec44ec4eb142e) (w 0x1c6c46188dd0eee 0x204211dc0150476 0x111c2d5471b9a56 0x14d4299827b0eef)) (q (w 0x160c6008ad1125b 0x6ec299493f83c2 0x4041b082fe92a3 0x24d42f2878292d3) (w 0x144c3c1496d8b06 0x128c38c89a70a8a 0xf744b688dd09d6 0x40c38a857911de))) (q (q (w 0x25a43fd893f01c6 0x91412081f1051e 0x160c0f083d51002 0x8ec42488c311ce) (w 0x19ce339875a8477 0x15e447783dd0a8a 0x7c449f81030e2a 0x7841ea88010482)) (q (w 0x17e446188e70b06 0x105a11dc23b0bae 0x17c10f457987ae 0x90417d828f114a) (w 0x133404b858718a6 0x87e4c086010bd2 0x261c210845b0af1 0xfbc02e81528af3)))))) (q (q (q (q (q (w 0x87c0ef89870af2 0x17943008783127f 0x260404b84cd12db 0x8ee00a823b0b0e) (w 0x265e3f381a71111 0x1dce45c877311ad 0x21024cfc1a70fe9 0xf7447e872b0eb2)) (q (w 0x69c3f649ab933e 0x265c3b989ab139f 0x26ae32888de8ee7 0x13ac4f9c6510ff9) (w 0x28cc4a48a169467 0x2312519c99f07ba 0x26ac5198a438ca2 0x19542f3857d0ee6))) (q (q (w 0x90403f85e0955b 0x28cc4624abb841a 0x2aec3b989ab9356 0x17a432a8aad0ca2) (w 0xbfc56882fb06d2 0x1292519c5e719de 0x28ac0cac3dd032a 0x2ab62fc8885111a)) (q (w 0x10a40e18b2b0aa1 0x9141208213076e 0x15f43828149134a 0x40c07d85e70ee6) (w 0x18043b94abb8c6e 0x235a55dc5e71576 0x17141fd4ac9933e 0xf74293cb010a4e)))) (q (q (q (w 0x29643a68ac90a2a 0x129438c871f134e 0x38c52185f90782 0x90410987308b8b) (w 0x15f438281490ca2 0x40c07d85e70b8a 0x17fc30089aa8b8b 0x28cc32a8abb0b8a)) (q (w 0x195426945c58bce 0x26ae2f384d38fe6 0x28ce5f58bf711c1 0x29222e2c5c51355) (w 0x14541ee852b149e 0x1fc12149ab8bf2 0x154c2f08a4f852a 0x210c594820d0be6))) (q (q (w 0x15f44cb8abb86d6 0x222423c89ab111a 0x26ae32a88851456 0xaf4578c1af0f61) (w 0x1fc5dd860f0486 0x2ca416a87470416 0x235c564836b1086 0x82e0ef81d9037a)) (q (w 0xf7429589ef0e91 0x2c0e1e085f90a2a 0x82e0e2823b0416 0x186c30c88ff0879) (w 0x1e3c360874b13b6 0x18fc13f82c50f1a 0xdfc1b588431652 0x6f444087730b5e))))) (q (q (q (q (w 0x14542fc81d9038a 0x17e43a7852a8ee7 0x26ac3b98a428e9f 0x17140de81c503b2) (w 0x195410588bd0caa 0x82e00a823b0b8a 0x15f40ec81bd1575 0x116467680f08ee7)) (q (w 0x26642958749121a 0x17843ba85130196 0x1eb2078c3c10bf2 0x1fc12182bd0346) (w 0x154a078c57d01e2 0x24a4421c63b0b5a 0x1d3c38c85db0a26 0xda451c80f1142e))) (q (q (w 0x7640e281bd06c6 0x1dcc3f883c103be 0x15f432888df06fe 0x293c26c40f18caa) (w 0xb541318a390eea 0x6f407882f905a6 0x15f432a81df03b2 0x293e4ad8a1681e3)) (q (w 0x1d2c5d7876719c5 0x1bf45cc4abb8e92 0x167c2898baf0aae 0xdfc55d852f0a56) (w 0xf042fc84e909ca 0x256c44c4b4d88f2 0x2d345aaca1712b7 0x2dfe0d387fc969b)))) (q (q (q (w 0x7141b18a391699 0x1bc2ab4b4d83b2 0x98c51c82950b82 0xbe42f982d3006a) (w 0x6f40788b7f169a 0x1dcc2be865103b2 0x1fb40d388b880df 0x82c3b9806f01e3)) (q (w 0x6f444086551356 0x8ec2e281d9038a 0x227446b406f802a 0x71458187f50caa) (w 0x8ec4b5836b0c02 0x227632a88b88417 0xdac10587ed034e 0x8ec2e2806f12d6))) (q (q (w 0x20c446b406f802a 0x84c421420b8fea 0x20c646f877506fe 0x20c45bf8b790069) (w 0x24a439e820b0afa 0x176c289871912b2 0xf045ec8999094a 0x26ac32880f10bf2)) (q (w 0x2f64564420b8caa 0x82c07886010bf2 0x38c08080fb0caa 0x7640e281bd00de) (w 0x5411d85c503be 0x2f141c6871a80df 0xb5447088e90e22 0xdac59487730ca2))))))) (q (q (q (q (q (q (w 0x195446a88bb03be 0x6f64af889881e3 0x69c3f9810101e1 0x134a078c65511aa) (w 0x6f2105c96b06d6 0x1fcc32a88d509d6 0x23841ee820b0202 0x22ec44580f10c02)) (q (w 0x8ec00a85c500de 0x2b44319853280df 0x2694309420b85fe 0x28041e944d383c2) (w 0x1fc0e18c148b8b 0x7841ea84d30116 0x1be11d806f0b06 0x13340b084d3127d))) (q (q (w 0x8ec0378587012e 0x22c6a3406f802a 0x260404b896c8477 0x184e2588a2f0b0e) (w 0xa942958a7f0ba1 0x269c121874b0eca 0xfbc420805f0eaa 0x16bc4c3857907b2)) (q (w 0x7140ef85f90a2a 0x87c46a88df11ae 0x25c0b084d30caa 0x184c328889d0b0e) (w 0x1bc25884b3096a 0x2fa43ec406f802a 0x184e420875b1422 0x23bc30983dd1185)))) (q (q (q (w 0x17e41e081948c27 0x543098892832b 0x8fa309c8e700de 0xc1a38dc20d057a) (w 0x1f6408a837f07fa 0x902418c2fb058a 0xc2c031884383e2 0x1f641bf81150272)) (q (w 0x129439186d70d2a 0x17e42be806f0782 0x224c41880e31186 0x239c309806f002a) (w 0x1d0e2fc87428c27 0x9a309c6131a9d 0x1f6447784790342 0x6862fc83c111ba))) (q (q (w 0x239c44088931186 0x184c26786150afa 0x2fa2309c06f002a 0x224c3ec88ef07ba) (w 0xf042528719121a 0x38c46185f90c02 0x1bc00a85e905f6 0x31c2309c8e70c26)) (q (w 0x177c6ac4831822a 0x1c9c36b874b060e 0x23ec1bf88310e5e 0x224c3ec81150ca6) (w 0x184c0e2806f002a 0x321c39748318bf2 0x20c641888e6927f 0x1f6447781150ab1))))) (q (q (q (q (w 0x257e30081c51126 0x18542be81a11125 0x184c00a888112be 0x230c0378831099e) (w 0x15f45fa41a191ce 0x4dc5564613911a 0x225430985391a8a 0x1f1432a84cf0ca2)) (q (w 0x180461441378782 0x3b41ef8b629063 0x12941fd846d09d2 0x256452c8a171666) (w 0x11e425587270e56 0x17e446b87d3022a 0x5b4013495f8782 0x1f6c0ca81bd08f2))) (q (q (w 0xf741e085f90f9e 0x29643ac852682db 0x2fa4393872b0e96 0x257c28a83dd02da) (w 0x195426786511062 0x5444083c1026e 0x4de2fc81a100de 0x10f42cf82670b95)) (q (w 0x2e340fe83871782 0x1dac3c9854312ea 0xf843a58b670eb2 0x12a4393872b1422) (w 0x22f42d785150956 0x133c3288831118a 0x22143e581150caa 0x5444085f9026e)))) (q (q (q (w 0x12a209bc1a100de 0x16bc1ee84330bb6 0x194441888e911c2 0x1f4408a8655099e) (w 0x68409b88bb1116 0x14ca09bc06f002a 0x146460f87830492 0xbfa0b6c1e10b06)) (q (w 0x7842c18ad1125a 0x14cc01e81ba832b 0x18c09c41a18a6a 0x15140f881bb8482) (w 0x1cbc39586950eb2 0xf74449811517d2 0x38c0f087d911de 0x6540d085131186))) (q (q (w 0x5b60b681e10b06 0x17942f481a105f5 0x133c32a816c832b 0x160c0f081950c2a) (w 0x4de0378015026e 0x5b600a86551125 0x1954329843111f5 0x1bc32a87d902da)) (q (w 0x926041862682db 0x8fa133c06f0fb1 0xd41b48b59052a 0x31aa17dcad105fe) (w 0xf5c4814527852a 0xa545958b950842 0x84c4d783e90a06 0x34444be45e98106)))))) (q (q (q (q (q (w 0xdac48085e90ec6 0x161c0d386278f72 0x126c01449038c6e 0x1d2c360852b0c32) (w 0x71416289750f1a 0x1ee41b582ff05f2 0x14542fc80e3034e 0x45c3ff492d86fe)) (q (w 0x129425584e5078e 0x25645b389db0946 0x24b44ba878d0f1e 0x1f4c3e885f906fe) (w 0x19443ed49039206 0x1f143e782671206 0x4dc03780151102 0x764131426782da))) (q (q (w 0x76617c82ff05a6 0x1272169c4311125 0x24343ff4903857e 0x257e0d688dc925b) (w 0x22224b6c26702da 0x17a43ba497d8862 0x26ae1b5890102c6 0x29fe1e2843f0e85)) (q (w 0x25f2556c5870bd1 0x6b446f4b03835a 0x25b43288b031653 0x5b600a816d04ce) (w 0x14d429983cb184d 0x161c6a485e516b6 0x7f42a1426783c2 0x257c3ec45b38b66)))) (q (q (q (w 0x5b409b806f04ce 0x22a40d18d1092db 0x1fc2581c7630f2e 0x2d3607e8b33833e) (w 0x6b45adc7751152 0x23c04a86551606 0x5b44b684d30106 0x4de03781370b0e)) (q (w 0x12dc2598b090f9d 0x210a037c06f026e 0x1e2ac8007038a 0x6e27884f50035) (w 0xfb410685c30aa1 0x21f209bc6010bc2 0x25b632a884380de 0xdfc52483df0619))) (q (q (w 0x29643c98a1708f2 0x1cac50886d712b2 0x884255872f0e4e 0x21d400a88691102) (w 0x1bc4b6887310de 0x2c262368a56861b 0x91c0e985db0879 0x24a45d789630496)) (q (w 0x19a46b189430e32 0x45c08685f914ae 0x139455d830d0236 0x13a41bf886f08f2) (w 0x21d4434896d10e6 0x74e00a888100de 0x92e22c86fd08d9 0x21cc12581d316a9))))) (q (q (q (q (w 0x21bc43a87c312da 0x210c49b806f1452 0x22940a841d380de 0x297c25583d9021a) (w 0xdfc4ba878f13b6 0x584328887710fe 0x74c2c38097099a 0x21cc421801510d2)) (q (w 0x74e03787c312da 0x13945e985ad04d5 0xfec44c88b109d2 0x243452c876b0e76) (w 0x92c23c851d0e56 0x11a4503426b90de 0x8342e1830d88ce 0x46454c8bd3100a))) (q (q (w 0x12ac1ec88b1021a 0x1502458c86914be 0x2d1a514c877116a 0x2aee5e98bcd0b5a) (w 0xef408385db1452 0x9ac3ac876b0f26 0x21fc458872b1422 0x41e43784791102)) (q (w 0x1e3c4ed8c190955 0x58443b837f12ea 0x21fc0838097099a 0x21a43e181d30ca2) (w 0x25b44398843002a 0x10c4434410780de 0x210c328887f03a7 0x41e00a806f020e)))) (q (q (q (w 0x1bc08384b31281 0x33b2083c33900df 0x1292135ca17128a 0xf7c55a4843804a) (w 0x16b458548b199da 0x24142138938928b 0x1bc4b087c3022a 0x41c00a88690442)) (q (w 0x1d643c98640802b 0x16e4253872b1422 0x94c003406f87c2 0x29641ee88e71626) (w 0x1e4618b310e56 0x1b5c3ac8c89060d 0x94e598872f0e56 0x1564393895905c5))) (q (q (w 0xf0425a85fd1662 0x7544c942e38a2a 0x1e9c1c18b508b73 0x1b2c1738cc703aa) (w 0x212c372878d0e46 0x34fa3d3c5fd094a 0x19c09c49058556 0x9743d386910226)) (q (w 0x355c4e440678782 0x38c07987fb1396 0x20c4477425d8996 0x2bdc40b469185c6) (w 0x23ec34888c3193a 0xf6421646918996 0x161c04b8cfd114a 0x32a458049399186)))))))) (q (q (q (q (q (q (q (w 0x23bc2d789390782 0x974348810d1062 0x1a4626588fb1126 0x302a3bfc81f0efd) (w 0xeac0258281078e 0xc1c3b08917094a 0x24a44d086e5138a 0x1b0c364898b1222)) (q (w 0x205c3bf80e305d6 0x1a44163837f1266 0x23ec45785fd0442 0x352446146918996) (w 0x24e65378412903f 0xef45898587012e 0x1b2448689a1094a 0x17f412e82eb0d86))) (q (q (w 0xacc619425d8996 0xeac0258281078e 0x27141838761094a 0x262c48889a10dca) (w 0x38c17586c30d92 0xdfc49988170efe 0x177430d825d1126 0x22bc00a85fd0d22)) (q (w 0x200212ec4cb11f6 0x132c0a989c901f2 0x1a460928c568503 0xdfc4998801902e) (w 0x272c1408d571126 0x54265825d0f3e 0x116c1f7425d91f6 0x205a4b0c413082e)))) (q (q (q (w 0x19c40f496d832e 0x5407788fb115e 0x2c4a033c6030ca6 0x1b244d084a51a92) (w 0x17f403385dd05d6 0x9743ec801501de 0x140a033c6030ca6 0x23bc31d82110b5a)) (q (w 0x12b400383d9074a 0x207e10880bc800f 0x15f44868929000d 0xb8c25288ef0e32) (w 0x3bc2fe88c31626 0x266416f8718800f 0x352216fc5fd094a 0x241435d42e38c06))) (q (q (w 0xbb42e3851f0cbe 0x1c7c2ef86cb0ed6 0xb7c08781130e46 0xb8c5898007094a) (w 0x3bc47d88af0bfa 0xd6c329825d0fb2 0x1e00a806706ae 0x12b415585b70e59)) (q (w 0x11643b5868b0272 0x1c7c2ce8695121a 0x12943a187230e32 0xb8e45788c31626) (w 0xb8a28fc3e10951 0x5407785fd1a92 0x176c301825d0fb2 0x107a171c8fb0c32))))) (q (q (q (q (w 0x7542ce84590ff2 0x129455487430e32 0x22bc2fe88c31626 0x18641718d4901de) (w 0xd5c00385dd0bb6 0x23ec301806706b6 0x54329825d0fb2 0x23ec12e87d905a6)) (q (w 0x10c43ec40078ca6 0x1c199833d1126 0x31ea003c65311f6 0x19e1bf811507fa) (w 0xbaa003c00711cd 0x20ac071810d09c2 0x1aca12ec2c70efe 0x97440b892701c6))) (q (q (w 0x17438a425d9126 0x272c640898705a7 0xdfc12e879f0502 0x161c04b897b1126) (w 0x17f447d8a2f0fb2 0xb8e25b84b10ca6 0xb8c270c33d0fb1 0x1e00a8007096e)) (q (w 0x16140f183cd0a6d 0x1bac36586a285c7 0x11bc1ed8a928d47 0x545f3849b083e) (w 0x1b0c4868c708e5b 0x249e10885e08eff 0x31da514c6030a32 0x1a3c0dd4a6f8722)))) (q (q (q (w 0xf744e3890903e2 0x1c5451481e311de 0x3bc4b6812b025a 0x2a9426588c30fb2) (w 0x160c3018333104e 0x1c520ddc10d11f6 0x132c09281211396 0xff43ec4909867a)) (q (w 0x262c60287fb1212 0x24cc18388170d9e 0x6ec44982c706fe 0x6ee47d8015021a) (w 0x46c08b8b8d04b1 0x1b2412989291342 0x16bc03788c30d86 0xdfc12e80f3180a))) (q (q (w 0x1e7c3fd88ef058e 0x6cc1408a871126 0x542fe833d0996 0x1502129c8af0b06) (w 0xf7421985db0ce6 0x23bc46182598b5e 0x180c199881f154a 0x224a12ec8fb0376)) (q (w 0x94c3ec825d00ce 0x5432988fb0376 0x179429a4067800e 0x1aaa0ddc1e3079a) (w 0x16bc1304253824a 0x224c47782c706fe 0x160c413833d150e 0x12dc3ec810d0962)))))) (q (q (q (q (q (w 0x20ac517425d91f6 0x97425b87d9067a 0x5400380670ca6 0x19e3598884800f) (w 0x8444bc836f063d 0x98655783b684bb 0x195a140c9811185 0x49c04f436f800e)) (q (w 0x9762be825c8ce7 0x12b45af819d1a11 0x256448689a7094a 0xf7452486ff0dfa) (w 0x14542fe83c108f2 0x97447782810d57 0xc04301836f0ce6 0x239c00388dd002a))) (q (q (w 0x1ed2140c33d0266 0x38c608836f835e 0x22c4023866e9213 0x243c25548b187be) (w 0x271e5f38a5708da 0xc1c23683751949 0x1c7c0e886d714b2 0x271c25289930e46)) (q (w 0x22c42fe84e909ca 0x1d2549c2c70782 0x7c1ba837b0cfa 0x1b2c38a83071a2e) (w 0x6bc09281210dae 0x285c33088170e46 0x11e44588a93033a 0x22bc2fe82210782)))) (q (q (q (w 0x43400a82c70266 0x229407f82d28cfb 0x13342c386b301a2 0x263460242d3812e) (w 0x263616388b18806 0x239c33e82d31185 0x54449898d0ff6 0x29643348b0885a7)) (q (w 0x12944c9871f03aa 0x2a4c08b811b1212 0x5444988af0bfa 0x259438a467d8782) (w 0x23f465b83d911de 0x29642c987b507f6 0x6bc40b8063121a 0x67433087190e3e))) (q (q (w 0xf0423c867d142e 0x224c4c687fb0bfa 0xe244614661802a 0xa0416986610cfb) (w 0xcf4473800711ba 0xb4e0d687d88503 0xa0600388dd0502 0x204a330c90f07f5)) (q (w 0x260409381291452 0x22c4f6490f8c06 0x14d429983b5088e 0x259659785f305b2) (w 0x4845b5842313d5 0x125c41c4a93824a 0x63406e815f02b6 0x25944ab809e9553))))) (q (q (q (q (w 0x160c32b8a2303ba 0x19cc199884911ba 0x19ce00388dd0502 0x2596095812d0e29) (w 0x1c46e867305a5 0x21140f188008ce7 0x1cbc0f886d70482 0x4341ee8b310cde)) (q (w 0xdf61be8c509003 0x9340f18a93102e 0x50c40088ef0a32 0x17fc4c086151186) (w 0x160c086842711f6 0x93619e82c71092 0x1b2c18383a505d5 0x2cc4400c72f0dae))) (q (q (w 0x2ecc3614a23858e 0x12941e180049527 0x1c9c36b8959172e 0xd6c1ab88fd0e5e) (w 0x288c17582ed022e 0x5416385fd1212 0x2aa2002c8af1526 0x195c32386430c92)) (q (w 0x26343fd82dd17a6 0xdf440b8281049a 0x1c46e86731126 0x144774643802a) (w 0x93419e851d0c86 0x1c46e86731126 0x93433e80150502 0x19cc4498281067a)))) (q (q (q (w 0x1c46e82d3002a 0x1425988dc800b 0xa942e84005800e 0x16d4345400788d6) (w 0x11e426088fc849b 0x52c3598ce48503 0x190e2da8ba28983 0xf7447e85db12fd)) (q (w 0x1a32339c5af0866 0x1cac50887590f26 0x24262fe8bfc8cfb 0x30ba4bfcb410a11) (w 0x180c4934a23838a 0x2a4e271865a924f 0x1782554c39b1375 0x101c12145e18c02))) (q (q (w 0x319255ac21110da 0x156a57bc3e307c2 0x176c4db4b018be6 0x7143a587930a56) (w 0x2c1c61787271422 0x2c261e0810d0286 0x19642db869b1a39 0x27843b08ced1816)) (q (w 0xd7436b890d0ed6 0x75439187190e3e 0x17f44c984a51212 0x18ac1bf82c70782) (w 0x2c2e52d8b168d37 0x7c448b8373193d 0x24a42a085470bb6 0x15062d783dd134e))))))) (q (q (q (q (q (q (w 0x34d40ee82bf0479 0x19f4253423d8122 0x1864219454787ba 0x24a435286a68867) (w 0xf0c361865d1222 0xb1c2fe899305da 0x11c1ff491786fe 0x90c488887a9683)) (q (w 0xf8c1438200968f 0x25d4476851f171a 0x14542d78b671082 0x1c9c00a85fd0442) (w 0x28443c9872b0eb2 0x74421e42018956 0x1ae430d85b30d7a 0x13943a586c10eb2))) (q (q (w 0x147c393872b09d2 0xb1c2fe84ab1542 0x1ffa143c5af0a2a 0x1b044ed85c70c32) (w 0x1e343c786cb16ce 0xb1c2fe89750f2a 0xa1e14381170a2a 0x18d45ba85eb0331)) (q (w 0x2c7c01584a48a3f 0x17f44c5895905da 0x1ffe50984aa8057 0x284e08c8845908a) (w 0x13940ac86970d3d 0x33c1ad835703ae 0xbb42518003022e 0x262c4ac802b05d6)))) (q (q (q (w 0x5664c682c70bfa 0x347233ac6750755 0x1e44605876b0b6e 0x1a741bf896313ca) (w 0x1e3435346978cbe 0x1dac5a74b518d9e 0x27843538c0b0f22 0x2d7e32e86a506fe)) (q (w 0x1dac2008cf90ba5 0x10dc5af86d314b2 0x1c2c20f849f087e 0x2f9c4ac82c70bfa) (w 0x10de07a86590cf2 0x11bc1ed89d716bd 0x45c08d8221086e 0x5407a837f1262))) (q (q (w 0xf744ef8974886f 0x186421b8b50887f 0x3d432e86970d4a 0x18ac00a82c70442) (w 0x10fc49881170236 0x29645a0443786fe 0x33b41ef872b0cde 0x13a4272872c8d2f)) (q (w 0x1a5c486873b0a12 0x5423c82c7160e 0x17f44008b068d2f 0xd6c0eb472d858e) (w 0x14f20ebc2eb05da 0x129c251880189ca 0x1b0c364890d1342 0x277e32c869f03ae))))) (q (q (q (q (w 0x301425283710945 0xdc62fe898b12b2 0x1e325a0c3c51a3d 0x1bc4ba841f036a) (w 0xf1c2dc41b58a2a 0xafc15e82628b73 0xace15986ba96a3 0x127c52f84e908a9)) (q (w 0x1b5c4ac8a110f2a 0x1a9a5b1c6cf0daa 0xa4037845513ae 0xa600a8221083e) (w 0x1872037c8830955 0x345c4bf851503fa 0x1b2c486873d060a 0x1c8c38c89590dae))) (q (q (w 0x14fc35341fd858e 0x24344948a5f0c7e 0x1b5c32e89e10d4a 0x264c391871903aa) (w 0x46c1bf85fd094a 0x128a0eac427022e 0x7c455b453f83fa 0x18760558305094e)) (q (w 0x177c2ee82df0f4d 0x1e9e1658b4105bf 0x107c35d859d1209 0x1b2c2e386690cbe) (w 0x2424391835b06ae 0x1aee5a085fd094a 0x220e2528d5b0945 0x32ca482c6651029)))) (q (q (q (w 0x356c27785b50e1e 0xb9c2408b388e1f 0x20541d283a70df2 0x1c3c20e86190c7a) (w 0x331c25283c1078a 0x1b2c4ac876b0f26 0x1cac508819f0352 0x31c4550872f0e4e)) (q (w 0x1be600a80ef0bfa 0x1e9c1b887670d75 0x1cdc0cf84ee86e3 0x129425183c70ff2) (w 0x1742277c0ef0bfa 0xbac0db863f0746 0x1b2c48689290ed6 0x13bc39187190e3e))) (q (q (w 0xdc42da84190bfa 0x3bc37c810f0226 0xaac14641b7802a 0x1af440a8457040a) (w 0x1a9466384a713ce 0x197433286cb13b6 0x18e41e387950f1e 0x6dc2ee82c905be)) (q (w 0x8841b884190b6a 0x43c08a801501de 0x14b20dbc6f90226 0x128c6638521102a) (w 0x12941e386650782 0xf9425342058bfa 0x1bec10286c3121a 0x128c1e083c70ff2)))))) (q (q (q (q (q (w 0x43c07785fd094a 0x18f2102c6190226 0x24a466385c7120a 0x81439187190d96) (w 0x44c08780ef0bfa 0x6a424042058c32 0x205415585b71516 0x167c516428d8d7a)) (q (w 0x1c5c1468cc703a2 0xf041e387f90cca 0x8142ef82c905be 0x44c0db841d0836) (w 0x3bc2fe86f9021e 0xd6c53d41b7802a 0x10ec6ad870f0b6a 0x67c4ac8793094a))) (q (q (w 0x2a843bf87271422 0x74607785fd18e2 0x7fe0ff83e30cdd 0xaae19881271a79) (w 0x156a1d1c2c71849 0x3cc21b43e587da 0x1241fd441d802a 0x285c23d89c70802)) (q (w 0x2f9c52b40498782 0x6d45b3878c886f 0x2d8c5af41b592ea 0x884272849b164a) (w 0xdfc07a80e90bfa 0x343a22bc01517ce 0x1b445af447b89ee 0x295c59285b50c7e)))) (q (q (q (w 0xdfc00a822109ca 0x7f401444ef8cd2 0xdd466d40298946 0x6ee2c281ba83fb) (w 0x25644258d1505cd 0x242a290c5fd1316 0x1bc1d2872f0d96 0x14b608a82c718e2)) (q (w 0xf0412281dd11a9 0xaac0a984a50c1e 0x2f8c3d68091057e 0x15042d787190eca) (w 0x207c53788b911ae 0x20dc2fe81271302 0xaae301833311be 0x2c240948a2911a9))) (q (q (w 0x235c2be881f1062 0x203c45c8385087e 0x237c2fe82ab1302 0x235a155c6030666) (w 0x2e3454285ad1046 0x12ac30c8a110f26 0x150646a889f03a2 0xc941b981f115f9)) (q (w 0x29842f985130646 0x29bc46b81dd0b5e 0x160c2a0810d103e 0x6dc0cb88d5101e) (w 0xccc30182ab0f9e 0x237c44f8837002a 0x6de00286550ca2 0x107469e80971171))))) (q (q (q (q (w 0x14b43e7833d113e 0x14642e242ab802a 0x2fac0e288d519ce 0x10fc46b89170d36) (w 0x8842c983891172 0x45c08d810d113e 0x14b43e7833d1262 0x195432888df06fe)) (q (w 0xf6c30c8bf2883b 0xe2425389631172 0x2424361890d1252 0x10743f8835d180a) (w 0x46c08b833d0556 0xdfc49887cf021a 0x6dc44482c70a5a 0x195400a889f11be))) (q (q (w 0x1cc20dbc0050ca2 0xe2464082ab824a 0xcf426680970ea6 0x22f402487b0883b) (w 0x54093881f1822 0x38c0db80050ca2 0x1cac52c872712b2 0x133c41840498956)) (q (w 0x1432a80490fa6 0x2cac6374049875a 0xe4459a832107ce 0x23c4fd81db007e) (w 0x1c940958c6b0ec6 0x1efc3e9881f0422 0x147410080491302 0x14328801505ba)))) (q (q (q (w 0x12ac395876b075a 0x207c3d840498c06 0x1d64093868d1822 0x80650887930e56) (w 0x208c626812b0a4d 0x1d8a293c81f0422 0x4b409581f119be 0x149c3e9867d11da)) (q (w 0x160c41384cf012a 0x1241008cf30f2e 0x194432a801505ba 0x1cac3ac80e3000a) (w 0x1262558a110f26 0x94c44c84e319fd 0x29241ef89c68a4f 0x202c68984790782))) (q (q (w 0x243c0a545418a3a 0x150404886731022 0x1244c0879b1016 0x5407183ad0c06) (w 0x1cac52c872712b2 0x6dc255819d035e 0x149c6084541867a 0x201c3d280670122)) (q (w 0xcf42a088250fce 0x5407980e3000a 0x674486873b035e 0x122033c1b70956) (w 0x19c62787bb0666 0x5416e81af033a 0xf7c1fd4049836e 0x129c0d7820080cf))))))))) (q (q (q (q (q (q (q (q (w 0x38c0c08d09009a 0x207c4094527867a 0x26042a0c80b0ce6 0xcf408686030a4e) (w 0x149c60887a48a4f 0x6bc08680e3067a 0x1616199881e8a4f 0x23b429387d3189e)) (q (w 0x1cac50887590f26 0x3424026804b094e 0x1432882dd033a 0x1240868015036e) (w 0xf0448788108093 0x149e093880b0ce6 0xafc3a38beb0d41 0x1ec42c980f90782))) (q (q (w 0x29bc2c287f5117a 0x19f42a08d430402 0x180c19989810a4e 0x19cc41887d28403) (w 0x1f4a293c7cb099e 0xd2c61781f111da 0x1d8c0438cff0076 0x1efc199812d0256)) (q (w 0x19f43e945c58b0e 0x1e5c29385c51a4e 0xccc10087b90f76 0x28443c9872b0eb2) (w 0x94c07f8cfe8403 0x22322e2c091104a 0x28ac33984791576 0xcf42e28389110a)))) (q (q (q (w 0x1f143f388070f4a 0x19540d7819d0402 0x13ac27180050ca2 0x1cac3b581b71542) (w 0x1c9c4ac84a5077a 0x12400a85fd0956 0x6dc6088af08403 0xccc00286510b0a)) (q (w 0x1a841378b2e8b8b 0x19f603f81530c1e 0x164c2e280f90e8e 0x350c2c28a6f0fea) (w 0x171600283330ca2 0xaec16c879d1515 0x1b6c260871308fe 0x1c4a15dc3330b26))) (q (q (w 0x164c15d80f90cfa 0x151c41787ed14de 0x6dc0d385c50b5e 0xaee30189810666) (w 0x150223fc19d036d 0x1432889810576 0xaee3018333036e 0x1d8c229815b02f5)) (q (w 0x91406481db090a 0x25405082bf093a 0x161c1b681af0f2e 0x1ee43dd852714de) (w 0x195419982bb0f7e 0xaee0db81a7000a 0x43460881af0f49 0x2caa242c1b7067a))))) (q (q (q (q (w 0x7bc5e98a9907d6 0x84c121824104de 0x121407c81490e72 0x19cc44686130afa) (w 0xcf42c98389110a 0x11fc15d87c50fce 0x194400a82dd034e 0x80408681b7000a)) (q (w 0x30440d787b68403 0x67440c81270577 0x19440db833d01c6 0x169428f447f800a) (w 0xdb42718a4b0b06 0x17145378ac30d56 0x11fc0ce8819024e 0x1ff419e884d0bfa))) (q (q (w 0x180c4c088c5034e 0x540db87db112a 0x11fe00286510402 0xafc11e8afb0e61) (w 0x1edc53780f90142 0x6bc40c814b0b26 0x29641ff819d00c6 0x1aac47e8a4b0e56)) (q (w 0x4342c288f107ba 0x11e40d387fd08fe 0xcf43018981118a 0x80442687db112a) (w 0x6dc0028651002a 0x1cbc36b83a28403 0x5410084ab047b 0x1b3c3858b6287ff)))) (q (q (q (w 0x11e433985d516be 0x1d45f382c70bfa 0xeb408b86590cf2 0x6dc0d783ff0236) (w 0x3d4110820106fe 0x38c260847f802a 0x6dc0d7833d021a 0x1b5c489448587fe)) (q (w 0x1c8c1ad83570046 0x12940ea89091616 0x19cc48b82c70bfa 0x121424ec117036e) (w 0xeb410083ff0236 0x29ca28fc221002a 0x147c1e18b5f09de 0x17f411084790ce6))) (q (q (w 0x45c08d83ad036e 0x121400a820107fe 0x7bc4fc8bd28a3f 0x90403082bf057a) (w 0x1e32030c2130486 0xb1c4ba82870056 0x2ac03042bd86fe 0x202c2c98713117a)) (q (w 0x24462e860f057a 0x13043f687a901f2 0x6bc1c484850a3e 0x1432882dd067a) (w 0x46c08c810d075a 0x6dc0d383ff022e 0x1a9a030c201002a 0x127c5b187191252)))))) (q (q (q (q (q (w 0x1422242c37f0bfa 0x13445928b5f129a 0x12141de881b1886 0x2f9c11087d308ae) (w 0x46c07a86650d52 0x25423d8117075a 0x1e5c23f87cb07fe 0x1ee40718201035e)) (q (w 0x1efc00a81b7034e 0x1af222bc00500c2 0x1b5c1ad8357172e 0x25d40da87950d46) (w 0x3d45f3866508ae 0xb1c1d685fd0442 0x541ff81170236 0x12740dac20106fe))) (q (q (w 0xeb410083ff0236 0x1f4222bc221002a 0x115c1de83c119ce 0x19cc3e98917038a) (w 0xeb40db80150442 0x8041ff81170236 0x90222bc1b500c2 0x1c8c0e286d710f6)) (q (w 0x11fe2fe84a51326 0x2745e681ef0e35 0x5dc319836d140a 0x11ec621815f02f2) (w 0x206c22985870f7e 0x1bdc014447b812a 0x19a432f84ef0d52 0x16e41e286650cba)))) (q (q (q (w 0x115c15e837f0bfa 0xffc08d8117036a 0x540db83ad0402 0x2f4c3c68b848053) (w 0x12161d687d10056 0x1f4c242802903a9 0x1840da8457057a 0xeb40db822106fe)) (q (w 0x45c08d8015058e 0x1a5a014c20107fe 0x206420e88c5075a 0x1ff43ed82c71426) (w 0x5410081b7131a 0x18601480050ca2 0xcf4030810d0575 0x1401486510fb6))) (q (q (w 0x1422030c0e3036e 0x1cf4334846d14ae 0x1c7c4ac802314b2 0x17f425289931616) (w 0x11e439681170236 0xf0c1e089de836b 0x1cb408d8117036a 0x206420e88c500c2)) (q (w 0x1f6c4c68a130ffa 0xeb410082c70052 0x194400a85fd0442 0x1f1a002c1b7000a) (w 0x12014c3b11292 0x235a002c1b7035a 0x11d439940618caa 0x1c6437e83fb093e))))) (q (q (q (q (w 0x296403389fc836b 0xf04393872b12b2 0x6de33483b280cf 0x242460783c30782) (w 0x14fc20f42018bfa 0x197c1e286f714ae 0x16e40ea865d0cd2 0x45c08d837f0bfa)) (q (w 0x1e4c5c642bb884e 0xaf625581d11422 0x1ff21ffc65511bd 0x277459b445781e6) (w 0x714532449d8232 0x1b0c4d3826889df 0x17f40e6828505da 0x72c6394285858e))) (q (q (w 0x7fe08d81fe8a3f 0x17f40e683c11321 0x243429e84a68a7f 0x242410086c30c32) (w 0x1292100c5fd05d6 0x268425384a31002 0x14f636186c9121a 0x1c6436b83430a3d)) (q (w 0x263c25143438e46 0x72c0db83428a83 0x1c8c36582eb05da 0x5843fa41b7858e) (w 0xf7c33743438fda 0x2684421454783ee 0x8ac11686c9044a 0x320c1c3851f05da)))) (q (q (q (w 0xeb401586cf0d5e 0xa140fc82c70bfa 0xc362e0830c844b 0x147e15089d11531) (w 0x17162e1829b053e 0x2d9c360861915ed 0x145425584a90e4e 0x12ac086868c8953)) (q (w 0x175648689a71252 0x17741658af70859 0x190e0268642885b 0x226233cca4f0a11) (w 0x2f9c4ac8a570e7a 0x19c25383df13fa 0x19f61e084790496 0x128a34bc071159d))) (q (q (w 0x2444153469b92b6 0x129c5c68af6854f 0x21dc33988728d4b 0x16bc64886a48d4f) (w 0x17cc2f880e08d4b 0xe3449940e18386 0x171618685c48be3 0x16945308b6b0a61)) (q (w 0x119c0c58a2702b6 0x14642ba85c108d2 0xa6c54c46ab824e 0x1a6a35dc5c307da) (w 0x1b062fe80f309d6 0x27e2355c6ab0d75 0x8645e7831f072e 0x1a92355c1270d56))))))) (q (q (q (q (q (q (w 0x2d9c50887910f66 0x1d543ad87590e96 0x1a9628a85f9107a 0x14fc35dc5df1331) (w 0x1a5411181388a7f 0x1dfc26e872f147a 0x3bc08a82c70956 0x1be649f84aa8def)) (q (w 0x8b41ec81f11531 0x1b1c4868a6d094e 0xf0429f46fb8d86 0x2cc229fc5fd039a) (w 0xebc5f9470b927e 0x1c6e1c6806e8e1f 0x1c7c365874d0f09 0x14943c247258e46))) (q (q (w 0x25643a58793094a 0x284403580650d96 0x12ac37c872f0e4e 0xd2035c0ef0bfa) (w 0x1c2424f475b8b5a 0x1d0a384c4e30c62 0x1dfe47187438782 0x98a3c2c5fd1835)) (q (w 0x119c513479d9596 0x147e10a851e88cf 0xe4428f84670b85 0xb145768a6688cf) (w 0x1e263c4863e8a3f 0x1f1e3e084cd10ad 0x17f407a87bd0b8d 0xdc318817e8f7b)))) (q (q (q (w 0x2742400c5350a62 0x46438d481f8542 0x46c0fb84dc8e37 0x2096163871a9047) (w 0x3d41e386bb0f79 0x3fc40046bb8bfa 0x335429a47bd879a 0x7a429a48018a62)) (q (w 0x16c2ab4843879a 0x20bc04b89a480b7 0x23b62df855290f7 0x9a2485c0f90e61) (w 0x7343698a6d0eb2 0xa5614a81b89227 0x1e72499c0b10181 0x1e763048329042a))) (q (q (w 0x1364131881f0aad 0x14fa40fc2d70622 0x28e4476453f8ade 0x27fa302c60504c6) (w 0x66412b48ed8796 0x115425342578bd6 0x1e761c8879c927f 0x24fa4a4c6091869)) (q (w 0x19a4361890d1252 0xb1c2fe85b905da 0x24fe1bf8931022e 0x320a370c6e104c5) (w 0x14a24a6c37f1226 0x6bc03b45298ac6 0x1b0c272892c80ef 0x264c1768541078a))))) (q (q (q (q (w 0x24b616385fd0b72 0x256e61b826f0a65 0x25fe31184f30c69 0x15bc2fe81cd0e41) (w 0xe561ca839c8e43 0x11ca1cec3dd13b1 0x256452c83ab044e 0x1cbc393872b0dd6)) (q (w 0x2d8c1ed89c5094e 0xdfc2fe849b14ae 0x45c1ce820117ce 0x8061638823084e) (w 0x27142d681f10a05 0x129c533863f07b2 0x1c6436b890d1252 0x27f2113c37f0e46))) (q (q (w 0x1ca44d0846d1986 0x1f22239c3c10ade 0x24a4664498f95d2 0x316a4d2c4a30e32) (w 0x1adc5288231008e 0xeb4253872f035e 0x11e2b682b7039a 0x13450e8a9f0955)) (q (w 0xadc0238ba3009e 0x26942a0404f875a 0x128c39186cb05ce 0x49c4dc49a58bfa) (w 0x287418d8544938f 0x128c2b687248637 0x13425547258bfa 0x13436587c893af)))) (q (q (q (w 0x19dc5508723038e 0x19de2fe84a3134a 0x2f9c35b890d1969 0x16d450785d093b3) (w 0x15b415b804f08e2 0x27761bf8d08809f 0x27ca4efc10d1371 0x1b2c0e682e706ba)) (q (w 0x69c3f949e78e46 0x279e4f3851a93fb 0x2af24ffcac717c9 0x2844994a2b83e2) (w 0x24ce5ca82630b86 0x104c0a283e9192d 0x2434536823100c6 0xbb41de86c30d8e))) (q (q (w 0xcd444a82c71326 0x21342fe81610af6 0x242c0a74145899a 0xcd409387531862) (w 0x2cfc496490b899a 0x24b60e6891303f2 0x30c439889b11a15 0x2062516c8950ea6)) (q (w 0x24b444a890b033a 0x6b43ed814511e2 0x23dc15b856d039a 0x292c46f88c51166) (w 0x1dea0a2c6510caa 0x17cc40f490b8722 0x2d5a40fc90b0722 0x422496cb651512)))))) (q (q (q (q (q (w 0x5ec069815f1696 0x34e2d3827304fa 0x18d4069881f0f39 0x208c49f410999ea) (w 0x7344d284e9058e 0xbc5c3817a84e7 0x16a4211844d088a 0x424069812d0256)) (q (w 0x1efc2718c6719ea 0x2a2c2f5875a81a7 0x18041aa83a501a6 0x6bc3cb85070af6) (w 0x17442da86ec81a7 0x29b43b584a7196a 0x42636186c7121a 0xeb428380d305ce))) (q (q (w 0x17f42b6892d056e 0x7344d284e509d2 0x67462087bb0a72 0x22941f4873881a7) (w 0x94a13ec0ff01f2 0x9f40a6817f013a 0xd540d787a50126 0xb9c283810884fb)) (q (w 0x4262b681cd056e 0x1f1440384cd04f9 0x9cc271857b01a6 0x139429c8109033a) (w 0x17f42b6892d09d2 0x34e1d681cd134a 0xc94499860f09b1 0x1c4c10c8079176e)))) (q (q (q (w 0x2840bf80ff01f2 0x49c485825104aa 0x221440587a9066a 0x6bc069882f0f96) (w 0x14e4300810906aa 0x9cc27186510caa 0x269427484e5033a 0x17f40e6856d125a)) (q (w 0x10f2069c1ad075a 0x2ebc3a68c0906f2 0xbb436186c7121a 0xf1c0fa859f085a) (w 0x16bc4cc8cc113fe 0x15b449682b70a2a 0x269427284e90bfa 0x3e43a34109839a))) (q (q (w 0x13340a7876d1862 0x223409388bd066a 0x34c08487d31026 0x15b44968273033a) (w 0x6b41d685fd039a 0x3e4317871081a7 0x1ebc4dc801f0126 0x43408b84e90dde)) (q (w 0x208c25184a5035e 0x222c1638227084e 0x13342fe857b1882 0xcd464d427d9176) (w 0x7fc08b8224885b 0x10b444582c7084e 0x6bc40887af0126 0x9f44708567033a))))) (q (q (q (q (w 0x22ec47187d1099a 0x34e0d683ad01a6 0xb7c36589290a49 0x150435d87230e32) (w 0x7342fe84a30e4a 0x1adc52842258ada 0x178c192879503e2 0xe04146427d8bde)) (q (w 0x1fe433287170e6e 0x1292146c10f0226 0xb7e1e38b6d12e6 0x1cbc14686cb198d) (w 0x106c10284a70592 0x1cdc1c083711746 0x44c08787f9044a 0xb7c46c889f00d6))) (q (q (w 0x8162fe82b70ada 0x12042cf88151515 0x1cdc53f89ff0702 0x16bc11286650e2e) (w 0x44c08787f90a2a 0x6a416f806b040a 0xadc46c889f0bfa 0x3372035c56d039a)) (q (w 0x32d41d581f30cca 0x29b437289e10ec2 0x1b1c4c58911121a 0x16e41bf82ed0d86) (w 0x8160e685fd058e 0x1b0c17682cb1975 0x167c2ea82258d5a 0x33044ff83c703f6)))) (q (q (q (w 0x235c28a85af1332 0x8144448c41066a 0x7342b6806b0f9e 0x235444f88d9056e) (w 0x5a40a280d31172 0x237a035c6550bfa 0x1f9a069c9e714f2 0x9cc3dc87f51882)) (q (w 0x1fcc3fb81ad0212 0x4260d387e90fda 0x203c3d680930859 0x64c0d187cf127a) (w 0x15b41028889033e 0x227c46c87f1056e 0x34c08488b911aa 0x1ae328865500d6))) (q (q (w 0x7cc52883d11405 0xc0c25540d386f6 0x1b0c4c5890d0dca 0x199466e82e90efa) (w 0x73415b85fd1046 0x3d4084c0d3058e 0x51607783ad01d2 0x51444a83351459)) (q (w 0x231447b87db099a 0x3cc3288a4b0ffa 0x2eb439541a381de 0x295c59284ab0b6a) (w 0x3bc1d68be71a12 0x1c9c65a420589ca 0x276c65a42738d5e 0xa363ca878f0d6e)))))))) (q (q (q (q (q (w 0xa3431c85b70499 0x14ac1ad83570bb6 0x814139874b0f16 0x126c27484e5033a) (w 0x7344968109056e 0x3bc1d685fd0ada 0x1af2102c0f501d2 0x7d42cf84a90592)) (q (w 0x33044ff86651a12 0x11c2d783e3033a 0x24b40848205009e 0xeb407480f50bfa) (w 0x15b415b81cd01de 0x199466e8238808f 0x7ec0fa859f0562 0x33044ff86e30d5a))) (q (q (w 0xcd446b85af0baa 0x17f408488891882 0x15b415b81cd075a 0x33a432a88d91172) (w 0x3d40778655008e 0x271c3d7404781d2 0x13340ce81af1022 0x4344dc87ae809f)) (q (w 0x13c4458427035e 0x22ec46a8cf3099a 0x1ac07181a3008e 0x6b442d40478caa) (w 0x1f1c19a8516809f 0x1f8c42b804f0f82 0x2d7a035c85b034e 0x148c3ca82870dae)))) (q (q (q (w 0x11c42da893f0c7e 0x75408d81170832 0x16e41bf84270576 0x214c430806b10a2) (w 0x1ae433885b10ba 0xcd40d78ba90f41 0x4344dc87a08347 0x7d64288427035e)) (q (w 0x3bc3e087c70346 0x216c433806b01c6 0x1954328804710ae 0x19543288b28808f) (w 0x16941c886e080d7 0x187439841a38c6a 0x3fc07c86cf0e4e 0x43408b89b90056))) (q (q (w 0x24c16388b300de 0x243449c4239918a 0xbac48486c3077a 0x1edc0498239074a) (w 0x23142fe8823035e 0x284c40c898d0ffa 0x2fb42668895058e 0x23142c0806b0fb6)) (q (w 0x147432a865111be 0x277c3db4239808e 0x1eda126c1af00de 0x12ac08681af1372) (w 0x71c17486c3121a 0xdec1ba8cdd0d7a 0x17f44118665049a 0xe7a126c2c711ee))))) (q (q (w 0x2252053c0a704aa 0x1f6c5f684cd049a 0x195432888df118a 0x3bc07a80e9075a) (w 0x2f24023823901c6 0x16bc5e987d28473 0x251446b424d8b5a 0xf641d289750c7e)) (q (w 0x1c644868929094e 0x44c03286f8850f 0x1354067872680cb 0x43c55081d10956) (w 0xcf8596 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,761166618121928791),(3,1657439573716615272),(4,421964425521710937570674693505602948218884),(8,119860593524869),(10,761166618121920564),(11,138553096519884),(13,1013431426018943123),(14,31240590312500690620991037716359217220),(19,10597046649612488209320977273741555116926250156060),(20,48384350642229),(21,69288037739148315056342265448676605958),(26,1071984270166999137),(35,626466575291704972619102617653),(36,3428041691827482327156514149826581),(39,123156576927769),(45,74357498236005667501695111),(48,139103656788064),(50,3247018792682128572423),(51,3824722098553589055442726520544150377799893045),(53,16979574809),(55,3247018804229014175766),(59,79792683087188193097859076),(79,16912728161),(82,1544804498156609574),(83,628935202221249512693071716484),(84,62871669684270893469147278),(87,450660955346230907172350394502),(94,76775312770053954499559574),(103,172882718351948749793749325986283032576019),(105,454893802491338793),(107,7969898764532966408337),(110,100067639189659),(112,68612407034893260104450180),(115,32039965665502439871258630),(120,2821379143350228848259793620047199363402489911),(123,163423802254450952530827460612),(131,6678482521300979605556),(132,17614319685423847620709753636866113540),(133,98966516703367),(142,1182075624587667308012432321767702822859759622),(143,6288235297788053268561628361850898),(155,628943666177924516973607460998),(162,262473816952464688045864853525),(172,38091501592240765474866289469630874024305456480262),(176,127007083397273),(177,846777897163399315),(178,68010157743381989851005062),(179,999886538451083406),(181,1441185968840482837),(182,4624845006277166691098761167036468),(184,5172529487603973150338552656101511),(199,1531305794707619928),(202,74659729681887830950191268),(204,9335097462319832473769),(208,8560320698774136848533),(209,42041906536141913247771881717579899037),(217,127557845835929),(218,37634960748789270405644383685800465950979744350236),(219,31149669900843607730098505227330751819672327438342),(220,8781695141208258961583),(221,1112515015532159109),(222,3579082729849721790534),(225,124804368744580),(233,55012766192337699914285081),(234,172880225866895159300061600270764493570068),(235,6247705149970195509013553187291140),(236,56826302738953897734586516),(245,810742502202318980),(246,1026915284316102788),(247,1026919682631049348),(250,294037365564899470408339682420071974232104),(254,1819512527802261548),(255,3800425643783823441927),(256,1416241615949044978285014889780261618457157673),(257,10847144907794660253702),(258,2576116112871580407073897521160213),(259,10847144912193109417990),(261,76473118411300978417762452),(269,819750800968704134),(270,1035923583082487942),(271,564561413225790614244471111833),(274,308305598454081704325748117426933275605515304930689028),(275,103069486451798677192892471),(281,35062095702039738980663304),(282,824244503850426503),(283,1108009767241474203),(284,626452067738958588115627343925),(285,7379458821943284801608),(286,1544804494867865622),(292,8523301086745326813319),(293,314468205628861285083839537220),(294,8449293402728773197848),(295,1769972931565568044),(297,6715330999293802741814),(299,5132071145749740853353853136158870),(300,4685941425714227765321),(302,9408879910273145970838),(303,139100301295668),(304,609126650177158998776142250116),(305,102266259734690),(307,76170776257927826407596201),(308,886454532439467932373360123940),(309,30528771542543550082637831),(313,125732122559053364472348679),(318,5091493932633237569719700046651433),(320,3800466178931463741513),(321,257510268550930178411675828260),(322,38387195256937462955843604),(323,56663333367567934889751806998731219005),(325,13208337187768711503919),(326,115758484547232673781022727),(330,8560329707621518287023),(334,67102983763327300746215558),(337,71937838568131166416920721),(339,15237533076320894246950),(340,1783483730447704105),(341,76772656299278158145814654),(342,10920940921525658525704),(343,3300654586388159899675400504979053442463055876),(345,1783483730447704110),(349,11601851323299758946843751361809011269608214429716),(350,21103725760614246961284747086302224406),(352,1144019320592203934),(361,16912679009),(365,837769598330101906),(367,2353017036080388916696743489470469),(369,1062975419631083653),(371,1387141674136010772),(375,16576921686),(378,631406246227570903356657623197),(379,2109625644049796111794185194225689),(381,42041541457709927084151767179805753441),(385,11806186453391546572823),(390,76775608129641511350689942),(396,92369580728360),(397,2109625644956859334816091282415654),(398,123157382332441),(399,855785096552431766),(403,9076653869361651949718),(405,57732960210173972947656861),(406,1139511323186667673),(415,210015244230715),(417,6789104464786470010908),(419,1135011022027194523),(421,7416419872882549883013),(423,9297726496392966553624),(424,45640196709260878405845030),(432,851279847053607069),(436,1139514621721690274),(439,16912613473),(443,1783483730783207455),(446,391853303447068703),(452,905324691513876630),(455,945882303675257345175426809886),(456,860288145685758111),(457,1148522920622260386),(458,1148522919883980959),(460,76472675486779576084045977),(462,38387195198408261328363561),(465,1396185707164639254),(470,548888),(473,224307217989731),(474,887298196832829572),(475,896305396087570564),(476,950348591616016516),(477,104465887043719),(484,11953940561512800755716),(488,2548009),(489,112163609419908),(490,1031423831812808851),(491,125358017388676),(498,609138438938087854518983508102),(502,113263121064070),(503,126457663250566),(506,589329584920792349826102902918),(510,170979896795158),(511,139654956302432),(513,1531277205525930013),(526,76774205897842342570958974),(527,15053020595190753755202),(529,923326993851793540),(531,572005537026596886),(532,932334193106534532),(534,972878135497531528),(535,986377388634980484),(536,572005537026596889),(537,4685936915517530628169),(539,262472608211071987804453117958),(542,3969690553971082799482829887041415022196932644),(543,4685936913868195962942),(549,62870636653083719776714888),(553,9335047910074916995096),(554,1010274529158593919472804315198),(555,1144000075715223573),(556,15237582610421116428361),(563,345766600163851215928618355942739724705942),(566,812120101421584155593287475268),(569,71282001459477308395322872580345864233),(573,23112570649984925503808945425258789169676388802584),(575,38551344259594473663763190226732097556),(578,172868607332188642691646571633166758980396139753390086),(587,14631461010),(590,4685968439065587408927),(605,572010484828921881),(608,55616823390903072157401104),(610,12101501001654193168409),(612,8301940140817106763911),(617,76473118411300978417803400),(619,1891578919879663642),(620,1071984270166614182),(621,1148555905367113890),(622,3247018800380387835926),(624,138550881624088),(631,841869352861222898475878096916),(636,109961766772808),(640,139653010940062),(641,1071984270166769830),(653,125359359230052),(655,115461492400044299175059507),(656,69288037739148315056373792295335641094),(659,304926235193437322909059146752905798410264),(660,107598678076772488547999780),(662,396364599655833625),(670,51343784359179007211323808897644527634),(671,3726638659792269549588),(675,217903743744275906798437974023),(678,828746454143238153),(679,3457018430670028456262886737584653902069178404),(682,13208364209366676987945),(684,3800484190580187103254),(688,3800484191129942917140),(700,70126110225837436143992964),(706,1144041311227420822),(713,6789163013784072274053),(714,11363649245956354228265),(715,10330573045874991194120),(716,42208100642526010571310295726876237979),(720,32946918338680239438708780),(725,138554371571884),(729,13208337187768711438383),(737,139654017433774),(738,628945781798122363267941916822),(739,93091568209844249846513669),(746,1022594089789506725320602615895),(748,3137905),(752,8523413685532104114310),(753,115461676867485037076070527),(755,9334881263145278742681),(756,5152306513329631407497292928835716),(760,572005537026596895),(762,9335052421375286984858),(770,631419546256495266526410383522),(773,227057674805279),(777,7969822202240862830646),(779,10920940892388331790341),(783,1783494729926393914),(787,2832539044521010807642478231593503470498578456),(788,104465887043734),(789,572004986331258911),(790,7674552683927042113669),(800,945894393560854487196821405758),(801,2576140873182748549373845620015108),(802,626466878297995236099029745817),(805,886458763716739087169086742566),(807,631424986976139917556459077794),(812,1751936540138848260),(813,1878064822462644244),(814,1769950938648330244),(815,1787965337157812228),(816,103669226351082535891025988),(817,14499618272979467206722),(818,1823994134176776196),(819,3318039),(820,1842008532686258180),(821,7748447747163028619411),(822,102767992528881949518528532),(823,26599578080272881146970134),(824,31133086873886977576738838),(825,38387232159455901723058249),(826,3984965138267136032816),(827,1416241615949024695875410979828395192613150740),(828,3726679202636625477705),(830,172881056776401581562117791389965275799573),(831,3318025),(832,3350793),(833,14794766178158820032578),(834,7969822201690033627269),(836,122406174453919455710953476),(837,262470492037476332793191841836),(838,945894395664112099662886666343),(840,1134994527540666500),(842,3547417),(843,99135754527523827859398673),(845,35062427851554095788269588),(848,70124486763723117422649479),(849,589388335341408687189638689899076500209670),(850,21103644626026188297265716860576784425),(851,4665508860383831871946803288547380),(853,2832539045684085306429857467509194892183314585),(856,3449129),(857,110512261243028),(859,3547433),(860,14942340130748496445506),(862,1819512527466643500),(863,1842030525603495980),(864,3579064714900516806685),(866,257522055762161382530610438152),(869,3547445),(870,2109625641027444592703873126547478),(872,3137847),(875,3547447),(877,824251650810216583),(885,3547457),(887,247610980104290664207699984388),(888,7969822195093366579335),(889,3318085),(891,3247018800380589187097),(892,3247018783885834223624),(893,6267836565041356498756154597605384),(896,314467903065360476801484333064),(897,180875569061958),(898,1108013066178961561),(900,102768029760202199719116888),(901,255042247670882103814695059464),(902,1837537925454864445),(903,32039854985041848588976134),(904,1026900988382969956),(905,900800198816596040),(906,138548264091780),(909,4685869359321881919519),(910,3449173),(912,32644723786277426175582249),(916,3514697),(918,3210062261838386741268),(920,1143994578694602878),(921,262472305979671133941301526556),(922,80273342496854),(924,819735405523927094),(927,257520848017082022251635179528),(928,3514721),(929,32644834507279763644162068),(930,257522661627172376928000983062),(931,1035908187637710950),(933,3416421),(934,3481957),(935,31435797993686594795110436),(937,7969898764533234868357),(939,3449191),(940,3481959),(944,1396163717401862163),(945,684627416702812184),(949,3481969),(950,972878684850667653),(953,42041825411449214021550671344788807833),(954,1008886589873487968),(955,138554371514540),(956,657604719426961424),(957,8523251547150365327510),(958,3726512548007385571366),(959,564533302859334660358784229396),(960,3984893076825209905169),(961,9298190461721243885704),(962,1878068121399910453),(963,107598382910851808959569961),(964,187475256262718),(965,126034354072493372836585513),(975,138548934582325),(979,1416241617112281738825708064998346019639033862),(985,107598678058756990325563397),(990,5132024103121443040291934470086789),(995,977373482948296728),(996,419247152002633912475140212974033521770502),(1003,17613609726801645310645872814238875652),(1007,107598678058756990325825572),(1013,68915560935102388437680265),(1020,15089828501747556081668),(1023,170979964411926),(1024,626467786025566774630070681732),(1028,689133764974657566),(1034,1819524075560099884),(1037,69823103940122639177228424),(1041,3247018800380387860487),(1042,4685869359321881944095),(1043,127557845835945),(1044,16913268863),(1045,8301940157860812103830),(1046,8301940153461960220805),(1048,127008090030249),(1050,8523224525002509770911),(1052,1126026915805282482),(1054,13208440770560342286377),(1056,1612358492500041798),(1057,8560320698774204096645),(1058,3247018800380387778582),(1059,12101519019901194674201),(1061,1878049427688955924),(1066,8560329705973257527462),(1073,13208440771110232440870),(1078,8560329705973257527465),(1085,8560118005452340666440),(1088,1491011),(1089,56494542842845254061162640242181898260),(1096,1328598175166021636),(1099,4624924240484863793642370216673428),(1100,1585320401323089993),(1102,139101643472968),(1104,105015240130704),(1105,98967322140813),(1106,70126110225834137407889544),(1107,9408965508355497320607),(1108,8449437547607555735699),(1109,846777347407683732),(1110,77075810226508334890238102),(1112,436897545923739677),(1114,1035926878865449012),(1120,8117414156583860117651),(1127,13208422760010325221414),(1133,269902968825080357342314709038),(1138,111527465611576750140743753),(1142,9335097462319832735945),(1146,119989097627488584571437060),(1148,7969898772228406386757),(1150,1540287703919812681),(1151,1540287703315832911),(1152,6936804533563372576901),(1153,6383334645262242160775),(1154,314468808947960346194156240900),(1155,3023205),(1156,3246933234736448290836),(1157,69822255308817260636004502),(1158,3383639),(1159,69217755442460957747232798),(1160,3383607),(1161,11474338740137988890665),(1162,131401304367238),(1163,1416236169935387045340462212260761958183223302),(1164,66498963570875804693971084),(1165,2810137),(1166,227057674412054),(1167,1544804495337644054),(1168,68009604521225754697244822),(1169,11437373172956055117855),(1170,12544308438262644023316),(1171,8523413685533043662982),(1172,3383679),(1173,9334881264245931221140),(1175,1148548762434330850),(1176,4685869359322351722518),(1178,1108013066782941337),(1179,139100301541428),(1181,13208364209916567396422),(1182,119303454654488),(1183,1416241616613557561650249685001384154911375366),(1184,12080382004),(1185,841868142127126952720231464980),(1187,3394597274163220086804),(1188,71939646596753318401589398),(1189,169878707732528),(1190,4685936921012873895977),(1191,15033417824),(1192,70126147164357731277897860),(1193,2548021),(1194,9408668240539762811030),(1195,9408668240540568117398),(1196,3416405),(1197,71335183677961894102442152),(1198,2353026940507877404979661744947236),(1199,16913268761),(1200,70126184012810432111771782),(1201,210015244730423),(1202,1135007722082852996),(1203,163424406791147737239764647940),(1204,55617266207344130883035289),(1205,1112492474403037332),(1206,16912728089),(1207,977380085454143540),(1208,626464157735285757266938273940),(1210,210015244574782),(1211,3023207),(1212,8523224525002509721750),(1213,118760746180777),(1214,67706561085271999200813081),(1215,1139540462795194525),(1216,135253420482713),(1217,1144039663100477509),(1218,139650191056927),(1219,70126110225834137407783044),(1220,9076843046387410083975),(1221,3416373),(1222,436897546057981981),(1223,51177630859696522518938014278855327750),(1224,35062095702055134022631444),(1225,3246933231987669106708),(1226,119307279974472),(1227,123157517402166),(1228,287233524912201908171026235412),(1229,8781695141206178586793),(1230,17114824800),(1231,126454307012705),(1232,3514709),(1233,3246933230887956152340),(1234,4685887374270012882964),(1235,3383655),(1236,210015244476478),(1237,2832539044521010807649430182259103491471679584),(1238,70126220762169645747732615),(1239,8523301086745796616327),(1240,9371635123209427206198),(1241,2089056),(1242,10469777494),(1243,210015244730399),(1244,7969898747490334834833),(1245,855784546461016217),(1246,972878684850651145),(1247,6493961058811382923397),(1248,138553766780969),(1249,101708449873944),(1250,1396185707164614694),(1251,65289410674553759925960849),(1252,1013411081497002132),(1253,7969822195093232361605),(1254,11843278096073809510408),(1255,109961632555080),(1256,76775054583194764595871886),(1257,86871619936280),(1258,15532901661179784798246),(1259,1540279456911384583),(1260,589437689198110861021786103860296830713877),(1261,3449175),(1262,314455812515635513231595970566),(1264,1396185707164639270),(1265,3449161),(1266,4686022467965317169190),(1268,287233524912174886024311808008),(1269,9298203974172413624516),(1270,76171071437359852419358856),(1271,227055057428550),(1272,2695465),(1273,139098690928668),(1274,626453277144609765429198618758),(1275,11363716799950899028004),(1276,139654017376430),(1277,69822882502617717389164677),(1278,125354795368545),(1279,287235338559212776993038139428),(1280,9335097462319832735908),(1281,1396149973036736550),(1282,1139514621251829917),(1283,76774980719648479999344782),(1284,1878056576125435977),(1285,609122116668432939773768941716),(1286,9224412492627606724791),(1287,1661881594988396624),(1288,3514711),(1289,396364599655809055),(1290,29319698081412988824502280),(1291,1531279404817907785),(1292,89464348029142593159110694),(1293,17614319630945720442027993338986151940),(1294,10920927384338698674214),(1295,98966516727829),(1296,812119194395110487953636663321),(1297,70126220762173494038429733),(1298,9334881264245931221125),(1299,549700692219197857197899096214),(1300,8523427196331925774470),(1301,50476711739052925419012144),(1303,16913072217),(1304,846777897297813668),(1305,564556274737573840324605558884),(1306,1950092727203282982),(1307,15200572028682915881030),(1308,1040433780048076967),(1309,8412562077158187901096),(1311,8449437548707872874653),(1312,100617461989524),(1313,139101643718728),(1314,886458763938104537795170590758),(1315,812120101089475198925517692953),(1316,12101519024299711209542),(1317,15301853284),(1318,89464347903039054343880729),(1320,1333121018595975206),(1321,103366375415941),(1322,828761849185280148),(1323,15053020599040051101762),(1324,3481929),(1325,1481748054985441300),(1326,103366375415972),(1327,188022998622278),(1328,9335097462319832473764),(1329,1531332182986653716),(1331,210015244238899),(1332,2793753),(1333,15385107028362761183300),(1334,3481897),(1335,6752283043033209102486),(1336,1950087779065298969),(1338,10920801280799883444249),(1339,819740904289386517),(1341,945879281988136329225550864404),(1342,99135754527523827993419784),(1344,8301958157414907936913),(1345,76775054583194764595806231),(1347,127008962707640),(1349,4685968447861210726448),(1350,9076838540031285583911),(1351,170982581846078),(1352,16912711777),(1353,1878122548433715220),(1354,139650795937950),(1355,7674534665130284777605),(1356,127008962560166),(1357,86871620378757),(1358,1531279404549349396),(1359,2810153),(1360,4280059004650684334100),(1361,1108011416911683768),(1362,1108011417515663544),(1363,107598235332395619655786537),(1364,1148518522240098457),(1365,860283745827127432),(1366,628943363835676546786663653508),(1367,9076694401758298259591),(1368,127008694149304),(1369,33249445004553216240173104),(1370,4706091024657652984521996463636649),(1372,9335097462319832539309),(1374,33249445004553216239992870),(1375,1855543526596149296),(1376,972878685790216327),(1378,7969822201691711414405),(1379,1607845547359404080),(1380,126458870857830),(1382,1022420481855627428),(1384,1022418282630906004),(1385,8523224525002509566087),(1386,8191210148874180280465),(1387,628947895684105556716598509716),(1388,8449437547608159715461),(1389,9076874545743393079471),(1390,9076626847213997645974),(1391,76776124413251055037677592),(1392,13208364209916567396390),(1393,8523251547150365376687),(1394,8523251547150365401238),(1395,287233524432473962368288849928),(1396,1387137825308483604),(1397,1843286),(1399,8191183131675536384150),(1401,8117414159882394960005),(1402,846777897163571333),(1403,2150190460839210870385628521054212),(1404,138548129177641),(1405,792725353370058887),(1406,38387453524891685070815270),(1407,85772108734599),(1408,9076870067983295602854),(1409,4645127415880818568710284597297176),(1410,564567155771016743521914953876),(1411,188022327418902),(1413,287233524764582911338738778120),(1414,1540287703315832905),(1415,6937118937417401663127364347551766),(1416,1135007172259405847),(1417,138553767559237),(1418,125355601207437),(1419,99135754568064471178706952),(1420,15975348768584749056008),(1421,1878056576125435972),(1422,84628054391824420939399176),(1423,56494542827987555073916949950638374916),(1424,10921224649951651635236),(1425,9408979012556504359090),(1426,15053020599039849799746),(1427,5132014196879643620484230044352657),(1428,139653010145305),(1429,139654017433777),(1430,202317321011248),(1431,70124486763719268796407943),(1432,12618036865563303157782),(1433,123155772080153),(1437,1396183508611162150),(1438,520009945263137000742232925061962292117548),(1439,1396163716931960851),(1441,1144034165945630846),(1442,9408884439712303276198),(1443,8377209626103450018907768112996405),(1444,215421516141055859897210675204),(1446,8264956578477915242521),(1447,1657381842846081063),(1448,837766848812695697),(1449,16321605477540953281576964),(1450,3726679202636625535049),(1451,13134604256868827963428),(1452,1139542110049312935),(1453,4645226451991098562256713410150425),(1454,1032535084037082625523725967380),(1456,107598678058756989990314020),(1458,25636626539),(1460,812120101089506725772310945817),(1461,108312969494662),(1463,37726427268832670557712095669331400419815276584966),(1464,13134604256868827963460),(1465,119860593524822),(1467,881448370657337264747552546852),(1469,4685743240939995267094),(1470,8412562074958963245224),(1471,139648446742625),(1472,1616826354777767958),(1474,210022760964158),(1476,77078245480477032680317118),(1477,103366442524835),(1478,210015244632155),(1479,609136625549358428175966994566),(1480,8560262142083443769477),(1481,70126110225837986101665990),(1482,139654017458350),(1483,1396172513025081391),(1487,122608969900183),(1488,1540279456911253535),(1489,252563344724350999821138575364),(1491,1724945735277625394),(1492,7969898764532966391953),(1493,235304012070974),(1495,68623971410886438107263640149265203244),(1496,227055057428502),(1497,1860043277463117897),(1498,7969822189595405648007),(1499,7969822189595405721735),(1500,210015244574751),(1501,972878684850651271),(1502,69218419646861845674139796),(1503,68915560935102388437680260),(1505,188574767890494),(1506,4685936918815998287934),(1507,824256600089026713),(1508,139099496235048),(1509,6789108968389319204997),(1510,129757876101316),(1511,1040457421293019271),(1512,15237474531176885067814),(1513,130857387728993),(1515,1724939137671037008),(1517,1035925232349929606),(1519,1616862093402554430),(1520,8449437547608159789189),(1521,1657385142991790097),(1523,1842008535035191302),(1524,12617969311017995788313),(1526,125907571761305),(1527,135801900679222),(1529,262470492037462823644113813510),(1530,8560262128887155966006),(1532,127008961847393),(1533,8486263457566811160592),(1535,8449455563656138137748),(1537,8191295734861366812822),(1538,169328347856925),(1539,70126147164355531113824388),(1540,1540287703919812687),(1542,846776247694598292),(1544,6789163011584847675537),(1545,10921224649951651635208),(1547,9076626847213997572246),(1550,972861642084778007),(1552,8302025743848535875743),(1553,188022394642499),(1557,1657385142991847465),(1558,8523251547150365376678),(1559,70126220762173494038659208),(1560,7969898764534979698823),(1563,71335183677961894102401192),(1564,71335183677961894706446504),(1566,10604380257),(1567,10604445793),(1568,127007083389081),(1569,981897982155882520),(1570,1135030815786934473),(1571,1860035030454558745),(1573,6789217068525815013509),(1575,819754098428919829),(1578,262470492037476332792856092678),(1580,572013784303386662),(1581,178283313818643190094904737796),(1582,7969822195092963901585),(1583,38387453524888384858210352),(1584,13577299091390355546160),(1585,1008926177124515936),(1586,262470492037476332790507159556),(1588,93091568209844249846685716),(1590,8560118009301034123397),(1594,163423802254450953630540414980),(1596,8264965591174996852832),(1598,113263121064073),(1599,89464348029142593159110664),(1600,972878684850643080),(1601,11437445230550093045801),(1602,10330573027183293546504),(1605,19275996696640531701773554442528407620),(1606,812120101642945084477869203524),(1608,1540279456911253523),(1609,999908531435200647),(1610,7969822201690436346003),(1611,534850247008262335703962157190),(1612,1013429226996031622),(1616,1531345377126187076),(1617,126457663250583),(1619,123615875086332472095555588),(1622,70125667467947571359719569),(1623,2150190453584401461496005454520324),(1624,12618036865563303010311),(1627,55616823417928518548480145),(1628,89464347903039054343864345),(1630,2251609940426824538008949281472556),(1631,10957861432924002099238),(1632,272378244514577812723161440294),(1633,812120101089538250969568321543),(1634,554652452634508220337224466528),(1637,9298064320797154025604),(1638,4685791270896170439204197865914464),(1639,59847953106111429574983815),(1643,7010591510957722427527),(1644,1657384043480219689),(1646,1819512527668027438),(1648,810734804546076693),(1651,1040457421158686884),(1652,1008905282778824725),(1654,12617969311018197114887),(1655,101167217795220),(1656,107598678058758090038738980),(1657,1026919681288339477),(1659,42041521148065037662562302152787787830),(1661,1040457421158785193),(1663,344402312522002173861895009716831742132357),(1665,8264848494286016135264),(1666,1031427681043259561),(1667,8523251547150365376681),(1668,16322454054790491575328774),(1670,76470756885714495001133084),(1672,6678405983748827086872),(1677,8523224525001905586323),(1680,628950011304289882315237302293),(1681,139654017171535),(1683,76775312846615698860220566),(1684,619027450555899340452879679642),(1685,6789163014883583885447),(1688,8301940157861751627911),(1689,55314222996614889862103064),(1693,519972560299817520364339758371625591390236),(1696,31435318328790635877269512),(1700,1108009216881655977),(1701,628947897455209185316324098214),(1703,16913277054),(1705,1144000077460652053),(1707,1013410531741196420),(1710,123155906789406),(1712,1008892088639291413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34ec400851911ad 0x2c7c1de843b003e 0x1b244d084a3094a 0xeac2538383131e) (w 0x148437287270f1a 0x14742fe889f11b2 0x29425341d1856e 0x2962b381fb07c6)) (q (w 0x199425588151785 0xeb407480f51a12 0x2a7c11442b181de 0x1340258045094e) (w 0xdc60ce82b08453 0x1e4c1d5838f05d1 0x1cbc50886eb0d96 0x12ac36f8247038e))) (q (q (w 0x17f468486650562 0x3bc1d680e901ea 0x29842334247833a 0x18dc0868229038a) (w 0xdd65e985190a0a 0x29841e68d3308cd 0x177417481c50a6a 0x284436587930c72)) (q (w 0x2f4c1ba84ab0e5e 0x10c05287d30a32 0x1efc12687bb048e 0xc045f68a1f0faa) (w 0x141407786370bfa 0x10e0ce82b70b02 0x7cc31f86d113c1 0x7d21bdccdd0b6e)))) (q (q (q (w 0x7d63e087c717da 0xe0664186d112e9 0x30242cd8bcd0fa5 0x141c1de811d0b9e) (w 0x128c1cfc4a50956 0x1e444ac89db0ed6 0x147431f878d0f1e 0x119e126819d0faa)) (q (w 0x1e3c4ed89d7094d 0x119e126863f08ce 0x24343b589a1073d 0x263c36186c70d92) (w 0xe0c33b824d033a 0x1f542fe82b708ce 0xe7e014851d035a 0x2844365879314f5))) (q (q (w 0x1f4c1ba84ab0e5e 0x119c1d2839f014a 0x1ee4126819d0f76 0x69c2fe8bed0f7e) (w 0xdd60d682b70b02 0x196a1cfc5c517a5 0x25d4545878d0a0e 0x119e15b85670b5e)) (q (w 0x201a238c253073d 0x1ef42388481833a 0x18dc233888d0a32 0xe94254c5810caa) (w 0x69c3f385fd06aa 0xdb428c8c3689ab 0x119c254888d0c66 0x24c209436d8b02))))) (q (q (q (q (w 0x6bc1ec83bd0f4a 0x24344d084a7094a 0x1e32254c6c30d92 0x16d41e4838f1096) (w 0x1a2c00086f30dba 0xbac3e48815049e 0x13a427284a915d2 0xdb41bc83830cee)) (q (w 0x1f9c26684d5033a 0x17f41ba87c5111e 0x6b42c08029034e 0x295c25140018a3a) (w 0x7cc0db85b50d7e 0x2d9431f835b06ae 0x1b3c3c683ab13c2 0xe0408b802b0dca))) (q (q (w 0xb1c1bf84271046 0x14742fe82b70002 0x1e344ba40018052 0x46c1cf802b10be) (w 0x109c401810d022e 0x21441638a1306fe 0x40d687c117da 0xa432a86370a3a)) (q (w 0x2f4c35584f88003 0x20bc31b8467117a 0x1aac5e9424f866a 0x13408e8c09117a) (w 0x1b0c48684a70956 0xe9448482eb0cee 0xe0c40589bb058a 0xcd41278373070a)))) (q (q (q (w 0xa431b85fd0602 0x69c3f6882f117e 0x47628e81ad0f96 0xe04086839f1179) (w 0x284c1bf84271016 0x474127c885058e 0x195431b800110ae 0xef400f88008003)) (q (w 0xa1c08ec4a5163e 0x216c032889f0a3a 0x33e2fe80ce86db 0x159c2d78a2b0651) (w 0x235c63c83970b36 0x138c00f81a30c6a 0x17ac2f985130a32 0xa1c1b684a3163e))) (q (q (w 0x17f41aa835d0fe2 0x216c03282b7106e 0x23640678197101e 0x742143c51d113e) (w 0x1940678287033e 0x227c3018bed0f9e 0x22e42c0885b11b2 0x6dc28c811c80cb)) (q (w 0x208c1c0811711ae 0x2224163837f1262 0x216c28e85fd00ca 0x22e42c088d9113e) (w 0x172c21c85a080cb 0x403240cf9856 0xe9431f40018caa 0x8a42558a110f26)))))) (q (q (q (q (q (w 0xb941ad819d0562 0x2fb402187d5049a 0x10e18082b701de 0x199466e85b706e1) (w 0x3bc1d680e901ea 0x16b45d5406586b6 0x22f42558bd31422 0xb9403280a50452)) (q (w 0x2d4a08ec8bf056e 0x243425384ab009a 0x4740ce83ab0dc6 0x13615b80f501de) (w 0x1c4c01980310a69 0x17cc16c80530c1e 0x26ec0a5814f063e 0xdcc1c2880b024e))) (q (q (w 0x10c3e58335009a 0x10e07780e30602 0x434026c39f0fa5 0x284c213838119c2) (w 0x4760778637189e 0x3d4332837b00c9 0x74607783ad01d2 0x195440387bd08e1)) (q (w 0x67428c87e70b02 0x18dc0528823111a 0x163c5d38b648453 0x47411481d10b22) (w 0x19542fe835505c2 0x25d4321411d81e6 0x24a425384ab0c7e 0x4741d586e3121a)))) (q (q (q (w 0x3bc1d680e901ea 0x19208ec043056e 0x3cc1aa82e10452 0x19644780ef0f8a) (w 0x16b42d78bd31119 0xf34319853083a3 0x223428c84710f7a 0x1940e88247014a)) (q (w 0x1f1444787e7100e 0x160408e898506fe 0x3cc07786550c6e 0x10c1278043056e) (w 0x215a021c6550c6e 0x3bc071804303ea 0x101440040438002 0x14643008551011a))) (q (q (w 0x43446b85c5029a 0x216c31b89310702 0x2094407837f0b02 0x22e449e8bed1112) (w 0x38c077804319d2 0x11c11c86550002 0x119c2eb8afc8003 0x11e1bf81f90087)) (q (w 0x19608689b90f45 0x1f92052c6550639 0x22941f48c97034e 0x1e8c04989b9073e) (w 0x109c0d78805021a 0x58462089c30be2 0x21fc43988210af6 0x11c434411d8f86))))) (q (q (q (q (w 0x6bc3d18093085a 0x21dc0ce8567100a 0x1f0c4b7811d116a 0x1954439886f014a) (w 0x192023c65110fe 0x1e8a032c427035e 0x6740d78805138e 0x1f0c4b7806510d2)) (q (w 0x21bc02380e3035a 0x194443f865510e6 0x2ba2000c001109e 0x139439785a10d96) (w 0xa0447e85b109d2 0x11e0d683ad0a7e 0x2d3c0348891040d 0x1ad43b78a510462))) (q (q (w 0x23dc0e6814508e6 0xeb407480f511d2 0xadc23c857101de 0x23f424d866080cb) (w 0x29623c828107ba 0x1b2c22c8ae90d15 0x1dac57480ce823b 0xadc391871f0d96)) (q (w 0x2cb447288ea819f 0x2d520a2c58d0b1e 0xb1c68441f5840a 0x67424f8b0716de) (w 0x1cec1ef8959121a 0x17f444c81bd0e7a 0x330a0dec0ef075a 0x107c5f383df0e06)))) (q (q (q (w 0x126c27484e50496 0xeb40fa88e3037a 0x135a102c57101de 0xd5c20f869902ae) (w 0xba44db8be70cbe 0x1144365892904e6 0x1c742ce85df0bb6 0x318c391871912b2)) (q (w 0x13cc50b87210e9e 0x3cc2fe84e309ee 0x3bc1d680e901ea 0xf040e688d90ae2) (w 0x11520abc20511aa 0x34242cf859d06ee 0x2c1c3c38be70cbe 0x24a43a68273094e))) (q (q (w 0x1c6438f8959121a 0x4241e081cd0ae2 0x3a407783ad01ea 0x11bc22c8a36840b) (w 0x49c485420787b6 0x1b2c2e380748453 0x11439186810f4e 0x12940d78a57160e)) (q (w 0xf0410380671616 0x1a6c27284790ad6 0x15ac33e40458bfa 0x18cc07f8af280cf) (w 0xef45e688010a6a 0x1d9c4ac84a50e12 0x14645e985ad1856 0x194432a88df0aea))))))) (q (q (q (q (q (q (w 0x318402385d280eb 0x15c4586872b0ed6 0x1d44788479056e 0x14fc47481ad0fb6) (w 0x69c3fe85710bfa 0x194432a88df08f2 0x330c2368c54808f 0x1d624d84e909ca)) (q (w 0x1dbc4f187410a12 0x8e623c85710ed2 0x19629c8bd300c9 0x16b403280a511e1) (w 0xadc023823918c2 0x237c45988f70ae2 0x1aaa023c6510caa 0x4342134065866a))) (q (q (w 0xde41c1811c814b 0x318454587710eca 0x1f543e8824d023b 0x11e40d682b70ae2) (w 0xadc2b8811c848f 0x205433a411d88f2 0x242c132824b8b42 0x8044458335024e)) (q (w 0x16dc2da86b919ba 0x20ec0ce8811023a 0x11e415b857111c6 0x1a6c27484e5048e) (w 0x93e29f80290bfa 0x4743b2892916c9 0x47615b857118c2 0x4742d68bd3049d)))) (q (q (q (w 0x17f434d84e909ca 0x1ae4125424f8052 0xc7c5368b208497 0x71c57483910d8e) (w 0xcd4093824b04ca 0x93c41f8813111a 0x67435c8cdd0402 0x4742c685b70b6a)) (q (w 0x1a6c27484e5048e 0x17f401484790ce6 0xa629f82b70ae2 0x116408ecb8d1105) (w 0x1d9c3b289591252 0x18c58c87228403 0xef40e280c9094a 0x14cc61b895b0142))) (q (q (w 0x11ac2cd87ad179a 0x80461585cb17c6 0x227c15b857102d2 0x80628c857511b2) (w 0x2ba41df8b8d0d15 0x1b2c425892908b2 0x1d9c3b283790706 0x15c42e88a8b0ee2)) (q (w 0x1bec1734247856e 0xef41fc8535038a 0x2e32125c5190aea 0x129442580cf0f1a) (w 0x17f4123846f0496 0x1fc41ae853f0ae2 0x236444f85fd0402 0x33e29f802911aa))))) (q (q (q (q (w 0x1adc4ac84ef0455 0x2982100c72f0e4e 0x10a45038a2703ce 0x62c4e8815b052e) (w 0x1194230805f106e 0x8042534247901e 0x15442a983d903e2 0x15d428c80cf0b5a)) (q (w 0xadc2b885fd0c02 0x1954023802911aa 0x96446b40cf8a7e 0x11c32a8029019e) (w 0x71c4ec40298ae2 0x168420f87070dfa 0x13a427280750b6a 0x8e40de8c2b0ba6))) (q (q (w 0x3bc1d682b70ae2 0x2cb203ac1f508f2 0x15c403a8b650bb2 0x2b1c5b04075856e) (w 0xfdc61540cf8b3a 0x276c3b58231094e 0x1e543c787910d6e 0x15c40678733171a)) (q (w 0x241c66c40cf856e 0x15c42ce847516c2 0x49c4db880e837b 0x18d4332827d051a) (w 0x73446c835519ba 0x9cc48283aa83eb 0x167c0fa878b0dca 0x73446c82b70b36)))) (q (q (q (w 0x2c1c4db8d0883eb 0x1d2c486892904e6 0x18640fa87870e92 0x33c2db81bd0e66) (w 0x222450b8601066a 0x964084820511ae 0x3a407a85710bfa 0x73446c80ef075a)) (q (w 0x14740ab82070782 0x195407980750fe2 0x11642da8abe819f 0x99461b410988de) (w 0x172c23a859b0b42 0x55e15b85711856 0x18fc1ef838513b9 0x243449484a7160e))) (q (q (w 0x3bc1d681570eca 0x55e2b882b70212 0x6d4117806917e5 0x129c397890d0d6e) (w 0x15442a983d903e2 0x3cc2fe81570b5a 0x1d407783ad01d2 0x14642b882b70212)) (q (w 0xfdc6098a9882af 0x1dac2538c2b07b2 0x1e3c3c886b713b6 0xadc2b88b8d0f2a) (w 0x203c0938246836b 0x1e4c4f089b71112 0xfb43978a110dae 0xf6402f81f1094e)))))) (q (q (q (q (q (w 0x6d42d685510aa6 0x15d428c81570c32 0xfc412c88d70c02 0x1fc467488d90ae2) (w 0x33c03a88d501e6 0x11c014807519d2 0xe7a014c6510caa 0x200c0328851014a)) (q (w 0x2f4c3f18867103a 0x217c0ce804790b6 0x15ac2b2806590ba 0x6b43e081a707e2) (w 0xa4328865510b6 0x114339806480eb 0xfc40d687c100ea 0x219c0d3885310c2))) (q (q (w 0xa432a885b0ca2 0x217c2b28672808b 0x1f0442e819d008e 0x69c02280ef00ce) (w 0x2184429886710b6 0xfc432a86510052 0x14742fc89428053 0x40148936808b)) (q (w 0x167c40a8b3c808f 0x1cf46308cd90b6e 0x256435c89290ed6 0x13a427287190e3e) (w 0x21ac43c8b55008a 0x11e415b85710212 0x69c35587e4808b 0x20141bf88691386)))) (q (q (q (w 0x2f4c2d6819d18be 0x6b43e1804510ea 0x18dc15b882107e2 0x1162b885050d4e) (w 0x208443489c30451 0x2ebc37e40658f86 0x9940318815162e 0x270c03281270296)) (q (w 0x1f0c435887910d2 0x19e4f88b1680cb 0x109c5a480210c2e 0x13a427286b900ca) (w 0x21e41e08b5509d6 0x38c2b8810910d6 0x8615b819d100a 0x129c58383df16a5))) (q (q (w 0xdfc35b890d0c2e 0x318462f87710eca 0x8443a8bd30b5a 0xadc02281ad033a) (w 0x862b885050d4e 0x1fe423a881508a9 0x288415685970cca 0x1cc16f8233108e)) (q (w 0x15c466185f9056e 0x1adc30b40458782 0x1004073870718ea 0x1961e085f913d2) (w 0x213c023802104bd 0x32f2010c0010052 0x28c22740298b62 0xf2c27b848b008f))))) (q (q (q (q (w 0xb9415740758b46 0x33e4a582e6814b 0xf340a6803b0a69 0x137c24b4157811a) (w 0x299c17540df81be 0x1b8c37289291316 0x37c1a941bd8756 0xbaa0fac2d7141a)) (q (w 0x806163837f1296 0xf92102c11b0a8d 0x2d605a80b30542 0x2cba103c12704a5) (w 0x158c55342298662 0x8e619886a08467 0xe22123c0951035 0xeb407b424b867a))) (q (q (w 0x93e2fd85c681ef 0x193a129c3af0ddd 0x12e423642658c0e 0xa1e1d68c5a84fb) (w 0x31d2146c3ad12cd 0xec45d14297875a 0xac62fc87b2855f 0x59216fc36105e9)) (q (w 0x3bc68440138026 0x976199825c82cb 0x99a170c3370c89 0x15c434b42678caa) (w 0x7665c581d885cf 0x27a217accef1415 0x16f418643378bf2 0xd4e2bf8ab4861b)))) (q (q (q (w 0x2bda1adc58b11b5 0xcf4260436d8762 0xa62c6802886e3 0x2b5a05ac2990169) (w 0x17e44cc429999de 0xdde2b18cc086eb 0x109a1bcc5ef0bc5 0xdac4b8437b8966)) (q (w 0xe262598a128707 0x962140c4b90501 0x12f438542598aca 0xe962af89fe871f) (w 0x1152134c1cd04d1 0x84467b43af8762 0xbee19c82fa8763 0x10f2007c00f19fd))) (q (q (w 0x185c05243bf96ae 0xf7e1b58162814b 0x9aa133c33904cd 0x12e4339426b896a) (w 0x5c603c817087cb 0xbea1d7cb65075d 0x28140d142fb8afa 0xc9409683a08347)) (q (w 0x1cc412882190776 0x180451d865116fa 0xdac1ef8a2505a2 0x2abc5e743a1865e) (w 0xf7c1d086510e62 0xb441978601144a 0xfde59487da8743 0x19544d881a71989)))))))) (q (q (q (q (q (q (q (w 0x19443fe819f0fb6 0xb44197830115ea 0x20d40c9881887f3 0xb4442687fd06d2) (w 0xcbc29c83f90ca2 0x69c46f43a18742 0x821fcc6550ffa 0xcec0b043a18742)) (q (w 0x109e0d687da883f 0x231432a88df083e 0x1cc58e44398ca2 0x136409280ae887b) (w 0x30340a58b150c1e 0xdac08085e702aa 0x1edc2d687fd1032 0x31840d38ba100c6))) (q (q (w 0x237c15b8b1705ce 0x10f43ed833b0caa 0x1a544868a590ed6 0x129439187190e3e) (w 0x23a44c1856f0bf2 0x113e44a843907e2 0x2a640f882b714e9 0x24345368be907b2)) (q (w 0x114621e868f0d26 0x179c0f482ab0b89 0x237c5e9833b07be 0xaae3008575126a) (w 0x24345d0881916fe 0x15c42d68c2b0eca 0x24d446f847917a6 0x113c2ba84510fb6)))) (q (q (q (w 0x194421c8601112a 0xe8601083a11792 0xc0459481a715bd 0x2f4221cc65511be) (w 0x158457387190446 0xffa111c5f9153a 0x194421c444f835a 0x2a4c31a44398042)) (q (w 0x2574115859b0d5e 0x179c60681c50bde 0xcec2fc836b0202 0x11561588a1a88a3) (w 0x1f6c15b845107f1 0x23a428a8563089e 0x4044b543f983f2 0x2754373445186d6))) (q (q (w 0x11445bf44598a66 0xcec382865511be 0x160422787db099a 0xe3a1fcc8c507f2) (w 0xd421c7c073022a 0x404606814b058a 0x18c5bf833b06d6 0xf740fc88df142a)) (q (w 0x19541fc838f0fb6 0xd464788867112a 0x8ac65885b308a9 0x269c153874d167e) (w 0x1c7c36b86b7121a 0x17e40fc87230e32 0x19441a842a78a2a 0xd4601083a10872))))) (q (q (q (q (w 0xeec192812d1529 0x24ac5be8d110432 0x18dc0d387b906d6 0xe3e1688603065e) (w 0xe8619681a70685 0xfe629c832f071e 0x189450680d50851 0x27d45ac826314a6)) (q (w 0x170c5e78a99037e 0x2f4c55c8adb13f2 0x6b41fc85750a32 0xcbc16886030c6e) (w 0x8645a6877487f3 0x294c17c8c79064a 0x20dc407883506d2 0xcbc16886030caa))) (q (q (w 0x22e221cc3f9032e 0x24f430a86550af6 0xcbc1a883f90872 0x1f4a1fcc6030042) (w 0x103a1d0c32f0742 0x1f455784110c1e 0x1e5c2358d11077a 0x6bc615892b094a)) (q (w 0x16bc3dc87190eca 0x17e42b181a70baa 0x180c19787cb0fa2 0x141c615441185a2) (w 0x175438c87650946 0x15744fe85f90b5e 0xcb44e784cd0c2a 0x180c19783a10822)))) (q (q (q (w 0x22f45f687d28743 0xe4416080c68823 0x310c1dd807d015a 0x28fc03a897f1a22) (w 0x166c235836b1256 0x69c2e58c2b0f72 0x17540d787650f2e 0x1efc2b382b7049a)) (q (w 0x1d619786370f96 0x2fb4056c32d139d 0x6b41d0841100ea 0x7c465f822a80eb) (w 0x31e45188325038a 0x2ccc1688a2506d6 0x23542b382b70b5e 0x180c1978655101e))) (q (q (w 0xb060cb807500c2 0x28fc63c83910c51 0x2ccc41b832f144a 0xb0432a83a1901e) (w 0x2b82160c075032e 0x11ac0f88c2b12ee 0x8d4040840f064a 0x3ec1de8775155e)) (q (w 0xb4452982f9003a 0x235428a85f90aba 0xcbc30186150b02 0x8d60c9880e803b) (w 0x74208c369178e 0x1f3c2d7832d0fe2 0x24f432a88b9106e 0xfe403a80610582)))))) (q (q (q (q (q (w 0x761a8802105a2 0x1d60d78ba90f49 0x13340d387e70202 0xb740d687c51386) (w 0x195444442c1910a 0x10c4160c2c107f3 0x2c942da8a8a8873 0x19a452b82b70ada)) (q (w 0x128c25284e5078e 0x1f42227c7d50bf2 0x45c3dd844f073e 0x89c08681190236) (w 0x195420f87cf06f6 0xdfc44086370af6 0x11562b186a4889f 0x119e3e987d50fa2))) (q (q (w 0x4040a7810d1261 0xdfc233833b099a 0x7e41bf8c5888db 0x1954564851b08e7) (w 0x159c021446d88da 0x177c51a40438b5e 0x16bc4ba8afd0f2a 0x43406b87b088eb)) (q (w 0xdec0d7833b099a 0x1f3a245c8d70fa6 0xdfc02144978086 0x2045da44a983f2) (w 0x13064b580fb0eea 0xd5431984590755 0x203c2b382b70982 0x1c142f288430952)))) (q (q (q (w 0x7e424b833b099a 0x160432a85f10916 0xdfc440844f08da 0xd4400e84390582) (w 0x1e4389444f8042 0x183c11384a288b3 0x404582814f09c6 0x22ec4e785f906d6)) (q (w 0x43419d8637073e 0x202c32a88b906f6 0x7e4021446d8be2 0x195445c846d117a) (w 0xdfc21c844f0f96 0xd44010801d0582 0x10e32a804e803b 0x343432a81a710b5))) (q (q (w 0x43406b87a0809f 0x195442d837b035e 0x1f043e3833b009e 0xb7400e88570086) (w 0x222200ec3510042 0x256454e4043835a 0x24a452c8044809f 0x1c6438f86950d6e)) (q (w 0x227c46a8a9d0e46 0xe82022c1ad11b2 0x65c0218045035a 0x45437c40438caa) (w 0x88a021c0730086 0x2b241ee851b0782 0x312c6664045865a 0x49c4858299064a))))) (q (q (q (q (w 0x1f3a06bc83705a2 0xda431a4223871e 0x4345e3859b06f2 0x1f843ee84e319b2) (w 0x2d540ce84790956 0xb0619682d1034e 0x35e3f880d70469 0x2434494876b0582)) (q (w 0x18dc54e87190e3e 0x88c19685710c06 0x88c196851b0086 0x11426742238086) (w 0x15c411185890c2a 0xc8a022c60307e2 0x155c1b989f5027e 0x2b6c4fc8c5f179e))) (q (q (w 0x180c31b8bd30b5a 0x2a1c28c857505a2 0xcb42b882b701ae 0x18dc1f88a87099e) (w 0xf92022c0450c06 0x35e3e787d30ad2 0x182111c3e5133d 0xcb42b8822304b2)) (q (w 0xb744e1804501ae 0x138c5aa40458086 0x11c206bc88b160a 0x4042f380d703d2) (w 0x222412c888d06d6 0x6744cb88070c6e 0x1143e2888901af 0x195402182dd1386)))) (q (q (q (w 0x295c0368668808b 0xf042fc8b551616 0x2a2c12687d10447 0xadc084811b022e) (w 0x1f3c1bd84790ae2 0x8d61bf83ad0faa 0x16b40a7860f0069 0xdfc1bd8c5f021a)) (q (w 0x1b5c35b854e8583 0xb0446a8a9d0e46 0x71416285f3056e 0xdac08085e7181a) (w 0x15c411a833b06fe 0x27f2160c043008a 0x46c08b858d0446 0x4241bf837b18be))) (q (q (w 0xd6c3a14379856e 0x18f42db85db0c32 0x2a7438c89290c7e 0xe860368c64871f) (w 0x1bac1d58359071d 0x23543f88a9d0e46 0xb0415b810906f2 0x1141bf83ad0ae2)) (q (w 0x2fe462f42c18086 0x4944c4814a86b3 0xadc1ac880f0eea 0x179c1ef81e90ae2) (w 0x15d4300833b0202 0x1adc59043798a32 0x16b43ca855307cb 0x18640da81c512c6))))))) (q (q (q (q (q (q (w 0x18041de870f0a6a 0x15c408485190aea 0x24c408b811b056e 0x5bc25041b586fe) (w 0x1e3437589590756 0xe820b7c63f0f2a 0x251c6a084ed09ce 0x5bc2d6855107b2)) (q (w 0x24c408d8117036a 0x14642ba860106fe 0x1fc415b85710212 0x15c415b835911b2) (w 0xdfc1d682c106f2 0x10c02282350c56 0x46c08b822282df 0x6d61ce837b11c2))) (q (q (w 0x235446b82a71539 0x15c40848145036a 0x1e43a34145856e 0x179c1ef814b03d2) (w 0x4343d8899f0202 0x6d61ce837b035e 0x5140da843f11ad 0xeb411a833b02de)) (q (w 0x10e022837f0086 0x19a4022c3af094d 0x46c08b890d1252 0xdfc1d589310dc6) (w 0x10e32a8042828b 0x18f41ed861b071d 0x1c644868929094e 0x6b43e0416f953a)))) (q (q (q (w 0x69c686422390b6 0xb7432a885b0446 0x96442f42238086 0x21742b5816e846b) (w 0x43408c8803073e 0x214c31b885b06f6 0x88c1bf83010086 0x7402182350caa)) (q (w 0x225200ec02106a2 0x5be19980438ca2 0x231446f84cd084d 0x5be0b786511062) (w 0x12111c65107ed 0x157c0024235917e 0x194452588f711e2 0x23145f68894854f))) (q (q (w 0x5bc11182a70ca2 0x88e2ae800482df 0x5be00e865502dd 0xa9e328852d10fd) (w 0x194446289810fb5 0x107440c42c18c02 0x8d21a8c8c50fb6 0x27ca11ac55d0b0e)) (q (w 0x237c4c6838906a2 0x21fc1638655054e 0x5be00e816f0ca2 0x1f141a8c1ad07f1) (w 0x2caa1c4c33d0666 0xb5c26c82630b82 0x31b40ed8391185a 0x8446938c7913f6))))) (q (q (q (q (w 0xdcc3c4438f906e 0x17cc27183230946 0x95c12881990346 0x17f415e810d14de) (w 0x66413142578c06 0x68e0d185eb0c4a 0x16bc41b889f04ad 0xe3c46b855f11aa)) (q (w 0x18dc45c8197101e 0x2ccc46c8005046a 0xd2a12bc1ad1112 0x95c18e42bd83c6) (w 0x288a12bc3890caa 0x147c3cb82ed012a 0x28443658793035e 0x349c08684ab0e5e))) (q (q (w 0xc762fe86370422 0x102c05882bf0895 0x14dc3cb8a6f0812 0x2a840e281af021a) (w 0x138c2298631134a 0x1ee43df88270bfa 0xafe0d386031302 0x335c09582bd0ec5)) (q (w 0x9441cb820914de 0x1ee43df82bf0346 0x1f4c2af87d1034e 0x26043ea8005063a) (w 0x180c4c089d30c06 0x6bc23d8796857b 0x1d8c4fd803f0076 0x844693812b025a)))) (q (q (q (w 0xafe30189810c6e 0xf643c789db14bd 0x13dc1e98536863b 0x22ec0d181dd0b4a) (w 0x29bc45e82510abe 0x20bc09385930b0a 0x1fb40eec00509f2 0x8d415e88bf0f96)) (q (w 0x69c12b83890c6e 0x12041038152857b 0x22342af888b0376 0x5844c084cd012e) (w 0x223c44287c5000a 0x81e12b8389057a 0xaf6444893d104d 0x21bc434896f12f5))) (q (q (w 0x95c15e82070f86 0x5bc00e82350caa 0xdec296825e840f 0x106449f4257822a) (w 0x220415d81d50a46 0x7561bd811b0602 0x280c253853b0fa5 0x5643678727090a)) (q (w 0x8843ea800503aa 0x1c6c180888106fe 0xdec08b811b058e 0x1e344ba88bc84bf) (w 0x75445d8159073e 0x92c45f880b000a 0xdec086811b04be 0xdfc31b82210a0a)))))) (q (q (q (q (q (w 0xb1c38d83011102 0x75632a87ce82b3 0x124a12fc159067a 0x116c2d183ef176e) (w 0xef420984170a62 0x142af847f11aa 0x203c3e788d7012e 0x19542f288b911b2)) (q (w 0x24f412f88310c2a 0x8d4163871b02b2 0x740b7820704ae 0x12ac086824a82b3) (w 0x22d431f878f13b6 0x1f0c437833d02c2 0x81c1bf825702b2 0x4ba0acc01d02de))) (q (q (w 0x28941ef832b0bd2 0x134c2f4416f9a4e 0xf7c48087390106 0x102c29b420786d6) (w 0x341426981e10c66 0x2214267882684af 0x203c0c987f084bf 0x1841c789ab0327)) (q (w 0x5412b88d50abe 0x6b444488d9104e 0x194416e813304be 0xaee11a83390caa) (w 0x1ee4108816f0641 0x1f442af81a70fa6 0xb44413801504ae 0x1f143df87d50c06)))) (q (q (q (w 0x5be19c865105ba 0x223c12bc55f0029 0xb8430186131116 0x5bc43d8981099a) (w 0x1f2a0b7c33905ba 0xaf40b78885015a 0x56411a86550576 0x157c52540ad803a)) (q (w 0xb043ed88f105c2 0x23dc462801500d6 0x56432882dd109a 0x26ac3f8406b803a) (w 0x23542af88d7033e 0xdec16e88d9002a 0x23c5ad416f822a 0x19540b784d30106))) (q (q (w 0xdec19c82350ca2 0x4541bd889d022a 0x20c0478b0282df 0x69c31387d28577) (w 0x1f543e880150abe 0xc744ba42c185ba 0x11440ef8ac9130e 0x26042668097043e)) (q (w 0xce432882c102c2 0x25c15d42c18a0a 0x8d416084d3012a 0x157c45e42bb8672) (w 0x22ec2f384510ee6 0x22fc00a8339139e 0xf5411d42c185ba 0xaec3e582c109a6))))) (q (q (q (q (w 0x235211dc339046a 0x5417082bb8abe 0x236441b87cf11ae 0x24f441886551172) (w 0x1ac1bf816f0476 0xb7419c80ad0602 0x88a035c01d02b2 0x2b6328882711ee)) (q (w 0x142c5858f0efd 0x5be32a84ce82b3 0x4cc1f88043015a 0x2b65b880048087) (w 0x1f12021c2a70085 0x12111c33d0666 0xa9e47b823b8ad6 0x4a451442c18ca2))) (q (q (w 0x1594478831d8b0a 0x225447487db000a 0x1944195c3f111ee 0xb04035434b8582) (w 0x43439642c1803a 0xffc1be8819073e 0x23a42b288f10caa 0xc04002865110fe)) (q (w 0x7403580430696 0x194447b40438582 0xccc1a840438086 0xd2e2b28bf48583) (w 0xfc400282c102de 0x5bc41342c18266 0x4cc1f882c1111e 0x15742c181588583)))) (q (q (q (w 0x56421882c082b3 0x49c0ce88108583 0x235412c88e10b0a 0x68a1a8c6371116) (w 0x243c4098a6f04a2 0x1a6c3fa84e3033a 0xc7441f8159034e 0x17f42b283f10c6e)) (q (w 0x159418e887700c2 0x5641a584cf06a2 0xfc416082230ad6 0xe7c40343898c6e) (w 0x2434583819d021a 0xe3e44486370e32 0x1e4c2e783a70c7d 0x166c3958a110ed6))) (q (q (w 0xef41f98bcd14be 0x11e4446838f094a 0x22242fe856503a2 0x133c1a8838910d2) (w 0x15ac0ac834b07e2 0x74632a82c10446 0xc741c4c67311d5 0x1d0c32a88e311b2)) (q (w 0x162c2c787d5111e 0x18dc1f881d1000a 0x15ac05641d18582 0x17e454e871f0e9a) (w 0x159402640ad8782 0x20941bd87bb021a 0xcf43e187d10f9e 0x74418082c10c6e))))))))) (q (q (q (q (q (q (q (q (w 0x740358043015a 0x20c42b287d28743 0x1c421d3c3f1099e 0x2440e283af9466) (w 0x1ebc2c98917196e 0x1fcc086811b022e 0x69c03781af1022 0x88443a82c7104a)) (q (w 0x298c67343f786fe 0x1a7c0eb43f9844e 0x14f423f83c30cb2 0x7141fc88eb17f6) (w 0x6bc08d8117122e 0x88416385fd00de 0xe7a037c37f075a 0x1e3c4ed8b07021a))) (q (q (w 0x16b424e863f100a 0x1bc43b81d797a6 0xeb431b815907ee 0x11fa037c37f0602) (w 0x28041de83d30066 0x1b0a1fbc51919ce 0x264c17683f313de 0xb1c2fe83f7038a)) (q (w 0x1bc46a887311ae 0xfc41d083a70aca 0x2b40e882c102b2 0x1be00e806b0086) (w 0x21e43c2878d16c9 0x1bc00285910b1e 0x74035804303a2 0x5240b740438caa)))) (q (q (q (w 0x7840ca820b0c2a 0x23a2037c33909a6 0xd44267416f854e 0xeba0cac3f10696) (w 0xbec08180fb0292 0x2384300883101e2 0x1594078c83b0672 0x140ca81ad074e)) (q (w 0x5bc05688d511c6 0x194419c83f100de 0x1ac021865502b2 0x19544a7401d803a) (w 0xefa021c01d0966 0xd5c2da85db0c32 0xadc0de863f12c6 0x1d344f081f30ada))) (q (q (w 0x1b0c36389111252 0x22241bf82c705da 0x1f3c1d684b10366 0x7342fe84b70966) (w 0x30c4681814e80d7 0x892056c80f024e 0x1e34494874b0562 0x52628a81cd0bfa)) (q (w 0xc7c1ae8373019d 0x203c05681270fe2 0x7ec2cf81491772 0xddc1d2833503e2) (w 0xa142d782b71112 0x1ac2ae857b11ae 0x12d445c84b1039a 0x12cc46c84b70f9e))))) (q (q (q (q (w 0x340c60e406b8bfa 0xf641f48405095e 0x284431f85ad0aa2 0x33e36b87950daa) (w 0x52628c85810c02 0x4340f885c50aa5 0x180431b83a313c2 0x20040a481598a32)) (q (w 0x14641bf880f0f7a 0x8041ae87f106aa 0x22242fe885b056e 0x526439858117da) (w 0xf643ca8b850aa1 0x248c48f84af0dae 0x180428c81490232 0x22241bf858110e6))) (q (q (w 0xe0446b414997da 0x2fb4444837f0292 0x21cc3e7806b11aa 0x12d4258885b1172) (w 0x2ee2035c4b3096e 0x1aa0a4c9230da2 0x10e00e80430caa 0x1b1c4d38a6d04d1)) (q (w 0x752035c2ed0d86 0x740e8c4b3096e 0xb4441b8410844b 0x1742134c32d0fe2) (w 0x1d2c3b2852b11f2 0x7c45708755134e 0x2abc0408129064a 0xbe40e280fb0eea)))) (q (q (q (w 0xb441348a3114a6 0x194446f85af0c06 0x107c46b85150676 0x9a4239888884d3) (w 0x12c432888df0bf2 0xadc20f88d70ace 0x9a625984b51172 0xa160fc837f08e9)) (q (w 0x9a446a8bed1112 0x22e420f88d70ace 0x12cc32888df096a 0x1954134c4b310b6) (w 0x10e00e8043044a 0x1acc12581251a05 0x5261bf81488583 0x80436182a5168d))) (q (q (w 0xb043f8835d180a 0xaf41638149101e 0x253c46b8587012e 0xcf441884b71172) (w 0x8944a085fd0962 0x7425984b50086 0xaec00a42258caa 0x25c46c88d709a6)) (q (w 0xce416e86550b0e 0x75641881d5113a 0x12cc02182250672 0x7425884b5096e) (w 0x10e1638a12803b 0x8961c88ad5144d 0x63215dc5670455 0x6b43dc42bd82be)))))) (q (q (q (q (q (w 0x24ac6b082c1834e 0x741aec0e3065e 0xdea1d0c3f10002 0x22043f387fd1692) (w 0x19ba1d2c0eb01da 0xbde08a82f70bbe 0xe9e18483d10455 0xdac59383c71941)) (q (w 0x89c0d387b901ee 0x38c3e884670bf2 0xdec08d80cd05ba 0x89e3e081af0f2e) (w 0x1adc24585670c2d 0x69c3ca839f01ee 0xadc16e824d0c7e 0x46c066810d06fe))) (q (q (w 0x1f6c2f887bb06f6 0x15ec11343af8f8a 0x1f3a113c3af08ce 0x1f121d7c4b70966) (w 0x6b43e087db044e 0x20f2113c881075e 0x237a1dfc1f91702 0x89c1e8c7cf12fa)) (q (w 0x741f880010742 0x1b407b4001875e 0xd643e881a700ca 0x11e415b85710212) (w 0xdfc3e980cd0236 0x1f6c3e2839d06f6 0x6b43ea87cb0f82 0xd7444082dd075e)))) (q (q (q (w 0x4010835d07a2 0x552000c01d075e 0x38c01082d10fd6 0x13345f68335003a) (w 0x182c05642278002 0x3cc11987f10e92 0x237c46a806110e6 0x12cc24c826910b6)) (q (w 0xcd45f68c41044e 0x18600084cd003a 0xe9a056c10d029d 0x179c60681c5058a) (w 0x2dfc113c33b06d6 0xadc0fc8567015a 0x38c433889511e2 0x8ce20f833b099a))) (q (q (w 0x8cc03a80ad06f5 0x1d619d84cd01c6 0x2341e685810825 0xefc3ba83d911aa) (w 0x43409281210d9a 0x159c2f8880f029e 0x222446b837f03f2 0x107c03a885b11be)) (q (w 0x7407180210676 0x1d60308001099a 0x564056c0cf1001 0x18042bd84cd0a32) (w 0x22241bf838111ae 0x1aba067c87310b6 0x34c1188cdd0f16 0x33c46a81cd0ada))))) (q (q (q (q (w 0x19940a68063011a 0x43408c811b101e 0x23642668133075a 0xadc3f888731112) (w 0x1ef405640cf90b6 0xdfc1aa84cd0a32 0x18042bd88df1112 0x29443448cdc815b)) (q (w 0x159c052423381a6 0x8cc46a80ad11ae 0xe8c5bd86d314da 0xeb407182b7019e) (w 0x222442d88d90266 0x3d43f888df10e6 0x9a443980f301d2 0x18403a84b30932))) (q (q (w 0x3572030c001003a 0xa64093832d033a 0x64c19a80e30c06 0x841968299024e) (w 0xcd4301801d01c6 0x12d445c40758002 0x138c19b40ad8966 0xa5c1b5806d160a)) (q (w 0x38c47481a70ffa 0x15c423c82dd0266 0x7e450a40cf90ce 0xa5c478806d07ba) (w 0xb7409981690556 0x225408c88190236 0xcec08d80cf16fe 0x302067c867112a)))) (q (q (q (w 0x49430785ad07ea 0x52c0aa8c610162 0x6bc03187670f6e 0x13dc19b8b1b1686) (w 0x206458284e309e6 0x7c416285f3108a 0x89c4788c0d162a 0x1ff4013836b0bce)) (q (w 0x260c47485f9034e 0xcec16e8133075a 0xadc462857108f2 0xaac40c402790ce) (w 0x7e416288f1108a 0x22541b58227181a 0xadc067802716fe 0x219c46288950ae2))) (q (q (w 0x2212013c0ad01c6 0x33e056833b01ae 0x7c1b5816308b1 0x1ea414b83430296) (w 0x4cc07181af034e 0x46c086833b05ba 0x1cfa06bc37f1262 0x9e431a84e308f2)) (q (w 0xf0c03685ef03da 0x179c14b8c0d003e 0x4cc071816906d6 0x15c408d833b05ba) (w 0x1940368296803f 0xadc23c83ad034e 0x2a2c084858d13fa 0x15c400f8479056e))))))) (q (q (q (q (q (q (w 0x24c408d82dd0266 0x115406b401f86fe 0x33c00f88bf1176 0x7e0568133075a) (w 0x1f8c3d0836b164d 0x2d540d381af09c6 0x38c00f885710ba 0x159c23a401f815a)) (q (w 0x202c1cf88bd03f2 0xe7c6ae406586fe 0x43403281b506f2 0x33c1bf89310be2) (w 0x217a032c0ad0676 0x964401810d073e 0x215c428862b06f6 0x2b4013801f00ca))) (q (q (w 0x1d8430b80f6803f 0x9ac58d86cf0d5e 0x5a41b58b0509c6 0xf0416e813301c6) (w 0x33b40738a16804f 0x1b8c372890d12b2 0x235401387f102d6 0x216c46c8133075a)) (q (w 0xb140fc8282804f 0xde460681c511ae 0xdfc19d836b0bce 0x12b2032c2b70ae2) (w 0x27e4150829f1506 0x7c454c855307b2 0x15d410581c50456 0x15c419d86010a32)))) (q (q (q (w 0xf740fc886280db 0x269c358806d11ae 0x5ac37186e7121a 0x203c01380650fe2) (w 0x15c415b85f10212 0x216c46f888906fe 0x1d419d801f1172 0x403080ad0042)) (q (w 0x6328801d01c6 0x24ba00fc0670461 0x8628c85750b7a 0x9e0fc83dd05ed) (w 0x18643480f30fcd 0x1963f680f310dd 0x1fd2033c45710fd 0x2036c87701e6))) (q (q (w 0x1d6432540018caa 0x1d6397872b0dae 0x19443ed80ef10fd 0xf1453540cf803a) (w 0x17e41d581450dca 0x2a3c5cb40d786fe 0x1f4a073c37f0b76 0x1f5402482bf0abe)) (q (w 0x46278333035a 0x74a024c01d143e 0x348c28140f781de 0x129c0f883d9055e) (w 0x1e3c36b89db1406 0x9fc2db863f0f2a 0x186c15941098c6e 0x80c66e89e501ae))))) (q (q (q (q (w 0x197c33286a90212 0x157c1bd87d30236 0x1407480f5058e 0x220407b87d50f86) (w 0x33c024830106fe 0x746798ce90442 0x21ba024c001046a 0x7402487cb01de)) (q (w 0x21e42b580148093 0x1f5411d40cf8002 0x33cc02480cf01de 0x1a8a024c001003a) (w 0x25d4073879519ba 0x2f9c332875f0ae6 0xb1c1bf837b0236 0x1f541d680010442))) (q (q (w 0x17f400e80f501d2 0xf8c14640cf8f86 0x2d4206bc4a70956 0x39e190824305ae) (w 0xdb427184770a11 0x7c410485490346 0x176c1b9809501ce 0x18e44ba8b8d0f2e)) (q (w 0x1d6439d8793035e 0x35c395890d1422 0x180c15f87d3049a 0x1f6c0678c4f0446) (w 0x194400280e901ea 0x6b43df87d50f86 0x60400e8a1f07e2 0x33e00085830a3a)))) (q (q (q (w 0x35e07780f710fd 0xdec0868bc50099 0x35c3e587db06fe 0x133c4138c4f0ca2) (w 0x40248583019e 0x33a461f801d19d2 0x1260e88655003a 0x7407186b30001)) (q (w 0xa9c195404d8092 0x33e0998651118a 0x78c31682c30489 0x11a439885c108ba) (w 0x50c09081370332 0x34ac28c8bd31062 0x20642b288f1073e 0x5bc1be80050b06))) (q (q (w 0x194446f806711ee 0x38c06783011486 0x4024833d003a 0x7744424067809a) (w 0x22e403288bf046a 0x1340248001067a 0x1960338637003a 0x1c241d88d2b0bc1)) (q (w 0x1464030838f100e 0x12419e80e3063a 0x17f400e804d0002 0x18603280670c6e) (w 0x29bc2c980e10331 0x20fc409890f0db6 0x38c030806d111a 0x4024833d003a)))))) (q (q (q (q (q (w 0x235c18e888880c3 0x15ac0ca8061033a 0x1340248001067a 0x159403280670c6e) (w 0x2f5c5b2406180ca 0x162c2c688d908f2 0x1574030406d800a 0x19c000806500da)) (q (w 0x6bc086837080c3 0x19607188b906f6 0x2fec3cd839f0f5d 0x6bc086814b0122) (w 0x18dc19e813306f6 0x1c240bc40cf8602 0x28e44ac8a0502ba 0x6642f086cf041a))) (q (q (w 0x203c28c81591a56 0x20dc46b87f111aa 0x3cc2b2856b019e 0xcf441283010bfa) (w 0x33e00e80e30002 0x16342c78ba70c75 0x157406740d78b22 0xdfc03280d7000a)) (q (w 0x17f40338061058e 0x1340248001003a 0x21dc18e887480c3 0x194443785650ad6) (w 0x21dc0eb887480cb 0x21a41bf85650ad6 0x21bc328887f00ca 0x1844398879002a)))) (q (q (q (w 0x19540008049009a 0x195435980ac809b 0x740718049009a 0x348444a40498002) (w 0xe5c61f404d8fb6 0xda46b082090642 0x180c45582d11256 0x74071833919de)) (q (w 0x222a030c0010092 0xbfc44681e104ae 0x29dc447836b040e 0x74071825f00c2) (w 0x8d4328833905ba 0x23c2030c0010092 0x7842f488e90abe 0x5448082ff0e62))) (q (q (w 0x354c47b836b07be 0xce416e801d01c6 0x19600080490ca2 0x12ec1ef81a70f71) (w 0x784556876280cf 0x1f4c17d81df00ce 0x38c19c8cef0976 0x40248651003a)) (q (w 0xdac5ff89aa80cf 0x38c0338d6111ae 0x19440328339003a 0x18400082350092) (w 0x235425d87d080cf 0xf3404183b4815b 0x20e5de88a909a6 0x5b446c84bb0fa9))))) (q (q (q (q (w 0x19c04180ad0abe 0xce467782dd00ca 0x12411a801d01c6 0x290a032c0610002) (w 0x1943e588b90976 0x15741a5406180c2 0x194400e804d00da 0xce403083f1099e)) (q (w 0x149a026c0010092 0xdac2b58d61074a 0x18540b780ad12d6 0xb7400e80e300de) (w 0x1841f884cf0ca2 0xc0400080490672 0xe2446c404d809a 0x15742c1816d02de))) (q (q (w 0x133c3288831009a 0xce416e806107e2 0x261a026c0010092 0x87c0ef85791946) (w 0x25c170897b02a2 0xce467784cd083e 0xbec3b989ce80c3 0x22ec2af88bd0c02)) (q (w 0x22e445f806f002a 0x33bc16e823500c2 0x7407180010672 0x1b2030c04d0092) (w 0x5bc02683510ad6 0x194403083f100de 0xbea032c0010092 0x23ac3fb86010ee6)))) (q (q (q (w 0x3c42b581a702da 0x740718cef05ba 0xce41f8806f00ca 0x4024804d00c2) (w 0x5bc032837f178a 0x194403083f100de 0x41a00ec0010092 0x7446c88d50ad6)) (q (w 0x402482dd00de 0x322a00ec06107e2 0x11e41ee85f90782 0x163c46c88eb11c6) (w 0x15f42c180050b16 0x4030801d0aba 0x12d40ea401d8caa 0x7425884b70966))) (q (q (w 0x600080490672 0x308200ec36903b1 0x17cc19140498906 0xb5c302404d8bca) (w 0x8441c98c2d0be6 0x1964c58b5c80c3 0x242c0e081bf0649 0x2c40c840678c12)) (q (w 0x97405e406d89fa 0x21b2037c2110666 0x20e2be892700ba 0x156a056c29104c5) (w 0x3a05ecb9508b6 0xedc436400f810e 0x76c61740cf8386 0x4ac06783150722)))))))) (q (q (q (q (w 0x1ec66740d7825a 0x39e2fd8c6881c3 0x22ea078c2e50755 0x30207bc5710ada) (w 0x280a01cc0390066 0x346a083c38b03e6 0x1992084c3310246 0x2a54450412d80d2)) (q (w 0x51605580c0826f 0x16520acc33d1061 0x180c5f7416b9296 0x15a425e802682db) (w 0x200421083d2804f 0x64e03c814a82df 0x6566118c91194d 0x1c4a0ccc577082d))) (q (q (w 0x45c47a41a3810a 0x8c012852e836b 0x111422085308047 0xf7452341c18922) (w 0x46608c891c83a3 0x1e620e9c6331871 0x31820eac1a7035e 0x1d9c50c83fb151a)) (q (w 0x75e23c86af0dfe 0x76630d83870c79 0x7342b783c106e9 0xadc2b38ab283bb) (w 0x7b619d887c83bf 0x154a0f9c1f30fad 0x23ec4f081f1170a 0x237447785190ca6)))) (w 0x5ac308860d11ce 0x24446418929058e 0x1e7c15b83ab0dc6 0x7b619e886503da))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(2,761166618121928791),(3,1657439573716615272),(4,421964425521710937570674693505602948218884),(7,5131994374424140835061297017135237),(8,119860593524869),(9,8302021208908934307984),(10,761166618121920564),(11,138553096519884),(13,1013431426018943123),(14,76471347307691621823561876),(15,2109610785746456650291613693935624),(16,140203236565199),(17,107598678076773038303551493),(19,3800421132487614603289),(20,33551491928950896100589612),(21,69288037739148315056342265448676605958),(26,1071984270166999137),(28,936857034120347781),(33,396364599655833631),(34,1010274537090788453358229880894),(35,71334740861516989099909265),(36,8302025743848468717727),(38,1022421581367271574),(39,1878056575856877588),(45,74357498236005667501695111),(48,631419546256306113692793381026),(50,126034501659974902867107860),(51,8523224525002106986646),(53,2353014560199092883350275873865748),(54,8301967182756440096913),(55,127005875314838),(58,103669226418631032005124134),(59,79792683087188193097859076),(65,8523413685533043662999),(79,16912728161),(82,402911936814960925253344788205450859552786),(83,628935202221249512693071716484),(84,62871669684270893469147278),(86,860289795288826018),(87,450660955346230907172350394502),(90,74357461319985226751139983),(94,628947897418293169825456177318),(103,574474000446768720772995268740),(105,454893802491338793),(107,4706091014078297540169694620868744),(110,100067639189659),(111,1728667),(112,59848063818106017361830023),(115,11363649242107862130708),(120,11806195459491289669653),(123,125357748199465),(131,11437553313092724973609),(132,1040432130579177619),(133,98966516703367),(140,1860056470931300383),(142,4259905138042208961322044174833729171271942164),(143,6288235297788053268561628361850898),(150,122406432757876082136391684),(155,1144019320592122000),(162,7674561686727914750087),(164,4685936913316292501535),(171,574473397570490594420862402693),(172,127008089907353),(176,127007083397273),(177,846777897163399315),(178,1992487067235100303366),(179,999886538451083406),(181,30527664611779644701933609),(182,16576725046),(183,5132024103121443067320130847703172),(184,631412290967281878703436603527),(199,1531305794707619928),(201,6789090952341408063623),(202,123625283024906850102599684),(204,69823915664422476025725064),(208,8560320698774136848533),(209,60451936342023283242221640),(217,127557845835929),(218,14647106643980540108804),(219,31149669900843607730098505227330751819672327438342),(220,8781695141208258961583),(221,1112515015532159109),(222,38387674696645742715863060),(224,70126147164370926223081672),(225,124804368744580),(232,6652887872659006132038855888805913),(233,76473118411324068698947752),(234,10470162529),(235,38001785876721354975390970644946016393860103929897),(236,210015244214327),(238,30528992903464736673570836),(239,4058770141607283441705),(245,810742502202318980),(246,76169152633674571492868151),(247,1026919682631049348),(249,2150098843603716459575852614696964),(250,75566387139594359240351927),(254,1819512527802261548),(255,3800425643783823441927),(256,38387674687635794682052628),(258,26599578093783680029106183),(269,819750800968704134),(270,1035923583082487942),(274,549700692145365843257385468049),(276,8560113501852780404871),(281,49183586029543711836926760661895233540),(283,1108009767241474203),(284,8560113505701406646407),(286,1544804494867865622),(291,8523328117690751852689),(292,8523301086745326813319),(293,110512261243030),(295,11363649242107861958661),(297,30225949719762040749342724),(300,572013783431176265),(304,609126650177158998776142250116),(305,102266259734690),(306,77078245444448234050519202),(307,1031448023216332969),(313,125732122559053364472348679),(318,99135754568063921825587268),(320,463924094107836489),(322,572014334193360937),(323,21761550277852453192908804),(325,13208337187768711503919),(330,8560329707621518287023),(332,76775866172376166591283348),(334,67102983763327300746215558),(337,71937838568131166416920721),(340,1783483730447704105),(342,10920940921525658525704),(344,13134550210374361489413),(349,10920936388788704559140),(350,8191340761509711290518),(352,10470228065),(361,16912679009),(365,837769598330101906),(367,77075699505508196780597405),(369,1062975419631083653),(371,12101460469257412616209),(375,16576921686),(378,74355727132377067642077332),(385,11806186453391546572823),(390,8818584112558756847766),(396,92369580728360),(397,2109625644956859334816091282415654),(399,855785096552431766),(403,9076653869361651949718),(406,1139511323186667673),(411,31435797966662247714988040),(415,210015244230715),(419,1135011022027194523),(423,9297726496392966553624),(425,571996610465446166234165280937),(429,32946955232168386186657838),(432,851279847053607069),(436,1139514621721690274),(439,16912613473),(442,31435797993684394429415444),(443,33249260523574189116170278),(445,572010484828921878),(449,76472675486779576084045972),(456,860288145685758111),(457,1148522920622260386),(458,1148522919883980959),(460,76472675486779576084045977),(465,1396185707164639254),(470,548888),(473,224307217989731),(475,896305396087570564),(476,950348591616016516),(477,104465887043719),(484,11953940561512800755716),(489,112163609419908),(490,1031423831812808851),(491,125358017388676),(495,1139511872942481555),(498,15975632526148068778020),(502,113263121064070),(503,126457663250566),(510,170979896795158),(513,1531277205525930013),(527,127007083372697),(529,923326993851793540),(532,932334193106534532),(534,972878135497531528),(535,986377388634980484),(536,572005537026596889),(537,4685936915517530628169),(539,262472608211071987804453117958),(542,693273021577906737622934560788),(610,12101501001654193168409),(612,8301940140817106763911),(617,76473118411300978417803400),(620,1071984270166614182),(621,1148555905367113890),(622,3247018800380387835926),(624,138550881624088),(640,139653010940062),(641,1071984270166769830),(660,107598678076772488547999780),(671,3726638659792269549588),(678,828746454143238153),(682,13208364209366676987945),(684,3800484190580187103254),(713,6789163013784072274053),(716,42208100642526010571310295726876237979),(720,32946918338680239438708780),(725,138554371571884),(737,139654017433774),(755,9334881263145278742681),(760,572005537026596895),(762,9335052421375286984858),(779,10920940892388331790341),(783,1783494729926393914),(789,572004986331258911),(800,945894393560854487196821405758),(814,1769950938648330244),(815,1787965337157812228),(817,14499618272979467206722),(818,1823994134176776196),(819,3318039),(820,1842008532686258180),(821,7748447747163028619411),(822,102767992528881949518528532),(823,26599578080272881146970134),(824,31133086873886977576738838),(828,3726679202636625477705),(831,3318025),(832,3350793),(833,14794766178158820032578),(834,7969822201690033627269),(838,945894395664112099662886666343),(840,1134994527540666500),(842,3547417),(857,110512261243028),(859,3547433),(862,1819512527466643500),(864,3579064714900516806685),(866,257522055762161382530610438152),(869,3547445),(875,3547447),(885,3547457),(888,7969822195093366579335),(891,3247018800380589187097),(896,314467903065360476801484333064),(898,1108013066178961561),(902,1837537925454864445),(903,32039854985041848588976134),(906,138548264091780),(916,3514697),(922,80273342496854),(930,257522661627172376928000983062),(933,3416421),(934,3481957),(937,7969898764533234868357),(939,3449191),(940,3481959),(944,1396163717401862163),(949,3481969),(950,972878684850667653),(955,138554371514540),(956,657604719426961424),(957,8523251547150365327510),(958,3726512548007385571366),(960,3984893076825209905169),(961,9298190461721243885704),(962,1878068121399910453),(965,126034354072493372836585513),(975,138548934582325),(1007,107598678058756990325825572),(1013,68915560935102388437680265),(1023,170979964411926),(1028,689133764974657566),(1041,3247018800380387860487),(1042,4685869359321881944095),(1043,127557845835945),(1044,16913268863),(1045,8301940157860812103830),(1046,8301940153461960220805),(1050,8523224525002509770911),(1052,1126026915805282482),(1056,1612358492500041798),(1057,8560320698774204096645),(1066,8560329705973257527462),(1078,8560329705973257527465),(1088,1491011),(1099,4624924240484863793642370216673428),(1105,98967322140813),(1106,70126110225834137407889544),(1107,9408965508355497320607),(1110,77075810226508334890238102),(1112,436897545923739677),(1120,8117414156583860117651),(1127,13208422760010325221414),(1142,9335097462319832735945),(1150,1540287703919812681),(1151,1540287703315832911),(1152,6936804533563372576901),(1153,6383334645262242160775),(1158,3383639),(1160,3383607),(1161,11474338740137988890665),(1162,131401304367238),(1164,66498963570875804693971084),(1165,2810137),(1168,68009604521225754697244822),(1170,12544308438262644023316),(1172,3383679),(1175,1148548762434330850),(1176,4685869359322351722518),(1181,13208364209916567396422),(1188,71939646596753318401589398),(1190,4685936921012873895977),(1192,70126147164357731277897860),(1193,2548021),(1194,9408668240539762811030),(1195,9408668240540568117398),(1196,3416405),(1199,16913268761),(1200,70126184012810432111771782),(1202,1135007722082852996),(1204,55617266207344130883035289),(1206,16912728089),(1210,210015244574782),(1212,8523224525002509721750),(1213,118760746180777),(1216,135253420482713),(1220,9076843046387410083975),(1221,3416373),(1224,35062095702055134022631444),(1226,119307279974472),(1229,8781695141206178586793),(1230,17114824800),(1232,3514709),(1233,3246933230887956152340),(1235,3383655),(1236,210015244476478),(1238,70126220762169645747732615),(1239,8523301086745796616327),(1241,2089056),(1242,10469777494),(1243,210015244730399),(1244,7969898747490334834833),(1246,972878684850651145),(1247,6493961058811382923397),(1248,138553766780969),(1250,1396185707164614694),(1252,1013411081497002132),(1253,7969822195093232361605),(1254,11843278096073809510408),(1256,76775054583194764595871886),(1264,1396185707164639270),(1269,9298203974172413624516),(1270,76171071437359852419358856),(1275,11363716799950899028004),(1276,139654017376430),(1277,69822882502617717389164677),(1282,1139514621251829917),(1283,76774980719648479999344782),(1284,1878056576125435977),(1287,1661881594988396624),(1288,3514711),(1290,29319698081412988824502280),(1291,1531279404817907785),(1294,10920927384338698674214),(1303,16913072217),(1304,846777897297813668),(1311,8449437548707872874653),(1312,100617461989524),(1314,886458763938104537795170590758),(1316,12101519024299711209542),(1318,89464347903039054343880729),(1320,1333121018595975206),(1321,103366375415941),(1322,828761849185280148),(1323,15053020599040051101762),(1324,3481929),(1325,1481748054985441300),(1326,103366375415972),(1328,9335097462319832473764),(1332,2793753),(1334,3481897),(1336,1950087779065298969),(1342,99135754527523827993419784),(1344,8301958157414907936913),(1347,127008962707640),(1349,4685968447861210726448),(1352,16912711777),(1354,139650795937950),(1355,7674534665130284777605),(1356,127008962560166),(1357,86871620378757),(1358,1531279404549349396),(1361,1108011416911683768),(1362,1108011417515663544),(1364,1148518522240098457),(1365,860283745827127432),(1367,9076694401758298259591),(1368,127008694149304),(1372,9335097462319832539309),(1374,33249445004553216239992870),(1376,972878685790216327),(1378,7969822201691711414405),(1382,1022420481855627428),(1384,1022418282630906004),(1385,8523224525002509566087),(1388,8449437547608159715461),(1389,9076874545743393079471),(1390,9076626847213997645974),(1393,8523251547150365376687),(1394,8523251547150365401238),(1396,1387137825308483604),(1397,1843286),(1399,8191183131675536384150),(1404,138548129177641),(1405,792725353370058887),(1407,85772108734599),(1408,9076870067983295602854),(1410,564567155771016743521914953876),(1411,188022327418902),(1414,1540287703315832905),(1415,6937118937417401663127364347551766),(1416,1135007172259405847),(1417,138553767559237),(1418,125355601207437),(1421,1878056576125435972),(1425,9408979012556504359090),(1426,15053020599039849799746),(1429,139654017433777),(1432,12618036865563303157782),(1437,1396183508611162150),(1439,1396163716931960851),(1442,9408884439712303276198),(1447,1657381842846081063),(1448,837766848812695697),(1460,812120101089506725772310945817),(1461,108312969494662),(1465,119860593524822),(1467,881448370657337264747552546852),(1469,4685743240939995267094),(1470,8412562074958963245224),(1476,77078245480477032680317118),(1479,609136625549358428175966994566),(1480,8560262142083443769477),(1481,70126110225837986101665990),(1482,139654017458350),(1487,122608969900183),(1496,227055057428502),(1497,1860043277463117897),(1499,7969822189595405721735),(1501,972878684850651271),(1503,68915560935102388437680260),(1509,6789108968389319204997),(1510,129757876101316),(1511,1040457421293019271),(1513,130857387728993),(1517,1035925232349929606),(1519,1616862093402554430),(1520,8449437547608159789189),(1523,1842008535035191302),(1524,12617969311017995788313),(1526,125907571761305),(1537,8191295734861366812822),(1538,169328347856925),(1539,70126147164355531113824388),(1542,846776247694598292),(1544,6789163011584847675537),(1547,9076626847213997572246),(1557,1657385142991847465),(1559,70126220762173494038659208),(1563,71335183677961894102401192),(1566,10604380257),(1567,10604445793),(1570,1135030815786934473),(1571,1860035030454558745),(1582,7969822195092963901585),(1584,13577299091390355546160),(1590,8560118009301034123397),(1598,113263121064073),(1599,89464348029142593159110664),(1600,972878684850643080),(1601,11437445230550093045801),(1602,10330573027183293546504),(1606,812120101642945084477869203524),(1608,1540279456911253523),(1609,999908531435200647),(1610,7969822201690436346003),(1612,1013429226996031622),(1622,70125667467947571359719569),(1623,2150190453584401461496005454520324),(1627,55616823417928518548480145),(1628,89464347903039054343864345),(1633,812120101089538250969568321543),(1637,9298064320797154025604),(1639,59847953106111429574983815),(1644,1657384043480219689),(1646,1819512527668027438),(1655,101167217795220),(1656,107598678058758090038738980),(1661,1040457421158785193),(1667,8523251547150365376681),(1684,619027450555899340452879679642),(1688,8301940157861751627911),(1700,1108009216881655977),(1701,628947897455209185316324098214),(1703,16913277054),(1707,1013410531741196420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2566788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7b41bf899d11f5 0x13f4601851083db 0xcd40f688928407 0x81e2b88c6083db) (w 0x150c0e285130a65 0x82653687590456 0x82e1158caf05d1 0x154c2a8805f0435)) (q (w 0x72c1e1899080bf 0x87e00088708437 0x26663680990485 0x18fa111c00116e5) (w 0x159464642278b6a 0x14642ba8550846b 0x4843bc423b8c02 0x936049808d0f36))) (q (q (w 0x202c3d481210345 0x5540a78bbb049a 0x93600088868347 0x18fc2db85b506b5) (w 0x26dc1c286190c36 0x9762ba853484af 0x8543bd829f1291 0x12e412c425f84a2)) (q (w 0xccc2be8c2e84d3 0xce01989ec84d7 0x904114808b019d 0x8a608483310422) (w 0x9e641980011091 0xb1c07480f50011 0x9fe00087348013 0xa0e26180ef1539)))) (q (q (q (w 0x2a642a9865313f1 0x170a146c6010aea 0xa5e2ab85510536 0x2e3a153c0731909) (w 0x438a42ab8af6 0x10bc211842916e6 0x16044f542af84f2 0xaae30082aa8567)) (q (w 0x12d421e8a691539 0x48c0948734857f 0x21403c87348247 0x1fc045873485c3) (w 0x4600882ae80ff 0x2e4a045c07d0289 0x195a0a2c57b07ce 0x1ec4d6401d803a))) (q (q (w 0xaee15b82ba80f7 0xb960fc83dd0cdd 0x5fa02dc05b171d 0x9720bbc177068e) (w 0x12244f6425d8a32 0xb8e1e682e3082e 0x2c046819907dd 0x1e7c07981bc8333)) (q (w 0x7420dec5fd0ff6 0x87c43e41d1897a 0x16ac128805e843f 0x2dac1f6853308c6) (w 0x16c02e89eb079a 0x53217bc00d0a32 0x2f7c2aa42fb81fe 0xc5607c89c885ff))))) (q (q (q (q (w 0x1b5c0fc8b3b05fd 0xa1217fc5550eba 0x11e461542858ace 0x1b5c3ab8a44863b) (w 0x14d422380328657 0x1e3a019c1e30a66 0x78e31d87950656 0x18ea195c0df0b31)) (q (w 0x9bc030434386fe 0x269c4948640868f 0x176c55e434b8b5e 0xd461bf85af03c6) (w 0x21921acc29f0b85 0x9c4056435d89c2 0x33417640ad868a 0x1b4c36383a3023e))) (q (q (w 0x5a138c37f058e 0x2e22024c04909f6 0x94a1b6c3ed08c2 0x94e25284a30876) (w 0x794299827b14b9 0xe4c1ac855286e3 0x18240fa82f90626 0xc5c335437985a2)) (q (w 0xca218bc2d105f2 0x182410a81b9053e 0x118c1a2837886fb 0x146430488550652) (w 0x17b412a801905a2 0xbe21bcc0db01aa 0xd1616883450626 0xe0629a87770a65)))) (q (q (q (w 0x7d4572836305e2 0x36c2f682550a32 0xd141bc855281b7 0x146430480d501b6) (w 0x136c6a5885481b7 0x146416880db0bee 0x95412d80190c12 0x2b94179838083eb)) (q (w 0xd340fa831701a2 0x17dc11b86250692 0x1464304825501b6 0xdc413140db85a2) (w 0x36c00c8519042a 0x17dc326835883eb 0xb4406880d50652 0x7d42a9885508c6))) (q (q (w 0xbf206ac6090a32 0x8de0f2853304f6 0x8dc131832f15b5 0x36c0fa855301aa) (w 0xb4428c86090032 0x210c0d08ad88033 0xdf42e140d583d2 0x21542a9805d07d6)) (q (w 0x146416886090432 0x215206dc01904fe 0x8540dc85c107da 0x210c0d082fd06d2) (w 0x146406d800b03d2 0xd8c13140db85a2 0xf3c11b82fd0b56 0x210c29a85330342)))))) (q (q (q (q (q (w 0x6fc10c83b703d2 0x18242a985510372 0x68600c82d10a32 0xe4c06f83691a51) (w 0x36c59186210b7e 0x68416885191572 0x21541978aae81b7 0xb4428c86090432)) (q (w 0x6606d80190e2a 0x146400c832f01a9 0x31a00cc27905a2 0x13ec0c540d5891a) (w 0x22b414c40db82be 0xaba0d0c2d114aa 0x1f3207ec0fd020a 0x442c41058002))) (q (q (w 0x662ba80188373 0x2194461831d11b9 0x11342248bcc837f 0x64e092819283d3) (w 0x7420fac5f90fbd 0x130c15341d18ad2 0x8de28c828c842b 0x6820a2c4210289)) (q (w 0x3d410d41a199de 0x23e04782e28437 0x75a004c3ad0011 0xa4c05c41d78ada) (w 0x21f205cc0c90182 0x5fa064c7d901de 0x956451817704ea 0x42024c0490a21)))) (q (q (q (w 0x2542008c15f02b6 0x98e28c8cfb03c2 0x5dc0bf82750081 0x14d2020c4430882) (w 0x230a0bbc577079a 0x1da13ac8b70002 0x1e7c3be4077835a 0xf401d853511ce)) (q (w 0x2454042814b01fe 0x87445387150a96 0x15c16285ef05b2 0x25544ab8aef03e2) (w 0x23ec1cd8191009a 0x13619a8865024e 0x23ba13dc55b11dd 0xa16543827f850a))) (q (q (w 0x239c432894d11dd 0xa362c085870af6 0x17438a803d12c1 0xf609d80d1114a) (w 0x4c406b83331a0d 0x2a72098c00d1536 0x1594002413b896a 0x230c51788ef0527)) (q (w 0x23cc265882b02b2 0x230a153c8d110ca 0x352447784b10526 0x224c301806f104e) (w 0x23cc15387d9022a 0x12153c8d110ca 0x161c517886511e6 0x234443282a70aba))))) (q (q (q (q (w 0xa4e4798292854f 0x23bc149882b1185 0x234443284cb02b2 0x21f41fe83a285c7) (w 0x157c473826705e3 0x23bc47d80051126 0x161c5588653104e 0x1f6443288f3098e)) (q (w 0xbf614988c285e7 0x1464019826305e1 0x1447d856b11ce 0x15f403786531126) (w 0x219447982fd11de 0xb8c17988c30fb2 0x28ba153c8d1054e 0xa9c25b87d90496))) (q (q (w 0x224a153c8d110ca 0xcc041826305e2 0x15742b588e70a32 0x12f417e800511de) (w 0xa9c086886511e6 0x230c468865311f6 0x28bc14988ee85c7 0xb8c3ec84cb02b2)) (q (w 0xa4e46888651186 0x205c64086f10e29 0x99c047887d0292 0x23e04b8587098e) (w 0x131c047803d0d65 0xbca01ec8ef0b0e 0x224c01e87d9096e 0x131c2c38ab1104e)))) (q (q (q (w 0x43432988fb0526 0xf643288d1054e 0xd7408a833905e1 0xf4199889311a2) (w 0x205a01ecd4f10ca 0x23e32988fb0c56 0x1ed20a4c4b51261 0x1c7c03c8a5905ce)) (q (w 0x38c07d84a50e2a 0x4340a9876d029e 0x239c58985f90292 0xf410f833b050a) (w 0x194c47d837f07e2 0x1b12133c4b50996 0xf6454c88e70ade 0x27842538cdd03e2))) (q (q (w 0x23cc488890d020e 0x31fa142c2b500e2 0x15c453e42938ade 0x15d428c829707b2) (w 0x1ab437e829311ce 0xf403882b5050a 0x23c27e865311f6 0xa163008267096a)) (q (w 0x14143618c050361 0x243449480448363 0xdfc47782850362 0x604099865311f6) (w 0x13ec27e8017086a 0x45c3348665011e 0x22bc0da869d1046 0x99c16385fd0436))))))) (q (q (q (q (q (q (w 0x2c32022c03d096a 0x7e42b483dd00ea 0x8f45834075896a 0x99c03a8045011f) (w 0x194c47d837f007a 0xf415b816a808b 0xeaa0d8c2c706fe 0x61c1aa80c5054a)) (q (w 0x28c54084f502fe 0x5c3da87fb091a 0x13f407181a9033e 0x1a3c40b843d09f6) (w 0x12f462381970dc6 0x23ec1bf80450fb2 0x10c2022c03d0ca6 0x325415740a3897a))) (q (q (w 0x1a142f88817176e 0xcfc0e781f282ff 0xeac3b08231045e 0x1bac36b86b71252) (w 0x1e0438386fd0b3e 0x2a1c4738b130802 0x15c423e870111de 0xdfc1f888af11e6)) (q (w 0x132c01e82b500e2 0x1ed20c3c3f1145e 0x23ec517818702fe 0xfc4265833b0ca6) (w 0x2e3c23283ec82ff 0x15d419589890316 0x23ba0dac6010a32 0x5343fd81b500ea)))) (q (q (q (w 0xc0411080e301e6 0x43443e863707e2 0x27ac222851081e7 0x24941de84e3179a) (w 0x6dc28c8575094a 0x45c079807511de 0x8142fe88af11e6 0xf425a887d058e)) (q (w 0xdfc022808f11ce 0x5fc43e8825102e 0x23e25a80a30fb2 0x1b4c3c58a6d0465) (w 0x15bc45788f30d9e 0x33740d840f38782 0x3a433280f3020e 0x23c0e683c11346))) (q (q (w 0xb1c2fe82050436 0x28c3ec817f10fa 0xf445788f3096a 0x2ac10b8a06811f) (w 0x1ed45c7805b1532 0x28445f481a907b2 0x15d428c86010602 0x154c2d683428147)) (q (w 0xc1c18585dd03e2 0x15d405186d50f26 0x4541bf86370a32 0x28e0cb88170c02) (w 0x724357874b03e9 0x177c16681f3055a 0x1ffc2b783070616 0x239c15f80ed01ca))))) (q (q (q (q (w 0x9c03988ef0146 0x12c426587d9022a 0x22bc479837f011e 0x116022803d0442) (w 0x23e0ee85df1345 0x28e19a80451125 0x522055c0bb016d 0x205c4498b11071a)) (q (w 0x39657c8230816f 0x16b40298b0115a5 0x180c4778c7d0e2a 0x54c18a876d1516) (w 0x28c2b880b704b2 0x23ec26588c3145e 0x11ac01e82b70ca6 0x1db438a40ed91a2))) (q (q (w 0x41e0cd87b481e7 0x6040768149891e 0x5fe243810681db 0x194c47d81bd01da) (w 0x239a076c03d056e 0xfb411d8cd904ae 0x23bc2d6876b0f26 0x2a2c3958a110252)) (q (w 0x15c458380b704b2 0xadc45788c3145e 0x52408688d10302 0x11ac01e80ed02fe) (w 0x5e205bc65311f6 0x120c24480ff0022 0x2dec46183550f3e 0x4844498715008a)))) (q (q (q (w 0x23ec0868127024a 0x143c01e82b70ca6 0xcd469880f28023 0x2cc05340ed8996) (w 0xaf41aa818b02f6 0x38c085820102be 0xb7447d87150992 0x7b2053c8930026)) (q (w 0x2c3b6829d02be 0x123c00980ed014e 0x194c2658c450912 0x143c01e8505056e) (w 0x2ec0b340138a1a 0x9ea04dc7150136 0x1ed419287010be6 0x2e5404d807900a6))) (q (q (w 0x18c63e860315de 0x54c0a7876d1126 0x230c51780a3008a 0x23ec26582210026) (w 0x143401e82b70ca6 0x2f2009c8d10022 0x2bbc0298ad30be6 0x1db444981670852)) (q (w 0x23bc0b68153029e 0x1c438080a3008a 0x120c3da88c3145e 0x44009845f090e) (w 0x212446880b7102e 0xadc32988fb0996 0x462fe850d007a 0x6441018ac10155)))))) (q (q (q (q (q (w 0xcd42168aef063e 0xe144498817024e 0x23ec265837306fe 0x4e286850f0ca6) (w 0x1c04449816d182d 0x230c51787b5030e 0x20403c805311a2 0x1db403180fb0e2a)) (q (w 0x23ec2658153029e 0xcec01e82b70ca6 0x2ac413f409b843e 0xcec32988fb007a) (w 0x230c02288d08147 0x28e32988fb0146 0x29e6ab82d11589 0xcec04d80a31126))) (q (q (w 0x132c0098011043e 0xcec26580a68023 0x28c4494013843e 0x41a009c21f0026) (w 0x6f407f8155010a 0xcd46ab8817070a 0x194c47d84cb024e 0x216009803d056e)) (q (w 0x12bc3da83d91959 0x28e46888170336 0x1c545c883d9095d 0xa3405181250242) (w 0x132c46880451186 0xe8c36a8a110022 0x23ec00980851126 0x822009c10d0ca6)))) (q (q (q (w 0x7e415b83510b36 0xbea042c5670b5e 0xfa438a40a3811a 0x28c0a6841501f2) (w 0x4644608816814f 0x8c438a86ad0036 0x28c05380630102 0x15b40b583550f3e)) (q (w 0x132c4738145039a 0x4c008803d056e 0x230c146837f058e 0x194c47d88d1008a) (w 0x97400d82548157 0x1c54155840507ce 0x55c0538081028e 0x2ac552851903da))) (q (q (w 0x132c01e82210c02 0xc0416e80130022 0x234402288c3051a 0x46282865311f6) (w 0x2534369808511cd 0xa3400888ef1906 0xdfc46880451186 0x4632988fb007a)) (q (w 0xc9400dc2d901d9 0x3b2022c3350c06 0xadc1d5879f062a 0x294453686e9066a) (w 0x239c01e804503e2 0x6c191404597da 0xcd4301804506e6 0x1db456087148037))))) (q (q (q (q (w 0xdcc191831f05b2 0x2c4c0e689a2808b 0x1c044778bcf11ce 0xc944688a2f058a) (w 0x1e402980550f6a 0x54c03188c30c06 0x15619a814f01c6 0x1e7c0f889cd0755)) (q (w 0x1c5416c80f9064a 0x53c3b6806300aa 0xcd430182b702a6 0x6c02288c30ae2) (w 0x444498603066a 0xf432988fb0996 0x46009809b0026 0x234408a84b71261))) (q (q (w 0x353c00887d906fe 0x156441a88ee8027 0xd840d0810d025e 0x1fec0e2800d0016) (w 0x3ac5208bbf05f2 0x180c3ec884901c6 0x87c168832f11a2 0xadc526401b91ce)) (q (w 0x4e4086832503e2 0x4ec39186950d6e 0x884473856f0036 0xf446180730c06) (w 0x234425880110fb2 0x224c10f82d1065e 0x28fc57f40458026 0x205c10e82f50722)))) (q (q (q (w 0x4441938add064a 0xb443ec8849021a 0xa8c40b40558032 0xad40f881970f6a) (w 0x8c41168adb054a 0xbe43fd81c506c2 0x4e407180eb1482 0x2cc4486868f0d5a)) (q (w 0x64477856900aa 0x87c19782d1008a 0x224c30182211092 0xf446180730026) (w 0x234425880110fb2 0x2cc448d8214808b 0x1ce52d81d080ab 0x1e637e890d1619))) (q (q (w 0x2da423784330e1d 0x15a432988fb00f2 0x1f6403988f307ba 0x43c089803d0022) (w 0x12c401e88ef00aa 0x443ec80ef11a2 0x35400b40558bfa 0x1742a980db1656)) (q (w 0x326463e821900b2 0x4c4498603052e 0x15432985190aea 0xf4a039c8c3008a) (w 0x121c05889eb0072 0x1fec40b80730842 0x6a40cf81970f6a 0x14642ba80110fb2)))))))) (q (q (q (q (q (q (q (w 0xe6461804500aa 0x239c58981cd011d 0x12c402280ef0072 0x230c00887d9007a) (w 0x1c8c2ef8a708073 0x3bc0e6828303ba 0x13c35740558986 0x13e261856f1972)) (q (w 0x2b7457180511555 0x1fec0b9836101fa 0x29040d4819f0f6a 0x212402781c51462) (w 0x87c168832f0c06 0x224c00887d900aa 0x6c01e82b70026 0x87c19786150b12))) (q (q (w 0x224c301822100aa 0x1f6401e88c30026 0x6e47380390022 0x1fea027c6b70525) (w 0x86411b4051833e 0x962039c57506fa 0x35449040798986 0x1b414a80b518fa)) (q (w 0xc4418782371532 0x1e44778575150e 0x180c2f9865311f6 0x6a43da88d11186) (w 0x4c44980390036 0xa5a040c0110fb2 0x8dc189806d07da 0x1464543837d00e6)))) (q (q (q (w 0x23ba036c6030aea 0x230c47d806d00f2 0x6c0d487b511a2 0x1f6400988930072) (w 0x25b432980810022 0xe600887d900a2 0x44036c1970fb1 0xb445f0805080e7)) (q (w 0x24345834079865e 0x1e443e82150d1e 0x434039881712ca 0x1f6401e88d10072) (w 0x224c00d88c30022 0x177c1ba401b8026 0x11c02440399346 0x194251859b09c6))) (q (q (w 0xef42fd84c712b2 0xf42b681cd0072 0x2c3a023c01b091e 0x1c9c1188063026a) (w 0x1fec40b80470d5e 0xe41de819f032e 0x6a43da848f056e 0x131c25b81cd0ada)) (q (w 0x6c01e80110fb2 0x9741f7404791a2 0x122420b840d0062 0x2c2c084c70842) (w 0x1960d487b48063 0xacc28c89610112 0x131c2c0800b0062 0x1f6402388e70036))))) (q (q (q (q (w 0x24a408e40318022 0x1d9c3b283e112b2 0x22bc47985cb03be 0x1ce2d78567056e) (w 0x1034232807d07dd 0x1ed424780c5082e 0x228c0f5826f0352 0x23bc039859b0a6e)) (q (w 0xf411085130a32 0x194c47d850505ba 0x12dc00d84c70b02 0x17f400887d911a2) (w 0xc40b4804711ce 0xf41108031180e 0x11c473858105ba 0x56c38a40318036))) (q (q (w 0x2840c5808b00e7 0x142c00b82250162 0x2594247804909e2 0x65c0d488170f6a) (w 0x212401883cd0796 0x6c26380131126 0x11c47380110fb2 0xc600887d900a2)) (q (w 0x11e00880510fb1 0x25943da8bdb1059 0x2b740d483bb0642 0x21241b383610722) (w 0x65c40b82d10442 0x1f64301832f1562 0x4c449801b0022 0xc410f8047007a)))) (q (q (q (w 0xc9457d80648093 0x259438a827704de 0x294c5188b7d02c6 0x65c40b80470092) (w 0x87c19782d1154a 0x1f6401e82210062 0x4c44986030022 0xfc20740318036)) (q (w 0xcbc1688a410fd6 0x32201fcb910b02 0xfc023c0310022 0x4c449803d0442) (w 0xc4071801b098e 0xfc2478064807f 0xfe00d80110fb2 0xcbc1688aa5177d))) (q (q (w 0xfc06480498c06 0x4c44980110442 0xf401880e30036 0x3241978ab0807f) (w 0x6c00988930022 0xf9419040518062 0x4bc49d83910eba 0x3415b85af11ce)) (q (w 0xa645528aaf038a 0x290452a804911f6 0x11c329832f05a2 0x23bc2b3803f07b2) (w 0x6c01880e300a2 0x4400988930c06 0x46424803d0442 0x1f6450a833b0a99)))))) (q (q (q (q (q (w 0x4e0fc802707ba 0x67447d8aa9102d 0x6e00888dd04d2 0x9e05180730319) (w 0xb1c01388b10ff5 0x1334382864910fa 0x2fa425687d9021a 0x17fc00888dd0966)) (q (w 0x6640f480408063 0x50434882f7079a 0x1c1430a8027027a 0x9e28c82ab099a) (w 0x16c2ab80570321 0xf628c85ff07d2 0x1c143fd840310f9 0x6b43ec84cd004e))) (q (q (w 0xf64018872712b2 0x17fc259803d0556 0x23745e985190042 0x2f4c32488930022) (w 0xb4a013c01111ba 0x4446e802717da 0x23745e986471186 0x10c43e40278022)) (q (w 0x13345f687051126 0x230c013881700da 0x4446e84b30ae2 0x27042ff855d10ca) (w 0x159c477403190ca 0x4432b88650062 0xf626681b28063 0x274201fc0110cad)))) (q (q (q (w 0x2d414f83ed00ba 0xfa020c9f908c6 0xfc41e9403f8c6e 0x2c445c780270016) (w 0x12cc25384ab07b2 0x1804180801111ba 0x1722021c5190aea 0x1dac2528be7164a)) (q (w 0x10c393872b12b2 0x166c223801709a2 0x97429985ad077a 0x842ba8bd30a32) (w 0x23cc0e281cd11ce 0x208c2fe8031115e 0x23742598865058e 0x9b42e640438022))) (q (q (w 0x8ac1e481f308f2 0x187c154849f0836 0x1e142d683410e1a 0x23cc47383b317a6) (w 0x256447785fd115e 0x3a432f82330dea 0xba41768be701ea 0x1cac35b86cb0ed6)) (q (w 0x22bc479872f0e4e 0xb1c41185fd0062 0x4446e84b310ca 0x11e47788fb0086) (w 0x12645788f30465 0x1b9415b830314a1 0x12602489f71316 0xba4028c0d319b9))))) (q (q (q (q (w 0x199402486af1316 0x17f445788f301ea 0x24c0724049858e 0x13342098a6d00c6) (w 0xef458986c70af6 0x147402489a305da 0x30aa02bc2c70bfa 0xf6c0ca8a57141e)) (q (w 0x9c2d6821b08f2 0x15c473857517a6 0x12ac64883d91622 0x1f640218047094e) (w 0x22bc47988230dee 0x219400888dd0966 0xb1c2fe83010062 0x2e3a013c8fb11de))) (q (q (w 0x10dc54e404387da 0xfc0134047942e 0x124184402790fa 0x1ac16381f91226) (w 0x7e42fe8913167e 0x12cc16381ff10ca 0x94a024c01111ba 0x268459f822d004a)) (q (w 0x1b1c364891114da 0x17f44d182ed0d86 0x9616381ff03f2 0x237408689b906dd) (w 0xa1a02bc4cd0022 0x196116822b0572 0x1ab448880570611 0x3bc07a80e900ca)))) (q (q (q (w 0x12401280e30192 0x21940fc80311186 0x21f4163802703fe 0x9600888dd0966) (w 0x8aa024cbb30d59 0xc40128049056e 0x2374013886503f2 0x7f403a40258022)) (q (w 0x23cc17281170cca 0xb1c0ff8865115e 0x12600888dd0966 0x244401586e301e1) (w 0xadc0fe83050d9e 0x71c0e682c711e6 0x45c45781cb0cca 0x12cc16381ff03f2))) (q (q (w 0x71c024801111ba 0x7e426e88650396 0x4446e84b3058e 0x21f4013802510ca) (w 0x2c6c2718b04804b 0x16fc0df83610ece 0x2c4c47388490b5a 0x230c26681a2804f)) (q (w 0x2c540578b448057 0x17cc568836d0fd6 0x16fc300892f0bd6 0x53c34286908093) (w 0xac1f880490c1e 0xcec40b87b50326 0xd9c1b08395035e 0x1f6419d8101160a))))))) (q (q (q (q (q (q (w 0x941808849035a 0x67440b865711de 0x237427587fb09c6 0x274057402b8022) (w 0x183c34881250a06 0x5540a587b507b2 0x9c03180711492 0x1fec19b8a590202)) (q (w 0x11e450b81a70e3e 0x1f6419d81611186 0x67440b802b035a 0x237425988e70cae) (w 0xc0401888650022 0x25a2013c8ef004a 0x205c54882df03ca 0x212432b819d0b7e))) (q (q (w 0x23bc19d802717a6 0xb4c00888dd004a 0x257a013c01111ba 0x724032402b8022) (w 0x1994185828b0d7a 0xb3c16686d70eb2 0x12ac26e872f0e56 0x7e445788f30ce2)) (q (w 0x237425986ad0056 0x21943a482b10022 0x12601385150062 0x23cc0fe81c916ed) (w 0x8ac0e481fc80af 0x7e401888f300ae 0x239c28a85f910ca 0x15e3a486ad004e)))) (q (q (q (w 0x19607181010cd9 0x54416a808d1995 0x230c266806b912e 0x45c332805700ea) (w 0xac419d88af021a 0x145401888650e92 0x17e438c8065004e 0x9401587d911ce)) (q (w 0x12400888dd0966 0x46c3a2404991ce 0x6943da405787c6 0x3ec3fd8715176e) (w 0x133419d81010206 0x2c4446184cd00d6 0x1245d88bb3021a 0xac3ec833b0602))) (q (q (w 0x239c28a8057004a 0xc4013886503f2 0x12600888dd0966 0x4446e81011521) (w 0x1f6419d84cd029e 0x15e08680250056 0x4446e84b30025 0x1d642a285d700ca)) (q (w 0x2ecc47e87190e56 0x43402b88c307ba 0xc400888dd0966 0x1f64432802703f2) (w 0x2a8a009c0250056 0x23ec46185ff099a 0x124009837b0ce2 0x219400888dd0966))))) (q (q (q (q (w 0xac3ec833b004e 0x13c3834013804a 0x7d2012ccc300d2 0x25643a681d70a26) (w 0x9e1e081cd0e3e 0x287466e8289037d 0x1ca435b878b0ede 0x11c13e87070dfe)) (q (w 0x3a40128665004e 0xf042c4803901ea 0x12cc45788f307e2 0x4c44986030062) (w 0x73415b801111ba 0xa1a024c86511ce 0x9cc118804f835e 0x3a43a8874b0d6e))) (q (q (w 0xe467880ef01ea 0xe60e685fd0966 0x13e07780e9009d 0x15e32e867b00ed) (w 0x128c52b868100ed 0xb2c17686c91342 0x8c447f804f00ae 0x17f425986af0e4e)) (q (w 0xadc01c83c7039a 0x13940148376809f 0x39c25182c9195e 0x14a42cf89591316) (w 0x15e2fe81cd0e96 0x592032c0a50415 0x1ab448684ab033a 0x167c02b80e900ca)))) (q (q (q (w 0x13c4c5874b0a52 0xf140e685fd0966 0xe615b8039078e 0xe40fd83e30635) (w 0x230c2bd88ef0a2a 0x22bc47988e70092 0x4446e80130062 0x168201cc865056e)) (q (w 0x336424d85b115d2 0x29643b58235037e 0x1cac27284e90d96 0x11e447e82810e5e) (w 0x15d42c088ef1186 0x12cc45780390a3a 0x4446e803110ca 0x131400d87d88073))) (q (q (w 0x224c432872b14b2 0xf7400888dd0026 0x6e00888dd11fa 0x23740ce81ad069d) (w 0xe600980390022 0x126008819d11b9 0xe600888290071 0x1f62027c4cd0859)) (q (w 0x1241a740578056 0x4cc01f82dd0093 0x3372032c01300ae 0x1e2c3b78a1d169e) (w 0x1c1c37f87290d6e 0x94023866504fa 0xadc25983c1004e 0x13404f402588f2)))))) (q (q (q (q (q (w 0x11e4738bd30c8e 0xc445788f3004a 0x237447d88650c06 0x15c00988930022) (w 0x21f407480f5007e 0x296411a402580ca 0x23f4140872b0936 0x11e4259802511de)) (q (w 0xa2012c01111ba 0x2ba417581bf06ae 0x139427486cb0ed6 0x23f4140872f0e56) (w 0xb14168887d0bfa 0xc443288af0036 0x224c1f8801111ba 0x4ea00dc0250026))) (q (q (w 0xc402384b3004e 0x23ec43282b70c06 0x15c00888dd007e 0x23bc01280131126) (w 0x15c09980490036 0x224a00dc03f0026 0x230c01c8013007a 0x4446e82d30036)) (q (w 0x23cc25980048027 0x6e00888dd0026 0x2a443a98691013d 0x1b02012c4cd0496) (w 0xd7401288c30966 0x237400987d90442 0x7040b840298022 0x8428c80330e2a)))) (q (q (q (w 0x195c47788e7196e 0x15942b587b5102e 0x23cc00281af033a 0xd7401288c30966) (w 0x237400987d90442 0x1601487fb0022 0xac002855d0035 0x14640198262800b)) (q (w 0x15942b588ef11ce 0xb4a00dc55d1186 0x23cc00a801b02c2 0x4c002821f0672) (w 0xb02010c01111ba 0x17fc566898106c2 0x237442486570f06 0x904147801b0022))) (q (q (w 0x239c0f08339048a 0x87c01088ef0abe 0x4c00280150aba 0x6ac3da402191e6) (w 0x8404b80950fb2 0x237447980150036 0x1410f83390022 0x4e46880058026)) (q (w 0x2e3a00ac655118d 0x17da00dcc7d1312 0x27ea010c0df01ba 0x1e444ba402583b6) (w 0x1c20a402986fe 0x21040f883d90486 0xa43ac876b0a86 0xbfc42c80970b0e))))) (q (q (q (q (w 0x14542af85af06fe 0x8c23c8076800f 0x8ac1188cd903ee 0x9c4536874d0ed6) (w 0x7342fd856d033a 0x5ac66e86670cfe 0x23341bf82b7058e 0x334073402381a6)) (q (w 0x1e5436b86cb060e 0x81c2da835b1352 0x19fc1ab823300ee 0xdfc163816b19ba) (w 0x8ac0fb823101a6 0xa60e6856d056e 0x185c08f8953049d 0x29b43b580290006))) (q (q (w 0x15b444d819d04e2 0x337433381cd0bf6 0xdfc15b82c702d6 0xe01180d3119a) (w 0x32c170833b0295 0x8e183811f021a 0xa63e686e31222 0x7643ca86d70045)) (q (w 0x1b6401483ab06be 0x233433186830d0e 0x16741bf82b71136 0x6bc3d5819d0b3e) (w 0x1f340d387ef0202 0x231c0d68003043e 0xf7c170814a8047 0x1b5c183810d0676)))) (q (q (q (w 0x8a014c1010f2a 0xdfc01489a9044e 0x69c3f787cd11a2 0xc10f81af0f56) (w 0x3032011c8c7035a 0x4041b58023058a 0x1f3400187ef043e 0x231c46881ad034e)) (q (w 0xa619e8cb68047 0x4a002c0010009 0x446e402b820a 0x9344494031918e) (w 0x170c1288c368067 0xf6041806e8073 0x41201fc45d0921 0x1260098047835a))) (q (q (w 0x5ba026c5190079 0x97c53085c303ce 0x674406812700ce 0x2fb4328804d0002) (w 0xd400c8049066a 0xcc00985750a32 0x231c00086568033 0x13632a8010806b)) (q (w 0x237202bc9b3006a 0x446340118022 0x6600c805680cb 0x101c595834704d5) (w 0x21b42a9835308c6 0xccc2be82790c02 0x4ac0e140678422 0x941378a950492))))))))) (q (q (q (q (q (q (q (w 0x962f98d070422 0xb0c54d83d7048d 0x108413c80250722 0x2b6c68386490b86) (w 0x740f740258be6 0x34454a801d84f2 0x8fc4d781c30256 0x2b6c324802518da)) (q (w 0x2ac40b086010422 0x19c2f98d0700de 0x96199857d104e 0x9bc14880610039) (w 0x33c135824301a2 0x266c1f484070262 0x19c2f98d07004a 0x209c0b08ab100de))) (q (q (w 0x844199857d04f2 0xc842f9803c803b 0xccc3008649004b 0x1804012403d8422) (w 0x133a012c2110666 0x6400e8827009a 0xdc54b40618afa 0x4a412180cf026e)) (q (w 0x8a408481270286 0x21b42f9897900c2 0xd644fc8b9508d2 0xccc13c803d053e) (w 0x942be88270422 0x4da01ec019003a 0x98412180370182 0x8a408481270286)))) (q (q (q (w 0xd201bc21104f2 0xd2030c04d187e 0xb40ba804d03aa 0x35c130802f010e) (w 0x2b4030812b030a 0x116c232803704f2 0x209c012805d07da 0x18042be8333003a)) (q (w 0xf7c0228656805b 0x7bc16e83330152 0x2641db812b152a 0xdc0168c6d047e) (w 0x84419982790c02 0x119422d8421004a 0x742be882707da 0x424267402d80ba))) (q (q (w 0x15f44138279076e 0x76c114402f803a 0x194c1cd802f1536 0x1742f5802d04ca) (w 0x154c4a484d9173e 0x74012803d1336 0x6430083330422 0x224c00ec57d04f2)) (q (w 0xaba00ec01d049a 0x40c07d812315a6 0x43f7402585a2 0xbe3288012805b) (w 0xd601983350091 0xde42c800110c9 0x232401ec00111cd 0x9d402a8019008b))))) (q (q (q (q (w 0x1560ce880c8093 0x38c0a5805d824e 0x7c0138063153a 0x4c0008105056e) (w 0x12fc02281cd0782 0x12413a80f70c02 0x6600c8033006a 0x1f32013c4bf0cf1)) (q (w 0x640b08049835a 0x7401b8005006a 0x9402e81a08033 0x1430081ad0f9a) (w 0xcc01a8019043e 0x13a00cc04d0062 0x2e5420a401d8126 0x2a64155829b00a6))) (q (q (w 0x9628c80190602 0x7ba018c00511a5 0x9041f58b2b17a6 0x84c667807b1206) (w 0x231c26581588067 0x460088001020a 0xd626983d500fd 0x138c27583990059)) (q (w 0x232423c8026806f 0xd601b8001006a 0x2784176804b0011 0xdfc36b86cb0746) (w 0x2022004c5fd058e 0xde0a58175013a 0x5740048723031e 0x90c0e28b5106ca)))) (q (q (q (w 0x203404885fd0482 0x2d4405f40098002 0x164c01b815d0306 0x281439a80ff013a) (w 0xa4004820d0426 0x1eac048819d101a 0x87c0d3802d035e 0x5642588995006a)) (q (w 0x64018857d04f2 0x44000833d0ca2 0x3c40440098026 0x1cd2007c0910296) (w 0x3c07f813f0066 0x20343d580290122 0x19442be819d035e 0xb400484e3067a))) (q (q (w 0x44ca8035034e 0x15f419e81590026 0x92004c02b0022 0xc04300805f13f2) (w 0x462ba85190032 0x43454c830d1021 0x1774182830703e2 0x1d9436b89290c76)) (q (w 0xc042b88c610ee2 0xadc0ce846306fe 0x64017803100ae 0x16c18640338b5a) (w 0x202c28c8575006b 0x18040ce80331176 0x15c00c80090602 0x146401a403388c6)))))) (q (q (q (q (q (w 0x118c30080190602 0xc64004885d0aea 0xce02b80090066 0x15c0198bd30089) (w 0x180438280388067 0x30f201ac5750a32 0xa5c1508c930186 0x11042e183591656)) (q (w 0x88c2d181e9179a 0x13fc021801b0026 0x2428283010c02 0x14640198019005e) (w 0x15c0228bd30aea 0x5e11180168067 0x118c00b88ed0cad 0x2428c8bd3004a))) (q (q (w 0xde2bd80570a0a 0xcc01584cd007a 0x133401b88c9005e 0xce015802f0066) (w 0xb6c06c81890a01 0xd6428288390bea 0x6418086230042 0x96c21580350c62)) (q (w 0x1c1400980110542 0x180401985190aea 0x2401584cd005e 0x4602b804517a6) (w 0x228c0be81a70059 0x12541dc81770076 0x74c01086310022 0xfa40098623006a)))) (q (q (q (w 0x180426680250e0a 0x6400482790602 0xcc215802b005e 0x1145e985750a32) (w 0x10461e401180ae 0x2cac01f8059018e 0x44021801b052e 0x2428283010c02)) (q (w 0x10942158019005e 0x2f4c2ba85190066 0x142008c057008a 0x7c07480f5025a) (w 0xb1c0e6853f02d6 0xdfc25f83011102 0x12fc29f401b8782 0x960d380568043))) (q (q (w 0x87c0008021116d 0x38c012802d0202 0x4400480570372 0x26f400f40218026) (w 0x87c19d85e7038a 0xc200fc2b700ae 0x7c00d802f8ca2 0x941e084bf005a)) (q (w 0x1445b88cd056e 0x2402b81b901ee 0x4c008851d0032 0x138c504401b8042) (w 0xdac3b38101160a 0x87c66c802d0676 0xc0118479034e 0x6e42b7851d0a0a))))) (q (q (q (q (w 0x4c2588011116e 0x15c00c80090036 0x4c01780130002 0xc42c401b8056) (w 0x6400880570002 0x4c32880310012 0x87c20f81048007 0xe00d80130006)) (q (w 0xc32a81ad00c9 0x13dc00b40038026 0xcf4003400989e6 0x44bd824d008e) (w 0x631b804d0cae 0x2f2a003c1f90575 0x40410f4011824e 0x5e19d821e8027))) (q (q (w 0x87a00cc2f9043d 0x78410f401b9202 0x861b5821e803f 0x87a011c32d043d) (w 0x179c10f40258706 0xcc4091814a8057 0x38c2fe82ea805b 0x202405889be805f)) (q (w 0xbc0078c110012 0x6741d487ef101a 0xcf404882a5034e 0x318461587ab10b2) (w 0x11e43618765035e 0x78c3ac88ce8013 0xdfc4f085af0da6 0xbe32888d2801f)))) (q (q (q (w 0x7c013c0271191 0x11e40d387ef0056 0x2bac463833d132a 0x6c404814e803f) (w 0x1fbc0ce80210026 0x7c57588c7034e 0x4c012401b867a 0x6c27184eb0fde)) (q (w 0x6e19e8aeb118e 0x6ec0ce88090495 0x260417780011192 0xc46588b7132a) (w 0x1cd2000caeb118e 0xf6408680e10b26 0xd2c40680290746 0x6740f887ab1222))) (q (q (w 0x16bc00781af0012 0x232c2b282c706fe 0x40d387ef0006 0x2bac463833d0036) (w 0x48a004c8d1005e 0x1eaa00dcc5d1396 0x6c4da401f835e 0x2bac46381af0f56)) (q (w 0x6e0048887067a 0x9a012c01100a9 0xb5c5a882390b06 0x3e439a820f064a) (w 0x20cc0128123005a 0x180c04881a70fde 0x11e419e8009110e 0x960008aeb118e))))))) (q (q (q (q (w 0x10ac21284910171 0x3fc008809d1232 0x8e2005c00d0016 0xc9416b8b510c1e) (w 0xb407c8735041e 0x94271800b0246 0x20cc04881a70fde 0x180c19e8aeb118e)) (q (w 0x41f88009110e 0x2bac463801f0036 0x269c494868c8003 0x11e42d78c2b0eca) (w 0x203400e8127116e 0x232c0d7819d0f56 0x216457588c70006 0x2601783350002))) (q (q (w 0x221c0fc800f005d 0x216400188cb0012 0x232c2b388d10002 0x2600088590006) (w 0x2bac46380231369 0x62005c8d10012 0x231a006c0210026 0xba007caeb034e)) (q (w 0x1c3568911138a 0xac00681c5058a 0x7e44688009002e 0x221c00188cb10b2) (w 0x1fba000c0010016 0x540248001001e 0x511a2 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h41 h42 h47 h56 h59 h62 h107 h122 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2566788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3962,(R u1 Z3 1),(R u1 Z3 1)⟩,Z957,Z1844,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z176,Z4051,Z176,Z176⟩,(R u21 Z1130 21),Z2033,Z3359⟩,⟨Z497,Z1341,(R Z2431 u107 107),Z3654⟩,⟨Z724,(R u32 Z1561 32),(R u124 Z2687 124),Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3984,(R u1 Z37 1),(R u1 Z37 1)⟩,Z989,(R u101 Z1889 101),(R u121 Z3132 121)⟩,⟨⟨Z287,Z4086,Z287,Z287⟩,(R u85 Z1171 85),(R u42 (R Z2139 u41 41) 42),Z3491⟩,⟨Z539,Z1389,Z2551,Z3713⟩,⟨(R u16 Z790 16),(R Z1603 u96 96),(R Z2778 u62 62),Z3900⟩⟩,⟨⟨⟨Z87,Z4005,Z87,Z87⟩,Z1039,(R u101 Z1932 101),(R (R Z3237 u47 47) u59 59)⟩,⟨⟨(R Z401 u80 80),Z4109,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1230 u96 96) u120 120),(R u42 Z2236 42),Z3543⟩,⟨Z599,(R u21 Z1456 21),(R Z2615 u59 59),Z3762⟩,⟨(R u85 (R u65 Z873 65) 85),(R u42 Z1726 42),Z2851,Z3922⟩⟩,⟨⟨⟨Z139,Z4028,Z139,Z139⟩,(R u85 Z1073 85),(R u101 Z1995 101),Z3322⟩,⟨⟨Z455,Z4141,Z455,Z455⟩,Z1294,Z2325,Z3613⟩,⟨Z650,Z1532,Z2650,Z3816⟩,⟨Z924,Z1782,(R (R u57 (R Z2929 u41 41) 57) u59 59),Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3968,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z967,Z1855,(R u121 Z3040 121)⟩,⟨⟨Z180,Z4056,Z180,Z180⟩,(R u21 Z1142 21),Z2048,Z3427⟩,⟨(R Z509 u106 106),(R (R Z1365 u28 28) u59 59),(R (R Z2456 u47 47) u64 64),Z3663⟩,⟨(R Z771 u80 80),Z1569,(R Z2696 u120 120),Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3990,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1010 u28 28),(R u101 Z1894 101),Z3155⟩,⟨⟨(R Z298 u69 69),Z4090,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u56 Z1189 56),(R (R Z2192 u41 41) u47 47),Z3505⟩,⟨Z546,Z1393,Z2563,Z3719⟩,⟨(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z1620 16) 32),(R Z2802 u120 120),Z3906⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4014 u62 62),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1045 21),(R u101 Z1938 101),(R u128 Z3246 128)⟩,⟨⟨(R Z405 u80 80),(R Z4125 u107 107),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u57 Z1242 57),Z2267,Z3569⟩,⟨Z606,(R u85 Z1482 85),(R Z2620 u59 59),Z3775⟩,⟨Z896,Z1735,(R (R u56 Z2880 56) u64 64),Z3927⟩⟩,⟨⟨⟨Z151,Z4034,Z151,Z151⟩,(R u21 Z1078 21),(R u101 Z2000 101),Z3327⟩,⟨⟨(R u42 Z469 42),Z4147,(R u42 Z469 42),(R u42 Z469 42)⟩,(R Z1310 u28 28),(R u42 Z2340 42),Z3617⟩,⟨Z671,Z1544,Z2657,Z3828⟩,⟨Z929,Z1801,(R u121 Z2938 121),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3973,(R u65 Z23 65),(R u65 Z23 65)⟩,Z971,Z1867,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z184,Z4060,Z184,Z184⟩,(R u85 Z1157 85),(R Z2058 u120 120),Z3433⟩,⟨Z519,Z1369,(R Z2483 u80 80),Z3670⟩,⟨(R Z775 u80 80),Z1591,(R u37 (R u21 Z2720 21) 37),Z3884⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3997 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1015 u28 28),(R u101 Z1901 101),(R u128 Z3198 128)⟩,⟨⟨Z335,(R Z4100 u62 62),Z335,Z335⟩,(R u56 Z1195 56),Z2223,Z3510⟩,⟨(R Z562 u107 107),Z1428,(R Z2588 u122 122),Z3737⟩,⟨(R u16 Z799 16),(R u37 (R u1 Z1672 1) 37),(R u56 Z2812 56),Z3911⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4018,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),Z1958,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R u65 Z434 65),(R (R Z4131 u62 62) u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1265 121),Z2276,Z3575⟩,⟨Z615,(R u85 Z1493 85),Z2641,Z3783⟩,⟨Z901,(R Z1759 u106 106),(R (R u56 Z2884 56) u64 64),Z3932⟩⟩,⟨⟨⟨Z160,(R Z4040 u107 107),Z160,Z160⟩,(R u85 Z1104 85),(R u56 Z2019 56),Z3335⟩,⟨⟨(R u42 Z477 42),Z4153,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1325,Z2359,Z3635⟩,⟨Z702,(R Z1550 u96 96),(R u56 Z2666 56),Z3832⟩,⟨Z936,Z1818,(R u121 Z2942 121),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3980,(R u65 Z31 65),(R u65 Z31 65)⟩,Z982,(R u37 Z1873 37),(R u57 Z3117 57)⟩,⟨⟨Z189,Z4080,Z189,Z189⟩,(R u85 Z1167 85),(R u42 Z2132 42),Z3445⟩,⟨Z531,Z1378,(R u121 Z2516 121),Z3707⟩,⟨(R u16 Z784 16),Z1597,(R u101 (R u85 Z2746 85) 101),Z3896⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4001,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1022,(R u37 Z1908 37),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z352 u69 69),Z4105,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u56 Z1201 56),Z2228,Z3519⟩,⟨(R Z589 u28 28),(R u124 Z1435 124),Z2594,Z3756⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),Z2823,Z3918⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4024 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1065 85),(R Z1983 u47 47),Z3317⟩,⟨⟨(R u65 Z446 65),Z4135,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1277 121),(R u101 Z2304 101),Z3602⟩,⟨(R Z642 u5 5),(R u32 Z1503 32),Z2645,Z3789⟩,⟨Z920,Z1765,(R u57 Z2918 57),(R Z3938 u62 62)⟩⟩,⟨⟨⟨Z172,Z4044,Z172,Z172⟩,(R u85 Z1109 85),(R u56 Z2028 56),Z3351⟩,⟨⟨Z486,Z4161,Z486,Z486⟩,(R Z1337 u122 122),(R Z2376 u106 106),Z3645⟩,⟨(R Z720 u80 80),(R u32 Z1557 32),Z2677,Z3840⟩,⟨Z945,Z1831,(R u57 (R u42 Z2954 42) 57),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3963,(R u1 Z5 1),(R u1 Z5 1)⟩,Z959,Z1846,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z177,Z4052,Z177,Z177⟩,(R u21 Z1131 21),Z2042,Z3403⟩,⟨Z499,Z1358,(R Z2433 u107 107),Z3656⟩,⟨Z761,(R u32 Z1562 32),(R u124 Z2688 124),Z3869⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3985,(R u1 Z38 1),(R u1 Z38 1)⟩,Z992,(R u101 Z1890 101),(R u121 Z3137 121)⟩,⟨⟨Z288,Z4087,Z288,Z288⟩,Z1180,(R u42 (R Z2140 u41 41) 42),Z3495⟩,⟨Z541,Z1390,Z2557,Z3715⟩,⟨(R u32 (R u16 Z791 16) 32),(R u32 Z1608 32),Z2796,Z3901⟩⟩,⟨⟨⟨Z88,Z4006,Z88,Z88⟩,Z1040,(R u101 Z1933 101),(R u128 Z3239 128)⟩,⟨⟨Z402,(R Z4112 u62 62),Z402,Z402⟩,(R (R Z1232 u96 96) u120 120),(R u42 Z2238 42),Z3563⟩,⟨Z600,(R u21 Z1462 21),(R Z2616 u59 59),Z3763⟩,⟨(R u85 (R u65 Z875 65) 85),(R u42 Z1727 42),(R Z2856 u120 120),Z3923⟩⟩,⟨⟨⟨Z141,Z4029,Z141,Z141⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1996 101),Z3323⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,Z1296,Z2329,Z3614⟩,⟨Z651,Z1533,Z2651,Z3823⟩,⟨Z925,Z1785,(R u121 Z2935 121),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3969,(R u65 Z19 65),(R u65 Z19 65)⟩,Z968,Z1859,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z181,Z4057,Z181,Z181⟩,(R u21 Z1144 21),Z2050,Z3428⟩,⟨(R Z510 u106 106),(R (R Z1366 u28 28) u59 59),(R u128 Z2464 128),Z3665⟩,⟨(R Z772 u80 80),Z1571,(R u37 (R u21 Z2710 21) 37),Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3991,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1011 u28 28),(R u101 Z1895 101),(R u128 Z3186 128)⟩,⟨⟨Z331,Z4092,Z331,Z331⟩,(R u56 (R u32 Z1191 32) 56),(R (R (R Z2193 u41 41) u47 47) u59 59),Z3506⟩,⟨Z550,Z1422,Z2565,Z3721⟩,⟨(R u16 Z795 16),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2803 u120 120),(R Z3908 u107 107)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4015,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1046 21),(R u101 Z1940 101),(R u128 Z3247 128)⟩,⟨⟨Z406,(R Z4126 u107 107),Z406,Z406⟩,(R u57 Z1245 57),(R u124 Z2268 124),Z3570⟩,⟨(R Z612 u80 80),(R u85 Z1487 85),Z2627,Z3776⟩,⟨Z897,Z1750,(R (R u56 Z2881 56) u64 64),Z3928⟩⟩,⟨⟨⟨Z155,Z4036,Z155,Z155⟩,(R u21 Z1080 21),Z2011,Z3328⟩,⟨⟨(R u42 Z472 42),Z4148,(R u42 Z472 42),(R u42 Z472 42)⟩,(R Z1311 u28 28),(R u42 Z2342 42),Z3619⟩,⟨(R u16 Z683 16),Z1545,(R u56 Z2659 56),Z3829⟩,⟨Z930,Z1810,(R u121 Z2939 121),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,Z972,Z1868,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z185,(R Z4063 u62 62),Z185,Z185⟩,(R u85 Z1158 85),(R Z2061 u120 120),Z3436⟩,⟨Z521,Z1372,Z2488,Z3680⟩,⟨(R u32 (R u16 Z780 16) 32),Z1592,(R u101 (R u85 Z2736 85) 101),Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3998 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1016,(R u101 (R Z1904 u69 69) 101),(R u128 Z3199 128)⟩,⟨⟨Z343,Z4101,Z343,Z343⟩,(R u56 (R u32 Z1197 32) 56),(R u42 Z2224 42),Z3512⟩,⟨Z565,(R u124 Z1429 124),(R Z2589 u122 122),Z3746⟩,⟨Z830,(R u37 (R u1 Z1678 1) 37),(R u56 Z2813 56),Z3913⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1061 85),(R u37 Z1959 37),(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R u65 Z437 65),(R Z4132 u107 107),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1268 121),(R u37 Z2284 37),Z3577⟩,⟨(R Z616 u80 80),Z1496,Z2642,Z3784⟩,⟨Z902,(R Z1760 u106 106),(R (R u56 Z2885 56) u64 64),Z3933⟩⟩,⟨⟨⟨Z161,Z4041,Z161,Z161⟩,(R u85 Z1106 85),Z2022,Z3337⟩,⟨⟨(R u42 Z478 42),(R Z4158 u62 62),(R u42 Z478 42),(R u42 Z478 42)⟩,Z1328,Z2365,Z3639⟩,⟨Z714,Z1553,(R Z2671 u60 60),Z3833⟩,⟨Z941,Z1821,(R u121 Z2943 121),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3981,(R u65 Z32 65),(R u65 Z32 65)⟩,Z983,(R u37 Z1875 37),(R u57 Z3118 57)⟩,⟨⟨Z190,(R Z4083 u107 107),Z190,Z190⟩,(R u85 Z1168 85),(R u42 Z2135 42),Z3469⟩,⟨Z532,Z1381,Z2537,Z3708⟩,⟨(R u32 (R u16 Z785 16) 32),Z1598,Z2753,Z3897⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4002,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1031,(R u37 Z1910 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z386,Z4106,Z386,Z386⟩,(R u56 (R u32 Z1202 32) 56),Z2230,Z3521⟩,⟨Z593,(R u124 Z1436 124),Z2604,Z3758⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),Z2824,Z3919⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4025,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1066 85),(R u101 Z1985 101),Z3318⟩,⟨⟨(R u65 Z447 65),Z4136,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1282,(R u101 Z2313 101),Z3603⟩,⟨Z645,(R u32 Z1511 32),Z2646,Z3791⟩,⟨Z921,Z1770,(R u57 Z2923 57),Z3939⟩⟩,⟨⟨⟨Z173,Z4045,Z173,Z173⟩,(R u85 Z1111 85),Z2029,Z3352⟩,⟨⟨Z488,(R Z4167 u62 62),Z488,Z488⟩,(R Z1338 u122 122),Z2412,Z3651⟩,⟨(R Z721 u80 80),(R u32 Z1558 32),(R u124 Z2681 124),Z3854⟩,⟨Z946,Z1839,(R u57 Z2955 57),(R Z3959 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3964,(R u1 Z10 1),(R u1 Z10 1)⟩,Z960,Z1848,(R u121 Z3036 121)⟩,⟨⟨Z178,Z4053,Z178,Z178⟩,(R u21 Z1133 21),Z2044,Z3412⟩,⟨Z502,(R (R Z1363 u28 28) u59 59),Z2435,Z3658⟩,⟨Z762,(R u32 Z1563 32),Z2689,Z3872⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3986,(R u1 Z39 1),(R u1 Z39 1)⟩,Z995,(R u101 Z1891 101),(R u121 Z3138 121)⟩,⟨⟨Z290,Z4088,Z290,Z290⟩,Z1182,(R u42 (R Z2141 u41 41) 42),Z3500⟩,⟨Z543,Z1391,Z2560,Z3716⟩,⟨(R u16 Z792 16),(R u32 (R u16 Z1609 16) 32),Z2797,Z3902⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4008,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1041,(R u101 Z1934 101),(R u128 Z3241 128)⟩,⟨⟨(R Z403 u80 80),Z4113,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1235,Z2241,Z3564⟩,⟨Z601,(R u85 Z1475 85),(R Z2618 u59 59),Z3764⟩,⟨Z883,(R u42 Z1729 42),(R u56 Z2862 56),Z3924⟩⟩,⟨⟨⟨Z149,(R Z4032 u62 62),Z149,Z149⟩,Z1076,(R u101 Z1997 101),Z3325⟩,⟨⟨(R u42 Z463 42),Z4143,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1305,(R u42 Z2330 42),Z3615⟩,⟨Z657,Z1536,(R u56 Z2653 56),Z3826⟩,⟨Z927,Z1788,(R u121 Z2936 121),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3971 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,Z1865,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z182,Z4058,Z182,Z182⟩,Z1154,Z2052,Z3430⟩,⟨Z512,(R Z1367 u59 59),(R u128 Z2469 128),Z3666⟩,⟨(R Z773 u80 80),Z1572,(R u37 (R u21 Z2716 21) 37),Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3993,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1013 u28 28),(R u101 Z1896 101),(R u128 Z3187 128)⟩,⟨⟨Z333,Z4094,Z333,Z333⟩,(R u32 Z1193 32),(R (R Z2194 u41 41) u59 59),Z3508⟩,⟨Z555,Z1423,Z2566,Z3722⟩,⟨(R u32 (R u16 Z796 16) 32),Z1659,Z2806,Z3909⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4016,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1053 21),(R u101 Z1941 101),Z3252⟩,⟨⟨(R u1 Z408 1),(R Z4127 u107 107),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1248 57),(R u124 Z2269 124),Z3572⟩,⟨(R Z613 u80 80),(R u85 Z1488 85),Z2630,Z3780⟩,⟨Z898,Z1754,(R u56 Z2882 56),(R Z3930 u107 107)⟩⟩,⟨⟨⟨Z157,Z4037,Z157,Z157⟩,(R u21 Z1085 21),Z2016,Z3331⟩,⟨⟨(R u42 Z474 42),Z4149,(R u42 Z474 42),(R u42 Z474 42)⟩,(R Z1312 u28 28),(R u42 Z2347 42),Z3620⟩,⟨(R u16 Z684 16),Z1546,(R u56 Z2660 56),Z3830⟩,⟨Z932,(R Z1813 u107 107),(R u121 Z2940 121),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3976,(R u65 Z26 65),(R u65 Z26 65)⟩,Z980,Z1869,(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨Z186,Z4064,Z186,Z186⟩,(R u85 Z1159 85),(R u121 Z2109 121),Z3439⟩,⟨Z522,Z1373,(R u57 Z2490 57),Z3694⟩,⟨(R u16 Z781 16),Z1595,(R u101 (R u85 Z2742 85) 101),Z3886⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3999,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1019,Z1905,(R Z3209 u122 122)⟩,⟨⟨Z346,Z4102,Z346,Z346⟩,(R u32 Z1199 32),(R u42 Z2225 42),Z3514⟩,⟨(R u16 Z570 16),(R u124 Z1430 124),(R Z2591 u122 122),Z3747⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),(R u56 Z2814 56),(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4021,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),(R u37 Z1970 37),(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u65 Z441 65),Z4133,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1271 121),(R u37 Z2285 37),Z3578⟩,⟨(R Z617 u80 80),Z1500,Z2643,Z3786⟩,⟨Z903,(R Z1762 u106 106),(R u57 Z2915 57),Z3934⟩⟩,⟨⟨⟨Z162,Z4042,Z162,Z162⟩,(R u85 Z1107 85),(R u56 Z2023 56),Z3339⟩,⟨⟨(R u42 Z479 42),(R Z4159 u62 62),(R u42 Z479 42),(R u42 Z479 42)⟩,Z1331,Z2370,Z3641⟩,⟨(R Z718 u80 80),(R u32 Z1554 32),(R u124 Z2675 124),Z3835⟩,⟨Z943,Z1822,(R u121 Z2944 121),Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3982,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z985,(R u37 Z1879 37),(R u57 Z3124 57)⟩,⟨⟨Z284,(R Z4084 u107 107),Z284,Z284⟩,(R u85 Z1169 85),(R u42 Z2136 42),Z3471⟩,⟨Z533,Z1384,Z2541,Z3710⟩,⟨(R u32 (R u16 Z787 16) 32),Z1599,(R u56 Z2765 56),Z3898⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4003,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1036,(R u37 Z1911 37),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨Z395,Z4107,Z395,Z395⟩,Z1214,Z2232,Z3524⟩,⟨Z594,(R u124 Z1440 124),Z2606,Z3759⟩,⟨(R u85 (R u65 Z862 65) 85),Z1712,Z2849,Z3920⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4026,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1068 85),(R u101 Z1987 101),Z3319⟩,⟨⟨(R u65 Z449 65),(R Z4139 u62 62),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1288,(R u101 Z2317 101),Z3608⟩,⟨Z647,(R u32 Z1512 32),Z2647,Z3792⟩,⟨Z922,Z1773,(R u57 Z2925 57),Z3940⟩⟩,⟨⟨⟨Z174,(R Z4048 u62 62),Z174,Z174⟩,(R u85 Z1112 85),(R u56 Z2030 56),Z3353⟩,⟨Z491,(R Z1339 u122 122),Z2417,Z3652⟩,⟨Z722,(R u32 Z1559 32),(R u124 Z2682 124),Z3861⟩,⟨Z954,Z1842,(R u57 (R u42 Z2956 42) 57),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3965,(R u1 Z15 1),(R u1 Z15 1)⟩,Z962,Z1853,(R u121 Z3038 121)⟩,⟨⟨Z179,(R Z4055 u107 107),Z179,Z179⟩,(R u21 Z1140 21),Z2046,Z3424⟩,⟨(R Z507 u106 106),(R (R Z1364 u28 28) u59 59),(R u16 Z2450 16),Z3660⟩,⟨Z765,Z1566,(R u124 Z2693 124),Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3989,(R u1 Z43 1),(R u1 Z43 1)⟩,Z996,(R u101 Z1892 101),(R u121 Z3144 121)⟩,⟨⟨(R Z296 u69 69),Z4089,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1188,(R (R (R Z2191 u41 41) u47 47) u59 59),Z3501⟩,⟨Z544,Z1392,Z2562,Z3718⟩,⟨(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z1614 16) 32),Z2799,Z3905⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4013 u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1044 21),(R u101 Z1937 101),(R u128 Z3245 128)⟩,⟨⟨(R Z404 u80 80),(R Z4124 u107 107),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u57 Z1239 57),(R u124 Z2266 124),Z3568⟩,⟨Z605,(R u85 Z1481 85),(R Z2619 u59 59),Z3774⟩,⟨Z894,(R u42 Z1732 42),(R u56 Z2863 56),Z3926⟩⟩,⟨⟨⟨Z150,Z4033,Z150,Z150⟩,(R u21 Z1077 21),(R u101 Z1998 101),Z3326⟩,⟨⟨(R u42 Z466 42),(R Z4146 u62 62),(R u42 Z466 42),(R u42 Z466 42)⟩,(R Z1309 u28 28),(R u42 Z2336 42),Z3616⟩,⟨(R Z670 u69 69),Z1543,(R u56 Z2654 56),Z3827⟩,⟨Z928,Z1797,(R u121 Z2937 121),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3972,(R u65 Z22 65),(R u65 Z22 65)⟩,Z970,Z1866,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z183,Z4059,Z183,Z183⟩,(R u85 Z1156 85),Z2055,Z3432⟩,⟨Z516,Z1368,(R u128 Z2475 128),Z3668⟩,⟨(R Z774 u80 80),Z1579,(R u37 (R u21 Z2719 21) 37),Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3994,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1014 u28 28),(R u101 Z1898 101),(R u128 Z3188 128)⟩,⟨⟨Z334,(R Z4099 u62 62),Z334,Z334⟩,Z1194,(R (R (R Z2196 u41 41) u47 47) u59 59),Z3509⟩,⟨(R Z560 u107 107),(R u124 Z1424 124),Z2567,Z3724⟩,⟨(R u32 (R u16 Z797 16) 32),(R u37 (R u1 Z1666 1) 37),(R u56 Z2811 56),Z3910⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4017,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1957,Z3263⟩,⟨⟨(R Z429 u41 41),(R Z4128 u107 107),(R Z429 u41 41),(R Z429 u41 41)⟩,(R u57 Z1251 57),(R (R Z2271 u106 106) u107 107),Z3574⟩,⟨(R Z614 u80 80),(R u85 Z1490 85),Z2636,Z3782⟩,⟨Z899,Z1757,(R (R u56 Z2883 56) u64 64),Z3931⟩⟩,⟨⟨⟨Z159,Z4038,Z159,Z159⟩,(R u85 Z1103 85),(R u56 Z2017 56),Z3333⟩,⟨⟨(R u42 Z475 42),(R Z4152 u62 62),(R u42 Z475 42),(R u42 Z475 42)⟩,(R Z1314 u28 28),(R Z2353 u62 62),Z3632⟩,⟨(R u16 Z687 16),(R Z1548 u96 96),Z2663,Z3831⟩,⟨Z934,(R Z1817 u107 107),(R u121 Z2941 121),(R Z3951 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3979 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,Z981,Z1870,Z3105⟩,⟨⟨Z187,Z4079,Z187,Z187⟩,(R u85 Z1166 85),(R (R Z2112 u106 106) u107 107),Z3441⟩,⟨Z528,Z1375,Z2511,Z3696⟩,⟨(R u32 (R u16 Z783 16) 32),Z1596,(R u101 (R u85 Z2745 85) 101),Z3895⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4000,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1020,(R u37 Z1907 37),Z3211⟩,⟨⟨(R Z349 u69 69),(R Z4104 u107 107),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u56 (R u32 Z1200 32) 56),(R u42 Z2227 42),Z3515⟩,⟨(R u16 Z576 16),Z1434,(R Z2593 u122 122),Z3749⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),(R u56 Z2815 56),Z3917⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4022,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1064 85),(R u37 Z1971 37),(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩,⟨⟨(R u65 Z443 65),Z4134,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1274 121),(R (R Z2299 u41 41) u47 47),Z3579⟩,⟨(R Z639 u5 5),(R u32 Z1501 32),Z2644,Z3787⟩,⟨Z906,(R Z1763 u106 106),(R u57 Z2916 57),Z3935⟩⟩,⟨⟨⟨Z163,Z4043,Z163,Z163⟩,(R u85 Z1108 85),(R u56 Z2025 56),Z3341⟩,⟨⟨Z480,Z4160,Z480,Z480⟩,(R Z1336 u122 122),Z2375,Z3644⟩,⟨(R Z719 u80 80),(R u32 Z1556 32),Z2676,Z3837⟩,⟨Z944,Z1825,(R (R u121 Z2945 121) u122 122),Z3955⟩⟩⟩,⟨⟨⟨⟨Z35,Z3983,Z35,Z35⟩,Z988,(R u37 (R Z1888 u5 5) 37),(R Z3129 u62 62)⟩,⟨⟨Z285,Z4085,Z285,Z285⟩,(R u85 Z1170 85),(R u42 (R Z2138 u41 41) 42),Z3488⟩,⟨Z534,Z1388,Z2548,Z3712⟩,⟨(R u32 (R u16 Z789 16) 32),(R Z1601 u96 96),(R u56 Z2766 56),Z3899⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4004,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1037,(R u37 Z1913 37),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z400 u80 80),Z4108,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1220,(R u42 Z2234 42),Z3525⟩,⟨Z595,(R u21 Z1449 21),Z2613,Z3760⟩,⟨(R u85 (R u65 Z868 65) 85),(R u42 Z1723 42),Z2850,Z3921⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4027,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1069 85),(R u101 Z1988 101),Z3321⟩,⟨⟨(R u65 Z450 65),Z4140,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1293,(R u101 Z2320 101),Z3611⟩,⟨Z648,(R Z1525 u62 62),(R u56 Z2648 56),Z3800⟩,⟨Z923,Z1774,(R u57 Z2927 57),Z3941⟩⟩,⟨⟨⟨Z175,Z4049,Z175,Z175⟩,Z1129,(R u56 Z2031 56),Z3357⟩,⟨Z496,(R Z1340 u122 122),(R Z2429 u107 107),Z3653⟩,⟨(R Z723 u80 80),(R u32 Z1560 32),Z2683,Z3866⟩,⟨Z956,Z1843,(R u124 (R u121 Z3026 121) 124),Z3961⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
