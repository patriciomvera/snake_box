import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2566788 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10200834072) (lf 155653) (lf 155653)) (lf 483375) (lf 44535388905489) (lf 132507057856721)) (node (node (lf 110512261177481) (lf 1925283) (lf 110512261177481) (lf 110512261177481)) (lf 132503030800529) (lf 16846119067) (lf 8657969249)) (node (node (lf 712711) (lf 16107044950) (lf 712711) (lf 712711)) (lf 8523341855) (lf 106993846205060452603936802) (lf 3522869)) (node (lf 88521357631633) (lf 110514274869385) (lf 15638241449) (lf 3457381))) (node (node (node (lf 872488965) (lf 86871887822876) (lf 872488965) (lf 872488965)) (lf 11879686309) (lf 132505178579145) (lf 1859795)) (node (node (lf 44533509398537) (lf 15771959336) (lf 44533509398537) (lf 44533509398537)) (lf 1387141674136125476) (lf 1008927827197264028) (lf 3383707)) (node (node (lf 981886983818403986) (lf 15435915366) (lf 981886983818403986) (lf 981886983818403986)) (lf 1441222253529661472) (lf 1044961022799544484) (lf 3522881)) (node (lf 1859747) (lf 1794253) (lf 62129722662957) (lf 3244399))) (node (node (node (lf 73735) (lf 139648446742556) (lf 73735) (lf 73735)) (lf 7449600047) (lf 1531274456746983444) (lf 16980599003)) (node (node (lf 29139004465171) (lf 13422362691) (lf 29139004465171) (lf 29139004465171)) (lf 8254890043) (lf 140202833862815) (lf 3277083)) (node (lf 121508719730829) (lf 97926681079912863791333380) (lf 9076870068535266394278) (lf 3260747)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 62129856897071) (lf 3449251))) (node (node (node (lf 40133852209157) (lf 12080021539) (lf 40133852209157) (lf 40133852209157)) (lf 3288719377) (lf 5973286937) (lf 69826438225983)) (node (node (lf 86321931657349) (lf 17046683715) (lf 86321931657349) (lf 86321931657349)) (lf 33538661785629) (lf 106390194929471083827036192) (lf 3424553)) (node (lf 8191210140627843104910) (lf 113812943986823) (lf 13282160193960349040712) (lf 3178845)) (node (lf 22542605918217) (lf 14966989007) (lf 131407143362735) (lf 86871082516496)))) (node (node (node (node (lf 9518817198302440767492) (lf 10201096216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925293) (lf 53331750363153) (lf 1085498367650955440)) (node (node (lf 95118293082253) (lf 2064547) (lf 95118293082253) (lf 95118293082253)) (lf 434227) (lf 6241869853) (lf 3195139)) (node (node (lf 10330573015638421438472) (lf 126458870415456) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 140200551866527) (lf 55531981545509) (lf 3473719)) (node (lf 123705863954577) (lf 8560262142083443769540) (lf 15638012073) (lf 3408231))) (node (node (node (lf 2483200005) (lf 98966515908636) (lf 2483200005) (lf 2483200005)) (lf 12684992677) (lf 132505178579089) (lf 2023655)) (node (node (lf 7674638247921714299016) (lf 12080144436) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170917) (lf 53332690001999) (lf 3326217)) (node (node (lf 33537319477269) (lf 139653412798566) (lf 33537319477269) (lf 33537319477269)) (lf 811075) (lf 57731273252903) (lf 3342661)) (node (lf 29139809902597) (lf 1794243) (lf 132507057823949) (lf 3375473))) (node (node (node (lf 581639) (lf 10603749406) (lf 581639) (lf 581639)) (lf 12819243183) (lf 52232775721031) (lf 16846119099)) (node (node (lf 29139004497941) (lf 15033172035) (lf 29139004497941) (lf 29139004497941)) (lf 12685107379) (lf 1008928926708908190) (lf 3359007)) (node (lf 8117414155484147122316) (lf 1630279) (lf 9076870067985174806694) (lf 3342673)) (node (lf 2751782919) (lf 15906611405) (lf 69826438291503) (lf 3342715))) (node (node (node (lf 40134926016521) (lf 1597603) (lf 40134926016521) (lf 40134926016521)) (lf 62125695672361) (lf 15101272217) (lf 14093889002892771967038)) (node (node (lf 5838675987) (lf 125357748158536) (lf 5838675987) (lf 5838675987)) (lf 139100905971885) (lf 123710025212065) (lf 3162411)) (node (lf 2214846493) (lf 1035941177349128326) (lf 15638257893) (lf 3318163)) (node (lf 10920688686960707141640) (lf 16040714439) (lf 9372022478413690945710) (lf 9664225296)))) (node (node (node (node (lf 1597573) (lf 123155503644696) (lf 1597573) (lf 1597573)) (lf 1053944579064430754) (lf 101553901350691461298487312) (lf 811059)) (node (node (lf 918828892453707908) (lf 11274838056) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550840499) (lf 12839366271999406604316) (lf 3293443)) (node (node (lf 972865490711117960) (lf 16913268832) (lf 972865490711117960) (lf 972865490711117960)) (lf 4228358193) (lf 13134568226422340206628) (lf 3244349)) (node (lf 123705863905425) (lf 8560262142083443769480) (lf 876643) (lf 3539303))) (node (node (node (lf 11074084997) (lf 10469687324) (lf 11074084997) (lf 11074084997)) (lf 15906218125) (lf 132506252353681) (lf 1908953)) (node (node (lf 172051) (lf 123157382692916) (lf 172051) (lf 172051)) (lf 516135) (lf 69825498701855) (lf 3293463)) (node (node (lf 88521223397525) (lf 2064619) (lf 88521223397525) (lf 88521223397525)) (lf 1859779) (lf 13208364209916567371814) (lf 3375433)) (node (lf 55528894275589) (lf 6241787981) (lf 139104127590605) (lf 3482023))) (node (node (node (lf 13355835527) (lf 125354929586206) (lf 13355835527) (lf 13355835527)) (lf 16040452263) (lf 1540282755513507910) (lf 139104127525053)) (node (node (lf 3556974613) (lf 15435874371) (lf 3556974613) (lf 3556974613)) (lf 12550824091) (lf 53332690051105) (lf 3178789)) (node (lf 105014166282395) (lf 47833655336967) (lf 57731273498665) (lf 3490133)) (node (lf 6912532487) (lf 6376005711) (lf 140203907735783) (lf 3408255))) (node (node (node (lf 79791760605864921497911300) (lf 1335382) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7583703081) (lf 6376104027) (lf 1148555360443678910)) (node (node (lf 5838675975) (lf 131954818023496) (lf 5838675975) (lf 5838675975)) (lf 1135011022429913260) (lf 123709890961569) (lf 3309867)) (node (lf 2214830097) (lf 44535120453641) (lf 132506789404841) (lf 3473761)) (node (lf 10920940892388331913224) (lf 16040714383) (lf 62129856716849) (lf 125353990062096)))) (node (node (node (node (lf 1335443) (lf 15771828248) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 132506252353743) (lf 2023635)) (node (node (lf 96217938911367) (lf 123156577386536) (lf 96217938911367) (lf 96217938911367)) (lf 33538661834789) (lf 139103322218701) (lf 3416479)) (node (node (lf 87421711769747) (lf 15772450916) (lf 87421711769747) (lf 87421711769747)) (lf 1441222253663977520) (lf 130307766132963) (lf 3408193)) (node (lf 811043) (lf 745551) (lf 1925347) (lf 3178861))) (node (node (node (lf 11074183301) (lf 10469859356) (lf 11074183301) (lf 11074183301)) (lf 7449485359) (lf 6241853461) (lf 8523833403)) (node (node (lf 945853788618653843) (lf 15772057652) (lf 945853788618653843) (lf 945853788618653843)) (lf 1384601) (lf 140202833862875) (lf 3473689)) (node (node (lf 121508719730843) (lf 139654083887216) (lf 121508719730843) (lf 121508719730843)) (lf 6778593349) (lf 128108608413863) (lf 3490121)) (node (lf 125905424130181) (lf 5167947789) (lf 9298240007368015970476) (lf 3391859))) (node (node (node (lf 22541666164743) (lf 16912728094) (lf 22541666164743) (lf 22541666164743)) (lf 1450033) (lf 5973401625) (lf 1139548160517701820)) (node (node (lf 3556941829) (lf 16107044931) (lf 3556941829) (lf 3556941829)) (lf 4094124061) (lf 106390194929471084095537232) (lf 3211559)) (node (lf 122608365592719) (lf 98530627489893313900199942) (lf 62129454227529) (lf 3424599)) (node (lf 783718705347707014) (lf 5302181903) (lf 140203907735727) (lf 3539327))) (node (node (node (lf 84122371432581) (lf 15302156388) (lf 84122371432581) (lf 84122371432581)) (lf 132503030849705) (lf 14832853147) (lf 9408965512754617893054)) (node (node (lf 712723) (lf 15301640278) (lf 712723) (lf 712723)) (lf 516143) (lf 1013431976446263456) (lf 3391797)) (node (lf 6509830169) (lf 99135754527523827993837576) (lf 16175145189) (lf 3309923)) (node (lf 11342749833) (lf 62127843434569) (lf 111225898279995991998988336) (lf 16912613392))))) (node (node (node (node (node (lf 548869) (lf 10939990040) (lf 548869) (lf 548869)) (lf 10994736881380318609442) (lf 62128917192781) (lf 1085498367919587536)) (node (node (lf 7379454313395251101828) (lf 16107044899) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 797232803100295312) (lf 9224371956933029675162) (lf 1729453183866896480)) (node (node (lf 10256777031044749737990) (lf 2064470) (lf 10256777031044749737990) (lf 10256777031044749737990)) (lf 8523341883) (lf 15504023779) (lf 3359031)) (node (lf 123705863954589) (lf 119311039013063) (lf 16175145161) (lf 3506533))) (node (node (node (lf 1409359877) (lf 10469269532) (lf 1409359877) (lf 1409359877)) (lf 12685025453) (lf 114912724066449) (lf 1859763)) (node (node (lf 114908697059465) (lf 131952670539816) (lf 114908697059465) (lf 114908697059465)) (lf 1387141674136125460) (lf 1826911) (lf 3178761)) (node (node (lf 981886983952621714) (lf 15772467302) (lf 981886983952621714) (lf 981886983952621714)) (lf 1597507) (lf 1062975421309026468) (lf 3547567)) (node (lf 1351717) (lf 1925325) (lf 13429734148749316948012) (lf 3285391))) (node (node (node (lf 2617319431) (lf 10603487262) (lf 2617319431) (lf 2617319431)) (lf 7449468943) (lf 186923151458324) (lf 16980598971)) (node (node (lf 1946329107) (lf 13423370312) (lf 1946329107) (lf 1946329107)) (lf 8254906427) (lf 140202699612319) (lf 3326235)) (node (lf 6936696433977169445004) (lf 125907840344261) (lf 8781695141208057757862) (lf 3293515)) (node (lf 1368103) (lf 14832738501) (lf 69826572574799) (lf 3187075))) (node (node (node (lf 40134925950981) (lf 12080930868) (lf 40134925950981) (lf 40134925950981)) (lf 7583703087) (lf 53332287234073) (lf 14093889002893577404510)) (node (node (lf 99516339626117) (lf 17047249022) (lf 99516339626117) (lf 99516339626117)) (lf 11658617006051033448476) (lf 106390194929469984315408416) (lf 3457321)) (node (lf 999903581619609742) (lf 127007083520135) (lf 13282128667113555558440) (lf 3244381)) (node (lf 26940786663433) (lf 16040730831) (lf 140203773255855) (lf 10939924496)))) (node (node (node (node (lf 1106053) (lf 13087473688) (lf 1106053) (lf 1106053)) (lf 1532079) (lf 62127843385361) (lf 1085497268139327664)) (node (node (lf 112710479126669) (lf 17046683683) (lf 112710479126669) (lf 112710479126669)) (lf 3959857203) (lf 6510321741) (lf 3227907)) (node (node (lf 10805780617) (lf 15033262176) (lf 10805780617) (lf 10805780617)) (lf 140200551768223) (lf 57731139018789) (lf 3506487)) (node (lf 88521223381137) (lf 7969930299079227113608) (lf 8855486620552901755048) (lf 3424615))) (node (node (node (lf 4630683653) (lf 10469531676) (lf 4630683653) (lf 4630683653)) (lf 11611185293) (lf 132506252353737) (lf 17114783975)) (node (node (lf 7674638256168252850316) (lf 13087703092) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685058213) (lf 69825498701911) (lf 3178773)) (node (node (lf 51131384602653) (lf 16107044971) (lf 51131384602653) (lf 51131384602653)) (lf 1614019) (lf 61029808365607) (lf 3211591)) (node (lf 55528894308389) (lf 1053962173398220994) (lf 132507057823917) (lf 3408241))) (node (node (node (lf 9597689991) (lf 109961766567966) (lf 9597689991) (lf 9597689991)) (lf 16040468655) (lf 6376071255) (lf 9372081034554964132026)) (node (node (lf 1946361877) (lf 15033983072) (lf 1946361877) (lf 1946361877)) (lf 12685107355) (lf 1144036915530023070) (lf 3178785)) (node (lf 8117414157133615890572) (lf 47834058006599) (lf 1908841) (lf 3375445)) (node (lf 6912548903) (lf 15906480269) (lf 110620845065368920025317422) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 13422362659) (lf 40134926082057) (lf 40134926082057)) (lf 3288702993) (lf 14564270233) (lf 14093884496544365527102)) (node (node (lf 253977) (lf 126457259802696) (lf 253977) (lf 253977)) (lf 139100905971869) (lf 123710025179345) (lf 3195179)) (node (lf 2214846489) (lf 1646665) (lf 128108608659625) (lf 3375457)) (node (lf 10920940892388331929636) (lf 13893165199) (lf 1974385) (lf 13087408144)))) (node (node (node (node (lf 1204359) (lf 125354526933016) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 123709085573321) (lf 203417839222834)) (node (node (lf 87420906365063) (lf 13087604776) (lf 87420906365063) (lf 87420906365063)) (lf 12148170899) (lf 139103322218715) (lf 3318163)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (lf 4228358177) (lf 13134550210374361710628) (lf 3277117)) (node (lf 303139) (lf 8560262142083443753096) (lf 1007723) (lf 3260777))) (node (node (node (lf 13221568645) (lf 123155772080156) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 8855446076609906966728) (lf 16510681304)) (node (node (lf 14161191059) (lf 125356405981236) (lf 14161191059) (lf 14161191059)) (lf 170428463464486) (lf 69825364451415) (lf 3375385)) (node (node (lf 103914654638235) (lf 17046683755) (lf 103914654638235) (lf 103914654638235)) (lf 1613893) (lf 13208337187768711561254) (lf 3408201)) (node (lf 88255274378863047984037892) (lf 7315529805) (lf 139104127590573) (lf 3506545))) (node (node (node (lf 13356032135) (lf 126454441230366) (lf 13356032135) (lf 13356032135)) (lf 12819226767) (lf 1777753) (lf 139105000063196)) (node (node (lf 29139004465157) (lf 15436636262) (lf 29139004465157) (lf 29139004465157)) (lf 16845856923) (lf 53332689952801) (lf 3227941)) (node (lf 122608365609119) (lf 56629748359175) (lf 62129454243913) (lf 3539285)) (node (lf 88859811084653856798556166) (lf 7449747535) (lf 132507192058063) (lf 3441023))) (node (node (node (lf 110510650499207) (lf 15033172003) (lf 110510650499207) (lf 110510650499207)) (lf 62125695639569) (lf 8255152219) (lf 1148555360443547838)) (node (node (lf 712729) (lf 16913072200) (lf 712729) (lf 712729)) (lf 1564735) (lf 1013431976714764496) (lf 3326251)) (node (lf 6509830173) (lf 57729259986953) (lf 15638257865) (lf 3490145)) (node (lf 11342766245) (lf 8781650092566125265038) (lf 111225898279995991999184976) (lf 126453501706256)))) (node (node (node (node (lf 1597587) (lf 131951596797976) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 123709085573265) (lf 2023603)) (node (node (lf 113810124955783) (lf 125355600674856) (lf 113810124955783) (lf 113810124955783)) (lf 33538661834773) (lf 123709890863261) (lf 3449251)) (node (node (lf 102815008792731) (lf 131956697071716) (lf 102815008792731) (lf 102815008792731)) (lf 1441222253663977504) (lf 130307766132901) (lf 3440961)) (node (lf 1351843) (lf 12175328519692063703106) (lf 2056427) (lf 3244397))) (node (node (node (lf 13221666949) (lf 15771861020) (lf 13221666949) (lf 13221666949)) (lf 3154436111) (lf 5973254165) (lf 8255135803)) (node (node (lf 1220629) (lf 131953475846196) (lf 1220629) (lf 1220629)) (lf 12080971928) (lf 123710025195679) (lf 3490073)) (node (node (lf 88521223348365) (lf 17047715966) (lf 88521223348365) (lf 88521223348365)) (lf 4899512325) (lf 127008828350631) (lf 3539273)) (node (lf 125906229502117) (lf 7315628109) (lf 1957999) (lf 3424627))) (node (node (node (lf 40134925950983) (lf 139648580960286) (lf 40134925950983) (lf 40134925950983)) (lf 3288719401) (lf 53332287348809) (lf 139104060407996)) (node (node (lf 83417800140907063963435012) (lf 16107724912) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4094074925) (lf 106389051217826615441096736) (lf 3309863)) (node (lf 855771900802187406) (lf 98531217785703672605851654) (lf 62129454227497) (lf 3473751)) (node (lf 1035923583082487970) (lf 7449862223) (lf 132507191861423) (lf 3342721))) (node (node (node (lf 110510650499205) (lf 15435874339) (lf 110510650499205) (lf 110510650499205)) (lf 132503030849681) (lf 14967070931) (lf 70927023743073)) (node (node (lf 253959) (lf 15435874390) (lf 253959) (lf 253959)) (lf 516127) (lf 1013430876934635680) (lf 3424565)) (node (lf 6509830161) (lf 99135754527527676485877768) (lf 132506789388489) (lf 3342691)) (node (lf 11879653513) (lf 62128917192783) (lf 111225898279995991730552880) (lf 139647641436176))))) (node (node (node (node (node (lf 548871) (lf 92369177608216) (lf 548871) (lf 548871)) (lf 1433773) (lf 53331750395921) (lf 1085498367919587504)) (node (node (lf 7379454317793297612932) (lf 16107462768) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1080961229026328744) (lf 1810525) (lf 3162371)) (node (node (lf 1253401) (lf 17046683734) (lf 1253401) (lf 1253401)) (lf 8523341871) (lf 8634112179769926238370) (lf 3408183)) (node (lf 88521357598865) (lf 119311039013061) (lf 16175145129) (lf 3539301))) (node (node (node (lf 2483101701) (lf 10940022812) (lf 2483101701) (lf 2483101701)) (lf 11879686285) (lf 132506252353741) (lf 1126035161941164210)) (node (node (lf 6493974569610265067656) (lf 16912810024) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1387137825643986964) (lf 53332690034775) (lf 3211529)) (node (node (lf 1286173) (lf 131956831289446) (lf 1286173) (lf 1286173)) (lf 565315) (lf 1062977070777794724) (lf 3178821)) (node (lf 29140078370853) (lf 1695939) (lf 13429720636300764741676) (lf 3309935))) (node (node (node (lf 122887) (lf 92369580261406) (lf 122887) (lf 122887)) (lf 91277957943850287122137102) (lf 186922882859028) (lf 17114816731)) (node (node (lf 3556941843) (lf 704579) (lf 3556941843) (lf 3556941843)) (lf 94905178124558541550665754) (lf 140202699514015) (lf 3440925)) (node (lf 8117288054694580748428) (lf 918844288368394372) (lf 9076843046387410583718) (lf 3342667)) (node (lf 3154452519) (lf 15906480325) (lf 69826572574767) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 548899) (lf 22541666230281) (lf 22541666230281)) (lf 3288703017) (lf 15101272265) (lf 14093889002893577404478)) (node (node (lf 810733704834072708) (lf 13422477384) (lf 810733704834072708) (lf 810733704834072708)) (lf 139100906021045) (lf 123710025212121) (lf 3506473)) (node (lf 999903581552459918) (lf 127007486173319) (lf 13282160193960348811304) (lf 3277149)) (node (lf 57727649128487) (lf 14027448463) (lf 8855513644349823500462) (lf 92368640737296)))) (node (node (node (node (lf 1204357) (lf 109961363914776) (lf 1204357) (lf 1204357)) (lf 1925295) (lf 62128917192721) (lf 1007715)) (node (node (lf 112711552966797) (lf 17046986878) (lf 112711552966797) (lf 112711552966797)) (lf 3557187603) (lf 6510321693) (lf 3252619)) (node (node (lf 14563942553) (lf 15772418144) (lf 14563942553) (lf 14563942553)) (lf 105015844126878) (lf 59930162274341) (lf 3522871)) (node (lf 123705863938201) (lf 8560226109437932765320) (lf 893035) (lf 3457383))) (node (node (node (lf 4630814725) (lf 13087506460) (lf 4630814725) (lf 4630814725)) (lf 15906218149) (lf 123709085524113) (lf 2023657)) (node (node (lf 7674638256168252850312) (lf 109963242962996) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 846776247694688404) (lf 53332690001951) (lf 3293461)) (node (node (lf 85837127663781805736280084) (lf 16108052592) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1630403) (lf 61029808136231) (lf 3227975)) (node (lf 55528088969221) (lf 1679437) (lf 139104396091597) (lf 3441009))) (node (node (node (lf 11208302727) (lf 10603905054) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 5973401671) (lf 139105067180253)) (node (node (lf 29138736029701) (lf 15301640259) (lf 29138736029701) (lf 29138736029701)) (lf 12819325107) (lf 1843297) (lf 3244321)) (node (lf 1302559) (lf 56630151028807) (lf 62129454243941) (lf 3391829)) (node (lf 56627600613383) (lf 1695823) (lf 110621361578709332567638062) (lf 3359103))) (node (node (node (lf 79790579942186610048679940) (lf 13423108168) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7583703085) (lf 123159866572952) (lf 140203773386943)) (node (node (lf 5838725145) (lf 13422649416) (lf 5838725145) (lf 5838725145)) (lf 139100905906333) (lf 123710025179297) (lf 3244331)) (node (lf 6509830175) (lf 44535120453701) (lf 16175145191) (lf 3408225)) (node (lf 10920940888539839889416) (lf 16040845519) (lf 62129856946257) (lf 109960827043856)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 3288703013) (lf 132505178595529) (lf 2056439)) (node (node (lf 96217938927759) (lf 109962437656616) (lf 96217938927759) (lf 96217938927759)) (lf 837768498751226002) (lf 123709890977949) (lf 3326211)) (node (node (lf 10404368998033204142098) (lf 126459138850916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8657559601) (lf 13134568224772871192612) (lf 3350935)) (node (lf 319523) (lf 647245) (lf 1941739) (lf 3309929))) (node (node (node (lf 11074117765) (lf 125354795368476) (lf 11074117765) (lf 11074117765)) (lf 3288719399) (lf 8855378520966094717072) (lf 2056315)) (node (node (lf 12013756563) (lf 126455917625396) (lf 12013756563) (lf 12013756563)) (lf 1482921) (lf 69825364418639) (lf 3408153)) (node (node (lf 103914386186389) (lf 17047576702) (lf 103914386186389) (lf 103914386186389)) (lf 5167980613) (lf 13208364209916567142438) (lf 3424585)) (node (lf 88255274414894044026257412) (lf 6241755205) (lf 139104127393965) (lf 3539313))) (node (node (node (lf 891803995215036551) (lf 10604077086) (lf 891803995215036551) (lf 891803995215036551)) (lf 16040583343) (lf 6510288983) (lf 139105000063164)) (node (node (lf 1946329093) (lf 876611) (lf 1946329093) (lf 1946329093)) (lf 1548349) (lf 53332555735073) (lf 3260709)) (node (lf 105014032031887) (lf 56630687948871) (lf 62129454243881) (lf 3359063)) (node (lf 127005338443943) (lf 6375989319) (lf 132507192058031) (lf 3473791))) (node (node (node (lf 110511187370119) (lf 15033720928) (lf 110511187370119) (lf 110511187370119)) (lf 7583703057) (lf 14967087323) (lf 1148555359906676926)) (node (node (lf 253971) (lf 139651399532616) (lf 253971) (lf 253971)) (lf 516155) (lf 1013431976714764448) (lf 3457327)) (node (lf 2214797329) (lf 99135754527527676485877828) (lf 15638257833) (lf 3514795)) (node (lf 11879653543) (lf 1712209) (lf 111225898279995991999184944) (lf 15771762704)))) (node (node (node (node (lf 873787397950718084) (lf 16912678936) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234853) (lf 132505178595473) (lf 2056419)) (node (node (lf 113811198828687) (lf 126455112319016) (lf 113811198828687) (lf 113811198828687)) (lf 29140480991253) (lf 139103322218653) (lf 3514795)) (node (node (lf 120407194837147) (lf 16913301604) (lf 120407194837147) (lf 120407194837147)) (lf 11806492702015303843872) (lf 1062977070778040516) (lf 3473729)) (node (lf 1368227) (lf 1695949) (lf 1941613) (lf 3309933))) (node (node (node (lf 13221798021) (lf 131951865233436) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 6241689621) (lf 13946306040904549089338)) (node (node (lf 15944596496403) (lf 16912908340) (lf 15944596496403) (lf 15944596496403)) (lf 1531963) (lf 140202833862863) (lf 3522841)) (node (lf 103914654638229) (lf 6778626117) (lf 131407143297191) (lf 3162443)) (node (lf 125906229436549) (lf 14027432133) (lf 69826572574823) (lf 3539315))) (node (node (node (lf 22541129293829) (lf 11274616867) (lf 22541129293829) (lf 22541129293829)) (lf 26941189333009) (lf 6510288969) (lf 2089087)) (node (node (lf 86321931657363) (lf 2064451) (lf 86321931657363) (lf 86321931657363)) (lf 4094074909) (lf 106390194929471084095537184) (lf 3375401)) (node (lf 999887088878043278) (lf 98531217821735768159698950) (lf 57731139051561) (lf 3490135)) (node (lf 1384489) (lf 100949364644900102929432590) (lf 140203773452495) (lf 83572547584016))) (node (node (node (lf 110511187370117) (lf 15436374118) (lf 110511187370117) (lf 110511187370117)) (lf 132503030833321) (lf 14967070875) (lf 8658083953)) (node (node (lf 5838725127) (lf 876630) (lf 5838725127) (lf 5838725127)) (lf 1040447) (lf 1859683) (lf 3473717)) (node (lf 87046200935750735069642768) (lf 99135754527527676485861384) (lf 132506789388457) (lf 3375461)) (node (lf 15637815465) (lf 53331750395977) (lf 111225898279994892218925104) (lf 85772107743256))))) (node (node (node (node (node (lf 548883) (lf 98966247473176) (lf 548883) (lf 548883)) (lf 1532077) (lf 62128917192777) (lf 1085498367919390896)) (node (node (lf 86321394720901) (lf 2064419) (lf 86321394720901) (lf 86321394720901)) (lf 1466419) (lf 6510321755) (lf 3187075)) (node (node (lf 2214797321) (lf 125359358771296) (lf 2214797321) (lf 2214797321)) (lf 8523341855) (lf 1876069) (lf 3424567)) (node (lf 123705863954585) (lf 114912455598217) (lf 132506789159081) (lf 3359079))) (node (node (node (lf 4630585349) (lf 92369446043676) (lf 4630585349) (lf 4630585349)) (lf 15906250925) (lf 123709085556881) (lf 2089207)) (node (node (lf 7674566190327676371080) (lf 139649252048936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387141674136010772) (lf 69825498701915) (lf 3293449)) (node (node (lf 51129237069845) (lf 16913317990) (lf 51129237069845) (lf 51129237069845)) (lf 581699) (lf 1892455) (lf 3227973)) (node (lf 55528357437477) (lf 1794255) (lf 139104396091621) (lf 3342703))) (node (node (node (lf 319495) (lf 98966650126366) (lf 319495) (lf 319495)) (lf 11879702695) (lf 186923151294484) (lf 17114816699)) (node (node (lf 15944596496389) (lf 1597526) (lf 15944596496389) (lf 15944596496389)) (lf 12819341499) (lf 1144037465621479630) (lf 3490077)) (node (lf 8117414157133615939732) (lf 1026932878448541828) (lf 9076870068535266164902) (lf 3359055)) (node (lf 56628003282983) (lf 13758931085) (lf 69826438291535) (lf 3244411))) (node (node (node (lf 40133852274697) (lf 1335363) (lf 40133852274697) (lf 40133852274697)) (lf 26941055115281) (lf 123709622395033) (lf 14093889002893577273406)) (node (node (lf 204819) (lf 123158724870216) (lf 204819) (lf 204819)) (lf 139100906021021) (lf 123710025212113) (lf 3522857)) (node (lf 1318945) (lf 927851487757353094) (lf 132506789404901) (lf 3342685)) (node (lf 57727649128485) (lf 14966972615) (lf 9372026984762365821102) (lf 98965710602256)))) (node (node (node (node (lf 1335429) (lf 10201251864) (lf 1335429) (lf 1335429)) (lf 1925307) (lf 101553901283135817486237712) (lf 1007667)) (node (node (lf 918828891648401540) (lf 98967321215016) (lf 918828891648401540) (lf 918828891648401540)) (lf 483379) (lf 6241755165) (lf 3260675)) (node (node (lf 14563877001) (lf 131956428636256) (lf 14563877001) (lf 14563877001)) (lf 139650796044462) (lf 13134568226422340206660) (lf 3391803)) (node (lf 123705863938193) (lf 8560262138234951729288) (lf 909419) (lf 3506535))) (node (node (node (lf 9463472261) (lf 109961632350236) (lf 9463472261) (lf 9463472261)) (lf 15906349229) (lf 132505178546321) (lf 2023641)) (node (node (lf 7674638256168252833928) (lf 12080300084) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 417831) (lf 69825498701903) (lf 3277079)) (node (node (lf 85837127663781805736230924) (lf 2064491) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1728707) (lf 13208364209916567371846) (lf 3342663)) (node (lf 55528894341157) (lf 5436448837) (lf 139104396091565) (lf 3457393))) (node (node (node (lf 13355786375) (lf 123155906297886) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 6376054855) (lf 139105067049149)) (node (node (lf 1677893637) (lf 15302418532) (lf 1677893637) (lf 1677893637)) (lf 12819325083) (lf 53332690051153) (lf 3293473)) (node (lf 86441664369572614550798350) (lf 56630687899719) (lf 57731273498697) (lf 3473749)) (node (lf 6912598055) (lf 5436465223) (lf 110621361574202983892762670) (lf 3383707))) (node (node (node (lf 79791760533807327459983364) (lf 704547) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288670225) (lf 1794139) (lf 1148555360443678942)) (node (node (lf 204807) (lf 15772221512) (lf 204807) (lf 204807)) (lf 851282596235411612) (lf 123709890961617) (lf 3260715)) (node (lf 2214830105) (lf 40136939708425) (lf 132506789404873) (lf 3440993)) (node (lf 10920940892388331929608) (lf 14966972559) (lf 62129856946225) (lf 9664380944)))) (node (node (node (node (lf 1597575) (lf 10201423896) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 114912858284177) (lf 2023651)) (node (node (lf 113810124972175) (lf 11274993704) (lf 113810124972175) (lf 113810124972175)) (lf 1482805) (lf 139103053766813) (lf 3350935)) (node (node (lf 10404369013426366930962) (lf 15301697636) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1441185969645944864) (lf 13134568226422339960868) (lf 3375425)) (node (lf 417827) (lf 745549) (lf 1958123) (lf 3342697))) (node (node (node (lf 13221601413) (lf 126454307012636) (lf 13221601413) (lf 13221601413)) (lf 4228259887) (lf 119860928987282) (lf 8523833435)) (node (node (lf 14161240211) (lf 12080472116) (lf 14161240211) (lf 14161240211)) (lf 1482905) (lf 69825364418591) (lf 3424537)) (node (node (lf 103914386186381) (lf 16913399920) (lf 103914386186381) (lf 103914386186381)) (lf 42336097181701) (lf 13208364209366475784230) (lf 3457353)) (node (lf 125905692598437) (lf 7315497029) (lf 8855504637150434525356) (lf 3359091))) (node (node (node (lf 1122313) (lf 131951999451166) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 5973401673) (lf 139104999932092)) (node (node (lf 3557007381) (lf 1925187) (lf 3557007381) (lf 3557007381)) (lf 4094124085) (lf 70925010313249) (lf 3309861)) (node (lf 122608365592731) (lf 56630687883271) (lf 57731273269289) (lf 3408215)) (node (lf 127005338427527) (lf 7449731143) (lf 140203907735759) (lf 3506559))) (node (node (node (lf 110512261111943) (lf 15301640227) (lf 110512261111943) (lf 110512261111943)) (lf 97318524493969) (lf 14832853203) (lf 1148553160883421374)) (node (node (lf 5838725139) (lf 15033172054) (lf 5838725139) (lf 5838725139)) (lf 8523341883) (lf 1013431976714698912) (lf 3375413)) (node (lf 53328528744465) (lf 99135754491495030974873608) (lf 128108608430249) (lf 3539297)) (node (lf 11879653541) (lf 53331750412361) (lf 111225344864161882050265136) (lf 131951059927056)))) (node (node (node (node (lf 1089541) (lf 139648178307096) (lf 1089541) (lf 1089541)) (lf 7315365933) (lf 123709085556937) (lf 2056371)) (node (node (lf 927837190414786694) (lf 11275165736) (lf 927837190414786694) (lf 927837190414786694)) (lf 33538661720085) (lf 139103053652125) (lf 3547567)) (node (node (lf 981871590655615122) (lf 139653278580836) (lf 981871590655615122) (lf 981871590655615122)) (lf 1441222253663879200) (lf 1062977070778040484) (lf 3506497)) (node (lf 1466531) (lf 1679555) (lf 62129722662989) (lf 3342701))) (node (node (node (lf 1105927) (lf 16912711708) (lf 1105927) (lf 1105927)) (lf 4228243471) (lf 186923151458372) (lf 17114833147)) (node (node (lf 1677893651) (lf 139650057355316) (lf 1677893651) (lf 1677893651)) (lf 4228358203) (lf 123710025097375) (lf 3244315)) (node (lf 121508719763613) (lf 6778560517) (lf 9076870068535266394310) (lf 3244363)) (node (lf 6641602578041397330052) (lf 14832771277) (lf 62129856897103) (lf 3252619))) (node (node (node (lf 22541666164741) (lf 11275624488) (lf 22541666164741) (lf 22541666164741)) (lf 62125695688745) (lf 6510288921) (lf 69827243663455)) (node (node (lf 99516339626131) (lf 2064579) (lf 99516339626131) (lf 99516339626131)) (lf 4094009373) (lf 106390194929471084095471648) (lf 3408169)) (node (lf 999903581619609754) (lf 127007486189767) (lf 62129453998121) (lf 3539287)) (node (lf 26940786663461) (lf 14027448519) (lf 140203773452463) (lf 85771570872336))) (node (node (node (lf 110511187435657) (lf 1335403) (lf 110511187435657) (lf 110511187435657)) (lf 132503030833297) (lf 14698569883) (lf 8658083937)) (node (node (lf 712735) (lf 1925206) (lf 712735) (lf 712735)) (lf 8523341871) (lf 6913040483) (lf 3506485)) (node (lf 88521357631641) (lf 119310502125765) (lf 15638241481) (lf 3391845)) (node (lf 385069) (lf 62127843418185) (lf 132507192107241) (lf 86871619387416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114231ec5930c79 0x114249ec34f08b6 0x1dba49fc3550952 0x250e35b89418f82) (w 0x1dfa2bbc5770719 0x25163d5877f8f96 0xa8a4a3c3c7011d 0x1d524a4c28901a2)) (q (w 0x2536398894b8f9e 0x1acc4a7c7cf0e05 0x16402f800892a3 0xc140e282b292a7) (w 0x1b4437681b30406 0x1a1434586870d1a 0x16f433246d18012 0x12ec1d549558cfa))) (q (q (w 0x18fc3294957897e 0x256e22b844292b3 0x22fa4aec7cf0f99 0x22ca4afc8bd12b2) (w 0x258645d88bd0b4e 0x239a4b1c4ff0a5d 0x20424b2c46b08d2 0x259e4b2880d08ca)) (q (w 0x223a4b4c63f0cad 0x1f3c3a5496b8572 0x11044b7c75512db 0x1f04362497188a2) (w 0x1f2c38c46c58df6 0x25ce3e7876a8df7 0x25de27089758f9a 0x1ede35087b70c25)))) (q (q (q (w 0x25e631f82e90cad 0x18ca4bdc30b0421 0x239c4bec6290ae6 0x1ec43ad497f9212) (w 0x253c37b49818f1a 0x26163e5874c9307 0x15fc40949878eda 0x25cc3aa4989901a)) (q (w 0x1bda4c6c4511317 0x1dd43b9498f8d42 0x13844c8c71f0ee7 0x1be218ec31d1327) (w 0x265e18b89958df6 0x266634c86f90549 0x19524cdc2b712d5 0xbf4333499d8c7e))) (q (q (w 0x26863e78716933f 0x56a4d1c94f0e2d 0xae441349a582fe 0x26a623588ac934f) (w 0x8ee11f823b0565 0xaca11fc17f02b9 0x10ac27d49ab8e06 0x26be3138904935b)) (q (w 0x1e1c4d8c7cf0f51 0x26d62d3865a9367 0xc7a349c6930d61 0x1a7436346b19346) (w 0x26de3e587aa8d8f 0xe6c37887690e85 0xf6422849b98406 0x26ee16a865687b3))))) (q (q (q (q (w 0x1bce10186970de5 0x195a4dec6110a25 0x5fc42249bf85d6 0x270e3e586f89383) (w 0x271624f85ad0cb5 0x271e3a887750dfd 0x272e22289c9854a 0x11ac47249cd8512)) (q (w 0x1e043d8874e939f 0x274e289844513a3 0x1f324eac98709c5 0x265419049d79342) (w 0x276e313863293b3 0x1d424eec67f103e 0x5fc42749df8eea 0x167432d49e1831a))) (q (q (w 0x27963e7878693c7 0x18dc33349e78efa 0x27ae2d3860293d3 0x195a4f6c49909e5) (w 0x125c1d549ef890a 0x1bc6378820293e3 0x13e24f9c49d09f5 0x1f324fac1870982)) (q (w 0x11e427a49b19362 0x27e624e89be93ef 0x17a24fdc11d02b9 0xf0c1d549fd87d2) (w 0x13e427d83e708ea 0x280624e87fc93ff 0x2392501c27d0c15 0x268c18d4a0586be)))) (q (q (q (w 0x9c44ec82a69347 0x1fc08849d98356 0x28263148632940f 0xaca505c4530a72) (w 0x268c1594a0d85fa 0x1f2c36f49a385fa 0x7ac37cc6f9141f 0x6ac138855b0542)) (q (w 0x1b843e0871a9423 0xf9c23e84c69427 0x1ffa50ac16302b6 0x68c0f54a1782da) (w 0x1a743ae84509433 0x12ac1598a1b8e16 0x1f043ac4a1d85fa 0x287e22887d30eb3))) (q (q (w 0x12ac50e860f133e 0x5b4180831e943b 0x288e3e087349443 0x13841bd8a258ede) (w 0x28a631f866e944f 0x1c1e3e987c10e0d 0x1f72515c6670566 0x1efc3454a2d80d2)) (q (w 0x16e2517c0090dda 0x28c628e8521045a 0x1142519c2e90421 0x1b8251ac6a10eaa) (w 0x28e63d68a378f82 0x16740d185fd03d6 0x28ca51dc51d0a42 0x25cc3814a3385ca)))))) (q (q (q (q (q (w 0x28f614482a092e7 0x114251fc7bf0e7d 0x1f2c3994a418956 0x16c428e4a438e9a) (w 0x291e2d8851e948b 0x842524c2890565 0x52c525c2e705da 0x27c624f89f0949b)) (q (w 0x199a527c1ab0a25 0xb3c1874a5192ea 0x1a52187c16302ba 0x1d3421f46958d2e) (w 0x1dcc26c46978d32 0x29563ba875c94a7 0x6ac0f54a578e16 0x292252dc55b14b3))) (q (q (w 0x19043124a5d85fa 0x110a263c4c708f6 0x29862468a5f81ae 0x190c1d585b50421) (w 0x292c32d86570c82 0x75415d45b593e2 0x299633f8a1c94c7 0x299e50581c30692)) (q (w 0x29a60d5855d0a25 0x299e40f8a67101d 0x1d7434e870b1491 0xc6a34ec2f308a2) (w 0x29ae26e875d9322 0x76434e82b5100d 0x19c4251824d101e 0x6741a4863f0cde)))) (q (q (q (w 0x299c40e80530386 0x1a76505853d0c52 0x13724c6c98d09b9 0x265418d4a67930e) (w 0x138a537c2a314db 0x262c26e4a71880e 0x29d6138831e94e7 0x29de12381f503b1)) (q (w 0x1ce2323c6470421 0x29e637287398eea 0x157c20381ef06f6 0x1a7c35e4a7b84e2) (w 0x138253ec1090d7b 0xce421f4a7f881a 0x2a0e06588289503 0x1a34542c68b0011))) (q (q (w 0x26ae35089aa950f 0x25be221896f1481 0x110a507ca0f0e99 0xfd43014a898e9a) (w 0x2a362ae83789517 0x225a547c11b02bd 0x5e450e82fd14ea 0x2a360358a8c94eb)) (q (w 0x2a4645683391165 0x1b82549c6f30f4d 0x1b9a4a0c4e31282 0x1a7c38646e78d3e) (w 0x2a560ea82108e1b 0x2a5e203855f06f5 0x2a6606882890549 0x80a380c69f0e01))))) (q (q (q (q (w 0x28942714a2f945e 0x2a7620383749537 0xaca54fc6ed0405 0x157448d4aa18c22) (w 0x1cfe39f839a9547 0x1dc43d7c7b10f5d 0x2a9e27185fd154b 0x2aa619c855906e9)) (q (w 0x1cca555c11d0905 0x9c452d4aad8efe 0x2ac639c8374955f 0x1b7a559c0cb105d) (w 0x1a7c3da4ab58efe 0xa9255bc7210bfa 0x1ac45064ab981a2 0x1ec439b46b185fa))) (q (q (w 0x2a0a55dc6b90e6f 0x2d414a4a8381a2 0x2aee55d8108957b 0x110255fca430889) (w 0xc7a560c6990e9a 0x1a2c4a94ac38e36 0x16cc28f468b8d1a 0x29244a8810892a7)) (q (w 0x183c333495181a2 0x2b1e4c286b4958b 0x22564c48b087d 0x2a22342c6870d0a) (w 0x3cc34e46878d32 0x1c6419046999206 0x2b2e4a586f69513 0x1ae4566c7b10dc5)))) (q (q (q (w 0x2b3e07989028d73 0x1c12323c59b0c8d 0x945424ad18d0e 0x1bdc3768a990d1a) (w 0xb6c13186a10406 0x1c0c07380ef05ae 0x28344a889a30d62 0xeaa346c2fd0512)) (q (w 0x1f0435b46a1823a 0x12ac5398a408d6f 0x110c34f87528ddb 0x68c37081e88d3f) (w 0x1fbc156869b00ca 0x29d40c081310e36 0x131c4828a1502ca 0x27c432b861f0c7e))) (q (q (w 0x13341a4832d05d6 0x225c13888ff0d02 0x131e34f87208263 0x19c234dc68114ea) (w 0x1a6c482869f8c7e 0x4c4418848d0196 0xad40ec824f049a 0x14c0e1819d0692)) (q (w 0x25241798a6c8263 0x20c431f82dd0ce2 0x75434685b5120a 0x213409882bb115e) (w 0x231443788fd11fe 0x67419680f301d6 0x282c29d853d0386 0x1a64319846d06be))))))) (q (q (q (q (q (q (w 0x5e426685390c52 0x2982098c6810d3a 0x29da2dac48d14ce 0x3cc480468d833a) (w 0x4c434686090d33 0xe0c34e853d00a6 0x14e4314863308da 0x1bec3a64131899a)) (q (w 0x172c17b8a928d37 0x1a7633186670482 0x1d52370c0610211 0x101c48046fb9342) (w 0x12ac4534755940a 0x46405c4951912e 0x22fc3408a1c9343 0xf7c3048a291176))) (q (q (w 0x1a3445e88af07ce 0x18cc23582b706ce 0xcb41a486290386 0x282c29e853900a6) (w 0x12344b749f18262 0x299e3988aa8940b 0x29ce3ba87830a2d 0x29ea502c0d71409)) (q (w 0x5fc41f4a7580d2 0x1ec43848a5c94ef 0x1b72371caaf0dc6 0x2a4e3818a858f9e) (w 0x2b4e33f8a1d112d 0x287633f8a1d1201 0xd1256ac2b90261 0x23e40548a3b006e)))) (q (q (q (w 0x15c03486e30fde 0x23943aa8a7b0abe 0xd2450e827114ca 0xfac1ef839d065a) (w 0x2b4c12386090cfe 0x6740e18ad503b2 0x14f429d85390692 0xd9c1ef89f11416)) (q (w 0x1fea29dc053065a 0x1824056893914ea 0x23d4086810f114e 0x28a431982b90d1a) (w 0xf9c1ef83eb0a76 0xd2431481c306ce 0x14f429c8053065a 0x18ca29dc1311416))) (q (q (w 0x18a429d86e388d6 0x298229dc1310a72 0x21623aac48d13aa 0xf9c0b189f181fe) (w 0x240c1b3824f049a 0xae4235810d03b2 0x18a40ce853b0c66 0x4c429c8053065a)) (q (w 0x14ee17d8a488263 0xd9a505ca6d0541 0xb443124a1d88d6 0x262c26c4a3b85a6) (w 0xbc616582f094db 0x17d253ac26f0641 0x18ca53dc6631362 0xcb433b83e7143a))))) (q (q (q (q (w 0x244c2348632943b 0x93415c81d895a7 0x14c0ce8ad3143a 0x2b4e567881c943b) (w 0x1a6c18f4ad58c7e 0x201c22c88ae95af 0x2b6e232863295b3 0x2b5433783e706ce)) (q (w 0xcb429e86290a72 0x3cc47b4ad580a6 0x2b560988ad51022 0x2b5440f80f31209) (w 0x14e429e8131143a 0xfac35045398c52 0xcb44ab816302be 0x1a861e2851e8a7b))) (q (q (w 0x1df24abc6e703d5 0x1c0e3818a1d8f9e 0x2b5615286110a21 0x157c0f786b90211) (w 0xd7c23646b980d6 0x157c03581ee95bb 0x14bc306866a95bf 0x2b8e04a80ac95c3)) (q (w 0x1f32572c5bd0cc5 0x26c42fd4a1d943a 0x2b9e3e087d29363 0x18a42b485030a89) (w 0x290e521837c95d3 0x1fb2575c3390889 0x19ca576c06b00ca 0x1f2c3c44aef8982)))) (q (q (q (w 0x2bce1f485e695e3 0x2bd62e385c91371 0x1eb257bc94d06f1 0x1e2c2fa8af98f82) (w 0x2bf63d485fa95f7 0x17d257dcafb0a61 0x18342974945928a 0x126420f84fa95ff)) (q (w 0x23bc2c1892c9603 0x2c163ba87829607 0x1f32583c9d10a1d 0x167432a498f931e) (w 0x2b9e573878a9613 0x1e323e6c96d0f99 0x2bc43a6478d8f62 0x2a4422b844492db))) (q (q (w 0x2a143c34af186d6 0x2a162dd866e8f0f 0x111a3a8ca730ea1 0x1ec43c04a73938e) (w 0x1cd657c87348f03 0x1a4205837d0bfa 0x2c2e1a4853295f3 0x14fa586c3330715)) (q (w 0x169c32a4b0f8b76 0x2c4e32a89309623 0x58a58ac04f0a89 0x18743384b178946) (w 0x2c6e205837c9633 0x2258ec3c109f5 0x1a41be46958d2a 0x2c8604980ac963f)))))) (q (q (q (q (q (w 0x16f42fd873506f5 0x13fc2984b238816 0x17d44db874c964b 0x2afc1bc474d8886) (w 0x2c9e39a85fa936f 0x2ca6138826f0fed 0x14ca390c7230e41 0xfca391c34f09fe)) (q (w 0x9cc49b4b2b812e 0x2c1435d4b2d8ff2 0x1e2e3e0878a960b 0x13d2597c40b0fb9) (w 0xd245874b318946 0x2cce1a78450961f 0x191a3a8c751087d 0x2cd633b86730bb2))) (q (q (w 0xd041cd8a3f0e4d 0x25ee4bd8b348e4f 0x148e329861d0a45 0x191c10883090ce5) (w 0x19d430a8676947f 0x19de07f88528ceb 0x2cde47983391239 0x2ce601a822b0381)) (q (w 0x2ce24a3c037128d 0x6740ed4b398336 0xa560cf829483b7 0x17a2325c59b0c95) (w 0xcb41b445e98b2e 0x17962cb85e486d3 0xd9a198c3310a09 0xcbc21b4367865a)))) (q (q (q (w 0xd1e1958346865f 0x7621a2c32b0689 0x165c2f341d9833a 0x14162ca85b6886f) (w 0x7022dbc5950b71 0x66c0df41c18336 0x16e62cb89fc837f 0x2bca2f3c2d11579)) (q (w 0x16342d249fd8b2e 0x168e2c685a28b4b 0xd020e9c19503a5 0xc9c1ac4341864a) (w 0xd76193835c86b3 0x17321adc32706b5 0x163c2e745cd8b1e 0x172e2c785ca8b9f))) (q (q (w 0x6ca280c5910a01 0x64c0da41b38326 0x2af622a8a40836b 0x27fa391c54f0e45) (w 0x11544b749ff8656 0x14f60c1853c92df 0xf623aac4550ea9 0x9cc57c43d9896a)) (q (w 0x2bd62c78af495e7 0x1b4257cc5531645 0x1a4400446d18326 0x1a2634480088d23) (w 0x80a004c68f0011 0x1bac101468f8dd2 0x80e37782028dd3 0xb12122c6f50489))))) (q (q (q (q (w 0x1cf41cd42c58e1e 0x1bbe3a0839a8dd7 0xe6a37ac7430735 0x1d1c1ee439b8e8a) (w 0x1c3e3bd850087bb 0x184a280c7790a01 0x1eec309473d8f72 0x184e3de86128e83)) (q (w 0x18f23a1c7c90c79 0x1f3c364463d8f8e 0xf763e783dc8d93 0x1cf2162c7cb0589) (w 0x1ec4122473d8f96 0x1d063e08740848b 0x1a3a35dc7750d75 0x1f0c375468f8f86))) (q (q (w 0x1a263e286888dd7 0x1b4a374c7c50dd1 0x1efc39646d38f7e 0x1b563d186d48e5b) (w 0x223a2c7a30f25 0x1e8c10140098f46 0x1bbe3d186ee8407 0x1ab2353c7690d4d)) (q (w 0x1da436746ad8ed2 0x1a463b486908d9f 0x1b0a37ac7690de9 0x1c5435446c38e2a) (w 0xe961d2801c8d53 0x72195c32b0039 0xcb400e43238646 0xe7e1cf801c865b)))) (q (q (q (w 0x721d4c3a90039 0x233c00e47159126 0x1da6461801c8e8f 0x723bac8df0039) (w 0x236c00e477991c6 0x1e4e463801c8ef7 0x723d1c8d30039 0x232c00e47b19016)) (q (w 0x1eee455801c8f73 0x723dec7eb0039 0x6c1d5401d905a 0x1efe43483aa8037) (w 0xeaa008c0110755 0x22043df4017802e 0xcc60d083308757 0xc8a2f3c19f0bcd))) (q (q (w 0x664387432390ce 0x14060cc85008e1f 0x1d1a38ac85f0e29 0x21b43b4474790f2) (w 0x1dd644487748ed3 0x1dea3bcc88d0ef1 0x21c43c9477b910a 0x1e8e43e87a28f27)) (q (w 0x1ee23d8c8030f61 0x218c3dd47b990ea 0x1ef63f187bc8f77 0x281200ec8250039) (w 0x157c57947bf88aa 0x1f0e0d58ad48f83 0xa823e2c1ab0a2d 0x20fa3e3c1ab137a)))))))) (q (q (q (q (q (q (q (w 0xa2c51747c985ba 0xa8c0d487cb851a 0x1dfc3e347cf854e 0x12f400b47c79386) (w 0x8bc32b47e38972 0x161c1c847eb8a0a 0xd3c45a480b8856 0x954186482d915a)) (q (w 0x21a631f8a290ce6 0x220645d85bd1169 0x224e48f833911e9 0x29c23f5c7eb0ca5) (w 0x1a040bc88ab88c6 0x231e16a83209187 0x232e12482530149 0xdf2467c0cb0881))) (q (q (w 0x2b1c22048d3880e 0x123406588db8212 0x238e54d837c91bf 0x14344dec6e703e1) (w 0x230c4718aa70eee 0x1ac138868102f2 0x131c1904a05880e 0x1a04138848d0196)) (q (w 0xb5417581791062 0x261422244c79206 0x71c0e68a2e94e3 0x2b5631f86729537) (w 0x7aa579c5bb0be9 0x39c5434b238386 0x16f40e585309677 0x129c4f44b3d89fe)))) (q (q (q (w 0xfec201839a93d3 0x141430f8658967f 0x2ce4044808b055a 0x72c59240898296) (w 0x2d0e15881ee9683 0x2d162dd84a30cdd 0x199c24286350cad 0x163c2fa4b4789b2)) (q (w 0x64c0f54b498b1a 0x121c1cd4b4b832a 0x2d0e3738b42969b 0x169637a879d0b49) (w 0x33c05f80ef0d29 0x16434a40bf8212 0x39c05f879d80be 0x27a44ba84dc817f))) (q (q (w 0xe6a4bac487094e 0x17f42fd859f0b86 0x7240738694969f 0x1e740f881ef035a) (w 0x121c21f479d81ce 0x121c25384dc96a3 0x2d5624289e296a7 0x1db25abc59d1339)) (q (w 0x2d6e26e8b598d0e 0x1c4a5aec6430cad 0x2d3a389c2e30406 0x2d3e3ce89e9167e) (w 0x2a7a5afc3c70121 0xbd417c8b430d16 0x1c8419082df063e 0x1a2e07386e71696))))) (q (q (q (q (w 0xe6a5b0c1cb0a65 0x1b9c3ce4b638f3a 0x2d9e1e4865696cb 0x17f205ec0bd0d21) (w 0x101c1be81f10a1a 0x183c159450d80d6 0x18e424589b896d3 0x19a433384d90b86)) (q (w 0xce41be4b6b93d2 0x5c3bc4b6d80d6 0x2ba5b7c9350022 0x2c8203dc08700f6) (w 0x1214221407380e6 0x2dc62de852e9643 0x100c2714b7389fe 0x2dde0778b3a96eb))) (q (q (w 0x2de611b82390cc9 0x168a5bdc325087d 0x16343758b7d8f32 0x8d45b48b788dd7) (w 0xc0c1594b69846e 0x2e0610c85a296ff 0x14425bfc28f16fd 0x18442994b838b22)) (q (w 0x6540c981ec970b 0x2e260248532970f 0x2e2e11c82351649 0x2e3602f80cf0211) (w 0x2e025c4c0471711 0x13fc2874b8f8766 0xe641cb840e9723 0xed41dd85169727)))) (q (q (q (w 0xab430f8656972b 0x164c2c78662972f 0x2e6e1dd850e9733 0xdea5cec59d0ca5) (w 0x16345c1437b80d6 0xcae01e832a9707 0x1d1a5cfc02903d9 0x2e86008801b002e)) (q (w 0x2e8e0d6805f03e1 0x145a0cdc19b0655 0xebc34b432b8346 0x2e9e2578666974b) (w 0x2ea62c685910a1d 0x28a25d5c6390cc9 0x16bc4ce4bad8bae 0x2aa5d8c2e9175f))) (q (q (w 0x1bc204bc097083a 0x25a220ec25b04ca 0x1234481883105d6 0x4400b87929767) (w 0xdf25dac8ff0036 0x7ba512c4e1144a 0xbe45dbc31f1426 0x18e43334bb9838a)) (q (w 0x2ef64dc8bbb85ee 0xe6c3ec86bd017d 0x2efe132825b177a 0x19a25b1ca3716c5) (w 0x10725e0c31f13ae 0xc6c07382d90d22 0x16422187530e42 0x19a202fc0cb00be)))))) (q (q (q (q (q (w 0x2f0e5a082d995ce 0x7b25e2c78703dd 0x72c2898bc7956a 0x72c0f64bc989fe) (w 0x2d041eb85329797 0x2f360e584ff0aa2 0xd625e7c5bb0cc5 0x94410843598e5e)) (q (w 0x187432185450a7e 0x2f4632d86570b5e 0x1952585c9e51615 0x2cec39f4bd38c86) (w 0x2b5e56b84429677 0x151a02fc0cb00be 0x16bc32a4bd58baa 0x66a5ebc2111466))) (q (q (w 0x18742a0419b802e 0x2f662b685d10cde 0x4c4337861d0a7d 0x2f662b68bd90ba2) (w 0xacc5edc70d0f21 0x12bc25386f497bb 0x2ee612d8bb897bf 0x2f8625784a70e7d)) (q (w 0x2d944ae8bab0839 0xd74546873b0e62 0xe6c3d2872d0b96 0x19fc2ae8bdf17c2) (w 0xd7625384af05fa 0x2a7c31c828f1455 0xcfc19e8b7717c2 0xcfc19e8b3a96cb)))) (q (q (q (w 0x12340658b5a97c7 0x143c5c78b6c97cb 0x1c14384877f0e6e 0x1e6c54f828f0566) (w 0x13fc5e481ad16ee 0x1b723cdc3390aba 0x7bc14789ab9356 0x2ddc0d3879b153e)) (q (w 0xce42ae8bc9035a 0x7bc50983168f37 0x1e6c100825b05c6 0x6b40d38b770e22) (w 0x80619c855d1792 0x6645c38ab50a25 0xfdc5df42e38326 0xb8c245835d144a))) (q (q (w 0x2cea388c55d0672 0x236c1fb83fd019e 0x2d8a3cdc97511c6 0xc7c512871b07ee) (w 0x1e6c245871106ba 0x157419c82e312ea 0x24d400d8b6e85c7 0x1c463ec866886bb)) (q (w 0x13723cdc5bb0cd1 0x2712471c31f1322 0x2f14299499185d6 0x284e2a884ff0396) (w 0x1a5a512c55f1545 0x2a8e31f8657090a 0x237c17181cb0401 0x80607782fd0672))))) (q (q (q (q (w 0x28dc51187af0a19 0xc7a171c71b0e3a 0x13843bb87211686 0x24d2286c68104e2) (w 0x2cee2cb859b0cde 0x250e084894309c1 0x24b400d80170ef5 0x14fc12881d88ef7)) (q (w 0x1adc5614b438a8a 0x2d8e19886249587 0xe225b7c5990661 0xe225c3c3910066) (w 0x72c5db4b8f868e 0x2f9e51b8a18977f 0x24da5f4c0cb0d0d 0x9542f24beb8d02))) (q (q (w 0x2d9e5b3899c97db 0x2b22584c2d51611 0x13342364bef930a 0x189c319810517e3) (w 0x2fd604a80aa97e7 0x2fde2ec830b0ce1 0xc244ce85ff0ce1 0x21345fb8bd71466)) (q (w 0x23fc481863f01d6 0x2fce5f9862710e2 0xc8416a89691205 0x1a0450282e3090a) (w 0x5e45f9890104e2 0x23e4472855d08c6 0xa5c5dc8200940b 0x5e447e88c510de)))) (q (q (q (w 0x23942ae806b08c6 0x2814482867f11f2 0xbf418f42018bd6 0x240413882e31773) (w 0x2814482867f0402 0x23e447284630aba 0xc045e0420182f2 0x1e2c38d42e38962)) (q (w 0x2fc12c8ac2940b 0x10542ed839b0c12 0x16bc5da8211079a 0x26fc32d86430c82) (w 0x20c417e899105d6 0x12342458487120a 0x21c447f84851766 0x5e447e88c510de))) (q (q (w 0x25a423b8624817f 0x28cc5da8b6f0522 0x17642eb85d117ae 0x10bc30586090b5a) (w 0x23fc12c826f0fde 0x2b0e31f862710e2 0x28a417984a311c5 0x11dc5da48e38d3e)) (q (w 0xa444b48b670c4a 0x17445eb8a3316de 0x2b0c47185d90bae 0x21c447f86270c7e) (w 0x2ed42ed8bd69587 0xab432684970522 0x16b443888ff172e 0x1cc3c94bb385d6))))))) (q (q (q (q (q (q (w 0x1ec0e08bb301be 0x1ce2d7842f0302 0x237c5b281c917c5 0x20c45f284af00be) (w 0x10bc305860900e6 0x9bc12d82650fde 0x231443781dd04b2 0xbf44ba88f911fa)) (q (w 0x2b0c48280eb109a 0x5e41008903017e 0x2a1c5d28be080bf 0x2e3407784dd09c6) (w 0x1c7c35b877301ce 0x17c18f87190e36 0x2fc561890505fa 0x5e447e88c510de))) (q (q (w 0x17e22f89030402 0x1314039c0eb1099 0x125c5da85d71452 0x2fe31f8991137e) (w 0x25a45b384c30941 0x21345fb8a33147e 0x18fc5d880bf01d6 0x17c33f89af120a)) (q (w 0x240c43888ff099a 0xbd417c871280bf 0x1c84345831f0642 0x238c2dd85f50f6a) (w 0x167428284850426 0x131c4ce8b670cae 0x189c31f863308a6 0x23f4462886f052e)))) (q (q (q (w 0x23e42ad890302f2 0x17c480868104e2 0x28dc3d78b4e817f 0x1c5c38d871d12ba) (w 0x2fc48282fd063e 0x24042ad82710d02 0x23f4462886f00be 0x267202fc17911f2)) (q (w 0x1e442ce8721118e 0x13fc1388b4115f6 0x1e741ac40bf8396 0x1644f28a370a66) (w 0xc7c5db87170e36 0x16ec2df869f05e6 0x13fc1388627017e 0x281418f40598396))) (q (q (w 0x16448282fd167a 0x240447d82710d02 0x17c2a585830ae6 0x5e4100836b1206) (w 0x16647c88c510de 0x138202fc10508d9 0x8061fb837507aa 0xd663c189df087d)) (q (w 0x131e17c81cf0565 0x2302345cb77153d 0x1e76193832506ea 0x14fc29cc5390a81) (w 0x242463c6270cba 0xbe05580ad005e 0x2ae25f841309f1 0x57c0ae8253013d))))) (q (q (q (q (w 0x237e1d384bb04a7 0xda2471c73d0fa1 0xcbc3124ac387ce 0x2d962518450969f) (w 0x19a25d2c5a70ca5 0xf40e04bb38fae 0x2be61a78af897c7 0x109400b80110105)) (q (w 0x13458a40838862 0x289e1a78a26962b 0x24f25f2c59d0a1d 0x10345534bf39296) (w 0xd342974bf984ea 0x16f4334434d8b7e 0x24f45a2852e97f7 0x1c941a04b45869e))) (q (q (w 0x26cc29a47258d0a 0x16ac0dd851e97fb 0x1a5e19c86968b57 0x1d523a8c3390ea1) (w 0x4c42a0475582e6 0x29545d941318a7e 0x2ffe49e85bd1767 0x30060b684ad09c1)) (q (w 0x147a601c30b0ce5 0x140c28e4c058a06 0xce44674c078ad2 0x294652884dc919f) (w 0x18a42b485030261 0xd2c1ec83dc9813 0x14ba1ecc94b0b86 0x189c56a43dd9302)))) (q (q (q (w 0x303619c89d29817 0x111257cc06715f1 0x11844674c0f960e 0x304613a85fa919f) (w 0x304e22e83390881 0x305627f854d0a21 0xaca60bc42b09f1 0x189260cc195032e)) (q (w 0x3cc4624c1b8a06 0x307e0688444983b 0x3086065848d0881 0x16144688b611121) (w 0xdd420388d90ada 0xca419283270a96 0x2122611c78d0e6e 0xbbc08e8c2581fe))) (q (q (w 0x194c11782cb056e 0x120624084790cae 0x3fc4708c031091 0x2372601c3271482) (w 0x307440488c50902 0x309e2dd8c088903 0x13d2614c669119a 0x30b62348c2b830e)) (q (w 0x19fc246817309b9 0x2022617c4550956 0x271c1514c3181e6 0x30d62ec86749867) (w 0x30de33a825702c5 0x13da61cc94b1481 0x2545264c3b8862 0x293646b8867010e)))))) (q (q (q (q (q (w 0x235c4338c3517ad 0xd7c29f4c3d8c7e 0x18ac2e8866e987f 0x310e13d80a49883) (w 0x31160c68187023d 0x311e00d80110645 0x235c1df8c498832 0x13e41f281629897)) (q (w 0x313e06b82a2989b 0x20aa628c22d037d 0xc9c5b04c538232 0x10946244b618652) (w 0x2e3e5c38b8e9893 0x30f262ac63f13f1 0x235c4338bd70616 0x314c4244c3d8c7e))) (q (q (w 0x2d9c262801098a7 0x81c10582cb147e 0x235c4338121023e 0xc6a62bc63f0c4e) (w 0x35c16e84470d36 0x3074404469b864a 0x22a462dc2b718b3 0x238417e867f0d36)) (q (w 0x20ac62b848d02e6 0x3cc0de805898bb 0x20241568c5f9122 0xbac15b80e3056a) (w 0x1c42a7852e98c3 0x78405081d30366 0x40c0688a9911b6 0x1abc35386d90da6)))) (q (q (q (w 0x80c37886e9153e 0xb6c5b484b10cbe 0x292431c84dd09c6 0x1edc3b6831b063e) (w 0x1c3438089e512ba 0x1d4c3a589850e42 0x219419386ed087e 0x1c002800311aa)) (q (w 0xa2417e8329064a 0xc22a88c48007 0x1d2c4a58abc8007 0xc9c229843f118a) (w 0x38403c8111064a 0x5e40bd88090fd2 0x3184454800302ce 0xc94527400398ba))) (q (q (w 0x101c46c40058652 0x15fc2bc88c10f3a 0x1cdc3c08005119a 0x152c192843f0e9e) (w 0x2864ab8784800f 0x9c40d580050396 0x15cc46c88cd11a2 0x117446085830afe)) (q (w 0xae42a58891000e 0x16cc46640078c66 0x8445258a69133a 0xae408d8c031122) (w 0x3fc22888490946 0x1d2c3a7894b0f02 0x11ac21f88c51182 0x219c193800708a6))))) (q (q (q (q (w 0x189c194832511ae 0xadc45440078c7e 0x3164003c0070da7 0xe62e800311c2) (w 0x2fdc16a8baf0421 0x1c0442489490236 0x219c21f875301d6 0x18fc313832511ae)) (q (w 0x2356079805890cb 0x38c15682b518bd 0x117c43288a905d6 0x238446c80071012) (w 0x3174001867f0d02 0x1e46a88088007 0x219619486350f6d 0x1c044a482d50cae))) (q (q (w 0x34422287530e96 0x2356144832508be 0xc7c27085f10cd1 0x2954390876b0fae) (w 0x1154255875f1296 0x2af44624957957a 0x238439e8757175f 0xc9c32b86350c7e)) (q (w 0x2fda601c2890652 0x23643138c5f8c7e 0x318e33f868111c2 0xbf455e86fb0635) (w 0xcc42d880108df7 0x189434f85df0bc6 0x189c31f830b0ca6 0xcbc63186fb11c2)))) (q (q (q (w 0x121446b8327118a 0x1c5c4a58bae8663 0x1bee19382fd0632 0x1bec47086270d3d) (w 0x232c05282590496 0x135c3f48079149a 0x4cc091833102f6 0xb541658a4b026e)) (q (w 0x235440480e11806 0xc2428c611152 0xc8c46b886718ba 0xc2c57740038902) (w 0x4203cc6270c7e 0x30b427d84bf0782 0x1564466433188d2 0x236429188c106ee))) (q (q (w 0x2c0402b80310e62 0x4444328425077a 0x12fc32983f50022 0x11a4616833109f6) (w 0x22a41448c1d1012 0x60c24e82eb026a 0xc9c16581230242 0x316226bc32511ae)) (q (w 0x190c09181830662 0x235c24e865b0cae 0x11a462c433189ae 0x202423087c08a47) (w 0x22a415a82b71122 0x1fa433e81710d36 0x2304625841b11b2 0xbf419280ab09f2))))))))) (q (q (q (q (q (q (q (q (w 0x1a6e2428523097e 0x4434d818718b1 0x195c32a84990b3a 0x47c62b82d311c2) (w 0x135c198882b0242 0x120446b80031192 0x1bb446240038646 0xcc60bc83270cfe)) (q (w 0x22444668555017d 0x234434082b50b66 0x16ec2ee88d90422 0x2b543378c3d0616) (w 0x117c19888e1098a 0x195446b886702f2 0x2fc15b8808817f 0x26fc242849f0022))) (q (q (w 0x27e446482eb11ae 0x48430d861f05a2 0xc2f382d10246 0x13e2001c3230902) (w 0x1c043c240bf8836 0x195c1e4865485a3 0xcc60c28a068647 0x2d8a26bc58313b5)) (q (w 0x189c2d389db0ada 0x1a0432a88e111b2 0x2dba34dc8d70cfe 0x18cc33785190bba) (w 0x2384313899d0c4a 0xc9c4c686ed0946 0x5b40b98c528df7 0x2dc22a869b0df6)))) (q (q (q (w 0x2fa05ac485016a 0x5c442487e9097e 0x4b205fc16702d2 0xb7406b82a30d8a) (w 0x202415b88a90512 0x127441580bf01e6 0x44c24280b51192 0x128432b40b58cae)) (q (w 0xc8c07f88490232 0xc8c00d80b50a46 0xa8a05ac8d7118a 0x35c05fc7b70dee) (w 0x44e194828905ba 0x22a4096c2b71861 0x46461243238226 0xc8e46283231056))) (q (q (w 0x148e42480ff1189 0x2d605a86350645 0x277c191c485088d 0xa8c31a86ff0ca6) (w 0xb5419280d70226 0x44e15b88a90512 0xc9406b8a730545 0xbbc11781128d37)) (q (w 0xb2c08c882b056e 0x1b7c0f84113984a 0x2d408988c48597 0x44e22f8c20816b) (w 0x3162362c719130a 0xe2408003016a 0x25ea05ac55716c1 0xc7a240c8d710ce))))) (q (q (q (q (w 0xae444846fb84de 0x232e46b8c4890cf 0xb4e16982cf0ce5 0x30aa46ac4c10a45) (w 0x2b9c297497b890a 0xca419385bd12aa 0x29362b68632940f 0x15a45044a738c52)) (q (w 0x14bc31a8a8495cf 0xca419389e50f6e 0xe00188dc950b 0xc94193845d1539) (w 0x2d8e0b6831e953b 0x281a542ca8511c1 0x63427a4a078aaa 0x232422d8b7a975f))) (q (q (w 0x14141038121093a 0x195424284790792 0x277c15082d50cae 0x1df43c1870110ca) (w 0x23340d58a690f0a 0x18cc2ba85691122 0xa243148329064a 0x17ac09688a911ba)) (q (w 0x300e0c184f48793 0x23041e48a4d11b1 0x2314001801312fa 0x29a461443c98c52) (w 0x22a444882fd0cfe 0x1dfc3eb82b70572 0x2af4236875714aa 0xc9419384cd0956)))) (q (q (q (w 0x293646088c50652 0x307646484691861 0x307a526c8c5149a 0x11ac6184c1f864a) (w 0x29364628a4d1843 0x233454e8aad14d1 0x15d42b488d91122 0xca4192854b0ada)) (q (w 0xdd4267843e9853 0x252c39c89df08a2 0x29a42ae877d0f06 0x30ae1948325064e) (w 0x1a041388b2706e9 0x174446c84070abe 0x30ac4668c090b76 0x230446482b91122))) (q (q (w 0xc94193846b08d2 0x22a46188b2788a6 0x231452688e118b6 0xaac28f43c98792) (w 0x185430b8655149b 0x212261ec5a70c66 0x3fc2518809185a 0x115c193845101e6)) (q (w 0x2d44338808985b 0x1d6c4c2878d183e 0x115c4648c2d0eae 0x58a60fc12d1152) (w 0x12fc0798809188a 0x48400b809b059e 0x11e424e8499023e 0x234400988d7183e)))))) (q (q (q (q (q (w 0x26e46288dd1192 0x47e3378bed0ce5 0x1c3450642cf8c4e 0x14dc307879108f3) (w 0xca419385bd140e 0xe4a29bc2fd0396 0x1d40c3839113fe 0xc46b842b1862)) (q (w 0x281e15c8c308723 0x236429b8bed9122 0x26c46085230722 0xf2446888c9183a) (w 0x27da1c8c003118a 0x14dc44849f788fa 0xe442c1858911b2 0xf24468809b1182))) (q (q (w 0x2ac16743918006 0x18cc0a88583183f 0x1304313863f1816 0x148c1c888e111ba) (w 0x232460e809b1182 0x26e1e488c50006 0x22440e5845514c9 0x238407988090572)) (q (w 0x54619386330c4e 0xb3c0ed836100a9 0x302c31f830b02aa 0x114452084a311c2) (w 0x202403a83c9064e 0xc462809b01e6 0x2d843c78a5508aa 0x152c2c185891122)))) (q (q (q (w 0x234446288dd02a2 0x2314612809b0792 0x12020aac8c51842 0x29c05682d3044a) (w 0x23643138093030a 0x212440488e10fd2 0x102420380570946 0x3fc0798a4107ea)) (q (w 0x29541ba8379127a 0x155c05a878f0e72 0x76e22d8325064e 0x27945a2863f11b9) (w 0x23040ed8bec844b 0x2344462800302aa 0x13d2001c09b0792 0x2c7432d409b96ca))) (q (q (w 0x76e144873c82ab 0xc6a169c2890545 0x1bdc150416b82d6 0x147c32981a310ca) (w 0xa244da85a705aa 0xe4600b88ca86c3 0x2f4a1e4c017188d 0x235c1c844098b4e)) (q (w 0x235c1e443918832 0x120605d81108793 0x1482291c4930905 0x15c08848cb8a06) (w 0x2d16619844491af 0x94a5b2c2fd0631 0x44402583e50146 0x126446e404b82ba))))) (q (q (q (q (w 0x132a129c4f30147 0x235426543e5830e 0x94c05184fb030e 0x28e62c83a1073a) (w 0x15b446080b511a1 0x115c46242538b06 0x2a165b98a8491ab 0x30925e9c2b918b1)) (q (w 0x12fc6124bed8976 0x30964628bed0792 0x63441582dd0d35 0x22a4144848518b2) (w 0x309427984f918b6 0x235454040a38146 0x70c4688ae9119a 0x26144f281ef016a))) (q (q (w 0x1cec39987310dce 0x1fa4139806906ee 0x106c1ef88d91182 0x124c1e483910826) (w 0xfd41928327090a 0x1faa34dc6330a96 0x234457485490c3a 0x27940f780b50386)) (q (w 0xddc39d87310dce 0x23043f4827300d2 0x106c1f183df11b2 0xc9c1e483910826) (w 0x10d2415c3f5064a 0x3cc2bf88090322 0x8bc30088c50a0a 0xe9c32086570ca6)))) (q (q (q (w 0x152c34d84f51056 0x1a6e46e80a30c66 0x16f405a89b30bed 0x23043f4855f04e6) (w 0xe44209841b11b2 0x194c241859d0792 0x2f12415c3f50006 0x157c13980b500d2)) (q (w 0x106c46c88c10fd2 0x124c1e483910826 0x238446881cb1056 0x185430c86270c52) (w 0x1a6e05188dd0d36 0x2314415cbed0791 0x1a6e051869b07c2 0x1faa46ac5850c65))) (q (q (w 0x23725e2c8dd0926 0x18cc2c08bc50c82 0x235634d889111aa 0xddc39889e51509) (w 0x22a4404828900ce 0xc9419382b50572 0x23442c088cd0a96 0x23043f486330aea)) (q (w 0x104c1f0841b11b2 0xfd446a83c90722 0x1a6e34d88910146 0x1e3c39c84570f39) (w 0xc9c1b585530a5e 0x23842de88c50652 0x235631488d10c4e 0x2a16241849311b9))))))) (q (q (q (q (q (q (w 0x235446084130792 0x185405183f50006 0xe421e4c69b0c32 0xc1e488d9150a) (w 0x1a6c30c86150146 0xc1f0882a8007 0x2192001c0a3118a 0xf041df8653055e)) (q (w 0x1cc437381ef11ba 0x1a413983770e76 0xc9c5e988910abe 0x107c46083f5064a) (w 0x109c3f4842511b2 0x2dc2001c0a30006 0x18a447088d10aa6 0x28e19483270c4e))) (q (q (w 0x13340018c1d1189 0xc54e88c88007 0x2342157c7370a96 0x16242b9889116c2) (w 0x152c3c682af1182 0x232415b8006855f 0x1445480078006 0x23345b087890efe)) (q (w 0x15cc2bf889111a2 0x2a721bbc54b0b12 0xe4605a878f0e72 0x152c003856911a2) (w 0xc46483771182 0x23042a58390800f 0xe4600188c906ee 0x22a41c88c2911a1)))) (q (q (q (w 0x23241bb88c1000e 0x189c11240078006 0x29043ce88e10e62 0x15d446888c508b6) (w 0x230420380071122 0x152c157875b06ee 0xc4648329064e 0x238429b88d0800f)) (q (w 0x11ac31986270c52 0x281c44880071862 0x4b459388a8844b 0x202447088d10c66) (w 0x3cc52080b50146 0x1e74398894b13ca 0x2304203845b0abe 0xc9c5038891044a))) (q (q (w 0x1e00380031192 0x2312051c2710bf5 0x27942994007800e 0x8963868710825b) (w 0x2342157c9770cd1 0x232431981510c52 0x236446285830006 0x5464628c21000e)) (q (w 0x1e243bf8a690da5 0xca40a888c104a6 0x15e446685851122 0x18cc192800711b2) (w 0xe460e58a6486ef 0x189c31488e111a2 0x2324193845b06ee 0x22440a888c10006))))) (q (q (q (q (w 0x23421bbc8c50572 0x290405a88e1164e 0x2304193894b13ca 0xc46488c502a2) (w 0xd8205ac37708a6 0x2dec24286530c3a 0x23742d380b50e96 0xadc4548c2b119a)) (q (w 0x236446281511182 0x114c00188c9000e 0x133c3ce40b586ee 0x1e3c49e8a810e72) (w 0x2344466874f0eb6 0x15b42bc8c2304a6 0xc46480b50a96 0x544460800711b2))) (q (q (w 0x219c1bb88c508a6 0xbac58840039862 0xc46240078c7e 0x2d620a86088007) (w 0x54630583e30c09 0x1812129c1a30a49 0x5cc18d43618bb6 0xf2603a811086ef)) (q (w 0x1472267c1c303dd 0x188429bc52118a2 0x1b4e21583928d37 0x2e92388c2f30631) (w 0x12145ce479d8c7e 0x12f45d647e98a1e 0x20ae11581be9013 0x219647984571205)))) (q (q (q (w 0xe245c383c5068d 0xbd40588a2e90cf 0x10da46ac2b3098e 0xd5455e49778496) (w 0x175413c8604940f 0xd1a542c65b1496 0x7841bc403b8076 0x2c9e391834f153b)) (q (w 0x2d861dd84710735 0x2dc62e8862b0a8d 0x6fa53fc67b14fd 0x14741148b7b807a) (w 0x194c30e8bad8a3e 0x22aa5e2c5a7136a 0x105c59548ab8cf6 0xd362a9834c9657))) (q (q (w 0x2f4e0bd816d0fc1 0x1a5250bc179142d 0x1ec25f6c0c501b2 0x206400880170036) (w 0x104c20f80168f63 0x8bc1638210983b 0x1dea610c6570ca6 0xa8a3bdc92d0022)) (q (w 0x40434847cb8f96 0xfc42f24c238de2 0xf3c1ad4c2584ae 0x2004079886e9853) (w 0x59c0884c2b856e 0x30c638b8318985b 0x1d063a087d30ccd 0x4ee056813b0151)))))) (q (q (q (q (q (w 0x6640ca834f0a65 0x311619c85129867 0x422623c1990326 0x2a4c506406580ca) (w 0x312e1388b4a9893 0x254a628ca551579 0x18ac34f4c538376 0xb642984c578ba2)) (q (w 0x28e651c85fa85b3 0xd9a5eac1d517a9 0x316e2a08c5987d2 0x231a05ac5d70169) (w 0x279c6234c5d8ba2 0x21ac43b887b0e46 0x6542c185790ada 0x119c4d649e78a96))) (q (q (w 0x318e38082a098c3 0x14124f1c2d513c5 0x2dd2632c3cb0462 0xc441504b758916) (w 0x1b9c3808c191696 0x155c61987910e1a 0x30ac4308193032e 0x101c51c8c4a8623)) (q (w 0x220c2dd82710abe 0xbcc4458c570ce2 0x21840ca8c1914ba 0x157c6254a399856) (w 0x2a0443b8b111106 0xa8416a8657090a 0x1c244e18985159a 0x64c0cb8a390e0a)))) (q (q (q (w 0x297251ccc2b10c2 0x18fc39e888b0e0a 0x6640cb81950c6a 0x21ca0cccc2b10c2) (w 0x18a43198a3908d2 0x3cc400831110f6 0xe2251cc8870332 0x2d1c199834907ea)) (q (w 0x21cc21f8a650956 0x208c32b849d090a 0xa9415080d705aa 0x270c4c287730fb2) (w 0xbf4382870b0e1a 0x18cc313888b14ba 0x65451c886b08d6 0x3cc4008193032e))) (q (q (w 0x221c61588610332 0x128c26e88729473 0x195c6058aef090a 0xbcc189888b1086) (w 0x306452e853b05aa 0x270c4a787730542 0x312c36f86dd0dca 0x152c4f3862d1106)) (q (w 0x65415c885d1472 0x3cc4008193032e 0x221c61588610332 0x28e624e86568dcb) (w 0xa8406b82d51046 0x21840c98197054a 0x189c57741939856 0x14ec44582f31086))))) (q (q (q (q (w 0x1bdc4a78a5d1492 0x21cc0c9c1990326 0x30ac430819508aa 0x6540c94197910e) (w 0x64e4438c2b10c2 0x1c142ae877f188d 0xbcc6048c1910ee 0xc4443d8c570ba2)) (q (w 0x279c4ed846b10d6 0x19fc340888b1106 0x64c43982b910ba 0x1b9444380f31002) (w 0x1c043c84193832e 0x65e4cc86de832b 0x13ea0ccc27715c5 0x18dc39e431187c2))) (q (q (w 0x20060bc83208dcb 0x3172411c9c70885 0xf8c2f448438ada 0xd122f4c6050c16) (w 0x1094305485d807a 0x12640aa44258b5a 0x474325862482ab 0x21ba430ca3b0bce)) (q (w 0xca428041938326 0xca6194870e8a03 0x2f6201dc3c30075 0x18a4098470f8c56) (w 0x21ae3148c1a8263 0x2f52437c58d16c1 0x155459e48738ae2 0x21ee2a68b7290ef)))) (q (q (q (w 0x2db2441c63f16cd 0x16342d248878aba 0x20e20c80828b4b 0x2f0a171c16d05c5) (w 0x15445e4488b8aa2 0x279e33d8bfe9333 0x255a1ecc4b507b1 0x15c454249578d02)) (q (w 0x150c30b854694cb 0x151e2a88b408a87 0x20a443c461110d 0x19fc17140838856) (w 0x2a162bc8bc485c7 0xf624f3c4ab13cd 0x5e428643d987f2 0x2fb45a6843e8a1b))) (q (q (w 0xde41fe83f700b6 0xe6a1fec19306ea 0x293a59ec4870916 0x31c05e4a4f89fe) (w 0x6c0cd40bd8326 0x2bb4516880c818f 0x196c632814a8337 0x2c45c48a2e945b)) (q (w 0xa941508237057e 0x1b9c3808a4903d6 0x64c0e582890e1a 0x7ac10b82a0846f) (w 0xa243738701046e 0x26ac0f542178396 0x72c2a88b8b0482 0x2c434842378a8e)))))))) (q (q (q (q (q (q (q (w 0xa94289802b1712 0xa2436f89c30efe 0x15440d584ff0006 0x8c15249ab8326) (w 0xc1448701042e 0xedc2f78b80842f 0x85c3c285130a22 0x1e644d581ed03d6)) (q (w 0x72c2a886f10d1e 0x6ac144823709fe 0x8de0c985470b1e 0x184a1dbc3b70dd5) (w 0x86411b83b70c76 0x1e1428985110bde 0x163c5e68003042e 0x15440f681eb0a8e))) (q (q (w 0x173210bc4ff0396 0x1e842c78a9f0b42 0x6c415242198326 0xce4521843e876f) (w 0x64c39245ef88ae 0x16bc13f860a8c27 0x1a3e4e382a684ff 0x195424282d50886)) (q (w 0x60c09146eb8ca6 0x7040a4814b001a 0x174c09841239672 0x190424b89be8293) (w 0x1e661c286028e4b 0x144a4b6c96d0e45 0x1cdc3c089ab964e 0x2a043a5874f13ca)))) (q (q (q (w 0x196a517c4ff08ae 0xf0c42e4a43878a 0x2cf259cc51f164f 0x64c540844517da) (w 0xa9416885129683 0x2a86550853085a3 0x13fc297c34f0a5d 0x2d2e48c8ba0968f)) (q (w 0xba62d782e90cb5 0x2d3624984991695 0x17641178c211669 0x16b45a584b91452) (w 0x20245a689690ca6 0x202631f88791232 0x396009800b01c9 0x64c34286ab01b5))) (q (q (w 0x12c425689048d57 0x2134255885a966b 0x177c33c4b35966a 0xc4618884f496c3) (w 0x3cc07c81010d55 0x8d411e85fa96cf 0x2dce3bf87c296db 0x40e15980470205)) (q (w 0x198a4d8c9b10cd1 0xd6a5c0c6370966 0x16cc3294b898e5e 0xec426e4b8b8fd6) (w 0x64c34e4ba189c2 0x2bd60c98af48d3b 0x1f3a5b5c19316d5 0x64c54d47cf8326))))) (q (q (q (q (w 0x1a160c986849537 0x1a22004c1930011 0x64c34a46898326 0x2a1e0c98a868d2b) (w 0x1bc2348c1930d21 0x64c37946f18326 0x2a7e0c98a9e8de7 0x80a374c1930dd1)) (q (w 0x64c5de42038326 0x26e60c989b8977b 0x1c4a20ec1930839 0x64c5bb47138326) (w 0x1a2e0c9868a96ef 0x1f2a46ac19311a9 0x64c5f647cb8326 0x64e0c98c229787))) (q (q (w 0x24520b5c30102d5 0x24925e2c5750b02 0x29ba5e4c5c30b8e 0x19fc2588ac502da) (w 0x1b6c0e94bcd8602 0x11434a4bd58d22 0x34c09380c1029e 0x116022814e8183)) (q (w 0x314069cbc3022e 0xf4c1cd86c30182 0x163c26e84e11742 0x1c7c3b987170d92) (w 0x49e34886f08183 0x225c5d0c2b9101d 0x6cc2b081ee97b3 0x6ac2b2850e97db)))) (q (q (q (w 0x7fc2e4823917da 0x2f660d28bd88473 0x80c11e80410471 0x45c36086d50e8a) (w 0x8e2022c58f008a 0x1e54352823d00de 0x1a443448a9f0dae 0x10145ec8045150e)) (q (w 0x163c25884030766 0xe6c36180d2808b 0x35c26f83d3008a 0x117422a84390876) (w 0x344014860d0b1e 0x19a44f486670c72 0x5b436480b10cfe 0x1dcc00183010962))) (q (q (w 0x1c6c38f877f146e 0x5b418d87170e32 0x282c5e683010cfe 0x19fc2588ac502da) (w 0x2a1c3d040458602 0x29041eb83510b96 0xc06040d3927a 0x18e45e680450636)) (q (w 0x19a40b689e90cce 0x11633f84b10602 0xc6a060c0d114dd 0xc0402287d90e42) (w 0xb62022c67f02da 0x80e27f85bd0a9a 0x1c411cc6850d45 0x6cc34886d680e3)))))) (q (q (q (q (q (w 0xf4e3138a288367 0x26c2202c4b50cd1 0x101c2fd4439880e 0x12942438b5a89bf) (w 0x1b0e25586688d4b 0x24a236ac4ff1819 0x24e23a2c6270c52 0x243a3cac9130d02)) (q (w 0x1e563ca867d0cfe 0x6c00880170f71 0x10843014bcd921a 0x1a541cd4bd98b5a) (w 0x2c402483cf17db 0x114426c802b067a 0x1d643b98443087e 0x1f443e987d7130a))) (q (q (w 0x125c3d84bff8956 0xbd420e4c0d893e 0x306e18d83211833 0xfde1fb834b06e9) (w 0x1282521c3c31485 0x308e32a865b0c82 0x2032615c1ab0549 0x52a597c81b165e)) (q (w 0x2a52619c231045e 0xa40d94a95833a 0x145a623c2a10546 0x2f0c1944c4b853e) (w 0xbba62ec34f06a2 0x1aaa632c2050416 0x129439f4c678162 0xb746274c698952)))) (q (q (q (w 0x31ae19a8bec989f 0x31b62ca859b0ca9 0x1474637c85d0a3d 0xe8e2cc85950746) (w 0xd9a638c1c30a81 0x6ac0f84c73809e 0x1504029853e98eb 0x1cfc396835a98ef)) (q (w 0x31e60e58a488e5b 0x1eca63dc2950c49 0x189c3384c7d94a6 0x87c11b4c7f926a) (w 0xa2463c82a10606 0x1b744f2894f1386 0x6ac36f877f0a22 0x144211bc55109fe))) (q (q (w 0x260449e40a18142 0x320619c8a2e9303 0xa82641c23703d5 0x6ac14481f10df2) (w 0x2e2634a8b88990b 0x321e2ca859b0ca5 0x1472644c4851262 0x180a5bdc51f16f6)) (q (w 0x4c44868c8b8862 0xa0c2cc85950b2e 0x32361068209050a 0x1aac244848f0e7d) (w 0x15b46464c8f950e 0x32361068209050a 0x32464ae8ac50565 0x1502649c46506cd))))) (q (q (q (q (w 0x165c314857503ea 0x10fa0facc8d0b32 0x87c2884c8d890a 0x3cc47f4c958436) (w 0x326615c8c979032 0x326e16b82db0de5 0x320a64ec9950631 0x320e2a881cb0356)) (q (w 0x327e0bc806b176d 0x289e47f84ab144d 0x293a650c6950e5d 0x8e40374ca38672) (w 0x128c49e88fe8473 0x32964a581f51246 0xe8c48c8c8111fd 0x248c47785571912))) (q (q (w 0xa14301842f03ea 0x82464c88a10506 0xa0e2ca820d0b2e 0x7ac0d582b71171) (w 0x96465281cb0dba 0x24642a581f51246 0x77414282830af2 0x189c337820d0412)) (q (w 0x1c5a1d1c5970b36 0x26744984c89994a 0x5e4644831705aa 0x322617982590b2a) (w 0x19bc64483a31031 0x165c2cd86270ce2 0x32260bc831e8747 0xa142f583a31605)))) (q (q (q (w 0xa0c106820903ba 0xe8c0fe88a08747 0x2e1415941fd8506 0x2e1638689e50747) (w 0x19c433784c10619 0x166c0fe890d0c4e 0x7f6107820d0b2e 0x22e403582b71031)) (q (w 0x248c12c8c831426 0x22840fe893503ea 0x2c0c1a785791232 0x83410482850bd6) (w 0xa160fa89230506 0x236a509cc630fb1 0x16403588b901a2 0x318e48c833902f2))) (q (q (w 0x2a02142c28511fd 0x24c4643848508ae 0x152c2978789130a 0x246427f858911de) (w 0x161449685bd0b02 0x7f449a8283050a 0x7d647f81f51246 0x16542cd82d51625)) (q (w 0xa0e37987a683fb 0x2ce31280b3065d 0x2c92142c557145d 0x29247fca590f0e) (w 0x1fd441d810f0282 0x5e40bd81731032 0x54c0ac868114d6 0xbcc1868453121a))))))) (q (q (q (q (q (q (w 0x19c431984a309ca 0x83c10686271452 0x165c0fa8605125a 0x194c2428c6d05aa) (w 0x24320acc59b0b2a 0x31e424e89230262 0xadc45088b905de 0x83c2cb82090572)) (q (w 0x253c64b85998b32 0x31b416a831b0e2e 0xbf42cd85950ca6 0x2c4e4988159126a) (w 0x22844a782711861 0x166616a82b90b32 0x5bc486849d1075 0x2c4c2cc881902f2))) (q (q (w 0x56449a82fd0cfa 0x166c4988c6d0ca6 0x165c0fa8605125a 0xbf463f41598b2a) (w 0x16662cb859b05e6 0x166c31384c10cdd 0x1c0c63c4b138b2e 0x161419c88a1149e)) (q (w 0x5642a5892d1606 0x116c25584d88e07 0x344538445b880e 0x26cc2974c3188c2) (w 0x143c55683749367 0x16842cf89b898ff 0x166c24e8652990f 0x287c5724c978b2a)))) (q (q (q (w 0x329639a837a9933 0x29aa653c34f1931 0x22e2654c17908c6 0x32a440c82b70e06) (w 0xb5424284e7121a 0x2cec251899d0ca6 0x18b449a867105e6 0x165c3038b030b36)) (q (w 0x15b449181f50b2a 0x56449685791232 0x32a64c182a08e07 0x29aa381c7031261) (w 0x2cec251817908be 0x165c316867105e6 0x121449a899d05aa 0x5642cd85950ca6))) (q (q (w 0x2c4e589830c9957 0x83c1068cab121a 0x56431689350ce2 0x32ae49885970b36) (w 0x2464656c1ab0541 0x270c63c89230ad2 0xc6438b8719129e 0x9c40fe8289195f)) (q (w 0xae415b88a11172 0xbcc3818cab1032 0x165c2cd89350ce2 0x318a381c1590c5a) (w 0x16542cd8653090a 0x118c5134c6388c6 0x181c1fa854b02f2 0x1ac0fa85950b2e))))) (q (q (q (q (w 0x22842b689231032 0x564581892d0b0a 0x26144674a278e06 0x121441d83210e32) (w 0x31b43298c9705aa 0x2efa655c5950b36 0x9bc0ba8bbf85fa 0x289c48684310fea)) (q (w 0x181c450892300d6 0x24b458185850ada 0x152c0fa85950b2e 0x1fd640c870302b2) (w 0x289e37f89df119d 0x325c48681790181 0x22e417782fd0512 0x1c0c1078209056a))) (q (q (w 0x82663682d51032 0x15cc658c8771245 0x27943b988ab11de 0x5e419087170e3e) (w 0x31b416a88190e06 0x166c2ca8653090a 0x824450827102b2 0x279465848ab8fea)) (q (w 0xc8447787170ae6 0x325c41d816f1956 0x206438188ab121a 0x9c40ac8c6d05aa) (w 0x22ae3fa82091142 0x31b64618aa509bd 0x325c41d816f177d 0x16f40358c6d121a)))) (q (q (q (w 0x15a42bf892311de 0x228413888ab1232 0x166c32984850412 0x1c0c0ac854b0b2a) (w 0xc62104c7f51032 0x82449847f593ae 0x22ae0d58ca88413 0x15e4491891918f2)) (q (w 0xbf415c88a10ada 0xa240ac81fd0e06 0x23be10482b71172 0x23bc4968271195d) (w 0x22e417e81fd0512 0x82415c82b71142 0xdea104c1590e06 0x136c1a7876f1446))) (q (q (w 0x24340bc846318c6 0x166c329848509ce 0x15b449185790a96 0x16542cb860707ea) (w 0x16144508b0303ea 0x24c42518159125a 0x7d60ac862d1676 0x32c19c846111b5)) (q (w 0x194c41d848502de 0x19fc4868931192e 0x16542cd806b03ea 0x16144508b030412) (w 0x56449685791232 0x7f414488aa83eb 0xadc45c859918f2 0x248c48c81f51032)))))) (q (q (q (q (q (w 0x16142b685791142 0x1a7a0fac159125a 0x24c448689351626 0x8342cb86810cfa) (w 0x8240ac862d041e 0x171c331415983ea 0xce453841f5895e 0x2a6c29941fd81a2)) (q (w 0x69c13281f08413 0x6b419f8512841b 0x12cc25a873e841f 0x170c2fd437b950e) (w 0x16563798b3e89cf 0x165e54f81c9150d 0x1a522ccc2710631 0x26e22cdc0e901e2))) (q (q (w 0x1ba436c462d87f6 0x1c0e1d885fc8dd3 0x74a40cc2f30635 0xbdc37846e98dd2) (w 0x2bfc4aa483b85fe 0x183429848a18b7a 0x22e62de8ae51157 0xa8246dc101150d)) (q (w 0x1c0418c8a4903be 0x1aba0efc7210e1a 0x1a42357c1030012 0x5ec37d48ef8392) (w 0x24364c28a608df7 0x17ea48cc1a70de1 0xc621edc3db07a2 0x328461441298252)))) (q (q (q (w 0x24b608086949247 0x24c619e8b9b087d 0x1bbe37787650921 0x2b41f5809306d1) (w 0x18ac5144765871a 0x2bfe1cc8490926b 0x10fa581cc2908a1 0x2c4e59e839b067a)) (q (w 0x151259dc59b1679 0x9c40f74b9b8386 0x9c1b78612977f 0x318e54d8aae86df) (w 0x19a2636c2dd054d 0x6bc1534c978a5a 0xc4c5624ca185b6 0x1ff462a881c8627))) (q (q (w 0x31564038811103e 0x32a62d3857b0c15 0x72c309802d03d9 0x2fb21b7c36f069e) (w 0x26e2655c33b0696 0x1eda657c355038e 0xf5c3964cb18582 0x32d634a8b3c9967)) (q (w 0x196c5cb859d0655 0x12242478bec8657 0x8c5cf4cb781aa 0x8c01481f0973f) (w 0x164c2c887b69973 0xf3c1eb85f29977 0x97612e8a9e997b 0x32fe0d282db054d))))) (q (q (q (w 0x199c1eb86370735 0x18dc3db43d78cd2 0xce419a8cab18ba 0x6943684cc1818a) (w 0x152661c1ab0512 0xafc33340938126 0xf3c27042bf8c72 0x140628087b6879f)) (q (w 0x2a7a662c18d18c1 0x97212fc26904be 0x127441a425d84ce 0x12744174267920e) (w 0x8e40f6426991ce 0x2a1c54f825d046a 0xe5457f4cc78006 0x2a6c66381ea95ff))) (w 0x18ec3db4cc78006 0xed4309463b953e 0x664c443088a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,13134550210372281212969),(3,9408979020804116619421),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(23,515044718053547161499015979150),(29,125359158239381),(34,572010483016966175),(37,549710667148427718203127570580),(44,8412530502476195242009),(47,123159866572825),(50,84628054184646193696636945),(56,178283314408939000453610389508),(57,10603905049),(60,1148557008301318303),(61,62871559003799854209179781),(65,72846414721437680799121545),(68,344405636788797412577180640848649682845841),(73,7305658338148032249991),(75,72845418376549429549342860),(77,846818997066093688840629444678),(80,267426484283635801780595769380),(81,111225898279995991730552873),(85,8302007724501753921695),(89,9224480046622554079381),(90,9408924972659309617328),(94,14942159953224739758086),(95,4501446939737518915604),(96,38687913894178391631069209),(99,8634058124478226407589),(105,31241013747733101957821689037925003572786220908548),(114,98966516703367),(129,767606847874518218509843103762),(137,1531277204183556121),(143,77078245480486929828659406),(145,310374907631947240924395466014091417723028),(147,262463237744553761983627837444),(148,96718788214902771012575253),(150,15237479035876762239014),(152,1071984270166999137),(157,62870636581021727692275848),(164,8892375605650315141217),(168,1085497268139319472),(170,9335065929974206136480),(172,235),(181,11806492737749431607321),(201,262469584900308688262932873220),(202,2941237),(203,1337598229742911508),(204,62870599741582824055120008),(205,900803498021822473),(217,247607956756593339174915981316),(218,10773348927599370608644),(223,810742502202318980),(224,1026915284316102788),(233,10847144907794660253702),(236,95668787273862),(237,229256362475573),(239,130870942619022643610140713),(250,115457138711704185628008527),(254,15385039469419541471257),(256,58492684761830381863098606585945554976),(257,316951037621258201802096492582),(260,3991977687542609296293890848450006720660520964),(262,10920940921525658525704),(263,13134550210374361489413),(267,886454532439467931273647169572),(268,980486596373007170792585642030),(274,11474451344426015637566),(283,10957937993567776972841),(284,178283313818643190094904737796),(285,170427658133519),(287,8191070527389791625358),(290,128452426897000134244352014),(297,1062977070777794597),(302,14610298719827592028177),(303,14610330271413866733609),(307,9335079443514820132892),(308,9335047906772287815708),(319,9335137996364538290321),(321,1652879341253935148),(322,31133566511758589951508521),(330,102266662445202),(343,2596462899286431431994423353262112),(351,14093889002891697954875),(354,126035017979635242799349786),(357,15348159470078624301064),(359,9408965509455546138830),(360,257522057164172478927826354196),(361,169328817643540),(364,2596462899286689726949350430982182),(369,572017632325533727),(372,1139543211641315501),(376,1135011022027194523),(391,9371945884229978808462),(392,1013430876934627488),(393,115457138711688789646270497),(398,2596388618048038926261396158414880),(401,186931808337940),(404,224307217989731),(405,7221164283057729943153543209590852),(406,896305396087570564),(407,14631461010),(408,7969898750789071044753),(416,11953940561512800755716),(418,112163609419908),(419,125358017388676),(422,13208377720165357969481),(428,196269000294468),(429,12027736546106405347334),(430,1144034165945630846),(432,8892393620597305114799),(435,113263121064070),(436,126457663250566),(439,3300651863963010237463783144844848659146358790),(443,11806492721256891645981),(445,2576128491667288936085704660795396),(456,38387195238941208670158889),(461,15053020595190753755202),(463,923326993851793540),(465,108210298305266001851695142),(466,932334193106534532),(468,986377388634980484),(469,119860593524899),(475,11363649242107861958661),(484,7969898751338826858631),(487,871548476862227118711013695520),(489,140204713033950),(491,67798375982450341819159346552366448702),(492,124826276857160326758129737),(493,111225898279992692591681584),(494,12654961887705280823366),(498,76775091584784699388862617),(507,812120101421584155593287475268),(510,31060567259791251540058258034441628011458411700245),(514,115457138711697587484352574),(516,1139543212245352635),(526,1819512527466668073),(530,9335137996365679403184),(539,1144046262788145326),(540,21270224078386015904499766872292966448),(557,871548477969117336475181703241),(572,238052790648870),(576,972865490711019541),(611,170431214927919),(615,10921224649951651635208),(619,140203907547337),(623,911162558709727164257830248496),(627,911162559226249509119439003696),(640,15238830126210602532914),(642,1080994217999302828),(646,2292169806060729626904583720869896),(657,76473782476094126723580058),(663,108202919607636519910301769),(667,70126147164355531113824388),(668,74357719601440902302195838),(669,170427859386399),(670,70730462401132714161070237),(673,1071984270166769830),(675,1612349146651205673),(699,69823140833611887920095368),(714,2292174757820739162940200808988716),(715,2150098843603384418182525842767876),(716,11806492730052984668201),(717,1842020080779730948),(721,1639371844329504812),(722,32946918338680239438708780),(725,8892375604550803300525),(730,38689205319405180285091869),(731,1135039063399170220),(732,1144045712428294318),(741,13503521126143398363182),(742,13503584177088541343790),(743,13503584176538181550126),(754,1080995317645164718),(755,12081062043),(756,76775681939149551442460846),(759,31435797966662247714988040),(777,247610980104290664207699984388),(790,18777495616067495222851165422361100332),(797,1022658160017017101776014655532),(798,1783494729926393914),(803,1148555905367113890),(805,1144052860663316666),(826,140203706269886),(827,126454441230423),(834,1751936540138848260),(835,229254349127700),(836,1769950938648330244),(837,32038969451239472898449412),(838,11879637126),(839,1535760461839237140),(840,1823994134176776196),(841,3318039),(842,1842008532686258180),(843,1878056576125435977),(844,16107044889),(845,70126147096801536703266948),(846,63473233261632646693503998543599878188),(847,1148557009711120574),(848,8560320698774472663204),(850,38689205305894383684681748),(851,3318025),(852,3350793),(853,163423802254450952530827460612),(854,3318037),(855,51509329287318229499362734643490111492),(856,4722938467513333497888),(859,3449113),(860,2292130184724220264900957787332628),(861,3514649),(862,3547417),(865,115457138711697588155506750),(866,1445708811263516697),(867,3514653),(868,3383583),(871,3318049),(872,3456788386828941772213592664506104151971774468),(873,72846340934460285912645768),(874,31435871794171488485277716),(880,84628054328761381772492805),(881,135255501119641),(882,1878070870179274802),(883,3547433),(884,262474118076930293647676858374),(885,76473782525560044204097556),(886,316951037030912844700194488352),(887,262472305979671133941301526556),(888,1819512527466643500),(889,1842030525603495980),(890,14942340130748496445506),(892,2531625),(893,11806492721256891490321),(896,3547445),(897,911162558709718157058307104816),(899,3137847),(902,3547447),(903,1148550411634589793),(904,1441256892709437488),(905,32038784983802034472189980),(906,756685010740740136),(912,3547457),(913,13208332683068834390054),(914,139102919237789),(915,2150183033198643116711202311913476),(918,2150187984958800258232302042628102),(922,3023177),(923,3481929),(924,3514697),(926,229256362475570),(927,14610298737421724516418),(928,38690312250155892734410802),(929,1837537925454839866),(930,16576921702),(931,1026900988382969956),(934,2596428236965737314754543621636116),(936,32644834507276465109278756),(938,4722803379867625103389),(940,3449175),(942,1589841041367203872),(946,38552277347015212295478140490153599112),(948,900800198816596040),(953,3514721),(954,138548264091780),(956,1143994578694602878),(957,1080983771162443888),(959,3416421),(960,3481957),(963,2941225),(965,3449191),(966,3481959),(969,80273342496854),(970,139654084690049),(972,72846562344937563495145669),(973,14094388903002306756670),(974,1148557009375502556),(977,1035908187637710950),(983,3481969),(984,981897982155882520),(987,227057339220018),(988,1008886589873487968),(989,810728206269186100),(990,657604719426961424),(991,4685909891719534911517),(992,316946806196354540473571155985),(993,881506399244266231986032812052),(994,107598382910851808959569961),(995,126034354072493372836585513),(996,138548934582325),(997,51177427936563469212387987540404125700),(998,3137877),(999,51177427936563469212387987541813526534),(1009,9408893443614701092999),(1012,881489781753121847771413585988),(1013,9335178533160573698252),(1018,1724949030188318768),(1024,11806492721256757329945),(1028,77078356160951921707589732),(1029,72846082639502610793832584),(1036,1441256892709437472),(1041,169880721227796),(1045,810740302977540228),(1046,8486403092793753395252),(1053,1819524075560099884),(1057,140203907670242),(1070,112163609419941),(1072,5152356035464600899817050412916891),(1074,16913072217),(1075,71637415128356456089854150),(1076,9408979023552425967774),(1077,1126026915805282482),(1079,15053034108739421585474),(1081,9076883578782177681577),(1083,13208440776058035019817),(1085,13208440776058035019846),(1088,8855473082259450224692),(1089,140204712763580),(1091,12101519019901194674201),(1093,316951037510577737359839182889),(1097,1144039663100477509),(1104,945894393560867997995703517246),(1109,13208422760010325221414),(1116,7748766872353378643851472991404070),(1121,12987016787981905764377),(1123,1148548762434330850),(1125,1044962122512498852),(1127,12544240884267293581337),(1129,812122821762973238486863740936),(1130,51509735027119074365772026651791638532),(1131,972865490711117833),(1133,1787976885251227652),(1135,68010157747890537750462598),(1137,210564664803378),(1143,14942159959822749024260),(1151,272378244514577812723161440294),(1158,1878054376833458205),(1164,122105418945716624359235621),(1169,252564251418715710793019604996),(1174,1842020080779673604),(1176,107606942200102012205072461),(1178,1148557009174192350),(1182,12618036870511575359561),(1183,12618036870511172706383),(1184,89767464909768833163198496),(1185,2596388618048038926244901134958600),(1186,107901352276055761768742960),(1187,108313439240333),(1188,169328817643545),(1189,3383639),(1190,2810185),(1191,3383607),(1192,1144006670839177256),(1193,9335097462319832473764),(1194,14093884496544566927422),(1195,38387564173822131964461088),(1196,140204713017564),(1197,1531274456679915540),(1198,3383679),(1199,1062970470419120180),(1200,1067452075250319412),(1201,13208364209916567396422),(1202,119307280056392),(1203,119303454654488),(1204,140204712886460),(1205,98966314582056),(1206,12581143384562709635110),(1207,4685909894469454970900),(1208,28413151358217948825681940),(1209,2892087),(1210,38690312137562053356797984),(1211,1144046262788145329),(1212,1148557007965823149),(1213,8302034751044501839965),(1214,15503917257),(1215,1008925070632681544),(1216,13245226169017700114505),(1217,2548021),(1218,3416405),(1219,2892117),(1220,1049422282772512792),(1221,2892119),(1222,316941969976585270539126882336),(1223,3137845),(1224,1139543210634682525),(1225,97021019827457707723063328),(1226,2629941),(1227,1391646373744869408),(1228,3800484180132679155720),(1229,10268082216),(1230,140204713017532),(1231,1720445434923532382),(1232,7748434239113395339411),(1233,4722938473011025854496),(1234,7010478906672380321934),(1235,85772174950428),(1236,977380085454143540),(1237,3992318007127934411533373064717028596948434985),(1238,8892344074404938457248),(1239,16576921686),(1240,2596462900193605457090606491222064),(1241,111527465611576750140743753),(1242,1139543212245614780),(1243,31435318265738591692029960),(1244,262470492037476332793191841836),(1245,139104999931965),(1246,15975348768584749056008),(1247,1139548159443640477),(1248,6198831174628346757150),(1249,3416373),(1250,1139543210634739869),(1251,2793781),(1252,1535756613347213332),(1253,3246933230887956152340),(1254,396354154161012756),(1255,119307279974472),(1256,2924885),(1257,31435797993684394429415444),(1258,103065648925529754084966432),(1259,3137857),(1260,316946805937974011655142768660),(1261,17114661080),(1262,8560262111292285526040),(1263,3514709),(1264,725165861937872926),(1265,139102985756733),(1266,3383655),(1267,38387564200849228427763774),(1268,14093889002891899527230),(1269,9335137999664684245200),(1270,9335065933273479381197),(1271,139104999669853),(1272,16912728151),(1273,9335065929974407233693),(1274,9408852906269245431961),(1275,1013430327178428571),(1276,1139548159779184797),(1277,8191340745017036873870),(1278,1144046262788087982),(1279,70730462455180858096132256),(1280,9335065932719427125272),(1281,8892393620597372199081),(1282,2941249),(1283,12618144960201368461391),(1284,15571149016),(1285,38687913894178391631101984),(1286,170432825540646),(1287,2793769),(1288,34155880916661281571020838),(1289,1724911646188912676),(1290,76775054583194764663054478),(1291,86871619936289),(1292,10921215642752396894246),(1293,1400671167065022534),(1294,3137893),(1295,1724930340235698246),(1296,11806492737751914774559),(1297,3449161),(1298,1080989261941514281),(1299,11400542751697301381145),(1300,1148557009711120606),(1301,38690312250153691563573286),(1302,626470203840285489743847989396),(1303,257522661737870855768969347113),(1304,623994323983129723818510745796),(1305,9335106447525834768546),(1306,1860038329056813126),(1307,3449129),(1308,1139548159779242141),(1309,1108009767241474203),(1310,169328817643556),(1311,631423777607526361175199858847),(1312,12618144956902229598278),(1313,139101979844796),(1314,9335097462319832735940),(1315,9335097462319832735908),(1316,170428463489062),(1317,9335106447525364908189),(1318,8707908163813707849909),(1319,107598235332395619655786537),(1320,2596462902913208890840510437507104),(1321,129662016957052695708631120),(1322,3514711),(1323,2810167),(1324,89464348029142593159110694),(1325,89464680070535919931039782),(1326,170432825565222),(1327,1531274456746860573),(1328,1531277205525930013),(1329,1040430481714503832),(1330,5132046388158065644493244875423901),(1331,124523528839379409598750790),(1332,107598124629397786098835497),(1333,316941969976585270537449078816),(1334,103670111835338168452448336),(1335,38687913894178391631069204),(1336,229254080528404),(1337,16175128792),(1338,11806492700914517016593),(1339,1134995627454963740),(1340,2695465),(1341,2596462902913799258717260348112944),(1342,15975276702193544232968),(1343,871548175221081539510446325777),(1344,1531279404817907785),(1345,98966515687445),(1346,9335137994716076212392),(1347,1787965337157812228),(1348,1873567817757229088),(1349,1085498367919587409),(1350,812119194395110487953636663321),(1351,8191210155471317229725),(1352,1026930678283411508),(1353,2548009),(1354,8634116660276118233255),(1355,812122821504678280811744927752),(1356,169328347742233),(1357,2150190453584585897409895756611588),(1358,6652887868124980829597840940785701),(1359,1783483730447679532),(1360,108210298332288151586324518),(1361,15385733114479583625284),(1362,3023201),(1363,21269940112270350741253668589885849632),(1364,99136086627472196929921094),(1365,75566055071195379098968221),(1366,2924873),(1367,10920981453922841731110),(1368,129661131472797063147208772),(1369,900805692213108757),(1370,2924841),(1371,97021019899522999416127536),(1372,1387137825643986969),(1373,12138353934861957496840),(1374,1540300898059345990),(1375,180875568906260),(1376,1878051628054511636),(1377,126458804101254),(1378,14093889002891697963059),(1379,2793753),(1380,1531277205526126660),(1381,2810165),(1382,3481897),(1383,2064409),(1384,170980232855572),(1385,2064536),(1386,1148557009710989502),(1387,38689020824928551438647316),(1388,98966247776308),(1389,135255501316297),(1390,8523404687681248616600),(1391,89464679944432381115809817),(1392,7748766872050519959116362566647870),(1393,62870636662092569238446216),(1394,115457138711704186299146334),(1395,15504023768),(1396,127008962560166),(1397,1531279404549349396),(1398,900799093062967305),(1399,9408965512753745215647),(1400,102767107193236857987432468),(1401,111229993524735999197642800),(1402,314470321470415540720478142508),(1403,103669226351078687398985736),(1404,21270224078383899693974583369707757585),(1405,2596428236965737314760591606677542),(1406,124524082295756912652320816),(1407,1567305453124837404),(1408,9335065929974206242976),(1409,6937391252185562137352696920342534),(1410,2924825),(1411,12581165904211053658180),(1412,139104999022653),(1413,15237906878391454023718),(1414,7969930299079226622021),(1415,9076843046387409870919),(1416,1139548160853319868),(1417,8276064949556856490546620172714050),(1418,9076843046387410083975),(1419,855771900802089055),(1420,1148553160883462334),(1421,812122821762932697843544236040),(1422,8744770121815262077088),(1423,812120101089506725772176728081),(1424,186931808501780),(1425,10921224649951651635236),(1426,13208364209916567396390),(1427,121509458256037),(1428,131951059410985),(1429,71939277553794800009076881),(1430,1135039057156775977),(1431,8855337958878606925848),(1432,1013430876934242399),(1433,12618036868861905264713),(1434,139648580722783),(1435,138553767559237),(1436,71335183677961896854094021),(1437,262472608211112526799041667076),(1438,15053020599040051101762),(1439,123314603042287727034376258),(1440,462801633332184017381191570540257448730630),(1441,74357498236005667501834374),(1442,3246933234736448290836),(1443,108202919607636520111628361),(1444,13577380161132121882672),(1445,1026940575633997924),(1446,9335079445721964462180),(1447,9224480046622554079378),(1448,1531277205727543364),(1449,106390195064580722116984864),(1450,139100838273117),(1451,140204712624237),(1452,194069977038868),(1453,38689205319407381657157652),(1454,139102986404027),(1455,887303695062114436),(1456,77078245480481981489201327),(1457,11806492721256891547679),(1458,1441222258026053680),(1459,3210030734990049976324),(1460,14094708658575849693231),(1461,285878490699169171144001309254731027036100297882976300),(1462,111225898279992691584786471),(1463,15436906723),(1464,9408924972660920205478),(1465,1032535084037082625523725967380),(1466,106390195001530327132381216),(1467,218257487503364),(1468,14093889002893576904751),(1469,71335183677961894102401192),(1470,1747458235386396716),(1471,170432825614374),(1472,14093889002892771942487),(1473,1603340298196131876),(1474,130881457452319483045068838),(1475,8560262142083443769477),(1476,252563344724350999821138575364),(1477,9335178533160036696237),(1478,10330573020586693566469),(1479,70126110225837986101665990),(1480,13134568226422474448964),(1481,12396716470724299653136),(1482,13134550210374026240036),(1483,9335043396581295685780),(1484,1720445434923409502),(1485,9076843046387410583591),(1486,139104999932013),(1487,10920940888539839766533),(1488,11342102552),(1489,89464348029139843910148101),(1490,1139548160853319900),(1491,115457138711704185225207870),(1492,1603340298196131908),(1493,14093889002892771704891),(1494,71335183677961894706446504),(1495,8302034753247350333593),(1496,1148557009375109293),(1497,12655042965143426940990),(1498,119860593524822),(1499,316944084415979791197355114504),(1500,1441222258025955360),(1501,1720445434923302971),(1502,519972726879255022191171031727895971479596),(1503,10920981455571303841800),(1504,38690312196110496035110944),(1505,1842008535035191302),(1506,128104446869604),(1507,13171443665532405186568),(1508,1080990362929848399),(1509,10920940922624901677064),(1510,1008926177124515936),(1511,14094388903002306986078),(1512,42041825436218292447837640288003129506),(1513,86871083065377),(1514,252559716987521837668862312452),(1515,626473226634512921529914081442),(1516,9335137999664684048585),(1517,2941239),(1518,197366498344998),(1519,122408425186410819356295234),(1520,119688342092277903713206338),(1521,1026929028479910053),(1522,13135149190774271000644),(1523,15532901661179784798246),(1524,1878051628054192153),(1525,138554572284001),(1526,262470492037476332790507159556),(1527,1878054376833654852),(1528,119310434631777),(1529,15237474528978331689033),(1530,62870636662092569238446220),(1531,9408965512754818834591),(1532,2596428236361126799469441966145553),(1533,115457138711699237825658942),(1534,13614192579538177277990),(1535,521333856346938778160903031958348875096130),(1536,106390194929467785225043999),(1537,8302034753247350349981),(1538,1062977070912282788),(1539,129757876101316),(1540,130857387728993),(1541,140204712902846),(1542,9335047910074916995096),(1543,32644834507279763644121108),(1544,111225898279995991730552849),(1545,12544240887017348079636),(1546,13134590746619634556964),(1547,8892344075504450085024),(1548,1819512527802212393),(1549,122113314273803751204921376),(1550,8634089656273023344775),(1551,42374213562325846760059961035703189663),(1552,76473782516625421978943650),(1553,9335115473968086614172),(1554,131957436235919),(1555,127008961847393),(1556,12027736547755672788998),(1557,11363649242107862130708),(1558,972861642084778017),(1559,1585336894333050909),(1560,1878041181351747609),(1561,8744747577974843482260),(1562,1148550411030347951),(1563,9408839381174497575071),(1564,15237582615368985927750),(1565,8892344075504718184593),(1566,9335137996365947928757),(1567,74357719601440902302261449),(1568,1148555360108077278),(1569,72844237712862870622011528),(1570,13134550210374361751588),(1571,51177306242105847302383458256748167174),(1572,163285999960102),(1573,881445952805698018997334089749),(1574,68010268680582949835636895),(1575,169328347856925),(1576,1932114065640579142),(1577,9335097462319832539309),(1578,5608377704740800397336),(1579,1148557009375518910),(1580,131405062922374),(1581,609136625549358429276619456646),(1582,247617931981173787687251255317),(1583,9408979023553700946079),(1584,8892344074403931488409),(1585,3300664114626740771555920539435111211285495812),(1586,103915929854108),(1587,19949194611139032291262468),(1588,119687567288493311217205314),(1589,2150158270770895451292580360273924),(1590,1387137824704405524),(1591,71335183677961895713243333),(1592,9076870068535266394151),(1593,113263121064073),(1594,89464348029142593159110664),(1595,9076870068535266394247),(1596,1396172513494868009),(1597,75566940541927565508903058),(1598,111528129662833258088038480),(1599,2190757759251544668352068463411268),(1600,31435871794173688448360489),(1601,4685936921012739637289),(1602,31435797822528365793714184),(1603,2292182188181463838263381710028846),(1604,11806492721256891547673),(1605,8892402629997261234321),(1606,186931808501828),(1607,17614157401381870244437316511660556292),(1608,124833028433066739810943014),(1609,1013429226996031622),(1610,13134550210374361653293),(1611,945824880326195115322178519079),(1612,2596462902913799227184365301325894),(1613,1842030525804879918),(1614,1391682657762902064),(1615,2596405950114729802901514191421465),(1616,1387164214124453908),(1617,107598235332395619991330857),(1618,913631184310907908314039132185),(1619,2596462902913799227184365301325897),(1620,9335137994715271078064),(1621,17614096576439003086086872860815671302),(1622,11363649245956354228265),(1623,144296839210555928168030771995941166981159),(1624,1860040526267899954),(1625,2251609940124593074095894045409286),(1626,262472608211071987802104184836),(1627,262471398731795987425350795270),(1628,10920940892388331790341),(1629,27716837426),(1630,111225898279994892218916935),(1631,1387137825308483604),(1632,4605276764553005210012924943816417639674322950),(1633,421971238626495623837709520239032994414596),(1634,8892344074403931463833),(1635,27038962371691806019827908198121344988148683292676),(1636,6896266879848449680114073011798020)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566788,get4 s2566788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ce23982c10e85 0x1eda3a1c4bb06b9 0xc62161c2b30586 0x2c0474ccb8562) (w 0x125c24f877a999b 0x20e2667c83d145a 0x32aa668c90b093a 0x19e2655c33506a2)) (q (w 0x305a669c16307e2 0x19041ae4cd588ce 0x331624e8cc499af 0x7b266cc1871041) (w 0x1c0a66dc0470082 0x1c42381c6ef0776 0xd4415471185aa 0xf6c2388702806b))) (q (q (w 0xa6614c87b687b7 0xa9a238c05703dd 0x14d2170c1a505c2 0x19860e58c790cc2) (w 0x1c0e1a8805b06f1 0x1402415c1cb0a69 0x1472280c65f0b7a 0x30c65b4cdd8c3a)) (q (w 0x18ac2ef8a28996f 0x33862b3851c99bf 0x1a54016802703d9 0x16cc0df4ce381f2) (w 0x33862818ce0837f 0x27fa108c1590421 0x56452549ff82b2 0x28c60ac8a309497)))) (q (q (q (w 0x28ca29ec1590a79 0x56451f4a3382b2 0x460ac8010947f 0x6a00bc159002d) (w 0x5643f1401b82b2 0x2f460ac8bd08fc7 0x20a5ebc15917ad 0x564610408382b2)) (q (w 0x29960ac8a649843 0x31a60ec1591839 0x56454a40c782b2 0x78c5bf825c82b3) (w 0x9760018a870472 0xaca161c28f0585 0x14cc2e686110482 0x36a120c1cb1056))) (q (q (w 0x32c206dc0f9173e 0x8740da45cd851e 0x87600887ba836b 0x1bc23ddc2710bf9) (w 0x107c2824a9585f2 0x25e427986530856 0x6c3ba49798c7e 0x104c60e801116ff)) (q (w 0x1a4448c441f883e 0x6c00b87a2973f 0x61c66a47a38022 0x307642d88f51272) (w 0xf461ea83d106e9 0x87600d80170439 0x1c521eac7af0be9 0x28fa658c0110036))))) (q (q (q (q (w 0xc2c61a4cd597ee 0x13fc2884c359466 0x339e185821099cb 0x33a63ff80d1108d) (w 0x2dfa465c56b1195 0xc625bfc011002e 0x8561508c47042a 0x311e16b82db0de1)) (q (w 0x33ae40880d11161 0x177461084990f61 0x18ac5148ad50bbe 0x1492676c63f1006) (w 0x13e2677c57d0b4e 0xc2c61b4cf1885a 0x206c06888ba986f 0x1ff406b880699e7))) (q (q (w 0x3444094a839506 0xd7c2bb4cf59166 0xc2c5b04577882e 0x9d40364b618c56) (w 0x278466c883299ef 0x84404687b093c3 0x52c0a3811b023a 0x2d842ee8a4b181a)) (q (w 0x1f7a046c8030c7e 0x1f8208dc17f030a 0x46e08d88210316 0x25a20a3c9c1104d) (w 0x292c4b449c1986a 0x37407087b896c3 0x9e413e821081bb 0x182c1258a3284fb)))) (q (q (q (w 0x16b42108bd90caa 0x6c00b801c8843 0x9dc525401d8022 0x108c04580af0296) (w 0x108e114865a815f 0x18223dcca330cad 0x332261ac42b0b0e 0x6bc1504cd9805a)) (q (w 0x102c6084cf985b6 0x127461b8b608817 0x102c0be4c118982 0x32c600b8cb08817) (w 0xb6c0d94cfb9602 0xcfc5f641b3805a 0x33fe321821099fb 0xf22680c23d03a5))) (q (q (w 0xcec63543c988ce 0x340e19486e498d7 0x1dfc4c284ff1261 0x2b9431b86ee9a0b) (w 0x12fc10e4d0786aa 0x106427b4d098976 0x2de65bc83189a17 0x49a686c5c50be9)) (q (w 0x1142687c0c501b2 0x169c66e4af795ee 0x344e5d2857d1a23 0x204a68ac0ed1029) (w 0x345e40e881b1a26 0x34065248d010cd1 0xce463586951a05 0x12ec3d84d038676)))))) (q (q (q (q (q (w 0x346e27f86e49a33 0xed401685090c25 0x1512284c445054a 0x34762ba8c5b98b6) (w 0x207a68fcaa50bf5 0x1ffa690c8410196 0x1bba691c8210196 0x12345ac4d25876a)) (q (w 0x31ac2224b59985e 0x22cc4b68af09a4f 0x34ae0db89529a53 0x13ea696c5d50a81) (w 0xcf43774d2f8862 0x342e25f8d0a9a63 0x1fac32983c109ed 0x2752699c63f0982))) (q (q (w 0xf5a4eaca81080e 0x1a544c2877f1262 0x199c06a876d0c1a 0x25d42558bff0dda) (w 0x123417e8b59185e 0x15f428f493182e6 0x16cc1084d358b4e 0x34e607c8c6a9a6f)) (q (w 0x34ee49f892d0735 0x31a269ec02916cd 0x5cc4ea4d3f950e 0x28d43be49d5891a) (w 0x1674167850f0946 0x28d63f58653073a 0xf0427d83e509e5 0x1fac329839d0742)))) (q (q (q (w 0xdd42528d3887cb 0x4041a7893d127e 0x350e39087b49a83 0xd3c2898aad1551) (w 0x8c6474aad89fe 0x11441bc8a8107a2 0x1e0c4a5873913be 0x144c07c81010efa)) (q (w 0xce427f834f0daa 0x220c282899c87a3 0xd661ac85128dab 0x323e33285bb0a81) (w 0x116a6a2c9871501 0x351e5408987930e 0x262e22d898b1481 0x2d1c1ba85bb1515))) (q (q (w 0x238c5d54a8b869e 0x35265ed8b2491c7 0x352e06181011261 0x14c62e081cf0a61) (w 0xc7a583cb07087d 0x1cc41fb4d4d9a86 0x1fa421f4d4f87b2 0x23e20d808e8fd3)) (q (w 0x19e26a8c0270889 0xd145184d538bc6 0x28a412a8c209aab 0x189c6abc63f1816) (w 0x130403c8a3e9ab3 0x357631f8aee9ab7 0x147c1de81b90689 0x1604329861d0a3a))))) (q (q (q (q (w 0xef624e8c028373 0x266c15a80f3100d 0x1f5c570499b83ba 0x11443ad8a550f1a) (w 0x171e1aa84b50b8e 0x13fc545859d160d 0x1cdc3a589e50672 0x24d2545ca810e9e)) (q (w 0x13f463f49358bba 0x1824696834907ea 0x9f40ac85d510e6 0x18a42c282e71496) (w 0x8440ac8d2c9abf 0x211a0acc61d0c86 0x218c25184ad19aa 0x124c24c821c9ac3))) (q (q (w 0x111414e85129ac7 0xa764c2877f0e7a 0x2de26b2c1b11399 0x32840d887cb05fe) (w 0x1f443a98701054e 0x1f2e2228a710e32 0x1d2a5bcc2631a19 0xa6622289d30532)) (q (w 0x20f2686c59b0735 0xae440e4d67831a 0x58c61286789ad3 0x1c8438082148cf3) (w 0x35ae30b8520842b 0x23aa6b6c0ff10b5 0x2fe26b7c5750b12 0x35c5ac4bf982f6)))) (q (q (q (w 0x35ce4e38c4e9ae3 0x35de1448d7594c2 0x1f626bcc94d06e9 0xcbc4354d7b842a) (w 0x31ac59e843e9afb 0x131c4f486f31aff 0x26143eb82db05ae 0x1d5c52a82150e1a)) (q (w 0x171c07c81010ebe 0xa240ee82fd157a 0x3502379c34f1336 0x1d2c3a7894b0e6e) (w 0x101c536893c9a83 0x360630683dc94db 0x12ac653834f127a 0xc245474d838b7a))) (q (q (w 0x2c0e58184d8951f 0x305a4d6c4651359 0xce45a24c1788ca 0x361e27e88429b0b) (w 0x207253eca7d0ea5 0x362e15c8d8981e6 0x307a601c4c11805 0x11940c18c1f8982)) (q (w 0x363e2de8b469b1b 0x11b440f858113b5 0x19fc3794d919026 0x34763148d1c8de7) (w 0x2fb26c9c2b91025 0xb3a6cac35706aa 0xd445a04d9787c6 0xc7a6ccc3f71552))))))) (q (q (q (q (q (q (w 0x1714365840b8816 0x4045ea868504c6 0x1c343d78a5d01f2 0x1d4c3a782dd0e42) (w 0x27342228b450362 0x3fc17e82890672 0x2afe55f88d28d97 0x1cdc368802506f1)) (q (w 0x1d3c16d82d70e1a 0x27342228b450ea6 0x18dc65346d18512 0x3e43688c6b0966) (w 0xbf41a785c70202 0x257436c8d00994f 0xcec37b8689129e 0xbf414489cd054a))) (q (q (w 0xedc31b8d3a9b37 0x1c04682873d0eb2 0x2fec3ec87d10fa6 0x3e427f82890956) (w 0x332401684449a77 0x36764e18985054a 0x367e0bd8275063d 0x110c000848b0e4d)) (q (w 0x36864c28d9d088a 0xa246d1c0f91b39 0x2ade55b83189b4b 0x369e5e183ff0735) (w 0x1ebc13185c50815 0x1f643ea8bd50e42 0x1b3417e899f1456 0x1f44680440b950e)))) (q (q (q (w 0x1cd42f94da98e0a 0xec432f873586ea 0xe6c21f873d0776 0x113c5e18c6b0652) (w 0x12cc25a82890202 0x197e4cd80c5130a 0x10fc1dd83b10e69 0x4045e18c6b0736)) (q (w 0x31432f834f0b7a 0x261425984b51336 0x110c19a86ee8cbf 0x12d44c2865f088a) (w 0x369c368465f8966 0x4042278c6b06ea 0x12cc32f873301f2 0x2db232fc99b096a))) (q (q (w 0x34045ea87d50f5e 0x1a2436c82fd14ba 0xdf467b85fc8e6b 0x1cd438487370f5e) (w 0xe6c21f83bb0762 0x2f0c4c282891a06 0xeee06c86850d46 0xfe41a58a1b0e69)) (q (w 0x3e408081dd0776 0x2fea1ddc99b01b2 0x36a250dc34f143e 0x102c36c86370776) (w 0xa240ee80d90d12 0x3e408080ff1336 0x110a1ddc2fd1436 0x261462784451a62))))) (q (q (q (q (w 0xcf467e4a1f9386 0xe6c37287d096db 0x33de27f85c717f6 0x30e267ec33f1ac9) (w 0x19a4680874b0a5a 0xc62698cbff087e 0x1c843bf85a31896 0x1f643e881ff046a)) (q (w 0x2cf42e38d0117aa 0x77452e8d310916 0x1b645e1879f05fa 0x31406c81010d12) (w 0x122c1eb4c4b9336 0x29543ec843f157a 0x1c14385870d130a 0x27a43e68b509a63))) (q (q (w 0x2f0c17e8d311896 0x29023e6c99b0202 0x171c1eb8d0114ae 0x266c0ee839b17fe) (w 0x5ec4c98d9e94af 0x13fc0e7863a96a3 0x1db41598cf91606 0x261438687011296)) (q (w 0x18ee14487530e96 0x34025a8c40d16a1 0x257455e86690a5a 0x1a2452e86d91296) (w 0x1d4c3a581b10e1a 0x40417e8445139a 0x18ec221452d81f2 0x183c14c87ca8c77)))) (q (q (q (w 0xa661468b6d0c22 0xe6c54f859f16f1 0x1c041db8695150e 0x2d143a982db05ae) (w 0x110a3e5cb6d088a 0x2ae25b6c4451a4a 0x6ce06882a30366 0xde41ff80611a19)) (q (w 0x11143a7873706ea 0x2cea625c0e918d6 0x2cee2228443067e 0xa6450f87ab0f95) (w 0x142441d87408f97 0x1a4419c84431942 0x2af2284c445067e 0xd9c2a44741879e))) (q (q (w 0x35c33e83ba9943 0x2f0c59e43bb9336 0x1c5c364814e9a1b 0x2e4c5294117822e) (w 0x25d44f4817b0fae 0xce419e843d14ae 0x1d2417e867f0f9a 0x36434886db1786)) (q (w 0x1f420a7c99b018a 0x1b265fd8cf71a0a 0x34ea057c49f015d 0x1c1c39a47cd85fa) (w 0x2cf459f85c3080a 0x19fc4cd81dd090e 0x24fa202c69505fa 0x2cf46ca85bf07ba)))))) (q (q (q (q (q (w 0x2a521eec48b090e 0xc2c34f4a5785ea 0x2d8254ac62b0bbe 0xccc5a24b61893a) (w 0x33de4118c4e9727 0x844692c5b31339 0x2a3e61b8a8f1496 0x18d416a8d7b133d)) (q (w 0xbf41448ba5136a 0x292c13e83609acb 0x9f40a84d7b85ce 0x15f42d38d7b0812) (w 0x29c466c82a682a3 0x194a66cc9c3130a 0x33762d8834319ba 0xdd253fc17b14fd))) (q (q (w 0x347c53f4d7b86a2 0x2b4268fc40d04ea 0x2b4619d8735080a 0x2fec69d8d9d0fa1) (w 0x340269dc2fd0512 0x10fc698874b12ba 0x25cc26c4d9f85fa 0x1ec42378b3f0e6a)) (q (w 0x15de6cf83330aee 0xb6c16b84c70de1 0x1b243ec82150e1a 0x1f443cd473597f6) (w 0xc4098d9d1812 0xfdc59e84d88f37 0x9439b876d0d2a 0x273455f874f130a)))) (q (q (q (w 0x101c07c8101088a 0x27360018d2692e7 0x1db43b5898507b2 0x349e352840709c2) (w 0x367e4398a4b17a1 0x237c0a282ed1999 0x1ec4320811d0cae 0x12740c18d0b1876)) (q (w 0x33ac40d87fd0ffe 0x2f0c1cd83ad0572 0x35c05d82970202 0x12d425b84a30006) (w 0x3442558d8b0966 0xef43ff4c3b9336 0x259c15c8ceb0ffa 0x10fc1ff86ee999b))) (q (q (w 0x1cc63a5873106ea 0x2de26d3c46909f1 0xdd45ea87390f66 0xffc2cf8a5d1b1e) (w 0x1cc41cd894f13ca 0x40422783391786 0x35c06281dd0cbe 0x12ac4cd800301b2)) (q (w 0x30ec33e84b3096a 0x128c25584b7199a 0x35c0688d8b052e 0x190451c465f9336) (w 0x16b46c987b11abe 0x29942ce8c330b4e 0x1bba619c49d1006 0x2b841d8852b0dca))))) (q (q (q (q (w 0x1f5c52e843f06ea 0x1c344c287370f1a 0x1d7c3ab875b14aa 0x20541a785c708a2) (w 0x342c00180bb1866 0x1ffc0c1881b093a 0xae43fe829719d6 0xa2432f82fd01fe)) (q (w 0x266c06880d71b16 0xccc19c8d168dcb 0x35c3fe849d0dca 0x362c06882b919d6) (w 0x2032372c99b052e 0x12740c186e5135a 0x33ac40d87fd0ffe 0x362c14b80ff0572))) (q (q (w 0x1b964cd80d701a2 0xd3c64c8d8108a1 0xc1dd46ef8b7a 0x1b9432f899b01a2) (w 0x8545e186c88777 0x2fec16a81010fb2 0xa2417e8a39102a 0x162431986150c52)) (q (w 0xae467587fd101a 0x1b9433e83bb12ce 0x3146c5829703ba 0x266c068800301ae) (w 0x30346b243bb8cbe 0x53c6c986e582a2 0x200c40d87fd0202 0x3146c581dd0572)))) (q (q (q (w 0x266c068800301ae 0x53e1dd867f0cbe 0x261439b8d7b1681 0x26b619c87570eb6) (w 0x205431485750c65 0x13341b58d8308da 0x2054202857695c3 0x1a4436d8bc303ba)) (q (w 0x31400180d90202 0x1ffc0c08081015e 0xbf45a887dd01fe 0x19fc570880d0cbe) (w 0x1ff405d814f0776 0x34415c880301ae 0x1a4439a8d8b1336 0xa2417e81011786))) (q (q (w 0x197c1dd867f029e 0x77406280d90006 0x1004036414f9336 0x1a8c1cd837906ea) (w 0x287c34286950e66 0xc63586d119fa 0x3e422783bb8512 0x77425a84b30202)) (q (w 0x2972200c14f1336 0x1f5c39e866b0a56 0x1d5c52a86370e1a 0x171c22883bb0ebe) (w 0x3cc200452b869e 0xb745008bd08aef 0x31ac1a48b4505aa 0xa2440888030776)))))))) (q (q (q (q (q (q (q (w 0x197e34a83288777 0x2d1405f833b0672 0x271468587b08d47 0xb743fe849d0306) (w 0x11bc31b86a305aa 0xb434287608e6b 0xa9422284430922 0x1d5c3808985189e)) (q (w 0xe541a584510ebe 0x205431487350776 0x20440a78d8b03ba 0xa2407c81010b0a) (w 0x14ac4cd80ff0ffe 0xa2417e810101f2 0x53c4cd81dd1036 0x3cc2bb82b90006))) (q (q (w 0x121467b87fc8777 0x305c27987ff0306 0x14ae21584a3096e 0x7ec69a8425068d) (w 0x202c5c3838903f2 0x346c50f41f98856 0xd2422887571b3a 0x14ac08080f903f2)) (q (w 0x185c31488150b8e 0x1614319828905fa 0x204440d8967101a 0x362c001814f1336) (w 0x7ee07983bb0572 0x19fc25583390a59 0x109615c88148777 0x18a431982b908d9)))) (q (q (q (w 0x206a2bbc585084a 0x1bcc2bb87358572 0x7741b580f30776 0x1334001814f1336) (w 0x12145ff457783f6 0x2e241eb8d9f0732 0x1bce34a84ab0692 0x295438687d71a01)) (q (w 0x1b6c3798a410ebe 0x33f42968691067a 0xae440187fd0f36 0x19fc0ee84250c52) (w 0x12ac07982891ae2 0x161407c810105fa 0x2cf431d839a8de7 0x1a54543833d0e56))) (q (q (w 0x12ac67e852d0d12 0x3e408082fd0cfe 0x297464b84508c77 0x369438287570fa2) (w 0x53c0ee85c70c76 0x15dc33f84ab0006 0x266c0fd810105fa 0x1cac37987348e57)) (q (w 0xc0fd857701e6 0x7ee0a78d8b1336 0x14f432082ef0cad 0x27f412a80170416) (w 0x2ba42a08d1d06ca 0x14842d985b103e6 0x110c1998485180e 0x140c2ba8629088a))))) (q (q (q (q (w 0x29745bc8bd486cb 0xd1438687af003e 0x291c3a9874f0b3a 0x140c1b285210a3e) (w 0x20443ff88151026 0x2f146cd82b90346 0x1bbc365810101f2 0x362c14b81dd0802)) (q (w 0xc2f5814f0cba 0x7ec33e899b01fe 0x2b4200fc0f306d6 0x360c4b9810101f2) (w 0x77400f84ab080e 0x266c0fd867d029e 0x228440a401f8006 0xae42c086330c52))) (q (q (w 0x36746c987890fa2 0x3e422789670f96 0x12d425980f30202 0xa240fd867d029e) (w 0x7c00182fd1336 0x35bc50484248803 0x142431b8a1e8aef 0x1f4438089851b3a)) (q (w 0x15dc5fd85c70fb2 0x3cc4b3810101f2 0x7ec33e814f0802 0xc17e899b0512) (w 0x2ffc1eb4401803e 0xcf41cc896f0a13 0x14b431d84050d2a 0x109415c879b19fa)))) (q (q (q (w 0x3cc08080f91a76 0xc00f84010956 0x7ec33e828905fa 0x7e4cd81dd029e) (w 0x1dfc14e86350fd1 0x17b44b141fb930a 0x7ec39987891552 0xa7619c84ff181e)) (q (w 0x2d82200c2b9103d 0x10166758a831006 0x1e42f6c0ff0ffd 0x33ac395c4050de7) (w 0x124c6104735852e 0x18fc56a8ced19be 0x13042f6473d9006 0x2054408873d0ec3))) (q (q (w 0x202e3a284010572 0x28a2450c0d71081 0x11445a384a30b76 0xce40fd87570f12) (w 0x258e1a7862709fe 0x33ac202807919d1 0x101614b80ff0572 0x18cc15c85891019)) (q (w 0xb745c94a0192ce 0x16cc0db87fd0a4a 0x130451f8b610b02 0x200c408881300f2) (w 0x101407f82b90ffe 0x10043138a0112c6 0x28a2202c2891016 0x195c60684c50bba)))))) (q (q (q (q (q (w 0x1ff43ff8a951496 0x109415c8803143f 0x35dc3a284010c7e 0x362c00f840501fe) (w 0x7c2004ad19336 0x258c15c8d908803 0x7c20284cd06d6 0x362c2008ad11336)) (q (w 0x2d1e2628a3e95c3 0x195c32a8c0d0b5e 0x200c31f8bf71496 0x2040c080a496f3) (w 0x2fe451487dd184a 0x16741138231098a 0x195436a8485181a 0x206c340863f0cae))) (q (q (w 0x2d3a113c62716f2 0x138208cc5e70232 0x1034552c5f3154a 0x5140b381810fba) (w 0x194c2ce83cb0232 0x13142dd87b1181a 0x302c34f84a30986 0x2dbc1138a4b0616)) (q (w 0x206c34088030c7e 0x2d1a5c3c62716f2 0x195c32a8c0d0b66 0x2d1e401863f1496) (w 0x13143d88c0d19b9 0x2d1c1858c0b0986 0x95c34f4b478c4e 0x4f409a830b02b6)))) (q (q (q (w 0x2d1c1138b871496 0x20343fe87ff0b12 0x189c57082b91006 0x3fc56885270802) (w 0x362c14b84051aee 0x7e079899b003e 0x4d627f833903f5 0x4c209ec67b1b05)) (q (w 0x59c05541fb979e 0x34740058344844f 0x68c0e188cb148e 0x10164f282168803) (w 0x6ac11b82a50dee 0x122c22148cb8512 0x2d1437f836f13be 0x330a1b7c2890546))) (q (q (w 0x2f6c12e4ad18352 0x320c11b81ed042e 0x8de0e582890356 0x252c4f2866108a1) (w 0xce44e54661929e 0x32ac5204ae18356 0x1a8c37b86371296 0x2b425e2c2a3168a)) (q (w 0x1d4c3a5870d0b9a 0x19ec0e285ca8b9b 0x18dc4f482b30cd6 0x340c63587050fa2) (w 0x2f3e3d38b3d087e 0x17324e4c9c90885 0xa8c15281a90cbe 0x173614487530e02))))) (q (q (q (q (w 0xf346068bd11459 0x200c00183491712 0x16743e2465f902a 0x2ffe242843d0cb6) (w 0x30ce1f383df09ed 0x30ee38682fd18f1 0x1bfc12e89df1aa1 0x2b4415281eb03da)) (q (w 0x1c1436f8c790606 0x72c14480031b3a 0x15cc371425d9196 0xfc41874c838c52) (w 0x2ba2187c5e107da 0x94412a8257142a 0x351426c4c97886e 0x2cf43b6845a9987))) (q (q (w 0xd445a08bc3130a 0x101c6a789ad1482 0x2c6a4d6c3390cf6 0x261c2214b1b80d2) (w 0x15e448a49878cf6 0x18e46574ccd8ada 0x1df43738404995f 0x13fc0d585110f0a)) (q (w 0x1a454b44058512 0x33b62ce8404952f 0x2b5267bc94f0585 0x340631f867107da) (w 0x19ec5208b811b29 0x346e33d8d469a2f 0x1dfc39b878d1355 0x290427f87570eb6)))) (q (q (q (w 0x223c45888b31522 0x22ea4d5c34f06d6 0x4f645a88b1027a 0xdac4598a91145d) (w 0x16f407c8d169a77 0x128c4c0882a9a2f 0x18fc3388ad50b76 0xc3c64b4981869e)) (q (w 0x316662c8b42992f 0x29543ea820f1a2d 0x1e3c3c6877f1a0a 0x341627f88770f12) (w 0x274a0bbc17700c9 0x2b865708d178c22 0x2b826a2c57315b5 0x32c2570c1ab0672))) (q (q (w 0xc946354d478926 0x2ac6b184f49aa3 0x1f0a6afcb011a12 0x1d4c3a787010f02) (w 0xb8617087ce9acb 0xa9a6b7c4750439 0xa2c54d4d7b8e02 0x27943db85a1164a)) (q (w 0x360627f874b1aca 0x28fa56dc57f15b5 0x2b541858a331a4a 0x12ec4fb85229b17) (w 0x303e19c8c0e8a47 0x174c2a14d8f922e 0x1341a3838c9b27 0x187432b4d9b8016))))))) (q (q (q (q (q (q (w 0x36a608282ba9b3f 0x22526d5c50b0889 0x19aa6d6c80508d6 0x174c3044daf8c6e) (w 0x36441183b69b63 0x36d619f8b889b67 0x36ca65eccbd0e59 0x345e06c833f1a2e)) (q (w 0x2e241ca83990a11 0x14821ccc0d91786 0x368a0dfc51d037e 0x85a284c28901ae) (w 0x6ac3848acd0f1a 0x257445c4da38512 0x3e412e48b993ca 0x2d543e1425d8202))) (q (q (w 0x270c4c2877f0886 0xcfc34a83dc8f87 0x155427f81ab13a6 0x2d562158ca887bb) (w 0x6c00880170ed1 0x36de2ae8ae09953 0xcaa626c4bf1899 0x26143bf8a81090a)) (q (w 0xd7c6c94db98672 0xa06140860a9b27 0x36c2522c3431489 0x16b43054db1882a) (w 0x36f664182ba9b77 0x195a6dfc3d71481 0xeac1084dc1892e 0x190c09885d50ba6)))) (q (q (q (w 0x16b42d7861d0c82 0x17442e9835c9b87 0x371e27289689b8b 0x1a3a6e4c63f1882) (w 0x1214134844305ba 0x372e2d782108d1f 0x2a542d783090421 0x1bc26e6c99d18ae)) (q (w 0xa8467c81c5057e 0x1c3438087d714ba 0xe64520875f14aa 0x6ac6d986911392) (w 0x12ac08082fd0cfe 0x195a15fc0f90512 0xe66242865b1b86 0x212c6e688f5057e))) (q (q (w 0x28246d4896701fe 0x23b443688c1115a 0x2cea6d9c5271b7a 0x29045cc8003079e) (w 0x252c4ae89df0ee6 0x34415386f70dfe 0x18221e7c4ab0356 0x19fc1e74b3b8706)) (q (w 0x88c30243cf82f2 0x9ec5714dcf8b5e 0x374607f884a95c7 0x373c16382110616) (w 0x21b42b685d118ae 0x290465986689ba7 0x122c243894b12ba 0x19fc15f86f70202))))) (q (q (q (q (w 0xbf44b282a10956 0x374c47a82bb0512 0x28240d58db305aa 0x23b446088ad11d2) (w 0x32ce2b685271b7a 0x45a61cc3491871 0x1b041718a210486 0x1a44004841d0de2)) (q (w 0xb6c16b897501fa 0x12ac180804502da 0x2606280d91ae2 0x36fa08bc0491711) (w 0x1a5437b894b12ba 0x3e41448cfd054a 0x30fa121c4ab05fa 0x129426d46c18ba6))) (q (q (w 0x1d2459e839b081e 0xcf40bb893f0b36 0x1ad43ab876d067e 0x154427f87c313a6) (w 0x24a406881790356 0x24cc470881f123e 0x1854676865482ef 0x5dc2a8846b0c66)) (q (w 0x5de47a891f1252 0x23ac207c5510809 0xaec2ce846b11d2 0x17ac0bb89db133a) (w 0x136e676899c82ef 0x160c47488eb11ea 0x11944894c3f8a96 0x11944844ced91ea)))) (q (q (q (w 0x12ec2d6835c9b67 0x216c60e8655097e 0x18cc15d80ff0c2a 0x30762f5891319da) (w 0x276c4b2c9650575 0x32cc61f8177183a 0x30764d482ba82ef 0x22fc61fc58313b6)) (q (w 0x2d6a0bbc177115a 0x31e26dfc0d102f2 0x375617e8dd39b46 0xa244e44dd7902a) (w 0x248415f4dd98356 0x376e20782bf8006 0x2d2c1a4841510cd 0x20d423584970722))) (q (q (w 0x36fc6ed89151026 0x195c2ce85ad090a 0x35c433f84ab0caa 0x377623582ba9bb7) (w 0x376c30a8ddf8c66 0x23a46ea88ea9bb7 0x242451c88369bc3 0x376406b840f1bc7)) (q (w 0x195432b859d090a 0x25964b286329bb3 0x313c6f2c98318f1 0x2454133828905fa) (w 0x259430a86571bb2 0x32cc6f085831bb6 0x105410e4dd982ee 0x195432b8867092e)))))) (q (q (q (q (q (w 0x18cc5ec88290c2a 0xd244d485bb1262 0x201c16c810101f2 0x3cc255867f0722) (w 0x15442c188a9116e 0x22cc0e582fd09fe 0x42c369421d915a 0x2c1c1f38333182e)) (q (w 0x167443384851ac6 0xaec30a86550cae 0x22c44b284650856 0x160c2a884ff043a) (w 0x376445688b3116a 0x3392085ccb302ee 0x36cc47541778aa2 0x16743c08176843b))) (q (q (w 0xa9c3758ce58dfa 0x376631f8db38356 0x276a6edc5db0c05 0x23ac4948ddd9bba) (w 0x99456681ea9bcf 0x40415088d50dfa 0xa240e58da301b2 0x276c30a89331b66)) (q (w 0x15440d580030c66 0x212c62f8a4a9bd3 0x189c6bb80ff105e 0x11ac6f5c86d11ea) (w 0x276a6f6c2d51bd2 0x37b4474891f08d6 0x37aa6f6cde70576 0x37a26f5cded0b06)))) (q (q (q (w 0x2594313891f19da 0x27846084ced9bce 0x3fc06b884b105e 0x18fc0798db3101a) (w 0x23a447588f511ce 0x37ac676858310da 0xcc43f94c1185aa 0x282c121817b0176)) (q (w 0xa2417e848b0202 0xc49082bf10a6 0x375c0d580450cfe 0x375c2358dd5079e) (w 0xcc2676c2d5079e 0x5ec6ce87f10176 0x268c07c846b0e0a 0x72c409810118f2))) (q (q (w 0x2144079828905fa 0x19fc0228ced122a 0x33b66f0800305aa 0x318441b848514bd) (w 0x1bfc0c38cc513be 0x3cc15088531bae 0x6ac484828901fe 0x142441a4a5f9baa)) (q (w 0x40463c8cc50e0a 0x241c07982fd1026 0x37846768a5f122a 0xb5465980031822) (w 0x30fc45645098216 0xc6c4eb8ac494bf 0x4ea4ebc2fd1346 0x10bc198827b012a))))) (q (q (q (q (w 0x275c0bd87e700fe 0x24c442388291496 0x40407c80ff1352 0x3cc255867f100e) (w 0x22dc456886305aa 0x2ac6b1413b9152 0x211a608c18718c2 0xaec6088c3f81fe)) (q (w 0x22fc09d88b108ca 0x22d42a881cb14be 0x42c28488ad1166 0x5ec037410b9966) (w 0xe14110860a80df 0x301c09dcb7b0a3e 0x282459c85790a06 0x14262bc8503180e))) (q (q (w 0x185430b8bad1621 0x147252fc5790b4e 0x64a09dc5790276 0x31e426380f905ea) (w 0x6940d4870d0327 0xa2422189c90ea6 0x26745fb8a4a9673 0x13625d6c5a70c7e)) (q (w 0x34c43b98613075e 0x2974255867f0e16 0x2f0c5d688f505fa 0x212c59c80d9018a) (w 0x35dc08080ff105e 0x23b443688eb0396 0xc4b282bb08d6 0x2a1428484850a0e)))) (q (q (q (w 0x15e452f86330b4e 0x297c3198c1d0216 0x1962085c10b0af2 0x24fa1d7c641092e) (w 0x1f9232cc2a31596 0xd24198898d02f6 0x105431d88670176 0x121424b8cb1079a)) (q (w 0x225432a89c50cae 0x3cc402889b1122 0x21146bb8827113e 0x18ea4c6c67f01fe) (w 0x1c5232cc2890cb2 0x44403e80751342 0x263416a86590176 0x186430d88a712a2))) (q (q (w 0x211431989db0c2a 0x20146d68827028e 0x3cc6bb889d01fe 0x224444f888f1b7a) (w 0x196644d88950b06 0x31840558b011a8d 0x1c5607f8845030e 0x377a4c6c4650576)) (q (w 0x263444c865914be 0x42e08588950b06 0x1844146828b0411 0xff232cc2a30413) (w 0xd3c3c1873313be 0x24cc4498ca3026a 0xc1b5891f1252 0x20dc6408834931b))))))))) (q (q (q (q (q (q (q (q (w 0x198c17b8af49597 0x2bd42974c818cce 0x32fc640860d0c72 0x121c380878d0fae) (w 0x1d7c3ad8a550916 0x33341a7893d12de 0x12ac2a58db7119a 0x6ac3a8452f8cfe)) (q (w 0x2bd659c89148ea3 0x292c32b8dcd090a 0x3fc41a885117ee 0x247c31f86271aee) (w 0xc6db891710f2 0x1d462ae875097ef 0x3734651c0ff10a1 0x1d42659c879123e))) (q (q (w 0x33b62ce8dc313de 0x19044e28dc50261 0x267432a88410c3a 0x2fdc06b8cb319da) (w 0x263424289689967 0x339a676c55d0ea2 0x260442883098612 0x245431380ff0aae)) (q (w 0x16bc6768879123e 0x2632673cbf70b3a 0x339c4ce891f0aba 0x28f2659cbf71966) (w 0x145c676c7850e02 0x351e2ae81ab0672 0x3fc5258c5f10a1 0x371643c891f106a)))) (q (q (q (w 0x1c041ac86110541 0x2d0434a8753167a 0x163439983f70e06 0x6ac19c8d470f8e) (w 0x31406c80030aba 0x247c3138dc49a8f 0x2fdc06b82d51a8e 0x2634673899c9b8b)) (q (w 0x3714659854b0ada 0xfdc34e4bf797ee 0x32ec39c8635127a 0x1e0c32b894b12ba) (w 0x1d4428b84850efa 0x6ac2ae867f0956 0x25744cf4cb38672 0x121431a8a810e96))) (q (q (w 0x32cc2ce865b0caa 0xa6e6a3829b05b6 0x12ac2f5855d15c2 0x17344ad4cb38cfe) (w 0x19a40e280d299cf 0x1c344a5895d141a 0x2f0c5e787530e96 0x2d2c1e68ce701b2)) (q (w 0x370c32b8485092e 0x245c33f85eb0a4e 0x12ac144810105fa 0x3e46b88835138a) (w 0x2f3e1a7839081a7 0xebc30e81491695 0x2f3c48a80d30caa 0xc6598835138a))))) (q (q (q (q (w 0xa6a069cbf71ae2 0x33320a4c67f0956 0x34c2978149179e 0x2b82069cbf70bd6) (w 0x1520a4c55d1a8e 0x1d1c126876b1872 0xfd405c89a509b2 0x2943048137010e)) (q (w 0x5ec3f8809504f6 0xb5433f84ab14d6 0x1560bf88791496 0x1cdc18c81e507f9) (w 0x1d5c3ad8721130a 0xd2c5068a410ebe 0x19fc21e8b3d1a62 0x2f3c5e28bc305fa))) (q (q (w 0x12ac144810101f2 0x188c3108054810f 0x33345048131021e 0x24542ea80bb010e) (w 0x292c40980f9178a 0x3cc17e8101179e 0x21e441a88510512 0xb540228149122e)) (q (w 0xc5fb8d7101a6 0x2c1c6c388b480ab 0x1d5c2428d61127a 0x2a8c32b859d0b5e) (w 0x29631f8627133a 0x28342dd81c30a85 0x290456286690692 0x1d2c386894b12ba)))) (q (q (q (w 0xbf433f84ab0ea6 0x2e41cc8a808173 0x22fc4d588b50ada 0x2a4445984cd014a) (w 0xd2463f40a586d6 0x18145b883f50b3a 0x844124824d0c12 0x315c27e8dcf058e)) (q (w 0x34e2b688430ba2 0xf442468d3d1a51 0x22d40798d3b0396 0x22cc2ae88b70006) (w 0x70c5e387e8826f 0x4c42a1861d09fa 0x292c57b85d50692 0x2d9c4148023035a))) (q (q (w 0x40407c8af11262 0x22fc255867f0172 0x29409b856d01a6 0x22dc4598a910aba) (w 0xdac001805510c6 0x12744b440558216 0x3a41bd8450814b 0x4de3a5894b01e2)) (q (w 0x10420f2c16f14f9 0xdd457f80690762 0x9ee1a78a2f06f2 0x195c2ce84850ea1) (w 0x335a14dc63f133a 0x28e44e2837b8622 0x2104234849d031a 0x180a1ccc81f1226)))))) (q (q (q (q (q (w 0x13f42e9853f07be 0x1d441ac8bcd0b3a 0x6ac2ae8485092e 0x93450a43af8672) (w 0x8441f58d2d0763 0x190432185af179a 0x195c32d8bd10c3a 0x21d414d8629075e)) (q (w 0x2b8406b8833138a 0x374c484856d0aba 0xbf407f884f13c2 0x35c14d839919d6) (w 0xebe2ae8ae101a2 0x195c6f184851515 0x11a450486330c2a 0x157457080d70576))) (q (q (w 0x127456543fd875e 0x3fc4f04411890a 0x104432d860109f6 0xff42b68dd708d2) (w 0x34414d8399075e 0xe662ae8ae101ae 0x244c4b180d31211 0x24a21d7c33910ea)) (q (w 0x11a44ed8a091bd2 0x258c40a43fd8576 0xa2410b452f903e 0x2062311c1ab1252) (w 0x17fc27d869f02ce 0x18fc31386530c02 0x104429784690c46 0x1a0c1d783fd0ada)))) (q (q (q (w 0x1c6406b80d10bd6 0x2f0c3ed87890dbe 0xb543e387330e06 0x15400183390732) (w 0xebe085855d15c2 0x15b453484fd1a59 0x1bf448487810c52 0x292c15082170386)) (q (w 0x21d4419828914ba 0x1e2436f87050356 0xff62ae82d50f8e 0x194c2ce8ced0f89) (w 0x282431984110c2a 0x35c0d582bb08d2 0x14be2ae8ae10672 0x13d408884bb0105))) (q (q (w 0x3fc0c6885309f6 0x1044234827b106e 0xff4297856d1bae 0x2f0c3a48767075e) (w 0xb543e387330e06 0x2ec06880d70732 0x17ac2ae8ae10672 0x20e08580550006)) (q (w 0x2cc213dc6271011 0x2954627845104ce 0x31e4330870b0dee 0x152c6668399869e) (w 0x9ec48f82fd0512 0x155c1cc43af920e 0x61c1d78a09122a 0x3fc409885108d2))))) (q (q (q (q (w 0x9ec48f80f305fa 0x42c04189070512 0x11a415d408380aa 0xebe2b68a090733) (w 0x1dfc3428b7d0a1d 0x1e2408080f9091e 0x6b4694872316ce 0xf4427f81cb034e)) (q (w 0xebc45a80f31a76 0x22cc54888b10aba 0x15404188b71152 0x156085836b0bd6) (w 0x147428f8a4310b9 0x15e42d38b110c3a 0x1fcc04a8c428107 0x19fc17e8a6b02f6))) (q (q (w 0x5045d689290956 0x3fc41b88531496 0xb54242887d1aee 0x1d4c38082d287a3) (w 0x65415043fd8886 0x149427e81a30a66 0x24fc12041958a3a 0x1d2c386894b13ca)) (q (w 0x654199843f0ea6 0x72c0808bc30f4e 0x12142d385eb0512 0x2f3c00182d50af2) (w 0xf442ab834f07fa 0x1334236810f021a 0xb542bc8633090a 0x1d2a087c36b0106)))) (q (q (q (w 0x2eb421f89130cc2 0x35c42783331066 0x72c59c80ff032a 0x24242ab834f0512) (w 0xaec23488751216 0x1424242810f0006 0x15e431985a7150a 0xdac04182d514be)) (q (w 0xccc558878e821f 0x182c292882b07ea 0x373c11182290b76 0x3fc4238bad05de) (w 0x2f3c45f8981058e 0x155c15d84691162 0x43c43188b5105a 0x297c28486330106))) (q (q (w 0x1542d38579150a 0x32c202ac10b06d6 0xf3432b810f8c82 0x4045408b41090a) (w 0x27146e688a70172 0xce4448885f113e 0x3fc4228d77104e 0x2f546988a0c832b)) (q (w 0x19fc17e81011786 0x36406288a712a2 0x292c5a2823318be 0x149c314819505aa) (w 0xce4448885f113e 0x21146bb88270512 0x2904453419581fe 0xd3c09a89630eae))))))) (q (q (q (q (q (q (w 0x15b40ca42418a9e 0x369a0cac241113a 0x11440c383f50946 0x1ccc3ab884506ea) (w 0x153c1a7813501fe 0x65444c83af113a 0x223c19c80f3100a 0x180c1f0815c832b)) (q (w 0x292c65885db013a 0x209c09c849f092e 0x226407f8d77108a 0x18cc15d810d08d2) (w 0x15e45428a5f0106 0x217c0ca889b0b4e 0x42c1b58055111e 0xfdc3818b4080ab))) (q (q (w 0xce42ae873913be 0x4e61a585ca8217 0x32fc24584871779 0x7d20cac4ab12de) (w 0x6560ca82a30c1e 0x1c040faccbf0f9d 0xf862b38c0487a3 0x247c1fec55b1ac9)) (q (w 0xff45a544119272 0x104451485dd0ef6 0xd7c5cd43fd8c52 0xd7430e8aaf0ae6) (w 0x195449c891f11ea 0x18a41fe859d133a 0x1f2a1fec7530dce 0x7c4408804301d2)))) (q (q (q (w 0x320c557855b0356 0x241c464890b04e2 0x12cc3ca890f11ce 0xff432e84ab096a) (w 0x1d4c37384510946 0x207a284c74b1296 0x244c3ca8c831b7e 0xf346da452f91ea)) (q (w 0x1844146877b0a2a 0x6ac6b289c90ab6 0xc9c221874f0f02 0x17fe6df88128a2b) (w 0x246c4838c830d02 0x26742ce851511d2 0xff425180490a5e 0xff622185090a4e))) (q (q (w 0x2d6a28ac0490a29 0x1d2c4ae84ab0626 0x15cc5cd43138886 0xc4c48788e7155e) (w 0x14542ce86550c3a 0x149c0d582a71392 0x1d4c38086e70c52 0x19743ca83490886)) (q (w 0x320c25585fe8a2b 0x1454297c8e9120e 0x14241fe865d0f2a 0x320c40f43fd8886) (w 0x320c3b4450991ea 0x4400d80170f62 0x9c4340831e8a2b 0x2d8a2ffccf3142e))))) (q (q (q (q (w 0x23c442582710d02 0x25fa2ffc5ff1906 0x45c228468392ce 0x1a0c2ff87171296) (w 0xbcc51484a3098a 0x149c2848d010bba 0x17fe1e680030c52 0x1a164748c8319e9)) (q (w 0x2abc0f880430471 0x1bb43af817b0dce 0x12ac0d5800308a2 0xc08b855b04e2) (w 0x23c4641881a822f 0x239c6418cea8e73 0x1a1439c81170e8f 0xf342ff865d0f2a))) (q (q (w 0x34406c80c50a2a 0x200440947498a4e 0x241c64182710d02 0xa9c0d588e91236) (w 0x1d4c16a87210e02 0xff63a4844307fa 0x24a4470893318c5 0x156c49247499272)) (q (w 0x26742ce851102ee 0x272416b86110e92 0x1e0437381ab054e 0x1d4c3808cbf0e9e) (w 0x154449245118886 0xa342888d170ab6 0x2bd2288c1ab1392 0x1d260018511122e)))) (q (q (q (w 0x1c0415383131391 0x1d4633f84430ea6 0x2b9445c8b81195d 0x24542aa85bd0806) (w 0x13643a881ab1236 0x12ac33f83271732 0x1d2c4ae874912de 0x1c0465f89850eda)) (q (w 0x3602201c4430ea6 0x27242de860f051a 0x15540d585111a2e 0x241c464890b1212) (w 0x100e2218403121e 0x14cc11983570f9d 0x245454d8a4b0aaa 0x245c43c88cd1236))) (q (q (w 0x6ac308828d0516 0xb5415382a30352 0x1c044f28cbf0806 0x100e22187530e96) (w 0x1fcc03f818b0221 0x2674235859d17f2 0x24a440a86810ab6 0x24e23a4c92511d6)) (q (w 0x188a3b3c55109b6 0x1d7c3ad86e70f1a 0x1e1c299476988a2 0x31a454381cd14b6) (w 0x9c427f85510ed2 0x168446a47699266 0x368c0e584050f0f 0x24cc3b483570512)))))) (q (q (q (q (q (w 0xcf400180c501b2 0x15440d584ff06b2 0x73411c89bc8ed3 0x5dc0508bf90f0a) (w 0x1a043b4899d0b3a 0x154427f876704e2 0x31406c80bb0e92 0x1d260d580d10006)) (q (w 0x2424489855509b5 0xafa26dc749121e 0x375448442bf9baa 0x136c15fc2bf0e93) (w 0x464118814289b7 0x18fc31386d5133a 0x30ec3ec8bfa8463 0x247c25582fd0ecf))) (q (q (w 0x3fc428817f0462 0x241c67a89150d02 0x2ec5b784db1236 0x1cbc2518b0289b7) (w 0x2f0c4a587731816 0x72437b86ff0616 0x3fc50882a110a6 0x24a43408a4b0512)) (q (w 0xb54001892510fa 0x1da449c478f8356 0x34041798dd28ed3 0x1fa6313877b0fb7) (w 0x1fa414481cb1421 0x1fa616a878f0ed2 0x2f3448986270fb5 0x100c26d87e91212)))) (q (q (q (w 0x121424b849f07fa 0xc2c42847db80aa 0x292c3138d0101fe 0x1f6c43c8b4b123e) (w 0x127c1fe840309b6 0x1f6e02a8485092e 0x27403f8417014d 0x11468f88510fe2)) (q (w 0x292c2aa85bd0956 0x241c5a58cf5122a 0xafc47488791236 0x5043ed865d0f2a) (w 0x100c26d82d5027e 0x121424b849f07fa 0x1674208413f80aa 0xb4a201c65b1106))) (q (q (w 0x19041fe42d385aa 0x1c0416986570806 0x243a1fec4430ea6 0x6ac6b287510ab6) (w 0x278c15344038886 0x1e5429781ab0806 0x1d4c38083fd0cba 0x1eac57943fd8886)) (q (w 0x15cc3e181310823 0x244c3ca82710ab6 0x187431f893911ea 0x105e32d86570b3a) (w 0x1e54284817913b1 0x2a5442b44db9272 0x221439c8a4b01da 0x1fa626a87ba8fb7))))) (q (q (q (q (w 0x2006340855b13b2 0x18fc329859d0fb6 0x136e20b82d509b6 0x292c0768a95109d) (w 0x136c43a86831226 0x105c16986fd0f5e 0x2a5442844db8a4e 0x204c32b80ed1496)) (q (w 0x21e448f8c830c7e 0x32f226dc4db11d2 0x1eac66d8a411692 0x156c3e186df0eae) (w 0x3cc001873904e2 0x1e54293848b090e 0x1f6e2ce81ab0cba 0x1f6c473857312c9))) (q (q (w 0x139a3edc6290cb6 0x156c4ec872d09aa 0x2e6439c804904e2 0x12ac24383cf1482) (w 0x41c40843cf8a4e 0x156c4ec8c8303e2 0xf3c48788e704e2 0x277c0018445067a)) (q (w 0x252c4ae8acd0f5e 0xa9c37b86fd0dfe 0x1e540d587db05aa 0x2e3466443cf8cba) (w 0x1f643e886bd130a 0x187431a81fa89cf 0xc8466c871883f7 0x7ec32b82d50e5b)))) (q (q (q (w 0x5e407880e909ce 0x320c13884ab1026 0x233448d89070ae6 0x19743ca83cf11d2) (w 0x4fc02a83fd09b6 0x1d4c16a8d7a87fb 0x136e0d584430a22 0x7343db828d07b9)) (q (w 0x13fc0bb80a10efa 0x238449982710aaa 0x18fc49c89131252 0x196c32b859d0c6a) (w 0x279431143dd8356 0xa9c37e8acd0dee 0x200449245118356 0x18fc3298db30b3a))) (q (q (w 0x1bf43d784db0a22 0x244a288c1ab054e 0xb5428889091bb2 0x11421eec4db07ba) (w 0x252c65f87cf0092 0x17d43da87a90e02 0x1324185869f0b76 0xe8411982cf0946)) (q (w 0xb54525859d073a 0x189c32b86530fd6 0x9c434085550c7e 0x246c4838915123e) (w 0xf7448b8879119a 0x188e46589248a23 0x29045a48ae51979 0x1eac3e8800319b6)))))))) (q (q (q (q (q (q (w 0x156c3e186df0eae 0x122c243862304e2 0x17d2311c1ab0956 0x16f43e1877d8f56) (w 0x243c48482710ab6 0x167431a84030c46 0x19743ca865b0cae 0x2e6402482428807)) (q (w 0x25744a584ab1482 0x111419e80030dee 0x6ac15386ff13be 0x21ec1ed8d068c47) (w 0x242c48482710ab6 0x111419e8623121e 0x1ebc4ef80030886 0x1bf437f89e512ba))) (q (q (w 0x100c16a82a70dee 0x100e32e87950356 0x195c2ce863514f5 0x1c043e746238cb6) (w 0x25bc3a981a50092 0x1c9a3edc4430ea2 0x252c0f8802d140e 0x1ea402b86e714e2)) (q (w 0x17d405387b50f56 0x1fac2ce83cb0782 0x9c446689170ca6 0x15542de8d1f0fe2) (w 0xf42016c91b0956 0x198c64c87d906ae 0x122c243802d0c6a 0x292c11980950fb6)))) (q (q (q (w 0x1fc40c0862305aa 0x16f41718d1f10a2 0x245413884ab0aaa 0x21e4466891b120e) (w 0x19743ca8403122e 0x49402a83fd0a22 0x54c0a2402d827e 0x1a7c51484c902ae)) (q (w 0x67c0d08b4e814f 0x177c52580198032 0x1fac1d083cb014e 0x142431f86570ca6) (w 0x54e31480bb0bfe 0x1e145e186e719b5 0x170c08b8bff167a 0x36425586230b1e))) (q (q (w 0x6ac0688003018a 0x55e33e855b04e2 0xfec2e18c7d0bf5 0x19f42ad8271022e) (w 0x1c645b241178956 0x45c21e87c706af 0x19f43a3815705aa 0x1ce4138855b02a6)) (q (w 0x36406885270d0a 0x156c2024117818a 0x18fc49c892902a7 0xf4632d86570b3a) (w 0x15441fecb9d0809 0x144649c89250c7e 0x5dc053877f0821 0x16741ce83a10796))))) (q (q (q (q (w 0x18fc31386530fd6 0x6ac05d878f0ed2 0x1444340855b04e2 0x7c40bd82388823) (w 0x1c6436f832119b6 0x1a04208843d0f8e 0xb540d58003018a 0x364288855b04e2)) (q (w 0x18fc1fe441181a2 0x156c20889091226 0xb408b83d10a22 0x26921fec055027e) (w 0x21443368c250232 0xf2c07f82cf014e 0x194c3f5839d0742 0x33d448f863f0c4e))) (q (q (w 0x45c5b780bb07fa 0xff602a813f005a 0x188a208cdd51249 0x156c13881570b7a) (w 0x29fc11c41578956 0x1b7c3b68cdb03e2 0x12ac0ab82d50f8e 0x34400180c501b2)) (q (w 0x1d242ad82710356 0x1e5415f843d0822 0xcc43f841578cba 0x16f41718d1f10a2) (w 0x9c4255846b0aaa 0x246c4838cf5122a 0x19743ca815711d2 0xb405d811707fa)))) (q (q (q (w 0x1452016c055027e 0x359208bc497093e 0x21042ad899d0b3a 0xa9c16a82dd107a) (w 0x4fe3a987010356 0x1a0416e81730641 0x246c483883504e2 0x55e3a98721027e)) (q (w 0xafe4878a611079 0x20bc0bc8c830ff9 0xff63408a6113b2 0xb541fe80f30d05) (w 0x110c2428527082e 0x20d215fc157057e 0xafc1fec90714c2 0x1c0463642bf82ae))) (q (q (w 0x110c3a887531066 0x105c24283ce882f 0x123429743cf8356 0x1e541e78907106a) (w 0xb402a82bf0cba 0xff424283dc857f 0x1d220abc1570886 0x105c2428403091a)) (q (w 0x20d21e7c1570356 0x55c1e789071ae2 0x55e0168055057e 0x72c20281010f0d) (w 0x320c41b82891b46 0x20bc41a88390ab6 0x2a0c00182bf907a 0xb40ab80d701b2)))))) (w 0x1e46e8402d80aa 0x351443688f516c2 0x1578c52 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,13134550210372281212969),(3,9408979020804116619421),(4,174245675508129183787006637911268862976021),(8,119860593524869),(11,119860593524871),(12,137455464038563),(13,119860593524883),(14,981897982155915292),(15,761166618121928791),(22,42041460310739142521674953089534566441),(23,515044718053547161499015979150),(26,98967322140813),(29,125359158239381),(34,572010483016966175),(37,549710667148427718203127570580),(42,9335137967774550917207),(44,8412530502476195242009),(47,123159866572825),(50,84628054184646193696636945),(55,653661659850286218500846436356),(56,178283314408939000453610389508),(57,10603905049),(60,1148557008301318303),(61,62871559003799854209179781),(65,1139543212245450940),(67,172881056634404904575807481662629592080425),(68,344405636788797412577180640848649682845841),(70,347130055942791821369308422363250263490584),(71,68009789024702986265403524),(73,7305658338148032249991),(75,72845418376549429549342860),(77,846818997066093688840629444678),(80,267426484283635801780595769380),(81,111225898279995991730552873),(82,1148557008301424797),(83,347130056084786020362096895490205729063052),(85,8302007724501753921695),(87,42040993758369691959087138203828887688),(89,9224480046622554079381),(90,9408924972659309617328),(92,103069486451798677796880471),(94,14942159953224739758086),(95,4501446939737518915604),(96,38687913894178391631069209),(99,981897982156251301),(105,347130055983356630603047290637978786406468),(109,49187034046610319385059638178411118613),(110,8264848494286016135264),(114,98966516703367),(129,767606847874518218509843103762),(133,71282001459477308395322872580345864233),(135,9335183018066892357672),(137,1531277204183556121),(139,76473081481796126996234264),(140,619044376919506642146008735899),(141,725163654659670032),(143,77078245480486929828659406),(145,310374907631947240924395466014091417723028),(147,262463237744553761983627837444),(148,96718788214902771012575253),(150,15237479035876762239014),(152,1071984270166999137),(154,1032518461159484468185619046453),(155,56660919448821590751276538250299383812),(156,906205962775484170202218291246),(157,596758434008537274207947882664),(158,39881505382407860018986158611698884660),(159,6916928145046403145522941450854420),(163,6198831172421740118044),(164,250093207633791280563773415465),(167,51081801829151545869656085),(168,76473450452706948768088221),(169,4169450606049741938729),(170,9335065929974206136480),(171,76473081499783585390583880),(172,5132071149981424160061994871103650),(181,11806492737749431607321),(187,13134568225872583925796),(201,51509735027125421816661352808924389380),(202,2341883671098708049902312698500812219396319445382590701588),(203,1337598229742911508),(204,62870599741582824055120008),(205,900803498021822473),(217,51177306249535300926825159649875083270),(218,10773389486384832880644),(220,76473265985273361182818473),(223,626467786025566774630070681732),(224,1026915284316102788),(233,10847144907794660253702),(236,95668787273862),(237,229256362475573),(239,130870942619022643610140713),(242,12581075790981719293960),(250,6247244621162532862840330308976646),(252,5132046386948844649949641708191913),(253,945862058669541000096066052190),(254,15385039469419541471257),(256,58492684761830381863098606585945554976),(257,316951037621258201802096492582),(260,487301963811353665401371977905545115148292),(262,10920940921525658525704),(263,13134550210374361489413),(264,102266259734690),(266,589390329183402364563448045609666920726534),(267,886454532439467931273647169572),(268,980486596373007170792585642030),(270,1035947218152718408),(274,11474451344426015637566),(275,8302007724501753913377),(280,2843689418449443262822728933783647986891595924),(283,1416241617112322330874759606889291823928360964),(284,178283313818643190094904737796),(285,170427658133519),(287,8191070527389791625358),(288,42040243066557555010012442335979675688),(289,11693429340263837085735294549273858478777754091526),(290,128452426897000134244352014),(297,1062977070777794597),(302,172881056776406530602154877725010605309972),(303,14610330271413866733609),(307,9335079443514820132892),(308,9335047906772287815708),(317,9408979020804049870948),(318,1085469776657326242),(319,9335137996364538290321),(320,8892393620597372166289),(321,1652879341253935148),(322,31133566511758589951508521),(330,102266662445202),(332,11693429340264335627368304369795262503267099377670),(333,631425891530065249154420351017),(334,42039127536505838857193637994438238228),(343,2596462899286431431994423353262112),(351,2676399787265356014761512953177044967611342852),(353,1860157076983472166),(354,126035017979635242799349786),(357,15348159470078624301064),(359,9408965509455546138830),(360,257522057164172478927826354196),(361,169337474686996),(364,2596462899286689726949350430982182),(368,51177427936563469212387985891740778502),(369,572017632325533727),(372,1139543211641315501),(376,1135011022027194523),(388,1148522919883980959),(391,9372022476762879623327),(392,1013430876934627488),(393,2596462895357238023783992644755476),(398,2596388618048038926261396158414880),(401,186931808337940),(404,224307217989731),(405,7221164283057729943153543209590852),(406,896305396087570564),(407,14631461010),(408,7969898750789071044753),(416,11953940561512800755716),(418,112163609419908),(419,125358017388676),(422,13208377720165357969481),(427,1873567822253621296),(428,31435797993686594795110436),(429,12027736546106405347334),(430,1144034165945630846),(432,8892393620597305114799),(434,31059742332327537250634213223549291233303740481556),(435,113263121064070),(436,126457663250566),(439,1814552551833928963836667095072437297722534204055595663366),(443,11806492721256891645981),(445,5152358512855799896663529763373182),(456,38387195238941208670158889),(460,123709622223016),(461,15053020595190753755202),(463,923326993851793540),(465,108210298305266001851695142),(466,932334193106534532),(468,986377388634980484),(469,119860593524899),(471,1085494518890266792),(472,628941247145463961973689671822),(475,11363649242107861958661),(477,21103543196642475500518318812304834580),(478,9335065933273478979741),(484,8301940144665598787719),(488,5132043910464081641770221859938345),(489,140204713033950),(490,128453091209504457738747952),(491,67798375982450341819159346552366448702),(492,124826276857160326758129737),(493,500916914047728736808634654312452399169564),(496,1085497268072390820),(498,5152358512554121880115829651734681),(507,812120101421584155593287475268),(512,5132024103726016743160279873151013),(516,1139543212245352635),(517,431411397571249244559739797029199661153448371045832244295676297527300),(519,486445391383273513),(520,72544035251170388981751849),(526,1819512527466668073),(527,1135030815786934473),(528,626473226634503924777362038946),(529,1139540462862180517),(530,126455179427864),(539,1144046262788145326),(540,21270224078386015904499766872292966448),(557,871548477969117336475181703241),(568,10921089541962830520358),(569,1837537925454864445),(572,238052790648870),(576,972865490711019541),(611,170431214927919),(615,10921224649951651635208),(619,140203907547337),(621,42041703714493343842734115331391168532),(623,911162558709727164257830248496),(627,521329203257855365910094089025024870727686),(640,1022660578643487147123047915570),(642,1080994217999302828),(644,1144041307401420824),(646,2292169806060729626904583720869896),(648,5132043910464081362539348381573161),(650,8523377660035968073752),(657,626473226044149573671418331295),(661,22016377540168924856872079245024680574204533473300),(662,1427420572931826791073169434914520904491139092),(664,13208377720715449483311),(667,70126147164355531113824388),(668,74357719601440902302195838),(669,170427859386399),(670,8301953676907440758941),(673,1071984270166769830),(675,1612349146651205673),(699,972870435090268184),(714,2292174757820739162940200808988716),(715,2150098843603384418182525842767876),(716,11806492730052984668201),(717,1842020080779730948),(721,1639371844329504812),(722,32946918338680239438708780),(725,8892375604550803300525),(730,38689205319405180285091869),(731,1135039063399170220),(732,1144045712428294318),(739,38387232159450953853558846),(741,13503521126143398363182),(742,464166252124781137684197294285282458353670),(743,13503584176538181550126),(754,1080995317645164718),(755,12081062043),(756,76775681939149551442460846),(758,86871619854360),(759,31435797966662247714988040),(777,247610980104290664207699984388),(785,42041297962314912931588780132548722736),(790,18777495616067495222851165422361100332),(797,1416241616613740105815887617408326570862772244),(798,1783494729926393914),(803,1148555905367113890),(805,1144052860663316666),(812,32704533594336532138455877778571282005578324541444),(815,12706362061658692884174055474428620329450048041737473319026692),(816,8376949634513990107304182531137577),(826,140203706269886),(827,126454441230423),(828,5172633493308612027649046307143839),(833,1008862398067048472),(834,8523422681731611295765),(835,229254349127700),(836,1769950938648330244),(837,32038969451239472898449412),(838,11879637126),(839,5131996859671069907290124141756436),(840,1823994134176776196),(841,3318039),(842,1842008532686258180),(843,1878056576125435977),(844,16107044889),(845,70126147096801536703266948),(846,63473233261632646693503998543599878188),(847,1148557009711120574),(848,8560320698774472663204),(849,166074744499397032164078866442710759391238),(850,38689205305894383684681748),(851,3318025),(852,3350793),(853,163423802254450952530827460612),(854,3318037),(855,51509329287318229499362734643490111492),(856,4722938467513333497888),(859,3449113),(860,2292130184724220264900957787332628),(861,3514649),(862,3547417),(864,74357830281905344559571145),(865,115457138711697588155506750),(866,1445708811263516697),(867,3514653),(868,305313539461226088575345979761857971391323583338233906),(869,784732759928815991362641561039308184265727622311145832468),(871,3318049),(872,11601851327383645810358767527722641655790110392326),(873,72846340934460285912645768),(874,9408979020254293754028),(880,84628054328761381772492805),(881,135255501119641),(882,104090266906604498733098532209138581837596784220691149908791672838),(883,3547433),(884,262474118076930293647676858374),(885,76473782525560044204097556),(886,316951037030912844700194488352),(887,2596462900193384091658122886307913),(888,1819512527466643500),(889,77078356066340040547688472),(890,14942340130748496445506),(892,2531625),(893,11806492721256891490321),(896,3547445),(897,812120101089538250969568321543),(899,3137847),(902,3547447),(903,1148550411634589793),(904,1441256896803635248),(905,32038784983802034472189980),(906,5132046384832855422629783903330344),(912,3547457),(913,13208332683068834390054),(914,139102919237789),(917,5172640914599773226315000307712021),(918,1427383820275696706995429870040347622003326982),(920,37634927297671472609709671382223056978437485379612),(922,631425890201877157298097553429),(923,3481929),(924,1080990911678709784),(926,631425893670473104982833037336),(927,14610298737421724516418),(928,58492968715571784309974352511724281888),(929,76775091584778102184861822),(930,16576921702),(931,8523404667332833378325),(934,2596428236965737314754543621636116),(936,314466089824209518743943151636),(938,4722803379867625103389),(940,3449175),(942,1589841041367203872),(944,9408852910113777442840),(946,38552277347015212295478140490153599112),(947,316951037621258197951658237993),(953,3514721),(954,138548264091780),(956,1143994578694602878),(957,1080983771162443888),(958,125733008115371542095659056),(959,3416421),(960,3481957),(965,3449191),(966,3481959),(969,80273342496854),(970,139654084690049),(972,72846562344937563495145669),(973,11601015860076005600528093523500667870793322003388783027961862),(974,1148557009375502556),(977,1035947774888738918),(983,3481969),(984,981897982155882520),(987,227057339220018),(988,9335178522162302927010),(989,111225898279994892218925097),(990,657604719426961424),(991,4685909891719534911517),(992,316946806196354540473571155985),(993,8458391259205975868771949974200340),(994,107598382910851808959569961),(995,126034354072493372836585513),(996,138548934582325),(997,784732759928838294830099027034909490264060995619440967686),(998,11693429349792574269032946757424397742341097955348),(999,51177427936563469212387987541813526534),(1009,1148541615004549255),(1012,7464243680950011142623851899592737),(1013,9335178533160573698252),(1018,1724949030188318768),(1029,76470793657631843713474584),(1041,169880721227796),(1045,13208364209916567142441),(1046,8486403092793753395252),(1053,1819524075560099884),(1057,140203907670242),(1072,5152356035464600899817050412916891),(1074,16913072217),(1075,71637415128356456089854150),(1076,9408979023552425967774),(1077,1126026915805282482),(1079,15053034108739421585474),(1081,9076883578782177681577),(1083,13208440776058035019817),(1085,13208440776058035019846),(1088,8855473082259450224692),(1089,140204712763580),(1091,12101519019901194674201),(1093,316951037510577737359839182889),(1097,1144039663100477509),(1104,1144000075715223573),(1109,13208422760010325221414),(1121,12987016787981905764377),(1123,1148548762434330850),(1125,4685936921012739579924),(1127,12544240884267293581337),(1129,812122821762973238486863740936),(1130,51509735027119074365772026651791638532),(1131,972865490711117833),(1133,1787976885251227652),(1135,68010157747890537750462598),(1137,316951037953331118674845065266),(1143,14942159959822749024260),(1151,272378244514577812723161440294),(1158,1878054376833458205),(1164,122105418945716624359235621),(1169,252564251418715710793019604996),(1174,1842020080779673604),(1178,1148557008704356559),(1182,12618036870511575359561),(1183,12618036870511172706383),(1184,89767464909768833163198496),(1185,2596388618048038926244901134958600),(1186,107901352276055761768742960),(1187,108313439240333),(1188,169328817643545),(1189,3383639),(1190,2810185),(1191,3383607),(1192,1144006670839177256),(1193,9335097462319832473764),(1194,14093884496544566927422),(1195,38387564173822131964461088),(1196,140204713017564),(1197,1531274456679915540),(1198,3383679),(1199,1062970470419120180),(1200,1067452075250319412),(1202,9076843018345970925640),(1203,119303454654488),(1204,140204712886460),(1205,98966314582056),(1206,12581143384562709635110),(1207,4685909894469454970900),(1208,28413151358217948825681940),(1209,11693273235047945831886578725807028237918252998676),(1210,38690312137562053356797984),(1211,1144046262788145329),(1212,5172640915508128113312758343737525),(1213,8302034751044501839965),(1214,15503917257),(1215,1008925070632681544),(1216,42374274424397844463651590262537920553),(1217,2548021),(1218,3416405),(1219,314470925711973432948284792852),(1220,1049422282772512792),(1221,2596462900193125787698196449402950),(1222,23204159849993361071295288384394857272779540340757),(1223,3137845),(1224,1139543210634682525),(1225,97021019827457707723063328),(1226,2629941),(1227,1391646373744869408),(1228,3800484180132679155720),(1229,11342110772),(1230,140204713017532),(1231,1720445434923532382),(1232,7748434239113395339411),(1233,4722938473011025854496),(1234,7010478906672380321934),(1235,85772174950428),(1236,977380085454143540),(1238,1416251145350923398515126279126544741885714453),(1239,16576921686),(1240,2596462900193605457090606491222064),(1241,111527465611576750140743753),(1242,1139543212245614780),(1243,31435318265738591692029960),(1244,262470492037476332793191841836),(1245,139104999931965),(1247,1139548159443640477),(1248,631425893485965129097560735903),(1249,3416373),(1251,2793781),(1252,3394597255470179975188),(1253,3246933230887956152340),(1254,6896281735733974364367377815191558),(1255,119307279974472),(1256,2924885),(1257,31435797993684394429415444),(1258,38689795646745686533808157),(1259,4722938491703394615328),(1260,316946805937974011655142768660),(1261,17114661080),(1262,8560262111292285526040),(1263,3514709),(1264,725163659088871452),(1266,3383655),(1267,38387564200849228427763774),(1268,14093889002891899527230),(1269,9335137999664684245200),(1270,9335065933273479381197),(1271,139104999669853),(1272,16912728151),(1273,9335065929974407233693),(1274,9408852906269245431961),(1275,1013430327178428571),(1276,1139548159779184797),(1277,8191340745017036873870),(1278,1144046262788087982),(1279,8302007725051375820960),(1280,1107978423508729880),(1281,8892393620597372199081),(1282,2941249),(1284,15571149016),(1285,38687913894178391631101984),(1286,170432825540646),(1287,2793769),(1288,34155880916661281571020838),(1289,1724911646188912676),(1290,76775054583194764663054478),(1291,86871619936289),(1292,10921215642752396894246),(1293,2596462900193347157634280218763326),(1294,3137893),(1295,42374274434318294425147974603161960472),(1296,11806492737751914774559),(1297,3449161),(1298,1080989261941514281),(1299,11400542751697301381145),(1300,1148557009711120606),(1301,38690312250153691563573286),(1302,626470203840285489743847989396),(1303,257522661737870855768969347113),(1304,76171182117838041390874820),(1305,1139514621721690274),(1306,190836766552482839011568994073761871377824855647371332),(1307,3449129),(1308,1139548159779242141),(1309,1108009767241474203),(1310,169328817643556),(1311,77078097798411661318832287),(1312,12618144956902229598278),(1314,9335097462319832735945),(1315,9335097462319832735908),(1316,170428463489062),(1317,1139514621251829917),(1318,8707908163813707849909),(1319,107598235332395619655786537),(1320,2596462902913208890840510437507104),(1321,129662016957052695708631120),(1322,3514711),(1323,222108462866476),(1324,89464348029142593159110694),(1325,89464680070535919931039782),(1326,170432825565222),(1327,9335165022911514181800),(1328,1531277205525930013),(1329,1040430481714503832),(1330,626470506366937855769185632413),(1331,124523528839379409598750790),(1334,2596428234849711257023324682379337),(1335,38687913894178391631069204),(1336,229254080528404),(1337,16175128792),(1338,11806492700914517016593),(1339,1134995627454963740),(1340,2695465),(1343,106390158108042180116021265),(1344,1531279404817907785),(1345,98966516727829),(1346,9335137994716076212392),(1347,1787965337157812228),(1348,1873567817757229088),(1350,812119194395110487953636663321),(1351,631425893043243239441284980893),(1353,2548009),(1354,1148557008703971487),(1355,812122821504678280811744927761),(1356,169328347742233),(1357,2150190453584585897409895756611588),(1358,6652887868124980829597840940785701),(1359,1783483730447679532),(1360,108210298332288151586324518),(1361,15385733114479583625284),(1362,21269940117223320082491742647799644192),(1363,21269940112270350741253668589885849632),(1364,99136086627472196929921094),(1365,75566055071195379098968221),(1366,18777455066106893195242785382301466660),(1367,10920981453922841731110),(1369,900805692213108757),(1370,2924841),(1371,316946806196426601915497283632),(1372,1387137825643986969),(1373,12138353934861957496840),(1374,1540300898059345990),(1375,279805884528870629689344032776),(1376,1878051628054511636),(1377,126458804101254),(1379,2793753),(1380,1531277205526126660),(1382,3481897),(1383,2064409),(1384,51510160965148391581751650419803832326),(1385,2064536),(1386,1148557009710989502),(1387,38689020824928551438647316),(1388,98966247776308),(1389,135255299989705),(1390,8523404687681248616600),(1391,89464679944432381115809817),(1393,72845455265533977341075592),(1395,15504023768),(1396,127008962560166),(1397,1531279404549349396),(1398,900799093062967305),(1399,9408965512753745215647),(1400,102767107193236857987432468),(1403,257519941175138851241958342664),(1404,21270224078383899693974583369707757585),(1405,2596428236965737314760591606677542),(1406,124524082295756912652320816),(1408,9335065929974206242976),(1409,3925396715387974745961981480838977482926915590),(1410,2924825),(1411,32644834507279763912720452),(1412,139104999022653),(1413,15237906878391454023718),(1414,7969930299079226622021),(1415,9076843046387409870919),(1416,1139548160853319868),(1417,8276064949556856490546620172714050),(1418,9076843046387410083975),(1419,855771900802089055),(1420,1148553160883462334),(1421,812122821762932697843544432657),(1422,8744770121815262077088),(1423,812120101089506725772176728081),(1424,186931808501780),(1425,10921224649951651635236),(1426,13208364209916567396390),(1427,121509458256037),(1428,131951059410985),(1429,71939277553794800009076881),(1430,1135039057156775977),(1431,8855337958878606925848),(1432,1013430876934242399),(1433,12618036868861905264713),(1434,139648580722783),(1435,138553767559237),(1436,2150190461443710723217936777289748),(1437,72846562326914917574697136),(1438,15053020599040051101762),(1439,123314603042287727034376258),(1441,74357498236005667501834374),(1442,3246933234736448290836),(1443,5172640916717201412270845955604504),(1444,13577380161132121882672),(1445,1026940575633997924),(1446,9335079445721964462180),(1448,38689795628729638756794385),(1449,106390195064580722116984864),(1450,9335137994716411928752),(1451,140204712624237),(1452,4685909892270431379476),(1453,38689205319407381657157652),(1454,139102986404027),(1455,887303695062114436),(1456,9408979012004332454045),(1459,3210030734990049976324),(1460,14094708658575849693231),(1461,285878490699169171144001309254731027036100297882976300),(1462,6896281737547436925804364555321364),(1463,15436906723),(1464,9408924972660920205478),(1465,1032535084037082625523725967380),(1466,106390195001530327132381216),(1467,218257487503364),(1468,631425893670518104690860949528),(1469,71335183677961894102401192),(1471,138553096519884),(1472,14093889002892771942487),(1473,1603340298196131876),(1474,130881457452319483045068838),(1475,1563334789770928526567222402888531283173467647300988502040),(1476,252563344724350999821138575364),(1477,9335178533160036696237),(1478,10330573020586693566469),(1479,70126110225837986101665990),(1480,13134568226422474448964),(1481,7268413514797677953044),(1482,13134550210374026240036),(1483,9335043396581295685780),(1484,1720445434923409502),(1487,17614319630945720442027993338986151940),(1488,11342102552),(1489,89464348029139843910148101),(1490,1139548160853319900),(1491,115457138711704185225207870),(1492,1603340298196131908),(1493,14093889002892771704891),(1495,8302034753247350333593),(1496,1148557009375109293),(1497,12655042965143426940990),(1498,119860593524822),(1499,316944084415979791197355114504),(1500,1441222258025955360),(1501,1720445434923302971),(1502,519972726879255022191171031727895971479596),(1503,10920981455571303841800),(1504,38690312196110496035110944),(1505,1842008535035191302),(1508,1080990362929848399),(1509,10920940922624901677064),(1510,1008926177124515936),(1511,38387195238941208670183465),(1513,86871083065377),(1514,252559716987521837668862312452),(1515,76473782548131927001776290),(1516,9335137999664684048585),(1517,2941239),(1518,197366498344998),(1519,122408425186410819356295234),(1520,119688342092277903713206338),(1521,1026929028479910053),(1522,13135149190774271000644),(1523,15532901661179784798246),(1524,1878051628054192153),(1525,138554572284001),(1526,262470492037476332790507159556),(1527,1878054376833654852),(1528,119310434631777),(1529,15237474528978331689033),(1530,62870636662092569238446220),(1532,316946806196426611263359614993),(1533,115457138711699237825658942),(1534,13614192579538177277990),(1536,106390194929467785225043999),(1537,9408852908468805558429),(1539,129757876101316),(1540,130857387728993),(1541,140204712902846),(1542,9335047910074916995096),(1543,32644834507279763644162068),(1544,5132046384832855422636381376290868),(1545,12544240887017348079636),(1546,13134590746619634556964),(1547,1085491220154228896),(1548,1819512527802212393),(1549,122113314273803751204921376),(1550,977380086460776500),(1551,5172633491494854340824332420513951),(1552,9335178522162974015650),(1553,9335115473968086614172),(1554,131957436235919),(1555,127008961847393),(1556,12027736547755672788998),(1557,11363649242107862130708),(1558,972861642084778017),(1559,1585336894333050909),(1560,1878041181351747609),(1561,1013430876330582176),(1562,8892402623947866505385),(1563,1148539962515521695),(1565,1950128464552435753),(1566,9335137996365947928757),(1567,98966650413108),(1568,1148555360108077278),(1570,13134550210374361751588),(1571,1819512527668027438),(1572,163285999960102),(1573,10323037394717444221970476893390879594004110016518),(1574,8302007724501015724191),(1575,169328347856925),(1576,1932114065640579142),(1577,9335097462319832539309),(1578,5608377704740800397336),(1579,1148557009375518910),(1580,609138741206458775316949434502),(1581,74357498236005667636035718),(1582,247617931981173787687251255317),(1583,9408979023553700946079),(1584,8892344074403931488409),(1586,103915929854108),(1587,19949194611139032291262468),(1588,119687567288493311217205314),(1589,262470492037462823644113813510),(1591,71335183677961895713243333),(1592,9076870068535266394151),(1593,113263121064073),(1594,89464348029142593159110664),(1595,9076870068535266394247),(1596,1396172513494868009),(1597,75566940541927565508903058),(1598,111528129662833258088038480),(1600,63473233261632646361408555423021678636),(1601,15503794329),(1602,31435797822528365793714184),(1603,2292182188181463838263381710028846),(1604,11806492721256891547673),(1605,8892402629997261234321),(1606,186931808501828),(1607,63475626845966233275256259772364570686),(1608,124833028433066739810943014),(1609,1013429226996031622),(1610,13134550210374361653293),(1611,628946084324734182055440810143),(1613,1842030525804879918),(1614,1391682657762902064),(1615,2596405950114729802901514191421465),(1616,609138438938087854518983508102),(1617,125354929586263),(1618,913631184310907908314039132185),(1619,11693429349792574269032946454860896934060823584788),(1620,981897982156275784),(1621,262470492369504218070599090194),(1622,11363649245956354228265),(1624,981897982156013608),(1626,262472608211071987802104184836),(1627,32039965665502439871258630),(1628,10920940892388331790341),(1629,27716837426),(1631,1387137825308483604),(1632,4605276764553005210012924943816417639674322950),(1633,316943179013094359008904085577),(1634,9335137992515777699993),(1635,27038962371691806019827908198121344988148683292676),(1637,1441222253529661479),(1639,5132043909859102223147538257412124),(1640,1139532208941039644),(1641,631424986976067851716553605279),(1642,631424986976153428354602909855),(1644,69288037739148315056373792295335641094),(1645,1333122667058069511),(1646,9335097462319430082761),(1647,1148557008704356527),(1648,1085497268072390852),(1649,8296238419832071502751010985918470),(1650,11401155247295816867876),(1652,810734804546076693),(1653,1008905282778824725),(1655,9335137994714465509540),(1656,8302034751047320469649),(1657,1080962876816883733),(1658,1026919681288339477),(1659,227055728287782),(1660,1387164214124494893),(1661,5132006768635978128671527161561128),(1662,454911944432975877),(1663,1139548706112372898),(1664,1148557009710866622),(1665,567612091668746423928229493552451414016006),(1666,172882219891470142024914025162791149125673),(1668,8302039248048468779060),(1669,8892344074404334141599),(1670,262472608211071987804453117958),(1671,262463237744585288282276012038),(1672,9335183037310225391812),(1673,9335137994716076343465),(1674,1035911484024741919),(1675,31435797966662795658559493),(1676,68010305529033449633153048),(1677,314470925859569905735188537417),(1678,8523413685532104114310),(1679,2596462900193605457092256698400785),(1680,1144000077460652053),(1681,711654513232298005),(1682,1148557008569860269),(1683,11693429349792574127033792681777651716509078274054),(1685,9335097462319832473769),(1686,74357830281905344559308966),(1687,8892344074404938121361),(1689,631425893449098665299302154399),(1690,9335137994716478775460),(1691,9335119980315284979874),(1692,262470492369526737168247570438),(1695,2150175607069896720337864199553028),(1696,56660493513272687749868603134339260482),(1697,3023169),(1698,135255434207433),(1700,11474370266987869544486),(1701,174245675508146518876934580962021637070869),(1702,1661898635405033504),(1703,2576145825548291014478687577382980),(1704,32039854985041848588976134),(1705,77078245480477032680243375),(1706,623994323909329235074046558340),(1707,9408979023552426246306),(1708,1148557008100360354),(1709,77078356160943121855955103),(1710,9408979023552627327135),(1711,626465669925654504324447068212),(1713,9335065932723052249140),(1714,103064911087296948547690516),(1715,8855450553817697746972),(1716,16912818200),(1717,1112516666678870180),(1718,139648580960343),(1719,8228243265655498244148),(1720,4685909892270431576093),(1721,187470289715229),(1722,436897545923739677),(1723,53332219961373),(1724,103669226351082535891025988),(1726,9224412494277410963602),(1727,555397317154968036855602119447483552776198),(1729,2596462900193384091659772153749577),(1730,30528623901022121246474260),(1732,16912678999),(1733,631425893670464096131559473311),(1734,631424986754742961525400789149),(1735,564533302859334660358784229396),(1736,67707225357240625970053144),(1737,8892375605649040023718),(1738,2150190460839210870385628521054212),(1739,77078245453464782308622545),(1740,254448167070265264233288025384440151053193739195924533),(1741,574473094674898860917516460167),(1742,69288037739148315056342265448676605958),(1743,139103456428220),(1744,38091568498561244912169080188320054178489506627590),(1746,8458012419330181732127111527956486),(1747,1013431975908999321),(1748,12080971801),(1749,12544258903614612086804),(1750,977373482948296728),(1751,14093884489946221994046),(1752,8892375605649040023728),(1753,5132068630877081801125450830127124),(1755,3726638659792269549588),(1756,8458391259208816879037283046195273),(1757,9335137996364538552496),(1758,127007083364520),(1759,38689205319407381657329689),(1760,1139548159376588957),(1763,9408979012007621238972),(1764,77078356138428425811206332),(1765,9335137999111840972962),(1766,77078356138428423327727775),(1769,463926291117547561),(1770,572013784303312937),(1771,69518843010052266819657752),(1773,8892393620597372477615),(1774,1148545461818654888),(1775,1108013065172320424),(1776,69521647243928538395877417),(1777,76473782498593425310089244),(1778,1391668913867497513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fc4b482d51b65 0xf421e7c939124a 0x168454d43dd893a 0xa341458aaf02ee) (w 0x18d43db8acd0f02 0xa9c6d986f70dfa 0x274c19f83dd05aa 0x24a4470893309fe)) (q (w 0x55c1e7855b0356 0x63468a4177893a 0x8742608b0110a6 0xe746d982cf11d6) (w 0x18fc4b487eb05aa 0x55c24e84cd02ee 0x634076881282af 0x300c3f588511602))) (q (q (w 0x23a448f84650c7e 0xa920abc49d02ae 0x128c144899f131e 0x6341f284f50c6a) (w 0x6ac0798967101a 0x351447888e90cfa 0x197424e84cd0c52 0x16743be417782ae)) (q (w 0xf762ad865b0f86 0x21ec5c08b831b29 0x27944ae8781051a 0x18d437b86fd017e) (w 0xf7416a8db3054e 0x274c192833f067a 0x9c40d584ff0b7a 0x1e8a1eec67d0ab6)))) (q (q (q (w 0xf9458083110c82 0x3cc1fec815031a 0x10441ee88eb043a 0x55c32e849d099a) (w 0x2c0425d8b4a82af 0x328c0c183bd0156 0x55c47484650807 0x55e016805502ee)) (q (w 0x11442fb80f71245 0x128c2dd884b0086 0x1a7c5778aaf03e2 0x252c56687af1816) (w 0x167437b86fd1842 0x194c153833f18ca 0xb7434784450cae 0x156c0d5813f0c7e))) (q (q (w 0x23a447a882f04e2 0x351443688c111e2 0x10e26685270c52 0x214a07bc5e50d3d) (w 0x18fc07f8c2115de 0x72c3a2887d1252 0xa9c37e8acd155e 0xf3c1e882d518ca)) (q (w 0x10c0d584db090a 0x233448b8b38827f 0xe7461080f682ef 0x12144b487eb18ca) (w 0x247c31f862702ee 0x10c09f8879122a 0x109c25d85148087 0x1fb418884f509f6))))) (q (q (q (q (w 0x5a40b889671096 0x2764347816702de 0x20bc33e81ab05ba 0x18a46a288f111d2) (w 0x2a6c41b413f899a 0x2abc153800505ba 0x1c043c0858d0b42 0x3594146828b0dce)) (q (w 0x272468b87530e9e 0x162ad81ab0886 0x5c427d842d0fe5 0x87416e89d902ce) (w 0x12141ee883711d6 0x1334208867d000a 0x1c640748cd8800b 0xb740b7832101e2))) (q (q (w 0x9c433e855504ba 0x233448d8915106a 0x10c09f8005122e 0x16016805502ae) (w 0x10e3298b1d0fd5 0x1424406863f031a 0x4fe24e86291a8a 0x18fc0c68b010fd5)) (q (w 0x12744758929102a 0xf94580837a82af 0x127447a881f031a 0x16740a9851082e3) (w 0x6344c4863f0ca6 0x276c3f5858b1602 0x4fc0ab81710c7e 0x14068896700aa)))) (q (q (q (w 0x4fe016849d099a 0x128c1448a13133d 0x28b427a863505aa 0x6ac33e818d07ca) (w 0x35143428739101a 0x127406880bb0c52 0xff447541538cba 0x251460a4157893a)) (q (w 0x18d414588e282ef 0x16843298a9b1076 0x1a440bb858d0b3a 0x13fc2de88ff039a) (w 0x1044138855b0cfa 0x23a210ec0030356 0x54c0ab821d0806 0x15424e813f0cba))) (q (q (w 0x3444b380c501b2 0xb601684cd000a 0xc01682bf1505 0x15400280d701b2) (w 0xb0407c8126800b 0x1c043db84c70546 0x1d4c3a581af0e1a 0x227c24284431392)) (q (w 0x40467e84ff1122 0x30944d2402d8512 0xe8418581190d3e 0xb432b87eb1496) (w 0x3cc40280ff108a 0x217c453863f0c4e 0x226c6de889d16de 0x22742a687cd112a)))))) (q (q (q (q (q (w 0x224444f88951b7a 0xb645186811136 0xb60168d77104d 0x32c209fc6291a89) (w 0xef458083110976 0x211210ec49d0306 0xdee10e82bf81fe 0x61c60f43cf88ca)) (q (w 0x201407f884507a3 0x4fc232863f01e6 0x104c25f84f287bb 0x18dc07c87ca87fb) (w 0xbf408080bf0b8e 0xf74453867d0512 0x15341e7882705ba 0x226409f889d09fe))) (q (q (w 0x224444f8895005a 0x3402016c89b1146 0x8c46588a4b0616 0x189c42f8497093e) (w 0xe8408c8144817f 0x2fc32987eb0796 0x1b2205fc63f0c4e 0x2fc453895105fa)) (q (w 0x1a0407f8845028e 0xa244138891113e 0x2fe451889b0a9a 0x2c04188810f0fd5) (w 0x2fc44c818d093a 0x22745b781011786 0x20146d688271906 0xb405d80d101ae)))) (q (q (q (w 0x15400288951122 0x2e6450e8b82800b 0x2e8c5078444805b 0x1a4462340bf867e) (w 0x2abc5498a48821f 0x332a08cc2f9038a 0xa8450889c30e32 0x9c40808691188e)) (q (w 0x51e08c82890356 0x8c600180c501b2 0x51a1e7c6df19b5 0x12ac2ad81ab005a) (w 0x51e06c80c50006 0x1f921eec7190631 0xbf44228b510662 0x94c375440381fe))) (q (q (w 0x94e66e85b10786 0x24e4202c57f1bb9 0x8cc4dc441191e2 0xd7420bc211079a) (w 0x196c32086430b66 0xb5416d82d70cae 0x223447089330e5a 0x29c438c44db8a0e)) (q (w 0x1cb419083250a23 0x17fe3218d368a5f 0x136c2ce87ab0fd1 0x94c07c86531b3a) (w 0x404242848b090e 0x18cc1448b390c2a 0x207c494846b0aaa 0x9c428389330a12))))) (q (q (q (q (w 0x136e2bf80030d02 0x5cc50b8b470ff9 0x15fc313863308d6 0x270c07e81f48cdb) (w 0xc8411987ff0e32 0x1ff416a8a4b168e 0x2d6c242848d0cae 0x11ac40b88030cda)) (q (w 0x136c31f86270c66 0xc34082710afe 0x2e2207ec4111b52 0x4044e480f90352) (w 0xfec1448b3908a2 0x26144a5876d09b2 0x23b434084430e96 0x155407c836e87f7))) (q (q (w 0x252c56688eb08a2 0x212c37b86fd152a 0xa2407f81010546 0x195c41782d51496) (w 0x18fc1fd8485091a 0x141c07e886d11ea 0x306a07ec4110006 0x195c37a871905aa)) (q (w 0x121424584d11b42 0xa2459c81010c2a 0x207c494846b0c66 0xc28389330a12) (w 0x37742bf84a50952 0x292c4ce436f8afe 0x28fc6bb85b3105e 0x212c3138c0b0616)))) (q (q (q (w 0x12b41b7886d11ea 0x1a046d480fd0946 0x28646b540fd8822 0x2d1437e8333159a) (w 0x121432b82d50546 0x155459c81cb0512 0x185431387451266 0xdbe138857f0c66)) (q (w 0x16cc07f8d5b1095 0x23ac59c84850ca6 0x18fc31389db0ad2 0x23b443688e711ea) (w 0x36a4001896706de 0x1402a841101fa 0x3c4074852e81fb 0x1d44d0877886df))) (q (q (w 0x216c0bf811100fa 0x18cc07f86190c36 0x207c420857f08d6 0x15fc6ef43fb91ea) (w 0x16c424f86528823 0x130c2628ca889b7 0x212c0bf84db151e 0x1044436880d105e)) (q (w 0x18fc06b80d101fe 0x34405d83fb0c4e 0x3f607e800501ae 0x189c31980f31b59) (w 0x3f444a88a70afe 0x320449240fd800a 0xb6c32b863503f6 0xfee46c867f05aa))))))) (q (q (q (q (q (q (w 0x1d5c3b687411779 0xdbc66c825b04ca 0x24ac46c84e707f6 0x36fc24584850d4a) (w 0x5e407480f10cfe 0x1bd441d43fb8956 0x7ec33186671792 0x5e433f84e71732)) (q (w 0xb5416d86570c6a 0x3c4074827106de 0xfec35284850916 0x19fc25581791b7e) (w 0x367438241fb8006 0x40452480f907f7 0x249414482fd0396 0x14be001873909cf))) (q (q (w 0x16ec2de8c091029 0x20542aa825c8ccf 0x32ec568425d902e 0x1d4c3a580490e1a) (w 0x110c3a8896f0626 0xb5416b8657090a 0xf72024c0030cfe 0xa2417e81011b3a)) (q (w 0x9c402480030cfe 0x11ac319861501f2 0x7ec2978dbd04ba 0x32c20fdc57f0a0e) (w 0x190432185b3082e 0xb6c16b86570cb6 0x97642f889f05aa 0xc6c27082f70c59)))) (q (q (q (w 0x98c13687190eda 0x337412e836f19b2 0x121424580f101d2 0x141c0bc8dbf0d4a) (w 0x227c001867f0956 0x2fec6d287d084bb 0x320c44e82fd0202 0x7ec451825d100a)) (q (w 0x19fc25585070afe 0x18d402441fb8006 0x1c643e88319133e 0xbf408080f91b3a) (w 0xc33f84ab0512 0x7ec44a88f104e2 0xc27340498a0e 0x12146688b3883f7))) (q (q (w 0xb5416e86571bc6 0x33641ab425d8c2a 0xc401c8c2c8627 0x1c646b581bf0642) (w 0xa8c5a289c30666 0x19f40808313051a 0xaec30b81fb04e2 0x15fc3198a0904ba)) (q (w 0xc628380490006 0xb7431a8a39105d 0x1f4418c899f05aa 0x40407c8d9d0e32) (w 0xf7201cc2fd0512 0x4044178d9d05ba 0xe425183bd01f2 0xa2407f82fd1096))))) (q (q (q (q (w 0x23c447382710cfa 0x36a400189670062 0x1407e80490a0e 0x148c658403180aa) (w 0x3fc42281870156 0xaec30a861904a6 0x22642bf846515b6 0x1540248031112a)) (q (w 0x1fda018c0fd000a 0x253c19887170df6 0x215c23582fd18f2 0x33cc39c8009124a) (w 0x34400180bb1256 0x30ec3ec40398cfe 0x12633388150cd2 0x1f7c3f089a10f79))) (q (q (w 0x186c03f807d00ea 0x46c31981110c32 0xbf45a8804908d6 0x35c05d8dbd01fe) (w 0x15fc33f84ab01a2 0x19a42e1835a8093 0x252c4ae8c791482 0x2f0c38b872f129e)) (q (w 0x1d617e81010632 0x297201cc0490071 0x17140e286690e0e 0xbf40808691188e) (w 0x12ac00180c501b2 0x9c403a88ed0cfe 0x12ac001803911e2 0x36b420140398cfe)))) (q (q (q (w 0xe444a88a3100a 0x34405d84ab0cfe 0x13d425d877a8073 0x63426d885707fa) (w 0x243c41e80ff093a 0x1262bf86330c2a 0x1d9c48489f3106d 0x44403e81bf070e)) (q (w 0x282407f82fd13c2 0x15fc31982bb0c2e 0x2a4c66340758cfa 0x15540808c7919a2) (w 0xb6c16b8de30cae 0xa8208dc2d5053e 0x14044e18bab15a2 0x1a444a7895d1976))) (q (q (w 0xc6408087170e32 0x1d414482fd0236 0xaec02482710cfa 0x15fc3198a090c2a) (w 0x36406b80bb0a0e 0xe40688003018a 0x22641bd88268093 0x12601c80d70092)) (q (w 0xfd417e84a31361 0x13ec2aa85bd09ea 0x23ac138867d031a 0x239c406882f04d2) (w 0x2b9c024889511e2 0x34406b803912ce 0x3f400280550062 0xc664b8c08800b)))))) (q (q (q (q (q (w 0x2f043e884d50d0d 0x15542de8bfb1362 0xecc2d2403984e2 0x1d605185f50093) (w 0x3f640a81670061 0x5cc389870d0585 0x2d6c2e087530e96 0x84c2428afb0886)) (q (w 0x267436a86570b3a 0x46e340863f05aa 0x404221820f1969 0x26143bf80f9127e) (w 0xc6438b87191296 0x2c8432941fb89fe 0x2bec3c4859d130a 0xbcc34f85bb0a8e))) (q (q (w 0x13fc0e5811b03f6 0x3cc4038c83116a 0x18fc13888a9116e 0x22cc2ad86810c4e) (w 0x134c051411b9176 0x1d3c39087af063e 0x308424284430ea6 0x211c2dd82f30616)) (q (w 0x128c2568a291816 0x9c445688630236 0x1a0445f86270c7e 0x46e45d88b30ab6) (w 0x34044418d6f0cad 0xc8417982d51816 0x5e4313863f1912 0x15fc60e863284a7)))) (q (q (q (w 0x189c02a88ad0236 0x46e002888f117e 0x14c41078b9f03d5 0x28dc12ec0f90202) (w 0x253c4f282c30efe 0xc6438b87190e36 0xa360e584ff04e2 0x104c25e89f510d1)) (q (w 0x1b544b482071ac6 0xb0e3138adb08ca 0x30fc189c46507a1 0x22fc31f82bb06af) (w 0x15408d88b1027e 0x2cfa08dc005115a 0x137427084870b36 0x94c067871f0ee6))) (q (q (w 0x22a445b825382f2 0xcc4423436f8d02 0x12145fc80ff0fce 0x18fc4ce86570b3a) (w 0x1ab406d43878d02 0x1e4409286f10dce 0x2bec5928c650b42 0x340434f85bb0bca)) (q (w 0xa3417982f905ea 0x13fc0e5838705aa 0x201c4d48c83116a 0x22dc456855b06de) (w 0x2ec31382711152 0x201a06dc8bb0d02 0x15fc31989a904a6 0x22dc45680db1166))))) (q (q (q (q (w 0x1a0431382711152 0xb541c340db9176 0x26a464188b5051a 0x22dc456855b0576) (w 0x22ec34080bb1152 0x36c2518c0b05e6 0x15444788bf0236 0x101445940db800a)) (q (w 0x1445f88ad01b6 0x94e076884681b7 0x18fc4038a831b1a 0x4fc31f8357027e) (w 0x22fc08d80db1162 0x36e00288ad00aa 0x320c45a82fd0071 0x19f445680f3100e))) (q (q (w 0x1f9a08dc4ab1176 0x15544238d1f0662 0x320c44088b505c6 0x2ec07988071352) (w 0x19f413888ad0236 0x11e208dc4ab1176 0xa3616c87d90c22 0x19f417e81cb0cd2)) (q (w 0x223c09f88b50aaa 0xaec0c38d5e85b3 0x119416c84b7108e 0x22c409f88811162) (w 0x22ec45680db0236 0x16002888f00aa 0x4244928bf30d65 0x11b40bc806b15ce)))) (q (q (q (w 0x36e266836b1036 0x136c54784c30ef5 0x3fc6bb8857107a 0x2824604810d0bba) (w 0x46e31f88850ad2 0xcec32b82d50cb1 0x32fc4ad8445090a 0x1d6c38089850f1a)) (q (w 0xd3c49e875f0eae 0x36c08d89250aae 0x24ac46c89390c7e 0x250a06dcdb71236) (w 0x256a16cc17900d6 0x1c044c282d313de 0x1bfa1abc7b50f56 0x194c169848514a6))) (q (q (w 0xd5c2fe859d133a 0x157c6db891f0c7e 0xd5e340840704e2 0x6fc1b7c00b18b1) (w 0x1eac4c284450666 0x140c60485bb0146 0xdac31483570ad2 0xd5e34084070abe)) (q (w 0x24a431f82d30cad 0x252c4ad893d090a 0x1eac3d48701130a 0x1c0465f42d38f6a) (w 0x122c243875f0b4a 0x36dc536893d0b7e 0x214a1c3c6810006 0xbcc185831d02da)))))))) (q (q (q (q (q (q (q (w 0x267434f82d51496 0x1d14494883710fa 0x17ec2ce85bb070e 0x1d541ab82d30bfa) (w 0x157c203868104e2 0xb540a440db81b6 0x24e408d891b0536 0x5261798c788237)) (q (w 0x1d7c38685571302 0x46c49282d3927a 0x46e49c8cf30c4e 0x1a0448f89330461) (w 0x13645a48d0c863b 0x1db43d5870307ee 0xa6c16a87c70e66 0x101c2af80030672))) (q (q (w 0x292a1abc2710d02 0xf465168387952a 0x30040b3848510a2 0xf7643c84e109b2) (w 0x16ec4ce87110d3d 0x17f42fd84038b3a 0x1ddc3b887210f5e 0xc741ab883507ba)) (q (w 0x101c2af80d70176 0xf7631482710d02 0x317459e859303b5 0x1c0c1fb83751786) (w 0x288c3b984d9087a 0x28c3d587ad0f66 0xf742838c090b76 0x1a04203855f0006)))) (q (q (q (w 0xd5c169891487bb 0xf742af898d0c4e 0x24f421e8d7885a7 0xd5e2038a6d069e) (w 0x16742428c7d0bf9 0xfde31f899d0cae 0x302c68084c30f45 0x214c1fb8a4b0616)) (q (w 0x21f431f84db01fe 0xd5c3a28929106e 0x1a0413883dd05a6 0x35c08d855f080e) (w 0x16cc48d40db81b6 0x20f4176829b133a 0x302c1858d77147e 0x221449c88570c4e))) (q (q (w 0x325a08dc4ad0946 0x2b9c604846d02fe 0x133448f8841166a 0xc7c268895a85a7) (w 0x1ed43d58721130a 0x302c2dd82f30146 0x36dc16982ed9452 0x9c42af84a306d6)) (q (w 0x46c34084070eaa 0x141c16943dd8c52 0x101c3aa836b063a 0xb4e1ee811b0d02) (w 0x245c42a85b3147d 0x7c402d8c6b10fe 0xa7c540843f133a 0xc7c18c84d105aa))))) (q (q (q (q (w 0x1eac39086e7130a 0xbcc18ec0a30f6a 0x28a460585bb0bbe 0xf74062800305a6) (w 0x129425484a30c52 0x1a04203855f095a 0x1112169c11b04e2 0x24a46a081011a72)) (q (w 0x129425488e11266 0xbb21eec4070abe 0x157c25183dd0c4e 0xbb61388681080e) (w 0x35040808bc31afd 0x24cc4948003018a 0xc721eec4a50952 0x302c2dd82f304aa))) (q (q (w 0xc1ee86271452 0x9c416982ed018a 0x46c2af84070d02 0x128c25484a5095a) (w 0xe1c32b40db81b6 0x300424288450237 0xb4e31f885f09b2 0x101c2ac83391b31)) (q (w 0x1dbc511876d130a 0x32c45258dc085db 0x302426d85dd0bbe 0x227c16982ed1136) (w 0x209c31f889110be 0xb4e34084070eaa 0x9b42df828b1371 0x17f42f982a30466)))) (q (q (q (w 0x1ebc2ce82d51496 0x1d6c32986570e02 0x121424584870ebe 0x29b449e855306ae) (w 0x217c44f82d3113a 0x1d54413863f1122 0x2272169c681080e 0x32c444d85dd0482)) (q (w 0x220c4ce84970b66 0x95451f8a4b1842 0x12b45148c0b108a 0x1d5441382d30946) (w 0x101c340863f0c4e 0x36c42f88a3114e 0x9061cc8ae681b7 0x1faa169cdb71236))) (q (q (w 0x2b9c021431d8782 0x20f4234849d031a 0xb4c1abc0d719e6 0x36c49c890f0c7e) (w 0x36dc120891e85a7 0x1ccc58d87fa870f 0xb541ae87c7084e 0x28b448f88930c82)) (q (w 0xc4457383e509f6 0x2104234849d031a 0x2ec06880d7103e 0x36c1b58913070e) (w 0x328a1c3c2d30abe 0xf7643c8b6100f2 0x256c24280791841 0x214437f8aef13be)))))) (q (q (q (q (q (w 0x20d414480ff189e 0x18a4483887907ba 0x1a6a1eecdb70c7e 0x67c007886b068a) (w 0x37045e6400f8ad2 0x136c0078b611496 0x231c2ef85dd0c7e 0x17da007c5690a06)) (q (w 0x301c228859d06da 0x1bf4199894b0f5e 0xa246278b450dee 0x3c1cc883305ba) (w 0x15a428188c70b76 0x157c1b583dd15ce 0x3fc42743dd84e2 0xa6c5258a95080b))) (q (q (w 0x13ea20bc90710ea 0x1cd4268c469031a 0x127432987eb0782 0xf06068863f082e) (w 0x3fc0f889e111ad 0xa6c16a87c70dbe 0x20cc23481ab0672 0x2ec1e08a83106a)) (q (w 0x11a4419441781ae 0x2b9c00784d39506 0xdac1ee80d7082e 0xb4c138855f01b6) (w 0x2d3461042d3870e 0x721eec90710f2 0x209461084930932 0x36dc06b83c11066)))) (q (q (q (w 0x256a00ec63f07ba 0x308424282891ae6 0xe6443a88330783 0x28a42ef8c0b0c7e) (w 0xdac0078ae70c52 0xe6406b84d28733 0x177c00e8ae7001e 0x128c5148c0b0bba)) (q (w 0xdac314838705a6 0x1344420401d81b6 0x35c24283f5103e 0x36dc5178aad01a2) (w 0xdac48f88930356 0x17fc32d42d38abe 0x2a6a1c3ca4b0cae 0x2b7c07487cf05ae))) (q (q (w 0x32fc373827101e2 0x111419d875f0e02 0xd3c2288757130a 0xa8c07c810e8733) (w 0x111419d82890202 0x1d7c3ab8701130a 0xd3c49988e108a2 0x207c2348bae87bb)) (q (w 0x8cc1ee84a301e6 0xb4c446849d070e 0x7449480db1226 0x1e3429a42d39272) (w 0xf743ad85c1038e 0xf761a7855f08a2 0x71c35a89c305c1 0x5bc35c810901e2))))) (q (q (q (q (w 0x71e16e827100d6 0x3fc59c897b10b5 0x207c234893311c2 0x21041ee84a3038e) (w 0x244c49988e105a6 0x24e400e892901b6 0xb4e3738470838f 0x128c228875f0222)) (q (w 0x63424e84f50396 0x35c40f884108d2 0xd3c0e380bb01a2 0x24a4489855f04e2) (w 0x71e00e80db1272 0x1e4170c0ff10ad 0xf76442890f16c2 0x1f3c02d81cd03dd))) (q (q (w 0xe1c32b823305aa 0x261465f895b090a 0x1d7c3ab86e70e02 0x30842428b38882f) (w 0x128c5148c0b04aa 0x24241a7841708a2 0x241c46488751216 0x11c66db86270c7e)) (q (w 0x1e440980ed10a1 0x21e44ed8b6108d2 0x3cc40144d38b16 0x21541cc885289ab) (w 0x1142076c0ed1092 0x205c40a834f082e 0x8cc03c80ed0006 0x9c42af84d516c2)))) (q (q (q (w 0xcbc63d40ed8c7e 0x21a428c84b90036 0x6344ed8c030622 0x1274329862708d2) (w 0x18fc26d8a3905ce 0xe9c00c8b6085cf 0x28a460582cf04aa 0x134c17380ed0946)) (q (w 0xf742af827108e2 0x36dc313863f06d6 0x313c19d82088033 0x1c04538878d197e) (w 0x3b63af87570eb6 0xe741d384a11841 0x28a460582cf04aa 0xd3c07684510946))) (q (q (w 0x242c41989090abe 0x18fc48788c910ea 0x340407b40ed8c4e 0x20dc43e83c081ef) (w 0x1d7c3868c788413 0xbcc104834f08a2 0xe66313863f01ee 0x1d2c4a58b330ced)) (q (w 0x31944b4848512b6 0x3b6076839900f2 0x25a45c582c705dd 0x31e410443998c7e) (w 0x12144ad87530e1a 0xbcc12a839d0732 0x128c5148c0b059e 0x189c31f801901da))))))) (q (q (q (q (q (q (w 0x3b663587308033 0x7342ce85f707f2 0x11bc24b85350ca6 0x340434f8bcd0b76) (w 0x1ebc48384db0292 0x252c38681350f1a 0x18fc3af87570eb6 0x9c42af890b0c4e)) (q (w 0x101209ac34f121e 0x267448385b3147e 0xb3c2f18a4b0536 0x4d459984a31452) (w 0x189c31f88751212 0x4d600180c501ae 0x1caa0e6c0ff19d1 0x276a104c13501a2))) (q (q (w 0x82423482e70b16 0x4d600c836b026a 0x13044fa8d971451 0x11a407f88210413) (w 0x35c09a8a831066 0x71c31f86270032 0xafa00cc0db003a 0x7642f8b6100f2)) (q (w 0x2b9c44d82891b09 0xb74079880508d2 0x7644c801d104e 0x11a407f82091089) (w 0x226400e80f3100a 0x229c313863f01b6 0xc74329401d8032 0x12741738042826b)))) (q (q (q (w 0x20144138469031a 0x18fc00e80d101ae 0x36c00c88a71132 0x246c20382d88033) (w 0xdac2368ae71026 0x10e2ce87ba803b 0x26c407c85c318d5 0x121c17e89730202)) (q (w 0x246c4c3840704e2 0x12ac6db8a25122e 0xbf44d840db8006 0xb842af840704e2) (w 0x30242dd810d0062 0x12ac32e879515ce 0x36dc00e80db038f 0x76255865d0f2a))) (q (q (w 0x289448a86ef1235 0x65431a89ba81b7 0xe1c65f82331902 0x122c24387010fae) (w 0x25bc3af8a55090a 0x24ac492834f127a 0x1a420cac4ab110a 0x40462380f90676)) (q (w 0xe1c119808712e6 0x360c242892110fa 0xc0ca89870abe 0x21e6db84ab01b6) (w 0x20f441b855f1b05 0x1e546b8801d010e 0xf34681401d8cba 0x29741b386d10e0a))))) (q (q (q (q (w 0x70c1a4805301f2 0x213c64b85410a7e 0x43414480ff0202 0x2b9c2b4850308da) (w 0x19741b585270c52 0x21e483890b1192 0x1c043d78cbf00e9 0x1d613887530e9e)) (q (w 0x157c0438ca71211 0x7448788c91216 0x36dc00c865d0f2a 0x21e1a281be803b) (w 0xb5435141958016 0x4045a580f902aa 0xf9414486350c82 0x6340018ae70622))) (q (q (w 0x197424e82bb08d2 0x149c00e8db70032 0xbf464e8c4e8537 0x9c416cc67d0512) (w 0xb8641a891b05ba 0xe662d9842312a5 0x6414d824105c1 0x2db214dc01d1b6e)) (q (w 0x1d625a84b300ea 0x246c2de867d01b6 0x289448a8917119a 0x252c59940db9b6e) (w 0x7d424886f70966 0x4dc623876312b6 0xcd419d8691150e 0x8cc4db80f101d2)))) (q (q (q (w 0xe1c2ab834f00d6 0x24ac46c89251036 0x4de09280db110a 0x1112078c0f11895) (w 0x277c22887bb06da 0x1bf437f894b0f5e 0xb542ce81f50dee 0x23442af8de30ca6)) (q (w 0x26cc49041f59242 0xb862c785911692 0x20542de80750ddd 0x19f417080f30006) (w 0x36dc09b855f04e2 0x1d62668125093a 0xa240e584790ebd 0x1f4209bc9251666))) (q (q (w 0x18d4222899f1a06 0x3e40fa85c30b9a 0xa2417e82331362 0xb84377887d070e) (w 0x157c138867d0202 0x13d41fa84a3026e 0x11a40c684d10006 0x49424e80db00ea)) (q (w 0x313a03ac4cd1b6e 0xd3c14486610dee 0x36e492883d0aae 0x7d641b8289189d) (w 0x7d416e82fd1939 0xb8465381f5906e 0x36c2af82710cfa 0x7414d80750006)))))) (q (q (q (q (q (w 0x33d200ec0191b6e 0x205c2af8ae7135a 0xdac6798ceb08da 0x333a03ac0d10006) (w 0x33e416a869d079a 0x144c308860d0542 0x42c3eb86ff0f06 0x246c0bf81ab0672)) (q (w 0x240e38857144a 0x2ec495890f0956 0x19743ca800301ae 0xa2466040098a4e) (w 0x1dac1a88985087e 0xc22d898b0eda 0x1c0c4a68a4081b7 0x353c1cd8bc306a2))) (q (q (w 0x36c21e848b090e 0xc0a3891701b7 0xf64533410b8abe 0x8c214dc34b07f2) (w 0x1e5408589071216 0xec2004c0090cba 0x14c1b381d907d6 0x213c64b85410a7e)) (q (w 0x140c0e3810d01fe 0x19741b58ae70ad2 0x51c41a410b8c52 0x42c0048833107a) (w 0x1e5400e80d700ea 0x4da004c0190cba 0x36a03ac90f0956 0x157c13882e10006)))) (q (q (q (w 0x198408080ec81b7 0xd3c37784b50966 0xb8406d890901db 0x2403a855f04e2) (w 0x35c00c865d0f2a 0x2600e8003018a 0x2c7a03ac67d0461 0x109c3e387f70e66)) (q (w 0x28b41fa877b05aa 0x63419c84d10622 0x20f448d8641093a 0x2b9c06b80bb06ae) (w 0x36e2348a090a96 0x19f40d5802d00e9 0xbf43fa899e805b 0x28b431a84a305aa))) (q (q (w 0x12740c683e509ea 0x19f413880bb0cba 0x20e403a88348217 0x11a457380db0216) (w 0x7406b80190576 0x19843d440758012 0x60c27b83f50146 0x1bbc25184b719d2)) (q (w 0x19f424e834f0b7a 0x33cc54188150abe 0x63459840db81a2 0x42e41e8137093a) (w 0x16743db86350ca5 0x311c18c8ab70e2e 0xa2417e83290466 0x24545e18691070e))))) (q (q (q (q (w 0x1bbc080802d10fa 0x134427a83f50946 0x31406c849d031a 0x9c417084690006) (w 0x20da016c55f0cfa 0x19f4170802d01da 0x11a4085855f04e2 0x24266807501b6)) (q (w 0x7406b80c50006 0xedc03640098032 0x1d4c35482990e02 0x111453f8b3d0082) (w 0xce4176829b157e 0x121c255867d0ab2 0xc415f401d930e 0xb644d8ae7021a))) (q (q (w 0x227c32e8899003a 0x7608288a31122 0x2b9c2a586cb1135 0x7426684691412) (w 0x224429382bb020a 0x6400488a30cfa 0x154c14e8ca6803b 0x227c00e889d069e)) (q (w 0x24451867d1122 0x15644d6401d8032 0x227c32e8899005a 0x34440288a31122) (w 0x128c080840a805b 0x152c14480ff0c6a 0x282457383e509ea 0x1334234849d031a)))) (q (q (q (w 0x224432e8527005a 0x31406c88a30cfa 0x35c41380d1100a 0x11a424e8bae805b) (w 0x360c37788990946 0x209c016889d0aa6 0x7406880d7100a 0x6400488a30cfa)) (q (w 0xf642e18afc8013 0x133c574401987f2 0x1144051834906e2 0x1f5437387590f5e) (w 0x157c5c087d90fa6 0x98c623401d84e2 0x28c20187ba805b 0x1d4c3a787210f5e))) (q (q (w 0x2bc2020c62704e2 0x5cc414406d8a0e 0x218c1fb84e11496 0x5cc18f40758d02) (w 0x302c54782f31052 0x3fc42380750946 0x1ed43d987210ee6 0x16ec2ef80a3021a)) (q (w 0x218c5738c0908da 0x1d634084cd04e2 0x12143d7804312bd 0x157c2288a6d0eb6) (w 0xdac4168681080e 0x27944154043916a 0x3b605187a901b7 0x10c2518a290b76))))))))) (q (q (q (q (q (q (q (w 0x157c1b588b5105a 0x1a0420388bf0c4e 0x10403a8af08087 0x1a04203855f06d6) (w 0x211a085c8bf0086 0x4de23480ff0412 0x189c31f80f3100e 0x358a0a3c8b1117e)) (q (w 0x34cc4fa8a2907c6 0x71e23486270982 0x201c3f38191187e 0x1d3c39b80f31636) (w 0x157c283833900da 0x82645888bf1176 0x302c57487e306cd 0x257c61081c30b62))) (q (q (w 0x177c0b78d630d72 0x11a446388070bba 0x2b9c2b485031052 0x51c10488b3001e) (w 0x218c1b5810b1162 0x18fc44788bb04e2 0x1540028009117e 0x292c2ef80a6801f)) (q (w 0x20a41ce83a10796 0x12344af86570fd6 0x1d44598a81090a 0x157c431836b0082) (w 0x133445f86270c7e 0x22ec0218681080e 0x2d8403c82528087 0x1d643188071506)))) (q (q (q (w 0x1d461f8187038d 0x11a457340a78a0e 0x4dc03a410b80ea 0x22c405388b30216) (w 0x189c00780bb0086 0x2444788bf0c7e 0x2daa007c00500aa 0x1eec2e285a11076)) (q (w 0x25743d7876d09be 0x1d2c3a789850dea 0x346c036848b090e 0x157c00c88a9116e) (w 0x101c255867d04e2 0x16ec17e84388087 0x10c03ac8b31812 0x4f4255867d04e2))) (q (q (w 0x10e45d855f099a 0x32e4053ca7911a5 0x346c2468b670046 0x9c42af88a90672) (w 0x19f4138804300ea 0x157c266813d0956 0x20ec1eb40439176 0x1a44227859b07fe)) (q (w 0x221c546820d01d2 0x19f4138806b017e 0x1d619c855f0e06 0x13d427c841b1ac5) (w 0xc6416a81551a12 0x64407f82fd108e 0x1f9c03a880708d2 0x1b9c4ae87371636))))) (q (q (q (q (w 0x1d4c3a5874f0e42 0x22a445b833900da 0x1b633e82710abe 0x22ca03ac49d070d) (w 0x22ec03680bf8482 0x2444780431162 0x319c3738cb880db 0x17bc1be8cb70e76)) (q (w 0x126468440e98672 0x61c23484fb1b4e 0x44402b80e88217 0x42c1fa80bb0202) (w 0x11a407f8847030e 0x22a445b80f3100e 0x19f4138855f0032 0x2fc02188b11176))) (q (q (w 0x223c02188b100da 0x22dc078406d8012 0x20b445d855f1152 0xfd407640bf86d6) (w 0x329405140ed8216 0x62424e84f707ea 0x2be405f87e71506 0x12cc42380ed100e)) (q (w 0x20b437784a3096e 0x22c40368881116a 0x3c33e80190086 0x22ec447855f04e2) (w 0x154002836b0012 0x255c5878bc08013 0xcba007c4ab0cfa 0xa8a021c0b708fe)))) (q (q (q (w 0x15614482fd193a 0x27404c82571941 0x26601b8b5e80db 0x293a05bc56f1b25) (w 0x15bc36040bf8aa2 0x4de00186aa81e3 0x8e209ec3250c25 0x19fc51041478006)) (q (w 0x8261938b88838f 0x7f2106c55f1635 0xc9c65541fd88c2 0x8e622a8b588463) (w 0x2d42120c5dd061d 0x163464342538d02 0x1b6127806c8533 0x23fa14ec67b0871))) (q (q (w 0x20405742e18aa2 0xbb6315873c815f 0x5da187c4671821 0x6ac10b41778a9a) (w 0xd4619383d6842f 0xf6a1abc57f168d 0x1554076436d9692 0xa1619c828481db)) (q (w 0x7e21a8cb9906a1 0x3cc40f41f98b0e 0x1a321c3c2b706e3 0xd7c05a80b71b36) (w 0x6846e684c9082a 0x276c4218c4108da 0x2d6441863f0ada 0x2d21d8c0f30e71)))))) (q (q (q (q (q (w 0x18fc620865708ea 0x92459d8b70816b 0x68405a8a33049a 0x17444218c5708da) (w 0xec415b856d13b6 0x4fc079880c816b 0x28a205ac2b7016a 0x3fc2ee87ff098a)) (q (w 0xec631480f30a2a 0xec21e0c0f31021 0xadc17587251106 0x1ff40b98ad68763) (w 0xf04138868101e6 0x128423a8ad505e6 0x18fc4418657090a 0x28cc54a87fe8797))) (q (q (w 0xf5e079880301fe 0xadc1d883cb8796 0x337c61043b18c52 0xadc40643d995aa) (w 0xec409f80f307b7 0x2d0a05ac387016a 0x6c00883ab065a 0x140c39284db002e)) (q (w 0x67c16682108037 0x11d423b8ad510d6 0x18a444186570942 0x140c46385df0c7e) (w 0xadc62983d70ad2 0x32a20cfc5690a06 0x28cc4b488830926 0x6c0cf813f10da)))) (q (q (q (w 0x18fc46385dd0bbe 0x2d42b48503070e 0x3cc402401b8c52 0x6c0cfc2b7016b) (w 0x15b4079881a8037 0xcb6314846d0c66 0x15b44ed80d31b91 0x204c40d83390aba)) (q (w 0xdac19680f31006 0x1a0402040d3856e 0x204c62a8c13080e 0x4944df848501e6) (w 0x34c2af863f052e 0xcb631483ca8083 0xcb4079876105d9 0x10615b80d30082))) (q (q (w 0x200c1768a331b8d 0xadc2ef846d01e6 0x15a42818ae7118e 0x6c1b583870082) (w 0x1d0a00dc009033e 0x194c18884f50b62 0x154413d891a8083 0x28cc44140d38aaa)) (q (w 0x1314261830b0f62 0x16ec514869f04f7 0x279407f85470ffe 0xcb640186270e96) (w 0x121424689bf0ff9 0xeac19684428757 0x10843d8432d8c7e 0x1ffc40d84c50986))))) (q (q (q (q (w 0x200c5ad80ff0d02 0xec6251863f0756 0xd0c44182ab0a49 0x130c3d843cb8b62) (w 0x362c2f643d7898a 0x204c4c4866d0762 0x200c4068627065a 0x33dc3c0825c8763)) (q (w 0x1d2c3a786e713ca 0x97627f81cb0ea6 0x110c242876112f1 0x160c40d827104ba) (w 0x2b6c4ed881301a6 0x205c1d8881112ce 0xc079880d102a 0x6c1c380b50c4e))) (q (q (w 0x34e00482b70012 0x362a1d8c2b71029 0x200c3ff881304f6 0x2baa13dc627065a) (w 0xadc13d432d92da 0x155c313898101fe 0xadc409427b8762 0xfde2608d8a87bb)) (q (w 0xfe640188110ffe 0xfe2201c78d1055 0x9ec1ee80ff056e 0x3cc1d881cb065a) (w 0x34c0cf83870c4e 0x2c4200dc0090036 0xf52069c5a7149a 0x9ee28f871d0b3a)))) (q (q (q (w 0xf843208343018d 0x169c06980f1180e 0x3c628185730c52 0x182c301824b0421) (w 0x264439285148497 0x2cfc2e189b0870f 0xe1c40d82710ab6 0xcfc34a8b3d079a)) (q (w 0x110c22287fd090e 0x19fc25588170472 0x59c138800e870f 0x30240788c971036) (w 0x1ffc1c388130a06 0x2e407f810101f2 0x15cc09f82b71022 0xbf4001865d0c52))) (q (q (w 0xa3c1608a2a801f 0x6b40d386910de2 0x9642ce81fb0142 0x16ec2e486090c06) (w 0x19fc08080f91116 0x13fc0e582fd0956 0x1ec420a88110aa2 0xadc40a88171026)) (q (w 0x69e2c189910e4a 0x11944fc86150c65 0x13ca0d3c583034e 0x49a0fdc4bb0926) (w 0x2c941078c950b92 0x279467b8781062e 0x1d2c3a7826f0e42 0x62422187dd0ea6))))))) (q (q (q (q (q (q (w 0xff4055848502ce 0x3e43ff81fb0f62 0x13fc0e5881701fe 0x108417e85510202) (w 0x2044319842b0c2a 0x69c3fe823912ce 0x205440180031026 0x3cc0078583056e)) (q (w 0x92a093c0090036 0x1ec430e841518a6 0x264439286550812 0x160c15b880305d6) (w 0x259c61e41a78b4e 0x49c0d387fd0472 0x6c0798583056e 0x154468241278012))) (q (q (w 0x205c409881b1022 0x338c437424b902a 0x2bec22184450dce 0x171c080825d0f22) (w 0x19f443b85bd0406 0x72c27f855104e2 0x205440b88131036 0x61c055420385fa)) (q (w 0x80e15b8202870f 0xe633e84ab0071 0xa362de828d17f5 0x195c2ce84850e99) (w 0x9ec18c43d58caa 0xf5413dc2d50556 0x259c31986150c2e 0x9c433e85bd0072)))) (q (q (q (w 0xadc40a881b0aaa 0x49c101857f05fa 0x6c00180f3001e 0x2407983db0012) (w 0xf82007c009033e 0xe62d380830556 0x2052093c1e515d5 0x20445e781e594e6)) (q (w 0xadc101c36b08da 0x2cf4031869487ab 0x204c19c8d1b157e 0x40407c89b10cce) (w 0x101c2af82710032 0x205c408881b0956 0x19743ca82fd0006 0xfe60318bec87b7))) (q (q (w 0xce455489b707fe 0xffe575874f0e6e 0xa762558c270539 0x1f642a086e71645) (w 0x740d1899f0b76 0xccc6a885210c6e 0x6428185690c52 0x3e408082710abe)) (q (w 0xc640958440803b 0x1f643e88721130a 0xfe2202c6691782 0x25c457b848f0912) (w 0x10142dd853f0692 0xbf408080f9003a 0x6428185690c52 0x354200ec2710abe))))) (q (q (q (q (w 0x17ea1fcc0f90202 0x1d3c3d785f50092 0xc7c16f812b0882 0x1102024c5110632) (w 0x26143d4804906da 0x3e43c489e51aa2 0x286c2de85350966 0x4ae0e5834f0202)) (q (w 0x3cc1ea82b707b5 0x274c0e28b9e85bf 0x183431c8a0d041e 0x322c0cd436d8c1e) (w 0x70c60781ef0b3a 0x16ec29f854309fa 0xdac228866b0692 0x252c3a986e70aba))) (q (q (w 0xf56575874b12ba 0x145c30881e11419 0x1a541cd83b3181e 0xce44db837500c6) (w 0x1cdc3a9870d0aba 0x113c575874f0f02 0x40407c84b3096a 0x182421887dc83c3)) (q (w 0xf542dd825904de 0x4041b681e10cd6 0x1c344ae878101f2 0x2bac3a9874b0e9e) (w 0xbf400183390aba 0x15b431482b7102e 0x78401c881283c3 0xcb201cc36b056e)))) (q (q (q (w 0xadc40a88130396 0x78607982df0072 0x14cc2428ac10f11 0x187427e8333174a) (w 0x14940e5834f0aae 0xadc15588150a3e 0x7842bc85a70106 0xb7c079836b0072)) (q (w 0x12cc22783fe8073 0x3e4080836d133e 0x1d3c386895d0f02 0xce457587530e96) (w 0x204c138867d0032 0x289400188171036 0x78601c80f3056e 0x150429f824d0a79))) (q (q (w 0x196c31185b10b76 0x1ff4175849d00ea 0x200c2818003003a 0x1ffc138855f102e) (w 0x15a415b867d01fe 0x106c3ee401d8c52 0x16742d887c10f62 0x1c940c1865b09ee)) (q (w 0x66a196c2eb093a 0xc7c0f78167005e 0xba1b6c7210dce 0x1cec10687dd0312) (w 0xe741ef809d06da 0x14c1b3868d03b2 0x16ec2a0853f0386 0xfe419687fd0092)))))) (q (q (q (q (q (w 0x1ffc00e84a30966 0x9c433e801901fe 0x314c40b881b0abe 0x18a42b48503056e) (w 0xbf4079800306d6 0x784283803905be 0x19f400c812a803b 0x206c40a855f04e2)) (q (w 0xbe17e8003102e 0x257434a835108a1 0x1c5c08080f91296 0xba024c2fd0632) (w 0x784283801d056e 0x3cc16f84cd0072 0x2400d800f033e 0x6e476801e801f))) (q (q (w 0x35dc31f80ff143d 0x201c40f88031022 0x3c15c862901e6 0x206c2a68812803b) (w 0x1ff43ff8b7906ae 0x35dc313801f01fe 0x203440b8811102a 0x740798807103e)) (q (w 0x6a00ec00f0572 0x280200dc54b0b12 0x1334079881f0c4e 0x7600782b9003a) (w 0x195c32d86431b95 0x176c304402f9496 0xe541214039882a 0xc31d852d0a16)))) (q (q (q (w 0x4ae080867f0956 0x200c00181dd0dc9 0x14a440a419f9026 0x1d5c3cd8a491482) (w 0x7c0958da50e0a 0xc17e81dd102e 0x40433f84ab0512 0xa92095c2b901f2)) (q (w 0x1c044c28d9d1b56 0x36720f0c75f0eae 0x292440d87050a9a 0x11441a4852903f2) (w 0x203400180f903c2 0xa240808817003e 0x59c67887dc83c3 0xb7402a8a6f04ea))) (q (q (w 0xef440d87fd0cfa 0x185c0f084a30a56 0x1ffc09f84251402 0xbf415c880d1022) (w 0x259c095828901fe 0x3c00e80f30256 0x7415c8806803b 0x3c15a800f01e6)) (q (w 0x16342c88d8e803b 0x2ea400f412b803e 0x245c00f41e18a96 0x11b4266880a841b) (w 0x189c00f86330a9e 0xae41b5881f102e 0x784007801d01e6 0xce4575874f0f02))))) (q (q (q (q (w 0x280a0f0c01d001e 0x169c2608cd509de 0x3fc40d87ff0f3a 0x3644266880b0aa6) (w 0x204c313863f0c66 0xdac15c881f1006 0x74079801f0487 0x205a16fc1e1001e)) (q (w 0x3c07982df0572 0x152c2c0820c85bf 0x78600781e105be 0x19e0ba80670211) (w 0x6e60dc82790c15 0x58a106c4310501 0x2c5412a819909d6 0x75404a8d1d0a82))) (q (q (w 0x2560c485030c52 0x4ae2a585810255 0xc40383bb1021 0x6660ee80f30572) (w 0x206c2a980fd1a4d 0x1ff408080f9033e 0x35dc4ee84ab0ffe 0x11b4409881101fe)) (q (w 0xdac15c8807102e 0x664079865d0256 0x3f6007801d03c2 0x12ac33f87d11731) (w 0x164445b890b03b6 0x78407e801f0b26 0x127401740fd801e 0x313c5ea87fd0466)))) (q (q (q (w 0x4041448cfd01f2 0x1c04403880314ba 0x1d4c15c881b0e1a 0x774575854f0ab2) (w 0x2e4a0ccc0f30006 0x169c0418c0705aa 0x297420082a48503 0xd943a9870d0e02)) (q (w 0x3fc28187ff0502 0x201c40988150512 0x256a140c65d0572 0xccc4ef8d13090a) (w 0xb541518b450dfe 0x204c40d82890106 0xa042a9836b100e 0xae440b801f0332))) (w 0xdac0f080f301fa 0xad4007801d0256 0xf801e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,9334863241594842832968),(3,9408979020804116619421),(4,1139509673046245463),(7,139094127206420),(8,119860593524869),(11,119860593524871),(12,2596462900193384024100279580958768),(13,1049431627816165448),(15,761166618121928791),(22,14905478176593420918833),(23,9335137989765186732189),(24,628946084029577266923759198305),(26,98967322140813),(28,8892375592454497632431),(29,125359158239381),(32,42208120934840041785201951633604599934),(33,1728667),(34,572010483016966175),(36,21270224031337644692363546473330507780),(37,549710667148427718203127570580),(42,4722938473011227262996),(44,8412530502476195242009),(47,123159866572825),(50,84628054184646193696636945),(51,10330573038178409807889),(54,74357461319985226751139983),(55,653661659850286218500846436356),(56,178283314408939000453610389508),(57,10603905049),(58,9335083949318437355677),(60,1148557008301318303),(61,62871559003799854209179781),(65,1139543212245450940),(67,5132024103121443053809331965591684),(68,344405636788797412577180640848649682845841),(70,347130055942791821369308422363250263490584),(71,68009789024702986265403524),(73,7305658338148032249991),(74,38552297681425551926923569492082811025),(75,72845418376549429549342860),(76,108313439338637),(77,846818997066093688840629444678),(80,267426484283635801780595769380),(81,111225898279995991730552873),(82,1148557008301424797),(83,735370539327279661443118039048),(85,8302007724501753921695),(87,5131957245894737787974504175272081),(89,9224480046622554079381),(90,92369177993256),(91,1085494517682479270),(92,103069486451798677796880471),(94,14942159953224739758086),(95,13134545706772720951337),(96,38687913894178391631069209),(99,981897982156251301),(105,76473782548157218990866613),(109,15237506058024617820201),(110,8264848494286016135264),(114,98966516703367),(116,5323619865338117396350117630393011178390899766363221695463430),(118,2821350551655207859157314971583418290797969449),(120,9335137995816191991989),(123,77078356160951372085706926),(129,767606847874518218509843103762),(133,76472860062306153809518644),(135,262463237855265752722788368388),(137,1531277204183556121),(139,76473081481796126996234264),(140,508962286787223593),(141,631425893818047054819703906461),(143,77078245480486929828659406),(145,310374907631947240924395466014091417723028),(147,30528623901005076936949768),(148,96718788214902771012575253),(150,15237479035876762239014),(152,1071984270166999137),(154,9335178533160573698257),(155,15717068780756244143063044),(156,906205962775484170202218291246),(157,596758434008537274207947882664),(158,30225949719762040749342724),(159,15503990985),(163,21761550277852453192908804),(164,1396220894757953577),(167,51081801829151545869656085),(168,76473450452706948768088221),(169,23112671044177520665776766372106700780946241953813),(170,9335065929974206136480),(171,345768926495388003054815086453622051504152),(172,5132071149981424160061994871103650),(181,11806492737749431607321),(184,42208120910080938768021395641943523352),(187,316946806270231605255845838884),(201,51509735027125421816661352808924389380),(202,5132024103121443053809331965591687),(203,1337598229742911508),(205,900803498021822473),(207,23112682110148294555399212538820557950382436925446),(211,76473450452703651038470168),(217,51177306249535300926825159649875083270),(218,10773389486384832880644),(220,5132046388157991848509752862957737),(223,626467786025566774630070681732),(224,1026915284316102788),(227,1441221706256875551),(230,810734804546543637),(233,10847144907794660253702),(236,95668787273862),(237,229256362475573),(239,130870942619022643610140713),(242,1085486267653472280),(250,69518990588522753063034928),(252,626470505997975950500354900137),(253,9335065931624211939487),(254,1878056574850080793),(256,58492684761830381863098606585945554976),(257,4888615357561519437249674096222232),(260,30830486416546749686530052),(262,8892393620598513016977),(263,13134550210374361489413),(264,102266259734690),(266,589390329183402364563448045609666920726534),(267,108209781791927237704302633),(268,980486596373007170792585642030),(270,626465669925654497727310176296),(274,11474451344426015637566),(275,8302007724501753913377),(280,32039855025574245369946130),(283,1416241617112322330874759606889291823928360964),(284,572010484828708884),(285,170427658133519),(287,8191070527389791625358),(288,1076487318427402399),(289,5132024084983865964863807501705240),(290,128452426897000134244352014),(293,326709292173923773970233329325839902646296),(297,4169401061505166196753),(302,56660635495091975921577471200719142953),(303,14610330271413866733609),(307,9335079443514820132892),(308,9335047906772287815708),(317,315820090238302803779617109741849897582640),(318,1085469776657326242),(319,9335137996364538290321),(321,1652879341253935148),(322,3800484193329905999913),(326,316951037621262706501235490854),(330,102266662445202),(332,279807395833728110513388732462),(333,38387564191837081370746953),(334,38386103364559608032874880213799387184),(343,2596462899286431431994423353262112),(351,92369580646440),(353,5172640919134905477563459090718772),(354,126035017979635242799349786),(357,15348159470078624301064),(359,9408965509455546138830),(360,257522057164172478927826354196),(361,15975497418159247663142),(364,4685981934469024972829),(368,33249260523574189116170278),(369,572017632325533727),(371,77078356084381928727486617),(372,1139543211641315501),(374,77078356093389130800758808),(376,1135011022027194523),(388,1148522919883980959),(391,626470505960974356167850663988),(392,1013430876934627488),(393,631424986754742961525400789145),(398,76473782543656368075407569),(401,186931808337940),(404,224307217989731),(405,7221164283057729943153543209590852),(407,14631461010),(408,7969898750789071044753),(416,11953940561512800755716),(418,112163609419908),(419,125358017388676),(422,13208377720165357969481),(424,1010274529195581993108338434110),(427,631425893043148662199641374744),(428,31435797993686594795110436),(429,12027736546106405347334),(430,1144034165945630846),(432,8892393620597305114799),(435,113263121064070),(436,126457663250566),(439,609138741206458775316949434501),(440,139648178307159),(443,11806492721256891645981),(445,626465669925654497727175385128),(451,8302007724501753913497),(456,38387195238941208670158889),(460,9335097462319832858797),(461,15053020595190753755202),(463,923326993851793540),(465,108210298305266001851695142),(466,932334193106534532),(468,986377388634980484),(469,76473782277897252024066072),(471,1085494518890266792),(472,126455984734232),(475,11363649242107861958661),(478,9335065933273478979741),(480,123155503644759),(484,8301940144665598787719),(485,77078356097894928310935733),(487,1873554622342529031),(488,347130055963074232788562445010435042418836),(489,140204713033950),(491,9408843892469632532504),(492,631425893818114614865455448226),(494,125356473090072),(496,1085497268072390820),(498,5152358512554121880115829651734681),(507,631425893670464097780826914975),(509,51675766794998179740366821899962040326),(510,8302025743848468717727),(513,15680227915793647058985),(516,1139543212245352635),(519,486445391383273513),(520,1108011415904878760),(526,1819512527466668073),(527,1135030815786934473),(528,626473226634503924777362038946),(530,126455179427864),(539,1144046262788145326),(569,1837537925454864445),(576,972865490711019541),(611,170431214927919),(616,1013430876397346969),(619,140203907547337),(621,1139548160047816861),(623,911162558709727164257830248496),(642,1080994217999302828),(644,1144041307401420824),(646,2292169806060729626904583720869896),(657,626473226044149573671418331295),(667,70126147164355531113824388),(668,74357719601440902302195838),(669,170427859386399),(670,8301953676907440758941),(673,1071984270166769830),(675,1612349146651205673),(699,972870435090268184),(714,2292174757820739162940200808988716),(715,2150098843603384418182525842767876),(716,11806492730052984668201),(721,1639371844329504812),(725,8892375604550803300525),(730,38689205319405180285091869),(731,1135039063399170220),(732,1144045712428294318),(739,38387232159450953853558846),(741,13503521126143398363182),(742,464166252124781137684197294285282458353670),(743,13503584176538181550126),(755,12081062043),(756,76775681939149551442460846),(758,86871619854360),(798,1783494729926393914),(803,1148555905367113890),(805,1144052860663316666),(815,12706362061658692884174055474428620329450048041737473319026692),(819,69216611555155210488520728),(826,140203706269886),(827,126454441230423),(828,5172633493308612027649046307143839),(833,1008862398067048472),(835,229254349127700),(836,1769950938648330244),(837,32038969451239472898449412),(838,11879637126),(840,1823994134176776196),(841,3318039),(842,1842008532686258180),(843,1878056576125435977),(844,16107044889),(847,1148557009711120574),(848,8560320698774472663204),(851,3318025),(855,51509329287318229499362734643490111492),(856,4722938467513333497888),(859,3449113),(861,3514649),(862,3547417),(865,115457138711697588155506750),(866,1445708811263516697),(867,3514653),(871,3318049),(873,72846340934460285912645768),(874,9408979020254293754028),(880,84628054328761381772492805),(881,135255501119641),(883,3547433),(884,262474118076930293647676858374),(886,316951037030912844700194488352),(888,1819512527466643500),(889,77078356066340040547688472),(892,2531625),(893,11806492721256891490321),(896,3547445),(902,3547447),(903,1148550411634589793),(906,5132046384832855422629783903330344),(912,3547457),(913,13208332683068834390054),(914,139102919237789),(923,3481929),(927,14610298737421724516418),(930,16576921702),(931,8523404667332833378325),(942,1589841041367203872),(946,38552277347015212295478140490153599112),(947,316951037621258197951658237993),(953,3514721),(954,138548264091780),(957,1080983771162443888),(959,3416421),(960,3481957),(965,3449191),(966,3481959),(969,80273342496854),(970,139654084690049),(972,72846562344937563495145669),(977,1035947774888738918),(983,3481969),(984,981897982155882520),(988,9335178522162302927010),(989,111225898279994892218925097),(991,4685909891719534911517),(992,316946806196354540473571155985),(994,107598382910851808959569961),(995,126034354072493372836585513),(996,138548934582325),(1013,9335178533160573698252),(1041,169880721227796),(1045,13208364209916567142441),(1053,1819524075560099884),(1057,140203907670242),(1072,5152356035464600899817050412916891),(1074,16913072217),(1075,71637415128356456089854150),(1077,1126026915805282482),(1079,15053034108739421585474),(1081,9076883578782177681577),(1083,13208440776058035019817),(1088,8855473082259450224692),(1089,140204712763580),(1104,1144000075715223573),(1109,13208422760010325221414),(1121,12987016787981905764377),(1123,1148548762434330850),(1125,4685936921012739579924),(1127,12544240884267293581337),(1129,812122821762973238486863740936),(1130,51509735027119074365772026651791638532),(1133,1787976885251227652),(1135,68010157747890537750462598),(1143,14942159959822749024260),(1158,1878054376833458205),(1164,122105418945716624359235621),(1174,1842020080779673604),(1178,1148557008704356559),(1182,12618036870511575359561),(1183,12618036870511172706383),(1184,89767464909768833163198496),(1187,108313439240333),(1188,169328817643545),(1189,3383639),(1191,3383607),(1192,1144006670839177256),(1193,9335097462319832473764),(1194,14093884496544566927422),(1196,140204713017564),(1197,1531274456679915540),(1198,3383679),(1200,1067452075250319412),(1202,9076843018345970925640),(1203,119303454654488),(1204,140204712886460),(1205,98966314582056),(1210,38690312137562053356797984),(1211,1144046262788145329),(1214,15503917257),(1215,1008925070632681544),(1217,2548021),(1218,3416405),(1220,1049422282772512792),(1224,1139543210634682525),(1225,97021019827457707723063328),(1226,2629941),(1227,1391646373744869408),(1228,3800484180132679155720),(1229,11342110772),(1230,140204713017532),(1231,1720445434923532382),(1233,4722938473011025854496),(1235,85772174950428),(1239,16576921686),(1240,2596462900193605457090606491222064),(1242,1139543212245614780),(1244,262470492037476332793191841836),(1248,631425893485965129097560735903),(1249,3416373),(1251,2793781),(1253,3246933230887956152340),(1254,6896281735733974364367377815191558),(1255,119307279974472),(1256,2924885),(1258,38689795646745686533808157),(1259,4722938491703394615328),(1261,17114661080),(1262,8560262111292285526040),(1263,3514709),(1264,725163659088871452),(1266,3383655),(1267,38387564200849228427763774),(1268,14093889002891899527230),(1269,9335137999664684245200),(1270,9335065933273479381197),(1272,16912728151),(1274,9408852906269245431961),(1275,1013430327178428571),(1276,1139548159779184797),(1277,8191340745017036873870),(1278,1144046262788087982),(1279,8302007725051375820960),(1282,2941249),(1284,15571149016),(1285,38687913894178391631101984),(1286,170432825540646),(1288,34155880916661281571020838),(1290,76775054583194764663054478),(1297,3449161),(1298,1080989261941514281),(1299,11400542751697301381145),(1300,1148557009711120606),(1301,38690312250153691563573286),(1304,76171182117838041390874820),(1305,1139514621721690274),(1306,190836766552482839011568994073761871377824855647371332),(1307,3449129),(1308,1139548159779242141),(1309,1108009767241474203),(1310,169328817643556),(1311,77078097798411661318832287),(1312,12618144956902229598278),(1314,9335097462319832735945),(1315,9335097462319832735908),(1316,170428463489062),(1317,1139514621251829917),(1318,8707908163813707849909),(1320,2596462902913208890840510437507104),(1322,3514711),(1323,222108462866476),(1324,89464348029142593159110694),(1325,89464680070535919931039782),(1326,170432825565222),(1327,9335165022911514181800),(1328,1531277205525930013),(1329,1040430481714503832),(1330,626470506366937855769185632413),(1335,38687913894178391631069204),(1336,229254080528404),(1337,16175128792),(1338,11806492700914517016593),(1339,1134995627454963740),(1344,1531279404817907785),(1345,98966516727829),(1346,9335137994716076212392),(1347,1787965337157812228),(1348,1873567817757229088),(1350,812119194395110487953636663321),(1354,1148557008703971487),(1355,812122821504678280811744927761),(1356,169328347742233),(1358,6652887868124980829597840940785701),(1359,1783483730447679532),(1360,108210298332288151586324518),(1361,15385733114479583625284),(1362,21269940117223320082491742647799644192),(1363,21269940112270350741253668589885849632),(1365,75566055071195379098968221),(1367,10920981453922841731110),(1369,900805692213108757),(1370,2924841),(1372,1387137825643986969),(1373,12138353934861957496840),(1374,1540300898059345990),(1377,126458804101254),(1379,2793753),(1380,1531277205526126660),(1382,3481897),(1383,2064409),(1385,2064536),(1388,98966247776308),(1389,135255299989705),(1390,8523404687681248616600),(1393,72845455265533977341075592),(1395,15504023768),(1396,127008962560166),(1397,1531279404549349396),(1398,900799093062967305),(1399,9408965512753745215647),(1403,257519941175138851241958342664),(1405,2596428236965737314760591606677542),(1408,9335065929974206242976),(1409,3925396715387974745961981480838977482926915590),(1410,2924825),(1411,32644834507279763912720452),(1412,139104999022653),(1413,15237906878391454023718),(1414,7969930299079226622021),(1416,1139548160853319868),(1417,8276064949556856490546620172714050),(1418,9076843046387410083975),(1419,855771900802089055),(1420,1148553160883462334),(1427,121509458256037),(1428,131951059410985),(1429,71939277553794800009076881),(1430,1135039057156775977),(1431,8855337958878606925848),(1433,12618036868861905264713),(1435,138553767559237),(1438,15053020599040051101762),(1439,123314603042287727034376258),(1441,74357498236005667501834374),(1444,13577380161132121882672),(1445,1026940575633997924),(1449,106390195064580722116984864),(1450,9335137994716411928752),(1451,140204712624237),(1453,38689205319407381657157652),(1454,139102986404027),(1459,3210030734990049976324),(1460,14094708658575849693231),(1462,6896281737547436925804364555321364),(1463,15436906723),(1464,9408924972660920205478),(1465,1032535084037082625523725967380),(1466,106390195001530327132381216),(1467,218257487503364),(1468,631425893670518104690860949528),(1469,71335183677961894102401192),(1471,138553096519884),(1473,1603340298196131876),(1474,130881457452319483045068838),(1475,1563334789770928526567222402888531283173467647300988502040),(1477,9335178533160036696237),(1478,10330573020586693566469),(1479,70126110225837986101665990),(1480,13134568226422474448964),(1482,13134550210374026240036),(1483,9335043396581295685780),(1488,11342102552),(1490,1139548160853319900),(1491,115457138711704185225207870),(1493,14093889002892771704891),(1495,8302034753247350333593),(1496,1148557009375109293),(1497,12655042965143426940990),(1498,119860593524822),(1499,316944084415979791197355114504),(1500,1441222258025955360),(1501,1720445434923302971),(1503,10920981455571303841800),(1504,38690312196110496035110944),(1505,1842008535035191302),(1509,10920940922624901677064),(1511,38387195238941208670183465),(1513,86871083065377),(1514,252559716987521837668862312452),(1515,76473782548131927001776290),(1516,9335137999664684048585),(1517,2941239),(1518,197366498344998),(1519,122408425186410819356295234),(1520,119688342092277903713206338),(1521,1026929028479910053),(1522,13135149190774271000644),(1523,15532901661179784798246),(1524,1878051628054192153),(1525,138554572284001),(1527,1878054376833654852),(1528,119310434631777),(1529,15237474528978331689033),(1530,62870636662092569238446220),(1533,115457138711699237825658942),(1534,13614192579538177277990),(1539,129757876101316),(1540,130857387728993),(1541,140204712902846),(1542,9335047910074916995096),(1547,1085491220154228896),(1548,1819512527802212393),(1549,122113314273803751204921376),(1552,9335178522162974015650),(1553,9335115473968086614172),(1556,12027736547755672788998),(1557,11363649242107862130708),(1559,1585336894333050909),(1560,1878041181351747609),(1561,1013430876330582176),(1562,8892402623947866505385),(1563,1148539962515521695),(1567,98966650413108),(1570,13134550210374361751588),(1571,1819512527668027438),(1572,163285999960102),(1574,8302007724501015724191),(1575,169328347856925),(1576,1932114065640579142),(1577,9335097462319832539309),(1580,609138741206458775316949434502),(1581,74357498236005667636035718),(1583,9408979023553700946079),(1584,8892344074403931488409),(1586,103915929854108),(1588,119687567288493311217205314),(1591,71335183677961895713243333),(1592,9076870068535266394151),(1593,113263121064073),(1594,89464348029142593159110664),(1595,9076870068535266394247),(1596,1396172513494868009),(1598,111528129662833258088038480),(1601,15503794329),(1602,31435797822528365793714184),(1604,11806492721256891547673),(1606,186931808501828),(1607,63475626845966233275256259772364570686),(1608,124833028433066739810943014),(1609,1013429226996031622),(1611,628946084324734182055440810143),(1613,1842030525804879918),(1614,1391682657762902064),(1615,2596405950114729802901514191421465),(1617,125354929586263),(1620,981897982156275784),(1622,11363649245956354228265),(1624,981897982156013608),(1627,32039965665502439871258630),(1628,10920940892388331790341),(1633,316943179013094359008904085577),(1634,9335137992515777699993),(1637,1441222253529661479),(1641,631424986976067851716553605279),(1642,631424986976153428354602909855),(1648,1085497268072390852),(1650,11401155247295816867876),(1652,810734804546076693),(1653,1008905282778824725),(1655,9335137994714465509540),(1657,1080962876816883733),(1658,1026919681288339477),(1660,1387164214124494893),(1661,5132006768635978128671527161561128),(1663,1139548706112372898),(1664,1148557009710866622),(1669,8892344074404334141599),(1670,262472608211071987804453117958),(1671,262463237744585288282276012038),(1672,9335183037310225391812),(1676,68010305529033449633153048),(1678,8523413685532104114310),(1680,1144000077460652053),(1681,711654513232298005),(1682,1148557008569860269),(1685,9335097462319832473769),(1686,74357830281905344559308966),(1687,8892344074404938121361),(1690,9335137994716478775460),(1695,2150175607069896720337864199553028),(1697,3023169),(1700,11474370266987869544486),(1701,174245675508146518876934580962021637070869),(1702,1661898635405033504),(1703,2576145825548291014478687577382980),(1704,32039854985041848588976134),(1705,77078245480477032680243375),(1706,623994323909329235074046558340),(1707,9408979023552426246306),(1708,1148557008100360354),(1710,9408979023552627327135),(1713,9335065932723052249140),(1715,8855450553817697746972),(1716,16912818200),(1717,1112516666678870180),(1718,139648580960343),(1721,187470289715229),(1722,436897545923739677),(1726,9224412494277410963602),(1732,16912678999),(1733,631425893670464096131559473311),(1742,69288037739148315056342265448676605958),(1743,139103456428220),(1751,14093884489946221994046),(1752,8892375605649040023728),(1755,3726638659792269549588),(1756,8458391259208816879037283046195273),(1757,9335137996364538552496),(1769,463926291117547561),(1770,572013784303312937),(1771,69518843010052266819657752),(1773,8892393620597372477615),(1776,69521647243928538395877417),(1778,1391668913867497513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2566788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243c0d58197155d 0x160c48381cb0512 0x22c431389650822 0x226448988e70d06) (w 0x194c67282a6803b 0x6ac052849d05aa 0x4b437b40fd8c7e 0x72c14482a5089a)) (q (w 0x22fc27f85510356 0x25944ed8745114e 0x4ae22a845708a6 0x72c42082dd1421) (w 0x24a449c81710512 0x4b628388a7117e 0x228c42b82fb1ba5 0x284416e8820832f))) (q (q (w 0xa2407e81cb01fe 0x19dc61f8197057e 0x160c096863f0626 0x126465440fd827e) (w 0xf4c27a83e30926 0x212c0c389f50982 0x4ac07e88f501fe 0x116422b84530576)) (q (w 0x207c4c489da81fb 0x4b60208d6c8257 0x2ac580849306b9 0x3fc42d81870082) (w 0x276c30a88f5123e 0x15fc48f404192ca 0xc4c651419791ea 0x18fc09f85830afe)))) (q (q (q (w 0x253c0a48aee8333 0x313c07f86f71096 0xb9c573882f11d6 0x225445688e90512) (w 0x65c313863f0332 0x7407e812b0082 0x115422c845708a6 0x2824484401d801e)) (q (w 0x10622a84531baa 0x1042b988cb1211 0x10622a845711ce 0xd8c1c080dd0221) (w 0x1f6433485bb0a7e 0x325c2a040dd8e1a 0x18a432e8a5d0386 0x15fc50440fd8a06))) (q (q (w 0x195c19983228293 0x68c31986151ad6 0x261415182a505aa 0x65e63c87051386) (w 0xbf414481491212 0x22c402089070afe 0x115c229889911ce 0x2c0468c404188aa)) (q (w 0x12740c183bd0622 0x203409f8dd68293 0x116422b8ad9100a 0x33140ab41998082) (w 0x2c0429187a282af 0x4fc33b81870156 0x33ea0f0c6190c2a 0x89c42242818156))))) (q (q (q (q (w 0x32c416e80ff14de 0x124c24c867d134e 0x1c541f288a3093a 0x78417e82891baa) (w 0x18cc30a85070cba 0x30fa0f0c00f08a6 0x42c42342a7861e 0x19f41468413096e)) (q (w 0xa9c1f288bb1ac6 0x22d42a882fd0396 0x18cc30a81e1111e 0x664283865d08a6) (w 0x3c00e8041027e 0x19f413881f48217 0x227445a8157124a 0xf920f0c13f0cba))) (q (q (w 0xa0216fc6410926 0x375415f8281830e 0xafe32e850705be 0x19f4187c44b0519) (w 0x22ec17e83238396 0x160c0f082bf111e 0x115c229810b0a96 0x1040cc850708b2)) (q (w 0x5f2085c00f003a 0x1b3c080869100ba 0x3e40f8831f05ba 0x1c6402a8c4701fe) (w 0x19f41388119159a 0x152c47886fd1386 0xebc17e8289054a 0x22b46f081ab1412)))) (q (q (q (w 0x141c085889511da 0xc22a845708a6 0x3c00e804108b2 0x15416a8a3880bb) (w 0x249433e827103ea 0x185444e891514be 0xa246f282a28217 0x297c41a82dd05fa)) (q (w 0xb7402a4199998a 0x19f4138826703eb 0x99e32e891b07ca 0x99c17e8289032d) (w 0x18cc08586150332 0x209a085c2bb027e 0x65e16a82dd1472 0x21140b385230501))) (q (q (w 0x19f40cb80ff14de 0x1c5445182fd0512 0x17415d84550216 0x10431986190c2a) (w 0x42e0078453003a 0x12dc22480ed108d 0x22ec33e8555051a 0xbf40e58a5f1102)) (q (w 0x42c44788b51166 0x17415d84530c66 0x3c00e8041027e 0x42e224840281db) (w 0x19f42de87670e12 0x226c459891b18f2 0x160c2bf82fd03c2 0xaec22980ed0a96)))))) (q (q (q (q (q (w 0x10422b845900ba 0x32a2076c00f003a 0xc4451c81550c82 0x20bc13482d5031a) (w 0x1c144e18c4f0546 0xbf457388eb18f2 0x225445688e90512 0x10402e82bb01da)) (q (w 0x115422b8453003a 0x2b3410b401d801e 0x1bf4144804193ca 0x10437e405d8dee) (w 0x2c32020c2a50dee 0x26140f7844700ae 0x151c3c887890dce 0x104c1e985bb07d2))) (q (q (w 0x121424987b1097a 0x15440e589691106 0x28ca076c13f102a 0x206c13880ed0de6) (w 0x200c40f89db0b06 0xccc36940ed9022 0x9640f7844700ae 0x1e2430486e7130a)) (q (w 0x1ec429983e90f22 0x219c24284930692 0x13fc28386550cae 0x14ca0cbc42b0aa2) (w 0x180a0ccc789089a 0x1ec41fe85db0ca2 0x17b40f0c42b03f6 0x200c21081971466)))) (q (q (q (w 0x154419141978396 0x18540cb426785fa 0x99c40d85830c66 0x203409f881501da) (w 0x114c22a881108ae 0x155418740ed88b2 0x185c069881b0cfa 0x262417e8adb0c2a)) (q (w 0x72c076812b1026 0x203409f881508a6 0x116422a881108ae 0x3c22c8805001e) (w 0xe1c33b40ed803a 0x36c38b41978f46 0xadc07640db8892 0x59c18b401d803a))) (q (q (w 0x1c6461a8c1704b2 0x1ec44e183e907ce 0x124c24c82dd189e 0xa2451c86570ffa) (w 0x1ec432883fc81db 0x31942dc8bd90c06 0x3fc3ff814903f6 0x4fc21581f901da)) (q (w 0xbf431986170c2a 0x3b62c489db103e 0x3fc53782270ffd 0x124c24c82dd0f62) (w 0xa2451c86570ffa 0x25742258668844f 0x89c16a82a30dee 0x3b440d85bd0cfa))))) (q (q (q (q (w 0xa2440f861505fa 0x4fc4ed8633084a 0x2b6440688110b12 0x115422c845708a6) (w 0x7415c801d001e 0x194a007c01d056a 0x2e143a5401d8786 0x13044e040ed8ea6)) (q (w 0x13142ee8b2a844f 0xa062aa81ea84d3 0xbe41a582830b9d 0x137c3dd821f05ea) (w 0xc8418f893d08a2 0x1dc4390894b0f5e 0x157c27087770ed6 0xa0e203868104e2))) (q (q (w 0x2dc6d8824703b1 0x2c00882478ade 0x33c0018b66857f 0x1341c6430f8196) (w 0xd1c56e80b7048e 0xc3a05bc415057e 0x176c1084247852e 0x2dc4cc8814857f)) (q (w 0x1ec419f81ad0046 0x4944c88725026e 0x204c4028583052e 0x8241ca8350816f) (w 0x15443b586ed12ba 0x30bc0b9848d0d2a 0x2dc3fe80d51a96 0x205c001836b1026)))) (q (q (q (w 0xbf433f84ab100a 0x2de22981010162 0xb541cd83ad1845 0x275c1aa869512ea) (w 0x72c1c880d502e6 0x169c0d388150ffa 0x2c408080b701e2 0x207c255867f05fa)) (q (w 0x114c1238817100a 0x2e5a05bc3c10006 0xd1c21f803d090a 0xcfc646403d8666) (w 0x4dc17581810112 0x156c05c8d4b0ffa 0xa5c05d88130496 0x1ffc08080b1102e))) (q (q (w 0xbf412987dd01fe 0x22640d84ab100a 0x1b9c1d885551971 0x5cc3ec8031026e) (w 0x199c5e0866902ce 0x12ac40d8271052e 0x1ffc08080b105fa 0x2e63ca881f01fe)) (q (w 0x2e412585730111 0x3cc402881f0113 0x114c05b87950006 0x3c22980050782) (w 0x115440840b786d6 0x8c4cc40b988b2 0x352c09b833f035a 0x185c06988130aa2))))))) (q (q (q (q (q (q (w 0x282431988150c2a 0x19fc40b82970b06 0x19fc04481010162 0x2e40798805103e) (w 0x2dc00283c10006 0x1605c800f06d6 0x27540748063026d 0x157c00c829d1026)) (q (w 0x80c40d840704e2 0xbf440a80b10202 0x201440f8bcf0cfe 0x2e40798817101a) (w 0x241e08003052e 0x1600780b9000a 0x1400cc2b70011 0x297c6ea89068113))) (q (q (w 0x160c3a386331212 0x22c444c846b06d6 0x3f406e81be816f 0x18a42b9846b0a06) (w 0x226417e87671212 0x1b7a06ec90f1162 0x4640f88c470f8e 0x37448381ab0ab6)) (q (w 0x1a44088805700fa 0x3fc080884f13c2 0x242c23580030896 0x226413888331162) (w 0x23bc623407d921e 0x1f206ec119155e 0x2dc48980bb0f2a 0x22c406b80c501b2)))) (q (q (q (w 0x115421d82b71226 0x1f6002800f0112 0x22622a845711cd 0x6205bc129063d) (w 0x16002807d0112 0x335200cc94f1921 0x200c3ff842107ae 0x189c31f80f301fe)) (q (w 0x209203ec5831762 0x2052074c8030196 0xeac409880d050a 0x1f42368a7301e6) (w 0x2a8c165407d8c7e 0xa401182710ab6 0x2d9c409881b0056 0x494175800301e6))) (q (q (w 0x8e22a807d052e 0x1284553846f167d 0x267444186570b3a 0x16ec2a340298c7e) (w 0x1c5c338881513ca 0x28cc60d830b152a 0x1a4434a802905aa 0x5cc34082710ab6)) (q (w 0x1ff440d87ff01aa 0x40440b83ab1026 0x18fc05880f301fe 0x3a4001862708aa) (w 0x1e62011c07d0046 0x2f5c292846d0bb2 0xb94155863301d2 0x169c5888579000e))))) (q (q (q (q (w 0x362a014c6270c7e 0x1ec407f87ff098a 0x1c9426d80f31006 0x348a015c6270c7e) (w 0x189c25184ad1b16 0xf2c1eb407d81d2 0x20344c48d231b16 0x206c0b9828301fe)) (q (w 0x1f407988170ffa 0x141c014802b01d2 0x1154004800f0046 0xadc00286270cba) (w 0xadc05a84550012 0x7c2011c4550012 0xc2c6a94029814e 0x11d433a402b898a))) (q (q (w 0x108430284a10492 0x1c5d285a70af6 0x18fc5888a330bb2 0x8c15b83c0800f) (w 0x1774463407d8012 0x2aba053c5030ad2 0x241c0e580bf156a 0x22c42c1857f121e)) (q (w 0xadc044863312fe 0x114c22b843b0172 0x8c44c862700fa 0x48a002c00f000a) (w 0x196c5cb8643045a 0x12744fc82eb0e4a 0x1f6559880c8047 0x184427e8c710565)))) (q (q (q (w 0x16743d88241160e 0x1214249849909e2 0x22631486570caa 0x13c42a082410f61) (w 0xacc19581c30932 0xd643a786110f02 0x36e438283391502 0x16b400881c0816b)) (q (w 0x32dc32d82e9079a 0xab40d180b5090a 0x22430e861f0c82 0x18a40018db90e0a) (w 0x1ff440b856d14e6 0x4fc03e88130672 0xd62008c0bb0046 0x226308828f1232))) (q (q (w 0x13f41a48a9d06b1 0xacc0e18d2d0a86 0x1d3c38687370112 0xce42ae8a810ea6) (w 0x2b8a044c5d50466 0x15c0cd84310312 0x32dc1a584b515ee 0x1a440088a330112)) (q (w 0x18a417e80030202 0xce42ae88170ada 0x1ff406180d51026 0x3a409f807d01e6) (w 0x4605d82b70046 0x2dc65b86970e31 0x19f413881010536 0x205c40987fd1036)))))) (q (q (q (q (q (w 0xbf4001801101e6 0x8c15b813f00fa 0x32c41340118176 0x3fc6914089900a) (w 0xadc0448011016b 0x282008c0bb0046 0xab432a81a30b3a 0x28ca05fc61b0c2a)) (q (w 0x1f7413780bf03c2 0x7ec3d880ab0312 0x18cc30a84210856 0x281405b40bf8b06) (w 0x206c33e827110ee 0x259c07f8d23017e 0x171c65b8285101a 0x154427f81cb0202))) (q (q (w 0x205c40987fd102a 0xbf4044801101e6 0xadc07480031a42 0x133400780bb0046) (w 0x13da008c009000a 0x60c25f814b011e 0x3cc3d880ff0ffe 0x196c0dd81bd0b62)) (q (w 0x12741758725172e 0x1c6c5f382ac811f 0x15542de80b704f6 0x34c40d867d04e2) (w 0x185430b861b0396 0x262409f8adb102a 0xbf428380bb101a 0x13bc6ed87b081e3)))) (q (q (q (w 0x18cc5d284930932 0xaac28f86170c3a 0x169c04185791466 0x484036815c81fb) (w 0x124c27284f10422 0xab45cb82910526 0x2c5c22841218c52 0xd244fe825504ae)) (q (w 0x66c57485410312 0x18a40f581f10386 0x2a2091c5690a06 0xcc03685410d1a) (w 0x16ec1fa8b2f0016 0x1eec04c83451466 0x148452381210bea 0xa5c09181a3036a))) (q (q (w 0x3f440d82710a0e 0x15a42818c5315ce 0x16f441540998c52 0x1b5c04c8815069e) (w 0x28dc3d781010d22 0x1c6c38e894b13ca 0x3fc05b8d230e2e 0x206c33e82710abe)) (q (w 0x30c078836b01fa 0xbf407987fd01aa 0x23c0748d210112 0x1400780bb0006) (w 0x2415b80110012 0xe2c16987908023 0xf8c1ce803d0a8e 0xb3c51985bb07d2))))) (q (q (q (q (w 0x18fc26080791452 0x160c2a5813f0c4e 0x2d40e5846513b6 0x205440d827104ba) (w 0x160c079881707ba 0x4fc23289db0a96 0x18fc4fc80e90176 0xbb426080b4807b)) (q (w 0x23e31f89f901e6 0x3fc51a82271a45 0xce427f834f090a 0xf7440a855d050a) (w 0xf403e808f01e6 0xadc07480890006 0x2d201ec63f13f2 0x18fc4fc80e907ee))) (q (q (w 0x4415b8627007a 0x26002800f0012 0x205467483071ba5 0x201c541813f0292) (w 0x207c402880d1026 0x22540a988ac8023 0xf609f850914e6 0x2d2a047c2df0995)) (q (w 0xb7c0b8877b04ce 0xc446308b0102ae 0x26624e8453031a 0x31406c8101046d) (w 0x23a445688eb0aa2 0x116404c88f511da 0x874047409988ae 0xf404c889518c2)))) (q (q (q (w 0x12740c684f50622 0x114c22c84570022 0x20bc06b88ac807b 0x26645088be811f) (w 0x30e45a80d7106d 0x20d206acdd5054d 0x30a07ec8b301ae 0x35607e8c8301aa)) (q (w 0x3541338dd51175 0x115c0478c830186 0x35c4b540d581fa 0x26406a8121904e) (w 0x140078011007a 0x2422b845908a6 0x1344300831c8023 0x18fc24e86530576))) (q (q (w 0xb1c186403d93b6 0x209a06acc6501ee 0x267406b859d081e 0x30c18980d50586) (w 0x23c07e8c830b06 0x189c4ed803d1506 0x114c00280110c7e 0x46007800908ae)) (q (w 0x99c40d80bf0169 0x72c27f80bb01d2 0x4fc40a855108a6 0xf622c845700fa) (w 0x6644ce877f17c9 0x2d427f80791466 0x72c2a8803d103e 0x1f4409813f102a)))))))) (q (q (q (q (q (q (q (w 0x8c15b80e90112 0x116400280bb0022 0x3c004843b08ae 0x65c25d86768023) (w 0x251c23e8144807b 0x68c33e85210ef6 0x270c38b82a10632 0xa2452e8705129e)) (q (w 0x19f4146407d85fa 0x2ca403e89610aaa 0x72c251850705fa 0xc44573803d025a) (w 0x1344216857f09ea 0x6345808b8b0c2e 0x18543298a3905aa 0x2a141bd849d15b6))) (q (q (w 0x1d9a01ec2bb093a 0x23c403ec2fd0cfa 0x23d444a88ad11d6 0x63427a84a3007a) (w 0x2b9c24e8a850576 0x16f4085807c807b 0x297441e87090aaa 0xa3203ec1cb01ae)) (q (w 0x9c433e80b701b6 0x20a445d88810aaa 0x30c0e582fd00fa 0x26456d8a5f0242) (w 0x2ec01e8a83011e 0x44573800f08ae 0xf60048453000a 0x4ac56d82e7011d)))) (q (q (q (w 0x3c01e865d0c4e 0x115c22c8453000a 0xf600885070012 0x2e5c32d851b0c65) (w 0x12744fc82eb0c2a 0x4ac07887fc80fb 0x2ec03e8507100a 0x115c008803d056e)) (q (w 0x3c004845308b2 0x1e341d14005800a 0x263af875b0e1a 0x3c54180f316f1) (w 0x2b7413440118c4e 0x200c3ee83d1181a 0x23201ec25301e6 0xf425183d301e6))) (q (q (w 0x33ac6798a830176 0x94c07987dc807b 0x200c08b8c2080fb 0x302c1e985dd01e6) (w 0xf40c0807d0946 0x33cc31f8a83152a 0x34445a403d99d6 0x3c008803d084a)) (q (w 0x1400d86270c66 0x2e1c06888b6807b 0x2ec293854d003e 0x3c67a8a83000a) (w 0x109408b811a80fb 0xbcc68080f31006 0x44679807d007a 0x2a0c1b8863f0c4e))))) (q (q (q (q (w 0x46002800f19d6 0x12438c833d17dd 0xbf433f84ab0632 0x172411284c6807b) (w 0x18e4162407d85fa 0xc6c54f81150e32 0x19fc0bd826b12ea 0xd1c3b240898d7e)) (q (w 0x60404080af00f6 0x96404487dd085e 0x149c03e8c47007a 0x77405d8cf30aca) (w 0x33d40a68a83024a 0x200c17e867f0956 0xa240028817029e 0x1a445438bc30f2e))) (q (q (w 0x404079880701b2 0x1ee001800f0162 0x197c2e28bb31481 0x19fc25582d5188e) (w 0x18e45154081902e 0x9b41318a9f03a6 0x6043178081007a 0x94c2a687dd0aee)) (q (w 0x2a1c34886db00f6 0x201c0a780d90512 0x2c40798101102e 0x33d454181dd0176) (w 0xbf4001867f0956 0x4400780050036 0x22b2008c00f19d6 0x3c008880d01a2)))) (q (q (q (w 0x6e4cd80048023 0x15642a781e519e5 0x6c0688817003e 0x33d4008836b08da) (w 0x6a008c005001e 0x85200dc00f01a2 0x2fec03e87d9188e 0x67c3cb8cf30ac6)) (q (w 0xbf40808bc30d22 0x2a0c00281dd0512 0x36406288170006 0x19fc2558807001e) (w 0x205c1ab801f103e 0x3c541836b0036 0xc201ec0050a0e 0x94c40a87dd0302))) (q (q (w 0x4040cf8cf313ce 0x207c06284ab05fa 0x3cc403880d13ba 0x160401e846d13b6) (w 0x2a0c00280110a0e 0x3c0e6800f19d6 0xc60a481cc8023 0x1ec201eca8308ca)) (q (w 0x187431084eb1556 0x34b430481831a16 0x29cc0ea85d50ffe 0x29942d682790c52) (w 0x33cc40a80ff005e 0x2a0c24e85590a9e 0x152c01e880d1006 0x440028817003e)))))) (q (q (q (q (q (w 0x203203dc01b001e 0x7c2a5803d0486 0x3c0088005102e 0x6e2040c07b0036) (w 0xeb402440898b4e 0x14f413a84a3188e 0xfc3ee81630d22 0x1514036809504aa)) (q (w 0x2b9c0ea85411a3a 0x19f440a86290a06 0x60c0448cf30aa6 0x8cc04080ff0ffe) (w 0x203403d881300ea 0x31406c854b007a 0x200c40b8807003e 0x4424e801b0006))) (q (q (w 0x460078a83000a 0x115c05c80311019 0x2a0c008845308b2 0xad400282b9001e) (w 0xbf43344005800a 0x28cc2ec8602801f 0x18fc0038b110856 0x12ec27a40078b4e)) (q (w 0x36408740118926 0x28cc5ae82108037 0xc64e18b72803f 0x4ea01ec1551695) (w 0xfe2818a730b4e 0xc7a024c2d70839 0xb641d831b005a 0x2fd203ac2490421)))) (q (q (q (w 0x1ee525808b04ee 0xc6c190826d1075 0x18ac26083d88103 0x7fc62340898c7e) (w 0x152016c02d0102 0x323a02ac2db04da 0x20630a861d0c6a 0x23a2045c29f0631)) (q (w 0x23651288f10ab6 0x1322047c4c507a5 0x292204ac39d0742 0x1f9204cc305038a) (w 0x1a42057c27104ea 0x1a40f740b580b6 0x2e664e8cac816f 0xc3205fc2891959))) (q (q (w 0x23a061c205040e 0x2c24656408f8bae 0x1c8a06ac289081e 0xd8410840db8396) (w 0x18743218d2b04fa 0x2932074c57d0b4e 0x2e944da8a850c3a 0x24d2078c5790b4e)) (q (w 0x379406a410b897a 0xbfc12d831e821f 0x45e1938450822b 0x45e08b80f91259) (w 0x145a08dc0f911b5 0x13da090c025004e 0x13c1c441238312 0xb544ce41258726))))) (q (q (q (q (w 0x1a2405e86e08253 0x32b205ec6d90db6 0x5cc16e8321132a 0x4b63e38a888257) (w 0x165a09bc5730a7d 0x157c26f413b838a 0x14fc02981d88293 0xcec4e5414f8a82)) (q (w 0x2c1403341538352 0x32c19c854f1722 0x203c47d88f908c2 0x2e9441888e50fde) (w 0xe841d3843514e6 0x190424986530b3a 0xc7c6a185f882af 0x16f433e827505fa))) (q (q (w 0x26bc48087ef11f6 0x4fc215813515b6 0x4fe329859d07ea 0x55e320849302ae) (w 0x60c2798167000a 0x124c27a8189030e 0x180430c863282c7 0x63c09984350906)) (q (w 0x13cc27a83a1074e 0x59c21881568267 0x1ed4390816a82af 0x154c33e85bd0be6) (w 0x2b9c16788fb120a 0x4cc0ab85051202 0x194c16a859d045e 0x213440788e50cae)))) (q (q (q (w 0x13d432083a1074e 0x58c24984f307ea 0x59c09f4133800a 0x1904099813f885a) (w 0x1424984f309ea 0x13d4320813e8267 0x4fe249800509e6 0x167420782b7115d)) (q (w 0x29cc329889711f6 0x10d45d288f90572 0x140998191027e 0x13d432083a1074e) (w 0x22ba099c49309e6 0xce45c8413f800a 0x58e0028bb482af 0x12bc33d85c30cd1))) (q (q (w 0x424013844082d7 0x26143bb86bd019e 0x2d2449540cf8eda 0x140c2b4853e82e3) (w 0x15c40ac41818c52 0x63e16e804482b3 0x2a5a0cbc5690a41 0x2ff40a441999446)) (q (w 0x1c3c49d419b8aaa 0x69e2bc8536833f 0x36a0d6c0051111 0x21c206dcc7917b6) (w 0x189c07b41ad835a 0x6e62d383e081ef 0x6840ce801518b5 0x31406c86ae802b))))))) (q (q (q (q (q (q (w 0x353426f419d8512 0xc0c5d541a18d02 0x11840688aea8383 0x7344e38a98839b) (w 0x5d403241cd8356 0x756619836680cb 0x151429f8251086d 0x2ed4002877483b3)) (q (w 0x6b41d4839f074a 0x7965638aea83c3 0x2f842e186390cc5 0x1a445438b3d0de2) (w 0x11120fdc48b0d2a 0x2e3a0ffc98501ae 0x29d2101c57306be 0x8b42f4420782f6))) (q (q (w 0x1472104c2050442 0xa0210ac5790b52 0x157c0d0421d84e2 0x81421b422184e2) (w 0x89e0358bca844b 0x5160a282f10295 0x1db20cbc503032d 0xee409e4237921a)) (q (w 0x1d1429c81808487 0x32453742478a06 0x1bc2124c28902de 0x182a08ac11517be) (w 0x80a125c5a90afa 0x4dc0ec839d07c6 0x4fe09f88bc826f 0x36ea101c2550421)))) (q (q (q (w 0x1e2c55042518852 0x8bc10142538e1a 0x80e163860b0c12 0x4c2117c11b18d1) (w 0x28ea098c6271632 0x15e4319425d8086 0x1f6412987d284cf 0x14c0ea42538cca)) (q (w 0x15a428181810a82 0x1a320eac62915b6 0x14e29f854100a6 0x2b22134c04310c1) (w 0x191408f426b866a 0x9de17e86fa823f 0x2a4056818b0121 0x9e612a8436815b))) (q (q (w 0x9ee281856b1a55 0xde01b83c70689 0x1d2140cd691149 0x20c203ac2c70446) (w 0xa92064c80f0192 0x1c2437e81030162 0x4f2111c2fd0512 0xa0e2228443076a)) (q (w 0xa1644b8bbf1201 0x225a146c005101d 0x5b40d0429b800a 0x27f4105864a853b) (w 0x338459381b8853f 0x15a412342a78b4e 0x12e409942478a4e 0x5460d681508587))))) (q (q (q (q (w 0x562074c1ad01d1 0x1d410141598c2a 0x9ae22e826a8407 0x1a10bc289042d) (w 0x19f402a40078af6 0x89e2ab822680ab 0x54a016c67d0059 0xc940d9415381b2)) (q (w 0x4de31481368367 0x22f20cec0030339 0x52a162c81d01a2 0xd601a81450452) (w 0xd9c00b805113f5 0x51600288f8802f 0x23ca0a5c495175d 0x23ea114c8e5000a))) (q (q (w 0x5e403742c7800a 0x19141df8b7e80df 0x13044fa8aef09ea 0xbf4626893b0c4e) (w 0xb2e0c3846905e6 0xf7c63c8549124d 0x19145bf828107c6 0xb3e31381050c3a)) (q (w 0x10b44ef88650885 0x394151809f0dfe 0x12c0ae87c90176 0xf8c5bf89f70296) (w 0x12141df82cf0cde 0x13044fa8c3709ea 0x11a414482970c4e 0xb2c52481c3030e)))) (q (q (q (w 0x27e15b813e8097 0x107c21689f711bd 0x1224118809a82bb 0x21944ad8445090a) (w 0xf2204dc92f11e6 0x3e404d815d01ca 0x1bdc37f894b13be 0xa5c0c380d7189e)) (q (w 0x2ee204dc83f0512 0x39633e817504ea 0x27c20aecacf0501 0x157464241758982) (w 0x70c1a48ae9123a 0x26452e8451188e 0x1a4497894f1296 0x157463a427584de))) (q (q (w 0xa04573891c8503 0x1a413782750dba 0x5d449d84a302ba 0x9d604f845708d2) (w 0x126c0168d2f126d 0x1bdc627883f02fa 0x1fe4266892f0e2e 0x1cfc2e58dae805b)) (q (w 0x11441a8834b0cfa 0x253c4a5895d0132 0x24bc4938275005a 0x4140ba893b05fa) (w 0xeb40c3814d08d2 0x27c425d84bf16fe 0x40407c86950d22 0x46c3d086cd0946)))))) (q (q (q (q (q (w 0x27c144815311ba 0x2cca016c15d08ae 0x72c2ab834f0012 0x574016800988ae) (w 0x5d449d82fd0946 0x9c433e80b8805b 0x36c4938a73126e 0x36e14482fd02ba)) (q (w 0x3622016c02d15a5 0xfac1b3414d856e 0x9a458a823f1686 0x5d631485030ad2) (w 0x12cc39b8d5106f1 0x31e400485c70e12 0x5d44938557069e 0x35c088883f00ae))) (q (q (w 0xdac0ee892f0176 0x115c45e81010cba 0x12cc4e6411181f2 0xd3c00485c701da) (w 0x5d622b81cb0aae 0x4440ba8ae7124d 0x574080892f01f2 0xbf4016891d030e)) (q (w 0x207415b80ff10b2 0x2e542d1411181e6 0x2b3467c87c501ba 0x270c3bf87c70d2e) (w 0x237449787050e12 0xce40d5855d0512 0x26462380da82eb 0x2f0c348879f02ea)))) (q (q (q (w 0x6ac19c89cb018a 0xa2408081530222 0x3cc40e82b7117a 0x57446e892f08ae) (w 0x36c2348d8881b7 0x1f1c0c687c881b7 0x2074234809f09ea 0x2614540848501e6)) (q (w 0x157422b802d0e0a 0x2162088c33902ba 0x12e04f80ff0096 0x44608880db1276) (w 0x36220bac5df0c8d 0x120422141118222 0x13d40f7848500ae 0x1c240c38985159a))) (q (q (w 0x12c4f882710e0a 0x152c2bc81cb126e 0x11a457389db124e 0x44448e80f3103a) (w 0x24ec016815d08ae 0x107c479402d81b6 0x27c04d802d0296 0xb623489f50982)) (q (w 0x2162025c0ff1205 0xb6481804b005a 0x253c63c897d124d 0x126c41f8c4f0dee) (w 0x57420f8b7f09f6 0xadc45e828908d2 0x26e016893b05fa 0x10b449b8b2d05b1))))) (q (q (q (q (w 0x13e460b883f0f92 0x57404d84bb0296 0xadc45e802d1276 0x26e0c384690156) (w 0xb449d80db11e5 0x7c2016c09b1206 0x12c42c409b965a 0xf0c5c7402d805a)) (q (w 0xb4569404b8712 0x2ae0e582e0805b 0x36e0798c831039 0x24dc2af811191e6) (w 0xb44888c090ba2 0x11ac6c4414b914a 0x24dc4798a7302bb 0x52c48e855b0aba))) (q (q (w 0xd0c10a414b914a 0x23cc0ae89da82fb 0x22940a589270aae 0xd4455e414b8a96) (w 0xcf44a5895d0d2a 0x30ac4e586f7067e 0x5760d584ab08aa 0x1c5c623894f0131)) (q (w 0x1fe40bd82771416 0x2ec06c83310d22 0x22f414481ab02ba 0x11ac08080f9056e) (w 0xbf407f881d10b2 0x1574479867f01e6 0x24ec45288dd125e 0x57601689110296)))) (q (q (q (w 0x2af436181390ac1 0x252c4ae8c790132 0x19fc3d38797129e 0xdcc628413985fa) (w 0x1f40f4870b0ac2 0x311c20e813b0132 0x1e5c15082d705b6 0x19fc06280d90d22)) (q (w 0x2f0c09c86f70dba 0x61e25582890202 0x1c5c0c381e70115 0x2f0c33f82fd0272) (w 0x244446e892f0202 0x31e209cc8bd005a 0x61e144855707f6 0x69c0cb80e10069))) (q (q (w 0x110c22284850666 0x61c49385cd0a06 0x207407c883f02fe 0x4e407982fd0472) (w 0x22f407f810110b2 0x229422a88dd125e 0xb4488814b1276 0x53449b815d123a)) (q (w 0x23cc06d8926806b 0x229401a855f0aaa 0x1b412a8a14806b 0x2c6aa406d93fa) (w 0x140c0ec8b43073a 0x1b43df8a7681c3 0x140c06d80e10692 0x197431485691812))))))))) (q (q (q (q (q (q (q (q (w 0xb448880ff10b2 0x330c6a78b3c81b7 0x2cdc20389cb1786 0x115446e892f11e6) (w 0xb4488867b0956 0x1ea40514139923a 0x18342d080a08297 0x198c0fd825f0562)) (q (w 0x257404c8bbb02d6 0x314543814b129e 0x12ac080867b01b2 0x170c2438b3f0356) (w 0x46c12f40a1967a 0x1ebc5dd814b8bf6 0x1bdc37e833f12ba 0x170c0508c2b1396))) (q (q (w 0xa2422a8b3f167a 0x121c0d5867b0956 0xcfc4a581168143 0x2f0c61589cb0dee) (w 0x5360d582890202 0x1ebc27e820f0295 0x1dc409b85c30efe 0xd241ad8c290eda)) (q (w 0x257455e8b031776 0x19742f584551296 0x15cc1b5867b0956 0x52e06280dc826f) (w 0x1bdc61582a101b2 0x1cbc05081370dba 0x6ac09c846b029a 0x237449780db123a)))) (q (q (q (w 0x40449385eb006a 0xb448884550956 0x22f46c48289114a 0x2c1b583448143) (w 0x11441a48b430222 0x18a4016891108aa 0x17ca06dc5030ad2 0x11145e18b3f17d6)) (q (w 0x1d5c3ad89850f5e 0xf145bf846f01b6 0x147c2dd83330b3a 0x15a46048503032e) (w 0x68c0d5891d014e 0x17ac01a88dd125e 0x244422a88a50202 0x87c2fb40db805a))) (q (q (w 0x7ac1a0813b080e 0x18f412f843f072e 0x76c2dd82c108e6 0x24bc48e83291812) (w 0x1ca44c2892711ba 0x3640628a8701ba 0x1ebc15082a51786 0x1d5c3ad86e70e02)) (q (w 0xd446e892f0ebe 0x115445282890202 0x24ec06d802d1222 0x24bc06e4137924e) (w 0x332c557413991ba 0x270c38c8beb04e2 0x4e62f58139147a 0xa840a6c119188d))))) (q (q (q (q (w 0x1a4409c86df1386 0xa2446e892f01b2 0x15c03f809a8273 0x15cc235838f159a) (w 0xa941998b370dfa 0xa2428381391396 0x31f4051407f8bd6 0xd2c08b8b3d17d6)) (q (w 0x4442dd8153080e 0xd2403f891d1812 0x36c09b845101f2 0x24bc08080f3103a) (w 0xb4488845511ba 0x17ac1448035114a 0x50a03fc93b124e 0x2dfc518811d006e))) (q (q (w 0xe6c41f83ad02fe 0xb5405d8bc301ae 0x237449782a1054a 0x277c135822e8137) (w 0xd9c5a140a38dfe 0x45e1a2800b01b7 0x68c0cb851f078a 0x54c40e80a30136)) (q (w 0x4441b580f30202 0x24bc05385690a06 0xa24452845511ba 0x216425284a90c52) (w 0x26e0168911095a 0x30ac06281010271 0x6ac01689110512 0x24ec03f809b123a)))) (q (q (q (w 0x28e45285eb124e 0x4465408d0d15d5 0x272c19f80f90d29 0xf3c58982891786) (w 0x28c37f89c313be 0x129404d891d0356 0x28449d807f0952 0x115446e892f124e)) (q (w 0xd4452802d1222 0x10203fc5eb117a 0x40445280f90272 0x10601689110512) (w 0x3e40f680270505 0x1bf437f8acd13be 0x4040e589cb054a 0x25040f540278512))) (q (q (w 0x2cb45f5817b081a 0x11544f883310ff2 0xd4452802d1222 0x51a04dc46b0bd6) (w 0x2860f681eb04e6 0x252c49f8b3d0135 0x3145e180a10dba 0x2ec16280d101b2)) (q (w 0x24bc4798041004e 0x22940e5803511ba 0x115445e807f0202 0x31a2020c02d1222) (w 0x26145f9809b84d6 0x7aa050c6df0dba 0x3e454380a104e2 0x2374497804102a6)))))) (q (q (q (q (q (w 0x40445281cb006a 0x115445e828900fe 0x22020c02d1222 0x1a4452b80ed0136) (w 0x24bc1a780f90236 0x22940e5803511ba 0x2601689110202 0x253c6ce87170115)) (q (w 0x9c452b82b30e0a 0x17ac144892f17d6 0x6a434881a50356 0x4040e580f911ba) (w 0x24016891108aa 0x10445281a9034a 0x64a004c8bd00fe 0x11540808d9d0e0a))) (q (q (w 0x6940d4802d1222 0x6ac49788dd01f2 0x295c63c40418512 0x6a434881a5125e) (w 0x31a449e407f91ba 0x1c2c4c28a5504d6 0x46c020807f0e0a 0x40446e892f01f2)) (q (w 0x1060d4802d1222 0x14cc1a786e311e5 0xccc2908d6b09fa 0x295449f8b3d087e) (w 0x1c2438589850f1a 0x3145e1807f0e0a 0x24742bc8041058a 0x237449781a30356)))) (q (q (q (w 0x72c0048937006a 0x115445e8101114a 0x122020c02d1222 0xa940f580d90d22) (w 0x1c244e18acd0542 0xd446e892f0e0a 0xa2408088a50396 0x295a03fc041117a)) (q (w 0x7aa045c92f05b6 0x28f437e8acd1832 0x24bc06c86910116 0x34fc5f9408b91ba) (w 0x9a04dc33b066a 0x2794566809b042e 0x272c15286f70dfa 0x24bc03f8c790116))) (q (q (w 0x22940e5803511ba 0x115445e82890202 0x3e4020802d1222 0x128c255819e804f) (w 0x23ca020c02d1222 0x207422882311906 0x277c221848701e6 0xa9437b86ff1296)) (q (w 0x244422a892f1396 0x3e40208289005a 0x19fc361407f924e 0x2dc42a1893b0b76) (w 0x252c4ae84510692 0x15b4016891108aa 0x311c15040418082 0x24bc15880410dee))))) (q (q (q (q (w 0x36434881c30512 0x23740e481c500fe 0x10645e892701f2 0x2b34150804903d5) (w 0xacc38287091386 0x24bc06c808b0d22 0x10403f828911ba 0x9c080803501f2)) (q (w 0x229445e8009126e 0xf146418116806b 0x140c1f081970ba6 0x68c0d5891d1812) (w 0x15b4079881d006a 0x24dc01389270c52 0xb448888bd0012 0x266c482b7114a))) (q (q (w 0x19ca013c5d10261 0x2201ac6450986 0x4fa020c0f31ad2 0x1044814049856a) (w 0x22e0f2810880ff 0x24a04dc06b024d 0x21340e187ef0692 0x28340328a8d162a)) (q (w 0x1af439b879301d6 0x1d3c07180df0e1a 0x68c5758b970ea6 0x143c28b88fb0c22) (w 0x367c19c855d02ae 0x20c4175865b0b3a 0x1960e688af0136 0x1943c189df15d5)))) (q (q (q (w 0x127417580a5120a 0x18c4317809b1062 0x73445784531206 0x1961b5810508da) (w 0x16447b80231205 0x22bc05d850703ba 0x8e065883101a2 0x24e18881551769)) (q (w 0x22e03584610115 0x59c4fc86410125 0x127401180650116 0x240c0e688af05d6) (w 0x19404d883080cb 0x141c011805911ee 0x8e0e688af08c2 0xc040b684b114a1))) (q (q (w 0x31cc58a8b4280cb 0x10c2f386248117 0x26e1d3811e8127 0x4658080111769) (w 0x106433a80750c0d 0x12645da84bd0bae 0x2e942d38b110926 0xa8a050c63f10e2)) (q (w 0x28e14482dd132e 0x2ee24984991769 0x37e25c84bd1769 0xc451b8cb90295) (w 0x156c13887190e36 0x484203806e8063 0x7ac0f887bb0392 0x88c56687810f5e))))))) (q (q (q (q (q (q (w 0x2314018831f038e 0x1a4c35381ab0ab6 0x9c414480b9188e 0xc608c88fd05fa) (w 0x1f6438080b11855 0x5242e1829913d2 0x1a9c16b80dd00de 0xbf414480b9188e)) (q (w 0x7ac0e481f10232 0x1be0d5855b04e2 0x32e40818983076d 0x2b343d7806f0002) (w 0x156c462816d0446 0x2e462386930356 0x23f417e82710512 0xa62000c0310232))) (q (q (w 0x1c5c2e1895d13d2 0x2f7c000831f1782 0xb5c62380310b3e 0x23f414481190172) (w 0x617e8271118a 0xc628185670b55 0x1be0bc875d1185 0x18ca020c0050081)) (q (w 0xedc34540b18afe 0x38e5bb8be081bb 0xb2076c28d00fd 0x13c36940f9851a) (w 0x13e21589ff1586 0x40647b80051221 0x17240e78b690489 0x56a081c3050476)))) (q (q (q (w 0x324a08bc15f07de 0xa9c5d2411b8026 0x3c208ec27b02b2 0x6f45bd411f854e) (w 0x28c42db83450a3e 0x8140eb8367073a 0x140c0a785410a7e 0x49e1f184328243)) (q (w 0x21aa098c02d1221 0x196a09bc64908ee 0x7344724139893a 0x51e00288308287) (w 0x51414d81430519 0x52e00289008287 0x22920a9c0050059 0x24720acc897000a))) (q (q (w 0x57647c815b800a 0x57e2588993038d 0x2e20bdc059027d 0x61e14582d705ee) (w 0x24120c9c0050261 0xe740ca419f8082 0x140c4fe84371686 0x11e023819c832b)) (q (w 0x1c343808a5d054a 0x3b20cec28905fa 0x11c15941a78572 0x3ec00d40478512) (w 0x1c040ce82a1054a 0x67a00dc2890006 0x302c09840fb85fa 0x13040c9884c833b))))) (q (q (q (q (w 0xbcc17d819d0353 0x32b207dc0fb0202 0x5a60b482dd132e 0x343a0cec28903bd) (w 0x296c08c8c2b0392 0xc14482d705b6 0x359c0aa411984e2 0xc5a0aac2d505ba)) (q (w 0x7160b381911652 0x140e3c67d1201 0x7260cf846914e6 0x73614481190171) (w 0x209a0ebcc4f1069 0x5c40eb81cd189e 0x1c744e18a370f5e 0x2bc18f87190e36))) (q (q (w 0xa240b38191031a 0xb5408c803c82e3 0x1f643738701033a 0x18d4320858f133e) (w 0x128c1fa81351362 0x9c418884f509f6 0x20d407e81f4807b 0x2e416e814681fb)) (q (w 0xa2401e849d01fa 0x52c0b8829b04e2 0x29cc15b819f0392 0x27c504854b15ce) (w 0x12640b1403d88d2 0x5a407f88f881fb 0x6a4057829b028e 0x4d427d84d10322)))) (q (q (q (w 0x2b9c53980fd1aae 0x42c314809f0512 0x3f623482c30c7e 0x270c27d87190389) (w 0x12640aa82a1026a 0x228c48d877b0356 0x42c31f82c301fa 0x2b9c04f8289007a)) (q (w 0x6b4098846914e6 0x3b408081a701f6 0x3ee06b8db6807b 0x18a405385e10329) (w 0x1a840cb40fd8ad2 0x18a462c88c68233 0x5562b489da8297 0x21c0df85b10039))) (q (q (w 0x1fc005863f056e 0x15a40aa846b0296 0x760ae81a70a06 0x220c14881370f61) (w 0x314c51987b90422 0x29c31f85df0576 0x207428185691812 0xf40d3801d1026)) (q (w 0x904428401d835a 0x183c15981c315d2 0x59c386895d0cca 0x137c11087b50f52) (w 0xfa433f82fd0abe 0x67c01e827105c6 0x23920a5c5bb003a 0x9040b38bc10956)))))) (q (q (q (q (q (w 0x9c4171814b1096 0x740cf867f05fa 0x2f020a5c5bb007a 0x59c0c280af12a2) (w 0x67c33f82fd0482 0x16ec076803d003a 0x3fc44b40af834e 0x69c0a580af108a)) (q (w 0x2b41158952815f 0x3fe12c8b290152 0x59c5e084ab1201 0x3fc17188570482) (w 0x2ba45a1804d0016 0x228c48d85030ad2 0xfa41f180af126e 0x18a42dd85d307e2))) (q (q (w 0x67c33f82fd034e 0xe74076803d003a 0x134604815c809b 0x5b40af404d807a) (w 0x2a1411240af8cfe 0x301c1e182b716f6 0x69c03f81630b62 0x140c02680ed003a)) (q (w 0xf40ae8c090ad2 0x52e0b18b7e809b 0x3b42358ae702b5 0x11ac57388f9009a) (w 0x3b2026c0ed009a 0x2b9c0ae41559906 0x24040cc87ee82b7 0xc7c255871b11ca)))) (q (q (q (w 0x2f4a0afc67f1782 0x3fc0af816700da 0x49c1a48051015a 0x314c2d381d912ee) (w 0xa6c1a28087180e 0x2c0ad845300fe 0x18a40aa80db0116 0x67c17e81a7099a)) (q (w 0xe841d380ed003a 0x16ec2b48503009a 0x7601e815d1812 0xa7422e82010b9d) (w 0x11405f8233112a 0x1c644e182d51496 0x1c7c3b9871b1446 0x13617d816d063e))) (q (q (w 0x31406c80b50299 0x6ac6db80b90052 0xbf422e80030512 0x2644f489b88053) (w 0x26740cf82fd02d6 0x2e0c3dd859d0b3e 0x1dfc4a7895d0f6a 0x1b9c16a82db05ae)) (q (w 0xa0464286df0dba 0x101c00182710356 0x1b600e8559007a 0x36da014c3390051) (w 0xa24095408788ba 0xa6c04f82710d02 0xf403f801d034e 0x21e04388e48117))))) (q (q (q (q (w 0x2a8c2ce87ab0f75 0x2a544264099933a 0x1e9404c8a4b009a 0x36402d819f0d22) (w 0x21c0368029018a 0xce422e8147013e 0x101c34082710116 0x10447288fd1202)) (q (w 0xc293829b011a 0x141c0d381ad007a 0xa603f8a73003a 0xa6c33f8001013d) (w 0x1365668a588003 0xb6c023813b0e12 0xc0c380b9015e 0x314144867f05fa))) (q (q (w 0x2e9c088404781b2 0xdf4622805b0c1a 0x1cec3a987850fb2 0xc023825b0036) (w 0xce42ae867f05fa 0x1f12023c0c50356 0x182c00d859d0f0a 0x6e0d5825904b6)) (q (w 0xb6c09d8c4914b1 0xfd400d81870172 0x21c06280d9008e 0x15b415b813f0512) (w 0x157419c80011202 0x7400188e511fa 0xa403f829b08a6 0xf433f82fd034e)))) (q (q (q (w 0x2a02000c07f000a 0x2fc16a8969090a 0x1e143c1870113be 0x157442184fd188a) (w 0x213200dc01d0356 0x292c0968a9502da 0x9c4203809905aa 0x51c00d89010d02)) (q (w 0x114c0d6803d01f6 0xa6c2ae8001033e 0x7419c81a700fe 0x27c014804111ca) (w 0x1ca000c15501da 0x16444b401b81e6 0xad40028008803b 0x8c47c4009827e))) (q (q (w 0x401ec8e50053 0x5644be80090ad2 0x3552004c13f056a 0x11e281812106de) (w 0x452004c0091411 0x7043348c8904ca 0x1acc35d895d0e3e 0x1660bc82fd0006)) (q (w 0x4fc15a811f0261 0x15a4281811880db 0x5d414f80e080e7 0x1cc0dd82a910d6) (w 0x5402383a1065e 0x140c15a8c590026 0x196a023c6290ad2 0x291c2d884990556)))))))) (q (q (q (q (w 0x17843208162810f 0x35f2045c01f0cae 0xaac04584930c9a 0xd140cb8c070552) (w 0x2c0238c53010e 0x542818c590026 0x4e15a85690c52 0x21ac02181610035)) (q (w 0x5600084f10c9a 0x3cc5db855f11c9 0x2a45768b290d32 0x60c00d40438122) (w 0x10e0b382fd0086 0x10c603801503a9 0x78404283450526 0x314c14d8053048e))) (q (q (w 0x93c0e1824d010e 0xf9c1ef814f0a82 0x6042818c771926 0x41423680130242) (w 0x15a415a80090002 0x1fba00ac629027e 0x1448088e50f82 0xccc01b80330152)) (q (w 0x6f428f81970b3a 0x324c12783df002a 0x53c2a080530536 0x4c090818118ee) (w 0x114c09f8629056a 0x41423685690a06 0x5603680090002 0x2400a84650201)))) (q (q (w 0x8c15a8896802b 0x4098800511ca 0x5740048465027e 0xf200ac0150202) (w 0x23dc44b8465023e 0xad409880050002 0x91a011c009027e 0x2404014867d0026)) (q (w 0x23dc23288e5112e 0xad401180090002 0x4e0c9813f002a 0x1334004805f0001) (w 0x200ac36b0026 0x8e009813f003a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1892376),(1,67),(2,2072663),(3,77078356138427324688670882),(4,15503917108),(7,1720445434923434078),(8,626465669925677033867456012374),(9,15502934068),(10,15502745652),(11,549707644649591406868825366685),(12,15237587135461690163238),(13,1294361),(14,8412530541509596594201),(15,9335043392732535292066),(17,1040456869523144756),(19,9408924972660920139873),(20,1026867998939750425),(21,9408965512752537133215),(22,2064609),(23,9335137989765186732189),(24,1085494519158710445),(26,1148553159608090783),(28,8892375592454497632431),(29,125359158239381),(31,76473450461726244798365864),(32,87),(34,572010483016966175),(36,1384500),(37,70126110248360382553465030),(38,128452205711714384043384870),(39,4888635188179817655714665247334560),(42,572019278640160788),(44,5699674049663629980375136101277721),(46,1391668916484743209),(50,38690312250155342844592159),(51,10330573038178409807889),(55,316946805790544185250068004889),(56,178283314408939000453610389508),(57,127008962617508),(58,105016045478050),(60,1148557008301318303),(61,42041054615508068115742951271843471505),(62,4722938496653478740015),(63,252),(64,945862058669541020986854334526),(65,1139543212245450940),(68,77078356093389130666623135),(71,1148557009375322271),(73,1126035161940918427),(74,123160269267102),(75,72845418376549429549342860),(77,9408947495057036656859),(79,1253428),(80,9408979020804116979798),(81,2287634982310661824532),(82,1148557008301424797),(83,140203236565199),(85,4058747622506614882345),(88,135255299915977),(89,9224480046622554079381),(91,89464347903039054343880721),(93,1139534415615606870),(94,49020961637157307526595834805215182854),(95,1387164214594281513),(96,38687913894178391631069209),(97,12819210398),(99,981897982156251301),(100,702645110525304853),(103,13023815695585320837125),(105,76473782548157218990866613),(106,93096623288784281955377193),(110,419245490366227132707577839303655550033940),(111,1148541615004549206),(113,314468810091802611547631722500),(114,1441221707330428945),(116,9335183037310023884969),(120,1139543212245614760),(123,9408979020254427988142),(124,15100739608),(126,5132043913184570748964880701096104),(129,1052364497245904287028566442031),(133,1148557008704381135),(135,76473781926588441193521193),(137,1531277204183556121),(139,932349587209052314),(141,1013429226996031635),(142,76473450461726244731166882),(145,8302034753246813479057),(146,8560262142083443753095),(148,140204713017405),(149,316943179012909688331753037853),(153,1139534415682822360),(154,9335178533160573698257),(155,8523427207879213932722),(156,1139540463197847709),(158,30225949719762040749342724),(159,1474612),(161,76472970706735201507786805),(162,16980410468),(163,16979820572),(164,911162558709727160407928733737),(165,14631420108),(168,9335137994715203707037),(169,1843287),(171,13134568226422474448969),(172,1376296),(177,139102852333772),(181,14093884491595690663998),(187,316946806270231605255845838884),(189,8412152194057900466201),(190,1085493419445952713),(199,572010482547023901),(203,127008962543780),(205,21269940117221808666854707741516439590),(207,2080894),(208,279807698175895001061283725344),(214,163),(217,6247229766788497535056872976039942),(218,10773389486384832880644),(220,1139543212379906212),(224,1720445434923434043),(227,131950053417046),(233,10847144907794660253702),(234,8781690636508851830944),(236,628947897750361596845895565510),(252,626470505997975950500354900137),(254,1878056574850080793),(255,1878049427688955933),(257,8892375593003582464162),(259,11806492721256757272593),(260,9372031484513433788581),(262,8892393620598513016977),(264,102266259734690),(267,13209201878897367883817),(268,980486596373007170792585642030),(270,10920981455021548027940),(275,10920936402532599889945),(276,1638472),(283,1589824000681746461),(289,30225802132270614308765700),(292,4722645739035448025113),(293,8892362082205639770281),(296,9335137996364336988305),(297,316951037953331121976131436582),(302,135255098351771),(307,135256105328856),(315,11806492737751914717201),(316,1144046262788145343),(318,1085469776657326242),(319,9335137996364538290321),(322,89469365845299857287593992),(326,16979787800),(330,102266662445202),(333,16979918888),(339,9335137995816192155848),(343,2596462899286431431994423353262112),(351,8892407117650882560162),(355,16980426854),(360,257522057164172478927826354196),(361,15975497418159247663142),(388,1148522919883980959),(407,14631461010),(418,112163609419908),(419,125358017388676),(422,13208377720165357969481),(436,126457663250566),(443,11806492721256891645981),(460,9335097462319832858797),(475,11363649242107861958661),(478,9335065933273478979741),(489,140204713033950),(507,631425893670464097780826914975),(516,1139543212245352635),(519,486445391383273513),(539,1144046262788145326),(611,170431214927919),(619,140203907547337),(621,1139548160047816861),(646,2292169806060729626904583720869896),(669,170427859386399),(675,1612349146651205673),(714,2292174757820739162940200808988716),(716,11806492730052984668201),(730,38689205319405180285091869),(828,5172633493308612027649046307143839),(835,229254349127700),(837,32038969451239472898449412),(840,1823994134176776196),(842,1842008532686258180),(847,1148557009711120574),(856,4722938467513333497888),(859,3449113),(861,3514649),(866,1445708811263516697),(867,3514653),(873,72846340934460285912645768),(874,9408979020254293754028),(883,3547433),(884,262474118076930293647676858374),(892,2531625),(896,3547445),(902,3547447),(903,1148550411634589793),(912,3547457),(953,3514721),(966,3481959),(983,3481969),(988,9335178522162302927010),(989,111225898279994892218925097),(1013,9335178533160573698252),(1041,169880721227796),(1075,71637415128356456089854150),(1077,1126026915805282482),(1079,15053034108739421585474),(1081,9076883578782177681577),(1089,140204712763580),(1109,13208422760010325221414),(1121,12987016787981905764377),(1127,12544240884267293581337),(1129,812122821762973238486863740936),(1130,51509735027119074365772026651791638532),(1188,169328817643545),(1191,3383607),(1193,9335097462319832473764),(1194,14093884496544566927422),(1196,140204713017564),(1198,3383679),(1204,140204712886460),(1210,38690312137562053356797984),(1218,3416405),(1230,140204713017532),(1233,4722938473011025854496),(1239,16576921686),(1244,262470492037476332793191841836),(1249,3416373),(1253,3246933230887956152340),(1255,119307279974472),(1256,2924885),(1261,17114661080),(1263,3514709),(1266,3383655),(1269,9335137999664684245200),(1270,9335065933273479381197),(1284,15571149016),(1286,170432825540646),(1299,11400542751697301381145),(1305,1139514621721690274),(1307,3449129),(1311,77078097798411661318832287),(1314,9335097462319832735945),(1316,170428463489062),(1317,1139514621251829917),(1320,2596462902913208890840510437507104),(1326,170432825565222),(1327,9335165022911514181800),(1328,1531277205525930013),(1329,1040430481714503832),(1330,626470506366937855769185632413),(1335,38687913894178391631069204),(1336,229254080528404),(1347,1787965337157812228),(1354,1148557008703971487),(1356,169328347742233),(1359,1783483730447679532),(1362,21269940117223320082491742647799644192),(1367,10920981453922841731110),(1372,1387137825643986969),(1373,12138353934861957496840),(1377,126458804101254),(1382,3481897),(1389,135255299989705),(1396,127008962560166),(1399,9408965512753745215647),(1405,2596428236965737314760591606677542),(1413,15237906878391454023718),(1416,1139548160853319868),(1438,15053020599040051101762),(1449,106390195064580722116984864),(1450,9335137994716411928752),(1451,140204712624237),(1453,38689205319407381657157652),(1460,14094708658575849693231),(1462,6896281737547436925804364555321364),(1463,15436906723),(1466,106390195001530327132381216),(1467,218257487503364),(1469,71335183677961894102401192),(1478,10330573020586693566469),(1488,11342102552),(1490,1139548160853319900),(1498,119860593524822),(1499,316944084415979791197355114504),(1500,1441222258025955360),(1504,38690312196110496035110944),(1514,252559716987521837668862312452),(1516,9335137999664684048585),(1518,197366498344998),(1519,122408425186410819356295234),(1520,119688342092277903713206338),(1521,1026929028479910053),(1524,1878051628054192153),(1528,119310434631777),(1539,129757876101316),(1540,130857387728993),(1541,140204712902846),(1547,1085491220154228896),(1552,9335178522162974015650),(1557,11363649242107862130708),(1560,1878041181351747609),(1571,1819512527668027438),(1575,169328347856925),(1577,9335097462319832539309),(1583,9408979023553700946079),(1591,71335183677961895713243333),(1592,9076870068535266394151),(1595,9076870068535266394247),(1596,1396172513494868009),(1602,31435797822528365793714184),(1609,1013429226996031622),(1613,1842030525804879918),(1615,2596405950114729802901514191421465),(1641,631424986976067851716553605279),(1655,9335137994714465509540),(1663,1139548706112372898),(1664,1148557009710866622),(1669,8892344074404334141599),(1672,9335183037310225391812),(1682,1148557008569860269),(1690,9335137994716478775460),(1700,11474370266987869544486),(1707,9408979023552426246306),(1708,1148557008100360354),(1710,9408979023552627327135),(1721,187470289715229),(1722,436897545923739677),(1773,8892393620597372477615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2566788 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc406985d519fd 0x8c2818c09035a 0x14480856d056a 0xc603f8013027e) (w 0xce0018b8d16ed 0xde25182f31815 0x98c2f881c11371 0x138c5dc816b04da)) (q (w 0x5e417e8b5316ea 0x1f443b687190006 0x15d42b48022807b 0x2dd409e843e8087) (w 0x1dcc07380ef171a 0x2ee438d871f0d6e 0x8c44b850704e2 0x1a0401e898502f2))) (q (q (w 0x5403f800511fa 0x2422980130062 0xa4409b403d8002 0x177c00f82110296) (w 0x67c6298a45014e 0x8c01e85031812 0x1402188e5056a 0x54009813f00fe)) (q (w 0xcc5f04015835a 0xbf413880591782 0x122c60485bb02f2 0x1447e8023112e) (w 0x2422980010006 0x4c018867b002a 0x2543f540098092 0x1ee454a85df1812)))) (q (q (q (w 0x240cf863f1aae 0x6b400a848500fe 0x4c26680310bd6 0xaea004c629027e) (w 0x125c0a54013852e 0xb5416e8883028e 0x302c6ab82f30182 0x2414480010c52)) (q (w 0x11d40a54015835a 0x7e31f88830cae 0x7c52585b5028d 0x177c2ee80150946) (w 0x40bc81ad0012 0x1b5426280c2802b 0xbcc06082d5003e 0x54604869f07a6))) (q (q (w 0xa2431481790d02 0x114c2f580010012 0xe0c4394015833e 0x18fc4b48c210406) (w 0x58c047884c8047 0x2f64011847501d6 0x9c38782bb0452 0x54480856d0ba2)) (q (w 0x41414b80050c52 0x67c0d680090002 0x8a423288f6802b 0x5600a8023800a) (w 0x2a6437b895d001d 0x19ec1bf81970346 0x1974314890103b2 0xfb425185bb002a))))) (q (q (q (q (w 0x140c00280231812 0x2400082290ae6 0x2ed43208475174a 0x8c604800507da) (w 0x8a42b98503148a 0x7cc1bf8ae8801f 0xfc2d381b9180e 0x2132013c009052e)) (q (w 0x95c018c0eb02ca 0x1904049843704f2 0x19740028629176a 0x29140118c09002a) (w 0x9c00785730a06 0x2414b80010452 0x1bdc4a78a5c804f 0x213417981648067))) (q (q (w 0x1c1201ec0eb1492 0x84412e803d14e2 0x68c0cb89530666 0x2ba40e180331572) (w 0x9c1af83f10bc2 0x18a42818c09001e 0x5406884530512 0x15cc011800510e2)) (q (w 0x3e00480010452 0x2ddc0388261153d 0xb5c08480e701de 0x86c0bc867f1772) (w 0x252455c8c2b076e 0x253c4e186bb0e2e 0xa2400187050e16 0x2400288f901a2)))) (q (q (q (w 0x2cf422140278002 0x2f0438c84af130a 0x1a5411a823d1772 0x283407380ef17aa) (w 0xedc0bc867f05fa 0xa2400185271856 0x2400288f901a2 0x78c37440338002)) (q (w 0x2ee408482db16d2 0xbf4506831b05ae 0x3bc14481790cfe 0x1bdc4ae80d10a4e) (w 0x270c38c86ff0d76 0x8c00780270066 0x2400288fd002a 0x922007c4530002))) (q (q (w 0xdac5f8401585ba 0x8e0008105001e 0x195c09a807b0fd5 0x1f4407280810fde) (w 0x12740c18c310e32 0x240433e8015028e 0xce41b5814310e2 0xbf4082800511f2)) (q (w 0x1ad405e81d2804f 0x5bc05181ff046a 0x5a019c0d10006 0x16b44398bb50976) (w 0x60c532802f1a16 0x9c0198147093a 0x283407380ef0386 0xa419c857505fa)))))) (q (q (q (q (q (w 0x213401188f70286 0xa24314852701d6 0x21c4007836b08a6 0x4082800511f2) (w 0x7f400740178012 0x4004800511f2 0x6a00bc0170e0a 0x11b408580bb0112)) (q (w 0x3c1b58017033e 0x4082800510e2 0x355c2d880de802f 0xa52011c87112b2) (w 0x21ac0ec82c90236 0x190423d8ba50cae 0x13b40ea83ed02c6 0x11b401185690a06))) (q (q (w 0x1400b800f06d6 0x40828009052e 0x9e401840278c52 0x7646498c7700a2) (w 0x58c3208ba50126 0x11b401185690a06 0x1400b800f06d6 0x40828009052e)) (q (w 0xf2018c0270c52 0xce1f583e918e2 0x14fc0e183f10079 0x1bdc4a7803315d2) (w 0x24c32b82d51292 0x142b485030c52 0xf60008009052e 0x8442f08a630a81)))) (q (q (q (w 0x9c018803d0c86 0x15a4281839910e2 0x2414b8005002e 0x9e3148001020a) (w 0xbf433e87d10101 0x7cc199890114e2 0x2dec6038653023a 0x67c01385b100e6)) (q (w 0x114c31483990046 0x3442b4850310e2 0x11b40048297000a 0x3c1b58001020a) (w 0x31bc6034027802e 0x3f2018c5690a06 0xcc574853f03e6 0x68c54c86f7129e))) (q (q (w 0x142b485030c52 0xce0008009052e 0xa5416681171099 0x34197886b01d6) (w 0x24c0198197068a 0x2ec27280310c9a 0x124c24c84f1054e 0x14314846d004e)) (q (w 0x40828009052e 0x5c281800f06d6 0x125c24f814a801b 0x5e3408014801f) (w 0x41450485750575 0x3400482970002 0x1194472400180fe 0x2392004c04113b6))))) (q (q (q (q (w 0x242c4800d82a6 0x62425f80108013 0x39407587ef109a 0x16f433487d90e42) (w 0x203c47d867d05fa 0x142518901120a 0xb400684650572 0xd1a008c0090002)) (q (w 0x194c5d286d30b5a 0xda4274800b00ee 0x185c0fc83e7009e 0x161400086330c2a) (w 0x8a4008802d08ca 0xb415c828c8023 0x26004819e804f 0x20c430482590145))) (q (q (w 0x13cc0b1849d07d2 0x10ac4f681f902ce 0x18cc30b8133182e 0x6a018c4650b12) (w 0x19f400a8147077a 0x1417e80311202 0x342328011005a 0x12401380d10012)) (q (w 0xa2417e8a6e8013 0x1f42ca82ae801b 0x4617e85bd0cfe 0x9b42d081af02ed) (w 0xce6a48a5c8063 0x26a01ec1cb0439 0xfe00086270972 0x10e15182d5003d)))) (q (q (q (w 0x11e19f81b105a1 0x4fa027c4c519a5 0xa5c1774051855a 0x1660dd813e80a7) (w 0x4fa02fc2ab027d 0x28cc09f406d85d6 0x1ce1fb813e80e3 0x4fa03bc29714bd)) (q (w 0x7409f4007800e 0x1ee55d88d2803b 0x1f62bc8d111621 0x233a03fc0771205) (w 0x1674242815713a2 0x1a2a040c6550cae 0x98c3584085819e 0x33c5ba4087839e))) (q (q (w 0x442578bdf167a 0x311c16b8c9b0d22 0x30407380ef00aa 0x1a2a008c97501a2) (w 0x11c61887d10382 0x231447e80d10672 0xcc0e784ff0512 0xce2de85530062)) (q (w 0x27944ef834d16d9 0xb544a486f70dfe 0x18d430686370cae 0x111202ac46101a2) (w 0x1c044c280e70366 0x1f643e881cb03a2 0x127402a895504a6 0x34423080151062))))))) (q (q (q (q (q (q (w 0xa2446288fd0066 0x240c17e85bd0aa6 0xcdc03d401591ee 0x1a2c4dc80cd00c2) (w 0x12bc2a9895d0382 0x118c20382af094e 0x326c43740558b7a 0x1ea418d88c30be6)) (q (w 0x12bc02a87170ed6 0x21c0d082af04da 0x16f42a9817908c6 0x156144840705fa) (w 0x2132030c00111f5 0x2f742a3407b800a 0xa1c16380898396 0x26742dd822d00a2))) (q (q (w 0x28fc03883d305e6 0x6c03c84c115de 0x6b414d81450026 0x18fc31380090002) (w 0xdac3138adb005a 0x1dc133402d81f2 0x2364ef84408117 0xb7441881391205)) (q (w 0x167405f809185aa 0x2132049c40f00ba 0xbcc48289af1aba 0x253c63c8a5d0a76) (w 0x72c1448c4f0dee 0x225a04ac00111f6 0x23e400088fb0126 0x9e04f8105004e)))) (q (q (q (w 0x1c24129878d1155 0xbf452e85bd0cfa 0x127404a88308127 0x24c48289af0046) (w 0x72c04589010aaa 0x240c00088fb112e 0xae40138469013e 0x3c0158a4a8047)) (q (w 0x3e31f86530caa 0x19fc13b80190e2d 0x225c0e5802311ee 0x6600088fb0572) (w 0x62c418818f013d 0x12c418380190fde 0x86200cc02311ee 0xf43dd81b5051e))) (q (q (w 0x1ebc36b8c790566 0x2a1c348894f146e 0x16fc38b871b0e3a 0x18c02d80f50b82) (w 0xbec5db81a1063e 0x9c434085550396 0x447d88c5080e 0xae444b802311ee)) (q (w 0xbec08740279202 0x2c404f802b91f2 0x23ec01388e5139e 0x59c15c88970002) (w 0x64482863f135e 0x273c26b40279206 0x15e4015405b91ca 0x447d809f13b6))))) (q (q (q (q (w 0x240c31f82b9112e 0x644828027021a 0x152c05b88e48033 0x23e451b89db0162) (w 0x4ac38d8905135e 0xa2413782071346 0x447d81cb05ba 0x1a464288f8804f)) (q (w 0x18cc02d854b0af2 0x19fc4808905135e 0x43416e80270d02 0x59c01188f7013e) (w 0x1fbc137817f1062 0x213415c8897030a 0x273c05840198032 0x2354021402791ca))) (q (q (w 0x6940128679009e 0x7ac14282f3109a 0x1b9c3808a490a76 0x5241a987b50e1a) (w 0x2ac47c80270336 0x8c47b88c511fa 0x447d81cb0032 0x241431f89af0512)) (q (w 0xae444b890104e2 0xb545ab85fc804b 0x1c5c0138599080e 0x1c244a788f90f5e) (w 0x1a7c1798c79021e 0x240413880250b76 0x8c47b800111f6 0x18fc4d782b9112e)))) (q (q (q (w 0x1d43024025920a 0xdc53740278d3e 0x5cc11b80d709ba 0x9c2ec8a4b1062) (w 0xb544ed848508a6 0x2c442bc80f10b4e 0x352015c63f10e2 0x9401588f900ba)) (q (w 0x23ec48289af0c7e 0x225c01188f70002 0x2ed2012c2890572 0x5044268259012e) (w 0x11418c84db092e 0x298416a864f1062 0x18cc229846b0106 0x23e42bc80f100ee))) (q (q (w 0x1c5c13b87ef042e 0x24044c28acd0f1a 0x24c3828709129e 0x72c01282fd14ba) (w 0x8c47b800111f6 0x6615c8019112e 0xa245258d751061 0x276c01384530bb2)) (q (w 0x21c42bc85a71622 0x18fc4d786811202 0x23dc00c867f120a 0x13437e40258046) (w 0x72c08780d5062a 0x241431f802511f2 0x447d80190cfe 0xae444b802311ee)))))) (q (q (q (q (q (w 0x1fc31940199206 0x154448089cf11f2 0x642a585550aae 0xae444b800111f6) (w 0x376c0384019813e 0x9e2188122804b 0xdda015c0d100cd 0x116362804385fa)) (q (w 0x182011c0050045 0x2040a3404d800a 0x13e2a7863f014a 0x20c2019c67d0065) (w 0x292c4a48485144e 0x130403c82d51aae 0x24144d7884d009e 0x2404407803301d6))) (q (q (w 0x6b400082c70572 0x12ec5da4033800a 0x62401382511a16 0xac15e87ef04fa) (w 0x1c1435a84c70d16 0x21c447e80031862 0x3ac42684ff008e 0xa2419c89cb035e)) (q (w 0x20c2001c0d10a9e 0x121424e84411ae6 0x1419c80d10006 0xcc15c8585051a) (w 0xa240a28001058e 0x11845d040038092 0xe0018005800a 0x56414680f30051)))) (q (q (q (w 0x2552011c0230006 0x16f44f2895d1156 0x5142a8804c804f 0x51c5f487188053) (w 0x117c16a806d0636 0xce33f82fd02f2 0x155401e80270db9 0x2741f9403d85fa)) (q (w 0xdfc1c284a30bb6 0x2c4528816300f6 0x1904108834300ca 0x1f424286150c6a) (w 0x20c0788b110812 0x68c02c803d1202 0x117c00082c710e2 0xbf400c828d02f2))) (q (q (w 0x195201ec1dd0cfe 0x169c2bc851f0c3a 0x3c42428032809b 0x4a00ec01d009a) (w 0x1064012404f83ba 0x1342bc80f10176 0x2ea026c8710b4e 0x1664388651004a)) (q (w 0x2b0c00583470249 0x194c27985ad10ce 0x18cc30a842b0002 0xe4a005c58308ca) (w 0xec3c8825905a6 0xfa402885330c12 0x2ec02580590692 0x10ac319861b0016))))) (q (q (q (q (w 0x13fc472858308ca 0x1340a280230052 0x6400088fb009e 0x41c142402983ba) (w 0x9c38b86dd1772 0x24042aa82710cfa 0x64407800111f6 0x1b4a013c1dd05fa)) (q (w 0x2d54215827f17c6 0x23943f7858308ca 0x89c12c826f00ae 0x447d81eb03da) (w 0x68c0ee8019101e 0x160c01188e48077 0x2c2c36e404d8af2 0xa4005803b0096))) (q (q (w 0x154427f81cb009a 0x119400088fb11f2 0x2e01188e50856 0x8244f58409057d) (w 0x13c0148419004a 0x2c2d380f10176 0x13400c88710cba 0x447d81cb03ba)) (q (w 0x2414050800a804b 0x8343f7400b804a 0x252437f86bb0056 0x169c02480050122) (w 0x2c0ac80090006 0xe00c880f009a 0x15e42c1814302f5 0x203c0ee800311ee)))) (q (q (q (w 0x6402740058032 0x7400389048017 0x147c30b863308da 0x203c0bd85a710e2) (w 0x77400188f70032 0xf2002c0050016 0x21c400389050066 0x203c0bd80f1090a)) (q (w 0x77400188f70032 0x447d800b0396 0x17c0414007800a 0x2c0bd8005000e) (w 0xc47b8019101e 0x241433f8042800b 0x1c64075884d011e 0x203c00188f71386))) (q (q (w 0xe423640078032 0x18cc13e8bb50422 0x190432185ad0b5e 0x21c432b865b0c2a) (w 0x5642c280030032 0x40c06e400b800a 0x1d3c386870112ba 0x110c14487530e96)) (q (w 0x2ed404789050cfe 0x2134418849f092e 0x3ac16e82d705b6 0x23ec46288fd01a2) (w 0x64407845f0002 0x2c242800311ee 0x140ac804905aa 0x3a40be8bb4803b)))))))) (q (q (q (q (q (q (w 0x2c44041861d0c82 0x56416a801d11f2 0xd0c236401d800a 0x18cc69a851d018e) (w 0x185430e864101d2 0x92a012c5a70b0a 0xf0c1df8cef03ee 0x44c01082428053)) (q (w 0x1b1c4ef8109025e 0x1ad407780e706d6 0x2524343846d0dfe 0x117c0bc80490c66) (w 0xccc02240218196 0x185c4d7851d0cfe 0x6440788f70042 0x125c5da40218a0e))) (q (q (w 0xa4010883102a2 0x169c0128ba5090a 0x5642c280030032 0x2522010c01d000a) (w 0x56402480d11046 0x64407845f000a 0x121400e800311ee 0xcf419f80e2804b)) (q (w 0x5e433f804516b6 0x2ed2014c0cb08be 0x16b442680070986 0x25646ac80eb1292) (w 0x123401489050092 0x56443888c511fa 0x23dc00c880f000a 0x8447c801d0006)))) (q (q (q (w 0x26bc62f4005804a 0x2134438802f120a 0x94002883101d6 0x32003c019101e) (w 0x1b406880070cfe 0x9400580051062 0x644078179003a 0x6a001c00311ee)) (q (w 0x203c4388d590982 0x72c01389050032 0x564001800111f6 0x6400d880e800b) (w 0xa1c059802c800f 0x2dbc011808911ca 0x16ec003807311f2 0x340404a866f05e6))) (q (q (w 0x127405d80df1062 0x21c401f80050932 0x241431f89af0032 0x447d81cb004e) (w 0x2aba002c1590006 0x23e40bd80d50df2 0x18fc4808019101e 0x23ec0e58027120a)) (q (w 0x23dc0ac80030002 0xdc286400b800a 0x36203806b193e 0x32009c0190025) (w 0x36340827108c6 0x16c41a1805f0a49 0x302c01a814b003e 0x349200ec57f1a02))))) (q (q (q (q (w 0x74185830900e2 0x4c00688e50036 0x26bc00288f70016 0x15540e58027120a) (w 0x447d887102b2 0xc4808019101e 0x52c26d8052800b 0xd4102820b003e)) (q (w 0x407b8d011816 0x4a2005c6270c7e 0xbcc18480c10b66 0x98c57d400b8016) (w 0x2a7c2ce85c1039e 0x20c416b82db001e 0x23f400b80c116ee 0x3442a68047118a))) (q (q (w 0x213400588f909fe 0x2404340817901d6 0xa241b5800911ee 0x6440780030092) (w 0x1400088fb10e2 0xc4345400d8c4e 0xbd417c86710b76 0x1534023800d05e6)) (q (w 0x213400588f909fe 0xa24340817901d6 0x2402488f701a2 0x21c446288fd06d6) (w 0x64407800111f6 0x18fc00280031202 0x1674007400b8c4e 0x1a040bc8053154a)))) (q (q (q (w 0x2bbc47b8463080e 0x154c00c880f10e2 0x240447d800b11ca 0x19c42dd820b040a) (w 0x128c00080f70c7e 0x34040018c0b003e 0xbec426400d8c4e 0x1bfa007c2f3001a)) (q (w 0x11844a48333011a 0x6dc06480910a4a 0x8c24e85810b66 0x23940028019101e) (w 0x308424283090016 0x1c00688710616 0x131c04240138c7e 0x1bc3bb82d70e1a))) (q (q (w 0x118c34081791186 0xa24242801311ee 0xc2c1848c210426 0x231447e8007001a) (w 0x203c00088fb10e2 0x18fc00189010032 0x124007800b11ca 0x1240024007800a)) (q (w 0x241400181c68017 0xbf4008400d800e 0x23f40bc8289010e 0x203c00488f7118a) (w 0x117c00088fb0032 0x64407800911ee 0x1c482800b001a 0x160018901000a)))))) (q (q (w 0x23ec00c8055101d 0x241447e88c50002 0x340018901000e 0x241400a80050016) (w 0x64407800b000e 0x447d8005001a 0x10448180031202 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h27 h32 h41 h42 h58 h59 h62 h92 h107 h122 h124 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2566788 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3920,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1050 21),Z2024,Z2897⟩,⟨⟨Z186,Z4008,Z186,Z186⟩,Z1227,(R u101 Z2322 101),(R u32 Z3284 32)⟩,⟨⟨(R u27 (R u11 Z532 11) 27),(R Z4129 u107 107),(R u27 (R u11 Z532 11) 27),(R u27 (R u11 Z532 11) 27)⟩,(R u32 Z1563 32),Z2511,Z3570⟩,⟨Z805,Z1848,(R u124 Z2688 124),Z3780⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3940,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1103 85),Z2049,(R u121 Z2942 121)⟩,⟨⟨Z372,Z4029,Z372,Z372⟩,(R (R Z1310 u28 28) u58 58),(R Z2377 u106 106),Z3341⟩,⟨⟨(R Z669 u69 69),Z4148,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 (R Z1632 u28 28) 32),(R Z2591 u122 122),Z3619⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1891 101),Z2766,Z3821⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3960,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u21 Z1144 21),(R u42 (R Z2139 u41 41) 42),(R u121 Z3137 121)⟩,⟨⟨Z465,Z4079,Z465,Z465⟩,(R u21 Z1456 21),Z2418,Z3446⟩,⟨Z717,Z1735,Z2642,Z3666⟩,⟨Z932,(R u101 Z1934 101),Z2813,Z3861⟩⟩,⟨⟨⟨Z156,Z3983,Z156,Z156⟩,(R u32 Z1190 32),(R u42 Z2238 42),Z3231⟩,⟨⟨Z496,Z4101,Z496,Z496⟩,Z1517,Z2460,Z3510⟩,⟨Z774,Z1798,(R Z2668 u60 60),Z3742⟩,⟨Z992,(R u101 Z1986 101),Z2851,Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3926,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1064 85),Z2029,(R Z2910 u128 128)⟩,⟨⟨Z287,(R Z4014 u62 62),Z287,Z287⟩,(R u57 (R u27 Z1239 27) 57),(R u42 Z2336 42),Z3319⟩,⟨⟨(R Z591 u28 28),Z4134,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1595,Z2551,Z3577⟩,⟨Z812,Z1865,(R u124 Z2693 124),Z3786⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3944,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1107 85),Z2053,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z402,Z4036,Z402,Z402⟩,(R u92 Z1316 92),Z2387,Z3359⟩,⟨⟨Z683,Z4153,Z683,Z683⟩,(R u37 (R u1 Z1678 1) 37),Z2604,Z3641⟩,⟨Z897,(R u101 Z1898 101),Z2791,Z3826⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3967,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u85 Z1157 85),Z2175,(R u121 Z3150 121)⟩,⟨⟨Z471,Z4085,Z471,Z471⟩,(R u85 Z1478 85),(R Z2430 u107 107),Z3460⟩,⟨Z722,Z1765,Z2646,Z3696⟩,⟨(R u27 Z944 27),(R u101 Z1939 101),Z2824,Z3872⟩⟩,⟨⟨⟨Z160,Z3992,Z160,Z160⟩,Z1195,(R u124 Z2268 124),(R Z3236 u59 59)⟩,⟨⟨(R u11 Z516 11),Z4106,(R u11 Z516 11),(R u11 Z516 11)⟩,Z1544,Z2465,Z3517⟩,⟨(R u32 Z780 32),(R Z1817 u107 107),(R u124 Z2675 124),Z3756⟩,⟨(R Z1010 u28 28),(R u101 Z1996 101),Z2858,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3931,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2035,(R u57 Z2927 57)⟩,⟨⟨(R Z298 u69 69),Z4020,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1268 121),(R Z2353 u62 62),Z3325⟩,⟨⟨(R Z613 u75 75),(R Z4139 u62 62),(R Z613 u75 75),(R Z613 u75 75)⟩,(R u32 Z1608 32),(R Z2563 u58 58),Z3601⟩,⟨Z821,Z1869,(R u37 (R u21 Z2719 21) 37),Z3792⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3951 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1112 85),Z2057,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4041,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R u27 (R u11 Z1358 11) 27),Z2392,Z3428⟩,⟨⟨Z698,(R Z4159 u62 62),Z698,Z698⟩,(R u101 (R u65 Z1704 65) 101),(R Z2616 u59 59),Z3652⟩,⟨Z903,(R u37 Z1907 37),Z2796,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3973,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1168 85),(R (R Z2191 u41 41) u59 59),Z3204⟩,⟨⟨(R u42 Z475 42),Z4089,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u85 Z1490 85),Z2439,Z3488⟩,⟨Z753,Z1774,Z2651,Z3713⟩,⟨(R u27 Z956 27),(R u37 Z1960 37),Z2837,Z3882⟩⟩,⟨⟨⟨Z164,(R Z3998 u107 107),Z164,Z164⟩,(R u32 Z1200 32),(R u37 Z2278 37),(R Z3259 u128 128)⟩,⟨⟨(R u11 Z521 11),Z4110,(R u11 Z521 11),(R u11 Z521 11)⟩,(R Z1548 u96 96),Z2474,Z3524⟩,⟨(R u32 Z791 32),Z1825,Z2680,Z3761⟩,⟨(R Z1015 u28 28),(R u101 Z2000 101),Z2869,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1080 21),Z2045,(R u121 Z2937 121)⟩,⟨⟨Z343,Z4025,Z343,Z343⟩,Z1293,Z2369,Z3331⟩,⟨⟨Z645,Z4143,Z645,Z645⟩,(R u32 (R Z1628 u28 28) 32),Z2568,Z3615⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1879 37),(R u101 (R u85 Z2745 85) 101),Z3810⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3955,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1133 21),(R u42 Z2130 42),(R u57 Z3118 57)⟩,⟨⟨(R Z455 u75 75),Z4045,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u124 (R u92 Z1440 92) 124),Z2411,Z3436⟩,⟨⟨Z707,Z4164,Z707,Z707⟩,(R u42 Z1726 42),Z2630,Z3658⟩,⟨Z925,(R u37 Z1912 37),Z2803,Z3835⟩⟩,⟨⟨⟨Z149,(R Z3979 u62 62),Z149,Z149⟩,Z1182,(R u42 Z2227 42),(R Z3209 u122 122)⟩,⟨⟨(R u42 Z479 42),Z4095,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u32 Z1503 32),Z2456,Z3500⟩,⟨Z770,Z1787,Z2659,Z3719⟩,⟨(R Z983 u91 91),(R u37 Z1971 37),Z2841,Z3886⟩⟩,⟨⟨⟨Z178,Z4002,Z178,Z178⟩,Z1215,(R u101 Z2311 101),Z3263⟩,⟨⟨(R u27 (R u11 Z528 11) 27),(R Z4125 u107 107),(R u27 (R u11 Z528 11) 27),(R u27 (R u11 Z528 11) 27)⟩,(R u32 (R u27 Z1558 27) 32),(R Z2486 u128 128),Z3564⟩,⟨(R u32 Z796 32),Z1842,(R u124 Z2684 124),Z3773⟩,⟨(R u92 Z1029 92),Z2017,Z2883,(R Z3916 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3921,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2025,(R Z2906 u128 128)⟩,⟨⟨Z190,Z4009,Z190,Z190⟩,(R Z1229 u96 96),Z2325,(R (R Z3285 u60 60) u62 62)⟩,⟨⟨(R u11 Z534 11),(R (R Z4131 u62 62) u107 107),(R u11 Z534 11),(R u11 Z534 11)⟩,(R u27 Z1566 27),(R u121 Z2516 121),Z3572⟩,⟨Z807,Z1849,(R u124 Z2690 124),Z3782⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3941,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1104 85),Z2050,(R u121 Z2943 121)⟩,⟨⟨Z386,Z4030,Z386,Z386⟩,(R (R Z1311 u28 28) u58 58),Z2382,Z3351⟩,⟨⟨(R Z670 u69 69),Z4149,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1659,(R Z2592 u122 122),Z3620⟩,⟨Z883,(R u101 Z1892 101),(R Z2777 u62 62),Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3961,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1145 21),(R (R u42 (R Z2140 u41 41) 42) u58 58),(R u121 Z3138 121)⟩,⟨⟨(R u42 Z466 42),Z4080,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u21 Z1462 21),Z2424,Z3449⟩,⟨Z718,Z1750,Z2643,Z3668⟩,⟨Z936,(R u101 Z1936 101),Z2814,Z3866⟩⟩,⟨⟨⟨Z157,Z3984,Z157,Z157⟩,(R u32 Z1191 32),Z2241,(R Z3232 u59 59)⟩,⟨⟨Z502,Z4102,Z502,Z502⟩,(R Z1525 u62 62),Z2461,Z3512⟩,⟨(R Z775 u75 75),Z1801,(R Z2671 u60 60),Z3745⟩,⟨Z995,(R u101 Z1987 101),Z2852,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3927,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1066 85),Z2030,(R Z2911 u128 128)⟩,⟨⟨Z288,Z4015,Z288,Z288⟩,(R u57 Z1242 57),(R u42 Z2340 42),Z3321⟩,⟨⟨(R u92 Z608 92),Z4135,(R u92 Z608 92),(R u92 Z608 92)⟩,Z1599,Z2557,Z3578⟩,⟨Z814,Z1866,Z2696,Z3787⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3947,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1108 85),Z2054,(R u121 Z3036 121)⟩,⟨⟨Z403,Z4037,Z403,Z403⟩,(R u92 Z1325 92),Z2388,Z3412⟩,⟨⟨Z687,Z4154,Z687,Z687⟩,(R u101 (R u65 Z1692 65) 101),Z2607,Z3644⟩,⟨Z898,(R u101 (R Z1904 u69 69) 101),Z2792,Z3827⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3969,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1159 85),(R u11 Z2177 11),Z3155⟩,⟨⟨(R u42 Z472 42),Z4086,(R u42 Z472 42),(R u42 Z472 42)⟩,(R u85 Z1481 85),(R Z2434 u107 107),Z3469⟩,⟨Z723,Z1770,Z2647,Z3707⟩,⟨(R u27 Z945 27),(R u101 Z1941 101),Z2829,Z3875⟩⟩,⟨⟨⟨Z161,Z3993,Z161,Z161⟩,(R u32 Z1196 32),(R u124 Z2269 124),(R Z3237 u59 59)⟩,⟨⟨(R u27 (R u11 Z518 11) 27),Z4107,(R u27 (R u11 Z518 11) 27),(R u27 (R u11 Z518 11) 27)⟩,Z1545,Z2466,Z3519⟩,⟨(R u32 Z783 32),Z1818,Z2677,Z3758⟩,⟨(R Z1011 u28 28),(R u101 Z1997 101),Z2859,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3932,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,Z2042,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z331,Z4021,Z331,Z331⟩,(R u121 Z1271 121),Z2358,Z3326⟩,⟨⟨Z618,Z4140,Z618,Z618⟩,(R u32 Z1609 32),(R Z2565 u58 58),Z3602⟩,⟨(R u21 (R u1 Z836 1) 21),Z1870,(R u37 (R u21 Z2720 21) 37),Z3797⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3952,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,Z2058,(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4042,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2394,Z3432⟩,⟨⟨Z700,Z4160,Z700,Z700⟩,Z1712,(R Z2618 u59 59),Z3653⟩,⟨Z906,(R u37 Z1908 37),Z2797,Z3831⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3974,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1169 85),Z2223,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z476,Z4090,Z476,Z476⟩,(R u85 Z1493 85),Z2444,Z3491⟩,⟨Z760,Z1775,Z2653,Z3715⟩,⟨Z959,(R u37 Z1961 37),Z2838,Z3883⟩⟩,⟨⟨⟨Z174,Z3999,Z174,Z174⟩,Z1201,(R u37 Z2284 37),(R Z3260 u128 128)⟩,⟨⟨(R u27 (R u11 Z522 11) 27),(R Z4112 u62 62),(R u27 (R u11 Z522 11) 27),(R u27 (R u11 Z522 11) 27)⟩,Z1553,(R Z2482 u128 128),Z3525⟩,⟨(R u32 Z793 32),Z1828,(R u124 Z2681 124),Z3762⟩,⟨(R u92 Z1017 92),Z2009,Z2880,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1081 21),Z2046,(R u121 Z2938 121)⟩,⟨⟨Z344,Z4026,Z344,Z344⟩,Z1294,Z2370,Z3333⟩,⟨⟨Z647,Z4144,Z647,Z647⟩,(R u32 (R Z1629 u28 28) 32),Z2580,Z3616⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101),Z3813⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3956,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1141 21),(R u42 Z2132 42),(R u57 Z3124 57)⟩,⟨⟨Z459,Z4046,Z459,Z459⟩,(R (R u92 (R Z1441 u91 91) 92) u96 96),Z2412,Z3437⟩,⟨⟨Z708,(R Z4167 u62 62),Z708,Z708⟩,(R u42 Z1727 42),Z2636,Z3660⟩,⟨Z927,(R u37 Z1913 37),Z2806,Z3837⟩⟩,⟨⟨⟨Z151,Z3980,Z151,Z151⟩,(R u32 Z1187 32),Z2228,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z480,Z4096,Z480,Z480⟩,(R u32 Z1511 32),Z2457,Z3505⟩,⟨(R Z771 u75 75),Z1788,Z2660,Z3721⟩,⟨(R Z984 u91 91),(R u37 Z1972 37),Z2842,Z3892⟩⟩,⟨⟨⟨Z180,Z4003,Z180,Z180⟩,Z1218,(R u101 Z2313 101),Z3272⟩,⟨⟨(R u27 (R u11 Z529 11) 27),(R Z4126 u107 107),(R u27 (R u11 Z529 11) 27),(R u27 (R u11 Z529 11) 27)⟩,(R u32 (R u27 Z1559 27) 32),(R Z2487 u128 128),Z3566⟩,⟨(R u32 Z797 32),Z1843,Z2685,Z3774⟩,⟨(R u92 Z1032 92),Z2019,Z2884,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3922,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1060 85),Z2026,(R Z2907 u128 128)⟩,⟨⟨Z191,Z4010,Z191,Z191⟩,(R Z1230 u96 96),Z2329,Z3317⟩,⟨⟨Z565,(R Z4132 u107 107),Z565,Z565⟩,(R u27 Z1571 27),Z2537,Z3574⟩,⟨Z808,Z1855,(R u124 Z2691 124),Z3783⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3942,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1105 85),Z2051,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z400,(R Z4032 u62 62),Z400,Z400⟩,(R (R Z1312 u28 28) u58 58),Z2383,Z3352⟩,⟨⟨Z671,Z4150,Z671,Z671⟩,(R u37 (R u1 Z1666 1) 37),(R Z2593 u122 122),Z3632⟩,⟨Z894,(R u101 Z1894 101),(R Z2778 u62 62),Z3824⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3963,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,Z1154,(R (R u42 (R Z2141 u41 41) 42) u58 58),(R u121 Z3143 121)⟩,⟨⟨(R u42 Z469 42),(R Z4083 u107 107),(R u42 Z469 42),(R u42 Z469 42)⟩,Z1470,Z2428,Z3454⟩,⟨Z719,(R Z1760 u106 106),Z2644,Z3670⟩,⟨(R u27 Z941 27),(R u101 Z1937 101),Z2815,Z3868⟩⟩,⟨⟨⟨Z158,Z3989,Z158,Z158⟩,(R u32 Z1193 32),(R u124 Z2266 124),(R Z3233 u59 59)⟩,⟨⟨(R Z510 u106 106),(R Z4104 u107 107),(R Z510 u106 106),(R Z510 u106 106)⟩,Z1533,Z2462,Z3514⟩,⟨(R Z776 u75 75),Z1810,(R Z2672 u60 60),Z3746⟩,⟨Z996,(R u101 Z1988 101),Z2855,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3928,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1068 85),Z2031,(R u57 Z2923 57)⟩,⟨⟨Z293,Z4016,Z293,Z293⟩,(R u57 Z1245 57),(R u42 Z2342 42),Z3322⟩,⟨⟨(R u92 Z610 92),Z4136,(R u92 Z610 92),(R u92 Z610 92)⟩,(R (R Z1600 u91 91) u96 96),Z2560,Z3579⟩,⟨Z816,Z1867,(R u37 (R u21 Z2710 21) 37),Z3789⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3948,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1109 85),Z2055,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨Z404,Z4038,Z404,Z404⟩,(R Z1339 u122 122),Z2389,Z3418⟩,⟨⟨Z694,Z4155,Z694,Z694⟩,(R u101 (R u65 Z1698 65) 101),Z2613,Z3645⟩,⟨Z899,Z1905,Z2793,Z3828⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3971 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),(R u11 Z2179 11),Z3192⟩,⟨⟨Z473,Z4087,Z473,Z473⟩,(R u85 Z1484 85),Z2435,Z3471⟩,⟨Z724,Z1771,Z2648,Z3708⟩,⟨Z946,Z1958,Z2830,Z3880⟩⟩,⟨⟨⟨Z162,Z3994,Z162,Z162⟩,(R u32 Z1197 32),(R (R Z2271 u106 106) u107 107),Z3257⟩,⟨⟨(R u11 Z519 11),Z4108,(R u11 Z519 11),(R u11 Z519 11)⟩,Z1546,Z2468,Z3521⟩,⟨(R u32 Z787 32),Z1819,(R u124 Z2678 124),Z3759⟩,⟨(R Z1013 u28 28),(R u101 Z1998 101),Z2862,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3933,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1077 21),Z2043,(R u121 Z2935 121)⟩,⟨⟨Z334,Z4022,Z334,Z334⟩,(R Z1282 u91 91),Z2359,Z3327⟩,⟨⟨(R Z640 u5 5),Z4141,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u32 Z1615 32),(R Z2566 u58 58),Z3613⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1873 37),(R u101 (R u85 Z2736 85) 101),Z3799⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3953,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1130 21),Z2060,Z3105⟩,⟨⟨(R u65 Z449 65),Z4043,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u124 (R u92 Z1435 92) 124),Z2399,Z3433⟩,⟨⟨Z703,Z4161,Z703,Z703⟩,(R u42 Z1723 42),(R Z2619 u59 59),Z3654⟩,⟨Z908,(R u37 Z1910 37),Z2799,Z3832⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3975,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1170 85),(R u42 Z2224 42),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u42 Z477 42),Z4091,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1500,Z2450,Z3493⟩,⟨Z764,Z1782,Z2654,Z3716⟩,⟨Z969,(R u37 Z1969 37),Z2839,Z3884⟩⟩,⟨⟨⟨Z176,Z4000,Z176,Z176⟩,(R u32 Z1202 32),(R u101 Z2304 101),(R Z3261 u128 128)⟩,⟨⟨(R u27 (R u11 Z524 11) 27),Z4113,(R u27 (R u11 Z524 11) 27),(R u27 (R u11 Z524 11) 27)⟩,(R u32 (R u27 Z1554 27) 32),(R Z2484 u128 128),Z3540⟩,⟨(R u32 Z794 32),Z1839,(R u124 Z2682 124),Z3763⟩,⟨(R u92 Z1020 92),Z2011,Z2881,Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3938 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1083 21),Z2047,(R u121 Z2939 121)⟩,⟨⟨Z346,Z4027,Z346,Z346⟩,Z1296,Z2371,Z3337⟩,⟨⟨Z648,(R Z4146 u62 62),Z648,Z648⟩,(R u32 Z1630 32),(R Z2588 u122 122),Z3617⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1889 101),Z2753,Z3816⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3957,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),(R u42 Z2135 42),(R Z3129 u62 62)⟩,⟨⟨Z460,(R Z4048 u62 62),Z460,Z460⟩,Z1447,Z2416,Z3439⟩,⟨Z709,(R u42 Z1729 42),Z2639,Z3661⟩,⟨Z929,(R u101 Z1932 101),Z2811,Z3841⟩⟩,⟨⟨⟨Z153,Z3981,Z153,Z153⟩,Z1188,(R u42 Z2234 42),Z3211⟩,⟨⟨Z486,(R Z4099 u62 62),Z486,Z486⟩,(R u32 Z1512 32),Z2458,Z3508⟩,⟨(R Z772 u75 75),Z1791,Z2663,Z3722⟩,⟨Z989,Z1983,Z2849,Z3895⟩⟩,⟨⟨⟨Z182,Z4004,Z182,Z182⟩,Z1221,(R u101 Z2317 101),(R u32 Z3273 32)⟩,⟨⟨(R u11 Z530 11),(R Z4127 u107 107),(R u11 Z530 11),(R u11 Z530 11)⟩,(R u32 (R u27 Z1560 27) 32),Z2488,Z3568⟩,⟨Z799,Z1844,Z2686,Z3775⟩,⟨(R u92 Z1033 92),Z2022,Z2885,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3923,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1062 85),Z2028,(R Z2909 u128 128)⟩,⟨⟨Z284,(R Z4013 u62 62),Z284,Z284⟩,Z1235,(R u42 Z2330 42),Z3318⟩,⟨⟨(R u11 Z570 11),Z4133,(R u11 Z570 11),(R u11 Z570 11)⟩,(R u27 Z1572 27),Z2541,Z3575⟩,⟨Z810,Z1857,Z2692,Z3784⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3943,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1106 85),Z2052,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z401,Z4033,Z401,Z401⟩,(R (R Z1314 u28 28) u58 58),Z2385,Z3357⟩,⟨⟨Z678,(R Z4152 u62 62),Z678,Z678⟩,(R u37 (R u1 Z1672 1) 37),Z2594,Z3635⟩,⟨Z896,(R u101 Z1895 101),Z2790,Z3825⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3964,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u85 Z1156 85),(R (R u42 (R Z2142 u41 41) 42) u58 58),(R u121 Z3144 121)⟩,⟨⟨Z470,(R Z4084 u107 107),Z470,Z470⟩,(R u85 Z1475 85),(R Z2429 u107 107),Z3456⟩,⟨Z720,(R Z1763 u106 106),Z2645,Z3680⟩,⟨Z943,(R u101 Z1938 101),Z2823,Z3869⟩⟩,⟨⟨⟨Z159,Z3991,Z159,Z159⟩,Z1194,Z2267,(R Z3234 u59 59)⟩,⟨⟨(R u27 (R u11 Z515 11) 27),Z4105,(R u27 (R u11 Z515 11) 27),(R u27 (R u11 Z515 11) 27)⟩,Z1536,Z2463,Z3515⟩,⟨Z777,(R Z1813 u107 107),Z2674,Z3749⟩,⟨Z1002,(R u101 Z1995 101),Z2856,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3930 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1073 85),Z2034,(R u57 Z2925 57)⟩,⟨⟨(R Z296 u69 69),Z4017,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 (R u27 Z1248 27) 57),(R u42 Z2347 42),Z3323⟩,⟨⟨(R u92 Z611 92),Z4137,(R u92 Z611 92),(R u92 Z611 92)⟩,(R (R Z1601 u91 91) u96 96),(R Z2562 u58 58),Z3591⟩,⟨Z818,Z1868,(R u37 (R u21 Z2716 21) 37),Z3791⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3949,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1111 85),Z2056,(R u124 (R u92 Z3088 92) 124)⟩,⟨⟨Z405,(R Z4040 u107 107),Z405,Z405⟩,(R u27 (R u11 Z1355 11) 27),Z2390,Z3427⟩,⟨⟨Z697,(R Z4158 u62 62),Z697,Z697⟩,(R u101 (R u65 Z1703 65) 101),(R Z2615 u59 59),Z3651⟩,⟨Z901,(R u37 Z1906 37),Z2794,Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3972,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),(R u11 Z2188 11),Z3194⟩,⟨⟨(R u42 Z474 42),Z4088,(R u42 Z474 42),(R u42 Z474 42)⟩,(R u85 Z1487 85),Z2437,Z3473⟩,⟨Z748,Z1773,Z2650,Z3712⟩,⟨(R u27 Z954 27),(R u37 Z1959 37),Z2832,Z3881⟩⟩,⟨⟨⟨Z163,(R Z3997 u107 107),Z163,Z163⟩,(R u32 Z1199 32),Z2276,(R Z3258 u128 128)⟩,⟨⟨(R u27 (R u11 Z520 11) 27),Z4109,(R u27 (R u11 Z520 11) 27),(R u27 (R u11 Z520 11) 27)⟩,(R Z1547 u96 96),Z2472,Z3522⟩,⟨(R u32 Z789 32),Z1822,Z2679,Z3760⟩,⟨(R Z1014 u28 28),(R u101 Z1999 101),Z2863,(R Z3908 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3934,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1078 21),Z2044,(R u121 Z2936 121)⟩,⟨⟨Z335,(R Z4024 u107 107),Z335,Z335⟩,Z1288,Z2365,Z3328⟩,⟨⟨(R Z643 u5 5),Z4142,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u32 (R Z1627 u28 28) 32),(R Z2567 u58 58),Z3614⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1875 37),(R u101 (R u85 Z2742 85) 101),Z3800⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3954,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1131 21),(R (R Z2112 u106 106) u107 107),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z450 65),Z4044,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u124 (R u92 Z1436 92) 124),Z2401,Z3434⟩,⟨⟨Z705,(R Z4163 u62 62),Z705,Z705⟩,Z1725,(R Z2620 u59 59),Z3656⟩,⟨Z922,(R u37 Z1911 37),Z2802,Z3833⟩⟩,⟨⟨⟨Z141,Z3977,Z141,Z141⟩,(R u85 Z1171 85),(R u42 Z2225 42),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u42 Z478 42),Z4092,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u32 Z1501 32),Z2451,Z3495⟩,⟨Z766,Z1785,Z2657,Z3718⟩,⟨Z981,(R u37 Z1970 37),Z2840,Z3885⟩⟩,⟨⟨⟨Z177,Z4001,Z177,Z177⟩,Z1214,(R u101 Z2307 101),(R Z3262 u128 128)⟩,⟨⟨(R u11 Z525 11),(R Z4124 u107 107),(R u11 Z525 11),(R u11 Z525 11)⟩,(R u32 Z1557 32),(R Z2485 u128 128),Z3563⟩,⟨Z795,Z1841,Z2683,Z3764⟩,⟨(R u92 Z1026 92),Z2016,Z2882,Z3914⟩⟩⟩,⟨⟨⟨⟨Z35,Z3939,Z35,Z35⟩,(R u21 Z1085 21),Z2048,(R u121 Z2941 121)⟩,⟨⟨(R Z349 u69 69),Z4028,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1305,Z2375,Z3339⟩,⟨⟨(R Z666 u69 69),Z4147,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u32 (R Z1631 u28 28) 32),(R Z2589 u122 122),Z3618⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1890 101),Z2765,Z3817⟩⟩,⟨⟨⟨Z88,(R Z3959 u62 62),Z88,Z88⟩,(R u21 Z1143 21),(R (R u42 (R Z2138 u41 41) 42) u58 58),(R u121 Z3132 121)⟩,⟨⟨(R u42 Z463 42),Z4049,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u21 Z1449 21),Z2417,Z3445⟩,⟨Z713,(R u42 Z1732 42),Z2641,Z3665⟩,⟨Z930,(R u101 Z1933 101),Z2812,Z3854⟩⟩,⟨⟨⟨Z155,Z3982,Z155,Z155⟩,Z1189,(R u42 Z2236 42),Z3225⟩,⟨⟨Z491,(R Z4100 u62 62),Z491,Z491⟩,(R u32 Z1514 32),Z2459,Z3509⟩,⟨(R Z773 u75 75),Z1797,Z2666,Z3724⟩,⟨Z990,(R u101 Z1985 101),Z2850,Z3896⟩⟩,⟨⟨⟨Z185,Z4007,Z185,Z185⟩,Z1224,(R u101 Z2320 101),(R u32 Z3274 32)⟩,⟨⟨(R u27 (R u11 Z531 11) 27),(R Z4128 u107 107),(R u27 (R u11 Z531 11) 27),(R u27 (R u11 Z531 11) 27)⟩,(R u32 Z1562 32),(R u57 Z2490 57),Z3569⟩,⟨Z804,Z1846,(R u124 Z2687 124),Z3776⟩,⟨(R u21 Z1044 21),Z2023,Z2886,Z3919⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
