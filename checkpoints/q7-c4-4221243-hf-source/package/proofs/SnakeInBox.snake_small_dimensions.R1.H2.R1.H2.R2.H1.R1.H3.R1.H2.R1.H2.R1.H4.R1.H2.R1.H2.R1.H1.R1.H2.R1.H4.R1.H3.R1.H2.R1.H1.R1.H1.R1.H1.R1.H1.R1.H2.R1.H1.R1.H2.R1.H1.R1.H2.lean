import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2566788 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3309933) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1335331) (lf 140200551768223) (lf 7047258153)) (node (node (lf 42333143965709) (lf 10940022812) (lf 42333143965709) (lf 42333143965709)) (lf 97318121824421) (lf 1925325) (lf 1085498367650955440)) (node (node (lf 47830433718279) (lf 15771959336) (lf 47830433718279) (lf 47830433718279)) (lf 62126769446929) (lf 1531287651155116052) (lf 3187075)) (node (node (lf 10537361557) (lf 15301697636) (lf 10537361557) (lf 10537361557)) (lf 31339772813337) (lf 140202833862875) (lf 3506487))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (lf 55528894275589) (lf 12953460897) (lf 62129722662989)) (node (node (lf 6493974569610265067656) (lf 10940039198) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1925293) (lf 14832771277) (lf 1728691)) (node (node (lf 100615985488007) (lf 105565330604086) (lf 100615985488007) (lf 100615985488007)) (lf 7084346957107568115856) (lf 5973401625) (lf 3244301)) (node (lf 122608365592727) (lf 16845856923) (lf 106389051217826615441096736) (lf 3539273))) (node (node (node (lf 1543626759) (lf 92368640737296) (lf 1543626759) (lf 1543626759)) (lf 30239724216359) (lf 6778560517) (lf 7584210991)) (node (node (lf 7748434236364146507923) (lf 11275624488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906218149) (lf 100949364644900102929432590) (lf 8523833403)) (node (node (lf 84122774184073) (lf 12885778496) (lf 84122774184073) (lf 84122774184073)) (lf 29140480991253) (lf 1810525) (lf 3391773)) (node (lf 53328528793617) (lf 16979959965) (lf 827491) (lf 3359063))) (node (node (node (lf 2751537157) (lf 92369177608216) (lf 2751537157) (lf 2751537157)) (lf 1384489) (lf 7047094341) (lf 70926084202577)) (node (node (lf 83417800140907063963435012) (lf 1925283) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11745419407) (lf 62128917192721) (lf 14093889002893577404478)) (node (node (lf 50029859676187) (lf 2064579) (lf 50029859676187) (lf 50029859676187)) (lf 11437260579666835947558) (lf 1008927827197264028) (lf 3457321)) (node (lf 123705863954589) (lf 96111964126363120197550110) (lf 7449894951) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (lf 811043) (lf 9371806279240076607646) (lf 15638241449)) (node (node (lf 918828891648401540) (lf 105563585773596) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104984289417) (lf 1794243) (lf 958515)) (node (node (lf 30238650327047) (lf 100067638165556) (lf 30238650327047) (lf 30238650327047)) (lf 106114751783057) (lf 52232641372183) (lf 3260675)) (node (node (lf 8117288054694580748428) (lf 139653278580836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35737953542185) (lf 140202833862815) (lf 3375425))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 581699) (lf 13429720636300764741676)) (node (node (lf 7674638256168252850312) (lf 105563719991326) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1532067) (lf 15906611405) (lf 958517)) (node (node (lf 1253401) (lf 123157516910646) (lf 1253401) (lf 1253401)) (lf 1466419) (lf 6510288921) (lf 3211543)) (node (lf 8191210140627843104918) (lf 12550840477) (lf 106390194929469984315408416) (lf 3260747))) (node (node (node (lf 79187223900077411688054791) (lf 9664225296) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 2751782919) (lf 5839118407) (lf 8523735087)) (node (node (lf 29139004465171) (lf 12215148598) (lf 29139004465171) (lf 29139004465171)) (lf 1433647) (lf 16040714383) (lf 16980598971)) (node (node (lf 119307817394325) (lf 139650862661696) (lf 119307817394325) (lf 119307817394325)) (lf 11363716797751741530132) (lf 6510321741) (lf 3440927)) (node (lf 53328528777241) (lf 1564735) (lf 107598678076773038304280644) (lf 3490135))) (node (node (node (lf 2751668233) (lf 10201096216) (lf 2751668233) (lf 2751668233)) (lf 26940786663433) (lf 12101532535098593296452) (lf 111225898279995991999184944)) (node (node (lf 86321931657349) (lf 2064547) (lf 86321931657349) (lf 86321931657349)) (lf 16040452239) (lf 132505178595473) (lf 1148555360443678942)) (node (node (lf 120407194837147) (lf 15301640278) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579116744491030) (lf 53332690034719) (lf 3244331)) (node (lf 106113677910161) (lf 106115691372719) (lf 1612345847780524070) (lf 3391845)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (lf 1859747) (lf 11806208975238511067168) (lf 909419)) (node (node (lf 9961593105863934074886) (lf 123155772080156) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1044928033423917192) (lf 6241787981) (lf 1666398940121808946)) (node (node (lf 84023517438318590189256710) (lf 12080300084) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 97318390276241) (lf 1540279456911376406) (lf 3416479)) (node (node (lf 86441664369572614550765582) (lf 2064619) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1531963) (lf 1008928926708908190) (lf 3506497))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (lf 125906229469349) (lf 1728707) (lf 139104127590605)) (node (node (lf 10109040946669330530323) (lf 123155906297886) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 3288702989) (lf 5436465223) (lf 16577798361)) (node (node (lf 18143619751945) (lf 131953610063926) (lf 18143619751945) (lf 18143619751945)) (lf 3959873587) (lf 6376104027) (lf 3424537)) (node (lf 1318945) (lf 12953493661) (lf 123710025179297) (lf 3359055))) (node (node (node (lf 11208351879) (lf 125353990062096) (lf 11208351879) (lf 11208351879)) (lf 100617059377319) (lf 581639) (lf 132507191861423)) (node (node (lf 29139004497941) (lf 1335363) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 62128917192783) (lf 16980484317)) (node (node (lf 7969714099905612644488) (lf 15033983072) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148056213) (lf 12839366271999406604316) (lf 3227941)) (node (lf 35736342700049) (lf 35738356211743) (lf 130307766132963) (lf 3277149))) (node (node (node (lf 92919001325703) (lf 125354526933016) (lf 92919001325703) (lf 92919001325703)) (lf 31339370061833) (lf 12101532535098593296392) (lf 111225898279994892218925104)) (node (node (lf 702645114753925252) (lf 100066832859176) (lf 702645114753925252) (lf 702645114753925252)) (lf 62125695688745) (lf 132506252353681) (lf 1148553160883421374)) (node (node (lf 981886983818403986) (lf 2064470) (lf 981886983818403986) (lf 981886983818403986)) (lf 855784546461073558) (lf 69825498701903) (lf 3375413)) (node (lf 106113677893785) (lf 140200686117039) (lf 7584161893) (lf 3359079)))) (node (node (node (node (lf 1409359877) (lf 3391859) (lf 1409359877) (lf 1409359877)) (lf 29139809902597) (lf 96718788228421268019740704) (lf 1958123)) (node (node (lf 113810124955783) (lf 131951865233436) (lf 113810124955783) (lf 113810124955783)) (lf 483373) (lf 7315497029) (lf 2023603)) (node (node (lf 87421443301511) (lf 15772057652) (lf 87421443301511) (lf 87421443301511)) (lf 106114751733905) (lf 729175) (lf 3547567)) (node (node (lf 122606352326807) (lf 139654083887216) (lf 122606352326807) (lf 122606352326807)) (lf 2056379) (lf 53332690051105) (lf 3408201))) (node (node (node (lf 1105927) (lf 85771570872336) (lf 1105927) (lf 1105927)) (lf 6641602578041397330052) (lf 6778626117) (lf 9298240007368015970476)) (node (node (lf 10403111059) (lf 131951999451166) (lf 10403111059) (lf 10403111059)) (lf 1450157) (lf 7449731143) (lf 16510681304)) (node (node (lf 84628054252200188107210772) (lf 13087801408) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12550856883) (lf 14967070931) (lf 3244315)) (node (lf 53328528793629) (lf 16980123805) (lf 1013431976714698912) (lf 3424597))) (node (node (node (lf 22541666164743) (lf 85772107743256) (lf 22541666164743) (lf 22541666164743)) (lf 6715398561535624495238) (lf 5436399685) (lf 1974385)) (node (node (lf 29139004465157) (lf 15033720928) (lf 29139004465157) (lf 29139004465157)) (lf 12819243183) (lf 62128917192781) (lf 70927023726655)) (node (node (lf 972865490711117960) (lf 1925315) (lf 972865490711117960) (lf 972865490711117960)) (lf 34638441930791) (lf 139103322218701) (lf 3309863)) (node (lf 87046201075363972919820304) (lf 69823216705591) (lf 1044961022799544484) (lf 3375457))) (node (node (node (lf 92919001391241) (lf 16912678936) (lf 92919001391241) (lf 92919001391241)) (lf 89464347790445215167578120) (lf 12175328519692063703106) (lf 132506789224625)) (node (node (lf 47830433718291) (lf 11274993704) (lf 47830433718291) (lf 47830433718291)) (lf 62126769446957) (lf 119860928987282) (lf 70927023611969)) (node (node (lf 51129505521685) (lf 15772418144) (lf 51129505521685) (lf 51129505521685)) (lf 1107989974220062870) (lf 69825364418639) (lf 3522869)) (node (lf 106113677861009) (lf 140200551866527) (lf 7584161833) (lf 3506535))))) (node (node (node (node (node (lf 1106053) (lf 3211631) (lf 1106053) (lf 1106053)) (lf 303139) (lf 7084410014100092207262) (lf 7584161833)) (node (node (lf 9887797121270329483268) (lf 92369446043676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318121824393) (lf 1695939) (lf 1085497268139327664)) (node (node (lf 47832447000599) (lf 131952670539816) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783081) (lf 1531287650886516756) (lf 3195139)) (node (node (lf 10537361549) (lf 15772450916) (lf 10537361549) (lf 10537361549)) (lf 35737953558569) (lf 123710025195679) (lf 3522871))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (lf 88253503491431971867082756) (lf 106115624206496) (lf 62129722662957)) (node (node (lf 7674566190327676371080) (lf 92369580261406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1433763) (lf 15906513101) (lf 1126035161941164210)) (node (node (lf 711652314142883974) (lf 12214362166) (lf 711652314142883974) (lf 711652314142883974)) (lf 8855301943827497320616) (lf 794713) (lf 3326223)) (node (lf 122608365592719) (lf 12953542837) (lf 106390194929471084095537184) (lf 3162443))) (node (node (node (lf 2617434119) (lf 98965710602256) (lf 2617434119) (lf 2617434119)) (lf 3154452519) (lf 112163408068740) (lf 69826572574799)) (node (node (lf 1220629) (lf 12080021539) (lf 1220629) (lf 1220629)) (lf 1417357) (lf 14966989007) (lf 8255135803)) (node (node (lf 119307280507029) (lf 15772155968) (lf 119307280507029) (lf 119307280507029)) (lf 31339638464533) (lf 6510321755) (lf 3440925)) (node (lf 53330676293663) (lf 864793395117523100) (lf 1053967672365564066) (lf 3408215))) (node (node (node (lf 22541666230281) (lf 98966247473176) (lf 22541666230281) (lf 22541666230281)) (lf 31338833174565) (lf 5436383241) (lf 62129856716849)) (node (node (lf 86321931657363) (lf 16107044899) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 101553901350691461298487312) (lf 14093889002893577273406)) (node (node (lf 10404369013426366930962) (lf 17046683715) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11437260579666835947542) (lf 1826911) (lf 3506473)) (node (lf 88521357598865) (lf 106115691405495) (lf 7449665575) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (lf 1351843) (lf 1581121) (lf 16175145129)) (node (node (lf 918828892453732493) (lf 10469531676) (lf 918828892453732493) (lf 918828892453732493)) (lf 792726454291169416) (lf 1925339) (lf 1007715)) (node (node (lf 47832447049751) (lf 105565196386356) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607919) (lf 1540282755513507910) (lf 3293443)) (node (node (lf 1302559) (lf 16107044971) (lf 1302559) (lf 1302559)) (lf 35737953542169) (lf 140202699612319) (lf 3408193))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 811075) (lf 139104396091621)) (node (node (lf 7674638256168252833928) (lf 10603749406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1925307) (lf 15906480269) (lf 2089207)) (node (node (lf 31337759301653) (lf 125356540198966) (lf 31337759301653) (lf 31337759301653)) (lf 3691421747) (lf 15101272217) (lf 3277079)) (node (lf 8191210140627843104910) (lf 16980074677) (lf 123710025212121) (lf 3293515))) (node (node (node (lf 9597689991) (lf 13087408144) (lf 9597689991) (lf 9597689991)) (lf 3691372583) (lf 647239) (lf 110621361578709332567638062)) (node (node (lf 1946329107) (lf 12885426211) (lf 1946329107) (lf 1946329107)) (lf 3288719399) (lf 1712209) (lf 17114816731)) (node (node (lf 119307280490633) (lf 704579) (lf 119307280490633) (lf 119307280490633)) (lf 93091568007182266614972436) (lf 6510321693) (lf 3522847)) (node (lf 35736342732817) (lf 35738356244535) (lf 107598678076773038304280612) (lf 3539287))) (node (node (node (lf 79790579942186610048679940) (lf 13087473688) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 31338833174537) (lf 12101460473105837752328) (lf 111225344864161882050265136)) (node (node (lf 99516339658901) (lf 17046683683) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959783715618958) (lf 132506252353741) (lf 1148555360443678910)) (node (node (lf 120407060603027) (lf 876630) (lf 120407060603027) (lf 120407060603027)) (lf 105015642841239) (lf 53332690001999) (lf 3260715)) (node (lf 123705863954577) (lf 106115691372703) (lf 1612349146718060582) (lf 3457381)))) (node (node (node (node (lf 1597587) (lf 3506545) (lf 1597587) (lf 1597587)) (lf 1351717) (lf 11806492703664705568816) (lf 876643)) (node (node (lf 87420906365063) (lf 125354795368476) (lf 87420906365063) (lf 87420906365063)) (lf 1044931881915957384) (lf 7315529805) (lf 2056439)) (node (node (lf 84023517546404981246148614) (lf 123157382692916) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 132503030833321) (lf 1540282755446259734) (lf 3449251)) (node (node (lf 88521357615255) (lf 17046683755) (lf 88521357615255) (lf 88521357615255)) (lf 1564859) (lf 1144036915530023070) (lf 3522881))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (lf 125905424130181) (lf 1859779) (lf 139104127590573)) (node (node (lf 10134659219) (lf 125354929586206) (lf 10134659219) (lf 10134659219)) (lf 7315267629) (lf 6376005711) (lf 16510681304)) (node (node (lf 31337759285257) (lf 16912924726) (lf 31337759285257) (lf 31337759285257)) (lf 3691405331) (lf 6241869851) (lf 3473689)) (node (lf 18144022470681) (lf 16980123829) (lf 123709890961569) (lf 3342673))) (node (node (node (lf 11208417415) (lf 15771762704) (lf 11208417415) (lf 11208417415)) (lf 96218610196615) (lf 5839118407) (lf 140203773255855)) (node (node (lf 1946361877) (lf 704547) (lf 1946361877) (lf 1946361877)) (lf 7449600047) (lf 6510223437) (lf 139105000063196)) (node (node (lf 972865490711134356) (lf 15301640259) (lf 972865490711134356) (lf 972865490711134356)) (lf 99517749035156) (lf 139103322218715) (lf 3309861)) (node (lf 53328528744465) (lf 69823350956087) (lf 130307766132901) (lf 3342685))) (node (node (node (lf 84122371432581) (lf 10201423896) (lf 84122371432581) (lf 84122371432581)) (lf 57728186064937) (lf 12101532535098593280008) (lf 132507192107241)) (node (node (lf 810733704834072708) (lf 105564391079976) (lf 810733704834072708) (lf 810733704834072708)) (lf 62126769446959) (lf 1080987069898670284) (lf 9408965512754617893054)) (node (node (lf 981886983952621714) (lf 17046683734) (lf 981886983952621714) (lf 981886983952621714)) (lf 1107989974220161190) (lf 69825498701855) (lf 3391797)) (node (lf 123705863938201) (lf 140200686117023) (lf 860261) (lf 3408231)))) (node (node (node (node (lf 2483101701) (lf 3539315) (lf 2483101701) (lf 2483101701)) (lf 55528894308389) (lf 11806492703664302850080) (lf 1925347)) (node (node (lf 927837190414786694) (lf 16912711708) (lf 927837190414786694) (lf 927837190414786694)) (lf 10994736881380318609442) (lf 7315628109) (lf 2056419)) (node (node (lf 100615985504407) (lf 131953475846196) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607913) (lf 5973401625) (lf 3383707)) (node (node (lf 87421577519247) (lf 17047715966) (lf 87421577519247) (lf 87421577519247)) (lf 12819325083) (lf 70925010329681) (lf 3424585))) (node (node (node (lf 1543577607) (lf 86871082516496) (lf 1543577607) (lf 1543577607)) (lf 8412490009117514285188) (lf 827461) (lf 1957999)) (node (node (lf 12013723795) (lf 16912728094) (lf 12013723795) (lf 12013723795)) (lf 11879686285) (lf 5302181903) (lf 1900760)) (node (node (lf 84628054252196339615170568) (lf 12885606464) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12282388627) (lf 14967070875) (lf 3277083)) (node (lf 18144022437905) (lf 12148121757) (lf 1013431976446263456) (lf 3473749))) (node (node (node (lf 1677795335) (lf 86871619387416) (lf 1677795335) (lf 1677795335)) (lf 819750800968704162) (lf 7047012421) (lf 70926084202605)) (node (node (lf 1946329093) (lf 15301640227) (lf 1946329093) (lf 1946329093)) (lf 11879702671) (lf 7584096337) (lf 69827243532351)) (node (node (lf 1269787) (lf 16107044931) (lf 1269787) (lf 1269787)) (lf 34638441930775) (lf 123709890863261) (lf 3375401)) (node (lf 88521357631641) (lf 69823216705567) (lf 1062975421309026468) (lf 3408225))) (node (node (node (lf 756683911430455428) (lf 139648178307096) (lf 756683911430455428) (lf 756683911430455428)) (lf 89464347826474012186542088) (lf 1695949) (lf 1085498367919587536)) (node (node (lf 30238650343447) (lf 123156577386536) (lf 30238650343447) (lf 30238650343447)) (lf 35737416572945) (lf 6241689621) (lf 70926084087873)) (node (node (lf 10478164982626875818004) (lf 131956428636256) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 9076653868811560468630) (lf 52232641437727) (lf 3359031)) (node (lf 123705863905425) (lf 105015642808479) (lf 860201) (lf 3539303))))) (node (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (lf 319523) (lf 9371810785588751548590) (lf 16175145189)) (node (node (lf 86321394720901) (lf 98966515908636) (lf 86321394720901) (lf 86321394720901)) (lf 128104984289447) (lf 1794255) (lf 1007733)) (node (node (lf 30238650327059) (lf 16912810024) (lf 30238650327059) (lf 30238650327059)) (lf 97318524493969) (lf 1531287651154952212) (lf 3227907)) (node (node (lf 14832345243) (lf 131956697071716) (lf 14832345243) (lf 14832345243)) (lf 35737953558553) (lf 140202833862863) (lf 3244351))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (lf 88255274378863047984037892) (lf 1597507) (lf 62129722466349)) (node (node (lf 7674638247921714299016) (lf 98966650126366) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1532079) (lf 14832738501) (lf 958565)) (node (node (lf 819742003801809042) (lf 13087719478) (lf 819742003801809042) (lf 819742003801809042)) (lf 8855234388183685070992) (lf 6510288921) (lf 3522835)) (node (lf 7010483411371519295630) (lf 12953542813) (lf 106390194929471084095471648) (lf 3195211))) (node (node (node (lf 4764917767) (lf 100065222246416) (lf 4764917767) (lf 4764917767)) (lf 30239321546759) (lf 125357547602052) (lf 69826572574767)) (node (node (lf 15944596496403) (lf 12080930868) (lf 15944596496403) (lf 15944596496403)) (lf 1941677) (lf 16040730831) (lf 17114833147)) (node (node (lf 119307817394327) (lf 131954281152576) (lf 119307817394327) (lf 119307817394327)) (lf 11363446580124630417428) (lf 53332555816989) (lf 3522845)) (node (lf 18143888220177) (lf 1135012671697289372) (lf 1876069) (lf 3424599))) (node (node (node (lf 1677860873) (lf 100065759117336) (lf 1677860873) (lf 1677860873)) (lf 22542605918217) (lf 7046995977) (lf 70926084186193)) (node (node (lf 99516071190675) (lf 16107462768) (lf 99516071190675) (lf 99516071190675)) (lf 12819226767) (lf 132506252353743) (lf 14093889002892771967038)) (node (node (lf 87421711769747) (lf 17047249022) (lf 87421711769747) (lf 87421711769747)) (lf 11437233557518980268054) (lf 53332690034775) (lf 3522857)) (node (lf 106113677910169) (lf 106115691405471) (lf 1612349146718289990) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (lf 1368227) (lf 35738356228129) (lf 131957033566376)) (node (node (lf 918828892453707908) (lf 13087506460) (lf 918828892453707908) (lf 918828892453707908)) (lf 1044931881915957412) (lf 1053962173398220994) (lf 1007667)) (node (node (lf 47832446984199) (lf 12080144436) (lf 47832446984199) (lf 47832446984199)) (lf 132503030849681) (lf 12617996333166656798742) (lf 3326211)) (node (node (lf 86441664369572614550798358) (lf 16108052592) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 31339638497305) (lf 140202699514015) (lf 3440961))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (lf 125905692598437) (lf 1614019) (lf 139104396091597)) (node (node (lf 1204243) (lf 13087522846) (lf 1204243) (lf 1204243)) (lf 1053944579064430754) (lf 8707854109071898083468) (lf 2023607)) (node (node (lf 18143619768329) (lf 12214689846) (lf 18143619768329) (lf 18143619768329)) (lf 3959857203) (lf 15034163352) (lf 3375385)) (node (lf 8191210140627843072142) (lf 16980074653) (lf 123710025212113) (lf 3342667))) (node (node (node (lf 10134560903) (lf 9664380944) (lf 10134560903) (lf 10134560903)) (lf 3691307015) (lf 712775) (lf 140203907735759)) (node (node (lf 3556941843) (lf 12886237248) (lf 3556941843) (lf 3556941843)) (lf 7449485359) (lf 6510223439) (lf 17114816699)) (node (node (lf 119307817394313) (lf 1597526) (lf 119307817394313) (lf 119307817394313)) (lf 11363716796102272647188) (lf 53332555702301) (lf 3244321)) (node (lf 53328528777233) (lf 69823350956091) (lf 107598678058756990325784612) (lf 3178845))) (node (node (node (lf 84122371432583) (lf 10201251864) (lf 84122371432583) (lf 84122371432583)) (lf 31338833158153) (lf 12101532530699875680264) (lf 111225898279995991998988336)) (node (node (lf 99516071190661) (lf 17046986878) (lf 99516071190661) (lf 99516071190661)) (lf 1450033) (lf 123709085556881) (lf 1148555360443547838)) (node (node (lf 981871590655615122) (lf 1925206) (lf 981871590655615122) (lf 981871590655615122)) (lf 100617327796375) (lf 69825498701911) (lf 3309867)) (node (lf 123708011454623) (lf 140200686117047) (lf 1612349146315407398) (lf 3506533)))) (node (node (node (node (lf 873787397950718084) (lf 3539313) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140078370853) (lf 11806492703664705568800) (lf 1007723)) (node (node (lf 96217938927759) (lf 10469859356) (lf 96217938927759) (lf 96217938927759)) (lf 1044931881915941000) (lf 5436448781) (lf 2023651)) (node (node (lf 87421443301523) (lf 125356405981236) (lf 87421443301523) (lf 87421443301523)) (lf 106114751766673) (lf 1777753) (lf 3482023)) (node (node (lf 105014166282395) (lf 17047576702) (lf 105014166282395) (lf 105014166282395)) (lf 1532083) (lf 1843297) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3342721) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 1613893) (lf 139104127393965)) (node (node (lf 10403094675) (lf 10604077086) (lf 10403094675) (lf 10403094675)) (lf 7315234853) (lf 7449747535) (lf 2015464)) (node (node (lf 31338296188937) (lf 139650191573046) (lf 31338296188937) (lf 31338296188937)) (lf 12282405043) (lf 14967087323) (lf 3490073)) (node (lf 18144022470673) (lf 12953428125) (lf 1013431976714764496) (lf 3375445))) (node (node (node (lf 7305658333200028598407) (lf 131951059927056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100616656707719) (lf 5839052807) (lf 1080995317913600174)) (node (node (lf 1677893637) (lf 1335382) (lf 1677893637) (lf 1677893637)) (lf 7449468943) (lf 7583965261) (lf 2089087)) (node (node (lf 972861642219094152) (lf 15302418532) (lf 972861642219094152) (lf 972861642219094152)) (lf 1499191) (lf 123709890977949) (lf 3211559)) (node (lf 53330676293657) (lf 69823350956079) (lf 1062977070778040516) (lf 3211615))) (node (node (node (lf 92918464454789) (lf 15771828248) (lf 92918464454789) (lf 92918464454789)) (lf 89462576903014139050622984) (lf 647245) (lf 132507057856721)) (node (node (lf 1237015) (lf 11274838056) (lf 1237015) (lf 1237015)) (lf 35737416605737) (lf 1008921229322190992) (lf 70927023743073)) (node (node (lf 1286173) (lf 125359358771296) (lf 1286173) (lf 1286173)) (lf 1107989974220161174) (lf 69825364451415) (lf 3473717)) (node (lf 123705863938193) (lf 105015911309471) (lf 7047258153) (lf 3424615)))) (node (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (lf 55528088969221) (lf 12953575601) (lf 2056427)) (node (node (lf 927837191354310790) (lf 139648446742556) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433773) (lf 100344827939109294114897932) (lf 2056371)) (node (node (lf 100615582834823) (lf 16912908340) (lf 100615582834823) (lf 100615582834823)) (lf 132503030800529) (lf 6510288983) (lf 3457287)) (node (lf 122606218076311) (lf 16845889723) (lf 70925010313249) (lf 3457353))) (node (node (node (lf 2617319431) (lf 9663963152) (lf 2617319431) (lf 2617319431)) (lf 8412526040113556504708) (lf 565253) (lf 8523751535)) (node (node (lf 14161207443) (lf 139648580960286) (lf 14161207443) (lf 14161207443)) (lf 15906250925) (lf 7449862223) (lf 2056315)) (node (node (lf 84628054252200188107210760) (lf 123158187999296) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 6863008549520194945170) (lf 16846119067) (lf 3293467)) (node (lf 35736342749209) (lf 16980025517) (lf 1013430876934635680) (lf 3490133))) (node (node (node (lf 2751537159) (lf 10200834072) (lf 2751537159) (lf 2751537159)) (lf 783718705347707014) (lf 4765294601) (lf 62129856946257)) (node (node (lf 3557007381) (lf 15302156388) (lf 3557007381) (lf 3557007381)) (lf 16040468655) (lf 6510223377) (lf 69826438225983)) (node (node (lf 17044376608787) (lf 16107724912) (lf 17044376608787) (lf 17044376608787)) (lf 31339772698647) (lf 139103322218653) (lf 3408169)) (node (lf 88521357631633) (lf 69823216672815) (lf 1062977070777794724) (lf 3440993))) (node (node (node (lf 756688309476966532) (lf 86871887822876) (lf 756688309476966532) (lf 756688309476966532)) (lf 89464347826477860678582280) (lf 1679555) (lf 1085498367919587504)) (node (node (lf 47830836387863) (lf 125355600674856) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446953) (lf 1531287651155116100) (lf 1729453182927241280)) (node (node (lf 10478164982626875768844) (lf 16913268832) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 35737953558581) (lf 69825364418591) (lf 3408183)) (node (lf 123708011454617) (lf 140200551833775) (lf 7584161893) (lf 3178861))))) (node (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (lf 417827) (lf 9371810785588751483038) (lf 132506789388457)) (node (node (lf 112710479126669) (lf 100066027552796) (lf 112710479126669) (lf 112710479126669)) (lf 128104447385737) (lf 1925327) (lf 958563)) (node (node (lf 47832446984211) (lf 139649252048936) (lf 47832446984211) (lf 47832446984211)) (lf 132503030849705) (lf 12544308438262711091220) (lf 3252619)) (node (node (lf 14832345229) (lf 16913301604) (lf 14832345229) (lf 14832345229)) (lf 31339772715033) (lf 123710025097375) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (lf 88255274414894044026257412) (lf 565315) (lf 13429734148749316948012)) (node (node (lf 7674638256168252850316) (lf 100066161770526) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1925295) (lf 15906480325) (lf 7852564533)) (node (node (lf 819742003734659206) (lf 12214517814) (lf 819742003734659206) (lf 819742003734659206)) (lf 8855301943827497320592) (lf 729113) (lf 3178773)) (node (lf 8191075032088930599054) (lf 16980123835) (lf 106390194929471083827036192) (lf 3244363))) (node (node (node (lf 4765048839) (lf 105562780467216) (lf 4765048839) (lf 4765048839)) (lf 3691323431) (lf 1630279) (lf 8523735119)) (node (node (lf 1677893651) (lf 12214255651) (lf 1677893651) (lf 1677893651)) (lf 15906218125) (lf 16040845519) (lf 16980599003)) (node (node (lf 119307280507017) (lf 16913006656) (lf 119307280507017) (lf 119307280507017)) (lf 11363716797751741530148) (lf 6241869853) (lf 3359007)) (node (lf 35736342732825) (lf 1135009372759752860) (lf 59930162274341) (lf 3473751))) (node (node (node (lf 2751602697) (lf 105563317338136) (lf 2751602697) (lf 2751602697)) (lf 31339370061863) (lf 7047094281) (lf 111225898279995991999184976)) (node (node (lf 99516339626131) (lf 2064419) (lf 99516339626131) (lf 99516339626131)) (lf 16040583343) (lf 123709085573265) (lf 14093884496544365527102)) (node (node (lf 102815008792731) (lf 15033172054) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579666835849238) (lf 69825498701915) (lf 3162411)) (node (lf 123705863954585) (lf 140200686117051) (lf 1612349146718289958) (lf 3375461)))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (lf 1466531) (lf 70922862583857) (lf 893035)) (node (node (lf 1171471) (lf 10469687324) (lf 1171471) (lf 1171471)) (lf 8560081976655523119240) (lf 1679437) (lf 811059)) (node (node (lf 84022336846697872777953286) (lf 13087703092) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751766697) (lf 1540282755513507862) (lf 3350935)) (node (node (lf 86441664369572614550798350) (lf 2064491) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35737953443865) (lf 1144037465621479630) (lf 3473729))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (lf 99517145063557) (lf 1630403) (lf 139104396091565)) (node (node (lf 1543675923) (lf 10603905054) (lf 1543675923) (lf 1543675923)) (lf 3288703013) (lf 1695823) (lf 17114783927)) (node (node (lf 31337759301641) (lf 15772074038) (lf 31337759301641) (lf 31337759301641)) (lf 3557187603) (lf 1794139) (lf 3408153)) (node (lf 8191210140077751713934) (lf 12953493677) (lf 123710025179345) (lf 3391821))) (node (node (node (lf 11208302727) (lf 123154966773776) (lf 11208302727) (lf 11208302727)) (lf 88858040197222780681601030) (lf 5839052807) (lf 140203907735727)) (node (node (lf 15944596496389) (lf 1597475) (lf 15944596496389) (lf 15944596496389)) (lf 4228243495) (lf 7583965263) (lf 16980599005)) (node (node (lf 720660063086346376) (lf 15033172035) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363716797751741415444) (lf 6241755165) (lf 3178789)) (node (lf 53330676293661) (lf 35738356211759) (lf 107598678076773038304034852) (lf 3244381))) (node (node (node (lf 92918464454791) (lf 123155503644696) (lf 92918464454791) (lf 92918464454791)) (lf 57728185999397) (lf 12101532535097922191368) (lf 111225898279995991730552880)) (node (node (lf 99516339626117) (lf 98967321215016) (lf 99516339626117) (lf 99516339626117)) (lf 35737416622121) (lf 132505178579089) (lf 1148555359906676926)) (node (node (lf 981886983952629915) (lf 16107044950) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015642742935) (lf 53332690001951) (lf 3326251)) (node (lf 88521223381137) (lf 106115691307167) (lf 1908841) (lf 3539301)))) (node (node (node (node (lf 1089541) (lf 3359091) (lf 1089541) (lf 1089541)) (lf 55528357437477) (lf 11806492703664705503264) (lf 1941739)) (node (node (lf 113810124972175) (lf 15771861020) (lf 113810124972175) (lf 113810124972175)) (lf 385069) (lf 6241755205) (lf 2023635)) (node (node (lf 100615582834835) (lf 12080472116) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607917) (lf 6510288983) (lf 3514795)) (node (node (lf 122606352326811) (lf 16913399920) (lf 122606352326811) (lf 122606352326811)) (lf 1532059) (lf 53332690051153) (lf 3375433))) (node (node (node (lf 7231862348606289805445) (lf 83572547584016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229436549) (lf 630853) (lf 8855504637150434525356)) (node (node (lf 14161191059) (lf 15771877406) (lf 14161191059) (lf 14161191059)) (lf 11879686309) (lf 6375989319) (lf 2015448)) (node (node (lf 84628054144109948558278664) (lf 12885450816) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12148170899) (lf 14832853147) (lf 3522841)) (node (lf 35736342749213) (lf 16980123821) (lf 1013431976714764448) (lf 3391829))) (node (node (node (lf 1122313) (lf 16912613392) (lf 1122313) (lf 1122313)) (lf 100617059360903) (lf 13826056386) (lf 1144045712696787118)) (node (node (lf 3556974613) (lf 15033172003) (lf 3556974613) (lf 3556974613)) (lf 11879702695) (lf 5436448785) (lf 70927023726687)) (node (node (lf 972865490711134344) (lf 1925187) (lf 972865490711134344) (lf 972865490711134344)) (lf 34638441930803) (lf 139103053766813) (lf 3227943)) (node (lf 53330676293649) (lf 69823350956063) (lf 1062977070778040484) (lf 3318163))) (node (node (node (lf 92919001325701) (lf 131951596797976) (lf 92919001325701) (lf 92919001325701)) (lf 89464347826477860678582308) (lf 745551) (lf 132507057856689)) (node (node (lf 30238247673875) (lf 13087604776) (lf 30238247673875) (lf 30238247673875)) (lf 62125695672361) (lf 1080978823360118928) (lf 70927023743041)) (node (node (lf 51129237069845) (lf 15033262176) (lf 51129237069845) (lf 51129237069845)) (lf 1107986125593821334) (lf 52232909938719) (lf 3506485)) (node (lf 123708011454621) (lf 140200551866551) (lf 925801) (lf 3457383)))) (node (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (lf 55528894341157) (lf 12953575585) (lf 1941613)) (node (node (lf 44531361898505) (lf 10603487262) (lf 44531361898505) (lf 44531361898505)) (lf 1532077) (lf 14027432133) (lf 1859763)) (node (node (lf 100615985488019) (lf 139650057355316) (lf 100615985488019) (lf 100615985488019)) (lf 132504104607889) (lf 53332287348761) (lf 3227913)) (node (lf 122606218076303) (lf 12550824091) (lf 106390194929471084095537232) (lf 3490121))) (node (node (node (lf 4764803079) (lf 10939924496) (lf 4764803079) (lf 4764803079)) (lf 1368103) (lf 6778626117) (lf 7584211023)) (node (node (lf 12013756563) (lf 11274616867) (lf 12013756563) (lf 12013756563)) (lf 1417381) (lf 7449731087) (lf 8523833435)) (node (node (lf 84628054252200188107194376) (lf 125357211287616) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1482805) (lf 9224371956933029675162) (lf 3326235)) (node (lf 53328528793625) (lf 16980025501) (lf 1859683) (lf 3539285))) (node (node (node (lf 1677795333) (lf 10939990040) (lf 1677795333) (lf 1677795333)) (lf 819750800901554310) (lf 7047094343) (lf 62129856946225)) (node (node (lf 3556941829) (lf 1925155) (lf 3556941829) (lf 3556941829)) (lf 12819226791) (lf 7583965201) (lf 14093889002893577404510)) (node (node (lf 32437673631771) (lf 2064451) (lf 32437673631771) (lf 32437673631771)) (lf 34638307581975) (lf 139103053652125) (lf 3424553)) (node (lf 106113677910173) (lf 69823216672799) (lf 7449944103) (lf 3473761))) (node (node (node (lf 24740957921293) (lf 10469269532) (lf 24740957921293) (lf 24740957921293)) (lf 89464347826477860678565896) (lf 1794253) (lf 1085498367919390896)) (node (node (lf 30238247673863) (lf 11275165736) (lf 30238247673863) (lf 30238247673863)) (lf 62125695639569) (lf 1531274456746983444) (lf 3162371)) (node (node (lf 10805813403) (lf 139653010145376) (lf 10805813403) (lf 10805813403)) (lf 31339772813353) (lf 105785658228184424664121374) (lf 3473719)) (node (lf 123708011454609) (lf 140200551833759) (lf 62129454227497) (lf 3244397))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26760db83d10829 0x267e226851d0a15 0x2686229856b0a15 0x268e03680730029) (w 0xdc61b8869906f1 0xde6398881f0fb9 0xab24d2c33506e9 0x1fa21f3c3e707e2)) (q (w 0x26a640589a7904a 0x1cb438d87c10a19 0x35c1a449ab827a 0xcac4d7c6a9135b) (w 0x26ce41487c09363 0x1a3c1b249b58f2e 0x1c5c3fb87810bd2 0x14343e387c90e2a))) (q (q (w 0x1c5622685fb048e 0x1cb44dbc8290ef5 0xcac09c83631373 0x9041b049bb81ae) (w 0x1da4112829b07ba 0x1c1438087070e9e 0x4e24dec0010dfe 0x1b824dfc1030a36)) (q (w 0x100a4e0c6f70c7a 0x270e37486ef0d5e 0x27160c4839702e5 0x143c4e3c9b30e59) (w 0x272e34683629393 0x1c5c41687810dc6 0x1c4e3e287c90e26 0x27362c385830919)))) (q (q (q (w 0x273e2c285810919 0x2746085832b06c5 0x14024e9c6c50da5 0x3b400a49d58a32) (w 0x20a441349d781ca 0x45408c801493b3 0x2776085851093b7 0x1c4c28749df8a32)) (q (w 0x14644f0c10b0afa 0x24744e9891e93c7 0x2474315891493cb 0x1a4c36949e79236) (w 0x22ea4f5c6b713d3 0x27b64be894703da 0x25224f7c1e702ad 0xfbc15649f18766))) (q (q (w 0x7940ab43e587ca 0x27ce2e085e487df 0x1f044fac8290f69 0x27e6412878a93ef) (w 0x79445847418e82 0x27f60ab89fb83fa 0x209c4ffc8290fb1 0x140a501c5a71403)) (q (w 0x205c3484a0593ee 0x100415648178e36 0x27f64fe893c940f 0x7f4504c1e71151) (w 0x1f1a4fec15713fa 0x1dc2505c7f71022 0xffc1b84a0d936e 0x1abc1ff8374941f))))) (q (q (q (q (w 0x284e41287b69423 0x168427f8a158fb6 0x182449f4a178a2e 0x18ac2ea4a1991e6) (w 0x27fe4ff87c09437 0x27fc2854a1d8b42 0x1f863f187e0943f 0x288e2d38a218f22)) (q (w 0x27e43b94a25882e 0x2524508892093f3 0x1d0c40f87b8944f 0x260c15647438a0a) (w 0x1ee610582290462 0x1e22514c3d30dc5 0x1ca40874a2b9052 0x28b64db8788821f))) (q (q (w 0xab2517c2290559 0x1aac35a4a31861e 0x28d60ed81a69467 0xd1251bc77b06c1) (w 0x25ca1a2c34f0d12 0x20a4404434f8d56 0x1ae251dc7f11473 0x1f642d34a3d8d5a)) (q (w 0x1db43eb87aa947f 0xdda520c29b08f2 0x1ab435b4a4384aa 0x12ee25d850a948b) (w 0x291e0f283f30845 0x1dbe14d870f0edd 0xdc2524c6af06e9 0x1a3c2e64a4b84aa)))) (q (q (q (w 0x293e4128772949b 0x1ef4528c7e30eed 0x140c52ac34b14a7 0x1aa4195837d14af) (w 0x1fac40887ba94b3 0x29762e6850314b7 0xdc252fca150b51 0xfdc1564a6184a2)) (q (w 0x2996515882694c7 0x141a533c6ab0d65 0x1f8c3de450794be 0x29a63548a568f7b) (w 0x29ae48981fd1215 0x29b64b381fd1275 0x29be0f981f11279 0x29c60f981db1161))) (q (q (w 0x29ce105820d0521 0x1f9c53ac8290fe1 0x29e635f86e294ef 0xdda53dc62b0cf5) (w 0xdda53ec6970d42 0x1db414d4a7f8d5e 0x2a0635586b68edb 0x2a0e0f385890b75)) (q (w 0xab251cca39104d 0xc6c2114a858572 0x22844568014950f 0x25344ed88ae915b) (w 0x45c00a4a8991aa 0x2a2e4b28935023a 0x282546ca2d0829 0xf4c1b04a8f810a)))))) (q (q (q (q (q (w 0xf4c54683609523 0x2a4e0748158951b 0x2a563af881f0f19 0x142a54bc1c310b5) (w 0xd843c087170f92 0x1f1238bc3d30ada 0x2a6e4168a99903e 0x1a345148a9d8a16)) (q (w 0x106238bc56d0e2e 0x1e6a514c1c307ae 0x2a863ee8a9f903e 0x2a962d38aa388e2) (w 0x20da553c6c50dd1 0x20743824aa980ce 0xab2555c0010ed2 0x1f042854aad877a))) (q (q (w 0x207c3af4aaf8e36 0x2ab61d58aac8ebf 0xd4a558c7e10b4d 0xcac1a34a2f945e) (w 0x2ad619a83529567 0x1e6255bc56d0a15 0x11a455cc7b7104a 0x2af631885d69577)) (q (w 0xdf455fc32b06c1 0xeb41e082ac9583 0x2b1611885d69587 0x1c32563c21b0b99) (w 0x1edc27e470d8e1e 0xafc156470f8e22 0xcd44d2835307ea 0x2b2e3f187c89593)))) (q (q (q (w 0x86c13b4acd8f02 0x2b4619c82ac959f 0x218a569c3d31581 0x140256ac865134a) (w 0x2b5e354854b01ba 0x173238bc6f90e2d 0x105256cc21b0c02 0x2b762d18adb9442)) (q (w 0x24fa50fca1f0b45 0x28542d14adf8876 0x2b8e054884695c3 0xd24572c9f90829) (w 0x2ba626d85a895cf 0x2742575c9ff0b45 0x1b341564aed8702 0x2bc6566836495df))) (q (q (w 0x1d8c579c7e30f3d 0x180c26d827d08e2 0x1c6439b476385fa 0xf9257ac13f0e6f) (w 0x2bde0ef8423076a 0x13f257cc4e10b4d 0x34c4424afb8876 0x1c1c382800095fb)) (q (w 0x1c1e38d8a368e0b 0x1c6e27f8ab908d5 0x140451bc9f7156d 0x13d627a867a95ff) (w 0x19ea580c7b70a01 0x59c0d44b038996 0x2c1621d891482cf 0x1a8a583c43b1255))))) (q (q (q (q (w 0x1c643b2439d873a 0x1e0e38c87828ecb 0x180c2384b0986c2 0x2c360348b0b89b6) (w 0x35c1c0832b0695 0x1c6638c8778961f 0x16a23bccaab0535 0x10d42ec4aab9542)) (q (w 0x136c2344b118426 0x1da63b4829a9627 0x11ba58ac68f06c1 0x1e9c23c4b1780d2) (w 0x2c661d182ac8f4f 0xea61dd83a90559 0x28ba58dc9431112 0xe6630e869d0732))) (q (q (w 0x1f7c517c811101d 0x2c7e2d48671163b 0x17f42d48aa108d1 0x11a2550c4db0876) (w 0x4fa590c43b0bfa 0x152c2834b2380ae 0x1dcc412872e964b 0x2c9e4d387988ee7)) (q (w 0x1f2594c9a70eb9 0xe144844b2b8052 0xe044854b2d8716 0xd2a596cb2d1242) (w 0x26ea597c6a901ae 0x2262598c0fb07be 0x20443ce4b33877e 0x2bf259ac7330f3b)))) (q (q (q (w 0x2fc19e4afd81ae 0x2cd659a813e817f 0x2c2a59bcab90a05 0xd9a59ac069166a) (w 0x7244444b3981f6 0x1a343714b3b83aa 0x2cfe509872e967b 0x25a0c54909f9)) (q (w 0x2c0237fc7010dfe 0x1e2c20d47018e22 0x226c2a585008e23 0x2d0e40887609603) (w 0x271c2884b458e66 0x14425a3c103137e 0x40c1958b4995e2 0x2d3638c8b2e9697))) (q (q (w 0x4e2577c61d15dd 0x4f25a7c501167e 0xe3c4784b5181fe 0xe1c4794b539242) (w 0x1cc25a9cb53070a 0x2d563c68731903e 0xf441b34b578272 0x15b45758ab696b3)) (q (w 0x2d6e36286ea95d7 0x4fa5aec0fd114d 0x28ac3e04b5f80be 0x1cd452883489457) (w 0x23e42b6890694a3 0x2d8e0b280c096c3 0x228a5b2ca210b51 0x1e5a5b3c8a70706))))))) (q (q (q (q (q (q (w 0x152c57f4b699052 0x23e41c4893a96d7 0x2dae3548b6a96db 0x28a5b7c54b1135) (w 0x13e43514b7180e6 0x2dae06e8b6a96e7 0x1dec5bac8290eb5 0x2dde03c80a88ef7)) (q (w 0x278a5bcc10b1151 0x297c56b49e387be 0x11c25bec54b16f7 0xf445604b7f80ae) (w 0x2b9657283469583 0x53a5c0c9ff0b3d 0x2145b84b8380ae 0x2e1617d841a96e3))) (q (q (w 0x2e1e1b48acd0a21 0x5c25c4c1e30151 0x2e2e0d681ab022a 0xf1258cc3af1631) (w 0xc745bb4b8d857e 0x2e3e05e84f896ef 0xd9a5c8ca0d0691 0x2d1a5c9c419145a)) (q (w 0x106a5cac0d3038e 0x146c5ca4b5796ae 0x2e5e41487e6972b 0x2e662be83d70dc5) (w 0x172a5cdc11b06e9 0x2e1a5cec34b0d1e 0x4fa5cfc3df0216 0x1a4301827d168a)))) (q (q (q (w 0x2d1e28d8b469743 0x180c5d1c06904f9 0x2e9e1d98932974b 0x17a25d4c90916a6) (w 0x1fb43fc85cd04c6 0x1704352879f0fc6 0x17ec582891508de 0xdc41f588a49757)) (q (w 0xab25d6c0f501fa 0xdcc1848315072a 0x1a2c3734baf8846 0x2ece31e8bb18bca) (w 0x229448f8bb58afa 0x2ebc1e483eb07da 0x11c426f884303fe 0x1f8c3cb882d0ff2))) (q (q (w 0x1f143e48829103e 0x246c5d685110f82 0x24442268bab0c0a 0x1a435b86b50a2a) (w 0x231448c890b0bf6 0x1a8a5d6c6ad071a 0x122c30d8959171e 0x340914b8f8c3a)) (q (w 0x2e3c58c8bb78022 0xcd435683eb07d2 0x9c0d880aa9773 0x30c05980f1026e) (w 0x2ad41d482b90586 0x8d607a8129046a 0x2ed64a48bb51151 0xfde1e483f707ea))))) (q (q (q (q (w 0x2ed211ac2350559 0xfdc11a83fd07f6 0x18144a284df108e 0x11bc2388adf0996) (w 0x1cb43cb882d0ff2 0x1f24414881f0fc6 0x113428887c10f8a 0x1ad435b85151276)) (q (w 0x23341e480f50d5a 0x15f428642359286 0x2ed629083f7889a 0x2ee42fd80690469) (w 0x2eb419a837706e6 0x2c625d6c1290d5a 0x221a5ddc4230612 0x15042dc4bbd81a6))) (q (q (w 0x2f064e38136977f 0xe341308bad1751 0x2540544bad870e 0x2f1631e86de9787) (w 0x57e0af81611481 0x20b20b0ca390cdd 0x2ee41b94a39903e 0x242c55a8b52978f)) (q (w 0xd4c19b81249793 0xc0914125956a 0xafc11d4bcb800a 0xc925e6cbcb176e) (w 0x2f3e21182dd0572 0xdda5e8cab908e5 0x4da5e3c335178e 0x6cc06988110e66)))) (q (q (q (w 0xec413c888f0ec2 0x48c05981250426 0x2f4e07a8129115e 0x7b421182d71631) (w 0x8fc029836f17a6 0x17bc28a896d041a 0x1ab435b80690d6a 0x269416f8b1897a7)) (q (w 0x1ab4106896d17a6 0x2f563b2827897a7 0xe344888bd31275 0x10ec2814bd3975a) (w 0x2dd43e04bd78d4a 0x143c4fb850097b3 0x34c2be887c97b7 0x1f1c09b899b0a1e))) (q (q (w 0x9e43b088110e66 0x2cc092821300d2 0x16c407a81230de2 0xecc1d881b103da) (w 0xb5c16f842306ea 0xcd411f812905c6 0x1adc28a86b50bde 0x264458c41258d5a)) (q (w 0x98412e47618766 0x2dca092c20d024a 0x2c6430e848b0c36 0x494005800f04ae) (w 0x496356820d066a 0x17ac12bc7e30ff1 0x2ed431e8b738f92 0xfb4452891f01fa)))))) (q (q (q (q (q (w 0x24725eec44d07d6 0xdd419c82ad076e 0x2eac302891b17ba 0x17bc28a8069089a) (w 0x83411f86b50d6e 0xe3402989190d5a 0xe941da82ac97bb 0x2f862c486ec97bf)) (q (w 0x8341308bdd04b9 0x2bf45e04bdd824a 0x247c28a857d0a1e 0x2d6c07e80630d6e) (w 0x7fc1e388a51086 0x108c0d881f703da 0xa9417182d705be 0x1ab41c68bdd053a))) (q (q (w 0x1a942814125824a 0x22a25e0c93f15be 0x2f642884a27944e 0x113407a8bdd84f2) (w 0x17bc16f89a500d2 0xeac1de86b5055a 0x250c356820d047e 0x11345ee4be38a36)) (q (w 0x251a5eec51b00d2 0xe34092890b17c6 0x2f96556894697c7 0x17ac5f3ca0b0a21) (w 0x269422680f517d3 0xeac1de82ad05be 0x250c356820d047e 0x2f8c137863d128e)))) (q (q (q (w 0x146c1c681251216 0x95e12b879e84df 0x1a4226846f0bd2 0x181449f8adf0b82) (w 0x146c35686b50bde 0x3d407e8a268f3f 0x18c44e785b8944f 0x14042ed8541128e)) (q (w 0x10d426586870b7e 0x11bc23885e90362 0x1e5c3da87f9026e 0x20a43f180c30e5a) (w 0x84c3e087c9156a 0x18342268bdd0a22 0x146c4a1893904c2 0x1a435686b50bde))) (q (q (w 0x25141378949144e 0xcd411f83870f3e 0x2f4c1c681251216 0xe341308ba9175a) (w 0x1ab45e34125870e 0x273e41287f284df 0x2902513cb2708dd 0x11ba324c6470c92)) (q (w 0x207c4064ba9936a 0xdd416f825c901b 0x19ba350c6a114fa 0x14dc0b84bad9012) (w 0x27544fb8510978f 0x1ada5e9c44d0a32 0x4944338bdd8a56 0x2fae1df894697c7))))) (q (q (q (q (w 0x3b40ac802906a5 0x276e0f389db17db 0x20445f7c7c70a25 0x11342e085e90fee) (w 0x2fc62f78605127e 0x1dfc373868d06d1 0x1fdc40f8811105a 0x11342f543698fea)) (q (w 0x2fc44a2863d06d2 0x22a41ef83698afa 0x233449c80f513b6 0xda25f8c5ef0a56) (w 0xda62f783df0216 0x2f0426f86051289 0x17bc3cb87b508e2 0x69c1cd8bc697e7))) (q (q (w 0x142c2b185b7035a 0x11345f988290f82 0x1b402588470a32 0x15c06189d701ca) (w 0x22a40f389ef02a6 0x242c5f58bf106d2 0x24ec490824706fe 0x1a6435586ad1292)) (q (w 0x14ac466893917c6 0x19a25e3c12510ce 0x12c4eb4be39352 0x14ac5e386ba8097) (w 0x21e24ebc12510ce 0xc2c2114bc78766 0xebc58c83e517eb 0x1fe42f44bf783da)))) (q (q (q (w 0x2fe63e4868f0fc6 0xdfc5fdcbc710c5 0x2ffe3568bfd90ca 0x9ac2f44c018a56) (w 0x20943cc87f308de 0x1ad23f4cad90fd2 0x1fa256cc6bb1802 0x1fa62e0843b0a32)) (q (w 0x300621183e917bd 0x300e600830b17bd 0x1f9c237826d0b99 0x30163f888290f2e) (w 0x218c137823f0bd2 0x1704352843b0fd2 0x3d45e94c07889a 0x18f45b9850a9813))) (q (q (w 0xfb442d887b0afa 0x7fc2dc4b7387d6 0x137c2a08563106e 0x11c4280850b0996) (w 0x20443cb87b50f8e 0x302e3f887f71052 0x18ec31e8b5b10f5 0x21e45b98c0b0bd6)) (q (w 0x9b45e388630686 0x21b4226851504c6 0xb5c542426d8d6e 0x1a74366842306e6) (w 0x21ec37886eb0b62 0x21d442f863b0c7a 0xb5c18a82ac950b 0x19c41b81ff0846)))))))) (q (q (q (q (q (q (q (w 0xdc43ad833904f2 0x1fc407a882906ea 0x2dcc54285eb17d2 0x113428a887510be) (w 0x20dc0ff8bae84f3 0x20a43cb847109be 0xdc407a85110f82 0x17925b9c87510be)) (q (w 0x1fe45d94baf8d16 0x1f2440f87e3105a 0x21ec2be850b0f8a 0xf241f583ed10b6) (w 0x8fc1358b728f93 0x3d43548ad484d7 0x9ac13c8be904da 0x181443b87c9150a))) (q (q (w 0x17bc1aa8c0710e2 0x21b4226851515b2 0x2fe45c3426b8d6e 0xebc1f2426d8a22) (w 0x9ae1358bfc84f3 0x1f26085857d17dd 0x2e2a135cbff04d5 0xf9421182db139a)) (q (w 0x25c2542c2ad03fa 0x2dce4888ad58766 0x296c2e44b87889a 0x247c1d9899a94b7) (w 0x2e1e1bf8b869717 0x1ab45c3844d124d 0x2ece1d98908970f 0x2fe63538bef9266)))) (q (q (q (w 0x1fa251cca390fe9 0x2fbc35689270bde 0x2e1c0928ad917f2 0x16ea5f7c6ad13ae) (w 0x11c428584cb0ac6 0x209402b87990f86 0x275407a87b702ae 0x146435480dd17a6)) (q (w 0x14ac2ae88871766 0x209a5fcc54103fa 0x2fe4499482793ea 0x27d635689270bde) (w 0x204428c87c70a15 0x27ac30f866b101e 0x16f42b184cb1266 0x24c431e89f50b6e))) (q (q (w 0x249c5f7892b0c0a 0x14ac56c85ef126a 0x1aac092826b03fa 0x203e4eb8b870d5a) (w 0x25c44fac5190a15 0x20443e3852b13d6 0x17bc31e85eb0fee 0x54c02581ac97df)) (q (w 0x22ec4ed827907de 0x23a44c889610f92 0x12e0fe8971123a 0x12c1d989f51221) (w 0x1a642958bef0b5a 0x187c3fb88110f8e 0x20a440484cb0cd6 0x17bc31e85eb0fe2))))) (q (q (q (q (w 0x2a143e488a484f3 0x231448789191222 0x154c1d983b7074e 0x16dc02584a10aba) (w 0x7f429582790ac6 0x17ac3fb88110d32 0x2292025c5ef0c7a 0xecc4878919139a)) (q (w 0x17ac3fb88110f92 0x244213cc5ef0c7a 0x156413c83ef8766 0x12941a885da84f3) (w 0x276c4e681530952 0x25843e488bb0c1a 0x25c448e88e91322 0x12c2dd85bd04f2))) (q (q (w 0x18f42f587f71022 0x1a540fe852b0bde 0xab2025c6590d32 0xedc1d383e517ea) (w 0x1fdc40887c9114a 0x181448a85c10bd2 0x231448c89111236 0x1fda13cc5ef0766)) (q (w 0x1f242f484a99022 0x2fdc4c388bb0b82 0x265c47489910c0a 0x12c13c8971123a) (w 0x1aac0fe85ef1716 0x1a3c28c8b9e8097 0x1f2440887f70bd2 0x1eda13cc2470bde)))) (q (q (q (w 0x146428145ad939e 0xdfc02547b7960a 0x9845c3880f048e 0x275c092826b15b2) (w 0x1fa622687e88097 0x247a407cb750fe1 0x24524e6c93506fe 0x1ada4e7c92b06fe)) (q (w 0x494135852b0096 0x15f445d404b93ae 0x1412135c9711336 0x3d41bb49d794a6) (w 0x1fae40887ea93eb 0x2a160ab802702a5 0x2b661a983931719 0x55c0a980e51345))) (q (q (w 0x20343cd49a383f6 0x203616b84228f37 0x2dd61d78b1907ca 0xc24175c09505d5) (w 0xebc58c8b7507ca 0x1abc1f6837296eb 0xdbc0298258970f 0x11344b7425985be)) (q (w 0x2e365cb87c09717 0x113421d85110b9a 0x158c0d64b978b82 0x2fde26f847297df) (w 0x16f25fcc69f06a5 0x1c340004bfd8946 0x5f403f815e8e1b 0x11ca03fc1b502f6)))))) (q (q (q (q (q (w 0x20341b94bff80ce 0x102c0254c0787d2 0x30362958a449817 0x1464607c44d04d9) (w 0x22e2608c93512e6 0x9e2609c9310216 0x25c44cd88bb089a 0x264435d83e707ca)) (q (w 0x108c1d983af1266 0x303460582ed03fa 0x302e04a81ac84f3 0x101a13cc52b04f1) (w 0xff45314c158726 0x305e11b835294c7 0x140c27e81770319 0x20a440f87b50e92))) (q (q (w 0x10ec28787c10f8a 0xdca3a4c6a50a32 0xff437587c185c6 0xdda3e2c6af0d8a) (w 0x306619a89a505be 0x105c60dca650dc9 0x11c260ec6f70c7a 0x18f460fc66f0f36)) (q (w 0x17042f34c2189be 0x269460c8c149847 0x309615f8352982b 0x2524490826717e1) (w 0x49a5f8c04b1276 0x144a613c0050006 0x113437288311596 0x181449886f70c7a)))) (q (q (q (w 0x30a61a98c250476 0x24aa615c2fd1839 0x24c2616c6050e92 0x221c0db8c2d1856) (w 0xf5c6138c2901d6 0x24d44ed8b670afa 0x2fc41c18925124e 0x1aec13c826101ea)) (q (w 0x1adc35686ab0d32 0x17a453a8bf293b7 0x24fc2e0844d0a32 0x25140a986050186) (w 0x211c45482ff03ce 0x268c138826706d2 0x12c49d89491242 0x1aec2f782791272))) (q (q (w 0x276c35b86ad0d56 0xf5c60e893084f3 0x8ec5b386050afa 0x30940d881e70052) (w 0x2fc60a9815506a6 0x19c5f9cb3708dd 0x2c1c352844d0a32 0x30a62f786051256)) (q (w 0x30b62be83d71839 0x113428c84df183d 0x30b45b389ef00ae 0x30a449886f70c7a) (w 0x30c07588870396 0x268c42282fb17e2 0xe0c4928927126a 0x1aac35689db04f2))))) (q (q (q (q (w 0x1aec35b85ef0d32 0xf241b8427984c2 0xbec42a49a3847e 0x1e543c949db85fa) (w 0x2d9e1eb84168f27 0xfec1b882e10359 0x307e16b837097e3 0x17a2614ca631349)) (q (w 0x3052617c44d0b82 0x30a2618cc191592 0x14ac13c4c298d5e 0x20dc17f887684f3) (w 0xfb435789a49867 0x8d611a8372986b 0x30de31e844d17d1 0x30e619a87c51559))) (q (q (w 0x16bc2d882ff15c5 0xb843cf86f1128a 0xbb4130825d05c6 0x2cac2d7c93b0d5a) (w 0x99c19f82611792 0x2b8e13c88670096 0x2cc00a80270b5d 0x984029825915c6)) (q (w 0x9e4433804b04ce 0x9c411a8a451272 0x219c19a804b04e6 0x251211ac6ad04f2) (w 0x8d44a4879f186e 0x219c52285151276 0x9e4025826704e6 0xbfc4cb423581ea)))) (q (q (q (w 0x2f34302825990ae 0x7fc09180b306a6 0x1ad4211805303da 0xecc13786ad1772) (w 0x9e402582ed04c2 0x2f9211ac235066a 0x8d44a186ad1832 0x16be4a18be484df)) (q (w 0x30643b0479f9832 0x8d611a826f0d5a 0x108a137cb5310cd 0x21c2571c1ed07ca) (w 0x21c43528605172e 0x1adc35a85150c0a 0xe1c5d34b2b90da 0x98411a826f178e))) (q (q (w 0x2da4237423584f2 0x1134617843b0fe2 0x21b4302851510e2 0x99c43b86b50d6e) (w 0x1ab4138827305fa 0xe3c13c838310ca 0x1a946024b69846a 0x11342e08c2f0876)) (q (w 0x2ee62f7860510e2 0x30545e3c0f5186d 0x17bc356840b0daa 0x2c00180f09793) (w 0x2f960298372979b 0x2f2443d8c3910f1 0x1ad443a8bb910ee 0x219435686b70a2a))))))) (q (q (q (q (q (q (w 0x9e411a838f0706 0x21ec0db8c2c9793 0x21d41df8c3910b2 0x3d4595887710f2) (w 0x2f2411f826306ee 0x17bc5b4833510b6 0xe0c43286ad0d6a 0x2cae13c8235071e)) (q (w 0x98c35289f5172d 0x18145dc8871047e 0x21ea131c5ef0d5a 0x2ab461c8c19178e) (w 0x1ad42f7887910ea 0x27d635686b70a2a 0x21d41fd8aad10f1 0xdcc11f89f496d3))) (q (q (w 0x98c43b8b2b16d2 0x1ab435a86b70a2a 0x9e41c18865066a 0x1b92131c235071e) (w 0x18f42f589f59472 0x14642874a39889a 0x1fd640f87f49657 0x21b240fc4df106d)) (q (w 0x9e411a838f04c6 0x23341d988e8846b 0x232213cc23504c7 0xe0c41bc85f181a) (w 0x8d611a8279071e 0x16da13cc2dd15dd 0xe9c1564b698ac6 0xa941e34bc7876e)))) (q (q (q (w 0xb745ad43c7853a 0x307c2114bc9978e 0x11342854c0587d2 0xaf615e85d6982b) (w 0x2eae28c844d1755 0x2eaa3a5c7950e95 0x8d435d8bab8c0a 0x247c0858c36983f)) (q (w 0xedc57183e7114a 0x108c28c891d1232 0x307c48d890b05da 0x29ac138827304ce) (w 0xe0c025852b0b2a 0x244411a8c0d1212 0x1a9c3f44a6b846a 0x8d435d8605139e))) (q (q (w 0xdfc0258273124e 0x2da23f4c52b0712 0x1f1c4ea850b0a82 0x20a440880c30f6a) (w 0x3d43f887f702a6 0x18f42268c370bd6 0x146435b86ab126a 0x99c139852b0d52)) (q (w 0x1fa4498892103fa 0xdfc60683890096 0x29ac1bf892714d6 0x2eac35a4273981a) (w 0x7fc42182ff1236 0xe3c485812504e2 0x8d41c389090d5a 0xfa45e3891c84e3))))) (q (q (q (q (w 0xe1c48489190846 0xe3c485812505da 0x9c411a827310c6 0x244411a827310c6) (w 0x2ee435a4125846a 0x1ab428c804b04ce 0xe341c4837f10ca 0x7fc6198273024a)) (q (w 0xe341c488670096 0x21e2133c273024a 0x99c21183e9178e 0x219402582ed10ea) (w 0xe341c4886706fe 0xe34436812504e6 0x20da025c273024a 0x12c462838d06fe))) (q (q (w 0x193c577404b846a 0x2842092c6f10dda 0x281c09242358236 0x22ec085893284cf) (w 0x1b4c34d85da84e3 0xab41fc86ec84e7 0x1a4c37847e995de 0x10ec4c346ef8dde)) (q (w 0xcd419b81268de3 0x96e106825a824f 0x195a19ec20f0679 0x186432a46578c32) (w 0x10be21784568cab 0x13e222bc4330b85 0x10b422144f98862 0x10b621684448887)))) (q (q (q (w 0x97212fc20d04bd 0x185c31b425d841a 0x170e30b8638888b 0x8e211dc20b0475) (w 0x82c11e42398416 0x18de35689a4847b 0x1ad205fc39f017d 0x183c31446398d5a)) (q (w 0x189e30786268c53 0x88a127c205049d 0x184432542238406 0x89610182248c97) (w 0x26c2113c203044d 0x23b454547f18702 0x20de3548b0e8fef 0x2ada4d8c8cd1635))) (q (q (w 0x1ab45cd49cf8a2e 0x29ae0f78b70940f 0x2c32545c5f3185d 0x3f45da4b0d8a52) (w 0x2c6e0858b58961f 0x2cc257fc51715fd 0xe045a54b318702 0x2d6628b8b7c9697)) (q (w 0x26ea350c6970d41 0x15e425d49bb8702 0x2a862918aa08977 0x30da51cc5f71471) (w 0x18443244b718bee 0x2dd60f48b748c93 0x3082564cc191591 0x80c4de4b7d8bee)))))) (q (q (q (q (q (w 0x1c2e3858000937b 0x2381c7030001 0x1c7402440018e12 0x2c639280b08093) (w 0xa6a384c7670535 0x1e8c23c429b8ed6 0x1c963d284788e3b 0x11e23b3c7a908f1)) (q (w 0x1eb423c476b8f56 0x12763d7849c88f3 0x1a42260c7b10981 0x206c34847a39032) (w 0x1d1e41487468d23 0x1272260c8290981 0x20943d1449d904a 0x12640880488f47))) (q (q (w 0x1d1239ac7e30e69 0x1e5405847458f2a 0x1c2641087088163 0x1c0a38ec8210e39) (w 0x208c39247039046 0x1c7e40e871e8e4b 0x1d5a3a8c81d0ea1 0x201c0004757903a)) (q (w 0xa6e403829a8003 0x1cf23b3c8070ecd 0x1f5c385473d8fae 0x1dae3eb876a8e17) (w 0x1cfa391c7870e45 0x256400a473f8f0e 0x120e24180148f0f 0x52218c4310029)))) (q (q (q (w 0x109400a4795919e 0x10ce2198014884b 0x5223ec47d0029 0x23dc00a44898912) (w 0x1ea64aa80148f4b 0x523d5c9390029 0x259400a47ad92c2 0x1ec64ae80148f5f)) (q (w 0x523ebc94d0029 0x21ac00a47e3924a 0x20464a88014900f 0x5240cc90f0029) (w 0x223400a481b9096 0x4e009848c802b 0x1232004c0090919 0x23843c3400f801e))) (q (q (w 0x115e1088456891b 0x1e5205fc20f017d 0x234421247878402 0x10ce1088432884b) (w 0x1ea23cac8c10f49 0x23343d547a591ba 0x1eae47487ac8f53 0x1ec23d6c8ed0f5d)) (q (w 0x23543eb47af91ca 0x1f5e46487e28f63 0x20423f1c85f100d 0x231440c480791b2) (w 0x206641f881a9023 0x2daa00ac8810029 0x10745e4481b8a2e 0x20862f98b96903b))))) (q (q (q (q (w 0x1ea2411c21b1739 0x1042412c11d022e 0xf444e88829945a 0x86c5268346907f) (w 0xcbc19687789097 0xd141a4821910d7 0x25241238368911b 0xda635686ab1242)) (q (w 0xd4c61280290475 0x293c4d3884a919f 0x42c1b1484b8d4e 0x1e0c1b148e187a2) (w 0x243e162844491ef 0xf12492c2d9064d 0xf1634e86cd184a 0x1b36118833706a5))) (q (q (w 0x290249cca631491 0x173430782b30932 0xb9c201494d8b96 0x25463628aa70dda) (w 0x26224aac63d1235 0xf4449a49598876 0x8bc1a9495d87ae 0x9542184961866a)) (q (w 0x243c369496594fa 0x20fe1be883e921f 0xdf41958b9113a1 0x45c4084a2d87a2) (w 0xae413c4a49823a 0x108a13cc6ed0dde 0xfc65e3881d07e2 0xc2440ec3e90845)))) (q (q (q (w 0x15042d24a4d978e 0x2ba62948ae894fb 0x2825b5c6fb03aa 0x13fa5cbc2d905ca) (w 0x2aac2394b9b81a6 0x284c35284fc9557 0x2eae5098502973b 0x2ed612182490ef1)) (q (w 0xab25dcc6c50dd9 0x1c1218ac3150612 0x91c2f34bc981ee 0x29e260fc5c10c7a) (w 0x136423c4a798ace 0x91c61144d189a2 0x15a62b485a29843 0xd7e09e835f04f9))) (q (q (w 0x30be31d85630dd1 0x30de33786dd0b4d 0x19a261dc2fd0835 0x9da61ec60f0c22) (w 0x205261fc2050406 0x150c23c4c418e6e 0x1d9439b835e9887 0x1f9440a8c3686bf)) (q (w 0x1dac4008628986f 0x31162cc85008c53 0x159c53c8a010b45 0xccc1b14c478a86) (w 0x13f2625c0f71893 0x159c2d14c4d8a86 0x24d41f988a6989f 0xfac1f688bc98a3))))))))) (q (q (q (q (q (q (q (q (w 0x150c2b44c5198a2 0x314e38087da8ad3 0x15146274c558b46 0x211c0ee88888a8b) (w 0x315e12385e8989f 0x31661ef85730dc9 0x1ea2062c0c50e15 0x316e004800f0026)) (q (w 0x11cc13f85c70ce1 0x11ca62ec06909b6 0xd9262fc0690876 0x3c3d64c61848a) (w 0x1792631c9950012 0x319e2e08c658c7a 0x2f221edc3db0dc5 0x1a409e4bc981fe))) (q (q (w 0x31ae21384fc98d3 0x1c74636c7fd0c4d 0x31c61598c6f8c1e 0xbaa639c2b30c4d) (w 0xffc5dc42eb87f6 0x31de34785e898eb 0x31e6102820304f5 0x308a63dc0450bd1)) (q (w 0x179263ec2cd0596 0x226a63fc4b7097a 0x320e1d98c818762 0x31ca63dc04318f5) (w 0x17042e44c858926 0x5f424a8082990f 0x1e9c06387048107 0x322624d8c70892b)))) (q (q (q (w 0x322e30a86110dbd 0x232a646c49b0b91 0x187c3694c8f8766 0x324e03484709923) (w 0x9ea5a8c05916a1 0x3c3d24c95803e 0x1d8264bc0090026 0x316a64cc3b311d2)) (q (w 0x184c2e44c5b9286 0x1b043704c9b8c1e 0x327e07d8364993b 0x29a326c64d154d) (w 0x1db2274c09709d2 0x223a17ac2ef05ea 0x3c3d84ca1877e 0x328e4b680130012))) (q (q (w 0x329620c8a9504f9 0x16a2653c241079e 0x1b043714aa39546 0x1052654ca41079a) (w 0x4fa398c7310f1a 0x27643724cab96aa 0x306e60d8418995b 0x32be3df87930829)) (q (w 0x9f2658c3e70249 0x1e742394cb3901e 0x2ca413d4cb58e66 0x32de2e082470b9a) (w 0x17a265cc24704f5 0x17042fa8c210972 0xacc2e54cbb848e 0x32fe4dc8c4a997b))))) (q (q (q (q (w 0x1daa660c7830ff5 0x329a2b3c5710ace 0x26e41b342ef85de 0x32fc09e49b9827a) (w 0x317a653cbc90e0a 0x269c3ce85c9190a 0xcc41b0877d0efe 0x87465387ff0ed2)) (q (w 0x180435285c1196e 0x1ffe4dc80ff0876 0xcc4383c7070eb5 0x85c3ff876904fa) (w 0x180465b821d194e 0x26e407f86a50876 0x9f454a84108fff 0x31e459485cc952b))) (q (q (w 0x318a642c2030412 0x26e2631c9950026 0x32b43ec4ca781f6 0x32fe4d38c9a995b) (w 0x17a2653c3d1194d 0x17d42e082471966 0x33163c9841a9987 0x317262fcc5f0f42)) (q (w 0x1e3c3af8a9f145e 0xd7c20c4c5d8f1a 0xbf42d387e50f26 0xb9c58c4cc78df6) (w 0x2dd60f48b751776 0x332618b830b0559 0x186430e86e91329 0x333607883529997)))) (q (q (q (w 0x333e09f83790b4d 0x1722668c7db0b41 0x2dd44284cd3934e 0x26dc1b14cd59306) (w 0x186c22b4cd78f12 0x336e1238ca499b3 0x251c66ec6fb132d 0x3386173865499bf)) (q (w 0x221a671c0f506cd 0x1b7a672c54b077e 0x29a673c5a31402 0x1baa674c30d012a) (w 0x2ab4675c64f0802 0x249c1238ca7115e 0x25b44b886c51872 0x1a429481d511aa))) (q (q (w 0x106a653c93b0d56 0x25bc17e86fb18ba 0x14a449d81d5194e 0x1ada62ec9690c02) (w 0x33b63568ca78a5a 0x33be2ca8129124e 0xbbc1e982470ffd 0x252c469865919de)) (q (w 0x1a429481d512d6 0x25cc37c89690c02 0x317a177c93b18ba 0xbbc4b784db05fa) (w 0x180462e89730df2 0x24ec0ea89690a52 0x1ffe07d88ae85df 0xd8a177cad505dd)))))) (q (q (q (q (q (w 0x169a56ac0fb07a2 0x1ef427e4c5d98fe 0x92c1b04c5f8fda 0x9341b24c7f879e) (w 0x1db43b4870b1792 0x12d425885e499df 0x200c3254c5d98ba 0x10a421384689007)) (q (w 0x33ce0c180a699e3 0x33d60548025014d 0x88a67bc25106e5 0x2f427c4cf9856a) (w 0x4645f6879499f7 0x23e267ec1e7022a 0x42c2874cff8ade 0x340e35688f11a03))) (q (q (w 0x29c05480250119 0x8fc07a8370804b 0x151c25a8c889a0b 0x13f42e484691762) (w 0x1e742548831082e 0x2b2c3c98a13134e 0x142c3e587c30f8e 0x113435285c10876)) (q (w 0x240c30288fd0a32 0x1ab447883d311ea 0x23e42f783bf1106 0x2a6428c8c149913) (w 0x322431e86e5105a 0xf4c47c852b0d76 0x26a644c6ad11e2 0x160c0d481a705ca)))) (q (q (q (w 0xdf4478409b890a 0x342632a86ea9a0f 0x2d6a685c3b31209 0x15f43a44d0d8d5e) (w 0x344627c86a29a1f 0x344e4d985630a15 0x1b4a68ac52b02a5 0x2c03d4d178c56)) (q (w 0x1abc1f84d1981e6 0x2f1c664881c9a37 0x18144814d1d874e 0x17ac47e863d1a3f) (w 0x1ed41ae8a751516 0x23e44ea844d17a6 0x2a0435d89070bde 0x23bc35480dd0a56))) (q (q (w 0x15042ae88830766 0x2ec2690cc0d11e2 0x12a441884230792 0x18f43e38acb062a) (w 0x240c28584f7074e 0x158c2618519089a 0x17bc47c84a30cea 0x27ac2de85b7120e)) (q (w 0x24042958a810d76 0x199a4f5cd211182 0x1bdc31e87c7145e 0x158c30f89030a16) (w 0x16dc36984cb0cea 0x1b92690c5ef0b7a 0x2b2c2be8d239062 0x3d467e85111146))))) (q (q (q (q (w 0x1b442ed835102a6 0x240c30686f70c7a 0x2a0448386950d76 0x110c47c844d0a32) (w 0x1adc34c8bed0ab2 0xd745454cfd8a56 0x1ed44d98a750a22 0x23f421d86a509fa)) (q (w 0x34842a08cfd0c0a 0x23e41e98519089a 0x2a0435d8693120e 0xdf4477852b0d6e) (w 0x303447889eb11e6 0x1bdc68f88fc93d7 0x42c2be8c890e92 0x2a0435d890711f2))) (q (q (w 0xdf4477852b0d6e 0x228c44188f307a2 0x6c40f381f303fa 0x27ae60688f113d6) (w 0x2df2644c8cf02b1 0x14ac5404b7d889a 0x27ae4f5890499fb 0x168c68fc9ff0a1d)) (q (w 0x34962268a1e9a43 0x349e5ad864f178d 0x267a694c07302b1 0x113440d4d2b9366) (w 0x241c48283b91106 0x23ec1be88f31502 0x291447888f913d6 0x34be27086709a5b)))) (q (q (q (w 0x1ada698c51711f1 0xefc4824d338d32 0x138458f4d3591de 0x1aac4834d378602) (w 0x34d269cc6f90d6e 0x145c6904d359a5a 0x34ee35588f916c2 0x45408c80730f29)) (q (w 0x34f60f1815302b2 0x1b40f1811902ad 0x18fc22585e49a7f 0x350e31e86e49a83) (w 0x1ada6a2c3d70ae6 0x168c3ec89b31a06 0x152c47c85170ade 0x23ec69a8883039e))) (q (q (w 0x3943ca4d0393d6 0x34fc69e80ed0f2b 0x23bc4208d031146 0xd7451c4d039a5a) (w 0x23c44838b6107a6 0x1ab43558d3b1206 0x23f435d86b70c0a 0x16a21aec8f90d4a)) (q (w 0xd7269ec66f163a 0x27ac47d81cf0a96 0x16a21aecd351106 0x284c3ed8d4789ba) (w 0x30c47c85170a02 0x5526a4c1cf0a96 0x1a6469d88cf01ea 0x152c35d86b70c0a))))))) (q (q (q (q (q (q (w 0x18f44834d4b839e 0x19bc35b86ab1a9b 0x1f7c51783010bde 0x350a6a7c4e10b52) (w 0x23c44838b6106b6 0x1ae435686ab1a76 0x16a43ec89d91a9e 0x352c48184e11a62)) (q (w 0x23ec0e7854b1a92 0x23bc69a888313d6 0x34e41ae8d031a5a 0x23ca1adc9eb11f6) (w 0x34b4477835b1a16 0x54c026815886b7 0x267c61785e486bb 0x309411d4c2f889a))) (q (q (w 0xee44414d0386a6 0x34c61d988ee9a5b 0x169c3ed8a1315ae 0x15cc28a84db0372) (w 0x241c37a83eb1146 0x28ec2f54d3587da 0x6c468d89069a73 0x24042cf85a10dea)) (q (w 0x2ee45b04d3b9182 0x284c3ed8d3b0ac6 0x1ab41d988ef15ae 0xee44418d350a96) (w 0x23ec26d835b0a2a 0x291a69ac90513d6 0x15bc65888a3062e 0x2304480856316c2)))) (q (q (q (w 0x10ec50b431791f2 0x152c06e84dd11fa 0x220c420860511de 0x7c40fc86b50766) (w 0xc5c4828d1d0362 0x230448086ad11f2 0x27ac47d8d351206 0x1aac13c8a46862f)) (q (w 0x23e42b788a307e6 0x158c4f588fb1182 0x9e64f588fb16c2 0x130c002808d014d) (w 0x14ec2c7817108f6 0xf9404a81ad034a 0x42c5ed408d8612 0x1aac1f88904942f))) (q (q (w 0x16821f8c8c11202 0x23442084dd039a 0x3d408587db1146 0x37456b8bdb1426) (w 0xe9c1dc88830a96 0xfc448283b7178e 0x342c47788f90d52 0x27ac47d88c11202)) (q (w 0xc5c478835b0a2a 0x3745ed408d84f2 0x42c35483f18a96 0x14544f588fb11f2) (w 0x9e418b88f106b6 0x79445181f11106 0x9e468588ee84f3 0xc5e0858b2a84f3))))) (q (q (q (q (w 0x1c3a046c2790119 0x1f6213cc6a50876 0x1f0c4cf4cb19a56 0x1a9421d870f1a6b) (w 0x34ac3da470f91fa 0x2d660e78b589a77 0x352628183430b99 0x228c4d981c3147d)) (q (w 0x352e07a811b0a1e 0x267c31e8acb1a45 0x26cc2068a3e9a47 0x103626d899f1a46) (w 0x1a9450989a71a91 0x70c2b785a6947f 0x353e1fd8a069a93 0x35462b78cb11a91))) (q (q (w 0x1bb26a9c6a515f5 0x1aac4518d558802 0x158c5b0856f0d8a 0x1f644d9899f1aaf) (w 0x73c47785a9155a 0x2304480854b15ae 0xd6c28a840c9ab3 0x23ec04688f30df6)) (q (w 0x352c1b84d5b93d6 0x1b1453186eb05c6 0x23c43568d5b120e 0xf044778d5706fa) (w 0x356444183bf1586 0xd6c28a88c11202 0x136c04688f30df6 0x34d450989eb11f6)))) (q (q (q (w 0x220a69ac9eb11f6 0x2ab456188ef16b2 0x1bec26d8d351aae 0x23cc47d88c11202) (w 0x341a69ac9eb011a 0x2ab437688ef07fe 0x355c36286ab1146 0x24042b18b610ade)) (q (w 0x23cc4f588fb1182 0x28fc3e14d07811a 0x23f44cf843b0b82 0x1ab435a85ef0c0a) (w 0x145447d837d11e2 0xd6c4f5808d11e6 0x1c3e302870e9a97 0x11346abc6f915d5))) (q (q (w 0x1c3c35a86ab120e 0xefc441854b039e 0x240c6838d4b11de 0x14544f588fb1a6a) (w 0x23e404688f306b6 0xd6e30286b4811b 0x1c3e0748073029d 0x1f02046c08d1209)) (q (w 0x143c47c47c185ce 0x14942d187d91366 0x2ab460c80f503aa 0x1ab446089051202) (w 0xe2c477840b16a6 0x220c2a5808d10c2 0x21841c588ef077e 0x18da4f5c905011a)))))) (q (q (q (q (q (w 0x2f9619a86ad17ca 0x2412683cd1f0b4d 0x1be44838d1f9872 0xe2c5a988ef13d6) (w 0x218446089010816 0x29d454549eb811a 0x352e17186549a6b 0x2e6a6acc4cb0cfd)) (q (w 0x14c12e4b9b8876 0xe9418a8af69ab7 0x357e081850e9abb 0x13026b0c2b518dd) (w 0x26cc32184490976 0x130629686ba8977 0x14346b1ca0b0bc9 0x18ac4f4835a9acb))) (q (q (w 0x35a665885a69acf 0x23c41d9838111dd 0x282c2f44d6b8d5a 0x1654046852c9adb) (w 0x21844828d6b0d6e 0x27ae4f588f3011a 0xfcc37782dd17bd 0x33fc4f54d6b95ee)) (q (w 0x35be3558bb899ff 0x1bbc37687c115dd 0x9741b94aef94c6 0x33fc45183ff17ca) (w 0x23044808aef053a 0x23bc19a89eb0ac6 0x2d4c47986ad0716 0x297267fc08d10c2)))) (q (q (q (w 0x17042f98d718876 0x33fc5b04d738d4a 0x2d844f54cff93d6 0xfcc5dc890496c3) (w 0x158c47c856f1146 0x2d843558cff13d6 0x2d860328b7c93d7 0x14425fbc06517ed)) (q (w 0x1e5c2384cff9366 0x23044808bc69aeb 0x23bc1c088f107d2 0x241404688611a16) (w 0x35e652d85029aef 0x35ee237812f0a21 0x113451f87990f86 0x181447e843b0b82))) (q (q (w 0x23bc47c85150bde 0x1ad404688611a16 0x23bc1c088f10d5a 0x35f604688611a16) (w 0x1eec4d9879d1af5 0x35326bdc5030f6a 0x8fc34e85eb0dda 0x3d42b1837106ea)) (q (w 0x26cc53a85110a16 0x7fe0ff8a4c9a9b 0x137c2268d4d1ae9 0x17bc0ff884100ca) (w 0x35f435a88f91206 0x35dc48286b70a2a 0x23bc1c088f10d5a 0x218446089011a16))))) (q (q (q (q (w 0x27ae4f588fb011a 0x4ac55a82131041 0x1a9421d8d7b0186 0x240468f412b889a) (w 0xe2c4778b531182 0x23443089eb11e6 0xdcc1e489c0949b 0x2dc42f2823f0d16)) (q (w 0x20c452689070c7a 0x14443e38acb0952 0x1814481844d066a 0x1adc28a812b11fa) (w 0x18e42f788f90d5a 0x23cc1c588ef16a6 0x2936046886113d6 0xc15683bb01e1))) (q (q (w 0x9741fa8ac90016 0x18dc60c83771146 0x240452680f501fa 0x1ab447c83351182) (w 0x23cc1c588ef16a6 0x236046886113d6 0x19ba4f5c5271735 0x10ec27f4a4d8602)) (q (w 0x17c42e54b9b8a46 0x14c42804d0b8b82 0x81410383609a3f 0x35de08185109a9b) (w 0x11ac6bec0651091 0x109c21484cb09e2 0x7d46be813c9aff 0x28142884d7d8362)))) (q (q (q (w 0x360e0fe85b69b03 0x329a549c0771525 0x361e2ca8d858252 0x36261c281d50271) (w 0x362e2dc84cb08d5 0x3636213842900d2 0x362e21384291b15 0x8fc11886090521)) (q (w 0x1a243528b4912a6 0x15c09a81310a06 0x6c46c688f51b16 0x1f0c5098103084e) (w 0x14846bb87c70f3a 0x2b5449b41318852 0x8bc1a983b10652 0x5a40b588ab084a))) (q (q (w 0x4d609c80d31116 0xe1449b83b312bd 0x1a447a813502d7 0x2b562f786b4826b) (w 0x362e213842908de 0x4d4061816b168d 0x14dc29d81311b16 0x1f2c39b87830206)) (q (w 0x14846bb87c70f3a 0x140a098c94f0852 0x243409ac0d70d52 0x1f0c5098d870262) (w 0x109c21485211aee 0x315c47a41319296 0x11a426d895b0c16 0x10ac21384290bde)))))))) (q (q (q (q (q (q (q (w 0x1ad40b5c4a90f3a 0x362e28e87c71b0f 0x42c4b18d551155 0x14746c58511156e) (w 0x1b4c1628397055a 0x14f44ab88d10852 0x252c4af85370a76 0x21a4295894f1246)) (q (w 0x2baa098c9230262 0x1ada29ec54b039e 0x79c2db41318262 0x10a428d8d769aab) (w 0x36362958d549b17 0x273c4a78d8b10d2 0x73c2d14d8f8852 0x145c2b686f90a96))) (q (q (w 0x71c06989be9b23 0x253c6c68869070a 0x26cc39b87d91b22 0x5a44458d8f0f96) (w 0x16da6c7c5370a76 0x6f44a788690a56 0x1d2c0c681b10386 0x42c2be85130f96)) (q (w 0x56c2148d8f1156 0x56e1e985370a76 0x257c35483b31219 0x24dc21380d30a06) (w 0x2bb41d8890c9b1f 0x222c0b488ab07be 0x1f0c3c18a131b1e 0x24dc28d8d8b0f96)))) (q (q (q (w 0x360e2958d8295db 0xee4486881b1115 0x360c4a7895f0766 0x56c49b8aed10d2) (w 0x252c09886ab12c6 0x14dc29d89230852 0x14ee52983488263 0xba40d64aed95ae)) (q (w 0x26cc55b4d838dde 0x15bc0dc8d209b1f 0x3ec4554d938216 0x365e27885b89b2b) (w 0x2b0a4eec42913b9 0x36664ab88d1012a 0x366e0f981e702d9 0x367600980090849))) (q (q (w 0x3741a44d9f89ca 0x368e0b2888a9b43 0x315e215842918ad 0x1f2a6cfc4eb1b3d) (w 0x368c45548f791ee 0x36961cb81709b47 0x13f20c9c19302b1 0xdf41e98427195e)) (q (w 0x145c4a54caf8d52 0x26cc4e74caf995e 0x13f44a587b51b4f 0x36a621384290a2a) (w 0x1cc6d4819302a1 0x22ac434884901d2 0x6c40e181d503ae 0xefc48686a9195e))))) (q (q (q (q (w 0x2b1a0c9cda5126e 0x256a563c42b084e 0x254c3028cf109b6 0x1eec3ce87eb158e) (w 0x17bc354842709fa 0x13f46c387ba958f 0x109c35486b70a2a 0xefc4864caf8d56)) (q (w 0x64c657c963195e 0x1c643f841939b4a 0x32ba6d5c7bf1b0f 0x369449b81930df2) (w 0x10ac35e88168327 0x35c6d58502902f 0x32be35484270a4a 0x33aa6d5c9cf1295))) (q (q (w 0x256c3558dad8d8a 0x36be37c86fb12c6 0xf4c4e78a2b0829 0x115c31880089457) (w 0x1b4c3518b5b0ca6 0x258c35586c50802 0x252c27c8daf1456 0x15041be89570852)) (q (w 0x1e244d98daa88af 0x28ae21483d30826 0x28ac4b186ab16b5 0x2e5c05082ed05ba) (w 0x167442480731b32 0x5fc0b9845703ae 0x21a41cb8ac30306 0xefc486837d195e)))) (q (q (q (w 0x255c4688da50326 0x248c0988937084a 0x1b142008be08307 0x128c00441938d56) (w 0x14ac6c685bd0b0e 0x26cc6c5894a88af 0x254a2cec7f10ee2 0x256c139846d0bfa)) (q (w 0x127c02b80290f2e 0x240a8881709d6 0x161c0ce86d30996 0x14ac6c684570b7a) (w 0xcac354859d10d2 0x15741df8181121a 0xe5c0b9817103c2 0x253c21389570852))) (q (q (w 0x109409889230306 0xe7c1df817082e7 0x2fe0988173017e 0x2fa0b9c7b50a05) (w 0x1c643f740bf8772 0x4c405f8da48307 0x14ac0fe8152817f 0xe7e2148510833b)) (q (w 0x10960e181cf1b45 0xd2222bc0d3168d 0xe041b1446d8ee2 0x205e19580fb0b3b) (w 0x53c18a830300f5 0x5bc1f281e50846 0x23441dc83b7178e 0x106a515c39712ae)))))) (q (q (q (q (q (w 0x24343c98aad1b5e 0x1c6c23580dd0f42 0x10a426e82fb00ce 0x152c213895711a2) (w 0x258c20081ac8e37 0x25450f8aeb0ac6 0x258a5cbc4291b5e 0x243440d8ac71466)) (q (w 0x21240f18b97155a 0x234421483830e36 0x53a38dc54b12ae 0x355a563c1e300f2) (w 0x354c4a94b978852 0x5ac47a87bb0c12 0x258c35586b50e36 0x253c212854b172e))) (q (q (w 0x222c05c85150a56 0x152c5cb442582ca 0x253c6b789630a2e 0x6c40f38197032a) (w 0x2e405a842502a6 0x65649b81651116 0x158c2b785b7129d 0x2b2c4ee85130a2a)) (q (w 0xcac1be88e10f02 0xefc0bf8185121a 0x654455816f0216 0x252c49b83970852) (w 0x2e405a80051456 0xefc5ca888a816b 0x1f2c38c87f1121a 0x252c1c284291b16)))) (q (q (q (w 0x146c3548a0482df 0x252c06884271b16 0xee41d9888b121a 0x2d4434816f126e) (w 0x2d60988923017e 0x105205fc5fb18ad 0x2344133413199ae 0xbec20c416f92ae)) (q (w 0x6161ad895a82ff 0x1aac2f985f712a6 0x65e4ab8d9e832b 0x99e1d0839b0dd9) (w 0x35521d0c52b0d75 0x2c5c47a44258a82 0x18f46b1839e8e37 0x10a44a581030a42))) (q (q (w 0x40c289439f8856 0xf7c40b4a2b8852 0x362c06b8a04902f 0x2e5e21385151296) (w 0x257a62bcaf308dd 0x148c58940b5816a 0x2432589c4270852 0x18ac2eb4caf8d52)) (q (w 0x2af422185d899af 0x36660f985b69aaf 0x367e2e489a90ccd 0x222a6d1c1e10b6d) (w 0x243428180d3077e 0x257c28a8427172e 0x21a46c587c31426 0x4d25cbc94f0a56))))) (q (q (q (q (w 0xefc6664135884e 0x182411886b50d32 0x257c5cb86a512a6 0x4d405f890d11ea) (w 0x1f0c3e38a130952 0x145429588691b16 0x33364a780030016 0xecc0b8815b126d)) (q (w 0x2a044b18397077e 0x369630286ba82b7 0x56e666800b02b5 0x22aa0c0c18101e5) (w 0x277c2b188691b1a 0x1464214850b1b16 0x1c40f981589b1b 0x21a406e88f51116))) (q (q (w 0x12a409a8503017e 0x36343e187c71426 0xc00584270302 0x1aa428c894f199a) (w 0x6b20c0c15b121a 0x362c07a88691b36 0x3742c389b317a6 0x3c3da80990736)) (q (w 0x31ac0b681711116 0x150429b855d0ab2 0x243428c86a90302 0x253c005895702b6) (w 0x1bb20adc94b12be 0x1aac0b6c6e919c2 0x14de3c18a908303 0x56c05a4ccd8ff6)))) (q (q (q (w 0x147c6bb415b9246 0xaec0b7451f8852 0x78c05180a904ce 0x21244ad86ab0126) (w 0x158c455886912c6 0x132c26e84db00ae 0x267c4ee851f156e 0x2bcc565846908de)) (q (w 0x10a42fd80bf0ff2 0x2e22054c51d084e 0x21244ad831d0126 0x1c426584dd09b6) (w 0x30bc362895e82df 0x11a43cb826794ea 0x258c355816f15aa 0x147c55b88ab10d2))) (q (q (w 0x10ac213842913ba 0xc74340416f8a3a 0x136c31d884912b6 0x11a42f284cb09ba) (w 0xaee21584270852 0x18ec2f6823f0525 0x212418e806f0d02 0x10ac21484cb09ba)) (q (w 0x5ac15d85f712b6 0x5bc3e3879d0952 0x1be42d3451f8a3a 0x75c0ca89630ada) (w 0xc7418d8849126e 0x6562fb895b0a3a 0x94c11683970559 0x255c4688293052a))))))) (q (q (q (q (q (q (w 0x15c0ca85f312a6 0x1f6415d851f08d6 0x26cc3ce84a902d6 0x2a447a816f0f8e) (w 0x2d421384290a3a 0x2a60ad89231296 0x105205ac32b0f45 0x36546be415b838e)) (q (w 0x6f420a416f83c2 0x65e0078196832b 0x277443481e71155 0x36721cbc4291aee) (w 0xb7c211451f801e 0x255c0cb45ed851a 0x2776250819789ca 0x252c455810b0a25))) (q (q (w 0x2e262b184290b0e 0x16ea28fc9570a3d 0x27764ee851f1712 0x257a5c4c53b0a05) (w 0x33862da8c2f8ab2 0x16f46bec1e70b25 0x3384540847f08f6 0x40c47b4d8b985e)) (q (w 0x2a044b14d8d9456 0x7b454085929b2b 0xf4c6c6894a8b27 0xf446c64d9b8ac6) (w 0x258c2c4894b1156 0x158c2c989371b36 0x164c61785bc8b27 0x362c434847f08f6)))) (q (q (q (w 0x150428d8c6a8b27 0x115c0b7888a985f 0x16f40d884290a36 0x1f0c39b8a13185e) (w 0x362c4348a2b0f96 0x158c2c986891296 0x182c1cf895a82df 0x2a0447a85ef12c6)) (q (w 0x21a40b783870d76 0x5be4918ce11b16 0x1adc3558c6512c5 0x29d421584290bde) (w 0x164e1e9836288af 0x19ba22bc4570d75 0x24dc18084df0dee 0x222e0fd81fd1092))) (q (q (w 0x147c08585871155 0x16f42b185350a26 0xe7c434888b0b76 0x17943fc8acb1296) (w 0x10ac2148d950c7a 0x115c404816f1246 0x21a21cfc6bb0bde 0xe5e1cb81e70a42)) (q (w 0x16ec2de858313b9 0x258c3e488ab072e 0x12a45658a811296 0x182c47a80bf0ff2) (w 0x10a41cf895b0d76 0x19aa0b7c16f1246 0xbfc31e80bf1476 0x139c4ad88490c06))))) (q (q (q (q (w 0x14fc30f851f032e 0x132c05489230da6 0x2fc0338cb28153 0x256c424860305fe) (w 0x154c28f819709ce 0x1aac4b182470152 0x257c35b86930d2e 0x2a6025816f1246)) (q (w 0x1f2c3c1824706cd 0x42c1ef81978a26 0x16042c189631156 0x158c261894b0a3e) (w 0x248c214804b0152 0x154c48740a982de 0x2bcc28c8cf0872f 0x10a42fb85e50ff2))) (q (q (w 0x258c31e894b0856 0x182c4ad839f8d56 0x2a447a86b70d76 0x1ada054c16f0996) (w 0x13ac4ad84cb073e 0x2ab2054c16f0152 0x181433d868305ba 0x255c4688d7f0c56)) (q (w 0x258c2fb8c6482df 0xe7e21584290d56 0x1ad42f786090e35 0x254c0b7895b073e) (w 0x24344af8b970d4a 0x284c3ce84a9026a 0x21a46bb87c30f8e 0x2a428a852b1296)))) (q (q (q (w 0x248c21384290b2a 0x2a4589894e8153 0x99a0b7c79d0bde 0x33c44b187970d56) (w 0x136c4a5851d156e 0x10a42f7816f0f8e 0x5be054894f0856 0x5bc53a839f0d69)) (q (w 0x1e5c2fb8cf082df 0x253c26d851d02de 0xbf4337416f8152 0x5be0b7894a84cf) (w 0x267c2fb89b519e1 0x17a21cfc4db0a3a 0x280c372445794ea 0xf4c37c87128a27))) (q (q (w 0x15b44cf451f8ada 0x2a044a589630a7f 0x23d405f87f91596 0x253c49186bb0c16) (w 0x1c4e0b7895b0152 0x354c579859719e1 0x1eec3e387f9133e 0x18140b580bf12a6)) (q (w 0x2a44a786b50bde 0x252c28a816f12b6 0x1ad20b5c9230e26 0x5ac47a85978c16) (w 0x32ba0b5c16f12b6 0x15042eb8da90462 0x17cc4a98d670c56 0x2fc4af88f50576)))))) (q (w 0x2adc3e3879d0952 0x1a5435586b112c6 0x1c4c28a894b02d6 0x2a44a789230852) (w 0x54c16f12b6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(18,515044718053547161499015979150),(36,128450951049373550557331463),(37,15099961385),(63,3166850113202627131669032778891504861430579217),(65,47193029763943741735573544944300851204),(70,11274756136),(77,557139212270719285252192338054),(84,1491011),(88,15975105562108967944211),(90,15385134060406556778549),(98,1002751380351690879196421210116),(135,118476722705714804257079302),(146,77078097884006443725979810),(147,815249949449183366),(149,453140762109164421861536636953),(152,316932297389274585057307394070),(154,1531272256314318873),(173,96718788228421268019585049),(175,17613853160286055090968586459025743899),(176,115759370103550851135701040),(179,67102393593621030745907350),(182,9408965512754752110798),(185,1855546824057192468),(191,792320313167227027617246085137),(192,1148555360040894670),(193,2924853),(194,135255299063875),(201,1148557008301318303),(202,96718788228421268019601433),(203,232759024105051534151836311574),(206,1013416029299327124),(255,76473192180267822683013265),(273,10773132750418941878276),(274,10773348923201055662084),(275,10773348927599370608644),(282,1148518522240098457),(284,810742502202318980),(285,1026915284316102788),(286,1026919682631049348),(295,10846928735012546469894),(299,2941257),(300,1135039057156775977),(301,100067236446375),(302,95668787273862),(303,100067236438150),(305,12148039744),(307,911162558709727164256689332265),(309,139654889455711),(310,257518127749439373908791050262),(311,7084369471805827055673),(312,1135007172259405847),(313,9335115476717939490980),(316,229254953140312),(333,14794766160564486242338),(350,8560320698772593418404),(373,71937838568131166416920721),(375,68915449876284992429301785),(378,122105418783587037975224354),(394,8633945523490613641361),(395,1540282755446136863),(414,837769598330101906),(418,1387139475112755220),(423,16576921686),(429,16510755045),(430,972865490711117959),(431,589386341256018665118200357433842335948808),(436,74659766408680661695406111),(440,104465886920854),(444,2892057),(459,76473782543651420071747788),(460,9261080772203603312788),(462,9076816013242425368754),(463,508960090515759171),(464,15571099801),(468,1053941830285279389),(482,77078319289954831235776660),(483,138550546129052),(493,115457138711704185023717407),(498,8633945526239057166495),(499,9408893426020367302818),(503,139101173628980),(504,287231409033718128991000567830),(507,12618144951954359705622),(518,2596462900193125796705395704078393),(530,8302034751044501839965),(534,15302434948),(535,1687751),(536,950348591616016516),(537,124804368744580),(545,13691822212),(546,1080994217999302828),(555,1860043827285901350),(566,15200639565083328266260),(572,15053020595190753755202),(574,923326993851793540),(577,932334193106534532),(580,986377388634980484),(582,129202415255684),(586,17614096554156082120528953502209196036),(590,126034501605920164077404172),(596,3481959),(605,1022576860013884418950655770703),(608,15571091608),(616,123314603042287727034376258),(628,72845418376549429549342860),(634,596759038729728524000859619472),(636,14631461010),(643,2596435660676373745414097042931732),(649,2596462899286431431994423353262112),(655,849265253923603832262216835094),(667,130870905739043096184111142),(669,12581201906616571936788),(670,316951037030894829750788300829),(671,188025011970135),(674,871548477969045275582340005917),(691,122408425186410819356295234),(692,106390194929469434559201311),(713,93696436785893249061896214),(715,16510754985),(718,93694038664126020943290390),(726,2941269),(727,864790645935718464),(737,1135039063399170220),(758,70124818773590697047261344),(787,1639371844329504812),(788,269902968788186869195566759980),(795,104465887043734),(796,1900727),(804,314470320990737138911151489058),(805,13503584177088541343790),(806,9408979023553701331151),(810,131957436039342),(811,139654017433774),(840,1945622117018779698),(848,7785350250207089180806),(870,1031423831812767891),(887,140203706269886),(888,16913301573),(895,14351864145614343290884),(896,1878064822462644244),(897,14499438098204019703812),(898,14647012050793696116740),(899,10957645233750387605542),(900,14352044302795457003554),(901,14942159955973048942596),(902,15089733908562725355524),(903,5903665252851260727429),(904,15348267565816536760352),(906,28413003779744716084813846),(907,2576106206630961587893010451324966),(908,3547445),(910,14352044320389790793794),(911,3252489),(913,3350799),(914,14499618272979467206722),(920,10367646665915360542752),(922,3514649),(923,3547417),(926,3318043),(927,3350811),(928,2629917),(929,1283589671649574932),(930,3547421),(931,3383583),(932,250092300902420468911854297110),(933,3547423),(936,3252517),(939,3252519),(943,3449129),(944,106115020210338),(945,2292152472179210990136295862616072),(946,3547433),(947,14794766178158820032578),(948,14610298719827390726178),(949,14942340130748496445506),(950,14905446625006743552034),(951,15089914065743839068194),(953,2531609),(956,2150098843603384418178676142686212),(957,2548009),(961,3547447),(963,80273342496803),(969,3547457),(970,54710092132703402162421800),(973,3023177),(974,3481929),(975,74356022280282247196229696),(977,1878068122608222258),(978,1026900988382969956),(979,14610298737421724516418),(980,864771401797632064),(981,138548264091780),(982,1143994578694602878),(983,1080944183911415920),(984,80273342496854),(987,102767107193252801845559316),(988,6863004042621361627236),(990,3514709),(992,1108016912255041711),(994,1148557005482770607),(1003,819735405523927094),(1008,3514721),(1009,684627416702812184),(1012,631423777607526361175199858847),(1013,3481957),(1016,169328482099225),(1018,3449191),(1019,9371635123209427206198),(1023,711616023815725079),(1025,14462814868921438027822),(1027,1008886589873487968),(1030,869299193432563872),(1031,2941225),(1032,810728206269186100),(1035,11437553313092724842521),(1036,657604719426961424),(1037,4685909891719534911517),(1038,869295345209041056),(1039,684626315781480472),(1040,4280099537047330783254),(1041,59156893081821415007425470384019152916),(1042,7084373967159050666048),(1043,3137877),(1044,11474167581911739138080),(1051,1387138925356941337),(1055,26296534901074886576570399),(1061,126034354072493372568150057),(1077,2150098842092411620113824656441348),(1094,3434472669205577001092828310400240412090597382),(1110,711649014467035166),(1127,8412530547011919970441),(1136,93694961046367352297766943),(1147,12654745688531666354198),(1159,9335178533160573698252),(1170,8855301951524280041616),(1180,77077654900915705845399702),(1190,32519705015408352836630375904680141983094006906914),(1192,631425893670432554441829171358),(1194,1080962875139153972),(1196,139653278580805),(1198,1144014365272825887),(1200,824258248953725061),(1202,63777589254200074196631684),(1230,96718788228417969417609245),(1231,188022998679639),(1232,1540284404780949583),(1233,100615380787239),(1234,1107989974220185750),(1235,3416421),(1236,3023205),(1237,1906764406486890619787100750528520),(1238,11363716797751741530137),(1239,1387139475112869913),(1240,864790645934915612),(1241,3383639),(1242,2810185),(1243,3383607),(1244,1785005566613209172068741805162504),(1245,26598655675514100539138070),(1246,231981141728482844655400983932343267865469223761395716),(1247,84628017358724685541613588),(1248,14093884496544566616126),(1249,631424986680919938290595250334),(1250,544759509646406076895413289100),(1251,2810137),(1252,1265563178243907606),(1253,11437535302542707580950),(1254,9371765743541136334889),(1255,1540300898059345990),(1256,93694961032856553415680031),(1257,140204713017564),(1258,1531287651155107860),(1259,1391676062706466836),(1260,3383679),(1261,1080943079768596521),(1263,1540278906014588959),(1264,316951036698848919079554048031),(1265,4722938487854835621919),(1266,1062970470419120180),(1267,1067452075250319412),(1268,139104798736604),(1269,1531279404817424409),(1270,1134995623226376222),(1271,8302007698110253547656),(1272,1144053405720756288),(1273,1612349146718314566),(1274,13245338775502132592702),(1275,2810197),(1276,2629941),(1277,869283249036984350),(1278,65287639638491247896166430),(1279,2892119),(1280,3137889),(1281,115759370031484459931009056),(1282,1544798449768628244),(1283,855784546461016217),(1284,8301899612818707578910),(1285,2941271),(1286,2548021),(1287,1148518521434792086),(1288,1148518522240098454),(1289,3416405),(1290,2892117),(1291,287230502265566441724415565844),(1292,1049444273005002792),(1293,9335137996365948010692),(1294,103668968123693699798007840),(1295,316941969976585270539126882336),(1296,2892097),(1297,97021019827457707723063328),(1298,2596388618048038926263045560074272),(1299,13171443691373076185096),(1300,792320315454780923692997541919),(1302,35062058795057287434330132),(1303,3481969),(1304,70729281728435107755532450),(1305,2089192),(1306,67101249760377172994998414),(1307,12581251468754810495046),(1308,38690312209621296595058726),(1309,3023207),(1310,15571026103),(1311,1032473428562000833660299190325),(1312,2150158270771006118241827568320546),(1313,9076622340864785694855),(1314,1769655),(1315,1148524019664019609),(1316,6752319063033396625460),(1317,855784545856962695),(1318,911162558709727164256689332241),(1319,3416373),(1320,10367592617771425742868),(1321,2793781),(1322,103065206019002957306298388),(1323,287228687991249170362485997588),(1324,26598877081480082248466452),(1325,103065206253218178899132484),(1326,287233524912201908171026235412),(1327,103065648925529754084966432),(1328,855784546259771542),(1329,9408893424920318804130),(1330,3137857),(1331,17114661080),(1332,26598877040946585889177620),(1333,7674552683927042113669),(1334,725163659089330240),(1335,725165861937872960),(1336,725165861937872926),(1337,127554691555464),(1338,3383655),(1339,2941285),(1340,14093889002891899527230),(1341,9335137999664684245200),(1342,106393626163482031922216992),(1343,1148518522240155798),(1344,2089176),(1345,9408852906269245431961),(1346,972865490711134341),(1347,1085473625820438688),(1348,689133764974657566),(1349,196819360079910),(1350,316951035850159076251772698656),(1351,53198639728292136364343429),(1352,93696436785893249061896230),(1353,7969754636151019479173),(1354,2109531549725297279084583350173704),(1355,5829855727766254919704),(1356,3449175),(1357,3137879),(1358,1724930340235698246),(1359,3449161),(1360,38689795646745686802219040),(1361,2596405950115430896287499598168072),(1362,2596405950115504683263794436374536),(1363,1148557009711120606),(1364,684626310949175305),(1365,2596405950115430896287499463950344),(1366,1139539360733315234),(1367,1860038329056813126),(1368,129662016957052695440130080),(1369,11363716797751875772452),(1370,100617461989524),(1371,12618144956902229598278),(1372,2793801),(1373,12581147881015041638468),(1374,9335097462319832735908),(1375,11437260579666835972134),(1376,11437274089915827929119),(1377,1139539360263454877),(1378,8707908163813707784361),(1379,6235715653377287422097),(1380,609137228241178122638452768916),(1381,3514711),(1382,2810167),(1383,732891939054749636707565772838),(1384,8633900483645847994530),(1385,11437553318590417379366),(1386,2015337),(1387,1531277205525930013),(1388,76169411045732989051043988),(1389,13023977812529535975456),(1390,2596388618048186536244432255516704),(1391,125357211033664),(1392,103065648925530853865095200),(1393,70730462351580472668340383),(1394,2596435651003860239722608381427744),(1395,2596435651003860239722608381394964),(1396,106390195001530327400448025),(1397,316951037030912844700194488352),(1398,287231408812213066226511093780),(1399,631423777607526366123404918946),(1400,12654718666383810674710),(1401,3514697),(1402,130869466852459754039705608),(1403,8633945517992048844957),(1404,871548477452536443167740002321),(1405,1531287651759128664),(1406,98966515687445),(1407,38387674854289324141756436),(1408,102767992528881949518528532),(1409,1085498367919587409),(1410,125356405727284),(1411,125356539945014),(1412,15975159621799385645094),(1413,99136086609457797749088264),(1414,12101573072442370629657),(1415,1540300897387798553),(1416,1044961022798503973),(1417,1477242807164608579),(1418,11437427216151650689062),(1419,99135754527522178591957017),(1420,1053948427824906402),(1421,93694961046367352297668639),(1422,3023201),(1423,21269940112270350741253668589885849632),(1424,12101573074642602164294),(1425,84629862177247794328444948),(1426,2596435660676226135426110861844500),(1427,2924873),(1428,2924841),(1429,188022797295638),(1430,864791196093325337),(1431,11363446580124630417433),(1432,38386641647448567889256473),(1433,1139542659267690524),(1434,2292152472179210949595652274987028),(1435,1481748054985441300),(1436,93694038668630719277031449),(1437,864776896871931929),(1438,14093889002891697963059),(1439,2793753),(1440,12544308441011490234436),(1441,3481897),(1442,2433305),(1443,26296719373020321737285652),(1444,217903743633599948705191215126),(1445,26599578080272881348296729),(1446,15975132598552018321433),(1447,287229897654938536393492840468),(1448,693273020434127532562464317447),(1449,864791195288018969),(1450,2629913),(1451,2596366326361438861457985946959892),(1452,38689205287875585652465693),(1453,1148557009711120574),(1454,6715326459403781218327),(1455,84628054252200188107194373),(1456,316951037621190640108017229841),(1457,63475173286816934754680979),(1458,97021019827456608211435552),(1459,96718788507646093647151135),(1460,1013430876934242399),(1461,12987016787981905698841),(1462,864783493203697717),(1463,138548934877277),(1464,4685981949864469381142),(1465,12952715316),(1466,8633945520740827914385),(1467,72845455238512379174199438),(1468,7084261340878643585047),(1469,316941969902780275445450670109),(1470,316951037621190640108017164296),(1471,12101681162682926497862),(1472,103670111835338168452448336),(1473,720660063086346249),(1474,96718788228417968478093329),(1475,1148524020133937318),(1476,35062095702056783491514388),(1477,16107044935),(1478,2924887),(1479,135255702257815),(1480,11474397262193998839828),(1481,2596309380212937400788363063328790),(1482,26296719413553269682970649),(1484,115457138711704184554004511),(1485,1531279405153484820),(1486,1878056576125435972),(1487,314463369556566862705524523039),(1488,2292130179586285531538783794831380),(1489,89464347826477860678582297),(1490,89464679867871187450511385),(1491,106115087376438),(1492,12654934857309208739848),(1493,1878064822194044948),(1494,124524082295756912652320816),(1495,1612356293946572870),(1496,945894393560854487196217425982),(1497,1139516820811071540),(1498,2150098843603310617694332275277828),(1499,89620802109591),(1500,1148557009710989502),(1501,70729281746451704482889873),(1502,819740897712480277),(1503,1013431975908999261),(1504,12544812896396557942804),(1505,62870636662092569238446216),(1506,14093889002893577429086),(1507,1139539361538621602),(1508,119988322814686348131360772),(1509,86871620378757),(1510,85772108734599),(1511,72544367589844176610787472),(1512,12581147881015041622024),(1513,522468140148506644),(1514,130870057112246264401264648),(1515,186923755438100),(1516,2810153),(1517,35062317171089653530542100),(1518,16510623897),(1519,1053948427355046045),(1520,9408965512753745215647),(1521,107901352276055761768742960),(1522,104465887043719),(1523,1616840650576674838),(1524,33249297358534234553499670),(1525,105565264257088),(1526,7969808689242353901701),(1527,7010483411371250794591),(1528,8191178623676855869590),(1529,35062686087946832332357640),(1530,1085473625820487840),(1531,99136086640982995006332945),(1532,124806717800596),(1533,106113073053720),(1534,8744770121815262077088),(1535,99135754527527676150095889),(1536,70729281714923758312226973),(1537,72846414577303248115597469),(1538,869295345141809302),(1539,9076667379610442653856),(1540,680107321582084116),(1541,67102393539577835217404049),(1542,15100993689),(1543,31435318328784587556438038),(1544,76773504727882514685018134),(1545,8855256897381701705751),(1546,188022797303895),(1547,1031423832416747653),(1548,1107986125795221654),(1549,2596462899286320620911296640319520),(1550,38387564160299237917458464),(1551,108203546837467972638269481),(1552,13208364209916432801833),(1553,1612349146718314534),(1554,99517749108884),(1555,100066162565253),(1556,77077654900917355112841366),(1557,38387564160299237917401120),(1558,38387564128774039586209823),(1560,5152341176556097516216211867877524),(1561,8855121781692070961176),(1562,1148524020133961878),(1563,588029200263460049066968797029898167648288),(1564,9408979016952738914466),(1565,96718788444595699400908832),(1566,13577380161132121882672),(1567,10920940896786848227363),(1568,3023129),(1569,123314344747336098625716290),(1570,102762974748769977029107732),(1571,38690312137562053356797984),(1572,11437260579666835718163),(1573,11437260579666835742739),(1574,12544308441011691651140),(1575,7084274891259944075280),(1576,869299739899117598),(1577,1589834446310932500),(1578,316947712484917913868308840468),(1579,15827774837987251617800),(1580,115457138711697588155244575),(1581,981897982156210240),(1582,7261974186584418511328205823664160),(1583,1607848844820414532),(1584,93693817303195486557224967),(1585,1144034165945630846),(1586,13208440776058102104134),(1587,13208440776058102128710),(1588,84628054252205136379322390),(1589,1531287651155116099),(1590,1747458235386396716),(1591,33853944744784538091667500),(1592,33853944744784538091667505),(1593,1639371844329504817),(1594,9408979023552425943199),(1595,1612345845901320230),(1596,10920940896786378416136),(1597,1612345847780139015),(1598,1612345847981678639),(1599,11437274090465718059055),(1600,138551418593308),(1601,12953493532),(1602,287233524912066782588207128584),(1603,13134604257418583777348),(1604,564565946586915683115679817876),(1605,1720445434923409502),(1606,881448370657337264750505599044),(1607,139100368142371),(1608,139104999932013),(1609,99135754527527676284313625),(1610,732891937394475107831146151941),(1611,8634103167071704154212),(1612,12953493678),(1613,13134604256868827963460),(1614,14093889002892771704891),(1615,93693817303195486355972121),(1616,139100368322588),(1617,119860593524822),(1618,21269757464108379263739997547835686920),(1619,16510615704),(1620,34894779011849069705544278768967055766617581781026),(1621,97019543903250137147932680),(1622,13023977846617617973310),(1624,194070312632407),(1625,108504929485408270180204552),(1626,10367538592169895428104),(1627,2353017036079651082970289781637128),(1628,89464347826481708969263112),(1629,1612344197237891113),(1630,881448370657337264747552546852),(1631,15385107033861393260612),(1632,2941239),(1633,30527959741671524922630152),(1634,15975456864322661515296),(1635,10323015084445004031541615748448403903445867896840),(1636,8892384591956164354210),(1637,135255702618238),(1638,108505778076172456452046886),(1639,21269615559049534883906320337264082952),(1640,125731864331660682236395552),(1641,126034796825896133218549828),(1642,68915892976486918512214032),(1643,9335137996365948010660),(1644,1868003),(1645,21269757464108379263771526593719304200),(1646,1135039056150536257),(1647,1135039060378656865),(1649,11437661403332273954854),(1650,9334872255941527183414),(1651,2596462902913688519698325548236832),(1652,72845455265533977341075596),(1653,9408965512754818834591),(1654,15033884824),(1655,28317776252625949069271216343440862218175268405252),(1657,62870636594536925292011662),(1658,7674638256168252850309),(1659,9076653868811560542377),(1660,10773389459995748507652),(1661,14631461015),(1662,17114603673),(1663,1860035030454681622),(1664,12617996333166656675871),(1665,8412530547011919970436),(1666,104465885880343),(1667,316941969976567255590391513110),(1668,77078245480486928217784494),(1669,13134604260167631282212),(1670,1148557009173856439),(1671,314467298565444568807664492566),(1672,9224480046622554079378),(1673,1860109247556804678),(1674,1013397887357468820),(1675,1139548160853319900),(1676,54407860691310544421986436),(1677,77078356106882334879662240),(1678,76473450475217251263070368),(1679,12544308439912180023316),(1680,316941969976585270539126571030),(1681,38690312209622946332467262),(1682,38689205319407381657608224),(1683,631425893670518145924963221666),(1684,7969714099905478402181),(1685,227055661465687),(1686,1139516819871432732),(1687,911162558709718157058575302673),(1688,1139516819871531048),(1689,1769651),(1690,227055929843750),(1691,21269940112270350741253668588879085585),(1692,1661888742619136038),(1693,187473242865751),(1694,21269940117222110898395189689482346528),(1695,972864940955279495),(1696,1612350795985731663),(1697,14093889002892973293630),(1698,115457138711699237422768159),(1699,106390194929469984315015185),(1700,871548476862200096563560718367),(1701,131957436039335),(1702,1396149973103861795),(1703,824256600089026713),(1704,38689205292383034577264671),(1705,186923755470936),(1706,8302034753247350349977),(1707,9335097462319832400004),(1708,1085498367919128657),(1709,95668787273879),(1710,8633945510295266107537),(1711,12617996333166656675865),(1712,33853944744784538091667493),(1713,1544795152307732550),(1714,272378244330078866032745299990),(1715,139104396026076),(1716,38689205319405182567186464),(1717,77077655076564336978944157),(1718,1544791853369966630),(1719,140204712902846),(1720,35062686146509021993271316),(1721,55531243077652),(1722,15200585539481797967880),(1723,12617969311017995788313),(1724,287234733948715503540240941076),(1725,2353017032151343208555088609222676),(1726,76775091584784699388862617),(1728,35062095787632873999351828),(1729,77077212210581484134981782),(1730,16510615577),(1731,238047958835225),(1732,693275741697858329887904022548),(1735,15237582615368985927750),(1736,12987079838376353341469),(1737,316941969902780279293875576861),(1739,8892344075504718184593),(1740,8302034753247350333593),(1743,21270000971880375883730585089565392964),(1744,11363716797751741530141),(1745,8302034753247350349981),(1746,16175112408),(1747,1860056471602651206),(1750,9408979023553700946079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566788,get4 s2566788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19f205fccd30f85 0x73c20a416b8ca2 0xaee52280a882df 0x15bc1ad839f12b5) (w 0xaec356852b129e 0x2a408d88ab1296 0x7ec061814e8e27 0x1ab42fb81848e37)) (q (w 0x1ab41ad41858152 0x8fc2f447c98152 0x258c4558a75141e 0x2c4c2b6856f0f2e) (w 0x6143e4895b073e 0x1c4c295894f1296 0x2a421584290576 0x8fc50788aa830b))) (q (q (w 0xaee4b1856f01ea 0x17241cfc5411921 0x1b143528c6b0e27 0x1ed4215842712be) (w 0xd043d147c98fce 0x1b4c48686bd1093 0x257c30f8213156a 0x17242e685410186)) (q (w 0x109c3528c6b0a06 0x2adc3e180a90856 0x1ed43f387c912c6 0xaec2f447c98852) (w 0x29d455b850b0a22 0x10ac21487c91366 0x254c28b85f30152 0x2a20c2c94b030a)))) (q (q (q (w 0x6160c2894f181a 0xaee11880e506a5 0x3192326c5850c99 0x2ad2215c42b0852) (w 0x14644b847c98462 0x248e06b89be9117 0x255e2ad80870311 0xd941e580af0ef1)) (q (w 0x28c23bcc36118fe 0x6e457049dd8606 0x11ba515c54b15ae 0x28c6545844d04ca) (w 0x2c4e24d853108f1 0x35c44483bf1215 0xd7c3e54b9781a6 0x40c12389b90a1e))) (q (q (w 0x26e637a8af886bf 0xafc11cc0350471 0x1a6c57cc5d70baa 0x2222617c62b0da6) (w 0x1bd45744c65877e 0x17a4168824e95d3 0x17dc6a04c6b8bca 0xe2c1be8864995f)) (q (w 0x2a5e0ea8a9699a7 0x1c32670c68906c5 0x1f8a678c0cd01be 0x21d4004800f0026) (w 0xe6e1cd81709a83 0x357a686ca631a19 0xe4c1564d5f9366 0x362e36982c51aff))))) (q (q (q (q (w 0x363601880270515 0x69a435c86b0691 0x7042d341a78736 0x3184112439b89ba) (w 0x1da43858751021a 0x132432a47518eda 0x1a7460342e985d2 0xd9408188d28993)) (q (w 0x30fa630c75b136e 0x113417e85e9101e 0x8142f7860511c6 0x113438b4d958412) (w 0x366e10286ab11d6 0x227c06181e3029d 0xd94470850301ea 0x1fb441e87830f7a))) (q (q (w 0x173402b80670fde 0x236c21d86a5190a 0x81c10285ef1b2a 0x366c35a82090406) (w 0x145429588d711a6 0x32165658d76907b 0x1134295878110ba 0x366c47588d71522)) (q (w 0x145410382050d56 0x1e045658b2a9b2b 0x22fa4e8c9d10216 0x2f7c02b830304ea) (w 0x81457b814f05da 0x76c10188df0402 0x1bb42b1899e84eb 0x232c6cd8ad311d6)))) (q (q (q (w 0x35c42e80c304ea 0x3d428b80dd10fe 0xf24103820506ca 0x30c213ac6bd1a9a) (w 0x366e35688df0402 0x11345458a0b0a19 0x30c07a8d9a9b3b 0x2ab26cdc13f027a)) (q (w 0x237c100837304a2 0x25826d4c6ad066a 0x14846ce4dab9b1a 0x234c304857d11b6) (w 0x474026885d0526 0x36726d7c0f5040a 0x1ada6d8c57d040a 0x236c6d88db38a2a))) (q (q (w 0x1e1c05986cd11a6 0x3d43568dab1b5e 0x36ae3568db28d9b 0x1e1c6d7c0ed182d) (w 0x36c619a811d022e 0x1e343af85f9187d 0x21740de838f0832 0x238c37b82fd1b62)) (q (w 0x234a6dac6ad06b6 0xefc43f81b71a1e 0x1b3445f8db511b6 0x232c07a889f11d6) (w 0xfec16f82d907fa 0xf2435683e91832 0x1b3646f8201155a 0xe3c5abcdb316ad)))))) (q (q (q (q (q (w 0x232c0e386f705fa 0x30c1df83b310fe 0x238c6d488bf01ea 0x36c442e86ad06b6) (w 0x227a687c6cd0c6e 0x71c08f88d3185a 0x232c43f878705fa 0x343c1d983bf182e)) (q (w 0x36a445f833517ca 0x2174356835b11c6 0x1e1e36686371b62 0x8043c38c3911d5) (w 0x2d146cd478791be 0x22fc1c7806918f2 0x36a446f82011872 0x145431c85ef0d9a))) (q (q (w 0x2d1646586ad0d6e 0x235c46985731b39 0x81408d8c0d113e 0x71c5a24c2d81ea) (w 0x232c43f8c2d10ba 0x236c31b83b3077e 0x8043c38c3911d6 0x1adc28a86cd11be)) (q (w 0x1cc409c42018d5a 0x1cc615c8d8c8d9b 0x33da3c3cbe70bd1 0x11342f448df87d2) (w 0x239a5a2c209040a 0x10ec2e642018402 0x30b6104820317cf 0xa4263cc0ed12c1)))) (q (q (q (w 0x3152687c22f004e 0x36362a585730372 0x2d12031c063027d 0x1a946164d9b8bde) (w 0x36762f7860511b6 0x22fc3048c2d11b5 0x2a444e083830d0a 0x238c1d988cb07a6)) (q (w 0x1e0c4d3882f1b3a 0x366c3fd87f30952 0x2a0435d88eb0bde 0x231c4698207040a) (w 0x234a6cdc52b0402 0xe1435d86b51b2a 0x17bc6cec3b31196 0x366c42e8201118e))) (q (q (w 0x8046ce88c69b53 0xd926cecd9b10ba 0x318413d4db18206 0x81c102838700d2) (w 0x217410088c70406 0x1fe2630cda91b36 0x2a2c2268521190a 0x22fc30488db11a6)) (q (w 0x366c42e8d9d18c2 0x318610088c7040a 0x2c82642c6090981 0x113426d87f915e6) (w 0x236c471851d1516 0x235c10286090c16 0x238a6cdc8d318c2 0x236c2fb823119ae))))) (q (q (q (q (w 0x1f1c2548a8b168a 0x23ac2b6844d0a16 0x1aec34a86ab0a2a 0x8144698d9b0d6a) (w 0x273a66bcc6111ae 0x11345a287f91596 0x2bc42874d9b8bf6 0x23ac6cd88d295e3)) (q (w 0x318446b86b50d56 0x9ea630ccd7117e 0xd943bf8b4300d2 0x81c10283870206) (w 0x17bc66b88bf0406 0x366e10088c718c2 0x17bc3bf84a91689 0x20f435b4c6198c2))) (q (q (w 0x81454888eb0d56 0x22fc6308c8f040e 0x217410088c719ae 0xe0c647483d9b36) (w 0x22fc10088c7107a 0x179a100c8d319ae 0x129c221483d93ea 0x31860e2813e93eb)) (q (w 0xebc58c83e717e9 0x80610088e69633 0x53a5fac3ed150d 0x36c2647c11d00e2) (w 0x230c10382050702 0x29dc6164cd78402 0x181446d8a8b14ef 0x335a6cdc5ef040a)))) (q (q (q (w 0x230c1018837141a 0xb1c2224a0d8402 0x29d45a242c78956 0x21fc06e834d0ee2) (w 0x1aa410182070772 0x1ad42f782011186 0x235a222c8e70d5a 0x14ac44f834b04ea)) (q (w 0x1d9438c87a31596 0x1fe442e810b0f06 0x2d2c5a487fb0fe6 0x22fc2268b4506fe) (w 0x80c10382050c12 0x80446186a90412 0xee443f42058bde 0x1ef428180dd04eb))) (q (q (w 0x1aa4616843b0fda 0x142a255c2011186 0x1e8c5658d4d0db6 0x1fec3f987f90f06) (w 0x11345a2837f11d6 0x182410288bf1502 0x82410384ab11b6 0x80446186a90bde)) (q (w 0x1c641a3420591ce 0x113440d82748413 0x1aac475852b11ae 0x230c10286b50d76) (w 0x283442e88e70402 0x1fea102c445118e 0x81c2fd8b450412 0x804461837d0406))))))) (q (q (q (q (q (q (w 0x230c35482051196 0x293c1a342758402 0x236c53b8b44888b 0x230c35485ef0c12) (w 0x365435d44ab8402 0x9d445f84ab0d6a 0x232c10088c306fa 0x12ac35a4275840a)) (q (w 0x18e446344ab8d5a 0x11143ae46db84ea 0x366c47182fd187e 0x22fc1c486db0bde) (w 0x232c13a88c70956 0x1aa41018207040a 0x80628c82011186 0x1fea101c7e10ff1))) (q (q (w 0xc145e142058e32 0x9d626185bc840f 0x562222c6bf0f45 0x131432b44ab80ee) (w 0x9ea32bc67d0d06 0xd422146db80ae 0x7ec27885ba806b 0x80610088d290bb)) (q (w 0x4d40c2c18510d1 0x21a635586ec826b 0x2c4a43fc1f512ad 0x17e460f489f8c1e) (w 0x230e2f88c66917f 0xf1241fc1b7107d 0xe1c5a843c58d8a 0x232e37b8d44918f)))) (q (q (q (w 0x2082469c3811245 0x1aa45d548218a32 0x18a6307862891af 0x17b246dc8dd19a9) (w 0x14645b845ed8606 0x208e353882291c7 0x348a473c5f5196d 0x15e425d48eb8dea)) (q (w 0x248e3578aee8977 0x341a4abc6f5186d 0x14742064a0d8ada 0x29de2908d7a881b) (w 0x331a095c5f30255 0x1aac1ad4aef870a 0xaee19b82ba9627 0x20825a2c5f51841))) (q (q (w 0x181461748218d4a 0x23ae2b688ea9697 0x283225dc4cf0975 0x15b42064a0d8df2) (w 0x4ae293812a881b 0x13f2577c1d515dd 0x133402e8cf11886 0x804234846f09a6)) (q (w 0x150c2a4847896a3 0x86c35385cc9757 0x33c0624c1f8b82 0x1a455440c58402) (w 0x21264248502819f 0x9da104c32b0411 0x17d463e82d30e0e 0x1c2a383cb45048e))))) (q (q (q (q (w 0xd940108c7b015e 0x269c4db834b0b9a 0x1a9c3ae875b149e 0x17041aa80a90656) (w 0x80412385f50436 0x126432f8c729553 0x8243f785cd0b96 0x1c243fe8aa904ee)) (q (w 0x91c2fa86a70eda 0x86c19587070b82 0x1c1e1008b450c22 0x1a42384c49918dd) (w 0xacc38387090d86 0x1fbc2e685cb0cbe 0xd5405486a70412 0x17d413b8b451976))) (q (q (w 0x192a104c5c1048e 0x201430887690c46 0x2f4427e464b8402 0x1b0e28c843b0cbf) (w 0x15042808a530689 0x91c1b247078da6 0xda450481588e13 0x181434c88f3119e)) (q (w 0x1aec35b893b0c16 0x22221b4c93d0a56 0x2e5c43347fd8aba 0x2a2a1b4c0c306d2) (w 0x28c42e648058b5a 0x29d43ce87eb1413 0x14646a987b50f76 0x24ec518c6a50b82)))) (q (q (q (w 0x23cc2f785411553 0x181449f8adf0c16 0x252432385e4972f 0x31bc369844b0d8a) (w 0x17342e482170c3e 0x170449b87eb0952 0x2f0428c893a8897 0x153c1b4844b0f76)) (q (w 0x2e5c55485470a96 0x222432c8adf0d4a 0x182c47985ef077e 0x2b121b4c605127e) (w 0x1f0c5098bc10c56 0x145449d844d1aee 0x248435a86bb0d2a 0x222406983690c72))) (q (q (w 0x35da225c867077e 0x1a4226813b138e 0x22240698aa98206 0x112c13788f3077e) (w 0x146c1b486391242 0xd2137c93b10ce 0x359c2ea85d7094a 0x354c49f844b8c56)) (q (w 0x152c55b87c31426 0x14ac4a4893d089a 0x24ec34a86ab0a2a 0xda413786b50d76) (w 0x2eaa137c3bf1112 0x1aa46a9850319e2 0x3e428843698402 0x18e2562c44d0a42)))))) (q (q (q (q (q (w 0x60c2e64b978c16 0x31d20c1c6a70696 0x272409c4bd18d5e 0x308607688249393) (w 0x2f4a616c6090519 0x2c542f34c2f8206 0x30de22685e4962b 0x40c09d4c3f8b82)) (q (w 0x319e4c18c969887 0x492639c5530ab2 0x2a9c32782c51b16 0x1b4c3168c670b02) (w 0x23744c1864d18e6 0xf412741258d8a 0x2c00180f298e7 0x1c943ea857e98eb))) (q (q (w 0x1f5622685108aff 0x31f65458cc106c9 0x6b40d781db02e1 0x41c1998364835f) (w 0x1bfc39380e0992f 0x3b469440e18402 0x15cc2b789728e4f 0x22bc2b688bc996f)) (q (w 0x42c1fb4cb7996e 0x9440a2837087ef 0x73443e4cbb87d2 0x70441c4cc79076) (w 0x2062663ccc70372 0x214c00780090026 0x9d613a85b69033 0x40c083810d01c1)))) (q (q (q (w 0x335e1f98be099ab 0x199c33782b30c51 0x280e5018bc49a47 0x62417282c31afd) (w 0x4420d4c1a9146a 0x4461b183610086 0x29020b0c1610dc9 0x17342e584990c46)) (q (w 0x15d436f44998402 0xcb44d64a358d7e 0x13b42738008935b 0x243c31986d29a53) (w 0x3f40de813c9a8b 0x169c24885a29a9b 0x57e100815e9af7 0x192203fc20100fd))) (q (q (w 0x80444646498402 0x2ed61008bb4911b 0x1bfa4a6c2011299 0x80400046ff8402) (w 0x1c0e10087028003 0x1c12386c2010e19 0x80438547058402 0x1db6100876c8e17)) (q (w 0x1da23b7c2010edd 0x80414d47698402 0x32a61008ca88537 0xbd2520c2011481) (w 0x80424a42f58402 0x2f261008bc8892b 0x1de2677c20119dd 0x80443547798402))))) (q (q (q (q (w 0x33c61008cf090d7 0x652100c2010ea1 0x182451e419587ae 0x35fe30586808ea3) (w 0x132c331899f12de 0x3656176863b0b4e 0x190c3b78bab0b49 0x184437c82f90cc6)) (q (w 0x95414945a5859a 0x145435d4d9b80e2 0x105c2918d949b3b 0x293c4d987e10f16) (w 0x1b940e187710eee 0x36561eb86f90ae6 0x70c3238bab18a9 0x1dbc1c581850d0a))) (q (q (w 0x1b043728611059a 0xf5c37c85730dc6 0x36541a682af0a46 0x70c5738389011a) (w 0x15cc3718685167a 0x2c1a3b7c3d70df2 0x36a61be8d670c72 0x25c422cc459139d)) (q (w 0x25ba6d8c5150a06 0x15046d88da908b2 0x145451285a30a06 0x1e2c50987891366) (w 0x1be420b87910fc2 0x1b8c3428ae70d76 0x116660e86f9167a 0x30744c2821f0c91)))) (q (q (q (w 0x105c3c887e11af6 0x182c30485230df2 0x29e4372876f08b2 0x36541a681850d82) (w 0x2b9c1c58389011a 0x1b8c3428b3d0386 0x11661eb86f90ae6 0xe2c0ca89f9068d)) (q (w 0x63c020870c832b 0x3640bb80c9031a 0x634020818e8193 0x33c406cc1630083) (w 0x1cfc06480cd02ef 0x169c6bd84b508f2 0x1e243a386110b46 0x232064c7910fc2))) (q (q (w 0x1d64127418f8712 0x1dbe0578c7b0e16 0x5de23c873f02ed 0x1ca40b181130319) (w 0x61438287030e72 0x1ca622885e88227 0x169c6bd84b502ed 0x1f2c4d9874b0fb2)) (q (w 0x5de06680dd0c22 0x2eaa39cc99f12dd 0x1f642d185a7096a 0x184467881130e8e) (w 0x37c06680dd030a 0x10dc24e87da8227 0xacc1588d7b09a6 0x1cfc14d87671756)))))))) (q (q (q (q (q (q (q (w 0x132c6bf429b8e76 0x1043a387d90b4e 0x44c323829b02c6 0xbb4308863b133e) (w 0x5dc06680dd059a 0x1062b986e5030a 0x1ce2089c63910c9 0x1b040c281770082)) (q (w 0x70c3728a790dc6 0x1061eb86f90ae6 0x1d2c39e80d90e15 0x169417c87e50eda) (w 0x37406680df0082 0x1b0453c86110386 0x1b9416681850dc6 0x10637c857307ae))) (q (q (w 0x105a06cc60b1715 0xdf40c780c90082 0x70c0ca8ae5030a 0x1a1453c86e5167a) (w 0x1be42b986e30d82 0x106291845907ae 0x1e2c0648a130269 0x148c0208343082a)) (q (w 0x29e437186c108b2 0x15cc1eb86e50386 0x35c57340418df2 0x35c43240c98716) (w 0x25a410d88f882c7 0x24c4305829482ef 0x169c42284db00f2 0x15cc37c85230736)))) (q (q (q (w 0x2b0a0cac2ed0386 0x24cc443868105c6 0x1e430582930a96 0xe6c26d88451262) (w 0x169c265892f0ae6 0x148c10585730b46 0x20c43f08cd3032a 0x63c1be841705da)) (q (w 0x1044198793082a 0x65637c81c307ae 0x172214dc23f0515 0x17042b4843b18e2) (w 0x133426d89850d4e 0x15cc29185a71af6 0x20c43f0882b134e 0x17bc1c58185082e))) (q (q (w 0x10540c786090c16 0xf5c02088330f26 0x65431c86f90386 0x65626e88568083) (w 0xac62818cf108f1 0x1b241bb82510559 0x1d4a166c6930d3a 0x116611283438e16)) (q (w 0x12760f7807902ad 0x24cc2b4cb97132d 0x1ad435589348b4b 0x1d5c12747398c72) (w 0x1aac553424f8ed2 0x1cf649a89330e77 0x19ba39fc5790dc9 0x28fc3f9474789b6))))) (q (q (q (q (w 0x28fe2e08c3f0876 0x2722572c5c11ae1 0x31c60698c1d8206 0x334e4bf86fb1331) (w 0x334c37b86f912f5 0x24007880699a7 0x11e26b8c9790026 0x1142588d7b8e1a)) (q (w 0x167c010843f015e 0x140427e850b0a1e 0x20c45098a990fc2 0x15b4352882b105a) (w 0x106c1e582f48043 0x11242344045882a 0xa414644b1899a 0x1a743694a998526))) (q (q (w 0x207e40f88769aff 0x1722598c1b31661 0x146c2874a27944e 0xd2400f84589b2b) (w 0x1c0c0874459868e 0x6f407e89c8821f 0xa7415283c29b53 0x36d605780e09b63)) (q (w 0x36de2b585650f4d 0xdd4568c25115a1 0x24e26dcc6ad06e2 0x3682568c37115a2) (w 0x10dc6bd4da18d52 0xe0408183629b77 0x3f42874dbd8656 0xfac4ca88b70afa)))) (q (q (q (w 0x26cc6de892f07da 0xf243df87b50f06 0x175401a85d69b7f 0xd630d86170902) (w 0x21d26e0c5dd1305 0x42c1364dc381d6 0x332c1f985909b8b 0x371e2458487132a)) (q (w 0x37260ab80b302b1 0x2f4a3bdc77b04f9 0x91c55f4dcb8a82 0x26543558dc69b9b) (w 0x14ac6b8896d11d6 0xf2424584870902 0x2ce61238b389b8f 0x4ea6e7c6050069))) (q (q (w 0xcf43514dd181ae 0x374e39b813a867b 0x17e42f5880f1749 0x1a3c61b4dd58c7a) (w 0x1c6453a83491baf 0x14046ecc7bf0f6a 0x1504354851901ba 0x376e30e86170da6)) (q (w 0x377624584810ac1 0x17e46ee804b1bb5 0x187430b86d30c7a 0xecc48c8ca3112e) (w 0x121c24089910772 0x373c4c689010916 0x1aac3754dcf9306 0x373c6efc9951bbb)))))) (q (q (q (q (q (w 0x373e20e86190c3a 0x107430c861d1bb9 0x1d745278ab29bc3 0x356c1ba4de38436) (w 0x12046514d5b86e6 0x267a6f2c48b090e 0x37a65458de79416 0x32626f5c43b1461)) (q (w 0x3d44104c99854e 0x19c5ea4ded8436 0xc7c54588190ff6 0x121c24082ed131a) (w 0x24046e785f50916 0xee42b0431f9bca 0xc7c32c860c97ab 0x37b41b8823f0d6a))) (q (q (w 0x37942e2841d0d5a 0x240464c89190436 0x378c13b431f9b9e 0xc7c497824706fe) (w 0x326448c86a70436 0x24046e785f505da 0xa246048156863f 0x158406e83a10a56)) (q (w 0x1504210848b0902 0x246430e86170da6 0x25b41dc88971932 0x2464354831f1322) (w 0x2ae4238441d9932 0x1aa44b6844d13aa 0x145426f80650a82 0x30262fb889701a2)))) (q (q (q (w 0x1aa461f82050691 0x25b463383810656 0x1aec3568609125e 0x3442fb8c090d6e) (w 0x246444b841d1a82 0x26443698c990772 0xc6440c86170c3a 0x18f4240848b090e)) (q (w 0xc6c4c68de1132a 0x11342344205863e 0x107628b896c863f 0x206630b861d0da5) (w 0x1752604c5411322 0x53a11cc5d70472 0x4540a94dcf81d2 0x1440d74de181ca))) (q (q (w 0x232028c00b00a6 0x10ec6e040538096 0x14320d7c617086a 0x26426e0c56d0a3e) (w 0x1e9a6f2c897077e 0x1c1407085470a9e 0x260c3dc85d69bdb 0x186c30b82ab054e)) (q (w 0x276459e83608f73 0x370e6e188969bdf 0x29026f8c11b06e1 0x2e3c1bb4df3879e) (w 0xc7427a4b8f866a 0x25b420684f5931a 0x120430c85950df2 0x8144a18617090e))))) (q (q (q (q (w 0x1ee2206ca33132a 0xe2c49789190256 0x14ac43a896d070a 0x8144a1840d12f2) (w 0x10363568b8e8257 0x10ec4c68b0308d1 0x1a343dc89c10be6 0x20c46de83631232)) (q (w 0x1f1c56587830f3a 0xf4c0818d770f96 0x25b42268639125e 0x185c30c852b10ea) (w 0x28cc4ca82051286 0x23ac27a4b8f8256 0x121c240861912da 0xf4c27ac9790c2e))) (q (q (w 0x2b9a6fac2051286 0xdc41bb83c90652 0x35c35489c901ea 0x25b4206856d1232) (w 0x250c4bc86f903aa 0x37d449786ad040a 0x28cc4ca812b171e 0xf5c6f888b68257)) (q (w 0x4ac43a84f50792 0x8144a18df5125e 0x4ae5c78a33132a 0x1aea27ac9f90825) (w 0x46c203412b8256 0x2e3e28d896c93f3 0x2ed2095cd9d0255 0x32926cec32d065e)))) (q (q (q (w 0x307a6fac1d500d2 0x37ac4b64c1f8876 0x17ec60480351306 0x164201ac12b1202) (w 0x1bac245848707fe 0x186430e86ab0dd2 0x91c6f4896c8257 0x260c2ca812b125e)) (q (w 0x98419180350c0a 0x158c15382050542 0x186430e86ab0dd2 0x370e0e78dc28257) (w 0x53c53580e30919 0x7540e78875112e 0x6840d1842f00aa 0x250c0d881c3116e))) (q (q (w 0x1aac37486eb0512 0x81419386190c3a 0x182c27982a1054e 0x4ac48085950902) (w 0x28920d0c487006a 0x1bec26d81a10a46 0x1ba44c683c90ac6 0x2404355860b0dd6)) (q (w 0xbb430c861d0256 0x4ae01a82051286 0x6860718115158d 0xa2635783ff17c1) (w 0x162449783d1116d 0xf2437586ef0d5e 0xd82193c6190c3a 0x1e0c53a842f98ee))))))) (q (q (q (q (q (q (w 0x2c8432e8c3e891b 0x12a4535c5c90ddf 0x1f0c3e389a70f3a 0x1a9428c850b1bef) (w 0x26342e0844d0876 0x17bc304860b1306 0x2e365c68c1e9bf3 0x103428c89190a16)) (q (w 0x260c6fdc96d089a 0x37e448083230c0a 0x1ba42b185890806 0x25e44b686ab0dd6) (w 0x186430e82a10256 0x17bc10282ab054e 0x2efc518412b806a 0x15f445b843b03d6))) (q (q (w 0x55a5dfcdfb0ac6 0x1e0c29581fb19c6 0x15c03487fb10ea 0x91c1e98cc31516) (w 0xbb40298bbf125e 0x4ac4ca85ef1286 0x260c33c83211202 0xa84191844d0c0a)) (q (w 0xc8601a82a7040a 0x19e612383830e2d 0xcd448c8b8d139d 0x24bc01a85ef06ee) (w 0x2654226851d0cf2 0x1c5e10289430256 0x46c43a81d518d1 0x1e4c39b8a29116e)))) (q (q (q (w 0x1c5c07a850d0f96 0x24bc2b686f905da 0x2654226851d0cf2 0x143610289430256) (w 0x63c38bc40d1231 0x1ab430289830a1a 0x25e428e8679125e 0xa84191844d0642)) (q (w 0x26544808035054e 0x25b410289430256 0x1a9428c8afa8643 0x264440c85410a1b) (w 0x17bc61b87f31426 0x18f430489830b82 0xd4190860b131a 0xd64b6812b132a))) (q (q (w 0x4ae027828304b9 0x185c14282810bad 0x13e2141c0350c36 0xcd455a86a3016e) (w 0xa9c30e825f0d5a 0xd4140861b0916 0x22dc2b18050816f 0x225c0788d8d18aa)) (q (w 0x28cc1df8995080a 0x81424582ab054e 0x2dc12a80030016 0xa143dc86a50186) (w 0x3792028c991006a 0x370a028c0510a96 0x1aac4ca42ab83aa 0x14437c83218d6a))))) (q (q (q (q (w 0x8144a182ab083a 0x303a028c035050a 0x14ac43a81030be6 0x8fc35d896d0a2a) (w 0x28cc4ca83d30f72 0x2dc12a892f050a 0x2de1028943006a 0x14605b805112f1)) (q (w 0x2de1a986990d69 0xd4140828500a2 0x158c35586e880a3 0x26cc4e7899f132a) (w 0x11340d784fd0f6a 0x25e44b686a91812 0x187435d85150a56 0xd414082850c32))) (q (q (w 0x31f20d7c0511232 0x260c497832b0206 0xe2c11f82830c72 0x8144a181af10ea) (w 0xd414280511232 0x2ca4567405192da 0x17bc3028983183e 0x240401a823f05da)) (q (w 0x63c15382a10646 0x6be102894300a2 0xa9c028863904b5 0x17ec5184205806a) (w 0x6be0d782048503 0x6bc48c83351a21 0x2c30d848b0c3a 0x14412d86ad04ba)))) (q (q (q (w 0x2e8a01ac035054e 0x15b44b64051871e 0xf241e98dde835f 0x1ba2102c6190c3a) (w 0x186430e86ab0b12 0x26540d88aea84b7 0x30242268ddd0846 0xe844bc896d1b8e)) (q (w 0xd433e898d0c3a 0x1aec28a86170c32 0x33fc3b887f08507 0x25b4142c44d0206) (w 0x1aec28a8c991232 0xaae14182a190ea 0x25e46e386f51bbd 0x19f44c6861d0742))) (q (q (w 0x1aec30b8619006a 0xa8615582a1080b 0x1ba42b18b810a15 0x113447589950d56) (w 0x25e44b68c0909b6 0x19f44c6861d0a56 0x145430b8619006a 0x6bc4ca42ab8d76)) (q (w 0x1ad42a086ab15ba 0x145430b861d0da6 0xaac43a81d50d76 0x26441508943040a) (w 0x10762268b94835f 0x1874369855d112e 0x81415588750c2e 0x25e44b682a11286)))))) (q (q (q (q (q (w 0xc820d7c991035e 0x250c0d782058dee 0xd433e898d0542 0x24ba0d7c6170c32) (w 0x24ba0d7c1af0c72 0x246435a83810d5a 0x29da150c1af1932 0x21d2190c43b089a)) (q (w 0xa0e14182a18542 0xf4c1c282ab10e9 0x1aac3568995125e 0x1ad41418943035e) (w 0x6bc20282a0835f 0xa0c10289428507 0x186433e898d035e 0x2c820d7c0350c2e))) (q (q (w 0x29d461b4205936a 0x280c3ec868b0507 0x18f426d85f70b4e 0x147c28742a18ada) (w 0x10163108b1e8557 0x1d6228fc9b30fa9 0x206663587b98e16 0x1582155c56d0555)) (q (w 0x280e24584810b2a 0x25e429589eb10e9 0x225c2a087bd1406 0x120429585609453) (w 0x84c1a24add8916 0x1aa46df89d495f7 0x25e42d9896d0846 0x145456e88751406)))) (q (q (q (w 0x150401a86b701ba 0x225c30e86170da6 0x280e1d989190772 0xd243bb87bd13a9) (w 0x15043538add81ba 0x185c36983b9112e 0x24bc195896d0c3a 0xecc48c8a030d5a)) (q (w 0x263431e8dda9653 0x2e360d785ef0c0a 0x25b45c68b291305 0x246450186ab132a) (w 0x280e1dc83b3112e 0x2ca6123810311c5 0x1a8c12e800b09f1 0xa9c30e8335081a))) (q (q (w 0x6bc304861b0916 0x10365018990854f 0x18744c88bd50da5 0x186e30b848b0902) (w 0x6bc3058a0380a6 0x186a5c6c98d081a 0x146451f461b8b2a 0x24644ca896d0c7a)) (q (w 0x10342f78c991502 0x6bc3048983171a 0x186e30d89790a56 0x1a9c4b680d10641) (w 0x32641dc8919112e 0x260c20685ef1322 0x186c43a81af0c12 0x2c82190c40d1406))))) (q (q (q (q (w 0x18244c1896d089a 0x2a7c0d7860b131a 0x1bec26d859f0fba 0x158c28a85ab12f2) (w 0x250c24381811502 0x6bc305898d0642 0x187430b86d30a82 0x14742b6859e881b)) (q (w 0x284c286461b89b6 0x18f42a08c3f0fe6 0x1b4c206899512da 0x260c2f786170c3a) (w 0x6bc305898d0c12 0x149c06b88d6881b 0x103620689908a1b 0x11a2501ca3b186d))) (q (q (w 0x240251fc5c9164e 0x1474150440d881a 0x24bc1238de88543 0x1ba42b1859107fe) (w 0x186430e86ab0dd6 0x260c206848b090e 0x6bc4c6896d0c0a 0x369c3ec448b8b2a)) (q (w 0x2404604859e9203 0x122c4ca856d0df2 0x132c19089430a3a 0xd430b86190cfe) (w 0x122e4c6896d089a 0x9f460f823f0e2d 0x1e843cc8765134e 0x24bc21d851908d2)))) (q (q (q (w 0x214c03382fb1986 0x122c4bc805309e2 0x250c2f7896d089a 0x260c20682610642) (w 0x19fc26581af0c0a 0xd430b898d0c32 0x68c0c380a68917 0x18745ad8aa70da6)) (q (w 0x1aac01a86170c32 0x214c45b88971322 0x6c40eb81c3039e 0xf242b18a24806b) (w 0xbf430c8b5b154e 0xc844a186fb081a 0x2644355848b09b6 0x120427980350a46))) (q (q (w 0x121c2ca848b0cb2 0x202201ac3211286 0x18f43a381a39a56 0x103417e81af0bde) (w 0xc844a1848b0df6 0xd44ca896d0ada 0x1206522892e806b 0x22dc20c8b551a99)) (q (w 0x122c17e825b064e 0x25e402983211286 0x96e2068261006a 0x157420d8a290f21) (w 0xbf430b861d0da6 0x14c19089430916 0x1034130803512f2 0x268c60d43279322))))))))) (q (q (q (q (q (q (q (q (w 0x24bc07a863d1baa 0x96c1af89ab132a 0xbf42f7896d089a 0x14c19089430916) (w 0x1a4130803512f2 0x60212dc40d035e 0x26543698a810b56 0x187412d86f71322)) (q (w 0xc844a18617090e 0xd44bc848b0cb2 0x1e2453a88be84b7 0x1adc356841b125e) (w 0xc844a1848b05fa 0x98401a897900a6 0x260c5408995081a 0x332a193c983064e))) (q (q (w 0x250c37b89950d56 0x6021afc48b0642 0x122c32c84870c3a 0x37541238480890f) (w 0xc844a182fd089a 0x98401a897900a6 0x122c2438995081a 0x12064b6825b0ac6)) (q (w 0x35c30cccab0835 0x2ca449782a71232 0x265424086b112da 0xd7c1938069090e) (w 0xbf40d7825b0ac6 0x14c19089430916 0x1034130803512f2 0x18742ae86d284b7)))) (q (q (q (w 0x2f12153c9910c2e 0x1e6c6494327953a 0x71c153889686bf 0x25e4190894304b6) (w 0x21d212dcb8f006a 0xd44bc825b19fa 0x12063c98412854f 0x185e45f84878ff6)) (q (w 0x21d230ec44d064d 0xd44bc825b17ba 0x113424385ea8e2f 0x24bc4b683d3048e) (w 0x265431e87170d5a 0xbf40d785ef054e 0x14c19089430916 0x1034130803512f2))) (q (q (w 0x1bdc5408994835f 0x96c43a852b035e 0x250c245803512f2 0x1a9c1a340358642) (w 0xf4c66d41af8436 0x1ddc3de89ea84b7 0xc865328412854f 0xa4a206cbc90ed1)) (q (w 0x1722243c23f00ae 0x1b7a245c5cd19f2 0x235a38bc5710c8e 0x17a2429c0d70876) (w 0x31c09d4875976a 0x11042e6489781f2 0x15e43d348b7843a 0x16a23d3c7050aea))))) (q (q (q (q (w 0x10e62698439191a 0x104a45fc3cd1939 0x404386490185fa 0x1c7c3b4491981f2) (w 0x24be2a485a88e3f 0x1db24a1c0470e19 0x108a1eac3d5079a 0x18f42f5496d87d6)) (q (w 0x260e5d789c092f3 0x26361a282151119 0x179a4c8c23f0bd5 0x18f45e289958d16) (w 0x27ae03b8dce9357 0x1c12512c56f1a01 0xb4c2f34a29821a 0x439542cf859e))) (q (q (w 0x118c2cf40018222 0x2d8a088cb5109f6 0x75c0bf42d38676 0x1cae5098ad682ff) (w 0x12f625e84b30cdd 0x14425aac58917a1 0x24643868b6388aa 0x10fc64684fc971b)) (q (w 0x1d9c3e88550887f 0x11de23b85508ecf 0x25223e8c3b318c9 0x24f449088a916aa) (w 0x2e5648c8baa971f 0x2e8e0ef81f71161 0x261a5d7c2fd04f9 0x117409d4bbf8766)))) (q (q (q (w 0x247a22ec5030a22 0x229448e891316aa 0x178c3724bc99212 0x30262c08d4097ab) (w 0x10f460dc4491af5 0x31961df889c98ab 0x350a634c3ed06e9 0xab24d1c9ab1346)) (q (w 0xddc1f183e9041a 0x35ea63ec03506ea 0x323606d85470a9e 0x20ea64ac0191929) (w 0xd1241dc1e703f6 0x1b041ed4c99842a 0x12e435f847887b7 0x261225cc6e50dc6))) (q (q (w 0xd449588dd1a3a 0xcac10a89bc9957 0x24c02a4ccb8436 0x24e1d9886280ab) (w 0x25d44c48b551165 0x1abc6344cdb9256 0x1f34224871c99c7 0x248238ec4970aa2)) (q (w 0x23323e6c8870772 0x1abc5ad8d0d07da 0xbc43b44cf9806a 0x157444942f185ee) (w 0x1ff449e42f792ea 0x11d623a84768ed3 0x24fa23bc58318c5 0xee444247fd9956)))))) (q (q (q (q (q (w 0x22600180889957 0x18cc3578a631771 0x345c36988e51262 0x9ca680c0350d8a) (w 0x2252139c62b15f6 0x315257dc9770aba 0x22c262ac437089e 0x21f26d3c92917a2)) (q (w 0x2f4445c4dbf83ce 0x369e6d3897e9b87 0x371e35783ed1771 0xdca6e7c92b127e) (w 0x22a26eac20f041a 0x9f26edc92117a2 0x1b742f54ddf80ae 0x11ba36ec2471b9a))) (q (q (w 0x17aa6f2c44f00ba 0xecc4894de9848e 0x37ee4be893d1bf3 0x1eaa6fec11d100d) (w 0x1a6c2ea4dff823a 0x380e0658c8c9c03 0xf9a624c1071891 0xd415643e7806a)) (q (w 0xf9601a83e4855b 0x2bda564c0351591 0xd45614af7806a 0xea601a83a89587) (w 0x30025efc03517bd 0xd45314c01806a 0x2b8e01a8ae294c7 0x2ab25e3c035178d)))) (q (q (q (w 0xd43f44aad806a 0x30c601a8c308fd3 0x30a261cc0351871 0xd45dd4c29806a) (w 0x24e601a89389777 0xc52004c0350011 0xd40074315806a 0x4e01a8012801f)) (q (w 0x2dd2693c0351a4d 0xd46644b75806a 0x2c6601a8b189993 0x346a68ec0351a39) (w 0xd46014d1b806a 0x248e01a89229807 0x35aa6aec0351ab9 0xd40ff4d6b806a))) (q (q (w 0x362e01a8d8a83ff 0x2772686c0351a19 0xd469449dd806a 0x6a601a81a89a53) (w 0x2b426dcc0351b71 0xd41664ad1806a 0x89e15a8226806b 0x43a166c1171bf9)) (q (w 0x1eaa087c185015e 0x381e0a98e05822a 0x27ec43781ed10b5 0x382607a87d493f7) (w 0xdc2705c0091021 0xbf43384e0d8242 0x1db61e7876c9c1f 0x108a708cb870fad))))) (q (q (q (q (w 0x4c3eb4e1385da 0x4c3d54e158012 0x7a40ef88389c2f 0xc6c4b64c4f989e) (w 0x386e1d189dc9c33 0x216c4fd83f30846 0x387642f886710f6 0x11a2058c15d0161)) (q (w 0xf9a25bc4b70966 0x386e70d8423075e 0x1d8270fc9f70fa9 0x3c7054e2184a2) (w 0x3d40a94e0b8026 0x3896038825e9c47 0x1c006820d1c21 0x1bb2006c011041e))) (q (q (w 0x46c1ff8a110d3a 0xe9c4ee46ed8d5e 0x389e4ee84229c23 0xedc1d38e2987ce) (w 0x2f1c4ee881c9c57 0x1004156481d874e 0x2640d381ac9c5b 0x58c48440998232)) (q (w 0x216c06b88a482c7 0x38be63d8c6a834f 0x1442718c085006d 0x250c288403f807e) (w 0xf440858b1b1892 0x385a2bfc57f08f2 0x104a004c009001e 0xabe1a38459055e)))) (q (q (q (w 0x250e43780d71225 0x2c6e303862b0bb9 0x385e107820b06a5 0x360a719c4011771) (w 0x132c5bf4d838802 0x21dc06b891a96ff 0x216406e88629c6b 0x35c4384e3795fa)) (q (w 0x4345b14e39922a 0x29c46df889096c7 0x36fe03c815894e3 0x30a271dc5ad187d) (w 0x2364114822f059a 0x26c45318cf68453 0x233435783350776 0x8345db8376859b))) (q (q (w 0x1fe402b8c569363 0xe941da8e2898af 0x2b0c18280a0874b 0x28604281890336) (w 0xab20cdc11d1495 0x2b0a189c3070626 0x2d5445143b59192 0xab2525c90511e2)) (q (w 0x25b21fac3fb07ea 0x16b4281496d9c22 0x2aee55d85029c23 0x43a714cbfb10cd) (w 0x30e44854e3d81be 0x38fe4a38921119a 0x2ee45ad84c70b21 0x2b465318ad09c83))))))) (q (q (q (q (q (q (w 0x386a721c55718b5 0x23a444d891d03e2 0x162c2c68c5a9c8b 0x1a742c68d088b17) (w 0x1abc1ff8a110dda 0x2ef65de886498b7 0xfb45c38dd51c41 0x251a684c3350d5e)) (q (w 0x342668488cd1872 0x6a2723c0fd1791 0x29fc46441a982ca 0x30a253fc20f041a) (w 0x37f2724c8d9077a 0x392463c83530166 0x24ca114c3350452 0xcbc0584c799bfe))) (q (q (w 0x37f610f83468163 0xa2a526c4df1499 0x360c5614dff809a 0x18c4319808a9b07) (w 0x16246c14037806e 0x3e0078e148117 0x22721f1c3e30559 0x30145e34d838a96)) (q (w 0x392604a80a29c2b 0x3832725c0d318c9 0xfd45304e0d84aa 0x393e1de8e4d955a) (w 0x53a4b6c1ed12d9 0x6a2728c0710232 0x277457141a9822a 0xf8a729c3b7074e)))) (q (q (q (w 0x1c414543e387d2 0x10f46dd425384a6 0x47c09088069b77 0x23644b08c251c9a) (w 0x3543864e4d866a 0x47c3f14e55818e 0x2ab41fa8e0d14c2 0x217c43c8961184a)) (q (w 0xefc44947e3866a 0x39663f1885a9caf 0x37c272dc0110351 0xfec5304e5d87ea) (w 0x284c2e0843e9cbf 0x161c705443f934e 0x10c71e4e0b8b06 0x29c40a74e618bd6))) (q (q (w 0x16e2731c0c301ba 0x59c1564e6589ca 0x2c6c474416787ea 0x2ea42854b1b8416) (w 0xee44334e67889a 0xcfc06b8e3710f2 0x181c3158e009cd3 0x2c6c4724e019a2e)) (q (w 0x22ec4f68e189637 0x21c24f6c595132e 0x386643c88771c02 0x39ae49083b91265) (w 0x3004181c30317bd 0x54a737c1f11cdb 0x2ad44624e7183ce 0xfd467b4e738416))))) (q (q (q (q (w 0xcd43568c250752 0x1f545058a8a99ef 0x39de30486389ceb 0x2c1423482571185) (w 0x1824265844d122a 0x157448d86390b72 0x78467b891d172e 0xefc45d4e799ce6)) (q (w 0x39344be4e7b914a 0x39ec73c89131c9b 0x47c06980149cf3 0x383450386370fc6) (w 0x30941a983f5045e 0x38da3f1c0c3066a 0x34c72c4e0d981a 0x38343f1887d181a))) (q (q (w 0x22c23f1c0c31ce6 0x39e43f189131c9a 0x158c061856d0afa 0x14ac5498a488fc7) (w 0x282c3ea4e4d83e6 0x345273cc44d13e6 0x18245194d1583e6 0x3094491899a9cfb)) (q (w 0x362a73fc335077e 0x35bc362855d07fa 0x39cc73f891f123a 0xff465b897e9cff) (w 0x33dc1d4825106e6 0x19ba740c3350d5a 0x35bc48e4e83963a 0x244c2b788a507fe)))) (q (q (q (w 0x39cc73f8e81123e 0xae45314e818ac6 0x1abe35783730516 0x3a1644e80d310f5) (w 0x30c1aa8c310fee 0x309411789231d0f 0x30c19a86ad156a 0x2292491c5630816)) (q (w 0x244c744c56f0dda 0x248c48f8e371c1a 0x39cc2b187e31d02 0x1bc42e647e38186) (w 0x1b8c4c3868b1247 0xea412883730792 0x1ab43e48e73077e 0x30c55a8213066a))) (q (q (w 0x248e49189869d03 0x1a8c67d847f072d 0x1a2c4918b9719b2 0xe5e35683350d7a) (w 0x2f9400a811f10f9 0x1b8c72c83c901a6 0x1f2460683971732 0x3a0455a822f0426)) (q (w 0x1f0c4d38acb1062 0x1b5461880f50a1e 0x102c06186ad1ce6 0x226c6c8897c872f) (w 0x21f46c888b09247 0x201c6c880149cb3 0x21ba745c11d022e 0x105a746c89101a6)))))) (q (q (q (q (q (w 0x2a5c6a488990cc6 0x39647458e8d1b22 0xdcc1e483fb0dca 0x248c5cb8aad04a2) (w 0x1f644188e81072e 0x26cc5658793134e 0x3d428787cb0f86 0x1ab455a8c31045e)) (q (w 0x102c0618e73066a 0x230a1cbc6d50fc6 0x113448a850b1416 0x2e5c48d86390c12) (w 0x266a1cbc3970fc6 0xea4128837307fa 0x198e19a83bf0d5a 0x336435180bd0861))) (q (q (w 0x30a45318be50863 0x30941178e87078a 0x1f2433186ad156a 0xf1620580c3066a) (w 0xb4402d87b918e5 0x243473c8e751cce 0x218c06380d501fa 0x22945828a810a56)) (q (w 0x39fc73e8589122a 0x247c061835504c2 0x246c26d8d068f73 0x46c45281c3172e) (w 0xf0448e492381ea 0x30c739892315a2 0x248e3dc8913123e 0x248c54bc52d1501)))) (q (q (q (w 0xe5c1e2891f0f72 0x1ee60618e730fc6 0x248e2a581cf1a49 0x1ee44428e0d1226) (w 0x39cc3f18397078a 0x38843d443978186 0x4841fa811f06e6 0x34c42d43c5866a)) (q (w 0xec44a347a990fa 0xecc3d547b9877e 0x1f8e412811d022e 0xcd46128c7d1861) (w 0x2ad411787e298e7 0x34c64188888fc7 0x1ee463987e31c52 0x1b540618e730d5a))) (q (q (w 0xfac18184229a0f 0x15b42be88a51746 0x3836726819c9747 0xe6c42183191801) (w 0x143c45289b30fb2 0xe6e0f880f50236 0xcec63e830f1801 0xe6c0a780771022)) (q (w 0x7c46478e0d1226 0x39b2187cba30d5a 0xc3c65381f783ee 0xc3e356890b0186) (w 0x244c452811b0339 0x29221cdc56d0afa 0x67429581fd0956 0x34840dc88a49023))))) (q (q (q (q (w 0xa82524c0f50236 0x2e5c70a891b0362 0x244c2a58a49123a 0x221471b839b1022) (w 0x39cc683890b061e 0xb344a4430f8186 0x219a166c1750762 0x222461480d3104a)) (q (w 0x237c3b0439b9292 0x8bc166839b0ec3 0xcd43568ab5184a 0x7c454b42cd8186) (w 0x242c48f81f71cda 0x20962b18e888737 0x2a82524ca4918d1 0x113421189150362))) (q (q (w 0x2e5c4ee86091236 0x209452483390c72 0x38dc40889130a96 0x1ab41f6839b110a) (w 0xc3c166891f1216 0xb360618e73072e 0xea2187c4970ecd 0x152c629439787f6)) (q (w 0x1a2c4a6439b9b22 0x45c63c4811897e 0x2ad41d4822f1832 0xd5407583bf1ce6) (w 0x14cc40848258d5a 0x6445cc83db0dca 0x269c4188417031a 0x1f0c56587930e96)))) (q (q (q (w 0x2f6c6ca81bd0f96 0x261c4af826b1cf6 0x9441b983c910f2 0x33dc10983a90592) (w 0x39cc3e483bf156a 0x1b5441286ad066a 0x20466ff812284d7 0x9441b9839705b2)) (q (w 0x253635683350752 0x39c1df835111d2 0x191432184989493 0xf6c372868b0d7e) (w 0x2b2c4d388311732 0x15f443b850f0f86 0x614438885b172e 0x126657288b287b7))) (q (q (w 0x1c8c506809f0121 0x109c24b84790ece 0x1b9429982d5097e 0x4dc0c681910a06) (w 0x1cdc3a58a131062 0x36543e587c31596 0x2462be81bd17b6 0xb3407a8a4904d5)) (q (w 0x10cc1ce409f904a 0x39c077840712ca 0x83412a8c73072e 0x27c31b8c1906ee) (w 0x1ab420583350daa 0x3be7398662813f 0x39e07383511299 0x9ae5318ae51311)))))))) (q (q (q (q (q (q (q (w 0x23b45db83ff1ba9 0xea2073c6ad01ce 0x39c60c8377041a 0xcd4412809f01de) (w 0x3634403409f8d5a 0x47460688ad002a 0x2ad4117811b022e 0x2e6454d8d9481df)) (q (w 0x1a8c35e84990afa 0xcd43e486ad19b2 0x48c05e8ab50426 0x109c6bd40bd81ea) (w 0x1b9400e815d097e 0x4dc0c681910a06 0x1cdc3a58a131062 0x151c3e587c31596))) (q (q (w 0x2445ed8d950a9e 0xe424c857d037a 0xf241fa83db017a 0xcd461287c901ea) (w 0x27c0778ab50426 0xe64218401d859a 0x2f941b9809184a2 0x1f2455a822f003a)) (q (w 0x1ada00ec6ad066a 0x3be35680bd8286 0x5761b7873107e9 0x94455688e30b49) (w 0x2f2c0ae8373047e 0x7405980ef01e2 0x27c356833506aa 0x27e4078401d81ea)))) (q (q (q (w 0xa8c1548e171baa 0x102c00e8011000e 0x7636a809f0d5a 0x120c1cd8c0d1ae1) (w 0x39400a848908fa 0x36ec281401581da 0x1fcc50980f901df 0x4042ba85790bd6)) (q (w 0x11345b88a390c7a 0x21e44af8b97132e 0x9546398015155a 0xddc1e4823f041a) (w 0x1b5400e86371832 0x27c3568335059a 0x1f241358372802b 0x2ad41098335184a))) (q (q (w 0x1f2435680910d5a 0x7655a822f066a 0x84c00e826b17c9 0x39cc3e48ab5184a) (w 0x1abc3d6401d866a 0x2cc19a80ed0282 0x574091409186a2 0xdcc059809101e2)) (q (w 0x261a048c6ad066a 0x2ab44cd8e751cfa 0x244128823f01ea 0x27c00a82cd003a) (w 0xc08e80f08123 0x50c54041418166 0x24400388ed01e2 0xb3400e80b30282))))) (q (q (q (q (w 0x2b62048c015013e 0x3f473a418d955a 0x64643c89871176 0x3944cd83ff1cfa) (w 0xddc12a87aa84d7 0x266c1ff81908553 0x3b401382950c12 0xab415c826b0552)) (q (w 0x8fc1a88393155a 0x30641bb820d031a 0xcd420586370d5a 0x5604f80150122) (w 0x284c5e040918f72 0x22a42be8d950f86 0x8bc3f183c510ce 0x1f2455a801d184a))) (q (q (w 0x7607a86ad066a 0xdcc04fc2510b5d 0x50409180f102ba 0xcd400e8c210166) (w 0xcd43b0401d8d5a 0x2f605e80f08283 0x7635681410039 0x4400380bd1c2d)) (q (w 0x1e7a00ec6ad003a 0xcd43568377041a 0x2f61bb820d0282 0x5404886ad003a) (w 0x2c1200ac2cd066a 0x7650985031cfa 0x140a048ca1301dd 0x1f0c6168a13160a)))) (q (q (q (w 0x3be28782bf0572 0x24544e1863b1cf1 0x3be07785631cfa 0x279448e86330f6d) (w 0x287c3e185411426 0x244c2b7899f0386 0x3f4431844d19fa 0x229448f840b01de)) (q (w 0x20143db40ef87fa 0x8fc73b815d922a 0x6462d688c2831b 0x182422689150f6e) (w 0x9ae5cb86391236 0x283c34e833901dd 0x23141bb837115a2 0x1f0a077c91f0d5a))) (q (q (w 0x3ba00ec7d5003a 0x247c00e80f5031a 0x3be166801504d6 0x24545828e3b0a05) (w 0x2e5c31c89550c12 0x74682815c831b 0x247c1f686390c12 0x54077890b031a)) (q (w 0x23a200ac519059a 0x76118894d077e 0x18f43e384a9186d 0x2e5c73b89850faa) (w 0x3be352868701ea 0x2e5c4cb8e4f1171 0x12a44178b991382 0x8fc106844d0bd2)))))) (q (q (q (q (q (w 0x3bc31b83770792 0x1a1435683350d0e 0x6365df8a1881df 0x27a135cbbf127d) (w 0x3c40038d0f0282 0x1ae40598143003a 0x1ab413586090f92 0x1ab419a80ef017a)) (q (w 0x30e44c4401d8d4a 0x27e73b898711ba 0x7628c86a5003a 0x1a9400e8e771229) (w 0x15c2374015802a 0x26fa05ec79d003b 0x351a077c503167e 0xc1c14a426b83ae))) (q (q (w 0xb366b68d768553 0xb562b781c31a41 0x13c42de436f8216 0xe662c38e64872f) (w 0xe766a984db14bd 0x11721e2ce1f1aa5 0x1e0450987351596 0x11246ba43db8efa)) (q (w 0x181c2eb44078976 0x129422144318c56 0xa5416b8aac8933 0x41c6dd44bf8522) (w 0x71c1e986cc8a67 0x1a6471945a5870a 0x2d1a2d7c353155a 0x4543eb4637889a)))) (q (q (q (w 0x1abe30589308c8b 0x1c4366c11913dd 0x1cc630586ba8e47 0x26cc1fb86cd1175) (w 0x140c3d587b500e2 0x1b3606180e501da 0x140c5b1873f1c05 0x284c565882f1aa6)) (q (w 0x230c3f987f90952 0x1d2e1e9844d0c7a 0x266c3668d3306a5 0x14ac67e85c50de2) (w 0x79c7288e068ec3 0x1e7c13888208f3f 0x8bc378899b0d9a 0x33f449987610426))) (q (q (w 0x1b362e280150a56 0xaa23b0c0151265 0x1c43d542a98c16 0x23ac4cb47b780ee) (w 0x251c1e987b70552 0xd4c1d883a9066e 0xcde075897d11d2 0x2b94733801919a9)) (q (w 0x15b419b82131042 0x25f42e286f10152 0x7c66a433782ea 0x140c2e687d50763) (w 0x1e5c50989a71366 0x170422684690f32 0x165c4cb84db0f73 0x5d419b899b0d56))))) (q (q (q (q (w 0x25f42e286f10152 0x215c5ba88ba866f 0x73c0e681b9128e 0x1aac2cb8997073a) (w 0x1ed44d9853f1336 0xcdc44d854b1aa6 0x1b343b088e912fa 0x182405b4337802a)) (q (w 0x236c45940b78462 0x73c0e681b9127e 0x1d8630483a08d9b 0x2bfc3e4ca331335) (w 0x11343b0897d0a96 0xea444d80b70186 0x1edc14a829105ae 0x261c30482310576))) (q (q (w 0x36da19bc33711d2 0x10f408387d78e0a 0x13fc3ea850b086e 0x1fcc3fc8a131596) (w 0x1eac01c844d0bd2 0x2dc2a580c301da 0xb5c4be83a91136 0xa541488761047e)) (q (w 0x182411882bb0f6e 0x1a9449988e9130e 0x5405483370d0e 0x24c40e782a08073) (w 0x2de44389291242 0x24f44bd843b0e95 0xe7219bc6a51122 0x35823a5c54b039e)))) (q (q (q (w 0x17342e484b11186 0x10fc3ce84a9189a 0x1f0c3e38a13134e 0x10ec2e0844d133e) (w 0x2dc19b856d0d4a 0x1d2c49840b78152 0xcde44389291242 0x17242b18aaf0fcd)) (q (w 0x1b4c23d861f0302 0x158c2d747e3921e 0x42c4d988b10a16 0x15046a983c50f6a) (w 0x10ec2e0844d0fc6 0x1a7470b86a512fe 0x1f8c44e482586a6 0x22b635285410a96))) (q (q (w 0x159432e84d31ac1 0x30fc23485cd0b92 0x1e743f5850b1342 0x1ed43dd89b314ea) (w 0x170422688ad1aa6 0x254246dc6a50876 0xeac1d98e170b5e 0x20922d7c3530d32)) (q (w 0x182c05b833711b6 0x1a741d983bf0152 0x1ad41a9869917ba 0x140a19bc3530d32) (w 0x24c422681918322 0x16d2412c6a5160e 0x11fc25185bd1afa 0x253648786d308f6))))))) (q (q (w 0x22e44b2c05713dd 0x1f54461846f01ea 0xfdc4e1c43b089a 0x197423443f7904a) (w 0x17042268a6a93f3 0x1fac1fb899912b2 0x1eec4d98a750f3a 0x25342a085010f6a)) (w 0x33f43988bdd0d26 0x1fbc6a50a56 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3456732573873856003056359062939966033562222596),(4,138553096519884),(6,140200685887542),(7,981897982156128310),(9,119860593524883),(10,55314591823385231970983988),(14,12101681162682926415940),(16,521333856346938778160903031958348875096130),(18,515044718053547161499015979150),(26,76473819180403598646591638),(27,42041642864809811335573355605408153733),(28,41874353401833090362719370943807545396),(31,12617969311014774185991),(32,572010483352510495),(34,8194885800189954724827150770577440),(36,128450951049373550557331463),(37,15099961385),(40,89464347867010257324916761),(41,15100870713),(42,59847953106111429574983815),(49,693273020434064477219409002513),(63,386578382959305069783817477890380000296977),(65,47193029763943741735573544944300851204),(68,918828891648401543),(69,631425892895399069774387585174),(70,11274756136),(72,69288362302273255875300342362349387782),(73,1139516818797789208),(76,4503234736435614099234905578946695),(77,557139212270719285252192338054),(79,824258248953544804),(80,2821343744180241810753128682455294829202047109),(84,1491011),(88,130868175467782954218061843),(90,15385134060406556778549),(91,2676394348729599621509377499291337457725538391),(94,15680349512982579429444),(95,103669669163025493486485572),(98,14942159953224739758086),(100,316947711304182156519794802713),(103,83572547723273),(108,128104446951495),(112,163423802254450952530827460612),(115,453140764507493388211578904702),(119,2352977417767153582150290294120468),(135,16321605477540953281576964),(136,17678402926234902913297628582791550406304416822134087404920841),(137,127553549811736),(146,77078356160951921707589732),(147,815249949449183366),(149,97318457368713),(152,316932297389274585057307394070),(154,186922882850869),(160,9076667379610643931298),(173,96718788228421268019585049),(174,68915413068365787417591828),(175,2150128559605231334346751075393563),(176,2596462900193605457090606491222064),(177,819754098428919829),(179,4503148070659668846165739286274198),(181,8892393620597305114799),(182,9408965512754752110798),(183,96718788372538105765756957),(185,1855546824057192468),(187,1026913079789002789),(191,792320314347832162433081090065),(192,1148555360040894670),(193,2109620692288900960889202582781972),(194,548888),(198,8597209658576205250600),(199,92363339276341),(200,314471832996674486674376917012),(201,1148557008301318303),(202,138548129570897),(203,232759024105051534151836311574),(205,855784545856987271),(206,1013416029299327124),(208,6235715655576511996049),(209,202866405654615),(211,810734804546076693),(212,4503239674595355770091976715829395),(215,11363649243757330972713),(251,8301904128514037399709),(255,9335065917328345809041),(256,231979223440663917566649083371293077455485437705601028),(257,2941281),(258,12654975396853888712774),(259,62870599741582824055120008),(260,7261835529137998185228618292338724),(273,10773132750418941878276),(274,10773348923201055662084),(275,10773389486384832880644),(276,631425892858600168764686409824),(282,1148518522240098457),(284,71335183677961894102401192),(285,1026915284316102788),(286,1026919682631049348),(295,262460819745340580137078677510),(297,6494042136800291659911),(299,2941257),(300,1135039057156775977),(301,21270224056089493010815649794511601672),(302,95668787273862),(303,100067236438150),(305,12148039744),(307,911162558709727164256689332265),(309,106390194929469984315285521),(310,257518127749439373908791050262),(311,1139543209762267200),(312,1135007172259405847),(313,6247608628430823124461693023199252),(314,1013430876934627488),(316,229254953140312),(320,454914145738326057),(321,1860047126223667287),(322,396364599655833625),(324,1148555359033942175),(333,792726454156722215),(336,4722938502151238508576),(339,1391667816368939033),(340,1085463728806461576),(341,314466089676631050460212944918),(342,102266259734690),(343,239480563594219354340567087726833518778985628754395142),(344,462803294968573465383741070605769349963782),(349,1031423831812808851),(350,8560320698772593418404),(355,131957302001805),(358,257521150100958464220858728473),(359,1612345847780466735),(361,63475357754257671850197139),(362,316941969902780279294546665494),(372,16108085391),(373,71937838568131166416920721),(375,68915449876284992429301785),(376,14610330271413866733609),(378,14905446628855839596585),(379,9335079443514820132892),(385,869292046204289181),(391,262472305979671133940831764508),(393,1085469776657326242),(394,869296994543485073),(395,1540282755446136863),(399,12101532535099063140420),(400,14130782456952109072432),(403,316951037953344627276448981062),(411,189337904521242011362222491312634178832440979914162263),(414,619044376919470616649068347538),(417,1319590975911280644),(418,1387139475112755220),(423,16576921686),(429,16510755045),(430,972865490711117959),(431,111527244178577625325051929),(436,56494340006370119309227483889301626886),(439,316941969902780279294546862111),(440,104465886920854),(444,2892057),(459,8892344074404938121361),(460,8892344074404334141599),(461,314471832406320128970423771156),(462,38689795646745686802366496),(463,139104999022685),(464,15571099801),(466,9408708765239559323805),(468,99517480583325),(472,215421516141055864845348560917),(474,1139510772961091638),(482,454914145805590550),(483,138550546129052),(490,14905541226988472623148),(493,770033766531294156161787543572),(497,869299743725289634),(498,869299742987010207),(499,1148524020670759074),(503,139101173628980),(504,287231409033718128991000567830),(506,860288145685758111),(507,344403642885862417205999635864892484542484),(514,174243349318581647217507659110908426584096),(515,314470925970209835031483506696),(518,2150098843603716468584700197396484),(526,3210026233591257866265),(530,8302034751044501839965),(533,1612358493171155011),(534,15302434948),(535,886458763716590463982934351910),(536,9335137994716478775460),(537,124804368744580),(540,484620579123666571062579224671858603958304),(543,15385107032211924385869),(545,13691822212),(546,15385156578404693925938),(549,1139543212447015138),(555,1860043827285901350),(556,419247151880939453644304388830119281704966),(558,56831393532351879230182473010463817748),(566,15200639565083328266260),(570,1567305453124837404),(571,76775091584778102184861822),(572,15053020595190753755202),(574,923326993851793540),(576,15975456864323064234032),(577,932334193106534532),(579,1044931881914916873),(580,986377388634980484),(581,59156568563266547544185103954687098884),(582,1072180899449252581919051669542),(586,2150158270771006118223683948429316),(588,14832672900),(590,7969754634501483577489),(596,3481959),(597,7969754636150751002757),(600,99135754568064472118321220),(603,12101532538947420938308),(604,67798375982450341819159346552366448702),(605,15237582624165078949967),(606,111225898279992692591681584),(607,76473118195119948825903240),(608,15571091608),(612,9261373516625682489504),(616,123314603042287727034376258),(628,72845418376549429549342860),(634,11400664334043095433264),(636,14631461010),(643,2596435660676373745414097042931732),(646,229252738228249),(649,2596462899286431431994423353262112),(655,227055057428502),(665,2150158273491163012866235582046214),(667,130870905739043096184111142),(669,12581201906616571936788),(670,316951037030894829750788300829),(671,188025011970135),(674,871548477969045275582340005917),(691,122408425186410819356295234),(692,138550747406448),(703,17176050736782709418442702287698944498452497215721675833139204),(709,9408843892471847182400),(713,93696436785893249061896214),(715,16510754985),(718,93694038664126020943290390),(722,2596462892636158656820420729290772),(726,2941269),(727,77078356052833091903062164),(737,1135039063399170220),(758,8560158541147924627616),(779,21270224078383294382401949328417882153),(780,2596366326361438861457985946943496),(781,106390195064589518612693079),(782,38690312250164139071832151),(787,1639371844329504812),(788,32946918338680239438708780),(795,3209985700643312181268),(796,1900727),(802,55011991546214832195797046),(804,38387490355314592152240172),(805,980486596373007170792585642030),(806,9408979023553701355727),(810,131957436039342),(811,9372031486712591286446),(815,35062686105971127252189192),(817,6752323575429855420542),(828,314466089676631053209595994153),(840,1945622117018779698),(848,7785350250207089180806),(855,1049438780077768758),(865,35062686146505723391639560),(870,8412530504126200815645),(877,89465565527763905669283876),(878,59489240672820322885270016547111739433),(886,1148539963052384409),(887,7261914760929245483984685143613510),(888,16913301573),(895,1751936540138848260),(896,1878064822462644244),(897,1769950938648330244),(898,1787965337157812228),(899,5132068671074418705631883152359444),(900,11437233557518980292630),(901,1823994134176776196),(902,1842008532686258180),(903,5903665252851260727429),(904,15348267565816536760352),(905,7221164292122016912313637610954820),(906,28413003779744716084813846),(907,14093889002893577297999),(908,3547445),(909,8301723966385389895701),(910,2150173130585465969776790174449692),(911,1193512179262144556),(913,8302007703608214364295),(914,14499618272979467206722),(915,7969808679346279424133),(916,1612345847780261895),(917,1878054376833458205),(920,16175005865),(922,3514649),(923,3547417),(924,15570288694),(925,140204713033950),(926,1071978769319706678),(927,115457138711697587484352574),(928,2629917),(929,1283589671649574932),(930,3547421),(931,111225898279995991730692144),(932,250092300902420468911854297110),(933,38689795646745686533742621),(936,125908578394281),(939,3252519),(943,3449129),(944,125909182259353),(945,2292152472179210990136295862616072),(946,3547433),(947,262472305979671133941301526556),(948,9335047902374241239068),(949,14942340130748496445506),(950,122105418783589787358388268),(951,487301631382568649151145404494895286231044),(953,2531609),(956,3456759796463270525362247087982890508338905092),(957,93997819650032720083730440),(961,3547447),(963,31435687268183406276821014),(969,3547457),(970,54710092132703402162421800),(973,3023177),(974,3481929),(975,623989789846939617041231020164),(977,1878068122608222258),(978,1026900988382969956),(979,2576128491667288936085704660795396),(980,711654513232298005),(981,138548264091780),(982,1143994578694602878),(983,1080944183911415920),(984,80273342496854),(987,1135000025098764425),(988,157908300264001924666174869038219034787868),(990,3514709),(992,1108016912255041711),(994,1148557005482770607),(996,16913334398),(998,1139510765578272796),(1000,139100368142364),(1002,188022394642454),(1003,2150175607069896720337864199553028),(1008,3514721),(1009,190836766552482838679099478359175518429384333549158468),(1012,77078097798411661318832287),(1013,3481957),(1016,169328482099225),(1018,3449191),(1019,9371635123209427206198),(1022,76472970526560426597548086),(1023,711616023815725079),(1025,14462814868921438027822),(1026,187473511243814),(1027,1008886589873487968),(1030,869299193432563872),(1031,2941225),(1032,435805977069390284529203339410),(1035,11437553313092724842521),(1036,59485062424631171423160680453444255748),(1037,4685909891719534911517),(1038,9334921796641772290208),(1039,1080947483116970008),(1040,55531175968790),(1041,7221300422609028972431230869250068),(1042,4868342860545125755524990699487252),(1043,3137877),(1044,11474167581911739138080),(1051,1387138925356941337),(1053,1013398437112299536),(1054,316951037510582239310199111718),(1055,26296534901074886576562205),(1060,8458606640825978209645372193021989),(1061,126034354072493372568150057),(1065,1878056575856713753),(1070,8892344075504449691793),(1076,140204511576254),(1077,419247152002633911266214393359402937663492),(1082,487301963811341286000979146616945768546308),(1087,8301958157414907936913),(1093,2064473),(1094,419247152002633911266214393359404347064326),(1099,84628054391824970695204872),(1103,15053034108739421585474),(1110,1551072581490924937505487936448014056791035855596641894468),(1115,107598678058756990325563397),(1119,14093889002892771729467),(1121,1612358493171130438),(1123,84628054247701536751951879),(1125,14093884491595690549279),(1127,8412530547011919970441),(1129,10330568524685056933913),(1131,1878049427688955924),(1133,2821384589862509415080217761802512094122926146),(1135,9076667379610442653865),(1136,93694961046367352297766943),(1137,572019280921804822),(1139,287232617000162919006211440648),(1141,572019281593294910),(1147,12654745688531666354198),(1152,96718788444595699803684905),(1159,9335178533160573698252),(1164,15089828501747556081668),(1169,38689205319405182567063581),(1170,8855301951524280041616),(1175,106390194929467784755257376),(1180,9408663734191759048854),(1185,1008905282778824725),(1190,5152358512554121880115829651734681),(1192,631425893670432554441829171358),(1194,1080962875139153972),(1195,71780887918211005427820056093351346208),(1196,139653278580805),(1198,1144014365272825887),(1200,824258248953725061),(1202,8302007698110253547529),(1206,76472859994753809337565343),(1212,13208440776058101874726),(1217,7748766872050630666602950733340734),(1222,51177630859696522371364061689178914822),(1224,1612380483202383942),(1226,1612356293946572838),(1230,96718788228417969417609245),(1231,188022998679639),(1232,1540284404780949583),(1233,7748766888976957281346654248435806),(1234,1107989974220185750),(1235,3416421),(1236,3023205),(1237,945894393597824541485775437862),(1238,11363716799401210322969),(1239,1387139475112869913),(1240,9076622340864383107224),(1241,3383639),(1242,2810185),(1243,3383607),(1244,871548175221081539510446325777),(1245,26598655675514100539138070),(1246,231981141728482844655400983932343267865469223761395716),(1247,84628017358724685541613588),(1248,14093884496544566616126),(1249,32704913009198248335586459444681725947975926734878),(1250,544759509646406076895413289100),(1251,2810137),(1252,232759326963668701521337565204),(1253,11437535302542707580950),(1254,9371765743541136334889),(1255,1540300898059345990),(1256,28412966773666577981546527),(1257,140204713017564),(1258,1531287651155107860),(1259,1391676062706466836),(1260,3383679),(1261,1080943079768596521),(1262,869296994543542434),(1263,1540278906014588959),(1264,316951036698848919079554048031),(1265,4722938487854835621919),(1266,1062970470419120180),(1267,1067452075250319412),(1268,139104798736604),(1269,6235720159176139391109),(1270,623989788998452445540180819998),(1271,8302007698110253547656),(1272,1144053405720756288),(1273,1612349146718314566),(1274,15906414724),(1275,2810197),(1276,812122822021281707511425581124),(1277,869283245211238424),(1278,65287639638491247896166430),(1279,2892119),(1280,3137889),(1281,1661888742619365463),(1282,1544798449768628244),(1283,855784546461016217),(1284,487343506729513891958556758219345277517865),(1285,2941271),(1287,1148518521434792086),(1288,1148518522240098454),(1289,3416405),(1290,2892117),(1291,287230502265566441724415565844),(1292,1049444273005002792),(1293,9335137996365948010692),(1294,103668968123693699798007840),(1295,316941969976585270539126882336),(1296,2892097),(1297,97021019827457707723063328),(1298,12618009843965538787359),(1299,2353026940507877405001653923905544),(1300,119989097627488584571437060),(1301,38689205319405180285083677),(1302,35062058795057287434330132),(1303,3481969),(1304,3837377681477325062185),(1305,2089192),(1306,14093889002892771942487),(1307,12581251468754810495046),(1309,3023207),(1310,15571026103),(1311,2353026940507877405001654595010628),(1312,262470492037476332793191841836),(1313,9076622340864785694855),(1314,1769655),(1315,1148524019664019609),(1317,9408852879870630625310),(1318,111225898279995991730429969),(1319,3416373),(1320,10367592617771425742868),(1321,2793781),(1322,103065206019002957306298388),(1323,287228687991249170362485997588),(1324,26598877081480082248466452),(1325,103065206253218178899132484),(1326,287233524912201908171026235412),(1328,855784546259771542),(1329,1148522920622260386),(1330,3137857),(1331,17114661080),(1332,26598877040946585889177620),(1334,725163659089330240),(1335,725165861937872960),(1336,725163659088871452),(1337,127554691555464),(1338,3383655),(1339,287233524395566962321737850900),(1340,14093889002891899527230),(1341,9335137999664684245200),(1342,106393626163482031922216992),(1343,140198672515126),(1344,2089176),(1345,9408852906269245431961),(1346,972865490711134341),(1347,1085473625820438688),(1348,689133764974657566),(1349,196819360079910),(1350,316951035850159076251772698656),(1351,53198639728292136364343429),(1352,93696436785893249061896230),(1353,7969754636151019479173),(1354,2109531549725297279084583350173704),(1355,17114595480),(1356,1044931881915957381),(1357,3137879),(1358,1724930340235698246),(1359,3449161),(1361,2596405950115430896287499598168072),(1362,2596405950115504683263794436374536),(1363,1148557009711120606),(1364,26599578017222485759696916),(1365,2596405950115430896287499463950344),(1366,139100369043618),(1368,129662016957052695440130080),(1369,11363716797751875772452),(1370,100617461989524),(1371,12618144956902229598278),(1372,2793801),(1373,35062686087952330025107476),(1374,9335097462319832735908),(1375,11437260579666835972134),(1376,11437274089915827929119),(1377,139099899183261),(1378,188022327025683),(1379,6235715653377287422097),(1380,74355690229871275607769236),(1381,3514711),(1382,2810167),(1383,732891939054749636707565772838),(1384,9408663730893022838934),(1385,11437553318590417379366),(1386,2015337),(1387,1531277205525930013),(1389,13023977812529535975456),(1390,35062243361577766087966749),(1391,125357211033664),(1392,103065648925530853865095200),(1393,8301904124665948029087),(1394,4280113054993105584148),(1395,2596435651003860239722608381394964),(1396,106390158108042179981344793),(1397,316951037030912844700194488352),(1398,287231408812213066226511093780),(1399,153824911779835880272710558003357758464008),(1400,232759326963668714167399137302),(1401,3514697),(1402,130869466852459754039705608),(1403,869291495978688669),(1404,8707908163813707776168),(1405,1139532208941039644),(1406,98966515687445),(1407,38387674854289324141756436),(1408,102767992528881949518528532),(1409,1085498367919587409),(1410,125356405727284),(1411,125356539945014),(1412,15975159621799385645094),(1413,99136086609457797749088264),(1414,12101573072442370629657),(1415,1540300897387798553),(1416,1044961022798503973),(1417,17114734821),(1418,886458763938104515254779568166),(1419,99135754527522178591957017),(1420,9408924951217087725728),(1421,1031432078150099056),(1422,3023201),(1423,21269940112270350741253668589885849632),(1424,12101573074642602164294),(1425,84629862177247794328444948),(1426,2596435660676226135426110861844500),(1427,2924873),(1428,4685981949312566108185),(1429,188022797295638),(1430,864791196093325337),(1431,11363446580124630417433),(1432,38386641647448567822131225),(1433,1139542659267690524),(1434,2292152472179210949595652274987028),(1435,1481748054985441300),(1436,93694038668630719478358041),(1437,864776896871931929),(1438,14093889002891697963059),(1440,12544308441011490234436),(1441,3481897),(1442,1612349146516611113),(1443,26296719373020321737285652),(1444,217903743633599948705191215126),(1445,9335137994716076212392),(1446,15975132598552018321433),(1447,287229897654938536393492840468),(1448,31060567273402878665893897481685491627932558630933),(1449,864791195288018969),(1450,1148557008301383839),(1451,4989789694795478801905753528647700),(1452,38689205287875585652465693),(1453,1148557009711120574),(1454,6715326459403781218327),(1455,84628054252200188107194373),(1456,316951037621190640108017229841),(1457,1540279456911253511),(1458,97021019827456608211435552),(1459,96718788507646093647151135),(1460,1013430876934242399),(1461,12987016787981905698841),(1462,864783493203697717),(1463,138548934877277),(1464,4685981949864469381142),(1465,12952715316),(1466,869294244757758097),(1467,72845455238512379174199438),(1468,7084261340878643585047),(1469,316941969902780275445450670109),(1470,316951037621190640108017164296),(1471,12102005439999112839238),(1472,103670111835338168452448336),(1473,720660063086346249),(1474,96718788228417968478093329),(1475,1148524020133937318),(1476,35062095702056783491514388),(1477,16107044935),(1478,1012738318540036922087944896516),(1479,76471642207855933670211614),(1480,11474397262193998839828),(1481,2596309380212937400788363063328790),(1482,2150175606465433819537749336842244),(1483,16174735529),(1485,1531279405153484820),(1486,1878056576125435972),(1487,314463369556566862705524523039),(1488,2292130179586285531538783794831380),(1490,89464679867871187450511385),(1491,106115087376438),(1492,12654934857309208739848),(1493,15053020599040051101762),(1494,124524082295756912652320816),(1495,732894659248564768110910160904),(1496,945894393560854487196217425982),(1497,1139516820811071540),(1498,262463237744544753136515039236),(1500,1148557009710989502),(1501,7121298995897762578577),(1502,819740904289386517),(1505,62870636662092569238446216),(1506,14093889002893577429086),(1507,139101174349986),(1508,6641395372868669702174),(1509,86871620378757),(1510,85772108734599),(1511,72544367589844176610787472),(1512,1148557008100057247),(1513,522468140148506644),(1514,115457138711688790317449255),(1515,186923755438100),(1516,2810153),(1517,35062317171089653530542100),(1518,16510623897),(1519,106114550349981),(1520,9408965512753745215647),(1521,107901352276055761768742960),(1523,13134604255219359170596),(1524,33249297358534234553499670),(1525,105565264257088),(1526,7969808689242353901701),(1527,7010483411371250794591),(1528,8191178623676855869590),(1529,35062686087946832332357640),(1530,9408924951217222000800),(1531,99136086640982995006332945),(1532,124806717800596),(1533,106113073053720),(1534,8744770121815262077088),(1535,99135754527527676150095889),(1537,8892199938872273272989),(1538,869295345141809302),(1539,9076667379610442653856),(1540,77077323039681759478480920),(1541,67102393539577835217404049),(1542,15100993689),(1543,31435318328784587556438038),(1544,76773504727882514685018134),(1545,8855256897381701705751),(1546,188022797303895),(1547,1031423832416747653),(1548,1107986125795221654),(1549,2150158273491089234897137515413508),(1550,232759326963668714166191071252),(1551,1603338648726970409),(1553,1612349146718314534),(1554,99517749108884),(1555,100066162565253),(1557,38387564160299237917401120),(1559,4280059004098781061140),(1560,628947895979253461895951335572),(1561,8855121781692070961176),(1562,1148524020133961878),(1563,1612349146718290007),(1564,1148557005482795170),(1565,96718788444595699400908832),(1566,13577380161132121882672),(1567,1612349146718314583),(1568,3023129),(1569,693273021577830176428195479560),(1570,102762974748769977029107732),(1571,38690312137562053356797984),(1572,11437373172956122243091),(1573,11437260579666835742739),(1574,12544308441011691651140),(1575,725166955476254736),(1576,869299739899117598),(1578,32039855025573145724076050),(1579,13245379295252918616132),(1580,115457138711697588155244575),(1581,77077876261842390464274582),(1582,7261974186584418511328205823664160),(1583,1607848844820414532),(1584,693273020434010430175254290440),(1585,1144034165945630846),(1586,1144053405720756252),(1587,1026940575633997924),(1589,886453928013438110653714071558),(1590,1747458235386396716),(1591,33853944744784538091667500),(1592,232759326963668714166191104025),(1593,76775866167871466177216660),(1594,98966516703367),(1595,1612345845901320230),(1597,1612345847780139015),(1599,11437274090465718059055),(1600,138551418593308),(1601,12953493532),(1602,125909115150488),(1603,13134604257418583777348),(1604,564565946586915683115679817876),(1605,1720445434923409502),(1606,262471398731795987425350795270),(1608,139104999932013),(1609,99135754527527676284313625),(1610,89464347826474012186419205),(1611,11437373169657520111635),(1612,11363446580124294914068),(1613,13134604256868827963460),(1614,14093889002892771704891),(1615,93693817303195486355972121),(1616,139100368322588),(1617,119860593524822),(1618,21269757464108379263739997547835686920),(1619,16510615704),(1620,4259616578594857141790073091914923799635935276),(1621,1139516820676837404),(1622,13023977846617617973310),(1623,196820165476431),(1624,194070312632407),(1625,108504929485408270180204552),(1626,10367538592169895428104),(1627,139648580722783),(1628,89464347826481708969263112),(1629,65591346981561035033682073),(1630,881448370657337264747552546852),(1631,15385107033861393260612),(1632,2941239),(1633,30527959741671524922630152),(1634,15975456864322661515296),(1635,711654512695975969),(1636,1085473625552068770),(1637,28318010464897041616727438137292993056726893772804),(1638,108505778076172456452046886),(1639,21269615559049534883906320337264082952),(1640,125731864331660682236395552),(1641,1144046261780881473),(1642,215421516141055859897210675204),(1643,9408965512753745240223),(1644,1868003),(1645,76472970373431441928667166),(1646,1135039056150536257),(1647,1135039060378656865),(1648,11437508280944943357974),(1649,1148524020133937302),(1650,9334872255941527183414),(1651,2596462902913688519698325548236832),(1652,72845455265533977341075596),(1653,9408965512754818834591),(1654,15033884824),(1655,3456759796463128548495021526298933375638061060),(1656,1842008535035191302),(1657,62870636594536925292011662),(1658,7674638256168252850309),(1660,9408979019151762096192),(1661,14631461015),(1662,17114603673),(1663,1860035030454681622),(1664,77078356084380282144030774),(1665,8412530547011919970436),(1668,1148518522441506880),(1669,13134604260167631282212),(1670,9408979019151762096290),(1672,9224480046622554079378),(1673,1860109247556804678),(1674,1013396238090027156),(1675,1139548160853319900),(1676,54407860691310544421986436),(1677,9408978994412750389408),(1678,9335137974922383736992),(1679,12544308439912180023316),(1680,316941969976585270539126571030),(1681,500916914047738640329096488782097111679042),(1682,38689205319407381657608224),(1683,77078356160951919358492834),(1684,1013429776952729733),(1685,227055661465687),(1686,1139516819871432732),(1687,911162558709718157058575302673),(1688,1139516819871531048),(1689,1769651),(1690,227055929843750),(1691,21269940112270350741253668588879085585),(1692,1661888742619136038),(1693,187473242865751),(1694,21269940117222110898395189689482346528),(1695,972864940955279495),(1696,981897982155882520),(1697,14093889002892973293630),(1698,9335178533160036696237),(1700,871548476862200096563560718367),(1701,131957436039335),(1702,693273021577870709375000322056),(1703,824256600089026713),(1704,38689205292383034577264671),(1705,186923755470936),(1706,8302034753247350349977),(1707,9335097462319832400004),(1708,1085498367919128657),(1709,9076653868811560534184),(1710,869283799195951249),(1711,15237433991633413005337),(1712,33853944744784538091667493),(1713,1544795152307732550),(1714,272378244330078866032745299990),(1715,139104396026076),(1716,38689205319405182567186464),(1717,9408839382822892593309),(1718,1544791853369966630),(1719,140204712902846),(1720,1008926177124515936),(1721,55531243077652),(1723,12617969311017995788313),(1724,287234733948715503540240941076),(1725,262470492037476332790507159556),(1727,139104060407987),(1728,35062095787632873999351828),(1729,1144000075715584093),(1730,16510615577),(1731,238047958835225),(1732,693275741697858329887904022548),(1733,9335178522162974015650),(1735,15237582615368985927750),(1736,12987079838376353341469),(1737,316941969902780279293875576861),(1738,1540282755445891094),(1739,8892344075504718184593),(1740,8302034753247350333593),(1741,8560113505701406646407),(1742,262463237560108839246212947972),(1743,21270000971880375883730585089565392964),(1744,1387139475112869917),(1745,8302034753247350349981),(1746,16175112408),(1747,76472823231838710130982942),(1748,232759326963709247112526110740),(1749,1499225),(1750,9408979023553700946079),(1751,1031423832416788613),(1752,105565197295772),(1753,2015321),(1754,163423802254450953630540414980),(1755,119687567288493311217205314),(1756,7010587001310781128854),(1757,32039854985039649364393990),(1758,11437373172956055117849),(1759,7969754636150751002769),(1760,2576106206630961587893010451324950),(1761,77078356133919875562078238),(1762,257518127749439373908791050271),(1763,1148557008100139191),(1764,972865490711109768),(1765,995359295161942036),(1766,11437260579666835972137),(1767,77078356079876674463203382),(1768,84628054252211732979302408),(1769,130869466852455905547681800),(1770,135252682399907),(1771,1612349146718199859),(1772,844310169700150290137131425812),(1773,77078356052838581608562718),(1774,140204511707326),(1775,89465565527763906139070502),(1776,7969808679346682142867),(1777,89767022205905669219328041),(1778,99135754527531524440793095),(1779,197368847515735),(1780,13208364209914352427049),(1781,468429892758462505),(1782,17614157401381870244437316511660556292),(1783,8377402727822808944895961646686246),(1784,855784545655709849),(1785,17614096554156082120668585983862038572),(1786,21269757543337448693766007643286323225),(1787,56993003358598176321009532113575788612),(1788,1139533863979843636),(1789,123151745286196),(1790,93091568209845899315527725),(1792,9335137994716076343465),(1793,32039965665502439871258630),(1794,9297875169613139984516),(1796,188026622509143),(1797,8302039248048468779060),(1799,911162558709718157057434591273),(1800,1616856043806556180),(1801,106115624075313),(1803,12148039828),(1804,66498151963673406179409944),(1805,9408708771837098868896),(1806,448185376945564082337720025112),(1809,972865490711117847),(1810,6715398562085380235401),(1811,7121298998647011426464),(1812,83567179104280),(1813,9408978994411810865312),(1814,9408699767386824523935),(1815,886453928013438110653714071575),(1816,59243416400319521383055493),(1818,1080962876816883733),(1819,98966516727829),(1820,1026919681288339477),(1822,16322454054790491575328774),(1823,1148523462391152692),(1824,77078356160942575187378334),(1825,76472712479359561232523328),(1826,77078319028733406584668188),(1827,445696498848221464792806924311),(1828,62870599701049876713406600),(1829,9372085499664435191829),(1832,6235720160275651002503),(1833,9335065917327406284959),(1834,1842008533156143110),(1835,1139536062197825564),(1836,871577493332679891421682475038),(1837,549711874266461908909560070291),(1838,6752283041383941660825),(1839,824254950418931862),(1840,59485184133944073361881420569929506837),(1841,46246947236024008235532309),(1843,3837346154080910213128),(1844,83567179112469),(1845,100066094743606),(1847,7121267464103301193881),(1848,8302007698110253547668),(1849,100616253898804),(1850,454911946714824726),(1851,15369429161),(1852,4058752126108591382550),(1854,17114636457),(1857,106692426456441132325404720),(1858,1144000077460652053),(1859,42207978814357867395904583626981883925),(1862,1008892088639291413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52c53982a91559 0xecc05b860b0d76 0x2a9c4cc40b7877e 0x11a431d85630cba) (w 0x113461f85c90a16 0x29d43ce87eb0b82 0x140c3da87bb1366 0x165c06186a50876)) (q (w 0x236c1898252941b 0x1eb447683ab155a 0x283434986ab12fe 0x39407683f7016e) (w 0xefc05483370186 0x11a42b28532816f 0x11344cf89a10faa 0x26cc54f833796c6))) (q (q (w 0x136c2d487d90fba 0x26142a583f7839e 0x24fc5ee859712ea 0x224c1a983b30d32) (w 0x1e4c40a47ad877e 0x72c52684170fbb 0x94c176830510a2 0x24fc55683d30c7a)) (q (w 0x1cc41d98989130a 0x224c46e852b19fa 0xfdc49f4417877e 0x152c2cb83b3130a) (w 0xefc449841712ea 0xfde07280ed0f4a 0xecc57581cf127d 0x11341fb86ab1312)))) (q (q (q (w 0x1e9420b89750a96 0x224c3d680e501da 0x2a41df80b71256 0x17345938b20816f) (w 0xfde35285c1089a 0x354c25b80191bd9 0x2bcc3de850b08de 0x4343f387ed1366)) (q (w 0x2b9441085cd020e 0x10ec35285c1089a 0x1a9462f85cc8033 0x12de50a8d52882f) (w 0x1f9c53a876f1515 0x2b9441085cd01b6 0x1a9405488870b82 0x2a413080190876))) (q (q (w 0xefc1098129002a 0x82c01c8aad0592 0x1eb600a8039016e 0x186e30d89ff156d) (w 0x2ab42b184011add 0x186c4c486cd143e 0x364c459844d130a 0x25d472b85970a96)) (q (w 0x2932366c20b17ba 0x7ec67f88511012 0x18f40aa815901ea 0x1cc435d8985050e) (w 0x25d2143c44d0a56 0x24fc44982870a7a 0x1aac4c483b3077e 0x24ac3668351089a))))) (q (q (q (q (w 0xe400a80b70f5a 0x8c453984be816f 0x12fe55e8442850f 0x1dc03884331aad) (w 0x182411882bb050e 0xe628c8039016e 0x1fe45658d7710f1 0x21da05bc9971186)) (q (w 0x26cc53a8d771186 0x10ec22685030f6a 0x8fc14846cd8d4a 0x16c420f88688f5b) (w 0x385c1a98e1b0d3a 0x277c70e48db9502 0x1ed44d9844d1aee 0x102c46d80c30a06))) (q (q (w 0x37dc3ea48db8b2a 0x265c08185c1089a 0x1a942cb843b10f2 0x28363528d7893ff) (w 0x544c389ff1265 0x282c61f49ff8072 0x11a431d8b029417 0x35da50ac44d187e)) (q (w 0x24cc43c8a1f889a 0x10ec28187b51366 0x1a641a980c30d4a 0x261c4ff8039002a) (w 0x21e4081882093ff 0x84c01c80151266 0x2a6c4e049ff93fe 0x374c3e54a398faa)))) (q (q (q (w 0x27fe4ff89869493 0x71c14a87371645 0x248418982130f7e 0xeac5728a770a06) (w 0xefc5de88870766 0x232421d86a50c16 0x2ef252fc44d10ca 0x1e743774a6b877e)) (q (w 0x140c3da87bb14ea 0x297c4988a6b141a 0x10ec35285c1089a 0xe140e380ee8ddf) (w 0x1cfc64640ef81a6 0x2b2c4178d5316c6 0x1fcc3fc84a91426 0x11341e9863d1186))) (q (q (w 0x16ac2d7473f8196 0x21dc39f887b0fc6 0x219c42c86b70b2e 0xecc1df86990d3a) (w 0x10ec35280c306a6 0x16be054844d0b82 0x197438588010c4d 0x11a4083801b0926)) (q (w 0x2d8c3ea8c3f08de 0xad44d98a750f3a 0x140c50687b50f76 0x1a9400c82130b5e) (w 0xe422685c10876 0xd4a2d7c0150152 0x1724061861f1afe 0x150450989a70a06)))))) (q (q (q (q (q (w 0x20841e287c30426 0x11342d781031aee 0x16be21d86a50b82 0x186c26d81790f71) (w 0x21ec43b86cd0542 0x113421d86a510de 0x19745d5897a82f3 0x11a461f8e55096a)) (q (w 0x1e7425485030b92 0x1f1c1268a13134e 0x35dc1e28e750f86 0x170422681790206) (w 0x16bc2968a810e62 0x54054843b0dde 0x5e635289ff0072 0x151c4db89b30afd))) (q (q (w 0x2d1c5a7872d08a6 0xe140e389bf183a 0x34c72b42a18206 0x224c2d2893e896b) (w 0x40c2bfc3bf0766 0x24fc15088928b4b 0x10f42d283b3077e 0x16546178503092e)) (q (w 0x40c3ea87c31426 0xe1449f42a1896a 0x1bac1e48ce10766 0x15fc4c486ab0d8a) (w 0xa843438c370c76 0x1f1c3c184a9096a 0xa8608187d50f96 0x113430e868b1ac9)))) (q (q (q (w 0x26244c2856d0c7a 0x14b44ba8a810e62 0x24ac43881030542 0x5405489ff02f2) (w 0x165c2e140398072 0x175c34c82c5094e 0x18245fc83530bb2 0xcc4fa41798462)) (q (w 0xd4c150c5d90bae 0x1ad4253c6950d32 0xe42bfc6090462 0x1154126826c8073) (w 0x16be6608c228b4b 0x219a2e1c3bf10b1 0x9346b646278766 0x1254366cb8d08aa))) (q (q (w 0x152406a80c71756 0xefc74644958a86 0x20062a58c648e7f 0x1f424dfc3b31279) (w 0xecc49047d181a6 0x190412585e693eb 0xe628c803893ff 0x297e2268ba90fa9)) (q (w 0x208473a82130f59 0x296e52d84fc8f5b 0x1b3253bc7dd0831 0xfcc43446cd8b82) (w 0xe448e4a9b914a 0x1a942d684fc9543 0x245458288c30a82 0x247c304891b129a))))) (q (q (q (q (w 0x33f435d87310d26 0x2abe226852b17ba 0x1974148860b1235 0x1724109823f00ae) (w 0x39e473a8a5f08d2 0x2c1435285c11042 0x16e256cc44d122a 0x7d445286311c16)) (q (w 0x132c42189e30da6 0x19409985411c6e 0x297c27e850308d2 0x1e743e18a130206) (w 0x11344318d770f8e 0x36ec1ac88968267 0x1a2c23184cf0dc2 0x93461b8667146a))) (q (q (w 0x187c4f388e30c7a 0x171408184350baa 0x18ec53d895483eb 0x4cc2658687186e) (w 0x1a4c34a81f508d2 0x182473e86b5123e 0x12a4517883115b2 0x2b2c39b89a70f3a)) (q (w 0x35dc3e587c30f8e 0x113455788630206 0x2a8400a89090152 0x1e7456c41338072) (w 0x143c3e187c7134e 0xe409989130ada 0xd662588baa83eb 0x1c34509879d1aa6)))) (q (q (q (w 0x399c00d87c30f8e 0x12c2231c019133e 0x118a53dc4bb0f2e 0x7d456cc107021a) (w 0x5448480a90ada 0x2c1448a81331226 0x152c13c4b038072 0x136c59087b90f32)) (q (w 0x1aac2cb891b089a 0x2a45828b03123e 0x4cc48980151212 0x2c0e01c89150d4a) (w 0x10c42ea82330931 0x279c6b3835b0d2a 0x126630485c51236 0x30da29fc53f123d))) (q (q (w 0x2f143458b2392aa 0x1f1c56584a91062 0x196448f856d0a7e 0x2c0c3048a330932) (w 0xe409989131542 0x7d4540891e8a7f 0x40c09481330a5a 0x5401c89090a7e)) (q (w 0x1a9438984fc83eb 0x22141dc890a8e27 0x2c0e27d854b1b12 0x40c4858b2d0555) (w 0x7246904b279212 0x2cb66b38cab0a82 0x125627e84950a05 0x167c5ed8e5509a1))))))) (q (q (q (q (q (q (w 0x359422984951606 0x28d4342868b049a 0x246c4aa8bc51356 0x12a43ec8831165a) (w 0x26cc56587371426 0x36543e587c30f8e 0x28cc48f856d164e 0x14fc08181f50c12)) (q (w 0x2a455081331226 0x146400a80391212 0x354c4fb8b62802b 0x4ce32986f28073) (w 0x7d65b1844f1751 0x362a24accb50279 0x1b146b78aa705ce 0x2f82379c6ab0a7f))) (q (q (w 0x8cc22149f78d8a 0x1a6c2ea85d7093e 0x287a24fc6090da6 0x1aca2eac7b51366) (w 0x20c45d84a1f8c12 0x142c3e38acb0952 0x2a8622985790c8e 0x2e5c3568bdd12f5)) (q (w 0x2c9e29587309607 0x2c0c4948b2d9262 0x2d3e6068934967f 0x2e3632c86f719a6) (w 0x1ab4304894d1265 0x14ac35b86bb0d26 0x2cfc32c8b8d1bf6 0x21dc37b86269733)))) (q (q (q (w 0x219443d8879172e 0x25f2313c5411732 0x8a667e89290452 0x219442f8c3910f1) (w 0x37ea313c6270452 0x2e6635686b70a56 0x2e345cc8ba71241 0x2ab2114cb3f0452)) (q (w 0x2e6607a8b3f9832 0x1ab43048871078a 0x219442f88790c72 0x8a600a86270452) (w 0x2512313c51f0e59 0x3d46c04ba38282 0x2ab444c8c1901a6 0x2614352843b077e))) (q (q (w 0x1bdc4cb88e501b2 0x18e430486ad172e 0x266461c899681b3 0x1ed453a89f2974f) (w 0x34c50685030cb6 0x1bc444d844d0b82 0x196c61f4ba98d4a 0x1ed4506865b94ea)) (q (w 0x392c4ac85030b82 0x2ea461c8bb78d4a 0x18245cb8ba70cc6 0x198e06c809f0c72) (w 0x385c07880e706ed 0x198c0088007041a 0x1ab419a812901b2 0x39e0fb8bea81b3))))) (q (q (q (q (w 0x113446180d31c21 0x3c63528adf1112 0x39c0c68ba90766 0x18245cb82611746) (w 0x1adc09486390a5a 0x34245db418d8d5a 0x39c0c6809f1752 0x14b406c82631746)) (q (w 0x2e5c35686090d6e 0x24aa04fc1290c72 0x27c49986ef0afe 0x146400a82290252) (w 0x1be44728ba6813f 0x252206ccb970df6 0x2e8c37a81411c7e 0x2e5c35680d904c6))) (q (q (w 0x1be4357873881b3 0x24cc4fa80e78df6 0x27e00a809f01b2 0x170450a861f14b5) (w 0x1e743da8a750876 0x10ca06ccd530f76 0xa1c218807700e2 0x63611882bb0c0e)) (q (w 0x15820fbc59b066d 0x2c9c4cb42298a6a 0x25fa131c6f712fa 0x1ad435d86ab0a56) (w 0x25ec67e8998850f 0x25f467e899a8577 0x1eb2131c2630867 0x11344c386f1003a)))) (q (q (q (w 0x14d63ea87c70f3a 0x14d411882a102f1 0x146c081860b0d2a 0x1bdc43c89970b2e) (w 0x1aac4cd417984c6 0x1f5433280be8543 0x1a942e080ef0f72 0x261c378888b0206)) (q (w 0x182c3048879132e 0x2a413181790f92 0x52c15440bf86aa 0x641098aad06a6) (w 0x14ac34c88d912ea 0x1cc42cb818d0a2a 0x4a404f83550152 0x29d43ce89c282f3))) (q (q (w 0x42c3da87bb1366 0x26142a083c51aa6 0x1a4c28c8609129a 0x334c2958bdd0d76) (w 0x1b5404f80bf02f2 0x1f1a0c6c0150dee 0x11343ea87ad017a 0x2832131c43b017b)) (q (w 0x36464685411922 0x43442c8aa10b82 0x10ec1318103020e 0x1a941e983550152) (w 0x1cc41df85150c16 0x1072131c5970d26 0x98c4388893070a 0x8c42184263877e)))))) (q (q (q (q (q (w 0x8c62cb869504c6 0x146c21d80ef1665 0x98c2bf898484c7 0x1f543e5878319c2) (w 0x21dc28d8103070a 0xf4c37b818d0462 0x63600a809f017e 0x2272118c1c70c6d)) (q (w 0x21ec1df8385083a 0x2fc30581791466 0x5e60c68015013e 0x354c52d865b0f69) (w 0x14644a682a98a82 0x256434986a50b82 0x33f42958bdd1312 0xaa615487e2883b))) (q (q (w 0x170421d8519089a 0x334c4ba86c50d4a 0xaec1438609083a 0x21ec36282a8850f) (w 0x10ec35285c510ee 0x1722154c5c1089a 0x1f0c4d382630cca 0xaa40778d770f72)) (q (w 0x1a9421d844d0b82 0x395a077c3550152 0x12d41c28b47038e 0xa1c077844d10e2) (w 0x6340bc857f017e 0x21ea077c015013e 0x98e28a851b1502 0x6340bc828701de)))) (q (q (q (w 0x2fe04f8015017e 0x182c35d852b12f9 0x21e4081853481df 0x182c35d85150afe) (w 0x277c4e140ef81de 0x1eec4d98a750f3a 0xd4c06185030f6a 0x113421d80190426)) (q (w 0x1a9409483550152 0x1adc34c898702f3 0x146404f852b0afe 0x10cc04f80ef12fa) (w 0x113428c80b6831b 0x27c077857f130e 0x84c46d40b7831a 0xd5405488670032))) (q (q (w 0x3be21d86a5013e 0x208410988db128d 0x27c21d80ef0206 0x3be4c3899b0d4a) (w 0x3ba143ca9712fd 0x1f24304828704c6 0x2de05f818d016e 0x2862077c3b304dd)) (q (w 0x1aec34c83b302f2 0x27c130852b17ba 0x26fc05f80b701de 0x5e628c80bf016e) (w 0xefc43380f11289 0xecc49f40f18766 0x1464077857f01e2 0x3c605b80bf02f2))))) (q (q (q (q (w 0xaec2bf841d137d 0x15043f1417981de 0x113435285c1078a 0x252456f893f0d8a) (w 0x98c077857f0766 0x3c40bc8e290206 0x27c00a80bf016e 0x261c3788ad8816f)) (q (w 0x2a4094857f0a6a 0x15b428b809f06aa 0x5437a89970c16 0x182c35d852d016e) (w 0x165400a86f5132e 0x1aac2cb40f1816e 0x63666e899b02f3 0x7942a582710789))) (q (q (w 0x266c4c38e1b1c8a 0x251c28b835511d2 0x1ada131c18d0afe 0x98c29682a18542) (w 0x165404f801501e2 0xecc4a240f1816e 0x1be437a80ef81de 0xefc6c180d884c7)) (q (w 0x182c51989890d4a 0x7da154c57f0a2e 0x1eec23189b30f3a 0x354c01c81070f6a) (w 0x17041df88ad078a 0x2e2c4c286c50876 0xd5405486fb19a6 0xe609485170b2a)))) (q (q (q (w 0x22b45908ab91aa5 0x1b141df84db0b82 0x2b7c4a2893f089a 0xe41d985171292) (w 0x3c4131857f0552 0xe600a809f016e 0x1cc45408cd313e1 0x3c413180390a5a)) (q (w 0xe600a80b70b2a 0x27e58280bd1229 0x2a6a05bcb7f0d01 0x247205ec5630ade) (w 0x40c04f40f18072 0x12a46eb836283ef 0x1f543e587c70f06 0x2abc0fb886284c7))) (q (q (w 0x2c140948ad883ef 0x2454486852d013e 0x14540fb89130ada 0x247c5cb89090e62) (w 0xe430580f11466 0x7de1dc8e36813f 0x3c432c8499013d 0x40c723409f8072)) (q (w 0x17043f18541078a 0x1a94557844d10c6 0x247c3628913122a 0x1bec154c519160a) (w 0x22921e2c91b0dee 0x40c07e890912da 0x25545578e7910c6 0x23142ca82a90a32)))))))) (q (q (q (q (q (q (q (w 0x8144cf42a9922a 0x1b1405e844d09b6 0x244c28b86f5123e 0x24541e2890b0552) (w 0x39f448f42059236 0xf7c5d842a98dee 0x20c472988a50afa 0x35dc3e38acb0952)) (q (w 0x244c1d0844d10c6 0x247c28a89550dea 0xaa44858a330d76 0x81430486391212) (w 0x2314078809f1236 0x212201cc0150072 0x1f5441087c31426 0x170421d85190d52))) (q (q (w 0x140c1a085cc813f 0x1aa450989a70f46 0x16e02d813a81e3 0x8160f384ab0f3d) (w 0x230a154c1191c09 0x246423c4341889a 0xd7408b87a4878b 0x14ac0f98a931a2a)) (q (w 0x30c06e8e391126 0xaf4147441d867e 0x15e46dd428f845a 0x1e4c38c82ae857b) (w 0x142c17c84bc855f 0x1c644d9881308b2 0x11a43d0879715e6 0x13ec23c84cf0892)))) (q (q (q (w 0xdf4354826119e2 0x1172219c0390656 0x1ddc4d987350f7a 0x11763f884598ee2) (w 0x142a255c3f51b71 0x1a2c51c44bd97de 0x12a41b88c370792 0x1f5447187c7047e)) (q (w 0x1a542ec459b8c7a 0x18de08c86448b9b 0x106a322c0571545 0x267a32dc5a91442) (w 0x3741cd46639416 0x352471e46658d52 0x1f7c281851118f6 0x1e7450989b314ea))) (q (q (w 0x113459087990f2e 0x1704354843b09b6 0x11240eb8aa48d5f 0x2eac0ca885700ae) (w 0x30c6788ac7029e 0x2d22377c95f0072 0x7d622781f5007a 0x36dc25889b50a1d)) (q (w 0x37c67887051756 0x37ca3cfc549019a 0x1e741b184b10796 0x1efc3dd821f0f06) (w 0x150c3cf850314b2 0x10ec0fa86a90a92 0x1aa3cfc37d0656 0x5c1e583cf0e3e))))) (q (q (q (q (w 0x1c643d583631bfa 0x75c08c81150f06 0xe7432f88bb0f7e 0x7d43cf82d51aa6) (w 0x1aa4130843b09b6 0xcac1be812912be 0x368200bc0f50072 0xdf456b806b94a6)) (q (w 0x1f5c37741158656 0x15244af803901be 0x1e74386835883eb 0x140c52c87bb0442) (w 0x41c08681db03ea 0x257c354879f04e2 0xe449981151136 0x1e7419b41f58876))) (q (q (w 0x1ed43dd82d59366 0x136c0fa8d53066f 0x267a1acc93312be 0x2aea1cec43b140a) (w 0xf3e21d84db089a 0x27aa377c9b508d1 0xb5c12f471f83b6 0x53a12fc2950522)) (q (w 0x76c26e81d70c8a 0x2742148c89910aa 0x13f2322c56f07a2 0x1f2a3cfcdbb1756) (w 0x41c08687ad855e 0x9841e98dc1139e 0xe4195837d0d52 0xb543ba47b9889a)))) (q (q (q (w 0xdf432242d58ee2 0x15c6dd846e8c8b 0x136c5c0899e8f93 0x21263458d628fc7) (w 0x15b430e844d133e 0x72457048ad8c7a 0x2e2246dcad70a96 0xa7462d49bf8d52)) (q (w 0xc0430c49c395a2 0x30da4f5c1d100ca 0x1aa422e49f18fe6 0x4e222ec10301ae) (w 0x2bd43df49f5837a 0x28861c5845c9417 0x2c9c43c8b971266 0x238251cc039128e))) (q (q (w 0x26fa52cc9df159a 0x296445d82050186 0x3034499837d0656 0x1aec30486f1089a) (w 0xe44a388790a56 0x296e2c48da2840b 0x283254dc63d187d 0x17042268c3f13f2)) (q (w 0x1ed43dd8a750f3a 0x39dc4c386f10a06 0x6f41e889ba93f3 0x2a8e22e89329377) (w 0x251c4cb838b13f2 0x1aa451c820501ae 0x15bc45c42058072 0x28563058a149473)))))) (q (q (q (q (q (w 0x265a552c6090d69 0x261c5cb8cdd0d5e 0x25f401c83551cee 0x7d2357c947040a) (w 0x182c29a80d901ea 0x8144be80390d52 0x17143578879128e 0x265c00b835883eb)) (q (w 0x251c102897d03ea 0x5e357893310f2 0x25f400b86f90319 0x1ee200bc947040a) (w 0x1aac4cd818d8df2 0x5c4c386090d6a 0x8144be86af1266 0x265a00bc94712be))) (q (q (w 0x130430581f5879e 0x4a4102897d0d52 0x81601c801701ae 0x8144c38e771545) (w 0xe44a380170716 0x8161818af6802f 0x55c061805717e5 0xc0e29581fd033a)) (q (w 0x21c21acc7571b6d 0x224a29ac975164e 0xe8443846af9cde 0x182435d475792ea) (w 0x24ac46e86ae8f73 0x182454089888d5f 0x2b2c3ea4aa38d76 0xc0c3fc80f51577)))) (q (q (q (w 0x261c378844d1536 0x2c9c1d089970c12 0x2b7e37a88ac95b3 0xb7c17380b70525) (w 0x1e740f88bdf0846 0x267c40d87c71136 0x265c305831b089a 0x2b644be856d15be)) (q (w 0x5c01c86a910f2 0x2c3c4f640b791d2 0x24ca56cc40b13f2 0x26cc56c8ae18fe2) (w 0x1aa43df87b50e32 0x11645974ad981ae 0xcac08183810426 0x39dc35a89330b9a))) (q (q (w 0x140c21a86f10c12 0x35c00b86a915b2 0x261a56cc039016e 0x182c3048997079e) (w 0x2bd64be852d0d76 0x2dc09480d715b2 0xe9205bc0390d52 0x182c06c43a583e2)) (q (w 0x152c06e86a903ea 0x25f447483a51136 0x3f43ea40d999fa 0x2b8420589f913da) (w 0x1efc3da87191366 0x35c35486f10a06 0x2a944c380d910f2 0x5c05b899b0d56))))) (q (q (q (q (w 0x21e406b8af50072 0x1aac552898701b2 0x1aa400b80b71336 0x115460d40178072) (w 0x3662628180816f 0x37c200bc88b002d 0x1a2c11f89c10792 0x29d44ec8c370bd6)) (q (w 0xa2a0fac63d089a 0x1e472e822d0622 0xdf419589be93db 0x15d435f861c93f3) (w 0x43408389f91b76 0xdf431e8aa104c6 0xf4238461d87a6 0x2384566850e807b))) (q (q (w 0xc0420c48e18ade 0x42c4704acd83ae 0x33c426a847891c3 0x11a43cd866695b3) (w 0x11e427e849b0922 0x98c0868cf11b76 0x1aa4066844d0c7a 0x15d42bc83d30072)) (q (w 0xc3c280449b9426 0x284c24d879b8a06 0x15d42bc80390d52 0x11a456c89f88937) (w 0x31245b185091b76 0x1df43cc87c306c6 0xcac2bc85750936 0x350a24dc3d30072)))) (q (q (q (w 0xf254ec44d153a 0x113c3e38b490f3a 0x150c219403d96c6 0x26cc3ec859f0a92) (w 0x136c1958b2b007a 0x144201ec039019a 0x368428185010e3a 0x1e045278a131596)) (q (w 0xcac35483630efa 0xc4418282ac8e3b 0x1ed42f18d8e860b 0x1aa401084fd0dca) (w 0x845508baa8043 0x43467883d315a6 0x12e2010c0390556 0x20cc27e89cf0a92))) (q (q (w 0x1e043c18a131596 0x209c62644b98efa 0x1aa425c802114f2 0xaac0868cf107a6) (w 0x23dc28740218072 0x27645ea89ce8973 0x1ed43c18ad31366 0xf4c35485030f7e)) (q (w 0x209e26885a68bc7 0x1cbc3e1803f0275 0x1aa41a4403f8202 0x26be1c589ae91ef) (w 0x11bc26a805f0789 0x140c3dd879d08d2 0x2e521e2c0f91b76 0x29e628185010882))))))) (q (q (q (q (q (q (w 0x2d2256cc4cb08d1 0x2bd61268ae188aa 0x164e195837d0b25 0x82587c6fb1a6d) (w 0x1db2010c6f90876 0xf94713476d8796 0x2cae0f283b7074e 0xdf42ba83d30e39)) (q (w 0x2cce21a89be8e3b 0xeb4561831302d5 0x285a0b5c6070c56 0x15f46d446078ade) (w 0x2dfe6c387ca942f 0x234a5c0c1031b2a 0xe2c0e38da10ee6 0x19409b48d38656))) (q (q (w 0x35c6ca87cb0e6e 0x37424d4b8981fa 0x197a24dc03906fa 0x40c38e465f8a82) (w 0x2e5635f8dba9717 0x15c22684dd08e1 0x76c563814f10aa 0x24c444c88b90236)) (q (w 0x75c4dc485590ee 0x2e8e27083011d06 0x2cb64948b2d10c9 0x2c0e5cb8b0310ed) (w 0x2cb42c98abb0f01 0x6a255dc0d71606 0x224445884d70cbe 0x14ac403884f11b2)))) (q (q (q (w 0x15c03b807100f2 0x1aa45388e6302a6 0x2220d4c0dd0186 0x5a404d81890782) (w 0x7841cc8d971a82 0x21dc42c885b0aba 0x11e424781a91286 0x2aec07a810d19e2)) (q (w 0x61406e80c3067e 0x15d42bc857d0ac6 0x15b400b8b03165a 0x164a044c03901ae) (w 0x2d8c08687cb0f06 0x61406680891b76 0x2c0c59685750af2 0x22601c80d70ada))) (q (q (w 0x11a427e84d50ecd 0x16ea04dc7b50f2e 0x27b442741898a56 0x2364458892912ea) (w 0x10dc69184cb0312 0x12a45268a9b0136 0x33fc3e3823f1012 0x61435487d511c6)) (q (w 0x15d42bc856301ae 0x3742be8a710dee 0x1134044863d0072 0xc045be41a98ada) (w 0xec2958079109e 0x3d408781531cc6 0x35c0618a710352 0x15b401c80df01ba))))) (q (q (q (q (w 0xee04486f70afa 0x2a6c2268a750135 0x58c73b88710876 0x374354833f0076) (w 0x15b401c80d7030a 0x126c04485750af2 0x15b401c80d7030a 0x30201dc0890dee)) (q (w 0x5942cb86970d32 0x201c4bd88911162 0x54c03b80710a56 0x3740618a711cc6) (w 0x178422287668113 0x13f42348bb10922 0x1e74254883115a6 0x1f1c56587831426))) (q (q (w 0x2a8428587cb0f86 0xf4c0c286a9089a 0x2c0c596832b0076 0x30601c80d701ba) (w 0x30421a843b1c31 0x250c06e88590aba 0x12e407a810b0112 0xdf4195803b07a6)) (q (w 0x5c06b8b03165a 0x142a044c039067e 0x18f422683271092 0x43e37b803b0183) (w 0x81c42240898112 0x15c26584dd076a 0x1e742268e6708d2 0x2c1a0b2c99f0f8e)))) (q (q (q (w 0x76c0b284351436 0x165c44388a70d2a 0x1e7442a860b172e 0x596020899f0f8e) (w 0x5941be80210319 0x61406e80c3002e 0x22401d803901ae 0xee29687308043)) (q (w 0xe406b802110ee 0x8608780890b2a 0x2260c28dbb13f1 0x15d438e810d020e) (w 0x61401080390af2 0x1b9c2f08ad2821f 0x1afc3c188310f46 0x2243e587c31596))) (q (q (w 0x41c2268aa10a16 0x2cb2044c4b9021a 0x9ca0b2cb03021e 0x140421a8b070a82) (w 0x1aa45278a130a06 0x140c0e3830e8353 0x1cdc5098139026a 0x1f545e987cb0f86)) (q (w 0xd22103c38b0d52 0x1d6463582738d1e 0x1e74237805f0e16 0x1ed43dd871914ea) (w 0x1aa46dd85030f7e 0x2e5c4ad430f8716 0x40418743278152 0x984226820701f2)))))) (q (q (q (q (q (w 0x15e419380210072 0x5945c581650aea 0x59619380210072 0xcac1be83d30111) (w 0xe43548b03165a 0x2612044c1650042 0x24c21dacb971cee 0x140c21d83b50352)) (q (w 0x113428587c31426 0x594044838b1702 0x8400b80390d52 0x5965c58b808113) (w 0x345a222c39d0769 0xe7457f892b0a82 0x15b435a8693089a 0x111622289310c16))) (q (q (w 0x5c01080390d52 0x178a247c0890ada 0x63437c856d0876 0xc9c0108039091e) (w 0x7d40b940898112 0x30344ba88b10876 0x209449541739cee 0x24a429586bb0c12)) (q (w 0x6420b9c65902e6 0x219473b88710876 0x10aa0b9c44d02e6 0x40418781350b5a) (w 0x5cc226820701f2 0x9842be85790aea 0x22401080390d52 0x22b404486f70182)))) (q (q (q (w 0x3020b9c0890dee 0x5cc04486f7021e 0x2a4010803902ca 0x1bdc456817306aa) (w 0x2c0c59640218112 0x284c4d387128113 0x1f5404f87c30d7a 0x1c4a04fc5c10876)) (q (w 0x284c4d380f10d7a 0x27cc320876e81e3 0x27c07887f31516 0x37c226843b0b82) (w 0x39dc20e897482cb 0x58c67e892882e7 0x9840b28173126a 0x636044833f030a))) (q (q (w 0x1fcc590865d13e5 0x170450680f10f32 0x33f443841918876 0x7d673b898912ea) (w 0x24d44948cfd10c9 0x2240c6819103ea 0x1564007418d889a 0x1d6471741f58aa6)) (q (w 0x3e4080870b0fe6 0x170404f822101e2 0x35c3548ae50876 0x19340fa430f889a) (w 0x24c44948d010d56 0xc3c1da892b126a 0x7d60c68261064e 0x3f42bb857b040d))))) (q (q (q (q (w 0x235c4f8432781ae 0x17742eb84350b7e 0x64c3f48633045a 0x1cf445386ab0c76) (w 0x182473b89351192 0x6441938da719b6 0x35c2b1844d03ea 0xe400b8021031a)) (q (w 0x107607e89f483eb 0x10ae1c580d71b51 0x1b140c98d8b17c1 0x232449488a70d56) (w 0x150466d8e77126a 0x284c09a8501061e 0x10ac226850b0f86 0x9840c680d703ea))) (q (q (w 0x8400b80390d52 0x7d608d89c2831b 0x1f0c4e18a39133d 0x3c407a88e51332) (w 0x10ec2e0809f02ca 0x3544459448f84c2 0x262437d84db03ea 0x39dc5cb83b511ba)) (q (w 0x266437688b883eb 0xe741e785630ade 0x1adc29681f5091e 0x16543548b970d5a) (w 0x24ac0b2819083eb 0x1aac2cb8aa51262 0x9840c281f5126a 0x287c49541f5889a)))) (q (q (q (w 0x2a449a830f0d56 0x7d4094852d148a 0xe4130818d0b2a 0x2b420c6c021002e) (w 0x194c0c041f58782 0x2f7443d43b5954e 0x217c561448f92fe 0x37444e449b9c6e)) (q (w 0x26244a681910aba 0x1a4c35d8609089a 0x123c593852b0576 0x2a9a15dc97f10f6) (w 0x142c61f85630c76 0x10ec07887c30fe6 0x123e22686ab0b82 0x1aac67e8aa512e9))) (q (q (w 0x126c0c981a689af 0x296424784d71286 0xdf4195833f089a 0x8b459985dc8aef) (w 0x16243f486090c66 0x217c43788710326 0x15dc52c84d710b6 0xaec355844d091e)) (q (w 0x1e622bbc37d0656 0x136c2e08b2101e2 0x2a944cc898912b2 0x740a7457b8b2e) (w 0x27c07880f50f32 0x7622685c10876 0x5ac2ab855f18c5 0x110a2ddc8ed1a2e))))))))) (q (q (q (q (q (q (q (q (w 0x173455e825f00ee 0x136c16a83470426 0x262430485bb1332 0x1aa40618e51003a) (w 0x22740ed83550152 0xdf447088bd022a 0x15ec34a86930656 0x6342bb887b089a)) (q (w 0x97e01c80170042 0x1e643f9861f1429 0x10ec0788a0d1332 0x178e35485c1079e) (w 0xb542818b110695 0x16ec4cc84db066e 0x97c2f189890c12 0x11342bd86930d2a))) (q (q (w 0xdf419586a9113a 0x15dc08a83550152 0xe40c680170042 0x2a9446e8ac284bf) (w 0x434219457b8d56 0x1f8c01e85490a86 0x15ec2008d6f0ac6 0x1bec1aa80a9019a)) (q (w 0x4544498597130a 0x23843558aa51166 0x97c247832b06fa 0x5c010818d0aee) (w 0x136c16a83490072 0x123c2cb8aa5130a 0x2a41be832b0d52 0x840c6857706aa)))) (q (q (q (w 0x5c12f86ab0072 0x866758ac2802f 0xf63338b1d0b4d 0xe40c68a21002d) (w 0x24ac3b08928802f 0x9840b2817304bf 0x2a945ee897482e7 0x10cc356825e8867)) (q (w 0x2240c281730322 0x6444384173889a 0x5cc4328e771cd2 0x2192044c089089a) (w 0x1abc49f417399da 0x170421d80f084bf 0x39dc735888681e3 0x206c3e180f104be))) (q (q (w 0x15de2b6844d133e 0x267c71784d306b1 0x1e643e187f308d2 0x27c21d835981e2) (w 0x113401c82610b82 0x2b5c2b18d3a8af7 0x15ec4c4825f1b9e 0x15dc39c86090072)) (q (w 0x2242ca818502e6 0xee444940898072 0x2e5427e4173927e 0x33c42f08bab0f46) (w 0xf7c1268bb11542 0x15b419586a9173e 0x1f1c25487c31426 0x113455b8acb1062))))) (q (q (q (q (w 0xee4454424d819a 0x15de2af8e4284bf 0x2cac4a28d6702d6 0x82c21888e482d7) (w 0x359c1dc89448af7 0x42c1268bdb0a82 0x614354816b04be 0x1a5456f857b0ada)) (q (w 0x1f0c0788173154a 0x113401c881b156e 0x9341a6416b8112 0x2cac218887d0426) (w 0x15ec0b588891132 0x5cc552869515be 0x1f2c3e1871901e2 0x614354881b156e))) (q (q (w 0x113401c80890656 0x9361dc889c82d7 0x277c3e18a1315ae 0x25244768b2b117a) (w 0x24fa12fcaa50d56 0x10c64c488dd074a 0x25244768b2b1179 0x15ee04f848f0216)) (q (w 0x22cc2a580dd0c0d 0x24fc2188b2b1126 0x5ac12f857b11ba 0x22401c86a9089a) (w 0x21ec56f887682d7 0x5ac2968a810e62 0x2c4048416b8b2a 0x2a843e587c30a8e)))) (q (q (q (w 0xf7c4ef8bd30b4a 0x394c42d80918216 0x1aa419f88591c6e 0x113442f81850072) (w 0x39f424788708163 0x21bc1dc80b110f6 0xe4044816b10ce 0x22c4085809e8163)) (q (w 0x22c212fcb270a6a 0x10ec07a810b0606 0xc0e22686a9013e 0x3740858dcb1299) (w 0x224c459852b0d26 0x97c18189750866 0x3cc00e425f8d52 0x2cac008800711ba))) (q (q (w 0x3ce19f825f03ca 0x2cac06e80911161 0x18241d088d91122 0x61401c86a901e6) (w 0x2862048c44d0daa 0x3744a286bb0322 0x24f44448b270a56 0x113405882610122)) (q (w 0x24601c808902d6 0x1a4c35d86091299 0x1da45ee8b270a56 0x2440ba83b9127a) (w 0x24636a80b102d6 0x2442bd84d70575 0xe4044816b0162 0x2465bf850e8113)))))) (q (q (q (q (q (w 0x16645a340b18206 0xe04058844d185e 0x1112058c0d70d52 0x35c354856d15be) (w 0x291449a40f38162 0x2c4079852d1502 0x242058c5950252 0xa1404440918ada)) (q (w 0x33b449440f38072 0x1b8c33086fc82d7 0xa5c23883e11762 0xd24112812f0532) (w 0x31ac347868b069a 0x20d43c2874f0eaa 0x246438286ff0e06 0x113408080f901fa))) (q (q (w 0x229c73b88b2825f 0x4dc2438b70844b 0x18246b381b31262 0x214212fc92b0f9a) (w 0x20740ff81b11712 0x2774112825f1cee 0x15043e587371ca6 0x142c3e18a130a02)) (q (w 0xe9c06b86a9089a 0x232473b88dc84bf 0x984097825e852f 0x1c6409480b102d6) (w 0x1f1c254879d0f96 0x10f409a8acb1062 0x1aa406b8a130a06 0x142c3e180f1052e)))) (q (q (q (w 0xc3c112412f889a 0xa5a112c2611156 0x97e13088d1061e 0x4bc2be82251ca6) (w 0xe405880f302d6 0x2862097c0890252 0x24dc31c8225861e 0x3cc130812f1242)) (q (w 0x373a097c0890072 0x2a8c4958d1b0b62 0xa5e39c86091312 0xa5c187819112b5) (w 0x35c130844d04be 0x182c058812902d6 0x24dc11240b18e72 0x3cc09787390162))) (q (q (w 0x22601c808904c2 0xd2c3b88a750411 0xcac354821b1bc6 0x3ce10c8cca8163) (w 0x2bd2097c53b0a01 0x44413d416b821a 0x1b641ec80f30696 0x37a46e68c9702d6)) (q (w 0x1f64696824706fe 0x1c64509879d0952 0x1f1c4d987830eca 0x206c55b87cb0f86) (w 0x113419586a90ada 0x2b8c18a8d188223 0x8961db83a70772 0x27f40ce8a851146))))) (q (q (q (q (w 0x7f446080f50216 0x34b212fc8fb0a56 0x33fc3b888f701ba 0xcfc046886104be) (w 0x142a12fc44d0656 0x26dc4d98a750dba 0xee4448429786fe 0x374061819d0533)) (q (w 0xaec1dc88588577 0xa5c3b888f701ba 0x91c1bf8b4901ea 0x224226811104be) (w 0x295a088c32b030a 0x97e354821b0876 0x2b8215dca550a01 0x3cc1a34303848a))) (q (q (w 0x1e0c38c8dcd07b2 0x1f2c4cf40f38656 0x614354856d01e6 0xcac479837f02d6) (w 0x1f2c60a43e1819a 0x14ac2db856301e6 0xf8449e876914de 0x1aa406e80cd1112)) (q (w 0x219c195837f02d6 0x22408888f3030a 0x113414b846c81e7 0x444479837f01e6) (w 0x3ce35480890656 0x14b2088c33f03ed 0x7de35686b70b2a 0xf86354821b15c9)))) (q (q (q (w 0x10dc2bc85750c51 0x140c285866b042a 0x284c4d9881304fe 0x1e643cb8af30eca) (w 0x207c31e84710f42 0x21c41ad88771866 0x7fc22680cf07c2 0x4440fb886f0096)) (q (w 0x217c43088650d5a 0x167a067c6a9030a 0x13745ff41f7896e 0x267c07887c28863) (w 0x111635687cc8867 0x11b649586051261 0x121e44981f10ff9 0x181426bc3b91131))) (q (q (w 0x121e22286b5090e 0x33c2b6843315be 0x10ce06e808901e6 0x10cc2228bdd0531) (w 0x22407980cf01ba 0xe7440d84868867 0x1aa42b6844d15be 0x10cc04480f3019e)) (q (w 0x23dc34785e4890f 0x1f2c3e387190952 0x55c11288a68a77 0x3d42be819d150a) (w 0x18f429d87d50a16 0x12c29583a108da 0x24a446483e103fa 0x15ee226833f11e2))))))) (q (q (q (q (q (q (w 0x108c18a85d3006d 0x50c19c8d7f100e 0x51c08e8117028a 0x8fc1e4837106e6) (w 0x17ac5d88541086a 0x12a441885010a06 0x1f0c3e38acb1426 0x2f1a01bc8d90a16)) (q (w 0x22c44fd811b17e2 0x5d401b85630afa 0x18144bd863d0532 0x1adc35a83e112ea) (w 0x303435688d911f6 0x10cc243844d0af6 0x3cc3548089019e 0x3c4302893e806f))) (q (q (w 0x267c56f87c3128a 0x1ab449e86b50ada 0xdc4338921181a 0xedc1f3403781e6) (w 0x158c29d850a819f 0xf9c3758bb90c76 0x14b4025844d076e 0x1b1435581111502)) (q (w 0x22442f886110f6 0x1aac12640f3806e 0x19c3ce8b0a8223 0x93606e824c8533) (w 0x10ce008820f1a21 0x220c243c0671615 0x7e43e388390f3a 0xb742b184230a16)))) (q (q (q (w 0xd6c3758bb91132 0x22044498bc707ce 0x123c1db83b91122 0x2f7412686c5089a) (w 0x374088808901ba 0x30140f28cb68223 0x26cc49a80f5133e 0x152c3da833717a6)) (q (w 0xee45e3889d15ae 0x26241ad899909b6 0x241c476897f07c2 0x20e2126cbdd0d52) (w 0x267c0fc87c70532 0x226416e85630846 0xf9c1ad86eb1772 0x22044488893178e))) (q (q (w 0xedc22686c517ba 0xf9c69342998772 0x15ee30688dd0a77 0x12a456b8de91251) (w 0x1f0c3e383711426 0x158c211850b028a 0x2ee431d82e305ba 0x1b145e383e70dd6)) (q (w 0x136c19b45bb876e 0x236400688e515ae 0xa642bd835b0b76 0x2f7435a86b707c2) (w 0x1ed2006c3b7089a 0xf9c56b8bb91a26 0x3446088fb1106 0x93422683b70772))))) (q (q (q (q (w 0x36044811117ba 0x108c4d982db0979 0x2f1c1a483e50ee2 0x42c45e81e5076e) (w 0xcac1238b4901ea 0x23b449a89cd089a 0x3435586ad120e 0x61404480f30222)) (q (w 0x3601b86a9067e 0x1b1437584c71771 0x17ac134866a81e7 0x1e742548a2f1616) (w 0x1b4c26d87c70c3e 0x158c2bb8945133e 0x2ee4079863b0c9e 0x44622686c50dd6))) (q (q (w 0x22a41bf856f13a1 0xf2453184011242 0x2b0c67e893d0222 0x23cc06e88890782) (w 0x93635588cd0112 0xd22134c3e1127d 0x1aa4195837f05aa 0x2b0c1fe81108533)) (q (w 0x15bc6ed4111919a 0x1ed44d9850b0ac6 0x2484088888915ae 0x24f44a284db0532) (w 0x9a42268cfd06b6 0x23cc4a486ab049a 0x22401b800d10ce 0x12a4504400d830a)))) (q (q (q (w 0x1f0c3e389a70f3a 0x2c1455b86a50b82 0x11344778913122a 0x44656f891a806f) (w 0xd6c088424d9226 0xecc48f8913006e 0x2c14518426997ba 0x3d40ce4299922a)) (q (w 0x2b7c5b8891305ab 0xdc16a8e7487c3 0x279c11c42d5922a 0x17141d0891315be) (w 0x18141f0891a897b 0x242412382d5097a 0xedc1d988ef123e 0x24c13486950d5a))) (q (q (w 0x304c123826c8127 0x304216ac9031262 0x1a940ae43e18216 0x894452415d922a) (w 0x3d40858a8502ae 0x246c1268b7103fa 0x57425e86b10c0a 0x247c4628909048e)) (q (w 0x1ab41db83b311de 0x30c5fd82690d2a 0x24e00680890126 0x136c4cf81b11439) (w 0x349c16e891b0846 0xf9c05e854b0dd6 0x23144898885178e 0x14ac1db83b90766)))))) (q (q (q (q (q (w 0x1b143558e290d6e 0x2512049c00d0126 0x24f413780bd95be 0x379c6f4422597ba) (w 0x1bac5dc863b0ac6 0x9b2126c44d0d8a 0x9341e4840116f2 0x2ab461c8921048e)) (q (w 0x24f41128949089a 0x89646688f317ba 0x27bc2bc85750f91 0x2bcc56588a90a16) (w 0x3d4085810d020e 0x37a45f4852b0ff2 0x2b7c31e8247127a 0x1ab44a48921089a))) (q (q (w 0x9bc4a282250d56 0x24c43388f31216 0x360c28089001a 0x2722049c3df13c1) (w 0x2420dfc0fd037e 0x74c03140918206 0x74c4dc837900c7 0x8961c6808c83a7)) (q (w 0x9a62ca8d850019 0x2eca1bcc1030e29 0x1a3c52e44bd870e 0x2924287425f84be) (w 0xcac1ed8708898f 0x15ee06b86a90206 0x97a2ddc5090789 0x97e354821b0876)))) (q (q (q (w 0x9fc597832d05e1 0x1762178c7650e32 0x18f41098c370b7e 0x12a4382893105e2) (w 0x10f408080f90352 0x1f2c3e187c7086a 0x35c2858e67098e 0x6a6034844d0152)) (q (w 0x2ed22dfca490fa9 0x18f410a85eb135a 0x11b438c82f10952 0x142c0d487cb0f8e) (w 0x2fcc21e87051256 0x3e408086a9089a 0x2a42bd80690b7e 0x15d46dd41a981ae))) (q (q (w 0x3e45f981a90af2 0x113403485bf0202 0x35c354825f0353 0x23c2178c0a9044a) (w 0x89417885d988ba 0x178638c834485e3 0x178e07e857d098d 0x237445981ed1a39)) (q (w 0x37545e346078c1a 0x2ec431e88b88cbb 0x301432e83c907d6 0x12a4418813f0362) (w 0x1f2c3e38acb0e6e 0x131c07a844d0a16 0x1a42df465f8bc6 0x36ea34bc0d70cc3))))) (q (q (q (q (w 0x14245f986af884e 0x15d434b810101f2 0x181c1ad865f0af2 0x14b403485e304be) (w 0x89406b86a90252 0x181e17886b50d6e 0x7b432fcc050cb9 0x3d445186b187d6)) (q (w 0x210403285bf0bc6 0x181c46088fb03fe 0xbc606b822505e2 0x242412381031ce9) (w 0xecc1dc8afc8c0f 0x1b7655489088db3 0xbc4373c6d90766 0x24a237ec2f11a62))) (q (q (w 0x234381c053070e 0xecc65546fd8dfa 0x3d432f470981a6 0x22942df83eb03da) (w 0x1c2403485e30766 0x1bf46fc8d3100a6 0x34044826905e2 0x113440d844483db)) (q (w 0x2460f6800d0122 0xecc2b683791211 0x1ab400684bd0d5a 0x244698809103da) (w 0x8942bd40918112 0x172c2f087ee85e3 0x86c2e087070c3e 0x35c35482f11256)))) (q (q (q (w 0x1aa40d44379844a 0xde42e280a901ae 0x8940f686ad0d26 0x8942ec8089001a) (w 0x7b4356800d0112 0x15f41ef84b88353 0x3435686e686f3 0x22438181a903da)) (q (w 0x2440f686ad001a 0x24604481a91a62 0x1eec38c87eb1045 0x15bc0df41a98f7e) (w 0x7b61d9891e837f 0x24d40f6838708b9 0x9a435586ad120e 0x9a6048800d0112))) (q (q (w 0xbc604482f10019 0xedc5e382d715c5 0x3f462888bd06e2 0x24d403485bf01ea) (w 0x16fa222c8ed12fe 0x1176453806901fa 0xfb42d88dd51a35 0xa1c66b845d1b8e)) (q (w 0xbc422286c50d6e 0x4a404480d7044a 0xa1e1348091001a 0x2ee40d9856318e1) (w 0xee41f388a5110a 0x1b1448988c519ae 0x340f683b70766 0xbc614382690122)))))))) (q (q (q (q (q (w 0x371c46285b11a35 0x1b1466b845d0766 0x1adc6fc86d9088a 0x9a4048800d05e2) (w 0x14c6fc42f1850e 0x9a4044828705e2 0xcac1ed8364850f 0x7b4178c1030d52)) (q (w 0x14c1dc889d01a6 0x1ab44bf8935048e 0x3404482870d56 0x1f120f6c2690122) (w 0x1fc41a488f10652 0x293c46086a9178e 0x2340d981390e5e 0x3f41dc888301a6))) (q (q (w 0x1b143558cd71146 0x7b44838d3111f6 0x34044809104d2 0x2442bd88f28123) (w 0x6ce044800d044a 0x2adc287845314f1 0x1dc43bb89b30f7a 0x24dc479821b068a)) (q (w 0x224112856d0d52 0x7b6048800d01ae 0x131c22c80591319 0x33ca134c0d70d52) (w 0x69416b858f0986 0x9a407a837b035a 0x2b0c16483fb012a 0x236c4238889189e)))) (q (q (q (w 0x2d2c4a286f503a6 0x23cc34e86c70d9e 0x165419f88cd126e 0x6fc454856d0daa) (w 0x69649f80d7044a 0x2cec44480830b41 0x223439082c91586 0x1d143ed870500c6)) (q (w 0x85410c87370e32 0x1efc509810101f2 0x1b442808bdb0e0e 0x1aa446689370a82) (w 0x2f2041c56d01ae 0x24fc0d280831696 0x248419f88f303da 0x3404482250366))) (q (q (w 0x342c4a240838122 0x33e43ba864f0fd6 0x222456183c1068a 0x1c1c30f81a915ae) (w 0x1b1435488cd0436 0x162c31886d2817b 0x2f6c4548ddb0a82 0x376a0d2c6c5037e)) (q (w 0x6960df81a50ac6 0x36c42ee86050ca9 0x1c1c2bb84a50426 0x162c37586310da6) (w 0x22a46ed83ff0b1a 0x2f449f81a501fa 0x248404189490d8a 0xcfc04888f30366))))) (w 0x3411280d70d52 0x838112 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3456732573873856003056359062939966033562222596),(4,138553096519884),(6,76468469268791667322257432),(7,981897982156128310),(9,119860593524883),(10,6235576015947228176436),(11,6235476935654840655937),(12,17614380564839402603408608075243094040),(14,5131845816783317243881898744930357),(16,631425893818114620358986555549),(18,515044718053547161499015979150),(26,76473819180403598646591638),(27,4624944041178041267704540558975028),(28,761166618121920564),(29,132506184917144),(30,21269940117223320082491742647799644192),(31,125731532258722362635223047),(32,572010483352510495),(34,8194885800189954724827150770577440),(36,128450951049373550557331463),(37,15099961385),(40,89464347867010257324916761),(41,15100870713),(42,59847953106111429574983815),(45,84628054252196339615170567),(49,693275741697817789794676277265),(53,1535758262816096285),(63,386578382959305069783817477890380000296977),(65,5132058728263572603806457866485813),(68,76470793567560950140821568),(69,631425892895399069774387585174),(70,11274756136),(72,76471679011276488199299136),(73,38690312097027455539666975),(76,4503234736435614099234905578946695),(77,37634960758317509148703739606259836072498039373852),(79,76468395468304573601849366),(80,2821343744180241810753128682455294829202047109),(84,1491011),(88,3726494534708589043732),(90,15385134060406556778549),(91,262470492369517728869279481860),(95,448185375248364548366182916148),(96,38690312209626794623172695),(98,14942159953224739758086),(100,316947711304182156519794802713),(103,1148557006153965730),(108,9408965509456150118609),(112,163423802254450952530827460612),(115,6715376022092312485942),(119,139100368535616),(120,15385724025360874143797),(121,1148557009710866622),(135,230051983683180425373696955086250250264600),(136,594265625204806612680134287412),(137,127553549811736),(138,3579064702804680941597),(146,77078356160951921707589732),(147,815249949449183366),(149,97318457368713),(151,35062243366081365715337236),(152,316932297389274585057307394070),(153,77078245480477032680243375),(154,186922882850869),(160,9076667379610643931298),(173,96718788228421268019585049),(174,8412525993376728006676),(175,2150128559605231334346751075393563),(176,2596462900193605457090606491222064),(177,819754098428919829),(178,344384532779050876228927302159652729716757),(179,4503148070659668846165739286274198),(181,3247018800930479292423),(182,9408965512754752110798),(183,96718788372538105765756957),(185,1139536056761712668),(187,1026913079789002789),(188,17114734761),(191,792320314347832162433081090065),(192,1148555360040894670),(193,2109620692288900960889202582781972),(194,548888),(196,1013431975908999321),(198,51081027056884454653435958),(199,92363339276341),(200,626431815870184211650303139860),(201,1148557008301318303),(202,138548129570897),(203,232759024105051534151836311574),(205,855784545856987271),(206,1013416029299327124),(208,6235715655576511996049),(209,202866405654615),(211,810734804546076693),(215,11363649243757330972713),(250,77078355877185558334906518),(251,38689352906871869996204112),(255,9335065917328345809041),(256,231979223440663917566649083371293077455485437705601028),(257,2941281),(258,869287647687991453),(259,144295676136062095571524805776225702428692),(260,7261835529137998185228618292338724),(273,10773132750418941878276),(274,92362802372633),(275,10773389486384832880644),(276,1008928926910218396),(280,26296534905579584440442900),(282,1148518522240098457),(284,71335183677961894102401192),(285,1026915284316102788),(286,1026919682631049348),(294,5172640920947002498001045308235817),(295,262460819745340580137078677510),(297,6494042136800291659911),(299,2941257),(300,1135039057156775977),(301,21270224056089493010815649794511601672),(302,95668787273862),(303,31435797948630804963074068),(305,272378243961112445065431015446),(307,911162558709727164256689332265),(309,106390194929469984315285521),(310,257518127749439373908791050262),(311,1139543209762267200),(312,1135007172259405847),(313,11363716821391442878484),(314,1013430876934627488),(316,229254953140312),(320,454914145738326057),(321,1860047126223667287),(322,396364599655833625),(324,1148555359033942175),(327,70126147164342885991891080),(328,1471314711133827302506517141242968103056126993750039207964),(331,8376949634513436700469024761749545),(332,68915413014325343017140265),(333,792726454156722215),(336,16913203326),(339,1391667816368939033),(340,1134994527540666500),(341,314466089676631050460212944918),(342,102266259734690),(343,39553315465867901123831022353304799648702886199302),(344,462803294968573465383741070605769349963782),(349,287229897654938547940042768404),(350,2576128491667399666091395307945990),(355,131957302001805),(358,257521150100958464220858728473),(359,1612345847780466735),(361,63475357754257671850197139),(362,39880531688090950693433015683187785790),(372,16108085391),(373,71937838568131166416920721),(375,68915449876284992429301785),(376,217903743117086609941379358740),(378,14905446628855839596585),(379,9335079443514820132892),(385,217903743117086608292313219079),(386,837766848812695697),(391,42038944987387231768016062258205753369),(393,1085469776657326242),(394,869296994543485073),(395,1540282755446136863),(399,12101532535099063140420),(400,14130782456952109072432),(403,2150173131189855092604510314684441),(411,6916564149569198489879550831902775),(414,619044376919470616649068347538),(416,1612358493171130455),(417,1319590975911280644),(418,1387139475112755220),(423,16576921686),(428,1550964815474027711112025214176190667858171094790824067095),(429,16510755045),(430,972865490711117959),(431,111527244178577625325051929),(436,56494340006370119309227483889301626886),(439,316941969902780279294546862111),(440,104465886920854),(444,314463369556503812310741278742),(459,8892344074404938121361),(460,8892344074404334141599),(461,314471832406320128970423771156),(462,35062575448027982203641876),(463,139104999022685),(464,15571099801),(466,9408708765239559299225),(468,99517480583325),(472,215421516141055864845348560917),(474,77078356178969069801423023),(482,86811828281751703562175220061578761284497768813068294),(483,138550546129052),(487,287236245105990021276953665556),(490,14905541226988472623148),(496,5152182687586824798578071830839327),(497,869299743725289634),(498,869299742987010207),(503,139101173628980),(504,287231409033718128991000567830),(506,860288145685758111),(507,279805884676444589976407539748),(514,174243349318581647217507659110908426584096),(515,314470925970209835031483506696),(518,2150098843603716468584700197396484),(523,31435797993686594795110436),(526,693273021577870709375000322068),(530,8302034751044501839965),(533,28413003779749663752839193),(534,15302434948),(535,886458763716590463982934351910),(536,99135754568064470842941457),(537,1126035161941229731),(540,484620579123666571062579224671858603958304),(543,15385107032211924385869),(545,13691822212),(549,1139543212447015138),(555,1860043827285901350),(561,79328117748185091750094517903972193423421459556089862),(566,1049438776252465206),(570,1567305453124837404),(571,76775091584778102184861822),(572,15053020595190753755202),(574,923326993851793540),(576,15975456864323064234032),(577,932334193106534532),(579,99136086609457797749088273),(580,986377388634980484),(581,59156568563266547544185103954687098884),(582,1072180899449252581919051669542),(583,77078355521363799410663477),(586,2109588500407713352724677369446408),(588,9335083924579089776692),(589,9334863244897672167445),(590,7969754634501483577489),(591,9335115476717939597481),(595,1112516666678747300),(596,3481959),(597,6752283043033209102486),(600,99135754568064472118321220),(602,9335079421524586995733),(603,194070581051480),(604,232759326963695736315254816790),(605,15237582624165078949967),(607,76473118411324069235687556),(608,15571091608),(611,232759326963668697672845525000),(612,9261373516625682489504),(616,123314603042287727034376258),(619,1139542660072996892),(628,72845418376549429549342860),(634,11400664334043095433264),(636,14631461010),(643,2596435660676373745414097042931732),(646,229252738228249),(649,2596462899286431431994423353262112),(655,227055057428502),(665,2150158273491163012866235582046214),(666,8892357557158488571928),(667,130870905739043096184111142),(669,77078356160951919358345378),(670,316951037030894829750788300829),(671,9408979023552426246306),(674,871548477969045275582340005917),(691,122408425186410819356295234),(692,138550747406448),(701,26599578017222486565134361),(703,15369412777),(713,11437553318590417379350),(715,16510754985),(717,3712052377867605507012696975351830),(718,93694038664126020943290390),(722,31435318328784587556306951),(726,2941269),(727,1400679964231901222),(733,86811828281751704392983284724958942003023720785018886),(735,26599578017205991810170888),(737,1139510221727825944),(742,1112516666678870180),(746,1535775857283883033),(758,8560158541147924627616),(771,450664579688399745864926830617),(779,21270224078383294382401949328417882153),(780,2596366326361438861457985946943496),(781,316951037621231175256127496262),(782,1427420574925851351195776895002644769279483924),(787,154487289995286),(788,32946918338680239438708780),(795,6715330999293802741814),(796,1900727),(802,3579060199205053571103),(804,38387490355314592152240172),(805,980486596373007170792585642030),(806,9408979023553701355727),(810,131957436039342),(811,9372031486712591286446),(813,2596388617443576016455730570068000),(814,9335160492920990523566),(816,26599578017214788104536084),(817,4058752126109195419735),(818,38386973837479376276856861),(828,314466089676631053209595994153),(840,1945622117018779698),(843,26599578017221386248069142),(848,7785350250207089180806),(855,3911115110478472429574),(856,76473634902125591712227478),(865,35062686146505723391639560),(870,556719234295341803844733341544849883586564),(877,89465565527763905669283876),(878,3691844232878324771278199911030804),(886,1148539963052384409),(887,12654934857309879844932),(888,16913301573),(889,1148557008100360354),(895,1751936540138848260),(896,1878064822462644244),(898,1787965337157812228),(899,5132068671074418705631883152359444),(901,1823994134176776196),(902,1842008532686258180),(903,5903665252851260727429),(904,15348267565816536760352),(906,28413003779744716084813846),(907,14093889002893577297999),(908,3547445),(909,8301723966385389895701),(910,1416241615782932043631107450749210249950052372),(911,6235715655576512020613),(913,8302007703608214364295),(914,14499618272979467206722),(915,7969808679346279424133),(916,1612345847780261895),(917,1878054376833458205),(920,16175005865),(922,3514649),(923,3547417),(925,140204713033950),(927,9335061407129567756309),(928,2629917),(929,1283589671649574932),(930,3547421),(931,111225898279995991730692144),(932,250092300902420468911854297110),(933,38689795646745686533742621),(936,125908578394281),(939,1044960464587194392),(943,3449129),(944,125909182259353),(945,2292152472179210990136295862616072),(946,3547433),(949,14942340130748496445506),(950,14905446628856175190060),(953,2531609),(956,3456759796463270525362247087982890508338905092),(957,93997819650032720083730440),(961,3547447),(963,31435687268183406276821014),(969,3547457),(970,54710092132703402162421800),(973,56494542842845254061162640242181898260),(974,3481929),(975,555397317357814417928519976872545196589062),(978,1026900988382969956),(979,2576128491667288936085704660795396),(980,711654513232298005),(981,138548264091780),(982,31332368755881572208935295169275707663138265645062),(983,1080944183911415920),(984,80273342496854),(987,1135000025098764425),(988,15369699497),(990,3514709),(992,1108016912255041711),(994,1148557005482770607),(1000,1139510215822221333),(1002,188022394642454),(1003,2150175607069896720337864199553028),(1006,3023169),(1008,3514721),(1009,38689795628729639025442903),(1012,77078097798411661318832287),(1013,3481957),(1016,169328482099225),(1018,3449191),(1019,9371635123209427206198),(1023,711616023815725079),(1024,9372085499664435781725),(1025,14462814868921438027822),(1026,187473511243814),(1027,1008886589873487968),(1030,869299193432563872),(1031,2941225),(1032,435805977069390284529203339410),(1035,11437553313092724842521),(1036,59485062424631171423160680453444255748),(1037,4685909891719534911517),(1038,9334921796641772290208),(1040,55531175968790),(1043,555399311443214344427040748572495107866656),(1044,11474167581911739138080),(1051,1387138925356941337),(1053,1013398437112299536),(1054,316951037510582239310199111718),(1055,26296534901074886576562205),(1061,126034354072493372568150057),(1065,1878056575856713753),(1070,8892344075504449691793),(1076,140204511576254),(1077,419247152002633911266214393359402937663492),(1082,487301963811341286000979146616945768546308),(1087,8301958157414907936913),(1093,2064473),(1094,419247152002633911266214393359404347064326),(1099,84628054391824970695204872),(1103,15053034108739421585474),(1110,38690312209626794824499287),(1115,107598678058756990325563397),(1119,14093889002892771729467),(1121,1612358493171130438),(1123,84628054247701536751951879),(1125,14093884491595690549279),(1127,8412530547011919970441),(1129,3210026233041367834649),(1131,1878049427688955924),(1135,9076667379610442653865),(1139,287232617000162919006211440648),(1141,572019281593294910),(1147,1387139475112869908),(1152,96718788444595699803684905),(1159,9335178533160573698252),(1164,15089828501747556081668),(1169,38689205319405182567063581),(1170,8855301951524280041616),(1175,106390194929467784755257376),(1180,9408663734191759048854),(1185,1008905282778824725),(1190,5152358512554121880115829651734681),(1192,631425893670432554441829171358),(1194,1080962875139153972),(1195,71780887918211005427820056093351346208),(1196,139653278580805),(1198,1144014365272825887),(1200,824258248953725061),(1202,8302007698110253547529),(1206,76472859994753809337565343),(1212,13208440776058101874726),(1217,7748766872050630666602950733340734),(1222,51177630859696522371364061689178914822),(1224,1612380483202383942),(1226,1612356293946572838),(1230,96718788228417969417609245),(1231,188022998679639),(1232,1540284404780949583),(1233,7748766888976957281346654248435806),(1234,1107989974220185750),(1235,3416421),(1236,3023205),(1237,945894393597824541485775437862),(1239,1387144422915194905),(1240,9076622340864383107224),(1241,3383639),(1242,2810185),(1243,3383607),(1245,26598766355978542729338902),(1246,231981141728482844655400983932343267865469223761395716),(1247,3246933232537425035284),(1248,14093884496544566616126),(1250,544759509646406076895413289100),(1251,2810137),(1253,11437535302542707580950),(1255,1540300898059345990),(1256,28412966773666577981546527),(1257,140204713017564),(1258,1531287651155107860),(1259,1391676062706466836),(1260,3383679),(1261,1080943079768596521),(1262,869296994543542434),(1265,4722938487854835621919),(1266,1062970470419120180),(1267,1067452075250319412),(1268,139104798736604),(1269,316946805458381185385024880657),(1271,8302007698110253547656),(1272,1873557925105778775),(1275,9408979023552627327135),(1279,13208377720715113586735),(1280,3137889),(1281,1661888742619365463),(1282,1544798449768628244),(1283,855784546461016217),(1285,103064173001323283021463560),(1286,32644834507279763644121108),(1287,1148518521434792086),(1288,1148518522240098454),(1289,3416405),(1291,314463369556544345255868309524),(1294,103668968123693699798007840),(1296,3247018805878281642009),(1297,97021019827457707723063328),(1298,12618009843965538787359),(1299,2353026940507877405001653923905544),(1300,119989097627488584571437060),(1301,38689205319405180285083677),(1302,35062058795057287434330132),(1303,3481969),(1304,3837377681477325062185),(1305,2089192),(1306,14093889002892771942487),(1307,12581251468754810495046),(1309,3023207),(1310,15571026103),(1311,2353026940507877405001654595010628),(1312,262470492037476332793191841836),(1313,9076622340864785694855),(1314,1769655),(1315,1148524019664019609),(1317,9408852879870630625310),(1318,111225898279995991730429969),(1319,3416373),(1320,10367592617771425742868),(1321,2793781),(1323,287228687991249170362485997588),(1324,26296719413553269683142687),(1325,9408852908468805558429),(1326,287233524912201908171026235412),(1327,3837319131932114731016),(1328,855784546259771542),(1329,1148522920622260386),(1330,3137857),(1331,17114661080),(1332,26598877040946585889177620),(1333,9334872255945217851413),(1334,725163659089330240),(1337,127554691555464),(1338,3383655),(1339,111528129518700475409891360),(1341,314470925970250367978355417156),(1342,106393626163482031922216992),(1343,140198672515126),(1344,2089176),(1345,9408852906269245431961),(1346,972865490711134341),(1347,1085473625820438688),(1348,689133764974657566),(1349,196819360079910),(1350,316951035850159076251772698656),(1351,53198639728292136364343429),(1352,93696436785893249061896230),(1353,7969754636151019479173),(1354,2109531549725297279084583350173704),(1355,17114595480),(1356,1044931881915957381),(1358,38690312209621296662372414),(1359,3449161),(1360,4685941417467823382590),(1362,16510656681),(1363,1148557009711120606),(1365,2596405950115430896287499463950344),(1366,139100369043618),(1367,626465668597344800981044092980),(1368,129662016957052695440130080),(1369,11363716797751875772452),(1370,100617461989524),(1371,12618144956902229598278),(1372,2793801),(1375,11437260579666835972134),(1376,11437274089915827929119),(1377,139099899183261),(1378,188022327025683),(1379,6235715653377287422097),(1380,74355690229871275607769236),(1381,3514711),(1382,792320314938272089629532815377),(1383,732891939054749636707565772838),(1385,11437553318590417379366),(1386,2015337),(1387,1531277205525930013),(1388,12102005421856097091652),(1389,13023977812529535975456),(1390,35062243361577766087966749),(1391,4685981958661233901655),(1393,8301904124665948029087),(1395,2596435651003860239722608381394964),(1396,106390158108042179981344793),(1397,316951037030912844700194488352),(1398,287231408812213066226511093780),(1399,153824911779835880272710558003357758464008),(1400,232759326963668714167399137302),(1401,3514697),(1403,869291495978688669),(1404,8707908163813707776168),(1405,1139532208941039644),(1406,98966515687445),(1407,38387674854289324141756436),(1408,102767992528881949518528532),(1410,125356405727284),(1411,125356539945014),(1412,15975159621799385645094),(1413,99136086609457797749088264),(1414,12101573072442370629657),(1415,2292179711696774792755624393572369),(1417,17114734821),(1418,886458763938104515254779568166),(1419,99135754527522178591957017),(1420,9408924951217087725728),(1421,1031432078150099056),(1423,21269940112270350741253668589885849632),(1425,886437610318909035447551975476),(1426,2596435660676226135426110861844500),(1427,132506252026009),(1428,4685981949312566108185),(1429,9334921788944721109145),(1432,38386641647448567822131225),(1434,2292152472179210949595652274987028),(1435,1481748054985441300),(1436,93694038668630719478358041),(1438,14093889002891697963059),(1439,9335160487422828232854),(1440,12544308441011490234436),(1441,3481897),(1442,1612349146516611113),(1443,26296719373020321737285652),(1444,217903743633599948705191215126),(1445,9335137994716076212392),(1446,15975132598552018321433),(1447,1144038010678919222),(1448,31060567273402878665893897481685491627932558630933),(1449,864791195288018969),(1450,1148557008301383839),(1451,4989789694795478801905753528647700),(1452,38689205287875585652465693),(1453,1148557009711120574),(1454,6715326459403781218327),(1455,84628054252200188107194373),(1456,316951037621190640108017229841),(1457,1540279456911253511),(1458,97021019827456608211435552),(1459,96718788507646093647151135),(1460,1013430876934242399),(1461,12987016787981905698841),(1462,864783493203697717),(1463,138548934877277),(1464,4685981949864469381142),(1465,12952715316),(1466,869294244757758097),(1467,72845455238512379174199438),(1469,316941969902780275445450670109),(1470,316951037621190640108017164296),(1472,423386197420056601),(1473,720660063086346249),(1474,96718788228417968478093329),(1475,1148524020133937318),(1478,9371635111113523732534),(1479,76471642207855933670211614),(1480,11474397262193998839828),(1481,2596309380212937400788363063328790),(1483,16174735529),(1484,9335160487422828232727),(1485,1531279405153484820),(1486,1878056576125435972),(1487,314463369556566862705524523039),(1488,2292130179586285531538783794831380),(1489,21270224078386015904499766873299623953),(1490,89464679867871187450511385),(1493,15053020599040051101762),(1494,124524082295756912652320816),(1495,732894659248564768110910160904),(1498,262463237744544753136515039236),(1500,1148557009710989502),(1501,7121298995897762578577),(1502,819740904289386517),(1505,62870636662092569238446216),(1507,139101174349986),(1508,6641395372868669702174),(1509,86871620378757),(1510,85772108734599),(1511,72544367589844176610787472),(1512,1148557008100057247),(1513,522468140148506644),(1515,186923755438100),(1516,2810153),(1517,35062317171089653530542100),(1518,16510623897),(1519,106114550349981),(1520,9408965512753745215647),(1521,107901352276055761768742960),(1523,13134604255219359170596),(1526,7969808689242353901701),(1528,8191178623676855869590),(1529,35062686087946832332357640),(1530,9408924951217222000800),(1531,99136086640982995006332945),(1534,8744770121815262077088),(1537,8892199938872273272989),(1538,869295345141809302),(1539,9076667379610442653856),(1540,77077323039681759478480920),(1541,67102393539577835217404049),(1542,15100993689),(1543,31435318328784587556438038),(1545,8855256897381701705751),(1546,188022797303895),(1547,1031423832416747653),(1548,1107986125795221654),(1551,1603338648726970409),(1553,1612349146718314534),(1554,99517749108884),(1555,100066162565253),(1557,38387564160299237917401120),(1560,628947895979253461895951335572),(1562,1148524020133961878),(1563,1612349146718290007),(1564,1148557005482795170),(1565,96718788444595699400908832),(1566,13577380161132121882672),(1567,1612349146718314583),(1568,3023129),(1569,693273021577830176428195479560),(1570,102762974748769977029107732),(1571,38690312137562053356797984),(1572,11437373172956122243091),(1573,11437260579666835742739),(1574,12544308441011691651140),(1578,32039855025573145724076050),(1579,13245379295252918616132),(1580,115457138711697588155244575),(1582,7261974186584418511328205823664160),(1584,693273020434010430175254290440),(1586,1144053405720756252),(1587,1026940575633997924),(1590,1747458235386396716),(1591,33853944744784538091667500),(1593,76775866167871466177216660),(1594,98966516703367),(1595,1612345845901320230),(1599,11437274090465718059055),(1600,138551418593308),(1601,12953493532),(1602,125909115150488),(1603,13134604257418583777348),(1604,564565946586915683115679817876),(1605,1720445434923409502),(1609,99135754527527676284313625),(1610,89464347826474012186419205),(1611,11437373169657520111635),(1612,11363446580124294914068),(1613,13134604256868827963460),(1614,14093889002892771704891),(1615,93693817303195486355972121),(1616,139100368322588),(1617,119860593524822),(1618,21269757464108379263739997547835686920),(1619,16510615704),(1620,4259616578594857141790073091914923799635935276),(1622,13023977846617617973310),(1623,196820165476431),(1624,194070312632407),(1625,108504929485408270180204552),(1627,139648580722783),(1628,89464347826481708969263112),(1629,65591346981561035033682073),(1630,881448370657337264747552546852),(1631,15385107033861393260612),(1633,30527959741671524922630152),(1634,15975456864322661515296),(1635,711654512695975969),(1636,1085473625552068770),(1638,108505778076172456452046886),(1639,21269615559049534883906320337264082952),(1640,125731864331660682236395552),(1641,1144046261780881473),(1642,215421516141055859897210675204),(1644,1868003),(1647,1135039060378656865),(1648,11437508280944943357974),(1649,1148524020133937302),(1650,9334872255941527183414),(1651,2596462902913688519698325548236832),(1652,72845455265533977341075596),(1653,9408965512754818834591),(1654,15033884824),(1655,3456759796463128548495021526298933375638061060),(1656,1842008535035191302),(1658,7674638256168252850309),(1661,14631461015),(1662,17114603673),(1663,1860035030454681622),(1664,77078356084380282144030774),(1665,8412530547011919970436),(1669,13134604260167631282212),(1670,9408979019151762096290),(1672,9224480046622554079378),(1676,54407860691310544421986436),(1677,9408978994412750389408),(1678,9335137974922383736992),(1679,12544308439912180023316),(1680,316941969976585270539126571030),(1681,500916914047738640329096488782097111679042),(1682,38689205319407381657608224),(1684,1013429776952729733),(1685,227055661465687),(1687,911162558709718157058575302673),(1689,1769651),(1690,227055929843750),(1692,1661888742619136038),(1694,21269940117222110898395189689482346528),(1695,972864940955279495),(1697,14093889002892973293630),(1698,9335178533160036696237),(1700,871548476862200096563560718367),(1701,131957436039335),(1702,693273021577870709375000322056),(1703,824256600089026713),(1705,186923755470936),(1706,8302034753247350349977),(1708,1085498367919128657),(1709,9076653868811560534184),(1710,869283799195951249),(1711,15237433991633413005337),(1712,33853944744784538091667493),(1715,139104396026076),(1716,38689205319405182567186464),(1717,9408839382822892593309),(1719,140204712902846),(1720,1008926177124515936),(1721,55531243077652),(1725,262470492037476332790507159556),(1727,139104060407987),(1730,16510615577),(1733,9335178522162974015650),(1736,12987079838376353341469),(1738,1540282755445891094),(1740,8302034753247350333593),(1741,8560113505701406646407),(1742,262463237560108839246212947972),(1743,21270000971880375883730585089565392964),(1744,1387139475112869917),(1746,16175112408),(1748,232759326963709247112526110740),(1749,1499225),(1750,9408979023553700946079),(1751,1031423832416788613),(1752,105565197295772),(1753,2015321),(1754,163423802254450953630540414980),(1755,119687567288493311217205314),(1756,7010587001310781128854),(1757,32039854985039649364393990),(1758,11437373172956055117849),(1759,7969754636150751002769),(1761,77078356133919875562078238),(1762,257518127749439373908791050271),(1764,972865490711109768),(1766,11437260579666835972137),(1768,84628054252211732979302408),(1772,844310169700150290137131425812),(1774,140204511707326),(1775,89465565527763906139070502),(1776,7969808679346682142867),(1778,99135754527531524440793095),(1780,13208364209914352427049),(1781,468429892758462505),(1783,8377402727822808944895961646686246),(1786,21269757543337448693766007643286323225),(1792,9335137994716076343465),(1793,32039965665502439871258630),(1796,188026622509143),(1797,8302039248048468779060),(1799,911162558709718157057434591273),(1801,106115624075313),(1803,12148039828),(1809,972865490711117847),(1810,6715398562085380235401),(1813,9408978994411810865312),(1814,9408699767386824523935),(1816,59243416400319521383055493),(1818,1080962876816883733),(1819,98966516727829),(1820,1026919681288339477),(1822,16322454054790491575328774),(1824,77078356160942575187378334),(1827,445696498848221464792806924311),(1828,62870599701049876713406600),(1833,9335065917327406284959),(1834,1842008533156143110),(1836,871577493332679891421682475038),(1837,549711874266461908909560070291),(1839,824254950418931862),(1840,59485184133944073361881420569929506837),(1841,46246947236024008235532309),(1843,3837346154080910213128),(1848,8302007698110253547668),(1849,100616253898804),(1850,454911946714824726),(1851,15369429161),(1857,106692426456441132325404720),(1858,1144000077460652053),(1859,42207978814357867395904583626981883925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2566788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89406b825f11e5 0x2f60488089001a 0x1ed40d2c9b31829 0x15040d9c5010353) (w 0x12a413985e4837f 0x142c3e587c70e32 0x2d2c4a2863d089a 0x24fc354833f037e)) (q (w 0x35c0448225017a 0x2fca05ec091001a 0x15e42ba85091b76 0x1a5c08080f9017a) (w 0x1aa449b88f300d2 0x224006822501ae 0x198447940bd8122 0x224006822501ae))) (q (q (w 0x3f45c741d38122 0x20c05e81d30206 0x32041c091001a 0x244041890b0fa2) (w 0x224479800d0cc2 0x2cfc49040bd8122 0x3405e80f50206 0x244041890b119a)) (q (w 0x2f62008aac8107 0x14c65341d39772 0x22400681290106 0x7b606b82f08107) (w 0x242c1378b291289 0x24845a9824703da 0x20c35586ad1292 0x224006809111e6)))) (q (q (q (w 0x20e1d98916801b 0x2604044c43b1419 0x2b5c14187b48123 0x184c30883b9112a) (w 0x2504041800d1282 0x198447f41ed801a 0x183c0448981154a 0x2f7443980d70c26)) (q (w 0x24b435888b484d3 0x21cc07a810301fa 0x9a448b426f97ba 0x7b44bb826f0766) (w 0x222134c00d1282 0x21cc44a898101a6 0x14c5ee83b9154a 0x183c13481ed12ee))) (q (q (w 0x7b600689410c26 0x27c405ac6a90169 0x20c30986110c2a 0x25040f686ad125a) (w 0x20e56a800d801a 0x240a0f6c5f30019 0x17bc47e85f70896 0x3bc40d891484d3)) (q (w 0x26240b985f7089a 0x206c26b40ef8d56 0x17dc22684991332 0x9a4077857f0896) (w 0x1a5400685ef0bf6 0x3be0f680830d56 0x112c43b852b12f5 0x3bc3ab86bb0bee))))) (q (q (q (q (w 0x1a5400685ef03da 0x17dc49840ef8106 0xa14495844b02e7 0x7b42f786ad0d2a) (w 0x3be006808301de 0x246a134c3b31229 0x112c1d9826f8bee 0x1a5400685ef04d2)) (q (w 0x3be04181ed01de 0x17bc22585f71289 0x1a5400685f3127e 0xde2006c08301de) (w 0x3342041c32b0216 0x3be2b78a1309c2 0x7b653989dd0525 0x1dfc5a184a90411))) (q (q (w 0x26aa134c32b0436 0x3012139ca7513b2 0x1fa142c1e50236 0x97a03fc17d0102) (w 0x12fc58d40818c02 0x1c105821111ba 0xa1e18e868282fb 0x2f0a178c62d0d05)) (q (w 0x9a46e6430d861a 0xf043278d0c86f3 0x194433d43db9586 0x2d0c36d814e87cf) (w 0x10545328b3c888b 0x3432229c3d3151a 0x1a5457c44598ce6 0x80222ec6050c56)))) (q (q (q (w 0x373463f8c970796 0x1efc10a82190f06 0xe2435485010576 0xd6a100c2470656) (w 0x18bc22c42bb88ba 0xcbc19688748797 0x12961a484598d1e 0x1efc3da871914ea)) (q (w 0x150410a821913aa 0x1b141e586d30e0e 0x23744a98989089a 0x1aa42f780811302) (w 0x2d4225ec00d0712 0x11343f687990f7a 0x264c4ac8c1f01e2 0x35c0c286a91312))) (q (q (w 0x1a8c29c84f8897f 0xf2c5538011041e 0xf2e36286ad0ce6 0x10ca261cdeb1125) (w 0x150426183db0aae 0x12fc36283cb0da6 0x17bc35684bd01ba 0x1922219c63919b2)) (q (w 0x12f637186df079a 0x1a2c3608649186d 0x12a44188c99097a 0x2b2c2a485430e32) (w 0x267c57f87cb0f8e 0x17bc0408953089a 0x1be42b683890d52 0x1e9467a8850897b)))))) (q (q (q (q (q (w 0x13c19d82e103ae 0x53c503837115d6 0x76c08d83fb09f6 0x224c4598b511586) (w 0x1e744c088dd1c72 0x1f0c3e38a1301e2 0x19d433b844d133e 0x1be42b686a90bde)) (q (w 0x35c0c280c30cca 0x340208639097a 0xb8c6ac42e18866 0x13ec1b8859f05ae) (w 0x2d44561811b07f6 0x237471c88931166 0x3c43ce87d91302 0x1f0c3e389b31426))) (q (q (w 0x104170844d133e 0x199425e80d7030a 0x1aa4219856d0df2 0xb8631c85ef001a) (w 0x247c2a083cb13c9 0x336417080370532 0xde2ca86390bde 0x191444980211165)) (q (w 0x24ac36286ab022a 0xe2404088dd1312 0xfe47164021801a 0xda4195892c85c3) (w 0x1ef42588de5068e 0x1fbc3f687990e32 0x86c21d85cf1096 0xf2e35480a90c02)))) (q (q (q (w 0x19145618dad1165 0x23744c4892b1126 0x105c347834687f3 0x1c343df8bab0e32) (w 0x1e642588de506d2 0x10ec1e5884b0c1e 0x1aa405486010436 0xfe21a3c0cd01be)) (q (w 0xe241a389890d56 0x8601080dd001a 0x24ac1b4c44d0cf1 0x18041a3825e8797) (w 0x341c480210796 0x5741d88e748043 0xa6412380190a96 0x242448b80a90c0e))) (q (q (w 0xdc01089150c02 0x225c3d3850a8043 0x284c39b89b3007e 0x282a01bc7bf0f6a) (w 0xbdc4ea8347838e 0x138a1d8c00d0a82 0x11a423a80670922 0x1f4c2268a3108de)) (q (w 0xf2e6f28cf10f66 0x35c06e8799030a 0x180412f843b1096 0xfe600683890cb2) (w 0x223444982c91585 0xfc09f8c99038e 0x1efc50987370e32 0x254c46e89810712))))) (q (q (q (q (w 0x142c08082bc882f 0xd241978c550a22 0x1cbc3968a4f1366 0x1aa40e38547027e) (w 0x18b46bf8374857b 0x1f4c2a8852f18ce 0xe642df80f51232 0x224c56181e107f6)) (q (w 0x140c24b843d057a 0x22cc1d884170a02 0x21c471c8a1700d2 0x25d40928c0d1312) (w 0xfe44c088dd12a6 0x341c486a90d5a 0x212c3cc83ca86eb 0x180412f843b01ba))) (q (q (w 0x2a400683890cb2 0x49212fc02106ea 0xbdc5b441258d56 0x1dc45658da10a16) (w 0x11346e682970f02 0x22cc29581e70bf6 0x15ec1e9808310e2 0x25d419581251312)) (q (w 0xe241ba825f1256 0x297a092c021001a 0x227a12fcbc901fa 0x289c08085791caa) (w 0xa642e08e6717e6 0x1a412f844d14be 0x24341aa8c0d10c6 0x18043528913160a)))) (q (q (q (w 0x31b42e4425f922a 0x41c2a789a70dfe 0x39d466a87f3021a 0x85c10e815d1516) (w 0xa6400c85c1048e 0x180412f89090c0e 0x243448a8b050d4a 0x19640108125122e)) (q (w 0x17041ac40218576 0x18e42f7844d013e 0xd5421d88f511fe 0x21842f9830e813f) (w 0xd5404f88fb181a 0x2adc483409f91ea 0x1134078848f0f86 0x158c0c441258be6))) (q (q (w 0x11a428581e70996 0x29643cc87c31146 0x23ec2f9844d01e2 0xcac5108861024a) (w 0x3421d809f11e2 0x23f204fc08d11de 0x86010809f0576 0x32642a485431951)) (q (w 0x15b41c486a915fe 0xd243468716813f 0x27e1c486a9013e 0x4410782111a21) (w 0x49632a8b5a8023 0x5763698bfd121d 0x342a108c60d14cd 0x15bc6e1421d97c6))))))) (q (q (q (q (q (q (w 0x352c5ad425f8ac6 0x2f441ff8a0f0b1a 0x1b4a14cc6ab0236 0x4d215dc6310abe) (w 0x131a09ac429146e 0x18a202cc10100b2 0xbde13386690926 0x1292187c7910835)) (q (w 0x12a464c8503087a 0x1f0c3e387191426 0x17ec226899f0f96 0xd66354898b12b6) (w 0xdd60ea8069199d 0x1f2c31487191931 0x267c31f85490a86 0xdd40c280810fc6))) (q (q (w 0x19bc00684db0df6 0x1bec17e81a30ce2 0x63c1ac860309b6 0xf246e641a3801a) (w 0x36ea1acc5fb049a 0x18ec29785eb0492 0xff468684cd1c82 0x70c56183c10b42)) (q (w 0xd6449882991172 0x12a43ec8b5109f6 0x26cc3c18a130f3a 0x267c3e587c30f8e) (w 0x226435585fb089a 0x23944c589991c6a 0x3742ca86a9001a 0xa6606b8185019a)))) (q (q (q (w 0x11344cf84fb0ddd 0x1bec1acc4db0fc6 0x68c14c860306eb 0x22620d1c00d031e) (w 0x100408a87e90782 0x22e43558d6f1262 0x34472899904be 0x275208ac56f0ac6)) (q (w 0x1e4c50984190b32 0xf2413388151016 0x97e5538d6f0c76 0xa6613384811029) (w 0x140a1d8c1d51669 0xcdc0b58b490a66 0x1134354832b048e 0x46c5f88ac28797))) (q (q (w 0x76c1e583f9926a 0x32dc22683b110f6 0x23b44b18993113a 0x180c2b2856b0ac6) (w 0x63c37d84db16b2 0x1aac12f43cb801a 0x158c0c786a90796 0xbf437d84db0c06)) (q (w 0x33c43cf425f801a 0x1aa4195833702d6 0xfe406b8185019a 0x227465b887b03b6) (w 0x340c788ed1326 0x35c2b2856b0ac6 0x18ec1e482988797 0xf2c3558aa71ade))))) (q (q (q (q (w 0x1bec17e8b5904be 0x158c08a860309b6 0x456006818f0346 0xbe431f832d1481) (w 0x19c433383490592 0x1c64517861f1586 0x150c3e587c70da6 0x17dc1ac85410a92)) (q (w 0x63c35487e3133e 0x1b1447a88c111fe 0x1bec26d8b591106 0xb9c56141a3801a) (w 0x97e2b18aa71ade 0x1aac5ac88830346 0x240c48384db0df6 0x45600681151182))) (q (q (w 0x16f20d1c4a3121d 0x21ec44e852b03e6 0x35c06e85410996 0x86c0408a3107ee) (w 0xa66301898912b2 0x1c6464c80591119 0x1aa4226850b0f96 0x24d4195834880b3)) (q (w 0x1c6402c887b181a 0x258c354850b0f96 0x2fc21e5c44d1326 0x24d445e80f503c2) (w 0x1a42bd83270b7e 0xb241e585631326 0x4544bf88ed1586 0x36621fbc00d031e)))) (q (q (q (w 0x158c1fb887b0a56 0x157456182c90796 0x63c08a897f11da 0x12a42f543f7801a) (w 0xf2c3e386410486 0xf2e22686030a16 0x90c3978a4f1319 0x16fc5d0813f0202)) (q (w 0xfe617e8069038e 0x20fc10084251179 0x14ac5a7899312c6 0xf2c2b183f910f6) (w 0x258c35483f7113a 0xa642e282fd1326 0x63c4cc811512fe 0x1d946ef4299801a))) (q (q (w 0x3d43e581510797 0x91c2b18af10a16 0x157449a85b70656 0x22742958c0d03e6) (w 0x30c06b80dd10f6 0x180c17e844d0532 0x340c7899912fe 0x36a443b4299822a)) (q (w 0x24c46808c0d0ac6 0x15740c988b9145a 0x23944bd89851586 0x9f21fbc6a9001a) (w 0xb24446805d0492 0x1d9438c8c991586 0x142a20bc6a90f96 0x25dc226841704be)))))) (q (q (q (q (q (w 0x97e355894f11b2 0x21c445985631b51 0x11ec29581930302 0x23744878a671586) (w 0x1574362800d0c1a 0x36a45aa88a0884b 0x3442f8b811192 0x22ac45a80588867)) (q (w 0x105c28540599b52 0x1640c28873089a 0x10cc56182c90326 0x16600682fd0c06) (w 0x160400984f90679 0x296c13a89510ba2 0x14ac60681f314ce 0xeb42ae86d30d56))) (q (q (w 0x2b0a009c6c50576 0x60417384850022 0x1642b18aa71ade 0xbf412f84250026) (w 0x1b1420583f70c06 0x340c780810d56 0x368421e84588023 0x1c6446b84a91932)) (q (w 0x1663e587c30f8e 0x11ec24285611b15 0x2a9c6b7818105ce 0x113402c850b0ac6) (w 0x23644bb88910c06 0x1aac362897b129e 0x22e420e887684bf 0x1efc5aa8c0d0e6e)))) (q (q (q (w 0x150410089d51262 0x2a9c6b782e71b16 0x113402c850b0ac6 0x262c4ad88990bf6) (w 0x1b14354800d11ca 0x492100c0810d56 0x6fc6c5412581e6 0x6fe36286a90866)) (q (w 0x275446485411b15 0x1f0c3c18a131b9a 0x3034226850b0f96 0x1aa409283c9037e) (w 0x36c412f86ab0d8a 0x27520dfc00d0816 0xf0a19ec6a91bb2 0x1b146a283f78726))) (q (q (w 0x105c2a0833c882f 0x35bc0c0863b08f6 0x180c0df8563154e 0x102c008825f0402) (w 0x1aac362800d031e 0x24a41fe8ac28023 0x6fe46c83c91b9a 0x133c04dcdbb0135)) (q (w 0x1b4c124861f0cd6 0x18ec29785570bd6 0x6fc0798b5b1ae2 0x12a451789750576) (w 0x1f1c4d9878301e2 0x1b1435487cb0f86 0xbf430189770d56 0x6fe226800d12f6))))) (q (q (q (q (w 0x2a9c0c086531585 0x23640df8c150ac6 0x33406e86ab0d8a 0x30220c0c0d7030a) (w 0x6fe3558d6f01e6 0xf2453189d102c5 0x3c471c82bb037e 0x1b141e08c150f86)) (q (w 0xed2078c0d710be 0x64c0d380f10ac6 0x1b1471a849b0c06 0x3c60c080d70d56) (w 0x3c429580130421 0x340c7840b0302 0x36455340f18022 0x21f406cc5891506))) (q (q (w 0x1134443832b14b2 0x38dc448852b181a 0x1aac00880dd01e2 0x340c782990d8a) (w 0xc9c2154011822a 0x64c43088a301e3 0x342058ac30026 0x58e47d88c111fe)) (q (w 0x3446980f11495 0x228a078c8fb11fe 0x30344788a2d01b2 0x220c07888610a56) (w 0x17dc0c888fd02c6 0x240c354800d089a 0x1aac362811511f6 0x1b4a06cc011120e)))) (q (q (q (w 0x4c0ae40f18346 0x220c29581f30aba 0x36406b80dd10c2 0x4448388fb0d8a) (w 0x46006840b022a 0x22b2009c61f1c1d 0xb2404f40d98c06 0x2b2c38c88311586)) (q (w 0x262c226899f0f96 0x4d406c856d11ca 0x36444c409f801a 0x346698665013e) (w 0x326417b409f8daa 0x1efc3dd8719145e 0xe54503411585fa 0x1b4c31983c307ea))) (q (q (w 0xf2419089c0826b 0x4d434e86bd140e 0x15040ba83f910de 0x22c408a89d50f36) (w 0x15f42bc85751252 0xbf431e80c10c3a 0x23644bb89750c06 0x334c04f897b129e)) (q (w 0x4436a86a90816 0x27e006818f0102 0x4d603481c70c31 0xcac1e984f51b41) (w 0x4d44388c0d1256 0x224c4c282fd0dee 0x235c15e89d4826b 0x71c09f872f1426)))))))) (q (q (q (q (q (q (q (w 0x256c44c887700d2 0x1e6a0b1c6a91316 0x6062bc8575022a 0x15443b885750349) (w 0xdc3e789d5131a 0x3e421b843d0e0a 0xb242df8bf30202 0x2b0c2fd844d00d2)) (q (w 0x23944c5895b10ee 0xf1201bc1750d52 0x280c61e41918202 0x3020d1c6110c26) (w 0x340d2c6f70c06 0xfc2dd813a837f 0x1e6c3df8a130e6e 0x10a42138bf2807f))) (q (q (w 0x6fc2bc8575007e 0x5d42ca86a900d2 0x3417e86f70346 0x604060403f8c06) (w 0x68c01f81850c7a 0xdc30182fd0dee 0x5d404086a9001a 0x14dc3e540378b2a)) (q (w 0x24c460a832b048e 0x16dc2b181a5007f 0xdc2958c0d03e6 0x1aba01bc00d0aba) (w 0x81c5f9810101f2 0x1134354800d00d2 0x29d44c8837a8303 0x19a41568809072a)))) (q (q (q (w 0x1b4c6c5861f0c66 0x18cc15f85da834b 0x69434d86c9055a 0x1ab421a80f51b62) (w 0x16443285030faa 0x217c42c861d022a 0x15d42a08181030a 0x18f4060833d0af2)) (q (w 0xbf437b81a3089a 0x3420581630c06 0x368202cc0810d52 0x113419582970ee2) (w 0x58e44c89310bf6 0x4520c0c32b1b41 0x276425d863d146a 0x4a40c280810f6a))) (q (q (w 0x45600686f70c06 0x158c2be8d55114d 0x27542a080c10c3a 0xbf437b81a3022a) (w 0x30340c281630c06 0x4d402c81290a56 0x20404f8595006e 0x44006818f0d52)) (q (w 0x166226861a806f 0x113c6f289b5156d 0x150c53d847919e2 0x16602c84fb0a92) (w 0x27e71a80d91285 0x1b43d786a105a5 0x2d4427d829100e6 0x76c509879d029e))))) (q (q (q (q (w 0x22e43e187c70236 0x17ec226899f007e 0x25ec44c856d0082 0x63c35488e51316) (w 0x35c0c280dd0186 0x16206cc6d519a6 0xbf40d180d7030a 0x17aa02cc603001a)) (q (w 0x38f402180571966 0xd5408d859b1cc6 0x113417e860301ae 0x5ac04d41158c7a) (w 0x24a419582970137 0x15e42ba88b1022a 0x16422680c10afa 0x36430182fd0346))) (q (q (w 0x63c3548cd3013e 0x37400886d5001a 0xdc06b8185019a 0xa5c7308cfe80b3) (w 0x132c133880914ea 0x15f40d381e10b72 0x113431e80c10ac6 0x38dc30186f70aba)) (q (w 0x27e06b800d1c6a 0xfc2ae81f316d1 0x158c060403f9132 0x14ac2ae81f30b6e) (w 0x366301800d0dee 0xa5c2bc85750135 0x221c22680c10656 0xbf437b81a301b2)))) (q (q (q (w 0x14ac606803f0c06 0x61402c8595013e 0xdc06b80dd019a 0x44006818f0d52) (w 0x21840c88206806f 0x15d430e88f1181a 0x22b406088fb0af2 0x23fc354844d0bee)) (q (w 0xdc48186f711ea 0x366201fc00d0022 0x23ec2b1852b0aba 0x220c2fb88ad0182) (w 0xfc06b80dd10c2 0x4401b89030dee 0x10dc3144011801a 0x1e7451784690ce2))) (q (q (w 0x12ec3218bac806f 0x4c4f2403f899e 0x1f8c3e38541145e 0x1bec26d86030a16) (w 0x29d46f44013889a 0xffc13389091012 0x2a9c6b788a50c76 0x113400985630ade)) (q (w 0x136c48f86ab0c06 0x391a009c00d0df6 0x1a436e85bf06aa 0x16467e886280b3) (w 0x244c0298913123e 0x44477891b0026 0x4c48d40598042 0x3f43138d4c8027)))))) (q (q (q (q (q (w 0x1a45618193114a 0x231400688631c6e 0x4c489805319fa 0x44477891f00b2) (w 0x180c08840138042 0x156470540599236 0x79c29585bd0312 0x11bc12b8b228137)) (q (w 0x3e41e28dbb0d0e 0x245c03485bf0202 0x113448d8603121a 0x37a451d8266813f) (w 0x303404d89090996 0x132c1af82668137 0x38dc0f5855d0b72 0x218c5b0809f1086))) (q (q (w 0x15f42ba88a50136 0x255422680c10ac6 0xfc02c891300a6 0x180c17e80130dee) (w 0x34008891b11de 0x288c20d40118042 0xd22010c1d70027 0x16619583d309ea)) (q (w 0x4aa04dc10d0605 0xcd46d7409f85ae 0x44608d863681b3 0x38208ac3891931) (w 0x180460f40e1830a 0x4d61c38b388257 0x22da0b1c1851b69 0x83c4d841918d4a)))) (q (q (q (w 0x69e37d8acc834b 0x1b0a0dfce171591 0x149c42942018d4a 0x83e28b839a840f) (w 0x22a005c00b0131 0x75c587408b83c2 0x2de21480b68133 0x169207dc0fb1375)) (q (w 0x181422541e1821a 0x95e1bf82688423 0x297212fce171861 0x1aa406442698d4a) (w 0x1161c180448193 0x1f8a148c5170555 0x17dc06042978a3a 0xa6629085be8183))) (q (q (w 0x101a155c6f91745 0x17c410e42bd899e 0x1661be8058843b 0x37d2104c21b0411) (w 0xe0c12d42d7871e 0x1e00380a084b7 0x3732050c5f3187d 0x10ec14042f786fe)) (q (w 0x2e242800a8503 0x2b7a181c0e31cb5 0xdfc10443218a3a 0x1e0ee80068413) (w 0x1d2a193c0691885 0x50c0d2433d8df6 0x30e41aa8e7314fe 0x2a043e28d5b07fe))))) (q (q (q (q (w 0x69619a86ad067e 0x2fcc3da82651a69 0xd7e3528bd71ae6 0x17ec226898912b2) (w 0xe565cc82988713 0x23b443d838f00d2 0x1fdc59f439b8d5a 0x241c1c4839b01b2)) (q (w 0xd5435681a511da 0xa621cdc011001a 0x8421dac0690206 0x1f62108c35b0d2a) (w 0x27542d4868708ae 0xefc44e81cf0a96 0x25fc66984db066e 0x17ec22682471326))) (q (q (w 0xe2400682111332 0x22f44b2827c87f3 0x1efc07a810b0eca 0x17ec12389d517a6) (w 0xf82203c3b510f6 0x11da1f0c93512ba 0x1b4c13a85b70c62 0x2d241a88e2284eb)) (q (w 0x101c22186890bb6 0x9d42a086d10ab2 0xf8445e81e717da 0x14ac34986950d32) (w 0x266417e83f917ba 0xe241da887b0422 0x91c1c1844d0bf6 0x2a40068907126a)))) (q (q (q (w 0xe260e9895084eb 0x152c2e143f98ac6 0x158c0e988a2880f 0x1acc302892a882f) (w 0x339429689310502 0x4a422685950762 0xa021d8c00d071e 0x16240e9441d8a82)) (q (w 0x229c1d88929084b 0xe3c034829901fa 0xec646486ab001a 0x1bec1d583f9052d) (w 0x24a4672828108da 0xec44328cfd1466 0x1aac006840b1192 0xec41c183b48763))) (q (q (w 0x2f445943f9801a 0x20145eb442791ba 0x1bec26d865a8853 0x220447281cf05fa) (w 0x10ce37d82968857 0x100455388b90ac6 0xefc2158aad05ce 0x220405e887c8857)) (q (w 0x2c4c1df842b0a96 0xf24136810b084e 0x341c186ab049a 0x91c21485fb089a) (w 0x109e1e88dc4817b 0x217c437842510b5 0x18ec2548de88857 0x30545ad87c70887))))))) (q (q (q (q (q (q (w 0x74c55685630802 0x10ac67e88d91162 0x11342fd80bd084e 0x341d883f9048e) (w 0x220a05ec2750d56 0xec65a381c7077e 0x31ba1fcc08d001a 0xad42b5856509a6)) (q (w 0xf3c1ce83370112 0x1a945eb85c11ae6 0xa5c1b78416866f 0x1bec1df88830a96) (w 0xcdc47e8b131206 0x33f451988fb0bde 0x230422683f910c2 0x1aac05e88ff11e2))) (q (q (w 0x341cd80a904ea 0x83455640bd8022 0x9d607a8c1906ee 0xcde17d87930821) (w 0x20f4419868f1611 0x2a521b7c63d1a86 0xa620e5c1cb05f6 0x9d6356833504ea)) (q (w 0x24ac58386a517e5 0x11342fd82110737 0x1a4006838f04ea 0xd1e1a38bd684eb) (w 0xe5635688e50729 0x8fc3d0876500a1 0x404357837708de 0xa642ba80f501f2)))) (q (q (q (w 0xaf40d1844d0182 0x17bc1ca82fd0dee 0x1a435683350c72 0x14613a800d071e) (w 0x11bc34382830f2d 0x3e408086af078a 0x30414c863d0aea 0x180c37b82bd089a)) (q (w 0x144054892d1262 0x341c7806904ea 0x146006838f076a 0x9d66b982650851) (w 0x25d444986f90a79 0xa0c21d835e8507 0x18e42f783bf089a 0x399a15ec211001a))) (q (q (w 0x2c1c2b6860104ea 0x84415e89291256 0x21dc2fd8320857b 0x15b4491435f90de) (w 0x1b54669897b1132 0x2ab2190c321072b 0x15f4458839d9a9e 0x180c19088d90182)) (q (w 0xcd41af83bf072a 0x1b5402882bd19a6 0x15b40604321801a 0x1b5466989311252) (w 0xaf419083b5801a 0x9d42268bf28643 0x844438843b0d4a 0x3d411f8b70878b))))) (q (q (q (q (w 0x2ab41fa8c1906e6 0x15f442d83cf877a 0xf1443b86f70182 0x303431c885f0bde) (w 0x14400686ad066a 0x9d41cd43c58642 0x17bc32c821108da 0x2c2414275889a)) (q (w 0x15640a9800f01ca 0x2fb42db81110aa6 0x158c2be88a703ce 0x9d449886f70182) (w 0x14ac34c83bf0d76 0xf14464886517ba 0x3e028800d0642 0x91c22684290505))) (q (q (w 0x9d60068211077e 0xc8626a80611af5 0x284c37086850a05 0x104c3c4878b13b2) (w 0xf161b4897a8737 0xe6a1fcc3690019 0x2dc42ba81070d5e 0x91c0f08a9d0c7a)) (q (w 0x180c01f81a30737 0x9d466983c505fa 0x3400783d30daa 0x1a3c1328a9084eb) (w 0x11e424980890b9e 0x2fcc23480610e1a 0x1e0c35286010876 0x1eec3f5879d0f7e)))) (q (q (q (w 0x91c214426597ae 0x113413243c590e2 0x326c60a85750af2 0x26cc3f58c4916c6) (w 0x1efc3da87bb0f06 0xf4c21d86a517ae 0x72c4284265801a 0x15c07287a51a7e)) (q (w 0x79c4f7815317da 0x109c13688b301ea 0x9944498247089a 0xefc34c86bb0bde) (w 0x6141e28bdd0a56 0x3c13a800d07a6 0xe6a0e5c21100a2 0x180c17e86f7007e))) (q (q (w 0x9961e9887310ee 0x1f2c07a83cb13dd 0x113460a871505aa 0x3021cdc355048e) (w 0xe6e1e9839b0dee 0x2b620d1c1a31315 0x150467085b50a12 0x68c35784ff0a06)) (q (w 0x284c54f8c4916c6 0x1e2c3c689b71366 0x68e2b184130f12 0x17ac0ab86af18ad) (w 0x7840f380f5020e 0x22e41318247089a 0x68c37b86d71316 0xe6c2be85750af2)))))) (q (q (q (q (q (w 0x3943d7439b87a6 0xb5407a8d3f02a6 0x1c9c123844d04da 0xe6c17e89db03f6) (w 0x99429586bb0bde 0xd541e982750396 0x3e028800d001e 0x72e00683bf0729)) (q (w 0x236445883350739 0x3042b6857d1252 0xaf4669835f0396 0x144007838300a6) (w 0x23f2007c6d5001a 0x240c509821117ae 0x1be44cf80c10f86 0xdca028c00d0ada))) (q (q (w 0x10a411f83bd07ea 0xcd435688c111fa 0x8441e789028397 0x218450b88a30396) (w 0xcd402888fb181a 0x23400688f10d5a 0x1420e5c00f1182 0x2341d84051801e)) (q (w 0x3c226800d0396 0x31241a1822284cb 0x6c0448783056a 0x35cc2e08bf30f7e) (w 0x113421d86a517ae 0x1b43ca408983c2 0x27bc5f681531082 0x68c07a81e70602)))) (q (q (q (w 0x278c2ba82631146 0x240c37b80c10c7a 0x2a8404488fd0422 0x2f7435d86990bde) (w 0x23ec13288610a56 0x23d40e583d300a2 0xcfc05e800f011a 0x2b0a007c00d0022)) (q (w 0x1a42028c4ab053a 0x1c743c186150c26 0xcac3548b811b7a 0xa441aa80a907a6) (w 0x242044c3850206 0x24600b860f0c26 0x17bc05ecc9b002d 0x72e4c080168347))) (q (q (w 0x264c111c5f3002d 0x3c0068a3304cb 0x2f5c3dd87eb0346 0x3c006843b0d4a) (w 0x8442fb89988347 0x5c519898904eb 0xad60d1800f001a 0xad615a8a331325)) (q (w 0xad42f786090395 0x68e007800d0346 0x72e0e88065027d 0x1a0a15ac2230019) (w 0xa1a15ec49f060e 0x1cc40b9428789e2 0x84449842d5947a 0xad431c892b0bee))))) (q (q (q (q (w 0x24b215ac00d002e 0x24215ac2b50c72 0x140a048c5ef0c12 0x1f2c232878319c2) (w 0x175408187d50532 0x2241e989170072 0x3404882b5070a 0x1be406089848113)) (q (w 0x24ac4ba8b970ada 0x22e408d80508533 0x1f6428184611a92 0x30543e189b31426) (w 0x1aa42b6820f1132 0x24424c817d12f6 0x3436a821119a6 0xb5429682990bee))) (q (q (w 0x5cc00685f30122 0x17cc00682990422 0x144295811280a3 0x224006809105aa) (w 0x262c56f897680a3 0x21cc4968b97181a 0x2240068051002e 0x1fac2f980bc80a3)) (q (w 0x10ec3528bd70f76 0x41c15740bd801a 0x1aa425c87cb02d6 0x1be44e7832b06fa) (w 0x84429a89150ada 0x341e9818504c2 0x2b4c2ef86e48227 0x1f2c56587831062)))) (q (q (q (w 0x246c4bd856d139e 0x1b54226811319a6 0x2f4006805107a6 0x3c0d185f70112) (w 0x1be44158c8a8227 0x245c4bb80b50ada 0x44c00b86150c26 0x3c0d18051001a)) (q (w 0x38042a089d4816b 0x26fc3bb84350f7a 0xcac1be86a90692 0x34431887110ee) (w 0x21cc00b85f30bee 0x22402880b50742 0x3400780910346 0x2624132800c80a3))) (q (q (w 0x11341df82828113 0x28cc2bf8089017a 0x8c205ac00d0122 0x24ac4388893070a) (w 0x18e41d083bf017a 0x244028857f016a 0xbda007c00d001e 0x2d0c10440519722)) (q (w 0x1dc43ba832b14ea 0x3e28c800e8123 0x59a05ac37d0105 0x1ed205ec3f51816) (w 0x11ba089c7bf091a 0x59e30184690642 0x4e20b9c5f904ed 0x1bec6b4417d838e))))))))) (q (q (q (q (q (q (q (q (w 0x1abc28141a389b6 0x5ee3a0817a841f 0x2902118c2ed0535 0x335414842658d7e) (w 0x3540548887113a 0x15d4287428381a6 0x1e0421f8acb016e 0x17d413683670efa)) (q (w 0x11e205bc6a5048e 0x9b65d584d1080a 0x2d2214dc6cd1ca9 0xabe08182cd0d1e) (w 0x102c5a983bf0505 0x104a141c00d067e 0xad61b389b70f12 0xb3628d851710dd))) (q (q (w 0x26cc2a187d9104d 0x9b216ac50f1a42 0x9b616a856b0aca 0x75406a85ff0536) (w 0xa6e17e8103018e 0x1f2c72a8737118d 0xb56081850f05aa 0x2192183c2471ce9)) (q (w 0xa0c430887b06d2 0x14b452282cd001a 0x3c16680110e7e 0xb3641089888507) (w 0x1f646c888211125 0xd6c166850f1366 0x97c07a8ab50426 0xb36356800d0816)))) (q (q (q (w 0x3a1c3a580d91311 0xefc205899918ca 0x2262190c0c31c2e 0x364472c8d4909b6) (w 0xc8428789b30fb2 0xefc65b82cd19a6 0x102c12f811b01ea 0xb3606186ad001a)) (q (w 0x15f41eb874912e9 0x201c45881b701b2 0x46c166897f1122 0x97c07a8117023a) (w 0x34008840b077e 0xa0c356800f0186 0x26244008280859b 0x1d2c63243218422))) (q (q (w 0x1d8a1a1c00d1312 0x58c030844d048e 0xe0c19f812902ea 0xda0b1c935021a) (w 0x159428487df0c4a 0x16a458f8db70ad6 0x73c2a587050346 0x17140b1889d01b6)) (q (w 0x614057810d0686 0x136c49a89930252 0x3448382fd0c06 0x16a428f87d8806f) (w 0xefc44e81cf0a96 0x334c4cc84db006e 0x146400689070642 0x58e6728280806f))))) (q (q (q (q (w 0x341b483219256 0x118a1a1c2110a32 0x23f4086843b0be6 0x2bc1a188ff11e2) (w 0xcfc28c8129030a 0xa421a1c2110ada 0xd7e00683210706 0xd7c046829111e1)) (q (w 0x146400682110686 0xfe428c83b48523 0x30448143438a32 0x15b437c82910686) (w 0xde28c800d006e 0xa040f08aa11c05 0x25d444882918bf6 0x4a40c28211077e))) (q (q (w 0x146400683d312ee 0x113412389788687 0xbf4209878914ea 0x25ec669835f8c06) (w 0x24a41e983830686 0xb3401b88fb12fe 0xa0c28c800d0022 0x26dc6f74037801e)) (q (w 0x29140b1846c8507 0x58e32c852d14ce 0x2202166c00509f1 0x21c21a1c85f01a6) (w 0x224a1b4c4070502 0xda40698103060e 0x58e28b8163077e 0xefc5de83431871)))) (q (q (q (w 0x29d431d8b44860f 0x11420087890dd6 0x73c37d870b155a 0x216443b885b01b6) (w 0x42c086887310e2 0x3436280af0206 0xd5405486ab0a2e 0x1bec14d40458686)) (q (w 0x34c44a88931132 0x2be1aa80a90a2e 0x35bc12283c90569 0x348413685630e1a) (w 0x73c37d82fd0bfe 0x216443b80db0196 0xe0c439840710e2 0xd540548517001a))) (q (q (w 0xc1c1df8045015e 0x11628b800d02c6 0x145c0088a6b001d 0x15bc0e987a8815f) (w 0x36e1a186ab0ac6 0x225444c86fb05a9 0x58e28b81d501a6 0x216443b81cf0345)) (q (w 0x2bc1df80db02c6 0x11458981a50152 0x145c008800d001e 0x7c00c4045806e) (w 0x61444a889319aa 0x7e28b8d248033 0x22cc057c54b0501 0xcfc28b810b0032)))))) (q (q (q (q (q (w 0x8ec29c82cc8033 0x12e419483530d46 0x1bac2b183c90032 0x2ab46d6864f12a2) (w 0xc8466c8383077e 0x3420586c5077a 0x1ad42f781290a2e 0x30c70b8c390d56)) (q (w 0x385c55640198756 0x1ad400c860c81b7 0x1aac1c440198d56 0x3394219893082c7) (w 0x9320d1c517001a 0xdd460941d38d56 0x74c20087150a2e 0x58c2b181a30706))) (q (q (w 0x2c4c1d58aad1872 0x1ad470b85ef0032 0x102c00780c3008a 0x1aac28b8011001a) (w 0x36b43064019806e 0x1ed44d98a251146 0xefc441854b1aa6 0x30e447e88f101b6)) (q (w 0xd62022c8c10a2e 0x30e437d81630ac6 0x11458989030756 0x6446086b50bde) (w 0x102c00780c30d56 0xdc28b8011001a 0x13845b281a68033 0x1004099404583ae)))) (q (q (q (w 0x1a1c2f440db8b1a 0x1f1c22186ea8267 0x158c4588c150802 0x2ab42268163084e) (w 0x1ad42f782470756 0x4420581a51252 0x23ec46c86c5001a 0x36cc01b80190d56)) (q (w 0x21c200cc0370d56 0x8fc73a8037896a 0x3d45e583f506e6 0x39cc6398c250476) (w 0x30c3568335156a 0x2ef4008833f001e 0x58e0078011077e 0x55411d81e7184d))) (q (q (w 0x233c1a98c2502b2 0x14ac60686b70d32 0x74e13c878a8347 0x8ee43080d31105) (w 0x40c44a80b71125 0x2de06a80d3018e 0x31e37b82fd0c2d 0x21cc438829110b1)) (q (w 0x3a141e9823b016e 0x68c0b183550152 0x14c00780c3077e 0x2de008800d0032) (w 0xbf467f875b04fd 0x34c0348899089a 0x15d4357816681ab 0x30401f82490f2e))))) (q (q (q (q (w 0x1bdc17e8b7119fe 0x216443b80cb089a 0x3d406a818510e6 0x31cc1ad82130bde) (w 0x2ef43568ab50c72 0xefc1a18e850476 0xfe00680530186 0x32e123844d055d)) (q (w 0x303a06ac4e70b71 0x40c0b1c2470bf6 0xd7a0b3c00d07a6 0x59c10888770dee) (w 0xefc742823b07a6 0x64029800f007e 0xfe05b8011001a 0x229c0f3811102a5))) (q (q (w 0x11b45c680c10afa 0x14ac35d8c0d126a 0x26cc70481528223 0x9dc45e875b03ce) (w 0x266412382fd07c2 0x17bc2958053120e 0x276c37b8b7c82cf 0x79c0fd883b1826)) (q (w 0x42c0aa815300ae 0xf4c061816301ea 0x228c07a8e708347 0x1bdc31e89e304c6) (w 0x59c1e981a31206 0x305c1a982130222 0x1aec10886990bde 0xfc2958c0d0d6e)))) (q (q (q (w 0x3c06180b70b8a 0x44006801900a6 0x2de3c88410807f 0x1ea41e8810b02c5) (w 0xd0c11d8bbd084a 0x33f435583bf001a 0x3c008803f034a 0x10ba008c5190032)) (q (w 0x1f2c3e387830952 0x245c2f980388033 0x21cc111403f8022 0x38e401f80d70223) (w 0xfe0068011001e 0xfa0b3c3390609 0x38e201fc011190a 0x4448b80390be6))) (q (q (w 0xaf20d1c00f01ae 0x17142ae8e3513ce 0x17dc71b88c51586 0x245c01c85ef0346) (w 0x3c01f801101ae 0x44088800c8347 0x18ac15e41118346 0x6942fb8e34834b)) (q (w 0x17bc08888711586 0x68c42f8873002e 0x44006803f0aba 0xfe28c800f1c6e) (w 0x264c0448275002d 0x123c4c04111801a 0x28cc55285ef002e 0x4400681110d56))))))) (q (q (q (q (q (q (w 0x24c410882988223 0x39c00b80c10be6 0x18e4494892d0ada 0x5944c540e7801a) (w 0x1824305818d0532 0x98400780e70bde 0x440068129030a 0x5963d68ab681cf)) (q (w 0x5ac1e989750df2 0x22d20c6c37d0656 0x5c00e889503b6 0x3400880c30be6) (w 0x25ea00ec00f01ba 0xcac0b583d302ca 0x59636a8cd306fa 0x2a742fb8977021d))) (q (q (w 0x844669816511d6 0x984226801d031a 0x33409481850022 0xf4c36a86a9001e) (w 0x34073837d0106 0x245200ec111007e 0xe413782110be6 0x76008801d122e)) (q (w 0x37400b8afb1299 0x2abc2f786090d26 0x14ac1d086b719fa 0x3400e8595164e) (w 0x1464008803f001e 0x73c2a5801e803b 0x224c2f98014803f 0x1be42b6801f112a)))) (q (q (q (w 0x25d42f980be802b 0xcfc1df801512ee 0x342bf80890afe 0x56008801d1466) (w 0x1134352843b147d 0x25dc4c5898109b6 0x182c00b860f0c26 0x4400a85ef0c12)) (q (w 0x40c4394015801a 0xdc2f98821002e 0xefc1a98bbd0426 0xe8435a86390d32) (w 0x15fc006800f0186 0x3e008801d002a 0x1a9421d8cbf0fe5 0x5c30889810142))) (q (q (w 0x342bf800f0bde 0x3628c8011003a 0x169a007c6c7121d 0xb0411e40119d06) (w 0xab200ac28d1532 0xbe41ea401d85b2 0x1e03a8006803f 0x7e20a801f0835)) (q (w 0x16201bc06f00a9 0x1cd4187403f85f2 0xbd202ac2fd027a 0x1be20d8415079a) (w 0x2d7202ac06900a9 0x14242d340758206 0x33143d087e5161a 0x136c0ea82fd00aa))))) (q (q (q (q (w 0x11ec23f859080ab 0xbc01580a28107 0xf741208abe805f 0x136c17e80128113) (w 0x2fe19581ae8027 0x39e21182df178d 0x2072087c11b141d 0xa7c20441119976)) (q (w 0xedc29d4165853a 0x2320d1c6ab031b 0xa7c20141a586fe 0x66450741af853a) (w 0x6661f98d6f1a36 0x5c2111c2471515 0x2e60d681ab0172 0x5c66af872d1a99))) (q (q (w 0xa4a065c5210195 0x17ec06541ad863a 0x8ee1858bc68197 0x16a2120ccfb0d45) (w 0x92626982458a9a 0x9605382c30049 0x1db2126c2b90645 0x98e20d841505f2)) (q (w 0x53a122c4d90489 0x1dac131426d80da 0x78c04a8b7684c7 0x9d60838a2884df) (w 0x200a148c6110141 0x284545872505a2 0x91413142918522 0x98e2268b16848b)))) (q (q (q (w 0x164a14cc1eb0b71 0x2b1440c429b8206 0x2d7c38542af889a 0x147402a40c5818a) (w 0x11a42e38e0e80ab 0x1d94579880904ee 0x88c3fd87f914ea 0x88e17e844d048e)) (q (w 0x9a215ac84b0e21 0x9a610d86010876 0xc5a15ec6030e8d 0xe8c66442c38afa) (w 0x295a166c3af15c6 0x2032168c219087a 0x1f7433642d585be 0xbd6006891085bf))) (q (q (w 0xa4c14585d30479 0xc3e17f8ba0860f 0x2f1a18bc9a7190d 0x321a190c41f14c2) (w 0xcec40843238876 0x1ab473b8373047a 0x2f1c19082511796 0xecc1db841f0842)) (q (w 0x3446a896d103a 0x36742288c768643 0x26341a483450046 0x293c46b8a751932) (w 0x1aa409f872f0e5a 0x244457e82c9038a 0xee41d98bc7111e 0x2134006894b11aa)))))) (q (q (q (q (q (w 0x1a435a85ef03fe 0x14c43688f90a4e 0x2354356896b0642 0x328a011cc0d001a) (w 0x190c37241c5801a 0xc7a0ffc5710dea 0xa94192431f8bee 0x1bd4060429f853e)) (q (w 0x7c460143218ada 0x17e469c82bc8687 0xc8628e832086b3 0x23a2059c0b30245) (w 0x492091c8d5001a 0x37c00041258d56 0x1d1a000c32b019a 0x3272066c6fb14ee))) (q (q (w 0x35c5eb435f87b2 0x1a46e843698a4e 0xe26195859c86eb 0x120c651800d0f55) (w 0xe56091848908fa 0x2a1bac38d06e9 0xc7a005c58703ce 0xe3628c84fd1572)) (q (w 0x39607280ed0f61 0x45e08b811d0f61 0x1b6039806d0f61 0x1c603880770f61) (w 0x195a039c1d71709 0xade14e82b70582 0x3320b9c2fd02e5 0x2d22160c2fd0c06)))) (q (q (q (w 0xf921cdc247089a 0x7a418c8423057e 0xe8e55887ec873b 0xc0a1d7c0691971) (w 0x1cac3ed430383b6 0x1cd4034813e8763 0x2b9a1e2c0d3076b 0xcac1be81c701a2)) (q (w 0x14c0cb89048797 0x42e226810b0afa 0x65e13e880f1bd1 0x2472131c52104c5) (w 0x2f3c37542f585ea 0xe5e0fd8396879b 0xc8a173c2e70559 0x1a9429184db0746))) (q (q (w 0x91c1b743a38be2 0xdbe2fc838307a6 0x1a14520843709f9 0x284c4ec89c1193a) (w 0xbe417987db0fb2 0x311c2fb8d3d0b52 0x1be431e85130ae2 0x13bc17843cf89b6)) (q (w 0xf5626d826685e3 0xf763c187f51629 0x6ee26f81bb0929 0x1a0c34082c505cd) (w 0xf7441642c58726 0x6aa173c6e11066 0xc2c5ef416982d2 0xf4c37041ab95ee))))) (q (q (q (q (w 0x29d44ec89828617 0x272c18543dd8c7a 0xc8c21f8d6087c3 0x2d021fcc9a717ce) (w 0xc5c4054403886e 0x5fe1e9817e862f 0x10161e983850831 0x18f42f883170cd1)) (q (w 0x101e2fe8a4c862f 0x72204ca650829 0x223a00ec3930572 0x6b220bc86d01a2) (w 0x2ebc4b741ad80f2 0x24e412f441f91f2 0x21b212fc335184a 0x3447c4421801a))) (q (q (w 0x24141ea897c884b 0xb6c05c43d5932e 0x318205cc29f064a 0x464136429f81a2) (w 0xfa61f48a6084db 0x6b2065c3870195 0x83407341ad8c16 0x2261bf808881cf)) (q (w 0x2f9a106c6a50645 0x82c1ce43238d4a 0xdbe37b836e8417 0xdd2131c5fb04c5) (w 0x7416243758a4e 0xe762918402858b 0x31ca104c32b0411 0x77405e44039c2e)))) (q (q (q (w 0x11637d8044817b 0xfa193c387064d 0xa8c088403f8dee 0xa8e2fd83ae8223) (w 0x97a0bfc38302fd 0x1bdc00f425f9c2e 0x4e37d8012803f 0x1521d7c37f017d)) (q (w 0xdfc1bc4055871e 0x37e06f82d086f3 0x1fa0ddc0650375 0x614000407f836a) (w 0x6160e782448003 0x2ac05182db0139 0x21e406b891c813b 0x9160068968836b))) (q (q (w 0x3662168c4d3125d 0x24455942db8aaa 0x1024185437f8436 0x266a204c1c707a6) (w 0xdbc4cb44278dda 0xa6c4b8436f9b4a 0x158c0818d948537 0x247414d87811596)) (q (w 0x35c6b9429b90f2 0x28143ea44298a4e 0x10be28c8bd68857 0x40c219c6391265) (w 0xe864b883a110f2 0x8843e187f3055d 0x40c0808429040e 0xe42e0895f10f2)))))))) (q (q (q (q (q (w 0x10ba157c905131e 0x266c06183410b5a 0x251c1578cfd033a 0x261c482898f002e) (w 0x182430589971116 0x25c448283a10bde 0x12a40508986855f 0x18f43ea87c70ec2)) (q (w 0x33f44cb899b0143 0xabc4b88905164e 0x24cc10988368683 0x182473b8aa50b9a) (w 0x35c28184350de2 0xe438c8a130d52 0x1f542fb87cb0f86 0x21e448283a1931e))) (q (q (w 0x10a64b882af0682 0xe0421584650275 0x15fc48e81b50d52 0x1cdc43c85f3130e) (w 0xe20dac7d50f96 0x1f2c38c81b50fe2 0x265c5cb89330faa 0xd0443c8429036b)) (q (w 0xabc4b88905131e 0x1e0c41783e0855f 0xd061e987fb0952 0x282157c88b055d) (w 0x33f44cb899b1116 0xabc07a8971164e 0xe840da40a1920a 0x148415780f5131e)))) (q (q (q (w 0x25c448280a110f2 0x6d60fd8dbe8143 0x5c6034852102e1 0x22ec0b88bdd10f1) (w 0x28402586ab0b12 0x42c45d42af8ac6 0x266c1e980a104c2 0x14640b1410b855e)) (q (w 0x30c0d485028743 0x1a941d080f502a6 0x2841b789870de2 0xabc4cd83d30ac6) (w 0x146408581e70a56 0x113400c8c148217 0x6628c82470bf6 0xbb44cb86f70825))) (q (q (w 0x67c1d480a719d2 0x226c276808710fe 0x7440e3800910ae 0x160c2c380c30362) (w 0x1cb445d8327027a 0x14846af81710f12 0x21e414d810300d2 0xabc4cd83d30216)) (q (w 0x28402588e90ac6 0x34fc6f083948217 0x2df20b8c0931176 0x261a0cfc2fb00ce) (w 0x265c6d285b7083a 0x24c45d81e7033e 0x14ac08580a10096 0x113466140939116))))) (q (q (q (q (w 0x1aec4cb8605130e 0x19c17d80930dee 0x24e29580a10096 0x5c437b885d132d) (w 0x24c42b81fb0e4e 0x14ac540899b1116 0x24e08580a10096 0x11ba085c0cb0141)) (q (w 0x15d40b8c79d0d5e 0xbdc00c8aa10efe 0x54402b85fb089a 0xcac04d898f0186) (w 0x41c07a8519123a 0x44c2ba820e82a3 0x17ec22680191542 0x41c0a88519048e))) (q (q (w 0xcac04d86a9131e 0x2840258519123a 0xf4c05083a103ce 0x24c48e80b51176) (w 0x24e28c810b10f2 0x24c29580cb10f1 0x9745c340938142 0x29a204dc11d180e)) (q (w 0x251a05ac2690d1e 0x9f2085c9330126 0x4761238c1517b2 0x19c2b18c0d1266) (w 0x96442b85b70c06 0x13ac27684a1132e 0x79c29580a10096 0x65a0a8c9711116)))) (q (q (q (w 0x24cc123863d089a 0x96442b8067181a 0x2427284e7132e 0x12c35d81510bde) (w 0x33f44cd852b0142 0x8044c3415192e2 0x215c27b80671b4a 0x2b720cbc4cb0142)) (q (w 0x2dd448e86a90656 0x1aec4a385ef032e 0x28402588e90126 0x12144b88cfd1336) (w 0x150416d889b08fe 0x14ac0a885830b6e 0x2914499415183ce 0x5462958151032f))) (q (w 0x54c4f78a851a31 0x3744458bdb01ea 0x284130891d0d52 0x226c2a0856312e2) (w 0x160c2c380090ab6 0x79c0a885bd0312 0x19f8a56 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,51509329277412895980921297327997755398),(3,5131994374424140835061297017135237),(4,138553096519884),(5,8301967165713808564359),(6,2072663),(7,9335133490566693347532),(8,21269940117222110898404196888737087520),(9,279803768798005835247179341856),(10,71637415128336662732808358),(11,6235476935654840655937),(12,3468379733113595945001),(14,12819243170),(15,1000352270494138392211066650656),(16,2596388618048038926263045157421073),(17,139103321989303),(18,62871669684264296399380622),(23,7674732831760427630725),(26,76473819180403598646591638),(27,59848063818106017361830023),(28,761166618121920564),(29,132506184917144),(30,21269940117223320082491742647799644192),(31,314471832996512338944708681748),(32,572010483352510495),(34,279803768724218858952743911441),(36,128450951049373550557331463),(37,15099961385),(40,287220829530695313904193839124),(41,15100870713),(42,38689795628725788922421273),(44,316951037731767504166994706452),(45,84628054252196339615170567),(49,693275741697817789794676277265),(53,1535758262816096285),(54,689131017068421206),(55,8194885800190729672730779163369504),(56,761192459464155222),(57,96718788372538105362980881),(58,819741999438700567),(63,47189744013587044282319945255830585361),(64,3726638650446420713492),(65,123160269267102),(68,11437553313092724973609),(69,77078356066332894192443542),(70,11274756136),(72,1391667813886107689),(73,9298172392890599743543),(76,279807093712985204193801805841),(77,5172623573767927471671738209869975),(78,515045321926098099812703469702),(79,11879637129),(80,16913276968),(84,1491011),(87,454916894517174301),(88,3726494534708589043732),(89,711652314142908550),(90,250090486812687762114908291092),(91,15790705695159774216224),(92,326707962743019720652619255306788776673424),(94,549700692145365843257385468049),(95,11363649243757465215017),(96,4722938502151037190231),(98,67297846579197784789903974808823152646),(99,314470925859425774052290519081),(100,38688024583650033143119897),(101,47832447131673),(102,2292184663456931812665239796056096),(103,1148557006153965730),(106,8302034753246746378385),(108,1031424932129742981),(109,9408965512752537133215),(111,35062095648011938494226437),(112,15717068780756244143063044),(114,815235655193903190),(115,1139516820409344160),(119,6916581478613943833437058046877713),(120,9335178533160573698257),(121,1148557009710866622),(125,3246919721188786954265),(133,9298172428631103496279),(135,1148518521434792089),(136,76472564846848630387450009),(137,103064763360200531265380390),(138,11363487112520941248532),(139,824242854582845526),(142,2109603358106737392804681398689800),(145,163),(146,1148557009308074158),(147,815249949449183366),(149,195719848173609),(151,35062243366081365715337236),(152,316932297389274585057307394070),(153,1612352995008757798),(154,11437260579116140453913),(160,9076667379610643931298),(168,1135030815182545049),(173,96718788228421268019585049),(174,626473226597592433227825086624),(175,2150128559605231334346751075393563),(176,2596462900193605457090606491222064),(177,3247018804229014102038),(178,1144019320927789214),(179,6752314572629116993681),(180,67103463518288104782012558),(181,3247018800930479292423),(182,9408965512754752110798),(183,96718788372538105765756957),(184,70617387469010375074358391049409331206),(185,89464679908407982143356964),(187,1026913079789002789),(188,17114734761),(189,11843224044081382637588),(190,693273020766173422891324063764),(191,792320315454780923692930375697),(192,1387139475247112221),(193,2109620692288900960889202582781972),(194,263426902546472783538751674969380976762804768648650781),(196,1013431975908999321),(198,9408979023553701093538),(199,92363339276341),(200,13134550210374361489413),(201,1148557008301318303),(202,138548129570897),(203,16913203254),(204,77078355922229251458482335),(205,855784545856987271),(206,1013416029299327124),(207,9298172422032490438800),(208,6235715655576511996049),(209,1148557009375207586),(210,92362802389045),(211,96718234970215894479208465),(213,1085473623941308573),(214,1085460430070161553),(215,864796144030818462),(217,4280068014049029971988),(218,8302007703607811670161),(221,2292169803339687157937707996594193),(223,9076622342513382047892),(226,139102852333772),(229,84628054292745778893062161),(233,176478395007064),(240,3837319131931712348167),(246,8560158547195238596744),(250,77078355877185558334906518),(251,38689352906871869996204112),(255,14093884491595690663998),(257,2941281),(258,869287647687991453),(259,229254952820761),(260,13209201877794769248297),(261,869287647889318033),(262,195720318353509),(264,16980517093),(270,316947713075285790618017988644),(273,174243349318581644497240061500210922577961),(274,92362802372633),(275,10773389486384832880644),(276,1008928926910218396),(280,761198506106298407),(282,1148518522240098457),(284,71335183677961894102401192),(285,1139543209829343394),(286,1026919682631049348),(288,9224480046622554079383),(290,16980410468),(292,106390194929467784553562141),(294,1080969475564880040),(295,262460819745340580137078677510),(297,6494042136800291659911),(299,1400675013140848681),(300,1135039057156775977),(301,2596462897471861935289383862403080),(302,95668787273862),(303,9076662876011016405140),(305,1477228511097069593),(306,2576170584952838601561957374214188),(307,911162558709727164256689332265),(308,3726683704034880462868),(309,106390194929469984315285521),(310,5903674260050381250695),(311,72845455265538925143466129),(312,1135007172259405847),(313,124826313813712613996740646),(314,14647106643980540108804),(316,229254953140312),(320,55531511930921),(321,1022577162761848142376085151782),(322,869295345141801113),(323,8892393620598513016977),(324,1148555359033942175),(327,70126147164342885991891080),(328,7261414632850847524486697215164482),(331,4722875442960161013847),(332,8302034753246813479057),(335,693273020434118518765669982216),(336,16913203326),(337,10920724723454508826649),(339,1391667816368939033),(340,1134994527540666500),(341,2576145827361938038853908814110737),(342,102266259734690),(344,462803294968573465383741070605769349963782),(346,21269757553241875813094228005866512416),(347,1144046812073926821),(349,1139548160047816861),(350,111225898279995991260528681),(352,279807697917496462793557483552),(353,1540300897387995167),(354,1085495067505320098),(355,131957302001805),(358,8892344059559182352543),(359,1612345847780466735),(360,12987084341976047919136),(361,63475357754257671850197139),(362,106114617499808),(363,2596405950114434654996334838595609),(367,97021019899524099196190768),(368,1148522919883980959),(371,2596462902913688551205928337596454),(372,16108085391),(373,71937838568131166416920721),(375,68915449876284992429301785),(376,9335137996364336988305),(378,1474612),(379,1396149973036736553),(385,8191345248066774179987),(386,837766848812695697),(387,586837986777181534616590286980),(389,115457138711704186097508407),(390,72845455265533977341075592),(391,2292130179586027263607653974310929),(393,1085469776657326242),(394,869296994543485073),(395,316951037731983706089388015664),(399,12101573067495709474884),(400,69826572460119),(401,1603338648727339044),(411,130868618329267156377927697),(414,4169419077552943144989),(416,888879638519099131930285105174),(417,8892199938872273248409),(418,1387139475112755220),(419,250090486702007284477437575176),(423,16576921686),(428,316946806270182047514446077990),(429,16510755045),(430,972865490711117959),(431,14093889002892771680311),(436,186923755151385),(440,104465886920854),(442,1261037035473543190),(444,454897650916302889),(447,4280099519452997394473),(452,11437260579116945711126),(454,4280153582441882845252),(458,9798992004),(459,8892344074404938064017),(460,8892344074404334141599),(461,26599578017222486363807766),(462,186924762144845),(463,139104999022685),(464,391847256133017622),(465,38689795678273083552808992),(466,9408708765239559299225),(468,99517480583325),(471,1387164214258737193),(472,1589824000681746461),(474,129660541032850073137127444),(482,129660541032850073137160217),(483,138550546129052),(485,316947711304182157619507732505),(486,5172633493308611860998266431996048),(487,21103786607843360295329378775459151904),(490,7464550728467428622569023518605377),(493,9408979020801029456029),(494,124826276857169121710186558),(497,869299743725289634),(498,869299742987010207),(499,8892393620597372477615),(500,869295345141883030),(503,139101173628980),(504,287231409033718128991000567830),(506,860288145685758111),(507,864796143896592540),(508,69288362317132768066798987970949529666),(513,9372053975570247237780),(514,792320315454636803006826545177),(515,111225898279995991529103377),(516,2596462902913688375562244267941913),(518,2150098843603716468584700197396484),(523,702645110525304853),(527,6004187504678473161947400724856840),(528,16979787800),(530,16979918888),(531,9298158912882875768958),(534,15302434948),(535,186923755429908),(536,99135754568064470842941457),(537,16913334326),(540,484620579123666571062579224671858603958304),(546,70618482840465232215549145319133724708),(553,316951036920110765473664385056),(558,9335165022911514181800),(572,15053020595190753755202),(579,99136086609457797749088273),(581,59156568563266547544185103954687098884),(590,7969754634501483577489),(595,1112516666678747300),(596,3481959),(597,6752283043033209102486),(603,194070581051480),(608,15571091608),(612,9261373516625682489504),(628,72845418376549429549342860),(643,2596435660676373745414097042931732),(646,229252738228249),(671,9408979023552426246306),(674,871548477969045275582340005917),(691,122408425186410819356295234),(692,138550747406448),(703,15369412777),(713,11437553318590417379350),(715,16510754985),(727,1400679964231901222),(742,1112516666678870180),(758,8560158541147924627616),(788,32946918338680239438708780),(796,1900727),(805,980486596373007170792585642030),(806,9408979023553701355727),(814,9335160492920990523566),(817,4058752126109195419735),(828,314466089676631053209595994153),(848,7785350250207089180806),(855,3911115110478472429574),(888,16913301573),(889,1148557008100360354),(896,1878064822462644244),(898,1787965337157812228),(901,1823994134176776196),(903,5903665252851260727429),(906,28413003779744716084813846),(908,3547445),(909,8301723966385389895701),(911,6235715655576512020613),(913,8302007703608214364295),(916,1612345847780261895),(920,16175005865),(922,3514649),(923,3547417),(925,140204713033950),(929,1283589671649574932),(930,3547421),(931,111225898279995991730692144),(932,250092300902420468911854297110),(936,125908578394281),(943,3449129),(945,2292152472179210990136295862616072),(946,3547433),(949,14942340130748496445506),(950,14905446628856175190060),(953,2531609),(956,3456759796463270525362247087982890508338905092),(957,93997819650032720083730440),(961,3547447),(963,31435687268183406276821014),(969,3547457),(973,56494542842845254061162640242181898260),(974,3481929),(981,138548264091780),(984,80273342496854),(987,1135000025098764425),(988,15369699497),(990,3514709),(992,1108016912255041711),(1002,188022394642454),(1003,2150175607069896720337864199553028),(1006,3023169),(1008,3514721),(1016,169328482099225),(1023,711616023815725079),(1035,11437553313092724842521),(1040,55531175968790),(1044,11474167581911739138080),(1051,1387138925356941337),(1076,140204511576254),(1077,419247152002633911266214393359402937663492),(1093,2064473),(1119,14093889002892771729467),(1121,1612358493171130438),(1125,14093884491595690549279),(1135,9076667379610442653865),(1139,287232617000162919006211440648),(1147,1387139475112869908),(1152,96718788444595699803684905),(1159,9335178533160573698252),(1170,8855301951524280041616),(1192,631425893670432554441829171358),(1195,71780887918211005427820056093351346208),(1200,824258248953725061),(1226,1612356293946572838),(1230,96718788228417969417609245),(1231,188022998679639),(1232,1540284404780949583),(1233,7748766888976957281346654248435806),(1234,1107989974220185750),(1235,3416421),(1236,3023205),(1239,1387144422915194905),(1241,3383639),(1243,3383607),(1246,231981141728482844655400983932343267865469223761395716),(1248,14093884496544566616126),(1250,544759509646406076895413289100),(1251,2810137),(1255,1540300898059345990),(1257,140204713017564),(1258,1531287651155107860),(1259,1391676062706466836),(1260,3383679),(1262,869296994543542434),(1268,139104798736604),(1269,316946805458381185385024880657),(1271,8302007698110253547656),(1275,9408979023552627327135),(1279,13208377720715113586735),(1280,3137889),(1283,855784546461016217),(1287,1148518521434792086),(1288,1148518522240098454),(1289,3416405),(1294,103668968123693699798007840),(1301,38689205319405180285083677),(1303,3481969),(1305,2089192),(1312,262470492037476332793191841836),(1313,9076622340864785694855),(1314,1769655),(1315,1148524019664019609),(1319,3416373),(1320,10367592617771425742868),(1321,2793781),(1329,1148522920622260386),(1331,17114661080),(1332,26598877040946585889177620),(1334,725163659089330240),(1338,3383655),(1342,106393626163482031922216992),(1344,2089176),(1346,972865490711134341),(1347,1085473625820438688),(1348,689133764974657566),(1349,196819360079910),(1351,53198639728292136364343429),(1353,7969754636151019479173),(1355,17114595480),(1356,1044931881915957381),(1360,4685941417467823382590),(1362,16510656681),(1365,2596405950115430896287499463950344),(1366,139100369043618),(1369,11363716797751875772452),(1370,100617461989524),(1375,11437260579666835972134),(1376,11437274089915827929119),(1377,139099899183261),(1379,6235715653377287422097),(1381,3514711),(1383,732891939054749636707565772838),(1385,11437553318590417379366),(1387,1531277205525930013),(1389,13023977812529535975456),(1393,8301904124665948029087),(1395,2596435651003860239722608381394964),(1396,106390158108042179981344793),(1398,287231408812213066226511093780),(1399,153824911779835880272710558003357758464008),(1401,3514697),(1403,869291495978688669),(1408,102767992528881949518528532),(1413,99136086609457797749088264),(1414,12101573072442370629657),(1417,17114734821),(1420,9408924951217087725728),(1426,2596435660676226135426110861844500),(1427,132506252026009),(1429,9334921788944721109145),(1432,38386641647448567822131225),(1435,1481748054985441300),(1441,3481897),(1442,1612349146516611113),(1446,15975132598552018321433),(1450,1148557008301383839),(1451,4989789694795478801905753528647700),(1453,1148557009711120574),(1459,96718788507646093647151135),(1461,12987016787981905698841),(1462,864783493203697717),(1463,138548934877277),(1465,12952715316),(1466,869294244757758097),(1467,72845455238512379174199438),(1469,316941969902780275445450670109),(1473,720660063086346249),(1480,11474397262193998839828),(1481,2596309380212937400788363063328790),(1483,16174735529),(1485,1531279405153484820),(1486,1878056576125435972),(1487,314463369556566862705524523039),(1490,89464679867871187450511385),(1498,262463237744544753136515039236),(1500,1148557009710989502),(1501,7121298995897762578577),(1507,139101174349986),(1509,86871620378757),(1510,85772108734599),(1515,186923755438100),(1518,16510623897),(1519,106114550349981),(1520,9408965512753745215647),(1526,7969808689242353901701),(1530,9408924951217222000800),(1531,99136086640982995006332945),(1542,15100993689),(1546,188022797303895),(1547,1031423832416747653),(1548,1107986125795221654),(1553,1612349146718314534),(1555,100066162565253),(1557,38387564160299237917401120),(1562,1148524020133961878),(1564,1148557005482795170),(1565,96718788444595699400908832),(1568,3023129),(1570,102762974748769977029107732),(1573,11437260579666835742739),(1574,12544308441011691651140),(1580,115457138711697588155244575),(1582,7261974186584418511328205823664160),(1594,98966516703367),(1599,11437274090465718059055),(1600,138551418593308),(1601,12953493532),(1602,125909115150488),(1604,564565946586915683115679817876),(1609,99135754527527676284313625),(1610,89464347826474012186419205),(1614,14093889002892771704891),(1615,93693817303195486355972121),(1616,139100368322588),(1617,119860593524822),(1618,21269757464108379263739997547835686920),(1619,16510615704),(1622,13023977846617617973310),(1623,196820165476431),(1624,194070312632407),(1627,139648580722783),(1630,881448370657337264747552546852),(1635,711654512695975969),(1638,108505778076172456452046886),(1639,21269615559049534883906320337264082952),(1640,125731864331660682236395552),(1641,1144046261780881473),(1644,1868003),(1647,1135039060378656865),(1649,1148524020133937302),(1651,2596462902913688519698325548236832),(1653,9408965512754818834591),(1654,15033884824),(1655,3456759796463128548495021526298933375638061060),(1656,1842008535035191302),(1662,17114603673),(1665,8412530547011919970436),(1670,9408979019151762096290),(1677,9408978994412750389408),(1678,9335137974922383736992),(1679,12544308439912180023316),(1681,500916914047738640329096488782097111679042),(1684,1013429776952729733),(1685,227055661465687),(1687,911162558709718157058575302673),(1689,1769651),(1694,21269940117222110898395189689482346528),(1697,14093889002892973293630),(1700,871548476862200096563560718367),(1702,693273021577870709375000322056),(1705,186923755470936),(1710,869283799195951249),(1715,139104396026076),(1716,38689205319405182567186464),(1717,9408839382822892593309),(1719,140204712902846),(1727,139104060407987),(1730,16510615577),(1733,9335178522162974015650),(1741,8560113505701406646407),(1743,21270000971880375883730585089565392964),(1744,1387139475112869917),(1746,16175112408),(1749,1499225),(1750,9408979023553700946079),(1752,105565197295772),(1755,119687567288493311217205314),(1756,7010587001310781128854),(1764,972865490711109768),(1774,140204511707326),(1799,911162558709718157057434591273),(1801,106115624075313),(1810,6715398562085380235401),(1813,9408978994411810865312),(1816,59243416400319521383055493),(1828,62870599701049876713406600),(1833,9335065917327406284959),(1839,824254950418931862),(1851,15369429161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2566788 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4744a382cd04b1 0x23a402b888b0126 0x33f44cd80a10096 0x25c40a881890ac6) (w 0x303449986bb0bde 0x24e295819f03ce 0x37244f781190f55 0x1adc34c8bed0126)) (q (w 0x24e0f3852b033e 0x158c35480dd0365 0x25c42ad889b0a82 0x160c2c380091116) (w 0x79c0a885bd0312 0x2dd408541198a56 0x23a408c82f5148a 0x25c467e899b0a56))) (q (q (w 0xf7c1d040938126 0x303445d893304e2 0x33f44cd80a112e2 0x32c4b840938126) (w 0x42e050809310f2 0x6fc1fa83bb1799 0x30641bb88bb04ba 0x23a407a80fd134a)) (q (w 0x22ea08cc33510f2 0x8fc6a6885705d6 0x251c3e082ed05f6 0x320c1d4827f04f6) (w 0x34c55a889b0426 0x1cb43ad813b0186 0x17ec08c87d51366 0x98447482f5066a)))) (q (q (q (w 0x42c49986ad0096 0x24c43c80a100d2 0xdd208cc9710a2a 0x1aba08ec7d5138e) (w 0x30546498d1f0966 0x284c4d9879d0a06 0x17ec397872d0e66 0x1a74508413b889a)) (q (w 0x2cdc13141518512 0x14c42bc86ae8313 0x284c4d989d5182a 0x265a0cfc7990f2e) (w 0x151c4ea41a986b6 0x1f0c37b8a1303b2 0x1abc2ba850b0182 0x324c0d484cf09be))) (q (q (w 0x16540a8899b033e 0x17ec08589330d5a 0x4ec09f88bb089a 0x1d340258069131e) (w 0x21e40c4843d0e0a 0x3f44af80a10126 0x47407a80f90202 0x35c4b885150142)) (q (w 0x464354809310f2 0x1bc410d80b48183 0x46406b80c1130e 0x21e4050804b0a2a) (w 0x1a3c5a6404b8126 0x86c1b482690f7e 0x65a049c52701ae 0x2e0a025c04b0216))))) (q (q (q (q (w 0x113443c876303b6 0x2861c182470196 0x35244cd82351175 0x25f426d851d0642) (w 0x284445d40b58096 0x3e62fd89048183 0x36da07ec1db029d 0x284c6958101873a)) (q (w 0x251a085c75d0eb6 0x46617682fd148e 0x9c4382810b04ee 0x37c43c899b020e) (w 0x263c06583210736 0x1aa41aa80f912be 0x6940b58905048e 0x25f428b891d0656))) (q (q (w 0x4644cd40df8096 0x30c576889a8233 0x1aa4474814f1aba 0x40400c411d83c6) (w 0x4744a3876d0226 0x9f402b806710ae 0x9d4385810b0232 0x21e407a810704e2)) (q (w 0x32c190839b089a 0xd5407c895f131e 0x5ac48282470d52 0x25f428b832b034a) (w 0x241410c82150096 0xe6a06fc91d01be 0x406025897d0a2e 0x2c4c4cd83d91379)))) (q (q (q (w 0x854195898f05ee 0x257c10c821b130e 0xe746db899e8217 0x1df43c08a131596) (w 0x40408382750216 0x5ac354895f131e 0x12c4be85170656 0x241406f89970432)) (q (w 0x9c206fc91d034a 0x15c08080f501fa 0x9ec43c80c31136 0x2d0c41b834b15ae) (w 0x1df43bf8a4f1426 0x91c354835501f2 0x247419581a5120a 0x37c025897d0a2e))) (q (q (w 0x2acc222877481fb 0x30c06e889b03b6 0x1f5c69541018d52 0xd2c3b8843d086e) (w 0x9c443c810114d2 0x3f41b280f50206 0xd5407c895f131e 0x5ac48282470d52)) (q (w 0x145c48e832b034a 0x37e06f804b12fa 0x145c06f81070735 0x694482804b12fa) (w 0x320206fc91d0656 0x32c48240fd8a96 0x25f428b87148203 0x32f2085c9050096)))))) (q (q (q (q (q (w 0x7942114113842e 0xbb4089876d128e 0xa02089c3c9131e 0x1db407ec94701fa) (w 0x263c0898277042e 0x91c07c804b12fa 0x37c0808879120a 0x1d6c4c385c10d4a)) (q (w 0x3ac58041138fce 0x44c00c41198186 0x257c08382710e16 0x24143f3819106aa) (w 0x42c4c385c101f2 0x115408687868033 0x41c6958018820f 0x241412389870b82))) (q (q (w 0x12c4be851701f2 0x641c180fc8033 0x2414025897d130e 0x2dbc14b401981be) (w 0x2c4c4cb8cdf0142 0x145c20586791336 0x286226804b12fa 0x15c2388b750329)) (q (w 0x251c07ec1e5029e 0x17a434381190142 0x1e5c3da87c70952 0x9c42268d2b133e) (w 0x25f428b88e901ea 0x91c1aa80f90096 0x37c0808879120a 0x23a407e40a18032)))) (q (q (q (w 0x215c0fc814e81fb 0x265c585848700ae 0x22ec1ef899b1626 0x2eec42b40fd81fa) (w 0x2a044cb8145090e 0x251c474899b1626 0xaa411b84a6820f 0x265c45d860506b6)) (q (w 0x3f40838321173e 0x11340b183c906ae 0x241412380f90e2a 0x6406f810110f2) (w 0x28428787c70f3a 0x251c025897d0a2e 0x113409981188033 0x241412380f90032))) (q (q (w 0x284c06f810110f2 0x143c3e384a90f86 0x12c4be85170142 0x641c187148033) (w 0x12c4be85170142 0x1f6c0c24019920a 0x226c3df8a130f26 0x257c4c780eb0232)) (q (w 0xe6c1948c168143 0x3f607a81430552 0x73c2f482030b51 0x28444d86870a96) (w 0x78c07e814f01d6 0x15c033898710ae 0x136c37d87630446 0xa842b2856b01f2))))) (q (q (q (q (w 0x15bc45d8383089a 0x40443c80190ada 0x145c48280df048e 0x1fca050c04b12fa) (w 0x1a942e08a8b07f2 0x2844cb8b13130e 0x91c07c851712be 0x266c2b2856b120a)) (q (w 0x12c4be80190ada 0x1b2c15c80b88143 0x2dd45238d6b1632 0x251c0f283f310d2) (w 0x15b445d899b0142 0x21e400c85630ade 0x25f447480df0202 0x51404d40198096))) (q (q (w 0x1ab45228335186a 0x152c0778ad68143 0x7e444d88bb10ae 0x145c0d881f103ca) (w 0xc9205cc04b12fa 0x108c15c83cd0992 0x26c67140df87da 0x108c06f83150672)) (q (w 0x23a4050891d0172 0x24cc1f689970d5a 0x12c653409b8032 0x26c00c89330d5a) (w 0xc844be409b928e 0x26c4cb899b0096 0xd0c057889a8137 0x2414025897d11d2)))) (q (q (q (w 0x1ab404d835b130e 0x329c4a380191266 0x6449986ad0096 0x3d410988208137) (w 0x226c075825f156a 0x261c29682810a96 0x12c4be835b148a 0x26c20586ad120a)) (q (w 0x28600c893305ea 0x1f0c323854307f1 0x267c33182810d4a 0x257c30289870b82) (w 0x196407c89050a2e 0x2be025897d0ada 0xa4205cc0190865 0x15244d98a751342))) (q (q (w 0x4ac14087e70a86 0x2e430280af130e 0x145c4af86590142 0x286482804b12fa) (w 0x109c45d40af8c1a 0x12c4be85630ade 0x18a206fc0191266 0x383c27d863f022a)) (q (w 0x1e74517831f07aa 0x1f1c2a185490e32 0x37c4cf82970f96 0x171426d805510f2) (w 0x241428b895f015e 0x28466f899701f2 0x12c4be809b0816 0x2c3405a887880ab))))))) (q (q (q (q (q (q (w 0x1f1c4d9879d0fb2 0x265c00c8933120a 0x26c20580a119be 0x26e226804b12fa) (w 0x267c07a856f0181 0x25f428b809b0faa 0x266c00c89330096 0x24cc02a82f5066a)) (q (w 0xc844cb40198032 0x12c050801912fa 0x152c1c640198172 0xe94552889b0de2) (w 0x23a4190899b0d56 0x145c26d8017128e 0x25f400c8879131e 0x17dc35480558096))) (q (q (w 0x145c26e8d688137 0x15a400c40a18ada 0x2a840f08170815f 0x1edc3e380ad089a) (w 0x22ec0f682c300ae 0x226c5ef8af705aa 0x182c47485430a96 0x2a1c18d83930792)) (q (w 0x145c4c78017128e 0x21e400c804b12fa 0x2b465885a0815b 0x251c54382c50996) (w 0x145c474898f002e 0x25f42b680190c16 0x117c2d040ad8096 0x284c4d987db139e)))) (q (q (q (w 0x2d62b685170f6a 0x116c2308a1d139d 0x15b428b80b509fa 0x15c27d846a816b) (w 0xb5410981ed069a 0x2a1c5ef83930bda 0x23a42d386f9128e 0x1c642a5889b0d52)) (q (w 0x1f643e3879d0f96 0x43402440b99366 0x6b40478cf1047e 0x6545bb84790a06) (w 0x132c266846708c2 0x145c4af898f0172 0x2d42a485430c16 0x2bc499832b015a))) (q (q (w 0x26c4cb80190ada 0x12c4be86a910f2 0x1263e18a130f8e 0x113c224845b0561) (w 0x263c3e18a130092 0x15242a1851712be 0x2bc49980ad016a 0x25f4354809b132e)) (q (w 0x25f42b6899f0096 0x15bc3a440498096 0xf2444d88bb04e2 0x2fd454383a5148e) (w 0x17cc00b89470636 0x1244cd8b13130e 0x25f428b88e9131e 0x265c00c88790096))))) (q (q (q (q (w 0x5e400c40498136 0xfc2047c09b132e 0x7c40f2889b04e2 0x263c00b8947015e) (w 0x6443c86a90a2e 0x266c2b680490136 0x26e025897d011e 0x251c42b86f90141)) (q (w 0x152c44d81f103de 0x1aa4025897d016a 0x124047899b0136 0x136c18f404990f2) (w 0x182c30489970de2 0x64025897d0a2e 0x23c1058294811f 0x215c3ce80790632))) (q (q (w 0x7344a387bb1176 0x145c0e78ad70372 0x25f400c88790092 0xb545ef409b8096) (w 0x6447483190526 0x6447482048143 0x215c03c80a0815b 0x6c405688bb0382)) (q (w 0x286025897d0032 0x2844a385f7002d 0x21e428b898f132e 0x286025897d0032) (w 0xaa42558ad31265 0x1f2c119822d0f06 0x15b42f9899f130e 0x6400b887911d2)))) (q (q (q (w 0x70c45d8517131e 0x8fc025897d0092 0x2be2f98986815b 0xa54056899b1626) (w 0x215c03c81ad063a 0x145c4c7801703ae 0x12c4be801910f2 0x12404d889b0142)) (q (w 0x7040d68856802f 0x8145ef88bb05aa 0x23a40508017128e 0x6443c804b12fa) (w 0x26c44d80490362 0x182c02a8996802f 0x1aa400c80170bde 0x1e64509842e802f))) (q (q (w 0x64304808f130e 0x4a402584c08093 0x5e00b80d70092 0xe417a857f015d) (w 0x5e4c78019002e 0x660a3814b04bd 0x25c201cc27919a1 0xd1c49d4049802e)) (q (w 0x24441df89708097 0x4a429680530126 0x12c447405584c2 0x1a428a80550766) (w 0x98402980931222 0xd1a025c1290a5a 0x1ef45eb405580d2 0x25c204dc7ed011f)))))) (q (q (q (q (q (w 0x3284488404b8096 0x2b606b80d30143 0x14c04983bf1221 0x249a057c97104c2) (w 0x2d61778387148a 0x24e13082250125 0x24ea05cc97107de 0x2bc44780b900aa)) (q (w 0x12c05a896700a6 0x17141308971015a 0x12e04989110a4e 0x10ec03386011555) (w 0x14540eb896909ba 0x190412185e680ab 0x16e07f805a815b 0x2692024c3b30091))) (q (q (w 0x22ba057c0d9022e 0x2d61e483f3026a 0x2e62a985591945 0x328a060c3b305e9) (w 0x2daa06cc5810b0a 0x37e1c281d515b6 0x3be2ca8129152d 0xbd200bc00d002d)) (q (w 0xec42d040498092 0x25cc1a7818c81f3 0x1d4c24540fd91aa 0x13c026837081ff) (w 0x40655682f4809f 0x7a083c2df0835 0x3ac644410b8ace 0x3444740eb83e6)))) (q (q (q (w 0x10940498420821b 0x344824093848a 0x148c0fb411391f2 0x8618080208233) (w 0x208ec4b704d5 0x1c54440018086 0xd82003c079029e 0x619583630002)) (q (w 0x1e4c3c184150386 0x3449d404386fa 0x4ee1c1808c8267 0x220a1c2cb0825) (w 0x148c0404009838a 0x52e0e78b24828f 0x1ffa0a8cb43159d 0x12c4b441038206))) (q (q (w 0x2361c3808c8097 0x58e2b183c91add 0x3620b5ccad0b45 0x23544e9853f0c62) (w 0x155c2af800882e3 0xf4c37d83ca830b 0x6264b7893b111e 0x56a0c6c3850811)) (q (w 0xc045b3415b870a 0x188c10f821c8323 0x16bc569419585f2 0x5ce1238172832f) (w 0x67e0ee811b0e1d 0xbc05580950499 0xae04281dd0056 0x1a5411c82b70bad))))) (q (q (q (q (w 0x3a017c35b0c0a 0x8840c1400f88fe 0x8ec21140ab8882 0x6a61a982f48307) (w 0xbd2076c0ed05e9 0xcd417a41ad845e 0x6fe19f83c28367 0x8f20e0c3ab05e9)) (q (w 0xd4417a41c5867e 0x7661df82f4839b 0xbd20eec3bd05e9 0x306417a41e1956a) (w 0x7ce5f682f483db 0xbd20fbc33f078d 0x30e417a4127824e 0x80619f8c7483f7))) (q (q (w 0xbd2101c33f1b61 0x50417a42058806 0x83e2bf82f48283 0xfda10bc33f08b9) (w 0xcfc00a421b867e 0x88619f8306802b 0xbd2111cd0305e9 0x258417a422f84be)) (q (w 0x6600c82f4846b 0xbd2057c0af05e9 0x3ac17a40e581ca 0xbe19f802e81d7) (w 0xd720a7c117029d 0x47c3d842018402 0x19414f411f8242 0xd94044840c8243)))) (q (q (q (w 0x1a1c2f340898656 0x105c3ad834914ea 0x108c17683b9174a 0x22211bc5f90252) (w 0x8541c08abf07b2 0x105c1a440898432 0x179c34382398772 0x25c4044877f0952)) (q (w 0x25ac1a7823b8c7a 0xe0419581291296 0x105a11ec5f9048e 0x4fc176810315ee) (w 0x2d0c39a8ba5027a 0x4a446a877f0f02 0x213209ec0690702 0x77c0f48417061e))) (q (q (w 0x145409e8c9f115e 0xe0419581290d6e 0x8ea09ec1b1048e 0xcac094894b12d6) (w 0x77e2fc82470702 0x33c6ee863b046d 0x77c4b989710d8a 0xcac46a823d027a)) (q (w 0x25c20efc2470702 0x77c4b7835b042e 0x77e41b826102ee 0x4a411c808f0eed) (w 0x149c35483810656 0x394c59888ae811f 0x25a43dc852d046f 0x4a446a8527011e)))))))) (q (q (q (q (q (q (q (w 0x224151423b869e 0x1dc43ba89b71686 0x252c4b5824703be 0x394c64240898702) (w 0x23e409488d512e2 0x308c4b4834f0112 0x22bc53a85f70c7a 0xd3c3b889b7102e)) (q (w 0x7a4090884c847b 0x1aec211888f0a2a 0x25bc305831b0356 0x235455f83c9047a) (w 0x1cd404488f90702 0x26dc40b88af0eee 0x223a0d5c34f0ee2 0x4a41dc84170476))) (q (q (w 0x91c0d581de8477 0x6ae4b8823b11f2 0x223c044823711f1 0x2e211bc8d50772) (w 0x25a4067817101e6 0x145411b8973011e 0x23e06b88d50d6e 0x2d45d2813d1c25)) (q (w 0x1dd44b989b71686 0x91c0ef80890ee2 0x6ac1ad896f0702 0x22455288f88113) (w 0x3612044c1ab12d2 0x2d60d58971011e 0x33ba00ac01513d1 0x1df44158c4b06be)))) (q (q (q (w 0x35c21d80ab0a1a 0xe04195894b12d6 0xf4c0cb824b0b82 0x18f42fb86a7032a) (w 0x1ef4657879a827b 0x1fc43b8877714ea 0x35c354868b0d7e 0x1c644d742378a4e)) (q (w 0xf2c11b89c11066 0xcac4a5896b0d52 0x23da11bc93b07a6 0x25c547423b8186) (w 0x1c56381851512 0x70c44788af0476 0x1e417681b1039e 0x213447c8415000f))) (q (q (w 0x20240d3874704ce 0x25e26d87890ee2 0x22bc1a580c3158d 0xcac1858c590d0a) (w 0x1c6c1a541a786fa 0x27040d3868512ce 0x3d414582130c7a 0xf4c5698593047e)) (q (w 0x26dc1be832b0dee 0x25c20d3c07913b2 0x25c211dc9670046 0x90e447823d8772) (w 0x4d2126c00d115d 0xf444b782fd1052 0x9663bd8364826b 0x1b212ec6990351))))) (q (q (q (q (w 0x54e0a9815701c6 0x4e212fc7bd09fd 0x1aa4380426394a2 0xa54712828c84d3) (w 0x97612e86b684e3 0x25cc45780f50115 0x2b4c5608365111e 0x26dc12e832b0302)) (q (w 0x9f43ae875b149e 0x23546068927048e 0x15c17d89710a56 0x962045c05311f2) (w 0x91c4b7832b05fe 0x249c6d2825d01ea 0x22c49d823b033a 0x23e4029884d0bf6))) (q (q (w 0x9c014807700da 0x144b3852b00ae 0x91c5c8836480db 0x22e19587b911f2) (w 0x23e40cece5312e1 0x235404589690162 0x165411d89270a56 0x6740d2408b8d52)) (q (w 0x309c06180e50116 0x2a14493815901ea 0x235449d8a6d0476 0x22e001852b0b2a) (w 0x5640aa81e7024d 0x14ac07681ad0352 0x249a093c0530006 0x49c1be819d981a)))) (q (q (q (w 0x173435c41278116 0x8c40cb41ad8c12 0x25cc37b863d00b2 0x25a46068a81124e) (w 0xcc07286a9035a 0xc29580c30062 0x2c9c4b785f70116 0x79c6068c268063)) (q (w 0xc4019c15902aa 0x14ac01940318a56 0x2fe04880be8067 0x25cc1a789f7115d) (w 0xbdc5698ac10792 0xcac6d08771136e 0x1640ce4155848e 0x25bc4b982fd0dee))) (q (q (w 0x1aa42958da519fa 0x2c40ce40598186 0x30c072805912d2 0x49c01888f90066) (w 0x239a018c0030116 0x9740bb86a70876 0x15c2958c0d124e 0x14c47c8029004e)) (q (w 0xc4036896900ee 0x2fc0ce40278b2a 0x275a014c96911f2 0x1574447818101ba) (w 0x1a9c30f86d30a82 0x1c640d3884c8063 0x1fbc3f382ed0602 0x1bdc018820d062e)))))) (q (q (q (q (q (w 0x1adc349834f0876 0x25bc606892712e2 0x1a9c0148b270be6 0x992014c9690a56) (w 0x13544ec89c1193a 0x1f9c17982f9099e 0x1a9410683171b3e 0x18f42f985c10876)) (q (w 0x26a419140318dee 0x9744268213080e 0x17cc2e0852b036a 0x2c9c4b786f70c7a) (w 0x5ea019ccfd12e6 0x22bc4ce815f036e 0xcc06180e50e46 0x150405c82c9095e))) (q (q (w 0x7644f4888f0202 0x188431189710d6e 0x23544b580310c3e 0x1bdc4b4852b1296) (w 0x25cc1e98b2712de 0x14ac699405999fa 0x22e1e980c680db 0x269c282839f0419)) (q (w 0x2d143f989711426 0x2c621d86a50bea 0x1e4c17681b70821 0x2c3df867f115e) (w 0x150405c850509ca 0x2132005c88f0da6 0xe5c3f781b1066e 0x19d4368820d0b7a)))) (q (q (q (w 0xf4c00585f50c3e 0x10ec045896f0d4a 0x23e434980b10c76 0x1aec35b897112d2) (w 0x3ac11180c301ca 0x9c295805900da 0xa40ce8cfd12e6 0x101c3ee81908017)) (q (w 0xc14457884d036e 0x73407282530e46 0xcc44781010382 0x18f437b897103b2) (w 0x249c1be8cfd12e6 0x14c593896f181a 0x25a429588d50016 0x23e4029837e8017))) (q (q (w 0x1d0c03f40298d4e 0x5742a080b9095e 0x1e44268bc70592 0x10ec3d880dd1b92) (w 0x8041218693115e 0x25c45ee83b91ca6 0x2dcc3538029164e 0x14ac4a588d512d6)) (q (w 0x249c5368969004e 0x1654005893b0476 0xedc18a8ae28017 0xf7c0284029874e) (w 0x372403d8029115e 0xcac06e86a90f62 0x3041dc82430402 0x2a04493897312e2))))) (q (q (q (q (w 0x165446a823b03fa 0x14c47c80270a56 0x1a346668994804f 0x18f437b83d305ce) (w 0x33f44b785fb12e6 0x249c123852b1b4a 0x12a44ca4029981a 0x18f437b877f05ce)) (q (w 0x23e2019c3d315a6 0xa649d80530052 0x14e12383d305cd 0x1ee400580270051) (w 0x354a005c52b0016 0x1be409480430f7e 0x9e005896707a6 0x9c1a48a531735))) (q (q (w 0xdf4352800b12ce 0x1e0c56940278656 0x83400a87ef047e 0x223c1d6861f0626) (w 0x23542a0854b0da6 0x17cc1a786930c16 0x259c28a802712d2 0x25a42cb834f0016)) (q (w 0x32da00ac7310422 0x168c42684cb04de 0x40425b826b0b52 0x764447854b039e) (w 0x1be41088969002a 0x1cc40bc834f0a2a 0x2c4b388d50b2e 0x9e1e983ce802b)))) (q (q (q (w 0x28cc304833d12d1 0x25ac0e7802712e6 0x148c05080299296 0x544b7800b12ce) (w 0x10c2a580a08087 0x2902021c00b12ce 0x7fc64e8001007e 0x92c4db89d91196)) (q (w 0xf4c31e8033012e 0x1bec094894b12d6 0x1524354832b06fa 0x17dc00589670a86) (w 0x213403c8e488003 0x158c041802103b6 0x243c0788ac3058e 0x1b144e9853f0c12))) (q (q (w 0x44b9834f1466 0x1bec46a852309b6 0x10c1be801512de 0x259c2a5888f0a82) (w 0x1c7c3d840018016 0x164c22380f5006e 0x26dc1ee88af0342 0x25c0e1823f109a)) (q (w 0x18f40138033008a 0x1bec4a5896b07a6 0x223c2fb832b06fa 0x402185230052) (w 0x2c4b3801512de 0x61406d8ac28043 0x19c201bc6c50da6 0x202c38c85a9000e))))))) (q (q (q (q (q (q (w 0x2e743f7884d0fb6 0x148c37d820d0132 0x17dc005896709b6 0x462003c43b12de) (w 0xdc1d689510ac6 0x18244b480070c3e 0x844b9834f1466 0x148c26d8029111e)) (q (w 0x10c1be832b0002 0x235400a896f0df6 0xd5449d800b12ce 0x2a4c08b400192e2) (w 0x55a003c49d03de 0xc0c08d81db00e2 0x21341558563196e 0x15042a5888f000e))) (q (q (w 0x3740a5401592e6 0x4744268007111e 0x18f4291843b002a 0x25bc4b98cd309b6) (w 0x17cc3538b971502 0x2c4b3875112d2 0x1e00089271276 0x152c37d84db16f5)) (q (w 0x165c4b74015839e 0x2e5c4934015802a 0x59c14540218002 0x38c3d8825506ee) (w 0x1e446a8117029e 0x70c283402983de 0x67c21a88af007f 0x1e401480e91c62)))) (q (q (q (w 0x22bc21d803e8087 0xfe119819f12d2 0x366c30483c10389 0x9541bb8339060a) (w 0x45c0a780e30f62 0x1aa446a8043007e 0x1e400a888f03de 0x249c35680070a2a)) (q (w 0x136c49d86fb0002 0x844b7800b12ce 0x354c4b4403f92e2 0x232c4b98a330c12) (w 0x1f6c3ec8a1313b2 0x67c45781c30b52 0x7bc01f80c3029e 0x145403c8015111e))) (q (q (w 0x449386ad000e 0x259c26d893b0df6 0xfe010896f0016 0x121423f84f30139) (w 0x3a40cf8085138a 0xe0f780050006 0x18240e2829d1b15 0x1a7419c83051b36)) (q (w 0x1ec412a819b06ee 0x45c0a7802901c6 0x25c401f85410006 0x5444781ef0042) (w 0x2c4b388d500f2 0x449386ad1276 0x882001c0070a2a 0x243c3698635003a))))) (q (q (q (q (w 0x160cd8255172e 0x182414789251b35 0xddc34e869f000a 0x2e5c35682550336) (w 0xddc1288ac2800b 0x143d880218676 0x25c408b86ad11aa 0x449380030a82)) (q (w 0x140108070800b 0x45c35688d512e2 0x25ca002c001124e 0xc0469e863d03ea) (w 0x2e5c4b786fb0bee 0x75c003851511aa 0xc42684dd1276 0x249c08b800b12ce))) (q (q (w 0x164b880050002 0x18f44b983c11a19 0x75c46a8d3d0c76 0xe8a010c3010df6) (w 0x14fc30f89690ac6 0x235451989d30c12 0x32dc08d871e8053 0xa44b9863d0556)) (q (w 0x1bec2fb80210a82 0x144b88b9712de 0x145400089270d5a 0x137449d81d7000e) (w 0x2c4b38003109a 0xc00a888e8007 0x2c4b380070a2a 0x449386ad1276)))) (q (q (q (w 0x39408b8a428007 0x8ba002c1b301da 0xc0028235022e 0xe00089270d5a) (w 0x25c2002c8d50281 0x23541f48007978e 0x44435b40158006 0x7dc0f884228043)) (q (w 0xa2c11582ad0042 0xce41b5836d13ba 0x237c003402180ee 0x235400a81170042) (w 0x9c2002c003000a 0xee444740078bda 0x27fc03f40158a96 0x1ed43a28a75195e))) (q (q (w 0x30406e84ff0f7e 0x7c40fc888f109a 0x14493894b12d6 0x25bc35a85ef0a2a) (w 0x235459588af0b2e 0x2a944b4843b0b82 0xc4b886b7002a 0x3162010c00b12ce)) (q (w 0x18f437a859f1402 0x847158973196e 0x25bc26d88af002a 0x1adc2cb85151656) (w 0x2354002892712e2 0x16001800b12ce 0x187c0dc8a7d0da5 0x1f841dc8667111e)))))) (q (q (q (q (q (w 0x350c4178831145e 0x17dc31e86f509b6 0x259c3558cb70d26 0x2cac45783df0016) (w 0x1ab449388d50006 0x712010c005069e 0x59407380071532 0x60c18d860b0422)) (q (w 0x2cac010896f0092 0x1aac356800311aa 0xe2003c971000a 0x137428a8969002a) (w 0x844b787310422 0x7944268cb712e2 0x1aac00381b103f2 0x2c4b38003000a))) (q (q (w 0x25a4315802e8007 0x23e406082f704ae 0xbfc0b040058006 0x17e431e86f509c2) (w 0x4ec1418788800f 0x1449d86f902fe 0x2c4b3800712de 0xc47c82470daa)) (q (w 0x1be409d8452800f 0x1c42681f91276 0xc47c824707be 0x2c4b385730362) (w 0x7e4020893a800f 0x1fb45798431109a 0x25a421d82050256 0x14540a481450bde)))) (q (q (q (w 0x259c52286b506b6 0x1b5400188f90016 0x5600389270d5a 0x15cc49d83d71855) (w 0x2c4b3800311f2 0x137417f80108043 0x7e4522884d0a2a 0x17e431e86f50042)) (q (w 0x1c493801512de 0x23e400589670ae6 0x3e2003c1b10006 0x33c0608bb90ac6) (w 0x213428a854b09ba 0x7c40fc86b7111e 0x6c4005896711aa 0x192a00ac973069e))) (q (q (w 0x5cc70782270662 0x28bc3a982f706c2 0x1c1438589b70ebe 0x18fc3c4878d0f1e) (w 0x18402e81050c82 0x32945c980cd0832 0x17e412383d10276 0xa626d82fd0df6)) (q (w 0x4e39d85630025 0x18ec69e839f020d 0x29145b685150026 0x136c014892703f6) (w 0x25cc362894b11aa 0x2c4b386fb0bf2 0xc47c893b05fa 0x6c400a802992de))))) (q (q (q (q (w 0x8a200ac971000e 0x292017c9d303b2 0x213411181a9005a 0x2bcc1b084310652) (w 0x8343f787ed0f06 0xb94017861f0cea 0x20c3278b5b05b2 0xde40e089510202)) (q (w 0x249c12383d10276 0x17ec0c5896711aa 0x10ec519893b11f2 0x2132016c21112d2) (w 0x223c57981ef0862 0x51c09580dd0fda 0x10ec01681fb16da 0x5240a6821112d2))) (q (q (w 0x259c46a86b70a2a 0x542fd834f0016 0x23e44b8800712e6 0x25cc00a81a30006) (w 0x1e46a8971000e 0x1e644d3812b0201 0x25a428a843b0862 0xd6c6d68a810bde)) (q (w 0x25bc4b9834f0d6a 0x259c46a86fb0df2 0x24ec00188f90016 0x22bc0f1884d03ca) (w 0x15200ac971000e 0x1ab4493402d8a96 0x2a044b986b704b6 0x6c40058967005a)))) (q (q (q (w 0x24ec17d81db111e 0x19c2fd801503ca 0x1c45781e3109a 0x25ca01cc00311f2) (w 0x91c31e8927021e 0x28bc20f8267047e 0x1cc3c6878f0ebe 0x540f2893b031e)) (q (w 0xc47c80670bf6 0x22bc0f1884d09ba 0x25bc0058967000e 0xfe4b880390422) (w 0x18f449381fb12e5 0x28bc20f8267048e 0x23543c6878f0ebe 0xbec20d896f11f2))) (q (q (w 0xf3a021c97111f2 0x1161e4854b0a46 0x1ab40fd80af12e6 0xfc021813b124e) (w 0x137401c821112de 0x23544b585fb00ce 0x23e400589671296 0x79449d81b10006)) (q (w 0x78c42681db111e 0x544b88007115e 0x25a421d82b4800f 0xc0c788f906b6) (w 0x1e4c61d40158d5a 0x18f413388150073 0x259c00a896f09b6 0xc0c788f90016))))))))) (q (q (q (q (q (q (q (w 0x3134168876a802b 0x1ef43f0806f18ba 0x1f9c3f6879314ea 0x1a9c21d812b0fde) (w 0x1adc4b485150b82 0x5417e896f06b6 0x2c4b3894b12d6 0x1ab4001818f11f2)) (q (w 0x1a8416987b0802b 0x1c00188d504da 0x268a01fc19f0236 0x284c53a89d9188a) (w 0x18f4133880b1012 0x25a4108896f09b6 0x1aa401f80c3028e 0x22bc08d81530a2a))) (q (q (w 0x75c0e1888f109a 0x2c4b38015039e 0xc0c7800711f2 0x3741ed888e802b) (w 0x23541ad89690102 0xfe54085150d5a 0x2d6c0e183ff115d 0x492021c6ad0026)) (q (w 0x46c1ff8a0f05c6 0x22bc0e180288093 0xfc4b780430092 0x544b98a810a2a) (w 0x102c47c800b12ce 0xd2200ac003031e 0x85400d86870ef2 0x29d413b841f0bce)))) (q (q (q (w 0x20243c187650e32 0xd6415e8451102a 0x2c4b3894b12d6 0x249c1958247031e) (w 0x23e44b782fd002a 0x1e24480401b8006 0x2d6c1e482f7136e 0x23e44b7801b0c76)) (q (w 0x544938003031e 0x19f200dc973069e 0x2b9a00ecb5b003a 0xec406e85a302c6) (w 0x193c561888f039e 0x150428a86a9003a 0x18146b3862b14ce 0xeba00ec18f11aa))) (q (q (w 0x6c00e89690122 0x2c4b38973069e 0x249c195800311f2 0x13a4651401b802a) (w 0x155c0c388af05da 0x223c02084130576 0x1acc28a8ad70d9e 0x25a43028d67042e)) (q (w 0x1e240bf884d0412 0x25bc5098b430952 0xcc3be877f136e 0x91c00d83d315a6) (w 0x2c4b38015124e 0xc0c7800711f2 0x1bec589896e802b 0x259c00a86f912e6))))) (q (q (q (q (w 0x5443ba401b8016 0x91c1bc83af081e 0x7401f8926803b 0x25bc4b9801b12d2) (w 0x259c00a86fb0df2 0xc0c788f90016 0xc47c85fb12e2 0x1e2c5098b9a802b)) (q (w 0x88c2a5816f0186 0x4ec1e981f3111e 0x1adc493869903b2 0x25a40018007148a) (w 0x1be400a89710422 0x5ba00dc00b12ce 0xf4c2a5801d83a6 0x764493888f0276))) (q (q (w 0xc00a85230d5a 0x2c4b386f912d2 0x4ec1e9801c8067 0x762a586f90a46) (w 0x40201fc52304f1 0x168c2658cb7061a 0x6401f87db0b52 0xb4426801d124e)) (q (w 0x1c46a81cf0a96 0x25a447c85230816 0x2c4b386f90006 0x5410889730066) (w 0x7600a81d88033 0x6c00e8019111d 0x664b7897112e6 0x2f5c2a58c9501c1)))) (q (q (q (w 0xd9c19981091aa6 0x1e0c3b287bd06c2 0x187c10687ef0fda 0x22bc1e48083005e) (w 0x91c09d8b5b0e76 0x404493864f19d6 0x6435586c503f6 0x84429185fb12d2)) (q (w 0x259c09488d512e2 0x5400188f90016 0x114503401992de 0x223c0e78021115e) (w 0x7ec0ec81b312e6 0x259c4a588d512d6 0x6400a840b0016 0x1004080401b92e2))) (q (q (w 0xa431d88af16b6 0x9c69e8973069e 0x102c4a588d512d6 0x1bec2fc8659002a) (w 0x136c00188f905fa 0x6c49389710032 0x152c00589670a46 0x560058967039e)) (q (w 0x223a00cc01d12e1 0x24ea00ac019002a 0x664b880150182 0xbb415e82691015) (w 0x18f437a85230846 0x152c00a893b000e 0x6406e800b12ce 0x4ba00dc00311f2)))))) (q (q (q (q (q (w 0x6c4b98a810a2a 0x2c4b3854b0d52 0x6406e81a50656 0xf24028401b8006) (w 0x1aa419581a50036 0xc47c801901ba 0x18f46d5816a8033 0x32dc4b981b90dea)) (q (w 0xf241f583ed115e 0x136c66380108037 0x14541768309196e 0x2914211865d050a) (w 0x17e400a893b000e 0x1b54356800311f2 0x18f400589670dea 0x249c00d817512e2))) (q (q (w 0x5449d854b0032 0x25c2001c00b12ce 0x249c00189731a36 0x24ec00388d50032) (w 0x3f44b84003802a 0x249c1e480048033 0x1b544b88d1d0306 0x2354001896f0032)) (q (w 0xe00a893b000e 0x223c00a823d1275 0x2b443540038006 0xd2410a82190d1e) (w 0x40c4934005868a 0x1341bd400780ea 0x661f38100802b 0x72a00dc4f10531)))) (q (q (q (w 0x344b9401d81ae 0x2e006800a8043 0x6ac04740278842 0x9e0608027001a) (w 0x27da014c58701a9 0xf241e98973069e 0xbe0698bd6805b 0x3dc02f80c501fd)) (q (w 0x1cdc0be805b027e 0xd54054802f0f7e 0x17042f981c7070a 0xbe06986a50876) (w 0x98401780d30135 0x223c43680271276 0x40ec800d12d2 0x4f2017c00d004e))) (q (q (w 0xa9c44740338dee 0x14fc56187f10a82 0xd3c45785890326 0x21b401980fb12e6) (w 0x48c013800112de 0x2e429f4033801a 0x25cc1a7864d0b12 0x160c651403f91aa)) (q (w 0x7ac00d82f10732 0x741c8884d0626 0x1cbc63f8c4b19de 0xd54054850d0efa) (w 0x170405588d512d6 0x29a410f80fb115e 0x17cc1be832b0876 0x1ac447401b81ae))))) (q (q (q (q (w 0x6c2a0855d09fe 0x35c07d88af005a 0x182c210800d0876 0xdf41228033164e) (w 0xbc19580270266 0x149c000886c8037 0x9c00d8001801a 0x1084065804a801b)) (q (w 0x2e005800d0226 0x29d44ec89951381 0x2ed4394401b8c7a 0xcb41978219000a) (w 0x17ec1a483450d1e 0x8940608132800b 0x2d5a016c261071e 0x7b40e380d301ea))) (q (q (w 0xbf40ec8101021a 0x25bc06081330dee 0x1ab40fd835b0042 0x912010c02d11aa) (w 0x62016c3790422 0x18146b380b909ca 0xb400588d50c56 0x107c09683408033)) (q (w 0x1e243ad8995080a 0x18f437b801b00a6 0xe144b785f905fa 0x9841e9800310da) (w 0xb6302800a8037 0x9c49d83d30031 0x9341e880188067 0x9c49d8033007e)))) (q (q (q (w 0x74143884c8033 0x43f887770e6a 0x44c006862b041e 0xb449d83850032) (w 0x66001886d004e 0x7600c8639124d 0x44c00e86050095 0x21b400c8927172e)) (q (w 0xcac06440198006 0x6401d401d87a6 0x84402540198006 0xc43680190226) (w 0x7242a58ce68033 0x108a016c6f50a2a 0x19ba019c31503d2 0xbfc27080631882))) (q (q (w 0x32dc1f28033109a 0x145431e86f5005a 0x1af436286b712e6 0xc43688d50d26) (w 0xb600c896f0bf2 0xbfc0318c411a5d 0x22bc65b8a2a8077 0x145401d884d0066)) (q (w 0x2d44938a4507c6 0x17e446a89730dea 0xc436801912de 0xc077886c8077) (w 0x10e0cc8926807f 0x1b4c30f803f0075 0xe9c20b8225005a 0x21b44b383b70182))))))) (q (q (q (q (q (q (w 0xee444781130006 0x9c0118926805b 0x1ddc28a83b48047 0x105c0d581df0d6e) (w 0x234060800310da 0x223c4b381c90226 0x8c001886d0772 0x1cdc3f28ae8804f)) (q (w 0x1a4077813f12e6 0x25bc0608417044a 0x259c0e481130032 0xc43683b9111e) (w 0x1454011802d0a82 0x9e0138927148a 0x34f42b185410de5 0x4c26d863b0022))) (q (q (w 0x17e446a8a810a2a 0x1bec089838f05fa 0x21b40ea801912de 0x46013893b0006) (w 0x136c160803912ad 0x1bec1c782fd0a52 0x444b9863d03aa 0x644b781130bf2)) (q (w 0x9c49d800310da 0xc292886c8023 0x293c08a80048027 0x30ec3c4878b14ea) (w 0x1aa41c7894b12d6 0x25bc001886d01ae 0x44c013893b0032 0x18e4010860c800b)))) (q (q (q (w 0x44c00c800310da 0x8400180928043 0xf141e480b6805b 0x2e444780f30a4e) (w 0x25cc01681710aba 0x25bc17e80050dee 0x9c49d838f0032 0x1ab4089800310da)) (q (w 0x16010801112ce 0x2f40b48d29023d 0x25414e88d50b72 0x5403e402d87f6) (w 0x28c053802b013e 0x21c2768d7f095a 0xb42c180090c62 0x2354561809507f6))) (q (q (w 0x157401486ad0032 0x6f445781c7111e 0xc43681d1109a 0x140d880271276) (w 0x10b200ac01112ce 0x13b430f84ad0056 0x1a9c004821d010e 0x544b48177001e)) (q (w 0x25cc31e86f70052 0x223c457855d16aa 0x7440e381bd109a 0x259c01080050362) (w 0xbf4001886d0022 0x25bc08980271276 0x6f409a40058032 0x23543798589115e))))) (q (q (q (q (w 0x25cc001886d071e 0x44c00c82470036 0x1449380271276 0x1ba432981008013) (w 0x1b141a7855901b2 0x64123801b12e6 0x223c0aa88d50172 0x1449380090aba)) (q (w 0x21b4013893b071e 0x2bba004c1130006 0x136c03482d702c6 0x17e4001886d0026) (w 0x91c00d897305fa 0x1bec00289270226 0x644b7800912ce 0xda002c0271276))) (q (q (w 0x7540df803d0c3e 0x482004c40b0df6 0x22435383490ee6 0xc436832b0702) (w 0x213444784170086 0x2449d803315ee 0x2f844b3852909b6 0x17dc001886d11aa)) (q (w 0x18ec152829d12de 0x1b1437582e305ba 0x646b78563024a 0x8c54b40098d56) (w 0x13c11040118006 0x1f045e580bb072a 0x61449389d31b72 0x4449d81bf07a2)))) (q (q (q (w 0xb741718009115e 0x3cc375829d054a 0xc46a83c9024a 0x1aac36280050032) (w 0x10ec07a81ba8027 0x249c0538db9109a 0xb1c2c8800b0b62 0x14544b4800f01e2)) (q (w 0x21b446a86b7154a 0x25bc2fb80050006 0xa746b780f3115e 0x1b1437582dd05d2) (w 0x274c00c81250d56 0x259c0b8800a801f 0x61400740158df6 0x3cc14e82a5037e))) (q (q (w 0x102c3558019024a 0x3e001886d0716 0x86c09881850029 0x4c355801912de) (w 0x1c45781bd0716 0x3c0d7800310da 0x56493832b0816 0x14a426d86fb0b4d)) (q (w 0x158c00a858512ce 0x22bc0de801912de 0x1c1c487810fc2 0x249c001886d0026) (w 0x15740c0888e802b 0x1bcc2a08b6b12ce 0x1e0452787e1002a 0x249c00383890efa)))))) (q (q (q (q (q (w 0x4c00c896f11aa 0x56001886d0716 0x1e645fb80251099 0x16cc103843b0572) (w 0x21b44b785f70aba 0x39dc4b48a630006 0x362c0028a450a2a 0x3c46a801507fa)) (q (w 0x11ec37484c505d2 0x1b1400c86ab02da 0x860018cec8037 0x362c01085ab0035) (w 0x3c00a8a4507fa 0x1dda007c6c511aa 0x149c3f8843504be 0x18cc11684170bba))) (q (q (w 0x21b4005855d0c12 0x249c17080050006 0x10046c5854107fe 0x1b14007800911aa) (w 0x259c37d80de8017 0x249c6c585410016 0x3c00483ff0802 0x25bc001886d11aa)) (q (w 0x2600986c50032 0x2600480111275 0x2a94493800d0a59 0x1aac00486b703f6) (w 0x26002800311aa 0x30449d81d5079d 0x644b7894b12d6 0x259c292800912e6)))) (q (q (q (w 0xf242a0800310da 0x7b40d982408017 0x3449381010d5a 0x2c2a9820f19b2) (w 0x25a2005c00511aa 0x252c4b5820f0062 0x244b9801912de 0x24ec30f800f800a)) (q (w 0xf2400580c10da6 0x7845e680b28017 0x76410983f5006a 0x20ac4d3832303ba) (w 0x3449d89271382 0x25a42e0852d0046 0x1ad455286b70bde 0xf2400586930d7a))) (q (q (w 0x644b7800311aa 0x2e002800912e6 0x6cc1b982510201 0xbc296400d8d5a) (w 0xc55286b70a2a 0x14005800d124e 0x4280401191aa 0x1e2c4f48a130a82)) (q (w 0x34c342815b0c3e 0x1bdc0c683d3001e 0x3040ec893b111e 0x18f4001886d0022) (w 0x644b7800912e6 0x14005800d124e 0x924085400191aa 0x9cc005c7910fca))))) (q (q (q (q (w 0x4e439687350e6e 0xce41b980f5047e 0xe2c156821b0956 0x5d410180d103aa) (w 0x14a42fb86ad0816 0x10e42b385a6801b 0x1e4c4d387e1003e 0x308c3fd87f30ff2)) (q (w 0x18244b485c10d4e 0x25ac1458295047e 0x7541c5863d1296 0xc43685290bee) (w 0x1cdc005400f89b6 0x15c667813f0e6a 0x21340068311001e 0x25ac29484db13d6))) (q (q (w 0x7541c588d51296 0x21b40688041115e 0x25ac00682bf0006 0xc43688d51296) (w 0x622005c041115e 0x2c493818d0d0a 0x18f4001886d02ea 0x25ca005c40b12de)) (q (w 0x7540008009003a 0x98a006c00310da 0xca429486a901ae 0xfec72f837301ea) (w 0x3449386ad04a2 0x22bc005888f1586 0x23541c581d50082 0x1400c800310da)))) (q (q (q (w 0x2e000800912e6 0x2904353832d0471 0x92415985711a46 0x1d1c33385a70a8a) (w 0x1cdc5278a2f0fca 0x252c4b5872f0e66 0x400489730c7a 0x72446a8bc70592)) (q (w 0x2c49d83b9111e 0xc43685290bee 0x3600c896f09b6 0xfa400383e50065) (w 0x48409c884d01ea 0xe9c1db8005001a 0x420b88d5178e 0x24ec1dc888f0392))) (q (q (w 0xc43685290016 0x7141058bca800f 0x15c032828b109a 0x171c333400d90da) (w 0x1e74517834d08e6 0x4dc3978733149e 0xca44b486a7001a 0x237c1288e7701ea)) (q (w 0xe0449386ad07d2 0x17dc29484db000e 0x25bc00489730c7a 0x27745e383b70032) (w 0x105c46a8005074e 0xee444781c90002 0xc436800b1276 0xf)))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,16979247156),(1,1253462),(2,16979918934),(3,139096811642966),(4,17114832982),(11,87),(12,16980516950),(17,139103321989206),(161,96718788228421268019732519),(202,316947713075285786767311413293),(259,229254952820761),(283,3894539594938741948066227997286425),(295,262460819745340580137078677510),(359,1612345847780466735),(1119,14093889002892771729467),(1121,1612358493171130438),(1553,1612349146718314534),(1851,15369429161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2566788 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (w 0x11c12782cf0285 0x20ac61188c3117e 0x654103878b0fe6 0x39dc4b485c10d4e) (w 0x8dc2fb838b124e 0x1c4b380231276 0x984001886d12d6 0x244b9863d000a)) (q (w 0x6000801912de 0x1bd449d802312cd 0x25cc00c896f0dee 0x5c4b880010012) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h41 h42 h51 h59 h62 h92 h94 h100 h107 h122 h124 h128
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2566788 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3816,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z830,Z1599,(R u36 Z2663 36)⟩,⟨⟨Z262,Z3942,Z262,Z262⟩,Z1016,(R u101 Z1892 101),(R Z2910 u128 128)⟩,⟨⟨Z521,Z4029,Z521,Z521⟩,Z1202,(R u42 (R Z2140 u41 41) 42),Z3318⟩,⟨⟨(R u94 Z703 94),Z4142,(R u94 Z703 94),(R u94 Z703 94)⟩,Z1397,Z2411,Z3578⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,Z903,(R u94 Z1646 94),Z2765⟩,⟨⟨Z400,Z3962,Z400,Z400⟩,(R u85 Z1064 85),(R u101 Z1933 101),(R u121 Z2944 121)⟩,⟨⟨Z555,Z4050,Z555,Z555⟩,Z1229,(R u36 Z2232 36),Z3375⟩,⟨Z769,(R u85 Z1493 85),Z2457,Z3660⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3900,(R u1 Z99 1),(R u1 Z99 1)⟩,Z941,(R u42 Z1732 42),(R u51 Z2813 51)⟩,⟨⟨Z455,Z3982,Z455,Z455⟩,(R u85 Z1109 85),Z1983,(R u57 Z3118 57)⟩,⟨⟨Z593,Z4073,Z593,Z593⟩,Z1296,Z2329,Z3452⟩,⟨Z786,(R u94 Z1546 94),(R u57 (R u51 Z2490 51) 57),Z3716⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3922,(R u36 Z157 36),(R u36 Z157 36)⟩,Z989,(R u36 Z1830 36),Z2867⟩,⟨⟨Z480,Z4008,Z480,Z480⟩,(R u85 Z1167 85),Z2031,(R Z3233 u59 59)⟩,⟨⟨Z622,(R Z4100 u62 62),Z622,Z622⟩,(R Z1363 u59 59),(R Z2377 u106 106),Z3512⟩,⟨Z807,Z1574,(R u51 Z2607 51),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z849 1) 21),Z1605,(R u124 Z2688 124)⟩,⟨⟨(R Z296 u69 69),Z3946,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1034,(R u101 Z1898 101),(R u57 Z2918 57)⟩,⟨⟨Z529,Z4034,Z529,Z529⟩,Z1216,Z2188,Z3323⟩,⟨⟨Z719,Z4147,Z719,Z719⟩,Z1405,Z2418,Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,Z920,(R u37 (R u1 Z1672 1) 37),(R Z2778 u62 62)⟩,⟨⟨Z404,Z3966,Z404,Z404⟩,(R u85 Z1069 85),(R u101 Z1939 101),(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z565,Z4056,Z565,Z565⟩,Z1235,(R u36 Z2241 36),Z3424⟩,⟨Z773,(R u94 Z1532 94),Z2461,Z3666⟩⟩,⟨⟨⟨Z113,Z3904,Z113,Z113⟩,(R u51 Z946 51),(R u36 Z1770 36),(R u51 Z2824 51)⟩,⟨⟨Z465,Z3986,Z465,Z465⟩,Z1129,(R u101 Z2000 101),(R u121 Z3138 121)⟩,⟨⟨Z604,Z4078,Z604,Z604⟩,(R Z1311 u30 30),(R u42 Z2340 42),Z3463⟩,⟨Z790,Z1553,Z2562,Z3722⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3926,(R u36 Z161 36),(R u36 Z161 36)⟩,Z995,(R u36 Z1839 36),Z2881⟩,⟨⟨Z496,(R Z4014 u62 62),Z496,Z496⟩,(R u85 Z1171 85),Z2047,(R Z3258 u128 128)⟩,⟨⟨Z648,(R Z4125 u107 107),Z648,Z648⟩,(R Z1367 u59 59),Z2386,Z3521⟩,⟨Z811,Z1584,(R (R u51 Z2618 51) u59 59),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z875 65) 85),(R Z1627 u30 30),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z323 u5 5),Z3952,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1039 u92 92),(R u37 Z1907 37),(R (R u57 (R Z2929 u41 41) 57) u59 59)⟩,⟨⟨Z534,(R Z4040 u107 107),Z534,Z534⟩,Z1220,(R (R Z2194 u41 41) u59 59),Z3331⟩,⟨⟨Z749,(R Z4159 u62 62),Z749,Z749⟩,Z1447,(R Z2430 u107 107),Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,Z924,(R u101 (R u65 Z1703 65) 101),Z2796⟩,⟨⟨(R Z429 u41 41),Z3972,(R Z429 u41 41),(R Z429 u41 41)⟩,(R u21 Z1079 21),(R u37 Z1959 37),(R u124 Z3086 124)⟩,⟨⟨Z576,Z4061,Z576,Z576⟩,(R u57 Z1248 57),(R u37 Z2278 37),Z3434⟩,⟨Z777,(R u94 Z1538 94),Z2468,Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3910,(R u65 Z126 65),(R u65 Z126 65)⟩,Z967,(R u51 (R u36 Z1775 36) 51),Z2842⟩,⟨⟨Z471,Z3991,Z471,Z471⟩,(R u21 Z1142 21),Z2019,(R u94 Z3204 94)⟩,⟨⟨Z613,Z4086,Z613,Z613⟩,(R u94 Z1331 94),(R Z2353 u62 62),Z3491⟩,⟨Z794,Z1559,Z2568,Z3746⟩⟩,⟨⟨⟨Z175,Z3932,Z175,Z175⟩,Z1006,(R u36 Z1843 36),Z2885⟩,⟨⟨(R Z507 u106 106),Z4018,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1189,Z2057,(R Z3262 u128 128)⟩,⟨⟨(R Z669 u69 69),(R (R Z4131 u62 62) u107 107),(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1388 u92 92),Z2390,Z3563⟩,⟨Z815,Z1588,(R u51 Z2648 51),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3835,(R u1 Z37 1),(R u1 Z37 1)⟩,Z897,Z1631,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z344,Z3957,Z344,Z344⟩,(R u21 Z1046 21),(R u37 Z1911 37),(R u121 Z2938 121)⟩,⟨⟨Z543,Z4045,Z543,Z543⟩,Z1225,(R u42 (R u36 Z2225 36) 42),Z3339⟩,⟨⟨Z757,Z4164,Z757,Z757⟩,(R u94 (R u85 Z1482 85) 94),Z2439,Z3653⟩⟩,⟨⟨⟨Z88,Z3896,Z88,Z88⟩,Z930,(R u36 Z1724 36),Z2803⟩,⟨⟨(R u65 Z443 65),Z3977,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u94 (R u85 Z1104 85) 94),(R u37 Z1970 37),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩,⟨⟨Z588,Z4066,Z588,Z588⟩,(R u121 Z1274 121),(R u101 Z2313 101),Z3445⟩,⟨Z781,(R u94 Z1542 94),(R Z2485 u128 128),Z3710⟩⟩,⟨⟨⟨Z149,Z3918,Z149,Z149⟩,Z983,(R u36 Z1819 36),Z2859⟩,⟨⟨Z476,Z4000,Z476,Z476⟩,(R u85 Z1157 85),Z2025,Z3220⟩,⟨⟨(R Z617 u92 92),Z4094,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1346,Z2369,Z3505⟩,⟨Z801,Z1566,(R Z2591 u122 122),Z3758⟩⟩,⟨⟨⟨Z184,(R Z3938 u62 62),Z184,Z184⟩,Z1012,(R u37 (R Z1888 u5 5) 37),Z2904⟩,⟨⟨Z516,(R Z4024 u107 107),Z516,Z516⟩,Z1197,(R (R Z2112 u106 106) u107 107),Z3274⟩,⟨⟨Z684,Z4136,Z684,Z684⟩,(R Z1392 u92 92),Z2399,Z3570⟩,⟨Z820,Z1595,(R u51 Z2654 51),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z836 1) 21),Z1600,(R u36 Z2666 36)⟩,⟨⟨(R Z270 u5 5),Z3943,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1021,(R u101 Z1894 101),(R Z2911 u128 128)⟩,⟨⟨Z522,Z4030,Z522,Z522⟩,Z1213,(R u42 (R Z2141 u41 41) 42),Z3319⟩,⟨⟨(R u94 Z705 94),Z4143,(R u94 Z705 94),(R u94 Z705 94)⟩,Z1399,Z2412,Z3579⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,Z904,(R (R Z1657 u92 92) u128 128),Z2766⟩,⟨⟨Z401,Z3963,Z401,Z401⟩,(R u85 Z1065 85),(R u101 Z1934 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z560 u107 107),Z4051,(R Z560 u107 107),(R Z560 u107 107)⟩,Z1230,(R u42 (R u36 Z2234 36) 42),Z3390⟩,⟨Z770,(R u94 Z1527 94),Z2458,Z3661⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3901,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u51 Z943 51),(R (R Z1760 u100 100) u106 106),Z2814⟩,⟨⟨Z459,Z3983,Z459,Z459⟩,(R u94 (R u85 Z1110 85) 94),(R u101 Z1986 101),(R u57 Z3124 57)⟩,⟨⟨Z595,Z4074,Z595,Z595⟩,Z1302,(R u42 Z2330 42),Z3454⟩,⟨Z787,(R u94 Z1547 94),(R Z2537 u115 115),Z3718⟩⟩,⟨⟨⟨Z158,Z3923,Z158,Z158⟩,Z991,(R u36 Z1831 36),Z2869⟩,⟨⟨Z486,Z4009,Z486,Z486⟩,(R u85 Z1168 85),Z2035,(R Z3234 u59 59)⟩,⟨⟨(R Z643 u5 5),Z4101,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1364 u59 59),Z2382,Z3514⟩,⟨Z808,Z1580,(R u51 Z2613 51),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z862 65) 85),Z1606,(R u124 Z2691 124)⟩,⟨⟨(R Z297 u69 69),Z3947,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1036 u92 92),(R u101 Z1901 101),(R u57 Z2923 57)⟩,⟨⟨Z531,Z4035,Z531,Z531⟩,Z1217,(R (R Z2191 u41 41) u59 59),Z3325⟩,⟨⟨Z724,Z4154,Z724,Z724⟩,Z1406,Z2424,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,Z921,(R u37 (R u1 Z1678 1) 37),Z2790⟩,⟨⟨Z405,Z3967,Z405,Z405⟩,(R u85 Z1073 85),(R u101 Z1941 101),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z568,Z4057,Z568,Z568⟩,(R u57 Z1239 57),(R u124 Z2268 124),Z3427⟩,⟨Z774,(R u94 Z1533 94),Z2462,Z3668⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3905,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u51 Z954 51),(R u51 (R u36 Z1771 36) 51),Z2830⟩,⟨⟨(R u42 Z466 42),Z3987,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u21 Z1130 21),Z2011,(R u121 Z3143 121)⟩,⟨⟨Z606,(R Z4083 u107 107),Z606,Z606⟩,Z1312,(R u42 Z2342 42),Z3467⟩,⟨Z791,Z1554,Z2563,Z3724⟩⟩,⟨⟨⟨Z162,Z3927,Z162,Z162⟩,Z997,(R u36 Z1840 36),Z2882⟩,⟨⟨Z497,Z4015,Z497,Z497⟩,Z1180,Z2051,(R Z3259 u128 128)⟩,⟨⟨Z651,(R Z4127 u107 107),Z651,Z651⟩,Z1379,Z2387,Z3522⟩,⟨Z812,Z1585,(R (R u51 Z2619 51) u59 59),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3831,(R u65 Z32 65),(R u65 Z32 65)⟩,Z883,(R Z1628 u30 30),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z331,Z3953,Z331,Z331⟩,(R Z1040 u92 92),(R u37 Z1908 37),(R u121 Z2935 121)⟩,⟨⟨Z536,Z4041,Z536,Z536⟩,Z1221,(R (R Z2196 u41 41) u59 59),Z3333⟩,⟨⟨Z751,Z4160,Z751,Z751⟩,(R u94 (R u85 Z1475 85) 94),(R Z2434 u107 107),Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,Z925,(R u101 (R u65 Z1704 65) 101),Z2797⟩,⟨⟨(R u65 Z434 65),Z3973,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1080 21),(R u37 Z1960 37),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨Z579,(R Z4063 u62 62),Z579,Z579⟩,(R u57 Z1251 57),(R u37 Z2285 37),Z3436⟩,⟨Z778,(R u94 Z1539 94),Z2474,Z3696⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3913,(R u65 Z128 65),(R u65 Z128 65)⟩,Z968,(R u51 Z1782 51),Z2852⟩,⟨⟨(R u42 Z472 42),(R Z3997 u107 107),(R u42 Z472 42),(R u42 Z472 42)⟩,(R u21 Z1144 21),(R u36 Z2022 36),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z614 u92 92),Z4087,(R Z614 u92 92),(R Z614 u92 92)⟩,(R (R Z1338 u92 92) u122 122),Z2358,Z3495⟩,⟨Z795,Z1560,Z2580,Z3749⟩⟩,⟨⟨⟨Z178,Z3934,Z178,Z178⟩,Z1007,(R u36 Z1844 36),Z2886⟩,⟨⟨(R Z510 u106 106),Z4019,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1191,(R Z2058 u100 100),Z3263⟩,⟨⟨(R Z670 u69 69),(R Z4132 u107 107),(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1389 u92 92),Z2392,Z3564⟩,⟨Z816,Z1589,(R u51 (R u36 Z2650 36) 51),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3841,(R u1 Z38 1),(R u1 Z38 1)⟩,Z898,(R Z1632 u30 30),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z349 u69 69),(R Z3959 u62 62),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1913 37),(R u121 Z2939 121)⟩,⟨⟨Z544,Z4046,Z544,Z544⟩,Z1226,(R u42 Z2227 42),Z3341⟩,⟨⟨Z761,(R Z4167 u62 62),Z761,Z761⟩,(R u85 Z1487 85),Z2443,Z3654⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3897,(R u1 Z90 1),(R u1 Z90 1)⟩,Z932,(R u42 (R u36 Z1726 36) 42),Z2806⟩,⟨⟨(R u65 Z446 65),(R Z3979 u62 62),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1105 85),(R u37 Z1971 37),(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z589,(R Z4069 u107 107),Z589,Z589⟩,(R u121 Z1277 121),(R u101 Z2317 101),Z3446⟩,⟨Z782,(R u94 Z1543 94),(R Z2486 u128 128),Z3712⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3919,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z984 u115 115),(R u36 Z1821 36),Z2861⟩,⟨⟨(R u42 Z477 42),Z4001,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u85 Z1158 85),(R u36 Z2028 36),Z3227⟩,⟨⟨Z618,Z4095,Z618,Z618⟩,Z1347,Z2370,Z3508⟩,⟨Z804,Z1569,(R Z2592 u122 122),Z3759⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3939,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1013,(R u101 Z1889 101),(R Z2906 u128 128)⟩,⟨⟨Z518,Z4025,Z518,Z518⟩,Z1199,(R u42 Z2135 42),Z3284⟩,⟨⟨(R Z694 u30 30),Z4137,(R Z694 u30 30),(R Z694 u30 30)⟩,Z1393,Z2400,Z3572⟩,⟨Z821,Z1596,(R u51 (R u36 Z2657 36) 51),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z842 1) 21),Z1601,(R u124 Z2684 124)⟩,⟨⟨Z284,Z3944,Z284,Z284⟩,Z1022,(R u101 Z1895 101),(R u57 Z2915 57)⟩,⟨⟨Z524,(R Z4032 u62 62),Z524,Z524⟩,Z1214,(R u42 (R Z2142 u41 41) 42),Z3321⟩,⟨⟨(R u94 Z707 94),Z4144,(R u94 Z707 94),(R u94 Z707 94)⟩,Z1400,Z2416,Z3609⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,Z906,Z1659,Z2769⟩,⟨⟨Z402,Z3964,Z402,Z402⟩,(R u85 Z1066 85),(R u101 Z1936 101),(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R Z561 u107 107),Z4052,(R Z561 u107 107),(R Z561 u107 107)⟩,Z1231,(R u42 Z2236 42),Z3410⟩,⟨Z771,(R u94 Z1529 94),Z2459,Z3663⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3902,(R u1 Z103 1),(R u1 Z103 1)⟩,Z944,(R (R Z1762 u100 100) u106 106),Z2815⟩,⟨⟨Z460,Z3984,Z460,Z460⟩,(R u94 (R u85 Z1111 85) 94),(R u101 Z1987 101),(R u121 Z3132 121)⟩,⟨⟨Z598,Z4075,Z598,Z598⟩,(R Z1309 u30 30),Z2333,Z3458⟩,⟨Z788,(R u94 Z1550 94),Z2541,Z3719⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3924,(R u36 Z159 36),(R u36 Z159 36)⟩,Z992,(R u36 Z1834 36),Z2873⟩,⟨⟨Z488,Z4010,Z488,Z488⟩,(R u85 Z1169 85),Z2045,(R Z3236 u59 59)⟩,⟨⟨Z645,Z4102,Z645,Z645⟩,(R Z1365 u59 59),Z2383,Z3515⟩,⟨Z809,Z1582,(R (R u51 Z2615 51) u59 59),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z868 65) 85),Z1612,(R (R Z2696 u100 100) u115 115)⟩,⟨⟨(R Z298 u69 69),Z3948,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1037 u92 92),(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57)⟩,⟨⟨Z532,Z4036,Z532,Z532⟩,Z1218,(R Z2192 u41 41),Z3327⟩,⟨⟨Z747,Z4155,Z747,Z747⟩,Z1408,Z2428,Z3616⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,Z922,(R u101 (R u65 Z1692 65) 101),Z2793⟩,⟨⟨Z406,Z3968,Z406,Z406⟩,(R u85 (R Z1075 u69 69) 85),Z1957,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z570,Z4059,Z570,Z570⟩,(R u57 Z1242 57),(R (R (R Z2271 u100 100) u106 106) u107 107),Z3432⟩,⟨Z775,(R u94 Z1536 94),Z2463,Z3670⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3908 u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u51 Z956 51),(R u51 (R u36 Z1773 36) 51),Z2840⟩,⟨⟨(R u42 Z469 42),Z3988,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u21 Z1133 21),(R u36 Z2016 36),(R u121 Z3144 121)⟩,⟨⟨Z609,(R Z4084 u107 107),Z609,Z609⟩,(R Z1313 u30 30),Z2344,Z3471⟩,⟨Z792,Z1557,Z2565,Z3742⟩⟩,⟨⟨⟨Z172,(R Z3930 u107 107),Z172,Z172⟩,Z1003,(R u36 Z1841 36),Z2883⟩,⟨⟨Z499,Z4016,Z499,Z499⟩,Z1182,Z2052,(R Z3260 u128 128)⟩,⟨⟨(R Z666 u69 69),(R Z4128 u107 107),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1381,Z2388,Z3524⟩,⟨Z813,Z1586,(R (R u51 Z2620 51) u59 59),Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3832,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z894,(R Z1629 u30 30),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z334,Z3955,Z334,Z334⟩,(R Z1041 u92 92),(R u37 Z1909 37),(R u121 Z2936 121)⟩,⟨⟨Z539,Z4042,Z539,Z539⟩,Z1222,Z2223,Z3335⟩,⟨⟨Z753,Z4161,Z753,Z753⟩,(R u94 (R u85 Z1478 85) 94),Z2435,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3892,(R u65 Z71 65),(R u65 Z71 65)⟩,Z927,Z1712,Z2799⟩,⟨⟨(R u65 Z437 65),Z3975,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1083 21),(R u37 Z1961 37),(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z582,Z4064,Z582,Z582⟩,(R u121 Z1265 121),(R u101 Z2304 101),Z3437⟩,⟨Z779,(R u94 Z1540 94),(R Z2482 u128 128),Z3707⟩⟩,⟨⟨⟨Z139,Z3914,Z139,Z139⟩,Z970,(R u51 Z1785 51),(R Z2855 u115 115)⟩,⟨⟨(R u42 Z474 42),(R Z3998 u107 107),(R u42 Z474 42),(R u42 Z474 42)⟩,(R u21 Z1145 21),(R u36 Z2023 36),Z3211⟩,⟨⟨(R Z615 u92 92),Z4088,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1341,Z2359,Z3500⟩,⟨Z796,Z1562,(R Z2588 u122 122),Z3752⟩⟩,⟨⟨⟨Z179,Z3935,Z179,Z179⟩,Z1010,(R u37 Z1873 37),Z2897⟩,⟨⟨Z512,Z4020,Z512,Z512⟩,Z1193,(R Z2059 u100 100),Z3272⟩,⟨⟨Z671,Z4133,Z671,Z671⟩,(R Z1390 u92 92),Z2394,Z3568⟩,⟨Z818,Z1591,(R u51 Z2651 51),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,Z899,(R u94 Z1634 94),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z352 u69 69),Z3960,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1060 85),Z1931,(R u121 Z2941 121)⟩,⟨⟨Z546,(R Z4048 u62 62),Z546,Z546⟩,Z1227,(R u36 Z2228 36),Z3345⟩,⟨Z763,(R u85 Z1488 85),Z2451,Z3656⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3898,(R u1 Z91 1),(R u1 Z91 1)⟩,Z934,(R u42 (R u36 Z1727 36) 42),(R u51 Z2811 51)⟩,⟨⟨(R u65 Z447 65),Z3980,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1106 85),(R u37 Z1972 37),Z3105⟩,⟨⟨Z590,Z4070,Z590,Z590⟩,Z1282,(R u101 Z2322 101),Z3447⟩,⟨Z783,(R u94 Z1544 94),(R Z2487 u128 128),Z3713⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3920,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z985 u115 115),(R u36 Z1822 36),Z2862⟩,⟨⟨(R u42 Z478 42),Z4002,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u85 Z1159 85),(R u36 Z2029 36),Z3231⟩,⟨⟨Z619,Z4096,Z619,Z619⟩,Z1349,Z2371,Z3509⟩,⟨Z805,Z1571,(R Z2593 u122 122),Z3760⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3940,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1014,(R u101 Z1890 101),(R Z2907 u128 128)⟩,⟨⟨Z519,Z4026,Z519,Z519⟩,Z1200,(R u42 (R Z2138 u41 41) 42),(R (R Z3290 u60 60) u62 62)⟩,⟨⟨(R Z697 u30 30),(R Z4139 u62 62),(R Z697 u30 30),(R Z697 u30 30)⟩,Z1395,Z2401,Z3574⟩,⟨Z822,Z1597,(R u36 Z2659 36),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z847 1) 21),Z1603,Z2686⟩,⟨⟨Z288,Z3945,Z288,Z288⟩,Z1031,(R u101 Z1896 101),(R u57 Z2916 57)⟩,⟨⟨Z528,Z4033,Z528,Z528⟩,Z1215,(R u42 Z2143 42),Z3322⟩,⟨⟨(R u94 Z717 94),(R Z4146 u62 62),(R u94 Z717 94),(R u94 Z717 94)⟩,Z1402,Z2417,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,Z908,(R u37 (R u1 Z1666 1) 37),(R Z2777 u62 62)⟩,⟨⟨Z403,Z3965,Z403,Z403⟩,(R u85 Z1068 85),(R u101 Z1937 101),(R u57 Z2955 57)⟩,⟨⟨(R Z564 u107 107),(R Z4055 u107 107),(R Z564 u107 107),(R Z564 u107 107)⟩,Z1232,(R u42 (R u36 Z2238 36) 42),Z3412⟩,⟨Z772,(R u94 Z1530 94),Z2460,Z3665⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3903,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u51 Z945 51),Z1765,(R u51 Z2823 51)⟩,⟨⟨(R u42 Z463 42),Z3985,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u85 Z1112 85),(R u101 Z1998 101),(R u121 Z3137 121)⟩,⟨⟨Z600,(R Z4077 u62 62),Z600,Z600⟩,(R Z1310 u30 30),(R u42 Z2336 42),Z3460⟩,⟨Z789,(R u94 Z1551 94),Z2560,Z3721⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3925,(R u36 Z160 36),(R u36 Z160 36)⟩,Z994,(R u36 Z1837 36),Z2880⟩,⟨⟨Z491,(R Z4013 u62 62),Z491,Z491⟩,(R u85 Z1170 85),Z2046,(R Z3237 u59 59)⟩,⟨⟨Z647,(R Z4124 u107 107),Z647,Z647⟩,(R Z1366 u59 59),Z2385,Z3517⟩,⟨Z810,Z1583,(R (R u51 Z2616 51) u59 59),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z873 65) 85),Z1615,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z300,(R Z3951 u107 107),Z300,Z300⟩,Z1038,Z1905,(R u57 Z2927 57)⟩,⟨⟨Z533,Z4037,Z533,Z533⟩,Z1219,(R (R Z2193 u41 41) u59 59),Z3328⟩,⟨⟨Z748,(R Z4158 u62 62),Z748,Z748⟩,Z1411,(R Z2429 u107 107),Z3617⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,Z923,(R u101 (R u65 Z1698 65) 101),Z2794⟩,⟨⟨(R u1 Z408 1),(R Z3971 u107 107),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1077 21),Z1958,(R u121 Z3038 121)⟩,⟨⟨Z573,Z4060,Z573,Z573⟩,(R u57 Z1245 57),Z2276,Z3433⟩,⟨Z776,(R u94 Z1537 94),Z2466,Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3909,(R u65 Z117 65),(R u65 Z117 65)⟩,Z957,(R u36 Z1774 36),Z2841⟩,⟨⟨Z470,Z3990,Z470,Z470⟩,(R u21 Z1140 21),(R u36 Z2017 36),(R u94 Z3194 94)⟩,⟨⟨(R Z612 u92 92),Z4085,(R Z612 u92 92),(R Z612 u92 92)⟩,(R Z1314 u30 30),(R u42 Z2347 42),Z3488⟩,⟨Z793,Z1558,Z2567,Z3745⟩⟩,⟨⟨⟨Z173,Z3931,Z173,Z173⟩,Z1004,(R u36 Z1842 36),Z2884⟩,⟨⟨Z502,Z4017,Z502,Z502⟩,Z1187,Z2053,(R Z3261 u128 128)⟩,⟨⟨(R Z668 u69 69),(R Z4129 u107 107),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1384,Z2389,Z3525⟩,⟨Z814,Z1587,Z2647,Z3783⟩⟩⟩,⟨⟨⟨⟨Z35,Z3833,Z35,Z35⟩,Z896,(R Z1630 u30 30),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z335,Z3956,Z335,Z335⟩,(R u21 Z1044 21),(R u37 Z1910 37),(R u121 Z2937 121)⟩,⟨⟨Z541,Z4044,Z541,Z541⟩,Z1223,(R u42 Z2224 42),Z3337⟩,⟨⟨Z754,(R Z4163 u62 62),Z754,Z754⟩,(R u94 (R u85 Z1481 85) 94),Z2437,Z3652⟩⟩,⟨⟨⟨Z87,Z3895,Z87,Z87⟩,Z929,(R u42 (R u36 Z1723 36) 42),Z2802⟩,⟨⟨(R u65 Z441 65),Z3976,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1103 85),(R u37 Z1969 37),(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z587,Z4065,Z587,Z587⟩,(R u121 Z1271 121),(R u101 Z2311 101),Z3439⟩,⟨Z780,(R u94 Z1541 94),(R Z2484 u128 128),Z3708⟩⟩,⟨⟨⟨Z141,(R Z3916 u62 62),Z141,Z141⟩,Z979,(R (R (R Z1812 u100 100) u107 107) u115 115),(R Z2858 u115 115)⟩,⟨⟨(R u42 Z475 42),Z3999,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u85 Z1156 85),(R u36 Z2024 36),Z3219⟩,⟨⟨(R Z616 u92 92),Z4092,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1342,Z2365,Z3501⟩,⟨Z797,Z1563,(R Z2589 u122 122),Z3756⟩⟩,⟨⟨⟨Z181,Z3936,Z181,Z181⟩,Z1011,(R u37 Z1879 37),Z2898⟩,⟨⟨Z515,Z4021,Z515,Z515⟩,Z1195,(R Z2060 u100 100),Z3273⟩,⟨⟨Z678,Z4135,Z678,Z678⟩,(R Z1391 u92 92),Z2395,Z3569⟩,⟨Z819,Z1592,(R u51 (R u36 Z2653 36) 51),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,Z901,(R u94 Z1635 94),Z2753⟩,⟨⟨Z360,Z3961,Z360,Z360⟩,(R u85 Z1062 85),(R u101 Z1932 101),(R u121 Z2943 121)⟩,⟨⟨Z550,Z4049,Z550,Z550⟩,Z1228,Z2230,Z3353⟩,⟨Z765,(R u85 Z1490 85),Z2456,Z3658⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3899,(R u1 Z92 1),(R u1 Z92 1)⟩,Z936,(R u42 Z1729 42),(R u51 Z2812 51)⟩,⟨⟨(R u65 Z449 65),Z3981,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u94 (R u85 Z1107 85) 94),(R u37 Z1974 37),(R u57 Z3117 57)⟩,⟨⟨Z591,Z4071,Z591,Z591⟩,Z1288,Z2325,Z3449⟩,⟨Z784,(R u94 Z1545 94),Z2488,Z3715⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3921,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z988 u115 115),(R u36 Z1824 36),Z2863⟩,⟨⟨(R u42 Z479 42),Z4006,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u85 Z1166 85),(R u36 Z2030 36),(R Z3232 u59 59)⟩,⟨⟨Z621,(R Z4099 u62 62),Z621,Z621⟩,Z1358,Z2375,Z3510⟩,⟨Z806,Z1572,(R u51 Z2601 51),Z3761⟩⟩,⟨⟨⟨Z261,Z3941,Z261,Z261⟩,Z1015,(R u101 Z1891 101),(R Z2909 u128 128)⟩,⟨⟨Z520,Z4028,Z520,Z520⟩,Z1201,(R u42 (R Z2139 u41 41) 42),Z3317⟩,⟨⟨(R u94 Z700 94),Z4140,(R u94 Z700 94),(R u94 Z700 94)⟩,Z1396,Z2406,Z3577⟩,⟨Z823,Z1598,Z2660,Z3813⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
