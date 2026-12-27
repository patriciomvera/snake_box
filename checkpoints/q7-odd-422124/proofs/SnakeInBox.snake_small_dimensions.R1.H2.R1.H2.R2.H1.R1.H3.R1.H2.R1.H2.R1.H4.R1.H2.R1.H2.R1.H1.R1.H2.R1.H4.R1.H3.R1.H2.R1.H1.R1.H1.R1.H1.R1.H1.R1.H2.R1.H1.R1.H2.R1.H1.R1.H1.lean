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
private def s788477 : Store4 := (node (node (node (node (node (lf 155653) (lf 11437260579666835849238) (lf 2023603) (lf 155653)) (node (lf 99516071190675) (lf 140200551768223) (lf 3375385) (lf 99516071190675)) (node (lf 35736342732825) (lf 188022797303830) (lf 3473751) (lf 35736342732825)) (node (lf 3288703013) (lf 59930162274341) (lf 100066027552796) (lf 3288703013))) (node (node (lf 1543577607) (lf 35737953542185) (lf 8523833403) (lf 1543577607)) (node (lf 87421443301511) (lf 13691822212) (lf 3408169) (lf 87421443301511)) (node (lf 106113677893785) (lf 6241869853) (lf 3391845) (lf 106113677893785)) (node (lf 16040452263) (lf 7584161893) (lf 139649252048936) (lf 16040452263))) (node (node (lf 92919001325703) (lf 1581213) (lf 14093884496544365527102) (lf 92919001325703)) (node (lf 720660063086346376) (lf 15906513101) (lf 3408183) (lf 720660063086346376)) (node (lf 125906229469349) (lf 69825498701855) (lf 3457393) (lf 125906229469349)) (node (lf 97318524493969) (lf 15906676941) (lf 1966192) (lf 97318524493969))) (node (node (lf 10134659219) (lf 69823216672815) (lf 3326211) (lf 10134659219)) (node (lf 86441664369572614550798350) (lf 62128917192781) (lf 3195211) (lf 86441664369572614550798350)) (node (lf 1384489) (lf 106389051217826615441096736) (lf 3506559) (lf 1384489)) (node (lf 12550856883) (lf 111225898279995991999184944) (lf 12550856883) (lf 12550856883)))) (node (node (node (lf 9798992004) (lf 855784546461073558) (lf 958565) (lf 9798992004)) (node (lf 1237015) (lf 35738356162593) (lf 3522841) (lf 1237015)) (node (lf 35736342700049) (lf 794713) (lf 3277149) (lf 35736342700049)) (node (lf 1941677) (lf 107598678076773038304034852) (lf 125354795368476) (lf 1941677))) (node (node (lf 2617434119) (lf 1564859) (lf 2056379) (lf 2617434119)) (node (lf 100615985488007) (lf 647245) (lf 3162411) (lf 100615985488007)) (node (lf 123708011454617) (lf 12839366271999406604316) (lf 3359079) (lf 123708011454617)) (node (lf 1450033) (lf 16175145189) (lf 123157382692916) (lf 1450033))) (node (node (lf 9961593105864873598982) (lf 1417373) (lf 1148555359906676926) (lf 9961593105864873598982)) (node (lf 972865490711117960) (lf 1695823) (lf 3522871) (lf 972865490711117960)) (node (lf 1368103) (lf 105785658228184424664121374) (lf 3391859) (lf 1368103)) (node (lf 106114751766697) (lf 8523751535) (lf 139653010145376) (lf 106114751766697))) (node (node (lf 29139004465171) (lf 140200686117051) (lf 3514795) (lf 29139004465171)) (node (lf 122606218076311) (lf 123709085573265) (lf 3342667) (lf 122606218076311)) (node (lf 89464347826477860678582280) (lf 106390194929469984315408416) (lf 85772107743256) (lf 89464347826477860678582280)) (node (lf 11363716797751741530148) (lf 1085498367650955440) (lf 11363716797751741530148) (lf 11363716797751741530148)))) (node (node (node (lf 4630683653) (lf 1107989974220062870) (lf 2023607) (lf 4630683653)) (node (lf 1677910023) (lf 11806492703664705503264) (lf 3359007) (lf 1677910023)) (node (lf 88521357631633) (lf 15034163352) (lf 3318163) (lf 88521357631633)) (node (lf 7449485359) (lf 7449944135) (lf 1294366) (lf 7449485359))) (node (node (lf 7305658333200028598407) (lf 1581243) (lf 70927023825007) (lf 7305658333200028598407)) (node (lf 18143619768329) (lf 1695949) (lf 3326251) (lf 18143619768329)) (node (lf 29139809902597) (lf 15101304989) (lf 3539303) (lf 29139809902597)) (node (lf 35737416605737) (lf 131957033566376) (lf 123157516910646) (lf 35737416605737))) (node (node (lf 113810124955783) (lf 69823350956091) (lf 70927023611969) (lf 113810124955783)) (node (lf 10404369013426366930962) (lf 6375989319) (lf 3440961) (lf 10404369013426366930962)) (node (lf 3691323431) (lf 140202699612319) (lf 3449251) (lf 3691323431)) (node (lf 1466419) (lf 8523735119) (lf 1466419) (lf 1466419))) (node (node (lf 1677893637) (lf 140200686117039) (lf 3211529) (lf 1677893637)) (node (lf 8191210140627843104910) (lf 1531287651155116100) (lf 3375445) (lf 8191210140627843104910)) (node (lf 1044931881915957412) (lf 1013431976714764448) (lf 105563317338136) (lf 1044931881915957412)) (node (lf 11363716797751741415444) (lf 958515) (lf 11363716797751741415444) (lf 11363716797751741415444)))) (node (node (node (lf 11074183301) (lf 31339772813337) (lf 2015448) (lf 11074183301)) (node (lf 3691241495) (lf 106115624206496) (lf 3309861) (lf 3691241495)) (node (lf 106113677910169) (lf 12765696389844770185242) (lf 3490145) (lf 106113677910169)) (node (lf 11879702695) (lf 1612349146718289958) (lf 98967321215016) (lf 11879702695))) (node (node (lf 9739988966106397196292) (lf 12953493661) (lf 14093889002893577404510) (lf 9739988966106397196292)) (node (lf 119307280507029) (lf 6241787981) (lf 3473717) (lf 119307280507029)) (node (lf 55528894275589) (lf 53332690034719) (lf 3285391) (lf 55528894275589)) (node (lf 35737416572945) (lf 1639371844329504812) (lf 1572928) (lf 35737416572945))) (node (node (lf 7674566190327676371080) (lf 69823350956079) (lf 3195139) (lf 7674566190327676371080)) (node (lf 51129237069845) (lf 14966989007) (lf 3178821) (lf 51129237069845)) (node (lf 10846928735012546469894) (lf 1843297) (lf 3359103) (lf 10846928735012546469894)) (node (lf 3959873587) (lf 1974385) (lf 3959873587) (lf 3959873587))) (node (node (lf 3557007381) (lf 140200551866527) (lf 3522833) (lf 3557007381)) (node (lf 35736342749213) (lf 6376071239) (lf 3539285) (lf 35736342749213)) (node (lf 163831125229612) (lf 1868003) (lf 131951596797976) (lf 163831125229612)) (node (lf 31339772698647) (lf 1666398940121808946) (lf 31339772698647) (lf 31339772698647))))) (node (node (node (node (lf 141838207991812) (lf 11437260579116744491030) (lf 2056419) (lf 141838207991812)) (node (lf 86321931657349) (lf 7084410014100092207262) (lf 3408153) (lf 86321931657349)) (node (lf 53328528777241) (lf 188022394503190) (lf 3490135) (lf 53328528777241)) (node (lf 7315267629) (lf 107598678076773038304280644) (lf 105563585773596) (lf 7315267629))) (node (node (lf 2617319431) (lf 35737953542169) (lf 8255135803) (lf 2617319431)) (node (lf 100615985504407) (lf 1630279) (lf 3424553) (lf 100615985504407)) (node (lf 123705863938201) (lf 6510321741) (lf 3457381) (lf 123705863938201)) (node (lf 12819226767) (lf 7047258153) (lf 100067638165556) (lf 12819226767))) (node (node (lf 92919001325701) (lf 12148121757) (lf 1148555360443678942) (lf 92919001325701)) (node (lf 972865490711134356) (lf 14832738501) (lf 3424567) (lf 972865490711134356)) (node (lf 810742502202318980) (lf 8523604059) (lf 3482023) (lf 810742502202318980)) (node (lf 132503030849705) (lf 15906676909) (lf 2080894) (lf 132503030849705))) (node (node (lf 14161207443) (lf 69823216672799) (lf 3350935) (lf 14161207443)) (node (lf 86441664369572614550765582) (lf 62128917192721) (lf 3244363) (lf 86441664369572614550765582)) (node (lf 26940786663433) (lf 106390194929471084095537184) (lf 3539327) (lf 26940786663433)) (node (lf 1482805) (lf 111225898279995991730552880) (lf 1482805) (lf 1482805)))) (node (node (node (lf 1089541) (lf 1107989974220161190) (lf 7852564533) (lf 1089541)) (node (lf 30238247673875) (lf 11806208975238511067168) (lf 3244315) (lf 30238247673875)) (node (lf 53330676293657) (lf 729113) (lf 3293533) (lf 53330676293657)) (node (lf 1433647) (lf 1062977070778040516) (lf 131951865233436) (lf 1433647))) (node (node (lf 4764917767) (lf 2056379) (lf 17114816699) (lf 4764917767)) (node (lf 711652314142883974) (lf 745549) (lf 3195179) (lf 711652314142883974)) (node (lf 123708011454609) (lf 15101305051) (lf 3408231) (lf 123708011454609)) (node (lf 35737416622121) (lf 132506789388457) (lf 139650057355316) (lf 35737416622121))) (node (node (lf 87420906365063) (lf 864793395117523100) (lf 1148553160883421374) (lf 87420906365063)) (node (lf 17044376608787) (lf 5436465223) (lf 3350935) (lf 17044376608787)) (node (lf 30239724216359) (lf 140202833862875) (lf 3424627) (lf 30239724216359)) (node (lf 132503030833321) (lf 7584210991) (lf 131956697071716) (lf 132503030833321))) (node (node (lf 1946329107) (lf 106115691372719) (lf 3547567) (lf 1946329107)) (node (lf 122608365592731) (lf 14631461010) (lf 3211601) (lf 122608365592731)) (node (lf 89464347826477860678565896) (lf 123710025179297) (lf 86871619387416) (lf 89464347826477860678565896)) (node (lf 11363716797751741530132) (lf 1085497268139327664) (lf 11363716797751741530132) (lf 11363716797751741530132)))) (node (node (node (lf 4630814725) (lf 9076653868811560468630) (lf 17114783927) (lf 4630814725)) (node (lf 3691192343) (lf 96718788228421268019740704) (lf 3522847) (lf 3691192343)) (node (lf 106113677910173) (lf 6376104027) (lf 3375457) (lf 106113677910173)) (node (lf 4228243495) (lf 7449894983) (lf 123155906297886) (lf 4228243495))) (node (node (lf 1122313) (lf 12550840477) (lf 70927023726687) (lf 1122313)) (node (lf 84628054144109948558278664) (lf 1794253) (lf 3375413) (lf 84628054144109948558278664)) (node (lf 55528894308389) (lf 14832738461) (lf 3178861) (lf 55528894308389)) (node (lf 26941055115281) (lf 1941613) (lf 125356540198966) (lf 26941055115281))) (node (node (lf 113811198697607) (lf 35738356211759) (lf 70926084087873) (lf 113811198697607)) (node (lf 87421711769747) (lf 7449731143) (lf 3506497) (lf 87421711769747)) (node (lf 2751782919) (lf 140202699514015) (lf 3187075) (lf 2751782919)) (node (lf 3691421747) (lf 140203907735727) (lf 3691421747) (lf 3691421747))) (node (node (lf 3556974613) (lf 140200686117023) (lf 3326217) (lf 3556974613)) (node (lf 8191210140627843072142) (lf 1531287651155116052) (lf 3391829) (lf 8191210140627843072142)) (node (lf 1044928033423917192) (lf 1013431976446263456) (lf 1245208) (lf 1044928033423917192)) (node (lf 12148056213) (lf 1007715) (lf 12148056213) (lf 12148056213)))) (node (node (node (lf 13221666949) (lf 35737953558569) (lf 1900760) (lf 13221666949)) (node (lf 3691175943) (lf 6778626117) (lf 3211559) (lf 3691175943)) (node (lf 123705863954585) (lf 14967070931) (lf 3514795) (lf 123705863954585)) (node (lf 12819243183) (lf 1612345847780524070) (lf 100066832859176) (lf 12819243183))) (node (node (lf 9740061023700435124228) (lf 1581237) (lf 14093889002893577404478) (lf 9740061023700435124228)) (node (lf 119307817394327) (lf 6241755205) (lf 3506485) (lf 119307817394327)) (node (lf 10773348923201055662084) (lf 6510338127) (lf 3375473) (lf 10773348923201055662084)) (node (lf 62126769446953) (lf 1639370194458083372) (lf 139650862661696) (lf 62126769446953))) (node (node (lf 1204243) (lf 69823350956063) (lf 3227907) (lf 1204243)) (node (lf 10537361557) (lf 16040845519) (lf 3227973) (lf 10537361557)) (node (lf 100617059377319) (lf 53332690051105) (lf 3383707) (lf 100617059377319)) (node (lf 3691405331) (lf 62129856946225) (lf 3691405331) (lf 3691405331))) (node (node (lf 3556941829) (lf 105015642808479) (lf 3522835) (lf 3556941829)) (node (lf 53328528793629) (lf 5973270551) (lf 3359063) (lf 53328528793629)) (node (lf 1433773) (lf 1876069) (lf 139648178307096) (lf 1433773)) (node (lf 11437260579666835947558) (lf 2056439) (lf 11437260579666835947558) (lf 11437260579666835947558))))) (node (node (node (node (lf 1106053) (lf 105015642841239) (lf 2056371) (lf 1106053)) (node (lf 99516071190661) (lf 9371810785588751483038) (lf 3424537) (lf 99516071190661)) (node (lf 35736342732817) (lf 188022797156374) (lf 3539287) (lf 35736342732817)) (node (lf 1450157) (lf 107598678076773038304280612) (lf 1277980) (lf 1450157))) (node (node (lf 4764803079) (lf 31339638497305) (lf 2089211) (lf 4764803079)) (node (lf 100615582834823) (lf 647239) (lf 3457321) (lf 100615582834823)) (node (lf 106113677861009) (lf 6510321693) (lf 3506533) (lf 106113677861009)) (node (lf 16040583343) (lf 7584161833) (lf 105565196386356) (lf 16040583343))) (node (node (lf 92919001391241) (lf 1482925) (lf 1148555360443678910) (lf 92919001391241)) (node (lf 972861642219094152) (lf 15906480325) (lf 3473719) (lf 972861642219094152)) (node (lf 1026915284316102788) (lf 8523604047) (lf 3539313) (lf 1026915284316102788)) (node (lf 106114751783057) (lf 1080994217999302828) (lf 125359358771296) (lf 106114751783057))) (node (node (lf 7748434236364146507923) (lf 106115691405495) (lf 3416479) (lf 7748434236364146507923)) (node (lf 122606352326807) (lf 12396644407632502292496) (lf 3260747) (lf 122606352326807)) (node (lf 89464347826477860678582308) (lf 106390194929471084095471648) (lf 1179664) (lf 89464347826477860678582308)) (node (lf 29140480991253) (lf 111225898279994892218925104) (lf 29140480991253) (lf 29140480991253)))) (node (node (node (lf 4630585349) (lf 1107989974220161174) (lf 958517) (lf 4630585349)) (node (lf 1677910035) (lf 11806492703664705568816) (lf 3293467) (lf 1677910035)) (node (lf 53330676293649) (lf 6510288921) (lf 3342685) (lf 53330676293649)) (node (lf 3288719399) (lf 1062977070778040484) (lf 139648446742556) (lf 3288719399))) (node (node (lf 4765048839) (lf 12819325083) (lf 16779149532) (lf 4765048839)) (node (lf 819742003734659206) (lf 745551) (lf 3244331) (lf 819742003734659206)) (node (lf 1351717) (lf 14832853149) (lf 3424615) (lf 1351717)) (node (lf 26941189333009) (lf 15638241449) (lf 105565330604086) (lf 26941189333009))) (node (node (lf 96217938927759) (lf 1564735) (lf 70927023743073) (lf 96217938927759)) (node (lf 32437673631771) (lf 6376005711) (lf 3375425) (lf 32437673631771)) (node (lf 3154452519) (lf 123710025097375) (lf 3539315) (lf 3154452519)) (node (lf 132504104607917) (lf 69826572574799) (lf 139653278580836) (lf 132504104607917))) (node (node (lf 3556941843) (lf 140200686117047) (lf 3383707) (lf 3556941843)) (node (lf 7010483411371519295630) (lf 7852466197) (lf 3293521) (lf 7010483411371519295630)) (node (lf 128104447385737) (lf 123709890961569) (lf 98966247473176) (lf 128104447385737)) (node (lf 93091568007182266614972436) (lf 1007733) (lf 93091568007182266614972436) (lf 93091568007182266614972436)))) (node (node (node (lf 10000343173) (lf 35737953558581) (lf 16510681304) (lf 10000343173)) (node (lf 2080563219) (lf 11806492703664302850080) (lf 3178789) (lf 2080563219)) (node (lf 123705863954589) (lf 8255152219) (lf 3408225) (lf 123705863954589)) (node (lf 7449600047) (lf 7449665575) (lf 125354929586206) (lf 7449600047))) (node (node (lf 22541666164743) (lf 1532085) (lf 69827243532351) (lf 22541666164743)) (node (lf 84628054252200188107210772) (lf 1794255) (lf 3391797) (lf 84628054252200188107210772)) (node (lf 55528088969221) (lf 1826911) (lf 3309933) (lf 55528088969221)) (node (lf 35737416605713) (lf 62129722662989) (lf 131953610063926) (lf 35737416605713))) (node (node (lf 44531361898505) (lf 35738356211743) (lf 3162371) (lf 44531361898505)) (node (lf 981886983818403986) (lf 7449862223) (lf 3522881) (lf 981886983818403986)) (node (lf 3691372583) (lf 1008928926708908190) (lf 3219847) (lf 3691372583)) (node (lf 3959857203) (lf 132507191861423) (lf 3959857203) (lf 3959857203))) (node (node (lf 29139004465157) (lf 105015911309471) (lf 3244303) (lf 29139004465157)) (node (lf 1318945) (lf 1531287650886516756) (lf 3473749) (lf 1318945)) (node (lf 1044931881915957384) (lf 1013430876934635680) (lf 123155503644696) (lf 1044931881915957384)) (node (lf 99517749035156) (lf 1007667) (lf 99517749035156) (lf 99517749035156)))) (node (node (node (lf 13221798021) (lf 35737953558553) (lf 2056315) (lf 13221798021)) (node (lf 84022336846697872777953286) (lf 6778560517) (lf 3227943) (lf 84022336846697872777953286)) (node (lf 123708011454623) (lf 1810525) (lf 3539297) (lf 123708011454623)) (node (lf 16040468655) (lf 1612349146718060582) (lf 105564391079976) (lf 16040468655))) (node (node (lf 9740061028098481635332) (lf 12953428125) (lf 14093889002893577273406) (lf 9740061028098481635332)) (node (lf 119307817394325) (lf 7315497029) (lf 3522869) (lf 119307817394325)) (node (lf 99517413531813) (lf 8523620447) (lf 3408241) (lf 99517413531813)) (node (lf 62126769446929) (lf 16175177957) (lf 1835104) (lf 62126769446929))) (node (node (lf 1543675923) (lf 69823216705591) (lf 3252619) (lf 1543675923)) (node (lf 8117288054694580748428) (lf 1712209) (lf 3260741) (lf 8117288054694580748428)) (node (lf 96218610196615) (lf 53332555735073) (lf 3408255) (lf 96218610196615)) (node (lf 12282405043) (lf 62129856716849) (lf 12282405043) (lf 12282405043))) (node (node (lf 83417800140907063963435012) (lf 140200551833775) (lf 3178773) (lf 83417800140907063963435012)) (node (lf 35736342749209) (lf 188022797303878) (lf 3408215) (lf 35736342749209)) (node (lf 12483674284) (lf 55531981545509) (lf 86871887822876) (lf 12483674284)) (node (lf 11437260579666835947542) (lf 2023651) (lf 11437260579666835947542) (lf 11437260579666835947542))))) (node (node (node (node (lf 1204357) (lf 105015642742935) (lf 1126035161941164210) (lf 1204357)) (node (lf 702645114753925252) (lf 1581121) (lf 3490073) (lf 702645114753925252)) (node (lf 53330676293661) (lf 1777753) (lf 3359067) (lf 53330676293661)) (node (lf 1417381) (lf 107598678058756990325784612) (lf 123155772080156) (lf 1417381))) (node (node (lf 1543626759) (lf 35737953443865) (lf 2056411) (lf 1543626759)) (node (lf 100615985488019) (lf 581639) (lf 3522857) (lf 100615985488019)) (node (lf 123705863905425) (lf 6241755165) (lf 3539301) (lf 123705863905425)) (node (lf 16040452239) (lf 62129454227497) (lf 1474612) (lf 16040452239))) (node (node (lf 9961593105863934074886) (lf 1482909) (lf 1148555360443547838) (lf 9961593105863934074886)) (node (lf 972865490711134344) (lf 15906480269) (lf 3506487) (lf 972865490711134344)) (node (lf 1026919682631049348) (lf 8523603999) (lf 3359091) (lf 1026919682631049348)) (node (lf 132504104607919) (lf 1957999) (lf 131956428636256) (lf 132504104607919))) (node (node (lf 1220629) (lf 106115691405471) (lf 3449251) (lf 1220629)) (node (lf 122608365609119) (lf 12396716465226540220432) (lf 3293515) (lf 122608365609119)) (node (lf 89464347826474012186542088) (lf 106390194929471083827036192) (lf 125353990062096) (lf 89464347826474012186542088)) (node (lf 11363446580124630417428) (lf 1085498367919587504) (lf 11363446580124630417428) (lf 11363446580124630417428)))) (node (node (node (lf 2483200005) (lf 1107986125593821334) (lf 2089207) (lf 2483200005)) (node (lf 2080579607) (lf 11806492703664705568800) (lf 3326235) (lf 2080579607)) (node (lf 88521357631641) (lf 15101272217) (lf 3211615) (lf 88521357631641)) (node (lf 4228259887) (lf 1044961022799544484) (lf 98966650126366) (lf 4228259887))) (node (node (lf 11208417415) (lf 12953542813) (lf 2089087) (lf 11208417415)) (node (lf 1253401) (lf 181425459019852) (lf 3309867) (lf 1253401)) (node (lf 29140078370853) (lf 15101305037) (lf 3457383) (lf 29140078370853)) (node (lf 62126769446959) (lf 16175145129) (lf 1490998) (lf 62126769446959))) (node (node (lf 96217938911367) (lf 35738356244535) (lf 70927023743041) (lf 96217938911367)) (node (lf 50029859676187) (lf 7449747535) (lf 3408193) (lf 50029859676187)) (node (lf 30239321546759) (lf 140202833862815) (lf 3252619) (lf 30239321546759)) (node (lf 132504104607913) (lf 69826572574767) (lf 139654083887216) (lf 132504104607913))) (node (node (lf 1946361877) (lf 106115691307167) (lf 3178761) (lf 1946361877)) (node (lf 8191075032088930599054) (lf 6241689621) (lf 3342673) (lf 8191075032088930599054)) (node (lf 792726454291169416) (lf 1013431976714764496) (lf 100065759117336) (lf 792726454291169416)) (node (lf 11363716796102272647188) (lf 958563) (lf 11363716796102272647188) (lf 11363716796102272647188)))) (node (node (node (lf 11074084997) (lf 31339772813353) (lf 2015464) (lf 11074084997)) (node (lf 3691175955) (lf 12953575601) (lf 3227941) (lf 3691175955)) (node (lf 88521357598865) (lf 6241869851) (lf 3473761) (lf 88521357598865)) (node (lf 7449468943) (lf 1612349146718289990) (lf 139648580960286) (lf 7449468943))) (node (node (lf 22541666230281) (lf 1532061) (lf 69826438225983) (lf 22541666230281)) (node (lf 84628054252196339615170568) (lf 14631420108) (lf 3424565) (lf 84628054252196339615170568)) (node (lf 55528894341157) (lf 69825498701915) (lf 3342701) (lf 55528894341157)) (node (lf 62126769446957) (lf 62129722662957) (lf 139650191573046) (lf 62126769446957))) (node (node (lf 82209907429036952849072136) (lf 69823350956087) (lf 3187075) (lf 82209907429036952849072136)) (node (lf 1286173) (lf 7449731087) (lf 3547567) (lf 1286173)) (node (lf 3691307015) (lf 1144036915530023070) (lf 3416479) (lf 3691307015)) (node (lf 3557187603) (lf 131957436039342) (lf 3557187603) (lf 3557187603))) (node (node (lf 1946329093) (lf 140200551866551) (lf 3326223) (lf 1946329093)) (node (lf 18144022470681) (lf 1531287651154952212) (lf 3490133) (lf 18144022470681)) (node (lf 1044931881915941000) (lf 827491) (lf 125354526933016) (lf 1044931881915941000)) (node (lf 1499191) (lf 811059) (lf 1499191) (lf 1499191)))) (node (node (node (lf 1105927) (lf 31339772715033) (lf 8523833435) (lf 1105927)) (node (lf 100615582834835) (lf 1459221259950268420) (lf 3375401) (lf 100615582834835)) (node (lf 88521223381137) (lf 6510321755) (lf 3375461) (lf 88521223381137)) (node (lf 12819226791) (lf 1908841) (lf 1376296) (lf 12819226791))) (node (node (lf 84122371432583) (lf 1581229) (lf 14093889002892771967038) (lf 84122371432583)) (node (lf 119307280490633) (lf 7315628109) (lf 3359031) (lf 119307280490633)) (node (lf 99517145063557) (lf 6510338079) (lf 3441009) (lf 99517145063557)) (node (lf 106114751783081) (lf 16175177901) (lf 1867876) (lf 106114751783081))) (node (node (lf 10109040946669330530323) (lf 69823216705567) (lf 3293443) (lf 10109040946669330530323)) (node (lf 86441664369572614550798358) (lf 62128917192783) (lf 3162443) (lf 86441664369572614550798358)) (node (lf 100616656707719) (lf 106390194929471084095537232) (lf 3441023) (lf 100616656707719)) (node (lf 12148170899) (lf 62129722499121) (lf 12148170899) (lf 12148170899))) (node (node (lf 86321931657363) (lf 140200551833759) (lf 3211543) (lf 86321931657363)) (node (lf 53330676293663) (lf 1540282755513368598) (lf 3424599) (lf 53330676293663)) (node (lf 1417261) (lf 57731139018789) (lf 98966515908636) (lf 1417261)) (node (lf 11437233557518980268054) (lf 2023635) (lf 11437233557518980268054) (lf 11437233557518980268054))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcee152833b05f9 0x82610484010421 0x5f2108c1dd0419 0x1482134c26904e2) (w 0x174629e85218aae 0x74c206807303d5 0x17562ad84fa8ba7 0x12042ebc55b097d)) (q (w 0x1cc0e980b503fa 0x9840a581fa8bb3 0x1254256813b02f2 0x115422d845708ba) (w 0xc2c05a414b8006 0x175424044958126 0x7f22eec3010bb7 0x157c263843d07ea))) (q (q (w 0x13fc281846708d2 0x2640e981fc88cf 0x177e042800888d3 0xc022f0c55b0ab1) (w 0x2641a385e388ce 0x179e1fd842c8bcb 0x5f22f4c11b018d 0x16f2133c26704de)) (q (w 0x17ae2b9826f861e 0x13ec2f6c55b09e1 0x17c62ab84ce8bdf 0x164a2f9c40f0b85) (w 0x144a2fac1290232 0x17e62ac85f78ab6 0x151e236854707f1 0x140225bc551096d)))) (q (q (q (w 0x12ca2fdc52f0a86 0x9fc10445fd8bae 0x104c13f820c8bff 0x180e2ab84f28c03) (w 0x17dc27d46058a2a 0x1462303c2fd0bef 0x182626985198a36 0xa2c2f8c5f10969)) (q (w 0x95c21e460b83ce 0x183e2ad84cc8c1b 0x133204ec47f0139 0x43c076447f8bae) (w 0x134425b81f081db 0x182e305828b07e2 0x5f209ec13d02f9 0x103c20b41c98392))) (q (q (w 0x12fe25f81fa8c23 0x79e0f883f103cd 0x139a0f8c55b0a75 0x5e415784af0a22) (w 0x184e208841887e3 0x185608c82730531 0x12c60bc84630961 0x82230bc4130419)) (q (w 0x57c018461982be 0x186e1fb83868063 0x12ea30ec5570969 0x7b430fc4f70a36) (w 0x74c10a82f50c43 0x150c27a4623881a 0x18961c382f50a46 0x5f2313c15b0411))))) (q (q (q (q (w 0x183c2ac427784ee 0x18a62f882948c1f 0x13da20ac40f0829 0x4a42d244f78a36) (w 0x43c2c9462b8b52 0x156c294462d8246 0x18c620f843c8c5f 0x1062257c4af02f1)) (q (w 0x7c42ac4633881e 0xefc0e583ea83e3 0x29404f8008877f 0xa3a31ac5b7013f) (w 0x18a40f3447f88fe 0x7ea314c1330376 0x128223fc25708fe 0x7a40b284b50aae))) (q (q (w 0x18de09981bb074e 0x128e251855109a1 0x13fa31cc0ff0ad5 0x18ee2af84ff8aa2) (w 0x1094221463d85fa 0x157c2a884c28c7f 0x19062a7845a8987 0x5f2321c003095a)) (q (w 0x138a322c235048a 0x190615780030c82 0x7a209ec13d03e9 0x153c271464783a6) (w 0x192e0ee81f48c93 0x7ea326c33d05f9 0x194610a864f83a6 0x194e11b824902f9)))) (q (q (q (w 0x5f2230c46308c1 0x8440fa8275030e 0x14641af446383ba 0x140e28d85028cab) (w 0x4cc0b24657898e 0x5f232dc3a70cb3 0x95c328465d83c2 0xc9403c82f28ca3)) (q (w 0x1824147465f881a 0x181c1b1466186c6 0x181630283628c0f 0x198e0f585f1051d) (w 0x5f2332c5f706c5 0x195c0ff442b8856 0x122623584888ccf 0x44c14c823d04cd))) (q (q (w 0x19a617183668227 0xa335c06f0afd 0x12fa22dc45d08b6 0x17bc326445d88da) (w 0x13cc179446d85e6 0x129e23584a6897f 0x7ec264c46b0991 0x8640e981ec89e7)) (q (w 0x11ac25e466d80e6 0x12f614e85be88d7 0x5e2321c64302f1 0x138c15744ad895a) (w 0x90c119817c89c7 0x4f2337c5830467 0x150209ec4050456 0x150628b822b8a86)))))) (q (q (q (q (q (w 0x12d625a85570905 0x161232dc1bb0cb5 0x1bc2c5467180de 0x19ae039866a8ce7) (w 0x120a33ac3f50879 0x115400146778c06 0x119425f445588ae 0x11962a184a488af)) (q (w 0x24c24a85db0605 0x12fe3338302894b 0x176e17986770169 0x16b62d682270b35) (w 0x16b410e821f0b39 0x16b622b84c08b3b 0x1344242c5510909 0x9541004679816a))) (q (q (w 0xcf4332864c8cf7 0x19f621284448ccb 0x11b233fc0d300c9 0x1a0603c840d064a) (w 0x7aa341c55b093d 0x19e414a45fd8bfa 0xd1c12d843c8cf3 0x1a1e051820c8d0b)) (q (w 0x1102252c30b0949 0x169a344c39707e6 0x1bc2c0468b844a 0x1a3e1e484388d1b) (w 0x33606680cf07e1 0x157a0f8c1f107c5 0x1405546918aa2 0x1a0c27d4693800e)))) (q (q (q (w 0xc042f782f289f7 0xde01b85648bdf 0x8be117823d02f9 0x1a2a11ec34f088d) (w 0x1062345c5b90476 0x5c0fa4695861e 0x80a34bc0850192 0x157c262844107ea)) (q (w 0x14b429785510a86 0x17462e883e08407 0x85c34cc23b0ad9 0x8ba34dc4110ade) (w 0x17aa34ec29904d6 0x1a6c34fc41906b2 0x1a8611d85a68d37 0x16aa101c2030731))) (q (q (w 0x85c35046a38476 0x14b2352c4110b5e 0x10442d746918d22 0x15662f685588d4f) (w 0x16e2297c5430a5d 0x1a0c29445ed8d4a 0xc3c2f684188a53 0x17b62dc868b0d36)) (q (w 0xa291c5430a45 0xc3c309446188c2 0x1a0e11482848a87 0x82a13bc27d04ed) (w 0x9f4222868b8342 0x83a34dc413084a 0x67e0ee8211033e 0xa44352c60f087d))))) (q (q (q (q (w 0xe62354c44f0792 0x67c34146ab86ee 0x61c0fa46838422 0x1c00280ac8d5b) (w 0x17b410d85ae815b 0x1aa2357c4190822 0x822358c34704b6 0x1352359c149049a)) (q (w 0x66410444d589ae 0x1ade13b82108d6b 0x118e0cf84630d05 0x1aba341c4130d6d) (w 0x1a6c32246af861e 0x67c32246b783ba 0xa6235dc4110d73 0x82a35ec11d04ce))) (q (q (w 0x104434f402f805e 0x1abc10d856f0d7f 0x10fa2f6c5ed044e 0x154429646918d22) (w 0x8fc118817c8a5b 0x1abc0ce867c8d5f 0x9ac35a82988d83 0x124e26b84928d6b)) (q (w 0xa7c157864909b5 0x5f413c844689b7 0xfec22542798856 0x104410844498892) (w 0x112e20884168423 0x19b22e9c2190ba5 0xc243264649881a 0x1a1e20886868cdb)))) (q (q (q (w 0x19ea32dc2210cb5 0xc24236467b8132 0x176610c85d888db 0x18da314c2210c51) (w 0x117c00146378442 0xe22c800288bf 0x5e202fc47b00bd 0x12ac0bc44598952)) (q (w 0x11ee26f82ae82f3 0xaba254c4e1055d 0x139c15744ab89ca 0xabe27482ae89bf) (w 0xfe218cc5070631 0x152c1fc44e18a92 0xfe62a683f889cb 0xc62248c55b0921))) (q (q (w 0x155c27043198ab6 0x13962a884e489c3 0x11e2243c51b090d 0x135c02f447989ae) (w 0x11662a9845880bf 0xa23dc55308f5 0x15540bc40038aaa 0x12a62aa84a882f3)) (q (w 0x127224bc54f092d 0x14e426e449d8a9e 0x12ae29c84aa89af 0x13b2246c5110919) (w 0x144428544dd8a22 0x117e288845e89cf 0x11da26fc51109bd 0x132c24744778996))))))) (q (q (q (q (q (q (w 0x11ce2658472891f 0x18da265c3090d01 0xa5c36044e98816 0x4cc30d81e8852f) (w 0x75c0ea864289db 0x79c0f581310a0f 0x1ab400b81448a17 0x1484276451183ea)) (q (w 0x7f2276c40b0c3a 0x7f228dc2550132 0x6241e245398992 0x152613b8616878b) (w 0x18fc22381a50505 0x4fc0fa4283884a 0xf14216454b83ba 0x74c2fe8468878b))) (q (q (w 0x15922a6c255042a 0xe122a7c5c1037a 0xa622a8c4b90a46 0x9c6357829704e2) (w 0x71414bc26b0531 0x128c0b241c58d5e 0x180c20482f08aa7 0x155e30182f48aab)) (q (w 0x5360a681530c85 0xf822adc425088d 0xcdc31845fd878e 0x186e0a886aa8c2f) (w 0xeea19cc33906c5 0xbca1ddc4df0a6a 0x17e41b1453586b6 0xcde18f83370c2e)))) (q (q (q (w 0x22c2fcc1db03f9 0x18c618f82f08117 0x145219cc31f0671 0x1a061b1863788ae) (w 0x7fa1c0c38107c9 0xf241cb46c1829e 0xb841b446c386ee 0x97e12f843c85c3)) (q (w 0x63e0c781910875 0xda623d85330771 0xee2362c25d03f5 0x76436246c78306) (w 0x1b2613f855a8d8b 0x1aaa365c02b0735 0x1b2a0c6c191031a 0xaac17346cb8052))) (q (q (w 0xafc1c446cd855a 0xafc1c143898576 0x1b461d9842c8d9f 0x12ba21dc4210875) (w 0xa3a0d5c1ab0362 0xa4a0d8c48509a2 0xb4c1cd42938d4a 0x5441bb83a30c36)) (q (w 0x13462648530890b 0xa2a22ec45d093d 0xd8a251c1690946 0x71c0be45318c12) (w 0x14541b041c7839a 0x18260d283d6839b 0x1112352c51906c5 0x1062369c3d30502))))) (q (q (q (q (w 0x1b5e20886d58622 0x1b661a0825b0525 0x149629284f705e1 0x94e129815503f5) (w 0xbaa36dc15b0415 0x13842ae46dd80c6 0x1b861eb84448dbf 0x10b2371c4130cf9)) (q (w 0x104c13846e5877a 0x1abc0e3829684e3 0x158421f41c78462 0x1ba618786328dcf) (w 0xd8c2fbc5f70601 0x19f41e986ae8dd7 0x45c05080c68ddb 0xf2421f403f807e))) (q (q (w 0x1bc612d83410ddf 0x1bce22a84d9053d 0x1b9a37ac335088d 0xcfc1b346e78a06) (w 0xea420b46f781fe 0x1a2e0d2868a8df3 0x774208802f0421 0x8462fb8366805f)) (q (w 0xe5a1ebc1a107ad 0x1be217fc2ff0bf6 0x156a1cbc3bd0bce 0x1a2c21545e7881e) (w 0x10ae13b8449088e 0x7122fbc3470bdd 0x6f41f1412b8256 0xddc1d08384838b)))) (q (q (q (w 0x39407480dc8d17 0x3a618982f281cb 0x1b5237dc0930605 0x42c05a46d5815e) (w 0xe7c20b46fd843a 0xc9408383628dff 0x1c06184833d08a2 0x3ca381c61f03d5)) (q (w 0x19320d3c449034e 0x3ec37544498baa 0x7aa382c099067e 0x14e4282470780f2) (w 0x1c2623585d28a73 0x1094369470b89f2 0x1094140823c8e1b 0x11ac293470f881e))) (q (q (w 0x1c4e03784a48e23 0x1c562a384b303d5 0x45e08b80450181 0xdc238bc30f0835) (w 0x18242234115822a 0x1382221c40f0886 0x1c0c17a460983a6 0xd5e08d83568e33)) (q (w 0x80238dc25703f9 0xcac1e2471d82a2 0x1c860dd83e28e3f 0xcf412b845108cd) (w 0x1c8e1d7841688cf 0x1b421eac3d507cd 0x7d21c1c383063a 0x192a1f3c1410102)))))) (q (q (q (q (q (w 0x1cc24a46d18282 0x93c02e86428e4b 0x1c9e0fd825303fe 0x722394c2a50cd9) (w 0x3ec30241c9837e 0xfc207dc3250cbe 0x19a2130c25d04c2 0x740a14669889a)) (q (w 0x50e1c6838b030e 0x61e1de842d0806 0x1182201c10b0c71 0x35231cc06d00f6) (w 0x9dc371422d845a 0x624114817c8dc7 0x540b74189885a 0x141c0f540158032))) (q (q (w 0x3be11680ee8033 0x125c04d86c10275 0x8a625784ad08be 0x8b6272855f0879) (w 0x2d224bc3070831 0x61400a41b18362 0x6163338300802b 0xa82272c6910731)) (q (w 0xc8c17042c5858a 0x141e23581e885c3 0x59a16cc2d906e9 0x7415046678066) (w 0xa861d086c2803b 0x1c92348c44f0de1 0x10342ab46c18432 0x1b0e07f86d88aaf)))) (q (q (q (w 0x842215c4130855 0x103c37c4211867a 0x77e0ef83e68db3 0x1b0a1f3c3a30c35) (w 0xea40c3461b88a2 0x8462288210830f 0x1b0e18f8323055d 0xddc099840b070d)) (q (w 0x81437a83008de3 0x141a102c4050112 0x11740b2450783a6 0x5441d1818d032a) (w 0x17422f418d87ce 0xe1c0ff80110d96 0x187429085d703da 0x74c20584a1093e))) (q (q (w 0x5441d1813306ee 0xaf41ed86c6832b 0x141c2938387070a 0x1164299819502ca) (w 0x5441d1840b095e 0x4cc0e9818d06ee 0xaf41b4418d87ce 0x65421183f8832b)) (q (w 0xe141ed8183031a 0x102c2838527070e 0xe8c0b283e7090a 0x7b20c1c37702a2) (w 0x187c0f3418d8272 0x10b418e819585e6 0xf6e0a881fe86d3 0xe2c1c682c30039))))) (q (q (q (q (w 0x112a00ec3bd072e 0x104c36442c3875e 0xe5e2ee80b48717 0x2341f3c2a50c81) (w 0xd2222cc30105fa 0x7fa1a4c4a90a1e 0x1f222ec09703b6 0x165a03ec45508fa)) (q (w 0xc0223ec33f067a 0x1702242c099068e 0xb641b8450785c6 0x25c04d807c85b3) (w 0x9cc11e407d8126 0x7c60f8843e847b 0xe1415e83b707e1 0xd0c21c4273870e))) (q (q (w 0xae41b1450f883e 0x6d4173453386ce 0xb9e25483f109d6 0xd9c29983dd059e) (w 0x1b0c1b244a98322 0x6dc1ee83cd0962 0x106a275c19108a2 0xebc2e04597860e)) (q (w 0x165e34885970bbb 0x146426782910952 0x10fc07f84bb0c3a 0xd0421e84210c2e) (w 0x1a02254c25b08a2 0xfb407f83d10d86 0x108421f81910962 0x96c2288341087a)))) (q (q (q (w 0x12a40f781810b2e 0x3fc33182210b3e 0xd0421e83ed0cea 0x16ba254c25b08a2) (w 0x198c10a84b18896 0x114433a843d07da 0xebc35485c08b2f 0x8842cf84a90b2e)) (q (w 0xfb433a80ff0cc6 0x96c2288341087a 0x384013846087db 0x1d406c806901be) (w 0x37c01380e080eb 0x36631c802781a2 0xabc247807500da 0xd8c1b38533059e))) (q (q (w 0x134c28c84cd0922 0x1246110859e80eb 0xb3c157848f01b1 0x124c28983670a66) (w 0x1b403c85050baa 0xd9c29982e681b3 0x6d402380e0859f 0x122c256849301a2)) (q (w 0xb3c22d851d08ea 0x193418082d30056 0x1ec03680790322 0x185c21e842101b2) (w 0x11441a080ff087e 0x9c22f40d184b6 0x14742578493091a 0x1ec06884eb036e)))))))) (q (q (q (q (q (q (q (w 0x185c07f807900da 0x10fc0c8843d0842 0xa44228834104b6 0x185c21f80ff00ea) (w 0x11441a0843d0842 0x9e18483ed04b6 0x135414782150b5d 0x3fc12d80270ac6)) (q (w 0xbbc0f7407588a2 0x5e41ef81d506ca 0x4b424d8385070e 0x524016816f02b2) (w 0x6dc1e480450d56 0x102c1bb82a1035e 0xd042df85c10a9e 0x14b42ae852108d6))) (q (q (w 0x6a42b085190abe 0xe7c11082150522 0xa3c24883ad075e 0x96c013856309aa) (w 0x88c2b9845101fe 0x9c2b184d5051e 0x112c22880ff04b6 0xaf41dc402780ea)) (q (w 0x102c1bb86f1070a 0xe8427240758266 0x11ba068c3770792 0x117c24c40d988aa) (w 0x103c31f40e18276 0x5e61a2843e8277 0x1bc0c8c093072d 0x172422985ce836b)))) (q (q (q (w 0x113c22885c6857b 0xb2c32042bd857a 0x4414d805d0056 0xbc417e830106be) (w 0x180c27f851905e6 0x10242ae855f0ac2 0xcb415b4011867a 0x5c0b842cf8666)) (q (w 0xc2c180401782ea 0x7ac00780e082eb 0xc04e400f83d2 0x3f40478396813b) (w 0x15240ad865c81c3 0x103438342e78412 0x86404981fc8683 0x544327435f83a6))) (q (q (w 0xee624480b686cb 0x4cc250861d0c8d 0x3021f6c16507bf 0x17b42cf44558106) (w 0x122e2f8828c88df 0x544099840b07d9 0x36401c43ed8746 0xa9c04d83028073)) (q (w 0x196429486aa81b3 0x119e23383008817 0xc3619e830d0126 0xc32233c33d08cd) (w 0x14c414a430d843a 0xedc1da83f0891b 0xfc631e868e876b 0x6aa247c4d50519))))) (q (q (q (q (w 0xa741c3449988be 0xd141574135826a 0x23404884608937 0x13ae01684608953) (w 0x12ba15cc2b907c9 0x142a294c25904a2 0xe62296c1e7025e 0x14c61e4868f07e6)) (q (w 0xf8a22ac04308a9 0xe2a166c2d5059a 0xa9c18142d5869e 0x5e2299c4a908c2) (w 0x1b3c17841798a52 0x42401d45498536 0x12ac28483288a9f 0xabc239803a8957))) (q (q (w 0x165e25486c28077 0x1bca2f6c02d02cd 0x3426d45f1801a 0x3a418180b705a2) (w 0xbcc17a82bb02ea 0x191e1ca843e8c7b 0x153a327c13703cd 0xb542e1454f804a)) (q (w 0x151a16ac5af0b22 0x178418a850f0726 0x1bcc0098166862b 0x16321c9c5f102a2) (w 0x1acc37745f1848e 0x9ac0be46598a62 0x12b2106c20d04ca 0x4bc0f341ad835a)))) (q (q (q (w 0x97e210825e84cb 0x10f4169841f055d 0x4cc0f3426b887e 0xb2e165836685a7) (w 0xca428484d7053d 0x6cc0d643678576 0x16f41988584835b 0x12b421185468367)) (q (w 0xbd415d86f28847 0x46c2be44ad85e6 0x142601285ec89af 0xc0c014802102cd) (w 0xafc15c40218a12 0xa616683130956 0x9b6209826d0ab5 0xae61c483130651))) (q (q (w 0x16a215fc1510739 0x10d42a342cd8476 0xe7604b85f88713 0x6b21c4c1db0712) (w 0x116c01c81630d8a 0x17602e809c82c7 0x27609081290b0d 0x17a094c1bb07c9)) (q (w 0x1e404e405f8196 0x1014223409d8c56 0x104c051827f0c02 0xf960e48298835b) (w 0x10d611f823104d2 0x8c435781c9052d 0x14261bb8384852f 0x28402880ef01e5)))))) (q (q (q (q (q (w 0x96012830280a3 0xc0a077c0450ac9 0x26433d839d09d6 0x3ce1a482af04aa) (w 0x7a400781810519 0x15d403985a8801f 0xe76140855a8693 0x15b20d3c281034d)) (q (w 0x13ae335856900f2 0x135e31684d70b0d 0x90c33782770db5 0x1862121c41303ba) (w 0x72c0be456d814a 0x9d40be41cb8386 0x1a642b8417d84f6 0x17b603d805c84eb))) (q (q (w 0xada173c27705cd 0x1b822fcc35106a6 0x18040d6840506a6 0x15ba209c41304fe) (w 0x4c25646018d1a 0x17e0eb805e8c33 0x194a315c13703d1 0x18b61a781a7834e)) (q (w 0x1aba32ec29d0c81 0x1bc2f8466f8d6a 0x19140be86268be3 0x10405080c08c4f) (w 0x8c40e486bc8d1b 0x1040b741c9847e 0x2a4004469982ba 0x152c3568627014e)))) (q (q (q (w 0x189e2b5854b83ba 0x66e322819b02dd 0x148430183770a91 0x1a3c20f84aa8d67) (w 0x135c060468f854a 0xa3235ac06700f2 0x51c0b8418f831e 0x5c61208584828f)) (q (w 0x10400446c58b72 0x56424e84e28d8f 0x4c1be86f282b3 0xdf617a81ed0576) (w 0x48434e81bf045d 0x8cc0be86da8243 0x8be0ee84110d5a 0x169a24ec3ad0895))) (q (q (w 0x91c2c744e3845e 0x19c2a544e389c6 0x1b262a184ea8d3b 0x15f42a1806f0c4d) (w 0x1a7603386c90d3a 0x1a742d4854b0b25 0x19c19e834709c6 0x152e13e818889c7)) (q (w 0x16ac2f384250662 0x11f42e4469d848e 0x8cc0ad820b04fa 0x8be0ee8411045e) (w 0x163a119c54107c5 0x16ac2d4833f0716 0x8be19a869d045e 0x18d42c6806f0af5))))) (q (q (q (q (w 0x150603381f708c6 0x192c356813f0856 0xa1c03381dd0822 0x6b42c7442b866a) (w 0x13ac36485a9067e 0x138c117842b0b56 0x1c7a0d6c067066a 0xde420386dd0566)) (q (w 0x10440ee841d0586 0x24053857c845f 0x189c126806f005e 0x150c1178685087a) (w 0x91c325813f0da2 0x22418085030ac2 0x19c208842f08c6 0x1c042c9422f850e))) (q (q (w 0x1bc2ba442b8afa 0xf7414844e38b0e 0x1c0420186f70b16 0x10fc215809f09c6) (w 0x56c105824d04f6 0x91c11782c30c8a 0x140c26a85130ac2 0x22418085050baa)) (q (w 0x10443258463027e 0x6b4143806703ba 0x17ec15041ad885e 0x6b60d685a6845f) (w 0xde420380630011 0x1a0c13b802f04f7 0x1ab409f8541084a 0x1b4412384110c96)))) (q (q (q (w 0xf76143806703ba 0x18ca201c24905cd 0xf742d3442b8622 0x83423141ad835a) (w 0x27a106c1dd0d5a 0x160a1eec64b027e 0xf7413a806f0476 0x19c2088247041a)) (q (w 0x16ea106c5a7085e 0x8e606b82390486 0x1a0c037809f0ae1 0x8e411d85bb0b06) (w 0x77432586ad027e 0x6b410685a700ce 0x6b615d84aa813f 0x83638083250c6d))) (q (q (w 0x9ca0cdc1f30335 0xfcc20f83cf079a 0x1584342825f087e 0xc0427e85030a42) (w 0x15ac16183470af2 0x15402342398aee 0xabc25584770422 0xc5c0cb82d70576)) (q (w 0x37c07182f5087e 0x124c30185610166 0x141427e85030912 0xd1c07e85ef02ea) (w 0x15613b85c2808f 0xd1c342863b02e9 0xde4203841d0b22 0x18c0ee86d10822))))))) (q (q (q (q (q (q (w 0x1902031c0890156 0x10fc00680cb05ae 0x2cc06f80e305ea 0x122424986030ac2) (w 0xc8428284fd0a06 0x11c2f78175064e 0x7c2c8834701fa 0x9340be823900c6)) (q (w 0x77435686d10112 0x27c1ee864b025a 0x56c09e827a801b 0x34017820b003f) (w 0x774368864b027e 0x2e420c400d8822 0x540be40478822 0x56c3224015840e))) (q (q (w 0x1a4c00a820b00c7 0x340308047010e 0x1ae4123841103ba 0x154105400d8822) (w 0x7c20881dd0d5a 0x4fc0ee86d10822 0x154017401f8c96 0x7e0ee86ad003e)) (q (w 0x2aa017c0610bbd 0x1840178087002a 0x18c20881dd0416 0x56123800d003e) (w 0x18400280a5010d 0x34123801f002a 0x8ec2dc40058d76 0x5a002c005001b)))) (q (q (q (w 0x14c200ac3af0386 0x1404281852f0ac2 0x1600285a6802f 0xc2400fc6bf0b79) (w 0x16fa002c0050616 0x160028409093a 0xbe17a86770929 0x1baa023c1c302ed)) (q (w 0x15604c833f01fe 0x9aa030c29b0955 0x4433285150d66 0x95c3808337067a) (w 0x9aa031c107064a 0x118430185210a92 0x10f403b851507e6 0xcdc19e80110cca))) (q (q (w 0xc9412b820d0e02 0xb5c0664087820e 0x38c06f843f036e 0x135424985610522) (w 0xd1c18085050a06 0x155427e409f81f2 0xd1c04f83010536 0x121c281863c813f)) (q (w 0x29626084c70c06 0x2ae1de83ab0719 0x5cc0bb81990c89 0x1914200839c8167) (w 0x2842f440cb83ea 0xebc20d40cd8082 0x11e1d7804681bf 0xcec15780d908c1))))) (q (q (q (q (w 0xcdc00886ee81b3 0x1704192810704ae 0x16f419e85850b72 0x32c14140e38b5e) (w 0x7d420082350476 0xf1c28381c48197 0xa0408b867d0aca 0x26428b85910456)) (q (w 0xcd437583630112 0x170c19281070196 0x16f42c285b90b82 0x91c1d780e30b5e) (w 0x100434a823b0c8a 0x7d4200841703ea 0xdd41ab836e8197 0x10b415882b30582))) (q (q (w 0x3342c8413d878a 0x170c2d784850012 0xc7417984f10baa 0x37c34a83fb027a) (w 0x336204830f0dd2 0x106c05f80470c89 0x91c11d80e3075e 0x164415a8050808f)) (q (w 0xd8c19a833f0886 0xbcc05e86030a2a 0xc940838633084a 0x16e42de85c30012) (w 0x8ec03384090b0a 0x21404082470e46 0x21406680470be6 0x16fc06580670102)))) (q (q (q (w 0x14612380e2808f 0x2f62048525070d 0xf428381bd00ad 0x11d423885650092) (w 0x116c0018479022e 0xa9428e8089012e 0x181c3758363054e 0x164414085e7066a)) (q (w 0x41c05e829d0e0a 0x19142c2818b064a 0x16e402885c3048e 0x4b42d780af02c2) (w 0x170434a85bd008e 0x1411d83770e46 0x46c04f85908007 0xc7406280c90112))) (q (q (w 0x106c09e85c102da 0x170c2de826f01be 0x1ac1538460807b 0x834031860700ee) (w 0xf419e8325020e 0x16e42e1858504ae 0x91c322818b0b5e 0xc1fd840f0476)) (q (w 0x7cc2048005008e 0xe2df8005008e 0x1b1a01ec1410165 0xf60ef803d0086) (w 0x3c2001c003075a 0x1ac419a85910236 0x7042b281050d52 0x57434c819b0352)))))) (q (q (q (q (q (w 0x10415b864500a6 0x204042800901aa 0x16e411a858503ea 0x6f435840478476) (w 0x49c08d85650b22 0x5b40f980c901ea 0xcbc2dc8257008e 0x91c09e823b0656)) (q (w 0x17041fd8401075a 0x170c06f86950836 0x11e31985bd0b5e 0x1400183070612) (w 0x12626081fc8007 0x2d405b854f0df5 0x87404984870a06 0x14e1dc850480a3))) (q (q (w 0xba02bc2470c01 0xbe037821d0202 0x1bc031c2470b09 0x1024017800c80ef) (w 0x175c1c48460810b 0xd1424082a7055e 0x125425285db0626 0x24c10e81010322)) (q (w 0xa6c14e809f801a 0x170c1238585010a 0xddc20483af0c22 0x2142c240b380ee) (w 0x18a042c5af048e 0x1dc1bb8409013e 0x175c2ea80f2813f 0x176c24082a50642)))) (q (q (q (w 0x40424a8191094a 0x3405ec093043a 0xa7404f82470b0a 0xd6403b80850536) (w 0xf82042c5af0812 0x98413983b70302 0x1bbc287815504ba 0x14bc11585610732)) (q (w 0x140c15285210d66 0xc0417f84fd0a02 0x170419e83c906ee 0x16f431980df0b86) (w 0x15cc04980850622 0xc00284090b5e 0x6c16240058b7e 0x10040fa838f071a))) (q (q (w 0xeb40a0841707fa 0x10ea002c0050037 0x26c37540858dbe 0xc940358107010e) (w 0x22a035c33d0812 0x8742308051098e 0x22e12384e2810f 0x27e1e581550731)) (q (w 0x1405fc30b0ae5 0xbc2001c5a70006 0x1692002c4090706 0xc9437e857f0482) (w 0x131c10040cb85de 0x1c4c0288087005a 0xabc25584730202 0xc2c14d829d05de))))) (q (q (q (q (w 0x6940c4402d8126 0xd3c387827880a3 0x3361988114810f 0x140c29785610d11) (w 0xd141e882fd0a02 0x1a542e340d5854a 0x37a071c2c30822 0x1702078c5b5061e)) (q (w 0x170a079c2c3089e 0x3407981158d6e 0x1062079c0030b5e 0x9bc06f41278d4e) (w 0x4fe001844f0b82 0x37c18380b30ae5 0xd0c01640b38b7e 0x2cc0a080aa805b))) (q (q (w 0x4fc2e0872307fa 0x2ae00180f3089e 0xebc059c6110b85 0x16f437485c2827f) (w 0xa7414d80bc8283 0x10241238585005e 0x5042b985bf00ee 0x2f600d80f30156)) (q (w 0xc1c18586330af5 0x2ae0558141017a 0x3205ec42b0b91 0x114400640ab8156) (w 0x3422985c081e7 0xc05580f3027e 0x7941c340ab8b4e 0x180c29084e105ea)))) (q (q (q (w 0x4e431140f3881a 0x6412c818e827f 0x11ac0f3864f0272 0x155c267855d09f2) (w 0x126a00cc40d05ea 0xbfa0a0c1750a66 0x3a0aec345054a 0x14fa007c4d508d6)) (q (w 0x13dc31e416d896e 0x12cc25d85d5090e 0x5de04985d302e7 0x62620680790419) (w 0x85432f861f0681 0x43c22a418f83a6 0x5ce0b981ea832f 0x302007c00f0ac5))) (q (q (w 0x158432c40ef81de 0x66628085030a5e 0x197c19281030c09 0x70620687188337) (w 0x5ee173817b0825 0xc020e1c0fd0169 0x10340bb41c5866a 0x9542ec417780e6)) (q (w 0xeb420b41df81fa 0x16fc1d6841a83cb 0xa9c1f341f38bd6 0x117c02d8008840f) (w 0x5bc25780430082 0x16e0a4815502ae 0x143c153819302b1 0xa84377853102ba))))))))) (q (q (q (q (q (q (q (q (w 0x5841bb83c90d66 0x14bc27e80ab081a 0xc0428185610a02 0x12bc09b827282b3) (w 0x14bc26f8421013e 0xc8c18f852109c2 0x17bc0ae84fd0a02 0x74c19e840d0602)) (q (w 0x36204fc3c906ee 0x138427f818d083e 0x157c0fc846b0d66 0x1bbc06885630aba) (w 0xddc0e9833d081a 0xbd204fc09f012e 0x180c0f684ad0026 0xc02068c40d0c3a))) (q (q (w 0xcfc28d80d98cae 0x18740f5415d8132 0x8540e9840d02df 0xbd403082f28327) (w 0x103430e86030682 0x7e614d865c80c3 0xbd4179801306cd 0x1874301834103da)) (q (w 0x74c20681fd0982 0x4fe14e813e83fb 0x10fc27883950891 0x46206801105e2) (w 0x194400880d50d85 0x119c04d863904ae 0xc8c13540118156 0x140c2b182f10cda)))) (q (q (q (w 0x130426384c90c06 0x185c2ac86308423 0x95c20682110022 0x2ac233809b0c72) (w 0x84606a82ae8023 0x108a11cc5390601 0x7ec315837702aa 0x13e427884c908d6)) (q (w 0x191c336415583a6 0x132432885d50bc2 0x103417a84f909e2 0x55417941fb84ae) (w 0x90e09c864282ab 0x70414d829d0075 0x120c05a80b70212 0xee111807300c2))) (q (q (w 0x7e400cc3f50031 0x7e40e0425583ae 0x95401d808d03f3 0x2ac111807302c2) (w 0x13f401280b68077 0xbca012c0910906 0x14a212fc2f5035a 0xa742cb426188be)) (q (w 0x5e2139c2f505e6 0x6b419483cd09ce 0x79c172838082f3 0x10f4294828909ba) (w 0xa6c0bc82ad083e 0x8ac2b0864f05ea 0x404084846b0c06 0x141427e85010a06))))) (q (q (q (q (w 0x10340ba85ef072e 0x5e6055822300e6 0xa520fcc25503f1 0x187429484cf036e) (w 0xca408083410cc6 0xa74254845f0a1a 0x1cc20682f505e6 0x1c0c048808d0446)) (q (w 0x2440fc82a9081a 0x1cc1118179011a 0x13fc22c41b78156 0x6421c829d0abe) (w 0xaa41e681b707ea 0x2ac111807303f2 0x6de0bc8091011a 0x193c1be85290459))) (q (q (w 0xbd414e845f05e6 0xc5417e422d881a 0xbcc11684b30baa 0x2341118073081a) (w 0x10f212ac41f0122 0x1784327818d04c2 0x95427c84f108d6 0x2341118073081a)) (q (w 0xb920c6c41f0122 0xf3c14981f10212 0x4262578529035e 0x193c09b83b70aa1) (w 0x12a422f84ef0212 0xfdc0ea8019053a 0x6dc15682ab031a 0x10340bc808d0122)))) (q (q (q (w 0x66055822300e6 0xd0c12b80610091 0x12610a81d3068a 0x4260ab82a7097d) (w 0x55e0e982150e35 0x4342b086cd0ca9 0xbbc10883370c2e 0x95c22880110536)) (q (w 0x46055863909de 0x8fc118826707c9 0x95c0fe41798232 0x1bba0c6c2150686) (w 0x18320d7c25b089e 0x74c372841d001e 0xf52007c257042a 0xef411b86530396))) (q (q (w 0x113c00c41b78756 0x72e1a380e08033 0x180c2ab861903cd 0x6b20fec40d0c3a) (w 0x1c2428241ad85a2 0x5d604981750423 0x4041a084b50d81 0x174a118c1d30446)) (q (w 0x8de37e84830c3a 0x95619281030bb5 0x24c024c0490319 0x986086866884b7) (w 0x140429780a30cb1 0x982133c5030ac2 0x8ce17181bd0466 0x1bbc04f80d10ab9)))))) (q (q (q (q (q (w 0x27e12b821503a6 0x3c62d880f10add 0x38e16180e30af1 0xd242b480cd0ad5) (w 0x17ac06f85c0819b 0x16f40d9837084eb 0xd1c2f580cd09ae 0x1cc0f18335067a)) (q (w 0x192066c0ab00f2 0x34c39183ff0802 0x242e385870b26 0x30c0218041061e) (w 0x1e403384d70d6a 0x8e404480990ae6 0x3c40e9821504ae 0x334055807301c6))) (q (q (w 0xdec1fd813c8083 0x7cc20c85bd0366 0xf642b980438bd6 0x1cc03c842f0082) (w 0x43433040418156 0x18e408b86c30aca 0x354044809b0b22 0x85412b846702ba)) (q (w 0x170416185af03a6 0x114406680ab00ce 0xb3c00740658082 0x26c00885bf036e) (w 0xb0c2b7821508ce 0x58403285790ad2 0x1cc03c806d081a 0x10422880cd0156)))) (q (q (q (w 0x16bc1338590801f 0x13242b081570d22 0x22418085050a06 0x8cc2b2811f01de) (w 0x1e403385850792 0x10422880cd0156 0x2ac0398573001e 0x4616185c0801f)) (q (w 0x96c0ba40418b5e 0x3c05582750082 0x1b0c0aa82ae80cb 0x7ec230845b0536) (w 0x114419e840d027e 0x119c04b809b04ae 0x191c17e40cd842a 0x130427e855d0ca2))) (q (q (w 0x114419e800f0326 0x104055806504ae 0x38e2f5812680cb 0x244153822f0605) (w 0x113c24e85bf0076 0x16bc1a1834500ca 0x642df403b81c6 0xec2d78065093a)) (q (w 0x784142401981c6 0xc410781a30096 0x1fc004856d02be 0x47c15180ef08aa) (w 0x6642b2866d008a 0x16141e480890466 0x10642df831102b2 0xa1c2d78411093a))))) (q (q (q (q (w 0xd64032844f085e 0x2ac00c8189067a 0x25c0fc81f28033 0xd0c02480930136) (w 0x194227800f068a 0xc600c80ab042a 0x344116841f00c1 0x158c2ae846b0c06)) (q (w 0x26c04b86ef01aa 0x113c00780310472 0x2ac10a81d300ca 0x27a018c01904ae) (w 0xcf4233809b012e 0x113c00c82150062 0x3e055800f00ca 0x1484079841d0009))) (q (q (w 0x23c0e140058c06 0xc6051817a8033 0xbf41708339040d 0xee19f84fd0a2a) (w 0xbbc37580890805 0x1b403d803b000a 0xcfc1bb84530156 0xd54221403b81fe)) (q (w 0xc741e282b10566 0x3ec2c2803b0d02 0xc42c8833f01fe 0x16fc18885c3084a) (w 0x1274309845306b2 0x16bc02080e30586 0xc600780ab081a 0xcd418e854b0ab5)))) (q (q (q (w 0x23c07e80e10bb6 0xc442e182d5084a 0x16bc05784110c26 0x103401880730446) (w 0x1062018c00f0156 0x170c207803b8bd6 0x11600785c28083 0x39406981970011)) (q (w 0x10b41e282c701ba 0xada025c10f0d1a 0xd441a9804b0666 0x109432982810bce) (w 0x12e20781e50e46 0x36c140804f01d9 0x20c03f80090ca6 0x16142c8804b0172))) (q (q (w 0x1b4c329404b8c66 0x12c2b9404f884a 0x1040c7815d008a 0xc410a81d3001e) (w 0x1cc11b40458156 0x6b437d404b8126 0x140c17a82f301d2 0xd7c26084c70c06)) (q (w 0x170c207855b049a 0x5d411883350096 0x3c018804500e6 0x732007c0ab081a) (w 0x159419f86030a0e 0x4942c883250cbe 0xa5c0bc858501ea 0x184c18885b90242))))))) (q (q (q (q (q (q (w 0x38c1ac85af0586 0x197c36240318156 0xcfc18084fd0c06 0x16e40bc85910132) (w 0xc40558573008b 0x164404c85f68097 0x4f40bc8079063a 0x16f42dc85c30086)) (q (w 0x37c1bd83fb0ae6 0x17ac0f9803b0c66 0x2ac018804b081a 0xee10883008063) (w 0x9042dc404b8126 0x86412a86c480c3 0x196039840d0126 0x1abc0d08015028d))) (q (q (w 0x73c1f483eb077a 0x112c16e85b5077e 0x113428a85dd06c2 0x197c0cd81030c06) (w 0x5c419e81e3064a 0x16da00ac0650b72 0x5418886330c26 0x1fe1ac80af00ca)) (q (w 0x16b2041c33d0075 0x9342ec835f06b6 0x103c01d8335088e 0x27e039840d084a) (w 0x1cc206870b05e5 0x17541c481408173 0xddc069c29d0bae 0x174c0bb81c10966)))) (q (q (q (w 0x10342c380b9064e 0x86404981d300e6 0x7242c840b98686 0x35412080b881ab) (w 0x16e405580b9868e 0x2ac018804b00fe 0x18fc1b6805081b7 0x103c3198435088e)) (q (w 0x16e4028c5c3084a 0x1fc05780db017a 0x2ac018804b066a 0x1425e820681b7) (w 0xc8428284fd00be 0xc0417f8585064e 0x23c1a382410bde 0x16fc1e480d506ee))) (q (q (w 0x16bc24e80110dae 0x2ac03980af081a 0x4636b85b0800b 0x16e401880db0009) (w 0x184c1b58296800b 0x2bc00885af00a2 0x36c00285b900fe 0x34a002c0ab0062)) (q (w 0x174c0e084b30536 0xd0c0e98073081a 0xc631781828023 0x4cc1ef81ed0966) (w 0x1fe10b81d3081a 0xe4c27b832305e5 0x10340f581c10976 0x1284055c21703a6))))) (q (q (q (q (w 0x74c04b809b01a2 0x58a069c07f042e 0xf7c0b3818309a2 0x5440e9813307da) (w 0x1e40b840d5842e 0x85c0c280d301b7 0x74c19e859f02a2 0x604098814a81a7)) (q (w 0xd940b4816704ba 0x31c26084a10066 0x26404d85f501a2 0x5440e98089012e) (w 0x136a063c07f042e 0xbcc17a80010576 0xa941a1860301a2 0x7fc25f81850982))) (q (q (w 0x1fc2b980c70212 0x5442f581d3081a 0x26c0844001842e 0x15f411f86bc818f) (w 0x5a40d482410b0e 0x614262834708ca 0x324044803303fe 0x1e42b9809d0186)) (q (w 0x54410b800100ce 0x1406985eb0b3e 0x15a2000c1d303c6 0x1884179409d8482) (w 0x600085b88187 0x178418080890cb1 0x272069c5d50c5e 0xd64188409d8cbe)))) (q (q (q (w 0x17ac208841901c3 0x3962b784110832 0x81c20f80cf0631 0xa6c08c8591012a) (w 0xec43788135038e 0x13d429185af0b3e 0x197c26585ef09e2 0xdec1bb8171064a)) (q (w 0x12c419e840d000a 0x170422680d2819f 0x13c42d785bf0752 0x12c406781710cbe) (w 0x36c00080e5067a 0x62dc800101c6 0x149c28f84a70061 0x74c1bb8133070a))) (q (q (w 0x2ac10485ae8063 0x164405d82a7012a 0xa6417e85ef06f6 0x67419a83b10c2a) (w 0x11142ad86ed0342 0x175411f86af04d2 0x109427c84f1094e 0x167c2e1865f064a)) (q (w 0x103420c841704de 0xecc018409582e2 0x36c2f980948177 0x600080050ae6) (w 0x109422282db0ab5 0x1a8400085b8812b 0x98c2f240018b72 0x20e0498082819f)))))) (q (q (q (q (q (w 0x36e27c846b05a5 0x2072c2250b3d 0x1922074c3590daa 0x1304052861d0266) (w 0x1034049835f01db 0x14c18040ef80e6 0x29605283da80a7 0x1cc206809303a6)) (q (w 0xde095803681e3 0x16ba079c07300fd 0x3c42d7407f80fe 0x394039807f01eb) (w 0x461bb801081f7 0x79a07dc0fb0b3d 0xc04282810388d6 0x23c1a380528213))) (q (q (w 0x164408e81c6822f 0x19ba08cc37b0762 0x22408ec591023a 0x48608b8053023f) (w 0x29c054800b0011 0x13642c8811d053e 0xbd417982bb08f6 0x103405b84830c06)) (q (w 0xd140398037022e 0x464090811f0686 0x2bc1888037022e 0x105c20c80e500e6) (w 0x19aa005c59f01f6 0x2c35040378482 0x3c2005c001000a 0x2a607280a781e6)))) (q (q (q (w 0xecc1c281030a4d 0x2de099837706d2 0x1cc20680a90b66 0xdec07a40a981ca) (w 0x2c20883fb0152 0x2a6002800101ca 0x24c01d80e50021 0x394054859b02ee)) (q (w 0x2c2088001000a 0xd1c13182388017 0x2e00586a08023 0x121c27b85350d81) (w 0x173409986490976 0x1034049804b013e 0x103405b403b80e6 0xec1bd8176813f))) (q (q (w 0x16842db86a3043e 0x14074840f0822 0xf6a01dc00b0002 0x4cc32484b30bae) (w 0x12c19a855b0b9a 0x12e0e9809301ca 0x934025837b0149 0x2c04981d301de)) (q (w 0x40728073081a 0xdac138404b800a 0x2f4052c5af04da 0x2bc02585c30832) (w 0x12e01d800b0002 0x156c07b83350369 0x904134858f0afe 0x8ec21285a9047a))))) (q (q (q (q (w 0x2c00086a3047e 0x170a054c04b0076 0x2a420c82cd014a 0x296025803b0016) (w 0x12c052846f0599 0x7fa025c03b000a 0x24c20681d301da 0x9042c6806f0d46)) (q (w 0x17242db815108de 0x14025840f0822 0x167c01d800b0002 0x4cc0844001800a) (w 0x600085b8800b 0x2e2ad82810c89 0x201dc40d0c11 0xdfc17a404b8dfe))) (q (q (w 0x13f423586030c92 0x103404983010a0a 0xe8c2cf40a580e6 0x62c09b82428153) (w 0x44c27586af03de 0xa9c04c80970ad6 0x151c32683010842 0x13e4278846b0baa)) (q (w 0x15e419e81cf013a 0x78c02281d30af6 0xe841bb8409081e 0x41d1859f0b5e) (w 0x276350804b0822 0x27405bc5eb0835 0x16fa04ec001073e 0xff41d285c1003a)))) (q (q (q (w 0x38420d40bd873e 0x16bc02285a681c3 0x167c07085bf0036 0x1044000839f017a) (w 0xe7c05b809d0096 0x20c2cc40458002 0x103c2d0859b0476 0x1942db40838822)) (q (w 0x56208840f002a 0xdc2f780cb05e9 0x180c28284890812 0x24c19e830109fa) (w 0x5411d85ab0b46 0xe8c208840f0106 0x56000804b008a 0xcd405c80510b91))) (q (q (w 0x16bc35080a9014a 0x10442078001002a 0x5ca000c0450096 0x103404981d30432) (w 0x420885af00e6 0x16e4350804b008a 0x4604c80108003 0x5604d814f0309)) (q (w 0x60a008c1d30021 0x4cc26284650a5e 0x9ac326403783a6 0x19341658272808b) (w 0x12ec2ea84f70a32 0x1cc0f383970966 0x114419e84090266 0x112025c2210216)))))))) (q (q (q (q (q (q (q (w 0x118425985d50bc2 0x74c206813f03da 0xcf412b85e3012e 0x103406d82f2808b) (w 0xdc1b2405180e6 0x16fc2d7806584ae 0xf4c37140838442 0x27a04ec6530492)) (q (w 0x109404e858500f2 0x112c1cf85bf0b86 0x142204ec0010442 0xecc291809f8746) (w 0x4cc0f383690972 0x2a621280a5881a 0x19c23286670181 0x5240f480a50972))) (q (q (w 0x1a1c10481d1080a 0x924051810f02fa 0xe7c2c285910ae6 0x1034099804b0896) (w 0x401381890442 0x934305404b8b7e 0x1404480b10426 0x52412580d70572)) (q (w 0x1d40b5816502fe 0x117c28685370356 0x75c0ea80510a66 0x17542328523004a) (w 0x12e430e829d0e2a 0x101420e84290966 0xddc05281e70c4a 0x103414381330746)))) (q (q (q (w 0x16fc03980010442 0x12c20c84110bd6 0x161ec8411013a 0x146c2c2804f0b21) (w 0x103c0e98037031e 0x411085c30b5e 0x135c316404b8b7e 0x1e42c880890b0a)) (q (w 0x2942b9851b03fe 0x29c0e98151006e 0x170c2d785bd084a 0x4110804b0b7e) (w 0x1600080050106 0x11fc147860f0ce9 0x142d3404b84ae 0x1b2c2fd864c800b))) (q (q (w 0x50a027c05d0056 0x1461d483bd07fa 0x94c22e824f0451 0x4bc09884c906ca) (w 0x103417980c309f2 0x1760a881d30442 0x167c00280510df1 0x16dc0e98182800b)) (q (w 0x11ac29640758266 0x5ac01180388107 0x141408684a70cb6 0xcf409982fd0cca) (w 0x652011c3a70376 0xa9c285409d881a 0x194c1d2839b0316 0x75c0ea85cb029a))))) (q (q (q (q (w 0x7ac098813307ee 0x11ac317826503ce 0x103417984f909e2 0x1c9a053c0010922) (w 0x2ec2d840b1876e 0xc0427d816a8173 0x8cc153804f0072 0x6ec1e480230c36)) (q (w 0xe8c1bb80650b82 0x1cc036807b067a 0x184c2d840238266 0x8c027c5eb00ca) (w 0x2ee1d884b08047 0x2ec0e9815109d1 0x2f600280010b82 0x74c0ae82810b29))) (q (q (w 0x194c20780bb012a 0x2f42e282b70b9a 0x4248832d0666 0x1cc0114095800a) (w 0x16fc011c42f057a 0x1418e80a7012a 0x17f204ac0010922 0x7f426740a78a7a)) (q (w 0x7dc05d40bd852a 0x1194259862f00ea 0x4cc24881e70972 0x1d600084910152) (w 0x142c17e802b0601 0x14ec23585d504ca 0x19f41e383e10a8a 0x110c19a83550502)))) (q (q (q (w 0xecc15882b30316 0x103c21683c50ca6 0x6ec22983a5084a 0x1d42e585c50b9a) (w 0x30e0008491081a 0x4a41f183d10769 0xa341ae825104b2 0x17040dd83a70c52)) (q (w 0x133c25c822b063e 0x12ec27b82f30c3a 0x32e206813303ce 0xe9c15080290d1d) (w 0xa6c06585c70376 0x8ac27b82f305ea 0x12e425d862f0bc2 0x103409981e70966))) (q (q (w 0xa6000842f057a 0x4bc015846b0a15 0x27423685ef09f2 0xae19e840d05e6) (w 0x5ac009872909b5 0xcc25385570baa 0x1642a2853d0a76 0xecc16382c107c2)) (q (w 0x159c0dd842d078a 0x41d283c90466 0x20a009c5cb067a 0x10e41f88563054e) (w 0xc8c18f8013083a 0x194c0c5804d0056 0x8cc2ca85670222 0xcf41d283c90c36)))))) (q (q (q (q (q (w 0xa42e585c50376 0x14061842f057a 0x35c0008491081a 0x39c06e4013812a) (w 0x19f431f835501d6 0xa429080a68053 0xac415982c7013e 0x103c21683c50766)) (q (w 0x4cc03385c3084a 0x170422983a70376 0x10b2014c001081a 0x17ac21286130172) (w 0x17041d380290b92 0x2540098073081a 0x16fc00280010922 0x5ac13080388053))) (q (q (w 0x128427e85150042 0x1b403d833d09da 0x40dd813300e6 0xbbc2e0804f074e) (w 0x16fc00080730046 0x124400280130052 0x41c14a40138002 0x17142c481bb08a6)) (q (w 0x13e426a80db0b96 0x171432f85888043 0x4248802100ea 0x124403280ba8043) (w 0x1622011c0010042 0x8401185c50312 0x8600980050002 0x54401880c70161)))) (q (q (q (w 0x8e2c081d3006e 0x4c01080790b09 0x8605485ce8027 0x196c04f83b70299) (w 0x119429181d703aa 0x12cc25c841d0a8e 0x189414e81e7014a 0x841d3813306ee)) (q (w 0x16fc0008491081a 0xa8428782068043 0x1c5431785e103ae 0x2940f3841d0966) (w 0xf24312829d0536 0xe9c099840d06ee 0x12442e08001089e 0x142df80210002))) (q (q (w 0x170c1d884148043 0x8403985eb000a 0x1a2a014c01306b2 0x754042402b8ba2) (w 0x10b40a68529083a 0x117c01583b3076e 0xddc1e4840b02a6 0x17040dd83a7089e)) (q (w 0xa42df840d0266 0x424880050662 0x4c010806d00f6 0x150c1d380228053) (w 0xa4275858b0b12 0x4c010807900f6 0x4248840d000a 0x133c14640138b3e))))) (q (q (q (q (w 0x24404680bc8043 0x19e41bd80010047 0x1244229810b0376 0xf5c33e40298002) (w 0xe2c13f85ff06a6 0x16ba015c40f0146 0x3fc2c8802b00ba 0x114c1bd840d0d02)) (q (w 0x5b40f540318002 0xe7c1e381d107c2 0xe622586e30d36 0xc041d280970155) (w 0x12cc25c85d508ca 0x16bc0e9801503d6 0x92432983b30072 0xc74192842d0b0a))) (q (q (w 0x170c2b984250062 0x6ec1bd8491081a 0x1704014800108a6 0xe632985848063) (w 0xac14085af031e 0x170c2b985910bce 0xa40188335067e 0x194a014c5c10002)) (q (w 0x16442c285e70502 0x24c19a81df0b86 0xc600081750462 0xf0c13b81c50bcd) (w 0x176c2ea831d085a 0x6404780fd0902 0x170c2d782d5084a 0x124420680310b7a)))) (q (q (q (w 0x21c2c840198002 0xc7421683c30a9a 0x109420785af00ba 0x16f42e185730a86) (w 0x103400280290032 0x66009837b0002 0x822011c0230cf1 0x13340d085d5040a)) (q (w 0xa5413e869b0dc6 0x164407f86530492 0x15cc2c285af0056 0x420785c108a6) (w 0xf04199842c8053 0x93404482388057 0xac2fc85e7034e 0x15cc2c28591021e))) (q (q (w 0x124401481d302ba 0x109403c80730002 0x179c0d280388053 0x6ec01483350c7e) (w 0x42e1840f0b82 0xd2c15b402980f2 0x48c01582d906e2 0x15cc2de85850366)) (q (w 0xa42f585c3084a 0x1e40398013000a 0x8200cc59f0032 0x26c010c09701a2) (w 0x74c12b84670053 0xeea015c00108a2 0xf84191831f05be 0x14ec13282f30e42))))))) (q (q (q (q (w 0xf2406984b309e2 0xac2d7844b073e 0x11442cf85c10376 0x4248840d067a) (w 0xd4029402b86f6 0xaec34740318122 0x12ec27b82f305ea 0xa3417e82590a5a)) (q (w 0x7f426784fd0aba 0x75c0468172806b 0x99412c850a8073 0x13542358025051a) (w 0x40412f84f90c06 0x961a283430046 0xdec248840d0069 0xd6000844f0376))) (q (q (w 0x40401a840d0071 0x113c0dd80310046 0x94000849106f6 0x10342e081bb089e) (w 0xac1bd80010922 0xa9c00b82fc8047 0x8200bc3a502a6 0x95c0e985e3002a)) (q (w 0xa40c640158002 0x16bc0e98257002a 0x15cc0dd844f0a86 0x124401185c10b7a) (w 0x64015837b0002 0x4e2cf80050026 0x117c18085290dcd 0x1cc036807b0bda)))) (q (q (q (w 0x5c30d8451067a 0x175c1b240158792 0x5e12b828d099a 0x114419e81f70029) (w 0x34c24f40158376 0xe7c097803302d6 0x112c00a80a30182 0x6ec228833d00ce)) (q (w 0x15cc0138591021e 0x5603c858500e6 0x6ec00a80170b5d 0x422884910b82) (w 0x130c37740158b3e 0xcd40f8401786ca 0x16bc1b882dd04ae 0x48c1ba83a50792))) (q (w 0x6cc0dd844f0a86 0x17042de85730b0a 0x1e400a85eb0b3e 0x14000801300e6) (w 0x58032 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,720960),(1,92917323333684),(2,98967321509941),(5,1148553159809343647),(6,1482816),(7,92915712589889),(8,4685869342279451713567),(11,2596462900193014972108171037286441),(13,15369412777),(14,132506722279650),(15,12281708568),(22,11601795564630783076257944401487460259295891095577),(23,35062095702061731427885081),(27,11474329708199722524713),(29,1878068121399910453),(30,1044961019779424409),(31,972864940955279495),(32,8456503320),(33,76775644743876789286436888),(34,11693429333457524950747229178432104301484665110534),(35,7969813194491852693600),(36,2576103732866540072422713231327252),(37,316951036920110765473664385056),(40,1112521614481064104),(42,38689205310397981835845663),(43,819754648184733717),(45,3570122563547576022273001326436356),(47,130868175467782954218061843),(48,1286208),(49,1482780),(53,21270224056100374855973823635758751765),(59,12146909205),(62,2029376050683380408324),(63,819710661075738644),(69,1008905832534638613),(86,100066162565253),(89,1900670),(91,15570042904),(95,1245273),(102,2576116112871395894585069658349588),(103,4722938488404591435807),(105,1022593785528909978503127744600),(106,172882718311396300011946335917500507668484),(108,170980367073302),(111,16175005865),(113,6442893336),(138,12282404990),(154,107598678058756990325563397),(157,17114710238),(158,628949106676163193777623335065),(183,15385107005820423782420),(186,51680737927193),(188,106114214781081),(190,105015642783903),(195,1085493419043094696),(200,28413003640132576336879636),(201,1878036782432821268),(207,1107986125795221654),(215,14093884491595489222687),(216,2596366326361660258415667480543252),(218,28413003640132576336912409),(229,38386641692486213363245076),(248,2596462900193605457090606491222064),(249,92915444219928),(253,21270224038767098353662708866796134420),(257,2576138397908092222693037859717142),(259,405365752670076932),(262,38387674854287123641770004),(284,28413003667154725400625174),(311,14563876960),(314,92916249526296),(321,77078097798421557863170206),(329,2596462899286320620911296640319520),(350,1144046261780881473),(351,13208364209914352427049),(353,16174735529),(390,572010483352526873),(459,28413003640119931483373588),(474,34156176249234388490338350),(508,1945622117018779698),(554,6235720159176139391109),(555,1878064822462644244),(561,76775866208404963610247316),(563,38386973837467281044987926),(564,11437260579666835972127),(565,3547445),(567,15100870713),(574,139648580722783),(581,11400664334043095433264),(582,2596388618048186536244431852797984),(583,15975456864323064234032),(586,10330428913095199105044),(587,2015321),(588,19647184611749197334495236),(593,2109531549725297279084583350173704),(600,1900598),(609,3137847),(612,3547447),(625,1008892088639291413),(626,316951037510582239310199111718),(633,15975159621799385645094),(639,3449175),(641,3514711),(648,8412530547011919970441),(656,3416421),(663,3481959),(673,15100993689),(681,97020134199069293020495908),(685,140204243140798),(718,864791195288018969),(746,3383639),(747,3383607),(749,287229897654938536393492840468),(752,3383679),(756,8302007698110253547656),(757,14563409944),(760,1144013819610341397),(769,3416405),(776,2089192),(777,1769655),(791,3383655),(793,2089176),(802,1482926),(818,38690312137562603112677408),(824,10469187605),(825,1080949679992283157),(828,2596366326361438861457985946959892),(829,11437274090465717960735),(831,63475173286816934754680979),(837,13134604260167631282212),(838,6235720160275651002503),(843,7969808689242353901701),(847,16510623768),(850,129662016957052695708631072),(853,1612349146718314534),(854,99517749108884),(855,1581230),(859,17114259637),(873,9408965512754818834591),(876,17114734821),(884,17114603673),(887,14093889002892973293630),(892,16510755045),(896,1585336894332870685),(902,1148553161084362911),(904,2924853),(905,2582796402137187459097),(907,15571099801),(910,11437260579666835873814),(912,911162558709727164256689332265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s788477,get4 s788477 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s788477 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xa4c2ae835d08ad 0xe941e486ef03e2 0x36433d40138376 0x4c1f784e4802b) (w 0x1600285a68027 0x66390848f0a89 0x7aa010c62f057d 0x8e0e982570916)) (q (w 0x17a012c4090269 0xc2c0da402780d2 0xae18581908053 0x72018c3090419) (w 0x85c01b401d8752 0xde1858396806b 0x8a01cc30908cd 0x85c00b4023842a))) (q (q (w 0x19e4044819e802f 0x454002404d8c8a 0x1be41fe801c809f 0x14e0058282803b) (w 0x4ec2ad81a50c89 0x16140808029066a 0x410d840f048e 0x170c2cf85af0ae6)) (q (w 0x1912014c005009e 0x132433d85910da6 0x54410d842509f2 0x176192806280b3) (w 0xec4204805905e5 0x1a9202cc0010b7e 0xa5400584d3066a 0x161402a81070b22)))) (q (q (q (w 0x170412381bb08a6 0x86c02e80590db2 0x1844137859f0b5e 0x103c00080290c66) (w 0x2e002804f0b86 0x16fc2c284090061 0x34c28987008053 0xa612380288063)) (q (w 0xe94018404f8002 0x1be412385c10b0a 0x419e8451009e 0x40402640318822) (w 0x10cc21b81b0809b 0xdc240862f0d56 0x82c0448149016a 0x914322817d033e))) (q (q (w 0xe8c12385850202 0x10440ee85bf0b22 0xde00082270396 0x113c123804d0b09) (w 0xdc37c85c10376 0x7c2088001044e 0x7e00580050062 0x125424085d70e39)) (q (w 0x86c04980630202 0xc600085af04ae 0x113c1d2833d0025 0xfdc27940138792) (w 0xf2437784e50ac6 0x13600e804e806f 0xcc08281b90945 0x28401f85e90aca))))) (q (q (q (q (w 0x5140fa80810012 0x52019c11b0d2e 0xcc2c88099068e 0x91c2008585048a) (w 0x1342f585bd0832 0x742df81510746 0x42d782570436 0x2c00f80310ae6)) (q (w 0xb7400c4015800a 0x16f419a811b06e6 0xf2400980370bd6 0x15cc12b8151074a) (w 0x33c2c881bb0062 0x86c00a85c1089e 0x2c00f85af0002 0x3a005c59f000a))) (q (q (w 0x560598013873e 0x12c200cc0010016 0x2c00fc0010026 0xe402481748063) (w 0x42d3821d0126 0xdfc1548044807f 0x114419e80cd03f6 0x11610a80390136)) (q (w 0x742ae86ef0b81 0x3c02285bf0326 0x412b833d08a2 0xfc0008013016e) (w 0x169c00580190062 0x5600a8000801f 0xac2ed82d10059 0x1614080802f0e26)))) (q (q (q (w 0x6c2df8409048e 0x584049821d0072 0xa200dc00104ae 0x40098573007a) (w 0xc400c801b016e 0x2c0008013001e 0x3e1a381ae8017 0x4f200cc3090b79)) (q (w 0x3a00dc4270656 0x102007c4690986 0xa6005830b0612 0x14ac0ff82fb057d) (w 0x2a015c1510982 0x1fc2d3402d817e 0x16f401685430b3e 0xaa017c00b0612))) (q (q (w 0xe7c2e083c902de 0x106420681d300a2 0x167c2d385bf0e2e 0xb42a1802f0b5e) (w 0xc1c2de846f0052 0xe6a014c00b0612 0x1304295820105f6 0x76c15384988057)) (q (w 0xfe41cd828b03b2 0x1324218852f099a 0x80c02584c50bae 0x2641a380f90cf6) (w 0xcc2908591004a 0x10241bb82450056 0x100423783070b7e 0x54412b82470b0a)))))) (q (q (q (q (q (w 0x8426640258b3e 0x6ec01b828d05f2 0x742e083c9089e 0x16bc12b8151004a) (w 0x11bc319859f0b86 0x106c1cf84190a86 0xb400683070032 0x3a006c00b0052)) (q (w 0x2a007c257042a 0xba42b240218032 0x46c1a681bd06e6 0x113c00785910046) (w 0x4e414d8206801f 0x7bc17b841f060a 0x9c301803b09fe 0x158c2ae855f08d6))) (q (q (w 0x2641bb81d3081a 0x4dc02d4023868e 0x7ba012c12d0272 0xed4012868b0e22) (w 0x8c220841f0842 0x98c0c581bf0406 0x16443578099068e 0xb2400785b902f2)) (q (w 0xf2418e832f056e 0x74c1bb801b027a 0xe7c1d685c304ea 0x38c0f9804307f6) (w 0x103401084190e2e 0xb42d3863301be 0x2c1858309060e 0x150c023400f801a)))) (q (q (q (w 0x3400785730b7a 0x2c183830b0612 0x36083848c8017 0x16042c6807d0071) (w 0x1674123806f00e2 0x3e00081e3050e 0x6e18583090ae9 0x184c00d800f0ae5)) (q (w 0x6c002808b0622 0x1c042c2400f8016 0x170c18085d50a26 0x28c044824708fa) (w 0x1044000828708c6 0x142de801b80ce 0x1aa007c00f0016 0x11442c285bf0746))) (q (q (w 0x6400085af048e 0xda010c59f003a 0x11442e08151074a 0xcf42d7821b04ae) (w 0x842cf80190002 0x1400785bd0b86 0xbaa007c00b0032 0x19c42b94007800e)) (q (w 0x2c011c2470043 0x1c343224025800a 0x9e04c840f0b22 0x101c0a2831b000d) (w 0x9c11c81d103ea 0xa0c2228335049a 0x86c322870d07a6 0x109412285af06f2))))) (q (q (q (q (w 0x103c1848001050e 0xec411a80670d6e 0x14a003c40f082e 0x6ec0064027881e) (w 0x1742e0858508a6 0x16bc18480010436 0x91c35b8027066a 0x2c00386d9046a)) (q (w 0xc240028001050e 0x18ca003c59f001e 0x2c002808b04de 0x103c24b800f000e) (w 0x46c0564007801e 0x1ab406480c5028a 0x1064200851103ea 0x94006c30f0a86))) (q (q (w 0x14003800b00ce 0x9e2a185ae801f 0x6ec0a885530519 0x95c2cf85c1089e) (w 0x4b401385c30053 0x74200839f03ea 0x9418784190836 0x11bc0058067001e)) (q (w 0x3e0028001000e 0x1400786e90045 0x7fa002c0070016 0xd40a880d50136) (w 0xe8c036807b03a6 0xc2c2e185bf0b4e 0x11bc2d7859f05da 0x3e18585730a86)))) (q (q (q (w 0x8e2c280790b4d 0x14003800f0015 0x3e00283070c66 0x3c123800d0041) (w 0x36005800700ce 0x18412b844f002d 0x167c2d785a70b82 0x48c1b883350b86)) (q (w 0xcc40c385730a86 0x34005830b0046 0x3e0028307000e 0x1c007840f0d3d) (w 0xa2007c0050616 0x16bc0fa85b9025a 0x100411d839f0b86 0x1064319841b003a))) (q (q (w 0xc1c006800f0c26 0x11bc0058067000a 0x1cc2d34005800e 0x1bba003c00b0ae6) (w 0x54002400d8ac2 0x5e00f8004801f 0x1154346867f0011 0x43c04483ff0802)) (q (w 0x4c2c88039082e 0x4403385bd0046 0x1c0058017042a 0x169c0078001000a) (w 0x2400987168013 0x2600280070002 0x37c2d380790085 0x2418383090c66))))))) (q (q (q (w 0x140058007015e 0x262f8857a800f 0x19ca007c2c300ad 0x32008c579048e) (w 0xc041058503049a 0x138c044815b067a 0x77412384630c8a 0xa1c00580670822)) (q (w 0x1c3088001057a 0x3c0088057000a 0x4c308800b0012 0x2600280070002) (w 0x15cc2de830d0029 0x2600080050012 0x19942f08391087d 0x161438081070a26))) (q (q (w 0x4228824700ba 0xc2d78257067a 0x16f400a84510036 0x140f180130c22) (w 0x2400080070016 0x1dc38b85728007 0x1c000800b0026 0x62000c0050006)) (w 0xc242b980470a86 0x1c00083070616 0xa 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h36 h41 h42 h51 h59 h62 h92 h94 h100 h107 h122 h124 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u43 := (R (R (R Z4104 u36 36) u100 100) u107 107)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u126 := (R (R (R Z4112 u36 36) u62 62) u100 100)
  have good : Claims4 f s788477 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1366 u59 59),(R u121 Z2938 121),(R u1 Z5 1)⟩,⟨Z488,Z1599,Z3432,Z488⟩,⟨Z789,(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3721,Z789⟩,⟨(R u21 Z1077 21),Z2560,Z3945,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1405,(R u57 Z3118 57),(R u1 Z90 1)⟩,⟨Z543,(R (R (R Z1760 u97 97) u100 100) u106 106),Z3509,Z543⟩,⟨Z815,(R u42 Z2336 42),Z3776,Z815⟩,⟨(R u85 Z1168 85),(R u51 Z2648 51),Z4033,(R u85 Z1168 85)⟩⟩,⟨⟨Z175,(R u126 (R u94 Z1542 94) 126),(R Z3237 u59 59),Z175⟩,⟨(R Z612 u92 92),(R u101 Z1934 101),Z3574,(R Z612 u92 92)⟩,⟨Z924,Z2392,Z3829,Z924⟩,⟨Z1214,(R u126 Z2796 126),(R (R Z4110 u36 36) u100 100),Z1214⟩⟩,⟨⟨(R u65 Z434 65),Z1571,Z3327,(R u65 Z434 65)⟩,⟨Z748,Z2025,Z3663,Z748⟩,⟨Z989,Z2457,Z3885,Z989⟩,⟨(R u121 Z1274 121),Z2881,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1388 u92 92),(R u57 (R u42 Z2954 42) 57),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z512,Z1614,Z3439,Z512⟩,⟨Z794,(R u43 (R u42 Z2224 42) 43),Z3746,Z794⟩,⟨(R u94 (R u85 Z1111 85) 94),Z2567,Z3953,(R u94 (R u85 Z1111 85) 94)⟩⟩,⟨⟨(R u1 Z102 1),(R u94 (R u85 Z1475 85) 94),(R u126 (R u121 Z3138 121) 126),(R u1 Z102 1)⟩,⟨Z555,(R u37 Z1873 37),Z3517,Z555⟩,⟨Z822,(R Z2353 u62 62),Z3784,Z822⟩,⟨Z1182,(R u124 Z2684 124),Z4041,Z1182⟩⟩,⟨⟨(R Z326 u5 5),(R u126 (R u94 Z1546 94) 126),(R Z3261 u128 128),(R Z326 u5 5)⟩,⟨(R Z617 u92 92),Z1958,Z3579,(R Z617 u92 92)⟩,⟨Z936,Z2406,Z3835,Z936⟩,⟨Z1219,(R u51 Z2811 51),Z4140,Z1219⟩⟩,⟨⟨Z465,Z1583,Z3337,Z465⟩,⟨Z763,Z2046,Z3670,Z763⟩,⟨Z1014,Z2461,Z3918,Z1014⟩,⟨(R Z1310 u30 30),(R Z2910 u128 128),(R Z1310 u30 30),(R Z1310 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1392 u92 92),(R u124 (R u121 Z3029 121) 124),(R u1 Z44 1)⟩,⟨(R u43 Z521 43),(R Z1630 u30 30),Z3460,(R u43 Z521 43)⟩,⟨Z805,(R (R (R Z2271 u100 100) u106 106) u107 107),Z3756,Z805⟩,⟨(R u21 Z1133 21),(R u51 Z2600 51),(R (R Z3969 u36 36) u100 100),(R u21 Z1133 21)⟩⟩,⟨⟨Z139,(R u126 (R u94 Z1530 94) 126),Z3213,Z139⟩,⟨Z570,(R u101 Z1889 101),Z3525,Z570⟩,⟨Z897,(R u126 Z2371 126),Z3792,Z897⟩,⟨Z1193,(R (R Z2696 u100 100) u115 115),Z4056,Z1193⟩⟩,⟨⟨Z344,Z1557,Z3274,Z344⟩,⟨(R Z643 u5 5),(R u37 Z1969 37),Z3616,(R Z643 u5 5)⟩,⟨(R u51 Z945 51),Z2424,Z3861,(R u51 Z945 51)⟩,⟨Z1235,(R u51 Z2823 51),Z1235,Z1235⟩⟩,⟨⟨(R u42 Z474 42),Z1588,Z3352,(R u42 Z474 42)⟩,⟨Z774,(R u42 (R Z2138 u41 41) 42),Z3707,Z774⟩,⟨(R Z1037 u92 92),(R Z2484 u128 128),Z3925,(R Z1037 u92 92)⟩,⟨(R Z1314 u30 30),(R u57 Z2918 57),(R Z1314 u30 30),(R Z1314 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1397,(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),(R u65 Z69 65)⟩,⟨(R u43 Z531 43),(R (R Z1657 u92 92) u128 128),Z3495,(R u43 Z531 43)⟩,⟨Z809,(R Z2299 u41 41),Z3762,Z809⟩,⟨(R u85 Z1156 85),(R (R u51 Z2616 51) u59 59),Z4017,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z163 u36 36),(R u94 Z1538 94),(R Z3232 u59 59),(R Z163 u36 36)⟩,⟨Z595,(R u37 Z1907 37),Z3568,Z595⟩,⟨Z903,Z2386,Z3823,Z903⟩,⟨Z1199,(R (R Z2777 u53 53) u62 62),(R (R Z4067 u36 36) u100 100),Z1199⟩⟩,⟨⟨Z401,Z1562,Z3319,Z401⟩,⟨Z678,(R u101 Z1986 101),Z3632,Z678⟩,⟨(R Z957 u17 17),Z2435,Z3880,(R Z957 u17 17)⟩,⟨(R u57 Z1248 57),Z2859,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u42 Z478 42),Z1595,Z3399,(R u42 Z478 42)⟩,⟨Z780,(R u43 Z2175 43),Z3715,Z780⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R (R Z2537 u81 81) u97 97) u115 115) u117 117),Z3936,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1349,(R (R u57 (R Z2929 u41 41) 57) u59 59),Z1349,Z1349⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1367 u59 59),(R u121 Z2939 121),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z496,Z1600,Z3433,Z496⟩,⟨Z790,(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3722,Z790⟩,⟨(R u21 Z1080 21),Z2562,Z3946,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1406,(R u57 Z3124 57),(R u1 Z91 1)⟩,⟨Z544,Z1765,Z3510,Z544⟩,⟨Z816,(R u42 Z2340 42),Z3780,Z816⟩,⟨(R u85 Z1169 85),(R u51 Z2651 51),Z4034,(R u85 Z1169 85)⟩⟩,⟨⟨Z181,(R u94 Z1543 94),(R Z3258 u128 128),Z181⟩,⟨(R Z614 u92 92),(R u101 Z1936 101),Z3575,(R Z614 u92 92)⟩,⟨(R Z930 u81 81),(R u43 Z2394 43),Z3830,(R Z930 u81 81)⟩,⟨Z1215,(R u126 Z2797 126),(R (R Z4113 u36 36) u100 100),Z1215⟩⟩,⟨⟨(R u65 Z447 65),Z1572,Z3328,(R u65 Z447 65)⟩,⟨Z749,Z2031,Z3665,Z749⟩,⟨Z995,Z2458,Z3886,Z995⟩,⟨Z1288,Z2884,Z1288,Z1288⟩⟩⟩,⟨⟨⟨Z35,(R Z1389 u92 92),(R u57 Z2955 57),Z35⟩,⟨Z515,(R Z1627 u30 30),Z3445,Z515⟩,⟨Z796,(R u43 (R u42 Z2227 42) 43),Z3747,Z796⟩,⟨Z1129,(R Z2588 u122 122),Z3957,Z1129⟩⟩,⟨⟨(R u1 Z103 1),(R u94 (R u85 Z1482 85) 94),(R u121 Z3144 121),(R u1 Z103 1)⟩,⟨(R Z560 u107 107),(R u37 Z1875 37),Z3519,(R Z560 u107 107)⟩,⟨Z823,(R u126 Z2358 126),Z3786,Z823⟩,⟨Z1187,Z2686,Z4049,Z1187⟩⟩,⟨⟨Z331,(R u94 Z1547 94),(R Z3262 u128 128),Z331⟩,⟨Z619,(R u37 Z1959 37),Z3613,Z619⟩,⟨Z941,Z2411,Z3837,Z941⟩,⟨Z1221,(R u51 Z2813 51),Z4144,Z1221⟩⟩,⟨⟨(R u42 Z466 42),Z1584,Z3339,(R u42 Z466 42)⟩,⟨Z766,(R (R (R Z2112 u97 97) u106 106) u107 107),Z3690,Z766⟩,⟨Z1015,Z2468,Z3919,Z1015⟩,⟨(R Z1311 u30 30),(R Z2911 u128 128),(R Z1311 u30 30),(R Z1311 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1393,(R u121 Z3038 121),(R u1 Z45 1)⟩,⟨(R u43 Z522 43),Z1631,Z3467,(R u43 Z522 43)⟩,⟨Z806,(R u37 Z2278 37),Z3758,Z806⟩,⟨(R u21 Z1140 21),(R u51 Z2606 51),Z3972,(R u21 Z1140 21)⟩⟩,⟨⟨Z141,(R u94 Z1532 94),Z3219,Z141⟩,⟨Z587,(R u101 Z1891 101),Z3563,Z587⟩,⟨Z898,(R u126 Z2375 126),Z3810,Z898⟩,⟨Z1194,Z2753,Z4057,Z1194⟩⟩,⟨⟨Z345,Z1558,Z3284,Z345⟩,⟨Z645,(R u37 Z1970 37),Z3618,Z645⟩,⟨(R u51 Z946 51),Z2428,Z3866,(R u51 Z946 51)⟩,⟨(R u57 Z1239 57),Z2841,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u42 Z475 42),Z1589,Z3359,(R u42 Z475 42)⟩,⟨Z775,(R u42 (R Z2140 u41 41) 42),Z3708,Z775⟩,⟨(R Z1039 u92 92),(R Z2486 u128 128),(R (R Z3928 u36 36) u100 100),(R Z1039 u92 92)⟩,⟨(R u94 Z1331 94),(R u57 Z2923 57),(R u94 Z1331 94),(R u94 Z1331 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1399,(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128),(R u65 Z70 65)⟩,⟨(R u43 Z532 43),(R u42 Z1729 42),Z3500,(R u43 Z532 43)⟩,⟨Z810,(R u101 Z2313 101),Z3763,Z810⟩,⟨(R u85 Z1157 85),(R (R u51 Z2618 51) u59 59),Z4018,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z164 u36 36),(R u126 (R u94 Z1539 94) 126),(R Z3233 u59 59),(R Z164 u36 36)⟩,⟨Z598,(R u37 Z1910 37),Z3569,Z598⟩,⟨(R Z906 u17 17),(R u43 Z2387 43),Z3826,(R Z906 u17 17)⟩,⟨Z1200,(R (R Z2778 u53 53) u62 62),Z4078,Z1200⟩⟩,⟨⟨Z406,Z1563,Z3321,Z406⟩,⟨(R u94 Z703 94),(R u101 Z1998 101),Z3635,(R u94 Z703 94)⟩,⟨Z967,Z2439,Z3881,Z967⟩,⟨(R u57 Z1251 57),Z2863,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u42 Z479 42),Z1596,Z3410,(R u42 Z479 42)⟩,⟨Z781,(R u43 Z2179 43),Z3716,Z781⟩,⟨(R u85 Z1060 85),Z2541,Z3939,(R u85 Z1060 85)⟩,⟨(R Z1363 u59 59),(R u121 Z2935 121),(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1379,(R u121 Z2941 121),(R u65 Z19 65)⟩,⟨Z499,Z1603,Z3434,Z499⟩,⟨Z791,(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3724,Z791⟩,⟨(R u94 (R u85 Z1104 85) 94),Z2563,(R (R Z3949 u36 36) u100 100),(R u94 (R u85 Z1104 85) 94)⟩⟩,⟨⟨(R u1 Z92 1),Z1408,(R u126 (R u121 Z3132 121) 126),(R u1 Z92 1)⟩,⟨Z546,(R u51 (R u43 Z1782 43) 51),Z3512,Z546⟩,⟨Z820,(R u42 Z2342 42),Z3782,Z820⟩,⟨(R u85 Z1170 85),(R u51 Z2654 51),Z4035,(R u85 Z1170 85)⟩⟩,⟨⟨Z184,(R u126 (R u94 Z1544 94) 126),(R Z3259 u128 128),Z184⟩,⟨(R Z615 u92 92),(R u101 Z1937 101),Z3577,(R Z615 u92 92)⟩,⟨(R Z932 u81 81),(R u43 Z2399 43),Z3832,(R Z932 u81 81)⟩,⟨Z1216,(R Z2802 u117 117),Z4133,Z1216⟩⟩,⟨⟨Z455,Z1580,Z3331,Z455⟩,⟨Z757,(R Z2033 u36 36),Z3666,Z757⟩,⟨Z1011,Z2459,(R (R Z3906 u36 36) u100 100),Z1011⟩,⟨Z1296,Z2885,Z1296,Z1296⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1390 u92 92),(R u57 (R u42 Z2956 42) 57),(R u1 Z39 1)⟩,⟨(R u43 Z516 43),(R Z1628 u30 30),Z3447,(R u43 Z516 43)⟩,⟨Z797,(R u43 Z2230 43),Z3749,Z797⟩,⟨(R u21 Z1130 21),(R Z2589 u122 122),Z3960,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1487 85),(R (R u126 (R Z3205 u122 122) 126) u128 128),(R u1 Z104 1)⟩,⟨(R Z564 u107 107),(R u37 Z1879 37),Z3521,(R Z564 u107 107)⟩,⟨Z883,(R u126 Z2365 126),Z3787,Z883⟩,⟨Z1188,(R u124 Z2688 124),Z4050,Z1188⟩⟩,⟨⟨Z334,Z1553,Z3272,Z334⟩,⟨Z621,(R u37 Z1960 37),Z3614,Z621⟩,⟨(R u51 Z943 51),Z2417,Z3841,(R u51 Z943 51)⟩,⟨Z1223,Z2814,Z4147,Z1223⟩⟩,⟨⟨(R u42 Z469 42),Z1586,Z3341,(R u42 Z469 42)⟩,⟨Z771,(R u42 Z2133 42),Z3694,Z771⟩,⟨Z1031,Z2474,Z3923,Z1031⟩,⟨Z1312,(R u57 Z2915 57),Z1312,Z1312⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1395,(R (R u124 (R Z3099 u122 122) 124) u128 128),(R u65 Z63 65)⟩,⟨(R u43 Z525 43),(R Z1632 u30 30),Z3488,(R u43 Z525 43)⟩,⟨Z807,(R u37 Z2284 37),Z3759,Z807⟩,⟨(R u21 Z1144 21),(R u51 Z2613 51),Z3973,(R u21 Z1144 21)⟩⟩,⟨⟨Z149,(R u126 (R u94 Z1533 94) 126),Z3227,Z149⟩,⟨Z588,(R u101 Z1895 101),Z3564,Z588⟩,⟨Z899,Z2382,Z3816,Z899⟩,⟨Z1196,Z2765,Z4061,Z1196⟩⟩,⟨⟨Z360,Z1559,Z3317,Z360⟩,⟨(R Z669 u69 69),(R u37 Z1972 37),Z3619,(R Z669 u69 69)⟩,⟨(R u51 Z954 51),(R Z2430 u107 107),Z3868,(R u51 Z954 51)⟩,⟨(R u57 Z1242 57),Z2842,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z476,Z1591,Z3385,Z476⟩,⟨Z777,(R u42 (R Z2141 u41 41) 42),Z3712,Z777⟩,⟨(R Z1040 u92 92),(R Z2487 u128 128),Z3931,(R Z1040 u92 92)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u57 Z2925 57),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1400,Z3105,(R u65 Z71 65)⟩,⟨Z533,(R u42 Z1732 42),Z3501,Z533⟩,⟨Z813,Z2329,Z3764,Z813⟩,⟨(R u85 Z1159 85),(R (R u51 Z2619 51) u59 59),Z4019,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z165 u36 36),(R u94 Z1540 94),(R Z3234 u59 59),(R Z165 u36 36)⟩,⟨Z604,(R u37 Z1911 37),Z3570,Z604⟩,⟨Z920,(R u43 Z2388 43),Z3827,Z920⟩,⟨Z1202,(R u126 Z2790 126),(R (R Z4105 u36 36) u100 100),Z1202⟩⟩,⟨⟨(R u1 Z408 1),Z1566,Z3322,(R u1 Z408 1)⟩,⟨Z719,Z2011,Z3637,Z719⟩,⟨Z968,Z2450,Z3882,Z968⟩,⟨(R u121 Z1265 121),Z2869,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z480,Z1597,Z3412,Z480⟩,⟨Z783,(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3718,Z783⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2551,Z3940,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1364 u59 59),(R u121 Z2936 121),(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1384,(R (R u121 Z2945 121) u122 122),(R u65 Z21 65)⟩,⟨(R Z507 u106 106),Z1606,Z3437,(R Z507 u106 106)⟩,⟨Z793,Z2223,Z3733,Z793⟩,⟨(R u94 (R u85 Z1107 85) 94),Z2565,Z3952,(R u94 (R u85 Z1107 85) 94)⟩⟩,⟨⟨(R u1 Z99 1),Z1411,(R u126 (R u121 Z3137 121) 126),(R u1 Z99 1)⟩,⟨Z550,(R u51 (R u43 Z1785 43) 51),Z3515,Z550⟩,⟨Z821,(R u42 Z2347 42),Z3783,Z821⟩,⟨(R u85 Z1171 85),Z2660,(R (R Z4038 u36 36) u100 100),(R u85 Z1171 85)⟩⟩,⟨⟨(R Z323 u5 5),(R u126 (R u94 Z1545 94) 126),(R Z3260 u128 128),(R Z323 u5 5)⟩,⟨(R Z616 u92 92),(R u101 Z1941 101),Z3578,(R Z616 u92 92)⟩,⟨(R Z934 u81 81),(R u43 Z2401 43),Z3833,(R Z934 u81 81)⟩,⟨Z1217,Z2806,Z4137,Z1217⟩⟩,⟨⟨Z459,Z1582,Z3333,Z459⟩,⟨Z760,(R Z2034 u36 36),Z3668,Z760⟩,⟨Z1013,Z2460,Z3910,Z1013⟩,⟨(R Z1309 u30 30),(R Z2907 u128 128),(R Z1309 u30 30),(R Z1309 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1391 u92 92),(R u124 (R u121 Z3026 121) 124),(R u1 Z43 1)⟩,⟨(R u43 Z519 43),(R Z1629 u30 30),Z3449,(R u43 Z519 43)⟩,⟨Z804,(R u124 Z2268 124),Z3752,Z804⟩,⟨(R u21 Z1131 21),(R Z2591 u122 122),Z3964,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u94 Z1529 94),Z3211,(R u65 Z128 65)⟩,⟨Z565,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3524,Z565⟩,⟨Z894,(R u126 Z2369 126),Z3789,Z894⟩,⟨Z1191,(R u124 Z2691 124),(R (R Z4053 u36 36) u100 100),Z1191⟩⟩,⟨⟨Z343,Z1554,Z3273,Z343⟩,⟨Z622,(R u37 Z1961 37),Z3615,Z622⟩,⟨Z944,Z2418,Z3854,Z944⟩,⟨Z1226,Z2815,Z4164,Z1226⟩⟩,⟨⟨(R u42 Z472 42),Z1587,Z3351,(R u42 Z472 42)⟩,⟨Z772,(R u42 Z2135 42),Z3696,Z772⟩,⟨(R Z1036 u92 92),(R Z2482 u128 128),Z3924,(R Z1036 u92 92)⟩,⟨(R Z1313 u30 30),(R u57 Z2916 57),(R Z1313 u30 30),(R Z1313 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1396,(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128),(R u65 Z64 65)⟩,⟨(R u43 Z528 43),(R u94 Z1634 94),Z3491,(R u43 Z528 43)⟩,⟨Z808,(R u37 Z2285 37),Z3761,Z808⟩,⟨(R u21 Z1145 21),(R (R u51 Z2615 51) u59 59),Z3980,(R u21 Z1145 21)⟩⟩,⟨⟨Z158,(R u126 (R u94 Z1536 94) 126),Z3231,Z158⟩,⟨Z589,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3566,Z589⟩,⟨Z901,Z2385,Z3817,Z901⟩,⟨Z1197,Z2766,Z4064,Z1197⟩⟩,⟨⟨Z378,Z1560,Z3318,Z378⟩,⟨Z671,(R u37 Z1974 37),Z3620,Z671⟩,⟨(R u51 Z956 51),(R Z2434 u107 107),Z3875,(R u51 Z956 51)⟩,⟨(R u57 Z1245 57),(R (R Z2855 u115 115) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u42 Z477 42),Z1592,Z3390,(R u42 Z477 42)⟩,⟨Z778,(R u42 (R Z2142 u41 41) 42),Z3713,Z778⟩,⟨(R Z1041 u92 92),(R u57 (R u51 Z2490 51) 57),Z3932,(R Z1041 u92 92)⟩,⟨Z1341,(R u57 Z2927 57),Z1341,Z1341⟩⟩⟩,⟨⟨⟨Z88,Z1402,(R u57 Z3117 57),Z88⟩,⟨Z541,(R (R Z1735 u33 33) u36 36),Z3508,Z541⟩,⟨Z814,(R u42 Z2330 42),Z3775,Z814⟩,⟨(R u85 Z1166 85),Z2647,(R (R Z4022 u36 36) u100 100),(R u85 Z1166 85)⟩⟩,⟨⟨Z172,(R u126 (R u94 Z1541 94) 126),(R Z3236 u59 59),Z172⟩,⟨Z606,(R u37 Z1913 37),Z3572,Z606⟩,⟨Z923,(R u43 Z2389 43),Z3828,Z923⟩,⟨Z1213,(R u126 Z2794 126),(R (R Z4106 u36 36) u100 100),Z1213⟩⟩,⟨⟨(R Z429 u41 41),Z1569,Z3325,(R Z429 u41 41)⟩,⟨Z747,Z2019,Z3661,Z747⟩,⟨Z970,Z2456,Z3883,Z970⟩,⟨(R u121 Z1271 121),Z2875,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z486,Z1598,Z3424,Z486⟩,⟨Z787,(R u43 (R Z2192 u41 41) 43),Z3719,Z787⟩,⟨Z1076,Z2557,Z3944,Z1076⟩,⟨(R Z1365 u59 59),(R u121 Z2937 121),(R Z1365 u59 59),(R Z1365 u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
