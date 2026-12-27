import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 125355600674856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288702989) (lf 14832738445) (lf 141303956283625)) (node (node (lf 112161729937549) (lf 15772221512) (lf 112161729937549) (lf 112161729937549)) (lf 1387141674136125460) (lf 990909030104334484) (lf 3408183)) (node (lf 6241394715) (lf 4228309023) (lf 6376054815) (lf 3506533)) (node (lf 125905424130181) (lf 47834058006599) (lf 136904835915977) (lf 1597592))) (node (node (node (lf 4630683653) (lf 15772057652) (lf 4630683653) (lf 4630683653)) (lf 4228243495) (lf 14966972615) (lf 25636356158)) (node (node (lf 7674638247921714299016) (lf 126458870415456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396149973036711958) (lf 14899929286) (lf 3293509)) (node (lf 999887088878043278) (lf 1441187619047702576) (lf 1585320401457348688) (lf 3391859)) (node (lf 88858040197222780681601030) (lf 118211393151111) (lf 1925347) (lf 10603749406))) (node (node (node (lf 4765048839) (lf 109964048269376) (lf 4765048839) (lf 4765048839)) (lf 3288719377) (lf 101553310987325458780586000) (lf 3416479)) (node (lf 5704425477) (lf 12819325083) (lf 6510321755) (lf 3211601)) (node (lf 123705863954585) (lf 1153027620096835744) (lf 1859683) (lf 3383707)) (node (lf 26940786647049) (lf 936859236700815496) (lf 909359) (lf 12215148598))) (node (node (node (lf 92919001325703) (lf 15033983072) (lf 92919001325703) (lf 92919001325703)) (lf 1466419) (lf 6107586579) (lf 3375401)) (node (lf 47832446984199) (lf 4094074925) (lf 1008927827197329612) (lf 3211615)) (node (lf 1466531) (lf 55531042021381) (lf 9003074083391570215076) (lf 109960827043856)) (node (lf 1044931881915957384) (lf 1679437) (lf 2056437) (lf 15435874339)))) (node (node (node (node (lf 1597573) (lf 16644374568) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 5436465223) (lf 16712106216)) (node (node (lf 113809185431687) (lf 125358553464916) (lf 113809185431687) (lf 113809185431687)) (lf 103915996995749) (lf 1098999269653250196) (lf 3522871)) (node (lf 4093911061) (lf 106115691372719) (lf 123710025195679) (lf 3424615)) (node (lf 125906229436549) (lf 56629748359175) (lf 136904835899561) (lf 15033630816))) (node (node (node (lf 13221568645) (lf 13087719478) (lf 13221568645) (lf 13221568645)) (lf 11879702671) (lf 14966972559) (lf 17249009888)) (node (node (lf 1543675923) (lf 126459138850916) (lf 1543675923) (lf 1543675923)) (lf 104465887019174) (lf 12765570287955625000986) (lf 3342663)) (node (lf 1318945) (lf 1441187618913386528) (lf 1585320401323032608) (lf 3252619)) (node (lf 100616656707719) (lf 8486466157489704943750) (lf 7315693645) (lf 117658348077086))) (node (node (node (lf 11208351879) (lf 125357211287616) (lf 11208351879) (lf 11208351879)) (lf 35737416572945) (lf 123709085556937) (lf 3383707)) (node (lf 117108257235091) (lf 1548349) (lf 761947) (lf 3473749)) (node (lf 106113677861009) (lf 680003) (lf 8634112179769926238370) (lf 3506559)) (node (lf 1333091880732491784) (lf 1044949476249731208) (lf 131407344681134) (lf 1335363))) (node (node (node (lf 92919001325701) (lf 15436636262) (lf 92919001325701) (lf 92919001325701)) (lf 3959873587) (lf 14698602707) (lf 3522857)) (node (lf 10268868744) (lf 106115557138605) (lf 123160135106764) (lf 3440993)) (node (lf 55528357437477) (lf 125907840344261) (lf 1612349146651181094) (lf 125353990062096)) (node (lf 1417379) (lf 5436448781) (lf 2056419) (lf 1925283)))) (node (node (node (node (lf 1335443) (lf 13087703092) (lf 1335443) (lf 1335443)) (lf 11611185293) (lf 7449731143) (lf 25502253116)) (node (node (lf 113810124955783) (lf 16644735060) (lf 113810124955783) (lf 113810124955783)) (lf 1098977826827436180) (lf 52232641372183) (lf 3408193)) (node (lf 10478164998020239884300) (lf 105015642808479) (lf 122610245099679) (lf 3375473)) (node (lf 1368103) (lf 98531217785703672605851654) (lf 1049465172316979368) (lf 1925272))) (node (node (node (lf 11074183301) (lf 123157516910646) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 6510223439) (lf 3162371)) (node (node (lf 14161191059) (lf 15435915366) (lf 14161191059) (lf 14161191059)) (lf 104465887019174) (lf 14832853147) (lf 3457353)) (node (lf 35736342749201) (lf 106115557105825) (lf 141302345474257) (lf 3375485)) (node (lf 127005338427527) (lf 1477224663142154308) (lf 7315693645) (lf 10604077086))) (node (node (node (lf 1122313) (lf 16644571200) (lf 1122313) (lf 1122313)) (lf 106114751783081) (lf 941365585509941392) (lf 3490077)) (node (lf 117110136316053) (lf 4094124085) (lf 6510321741) (lf 3408215)) (node (lf 1008911880453079184) (lf 1728707) (lf 1603340847750594596) (lf 9663963152)) (node (lf 128104984289447) (lf 1794253) (lf 202317522370608) (lf 14227767331))) (node (node (node (lf 110512261177481) (lf 2031683) (lf 110512261177481) (lf 110512261177481)) (lf 12148170899) (lf 1531274456545771588) (lf 3326251)) (node (lf 6107160603) (lf 4362592315) (lf 53332690001999) (lf 3539297)) (node (lf 55528894341157) (lf 125908377247941) (lf 128108608413863) (lf 10604445726)) (node (lf 1532079) (lf 7315628109) (lf 1728691) (lf 100066832859176)))) (node (node (node (node (lf 2483101701) (lf 123157382692916) (lf 2483101701) (lf 2483101701)) (lf 8707709976289488437388) (lf 14027448519) (lf 208914457788476)) (node (node (lf 97316511015049) (lf 14362173526) (lf 97316511015049) (lf 97316511015049)) (lf 34638307680295) (lf 12617996332616565440534) (lf 3522881)) (node (lf 86441664369572614550798358) (lf 1581121) (lf 1004422578034032798) (lf 3482023)) (node (lf 56628540153895) (lf 127008023060679) (lf 909419) (lf 92369580261406))) (node (node (node (lf 1105927) (lf 15772074038) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 6510223433) (lf 3252619)) (node (node (lf 3556941843) (lf 2031851) (lf 3556941843) (lf 3556941843)) (lf 11584834534455804051482) (lf 14698569883) (lf 3244363)) (node (lf 6510092321) (lf 869299194305052832) (lf 1013431976714698912) (lf 3473789)) (node (lf 8486322024707295297670) (lf 1477224663142137864) (lf 909415) (lf 11275624488))) (node (node (node (lf 40134925950981) (lf 14228676692) (lf 40134925950981) (lf 40134925950981)) (lf 106114751733905) (lf 6107603027) (lf 3178789)) (node (lf 954862087049461892) (lf 4362575925) (lf 761941) (lf 3539287)) (node (lf 417827) (lf 55530505183301) (lf 9003074085041039229124) (lf 100065222246416)) (node (lf 128104984289417) (lf 1925327) (lf 811091) (lf 15033172003))) (node (node (node (lf 5167521805) (lf 123158724870216) (lf 5167521805) (lf 5167521805)) (lf 33538661834789) (lf 1531274456545656852) (lf 3473717)) (node (lf 119857371898002) (lf 4362592287) (lf 6510338079) (lf 3375461)) (node (lf 99517413531813) (lf 8412634141899923931268) (lf 1071983720075411622) (lf 12080840756)) (node (lf 1053944579064430754) (lf 14027432077) (lf 16712114357) (lf 109962437656616))))) (node (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 15906480269) (lf 140754200461544)) (node (node (lf 112161729912964) (lf 16644636744) (lf 112161729912964) (lf 112161729912964)) (lf 1387137825643986964) (lf 1098999269653364884) (lf 3424567)) (node (lf 4093861909) (lf 4228243487) (lf 6375989279) (lf 3539301)) (node (lf 99517413499013) (lf 56630151028807) (lf 136904835915945) (lf 13423018056))) (node (node (node (lf 4630814725) (lf 16644472884) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 16040714439) (lf 210014103650366)) (node (node (lf 7674638256168252850316) (lf 15033262176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1396146124410372118) (lf 122060220809414) (lf 3342661)) (node (lf 999903581619609754) (lf 1441187619047702560) (lf 1585320401457348640) (lf 3424627)) (node (lf 100617059377319) (lf 127008023044231) (lf 2056427) (lf 13087522846))) (node (node (node (lf 9597689991) (lf 116561118134336) (lf 9597689991) (lf 9597689991)) (lf 35737416605737) (lf 123709085573321) (lf 3449251)) (node (lf 5704687637) (lf 16845889723) (lf 6510321755) (lf 3375445)) (node (lf 106113677910161) (lf 1597507) (lf 6913040483) (lf 3408255)) (node (lf 1333091880732508196) (lf 8560226109437932765320) (lf 7449927759) (lf 12885426211))) (node (node (node (lf 110511187370119) (lf 15301640259) (lf 110511187370119) (lf 110511187370119)) (lf 3691421747) (lf 14430150867) (lf 3408169)) (node (lf 10256632915856606773254) (lf 499765) (lf 123160135155924) (lf 3318163)) (node (lf 1859747) (lf 97926090784102505085681668) (lf 9003074085041038983332) (lf 116557896908816)) (node (lf 1044931881915941000) (lf 5436448837) (lf 2007267) (lf 15436374118)))) (node (node (node (node (lf 1204359) (lf 100067638165556) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 6376005711) (lf 17181909224)) (node (node (lf 96217938927759) (lf 126458065109076) (lf 96217938927759) (lf 96217938927759)) (lf 846776247694688404) (lf 1761367) (lf 3359035)) (node (lf 6241394709) (lf 106115691372703) (lf 123710025162959) (lf 3457383)) (node (lf 6641602578041397330052) (lf 56630687948871) (lf 128108474212521) (lf 15302066276))) (node (node (node (lf 10000375941) (lf 109963377180726) (lf 10000375941) (lf 10000375941)) (lf 16040468655) (lf 1712209) (lf 17249009856)) (node (node (lf 1812111379) (lf 15301697636) (lf 1812111379) (lf 1812111379)) (lf 12752183474) (lf 14967087323) (lf 3375433)) (node (lf 2214846481) (lf 106115691323553) (lf 141302345490653) (lf 3449251)) (node (lf 127005875314855) (lf 1646665) (lf 7315693613) (lf 123155906297886))) (node (node (node (lf 13355835527) (lf 126456722931776) (lf 13355835527) (lf 13355835527)) (lf 4362477609) (lf 123709085556881) (lf 3178761)) (node (lf 117110136283283) (lf 35738222026805) (lf 53332555767885) (lf 3490133)) (node (lf 123705863905425) (lf 811075) (lf 1876069) (lf 3539327)) (node (lf 92919941079177) (lf 12175328519692063703106) (lf 7449976913) (lf 1597603))) (node (node (node (lf 110511187370117) (lf 1925187) (lf 110511187370117) (lf 110511187370117)) (lf 3691405331) (lf 14430134419) (lf 3195179)) (node (lf 10738671752) (lf 105565801365676) (lf 1826911) (lf 3473761)) (node (lf 29139809902597) (lf 125908377215173) (lf 13208364209366475784230) (lf 126453501706256)) (node (lf 1532077) (lf 6241755205) (lf 2056403) (lf 2031651)))) (node (node (node (node (lf 1597587) (lf 109963242962996) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 7449862223) (lf 25502122044)) (node (node (lf 927837190414786694) (lf 123159664394326) (lf 927837190414786694) (lf 927837190414786694)) (lf 9002857884217955877012) (lf 1540282755446358086) (lf 3440961)) (node (lf 1302559) (lf 864796144299327662) (lf 122609976598687) (lf 3408241)) (node (lf 30239724216359) (lf 118211393167559) (lf 1117020816129196200) (lf 2031768))) (node (node (node (lf 13221666949) (lf 125356540198966) (lf 13221666949) (lf 13221666949)) (lf 12819226767) (lf 53331750395977) (lf 3187075)) (node (node (lf 14161240211) (lf 15772467302) (lf 14161240211) (lf 14161240211)) (lf 4228358203) (lf 14967070931) (lf 3490121)) (node (lf 53330676293663) (lf 141300197728433) (lf 141302345474209) (lf 3391869)) (node (lf 127005875298439) (lf 12101424440460528091144) (lf 7315693613) (lf 15771877406))) (node (node (node (lf 40133315338247) (lf 13422362691) (lf 40133315338247) (lf 40133315338247)) (lf 106114751783057) (lf 1008921229322190992) (lf 3522845)) (node (lf 117110136283269) (lf 499771) (lf 794717) (lf 3424599)) (node (lf 1335331) (lf 1859779) (lf 1603336999258325028) (lf 10939924496)) (node (lf 128104447402121) (lf 1925325) (lf 1657385143260282928) (lf 14228414548))) (node (node (node (lf 110512261243017) (lf 2031811) (lf 110512261243017) (lf 110512261243017)) (lf 12550856883) (lf 1531274456545771540) (lf 3375413)) (node (lf 102815008776339) (lf 35738356211743) (lf 6510338135) (lf 3228003)) (node (lf 55528894275589) (lf 125907840311429) (lf 1071984270166999238) (lf 1245219)) (node (lf 1925295) (lf 14027432133) (lf 1126034062429536434) (lf 105564391079976)))) (node (node (node (node (lf 4630585349) (lf 125356405981236) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 14966989007) (lf 7449862207)) (node (node (lf 114910844690577) (lf 15772336214) (lf 114910844690577) (lf 114910844690577)) (lf 34638307680279) (lf 122060220809414) (lf 3547567)) (node (lf 86441664369572614550765582) (lf 35738356260913) (lf 1843297) (lf 3506545)) (node (lf 56627600613383) (lf 118210990497927) (lf 876643) (lf 98966650126366))) (node (node (node (lf 4764803079) (lf 16644489270) (lf 4764803079) (lf 4764803079)) (lf 35737416622121) (lf 53331750363153) (lf 3293443)) (node (lf 5704425491) (lf 12819341499) (lf 9224371956933029675162) (lf 3293515)) (node (lf 53330676293649) (lf 1153027620231151792) (lf 1153045214564941984) (lf 3506557)) (node (lf 1384489) (lf 110514274869385) (lf 7449927759) (lf 12080021539))) (node (node (node (lf 40134926016521) (lf 14362001475) (lf 40134926016521) (lf 40134926016521)) (lf 864788446912544936) (lf 5704933395) (lf 3227941)) (node (lf 30238650327059) (lf 4362575917) (lf 761933) (lf 3391835)) (node (lf 811043) (lf 55531042054213) (lf 9003074085041039229092) (lf 105562780467216)) (node (lf 792726454291169416) (lf 1794243) (lf 811059) (lf 15033720928))) (node (node (node (lf 9887797121270329483268) (lf 125357748158536) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 33538661834773) (lf 121510330785941) (lf 3506485)) (node (lf 119859250970779) (lf 4228341815) (lf 6376087639) (lf 3391845)) (node (lf 125905692598437) (lf 8412670170696942895236) (lf 136904835916005) (lf 12215058486)) (node (lf 1417261) (lf 14832738501) (lf 16443547861) (lf 116559507521576))))) (node (node (node (node (node (lf 1204357) (lf 11275165736) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 8707854109071898083468) (lf 140754200461544)) (node (node (lf 1171471) (lf 117661971955796) (lf 1171471) (lf 1171471)) (lf 11363464594523139899412) (lf 1098995421161226388) (lf 3473719)) (node (lf 6241345557) (lf 106115691405495) (lf 105784551419033653416149022) (lf 3359079)) (node (lf 125906229502117) (lf 56630687899719) (lf 128108608430249) (lf 14228324436))) (node (node (node (lf 10000343173) (lf 105565330604086) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 13893165199) (lf 210014103650366)) (node (node (lf 7674638256168252850312) (lf 15772418144) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11437260579116744491030) (lf 1794139) (lf 3227975)) (node (lf 999903581619609742) (lf 11806208975238779502624) (lf 12986944728738600452128) (lf 3506547)) (node (lf 96218610196615) (lf 7896134315035445444742) (lf 1941613) (lf 109961766567966))) (node (node (node (lf 11208302727) (lf 117660629778496) (lf 11208302727) (lf 11208302727)) (lf 3288703017) (lf 114912858284177) (lf 3514795)) (node (lf 46732801122309) (lf 12550824091) (lf 6241869909) (lf 3391829)) (node (lf 123705863954577) (lf 565315) (lf 106993846205060452603936802) (lf 3441023)) (node (lf 1333088032240467976) (lf 1044945627757707400) (lf 7449927727) (lf 12886237248))) (node (node (node (lf 110512261111943) (lf 15302418532) (lf 110512261111943) (lf 110512261111943)) (lf 3959857203) (lf 14698586323) (lf 3424553)) (node (lf 87971199090824) (lf 499757) (lf 123160135155916) (lf 3375457)) (node (lf 1351717) (lf 97926681115943859833552900) (lf 1892455) (lf 117657408552976)) (node (lf 10994736881380318609442) (lf 6241787981) (lf 2007251) (lf 1925155)))) (node (node (node (node (lf 1335431) (lf 105565196386356) (lf 1335431) (lf 1335431)) (lf 11879686285) (lf 7449747535) (lf 138004414546106)) (node (node (lf 113810124972175) (lf 14227955796) (lf 113810124972175) (lf 113810124972175)) (lf 1098981675319574692) (lf 52232641470535) (lf 3391803)) (node (lf 6241624097) (lf 106115691307167) (lf 123710025162911) (lf 3506535)) (node (lf 8412490009117514285188) (lf 56630687883271) (lf 136904835670185) (lf 15436284006))) (node (node (node (lf 11074117765) (lf 116560447045686) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 53331750412361) (lf 17248813248)) (node (node (lf 10403094675) (lf 15772450916) (lf 10403094675) (lf 10403094675)) (lf 12282380454) (lf 14832853203) (lf 3408201)) (node (lf 4362346527) (lf 141300197744817) (lf 141302345490641) (lf 3187075)) (node (lf 127004935774343) (lf 44535120453701) (lf 893005) (lf 125354929586206))) (node (node (node (lf 13356032135) (lf 12885778496) (lf 13356032135) (lf 13356032135)) (lf 3288670225) (lf 123709085524113) (lf 3293453)) (node (lf 99516071190661) (lf 4362575931) (lf 6510321749) (lf 3539285)) (node (lf 123708011454617) (lf 1614019) (lf 55531981545509) (lf 10201726992)) (node (lf 128104447402149) (lf 1695949) (lf 7449976881) (lf 13422362659))) (node (node (node (lf 92919001391241) (lf 1597547) (lf 92919001391241) (lf 92919001391241)) (lf 12282405043) (lf 1744981) (lf 3244331)) (node (lf 87971199090824) (lf 103916332548268) (lf 53332690034775) (lf 3490145)) (node (lf 55528894308389) (lf 117111478853765) (lf 1612345298024710182) (lf 15771762704)) (node (lf 1925293) (lf 7315497029) (lf 1859795) (lf 2031779)))) (node (node (node (node (lf 873787397950718084) (lf 116560312827956) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 7449731087) (lf 208914457788476)) (node (node (lf 927837191354310790) (lf 125358687682646) (lf 927837191354310790) (lf 927837191354310790)) (lf 1098981675319459988) (lf 1540282755446358038) (lf 3473729)) (node (lf 34636831121431) (lf 864796144299262110) (lf 1008928926708973774) (lf 3441009)) (node (lf 56628003282983) (lf 127007486189767) (lf 1925227) (lf 10603487262))) (node (node (node (lf 13221798021) (lf 126456051843126) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 5436448841) (lf 3195139)) (node (node (lf 945853788618653843) (lf 16644882534) (lf 945853788618653843) (lf 945853788618653843)) (lf 4094124083) (lf 16846151899) (lf 3539273)) (node (lf 4362346513) (lf 141300197728417) (lf 141302345375905) (lf 3416479)) (node (lf 6715398561535624495238) (lf 1477220814650114056) (lf 130307833036972) (lf 16644292638))) (node (node (node (lf 40134925950983) (lf 13423370312) (lf 40134925950983) (lf 40134925950983)) (lf 106114751766697) (lf 1728595) (lf 3490079)) (node (lf 810731505810817156) (lf 35738221977645) (lf 6241820749) (lf 3473751)) (node (lf 303139) (lf 1613893) (lf 1603340847750348836) (lf 92368640737296)) (node (lf 97318121808009) (lf 1695939) (lf 202317522141232) (lf 14362001443))) (node (node (node (lf 7379454313395251101828) (lf 116561655005256) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12282388627) (lf 1531270608053633044) (lf 3391797)) (node (lf 120407194820755) (lf 4362592311) (lf 53332690001951) (lf 3309923)) (node (lf 88253503491431971867082756) (lf 125908377182341) (lf 1071984270166999206) (lf 1335448)) (node (lf 1532067) (lf 14832771277) (lf 16712114405) (lf 11274838056)))) (node (node (node (node (lf 4630618117) (lf 126455917625396) (lf 4630618117) (lf 4630618117)) (lf 4228259887) (lf 16040730831) (lf 25636487262)) (node (node (lf 6493974569610265067656) (lf 16644751446) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 34638307581975) (lf 14899929298) (lf 3178821)) (node (lf 122608365609119) (lf 35738356260897) (lf 53332690051153) (lf 3539313)) (node (lf 56628540203047) (lf 127007083520135) (lf 1941739) (lf 100066161770526))) (node (node (node (lf 2617434119) (lf 12885450816) (lf 2617434119) (lf 2617434119)) (lf 3288719401) (lf 5436416017) (lf 3326211)) (node (lf 46732801122323) (lf 12685107355) (lf 1810525) (lf 3342667)) (node (lf 88521357598865) (lf 1153027620231151776) (lf 1153045214564843680) (lf 3539325)) (node (lf 26940786663461) (lf 128106595147913) (lf 7449927727) (lf 12080930868))) (node (node (node (lf 9740205138888510980100) (lf 14362894422) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 797232803100295312) (lf 6107619411) (lf 3309861)) (node (lf 47832446984211) (lf 532541) (lf 123709890978005) (lf 3440987)) (node (lf 1351843) (lf 46734143692805) (lf 8707908163813707907236) (lf 9664225296)) (node (lf 1044931881915957412) (lf 1925339) (lf 679987) (lf 15301640227))) (node (node (node (lf 112711552868493) (lf 126457259802696) (lf 112711552868493) (lf 112711552868493)) (lf 33538661720085) (lf 117112149942421) (lf 3522869)) (node (lf 119859250946194) (lf 4228341791) (lf 6376087583) (lf 3424613)) (node (lf 99517145063557) (lf 8412670172895966150788) (lf 128108608659657) (lf 12886147136)) (node (lf 3288703013) (lf 15906480325) (lf 16443547829) (lf 117659019165736))))) (node (node (node (node (node (lf 1335429) (lf 15771959336) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 1695823) (lf 17181909236)) (node (node (lf 87420906365063) (lf 123159530176596) (lf 87420906365063) (lf 87420906365063)) (lf 1387141674136010772) (lf 9003002017000365523092) (lf 3506487)) (node (lf 6241624091) (lf 106115691405471) (lf 123710025195735) (lf 3408231)) (node (lf 125905692565637) (lf 47833655336967) (lf 136904835899593) (lf 14362542166))) (node (node (node (lf 11074084997) (lf 12214362166) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 16040845519) (lf 141303956119745)) (node (node (lf 7674638256168252833928) (lf 16644833376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105015642841255) (lf 6376104027) (lf 3293511)) (node (lf 999903581552459918) (lf 1441187619047604256) (lf 1585320401457250336) (lf 3539315)) (node (lf 127005338443943) (lf 8486430125394151096454) (lf 893029) (lf 116558836432926))) (node (node (node (lf 13355786375) (lf 123158187999296) (lf 13355786375) (lf 13355786375)) (lf 4362477613) (lf 123709085573265) (lf 3547567)) (node (lf 99516071190675) (lf 9224227824150620029082) (lf 6241869909) (lf 3424597)) (node (lf 123708011454623) (lf 581699) (lf 15504023779) (lf 3473791)) (node (lf 1333091880732508168) (lf 1044949476249747592) (lf 131407344877774) (lf 1597475))) (node (node (node (lf 84122371432581) (lf 15435874371) (lf 84122371432581) (lf 84122371432581)) (lf 3557187603) (lf 14295916691) (lf 3457321)) (node (lf 10738671764) (lf 106115557187765) (lf 121510666338508) (lf 3408225)) (node (lf 29140078370853) (lf 117111747322053) (lf 1612349146651181126) (lf 123154966773776)) (node (lf 1433773) (lf 7315529805) (lf 2007219) (lf 1335403)))) (node (node (node (node (lf 1597575) (lf 12080144436) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 6375989319) (lf 25502253148)) (node (node (lf 96217938911367) (lf 15772319828) (lf 96217938911367) (lf 96217938911367)) (lf 1098981675319574676) (lf 52232641470487) (lf 3375425)) (node (lf 10478164998020239933460) (lf 105015911309471) (lf 123710025097375) (lf 3539303)) (node (lf 8412526037914533249156) (lf 98530627489893313900199942) (lf 1117020816129425608) (lf 1245291))) (node (node (node (lf 13221601413) (lf 117659958689846) (lf 13221601413) (lf 13221601413)) (lf 11745419407) (lf 5436465225) (lf 141303889002688)) (node (node (lf 12013707411) (lf 16644866148) (lf 12013707411) (lf 12013707411)) (lf 12752183462) (lf 16846135515) (lf 3424585)) (node (lf 6509830175) (lf 141300197744801) (lf 141302345490593) (lf 3219847)) (node (lf 127005875364007) (lf 40136939708425) (lf 892973) (lf 126454441230366))) (node (node (node (lf 891803995215036551) (lf 15772155968) (lf 891803995215036551) (lf 891803995215036551)) (lf 4362477585) (lf 1008921229322191048) (lf 3211543)) (node (lf 117108257235077) (lf 4094124085) (lf 6510321749) (lf 3359063)) (node (lf 864779649745617040) (lf 1630403) (lf 1603340847750594628) (lf 86871082516496)) (node (lf 97318121824393) (lf 1679555) (lf 202317522370640) (lf 13423108168))) (node (node (node (lf 110511187435657) (lf 1925315) (lf 110511187435657) (lf 110511187435657)) (lf 12550840499) (lf 51132995510293) (lf 3309867)) (node (lf 3959676955) (lf 1564735) (lf 6510338139) (lf 3514795)) (node (lf 55528088969221) (lf 125907571875973) (lf 1612349146650951718) (lf 16644177936)) (node (lf 1433763) (lf 5167947789) (lf 1859763) (lf 98967321215016)))) (node (node (node (node (lf 1409359877) (lf 117659824472116) (lf 1409359877) (lf 1409359877)) (lf 15906218125) (lf 100949364644900102929432590) (lf 208914457788476)) (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 1540278906820018198) (lf 3506497)) (node (lf 52231030431771) (lf 860289795624386718) (lf 1008928926708908190) (lf 3457393)) (node (lf 30239321546759) (lf 113812943986823) (lf 893035) (lf 10940039198))) (node (node (node (lf 7231862348606289805445) (lf 12214689846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8781505959783715618958) (lf 6510223437) (lf 3227907)) (node (node (lf 1220629) (lf 2031723) (lf 1220629) (lf 1220629)) (lf 4228341787) (lf 14967070875) (lf 3162443)) (node (lf 6509830161) (lf 141300197630113) (lf 1153045214564942032) (lf 3441021)) (node (lf 8486285992611741450374) (lf 1477224663142154248) (lf 1957999) (lf 11274616867))) (node (node (node (lf 40133315338245) (lf 14227767363) (lf 40133315338245) (lf 40133315338245)) (lf 106114751766673) (lf 5839167571) (lf 3522847)) (node (lf 954846693886673028) (lf 4362575925) (lf 6241820749) (lf 3490135)) (node (lf 319523) (lf 46734412161093) (lf 128108474179749) (lf 98965710602256)) (node (lf 128104447385737) (lf 1794255) (lf 202317387923504) (lf 14362632278))) (node (node (node (lf 3020038157) (lf 117661166649416) (lf 3020038157) (lf 3020038157)) (lf 1482805) (lf 12544200348022960848916) (lf 3424565)) (node (lf 102265185853586) (lf 4362592303) (lf 6510338127) (lf 3342691)) (node (lf 88255274378863047984037892) (lf 7822338331541218279556) (lf 1044962122311188646) (lf 11275534376)) (node (lf 1925307) (lf 15906513101) (lf 16712114389) (lf 13087604776)))) (node (node (node (node (lf 2483200005) (lf 12080472116) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 14027448463) (lf 25636487230)) (node (node (lf 7674566190327676371080) (lf 125359358771296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1396149973036711974) (lf 14430126278) (lf 3227973)) (node (lf 855771900802187406) (lf 11806208975238779502624) (lf 53332689952801) (lf 3359091)) (node (lf 56628540137479) (lf 127008023109831) (lf 1958123) (lf 105563719991326))) (node (node (node (lf 4764917767) (lf 13087801408) (lf 4764917767) (lf 4764917767)) (lf 4362477615) (lf 6510223377) (lf 3350935)) (node (lf 3556941829) (lf 16845873339) (lf 53332555817045) (lf 3359055)) (node (lf 106113677910169) (lf 1153027620231053472) (lf 1153045214430625952) (lf 3359103)) (node (lf 26940786663433) (lf 1044949476249747652) (lf 909391) (lf 12214255651))) (node (node (node (lf 84122371432583) (lf 15033172035) (lf 84122371432583) (lf 84122371432583)) (lf 864788446912544912) (lf 5839151123) (lf 3227943)) (node (lf 47832447049751) (lf 4094074925) (lf 123709890928845) (lf 3490139)) (node (lf 1368227) (lf 55531042086981) (lf 9003056068993060733092) (lf 13087408144)) (node (lf 1044928033423917192) (lf 1053962173398220994) (lf 203416228479026) (lf 15302156388))) (node (node (node (lf 112159850864772) (lf 13422649416) (lf 112159850864772) (lf 112159850864772)) (lf 1387141674136125476) (lf 1098999269653364932) (lf 3359031)) (node (lf 4093911067) (lf 4228309039) (lf 6376054863) (lf 3457381)) (node (lf 125906229469349) (lf 1630279) (lf 128108608659625) (lf 1245251)) (node (lf 4094042157) (lf 15906611405) (lf 16443416757) (lf 123156577386536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ee09682f30645 0x124a45ec3850925 0xa5245fc38b09e2 0xaaa145c28b0bce) (w 0xc04310429584da 0x230e22b84949183 0x231632187370c1d 0xd6c2aa88c78dfa)) (q (w 0x1cd437d48c98b4e 0x1b3a466c7131197 0x234635588cf8e82 0x2302469c7410cfd) (w 0x1cd439948d589f2 0x183c46cc6e711af 0x134446ec52311b7 0x178c2b148df8b62))) (q (q (w 0x64c14f455d8aba 0x19b40bb81e505fe 0x18dc31986390cb2 0x187a2b1c0010c62) (w 0x22405046598b72 0x3da044c3df0106 0x1d1431040f7815a 0x238e36988e18c86)) (q (w 0x1202472c5dd0929 0x11ca240c4890bca 0x1d0439f448988ae 0x1884474c73111cf) (w 0x23b628088eb8c26 0x115c477c0df092d 0x1404471849491e3 0x1282479c45701be)))) (q (q (q (w 0x121247ac50b0726 0x1c4a47bc0d306da 0x173c30788f991ae 0x192439f862291f7) (w 0x23fe0a080ea91fb 0xc1e183830d03f1 0x159a480c13f01d5 0x34424149038a86)) (q (w 0xc7c47e868e920b 0x1b3c3a086c2863f 0x241e39a869091fb 0x24260a6813f0f55) (w 0x1d04372490b81d6 0x149c487c73f121b 0x192438f85de9223 0x192439f86208e3f))) (q (q (w 0x19da48ac68f1227 0x1b9c29246778e56 0x242e4858846922f 0x242c0a681410f3d) (w 0x1c6436a490b81d6 0x163430549198e16 0x247641d882b1237 0x1fc248fc5d90aa5)) (q (w 0x1cd4362491d923a 0x2122491c6e71243 0x24963f988510b12 0x1e0c3c585870f25) (w 0x24a62c58558924f 0x2436249890d0d9d 0xe64495c1ab0aed 0x1e343c387830eee))))) (q (q (q (q (w 0x1bbc376492d8ef6 0x149c498c697125f 0x24d648386749267 0x24b249bc92f0a49) (w 0x1e343c187770b0a 0x24e61cc849e925b 0x1b1a49dc0170505 0x19ec141493d8e56)) (q (w 0x127249fc6cb0c8a 0x1b9c29449418a1a 0x24124a1c6c50c82 0xe6c25049058bfe) (w 0x251e17a8620928b 0xc9a4a4c7410d1d 0x252e39f86490d1e 0x38a4a6c7410e61))) (q (q (w 0x234c34740e38c9e 0x253e12a81f88c9f 0xa7a4a8c2f5064d 0x3443f749538cfe) (w 0x34440949558ff6 0x1d04388495790ea 0x20b24adc70512b3 0x18224aec80b01a2)) (q (w 0x344448495f8b1a 0x191432849619046 0x19bc37186ba8ca3 0xab24b1c1e50796) (w 0x115424f49658352 0x32c138828e92cf 0x105620a861c92d3 0x19c24b5c39b0029)))) (q (q (q (w 0x127a338c1e50c7e 0x120a4b6c6090bca 0x6a4157496f88c6 0x149a4b9c30b12e3) (w 0xc9a322c6450dda 0x243c46046ed9266 0x16e431149338a4a 0x25de2f382ac92eb)) (q (w 0x25e61e283f3078d 0x19d2104c20903f1 0x21cc00a497b8e6a 0x1bbc33d48738fda) (w 0x24fc23a467b8d96 0x25f638c86c8927f 0x154c23a897f8dfe 0x260e25b85169303))) (q (q (w 0x188a4a4c9490e7d 0x261e2dc89859296 0x11da4c4c5b911f5 0x11e24c5c2850bba) (w 0x1bbc365498d9286 0x20640a6880c8d97 0x25ae1a7896a931f 0x2646443814d1085)) (q (w 0x264e449814d1089 0x26560ae815f03bd 0x1c124cbc50d0941 0x266e37c89998e82) (w 0x47a4cec5f10559 0x19bc0f2499f815a 0x1cfe4ac873e8cdf 0x268631189598baa)))))) (q (q (q (q (q (w 0x159a4d1c73f0c3d 0x150c2dc86490e0a 0x9540bc81e2934b 0x26a64a58658934f) (w 0x1e8e3cb87a30029 0x1f024d5c4d30221 0x26b60af8161055a 0x1cda327c64f0645)) (q (w 0x1cac39b46778cee 0x26c633b8612935f 0xbd419149b3850e 0x19d43208691136b) (w 0x184a4dbc2630502 0x1cdc30949b989a6 0x4dc29249bb8c86 0x26fe03780ea937b))) (q (q (w 0xa7a4e0c4eb128d 0x192433f89c385ea 0x13342d38888938b 0xa7a4e3c6130c22) (w 0x98c327c2f50c9e 0x1cca4e4c13905ae 0x272e1918907920e 0x19d633a87350cc5)) (q (w 0x2736332872b0d25 0x47c21084b70a29 0x27143474515824a 0x273e1b5855e938b) (w 0xb8c26989b104fd 0x274e279849293a3 0xa024eac6490d9e 0x15c430449d78bba)))) (q (q (q (w 0x70a4edc5f713b3 0x238434149dd82ca 0xbd427988e1853e 0x278625e847e93bf) (w 0x1d144f1c72b0da5 0x251c4f3c49313cb 0x277e27989df0bba 0x1ba44f4c72b0d5d)) (q (w 0x1d1439586828dd3 0x190c35783b68d07 0x27b6394863693d7 0x16d24f7c0010cda) (w 0x27c62ac855f0426 0x1c54332c72b0cc9 0x27d62eb81c313e7 0xf2c00089ed0d71))) (q (q (w 0x27de46d852093db 0x1ccc30949f989a2 0x236430949fb8c82 0x27c24ffc52913fb) (w 0x98c13f4a0186ea 0x281613682909407 0x254a4eac9d50d85 0x176c14f49538c92)) (q (w 0x2826131829e940f 0x1882505c16d0aa5 0x18fc31e4a0d921e 0x2dc094898c8c7b) (w 0x283e2ec854e8c7f 0x190436286fb08e2 0xec42d386ad0d8b 0x17d43c586fb86b6))))) (q (q (q (q (w 0x1e14266837f0c12 0x28464ed85710872 0xa3c187820f03f1 0x284e13682950522) (w 0x148250ac2dd0641 0x28663a48a17925e 0x1cc250dc8d509f2 0x172c30e4a1d919e)) (q (w 0x1cc43a285210c1e 0x1b4c32486430dca 0x13cc26684930d9e 0x1bbc36b4a1f88ae) (w 0x70a343c6871443 0x9cc0fc4a2382da 0x184c18e8620944b 0x1b9439887450a46))) (q (q (w 0x1b3c36986490c86 0x192626684570926 0x1e1a369c2f51411 0x28443c18399143e) (w 0x276e1bf89db0f0a 0x11ca508c2f511c1 0x1812513c4cf0186 0xc044704a298bf2)) (q (w 0x5b42aa4a2b89f2 0x28be0618478945b 0x2102486c90d0a45 0x180a518c84906b6) (w 0x169c4194a338bea 0x28de22b8492946b 0xc8a4e5c9cb0c25 0x28ee1408a39926a)))) (q (q (q (w 0x148a51ec4390a51 0x241c3084a3f93fa 0x290e16c83291483 0x1842522c6870545) (w 0x134c2914a478b5e 0x1ace37786b29493 0x290a525c5cd0c21 0x1842526c24b0b4e)) (q (w 0xbb419d4a4f85c6 0x29461cc882a8677 0x11e422b835b105e 0xd6c2384a5388e6) (w 0x295e49e873694ab 0xd543078a5988f2 0x296e2ad855f0b4a 0x2529ca531065))) (q (q (w 0x184a31bc6390c6e 0x1b1c239463985c6 0xa0439b85dd0c86 0x1562321c9b10c26) (w 0x27542394a5d8bea 0x169c43d4a5f88ae 0x13cc27c87a894c3 0x204c1ad881a94c7)) (q (w 0x20cc1ad882a94cb 0x29a61f6860e94cf 0x57c0d78a250555 0x29ae136828c944b) (w 0x2082536c2c30be5 0x191c3344a6f84da 0x29c632386888cd3 0x206a0d3c1a703f1))))))) (q (q (q (q (q (q (w 0xbbc30f4a738b4e 0x29de21c83b694eb 0x2312323c6470cf9 0x231652986c7146a) (w 0xec24f7c9ef03c9 0x1ccc21c86410d5a 0x204c5398a650c1e 0x6145354a53899a)) (q (w 0x29ee374852894f3 0xec253ec9b10501 0x19b40f24a7f8872 0x183c52b84728cdb) (w 0xf2a541c5dd1503 0xb9c0fc46b98d72 0x1bee21c86fa950b 0x1c5a543c9070c31))) (q (q (w 0x2a2637587178e32 0xd6c29486e90761 0xd6c1d846e98872 0x2a36267898c9517) (w 0x288a547c8cb0d59 0x232c3314a918496 0x2a56018828e9527 0x1ac254bc20f051d)) (q (w 0x10fc3b04a998e32 0x113c0534a9b8872 0x2a7e2678522953b 0x18c631986310001) (w 0x199a319c4cf14bd 0x115c4e946678e32 0x291652284969543 0x1a42324c4f30c91)))) (q (q (q (w 0x2a964da8aa393f6 0x1e9a553c4f31219 0x10e44094aa989f2 0x2ab61ba855e9557) (w 0x121a557c30111d9 0x1ccc307448789ca 0x2ac62d386418c82 0xaaa559c4d30c1d)) (q (w 0x5b40e24ab58bce 0x2ae6275849c956f 0x145614f82ef0a29 0x188255dc4d3147d) (w 0x13cc3fe4abd89f2 0x2b0616e8aa4957f 0x1aaa561c73b0c25 0x19c04f4ac58e82))) (q (q (w 0x2b262fb8608958f 0x1982508c2631421 0x19fe33f8acb8e82 0x289a479c30111e5) (w 0x250e22b84cf1286 0x29f2566c13d01d5 0x133453ec2e30186 0x1cc1d24acf84c6)) (q (w 0x8bc2128901036a 0x1ccc39a86810a2a 0x1341a7815f0322 0xb8c4e34515827e) (w 0x28ac42187a70a2a 0x146c1bf819113be 0x17dc44282630bea 0x28aa28ac9db159e))))) (q (q (q (q (w 0x1ab453b49df84c6 0x1ccc480873500a2 0xb8c4e489c71086 0x64443a89df0f4e) (w 0x27262fb85f506fe 0x8bc049806d0369 0x1d0c31082ef023e 0x5439980ad0e6a)) (q (w 0x39c1718025138e 0x17dc2fa813f1202 0x2b3e0af834f009a 0xb8c0618a59138d) (w 0x13342fb85f51462 0x6445678a11138f 0x27242f2849d09d6 0x98c0c88a2a9423))) (q (q (w 0x1eb437d87a494b3 0xdfc2fa84cd14b2 0xe641cf89c91422 0x294228ac9db0a2a) (w 0x2a84290882f0872 0x1ccc39a86d10dce 0xdfc27c8a350c1e 0x2dc07346fb899a)) (q (w 0x2094462813f0e67 0x17dc41684cd0bea 0x299c3638a2e918b 0x20bc39b83990e56) (w 0x231416c86490c26 0x20b426686fb0f3a 0x17d44ed837f0a2a 0x4e44e545158bee)))) (q (q (q (w 0x1bee17782d909a6 0x30c1cc86331089 0xdfc37d8843138e 0x18ce55a830b0bee) (w 0x148a37dca3904fd 0x4bc51f48c5825e 0x271e27c84d305c6 0xa124e4c5a70c1d)) (q (w 0x30c2d389b11506 0x5b426687ad05c6 0x271c3d387990f5a 0x17dc28a81ab0c66) (w 0x127228ac9d90bea 0x223c44d863388c6 0x16bc170861093b3 0x2846117809293b7))) (q (q (w 0xc92517c07301d9 0x9241944a35849e 0xa9434384969473 0x29662fc86088d0f) (w 0x4cc506ca0d0a45 0x294a541c4f905f2 0x29641bf86090bea 0x2b3e564881494a7)) (q (w 0x15c41cc8a5914a6 0x287c40a4a538a2a 0x294c28a837f102e 0x2a1228ac5711592) (w 0x83c1754a5385d2 0x15c452c8514841f 0x2a1609b8a3e8a2b 0x169c568c4d313ed)))))) (q (q (q (q (q (w 0x2b56279843915a7 0x2b5e30e873f0ba1 0x71a56cca5708e1 0x118c24249f393e6) (w 0x29f626c8a7c95b7 0x188256ec7410df1 0x190a56fc50105f2 0x1542570c2e309b2)) (q (w 0x2b961418ae38bb6 0x1a6c395867d0dfa 0xa0a33ec73d0e6e 0x15442aa85db08de) (w 0x1cc433986f90c1e 0x184a237c5a702da 0x13642448ae794ae 0xb8c575c0c315d3))) (q (q (w 0x2bbe117809495db 0x205a4d1c9a30ba1 0x17642b34af18936 0x94c5294af3892e) (w 0x122257ac33f067a 0x2b9c2394af789b2 0x187257dc4d915f3 0x13642394afd8b72)) (q (w 0x3bc078896295ff 0x3c64ac861c81df 0x181a580c72b0e89 0x2c163138b038bee) (w 0x2c1e0f381eb0629 0x2c262bd85470aed 0x17e4585c6270c0d 0x26be4d786fc961b)))) (q (q (q (w 0x2c462aa8b0f8c22 0x2a561368a9514d5 0x11ca589c46b093d 0x15ba58ac8c311fa) (w 0x25343824b178b72 0x150c2d385690c22 0x15bc48c8496929b 0x9bc0c6828c9633)) (q (w 0x1341564b1b83d6 0x2c7e0b2828a963b 0xed2590c4230b91 0x17144b14b23951e) (w 0x13643094b258b86 0x2ca62ec856c964f 0x15d2468c8d10769 0x16043044b2b8a8e))) (q (q (w 0x1c563958714965b 0x6da597c7090ba2 0x26741558b31845a 0x13ec4b14b338be2) (w 0xf9c2d782fb05fe 0x174430f861d0816 0x1cac38887450baa 0x15bc38287090e82)) (q (w 0x15a259ac5b90332 0x3aa597c5a7165e 0x2c745984b37808a 0x2cc624f82ad0556) (w 0x125a59cc5b91299 0x115c1c2848911fa 0x150c2dc8b2e91fb 0x3b40138290965f))))) (q (q (q (q (w 0x14044604b3b819a 0x1cac3a28624967b 0x266c2a846258e12 0x2d0646685d0967f) (w 0x176c377870d0ad9 0x16e42b346d78dae 0xb8c26c898a9687 0x16e42e8498b8186)) (q (w 0x125c36b8686968b 0x176c34482a48d0f 0x18943a585690d36 0xc0406f8501167a) (w 0x1b5e31285688d13 0x11dc5a3ca570c2d 0x1bf639586fc9693 0x1c225a5c97f0a9d))) (q (q (w 0x13ac29e4b019602 0x2d3e36a8492969b 0x14f2385c7190e15 0x26b45984b518a1a) (w 0x2b2e56587049663 0x15e25a9c5a70c21 0xbbc3104b5586fe 0xd6c2d38b1096af)) (q (w 0x2d664d786169623 0x19e44c54b5b8aaa 0x19ec23b4b5d8d92 0x127c2b882ac96bf) (w 0x1bfe38c86fe96c3 0x1c66075802501cd 0x15ec5b1c5f50c11 0xa3c15d820e96cb)))) (q (q (q (w 0x1c54357420f8522 0x10f41dc85d70d5f 0x89419f471580b6 0xba4529830716cf) (w 0xd0412b830696d3 0x22c11b4b6b867a 0x294c5b4830704a6 0xaa2045cb6b05d2)) (q (w 0xc140fc4b69835e 0x2dbe1aa83c096db 0x2dc601280270515 0x222a5b9c0b7163d) (w 0x115c44b4b758b72 0x16e42b44b779116 0x154c56e86ce96f3 0x150c1c2835b092e))) (q (q (w 0x82611382088d9f 0x15da56ec0b715fd 0x3442424b7b808e 0x2dfe2dc80f096fb) (w 0x2e0630788f90bad 0x2e0e2388a570c1d 0x2e162f185ef0519 0x10f41dc4b878ab6)) (q (w 0x178c2f782909713 0x17fc2318b7c9717 0x18f631e8000971b 0x43c088807701dd) (w 0x136455740778256 0x2e3e21e8b8081df 0x1ac6358897d08e1 0xcf24bec05b0771)))))))) (q (q (q (q (q (q (q (w 0x2e4e1648b9185de 0x1a225cac1b30559 0xe1434346898b72 0x2e661c2856e972f) (w 0x2925cdc8f30f69 0xaec18a4b9d810e 0x2e8617c88ec973f 0x2e8e2fe81890521)) (q (w 0xab25d2c2310551 0x2e9e1368295045a 0xeda18fc5b9063d 0x10f42dc85d50d5e) (w 0x2ea62a185688d5f 0x2e7e14a8ba7173d 0xa425d5c39d078d 0x288424c4a97952e))) (q (q (w 0x92c18f4bad8e92 0x140417c831e975f 0x2ec617782ae863f 0xb2458f4bb38322) (w 0xb7426c8ba0963f 0x2ede2d38a40976b 0x1a625dcc53301d9 0x1d2c19286998d36)) (q (w 0x2ef617c83249777 0xc44157822f0249 0x2f0621e85d6977f 0x2f0e1c285430ad9) (w 0xa3c5d38a13173d 0x13644dd4bc584da 0x1b1e56e86c705ba 0x2c624ddc24d0e99)))) (q (q (q (w 0x63258cc5b9070a 0x2f1e148848506d6 0xed25e4c24d0ec5 0x2f0c1ad8705158a) (w 0x2c00180d68e0b 0x1c26395870881af 0x26b23a6c43d0e99 0x30c57f4ac5852e)) (q (w 0x79c0f882ec9797 0x2c5622b8b14979b 0x3c25e7c0290909 0xaba5e8c24d087a) (w 0x9343ad4bd38616 0xbe45dd8ade97ab 0x195e34d865697af 0x252a5ecc699064d))) (q (q (w 0x20d24a5cadf05f2 0x18825edc7af01be 0x8440c64bdd8a02 0x1245774bdf805a) (w 0x28460248a1095df 0x18325efc15d17bd 0x167c2e345a38b46 0xea61a783a88b8f)) (q (w 0x15221d3c34f074d 0xd3c1d2454986a6 0xdf61a6837c874b 0xde21bbc34d06ed) (w 0xd341bd4379869a 0x6d60af81b486f7 0x6da0dcc15f0371 0x167c2e441b782be))))) (q (q (q (q (w 0x16d62ce85b48b93 0x62a0c6c15d0319 0x5740c7418b82ba 0x18362fc8a6a831f) (w 0x822502c5f91409 0x167c590420982ba 0x6860ab81a09643 0xe3a1b2c34506c9)) (q (w 0xd1c1c8438f868e 0x5d60aa81748723 0x15121b1c34506c5 0x5540bb45458b36) (w 0x273e2fd89ce82ef 0x2df2556c5fb1559 0x30c5704b7d8bfe 0x2c6e0fa8b1a95c3))) (q (q (w 0x10525b5c14316d5 0x17ec500441589fe 0x1c5612687149403 0x22a592c5991649) (w 0x2e9c509408b8286 0x2cc614b8b309427 0x158a044c00f0111 0x18ec000456382aa)) (q (w 0x631a80008c77 0xae20f2c66b03c9 0x1a3415c46358d16 0x19ae35b83ca8573) (w 0xf2a345c6bb0795 0x1afc20b43cb8d7a 0x1a3636d84a8882f 0x12a235bc6df0951)))) (q (q (q (w 0x1bcc2a244a98dba 0x1af637b85448d77 0x177a2a2c6f50a89 0x1c8c2ef46bf8e42) (w 0x1b7639385de8db7 0x18d22efc7250bbd 0x1d0420b46358e82 0xae639a82b8882f)) (q (w 0x1afa346c7350d19 0x1cac36d46bf8e6a 0x195637786548db7 0x194a35bc6ef0d6d) (w 0x1cb433546538d36 0x639780008cd7 0x196a0f2c72f03c9 0x1ca432f465b8e52))) (q (q (w 0x1a6e394869e8cbf 0x1aea34fc7290d49 0x1b8c32646a58e52 0x1a8637186a08c9b) (w 0x18ea353c6e30d4d 0x1b8c345463b8dc6 0x1aee43780148d17 0x521eac3d50029)) (q (w 0xd3400a435186a2 0x1b7e3e38014869b 0x52371c86d0029 0xd3c00a43438686) (w 0xd4e1a98014869f 0x521e7c3cf0029 0x1fdc00a43db87b6 0x1bce43280148ddf)))))) (q (q (q (q (q (w 0x5237ac8550029 0x20fc00a46f790b2 0x1c8e42e80148e43 0x52392c8290029) (w 0x1e0400a472790d2 0x1cae43080148e53 0x52396c8110029 0x4c1ef40158ebe)) (q (w 0x1cbe3e583de8027 0xf7a004c00907bd 0x1fa4397400f801e 0x1aee3f486ba87bf) (w 0x1b7a2a4c1630a91 0x1f9c37146df82a6 0xd0e3e483428dc7 0x2a521a9c16306a5))) (q (q (w 0x56c35e472f8bf2 0x15160ad85448d7b 0x1bba352c15b0d49 0x1f7c37946ef8f72) (w 0x1bd63e786f48de7 0x1c8237bc7d30ded 0x1f5c39147218f8a 0x1c963e087248e47)) (q (w 0x1ca2393c7e30e4d 0x1f6c39547298eea 0x1cb63de872c8e57 0xaba00ac7530029) (w 0xc0444735944a 0x1d060b68ae48113 0x1d4e133826513dd 0x1d7e143828102d6)))) (q (q (q (w 0xa4454b80270319 0x3c00988728f03 0xca23e0c8b90012 0x1f1616b84d91546) (w 0x191c37e8ae304fd 0x169c308873d0e6e 0x29c415047c782da 0xc0459e87cb8e96)) (q (w 0xaa23fbc0df04c6 0x89c12f4811841e 0x2d4c083860e84bf 0x1d0c32b88d70232) (w 0x14041808b3d0e96 0x33c37741078b4e 0x169c5e048298192 0xe1440e483f849e))) (q (q (w 0x16e440e48559026 0x1e94179882a90b3 0x21860d5857490bb 0xcf4129825716d9) (w 0xc414648658682 0x21b658d826f10d3 0x27b234ec69d06c5 0xee2437c45b08b2)) (q (w 0x5942a949ed94f6 0x11c405b85d90516 0x289649088cb08f2 0x2a560ca819b13dd) (w 0x21b6137886d051d 0x94e12b825303f1 0x150c2dc81990ad1 0x2b8e277862084af))))) (q (q (q (q (w 0x2ea22d4c5a90b9d 0x186c2934ae58332 0x92c19445278baa 0x165c2cc85d09637) (w 0x55c0aa81c296db 0x1bc438e852697c3 0x2b8c48785228a4f 0xa82571c4bf09de)) (q (w 0xc2c1554be384d6 0x11d25f3c26d17cb 0x13bc2914be9816e 0x16e45d44beb8986) (w 0x2fbe0cc856c97db 0xf025f8c2f51079 0x34c2414bf3872e 0x144c28887c097eb))) (q (q (w 0x2fe62a18b4297ef 0x2400780130e41 0x2ff60cb82a297f7 0x5540ad85510fb9) (w 0x30062d3854e97ff 0x300e1a2834b10c6 0x2222602c5970c21 0x13343204c0796a6)) (q (w 0x144c2504c098b4e 0x303616986129817 0x187a47bc5ff11ed 0x11c2607c21d043e) (w 0x1552608c349068a 0x9b41474c138042 0x305e2ed856c982b 0x183a60cc21d053d)))) (q (q (q (w 0x7fc30c4c1b8b2e 0x307e1668612983b 0x2ea2610c03f0ad9 0x308210dc21f0436) (w 0x150c2a7421f807a 0x304e0b78c129843 0x15ca611c5990c39 0x7fc3084c258732)) (q (w 0xbc41914c278b66 0x30ae01a834c9853 0x1bca616c01f0389 0x30be0048013001e) (w 0x24e260ec2031839 0x5746154c3188c6 0x2fee4278bfa9857 0x30ce2cb859b0a9d))) (q (q (w 0x30d624283fb09c9 0x27ba61bc013069d 0xb346144c3985b6 0x2400787229853) (w 0x71a61dc89b0026 0x184a4e6c327139a 0xb7451f4c3d8592 0x32c54b8bc6987f)) (q (w 0x2f1e47b85ff04e2 0xc8a620c39b093d 0x24541914c438d32 0x183c4d7854e988b) (w 0x15b2623c5b107c6 0x6642a18ae50822 0x312e17f866e9893 0x21b2626c37f0941))))))) (q (q (q (q (q (q (w 0xde215fc5a3057e 0x21b6241848507f6 0x1392627c0050196 0x1cbc0c64c5187ae) (w 0x2c1c629c5f914d6 0x1c3a5cfc295173e 0xb744e54c5594e2 0xc8a62cc4d318af)) (q (w 0x13bc3454a419482 0x13bc35c4c5b89ee 0x254c3304c5d89ee 0x317e1bf849e92a7) (w 0x294a630c419089d 0x2dac0458af5046a 0x574146408b8286 0xb244fd4b6b82c2))) (q (q (w 0x169c3624c63944a 0x22c3b146c5899a 0x31963e9888f0f4e 0x30de1c9839b186d) (w 0x319e34788d30541 0xca2634ca890a49 0x31ae16d85af150e 0xf12636c3990941)) (q (w 0x6d2637c97906fa 0x31c62bb85730462 0xefa2a4c5a10a91 0xefa639c3c70052) (w 0x6644e643bf86fa 0x13e44c249cd85ea 0x26b45994c7585f2 0x248c2394c77852e)))) (q (q (q (w 0x21a41474c798a46 0x2ea40de85d090d3 0xd4263dc7170aa2 0x243c30e4c7d88d6) (w 0x32062dc8c7f8a46 0x1a4a641c2f91309 0x10742e44c858e12 0x322626688c8990f)) (q (w 0xd661ac85b10a9d 0xe3a2d8cc1110ad 0x10242b3438f8082 0xec4429440d881a) (w 0x1f02645c347068a 0x68c1544c8d87e6 0x324616c8610991f 0x138a649c2c30b45))) (q (q (w 0x14f2271c4e907a2 0x24a274c50f0886 0x142409181210466 0x1afc3a1409387ae) (w 0x2b5e2dc8ad68467 0x41a64ac8d716a5 0x1004041410781be 0x27c052820d0056)) (q (w 0x325e2fb8484841b 0x3b24d1c5a71345 0x1bba64cc06b019a 0x283c23b4c9b808a) (w 0x327639b893d0dfa 0x17645a44c9f8c32 0x2d665ac854e9693 0x16e42b78bb30c3d))))) (q (q (q (q (w 0xe143574bb3870a 0x328615e80fc8d5f 0x142c651c047074d 0x2dea652c49d093e) (w 0x233c24a4b7b808a 0x23642924ca78dca 0xab402280e89953 0x32b616c8b529957)) (q (w 0xb645acc5a716b1 0x329e6538522995f 0x20c1138c610141 0x2c1c0a8831507a2) (w 0x9cc157811d0a2e 0x2c741d0804d0096 0x118c24f849d1882 0x28605b82848107))) (q (q (w 0x23aa630c9fb0e85 0x32ce2698cb185c6 0x2ef265ac06701d9 0x267424f4bbd849e) (w 0x1c6464d80ea996f 0x32e603183509937 0xe9a65dc58716c5 0x127c24e8cbd8842)) (q (w 0x2b32660c46b197f 0xe0c2b34cc380be 0x2a242944cc58b76 0x17c0754a898baa) (w 0x332621f8988998f 0x332e01a85570319 0x39a666cabf147d 0xcd41454ccf866a)))) (q (q (q (w 0x3346014803501da 0x632669c37f0ae5 0x335e1488cd5952e 0x22f266cc5ff051d) (w 0x4e44a14b299652 0x15cc28a85749287 0x337618882aa99b7 0x29762bd854714b9)) (q (w 0x127a5d2c2351749 0x6441574cdf88c6 0x15ec2a38cda99c3 0x33962bd860499c7) (w 0x105a673c5bf0c39 0x239c2df8381082a 0x105e2a18c00882b 0x2bf439fc73f0b9d))) (q (q (w 0x118c23f4c018b72 0x150c1ad898099d3 0x49e07e812699d7 0x2bca676c36b08fd) (w 0x32c2579c8cf1332 0x2c0430f4cb189b2 0x2d2e5a5847499df 0x11e258cc4571631)) (q (w 0x150c2a84cf186b6 0xb6c60e832899e7 0x33d61318280983b 0x14ea67bc2d90f8d) (w 0xcc2414cf98c4e 0x33f62fb8cfb88fe 0x33fe342870b0ad9 0x33e262bc2f318ad)))))) (q (q (q (q (q (w 0x4b462b4d01829a 0x24842384c5789b2 0x12dc25c849c9a07 0x16342c183a69a0b) (w 0x34262668c109a0f 0xa2c14782711855 0x2fc667c8bf09857 0x342e28088e30931)) (q (w 0x29fa686c0ad0685 0x2a6453fc345068e 0x27564ea8d089a1f 0x17dc2418cfd1a19) (w 0x187a688c4b10972 0x1d0c39883211496 0xb6435f871f0d22 0xbd41a5834904c6))) (q (q (w 0x344e2db8ce29497 0x37c56f85011759 0x184a5d6c349068e 0xd2426c82dd15b2) (w 0x344442b4ad9868a 0x13646084ad995b2 0x1b444908d089823 0x34044ea885e9a2b)) (q (w 0x20f468888570efe 0xd1c682885b15b2 0x275625884b70692 0x343256cc67b0501) (w 0x3341a14d05819e 0x13d40978ca69a1b 0x133c2d84d1181be 0x4e44da4d179242)))) (q (q (q (w 0x27564ea8870936b 0x23be1a4834711dd 0x346616e84d91395 0x5fc1454d1b8252) (w 0x347e0a080f89a3b 0x37c1a483471a15 0x347c059849c9a17 0x4c00483429a43)) (q (w 0x2d7e5af82809a47 0x14f420fc41f0249 0x349e06182809a4b 0x3e2694c13f01cd) (w 0x10ec4f64d2b827e 0xd2c1a28a0a93db 0x34be109818a9a5b 0x11d2698c07301d1))) (q (q (w 0x34ce1a283490186 0x34d61a5834717dd 0x1212686c0ad1a19 0x31cc1df4d3786d6) (w 0x34e62c08866877f 0x161c42984391915 0x2a6437f8d2d10c6 0xd141a484710d92)) (q (w 0x46632a81189a77 0xa0c32ac6470e05 0x1274210849e9a7b 0x35060a680e69a7f) (w 0x4f46a1c06d01c9 0xd240618b5e9a8b 0xfec2424b5f868a 0x30d42414d478906))))) (q (q (q (q (w 0x1d7409b89ec986b 0x144035806710a6 0x2cc1a8834501d2 0x134c3bf8d05186a) (w 0x27b62fb885f0f92 0x1fd2682c73d0c25 0x27b26a4c8671a6a 0x1c7a4f6c87113aa)) (q (w 0x319c1914d4b84c6 0x17e416488689a9b 0xd0c056828e9a9f 0xb2440785f91a9e) (w 0x1c7c309826104c6 0x1cec361834b0692 0x217c68484cd0d96 0x17e41474d4f90ae))) (q (q (w 0x21c46a788269aa3 0x1a3c45d49ed93da 0x20f413182e30e3e 0x2b46a88d41101e) (w 0x3ec07c82c5057a 0xaf61a583490f42 0x350405687190685 0x28843a48947107a)) (q (w 0x14340a0885b0926 0xd241a384eb057a 0x14f41fa84e6858b 0x50467c86271606) (w 0x11ac38c835089cf 0x278c249885b1282 0x139c41e89470e8a 0x1f241a382bd0282)))) (q (q (q (w 0x39a15ec2c50692 0x33e668684e78282 0x216c6908d0d01cd 0x203c67c87a10a02) (w 0x1b0a67cc2c51496 0x17e42d8880f1a96 0x34045818607097a 0xaf467c883d0c4e)) (q (w 0xaf61a58349058a 0x251a162c6270c15 0xd2c1a484eb0466 0x2c042b3423384c6) (w 0xd1c2dc865919f3 0x2d946014d0d8696 0x203a690cd0d10ce 0x2d9452c8863195a))) (q (q (w 0x203c6a586f89a9f 0xd242fc85f51806 0x33e457e4d4b8696 0x33e61a583470b72) (w 0x21c44ea82bd104d 0x98c35f42bd93da 0x10ac25e853893ab 0xc9c2eb860f0252)) (q (w 0x1bfc34c87130e72 0x169c60187031196 0xaf43bf49ed90c6 0xd2413185de857b) (w 0x137c2404d538696 0x300c4cd8d349aab 0x5b469e4d578fea 0x343c3644d3d9a5a))))))))) (q (q (q (q (q (q (q (q (w 0x269437c4d599a12 0x3aa6aecc031ab7 0x214c6ac885f1a3e 0x1284234839b008e) (w 0x357e42b800b093a 0x12dc005850d01f1 0x355e2c68d569ac3 0x358442f8d5910a6)) (q (w 0x1e826b1cd5f10ae 0x217c473850d1182 0x214c6018d590df2 0x215c6b188670b02) (w 0x217a6b1cd5f09d6 0x161c4298d611ab2 0x356642b8d5f1ac6 0x13ac1d18cf910cd))) (q (q (w 0x3564231849d093e 0x356615e88270efe 0x354a1d0c3a10941 0x292c41e4d538d96) (w 0x12742f286089abf 0x2964119880e9ac3 0x11c24f4d639ac2 0x34ac30480eb0bca)) (q (w 0x358c41e877f0016 0x159a6b1cd61096e 0xbd468646258c4a 0xaf46b188269acb) (w 0x11a40074d599ab2 0x25e424f84a10836 0x173a6b1c045078e 0x2d3a466c54f119a)))) (q (q (q (w 0x2d3e2c088531a1e 0x28da687c349068e 0xd1c2fb88571a2a 0x343e2798d0f0c12) (w 0x92c47389c113d9 0x160c69087f50df2 0x203c2fc860916ca 0x189c41e82f51496)) (q (w 0x181a4e0cd0f10be 0x209c4e08d0f9a96 0x282a4e0cd5910b6 0x1fd44318a7f151e) (w 0xd2c1a285830af6 0xec45478c029a2b 0x20f26a5c345068e 0x2d0a6b2c6271aca))) (q (q (w 0x23fa5a1c34b068e 0x1e843fa8d6780c2 0x26644788d350efe 0x11b42d886c3119e) (w 0x4922d8c85f068e 0xb043bf800b1a3e 0x3e407e850f0122 0x16c442b84df001e)) (q (w 0x2c43584bd0962 0x13ac67c40f990be 0x16c63bf81410a76 0x14fc25b841b0a31) (w 0x2eb441e45198a76 0x14643bf87a1029a 0x217c6b280f90b62 0x35644e0885b10ce))))) (q (q (q (q (w 0x355a07cc827057a 0x13cc4a342bd8b0e 0x16c62798afc8a33 0xd241a389d313ca) (w 0x270443380f911e3 0x78207ccd5910b6 0x17ec69b49c180c2 0x347e183833899f3)) (q (w 0x148269bc2e30501 0xe741e24d578856 0x17ae2f5849c9ab3 0x34da6b4c2dd19e9) (w 0x3e44384d6b84c6 0x35b61b5848081f3 0x11ac05a4d6f81a2 0x1e826b8c0c704e2))) (q (q (w 0x23bc3bf8d738282 0x348e0078d229aeb 0x35de0ee822d067d 0x33e2691c86b1a45) (w 0x142c6914d7988ce 0x14246914d7b8a0e 0xb8c5af4d7d8a1e 0x35fe03983c696bf)) (q (w 0x34826c0c06b0781 0xc943488d219196 0x1d7417a824f05ba 0x3404094814b107a) (w 0x1bf46014d838a72 0xb745b286130e6e 0x189c6b2883d10ce 0x360c25e85f90c0e)))) (q (q (q (w 0x361e1318b5e9b0b 0x137c42b8d85101e 0x181a6c1cd83097a 0x361c4078d858bf2) (w 0x12f426f852b10ae 0x34843a14d879b06 0x20f417a84eb128e 0x36266c18d850c4e)) (q (w 0x20f26afc6271abd 0x357c29f814d0466 0x360c6c38d89101e 0x160468688668467) (w 0x291e16d8a469b07 0x21c441382330efd 0x361e30388708467 0x218c4cc834717f1))) (q (q (w 0x1fd40618d3c9b13 0x98c6c488670b06 0x17d4407885710c6 0x209c6c385f90bee) (w 0x12f45af4d3d90e2 0x21c469e860a96bf 0x361e2fa8c029a7b 0x3626127843d0ba9)) (q (w 0x52c0a6875d107a 0x21c46c386069b17 0x1e8269ecd3d0df2 0x35ec42d8bad1afa) (w 0x35f610a85b4975b 0x160c3fa824b13d9 0x361e4338a590af6 0x203c17a8bad1a1a)))))) (q (q (q (q (q (w 0x34f43138d5f107a 0x8ce43888270466 0x11425d6c4690939 0x23bc3d08121010e) (w 0x209c07c88cf1aea 0x11443558c8a88a3 0x8cc5d6885b0856 0x3241a1445187ae)) (q (w 0x119467d848311df 0x14c43034d7589ba 0x35946c3880e9b1b 0xbd468d853b1abe) (w 0x21c4680883d104e 0x11446ba88571b1a 0x114611988710efe 0x2fc44078d8314b1))) (q (q (w 0x34e268dc5351abe 0x14c468d42bd857a 0x209c22882bd0c06 0x219a228c23310e2) (w 0x71c69a81910af2 0x1ad435586691332 0x1d74126805b0766 0x111c20e841910a6)) (q (w 0xd1c2288d230886 0x8cc2158827068a 0x219c5848c0288a3 0x26640e38d350322) (w 0x1ab435586691196 0x93402d83b30d6a 0x111c20c88530eba 0xd141a38d230886)))) (q (q (q (w 0x363425d4d1b8856 0x3e422885e90bda 0x209c43882331a36 0x215c1318b5e88a3) (w 0x17e42fb84bb101e 0x346c22885e10bca 0x8cc43880f9104e 0x1e841808d0a88a3)) (q (w 0x106c42d8d230a12 0x8cc41384511af6 0x17a62968d0e88a3 0x12ec2d384bd1311) (w 0x17842f2886710c6 0x182c30385830b12 0x8cc2f4842b01f2 0x11443fa882710e2))) (q (q (w 0x12ee2c1860881f3 0x203c68685f910ce 0x14c429a8d5f17e2 0x209c2f480f90bc3) (w 0x11443fa823310e2 0x17a62fa8d4a81f3 0x348c20d85e11a1d 0x8cc438882701f2)) (q (w 0x322a07cc4510fea 0x11462b3870d0d66 0x35944338a5d13d9 0x14b441e8bf1049e) (w 0x1d7469e86270a6a 0xfd41f983f70896 0x21c4413823301f2 0x8ce12585d481f3))))) (q (q (q (q (w 0x35222f0c2d904fd 0x266460185890af6 0x322c35686ab1196 0x1c342f486088e1b) (w 0x203a2f4c82710a6 0x215c2fc8d091aa6 0x217c4138ac90c12 0x17a415ec2bd01f2)) (q (w 0xaf442945e9904e 0x3e442f85e90872 0x11ac49c40f9904e 0x31c46b18576857b) (w 0x11422f4c5810732 0x11461a583470b72 0x23ba386c9110c45 0x4e41914827819e))) (q (q (w 0x18c20d83c091df 0x1a41a149ed8942 0x3e44384b5f80c2 0x2fc6068896e81f3) (w 0xab2685c36b19d1 0x6ac6524d0d84ea 0x2d7c13a846b055a 0x34bc2ac4b5f81f2)) (q (w 0x32962f285ed0abe 0x3aa687c0c91af1 0x2d8c4384d1b80c6 0x17c46558b329a47) (w 0x34be07c87c9192e 0x1a6441e824b0649 0x1c3c094832f05c6 0x114177856d01d6)))) (q (q (q (w 0x17c44ce82ab0322 0x34d607c834b068e 0x217c21c8a7b1915 0x12f442981290a66) (w 0xecc3598ac294f7 0x14402f875d087a 0xd141a38a7b01d6 0x20a1d9c4bd10a6)) (q (w 0x14ac07582af065e 0x337c3198047009a 0x11fc17183b28107 0x3441a1880f1a6a) (w 0x181c69780c9019e 0x2eca1d9c8670fea 0x3e4361899911ce 0x261a3aec8531822))) (q (q (w 0xbbc197883d0496 0x13407582af0252 0x13ac21083a7008e 0x219c3fa849f093a) (w 0x16e4312498781f2 0xaac25082ef09d6 0x261c59985f1163a 0xecc42b875d10b6)) (q (w 0x2d94303858710ce 0x1f241a385f50b12 0x21c469180f90696 0x18965ab82ae8767) (w 0x25fe601897f1a11 0x13cc4788b4f10cd 0xd1c4bf88571592 0x23c643883b30692))))))) (q (q (q (q (q (q (w 0x215a53dc4ab0a2d 0x133c69d4b4f9a2e 0x10840268d070fea 0x203c304849d093e) (w 0xaac14a85e70be2 0x145a5abc0f9055e 0xe6c1e0811d0836 0x11a40318d1b128a)) (q (w 0x16044af8b31036e 0x2ece304822d054e 0x1cc3738d570791 0xe9c0db89210b1a) (w 0x2c7428a8d09099a 0x127424f84eb0842 0x8b407c82a70bca 0x23c442d887116ae))) (q (q (w 0x29fc5a786ac9823 0x146c6088bb310a6 0x21c442b8b5701f2 0x114253fc8f110b6) (w 0x345443384518872 0x356c6964b4f90a6 0x16044af88670fea 0x9b4304880f169e)) (q (w 0xd1c53f82ad0bce 0x21c41d9886301f2 0x33c041882694ff 0x2c0c231848508fe) (w 0x216c43880f90bee 0x2d4a041ca7f11e2 0x300c37f873905ba 0x218c3038627107a)))) (q (q (q (w 0x20e041885f0766 0x300c38086cb1a65 0x215c2fc880f0766 0xaaa041c0830bee) (w 0x20c43843b38be2 0x23c60d582ac8107 0x29fe06885ff0521 0x3a25a7c5e51271)) (q (w 0x1d25abc0290066 0x39c1dd814b16be 0x2d5c1a18b1301d2 0x11c65b43bb8106) (w 0xf4428b4b5f808a 0x216c56f87a09767 0x1aac1dd814111ce 0x14425883b5186a))) (q (q (w 0x3a40738483016a 0xd0c413827508ce 0x17ec07c8345068e 0x20c1b5885306ea) (w 0x92c1778bd8816b 0xed43fa82af0d6a 0x14403080450252 0xd141a380e901ce)) (q (w 0xbbc69043bb81f2 0xed415786ad10e2 0xd141a38051008a 0x35cc42f46b581f2) (w 0x233c47389d315be 0x217a4e9c349068e 0x322c26985cb1b16 0x1aac38886130c22))))) (q (q (q (q (w 0x1ad407589d30e62 0x4a455d46b590a6 0x13ac6bd80eb10be 0x1ad442d849d16be) (w 0x2d41dd847d05ba 0xdac429837101f2 0x114442f40b58106 0x2d9458188670c4e)) (q (w 0x21c4041836b10a6 0x351a05ac0b5107a 0xde41a1882708ce 0x15b443385810366) (w 0x3e41a583470322 0x1c7a1ddc5f70106 0x26641dd82ad04c2 0x21c45648c030df2))) (q (q (w 0x3e41a5834916ae 0xab205ac0b50106 0xa021ddc92b0bde 0x1d74433445184c2) (w 0x20c5ab837b16ca 0x145a23ec0b510ae 0x1284075811d0a5e 0x2ccc1558b1d008a)) (q (w 0x16244c385f1133a 0x17d45b28b630c0e 0xddc1bd83cd07a2 0x1f2423e885b16ae) (w 0x20e07c80b50106 0x32ec1a38d5d10c5 0x353c41e437b8106 0x217c37f82c50e72)))) (q (q (q (w 0x219c2c0897f1806 0x215c0418cbb06f6 0x17f41484083816a 0x31c14840b584da) (w 0x3aa1bdc5fd02fe 0x4a4075447d80e6 0x20e04188708d6b 0x2d2108c2110315)) (q (w 0x20c3bf40b582fe 0x31c06686f68107 0x12741d18c7c8ebb 0x8ac2e4477f8942) (w 0x5fc137828c8457 0x218e128894e904f 0x219e1f884a70795 0x24ae17d82ff12c5))) (q (q (w 0x62a4a7c4cd11b9 0x133463f497f806a 0x2f4062863c930f 0x2aee26689fa93a7) (w 0x2400780130e51 0xb0407e4bd98f22 0x110c224800e8583 0x7c31e88669807)) (q (w 0x9fc30982810c22 0x284650882ae9823 0x342a3a9c7530501 0xb040904c7d8bf6) (w 0x26e617189b88583 0x5da645c2e10c25 0x18ec32d80e117fa 0x2f82684c66f0cda)))))) (q (q (q (q (q (w 0xe14125856d1596 0x56c0ab857b0fc2 0x5540ac85e09597 0xa5451587be8bc3) (w 0x39c09f832f0f2a 0x189c3ec89d10f76 0x342e0aa815902ae 0x1f940a985f91789)) (q (w 0x34544e887ba9a2b 0x1afa68ac15502b2 0x13cc3ea849d08aa 0xbd434088e109d6) (w 0x55c68a87bf1386 0x34563e1815b02b2 0xbbc3df82950f75 0xca419389c305ae))) (q (q (w 0x5640ab869914e2 0x1d4403687b69a2f 0x3452690c24f0496 0x1f8268ac0b71a16) (w 0x2d4c32c87dd16ca 0x345c17c873d0e96 0x4a40a0879505ba 0x1f6407480e71a42)) (q (w 0x2dc68587c31a2a 0x345e3a586589a2b 0x2b7a690c58314b1 0x115c3674d2391ce) (w 0x34b62698c3e8d9f 0x1f82697c0cd1745 0xc246474d338b72 0x1bfc39c8ab2991f)))) (q (q (q (w 0x15b269ac5a717fe 0x34e60ad8157070a 0x1f7469dc5a70aa1 0x34f669c87e10af6) (w 0xaaa6a4c8cb1332 0x1d1c30f8d4b85de 0x55c2dc85690e16 0x2a4c5ff4d4f82b6)) (q (w 0x1f7412585a717c2 0x160c2bd87b71527 0x1d1c53a82949aa7 0x1f842dc85690e16) (w 0x296458687c31aa6 0x353a53ac15b02ae 0x1f726a7c7e104da 0x29642bd8d359a6a))) (q (q (w 0x29d653a87d91a9e 0x1f742d388c717fd 0x2cc26a7c4cd118f 0x2de43f04d5796c2) (w 0x35761268be09ab7 0x1b7e06380cd0dbd 0x2caa6afc4570d7d 0x4bc5064b2b835e)) (q (w 0x359626784f91ac7 0x184253aca750fd5 0x2d7c0754d7385ba 0x2f861258be09aeb) (w 0x35e60ac81571385 0x2de60ad815716f1 0x1f826bdc5f10521 0x4fc19e4d8396f2))))) (q (q (q (q (w 0x5fc2c58b869b0f 0x362e5f087b6970f 0x187a612c5471849 0x270c17a8d8d8d06) (w 0x29d43df815902ae 0x36461fe83769b1f 0x364e2fc862d0c0d 0x363c3048d531a65)) (q (w 0x259c35f4d338bf2 0x15a436f8707008e 0x4fc2dc80e701d6 0x1dcc2bd87950fc2) (w 0x55c26688c71436 0x29d43df815b02b2 0x1f0c2fc84390c12 0x13ac57e46df9a66))) (q (q (w 0x1c2c3a3863312cf 0x15ec3f085b90ad2 0x1b7c3e884d3118e 0x17e4304815b02ae) (w 0x1f342c38d348dbf 0x1b7e2fc86090dbe 0x1f0c36f8b0b0fb1 0x1f4236fc5f91a66)) (q (w 0x56438f84571606 0x1be42a848c782b6 0x56c0aa85a7118e 0x1d440458794918f) (w 0x19a41518d5d01be 0x1f3469c870f14e2 0x15ec2c387b70fc2 0x54c0ac81570b12)))) (q (q (q (w 0x1f5416286270fca 0x54e53a87bf0dbe 0x1f540a988c70fb9 0x1efa0a9c6270dbe) (w 0x54c3e18a751af2 0x29646a98d828fcb 0x1f0c3f286850e16 0x5646af415382a6)) (q (w 0x26645bc47e582b6 0x1f742d385510df2 0x5542c085870fc2 0x1c2c69e48c782b6) (w 0x55434086851196 0x24043b94b7982b6 0x55c15180df0f2a 0x1f5453a87bf02b2))) (q (q (w 0x352433047958dbe 0x1e5402881c50cc6 0x56c0aa815716f2 0x231c3e686df0faa) (w 0x1efe06880ec8f2b 0x1e543e18acb1525 0x1b7c3ea88c70f9a 0x169c59f8d388f2b)) (q (w 0x16242c187dd0fc2 0x231c3e687950f6e 0x1b7c3ea815b02aa 0x54c69a87d88f2b) (w 0x1f9456487d0918f 0x1e5436f87d50e86 0x1f96279861c8f2b 0x1f540a987d90f2a)))))))) (q (q (q (q (q (q (q (w 0x1e562dc86df8dbe 0x1e543f08ce3118d 0x54c3ec86df0b6e 0x1b7e269852882a7) (w 0x12220a9c1530fd5 0x12ac2724489899a 0x5340688a2e8f2b 0x1f862338bc68fab)) (q (w 0x231e3ee85a717fd 0x209a53ac13f1a3d 0x3a2413c5fd05ce 0xb8c1424a9380a2) (w 0x1eec0aa8159016e 0x108c1d24acb82a6 0x39259fc5750847 0x16244634b7980c2))) (q (q (w 0x54c2f087ba978f 0x2d4a68fc97b17ff 0x34d638f8d338e62 0x1dca69cc4f30a41) (w 0x5540ac82831a2a 0x14fa68ac1530f76 0x149c1934d3d8836 0x35262bd8d5a8a4f)) (q (w 0x19e437f8bc71b15 0x347e68f866317fe 0x266437f8d49118d 0x56c0ab86730cf2) (w 0x56c5658d0a82b7 0x17dc68f87c30c0e 0x2f82565cac90ee6 0x1f725f0c6790cce)))) (q (q (q (w 0x1eec30485f5195a 0x2f1c323873d02a6 0x19e437f8be10f6e 0x169c5b187dc978f) (w 0x189c3ec84cd0c1e 0x191c39e8acb0fa2 0x231a5e3cbc70f86 0x2f8633c86ff0bea)) (q (w 0x56c5f08bc70c05 0x2ffa5e3cd1502b7 0xd6c4c54be182b6 0x1eec0aa858d0f9a) (w 0x56c56587d102a6 0x231c38086cb0fba 0x1f365e386070bea 0x8e43a881490681))) (q (q (w 0x9fc0e18d5d0592 0x1c0c33487cd0f6e 0x55c30385f5118e 0x54c3dd815502b2) (w 0x2f843e18bc702b6 0x17d46a741558ee6 0x1f4416286090fb2 0x1f0a0aac1551596)) (q (w 0x1eec0ad81550bc2 0xdda0a9c7eb02a6 0x2c0457e4155806a 0x3ac19782ae82af) (w 0x56e1a5854482b3 0x1af22a2c34b0d49 0x17dc4b7434b8696 0x1a96068875c8bc3))))) (q (q (q (q (w 0x33b235ec5ff17e1 0x17fc5fa47518bf6 0x1dce2cb88668ebb 0x1f823dbc5ff189d) (w 0x2c66047bb8022 0x1f362fe8b868f87 0x311a3e8c13918b1 0x4cc63a47d987ca)) (q (w 0x1f860198cd08fbb 0x3142128c2511aed 0x91c63547eb879a 0x105627f841490cf) (w 0x1eda1bdc27106f5 0x10bc20a47b788ce 0xf140198c6e882b 0x12fc26583ca918f))) (q (q (w 0x132e2a18a0a897f 0xacc054821f13dd 0x70c141827f043a 0x19a43238a090546) (w 0x54c0cc826314e2 0x70c0ff827e92df 0x98c334864712de 0x254c0e141ff8332)) (q (w 0x2b940cc821b0446 0x87c054863a92a7 0xa0c2a982a30042 0x19844bd88cb11a6) (w 0xa5c07c82630cc6 0x54c0cc816d0a86 0x191c49d81fe843f 0x7fe14b80f904c6)))) (q (q (q (w 0x18ec1b1845b0db9 0x154400d83af07da 0xec0ff87030aa6 0x19bc350821f038a) (w 0x6642b6829701f2 0x5b413189530a86 0x87e0a98ae50b32 0x1b72230c4610db9)) (q (w 0x1ae434d836310de 0x1a721b1c15307da 0x118436e863108b2 0x15441d783ed06c6) (w 0x3e40ff87030aa6 0x2b942cc8c49052e 0x6642b681c50076 0x151201dc1530a86))) (q (q (w 0x88c159866d164a 0x183c310861d040e 0x1afc34687491836 0x230c3688a2111ae) (w 0x3e413580dd0156 0x2ae0a98457052e 0x188410382b31895 0x235c3a48c1b0c1e)) (q (w 0x7fe0a986d11442 0x308c30782070cd9 0x1afc38f87430e62 0x54c14d82b305fe) (w 0xf2c08186b686c7 0x1d0c3a488d71836 0xe141a583630c42 0x18f40ff84930702)))))) (q (q (q (q (q (w 0x3e407086370c76 0x12a21b1c153052e 0x18742df868b0206 0x7fc46b87491836) (w 0x230c3688a2113c6 0xa5c07c80ab06c6 0xd5c1ae835b08ae 0x18f41a5871e8157)) (q (w 0xe1c1c280dd0536 0x239c24984950c42 0x54c14b80f9119e 0x184c055847283ff) (w 0xd740ff87310d86 0xd2a055c45706b6 0x81c2ef86710b4e 0xe1414d82b305fe))) (q (q (w 0x1884611860f0c26 0x239c39d8493092a 0x11c436186cb119e 0x2ae0a984570156) (w 0xa6e2ec854d1705 0xd8e14186550aa5 0xa7a1d7c5dd15f1 0x15a215ac2b3056a)) (q (w 0x155c1bc43ed940e 0x12a66a38461806a 0x9c3c0806106a1 0x159a2a2c15d0be2) (w 0x22b461745df870a 0x169c46d8a3c8d37 0x127421089828d43 0xc06c46b7893e)))) (q (q (q (w 0xe1424b40d98016 0x236e5db83288dbb 0x9ae06e826b0545 0x11c430980211871) (w 0x54c46b892108e6 0x254e0668cb49277 0x29fa4b7c0c701cd 0x260e06885ff19aa)) (q (w 0x3a24c5c14d01d9 0x121a4f7c0d100d2 0x121e1e783db069a 0x121a503c12f020d) (w 0x57406885ff0a8a 0x282e0d281da8a8b 0xde2510c0d101cd 0x17c46a384851a62))) (q (q (w 0x3442ff8d1d051e 0x3440eb80e8947b 0x7844e085449597 0x3b22a2c17f13de) (w 0x1eda198c33103aa 0x5fc0f0854500e6 0x3a2198c0d10662 0x34456583310396)) (q (w 0x7e20e5c9ef147a 0xf7403088631416 0x17c41388c35090e 0xb9c0e5829102c2) (w 0x3442ff8a3d05d2 0x169c47d41cb93de 0x4bc09b874e8663 0x22041298760890f))))) (q (q (q (q (w 0x23c22a2c439087e 0x4c00a49c18bce 0x27be3b6800f0012 0x1d02505cd3d0a75) (w 0x244457e4a3d9196 0x98c63383209223 0x18b45814acb85ea 0x2c9602684a095f3)) (q (w 0x18725c1c0470941 0x1aa41c84b8789f6 0x13ec27f89628d53 0x1a641904bb782a6) (w 0x1da5f0c73d178f 0x54c59a407782a6 0x1d7e0a9875e966b 0x18c254ac1531529))) (q (q (w 0x54c000463182a6 0x21be0a9886e8003 0x18da31ec1530c79 0x54c31d463782a6) (w 0x19be0a9866e8c77 0x19b2338c1530ce1 0x54c0f2466d82a6 0x258e0a9896283cb)) (q (w 0x1d4a495c1531255 0x54c608475382a6 0x274e0a989d297e3 0x22a20a9c1531a11) (w 0x2af25fac5830b12 0x15f46124abd85f2 0x304631d866e97ff 0x12ea612c3890ad9)))) (q (q (q (w 0x5b43fe49c19382 0x1cc0f14c2f912a 0x6445f64c398b1a 0x310e621874a97db) (w 0x4ce09982f9157a 0x2af62a185b90dad 0x1972318c6310c95 0x3aa0bbc1770c76)) (q (w 0x197c0d0464b80da 0x10e42ea41a18cda 0x197e2c48b628cbb 0x4c004800f0e55) (w 0x4243094c47914a 0x312e31e83ca9893 0xd7c054803f0812 0x124c46185210042))) (q (q (w 0x278c497847308e2 0x1d0c3a287491242 0x2922627c4f308ae 0x176c2b44a498272) (w 0x31666c68a0898a3 0x319e0ce85c505fe 0xa0a635c46b0939 0x1d343c14c6f82da)) (q (w 0x69e0af81a68e9b 0x3f2591cb230a9d 0x5da059c0b30972 0x5de13f8281003e) (w 0x38a25cc40b0b9d 0x235c59340e38002 0x330610b808098eb 0x312a668c2d71a4d))))))) (q (q (q (q (q (q (w 0xcc0764cd586ae 0x1202676c3770052 0x3222684c36d019e 0x19943a24c8982da) (w 0x16e40cc861f0386 0x34561968d849a17 0x5b451686ff16b9 0x169c68fc35b16bb)) (q (w 0x34f644088071a4f 0x1a6c2c08583111e 0x181c5b2860b0bee 0xf641e98d151042) (w 0x156a6a4c32d07ba 0x16741e9855902aa 0x352445c41558b42 0x353e0b681c89a93))) (q (q (w 0x2f626a9c57f0ab5 0x356e1ee83d307b2 0xe4635c869f0721 0x22e26aec4f30155) (w 0x2dc69b4d159a2a 0x282433f81c69a6f 0x1440ec88070332 0xcac17780eb0472)) (q (w 0x34544108d491166 0x19fe19688b90c16 0xab402281d9036d 0x20e430385e701d6) (w 0x7cc45c860b0cfe 0xcae6a4832d0656 0xcb617184d916b1 0x282233fc35b0a86)))) (q (q (q (w 0x16e432e4b598332 0x352647386589a2b 0x2f626afc5b91345 0xf741ec83d30656) (w 0x66415488388657 0x3ac3c84d778322 0x35e640381c700a2 0x6646c1c2af1071)) (q (w 0x8e46bc8d8b8322 0x363619b88070656 0x16e42ea8cbb0a89 0x1c7445c8627188e) (w 0x1fa411c8d8d0cd2 0xf741ec83d303ee 0x2b240aa4d8d915a 0x31342b741558bea))) (q (q (w 0x363e2d78962989b 0x182a6cac5f50c0d 0x36343034d978b0e 0x363645688b90bea) (w 0x266414085db0bbd 0xdfc5fc4d998c8e 0x35de1368d769b37 0x9fc17d8207043d)) (q (w 0x234c4bd826316b2 0x232c2a886611332 0x36762a1816d0cc6 0xb8c13f82610555) (w 0x198c4bd8d9d1072 0x3634403816d0656 0x198c6c581c28cc7 0x3634195823902da))))) (q (q (q (q (w 0x35dc41c4663900e 0x20826bbcb2f0332 0xcac11c8d770cc6 0x262a331cd8d100e) (w 0x362e0358d77819e 0x311c2d384f315ad 0xf741ec83d30c4e 0x81415986709b1b)) (q (w 0x15445a98cc50796 0x235c4cc84a706b2 0x1c444c482211196 0x2cbc6af85a70e26) (w 0x1a6c07885d50a86 0x182c4408589087a 0xf741ec83d31236 0x367e2dc886b0b2a))) (q (q (w 0x81415984a712c5 0x3314110860f0aa2 0x2cbc2d3835916a6 0xace43585950a86) (w 0x5561d5858902a9 0x187c0aa82b30d35 0x232c46b899911ce 0x3c42ea87130e22)) (q (w 0xf741ec83d3087a 0x1f540e541558b72 0x8e46cf88b88567 0xf741ec825913de) (w 0x22023eac66307a6 0xf644f7815508fa 0x8e445c83d307ba 0x1f5419b866304b2)))) (q (q (q (w 0xf741ec83d317b2 0x5b453782a882ab 0x71e0e381c90322 0x1512331c63d0d51) (w 0x311a2a2c1f70fd2 0x2082354c2c519b6 0x181c16485f90f8e 0x1a6a3eac627067a)) (q (w 0xf641e983dd15a6 0x1514537c4f313df 0x201c0a487d5188e 0x160c2c0825d0d36) (w 0x7b445c86a90af6 0xf641e981f30b3e 0x22cc19585a107ba 0x2762569cd5b02aa))) (q (q (w 0x27bc5c084eb099a 0x1f542d38c470a8a 0x97434d88070292 0x1aa42bd85830b02) (w 0x7cc2cf81ed0472 0xf746ad832b0b42 0x55445983d307b2 0x353a0aacad31172)) (q (w 0x25fc2ac432b80b6 0x37424a45458ab6 0x31c06686ba8d53 0x2c02581268fab) (w 0x27be06480e692ff 0x2c9a569c4631281 0x3240744bd98592 0xb6464a8680988f)))))) (q (q (q (q (q (w 0x22b42fc88211412 0x2b360378acc9ab7 0x11c26cfc26d1305 0x135c35c4da189b2) (w 0x135e31b84c7898e 0x368e0aa81ed04b5 0x160c45c4da583e6 0x36a61bf8a8a9b4f)) (q (w 0x21862d0859f10c1 0x18226d5c2d70641 0x15d40c88b651ab6 0x167c17a88b90b06) (w 0x36940aa884f0b42 0x36b64ce849c9ab7 0x356c41c8da710c1 0x1cc47f4d5b9b4a))) (q (q (w 0xb2c16a86709b4f 0x24d649a83209b5f 0x67c2e189d30ee5 0x251c14086110c26) (w 0x25ec46b8a090c3e 0x1a3c34888d311ce 0xb6417a82630642 0x36c64bb86088ee7)) (q (w 0x21ac2fc87731041 0x22cc0aa884f0472 0xbac14647739ab6 0x20e43b9860885d7) (w 0x22e4564888f1b62 0x36c62f382a88ee7 0xbbc17a88390c12 0x36d603783c69b67)))) (q (q (q (w 0x172594c3851651 0x305c14f405d8c62 0x305e53889990c63 0x162445682391abd) (w 0x356c45987731b4a 0xbbc17a8d828ee7 0x55442787731b07 0xbe419047739172)) (q (w 0x73c0db4da585ae 0x13466f41cf808a 0x13424f4db7836e 0x233c4cc8b289b73) (w 0x36ee02683a69653 0x1dcc0e88a591171 0x213c11c89509b7b 0x6444e2495182aa))) (q (q (w 0x98c0aa884f0ee6 0x2cda4e2cdbd1042 0x6e44e289510252 0x1dcc6ad81f3052e) (w 0x356c0e780ea92a3 0x2716094877303e6 0x2ad424e811d0629 0x7dc30480eb0bca)) (q (w 0x7cc6ad81cf02aa 0x254441c877303a2 0x32145e143159172 0x231c1778881064a) (w 0x22cc11c80e9156a 0x2b240f981cf0322 0xc541d4889b138a 0x22b41ec8d5b0352))))) (q (q (q (q (w 0x74430482d90cbe 0x22e44a888390ee6 0x5544278dbd1042 0x5560f98da30f22) (w 0x5b4679899b043d 0x7463e382e105a2 0x366c6da421f8b4e 0x1cc4440876d1332)) (q (w 0x183c2158439087e 0x223c2d384cd11f6 0x18242fa85f7115a 0x336c45985b90f22) (w 0x16842cf8627114a 0x10e448843158c16 0x2a40bb477389e6 0x98c5ac82810542))) (q (q (w 0x1b4c5238b53033e 0x1d2c3238a7105b2 0xbd432c874311ae 0x20e40c886d282ef) (w 0x16842cf88610aea 0x19640c88db28b3f 0x29c42cf88b31672 0x2d4c39888e70e7a)) (q (w 0x213c52c882105b2 0x1f1c403459f862a 0x296441082d90b3e 0x22b218ac315109e) (w 0x285a18ac31516c6 0x2b422cfc4f30872 0xb8c3e3486189e6 0x29ba4a8c821118f)))) (q (q (q (w 0x266e44084390a96 0x25bc4a98cc70d75 0x1af444749c58292 0x9345c084bd099a) (w 0x226c4a889c50eda 0x220421c85a71336 0x27161bc847e92a3 0x160440389510f21)) (q (w 0x26224a8c3150b06 0x15a250bc5a70872 0x232c3848cf3037a 0x1d0c3a2880714df) (w 0x36344cd87e50b1a 0x16e42d38543062a 0x13ac319888e9337 0x10e450b8c01099a))) (q (q (w 0x32162d388b31102 0x1ce44cc86fd18f5 0x31ee2a187310e6e 0x32142c688071566) (w 0x169c18a899b1136 0x19624cdc8b30b72 0x266c3034ab385de 0x3224440495192a2)) (q (w 0xc542c18581100e 0x31ec2c688069337 0x16e450b860f1102 0x13344cd88b30b4e) (w 0x17e42fb8821111e 0x22924a8c31512a2 0x34f24cdc9511616 0x223c18a85830b02)))))))))) (q (q (q (q (w 0x254445286271606 0x285e4cd85f91042 0x2aca642c38517f1 0x153c37c8ab391ce) (w 0x34f62a185a706b6 0x5540fb81ed0675 0xcee6a486f882ab 0x1634403816d19e6)) (q (w 0x5541778d3d1102 0x208450b88b30b4e 0x2c0c447899b0bf2 0xc544a888a50c4e) (w 0x5546ca88ac82ab 0x22f42ec85de92a3 0x1f943a289e30e12 0x317c2b748bd89e6))) (q (q (w 0x2f4c41c499b8332 0x2bf43a287091336 0x36dc31984eb0a2e 0xf741ec81f308c6) (w 0x22f444d8589100e 0x254431388a50b72 0x15ec45985871102 0x266e18a8155115a)) (q (w 0x1db4275824d01e1 0x1c6435d805f1706 0x201c09f80eb0f86 0x22f444d84390b12) (w 0x254431388a50b72 0x15ec45985871102 0x278e18a8155115a 0x133450d87b30f22)))) (q (q (q (w 0x229421c899b111e 0x161c44089510c4e 0x266e18a8155115a 0x285e2508dbb1b59) (w 0xf741ec89e30a2e 0x22942dc88bd1136 0x161c44089510c4e 0x554456857b1166)) (q (w 0x1e444cd8839062a 0x12840268b3282ab 0x34e24a8cdad093a 0xc6c32c499b8872) (w 0x1c443a38b530ba2 0x1c1c4cc870b11ae 0x177a18dc5b90b4e 0x2a3c1d849e392b6))) (q (q (w 0x139423f4a8f8a9e 0x34e60c88d8298bf 0x1c5c2a783ad0b9d 0x19643a187471196) (w 0x2fe45d481911b06 0x150c2dc85a70636 0x163445988ad1102 0xc5440385830b12)) (q (w 0x2082403c155109e 0x7b416482d918a6 0x201c0dd8155109e 0x1d244978a4883db) (w 0x2c74189897e98a7 0x127425085f1074e 0x7cc27584f90f66 0x7de1ee83d903ee))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,657604719426961424),(29,59488956659663841706005026728650768388),(46,21763099804354644795244548),(59,386578382959305069783817540949021254909969),(65,67),(68,4746623651983288989274405549965447),(69,77379886400857008009109649),(73,68010157747890537750462598),(80,11363865418738468012068),(85,3468402264857574449207),(89,14161494171),(90,1031424932129874068),(107,116558434312327),(108,116560313360519),(113,19949268407121976427069444),(119,391859900852396063),(120,60479448416304),(123,102265185853589),(124,1491011),(131,454911394811478047),(140,129660762420795607546544150),(147,67103426624814251013980302),(153,53330676514847),(169,28317776298909169624835092882556359134184931999748),(170,16712032449),(171,24092926046),(172,9482495749231247302792),(173,222108194734179),(186,10773132750418941878276),(187,463907049865404469),(197,810742502202318980),(198,1026915284316102788),(199,1026919682362613892),(208,262460819745340580137078677510),(211,8634116660276118233255),(218,819750800968704134),(219,1035923583082487942),(220,1035927981531652230),(227,732931534659434444474292707336),(229,8265100717857529208985),(231,1035925232752582793),(232,3984960646211910934569),(242,1769972931565568044),(246,1121525515133837373),(251,71032878373017254340862047),(255,1022568699063594216905897336836),(260,1053947328648847525),(262,66800826099900788803485832),(263,9002875904114224939156),(264,810740302977540228),(269,1612345298225864751),(271,463926290647785513),(277,16040706225),(281,1657385141381111849),(296,77379812613877415105822880),(297,8633945523490613641361),(299,1612345298225913897),(303,864796143695265936),(309,1396163716931960851),(325,103366241058964),(330,12752183477),(333,3984951637915627855909),(345,7859218305040390627481),(346,1396149423549374502),(348,15384863813639971684378),(350,127008023060627),(351,9261364528670230093992),(352,67103426629303556990189710),(354,136904768757953),(373,73751559383985732564910244),(387,8633945526239057166495),(394,16712032488),(397,197369250226241),(399,31133049881312491060068383),(405,89464237222577361335427089),(406,454917444138991669),(408,60479918276688),(413,23958708286),(417,80273342496835),(421,224307217989731),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,124804368744580),(428,1603336999258398793),(433,30528992813381748808515604),(434,11953940565911115702276),(443,954875284611965060),(444,1026932878649892996),(445,1031423831812808851),(446,1026937276964839556),(455,12027664488512367419431),(456,2150187984958800258232302042628102),(464,122060220784775),(466,963883583378350214),(467,1035941177416278150),(468,1035945575865442438),(471,414377898989215764),(473,14161526967),(477,8560329690579087990950),(479,70126110207823587592184006),(485,15053020595190753755202),(487,923326993851793540),(490,932334193106534532),(493,986377388634980484),(495,119860593524899),(502,108210298332287599078989862),(518,1612345298024800335),(522,227054990254153),(523,195719982784580),(527,8191295734861366821023),(529,1076477972109123718),(552,1387207095547764756),(560,1049450876786745509),(567,1855538577518534697),(574,110512261300377),(576,120960574849172),(579,86871083065377),(580,1531277205459083284),(596,604185166959516967586600624276),(604,1657385143260405839),(605,136905574113449),(607,123314344747336099095494722),(611,14610298739071461736514),(613,13134545706772720951337),(619,262471398990104467993576652804),(625,15034196180),(627,123705729687700),(628,9445746389468392456351),(650,1121523314164293729),(652,1720428389808480311),(659,130575794871480273663819808),(674,604186074354943536044875022504),(676,15436906723),(686,1062977070777794724),(689,3456759802112509794809503356636015011421011972),(719,1932097572630618185),(721,16846110906),(724,1657385142790520909),(728,210013633912919),(730,15906472108),(739,16040902862),(740,16040706222),(751,13208364209366475923529),(752,1121517267924459668),(756,616564870247980526487073112232),(757,16846143703),(774,1121499673590669476),(786,210019003187294),(792,108210298300744259745538086),(793,14899929301),(794,15237289861050295271450),(795,1787965337157812228),(796,25502122037),(797,1823994134176776196),(798,1842008532686258180),(799,48664761806122536823029828),(800,27985281116),(801,414377898989232148),(802,1932097572764778528),(803,3547445),(804,436896998315573313),(805,92919471218833),(806,3318029),(807,2398346975799809458208),(808,3514653),(809,3547421),(810,2924853),(811,3547423),(812,25636429886),(813,3252517),(814,1657385142522028080),(815,16711983273),(817,252563344724350999821138575364),(818,3449129),(819,3481897),(820,3547433),(821,14352044320389790793794),(822,1783483730447679532),(823,1819512527466643500),(824,1842030525603495980),(826,2531625),(827,3121461),(829,2793781),(830,14056905428455328612372),(831,463926292661215285),(833,3137847),(835,255041945254946268964603609110),(836,463918594066268191),(837,14942340130748496445506),(838,15385007946422381330458),(844,3547457),(845,1026940575633997924),(846,14315051745353585434628),(847,3252551),(848,454916894852980768),(850,815235655193903188),(851,3318087),(852,12617996332616565317651),(855,3800421132487144644616),(856,1481734860644696132),(857,3514697),(858,10268770337),(859,1008924528125132955),(860,14610298737421724516418),(861,129202415255684),(862,990910129817165977),(863,229254751731762),(866,1878056576460955716),(867,81919321194561),(869,3514709),(871,31133566489239492302766102),(873,1396151622304178214),(875,4058747620860099018790),(877,231453774987314),(878,12618036865013211799574),(879,193520556703776),(881,80273342496875),(884,30528956027997586176131104),(886,29319919473864323361013792),(887,756685010740740136),(889,1026900988382969956),(890,900800198816596040),(891,954843394345042004),(893,19647332235247982129479712),(894,3449189),(895,3481957),(898,255046176679849920946541740040),(900,3449191),(901,3481959),(902,4058720597062372016160),(906,486428896494166033),(907,3481969),(908,10738671749),(911,227055728476210),(912,864771401797632064),(913,963850593599782998),(914,819735405523927094),(915,1035908187637710950),(916,83572682702980),(917,1008886589873487968),(918,810728206269186100),(919,1121499673590669445),(921,10738671637),(922,1053969319149887660),(927,210563859578960),(928,107605761626495690282967060),(934,109961364504657),(936,1031445275242807497),(937,51177427936563469212387987540404125700),(942,990909030104211589),(943,51177427936563469212387987541813526534),(953,463924093772177440),(959,1040453574143000708),(960,73752887527039391577047177),(970,123160269398220),(977,711649014467035166),(987,1026937826452086931),(989,959377233696587923),(991,959366237170901128),(992,136354073264332),(993,126458267238547),(994,382841706011557920),(995,55529364168745),(997,1724912745834758166),(998,8707894637619112747177),(1000,6510092350),(1002,1058445428503257222),(1004,55531914534989),(1006,495449289687171103),(1008,9482513769128321556613),(1010,210014103674967),(1013,15034196175),(1019,47832447229983),(1027,16712032296),(1032,73751559370474933682749588),(1043,1031430430090764457),(1044,7859069664260307075112),(1055,1657380193109024785),(1066,8486403092793753395252),(1068,126455917699124),(1070,7379517371482253041727),(1072,59380138172496),(1073,8633945523490613698722),(1074,633896029395852146353091379345),(1075,50581897322528),(1076,1098981675319574661),(1078,73752887671172173986431108),(1079,262468981064678267941168398340),(1081,136349240836228),(1117,1441187618913443871),(1118,495452590369857609),(1119,12618036870511105556559),(1120,210013029589023),(1121,1540282755446382614),(1122,1585320401457348639),(1123,6778429481),(1124,454914145604149284),(1125,3416421),(1126,4058770140507771895876),(1127,3383639),(1128,1544774809060671496),(1129,3383607),(1130,210013230915615),(1131,3416445),(1132,3121505),(1133,454899300519247904),(1134,486442092378947616),(1135,454916894987231264),(1136,423372453524684838),(1137,23019110462),(1138,1540282755446104086),(1139,3383679),(1140,3137917),(1141,51683221028924),(1142,414378998635135007),(1143,1441205211435089980),(1144,127005875388585),(1145,47834460512287),(1146,123709488226505),(1147,959382182841196677),(1148,3121521),(1149,60480388038736),(1150,31133234447846165530722324),(1151,123705729687688),(1152,106113543643272),(1153,1612349146651205702),(1154,990909030104211609),(1155,3121473),(1156,869283249036984350),(1157,689125516221349918),(1158,29319919527919614859722784),(1159,3137889),(1160,463924094241996832),(1161,27716730942),(1162,21542715454),(1163,15348127970173423058976),(1164,2941271),(1165,140754200109225),(1166,1153021564997255208),(1167,1603336998251692068),(1168,3416405),(1169,2892117),(1170,1049444273005002792),(1171,128103306002504),(1172,73753182891143743537709225),(1173,262470492037476332793527459884),(1174,68309917077839401898655784),(1175,3514721),(1176,2892097),(1177,29319919527915764756774943),(1178,1391648023146627120),(1179,15827743316089871400992),(1180,127008023134409),(1181,567608602161261665320271579373110506438662),(1182,3449173),(1183,25692699239112873404039188),(1184,123709488251039),(1185,3579060210201847668789),(1186,122060220735623),(1187,210013029670967),(1188,3137857),(1189,391848904930623519),(1190,495452590638071846),(1191,486442092378890272),(1192,8486502191233452277922),(1193,815239503753126021),(1194,6198795141428650868776),(1195,7379386762146062336052),(1196,210563859349552),(1197,3023207),(1198,6715303975492518330420),(1199,136905573867689),(1200,1116976830227316788),(1201,262470492037476332793191841836),(1202,100617260703879),(1203,25637412967),(1204,1098995419684708499),(1205,7933005284632488460420),(1206,136904768676038),(1207,99516540985491),(1208,104465886945415),(1209,869295344739147911),(1210,210013633888318),(1211,16443170982),(1212,1044947826982305928),(1213,3416373),(1214,12101424440460393652241),(1216,30528992889958886600376340),(1217,68916630846258663591714948),(1218,4058707070319363227680),(1219,495449291633631264),(1220,59380540866640),(1221,1013416029299310728),(1222,29319845709414273399390228),(1223,6641553030194527731764),(1224,7822144650911939199040),(1225,7895931627206777421888),(1226,127554691555464),(1227,123709488152735),(1228,3383655),(1229,1585320401323089993),(1230,14161469606),(1231,7010483411371183726734),(1232,495447641426477104),(1233,60479918030896),(1234,227056064176198),(1235,8560158544446727987336),(1236,463906499908206624),(1237,10478187516018376736780),(1238,1335350),(1239,3121509),(1240,20737392700),(1241,414364154623983636),(1242,1441205211435073591),(1243,2398346975800010735636),(1244,25502162997),(1245,83572547788841),(1246,12986944728738600452113),(1247,110511657263249),(1248,136904701305001),(1249,1396151622304153638),(1250,604183656060510382628976263300),(1251,6509994015),(1252,25502195804),(1253,414366904007229472),(1254,31132238179530654026563592),(1255,8560320698775009566884),(1256,53329871126564),(1257,15089819494550180372486),(1258,1878054926186635317),(1259,1387154318989631508),(1260,129207515136084),(1261,25501802541),(1262,1333156202632519718),(1263,436879403981783071),(1264,1098995421161226333),(1265,13614192578988086059081),(1266,3137879),(1267,1724930340168548422),(1268,3449161),(1269,1896059428487610376),(1270,64987400661665223802036359),(1271,117108727029907),(1272,73753109117679898526843076),(1273,1661854653530554376),(1274,3984857034282483630116),(1275,486442092378947664),(1276,486442092378849357),(1277,27985150012),(1278,23690182716),(1279,436899746759016480),(1280,70730720768154581729902725),(1281,1387141674270367780),(1282,1121496924677243028),(1283,454916894517288991),(1284,1396149973036736550),(1285,1153045214430617760),(1286,436900847075967008),(1287,1603340847750471748),(1288,927845989125062799),(1289,73753108896977124211286164),(1290,175926223028272),(1291,8486502191234996043959),(1292,1724931989905834064),(1293,436899746758975519),(1294,3121495),(1295,53332153114694),(1296,117110136373401),(1297,10920927384338698674214),(1298,126037453485803870320500804),(1299,1531277205324841013),(1300,140754200363189),(1301,436879403780456479),(1302,13134568224770857803817),(1303,905316444572688532),(1304,8412616123095850721344),(1305,140754200363237),(1306,11806208975238779371537),(1307,1540282755446382662),(1308,11806208974137992675345),(1309,19647332235247982129446932),(1310,126041880375618785197236244),(1311,436900847075950624),(1312,486424498045157408),(1313,486424497441079328),(1314,26297162157928486757777430),(1315,25501900845),(1316,193520556818497),(1317,36838002057269),(1318,454899300049428512),(1319,25502253109),(1320,8523364145387318870070),(1321,8633945525140149616802),(1322,12544240884268099321929),(1323,3121493),(1324,16712007861),(1325,604184865318429912083794141204),(1326,1121526065091354820),(1327,3579082729299831734292),(1328,125357748232264),(1329,117658348167263),(1330,8412616116498780954676),(1331,8412616117598292582454),(1332,208913383923781),(1333,1098981675453816996),(1334,9003029036947587162290),(1335,8539926918379562255679575762018345),(1336,3547447),(1337,125356406054964),(1338,579414275993122874328551252121),(1339,1477234008990990344),(1340,9003042535651304448173),(1341,1008928926910234782),(1342,5704687666),(1343,959366238378950809),(1344,486439342995816468),(1345,53332488495135),(1346,436900847075950609),(1347,176478864769084),(1348,4058720595962860273696),(1349,12101519022650443767878),(1350,3579051200253008281620),(1351,32644723813294625893433412),(1352,10920927390936103985190),(1353,10268868617),(1354,2150190453584585897409895756611588),(1355,1098977826827509908),(1356,3481929),(1357,109960827248721),(1358,4543769844176756042334519537270920),(1359,1585320401457291296),(1360,1540284404713824326),(1361,21542699068),(1362,414366903872970784),(1363,3579082729299630407712),(1364,954849988931477588),(1365,900818888030822452),(1366,8560320698775009263749),(1367,414378998500876319),(1368,27985223772),(1369,27717525607),(1370,16443228343),(1371,10920927384338228887560),(1372,14430126175),(1373,229254684647484),(1374,463926293265104934),(1375,963862685744357416),(1376,50581897404448),(1377,28723347516),(1378,1499299),(1379,62870046267194771252543621),(1380,16712007893),(1381,2398346975800010866710),(1382,110511590154385),(1383,1121523862644359220),(1384,59380138229840),(1385,123709488275615),(1386,55531847475273),(1387,59380540882992),(1388,1535760461839351828),(1389,1098996520874180756),(1390,186926976639058),(1391,210012559908895),(1392,696373),(1393,436899197338763296),(1394,13208364209366676987945),(1395,22884876348),(1396,47834460553236),(1397,47834460553269),(1398,5839167541),(1399,113260906135695),(1400,8191300233512520171572),(1401,15237506057473788264470),(1402,633896029395861152452834492561),(1403,186922815889428),(1404,136904231788736),(1405,46734747598868),(1406,25636429918),(1407,186922681647124),(1408,3137895),(1409,17181909205),(1410,136904298897601),(1411,105565935476894),(1412,1121523316177813670),(1413,136905574064321),(1414,136904298733749),(1415,23958749244),(1416,454910296508039204),(1417,14430027923),(1418,3468402264857574031380),(1419,196819494158374),(1420,3800421139085892304918),(1421,1441187618913329184),(1422,109413689344135),(1423,99515734925349),(1424,16040648878),(1425,32644723813290777401393160),(1426,122060220457095),(1427,25502064700),(1428,15237474527328594370598),(1429,8781695141208258961583),(1430,136905574113481),(1431,56631627218982),(1432,8486470663287281696936),(1433,8486452634044358475910),(1434,262474421378404452066816032809),(1435,91819959591047),(1436,56631627317286),(1437,9002826357370088792197),(1438,210012559826975),(1439,574474002033391393989526339718),(1440,196270208417840),(1441,24025817155),(1442,202317388111920),(1443,187473981046844),(1444,32644649999299481734447124),(1445,32644723813297375276466196),(1446,1153045213624926303),(1447,134705678311625),(1448,9445746393866908729503),(1449,25502195772),(1450,1071983720075149383),(1451,13221699717),(1452,11437445230550093045801),(1453,3984951634065726341156),(1454,3984951630217435586601),(1455,118209782030471),(1456,8597223188074167984306),(1457,16712007909),(1458,16711999717),(1459,9445602264932722991264),(1460,1040435979809603759),(1461,134153036538019),(1462,24696938544),(1463,936859236700323909),(1464,103366240837765),(1465,103366240018453),(1466,126458065182804),(1467,1035945576267300947),(1468,761196308224704647),(1469,1044962122310688903),(1470,959382182505652377),(1471,56631157719088),(1472,59379802570800),(1473,122060220211335),(1474,124807187701924),(1475,210014103625815),(1476,1477220814515478536),(1477,124806717800596),(1478,968391031027835033),(1479,486439342190231569),(1480,1153027620096704575),(1481,1153027618216861757),(1482,127005875388551),(1483,255041945254959779763485720598),(1484,13208364209365737611302),(1485,1116979574845644855),(1486,62870636594538024132477063),(1487,75264044851100023598153886),(1488,414378998836461599),(1489,1031423832416747653),(1490,131403921899695),(1491,12282405039),(1492,1612349146651205670),(1493,8560329696077853819015),(1494,14899962071),(1495,31133308135730623310798880),(1496,12282282047),(1497,1008928925903593630),(1498,47834460594207),(1499,262472003526792244406432153644),(1500,9482639885309171630216),(1501,14130498728526183006240),(1502,11806208974137388687377),(1503,999899734335553695),(1504,1657384041399582737),(1505,13208332683068834390054),(1506,73753108937510621644341396),(1507,1950094376940568624),(1508,954842291477291049),(1509,186922681647157),(1510,12685050031),(1511,9002970490149545255045),(1512,495447640956542993),(1513,106115154362527),(1514,864770297587703849),(1515,3210026235789811384351),(1516,25502916693),(1517,8486322015906839584791),(1518,210012559884319),(1519,125355601207437),(1520,1715907196317302832),(1521,1396149973036482579),(1522,106115154460831),(1523,106115154485407),(1524,1531305792627163204),(1525,193520556793888),(1526,196823789396069),(1527,13208332681418425950249),(1528,517280375147834833896466210006864568139782),(1529,7674777890300112208007),(1530,1121524411662123108),(1531,1117015317564457119),(1532,196819494412358),(1533,981897982156210240),(1534,11437229051169969717255),(1535,1071983720276877513),(1536,59380540883024),(1537,8634089656273023344775),(1538,25502244924),(1539,1711493216954122300),(1540,229254953181269),(1541,118211393142943),(1542,25502122043),(1543,25635987503),(1544,262463237744553761983627837444),(1545,13134568224769045602309),(1546,1098981675453816980),(1547,130881457447797740938911782),(1548,11437229051170506792998),(1549,25502244956),(1550,14020966698481915109408),(1551,208913383825467),(1552,1603340847884836932),(1553,25636462686),(1554,13208332681418627137543),(1555,208913987674157),(1556,175926223003680),(1557,9002898420463094104198),(1558,10920657160112907026437),(1559,8412679160296561352741),(1560,127008023158985),(1561,195720251220036),(1562,9003020034147855515796),(1563,579421832775745762476176982148),(1564,9187383869000824160409),(1565,981902380337037398),(1566,25502916700),(1567,436900847075991584),(1568,118211594494087),(1569,1724914395572043808),(1570,423374103261970464),(1571,117108257218696),(1572,208913383563285),(1573,262470492037476332790507159556),(1574,13208868674098198011942),(1575,7768425352015874300990411751727170),(1576,1612349146650796070),(1577,210562987049025),(1578,2941239),(1579,46733606707231),(1580,495430047562637350),(1581,14942340134597927993410),(1582,14610298741271156064322),(1583,73752740119739232385859780),(1584,25703448636),(1585,15385399764537832022084),(1586,77379074744117759553290256),(1587,56628540252207),(1588,13614134027244725207072),(1589,14899929235),(1590,127008492937417),(1591,11363649242107862130708),(1592,70126220951332925597876358),(1593,1044949476249747589),(1594,27985092668),(1595,1035943925054242950),(1596,29319919527918515347783700),(1597,14056914439506230026281),(1598,1031445275377049801),(1599,495449291633688608),(1600,463924094242095136),(1601,4058707070318423572511),(1602,1612345298226176073),(1603,16040730798),(1604,3726679198787327926313),(1605,208913383727149),(1606,1117012568382750917),(1607,869295345343258793),(1608,208914457567285),(1609,16846110911),(1610,27985223740),(1611,1121513419298078868),(1612,905323041642455173),(1613,6198858197875379290152),(1614,115154169269927495758020628),(1615,32644723786275776572653588),(1616,119859452272786),(1617,1035941177416278153),(1618,70126147096801536703266948),(1619,29319919527919614859411478),(1620,14056855885013754445856),(1621,824256598612541575),(1622,208913987805237),(1623,3726683706234910548021),(1624,51682751266869),(1625,53332622688309),(1626,720660062952104069),(1627,118210789040294),(1628,63778253305456582278062212),(1629,16711983305),(1630,1035950523265114246),(1631,1035946125889699974),(1632,130305819279501),(1633,87421443252359),(1634,1612345298024783945),(1635,87971199066247),(1636,486445391115157521),(1637,1049447026616762533),(1638,64683729892291172672798752),(1639,1157531219791126676),(1640,1387155418836803634),(1641,1071984270166999111),(1642,17614096571487847391846150224063021060),(1643,73752887527039391577047172),(1644,959370086871089300),(1645,9187550532977523703905),(1646,100617260753055),(1647,14430150854),(1648,12752183335),(1649,1121527164602982497),(1650,1153058410180960485),(1651,25636356175),(1652,1098999269787607236),(1653,31133566480230643780583444),(1654,7822338331541218001049),(1655,24092983358),(1656,12544240884268099248148),(1657,1603340847884836900),(1658,1387141674270367764),(1659,55529699713065),(1660,1031441426750709908),(1661,1098999269653364869),(1662,1121517267790217349),(1663,1400676115538296870),(1664,9187491980684071280793),(1665,1878051627853299780),(1666,28991782972),(1667,9187528000683587739782),(1668,990909029500002437),(1669,3800308532600855928868),(1670,12282282131),(1671,1031441426146336915),(1672,3579082729299630284831),(1673,1121523316177100897),(1674,1657381294231330864),(1675,28991873086),(1676,46733606764576),(1677,110511657263239),(1678,1031427680908943508),(1679,3984951630217771130921),(1680,136904701288617),(1681,227054990139423),(1682,77379554490082365961142431),(1683,454910296507981865),(1684,106113543643284),(1685,8043649699386536173714),(1686,53332622712864),(1687,1031423832416788613),(1688,110512261243028),(1689,27649679420),(1690,454917443937599538),(1691,169334790332466),(1692,129196978855975),(1693,195719848542244),(1695,14430126287),(1696,123708011389076),(1697,761196308224704657),(1698,761195758468890769),(1699,1098995421161300116),(1700,27716804670),(1701,12282380351),(1702,19647332235249081641074710),(1703,10920927384338698674184),(1704,1121499673456427156),(1705,73753182900152593737392292),(1706,1013427027905642644),(1707,8597151127729539006632),(1708,8560329692229227577479),(1710,3579082729299831758903),(1711,56631627333680),(1712,136904768733399),(1713,436900847075967007),(1714,53332018708511),(1715,1013402835562471559),(1716,1387144423049437204),(1717,169328482099220),(1718,1031445275242733716),(1719,8449599694788474871961),(1720,968373436022988947),(1721,25502253121),(1722,968374535937269895),(1723,8301994206003068993669),(1724,10921530929918201167910),(1725,1098994319703179412),(1726,15906472125),(1727,8560226109437932544153),(1728,7674750867053080682629),(1730,17181909173),(1731,9445602264933595340953),(1732,1657385140911349777),(1733,8301994210403799998597),(1735,269902968419197943425664499758),(1736,1067469673342738564),(1737,136904231616693),(1738,17181909221),(1739,140754200338633),(1740,8783305930102883478211016738119700),(1741,196825936879717),(1742,10957829906074121445417),(1743,68916630855267512113897604),(1744,186922681647172),(1746,1441187618443624479),(1747,1013420428419653785),(1748,12101960384210354700361),(1749,1441187619047645232),(1750,122060220588198),(1751,15089914069593136472110),(1752,134702926586022),(1756,118211594215559),(1757,1035941177416278183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213c6c28cf71041 0x161c456880702aa 0xa544104313862a 0x18b418943dd9072) (w 0x149a189c1550a36 0x149e33386690d2a 0xa540c88a911041 0xbbc17a8839055e)) (q (w 0x25fe4038155109e 0x27a44ec8da90941 0x13ac27986931136 0x22b44bf86ed064e) (w 0xc4c44084390a4e 0x55442788070496 0x1c6c0fb86448a4f 0x1dcc2dc889b0cba))) (q (q (w 0x213c403824b1166 0xc4c440843902aa 0x7dc2bd852683ef 0x5544278139062a) (w 0xca44a48afc83ef 0x20e414a882105b2 0x16e44c282ef05ea 0x201c0aa884f0496)) (q (w 0xbbc1ee43139166 0xc6c6af8a4d04ae 0x554427824b1166 0x23943e543dd900e) (w 0xc8417781c68a4f 0x2d4c39e86990cd2 0x554427824b03da 0x153a0e3c8ad100e)))) (q (q (q (w 0xa6e46486fd0536 0x183c322ca5714a9 0x1c6e4f38afc8ddb 0x2cba3e5c31b17f1) (w 0x23964598d5f1a72 0xc9c190810d0c1d 0x1d2c3a1869911ae 0x1ad24bfc2f5128e)) (q (w 0x7b40e388db00a2 0x201c0aa884f0496 0x39a0e3c791115a 0x1c543b68cc30faa) (w 0x169c510888f06b6 0x1ecc0a08881115a 0x71c41c897f0a02 0x169c12583150b02))) (q (q (w 0x22b43c88cf71042 0x213c40381f7114a 0xc745a941ed82aa 0xf742dc8d5f18f6) (w 0x213c12581ed1166 0x22b42d3880702aa 0x50438c877e83db 0x258c21a85d6863b)) (q (w 0x1a5416682db0e2e 0x21ac2ca832711b6 0x1ecc27e812d0b4e 0x13ac2e085bf063a) (w 0x20e417a897f1346 0x1fa42c08881038e 0x169c3c8824b062a 0x201c0fb88a5115a))))) (q (q (q (q (w 0x226c4728155109e 0x554427824b03da 0x177a0e3c8ad100e 0x1c6c3a285d90e12) (w 0x7b61c285b915fa 0x330c0db8d0d0d75 0x1c6402886af0eda 0x14043d9814111fe)) (q (w 0xe1459a883903da 0x6ec435859503e6 0x6646bc41f39166 0x2d7c35d43dd8376) (w 0x20e43e180eb0e32 0x4a43a5866907ba 0x213c125831315fa 0x22cc2c3880702aa))) (q (q (w 0x1e440e383150af6 0x4a467685608627 0xbd468589a902ca 0x92c2d0859d07a6) (w 0xf4c50b883887a7 0xf6418984eb0c66 0x17d44038155109e 0x71c2bd88b30b0e)) (q (w 0x226a189c791062a 0x213c125831303e6 0x22943c8880702aa 0x161c440857b03ee) (w 0x9fa0aac315038e 0x2f845a941c782da 0x19644a4832083e7 0xc4e02583a683ef)))) (q (q (q (w 0xc562a1816d1a75 0x2ea21e9c35b08e9 0x235c4dc43d98322 0x1656132827e87bb) (w 0x167627b85c30c39 0xe1422e84fb0925 0x5bc1b085528b43 0x1aee178861e82df)) (q (w 0x258a3b6c4d90c1d 0x65c31b479185a6 0x92c19047b38cda 0x1fa6253860e8fab) (w 0x258c403c2d10c21 0x20e617683389043 0x213e30783e50b9d 0x1db2207c40f0761))) (q (q (w 0x102c207486b8b4e 0xbdc178866e881f 0xa1c0b3875e9103 0x226e2f28940911f) (w 0x15ba0aac1551171 0x239c57e48a58322 0x22ce0cc8b28915b 0x15a245cc0e10c6d)) (q (w 0x3a246dc2210446 0x130c1e548e5819e 0x28240de827e8987 0x1a6453886470642) (w 0x25261318a7c837b 0x247a4bfc4390a41 0x1774513491f86b6 0x2616323892119a2)))))) (q (q (q (q (q (w 0xc824ecc0c50c6d 0xb7459341098212 0x124c208861c93cf 0x16cc3084a1789fe) (w 0x2a4617a861e949b 0x2ca616a8171050d 0x1842526c2db1499 0x6cc2bb4ced859a)) (q (w 0xc240af81f89a17 0x55415582ad060a 0x34ee06084d69a73 0x1d3a616c0171859) (w 0x173a69ec1410296 0xf2a204c4090822 0xbec310435786ae 0x98c0b385628823))) (q (q (w 0x56c38f4d5b82da 0x91411e866c82b7 0x165616885949af3 0x8421abc35708e1) (w 0xa1a016c561005a 0x15ba108c16705be 0x16e40ad4d838332 0x34ee05d8d3a82b7)) (q (w 0x7e25f1c0dd17c5 0x55404441f982aa 0xc1e0aa83068113 0x1cd2500c1551401) (w 0x554509473582aa 0x27c60aa89f09427 0x822529c15514a5 0x5545e2420982aa)))) (q (q (q (w 0x2bd60aa8af4978b 0x2192004c1550011 0x554129486582aa 0x3e0aa800e84a7) (w 0x22a009c1550025 0x55461b408b82aa 0x17a60aa85e8986f 0x300a431c15510c5)) (q (w 0x55453a4c0382aa 0x5560aa81a694eb 0x38e04180a901c5 0x1dc20d3ca530515) (w 0x36364848789028e 0x1c826d1c0090e59 0x1bc47f4da9818e 0x4c0078da29b67))) (q (q (w 0x5fc1288a529b47 0x36d60a3833c84a3 0x36de00480130ddd 0x2446dec2c10249) (w 0xb2c16a866e8123 0xb561c384968597 0x125e0b0815d0521 0xb526dfc0c30ef1)) (q (w 0x169c2aa42d581c2 0x370e0a3879c9b83 0x37162fe817f14d5 0xc3e188830f03f1) (w 0x1d62071c0c501c5 0x23c0274311887e 0x9d4478404f834a 0x36de0078db6834b))))) (q (q (q (q (w 0x23c2182c30503f1 0x370c4184dc784da 0x2b605681229b87 0x48e69d863d06ad) (w 0x209c2c5886303c5 0x2ec091435782fe 0x6ac0e740bb8182 0xabc19c80e50346)) (q (w 0x95418341238616 0xc120e7cd870682 0x75419c42558612 0xd7466a41d58516) (w 0xd762e0861e860b 0x77a66ac0690de9 0xc820d6c1ad0afe 0x17042e84d3b981e))) (q (q (w 0x2f40628c109b0f 0xe1446884929b93 0x372e13b8dbe91a3 0x2d1a1a5c34b0d7d) (w 0x1afe5e584d905c6 0x28140e6826d1021 0x1ed43cd85f914b2 0x1fb20e6c31909ce)) (q (w 0x20460ae87bd140a 0x1eac5a3c5f91425 0x20440e688a71032 0x24f452a88129b9b) (w 0x160c59f85769b9f 0x37465908574967f 0x1eb41648b110f49 0x2d4147895f02ca)))) (q (q (q (w 0x1e6c2fc8a0504da 0x2d1c3c94dd38f6a 0x37344088dd31b7e 0x2d1e05b84f30a02) (w 0x2a2248cc9190db9 0xb3449d4dcd887e 0x28fc2e286e70152 0x115c4c38a9f194e)) (q (w 0x24ee324838d099a 0x220c1ad8a9311a1 0x115c6e388b51a62 0x2d1c3c980b5115e) (w 0x17e45e240b5816e 0x2d418c80b71022 0x4a45178778816b 0x2dc40e88551276))) (q (q (w 0xeea468c649101e 0xdfc46885830356 0x160c40e43bb8c92 0x2dc5da81cc8c93) (w 0xeec40c41cd9b7e 0x2d1c05a8823039a 0x73652b89c8816b 0x5e40d343bb94aa)) (q (w 0x21441368d39174e 0x34e45e241a7816e 0x17e4468c26d152e 0x69e05b8811034e) (w 0x24ee2798d411031 0x313c097892f17d5 0xc2c310879b0e92 0x17d4155881b05de))))))) (q (q (q (q (q (q (w 0x295e267880f0bce 0x1d5c549c2c91509 0x48e6a2813f0246 0xe04490868d0175) (w 0x329c3738103007e 0x4bc2918a3f121a 0x203c05b81230f36 0x257c4098457099e)) (q (w 0x24ec6a0881914ae 0x69c411880d1b7e 0x323c5294103816e 0x2d605a81028247) (w 0x2bea081c2f90f69 0x243622b81a785ba 0x2c042b7493b816a 0x2a7e2dc865914af))) (q (q (w 0x30f46e289c9115d 0x136457f86cb0e76 0x9b40914b4788ae 0x115c1648afa8247) (w 0x2c453681f897d7 0x371439081790a92 0x83c5f5872f0c1a 0x2e9c14a8dc70bf2)) (q (w 0x2d1c15681a902be 0x5e43064a6d84da 0x57c53681231a72 0x9b449d8b47055a) (w 0x150452d460d816a 0x169c540456d8ada 0x17d440d84d914db 0x18142c48a72968f)))) (q (q (q (w 0x21643f246058c4e 0x2a0447386051032 0x115c26c8aff0d86 0x115c5a384bb1046) (w 0x183449d880d1046 0x344c40e40b5816a 0x2d4a302cafd0c3a 0x1914309460d91f2)) (q (w 0x24ee16e864589b2 0x31225a3c4d90775 0x230c65386d111ae 0x115c27984cd162a) (w 0x1e4c698888297d7 0x115c0d3893b016e 0x39c05b8a6c991f 0x214426c8793027e))) (q (q (w 0x115c47987b5191e 0x1f02647c0b51076 0x220a689c4470896 0x143c3e04d319b4e) (w 0x24e07a80929b8f 0x188207ac06110e5 0xbd457184f3189e 0x2ea571c139099e)) (q (w 0x7fc49e82d509f6 0x1cdc69888cf082a 0x184c3da80c10e62 0xb2422b88f3034e) (w 0x220a060c83b01f2 0x22d42d288fd0f9a 0x18439d81ad0c32 0x2b7443986cb05ba))))) (q (q (q (q (w 0x30468e80b7019a 0x22bc0bf845706f6 0x30645384d90f26 0x2de4072806910e5) (w 0x5041bd86c703ff 0x30406f87b50f26 0x22bc41d8457114e 0x1dbc21f89fe8183)) (q (w 0x2b723e6c4cd1a8a 0xb7409c87cd15ce 0x2fac06f87b50f26 0x20ec22b80c1099a) (w 0x2ea060cc8f016a 0x1cdc467893d05aa 0xb243098afb0e62 0x2ee26c84571a3a))) (q (q (w 0x169445a8b851aa5 0x2bec54088fd0592 0x13fc27d80bb016e 0x1ed469884d90156) (w 0x5fc2fe845711e6 0x2ec5f588a68177 0x2d441d80f90f26 0x2c5a05dcc8f115e)) (q (w 0x22d44418191070a 0x6b44cc835703b6 0x2b7443986c300c2 0x4fc1bd81ff019a) (w 0x2ec06f87b50f26 0x304428882710c6 0x2d43f6883b08ae 0x2ee64788af02fe)))) (q (q (q (w 0x2092060c37f0931 0x17e422b893b1616 0x115c5a341ff9056 0x12661388cd485ab) (w 0x2a043d280b709cd 0xb5453088f309b2 0x2d40ff854b08ae 0x13344cd41ff8176)) (q (w 0x20c42668c630dce 0x152c05a882b14ce 0x13346ae47cd83fe 0x2de424c80e491fb) (w 0x298454044998522 0x115c24c8add816e 0x126609f854b0bf2 0x3943b08a9303a9))) (q (q (w 0xc1c56e813f1a8a 0x210424c815d02f2 0x1e9426784f315c6 0x115c47982d510f2) (w 0x152c05d80b501f2 0x16d20eac7cd03fe 0x157c2ad81ff87fa 0x156c10a81fe8933)) (q (w 0x17e468e8b8b0abe 0x15b20ffc17f0b12 0x77c41a8191070a 0x1b0c0308999035a) (w 0x2dc0668aff0e4a 0x5fc1bd84d903fe 0x115c41588330b12 0x352439841ad8bf2)))))) (q (q (q (q (q (w 0x212430982f50adb 0x29643038bf50c4e 0x23f444f47cd8bf2 0x21ec26c87cd1527) (w 0x1f3614581ff0592 0x18447981a71215 0x156a56ec4570de6 0x2962571c55f1b22)) (q (w 0x2b9e28d8add0b12 0x942549ca9310f5 0x78c5c289090666 0x69c0308a5b108e) (w 0x9463ed872b09b2 0x1840278a531081 0xdfc0b18b85034e 0x297c52d86f50f4a))) (q (q (w 0x23cc12884cd11fa 0x2b9c549858908ae 0x1f3405b80c7019a 0x2ec0ea81ad0bf2) (w 0x31c56e404f816a 0x1eb40a080e7016e 0x5f4549851b11e6 0x2d40d6804f02fe)) (q (w 0x17e44af81d50176 0x1a6438e404f8176 0x103c00b84d6835b 0x1b2c51b83b514aa) (w 0x1be438088cf0d66 0x1b3c2a980dd01c2 0x115c2a1838519d6 0x4d43b341d586b6)))) (q (q (q (w 0xcce3888d8884a3 0x34d218fc24f063d 0xb24130878d0a86 0x1b0a207c28b0522) (w 0xd6c1c28475134a 0x2dc3c6878308ae 0x2ec2fc8457081e 0x103e027878b009e)) (q (w 0x189c415893b1049 0x135e2fc85830c06 0xb243c184570c89 0x334c1da45538516) (w 0x5d430f80190b6e 0x196c10285411256 0x2d4c2a784d5098a 0x169c6e089c9098e))) (q (q (w 0x1bfc39d841506b6 0x1b2436588e71532 0x115c1ad84750d86 0x160c05a80f90376) (w 0x69c42040198176 0x135c2a980b70032 0x189c02780b508ae 0x103c2fc85830c06)) (q (w 0x66027878b0176 0x20d40bac5b91179 0x1e220d3c82b1062 0x160c0d3878311fa) (w 0x2d400c81a78c12 0x6602780bb0bf2 0x361a0eac1d50f19 0x239c389840f981e))))) (q (q (q (q (w 0x232c26a8913176e 0xbd416682db0df2 0x169c5888dc11192 0x180c313835b0efa) (w 0x2d407c81d50b06 0x1dec02780bb0bf2 0x640b2804f016a 0x196200cc04f0f06)) (q (w 0x1e2a0eac6dd13ca 0x69a00cc04f0032 0x6405d85f9016a 0xcc6c84019809e) (w 0x1822019c55f0ab6 0x17e400c804f8b12 0x67c34340198176 0x17e44af419f871a))) (q (q (w 0x11d62d68d8e834f 0x6605d81a70031 0x10f4076814b0ead 0x2d2c5478051016e) (w 0x207442a85431646 0x299440d881308ae 0xb1449d880c8177 0x20642d380bb0b06)) (q (w 0x206c409882308ae 0x2d4405877911fa 0x39a05dc0191026 0x384182892117d2) (w 0x13ec3a1814101ba 0x19643cd81d509fe 0x215447982f50e36 0xb145b2880d103a)))) (q (q (q (w 0x7562c4881308ae 0x1de40ea88fd1031 0x204c05a880b01f2 0x2ee00c88230176) (w 0x1e6c0a086c7145d 0x115c162880d11e6 0x30fc40641d58b1a 0x1e6c07589010252)) (q (w 0x131e26684f311e6 0x20620e6c1cd08e1 0x208c03981d5098e 0x2ec00c80b51016) (w 0x2ee0d68326816b 0x6600c80b50ef1 0x28da05ac37713e1 0x13fc1c0894713ca))) (q (q (w 0xdde576801883ab 0x361a1c0c2f71a75 0x173464844c7847e 0x184c50e88c289af) (w 0x2a2a2a9c4cd09e6 0x24c419445cd8d5a 0x33bc5d446038a52 0x196e58e834e8c8b)) (q (w 0x6e233dc67b19a1 0x8960f181df044a 0x258a343cd030e85 0x2a02363c4d5098a) (w 0x133422b87e50b96 0x248447386e70a42 0x133422b84730d86 0x1b3e1978ab48b97)))))))) (q (q (q (q (q (q (q (w 0x2f2a2e5c4f30b95 0x20ea33dc2630cf6 0x248c29046dd9736 0x172c453471b88e6) (w 0x1f362c1860a8e3b 0x28ca464c31b1909 0x13cc58a49138b12 0xcb65a4832c9247)) (q (w 0x227a498c4cd0775 0x17bc2bc493b858a 0x27965808974934b 0x25d250ec43f0ba9) (w 0x2c846714a2f85f2 0x28de0b58d5a9467 0x25f22b1c16b0ac5 0x161c419497d8876))) (q (q (w 0x108c6384a559056 0x39c0318da88847 0x260252dcc9901d6 0xd1418249818bb6) (w 0x191c37f8740860b 0x223a1a2c6cd0d92 0x16dc66d47418c8e 0x51e0a3879894bf)) (q (w 0x21ca547c13718f1 0x6242af4a9380c6 0x1cc4ca4add86de 0x2b9e3ba87cf132b) (w 0x2bf257fc6e70a41 0x1e403b4b158e96 0x37442bb40778222 0x2400786f480f3)))) (q (q (q (w 0x133c63c4b178026 0x2d2e2878d249647 0x3112549c06b1525 0xc3c6704b7985ea) (w 0xc3c1554b9b8386 0x2d065a08cf297d3 0x29c04f822904b5 0xc3e18787348453)) (q (w 0x25d239ac2f90f39 0x2c8a341cb590d06 0x11424bac4f308ae 0x278c45844518c8e) (w 0x278e2cc859b16da 0xc8253bc05514ed 0x59c13f4b23835a 0x2f1e1778bc696db))) (q (q (w 0xa025f5c9150641 0x303e13182f5126a 0x330261fc05f10e5 0x9b469744038806) (w 0x318e2fa8ce4989f 0x21ba56ec5fd15b9 0x20c02e43498692 0x198e1a3866280bb)) (q (w 0x284a049c00b0125 0x13641d7486f892e 0xc76286831c991f 0x2421a3c3470721) (w 0x4fc0e740918016 0xe462cb8474839f 0x2f120cfc0e1033d 0x5b401d4475892e))))) (q (q (q (q (w 0x2f161718c748077 0x13a2048c3d70121 0x16462544e98282 0xb5c6074c4b886a) (w 0x2664333803a9983 0x334e2848dc68077 0x198a66ac063078d 0x2eda331c5bf0b72)) (q (w 0x305c3614435886a 0x312c1da4c178d9a 0x6c458443b18762 0x42419341b1873a) (w 0xe760cc8b968213 0x3b25cbc0c31015 0x1c2c31845358a6a 0x18c636c86d514e2))) (q (q (w 0x1d4a36ac5ef0555 0x5ce594828702e6 0x14e236cc97b1479 0x19343374753888e) (w 0x28f601884808c9b 0x28a594c375155a 0x2b1418740a384a6 0x143c0468124861f)) (q (w 0x151c2be89ce811b 0x338616b8c449897 0x19ba113c22703f1 0x2c22167c2cf05be) (w 0x160456442df9ba2 0x33ae2f882b099cb 0xf7c00780130699 0x54a681c37506e2)))) (q (q (q (w 0x3e4131816d02ce 0xa404f4153852e 0x1aa204fc379005e 0x93c3aa445f88be) (w 0x53407546a98496 0x324067872a9a3b 0x97e583825e9a4b 0x3d2697ccf51075)) (q (w 0x3845fe40f580d2 0x1884247815a97fb 0x18ec17d861f0542 0x98c5fe88e7146e) (w 0x2e405f863a82b7 0x72433a8286891f 0x3ac0738051016e 0xb3e24782ce8393))) (q (q (w 0x3082247c935038d 0x5e4146467586aa 0xa8c2ec8cfe82f3 0x19541434935948a) (w 0x33fe0cc8bc2948b 0xc9a1efc3df06a1 0x149c310423b8476 0x149e18080df11c6)) (q (w 0x1e6211dc2f70475 0x2dac3de48e3825e 0x149e280852696d7 0x240a509c0d11425) (w 0xd1a2ddc5bb0716 0xd1e2498495007e 0x164a24ac57d0791 0x15762b0855d0a8e)))))) (q (q (q (q (q (w 0xf222c9c5b9170d 0x34c61b580730b16 0x159a45cc0dd1171 0x273a246c5d9091a) (w 0x241a849cf8b16 0x51e0a387f29a6b 0x14e269dc4eb03d9 0x33c6524d458296)) (q (w 0x356e06987289aa7 0x2664579829d0add 0x26962e489a4853b 0x2bce0c483750ac1) (w 0x13cc42581ed1081 0x33fc62a86d29abb 0xbd43f84c558332 0x1b161ad86c499ff))) (q (q (w 0x23926c3cdbb055d 0x9d43718d8f80d6 0x34c5d14d918556 0x36ee231849a9b53) (w 0x49a6e3c3b30939 0x188a093c3d7084a 0xabc6d682ef09d6 0x1c1c60488a29ba3)) (q (w 0x15ac29788ab111a 0x22c438c8cbb1b22 0x10842b886e3074e 0x127424f8db906fe) (w 0x17c413a86070c12 0x166c2cc82ab0bce 0xd6c4464d918322 0x22ac43f84631866)))) (q (q (q (w 0x22c45b28b2d16c2 0x232c2cd86010dae 0x18062cc86230e86 0x22ac40f82e316a5) (w 0x235c3008b6314b2 0x6442cc86230e86 0x18066c882a705de 0x15c44588cef0ad5)) (q (w 0x12741bf85e50c12 0x166430084eb0942 0x364417781910b36 0x36e42108d068ad7) (w 0x17946ab849d093e 0xa9c2b586070c16 0xb8c60242a79b22 0x207c6e8874311ae))) (q (q (w 0x166415382ad04da 0x126a153c837116e 0xa9c3c7456b8bca 0x275c23942a79132) (w 0x180653d8cfc8b37 0x253a311c5810ae5 0xbbc65946d78b4e 0x134c1718a3e929f)) (q (w 0x4ce16b813294f7 0xb7409c84d31549 0x1ece0c987b2980b 0x20c31b84c90d71) (w 0x1cf426b861e8d73 0x303c339864711ce 0x11fa26bc2630502 0x1d4a619c4811aa6))))) (q (q (q (q (w 0x107c29c47538a1e 0x9b4156441f8a1e 0x36460d480d91aa7 0x28d26e9c9b9110d) (w 0x375616b81350d1e 0x1c5c4e08b750ba9 0x93c21f83250d2a 0x1a5616b88870272)) (q (w 0x210c3b189990665 0x2224480813d1752 0x16240e9871916ea 0x257c30486f710ea) (w 0x25c40c885e704ea 0x270444582af0556 0xccc17786948667 0x1d8c480884311fe))) (q (q (w 0x36443528815027a 0x2ce2199c0eb01d2 0x2d8c40a888905b2 0x210c0c881d314b2) (w 0x1bdc13a8be5055a 0x222c199806900c2 0x1d1c5ee43339382 0x2d8c4448bc30e16)) (q (w 0x22140c881d305de 0x1f0c44582ad0556 0x1bdc43a81a504ea 0x1e9c034807300c2) (w 0x67432241a58666 0x1340da419d85fe 0x185a322c5750ae6 0x30c26c82810cee)))) (q (q (q (w 0x2b645e5461785c6 0x8b45b346958186 0x1ee326807a92e3 0x19360b081630be5) (w 0x308256cc3930935 0xd6c6104b639196 0x2b662858ad896cf 0x145a5e1c5ed0af1)) (q (w 0x12ce250849f0966 0x364616d82cd176d 0x2b5c3a18a6f0e89 0x169c2a18afd0b72) (w 0x1d5c037881294df 0x7ac0f8825c9baf 0x9761708b6c83e3 0x2db62f385f11a8d))) (q (q (w 0x70c1f2820512c5 0x136c4b142058bae 0x81610282451bb3 0x126a6edc5f10935) (w 0x7ca6eec34f06a2 0x10dc2d441f385ea 0x377e096894a8b53 0x139c1568b370d49)) (q (w 0x92c6ef87a70282 0x23244444de184da 0x222c6f087fb0b12 0x2326586884314b2) (w 0x1cf45e3cbc70529 0x2d943fd824b180e 0x210c16e8a590b06 0x169c63d4de1961a))))))) (q (q (q (q (q (q (w 0x257c4448c070ff6 0x2dd446488750b0e 0xb7452c8de11116 0x23262fc8b0d1086) (w 0x1a94592852f166d 0x23244428475055a 0x17e41368b0d1b0a 0x106c12d80889193)) (q (w 0x145c5838151079a 0x2cdc234832f023a 0x2c946dc8b5f0352 0xa542fc86070d4a) (w 0x234413682ad174e 0x23242fc87d3110a 0x17e43e988d08113 0x22242c38874823b))) (q (q (w 0x4a42798abd0ee6 0x6440d98b371116 0x1a9414a82ad05de 0x221c1368a59023a) (w 0x32ca044c0891192 0x231c444411d89f2 0x96e2bd855e82a3 0x1a964dc88e90fc9)) (q (w 0x1fec04488c71029 0x1dce2bd88890b06 0x1872464c4d31701 0xbbc47386d514be) (w 0x20544dc8cb30e62 0x1b5627987730112 0x25b4304851512ed 0x1b563b986d5110a)))) (q (q (q (w 0x222467b89c10ff5 0x221c1628b651086 0x1dcc04488150daa 0x1dce17787d08dab) (w 0x1f464dc88e915f9 0x22440a896d89f2 0x37524bbc6d51116 0x2dd417c861f11ce)) (q (w 0x1d8c36a8089102a 0x25dc44389910296 0x22120d2c1a501d6 0x1f4c275850112a2) (w 0x189c6d2884292a3 0x374a4bbc65d110e 0x25dc12588430c4e 0x17d465d860710ea))) (q (q (w 0x222434c88d70e2e 0x29bc3a587430e8e 0x1fec044881515fa 0x6944a88b751116) (w 0x92c64141a58daa 0x18b46ca888892a3 0x22440a831919ee 0xabc02286f692ef)) (q (w 0xc2c48082750e32 0x6943d38be5027e 0x9d459b86f694bf 0xbbc01282ab055e) (w 0x7dc27388ff0282 0x92c36a888b12ee 0x6943d383330ff6 0x205452f884305b2))))) (q (q (q (q (w 0x92c0fb40898112 0xcce0448784834b 0x9b4091817904a9 0x209c2c74123852a) (w 0x5e60ed81df10c6 0x5840f485f905d5 0x1f7a175c1f502ba 0x15ec24c458f8b12)) (q (w 0x7a467b87df0bea 0x5da24cc16302ba 0x1e43f146d58f92 0x5dc0f7816302be) (w 0x1f2452c872d135a 0x3400380110e42 0x160c24c86ee8f93 0x1c00886d50fc6))) (q (q (w 0xbac3de4499801a 0x4439087c90932 0xbae4d6800d000e 0x7bc0af8a331611) (w 0x2cfc2c189948933 0x1b560b1815f001a 0x1fb216fc57b05bd 0x112c29c42eb85d6)) (q (w 0x5740b08a7e8f93 0x18cc65e849e92ef 0x351c1bc499588c6 0x276605e89d886f3) (w 0x26e2519c3bd074d 0x39c1318d370cee 0x2d643774a5f8eea 0x19cc17781d911a6)))) (q (q (q (w 0xbb469b833d0682 0x297c3ed8627058a 0x7a43f680e701d6 0x7d400680070022) (w 0x1e5c09f826304ee 0x2b9a0ecc2eb0eea 0x1f6a176c3ab0b1a 0xbac0a68a5f938e)) (q (w 0x10e450d4abd8eea 0xbb437a8ae7899a 0x2c1e008800d000e 0x1440368b890029) (w 0x2c2600680070022 0x135402b80530691 0x541e984791712 0x76c0768259016e))) (q (q (w 0x1c0435986cb1612 0x1bcc2d3835b16ce 0x2c1c3ed86271226 0x57417686f5157a) (w 0x76417587e702be 0x1dd40068011000e 0x189c51587da802b 0x1bca029c2eb0c0e)) (q (w 0x66402985f5043e 0x1c00880150dde 0x560ec8263001a 0x181c175862714bd) (w 0x4400a86f70bee 0x21cc0ec800d000e 0x26b40068011000e 0x16d41e885a2802b)))))) (q (q (q (q (q (w 0x11543ef85610c9a 0x11e42398cf106aa 0x7a45ec8737127a 0x17e40fa816302ba) (w 0x2dac3e980b709b2 0x1fb42fc829114fe 0x543de81610eea 0x95c379405382ba)) (q (w 0x1cc44cc89ad1976 0x1f3c17686ef17b2 0x1fb42fc8b6b00a6 0x543de8a7f0fa6) (w 0x3400381610022 0x2f6200ac77502ba 0x1f4c5b5861d11d2 0x5843de8a7f0bf2))) (q (q (w 0x20e2029c77502ba 0x1e5c2ea813f0472 0x22b418082ef0e22 0x14c13b89ad0d06) (w 0x7a417686ef0862 0x7d400680070022 0x170c3e782eb0eea 0x44439801509ee)) (q (w 0x3002029c00d000e 0x17d42c4855b0b4a 0x360c48187b90fbe 0x187202bc16302ba) (w 0x26b402b870b0e8e 0xe0c2e184f70fda 0x14e00a8053085a 0x360c481858f0f71)))) (q (q (q (w 0x13fc250872280af 0x34003801109d6 0xb140ab805683b3 0x7642e1838305d6) (w 0x3420383ab074e 0x5402987db0aca 0xb2459c4015935a 0x7443de85f916d6)) (q (w 0x1bbc37985a70332 0x543e782ed1b2e 0x1c0088627135a 0x14c3ed82eb001a) (w 0x34003801110e6 0x14e05d865c802b 0x1c9a02bcc5b1101 0x231c39640bb802a))) (q (q (w 0x1bbc0ae816114fe 0x586008800d000e 0x76626686c515fd 0x1b5437981610fa6) (w 0x3400380110932 0x1f8c3ba848b0872 0x1c0088873002a 0x2d943f14161801a)) (q (w 0x7620f4c7ed002a 0x12bc4e241d98872 0x17dc32685a307a2 0x1bcc0ec86f708c6) (w 0x58439187ed03d2 0x7d400680070022 0x18cc39141618756 0x34003801109e6))))) (q (q (q (q (w 0x187a0b0c16109d6 0x2d543f141f585f6 0x23ec4c48a8b0b6e 0x133436285a70d5a) (w 0x1bcc21c816302be 0x1f4c00680070022 0xbfc1c8416182c2 0x44003887285db)) (q (w 0x7a40b04383801a 0x1f8c2c0807882c3 0x7bc0b1815f002a 0x57e2dc87dc80f3) (w 0x58e2b4838f0acd 0x183a0f4c4d30c29 0xec33c41ef8982 0xe0a01dc2630ce6))) (q (q (w 0x5860b087cf00f2 0x1cb21c1c6271235 0xd6c30385f916ba 0x1bd43138b030fa6) (w 0x5843ed85a700f2 0x3400380110de6 0xb142c187e280f3 0x1f6c03c87b9002a)) (q (w 0x1c05d407982c2 0x318c05dc011001a 0x5843ed862700f2 0x5861fa853a80f3) (w 0x169c2dc860d0ba1 0x1e603c82ea871f 0x14ea24cc4dd0a75 0x1e443944af8c56)))) (q (q (q (w 0x1e0068011000e 0x3532006c12d0f45 0x153a03cc26305b2 0xd3c24f458f875a) (w 0x193600385a386a2 0x1722359ccc512c5 0x1b562bb85730462 0x1c061368a531aa1)) (q (w 0x37723cbca711629 0x17fc23f47cf89d6 0x1f762c08c708fa7 0xcb61ad84d90659) (w 0x1f7e2c385f513e1 0xf3c1a6835310e6 0x231c37947e3800e 0xf541ed8b170fc6))) (q (q (w 0x1ca23f1c007079e 0x1f042c683c500e6 0xd3c1a687e30dde 0xf3c1ea83db162e) (w 0x2df439447e3800e 0x1b8c00c86f70e53 0x30ec1a8834d0fcf 0xf3c1ea83db0c9a)) (q (w 0x20e63f1872d000e 0x1ca61a8834d0e51 0x266412b87dd0e4d 0xd3c14b89c90e62) (w 0x1f7c37988390dde 0xf541ed8b170f82 0xd4c003834d079e 0x9b415f85f29227))))))))) (q (q (q (q (q (q (q (q (w 0x1f043ef89130e4a 0x2c5c1a8834d06a6 0x1c1e783d507b6 0xafe41c87e30e5a) (w 0x11fc3efc4d90ded 0x1c1a68351097a 0x17e443942bf857e 0xafe3f1872d057e)) (q (w 0x27c23f1c5830da9 0x9dc3f348398b12 0x193461d834d06a2 0x1c1ed83cf07aa) (w 0x244e64982aa8fcf 0x244a394c0070e51 0xd4413685f307b6 0x244e2fc8353000e))) (q (q (w 0x16942d38a5d0d35 0x115c26c86ec935b 0x31c42bd86f30ddb 0x1f9c489834f06a6) (w 0x1ca437b834d135a 0xf3c1ea864d1876 0x26b615f800707b6 0xec23efc7290fbd)) (q (w 0x38406e83050d62 0x2c6427f84fb08ae 0xe140cc87df03da 0x244c39289ad0e4e) (w 0x1f9c37787290dee 0x193461d83430dc6 0x1c1ed83cf07aa 0x2bb43964343857e)))) (q (q (q (w 0xf543268c3b0686 0xec600383db079e 0x173621c86c50b99 0xf4c2aa827d0c21) (w 0xd6c49088cb11ae 0x1ac63f1872684fb 0x34ca371c5831591 0x30ec642899905c6)) (q (w 0xf6c1e783d50c9a 0xafc1a1872d000e 0x1bdc2fb88390de6 0x1c1a683cf0762) (w 0xd3c1a986b106a6 0x1cc2358c00707aa 0x16e4309873d1b32 0x1a6c4f8857b0e4e))) (q (q (w 0x12f405b82e30f8e 0xd341a9847f192e 0xf543268c3b06a2 0x1cb400383db079e) (w 0xec437b85f70686 0xd4e15f86b10dde 0x177a1d8c5f718bd 0xd4c43943cf8b72)) (q (w 0x143c0a0809086a7 0x177e285849c87b7 0xfdc0c580270785 0xf0e4f885590426) (w 0x169c4e488f90ba5 0x174e06784848ab3 0x1ac606380cd0e45 0x1c8a37bc0d119b1))))) (q (q (q (q (w 0x1852394c06700be 0x241c58d47df91ae 0xe541df47e38c2a 0x118464b43bf8b02) (w 0x11862fc828b1a8e 0xebe4d883af0509 0x1a5209dc13b1471 0x247c238469585c6)) (q (w 0x2df23f3c9211196 0x37621bcc5f706f2 0x20e616982e50992 0x63a254c4a90909) (w 0x244e2408d6d006a 0x161c1b58ca50ea1 0x63e4898031031e 0x2eb2489c0351479))) (q (q (w 0xb6437d491f8a22 0x14e12580528df7 0x24d60cc83851269 0x325a4d6c24b1b55) (w 0xc464b49c588c6 0x2b2201ac463006a 0x8e41a04a2b8b1a 0x12ac2108d029473)) (q (w 0x28f6231877f093e 0x297e2b984270935 0xca21b2c3e306c9 0x2eb21f1c2dd026a) (w 0x151c12d4a8b8a0e 0x1444681425b8bea 0x77c6dc8224957b 0xdb61b685d2844b)))) (q (q (q (w 0x174e37889850dcd 0xc601880af069d 0xc03584950751 0x251c209861e892b) (w 0x2e401e88e70d72 0x353426d868f003e 0x2a9419186fb1476 0xb7417a82630c9e)) (q (w 0x120c29980e6803f 0x332c2998480807b 0x17c454b8a7f01ce 0xb743f1403d807a) (w 0x3fe07f86128c9f 0x2235cc4f3147d 0xefa37dcc370726 0x188c36a83cd083a))) (q (q (w 0x188e582880c877f 0x169c3a188d71ae5 0x202a4c2c81b0fc7 0x28fe4a386211a96) (w 0x7da57fc3711aa9 0x2e4c6af4b0785ea 0x15b43084b09871e 0xd0419f82c905de)) (q (w 0x2c262d38b090472 0x2b0244dc89b0c0d 0x31844a34ac1826a 0x29b440d4b1585ba) (w 0x2074273857b016e 0x2072536c45703da 0x160440d8b1994de 0x13ac53688130b0e)))))) (q (q (q (q (q (w 0x643f781410a7a 0x226c40b881f0c16 0x2164126855894db 0x11342c0881b0eae) (w 0x16422acc42b0b0e 0x2cfe40f80191b2a 0x2cfc2bd83bb1035 0x1fbc22b85591026)) (q (w 0x205c40f860b0032 0x20522acca6d1136 0x7ca2acc5591606 0x1f7c389489b85ba) (w 0x112c2238da28fbf 0x92c16e8b0694db 0x66462889c2967f 0x13c3f749c38b72))) (q (q (w 0x29c43a287091386 0x203417a86590e96 0x270e2fa8d950c4e 0x92c5aac2dd03ed) (w 0x2e260c88bb116d7 0x10bc17b82f10721 0x8cc2e88659170e 0x266438587110e8e)) (q (w 0x203c42a8b890ade 0x92c40985b90aca 0x1e6c2f889409713 0x2e4e17782f90556) (w 0x1c640758b5f0c99 0x1f0c5c989a90252 0x1fbc1258b89102e 0x202c3048cbb0b12)))) (q (q (q (w 0x20342fa85651386 0x1912326cd950c4e 0x2d9440e49c383ce 0x93c5eb464d8c9a) (w 0x1e6c16e88171713 0x52c0a0849d0eae 0x182c38c81290a5e 0x18242f282c5101a)) (q (w 0x2b966778ae49727 0x2ec616e812d1395 0x2d9a015c02b014d 0x2054053c7370dfa) (w 0x3b416e80cf0c2a 0x160c034814b103a 0x92c12787ef0eae 0x193440d8b930b4e))) (q (q (w 0xb745328c9e97b3 0x206c05b80cf102a 0x19c5c78756986f 0x30dc4098bd901da) (w 0x193425e881b0b4e 0xb743ef883e971f 0x169c5c7814b0eae 0x204c25e864d1036)) (q (w 0x2a1e54383e28fbf 0x23045c7c8e91391 0x1f7c4c7871897b3 0x193c4c747df8a36) (w 0xb741c74c378252 0x193440d824b1877 0x20343138b0898a3 0x12f428d8c3718a2))))) (q (q (q (q (w 0x160440e858d0fde 0x206c5c987df0b4e 0x31ec43547df8c9a 0x207440a85a710b2) (w 0x16342c08d090fde 0x1f7c326881b1726 0x2b7c273879a90d7 0x33c2318817130a)) (q (w 0x1f7c2fb862319f6 0xa6c39b47df8c9a 0x204c4c2c9c90537 0x206c2d3886b14ca) (w 0x1f7c40a84d90c9a 0xcee19d8b668fbf 0x207439b85811b9d 0x643f78a6f1392))) (q (q (w 0x21ae40f881508ae 0x28ca5b3cbd90f35 0x11ac589827516c2 0x355a519cb5f0e5a) (w 0x179c06c849f1a0e 0x14bc3038b030bca 0x1f7c51980e901d6 0xbe45d840d98a16)) (q (w 0x1e6c06c82c5101a 0x28fa06cc80b0a1a 0x20342f382dd18c2 0x28ce27582c50c12) (w 0x346c3ab883f1025 0x1ce43968cc30e2e 0x2e8430980c90f36 0x188c29782dd01ce)))) (q (q (q (w 0x205c519886b1606 0x206c27587df01b2 0x15645b340d98c9a 0x36458a880d0c4e) (w 0x366326881b09d6 0x1cb44738b370c49 0x39c5a980c90e62 0x2c0c311852f05ba)) (q (w 0x1f7c40584d9102a 0x193440d80d909d6 0x188c3f189468c4b 0x193440d84d9102a) (w 0x36631280d909d6 0x1922311c5bf0d8d 0x206c16286271612 0x136454346258c9a))) (q (q (w 0x1d5c12785a705ba 0x340429d880d0296 0x205406c864d1036 0xb741278a868c93) (w 0x146c4c7814b0eae 0x21ae326881b0b4e 0x206c2d3824f1701 0x9343f7498f8856)) (q (w 0x263c4068b810c4a 0x193440d85a70eae 0x12f4435853d0856 0x205a4c7c64901b2) (w 0x2f7418b85e71aae 0xbbc5e682bb0c0e 0x1cc419f834111ce 0x2e0431289c90472))))))) (q (q (q (q (q (q (w 0x15643cd881b0b4e 0x14f4215860b0c9a 0x1fba18bc0d910d6 0x207440685830496) (w 0x12b45c08989062e 0x14f4215898f14da 0x12f406c860b10d6 0x193440d85a70c92)) (q (w 0x1f2c40e43179606 0x1ef4250877f06fe 0x1d5c16e831e895b 0x23fc094814b0f36) (w 0x1aa461d431f81d6 0x240c42a806f00e6 0x205c40e831b10b2 0xc5c313880d095a))) (q (q (w 0x193440d87df01b2 0x12b440b881d063e 0x1f7c06c8627101a 0xc7e18b864d1036) (w 0x205c17c87e317b9 0xc5c313880d095a 0x193440d87df01b2 0x1d5c38b8bc08ab3)) (q (w 0x1fbc02f87390496 0xb7425d872d16a6 0x1f7c40a85f70192 0xc7c2d38627101a) (w 0x1bb418b864d1036 0x1e6c0a088ff01ce 0x12b440b85a70ab2 0x36418b8627101a)))) (q (q (q (w 0x1566326881b0fbe 0x1a643ab86a907c5 0x1e6c39e8db31b4e 0x205416e8bb516a6) (w 0x205c2ac881319ca 0xc5c313880d095a 0x193440d87df01b2 0x13e45ec40d9863e)) (q (w 0x1a7c62e8afc862f 0x12b606c8778863f 0x352437245599032 0x352312c4390a52) (w 0x1c241f646498006 0xbe44d443ed94e2 0x1bf42c789028c9b 0x150c39887371332))) (q (q (w 0x1a7e26688148b1f 0x206c37288e70c09 0x10e426681d90a42 0x2724302881a8ddb) (w 0x1b9c37288d711ce 0x3002396c99b0c0b 0x134c39647df8b4e 0x2e04064869e8e5b)) (q (w 0x18c21f824d057e 0x240438c80e71bae 0x1a7e2d38813027e 0x2c643f1cb4f1659) (w 0x206c34f879b09f2 0x1d5a34fc8131976 0x20540a484cd1992 0x20743f78a2b08fa))))) (q (q (q (q (w 0x206c2d387e30d3e 0x149234fc8131976 0x134c21f88558c0a 0x1d5e09481490eae) (w 0x20542668457151d 0x18c05b82bf0192 0x3ac38c80e71bae 0x10fc4de42bf9026)) (q (w 0x13cc3ab82be90d7 0x207215fc69f102e 0x1a7e1bf839917f2 0x21642c68c7b0fdd) (w 0x15ac5968609103a 0x169c39889990d3e 0x14823abccbb1036 0x204a4c7c4cd13fa))) (q (q (w 0x1d124dec81b0b0e 0xfb630f874b07da 0x26243abc7571555 0x13bc27b83910c1e) (w 0xbfc17d880f09d6 0x25fc40949fd87da 0x1814537881b1976 0x1816269819913fa)) (q (w 0x22f415fc2bf0ef1 0x21644118605102e 0x27844e446058aca 0x1a0440b88d708c6) (w 0x9a4470829f09e6 0x205449589630bee 0x15441aa8a6502d2 0x207c40785a70a9e)))) (q (q (q (w 0x9a6409881b06b2 0x27245a982b50409 0x29c433487130e72 0x9a438188cb0dfe) (w 0x206c2d3881f101e 0x9144fa42058b7e 0x27e4495416982d2 0x118c67e42698c36)) (q (w 0x1dfc4e48815097a 0x1a0440b88d70d8a 0x238414f84eb09e6 0x203c10285db04d2) (w 0x16fc40e87bd103e 0x204c21c81690b82 0x27da0b4c81b0b4e 0x169c0b484c109de))) (q (q (w 0x2d9440984391036 0x5a64118605103a 0x81666d85e30c11 0x2e0439b81bf13d5) (w 0x206c2d384d30c1e 0x204c21c816916ca 0x20742db82050b02 0x6fe1bf88230c0a)) (q (w 0x2b4427584f315e1 0x6440df85790bda 0x160440981690872 0x206c2db85a7040a) (w 0x208c302881d16ca 0x6fe5b28a7282d3 0x339440984390b9d 0x1c5c30784cd102a)))))) (q (q (q (q (q (w 0x6fc3a1874711ae 0x1d5c47d42699046 0x205c27584d31392 0x6fc13487e50c3a) (w 0x20745b2881b02d2 0x371a0b4c8230c0a 0x13e43cd81bf8616 0xafc411426989d6)) (q (w 0x18162698854856b 0x181230dc6ed1029 0x9a415a8439025e 0xad60b4880b1046) (w 0x207442c8a5715f9 0x182424f837f0ae2 0xabc2f385f10322 0xad43cd830b17ca))) (q (q (w 0x208c0b4880b04d2 0x22f453789bc82d3 0x9a6279881d10b2 0x13cc411861b057d) (w 0x16043968812856b 0xad42fb860904d2 0x208c0b4881709e6 0x204c34f83be82d3)) (q (w 0x205c39884391332 0x133400c89c911f6 0x178c2fb85b7102a 0x207c25d8583040a) (w 0x58a134c81b0b4e 0x266447382b5863e 0x163c21b8431057f 0x644e488fb0e62)))) (q (q (q (w 0x169c40f880f099a 0x2164567831f8a86 0x1fbc40d8269103a 0x18ca218c82302d2) (w 0x300440b857189d6 0x16344098439117a 0x216418f88150862 0x206c2d38269103a)) (q (w 0x197c0b487ef1046 0x5a60b487ef1046 0x1ae2053c0a70c1d 0x9142eb42698592) (w 0x10c62c0860a863f 0x5a641181690ab1 0x17ca2accbbb0c41 0x2be057849d096a))) (q (q (w 0x2bc2418a3d0909 0x142a385fb08c6 0x186e27c89328c0b 0x1382090c0870241) (w 0xfd41eb84191b76 0x192e0a5864a89c3 0x176424d837f0acd 0x8c42bb469f88aa)) (q (w 0x17241cc85470afa 0x18c1e042318b8e 0x1bb60358cb88d8b 0x2eca396c4ef1255) (w 0x10b42904757879a 0x14045ec442d89ee 0x1ef61d1849e8f37 0x1c4a407c0cf179d))))) (q (q (q (q (w 0x256c2e7481d96c6 0x5a406c8af8903f 0x232c20b48559046 0x215642a877891c3) (w 0xe9a324c00b0c91 0x6ac1398275024e 0x2f4c185897317ca 0x24ce2fb847e824f)) (q (w 0x191c06189d7144d 0x1bc637389210de2 0x17424adc2350b91 0xf4a40ec5b9103a) (w 0x24841ad85a7141e 0x2c045fc49739196 0xfc4345497f945e 0x184430984ff1102))) (q (q (w 0x1cf45c3861d0c3e 0x26f6339864711ce 0x82e15d820b044d 0x34fc24f83bd1945) (w 0xb60168404844f 0xac21dec1391a59 0x12842f8837f114a 0x8545354405893a)) (q (w 0x17f42a381850ab6 0x151c0c28ae30afa 0x8d415848a58bfa 0x305211ac1af1656) (w 0x17f405882950576 0x17cc16182948577 0x17f413685470576 0xa4c06588a48577)))) (q (q (q (w 0x7e40c2855b042a 0x17f41368547035e 0x354c15d8011000a 0x2b740198ba2835f) (w 0x15da10ac5fd0312 0x9b42a381b3163a 0xd3c1ea86d48527 0x8540d785470526)) (q (w 0x856003826d0a8e 0xa4e2af8aad0699 0x15cc0d9834f0312 0x6bc2fe85470aea) (w 0xd4a15dc215000e 0xa4e2fe82930312 0x6cc2bb82351641 0x6bc13685470526))) (q (q (w 0x6be15d8215000e 0x158210ac3a31a15 0x8d62fe818906e6 0x29e2149c42712b5) (w 0x2e9c2fe825514a6 0xb0e00382950577 0x313c1b9cb9506a5 0x17f423a80c704da)) (q (w 0x6bc2bd87930586 0xb0e1258bd4835f 0x109e4428a7d102d 0x208a2b9c4570d29) (w 0xf522f9c89114fa 0x36da1eac0c9019e 0x82234ac4dd09be 0x32c6ad420984e6)))))))) (q (q (q (q (q (q (q (w 0x229612483e284e7 0x258a4ebc5ff1425 0xc8c30c821d07ce 0xf9e60e8c1f0652) (w 0x259447883a7093d 0x166420a868a8c33 0x2edc30e849308ba 0x105647388cf0cde)) (q (w 0x166631082230c39 0x23c626e84df0f81 0xbd416e8aa30641 0x25a62ff896892cb) (w 0x9ca018c15d0061 0x514046415d81a2 0x9ce2fe8af2811b 0x297a0bbca4b02ed))) (q (q (w 0x106c27049e1873e 0x125e24b88d089c3 0xde216fc54705bd 0xd6c3f3437981a2) (w 0x23462fd8c328fcf 0xf9a03bc12b00ed 0x241a943e79836 0x23b626988ec93d7)) (q (w 0x2f92253c4a70c25 0x41c45449f58bce 0x27f6515887c93f3 0x70a154c2550551) (w 0x23cc6c64a0f9832 0x284e066828a91e7 0xec00d801706c5 0x6646ce8a03038a)))) (q (q (q (w 0x5e0b6854304c6 0x1b1a00dc1990d11 0x2d4c4e48409059a 0x1d1c12388d70e2e) (w 0x2a440ce8d5f0e86 0x32dc4cb882b10ba 0x1f2c5d4837f0322 0x162443d8a610636)) (q (w 0x21fc00c887714b2 0x16e4313884110a6 0x204c2fc84bb10fa 0x2a440d0403b90ea) (w 0x91c02088e70d76 0xe3c3e58731047e 0xb7443d8b53129a 0x16e401d80d103fe))) (q (q (w 0x21fc0dd84bb10fa 0x204c2fc86271082 0x189c16e88408077 0xd8e177829483ff) (w 0x7cc39e8bc71055 0x2d9443d8a610c22 0xbbc14a882a8d13 0x1a2443e81f7160e)) (q (w 0xec3fc824b03fe 0x181c40986271082 0x2d4201dc8130bf2 0x20ca0b0c50d02c2) (w 0x14e20ffc8250f96 0x15ba344c4470a16 0xed2110c2210446 0x12621b2c3b706ca))))) (q (q (q (q (w 0xfd429e43b78a12 0x115c1e944998a76 0x25366a4868e90bb 0x181a517c14b1a85) (w 0x16e457249f593ea 0x6642dc83ec9467 0xe961d286d4947b 0x1d4249fc981127d)) (q (w 0x7724c0c46509ba 0x218e0bf882710c6 0x2d251fc2750555 0x1b5463883cd0006) (w 0x22e46bc40b58a8e 0x70c126805c9497 0x5ac31e405d838a 0x295e316891a8387))) (q (q (w 0x151c625836b0785 0x17c44c143c38bf6 0xde66728b6506f2 0x260e23284dd1209) (w 0x34440780271af5 0x31c32d4a5f8bfe 0x35ea532c26d019a 0x12dc07d4a6b8bca)) (q (w 0x116422d830494db 0x127a22dc47908e6 0xd2223cc5790bda 0x5be2ec835902de) (w 0xf8a1a4c8551029 0x2f843084359849e 0x26fa166c2cd05e2 0x19ac34e43e38292)))) (q (q (q (w 0x133409c864e8cd7 0x169c3bc80d91032 0x203206cc8230692 0x15a206cc0d902d2) (w 0xd222dec5bd032a 0x13644b24349899a 0x1a7626c8aa48c9f 0x28323bcc37f0f95)) (q (w 0x3014406481589d6 0x2156256881902d2 0x20640b481391019 0xd2440c4965895a) (w 0xbbc40a4349895a 0x12b440c8ab5093a 0x25944af85e50692 0x204a405c8551016))) (q (q (w 0x197c40d880b0d42 0x25941a484ad1032 0x13ac1bf856a8d43 0x20622b5c1d90b9a) (w 0x5a440684ad077a 0x36440d480b89d6 0x205635087ef1976 0x10e41a488591511)) (q (w 0x205440984ad1032 0x92c06c881b0af6 0x1a843f78169101a 0x203425688190272) (w 0x202c6b040d982d2 0x134c30140d981b2 0x2fba1a4c13905ba 0x24d42ed85dd1232)))))) (q (q (q (q (q (w 0x36435c88168c07 0x5a440682dd0272 0x366256881909a6 0x28320b4c4f30779) (w 0x12b617783bd89a6 0x1a861cf850b0941 0x208a3f7c5c10721 0xf9c29440d981b2)) (q (w 0x6da1f3c4d305ba 0x2efc2518049024e 0xc2c09283b3055e 0xc7e2d7831e824f) (w 0xc4a1e1c57d0785 0x31c3914313884a 0x254c661842581ce 0x106c048480b827e))) (q (q (w 0x29404e83f9089e 0x3542043c08700be 0x1ea2048c271018e 0x22142668a1b1986) (w 0x20bc43b88930872 0x52402f87bf052a 0x5244a98424813b 0x298c506409d813a)) (q (w 0x34444284cf05de 0x224c40587a9025e 0x2721fcc5f91616 0xfe457a862707c6) (w 0x283a04ec7d70292 0x64e0c98a710cd2 0x3621fcc0c31ad5 0x209c06c442594a6)))) (q (q (q (w 0x202e1f58a688f7f 0xbd4406c19907d9 0x294c0c2828a9027 0x3a186c30d060e) (w 0x1a6a2efca8b0bbe 0x258a34dc5130a22 0x188430f841306ba 0x1884673892a86bb)) (q (w 0x205e3de8352902b 0x27fa40cc26d14fd 0x274240dc4cd05c6 0x32ca411c26302da) (w 0xa52413c4f90602 0xd4a42acd85065e 0x10c242cccd7018e 0x19dc64549198c4e))) (q (q (w 0x98c2b9467784ba 0x6e611681b892cb 0x1ff24dfc5a50c2d 0x178c2f44a0f8ae6) (w 0x286e2798a7a8bd3 0x3042534ccf5105d 0xb841688223007e 0x329c05e80c5141a)) (q (w 0x25d455386b9130e 0x88e266845709e6 0xaf41cc86c506a5 0xb8c26c89b094e7) (w 0x25bc68d83529363 0x30ac56d4a799932 0x1cc1ab4a7f8bfe 0x310413a8352950f))))) (q (q (q (q (w 0x118c6188d8f1662 0xaf42358b30951f 0x11f438c835304ea 0x1141e04aa79a36) (w 0x1141574aab809a 0x2c4c54586fa955b 0x2b3e57080d88df7 0xaba462c4f91189)) (q (w 0x284a4a7c1b3129e 0x115c44a41838306 0x133421c81d90e36 0x156c1b885b49427) (w 0x15ec2a385f504b6 0x2d2571c18b15bb 0x2c8464381b519aa 0x151c2fa864505be))) (q (q (w 0x172432240b58af6 0x241c64841b583ce 0x1d0c3f245c99b56 0xdd41ff8a5c95cb) (w 0x15ec2a38b291402 0x28062da854487ff 0x1f92227c41d089d 0xc1d246878d0e)) (q (w 0x27c4109818b079a 0x151c2fa8a5d04b6 0x92c52142138af6 0x15141fe8a00874b) (w 0x21341bb884493e3 0x2bce21c8ad095e3 0x27842b58a510da9 0x1cc447387e5105e)))) (q (q (q (w 0x20b426685b71392 0x17942fb883119b6 0x1f3430486270bc6 0x27045b288330b06) (w 0x126a36aca570ad7 0xeec1bf84eb08aa 0x173626685cd03b2 0x1b544158377105e)) (q (w 0x20c45b28833106e 0x1b8c41646d59382 0x1e7236ac9c10daa 0x1cc44738adf1b4e) (w 0xe6416c882f16a6 0x29642f183bf01b2 0x160c3bd84bb1592 0x15ac4128b651066))) (q (q (w 0x2d2225dc6d51382 0x1dec51780b709b2 0x1c5c2a7883f0eb2 0x2d4c39b87390dfa) (w 0x20b42d382d914ce 0x18242fc85f701b2 0x2d94419882b0b06 0x15ac41286d50976)) (q (w 0x231c06c44bb9382 0x17a62f48b2c8ad7 0x8142db8c0915c9 0x13341dd882b0b02) (w 0x1b565b2883308ae 0x17e45968b471055 0x2d944198457172e 0xb3452686c68f9b))))))) (q (q (q (q (w 0x92c2638a170e76 0x1b4438987430d96 0x25cc42e83bb104a 0x2cb4303882b0c4e) (w 0x169c22b883701f2 0x1b544188b651066 0x217448c882a9383 0x36467b8345104a)) (q (w 0x20c43e689c10bf2 0x12ec3f885a70daa 0x272236acb651066 0x1f362d384d9193a) (w 0x2c7c6e049c19066 0x1cdc34c86fd0642 0x92c26c89c90e7a 0x1fc4586882505f2))) (q (q (w 0x2e5c4e080b71066 0x1c18e879d1382 0x20bc2f48a670ef6 0x27065b284bb0daa) (w 0x20ac4e085cd1061 0x12ec36a882f0bd2 0x168a36acb651066 0x2706231886d0192)) (q (w 0x27045ab80cf1389 0x33942fb8b650f7a 0x278600389c188c6 0x2182526c6d5105a) (w 0x2b5441748618872 0x20c45b28833149a 0x1b544168ce51056 0x294639f87e4949b)))) (q (q (q (w 0xf2526ca4d0ef5 0x33dc06c877b12ba 0x2c0c3048627104a 0x1b5441685f7149a) (w 0x12ec5b288330fe2 0xf6068803c8dab 0x14cc5c082290e99 0x2f7c48984bd0a62)) (q (w 0x281454b878119ae 0x361413685f70b4e 0x2e540ae4229961a 0x182401e826d0452) (w 0x1ddc12585f71b0a 0x17dc6c28609007a 0x3394304803d0efa 0x12ec5b28d85161a))) (q (q (w 0x1fca114c5f70daa 0x2c0c3138531918e 0x20a401c81728e9b 0x1d540a580e7016e) (w 0x191c38b883f098e 0x1fe45a9873d0e72 0xb64402877719ca 0x8a406c874d19ee)) (w 0x5ce2d380830976 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(3,163),(4,119860593524869),(6,5829828726513952366625),(7,119860593524871),(9,119860593524883),(10,1335399),(11,3800484175735572308009),(12,761166616981053492),(13,463918594066292767),(15,477417298320597024),(21,62870636594532526574338181),(22,40546241087151246336802813209816236200),(24,896314743211597958),(25,604184865318429938479321612437),(26,1121514519010779269),(29,9187491968584946090036),(30,636374933264878119052752781465),(39,136905574097065),(41,33249039036551113044467744),(43,262472608284849956900842233900),(46,732882265434502356687866871812),(59,47189744013587044282383003897085198353),(60,2398355982999265476630),(61,262466260059102798556430442500),(65,67),(67,554657590384805671921127661703),(68,1121512867729973332),(69,9445602259984048185489),(70,1013423728363823249),(72,1121499673456222355),(73,8302021209459294101648),(78,616558824216727207667691561046),(79,564563529583925776382690467982),(80,11363865418738468012068),(81,515041393876433066745964642444),(83,3984960646214394224713),(85,3468402264857574449207),(86,8191210140627843063955),(87,73752813911220226362613907),(89,14161494171),(90,616563963479765770681816776857),(93,1884323),(96,12618469214426065682454),(107,116558434312327),(108,1474612),(113,25691666153878105062809606),(119,391859900852396063),(120,60479448416304),(122,1116985626589282441),(123,102265185853589),(124,1491011),(127,208913383563291),(129,136350045577279),(131,454911394811478047),(132,1441187619047604245),(140,129660762420795607546544150),(142,53330475130911),(144,8191075032088930558087),(145,9002880403315805724834),(147,569519521387264316108528943263),(153,53330676457503),(157,11806353092076122742801),(163,8301791526421677801502),(168,1026937268910596137),(169,421967749017621098016838501415330152333316),(170,1040433780048076967),(171,24092926046),(172,9482495749231247302792),(173,4605525851245855042953837031893310962013454340),(174,117110136283270),(175,463924092295577631),(176,9445746393866707402911),(177,886463599641378489965073776712),(180,6510272577),(183,7220800292716836437147072281780230),(185,9187519003930632429622),(186,56631359103049),(187,56629211357237),(188,41210733318775585007646596844171313288),(193,846776247359053957),(197,810742502202318980),(198,1026915284316102788),(199,75263749797780331957649573),(201,15975128093302922223652),(206,495452590638030895),(207,3800421137435886804999),(208,262460819745340580137078677510),(210,463906499908304937),(211,136902688022697),(214,3023169),(215,127008962437301),(216,9187519006128850985095),(218,70126220951337323644428456),(219,1035923583082487942),(220,1035932929870848134),(222,1072075721353374567144484126761),(223,999917327729746079),(225,123615100264526885496700934),(227,11363649245956354228265),(228,48362677758516840032968740),(229,8265100717857529208985),(230,454914145604223044),(231,77378373745318368619258009),(232,3984960646211910934569),(234,3210116318229397250103),(236,454916894987296841),(242,1769972931565568044),(244,208914457829436),(246,56631157776457),(247,208914457829467),(248,102816216842384),(249,454899300519305264),(250,210014103363639),(251,463906499908304944),(252,102266259734690),(255,8412580088802481586230),(258,1121527164670107745),(260,860288146155643045),(261,105016045478050),(262,66800826099900788803485832),(263,9002875904114224939156),(264,1387137825308483604),(265,616563963479774787778152661160),(266,8560329705974398378119),(269,1612345298225864751),(271,463926290647785513),(272,1612345296145604655),(273,32040113279997874037760032),(274,574473699396090096414495113352),(275,1049465171444646025),(277,16040706225),(280,1076486219453022409),(281,1657385141381111849),(282,8707894651364148945029),(285,1441187618040913952),(296,1008885487811174433),(297,869296994543485073),(298,869299743725289634),(299,1612345298225913897),(301,1121523316177797284),(302,1387137825644060713),(303,864796143695151248),(308,851233662061699104),(309,1396163716931960851),(313,8707894651364685815941),(318,126034501646455309838393397),(325,103366241058964),(329,16040845503),(330,12752183477),(333,115154169269927495758061636),(334,124825649622825273462874167),(339,7181353014),(340,7121267469051774681250),(345,7859218305040390627481),(346,4259929635547814936418852426430562624873234498),(348,15384863813639971684378),(349,8449478085502700003490),(350,127008023060627),(351,562164749188522847492178768360566237495362),(352,67103426629303556990189710),(353,105562780344361),(354,136904768757953),(357,14905446628856040955950),(358,59377990459440),(359,32038969464754120205443078),(362,55531176370249),(367,1121523316177617062),(373,1573027),(374,32946549349748971776983095),(386,262470492295739760873408970758),(387,869299742987010207),(390,69218124476437017641869460),(391,127005875339423),(392,819734303528853558),(393,126457260597391),(394,1603338098971156521),(395,454916894852833311),(397,197369250226241),(398,8523409190178344132761),(399,202315508588585),(405,89464237222577361335427089),(406,32644723754743981574365204),(408,60479918276688),(409,136903426236500),(413,3984960646213924364350),(417,1121495822816559236),(418,12581165902558564524052),(419,56826647007791321735487001621160362056),(420,53331683188784),(421,15386422082203537784882),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,9798992004),(427,69218419633349396719222920),(428,21475368977),(430,945818229869006560823505010732),(433,12282404927),(434,812186592452325402544458235908),(438,9002970490153102155909),(441,1040432131183100036),(443,92915846799445),(444,75264155626138957646078084),(445,1031423831812808851),(446,1026937276964839556),(448,1720550983878541359),(449,1121520015763841193),(455,56631627317296),(456,4021795574920528740398),(462,255041945254959779763485745174),(464,122060220784775),(466,486424497441021984),(467,1035941177416278150),(468,1035945575865442438),(471,3394583748519789887508),(472,75263897394257518854242500),(473,14161526967),(475,9445746396066267529375),(477,454914145604223049),(478,53332622688288),(479,616564265785079732419792806086),(481,69823915650907828651458728),(485,15053020595190753755202),(487,1612345298024849481),(489,12544240880419607224340),(490,7859245309593845407878),(492,1612380483202375781),(493,1013423726283399303),(494,27985190965),(495,65894242622850078675615876),(497,110513871855761),(499,7708187255892936311700969948192800),(502,495452588020785190),(508,169330495381557),(511,1121523316177936517),(513,15905980557),(514,108207052178256423948238951),(516,202317387915335),(518,1612345298024800335),(519,210031417851951),(520,210013029621815),(522,68623545433238808135492746705663017004),(523,195719982784580),(527,8302025738899525206175),(529,4848070369274782622717381442863238),(530,869298643609600052),(531,963886880570130482),(534,1585320401323024457),(536,140754200355017),(538,2150170652891666565147825541595180),(551,1076483470271283400),(552,1950157048969076756),(557,841831266642862133021270769670),(559,1540282755446136851),(560,616564567352370770334988017812),(567,1855538577518534697),(570,1098983874477072532),(572,1071983719337214118),(574,110512261300377),(576,120960574849172),(579,86871083065377),(580,1531277205459083284),(582,13208364209366274596947),(583,250083535267882063511752671273),(586,4645201700444790253693602452676741),(587,134152700993684),(588,1153045214564819104),(595,208913585365052),(596,73753072138612911082086548),(598,105009870782496),(599,9150598492536652169376),(601,1008924527857025182),(604,1657385143260405839),(605,136904701190198),(607,123314344747336099095494722),(609,123314344747336098625716290),(613,13134545706772720951337),(619,2398355985748178935828),(624,1008927826995978447),(625,15034196180),(627,123705729687700),(628,9445746389468392448153),(650,1121523314164293729),(652,1720428389808480311),(659,5838921759),(664,864783494210388021),(666,9482639878712101863560),(674,604186074354943536044875022504),(676,15436906723),(681,436896998315491350),(684,3468280653922062172192),(686,614092012668439745799516389540),(689,28317776298905680239079452404477992151261181526022),(693,12080422953),(694,25569321022),(696,14430150751),(697,47834460495922),(711,115154243088435036375621705),(713,210013633863767),(714,169328750534692),(716,25636356143),(717,102770058275970783923052564),(718,210013633912911),(719,1932097572630618185),(720,1540287703517159497),(721,968362990125498500),(724,1657385142790660173),(728,210013633912919),(730,15906472108),(733,1612345298226176079),(734,1612345298024521769),(739,16040902862),(740,486424498045100080),(741,53332153114644),(742,968329451732115529),(745,1589824000480518197),(751,1013428127752880263),(752,1121517267924459668),(756,9187518998432269648040),(757,16846143703),(761,136353670398002),(768,616561847638225035191183982725),(769,31133049917346786107006998),(770,69823915677937124003561619),(774,24763998268),(779,59379332587570),(780,64987511364648762835615913),(781,3579082725449527459871),(785,274854728687051448666814791724),(786,3800466178930456903712),(792,12654930343813439741990),(793,14899929301),(794,15237289861050295271450),(795,1787965337157812228),(796,25502122037),(797,1823994134176776196),(798,1842008532686258180),(799,48664761806122536823029828),(800,27985281116),(801,414377898989232148),(802,71939646596776408078729384),(803,3547445),(804,98966248267911),(805,123706400776337),(806,463906498968551455),(807,46733606707248),(808,3514653),(809,3547421),(810,2924853),(811,3547423),(812,25636429886),(813,7342628397935618048132),(814,1657385142522028080),(815,16711983273),(817,4095501482570561929220),(818,3449129),(819,3481897),(820,3547433),(821,2150158272584468679683760567369732),(822,1783483730447679532),(823,1819512527466643500),(824,1842030525603495980),(826,1603389776487833701),(827,414360306132033577),(829,382851052665757749),(830,14056905428455328612372),(831,463926292661215285),(833,3800452651637692342313),(835,33249039122131602136252484),(836,8302025743298712567953),(837,14942340130748496445506),(838,15385007946422381330458),(842,8302030245798761267240),(844,3547457),(845,8412719718539650654308),(846,382841706481377312),(847,13208868674098198011987),(848,127008694264015),(850,60479649800245),(851,3318087),(852,92368640942129),(855,3800421132487144644616),(856,7896021699202881994838),(857,487301963791058882442325576713708761366572),(858,10268770337),(859,1008924528125132955),(860,436899747228778528),(861,210014103412795),(862,990910129817165977),(863,59379332825141),(866,7674750867053080682631),(867,262471398990104467996261335084),(869,3514709),(871,1157559807362130081),(873,1396151622304178214),(874,136904701296694),(875,454916894987296800),(876,15385071001762416369684),(877,231453774987314),(878,1116992773749923925),(879,193520556703776),(881,136904701550761),(884,30528956027997586176131104),(886,7785431311701242953865),(887,756685010740740136),(888,1589824000480477237),(889,1026900988382969956),(890,900800198816596040),(891,959370086871089305),(893,8302003219252859125907),(894,3449189),(895,3481957),(896,75262753538481367301767316),(898,255046176679849920946541740040),(900,3449191),(901,3481959),(902,4058720597062372016160),(906,486428896494166033),(907,3481969),(908,10738671749),(909,29319919527918515348176916),(910,1117015858729361428),(911,227055728476210),(912,864771401797632064),(913,963850593599782998),(914,819735405523927094),(915,1035908187637710950),(916,7895895594564756512854),(917,1008886589873487968),(918,2150175607069564678944540447924268),(919,1121499673590669445),(921,10738671637),(922,819741997962616886),(927,210563859578960),(928,8782545821618991665833736719728646),(936,1031445275242807497),(937,8302025738897511932049),(939,123160269267102),(942,990909030104211589),(943,51177427936563469212387987541813526534),(950,25502253141),(953,12818587713),(956,109408320004161),(959,1040453574143000708),(968,262470492037476332793393168428),(970,123160269398220),(971,20871700574),(973,454914145738219551),(977,711649014467035166),(985,2150098843603716459575852614696964),(987,1026937826452086931),(989,959377233696587923),(990,127008023134343),(991,1031430430090666036),(992,136354073264332),(993,126458267238547),(994,382841706011557920),(995,55529364168745),(996,8302034753246612160657),(997,56631627399233),(998,55531042013204),(999,7932829615108083712095),(1000,56631359160373),(1001,990909030104334517),(1002,1441187619047702569),(1004,55531914534989),(1006,616563963369035775440288284806),(1007,56631627595856),(1008,9482513769128321556613),(1009,136904701567177),(1010,210014103674967),(1011,15385039471619370197028),(1012,208914457813083),(1013,15034196175),(1015,4095668126206162124858),(1019,47832447229983),(1027,208914457518133),(1029,25501999173),(1030,495452588020785193),(1031,9002970490149880799365),(1032,100616253898804),(1033,495452588222111785),(1034,945818230016643569305791160364),(1035,1040449725516628100),(1036,959367338091905177),(1037,436895898468261920),(1038,486445391383396400),(1039,197369720045648),(1040,63140520562491190380812954459311554604),(1041,454916892369788969),(1043,53330005368863),(1044,7859069664260307075112),(1052,3911128621277153566766),(1055,1657380193109024785),(1063,1711570175923159117),(1066,1121502422369738913),(1068,604183654621506695799505993860),(1070,12544240881519320178708),(1072,59380138172489),(1073,70126147015728496335175842),(1074,77378373745326065200660625),(1075,50581897322528),(1076,1098981675319574661),(1077,1585320401457348625),(1078,73752887671172173986431108),(1079,1098978926540349588),(1081,136349240836228),(1088,1819512527936544812),(1095,6247244621162532862840330308976646),(1101,55529699729456),(1106,175926222856209),(1110,27716804702),(1113,124825391327875845084078121),(1116,14647106643980540108804),(1117,1441187618913443871),(1118,495452590369857609),(1119,12618036870511105556559),(1120,210013029589023),(1121,1540282755446382614),(1122,193520556802079),(1123,6778429481),(1124,59380138115120),(1125,3416421),(1126,4058770140507771895876),(1127,3383639),(1128,574473397349116151990498689177),(1129,3383607),(1130,210013230915615),(1131,3416445),(1132,3121505),(1133,1612345298024652847),(1134,486442092378947616),(1135,454916894987231264),(1136,229255087431748),(1137,756691605326725153),(1138,117108257128581),(1139,3383679),(1140,3137917),(1141,51683221028924),(1142,436896996771987487),(1143,1441205211435089980),(1144,1117016417478811854),(1145,7121168344774290874423),(1146,123709488226505),(1147,959382182841196677),(1148,3121521),(1149,60480388038736),(1150,436896998315597879),(1151,123705729687688),(1152,106113543643272),(1153,1612349146651205702),(1154,990909030104211609),(1155,3121473),(1156,869283249036984350),(1157,689125516221349918),(1158,47834460594196),(1159,3137889),(1160,463924094241996832),(1161,120960574595205),(1162,21542715454),(1163,15348127970173423058976),(1164,1121523315909402817),(1165,140754200109225),(1166,1153021564997255208),(1167,14698602655),(1168,3416405),(1169,3579082729299831341076),(1170,1049444273005002792),(1171,128103306002504),(1172,73753182891143743537709225),(1173,262470492037476332793527459884),(1174,68309917077839401898655784),(1175,3514721),(1176,454916894383292489),(1177,1121517267790217412),(1178,31133049917338539434254358),(1179,15827743316089871400992),(1180,127008023134409),(1181,9187523509178185056352),(1182,3449173),(1183,30528513261094473681895444),(1184,123709488251039),(1185,3579060210201847668789),(1186,122060220735623),(1187,210013029670967),(1188,5704704053),(1189,391848904930623519),(1190,21542789182),(1191,8523219995009166852149),(1192,4058707070317953810463),(1193,815239503753126021),(1194,6198795141428650868776),(1195,7379386762146062336052),(1196,210563859349552),(1197,16040706239),(1198,6715303975492518330420),(1199,136905573867689),(1200,1116976830227316788),(1201,262470492037476332793191841836),(1202,47834460512309),(1203,25637412967),(1204,117110606307475),(1205,7933005284632488460420),(1206,56631358824479),(1207,99516540985491),(1208,1153027619224346784),(1209,1878056575655550996),(1210,436896998315261972),(1211,117110136397977),(1212,1044947826982305928),(1213,3416373),(1214,12101501001654058950673),(1215,3800484194428276711455),(1216,1031448024424554697),(1217,1013430326977274009),(1218,3984951634066867298372),(1219,495449291633631264),(1220,59380540866640),(1221,1013416029299310728),(1222,29319845709414273399390228),(1223,436900846606352444),(1224,7822144650911939199040),(1225,7895931627206777421888),(1226,1035946126091026566),(1227,123709488152735),(1228,3383655),(1229,1585320401323089993),(1230,14161469606),(1231,7010483411371183726734),(1232,495447641426477104),(1233,60479918030896),(1234,8523323612440716230822),(1235,8560158544446727987336),(1236,463906499908206624),(1237,10478187516018376736780),(1238,1441187619047645225),(1239,3121509),(1240,20737335349),(1241,414364154623983636),(1242,1441205211435073591),(1243,2398346975800010735636),(1244,25502162997),(1245,83572547788841),(1246,765080193649506005272215650348),(1247,130297832579122),(1248,9187518998433074790553),(1249,71939646596776408078721192),(1250,1121514519011033236),(1251,6509994015),(1252,25502195804),(1253,414366904007229472),(1254,31132238179530654026563592),(1255,8449626716386238996644),(1256,53329871126564),(1257,15089819494550180372486),(1258,1878054926186635317),(1259,7859137233648753041561),(1260,14647097636781151133702),(1261,25501802541),(1262,1333156202632519718),(1263,436879403981783071),(1264,1121523315238412441),(1265,1035886744006369328),(1266,197369250168894),(1267,25502064705),(1268,3449161),(1269,981897982155833478),(1270,64987400661665223802036359),(1271,117108727029907),(1272,604184865318429930231642292392),(1273,1661854653530554376),(1274,1153058406758015135),(1275,486442092378947664),(1276,69521646802553783539990559),(1277,27985150012),(1278,9187514493730982510664),(1279,436899746759016480),(1280,604184865318429934079932989608),(1281,1387141674270367780),(1282,1121496924677243028),(1283,454916894517288991),(1284,1396149973036736550),(1285,1153045214430617760),(1286,436900847075967008),(1287,7895963115017887694888),(1288,927845989125062799),(1289,68916667361398257252638740),(1290,175926223028272),(1291,1720563079983022159),(1292,1724931989905834064),(1293,53332152852512),(1294,1657385142521823249),(1295,53332153114694),(1296,117110136373401),(1297,10920927384338698674214),(1298,126037453485803870320500804),(1299,1531277205324841013),(1300,140754200363189),(1301,136903493492905),(1302,13134568224770857803817),(1303,1013402835159777425),(1304,8412616123095850721344),(1305,463926291117563945),(1306,11806208975238779371537),(1307,51509734935509093791522631834990166022),(1308,1153027620096704561),(1309,19647332235247982129446932),(1310,56629010030633),(1311,12752183443),(1312,486424498045157408),(1313,486424497441079328),(1314,1607818055877165076),(1315,25501900845),(1316,193520556818497),(1317,2150150839503328814785093066481668),(1319,25502253109),(1320,495455339148927056),(1321,869298644079460514),(1322,9187527987482803634230),(1324,16712007861),(1325,7416455908276235870272),(1326,1121526065091354820),(1327,959366236701008005),(1328,125357748232264),(1329,117658348167263),(1330,7342628399584885547157),(1332,93095184136492409348857876),(1333,116010624778388),(1334,122608030040219),(1335,56631627595817),(1336,3547447),(1337,69823399119555766512722052),(1338,58337607564905675761115289),(1339,12101501001654193168391),(1340,110513066606745),(1341,53332622614560),(1342,5704687666),(1343,7933059321781978038406),(1344,486439342995816468),(1345,53332488495135),(1346,436900847075950609),(1347,69218419633349396719222937),(1348,4058720595962860273696),(1349,15101288663),(1350,3579051200253008281620),(1351,7933059328928938000537),(1352,210014103412791),(1353,1117003218775326857),(1354,2150190453584585897409895756611588),(1356,3481929),(1357,109960827248721),(1358,4543769844176756042334519537270920),(1359,56629546958886),(1360,1540284404713824326),(1361,21542699068),(1362,414366903872970784),(1363,968384433085481113),(1364,954849988931477588),(1365,936859236566360199),(1366,104465886683271),(1367,414378998500876319),(1368,27985223772),(1369,27717525607),(1370,16443228343),(1371,10920927384338228887560),(1372,14430126175),(1373,229254684647484),(1374,69219231389185426411004063),(1375,963862685744357416),(1376,50581897404433),(1377,28723347516),(1378,1499299),(1379,62870046267194771252543621),(1380,16712007893),(1381,2398346975800010866710),(1382,110511590154385),(1383,1474645),(1384,59380138229840),(1385,123709488275615),(1386,55531847475273),(1387,59380540882992),(1388,1013428127752904905),(1389,1098996520874180756),(1390,9187519006129656266916),(1391,210012559908895),(1392,696373),(1393,616563963479770273181798301828),(1395,436895897998516255),(1396,47834460553236),(1397,47834460553269),(1398,5839167541),(1399,113260906135695),(1400,963875884715647040),(1401,59380138229833),(1402,77378373754332164943773841),(1403,186922815889428),(1404,136904231788736),(1405,46734747598868),(1406,25636429918),(1407,1031448024021835924),(1408,3137895),(1409,17181909205),(1410,136904298897601),(1411,463906499774046256),(1412,1153027618217189477),(1413,136905574064321),(1414,136904298733749),(1415,23958749244),(1416,454910296508039204),(1417,14430027923),(1418,51683221053495),(1419,981897982156275784),(1421,1441187618913329184),(1422,109413689344135),(1424,16040648878),(1425,1661864000788856880),(1426,122060220457095),(1427,25502064700),(1430,136905574113481),(1431,56631627218982),(1433,8486452634044358475910),(1434,262474421378404452066816032809),(1435,91819959591047),(1436,56631627317286),(1437,9002826357370088792197),(1438,210012559826975),(1439,56629211357225),(1440,4058770141607484588068),(1441,24025817155),(1442,202317388111920),(1443,55531042127945),(1444,32644649999299481734447124),(1445,9445746389467654258847),(1446,1153045213624926303),(1449,25502195772),(1450,56629211414576),(1452,11437445230550093045801),(1453,3984951634065726341156),(1454,3984951630217435586601),(1456,8597223188074167984306),(1458,16711999717),(1460,1040435979809603759),(1461,56629211414569),(1462,117111747141780),(1463,936859236700323909),(1464,103366240837765),(1465,103366240018453),(1466,126458065182804),(1467,1035945576267300947),(1468,423374103127711776),(1469,1044962122310688903),(1470,959382182505652377),(1471,56631157719088),(1472,59379802570800),(1473,122060220211335),(1474,124807187701924),(1476,3210026235788737634321),(1477,124806717800596),(1478,968391031027835033),(1479,25703522396),(1480,1153027620096704575),(1482,127005875388551),(1484,13208364209365737611302),(1485,732915817959602123935140093988),(1486,62870636594538024132477063),(1487,75264044851100023598153886),(1488,414378998836461599),(1490,131403921899695),(1491,12282405039),(1492,1612349146651205670),(1493,8560329696077853819015),(1494,14899962071),(1495,31133308135730623310798880),(1498,47834460594207),(1499,262472003526792244406432153644),(1500,9482639885309171630216),(1502,11806208974137388687377),(1505,1071983719068778662),(1506,27985092661),(1508,954842291477291049),(1509,186922681647157),(1512,495447640956542993),(1515,3210026235789811384351),(1516,454915245585391647),(1517,8486322015906839584791),(1518,210012559884319),(1521,1396163717401862163),(1522,106115154460831),(1523,106115154485407),(1524,824256599887724703),(1525,423374103261970480),(1526,196823789396069),(1528,517280375147834833896466210006864568139782),(1529,7674777890300112208007),(1530,1121524411662123108),(1531,1117015317564457119),(1532,196819494412358),(1533,981897982156210240),(1534,11437373169107428777991),(1535,1071983720276877513),(1536,59380540883024),(1537,1013429776953188487),(1538,6510092343),(1539,1711493216954122300),(1540,229254953181269),(1541,118211393142943),(1542,25502122043),(1543,2398346975800010866708),(1545,13134568224769045602309),(1546,1098981675453816980),(1547,12581143367518601535526),(1552,1603340847884836932),(1553,25636462686),(1554,13208332681418627137543),(1555,208913987674157),(1556,175926223003680),(1557,9002898420463094104198),(1558,1333088032240345093),(1559,8412679160296561352741),(1560,127008023158985),(1562,9003020034147855515796),(1564,9187383869000824160409),(1566,25502916700),(1567,9150274191577006022788),(1568,118211594494087),(1569,1724914395572043808),(1570,423374103261970464),(1571,117108257218696),(1572,208913383563285),(1573,1040457422299799716),(1574,13208868674098198011942),(1575,1031424932129742981),(1577,210562987049025),(1578,255046176679795873351960272937),(1579,46733606707231),(1580,495430047562637350),(1581,14942340134597927993410),(1584,25703448636),(1585,140754200355045),(1586,77379074744117759553290256),(1587,56628540252207),(1588,13614134027244725207072),(1589,14899929235),(1590,127008492937417),(1591,11363649242107862130708),(1593,1044949476249747589),(1594,27985092668),(1595,1035943925054242950),(1596,29319919527918515347783700),(1597,14056914439506230026281),(1598,1031445275377049801),(1599,495449291633688608),(1600,463924094242095136),(1602,1612345298226176073),(1604,3726679198787327926313),(1606,1117012568382750917),(1607,46733271130132),(1608,208914457567285),(1610,27985223740),(1612,905323041642455173),(1613,6198858197875379290152),(1616,119859452272786),(1618,70126147096801536703266948),(1620,14056855885013754445856),(1621,824256598612541575),(1622,208913987805237),(1623,3726683706234910548021),(1624,51682751266869),(1625,53332622688309),(1626,720660062952104069),(1627,118210789040294),(1629,16711983305),(1631,1035946125889699974),(1632,292764215906009108),(1633,87421443252359),(1634,1612345298024783945),(1635,87971199066247),(1638,64683729892291172672798752),(1639,1157531219791126676),(1640,1387155418836803634),(1641,1117016417612955807),(1643,73752887527039391577047172),(1646,100617260753055),(1647,14430150854),(1648,423374103261913120),(1649,1121527164602982497),(1650,136904701550793),(1652,1098999269787607236),(1653,116011228913830),(1654,208914457567291),(1657,1603340847884836900),(1658,1387141674270367764),(1659,55529699713065),(1660,1031441426750709908),(1662,1121517267790217349),(1663,819747495520755752),(1664,9187491980684071280793),(1665,1031444175731146949),(1666,28991782972),(1668,990909029500002437),(1670,12282282131),(1671,1031441426146336915),(1672,3579082729299630284831),(1673,1117016417277452433),(1674,1657381294231330864),(1675,28991873086),(1676,46733606764576),(1677,110511657263239),(1678,123708011389064),(1679,3984951630217771130921),(1680,136904701288617),(1681,227054990139423),(1682,8265100695865148883040),(1683,454910296507981865),(1684,106113543643284),(1685,8043649699386536173714),(1687,11364311342172256772116),(1688,8449568166842304110745),(1690,65894242622850079749456006),(1692,106115154460844),(1693,122602459422793),(1694,1013398437112299536),(1695,14430126287),(1696,123708011389076),(1698,8302034753246813429905),(1699,1098995421161300116),(1700,27716804670),(1701,12282380351),(1703,10920927384338698674184),(1704,1121499673456427156),(1705,12282405030),(1707,8597151127729539006632),(1708,8560329692229227577479),(1710,8486403099391494381632),(1711,56631627333680),(1713,436900847075967007),(1714,53332018708511),(1715,1013402835562471559),(1716,1387144423049437204),(1718,1031445275242733716),(1719,8449599694788474871961),(1720,968373436022988947),(1722,968374535937269895),(1723,8301994206003068993669),(1724,1783483730447704105),(1725,1098994319703179412),(1726,15906472125),(1727,8560226109437932544153),(1728,7674750867053080682629),(1729,13208364209364596613161),(1730,17181909173),(1731,8486430125394151063735),(1732,1657385140911349777),(1733,8301994210403799998597),(1734,106113677393950),(1736,262472003526792244406902038574),(1737,136904231616693),(1739,140754200338633),(1741,196825936879717),(1743,68916630855267512113897604),(1744,186922681647172),(1747,1013420428419653785),(1748,1031441424804364421),(1750,122060220588198),(1751,15089914069593136472110),(1752,134702926586022),(1753,1013420427748515985),(1754,9445746381771073093791),(1755,981897982156013608),(1756,118211594215559),(1757,122060220833990),(1758,8191336241417409413262),(1759,98966247743509),(1760,195719848296484),(1761,7121262956101197283358),(1762,1031427681043259561),(1763,122060220645559),(1764,2150145887743171664255145149112326),(1765,83568588398613),(1766,4058720595960712658961),(1768,1720493267437797486),(1773,122060220711091),(1774,8191322731717166416004),(1775,47833118277663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169c596832d0ff1 0x1b2c39d86108453 0xbbc0968a40865b 0x1c18e87990556) (w 0x131e2f386d50976 0x21743cc8db30ff1 0x1cdc473893d15be 0x131c3fe8b530e62)) (q (w 0x1722263c5a70976 0x8a42f385a71a96 0x131c3548cf705b2 0xb6467b84bb0452) (w 0x33dc3bb80c30daa 0x1b540b983330976 0x131e588803a8453 0xb242638b110f05))) (q (q (w 0xccc502828f02ca 0x131e06c826d0bf2 0x9b406680c706e5 0x1bf45a4854e8b93) (w 0x1db416e873709b2 0x169c2e4878306b6 0x131c05b85f9165a 0x8a406c85f9165a)) (q (w 0x8a636a81730666 0x3340638b950e41 0x9dc1368b0d098e 0x21041a2885c898f) (w 0x2e445ee46a98fe6 0xd1419687990592 0x115c13e885d0e86 0x1d0c5c8862084fb)))) (q (q (q (w 0x1f1c36c85010592 0x27d413e87f90f4a 0x169c354814d0c4e 0xccc26380d90186) (w 0x1b540b982290976 0x29642b587f284fb 0x12ec13e85811232 0x36fc49f427d8452)) (q (w 0x1e0c06c835b02da 0x1ddc3be8919161a 0x115c11484bb04fa 0x9f636a81730666) (w 0x28c45ae8b9f01b1 0x1df4422831d0fc6 0x12ec0038b650fe6 0x9f40b983330b4e))) (q (q (w 0xcaa114c6d50452 0xd0433487650472 0x3704164870310ca 0x21dc6178b1106b6) (w 0xcae0a68d570ffa 0xcac3bb8d1f0f05 0x182c06c85e50bce 0x189c48c8b0d0c0e)) (q (w 0x5cc199827d0452 0x1b540038b650b4e 0x2bb444a41738976 0x179c1998d570453) (w 0x181c58180d90bca 0x146c49d8627161a 0xcae09687c484fb 0x92c114831d0f5a))))) (q (q (q (q (w 0xf6c4d24229800e 0x1bcc0d98b95008e 0x139c0f387190192 0x1eb447f830f0282) (w 0x1c4e088951bbe 0xc82023cb650daa 0x184c39e86991a96 0x36413684d905ba)) (q (w 0x92c02383330452 0x1e2c400827d1092 0x12ec36a8b6502e6 0x5ce3e38848808f) (w 0x2da2114c44b1b6d 0x9d45b0427d8612 0xe641df4309902e 0x33dc43d430f8b02))) (q (q (w 0x2cb42f1830e8643 0x17c428a849e865b 0x17343fc44c7855e 0x1ddc4f087e30666) (w 0x1b5425d8b651002 0x2c4c28a8d0c8d53 0xd4c0d9899c8de7 0xcbc316474d902e)) (q (w 0x17c430382ab0f03 0x1c6428a849f0bca 0x181a28ac6f30e9a 0xab415785e70f02) (w 0x1bcc3a687190a2a 0x1e2a28ac0470daa 0x180418446f38b9a 0x118c56486331a7e)))) (q (q (q (w 0xc2437983328613 0x1b545b285150f06 0xc263f18113008e 0x574199835b1519) (w 0x2e543be8139016e 0x1e0c5f3843908ea 0x2cb4136878b0ee2 0x1c0423a46018bf2)) (q (w 0x17e430085c9174e 0xc2c2634601800e 0x33dc3be44c797ca 0x180406c878b098e) (w 0xc243b886a916ca 0xcb2184c5150daa 0x9f4529432d99ca 0x2b1a13ec26d0e5e))) (q (q (w 0x2f941a98aef0292 0xfd42008761172a 0x119467587eb09ca 0x120443585f108ce) (w 0xbbc1aa86e7090a 0x134c6598b5b0c82 0x17dc2d3816d05c6 0x3244a783528803)) (q (w 0xccc2798401019e 0xfc33144018f06 0x13cc55087e51186 0x1d0c05e80c5098f) (w 0x13346048a810da2 0x100428ac4570b4e 0xc84420440190ee 0x2112190c87b0802)))))) (q (q (q (q (q (w 0x11c57c440199ee 0x2252300c6d50666 0x322421c88491286 0x11c18483210c02) (w 0x1b7a300cb650daa 0x169c46446418252 0x1aa609b8a7a8cc7 0xd2c37346df89e6)) (q (w 0xe1c13d899b13a6 0x287c50984cd131e 0x2254279843908ae 0x3ac02f83528697) (w 0x39c06780c9070f 0x1da40a4834b0666 0x1e2c04185650dbe 0xc8430088c7112a))) (q (q (w 0xc2402386d516ca 0x2cb42f183be8643 0x22544448a1f06fe 0xcca1a5cce50b02) (w 0xd2c67283ab0a2a 0x2d9436a83090642 0x15442ec8bca8a2b 0x272439b893d0dfa)) (q (w 0x145444285a7099a 0xc841a5816d19ca 0x2b42190cb650612 0x1fe421c85a7157e) (w 0xc84400830919ca 0xefa1a5c4bb16ca 0x179c5d285811642 0x160459682050bc6)))) (q (q (q (w 0x1fec22b89310ff2 0xc8440087fd0696 0xc2436a84bb16ca 0x13cc25682948643) (w 0x216413e8af88697 0x9b42fc8007172a 0x335c0658372895b 0xdce13685f904fa)) (q (w 0xd2c1b981390ef9 0x1e1a1a5c007095a 0xd2c57c827d1b3e 0x17243c3434b800e) (w 0x9b42fc827d19ae 0x12b62e4847486e7 0xdce2fc83730f0e 0x2e5442c80cd08e9))) (q (q (w 0x1e0a28ac26d0bf2 0x18b40ec8a290b02 0x14543c5833309e6 0x1456003834b06e6) (w 0x335c05b85cb0665 0xd2c1b9851504fa 0x36413685f9000e 0x12ec5b283090642)) (q (w 0x2162184c0470daa 0xc863c4826d172a 0xc8413e84ad0f11 0x1ffa13ec0070bf2) (w 0x2ad2190c89f1a4e 0x1eac2808cb105de 0x179c1878be51126 0xc8443c8b2d0bc6))))) (q (q (q (q (w 0x1ffc67b884708da 0xc3e44f827d01b2 0x2f943d58d4b17b9 0xa1405b84850be2) (w 0x37042a883550bb6 0x1cf439b86470dfa 0xb8c64a8b530e86 0x224c67b85a7108e)) (q (w 0x3643ff816d13c2 0x221c2fb889f04fa 0x2d9425d86d5061e 0x1ffa13ec309008e) (w 0x9f43c4430f918e 0x5ba023c0470612 0x2a6437f83b900aa 0x296406c416f86b6))) (q (q (w 0xc261b189ca84fb 0x1ae201fc03f01c5 0x27c410940e385b2 0x11c14b80b503ce) (w 0x84e2bd85470bea 0x258a190c4a707cd 0x29ac241434b856e 0x19546e043638bee)) (q (w 0x3621b9c16d18de 0xcd454e43b98fc2 0xf9e313828b0fd6 0x131a242c5f719d1) (w 0x24f422f84710042 0x1cc439b88cf11ce 0x117e37187848043 0x2dc1278a2f0ec5)))) (q (q (q (w 0xc6431684d703e6 0x2d94444804705ea 0x160c16c845f1592 0x36222fc5830c16) (w 0x208222fc45f1a42 0x16dc102447193b6 0x26e439888e70fca 0x221c4428d2101b2)) (q (w 0x160c22f8843058a 0x21d421c88fa894f 0x222419685b70b4e 0x134c2538b65040a) (w 0x160c42182c5110e 0x8162c18ac908be 0x172c22b84cd0041 0x2d22010c8fd09e6))) (q (q (w 0x191c38f82850a9a 0xb8c309873d0e62 0x98c142c4d90186 0x169c35f432d81b2) (w 0x129e17a84d688bf 0x3641318a7d0409 0x14a2102c0471a42 0x2302256c1390ba6)) (q (w 0x2ac225dc7431572 0x26bc4e444c789b2 0x2dc667828a8a2b 0x59406c85d908ee) (w 0x1bf42aa8a2d0a9e 0x169c4e48737127a 0x3622a6cb65113e 0x169c2a68d8516ba))))))) (q (q (q (q (q (q (w 0x227c3ff887906b6 0x2d9402382970bd2 0xb2451c8d4e8a9b 0x191c07681c700a2) (w 0xdcc38180b70cd2 0x1eca0e3c16d1b82 0x9742ca80db018a 0x191c50482a118de)) (q (w 0x98c14b80f914e2 0x349c06c454f82da 0xb441ae4583961a 0x19dc30984fd0b5a) (w 0x3e418088c10c1e 0x1d2c39e8263052e 0xa0c16885628b93 0x36c6a080b70502))) (q (q (w 0x191c50482a1032e 0xc042e4867714e2 0xa5c07c88ab0f5a 0x153c39e40db84c6) (w 0x21fc3d289c90602 0xc745b280db0b06 0x11c58680d9000e 0x20042d3861681b7)) (q (w 0x2c3406c826301b6 0x11c14b85e90a9a 0x36e26c8b65040a 0x288c02a89d91af1) (w 0x9742ca87b3156e 0x31438186690c8e 0x169c1b98555017a 0xd6c131829701f2)))) (q (q (q (w 0x349c3c5405582da 0x246463180d90f06 0x1ddc3c48627161a 0x227a05ec20501b6) (w 0x296419640c5968e 0x11c06288790b02 0x169c05e889308ae 0x71a062cb65113e)) (q (w 0x16546e440db86b6 0x191c0c98bfd04ba 0x28b41b9870314e2 0x98c2d3829701f2) (w 0x2dc6a0419382da 0x124c2048346838f 0x12f42628d0109d6 0x115c43f856508e6))) (q (q (w 0xd1436c86d10e26 0x21fc0c9835f038e 0x24642d380db10ee 0x181c2fc80d904c6) (w 0x283c0a680470c4e 0x181c2fc80d904c6 0x1e0a06dc0470c4e 0x36c3c7877700aa)) (q (w 0x246430385f901b2 0x31431380bd008e 0x361406c4055840a 0x17e44b280d881b7) (w 0x11c63188950c0e 0x1540628627017a 0xb14564888680ab 0x22242fc856a817b))))) (q (q (q (q (w 0x15ec58186070ff6 0x3a2062c2050c4e 0x71e1bc80d114be 0x221c44f830f01b2) (w 0x2f42bd80c50f12 0x11a02ac20500aa 0x1ddc3c5824b1136 0x277456e40bd840a)) (q (w 0x19142ba81e70322 0x239c332861f0b6e 0x151c14b868f0d26 0xbd450a80470af6) (w 0x1df4023824b017a 0x11a05ec2050eee 0x92c05e87850c9e 0x1543be82050eee))) (q (q (w 0x1d6c2d38714817b 0x282c2848bfb0896 0xeea062c53b0a7e 0x210451880c5097a) (w 0x115c63188490282 0x2c0c42140c58862 0x2962062c7f3018a 0x9762fb80d9007a)) (q (w 0xffc571841f0369 0x231c42485470af6 0x9dc0a08047052e 0x108c4e141b58fe6) (w 0x21242a3857b1402 0x2fec1ed82e30f8e 0xa5c0da84dd09be 0x9dc2fb87f3008e)))) (q (q (q (w 0xb8c1e18172836b 0x137426f8bfb072a 0x21220b9c2770fe6 0x5cc0c78c4b118e) (w 0x1fcc12e8277036a 0x2edc06083be82e7 0xd7c33685411172 0xb84467871f06c2)) (q (w 0x152c3e3846f0326 0x160422b829701f2 0x1252060c04704c6 0x96c0c587dd079a) (w 0x6c4500844906d2 0x17d42a380b503ce 0x296406c80c11092 0x213402382970b02))) (q (q (w 0x30642188450fe6 0x62e2bd8a590425 0x21040c58b471091 0x5cc42184570182) (w 0x1e7c18e8845018a 0xbec17f8301108e 0x306177804705ea 0x3161ac81ad107d)) (q (w 0x15417582050181 0xb7442340c1817a 0x318c44f417380aa 0x92c316817303e6) (w 0x211c02382050ffe 0x98c0de417380aa 0x63e43480d88317 0x22220c9c24b0c9d)))))) (q (q (q (q (q (w 0x6b612581931136 0xd6c3b684d90535 0x20043fd81b18b4e 0x2cb401e803b035a) (w 0x9dc2fc8a591b0a 0x5cc5b28205008e 0x4a407341ad817a 0x2dc2d38a41036b)) (q (w 0x2fc20dec2d909ae 0x2a4436985bf032e 0x2a4469897b128e 0x1a3c348873d0e96) (w 0x92c4d6818b1596 0x135c0de88ab1002 0x6b406c826305b2 0x11c14b80f916ca))) (q (q (w 0x65e10280bd0182 0x14c2054c0a90f65 0x6b602a8205032e 0x2d40f389bf0a89) (w 0x98c13b829708da 0x15ec2a385f5008e 0x6442db8c58816b 0x2b8c0f382df0c8a)) (q (w 0x15ec05a884307fe 0xa5c0d688490a8e 0x65c13b80c1008e 0x2d602a80bd040a) (w 0x3061ad85a71309 0x212442081b11085 0x36145b28b2d007a 0x2d406c85f914b2)))) (q (q (q (w 0x1540cb80bd02e6 0x1ef41a6403d840a 0x17842428cfd0192 0x29fc06c405588c6) (w 0x2f613189d0816b 0x36463188231091 0x1fcc28d862d1b0a 0x5ce023803d040a)) (q (w 0x65e4be87e70d59 0x6b643d8ae71111 0x5243a7824d0cc5 0x1e8c1d184b28363) (w 0x198c126874f12a6 0x231c06c81b112de 0x146c3cc87a50872 0xd4c021811e837b))) (q (q (w 0x1c64480896f1942 0x1cf45a94213827e 0x36413182810c8e 0x39c16480b70426) (w 0x6f409f891f0672 0x81402382970bd2 0x1145e141bd807a 0x25bc1a983a30f7a)) (q (w 0x1dfc2758cb301b2 0x1c09f89010e32 0xb4460980a884b7 0x1bf4637829f0542) (w 0x98c3e38a710c8e 0x36439e8737048a 0x12f451089c91702 0x6c42e687a700aa))))) (q (q (q (q (w 0x1ec43d285a70872 0xbbc4ad825b0f32 0x81414b85e901f2 0x2a601e8047000e) (w 0x2e043d384bd00a9 0x1e942d385cd0872 0x3241a9425b800e 0x2a6c43a8cc304bb)) (q (w 0x47a14dc6630872 0x94c04c835301e6 0x13345c08a9b1986 0x1c6411c85a70536) (w 0x96c480813f01ce 0x17a405481bd0472 0x11c0038205052e 0x10a404f4099807a))) (q (q (w 0x118c1d88dbb09c2 0x6c43d3874f00aa 0x96c21c85cd049a 0xe7c60587990f4a) (w 0x146c04c83cd07ae 0x11c14b85e9007a 0x1560038b65040a 0x2e3204cc4d30079)) (q (w 0x27e58183790fc2 0x15427c809917b1 0x205202ac03d008e 0x11642d786e511ce) (w 0x1c6c4fb852107c2 0x1dfc05b84eb0d36 0x1eb409f871901ce 0x3e423684cd035a)))) (q (q (q (w 0x10e44558007052e 0x974073409990f6 0x4fc3de80a98e32 0x209c3d640f388c6) (w 0x222404f80d901e6 0x17a401e80550132 0x11c5b28205052e 0x13e41808d6280ab)) (q (w 0x104c0b787388133 0x76449883310c1e 0x27e21c84cd0b4e 0x5be26680211391) (w 0x2d9443d803d008e 0x6c641187f8835b 0x255c1bc8a5f01d9 0x11c09f81b101b2))) (q (q (w 0x2d94102887b007a 0x15443b81ad10ea 0x6b450387a4835b 0xf4023887710f6) (w 0x1fea0d6cb6500aa 0x231c44a415182a2 0xdfc0a88a1f0ffa 0x29642f180d9077e)) (q (w 0x6b42c08ac9165a 0x2d9402a803d040a 0x226404f889482a3 0x81402388fd0ffa) (w 0x5445b28055007a 0x169c430803c835b 0x27420a8c17302a2 0x71c06c8263185e)))))))) (q (q (q (q (q (q (q (w 0x8140238151110a 0xf40d68b6500aa 0x330c3b4415182e6 0x33c06483530d52) (w 0x149c3d6813f01ce 0x22540e384f301b2 0x15410281511112 0x11c0b981ad16ca)) (q (w 0x113c5ce4055807a 0x149c1b886410ee2 0x8e44dd8a5d125e 0x1f9407885a50e92) (w 0x16dc28d84f314a2 0x122c671842316f6 0x151c02382970756 0x1543bb84390af6))) (q (q (w 0x1e2a0a8c03d040a 0x1543c2815115aa 0xf402388fd007a 0xa401783e682a3) (w 0x27142f084a91a8e 0x26ec3de815d06a6 0x2b243038b810472 0xeac3be87b709a6)) (q (w 0x17dc2d3854b0872 0x1ddc04f878508c6 0x1e1c01e878f040a 0x1ddc2b5805502a2) (w 0x1e2a014c20500aa 0xa602a802916ca 0x29742db83550d0d 0x183c3c585a519c6)))) (q (q (q (w 0x11c22b802102de 0xbe01e8055099a 0xa5c01785e90f0d 0x11c0148783040a) (w 0x33943c2402f80aa 0x1540148783005e 0xa4602803c8053 0x2dec5d54029808e)) (q (w 0xf66a880d8805f 0x362023c13d01cd 0xb2455d40559b26 0x1fea04fc4cd144a) (w 0x2a320a8c7f906b6 0x34d20b7c4390272 0x5ce22484431806 0x35ea0d6c00907bd))) (q (q (w 0x6c63ae80d31226 0x21120dec2dd0fe5 0x3c4f541c785ba 0xd7c0e640138026) (w 0xb245b941cd89aa 0x232c64a89731b82 0x20e44e441d986b6 0x1334060420596a6)) (q (w 0x3e00781ac84a7 0x187a0d6c5bf0721 0x1cec3a4860f05da 0x1b2c0fa829701f2) (w 0x4a12dc6c311ce 0x16fc495429b8892 0x1e9214fc5ad0992 0x94e3d387ad04a6))))) (q (q (q (q (w 0x21ea150c2d9094d 0xb461718b530cbe 0x136c16fc0230cd5 0x30842a880190992) (w 0x29842a189c90b76 0x214c168865f10f6 0x1d0c46b88cb10fe 0x21f457e87450e12)) (q (w 0x812168c4eb0052 0x8162dc85bb033a 0x1364264840905bd 0x27245fc8c210aa2) (w 0x214c43d8a610a86 0x2c5c1f0865f10fe 0xb4443b85070a16 0x232c46b87090e2e))) (q (q (w 0x2bf43a187450e8e 0xb46275802910fa 0x3641718b27180d 0xb7e2c68a591592) (w 0x24b2176c0730f19 0x11dc1d48457154e 0xf1c1aa8b1d0842 0x136406182ed0792)) (q (w 0x14bc2f380d91116 0x182452c8ac90a5a 0x24f457e88351236 0xb7c398873711ce) (w 0x197c2a4858d0376 0xb7e01484eb05a2 0x2bf4176c8e916a5 0x32c44fe888a861f)))) (q (q (q (w 0x364014817705ea 0x13645158842865b 0xb8c3a188d70c26 0x364196884b15fa) (w 0x13ac0d383830052 0x362168c2df05a2 0x257c3c142df834e 0xcc617a8734865b)) (q (w 0x174435381fd1101 0x1c5c0b1865919e6 0x1ce420688e70dfa 0x272447d87310e6e) (w 0x169c2dc831b0a86 0x189c0a68b0882c7 0x239c35d81a083fb 0x104398823f048e))) (q (q (w 0x1f2c6488b39071e 0x7f4420817705b2 0x197c43d8a610b72 0x21fc43e87830076) (w 0x23321a2c1bb0052 0x35fc1e2842b06aa 0x28ac1a2434780e6 0x1e340bb82de86bf)) (q (w 0x2acc6d843618052 0x2ce45a981910e62 0x17d406c878b05b2 0xd84196877b0bf2) (w 0xd861a280290f1a 0x169c3e5837f068d 0x22521a3c5b90a86 0x17943d6849d176a)))))) (q (q (q (q (q (w 0x163444486091b4e 0xb442c683470cbe 0xb7c1a242d1868a 0x1dac5de87ae868f) (w 0x11f4094814b0282 0x1364309873d0d32 0xb44445834705b2 0xd14014835f06c2)) (q (w 0x43c08b879e85a3 0x196407581290282 0x1cc432988e715fa 0x30c17186130e7a) (w 0x1cc014884b09b2 0xb7c1a283831086 0xb443be8ac9068a 0x45e1a283830b1a))) (q (q (w 0x24aa168c1771065 0x10fc30d43458b5a 0xd7e2fa895e868f 0x11f417781291419) (w 0x11644ea43618556 0x16cc37382fb12c6 0x283446f85c30b8a 0x150c4c388dd0a46)) (q (w 0xd8441286b5099a 0x18242f3877d00e6 0x212c41e884d0b1a 0x69c06c84cd0052) (w 0xd7c42488471086 0x10dc15f4361822e 0x169c4e488fb0e62 0x13dc15fc5430b72)))) (q (q (q (w 0x20f42668af10916 0x211c014884b109a 0xd7c4248361022e 0x1b1c4e443619086) (w 0x207c15a436991ae 0x167415f84d10a3a 0xad62d3854315fa 0x1744204821b08e1)) (q (w 0x1c5c0f78bf90b52 0x1d143a388d70e12 0x69c06c82b50e86 0x45c443888d10ae) (w 0x7be2d380291116 0x240406c89c70f59 0x69e3c58073034e 0x20d210dc6cf154d))) (q (q (w 0x59467987af062e 0x1cc480821b044a 0x183c39b86fd0052 0x18242f2891b0b4e) (w 0x16e415a421b8b1a 0x20c3c6878f044b 0x22641128896856b 0x20c01482b50436)) (q (w 0x169c307873111ce 0x13cc61183768437 0x183c39888e70436 0xd7c0d385a7099a) (w 0x19d41e441a786c2 0x30043a1842b1196 0x2cba10dc5a715fa 0x30e40ef82390322))))) (q (q (q (q (w 0x78215ac0730b1a 0x1be411c899907b2 0xad40b28cf31682 0x1e242dc85a700e6) (w 0x163401488a1113e 0x7bc279821a856b 0x2dd4444878500e6 0xd7c15a81a71116)) (q (w 0x69e2c681170052 0x91c2d581711681 0x86e57080da83df 0x1fea15ac37f16dd) (w 0x189c10d43178436 0xd86681847e86bf 0x2c0c3fd43718d2a 0x1fe21afc62706be))) (q (q (w 0x286457e437383da 0x614174828c86ef 0x254c063834286f3 0x1e643aa80471986) (w 0xd7c3ff812f026e 0xd0e3bb8acf0252 0x19c03787c31bb9 0xe0e0148cc31202)) (q (w 0x1fe415f8cbb1001 0xa440188050fea 0xe0c3bb42bf899a 0x13ac55f84f90f32) (w 0x200c3dc85b918fe 0xd7c3ff84cd0052 0x8e432e43838686 0xbbc16482bf0672)))) (q (q (q (w 0x1f9432c89ff0b3a 0x239c01488030b72 0x14a437587170dca 0xd0c1c18755087e) (w 0xce61af87ff099a 0x16bc2d682410f21 0x262454489ff0eaa 0xafc3cc84390286)) (q (w 0x13cc27b84ef09f2 0x1fd419c85b918fe 0x13340148803100a 0x50e1a1835f0ffe) (w 0x1d54661882901cd 0xd7c3ff81370eee 0x238c09481430ff6 0x2afa120c35f0ffe))) (q (q (w 0x134c63f84eb0c66 0xa440185b90ffe 0xd7c0a187fb0482 0x8965c782248287) (w 0x20a41fa839b0d89 0xd9c2318c3508fe 0xafe1c98c0a8483 0x27b219cc1431011)) (q (w 0xdac46843438726 0x1fcc0de869c86bf 0xe4e3f9812d0707 0x18ac2dc80291005) (w 0x50c09c87f2872b 0x50c316821a8763 0x13463b421b8a36 0xeee24e8dad0942))))))) (q (q (q (q (q (q (w 0x24da10dc21b0ff5 0x4e43fc8ac30872 0x18cc12084eb09a6 0x6f41e8851b0fe6) (w 0x1ddc10d81430bee 0x11b44aa87768437 0x23bc1558cfe8483 0x1fcc5b682dd041e)) (q (w 0x90406c85f70286 0xaac28c87f0877f 0x50c3f98b6d041e 0x90406c85f70ffa) (w 0xefc34788e70436 0x13c4100834a841f 0x26ac087821d09da 0x194419183291492))) (q (q (w 0x27ec56186910dce 0x1fca100c2d909a6 0x1ff4269814301c6 0x50c3f9820f0272) (w 0x6f435c40e38436 0x38c3fd84cd0286 0x38e1d8821b0ffa 0x2922107c2d90c85)) (q (w 0x22fc0de81390642 0x1a6446786e70e76 0x1b3436189210d96 0x200c3fa84570912) (w 0x2dc0a187f30052 0x14a41f481108437 0x27ec56186e70ca2 0x6f426981390402)))) (q (q (q (w 0x20143fa821b12aa 0x80605b81430fe6 0x36dc28881330f31 0x2554231849d1a7e) (w 0xafc6db421b8ff6 0xe0c3f8421d923e 0x1fcc09c84cd0612 0x83c06c81bd0286)) (q (w 0x8043fe821b099a 0x2dc07181430fe6 0x86e14a80d88403 0x32d2100c2010eed) (w 0x6f44ff4241827a 0x1bbc12087550876 0x36dc3e185130742 0x13340a18029123e))) (q (q (w 0x1fe407182010762 0x90454187988483 0x1fec26681430fe6 0x133454187f28483) (w 0x9043bb42bf8286 0x87415f87988483 0x87607187fb0482 0x18cc25585131b6d)) (q (w 0x50c3f98a830f32 0x8742f084bd01c6 0x9c406c40e38402 0x18242ab8cd68403) (w 0x6c448284810be2 0x6c606c85f706c6 0x33fa10ec2d91549 0x50c3f982ef052a))))) (q (q (q (q (w 0x50c0de8ccc8483 0x9c607184d30762 0xaba14ac1310c99 0xafe0a08a3f1936) (w 0x362184c72f01b1 0xa4406c428d851a 0xa3e14780d88523 0x362173c2e701b1)) (q (w 0x34406c42e985d2 0xa2e14580d881a3 0x36206ac27701a9 0x32c06c40c7818e) (w 0x33606680d88197 0x362069c0d301b1 0x17fc06c43218bf2 0xd8e2fe80d88697))) (q (q (w 0x3620bec17d01b1 0xa2406c426d84da 0x9be13780d88513 0x3620bfc17f01b1) (w 0x62406c4185830a 0xe0e4d380d88313 0x3621dfc86f01b1 0x2c3406c43c3940a)) (q (w 0xf5e5b880d887a3 0x3621eccb7d01b1 0x11d406c43db971a 0xf865d380d887bf) (w 0x3621f3cb3b01b1 0x2e1406c43e995ea 0x10265c580d887ff 0x362206ca2501b1)))) (q (q (q (w 0x1eec06c4413982a 0x108647b80d8883f 0x362211cc6501b1 0x326406c408b8116) (w 0x10c66b780d88853 0x36221bcc2b01b1 0x9dc652444f9ae2 0x11be35e80d888b3)) (q (w 0x3621bdc37b01b1 0x25bc06c41cb8396 0x11d64a980d888e3 0x362159c2b301b1) (w 0x125c06c447d989e 0x12565f380d88927 0x3621abc35701b1 0x296c06c44979b8a))) (q (q (w 0x131637b80d8894f 0x362139c27301b1 0x48c06c417982f2 0x13564bb80d88247) (w 0x362270c7d301b1 0x25a406c446188c2 0x13c613b85f289db 0x36215dc2bb01b1)) (q (w 0x8d406c450993ae 0xb613b802c846b 0x362213c277084d 0x9dc324415d82ba) (w 0x14b66d480d88a3b 0x3620d7c1af01b1 0x354c06c45319306 0x151643180d88a83)))))) (q (q (q (q (q (w 0x3622a6ca6b01b1 0x206406c454f94ca 0x158e53c80d88aab 0x3622b5c85501b1) (w 0x27406c457b8d62 0xc3618680d8813b 0x3620c1c18301b1 0x2a1c06c40918122)) (q (w 0x84e10980d88b03 0x36204fc09f01b1 0xde406c41d983b2 0x9de13b835e86f3) (w 0x222a06cc24101b1 0x15ea120c8910052 0xd7e07380eb00c6 0x1c8a2c1c2fb146d))) (q (q (w 0xabc06485ab966e 0x74c0db45bb81ce 0x172607582ad166e 0x225401481fd112d) (w 0x189c30385f503fb 0x174e44985d1913a 0xa6a2f1caa31635 0x12c407d429b8886)) (q (w 0xbe4127855881f7 0x118c2fd83608887 0x156627988ac86c3 0x17a61cc8d8114e5) (w 0x17ce25583f50f81 0x17e62698ca91371 0x22d22fec8d71921 0x31f417188af061e)))) (q (q (q (w 0x118c1b384e11266 0x2c4c1cc8c6b09d6 0x21cc684879289c3 0x2c142318c410bff) (w 0x4427086fa8c03 0x17fa270c6010023 0x118c62083671266 0x18ac29b45ff8022)) (q (w 0x11340a784ae8a6f 0x342400485070a6e 0x118c56c8ad319fa 0x168a004c5ff09c2) (w 0x118c620800905d6 0x337a004c01109c2 0x177c1a940118736 0x118c56c8012829f))) (q (q (w 0x2600484df09ba 0xad2257c2491399 0x1fec481841700e6 0x31ec21589990dfa) (w 0x272447d87310e6e 0xad62d3856516ea 0xba420182350101 0xa2c01b84090292)) (q (w 0x624214806b06de 0x6261188bfe8103 0x7b211ac2e3164d 0x6bc45a836f8a02) (w 0xb54457440395da 0x100e41d82d58806 0x1fb4204c2bb0435 0x1fb409144299076))))) (q (q (q (q (w 0xd6c3e688ae8247 0x350445344dd915e 0x136420686e7118a 0x22bc1ad84dd016e) (w 0x1fb41f084250852 0x28a206c83b0f26 0x1f0403a844b00fa 0x3ac69f80950c32)) (q (w 0x11ac3f6814d1516 0x9d469c81eb03ce 0xbbc6b2407d90e6 0x44c03e88a70556) (w 0x1f61d5887304ea 0x2560a689c7114d 0x25438c807d1aea 0x25ec490859a80fb))) (q (q (w 0x20ec03e889c812b 0xbd4519407d8806 0x21dc1258d148147 0x1c5c09d8765159a) (w 0x184c39e87390d32 0x1ea416c84cd0f0e 0xc6457c413b8266 0x4ec44281e78a36)) (q (w 0x227209dc89d0ffa 0x4ee09d88970052 0x34444e84611591 0x17ec14785f119f2) (w 0x333c581440381a2 0x211420180d1113a 0x10a665d889c8807 0x1d9421d8a630bf1)))) (q (q (q (w 0x4a409f89930292 0x21dc201884501ce 0x11860cc89de8807 0x1ea2201c4290805) (w 0xa444b84e7052a 0x2112214c7fd0492 0x1ca43b284290ba6 0x14449802500d2)) (q (w 0x962e88844800b 0x28bc3b2860d107d 0x197c33f88948853 0xc067857b110a) (w 0x13760148897022e 0x1d9432f80c51129 0x9408b84dd145e 0xa414a8896818b))) (q (q (w 0x52c3d487650492 0x1ff401280ed0282 0xcac3d44295818a 0x15ec442824b11fe) (w 0x3143fe8295019e 0x12012c003004a 0x1ff2002c0250a36 0x9618c88950802)) (q (w 0x1c4c41f864b0ec9 0x9408b85a70bfa 0xcea012c89d112a 0xc640e340c58b4e) (w 0xa40628896852b 0x31617a8117112a 0x31444280d10851 0x31644a8117052a))))))))) (q (q (q (q (q (q (q (q (w 0x225c06280a30ff9 0x2fb2062c8950052 0x9b414ac2ad0636 0x225c01280c5105e) (w 0x9644a889d0052 0x9b4177856d1921 0x2ea40c882ad055e 0x169c062c5b90636)) (q (w 0xbb617686588657 0x227401281fd1089 0x9d40a085aa804b 0xbe415582af0f52) (w 0x20bc0e381f705de 0x211412585b91026 0xa444b87fd0ba2 0x17d4027889d000a))) (q (q (w 0xc92002c89d004a 0x133405340259546 0xbd4312404f8b4e 0x7f609785f8814f) (w 0x21dc21c84d31311 0x169c00288931456 0xc9644e8029112e 0x13e266804f0449)) (q (w 0x216c44c8325110a 0x144498029112e 0x227432f8895113a 0xcee09b881a864b) (w 0x1ff427c89511089 0xa444b85b9064a 0x10060028893113a 0x5243b2843f0bf1)))) (q (q (q (w 0x4a4192813b108a 0x14449811314c6 0x100420488948853 0xc943fe87d714de) (w 0x224c0898a630252 0x22740148897000a 0x134c43544018852 0x298c0a487650853)) (q (w 0x23543a4892f0226 0x144498401105e 0x21140e38b7889bb 0x298c200882f09ba) (w 0x4a400288930226 0x86c17780248227 0x1d9412481290276 0x71c19287fd027a))) (q (q (w 0x224c269813f108a 0x9608987a9000a 0x134c0e381291549 0x4fc4228025105e) (w 0x1444981130f52 0x1409d8892804b 0x134c4494113864a 0xd7c43b413b800a)) (q (w 0xd22089c113004a 0x10e419287fd0496 0x44e00288930226 0x4dc2dc824d1b99) (w 0xa444b809d0eca 0xc943fe80051126 0x4ec44e8113108a 0x27401280e6813b))))) (q (q (q (q (w 0x4ee63088d4813b 0x2dc06785bb14d1 0xc5417788950806 0x1ff401488970cb2) (w 0x44c4428025064a 0x191c47386fd113a 0x26e439e87310e6e 0x274002889305c6)) (q (w 0xb8c6478426800b 0x27400280c308da 0x96100828e800b 0x61c2b08217006d) (w 0x1dbc1268b34806f 0x22dc44e88b51076 0x1ed427484e4813b 0x12f41e682d91742))) (q (q (w 0x1194315889d10a2 0x161c1cb83d51ada 0x1bb41b583c10792 0x44e00384631a1e) (w 0x35b40898d8b0fd5 0xf041cb83d5069e 0xdac68780070dda 0x44c2da82728227)) (q (w 0xe5c1ea834f006e 0xf042f685fb079a 0xdac68780070dda 0x1bb406880e8806f) (w 0x3a2089cd0f000e 0x343c00386ed08f6 0x4a41d28808830f 0xab469741c781d6)))) (q (q (q (w 0x134c30a873d0c8e 0x21441718d1d114e 0xb405b85a5038e 0x2aac08981871ada) (w 0x15f401b800f0752 0x34c41e483c10b0e 0x17b42f8836b0bf6 0x1c376846308ca)) (q (w 0x2f441d402d9a1e 0x1ed417788ec806f 0x178a05ec9010556 0x2f442881138272) (w 0x16942b08165006e 0x22d417184d31312 0x11642c38809114e 0x17c41b585fb019e))) (q (q (w 0x5cc21586ed0bda 0x343c2328007005a 0x139201bc463000a 0xb8c08940bd87ea) (w 0x15f401b411389a6 0x5cc05e8d6d04ee 0x1c6878465005a 0x5ec1fb85b4806f)) (q (w 0xdac2fd89cf1252 0xde01b802d0bda 0xa043af85db0b79 0x31a42ea417b8422) (w 0x4dc12685b909e6 0x202445388b50ede 0x2f42184187800a 0x11940168173006e)))))) (q (q (q (q (q (w 0x4a016cd0f000e 0x260426f8c0317e6 0xd4c031875106d6 0x17ec016836d1a1e) (w 0xf04025820c806f 0x71e2be8d5882e7 0x12841e084ab0179 0x78205ec0630736)) (q (w 0x13422980eb0136 0x34c41e287eb07ea 0xd4c01b80630b16 0x1d442fd836d1a1e) (w 0x7f2026c36b005a 0x365c45387b514c6 0x4bc27a89168137 0x83645387b507ba))) (q (q (w 0xf8c661862f0135 0xf6420c84531976 0x343c1a98037017a 0x10ac1b585fb06da) (w 0x26e016875107ea 0x21440a481210419 0x4c2f984b10226 0xfd421584bd08a6)) (q (w 0x61a090c809114e 0xf142c38121088a 0x12f41ec842b0136 0x2f40028063038e) (w 0xdb46878353006e 0xdac01687510bf6 0x4dc294409b809a 0x1dbc3738121887e)))) (q (q (q (w 0x12f409f817307ba 0x13d40fe418780c6 0x5ca0e3c8a70f6a 0x71c21f876f0292) (w 0x20240898851030e 0x26c1e48587114e 0xdc05e8005009a 0xf64687835300c6)) (q (w 0x33e42fd836d06d6 0x1e4a016c02d0ea2 0x1e4a026c02d1976 0x1194007409b805a) (w 0x13cc640400f88ce 0x66c0ca888e817b 0x1c1c39e856f0c8e 0xb8c2dc89fb0c26))) (q (q (w 0x1ffc13888088227 0x32b42fd880082e7 0xfcc00784830696 0xdc42c8400f8902) (w 0x17dc319850b0a0e 0x38c3ff800908c6 0x17dc30488090052 0x1cf44ed40e39012)) (q (w 0x20220c3c647137a 0x3440d841c79592 0x235c30984bd0eee 0x1fc40bb8a910e86) (w 0x200c2dc81430fe6 0x1dda0d8c8090052 0x2320fec7b90a12 0xd6430f875505de))))) (q (q (q (q (w 0x1cf4398869911ce 0x1fcc25e86950c26 0xa440185b90286 0xafc3bb408d9012) (w 0x200c2dc861f05de 0x8360d888090052 0x1d4c05b800f0a71 0x176c3aa8281028a)) (q (w 0x161c3fc83cf1b12 0x1c2438b8b531002 0x1d0c3a2874711ae 0x7f40c3808d041a) (w 0x20142dc81c70362 0x1fcc01488030fea 0x202407187fd0286 0x3e4048143037a))) (q (q (w 0x1e617980df00f1 0xbe4046c1bd0645 0x1ff456f874b0d32 0x20240a187f301c6) (w 0x20240a187f3025a 0x310a007c00f0f32 0x4b40d8cadf05f2 0x3c13887fe838f)) (q (w 0xb43bb400f9012 0x50c0de830e83fb 0xa4401800f09d6 0x7f41b9420d9012) (w 0x3c275820d1002 0xa440180e30ffa 0x31d43a1400f9012 0x6f400787fb15fa)))) (q (q (q (w 0x1040d040e38672 0x68601488088083 0x29a071c0e31006 0x201433884bf0762) (w 0x1fcc00787fb0fea 0x2c8c32e40a78286 0x16e40538247040e 0x1c42053c1430fe6)) (q (w 0x29c2e781fd9a92 0x20240a187f319fe 0x10e440185b90fe2 0x29e27584f70776) (w 0x1d54103cd450eed 0x836275842b087a 0x85e177840519fd 0x9262dc89991a92))) (q (q (w 0x36243aa81450f91 0x2a2c6db82490e22 0x13ac20385030f32 0x50c3f988030b72) (w 0x14e434482288493 0x1e642828145094a 0x5163ff848b09d6 0x1b840a284fd0721)) (q (w 0x173c3aa820303ca 0x1fd44028d890baa 0x7f20a2c1430fe6 0x16e43888999042e) (w 0x81a0f2c1430fe6 0x36240a287550856 0x50c3f9824903ca 0x13ac05387ff1012))))))) (q (q (q (q (q (q (w 0x68440185b901c6 0x14e4094808c814f 0x36da046c1430fe6 0x23422584471516) (w 0x50c3f98d890eaa 0x1d1c34c87171012 0x200c2dc861f0e96 0x51c0938798811b)) (q (w 0xbc417e87f10fe6 0x5cc1d5808d05f6 0x7f432e408d89d6 0x50c3f982f7047e) (w 0x49e40188090b72 0x29c093820d0ffd 0x49e07181a1011a 0x1fcc0f2823f0ba9))) (q (q (w 0x29c09388090286 0x38c27585b9011a 0x1fe2046c1a11006 0x236404808d1976) (w 0xe544c486bb0721 0x50429d85390856 0x1a6447383810eee 0x1364309873d0e62)) (q (w 0x13ec27f8799037a 0x200c3f987ff0a02 0x2024014814304e2 0x38c275808d0ffa) (w 0x23600787fb0fea 0x2bb44f380d90ad9 0xa4401800f0ff6 0x36f2053c1430fe6)))) (q (q (q (w 0x25044cb846b0626 0xa405387fd123e 0xeec1c987f0814f 0x50c014800f0ff6) (w 0x3645da87fc81b3 0x3c3fd80a70f32 0x1ff2053c1430fe6 0x36601488031a76)) (q (w 0xbe409681bd1395 0x12f406c850d0f32 0x3660a187f3011a 0x29c299800f062d) (w 0x29e3fc808d01b2 0x202206cc8db0d65 0x138c04640a7814e 0x1a7a046c0a7001e))) (q (q (w 0x232053c5b912ce 0xf02046c8091976 0x544037844d0ef2 0x105c3aa877706aa) (w 0x1cdc34c86fd06b2 0x5cc0de86150e7a 0xa40a188030fe6 0x200426c85a71012)) (q (w 0x3e00787fb011a 0x11dc2ee89b119a1 0x1f02046cac30d96 0x372c3c240e38a0e) (w 0x50e0538472824f 0x1dba0a2c50112fd 0x92c127800f145e 0x1e60968078828f))))) (q (q (q (q (w 0x2fe2043c13d010d 0x2514441415182ae 0x2d4c4748ade82af 0x686581879282e7) (w 0x300400784390659 0x1e2427c85a714de 0xa42fb86270f1a 0x1dc43c581a10f26)) (q (w 0x2c143c941a18616 0x6f408e8788837b 0x1dd417781a10576 0xaea08ec30b0ee2) (w 0x4743c2877515c2 0x196426387428343 0x1e2c3c280290f1a 0xbbc08e81a10f26))) (q (q (w 0x68624b800e823b 0x5ac0bd8a951849 0xa1c2ed826504ce 0x5542a2417b8502) (w 0x15fc1c1857f0f7e 0x20b446087a682ab 0x22740f688b4837b 0x7f6002878683cb)) (q (w 0x1c32101c73f0c3d 0x30c046420785de 0x1084008834c811b 0xf6c26a82b3083e) (w 0x2c0c453401188c6 0x203c1dc898b041b 0x118c068834b10da 0x46002801107b6)))) (q (q (q (w 0xd3417380fb089d 0x11bc1a584d5086e 0x3ee0688d2907b6 0x3a40a687951705) (w 0xf6c1fd80d101ce 0xdd4008421788de 0x141ed821701f6 0x8a606d88a68023)) (q (w 0x3a124c0cd01d1 0x235c25d41e383c6 0x229c1e188310c26 0xf5c16484d90a9a) (w 0x34a43d58249004e 0x440028887019a 0x21ca013c0cd1a82 0xf440a6824988e2))) (q (q (w 0x99c238872a84cf 0x11ac35b4271804e 0x1cac2278271027e 0x9e002802704ce) (w 0x1d9c00784eb17a1 0x21e402f80611706 0x1752133cd1b01d6 0x21e4007843d049a)) (q (w 0x272444f8cbb0b12 0x1d0c3a388d70e2e 0x1d9c41883010cb2 0x99c48481490ad6) (w 0x9f445085b909b2 0x155c1be42678052 0xc20d8343078e 0xd0a138c0630942)))))) (q (q (q (q (q (w 0xe8c23c427386fa 0xa1e0bf800e84ef 0x144438267114d 0x22d2008c0270022) (w 0x26842db85b904ee 0x220c007824d087a 0x1dbc41d87b50602 0x143402f8b3707a2)) (q (w 0x35d40308b8309d6 0x440a68d1b01d6 0xa42008c005004e 0x60a013c0c70402) (w 0x4fc072418385d2 0x9de12a821a84cf 0x2d606882170169 0x13e44e488d910d5))) (q (q (w 0x1ed445784d30ede 0x1cc48083570292 0xa3e00382df0ac6 0x21ec014822510f9) (w 0x222a159c88310fe 0x10e42d385cd1312 0x1c6403087ce8577 0x94c09f890108e2)) (q (w 0xaec454837709f2 0x10e428d81cb000e 0x30445742538052 0x20c15982531122) (w 0x44147851b0396 0x1841a94253800a 0x25c421242b38e32 0x2643da813f039e)))) (q (q (q (w 0x3d441d815502f2 0x5fc32f86290246 0x146c129836306f6 0x134c008828f000e) (w 0x27c3a140f58022 0x27e20688d506b6 0x48e26780990819 0x4dc4c683550ab9)) (q (w 0xc1c3b780b7030a 0x1ed42d2808b061a 0x8e421c81231702 0x158c1a0833d1106) (w 0x224426683630fda 0xd1c3b74155816a 0x4a409f81490f6a 0x20ec28d862902aa))) (q (q (w 0x224426687ed0812 0x346c1244155816a 0x96063802482f3 0x3d400881550009) (w 0x4ec3da4155915e 0x85c07d413b827e 0x47c28880fc81f7 0x924005808f024a)) (q (w 0x224409187b5060e 0xba40bc888301f6 0x134c09d842505ce 0x1fb4204883b0592) (w 0x4dc21d89fe811f 0x134c13380670ede 0x3f404c87b481fb 0x220a091c0cd09a6))))) (q (q (q (q (w 0x23c06681230102 0x102441d81550592 0x1fb40088005115e 0x23e03580e88103) (w 0x1ed446a83e11075 0x239c047888301fa 0x109426986130e62 0x3f606687ed0592)) (q (w 0x1ed404f808f1105 0x2d41eb889104ce 0x334008800501fa 0x220c4b5849e811f) (w 0x10ec4c640b58fda 0x17c414640fd86b6 0x4dc07e80b50bca 0xa2c05b80c7099e))) (q (q (w 0x1407d88910022 0x1d5c13884b28247 0x220c0ab896b1202 0x21cc267813701fa) (w 0x4428d80b7018e 0x1407d88910fda 0x3a4040808f0ede 0x204047876f0246)) (q (w 0x4ee1ad819681fb 0x5566948a6d0939 0x113c0aa813f01ed 0x5e4031887308d6) (w 0x7ac07e813b1106 0x3c0918165031a 0x23c07d8891099e 0x3d4040854b000a)))) (q (q (q (w 0x25f2031c76f0022 0x4fc0bc888306b6 0x239c4f488d50f6a 0x184c41d87310e6e) (w 0x18c16482e904ee 0x133c3f6800f0ede 0x1404780fb1122 0x18e00880f50102)) (q (w 0x1fb428d86290115 0x1ed207bc01100c6 0x5e444180f7013e 0x3ec44880630292) (w 0x440028081011e 0x11c423a838680c7 0x31e40de40818292 0x121c29286e511ce))) (q (q (w 0x2ca047ca9b09a6 0x84c08f8a7503e2 0x13ac1bc808f060e 0x2e0c2f8845508d2) (w 0x3ac05b8043044e 0x16441a9840901ce 0x3ec05d856308e2 0x27e13782c68087)) (q (w 0x27c0fc81850431 0x12dc25a823700fe 0x12c28b85c70eae 0x127c69f849d0b4a) (w 0x1fe22a860f1b72 0xf407485f1044d 0x1fa059c27d0052 0x149404786e711ae)))))))) (q (q (q (q (q (q (w 0x1fe54d84d30a36 0x12c11b837903f1 0x171c69585f1013e 0x127459285eb0942) (w 0x1fc27583a1175a 0xa405d83211976 0x4fc09480fb0102 0x2dc19783370ad6)) (q (w 0xcd404883530166 0x1d5c139404b81b6 0x16444b584a10966 0xcd404883530096) (w 0x146c07d8043027e 0xa405d832104fa 0x2ca021c08101b6 0xe9c6ed404b819a))) (q (q (w 0x15842da83cd0eae 0xf9c2c885ef0512 0x34a402583350ac6 0xc06681830772) (w 0x36c13e83210086 0x1407a80630052 0x331a008c0110a36 0x18a41f440438292)) (q (w 0x9a2025c13f0fda 0x18e008813709a6 0xc1c031804b0edd 0x12e28d87ed05d2) (w 0x20ec3da84cd1a21 0x2372031c457114e 0x4427a812f09a6 0x1fe45785a7114e)))) (q (q (q (w 0x2063da88c11075 0xa441a8b3d0f5d 0x134c4cd40818102 0x5d40408749125e) (w 0x27e2040c01109e6 0x20d43d7812f1976 0x1eb2047c02910fa 0x32ec5378a550036)) (q (w 0xc844af800f04fa 0x4bc26980bc8123 0x13cc04780910f4a 0xb403f408f8022) (w 0x1ed403188911106 0x18e0088081011e 0x227c03fc65f001d 0x1c2415282050332))) (q (q (w 0x1d0c3a28a7111ae 0xc0445082610e96 0xf406f85011182 0x228c41887ab0052) (w 0x440418063114e 0x13cc09786d680c7 0x229c3da8891115e 0x104c01e84c506c6)) (q (w 0x3504008806304da 0x934357403d9a52 0x18e45088790ece 0x2063d585271061) (w 0x20ec3da84d30131 0x24653183bc811f 0x42040c0810021 0x22dc00c40998dba))))) (q (q (q (q (w 0x134c2798a84813f 0x186c3da40b38ec6 0x10fc09b883b0096 0x2cc581876f09a6) (w 0x221a025c2c90022 0x8a2025c04b041a 0x8418840b39a82 0x13342798613131e)) (q (w 0xb24008804b0166 0x23aa010c03d1a82 0x12e24584cd14c6 0x12c41880ef0f55) (w 0x20b400d84228097 0x440148b031116 0x22c04b808f001e 0x4bc048408f800e))) (q (q (w 0x20404781cb0846 0x22c1f482ef0096 0x1c01080970292 0xf416480110916) (w 0x8601e8ccf1a82 0x2dd412088bd10e9 0xba412a82aa8097 0x204401e802104da)) (q (w 0xccc44840218042 0x206280830e807b 0x22e010809912c1 0x3c44183850139) (w 0x20c6b38d1b1986 0x53404585650916 0x8406680c706a6 0x12543da408b8022)))) (q (q (q (w 0x22c68d888305aa 0xd4c0a6801112c2 0xf4401080cd018e 0x23e2b58d1a8117) (w 0x20c44ae812f12e9 0x1e9a048c0b70036 0x346a04bc7ab0b96 0x24404b4099827e)) (q (w 0x23c04c80d1016e 0x31c1a9808b0022 0x2582048c021019a 0x8405b80910e3a) (w 0x246007808b0022 0x4418c81a7013d 0x2441d5802101a2 0x221c26982b4812f))) (q (q (w 0x542c088890116 0x24401080d1012e 0x540ba8956802b 0x344008808b110e) (w 0x8841ae40918042 0x16b45db899911ce 0xb9416986c309f6 0x2bdc1c281ed1502)) (q (w 0x228c43c84d915f6 0x2dc04184570b96 0x24400a808b0042 0x18400740158022) (w 0x2461368b948117 0x2ac27d87ef04b5 0x115c6068a171502 0x1b0c47388cf09b2)))))) (w 0x20c57b86cb0e76 0x22d4048883b016e 0x31c0668873002a 0x24600888830042))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769950938648330244),(2,14362550358),(3,163),(4,123709488275657),(6,5829828726513952366625),(7,1376296),(8,106113140441140),(9,14631420108),(10,106113140580404),(11,3800484175735572308009),(12,761166616981053492),(13,463918594066292767),(15,477417298320597024),(16,106113140949044),(18,1098981673440272436),(19,1098968479300739124),(20,2040039),(21,62870636594532526574338181),(22,125908377215129),(23,8560329705973928763527),(24,896314743211597958),(25,604184865318429938479321612437),(26,1121514519010779269),(27,1031448024021803161),(29,9187491968584946090036),(30,14228578388),(31,25692293347692855668432917),(32,262464748901864310168371920935),(33,106113140924551),(35,87421443276945),(37,8486457146985069338708),(38,15369674953),(39,32040334703983751747772482),(41,33249039036551113044467744),(42,136904231616564),(43,262472608284849956900842233900),(46,732882265434502356687866871812),(49,569520125296519546299939627016),(59,47189744013587044282383003897085198353),(60,391848905400557599),(61,262466260059102798556430442500),(62,614076595801431554866893201439),(63,16711983144),(64,463926292795326495),(65,67),(67,67707225388769673464651911),(68,1121512867729973332),(69,84121834545192),(70,3394583752918641901621),(71,75263048731423641030418484),(72,9150485886598552133684),(73,8302021209459294101648),(74,15384998935372755279892),(76,905329638645112967),(77,136354811519177),(80,11363865418738468012068),(81,463926291318890537),(83,1720571884666150995),(84,117108727029894),(86,8191210140627843063955),(87,73752813911220226362613907),(90,9150553449938342150216),(93,1884323),(96,55531511914569),(98,824218112349741121),(99,84122639949876),(101,117107988783156),(102,84122639835188),(104,117108257234996),(105,117107988668468),(106,684629066775560245),(107,116558434312327),(108,487301963791058882442325576713709097009196),(109,17181909044),(113,9150598493086072553676),(120,60479448416304),(121,8523364153084639174809),(124,1491011),(127,208913383563291),(129,136350045577279),(131,454911394811478047),(132,1441187619047604245),(137,262474421562871892803777273876),(139,136904298537032),(140,129660762420795607546544150),(142,106115691372696),(144,193520556802065),(147,116558433525781),(153,53330676457503),(161,945894401419640340007470407700),(162,3800484190579986014239),(163,9150598454598668132401),(167,8302003222551595204740),(168,56631627595846),(169,421967749017621098016838501415330152333316),(172,9482495749231247302792),(173,4605525851245855042953837031893310962013454340),(174,117107988676660),(175,463924092295577631),(176,9445746393866707402911),(177,32040334703981002968596545),(180,6510272577),(183,3579051196404717854740),(185,454911395482796063),(186,56631359103049),(187,56629211357237),(189,487335526858812054641160536118980480671764),(190,92919806599220),(195,765080193649506005272215650357),(196,1040457422434058441),(197,130868618329269356340879401),(199,1098981675117879348),(201,46733606707241),(206,495452590638030895),(207,3800421137435886804999),(208,1031427681042202664),(210,463906499908304937),(211,9187433422340619829312),(214,4095668126205356752942),(215,127008962437172),(216,391848905735929887),(218,10268868641),(219,1035923583082487942),(220,1035932929870848134),(223,999917327729746079),(225,123615100264526885496700934),(227,47833118375967),(228,48362677758516840032968740),(230,55531042127949),(232,3984960646211910934569),(234,3210116318229397250103),(236,1878056575655551028),(241,1044931881580167208),(242,1117019165787144265),(243,136903492640833),(244,208914457829436),(246,56631157776457),(247,4058747622507420229677),(249,454899300519305264),(250,210014103363639),(251,463906499908304944),(254,1753174),(255,8412580088802481586230),(256,12013690932),(257,60480387940414),(259,7047151685448682307616),(260,860288146155643045),(261,105016045478050),(263,414377899324776468),(264,1387137825308483604),(266,8560329705974398378119),(269,12752183348),(270,414366903537410080),(271,463926290647785513),(273,32040113279997874037760032),(274,262474421895034897616354213954),(275,1049465171444646025),(277,16040706225),(280,1076486219453022409),(281,1657385141381111849),(282,25502064693),(285,1441187618040913952),(288,14227914836),(296,1008885487811174433),(299,1612345298225913897),(301,12581174904812500271159),(302,959350843269759108),(303,864796143695151248),(309,1396163716931960851),(310,12282388532),(318,16712007732),(322,3984951630218375110706),(323,125905154768936),(325,103365100077108),(328,1098976176620339252),(329,16040845503),(330,824256595256713281),(333,123709689569481),(334,124825649622825273462874167),(335,274855635861067534352498745388),(336,35737819324436),(339,7181353014),(340,7121267469051774681250),(345,761196308224688265),(348,15384863813639971684378),(350,127008023060627),(352,67103426629303556990189710),(353,105562780344361),(354,136904768757953),(357,14905446628856040955950),(358,59377990459440),(359,32038969464754120205443078),(360,8412535009375297216565),(372,106115557072948),(373,1573027),(374,56631627333692),(386,262470492295739760873408970758),(388,1121499673590276148),(391,56631627595836),(393,126457260597391),(394,1603338098971156521),(397,197369250226241),(398,8523409190178344132761),(399,202315508588585),(400,16712114228),(405,100612226981953),(408,100066161860671),(409,136903426236500),(413,436895898468261905),(418,269902968419197937927905009708),(421,16443416628),(424,950348591616016516),(425,9798992004),(432,8449599697538193727694),(433,16443547700),(434,812186592452325402544458235908),(436,8458027278539588310483258397016108),(439,56630687899679),(443,463924094242095184),(448,1720550983878541359),(455,56631627317296),(456,4021795574920528740398),(462,255041945254959779763485745174),(471,3394583748519789887508),(473,14161526967),(475,9445746396066267529375),(477,1035949974515802280),(479,1098978925063864372),(481,1121496923536261172),(485,15053020595190753755202),(487,1612345298024849481),(488,136904298733620),(489,12544240880419607224340),(492,959382182505422900),(493,968391031027605556),(494,27985190965),(495,1098983874476802100),(496,12282355764),(497,110513871855761),(502,495452588020785190),(508,169330495381557),(511,124807187562548),(516,1031430429822173236),(519,210031417851951),(520,210013029621815),(522,68623545433238808135492746705663017004),(523,195719982784580),(530,869298643609600052),(532,193520556818449),(534,1585320401323024457),(538,2150170652891666565147825541595180),(545,3468280652820671356945),(552,1950157048969076756),(557,841831266642862133021270769670),(559,55531042127925),(560,3800466158588149440543),(567,990910129816936500),(568,87971199082548),(574,1031424930250530868),(576,120960574849172),(578,1121517267924459716),(579,86871083065377),(580,1531277205459083284),(582,13208364209366274596947),(583,250083535267882063511752671273),(585,134152700723252),(586,106115154305076),(588,1153045214564819104),(595,7416455896730893287476),(596,73753072138612911082086548),(598,3579082728199984521269),(599,31132238179526805131763720),(604,1657385143260405839),(609,123314344747336098625716290),(613,13134545706772720951337),(619,2398355985748178935828),(627,123705729687700),(630,117110606028852),(632,136353669357618),(650,23958691932),(652,1720428389808480311),(654,83572884037685),(659,5838921759),(662,1031441424602669108),(664,1013430326977044532),(666,9482639878712101863560),(672,12282282036),(676,15436906723),(678,116009483796532),(679,7342628389138921070644),(681,436896998315491350),(682,959367336950964276),(684,227056064143447),(689,110511657263156),(694,25569321022),(696,14430150751),(697,47834460495922),(705,51509734935510604948797150121458548742),(711,115154243088435036375621705),(713,210013633863767),(714,169328750534692),(716,25636356143),(718,210013633912911),(719,1932097572630618185),(720,1540287703517159497),(721,968362990125498500),(724,1657385142790660173),(728,210013633912919),(734,1612345298024521769),(740,70428415319082655842304153),(752,1121517267924459668),(756,8523364150336397279385),(764,436900846270586912),(769,31133049917346786107006998),(770,69823915677937124003561619),(785,274854728687051448666814791724),(792,12654930343813439741990),(793,14899929301),(794,15237289861050295271450),(795,1787965337157812228),(796,25502122037),(797,1823994134176776196),(798,1842008532686258180),(799,48664761806122536823029828),(803,3547445),(807,46733606707248),(808,3514653),(811,3547423),(812,25636429886),(813,7342628397935618048132),(814,1657385142522028080),(815,16711983273),(819,3481897),(822,1783483730447679532),(823,1819512527466643500),(824,1842030525603495980),(829,382851052665757749),(830,14056905428455328612372),(833,3800452651637692342313),(837,14942340130748496445506),(838,15385007946422381330458),(844,3547457),(848,127008694264015),(850,60479649800245),(858,10268770337),(860,436899747228778528),(861,210014103412795),(869,3514709),(873,1396151622304178214),(877,231453774987314),(884,30528956027997586176131104),(888,1589824000480477237),(889,8412683655100834160713),(890,900800198816596040),(894,3449189),(895,3481957),(898,255046176679849920946541740040),(900,3449191),(901,3481959),(907,3481969),(908,10738671749),(910,1117015858729361428),(911,227055728476210),(912,864771401797632064),(914,819735405523927094),(915,1035908187637710950),(917,1008886589873487968),(918,2150175607069564678944540447924268),(921,10738671637),(922,819741997962616886),(928,8782545821618991665833736719728646),(953,12818587713),(959,1040453574143000708),(971,20871700574),(973,454914145738219551),(990,127008023134343),(993,126458267238547),(994,382841706011557920),(995,55529364168745),(997,56631627399233),(1000,56631359160373),(1002,1441187619047702569),(1004,55531914534989),(1007,56631627595856),(1010,210014103674967),(1012,208914457813083),(1019,47832447229983),(1027,208914457518133),(1029,25501999173),(1030,495452588020785193),(1035,1040449725516628100),(1037,436895898468261920),(1038,486445391383396400),(1043,53330005368863),(1063,1711570175923159117),(1075,50581897322528),(1077,1585320401457348625),(1081,136349240836228),(1088,1819512527936544812),(1095,6247244621162532862840330308976646),(1101,55529699729456),(1106,175926222856209),(1110,27716804702),(1113,124825391327875845084078121),(1117,1441187618913443871),(1118,495452590369857609),(1120,210013029589023),(1122,193520556802079),(1123,6778429481),(1125,3416421),(1126,4058770140507771895876),(1127,3383639),(1129,3383607),(1130,210013230915615),(1131,3416445),(1136,229255087431748),(1138,117108257128581),(1139,3383679),(1144,1117016417478811854),(1145,7121168344774290874423),(1146,123709488226505),(1148,3121521),(1150,436896998315597879),(1151,123705729687688),(1152,106113543643272),(1155,3121473),(1157,689125516221349918),(1158,47834460594196),(1159,3137889),(1160,463924094241996832),(1162,21542715454),(1165,140754200109225),(1166,1153021564997255208),(1168,3416405),(1169,3579082729299831341076),(1170,1049444273005002792),(1171,128103306002504),(1173,262470492037476332793527459884),(1175,3514721),(1178,31133049917338539434254358),(1180,127008023134409),(1182,3449173),(1184,123709488251039),(1186,122060220735623),(1187,210013029670967),(1188,5704704053),(1189,391848904930623519),(1190,21542789182),(1196,210563859349552),(1198,6715303975492518330420),(1201,262470492037476332793191841836),(1206,56631358824479),(1212,1044947826982305928),(1213,3416373),(1220,59380540866640),(1222,29319845709414273399390228),(1224,7822144650911939199040),(1226,1035946126091026566),(1227,123709488152735),(1228,3383655),(1229,1585320401323089993),(1230,14161469606),(1231,7010483411371183726734),(1232,495447641426477104),(1233,60479918030896),(1236,463906499908206624),(1238,1441187619047645225),(1241,414364154623983636),(1242,1441205211435073591),(1243,2398346975800010735636),(1244,25502162997),(1245,83572547788841),(1246,765080193649506005272215650348),(1252,25502195804),(1261,25501802541),(1263,436879403981783071),(1265,1035886744006369328),(1266,197369250168894),(1267,25502064705),(1271,117108727029907),(1273,1661854653530554376),(1277,27985150012),(1281,1387141674270367780),(1285,1153045214430617760),(1288,927845989125062799),(1293,53332152852512),(1294,1657385142521823249),(1299,1531277205324841013),(1301,136903493492905),(1304,8412616123095850721344),(1306,11806208975238779371537),(1309,19647332235247982129446932),(1310,56629010030633),(1311,12752183443),(1312,486424498045157408),(1313,486424497441079328),(1314,1607818055877165076),(1315,25501900845),(1317,2150150839503328814785093066481668),(1319,25502253109),(1335,56631627595817),(1336,3547447),(1339,12101501001654193168391),(1341,53332622614560),(1348,4058720595962860273696),(1349,15101288663),(1351,7933059328928938000537),(1352,210014103412791),(1353,1117003218775326857),(1356,3481929),(1357,109960827248721),(1359,56629546958886),(1360,1540284404713824326),(1362,414366903872970784),(1363,968384433085481113),(1364,954849988931477588),(1366,104465886683271),(1367,414378998500876319),(1373,229254684647484),(1374,69219231389185426411004063),(1376,50581897404433),(1377,28723347516),(1378,1499299),(1380,16712007893),(1385,123709488275615),(1387,59380540882992),(1388,1013428127752904905),(1389,1098996520874180756),(1391,210012559908895),(1392,696373),(1396,47834460553236),(1397,47834460553269),(1398,5839167541),(1401,59380138229833),(1403,186922815889428),(1404,136904231788736),(1405,46734747598868),(1406,25636429918),(1407,1031448024021835924),(1408,3137895),(1409,17181909205),(1410,136904298897601),(1411,463906499774046256),(1412,1153027618217189477),(1413,136905574064321),(1415,23958749244),(1417,14430027923),(1418,51683221053495),(1421,1441187618913329184),(1431,56631627218982),(1433,8486452634044358475910),(1434,262474421378404452066816032809),(1436,56631627317286),(1439,56629211357225),(1441,24025817155),(1442,202317388111920),(1445,9445746389467654258847),(1446,1153045213624926303),(1449,25502195772),(1450,56629211414576),(1452,11437445230550093045801),(1461,56629211414569),(1467,1035945576267300947),(1471,56631157719088),(1473,122060220211335),(1476,3210026235788737634321),(1482,127005875388551),(1484,13208364209365737611302),(1485,732915817959602123935140093988),(1492,1612349146651205670),(1495,31133308135730623310798880),(1498,47834460594207),(1499,262472003526792244406432153644),(1500,9482639885309171630216),(1502,11806208974137388687377),(1506,27985092661),(1508,954842291477291049),(1515,3210026235789811384351),(1517,8486322015906839584791),(1518,210012559884319),(1521,1396163717401862163),(1522,106115154460831),(1524,824256599887724703),(1525,423374103261970480),(1530,1121524411662123108),(1531,1117015317564457119),(1532,196819494412358),(1534,11437373169107428777991),(1535,1071983720276877513),(1536,59380540883024),(1538,6510092343),(1543,2398346975800010866708),(1547,12581143367518601535526),(1555,208913987674157),(1556,175926223003680),(1558,1333088032240345093),(1560,127008023158985),(1566,25502916700),(1567,9150274191577006022788),(1570,423374103261970464),(1571,117108257218696),(1572,208913383563285),(1574,13208868674098198011942),(1577,210562987049025),(1578,255046176679795873351960272937),(1579,46733606707231),(1581,14942340134597927993410),(1587,56628540252207),(1589,14899929235),(1590,127008492937417),(1593,1044949476249747589),(1597,14056914439506230026281),(1598,1031445275377049801),(1602,1612345298226176073),(1606,1117012568382750917),(1608,208914457567285),(1610,27985223740),(1620,14056855885013754445856),(1621,824256598612541575),(1623,3726683706234910548021),(1624,51682751266869),(1627,118210789040294),(1629,16711983305),(1631,1035946125889699974),(1632,292764215906009108),(1633,87421443252359),(1634,1612345298024783945),(1641,1117016417612955807),(1646,100617260753055),(1647,14430150854),(1648,423374103261913120),(1653,116011228913830),(1654,208914457567291),(1658,1387141674270367764),(1659,55529699713065),(1662,1121517267790217349),(1665,1031444175731146949),(1666,28991782972),(1670,12282282131),(1673,1117016417277452433),(1675,28991873086),(1676,46733606764576),(1677,110511657263239),(1681,227054990139423),(1682,8265100695865148883040),(1684,106113543643284),(1694,1013398437112299536),(1695,14430126287),(1699,1098995421161300116),(1700,27716804670),(1710,8486403099391494381632),(1711,56631627333680),(1716,1387144423049437204),(1722,968374535937269895),(1723,8301994206003068993669),(1726,15906472125),(1729,13208364209364596613161),(1731,8486430125394151063735),(1734,106113677393950),(1736,262472003526792244406902038574),(1739,140754200338633),(1741,196825936879717),(1744,186922681647172),(1751,15089914069593136472110),(1754,9445746381771073093791),(1756,118211594215559),(1761,7121262956101197283358),(1763,122060220645559),(1765,83568588398613),(1768,1720493267437797486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24438e814d1a35 0x33405b801110e6 0x3441208021018e 0xb12048c0150042) (w 0x248c45488a10b0e 0x20d43d78bdb0f36 0x1c9c05b808f0132 0x4426c80cd018e)) (q (w 0x34404880291116 0x242047c0150042 0x12543d7409787a2 0x136447e88c5106a) (w 0x21f457b89210dce 0x34444580b7011e 0x25c45080110042 0x460488029002a))) (q (q (w 0x5618a816d1489 0x360a010c4eb01e1 0x23e2dc8afd1602 0xd4a048c4f90bf1) (w 0xa43e187190086 0x1f0c15940978292 0x276014813f1202 0x1d204fc0290f85)) (q (w 0x4fc48087191706 0x197c04e87ac8157 0x2f657080108167 0x20c441985f51615) (w 0xa4113890081df 0x26546dc815881eb 0x30b414140f788c6 0xe34135858300ba)))) (q (q (q (w 0x23c3cb86610ce6 0x20c0ba84f30ab2 0x16e40cc83ed04c6 0x84055405d801e) (w 0x21d404b84391792 0x1e9c02e80051976 0x189c44385b913be 0x3c0cc8011111a)) (q (w 0x22441682410cbe 0x862fa8607017a 0xc6402ec9911611 0x2f412080211112) (w 0x3c48d887502ea 0x22441685a703a2 0x90401088890022 0x13e46004097817a))) (q (q (w 0x2743d388750872 0x3c48d8097000a 0x22441685a703a2 0x90401088890022) (w 0x222418c805d017a 0x17605e82410042 0x14600809d1551 0xa443a804b0872)) (q (w 0x20b42d381d1001e 0x8444480110112 0x17431388870482 0xeac0d3404b817a) (w 0x169c0e8800f0096 0x22441680211112 0x2f400883190482 0x42025ca2b0043))))) (q (q (q (q (w 0x2ca02ec5b90d4a 0x4402e800512da 0x227a02ec5a70096 0x197c2d38021160a) (w 0x1cc4527405d80ba 0x1f9448540978022 0x18cc1a9800500c2 0x8418c80c9019e)) (q (w 0x2766c680e680c3 0x2cc2318d9b0935 0x18404e84f3000a 0x2bf427589990042) (w 0x12c02e809711ce 0x18cc002404b8b72 0x13ac025850100c3 0x17404b88e715fa))) (q (q (w 0xeec418404b8042 0x842fb80291616 0x3ac5568d2480bb 0x3634582883101ce) (w 0x13ac02e80050a02 0x8432c8afd05de 0x2dc447405d8096 0xabc19782e301ce)) (q (w 0x15bc0c881950336 0x2c0c0168879070a 0x20c41888a3113e 0x8458280210022) (w 0x1c243a586470b72 0x3c46583150e8a 0x4402e87430096 0x2a3c11380f6812f)))) (q (q (q (w 0x118c56480ef013b 0xc5404b80050c0e 0x4402e87431196 0x3c01085f70052) (w 0x3d43d5405d8096 0x17dc58584631592 0x1c4442740978042 0x9141c8896311ae)) (q (w 0x13fc27d87071332 0xe14047856f166a 0x228c44f802d10f2 0x2ae0cc85b90106) (w 0xa8c6c1849115f9 0x16e434087070e86 0x2c1405540b38332 0xc0417d8097000a))) (q (q (w 0x17410f8c67101a 0x3c2dc80210022 0x441ee805d8096 0x141bf8cde812f) (w 0x25c38380b31b06 0x16e4010801104c6 0x1e7204bc04b001e 0x2ae27584f90776)) (q (w 0x17dc30380290139 0x2760108ac908c6 0x2b2407a80ab0fa1 0x84014801108c6) (w 0x12e04b805d0096 0x17402586a50009 0x1cea025c0110b72 0x1764dc84d30b3e)))))) (q (q (q (q (q (w 0x2284008809d000a 0xa443e8021160a 0x2bcc43e40978096 0x12c0108b051142) (w 0x12c5fa85a70052 0x25e04b80211592 0x18627584f300c1 0x176c0a480a101cd)) (q (w 0x1bf443585510ed6 0x1cf439b86e70c8e 0xb8c4dc84d3192a 0x22a400785a702da) (w 0x18404b802d0b1a 0xa45648b051142 0x18602580210022 0x25e01483e30ed5))) (q (q (w 0x27608b87c7001d 0x24bc04b84291142 0x441718b530e76 0x8401688a90756) (w 0x228204bc0290096 0x17dc01484f91616 0x3d456440a18042 0x13cc055c00508c6)) (q (w 0x2843d7809d1142 0xb4454809705c6 0x8401480110756 0x2ac3d740978096) (w 0x239c49788d51336 0x26e426987310e76 0x18441a80210022 0x12c014809710fa)))) (q (q (q (w 0x18458288a080c3 0x8601080290096 0x7a2025cd751329 0x10ec2fc406185c6) (w 0x13ac05a876f114e 0x10c0108011093a 0x168c0758129029a 0x168a021cc470176)) (q (w 0x10a04bc725158a 0x10e62380970f7a 0x229a04bc1df001d 0x8400887b5104e) (w 0x3ac0a680431202 0xbc412186708087 0x8ec6d783230652 0x276c06c86588143))) (q (q (w 0x235c4cc88e7100e 0x134426087130e22 0x169c2a189890b9e 0x2622055c5b90872) (w 0x1d3a059c5ad09a2 0x1dc205ac135025a 0x4e439540bb825a 0x36609c8788817b)) (q (w 0x3606680c70019 0x34075805f0169 0xab2006c129036a 0x4a4075826d008a) (w 0x3340638352816b 0x3600680b509ce 0x394033813904a1 0x2d60068129019a))))) (q (q (q (q (w 0x229c072c3210925 0x243444940ef801a 0x330c05e40f5910e 0x4d43b380ef018e) (w 0x4e405a800d0f56 0x2dac3c6400d825a 0xbbc15681a9001e 0x86c006826d172a)) (q (w 0xb7459c878a816b 0x1504599865f0322 0x1e3418c82eb1282 0x6419940bd8052) (w 0xab41f0815d036e 0xa43c7826d01ca 0x36405d80bd0f0e 0x360068793016a))) (q (q (w 0x1dfa00cc26d0551 0x4425340b5800e 0x2f62e2819c8177 0x6b2057c0b1015d) (w 0x4c45de40b18b82 0x36616c84d6818f 0x54a072c1310885 0xb8c04640ef82d6)) (q (w 0x3de12c800e811b 0x3a07dc589001d 0x15fc00740fd8b1a 0x47e2c5800e822f) (w 0x3a091c585001d 0x1c4007406d80da 0x1ce039800e80e3 0x3a034c069001d)))) (q (q (q (w 0x5f4007406580ca 0x4ee0e9800e8263 0x3a0a9c1a3001d 0x60400741558356) (w 0x5660eb800e82af 0x3a0bcc1a9001d 0x76c007417d83ba 0x3e0f0800e82ff)) (q (w 0x16420c0c1bb036d 0x6ec03a41838376 0x6160aa857680eb 0x2124420802d1085) (w 0x65e6868352831b 0xa4458419d80d2 0x8442541a3916e 0x2bf20d3c0290f1a))) (q (q (w 0x4ec0cb41a98e92 0x38a09dc0690116 0x1a46bb40e38a16 0x3ac5568352832f) (w 0x3ac04583528357 0x5f20d6c19713de 0x36e465f415782ae 0x10a0dac2af0766)) (q (w 0x34fc6c340438116 0x3aa0dbc46319be 0x31cc1a941bb80da 0x151c118841d005e) (w 0xbe1cc8bff0afa 0x17c42338cab06a5 0x72e03488e4837b 0x1020e7c0fd0c11))))))) (q (q (q (q (q (q (w 0x15a432c840f05fa 0x1c1c38987430ace 0xdfc04741d18b72 0x118c31984eb093e) (w 0x74e1ba8ada811f 0x266447380a70e3d 0x13ac0c88c4c814f 0x26644738afd1ba2)) (q (w 0xc4c09241d78b72 0x10a0eec4a103b7 0x3b2001c00308c6 0xdd41ed40439a4a) (w 0x330c09e804283bf 0x5161c281448087 0x33606681310515 0x3442aa81bd0951))) (q (q (w 0x337a0dec27d0642 0xd41e141e18cb6 0x27945fc403581a6 0x337c319837f09d6) (w 0x7ae19081ce83d3 0x124a0cec1550339 0x8b40c041f18696 0x7e613a8d0d0556)) (q (w 0x221a0dec47d0379 0xab456481910e0a 0x1a439582750276 0x22841c280510116) (w 0x1bfc20b413b8052 0x3a405b83d30d92 0xa4450845706b6 0x64603f889f0276)))) (q (q (q (w 0x1a640218a350ecd 0xbbc0a28d170f56 0x4a40bc82af05ae 0x3a40758d2501a2) (w 0xa44508021108e 0x221c03f889f0276 0x1d1c54840438322 0x211c1e785b90e16)) (q (w 0x21e402188310042 0x4ee01488a10a86 0x39c075808b1a49 0x64607d8ac8828b) (w 0x182209dc13b113e 0x3d2102c32101f6 0x1f2c44f40f5816e 0xe140108847040a))) (q (q (w 0x19ec43c80291142 0x20c409d888708ae 0x21e401088470086 0xab4104800e8087) (w 0x1cc44f3400f855e 0x3d4074413b9a92 0x2b240398021108e 0x10e245804301fa)) (q (w 0x2b2413e8aed110d 0x28c1958830840b 0x8442380291142 0x10c1028587113e) (w 0x7c606881f0840b 0x122c0f880f507bd 0x3d61908021108e 0x67c06e83051b41))))) (q (q (q (q (w 0x305c22b81d5073a 0xe1417a86310b42 0x12bc3b3419f8332 0x3a4094813d00a2) (w 0x34429387ab01ce 0x3d4418819f110e 0x10c01088471146 0xa4450820510f2)) (q (w 0x280c0e0836481eb 0x18f416586a30212 0x17146b48c2d0c76 0x2a64385868f1b06) (w 0x38406e897b0cce 0x24d4340868511a6 0xbd413186d315da 0x228c42f819918aa))) (q (q (w 0x42601488a1070a 0x3a409e805100c5 0x7b428087ab01ce 0x81443c80291142) (w 0xbdc21a40518086 0x1d1c3ea85d50d76 0x266438586990e22 0x16e40f683cf0e1e)) (q (w 0x18e451885f0496 0x1eaa028c0b700a1 0x7b40fd850117d2 0xa445087db00c6) (w 0x21e407a81091062 0x844238043040a 0x61a031c5db04c2 0x18c14041878b72)))) (q (q (q (w 0x8442382d900a2 0x40431a405181ea 0xe1420a888104ca 0xb6430983f10d16) (w 0x18e46785a11922 0x7ec0b382431735 0x170c0318c288203 0xfc408089bd082a)) (q (w 0x1eac1c086131922 0x348c33386910e7a 0x19e44bd864711ce 0x217c16c80510ce6) (w 0x22841c288a30fb6 0x3d408488310052 0x211c021820510f2 0x14645380438042))) (q (q (w 0x16b42ca81c30795 0x9c1a940638722 0x3d6045806902b2 0x25a080c0fd1591) (w 0xe6c692400f801e 0x224c23185e1093e 0x5c42a841098086 0xb842d98b0f0b66)) (q (w 0x10940a9801882b3 0x94390401985d2 0x5340d64025819a 0x22c0348352819b) (w 0x54e0bc854080d3 0x28720b8c0511125 0x1c40f1419f849e 0x5c43c4407181ee)))))) (q (q (q (q (q (w 0x5540ce800e82e3 0x3e08b8547042a 0xa2a0cec6f30f05 0x157c01983fd1afa) (w 0x45c14383630ab6 0xe2453b41ad8a8e 0x70e11781808383 0x17a2019c3ff0065)) (q (w 0x1c640d541d586aa 0x12602481c283f7 0x70e4d6800d064d 0x81641280110ef5) (w 0x82642480110f15 0x74a0c5c2d90315 0x33c1a941d38bf6 0x3b662380ed041b))) (q (q (w 0x84e094848700da 0xd2c23180d11a8d 0x147c05083ca842f 0x205a050c4ef0866) (w 0x2ba10cc4630192 0x132a057c0130a92 0x18a0b6c16d148a 0x10e45bf40638336)) (q (w 0x2af2110c7830496 0x5dc41642298a26 0x8be17a8d48845b 0x2e014800b03f1) (w 0x2b5c078842f0721 0x112c00940f18b72 0x2c1c39a41f9888e 0x2ba118c24b034a)))) (q (q (q (w 0x265469f8c7d06ce 0x33f42fb851d01aa 0xa423184850bc2 0x2be25e84d90f0a) (w 0x1eac09682f9175d 0x22840b6889f0452 0xd5427582d70052 0x5b617781b681ab)) (q (w 0x22844db81e91062 0x51409482d70052 0x42406a807f113e 0x18cc24285e1016e) (w 0x27c0d540d5910e 0x18cc67e80090a5e 0x4260448b0308c6 0x4243ce8ad31059))) (q (q (w 0x2cfc0d282ef05f2 0x141c68188a88213 0x18cc2428cf70a16 0xa416b81091116) (w 0x1a4075410981aa 0x2c0c064852f028b 0x8b20d5c6330bc2 0x4240d582410112)) (q (w 0x12f405784d901aa 0x52c0dd40d589a6 0x4b42758ce08213 0x7a628687b505f2) (w 0x18ca114c2f91889 0x1364448822d83d2 0x35626980d5114e 0x1e2a101c5b90405))))) (q (q (q (q (w 0x13343c240ab8156 0x8ee2fa8182846f 0xd82121c0fd0c15 0x55a124c5070a16) (w 0x15d41cf83530456 0x5540c282151a1a 0x22ba0abc1170a8e 0x170431141858f8e)) (q (w 0x8ae26c8890842b 0x182a057c0af0f25 0x8ee01486070476 0x13ac1248a6f1091) (w 0x946014884b0c66 0x229a129c0e7015d 0x65c12e425589a6 0x534129822b0006))) (q (q (w 0x35442880af04aa 0x18440588d82832f 0x12845ac837f05f6 0x92446989990e7a) (w 0x33d445786730c8e 0x22d4025883b002e 0x12f405b80cf0432 0xb8c0cb814d0106)) (q (w 0x136444880090992 0x95406a8851015e 0x2144057814d01ce 0x211a00bc25501aa) (w 0x2bc00b802109a6 0x136442140b181aa 0x65e01084bd0356 0x12f426c82511085)))) (q (q (q (w 0x5c05881970042 0x1da00bc0d5015e 0xe2422d40778b7e 0x266449e8567198a) (w 0x176439887370b72 0x55c57d8235116a 0x2be17188b7002e 0x128c2f880490561)) (q (w 0x2b8444840498626 0x35628681be8163 0x55e47a8a8b0025 0xc720cbc00706a1) (w 0x1c30241bf800e 0x82e003820a8457 0x153a128c0070cb5 0x1c2044253800e))) (q (q (w 0x78600381e084ab 0x1ea003c0070031 0x44415b801d07de 0x1a443288323021e) (w 0x2f14561824f047e 0x22dc43387c5011a 0x45c0dc401985ae 0x6644f9865c803b)) (q (w 0x124092407b8b72 0x23606480688093 0x242087c9011a52 0xc08787b50426) (w 0x229c44184390f26 0xcfc057801c8007 0x4a40608629115e 0x5940bf81e31036)))))))) (q (q (q (q (q (q (q (w 0x30c00b82e3075e 0x1dbc07b879300da 0x21c45384390676 0x1dbc09780f70f6a) (w 0xc448833b1036 0x220c21c88510f26 0x1cb441d4003914e 0x2cc57e86590b3a)) (q (w 0x21c445b88b50096 0x4fc07988830872 0x229c4dc873111ce 0x4bc048401d8f26) (w 0x1c5c18f801c8097 0x12c3da89b90e72 0x2c445388830872 0x21e06781d2803b))) (q (q (w 0xe428801d0005 0x7621f83e30edd 0x1282048c1d70e21 0x1c641a940af89d6) (w 0x1ed2058c13f0132 0x74480804b8096 0x33e3c9885100e6 0xdfc6e38d831075)) (q (w 0x196427580af05de 0x1cc44cc88e715fa 0x22d406789b90b72 0x74058804a815f) (w 0x2bc3c982bd10a2 0x26d2001c8a70006 0x7616b822f0d1e 0x20ec0eb86e50a51)))) (q (q (q (w 0x10e409c8017003a 0x1bc4294404b916a 0x220c0258002815f 0x22dc00f404b914e) (w 0x2c645380030272 0x1ba41a981cb1121 0x15e2067c37f0746 0x17bc06784a30526)) (q (w 0x343415782ad133a 0x20ec0078155115e 0x4e43c980170162 0x12c44188a70006) (w 0x24bc2b88524801f 0xca405786971122 0x220c21c800f0496 0xc16b8139002e))) (q (q (w 0x7445a400f914e 0x75c388819e8097 0x1ed409e876f0b72 0x22d455387930266) (w 0xc007804b1076 0x1282025c793114e 0x25e409987b517ee 0xe643c980730246)) (q (w 0x11dc21581d48163 0x224427580c30a4a 0x24bc6188c6d08aa 0x1a4434b89391242) (w 0x3c02580b11636 0x229c001813905ae 0x265a001c793002e 0x20ec18087b503b6))))) (q (q (q (q (w 0x2bf417784eb036a 0x184c39888e70cb2 0x1e4c0a68017116a 0x13ac38c80b4801f) (w 0x6fc3da814d1182 0x5c309873111ce 0x2242025c79305c6 0x1ed4025807d019a)) (q (w 0xb8c441800f037e 0x2d2025c79310a2 0x2dc0438aff01c6 0x1e4c1fc8cf51122) (w 0x1f4448408785c6 0x39c38c87b50432 0x191c043883b01aa 0x1f1c30988af0e7a))) (q (q (w 0x534171804b001e 0x220c3c9801710a2 0x22d40018177001f 0x16e404885d48097) (w 0x3c12788b500fb 0x1e4c084876f087a 0xc025883b1106 0x1ed4096821c8123)) (q (w 0x2c600b84631282 0x39c689802b0169 0x8e43b781e900da 0x303c5458129026a) (w 0x2c444880c3136e 0x3c41d82d70f26 0x3a4018817e8057 0x32dc034825f0746)))) (q (q (q (w 0x42468682af055a 0x2440158155037e 0xc00783190f26 0x22bc4bd80868057) (w 0xbcc45d848f0d22 0x98c02581bf0f6a 0x92c16b87931076 0xc6001800f0056)) (q (w 0x2a2c0a082c10091 0x126250831318d6 0x4b417c894d0651 0x22d412580490f6a) (w 0x14340818bea8097 0xb5c3c9804b09d6 0xc007802b0496 0x5843da402b8062))) (q (q (w 0x18ac00c8129025a 0x5c11688910186 0x2a2c35080130632 0xc007802b0033) (w 0x191c1fc883a801f 0x53411a873d154e 0x24448879310a2 0x1ed40a084988057)) (q (w 0x196457e82f909d6 0x18ac11a873111ce 0x224445a83190f26 0x640ab802b0012) (w 0xe001800f0056 0x148c21686910141 0xb5c3788095015e 0x1ea007c0c30272)))))) (q (q (q (q (q (w 0x10b200cc05b049a 0x26b2015c59d121e 0xb6417c8613120e 0x1e3c055878c8063) (w 0xc014807f0106 0x213417a82028097 0x10202dc597054e 0x8bc5d48bf90d76)) (q (w 0x1b9411f899911ce 0x16e40f785291512 0xa4047878c80f7 0xa408e81b6810f) (w 0x88402b81f68123 0x2443be824b05b2 0x26242d780870ef6 0x1e343c780830166))) (q (q (w 0x1e1202bc4390052 0x5c025805715c2 0x14f2025c7830006 0x163c4c4405783f2) (w 0x21e2dc85a71392 0x1dea048c8491096 0x1fc3c5409582ee 0xa400b878d010e)) (q (w 0x4a050c7830006 0x2ae285824909be 0x2be42580310f5d 0x59c5a1864702f5) (w 0x184c4d987070e7a 0x2ac31940b193f6 0x21c3c540ab8f12 0x1e343c48a8b0156)))) (q (q (q (w 0xc014804b002e 0x1e24313823a8157 0xb646e580b0816b 0x1e343c280b50efa) (w 0x12c00b80ab0f1e 0x1e0c00180290142 0xd6c061816e8097 0xa40d3888b1152)) (q (w 0x18fc07440a180fe 0x2ae4218a3101d6 0x7441986b500f5 0x122c050805b0156) (w 0x27c034807f0042 0x50c454401d8872 0xd6c490899911ce 0x14a44c686e70dca))) (q (q (w 0x3ac0748129016e 0x1fc014801d0112 0x2c0c21c809f00d2 0x12c01080170c5a) (w 0x21c44f401d8006 0xa400b801d1142 0x20b200ec00300fe 0x14ac319405b8112)) (q (w 0xa1203dcb030356 0x169c65785db0bb2 0x22644588a906b6 0x20cc050c1d70e61) (w 0x22404381770c26 0x84014809105b2 0x5c00e807b00fe 0x58a00ec04b0006))))) (q (q (q (q (w 0x84420887f0916 0xa443e807f10f6 0x12c0018017003a 0x7742758376803b) (w 0x1e7c177875b027a 0x66230880d0032 0x6203dc02115f1 0x6642585b90872)) (q (w 0x14a422d81290e65 0x1b0c37281c1085a 0x6441281d70d56 0x212c426807b1086) (w 0x6621c80210052 0xa4458800f1115 0x1ec00c8b3f0106 0x3c256805a801f))) (q (q (w 0x3e21c801900f6 0x1f5409482ef03f5 0xb5c0eb868f1636 0x22844238b3f1062) (w 0xa404f8021001e 0x14340a081dc801f 0xbbc180879f0033 0x18e203dc84b101a)) (q (w 0x1ec41281d70e62 0x84014884b0b72 0x118c4a080ae80f7 0x3412044c0210052) (w 0x24617a82d90316 0x22444580c31981 0x1ec59f824b0052 0x5c001804b003a)))) (q (q (q (w 0x12628680488113 0x840148835015e 0x7dc0b6879c8157 0x118c4a0803105b2) (w 0x16a057c24b0052 0x12202dc0af15c2 0x16c05540498052 0x74007807b0112)) (q (w 0x3e00b80030096 0x4f466187190de9 0x16e0af8a9b0f4a 0x21e402480310f49) (w 0x2cfc415807d00b6 0x92c014887d013e 0x7400780211082 0x3e00180170096))) (q (q (w 0x7644682251111 0x150c4e480a70e61 0x32ec131878b0063 0x215c00e4049834e) (w 0x3e41128832803b 0x235c0e8404b854e 0x169c0ac87a100b7 0x1e2c2a1804f1392)) (q (w 0x122c153804b17ca 0x32ec2f381a7003a 0x4041d5848b039e 0x18b4121401d8092) (w 0x56402d87aa8097 0x2f942a189c90b4e 0x179c4508831113e 0x12c0e7801d1976))))))) (q (q (q (q (q (q (w 0xa42458049054e 0x1263138242803b 0x12400489491085 0x212405089c88013) (w 0x212c00488251976 0x26014801d0092 0x3c00483190095 0x1e2a00ec0170006)) (q (w 0x12e1d5809d1976 0x5c004801d05b2 0x212a004c00f0006 0x7601488a11616) (w 0x32ec3c585150629 0xc01480170f1a 0x1e32004c009001e 0x18b46cb405b967e))) (q (q (w 0x9ec13c867c80f7 0xc44e4809d0b4e 0x15b2018c1a71092 0x22a43d6861305f2) (w 0x1f616c8029013a 0xeac31689410062 0x1794121807f0042 0x211a044c0fd0c12)) (q (w 0x32ec4248031044a 0x69c1d580830916 0x3a018c021109a 0x22a2050c0031976) (w 0x224018802919ee 0xca40eb868e814f 0x2a9c09482d70496 0x2cfc67b88328157)))) (q (q (q (w 0x2840448031014e 0x5c001800f0012 0x29c01880890156 0xc00780090142) (w 0xf944664003802e 0x13fc0a8400987d6 0xfc4004400f8716 0xc02e889c8013)) (q (w 0x10fc65440179106 0x5243b784d300c2 0x13d407587930252 0x240445787b50b4e) (w 0xc44e87930136 0x1c408f88ae8063 0x484030876f0b4e 0x1b2c37381650e76))) (q (q (w 0x30c5138abb075e 0x1334001889d08ae 0x1e4c03980311122 0xc7a018c851002e) (w 0x61202ec9db11f2 0x22742a988910136 0x18601880170006 0x26403589ef10e5)) (q (w 0x65a035c13f1202 0x9fa038c05f00ce 0x98c06e841101de 0x1ac24386b88113) (w 0x22743c984d307c6 0x45401f406b8006 0x224411184891542 0x18842cc808900d6))))) (q (q (q (q (w 0x191c46788e7127a 0x1cf4398873714e2 0x21c427984d30c26 0x2144001889d116e) (w 0x5e00b803100c2 0xc64f78a9301d5 0x70a00bc2e3002d 0x83201fc24b122a)) (q (w 0x4e453d40618192 0x5c001889d09e6 0x19e0338c3e802f 0x2d32035ccc301d9) (w 0x42c3b78b1503f2 0xedc00f80d9026a 0x1e43da8141116e 0x229c17a8003113a))) (q (q (w 0x22443158793002e 0xc18c889d15da 0x2664a488908113 0xedc29f8a0b1919) (w 0x139c04680ea8137 0x2e243b7408d8282 0xc44e80eb0296 0x2343da812d05ae)) (q (w 0x1e4c44880cd10a2 0x2f5a050c017114e 0x28403480c9028e 0xc44e82d7025a) (w 0x2343da80cd10a2 0x1e4c00b88a71122 0x1a6001889d15da 0x175c309829f17c5)))) (q (q (q (w 0x1cf40b5815b0baa 0x72402e88d30e2e 0x10f433986790c8e 0xb8c3b78cf5049a) (w 0x2dc0648067118e 0x22dc438890101ce 0x5340348003113a 0x13c400b88a70f26)) (q (w 0x220c44e87f70f6a 0x17641d82630006 0x20ec02e808910a1 0x1d2c2e0874080bb) (w 0x1ed42808bdd1342 0x2dc177830b0072 0x1c6407381fb00ea 0xc44e88b710e2))) (q (q (w 0x229c171805d029a 0x10f4034824d002e 0x220c3c980670ede 0x229c0a689ef01d6) (w 0x1ed201cc793002e 0x227409481410362 0x5c45387930006 0x6cc1778cea80cf)) (q (w 0x79401f806108fe 0x22bc27584810bf6 0x18ac67b853b0136 0x5c453805d00d2) (w 0xc16b80670f26 0x220c448803910a2 0xbbc34c81c280eb 0x18ac3098b4b0e7a)))))) (q (q (q (q (q (w 0x17403a84bd11e2 0x1a41258017114e 0xe442882d700ce 0x140401f40679122) (w 0x227402e806905f2 0x19c3da403f8006 0x224401c8851007e 0xe6001889d15da)) (q (w 0x231c45780370131 0x5c45380690f26 0x2404315403f8072 0x14e414d80931526) (w 0x1e4c01c81410a76 0x187202ec017114e 0x2b0c3a1865100ee 0x30c26c8bc50606))) (q (q (w 0xc444882e31962 0xe445b8871029a 0x140400b88a70f26 0x8a2018c003113a) (w 0x4ac018885105ae 0x1743da850100cf 0x1763b78003113a 0x39c508899f03f5)) (q (w 0x14fc31580758616 0x504669850f0892 0x5c45387930072 0x1dc03387b480ef) (w 0x174275803f1076 0x2b40fd405d8ede 0x143c0a6830b09ce 0x53401887b500ea)))) (q (q (q (w 0x1cf434c88a510a2 0xb8c01f86131076 0x1e4c034805d097a 0xc63b78017114e) (w 0x22d201fc135003d 0xf241bf857d0226 0x1b2c23b83550782 0x115c06184d91586)) (q (w 0x1f1c45780371122 0x1a445b887105c6 0x229c2268003113a 0x1e4c018806f002e) (w 0xb3c14140178072 0x1b4035403184fe 0x17600181fc8073 0x19e3c780211099))) (q (q (w 0x2ff413580ef0061 0x1e5c33982ff05f6 0x98c0cc88ad0d06 0x1dec01088248063) (w 0x1e2c010884880d3 0x1e3401688a880d7 0x1d627987d080df 0x1de3c280211085)) (q (w 0x69a044ca1b00b9 0x5c044813900ea 0x1d6001817100ba 0x2262808dc31611) (w 0x182c07d81ed1066 0x189c01488350a36 0x136c0ac892a8127 0x150c00782ed09f6))))) (q (q (q (q (w 0x3ec0358151010e 0xb8c03380830c16 0x69c00181fd070a 0xedc02b4099802e) (w 0x1dc46c684eb1376 0x146c00d8031166a 0x189c03380990106 0x7f40108783070a)) (q (w 0xc600b81a70006 0xc43c2812715d1 0x7f400b80210ef6 0xc603a82e30006) (w 0x16e4473829d0cb1 0x26627f839080af 0x2bf42c981f50c22 0x19cc32388e70e7a))) (q (q (w 0x16e41318c670502 0x69c00181fd0106 0x41408c409b802e 0x2abc06f81a90216) (w 0x139c3cf85010602 0x7f4171809b016e 0x5c3be81a70006 0xc6018882500ea)) (q (w 0x2bdc36684510555 0x4741718333024e 0x1e7a04dc021160a 0x2b2404689250102) (w 0x256430f4081802e 0x1d6c16182ef087a 0x3ac030805f155a 0x5ea050c14109ce)))) (q (q (q (w 0x22b4398867313b6 0x29e57e87450e12 0x19b408282fd0571 0x176c31b89db0c26) (w 0x2fc46b81950336 0x1d0c5cc83cf0172 0x2bf43a28709014e 0x204050879f0a02)) (q (w 0x7f403380830b72 0xb8c42081a70006 0xcca040c0170efa 0x26c171808115d6) (w 0x5c00181fd0062 0xfc3b5403180ea 0x1ebc44581410072 0x1e3441a807915da))) (q (q (w 0x7fa01cc0291162 0xe1418c81770322 0x2bb4416403f8072 0xe401f807982ee) (w 0xa84085801e8073 0xa400fc8350122 0x239c5db8afc807f 0x290c34785af0b5a)) (q (w 0xbdc178824b1636 0x330c0544081834a 0x50404081350eb2 0xb5c0bb82310ef6) (w 0x92c4f1803f0106 0x1e4445403f8052 0xa401c8aed007e 0x7f40188075002e))))))))) (q (q (q (q (q (q (q (q (w 0x5dc41540398006 0x5c014803910fa 0x5cc3d740398062 0x1fc454808d007f) (w 0x2ddc22f40798052 0x1fc45480790666 0xb5c00b80290f1a 0x1da203cc00303fa)) (q (w 0x1eb428080e50212 0x1fc3e5878b011a 0x2bb4199408d870a 0xb5c00b8079011a) (w 0x21ea03cc00303fa 0x5c03c809d00fe 0x98451d407985ae 0x1dac17782ad026a))) (q (q (w 0x18402f8aad008a 0x1ebc27388ff016e 0xb5c014878d038e 0x136c5db80f0808b) (w 0x17e05882110992 0x2d14119840b00c5 0x1c5c57e8b990b26 0x1cc439c899911ce)) (q (w 0x17c05c810b0c26 0x61c04082f105ee 0x92c16b85b9034a 0x2bb4199804513c6) (w 0xa400181fd0106 0x11603c824b002e 0x17e51f814103f5 0x6940e382ef0f4a)))) (q (q (q (w 0x1e4022887d0f06 0x1d400b80290072 0xc0fe803105ae 0x1df404e818c8063) (w 0x210a01cc2e308da 0x209413180390ae6 0x5c0018049108a 0x365c03540038756)) (q (w 0x1df43bd8627043e 0x231c0c64039834e 0x11b401c8021008b 0x252403440398756) (w 0x5c001803900ee 0x12404e88488007 0xb8c00b83ab00fe 0x2c14022877c8073))) (q (q (w 0xe400b83ab08da 0x30c00a806a808b 0x1140d383331976 0x5c01880030072) (w 0x252001c2e300ea 0x27403782d1006e 0xb8c03a83ab0052 0x560018031002e)) (q (w 0xa441a89491115 0x2ed447f879c806f 0x5dc3bd882d00e6 0x5c00a805d006e) (w 0xde001803100ea 0x136403988ff00f9 0xb8c1d583330096 0xdc00b807f0202))))) (q (q (q (q (w 0xde00180750062 0x83a00fc8b1003d 0x20b401cc0c309b2 0x5c014801f02ee) (w 0x5601b8003002a 0x7e67b802900dd 0x32ec3c5805f0f59 0xb8c0d281c705de)) (q (w 0xc402e801f19ee 0xc00a8075002e 0xe4199401f806e 0x5c00a8003003e) (w 0x566ae88468007 0x5e3c180211081 0x7e3cf80210ee1 0x2bf42c980991689))) (q (q (w 0x1cc439c88e70e2e 0x50466e85c88043 0x130a01bc0290063 0x11ac56c403989a2) (w 0xd4a017c189005e 0x1163de839f1626 0xb6001802d0379 0x74a025c00b03c1)) (q (w 0x16e4029405d81a6 0x249c13e405385ea 0xc014878d02ea 0xd4c04580e880bf) (w 0x153401383d906ea 0xc143836301a2 0x443c940618f26 0x8ac0228d0280c7)))) (q (q (q (w 0xf6c23187bd06a6 0x22d2022c00303be 0x1840028045167e 0x314c28c400590a2) (w 0x1dba022c85109e6 0x14f425e8d131582 0x1ed40a08cd31416 0x4c31582dd038e)) (q (w 0x1440688aff0a62 0x144288003008a 0x1600180630f26 0x4e10080cb0521) (w 0xd12022c00300b9 0x167432c85cf09de 0xa5c07c85b91222 0x4e001801280a3))) (q (q (w 0x2ab202ec00303e1 0x5e40be80970416 0x1402e883a80c3 0x23c0d340058f26) (w 0xc002807f040a 0x16e02d877a80c7 0x27c10b814f0c59 0x114014805b01b6)) (q (w 0x1403f804d08c6 0x7f400180630632 0x18e16e8230808b 0x2cfc034c07f0009) (w 0x71c27387ae80d7 0x3014068804305ba 0x14014806b0f1a 0x180a021c003008a)))))) (q (q (q (q (q (w 0x79c002406b870a 0xb74273823080df 0x1dec068806f02e2 0x20d403480450916) (w 0xc00280290086 0x71401183b48087 0x166355866100b2 0x168436880ff0d19)) (q (w 0x148c21983cb08ba 0x16431e80390a42 0x22cc2e187310dca 0x6641c284f3117a) (w 0x1a403580dd01c2 0x11407c804d002e 0x1402181a700ce 0x1465d80168073))) (q (q (w 0x7c02382c2809b 0x1df4068801b166a 0x1340d3838500ce 0x1a45858003000a) (w 0x3e4002836302e2 0x11401c80030916 0xc02182050086 0x4c03083528073)) (q (w 0x14b41b182870342 0x1fa009c00304da 0x9b429681fd0096 0x4a021c003000a) (w 0xe2009c00501f6 0x152c02f40438086 0xe4002802d0086 0xc136804a8087)))) (q (q (q (w 0x26a4177821a808b 0xc00680290f1a 0x4c002802d0496 0x2c143be40478072) (w 0x4c022804702e2 0xb4021826d0a5a 0x1600180050072 0x2142009cc051075)) (q (w 0xc00987930022 0xce019828a805b 0x14120805300fd 0x18b46cb88748073) (w 0xc6428d80050072 0x4e4016800500ee 0xe6016800500ee 0xc00283630065))) (q (q (w 0xc6428d80548067 0xca021c02d0006 0xce001828701f6 0x1d6c0758071044d) (w 0xc0948011026e 0xc014827d013e 0xce61e8032808b 0x1bac38b831f00a1)) (q (w 0x133429486e511ce 0x5c21c8067034e 0x14a437388d70066 0x32ec00b8439099a) (w 0x16bc495861e808f 0x2624473859d09de 0x1cc42dc83770166 0x312422d40338066))))) (q (q (q (q (w 0x2a7c3a1838911ae 0x16bc495825b0c3e 0x2cc4c4802b09de 0xcc0cc85b906ee) (w 0x10e40338047099a 0x10c0d38cbb002e 0xae01680f90072 0xc01580430409)) (q (w 0xb6001828a8057 0xd2a019c0030641 0xc1b140398006 0x11e001826c8087) (w 0x86a025c00312b9 0xc1df404d8006 0x14e001827c80a3 0xf4202ac0030611))) (q (q (w 0xc1f0405f8006 0x1a6001818e80c3 0x11ba037c00301b5 0xc23840718006) (w 0x1e6001847c80eb 0x2ea03ec0030925 0xc27640818006 0x23e001815c811b)) (q (w 0xea048c003035d 0xc2a0403b8006 0x25e0018252812b 0x14c204cc0030ac5) (w 0xc068409b8006 0x28600181d8813b 0x42053c003050d 0xc12a40118006)))) (q (q (q (w 0x2ae00181308153 0x9a006c0030019 0xc07a40278006 0x960018024815b) (w 0x54a057c00303d5 0xc00340b18006 0xd60018034800f 0x822059c0030359)) (q (w 0xc10240b58006 0x19603283c68007 0x214205bc0050165 0x229a05cc84b0052) (w 0x1e24008862d00de 0xbd409d40bb8056 0x30e42888b5017f 0x14008807f1122))) (q (q (w 0x2ca064c07f0f26 0x2ec00280c9005e 0x1e0c01d8882805f 0x91411e866e8167) (w 0x2cfc32782408193 0x32e01780050496 0x33642180110f09 0x33e421805f1121)) (q (w 0x3460088cbb10a1 0x3443c9805f0ef9 0x17c45a40d18166 0x32c06840d39096) (w 0x443c940d18176 0x32c06cc85101ab 0x1e7c00c877c81b7 0xbbc18080db00be))))))) (q (q (q (q (q (q (w 0x32c05d80d3147a 0x6601780d10756 0x32c00c802901b1 0x1403f88908033) (w 0x1ed403988fe805f 0x315c42840cb8f26 0x1fc3c980cb0022 0xbe05d802f0166)) (q (w 0x161c59f82c51085 0x1443a88910482 0x34605d802f0326 0x50404040db81b2) (w 0x2e400d879f0efa 0x36c2c382c5108a 0x34400c80bb005e 0x30a00dc0bb0166))) (q (q (w 0x22443c98011016e 0x1fc00d83ab000a 0x440c98850805f 0xbc00288910f26) (w 0x90459f80768103 0x1401780810326 0x16417d8a4a816f 0x1ac51e8b3500ae)) (q (w 0x69c0338199070a 0x2040fe80f9016e 0x6600c801b005e 0x28d200dc3130581) (w 0x1fc41d402f826a 0x32ec41d40578032 0x2d5441a40598032 0x92c17c883b0052)))) (q (q (q (w 0x6441d406b8006 0x27c00d81dc8103 0x50404080291516 0x1ac3ce850d132e) (w 0x16401588310ef6 0x8200dc0570032 0x279c0d282f705e2 0x3e4001824b05ba)) (q (w 0xa441a882d105e 0x15c002801b1076 0x9c1a940198032 0x64053804300f2) (w 0x1fc00c80b10f26 0x8600288908037 0x82013c2ef0099 0x8600c80050666))) (q (q (w 0x11c03c82510941 0xbbc68c402b8032 0x64010800d009a 0x15e316806e8043) (w 0x25403080d70301 0x244002804300a2 0x1722002c0190036 0x11c030802b0a5e)) (q (w 0x14a015c0190122 0x9c4d440318062 0x244023803080a3 0x4442840318032) (w 0x81a02cc7930042 0x32ec3be804d008a 0x10e401080590032 0x16465d884109f2))))) (q (q (q (q (w 0x244010884b0b72 0xac3be40458032 0x114423860700a6 0x164422800b0086) (w 0x6e00c80210036 0x1403780310c59 0x8402c801b0f3e 0x7b465d8840800b)) (q (w 0x212c02c879f0a02 0x8400280190122 0x24403d80148037 0x8400280590032) (w 0x14018877c800b 0x2a401080590036 0x1a41a940058032 0x229a00ac039011a))) (q (q (w 0x132009c8510026 0x4c45388510ee6 0xd4c055802c8027 0x5200cc08d011e) (w 0x5602380b1000e 0x23a009c0d50025 0x4a00dc2ad02f2 0x134c112402180ae)) (q (w 0x1443d887f10fa 0x143ef80b48057 0x1e3421c863309d6 0xa400a80f90056) (w 0x8405780110632 0x67403b40158026 0x5400280110632 0x1e240098021015e)))) (q (q (q (w 0x560fe80210022 0xae023803503c1 0x1df43c580a30f19 0x316c064402d800a) (w 0x16a40fa8a6f165e 0x266438587110e8e 0x19c12b85b90332 0xa5c07c80b5034e)) (q (w 0x1e12018c0050632 0x1dec005802b009e 0xc6404180b5034e 0x1401882a70022) (w 0x8600a80130042 0x272431984d9110d 0x29bc2d384eb18f6 0x8444f88a10b72))) (q (q (w 0x1400a80130052 0x21440b4801383fa 0x3f403983c6802b 0x18b403780148043) (w 0x62015c0d5002b 0xdfc21580fd00ca 0x54460087830592 0x169c0ba8a6f061e)) (q (w 0x1427980b5034e 0x4418c80130056 0x16c40d34019802a 0x272439888e70f26) (w 0x4418c80b5046e 0x4c00a8019000a 0xe400d807c802b 0x540b84019808e)))))) (q (q (q (q (q (w 0x512009c0130916 0x1c200ac14100ea 0x4b44488aa5097a 0x543da8c5705ba) (w 0x3464448401b8026 0x9e006805d004e 0xae04e8bb900e1 0xc60a0809d01cd)) (q (w 0xd63c780111099 0x6c01cc24b1135 0x1e4c0fe8005115e 0x9c3c9401b9076) (w 0x22a200dc01b004f 0x10e0028833167e 0x10c01c806b0f39 0xa405780990282))) (q (q (w 0x2222022c01b0026 0x1441987ad18ae 0x290409687ae809f 0xcc42d382dd05da) (w 0x54056802b009e 0x1bc02980450306 0x6c0fe80330052 0x238200ac0050026)) (q (w 0x19641018743075a 0x2bc3c185a70f96 0x1dec3c682f5005a 0xa418c80150f16) (w 0x128200ac0050036 0x1f42e480970a5e 0x11c019802900c2 0xb6009805300de)))) (q (q (q (w 0xb43c582950f19 0xa40fe8015008e 0x222200ac0050036 0x1441988a9017e) (w 0x272467682148037 0x239c46b861f148e 0xb62d3868f0d22 0x1164168b3f0481)) (q (w 0x21c01584d9019d 0x18243be8017015a 0xcc02f80af0c0e 0x4c05a80d9034e) (w 0x212200bc005002a 0xae00288af00be 0x1c4426d84b91255 0x1fa44cc89c9184e))) (q (q (w 0x29bc12b8c7b165e 0x34c2dc8a3d0332 0x213442888250052 0x4c01585a701f2) (w 0x13c02f80d8809f 0x13e00a8013002e 0x2514164805506a5 0x60c63d84eb16a6)) (q (w 0x7430485b914de 0x214401480330016 0x5401585a70a36 0x2e00280170026) (w 0x2c008805f0f25 0x2e0fe8013009e 0x2c083810d0f35 0x22bc01480428023))))) (q (q (q (q (w 0x1b40524015800a 0x1da4042814b03f2 0x2f5c063811b0472 0xb74280812d01be) (w 0x2c04d80310f5a 0x19643a586570d32 0x22bc01488a90026 0x543c5800505ea)) (q (w 0x200bc0051066 0x105c2a886c10046 0x29c4465844117c6 0x1d2c3a1824f0fb2) (w 0xbd45488d5f0406 0x3c2d380130a36 0xc6c64285430b72 0x600587cb071a))) (q (q (w 0x12c03985350041 0x441d877b123a 0xc6c642837f0166 0x11b407c800b0f96) (w 0xfa007c013002e 0xa43c6803105ba 0x20ea00ec0130016 0xc43da812d020e)) (q (w 0x4c00b800b0f26 0x84007801c8043 0x18c41a400f802e 0xa402d80390062) (w 0x5c00780130042 0x16f44058d90801f 0x2074537838f18f6 0x20d42dc85430636)))) (q (q (q (w 0x3044414017906e 0x22445da84d90196 0x3c0058013115e 0x34f40dd401d800a) (w 0x2ed4017876b0f1a 0x68c44582dd005a 0x2c00982f50002 0x91c02040018052)) (q (w 0xe3c59c82f705e2 0x20d416e87cb05da 0xa400d8001106e 0x600780f9003a) (w 0x1d0c4a381cd176d 0xb6c2e085bf06d2 0xbd40f989a30037 0x115c07c88b71076))) (q (q (w 0x1142d3824b059a 0x400a800b001e 0x92c07c8016803b 0x400a800b0b4e) (w 0x6a00bc01d0052 0x28c0f989a30346 0x169c166801705ea 0x92c00a804508ae)) (q (w 0x3e4005800f0002 0x266424686da8003 0x2ce439887370532 0x3e5a982ed061e) (w 0xc3a00ac00101b1 0x4600585010022 0x1df43138d8d1611 0x69c008801f0062)))))))) (q (q (q (q (w 0x14009851b016a 0x16e4007800a802f 0x400b400f8a86 0x24c4154017802a) (w 0x4c00b88250092 0x5e00a80010016 0x9404580111215 0xcc009851b0efa)) (q (w 0x69c05a800f0592 0x23cc584400f800a 0x3340d3800f0c4e 0x2c009851b016a) (w 0x5400b8003000a 0x245db40038002 0x2cbc17d89c9184e 0x28f42a180bd18f6))) (q (q (w 0x169c2dc819914de 0x2c05a8035034e 0x54001800101f2 0x2245374009800a) (w 0x20cc0148627106a 0xc004883b104a 0x2c009851b0002 0xe00c8001800a)) (q (w 0x2606c80270001 0x14040e781ed0075 0x4c3c588a90f5a 0x2401980290016) (w 0x2bc059400f800a 0x1eba008c0090026 0x1c1c3a18c8515be 0xf400780110142)))) (q (q (q (w 0x400480290016 0x314000400f8006 0xdbc00840158b4e 0x2400581a7003e) (w 0xdc304400f801e 0xcc00080470026 0x543c540118012 0x4400480290f1a)) (q (w 0x2200ac005001e 0xc2c6da4017815e 0x240098627000e 0x2e2003c00f0002) (w 0x21040508707190a 0xccc00a80071092 0x240058003002e 0x142001c0050002))) (q (q (w 0x400680030496 0x1ebc008878c800f 0x252c0048029000e 0x3400580030496) (w 0x47402640078002 0x140400f80110efa 0x2400580b514de 0x1400380030002)) (w 0x2402f80128003 0xc000884a8007 0x48029000e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h12 h14 h28 h44 h52 h56 h58 h59 h60 h62 h63 h64 h75 h92 h108 h120 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4026,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1079 21),(R u101 Z1940 101),Z3089⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4109,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R (R Z1311 u28 28) u58 58),(R Z2165 u108 108),Z3574⟩,⟨(R u14 Z675 14),(R u63 Z1572 63),(R u63 Z2401 63),Z3782⟩,⟨Z925,Z1770,Z2681,(R Z3927 u12 12)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4045,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1140 21),(R u101 Z1995 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z402,Z4134,Z402,Z402⟩,(R (R Z1364 u28 28) u59 59),(R (R (R Z2221 u75 75) u108 108) u123 123),Z3639⟩,⟨(R Z772 u75 75),(R (R Z1628 u28 28) u64 64),(R (R Z2456 u44 44) u64 64),Z3835⟩,⟨Z957,Z1809,(R u101 (R u85 Z2745 85) 101),Z3967⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4067,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 Z1192 56),Z2033,Z3331⟩,⟨(R u14 Z477 14),(R u85 Z1487 85),(R u62 Z2332 62),Z3690⟩,⟨Z810,(R Z1658 u92 92),Z2488,Z3881⟩,⟨Z1001,(R Z1866 u108 108),(R u63 (R u56 Z2815 56) 63),Z3986⟩⟩,⟨⟨⟨Z175,Z4086,Z175,Z175⟩,Z1235,(R u57 Z2083 57),Z3508⟩,⟨Z532,(R u62 Z1518 62),(R Z2376 u126 126),Z3752⟩,⟨(R u85 (R u65 Z873 65) 85),Z1732,Z2592,Z3906⟩,⟨(R Z1040 u92 92),Z1905,(R u121 Z2931 121),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4031 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),(R u37 Z1959 37),(R (R (R Z3102 u92 92) u108 108) u123 123)⟩,⟨⟨Z333,Z4116,Z333,Z333⟩,Z1319,(R Z2169 u108 108),Z3579⟩,⟨(R u14 Z683 14),Z1584,Z2412,Z3787⟩,⟨Z929,Z1775,Z2688,(R Z3931 u12 12)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4052,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1158 85),(R u101 Z1999 101),(R (R (R Z3311 u120 120) u126 126) u127 127)⟩,⟨⟨(R u1 Z408 1),Z4141,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1389 u92 92) u123 123),(R Z2299 u61 61),Z3651⟩,⟨Z777,(R (R Z1632 u28 28) u64 64),(R (R Z2461 u44 44) u64 64),Z3854⟩,⟨Z970,Z1817,(R u56 Z2765 56),Z3971⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4071,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1199,Z2048,Z3341⟩,⟨Z489,Z1500,(R u62 (R u14 Z2339 14) 62),Z3712⟩,⟨Z820,(R u37 (R u1 Z1677 1) 37),Z2537,Z3885⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z1870 u108 108),(R (R Z2856 u120 120) u127 127),Z3991⟩⟩,⟨⟨⟨Z181,Z4090,Z181,Z181⟩,(R u57 Z1248 57),(R u121 Z2102 121),Z3515⟩,⟨(R (R (R Z615 u75 75) u92 92) u108 108),Z1537,(R (R Z2381 u78 78) u126 126),Z3760⟩,⟨Z896,Z1750,(R (R Z2616 u52 52) u59 59),Z3910⟩,⟨(R u85 Z1061 85),(R u37 Z1909 37),(R u121 Z2939 121),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4037,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1108 85),(R u37 Z1970 37),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z344,(R Z4121 u60 60),Z344,Z344⟩,(R Z1338 u92 92),Z2188,Z3615⟩,⟨(R u14 Z697 14),Z1596,Z2421,Z3826⟩,⟨Z936,Z1788,(R Z2696 u120 120),(R Z3935 u12 12)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1168 85),(R u56 Z2019 56),Z3317⟩,⟨⟨(R u65 Z441 65),Z4148,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1393 u75 75) u123 123),(R u101 Z2311 101),Z3656⟩,⟨Z785,Z1646,Z2475,Z3873⟩,⟨Z981,(R (R Z1839 u44 44) u52 52),(R u62 Z2770 62),Z3975⟩⟩,⟨⟨⟨Z141,(R Z4076 u60 60),Z141,Z141⟩,Z1213,(R Z2060 u120 120),Z3456⟩,⟨Z501,(R u62 Z1507 62),(R u62 Z2343 62),Z3718⟩,⟨(R Z827 u78 78),(R u101 (R u65 Z1703 65) 101),(R (R Z2563 u52 52) u58 58),Z3898⟩,⟨Z1022,(R u101 Z1891 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3995⟩⟩,⟨⟨⟨Z186,(R Z4097 u60 60),Z186,Z186⟩,(R u121 Z1271 121),(R (R Z2138 u44 44) u58 58),Z3525⟩,⟨(R u14 Z622 14),(R u63 Z1557 63),Z2387,Z3764⟩,⟨Z901,Z1755,Z2630,(R Z3919 u12 12)⟩,⟨(R u85 Z1066 85),(R u37 Z1913 37),(R u121 Z2944 121),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4041,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1128,(R u101 Z1985 101),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z385,Z4127,Z385,Z385⟩,Z1352,(R Z2196 u59 59),Z3619⟩,⟨Z747,Z1606,(R Z2434 u127 127),Z3830⟩,⟨Z945,Z1799,(R u37 (R u21 Z2716 21) 37),Z3963⟩⟩,⟨⟨⟨Z88,Z4060,Z88,Z88⟩,Z1182,(R u56 Z2028 56),Z3322⟩,⟨⟨(R u14 Z465 14),(R Z4157 u60 60),(R u14 Z465 14),(R u14 Z465 14)⟩,(R Z1470 u61 61),(R u101 Z2320 101),Z3665⟩,⟨(R u14 Z793 14),(R Z1653 u92 92),(R Z2483 u108 108),Z3877⟩,⟨Z988,(R (R Z1844 u44 44) u52 52),(R u63 (R u56 Z2811 56) 63),Z3982⟩⟩,⟨⟨⟨Z157,Z4082,Z157,Z157⟩,Z1225,(R u57 Z2070 57),Z3488⟩,⟨(R Z510 u78 78),(R u62 Z1513 62),(R u62 (R u14 Z2348 14) 62),Z3724⟩,⟨(R u21 (R u1 Z847 1) 21),Z1724,Z2588,Z3902⟩,⟨Z1034,(R u101 Z1896 101),(R u57 Z2926 57),Z3999⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4105,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1293,(R (R Z2143 u44 44) u58 58),Z3568⟩,⟨(R (R Z666 u69 69) u78 78),(R u63 Z1563 63),(R u63 Z2392 63),Z3775⟩,⟨Z920,Z1761,(R Z2646 u123 123),(R Z3923 u12 12)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1935 101),(R u121 Z2976 121),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4027,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),(R u101 Z1941 101),(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4111 u60 60),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R Z1312 u28 28) u58 58),(R Z2166 u108 108),Z3575⟩,⟨(R u14 Z677 14),(R u63 Z1573 63),(R u63 Z2402 63),Z3783⟩,⟨Z926,Z1771,Z2682,(R Z3928 u12 12)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4047 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1144 21),(R u101 Z1996 101),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z403,Z4135,Z403,Z403⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2222 u75 75) u123 123),Z3641⟩,⟨(R Z773 u75 75),(R (R Z1629 u28 28) u64 64),(R (R Z2458 u44 44) u64 64),Z3837⟩,⟨Z967,Z1811,(R u101 (R u85 Z2746 85) 101),Z3968⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4068,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1193,Z2042,Z3333⟩,⟨(R u14 Z478 14),(R u85 Z1488 85),(R u14 Z2333 14),Z3707⟩,⟨Z811,Z1659,(R u57 Z2490 57),Z3882⟩,⟨(R (R Z1011 u28 28) u52 52),Z1867,(R u63 Z2823 63),Z3987⟩⟩,⟨⟨⟨Z176,Z4087,Z176,Z176⟩,(R u57 Z1239 57),(R u121 Z2093 121),Z3509⟩,⟨(R Z533 u12 12),(R u62 (R u14 Z1519 14) 62),(R (R Z2378 u78 78) u126 126),Z3756⟩,⟨(R u85 (R u65 Z875 65) 85),Z1734,Z2593,Z3907⟩,⟨(R Z1041 u92 92),(R u37 Z1906 37),(R u121 Z2932 121),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),(R u37 Z1960 37),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨Z334,Z4117,Z334,Z334⟩,(R Z1335 u92 92),Z2170,Z3589⟩,⟨(R u14 Z684 14),Z1585,Z2413,Z3789⟩,⟨Z930,Z1782,Z2689,(R Z3932 u12 12)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4053,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1159 85),Z2011,(R (R (R Z3312 u120 120) u126 126) u127 127)⟩,⟨⟨(R u1 Z411 1),Z4142,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R Z1390 u75 75) u92 92) u123 123),(R u101 Z2304 101),Z3652⟩,⟨(R u14 Z779 14),Z1640,Z2464,Z3861⟩,⟨Z971,Z1818,(R u56 Z2766 56),Z3972⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4072,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u56 Z1200 56),Z2052,Z3351⟩,⟨Z495,Z1501,Z2340,Z3713⟩,⟨Z821,(R u37 (R u1 Z1678 1) 37),Z2541,Z3886⟩,⟨Z1018,(R u37 (R Z1888 u5 5) 37),(R u56 Z2862 56),Z3992⟩⟩,⟨⟨⟨Z182,Z4092,Z182,Z182⟩,(R u57 Z1251 57),(R u121 Z2106 121),Z3519⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),(R (R Z1550 u78 78) u126 126),Z2382,Z3761⟩,⟨Z897,Z1752,(R Z2617 u52 52),Z3911⟩,⟨(R u85 Z1062 85),(R u37 Z1910 37),(R u121 Z2940 121),(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4038,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1109 85),(R u37 Z1972 37),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4124,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1339,(R (R Z2191 u44 44) u59 59),Z3616⟩,⟨Z724,(R Z1601 u127 127),Z2426,Z3827⟩,⟨Z941,Z1796,(R Z2698 u120 120),(R (R Z3937 u12 12) u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4057,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1169 85),Z2022,Z3318⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1449 21),(R u101 Z2313 101),Z3658⟩,⟨Z787,Z1647,Z2477,Z3874⟩,⟨Z982,(R Z1841 u52 52),(R u62 Z2771 62),Z3976⟩⟩,⟨⟨⟨Z148,Z4079,Z148,Z148⟩,Z1216,(R Z2061 u120 120),Z3458⟩,⟨Z505,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z2345 14) 62),Z3719⟩,⟨Z830,(R u101 (R u65 Z1704 65) 101),(R (R Z2565 u52 52) u58 58),Z3899⟩,⟨Z1025,(R u101 Z1892 101),(R (R u56 Z2883 56) u64 64),Z3996⟩⟩,⟨⟨⟨Z187,(R Z4098 u60 60),Z187,Z187⟩,(R u121 Z1274 121),(R (R Z2140 u44 44) u58 58),Z3563⟩,⟨Z656,Z1559,(R u63 Z2388 63),Z3769⟩,⟨Z903,Z1757,(R Z2641 u123 123),(R Z3920 u12 12)⟩,⟨(R u85 Z1068 85),(R u101 Z1932 101),(R (R u121 Z2945 121) u123 123),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),(R u101 Z1986 101),(R u63 Z3231 63)⟩,⟨⟨Z399,Z4128,Z399,Z399⟩,Z1353,(R (R Z2217 u108 108) u123 123),Z3620⟩,⟨Z749,Z1608,Z2435,Z3831⟩,⟨Z946,Z1800,(R u37 (R u21 Z2719 21) 37),Z3964⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4062 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1187,Z2029,Z3325⟩,⟨(R u14 Z466 14),(R u85 Z1475 85),Z2325,Z3668⟩,⟨Z797,(R Z1654 u92 92),(R Z2484 u108 108),Z3878⟩,⟨Z989,Z1848,(R u56 Z2812 56),Z3983⟩⟩,⟨⟨⟨Z160,Z4083,Z160,Z160⟩,(R Z1230 u120 120),(R u57 Z2074 57),Z3491⟩,⟨Z524,(R u62 Z1515 62),(R u62 (R u14 Z2349 14) 62),Z3735⟩,⟨(R u21 (R u1 Z849 1) 21),Z1726,Z2589,Z3903⟩,⟨(R Z1036 u92 92),(R u101 Z1898 101),(R u57 Z2927 57),Z4000⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4106,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1294,Z2150,Z3569⟩,⟨(R (R Z668 u69 69) u78 78),(R u63 Z1566 63),(R u63 Z2394 63),Z3776⟩,⟨Z922,Z1762,Z2675,(R Z3924 u12 12)⟩,⟨Z1076,(R u101 Z1936 101),(R u121 Z2980 121),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4028,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),Z1957,(R (R Z3100 u92 92) u123 123)⟩,⟨⟨Z300,Z4114,Z300,Z300⟩,(R Z1313 u58 58),(R Z2167 u108 108),Z3577⟩,⟨(R u14 Z678 14),Z1580,Z2404,Z3784⟩,⟨Z927,Z1773,Z2683,(R Z3929 u12 12)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4050,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1156 85),(R u101 Z1997 101),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z404,Z4136,Z404,Z404⟩,(R Z1367 u59 59),Z2276,Z3645⟩,⟨(R Z775 u75 75),(R Z1630 u64 64),(R Z2459 u64 64),Z3840⟩,⟨Z968,Z1813,Z2753,Z3969⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4069,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u56 Z1195 56),Z2044,Z3337⟩,⟨Z479,(R u85 Z1490 85),(R u62 Z2335 62),Z3708⟩,⟨Z812,(R u37 (R u1 Z1666 1) 37),Z2511,Z3883⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z1868 u108 108),(R u63 Z2824 63),Z3988⟩⟩,⟨⟨⟨Z177,Z4088,Z177,Z177⟩,(R u57 Z1242 57),(R u121 Z2096 121),Z3510⟩,⟨(R (R Z612 u75 75) u92 92),(R u62 (R u14 Z1520 14) 62),(R (R Z2379 u78 78) u126 126),Z3758⟩,⟨Z883,Z1737,Z2594,Z3908⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1907 37),(R u121 Z2933 121),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4035,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1105 85),(R u37 Z1961 37),(R (R Z3155 u126 126) u127 127)⟩,⟨⟨Z335,Z4118,Z335,Z335⟩,(R Z1336 u92 92),Z2181,Z3591⟩,⟨(R u14 Z687 14),Z1587,Z2415,Z3791⟩,⟨Z932,Z1785,Z2693,(R Z3933 u12 12)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4054,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1166 85),Z2016,(R (R (R Z3314 u120 120) u126 126) u127 127)⟩,⟨⟨(R u65 Z437 65),Z4143,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1391 u75 75) u92 92) u123 123),(R u101 Z2307 101),Z3653⟩,⟨(R u14 Z780 14),Z1641,Z2469,Z3866⟩,⟨Z972,Z1819,(R u62 (R u56 Z2767 56) 62),Z3973⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4073,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u56 Z1201 56),Z2055,Z3378⟩,⟨Z499,(R u62 Z1504 62),(R u62 Z2341 62),Z3715⟩,⟨Z822,(R u101 (R u65 Z1692 65) 101),Z2551,(R Z3895 u12 12)⟩,⟨Z1019,(R u101 Z1889 101),(R u56 Z2863 56),Z3993⟩⟩,⟨⟨⟨Z184,Z4093,Z184,Z184⟩,(R u121 Z1265 121),Z2117,Z3521⟩,⟨(R (R Z617 u92 92) u108 108),(R (R Z1551 u78 78) u126 126),Z2383,Z3762⟩,⟨Z898,Z1753,(R (R Z2618 u52 52) u59 59),Z3913⟩,⟨(R u85 Z1064 85),(R u37 Z1911 37),(R u121 Z2942 121),(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4039,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1111 85),(R u37 Z1974 37),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R Z352 u69 69),Z4125,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1340 u92 92),(R (R Z2193 u44 44) u59 59),Z3617⟩,⟨Z730,(R Z1603 u127 127),(R Z2429 u127 127),Z3828⟩,⟨Z943,Z1797,Z2700,Z3961⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4058,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1170 85),(R u56 Z2023 56),Z3319⟩,⟨⟨(R Z455 u75 75),(R Z4151 u60 60),(R Z455 u75 75),(R Z455 u75 75)⟩,(R u21 Z1452 21),(R u101 Z2316 101),Z3660⟩,⟨(R u14 Z791 14),Z1648,Z2481,Z3875⟩,⟨Z983,(R (R Z1842 u44 44) u52 52),(R (R Z2803 u120 120) u126 126),(R Z3978 u60 60)⟩⟩,⟨⟨⟨Z151,Z4080,Z151,Z151⟩,Z1219,Z2064,Z3465⟩,⟨(R Z506 u78 78),Z1511,(R u62 Z2346 62),Z3721⟩,⟨(R u21 (R u1 Z836 1) 21),Z1712,(R (R Z2567 u52 52) u58 58),Z3900⟩,⟨Z1027,(R u101 Z1894 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3997⟩⟩,⟨⟨⟨Z190,Z4103,Z190,Z190⟩,(R u121 Z1277 121),(R (R Z2141 u44 44) u58 58),Z3564⟩,⟨Z657,(R u63 Z1560 63),Z2389,Z3773⟩,⟨Z904,Z1758,(R Z2642 u123 123),(R Z3921 u12 12)⟩,⟨(R u85 Z1069 85),(R u101 Z1933 101),(R u121 Z2974 121),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4043,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1131 21),(R u101 Z1987 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z400,(R Z4130 u60 60),Z400,Z400⟩,Z1358,(R (R (R Z2219 u75 75) u108 108) u123 123),Z3632⟩,⟨Z760,Z1609,Z2437,Z3832⟩,⟨Z954,Z1801,(R u101 (R u85 Z2736 85) 101),Z3965⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4065,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 Z1189 56),(R u56 Z2030 56),Z3327⟩,⟨Z469,(R u85 Z1481 85),Z2329,Z3670⟩,⟨Z808,(R Z1655 u92 92),(R Z2486 u108 108),Z3879⟩,⟨Z990,Z1854,(R u56 Z2813 56),Z3984⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4084,(R Z163 u12 12),(R Z163 u12 12)⟩,(R Z1231 u120 120),(R u57 Z2076 57),Z3495⟩,⟨Z528,(R u62 (R u14 Z1516 14) 62),Z2356,Z3737⟩,⟨(R u85 (R u65 Z862 65) 85),Z1727,Z2590,Z3904⟩,⟨(R Z1037 u92 92),(R u101 Z1901 101),(R u57 Z2928 57),Z4001⟩⟩,⟨⟨⟨Z289,Z4107,Z289,Z289⟩,Z1305,Z2152,Z3570⟩,⟨(R (R Z669 u69 69) u78 78),(R u63 Z1569 63),(R u63 Z2398 63),Z3778⟩,⟨Z923,Z1763,Z2676,(R Z3925 u12 12)⟩,⟨(R u21 Z1077 21),(R u101 Z1937 101),(R u121 Z2981 121),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4029,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1085 21),Z1958,(R (R (R Z3101 u92 92) u108 108) u123 123)⟩,⟨⟨Z331,Z4115,Z331,Z331⟩,(R (R Z1314 u28 28) u58 58),Z2168,Z3578⟩,⟨(R u14 Z681 14),Z1582,Z2409,Z3786⟩,⟨Z928,Z1774,Z2687,(R Z3930 u12 12)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4051,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),(R u101 Z1998 101),Z3309⟩,⟨⟨Z405,(R Z4138 u60 60),Z405,Z405⟩,Z1378,(R u37 Z2278 37),Z3649⟩,⟨(R Z776 u75 75),(R (R Z1631 u28 28) u64 64),(R (R Z2460 u44 44) u64 64),Z3841⟩,⟨Z969,Z1814,(R u62 (R u56 Z2764 56) 62),Z3970⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4070,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 Z1197 56),Z2046,Z3339⟩,⟨Z488,Z1496,(R u14 Z2336 14),Z3710⟩,⟨Z813,(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121),Z3884⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z1869 u108 108),(R (R Z2853 u120 120) u127 127),Z3990⟩⟩,⟨⟨⟨Z178,Z4089,Z178,Z178⟩,(R u57 Z1245 57),(R u121 Z2100 121),Z3512⟩,⟨(R (R (R Z614 u75 75) u92 92) u108 108),Z1527,(R (R Z2380 u78 78) u126 126),Z3759⟩,⟨Z894,Z1749,(R (R Z2615 u52 52) u59 59),Z3909⟩,⟨(R u85 Z1060 85),(R u37 Z1908 37),(R u121 Z2934 121),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4036,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),(R u37 Z1969 37),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z343,Z4119,Z343,Z343⟩,(R Z1337 u92 92),Z2183,Z3614⟩,⟨(R u14 Z694 14),Z1591,Z2417,Z3792⟩,⟨Z933,Z1787,(R Z2694 u120 120),(R Z3934 u12 12)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1167 85),(R u56 Z2017 56),(R (R Z3316 u120 120) u126 126)⟩,⟨⟨(R u65 Z440 65),(R Z4145 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1392 u75 75) u92 92) u123 123),(R u101 Z2310 101),Z3654⟩,⟨(R u14 Z781 14),Z1642,Z2471,Z3868⟩,⟨Z980,Z1822,(R u62 (R u56 Z2768 56) 62),Z3974⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4074,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u56 Z1202 56),(R Z2058 u120 120),Z3424⟩,⟨Z500,(R u14 Z1506 14),(R u14 Z2342 14),Z3716⟩,⟨(R Z824 u78 78),(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u52 52) u58 58),Z3897⟩,⟨Z1021,(R u101 Z1890 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3994⟩⟩,⟨⟨⟨Z185,Z4094,Z185,Z185⟩,(R u121 Z1268 121),Z2135,Z3524⟩,⟨(R u14 Z621 14),Z1553,(R u63 Z2385 63),Z3763⟩,⟨Z899,Z1754,(R (R Z2619 u52 52) u59 59),(R Z3915 u60 60)⟩,⟨(R u85 Z1065 85),(R u37 Z1912 37),(R u121 Z2943 121),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4040,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1112 85),Z1983,(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨Z353,Z4126,Z353,Z353⟩,Z1341,(R (R Z2194 u44 44) u59 59),Z3618⟩,⟨Z740,(R Z1605 u127 127),(R Z2432 u127 127),Z3829⟩,⟨Z944,Z1798,(R u37 (R u21 Z2710 21) 37),Z3962⟩⟩,⟨⟨⟨Z87,Z4059,Z87,Z87⟩,Z1180,(R u56 Z2025 56),Z3321⟩,⟨⟨Z459,(R Z4156 u60 60),Z459,Z459⟩,(R u21 Z1461 21),(R u101 Z2317 101),Z3661⟩,⟨(R u14 Z792 14),Z1652,(R Z2482 u108 108),Z3876⟩,⟨Z985,(R (R Z1843 u44 44) u52 52),Z2806,Z3981⟩⟩,⟨⟨⟨Z154,Z4081,Z154,Z154⟩,Z1222,(R u57 Z2067 57),Z3467⟩,⟨(R Z507 u78 78),(R u14 Z1512 14),(R u14 Z2347 14),Z3722⟩,⟨(R u21 (R u1 Z842 1) 21),Z1723,Z2583,Z3901⟩,⟨Z1031,(R u101 Z1895 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3998⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4104,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1288,(R Z2142 u58 58),Z3566⟩,⟨(R (R Z665 u69 69) u78 78),(R u63 Z1562 63),(R u63 Z2390 63),Z3774⟩,⟨Z906,Z1760,(R Z2644 u123 123),(R Z3922 u12 12)⟩,⟨(R u85 Z1073 85),(R u101 Z1934 101),(R u121 Z2975 121),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4044,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1133 21),(R u101 Z1988 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z401,Z4133,Z401,Z401⟩,(R (R Z1363 u28 28) u59 59),(R (R (R Z2220 u75 75) u108 108) u123 123),Z3635⟩,⟨(R Z771 u75 75),(R Z1627 u28 28),Z2444,Z3833⟩,⟨Z956,Z1808,(R u101 (R u85 Z2742 85) 101),Z3966⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4066,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u56 Z1191 56),(R u56 Z2031 56),Z3328⟩,⟨(R u14 Z476 14),(R u85 Z1482 85),Z2330,Z3680⟩,⟨Z809,(R Z1657 u92 92),(R Z2487 u108 108),Z3880⟩,⟨Z995,(R Z1865 u108 108),(R u63 (R u56 Z2814 56) 63),Z3985⟩⟩,⟨⟨⟨Z172,Z4085,Z172,Z172⟩,(R Z1232 u120 120),(R u57 Z2080 57),Z3501⟩,⟨Z531,(R u14 Z1517 14),Z2366,Z3739⟩,⟨(R u85 (R u65 Z868 65) 85),Z1729,Z2591,Z3905⟩,⟨(R Z1039 u92 92),(R u101 (R Z1904 u69 69) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4002⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4108,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R (R Z1310 u28 28) u58 58),(R Z2164 u108 108),Z3572⟩,⟨(R u14 Z674 14),(R u63 Z1571 63),(R u63 Z2399 63),Z3780⟩,⟨Z924,Z1765,Z2677,(R Z3926 u12 12)⟩,⟨(R u21 Z1078 21),(R u101 Z1939 101),(R u121 Z2982 121),Z4025⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
