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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15772336214) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185293) (lf 123709085573265) (lf 3359031)) (node (lf 112161729912964) (lf 1499191) (lf 123709890978005) (lf 3408241)) (node (lf 6241345557) (lf 1441187618913386528) (lf 1071984270166999206) (lf 10940039198)) (node (lf 125906229436549) (lf 40136939708425) (lf 1126034062429536434) (lf 125356405981236))) (node (node (lf 4630814725) (lf 11745419407) (lf 14698602707) (lf 3293509)) (node (lf 1728659) (lf 16845889723) (lf 123710025195735) (lf 3441021)) (node (lf 8191210140627843104910) (lf 680003) (lf 1117020816129196200) (lf 11275624488)) (node (lf 127005875314855) (lf 1794253) (lf 208914457788476) (lf 16644489270))) (node (node (lf 11208302727) (lf 106114751766697) (lf 1098999269653250196) (lf 3391829)) (node (lf 117110136283269) (lf 106115557187765) (lf 141302345474257) (lf 98965710602256)) (node (lf 106113677861009) (lf 125907840344261) (lf 130307833233580) (lf 15033172003)) (node (lf 92919941079177) (lf 15906513101) (lf 3227907) (lf 14362001475))) (node (node (lf 110511187370119) (lf 33538661834789) (lf 14967070875) (lf 3473761)) (node (lf 12282224775) (lf 106115691405471) (lf 1603336999258325028) (lf 11275534376)) (node (lf 29139809902597) (lf 56630687948871) (lf 1657385143260282928) (lf 116559507521576)) (node (lf 1925293) (lf 14966989007) (lf 3227941) (lf 125357748158536)))) (node (node (node (node (lf 1597573) (lf 15033262176) (lf 1597573) (lf 1597573)) (lf 15906218125) (lf 1008921229322191048) (lf 3506487)) (node (lf 113811198713999) (lf 170428463505458) (lf 123160135106764) (lf 3539313)) (node (lf 6241624097) (lf 106115557105825) (lf 136904835916005) (lf 105563719991326)) (node (lf 30239724216359) (lf 1477224663142154248) (lf 16443547861) (lf 16644472884))) (node (node (lf 13221568645) (lf 8781505959783715618958) (lf 51132995510293) (lf 3375433)) (node (lf 5704425491) (lf 4094124085) (lf 123710025097375) (lf 3359103)) (node (lf 6509830175) (lf 1728707) (lf 876643) (lf 12215148598)) (node (lf 127005875298439) (lf 1925327) (lf 25636487262) (lf 116561118134336))) (node (node (lf 13355835527) (lf 797232803100295312) (lf 188022797295698) (lf 3539285)) (node (lf 10671562899) (lf 1564735) (lf 1013431976714698912) (lf 13087408144)) (node (lf 1335331) (lf 125908377247941) (lf 7449927759) (lf 15435874339)) (node (lf 97318121808009) (lf 14832738445) (lf 3350935) (lf 15301640259))) (node (node (lf 110511187370117) (lf 1387141674136125460) (lf 6510321755) (lf 3375461)) (node (lf 819742003801768070) (lf 105015911309471) (lf 9003074085041039229092) (lf 1245251)) (node (lf 55528894275589) (lf 118211393167559) (lf 811059) (lf 126455112319016)) (node (lf 1532067) (lf 1712209) (lf 3424553) (lf 16644636744)))) (node (node (node (node (lf 1335443) (lf 15301697636) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 6107603027) (lf 3408193)) (node (lf 7674566190327676371080) (lf 12282388647) (lf 53332690001951) (lf 3506547)) (node (lf 52231030431771) (lf 869299194305052832) (lf 136904835915945) (lf 116558836432926)) (node (lf 56627600613383) (lf 1044949476249747652) (lf 140754200461544) (lf 109963377180726))) (node (node (lf 11074183301) (lf 3288703017) (lf 12544200348022960848916) (lf 3490121)) (node (lf 5704687637) (lf 4362575925) (lf 53332690051153) (lf 3473791)) (node (lf 4362346513) (lf 55530505183301) (lf 2056427) (lf 1335363)) (node (lf 1384489) (lf 5436448837) (lf 210014103650366) (lf 126456722931776))) (node (node (lf 1122313) (lf 3557187603) (lf 14967038151) (lf 3473751)) (node (lf 12282224793) (lf 4362592303) (lf 1859683) (lf 123154966773776)) (node (lf 811043) (lf 8412634141899923931268) (lf 7449927759) (lf 2031651)) (node (lf 1044931881915957412) (lf 6376005711) (lf 3547567) (lf 1925187))) (node (node (lf 110512261177481) (lf 103915996995749) (lf 6510321749) (lf 3506533)) (node (lf 87971199090824) (lf 1581121) (lf 9003074085041038983332) (lf 14362542166)) (node (lf 95119098552453) (lf 118210990497927) (lf 2007267) (lf 100067638165556)) (node (lf 4094042157) (lf 5436448841) (lf 3309867) (lf 126458065109076)))) (node (node (node (node (lf 1409359877) (lf 15772467302) (lf 1409359877) (lf 1409359877)) (lf 12819243183) (lf 6107586579) (lf 3522881)) (node (lf 1220755) (lf 4094124083) (lf 6376087583) (lf 3219847)) (node (lf 12819095707) (lf 1153027620096835744) (lf 128108474212521) (lf 126454441230366)) (node (lf 100617059377319) (lf 1044949476249731208) (lf 138004414546106) (lf 125356540198966))) (node (node (lf 1105927) (lf 3288670225) (lf 990909030104334484) (lf 3342667)) (node (lf 117110136283283) (lf 4094074925) (lf 1585320401457250336) (lf 86871082516496)) (node (lf 106113677910169) (lf 55531042086981) (lf 893005) (lf 14227767331)) (node (lf 1333091880732508196) (lf 7315497029) (lf 17248813248) (lf 13422362691))) (node (node (lf 40134926016521) (lf 12550840499) (lf 14967087323) (lf 3318163)) (node (lf 14429905049) (lf 4228309039) (lf 1876069) (lf 16644177936)) (node (lf 1859747) (lf 56630151028807) (lf 7449976913) (lf 105564391079976)) (node (lf 10994736881380318609442) (lf 7449862223) (lf 3522845) (lf 2031811))) (node (node (lf 3020038157) (lf 1098981675319574676) (lf 6241820749) (lf 3424615)) (node (lf 102265185853586) (lf 1441187619047702576) (lf 1612345298024710182) (lf 1245291)) (node (lf 125905424130181) (lf 8486430125394151096454) (lf 2056371) (lf 109963242962996)) (node (lf 12685025453) (lf 5436416017) (lf 3424565) (lf 123159664394326))))) (node (node (node (node (node (lf 1106053) (lf 16644751446) (lf 1106053) (lf 1106053)) (lf 15906218149) (lf 123709085556937) (lf 3408183)) (node (lf 1171471) (lf 34638307680295) (lf 123709890928845) (lf 3441009)) (node (lf 6241624091) (lf 141300197744829) (lf 1044962122311188646) (lf 92369580261406)) (node (lf 6641602578041397330052) (lf 1477224663142154308) (lf 16712114405) (lf 126455917625396))) (node (node (lf 9463472261) (lf 16040452263) (lf 14430134419) (lf 3227975)) (node (lf 14161240211) (lf 12550824091) (lf 123710025195679) (lf 3473789)) (node (lf 1318945) (lf 811075) (lf 1925227) (lf 12080021539)) (node (lf 127004935774343) (lf 1925325) (lf 208914457788476) (lf 12885450816))) (node (node (lf 13355786375) (lf 106114751766673) (lf 1761367) (lf 3424597)) (node (lf 810731505810817156) (lf 106115557138605) (lf 141302345474209) (lf 100065222246416)) (node (lf 123705863905425) (lf 125908377215173) (lf 130307833036972) (lf 15033720928)) (node (lf 128104447402149) (lf 14832738501) (lf 3252619) (lf 14362894422))) (node (node (lf 110512261111943) (lf 33538661834773) (lf 14698569883) (lf 3490145)) (node (lf 14429708423) (lf 106115691372719) (lf 1603340847750348836) (lf 12080840756)) (node (lf 55528894308389) (lf 56630687883271) (lf 202317522141232) (lf 117659019165736)) (node (lf 1433763) (lf 16040730831) (lf 3227943) (lf 126457259802696)))) (node (node (node (node (lf 1204359) (lf 15772418144) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 1008921229322190992) (lf 3522871)) (node (lf 927837191354310790) (lf 170427993702438) (lf 1826911) (lf 3359091)) (node (lf 10478164998020239933460) (lf 141300197728433) (lf 128108608659657) (lf 10603749406)) (node (lf 56628003282983) (lf 1477224663142137864) (lf 16443547829) (lf 105565330604086))) (node (node (lf 10000375941) (lf 1450033) (lf 1531274456545771588) (lf 3408201)) (node (lf 46732801122323) (lf 4094124085) (lf 1008928926708908190) (lf 3383707)) (node (lf 35736342749201) (lf 1859779) (lf 1941739) (lf 12885426211)) (node (lf 6715398561535624495238) (lf 1794243) (lf 25636487230) (lf 117660629778496))) (node (node (lf 1368199) (lf 1466419) (lf 188022327492678) (lf 3359063)) (node (lf 12282175635) (lf 4362592315) (lf 1153045214564941984) (lf 109960827043856)) (node (lf 303139) (lf 125907840311429) (lf 7449927727) (lf 15436374118)) (node (lf 128104447385737) (lf 15906480269) (lf 3416479) (lf 15302418532))) (node (node (lf 110512261111941) (lf 1387137825643986964) (lf 6241869909) (lf 3391845)) (node (lf 963857191877623942) (lf 105015642808479) (lf 8707908163813707907236) (lf 1597592)) (node (lf 88253503491431971867082756) (lf 127007486189767) (lf 679987) (lf 11275165736)) (node (lf 1925307) (lf 53331750412361) (lf 3457321) (lf 117661971955796)))) (node (node (node (node (lf 1597587) (lf 15772450916) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 5704933395) (lf 3440961)) (node (lf 7674638256168252850316) (lf 12819292327) (lf 6510338127) (lf 3539315)) (node (lf 10551960982613844549658) (lf 1153027620231151792) (lf 128108608430249) (lf 117658348077086)) (node (lf 56628540203047) (lf 936859236700815496) (lf 17181909236) (lf 116560447045686))) (node (node (lf 13221666949) (lf 4362477613) (lf 1531274456545656852) (lf 3539273)) (node (lf 46732801122309) (lf 4362575925) (lf 1585320401457348688) (lf 3506559)) (node (lf 6509830161) (lf 55531042054213) (lf 1941613) (lf 1597603)) (node (lf 26940786663461) (lf 6241787981) (lf 141303956119745) (lf 12885778496))) (node (node (lf 40133315338247) (lf 3959873587) (lf 122060220809414) (lf 3490135)) (node (lf 14429708441) (lf 4362592287) (lf 6913040483) (lf 125353990062096)) (node (lf 1351843) (lf 8412670172895966150788) (lf 7449927727) (lf 2031779)) (node (lf 1044928033423917192) (lf 7449747535) (lf 3383707) (lf 1597547))) (node (node (lf 110512261243017) (lf 134702859460773) (lf 6510321749) (lf 3539301)) (node (lf 1269787) (lf 35738356260913) (lf 1892455) (lf 15033630816)) (node (lf 125905692598437) (lf 127007083520135) (lf 2007251) (lf 105565196386356)) (node (lf 4094009381) (lf 6510223437) (lf 3326251) (lf 14227955796)))) (node (node (node (node (lf 2483101701) (lf 16644882534) (lf 2483101701) (lf 2483101701)) (lf 11879702671) (lf 14430150867) (lf 3547567)) (node (lf 10403094675) (lf 11584834534455804051482) (lf 6376054863) (lf 3375485)) (node (lf 14966579355) (lf 1597507) (lf 136904835670185) (lf 15771877406)) (node (lf 96218610196615) (lf 12175328519692063703106) (lf 25502253148) (lf 126456051843126))) (node (node (lf 4764803079) (lf 4362477585) (lf 1098999269653364884) (lf 3359055)) (node (lf 99516071190661) (lf 4094074925) (lf 1585320401323032608) (lf 9663963152)) (node (lf 123705863954585) (lf 55531042021381) (lf 892973) (lf 14228414548)) (node (lf 1333088032240467976) (lf 7315628109) (lf 3162371) (lf 13423370312))) (node (node (lf 9740205138888510980100) (lf 12148170899) (lf 14832853203) (lf 3375457)) (node (lf 12282224787) (lf 4228309023) (lf 55531981545509) (lf 10604445726)) (node (lf 1351717) (lf 56630687899719) (lf 7449976881) (lf 11274838056)) (node (lf 1433773) (lf 7449731087) (lf 3490079) (lf 116561655005256))) (node (node (lf 5167521805) (lf 1098977826827436180) (lf 6241820749) (lf 3457383)) (node (lf 119857371898002) (lf 1441187619047702560) (lf 1612349146650951718) (lf 1925272)) (node (lf 99517413499013) (lf 8486466157489704943750) (lf 1859795) (lf 116560312827956)) (node (lf 11879686285) (lf 6510223377) (lf 3473717) (lf 125358687682646))))) (node (node (node (node (node (lf 1204357) (lf 125359358771296) (lf 1204357) (lf 1204357)) (lf 12684992653) (lf 123709085556881) (lf 3424567)) (node (lf 87420906365063) (lf 1396149973036711974) (lf 123160135155924) (lf 3457393)) (node (lf 4093911061) (lf 106115691323553) (lf 1071984270166769830) (lf 98966650126366)) (node (lf 8412490009117514285188) (lf 12101424440460528091144) (lf 16712114389) (lf 12080472116))) (node (node (lf 10000343173) (lf 12819226767) (lf 8043744303020015894674) (lf 3293511)) (node (lf 1220629) (lf 1548349) (lf 123710025162959) (lf 3506557)) (node (lf 2214846481) (lf 1614019) (lf 893035) (lf 12080930868)) (node (lf 127005875364007) (lf 1695939) (lf 208914457788476) (lf 13087801408))) (node (node (lf 1171591) (lf 106114751733905) (lf 52232641470535) (lf 3473749)) (node (lf 954846693886673028) (lf 105565801365676) (lf 141302345375905) (lf 105562780467216)) (node (lf 123708011454617) (lf 117111478853765) (lf 1957999) (lf 15301640227)) (node (lf 97318121824393) (lf 15906480325) (lf 3293443) (lf 15033172035))) (node (node (lf 84122371432581) (lf 33538661720085) (lf 9224371956933029675162) (lf 3514795)) (node (lf 14429905055) (lf 106115691372703) (lf 128108474179749) (lf 12215058486)) (node (lf 55528088969221) (lf 98530627489893313900199942) (lf 202317387923504) (lf 123156577386536)) (node (lf 1532079) (lf 16040714439) (lf 3375401) (lf 13422649416)))) (node (node (node (node (lf 1335431) (lf 16644833376) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 1728595) (lf 3391803)) (node (lf 1187857) (lf 170428463505446) (lf 6510338139) (lf 3391859)) (node (lf 10478164998020239884300) (lf 141300197728417) (lf 128108608659625) (lf 13087522846)) (node (lf 30239321546759) (lf 128107132035271) (lf 16443416757) (lf 12214362166))) (node (node (lf 11074117765) (lf 3288719401) (lf 1531274456545771540) (lf 3424585)) (node (lf 3556941829) (lf 499771) (lf 1004422578034032798) (lf 3408255)) (node (lf 53328528793617) (lf 1613893) (lf 1958123) (lf 12886237248)) (node (lf 8486285992611741450374) (lf 1925339) (lf 25636356158) (lf 123158187999296))) (node (node (lf 1630343) (lf 3691421747) (lf 188022797295686) (lf 3408215)) (node (lf 14429659283) (lf 35738356211743) (lf 1153045214564843680) (lf 116557896908816)) (node (lf 319523) (lf 125908377182341) (lf 909391) (lf 1335403)) (node (lf 128104984289417) (lf 8707854109071898083468) (lf 3449251) (lf 15435874371))) (node (node (lf 92919001391241) (lf 11363464594523139899412) (lf 6241869909) (lf 3424613)) (node (lf 963870386419810438) (lf 864796144299262110) (lf 9003056068993060733092) (lf 13423018056)) (node (lf 88255274378863047984037892) (lf 113812943986823) (lf 203416228479026) (lf 15771959336)) (node (lf 1053944579064430754) (lf 5436465225) (lf 3522857) (lf 123159530176596)))) (node (node (node (node (lf 873787397950718084) (lf 16644866148) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 6107619411) (lf 3473729)) (node (lf 7674638256168252850312) (lf 104465887019174) (lf 6510338079) (lf 3252619)) (node (lf 10551960982613844549646) (lf 1153027620231151776) (lf 136904835899593) (lf 123155906297886)) (node (lf 56628540137479) (lf 1044945627757707400) (lf 16712106216) (lf 117659958689846))) (node (node (lf 13221798021) (lf 35737416572945) (lf 117112149942421) (lf 3244363)) (node (lf 99516071190675) (lf 4362575917) (lf 1585320401457348640) (lf 3539327)) (node (lf 6510092321) (lf 46734143692805) (lf 893029) (lf 13422362659)) (node (lf 26940786663433) (lf 7315529805) (lf 17249009888) (lf 15772155968))) (node (node (lf 40134925950983) (lf 3691405331) (lf 6376104027) (lf 3539287)) (node (lf 12282175623) (lf 4228341815) (lf 106993846205060452603936802) (lf 126453501706256)) (node (lf 1368227) (lf 1630279) (lf 131407344877774) (lf 98967321215016)) (node (lf 1044931881915957384) (lf 6375989319) (lf 3178761) (lf 1925315))) (node (node (lf 7379454313395251101828) (lf 846776247694688404) (lf 6510321741) (lf 3359079)) (node (lf 3959676955) (lf 35738356260897) (lf 1612349146651181126) (lf 15302066276)) (node (lf 99517145063557) (lf 127008023109831) (lf 2007219) (lf 12080144436)) (node (lf 7315365933) (lf 6510223433) (lf 3375413) (lf 15772319828)))) (node (node (node (node (lf 4630585349) (lf 2031723) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 14698586323) (lf 3178821)) (node (lf 1269907) (lf 12819341499) (lf 6376054815) (lf 3391869)) (node (lf 12819095695) (lf 565315) (lf 1117020816129425608) (lf 16644292638)) (node (lf 127005338443943) (lf 1695949) (lf 25502253116) (lf 12214689846))) (node (node (lf 4765048839) (lf 106114751783081) (lf 1098995421161226388) (lf 3211601)) (node (lf 117108257235077) (lf 499765) (lf 141302345490653) (lf 10939924496)) (node (lf 106113677910161) (lf 97926090784102505085681668) (lf 7315693645) (lf 14362001443)) (node (lf 1333091880732508168) (lf 14027432133) (lf 3187075) (lf 14227767363))) (node (node (lf 84122371432583) (lf 6863008549520194945170) (lf 16846135515) (lf 3408225)) (node (lf 14429708435) (lf 4228243487) (lf 1603340847750594628) (lf 1245219)) (node (lf 29140078370853) (lf 47833655336967) (lf 202317522370640) (lf 13087604776)) (node (lf 1417379) (lf 100949364644900102929432590) (lf 3522847) (lf 117661166649416))) (node (node (lf 95117487743109) (lf 9002857884217955877012) (lf 761941) (lf 3539303)) (node (lf 981886983952621714) (lf 11806208975238779502624) (lf 128108608413863) (lf 2031768)) (node (lf 125906229502117) (lf 1646665) (lf 1859763) (lf 117659824472116)) (node (lf 15906250925) (lf 101553310987325458780586000) (lf 3506485) (lf 126458199326806))))) (node (node (node (node (node (lf 1335429) (lf 126458870415456) (lf 1335429) (lf 1335429)) (lf 15906349229) (lf 123709085524113) (lf 3473719)) (node (lf 96217938927759) (lf 1396149973036711974) (lf 123160135155916) (lf 3482023)) (node (lf 6241394709) (lf 141300197744817) (lf 1071983720075411622) (lf 100066161770526)) (node (lf 1368103) (lf 1477220814650114056) (lf 16712114357) (lf 15772057652))) (node (node (lf 11074084997) (lf 16040583343) (lf 1744981) (lf 3342663)) (node (lf 3556941843) (lf 4362575931) (lf 123710025162911) (lf 3539325)) (node (lf 4362346527) (lf 1630403) (lf 909419) (lf 12214255651)) (node (lf 127005338427527) (lf 1794255) (lf 7449862207) (lf 109964048269376))) (node (node (lf 11208351879) (lf 864788446912544936) (lf 1540282755446358086) (lf 3490133)) (node (lf 954862087049461892) (lf 103916332548268) (lf 1153045214564942032) (lf 9664225296)) (node (lf 864779649745617040) (lf 125907571875973) (lf 909415) (lf 15302156388)) (node (lf 128104984289447) (lf 15906611405) (lf 3326211) (lf 15033983072))) (node (node (lf 92919001325701) (lf 1387141674136125476) (lf 1810525) (lf 3342691)) (node (lf 14429905031) (lf 106115691307167) (lf 9003074085041039229124) (lf 12886147136)) (node (lf 55528894341157) (lf 98531217785703672605851654) (lf 811091) (lf 125355600674856)) (node (lf 1925295) (lf 16040845519) (lf 3408169) (lf 15772221512)))) (node (node (node (node (lf 1597575) (lf 126459138850916) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 5839167571) (lf 3375425)) (node (lf 6493974569610265067656) (lf 1396149973036711974) (lf 6510338135) (lf 3424627)) (node (lf 1302559) (lf 141300197630113) (lf 136904835915977) (lf 109961766567966)) (node (lf 56628540153895) (lf 128106595131529) (lf 140754200461544) (lf 13087719478))) (node (node (lf 13221601413) (lf 4362477615) (lf 1531270608053633044) (lf 3457353)) (node (lf 5704425477) (lf 35738221977645) (lf 1843297) (lf 3441023)) (node (lf 53330676293663) (lf 46734412161093) (lf 1925347) (lf 1597475)) (node (lf 8486322024707295297670) (lf 1053962173398220994) (lf 210014103650366) (lf 125357211287616))) (node (node (lf 13356032135) (lf 3959857203) (lf 1540282755446358086) (lf 3424599)) (node (lf 10671562887) (lf 4362592311) (lf 1153045214430625952) (lf 117657408552976)) (node (lf 417827) (lf 7822338331541218279556) (lf 909359) (lf 1925283)) (node (lf 792726454291169416) (lf 5436465223) (lf 3514795) (lf 15436636262))) (node (node (lf 110511187435657) (lf 1387141674136010772) (lf 761947) (lf 3457381)) (node (lf 10805780629) (lf 860289795624386718) (lf 9003074083391570215076) (lf 14228324436)) (node (lf 99517413531813) (lf 127008023060679) (lf 2056437) (lf 16644374568)) (node (lf 3288703013) (lf 6510223439) (lf 3244331) (lf 125358553464916)))) (node (node (node (node (lf 1089541) (lf 15435915366) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 5839151123) (lf 3506497)) (node (lf 7674638256168252833928) (lf 4228358203) (lf 6376087639) (lf 3449251)) (node (lf 10805829787) (lf 1153027620231053472) (lf 136904835899561) (lf 125354929586206)) (node (lf 88858040197222780681601030) (lf 1044949476249747592) (lf 17181909224) (lf 123157516910646))) (node (node (lf 7231862348606289805445) (lf 4362477609) (lf 1098999269653364932) (lf 3293515)) (node (lf 117108257235091) (lf 532541) (lf 12986944728738600452128) (lf 10201726992)) (node (lf 88521357598865) (lf 55530236715013) (lf 7315693645) (lf 13423108168)) (node (lf 10920688686960707141640) (lf 6241755205) (lf 17249009856) (lf 16644571200))) (node (node (lf 40133315338245) (lf 12282405043) (lf 12765570287955625000986) (lf 3440987)) (node (lf 14429659271) (lf 4228341791) (lf 15504023779) (lf 15771762704)) (node (lf 1466531) (lf 47834058006599) (lf 131407344681134) (lf 100066832859176)) (node (lf 1044931881915941000) (lf 7449731143) (lf 3490077) (lf 2031683))) (node (node (lf 1155085) (lf 1098981675319574692) (lf 794717) (lf 3408231)) (node (lf 6107160603) (lf 11806208975238779502624) (lf 1612349146651181094) (lf 15436284006)) (node (lf 125906229469349) (lf 7896134315035445444742) (lf 2056419) (lf 13087703092)) (node (lf 11879686309) (lf 53331750363153) (lf 3391797) (lf 16644735060)))) (node (node (node (node (lf 2483200005) (lf 2031851) (lf 2483200005) (lf 2483200005)) (lf 12819226791) (lf 14295916691) (lf 3227973)) (node (lf 1466515) (lf 16845873339) (lf 6375989279) (lf 3416479)) (node (lf 14966841503) (lf 581699) (lf 1049465172316979368) (lf 11274616867)) (node (lf 100616656707719) (lf 1679555) (lf 25502122044) (lf 15772074038))) (node (node (lf 1122439) (lf 106114751783057) (lf 9003002017000365523092) (lf 3375445)) (node (lf 117110136316053) (lf 499757) (lf 141302345490641) (lf 92368640737296)) (node (lf 123708011454623) (lf 117111747322053) (lf 7315693613) (lf 14362632278)) (node (lf 1333091880732491784) (lf 14832771277) (lf 3195139) (lf 14228676692))) (node (node (lf 92919001325703) (lf 1482805) (lf 14832853147) (lf 3440993)) (node (lf 14429905043) (lf 106115691405495) (lf 1603340847750594596) (lf 1335448)) (node (lf 55528357437477) (lf 56629748359175) (lf 202317522370608) (lf 109962437656616)) (node (lf 1532077) (lf 14027448519) (lf 3178789) (lf 123158724870216))) (node (node (lf 112161729937549) (lf 1098981675319459988) (lf 761933) (lf 3375473)) (node (lf 4093861909) (lf 1441187619047604256) (lf 1071984270166999238) (lf 10603487262)) (node (lf 125905692565637) (lf 44535120453701) (lf 1728691) (lf 123157382692916)) (node (lf 12684992677) (lf 123709085573321) (lf 3522869) (lf 14362173526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x208609382cd05f5 0x9fa411c35b088d 0x16b213ac2750aea 0x103c224427f85b6) (w 0x1734350859a904b 0xccc27188278cda 0x1a7c33548298a6a 0x192a416c6811057)) (q (w 0x20c6314882f8d56 0x9fa419c6ab0c01 0x1a7c34e4835892a 0x166c41cc65d106f) (w 0x13c241ec4b51077 0xa1a275c4eb0ae2 0x5b40ec82d90312 0x16f42e185df0bde))) (q (q (w 0x13c600085bb0b82 0x16b22efc5470b55 0x193c41fc5cd0d5e 0x210e2b584489083) (w 0x10e622085730871 0x10b2220c24d0511 0x1aac3544845881e 0x16b4424c69b108f)) (q (w 0x213624e884b8b3e 0x213e06480cf0029 0x103c24e88410891 0x3041a2843c90a3) (w 0x215641b868090a7 0x7b242bc55d0b36 0x13d2170c2e105ce 0x2fc21d42e789a6)))) (q (q (q (w 0x192c355863e90b3 0x1c7409f87b690b7 0x1a7c308485d901a 0x51409c871490bf) (w 0x1aa4355865a90c3 0x15b2432c4b910c7 0x16b2345c5d30d16 0x183c433c5d30d52)) (q (w 0x17e634b85f890d3 0x21ae33d86870ca1 0x1e44436c51b0b2d 0x1902437c7570f42) (w 0x21ce32e88718d3e 0x1d643db85170f5d 0x1bd428a86fc90eb 0x146427348778dda))) (q (q (w 0x21ee0d0850290f3 0x185c331c6650cc5 0xbf443ec4b90c2f 0x220642f85f690ff) (w 0x190a441c663096d 0x17f413548858d2e 0x12ea443c6470b9e 0x222632085cb0cba)) (q (w 0x16b242cc58d10b1 0x1aac307488b859e 0x174c30782fe911b 0x1aac34d488f8d52) (w 0x224e419860e9123 0x10e244ac24103d9 0x18041434897867e 0x1d8405f87549133))))) (q (q (q (q (w 0x1f6c05f87789137 0x227e355867e913b 0x2fc3c948a18cea 0x146c2ca48a38ee2) (w 0x1e2405f87f6914b 0x173e2e785d6914f 0xe6c2f886590c6d 0x96c13c45d783b2)) (q (w 0xf6c2d448a98172 0x7642e485f287b7 0x22ae20d843a8be7 0x9fa43ec87d05fd) (w 0x16ba456c4b710c6 0xef41cb48af8a8e 0x1a7c2fb48b1872a 0x1d4c3ec80148bef))) (q (q (w 0x191c33285fc8fb3 0x221e443842e8bfb 0x22ce33786870c89 0x1aa245ac4e1085e) (w 0x223c2d7488d911a 0x22e62a38856916f 0x22ee136856b0861 0x191a45ec8890865)) (q (w 0x5143b946478cca 0x5143d448bf8efe 0x5143d548c18fda 0x5540e948c38ff2) (w 0x1aac33a48c582a6 0x762464c669118f 0x227c35445f18be2 0x16bc44fc5630d53)))) (q (q (q (w 0x233635485aa9197 0x151c2e9867509e9 0x5bc0eb48cf89a6 0x223c2ef416f8482) (w 0x12c11e81d491a3 0x27c12c80ed03da 0x52469c16f118a 0x334386c7010e1a)) (q (w 0x1c4a46ac0d301ae 0x235439f87c3109e 0x235e23b810c91ab 0x1efc39d884f0e21) (w 0x236644982fa909f 0x1a822fcc5f90d41 0x17e42cf48db8d2e 0xbea46fc26f11bb))) (q (q (w 0x11dc2cf48e1859e 0x1734350859e91c7 0x239e09984b691cb 0xb3441088930509) (w 0x2086419869a850b 0xa1a474c48b1115 0x14d43f748eb859e 0x23b62cf859d08e2)) (q (w 0x93416788d9050d 0x1a7246cc1350562 0x23be17d885f90be 0x23c62f486970c25) (w 0x99a479c34309d9 0x23d615e847711ba 0x192c47bc48f088d 0x13f42ca48f98ba6)))))) (q (q (q (q (q (w 0x6e247ec58511f7 0x20fc30248ff82b6 0x119c21b483f850e 0x240e34b864e9203) (w 0x241e22389058d5e 0x197c484c6970c59 0x1abc34b86048cbf 0x173431683888c0b)) (q (w 0x242e34a85c08713 0x150a486c0010bde 0x243e27384ed0406 0x150c0fe820303ad) (w 0x17a634b85e89223 0x244e2b281b90d06 0xe6c000890b0c69 0x20ee41d84b29217))) (q (q (w 0x1a742cf491588ea 0x20e42cf49178b96 0x246e1a6890e9233 0x9ea48ec24d04cd) (w 0x23e431f491f84ae 0x190434f862a91f3 0x22662e988989243 0xa1a491c569050d)) (q (w 0x58c2704925849a 0x24a643185ac924f 0x13722e3c5c90b8d 0x19ac21585c98ace) (w 0x18ac320c5cb0c82 0x19ae19983830a6a 0xd542ca85830dea 0x13f41fa86ef08e2)))) (q (q (q (w 0xadc17c492b91fa 0x24be33184b2925b 0x20d424a89318d66 0x24d6417869a9267) (w 0x12cc2cd85590b51 0x173432d869b0d5e 0x111c325864f0ba6 0x174e207848f08e2)) (q (w 0x1824327c6650ca5 0x194e0b181b88c13 0x1bc249bc2cf1249 0x24ac376836f0ba6) (w 0x23f61aa88fd0dde 0x24ae23980b10859 0x20fa49cc5870b21 0x138a49dc49505b6))) (q (q (w 0xccc3d3493d82c6 0x160c2c7493f8f5e 0x250e29a87989283 0x167a4a2c40f088d) (w 0x246425a48ef91de 0x252642f859c928f 0xa2a4a5c2b30602 0x14ec2ce46098c12)) (q (w 0x253e23b84b4929b 0x1672318c6650c61 0x14d44a549518ab6 0xaf42ce4953846e) (w 0xc4e163831292ab 0x10aa4abc36f0f21 0x221435049598666 0xcb42cd843312b7))))) (q (q (q (q (w 0x257627484ed0a66 0x17062e185c10001 0x10b22e1c2bd0b3d 0x1a842b585cd0c86) (w 0x173646e859f04d2 0x1f824afc58309cd 0x125438949618a6a 0xccc3c04963891e)) (q (w 0xccc3c849658ef2 0xee42cd49678f32 0x25ae12b827692d3 0x17b24b6c2570f0d) (w 0x174430545ed8ba2 0x25c60ce81ec92df 0x17fa4b9c5350f01 0xcd43f045d18ba2))) (q (q (w 0x24340ec49758676 0x172c3158382921b 0x25942cd869d07ea 0x25de238877912e6) (w 0x12ea4bcc17d12d5 0x2374134497b8cbe 0x25fe1fa838292fb 0x10b20ecc5ef03b1)) (q (w 0x15ac2f7c59b12b6 0x18d631a839a9303 0x19aa4c1c2c103d9 0x217c2d2466b87ea) (w 0x1a163438684930b 0xccc1c149878cc2 0x22f623988bc9313 0x179a4c5c82b0c55)))) (q (q (q (w 0xc413c498d9056 0x26460ff8278931f 0x1b2a317c6870c5d 0x25a4c9c3f507f6) (w 0x16ec00049958812 0x1a1c2f545bb8b7a 0x17ae20788f68b7b 0x1842304c6090895)) (q (w 0x26664708997922e 0x1c424cdc24d0515 0x119c21d499d892a 0xfd43bc499f814a) (w 0x112c2b5828a9343 0x26961a684ec9347 0x268a4d3c2db1099 0x10fa4d1c6010c96))) (q (q (w 0x1a742cd443f890e 0x26a629a85cb8b96 0x6ea4d5c4770b35 0xd3421c49ad82c6) (w 0x26c624a85ac935f 0x26624d9c48f0ec5 0x1a942cf49b5856e 0x26e632685ea936f)) (q (w 0x16524ddc0650121 0x1aac2f249bd8b0a 0xb4c43f46018c02 0x26fe16d885090ff) (w 0x103c23988891255 0xaf4058897c9113 0x2706126847112fb 0x61c34d86ab1345))))))) (q (q (q (q (q (q (w 0xaf447649a386aa 0x16143f585831346 0x93449d48ed9382 0x268c06987109347) (w 0x24ea4e0c585030e 0x1c3a4e1c24d030e 0x11c44e187170cd6 0x270406983550b06)) (q (w 0x19ae47e88ed06de 0x12cc3ca83f512ad 0x1a7c326865d0bd6 0x12544a1859b0d3a) (w 0x26e22f5c47106aa 0x34c34e87950d3e 0x160c1aa89430b36 0x1c1c2c2879308e2))) (q (q (w 0x23f433587930bd6 0x12d22f5c5850b06 0x4a44a3466b8252 0x1a7624a8477057a) (w 0x9b2476c5350b35 0x2c429a88dd1302 0x58c2388717057a 0x1a7438887030e2e)) (q (w 0x16142f581a101a2 0x17ae47d88fd0b06 0x23ee29d82bb0b39 0x3c247ec903088d) (w 0x8ec17e494380e6 0x26e62c385949303 0x4bc494c9290969 0x2706382849505a6)))) (q (q (q (w 0xd542ca858312ed 0x26f43bd49779372 0xdbc4dc89771387 0x1dea4bbc5eb09fa) (w 0x17ac1aa877d0ba6 0x17ae27e89bd12ee 0xb124bbc2c31305 0x79416241ff83fe)) (q (w 0x284212498383b6 0x13f44dc85ea884b 0x17ae099894689fb 0x14d44e2c4771075) (w 0x272624783f5138f 0x272e2d486a90abd 0x224e17f88930519 0x10f24e6c95b0855))) (q (q (w 0x11f44be49cf8836 0x2746355866892fb 0x274e24e82d30b59 0x275615e847d0b99) (w 0x9ac4ebc56909bd 0x1a5c2ff866d13b3 0x17fe35386a10c36 0x138c2b4842904d5)) (q (w 0x17d4334859b09be 0x276e29a81630d36 0x21144eec95b0b3d 0x278605889df88fa) (w 0x88404549e3857a 0x2336466855e8117 0x16024f2c4530ef9 0xeb429787d5084a))))) (q (q (q (q (w 0x8fc4bb44258a62 0x21124f3c317062a 0x277421649e988fa 0x16a24f5c47d13bb) (w 0x11f421649ed8a8e 0x3d407b85d693df 0x3de44f85a881eb 0x164a44fc6970d5d)) (q (w 0x27ce2d989f18b0a 0x27d628484d70a05 0x164a490c9210715 0x27e62c389f78b66) (w 0x167446dc8db0cd9 0x25aa4fec4e313f7 0x114a4c7c257131e 0x10b24ffc4210942))) (q (q (w 0x10ba500c82510b6 0x151c27d4a03927e 0x281e28a8396940b 0x13dc2ce88910ce9) (w 0x112a448c4d30a6a 0x9da504c4fb10d6 0x282e0ef8259030a 0x1f62506c15b04e9)) (q (w 0x9e44b580990062 0xf942ab4a0f84ae 0x284e4c583869423 0xe1a50ac47d0b3d) (w 0x143c2ca48319062 0x1a0e34b8682942f 0x175a50cc6790abe 0x14ec16a82d9092e)))) (q (q (q (w 0x16ac2d483d1076a 0x19fc35785630abe 0x19d433c86ab0d2e 0xed62a3818f09f6) (w 0x13da33ac67f0ac5 0x224250cc5351432 0x216c2254a1b8a8e 0x2116207835b108a)) (q (w 0x216e26985471431 0x2ec078802704f5 0x287624e827e9433 0x19e434b86af0b61) (w 0x287e416855e8b63 0x22ea510c54709e9 0x22ee05882bd08fa 0xa3a511c5470abd))) (q (q (w 0x13dc30d85690c16 0x127450e85b10d6a 0x256c2d1460b85b6 0x1a5c3364a258862) (w 0x168c46d84de8cdb 0x1372513c53f02be 0x227c33c4a299166 0x28ae24584cc913f)) (q (w 0x19ea516c651088d 0x11f4422467b8d0e 0x289e15f8a26945f 0x55410b80d50359) (w 0x14d42ce4a31852a 0x28d61aa85069467 0x27f251bc2c90b59 0x168a4fec3330a6a)))))) (q (q (q (q (q (w 0x28ee2718a3991b6 0x28f632285fb1175 0x19ba51fc5fd0861 0x160c2ca466f8d0e) (w 0x7fa520c5090d0f 0x7fe13d8279053a 0xe2c2b286830c59 0xc5a316c05907f2)) (q (w 0x25dc1708683842e 0x90c1704a438586 0x8a2522c3150632 0x290c170823f010e) (w 0x21e52282c312ee 0x7b2114c1a50529 0xcb41c94a4385be 0x940138274948f))) (q (q (w 0x292e0528a0c9493 0x13da526c5470fe1 0x27443254a4f8a8e 0xd6c199844b09c2) (w 0x2944f7464b89a6 0x10e021850293a3 0x1592528c0bf0879 0x166a529c59b10aa)) (q (w 0x9da52ac42b12b6 0xe2a52bc5710afa 0x15f413d4a5987f2 0x106c5284a5b8ae2) (w 0x171c0004a5d8b1a 0x43403c80f48b8f 0x269a03cc1250216 0x297e3fb80f588fa)))) (q (q (q (w 0xe2a530c3f914a5 0xb2418a4a6380b2 0x182a533c2a514cb 0xd6c27d460b8a8e) (w 0x29ae4df871c94d3 0x2132042c0850129 0x60413d4a6d85a6 0x88c14a4a6f8b16)) (q (w 0x29ce26984f694e3 0x9ea53ac373072d 0xc07649919322 0xa945064a77800a) (w 0xadc23e8a6c941b 0x29ee29a894894f3 0x186253ec4c301e1 0x1ad417e86198c36))) (q (q (w 0x2a0616982fc94ff 0x13e2541c3f90ac9 0x1122542c35b09a6 0x2a1e24e89d3120a) (w 0x190c15b847d11c9 0x8e435b464393a2 0x151c1ad8a0891cb 0x10f41a1818493a3)) (q (w 0xb8418b4a8984f6 0x12c14a4a8b827e 0x151c2d884fa951b 0x1a5c33c45b186b6) (w 0x2a3e09382fc8cf3 0x27ba548c3f90d6d 0x7941634a938162 0x103c5004a9583b6))))) (q (q (q (q (w 0x2a5e014843c9403 0x23f6357849d11f9 0x2a6629a898505f9 0x2a6e1698a7f13a5) (w 0x223a2eec61b0bb9 0x3b2447c9d305a6 0x16b254ec25704b6 0x8040c24a9f893a)) (q (w 0x11c045402d805a 0xb60a9802c808f 0x1662045c15704b9 0x14b42aa42018a62) (w 0xdee193837a84bb 0xdda1bcc32706f1 0xc941a94377864e 0xd3e192834e86a7))) (q (q (w 0x6aa1a8c32506a1 0x5540d741ab82aa 0x6b60aa81ac835f 0x150a2aac52d0aad) (w 0x14ac2a045438a56 0x6160a981848a83 0x25aa0c1c1530305 0x161c48f45578b0e)) (q (w 0x247e2968a108b33 0xd920cbc14d032d 0xc7c1b34365863e 0x5ae0a5816a86cf) (w 0x135219ec31d0679 0x52c0b644d58a52 0x23ce2c488f282db 0x29424d2c5891349)))) (q (q (q (w 0x14ac4884a118b1a 0x275605889d49223 0x2912505c1e91415 0x126c1ed4a45827a) (w 0x246e2c4891a87b7 0x21a316c2390c59 0x52c2784087827a 0x17162e2800089e3)) (q (w 0xa6a000c5bf0001 0x18dc1cd429b8c1a 0xe6e31c839a8b7f 0x115a1eec63b07b9) (w 0x199c26a44578cae 0x1836346856c89ab 0x15b231bc68f0ad9 0x1a442b646398d26))) (q (q (w 0xf7635583dc8adb 0x183214dc69f0535 0x1a5c31b460d8d3e 0x176e33285da8c6f) (w 0x22ecc61b0bb1 0x1a542f040018d32 0x178e34a85e28bc3 0x188a30dc6950c3d)) (q (w 0x1964310461f8d2a 0x188e32c86248c43 0x16fa2e2c6590b89 0x1f5400a45bf8cb2) (w 0xe961d280148c4b 0x52194c3290029 0x1cbc00a4325864a 0x195e3e980148c77)))))))) (q (q (q (q (q (q (q (w 0x5218dc31b0029 0xcac00a4327864e 0xe7e1cf80148657 0x521d5c3ab0029) (w 0x1f2c00a46598eba 0x199e3dd80148ccb 0x52346c7bf0029 0x1f0c00a468f8f4a)) (q (w 0x1a4e3c780148d23 0x5234ac7cf0029 0x1f1c00a46978dd6 0x1a7e3bb80148d33) (w 0xeba00ac6c90029 0x1ccc1d740138026 0x2600483ae8d57 0x1aaa007c00f075d))) (q (q (w 0x1d3c31243af8e9e 0x5260a4863a8c4b 0xc6a31dc74d0cad 0x564195431b8e62) (w 0x195e2c3898e8657 0x196226ac15109a9 0x1d1c33246598e42 0x199e39b86668ccb)) (q (w 0x1a3a346c73b0d19 0x1cfc348468f8e5a 0x1a4e39486928d23 0x1a5a34ac74b0d29) (w 0x1d0c34c46978dbe 0x1a7e392869e8d33 0x234a00ac6bd0029 0x58c4ec46ab84ae)))) (q (q (q (w 0x354065868e8d7b 0x1bae29984ee8d93 0x1ca6128824f1219 0x1cbe137826902c2) (w 0x9ec4c880270309 0x3c00987d88e67 0xc023aec81f0012 0x1dde158847d132e)) (q (w 0x1e3e06a80cb0fb1 0x174433689d704cd 0x14d42ce86a70d42 0x25bc14447a582c6) (w 0x28743dfc6b50f77 0xa523e1c24d05b6 0x40c2cd47c783fe 0x177441b81131466))) (q (q (w 0xb6c50e86b50d5a 0x9ea3e5c535093a 0x19623e7c17704b6 0x2a0a3e9c0b7017a) (w 0x1e0a3eac23b0a6a 0x1702469c77906b6 0x1124226841706ba 0x263e2a38782882f)) (q (w 0x95c4ebc17504f5 0x216420f832493b3 0xb343c84a518872 0x32c32c4a838e1e) (w 0x32c34f4aa181aa 0x6842804aa381aa 0x8fc1218a42954b 0x9da521c319062a))))) (q (q (q (q (w 0x282c12c8aa78062 0x187630e833c9417 0x242e20984111215 0x24324bdc97b0715) (w 0x9e2486c18b0322 0x7b2505c2591416 0x13da11fc243047e 0x2aa62698547031e)) (q (w 0x29ca29bc5370ab9 0x8dc1804aab831e 0x1494293855e955b 0x5340a581b8955f) (w 0x2ace12a82889563 0x20255ac1f70309 0x63c27c42438486 0xb6c24a85ae956f))) (q (q (w 0x2ae616787a28b5f 0x10ea55dc36d0725 0x134c5104abd8182 0x3c009868e957f) (w 0x6341454ac18012 0x2b1617283109587 0x52c0a884df0e89 0x2b260728708958f)) (q (w 0x1f24565c53509b9 0x1fba566c31d0646 0x11c42e54acf9466 0x16344294ad18a6a) (w 0x83c10885aa90a7 0xc8418e842a95a7 0x2b5e12b827895ab 0xa1a56cc56909f1)))) (q (q (q (w 0x14942cd420f841e 0x8441068a7295b7 0x8461d8833c841b 0x16a256ec4d309b9) (w 0xdbc27f4adf8a4e 0x2b8e15282fa95c3 0x7c629f81f10b39 0x6ea572c0350649)) (q (w 0x3c332401f803e 0x2b92573c0090026 0x1ed45604ae582a6 0x10f41e184869583) (w 0x2bae009832695d3 0x4c004800f0d21 0x197c1c54aed9002 0x2bbe152859e8cbf))) (q (q (w 0x2a22578c2b7128d 0x163412d80b91322 0x186417d4a8990a6 0x2bd643482fa95e7) (w 0x6ea57bc8471115 0x134c0c784e1131a 0x2bee46d84dc95f3 0x2bf629e83b10b36)) (q (w 0x134c55583d709f1 0xb642f84aff831e 0x282e14f8a0a9603 0xf0c1a84b038402) (w 0x2e4582c43b087a 0xe9c2434b07800a 0x25ac32b81849613 0xadc4774b0b8b0e)))))) (q (q (q (q (q (w 0x25264a482fa961b 0x2c3e249848d0b7d 0x2c46249848d0c69 0xbda44cc8990bc9) (w 0x89c4bb42f791e2 0x4f4522808713ce 0x55c0a98276810f 0x197e32f84b2827b)) (q (w 0x190623885350c81 0x1fd438880870d99 0xdc457548f18e76 0x20cc1444a4586d2) (w 0xd4c1ca4aeb8c1e 0x88c0d54b139162 0x102a58ac50309fe 0xe42458c3971162))) (q (q (w 0xe4258bc3970052 0x2e421e439186a6 0x12d4439842c9633 0x2a9e55382789637) (w 0x224a58ec03f0725 0x6cc2af4893859a 0x2c7e34284df14e6 0x16a2590c2a5128d)) (q (w 0x151c591c4b510c6 0x2c9e1758228964b 0x20a2594c3e30aa9 0x14f426e4b2b88e2) (w 0x2b543de43318662 0xd9601e8364965b 0xf4e1e983cf09e9 0xc7c18e83830f71)))) (q (q (q (w 0x2cc60cc8294965f 0x3f2599c2b30b39 0xa8410040fd813a 0x12241d084848543) (w 0x2540118080890b 0xffc26640238126 0x183435644898952 0x272e2a389ca966b)) (q (w 0x20dc5194b378a6a 0xac1e480809673 0x206048809503f6 0x23320fdc5850879) (w 0x2ec07848cd8a6a 0x17242184b3b80d2 0x2cf635088850cda 0x159c51245a58b4a))) (q (q (w 0x2cfe51c84dc944b 0x2842021c0410085 0x20bc2244b418052 0x12da5a2c65b1687) (w 0xacc5194b479072 0x2cfe29a8b3e9693 0x2d1425a4b4b8566 0x2d36052826c896b)) (q (w 0x212a5a7c9170d59 0x2d4e23b8b51857a 0x2a825aac06501e1 0x8ec5404aa180ca) (w 0x2d5e03083289503 0x19625acc5150d0d 0x3c406480cf00ca 0x15241ac84f496b7))))) (q (q (q (q (w 0xb4c24a88ae96bb 0x12ea5afc65b108e 0x12ea4c3c563130e 0x13940c24b5f96be) (w 0xfc0784b61806a 0x9d25b2c30d16c7 0xa401a80f1061a 0x2da61aa84fe96cf)) (q (w 0x9ec5b5c9910309 0x2dbe2c6827896db 0x1402444c1351111 0x257a27ec4ff09fa) (w 0x29c24afc50909ae 0x95c5464a71844e 0x2dc602581ac951b 0x2dce28484d709f9))) (q (q (w 0xf725bac5090b21 0x211c2a6835707b6 0xf762698aca87b7 0x27b4354c6a90ab9) (w 0x106c21b4acb8a8e 0x2de61a1843696ef 0x2d42081c1030225 0x227c2d54b5188fa)) (q (w 0x28a6514842e96f7 0x16c24e8c40f13a1 0x10ca2d8c2d3093a 0x134c26f4b7d8666) (w 0x2e06126826896ff 0x1e925c1c2cf0511 0x16cc2654b858566 0x10dc019843a970f)))) (q (q (q (w 0x13e25c5c5851713 0x2c325c6c6070cf6 0x5145c34b0d859a 0x2c360938b0c971f) (w 0x1e8c3858b9188fa 0x2e2c3de8461171e 0x10aa5c9c46308be 0xb6c0894b9590e2)) (q (w 0x20d424a86b50bba 0x1c2c5c987c50252 0x27418d86e901a6 0x2b52079c0f30f1a) (w 0x96c5724ad588e2 0x2ae2572c27504f2 0x21042274ab9970e 0x26c18d4b87893a))) (q (q (w 0xc7418f897e9727 0x23e456a497f8c5e 0x10ec5c58b9291f3 0x118e22f84630b0a) (w 0x1a6c17c89510b55 0x183434586110d5a 0xc8c190824d0566 0x15145b94951859e)) (q (w 0x23f647e89d2972f 0x167a5ccc321063e 0xc8423e82b7139a 0x118c3de49cd863a) (w 0x21c456a49cd939a 0x23e43e24b9b8c9a 0x118c3de86e9171e 0x3cc3e089cd0f46))))))) (q (q (q (q (q (q (w 0x117c2308321063e 0x118e2fe826881e7 0xc6a47cc0bd1725 0x4a425a49cd8176) (w 0x4d44704b938922 0x3ce07987d691c3 0x2e76190831f0895 0x48c15b847d11dd)) (q (w 0x2e7e0bb827491df 0x3ea5d0c2b705f5 0xc7c5c34ba38276 0x2745d14b878642) (w 0x4c004831a9747 0x28fe51f8268974b 0x1f3a5d3c0b104d1 0xfdc4bd47cf8b16))) (q (q (w 0xc8c18e892692f7 0x2ea61018182924f 0xc7419080b1085d 0xc8c18f8ab69757) (w 0x273604d89cc975b 0xe425d7c3430879 0x143c3e64391962e 0x44e2ed81129763)) (q (w 0x9ac2edc5d10ce5 0xc840588a3e9767 0xf0c21e4a3f863a 0x2ba421d43c38876) (w 0x45e08b80f095d3 0x1ee4363813312f5 0x45c028806900ca 0x28c19480fb063a)))) (q (q (q (w 0x11dc37488f915d2 0x28e2c287c50e62 0x1d6a398c6a70b3d 0x28a47cc7cd175a) (w 0x1a2a051c7d701e6 0x2bac17d497b849a 0x161c1528aa6976b 0xc6c04d8278976f)) (q (w 0xa943ba8587176e 0x1a2c2cf824b049a 0x1a9431f83230642 0x1f1456a84710c8e) (w 0x161c13c409b8f7a 0x1f5c04d878c976f 0x27407d409b8146 0x20c43dc40a38236))) (q (q (w 0xc6c3e08b3b173a 0x45c04e80d300a2 0x273418e831f0276 0xc6c1518a18822f) (w 0x45c5d1809d01fa 0x3f64a887750b0e 0x2cb43ba897b0c7d 0x27c42c984670b0e)) (q (w 0x3f43d185b3171e 0x28e19183210146 0x222a07ec5b30b2d 0xc8c190848b166a) (w 0x227c27a4117849a 0xc7c2a385df0237 0x290456642a38646 0x19a2418c2a30f9a))))) (q (q (q (q (w 0x160c566877512f6 0x25ee19183210b0e 0xc7c2a3811b13d9 0x28c3c6411b8646) (w 0x26e04d87d701e6 0x48c1f484670991 0x1a8c17f85650b36 0x20ac33786190d02)) (q (w 0x1f2429a8acd0ce6 0x26e04d86e88147 0xc8c190824d0ad9 0x15b6241843881e7) (w 0x1d6c56688c91759 0x249c0b18bb2939b 0x2cb60268452924f 0x1ba24e6c51b1399))) (q (q (w 0x2cb259ac09b01ae 0x191c0794ba38836 0x2ece4a887a281e7 0x15725dcc2cf0545) (w 0x28b2416c4dd105a 0x25fe28787b912fe 0x2512516c321063e 0xc7c2c287bd1736)) (q (w 0x25162478a2d0b2a 0x8dc42388e90145 0x1444418875b0cd2 0x1dd42c385951482) (w 0x16cc3d182cf12a2 0x164a474c9450f8a 0x1e34474894592f6 0x2b32474cb350f82)))) (q (q (q (w 0xc7418f83831316 0x16cc5dc87a292a3 0xc8c18f8a2092f7 0x3ec06786e89443) (w 0x46a07dc00b08be 0x1ba409d84cb0916 0x11841f084ac88bf 0x1e8a230c4cb099e)) (q (w 0x1ba438581451732 0x25ec07d845f08c2 0x3ee3e087cd0f8a 0x3ea08dc49d0235) (w 0x1e3404d8b3511d2 0x3ee28a89cc8137 0x27b222fc48f1115 0x23dc4828461891e))) (q (q (w 0x26c47bc321063e 0x2cd43e088e90f9a 0x23a602f81d48137 0x9a24e6c589175d) (w 0xb6c1444a2d857a 0x2e6e1268a2c966b 0x2e7606b8b9d0f81 0x10e204dc09b0fad)) (q (w 0x2ee605f8baf8686 0xc5a5d2c00f1749 0x2e925ddc1d1043e 0x107c4e64ba58fa2) (w 0x2efe0a180f0977b 0x2f0625084a51749 0x2f0e25484a31749 0xe5a51fc2bd147d)))))) (q (q (q (q (q (w 0x20ac4184bc580e6 0xadc17e86111063 0x1e8c36382cf0476 0x13245c781230286) (w 0x1a843368acc85fb 0x1f3415b8a410b3e 0x164c2d9897b0f46 0x132617e84670b0e)) (q (w 0x1dd45e3c24d147d 0x119c24187bd0992 0x161c2c942fd85fa 0x1ef45e387750993) (w 0xbf42338483097a 0x222c41886ac978f 0x16cc3d182cf0916 0x2eca418c2fd0992))) (q (q (w 0x45c3d14bb38b66 0x1dd45d984cf028a 0x45e17e8bc71062 0xbf628782a30f99) (w 0x1ba2418c2b51299 0x45e3eb878d022e 0x2afa4a6c5930fad 0x2f1e3e488c7063e)) (q (w 0x14443ad80b1124d 0x1f241268bc70f9a 0x16142c187750f7a 0x1f5c3c6894d0b0e) (w 0x25361268b82924f 0x165a51fc467147d 0x2b32493c7d7124e 0x19a43eb85930b06)))) (q (q (q (w 0x2f0c3854927924e 0x2e0e5e087c11732 0x28a5ccc2070a85 0x1424288875b046e) (w 0xa8c5e1c7cd1372 0x1e8c3ba82cf1706 0x45c49385b31766 0x2e7208bc7d70f1a)) (q (w 0x18a45974b83905e 0x2e0e08b83e91706 0x2e2421d80b70635 0x164a18dc481083a) (w 0x2f0c3ba4b9d8982 0x23bc2658bb312f6 0x2e3c3d1878d059e 0xc6c3de8b9d0fae))) (q (q (w 0x45c3eb86e91706 0x1dd417e89b88637 0xbf62628bb31572 0xbf207dc0fb1761) (w 0xc6c07d858f0982 0xbf608b87d70f1a 0x2eb40c385070f99 0x18a42f688c7037a)) (q (w 0x8e402c83850c66 0xf8c1ef87b90d8e 0xbf45d283ff0802 0xfa43c6831d063e) (w 0x27d456642fd822e 0x6f45d681870f9a 0x18a42f6882b118e 0x1641c286330c56))))) (q (q (q (q (w 0xf7c3dc86c70472 0xc7c5d283ff0802 0x119218dc3e9063a 0xbf42bb857b173a) (w 0x1f5c08b831b0136 0x93451f42fd8f1a 0x161423287750f7a 0xbf42b785730b0e)) (q (w 0x1f5c04d878d0636 0xb6c5c342fd822e 0x1f045d284a30e16 0x1e3417e8bc107c2) (w 0x12fc4a242fd822e 0x14d423388b88637 0x15cc3e687c908ca 0x164c28885170ade))) (q (q (w 0xc6c1f4809b0b2e 0x1d6c3c687d7022e 0x14442ca409b85fa 0xa8c2c387cd070b) (w 0x13145d98ab90eea 0xc6c04d82a38982 0x1d6c08b87d70f1a 0x160c4a8409b85fa)) (q (w 0xf8415189448637 0x1f5c3c6809b174a 0x26e17e875b022e 0x25ec3e6895f0145) (w 0x12fc3d18ab90476 0x1b1c49385b3098a 0xefc1de83c1080a 0x1f5c3c681170136)))) (q (q (q (w 0x28e11b85628137 0x23e208bc2b304cd 0x231c56685170a12 0x2cbc31586291056) (w 0xa8c18d85948547 0x1dd2151c78d0f72 0x1ef42c38ad501e6 0x1f143c689bd0b2a)) (q (w 0xa8c079c0fb0136 0x3cc3dc40fb8f1a 0x26c3e280fb07ea 0x12c281409b8f1a) (w 0x3ce287836f162a 0x114a07dc02901e1 0xe9c22c82a386f2 0x1f5a17ec3c3090e))) (q (q (w 0x2fc455409b8136 0xef61a18b768637 0x15ec2768ba909cd 0x2dc5de44bf8ae6) (w 0x34408d870a8aef 0x3643e0411b8136 0x26c52087cd0236 0x22cc56a411b8fae)) (q (w 0x25fc3e64629959a 0x1ef44de848f11ee 0x46c190831f0c52 0x116425546298fae) (w 0x1f0406c809a88b3 0xadc51946298c52 0x1e8c566866f0d46 0x46c3e485930b66))))))))) (q (q (q (q (q (q (q (q (w 0x2eaa314c6290f8a 0x46c56686710c8e 0x16143de85870eea 0x9ea08dc7d70c52) (w 0x12aa314c0bf0b1a 0x162c13d46338742 0x2d413d46c784ae 0x1b1a3adc58b02ee)) (q (w 0x46c374478d82ee 0x2d405d868c8237 0x5dc12c82768dd3 0x1f2611e88948f47) (w 0x1f361dd84550735 0x225616a82d90bad 0x60a459c4711079 0x11c459148ef806a))) (q (q (w 0x2ac05985c691ef 0x249e238891691f3 0x2400780130d2d 0x100c00749458df6) (w 0x1ca4134495187fe 0xef62c483bc8e53 0x167a471c2bd11c5 0x2b0c0b6497b8576)) (q (w 0x17c40ec85c50bc2 0x23ac3008ab082db 0x25fe0a7814d046e 0x45e0a5814f022d) (w 0x36437f893b0e4d 0x28fe0a7814d01a6 0x1c7c2de8239036d 0x19403386070d76)))) (q (q (q (w 0x1c9c0a480510516 0x34406480cf01e2 0x52c0a7814d0272 0x5241868a18836f) (w 0x3540658ad704ae 0x6dc37f893b0e4e 0x53c47a8723029a 0x23d439185870296)) (q (w 0x52c0a785b30e82 0x1aec036871e836f 0xbe255cc23b046e 0x23ac16788330c1e) (w 0x1cd2566c14f029a 0x2d6439e86ff0b62 0x16c60a680d901a2 0xb3c4b786b50bbd))) (q (q (w 0x1d242d8872711d6 0x16c60a7814d1482 0x1c8c56ac5111371 0x2b344bf82b30e3e) (w 0x25fe0a6885b0e92 0x223c09580650d75 0x32c39e86ff0292 0x25fc39380d901a2)) (q (w 0x16c601f85b10e8a 0x25fe39e80d90e4d 0x6dc3958ab90b61 0x6dc22f872a8b63) (w 0x534145896f0d6a 0x4ec0784ab9829e 0x1c9c39e8ab90e82 0x2ae62d880d101a6))))) (q (q (q (q (w 0x20cc30782b105f5 0x48c0a682cd051a 0x17d442389d2959b 0x1c9c06c873d022e) (w 0x1bfc2d880f1159a 0x2b360db872b1572 0x95c30c8ae3176d 0x24ec4e987270d6a)) (q (w 0x53451f873d05a6 0x1bfc0db872b029e 0x48c56687231572 0xa14447897e947f) (w 0x50c35d82b70476 0x5340918a3f0e82 0x1bfc0db872b029e 0x2942d880f11572))) (q (q (w 0x16c6207864a850b 0x29ba325c47715e1 0x151c3a4497f8176 0x2ae61718b30947f) (w 0x2b1c33786a31355 0xd6c27c4acd8a6a 0x137a571c151029a 0x14243a28af18a6a)) (q (w 0x1bfa597cae30e92 0x1ac44e98b7781a2 0x5342a384f70cf6 0x26345634b8382a2) (w 0x1d1411b85351562 0x263628885090e3e 0x1d245c180d90e79 0x26e44fc872b131a)))) (q (q (q (w 0x12545bb4b838dba 0x13dc33d86b113da 0x1b740a8814d0a8e 0x2dde3a48b830e82) (w 0x1424566cacd0e89 0x2e0c3a08b771372 0x14d44138ac696ef 0x2e0e23888278e8a)) (q (w 0x28425c3ca4f0e91 0x275a5cec62909ca 0x2ac24ebc58d0182 0x103c3064ba58472) (w 0x2eae09489289753 0x16725bbcb770ea1 0x8dc5584bad856e 0x53c0a688ea9563))) (q (q (w 0x5440a68a4e9763 0x2ece2bf827a949f 0xc525deca4f0e91 0x2ac438f4bc18272) (w 0x2b8626b8ae09787 0xb3c5e3c6050b55 0x1c9c0a7814d11d6 0xf141a74bc996ee)) (q (w 0x161c2dc85929797 0x16544c68a3e979b 0x1bfa51fc5871792 0x11c449986dd01a6) (w 0x1bfe1fa8b770e4e 0x2e8c5e4c48b13d9 0x96c33d81490d62 0x28445ce84f716ce)))))) (q (q (q (q (q (w 0x1d2436e8547017e 0x106c23b88270a12 0x5440a686ff0e72 0x1cac2c385930b2a) (w 0x14545664149947e 0x161c2ca81490e6a 0x5244fb87408293 0x5262c38a3f0e56)) (q (w 0x1a2c20789f10e71 0x137a37fc151029e 0x52c29a86ff0cd2 0x25bc14546ff82a2) (w 0x2b8c51fc67d104f 0x142428a87490e6a 0x1cf407e814f029a 0x2b8e5bb87270292))) (q (q (w 0x1cf457186ff0e89 0x1c9a37fc5b30292 0x1bfc3958b771762 0x26e44c68bbc95c7) (w 0x1cac57186070cf6 0x53c5d446ff8dfe 0x231c527498d82a2 0x1d1429a84df0cd2)) (q (w 0x52c28785150e92 0x19ec5974a4f82a2 0x52c30186071056 0x5341454ae382a2) (w 0x2b8c5bb8727029e 0x293c39a81490e7a 0x293e05f80f08e4f 0x2b3637f8acd0e81)))) (q (q (q (w 0x1ab44c689bd0e71 0x1c9e39381490e7a 0x1c9c4c6c48f0b51 0x52439e86ff0e82) (w 0x2b32393c5470293 0x1514393874916e6 0x52637f87410292 0x1d4237fc4770975)) (q (w 0x107c54441498292 0x1d1429a8ac68e4f 0x162c16087a28e7b 0x29415e826c8e93) (w 0x524391814b029e 0xf961f283768f47 0x145c39e4a898a02 0x52408b8722958f))) (q (q (w 0x28ca571c5f7159b 0x2dde3458b2f8d36 0x1b725cec48f0965 0x52c0a7826b050a) (w 0x133a142c1490e46 0x14245c34ba987c2 0x19bc5638bc2970f 0x2b8c2f38acd0bf6)) (q (w 0x19bc5c3873c95c7 0x5342fa85fb118e 0x1e8c0db415182a2 0x2b8c395859302a2) (w 0x6de4de86dd0b0a 0x1e8e2fd85bd1561 0x16542c18b490e89 0x174435381490e46))))) (q (q (q (q (w 0x19bc3d1871f158e 0x1a1c3a247a38bf6 0x1d04238859b0a6a 0x1a9c0db87390b66) (w 0x1e8e3d1872b0ba2 0x17ec33785830e79 0x17ec3d1858e8bf7 0xa16142815182a2)) (q (w 0x22ea2fdc1511599 0x52c28d87350666 0x6dc39c81490e46 0x19c4323874502a2) (w 0xa142c985830e7a 0x1aec0a083188e6b 0x6e45d282a50456 0x17b439a871f04ce))) (q (q (w 0x164c2c1873d0ce6 0x1c8c0a5814f029a 0x1cac14281510292 0x2e0a0a5c6dd0bf6) (w 0x3f42ca87410b06 0x52e0a581b70e72 0x5440a581170e55 0x3c208bc1490e46)) (q (w 0x45c3a8414980ce 0x52e01a834e822f 0x13520a6c89f13d9 0x1614455414f8646) (w 0x6de05f86e882a3 0x2de2142c58d0635 0x161c553431b8b12 0x13562c68abc8647)))) (q (q (q (w 0x2c1a2fdc5250f99 0x4439346bb8b1a 0x1ba605f8a508dbb 0x2d9a38fc3b315f9) (w 0x8f45dd47238066 0x1c9e1ce8b08847b 0x1d6a1edc49b07b5 0x107c35d472b84b6)) (q (w 0xf6e1f683da8d77 0x1cd61ca80331625 0x209a39ccac90f15 0x6e239ec18f049a) (w 0x63c10682151132 0x20cc14547419556 0x1d160c7824d0bca 0x171419e84130c71))) (q (q (w 0x137c00e83810772 0xec39e867309c2 0x17c431087450376 0x63c27c82810136) (w 0x58c126874109a6 0x7608b8aab0a4e 0x18e220cc4190c71 0x18d430d833d1216)) (q (w 0x187219ec1170772 0x106431c85bb0822 0x137c1c083b9067a 0x26c39e867309c2) (w 0x2aac2938aff0502 0x63c27c81bb0076 0x2c0201dc11709a6 0x166c2d681f5052e))))))) (q (q (q (q (q (q (w 0x193c41b86b315b6 0x115a19ec1170c9a 0x16a42a685bf01fe 0xcf441b86b315b6) (w 0x2094326864f1206 0xcbc20782810136 0x1a6c31f859f085a 0x18fa07fc40f1686)) (q (w 0x103c07f842b1686 0xccc490842a81ff 0x136c52a433d881e 0x2ec36443818ace) (w 0x10662b589dc8773 0xa6614b8299050d 0xd4222bc92309ed 0xf0c30dc03509ca))) (q (q (w 0x2fc2c68a110c3b 0x286401f83288c73 0xca2364c57f01e2 0x15fc013873300be) (w 0xd6c27a473d82a6 0x2ca23a2c4d30e83 0x204c573421d843a 0x2c00180c68ea3)) (q (w 0x1e8e1ad844a8eb7 0xc023e6c5670661 0x954145482794f6 0x11e44b4842a9133) (w 0x2d52455c83710e2 0x2dac31448bb8176 0x3c2490c0bf0b1a 0x67417e4923828a)))) (q (q (q (w 0xeb453b81cf12ee 0x2e2457481390612 0xc003858d01e2 0x5d413a825700ce) (w 0x275c2bf8853017e 0xeac192843e85fb 0x4a43e5443f873e 0x29461fb893293bb)) (q (w 0x2fc2c6873d087d 0x66c0e7473d82a6 0x33c06486988337 0x1a6439586ba94ab) (w 0x29ee05f8b631286 0x32c3fc89a70f2d 0x9e423382a5019a 0x1634005825b0dd2))) (q (q (w 0x4e438a8743017e 0x27c2005c2fd14f6 0x229431c4ab1861a 0x2edc13a857f0d56) (w 0x17c06b880d1562 0x29ec09c800b0d32 0xbf405f858d1016 0x1c743e588028017)) (q (w 0x1e84091813901ae 0xc944528943102a 0x96c1e1843d06a2 0x9e409e8ad70afe) (w 0x18e605f858d173e 0x206c29a8a3916fd 0x29443f446ab8a26 0x20543d084770d56))))) (q (q (q (q (w 0x2ac43c786d90e3a 0x72c07881410272 0x18e40ad82a5017e 0x2e0bb82fd0016) (w 0xbf40ea88e90e79 0x72407846ab82ee 0x1cc35d43098612 0xc240bb81d50d56)) (q (w 0xdec4584309817e 0x3340ce8ae9074e 0x1f640f6841f0d76 0xc340258597103e) (w 0xc240e080f10282 0x16340a981770016 0x18e416082c3017e 0x66c0f6400b85fa))) (q (q (w 0x10fc1d6805f0f92 0x55c2bf825b15d2 0xb0c160800b04f6 0xbf405f858d0c72) (w 0x66e29a88568017 0x67609481330d71 0xfec3f3823f0d95 0x4c00a41c187ea)) (q (w 0xbf636b800f0012 0x1af2184cba90995 0x21944f6443f9056 0x93457582f88c73) (w 0x16e44f846ab859e 0x2e43e786ba8e7b 0x21961b789fe8f9f 0xd9a458c4970b51)))) (q (q (q (w 0x126c2eb43678c4e 0xbe2313c117092e 0x1e2474c6a70c32 0x45c1da4079822e) (w 0x1cbe08b872e876b 0x16ea486c1171219 0x45c00045bb822e 0x242e08b890a8003)) (q (w 0x17022e3c1170b8d 0x45c2e245c1822e 0x17c608b85f08b8b 0x7622f9c1170be5) (w 0x45c20b41d9822e 0x175e08b85d6882f 0x1ca244ac1171129 0x45c47c4729822e))) (q (q (w 0x45e08b816c91f3 0x5b62888517101d 0x2b824d8c2d31361 0x17142f84a398a16) (w 0x29ee1af84f894a3 0x2ac63fd81630ec5 0x2af628d807303ad 0x26c4563caf30d69)) (q (w 0x17524d8c12f05a6 0x178c0cb45bb8b76 0xfd42b1419783b2 0x178e28b86868bab) (w 0x4c004800f0d31 0x4142cf4ac99016 0x2b362e3839a820b 0x13da4a7c135129d)))))) (q (q (q (q (q (w 0x2f1c4924adb8ad2 0x64c2a982d915c3 0x2b9e0b1826a95c7 0x1bb2574c3bf0725) (w 0x5544b84a919522 0x284e50984dc92e3 0x1572575c17f09d5 0x20dc50a4af387a2)) (q (w 0x2bfe104807e95fb 0x2b32580c2b1174d 0xcc0784acd865e 0x10e2583c34f0052) (w 0xe4a584c345017a 0x2d0e1a28439004a 0x1aba5a4c1631655 0x63c2d581b90bd2))) (q (q (w 0xc1c2644b558a8e 0x24f43378a3c96cf 0x2dae1998a3d82c6 0x1f9c3b68b798a6a) (w 0x143c28887f51707 0x29042cb85850ea2 0xe8c5b387870b26 0x2e1e18383ad0752)) (q (w 0xe8c273814b09d1 0x207a0a5c52f0a56 0x58c0df4b87970e 0x2e9e28684e8974b) (w 0xeb41d183a91289 0x2b942bf8a109753 0x163405f8b6304f2 0x2ec624780fe95cb)))) (q (q (q (w 0x2d8c13c809f0c49 0x2d9e5b3881e9777 0x3c2516c0a51459 0x18040de4bbd8132) (w 0x1db4300c18f124a 0x2f0e1158051039a 0x2ef431280cf05dd 0x7ac0f382811786)) (q (w 0x2e1c40c83050592 0x207c2cb8b670f0e 0x3543124bc7860e 0x2f1c3cf8bcf8196) (w 0x160c59b8750978f 0xeb41d483a30b26 0x1c6c400849d103e 0xc1c11582e501b2))) (q (q (w 0x2cfa59bcb871032 0xccc26982bd08fa 0x145c3f38751167f 0xeb41d483a310da) (w 0x2f40e987f5103e 0xc1c03380f10062 0xc0f381af060a 0x2cdc5b38787178e)) (q (w 0x3c2183cb871032 0x180c2fb8bc3145a 0x13aa516c24d0512 0x58c07888130066) (w 0x18040dc805102b6 0xa2430385bd145a 0x934183876d031e 0x8ac5e38b370f3e))))) (q (q (q (q (w 0x206418282c90a56 0xc165b38787170e 0x177a183c18f1249 0x151c4664601908e) (w 0xe8c1828944945b 0x2512182c3ad0752 0xa543cf4b3781b2 0x207a5b3c187031e)) (q (w 0x18925c3c8130b06 0x16025e1cbbd01ae 0x2f421a8bcf0116 0x3c45de8b07017e) (w 0x13bc40f85150df6 0x6f40ad805109d2 0xe8c0f585310372 0x22e3b6852f0a56))) (q (q (w 0x3c458380bd179d 0x10d602883a30df6 0x10d621a8515103d 0xd45e3cbcf1289) (w 0xea41d1843509d2 0x1e7c297852b075a 0x2f3a21ac76d031e 0x13bc37d80f10062)) (q (w 0x14bc2958051086a 0x10d63b6818f0f3e 0x123c38d80e515d9 0x7042a380f7092a) (w 0x8ac29085b31592 0xea41d181eb0e9e 0x2f1a5e7c4f3075a 0x13a42778bcf068e)))) (q (q (q (w 0x1e7c21a81bf02b6 0x8ac5c3808b031e 0x14ac1d683a90746 0xc3c3b688130a5e) (w 0x158c5ac81c0886b 0x207c2d98ac90a8e 0x8ac21a85ed0d12 0xea41d181eb0e9e)) (q (w 0x52a21ac813075a 0xa8a0a5c583137a 0x175a151cba30836 0x160c2c94b878a76) (w 0x2f3e28a8596978f 0x207c2c184350b25 0x15a43a044359026 0x2f462e888c704d2))) (q (q (w 0x2afa5e9c1ad0529 0x95c5b34bd586aa 0xb540fa801c96cf 0x17dc126830704ce) (w 0x137c2f288c71066 0x134c0b185e71056 0x2dc65b8829483eb 0x1e7c15e82670496)) (q (w 0x79c2f385f703ea 0x1db40b184f3060a 0x2cdc3cf45e7886a 0x58c2f381b9031e) (w 0x2bb43b684350456 0x179e1d183a9075a 0x216c0c78b670f3d 0x2cdc2f38786966f)))))))) (q (q (q (q (q (q (q (w 0x10d43b683050456 0x2a3412b8bd28bcf 0x1e7c0c7885a966f 0x79c18284f3166e) (w 0x2d9e11584350eda 0x1a45e9c0bd1245 0x14d424789ca97af 0xea41d185b31592)) (q (w 0x15d42c98bd9875a 0x79c115881f16e2 0x10d42f384f3060a 0x63c0fa81b88bcf) (w 0x1e1c0b185e70f3e 0x1db421a822b16ce 0x10d605e80f083eb 0xe6c0f982970be5))) (q (q (w 0xcc426f8a3316ba 0x20ac41b88c708aa 0x1a0433f88b90426 0x134c42d8a2d0a6a) (w 0xfe43a880f70ac6 0x21b42cb87e70a2e 0x148c1d683a90746 0x175a2f3c5470fa2)) (q (w 0x137c0f9829708aa 0x28cc5ae82130b36 0x134c42d85350662 0x52a14bc7d10a46) (w 0x1d420a5c37d0a2e 0x211c2d5814b052e 0x19fc4158837118e 0xfe407b85630d02)))) (q (q (q (w 0x151c1d683a90746 0x8ac2f3881e8297 0xeb41d4824505fa 0x235214bc1f50746) (w 0xe6424784950066 0x146c039894301ee 0x2b2420587e707f6 0xea417e85b30296)) (q (w 0x207c2a383a3075a 0xc3c0fa82450456 0xea41d18945052e 0x25b414a414b875a) (w 0x6f40df818702c6 0xa5e2e3836683eb 0x7060f5874f0381 0x13a217ec5350abd))) (q (q (w 0x13f4564430f82b6 0x1e943c3436781fa 0xc542c982a50b0e 0x271c3a845e78b66) (w 0x25b61d483a3075a 0x2b240e089c7891e 0x1d443b681410bce 0x1424288850f0492)) (q (w 0x14b40f0881f06ce 0xeb41d483a303ce 0x52c40c83050a5e 0x34c38d4b679752) (w 0x7044b6849517b7 0x1db40a085e71592 0x144428782490ea2 0x14b40f083670a12))))) (q (q (q (q (w 0x2ea4182852f03ce 0xe8c1d483ad15da 0x2d9c40f814b1032 0x70602c8ba48297) (w 0x92627488ef09cd 0xc1605a80bb0c49 0x180a1b3c2a51429 0x1e1c49282b31672)) (q (w 0x2482273c8130b0e 0x11ec31a45e784ae 0x11ee2e0846d88da 0x23be0a581e1048d) (w 0x144440f496d83ce 0x14bc2968aa496cf 0x2ea615882f8954b 0x61c52084e70b29))) (q (q (w 0xb3c40f85110a02 0x52c3da852f0a5a 0x2d9c55244e792da 0x139e4b684e70f3e) (w 0x17ea440c88105f1 0x167c0ca855111f2 0x16ac44582690b3a 0x211c2fb8837124a)) (q (w 0xbe430786111066 0x65615982cf049a 0x15d414a80d105d9 0x17ee0f581e70b2a) (w 0x1f442c381950f0d 0x20640a587b50456 0xb1413b419589ce 0x1e7c0ca859484ef)))) (q (q (q (w 0x1bec4de87f50bf6 0xa520cac81f0296 0x1e7c2ca85fb8aea 0xe5a5b3c2c9059e) (w 0xad42eb4bdd80de 0x16e2dd805a97bf 0xa1a2ddc46b0b35 0x8ac5164ad995b2)) (q (w 0x6544b685171026 0x1e7a5f0c4e71032 0xb3c38d8be381ca 0x1ed45f08be585a6) (w 0x19fc17e4be18296 0x1f9c1158741118e 0x145c40984d30a36 0x20640ca896d0a8e))) (q (q (w 0x2f84400419589ce 0x6ba0cac81f032a 0x6b24b6c04b01b2 0x207a020c041038a) (w 0x6b60ca81c71372 0x79c140804b035d 0x1f9a0e2c19509ce 0x3c439a80a5145e)) (q (w 0xea4400837b0bc6 0x79c27380411032 0x1e7c4de87f5033e 0x207c0ca81c7038a) (w 0x79c273896d0246 0x3643cf4041832a 0x1c6a273c1c5032b 0x8ac15980d11536)))))) (q (q (q (q (q (w 0x6b43c3814b0f6a 0x200402081c50f3e 0x79c47786fb09ce 0x2dfc464801c8083) (w 0x1e9415d82ab02c6 0x2f720a5c535003b 0x1f9c36b88c717aa 0xfa41fa83fb0d36)) (q (w 0x14d423888570b36 0x160c2c288130fea 0x20642a386fb0b2a 0x14b42d9880b09fa) (w 0x23620d6c5970a5e 0x25bc22041c5831e 0x177c464c6b509cf 0x61c49b48d9859e))) (q (q (w 0x14b455285010f3e 0x61c5b3452d8a5e 0x14b440c8a1b0bbe 0x1a6c42386a712de) (w 0x26e43c382b31466 0x1db2296c1ad0f6a 0x1e1c159852d0f4a 0x6b60d687b51372)) (q (w 0x6b60d686871025 0x14b624783f5125d 0x1e92477c48f1389 0x25b63c3892f857a) (w 0x1f9c1fa84d9138d 0x189402e8bc2938f 0x28be0a080cd1176 0x119c23882850fe9)))) (q (q (q (w 0x28bc36b823914a6 0x14d44e3880112da 0x10da4b6c7e707ea 0x25b437d4a2f86a2) (w 0x6b4288850f0eda 0x14d41fa88b892db 0x2dfc0d984f6954b 0x1db45b3c82b0cf2)) (q (w 0x263428d86ad0d5e 0x134c0d68bd9138e 0x1fd24e3c5470a6a 0x2b2c238848b0546) (w 0xea43f383f5154a 0x2c7a5e1c5351032 0x1a8435188c70cda 0x26ac58fc4d30d36))) (q (q (w 0x20045e1851b0eda 0x151c29a81ad138e 0xb242ef49ab9032 0x25b44d58592938f) (w 0x1db45a487e692db 0x26ae0d685110a1e 0x1f9c58f851b0ed9 0x14d42a38aa50b36)) (q (w 0x1fd423889ab1032 0x25b42c385850f0e 0x27dc405496d835a 0xa944fe49ab92da) (w 0x14442878b82954b 0x16cc4f887f5035a 0x161c3c3896d1016 0xd6c55f4b839356))))) (q (q (q (q (w 0x271e42389c69787 0x14d419984dd0cd2 0x7841894bd989a6 0x19a2020c04103d6) (w 0x58c5bf83138c02 0x2f643f3851b0eda 0x206429a80410592 0x26ac2c387871706)) (q (w 0x202c2d989f10fea 0x204a020c1ad12da 0x1d024b6c041178e 0x19e4411c8230ace) (w 0x123c4c686af1206 0x2f8c0c7828a9357 0x92c4f686b512de 0xa8c2c0848b0956))) (q (q (w 0xeb41d485310836 0x145c3b685830a5e 0x202c2a389ab1002 0x14543f3896d0b66) (w 0x10440985091032 0x34c40043ad835a 0x16cc40585471356 0x206428a87e712da)) (q (w 0x6b402088130a12 0x11c4499871b0df6 0x202c1fa83ad0fea 0x14543f3896d0b66) (w 0xeb60d680411026 0x151c4d580d91001 0x1f9c4b685b31016 0x204c28488190a2a)))) (q (q (q (w 0xeb43cf81ad0082 0xfd45ce40418df6 0x157c17985de875b 0x20dc33f86b11466) (w 0x14d433b88c70cf6 0x22843a042f38a8e 0x13744c583828957 0x13741bf855c8707)) (q (w 0x1ab4358882b0d0a 0x1d144008be50bbe 0x151c29a82f3157e 0x206440987e709a6) (w 0x1db428885170a36 0x14c602087b5035a 0xa941598b0b0f0d 0x6c402087b503c2))) (q (q (w 0x198c4a747458a62 0x2e143c3476d8d66 0x14c402087b50992 0x253e0d685151026) (w 0x25b63cf8b370f0d 0x10425785b9129d 0x262e068871a929f 0x1ed416782d30f3e)) (q (w 0x20025c1c6fb0082 0x21f4247849517b6 0x1f9c1fa86fb1706 0x1ed42988237129e) (w 0x1043da81350082 0xc0444689ec90fb 0x1e7c59b87870566 0x151c45b82c9059e))))))) (q (q (q (q (q (q (w 0x1043da823703ce 0x22de40c85310362 0x254c55482c912d9 0x79c40c82f3145a) (w 0x1043da82370362 0x210c3df41e78a62 0xbe416481f48f7f 0x28cc35386190bda)) (q (w 0x1043da82370e8a 0x13720fac8130a62 0xe06414866d0702 0x166c421c95b12b1) (w 0x241e48389ec929f 0x28b24a9c2f3157d 0x166a4b6c81917ca 0x20dc17f82f90212))) (q (q (w 0x222c35a86ad0c32 0x2fc2124b37859e 0x48c078858704ae 0x1e9441380510f0e) (w 0x1ed411b874503ea 0x1bec40985310082 0x1b245a0862483eb 0x2fc35d8b6301e2)) (q (w 0xc145dd44258e9e 0x1b5c06788bb058a 0x10943fa83330c5a 0x204c29a81eb03c2) (w 0x127438d813b0fce 0x143c0fa879f166e 0x161c29a8237035a 0x204c37d8b850f0e)))) (q (q (q (w 0x1ed4298887d1016 0x28ca0f0c4430082 0x151c5168b1f05ea 0x8dc0f0881903ce) (w 0x14d429880410f6a 0x36437d41e19026 0x175c1f8856483cf 0x185415382b50d0a)) (q (w 0x1f4429182ff104e 0x1c6c24c81270a6a 0x23342a7854d01a6 0x79c3cf82cf166e) (w 0x8dc0d6850f0fce 0x14c440985350df6 0x20044b680410f6a 0x1043da823703c2))) (q (q (w 0x1d020f0c8130a62 0x241c35785670cf2 0x79e1ad854713da 0x1e7c0f3849d1315) (w 0x1f44291835b076a 0x63c04541eb9032 0x1ad42f681950362 0x8dc45b89ed0246)) (q (w 0x206429880410f6a 0x7842c181ad0a12 0x2c1c277408b8df6 0x2d54468815b0246) (w 0x14bc29583a3059e 0x122c1518195046e 0x1043da83a90116 0x206428a85830a62))))) (q (q (q (q (w 0x1bec0d681e10a12 0x22c0f588008117 0x14c402087b5046e 0x14543f385090df6) (w 0x99a020c1ad03c2 0x23a4519408b82c6 0x177c44682f8832b 0x134c0b18af0835b)) (q (w 0x7ae199842e83c3 0x238a0fac18714e5 0x93c13342c5906e 0x124c2a885a885eb) (w 0x59419d84e0860b 0xcee16585aa82cb 0x166a1d1c1870529 0x6342e043a988fa))) (q (q (w 0x11542cd418d83b2 0x10960c7828c87e3 0x175c22ac2ab0b39 0xb1e163831089c3) (w 0x148e2cd83b30ab9 0x17c2295c5350751 0x1cba297c2d10596 0x10e2298c26f02ba)) (q (w 0x10440f46158052 0x189642389ec8083 0x1b26109821509ed 0xbe449281b304cd) (w 0x6ce30c896f0ba2 0x12ca36bc24d12f9 0x2cc2e046fb87ea 0x1d1609c80ec8e37)))) (q (q (q (w 0x16a23a7c2b71429 0x1e1e24d844707ae 0x16aa3cfc53f0b39 0x59c13747b5859e) (w 0xad43cf42af855e 0x1f46153859c8f3f 0x7a23dc0af08f5 0x50c35c40198032)) (q (w 0xf5c2ae401f8276 0xcbc1cd43cf879e 0x9340ae84f0865f 0x8b40ec43d782c6) (w 0xaac17a44f18462 0xcbe197842a85eb 0x1f9e0ab81550529 0x1fd60ae82b904dd))) (q (q (w 0x11ea400c18f09f5 0x1040f6447b8152 0xb8602082e083db 0x243a405c0411235) (w 0x1044bb48138082 0x207e0208a8a9033 0x22413c04113cd 0x10452140098082)) (q (w 0x8fe020823e90fb 0x4a007c041001d 0x10404340138082 0x22360208a44810f) (w 0x25423e4c0410f91 0x1044b848b78082 0x1bcc09f86da8083 0x8dc2b2486190c2)))))) (q (q (q (q (q (w 0x243e0cc8818920f 0x112a18ac13f0629 0x4ec4a1491b86ba 0x25b605886e292a3) (w 0x138a4b8c06d01e1 0x4fc38349778a6a 0x162c0bb896a827f 0xbac17481ec9317)) (q (w 0xb7e16f81ec85d3 0xcba09fc13f0f2d 0x75a175c47b0b8e 0x5dc3a485190f92) (w 0x2bc05482ea865f 0xc6412082e08153 0x1f2440f40af9782 0xb7e17182de8483))) (q (q (w 0x1a62175c3351599 0x16aa19ac0db01c2 0x19c333447b8a9e 0x68c28681d293cf) (w 0x29162a7855e9487 0x294605580b314a1 0x1832545c25f12d9 0x95c3e3414f829e)) (q (w 0x26e42cc81c30c1b 0x34438e87050b0e 0x16643a947c785e2 0x1c52566c1530e4a) (w 0x36c3ec4af181a2 0x21ac5424b0781c2 0x2a242814a858f46 0x247c2804a898a22)))) (q (q (q (w 0xa944fe870e966f 0x9e4452815b0e2e 0x161c2cc82570f1a 0x1a525a0c71d0e0a) (w 0x6843338665150a 0x5d407080db030e 0x161c2cc860d114a 0x2d044b6878d0dfa)) (q (w 0x29424e87c705e2 0x21ac3d147c7881e 0x261e1fd898690d7 0x103c0688a870e39) (w 0xd9c13c4a858dfa 0x193441b858704ae 0x1f1c54280a5104a 0x1c1406886e28f8f))) (q (q (w 0x247a542c40f150e 0x1f1c5424227844e 0x2a1606886fc8f8f 0x27e43064b418e3a) (w 0x16642c389b90386 0xcd619a87148387 0x36c14a890f0d1d 0x183612b80e105d2)) (q (w 0x16640ba81c30669 0x294247849d1682 0xcd64ad88ec8387 0x250c3f4890f92b2) (w 0x25663c68815028a 0x34425a81290e39 0x1bf423e8959101a 0x70c052840f0f6e))))) (q (q (q (q (w 0x193441b836692b3 0x25642c38279104a 0x70e05282570386 0x12744acc0d10e09) (w 0x5140a48aa292b7 0x12d409487049683 0x2d043bf847301a2 0x70c3b9896d12b6)) (q (w 0x20620e1c0a5081e 0x1f1c0e1495b9572 0x56c4158b7e8387 0x2d0615b89ea8f8f) (w 0x2e0e0e18b55881e 0x151c2ef889f09f5 0x11f44228666973b 0x3125ddc695114a))) (q (q (w 0x31604c800301aa 0x2bbc4c588ed1029 0x11f44f786470d4a 0x22945014bc1881e) (w 0x1274412864d10e2 0x26440ba860d0e12 0x103c3c6859904f2 0x1b9a306c58704ae)) (q (w 0x18365e0860d0772 0x264440c82df1661 0x1e362c38257176e 0x2eea4adc25712b5) (w 0x256c32b89b90a22 0x18343c68099018a 0x18365e08587084e 0x1f9c09e83030b25)))) (q (q (q (w 0x2f042c3860d0e5a 0x2572181c1c31706 0x17ba27cc4f909a2 0x160c3c0847d0a6a) (w 0x164428b89728c1b 0x263c4c645918b66 0x17bc42385910efe 0x103c23e89ef0c7e)) (q (w 0x103c30683850f12 0xc0c5c187730f12 0x2e5c3c141c38386 0x28ca181c9ed0b52) (w 0x210c2cf459190aa 0x1cb615b860d88fa 0x1bf23c6c40f0fd2 0x1e345a080a512a2))) (q (q (w 0x1e844df871d081e 0x32406787d88f1b 0x254623e890e9087 0x280e207895d8fd2) (w 0x17bc05289430df9 0x217429a8a0308fa 0x20dc082478d8f1a 0x280441284b50c9a)) (q (w 0x2176207848f08e2 0x103c42e878d1019 0x1e360e187a1137e 0x1d72598c89f14e5) (w 0x210a5c1c401080a 0x1fa437e813b1676 0x12a6254875c972f 0x2a25ddc05f0fb1)))))))))) (q (q (q (q (w 0x1a8441788851236 0xa942cf89eb0d36 0x2a623e840f173e 0x14cc40d8a57174d) (w 0x27ac2f78845054a 0x126c24b80a9014a 0x1c745cb847d01fe 0x5dc2c5840f137e)) (q (w 0x2a442e880c8153 0x20540e187a10136 0x8ec54c40a98f1a 0x246e1aa844e8f1b) (w 0x1a4a25ac1230969 0x27dc3c54a998192 0x1e442c3840f0e5a 0x2e9e2078950972f))) (q (q (w 0x3c45b1825b13cd 0x1c3c052813b04f6 0x25844df847d0bde 0x161c26c840f174e) (w 0x2f0623e882893cf 0x2945b180c90ccd 0x1c3c23e85ef0276 0x103c4df8bc112c2)) (q (w 0x279c0ad817509b2 0x279e05481c3172e 0x1f7a5cbc4711761 0x279e4f38ba710ba) (w 0x2ec633280c90e2d 0x13a45e0c3c50a85 0x81c5e04bd989da 0x2e7c52d84ed09d2)))) (q (w 0x2e7e0bb85170b0e 0x1e6c0c3835b09f1 0x17c4638a4303a6 0x2ec4f786930c7e) (w 0x1cac23e8b9f014a 0x1e443cc851702ee 0x27cc587081e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(5,8265100717857529208985),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(12,1333088032240345093),(14,3984960646211910934569),(15,1013398437112299536),(17,62871669684270893737582734),(22,125355601207437),(29,59488956659663841706005026728650768388),(32,1040433780048076967),(33,1044962122310688903),(35,113260906135695),(45,21763099804354644795244548),(60,386578382959305069783817540949021254909969),(64,66800826099900788803485832),(66,62870636594538024132477063),(67,9445602259984048185489),(69,11363649245956354228265),(77,1491011),(81,1657385141381111849),(84,74960079298628308670521396),(87,633883637721648075729028767897),(98,116560514687111),(121,75264155684704446714396840),(122,391859900852396063),(123,60479448416304),(125,887297097791078533),(126,136904768757953),(127,3468402264857574449207),(129,86441664509200697687015455),(130,208913383563285),(137,15827729787694776311834),(139,3456759802112509794809503356645026060241616900),(141,67),(158,134153036538019),(159,7121262956101197283358),(164,761196308224704645),(165,463926290647785513),(166,24092926046),(167,15386422082203537784882),(168,1121517267924459668),(178,13134536697925339521029),(181,10773132750418941878276),(182,1121524411662123108),(183,8560158544446727987336),(193,810742502202318980),(194,1026915284316102788),(198,17613609726801645310645872814238875652),(202,454899300653563952),(203,262460819745340580137078677510),(205,60479918276688),(206,86871083065377),(213,819750800968704134),(214,463906499908304944),(215,1035927981531652230),(217,1072075721353374567144484126761),(219,815235655193903188),(224,89464237222577361335427089),(225,824251646380515380),(226,3800466164085841895465),(236,1783483730447679532),(240,1603338098971156521),(243,56631157776457),(245,12544240880419607224340),(246,102266259734690),(248,208913987674157),(250,1612380483202375781),(253,1121513419298078868),(255,9002875904114224939156),(256,16846110906),(262,1612345298225864751),(263,11437229051170506792998),(264,11953868506667541897220),(270,16040730801),(275,16040648895),(276,1040435979809603759),(286,77379812613877415105822880),(287,869296994543485073),(288,633893309312749000191349375135),(289,7527140874118090563716),(292,604186074354943536044875022504),(302,16040902862),(314,103366241058964),(315,73751559383985732564910244),(319,210013029589023),(322,990910129817165977),(331,252563344724350999821138575364),(332,1396149423549374502),(333,15384863813639971684378),(336,16846110911),(337,8486502191235465855176),(343,11363649248705133256724),(354,27985190965),(355,58337681396922365859168416),(367,869299743725289634),(368,869299742987010207),(371,1612349146651205702),(372,860288145685758111),(373,2150158272886700121074969509773318),(377,197369250226241),(378,169328750534692),(379,10957658747848140128288),(382,202317522313264),(385,115461603283169070765817908),(386,210013633912911),(387,11437445230550093045801),(388,1153045214430617760),(391,9003074085041039228965),(393,23958708286),(394,9445746381771073093791),(397,1031445275242807497),(401,1121499673456427141),(402,887298196832829572),(403,896305396087570564),(404,950348591616016516),(405,124804368744580),(407,69218419633349396719222920),(408,1603336999258398793),(410,22884950108),(413,210014103412795),(414,30528771538038851413549064),(423,954875284611965060),(424,1026932878649892996),(425,1026937276964839556),(434,12027664488512367419431),(435,25502916693),(443,963883583378350214),(444,1035941177416278150),(445,1035945575865442438),(448,127243427466073787505123396),(449,32644723813294625893433412),(450,136905574113449),(452,1896059428487610376),(456,70126110207823587592184006),(461,15053020595190753755202),(463,923326993851793540),(465,104465887019047),(466,932334193106534532),(468,25502253141),(469,986377388634980484),(470,1585320401323089993),(471,119860593524899),(474,262474421378404452066816032809),(476,7084373982552347811904),(478,1031445275377049801),(481,1098995421161300116),(487,202317387915335),(489,1612345298024800335),(491,421967748591690496340153399992239440052228),(493,227054990254153),(494,195719982784580),(498,1076477972109123718),(504,208914457813083),(523,119998505593084561551015940),(524,414377898989215764),(530,1396172513494884393),(538,959354691828908165),(540,120960574849172),(543,126041880375618785197236244),(544,170428463505461),(554,208914457518133),(555,108210298332287599078989862),(556,1008928926910234782),(559,1720428389808480311),(560,210013633912919),(561,1535760461839351828),(566,14610298739071461736514),(573,25636093999),(578,15034196180),(580,9445746389468392456351),(596,9150598493086273863839),(597,13614192578988086059081),(602,5940288492581551792210),(607,70126147096801536703266948),(612,17181909173),(618,990909030104211589),(624,63140520562491190380812954459311554604),(627,238048428613685),(629,1062977070777794724),(632,1783483730447704105),(636,41376278301391121307120368873156288566),(638,9187550532977523703905),(657,1711570175923159117),(661,25502195797),(662,1932097572630618185),(663,1819512527936544812),(664,6247244621162532862840330308976646),(667,1657385142790520909),(672,15906668716),(673,15906472108),(682,16040706222),(683,1121499673590669476),(694,1013427027905642644),(699,1031441426146336915),(712,24763998268),(716,1121496924677243028),(722,32644723786275776572653588),(727,1720435537305067551),(728,3800484190580992712740),(733,208914457780309),(734,3481897),(735,14942340130748496445506),(736,1787965337157812228),(737,25502122037),(738,1823994134176776196),(739,1842008532686258180),(740,1603340847750471748),(741,27985281116),(742,414377898989232148),(743,3514653),(744,3547445),(745,53332153114694),(746,1657385142522028080),(747,262470492037476332793191841836),(748,3547421),(749,2924853),(750,3547423),(751,25636429886),(752,3252517),(753,16711983273),(755,68916630855267512113897604),(756,3449129),(757,436900847075950609),(758,3547433),(759,486439342995816468),(760,1819512527466643500),(761,1842030525603495980),(763,3416373),(764,3121461),(765,134702926586022),(766,2793781),(767,14056905428455328612372),(768,27716804670),(770,3137847),(772,3210102802481504731174),(773,463918594066268191),(774,454910297112125500),(778,990909025943101573),(779,2892097),(780,3547457),(781,1049450876786745509),(782,604185166959516967586600624276),(783,3252551),(784,3318085),(785,3318087),(786,27716804702),(787,262472003526792244406432153644),(788,959366238378950809),(790,486428896494166033),(791,3481929),(792,3514697),(793,1008928925903593630),(794,14610298737421724516418),(795,231453774987314),(796,463924094241996832),(797,80273342496875),(800,1878056576460955716),(801,81919321194561),(803,3514709),(805,53332622712864),(807,3514711),(809,10920927384338698674214),(811,1121499673590669445),(812,756685010740740136),(815,29319919527915765965029384),(817,3514721),(818,1026900988382969956),(819,900800198816596040),(821,1585320401457348639),(822,3449189),(823,3481957),(826,226506777952304),(828,3449191),(829,3481959),(833,9445602264932722991264),(834,3481969),(835,16712007909),(837,227055728476210),(838,954843394345042004),(839,864771401797632064),(840,963850593599782998),(841,819735405523927094),(842,1035908187637710950),(843,83572682702980),(844,1008886589873487968),(846,6509994015),(847,810728206269186100),(852,210563859578960),(853,292766964819337264),(861,1026937826452086931),(862,107605761626495690282967060),(867,1031424932129833108),(868,1612345298024652847),(875,5704704053),(878,959377233696587923),(884,66498779207020608142491780),(885,9003042556542897651821),(893,1585320401457348681),(895,193520556703776),(902,711649014467035166),(909,119989023840511190087385094),(911,55531914534989),(913,9482513769128321556613),(915,15034196175),(916,51177427936563469212387987540404125700),(917,1031423831812808851),(918,454910297112125505),(919,51177427936563469212387987541813526534),(920,28991782972),(921,73752887527039391577047177),(922,70126110207819738898407560),(924,968379477296332830),(926,136904231788736),(928,13208364209366475923529),(930,64684652612338765870022790),(932,1031430430090764457),(935,25502064705),(936,1026940575633997924),(941,116560313360519),(942,136354073264332),(950,210562987049025),(955,382841706011557920),(963,1720563079983022159),(966,30528771438947013885165585),(967,136351724019844),(975,208913987805229),(977,1540287703248683081),(978,55529364168745),(986,210014103412791),(989,238048428613682),(991,14131746243216962732087),(993,47832447229983),(995,1878091761571389541),(996,869296994543542434),(997,454911394811478047),(998,1603336998251765833),(999,959376683940782227),(1000,208914457567291),(1001,7859069664260307075112),(1002,1657380193109024785),(1004,136349240836228),(1011,12752183459),(1018,1387137825308483604),(1024,13208364209364596613161),(1029,8560320698775009591429),(1033,9003056068993060798660),(1036,869298644079460514),(1039,77379554359460933129224351),(1040,3121463),(1041,108211478923908318638039113),(1042,188022797295701),(1043,77378373754332164943773841),(1044,454914145604149284),(1045,3416421),(1046,4058770140507771895876),(1047,3383639),(1048,25501900845),(1049,3383607),(1050,210013230915615),(1051,3416445),(1052,3121505),(1053,486442092378947664),(1054,486442092378947616),(1055,423372453524684838),(1056,23019110462),(1057,136350113407108),(1058,3800443658184346378260),(1059,3383679),(1060,3137917),(1061,51683221028924),(1062,414378998635135007),(1063,954847242501128222),(1064,47834460569631),(1065,959382182841196677),(1066,3121521),(1067,60480388038736),(1068,990909030104211609),(1069,56631627218982),(1070,6510272597),(1071,3121473),(1072,106113677393950),(1073,3137889),(1074,1040455223679312073),(1075,27716730942),(1076,21542715454),(1077,1616848896913981513),(1078,140754200109225),(1079,1153021564997255208),(1080,3416405),(1081,2892117),(1082,1049444273005002792),(1083,128103306002504),(1084,73753182891143743537709225),(1085,8560329705973257527465),(1086,77378373745326065200660625),(1087,240188780329896535873913356319),(1088,1391648023146627120),(1089,15827743316089871400992),(1090,3449173),(1091,25692699239112873404039188),(1092,3579060210201847668789),(1093,210013029670967),(1094,65894390187793823386845316),(1095,391848904930623519),(1096,495452590638071846),(1097,2398324453952576552991),(1098,262470492037476332793527459884),(1099,990909029768831124),(1100,170427993604115),(1101,6198795141428650868776),(1102,7379386762146062336052),(1103,3137895),(1104,3023207),(1105,6715303975492518330420),(1106,136905573867689),(1107,1116976830227316788),(1108,1098995419684708499),(1109,229253879316557),(1110,29319919527915764756774943),(1111,210013633888318),(1112,210014103625815),(1113,486442092378890272),(1114,30528992889958886600376340),(1115,1013429776953188487),(1116,59380540866640),(1117,815239503753126021),(1118,3579051200253008281620),(1119,6641553030194527731764),(1120,7822144650911939199040),(1121,7895931627206777421888),(1122,127554691555464),(1123,3383655),(1124,210560637919285),(1125,495447641426477104),(1126,60479918030896),(1127,227056064176198),(1128,463906499908206624),(1129,8486403092793753395252),(1130,84121498599454),(1131,10478187516018376736780),(1132,56629211357237),(1133,3121509),(1134,20737392700),(1135,414364154623983636),(1136,1441205211435073591),(1137,25502162997),(1138,83572547788841),(1139,12986944728738600452113),(1140,1715907196317302832),(1141,1396151622304153638),(1142,25502195804),(1143,59380138172496),(1144,77379074744117759553290256),(1145,8560320698775009566884),(1146,53329871126564),(1147,495449291633631264),(1148,15089819494550180372486),(1149,25501802541),(1150,391858252256124959),(1151,1333156202632519718),(1152,1098995421161226333),(1153,3449175),(1154,3137879),(1155,1657384041869484073),(1156,3449161),(1157,262468981064678267941168398340),(1158,2150190453584585897409895756611588),(1159,454914145604223049),(1160,1067480668727222408),(1161,3984857034282483630116),(1162,486442092378849357),(1163,27985150012),(1164,23690182716),(1165,1540340480276619346),(1166,1387141674270367780),(1167,16040648878),(1168,68916630846258663591714948),(1169,1013416029299310728),(1170,1396149973036736550),(1171,229254684647484),(1172,436900847075967008),(1173,1531277205324841013),(1174,175926223028272),(1175,6778429481),(1176,1724931989905834064),(1177,436899746758975519),(1178,3121495),(1179,1396151622304178214),(1180,140754200363189),(1181,436879403780456479),(1182,13134568224770857803817),(1183,8412616123095850721344),(1184,140754200363237),(1185,905316444572688532),(1186,119860593524888),(1187,436900847075950624),(1188,486424498045157408),(1189,486424497441079328),(1190,170428664832053),(1191,3984951634066867372105),(1192,55531042127945),(1193,56631627399233),(1194,25502253109),(1195,8523364145387318870070),(1196,824257698123382814),(1197,7121294493398921978018),(1198,1117002665529352274),(1199,1121526065091354820),(1200,125357748232264),(1201,117658348167263),(1202,8412616116498780954676),(1203,8412616117598292582454),(1204,208913383923781),(1205,1098981675453816996),(1206,98966247743509),(1207,3547447),(1208,761196308224704657),(1209,125356406054964),(1210,1026930671908069381),(1211,195719848296484),(1212,9003042535651304448173),(1213,208913383727149),(1214,5704687666),(1215,1031423832416788613),(1216,11806208975238779371537),(1217,12886450351),(1218,176478864769084),(1219,4058720595960712658961),(1220,12101519022650443767878),(1221,1031427681043259561),(1222,210014103674967),(1223,126455917699124),(1224,1098977826827509908),(1225,109960827248721),(1226,4543769844176756042334519537270920),(1227,21542699068),(1228,414366903872970784),(1229,170427993727014),(1230,954849988931477588),(1231,1098995421160382485),(1232,900818888030822452),(1233,436879403981783071),(1234,8560320698775009263749),(1235,414378998500876319),(1236,27985223772),(1237,495452590369857609),(1238,10920927384338228887560),(1239,1031445275242299525),(1240,53330676514847),(1241,963862685744357416),(1242,50581897404448),(1243,28723347516),(1244,16712007861),(1245,62870046267194771252543621),(1246,16712007893),(1247,47834460512287),(1248,6641539488609051615284),(1249,1121523862644359220),(1250,59380138229840),(1251,27717525607),(1252,55531847475273),(1253,59380540882992),(1254,1031441426750709908),(1255,1098996520874180756),(1256,463918596079820838),(1257,210012559908895),(1258,696373),(1259,959366238378991749),(1260,9002835366219214913669),(1261,1855538577518534697),(1262,454916894517288991),(1263,47834460553236),(1264,47834460553269),(1265,5839167541),(1266,8191300233512520171572),(1267,4056930106107316452290693171945524),(1268,186922815889428),(1269,46734747598868),(1270,25636429918),(1272,17181909205),(1273,136904298897601),(1274,1121523316177813670),(1275,136905574064321),(1276,136904298733749),(1277,23958749244),(1278,454910296508039204),(1279,123709756727494),(1280,423388948346871828),(1281,1117002665529368661),(1282,196819494158374),(1283,9187509987384724340872),(1284,4058747614811979825190),(1285,9261364528668149719208),(1286,99515734925349),(1287,9150684042235391418502),(1288,959382182505652377),(1289,32644723813290777401393160),(1290,25502064700),(1291,136905574113481),(1292,9002826357370088792197),(1293,56631627317286),(1294,210012559826975),(1295,196270208417840),(1296,24025817155),(1297,202317388111920),(1298,32644649999299481734447124),(1299,454917444608565289),(1300,32644723813297375276466196),(1301,1153045213624926303),(1302,56631627333680),(1303,604183656060510382628976263300),(1304,69520245214845787398537369),(1305,25502195772),(1306,1071983720075149383),(1307,25637150814),(1308,1071983720276877513),(1309,3984951634065726341156),(1310,3984951630217435586601),(1311,197366028582950),(1312,16711999717),(1314,202317387661359),(1315,936859236700323909),(1316,103366240837765),(1317,103366240018453),(1318,126458065182804),(1319,959366237170901128),(1320,2150145887743171664255145149112326),(1321,59379802570800),(1322,1008893737974136928),(1323,124807187701924),(1324,1477220814515478536),(1325,124806717800596),(1326,968391031027835033),(1327,9150539871513722937375),(1328,486439342190231569),(1329,12101424440460393652241),(1330,1153027620096704575),(1331,1153027618216861757),(1332,13208364209365737611302),(1333,1116979574845644855),(1334,414378998836461599),(1335,1031423832416747653),(1336,131403921899695),(1337,1612349146651205670),(1338,8560329696077853819015),(1339,117659959279749),(1340,47834460594207),(1341,13208332681418627137543),(1342,9482639885309171630216),(1343,14130498728526183006240),(1344,11806208974137388687377),(1345,7379517371482253041727),(1346,16644497567),(1347,47834259267615),(1348,616563963369094323334083297414),(1349,83568588398613),(1350,104465887043719),(1351,11806208975238779502623),(1352,109961364504657),(1353,186922681647157),(1354,12685050031),(1355,9002970490149545255045),(1356,6715330999292661891126),(1357,3210026235789811384351),(1358,963869838073380998),(1359,210012559884319),(1360,6752265019837465567272),(1361,824257698124038196),(1362,851235860615077924),(1363,1098981675319574661),(1364,1612345298225913897),(1365,13208364209366676987945),(1366,1441187618913329184),(1367,24696938544),(1368,8412679160296561352741),(1369,170428463505427),(1370,1026918033095172228),(1371,13208332681418425950249),(1372,869295345343258793),(1373,7674777890300112208007),(1374,9187383869000824160409),(1375,196819494412358),(1376,981897982156210240),(1377,1396146124410396679),(1378,7121289989798958989471),(1379,1724914395572043808),(1380,1008926177124515936),(1381,59380540883024),(1382,100616253898804),(1383,1711493216954122300),(1384,229254953181269),(1385,25635987503),(1386,136904701288617),(1387,1098981675453816980),(1388,108210298300744259745538086),(1389,1612349146650796070),(1390,1603340847884836932),(1391,25636462686),(1392,495430047562637350),(1393,56628540252207),(1394,959370086870941849),(1395,11363649242107862130708),(1396,8154384229017440518280),(1397,8707908163811694452869),(1398,981902380337037398),(1399,25502916700),(1400,1008906932113375262),(1401,1657385143260405839),(1402,423374103261970464),(1403,227055459901495),(1404,31133566403654604560826376),(1405,1715930838434857028),(1406,27985092668),(1407,130305819279501),(1408,1387155418836803634),(1409,9261364528670230093992),(1410,73752887671172173986431108),(1411,136351724068996),(1412,990909029500002437),(1413,75264044833085625088704680),(1414,50581897404447),(1415,14942340134597927993410),(1416,14610298741271156064322),(1417,70126110207819738898301060),(1418,70126220951332925597876358),(1419,1044949476249747589),(1420,9002970490152766840979),(1421,29319919527918515347783700),(1422,936859236700815495),(1423,14056914439506230026281),(1424,851233662195957792),(1425,495449291633688608),(1426,463924094242095136),(1427,1040432131183337631),(1428,16040730798),(1429,454916894383218724),(1430,122060220809351),(1431,27649679420),(1432,1724939137335468070),(1433,208914457567285),(1434,170427993702431),(1435,8560329705973324562598),(1436,27985223740),(1437,905323041642455173),(1438,115154169269927495758020628),(1439,463926292661215285),(1440,46734747639828),(1441,8117526773515532419205),(1442,194070111248466),(1443,14056855885013754445856),(1444,3726679198787327926313),(1445,3726683706234910548021),(1446,11363865418738468012068),(1447,25703448636),(1448,51682751266869),(1449,53332622688309),(1450,47834460594196),(1451,63778253305456582278062212),(1452,16711983305),(1453,50780788098074475718909992),(1454,1612345298024783945),(1455,31133418937802151447232543),(1456,1049447026616762533),(1457,87971199090823),(1458,9482495752528909729927),(1459,8539926918379562255679575762018345),(1460,1071984270166999111),(1461,3984951630217771130921),(1462,73752887527039391577047172),(1463,959370086871089300),(1464,8486358058452854882472),(1465,1121527164602982497),(1466,1153058410180960485),(1467,454917443937599538),(1468,454910296507981865),(1469,24092983358),(1470,12544240884268099248148),(1471,1603340847884836900),(1472,1387141674270367764),(1473,1117016417277452433),(1474,55529699713065),(1475,269902968419197943425664499758),(1476,1098999269653364869),(1477,1121517267790217349),(1478,1400676115538296870),(1479,9187491980684071280793),(1480,46733606707231),(1481,436899747228958751),(1482,1878051627853299780),(1483,436896998315597879),(1484,15906472125),(1485,169328482099220),(1486,56629546958886),(1487,1121522213444722836),(1488,175926223028256),(1489,122060220833927),(1490,10920927384338698674184),(1491,55531176370249),(1492,1441187619047645232),(1493,436900847075967007),(1494,25502253121),(1495,1031445275242733716),(1496,8412404422030681473054),(1497,1098994319703179412),(1498,2398355985748178911264),(1499,1121499673456427156),(1500,8449599694788474871961),(1501,9150346253019401756804),(1502,87971199082632),(1503,1013394038731186312),(1505,1612345298226176073),(1506,8560226109437932544153),(1507,17181909221),(1508,25637412967),(1509,1067469673342738564),(1510,136904231616693),(1511,140754200338633),(1512,8783305930102883478211016738119700),(1513,8301994206003068993669),(1514,196825936879717),(1515,8301994210403799998597),(1516,9003056068993060536484),(1519,2150158270771006118245676865765422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3c4f7c6010d35 0x5b42d987af0b3e 0x5b62c389b90b26 0x11f40b68b971009) (w 0x9d45cf82a50fc2 0x26fc067871682db 0x2f2c2744a438cca 0x145c4dc4bc189da)) (q (w 0x5b405a80bb1486 0x70c05489e709f2 0x1c5c0678bb082db 0x5b40bb8175137e) (w 0x279c05481c309f2 0xf7c1a9839882db 0x5b21a9cb13073a 0x5b60548587114a))) (q (q (w 0x2dda27cc6190d11 0xa9412586f709a6 0x18fa344c27504f6 0xccc1ad842f119e) (w 0x29437b86ed081e 0x2a42c3840f0d12 0x1a260b686f502da 0x16cc3c8872d0f15)) (q (w 0x233e2c385110b1e 0xa94376840f0c19 0x2da41c3460d84ea 0x5ac2d5801b0a8a) (w 0x17840f984d1112a 0x28cc26e847908d6 0x14d44bb88ed08da 0x19bc35283db0666)))) (q (q (q (w 0x191432388470c5e 0x103c199842f0c7e 0x14440e1809b0362 0x2d043d3401b8152) (w 0x233c30680a50036 0x16cc0b681c3081e 0x1a242c385110b1e 0x6e0b686f50152)) (q (w 0x1e6c0b5c5471355 0x1bca1c3c7910f2e 0x14441c386ed172e 0x70c00d83878b2a) (w 0x6e0b680a90b0e 0x2912217c5b10ded 0x211c340846d95a6 0x20ac23c88670c4e))) (q (q (w 0xb3c15382b50cd2 0x14d44fe89771052 0x163c2d983330dce 0x70c04d842f0a22) (w 0x1b940b680a90b0e 0x6c0ad816d0386 0xa5e01e82968037 0x6e0b6801b0dd9)) (q (w 0x10be3d189050bbd 0x6e0b6801b0de9 0x2a42c381c3070d 0x2f2a00dc16d0036) (w 0x5b627684e90066 0x6c1c3c5170b29 0x229200dc0a90b0e 0x14e45c3458f8b0e))))) (q (q (q (q (w 0x2a42c7801a8b63 0x3c40a186c08037 0xe0c02880a507f2 0x234c2698a131452) (w 0x1e043bc840f0f06 0x32434f40a992ca 0x3f439687728707 0x1dfc29a80a90a22)) (q (w 0x1e043bc8789081e 0x70c3b886e3172e 0x10ba054c01b0ef2 0x29043b98783059e) (w 0x145c3bc840f01fa 0x10bc5cb877e885f 0x2a43bc81c30ee2 0x250a054c01b0f12))) (q (q (w 0x26fc382813b0c86 0x146c20780fd0ee6 0xcd619a842a885f 0x1e24217885d0efd) (w 0x2a400d81c30ee2 0x70e27c82fe8153 0x6e00d80a90dc5 0x6a054c34f1025)) (q (w 0x8bc522434f93c6 0xe641ef837a8857 0x156c59943df872a 0x5e41a384ea885f) (w 0x33c54c455b8a32 0xa2c1ea82968bc3 0xa5e207844b104a 0x20921eaca870e29)))) (q (q (q (w 0x112e247859f126a 0x18ac4c4460d88e2 0x12ec30b83008c87 0x1a265bd8a728c2f) (w 0x2c02396c15b16fd 0x85c0d745fd8bfa 0x85e0eb81d3035f 0x175a414cb950d59)) (q (w 0x17ba42ec47908d6 0x11c4207898d0ab2 0x21c4423865d0966 0x11c4207842d0c7e) (w 0x17f45494559891e 0x29ac3d045fd849a 0x10b443984b290cf 0x233e288859690e7))) (q (q (w 0x234e5de80d50cc9 0x241606580d50ccd 0x250249ac2f31785 0x123c50049418a2e) (w 0x2806238890e93cf 0x22ba509c0d10e39 0x4240814a2985a6 0x324067868e8207)) (q (w 0x291648f8b729487 0xf5a535c51701f9 0x14543cc43d782c2 0xf9458a4a998f22) (w 0x2b4e59d8a4287cb 0xbaa45ac5691169 0x19bc35e42eb863a 0xc7632486450ba2)))))) (q (q (q (q (q (w 0x13b2322c0610fb1 0x2312324c3470302 0x1b7c39b86bd80e6 0x2c0632e84b2918b) (w 0x16f433d81650075 0x134c30186071056 0x27b201dc24d02c6 0x1ec03c45bd8d6a)) (q (w 0x2cdc2814079821a 0x24007866680f7 0x11cc58d410d8026 0x191603486449683) (w 0x1c5a5b4c2cf15e9 0x287c5bf4b7781a2 0x24410d8246943f 0x1a14483421b812e))) (q (q (w 0x241e1698706848f 0xc1e1838605115d 0x1816247840f1681 0x14a455784ab102d) (w 0x153433a44ab8a4e 0x99a1edc3ed07b6 0x2204134452782ba 0x1f62294c24d059e)) (q (w 0xf2c57f467580ba 0x220612b89d68797 0x1782457c25712fd 0x160c5ba45e181a2) (w 0x19262c5864892ff 0x16a485c3211215 0x11f420c405b8236 0x2be09c80ae93af)))) (q (q (q (w 0xa5a292c5250b61 0xaf457e42978236 0x122609d84888b63 0x2002557c7850035) (w 0x128c2544afd918e 0x2bfe03083968953 0x69e1b981a713e9 0x28161ad818f1409)) (q (w 0x3c25a0c0b10ee1 0x19ec56c44c5898a 0x194632a865112de 0xe0a303c6850c0d) (w 0x5a43944383819e 0x10fa157c2af04de 0xc421c443f8bee 0x19561a689a50bef))) (q (q (w 0x7b2394c2b115e9 0x100c1cc42198432 0xaa415c85f095b3 0x10543e686348553) (w 0x27d215cc449082e 0x143c4de4415966e 0x12b620e84ac882f 0xebc00780130649)) (q (w 0x111a1d7c34d0692 0x45a18fc31f0642 0x26c126816302ba 0x62449241178502) (w 0x19c5dd432185b2 0xf5c16a8288888f 0x171231ac24d1586 0xaa615480a7015a))))) (q (q (q (q (w 0xa522e2c32d15b9 0x77c17747cd8afe 0x159c5c641df83b6 0x9ba492c6090516) (w 0x2640614b378bb6 0x1e8e2b587a296eb 0xb6c42087bf0b59 0x24c10280228f7f)) (q (w 0x81609487028127 0x1efa09ec13d0e49 0xd8417347bf893a 0x142c1cc45498a92) (w 0x13ac26b85209083 0xcb4299815b09de 0x1645318565037e 0x199a290c37d0472))) (q (q (w 0x151c4584a6380ca 0xae61ab82b8970f 0xd5e2b3844509e9 0xca2222c51911e5) (w 0x2f425f4b8d8012 0x2eee0608696972b 0x1a6215cc2b90899 0xd342774bcb80be)) (q (w 0xb3c3ab4bdb8302 0x1906199864097bb 0x114a5f0c0c114dd 0x3643ce4be38836) (w 0x2f9e2b9845297cb 0x2f963ff8be50df1 0x22ca5f4c50f09fd 0x1a7438848b38a6a)))) (q (q (q (w 0x11dc15e894697d7 0x26c615889b097db 0xadc09a84771331 0x6360c4818c97df) (w 0x211c353842f0b55 0x9a429485f50ba2 0x45c133442f849a 0x2fc6126896f0ba2)) (q (w 0x2e5621c8b95086d 0x19c02f80cb0d19 0x274c4248ace97e7 0xb640c9868897eb) (w 0x13fc02781aa8327 0x17e42d1404f8a02 0xaf4058847d04d2 0x2c42318a928b47))) (q (q (w 0x87e10f868288c7 0x1a0e0ab81590b01 0x2b72344c36908a5 0xccc56e4bf79056) (w 0x1a26252868897f3 0x189a5fdc07501e1 0x1aba5fec2b5054e 0x151c4e586ad16ce)) (q (w 0x2d9e29a84d313da 0x10e421e845b090d 0x1bc3bc445b8b1a 0x32400a4bff8d82) (w 0x300603780690d72 0x1c3c36580c914c5 0x298e0788b631802 0x175a293c2bb0a4d))))))) (q (q (q (q (q (q (w 0x15940dc83b303e6 0x300623f85d683e7 0x114a0f9c1f30462 0xca42294c038afe) (w 0xb3c0ca4c05864e 0x14de1f98536832b 0x213c603c127111d 0x6c411b851f115e)) (q (w 0x145c49a87ee9813 0x26e43f88c090ec2 0x24d61be89f90f52 0x29045fa80d10e21) (w 0x30264fc87a9056e 0x2b3c3b08535163d 0x1f6c28a88a50fde 0x30243f88a4d126a))) (q (q (w 0x27e43d482b71372 0x3643f549358b0e 0x16e249ac935159f 0x32c3468a19061a) (w 0x161c12b8bb701aa 0x6da49ac4c9126a 0x2d4a0dbc935018a 0x24bc3f74935892a)) (q (w 0x302e28484ec9813 0x303647188491319 0x1d840db892f0ef5 0x303e28487ef0a22) (w 0x2faa608c47714a5 0x2fae0db877b01a2 0x1c441598bf5159d 0x3f40688a410f52)))) (q (q (q (w 0x6dc3bd8beb0fda 0xbdc0df4acf981e 0x27b20dfc23500b2 0x125417bc8e31092) (w 0x2b3c0b587f097d7 0x2632607c0d90fd6 0x2d643f78a4d1662 0x3643f58c0f0fb6)) (q (w 0x2cc60c38acf0fe2 0x3f418b81c71461 0x2cc43f688c10b66 0x1ea456782930522) (w 0x2fcc0b881ce838f 0x272c5b3822b0ec2 0x1fbc16f8535093a 0x16cc2c985830bf6))) (q (q (w 0x1a3406887110e76 0x3643f580cb01aa 0x71c3d48acf0fe2 0x1fb45268c0c82e3) (w 0x2b3c0db877b02e2 0x6b20b8c0d90fd6 0xb4c3b081c7846e 0x2b3c3f886870a2e)) (q (w 0x5c415980d10e22 0xacc5fa81b70ef6 0x3443f5871102e2 0x5c60db877b01b2) (w 0x1bba0dbc09901d5 0x19c5e5429182e2 0x1f243a4851c8527 0x9da28ec1cf03a6))))) (q (q (q (q (w 0x54c0ab81dd0b0e 0x145c3a3427783d2 0x160c2848bd88d0f 0x54c0ee8b850e8e) (w 0x236434f4acf82b2 0x44003800d1372 0x2cc403d874a9663 0x5640aa80d90d26)) (q (w 0x1c008868f03c6 0x3643494b31801a 0x3400380111797 0x2b3e567865897b3) (w 0x4446c874b0a22 0x1c925f9c00d000e 0x1a3c5988bf304ee 0x2f6400680070022))) (q (q (w 0x55452289f49663 0x178417649f583c6 0x1c00886930fce 0x23640f481e3001a) (w 0x1d4c13b869f0d1e 0x1b7c0088007001a 0x2a2428886bc85db 0x1af60ac8155001a)) (q (w 0x2b3a20ac5090829 0x1a7c176874b0d7a 0x1b7c3a98b3104ee 0x3400380110d1e) (w 0x54c0ab862884ef 0xd461e1835085db 0x2352347c0ab0e35 0x1d0a38dc6df000e)))) (q (q (q (w 0x9dc07e88c502d6 0x5ac4f98742948b 0x28fc5544a8984ee 0x146c3328659031e) (w 0x4454487370a2a 0x1f64126800d000e 0x1c6c00680070022 0x1cdc4798746947f)) (q (w 0x123c32c81e70296 0x1d4c07e8743148a 0x340038011147e 0x1c6c13b815902a6) (w 0x1d1c5ac873691e7 0xa2c304803b06b6 0x19640c7840f049a 0x3400388f30e76))) (q (q (w 0x231201dc71b0022 0xd3a304c37d0a36 0x1cec38d803b0e9a 0x1d0a01dc75311e6) (w 0x9dc0a2871b8d3a 0xfd449948c58dbe 0x182433388f388e2 0x28fe008800d000e)) (q (w 0x1440368a590029 0x291600680070022 0x11e402b80531215 0x540f5843314b2) (w 0x73c0788245014a 0x19c43188647148a 0x199429a833317f2 0x28fc3a185b31282)))))) (q (q (q (q (q (w 0x54c3048667118a 0xec13b874d02aa 0x1b7c0068011000e 0x16cc49d8742802b) (w 0x1992029c2770b26 0x63c02985830296 0x1c00880150cb2 0x5601d824d001a)) (q (w 0x164c13b85b30e35 0x4400a868d0b0a 0x1f6401d800d000e 0x560068011000e) (w 0x193c3598a370fcd 0x36439f835b089a 0x2d9c332403b8dbe 0x1cdc3048b590cb2))) (q (q (w 0x1784386849d0076 0x1c34980d90e7e 0xee36f8011001a 0x4400380538fb2) (w 0x540294057801a 0x5600680070022 0x5439289f90ea5 0xe84100405384ee)) (q (w 0x1d1c27786830a86 0x10b45be832d081a 0xd9c35088850866 0x7a40ac815303ba) (w 0x1cec052847d0b0e 0x161c13d8629027a 0x1c940ab86df0ea6 0x1992226c153002a)))) (q (q (q (w 0x1a445ec8b591552 0x1a6c4638847131a 0x182432c854706ce 0x14c3a1844d0e6e) (w 0x1cec3a98587027a 0x4400a87250c52 0x54c006800702ae 0x21241b340158dbe)) (q (w 0x161c39d813d0b52 0x54c0ab87250c52 0x8ac16340538dbe 0x19fc38085630272) (w 0xc1c31282db0592 0xfbc029825f00ae 0x440ee86090cb2 0x1b7c0f4800d000e))) (q (q (w 0x124c2a8873704ee 0x1c00887d9002a 0x14cc5654053801a 0x1d1c2c1851709d2) (w 0x54c40082e70e42 0x1ac42d4405782b2 0x1d4c01d80570cf6 0xfac1ac85510926)) (q (w 0x1c82029c01500a6 0x15e40082e70d0e 0x1c24d849f11a9 0x3f40a6805683bb) (w 0x7742a8835904ee 0x1b7c00a80530e86 0xa9450d40158076 0x743928587027a))))) (q (q (q (q (w 0x19643328535031e 0x5439b8609179e 0x1c00885b30076 0x14c3a18277001a) (w 0x3400380110fb2 0xee0e185d4802b 0x1a7a029c0150d29 0x54c0ab8629125e)) (q (w 0x4400680070cb2 0x11c43208b0080af 0x199402b873b027b 0x1c00889f50d7a) (w 0x1b7c22183f5001a 0x443ec80150e96 0x1d2a02bc00d000e 0x55e3a980151482))) (q (q (w 0x28ba09ec3f50279 0x1a0c10083a108ba 0x1a3420d85850387 0x1d4c0ab8665027a) (w 0x1c00880570d22 0x15e1be81e9001a 0x123c348841b0385 0x7a400680070022)) (q (w 0x1f6402b837d0b0a 0x70e00680070022 0xa8c34183a70401 0x7761be841b03d2) (w 0x1a440ee89f50fb1 0x440e18589091e 0x15c245800d000e 0x70e16a85aa80af)))) (q (q (q (w 0x26242a28a350e95 0x14d431588571172 0x5640aa84710c82 0x1c008866507ea) (w 0x15e02b873b001a 0x1f620eec2d90a49 0x7a60068011000e 0x1ea02bc15700ad)) (q (w 0x55400a874b0a1e 0x13d20aac1e302b2 0x16820abc4f706ca 0x11a42cd415988ee) (w 0x1cdc0aa81e883c7 0x16cc436405780ae 0x161c51e869e83d3 0x27c439d83330b26))) (q (q (w 0x14d40aa86670b66 0x4433280570e86 0x1d2a0aac00d000e 0x1c8400a80fd0a22) (w 0x55602b874302aa 0x44006800700a5 0x16cc0aa897f00a7 0x157a02bc0570e86)) (q (w 0x55629a85470b22 0x132a02bc05704ed 0x16dc26542c78902 0x1c02b87d886b3) (w 0x1c32003c00d0022 0x2514069800d824e 0x1c1cf83a50756 0xd961bf84dc80af)))))))) (q (q (q (q (q (q (q (w 0x1a4c57b860f1741 0xe7c4a2805701b2 0x122c00383ab074a 0x235202bc007180a) (w 0xeac4a2805705a6 0x110c003839f074a 0xd9e5ae85d680af 0x36446a82db0d25)) (q (w 0x15521d0c6970886 0x113628184ff0446 0x117612b8819176d 0x1a5a2a8c96f0b79) (w 0x23242d6456381b2 0x16cc24584c90d3e 0x2b04194832708a6 0xe7c1d583a500ae))) (q (q (w 0x158c34983a1000e 0x1a54212865880af 0x23b43a88a410a2e 0x1a7c2c384770b2a) (w 0x1ab44b788370882 0x1a4c1d085ad0d6a 0xe9402b8ac90ac6 0x15e00383ab073e)) (q (w 0x1c02b848b1809 0x143c58a40578fb2 0x14542c188128743 0xc9419587d9084b) (w 0x1992220c007073e 0xeac0868441125e 0x1106003839f074a 0x146c1ca80730d2d)))) (q (q (q (w 0xc9422086590eba 0xe941d5810d064e 0x1a5a220c007073e 0x6c34685639422) (w 0xca419285bd8c76 0xe941d5805715da 0x110434f8007073e 0xca419285628c13)) (q (w 0x2aa41d086948ac7 0xa04476869b118e 0x19943048659064e 0xeac086875d084a) (w 0x1c192839f074a 0x2c0c2c0462b8656 0x1094315869304ae 0xca4192832b0eba))) (q (q (w 0xe7c1d283ab021a 0x1824220869f000e 0x10dc23e868c821b 0x1c192832908ce) (w 0x161c3ec410d821a 0x436220869f021a 0x204a212c5110899 0x97c2de44418a2e)) (q (w 0x15c57683250652 0x1c1d5839f074a 0x8040f28b708b7b 0x1c2b141e58542) (w 0xeac2de81e48543 0x1c19482570b02 0x1d420f2c5870656 0x158e299853512be))))) (q (q (q (q (w 0x113410085091415 0xcac12b858103ca 0x16f42c38329064e 0x79600383a50756) (w 0x1994207847d129d 0xc9c1958b150a12 0xc942b185bd03ca 0x15c57682a10d1a)) (q (w 0x1c1d5839f074a 0x63c4e84201821a 0x79434982010d2a 0x16f432c82a10d1a) (w 0xe7c1d2805715da 0x79608680070756 0x2bb40f289e30d3d 0xeac1cf83a500ae))) (q (q (w 0x19043214201800e 0x9942ce42a187ea 0x20ac41b81eb09c6 0x1a52132c33310e2) (w 0x14444de4425884a 0x231c15e8b2e8ac7 0xe9402b8aed1786 0x1a7c00383ab073e)) (q (w 0x1104332810d03ca 0xe7c100868d0b0a 0x10941958007064a 0x1c1d283270656) (w 0x1a9c5e8869a884b 0x142434a85470b3e 0xaf43d287511026 0x10dc0fd8467014a)))) (q (q (q (w 0x2bb419483250656 0xeac1cf83a500ae 0x16140f2869f000e 0x109432c82010d1a) (w 0x151c3a04057821a 0xcae23385c28403 0x2cb202bc0570fb1 0x128459643ab894a)) (q (w 0x23b442a8560884b 0x2f421e44418a6a 0xafc23685f28b7b 0x2ec34845c3855a) (w 0x35434845f3816a 0x2fc5b746098196 0x19402e86908c57 0x17c03386908c63))) (q (q (w 0x190e41b85a08c77 0x193e2d0885f1559 0xdae287836b0721 0x9d41e1861b03f5) (w 0x106413643918b0e 0xaf4231441991ba 0x16141a88a1088c7 0xafc2378c0086a3)) (q (w 0x187421e461b855a 0x19660c7899a8c3b 0xea2fbc0350bed 0xd6c492403b846e) (w 0x29f42fb4665831e 0x2ea2333c0bd004e 0x106c0fd4671846e 0xd401881fa8d07)))))) (q (q (q (q (q (w 0x146c4de41fb8836 0x1a3611583188d0f 0xf9e27f83e708a5 0x13fe20f858d1631) (w 0xc0615b81310601 0x1a4e2c184d71815 0x12e0e9804b042d 0x244210bc3450b79)) (q (w 0xd1c2ad83990806 0x1a4420837a8ab7 0x9345da45bd8006 0x3ea35ec2b7059e) (w 0x3ee5c4843d0986 0xe3c04f861d0c51 0x130c5b180f1064a 0x10e204fc43b1422))) (q (q (w 0x18a45b18b610986 0x15fc20f83291322 0x2ecc07d409f813e 0x193a04fc09f0cce) (w 0x2c3c2f840fb856e 0xe3e24789468653 0x221f0c3e10815 0xdaa1b4c88d06d2)) (q (w 0x2fa4226839d07c6 0x102e4f9877286d7 0x14d435688371759 0x15b2333c7810c9f) (w 0xb3c0d6456d8692 0x5545338a2c8e03 0xb244f7859c8e37 0x8ac18c8317054a)))) (q (q (q (w 0x26d238dc5350e36 0x2d3c44547218262 0x3443b84737856e 0x2d9c3c140ff81fe) (w 0x1de428a850f0f02 0x4ec266848b01fe 0x1e142cb801b0eaa 0x110207fc0d30efa)) (q (w 0x1e04360898f0472 0xfa428a84070a1e 0x6c5e3851e8883 0x243c3c0473b8f0a) (w 0x11043bc873b0a12 0x165c00d8755081e 0x3fc069877d0f0a 0x3fc4f8877a81ff))) (q (q (w 0x110615b819481ff 0x1c02321c6430d01 0x23aa39dc237056e 0x1d062a3818f15b6) (w 0x19e43a083870ea9 0x177c35a896f0d5e 0x2f1c2d98773059e 0xadc0d647418b06)) (q (w 0x25623a6c2370e8f 0x1df23a6c74d05a6 0x1d343aa475181b2 0x1d043b885950a2e) (w 0x2f1c2d987730b06 0x1d0452087828e83 0x1df44e987048e83 0x1a6c06c80d1108e))))) (q (q (q (q (w 0xadc0ca859d0ee2 0x1d043c08535046e 0x1dc41668a8e8e9b 0x1df406980d90e0a) (w 0xc45df42cd955e 0x8ac11d81d70d82 0x1864166475d80ce 0x1d7429a859d0d4e)) (q (w 0x1e043a68755056e 0x1dec07e87730e82 0x2a6a166c5950b0a 0x2dec555474d8476) (w 0x3c401580968ebb 0x1a843368bf88fcf 0x2f42d0877b1083 0x50c3c180f1056e))) (q (q (w 0x1d54360851100ce 0xb3429a82370476 0x16922d0c7410f02 0x2f43bd82b712ca) (w 0x1b022d2c781014a 0x1684078806514c2 0x1e0429a85a50ef2 0x1f522d0c74108ce)) (q (w 0x50c36082b70c86 0x1d043c085350b42 0xc022d0c77908ce 0xa7417745a5930a) (w 0x8ac18c8317152a 0x190e23380d914a6 0x1df442ac40f129d 0x1de4205877b0c86)))) (q (q (q (w 0x1e0429a846701fe 0x16cc26683e90e82 0x12bc2d088bf0ee6 0x102c42a877a8c87) (w 0x1d043c085350efa 0x223642488ec90ab 0x3643b888c584fe 0x1c14321848b10aa)) (q (w 0x16843b985b301fe 0x119c3a087810ef2 0x48c07d88be8b43 0x8dc15b815481f7) (w 0x1c6a321c7410f02 0x3ec32187730b66 0x146c3aa8467095e 0x168429a850f0f06))) (q (q (w 0x3ee3a08781059a 0x14d44c78b1f0a55 0x2c243aa87830ef6 0x1e04166851b0a1e) (w 0x2562295c0fb0e82 0x654333877113a6 0x8dc15b841b0efa 0x1e042c2840b1712)) (q (w 0x1a822d0c74101f6 0x190e47683818702 0x14d429589650ef2 0x1dec23e87410f02) (w 0xc4c5fc45a18b42 0x1dc43bd82cf0627 0xd543be80d917c6 0x1dcc1798abf1786))))))) (q (q (q (q (q (q (w 0x14ac3bc80fb171e 0x1e0c3a087810a6a 0x16843aa82cd0a22 0x1b040a187e681f7) (w 0x272c1f483f90456 0x1e0c07d848b1596 0x16843aa851100ce 0xb343a087810a6a)) (q (w 0x1c1207dc52b0ef2 0x2a8c3b842cd918a 0x3fc166452b81f6 0x14ac39b87730b66) (w 0xb363a087810916 0x102c2d0c64f1115 0x1d043c0847d0ef6 0xb3629582cd0916))) (q (q (w 0x1692205c54d10b9 0x8ec29a82b708fa 0x132c3b981430d82 0xb343a08781171e) (w 0x8ec2d2452b8ef6 0x22fc0a186c1056e 0x1d043c08535095e 0x2a7c3a882ee8b4b)) (q (w 0x211c1648a95053a 0x8ac34d83170632 0x1e0429a8a5311da 0xfa43a080ff0e0a) (w 0x3fe16685a5099a 0x1dcc28882370ea9 0x294c45c80ff0f06 0x165c2d284cd07d2)))) (q (q (q (w 0x14d42958467059a 0x3fe4f887410f02 0xb3606b80cd0d3d 0x1dc4382849d0b41) (w 0xb343be8aa30706 0x3ec07f85b30ee6 0x231207dc7410f02 0x2c444f640ff892a)) (q (w 0x3ec37142ef8c3e 0x30122d0c77f0a57 0x115a2d2c0e301ba 0x234222bc96f0cf2) (w 0xd94173461f85a6 0x1a6c35088c70cda 0x211c181436589a6 0x4f425987810cb6))) (q (q (w 0x1e02327c3f508e2 0x20dc42388ed0606 0xeb4181c65d0cb6 0x1a7e29a8aca8ccf) (w 0x1dea333c4770ccd 0x231423384711612 0x3643828771092a 0x2d643c080d3059a)) (q (w 0xc0c25b42cd8ef2 0x504360847707f6 0xfec47347418246 0x4a41c187048ea3) (w 0x90a1c1c77b017a 0xe4c04a8091067e 0x4341f4804d008a 0x1dec1c180bd096e))))) (q (q (q (q (w 0x2ef407880a513ce 0xc0c3a886c117fe 0xb343be848f0e82 0x1e0a086c4770ef2) (w 0x90e1aa836f157e 0x263c28d8b1f0ea9 0x2f9c50b85950f06 0x14d434d88c70486)) (q (w 0x12ca166cb590f02 0x6321c1c4711232 0x14543bc46c184a6 0xfd432f47418f02) (w 0x1ad422b86ae8cbf 0xb344d044578b56 0x14942cd88b9059b 0x1dd4245848d0926))) (q (q (w 0x1f9e22b82d905aa 0x1e045ac86fb0ef1 0x63c3f3830316ce 0x434371430388ee) (w 0xc0c3be89ab021b 0xc0e279898f0f12 0x20dc20d890111d9 0xa1c24786030efa)) (q (w 0x175c2c28253107e 0x25940af877b112a 0x14d426e84df065a 0x1e0419887850eea) (w 0xa640f942538ef2 0x1a0435188ed1466 0x20ac337896f0bda 0x1e143ba82530ce6)))) (q (q (q (w 0x7ce2a687810a6a 0x57e0af82311225 0x94e2d389151129 0x1dec233841b1715) (w 0x20dc32085a511da 0x122c24786030efa 0x1c14129883f050e 0x1dd40f985691276)) (q (w 0x153c2a687250f0a 0x14d43bc83f502be 0x123441d415f8f02 0x1e0429a815f08d2) (w 0x1e0c520877907ea 0x16520afc7890606 0xe220f9c4fd0ae2 0x166c52986a1036a))) (q (q (w 0x29043c0853508ee 0x143c3bc83f502be 0xc0c3c1854503e6 0x27920dac3550f12) (w 0x15ec4e2848b091e 0xfd40c381b50a0e 0x7cc287877902be 0x29043c085450a6a)) (q (w 0x57e3c483030f06 0x15720daca4112e5 0x1dec20b877907ea 0x20dc342859b08e2) (w 0x1e240da86ad0d62 0x23b4166885684a7 0x16a43be848b08ee 0x57c0da8253131a)))))) (q (q (q (q (q (w 0xc0c3c18a410f02 0x364371415f8f12 0x94e327877a836b 0x57e0af81b50ee1) (w 0x263c4d58b670e81 0x4320dac48f0f06 0x436247878904a6 0x6d428786670ef1)) (q (w 0x123c08685850b2a 0x4363c4815f0efa 0x231c3bc824306d5 0x215c3be869b07ea) (w 0x1dec238801b11da 0x7cc2b885850a8a 0x14d43c283850a22 0xbbc0ab415f8f02))) (q (q (w 0x90e4638847036b 0x1a6c1b283f307de 0x11c400d88ed10ae 0x134c29a87850eea) (w 0x1e0c4c789c304a7 0x4343aa878102be 0x3741d242878f12 0x2e8c15187051712)) (q (w 0x122c24a84670836 0x26ac56588570efa 0xa1c28d877907ea 0x263c129877b0b0a) (w 0x1e0429a815f0f06 0x4343aa87890e4a 0x4343aa87890bc6 0x57e420859a821b)))) (q (q (q (w 0x1592129c2a5071d 0x159c57d42878462 0xb3628785968533 0x4363c4810d0b41) (w 0x22b2177ca7f0b59 0xd5427a4303892a 0xe26206856708a6 0x135c28582230a05)) (q (w 0x88e12e855506de 0xe4a12ec06916ad 0xe7431943ef868a 0x124c1f584b28a0f) (w 0x124e24e88c487d7 0x18522aac0bd152d 0x2fdc3404565817a 0x1696450855c8b43))) (q (q (w 0x1e2408680fb0e79 0x185641583dc81f7 0x2f8c5d18099064d 0x3ee07d86e28c67) (w 0x542320c585086d 0x193e20d8b8b0c66 0x16862a385a10abd 0xccc29a85c903d5)) (q (w 0x2afa2e4c82b10e2 0x16fa333ca29113e 0x167c24d852f0776 0x22c42d485ab0b3a) (w 0x17d42e888470d4e 0xa740fc82188b7f 0x86609a864a83f3 0x5f4274820712d5))))) (q (q (q (q (w 0x2f04285858b09ae 0xa762c584d702fa 0x160414f809915ad 0x162c12b84d70142) (w 0x9f405c829c853f 0x7b40be84e9040e 0x162c12b84d7034a 0x69614f8011000a)) (q (w 0x5f4274820704f9 0x29c40f6417d8b16 0x694280809902fa 0x95c26b8011053e) (w 0x19240b68a6e82fb 0x140a0d2c58b0302 0x135c0d4c1a9009a 0xc9c1d2844c840f))) (q (q (w 0x6940be84d7040e 0x696003825709ae 0x81e27689a50649 0x162c103818100ad) (w 0x1c0be84d70352 0xd2c277417d834a 0x25e20d2c58b0302 0x6a62c582df1032)) (q (w 0x1e3a103c0d500ad 0x1bf40be8509115e 0x1df20bec17d0a12 0x118a13ec7eb12fa) (w 0x25f43c4429d881e 0x2f41d2429f8fee 0x2e45dd434b816e 0x118e3df8710874b)))) (q (q (q (w 0x60413c825b00ad 0xbe2281c2750b16 0x160616782b7132e 0x22a2304c0d90c11) (w 0x2fc1d246498b1a 0x192e2c58bda874b 0x6a2210c4210849 0xdd41f341a985c6)) (q (w 0xf9e26b841486eb 0x2e521a8c0bf06a1 0x1ac2ad44158b12 0x1e60928078884b) (w 0x15a15cc31f0571 0x11dc426431f8012 0x1bee3e5880e8ab7 0x6e2382c2df0529))) (q (q (w 0x2ec0a4420f841e 0x1d064df88608e4b 0x1d5606680d70d31 0x182a3b8c0bb04e9) (w 0xa9c42e460b831e 0x1a1451988ed079e 0x1ab43588233106e 0x2a0c3da8193145a)) (q (w 0x254c06c80d30f22 0x26e428b87e112c2 0x1ee43f2801b0fba 0x1f8c2a385b30f4e) (w 0x1f6c3bc8587070a 0xcec3da81968eeb 0x8bc119803d108e 0x22440aa89530d36))))))))) (q (q (q (q (q (q (q (q (w 0x2e7c15b87e11466 0x1f8c2a38775017e 0x1e9c3f281b1070a 0x1dd63bc85870b66) (w 0x1e062d982b70f4d 0xb4c3c1c0d10e1d 0x1a9c3c8861905f2 0x1f844b0859d032a)) (q (w 0x22bc2f047859482 0xb4c3c887e10e1e 0x1f8c0d6870102aa 0x1d7c11b87810f0a) (w 0x1de42d987a70eea 0x6b63bc85870b26 0x1dd63c589530f31 0x84e109821509f5))) (q (q (w 0x7aa10ac4a3058d 0x50c4b841eb881e 0x1d762a3875c858f 0x1de60c7854708ad) (w 0x221a1bbc3770899 0x120418d4781916a 0x1f240e84785883a 0x2a23dcc1770e92)) (q (w 0x113458a839d0006 0x8e402d40a989ae 0x171a02dc1bb0372 0x16e443641b982c2) (w 0xd442bf89208377 0x21621a8c4171482 0x2eca2e3c41d0902 0x163405f8555004e)))) (q (q (q (w 0x1f9e2b98bb28f93 0x10b4208841305d5 0x59448542eb8866 0x1dea0b2c5670662) (w 0x8ec18040fb81f6 0x1e7c31385a88603 0xb2c41b88ab108e 0x2334340867f05a2)) (q (w 0x167217ec40f05fa 0xcc615382cb11d2 0x175c31085bb0421 0x13da108c3b10be2) (w 0x3ea1d8c54b0316 0x11e44a740fb88e2 0x11f42c044118a7a 0x10ce23e89988827))) (q (q (w 0x3ee29580fb0efd 0xa84245835517cd 0x4bc449453d827a 0x34c4e0454b831e) (w 0x3ec08687730dc6 0x250a07dc52b0efe 0x11dc30b44b5896a 0x2ada2c0c135056e)) (q (w 0x19942b4856b10d6 0x3ec1c7877c8ad7 0x4343b982b7026a 0x3ee295877f08ee) (w 0x24a2086c48f0431 0x14ae164821988ee 0xa1a07dc0fb0f11 0x22ec46a42878a76))))) (q (q (q (q (w 0x185e09c810f0b77 0x188612d80b5176d 0x11c449980cf0e25 0x1f743fc83f50fd6) (w 0x1745278a8d0f2a 0xc0c3ca46e38282 0x1dce46a86090252 0x1cfc45d86e908ce)) (q (w 0x12541c1477b8282 0x1a4431082a511aa 0x1dec3f581411176 0x1fe43ee83f50dc6) (w 0xb244b189288c43 0x4a405f87eb08e6 0x27dc3fc86170e26 0xfa450344738b0e))) (q (q (w 0x4a446283030ff6 0x185c3898963009a 0x1e543fc862108ee 0x11cc4138a8d0b66) (w 0x1a4439f81410c62 0x1822239c0b50176 0x161421d4617915e 0x25bc2f6820e8c43)) (q (w 0x2c45cd41898312 0x1b8e40c80fa841f 0x25a23a4c74901f5 0x63c22b477b876e) (w 0x3a3bfc2cf0efb 0x175a1d5c4210756 0x16b42d583d908f6 0x95612a86c08f13)))) (q (q (q (w 0x23d2360c2570c51 0x2d4a41dc24d02c6 0x15a41fc49505b6 0x213606788418192) (w 0x95c18680ef176d 0x2d402b40ef8992 0x16cc166485596da 0x149c2fc897a90d7)) (q (w 0x221e126829c8bf3 0x1d8a448c5330b45 0x15c40794893853a 0x22862478bec81e7) (w 0x225a454cb810f29 0x35c02b48978906 0x2cec456c0cd1157 0x22d6039832e9163))) (q (q (w 0x22fe07380df00ad 0x15a212c5190849 0x2f2c34b48c98196 0x239e4ea80fa91bb) (w 0x1dc2335c4950cd5 0x103c3fd417b82f6 0x11c41fa813d10e6 0x13a41a4854290e7)) (q (w 0x142426b85830d26 0x2a2480c18311d3 0x247c59481ab15fe 0x135c2c1804f07ce) (w 0x125438340a98a12 0x242e356898c8357 0x202c1a683c712bd 0xf1e28484d70caa)))))) (q (q (q (q (q (w 0x102232ac5430491 0x20a44c6440987c6 0xe7400183769017 0x1a4c40982030306) (w 0x142426b858312be 0x9241e286548407 0x21ec113850086ef 0x14441c285710bf6)) (q (w 0x27f438842278342 0x1132409c7170e1e 0x1e541ba853d12ae 0x23b434d8847131a) (w 0x13f43c984710a8a 0x15c42b985850f2e 0x144446785950b66 0xdd61138a410f32))) (q (q (w 0x103422941bb8376 0x4f448783550916 0x1e54150c4710542 0x1e740dd8791069e) (w 0x89c3cb8a410f32 0x6ec2b187928377 0x4c43c641bb844e 0x101c2b086c30b4e)) (q (w 0xe6423e822b07d2 0x113c0188033157a 0x1c1c09d85e11286 0x20bc423868513a6) (w 0x28cc207869b0d46 0xd541b782b30f2a 0x15c43c9836b01f6 0xe144de89b900e6)))) (q (q (q (w 0x1e6428885350dca 0x89c1ba878b1482 0x11f451243858376 0x1b0c37282c7014a) (w 0x19b434284dd0faa 0x259c51986a10d46 0x3ec3c985350566 0x14442ca85870b0a)) (q (w 0xe1452087990f22 0x89c1ba878b0376 0x89e49780fa8377 0x242a079c0f3142d) (w 0x143c0f9854515a2 0x103c238890f0f22 0x1e421baca410f32 0x2d042c38a1712a2))) (q (q (w 0xe165208799081e 0x1a94198879f10b9 0x191c11b842b0f0e 0x1e2c32686810d5a) (w 0x16cc2e481eb121e 0x26c50b85930f22 0x1e6429a840f0f3a 0x11361ba87971482)) (q (w 0x1e2c0f5886b0f21 0x161c07d8b85063a 0xdd43cb8385089a 0x1e640dd87570a6a) (w 0x2cf447643759482 0xe163cc853508fa 0x19b417c8a0d12ed 0x23b435386a10c32))))) (q (q (q (q (w 0x1e2c169823708fa 0x2943cc875713f2 0x1c1c1c28b41070a 0x3cc4b386e501a6) (w 0x29040dd83750f2a 0xbe4150879685f3 0xdd43ca80f30f22 0xbe652087990376)) (q (w 0x48c25b89a90cb9 0x2f45c580f108ce 0x35c0668bcb0aaa 0xfd42c28a410f32) (w 0x106c20b87910f2e 0x34c0d582f90f26 0xfd447741ab8f2e 0x6ac4e4879486eb))) (q (q (w 0x1e443cb8a410f32 0x6ae17c8793082e 0x1b921c2c6a91319 0x228c04f41ab8356) (w 0x1e2c5c280fb0dca 0x6ac4f885950b66 0x1d5c17c87930b0a 0x6ec0038a410f32)) (q (w 0x27e05f809e8357 0x130c529821b1521 0xb42fb84670982 0x16644c8873316da) (w 0x132412b85850a6a 0x301c36d421b93f2 0xe9407380e10de2 0x13242ca809f0436)))) (q (q (q (w 0x1b8411b80070b0a 0x16142648595013e 0x165404f86e7000e 0x290426489f9082e) (w 0x16140d581bb000e 0xbe649787588437 0x3c2226c9f10b66 0xe415744fd9542)) (q (w 0x50c27e80a50fa6 0x1a143ea842b0d7e 0x28cc35386a30ba2 0x1dac37084170ebe) (w 0x3ec2268b850566 0x46c0dd81ab0436 0x1a942ce40398a6a 0x3640d5421b8c8e))) (q (q (w 0x274c0688702855f 0x1d8c519869b108e 0x2e140d581bb055e 0x6ec5c286e10566) (w 0x11364fe81ac8857 0xa9422689fd0dd9 0xa442cc827902b6 0x113607d82570b0e)) (q (w 0x137227ec0bb0c11 0x1a8423e866d144a 0x1bb419983a9056e 0x161c50b853509fa) (w 0x11ac5ef453d814a 0xf6c208821b0a9e 0x7ac19882fd121e 0x1b8437686f9046e))))))) (q (q (q (q (q (q (w 0xbf620785350236 0xbf405d80b5040d 0x285c22680a50a7a 0x6ec21580fb0b0e) (w 0xbf60d580390522 0x97c4fc83b90899 0x1e9c18e81ea8773 0x299454f43db8eb2)) (q (w 0xc7410d8703054a 0x103c13281eb0d5a 0x1ab453285ac83d7 0x1e9421f849d054a) (w 0x3440f5875f0e1e 0x14d41ed81450b66 0xa441dc80fb0162 0x6ac01c82fd0376))) (q (q (w 0x26e4113875883d7 0x6ec0f5850f10d6 0x25b43c041eb85fa 0x1bb407d833302c6) (w 0x1b84373886b13f2 0x103c17e81bb03d6 0x7ae0d580390522 0x7ac37380d90f55)) (q (w 0x70210dc1ab05fa 0xc642f686cf0456 0x25dc152867310fa 0x1f7455889fd0666) (w 0x7060a280d90ec6 0x7043708b6b0dd9 0x16cc43589f901f6 0xe414881eb0436)))) (q (q (q (w 0x6ac0038a410a6a 0x278c3fd40398376 0x27c407d829101b2 0x70637a85b313f2) (w 0x1c5a0f5c1270eed 0x36406887fb180e 0x1ebc11b8a410356 0xe437a87670382)) (q (w 0xe60dd81ab1482 0x166413c815b1549 0x1ea20e0c2570b0e 0x86e3d787a713fa) (w 0xdaa114c2e30451 0x1f82132c50f06de 0x15c413242e3970a 0xa8437a42fd942e))) (q (q (w 0x280419982988633 0x11c417e86ed0b36 0xa6637a8535084e 0x197424a8129096d) (w 0x1bb423383f50b96 0xa4420b841b1716 0x22fc37a85350532 0xa660d58a4101b2)) (q (w 0x6ac14c80e50db5 0x105c17e4299855e 0x195c114881885fb 0x5044dd43b984ae) (w 0x3540688057008e 0x121c1df83c90d96 0x107c20e87cd0e4e 0x197421e84390ea2))))) (q (q (q (q (w 0x28ec2e582c9065a 0x58c15e847716a6 0x2412023c5850a6a 0xa442478047017a) (w 0x123c41240478dda 0xf6e568864d0793 0x1e9a023c7dd008e 0x11e3f0804705c6)) (q (w 0x6ac14880390e79 0x32c032805685c7 0x1fea208c0f116c6 0x2d241fa87af1112) (w 0xe414c804705c6 0x1bfa171ca410356 0x14d4608442b8246 0x123c0998bec889b))) (q (q (w 0x23e40a7865c88d7 0xe0c1ae8263075a 0x103c2e9887308e2 0x53e3fd848f07ea) (w 0x2dc469805d00ad 0x53c1488411017a 0x13cc23586d30282 0x24bc3fd86f50236)) (q (w 0x6ac520804705c6 0xdaa023c2990072 0x174c1aa8a170ae2 0x105c28787fb0fde) (w 0x105c1ed8290829f 0x6ac14c8047029e 0x159c54942e39482 0x1a84442866d09be)))) (q (q (q (w 0x1fac29a847111da 0x53c0b1841705c6 0x11e5208299008e 0xfd429a89b31389) (w 0x1d9c14c84170ebe 0x53e0dd8a41008e 0x29c4287891f06d5 0x285c0f985710aea)) (q (w 0x103c500875f0a1e 0x1d9c3b1814f0ec2 0x6ac0dd8a41008e 0x1cf414840478532) (w 0x2ec2cc815b1656 0x35442a875f0772 0x95c2c38007142e 0x2a320a7c6e10ece))) (q (q (w 0x2e402b848f0a56 0x95c2c383b916da 0x198412386e685c7 0x14d424784b905c6) (w 0x1c37686f507ea 0xee439e4247882e 0x161c00380d510aa 0x23c0ce42e384ae)) (q (w 0x7dc01f8045158a 0x2c2c2ab8057005a 0x8a45b688190172 0x48c12b85870772) (w 0x7dc09a86e683ef 0x53c00382e3048e 0xee42f386f083ef 0x7de00381f70e7a)))))) (q (q (q (q (q (w 0xee45b684fd0de1 0x21fa123c2570b0e 0xfd43898963025e 0x9e43ee82a501a2) (w 0x8dc37884fd142e 0x95c2c382470f56 0x86c5368812848f 0xa942cc815b01a2)) (q (w 0x215432b80bb08e2 0x161c50b80d502e2 0x53c0fb824704ae 0x143c376421b800e) (w 0x123c2dc813d1272 0x91c10d86f50522 0x86e003814f03ee 0x2db405285590521))) (q (q (w 0x7dc123821b0772 0x53c12b8587000e 0x290414c804701f6 0x11e01c81ab0376) (w 0x21540b880bb0381 0x1f7c37980d50e7a 0xbc42dc89390a1e 0x53e12b8587100a)) (q (w 0x70623e840f0bdd 0x14d402b80b90522 0xae20fbc0a5100a 0x20ac4818977066e) (w 0x2a7c24e86ad0d5e 0x2a3407082c90e2a 0xee4404880503ee 0x20642ab815b08ba)))) (q (q (q (w 0x7de00382570452 0x1f7c20b81c10fd9 0x8a422e80a503ee 0x1c29a814f0f5a) (w 0x53e3fc8257100a 0x53e0a780d90de5 0x7064028b790ec9 0xaf459c864d089d)) (q (w 0xd5438a840f093a 0x9941b580d10ff2 0x1f7c2878a170ae2 0x53c07d84270382) (w 0xae20e0c6f3100a 0xcdc0688715093a 0x1934350866d12ee 0x1fe415e8b391466))) (q (q (w 0x1d940b18809055e 0x1f7c402814f01f6 0x6ac0e087ed082e 0x11c01c8a410376) (w 0x6ae4978764829f 0xe4023814f0de5 0x11e16981be8073 0x19bc1c5805502c9)) (q (w 0x3ea0a7c3330c5e 0xddc10141659372 0xe414080a903b6 0x6ee28484d70b06) (w 0x6fe2c287e70875 0x2b9c0e0c5db12ed 0x1c8c07d41f782c6 0x1c9c18689948407))))) (q (q (q (q (w 0xf2210dc5b304ea 0x1bba123c69b105e 0xb1c36642658ac6 0x10bc0ca80a50476) (w 0xe416782f10b72 0x9944de8a410fde 0x14442cb85110566 0x99456a80fa84cb)) (q (w 0xa6647d84e084cb 0x211c4c6854503e5 0x2b5407d88e30d36 0x1ea407e87ed0fd6) (w 0x215a157c51104ca 0x151429a87db07ea 0x29040f987ef05fa 0x3f43f68477055e))) (q (q (w 0x26f413285110f52 0x3f43fc41f38a22 0x9b426d8a2484cb 0x1a9c34d85d10d16) (w 0x11f405882bd0b3e 0xae607d824d055f 0xa5a171c2cf085d 0x1a9c34d896f105e)) (q (w 0x9344be81f2852f 0x7ce01c8ad501f6 0xbf616d8603051d 0x23b219bc47d1351) (w 0x2cd438a435d91b6 0x19b426e856901a6 0x26a430188ed0d42 0x290440285350072)))) (q (q (q (w 0x3cc40287df0666 0xdde52080390502 0x144152868d1749 0x17b42e880f10116) (w 0x25dc0fb8673014a 0x2de407d438b82c6 0xaac3c443b993f2 0x17e42cf84990a72)) (q (w 0x26c16d827f0b36 0x1ad4353824d0502 0x204438b82db0f76 0x139c35342ab849a) (w 0xee438788ed05b6 0x3ec0698a410556 0x168a155c03913f2 0x93415587670a6a))) (q (q (w 0x3cc1bb89f901f6 0x29040f980390502 0x1a3c27842ab88fa 0x6344d6865300aa) (w 0x17b42e8852705ea 0x138c05580b30ce6 0xa0404d853503ee 0x1560b18333049a)) (q (w 0x3ec3768b790de9 0x16cc4fc886b12fe 0x7cc15586e10de6 0x6364a888048167) (w 0x1f7c28789b90571 0x1fe42078039031a 0x290440285350166 0xaae199838a831b)))))))) (q (q (q (q (q (q (w 0x2b0c29382f514a1 0x19cc4b785d10312 0xa0404d893d03ee 0x6260b1824d0a6a) (w 0x2ac214829711d9 0x1f940c4897509e6 0x9340a282ab0fba 0x16cc2c9858701f6)) (q (w 0x2ae26c886b0072 0x119c5c7848b0891 0x10fc326840f085a 0xaac3ee80ab063a) (w 0x3ec126886b0a6a 0xe42d985930b0e 0x3ec1268893028a 0xe42d985930b0e))) (q (q (w 0x1b8402a86ec8157 0x161c07d80ab0df2 0x2cc01c886b0b26 0x1560f9818d0b66) (w 0x3ea055c4c901f5 0x1fec2c98587110e 0x16cc059803912fe 0x1fb202ac055031a)) (q (w 0x89a059c0fd137a 0x164c3b087ef0b0e 0x7cc2d9850913e2 0x1a0c09c8a76831b) (w 0x2fc3e4872301e2 0x27c40d580fb06a2 0x63437987ed100a 0xa0402a80b30a12)))) (q (q (q (w 0xe202ac1f30072 0x1b8437a82370882 0x23fc47440b383e6 0x13c28081db030e) (w 0x211c2f485ab0a8a 0x135c140860f0c26 0xb3c49680390a12 0x1b9c01c82370166)) (q (w 0xe2059c1f30dc2 0x8dc05986ef0826 0x15437381f30dc2 0xa2412a828c8167) (w 0x18b20c6c2810136 0x2b0420286c50a6a 0x132c26783090946 0x6ac233890e8357))) (q (q (w 0x1ebc09d87a7127e 0x6ae166840f12fe 0x1d640d589f10f51 0x3ec04f89b88357) (w 0xf1c52141f78b0a 0x7dc3ac892f0f5e 0x189c48d836a83ef 0x20bc345833909a2)) (q (w 0x1e944ed81890576 0x103c140809b09b2 0x62601c824d0a1e 0x60c1d0839d0b79) (w 0x195420183410d26 0x135c05481db034e 0x3ec0c487af0b06 0xe4140850f1372))))) (q (q (q (q (w 0x1ea43d587590f66 0x14244dc81ba8313 0x69c4a887ae834f 0x1ea420781890f4e) (w 0x34c3d581ab03ee 0xb6416d87ad0e12 0x62601c82cf05aa 0x69e18084f90fa9)) (q (w 0x15413b81f30311 0xadc3d641898166 0x25fc40241ab80aa 0x8dc2dc81ab032a) (w 0x1eb401c81f30eca 0x9340d941ab80aa 0x6ee55380fa8367 0x1fba0fbc2370825))) (q (q (w 0x95611b81f70882 0xccc1d4847d0701 0x1d9c3b0828d8a6a 0x285c04f81ad04aa) (w 0x97c2c389b90992 0x7cc02a82770072 0x95605981ab1482 0x28cc353896f1299)) (q (w 0x8dc35542978566 0x3ec15982970ece 0x7cc01c8a4104aa 0x1540f982f904ab) (w 0x76c4488248852f 0x97c14084270152 0x135c2c18039049a 0x151457040a98a12)))) (q (q (q (w 0x76c1f3804f030e 0x2a43d483c71202 0xa5c3d784d70a12 0x97c0c480390502) (w 0x15405981f304aa 0xccc29a8642809f 0x1e9c14687a88153 0x290450b809f0f5e)) (q (w 0x3ec2c389b90992 0x2cc0d58277009e 0x13e0f9805504aa 0x1eba02ac24d11e9) (w 0x132407d897f1076 0x7cc3ac84af0b72 0x1fba04fc039009e 0x1132059c7e111e6))) (q (q (w 0x6260a086b90472 0x113411c85bb0d71 0xfd449780fb0312 0x34c22187030e1e) (w 0x7cc01c828101e6 0x2dc02b4189809e 0x92623b804e8357 0x27c41a8872314b9)) (q (w 0x125412488c484ab 0x62602780390312 0x2cc124c0d30e2d 0x20fc38b40b3884e) (w 0x1fbc12a80fb01a6 0x3cc02781890166 0xe452081f30502 0x125416d8baa8167)))))) (q (q (q (q (q (w 0x10345a283ac8313 0x9562b2855508ce 0x166c1ec814f0d45 0x14d409e8a010336) (w 0x13a09ec3f508e2 0x53e52087e107b6 0x3c20cdc83b0ebd 0x3ec44e83510f92)) (q (w 0x13c01c81390336 0x1f6c52081f30fc2 0x53e05987dd029e 0x1f840a789dd0e1d) (w 0x2cc02780390fba 0x30243b0414f9482 0x1d8c49787fa8337 0xdac1aa819b0ba6))) (q (q (w 0x285c4dc857101f6 0x7cc0a7850f137a 0x53e52080b3009e 0x1d8c3ff813d0ff5) (w 0x13c0f98039172e 0x66e0a78a410166 0x53c29a8375009d 0x1d14078428d813e)) (q (w 0x2fc35d80030f92 0x290401c828106a2 0x93455888f4852f 0xa343f5829701f6) (w 0x290405981f30072 0x53c027819b06fa 0x9545d8428d813e 0x95624780f116c6)))) (q (q (q (w 0x2f405b80cf00ad 0x1c5c09c8255052f 0x1fbc3fd85850f7e 0x53c52080b3051a) (w 0x13c01c809f0336 0x1b6c2048084813f 0x198c3df83490856 0x1acc11588e512be)) (q (w 0xe144c680f70a66 0x10c2a284af091e 0xdf42218b7307ca 0x142426b80390502) (w 0x7cc04f86e107ea 0x272437a4085809e 0x13c04f86ef010a 0x2160278039172e))) (q (q (w 0xf0c014802f0435 0x15c34181510c3a 0x20d436d80e3074a 0x1a6c11588e5108e) (w 0x26f42c988ed14a6 0x1b9c01c86bb08ee 0x14d426c83f506fa 0x4f4377841b0b0a)) (q (w 0x13c37c81f30dc2 0x89c04f80850de2 0xa60f9809f0dc2 0x27c0148a410de9) (w 0x1514196880a8053 0x1bd42998b7312be 0x103c12383db0b36 0xbe027809f08e2))))) (q (q (q (w 0xa0401780f30de1 0xe401486ed03e6 0x105c377402f813e 0x27c01486ed005e) (w 0xa45f7804e8053 0x10c53a40298072 0xe65db80fa805f 0x4dc06788bb1081)) (q (w 0x13e5e680fa8087 0x2161fa81351179 0x100c1ff88b71719 0x2c142bf8b6c813f) (w 0x3042fb8bb28167 0xadc3ac40f389aa 0x4f615b87aa826f 0x3e009800f063d))) (w 0x53e23c83390669 0x17244bb82a51495 0x66e199882b1672 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(3,163),(4,119860593524869),(5,8265100717857529208985),(6,5829828726513952366625),(7,14631420108),(9,119860593524883),(10,1335399),(12,1333088032240345093),(13,761166616981053492),(14,3984960646211910934569),(15,1013398437112299536),(17,62871669684270893737582734),(20,2040039),(22,125355601207437),(23,8560329705973928763527),(28,1121499673254854708),(29,33249039036551113044467744),(32,1040433780048076967),(33,99516473876625),(35,180758892994028214082586533905),(37,8560325178182428033160),(39,136904231616564),(41,1884323),(42,53330005368868),(43,9798992004),(45,732882265434502356687866871812),(60,47189744013587044282383003897085198353),(61,1044962122310992038),(64,66800826099900788803485832),(66,3579051196404717854740),(67,9445602259984048185489),(69,11363649245956354228265),(73,62871669742819887916654734),(77,1491011),(79,68010121084113462272213138),(81,1657385141381111849),(84,55531511914569),(85,17181909044),(87,77378373745318368619258009),(89,604183655802197402856551776388),(98,116560514687111),(119,9187347844052901175449),(121,1098999269653127301),(122,391859900852396063),(123,60479448416304),(125,1474612),(126,136904768757953),(127,454916894852833311),(129,10551960999658288291871),(130,208913383563285),(134,6510272577),(137,15827729787694776311834),(139,51509734915701146394773334972493348868),(141,67),(155,105564391055400),(158,117660629778493),(159,7121262956101197283358),(164,761196308224704645),(165,463926290647785513),(166,24092926046),(167,55531042127949),(168,1121517267924459668),(170,56631627317296),(171,886463599641378489965073776712),(172,208914457829436),(175,3984960646214394224713),(178,16712007732),(181,56631359103049),(182,604184865318429938479321612437),(183,8560158544446727987336),(184,1121512867729973332),(189,846776247359053957),(190,127008962437301),(193,810742502202318980),(194,1026915284316102788),(196,53332488413215),(198,93695662009130803884531716),(201,495452590638030895),(202,454899300519305264),(203,262460819745340580137078677510),(205,1878100557194502217),(206,86871083065377),(210,8707894651364148945029),(211,55530236682257),(212,8449478085502700003490),(213,959350843269759108),(214,9187491968584946090036),(215,1035927981732978822),(217,130868618329269356340879401),(218,4259929635547814936418852426430562624873234498),(219,963857191877648518),(220,123615100264526885496700934),(221,1098981675117879348),(223,9187469457735514620052),(224,169881325043748),(225,210014103363639),(226,3800466164085841895465),(227,463906499908304937),(236,1783483730447679532),(238,32946549349748971776983095),(239,105015575683230),(240,1603338098971156521),(241,208914457829467),(242,1121495822816559236),(243,56631157776457),(244,1121520015763841193),(245,382841706011557919),(246,102266259734690),(248,208913987674157),(250,1612380483202375781),(251,46733606707241),(252,105016045478050),(253,1121514519010779269),(255,9002875904114224939156),(256,1612345298024849481),(257,9482513769126442344500),(258,756691605326725153),(259,100615582793860),(262,1612345298225864751),(263,169330495381557),(264,4237288607317242254776443090133720331729600516),(265,1612345296145604655),(266,9445746396066267529375),(267,9002970490153102155909),(268,53332622688288),(270,16040730801),(271,1153027619224346784),(273,1076486219453022409),(276,1040437629077045423),(286,77379812613877415105822880),(287,869296994543485073),(288,633893309312749000191349375135),(289,562164749188522847492178768360566237495362),(292,1026938922808934430),(297,851233662061699104),(302,7785431311701242953865),(306,9187523501481603629142),(314,103366241058964),(315,1573027),(318,963886880570130482),(319,210013029589023),(322,990910129817165977),(323,202315508588585),(328,136903426236500),(329,8264902537481343279200),(331,117108659921045),(332,7707583076475975388282831354896430),(333,15384863813639971684378),(334,47834460495922),(335,136353670398002),(336,968329451732115529),(337,8486502191235465855176),(340,32038969464754120205443078),(343,3984951630218375110706),(354,27985190965),(355,1013402835159777425),(367,869299743725289634),(368,869299742987010207),(369,292766964819337236),(371,1612349146651205702),(372,860288145685758111),(373,841831266642862133021270769670),(374,117110136397977),(375,3468280653922062172192),(377,197369250226241),(378,169328750534692),(379,56631359160373),(382,1873527684911644703),(385,3579082725449527459871),(386,210013633912911),(387,3800452651637692342313),(388,1153045214430617760),(391,9003074085041039228965),(393,3984960646213924364350),(394,9445746381771073093791),(396,8412683655100834160713),(397,1031445275242807497),(400,1396146124611772457),(401,1121499673456427141),(402,887298196832829572),(403,896305396087570564),(404,262472608284849956900372332588),(405,25503178805),(407,69218419633349396719222920),(408,59377990459440),(411,27985223765),(413,210014103412795),(414,30528771538038851413549064),(421,7859245309593845407878),(423,92915846799445),(425,70126110207823037634510980),(427,13208364209366274596947),(428,9150598492536652169376),(430,23958691932),(434,115154243088435036375621705),(435,487301963791058882442325576713708761366572),(436,8043748802220925706402),(444,1035941177416278150),(445,1035945575865442438),(449,436900846606352444),(451,136905574097065),(452,13208868674098198011987),(455,436899747228778528),(456,616564567352370770334988017812),(461,15053020595190753755202),(463,923326993851793540),(465,104465887019047),(466,117110136283270),(469,1013428127752880263),(470,1585320401323089993),(471,1031444175731146949),(472,1612345298024521769),(474,262474421378404452066816032809),(478,1031445275377049801),(481,1098995421161300116),(485,15905980557),(487,202317387915335),(489,1612345298024800335),(490,8264852966545400938561),(491,51509734935509093791522631834990166022),(494,195719982784580),(495,70126184003803232857030790),(496,1008928926104912016),(501,1585320401323024457),(503,7859249834636969312389),(504,208914457813083),(517,274854728687051448666814791724),(520,824246703007891601),(521,46733606707248),(522,574473397349116151990498689177),(524,3394583748519789887508),(528,123709756727431),(530,1031448023216234629),(535,2398355985748178935828),(537,382841706481377312),(538,959354691828908165),(540,120960574849172),(544,55529699729456),(546,8449626716386238996644),(547,1116985626589282441),(549,436899747228983356),(554,208914457518133),(555,495452588020785190),(556,1008928926910234782),(557,8265100723905849893012),(559,1720428389808480311),(560,210013633912919),(561,954849988260298807),(566,210031417851951),(569,616558824216727207667691561046),(573,25636093999),(578,15034196180),(580,9445746389468392448153),(585,454914145738219551),(596,1117016417612955807),(597,1035886744006369328),(598,8228211744306867323038),(602,4077182800314137487152544448438354),(607,70126147096801536703266948),(610,9482639878712101863560),(629,1062977070777794724),(639,117111143178387),(641,1031427680908771462),(643,123160269267102),(654,41210733318775585007646596844171313288),(656,500950148459655934462180834260632042020881),(657,1711570175923159117),(658,4021795574920528740398),(660,2398346975800010866708),(662,1932097572630618185),(663,1819512527936544812),(664,6247244621162532862840330308976646),(667,1657385142790660173),(672,15906668716),(673,15906472108),(676,1612345298226176079),(677,31133418816191216472104991),(680,20871700574),(682,9002970490149880799365),(683,1121499673590669476),(684,53332153114644),(685,436896996771987487),(693,3800421132488621350953),(694,1031448024021835924),(699,1031441426146336915),(704,53331683188784),(711,136902688022697),(712,24763998268),(716,1121496924677243028),(720,486445391383396400),(722,197369720045648),(727,1720435537305067551),(728,27985092661),(735,765080193649506005272215650348),(736,1787965337157812228),(737,15091157229669456887869),(738,1603389776487833701),(739,1013430326977274009),(742,414377898989232148),(743,3514653),(744,3547445),(746,1657385142522028080),(747,262470492037476332793191841836),(748,3547421),(750,3547423),(751,25636429886),(752,87421443145782),(753,16711983273),(757,436900847075950609),(758,3547433),(759,486439342995816468),(760,1819512527466643500),(761,7896021699202881994838),(765,134702926586022),(766,382851052665757749),(767,14056905428455328612372),(768,27716804670),(770,436896998315261972),(771,3023159),(772,100615582679126),(773,463918594066292767),(774,53332153114684),(778,229255087431748),(779,1031424932129742934),(780,3547457),(781,3911128621277153566766),(782,73753072138612911082086548),(783,463906498968551455),(784,1121517267790217364),(785,3318087),(786,27716804702),(787,262472003526792244406432153644),(788,959366238378950809),(789,959370086871089305),(792,7895895594564756512854),(793,8191322759755786788996),(794,767554863326373502959562825746),(795,231453774987314),(796,463924094241996832),(797,7895967656007152246870),(800,1121517267790217412),(802,1117003218775326857),(803,3514709),(804,117110606307475),(805,8707894651364685815941),(807,9187478468785342161058),(808,12654930343813439741990),(811,1121499673590669445),(812,1396172513025105961),(815,3579091739247060221960),(817,3514721),(818,3800421132487614677033),(819,3800484194428276711455),(821,193520556802079),(822,3449189),(824,1441187619047645225),(826,9150274191577006022788),(828,3449191),(829,3481959),(834,3481969),(835,136903493492905),(836,1013428127752904905),(837,227055728476210),(840,963850593599782998),(842,1035908187637710950),(843,83572682702980),(844,1008886589873487968),(846,6509994015),(847,56631627595856),(852,210563859578960),(861,1026937826452086931),(862,35737819324448),(864,959367338091905177),(867,1031424932129833108),(868,1612345298024652847),(875,5704704053),(878,959377233696587923),(881,869298643609600052),(884,66498779207020608142491780),(885,9003042556542897651821),(893,69521646802553783539990559),(896,463906499774046256),(898,7121267469051774681250),(902,711649014467035166),(909,1153027618217189477),(911,55531914534989),(912,50581897404433),(914,815244452025278597),(915,15034196175),(916,423374103261913120),(917,1031423831812808851),(918,1603372184301789285),(919,51177427936563469212387987541813526534),(920,28991782972),(921,73752887527039391577047177),(922,70126110207819738898407560),(923,51683221053495),(924,968379477296332830),(925,56629211357225),(926,136904231788736),(928,7121168344774290874423),(931,56629211414576),(932,1031430430090666036),(934,3210026235788737634321),(935,25502064705),(936,1585320401457348625),(938,1008924524299714656),(941,116560313360519),(942,463926291117563945),(950,210562987049025),(952,846776246755074181),(953,64683176647597699271147600),(954,8412580088802481586230),(956,56629010030633),(957,25501999173),(958,495452588020785193),(959,495452588222111785),(961,900820541056286750),(962,1031448024424554697),(964,945818229869006560823505010732),(967,136351724019844),(977,1540287703248609331),(978,55529364168745),(986,210014103412791),(988,70126147015728496335175842),(991,5838921759),(993,47832447229983),(995,1878091761571389541),(996,959366236701008005),(997,454911394811478047),(999,959376683940782227),(1000,208914457567291),(1001,7859069664260307075112),(1002,1657380193109024785),(1004,136349240836228),(1011,116010624778388),(1018,1387137825308483604),(1024,13208364209364596613161),(1039,77379554359460933129224351),(1040,3121463),(1041,108211478923908318638039113),(1043,77378373754332164943773841),(1045,3416421),(1046,4058770140507771895876),(1048,25501900845),(1049,3383607),(1050,210013230915615),(1051,3416445),(1052,3121505),(1054,486442092378947616),(1056,87421443162244),(1057,136350113407108),(1058,3800443658184346378260),(1059,3383679),(1060,3137917),(1061,51683221028924),(1062,10671562884),(1063,954847242501128222),(1064,47834460569631),(1065,959382182841196677),(1067,60480388038736),(1068,990909030104211609),(1069,56631627218982),(1070,262471398990104467996261335084),(1071,3121473),(1072,106113677393950),(1073,3137889),(1074,1040455223679312073),(1075,1116992773749923925),(1076,21542715454),(1078,140754200109225),(1079,1153021564997255208),(1080,3416405),(1082,1049444273005002792),(1083,128103306002504),(1084,73753182891143743537709225),(1088,959367338091946117),(1089,15827743316089871400992),(1090,3449173),(1093,210013029670967),(1094,25703522396),(1095,391848904930623519),(1098,262470492037476332793527459884),(1099,1013427027905683604),(1100,170427993604115),(1101,6198795141428650868776),(1102,7379386762146062336052),(1103,3137895),(1104,53332152852512),(1105,6715303975492518330420),(1106,136905573867689),(1107,1116976830227316788),(1108,93095184136492409348857876),(1109,118207768838276),(1110,14429659268),(1111,1031424932129742981),(1112,968384432951263385),(1113,454916894987296800),(1114,69218419633349396719222937),(1115,1013429776953188487),(1116,59380540866640),(1117,815239503753126021),(1119,14429905028),(1120,7822144650911939199040),(1121,7895931627206777421888),(1123,3383655),(1124,100615582695556),(1125,495447641426477104),(1126,60479918030896),(1128,463906499908206624),(1130,84121498599454),(1131,10478187516018376736780),(1132,56629211357237),(1134,968354193227153462),(1135,414364154623983636),(1136,1441205211435073591),(1137,25502162997),(1138,83572547788841),(1139,1474645),(1141,1396151622304153638),(1142,25502195804),(1144,77379074744117759553290256),(1147,495449291633631264),(1149,25501802541),(1150,391858252256124959),(1153,3449175),(1155,819741997962616886),(1156,3449161),(1158,2150190453584585897409895756611588),(1163,27985150012),(1166,1387141674270367780),(1169,1013416029299310728),(1171,229254684647484),(1173,1531277205324841013),(1175,6778429481),(1176,1724931989905834064),(1178,53330475130911),(1179,1396151622304178214),(1185,905316444572688532),(1188,486424498045157408),(1189,486424497441079328),(1190,170428664832053),(1193,56631627399233),(1194,25502253109),(1197,7121294493398921978018),(1198,1117002665529352274),(1200,125357748232264),(1201,117658348167263),(1205,1098981675453816996),(1207,3547447),(1216,11806208975238779371537),(1217,12886450351),(1219,4058720595960712658961),(1221,1031427681043259561),(1222,210014103674967),(1225,109960827248721),(1227,21542699068),(1228,414366903872970784),(1230,954849988931477588),(1231,1098995421160382485),(1233,436879403981783071),(1235,414378998500876319),(1237,495452590369857609),(1239,1031445275242299525),(1240,53330676457503),(1241,963862685744357416),(1243,28723347516),(1246,16712007893),(1251,27717525607),(1253,59380540882992),(1254,1031441426750709908),(1255,1098996520874180756),(1256,463918596079820838),(1257,210012559908895),(1258,696373),(1259,46733271130132),(1260,9002835366219214913669),(1263,47834460553236),(1264,47834460553269),(1265,5839167541),(1267,436899747228983316),(1268,186922815889428),(1269,46734747598868),(1270,25636429918),(1271,25569321022),(1272,17181909205),(1273,136904298897601),(1275,136905574064321),(1276,136904298733749),(1277,23958749244),(1279,123709756727494),(1281,1117002665529368661),(1282,13208332675371313324073),(1284,4058747614811979825190),(1287,9150684042235391418502),(1288,959382182505652377),(1289,136351724019742),(1290,25502064700),(1292,9002826357370088792197),(1293,56631627317286),(1294,210012559826975),(1295,4058770141607484588068),(1296,24025817155),(1297,202317388111920),(1299,454917444608565289),(1301,1153045213624926303),(1302,56631627333680),(1304,69520245214845787398537369),(1305,25502195772),(1308,1071983720276877513),(1313,864778549898281024),(1315,936859236700323909),(1316,103366240837765),(1318,126458065182804),(1321,59379802570800),(1322,1008893737974136928),(1323,124807187701924),(1325,124806717800596),(1326,968391031027835033),(1327,9150539871513722937375),(1329,5903647235698736742416),(1332,13208364209365737611302),(1333,1121522216397709481),(1334,414378998836461599),(1335,1031423832416747653),(1337,1612349146651205670),(1339,117659959279749),(1340,47834460594207),(1341,13208332681418627137543),(1342,9482639885309171630216),(1344,11806208974137388687377),(1346,16644497567),(1347,47834259267615),(1349,83568588398613),(1350,104465887043719),(1356,9187527987482803634230),(1357,3210026235789811384351),(1358,963869838073380998),(1359,210012559884319),(1364,1612345298225913897),(1366,1441187618913329184),(1368,8412679160296561352741),(1369,170428463505427),(1370,1026918033095172228),(1372,869295345343258793),(1373,7674777890300112208007),(1374,9187383869000824160409),(1375,196819494412358),(1377,1396146124410396679),(1379,1724914395572043808),(1381,59380540883024),(1382,100616253898804),(1385,60755606800598924652650560),(1387,1098981675453816980),(1388,8560302672830822645896),(1390,1603340847884836932),(1391,25636462686),(1393,56628540252207),(1394,959370086870941849),(1396,8154384229017440518280),(1397,8707908163811694452869),(1399,25502916700),(1400,1008906932113375262),(1401,1657385143260405839),(1402,423374103261970464),(1404,31133566403654604560826376),(1406,15237506057472647290921),(1410,73752887671172173986431108),(1411,136351724068996),(1412,990909029500002437),(1414,50581897404447),(1415,14942340134597927993410),(1417,70126110207819738898301060),(1419,1044949476249747589),(1421,29319919527918515347783700),(1422,936859236700815495),(1423,14056914439506230026281),(1424,851233662195957792),(1425,495449291633688608),(1426,463924094242095136),(1427,1040432131183337631),(1433,208914457567285),(1435,1607818055877165076),(1436,27985223740),(1437,905323041642455173),(1439,463926292661215285),(1441,8117526773515532419205),(1443,14056855885013754445856),(1445,3726683706234910548021),(1446,11363865418738468012068),(1448,51682751266869),(1450,47834460594196),(1452,16711983305),(1453,50780788098074475718909992),(1455,31133418937802151447232543),(1457,87971199090823),(1458,9482495752528909729927),(1459,56631627595817),(1460,423374103127711776),(1462,73752887527039391577047172),(1464,8486358058452854882472),(1466,98966248267908),(1467,1026921330622890014),(1471,1603340847884836900),(1472,1387141674270367764),(1473,1117016417277452433),(1474,55529699713065),(1475,210013633863767),(1477,1121517267790217349),(1479,9187491980684071280793),(1480,46733606707231),(1481,436899747228958751),(1483,436896998315597879),(1484,15906472125),(1486,56629546958886),(1489,122060220833927),(1491,55531176370249),(1495,1031445275242733716),(1500,8449599694788474871961),(1502,87971199082632),(1505,1612345298226176073),(1506,8560226109437932544153),(1508,25637412967),(1511,140754200338633),(1513,8301994206003068993669),(1514,196825936879717),(1515,8301994210403799998597),(1518,819747495520755752),(1520,1031441424804364421),(1521,122060220833990),(1522,7181353014),(1525,56631358824479),(1526,53332622614560),(1527,6510092343),(1528,71946615355846894865994104837058478084),(1533,495226796502223160088556781700),(1534,262472003526792244406902038574),(1537,122060220711091),(1542,60479649800245)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ce519861b11d9 0x16aa10dc4710151 0x1a94359859b03ba 0x191c0e182810136) (w 0x3a0eec63f108e 0x86c38742278806 0xb8a10dc7110e2e 0x64c0f942478566)) (q (w 0x28ca0f9c5470a92 0xa364f682559092 0x1bb2155c58f01f5 0x5a410842b9914a) (w 0x2b2c56e8455079e 0x14d455f8b7f0326 0x20ac2a382810136 0x1ac434286af0cf2))) (q (q (w 0x27b4356883711f6 0x846167890682d3 0x157c31181ef0a5d 0x1a140ab85df16fe) (w 0x1a8c1e988470cda 0x23b442b869b0d42 0x14d42a382f309a6 0x16cc0a2871a82af)) (q (w 0x211c19d819683df 0xf434d822f0466 0x254c5998a1b02aa 0x7bc3d388d90566) (w 0x178c3f089610a8e 0x1f943f186ed035a 0x20b2166c1b10052 0x2f141ca83e9065a)))) (q (q (q (w 0x1a1c16642e380e6 0xc0646c82aa85f3 0x17ea18ec0290dee 0x28cc0c3869b138e) (w 0x3ec37a82b31436 0xae437285870b06 0xb3401486f7063a 0x254c1aa82e2863b)) (q (w 0xb8e2a384d30a6a 0x1c5c06c8a790ff5 0x178c3cc87ef01a2 0xb34180851b05c6) (w 0xc0615582cc85c7 0xcc3cd80d907bd 0x2ef43ad80c7129a 0x1cc28d80291286))) (q (q (w 0x2a0438c403384be 0x48c0a1813b0daa 0x1a9c30c896f0066 0xc04159847d0b3e) (w 0xbe418e82e30fe2 0x1c22019c2cd0052 0x48c09d810b0222 0x1ebc5ea87348217)) (q (w 0x250c5de80c7084a 0x211c4f685df0216 0x1a9c34d85d9118e 0x11f405882bd0b3e) (w 0x1ea403980290f62 0xb3412f851b03d2 0x1b9c4de82cd0556 0xb340f4851b0066))))) (q (q (q (q (w 0x31e46c87988067 0x2292085c5391129 0xfcc12141118b06 0x14d447688570d36) (w 0x23b20f4c4d30a8e 0x6d2121c83710ba 0x7a423a84b10b4a 0x14d426989ed060a)) (q (w 0xf3c1068298836b 0x78c55f85370abe 0x1ac441b86790d0a 0x3ec0da86ad0d5e) (w 0x1fb43f987bd0b1e 0x14d401487f10066 0x3ec34e871683c7 0x12d20f4c58f01a6))) (q (q (w 0x103c2478559014a 0x1bd423881e90ff6 0x1c6407f879a83d3 0x364025815b16fe) (w 0x19b4014807301a6 0x146c29a859b0d42 0x3fe2a381b48097 0x6d608d86f70df2)) (q (w 0x12c3ff80ff0ff9 0x211c08d8029036a 0x12e29a859b0d36 0x12c2478adf069d) (w 0x11c42cd869b108e 0x12e08881e90a6a 0xfa441585c50731 0x14d44f68acb0d5a)))) (q (q (q (w 0x8ac0c3885a836b 0x1cc28d8abd03a6 0x231c0fa81d483d3 0x2dfc50f86690456) (w 0x14d403981e902b6 0x201c40286f30a8e 0x6d20f4c51b0052 0x1bbc03981e3091e)) (q (w 0x12c3f88a4d0fde 0xcc014811103d2 0x2754055404b8a36 0x6d61a283de8223) (w 0x2baa0f1c355148d 0x16cc08841e983fa 0x7d61d784368223 0x16cc08889f10ec1))) (q (q (w 0x7f620d86888223 0x1afa106c93113d9 0x4a409987030086 0x1b8447381110eca) (w 0x1c0c06986e08533 0xb3659189b3092a 0x11c401487690a8e 0xa6614c81110eca)) (q (w 0x2d6a171cae501f5 0x1b8435f80cf0fa6 0x1d8408887650266 0x1d9410281230532) (w 0x11dc16642058222 0xa43b485470eca 0x3fa088c111040a 0x4443b740ff911a)))))) (q (q (q (q (q (w 0xa661a18414840b 0xb363ac81370865 0x18843ac84671619 0x1c0c20d876f0222) (w 0xc0609386bc85f3 0x226c18082050eb1 0x816381842705f2 0xb363ac81270599)) (q (w 0x3ea17cc2b30b99 0x13945b6425b84b6 0x10e42bf831d8b2a 0x16140df80f310b2) (w 0xc743f341bf81f6 0x10ec2bf843901e6 0x7e404740f38b0a 0xacc4cc41218242))) (q (q (w 0x1d640688bdc863b 0x4ac30f431f8222 0xce632b80fa866b 0x3ea13dc27b01f5) (w 0xb0407d427984f2 0xb0e16180fa8583 0x3ea05fc0bf01f5 0x97c061427584ea)) (q (w 0x2d605a80fa8187 0x3ea05cc0b901f5 0x30407d40bb8176 0xcee2c380fa8183) (w 0x3ea1a0c58d01f5 0x5d407d43498b16 0x95e12b80fa82eb 0x3ea138c27101f5)))) (q (q (q (w 0x5dc07d425984b2 0x6060c080fa82ef 0x3ea0c1c25f0305 0x216407d427384e6) (w 0x5be0b780fa869f 0x3ea1a8c96b01f5 0x166407d436b8aae 0xdde4fc80fa86eb)) (q (w 0x3ea1c0ca4901f5 0x297407d43859422 0x7fe0ff80fa8717 0x3ea1d0ca0f01f5) (w 0x29bc07d43a99432 0xf1e41380fa8773 0x3ea1e4ca5701f5 0x1ba407d43cf94b6))) (q (q (w 0xf6654e80fa87a7 0x3ea1edc73301f5 0x1aec07d43e595ae 0x102636e80fa87cf) (w 0x3ea20ac85301f5 0x21c07d441791e2 0x109654680fa810f 0x3ea214cb3b01f5)) (q (w 0xc8c07d442b9772 0x10ce31480fa8647 0x3ea21bc25f097d 0xa1407d443f8d8e) (w 0x112639580fa850b 0x3ea005c00b01f5 0x1f3c07d444d9176 0x117644080fa889f))))) (q (q (q (q (w 0x3ea235c8af01f5 0xcbc07d447992b6 0x12664c580fa865f 0x3ea251cad301f5) (w 0x192c07d44b18c56 0x12e628e80fa896b 0x2dd2176c2ed01f5 0x116c07d44bf84be)) (q (w 0x7960f280fa88b7 0x3ea1c8c39101f5 0x192407d44c989fe 0xa7e12f829e899f) (w 0x3ea0d4c1a901f5 0x97c13e41a5834a 0xe961d280fa84fb 0x3ea268c50301f5))) (q (q (w 0x5f407d44d597c2 0x136e2e380fa82fb 0x3ea26ec72501f5 0x1dc407d44e18f72) (w 0x13964ec80fa89c7 0x3ea273c7c901f5 0x1b0407d44f18c2e 0x13f645880fa89f3)) (q (w 0x3ea077c0ef01f5 0x11cc07d44ff8be6 0x5ee0bd80fa88e7 0x3ea280c8b501f5) (w 0x2cc07d40438086 0x66e0cd80fa8167 0x3ea12fc25f0531 0xa43f840f381e6)))) (q (q (q (w 0x219c40140fb8fee 0x38406d86908533 0x10b42b384f68a07 0xf5e16a83d6885b) (w 0x151c4f681c30651 0xa40f787fc8653 0x164c2c185098ff6 0x1fe4287c8030b66)) (q (w 0x14764cb8aac8a23 0xbba113c3ff044d 0x7d2177c2d30476 0x18920fac41b0b12) (w 0x2d1c47143ff891e 0x514214452788ee 0x14be05e89ae8a57 0x89e5a189ff044d))) (q (q (w 0x14f63ec8b090df9 0x151606f89f301ce 0x39c19f86410a79 0x131a29ec0df0836) (w 0x51c1ac44c78b6e 0x2425084c7080e 0x1a240728b8b1612 0x237429e85450836)) (q (w 0x2606f80e70502 0x12843a5864f1035 0x51e0fe800f10ca 0x51c19f86411035) (w 0xfc02b41fd8836 0xdbc11380990726 0x100c19f889703fa 0xdc458e4147828e))))))) (q (q (q (q (q (q (w 0x20540b487a083fb 0x541cf4169903a 0x1bf2113cb09016e 0x106c0fe82270c82) (w 0x51c44b8403067e 0x1c32786fc83fb 0xeac07442278916 0x3a60fe80090836)) (q (w 0x5a219fc0e30749 0x3a419f80c31716 0x106c1be82270132 0x260a38009077a) (w 0x106c04cc3ab00ad 0x2405b8b0903fa 0x51c00a83248013 0x241d58439068a))) (q (q (w 0x1192061c1fd0836 0x30c00984a1013a 0x2421d856f0d12 0x167a004c41b03fa) (w 0x1a2400740139042 0x2424184810836 0xf7403981e28013 0x231c336876105ce)) (q (w 0x1a6c3508b1f07d2 0x13cc52688ed10ae 0x10a4426409d8a6a 0x1fa074c1390187) (w 0x50416183cb034a 0xd1c13a8037079e 0x1fe0c0842900d2 0x11320a3c2231471)))) (q (q (q (w 0xaf450a41698286 0x78e24e81e6834b 0x7f64f1817d1036 0x1e840fe8ba71029) (w 0x11e407383a083fb 0x36440142278ea6 0x1d720fec1fd0f42 0x34437842e7859e)) (q (w 0x7143ca89b10e26 0x12bc178873c838b 0x7160e28762867f 0x7143fe80291005) (w 0x2c31d8922838b 0x26f21a2c0bf0892 0x273405f88030722 0x2fc2c482790afe))) (q (q (w 0xd3e233834e86b3 0xdc60a0844d0ee5 0xd341868b6317f5 0x16cc3fc83f506e2) (w 0xd3c401838513e2 0xd163ee8345017e 0x2fc4018b6513e1 0x15fc20f84d50d22)) (q (w 0xd163d58359068a 0x248c0268ae908b5 0x1fc4e6869104ba 0xd141a1842b0aee) (w 0x1fe3d5873f017e 0x149a1a2cb591005 0x50436783f712c6 0xd3e09181391186))))) (q (q (q (q (w 0x1f7403f87ab16c6 0x1eac1a7807e86b3 0x4b60968302869f 0x1ff43b1818f1345) (w 0xfec09643718052 0x4b61b8806d0d9e 0x99428b87790ec5 0x23543ca82db025a)) (q (w 0x1ff41a780f10c12 0x119c3ee87ab0052 0xd64348841f0876 0x200c2c4807f068a) (w 0x14cc01384ee80ff 0x1fe41fa885701e2 0x1f742d98547069e 0xa45ac89f10ffa))) (q (q (w 0x119c21e857b1006 0x1eac03f852f069a 0x147c4de407f8b12 0xcd4389412d8052) (w 0x99601487fd01a2 0x24dc475824b04f5 0x6f42f28833068b 0x8d41328795031e)) (q (w 0x1442c180290ffa 0x14443d542658ec6 0x19c31886cf04ca 0x9960028025004e) (w 0x1f521a7c50f0f55 0xd6616386cf0b22 0x1fac2f18b3f0ff5 0xcc00180bd09fe)))) (q (q (q (w 0x1fea1b8c0290ffa 0xb1c36785e3034e 0x69e1a7803306e2 0x8d401483350ff9) (w 0x4ec0a187130d9e 0x69c3b1834f01e2 0x3440f58712866b 0xac411b85290f2a)) (q (w 0x2f427f87eb014a 0xd3c0d38763066a 0x4ac02341a78006 0x1eac3898ab10566) (w 0x9428880d106ea 0x1431886cf004e 0x1a43ee84af04ca 0x11e0d380670ec6))) (q (q (w 0xd120f5c6590ec5 0x179441981eb0676 0x940288235037a 0x1431886cf004e) (w 0x1d8c0238795031e 0xa43fe81a700ce 0x2ac41998af8837b 0x16cc09680ab0fd6)) (q (w 0x11c3ca81bd0f56 0x1d8c02880290ffa 0x1fec03487dd00ce 0x11e25781a704ca) (w 0x23643fe412d8c12 0x200c09687950052 0x69e29a8312825b 0x1ff20dec2f10279)))))) (q (q (q (q (q (w 0xcc3fd8029034e 0x2fc1ac41a7859e 0xcc0de81a70fd6 0xb9c3b141a78ff6) (w 0x1fec01487fd034e 0x6f63048794834f 0x200c023812d034e 0x69e12a85de825b)) (q (w 0x200c09685090f55 0x151c3bf81bc825b 0x1ff43b1850f0f56 0xe1c40180470052) (w 0x11e401812d0b06 0x4b629a847102bd 0x2d7a0afc41f1609 0x4a4293412f825e))) (q (q (w 0xfd423b88b8837b 0x11c3fc86870fba 0x200c01487fd0a6a 0x11c409680fe83d7) (w 0x1ffc0f587eb025b 0x1fe401487fd0f82 0x178c3fd8803008e 0x218c2d741eb9006)) (q (w 0xfec29342358966 0x7143d581410d9e 0x43c4b1812303d6 0x1fea132c0470ff2) (w 0x7ac3b18b6709e2 0x11c3fc810f12c6 0x99440180290ffa 0xc4e23b875084cb)))) (q (q (q (w 0x43c4b181410d9e 0x1e5441a86b30cc6 0xcd602387f904ca 0xcd43d5813d16d1) (w 0x43c4b182650f2a 0x99609180470ff2 0xcd613280d10e25 0x11dc09e81231331)) (q (w 0x4e43d583350f2a 0x11c3fc82650e26 0x11c0e287f8827b 0x11dc3fc41c583d6) (w 0x152c3ca4265808e 0x1f74214860911aa 0x71409e80290ffa 0x8dc02387f91006))) (q (q (w 0x16020e2c1eb0ec6 0xfd40f58763046e 0x71602387f9038a 0x4cc2a38239130d) (w 0xa43fe84730d9e 0x7ac3b180470ff2 0x99440181c50f56 0x1fec5b184d0866b)) (q (w 0x1ff43e087ff025a 0x4f402387f90052 0x1faa19ac803066a 0x4f619a813d05c6) (w 0x157c1f982310651 0x1e540e185251172 0xc144b1848d01a2 0x1a8c423868513da))))) (q (q (q (q (w 0x1f043ff859f0d36 0x151c13280470ff2 0xa43fe81eb0ec6 0xa94371820b1006) (w 0x7143d5873f027a 0x2f430488a8827b 0x7843fd807f014a 0x7ac3b180290ffa)) (q (w 0x19b440181c50fd6 0x238c35386a10ba2 0x4f402387f9057a 0xaf44eb827c808f) (w 0x4f402380b1084e 0x13bc1048036808f 0x1224243403782fe 0xe741598a6d0e3a))) (q (q (w 0x16dc40187b708ce 0xdb41a58baf083a 0xd0c1c983990a2a 0x1c20d857704ba) (w 0x1fc5eb872680ff 0xdb41a58327175e 0x15dc003825d0726 0x150c25a407f8686)) (q (w 0xd2c193803700fe 0x15ec2c4839d06da 0x15dc003825d0726 0x1341bd40378686) (w 0xe4c285803700ff 0x97420d83430732 0x1e8201bc577000e 0xb242ad405580aa)))) (q (q (q (w 0x4f60688b710e3a 0x1520bfc1350a39 0x56c0c181db027a 0x11dc45c853309de) (w 0x1454406881b057a 0xd0c2c480bd086e 0x27c1f4857b0afe 0x15dc20e8007006e)) (q (w 0x121a02ac41b008e 0x220c4db413d877e 0x210c38e81290922 0x5fa0c1c477057a) (w 0x1520bfc477057a 0x4f45d7825f0a16 0x15dc20e8037013e 0xf042a14055800e))) (q (q (w 0x1624222887902e6 0x15401b857b0686 0x1cbc2b483b080ab 0x10aa0b9c7f504d2) (w 0xdc04f8055027a 0xde2bb8007083a 0x120c45b8abb001d 0x18418d83430f0a)) (q (w 0xdc10b857700ae 0x12404040558b12 0x1341ca40498726 0x15dc02b80610a32) (w 0xd0c01b8589042e 0x15dc02680568103 0x13601b8589042e 0x145440683e90305)))))))) (q (q (q (q (q (q (q (w 0x1841c2804d072a 0x15c02a80d7008e 0xdc2c482170aee 0x4cc25d404d8686) (w 0x1b6432e809f87f6 0x119c09c8049058a 0x12440de413d80c2 0x1220c1c80d0e3a)) (q (w 0x60c1fd86d90282 0x1dbc0bf87b7027a 0x1341cc8515101a 0x15406b80470102) (w 0xe142bb805700c2 0x27342c482170686 0x1bf201bc0370636 0x1bf2024c03716b2))) (q (q (w 0x123c592404d806e 0x6440c585308103 0x19dc35384fb0ba2 0xaf42a389170b3e) (w 0x3641028756827b 0x23ea0bfc6e101a6 0x60e2e885bf0d4e 0x119c37080bf037d)) (q (w 0x1ed435688370b3e 0x4443ac875711b2 0x1dbc01487690a8e 0x6f406886e0837b) (w 0x6f63b78111026e 0x1864169813705f5 0x5fc3b189d30d6a 0x49c3b781110eb2)))) (q (q (q (w 0x1c0c3b781110eb2 0xb4c5634137837a 0x6f6093817f93a6 0xde201ec03d032d) (w 0xda20cbc9ff0842 0x27ba0dfc38d079a 0x4dc3b0874f063e 0x4443ac80290ed2)) (q (w 0x3641668756838b 0x76e08881370ec2 0x1c0c0ed8a790ec5 0x1d6409b8761038a) (w 0xe9c0cb41118222 0x44437041378052 0x65e36483668223 0xe22088c1110edd))) (q (q (w 0x90a0e2c5471792 0x1ab41178233054e 0x272c146854903b7 0x14d417985470b52) (w 0x81654586ee83d7 0x7b2104c17504e9 0x8e1ce80230112 0x1b62044c49d0ccd)) (q (w 0x8dc11d8111058e 0x5360a68abe83db 0x82e519884913a5 0xae210bc9f10df9) (w 0x2d9c565811107ea 0x1bdc37984950a6a 0x1bf401485850b66 0xb9436d86f5042e))))) (q (q (q (q (w 0x8be4f986fc842f 0x6a411789350de5 0x1b6c36f82c9042e 0x27540d4421785ca) (w 0x8be10b86ef0dbe 0x1bdc2ef83370d59 0x1bf437a86ef0052 0x85e1648217045e)) (q (w 0x29ea117c4990221 0x9440b08173121a 0x9a41378569049e 0x1d2402084e082e7) (w 0x106286816f0a1a 0x206a0b7c1450291 0x1bc2127c80303ce 0x1aa42d54251808e))) (q (q (w 0x15c06d81b684bb 0x243aa41b7884a 0x203212fc41b082a 0x80c491826593e2) (w 0x2fc1a08b050aaa 0x11c12f838b0836 0xbb4066832484bf 0xd3412f426f8716)) (q (w 0x11c1c580d704de 0x9be055880c84bf 0x3c413ec275061a 0x1d7440342a78176) (w 0xb6c402880d0052 0x1c5415381750222 0xa9e06c879701a6 0x9f20ebc1d70221)))) (q (q (q (w 0x2ec07882a70302 0x92c41b82fc84fb 0x9ec3cb818f0b3e 0xa419d8375100e) (w 0x444152847d101a 0x9f414980270702 0x2ec00280d30e2a 0x9f612f80470fda)) (q (w 0x15a451383b91029 0x5c144818d0496 0xb6c23e8013103a 0x4441bb871d0f42) (w 0x34c3fb8381054a 0x5bc0a280d901e2 0x11c05d827d06ee 0x3343ec401384be))) (q (q (w 0x4c3aa8377002f 0x5dc0884013808e 0x4c06b804682df 0x2d412d827a8027) (w 0x5ee161817a831b 0x1d420c0c18109c5 0x1b6424a88ed1072 0x50438e881508ee)) (q (w 0x13f403980d3065e 0x1f8a12fc0070556 0x1f943f0802901fe 0x22e43f8427d8fd2) (w 0xa261fa85350542 0x83424a80d30435 0x12bc0058289101e 0x205210dc02907ea)))))) (q (q (q (q (q (w 0x9f410d87f70152 0x97c257800b0236 0x15a10dc0470026 0x87c371427d80be) (w 0x62438e8139015e 0x111c3d080410972 0x5dc2f185b5044e 0x12bc10d83490892)) (q (w 0x11c009825f000e 0x5a020c01308ee 0x62438e401781ae 0x3643d0847701a6) (w 0x1e82057c013008e 0x1134455417781b2 0xe4a10dc141019a 0x87e228850707c2))) (q (q (w 0x87c6018465037d 0x147c2a0802d01f2 0xe042bc857f04b2 0x594191818109c6) (w 0x1410d802900a6 0xe2c24280d302f6 0x300a002c0ab0406 0x150c1ce850706f2)) (q (w 0x147c2be827109de 0x1418684fd0752 0xc0bd820301a6 0x2ac0b2833b115a) (w 0x11c02080af0052 0xf1a002c013095e 0x4e09c87530b6a 0x14099847704a5)))) (q (q (q (w 0x10400986d88083 0x12bc3a982c305c2 0x1061c080f08027 0x203438e84711725) (w 0x11dc41e40af881e 0x203400284910252 0x1e8207cc8150a6a 0x1c620bdc71d04fe)) (q (w 0x5ec014879b143a 0x198c23b83ac82f7 0x123c0b5817b0d66 0x2d6437d417b800a) (w 0x1f8c3cd87190252 0x182c38b41818052 0x5945ac8b671532 0x6fe19d88a50222))) (q (q (w 0x1c3c09484770101 0x142478181037e 0x1fa401b80f88103 0x20438e80af0fee) (w 0x442040c00502f6 0x63c40280af8bc6 0x20dc33c828f03e6 0x1ad435686af12de)) (q (w 0x9fc16d88070496 0x1c540148039093a 0x20440688090f2e 0x22ca040c0050236) (w 0x1fdc40a848f0252 0x12c41a4880d0e3a 0x20412b83e50072 0x118c3c94081800a))))) (q (q (q (q (w 0x110c14c87f681f3 0x23220c0c00502f7 0x77c18841bf81aa 0x32c1a48ab5030a) (w 0x9c1ec805704f2 0x142218b6301e2 0x77e040814504ea 0xe601c84b10301)) (q (w 0x96c02b805f1245 0x77c10481bf0072 0x10442680398102 0x205201cc0390272) (w 0x10600287f71406 0x206067842900ad 0x60638a87bf0f2d 0x1e8438e84770311))) (q (q (w 0x7ce4b1821883bf 0x1e820c0c1810009 0xa94002871d14be 0xe402b8409109a) (w 0x5144a18b630a56 0x1004049420386ee 0x61421e83c3075e 0x5a426d843304e6)) (q (w 0xa6407c80048127 0x8fc1e382250126 0xf6400880a10dc6 0xb0c002844301da) (w 0x2d8c1bb80390582 0x12008c043028a 0x2d8c03a409390ce 0x2860a2892309ce)))) (q (q (q (w 0x17b448486850a41 0x61635386a10d46 0xcf440a83490b3e 0x1fa436c805907f2) (w 0x1fdc08882a508fa 0x80c01c80110142 0x612008c00506ee 0x1042cf83f90692)) (q (w 0x1fdc23e87e90db2 0x44401c82a50142 0x3a020c20306ee 0xf4c2b684c10046) (w 0x136c032805d0166 0x219c07c83411246 0xc2c00380410086 0xb0c00283770022))) (q (q (w 0x80c0a280390582 0x113c273827c8023 0x207400d40239246 0x16cc01187f70083) (w 0x8e0088203000a 0xb0c43387530481 0x1fda02cc0050582 0x72440f80ed089e)) (q (w 0x176161844302a6 0x286003823d0dc5 0x110c076844f02f5 0xbb442740b3800a) (w 0xc5c059810f05c2 0x137402e80a1039a 0xb0c0028b6301e2 0x8c0558059028a))))))) (q (q (q (q (q (q (w 0x4601c82030022 0x67438a81250da1 0x11dc24785ea8047 0xc0c38e40598d9a) (w 0xfec09987a10026 0x1644f886d908ee 0x1fb2009c2a5000a 0x9ba009c01304ca)) (q (w 0x14009860d0022 0x4e01c8011054a 0x110c23889631095 0x1e5c07a871480bb) (w 0x182c20b405d80ba 0xa44f887f10f26 0x2340ef8111000a 0x7ca050c007010e))) (q (q (w 0x28400584170252 0xf1c164805d0302 0x4c0468141010e 0xa940028443000e) (w 0x602009c0110072 0x182c3c8405d8022 0x23432f8a630fc6 0x10242648075065a)) (q (w 0x3cc0f2805108ce 0x4445b180f114ee 0x1744b1830d0016 0x16d401480050886) (w 0x14601c80130022 0x11dc3c981890e21 0xa9402884770896 0x146002805d0072)))) (q (q (q (w 0x2d8c07884e700e9 0xe418680e90086 0x16202ec01300a2 0x32404089930706) (w 0x26ac3ed40438086 0x10a02cca4d01f6 0x14247830d054a 0xe4028805d0026)) (q (w 0xc3426e88408087 0x14406780390026 0x2bf434d40438086 0x11f400d859f0222) (w 0x1fb4005805c8037 0x151c3ef835b0036 0x1401488070186 0x144009830d054a))) (q (q (w 0xe402187971012 0x44021880d0022 0x11ac5b388048017 0x32c24e81110d32) (w 0x344212871508f2 0x1b8c16f8229100e 0xe416180050e86 0xe3a008c00b04ae)) (q (w 0x884077808f0046 0xf6c3828a31005a 0xa9419d80d106ea 0x8a416182df08ee) (w 0xe400582570dc6 0xe3a009c011000a 0xa94068871d0252 0x4c01c80050016))))) (q (q (q (q (w 0x2c566801108ee 0x11ac21288c88023 0xb0c56682df0022 0x1fda008c00b0072) (w 0x2ae400840138522 0x95c01c8acd0dc6 0x11ac3c740118016 0x2c00883770037)) (q (w 0xa3424e8a128047 0x8a440d8023102a 0xa940028acd0dc6 0x441bb82570072) (w 0x1274146400b8016 0x2c04988a68023 0x2ec05a8057019e 0x2d402b80d50016))) (q (q (w 0xddc011c00b0176 0x228c0948604805b 0xe6052860b0f2e 0xe438a85590e21) (w 0x35406780bf014a 0x2d402b802d000a 0xe6088800b0176 0x2fc002804b0081)) (q (w 0x10601c837d0016 0xb43f684770139 0x10400a85010fde 0x5601c800b017e) (w 0x1fb400a816b1139 0x2c05f8005005a 0x211c10987888073 0x125c29c8627118e)))) (q (q (q (w 0x17bc15f82ad0c7e 0x27ac4f4835b03ce 0x156440487df08fa 0x2c052811b081e) (w 0x1401c8015005a 0xe602f8110802b 0x203c403851501f9 0x1e6c38c849313ce)) (q (w 0x1a5405280d5019e 0x1423e80bb016a 0x2fc01180290fe2 0x1c62020c0150016) (w 0x19ac3cd804381a2 0x21c432e847d172e 0x29402087e313d2 0x1400580bf0fe2))) (q (q (w 0xa400a802d100e 0x58c59b40058046 0x227c400400b83c2 0x149a00ac54713da) (w 0x7bc38a4023892a 0x922016c0290e32 0x275400240418bc6 0x1e642c189f680a3)) (q (w 0x64135405d8f2e 0xd8c44c83d700b6 0x542a885e50bea 0x46c0b5848f07fe) (w 0x151c0c78457049a 0x34c02340198222 0x268c388801900b7 0x143f985b30fda)))))) (q (q (q (q (q (w 0x3ec2f18111031e 0x164c02881710f26 0x230438d40198b06 0x643f782f100bf) (w 0x1f6c0b5805101f6 0x14d400e811110da 0x1fbc00281710f26 0x1d602880fb0032)) (q (w 0x1f6c1fa84951595 0x1d402380d30e22 0x14d400e811110da 0x1fbc00281710f26) (w 0x17c02880fb0032 0x3ec00c87ef05e2 0x34c4ce405f80a2 0x1641fa80471596))) (q (q (w 0x1fbc29a80290fb6 0x16cc3f680fb0032 0x12a02cc05100be 0x74088805906fa) (w 0x1e4c00c87ef0a6a 0x14400280fb02e2 0x1200ec6870033 0x102025c547181a)) (q (w 0x14025804717d6 0x27cc402404b8a6a 0x9b2028c5350032 0x14202cc59f133e) (w 0x2552025c04b0bc6 0x1c5a028c0050d36 0x1c5401680fd0a2e 0x15c023898d019e)))) (q (q (q (w 0x14c05b80bd0c66 0x2c12016c0190052 0x32420f871514d6 0x21840a48b6300ae) (w 0x114a029c0190b0a 0x11c020841b17aa 0x640168053091e 0x211c4f6848b118e)) (q (w 0x151c00e804b00a2 0x27dc06c8796803b 0x127416d8047005b 0x177c4f6801d092a) (w 0x16140258051108e 0x1614016401d8032 0x2bc43cb402d8032 0x11c24e89f30083))) (q (q (w 0xb600c89ed005a 0x104002832b171d 0x1f7a020c48b093a 0x6440280371046) (w 0x151c00c804113e6 0x78435786791206 0x20dc00e81111056 0x106002802d0d5a)) (q (w 0x10402380d900b9 0xb4356882b03c2 0xb600e8111000a 0x16144fb80d30e29) (w 0x19fc29140418032 0x8c429285d7106e 0x126c24b8677118e 0xd6c00a84fb076a))))) (q (q (q (q (w 0x202440280370fbe 0x560c785470236 0x52025c6030515 0xb54020804713e6) (w 0x52c571877d05b6 0x151c00c8005005a 0xb1400ac01d0222 0x9340c7804b000a)) (q (w 0x7600e8111000a 0x1254016c0d90e0d 0x5400280d305ee 0x3034023401d803a) (w 0x142a38015003a 0x11dc29686a4802b 0x364023801d91c6 0x644f98807000a))) (q (q (w 0x10600a80290fc6 0x12e24780d9008d 0x15a40a08b4d0821 0x19b43a884df0daa) (w 0x1a9c350865d0ba2 0xaf447184771672 0x203c088853502c6 0x12c02080370a36)) (q (w 0xa44de89f3100e 0x10600a8019000a 0xdf400c829714c5 0x12e01487190272) (w 0xce01987a50221 0x9fc0258313100e 0x1a6c35288470cc6 0x1e6c00282bd1466)))) (q (q (q (w 0xdc407837d0082 0x12e01480150032 0xa424a89f7100d 0x16a028c0190b0a) (w 0x1c640198807091e 0x203c02582bd00a2 0xa4002837d006e 0x1c62025c0150032)) (q (w 0x198c41a83ad00b6 0x11dc34d86a5108e 0x1043cd800511c6 0x54014804b0fc6) (w 0x1044f988068083 0x5600c8029002a 0x44200cc2bd02b1 0x65c2ef404183a6))) (q (q (w 0x231c423845511f6 0x11a4340867f106e 0x134c45c855d08ea 0x12e2a383f50a6a) (w 0x14629c84751171 0x95c0dd898316e1 0x16e09386da80a7 0x3605d80b50019)) (q (w 0x1c3409880650d71 0x2d8c07880cb024e 0x314006405d8246 0x36068805d017e) (w 0x17600680e100b5 0x139414880a513bd 0x6ec15286f108ba 0x48202fc2570676))))))))) (q (q (q (q (q (q (q (q (w 0x46408e807d004a 0x14c17481ff023e 0x36c34b81bb00be 0x9dc09886b701ca) (w 0x16c09182f104ae 0x1bf419d802900ba 0x394281400d801a 0x14e01482a2804b)) (q (w 0x128a02dc2570e09 0x154c0c9405d800a 0x1d60958a8080bf 0xbba03ec2b3085d) (w 0x58408b40818256 0x2361228110810f 0x442047c5170221 0x143408840938a36))) (q (q (w 0x28628c8110813b 0x442059c5130221 0x1c4088406d80da 0x1ce039811080e3) (w 0x442033c0670221 0x5d4088406380c6 0x3160cc8110816b 0x442074c1a30221)) (q (w 0x5e408840ef8342 0x1ae035811081e7 0x44207ac1cb0221 0x74408840f9833e) (w 0x45e0e78110821f 0x147a088c1d50221 0xdc3d441198362 0x12c208ec7af0f4e)))) (q (q (q (w 0xa440b411f84ae 0x543d84121903a 0x27b2095c0290dee 0xc0da41338d66) (w 0x27418780588293 0x2054299858909ae 0x1202cca330b3a 0x1bf43d0871d0f86)) (q (w 0x2f4a0a9c5b31006 0x2ef4103415980ce 0x58401c805682c3 0x15a0bac1590196) (w 0x88c1f1802f162e 0xdbc51c850b09ae 0x5e620f8206805f 0x5ee1b980e90a09))) (q (q (w 0xf20c0c0930b29 0x13dc2ef846d05ae 0x19dc34086ad09ea 0xd344e741858a8e) (w 0x211c0e2868a8313 0x3340174193918e 0x58621a8160832f 0x9d2044c35b0111)) (q (w 0x187205dc0bb016a 0xcec05f84f902f2 0x39c02b417982ca 0x3040fd83748333) (w 0x67e19d8180833b 0x1a620bcc46b02f1 0x18603080690196 0x201406880890e29))))) (q (q (q (q (w 0x1eb40148807015e 0x1ac43da4089802a 0x1eb410085470cf6 0x1f7c0448797002a) (w 0x686014880709a6 0x20140d1c08f1379 0x23c2ca41a18342 0x254c40241b18676)) (q (w 0xd6c00a87ad0362 0x17f43ef8029100e 0x1e5c0d087ed081e 0x1f7c00a87ad0112) (w 0x75c0d780408113 0x180434d874e8343 0x68406883d4835f 0xf7c3f68035081e))) (q (q (w 0x1eb422180030292 0x24c0398029002a 0x2d6404440038112 0x2c4c1a9807e806b) (w 0x26f404980730052 0x2240018093006a 0x278c3f640038886 0x1eb201ac9bd02ca)) (q (w 0x2014001801505ce 0x1fe01488070a2a 0xfa43f6835507dd 0xb4c46581eb0cce) (w 0x1a6438a8547093a 0x1e5c06a80cb01a2 0x201c40487c500fe 0x8dc28a88050052)))) (q (q (q (w 0xc00a87ad006a 0x1efc52a8714806b 0xd403080690f2e 0x18742068a86806b) (w 0x2fc06884f90e2a 0xd400a87ad137a 0x23f457840618676 0x1eb403087ed081e)) (q (w 0xd43ef835b002a 0x1992030c029100e 0x63c16786510f46 0x543d680610f2e) (w 0xd43ef835b0006 0x1992030c029100e 0x1a60148807049a 0x201c0f3849d15e1))) (q (q (w 0x18403487970052 0xe00180350fbe 0x10fa01ac5470305 0xc406406182de) (w 0xbd40dc839a80d3 0x15a03fc5250a72 0xe403380f5031a 0x35604989bc8113)) (q (w 0x3d614a81f9021d 0x27ec29f816709bd 0x16a087c2bb0a7e 0x16e16186e3018a) (w 0x15a062c14502e9 0x1fe201cc03900ce 0x4ec061414980d2 0x23403881d68187)))))) (q (q (q (q (q (w 0x5260a486f280e3 0xe20b3c3190dd9 0x2e6413a40c98192 0x13a4276816d078a) (w 0x135c04e816f0692 0x5b61e4816c813b 0x5d6338800d05fd 0x60e3c580050dc9)) (q (w 0x6863d780050de9 0x15a0d8c2b30365 0x3cc0eb40dd81ba 0x622035c06b0142) (w 0x2f402b41898b12 0x106c05f83c28367 0x8b42ea41b58682 0x2dc45541b98a9e))) (q (q (w 0x1fe0c8807e838b 0x18020e4c8d90f25 0xfb429241cb859e 0x3de2a389cb01ee) (w 0x7362008405001d 0x8dc0e38701120d 0x7465de8056839f 0x106c0a88b8b097d)) (q (w 0x119c23e86ef03a7 0x75e069870683ab 0x106c0a88b8b0389 0x3ec0b881c882a3) (w 0x119c0ea847d02a2 0x1ca20e2c6fd02e3 0x1c7416981270916 0xb4c57a41c9894e)))) (q (q (q (w 0x1e8409186bc83bf 0x16dc0e480d90996 0x20340e282f108ce 0x9720b8c47702e2) (w 0x154432c41c58a8e 0x12e02586f48393 0x4620f2c4710ddd 0x24c2cb41eb8b06)) (q (w 0x128425281f483df 0x7d63d2881483e7 0x153c20541f9857a 0x7fe23e87f683f7) (w 0x1bf2101c47d0ddd 0x7ac2cb41d583aa 0xe20f5c0290b26 0x81e0ea80f1019a))) (q (q (w 0x6aa104c4771019 0x81c0ff80d702b2 0x1edc0ea8209028a 0x2f400b40d782e2) (w 0x6ae0ea847d0fee 0x205404581630381 0x1e842c4832d049a 0x6ac06c843b0872)) (q (w 0x11f415e87f70836 0x22e06b81d508ce 0x119c0a8847d0f51 0x5c40ea808b002a) (w 0x35e2a680788117 0x150a0b1c9d50fed 0x28403584eb03d2 0x5c600381a880d7))))) (q (q (q (q (w 0x193a0d4c0070695 0x1c02d41ab800e 0x1e00380f480b7 0x3d619086070371) (w 0x8a0dcc0d30df9 0x6e438e40238252 0x20343f483f50046 0x70605e81888373)) (q (w 0x25c078802b002d 0xfec36c8141011a 0x1c7200bc07307d2 0x25e24a802b81a6) (w 0x5c06980230e39 0x27b200bc6fd0f6e 0x238c34d8847012e 0x7e2011c81b0dfa))) (q (q (w 0x8c00b86fd032e 0x238200bc80d0372 0x8e15881cb0c1e 0x5c37e89b10055) (w 0x36437e4017901a 0x1b6404681168057 0xc41478079030e 0x19c3fb80f10162)) (q (w 0x11ec24f88ad02b2 0x207412682db04fe 0x34c38e81450fae 0x211c35385d912de) (w 0xaf4045859f0d36 0x3143fb40318dfa 0x1c7401887a103fa 0x1bf43db87e901a6)))) (q (q (q (w 0x1e60e088ac8063 0x5dc37e820f0fee 0x167c40a86a70ba2 0x22c15e80310f4a) (w 0x49c18e40318dfa 0x1bf404580d30e3a 0x1bf406c80310f42 0x83c3d04031802e)) (q (w 0x69435380d90ba2 0xc400487f70dfa 0x125411a4017802e 0xc1443183ea8063) (w 0x167c42f8670811b 0x14a04bc2b305a6 0x45e0e9872708b2 0x46c37c804b0ded))) (q (q (w 0x12e00b8029015e 0xb542f88b0f0391 0x1be408d80f50efa 0xa437b80510a8e) (w 0x39408b40f587ea 0x22e429d80f50dca 0xfd401486f7095e 0x3d44ea86ee81eb)) (q (w 0x1bb400b808b0096 0x3d60e684cc8097 0x14d447683651171 0x1ebc3d881178a8e) (w 0x65e46c86e482ef 0x1bdc08b80af0de9 0x1bb400b80290116 0x7cc241800e834b))))))) (q (q (q (q (q (q (w 0x25c38c41b9894a 0x17440b941c18f62 0x19dc353815d1442 0x57648b859f11be) (w 0x22fc4b786590dc9 0x2942cf81890d4e 0x2f8c1aa82bd027a 0x1bcc37c811b0372)) (q (w 0x1bd20dcc0290dee 0x1bcc09b81b9022e 0x694025808b0dee 0x7aa09bc0170052) (w 0x5720dcc6f30b66 0x6e437382b31516 0x4dc37c86f70dde 0xa40d2804b0116))) (q (q (w 0x212025c6ed002e 0x1fc440783330162 0x21605780290256 0xc409bc0d30e11) (w 0x8c0eb40318f16 0x2142a38031025e 0x27c406c83f5002a 0x12c00a808b0b72)) (q (w 0x45c4024023802e 0xa40458023100e 0x3c2011c017015e 0x130c5d180530352) (w 0xe44f88151097a 0x159c1574031819a 0xccc29a8b4b0ad2 0x1e62042c7f1101e)))) (q (q (q (w 0x21408b88d901b2 0x2bc00a802902ee 0x5c04580230062 0x110c0ab40238096) (w 0x1f8400a87a70fca 0x8c01487e3015e 0x8e02580170116 0x4da018c0d90f15)) (q (w 0xc43d8877d05b6 0x5401487b10a8e 0xa406981c08063 0x6c43984085802a) (w 0x212097c2cf0566 0x12c01180310e76 0xb2042c08b002e 0xc404280d3012e))) (q (q (w 0x22c00b804b0046 0x1fcc07f87ee8047 0x23b40c9869a805b 0x93437a803189a6) (w 0xb2025c12b16b2 0x3fc3cc402d8f7a 0x612042cbe50136 0x43c3858097906e)) (q (w 0x134c09688ed0a6a 0x2f9404280e50dea 0x2d64095802d0886 0x12c06a837d0886) (w 0x2162dc81ee805b 0x14d408780970e29 0x201407284d311da 0xb45ac88070f2e))))) (q (q (q (q (w 0xa4221804b17ca 0x12e2d981ee805b 0x12c00486d70f51 0x20dc0c287388013) (w 0x134c4768535021e 0x1ecc0048b590f5e 0xa4016804b0f62 0x2417880848013)) (q (w 0xb604580170046 0xdf40198b590de9 0x2401682b3010b 0x2601180170116) (w 0xa440389f70f61 0x1bd41ae81e0805b 0xa404586f716b2 0x260048023002e))) (q (q (w 0x17fa04bc73b0ded 0xcc29a826304c2 0x4ac3d7803111da 0x167c16989ee8063) (w 0xa4019880f0e2e 0x34c01881378566 0x2bc00a837d0b72 0x3fc3d6415183de)) (q (w 0x110c5ac87af0062 0x1ecc095837d0236 0x2d640114031802a 0x2e144074157802e) (w 0x5de0a880310052 0x5dc39d8b850f31 0x240ab81510062 0x36404580170046)))) (q (q (q (w 0xecc41640098012 0x126c0a64017876e 0xeec00b402386c2 0x3c405e8842802f) (w 0x7440140318272 0x2d1a00ec7e90012 0x1b6423b801907f6 0x22e37e81230282)) (q (w 0x1dc1f480910db1 0x198c46b84b70ea2 0x6435386a50bb2 0x3b402284770252) (w 0x3c40b08bbd014a 0x1c7429a84910116 0x1bf40268031102a 0x2052018c0091006))) (q (q (w 0x1b6429a80710142 0x56c352809f0032 0x249c20c86470cba 0x200c20780b11256) (w 0xc43fb84710012 0x1edc00e86fd00e6 0x1fdc02681f48033 0x7400488030c1a)) (q (w 0x19140b040198032 0xaf400c401d8196 0x8dc43481748033 0x11605b81b28063) (w 0x200c247813517d9 0x19d200cc0190012 0x114078404d80ca 0x5644214071819e)))))) (q (q (q (q (q (w 0x16203bc7b7101a 0x20dc2658309095a 0x1ad435684670ba2 0x127450e89a7049e) (w 0x51412680091006 0x1c7437e8019101a 0x1edc15e87e902a6 0x1bf400c8077101a)) (q (w 0x287202cc0090f42 0x16402a881504aa 0x2440180770e3a 0x203415e86fd0f42) (w 0x44202cc1630032 0x28aa03bc397043a 0x41c36c8737039a 0x85435e807d0262))) (q (q (w 0xb3c180871d0276 0x16dc37e8019101a 0xbc440189e30fee 0x1b5c3fb407d8012) (w 0x1e8403e80588117 0x50c3a686d880b3 0xac4004880302c2 0x1edc068871d024e)) (q (w 0x16437e87f7018a 0x2a6a03ec019101a 0x1f401c80b703da 0x2440182b1024e) (w 0x34438e80c50f6e 0x6440680590fee 0x2440189e30dfa 0x3cc56c806a8073)))) (q (q (q (w 0x18d202cc0a1068e 0x174448e8b81014e 0x119c2cf86a712de 0xaf449788150a5e) (w 0x1bf401c881d0fae 0x1f0c38e8843053e 0x1e8412680091006 0x1bac529406b8dfa)) (q (w 0x9c2aa84670af6 0x16243c7834d0a5e 0x24bc11c83f9102a 0x32c0b0804d0db2) (w 0x1fa401c806b028a 0x9e37e8019101a 0xc6169849d0061 0x24401806b0072))) (q (q (w 0x1bf401387b71426 0x200c4f187f700d6 0x15404540278012 0xe437e892f102a) (w 0x1360138019101a 0x1ab42e780d70b51 0x11f42d882dd136e 0x1fdc15e8b510162)) (q (w 0x20743eb8145003a 0x6440686fd004e 0x760048803093a 0x743db82b103bd) (w 0x2a1438e849d024a 0x24401804d0f42 0x4c435e401d8db2 0x142c09e881a809b))))) (q (q (q (q (w 0xcb41c9839906aa 0x11f44db86470862 0x1543fb840f0162 0x1f5c15e87a5102a) (w 0x244018039103a 0x1bc00c880d080e 0x6601386fd003a 0x7613382a904d5)) (q (w 0x942013c06d00e1 0x543d940398012 0x21c00e406b8df2 0xb6416a8ac31132) (w 0x189418385510bea 0x1e2a00ec24d031e 0x1eba037c6e5002a 0x203a038c6f5002a))) (q (q (w 0xbda03ec6f7006e 0x543d44087891e 0x228401c408b8dde 0x4d4043812a8123) (w 0x52401c80190122 0x4fc38d40878012 0x79c3cc8091893a 0x1e6c2578597011e)) (q (w 0x225204fc5b30052 0x69c24b847f021e 0x53408b84d30046 0x46c2cb808f00e2) (w 0x9441ad82bd00d6 0x28600c812b0012 0x122c472821501e9 0x741da86db10c2)))) (q (q (q (w 0x28408d84af0c16 0x1bb41ad85b300d6 0x4ac0048251002a 0x8144ef401d8032) (w 0x54372801d0dde 0xaf400482510032 0x126c292401d810e 0x2e1c0e1859d0143)) (q (w 0x174442386a713da 0x93457182690bea 0x94408d80b78a8e 0x2f600c812b0012) (w 0x4ec07880671485 0x41c080811280cf 0x127416d89a70266 0x2f405280670e12))) (q (q (w 0x4ac0048251057a 0x2fc2033c0190dce 0x19f405380ad05aa 0x281405b8b9d15c6) (w 0x19c0c7835b057a 0x9443d3806b0236 0x21c00c812b0012 0x211200ec01d0f16)) (q (w 0x1bb41018291040a 0x19e095801513e6 0x34443a80110e11 0x5ca008c019137a) (w 0x189434d85f511f6 0x2de4f686af0cf2 0x76408082d70535 0x15a42e088fb0b3e)))))))) (q (q (q (q (q (q (w 0x2b441b818b0322 0x1ab45348201014e 0x27b43578679016e 0x440688709093a) (w 0x944035811b0a8e 0xaf43d3812b0012 0xa42008c0190dce 0x19c15e801113c2)) (q (w 0x640048251003a 0x13436a4011810e 0x1c643f8813b004e 0x1bdc3cd830113c6) (w 0x68c3ba401d8052 0x741ad82f111b2 0x23644f18792804f 0x7600e8027009b))) (q (q (w 0x4bc12381070d79 0x19e01480278f36 0x14e4423862713d9 0x2ab44a5860f0a76) (w 0x71c16882cb046e 0x3c403285e0815b 0x4c436180cf008a 0x73c372813b015a)) (q (w 0x19c08d82b111b2 0x11601482370956 0x278c022804d0fe1 0x21c00c8029003a) (w 0x7600482510022 0x743f188d90f21 0x7600880190052 0x344022c20b0e31)))) (q (q (q (w 0x1bdc01480af101e 0x94415880190052 0x1b40b0404d8012 0x127404086d30286) (w 0x254c37a80d10e2e 0xa42032c35b015e 0x64026806513c6 0x13600482510562)) (q (w 0x13401980af0fc1 0x10a026c2b10032 0xac401486f7037a 0x11fc31380f68087) (w 0x1960ae87f508de 0x288c05183d100fd 0x1a144f68a69170e 0x1a6c35188c7108e))) (q (q (w 0x19405381070b3e 0xd405682cb05a2 0x8dc1588547038e 0x94408d80430956) (w 0x8dc00c80290012 0x6f43c14035809a 0x21c00e80350dda 0x2412880110562)) (q (w 0x1b9c019811c8023 0x1ea200ec2bd084e 0x1e2c126801d053a 0x64004804b0f56) (w 0x2f3c038400986fa 0x1b9c37285b30296 0x24bc08e401d8256 0x109c00e8015006b))))) (q (q (q (q (w 0x1b5c037401d86fa 0x64004801d0116 0x12c01987ae8013 0xaf400c837d015e) (w 0x27cc01a86e6803b 0x7400c837d084e 0x2c40058070806b 0xd4095829116b2)) (q (w 0x640088009003a 0x65a004c2bd010e 0xcc03e80c700aa 0xaf4043837d0052) (w 0x2e00480110032 0xa43cd86d70fe1 0x29e42f08706803b 0x1b943c9807300b2))) (q (q (w 0x74063801d11b2 0x6400580390066 0xaf4008837d010e 0x34409b401d8012) (w 0xdf4148808508fa 0x6405780d5057a 0x240438011003a 0x2c423e82f8803b)) (q (w 0xa401388d90f26 0x74004800b0032 0x9e5bb86f48017 0x2e1415e81bd16b2) (w 0x2c00c80110072 0x15a004c01d0012 0x543d3400b81c2 0x5436d40118dda)))) (q (q (q (w 0x36c02b40158e12 0x2e1c0508a228033 0x1a8c423868513da 0x57c02b401d8d36) (w 0xbc21186888067 0x2400d402f828e 0x2401b81788037 0xde0608188806b)) (q (w 0xe616785470075 0x1bdc0b5887702c9 0x1bf201dc0090052 0x1e40234043800a) (w 0x123c3b6845e808f 0x1c8436c404d8f6e 0xc2426684671706 0x6f438e813b0952))) (q (q (w 0x136c00785b7056e 0x13403480bf0ada 0x1bf402387b70012 0x9ea007c0090086) (w 0xda021c25b0172 0x123408540378012 0x18e418285df0aba 0x11e140809b0a8e)) (q (w 0x102021c0090085 0x284a01fc0f9007e 0x3408f82a502fe 0x36440180050f6e) (w 0x2437e800f0f42 0x5407180dc801f 0x63c2a3845705b6 0x2bc01b81830256)))))) (q (q (q (q (q (w 0x1b92020c009001e 0x2642dc404d812e 0x13405580cd036a 0x2bc20d80370052) (w 0x2402082f1001e 0xadc0e7403784a2 0x156057800e8083 0x139c42640598e76)) (q (w 0x6f438c813b01e2 0x2fbc05f8003056e 0x3c01480590dee 0x15aa001c009006e) (w 0xcfc007405986b6 0x3c427385e080cb 0x52415b81cf0276 0x110c37280bf00ca))) (q (q (w 0xc3cd8055006e 0xe004800f0052 0x124008805900a9 0x3c001812b006e) (w 0xe00480030306 0x5bc021803f00ad 0x2412b84d50692 0x135445f8250806f)) (q (w 0xda021c00904ae 0xa01bc00f011e 0x136401d40438086 0xc00780350086) (w 0x1b6c21280188077 0x1bdc468888f0592 0x8dc004800d0052 0xd412b84d50086)))) (q (q (q (w 0x240018037001e 0x5244f986e68033 0x95c26a88bf0032 0x3c00180350076) (w 0x2fbc3d040038012 0x1bf400287b6801f 0x9d200cc009001e 0xe4057403582da)) (q (w 0x1f6a01bc00301f6 0xc01b85b9179e 0xc04582f1095e 0xc04581350032) (w 0xd2401a40378032 0x13a01ac0090006 0x6400482f1095e 0x5bc04780348073))) (q (q (w 0x11a01acaef0012 0x211c3308685050e 0x4ac23884bb0cb6 0xd400883f500d6) (w 0x11c425d865d106e 0xee5ac801107ea 0x123429d88950b55 0x14445c8847060a)) (q (w 0xd434d8547041a 0x20dc08282ea806b 0x16ac5ce86ad06be 0x123429d889503ba) (w 0x83402888b9011a 0x11c401a818f0a8e 0x441fa806b0076 0xdc01c812b16b2))))) (q (q (w 0x60a00cc0190136 0x6600480190072 0x9e201ac00904f5 0x2413a40378012) (w 0xee00480c08073 0xd02021c0090675 0x241a440478012 0x13e00482568093)) (w 0xd42028c0091145 0x558012 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769950938648330244),(1,1876181),(2,12953264180),(3,70124671231164953828556840),(4,53),(5,100615985447044),(6,100609676443681),(7,136351656452161),(8,136902620020800),(9,14228578388),(10,136899801382942),(11,495451490925387853),(12,15369420897),(13,136354811273369),(14,115153984739422068416053294),(15,1013398437112299536),(17,56631627538511),(18,100615985332310),(19,125356607307806),(20,2040039),(21,16644759735),(22,1121530454479732800),(23,1040457423105220809),(24,824206564927021087),(25,73752887671166672938516612),(26,134152365310100),(27,134153036513428),(28,12617810068),(29,14295408773),(30,262464748901864310168371920935),(31,1044935729870856232),(32,819742000512770089),(33,2040053),(34,69519064258391162931912764),(35,2007253),(36,2007269),(37,1121520015763841064),(38,1035927980054421545),(39,1499315),(40,819739254820864054),(41,9187478466036428816584),(42,134153036554404),(43,9798992004),(44,463918595274367017),(45,869298644212678696),(46,7416311780993061617716),(47,56631627276335),(48,1031424929914322984),(49,110510113611816),(53,16710983744),(54,84122371432488),(57,110511187370024),(58,1441187618913247249),(59,72241877916556682314448936),(61,1044962122310992038),(68,9003060530805272379432),(69,136903425425472),(71,136904835899432),(72,5192774758399917061977764306542646),(73,136904835670056),(77,1491011),(78,8523427202930135433256),(79,616562148762735615208564637736),(84,55531511914569),(85,17181909044),(87,16711983144),(89,128108608430120),(90,90718635196456),(93,846760851511083048),(95,117108257234996),(97,1013420427748515892),(100,87421443186728),(106,136903493492776),(116,127004801294376),(119,127005875298344),(125,14227914836),(126,136904768757953),(127,262474421895034897616354213954),(129,10551960999658288291871),(134,6510272577),(139,56631627579465),(140,1049465172316979241),(141,67),(144,876646),(149,16710942784),(150,32040334703983751747772482),(164,15034138720),(166,56631627595846),(167,55531042127949),(170,56631627317296),(178,16712007732),(179,8412683681492804313173),(180,1013394038529761332),(181,56631359103049),(183,125905154768936),(184,1031430430359216180),(189,8781695141206379520040),(190,127008962437172),(192,136905573867560),(193,100059853537332),(198,1098968479300739124),(202,454899300519305264),(204,118209782104196),(205,1878056575655551028),(206,9187446939737511731252),(207,136902686965800),(208,125351036977204),(211,56631627333692),(213,1121518367771648213),(214,9187491968584946090036),(215,56630553616446),(219,64684541936372975169208372),(221,1098981675117879348),(223,12282175620),(225,210014103363639),(226,59380540768318),(227,463906499908304937),(230,123709689569425),(232,720660062146707588),(235,968373985710882846),(237,7768425352015431516069052323176497),(241,56630687899679),(242,116558433886301),(243,56631157776457),(248,208913987674157),(251,46733606707241),(253,33551602622931085042335788),(261,454911395482796063),(264,100066161860671),(267,106115691372696),(279,1031427681042202664),(289,8458027278539588310483258397016108),(296,1753174),(322,990910129816936500),(326,56631627595836),(328,136903426236500),(371,463926291318890537),(377,197369250226241),(394,9445746381771073093791),(408,59377990459440),(412,1121499673590276148),(427,13208364209366274596947),(437,1121499673590530100),(443,136904298733620),(461,15053020595190753755202),(465,104465887019047),(466,117107988676660),(472,1612345298024521769),(476,1031422181135917108),(484,124807187562548),(494,195719982784580),(499,1026937826451808308),(504,208914457813083),(521,46733606707248),(530,104465886666804),(532,905311496300437556),(534,886467830881747137868582928404),(544,55529699729456),(560,210013633912919),(565,1031424930250530868),(585,454914145738219551),(610,9482639878712101863560),(615,117110606028852),(621,1013430326977044532),(627,959350842464444468),(638,968384431541919796),(667,1657385142790660173),(720,486445391383396400),(737,15091157229669456887869),(750,3547423),(751,25636429886),(760,1819512527466643500),(773,463918594066292767),(778,229255087431748),(780,3547457),(783,463906498968551455),(787,262472003526792244406432153644),(795,231453774987314),(829,3481959),(847,56631627595856),(909,1153027618217189477),(911,55531914534989),(915,15034196175),(918,1603372184301789285),(925,56629211357225),(928,7121168344774290874423),(931,56629211414576),(935,25502064705),(956,56629010030633),(957,25501999173),(986,210014103412791),(995,1878091761571389541),(997,454911394811478047),(1000,208914457567291),(1045,3416421),(1048,25501900845),(1051,3416445),(1059,3383679),(1062,10671562884),(1064,47834460569631),(1069,56631627218982),(1072,106113677393950),(1079,1153021564997255208),(1090,3449173),(1093,210013029670967),(1095,391848904930623519),(1098,262470492037476332793527459884),(1123,3383655),(1126,60479918030896),(1128,463906499908206624),(1142,25502195804),(1147,495449291633631264),(1188,486424498045157408),(1193,56631627399233),(1198,1117002665529352274),(1207,3547447),(1216,11806208975238779371537),(1228,414366903872970784),(1253,59380540882992),(1256,463918596079820838),(1257,210012559908895),(1270,25636429918),(1275,136905574064321),(1284,4058747614811979825190),(1293,56631627317286),(1302,56631627333680),(1305,25502195772),(1313,864778549898281024),(1337,1612349146651205670),(1340,47834460594207),(1342,9482639885309171630216),(1346,16644497567),(1357,3210026235789811384351),(1359,210012559884319),(1364,1612345298225913897),(1369,170428463505427),(1381,59380540883024),(1401,1657385143260405839),(1411,136351724068996),(1415,14942340134597927993410),(1421,29319919527918515347783700),(1423,14056914439506230026281),(1424,851233662195957792),(1427,1040432131183337631),(1450,47834460594196),(1452,16711983305),(1457,87971199090823),(1459,56631627595817),(1480,46733606707231),(1505,1612345298226176073),(1522,7181353014),(1534,262472003526792244406902038574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x592032c00906d5 0x2419c40678012 0x1be004837680d3 0xf22038c0090771) (w 0x241f340798012 0x1fe004842480fb 0x6ea040c0090851 0x2405540858012)) (q (w 0x2360048284810f 0x17204bc00908d5 0x24267405d8012 0x28600481708133) (w 0x5f2051c0090749 0x240d640a78012 0x2b600484fc8157 0x136a058c00909cd))) (q (q (w 0x2405f40b78012 0x2f6004819a8173 0x5ba05fc00902d1 0x2400240c18012) (w 0x31600481b6800b 0x3205ac0090169 0x240c6400d8012 0x2260048088818f)) (q (w 0x182065c009045d 0x2405d40618012 0x336004819e8177 0x16a061c0090185) (w 0x240ce405b8012 0x276004809c81af 0x60a06dc0090341 0x18c1cb40098012)))) (q (q (q (w 0x206040884c81bb 0x1eda070c0030139 0x2032071c7b10052 0x1bcc00285b9010e) (w 0xb3c0d740198032 0x3ce3db881b01db 0xc00280af0fee 0x27207ac0af0dfa)) (q (w 0x6400180f5005e 0x1bb405587e8805f 0x8c411685f0813b 0x1cec20980fa81eb) (w 0x3de0178003046e 0x3e63d480050ddd 0x4063d4806f0fed 0x4163d8806f1035))) (q (q (w 0x1edc083c0050df9 0x1b9a087c0f70217 0x43c037870901a6 0x64082877905b6) (w 0x42a017c02f01ee 0xbe07b802f0052 0x3de00180af0fed 0x30e37e80c30e39)) (q (w 0x30c0028b910f6d 0x3dc04e80af0dfa 0x3f43d4410f8032 0x1fdc07d85150e76) (w 0x43c0fb80030fb6 0x44e08581118032 0x1c24373813b00b9 0x3f43d580e30c16))))) (q (q (q (q (w 0x6408781130a2a 0x6404e8111005e 0x1407080f28033 0xdf400187f70dfa) (w 0x1eda02ec0af0032 0x1fdc37e800503ee 0x22a070c05d0006 0x3840fb80fb0e76)) (q (w 0x4aa079c00300ba 0x38412880f300b2 0x66017801900ba 0x1e82017c1311301) (w 0x1e6a02cc019015e 0xb4c3d080290e8e 0x75c02ec009046e 0x38602c80190dca))) (q (q (w 0x71c16882cb0039 0x2411b82b70e9e 0x1e6c3c987950136 0xc07087a10052) (w 0x15a00cc01900b2 0x3040248097018e 0x39c37e801d8032 0x94202cc0af0032)) (q (w 0x7437340af96aa 0x31e00187f6803b 0x16403080a5015d 0x42c02cc01901ee) (w 0x16c01f801c80c3 0x32c02c8061011e 0x31a00ec0190182 0xfe00c80030522)))) (q (q (q (w 0x6202cc5b9010d 0x25c0df406181ca 0x187c37b408f8032 0x3400e8237011e) (w 0x18436d8019014e 0x2c8401b4061811e 0x103c2388b1b014a 0x2be0308250812f)) (q (w 0x13c024848f012d 0x6c00c40978032 0xe8c504401b8dfa 0x151c468835b0592) (w 0x2d6404e808f0dee 0x184053804f0292 0x25c207801d046e 0x34057803f0036))) (q (q (w 0x3943f5401d8032 0x1b9a030c0190006 0x23da047c01d011e 0x1bcc2a384950252) (w 0x1400e812b002a 0x27dc01f801b011e 0xfe047801b0092 0x1a8446388850859)) (q (w 0x29423e859f0d36 0x1a40388547054a 0x39403080250ffa 0xa540c380a7007e) (w 0x13c00d808f0142 0x274400840258032 0xc5ac86f70522 0xa540c38005003a)))))) (q (q (q (q (q (w 0x23c05080a7009e 0xe01280190036 0x11c04c808500ad 0xec05a80348033) (w 0x3c406401b808e 0x3e401802b0f6e 0x28c02b80b50071 0x16c00c401d8132)) (q (w 0x3a00cc04f01ce 0x9602c800f820e 0xd60d5872700a5 0x1f943f1847701fd) (w 0x36a01cc0030fc2 0xd424580030d3e 0x26c01c86f707ea 0x1417880290032))) (q (q (w 0x660078025019a 0x1417881670115 0x9406680190006 0x9400286f3001e) (w 0x35c0cc401984a2 0x1bd417386f6806b 0x3d201cc0030dce 0x70c5b3885b161e)) (q (w 0x19ec33f86b10a6e 0x2aa42a3818f118e 0x26c06d812b00d6 0xee00182f10502) (w 0x37c01a812d0ddd 0x46c06d812b0dca 0xec5f2800505e2 0x6400780250006)))) (q (q (q (w 0x6ac23e87ec804b 0x122c58f88ed08ce 0x201c2a38b670a6a 0x3c0148025100a) (w 0x3e12880030032 0xe5a00cc7b7021a 0x62012c09300e6 0x41c00cc5b9010e)) (q (w 0x24c06e801c806b 0x1bb4152835507d2 0x2d9c146814d1596 0x36c095853502d6) (w 0x3c01a8003091e 0xd600c800505e2 0x211c37e84610255 0x36c0f288ed0d36))) (q (q (w 0xd4001800505e2 0x110c0a4800f0032 0x324078400f801e 0x2664233808c8033) (w 0x2e4415b81270fee 0x23201ac0d30e3a 0x6201dc0b914fa 0xca00cc13b0172)) (q (w 0x3c45b180810162 0xc02380b90276 0x1be400287b28067 0x13c00d8b06807f) (w 0x14e11b84408093 0x1e8437e803504a1 0xd40158250806b 0x1e6439d880e8057))))) (q (q (q (q (w 0x17438340358006 0x2b409d803500a6 0x9440078029019a 0x2e443f740598056) (w 0x17600187990e2e 0x69c4a481270e31 0x1741088535056e 0x46406980890076)) (q (w 0xa4043806700b2 0x3c01582510086 0xdfc30a40598006 0x254c2ef81c50d5a) (w 0xe406686ed0a6a 0x1bd437286f7059e 0xac01482f100b2 0xadc0d340398006))) (q (q (w 0x61c14a82c900b3 0x1bdc2a382f314e6 0xe402780d90dea 0xc015802904a2) (w 0x203c07687ee8057 0x7ea01cc0030f32 0x16ac41888ed0fa2 0x183c3088847106e)) (q (w 0x1cec07d405d8a6a 0x11f408040618f26 0x4404481170076 0x3342c985950dce) (w 0x42c095804300de 0xc015800f01b6 0x205403787ae8023 0x2bcc44a403b8006)))) (q (q (q (w 0x23b40f8867f08fe 0x2c7c42d83f1118e 0x1de40c78b671552 0x1e2c01481050a8e) (w 0x14d404d87b30f6e 0x42a033c00f0076 0x3c008806700de 0x1a402b40678056)) (q (w 0x2c7c51980e7054a 0x10c06f802d0a8e 0xec29a84af0f6e 0x46008800f0056) (w 0x44002806f0df9 0x16128800f00ce 0x143e581090925 0x205401480348023))) (q (q (w 0x1b404a402b8006 0x1b4c0418143039a 0x2a6c03a81150456 0x1c5c15b849d024e) (w 0x186400280b70032 0x3c2ef86b50bba 0xb3c40a8029101e 0x1e6401586f50006)) (q (w 0x1dc0bd402d8006 0x18c05980e906e6 0x18f40108000806b 0xff455983dd09be) (w 0x8ec38f896f1056 0x28b40e286b50d5a 0x3c25782cf0f6a 0x134c2a380230a6a))))))) (q (q (q (q (q (q (w 0x254c1b182f31786 0x13140124001800a 0x1b94437805100e6 0xd5404e80010f42) (w 0x144a982f31786 0x3c01684270136 0x9615b80448043 0x1401486f70032)) (q (w 0x1f2c3d0403b801e 0x1bf400c871d024e 0x116007802d000a 0xb402280210075) (w 0xb422087a08043 0x1e6a01dc021046e 0x13402980330082 0x84007803b0052))) (q (q (w 0x1dec5fe4021805a 0x2d9c0aa8b1f0762 0x151c26982f30b42 0x1fa2016c79d0f36) (w 0x29e423e80c30152 0x1400788150fee 0x742019c0030042 0x7c03680bf019e)) (q (w 0xbc38c86d50dee 0x1fc415b805d14f2 0x3c16780010242 0xf2000c029000a) (w 0x286c16882cb0466 0xadc4a981a702aa 0xe4000879d0f36 0x8404d80330052)))) (q (q (q (w 0x222c0a786268003 0x153c2a682430d5a 0x26c016401f856a 0xac0028535046e) (w 0xb601980290002 0x6544668121003d 0xcc401682cf05ce 0xac030840f0a6a)) (q (w 0x140108001046e 0xd5c31b40018136 0x1a6c3508283118e 0x28cc0d3828d1436) (w 0x86000810a803f 0x1424e80110519 0x16cc430871a8023 0x4400a80190dce))) (q (q (w 0x3c25780db0256 0x7c00240198006 0x6200fc4d30a8e 0x1e4200cc0210002) (w 0x643c5804b013e 0x840008005001e 0x4452180148033 0x7c15286e70176)) (q (w 0x46001812b01b6 0x442d987410e35 0x12bc06d80f90256 0x240018005001e) (w 0x2600080210032 0x23b40f880170c4d 0x17c58f885b05aa 0x63c5b3877909a6))))) (q (q (q (q (w 0xfc09585350a8e 0x404d800501b6 0x4600180210012 0x16cc3cd809116cd) (w 0x1e843c587990052 0x12bc00080090022 0x60018005001e 0xadc10580490e39)) (q (w 0xc0008815000a 0x1ab43e380548013 0x414689ed054a 0x4600188150a6a) (w 0x401a805b0039 0x1274583871c8033 0x1edc00c881b0022 0x6c02380050012))) (q (q (w 0x28ca004c001009e 0x19fc358839b0b86 0x19ec00b8497106e 0x45c0088677118e) (w 0x151c01184d31786 0x14d43eb881d000a 0x23b2008c003102a 0x177441b8a330206)) (q (w 0x2a7c24e86b50d5a 0xa5458382c90e3a 0x1fa4008881b01de 0x14023801b0012) (w 0xc0008815009e 0x272c0ed810a8013 0x207424e828d13da 0x1401185350fae)))) (q (q (q (w 0x3c0618003102a 0x12008c0090fee 0xb2400487f710a2 0x206c02780ef052a) (w 0x1e200bc0010022 0x2c1c03d80b5000e 0x2cc00b871d164e 0x13c008881b01de)) (q (w 0x1fdc207895d0002 0xc40a80050012 0x40188004800f 0x2003c10b000e) (w 0x1e003871d150a 0x203c3f081e30e2d 0xc0038029000a 0x2402c80248013))) (q (q (w 0x6fc075807f0592 0x110c00d80d500fa 0x1c014804f000a 0x2aa004c0030002) (w 0x1c5c24e818103ce 0x1400786f5101e 0xc00380430052 0x3c066809c8023)) (q (w 0x274c38c4017800e 0x2f433b86ad1786 0x140098011002e 0x2400080070052) (w 0x20ac39680648013 0x177c0d386ad054a 0x29cc0c382950592 0x1c027854705e6)))))) (q (q (q (q (w 0x5a008c5350002 0x14095801503c6 0x2a004c009000e 0x13c00d80d500fa) (w 0xc0048001000e 0x4e06880008017 0xa437b80110de9 0xc0048013000e)) (q (w 0x5e06680068023 0x16cc02d82e50629 0x240008007001e 0x19dc5e180e28013) (w 0x243d787a7017a 0x2c00b82910022 0xc0008007000a 0x61c42d80268013))) (q (q (w 0x13c46882c9052a 0x140048237111e 0x2e0018001001a 0x2c38c80130ded) (w 0x8dc44780070052 0x400680050012 0x1b9c10b80c48017 0xa940098069006e)) (q (w 0x2c7c24e8a33002a 0x110c06d853516ce 0x1c021804f000a 0x151c00580090002) (w 0x1bc00740018006 0x43d84003800e 0x1c014800b0006 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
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
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4128,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1108 85),Z2046,Z3572⟩,⟨(R (R Z298 u69 69) u78 78),Z1341,Z2356,Z3827⟩,⟨(R u14 Z678 14),(R (R Z1632 u28 28) u64 64),(R Z2642 u123 123),Z3962⟩,⟨Z929,Z1822,(R (R u121 Z2945 121) u123 123),Z4042⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1167 85),(R u121 Z2102 121),Z3639⟩,⟨(R u75 (R u65 Z447 65) 75),(R u85 Z1488 85),Z2409,Z3876⟩,⟨Z774,(R u37 (R u1 Z1677 1) 37),(R Z2698 u120 120),Z3982⟩,⟨Z971,(R u101 Z1891 101),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z4062 u60 60)⟩⟩,⟨⟨(R u65 Z117 65),Z1219,(R Z2169 u108 108),Z3708⟩,⟨Z505,Z1527,Z2475,Z3901⟩,⟨Z820,Z1750,(R (R Z2801 u120 120) u126 126),Z3999⟩,⟨Z1018,(R u101 Z1934 101),Z3321,Z4083⟩⟩,⟨⟨Z176,Z1293,(R u101 Z2317 101),Z3761⟩,⟨(R u75 Z555 75),Z1582,(R (R Z2565 u52 52) u58 58),(R Z3922 u12 12)⟩,⟨Z897,Z1782,(R (R u56 Z2883 56) u64 64),Z4023⟩,⟨(R u85 Z1064 85),(R u101 Z1986 101),Z3491,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4135,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1112 85),(R Z2058 u120 120),Z3578⟩,⟨Z336,(R (R (R Z1364 u11 11) u28 28) u59 59),(R (R Z2381 u78 78) u126 126),Z3832⟩,⟨(R u14 Z687 14),Z1646,Z2675,Z3966⟩,⟨Z941,(R (R Z1843 u44 44) u52 52),(R u121 Z2980 121),(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z65 65),Z1180,Z2135,Z3652⟩,⟨(R u14 Z466 14),(R u14 Z1506 14),Z2417,Z3880⟩,⟨(R u14 Z781 14),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2719 21) 37),Z3986⟩,⟨Z982,(R u101 Z1896 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4068⟩⟩,⟨⟨(R u65 Z127 65),(R Z1231 u120 120),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3715⟩,⟨(R u75 Z539 75),Z1553,(R Z2483 u108 108),Z3905⟩,⟨Z830,Z1755,(R u56 Z2812 56),Z4003⟩,⟨Z1027,(R u101 Z1940 101),Z3328,Z4087⟩⟩,⟨⟨Z182,(R (R Z1311 u28 28) u58 58),(R u62 Z2332 62),Z3775⟩,⟨(R u75 Z559 75),Z1591,Z2589,(R Z3926 u12 12)⟩,⟨Z903,Z1796,(R u57 Z2927 57),Z4027⟩,⟨(R u85 Z1069 85),Z2011,Z3510,(R Z4111 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1133 21),(R u57 Z2070 57),Z3615⟩,⟨Z401,(R u75 Z1381 75),Z2389,Z3840⟩,⟨Z740,(R Z1653 u92 92),Z2682,Z3970⟩,⟨Z946,(R Z1865 u108 108),(R (R Z3100 u92 92) u123 123),Z4053⟩⟩,⟨⟨(R u65 Z69 65),(R u56 Z1195 56),(R Z2142 u58 58),Z3658⟩,⟨(R u14 Z478 14),(R u14 Z1512 14),Z2437,Z3884⟩,⟨(R u14 Z791 14),Z1724,(R u101 (R u85 Z2746 85) 101),Z3991⟩,⟨Z989,(R u37 Z1906 37),(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4072⟩⟩,⟨⟨Z141,(R u57 Z1245 57),(R u75 Z2214 75),Z3721⟩,⟨(R u75 Z544 75),(R u63 Z1562 63),Z2488,Z3909⟩,⟨(R u21 (R u1 Z849 1) 21),Z1761,(R u63 Z2823 63),(R Z4011 u60 60)⟩,⟨(R Z1037 u92 92),(R u37 Z1960 37),Z3339,Z4092⟩⟩,⟨⟨Z186,Z1319,(R u62 Z2341 62),Z3782⟩,⟨(R (R Z617 u92 92) u108 108),Z1606,Z2593,(R Z3930 u12 12)⟩,⟨Z921,Z1800,(R u121 Z2932 121),Z4034⟩,⟨(R u21 Z1078 21),(R u56 Z2023 56),Z3524,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4149,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1157 85),(R u57 Z2083 57),Z3619⟩,⟨(R u75 (R u65 Z434 65) 75),(R u21 Z1452 21),(R u63 Z2398 63),Z3868⟩,⟨(R u75 Z762 75),(R Z1658 u92 92),Z2689,Z3974⟩,⟨Z967,(R Z1870 u108 108),(R (R Z3155 u126 126) u127 127),Z4057⟩⟩,⟨⟨Z88,(R u56 Z1201 56),(R Z2165 u108 108),Z3670⟩,⟨Z495,(R u14 Z1517 14),(R (R Z2460 u44 44) u64 64),Z3897⟩,⟨Z809,Z1729,(R u62 (R u56 Z2767 56) 62),Z3995⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1911 37),(R (R (R Z3314 u120 120) u126 126) u127 127),Z4079⟩⟩,⟨⟨Z160,(R u121 Z1268 121),(R u101 Z2304 101),Z3756⟩,⟨(R u75 Z548 75),(R u63 Z1571 63),Z2541,(R Z3915 u60 60)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1771,(R u56 Z2862 56),Z4019⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),Z3458,(R Z4098 u60 60)⟩⟩,⟨⟨(R u14 Z261 14),(R Z1337 u92 92),(R u62 Z2346 62),Z3787⟩,⟨(R (R Z665 u69 69) u78 78),(R (R Z1628 u28 28) u64 64),(R (R Z2618 u52 52) u59 59),(R Z3934 u12 12)⟩,⟨Z925,Z1814,(R u121 Z2941 121),Z4038⟩,⟨(R u85 Z1104 85),(R u56 Z2030 56),Z3566,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4130 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1109 85),Z2048,Z3574⟩,⟨Z300,Z1352,Z2366,Z3828⟩,⟨(R u14 Z681 14),Z1636,(R Z2644 u123 123),Z3963⟩,⟨Z930,(R (R Z1839 u44 44) u52 52),(R u121 Z2974 121),Z4043⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1168 85),(R u121 Z2106 121),Z3645⟩,⟨(R u65 Z450 65),(R u85 Z1490 85),Z2412,Z3877⟩,⟨Z777,(R u37 (R u1 Z1678 1) 37),Z2700,Z3983⟩,⟨Z972,(R u101 Z1892 101),(R u62 (R (R Z3183 u58 58) u61 61) 62),Z4065⟩⟩,⟨⟨(R u65 Z118 65),Z1222,Z2170,Z3710⟩,⟨(R Z506 u78 78),Z1537,Z2477,Z3902⟩,⟨Z821,Z1752,(R (R Z2803 u120 120) u126 126),Z4000⟩,⟨Z1019,(R u101 Z1936 101),Z3322,Z4084⟩⟩,⟨⟨Z177,Z1294,(R u101 Z2320 101),Z3762⟩,⟨(R u75 Z556 75),Z1584,(R (R Z2567 u52 52) u58 58),(R Z3923 u12 12)⟩,⟨Z898,Z1785,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4024⟩,⟨(R u85 Z1065 85),(R u101 Z1987 101),Z3501,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4136,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,(R Z2061 u120 120),Z3579⟩,⟨(R Z352 u69 69),(R (R (R Z1365 u11 11) u28 28) u59 59),Z2382,Z3833⟩,⟨(R u14 Z694 14),Z1647,Z2676,Z3967⟩,⟨Z943,(R (R Z1844 u44 44) u52 52),(R u121 Z2981 121),Z4050⟩⟩,⟨⟨(R u65 Z66 65),Z1182,(R (R Z2138 u44 44) u58 58),Z3653⟩,⟨Z469,(R u62 Z1507 62),(R Z2432 u127 127),Z3881⟩,⟨Z785,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),Z3987⟩,⟨Z983,(R u101 Z1898 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4069⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),Z1235,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3716⟩,⟨(R u75 Z541 75),(R u63 Z1557 63),(R Z2484 u108 108),Z3906⟩,⟨(R u21 (R u1 Z836 1) 21),Z1757,(R u56 Z2813 56),Z4004⟩,⟨Z1031,(R u101 Z1941 101),Z3331,Z4088⟩⟩,⟨⟨Z183,(R (R Z1312 u28 28) u58 58),(R u62 Z2335 62),Z3776⟩,⟨(R u75 Z560 75),Z1596,Z2590,(R Z3927 u12 12)⟩,⟨Z904,Z1797,(R u57 Z2928 57),Z4028⟩,⟨(R u85 Z1073 85),Z2016,Z3512,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4143,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1140 21),(R u57 Z2074 57),Z3616⟩,⟨Z403,(R u75 Z1384 75),(R u63 Z2390 63),Z3841⟩,⟨(R Z747 u11 11),(R Z1654 u92 92),Z2683,Z3971⟩,⟨Z954,(R Z1866 u108 108),(R (R (R Z3101 u92 92) u108 108) u123 123),Z4054⟩⟩,⟨⟨(R u65 Z70 65),(R u56 Z1197 56),(R (R Z2143 u44 44) u58 58),Z3660⟩,⟨Z479,(R u62 Z1513 62),(R (R Z2456 u44 44) u64 64),Z3885⟩,⟨(R u14 Z792 14),Z1726,Z2753,Z3992⟩,⟨Z990,(R u37 Z1907 37),Z3309,Z4073⟩⟩,⟨⟨Z148,(R u57 Z1248 57),(R (R Z2217 u108 108) u123 123),Z3722⟩,⟨(R u75 Z545 75),(R u63 Z1563 63),(R u57 Z2490 57),Z3910⟩,⟨(R u85 (R u65 Z862 65) 85),Z1763,(R u63 Z2824 63),(R Z4012 u60 60)⟩,⟨(R Z1039 u92 92),(R u37 Z1961 37),Z3341,Z4093⟩⟩,⟨⟨Z187,Z1332,(R u14 Z2342 14),Z3783⟩,⟨Z618,Z1608,Z2594,(R Z3931 u12 12)⟩,⟨Z922,Z1801,(R u121 Z2933 121),Z4035⟩,⟨(R u21 Z1081 21),(R u56 Z2025 56),Z3525,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4151 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1158 85),(R u121 Z2093 121),Z3620⟩,⟨(R u65 Z437 65),(R Z1470 u61 61),(R u63 Z2399 63),Z3873⟩,⟨(R u75 Z763 75),Z1659,Z2693,Z3976⟩,⟨Z968,(R u37 (R Z1888 u5 5) 37),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4058⟩⟩,⟨⟨(R u1 Z92 1),(R u56 Z1202 56),(R Z2166 u108 108),Z3680⟩,⟨Z499,(R u62 Z1518 62),(R (R Z2461 u44 44) u64 64),Z3898⟩,⟨Z810,Z1732,(R u62 (R u56 Z2768 56) 62),Z3996⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1913 37),Z3317,Z4080⟩⟩,⟨⟨(R Z163 u12 12),(R u121 Z1271 121),(R u101 Z2307 101),Z3758⟩,⟨(R u75 Z550 75),(R u63 Z1572 63),Z2551,(R Z3919 u12 12)⟩,⟨Z883,Z1773,(R u56 Z2863 56),Z4020⟩,⟨(R u85 Z1060 85),(R u37 Z1974 37),Z3465,Z4103⟩⟩,⟨⟨(R u14 Z262 14),(R Z1338 u92 92),(R u14 Z2347 14),Z3789⟩,⟨(R (R Z666 u69 69) u78 78),(R (R Z1629 u28 28) u64 64),(R (R Z2619 u52 52) u59 59),(R Z3935 u12 12)⟩,⟨Z926,Z1817,(R u121 Z2942 121),Z4039⟩,⟨(R u85 Z1105 85),(R u56 Z2031 56),Z3568,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4133,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1110 85),Z2052,Z3575⟩,⟨Z331,(R (R Z1362 u11 11) u28 28),(R (R Z2378 u78 78) u126 126),Z3829⟩,⟨(R u14 Z683 14),Z1640,(R Z2645 u123 123),Z3964⟩,⟨Z932,(R Z1841 u52 52),(R u121 Z2975 121),Z4044⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1169 85),Z2112,Z3649⟩,⟨Z459,Z1500,Z2413,Z3878⟩,⟨(R u14 Z779 14),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z3984⟩,⟨Z980,(R u101 Z1894 101),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z4066⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),Z1225,Z2181,Z3712⟩,⟨(R Z507 u78 78),(R (R Z1550 u78 78) u126 126),Z2481,Z3903⟩,⟨Z822,Z1753,Z2806,Z4001⟩,⟨Z1021,(R u101 Z1937 101),Z3325,Z4085⟩⟩,⟨⟨Z178,Z1305,Z2325,Z3763⟩,⟨(R u75 Z557 75),Z1585,Z2583,(R Z3924 u12 12)⟩,⟨Z899,Z1787,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4025⟩,⟨(R u85 Z1066 85),(R u101 Z1996 101),Z3508,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4138 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1130 21),Z2064,Z3591⟩,⟨Z353,(R (R (R Z1366 u11 11) u28 28) u59 59),(R u63 Z2385 63),Z3835⟩,⟨(R u14 Z697 14),Z1648,Z2677,Z3968⟩,⟨Z944,Z1850,(R u121 Z2982 121),Z4051⟩⟩,⟨⟨(R u65 Z67 65),(R u56 Z1189 56),(R (R Z2140 u44 44) u58 58),Z3654⟩,⟨(R u14 Z476 14),(R u62 (R u14 Z1510 14) 62),(R Z2434 u127 127),Z3882⟩,⟨Z786,Z1712,(R u101 (R u85 Z2742 85) 101),Z3988⟩,⟨Z985,(R u101 Z1901 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4070⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R u57 Z1239 57),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3718⟩,⟨(R u75 Z542 75),Z1559,(R Z2486 u108 108),Z3907⟩,⟨(R u21 (R u1 Z842 1) 21),Z1758,(R u63 (R u56 Z2814 56) 63),Z4007⟩,⟨Z1034,Z1957,Z3333,Z4089⟩⟩,⟨⟨Z184,(R Z1313 u58 58),(R u14 Z2336 14),Z3778⟩,⟨(R u75 Z564 75),(R Z1603 u127 127),Z2591,(R Z3928 u12 12)⟩,⟨Z906,Z1798,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4029⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u56 Z2017 56),Z3515,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4145 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1144 21),(R u57 Z2076 57),Z3617⟩,⟨Z404,(R (R Z1389 u92 92) u123 123),(R u63 Z2392 63),Z3854⟩,⟨(R Z749 u11 11),(R Z1655 u92 92),Z2687,Z3972⟩,⟨Z956,(R Z1868 u108 108),(R (R (R Z3102 u92 92) u108 108) u123 123),Z4055⟩⟩,⟨⟨(R u65 Z71 65),Z1199,Z2152,Z3665⟩,⟨Z488,(R u62 Z1515 62),(R (R Z2458 u44 44) u64 64),Z3886⟩,⟨(R u14 Z793 14),Z1727,(R u62 (R u56 Z2764 56) 62),Z3993⟩,⟨Z995,(R u37 Z1908 37),(R (R (R Z3311 u120 120) u126 126) u127 127),Z4074⟩⟩,⟨⟨Z151,(R u57 Z1251 57),(R u37 Z2278 37),Z3724⟩,⟨(R u75 Z546 75),(R u63 Z1566 63),Z2511,Z3911⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,(R (R Z2853 u120 120) u127 127),Z4017⟩,⟨(R Z1040 u92 92),(R u37 Z1969 37),Z3351,Z4094⟩⟩,⟨⟨Z190,(R Z1335 u92 92),(R u62 Z2343 62),Z3784⟩,⟨(R u14 Z621 14),Z1609,(R (R Z2615 u52 52) u59 59),(R Z3932 u12 12)⟩,⟨Z923,Z1808,(R u121 Z2934 121),Z4036⟩,⟨(R u21 Z1085 21),(R u56 Z2028 56),Z3563,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4156 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1159 85),(R u121 Z2096 121),Z3632⟩,⟨(R u75 (R u65 Z443 65) 75),(R u85 Z1475 85),(R u63 Z2401 63),Z3874⟩,⟨(R u75 Z767 75),(R u37 (R u1 Z1666 1) 37),(R Z2694 u120 120),(R Z3978 u60 60)⟩,⟨Z969,(R u101 Z1889 101),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z4059⟩⟩,⟨⟨(R u1 Z104 1),Z1213,(R Z2167 u108 108),Z3690⟩,⟨Z500,(R u62 (R u14 Z1519 14) 62),Z2464,Z3899⟩,⟨Z811,Z1734,(R u62 Z2770 62),Z3997⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1932 101),Z3318,Z4081⟩⟩,⟨⟨Z172,Z1282,(R u101 Z2310 101),Z3759⟩,⟨(R u75 Z551 75),(R u63 Z1573 63),(R (R Z2562 u52 52) u58 58),(R Z3920 u12 12)⟩,⟨Z894,Z1774,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4021⟩,⟨(R u85 Z1061 85),Z1983,Z3467,Z4104⟩⟩,⟨⟨Z285,Z1339,(R u62 (R u14 Z2348 14) 62),Z3792⟩,⟨(R Z670 u69 69),(R Z1630 u64 64),Z2630,(R (R Z3937 u12 12) u60 60)⟩,⟨Z927,Z1818,(R u121 Z2943 121),Z4040⟩,⟨(R u85 Z1106 85),Z2033,Z3569,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4134,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1111 85),Z2055,Z3577⟩,⟨Z334,(R (R Z1363 u28 28) u59 59),(R (R Z2379 u78 78) u126 126),Z3830⟩,⟨(R u14 Z684 14),Z1641,(R Z2646 u123 123),Z3965⟩,⟨Z936,(R (R Z1842 u44 44) u52 52),(R u121 Z2976 121),Z4045⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1170 85),Z2117,Z3651⟩,⟨(R u14 Z465 14),(R u62 Z1504 62),Z2415,Z3879⟩,⟨(R u14 Z780 14),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),Z3985⟩,⟨Z981,(R u101 Z1895 101),(R u63 Z3231 63),Z4067⟩⟩,⟨⟨(R u65 Z126 65),(R Z1230 u120 120),(R (R Z2191 u44 44) u59 59),Z3713⟩,⟨(R Z510 u78 78),(R (R Z1551 u78 78) u126 126),(R Z2482 u108 108),Z3904⟩,⟨(R Z824 u78 78),Z1754,(R u63 (R u56 Z2811 56) 63),Z4002⟩,⟨Z1022,(R u101 Z1939 101),Z3327,Z4086⟩⟩,⟨⟨Z181,(R (R Z1310 u28 28) u58 58),Z2329,Z3774⟩,⟨(R u75 Z558 75),Z1587,Z2588,(R Z3925 u12 12)⟩,⟨Z901,Z1788,(R u57 Z2926 57),Z4026⟩,⟨(R u85 Z1068 85),(R u101 Z1998 101),Z3509,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4141,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1131 21),(R u57 Z2067 57),Z3614⟩,⟨Z400,(R (R Z1367 u11 11) u59 59),(R u63 Z2388 63),Z3837⟩,⟨Z724,Z1652,Z2681,Z3969⟩,⟨Z945,Z1860,(R (R Z3099 u108 108) u123 123),Z4052⟩⟩,⟨⟨(R u65 Z68 65),(R u56 Z1191 56),(R (R Z2141 u44 44) u58 58),Z3656⟩,⟨(R u14 Z477 14),Z1511,Z2435,Z3883⟩,⟨Z787,Z1723,(R u101 (R u85 Z2745 85) 101),Z3990⟩,⟨Z988,(R u101 (R Z1904 u69 69) 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4071⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1242 57),(R (R Z2196 u11 11) u59 59),Z3719⟩,⟨(R u75 Z543 75),(R u63 Z1560 63),(R Z2487 u108 108),Z3908⟩,⟨(R u21 (R u1 Z847 1) 21),Z1760,(R u63 (R u56 Z2815 56) 63),Z4008⟩,⟨(R Z1036 u92 92),(R u37 Z1959 37),Z3337,Z4090⟩⟩,⟨⟨Z185,(R (R Z1314 u28 28) u58 58),(R u62 (R u14 Z2339 14) 62),Z3780⟩,⟨(R u75 Z592 75),(R Z1605 u127 127),Z2592,(R Z3929 u12 12)⟩,⟨Z920,Z1799,(R u121 Z2931 121),(R Z4031 u60 60)⟩,⟨(R u21 Z1077 21),(R u56 Z2019 56),Z3521,Z4116⟩⟩⟩,⟨⟨⟨⟨Z35,Z4148,Z35,Z35⟩,(R u85 Z1156 85),(R u57 Z2080 57),Z3618⟩,⟨Z405,(R u21 Z1449 21),(R u63 Z2394 63),Z3861⟩,⟨(R u75 Z751 75),(R Z1657 u92 92),Z2688,Z3973⟩,⟨Z957,(R Z1869 u108 108),(R (R (R Z3103 u92 92) u108 108) u123 123),Z4056⟩⟩,⟨⟨Z87,(R u56 Z1200 56),(R Z2164 u108 108),Z3668⟩,⟨Z489,(R u62 (R u14 Z1516 14) 62),(R Z2459 u64 64),(R Z3895 u12 12)⟩,⟨Z808,Z1728,(R u56 Z2765 56),Z3994⟩,⟨(R Z1010 u28 28),(R u37 Z1910 37),(R (R (R Z3312 u120 120) u126 126) u127 127),(R Z4076 u60 60)⟩⟩,⟨⟨Z154,(R u121 Z1265 121),(R Z2299 u61 61),Z3737⟩,⟨(R u75 Z547 75),(R u63 Z1569 63),(R u121 Z2516 121),Z3913⟩,⟨(R u85 (R u65 Z873 65) 85),Z1770,(R (R Z2856 u120 120) u127 127),Z4018⟩,⟨(R Z1041 u92 92),(R u37 Z1970 37),Z3456,(R Z4097 u60 60)⟩⟩,⟨⟨Z247,(R Z1336 u92 92),(R u62 (R u14 Z2345 14) 62),Z3786⟩,⟨(R u14 Z622 14),(R Z1627 u28 28),(R (R Z2616 u52 52) u59 59),(R Z3933 u12 12)⟩,⟨Z924,Z1813,(R u121 Z2939 121),Z4037⟩,⟨(R u85 Z1103 85),Z2029,Z3564,(R Z4121 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4157 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1166 85),(R u121 Z2100 121),Z3635⟩,⟨(R u75 (R u65 Z446 65) 75),(R u85 Z1482 85),(R u63 Z2402 63),Z3875⟩,⟨(R u75 Z769 75),(R u37 (R u1 Z1672 1) 37),(R Z2696 u120 120),Z3981⟩,⟨Z970,(R u101 Z1890 101),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z4060⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),Z1216,Z2168,Z3707⟩,⟨Z501,(R u62 (R u14 Z1520 14) 62),Z2469,Z3900⟩,⟨Z813,Z1749,(R u62 Z2771 62),Z3998⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1933 101),Z3319,Z4082⟩⟩,⟨⟨Z175,Z1288,(R u101 Z2311 101),Z3760⟩,⟨(R u75 Z554 75),Z1580,(R (R Z2563 u52 52) u58 58),(R Z3921 u12 12)⟩,⟨Z896,Z1775,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4022⟩,⟨(R u85 Z1062 85),(R u101 Z1985 101),Z3488,Z4105⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R Z1340 u92 92),(R u62 (R u14 Z2349 14) 62),Z3826⟩,⟨(R u14 Z677 14),(R (R Z1631 u28 28) u64 64),(R Z2641 u123 123),Z3961⟩,⟨Z928,Z1819,(R u121 Z2944 121),Z4041⟩,⟨(R u85 Z1107 85),Z2042,Z3570,Z4127⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
