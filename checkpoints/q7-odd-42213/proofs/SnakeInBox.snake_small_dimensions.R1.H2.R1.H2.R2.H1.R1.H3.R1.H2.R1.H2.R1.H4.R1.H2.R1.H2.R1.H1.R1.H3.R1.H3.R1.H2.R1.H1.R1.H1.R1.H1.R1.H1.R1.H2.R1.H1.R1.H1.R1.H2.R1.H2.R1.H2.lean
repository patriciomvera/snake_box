import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2611072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9664225296) (lf 57349) (lf 57349)) (lf 1532077) (lf 1794243) (lf 1153054011597390000)) (node (node (lf 79790579942186610048679940) (lf 15033720928) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1080961229026328720) (lf 6107619411) (lf 141304358969569)) (node (node (lf 47830433718291) (lf 15436636262) (lf 47830433718291) (lf 47830433718291)) (lf 4228358203) (lf 69825498701911) (lf 3260715)) (node (node (lf 29140078370853) (lf 17047683198) (lf 29140078370853) (lf 29140078370853)) (lf 1859779) (lf 1941739) (lf 3342685))) (node (node (node (lf 873787397950718084) (lf 100065759117336) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 5436465223) (lf 17181909176)) (node (node (lf 113809185431687) (lf 11274838056) (lf 113809185431687) (lf 113809185431687)) (lf 1387141674136125476) (lf 14430134471) (lf 3416479)) (node (node (lf 118209782145171) (lf 13422649416) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860085) (lf 140202699579599) (lf 3522871)) (node (lf 56628003282983) (lf 56629748359175) (lf 16980484301) (lf 3408231))) (node (node (node (lf 11074183301) (lf 11274616860) (lf 11074183301) (lf 11074183301)) (lf 91277957943850287122137102) (lf 1712209) (lf 141304224768237)) (node (node (lf 10403094675) (lf 12080283700) (lf 10403094675) (lf 10403094675)) (lf 1396149973036711974) (lf 123159665246360) (lf 3227927)) (node (node (lf 10268876937) (lf 126458199326806) (lf 10268876937) (lf 10268876937)) (lf 138551150149804) (lf 1892579) (lf 3260743)) (node (lf 127005875364007) (lf 8486466157489704943750) (lf 132507192058063) (lf 3482023))) (node (node (node (lf 11208417415) (lf 11274616867) (lf 11208417415) (lf 11208417415)) (lf 62125695672361) (lf 123709085573265) (lf 14093884496544365527102)) (node (node (lf 29138736029701) (lf 126456051843126) (lf 29138736029701) (lf 29138736029701)) (lf 855785096552431766) (lf 6510256205) (lf 3227941)) (node (node (lf 999903581619568790) (lf 131956831289446) (lf 999903581619568790) (lf 999903581619568790)) (lf 1144019321196298414) (lf 131407143297191) (lf 3178833)) (node (lf 101716168335525) (lf 14027399367) (lf 13577312605488510992464) (lf 3473789)))) (node (node (node (node (lf 286727) (lf 117657408552976) (lf 286727) (lf 286727)) (lf 1925295) (lf 663629) (lf 811091)) (node (node (lf 92919001325701) (lf 1925155) (lf 92919001325701) (lf 92919001325701)) (lf 3557187603) (lf 14698569875) (lf 141304224686305)) (node (node (lf 47832446984211) (lf 16107044931) (lf 47832446984211) (lf 47832446984211)) (lf 12685107355) (lf 12913153249393756520526) (lf 3211569)) (node (lf 99517413531813) (lf 46734412128261) (lf 1941613) (lf 3375457))) (node (node (node (lf 4630585349) (lf 10201235480) (lf 4630585349) (lf 4630585349)) (lf 11611185293) (lf 7449731143) (lf 8523833435)) (node (node (lf 927837190414786694) (lf 117659019165736) (lf 927837190414786694) (lf 927837190414786694)) (lf 101716973740197) (lf 118211661586583) (lf 3547567)) (node (node (lf 118209782145159) (lf 138551887888456) (lf 118209782145159) (lf 118209782145159)) (lf 4094009373) (lf 9371954918371161194702) (lf 3408193)) (node (lf 30239724199943) (lf 98531217785703672605851654) (lf 9298240007368015970476) (lf 3539303))) (node (node (node (lf 1105927) (lf 1597468) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 53331750395977) (lf 140754468946156)) (node (node (lf 12013756563) (lf 12080472116) (lf 12013756563) (lf 12013756563)) (lf 11437260579116744491030) (lf 778331) (lf 3408153)) (node (node (lf 1270064576834273307) (lf 16644751446) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 4228309039) (lf 129757540286628) (lf 3408201)) (node (lf 8486285992611741450374) (lf 40136939708425) (lf 132507191861423) (lf 3391859))) (node (node (node (lf 1122313) (lf 12214255651) (lf 1122313) (lf 1122313)) (lf 7583703081) (lf 132506252353741) (lf 140204578824415)) (node (node (lf 46731190509573) (lf 16644489270) (lf 46731190509573) (lf 46731190509573)) (lf 136901614297269) (lf 6510190621) (lf 3227943)) (node (node (lf 15100813465) (lf 16107044971) (lf 15100813465) (lf 15100813465)) (lf 21475344444) (lf 130857387475110) (lf 3473749)) (node (lf 792726454291169416) (lf 936859236700815496) (lf 13577312605488242360368) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 131951059927056) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 893005) (lf 2056419)) (node (node (lf 110512261243017) (lf 2031651) (lf 110512261243017) (lf 110512261243017)) (lf 12550840499) (lf 1761367) (lf 3187075)) (node (node (lf 10268893331) (lf 16912449603) (lf 10268893331) (lf 10268893331)) (lf 16845889723) (lf 140202833862871) (lf 3473717)) (node (lf 12148088997) (lf 13490495621) (lf 13429734148749316948012) (lf 3490145))) (node (node (node (lf 4630814725) (lf 10201423896) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488437388) (lf 100949364644900102929432590) (lf 16980598971)) (node (node (lf 6493974569610265067656) (lf 15771959336) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 846777897163571364) (lf 15101255833) (lf 3293453)) (node (node (lf 1261021641035644936) (lf 15435874388) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723570810925) (lf 17248821471) (lf 3522881)) (node (lf 88859811084653856798556166) (lf 118210990497927) (lf 62129856897071) (lf 3309933))) (node (node (node (lf 2617434119) (lf 15033171996) (lf 2617434119) (lf 2617434119)) (lf 16040583343) (lf 53331750363153) (lf 140754468831420)) (node (node (lf 15944596496403) (lf 138550545711156) (lf 15944596496403) (lf 15944596496403)) (lf 105015777091751) (lf 14967070875) (lf 3522841)) (node (node (lf 119859250946194) (lf 15033262176) (lf 119859250946194) (lf 119859250946194)) (lf 69823216672815) (lf 61029808365607) (lf 3539273)) (node (lf 57727649128487) (lf 12101532530700077023300) (lf 8855513644349823500462) (lf 3252619))) (node (node (node (lf 40134925950983) (lf 1335363) (lf 40134925950983) (lf 40134925950983)) (lf 97318524493969) (lf 132505178546321) (lf 1153061709118554302)) (node (node (lf 83418980732527781374738436) (lf 13423370312) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 101716973658265) (lf 8389304349) (lf 3408169)) (node (node (lf 319523) (lf 16912449643) (lf 319523) (lf 319523)) (lf 1597507) (lf 57731273269289) (lf 3408215)) (node (lf 385069) (lf 12175328519692063703106) (lf 132507192107185) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 10200834072) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 13758931085) (lf 1859763)) (node (node (lf 112161729937549) (lf 17046683683) (lf 112161729937549) (lf 112161729937549)) (lf 12550824083) (lf 1540282755446358038) (lf 3260675)) (node (node (lf 100615582834823) (lf 13422461000) (lf 100615582834823) (lf 100615582834823)) (lf 1548349) (lf 17114603743) (lf 3408183)) (node (lf 12148056197) (lf 47834058006599) (lf 16175177901) (lf 3228003))) (node (node (node (lf 13221568645) (lf 138548666662936) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 16040714439) (lf 9372081034554964132026)) (node (node (lf 1543675923) (lf 139649252048936) (lf 1543675923) (lf 1543675923)) (lf 846777897163456660) (lf 16711950537) (lf 3178773)) (node (node (lf 10268893333) (lf 2031700) (lf 10268893333) (lf 10268893333)) (lf 139100905971885) (lf 17248821409) (lf 3260741)) (node (lf 127005338443943) (lf 127008023044231) (lf 69826438291503) (lf 3375473))) (node (node (node (lf 11208302727) (lf 16107044892) (lf 11208302727) (lf 11208302727)) (lf 62125695688745) (lf 101553901350691461298487312) (lf 1720444884832075870)) (node (node (lf 46732801122323) (lf 109963377180726) (lf 46732801122323) (lf 46732801122323)) (lf 105015642742935) (lf 8389402715) (lf 3391773)) (node (node (lf 10805764239) (lf 138553498501216) (lf 10805764239) (lf 10805764239)) (lf 12819292335) (lf 13208337187768711561254) (lf 3260747)) (node (lf 10920940888539839889416) (lf 12101532530700077006856) (lf 62129856946225) (lf 3375485))) (node (node (node (lf 22541666230281) (lf 1335380) (lf 22541666230281) (lf 22541666230281)) (lf 132503030833321) (lf 1728595) (lf 141304359002361)) (node (node (lf 83572884127876) (lf 14362894422) (lf 83572884127876) (lf 83572884127876)) (lf 833265998702641304) (lf 1826911) (lf 3522857)) (node (node (lf 1368227) (lf 16644964464) (lf 1368227) (lf 1368227)) (lf 811075) (lf 893035) (lf 3539287)) (node (lf 876591) (lf 1925325) (lf 1153054011731837104) (lf 10939924496))))) (node (node (node (node (node (lf 155653) (lf 13087408144) (lf 155653) (lf 155653)) (lf 1925293) (lf 1925339) (lf 1007715)) (node (node (lf 79791760605864921497911300) (lf 15435874339) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1466419) (lf 5839151123) (lf 141304358904033)) (node (node (lf 30238247673863) (lf 1925187) (lf 30238247673863) (lf 30238247673863)) (lf 4094124083) (lf 69825498701903) (lf 3309867)) (node (node (lf 29139809902597) (lf 139654889193596) (lf 29139809902597) (lf 29139809902597)) (lf 1613893) (lf 1958123) (lf 3211615))) (node (node (node (lf 1089541) (lf 10201096216) (lf 1089541) (lf 1089541)) (lf 12685025453) (lf 6376005711) (lf 2056315)) (node (node (lf 11745239183) (lf 13087604776) (lf 11745239183) (lf 11745239183)) (lf 1387141674136125460) (lf 14430134423) (lf 3449251)) (node (node (lf 12282159239) (lf 15772221512) (lf 12282159239) (lf 12282159239)) (lf 4094074925) (lf 14967038159) (lf 3277117)) (node (lf 30239321546759) (lf 56630687948871) (lf 16980484269) (lf 3424615))) (node (node (node (lf 13221666949) (lf 12080021532) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 53331750412361) (lf 141304224768189)) (node (node (lf 14161191059) (lf 117659824472116) (lf 14161191059) (lf 14161191059)) (lf 1396149973036711958) (lf 136354475983000) (lf 3277079)) (node (node (lf 12416458905) (lf 14362173526) (lf 12416458905) (lf 12416458905)) (lf 1564735) (lf 15839543492) (lf 3293511)) (node (lf 127005338427527) (lf 1646665) (lf 132507192058031) (lf 3506545))) (node (node (node (lf 13355901063) (lf 11275624488) (lf 13355901063) (lf 13355901063)) (lf 3288702993) (lf 123709085556937) (lf 141304358985967)) (node (node (lf 46730922074117) (lf 12214689846) (lf 46730922074117) (lf 46730922074117)) (lf 855784546461073558) (lf 8389402709) (lf 3309861)) (node (node (lf 999903581619536014) (lf 16644882534) (lf 999903581619536014) (lf 999903581619536014)) (lf 4228358193) (lf 130857387704518) (lf 3375445)) (node (lf 101716705222823) (lf 13490512009) (lf 13577312605488510992432) (lf 3506557)))) (node (node (node (node (lf 286739) (lf 123154966773776) (lf 286739) (lf 286739)) (lf 1532067) (lf 7315529805) (lf 811059)) (node (node (lf 110512261111941) (lf 1335403) (lf 110512261111941) (lf 110512261111941)) (lf 3959873587) (lf 981902380672499858) (lf 141303956250849)) (node (node (lf 47832446984199) (lf 16107724912) (lf 47832446984199) (lf 47832446984199)) (lf 16845873339) (lf 12913288357932669026382) (lf 3375413)) (node (lf 95119098552453) (lf 11953832472922519257092) (lf 68727060930637) (lf 3408225))) (node (node (node (lf 2483134469) (lf 117657945423896) (lf 2483134469) (lf 2483134469)) (lf 15906218149) (lf 5302181903) (lf 8523833403)) (node (node (lf 1187857) (lf 123156577386536) (lf 1187857) (lf 1187857)) (lf 103916265447589) (lf 999917328870719638) (lf 3383707)) (node (node (lf 1253401) (lf 139651399532616) (lf 1253401) (lf 1253401)) (lf 8389107757) (lf 1843297) (lf 3440961)) (node (lf 56628540203047) (lf 118211393167559) (lf 1957999) (lf 3211625))) (node (node (node (lf 1543577607) (lf 13422362652) (lf 1543577607) (lf 1543577607)) (lf 11745419407) (lf 62127843418185) (lf 1153060609606910140)) (node (node (lf 14161240211) (lf 15772057652) (lf 14161240211) (lf 14161240211)) (lf 105015777091763) (lf 745555) (lf 3424537)) (node (node (lf 1270064576834265106) (lf 138552827412566) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 8523341879) (lf 15839297700) (lf 3424585)) (node (lf 1384489) (lf 44535120453641) (lf 140203773452495) (lf 3424627))) (node (node (node (lf 13745036271623) (lf 12215148598) (lf 13745036271623) (lf 13745036271623)) (lf 62125695639569) (lf 123709085556881) (lf 140204578824383)) (node (node (lf 46732801187861) (lf 138550679928886) (lf 46732801187861) (lf 46732801187861)) (lf 101717107875993) (lf 8389402653) (lf 3309863)) (node (node (lf 15100813457) (lf 16108052592) (lf 15100813457) (lf 15100813457)) (lf 175926021685296) (lf 1071983720075411622) (lf 3490133)) (node (lf 828755251310133384) (lf 647245) (lf 13577312604388730732592) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 16644177936) (lf 1335429) (lf 1335429)) (lf 3288703013) (lf 14027432133) (lf 2056403)) (node (node (lf 7379382255801213173892) (lf 2031779) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12148170899) (lf 52232641470535) (lf 3195139)) (node (node (lf 100615582834835) (lf 16913031292) (lf 100615582834835) (lf 100615582834835)) (lf 12550824091) (lf 15101321431) (lf 3506485)) (node (lf 11342749829) (lf 13758931077) (lf 13429788191944845393964) (lf 3514795))) (node (node (node (lf 9463472261) (lf 15771828248) (lf 9463472261) (lf 9463472261)) (lf 1433647) (lf 14027448519) (lf 17114816731)) (node (node (lf 7674638247921714299016) (lf 131952670539816) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 846777897163571348) (lf 16711868617) (lf 3522833)) (node (node (lf 153933305790472) (lf 876628) (lf 153933305790472) (lf 153933305790472)) (lf 68723570810909) (lf 15101321377) (lf 3547567)) (node (lf 88859811120685952352403462) (lf 127007083520135) (lf 69826572574799) (lf 3211631))) (node (node (node (lf 4764917767) (lf 15435874332) (lf 4764917767) (lf 4764917767)) (lf 16040452239) (lf 62127843385361) (lf 2089087)) (node (node (lf 29138736029715) (lf 139650057355316) (lf 29138736029715) (lf 29138736029715)) (lf 101717107859607) (lf 14698569883) (lf 3162395)) (node (node (lf 4093878293) (lf 15772418144) (lf 4093878293) (lf 4093878293)) (lf 12819325111) (lf 61029808136231) (lf 3162443)) (node (lf 57727112224777) (lf 12101424440460528091144) (lf 9372026984762365821102) (lf 3449251))) (node (node (node (lf 22541666164741) (lf 13422362659) (lf 22541666164741) (lf 22541666164741)) (lf 132503030849705) (lf 132506252353681) (lf 1153061709118423230)) (node (node (lf 83418980840616371454885892) (lf 688195) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 136901614280873) (lf 12839366270349736509468) (lf 3424553)) (node (node (lf 417827) (lf 16913358972) (lf 417827) (lf 417827)) (lf 565315) (lf 62129453998121) (lf 3424599)) (node (lf 368675) (lf 1695949) (lf 141303419363505) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 10939990040) (lf 1597575) (lf 1597575)) (lf 4094009381) (lf 15906480269) (lf 1728691)) (node (node (lf 112161729912964) (lf 17046986878) (lf 112161729912964) (lf 112161729912964)) (lf 6863008549520194945170) (lf 1540278906820018198) (lf 3293443)) (node (node (lf 118209782161559) (lf 117661166649416) (lf 118209782161559) (lf 118209782161559)) (lf 4094124085) (lf 140202699612375) (lf 3424567)) (node (lf 6641602578041397330052) (lf 56630151028807) (lf 139104396091597) (lf 3309923))) (node (node (node (lf 10000375941) (lf 139648178307096) (lf 10000375941) (lf 10000375941)) (lf 4228243495) (lf 13893165199) (lf 2072701)) (node (node (lf 1812127763) (lf 100067638165556) (lf 1812127763) (lf 1812127763)) (lf 1499191) (lf 15101141145) (lf 3277077)) (node (node (lf 10268893321) (lf 16912449620) (lf 10268893321) (lf 10268893321)) (lf 103916332548268) (lf 1153045214564843680) (lf 3293509)) (node (lf 100616656707719) (lf 8486466157489772093634) (lf 110620845065368920025317422) (lf 3408241))) (node (node (node (lf 13355786375) (lf 2031644) (lf 13355786375) (lf 13355786375)) (lf 3288719377) (lf 123709085573321) (lf 1720444884832075838)) (node (node (lf 15944596496389) (lf 12214501430) (lf 15944596496389) (lf 15944596496389)) (lf 855785096552530086) (lf 6510305309) (lf 3490077)) (node (node (lf 12819112079) (lf 139653010145376) (lf 12819112079) (lf 12819112079)) (lf 140200551833775) (lf 13208364209916567142438) (lf 3293515)) (node (lf 10920940892388331929608) (lf 114912455614661) (lf 62129856913457) (lf 3391869))) (node (node (node (lf 40133852274697) (lf 14362001443) (lf 40133852274697) (lf 40133852274697)) (lf 132503030800529) (lf 5839167571) (lf 141304359002353)) (node (node (lf 98966046916740) (lf 15033172035) (lf 98966046916740) (lf 98966046916740)) (lf 1116994424628740248) (lf 53332690034775) (lf 3162411)) (node (node (lf 1466531) (lf 138554572243056) (lf 1466531) (lf 1466531)) (lf 1614019) (lf 909419) (lf 3178845)) (node (lf 10994736881380318609442) (lf 1695939) (lf 1085498367919390896) (lf 92368640737296))))) (node (node (node (node (node (lf 286725) (lf 109960827043856) (lf 286725) (lf 286725)) (lf 1433763) (lf 1053962173398220994) (lf 1007699)) (node (node (lf 92919001325703) (lf 15436374118) (lf 92919001325703) (lf 92919001325703)) (lf 3691421747) (lf 14698602707) (lf 141304224751857)) (node (node (lf 47830433718279) (lf 1597547) (lf 47830433718279) (lf 47830433718279)) (lf 12819341499) (lf 69825364451415) (lf 3326251)) (node (lf 10773096719422698307588) (lf 46734412161093) (lf 1925347) (lf 3277151))) (node (node (node (lf 1409359877) (lf 13087473688) (lf 1409359877) (lf 1409359877)) (lf 15906250925) (lf 7449747535) (lf 8523849851)) (node (node (lf 13892722831) (lf 109962437656616) (lf 13892722831) (lf 13892722831)) (lf 1387137825643986964) (lf 14967038151) (lf 3482023)) (node (node (lf 14429642887) (lf 131954818023496) (lf 14429642887) (lf 14429642887)) (lf 4094074909) (lf 17114587351) (lf 3350935)) (node (lf 56628540153895) (lf 47834057990151) (lf 15906480301) (lf 3457383))) (node (node (node (lf 13221798021) (lf 12214255644) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 62127843434569) (lf 139105067180221)) (node (node (lf 12013723795) (lf 123157382692916) (lf 12013723795) (lf 12013723795)) (lf 1396146124410372118) (lf 136353804779672) (lf 3326231)) (node (node (lf 12416393353) (lf 15772336214) (lf 12416393353) (lf 12416393353)) (lf 4228341815) (lf 15839543460) (lf 3342663)) (node (lf 127005875298439) (lf 44535120453701) (lf 140203907735759) (lf 3539313))) (node (node (node (lf 13356032135) (lf 12080021539) (lf 13356032135) (lf 13356032135)) (lf 7583703085) (lf 132505178579145) (lf 141304358887647)) (node (node (lf 46732801155093) (lf 15772074038) (lf 46732801155093) (lf 46732801155093)) (lf 101717107974313) (lf 6510256157) (lf 3326245)) (node (node (lf 999903581216882830) (lf 138553901154406) (lf 999903581216882830) (lf 999903581216882830)) (lf 175926021685296) (lf 130857387704486) (lf 3391829)) (node (lf 6789194545579406164104) (lf 14027399365) (lf 111225344864161882050265136) (lf 3539325)))) (node (node (node (node (lf 9518817198302440767492) (lf 126453501706256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925307) (lf 630853) (lf 679987)) (node (node (lf 92919001391241) (lf 16107044899) (lf 92919001391241) (lf 92919001391241)) (lf 3691405331) (lf 5704818709) (lf 1157564759124345056)) (node (node (lf 10256632912558071889926) (lf 2031683) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12819325107) (lf 140202833862875) (lf 3391797)) (node (lf 11611218085) (lf 11953868503918561476612) (lf 68727060930605) (lf 3440993))) (node (node (node (lf 2483200005) (lf 123155503644696) (lf 2483200005) (lf 2483200005)) (lf 12684992653) (lf 7449862223) (lf 17114833147)) (node (node (lf 44533509398537) (lf 126455112319016) (lf 44533509398537) (lf 44533509398537)) (lf 101716973625493) (lf 15101255881) (lf 3178761)) (node (node (lf 13745439023113) (lf 14362001492) (lf 13745439023113) (lf 13745439023113)) (lf 8389107741) (lf 6510338129) (lf 3473729)) (node (lf 56628540137479) (lf 127007486189767) (lf 69826572574823) (lf 3228009))) (node (node (node (lf 2617319431) (lf 688156) (lf 2617319431) (lf 2617319431)) (lf 16040452263) (lf 62128917192781) (lf 140754468946108)) (node (node (lf 7748434236364146507923) (lf 131953475846196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107957927) (lf 6376087579) (lf 3473689)) (node (node (lf 12550627475) (lf 139652339056726) (lf 12550627475) (lf 12550627475)) (lf 8523341871) (lf 1892455) (lf 3457353)) (node (lf 26940786663461) (lf 44535120437257) (lf 140203773452463) (lf 3506547))) (node (node (node (lf 22541666164743) (lf 548899) (lf 22541666164743) (lf 22541666164743)) (lf 7583703057) (lf 132506252353737) (lf 140203773386943)) (node (node (lf 46732801122309) (lf 139650191573046) (lf 46732801122309) (lf 46732801122309)) (lf 136901614297257) (lf 8389304397) (lf 3326247)) (node (node (lf 1335331) (lf 2031723) (lf 1335331) (lf 1335331)) (lf 21475344432) (lf 62129454243913) (lf 3539285)) (node (lf 828759099802173576) (lf 745549) (lf 141303419363565) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 139647641436176) (lf 1597573) (lf 1597573)) (lf 4094042157) (lf 15906513101) (lf 2056371)) (node (node (lf 7379454317793297612932) (lf 16912449571) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12550856883) (lf 52232641372183) (lf 3227907)) (node (node (lf 10268893319) (lf 17046683715) (lf 10268893319) (lf 10268893319)) (lf 16845856923) (lf 140202833862863) (lf 3522869)) (node (lf 12148121765) (lf 918844288368394372) (lf 16980517101) (lf 3539297))) (node (node (node (lf 10000343173) (lf 131951596797976) (lf 10000343173) (lf 10000343173)) (lf 3288719399) (lf 16040730831) (lf 17114816699)) (node (node (lf 7674638256168252850312) (lf 16644374568) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 828761849185206420) (lf 14430052505) (lf 3358995)) (node (node (lf 153933305774088) (lf 1925204) (lf 153933305774088) (lf 153933305774088)) (lf 95509714816837451367415836) (lf 17248821457) (lf 3178821)) (node (lf 100617059377319) (lf 127008023109831) (lf 69826572574767) (lf 3285391))) (node (node (node (lf 4765048839) (lf 876572) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 62128917192721) (lf 69827243532351)) (node (node (lf 46730922074131) (lf 12214362166) (lf 46730922074131) (lf 46730922074131)) (lf 105015642841255) (lf 1126021967331868826) (lf 3244315)) (node (node (lf 4093878285) (lf 131956428636256) (lf 4093878285) (lf 4093878285)) (lf 140200551866551) (lf 13208364209916567371846) (lf 3195211)) (node (lf 10920688686960707141640) (lf 12101532526851584983048) (lf 9372022478413690945710) (lf 3187075))) (node (node (node (lf 40133852209157) (lf 13423108168) (lf 40133852209157) (lf 40133852209157)) (lf 132503030849681) (lf 8855446076609906966728) (lf 1153061708313116862)) (node (node (lf 99516071190675) (lf 1597524) (lf 99516071190675) (lf 99516071190675)) (lf 136901614280857) (lf 12839492374438240419868) (lf 3457321)) (node (node (lf 811043) (lf 17046683755) (lf 811043) (lf 811043)) (lf 581699) (lf 1621357445551800360) (lf 3473751)) (node (lf 483373) (lf 1679555) (lf 141303419347121) (lf 83572547584016)))) (node (node (node (node (lf 1335443) (lf 92369177608216) (lf 1335443) (lf 1335443)) (lf 7315234853) (lf 1062963875027648652) (lf 137454121795762)) (node (node (lf 1171471) (lf 98967321215016) (lf 1171471) (lf 1171471)) (lf 1482805) (lf 1540282755446259734) (lf 3326211)) (node (node (lf 12282159251) (lf 123158724870216) (lf 12282159251) (lf 12282159251)) (lf 4094124061) (lf 14967070935) (lf 3473719)) (node (lf 1368103) (lf 56630687899719) (lf 139104396091565) (lf 3342691))) (node (node (node (lf 11074117765) (lf 286748) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 16040845519) (lf 8389615725)) (node (node (lf 82814444134824463330082835) (lf 12080144436) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 30239992635415) (lf 16711950489) (lf 3326229)) (node (node (lf 12416393367) (lf 17046683732) (lf 12416393367) (lf 12416393367)) (lf 138551150198964) (lf 1859683) (lf 3342661)) (node (lf 127005875314855) (lf 7896134315035445444742) (lf 110621361574202983892762670) (lf 3441009))) (node (node (node (lf 11208351879) (lf 16912449564) (lf 11208351879) (lf 11208351879)) (lf 7583703087) (lf 114912858284177) (lf 1720444884831944766)) (node (node (lf 29139004497941) (lf 117659958689846) (lf 29139004497941) (lf 29139004497941)) (lf 855785096552530070) (lf 8389353557) (lf 3522845)) (node (node (lf 855771900466610318) (lf 15435915366) (lf 855771900466610318) (lf 855771900466610318)) (lf 17114325175) (lf 13208364209366475784230) (lf 3342667)) (node (lf 10920940892388331913224) (lf 13490512069) (lf 62129856716849) (lf 3416479))) (node (node (node (lf 40134926016521) (lf 14362632278) (lf 40134926016521) (lf 40134926016521)) (lf 797232803100295312) (lf 6107603027) (lf 141304359002337)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (lf 1116994424628641944) (lf 69825498701915) (lf 3195179)) (node (node (lf 1859747) (lf 139654083887216) (lf 1859747) (lf 1859747)) (lf 1630403) (lf 876643) (lf 3244381)) (node (lf 1433773) (lf 1794255) (lf 9445818464107209818288) (lf 98965710602256))))) (node (node (node (node (node (lf 155655) (lf 9664364560) (lf 155655) (lf 155655)) (lf 1532079) (lf 1679437) (lf 1007667)) (node (node (lf 110512261111943) (lf 876579) (lf 110512261111943) (lf 110512261111943)) (lf 3959857203) (lf 14430134419) (lf 141304224751841)) (node (node (lf 47832447000599) (lf 1925315) (lf 47832447000599) (lf 47832447000599)) (lf 12685107379) (lf 69825364418639) (lf 3359023)) (node (lf 10773132750418740527108) (lf 46734143692805) (lf 2056427) (lf 3318163))) (node (node (node (lf 2483101701) (lf 109961363914776) (lf 2483101701) (lf 2483101701)) (lf 12684992677) (lf 6375989319) (lf 8389615675)) (node (node (lf 11745222791) (lf 11274977320) (lf 11745222791) (lf 11745222791)) (lf 1387141674136010772) (lf 14430036119) (lf 3514795)) (node (node (lf 14429905047) (lf 16644636744) (lf 14429905047) (lf 14429905047)) (lf 8389107765) (lf 17114587343) (lf 3375425)) (node (lf 56627600613383) (lf 56630687883271) (lf 139104127393965) (lf 3506535))) (node (node (node (lf 7231862348606289805445) (lf 548892) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 62128917192783) (lf 141304224653501)) (node (node (lf 14161207443) (lf 126455917625396) (lf 14161207443) (lf 14161207443)) (lf 1396149973036613654) (lf 1794139) (lf 3375385)) (node (node (lf 6789122479188201341064) (lf 131955757547606) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8523341883) (lf 15168209060) (lf 3375433)) (node (lf 6715398561535624495238) (lf 57729259987013) (lf 140203907735727) (lf 3359091))) (node (node (node (lf 7305658333200028598407) (lf 12080930868) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670225) (lf 114912724066449) (lf 141304358887615)) (node (node (lf 29139004465157) (lf 131953610063926) (lf 29139004465157) (lf 29139004465157)) (lf 101717107974297) (lf 8389402701) (lf 3211559)) (node (node (lf 10805780625) (lf 139653412798566) (lf 10805780625) (lf 10805780625)) (lf 175926021685296) (lf 127008761233574) (lf 3424597)) (node (lf 828759099802173604) (lf 13490495625) (lf 13577312605488510795824) (lf 3359103)))) (node (node (node (node (lf 1106053) (lf 9664552976) (lf 1106053) (lf 1106053)) (lf 1053944579064430754) (lf 7315497029) (lf 1666398938913718322)) (node (node (lf 110512261177481) (lf 16107462768) (lf 110512261177481) (lf 110512261177481)) (lf 12282405043) (lf 1531270608053633044) (lf 3162371)) (node (node (lf 10256777044238822162438) (lf 2031811) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12819325083) (lf 15101321435) (lf 3424565)) (node (lf 99517145063557) (lf 13758963909) (lf 68726792233005) (lf 3473761))) (node (node (node (lf 4630683653) (lf 126454038577176) (lf 4630683653) (lf 4630683653)) (lf 15906349229) (lf 7449731087) (lf 16980599003)) (node (node (lf 10035389090457605750796) (lf 11275165736) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 103915996881045) (lf 16711950551) (lf 3326217)) (node (node (lf 153933305790484) (lf 15033172052) (lf 153933305790484) (lf 153933305790484)) (lf 33538661785629) (lf 193520556818512) (lf 3506497)) (node (lf 88858040197222780681601030) (lf 127008023060679) (lf 62129856897103) (lf 3178861))) (node (node (node (lf 4764803079) (lf 14362001436) (lf 4764803079) (lf 4764803079)) (lf 12819226767) (lf 62128917192777) (lf 139105000063164)) (node (node (lf 1220629) (lf 16644472884) (lf 1220629) (lf 1220629)) (lf 101717107957911) (lf 14967070931) (lf 3490073)) (node (node (lf 14698111123) (lf 126458870415456) (lf 14698111123) (lf 14698111123)) (lf 69823216705591) (lf 57731273252903) (lf 3490121)) (node (lf 22542605918217) (lf 57729259970569) (lf 131407143362735) (lf 3539315))) (node (node (node (lf 40133852209159) (lf 1597475) (lf 40133852209159) (lf 40133852209159)) (lf 91882494582086001678942224) (lf 123709085524113) (lf 1153061709118554334)) (node (node (lf 83417800140907063963435012) (lf 13422362691) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 136901614297241) (lf 5704884253) (lf 3375401)) (node (node (lf 303139) (lf 2031851) (lf 303139) (lf 303139)) (lf 21475328048) (lf 62129454243881) (lf 3359063)) (node (lf 828759099802157192) (lf 745551) (lf 132507192107217) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 10200776728) (lf 1204359) (lf 1204359)) (lf 3288702989) (lf 15906480325) (lf 1859795)) (node (node (lf 9887797121270329483268) (lf 16912769148) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12282388627) (lf 1540282755446358086) (lf 3252619)) (node (node (lf 12282175639) (lf 17047249022) (lf 12282175639) (lf 12282175639)) (lf 9224227824150620029082) (lf 15101321423) (lf 3359031)) (node (lf 11611185285) (lf 1630279) (lf 16175177933) (lf 3195235))) (node (node (node (lf 11074084997) (lf 16644243480) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 14966972615) (lf 16846119099)) (node (node (lf 7674638256168252833928) (lf 138549740404776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 846776247694688404) (lf 16711868569) (lf 3391763)) (node (node (lf 84122774184073) (lf 16107044948) (lf 84122774184073) (lf 84122774184073)) (lf 139100906021045) (lf 15101206689) (lf 3227973)) (node (lf 96218610196615) (lf 127007486173319) (lf 69826438291535) (lf 3342703))) (node (node (node (lf 10134560903) (lf 1925148) (lf 10134560903) (lf 10134560903)) (lf 3288719401) (lf 101553901283135817486237712) (lf 69826438225983)) (node (node (lf 46731190509587) (lf 13087719478) (lf 46731190509587) (lf 46731190509587)) (lf 100617327796375) (lf 6510305365) (lf 3293467)) (node (node (lf 10478020865789331144716) (lf 16644833376) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 17114325179) (lf 13208364209916567371814) (lf 3244363)) (node (lf 10920940892388331929636) (lf 12101532530700077023240) (lf 1974385) (lf 3219847))) (node (node (node (lf 40134925950981) (lf 688163) (lf 40134925950981) (lf 40134925950981)) (lf 97318390276241) (lf 8265082710607389065360) (lf 1148555359906676926)) (node (node (lf 99516071190661) (lf 14362001475) (lf 99516071190661) (lf 99516071190661)) (lf 136901614182553) (lf 12839492371139302883356) (lf 3506473)) (node (node (lf 1351843) (lf 17047576702) (lf 1351843) (lf 1351843)) (lf 680003) (lf 1925227) (lf 3490135)) (node (lf 876589) (lf 1794253) (lf 1153054011731837136) (lf 9663905808)))) (node (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 1695823) (lf 17249018041)) (node (node (lf 9731956871) (lf 100066832859176) (lf 9731956871) (lf 9731956871)) (lf 33538661720085) (lf 14967038163) (lf 3350935)) (node (node (lf 14429642899) (lf 126457259802696) (lf 14429642899) (lf 14429642899)) (lf 8389107771) (lf 17114587355) (lf 3506487)) (node (lf 30239724216359) (lf 47833655336967) (lf 132507057627309) (lf 3359079))) (node (node (node (lf 13221601413) (lf 1335324) (lf 13221601413) (lf 13221601413)) (lf 7449468943) (lf 16040714383) (lf 1711436586065690684)) (node (node (lf 10134659219) (lf 109963242962996) (lf 10134659219) (lf 10134659219)) (lf 34638307581975) (lf 16711753881) (lf 3211543)) (node (node (lf 10805780629) (lf 123159664394326) (lf 10805780629) (lf 10805780629)) (lf 138551150198956) (lf 13060772241828601151522) (lf 3227975)) (node (lf 127004935774343) (lf 8486430125394151096454) (lf 140203907735783) (lf 3457393))) (node (node (node (lf 13355835527) (lf 17046683676) (lf 13355835527) (lf 13355835527)) (lf 3288703017) (lf 132506252353743) (lf 1720444884026638398)) (node (node (lf 46731190542357) (lf 123157516910646) (lf 46731190542357) (lf 46731190542357)) (lf 828762948696850582) (lf 6107602973) (lf 3178789)) (node (node (lf 999887088542466190) (lf 15772467302) (lf 999887088542466190) (lf 999887088542466190)) (lf 17114325167) (lf 127008828350631) (lf 3359055)) (node (lf 97318121824421) (lf 110514274869385) (lf 62129454063665) (lf 3441021))) (node (node (node (lf 40134926082057) (lf 15033172003) (lf 40134926082057) (lf 40134926082057)) (lf 1080961229026328744) (lf 5704933395) (lf 141304358969585)) (node (node (lf 30238247673875) (lf 15435874371) (lf 30238247673875) (lf 30238247673875)) (lf 1531963) (lf 53332690001999) (lf 3244331)) (node (node (lf 1351717) (lf 16913465468) (lf 1351717) (lf 1351717)) (lf 1728707) (lf 1007723) (lf 3277149)) (node (lf 1417379) (lf 1925327) (lf 1153054011731607728) (lf 100065222246416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125a4c2c39d092d 0x216a4c3c3a309fe 0x1f4c3c64989864a 0xa3c16e498b8d96) (w 0x263e312865c931b 0x19724c8c47b0931 0x1dbc24e49938c0a 0x4cc4cac6c70d56)) (q (w 0x266607282a2932f 0x1fa43b7499b850a 0x1c5a4cfc747133b 0x268e36389a18fd2) (w 0x2696142812f0586 0x1f743ed49a781ca 0x1b4039800c9353 0xd440cf82c09357))) (q (q (w 0x1b7c37f818503f6 0x1a3c34a86910d2e 0x18642b24351801a 0x26be083812e935b) (w 0x2ca4d8c5ad0cb5 0x286202809b0142 0x1b1a4d9c5950c91 0x26de24c89b5933a)) (q (w 0x26e632e86070585 0x1a8c35387ed0e3e 0x12624ddc7730eee 0x18b432449bd8c1a) (w 0x3d407b8020937f 0x270e3f487e69383 0x271608881150041 0xc944e3c0dd0545)))) (q (q (q (w 0x19e44df49c98c1a 0x233c46888d3137f 0x24e425f89189397 0x24724e7c829139b) (w 0x249a4e8c4bf097a 0x27444ab89d38976 0x275625c882c93a3 0x275e4e88837104e)) (q (w 0x1d8a36cc7dd0db1 0x125c4ecc76f0fd2 0x27763ee872893b7 0x19324efc7d70ea9) (w 0x1fa43c449e18c5a 0x279629787e713c7 0x183a4f3c9d9091d 0x22d23e3c6ab0f8e))) (q (q (w 0x1c3a4f4c2f105ea 0x1f043ba470f8fa6 0x268438549eb8f4a 0x27be1ae82e093db) (w 0x1d924f8c35d05b9 0x16542a149f38fba 0x27de4f8883a93eb 0x1e424f1c9e30edd)) (q (w 0x14bc39787918f26 0x27ee4ee870c93f3 0x27dc410436586ca 0x1d9e3e9876693ef) (w 0x125c4fec6050cb1 0x227417b88ce93ff 0x18b43254a0193d2 0x28161a5865c9407))))) (q (q (q (q (w 0x2782503c7e90e4d 0x1afc0864a098cfa 0x282e4d087268d7f 0x233a506c36d0582) (w 0xa92507c8bf097e 0x1fa43dc4a11850a 0xfc250ac79f1427 0x194250bc4db09d2)) (q (w 0x1a9c36d4a198b2a 0x286e3ee87ba8db7 0x1d6a50ec7890a5d 0x7ec1f887030f0e) (w 0x28860dd82de943f 0x10ae215842f13fd 0x1c12217c3190c99 0x1d74382c1fb0d3e))) (q (q (w 0x288e4c9849693ff 0xdb2512c1bb05c1 0x1f443604a278686 0x1b1634f86c48d83) (w 0x1c32514c221041d 0x243c0104a2b8fba 0xbdc474490f9126 0x166c3284a2d85d6)) (q (w 0x28c63c98712945f 0x123c1528a338ed6 0x252251bc285146b 0x246a25ac4b5097e) (w 0x12d625a8927096e 0x83a51cc1b505c1 0x281c3f34a3b86aa 0x28fe4fd836e947b)))) (q (q (q (w 0x18823b5c7930ed5 0xbcc3104a418cf2 0x5dc0bc81ea9487 0x291e3f4879e948b) (w 0x17da524c6290cb9 0x18bc26a4a4b8b2a 0x293e2ca85f8949b 0x7ea528c60d091d)) (q (w 0x284c3f347038e06 0x294e21c85d49427 0x126252aca3d1361 0x21e44e24a579326) (w 0x44c01049c591ea 0x296648b88ed0232 0x296e1da83ad1235 0x1f7a52eca0b06d1))) (q (q (w 0x17ec3464a5f8e1e 0xd2c1348a0c94c3 0x1a144a6894714c7 0x16242a24a658cf2) (w 0x104c20a854294cf 0xbd4460441588ea 0xba44104a699052 0xbd445d4a6b903e)) (q (w 0xb02535ca6b05de 0x29741604a6d8696 0x27743ed4a6f8696 0x1c343ee86f093bb) (w 0x29ce33f893c94e3 0x29d637987d30e55 0x14a253bc4170b51 0x58c0ae843709a2)))))) (q (q (q (q (q (w 0x1346192881682bb 0x1f9253cc6370c39 0xc945374a7b8d52 0x29fe168816494fb) (w 0x1eca540c2cd05f1 0x2a0e2dd83f113be 0x1a9c3f687771445 0xb0438d871f0d46)) (q (w 0x1512511c34b0a02 0xcb41b74a8582fe 0x1dce3e98772950f 0x2a2e24b8a898fda) (w 0x288c303860d140a 0xc941b74a238a02 0x2a3e3e9874a951b 0x2a4629783d70f1a))) (q (q (w 0x29ee3908a7b0c7d 0x1c6a549c62d0cdd 0x2a563f6871b8fa6 0x1fd254bc65d0582) (w 0x1f4434a4a9980fa 0x2a7600686ff1537 0x16a254fc3830a85 0x2a862a185470456)) (q (w 0x16a4112822b03dd 0x2a9627588169547 0x1bca553c339041d 0x2aae3de8aa98fa6) (w 0x16240bf85eb03ae 0x2a9a556c5430a8e 0x2abe1598aa7866e 0xfc40068a9b0ead)))) (q (q (q (w 0x2ac604d80b29537 0xb120a8c15102c9 0xa82559c6ab0e2e 0xa3c15a4ab5850a) (w 0x2ae62808496956f 0x2aee3b287dd0e91 0x14ac55ec4910981 0x1512560c3c3157f)) (q (w 0xd2c5064ac3844a 0x2b162728816941b 0x1512563c5a10a85 0x18c430e4ac98b42) (w 0x83c566c2991597 0x15141c9818d0042 0xb02567c5a10a86 0x6442a24ad1850a))) (q (q (w 0x57c187836095a7 0x1a7c34e430f82c6 0x33614980cc86c3 0x29da34ec3190571) (w 0x7bc2a382250bea 0x1a7e17981910a8a 0x1a3414d86330c39 0xe5400885a90402)) (q (w 0x1a7c2028aa1090a 0xd4c113820e94ef 0xa3c4c682b50566 0x2b5e196881695ab) (w 0x1dda56cc2950c39 0x2b7638f8adb8f26 0x1cd41c54adf892e 0xfc43a987358d22))))) (q (q (q (q (w 0x2a061548a8095c3 0x2b42571c295041d 0x5fc2a34ae58696 0x2ba6562882895cf) (w 0x151a575c62f0c39 0x113c2974aed8706 0x2bc6271883895df 0x125a579c3271335)) (q (w 0x27ec1b44af588f6 0x101257bc2a313f7 0x17fc2fc84330b3e 0x8942fb459f86fa) (w 0x12943374af98bfe 0x2bf6252867495f7 0x1f6c533ca670c7d 0xc9c1b487290d42))) (q (q (w 0xda4196884295ff 0xb1c38b86ab0e4e 0x2bfe57f88bb020e 0xdb2580c4eb1099) (w 0x17fc49b4b0384d2 0x78c0e34b0587c2 0x138c5804b078486 0x2c2e31a820e9613)) (q (w 0xc9c1b789dd0c7d 0x2c3656e82c493bb 0x2c3e0838285093a 0x239a588c6a90ea1) (w 0x288c46d4b139446 0x18fa58ac19d072e 0x1e4c3a74b178b1a 0xf5c58cc6f70e9f)))) (q (q (q (w 0x15cc2278b1b83b6 0x176431f4b1d84d2 0x1b4635486d0963f 0x210a590c4550a5d) (w 0x1d9c3ef4b2381be 0x1a5c34a800c8ecf 0x27664ec8ab8964b 0x4d223bc4770bed)) (q (w 0xd2c5814b2780fe 0x2c0e45288d9124a 0x1a4a594c48514f1 0x16ec00687b30fae) (w 0x5cc08185030af6 0xb041638a050cb6 0x2cb60ef854a9657 0x1d4c34887af0b21))) (q (q (w 0x2b8c16e4b2f87e2 0x2112598c1790382 0xa3c1584b3381be 0xa54188861c966b) (w 0x7040bc820f1662 0x2ce635486f8966f 0xb04390c6a90e41 0x2cf614980209677)) (q (w 0xf5a59fc1b9041d 0x1fc5a0c44f0ae6 0x28460728a109687 0x7ea38ac6a90e29) (w 0x66459e4a9d953a 0x4d25a2c2b90566 0x65459a4b4781be 0xe420b83949693))))))) (q (q (q (q (q (q (w 0x64434f85450a8e 0x2d361748ab69697 0x2d3e31a82990c39 0x7ea5a8c44f07a1) (w 0x182c1604b538dfe 0x2d5e03f83d496ab 0x2cf25acc75707e1 0x2cf615c82b3031e)) (q (w 0x1e3c3dfc7c10f7d 0x19e433f897a96b7 0x260c342897c96bb 0x18b457d4b5f96ba) (w 0x71c3188ad895f7 0x2be412181e3041e 0x2c725b0c1790bfe 0x16942a24b6380fe))) (q (q (w 0x18d40f08405041e 0xb4433781c70c66 0x188457e84a50492 0x2d96032817906fa) (w 0x105c1ca803914ed 0x83a53bc5450a8e 0x64c0c68021169e 0x6f40dc84a114ee)) (q (w 0x2d7c33f8b63116e 0x24a44b9898316ca 0x5e4295839706fa 0x157c2b08065033a) (w 0x2b3253bc3b5075e 0x634010820f090e 0x139442f4acd8326 0x29dc5b3c679169f)))) (q (q (q (w 0x1c343ee86c896d3 0x2d3a5b5c1350e1b 0x158453b8b6915f6 0xaac113819a94ef) (w 0x2da62a180450ca2 0x2da2540c1e11501 0x18725b4c1e102f2 0x1684202862f1502)) (q (w 0x18841be8b690b02 0x2a061da855f0942 0x2ca5b4c3251095 0x1142098419012a) (w 0x2dbe30f8a8096db 0x1f125b8c0df1095 0x1aa639885eb0d52 0x2c0c395871b14d9))) (q (q (w 0x2cdc1418b7391b2 0x674320822b0c3a 0x65c0104b759246 0xa0c5b98b37052e) (w 0x2dde491819d02f2 0x104c5b6815b016d 0x1a403c88050a86 0x1cac35186f303aa)) (q (w 0x884114834306da 0x5fc0ce8b3705ba 0x56e45282691246 0xacc0678a9f091d) (w 0xa1435088bf0eca 0x2c0c5b987290c1a 0x18bc202815b11b2 0x2dd45bb861d0c86))))) (q (q (q (q (w 0x56e342819d1246 0x2102379c0410565 0xe5c5b18a9f89ca 0x12840ad8b03833a) (w 0x29dc5408b6f094e 0x2ba41d783b51612 0x56e1be80650abe 0x2cda5b6c2270565)) (q (w 0x139442c4b6f832a 0x2a04342815b16e7 0xa4c565820e82b7 0x27b45684a818312) (w 0x150a565c34b1422 0x2b341fc8581072a 0x157c032817906fa 0x2332566c1b9075e))) (q (q (w 0x2b32565c8e71596 0xa920adc15b0326 0x78c5274acd81ca 0x2b2c0f1c6850c42) (w 0x187c3264acb833a 0x167c42c4b758c2a 0x161c3178631041e 0x6125bbc4a10c3a)) (q (w 0x3434786910dbe 0x2ddc342890916f3 0x9c12a81ef16ea 0x1c9c09a836d00d2) (w 0x40c07f86ab0d8e 0xc6419283230e2e 0xa145378a6d134e 0x3940b781cb0696)))) (q (q (q (w 0x2ddc0f188e696ef 0x2b2c0ad819d02f2 0x2c2453b81bd0372 0x2b2e2b0855f15d2) (w 0x158456581e31199 0xa0c18c82b083c7 0x1c5c3958a6d06d2 0x1b1c36586ab0d46)) (q (w 0x37c42c4acb8696 0x18c4148861c96ef 0x7bc4088277041e 0x2ddc09a806900f6) (w 0x25ac47384a11596 0x290c1798685124a 0x157c0ce817903c6 0x2ba45848a77075e))) (q (q (w 0x78e0dc81bd02b6 0x190e15886430c39 0xce453788e5041d 0x2dee0ce81790632) (w 0x2dec59e80430a8d 0x2dee032817906fa 0x2df62278aed07a5 0xa4c1488b7b0041)) (q (w 0x5e41be86430506 0x1f043a64b7b80ca 0x2df25c0c6cd16ff 0x1a9636686a50e9a) (w 0x1a9446c8ae5117d 0x1a9636386ab0e2e 0x4d23a6c0e51645 0xa6a352c74d0d4a)))))) (q (q (q (q (q (w 0xc4c10740c98192 0x19042d184d50c3a 0x13565678545080a 0x157c0dc837d00ca) (w 0xc9442b4acf82f2 0x2394465828514de 0x6e45bd819d159e 0x4d2567c55f037a)) (q (w 0x12845674b239702 0x1352567c3b5094a 0x13561be85450b02 0x123c0b7837316f1) (w 0x1aac3858763159a 0x3fc081871704ca 0xa144d38ad1141a 0x10125bcc34b01ca))) (q (q (w 0x2de44658b7b9592 0x5e40108023033a 0x123a5bec37d00ca 0x23945bd4abb9576) (w 0x11e4243848516fa 0x1940bc837d09aa 0x6f40e583b50abe 0x181c50244d58372)) (q (w 0x1aac38b87e714da 0x2e0e297878916fb 0x2e1622784551009 0x2b242c0851d0809) (w 0x2b3c17984d50a8a 0x56c1da855f06fa 0x2ba45848a7703c6 0xa1453e884a89ab)))) (q (q (q (w 0x29f60ce88d9117e 0xc9441e88551539 0xddc12e82650636 0x2de45068a6f01fe) (w 0x2b3e1a58285134e 0x2b3a5bcc4e51085 0x2de4352806f00ea 0x2b3e27288448d4b)) (q (w 0x13545218a7d0d4a 0xe5c0e581bd03c6 0x29dc1d7855f033a 0x78e0ad8ae91612) (w 0xdb226ac2e91669 0x12145bd46a58e56 0x78c5818ae894fb 0x1fc5918b409607))) (q (q (w 0x2dee3178b7a9647 0x15125c3c2e91319 0x13944254b898b46 0x2c0e1d78b031717) (w 0x151c5c6c383091d 0x29bc18c8b74971f 0x1014317861d0506 0x90c5bac5f90b36)) (q (w 0x6740bc81c711b2 0x2e4649186850c42 0x166c2cf82230ca1 0x18bc3188405041e) (w 0x704166861d1727 0x1a1431084a11722 0x5e41be8923124a 0xebc2af856100ca))))) (q (q (q (q (w 0x161c5bd4b91876a 0x2dee1be82cd0c3a 0x1a144b58b89166d 0xed42af8b7b0c42) (w 0x4d25bdc4a1094e 0x2e560728ad11346 0xa0c067869d14dd 0x23345658643026a)) (q (w 0x22cc1a5807f172a 0x674310868511ce 0x123c1c38b2a8d3b 0x29b4303860d051a) (w 0x1a8438b87e70eca 0x4d436386c90d56 0x239c484834b16ee 0x187c52788b300fe))) (q (q (w 0x8cc2b0819d0a9a 0x1940bc81c70486 0x2c0c5c88b7b0d3a 0x2c2453b815b03c6) (w 0x197234ec55f15d2 0x268c09946a18c0e 0x29f434e4a4f858e 0x2c0c5bd81c70412)) (q (w 0x5e41be815b03c6 0x56e1da855f00ca 0x123c0f1c9f30d91 0x1a3c006469d826a) (w 0x37c42e46918d22 0x29f6272885c94ef 0x4ba0adcb0902b6 0x1dbc35586c714ee)))) (q (q (q (w 0xe5c47581070936 0x2fc5b74acb88f6 0xacc02080210186 0xba4147855f09aa) (w 0xdf40bc806512e6 0x2e1c063861c9607 0x8410783050616 0x2c0c2a38199032a)) (q (w 0x70414784c107ba 0x1940bc852b06fa 0x2b2c4b9815b0abe 0x2b2e0ad894b15d2) (w 0x1bd2581c99d0e15 0x2dbe3668b2b8f82 0x26ac5bdc13503aa 0xfc43ab86970d2a))) (q (q (w 0x24a41d68405080e 0x18cc5af8b6304d2 0x13ec4c186770cea 0x2ae408084f909fe) (w 0xe5c1be849b092e 0x25cc4b88561033a 0x1a3a3abc911112a 0x1cd6006868f8e6a)) (q (w 0x26d424d4b918202 0x11ec08389af172b 0x1b40398b90972f 0x1d8c09a812f091e) (w 0x1384072847b0d8e 0x260c1ae87569723 0x6f445b847b1572 0xe5c0728b9711d6)))))))) (q (q (q (q (q (q (q (w 0x1dbc3558b908eaf 0x6f445b8ae70eae 0xf741e18b9711d6 0x2b2c46880e50982) (w 0x2ba42af852b072e 0x244444a815b1296 0x2b2e586849a8eaf 0x2e1a573c107050a)) (q (w 0x2c2a5c8c0fd0686 0x5cc5664b0b8b0e 0xc944274b9982de 0x1d5e58487569737) (w 0x217a5cec1030265 0x19e442f4b9f864a 0x1c2c5cc87349743 0xdcc0978101020a))) (q (q (w 0x1b1c09a802909c2 0x11ec0728763091e 0x4d4247852f079a 0x1aac36387630f12) (w 0x2d9c2808ab90ede 0x2e8e072839708f6 0x1cac5d2c7d30d95 0xdb45d4c12f174f)) (q (w 0x13945d1884e9757 0x3f4067812e9747 0xd0c18c8b870566 0x1b1c393836d06de) (w 0x9a455c876f0d56 0xba4420885f10b2 0x2eb61cb81bd051e 0x2ebe4228a2310bd)))) (q (q (q (w 0x2de40ce8397175a 0x1d5c33c86851746 0x2e8e23d8ae902b6 0x1c9c0978b9106d9) (w 0x11ec24d4bad8d8e 0x2e8e2728ba29763 0x2e8c5d9c4e5109d 0x18b43384ba382b6)) (q (w 0x56c0838bb2976b 0x2c1a5dbcacf15d2 0x11ec55c4b0782f2 0xe5c5d98b4f1773) (w 0x15845db82d1176a 0x56c3ab8ba30c42 0xd0c1634bb78ede 0x2edc5d88bb29777))) (q (q (w 0x2ec60ad83970ede 0x2b3c1688bb5169d 0x13945d74bb78c42 0x6741cb88dd177b) (w 0x13843474bbf8ca6 0x40403989ab091e 0x20f4423884108f6 0x4d4272874d109e)) (q (w 0x6f4174874d025e 0x18842b08bb7177e 0x1d5c5d184c10786 0x1b1c574852b02b6) (w 0x1a3e5d886ab0ec6 0xb1c1a18bb5175d 0x37c3bb86a70e3e 0x11ec08389af0936))))) (q (q (q (q (w 0x158415d86c71766 0x2e8c5d886ab0d1e 0x674574815b0eae 0x2d8c4a3415b872e) (w 0xed452d85ff1152 0x24da347c3970866 0x229c46d8b6316ea 0xebc2508919127a)) (q (w 0xe5c1be868f125a 0x56c2af8561033a 0x24f2347cae90c42 0x7045da868f162a) (w 0x82412482430372 0xcea347c15b0ac2 0x2c1426046a7845e 0x1584248815b0a56))) (q (q (w 0x2a36546884c8eaf 0x1c9c46088a704d2 0x5e40e382e9160b 0x150a58ac62100ca) (w 0xef420283dd0b4e 0x18c4107862f06fa 0x1c341524b758b0e 0x3840c181351747)) (q (w 0x1a5c34a800d1356 0x230443981fb0dfe 0x1d409a49ab96c6 0x1b2c5d8c0e1175f) (w 0x1e3434a86a3001a 0x113c37f852f0d2e 0x218444e88a503f6 0x8445ba83ad1356)))) (q (q (q (w 0x161c318857b041e 0x187432c8347069a 0x18342418993020a 0x12741bb84790c0a) (w 0x1aac3b787e7092e 0x6741cb8501162a 0xba4248815b0abe 0x1940bc81c7059a)) (q (w 0x1d5c49e8ae90c42 0x71c1688bb502b6 0x188403281790d1e 0x8845c446958ac2) (w 0x175c351c27f0d2f 0x1b2e34a868f0abe 0xef42198a4b0d45 0x1a8e032849106fa))) (q (q (w 0x2ae41b78a070edd 0x2d844268479064a 0x230449a893d126e 0x157c1cb86a307c2) (w 0xb445da82e902b6 0x1940bc868f038e 0x1a5412a85610c42 0x272442f46958d96)) (q (w 0xb1438b86ab0e16 0x1a8e0838ae7050a 0x288c27c8a931279 0xbcc46088db161e) (w 0x6741cb8695037a 0x18840ad8ae90ac2 0x1b2e1d7892c8d2b 0x1d5e53783251099)))))) (q (q (q (q (q (w 0x230457d8285127a 0x67429588db0982 0x56c34a86cb0ac2 0x26ae31082f3037a) (w 0x1d5a503cb9b14dd 0x2e4c49b4757850a 0xed42508b630c3a 0x24d445384c11232)) (q (w 0x674295839706fa 0x71c166855f0ac2 0x1b2c4d5806502f2 0x56c574868f0d2a) (w 0x1d5c46d468f8c42 0x19e449e819d0d2b 0x1d5e0ad88c10d1e 0x21341928a3f1391))) (q (q (w 0x2a324d5c3971572 0x26ac3b786ab0e4e 0x9a448c83af125a 0x1d5c0de88a716c6) (w 0x24f40ce83971182 0x1a3c34289370cf2 0x24623abcae902b6 0x288c5b1892d075e)) (q (w 0xba417988db114e 0x2ba40ce83970eae 0x1a1449b8679127a 0x27fa3abc15b0d1e) (w 0x9744268a17063a 0x1c9c1b6836904ca 0x26ae49988f310ee 0x190c540818f0041)))) (q (q (q (w 0x1aac38b8a6d0506 0x2e0c0dc85031356 0x12845b1844f114e 0xd2c365892d1232) (w 0x5e41cb837d1446 0x24d42af8065033a 0x1a1449b8679127a 0x1d5c574815b0d1e)) (q (w 0x12745c889928c87 0x14043b787e71572 0x2eb40a9836e9357 0x1b2c4d586ab0e4e) (w 0x21345b182691232 0x190c46d81bd114e 0x19e449e819d072e 0x56c3478685126e))) (q (q (w 0x8c592464395d2 0xa5c0fd80210dfe 0xd3459b82dd0422 0x3f40828343068e) (w 0x12744c984790906 0x1aac3b787e71572 0x24643658501160a 0xdf40de88a716c6)) (q (w 0x1940ce8179072e 0x24cc47988770abe 0x24dc33c893d126a 0x1a3c32187570d0a) (w 0x230434a8ae902b6 0x56c0ce893d0c86 0x281a321c68f0cf2 0x2b62347c8dd050a))))) (q (q (q (q (w 0x14ba34ac20f0c82 0x113c4a345dd8bba 0xbcc5538b3c8d57 0x2aba365c1790372) (w 0x1bfe0bc81c7051e 0x1d5e24d860d0589 0x1d5a3f3c60d0935 0x4ca38bc7170ede)) (q (w 0x26ae1b78757974e 0x56c4ffcb091275 0x38409a415b8c86 0x281e52e8ad08c87) (w 0x1b4a50bc0fd02b9 0xc9c50346d38faa 0xed43558a5a940f 0x1b3c51882a28d57))) (q (q (w 0x77e0ef85449463 0x14ba52dc9c910b9 0x2a0624e89e393c6 0xb72546cb810265) (w 0x140445c4aaf8506 0xd5c33b4ae99152 0xbd45bc8a6895f7 0x2ab2582c15b0256)) (q (w 0x9a42b983d10706 0x1fa40de8747113a 0x113c511876f1176 0x11ec46688d31572) (w 0x234446186850cf2 0xe5c0ce8a0f1182 0x283e0ad84b70abe 0x239c5dc844f13c5)))) (q (q (q (w 0x288c28088db11b2 0x2cde0b380b4962b 0x2c74034807d102a 0x2c545af892b1172) (w 0x299414182b4967b 0x2024059809b007a 0x237458e806900fa 0x2cf425a88a9128e)) (q (w 0x19e434284bf096e 0x1bfc0fe82430382 0xffc1cb819d0d96 0xef421d843307e6) (w 0x5e44e084bf096e 0x1b2e1be815b00ca 0x7f4103833f1689 0x2d2c0bc89c1038e))) (q (q (w 0x56c2af806506fa 0x1874089848a94cb 0x83c182830b131a 0x7045a682b3044e) (w 0x27043658a65051e 0xef41ff83fd141e 0x5e458284b7097e 0x56c2af806506fa)) (q (w 0x2a4c51188d28d97 0xef446888c3086e 0x12dc25f8a6b05ea 0xe5c0ce86cb0c42) (w 0x4ac2b0806506fa 0x113c54046cb82b6 0x283e53e893a9383 0x1a52532c4b702b5))))))) (q (q (q (q (q (q (w 0x442a28b890916 0x187234ac395008a 0x66c14a80110916 0x151c32085a3041e) (w 0x1f458e4b058a86 0x1a5634a8b04967b 0x70414e817914fa 0xdf41de83fd07e6)) (q (w 0x6f42af8a6500ca 0x1a5449d4b058d96 0xef41f983fd160a 0x1941be817914ca) (w 0x1b2c0de81c1053a 0x56c17786210abe 0x2c1625f815a8d2b 0x1a541ff84b70779))) (q (q (w 0x56c032837d160a 0x2c163f486ee8d2b 0x2d1644f8a231151 0x2c52589cb13128d) (w 0x2d258ac397033a 0x2c543474b4b811a 0xbdc3108685033a 0x299434a86cb02b6)) (q (w 0x1f459b87fe8d1f 0x288c46c8b1d00d2 0x2ab401f83948d97 0x1a403e88090166) (w 0x246c3558b1d0ae6 0xe5c58982690d96 0x10ec21983f306fa 0x1b2e34285fe8d57)))) (q (q (q (w 0x71c5a282430d56 0xe5c0bc819d0d1e 0x1a540ad85610abe 0xdf453283bd0866) (w 0x2ef449e468f80ca 0x253434a8397033a 0x2cf440a46ab8cf2 0x22e436580b512fa)) (q (w 0x2c1c4958143028a 0x1aac3108a9305ee 0x10dc219843b0d1e 0xe5c0ce8a65077a) (w 0x56c2b0806506fa 0x5160ad84bf0d2a 0x283a0adc4e51275 0x10dc0b14145828a))) (q (q (w 0x1a564fd82a08d1f 0xef2355c4e30289 0x2c040a24815897e 0x12dc49641458d56) (w 0xc54189861c8d57 0x205621b8814862b 0x27ee2c683310c7d 0x1e0a532c4e31279)) (q (w 0x2bea4efc3f113be 0x92c0544aad8c6a 0x2c4e136836a95f7 0x126a58ac26706dd) (w 0xb261648add95ba 0xad259bc227067d 0x81c19f4b3d8332 0x9ec5a54b4583fa))))) (q (q (q (q (w 0x2d86063848a9697 0xcf619e82010681 0x19d21a0c2f70c41 0x20561be8afd102a) (w 0x71a5b1c4bd12b5 0x92431082ef05ee 0x1940bc8b63102a 0x75403c880a902b)) (q (w 0x151c20d817f0166 0x1fa437782690a86 0x17fc08389550e2e 0x20b445588df127e) (w 0x12e41f083dd07c6 0x18cc21b8405077a 0x92457e86710cea 0x6740e382090496))) (q (q (w 0x2c1c1be839702f2 0x1f6453343e180ca 0x41c19387170fd2 0x20b446f893f118a) (w 0xc9c53d8ad094cf 0x230a53dcaff103e 0x2372503ca7b140e 0x1624503882115fe)) (q (w 0x10dc33a83430a8a 0xe5c53384b9077a 0x11ec49d4a0786fa 0x2344475894b15ce) (w 0x188c3168a071072 0x281e0328397033a 0x299e1b68a0b058d 0x19bc21b84b90779)))) (q (q (q (w 0xf8452181e1140e 0xdf42b0855f028a 0x2c3c4624a7b80ca 0x29ec41688df127e) (w 0x674503866f09f2 0xf840f08a43072e 0xf862af8561028a 0x1494337858716c9)) (q (w 0x15842af83e1076a 0xf742d2854287c3 0x2c2c21b8405077a 0x19c433a85870c66) (w 0xf840e082d115fa 0x157c032837d02f2 0x25321f0c6210ac2 0x1a8e1cb84af0d46))) (q (q (w 0x281e134857303b5 0x17fc3f4897d0dde 0xef408384330e2e 0x90c03f84af129a) (w 0x234c52181c71172 0xdf41cb81790d46 0x256c47684b91256 0xf840ce80651076)) (q (w 0x1a8e2b08145102a 0x1a7238bc2e90c41 0x29c40ea469d8706 0x1a742a3817f054e) (w 0x9542ca8983064e 0x24f407285ff0bee 0x1a7645c892b00fe 0x1bd43e086cd0269)))))) (q (q (q (q (q (w 0x9a437ac57303b6 0x39403f869d12fa 0x24f4495847b0866 0x12bc25c894d077a) (w 0x6f445c871711a6 0xf8441d895b0d46 0x1941be819d102a 0xf860a285610abe)) (q (w 0xef41c183f31541 0xdf41cb84af07aa 0x1a8e20b85448d3b 0x12f441d48158a8e) (w 0x2b9e58c83d494f7 0x1a7257ec5890bc5 0x15cc0ed86f91622 0x25f44bb826900fe))) (q (q (w 0x2e5a34ec4b91256 0x23b442f86f981be 0x24f434e88b9037a 0x12f441d84af129a) (w 0x157c0328397033a 0x5144ad868b0d0e 0x2ea41b7455f87c2 0x2bfe27888508d3b)) (q (w 0x19e44ac8b11925e 0x5141f0855f0d02 0x4740a6816487c3 0x45c16e414d86a6) (w 0x1fc37a455f85de 0xed41d684c08deb 0x2d9603f81da96c7 0x180c3304b758ae6)))) (q (q (q (w 0x2d8430e4b818aaa 0x161c2018585120e 0x2d863048554920f 0x8841584b838936) (w 0x2e46112864b0c2a 0x17a25c9c5ad0cb1 0x1f4c3f64ba99426 0x2ede3458620975b)) (q (w 0x13525dec5410acd 0x243a379c28f0de6 0x2c143b74bbf8242 0x1fc03c88048edf) (w 0x2f0e28c86729783 0x2f162ad89eb0935 0xb7a5e3c7dd0f41 0x174a5e4c06300ca))) (q (q (w 0x16e450f4bcb8872 0x18242ac4bcd8b6e 0x2f464cf83d4979f 0x1ef25e9c5410ac9) (w 0x1e8c2f18bd58fa6 0x2f663dc85e897af 0x15625ebcbd70aad 0x1ddc30587930f4e)) (q (w 0x2f6e30185548eef 0xb2624d87770591 0x1e923bbcbad0f45 0x2f1c3b247a58f82) (w 0x1e7a5d6c5590f83 0xc1459b479f960a 0x1d2a582c2b50566 0xf642f5874b97aa))))) (q (q (q (q (w 0x159a59bc07d08a6 0xb6a5e3c19d072e 0x2f3c24d4bd58382 0x2f7e2ca864a97bb) (w 0x2f8649b85ad1261 0x216a514c2451451 0x16c2b34be389e2 0x2f9e01c854697cb)) (q (w 0xac25f4c6110ce1 0x186415a4beb8c32 0xd861b0800c97db 0x156a5f7c39d0591) (w 0xd6c51d4bf1873a 0x2fce12682da9477 0xd6e316835b0ce2 0xa3c4c6824905bd))) (q (q (w 0x2fde51e865e97eb 0x2fe63188bf5041d 0x1d962f18a1b0ec9 0xf525b6cb6d0569) (w 0xd0c1704bfb9576 0x286c2f14bfd833a 0x99c40847db8fb6 0xc2c30e4a1b84d2)) (q (w 0x300607b8b3c97ff 0x58a398c7330e61 0x300e1ac82e10496 0x9fa602c6230c9d) (w 0x2fd456a4c078442 0x1fd4135883495ab 0x16b41ce8bc49813 0x5c00780f89817)))) (q (q (q (w 0x303e03082da981b 0x156c608c7770cbd 0x1e8a609c39d0b5a 0xe3c2a147a38fa6) (w 0x15042b14c158b2e 0x3066312865a982f 0x19d433985c71615 0xb0c1a186729837)) (q (w 0x152260ec6070c46 0x30863248c1f8c22 0x2c2c10783570ce5 0x2bee02e8afa9847) (w 0x18e214dc17b0535 0x160c2ea46398b0e 0xf061be83c08bab 0xeea2e8c5830ba1))) (q (q (w 0xdf41df43bb86fa 0xef61be83bc877f 0xe52245c37f0915 0x5e40e3439586f6) (w 0x7260bc81c8838f 0x16a22e9c5830ba5 0x5dc0cd45a98b02 0x294e2c18a528337)) (q (w 0x28a2064c3130191 0x160c5e5431382ee 0x164e2bc85929453 0x6ba2c8c5790b21) (w 0x5c40d941af82e2 0x6c60b881b08367 0xe2a1c6c3730719 0xdd41d4438b86e6))))))))) (q (q (q (q (q (q (q (q (w 0x16f62bd85bc8753 0x14fa2ddc57b0b75 0x5bc0c2453f8afa 0x61e0b78186830b) (w 0x1bca52cc89b14b1 0xce45c846f385d2 0x167e101859e9723 0x10aa551c5811545)) (q (w 0x9ac59b442b8a0e 0x2cde2b68c1284d7 0x2f325e5c56d1815 0x6c0504bcd8af6) (w 0xd460b783508143 0x3234dc69b0019 0x1a6400646938d26 0x1a6635a80bc801b))) (q (q (w 0x7ea05ec6b70179 0x1bf40fd46b58df6 0x7ee38081fa8d6f 0xfc2120c7070481) (w 0x1d541f846fb8ea6 0x1c063ac83f08dfb 0xfc2383c75b07e1 0x1d7c21843f18eba)) (q (w 0x1d4e3cc853e8863 0x14fa3aac79d0a7d 0x1e6c29f47598f2e 0x1d6e3e4860e8a7f) (w 0x183a3aec7cb0c1d 0x1f34307475f8f9e 0x1a663f486988c1f 0x10c2120c7e90481)))) (q (q (q (w 0x1f7405e44318fd2 0x1d6e3ee875a817b 0x1b3a3aec7d30eb9 0x1ccc36e46cf8f26) (w 0x1ace39986b28dbb 0x1bea35ac7d50d69 0x1f5c34946fb8faa 0x1ade3eb86b68d27)) (q (w 0x1d6237ec7d70df9 0x1f4437047338fae 0x1ba63e886e88dc3 0x1cfa39bc7d10e6d) (w 0x1f443d6473f8fa2 0x1d4e3e887528eb3 0x1d0239cc7b50e71 0x1ed400647418f6a))) (q (q (w 0x7ee3da81fa801b 0x1ac2380c7b50e01 0x1e1c36b46b18f0e 0x1cee3c3873a8daf) (w 0x1a6a3a1c7870e85 0x1e1c383469b8f0e 0x1b9639286e48e0f 0x1aba376c7250dd9)) (q (w 0x1c9435e46af8e4a 0xfee1fd80208d7b 0x821bfc37f0041 0x21bc010437b86f6) (w 0x1e1e48280208e4b 0x821b8c3710041 0xe04010437d86fa 0xfd61fa80208703))))) (q (q (q (q (w 0x82200c4010041 0x23c401047939146 0x1e6647a80208f2f 0x823cdc9130041) (w 0x242c010479d922e 0x1ed647c80208f5b 0x823e4c8d70041 0x209401047cb9202)) (q (w 0x1f3e47e80208f9b 0x823e8c8030041 0x7c20240219092 0x5600a8404803f) (w 0x32200dc01b0809 0x5b439240c982f6 0x1c964458786880b 0xe021b8c87106e1))) (q (q (w 0x5d43aa438182fa 0x14fe0ba853e8eab 0x1d4a399c1750e65 0x218c3c9475382ea) (w 0x1e4e43a87968f0f 0x1e6a3cbc8790f31 0x226c3ce4799912e 0x1e7644787ac8f37)) (q (w 0x1f223d6c87d0f69 0x22143e547b590d6 0x1f2e40d87cc8f93 0x1f423e6c8810f9d) (w 0x20fc01047cf8ff2 0x1f4659882e08043 0x282135c57304d5 0xc9c42e40a1801e)))) (q (q (q (w 0xa1c54e47d3864a 0xa8c0c187d58512 0x7c48747d7854e 0x1f764b780150036) (w 0x1fa608c811306f5 0x1fe608c8113121d 0xb0a401c1bd0acd 0x21263f988258e42)) (q (w 0x180431882790675 0x21be2ca86510c92 0x15141488599067d 0x6445f682b9056a) (w 0x143428a801a9147 0x64414982b491af 0x23d651d82dc91e3 0x23e645f839d118d))) (q (q (w 0x1274241839f1649 0x16b446348fd8932 0x63c15a4901919a 0x26ec4c84905851e) (w 0x244e0de85649217 0xdba48bca7503ad 0x1041584b318632 0x11fc23e8a9a9817)) (q (w 0x304e22783d89537 0x28ac4f98a510545 0x6840d38a9c984b 0x309e3168672953b) (w 0x30a62c485ab0bc5 0x2c92615c19d03ad 0x13f45244c2d81fe 0x111c22683f09493)))))) (q (q (q (q (q (w 0x30c606d8134985f 0xafe09982bf03b5 0x30ce2f486570a5d 0x178a61ac26906dd) (w 0x75a61bc5790af6 0x1f1261cc17102de 0x135c1f84c3b8da2 0x2ce436882be987b)) (q (w 0x1e543e28c32857f 0x43c00686c29867 0x1c1c3d885928d87 0x310614682c2987f) (w 0x14946134c4381fe 0x311e30682c2988b 0x1932624c247180d 0x7ec3914c4b8c62))) (q (q (w 0x3435d41fb866a 0xcd60d28558801b 0x1476291851d0fb9 0xb12291c0d10d35) (w 0x6c3cd46bb8346 0x1782391c977002a 0x16b42aa4c4d8b12 0x30b60818c2c989f)) (q (w 0x25c24dcc9c31371 0x31462bc857f0c7e 0x47e08f8125121d 0x196a092c129177d) (w 0x1d825dfc2370472 0x115e22b87618df6 0x309a629c67b1525 0x1b141f84c5586ba)))) (q (q (q (w 0x315e33d8c268d8b 0x5e42c1824d154d 0x316e305855898b3 0x1562006c00d01e5) (w 0x38c09a405380a6 0x10b42aa40f380e6 0x1440294c5d884e 0x317e292867280a7)) (q (w 0x2d62630c07f03b1 0x34427b4c638886 0x1c04592877f01aa 0x15ec32c40d196b2) (w 0x18ac32e4c658afe 0xebc2b14c67868e 0x31ae18c836898d3 0x1962636c07f07ad))) (q (q (w 0x31be281852f084a 0xdea006c0b90019 0x1b45ce4c71808a 0x4d45b781dc973b) (w 0x31d63018c6e98e7 0x31c263bc3430cb9 0x49c1714c7182ee 0x31ee360810e98f3)) (q (w 0x280a63ec62b0cb5 0xdf263fc3390b3a 0x97c3814c81803e 0x7042b24c8384ae) (w 0x19ec63f4c858b86 0x5400d87ac990f 0x76a644c945003e 0xda253ac36d14ea))))) (q (q (q (q (w 0x319c50f4c8b8e62 0x2e94395836898cf 0x323e1a9820e991b 0xdb2648cba70269) (w 0x26844dc4bf797ee 0x1e7e3cf81da9373 0x1f72649c9c30cb9 0x16ac32c4c958c5e)) (q (w 0x158c126820e992f 0x167430886310ace 0x192a64cc6510c9a 0x9446114c9b8c62) (w 0x31fe63f8c271526 0x83c553859d0c95 0x327e1c183d4993b 0x1592650c01b18e1))) (q (q (w 0x19fc2df866f0c22 0x19bc30885629947 0x19fc65185bf028a 0x329639087a89947) (w 0x329e28184fd0e0d 0x32a628184fd16b1 0x1c8a655c9f3091d 0x197a391c977003e)) (q (w 0x49c4f84cad8b56 0x32c633c8a02995f 0x2dbe0ed8b6f0265 0xdb2659c679184d) (w 0x14bc3ca8731057e 0x5dc1584cb584d2 0xe5c2554cb782f6 0x4d44c5852e9973)))) (q (q (q (w 0xeac1d88c809977 0x7c00d879c9903 0x26841614cbd92d6 0xd2c4dc4cbf8e4e) (w 0x158c12681c69373 0x2e943524cc18ace 0x330e393836c8d4b 0x299a662c34b1372)) (q (w 0x69453a4cc7834a 0x302e60582b29993 0x1742665c9c30cb5 0x309c5498ccd84a2) (w 0x189452a836c999f 0x3346312865894ab 0x334e2e3835f0ce1 0x174a5eac35917a9))) (q (q (w 0x31742974cd5886a 0xd240d582c098bb 0x30b40d682c499af 0x33663818b530d36) (w 0x317421284210aa9 0xdcc1e888ee884b 0x98c1b74c5d86ea 0x158c1f0856499b7)) (q (w 0x18fa66fc65319bb 0x3f41704ce1864e 0x3396278884099c7 0x5840af824f0151) (w 0x1faa054c3fd0a1e 0x1a24324415f8eb6 0x339e3f8865e849f 0x2f92674c5890a95))))))) (q (q (q (q (q (q (w 0x165c3004be580b2 0x33b6302849899d7 0x19412685610391 0x16bc1cd855499df) (w 0x33ce2d6865e99e3 0x287a67acbed0a8d 0x197421485b50c56 0x26744e184970cbe)) (q (w 0x33e650a855a99ef 0x2ab25e7cbcf1309 0x6542a24aad8b56 0x5142b24cfb8b32) (w 0x2b6c6734cfd8ac6 0x157a673c9850b5a 0xe5c5dc4cff86b2 0x340e2a085449a03))) (q (q (w 0x150a682c67f0c41 0xe5c5de4d078a82 0x2fce1288bf29a13 0x2e1a685c1c51779) (w 0x1882607c28f181e 0x1840e44d0d8d0a 0x34462a08cfc9a1f 0xd82689c5b30cb1)) (q (w 0xfc447e8101020a 0x10ac2184d1596b2 0x270c4ce85b30732 0x10c64f585548857) (w 0x27ac2ac4d17893a 0x346e50985e09a33 0x2e0e4ce8a471705 0x72268ec2470ce9)))) (q (q (q (w 0x1d1c1eb4d1f8486 0xb8402e81629a43 0x349623d8bca9a47 0x349e0b881730581) (w 0x2002694c1070935 0x110423983d300f6 0x1872400c37306ea 0xa141514d2b8a82)) (q (w 0x34be1c885469a5b 0x4ba698c4e5108d 0xd2c4dd4d3381ba 0x2c7c32d4d358a02) (w 0x16ac6884b1f86ce 0x23fc69cc65f1a6f 0x34ee56d8ce70fe2 0x19d269eca330545))) (q (q (w 0x94c0b14d3f8b8e 0x3ac4234d418cea 0x244427888469a87 0x351e239853a9a8b) (w 0x11b44774d498d12 0xeb61d685629a97 0x353617881910571 0x26ca6a7c5bf0cdd)) (q (w 0x145433a4d518c5a 0xa8a6aac5c51aa7 0x8ac0cd4d5781d6 0xddc6a1848e9ab3) (w 0x149c33a4d4386e6 0x20046a54d5b8b8a 0x209641287789003 0x2f0a6a5c73106dd))))) (q (q (q (q (w 0x3576343862d06be 0xaca6afc9b5025d 0x1c2c1514d6185ea 0x2340a34d638f8e) (w 0x30943b84d6582ce 0x32fe65f83689acf 0x99c1b64d69864e 0x35b63128a049ad7)) (q (w 0x2d426b7c2850eb5 0x15125a8c37306ea 0xe542a34d718b2a 0x34e26bacac91ae7) (w 0x267c6944d398696 0x15cc03f8d7787aa 0xbcc17a88a11046 0x35e61b9837706ea))) (q (q (w 0x35ee142834b0585 0xdcc1bb80e5091d 0x35fe17a86209afb 0x15126c0c4e31221) (w 0x1ec0994d838556 0x19bc66686729b0b 0x1ea43908a6c999b 0x288e0d28a229b0f)) (q (w 0x23ca6c4c5011ad9 0x4540a34d319a62 0x363628c853a9b17 0x151a64dc5951935) (w 0x34f42474d8f8a82 0x364658182a29a7b 0x2c5a6c9c32515ed 0x41c6bd4b178656)))) (q (q (q (w 0x365e3168bc29b2b 0x366613684530bd1 0x1a5a6a2cd4511e5 0x326c325820f0c22) (w 0x17dc3008247154e 0x240c43888010b2a 0x35e431046978d0e 0x351434386971212)) (q (w 0x27cc5bf8d7d117a 0x23bc69487710eea 0x12e447b88f31046 0xdd448684af097a) (w 0x23ea34bc8d506ee 0x17a234bc6971a62 0x1efc2f3480184d2 0x125c69d88ee91ab))) (q (q (w 0x14041bb8375097e 0x15b44cf8c5c9a63 0xddc477844f130a 0x191c02182b898bb) (w 0x151c2a28ac9072a 0x197a69dc2f30322 0x19ec63f4d4593ca 0x35e62ac88fe98ff)) (q (w 0x76a2e4c5c90bf1 0x35642a14d7d833a 0x366e30b8d598a8e 0x7aa6cec2ef1219) (w 0x289c1714d9f837a 0x368e08b86969b43 0x240c4388a3b0fa1 0x8ac2a34da58d2e)))))) (q (q (q (q (q (w 0x24341778d071b4a 0x36962a08da30d2e 0x1f4448483431a61 0x188467e822b0bda) (w 0x341c2a388fb11ee 0x240c17784bd096e 0x24542a086971b46 0x2862698c90d1b4a)) (q (w 0x19ec3244da58d12 0x36026d3c62d0b2a 0x36a64848d819a1a 0x6742ac4dab8ada) (w 0x1d1c48a8a4713de 0x242462e8b510a02 0x23bc4798dab1b02 0x12dc25f88fb11ee))) (q (q (w 0x23fc48682ef097a 0xde41ba8da31a62 0x6f416f4d318d2e 0x368e14182a29b03) (w 0x2d444888d0d1211 0x29044884b5189c6 0xdd455c891509c6 0x23ea6d6c8f306ee)) (q (w 0x36b66d68daf897a 0x2dfc6d78b5111e5 0x2d464778dad0eea 0x12fc5a884b711ed) (w 0x15cc6cf88a096a3 0x1142a285ed1212 0x36b62a086970072 0xb8414a8251041d)))) (q (q (q (w 0x21c40de818d05be 0x36a26d7c6971206 0x15146d788a10ae6 0x36b43f48395082e) (w 0x23fc68885410c42 0x12fc47d88ef1b56 0x1a5c4388b51097a 0xad23f4c8f31a62)) (q (w 0x24325a8c19101ea 0x16ac5da47e98fd2 0xde41ba8c4e9a63 0x36a6114819a989f) (w 0x1fa634b8d9d0fd1 0x2ada6cec2e50565 0xda26d5c2e50322 0x3944d74dad864e))) (q (q (w 0x36c64de82c49b5f 0x6c00a801f0f2d 0x3dc3cb4db3926a 0x91c2e94db581ea) (w 0x64414882b09b6f 0x104426483f09b73 0x36f6022819a9b77 0x15146dfc543044e)) (q (w 0x165450c86490c22 0x8f40d74dc18d0a 0x200a6e1c5550ab2 0x15b46784dc58a82) (w 0x364076836099e3 0xd7c33c8c5e9b8f 0x7c3e54c5f8c5a 0x1f2e41980150036))))) (q (q (q (q (w 0xb0a6e4c67d1785 0x26744d08107137a 0x8bc182820e9b97 0x32f26e6c64d0c92) (w 0xb8265ec96b002a 0xcc0f24dcf822e 0xd40f24033807a 0x1f5415140418082)) (q (w 0x374607b8b6c8fab 0x1b8408586bb0309 0x374e3818b530d36 0x295a6eac4210751) (w 0x1d7a6ebc34b0a02 0x1c8444a88990c4a 0x130416286870d02 0x5cc0b8812b020e))) (q (q (w 0x376623d849102ea 0x220c39087f31a71 0x2b6c23d8501130a 0x138c44a4d398e3e) (w 0x34e444c86791bb7 0x377656d89909a73 0x183a6efc0eb1079 0x5cc23d85011bba)) (q (w 0x138c43b4ddd82ea 0x4342d986c49bc3 0x281432c84e109ae 0x5cc3ae8ddd0fda) (w 0x21b40ba800b0012 0x43623d8501110e 0x264427086fd0d7d 0x1c844ce842b14da)))) (q (q (q (w 0x5cc0b887950f12 0x221c436800b0012 0x113c08686290a02 0x21dc22785010a5e) (w 0x12fc25b887310f6 0x2254342888d0256 0x2684661410d9bc2 0x1d766f088948d8b)) (q (w 0x43608688990cf2 0x434661c4bd10fd 0x21cc69c8876821b 0x2fc2024d39897e) (w 0x6d455386f30566 0x5b45c38c0f05b6 0x3776174828f1112 0x4640898c010809))) (q (q (w 0x6546474c01851e 0x5b41ac8aa70562 0x323e174828f1112 0x1bcc18c82690d39) (w 0x303c06780bf080a 0x22346ee886101fa 0x2e1c60088191a1a 0x1012600c2e9191e)) (q (w 0x303c6008b3d023a 0xba46478b87051e 0x3006646812e880b 0x21da020c2230081) (w 0x2254646c83d09e2 0xd40f74405880a 0x5c41ce8558991f 0x10144484ddd82ea)))))))) (q (q (q (q (q (q (q (w 0x5bc0b88c60880b 0xb9407b890498c3 0x63c01a81ea920b 0x2f4e0e08bd29bc3) (w 0x12aa525c6891495 0x27f424c4de3824e 0x379603c813493fb 0x340a6f3c2691871)) (q (w 0x12f44484de98b2a 0x37b634388909bd7 0x21cc2b98a191119 0x37b431082f310c2) (w 0x37be44884b91122 0x22326f8c4b91121 0x15c42b988831bd2 0x37bc1558df110e6))) (q (q (w 0x37b431082f310c2 0x2d1c43b4def9122 0x76437b86cf107a 0x21846f7816f02e2) (w 0x37ac40c862105e6 0x21ca5a3c8911bda 0x21845a3807f0972 0x37ac40c862105e6)) (q (w 0xb125a3c8911bda 0x2c3424c4deb820e 0x37b606f883c961b 0x1c7c367812f10ee) (w 0x5c46f7c107058a 0x188417a881902e6 0x21ea6f8c40510d2 0x37c66f88df38966)))) (q (q (q (w 0x155c44c83431a61 0x26845238a6d1a4e 0x15c403f81d90dde 0x5c44418df110e6) (w 0x20640ba816f02e6 0x290c430862105ea 0x4d2698c40510d2 0x21dc38f86cf1bda)) (q (w 0x2e226f6c87300fe 0x17346118df1832a 0x37b453688990a4a 0x21ec25985411a22) (w 0x22240b6817302e2 0x218431082f51032 0x21a45a3887f1486 0x20646f78d31080a))) (q (q (w 0x5cc0b8862105ea 0x2ed2698c40510d2 0x34c44484ded8b7e 0x37be33c88909a63) (w 0x1a144464df59a62 0x1e942ab85ad1122 0x5cc0b88a6d0e3a 0x1c746934df782ea)) (q (w 0x138461f4df98696 0x21cc22785e110ee 0x1404281887b0966 0x1c843f9865f1492) (w 0x5c46fc87bf14da 0x221c43681f302e6 0x22345a3887f0c76 0x21a4698834b0d0a))))) (q (q (q (q (w 0x2d1c43f8d37080a 0x22646fb88831122 0x34c420288691bea 0xdb45058d2683e7) (w 0x197c2808df29417 0x21fc2b685ad10e6 0x34c4342888d168e 0x37d62a08d3a9be7)) (q (w 0x20626fbcd310966 0x21ec69c8dd7020e 0x34c45a3887f1bee 0x37cc441871f15b6) (w 0x5cc53687210fe6 0x1014434834b02e2 0x9a450541f383e6 0x1a1444681f310c2))) (q (q (w 0x21a41a58d311122 0x34c46f78899080a 0x282e608855683e7 0x9a461c8aab0bd1) (w 0x1d72555c573089e 0x1d76257887f03e6 0xe45a3c4170729 0x34c634086209823)) (q (w 0x12f440c8dd910ed 0x101443486210972 0x223269cc75d10f6 0x1a04345889914c6) (w 0x21a469c82f310c2 0x298e0b98171080a 0x5d40b9847b0eb5 0x225431288771bb3)))) (q (q (q (w 0x41c162871903e6 0x1d7443d82f51032 0x5c420288691a72 0x16fc4464def82e6) (w 0xe7433782691106 0x1fc694862303aa 0x21cc23d8dd909f2 0x226425c88771322)) (q (w 0x21840b78a631bde 0x1c74595871905e6 0x41c162871f15b6 0x1d7443d82f51032) (w 0x5c420288691a72 0x5c46f5440582e6 0x7cc6ed475d82e6 0x7ce43b840510fe))) (q (q (w 0x101631285010cb1 0x2242531c4bf10e5 0x32e42ae41f383e6 0x19d433985ab0c26) (w 0xef265cc17502e2 0x37662b28d398872 0x7ba6f5cdc51105 0x337a6f7c0890316)) (q (w 0x377c1524df38b7e 0x7cc432816f02e6 0x28444f6875c9bbf 0x1d760f9886502de) (w 0x20f26fbc6891365 0xa8241ec87f09ca 0x1c546938c3906c6 0x37743d487211672)))))) (q (q (q (q (q (w 0x21940b781730ae2 0x16ac5554ddd83e6 0x22646f68671111a 0x5c46938ae50686) (w 0x379a555c1f310ca 0xc645ef888d0ae6 0x1c745158b2b0542 0x5bc0b98aab0e32)) (q (w 0x2b92555c1f310ca 0x18b43ad88990e32 0x5d40b981710c46 0x330a693c1f310ca) (w 0x22446ee88831556 0x11ec693875d1032 0x22445318c8d112a 0xbdc430875d1032))) (q (q (w 0x18843ae88191122 0xbb4310475d9122 0x20f625c883c94c7 0x31842b985951119) (w 0x188c324883d10e6 0x1c2c38887c71656 0x188417788191732 0x218423d817502e6)) (q (w 0x22543ae886914c6 0x7cc4328891191a 0x2e6408688188ebb 0xfa2086c1f310ca) (w 0x206466a80e5171a 0x34445de84bf0382 0x15cc034888310e6 0x75443483970ade)))) (q (q (q (w 0x1dac5728bb91872 0x1c4c4d0899d1656 0x9a4086870b0e22 0x219423d816f02e2) (w 0x756446889903e6 0xf0c04186af185d 0x18a409a8b210a5e 0x1f1c36787910982)) (q (w 0x394152870b0e26 0x2400281731032 0x221c436817502de 0x7cc432847b0922) (w 0x75444c8501111a 0x19e4342868710fe 0x22443ae8c8d112a 0x21cc4c28dea800b))) (q (q (w 0x2ee44348397097e 0x1c2c4d0899d15ca 0x219423d8171021a 0x2184002850103e6) (w 0x1a1443f889903aa 0x22443ae86870cf2 0x1643b8c8d112a 0x13da086c6290eb5)) (q (w 0x181455c416f8812 0x376a0b9cc6f0842 0x21ec257887f0d0a 0xd0c65c4175800a) (w 0x1494651888315a2 0x2b94097889901fa 0x1c4c4d08a470d9e 0x3945cc88690e16))))) (q (q (q (q (w 0x12dc310881905da 0x5c4257887f02ea 0x1443d81f310ca 0x21cc0728b2682eb) (w 0x21ec25b84b31032 0x7560f98865000a 0x5d443087130d9e 0x2e6425b881882eb)) (q (w 0x2194002887b02ea 0x21da0bac87703e6 0x75638986cf03aa 0x311462f862d1b99) (w 0xbb44348ae51132 0x22240b681710c42 0x1443d81f310ca 0x2b9463d8ca882db))) (q (q (w 0x22540b686791132 0x4bc29784e309c2 0x206443980e5089e 0x12bc25b84b310fe) (w 0x21b4005800902e2 0x21ec0f98865110e 0x21dc0ba888d000a 0x1e44367870b1342)) (q (w 0x160ea88610e26 0x160028ddf10ed 0x17e430084350ba9 0x2e02283948013) (w 0x5b62cd84690c01 0x208a002c0051121 0xde429f41718fd2 0x7561bc875282eb)))) (q (q (q (w 0x1cca0f9c3790ea9 0xba4607453f86f2 0x19ee33d8dec8d5f 0x2d42399c5791b75) (w 0x15e461f475385e2 0x10ae283842a8eab 0x27823a9c2930ea5 0x1404673475d8cf2)) (q (w 0x10ae222842a8fd3 0x206645a8087121d 0x110c0388dc71879 0x141e883d50892) (w 0x135c27083f09047 0x1406d8522907b 0x148e00f8ca081b7 0x21865e08a99104d))) (q (q (w 0x2a4a39ac0050e69 0x1a0c6a348658cfa 0x21b651982a690d3 0x1942439c3e50bed) (w 0x26746d84877882e 0x26d4694487b9342 0x41c03f839d0262 0x120c080849a90ff)) (q (w 0x26d44c84883873a 0x2d542ab4887825e 0x22361ce85549113 0x1872448c1070261) (w 0x1442ad48958c5a 0x5d41cf85ad0936 0x10ac1f8870706c2 0x14523899d0c12))))))) (q (q (q (q (q (q (w 0x278608084989133 0x28ce04281bb03d5 0x1bf637e87830a15 0xfc23c1c39d0935) (w 0x141b08a9989ba 0x42414682c49557 0x1a4435c80ee96a3 0x84c0c340ef800a)) (q (w 0x2d56331861c830f 0x7925ccc5cd0ced 0x19e45494c0f836e 0x42408580ee9527) (w 0x8f42f440ef820e 0x18146894c39846a 0x17a410c8754987b 0x27945c94c3f8bc2))) (q (q (w 0x31861478d9c98bf 0x19625d4cba90cbd 0xea2637c6290a0a 0x141c50f47458e8a) (w 0x266263dc0050a0a 0x19f462a4999850e 0x32862d18648991b 0x2f3265cc4090a5d)) (q (w 0x143eb4bcd800a 0x2a760028a9c8faf 0x1a4a348c0050d21 0x1454d4693800a) (w 0xd8600283609537 0x1a6a592c0051649 0x14381469b800a 0x1c1600287048e07)))) (q (q (q (w 0x1ad25a9c00516a5 0x1435b46b5800a 0x23f600288fc8d6f 0x319a361c0050d85) (w 0x1450f4c67800a 0x320e0028c82943f 0x3420fdc00503f5 0x1400640d1800a)) (q (w 0x30b60028c2c801b 0x33da661c00519b1 0x1468a4cd9800a 0x1f5600287d499ef) (w 0x374a689c0051b8d 0x6ec0f64005800a 0x2344064d15810a 0x12dc414480d905e))) (q (q (w 0x24da6a3c92d1a4f 0x25826cec93b0d0a 0x298a6d8c5b30b6e 0x1bac0d84dbb8d0a) (w 0x1c043bf4dc78d36 0x1a6c381416f82de 0x376e1d085589ba7 0x98e22b8263143d)) (q (w 0x2bda6eec9ad05bd 0x12fc48f4ddf81ca 0x15044894de7905e 0x37ae68983f09227) (w 0x1fca6f6c5d50bf5 0x6d41074c8b9916 0x37e630a863105be 0x20e04186910d59))))) (q (q (q (q (w 0x37ee0c2869b0dc5 0x6ba6feca6311d5 0x197a6ffcb530dd2 0x113c5d44e018a0e) (w 0x381622785e89c07 0x37c703c107110d 0x5400d87cc9c13 0x17da705c953003e)) (q (w 0xfc2706c59b08ca 0xe641e84e0f86c2 0x16543004e118886 0x7b401b81e69c27) (w 0x385e30a86489c2b 0x39470cc0dd1099 0x2cfe0bc8b3e9c37 0x37ea70ec2e717e9))) (q (q (w 0x387e15082a3005a 0x7ca710c1970a95 0x388e1ce839f1a26 0xcea35fc6930d7d) (w 0x2cd2712c1fd040e 0xee42b34e2785ca 0x13ec5ac4e29837e 0x6d45714e2b89fe)) (q (w 0xbb417082dd15c7 0xb8457188f49c5b 0x3dc1738b3c95c7 0x355e1928d569c5f) (w 0xb0a718c3851c1d 0x1512719c285020e 0xfe42a18e358016 0x159271bc5850b02)))) (q (q (q (w 0x16c1de4e39833a 0x1594032856280b7 0x38f62c285831c77 0xea65ac873f0751) (w 0x2b4239fc1d516b1 0x18944d84e3f834a 0x160454281d69c83 0x3940984a858b0a)) (q (w 0x391636881309c87 0x2232723c58d143d 0x19c44bb4e498c16 0xb6c68782dc9c97) (w 0x39364f589849a1f 0x38da727c39d07a1 0x29c40ee4e518966 0x21ee083887a94e3))) (q (q (w 0xe523a2c3610e89 0x18346944e538086 0x161c3244e55858a 0x36f42a14e578b02) (w 0x16041018dbd8a8a 0x42424c4e598b0a 0x18c02f81509cb7 0x1740a84e5d802e)) (q (w 0x17da0a8c01700c2 0x397e4a9868b08e6 0x331628081071989 0x39862808d350939) (w 0x2b4e2c2858115a5 0x160c4a98cfd12dd 0x311c6944e638b0a 0x12bc25c83bc9ccb)))))) (q (q (q (q (q (w 0x25bc71e85631ccf 0x398c2c283ff0b06 0x373e1758dce9cc7 0x32c433c8a430675) (w 0x8362c0820d0406 0x215e4b984eb10ad 0x19ba106c96f041a 0x8344a986810a32)) (q (w 0x8364b785830b0e 0x19be147890705bd 0x241e4b784b91c6d 0x25cc13d868508ed) (w 0x11ec3f484e312d6 0x12dc25f89451246 0x16041ff83f90b06 0xfe64a98e6312be))) (q (q (w 0x33141ffce511289 0x9541a583f91066 0x1c1223bc93512a6 0x20f43f4c31b0646) (w 0x2fdc57b85b90b6e 0xb8416f83430506 0x232c072888701fa 0x12cc4a2866f0a02)) (q (w 0x95448185771c6e 0x24d44a98e6312be 0x241c23b88e505da 0x15de4b7820d12ee) (w 0xfe4481c3431b9d 0x11dc47285771066 0x8344bb896f126a 0x264c4c2420d920e)))) (q (q (q (w 0x25ca1fcc99d1386 0xa2454e44779cae 0x1fc53a4577850e 0x248e2718972920f) (w 0x11c449a85f70d0a 0x9f42c085831c6e 0x834104820304fe 0x9f42c085831cbe)) (q (w 0x824101820d04fe 0xc7c1958a1e841b 0x836106896e928b 0x25ce1a180fd05c5) (w 0x2f724c9c39d179d 0x11da5e7c3a70216 0xd745e14bdd89c6 0x316e62d82c09ca3))) (q (q (w 0x77272bc721148e 0x36435f4e5f80fe 0x338e1a18ce28d7f 0x264e4ce8a471325) (w 0x8342c2858103bd 0x83638287b683bf 0xdba3dbc5b1143d 0x2f744a94e63853e)) (q (w 0x16042c185f708e6 0x77c104827f04fa 0x248c4a9427d8406 0x25bc13e868b0d0a) (w 0x82410181df04fe 0x16042a241df926a 0xbb472c42038b0a 0x38f40e3427d8e2e))))) (q (q (q (q (w 0x161410485830aca 0x297652e8e329247 0x161c1a1834b1c95 0x377c49a4bdd8b06) (w 0xa1417b883317ba 0xbcc465832711ca 0x2a1223bc27d08ee 0x9a41b6872b1552)) (q (w 0x248c4af81a50ade 0x25ac5ee84771162 0x16042c181df0bf2 0x9f6310827d11ca) (w 0x223223bc4bf1c6d 0x317c3c48603148e 0x16b4227856d0a5e 0x212432f45f98a02))) (q (q (w 0x41c1a58d35137a 0x2b4c0e448b18a02 0x19bc30e848b002e 0x100c1048587051e) (w 0x9f4343895319fa 0x2e4a104c5850b06 0x270c56684038c0e 0x123c3b687630e2a)) (q (w 0x150c101838302fe 0x11ec10488cb01ca 0x140445888e5126a 0x257c2d685810922) (w 0x25ac2c2858319fa 0x20cc33c89770d0a 0x9f4343895308ee 0x80e13e861f07fe)))) (q (q (q (w 0xa8c16180b91c3d 0x2c5c0d682851c7e 0x1c84312832715ca 0x1fac4d487f30e2a) (w 0x2b9205cc34b1c82 0x80c42b4209833a 0xffe13e868112a6 0x38dc25c83e514c1)) (q (w 0x16142c085830a86 0xffc101827d03be 0x26f42a98a9683bf 0x22c42808d351cc2) (w 0x2bba101c1070696 0x5fc153427d89f2 0x2614304888c87ff 0x1fb43b987a308ef))) (q (q (w 0x30922c0c501080a 0x2854446458381ca 0x161e648836e8b0b 0x35b44dd89bd1091) (w 0x2e4a337c34b020e 0x1e8c44648339516 0x20cc3f686091093 0x215e1ce85ad1726)) (q (w 0x3904465ca3d06cd 0x248e02f83be91cb 0xa8a49ac17f0a91 0x3fc09749538632) (w 0x25ae14382a092bf 0x4bbc28b0581 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3456759799952514301659015063176339587286056964),(4,77380624486822979638263982),(5,112163609419941),(6,207993875794555024665588318212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,80273342496796),(25,6789194545579405975685),(32,57128534157826009028796549),(41,13208337187768711176199),(45,963883583378350217),(65,178283314408939000453610389508),(80,4746623651983288989274405549965447),(84,68010157747887788702957702),(92,38388006967746290856157237),(94,126033542186047456325828627),(100,100067639189659),(102,7748447747163028619411),(104,20605184092936967036127233118293770244),(109,14942159953224739758086),(119,215421516141055859897210675204),(121,1261054627659587589),(134,15385156568508619440178),(143,136353871487108),(146,1117010917370028164),(162,1121523314164293729),(166,999901933895573646),(168,8191336257911895941255),(173,138546787393565),(174,628941247698974383220416757902),(175,1724945734069534770),(182,9445872508951267483824),(183,2515281261345065992355733280669724),(184,548888),(185,945892588104301574292467490895),(186,27112816739),(194,1315075283132653572),(195,1315079681783144452),(205,810742502202318980),(215,10846928735012546469894),(216,10847144907794660253702),(217,10847144912193109417990),(227,819750800968704134),(228,1035923583082487942),(234,26643054691),(239,2040043),(241,2793753),(249,27381252195),(253,307041168527758110209454997532),(257,38387896242242555199545369),(260,1396207702229049397),(262,1652879341253935148),(288,124825649438156246720233486),(295,1139548160853377249),(305,152464114477142015958780081212700852887598),(309,4169450589554852831249),(318,1585389671965007945),(333,837769598330101906),(351,1072087508416986776079123554312),(356,2109625640725028670359478737354774),(391,76774980719648480066453646),(393,1053947328648847525),(394,124258908332187),(410,108202698242201285109932073),(414,16912982196),(416,140754199847065),(424,3456788386828252150479121184780894575161032708),(429,77380661434325732129390767),(432,1842008532686258180),(434,169878707732528),(440,80273342496835),(445,887298196832829572),(446,896305396087570564),(447,950348591616016516),(448,124804368744580),(453,1459208065542299652),(454,1459212463857246212),(458,112163609419908),(468,2150187984958800258232302042628102),(470,1071983720075485385),(477,1035945575865450695),(478,963883583378350214),(479,1035941177416278150),(480,1035945575865442438),(496,1121523314164293758),(504,15053020595190753755202),(506,923326993851793540),(508,124826276812127629019258942),(509,932334193106534532),(511,1387199398966370324),(512,986377388634980484),(513,14093884491596093440051),(514,14093884498193632993367),(522,8855455092055700259016),(530,108211847831768195333365839),(533,15237582624165011775561),(535,140754468945981),(536,12654961887705280823366),(555,2271892346101135253292025345753104),(571,886468435344661454830715985993),(581,119861130453138),(602,10268360776),(616,83566977785880),(618,1121499673590669476),(654,136354408882380),(657,8634058124478226407589),(671,26374619235),(687,1121500773102272665),(699,2150190453584401461496005454520324),(704,314474552969101674194794111049),(705,15384967400829514850329),(706,111527465611576750140743753),(707,270242367599181832),(712,1639371844329504812),(713,1639378441399271468),(719,77380144857956366622785709),(724,1135039063399170220),(733,13503521126143398363182),(734,13503584176538181550126),(740,9445818463005751771311),(744,1080995317645164718),(745,1144046262788145326),(746,1144045712428351662),(750,12987016795678822875185),(764,4685981958111478079561),(775,1927607717301207090),(796,1144052860663316666),(801,1261037034399662085),(823,4686035996358532849689),(829,1148557009375518910),(839,7637848367305944383630),(840,1751936540138848260),(841,1769950938648330244),(842,279256165802983460),(843,1491011),(844,124824616366432827151122451),(845,1823994134176776196),(846,270242367599198228),(847,636377351706853698213279768712),(848,1720444882952634419),(849,124258572869796),(850,18858098736),(851,130304812990644),(852,11843318661460032880688),(853,136899466018900),(855,1121500773102297223),(856,3318029),(857,3547409),(858,1751958533056086060),(859,1769972931565568044),(861,11437229051169969717255),(862,3350805),(863,1724168240718031684000146964660228),(864,3252503),(865,25994340335139282386731012),(866,20871364656),(869,9335174030111373131952),(871,3514649),(872,3547417),(873,3186971),(875,3318043),(876,3416349),(877,3514653),(878,3547421),(880,3252517),(882,3350821),(884,3252519),(886,3350823),(889,1121499673590669445),(890,34154847844943360432480276),(892,3210116313280386670617),(893,14352044320389790793794),(894,311992929976338370547801489474),(895,5132029041279524382573637607260294),(896,14794766178158820032578),(897,1819512527466643500),(898,1842030525603495980),(899,14942340130748496445506),(902,2531609),(903,3449141),(906,3547445),(907,140754199961781),(909,3449143),(912,3547447),(913,1144034165945630846),(914,80273342496875),(920,3547457),(921,1837528577726857282),(922,22972247214609227875139588),(923,3252549),(924,3285317),(925,3318085),(927,32040297801484556246286402),(928,3285319),(929,3318087),(930,252563344724350999821138575364),(933,3023177),(934,98961750958101),(935,3514697),(937,99517144965267),(938,37480722203628425615786028),(939,176473294159880),(940,3252585),(941,1878068121400131634),(942,140204713124028),(943,1945622115810689074),(944,12433582936723997425730),(946,12581188425508195205168),(947,3121493),(949,3514709),(951,2810153),(953,3449175),(955,3137895),(961,12618036865013211799574),(963,756685010740740136),(968,3514721),(969,900800198816596040),(971,80273342496852),(972,1134987379439861884),(973,1143994578694602878),(974,1080944183911415920),(975,13245230645675735433224),(977,3449191),(978,3481959),(982,963850593599782998),(986,819735405523927094),(987,18777597050402363529304283675741339692),(991,3481969),(992,2941269),(995,1860053722890649650),(996,1035908187637710950),(997,981897982155882520),(998,1008886589873487968),(999,657604719426961424),(1000,70730683699002957085638806),(1001,16911933493),(1002,51177427936563469212387987540404125700),(1003,51177427936563469212387987541813526534),(1005,14056927951404959334448),(1006,136354073264332),(1011,1540278906014556182),(1012,1842030525804879918),(1020,1116993323170717828),(1024,13577312605488242360361),(1025,1040455772025577641),(1030,8486263457566811160592),(1034,15168282788),(1036,9150490364358582894632),(1041,3657466509564528222527698984901562120450416661),(1042,1544768760739938326),(1049,314473646385412919117069566022),(1054,15053020599039514230850),(1060,127243501266566929411924041),(1067,314473646385417427664969064521),(1072,900803498021822473),(1074,1148557009174143198),(1076,9408924968812025217169),(1078,1535760461839237140),(1079,9445872508950126428329),(1081,9445818464107209760965),(1083,1153060606586691772),(1085,15237433991081509568537),(1087,255041945254959775914255392788),(1089,12618036865012607426579),(1091,3468379745755899019284),(1092,886458763938104537795170590758),(1094,108202919607636519910301769),(1096,10330568524683177787400),(1098,1148557008368713906),(1100,37726427264749282499526175994953913115166671781892),(1105,9298244481827028148372),(1112,4685968444013389733913),(1125,210560637960240),(1130,15680241429891399680048),(1131,9408893443614701092999),(1138,38388006967746290587762736),(1144,828761848581095571),(1146,631420148985217471730276384918),(1148,8486403092793753395252),(1150,983027757818548728225922727940),(1152,8855473082259450224692),(1153,824251651682672703),(1154,824258248953766021),(1155,31434764813864688064708633),(1157,38386863152510234679238678),(1159,136349240836228),(1161,130857387352233),(1163,11843278096073809510436),(1169,1035941177416278159),(1178,129757540286501),(1186,309517049676330112222436499502),(1193,1387212592636117012),(1199,1261038133911388179),(1205,1387141674538803236),(1209,824256599484260375),(1211,1396149973305188390),(1218,12618036868861838114889),(1219,12618036870511105556559),(1220,16643498037),(1221,2892057),(1222,855785096552554646),(1223,1720444885033271358),(1224,1540282755446382614),(1225,124825428261900238379884582),(1226,1265563178176659478),(1227,3468379737509561810952),(1228,11363577188362718978073),(1229,11363577188362450542617),(1230,3383639),(1231,2810185),(1232,3383607),(1233,2547993),(1234,2287643992258225815572),(1235,3136225745947647483926),(1236,3416445),(1237,270242367599198216),(1238,130857387319462),(1239,1261055728110739476),(1240,14093884496544566927422),(1241,140754468946161),(1242,2810137),(1243,1265563178176757782),(1244,1860056471401062422),(1246,1540282755446104086),(1247,140204713124076),(1248,34155733495849772466618390),(1249,3383679),(1250,84122774044756),(1251,11363464594523139842073),(1252,1387154318519672857),(1253,1062948476562669620),(1254,10268344392),(1255,5637734424),(1256,10268442696),(1257,136354542592072),(1258,1121506818335178776),(1259,6443040792),(1260,12581251468754743345222),(1261,1535779155818987590),(1262,563017030878797872),(1263,12950091770787864870978),(1264,12617996332616565071891),(1265,188572754493520),(1266,210562987049040),(1267,1544781406935744532),(1268,101716973527080),(1269,2941271),(1270,2548021),(1271,1148519072331514006),(1272,1148519072331612310),(1273,3416405),(1274,139104396001476),(1275,55617155427792797825417240),(1276,176478126587984),(1277,14020088513050473570349),(1278,115465033918161135642271766),(1279,16912228436),(1280,101715093651496),(1281,1153061709319864508),(1282,1720444884831944759),(1283,10920981438528873611272),(1284,140204712927420),(1285,314470019275912684102266372134),(1286,571987392601653286),(1287,16912449633),(1288,11363577185613537116185),(1289,3137905),(1291,628941247698974383220416692247),(1292,140754468872380),(1293,131951059410985),(1294,226505905651792),(1295,262470492037476332793191841836),(1296,6789226075724801294471),(1297,38387195238940657773371433),(1298,7010591510957722353799),(1299,21476401200),(1300,1144046262788087982),(1301,3416373),(1302,101716168220726),(1303,1153060609002676412),(1304,1265544484197122068),(1305,6789226070776663449735),(1306,25692699239112873404039188),(1307,25692699239113973116993556),(1308,7010591510958125162646),(1309,9408893424920318804130),(1310,3137857),(1311,20737130544),(1312,140204713124024),(1313,140754199945385),(1314,101166412488840),(1315,3383655),(1316,1720444883154198590),(1317,1139543212849635536),(1318,1139532766213980314),(1319,2287643984011888607240),(1320,1531270607113969684),(1321,1144045712428294318),(1322,4686036006804967112752),(1323,115465033918152339079282710),(1324,9371635123209427206198),(1325,11364329324686472552473),(1326,3210012724991399206937),(1327,3121461),(1329,140754199961769),(1330,139646433468513),(1331,279253416688271382),(1332,1121498017678393368),(1333,1121498015665127448),(1334,1396185707164614694),(1335,571990141716283430),(1336,11400556238304780255240),(1337,1157562009606144084),(1338,3837202016899514548232),(1339,1134975281522745365),(1340,1017933926403367090),(1341,1144051209650290712),(1342,138546787393621),(1343,67102209108169743096004750),(1344,3579091736498750930966),(1345,2271904730338006202848682145497134),(1347,175930249445405),(1348,3137879),(1349,1724930340168548422),(1350,180871340670984),(1351,3449161),(1352,31435650401713008532832264),(1353,1148557009912447198),(1354,3137847),(1355,38387896201690914952200230),(1356,123315045764138898188501058),(1357,262468981064678267941168398340),(1358,2150190453584585897409895756611588),(1359,92365486989352),(1360,9298240005718211657924),(1361,76171182140342292813521032),(1362,83571273113624),(1363,9335106447525834768546),(1364,3449129),(1365,2535563669437339004807910449528836),(1366,140202632241263),(1367,855785096552300595),(1368,515044718053547153251739172996),(1369,1860016886029533206),(1370,1387141674270367780),(1371,828762948898160788),(1372,12618144956902162448454),(1373,1481731012152557588),(1374,123158725328983),(1375,109961364119639),(1376,83569393983561),(1377,124256693624996),(1378,83569393967128),(1379,139103389196484),(1380,139103389196452),(1381,26297162157928486757777430),(1382,11363577184513824161817),(1383,100062068383798),(1384,1396149973036736550),(1386,70728949673533180319285396),(1387,83571272818712),(1388,1126024165750956215),(1389,3514711),(1390,1400667318371532822),(1391,1400671166997872710),(1392,262470492037476336092465086468),(1393,5172593862300327173842513933123734),(1394,1396185707164639270),(1395,10957834394281592782856),(1396,9371909852130196578344),(1397,1139534965237235890),(1398,15167946821),(1399,1585329197751713865),(1400,1134990675491332120),(1401,11363757346091440709657),(1402,1540282755446382662),(1403,279256165802983444),(1404,1153054011731607725),(1405,113260906021007),(1406,13577871053491706593328),(1407,123153691705429),(1408,8389402708),(1409,2810165),(1410,9298019301845659697300),(1411,833265998501306502),(1412,1024097),(1413,1148555905367113890),(1414,28412966863738020437475350),(1415,28412966809694825110355993),(1416,15033409632),(1417,1441214007326769169),(1418,175925887311889),(1420,2695465),(1421,257515709381291302889053274120),(1422,34155733401264832295256072),(1423,7748821399743546596138860742688828),(1424,1585329197751713809),(1425,34155733401264832295149588),(1426,1787965337157812228),(1427,1261048030589820948),(1428,1017933926738911410),(1429,3481897),(1430,1062957276078612647),(1431,277331515939624790701357154348),(1432,21476384816),(1433,819701865049694229),(1434,846777897297813668),(1435,314470925933343368481358725158),(1436,3547433),(1437,1950092727203282982),(1438,828761849185075333),(1439,8634116660276118233255),(1440,99136086609449551411879944),(1441,99136086609449551411879961),(1442,16912982191),(1443,130305551278212),(1444,846777897297813677),(1445,72845455238512379174199438),(1446,1121496924677243028),(1447,139646433239125),(1448,1396163716931960851),(1449,1783483730447679532),(1450,9482775003198496850098),(1451,99135754459968184181399577),(1452,14610298737421724516418),(1453,3023201),(1454,1157565308677881968),(1455,1157562001888608368),(1456,13208364209916567248966),(1457,1040454673118060696),(1458,89464347903039054343880729),(1459,9482766001490088435797),(1460,109955995115573),(1461,169876224376840),(1462,828761849185280148),(1463,31433842382079911780335624),(1464,900766659550322709),(1465,131948912320597),(1466,89464679944432381115809817),(1467,1080925488924532757),(1468,98962556756020),(1469,14508622639546173006970888),(1470,1860056471401062438),(1471,3481929),(1472,7748766872050519959116362566647870),(1473,124825649627337670324174870),(1474,900799097895395409),(1475,1121500773102297238),(1476,139103388934308),(1477,109957673033800),(1478,1531332180906229780),(1479,12544803873803939233812),(1480,9445872477612233072813),(1481,14093884496544566927454),(1482,1265559329550417942),(1483,3210116313280386637844),(1484,9408965504507206680751),(1485,117653516034101),(1486,1261038134985170951),(1487,139646432944181),(1488,1157564209166270492),(1489,1265540635704983572),(1490,3449113),(1491,2629913),(1492,314470926191642825358326612016),(1493,279249566853939220),(1494,12581147889262586806310),(1495,1261048029516038149),(1496,1261048031395127301),(1497,117654254436437),(1498,1153061709319880894),(1499,136905372737720),(1500,12618144956902162473030),(1501,1396220891536605206),(1502,15503769766),(1503,1720444884831576111),(1504,900799093062967305),(1505,1153061709118447806),(1506,272378244514514778272773226518),(1507,127008760193063),(1508,896317493198864519),(1509,314470925933311840535187865622),(1510,314470321470415540720478142508),(1511,886468435123296013547863326727),(1512,12654934849062871531528),(1513,130857387352239),(1514,1040432681274720431),(1515,279807698323500495343442067494),(1516,15200626083974682902576),(1517,13208422760010325221446),(1519,1153060609606951100),(1520,1080990362929848404),(1521,16644022357),(1522,127008760733831),(1523,124255820914821),(1524,1153061708313157822),(1525,1022420481855627428),(1526,1022418282630906004),(1527,2109625640725028683870277619466262),(1528,108202919607636519171989542),(1529,1076461478293684399),(1530,828762948898250902),(1531,572017632124321840),(1532,5132071146352543551689834926194838),(1533,257517220870620737397615394824),(1534,828762946816958503),(1535,1017928977191755954),(1536,279256163923705876),(1537,8191183131675536392342),(1538,139104060145787),(1539,1080961229026295973),(1540,8855121781692070961176),(1541,846777897163571333),(1542,10201768071),(1543,55617081744409742328004743),(1544,130305551278217),(1545,99136086640987943144554504),(1546,132506319429833),(1547,15973802182),(1548,1720444885033402430),(1549,77380661380303427791585442),(1550,93701196901639459355156502),(1551,138004548583588),(1552,1153060608667058340),(1553,77380661348778229326250146),(1554,15384967400829514850324),(1555,1153061709319749822),(1556,13577880128860883583024),(1557,10921224649951651635236),(1558,14647012062339038109700),(1559,123314603042287727034376258),(1560,1261023840260128773),(1561,1069618581506773910340428619824),(1562,175929444237353),(1563,1657386792460812336),(1564,13577312602188096593959),(1565,3023129),(1566,14093884491595489370191),(1567,61147003104704681136571173945312116802),(1568,1396149973036482579),(1569,1396149973036507155),(1570,1153061709319692478),(1571,1396161518378606614),(1572,1080995314088083621),(1573,140754468438203),(1574,13577871053491706593360),(1575,13208440776058102145091),(1576,208924121587772),(1577,1148557009375576286),(1578,1153061709319749815),(1579,1148557009375445182),(1580,1139542110049312935),(1581,886458763716739087169086742566),(1582,60450460408816211336028227),(1583,38387896287281850679541840),(1584,846777347407683732),(1585,980480551227314684194674253890),(1586,210015244607582),(1587,63473212927221098099327446318045315116),(1588,1071983720075550921),(1589,21476384830),(1590,99135754491495030974652441),(1591,1720444884026613847),(1592,108312969494662),(1593,31433842382078812268691464),(1594,14094897809208564785231),(1595,1720480069539807326),(1596,968378385771675814),(1597,2576128491667288936085707345477676),(1598,1720444884026376251),(1599,77078356138430074877026466),(1600,579421832775745762476176982148),(1601,1819512527466668073),(1602,1085494518957400239),(1603,1148557009375109293),(1604,981902380337037398),(1605,25703202876),(1606,1148557008301703351),(1607,6789194545579271823493),(1608,176473294143496),(1609,1860056473280430142),(1610,1139548711078707404),(1611,1720506457818873950),(1612,633901773564589938891342446754),(1613,1153060609002537147),(1614,5192923331761462141452026243301538),(1615,12101951378659562012680),(1616,140754468946093),(1617,9408961006405741690977),(1618,2941239),(1619,122408425186410819356295234),(1620,119688342092277903713206338),(1621,1878047779361161236),(1622,1720506457818644542),(1623,1148536114828992690),(1624,1148557009912430780),(1625,1148557009912316094),(1626,2292169806060729590862042806558728),(1627,103366442524835),(1628,193520556818509),(1629,3579091732646768836616),(1630,1080983771162443888),(1631,279256165937201174),(1632,8523413684433464918150),(1633,3456759802610970293228846808983953707041439748),(1634,4685909891718528237593),(1635,3800308532600855928854),(1636,31435871618512959398289416),(1637,1860056473280561214),(1638,77380661420845722727334094),(1639,77380661434356521609445582),(1640,1720444885033402462),(1641,1153061709118578863),(1642,1144046262788169902),(1643,1396172513025081391),(1644,4605276765716465124106420426129301742576713772),(1645,175925887344657),(1646,1121527164602957950),(1647,1148554810150936802),(1648,1711436586065690677),(1649,828762947890700311),(1650,92367366037544),(1651,314470925933343368481962795070),(1652,13154680941),(1653,1153054009718317232),(1654,1540298698834763798),(1655,131404995559591),(1656,13208377720165357969481),(1657,14093884491596093440062),(1658,882806694182420628),(1659,465523892125557326400555437718122614956036),(1660,13614192579538177277990),(1661,132506319233197),(1662,1121527164602957921),(1663,1121496924476006553),(1664,12618469232568678670421),(1665,15839584420),(1666,140204444623032),(1667,15839584452),(1668,15503507527),(1669,127006882062471),(1670,139104932995256),(1671,69520245219352135872135336),(1672,136905171460193),(1673,15089819494550180372486),(1674,6789226074625289691271),(1675,272378244514564324466885181462),(1676,12654934865557425012774),(1677,14130714927699797540944),(1678,9445881505702812721327),(1679,1035925232349929606),(1680,15200585535083281694728),(1681,67102393580122876314566791),(1682,314470925933311842184455307286),(1683,136903626752024),(1684,12617964804669589348377),(1685,137454457340082),(1686,1387141674270367764),(1687,124258304163973),(1688,140204444491960),(1689,1261037034668236822),(1690,12655038445049581330454),(1691,136904700715105),(1692,1076477972109123718),(1693,77682819084261786960437417),(1694,25692699239116721896177684),(1695,9445881516150320775343),(1696,77380661294717441678770326),(1697,186922681524277),(1698,4685968444013859700798),(1699,136894969708568),(1700,9335137992517187010705),(1701,29058629680),(1702,846776247090618516),(1703,9445881521099398504670),(1704,140754603188465),(1705,9445881514501254799550),(1706,9445881516150522241214),(1707,1387155418031472669),(1708,1017921280006226052),(1709,1153061708514320574),(1710,1148557009912340655),(1711,188567922065428),(1712,9187325324955051303060),(1713,36875853429412795251048468),(1714,6789163011584847675537),(1715,12654849277920501211156),(1716,4611965271844411818006),(1717,175926021529617),(1718,1720444885033271351),(1719,15385134050509878386741),(1720,139104396001444),(1721,1017925679394881668),(1722,1139534963961790596),(1723,2109586025132282222282367259844616),(1724,108207346826211459544408102),(1725,1396185707164639254),(1726,10921224649951651635208),(1727,140754199945369),(1728,8523224525002509721750),(1729,1062973769558466741),(1730,1261048029516054545),(1731,1616862088905768998),(1732,14093884498192760496183),(1733,6789122479188067025031),(1734,1153061707440586912),(1735,15503753380),(1736,1544767661094092820),(1737,279252317310787604),(1738,11437553330685045284889),(1739,1153061709319774398),(1740,13577312605488242302993),(1741,950367285595668612),(1742,1157562001754292308),(1743,8523224525001905701000),(1744,11806740463773598007344),(1745,1387207095547764756),(1746,139104395993276),(1747,17114833137),(1748,810740302977540228),(1749,100617462030484),(1750,175930249560117),(1751,10330568541177865740313),(1752,1080990362929848399),(1753,119860593524820),(1754,815235655193903188),(1755,1144046262788145329),(1756,846779546632364201),(1757,1139547611097129129),(1758,1062973768954380456),(1759,8707881120222623891621),(1760,1139547611097104552),(1761,7261830578286269596025549368918022),(1762,127006882062505),(1763,252559716987521837668862312452),(1764,1148557009979449534),(1765,15237433991081979469849),(1766,77380587633866126736605346),(1767,855784545857093785),(1768,6789217068525815013509),(1769,262463237744553761983627837444),(1770,12027736547755672788998),(1771,115465033918153988346667030),(1772,69823804974946436332699782),(1773,108202698242201285311119367),(1774,8781690611767021191318),(1775,3136225748696426758169),(1776,6789217063577542893701),(1777,999917328870719671),(1778,1261030437329993745),(1779,1121522757898141720),(1780,139104396042404),(1781,2150158272886700134584118252052486),(1782,628946386445504106124769886382),(1783,6789194547778630656133),(1784,139103388999853),(1785,1148554810352263394),(1786,77682819084264535739506857),(1787,139105000104161),(1788,5132071146352543551684886922543254),(1789,19948899517284195091136516),(1790,9445868009745927864374),(1791,262460819745340580137078677510),(1792,14093884489945752133694),(1793,2576145827361938038853907807453232),(1794,111225344864159682557190192),(1795,3468379745757912309780),(1796,3468379745757912342553),(1797,1008926177124515936),(1798,9445872508952139899081),(1799,262470492037476332790507159556),(1800,99135754568063921825587268),(1801,1153060609002700976),(1802,828759099802173573),(1803,140754468831411),(1804,46183045341205),(1805,3556974613),(1806,824258249356419222),(1807,6247145584145743035067464222392326),(1808,129755526832261),(1809,245138425051357206955090681877),(1810,12685050031),(1811,846777347407683748),(1812,1040455773166313607),(1813,119687567288493311217205314),(1814,616564868735153834017265303702),(1815,824258249557745797),(1816,17614096571487847391846150224063021060),(1817,11437373172956055117849),(1818,1062973770565222597),(1820,130857387704359),(1821,130857387704455),(1823,11437445230550093045801),(1824,14093884498193834369086),(1825,10330559516384411435016),(1826,1950072384023330824),(1827,20771479616327491572077834781940203566),(1828,108202919607636519171989555),(1830,13245226167367962869833),(1831,99135754595085519656919108),(1832,1153061709118447799),(1833,112163609419925),(1834,846844681832268992830538719254),(1835,1072180899449401205105204060198),(1837,12617996332616565317651),(1838,8191336262859966857351),(1839,89464347903039054343864345),(1840,4685909891719534927894),(1841,1441181021038223381),(1842,846844681832268996679970267158),(1843,1121520016099434630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611072,get4 s2611072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ee28185b70cb1 0x156250ac6b50f5d 0x1a6c6414a61953a 0x11663b08458950b) (w 0x1c223b0cc2d025d 0x9bc03a806f0d26 0x2c5e1a38c7c95a7 0xf625eec19d05b5)) (q (w 0x68c5924e3780fe 0x13646174e3d96a6 0x4141b04e4b8a5e 0xc8431f4e598202) (w 0x111c50f4e698c4e 0x39b6617852e9cd7 0x39be2f482190bc1 0x3952738c4e1143d))) (q (q (w 0x3956083804f009a 0x11be29d846f0989 0x1b9a739c0cf1b55 0x10242f54e758d6e) (w 0x39e61a183689cef 0x39ee211842707a1 0x1c0a73ace750361 0x156a73ec34d068e)) (q (w 0x2f6c4d84e7f8b5a 0x152a741c5ad1d03 0x6742ad43df87be 0xb1a743c2e11d0b) (w 0x180c2ab4e89833a 0x3a362d68b931d17 0x20f2747c1a51325 0x42c5924e91888e)))) (q (q (q (w 0x2f3e0d68bce9d27 0xd9c56881cd0541 0x73639887210e2a 0x25ba74ac0390729) (w 0x41409841df83be 0x108c2f4496f80da 0x14646464e97885a 0xd841d3849a991b)) (q (w 0x1dfc27a4e999cb2 0x14644344e9b8e02 0x77411a81b290d3 0x1540ec41b383b2) (w 0x3a7e13481da9d3b 0x217a750c34b0cb5 0xfc2751c9b30c5a 0x61c0ed4ea589da))) (q (q (w 0xf2439a418783b2 0xf245704ea78052 0x126c09884270052 0x3aae01481349d53) (w 0x10344c884c91d51 0x2102754c47b091e 0x32344694ead81be 0xa9a757c8d1118a)) (q (w 0x154c32f4eb1864a 0x14142838ea49d67 0x17341af8bb49d6b 0x2364646892a9d6f) (w 0x71407a87cc9d73 0x233433e8d509d77 0x354646288d111a6 0x3af61c383991c1d))))) (q (q (q (q (w 0x3afe7468bfd19e5 0x159a5fcc1df17f1 0x31dc16e4ec1838a 0x13bc7074c778c46) (w 0x772074c0e909be 0x1f1a761c025005a 0x1782762c57f0afa 0xa9a763c4210852)) (q (w 0x1afa764c1810646 0xfc235fc17101da 0x197c32e84290c52 0x3b2e10c81dc8853) (w 0x197a766c0eb102d 0x3ac4284ecf8b6a 0x3b4e1b081f29da3 0x305a210c4210a5d))) (q (q (w 0xe641c54ed58b7e 0x1dec3bf86fb0e72 0x1cfa37dc40d09ea 0x2d4a39cc399073a) (w 0x164a12cc26104b2 0x13745ac42618822 0xc844b5459389da 0x123c20687348e7f)) (q (w 0xc641ff8c208e6b 0x16546d2868912d7 0x16544b58a189843 0xe141cf8ebc92d7) (w 0x3b5e62a88d89d7b 0x76274ec04f1d39 0x3a7424d80510096 0x3b6620785ea9d3b)))) (q (q (q (w 0x39de74d84111ced 0x39da6d4c03d1b51 0xfc273bce970992 0xb6a76ccc2f1db2) (w 0xa9a76dc17b02f2 0x156a197c181065e 0x3b760d28e3f0cae 0x159276fc4c909e9)) (q (w 0xf52770c5410b7e 0x156a771c39f00e2 0x25c0ab4ee5834a 0x3b9e3088542812f) (w 0x310206bc0d701d1 0x168c0cd40e98212 0x3ba613485ea9883 0x282107c1df041d))) (q (q (w 0x77c3e840a183be 0x2b560ef8ad48fa3 0x2a8234fc1df0d3d 0x77c37f4aa183be) (w 0xc4e0ef83128dff 0x2a9a51dc1df1475 0x77c6114aa783be 0x23d60ef88f49847)) (q (w 0x6a00ac1df0029 0x77c00f401b83be 0x235e0ef88d6803f 0x326263fc1df18fd) (w 0x77c64e4c9983be 0x32060ef8c80993b 0x148a6e6c1df1b99 0x77c716452383be)))))) (q (q (q (q (q (w 0x2cfe0ef8b3e9c5b 0x37e2571c1df15c5 0xa2c3e341df83be 0x223c77088848f8f) (w 0x1f1a6fcc1791136 0xd2438146278c4e 0x5400f87b48f8f 0x3bb627786fc9dd7)) (q (w 0x5400f801b0f91 0x20b406f88509ddf 0x3bce06f885e9de3 0x3b3440f4ef59076) (w 0x16642a24ef78e9a 0x3ac4204ef9831a 0x3bf607588589df7 0x3bfe0c685990a95))) (q (q (w 0x234c780c0eb10bd 0x2b8e1ae8ae29e07 0x18543394f05822e 0x3c1e08b835d13e2) (w 0x1e1a784c7bf0bc5 0x1782785c015003e 0x6340f7440f881e 0x334e6698c229e1b)) (q (w 0x334a69fc35f1a7d 0x83a787c62d190e 0x168c5014f1186be 0x22ec07288209e27) (w 0x14e0298dc29e2b 0x33d2027c04f0935 0x2344024cf58322 0x3c6638281f29e2f)))) (q (q (q (w 0xa8470f821306cd 0xc6c19187029e37 0x20b407288c49e3b 0x309c2e68dcc9e3f) (w 0x18b440d886590ca 0xe7c24d4f218cfa 0x5ec0bb82b49e47 0x2a9c1af8c269e4b)) (q (w 0x35026a6cf251a9a 0x3944664d4186be 0xd7c5cc4f27906a 0x22ec07588449733) (w 0x3cae13680809e53 0x3c8a796cd411845 0x5a44284f238216 0x3cc60b387f69e5f))) (q (q (w 0x2a9a799c1911c4d 0x6446c74d419a82 0x138c27686fc9e6b 0x13c44214f378992) (w 0x3cee5bc88c49e73 0x2892035c06b0265 0x9e41074a258232 0x9940c24f3d84e6)) (q (w 0x3d062d58c3e9e7f 0x227a7a1c1071d51 0x83a7a2c8b7191a 0x1cd21a9c35906a6) (w 0x91c5534f478062 0x1194706864b0c02 0x29c0334e0d8b36 0x6c0104067836e))))) (q (q (q (q (w 0x19427a4c015003e 0x2ccc4104f4b844e 0x3d36553864c9667 0x1f3a787c5191e1d) (w 0x21404680890ea6 0x147c2938e0a8f9f 0x3c9433e8f0e9e9f 0x123c7a382a49e1f)) (q (w 0x3d4e2d08e169ea3 0x3602766c0e51d99 0x168c04c4f55852e 0xa9a023c0470b42) (w 0x6c78540999e8e 0x3bae00d8eea9e17 0x37ee01883231bf5 0x200a7a3c28f1b01))) (q (q (w 0x6c27abcd810c32 0x2d440748f598476 0x3d7618b820e9eb7 0xce455383531471) (w 0x3d8679e81ec9ebf 0x83a6c5c0851b15 0x8f40d84f638c62 0x38c61c38e30847b)) (q (w 0x3d9608e81230f99 0x3d9e06a80e306c1 0x196a7b4c37315c1 0xd4c6e74f6b8b6a) (w 0x3db65538f329b9f 0x3dbe553824503c9 0x4327b8c1bf03d5 0x28a4489410d83e6)))) (q (q (q (w 0x3cbc0a34f739b8a 0x3d827bac0cf01d6 0x3d5c6c083e3052a 0x17641b34f61837a) (w 0x18fc4fd8e7d0cb6 0x14ea7bbc625064e 0x3a1a7bcc68908be 0x2efc1b34e878686)) (q (w 0x3df62da85e29ef7 0x3640768b250b25 0x2f4424b4f7f891e 0x5ec6c088849f03) (w 0x3e061ce8f809f07 0x26cc7c2c5951dcd 0x3e2604287929f0f 0x6120d7c23b035d))) (q (q (w 0x8f432f4f8b8436 0xd84086423d95a2 0x233a086c3871c62 0x224a7c6c4bd1b56) (w 0x2d360bb8867169a 0x3e3e091811d121d 0x159a7c8c4b9117d 0x28a42b24dd99bb2)) (q (w 0x3e563a483d49f27 0x3e5e42d80df106d 0x23447ccc68714c5 0x27ae4f587829f37) (w 0x17a27cec38307d1 0x88c51d4b5b96b6 0x28a27cfc2db03ca 0x36044d682e104a2))))))) (q (q (q (q (q (q (w 0x3e327abc1bd1eae 0x23127c6cef7019e 0x39cc4218f8d09ca 0x3e362068e9a9ce7) (w 0x243a7b7c2af1edd 0x45c07b80f51442 0x6d46f04a21851e 0xa3c7c78c0b154e)) (q (w 0x3e86278897f1126 0xd4c5fc8a391eb9 0x389c07c81890182 0xa3c7d08f5f1816) (w 0x13c44bf8a211126 0xd4a510cdab10b6 0x2f5a020c2d90082 0x17d429e88590b5a))) (q (q (w 0x7bc2a3858904aa 0x13c4429854b0e2e 0x25ec3458dfc8beb 0x256425c89291a4a) (w 0x17d442e896509ca 0x6740da81bd154e 0xd4021804105b6 0x4e407c86f3031e)) (q (w 0xa3c15d8dab017e 0x3e20c7c0fd1442 0x740098f25022e 0x12f4705418f831e) (w 0x10041fa83fb09ca 0x17d607b80f50042 0x156a51cc68b14c5 0x37f62d68e410eee)))) (q (q (q (w 0x212c1ce8a3910b2 0x214c27188510972 0x38c42474e2789e2 0x1e844f981011ebf) (w 0x41428285070ab6 0xe745e58b370b5a 0x12e451c892912f6 0x24444b284e512b2)) (q (w 0x389c23d885d1072 0x6ec56a85f51eda 0xb7c1a1819d02f2 0x63c7a38b8717ea) (w 0x63e510828f1ce6 0x3dc09b8f9f0f35 0x4de15780bf051e 0x2fc09b804101f1))) (q (q (w 0x1e6c0c48a3a8083 0xb6c02086f309aa 0x1e62020c0bf051e 0x260a09bc02109e2) (w 0x17d642f818989e2 0x28e62488d310981 0x214259bc4f110a5 0x12e4713c4f109c6)) (q (w 0x34c44ac4a399472 0x13944ac4e7389ca 0x28e4739885c9e8f 0x2a9c09b80f70bea) (w 0x36ac02081b5017e 0x4da020ca21031e 0x1e6c1c0837f112a 0x2fc14780410de6))))) (q (q (q (q (w 0x106510818f1b56 0x2fc007811901f1 0x4c09c80f8826f 0x36ac05f81370082) (w 0xacc5538b048083 0x7bc1f384c0826f 0x3d42fa8d310a96 0xdec2a445f58922)) (q (w 0xb7c0dd81790702 0x88c11785f5191e 0xabc1828aa7041e 0x2fd416f8179026e) (w 0x104799828f170e 0x7b2020ca21031e 0x83c13c8f6100b6 0x200c1288a290872))) (q (q (w 0xa5430c82e1135a 0x84450f413785be 0x13c47cd88c4831f 0x10442188cf09ca) (w 0x206405f82e08083 0x37840f381eb048a 0x6d40c88dab0396 0x25fc4938f33154e)) (q (w 0x34dc46345f59126 0x2e2240ccb930cb2 0xb944674a21831a 0x1060208a3985da) (w 0x2c160888115121d 0x26ba647c5c30ac9 0x78e23d848f03c6 0x28ba68ccd191a51)))) (q (q (q (w 0x143c05187dd154e 0x1a242398b4b0a2e 0x26a5a5c8931a92 0x2d4058803308d6) (w 0xce405182710372 0x145c7bc4033954e 0x3c8c06b848e8147 0x1ca44ce842b13e6)) (q (w 0xd2c1b5847b0e4e 0x287c11f8d988163 0x1acc21587bf015e 0x123c3b687630ed2) (w 0x54c194831d02aa 0x11ec229826d0162 0x243a057c4df09de 0x3d407b82af181e))) (q (q (w 0x53c05440b1828e 0x2a40b687dc8153 0x2c40448085121e 0x5a44498aa704e6) (w 0x1f72054c97f0d12 0x1934328862f0b36 0x25fc34480a30152 0x5a44bf8b4b02d2)) (q (w 0x140469a89908153 0xc647cb8c008163 0x9c40f240b5906e 0x53e0c888130f9e) (w 0x1b3c0a9cadb1d51 0x55638c871f13e6 0x362c0a38089121d 0x10ac1cc8d20847f)))))) (q (q (q (q (q (w 0x674692896284e3 0x2a9c409814f0066 0xce4e981691126 0x2bc1c180470a91) (w 0x2c1404480330156 0x216c0b489d3047e 0x25e45f682b90ea6 0x64415a86151bee)) (q (w 0x11e2d68bda8067 0x25e43d287f11d05 0xe74054877515b6 0x258c4e98b050f06) (w 0x3dc48780851ee2 0x25fc0c8847b0066 0x1f72019c34b0ea6 0x353428a850d1ea6))) (q (q (w 0x2a633e8191056a 0x235c0f28f6f1a39 0x192455385a1036e 0x19f431681911412) (w 0x2a407b890f010a 0x23a434b80331302 0xce3a9897f1126 0x2d416182830561)) (q (w 0x2a41a5850a8153 0x13bc26f87010f0a 0x1be40aa8e09084e 0xcc7cb883710b6) (w 0x64447486970a56 0x2a632385448067 0x216a055c5a3041d 0x53e4ab80af89ca)))) (q (q (q (w 0x1a3c1dd40338066 0x6dc05380671ede 0x9140b14067954e 0x83c0db80a703ca) (w 0x193c32685a30a62 0x19c6dc82b10c2a 0x3dc48780851ee2 0x224c25d8169047e)) (q (w 0x83a033c1910ea6 0x13944ab40a79712 0x216c24880fd00ce 0x25fc0198107106e) (w 0xce02088e917c6 0x2a9c6dc8beb014d 0x19e0f581ef0486 0x3002053c1910122))) (q (q (w 0x173466f40f78696 0x151420b85a8836f 0x13c442242af8a8e 0xeee5a3854486d7) (w 0x389a285c4f11095 0x3d1a347c033097a 0xcc347885d097a 0x1ace39887c48d1f)) (q (w 0x1c0632d85ab0ac9 0x253a3c2c3a706c1 0x2a23e7c85309ca 0x19a054c2b917da) (w 0xe52033c191148a 0xe046ba49d39592 0x1d4c0338089010a 0x19a582c68f0322))))) (q (q (q (q (w 0x1a3e3478b050122 0x26c2582c0891f11 0x1de25a5c7831512 0x37c0f14bdb9c8a) (w 0x1a7c6088544981f 0x6442a08f350c42 0x105c5db85a89823 0xae42a38545045e)) (q (w 0x2d1a5f6c19117da 0x2d1e2a385450086 0xd2c3d287ef1c81 0x20bc41a85ad111a) (w 0x347641088391076 0x23aa690cb3712c9 0x1a40984d4d86d6 0x15640ce8d7583d6))) (q (q (w 0x1de43ba86d10f4a 0xe746a681071a52 0x64423d8d1d1a42 0x9540f34d1d819e) (w 0x55416388e5033a 0x24a4495834b020e 0x247c49288d9104e 0x2fac5db83191a3a)) (q (w 0x2fb40678b470a7a 0x30440c886971a62 0x124452184c10d0e 0x2fb634780330082) (w 0xb22608c6a5135d 0x196a68ec3a7035a 0x34864e182c30c0e 0x263a6c5c6791485)))) (q (q (q (w 0x39540994db9869a 0x111c1d18a809bc3 0xf9c34f4e0989fe 0x39162c58e469c4f) (w 0x29f2723caff12b1 0x12e47238e7389c6 0x20b2741c03317da 0x3da7a3c81709ca)) (q (w 0x23c415880cf0632 0x256c3e681070526 0x217a07bc19111be 0x139442281070162) (w 0x12e47a380f71ea7 0x19c6c580870116 0xcc0208bed1d06 0x138c46240338d1e))) (q (q (w 0x234440f84bd0d1f 0x210a5f6c033119e 0xcc02088bb181e 0x38c43908c429087) (w 0x11ec3c18d1d0ef2 0x174c2b14e83820e 0x3d866ec83bd0372 0x38c47b381551eb5)) (q (w 0x2a841f98f610092 0x3a0c4638bb70a82 0xe145ac83f10dd2 0x141c28288430706) (w 0x72c248834b0cde 0x41c45f88d10d2e 0x234c02088bb17da 0x130401988cf1a62)))))))) (q (q (q (q (q (q (q (w 0x210e2488bed0256 0x233a5f6c6b306d9 0x1a3c01988430972 0x1882347c03311a2) (w 0x233c34788438d0e 0x1d1c7084e838066 0x34344664f6d8856 0x135c7a08d109edf)) (q (w 0x1efc1e888f909c2 0x113c467877516fe 0x1ff27a0c8bf1eda 0xc3c701816704da) (w 0x174c21e843f0696 0x2ef468881b90b56 0x26441cb88f901fa 0x175c45f88bb1772))) (q (q (w 0x234c28088cf1ede 0x231c480888c8ffb 0x341c2d58c4c9203 0x206430189011a22) (w 0x1e943df87f10706 0x1ff43ba8adb1e82 0x18ec34b88d30a02 0x233c7b7844f0bae)) (q (w 0x207c52084bf117e 0x23143478041119e 0x2c23fec0331d06 0x240645d8819820e) (w 0x23143fe8a4111a6 0xcc467868f1d06 0x3af45cb40338082 0x33c703468f83c6)))) (q (q (q (w 0xa0c1b48319056e 0x1de439087310586 0x4ca3fec1071322 0xbcc5f14c4d8d4a) (w 0x554621868e9d07 0x1a3e2648837020e 0xd2c4c0862d1b91 0x9741b64dc98686)) (q (w 0x1cbc38289791e83 0x1b3c18e83291b4a 0x300405a842707e2 0x216c37c84ef025e) (w 0x3e5c41b81070992 0x20dc3fe897f12ae 0x25fc4ab8dc90322 0x1ff629584c2816b))) (q (q (w 0xbcc4748e83016a 0x280402086970922 0x2f4205ac1cb0066 0x35da5e8cf23073e) (w 0x2f447b383f10732 0xe545504bd188f6 0xcc5008ef69aef 0x207a6e4c0b50396)) (q (w 0x3af2741ca0103c6 0x3a6c0aa86f91886 0x41c2838e83070a 0x1324500881f1e72) (w 0x2a4c1288dcc9d07 0x234c3168f6d9966 0x1a1c43384f91d06 0x233c4628f3911a2))))) (q (q (q (q (w 0x14646ae8c229d07 0x242c46989cb0b46 0x41c4338dc91d06 0x207c79c88d10d0e) (w 0x1a5c01988bb1402 0x233c46281cb0082 0x233c4628f91016a 0x365c4694033816a)) (q (w 0x1a1c01983430696 0x10445d8f3911a2 0xce05a88cf118a 0x23e2020cb7f07ad) (w 0x34a40ce8397177a 0x1d8c390899d058e 0xca500c1070eda 0x2e02019c0b516f2))) (q (q (w 0x1dd456d87a50fe2 0xe8c28385b7092e 0x2240428380816b 0x6443a980671ae2) (w 0x165c1c7854a9703 0x3a0e148820e9b93 0x259a5c0c2f11701 0x2cfc6474f6f9a62)) (q (w 0x3dc63088631041e 0x1c843d28e490585 0x39263c187790eea 0x32cc54983430b56) (w 0x345470a890e9ef3 0x373c6c08279052e 0x34560de8893022e 0x27cc56d8f231efd)))) (q (q (q (w 0x242c38c871f0a0e 0x3856142834b0586 0xe646b68a8915e9 0x11ec70a4a898a0e) (w 0x3dee1a68f7a9c2b 0x126c4c88ec71e6d 0x1c2c388899d0f7e 0x3b1c37e4f898546)) (q (w 0x26743df849b1322 0x3b1e23d87d90fc2 0x3b1c67086071f11 0x13b4072832708f6) (w 0x3df2763c03309ba 0xe9424b4f7d84ba 0x3df43ea8c7b143e 0x38ca1d2c2a3050e))) (q (q (w 0x27b61a5899b13da 0x3e264be883511ce 0x345a7cdc1bd026d 0xfc268bc5070746) (w 0x39146704f9f9cb2 0xd341a385071352 0x1e0c5a588570ee2 0x1c544cc4fa18c4a)) (q (w 0x84412e87f3143e 0xd4c4728e41016a 0x13b4193847b0686 0x5547194fa389ba) (w 0x33a27d2c34b020e 0x26a42c18ce10706 0x1c541ff8ce9864e 0x39419387790ee2)))))) (q (q (q (q (q (w 0x3ea65f1897e9f4f 0x3eae0c68ac303d1 0x7527d6c9bd0545 0x1d6c56d8b590f06) (w 0x1c7c1c285070a0a 0xb0c70a890b0e32 0xd2c312828508f6 0x38562838e3083ab)) (q (w 0x126c4c883990df9 0x13b426e870b133a 0x3c6a7d7c47b0546 0x38c278dc7310e2a) (w 0x3c6c3b68f7f09ba 0x75408581091512 0xa14193847b0696 0x1c3e38787bc83ab))) (q (q (w 0xa8c0ba8bcf1a25 0x13b43d28adb0e0e 0x14145158eb50eb6 0x1c6438e871f0a0e) (w 0x18941a582c31216 0x2a26142832708f6 0x2674367876b1d51 0x266c5e7c70b0e26)) (q (w 0x3dfe0de8dd89d6b 0x14147d04fb18a82 0x3ec47d9c82f10ae 0x5c441a89d70246) (w 0x3ed607e86250922 0x8c1b082891ac5 0x48c6e283f10f92 0xe641cf8739023a)))) (q (q (q (w 0x3e9c3c1849b072e 0x11ec07e8625064e 0x1ce626e84ed01ca 0x6741f887851789) (w 0x182c14482db1a2e 0x3e8c5e782a30506 0x4c011891f0b5a 0x47409187931f62)) (q (w 0xc9c2488739124a 0x394176847b01fa 0x1ce601984dd09da 0x1e161ba8fa70935) (w 0x11ec25e8fb50e72 0x189407e852b0066 0x1a5c544836a8e73 0x1ce607e80330e72))) (q (q (w 0x1e0c2a285411edd 0x18f41538fa702fe 0x11ec7638bcf0b12 0xcc07283270a56) (w 0x3f417684bd1076 0x29ea31ec92b122a 0xa147d78ec781ca 0x25f4495863d11da)) (q (w 0xc9c2958739122a 0x338231ec0fd0066 0xe0c2c4848f0ece 0x4c239cc5470a8a) (w 0xc40138c250d92 0x3a645708d668ecf 0x16b468b83f10ece 0x5fc39c854111c2))))) (q (q (q (q (w 0xa8c153860b0512 0x3c545e784ed09ba 0x13c442f4d179042 0x18f625c863c9acf) (w 0x20d440d8f9b1f65 0x3dbe31282ed0922 0xa247d7c7671c1d 0xa8c1538399073e)) (q (w 0x2f3c27684dd0936 0x11ec7b780e51f4e 0x3dbe3128033064e 0x11ec7b7878502e1) (w 0x3e8a3c2c6250066 0xa0c16f82dd02f2 0x2f3c7b982a3123e 0x24944eb80e51806))) (q (q (w 0xcc193878511de 0x1c1c7bb478585da 0x1cc44d484ed0fde 0x156c3d487a10f4a) (w 0x141c28286bf00a2 0x20bc2d6839d10ae 0x394793881b1f36 0xaec019829d0922)) (q (w 0x1fb2477c62505da 0x13c440b48499092 0x186473c82dc9edf 0x11ec67487390e52) (w 0x38b2674c3270c4a 0x5dc0c68e7986a6 0x3dbc01982ed19d2 0x1e8462748ef91de)))) (q (q (q (w 0x24247cd858311fe 0x23bc0b8887106e6 0xbb401983270922 0x12f46b387850a16) (w 0x14ac25c85390a62 0x1ce23c2c68b0d02 0xa9c470817f0a82 0xc9c23d8bcf1f42)) (q (w 0x23be26e86250d2e 0x2c942c180751f29 0x215c28385931c62 0x13743128327073a) (w 0x10ac3b58f5e91ff 0x5fc153870b0e26 0x23fc47085410e72 0x13744778101020a))) (q (q (w 0x11ec0ea88211e2a 0xcc193829d0396 0x345a0eac6250d2e 0xc9c14e847b1512) (w 0x1d7a39cc6250d2e 0x42c78d8d1303e6 0x3c54142834b0172 0xc9c14e847b01b2)) (q (w 0x2c7a05cc6250d2e 0x28ac3f287f30e52 0x42c08482a31e36 0x189419382850696) (w 0x1ce405c84f1108a 0x72c25e8f8903aa 0x2e634b8033064e 0x75607281071d69))))))) (q (q (q (q (q (q (w 0x18f43c280b91acd 0x2e67d4868b0d02 0x2e0c0ce86c71ae9 0x25942d6839d1a4a) (w 0x48c3cc8fb10326 0x24a441c80e5023a 0x124417684b9097a 0x21720f9c0fd1306)) (q (w 0xb0c38c8a2b1aae 0x7cc47582850696 0x7ce4c1803301fa 0x22341a186031695) (w 0x1dd40ce87a505c2 0x16b423d87831a4a 0x1d422588988c7b 0x1d8c1ea83d1111a))) (q (q (w 0x160c24787490f42 0x11ec28385051c62 0x1ce61ce85ad01ca 0x215c24b86071b21) (w 0xe74072847b0e72 0x1e161a68dfe8e73 0x291c4e1855b1362 0x1414718848f0ec6)) (q (w 0x72c23d88570a0e 0x125a44cc39d0b5a 0x27cc56d848f1c2a 0x18a444687a10f4e) (w 0xc8c18d88990c06 0x18f408081050e72 0x259449485ad073a 0xaec1768f9b0972)))) (q (q (q (w 0x244444b847b0922 0x7cc25e883901ca 0x23aa0f9c0331306 0x20e407281f31f4a) (w 0x24444c1897b097a 0x3ea4340868b0172 0x3ac42d40b98066 0x1ce60ce8bac83e7)) (q (w 0x360417086671359 0x1c340974899837a 0x23fe2138f3691df 0x123a58fc99f07a1) (w 0x14f41c182df0e72 0x1ce62a2854b0c32 0x2d2e27180b915fd 0xb125d6cbcf0545))) (q (q (w 0x1a47c04ce9833a 0x3bfc0c6838303de 0x29f44ac4d1784f2 0x2e65a580b91a4b) (w 0x287a5a5c5b3143d 0x258a6bac4ed09ba 0x28542c84d919b8a 0x51c25f8f16942b)) (q (w 0x261430184309d6b 0x1404218c857073a 0x1fc475f4eff8b5a 0x3c563ba8adb0f4a) (w 0xe5278bc5191e0d 0x9b42c34f1b88d2 0xf0c2624f3780f6 0xd641714f818256))))) (q (q (q (q (w 0x3e560de8f731f13 0x1f727d0c3191335 0x45c4744fa38a1a 0x3e9e64883689f4b) (w 0x3ea27bfc1231efd 0x2a227d9c0b914c6 0x12e446c4a89820e 0x3ede25e8f6e9f6b)) (q (w 0x23fc4c84fb99f52 0x23fe385899d1a52 0x3eee08981190f25 0x3ee47dec4bd1071) (w 0x7541b54fb99f52 0xdae01983270d2e 0x23fe083847b11fd 0xdae7dc8fb306d5))) (q (q (w 0x381c3c0840d1dbd 0x38cc1a4870503c6 0xc94191831b02aa 0x298c475810703aa) (w 0x3ee4072836b1222 0x3ea405c80330a56 0x3b7e1ae855e86d7 0x20827dcc3411059)) (q (w 0x138c7dc4fbf8682 0x13027e0cfa90172 0x23fc4cd4fc38682 0x3f0427188df1512) (w 0x1a5c1b58033064e 0xd0441c48ff9f66 0x2a2647f8fa90172 0xc8c18d83491ce1)))) (q (q (q (w 0x7544d3842709f6 0x23ac0838b971c0e 0x244454480e514c6 0xcc1b588ff12b2) (w 0x23b205ccfa90172 0x1ba471541d59a0a 0x5dc0bc81e686d7 0x200c1f181ec91ff)) (q (w 0x3ed446f43e3837a 0xe9c1d18e0e9513 0x3ed655d8c129f67 0x180c0ce89031361) (w 0x291c4e1888d0ab6 0x792446c5ad073a 0x2346e7818d04ee 0x168c1168c049207))) (q (q (w 0x5841a183530cb6 0xee01d80fb0182 0x2dc12a8afd1659 0x156c3d287ef0076) (w 0x2346b28903033a 0x123c6cc83831026 0x16b444687630f72 0x300c7b98963073a)) (q (w 0x224c23d85350a62 0x1a244bc867d1302 0xa740f98169022e 0xe7478a84968077) (w 0x3047ab89628183 0x53a07dc9791302 0xee49388370076 0x2dfc1a8802707a9)))))) (q (q (q (q (q (w 0x1da4191831b0e42 0x28dc2478d3d0eda 0x18a442b422d850a 0x4241168e310a0a) (w 0x16b405a8e490216 0x14d61a5847b073a 0xfc40748f2306c1 0xe1c1c289a1133a)) (q (w 0xc946ab8d3d0e16 0x11ec283850510b6 0x7cc1a58285121a 0x1b9c11e4903924e) (w 0x1c2c34989a11386 0xa1451b82a5070e 0x4411f4afd8696 0x151c5648b47072a))) (q (q (w 0x42c0848afd02fe 0x258c2a089031216 0x72c23d81f30a6a 0xd2c3448979121a) (w 0x249c01980b902d2 0x240e6ab885a847f 0x3f416187191456 0xcc142834b047e)) (q (w 0x2e401d88e9029e 0x53a01dc8370066 0x2e401d89810cfa 0x28ac4f98f508077) (w 0x2cb625d814e847f 0x1b7a602c26d06d9 0x61426b81490da6 0x42405e83230636)))) (q (q (q (w 0x8fc15182a50006 0x11ec27282851456 0x20dc596803a8007 0x2f635483668077) (w 0x1fcc6e387311e81 0x1b4e1a58a05152e 0x2a5e38c87eb0479 0x371c3f787bf1871)) (q (w 0x1b9c1a58ae5047a 0x3cac2f54b2d8d26 0x1c745bf87bf07b2 0xfc42088409165a) (w 0x1ab46898285021a 0x2cb21ecc0ed0d22 0xf64222839915be 0x42408581cb08f6))) (q (q (w 0xcc076834b1216 0x1b4c3738629152e 0xa140e580ed0d26 0x242c084810b0066) (w 0xf6623d834b19ce 0x3a479184df1c61 0x1c2c4d0899d0856 0x3ac1928d571a7a)) (q (w 0x26044bc834b10b6 0x11ec4ab867d0d12 0x28b4142890d0172 0x249c01988370076) (w 0x1b4e4f189908077 0xa8c15283230309 0x2a5e26b8ebc830b 0x1bea01dc0af0075))))) (q (q (q (q (w 0xa94247849b0062 0x28ac4f98adb1aae 0x11ec16187190e3e 0x262469e46fb850a) (w 0xec1e189d695bf 0x1384214403b815e 0x1c8456d87f31772 0x20944c844298e3e)) (q (w 0x11544fc8c04904b 0x197c2a9823c980b 0x2b944ce89c31772 0x8f63ca87890e42) (w 0xc8c38284d71cd9 0x1dc402781309b9f 0x3642027c1050d92 0x364624d8783072e))) (q (q (w 0xa9c14484ef1f5d 0x39448683251aae 0x3d467c6848e9e57 0x24345e78f2b10b5) (w 0x141c019803b01ca 0x255c33e89810a0a 0x38c456f4f2b8172 0xcc072890d08f6)) (q (w 0x3f0634d8e7c9f5f 0x2b327e2c0e515bd 0x37ee07282a31bf6 0x1c4c3b58eab0e69) (w 0x8fc3648fc51bf6 0x24340e5847b1f5e 0x1414283803301ca 0x2e44ab867d1302)))) (q (q (q (w 0x3aae01d8f2b0202 0xf5422580751f3d 0x123c3b48b7f07a2 0x3e7e080847b1c62) (w 0x1cd47c680311d61 0x1e8438a89f3091e 0x258c2d685550f52 0xa0c3058f9f1f2a)) (q (w 0x40424a88e91d56 0x11ec79580fd020e 0xec072890d0c76 0x141c34489790066) (w 0x255c33e89810a0a 0x3cfc34e4eab8172 0xfc419286e5054e 0x27cc247840d1f1a))) (q (q (w 0x4082804f179e 0x25e428385051d56 0x255c33e86891302 0x243431d81cb08f6) (w 0xcc01d80b901ca 0xec09584910ffa 0x3aae07288868ffb 0x258c67987851d19)) (q (w 0x270c24b83971b8a 0xc6c3b1899d148e 0x37ec151848f0646 0xcc07281cb08f6) (w 0x19f44c0868912f2 0x24343fe80b912ae 0x41c47481050202 0x190c57047858076))))))))) (q (q (q (q (q (q (q (q (w 0xe8c4b14ae1881a 0x10346e28ea715c2 0x125c24783971d7a 0x1c4c4ce86cf0ed6) (w 0x394486847b0e16 0x1cd40148ae09bf7 0x1fac36889f3091e 0x20cc5c983a30fe6)) (q (w 0x181c7ca896310ae 0x23a46fd87850506 0x3f40838101020a 0xcc072847b1d56) (w 0x19f44c0868912f2 0xec3fe80b912ae 0x244c4744785921a 0x2e4c50285ab12c6))) (q (q (w 0x4d2570c62918de 0x125c08081051d4e 0x27cc3b9848f1d52 0x1fcc3f587ed0da2) (w 0x25e43c283ed15c2 0x255c33e86891302 0x39448680b908f6 0xee3fe80330076)) (q (w 0x396424b8c2f13c5 0x41408080291d4e 0xee057803a87db 0x1e160d683a71595) (w 0x16cc7008a951659 0x72c26b883d185e 0x1ff61b0834b0066 0xca3e3c3450f8d)))) (q (q (q (w 0xd2c37d4e0183e6 0x109c77646fb8a0a 0x1c2c4ce849b0992 0x11ec753c85b1aae) (w 0x1bec7d28285121a 0x3aa6486863b1f4a 0x25e47b9863d12c5 0x300c24783831f0e)) (q (w 0x26046c8877113e6 0x3732758c4f908f6 0x18b45718c2703fa 0x224c25d89271d62) (w 0x5a451688e909f2 0x2b8e05c88370076 0x2b8c14286fb1d4d 0xcc23d8e011d52))) (q (q (w 0x2e441b890d0c76 0x11a464a4ae392ae 0x30fa051c0a31bee 0x1d1c3dc83d1070a) (w 0x258a64ac88d0b5a 0x28c4bc8c951ee6 0x243431d853b0882 0x141c2828c031302)) (q (w 0x12ec49384f91302 0x23a45168f1702d2 0x328264ac49501fa 0x141c4c08f2d0c5a) (w 0x2b7c4eb84c91c62 0x42c08481691c02 0x2b8c07e8c95050a 0x2434019847b09f2))))) (q (q (q (q (w 0x2e441b803b1126 0x18446b84adf92ae 0x20da64acdf715c7 0x3e1c07d4ea79f4a) (w 0x27cc0f9848f0706 0x12ec49389910ee2 0x23a44ab847b191a 0x3a9e41b8ea7145a)) (q (w 0x258c68b81df0c91 0x249c07d85951a2a 0x224c23d8c8d0976 0x23a45168ea701fa) (w 0x240a07dc957106e 0x240e4c887790e2a 0x240a516c28501fa 0x18c479e4903850a))) (q (q (w 0x16540518df70c02 0xe0c69e40a39126 0x5fc19285471a2b 0x258c57e885b0a82) (w 0x28c4bc8e010a6a 0xa1448681cb08f6 0x275c0b481090216 0x3ec41b89571206)) (q (w 0x2e401d803315be 0x19241178f2c9207 0x260431685191412 0x3ec51681691206) (w 0xec449803315be 0x2bc4ab80b9106e 0x59457d82e281f7 0x193419d82950612)))) (q (q (q (w 0x1f12184c3530c5e 0x36441c549039a96 0x30944ce87670e6e 0x1b2436382a716b2) (w 0x11ec0978bcf09de 0x216c19280e5121a 0x117c23485228ecf 0x32544378f870c5e)) (q (w 0x3284184486f9bee 0x116c23187dd0c5e 0xc26449846f0a76 0x28ac4f980991849) (w 0x116e1b787290133 0xc240b5881304da 0x21bc4bc8f9f124e 0x243414e847b0922))) (q (q (w 0xc94072812b0076 0x40407e84f910b6 0x14143b38495020a 0x2e464689810a0e) (w 0xcc07d88e912ae 0xe3c77386488613 0x9c15344638b42 0xd341328dfb0faa)) (q (w 0xda41b7813515c2 0x26439486c90fd6 0x124443789791f02 0xc94486829d08f6) (w 0x221c08281011302 0x39442d8957191a 0x23a401d80b90612 0xee05780fb0066)))))) (q (q (q (q (q (w 0x381a184c4271f19 0x1c346d7446f81ca 0x216c516c2851aae 0x1c14191899a95bf) (w 0x20f41a283491456 0x4bc27f89a70d92 0x3ec56f803a9a2f 0x9dc786403b8066)) (q (w 0x1ee46cc880b011a 0x24744a7888d0b5a 0x45c25f8f9b1cf2 0xbb44ad88810922) (w 0x22361e184c081f7 0x1b246a5cf8d1955 0x168c39c4d91825e 0x3e6c73c894f031a))) (q (q (w 0x11ec24880fd092a 0xa7478f82ed1102 0x19e4342895501f6 0xcc05c803b0d0e) (w 0x23ec23d8d908e73 0xa7478f85050a0e 0x25544ad80fb105a 0xec34386790d0a)) (q (w 0x1ce401980b90c76 0x9942778c7a9b23 0x1a746d7c347069a 0x1ce46c883251802) (w 0xa7407d8f1f105a 0x1a144aa88fb0066 0x2e4343867912b6 0x3b4401947398076)))) (q (q (q (w 0x364601d80b90d0e 0x3644700cd9310a1 0x237c1a58033050a 0x1a1c33c895b0e72) (w 0x1bea39cc03b0172 0x4647d84d91820e 0xd0c0ce8a0a9d4f 0x186429e82dd05be)) (q (w 0x253c0c685ad1712 0x3aac07e8f9b1cf2 0x124417680fb105a 0x1a144aa88810066) (w 0x2e4343867912b6 0x247207dc7390076 0x23ec1ec8f750122 0xcc237882d05ee))) (q (q (w 0x242c07e8e010076 0x3ec46f82850696 0xcc4aa895b0e72 0xec34286790d0e) (w 0x14045b340fb8172 0xf6607d80b90076 0x2e401d868510b1 0x2d9e1768f9a8e73)) (q (w 0x1ce607d84e50e71 0x38067c18b6710a5 0xbb424881171e2a 0x19e439c8845102e) (w 0x3ec27280b90076 0x3802754c3d91322 0x2e417686790922 0x3044254e018076))))) (q (q (q (q (w 0x13941ec847b1c02 0xec25f82ed01f6 0x211407d84e5102e 0xec34284e516e6) (w 0x3aa407e80fb0172 0xec05c8679169e 0x1c846bd40c181f6 0x3041ec89910ef2)) (q (w 0x10a45964e018066 0x344c23d844f1dfe 0x380408581710212 0x3041a580fb07b2) (w 0x3ad401980ed0396 0xec17b80fd019e 0xf6439c8c051e62 0x380407d84e50696))) (q (q (w 0x1c841a84b2d8182 0x1db4191831b004e 0xa142478d3d1f6a 0x1ce407d8eff15fa) (w 0x42c59683d90212 0xcc0b880c11c02 0x1ff21a8c47b0396 0x3bfc1a887fd870e)) (q (w 0x5c41ec80fb08f6 0x30470081090216 0x8fc3f540c18e72 0xd2c142847b19e6) (w 0x12fc060884a86a3 0x30607d84e50076 0x3060608ac501f5 0x5fc390820903d5)))) (q (q (q (w 0x8262478a370eda 0x8fc68887eb1959 0x384441e4b2d82e2 0x1da40138b7f06c2) (w 0x11ec2478a371f6a 0x113c36981090216 0x19e40608b4e8da7 0x30607d803b0172)) (q (w 0x27cc2158d431ebd 0x113c297878b0f12 0x33ca656c47b09ae 0x1bb41d48e8d035e) (w 0x14bc65c8c2f088e 0x291c4e1878b1772 0x6be3b189f3133a 0xc6c350834d1b9d))) (q (q (w 0x26411f89c30f2a 0x4d436486c70da2 0x6bc24787350052 0x11ec26b846f0396) (w 0x4040828739195a 0xf6406080e5110e 0x350a060c03301f6 0x11ec060837513b6)) (q (w 0x19e442f83d90066 0x3ec272803b0172 0x3ee25e88208183 0xd0440b43d991be) (w 0x1ce607280eb0ddb 0x1ce24edc4bd10a1 0x32b601d80330182 0x3a6a700c4bd129d))))))) (q (q (q (q (q (q (w 0x1d1c1e88e9b8896 0x10c62d684309d53 0xea758cdbb1089 0x223275ac0c10682) (w 0x38c41164ed18922 0x42424a8ee782e2 0x141c28286fb0216 0x2e431d803308f6)) (q (w 0x2b92776c171195a 0x1fc43ad86610aa2 0x1dc456d86290e42 0x2d457a8ee70ef2) (w 0x3bb41ec4551873a 0x1986060803b14c6 0x27cc24783831841 0x5ac6a4475b9456))) (q (q (w 0x38c41ea807b0ffe 0x13c0978101092a 0x237c3ad86c90e92 0x11ec531869711ce) (w 0x32b406080b90076 0x1984282850709f2 0x357c3c14c218066 0x182c0c24d4988f6)) (q (w 0x1a6c37186eb1b86 0x291c5bf83d500ea 0x1db43b187690e2a 0x2422371ce31091e) (w 0x30826afc6971b76 0x18ec01986611b22 0x2e401d8d5f195a 0x38c42688d3c8cc3)))) (q (q (q (w 0xe1c7694c21850a 0x13446e1cd3d1ac6 0x1a443bd44d18c52 0xa9424784f50062) (w 0x1dc438a89f31aae 0xfac1cc8af50ef2 0x18ec23d84d11842 0x4240858cad0172)) (q (w 0xcc1a58285104a 0x209408581090aa2 0x298c1ec82850696 0x32b4060803308f6) (w 0x3ad405c803b1abe 0x13bc67b43d98cc2 0x4d403a84970732 0x11ec3ad87710d92))) (q (q (w 0x239c46f884509be 0xf642378d5f14c6 0xec05c80330cc2 0x275c1ecccad0182) (w 0x255425c892487d7 0x13d654484d19b76 0x13d42a8cd9108dd 0x18ec01983d907d6)) (q (w 0x2e401d8d5f195a 0x3042488fc287b3 0xf0c1ec852b0076 0x236425f882087d7) (w 0xec2728eb089eb 0x239a330c3d90172 0x30401d866114c6 0x1dee5968de68cc3))))) (q (q (q (q (w 0x1404237828508f6 0x2c4084810b0696 0x2b947598af49843 0xc38c87710fd6) (w 0xec6af8cad0396 0xd2c1f585010172 0xcc1ec80b10216 0xfac3308c210cc2)) (q (w 0x32b401d803307b2 0xfae531882087b3 0xfac53184bd11bd 0x304531803a8cc3) (w 0x33de24a812e9843 0x13c67b8f9f0935 0x1d8c4f986d1133a 0x33de34b847b0eda))) (q (q (w 0x5fc72c8bcf054d 0x3e342a383f1064a 0x123c1c18385070e 0x1a5c470854119ee) (w 0x141c31d847b1842 0x32b41ec86610a0a 0xcc05c803b0182 0x350c3e08c4e99ef)) (q (w 0x352408081050dc6 0x14143308cf7073a 0xcc0e5847b0a0e 0xf6465680c10076) (w 0x18bc19d864c8cc3 0xedc514801b040e 0x7845de85651bb2 0x341c2a385a30b42)))) (q (q (q (w 0x11ec248848f0706 0x58a371c5410c42 0x10fc1a187ff02d6 0x3d8432f8d990a2e) (w 0x2ef42b181bf0b56 0x264424b80fd072e 0x1da44ce89c30f7e 0x23842a086e30ec6)) (q (w 0x19842188c2111be 0xcc14e847b0922 0x194c060803b0172 0xf0c1ec85d7195a) (w 0xec1a08ac0837f 0x4ba0dfc1bf0182 0x4141d38b830d8e 0x37fc1918d3c8cc3))) (q (q (w 0x2e4c1a3834d0c0e 0x291c4e18e8d19e6 0x2a223e0c48f0ec6 0x30860df803b1842) (w 0x30401d8a6309e9 0x267468044f5837e 0x4d40f086c7177a 0x15041c183ed0a8e)) (q (w 0x23840d78621091e 0xec0e58a630d2e 0x41426b81bf0182 0xf6427a84e1110e) (w 0x308423d8cad0a02 0x8fc4e18402835f 0xfb409a86c90d8e 0x13840d787c106e6)))))) (q (q (q (q (q (w 0x221c26b8101020a 0x6fc610850109ea 0x32b401981cb08f6 0x3df46e341af87b2) (w 0x1c843df802315ca 0x1db43b48589072a 0x1b8c2a385451592 0xd040bf882f0a82)) (q (w 0x2094085810915fa 0x72c23d8eed0862 0x30405c803b053a 0xa142eb8cad0ca6) (w 0xcc1a582bb0d2e 0x15441e181af07b2 0x32b405c863b0066 0x6fe0d782bb0d2e))) (q (q (w 0x1b4c08581090ff9 0x6fc2808eff0162 0xcc1ec8cad08f6 0x6fe0d782bb0d2e) (w 0x18ec37d810713ad 0x1a5c0198cad0172 0x100e0df81af0576 0xcc201846f13ad)) (q (w 0x1dea201c1bf035e 0x11bc085810906a2 0x6fc20185010162 0xaec142834b0d2e) (w 0x11ec65683d9035e 0x21920d7c03b0066 0x21ac46f88e10c5a 0x23b446f851911da)))) (q (q (q (w 0x37345e141bf94c6 0x21ac46f862d1aba 0x2e401d8a6311da 0x3efa1a8c1af0182) (w 0x4ac26043d994c6 0xf0c1a8852b07b2 0xd46060803b0922 0x3baa1ecca631511)) (q (w 0x3732201c51f0a4e 0x13e427acc2706be 0x298c56745518c5a 0x30401d835107b2) (w 0x1b4e53d895a86a3 0x20bc41685191e41 0x34523bdc6d30682 0x63440b854b064a))) (q (q (w 0x357428c8c230b46 0x1ce41a0881b105a 0x1b4e142847b0da6 0x1bb239cc42f0545) (w 0xec05c86d309ca 0xcc1a881af0182 0x1bb6516885e8da7 0x39415d86971a2d)) (q (w 0x34a23e0c10708de 0x2b6c24784c90612 0x38cc38c871f13e6 0x1f043768c270686) (w 0x3942378a2d09f2 0xd4415d86970da6 0x18ec019847b035e 0x223a05cc0c10172))))) (q (q (q (q (w 0x18820d7c1771ae2 0x290442f40c18182 0x193438a8fa08613 0x1b4e23d84990ef2) (w 0x13e43398343134d 0x33f2369c62d0da6 0x298c46f47fd992e 0x269e0bf8b8e90cb)) (q (w 0x2b246ec800f0729 0x2e3e0bf819d1b1e 0x1e12610ca11058a 0x12f445547858216) (w 0x3b7424b4c4f903a 0x325e4d0899d148e 0x18a44ce8ebd1571 0xa8c69e8dc30e16))) (q (q (w 0x2a5c2474cad88f6 0x1c4c4ce876b1572 0x2b2a54bc47b0e16 0x15942b1819d072e) (w 0x34062e787ca99ef 0x10cc29d4d17841e 0x10fc1874d5f886e 0x2ef2187c5cf087a)) (q (w 0x934128825302ba 0x3f475f4d918ba6 0x267452389c30932 0x379e03e8b409b33) (w 0x18b4338843d184d 0x13e47268ee49d63 0x18b43388c270b56 0xc3c6c84e4d873a)))) (q (q (q (w 0x34e669c8cc09b23 0x174c1de824d1779 0x3ad63df8e049d67 0x262e590898b1bc9) (w 0x284436881cf0261 0x26445e78b0d0ef2 0x39423d8107050a 0x3b765ed89909da7)) (q (w 0xe5c773c19d1779 0x2cac24b81d91dd7 0x3bb63858711133a 0x6cc0ee86e904b1) (w 0x9642d585e48367 0x194459285630b12 0x125c1c38397078a 0x27cc4ce87c5091e))) (q (q (w 0x6cc37886ef1672 0x2b3415382870632 0x15042a6847b1dda 0x3b7408081051da6) (w 0x1e0a0d9c0e500fe 0xdcc718425997b6 0x22ec43f88be9da7 0xcbc3eb4f0d918e)) (q (w 0x1b4e08386d29e2f 0x2d261a98aa71691 0x308a790cb8717ea 0x309c1af8aa71e26) (w 0x1b422380d09e57 0x4cc29784e109ae 0x1e243bc86d101c6 0x3462808991133a)))))))) (q (q (q (q (q (q (w 0x1b4e44f86d31171 0x12440aa8bcf1841 0x308614280e50a82 0x3cb640e84bf1149) (w 0x2bd279fc2270335 0x2c327afc3d5133e 0x243a7b0c10b0346 0x31042a34f7d838a)) (q (w 0x6642a34c418a86 0x1842b34f818722 0x21d40488a4480c3 0x3e362e68564948b) (w 0x3e561c881931b1d 0x3a3652389c31d19 0x159a7cdc24717a5 0x11b47094f939f26))) (q (q (w 0x5400d87929c27 0x1c341534fa1803e 0x1b3c3b58f429f4b 0x1c2c389899d1d8a) (w 0x3ebe2b689629e87 0x59213dc27b0c01 0x2cfc7c64fb581fa 0xe3c5634f8d841e)) (q (w 0x184451081de958f 0x12fc17c862083bf 0xeb62e083ac9f7f 0x256a7e1c6a10549) (w 0x3f1e4958fc58972 0x3f2617c8a411075 0xda47e5ca3d0d41 0x18027e6c34b14de)))) (q (q (q (w 0x15141f28fcf8442 0x15121f2c5431b7a 0x15127e7cdbd1f9e 0x13027e8cdbd0442) (w 0x29827e9c62105de 0x182c530c289050e 0x19641a38bcc9fab 0xd5c7884fd78cba)) (q (w 0x288e1ce8a2286af 0x2dfc1b381d11045 0x2ae43bc87750e62 0x20f4214839914da) (w 0x32b4689834b091a 0x3d8405881091446 0x74623d8501050a 0x29b42d5819d0ad1))) (q (q (w 0x2ae4350865f072e 0x1d8c390899d1386 0x10a61a585010eda 0x83a411ce01105d) (w 0x32b63088631190a 0x126c24b81051c29 0xa24700cebd08f6 0x1b1c515899d0546)) (q (w 0x385626f81350d92 0x2a0aec24902b9 0x18442a1854510ee 0x3c462ca868517be) (w 0x12f47b0ca9f1155 0x3f6e6e0814e9fb3 0x18c419d82270a89 0x1a242ca89b30c22))))) (q (q (q (q (w 0x1cd27edcfdb1b4a 0x1fac36889f301e6 0x188c3fe4fdd8fe6 0x267474e47fd8c22) (w 0x2ed27efcd131672 0x13e462a45d18ba2 0x3f8e1a987d09fc3 0x2d2a7f2c07918e5)) (q (w 0x1ca41b34fe78b6a 0x147c2938cbc9fd3 0x12fc17c846318aa 0x32f6492897d1482) (w 0x83c20f8233143d 0x18c42d187231fd7 0xc6c32686510c5e 0x25d422d83190646))) (q (q (w 0x1ca2391c89b122a 0x116c1b78373184a 0x18b4326831908b7 0x11ec08281010e46) (w 0x3fb623188870e47 0xc642d087230d39 0x24ac316864d0c92 0x3fb626b84e11fda)) (q (w 0x194411986310155 0x1a7418c8f1d0c9a 0x138423187070e46 0x9a444d891512ea) (w 0xbe2055c4ff09ae 0x2ac5208cb306ba 0x9a47f684f90256 0x24ac3e08ed68157)))) (q (q (q (w 0x3fb427c80ab1242 0x12fc41d40ab84d2 0x3b5e25f8ac48e47 0x2ae5c58cbd0156) (w 0x256a65ecf4f18a9 0x212c7a7c4b91482 0x4ac15d8a2d05f2 0x118c25c8cbc9fdb)) (q (w 0x4ac7e28f4f05f2 0x32f475c891c997b 0x3f6c05589d71fda 0x414080845a8157) (w 0x2e7c65ec47b0d3a 0x19e431d8b5f04d2 0x2ac33c892b0e46 0x2e7e25f8ef68157))) (q (q (w 0x2e7c75ccfd311b1 0x3f227a7c52b0922 0x3d3c15d884b097e 0x3944eb80eb01ca) (w 0x2ac0758ba10156 0x3ac428f8f0a8157 0x218c6508a3b1966 0x1b4c23186790c5a)) (q (w 0x229445c86791e5a 0x3f5c4b040ab8156 0xc8c32686230ffa 0x2ae2369c9090632) (w 0x1dc43c58c670842 0x32f404c825704be 0x25a44848fdd0da6 0x41423d84e109ae)))))) (q (q (q (q (q (w 0x108628088870202 0x36c4369c7071cf9 0x31943fe86590cba 0x350a3fec6231fba) (w 0x276623d837513b2 0xc6419187fd0c99 0x4140808269197a 0x221c21084d709c2)) (q (w 0x10864ec850108f6 0x16ac2d68d11105d 0x19243088dbc8ffb 0x15bc2d68f089743) (w 0x10862108ed698cf 0x18c42d18feb1e15 0xc6c32686510c5e 0x218c45783190646))) (q (q (w 0x14bc1a38e6a9a87 0x994394878b06d2 0x350c65e809904ba 0x1384082810108c6) (w 0x140423d888709ae 0x20726a1c8af13b2 0x10844598d43097e 0x2814311842e8843)) (q (w 0x8fc39487eb06ce 0xd2c058810b0212 0x2764280847b050a 0x229449282691d72) (w 0x8fe248852b0842 0x3f02210c4b912a9 0x1cc4134836d01e6 0x1b476e4d438da2)))) (q (q (q (w 0x4047554db1820a 0xa240808bac9cd7 0x32f41928850975b 0x108413484b91d73) (w 0x2da465e4421847e 0x275c210892504d2 0x10867ed80ab047e 0x22947a7c4b91155)) (q (w 0x2ac7ed823f0842 0x2e7c075884a847f 0xea211fc23f0843 0x60c2238c730ade) (w 0x1cd455c852f07da 0x1db43bc8795091e 0xc8c7ee8c651a86 0x221c65e84e10202))) (q (q (w 0x140423d8db109ae 0x23525cfc26913b2 0x1ebc617878f04c2 0x1ad43828dcf09ae) (w 0x2764280863b069a 0x3b5a130c31b0646 0x344235acb73173e 0x16b45fb47af9b22)) (q (w 0xfb424748d584d2 0x135c3638763026a 0x2bda1f6c88708f6 0x270c66c86a10646) (w 0xd8c5a582608d43 0xd341a389d90646 0x2d2e3828e6c84c3 0x32f404c82650f16))))) (q (q (q (w 0x1a841a3834d04c2 0x1384082810107da 0x140423d84d7110e 0x1ad4420426193b2) (w 0x20b21f6cb8b09ca 0x22ac13484bf1d72 0x102c3aa46a1923a 0x255235ac8010bc6)) (q (w 0x108434383ed0d42 0x15041cb8cc087db 0x42c0d1894f1596 0x237c45580490f0a) (w 0x2ac1f6823e8843 0x396474840ab9fb6 0x1e4409780f30a5e 0x8fe395872f174a))) (q (q (w 0x4ca1f6c4b91189 0xd2c46a46a180da 0x22fc5bc83ec973f 0x59c3d740ab8156) (w 0x336603f8cba87db 0x31046e7c00f1a71 0x1eec4f9848f0706 0x34447e985ab1002)) (q (w 0xf0c23d84910a82 0x3a4622785730a56 0x193447083191a59 0x26144b3862d1fa6) (w 0x1f143dc8715133a 0x14ac1e1847b0922 0x1d73 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,567607106678354356249341616395113042444294),(2,3456759799952514301659015063176339587286056964),(4,77380624486822979638263982),(5,112163609419941),(6,207993875794555024665588318212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,80273342496796),(25,6235476935654773530676),(29,9150346227178059522133),(32,15680200880999730036744),(35,108203546882508916916019270),(39,15348082927575582801927),(41,7261830578286269596025549368918039),(45,963883583378350217),(48,1040455772025315463),(51,1139511872942579848),(53,1261021641035620359),(65,178283314408939000453610389508),(75,47193029724323313617874886896212115460),(76,69287733488148979809892869787776860166),(80,539804728798110070748749037703),(81,77380587624862778054221984),(83,76471974510504775121125529),(84,9482765965759652069524),(85,76473745379914300399460424),(87,16643792981),(88,4685909891720541560854),(90,38387232159450403762200638),(92,761166618121920597),(94,34156139369251541321482288),(96,75262421433996409362374741),(100,100067639189659),(102,7748447747163028619411),(104,1416266118938182971031984620133814410435280917),(107,32039670517597260518432774),(109,14942159953224739758086),(116,1396163717401862163),(119,215421516141055859897210675204),(121,1261054627659587589),(123,345764106907969488479566084788530132475929),(125,1121520014487633944),(134,38091802664553436955885051710210602767118512570374),(143,136353871487108),(146,1117010917370028164),(155,5152304032309994708823042866561174),(162,1121523314164293729),(166,999901933895573646),(167,16644833365),(168,8191336257911895941255),(169,71286747986509816996559848368960094228),(170,770030744179842629739735072788),(173,138546787393565),(174,5152286701149998079791508632027278),(175,1724945734069534770),(182,9445872508951267483824),(183,2515281261345065992355733280669724),(184,548888),(185,945892588104301574292467490895),(186,27112816739),(194,93098061247583763556368388),(195,732948758678933967724783665156),(196,1144052852273618973),(199,428359293447726618612752400430),(205,810742502202318980),(215,139103388852336),(216,10847144907794660253702),(217,1569464772024453512164993095278646298165011514775717576729),(219,1148554809681133743),(223,633901773859445052364112527414),(227,819750800968704134),(228,1035923583082487942),(230,130868507639794965915516969),(232,172881056634390048388125152025798792093737),(234,9187564017384837595190),(239,76473819184913245587914902),(241,3210116312180875010068),(249,136345146531861),(253,307041168527758110209454997532),(257,38387896242242555199545369),(260,30575671967034159425801233807928893460),(262,1652879341253935148),(263,102266259734690),(278,95042366073906408539522770440609173298956724361904134),(286,3936481720707616067690205556493691343780249606),(287,436941336622101055791343068183721939247124),(288,124825649438156246720233486),(295,1139548160853377249),(300,255041945254959759420305866760),(304,344386859110597568385045951151486640791572),(305,152464114477142015958780081212700852887598),(309,4169450589554852831249),(312,314470925970205327583498280968),(317,9445818463005818822801),(318,1585389671965007945),(333,837769598330101906),(343,1135039062660710564),(351,1072087508416986776079123554312),(356,2109625640725028670359478737354774),(388,1139547607271456796),(391,76775608129641511350698134),(393,105015844151461),(394,124258908332187),(407,11363433064927097757716),(410,108202698242201285109932073),(414,16912982196),(416,140754199847065),(424,6235476935654773530678),(425,105015642783906),(427,140200551743650),(429,77380661434325732129390767),(432,1842008532686258180),(434,169878707732528),(437,89162190343223924555874370),(440,80273342496835),(445,887298196832829572),(446,896305396087570564),(447,950348591616016516),(448,124804368744580),(453,1459208065542299652),(454,1459212463857246212),(458,112163609419908),(466,1240298252796137661965333265049213616161093791102531832712342936911876),(468,2150187984958800258232302042628102),(470,1085494518957596873),(477,1017923480170299524),(478,963883583378350214),(479,1035941177416278150),(480,1035945575865442438),(492,9445854454961681268790),(495,1062960026334036105),(496,1121523314164293758),(497,69823804916390844010201257),(498,77380144848953565548806312),(501,9445854454965439217688),(502,345768261881392585267625404201807792709729),(504,15053020595190753755202),(506,923326993851793540),(508,124826276812127629019258942),(509,932334193106534532),(511,1387199398966370324),(512,986377388634980484),(513,1148540514217672758),(514,14093884498193632993367),(519,111225344864159681416372293),(522,8855455092055700259016),(528,554652149923181230947152838663),(530,108211847831768195333365839),(532,103069449089919675785691191),(533,15237582624165011775561),(535,140754468945981),(536,314470925970277392874654548041),(555,2271892346101135253292025345753104),(556,2271892347914856037619194541916176),(557,1724207860239713389469939978616838),(561,140754468577481),(567,3468379745757912539161),(571,886468435344661454830715985993),(581,119861130453138),(602,10268360776),(616,76473745393425650715197512),(618,1121499673590669476),(634,9445881522749269852322),(645,109959552081992),(654,136354408882380),(657,981897982156251301),(666,1416251145350923403463864010975510582476054548),(671,26374619235),(680,1153061709319258207),(687,1121500773102272665),(699,2150190453584401461496005454520324),(704,314474552969101674194794111049),(705,15384967400829514850329),(706,111527465611576750140743753),(707,270242367599181832),(712,1639371844329504812),(713,14610384314611207356482),(719,77380144857956366622785709),(724,1135039063399170220),(733,13503521126143398363182),(734,13503584176538181550126),(740,9445818463005751771311),(744,633902378470248625023504335022),(745,1144046262788145326),(746,1144045712428351662),(750,12987016795678822875185),(762,74960190042184382900305992),(764,4685981958111478079561),(775,1927607717301207090),(787,15237573608719084118071),(796,1144052860663316666),(798,250478231186890200533357226637399238975510),(801,1261037034399662085),(816,33249297426088225944010759),(823,4686035996358532849689),(829,1148557009375518910),(839,337585365467661522049066922006874878828564),(840,1751936540138848260),(841,1769950938648330244),(842,279256165802983460),(843,1491011),(844,124824616366432827151122451),(845,1823994134176776196),(846,270242367599198228),(847,77682782190773638266167432),(848,1261030437330010119),(849,124258572869796),(850,18858098736),(851,130304812990644),(852,11843318661460032880688),(853,136899466018900),(855,1121500773102297223),(856,3318029),(857,3023169),(858,500916249433740747870791047946198657105961),(859,1769972931565568044),(861,11437229051169969717255),(862,3350805),(863,25691666153874806527926278),(864,3252503),(865,25994340335139282386731012),(866,20871364656),(869,9335174030111373131952),(871,3514649),(872,3547417),(873,314468809833471633322033012780),(875,3318043),(876,3416349),(877,3514653),(878,3547421),(880,3252517),(881,31059764634436025609544868461397606416902508945428),(882,3350821),(884,3252519),(886,76771438516895427917684761),(889,1121499673590669445),(890,34154847844943360432480276),(892,3210116313280386670617),(893,1416266117774905645672386557497230359041064980),(894,311992929976338370547801489474),(895,626453277144609765429198618758),(896,115460939186863923771949118),(897,1819512527466643500),(898,1842030525603495980),(899,14942340130748496445506),(902,2531609),(903,3023157),(906,3547445),(907,140754199961781),(909,3449143),(912,3547447),(913,1144051208039677976),(914,80273342496875),(920,3547457),(921,1837528577726857282),(922,6896229739833882389283882276012036),(923,3252549),(924,93096733982840333978189844),(925,3318085),(927,1387177408666705956),(928,3285319),(929,3318087),(930,252563344724350999821138575364),(933,3023177),(934,98961750958101),(935,3514697),(937,99517144965267),(938,37480722203628425615786028),(939,176473294159880),(940,3252585),(941,1032518466214441774740079550484),(942,140204713124028),(943,1945622115810689074),(944,119996218070701036592594948),(946,12581188425508195205168),(947,337590517503964229215762145071016790138902),(949,3514709),(951,2810153),(953,3449175),(955,3137895),(957,633901773859445052364112527384),(961,12618036865013211799574),(962,3800421137435417001991),(963,756685010740740136),(968,3514721),(969,900800198816596040),(971,80273342496852),(972,1134987379439861884),(973,1143994578694602878),(974,1080944183911415920),(975,13245230645675735433224),(977,3449191),(978,3481959),(982,963850593599782998),(983,42208039780443430818801929224323252321),(986,819735405523927094),(987,18777597050402363529304283675741339692),(991,3481969),(992,32040113279997873299562521),(995,1819512527802261548),(996,1035908187637710950),(997,981897982155882520),(998,1008886589873487968),(999,126458870415445),(1000,8523251547150365327510),(1001,16911933493),(1002,51177427936563469212387987540404125700),(1003,51177427936563469212387987541813526534),(1005,14056927951404959334448),(1006,136354073264332),(1011,1540278906014556182),(1012,1842030525804879918),(1020,1116993323170717828),(1022,75261240653228356362051608),(1024,13577312605488242360361),(1025,1040455772025577641),(1030,8486263457566811160592),(1034,15168282788),(1036,4685909891720541560857),(1041,1121522757898338328),(1042,28412966877252667945926678),(1049,314473646385412919117069566022),(1054,15053020599039514230850),(1057,139104932864184),(1060,115758705980227952252215369),(1067,314473646385417427664969064521),(1072,900803498021822473),(1074,9445854485203150176310),(1076,1148550411231428753),(1078,1535760461839237140),(1079,9445872508951267279017),(1081,9445818464107209760965),(1083,1153060606586691772),(1085,15237433991081509568537),(1087,255041945254959775914255392788),(1089,12618036865012607426579),(1091,3468379745755899019284),(1092,886458763938104537795170590758),(1094,123159664853065),(1096,10330568524683177787400),(1098,1148557008368713906),(1100,77682892790150197620842646),(1105,9298244481827028148372),(1112,4685968444013389733913),(1125,210560637960240),(1130,4685981958111276548137),(1131,1148541615004549255),(1138,38388006967746290587762736),(1143,169876224393236),(1144,828761848581095571),(1146,77075810226508334890238102),(1148,8486403092793753395252),(1150,983027757818548728225922727940),(1151,101166882300067),(1152,450664580647670970096684531737),(1153,24763662384),(1154,824258248953766021),(1155,31434764813864688064708633),(1157,38386863152510234679238678),(1159,136349240836228),(1161,130857387352233),(1163,11843278096073809510436),(1169,1035941177416278159),(1178,129757540286501),(1186,309517049676330112222436499502),(1193,1387212592636117012),(1199,1261038133911388179),(1205,93096733982835395772456980),(1207,10330568516986596392967),(1209,824256599484260375),(1211,1396149973305188390),(1218,12618036868861838114889),(1219,12618036870511105556559),(1220,16643498037),(1221,34155733495824480477544465),(1222,855785096552554646),(1223,1720444885033271358),(1224,1540282755446382614),(1225,124825428261900238379884582),(1226,1265563178176659478),(1227,3468379737509561810952),(1228,11363577188362718978073),(1229,11363577188362450542617),(1230,3383639),(1231,2810185),(1232,3383607),(1233,2547993),(1234,2287643992258225815572),(1235,12544803830373028241428),(1236,3416445),(1237,270242367599198216),(1238,130857387319462),(1239,1261055728110739476),(1240,14093884496544566927422),(1241,140754468946161),(1242,2810137),(1243,1265563178176757782),(1244,1860056471401062422),(1245,14093884496543895789647),(1246,1540282755446104086),(1247,140204713124076),(1248,34155733495849772466618390),(1249,3383679),(1250,84122774044756),(1251,11363464594523139842073),(1252,1387154318519672857),(1253,1062948476562669620),(1254,10268344392),(1255,5637734424),(1256,10268442696),(1257,9335070424777203417220),(1258,1121506818335178776),(1259,6443040792),(1260,4685909891720541659189),(1261,136899466100764),(1262,563017030878797872),(1263,12950091770787864870978),(1264,12617996332616565071891),(1265,188572754493520),(1266,210562987049040),(1267,1544781406935744532),(1268,101716973527080),(1269,13245226163519336554518),(1270,38386604889072259125649433),(1271,1148519072331514006),(1272,1148519072331612310),(1273,3416405),(1274,139104396001476),(1275,55617155427792797825417240),(1276,176478126587984),(1277,14020088513050473570349),(1278,115465033918161135642271766),(1279,16912228436),(1280,6916796905265805752132368658235417),(1281,1153061709319864508),(1282,1720444884831944759),(1283,10920981438528873611272),(1284,140204712927420),(1285,314470019275912684102266372134),(1286,571987392601653286),(1287,16912449633),(1288,11363577185613537116185),(1289,3137905),(1290,33853944816841031409844268),(1291,628941247698974383220416692247),(1292,140754468872380),(1293,131951059410985),(1294,226505905651792),(1295,262470492037476332793191841836),(1296,139103388934313),(1297,38387195238940657974698025),(1298,7010591510957722378375),(1299,21476401200),(1300,1144046262788087982),(1301,3416373),(1302,3210116305033915244569),(1303,1153060609002676412),(1304,1265544484197122068),(1305,6789226070776663449735),(1306,25692699239112873404039188),(1307,25692699239113973116993556),(1308,101717107875892),(1309,1148522920622260386),(1310,3137857),(1311,20737130544),(1312,140204713124024),(1313,140754199945385),(1314,828755251108716616),(1315,3383655),(1316,1720444883154198590),(1317,1139543212849635536),(1318,1139532766213980314),(1319,2287643984011888607240),(1320,1531270607113969684),(1321,1144045712428294318),(1322,4686036006804967112752),(1323,115465033918152339079282710),(1324,9371635123209427206198),(1325,11364329324686472552473),(1326,3210012724991399206937),(1327,3121461),(1328,3991977687542609296293890848427492571015880708),(1329,140754199961769),(1330,139646433468513),(1331,279253416688271382),(1332,1121498017678393368),(1333,1121498015665127448),(1334,1396185707164614694),(1335,571990141716283430),(1336,11400556238304780255240),(1337,1157562009606144084),(1338,3837202016899514548232),(1339,1134975281522745365),(1340,1017933926403367090),(1341,1144051209650290712),(1342,138546787393621),(1343,67102209108169743096004750),(1344,3579091736498750930966),(1345,2271904730338006202848682145497134),(1346,262463237744567271133242507268),(1347,175930249445405),(1348,1121496369216421942),(1349,1724930340168548422),(1350,180871340670984),(1351,3449161),(1352,31435650401713008532832264),(1353,1148557009912447198),(1354,3137847),(1355,51344007465684647342795976970734829586),(1356,123315045764138898188501058),(1357,262468981064678267941168398340),(1358,2150190453584585897409895756611588),(1359,92365486989352),(1360,1135039062660972740),(1361,76171182140342292813521032),(1362,83571273113624),(1363,1139514621721690274),(1364,3449129),(1365,2535563669437339004807910449528836),(1366,140202632241263),(1367,855785096552300595),(1368,515044718053547153251739172996),(1369,1860016886029533206),(1370,1387141674270367780),(1371,828762948898160788),(1372,12618144956902162448454),(1373,1481731012152557588),(1374,123158725328983),(1375,109961364119639),(1376,83569393983561),(1377,124256693624996),(1378,83569393967128),(1379,139103389196489),(1380,139103389196452),(1381,26297162157928486757777430),(1382,11363577184513824161817),(1383,100062068383798),(1384,1396149973036736550),(1385,152458630924802334858062705820768063848457),(1386,6789226077373598974100),(1387,83571272818712),(1388,1126024165750956215),(1389,3514711),(1390,1400667318371532822),(1391,9149976920460454436889),(1392,945861149650418153226983137367),(1393,139105067212964),(1394,1396185707164639270),(1395,10957834394281592782856),(1396,9371909852130196578344),(1397,1139534965237235890),(1398,15167946821),(1399,1585329197751713865),(1400,1134990675491332120),(1401,11363757346091440709657),(1402,1540282755446382662),(1403,279256165802983444),(1404,1153054011731607725),(1405,113260906021007),(1406,95042000586993349821140093904272599985261002130341894),(1407,123153691705429),(1408,8389402708),(1409,2810165),(1410,7379458821943284801608),(1411,833265998501306502),(1412,1024097),(1413,1148555905367113890),(1414,28412966863738020437475350),(1415,28412966809694825110355993),(1416,15033409632),(1417,1441214007326769169),(1418,175925887311889),(1419,210015244632123),(1420,2695465),(1421,257515709381291302889053274120),(1422,34155733401264832295256072),(1423,12654934852911363571780),(1424,1585329197751713809),(1425,34155733401264832295149588),(1426,1787965337157812228),(1427,1261048030589820948),(1428,1017933926738911410),(1429,3481897),(1430,1526538425025826663891320746782302407909593785563271544838),(1431,277331515939624790701357154348),(1432,21476384816),(1433,819738700769837077),(1434,846777897297813668),(1435,126452226637909),(1436,3547433),(1437,1950092727203282982),(1438,828761849185075333),(1439,1040433780048076967),(1440,99136086609449551411879944),(1441,99136086609449551411879961),(1442,16912982191),(1443,124258237055125),(1444,76471605575624401247125666),(1445,58488323989294119294544935839466897452),(1446,100616253898804),(1447,139646433239125),(1448,1396163716931960851),(1449,1783483730447679532),(1450,9482775003198496850098),(1451,99135754459968184181399577),(1452,14610298737421724516418),(1453,13023910283276955811888),(1454,1157565308677881968),(1455,1157562001888608368),(1456,13208364209916567248966),(1457,1040454673118060696),(1458,89464347903039054343880729),(1459,628948804112603823305607364758),(1460,109955995115573),(1461,169876224376840),(1462,828761849185280148),(1463,31433842382079911780335624),(1464,900766659550322709),(1465,131948912320597),(1466,89464679944432381115809817),(1467,1080925488924532757),(1468,98962556756020),(1469,14508622639546173006970888),(1470,1860056471401062438),(1471,3481929),(1472,1139543209023971481),(1473,124825649627337670324174870),(1474,900799097895395409),(1475,1121500773102297238),(1476,139103388934308),(1477,109957673033800),(1478,1531332180906229780),(1479,76473081504318526065008677),(1480,9445872477612233072813),(1481,14093884496544566927454),(1482,1265559329550417942),(1483,3210116313280386637844),(1484,1148555359436914863),(1485,117653516034101),(1486,1261038134985170951),(1487,4685981958111276490793),(1488,9445872506199468245160),(1489,1265540635704983572),(1490,3449113),(1491,2629913),(1492,314470926191642825358326612016),(1493,279249566853939220),(1494,2150150845246021628379957085503507),(1495,1261048029516038149),(1496,1261048031395127301),(1497,117654254436437),(1498,1153061709319880894),(1499,136905372737720),(1500,12618144956902162473030),(1501,1396220891536605206),(1502,15503769766),(1503,1720444884831576111),(1504,900799093062967305),(1505,1153061709118447806),(1506,272378244514514778272773226518),(1507,127008760193063),(1508,896317493198864519),(1509,314470925933311840535187865622),(1510,314470321470415540720478142508),(1511,765078984022701108640138575892),(1512,9683608108583664595687784942796866563357586661384),(1513,130857387352239),(1514,1040432681274720431),(1515,279807698323500495343442067494),(1516,15200626083974682902576),(1517,1544748417559986184),(1518,855785096552529959),(1519,1153060609606951100),(1520,1080990362929848404),(1521,16644022357),(1522,127008760733831),(1523,124255820914821),(1524,1153061708313157822),(1525,1022420481855627428),(1526,24763678768),(1527,2109625640725028683870277619466262),(1528,108202919607636519171989542),(1529,1076461478293684399),(1530,828762948898250902),(1531,572017632124321840),(1532,626473526762809314453939830934),(1533,257517220870620737397615394824),(1534,828762946816958503),(1535,1017928977191755954),(1536,279256163923705876),(1537,8191183131675536392342),(1538,508960090515554321),(1539,1080961229026295973),(1540,8855121781692070961176),(1541,846777897163571333),(1542,10201768071),(1543,3210116312180875042841),(1544,3210012722242150146068),(1545,99136086640987943144554504),(1546,132506319429833),(1547,15973802182),(1548,1720444885033402430),(1549,77380661380303427791585442),(1550,93701196901639459355156502),(1551,138004548583588),(1552,344404140839112404786700605936074603307030),(1553,9445881505701738938530),(1554,15384967400829514850324),(1555,1153061709319749822),(1556,13577880128860883583024),(1557,10921224649951651635236),(1558,14647012062339038109700),(1559,123314603042287727034376258),(1560,1261023840260128773),(1561,1069618581506773910340428619824),(1562,175929444237353),(1563,1657386792460812336),(1564,13577312602188096593959),(1565,3023129),(1566,14093884491595489370191),(1567,61147003104704681136571173945312116802),(1568,9335070422577039343748),(1569,1396149973036507155),(1570,1153061709319692478),(1571,1396161518378606614),(1572,1080995314088083621),(1573,140754468438203),(1574,279249566853939208),(1575,1121488672634765336),(1576,208924121587772),(1577,1148557009375576286),(1578,1153061709319749815),(1579,1148557009375445182),(1580,1139542110049312935),(1581,886458763716739087169086742566),(1582,60450460408816211336028227),(1583,38387896287281850679541840),(1584,846777347407683732),(1585,980480551227314684194674253890),(1586,210015244607582),(1587,128453054316015210472013865),(1588,1071983720075550921),(1589,21476384830),(1590,99135754491495030974652441),(1591,1720444884026613847),(1592,108312969494662),(1593,31433842382078812268691464),(1594,14094897809208564785231),(1595,945862056898437423727169757278),(1596,968378385771675814),(1597,2576128491667288936085707345477676),(1598,1720444884026376251),(1599,9408979020803646857378),(1600,65894390187793823386845316),(1601,1819512527466668073),(1602,1085494518957400239),(1603,1148557009375109293),(1604,981902380337037398),(1605,25703202876),(1606,140204712927415),(1607,1085494518957334694),(1608,176473294143496),(1609,1860056473280430142),(1610,139104395993252),(1611,68623971405938606922119857149657391145),(1612,77380587593332081292705954),(1613,1153060609002537147),(1614,633901773896662832675353378978),(1615,12101951378659562012680),(1616,140754468946093),(1617,9408961006405741690977),(1618,2941239),(1619,122408425186410819356295234),(1620,119688342092277903713206338),(1621,1878047779361161236),(1622,76473819441644813566705826),(1623,1148536114828992690),(1624,1148557009912430780),(1625,1148557009912316094),(1626,2292169806060729590862042806558728),(1627,103366442524835),(1628,193520556818509),(1629,3579091732646768836616),(1630,215427259165924370434507350036),(1631,279256165937201174),(1632,8523413684433464918150),(1633,3456759802610970293228846808983953707041439748),(1634,4685909891718528237593),(1635,3800308532600855928854),(1636,31435871618512959398289416),(1637,1860056473280561214),(1638,77380661420845722727334094),(1639,77380661434356521609445582),(1640,1720444885033402462),(1641,77380661420846271945867426),(1642,1144046262788169902),(1643,1396172513025081391),(1644,29319919473868719998050324),(1645,175925887344657),(1646,1121527164602957950),(1647,1148554810150936802),(1648,1711436586065690677),(1649,828762947890700311),(1650,92367366037544),(1651,314470925933343368481962795070),(1652,1396207697397170198),(1653,1153054009718317232),(1654,1540298698834763798),(1655,131404995559591),(1656,13208377720165357969481),(1657,14093884491596093440062),(1658,882806694182461588),(1659,589329282504243935254789111830),(1660,13614192579538177277990),(1661,132506319233197),(1662,1121527164602957921),(1663,1121496924476006553),(1664,72241841099633027699638296),(1665,15839584420),(1666,140204444623032),(1667,15839584452),(1668,15503507527),(1669,127006882062471),(1670,139104932995256),(1671,69520245219352135872135336),(1672,136905171460193),(1673,15089819494550180372486),(1674,59542732931841175828447252),(1675,4848067889464883355353859535077400),(1676,2109625644049759195788039638269977),(1677,14130714927699797540944),(1678,257522661221316971963724513287),(1679,1035925232349929606),(1680,124833028428553792187195414),(1681,67102393580122876314566791),(1682,138553498501205),(1683,136903626752024),(1684,12617964804669589348377),(1685,137454457340082),(1686,1387141674270367764),(1687,124258304163973),(1688,140204444491960),(1689,1261037034668236822),(1690,12655038445049581330454),(1691,136904700715105),(1692,591805162583386717836973244550),(1693,77682819084261786960437417),(1694,25692699239116721896177684),(1695,1153061708514443439),(1696,5192928284427612468744563471941782),(1697,589390163293673258451123261742747396227078),(1698,4685968444013859700798),(1699,136894969708568),(1700,31133049971391628889473044),(1701,567611593208233152931525969316554872160276),(1702,138550679609398),(1703,9445881521099398504670),(1704,6641395388265725165620),(1705,9445881514501254799550),(1706,9445881516150522241214),(1707,1387155418031472669),(1708,1017921280006226052),(1709,1153061708514320574),(1710,1148557009912340655),(1711,1153045213558136992),(1712,9187325324955051303060),(1713,36875853429412795251048468),(1714,6789163011584847675537),(1715,139646433468501),(1716,4611965271844411818006),(1717,175926021529617),(1718,1720444885033271351),(1719,15385134050509878386741),(1720,139104396001444),(1721,1017925679394881668),(1722,309517049491862665987245850668),(1723,9298240001318688718980),(1724,108207346826211459544408102),(1725,1396185707164639254),(1726,10921224649951651635208),(1727,140754199945369),(1728,8523224525002509721750),(1729,1062973769558466741),(1730,1261048029516054545),(1731,1616862088905768998),(1732,14093884498192760496183),(1733,1148557009911980201),(1734,1153061707440586912),(1735,15503753380),(1736,5152326322788222396874676898103446),(1737,279252317310787604),(1738,11437553330685045284889),(1739,1153061709319774398),(1740,68625127698887795788671582521348776018),(1741,950367285595668612),(1742,1157562001754292308),(1743,8523224525001905701000),(1744,11806740463773598007344),(1745,1387207095547764756),(1746,139104395993276),(1747,17114833137),(1748,98967322140813),(1749,100617462030484),(1750,175930249560117),(1751,21103786607842755647938619924759846941),(1752,28412966877241121060323335),(1753,119860593524820),(1754,815235655193903188),(1755,1144046262788145329),(1756,1720444885033271343),(1757,1139547611097129129),(1758,1062973768954380456),(1759,8707881120222623891621),(1760,1139547611097104552),(1761,1360484306440782548088197683586264534563831814),(1762,127006882062505),(1763,252559716987521837668862312452),(1764,132504910110884),(1765,15237433991081979469849),(1766,9445872513896787853474),(1767,591805162583386717836973244549),(1768,6789217068525815013509),(1769,262463237744553761983627837444),(1770,12027736547755672788998),(1771,115465033918153988346667030),(1772,8523413693230765883526),(1773,108202698242201285311119367),(1774,8781690611767021191318),(1775,3136225748696426758169),(1776,846844688952788766475218501639),(1777,999917328870719671),(1778,1261030437329993745),(1779,99136086609449551411879953),(1780,139104396042404),(1781,2150158272886700134584118252052486),(1782,628946386445504106124769886382),(1783,6789194547778630656133),(1784,139103388999853),(1785,1148554810352263394),(1786,77682819084264535739506857),(1787,139105000104161),(1788,89618654298214),(1789,28228015912472455082784303282408103841313318912006),(1790,314474553079782138635239276582),(1791,262460819745340580137078677510),(1792,465527381592435177048800096203056894648338),(1793,2576145827361938038853907807453232),(1794,111225344864159682557190192),(1795,3468379745757912309780),(1796,4169428084752130891798),(1797,1008926177124515936),(1798,633901773896662843122056077474),(1799,262470492037476332790507159556),(1800,99135754568063921825587268),(1801,9445872508951267451056),(1802,11601851304241952252996806510641108230986396762120),(1803,140754468831411),(1804,46183045341205),(1805,3556974613),(1806,824258249356419222),(1807,6247145584145743035067464222392326),(1808,129755526832261),(1809,245138425051357206955090681877),(1810,12685050031),(1811,636377351706817655673439297705),(1812,1040455773166313607),(1813,119687567288493311217205314),(1814,75262642858011976906588310),(1815,824258249557745797),(1816,2150158272886700121074969509773318),(1817,11437373172956055117849),(1818,1062973770565222597),(1819,99135754491495030840434713),(1820,130857387704359),(1821,130857387704455),(1822,17613609726801645310645872814238875652),(1823,11437445230550093045801),(1824,14093884498193834369086),(1825,10330559516384411435016),(1826,2535581007852476998544656895000622),(1827,138553498271829),(1828,2231322579062905063612209149960214),(1829,1010265462141191375150966882370),(1830,348491518001326709154617199741088494444585),(1831,99135754595085519656919108),(1832,1153061709118447799),(1833,112163609419925),(1834,103374594950219900188172295),(1835,1072180899449401205105204060198),(1836,15089828501747556081668),(1837,12617996332616565317651),(1838,8191336262859966857351),(1839,89464347903039054343864345),(1840,4685909891719534927894),(1841,1441181021038223381),(1842,846844681832268996679970267158),(1843,1121520016099434630),(1844,1711436585125765173),(1845,3468379745757778092051),(1846,1010265461698437987236542365762),(1847,13577312605488242360365),(1848,2150175605558665667850484832387116),(1849,16912228437),(1850,262474118076930293647676858374),(1851,61147003104703472210778589159433306140),(1852,9187302802008508219542),(1853,12101532538946816909380),(1854,1819524075560099884),(1855,108203546837467972772610086),(1856,7748766872050630666602952947974206),(1857,815249950523097250),(1858,13208620918393929523270),(1859,7261558255355645797758816974585919),(1860,1396207697866973206),(1861,13208422760010325221414),(1862,124826276857169123925016614),(1863,1022569908321486752808014635049),(1864,23386847580521683377969071313407253169479061151764),(1865,119989097627488584571437060),(1866,112163609419913),(1867,13577312602189103489072),(1868,8296352310013454361379438493581316),(1869,20605326109423714537717052575937216540),(1870,846840451219166216171825692679),(1871,10920981455571303841800),(1872,1720444884832075831),(1873,1153060609002029084),(1874,123315045764141647437348930),(1875,69823362190028924658065559),(1876,37635049961298303271196305748763969266471735410716),(1877,3468379745757778092054),(1878,756651469326983189),(1879,6752319048188177416244),(1880,1153061709319626942),(1881,628946084324734173807895969926),(1882,128452537793668148296753200),(1883,1153061709319823535),(1884,33708736350736492681459327607641028584447347695636),(1885,4685791270896170439204197865914464),(1886,2150158273491421285300415744196626),(1887,63477898356985088577031112086896042078),(1888,1040455772025577607),(1889,10920940892388331790341),(1890,227056332455986),(1891,76775977037456851046146069),(1892,1387137825308483604),(1893,89464532510089730620424200),(1894,83568588398613),(1895,14093884491595489198127),(1896,123155503571017),(1897,262470492295739760873408970758),(1898,140203907670214),(1899,1121506814644101144),(1900,555401969594952438438998576675246869856304),(1901,104465954168995),(1902,28412966877232324765974536),(1903,1148554806459515033),(1904,140203907670182),(1905,99135754523020228232028167),(1906,108202919607636518030991401),(1907,15503769639),(1908,13577312604388730732585),(1909,15502729255),(1910,6267836527262055696411170290565128),(1911,1035947774888738918),(1912,1008889885857849365),(1913,1143983580289114133),(1914,1143997876692230165),(1915,98966247743509),(1916,132506319167657),(1917,756651470199521301),(1918,1080925488924762133),(1919,314470925970277394523921989705),(1920,1143983580289343509),(1921,1144013269855019029),(1922,77075810226505036154028185),(1923,9445881505702410117273),(1924,15680241429891399876656),(1925,981897982156013608),(1926,38219361811401640851933113394420457492),(1927,77078356138425124524564628),(1928,1139547611097268412),(1929,1153061709319471277),(1930,6957322111300870817965749740298334),(1931,51177427936563469212387985891740778502),(1932,3911169165218134999084),(1933,8892344068356550729860),(1934,1819512527668027438),(1935,8264952076524132671509),(1936,76473745397936951555014806),(1937,12617964804669790674951),(1938,101167217795220),(1939,8855247886883912065045),(1940,819754093932625941),(1941,9445881522747390468258),(1942,1121488671024152600),(1943,88520954478620),(1944,88520953921552),(1945,103366375415977),(1946,127006747828393),(1947,4169292956418183430161),(1948,98964435804212),(1949,123157382602804),(1950,1085469776657326242),(1951,851279296895164548),(1952,175929444253743),(1953,6267479994787901047274306755829780),(1954,9408852879875328360488),(1955,123155503554584),(1956,119860593524764),(1957,1153060608666869925),(1958,9445872513896116764834),(1959,1121506819408920616),(1960,462804624196584106184806590227570263031828),(1961,9371765697908786765849),(1962,8523224525001905586323),(1963,76775645023117014453264534),(1964,10847144917140509089798),(1965,767611684168205080125381959686),(1966,619027450555899340452879679642),(1967,257519941138236355895284498440),(1968,123156577296424),(1969,1139548706112372898),(1970,1008906931979452512),(1971,15089819494548301324294),(1972,32039854985043498058162180),(1973,14093884496544566591535),(1974,77380661434362020442652834),(1975,83571273015320),(1976,76473819441644812828483746),(1977,9372026980360896495785),(1978,455608181404255965173260918805),(1979,8195039380925048233427537897537589),(1980,347130056145593598819703058001400890318870),(1981,14094753694022032130095),(1982,9150625492690382504068),(1983,69823804974946435258982551),(1984,124258304303237),(1985,6789226070776596316262),(1986,139105067212996),(1987,140754468872388),(1988,824256600089084054),(1989,1315084628981489668),(1990,77077544414110445611589794),(1991,136351724003460),(1992,1121520014353563700),(1993,9372026980363782176934),(1994,127007083274373),(1995,136349643087893),(1996,1139547610023387305),(1997,127005875380399),(1998,936859236700323909),(1999,84566322337525302900188082418336298180257892419141638),(2000,981897982156275784),(2001,9408956494009484296396),(2002,1265544484197007380),(2003,279256163923689480),(2004,16913465429),(2005,1017908634884292744),(2006,846844077627690166491336065044),(2007,1117019159009239113),(2008,8523359642337515217030),(2009,2150190460839210870385628521054212),(2010,999903581216817175),(2011,1121520010662682648),(2012,9445854485203150176280),(2013,7379521872338403491912),(2014,1135044010395533336),(2015,9445854472559639560360),(2017,945879281988037223644999745556),(2018,1144051208039678048),(2019,1144051203006267464),(2021,1445725305683034163),(2022,572008833749540902),(2023,77380144848953566018568360),(2024,1062973768954421416),(2025,9445854485206170927287),(2026,487301963811353665401371977905545115148292),(2028,1121488676460339240),(2029,1139543208956854357),(2031,4828673549910924171013987811697347524089380885),(2032,1153061709319430239),(2033,8523224525002107011222),(2034,31433842382078812268691473),(2035,2576145827664243249198766473297964),(2036,228702579818544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d547e0c7151d91 0x16bc27084d70ef2 0x5c423d863b130a 0x17a4429844f19b2) (w 0x13947488eb90bd6 0x2dcc2b9844f04d2 0x15fc6b788e29d23 0xf446898e23107a)) (q (w 0x2a3c2468ee31c22 0x16ac40087bb0f7a 0x11ec2488d111fa6 0x3940b8852b0786) (w 0x2c7a689c44f0ae6 0x11ec1ce8985091a 0x15cc6898853089e 0x2c7e74880eb16e6))) (q (q (w 0x16ac1a18bed1001 0x13e45a78a931966 0x2dcc134844f0ae6 0xa1c50f4b1f963e) (w 0x2c7e58f8a9e9a27 0x34c4711cc8d05f1 0x2c7c4be8955097a 0x5fc57685829d23)) (q (w 0xc9409a8c730d92 0x2bb603f82690ae6 0x150425e883b10be 0x3a4458f895b1d8e) (w 0x16241e285e49d73 0x26743df8d07092e 0x34f438587110706 0x237c19282851aae)))) (q (q (q (w 0x11ec2488fd310a2 0x12f471145e58786 0x337c2d585e51c47 0x9a42b985410c42) (w 0x3ac4ed8ef68bcb 0x3a4458f85e513b7 0x22046e645e59d72 0x1734659862d1c46)) (q (w 0x179427c86211526 0x3c5a2f2cb1f1d72 0x4140d086c91456 0x1fc12c86f5026a) (w 0x29ec711c32504d2 0x25d448a847b10be 0x17944b38b1f12b6 0x21aa748cf0112fa))) (q (q (w 0x3ae640d846f191a 0x3b246ab83871fa9 0x1dd438a8c250f4a 0x3b1e19287790ee2) (w 0x125c780c4f91ed9 0x253c2b9839d1d8e 0x23ec440895110a2 0x3c5e316847b12aa)) (q (w 0x37322e8ceb10ba1 0x174425e862d1d72 0x357678b8d5d1e2e 0x328475cc3050675) (w 0x13e4659862d1412 0x3aa2650cf171aba 0x276c6504d5d9c62 0x179658f85e51d22))))) (q (q (q (q (w 0x210431d8a2d1e89 0x12f440e49db9156 0x2c7c45589db1943 0x33622f2c5e51172) (w 0x162477449db889e 0x4f40a187ae963f 0x1244748c6211fa6 0x124444686530786)) (q (w 0x10ac7648a1e9d53 0x15cc77f4f178e2a 0x3aa442c88531e8b 0x432754c47b09ca) (w 0xef41168719083e 0xe5c032810915ca 0x15942b18cf7033a 0x237c14284211b22))) (q (q (w 0x13047e9813d0286 0x12442a685410c42 0x23ec32983c308f6 0x3b2435a422d92a2) (w 0x1db43b487150f7e 0xc1c2af442184d2 0x19342d1833b06a6 0x232c4d846b58c92)) (q (w 0x1854311855f0686 0xc94711882d0d6a 0x141446f84211ea2 0x16b421885350a0e) (w 0x15cc134822d129e 0x255447d888112a2 0x11ec2f2863b1d52 0x1ad60e08f88845b)))) (q (q (q (w 0xb8c2e781231d65 0x232e0e0835917a6 0x4c0bb89d31881 0x33de1ca8c4093a7) (w 0x1fc2c34e23801e 0x1b2470a8c248b0f 0x20d4192807f026a 0x38564b4890910b2)) (q (w 0x2ce45de819d16e9 0x123c5fd876d072e 0x1bc2754c07f0ae6 0x77428385051a96) (w 0xe0c2a3817f0366 0x2bb442388551d52 0x150431d847b00fe 0xef20d9c2690ae6))) (q (q (w 0x174c2b28563038a 0x122c0088cf695db 0xcec56c8aed07fa 0x19342d185a11c4a) (w 0x2e22576c5410c92 0x2f4a6a5c5a31e96 0x2e8410785a11a02 0x2bb431786311a96)) (q (w 0x274c17c8e150366 0x12442a084bd0c42 0x14ac2f286530786 0x4147cf41b3845a) (w 0xd9a5d0c50513a7 0x1db421087310cae 0x16144ae4d0184d2 0x16162bd857d186e)))))) (q (q (q (q (q (w 0x214c41783250b0d 0x4140808ed29d53 0x11ec03f8d4917f6 0x3a141714eb3873a) (w 0x83c3dc8307148e 0x37342c485a30bc6 0x1522742c6490c9a 0x168c3288f4b844e)) (q (w 0x3a143088631041e 0x178c0ce8cf89d0b 0x194430a858905c6 0x3a1471283590c9a) (w 0x123c3c1838301fa 0x14d42108ec71042 0x3acc0b8881b102e 0x16b421885070a0a))) (q (q (w 0x9a42c28ea9073a 0x11ec31d8e150ae6 0x179411681b3097a 0x71c21d815c8367) (w 0x15942b18065077a 0x3f4c09e81431b22 0xf0c24885410c42 0x50e2f28ed10ca6)) (q (w 0x3c9c78f8f45105d 0x3bfc429415d88f6 0x8b62b980eb08f6 0x144034879f0ab5) (w 0x45c31e8f750d7e 0x15cc07282bb05de 0x18f62d6839d04d2 0xa1464b87851ab9)))) (q (q (q (w 0x141c282863d11be 0x8b44a7839d0862 0x3bf42b982690b0a 0x18ec23d814302ba) (w 0x5c406c80eb0bca 0x6ca0a1c1b301ca 0x50e0a184bd1dee 0x83a0a4c4cd0291)) (q (w 0x352c30a86311196 0x227c0aec54115da 0x124440e8841145a 0x50c43186530786) (w 0x3a4445541b38bca 0x12f432983c30922 0x6ce2f281430366 0x12f440e89d31a91))) (q (q (w 0x10c445585070a0a 0x22b41ce856d1dfe 0x2284457847b0366 0x3bec2f281431166) (w 0x2ef44b341438286 0x1bd41cb839d033a 0x37aa0d9c2691646 0x138426b8ee31c22)) (q (w 0x1ef4547822d891a 0x2d3c4ad44cd8ae6 0x19e431ec6870bcb 0x1e165b989548d7f) (w 0x3c5a3cfc1430d0e 0x1f143dc8347069a 0x1ff4465ce051752 0x336413485731062))))) (q (q (q (q (w 0x232a576c501089e 0x113c28082690ae6 0x1d5473e80bc9197 0x1ee44e18c64817b) (w 0x9a42b98e051196 0x135c69b88cb8a02 0x2f264bc9d909c2 0x2cac61540bd8e0e)) (q (w 0x3b241a9871105c2 0x45c05e82110302 0x325c44288e105de 0x16cc3838f1d03a2) (w 0x2bb4465857b0b6a 0x113c77f84e109ae 0x9a42b9863b13b2 0x31bc50f41d188f6))) (q (q (w 0x270c2158ec9070a 0xd1c1a68715184a 0x2ea43e287bb0f72 0x1eee13485730bd2) (w 0x151c0bf8eed054d 0x232e2a08383079a 0x309421087eb18dd 0x1eec22288cb091e)) (q (w 0x1eee23d85730c76 0x5fc2f1870f054d 0xe0c68385470b12 0x141c2828421091e) (w 0x18ec42883250f76 0x254447d82690ae6 0x1c3e23d81d10a82 0x2ce44f989a703ad)))) (q (q (q (w 0xe923ddc7790ee2 0x13bc1c38ec90eaa 0x1cb42478a2b0f7e 0xc941b38d010e52) (w 0x125c282865710a2 0x15941cb819d0f76 0x1c3c2d585b30ac6 0x9a42b9863b0a82)) (q (w 0x1afc0e8895111f6 0x1f121d2c47b0d0e 0x9a42f480bd1f82 0x83c14a855e817b) (w 0x1acc1b3470f86a6 0x1d5473e85e30f77 0x59c601870f0422 0x1c1c05e84531016))) (q (q (w 0xbbc08b84ef064a 0x3acc210882d1ea2 0x13e4283850511be 0x253c2d684310a6a) (w 0x23ec4408951074a 0x1a1c31d847b03a2 0x74613485730d7e 0x1d443a381811fbd)) (q (w 0x8b42d9875507e2 0x20042f584e109ae 0x15cc31d847b099a 0x113c072817104d2) (w 0x31945098c36845b 0x9a42b98501045a 0x10ac2d98bd8845b 0x35f45de43a5888a))))))) (q (q (q (q (q (q (w 0x125c40083970796 0x1fbc59c87730f7e 0x15cc63787f30fda 0x112c1e843cb84d2) (w 0x3ac11688508843 0x1a1c35f879f03a2 0x97478e41d18286 0x50c3438f60845b)) (q (w 0x289c659414383a2 0x1cc43c8852f09f2 0x16ac40087c50f86 0x272a0e8c2691a22) (w 0x125c3ba87bf163e 0xf0c47c844f0ae6 0x1ee45238ee4899b 0x16ac1ae88011176))) (q (q (w 0x133427c8a931966 0xf0c31d88c711f2 0x133622788d30ae6 0x113c0e8c57303a1) (w 0x14d6469847b099a 0x1afe1e18eaf1e19 0x18ec35f84bd103d 0x235c1de46bf918a)) (q (w 0x6742d08cb3177a 0x173437a89cb1b9a 0x12f466f881f0b96 0x14d446286bf0a82) (w 0xf0c31d847b0922 0x2274466826910ce 0x50c46986790c5a 0x234a29acfdb0156)))) (q (q (q (w 0x2334266844f03a2 0x12f477b41d188f6 0x227429a81d1118a 0x7460558fdb0286) (w 0x947618b191825 0xbe4433815c899b 0xf0c2488621097a 0x2de446286870ca6)) (q (w 0x274c12c415d8286 0x22f4464847b00fe 0x23e446388cd0ae6 0x12f440f8ef70786) (w 0x57446384310a0a 0x7441d28b79118a 0x233444e857304d2 0x3f6c23d80ab0286))) (q (q (w 0x5762e68bd28287 0x1eda0e8c143015d 0x2b7c47445358b5e 0x1afe4ab89d7191a) (w 0xa823cfc9f906dd 0xd9415347b78302 0x50c4c488ce913b 0x9a465e8836917b)) (q (w 0x3f6c46788b512f2 0x2bc4e888bd0286 0x3f2c57b48cb8286 0x233c0f988ca91af) (w 0x3ac47d148cb8286 0x38942d08dcd0ce6 0x18b44498a090c92 0x7444ab88f98cfa))))) (q (q (q (q (w 0x122a0e8c1431302 0xd9a269c0cb09a6 0x50c42d49a791ae 0x2b6426983169397) (w 0xf1477449d1852a 0x1c444ce87bf092e 0xa0c6ab8d3d0e16 0x168c4e8820f0d6a)) (q (w 0x11ec248864f0b12 0x19221e2c5410ae6 0x143c3ee85a10a62 0x187426981610a2e) (w 0x143e0b481170a82 0xcec1c185a31e95 0x143c14182951a7a 0x15044498491078a))) (q (q (w 0x269c08b834308f6 0x9a44e58587106e 0x22f4057895712f2 0x233c45a88cb03a2) (w 0x1c1a1e2c1431fb6 0x84473e84df09de 0x185431886b5041e 0x25b44d38117078a)) (q (w 0x15cc1d28893121a 0x9a44e58587106e 0x3f6c4bc81d1117a 0x50c46588cf116a) (w 0x22742d18934878b 0x3fa2287c34306a6 0x355c6b18a2b0caa 0x1bbc2da82408cab)))) (q (q (q (w 0x8440ed8e7d18f6 0x38c4107819d00e2 0xa2414386b505c6 0x134c32a83150506) (w 0x143c0b18161013a 0xe0c1c2870702ea 0x340408b8169091e 0x20dc1e284f90a0a)) (q (w 0x18ec24889cb0b0e 0xe94449890d12da 0x15344bc82690ae6 0x2bc4ab847b0a82) (w 0x22d446581d1117a 0x1c60a18fdb119e 0xd2c04ec3650545 0x1d547844241850a))) (q (q (w 0x22741b381810e5a 0x29c4764436584d2 0xf341b28e7d0302 0x123c1c28707017a) (w 0x16b421885051a02 0x904474807112c6 0x11ec0e883a5117a 0x233c486896d0c76)) (q (w 0x22d4465857304d2 0x1c67ed814312f2 0x2f60a188cf03e6 0x28920e8c28f1c5d) (w 0xbac519436585d6 0x5b6344816c878b 0x6ba287c16b10d1 0x1a2470941af82fa)))))) (q (q (q (q (q (w 0x21a61bb8a9a8cab 0x1d1244ec52518fd 0xbac782474586ea 0x22661768898917b) (w 0x2b52053c2f1014d 0xdd41d448cb9e4a 0x24d61ba8ebc8753 0xc3a2fac2e50be9)) (q (w 0x15e4722430f8b96 0x274e1ba8fb29397 0x14d24ecc10b1a39 0x185463b45358af6) (w 0x215e2b6885693f3 0x10c2003c0071eb5 0x111413844318ada 0x284e1b98ed884e3))) (q (q (w 0x432512cc371ced 0x30dc509410d86e6 0x289e5e48d0a9427 0x18f2519c07f18e5) (w 0x50c17487171482 0x29c675b8aa68c7b 0xc6434e810710d6 0x2a6c40d8a709537)) (q (w 0x1d141c481e294e3 0x6740248b510752 0xe5c4d08bbd1982 0x2e5c27f84fb0d8e) (w 0x256c41d8e07135e 0x24ac4ba84b9097e 0xe262a0854d11da 0x18b42a68df91e99)))) (q (q (q (w 0x21ac7a64a9b8cf2 0x1d72576c6790c5a 0x290417a867914e2 0x28265538a0894e3) (w 0x173454d826914e1 0xe262a0838919be 0x13e46138eb71b99 0x18b433c881d1c0e)) (q (w 0x227c45c8863097e 0x22421c4c389114a 0x9a45ba489180fe 0x67462c8f1112fa) (w 0x34a41cb8bbd0ac6 0x1b1c366899d1656 0x29c62a083c31122 0x2c6641d84bd0bc9))) (q (q (w 0xe2423d88ed14e2 0x34a47758b7494e3 0x1b1c366899d1656 0x206c5044b1f9122) (w 0x2a6c5768269163e 0x337c17a85cd0982 0x124453885411482 0x29c61c483c308f6)) (q (w 0xbd42e68a090981 0x218c2a08a4119be 0xe241e18a711172 0xe260a184910c7a) (w 0x3e41a980bf05b9 0x2cd437982b3032a 0x2fd207cc28f05d2 0xc64553869d01fa))))) (q (q (q (q (w 0x9a441d863d81f2 0x24ac686897d097e 0x2826174889b1172 0x19e41ad835d1a1d) (w 0x3e21adc28f05d2 0x96407e8bf5154e 0xba444d883b00fe 0x2cd40ca870e81f3)) (q (w 0x74452c8bf5154e 0x226c45c8a0901f2 0xaec174835b12ce 0x3e61c4814308f6) (w 0x3a8a1adc4f91c0d 0x25f45af8fc509ca 0x1cc39a4a098c76 0x26845958b5103b6))) (q (q (w 0x1b1c36683a713e6 0x9a44d78b970d92 0x69423d8a090ade 0x1c8e49587231256) (w 0x23b4391887f1631 0x1a5c23d89671172 0x38342018cd28e47 0x21ac33c862d190e)) (q (w 0x8fc598875c9413 0x239c1348f2b09f2 0x21ac33c86971412 0x12e446f423f91c6) (w 0x29ac46c823f1413 0x3c04703423f853a 0x296633c862d110a 0x1b1c61389a11775)))) (q (q (q (w 0x41c703812f09f2 0x2a6e27c8f2a94e3 0x6945384aed9c0e 0x8fe11f867914b2) (w 0x29661af8aa70eb9 0xe3c3ae82ab0a95 0x147c3e54b1f8b42 0x2b144ea4b318a4e)) (q (w 0x8fe520823f104e 0x227c40e886315d9 0x3e43918679047e 0x290211fc1430712) (w 0x1c8c11f89d585ea 0x8fe0a1838901f2 0x3caa560c12b1581 0x2b0446f8aed8a32))) (q (q (w 0x2902560c86b0cf2 0x2b0614e8ac114d6 0x21fc76e88851e01 0x18b423d807f020e) (w 0x20ba5a8cac10cf2 0x206c52c4ba993aa 0x19e423d8e4d13aa 0x2b045a88ba90ae2)) (q (w 0x3f6440e47238e46 0x22b444f839d172e 0xe2407c823f0e46 0x5e45a440f98286) (w 0x3f45fa82df170e 0x140414782e9110e 0x2b1425f8b8a847f 0x9a431e423f847e)))))))) (q (q (q (q (q (q (q (w 0x4ac44089550713 0x249231ec2e91a1a 0x18f425c88750712 0x8fc174812b1a1a) (w 0x3e40a1823f13ae 0x16546c18bde847f 0x23645678a088713 0x18bc1c785228c7b)) (q (w 0xe241d68d071a06 0x15043428d0d0b2a 0x27561348c108e47 0xd2c25c872312aa) (w 0x282631e81070162 0x25440d28155058d 0x41c058834b129e 0x18f434b8a090972))) (q (q (w 0x68c20683a89413 0x26841638c0f034a 0x381c21386c70a0a 0x248442586f9135e) (w 0x18f41a581071412 0x205c27289d69413 0x3e411f8a09097e 0x140446a4a598286)) (q (w 0x1fcc3058b3a91ab 0x282e2d68cf31416 0x209c560c2f51a19 0x3e411f8a0914b2) (w 0x35fc4134b3b8286 0x50c07c823f1412 0x12443d74b5194b2 0x59c05880fd0ca6)))) (q (q (q (w 0x14041a58c05100a 0x2ea64928687123a 0x24745d488d5123d 0x2cec4928b510d0e) (w 0xd2c5048a59104e 0x3e40a1823f0c7a 0x221c07e8f20847f 0xba425c88ab0a02)) (q (w 0x268469048d590c6 0x41c0588f4e9413 0x229479688d5113e 0x8fe07c8143047e) (w 0xaac2a286110c91 0x235668685951e22 0x3b4252cc3c30d0a 0x1a1c38b4b3b8256))) (q (q (w 0x159259dcb3b16a3 0x6742a287bf1852 0x4d437a817f0d9a 0x15cc03f85411466) (w 0x2e8412c4a3384d2 0x28cc470839d0862 0x238c473857304e2 0x11ec52c8b3b0d2e)) (q (w 0x2ef44ae4a5980fe 0x6742478397126a 0x267416380e91a52 0x1b1c28289f31342) (w 0x224443f8edd0d92 0x1fc52c834b020e 0x374475d487f88f6 0x45c7f188cb05be))))) (q (q (q (q (w 0xb7249ac881051e 0x159c1a186ff0272 0x2fcc5148e031a16 0x194c2808d110b56) (w 0x9a449a8541051e 0x124426087850ae6 0x3d1441a41398786 0x1f3a37fc82d105e)) (q (w 0x24d63c2847b1dfe 0x22042af8cff1691 0x1bfc3c28573126a 0x343423d828f0272) (w 0x4e643f829d14d6 0x4e609c8acf11bd 0x21fc09c80fb16a2 0x4e65608ed081f7))) (q (q (w 0x380a37fc0771c1d 0x30aa49ac5011a6e 0x16ac3f985651672 0x18a41e5817f140a) (w 0x11ec1c18ed30a8e 0x9a42b983a50a82 0xd2c48581090216 0x13bc26f86fe8797)) (q (w 0x16ac2b183971ebe 0x42c08483cb17ee 0xe942a0834b1216 0x3b4a1e5c2690ae6) (w 0x2ce44ce80e91d3a 0x11ec3e287b90e42 0x3a47918ed28dff 0x77437789a1133a)))) (q (q (q (w 0x5fc37f8ee9079a 0xe0c2a185470b12 0xf36134857308f6 0xdb437fccab0e51) (w 0x2cee28283cd14b3 0x24d44a888510796 0x1e142b98269074a 0xd2c0b8847b0a82)) (q (w 0x24d643f80fb0272 0x2d264aa8a2312c1 0x29623e7ca230f9d 0x14140848b519da6) (w 0x6944ec8ce71796 0x16143e7894f1743 0x2d241348573074a 0xd2c23d8139126a))) (q (q (w 0xf0c46a413981f6 0x205a2c2c1390d0e 0x12f441881710796 0x15cc13483a51676) (w 0x150425e8831106a 0x3ec1a5887f08f6 0x2e821e5c5850272 0x20bc2b98269074a)) (q (w 0xd2c23d8831106a 0x4e42c283cb097a 0x258207dc87f01f6 0x3d8209cc5730ae2) (w 0x3ec44f82e91086 0x10c468688b28797 0x1fea2c2c47b0a02 0x22cc1f6cc0507da)))))) (q (q (q (q (q (w 0x3f440e82f51a1a 0x22ac28080b11c0e 0xaec07d86530922 0x3a2243fc3cb0696) (w 0xe5c3638bbd1342 0x41c42086f9135e 0x313c07d83cb0696 0x1be607d887f0a56)) (q (w 0x161470382f51039 0x1be445683cb0a02 0x2e5c1e5458581f6 0x3ec37c88ad073a) (w 0x3ec2c288ab1942 0x3e60a180f9047e 0x19e4231840309e9 0x23b443588d90c5a))) (q (q (w 0x139418440fb85da 0x188433c85e4847f 0x14ac1ec40fb81f6 0x3e407d83098d0e) (w 0xf2e76287c081f7 0x29c41ecc6ed11a5 0x15041cb8567033a 0x256a201c0fb172e)) (q (w 0x19e44ba88d30f82 0x3d1c07d840308c7 0xf2a201c0f905ee 0xca1e5c47b050a) (w 0x23244638a710a9e 0x2e5c36383cb11a6 0x11ba1e5c107025e 0x23144ad88810aa2)))) (q (q (q (w 0x3d1c1e5c4630796 0x3ec07c82f70806 0x22fc516884a8807 0x100c29589d70972) (w 0x8fc4ad40fb81f6 0x290411fc92b0972 0xbb431e40fb81f6 0x123c0478f9c8807)) (q (w 0x11541cb89f3101e 0x317c41987eb0882 0x15fc4ae8c6512d2 0x2162231c50108f6) (w 0x13047ab846304c2 0x2b3c4438dbb01fa 0x194c248850109ca 0x3d9473c42618256))) (q (q (w 0x23c0f78193031a 0x32f412a826d1016 0x22042688851064a 0x3cec13088df123a) (w 0x212a047c4030612 0x275c272808f1dae 0x23e07d80f9011e 0x1c842bf857d0ebd)) (q (w 0xa142378e330df6 0xaec34b834b08f6 0x2312130c1070162 0x41c05882611f22) (w 0x153c41744038c76 0x1dc45968ad11572 0x20c405c80030e32 0x1a5c1a581cb08f6))))) (q (q (q (q (w 0x42c28082850576 0x212a001c0b10212 0x13940018463897e 0x3ec047840313ae) (w 0x12fc45f400381f2 0x23c2018003103e 0xf9c2a5400381f6 0x19c0c88647011f)) (q (w 0x100e53180fb9e66 0x11be6c58f5305e6 0x11bc46f80fb10c9 0xc24248812b0982) (w 0x100c41040fb85e6 0x2914053430985e6 0x19a184c2f30612 0x24147dd8ad50282))) (q (q (w 0xc2443a88d9104e 0x3e400182f301f6 0x362c179823e81f7 0x3da11fc0f90006) (w 0x12e403380870116 0x2c415d82f31b16 0x1a1c52140f7820e 0x2c407b891d0613)) (q (w 0x2447a340f7820e 0x24629582f300ce 0x209c03387531609 0x3dc4eb82f30122) (w 0x3e400180fb047e 0x239c2b681be8007 0x2e4260852b1b4e 0x124447688e30cf2)))) (q (q (q (w 0x1302048c12b0786 0x124404880f79f32 0x2afa048c12b0786 0x30841e540fb8256) (w 0x1a5c08388c512a2 0x1ce20dfc0fb0576 0x1a5c0838285179e 0xd6c659423f8576)) (q (w 0x231c2a081b71b9a 0x8fc4338d510ada 0xf64316863b0172 0xf0c07d81bf0d0e) (w 0x28b442a40fb8122 0x24604880fb1192 0x3ee17b82ed1041 0x20d20dfcea716cd))) (q (q (w 0x14ac3bd856d1b4e 0xbdc41d86790982 0x2c6211fc3c30922 0x24405c823f1482) (w 0x290211fc0f90006 0x20c44ba835b85ee 0x3e40018091047e 0x8fe03d81348123)) (q (w 0x9ea1e5c6870981 0x8fc3ff827b88e6 0xf663ad85950d92 0x1d41a682650fa9) (w 0xc9409a836906de 0x1b4438a804f108a 0x1b8c3b689f30e62 0xf64473856d11c2))))))) (q (q (q (q (q (q (w 0x22ec56788df0d0e 0xf0c23d82ed0d2e 0x1302027c0b90ca6 0xf0c248804f1086) (w 0x3dc471404f8256 0x4ac1e18491009e 0x3de343886e809f 0x11ec12c83cf091d)) (q (w 0x3dc4664259820e 0x3dc2eb86e281ef 0x28043438259118e 0x24044648033118a) (w 0x13c15d82610696 0x194c1e1847b0c76 0x3de6868784809f 0x6fe7d88019037d))) (q (q (w 0x6fc12cc4e510a5 0x15b424883c30ca6 0x3dc2b681bf1046 0x13c07d84910982) (w 0x1eba1ecc6530786 0x11be07e84039e62 0x26743c589911642 0x194c248876313e6)) (q (w 0x134647388df0a02 0x123c1e389e31771 0x140422788e109a2 0x239c46f84e50ada) (w 0x12442608d0d07b2 0x13c07d83c308f6 0x1a1c25e83ea87b3 0x25721ecc04f07b2)))) (q (q (q (w 0x25a44a881bf1dfe 0x20c44718dbb097a 0x11ec24883d90172 0xf6602786530786) (w 0x24402782f71e8d 0x363a1f5c0f90006 0x10a623d8429171a 0xe1c34886df0309)) (q (w 0x25744068a970412 0x42457e817f0852 0xa144128c050216 0xd2c0b881cb08f6) (w 0x139423744298a02 0x1dcc3c889911642 0x16ac32f87ed0fe2 0x10a4237c8c71a22))) (q (q (w 0xaec32984910a02 0x822214c5d70696 0x2b241c183950072 0x3b4a104c5411b1e) (w 0x3a47918af50a0a 0x1c2c4d0899d0856 0x5fc51b82a5078e 0x23144a782850412)) (q (w 0x3dc2b6842912a2 0x11ec24883eb111a 0xf641a5804f0786 0x3de07c80030122) (w 0x35bc28087eb18c9 0x15fc2be88c912a2 0xf6423d80f70172 0x3de07c80030122))))) (q (q (q (q (w 0x3c4468383191a29 0x2e3c15242098b2a 0x1db4390871515ca 0xa142a082090dc6) (w 0x12441a0881f105e 0x826343865308f6 0xc6469e83831f0d 0x207c41a82851e22)) (q (w 0x8242b683c308f6 0x1a1c25e88310172 0x24402783d901ee 0x13e07c80030786) (w 0x290c05481410795 0x24617980670322 0x3e400183c3009e 0x13e4c480038922))) (q (q (w 0x3de00184910985 0x3dc07cc68910dd 0xa5c1be414180e2 0x3dcc1d98f8f0d6a) (w 0x9844748dc51f2a 0x1c4449863b1302 0x50400188cf106e 0x3dc29583c30d7e)) (q (w 0xb8a104c003119e 0x37ec15143c78c2a 0x1fac5c98ae10c0e 0x39ac08289890132) (w 0x25b4486847b1d56 0xc31d826111d2 0x116c6d783688797 0x41404c872910b6)))) (q (q (q (w 0xf0c4b6890d08f6 0x13c5d687670006 0x23a41e585050a0e 0x243431d898104c2) (w 0xc4bc896d0786 0xf0c10489630d7e 0x20dc03880f70a56 0x13e0018141119e)) (q (w 0x380204cc003029d 0x34f415186291606 0xb8c5d682831b86 0xd4c02481231312) (w 0x150421c8a21077a 0x15340de8dc51226 0x224c486847b0922 0x32344c0892712da))) (q (q (w 0x3e44bc40f78006 0x26407b89630ada 0x20dc038803b119e 0xc027892712da) (w 0x3de0018ade809f 0x20dc07b804f11d1 0x3f8a027c003119e 0x25e207bc5411442)) (q (w 0x3dc4b1856d1bee 0x26425d892703be 0x13c44982eb022e 0xc4b680710076) (w 0x28e34480a281ef 0x3e61a586fb1215 0x50604c84bb009d 0x18a4315842b143d)))))) (q (q (q (q (q (w 0x1c2c1c2826504ba 0x355c69e82411b86 0x249c2b6885b064a 0x3e408481410216) (w 0xec486863b1302 0x28c4bc852b12da 0x233c07b88e9050a 0x264027816908f6)) (q (w 0x26447c800300e2 0x2744107404f8006 0x37c45538cad06a6 0x1c614785410d6a) (w 0xc05740a392c6 0x83c3088df081ef 0x3e65538c9b17be 0x19542ca85f7048e))) (q (q (w 0xc449814188da 0x77e04c8689009e 0x20dc104cb271169 0x302c07a8f7c8483) (w 0x387455388cb05be 0x12644c280fd12c6 0x986173828f1126 0x12644c280fd0145)) (q (w 0x28e449847b0922 0x15c44418e0107a9 0x1c21e5c07f073a 0x258c68181991f1e) (w 0x2dfc05185050796 0x90436386cd133a 0x24344b68491116a 0x23a44c0804f1126)))) (q (q (q (w 0x20dc2ca81df124e 0x64464a40718006 0xac40ca8bf88147 0x2a9a0efc28f17be) (w 0x7443fc81df1c3a 0x1a24051807105ce 0xc474804f1126 0x18c44e840718132)) (q (w 0x37c45538353041e 0x28e14785410d6a 0x3cc10f87650e69 0x1cc43688d4306de) (w 0x77e2b785ad04d2 0x1cd4018802918e5 0x15bc0ef876d091e 0x28c4b181df84d2))) (q (q (w 0x124444380fd0202 0x224c486896d08f6 0x36c44c0807112f2 0x18ec1e185f5116a) (w 0xc41b804f11d2 0x11ec08081de8483 0x77e2b785ad0cc2 0xdb4205821f0da5)) (q (w 0x1efc39788010bc6 0x4bc34e86cd0d9e 0x9a42d6856f03be 0x3e3a0efc5050a0e) (w 0x258c2a080a31f02 0x17d445a824103be 0x25b431d84910786 0x26040278893121a))))) (q (q (q (q (w 0x20dc038897911d2 0x6746d040a38006 0x1b3c37a80fd0e5e 0x22d41048269110e) (w 0x6445a38daa83bf 0x10c44b1854103be 0x249c4c0828f08f6 0x20042258c7a83bf)) (q (w 0xd1c1a686570436 0x1efc397836d06de 0x15cc36686cf18e6 0x22d4104826900fe) (w 0x258a104c90d12da 0x3ccc2b68aa717aa 0x77c104803b05ca 0xa3c4c0889312da))) (q (q (w 0x1c44bc804f11d2 0xc0518927106e 0x77e25d80988147 0x7141bf42098146) (w 0x232c16f861d01ea 0x7442a087f913f2 0x10c456d89630fe2 0xa3c449847b04c2)) (q (w 0xb9c4c0807112f2 0x249c02788e90146 0x348a038c0030412 0x3d4487819506a6) (w 0x2a9c15882b31816 0x13e408b81691806 0x26405182e700e2 0x13c44988e9051e)))) (q (q (q (w 0xd2c48540718006 0x1c441b8981020e 0x1a240a040a38006 0x2c44ab804f1126) (w 0x1c441b8981020e 0x275445a41418006 0x26040a089790696 0x8260388003106e)) (q (w 0x304436385db1411 0xec083834b135e 0x20dc0a089790412 0xc4c0807112da) (w 0x2b2474a414183be 0x15040c88f3500ce 0x310c70081e283bf 0x26bc36389a1133a))) (q (q (w 0x25b441b80a30a0a 0x2604038834b121a 0x78e0018141124e 0x21dc2fb85c3154d) (w 0x150c0cc839508d2 0x165434485411a06 0x1db472b87628413 0x123c26f8ed28437)) (q (w 0x2d4164821b0212 0xe742b881a513b2 0x82445a885b12c6 0x224c4b6847b1702) (w 0x2604038834b009e 0x78c04c8141124e 0x156204cc00312f2 0xf240ed41e3994a))))))))) (q (q (q (q (q (q (q (q (w 0x4343b982bd15ea 0x1fcc3f587ed1672 0x11ec7698629140a 0xd2c485810b0212) (w 0xd2c4b6847b14b2 0x249c2b98269074a 0x260403881410132 0x10841f8410d8006)) (q (w 0x1dc3b4836116fe 0x12547698bfb091e 0x15cc23d81090216 0xb1c0d18b508437) (w 0x141410d86c501d2 0x24344b6847b021a 0x9a41d280710696 0x50449380990ae6))) (q (q (w 0xb22086c0031302 0x10c40d285050436 0x25b423d810d073a 0xe94038834b121a) (w 0x249c04c857304d2 0x43600189810282 0x19c4f4868f0145 0x3cd456483950072)) (q (w 0x6442b689630a82 0x26408688b50076 0xd2c027890d12da 0x504493898100e2) (w 0x2acc36340718006 0xe6410685bc8133 0x3ba410f83450692 0xdb44c28af51c0a)))) (q (q (q (w 0x1cc44ce87bf06de 0x14bc3ca87890f1e 0x113c134857308f6 0x19f44498aec8147) (w 0x1c407b8957021b 0x258a001c003009e 0x13e1e1856d03be 0x1ca44e18a2b1f85)) (q (w 0x235c1b440718e4e 0x2154068884081ef 0x3bcc06f8859108e 0x3f47788ac50c76) (w 0x2d341748ad51a1a 0x2ac14e8003019e 0x3bc05840d18786 0x38c34b884510be))) (q (q (w 0x1942077c29d01be 0x20bc0d28fcd0632 0x20ec28087230b2a 0xa740778a6b103a) (w 0x5066868ef10d0a 0x41c68c860b1595 0x9a43fe8bf68347 0x20ec1a58501106a)) (q (w 0x504077881d1042 0xc05580d11de2 0x1e2473640ab8786 0x11ec24c899d09ae) (w 0x3d9c3688b9c81a3 0x11ec24c80d10ef2 0x1e462640d1820e 0x1d3c3e18a2481df))))) (q (q (q (q (w 0xf345e8844b1c6e 0x2ae0558abc8283 0x45c46541df897e 0xc0a182ef019e) (w 0x15bc505420d8156 0x59c3d7891f034a 0xd2c4928c05100a 0x35ac27284028437)) (q (w 0x16ac32f87f30e62 0x3f410d87cf1a22 0x1244567834b1216 0xfb4456421b8a02) (w 0x2c4218834b01fa 0x86c45288b3113e 0x12445a785011582 0x285c24d421b88f6))) (q (q (w 0x28a4129825102ce 0x2ef42b2880b072e 0x75c0ee819d00fa 0x150431080a902fe) (w 0x25542b982f50922 0xe740d28e7e8153 0x291c55480a9129e 0xdb4393872b133a)) (q (w 0x2b044aa857304d2 0x22ac4ad88df0696 0x50c106821b123a 0x33c23d80ab03be) (w 0x3e5c00140a98006 0x2a6054814e8157 0x77e40d80df107d 0x152c26085c710e5)))) (q (q (q (w 0xcdc15581df193a 0x18b42ca8bdf1a0a 0x19e438b420d8cf2 0x90659980028437) (w 0x9860ef86791535 0x37c42a80d110b1 0x3cac58f8b3081a3 0x20d405188271482)) (q (w 0x77c13080d11062 0x83410d86970482 0x194c05e80030922 0x3caa051c0a90cf2) (w 0x35fc05140d18cf2 0x28e0548679017a 0xc106cead1039 0x2f433c8d7f0146))) (q (q (w 0x337a051c0af0152 0x3bc2120c5410b96 0x19e400180bd1afe 0x28e05480a312ae) (w 0x2cca054cb71104d 0x2fba130c6870e2e 0x502158c1a50ae2 0x15cc48582710a0a)) (q (w 0x8242a0885904d2 0x2a403f82b110a6 0x37c08388550972 0x1a5c295847b0c76) (w 0x2a61a581df0576 0x23520a0c4b9104d 0x1a5c06b42718d0e 0x1c9c4ce8f230576)))))) (q (q (q (q (q (w 0x15cc1b683a50563 0xf0c138883504d2 0x2a441888170282 0x98477a820d0696) (w 0x50c051800308f6 0x2bb2054c0a3097a 0x2a425e868703be 0x2a605180030286)) (q (w 0x50642580eb117d 0x50e46380eb10a5 0x2aa0efc5b517ed 0x4f46a0420d8152) (w 0x5a428c8f0f1406 0x2db45fc8df6827b 0xb9c14781d10ff2 0x1e9462d42619126))) (q (q (w 0x9c63bc87750e42 0xd2c05a89d901ad 0x4f44c0826111d2 0x8244b1885b0ae2) (w 0x33c23d8fdb0b2a 0x224c486896d0006 0x14ac4eb83c3116a 0x83409580a90146)) (q (w 0x2a408680a2816b 0x300c27c843081af 0xacc7f18aa712c6 0xb9c147811716da) (w 0xac41b6410d9126 0x43608688e90696 0x35c4c083a510b6 0x25e41348573017a)))) (q (q (q (w 0x11ec0b489d7016a 0x28c2958003019e 0x4ac05488b512da 0x7cc46740b5841a) (w 0x3a2c4d840d78006 0x15cc1d2810c827b 0x11ec0b484bb124e 0x19f44c0896d019e)) (q (w 0x1a244bc88b504d2 0x83405e80a3016a 0x28e00180a910b6 0x2a61b68dcb0e4d) (w 0x26844ce8ba51bc1 0xa05ac7270e56 0x43625f80bd9dee 0x3c0a0b4ca411255))) (q (q (w 0x2f400183410cf2 0xd0405142098146 0x4340a0420d817a 0x6fc79442618006) (w 0x43405180bd0922 0x50c10486530006 0x15b442c41438006 0x1a1400180eb0286)) (q (w 0x31920a1c261041a 0x25a4280844f1a36 0xd442bc857b12a2 0x82405182610286) (w 0x14ba0a1c20d0d0a 0x20443758451047a 0x3f40858d650d36 0x72c4aa85010162))))) (q (q (q (q (w 0x8f61a5812b02e2 0x3cc40a387af1019 0x14040588c0501fa 0x194c17b812b0922) (w 0x15b4428834b0576 0x3b4342823d01d6 0x33c05182f701b2 0x57c32d40b18006)) (q (w 0x3662bf857b0afa 0x50406c80b10171 0x8340a182850696 0x28c001847b0412) (w 0x231a058c10d017a 0x36ec466856d037e 0x36617b8a41117e 0x3434466856d08dd))) (q (q (w 0x140406c88bb0696 0xcc45f8a4111a6 0x43405888c51192 0x28c05e82f70922) (w 0xb6a019c0bd097a 0xa3c55381b506b2 0x33c1798f2518c2 0x2ccc05180330006)) (q (w 0x21c1bd40b18006 0x33d447880670722 0x33c1798f25017b 0x36605180330006) (w 0x209c48e881902d1 0xcc17980b101b2 0xf0c04840b18146 0x28c01984910162)))) (q (q (q (w 0xbcc79280a68163 0x33c05184910122 0xc2405880330006 0x35c019c0a30066) (w 0x29e4f48f968123 0xcc05181cb0006 0xcc05540b18122 0x33c05880bc8157)) (q (w 0x249c05188930006 0x1c12058c0910066 0xa05ec26504ba 0x2aa06bc03303e6) (w 0x35c46780a31702 0x29c02740ab8066 0x2c405589790122 0x28c01d81cb0006))) (q (q (w 0xe52001c03312da 0xee1ed80338826 0x340a027c61905b9 0x3e32048c5411b7e) (w 0x197a051cf3d0b3e 0x18642d582e30686 0xe5c07e85670ad2 0x26744e18ab90932)) (q (w 0x312c10740a78a02 0xa547c640ab954e 0x6f451d82db0c32 0x35e1288f728163) (w 0x4ba06ccb771069 0x1c41b640ed936e 0x40447782a480e3 0x28fc764410d8512))))))) (q (q (q (q (q (q (w 0x1a6c1a68e7d1e3a 0x1b4280810d00e2 0x77c381407180e6 0x404076410d9cfa) (w 0xc6c4d340ed8906 0x60434d8e7d021a 0x9a4036807300e2 0x432038c50101da)) (q (w 0x4ba0a0c31b0646 0x132c24b4143932a 0x57e3a187071baa 0x12620a0c22d0281) (w 0x1c1c0af84cb020a 0x5a625c892e82bf 0x16541f241bf9272 0x31520efc5410d0a))) (q (q (w 0x90433c8db30a3e 0x7ce2a08ac70006 0x1e547648c6f1695 0x1b1c3688a2b1386) (w 0x4d41a3834d0d92 0x24f4280807117ee 0x24cc49b826903e6 0xc0ef88db11e6)) (q (w 0x14ac2608d110b56 0xe5c64f40718922 0x3704519893683e7 0xc03881bf1232) (w 0x6fe4c4836e80e3 0x229c03880031271 0x20a400188c10006 0x2d6c29740718006)))) (q (q (q (w 0x83623885fe8413 0x8f60bd817905bd 0x14ba130c343155d 0xddc55c417382e6) (w 0x8b41b642b186ea 0xaf673e822d86d2 0x58a164c23d1fc5 0x3c72052c517014a)) (q (w 0x14bc15185b502be 0x26f44fe8c3d1972 0x26744e180a70f2a 0x1b2436386d11456) (w 0x3d5c28080fd025e 0x24dc260893d0786 0x24bc6dd82ed1482 0x124447989331272))) (q (q (w 0x29e0de80030a9a 0xbb444c8f83026d 0x83a09bc1bd0a9a 0x29c038415f848a) (w 0x27f2053c0031182 0x15a44ce89c30b56 0x2a0429783970f12 0xc46d42458a02)) (q (w 0x24e2053c0a705cb 0x1b32184c0031f32 0x1ec22980418082 0xc2446d4341847e) (w 0x29e0388003014e 0xc26097897306d1 0xc221a8c2651cf9 0x200a184c3251b46))))) (q (q (q (q (w 0x367a1acc38106fa 0x35c48943c98316 0xc74194870281af 0xda41a8836e8797) (w 0xd440f88f1c86a3 0x113c12242bd857a 0x4dc416883b01fa 0x3e645208835139e)) (q (w 0x20dc07d8dbb14c6 0x1c40538821037a 0x26bc038c0030922 0x1b1c4d08d7a814f) (w 0x3ee0388107014e 0x24e449e86871b2d 0x1b1c4d08e330686 0x9160018107025e))) (q (q (w 0x9541b183ff03cd 0x28ac15d82fb037e 0x38cc367872f0d92 0x1b1c4d082c5033a) (w 0x1c41428107135e 0x256c4a9875c85f7 0xe7c20683d286c7 0x287c37484490362)) (q (w 0xf3627d84ff16a6 0xc8c153821306dd 0x39541e688fc87a7 0x2d4c37481b10002) (w 0xf3608382bb0d2e 0x19ec659827d12d1 0x15341e983cd12ea 0xd0c1428107058a)))) (q (q (q (w 0xd8c7198349068a 0x1e5417d827d850a 0x26844ce8b7f0e5e 0x1b3436786d11456) (w 0x72c4d786c90d8e 0x3ee03880fb048a 0x1ba40d880010309 0xb144ba8b530dc2)) (q (w 0xd140838d7b050a 0x1dfa000ce330692 0x15427b8dd50e82 0x32e429784811392) (w 0x32cc27c8499093a 0xbec1b183d30002 0xb146bd8343048a 0x267439787951c66))) (q (q (w 0x1b3c3688a2b1342 0x18ec05386c90d8e 0x72c083854d0006 0x230407d8071050a) (w 0x9a40df40018006 0xd0c4c0867b12f2 0x26843978e331af6 0x22d409786c70d9e)) (q (w 0xc49740a7820e 0x29040d98b5e81f7 0x28ac31d827d0c42 0x1b345bf899d0d92) (w 0x1b443ca86cf0e5e 0x4bc36389a11af6 0x19e47df4185820e 0x35ec0c28919127a)))))) (q (q (q (q (q (w 0x3ec09786c71342 0xbe40538843020e 0xc00080710576 0x1c600188c08003) (w 0x3bac24e40018002 0x6162038a1e814f 0x2d4c34d86e9000d 0x6ce00188288363)) (q (w 0x188c38040018002 0xddc24b41bf8c22 0x18c170424586ea 0x1bc1cf899684fb) (w 0xd8e08286a085f7 0x375a17dc10505f5 0x6040024377820e 0x4de09b8a62800b))) (q (q (w 0x1cbc1e6ce6303b9 0x4cc36686cf1656 0x2a5452b43d984d2 0x14041a58d7b1a6a) (w 0x374001884c87b7 0x15cc71b40018002 0xda41a38c8287d7 0x403843ed86de)) (q (w 0x1a5c142800480e3 0x1bc6e340058576 0x1fc2b983d887ff 0xa7e14f81dc87b3) (w 0xf363988b390799 0x1e545a184950a5d 0x9a41ec83cd0ea2 0xf362b9807f089e)))) (q (q (q (w 0x12621ecc5271525 0x1ae407844038902 0x396a205c1710d22 0x136c63144218906) (w 0x1332214ccb90a5e 0x1e7a017c573005e 0x6ca215c44f04d2 0x9b43fd407180e2)) (q (w 0x44c7aa41b384d2 0xa54353426d85d6 0xf1c171864d0c92 0x116e08586ba878f) (w 0x11a6097870d1a59 0x374237ca31025d 0x3eb225dc285020e 0x1b243638a2b133a))) (q (q (w 0x165404844c3825e 0x132e06e84c28123 0x2ae21ecc5c507b1 0x10409a44cd8c1a) (w 0x13467d281348083 0xf5a27bc32501ba 0x18240f14517951a 0x159a0f1cacb058a)) (q (w 0x18340f1452799d2 0x173468841a38346 0x3cf42e4820e8a9f 0x165430886311442) (w 0x15661458dd28aa3 0xe740d1c1070345 0x2e8c4484585834a 0x37043088d828b3f))))) (q (q (q (q (w 0x16544d98d0d1432 0x24942b7891e8b6b 0x15b445641398272 0x16f609c88b3114a) (w 0x26844ce83971cc9 0x4cc0ce86c70ad2 0x16122b4c107149e 0x329471f45c78ae2)) (q (w 0x17262d583431dca 0x176e62083f30729 0x95e1a6825706d9 0x17965c986051b31) (w 0x10c642b86050861 0x1f1a2faccb710cd 0x18f61b7836904ca 0x190a32bc0731861))) (q (q (w 0x26740b9466180e6 0xa2407841739386 0xca412f836e81e3 0x1784556820e8cf7) (w 0x18b45cc85890b46 0x14bc26d8c2e8d1f 0x112622483f08d43 0x3d02016c02d0815)) (q (w 0x102e31e83cb0692 0x42474946a78e0e 0x1aee1e5863c8d73 0xf5c1e880290719) (w 0xf4439b8e2a87a3 0xe5c24a852687a3 0x1c1c78e863c87af 0x149e27486a6892b)))) (q (q (q (w 0xd82353c1071a65 0x155235fc0e101a6 0x1792249c6090926 0x1c441745e59386) (w 0xc2606e83088da7 0x14ea36fc39d16ad 0xc6450146e382d6 0x1bb606980ec8dd3)) (q (w 0x1aea37cc48313c1 0x1a6a37dc12f01b6 0x2c2380c0db175e 0xf34591472385d6) (w 0x1b41d38996879b 0x32941614735820a 0x33b2249c60d0926 0x140408382031a6a))) (q (q (w 0x1cde1a38a1e8407 0x1ce645c834b113d 0x1d0617688990c41 0x26b417086670c41) (w 0x1d6e27288548e87 0x24ca3afc4b31241 0x12bc4b6475b8eb6 0x1d6e4a1875b12a2)) (q (w 0x37023b2c5c1182d 0x67c71e47679b76 0x2564345897a8ed3 0x1dee2b98e048eeb) (w 0x155c0bf853d0a89 0x75e59587a503ae 0x24c23bfc28f05bd 0x273c2808b6707f2)))))))) (q (q (q (q (q (q (w 0x24e443c8d47096e 0xef23c2c12b0ca6 0xb7c2e084a71792 0xb123cfc5650ace) (w 0x34c0708769185a 0x1940e34769850a 0x54a3d7c5650ac6 0x179a0a9c6cf0ed6)) (q (w 0x12c09a46b38d66 0x5ec0be861c8f83 0x230400188c28f87 0x32240018db28f9f) (w 0x1ff600189488ff3 0x1ffe28185b30cbd 0x4ba401c56d1c9d 0x68a402c133004a))) (q (q (w 0xd82406c1ad074e 0x26845d28c43100a 0x14ba40fc7270e56 0x1b1c3c48133015a) (w 0xfc2411c1071b96 0x208c27f882589ce 0xcac18f825b0e0a 0x208e26c836906da)) (q (w 0x4cc273804d1c1d 0x310c16384ff100a 0x1cac4d08dcb174a 0x41c26c88230e4e) (w 0x3b540328ee09047 0x1ede19887b69067 0x115a421c4d907e1 0x8212dc25b04ba)))) (q (q (q (w 0xb9446e445789d6 0x215e1478ede85cb 0x3e2432cd0d1275 0x2134275893b1b3a) (w 0x24c42fc893719fe 0x24f409589cf051e 0x215c35584bd125e 0x7146da40f990f2)) (q (w 0xa3c08b82df1196 0x1c9a07cc2ef01f2 0x2a3c6f348579926 0x4ec1e4879690d7) (w 0x4dc13687230232 0x12dc49e82ef10f2 0x16ac48188008277 0x230419382691a22))) (q (q (w 0x229c2b9844f01f2 0x24ec09589cf0276 0x24dc25e892f1482 0x4ee177893d1a0a) (w 0x7043e882511bb9 0xc9421543c983fa 0x246442680f91182 0x14045b388a7097e)) (q (w 0x4ec32988790922 0x24ba09dc6ab022e 0x27fa09dc13b097a 0x24dc25e892f1a1a) (w 0x24f209dc2ef0276 0xbbc432442b9a0a 0x1404783893c8e47 0xbbc2808a7309f2))))) (q (q (q (q (w 0x86476180f08fa3 0x1af42c88ec90f6e 0x139c38383f10f62 0x1c2c2758ce109b2) (w 0x3c631287d90dde 0x3c44c98bfd07f1 0x341449e85810b6e 0xbbc095893311e6)) (q (w 0x45c2eb80f91182 0x4ec49885710e46 0x37bc3cb40f18fa2 0xb74716829704f2) (w 0x45c177887906ca 0x1e243c2842a86cb 0xd0c08b82ef0a5e 0x59c05b436586ca))) (q (q (w 0x201c04681ef0452 0xd92046c44108a2 0x3c4453808d0fa2 0x21e473c408d85de) (w 0xd9413c808c86cb 0x273c07888a7022e 0x351c25e892f0256 0x33e43bd408d8256)) (q (w 0xc9c15140f18ade 0x264c49d870b06cb 0x19c427c80cf0cf2 0x201c0b38677028e) (w 0x3c4034807d0b56 0x24f41ce8269163a 0x7ba0a3c56d0bf2 0x1e5c044818b1586)))) (q (q (q (w 0x51c45388bd0376 0xa0c30a8619052e 0x21e40ce8edf06ba 0x24f407c88c105de) (w 0x4ec4988d470bf2 0x23449b812b139e 0xbbc4f784bd125e 0x24c46a385f9127a)) (q (w 0x273c04689370276 0x45c25e892f0256 0x3e61ce89c0811b 0x261209dc26911c9) (w 0x232a0a3c4810a0a 0x4cc09a80fd019e 0x10ae1768d9e8317 0x37b2228c0391545))) (q (q (w 0xd62209c3f30826 0x6f40f583c50112 0x1e0a136c26d05d6 0x1b1c515899d1392) (w 0xbae06e812f0d92 0x159a1e2c74116cd 0xaba2c0c17902fa 0x5f40bb81ff0c76)) (q (w 0x4c25f8394855f 0x5dc2a38545082e 0x17422c8c89302fa 0x164440d46718cf2) (w 0x1af613487868b23 0x5f40bc80191bb1 0x14264ef85088e47 0x1e160be81770a89)))))) (w 0x5f40bb85950a91 0xa93 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,76473081297118850762317849),(1,16979255381),(2,421967749017621098016838501415330152333316),(3,93702598165064096694992915),(4,77380624486822979638263982),(5,112163609419941),(6,207993875794555024665588318212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,80273342496796),(22,25388807397082652290990086),(23,34155733401252737667211269),(25,114912388489348),(29,114912321380484),(32,31435023117833409453522952),(35,108203546882508916916019270),(39,1022421581367271574),(41,7261830578286269596025549368918039),(45,963883583378350217),(48,1040455772025315463),(51,1139511872942579848),(53,1261021641035620359),(56,1139537711398584407),(65,178283314408939000453610389508),(70,136901479833684),(71,129755862302857),(72,9335137995813507465384),(75,47193029724323313617874886896212115460),(76,1265541735216627734),(78,2287666510258040602644),(80,539804728798110070748749037703),(81,348491517758056674542501813002600841552034),(82,8301967182756507205777),(83,12618613329614141186070),(84,3468379733113528778777),(85,9445872475962495828130),(87,16643792981),(88,77077544224957611994587298),(90,11843201538727361036295),(92,761166618121920597),(94,1842034377115516977),(96,75262421433996409362374741),(100,100067639189659),(102,7748447747163028619411),(104,9408979025201693368482),(107,9372026980361433440425),(108,1080947480969519125),(109,14942159953224739758086),(116,1396163717401862163),(118,423386195406520339),(119,2287612460463764455441),(120,2292184663154700393794777030926374),(121,1261054627659587589),(123,4685896367176086364180),(124,34155954870293305093595158),(125,139103254085719),(134,1000293939306801620494588444716),(143,136353871487108),(146,1117010917370028164),(155,9187518997881305768086),(156,1080990367828746281),(157,38388006967746290587762729),(158,7748766872050630666602952947908646),(160,122106193763037307189305397),(161,3468379737509561810964),(162,1121523314164293729),(163,12618144960200965808201),(164,1270067325613342747),(166,999901933895573646),(167,16644833365),(168,8191336257911895941255),(169,1062184593451192374615928389652),(170,770030744179842629739735072788),(173,138546787393565),(174,140203236188335),(175,860289795288826018),(180,136902687326292),(182,1139543211977056432),(183,2515281261345065992355733280669724),(184,548888),(185,124834577955048839111696463),(186,27112816739),(194,507587455961990950708201242668),(195,732948758678933967724783665156),(196,1144052852273618973),(197,10331005444226245926920),(199,428359293447726618612752400430),(205,810742502202318980),(209,31435871731111196889497625),(215,16979878000),(216,36997716954740925359774937684648262051865944965124),(217,92368641335345),(219,1148554809681133743),(223,14094443002825301549118),(227,819750800968704134),(228,1035923583082487942),(230,130868507639794965915516969),(232,100617461899397),(234,9187564017384837595190),(235,1052320364074682623990981533734),(239,76473745654668519936524456),(241,257522661221262924919569956886),(249,12101960436988187844616),(253,307041168527758110209454997532),(257,4685936918815998140441),(260,34156213156237184156172336),(262,9445818464104860745873),(263,102266259734690),(269,1148557009911996597),(278,14906410425567597281333),(286,101167352012950),(287,1261048029516038161),(288,140204444541135),(290,188022797295683),(295,1139548160853377249),(299,175930383654953),(300,126450683093077),(301,2150158271677774314972788484874287),(304,828762946816958515),(305,152464114477142015958780081212700852887598),(309,4169450589554852831249),(310,8523220013705361375385),(312,103669226418631032005124134),(317,9445818463006959673489),(318,7342659926432953974919),(333,837769598330101906),(335,732891937578996597262670536712),(343,16107462781),(344,1540300898059345987),(350,14906410433264648798261),(351,1072087508416986776079123554312),(356,1040432681274671254),(370,139102583701558),(373,31133049917337438513209366),(381,423386198627786759),(388,792374722761754633654071697433),(391,8818584112558756855958),(393,105015844151461),(394,124258908332187),(407,11363433064927097757716),(410,108202698242201285109932073),(414,16912982196),(416,34155991655681863155089425),(424,14906410433264648798268),(425,105015642783906),(427,140200551743650),(428,69822218352273219801628804),(429,1148557009911881881),(432,1842008532686258180),(433,1261055727171215367),(434,1387177408264028180),(437,89162190343223924555874370),(440,80273342496835),(443,115465033918153988346667033),(445,887298196832829572),(446,896305396087570564),(447,950348591616016516),(448,124804368744580),(452,77380587633869977376202933),(453,1459208065542299652),(454,1459212463857246212),(458,112163609419908),(466,38387564205347329960124464),(468,262474119257666047147497807878),(470,1085494518957596873),(477,1017923480170299524),(478,963883583378350214),(479,1035941177416278150),(480,1035945575865442438),(482,75264155630643656852258966),(483,77380587363622110809604246),(484,1040432681274695830),(485,1819512527667970077),(486,279803768539683866969412804633),(488,3657466509564528247290731527540701578840817730),(489,1441321209106374676),(491,767592648161374726387134816306),(492,1148557009912471759),(493,4685909891718528278550),(495,1062960026334036105),(496,1121523314164293758),(497,69823804916390844010201257),(498,77380144848953565548806312),(501,99136086532888357612363801),(502,14906410433264178659369),(504,15053020595190753755202),(506,923326993851793540),(508,124826276812127629019258942),(509,932334193106534532),(511,16949137725580733259975432717446750212),(512,986377388634980484),(513,1540282755714834454),(514,14093884498193632993367),(517,14906410425567597223965),(519,111225344864159681416372293),(521,628946386445504104474898464942),(522,8855455092055700259016),(528,1540282755446136851),(530,108211847831768195333365839),(532,980554900497293909559706402845),(533,9187518980837935972488),(535,140754468945981),(536,4685981958111276752969),(548,1010191112170163810792387452994),(552,623994324093684069876196778117),(555,657599221734547553),(556,2271892347914856037619194541916176),(557,11437373169107428777991),(561,136899465904156),(564,2213857015963387609108),(567,2213848007114865426452),(571,886468435344661454830715985993),(581,119861130453138),(585,2231322579063200234040884197777430),(586,53171412006152339592386521243599675438),(602,10268360776),(605,3210003715043230982169),(609,28412966764657727445843988),(613,28412966764657727714304022),(614,12618144956902162350131),(616,2213847999418284015624),(617,14363025563),(618,1121499673590669476),(634,9445881522749269852322),(635,238710573406298120),(644,262472306053458114634320543810),(645,109959552081992),(647,140203907621009),(651,31435023117833409453539336),(654,136354408882380),(657,981897982156251301),(659,6490650879657526325110072242790429),(666,279808000370424893023302664236),(671,26374619235),(676,139104395755683),(679,1148554809680715873),(680,77380587638373575728373922),(684,2150098842696874529921138170052612),(687,1121500773102272665),(692,71939609054679745840750600),(699,2150190453584401461496005454520324),(704,15503769763),(705,15384967400829514850329),(706,31435871731112846156963865),(707,2693494877130267500564),(712,1335320),(713,14610384314611207356482),(719,1764750391388116592179034271719444),(724,1135039063399170220),(730,1153060609539842216),(733,13503521126143398363182),(734,1080990367829262441),(739,3800421132487614603289),(740,591793068823685046524677890089),(744,77380661434356521609183406),(745,1144046262788145326),(746,1144045712428351662),(749,76472896951301698126938244),(750,12987016795678822875185),(754,8377090783555639134359324038250583),(762,103366442377268),(764,4685981958111478079561),(775,1927607717301207090),(787,15237573608719084118071),(796,1144052860663316666),(798,14906410425567597264951),(801,1261037034399662085),(810,1139543211977023664),(811,1261030437598470149),(816,1261037035473543173),(823,4686035996358532849689),(824,77078356174462170967818414),(829,175924880678941),(839,61149660447024358586143467438647083088),(840,1751936540138848260),(841,1769950938648330244),(842,279256165802983460),(843,1491011),(844,124824616366432827151122451),(845,1823994134176776196),(846,270242367599198228),(847,77682782190773638266167432),(848,1010265461698437987236542169117),(849,124258572869796),(850,18858098736),(851,10330568524685056909337),(852,11843318661460032880688),(853,136899466018900),(855,1121500773102297223),(856,3318029),(857,11843318662559812943920),(858,1040432131183337622),(859,1769972931565568044),(860,14647106643980540108804),(861,122113314206249756458860573),(862,6198763607988143792177),(863,15089733919008555704326),(864,3252503),(865,25994340335139282386731012),(866,20871364656),(869,9335174030111373131952),(871,3514649),(872,3547417),(873,9334863232799689334808),(875,3318043),(876,3416349),(877,3514653),(878,3547421),(879,812120101642940573180854870041),(880,3252517),(881,1153045214564843665),(882,3350821),(884,1153061709319864381),(886,423386197285609491),(889,1121499673590669445),(890,34154847844943360432480276),(892,1540282755445891091),(893,435607954930828453738943761955108021256198),(894,311992929976338370547801489474),(895,1445702215133593620),(896,1002816059322052934992117514246),(897,1819512527466643500),(898,1842030525603495980),(899,14942340130748496445506),(902,2531609),(903,9187302803108221173913),(906,3547445),(907,140754199961781),(909,3449143),(912,3547447),(913,127007955943587),(914,80273342496875),(920,3547457),(921,1837528577726857282),(922,3800452665380647936007),(923,2576128490155799620174094440710188),(924,1144014372185038888),(925,3318085),(927,1387177408666705956),(928,9408961000904961892502),(929,631424684191039475867255619734),(930,30830486416546749686530052),(933,3023177),(934,98961750958101),(935,3514697),(937,99517144965267),(938,37480722203628425615786028),(939,176473294159880),(940,3252585),(941,876630),(942,140204713124028),(943,136903626940488),(944,119996218070701036592594948),(946,132506654990534),(947,1139547611097129140),(948,540419908405385789073630399235132445892629),(949,3514709),(951,2810153),(953,3449175),(954,9482761497890326970464),(955,3137895),(957,111225344864155832655675433),(959,828762948898177174),(961,12618036865013211799574),(962,1933475),(963,756685010740740136),(968,3514721),(969,900800198816596040),(971,80273342496852),(972,1134987379439861884),(973,1143994578694602878),(974,1080944183911415920),(975,596756922740465179745760723110),(977,3449191),(978,3481959),(982,963850593599782998),(983,8781690634856698331304),(986,819735405523927094),(987,11363757328498919055401),(989,202864056565808),(991,3481969),(992,1261021641102753799),(993,16778936483),(995,1819512527802261548),(996,1035908187637710950),(997,981897982155882520),(998,1008886589873487968),(999,139102583685172),(1001,16911933493),(1002,51177427936563469212387987540404125700),(1003,51177427936563469212387987541813526534),(1005,14056927951404959334448),(1006,136354073264332),(1011,1540278906014556182),(1012,1842030525804879918),(1020,1139530566855147724),(1022,139104865665109),(1023,14093884491595690663998),(1024,13577312605488242360361),(1025,99136086636478846428848196),(1026,153933305790469),(1030,3837386685925652897799),(1034,15168282788),(1036,4685909891720541560857),(1039,1012731970867714610003559235590),(1041,2535563673064448460006931931799569),(1042,123315045764145496063590466),(1049,140203907670151),(1054,15053020599039514230850),(1057,123315045764145495258267714),(1060,115758705980227952252215369),(1067,1445725307562344510),(1072,900803498021822473),(1074,1121528810715447380),(1076,32039670540121858879045636),(1077,127243611915489679723798545),(1078,1535760461839237140),(1083,1153060606586691772),(1085,15237433991081509568537),(1089,12618036865012607426579),(1092,886458763938104537795170590758),(1094,123159664853065),(1098,1148557008368713906),(1102,9408979020803177095330),(1105,9298244481827028148372),(1112,4685968444013389733913),(1125,828762948898046100),(1138,38388006967746290587762736),(1146,77075810226508334890238102),(1150,983027757818548728225922727940),(1151,101166882300067),(1153,24763662384),(1155,31434764813864688064708633),(1159,136349240836228),(1161,130857387352233),(1163,11843278096073809510436),(1169,1035941177416278159),(1186,309517049676330112222436499502),(1199,1261038133911388179),(1205,93096733982835395772456980),(1207,10330568516986596392967),(1211,1396149973305188390),(1218,12618036868861838114889),(1219,12618036870511105556559),(1221,34155733495824480477544465),(1222,855785096552554646),(1223,1720444885033271358),(1224,1540282755446382614),(1227,3468379737509561810952),(1228,11363577188362718978073),(1229,11363577188362450542617),(1230,3383639),(1231,2810185),(1232,3383607),(1233,2547993),(1234,2287643992258225815572),(1236,3416445),(1237,270242367599198216),(1240,14093884496544566927422),(1241,140754468946161),(1242,2810137),(1244,1860056471401062422),(1245,14093884496543895789647),(1246,1540282755446104086),(1247,140204713124076),(1249,3383679),(1250,84122774044756),(1251,11363464594523139842073),(1252,1387154318519672857),(1253,309519165997544756919495245870),(1254,10268344392),(1255,5637734424),(1256,75566202618110426616389815),(1257,262474421489161483201370275844),(1259,6443040792),(1261,34155733495842073737371668),(1262,563017030878797872),(1266,210562987049040),(1267,1544781406935744532),(1269,13245226163519336554518),(1270,38386604889072259125649433),(1271,1148519072331514006),(1272,1148519072331612310),(1273,3416405),(1274,139104396001476),(1275,55617155427792797825417240),(1277,14020088513050473570349),(1278,115465033918161135642271766),(1279,16912228436),(1283,10920981438528873611272),(1285,314470925970277392872976605222),(1286,571987392601653286),(1287,16912449633),(1288,11363577185613537116185),(1289,8276134276314787336632057165553712),(1290,33853944816841031409844268),(1292,140754468872380),(1293,131951059410985),(1294,226505905651792),(1295,262470492037476332793191841836),(1296,139103388934313),(1297,38387195238940657974698025),(1299,1040432681274720391),(1300,1144046262788087982),(1301,3416373),(1303,1153060609002676412),(1306,25692699239112873404039188),(1308,101717107875892),(1309,1148522920622260386),(1310,3137857),(1312,140204713124024),(1313,140754199945385),(1315,3383655),(1316,1720444883154198590),(1317,1139543212849635536),(1318,1139532766213980314),(1319,2287643984011888607240),(1320,1531270607113969684),(1321,1144045712428294318),(1322,4686036006804967112752),(1325,11364329324686472552473),(1326,3210012724991399206937),(1327,3121461),(1328,3991977687542609296293890848427492571015880708),(1329,140754199961769),(1330,139646433468513),(1331,279253416688271382),(1332,1121498017678393368),(1334,1396185707164614694),(1335,571990141716283430),(1338,3837202016899514548232),(1339,1134975281522745365),(1340,1017933926403367090),(1341,1144051209650290712),(1342,138546787393621),(1343,67102209108169743096004750),(1344,3579091736498750930966),(1345,2271904730338006202848682145497134),(1346,262463237744567271133242507268),(1347,175930249445405),(1348,1121496369216421942),(1349,1724930340168548422),(1351,3449161),(1352,31435650401713008532832264),(1353,1148557009912447198),(1356,123315045764138898188501058),(1358,2150190453584585897409895756611588),(1359,92365486989352),(1360,1135039062660972740),(1362,83571273113624),(1363,1139514621721690274),(1364,3449129),(1365,2535563669437339004807910449528836),(1368,515044718053547153251739172996),(1370,1387141674270367780),(1371,828762948898160788),(1373,1481731012152557588),(1378,83569393967128),(1379,139103389196489),(1380,139103389196452),(1382,11363577184513824161817),(1383,100062068383798),(1384,1396149973036736550),(1385,152458630924802334858062705820768063848457),(1387,83571272818712),(1388,1126024165750956215),(1389,3514711),(1390,1400667318371532822),(1393,139105067212964),(1394,1396185707164639270),(1395,10957834394281592782856),(1396,9371909852130196578344),(1397,1139534965237235890),(1398,9445881522747591794850),(1399,1585329197751713865),(1400,1134990675491332120),(1401,11363757346091440709657),(1403,279256165802983444),(1404,1153054011731607725),(1405,113260906021007),(1407,123153691705429),(1408,8389402708),(1409,2810165),(1411,833265998501306502),(1412,1024097),(1413,1148555905367113890),(1414,28412966863738020437475350),(1415,28412966809694825110355993),(1416,15033409632),(1417,1441214007326769169),(1418,175925887311889),(1419,210015244632123),(1421,257515709381291302889053274120),(1425,34155733401264832295149588),(1426,1787965337157812228),(1427,1261048030589820948),(1428,1017933926738911410),(1429,3481897),(1431,277331515939624790701357154348),(1434,846777897297813668),(1435,126452226637909),(1436,3547433),(1438,828761849185075333),(1439,1040433780048076967),(1440,99136086609449551411879944),(1441,99136086609449551411879961),(1442,16912982191),(1443,124258237055125),(1447,139646433239125),(1449,1783483730447679532),(1450,9482775003198496850098),(1452,14610298737421724516418),(1454,1157565308677881968),(1455,1157562001888608368),(1456,13208364209916567248966),(1457,1040454673118060696),(1458,89464347903039054343880729),(1460,109955995115573),(1461,169876224376840),(1463,31433842382079911780335624),(1465,131948912320597),(1466,89464679944432381115809817),(1468,98962556756020),(1469,14508622639546173006970888),(1470,1860056471401062438),(1471,3481929),(1473,124825649627337670324174870),(1474,900799097895395409),(1475,1121500773102297238),(1476,139103388934308),(1477,109957673033800),(1480,9445872477612233072813),(1481,14093884496544566927454),(1482,1265559329550417942),(1483,3210116313280386637844),(1485,117653516034101),(1486,1261038134985170951),(1487,4685981958111276490793),(1490,3449113),(1491,2629913),(1493,279249566853939220),(1496,1261048031395127301),(1497,117654254436437),(1498,1153061709319880894),(1499,136905372737720),(1502,15503769766),(1503,1720444884831576111),(1504,900799093062967305),(1505,1153061709118447806),(1506,272378244514514778272773226518),(1507,127008760193063),(1508,896317493198864519),(1509,314470925933311840535187865622),(1510,314470321470415540720478142508),(1513,130857387352239),(1515,279807698323500495343442067494),(1517,1544748417559986184),(1518,855785096552529959),(1519,1153060609606951100),(1520,1080990362929848404),(1521,16644022357),(1522,127008760733831),(1523,124255820914821),(1524,1153061708313157822),(1525,1022420481855627428),(1526,24763678768),(1528,108202919607636519171989542),(1530,828762948898250902),(1531,572017632124321840),(1534,828762946816958503),(1535,1017928977191755954),(1536,279256163923705876),(1539,1080961229026295973),(1540,8855121781692070961176),(1542,10201768071),(1546,132506319429833),(1547,15973802182),(1548,1720444885033402430),(1549,77380661380303427791585442),(1550,93701196901639459355156502),(1551,138004548583588),(1553,9445881505701738938530),(1554,15384967400829514850324),(1558,14647012062339038109700),(1561,1069618581506773910340428619824),(1562,175929444237353),(1563,1657386792460812336),(1564,13577312602188096593959),(1565,3023129),(1567,61147003104704681136571173945312116802),(1568,9335070422577039343748),(1569,1396149973036507155),(1570,1153061709319692478),(1571,1396161518378606614),(1572,1080995314088083621),(1576,208924121587772),(1577,1148557009375576286),(1578,1153061709319749815),(1579,1148557009375445182),(1580,1139542110049312935),(1582,60450460408816211336028227),(1583,38387896287281850679541840),(1586,210015244607582),(1587,128453054316015210472013865),(1588,1071983720075550921),(1589,21476384830),(1590,99135754491495030974652441),(1591,1720444884026613847),(1592,108312969494662),(1594,14094897809208564785231),(1596,968378385771675814),(1598,1720444884026376251),(1600,65894390187793823386845316),(1601,1819512527466668073),(1602,1085494518957400239),(1604,981902380337037398),(1605,25703202876),(1606,140204712927415),(1607,1085494518957334694),(1608,176473294143496),(1610,139104395993252),(1612,77380587593332081292705954),(1613,1153060609002537147),(1614,633901773896662832675353378978),(1617,9408961006405741690977),(1619,122408425186410819356295234),(1620,119688342092277903713206338),(1622,76473819441644813566705826),(1623,1148536114828992690),(1624,1148557009912430780),(1625,1148557009912316094),(1626,2292169806060729590862042806558728),(1628,193520556818509),(1629,3579091732646768836616),(1631,279256165937201174),(1632,8523413684433464918150),(1633,3456759802610970293228846808983953707041439748),(1634,4685909891718528237593),(1635,3800308532600855928854),(1636,31435871618512959398289416),(1637,1860056473280561214),(1638,77380661420845722727334094),(1639,77380661434356521609445582),(1640,1720444885033402462),(1642,1144046262788169902),(1643,1396172513025081391),(1644,29319919473868719998050324),(1645,175925887344657),(1646,1121527164602957950),(1647,1148554810150936802),(1648,1711436586065690677),(1649,828762947890700311),(1650,92367366037544),(1653,1153054009718317232),(1655,131404995559591),(1656,13208377720165357969481),(1657,14093884491596093440062),(1659,76472896937790899244826756),(1661,132506319233197),(1662,1121527164602957921),(1665,15839584420),(1666,140204444623032),(1667,15839584452),(1668,15503507527),(1669,127006882062471),(1670,139104932995256),(1672,136905171460193),(1673,2150158270771006118239079124811820),(1675,4848067889464883355353859535077400),(1679,1035925232349929606),(1682,138553498501205),(1683,136903626752024),(1684,12617964804669589348377),(1685,137454457340082),(1686,1387141674270367764),(1687,124258304163973),(1688,140204444491960),(1690,12655038445049581330454),(1691,136904700715105),(1692,591805162583386717836973244550),(1693,77682819084261786960437417),(1695,1153061708514443439),(1698,4685968444013859700798),(1699,136894969708568),(1701,140754468749485),(1702,138550679609398),(1703,9445881521099398504670),(1705,9445881514501254799550),(1706,9445881516150522241214),(1707,1387155418031472669),(1708,1017921280006226052),(1709,1153061708514320574),(1711,1153045213558136992),(1712,9187325324955051303060),(1715,139646433468501),(1716,4611965271844411818006),(1718,1720444885033271351),(1719,15385134050509878386741),(1720,139104396001444),(1721,1017925679394881668),(1722,309517049491862665987245850668),(1723,9298240001318688718980),(1724,108207346826211459544408102),(1725,1396185707164639254),(1728,8523224525002509721750),(1730,1261048029516054545),(1731,1616862088905768998),(1732,14093884498192760496183),(1733,1148557009911980201),(1734,1153061707440586912),(1735,15503753380),(1737,279252317310787604),(1738,11437553330685045284889),(1739,1153061709319774398),(1741,950367285595668612),(1742,1157562001754292308),(1743,8523224525001905701000),(1746,139104395993276),(1747,17114833137),(1748,98967322140813),(1750,175930249560117),(1755,1144046262788145329),(1756,1720444885033271343),(1757,1139547611097129129),(1758,1062973768954380456),(1760,1139547611097104552),(1762,127006882062505),(1763,252559716987521837668862312452),(1764,132504910110884),(1766,9445872513896787853474),(1767,591805162583386717836973244549),(1772,8523413693230765883526),(1773,108202698242201285311119367),(1774,8781690611767021191318),(1775,3136225748696426758169),(1777,999917328870719671),(1778,1261030437329993745),(1780,139104396042404),(1784,139103388999853),(1785,1148554810352263394),(1786,77682819084264535739506857),(1787,139105000104161),(1790,314474553079782138635239276582),(1791,262460819745340580137078677510),(1794,111225344864159682557190192),(1795,3468379745757912309780),(1796,4169428084752130891798),(1797,1008926177124515936),(1799,262470492037476332790507159556),(1803,140754468831411),(1804,46183045341205),(1805,3556974613),(1806,824258249356419222),(1807,6247145584145743035067464222392326),(1808,129755526832261),(1809,76472896937790899244826759),(1810,12685050031),(1811,636377351706817655673439297705),(1812,1040455773166313607),(1813,119687567288493311217205314),(1814,75262642858011976906588310),(1817,11437373172956055117849),(1818,1062973770565222597),(1819,99135754491495030840434713),(1820,130857387704359),(1821,130857387704455),(1823,11437445230550093045801),(1824,14093884498193834369086),(1825,10330559516384411435016),(1827,138553498271829),(1828,2231322579062905063612209149960214),(1829,1010265462141191375150966882370),(1832,1153061709118447799),(1833,112163609419925),(1834,103374594950219900188172295),(1836,15089828501747556081668),(1838,8191336262859966857351),(1839,89464347903039054343864345),(1840,4685909891719534927894),(1843,1121520016099434630),(1844,1711436585125765173),(1847,13577312605488242360365),(1848,2150175605558665667850484832387116),(1849,16912228437),(1850,262474118076930293647676858374),(1853,12101532538946816909380),(1854,1819524075560099884),(1856,7748766872050630666602952947974206),(1857,815249950523097250),(1859,7261558255355645797758816974585919),(1861,13208422760010325221414),(1862,124826276857169123925016614),(1863,1022569908321486752808014635049),(1866,112163609419913),(1867,13577312602189103489072),(1868,8296352310013454361379438493581316),(1869,20605326109423714537717052575937216540),(1871,10920981455571303841800),(1872,1720444884832075831),(1874,123315045764141647437348930),(1880,1153061709319626942),(1882,128452537793668148296753200),(1884,105016045502636),(1887,63477898356985088577031112086896042078),(1888,1040455772025577607),(1890,227056332455986),(1892,1387137825308483604),(1893,89464532510089730620424200),(1894,83568588398613),(1895,14093884491595489198127),(1897,262470492295739760873408970758),(1898,140203907670214),(1901,104465954168995),(1904,140203907670182),(1907,15503769639),(1909,15502729255),(1911,1035947774888738918),(1912,1008889885857849365),(1915,98966247743509),(1916,132506319167657),(1925,981897982156013608),(1928,1139547611097268412),(1929,1153061709319471277),(1930,6957322111300870817965749740298334),(1932,3911169165218134999084),(1933,8892344068356550729860),(1934,1819512527668027438),(1935,8264952076524132671509),(1939,8855247886883912065045),(1943,88520954478620),(1945,103366375415977),(1946,127006747828393),(1947,4169292956418183430161),(1948,98964435804212),(1951,851279296895164548),(1953,6267479994787901047274306755829780),(1956,119860593524764),(1958,9445872513896116764834),(1963,76775645023117014453264534),(1964,10847144917140509089798),(1966,619027450555899340452879679642),(1969,1139548706112372898),(1971,15089819494548301324294),(1972,32039854985043498058162180),(1973,14093884496544566591535),(1975,83571273015320),(1976,76473819441644812828483746),(1979,8195039380925048233427537897537589),(1980,347130056145593598819703058001400890318870),(1981,14094753694022032130095),(1983,69823804974946435258982551),(1984,124258304303237),(1986,139105067212996),(1989,1315084628981489668),(1990,77077544414110445611589794),(1993,9372026980363782176934),(1994,127007083274373),(1995,136349643087893),(1997,127005875380399),(2000,981897982156275784),(2003,279256163923689480),(2004,16913465429),(2005,1017908634884292744),(2007,1117019159009239113),(2010,999903581216817175),(2011,1121520010662682648),(2012,9445854485203150176280),(2014,1135044010395533336),(2019,1144051203006267464),(2023,77380144848953566018568360),(2024,1062973768954421416),(2032,1153061709319430239),(2034,31433842382078812268691473),(2035,2576145827664243249198766473297964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe860d683a10ab5 0x12aa2adc4b7121d 0x10cc1df47b1877e 0x39046718b82877f) (w 0x20523e8c9c30b5a 0x1b0a40ac17d02ee 0x1ddc3ff46c380aa 0x2ec4661477799e2)) (q (w 0x994303852703f6 0x26c45248c7d1c82 0x1fbc1b683691886 0x21c4396871d0d9a) (w 0x7ee1a585911116 0x1efc2f085890f09 0x15b422785ad03f6 0x1e165f68e0483f7))) (q (q (w 0x140c3bb860318bd 0x16b43c2825d03f6 0x7ee2b6844f0696 0x1dde2a288150b51) (w 0x6400e8013121d 0xbb435e87849037 0x7ec3da8127047a 0x64009801d0ada)) (q (w 0x1f242b68f7883f7 0x1ed423c81070e46 0x18b433c8c550f86 0x7424885011136) (w 0x16441e180190026 0x5dc2a3423d89f2 0x333c1f9839502fa 0xf0c2eb889b0cf2)))) (q (q (q (w 0x11e6009889309f2 0x1f2423c85ad03f5 0x4c449823d0f5a 0x15920fdc019003a) (w 0x1f0a23cc17d02f2 0x28a435ec62d0942 0x1eb40fd84790b02 0x4c00e85d7047a)) (q (w 0x7ee44982050032 0x1c8c2c086bd1135 0xf0c23c85ab0cbe 0x226c635875c847b) (w 0x270c11e87c919e6 0x14bc3ca87890e62 0x64009801d03f6 0x1e1a0fdc893089e))) (q (q (w 0x13ac41f423d8b0a 0x1ed20fdc1fb112e 0x5ec00e834b18f2 0xd0c0bc80190026) (w 0x1494659877682f7 0x7fc2eb817b1136 0x206c1a1817d02ee 0xf0c442872303f6)) (q (w 0xbcc11e87b488f3 0x64009801d05d2 0x8f419f85f4847b 0x164410581ff10ce) (w 0x2c944ce88828417 0x125471580750e4e 0x13645408e090a2e 0x21c41a48107101a))))) (q (q (q (q (w 0x139c1ce844f1116 0x225c2c8856d0416 0x206c2fc889b0ce2 0x15342eb81fb0686) (w 0x3b6a11ec20508f2 0x218c11e87b505da 0x226c338820b079a 0x742eb85f9073a)) (q (w 0x164410280190026 0x15340fd881b0686 0x225a105c4790ada 0x5ec44d867108ae) (w 0x74009820b0f5a 0x7ec1a1881b0032 0x81423c854d0bae 0x5dc0ff877682f7))) (q (q (w 0x31f20bec5d702fa 0x175c15741fb869e 0xc25987ac83ff 0x64009801d10f2) (w 0x206c44b817b10ea 0x1b14161417b83fe 0x8165818d2883ff 0x1eb2105c6331999)) (q (w 0x5f443c8003095e 0x220400c8013003a 0x74009890f02f6 0x357c1de417b8032) (w 0x8f603f879282fb 0xabe0ce856b0f91 0x311219fc4af121d 0x1874531829b061a)))) (q (q (q (w 0x1e1c3ee86791486 0xdfc1c0836d04d2 0x5ec20083f507f6 0x3734659434f8c5a) (w 0x14bc3e484f9036e 0x12cc3c9844f0ada 0xfec19f8e0b0702 0x18b40bd840107ea)) (q (w 0x1a3c66641b78cf2 0x113c29784f91c2e 0xcfc70584b30f26 0x175c20083f507f6) (w 0x187433c872d0f7e 0x18b41c0817b06fe 0xd3c3978791036e 0xa146b441b7921e))) (q (q (w 0xfd41c08aa0869f 0x6dc0bd837b0bae 0xcfc22b8e0a836f 0x5ec20083f507f6) (w 0x1e64659890e867f 0x6dc1a18525067e 0x15b45fe8e8c836f 0xbb41ac87c919e6)) (q (w 0x1b0a19fc9c302f6 0x2d0c5b2813301aa 0x3cc03f89db0ae6 0x2a3c19f878704d2) (w 0x1e243c686d11672 0x1e5c227852f0f2a 0x13e42598e0b0f26 0xaec09384ab095e)))))) (q (q (q (q (q (w 0xfec1be840106e2 0x12440bd837f07ea 0xaba19fc1b70f36 0x2fdc5be8cf30b56) (w 0x270c0bd837d0702 0xabe1a5836d0e4e 0x3f4259823d0265 0x2e9415784f90956)) (q (w 0xdf4134836d0e56 0x1e6c1a5817b06fe 0x8f619f87b5036e 0xb1c099880507fd) (w 0x270c5d289b11ed6 0x1cac303828d1342 0xd2c1b681ff0e4e 0xb0c037855883ff))) (q (q (w 0x1c6c09988051886 0x149c7a442af974a 0x99412e82af0e56 0x13f4281879303fe) (w 0x12ac70580fd0966 0xdc439284f9095e 0xfd41fd837d0802 0x1e6c1a5817b06fe)) (q (w 0x8f419f87b5036e 0x16ac2b187c883ff 0xdf41c0865f19e6 0x2bbc705423d82f6) (w 0x12cc7d04359895e 0x8f43f8879106b2 0xcfc3da834b03fe 0x5ec1fa83fb0802)))) (q (q (q (w 0x6de48781b70f36 0xfd40db855b0f95 0x6de0bd840107f6 0x159c2b1824d0ba5) (w 0xe042eb8aa083ff 0x1fc721423d86f6 0x6dc3fc823c867f 0x5ec1fd83f50802)) (q (w 0x18d40518562847b 0x353c2df86110c66 0x181424d40a38d06 0xdc623383e886b3) (w 0x1eb21bfc4810c4d 0x1eb208cc1130232 0x2942042c0850112 0x27cc5158d5701d6))) (q (q (w 0xfd606986928113 0x81623d82051335 0x10820c4c0030311 0x260a003c00706d6) (w 0x1aea1b5c00309c6 0x341a1ffc0ff0e02 0x8ac00444018bda 0x167a004c1fd0442)) (q (w 0x1c340994467850a 0x150a23cc107156a 0xc9c34a44958b2e 0x9a42b987848937) (w 0x6941ce81e28a2f 0x13fc2218a8083c7 0x6b404c81328a4f 0x7f42e9409980de))))) (q (q (q (q (w 0x1bc02881328ab3 0x1860308cc080a3 0x9ba1d4c4270751 0x1a6c384810500d6) (w 0xda411b87030d6e 0x111474d406b86de 0x123c1c1896a84df 0x85410982a68ab7)) (q (w 0x167e2a08cdc8b0b 0x17d614280dd15ed 0x189e12b8ca70e05 0xeae64083ab0029) (w 0x177e6a285df17ed 0x127231ac6650d19 0x41c4ce887b178e 0x1a4e1a588e48d1f))) (q (q (w 0x2302105c3fd0415 0xc64788469596f2 0xf245148ddc8d77 0x1e8c44446bd894e) (w 0x1f3c46846c38e42 0x1a5634a88c5095e 0x15142a3841708a1 0x2fa467e44518326)) (q (w 0x1c2626983148d8b 0x196c3f986c30fd9 0x1594032817c8d87 0x1c6e25c8541182e) (w 0x158c2b28065160d 0x1dde2328cea8e4b 0x1e1e03a806f1649 0x1e4e76a88330779)))) (q (q (q (w 0x3a023cdc987143d 0x1ed62d68a471386 0x1f0e32785ed0c99 0x1f2630d82d70955) (w 0x314a3e5c4170c91 0x38a23e7c5c50a42 0x32a4214480d8a82 0x13d631684f49037)) (q (w 0x16b4361860317ad 0x9442e9483f8696 0x219e1a5836c84a3 0xe52437c5411441) (w 0x20e2438c03f0832 0x1c1a439c8b705ee 0x141c43ace7d0822 0x31bc668865b0c7e))) (q (q (w 0x1c2c38a89c30fca 0x3841fa487f8c4a 0xd402b879687eb 0x14040b94881817e) (w 0xc14111815e82e7 0x125c304805282bf 0x14e523899d093a 0x25fa304c3b31d81)) (q (w 0x6542a2822f09aa 0x122453c48858a82 0x28ec1288564910f 0xa3c4e882b305a2) (w 0xacc16980cc9113 0x305444440cd851e 0x10e4182801f077a 0xa3c2a0856705c6))))))) (q (q (q (q (q (q (w 0x184c100801d002e 0x122406380c3090e 0xc1416882b29113 0xeb400f42b3851e) (w 0x105c1ca83ad8b52 0xcdc15585470a8a 0x442a089d1131a 0x31c24386130402)) (q (w 0x22242b2488b8912 0x1504061888b0566 0x7c60a83bc8567 0xb8c21c8a290242) (w 0x18dc00b85670aca 0xacc30e8b0b0622 0x81c00e8541051e 0x105c1d648898402))) (q (q (w 0xab45a385470a8a 0x222406680bf131a 0x18c418586370622 0x804159861d062a) (w 0x24e2066c28f0a82 0x135444282b397c6 0x6546f88545045e 0x742a081c1041e)) (q (w 0x16641284315819a 0x83c156866b0a8a 0x1ad417182df0c3a 0x7414780bf0186) (w 0x15942b38439019a 0xada061c541062a 0xab60ca8545045e 0xab4107811d0d69)))) (q (q (q (w 0x150400e80cd0186 0x2d1c59e40c3851e 0x2ffa066c1991f02 0xff415b820f0916) (w 0x15141de8b470b32 0xc5600781991f02 0x174c5538cad0f85 0x159403183b70d6a)) (q (w 0x37c414781c50ace 0xc3d643ad8a82 0xeb606183ad0f2e 0x5dc0bd8de9111d) (w 0x159a26ac897076f 0x7045e985cf077a 0x3e045a382b7154e 0x15041d6800f0332))) (q (q (w 0xcdc10743ad851e 0xe4c15682b70b52 0xc542a38545168e 0x7141be81991f02) (w 0x15942b18bd302f2 0x5e6061828f0a82 0x28ec2698aa71eb9 0xeb444a862d0b9a)) (q (w 0x5e414785411be2 0x31c43048394862b 0x16a455085450332 0x2c2c30e848b07ee) (w 0xc54061828f0a82 0xdea18ac1790b7e 0x151c0218b470c12 0xa3c2a08195055a))))) (q (q (q (q (w 0xb9c26243ad8186 0x7142b38bc905d2 0x1f0e14785410c12 0x22162f68717121d) (w 0xfec1bd81ff0a86 0x30c2a087c306fa 0xc561d6831502f2 0x3e0406682e90989)) (q (w 0xa3c2a0831503a2 0xdf47c083bc819b 0x173c35a856700c6 0xa3c2a080cd0382) (w 0x224a066c1790186 0x223c2a285ed0e2e 0x5e4066817702f6 0x8f43ce40cd8a82))) (q (q (w 0xc561dc8ec082f3 0x5419b85c10b51 0x31c41c982b70a8a 0xfee2a0837b0086) (w 0x6640db88850f39 0x2ca41fd85470a86 0x16040e083ad041e 0x30c14785670ac6)) (q (w 0x6de2a080cd062a 0x70464786450b51 0x2ca4242820f0c3a 0x2d1c1c982b7002a) (w 0xdf40cc85470a8a 0xc54061828f075a 0x6dc1da83af0a82 0x20546b940c3819a)))) (q (q (q (w 0xebc061801302ee 0x30e2a080cd036e 0x2baa066c17b111d 0x9a42c341b7890a) (w 0x1fc3ab8c34875b 0x65419c82b6875f 0x18e41fe85d287f7 0x22a474f89468c8b)) (q (w 0x20a4001882a8eaf 0x229c00188a88f3b 0x19b433384f48f87 0x15ac1dc848a8cdb) (w 0x150444a82e30cda 0x1684681456b838a 0x2216316864e8cdb 0x221479f82271f19))) (q (q (w 0x168406185410cda 0x15ae00d856b052a 0x15042b580630acd 0x19ac171456b838a) (w 0x20044aa466d8c3a 0x342c0bc48859156 0xee41d984c49113 0x222e278884e898b)) (q (w 0x2162447c92d1296 0x24dc4bd889189e2 0x18541658bc2912b 0x337c24586210cda) (w 0x7142a084c50d02 0x5e444480630772 0x22241d983b90982 0x1d0c5e442cb82f2)))))) (q (q (q (q (q (w 0xece03181c505de 0x3342b58fa91271 0x5e444482cb0766 0xee63fe89388597) (w 0x106620d84191a0d 0x30245a0874b0ef5 0x106e413883510c2 0x207420d8c490165)) (q (w 0x81c31c441b8b56 0xa5418944c59452 0x15ae06e81348627 0x18561f983f70a51) (w 0x1d0e32b83631649 0x15040c88b471145 0x5ec0d742f185e2 0xb0c7ac82c482f7))) (q (q (w 0x1d2e33e84f4835f 0xcac1b382190c7d 0x1dee436848e8433 0x11ec0838add058d) (w 0x15262a480cc8ffb 0x29208cc11b0231 0x5ec2a840a582d6 0x1b7e2b886de8aa3)) (q (w 0x149a209c4170825 0x91447e45278732 0x21861338fe4848b 0x5ba077c26701dd) (w 0x7e412d416f8812 0x78e2b881e284b7 0x2622c0c5811931 0x96c13140998206)))) (q (q (q (w 0x20e407288d084b7 0xdf406282da84c7 0x3d5c0de80d70c12 0xdf606685411b8a) (w 0x21b614b8f9502f1 0x17ec2b282430f5d 0x22261958cda8487 0xeea44cc01502f1)) (q (w 0xeee2a08f350322 0x1d2a0c4c18910bd 0x40c7b345118a22 0x257a44dc1350266) (w 0x1d403783611ece 0x4843d848a39136 0xccc4e347b1802e 0xc0c18082c29177))) (q (q (w 0xd2c6458ea08603 0x64401d82428607 0x340c2a085630332 0xea424c403b9a0e) (w 0x24a2121c1071a52 0x4c21d4c0030a16 0x83a24cc07301c6 0x186630c82951df2)) (q (w 0x22f623d89e70f05 0x24a449d856d0171 0x298c25c89650eea 0x20e408388eb078a) (w 0x14ac44b8971097a 0x35ea1e2c94b116e 0x225e468826302aa 0x24a44b8856d0181))))) (q (q (q (q (w 0x11441dd88968183 0x34c447589830a82 0x175c0608965026e 0x20e445b891112e2) (w 0xf1449d84bd0972 0xf3c09843c59296 0x20e45218263117a 0x11ec3c187790da2)) (q (w 0x25ea1e7c9291276 0x39221e2c3c5176e 0x23aa249c34b0926 0x11447bf83bb112e) (w 0x24ec06089650a82 0x22dc48889710256 0x14ac3ba83c501fa 0x188434089830d16))) (q (q (w 0x12bc25c8fbd1296 0xa143e98cbe8183 0x21cc08382f311a2 0xbb447584af1296) (w 0x23ac1a588b70182 0xf1645b80c105da 0xd2430783231e31 0x38cc60e899b068a)) (q (w 0xf3c0a9871f0e26 0x98c05c85190972 0xbdc488897108f6 0x41c17988d1050a) (w 0x23ac257894b10e6 0x1a0445b80c105da 0x30649d83c51306 0x281a051c5190145)))) (q (q (q (w 0x3b545de897b033a 0x1fc23d8d29072e 0x1b1c4ce85c712ca 0x54e49d86cd1656) (w 0xb0c3068d091a51 0x1b1c0ce89a1133a 0x1fc0838133149e 0x3041a585c712ca)) (q (w 0x54c09942639072 0x41c03f82631306 0x54e25e80c11072 0x75a131c5cd1615) (w 0x694134883f0b12 0x29b438e856f0b5a 0x16b42b786c30c0e 0xf161a581a503af))) (q (q (w 0x24a40a984af1295 0x303446541538972 0x3f45fa82df0392 0x4c21e7c0c3051e) (w 0x1e0c4ce86c714ee 0xba40618965079e 0x54c47581cb0d2a 0x20e4060892900fe)) (q (w 0x12bc4a5847b097a 0x26d419f41539276 0x3b4a19fc47b0f06 0x261463684c90846) (w 0x27cc4ce8b7f091e 0x11ec36486c70d9a 0x1b7a1e7c39d0ae2 0x3b4a211c47b1576)))))))) (q (q (q (q (q (q (q (w 0x4d2307c5050a0e 0xcfc0808105079e 0x30403f897112ca 0x20e407284af1296) (w 0x21721e7c93b097a 0xe0c6c7817f09ee 0x4d436489f3091e 0x304494807f079e)) (q (w 0x394257894b08f6 0x24ec0a984bd1072 0x54e3408e508183 0x3021e7c3bd03fd) (w 0xfdc24540c18972 0x185c6cd8aa10022 0x6f41f1879e8eeb 0x1b443ca817287c7))) (q (q (w 0x3044bf47838d8e 0x35da3e9cd250f3f 0x7fc66083f3001e 0x73c508483f8a82) (w 0x1de436887150262 0x41c0728991161a 0x3302098c28508f6 0xe3c1b84873877a)) (q (w 0x19fc2df86c486e3 0x18cc28f86728d8b 0x25942fc8928912f 0x2e5c1eb8e06917b) (w 0x38ac35048bf82aa 0x1e7e3cf89589187 0x1162462c7d31275 0x209222cc4dd09da)))) (q (q (q (w 0x209672584ff09f6 0x16c62d881a10aad 0x32fa337c5010cdd 0x2092463c31f0516) (w 0x6a440fc791103e 0x9741b68a670e5e 0x207c39741a9820e 0x41c05a481f820e)) (q (w 0x26743f382c2816b 0x7cc6c742c39342 0x397c0ce817f177a 0x1fc5478aa903b6) (w 0x1f9e1cb81fe83e7 0x1a564608f390d29 0x1c9c397879102e5 0x18344f5833482e7))) (q (q (w 0x3302460c1e30c16 0xda202dc05b17ca 0x9043c948c98696 0x134c064861c919b) (w 0x20040f987bc89a7 0x9a42278d110b56 0x129c6e248d18ae6 0xe6454844a78e82)) (q (w 0x63413643998886 0x24c01c8e2084db 0x367c13b822507be 0x2c40c6826d03ce) (w 0x24e0de8dc500c6 0x2c61078b0b15b1 0x9b625585610ced 0xf4213bc4430a5d))))) (q (q (q (q (w 0xc045a943d18a5a 0x4b66218787025a 0x248a180c695119d 0xc9404e43df8876) (w 0x322204ec0eb050a 0x33ea28ac50d0a2a 0x18cc33945618a82 0x14044de8cbe8cef)) (q (w 0x41c1ed46959a6a 0x10b42ec8b2e8e83 0x263c32d836719c2 0x1c544e187290fca) (w 0x35a2ecc70b1456 0x6f416d8d810126 0x35e06183008127 0x3f42023c0471725))) (q (q (w 0x1c342b545f18be2 0x1c84623470d9176 0x4a40908178919f 0xc043a68e188243) (w 0x16402b82e08253 0x1d3664e830080af 0x1dea1d5c3ab0955 0x5c73348d388f6)) (q (w 0x235e275884491ab 0x23be6708a5f054d 0x26ca478c29b036d 0x236a47cc86f1ee2) (w 0x12cc17248fd959e 0x237c25782e49203 0x1c942ff490591fa 0x243e0228f1a9217)))) (q (q (q (w 0x36f2485c5371215 0x16a41ca85450332 0x70c1de83f31542 0x1ebc2b2856303fa) (w 0x18c0b141c38a82 0x28a41288e6704a6 0x24146a649118872 0x2a2c668490591b6)) (q (w 0x3cd471383ba9247 0x1acc1b749358a82 0x1dcc26682a08d67 0x10143f987ed0e2a) (w 0x235e46b88ea899b 0x189c50f844319b1 0xc6c4cc495384ae 0x3b2427084d712a6))) (q (q (w 0x1b243678a2b0e5e 0x254e03f80e5026a 0xfb612b8f1d07d9 0x17cc47f861907c5) (w 0x150464282ed14c6 0x71413e8d0a87c7 0xa5c24d8c710686 0x5fc06183010506)) (q (w 0x36b4665872684fb 0xdec08e82dd0686 0x24f4312827d144e 0x187c2a18545008a) (w 0x33f46f985ab0bda 0x30c18084e30a82 0x1804022803284fb 0xf8c2f8854507ca)))))) (q (q (q (q (q (w 0xce2a08cfd0186 0x13021f2c887003d 0xdec1c880151652 0x16642cb820f07ca) (w 0x1704642852b0066 0xce095854119fa 0xcc30483150981 0x9f409585410a56)) (q (w 0x270c202892c8067 0x18945948ce10fb2 0x166449e8015041e 0x341c6ac84950b12) (w 0x32146f985ab0066 0x150467e83e30b82 0xce061830109c6 0x13341f2c4eb109d))) (q (q (w 0x31c40bf893d062a 0x16641cb85430a8a 0xa54166820f177a 0x9f43108033052e) (w 0xc9c6428df30b56 0xc04271854119fa 0xce27188790186 0x138c13ec08d1051)) (q (w 0x213a019c8c50066 0x9a4359449b89ee 0x229c49b8919089e 0x1a3431044cd8722) (w 0x342c26082ef0766 0x1a321d9c0330a56 0x44c31082dd0cce 0x150467e852b05de)))) (q (q (q (w 0xecc0bc84c1052e 0x4da089c0330a56 0x187c33b41379efe 0xece1ae89ef0a3e) (w 0x122631984891a55 0x2c40cd80c71c59 0x341c6c785a51476 0x574244801f071e)) (q (w 0xa5c06185410482 0x17c62d48dbc8913 0x159c21e843f14fd 0x1dd435a83dd0ba6) (w 0x150467e80c70196 0x1a345318621052e 0x31e061852b0066 0x8040ff83f30be1))) (q (q (w 0x31c30e8639098a 0xa5c2a08cfd0186 0x14ac019868d14c6 0x7fc1ee8aa0818f) (w 0x122406383fd07ee 0x1504089860902f2 0x12aa063c033019a 0x174c3368669028a)) (q (w 0x1ad430e8d7707e6 0x4840bc8297090e 0x33f406384b3062a 0x19ca063c0330a82) (w 0x128c24f82dd0c3e 0x2c45858a3b0c36 0x24da065c54102ba 0x5164bd811389c6))))) (q (q (q (q (w 0x138c4ee86251279 0x22dc4688928893f 0x5140d9849f0be7 0x94c1cb80b30836) (w 0x32c2e981ff1b6e 0x10640668cfd096e 0x150429583f3082a 0x341c2d285890066)) (q (w 0xe4c6c78193006e 0x10660618301018e 0x16940ff848b0161 0x159c0e083931a0e) (w 0x150400783f3077a 0x10641fb8033019a 0x9b21dec0c70022 0x56426083b3090a))) (q (q (w 0x147c05b863302ce 0x105400a85d306ba 0x150467e852b087e 0x56621a8474816f) (w 0x33f40ac80b70165 0x231205bc52b0a82 0x138c266426d954a 0x51413685f3064e)) (q (w 0x15142c48cfd0b56 0x2a8463880390856 0x440198541077a 0x30c18080c7001e) (w 0x2314271808c84db 0x574058426d84da 0x138c4538269093e 0x231468381970b12)))) (q (q (q (w 0xe4469781450eea 0x31c1368f950966 0xc042a08033019a 0x2e6c35940338186) (w 0x379461d85e6818f 0x31a0a2c26908aa 0xc2442740c784d2 0x9b639886d10e2a)) (q (w 0x21a4566806d16d5 0x9b43b6848f0c1a 0x31c22684471ed2 0x2d8c6778015098e) (w 0x39401183c30a56 0x2742063c5ab125a 0x1acc31883550632 0x110422e820f0ba6))) (q (q (w 0x31c2b383e90382 0x9a407281451012 0x12cc3e1879d125a 0x5fc0cb80370b12) (w 0x16ac1c88d2f1a0e 0x2b1c03883b719fa 0x30c18085410066 0x2cc034849a818f)) (q (w 0x13f4208875484db 0x9b4404898b028a 0x2e240bf8da90442 0x10fc0a6820f0422) (w 0x174c66a841f087a 0x2534072811d0d6a 0x1f0c3ce892d11ee 0xedc31d85ab0a82))))))) (q (q (q (q (q (q (w 0xa5c061830100e2 0x31c0bc84890966 0x182401983b719fa 0x29041be40c78a82) (w 0xcc06382ed1f2a 0x4dc25386bc818f 0x150417681bd1b8a 0x51667786bc826f)) (q (w 0x190469584a30591 0x31c42a28b89029b 0x14ac26083150c42 0x4dc0618cf70022) (w 0x532136c5410066 0x1f241368d070b46 0x159c0ff83f3087a 0x14ac31084c1028a))) (q (q (w 0x4dc019854119fa 0x53621786b2828b 0x2de05b81b3170a 0x16246d48037180e) (w 0x33f42d58d071b1e 0xcc09b80c319ee 0x9fc05b426d8a82 0xfc2a28b890b12)) (q (w 0x121c1368c710072 0x12ac67b861f0c26 0x70416983f3087a 0x33f42d5856703fe) (w 0x51406181370066 0xf1a01fc541062a 0x540db82cf0c3e 0x7f46de85a119ee)))) (q (q (q (w 0xed46778a2904a2 0xcc2a08cfd007e 0xfe0a280c3026e 0x1f0c3ce88d11235) (w 0x168c1138cb0816f 0xfc0a2c0cb1712 0x15040638137016e 0x30c0198071076e)) (q (w 0xedc2a08144807f 0x24944a988b2816f 0x30c1808909026e 0x24dc05b897d0966) (w 0x1d6c01f8947106a 0x241401980c300e2 0x174c0cb85da807f 0x45c16483c91712))) (q (q (w 0xbbc25f8a41026e 0x150467e80c3007e 0xcc3b389050066 0x3c42019c9050186) (w 0xfe0618dbb0122 0x24dc403826b1231 0x3c1e74091914e 0x2a84115819b07e6)) (q (w 0x2de2a08d071b1e 0x33842b981f30fbd 0x24744ac862504d2 0x256c4558955105a) (w 0x189447740c7895e 0x51631289dc822f 0x162418084b7018d 0x31e0618d070966))))) (q (q (q (q (w 0x15cc05983411015 0x24bc48e841501ca 0x12bc4558955105a 0x83c7cd8bd304a6) (w 0x54317848515b2 0x12dc06685410b42 0xdc2598da90602 0x30c683822b0336)) (q (w 0x65e1da83971b1e 0xf8430d84a905c5 0x194c0ae80b11476 0x3342a08197018e) (w 0x31e6838d8f0456 0x202c072857310c1 0x2554416892f123a 0x10fc05984af1156))) (q (q (w 0x301c06581ff19aa 0x31c2b385630382 0x8ac0cd80370966 0x341c6c7817f1b52) (w 0x33406183010a82 0xe4c00a4037896e 0x15cc5738b74818f 0x20b448e826900fe)) (q (w 0xe5c25788ab12aa 0x31a42b28563033a 0xdc1c184b70a82 0x11f413788848197) (w 0x224612848f064e 0x39447d874913e6 0x2264aa88ab0ae6 0xe5c2b3819d0de9)))) (q (q (q (w 0x7cc3de808907aa 0x9a4072807f0ae6 0x2554416892f123a 0x150425784b31156) (w 0xdc1c180cb0b56 0xc0424884b70eb6 0xde48280330186 0x1624044c60719c1)) (q (w 0x1c543f185450546 0x1dec3b6876b02fe 0xc9c072847b091e 0x188429c81628197) (w 0x65e16682d705aa 0x80424586390c3a 0x10dc1ca85f10022 0x2dc1f983fd0876))) (q (q (w 0x158c06184b91cce 0x2c442a08565038a 0x89e0608958838b 0x34aa136c4391ccd) (w 0x44322848b032e 0x10fc2f88d770402 0x7041f983fd087a 0x30c2a0856703fe)) (q (w 0x105c2f841978972 0x65c51481fd1b7a 0x30c2a084b9016e 0x36f42c489dc832f) (w 0xc042a08a2903fa 0x18944aa88ab04d2 0x24ba0e0c22712b6 0x2a84137c3830196)))))) (q (q (q (q (q (w 0x20b40e081ff07e6 0x89c2a081c5032e 0x9ba0cbc0c30602 0x89c06183010a82) (w 0x2c4008848a8383 0x2a84115819b07ee 0x30c2a08d071b1e 0x20b40e0815d019a)) (q (w 0xfdc16540b1832e 0x9b400b800f1aee 0x12e42a08cdf0482 0x71628686768383) (w 0x4d2136c0151aed 0x76437b86cf0252 0x2462137c07f0ae6 0x9be180826f0196))) (q (q (w 0x24dc793832711a5 0x32c453427f8602 0x30d2065c30104de 0x2b5c2b98269122e) (w 0x9fc06589d7103a 0x150c2a2838302fe 0x3343398b0b0b4a 0x9b428c86810972)) (q (w 0x159c0ce82d1038a 0x12e469886810382 0x65c120815d0162 0xcc11380370a82) (w 0xf52058c9050186 0x1bc43a487571dd6 0x22a42b9807f0b06 0x2c2c0a940cb928e)))) (q (q (q (w 0x2a8405b85a502ba 0x246c06583831a0e 0x24fc19384b9125a 0xc042a080b11056) (w 0x241401b80cd0186 0x232058c033044e 0x89c05884bd15fe 0x24fa058c9050066)) (q (w 0x12f404680b78006 0xe0c5cd80ca82bb 0x126a065c91b125a 0x1fc0658d8f02fe) (w 0x20ac49f84b91236 0x2c40ae80711152 0xcc0618301006e 0x77c01f4037920a))) (q (q (w 0x1c3c78f403f8186 0x33843f28715054e 0x256c49783270c4a 0x18dc4e840b18602) (w 0x217c77b81168197 0x45e2788301064e 0x229c48c807f09ed 0x12f408b884d1052)) (q (w 0x5dc0bf80b10972 0x341c6c785890b32 0x32146f980c30602 0x2c601f82270a82) (w 0x45e2a2890f1f9d 0x12bc29b85ef0e35 0xb44065415d8d16 0xcf421e8567002a))))) (q (q (q (q (w 0x150429d871b02fa 0x592065c00f0186 0x170421d856505a6 0x18dc18880c70eca) (w 0x2ef2063c5410e12 0x122c16883fd1cce 0xcf40638d2b062e 0x2edc01f80cb0a66)) (q (w 0xe540078011052a 0x83c384815d0b2e 0x30c34581170b32 0x12bc25c8723190a) (w 0x89c0588b110a82 0xcc4828037007e 0x24c304886c8067 0x244c1f180cd026e))) (q (q (w 0x1504482803305da 0xde65382bc8067 0x1c1201fc6f90e85 0x22415140938656) (w 0x2134001884e8113 0x30e259891c8163 0x31e6f985bf17d1 0x1c649480711235)) (q (w 0x32e6d68a3d131d 0x253208bc0031ce5 0xa343a241378312 0x1264694842707ae) (w 0x1b444ce868f12de 0x554247876d0ec6 0x11ec15d86970a9a 0xdac4ad415d820e)))) (q (q (q (w 0x5f6142836482ef 0x23c20cbc3951ab1 0xfcc71141c18022 0x150451485d31982) (w 0x77e34285b4838b 0x4dc5a784af12b5 0x34ec01c869e826f 0x150452183bb1e6a)) (q (w 0x9be27d840284db 0x151209bc1371279 0xcb41d7427f8bda 0x1c14412806a851b) (w 0xa84628836f0426 0x26a436787910e4e 0x1c6438f89a11456 0x1ae19380e101a6))) (q (q (w 0xd64382873319c1 0x13fc4d4899d18a2 0x265c36486c70426 0x15409984791356) (w 0x1ac1628dc7009a 0xc9c52e8349068a 0xa1408382bb0d2e 0x72c42e80e101a6)) (q (w 0x406e854d0066 0x34a2026c12b053a 0x1b9c0d7805514b6 0x72c2a689710d6e) (w 0x28ac095829d0002 0xa14162899d0d92 0x268471983450692 0xcc083812f0d8e))))))))) (q (q (q (q (q (q (q (q (w 0x28ac39783d302fa 0x13409786c90d9e 0x2092026c033020e 0xd1449b89330e0a) (w 0xaec34b83690692 0x1b443ca86cf0e5e 0xcc083812f022e 0x1c141a481a880d7)) (q (w 0x5f615d8697104a 0xcb418f885910aa 0x1e541798d0500d6 0xcc083812f0da2) (w 0x1a74132811280d7 0xcc083806b0656 0x24da035c2f31a0a 0xbcc682812b01b2))) (q (q (w 0xd82089c30101b3 0x1e4441284e7000e 0x2d401289a1133a 0xdbc4d587270e5e) (w 0x7dc195811304ca 0x72c15d86970a9a 0x5f2003c033020e 0x2d440f8791068a)) (q (w 0x9615d86970e5e 0x20a05ac345118d 0x208c1b480e9025a 0x9415d86970352) (w 0x1b440998e55100a 0x1e244ce87950e42 0x9608380b502fa 0x941a481b10f8d)))) (q (q (q (w 0x267409988051caa 0x1e543c487210da2 0x2d415d869702fa 0x13c442a4025820e) (w 0x72c00380251266 0x1ac06c854d0066 0xc046c588c50602 0x24d2003c137009a)) (q (w 0x1272012c54108a2 0x20a2026c10b073e 0x322c6c4406b85ee 0xd2c193868b125e) (w 0x36425e868c81b3 0x20a431d80331a8e 0x36603586210ca6 0x2bea074c06b0c41))) (q (q (w 0x134c0b2816102ce 0x18d43338663138a 0x150468884510482 0x341425b829d0576) (w 0x3a4340892f0c76 0x20a401980d9026e 0x134c0b2411380d6 0x199c33189c500be)) (q (w 0x11445de8dd90c6a 0xcc15d85411a22 0x12dc340892f1a0a 0x18ec14e8113097e) (w 0x20a406c813701d2 0xbc401240d980d6 0x290c31d806b1052 0x36418089cf0786))))) (q (q (q (q (w 0x113c69b8d4481b3 0x351c28080330696 0x246449b8137125e 0x12fc686835b097a) (w 0x1ac06c88291276 0x12f45db883480d7 0x12f441540d985e6 0x141c3f58d6c81d3)) (q (w 0x1d6429f85931ade 0x1894089c5750f56 0x20d405c80a3026e 0x1a5c2a684bd1062) (w 0xc042c881cb0576 0x1ac23d803301b2 0x44c05c40a381d2 0x72c15d86970a9a))) (q (q (w 0x189423d803312a2 0x255417b8d05026e 0xc0425f82f08173 0x20b44aa893f0172) (w 0x28e31d806b0146 0x58408a81110479 0x198c26984f11e5e 0x167c01286670cca)) (q (w 0xcc15d854108a2 0x194c41682f700d6 0x175c31d8fb90d1a 0x12f440b40a38146) (w 0x28c7db806a8173 0xbcc0128a428147 0x1e7425e893e81b3 0x1ac05182270006)))) (q (q (q (w 0x28c271806a8147 0x44631d888e81d3 0xc03387530109 0x2c40758d92810b) (w 0xd2c0428301050a 0xbdc1ad8033026e 0x21603580e9118a 0xc02074c3231fcd)) (q (w 0x1e7457840d981b2 0x21603580a3010a 0x1aa051c9c31d41 0x12bc416406b958a) (w 0x32ca035c08500d6 0x44e28d81b7061a 0x4b631882991a55 0x1ae04284b700d5))) (q (q (w 0x20a2042c0b7125d 0x2cba05bc8391ede 0x1e720beca8303e2 0x2de41680b7095e) (w 0x354a0d4c5d30f5d 0x5445de41b18b96 0x2c4411341519cba 0x73614281cc83e3)) (q (w 0x1324208842d02f9 0x24fa0becd6d0cb6 0x2c4411380fb096e 0x5f467041f7816e) (w 0x7343f287f318a2 0xc9c15d86970c4a 0x2dc25e81f682fb 0x7361038e5c816f)))))) (q (q (q (q (q (w 0xaec12085cf0389 0x2a9405b41c58066 0x84e25f8d3883ef 0x363a0bec34b02f9) (w 0x6540cb423d872a 0x35da0cbc54100d6 0xbd431083950802 0x1ac11e81970336)) (q (w 0x2dc68885410c76 0x17347418b54832f 0x58409f8d60847b 0x1c2469583110616) (w 0x18542e1820f0522 0x1884245823d0d1a 0x14ac035819b05ea 0x2dc68885410b22))) (q (q (w 0x19a40a8413f87ee 0x122c69586390cd6 0x4fc10081950536 0x2dc68880330576) (w 0x4561fb8115002e 0x45409fc6a31b1d 0xcc15d8d39032e 0x15040fb863b00d6)) (q (w 0x7dc25f80b71a22 0x4540078212822b 0xcc15d85411a22 0x4560fb80b700d6) (w 0xcc15d8d3919bd 0x58631d817c82a3 0x2dc55284b70229 0x33dc3e58c40822b)))) (q (q (q (w 0x18b433c8a4105ea 0x12fc0a888c5001e 0x12dc08a806b0a82 0x17347a682f882a3) (w 0x344431686791482 0xcc15d81511072 0x4542c880b700d6 0x145c1ee882682a3)) (q (w 0xaac62c8d8f177a 0xd2c1c488350c9a 0x45441c881d026e 0x2dc68885ab0a82) (w 0xcc15d862105f2 0x18c468b417d80d6 0x34442c8817d0c5e 0x188417c8df1016e))) (q (q (w 0x20e403580330576 0x21da0bec541022a 0x16845648d070556 0xaec31082f902fa) (w 0x45441c806b0066 0x12cc3ce417d8a82 0x20d41a58517104e 0x45441c817d0d0a)) (q (w 0xcc0358137103a 0x54405b8d110b56 0x181c77382c082fb 0x1ee439089c30cb6) (w 0xd2c2b98e050f8a 0x4dc05b82690872 0x65e2d5803302a2 0x65c5fb85010969))))) (q (q (q (q (w 0x4dc019834b04d2 0x16ac0be80b702a2 0x2fdc25b8ae8832f 0xd2c18781670366) (w 0x5f405b8151026e 0xaec2a080610b56 0x65c03584390066 0x2ac41148b8880c3)) (q (w 0x59e12a8a1b0166 0x2fdc28084b7128d 0x330402c800f02ce 0x25ec4598541177a) (w 0x10fc21c843500c2 0x1ac15d85ab0b82 0x4dc019834b022a 0xfcc0be80b702a2))) (q (q (w 0x5f2030c0b71a22 0x37042ac4197896e 0x7340ff41b39b7a 0xbd468685d304a2) (w 0x23143fc85a10366 0x14ac15d852910e6 0xcc0a8811500d6 0x34442a0806102fa)) (q (w 0x5f425f8197016e 0x65e25f817c80c3 0x246c4a3886b1011 0x2fdc1b685010e56) (w 0xe5c02f8ab102ce 0x16540ff8db702b2 0xe5467b8d071be2 0x16c00788c50f86)))) (q (q (q (w 0x14ac15d819710e6 0x4dc1a5811500d6 0xfdc1fe803302a2 0x34442d5854100c2) (w 0x16e0be84b7016e 0xc0a030c67909e9 0x1ae312884f065a 0x41c6c282c30d8d)) (q (w 0x2de49289471022 0x45600f801b1131 0x15040e18dcf1aed 0x2d642d98d4482a3) (w 0x138470741599952 0x189a0b3c0f3173a 0x7ec32f836d04be 0x1b1c36789c30e5e))) (q (q (w 0x5f61a582bb0d2e 0x1dcc1638eeb1a51 0x3a843f987ed0e42 0xcc02d81070696) (w 0x65c46787f2832f 0x16c083834b1d42 0xcc2d5806b0066 0x15046f981370c4a)) (q (w 0xaec485871a80d7 0x1ac34585410066 0x1a2c17985b5044e 0x4ac2608301176e) (w 0x150409f406b80b6 0x98c262883e827f 0x4fc0ca82a91a56 0x1c8c0a883f70916))))))) (q (q (q (q (q (q (w 0x15041798d39002e 0x194200bc0330576 0x54656485a10556 0x19342e7862f0ff1) (w 0xe546c782ab0156 0x3c00b8df102a2 0x150401982bb1a72 0x246a00bc2f30e46)) (q (w 0x2dc2b48a750ae6 0x26c0598bc11436 0x1c942cf80950696 0xe5c0a88df10f86) (w 0x1ebc2b2824b033a 0x150471d8e670866 0x187c00b81c3182e 0xbcc02d812b0982))) (q (q (w 0x25618080330576 0x251c48d826b1011 0xe405980910006 0x363c2c4838310e2) (w 0x10cc04a81990a8a 0x1c943e18e670496 0x305c71d87af0aca 0xbcc30f80170386)) (q (w 0x150418080330576 0x5e02d812b0982 0x9441f89110385 0x34c434385390a62) (w 0x130403580170c42 0x16c09580330576 0x12e457f40178602 0x21425c892f0fa6)))) (q (q (q (w 0x7c200bc0170972 0x1f9c1ea4025895e 0x1bdc1f9874f137e 0x5fc0cc81dd072a) (w 0xc0468385450706 0x1ae02d807f0a82 0x178c2d588670b3d 0x1cac3de806b0b12)) (q (w 0x25542b9826903e6 0x2474455802503be 0x5c25784b304da 0x5e180805b0066) (w 0xd0c1a580c7026d 0x234402d40258066 0x64413f8d1080d7 0xc0452180170a82))) (q (q (w 0x2565848a0e8123 0x2dcc49b409b802e 0x5c035809b03be 0x2104272801680d7) (w 0x244035c06b114e 0xf2c08187008123 0x26e15d8697055e 0x5c2958df50d19)) (q (w 0x1ac1808a430786 0x362c06c40ab8122 0xc0403580910156 0x12cc337892c80d7) (w 0x343409b89191276 0x16c01982f31a0a 0x24603580170602 0x2a440382550419))))) (q (q (q (q (w 0x328c1a184f91046 0x4dc2df86c50cfe 0x5c15d86970cde 0x24b4499805b0066) (w 0x2ae03589190966 0x1b2c27c82550151 0x16c01985bf1946 0xc642c040a9802e)) (q (w 0x4dc7308695072e 0x3bc40384710152 0x2ac49d8d9d004a 0x2464259892d020e) (w 0x16c00b8033114e 0x9603589370122 0x24649284b3128d 0x15841c485c31ec5))) (q (q (w 0x1a142a08d1109aa 0x18ec00180911a1a 0x9403580170602 0x9600b80251ce6) (w 0x250a048cb09002d 0x3d9c3b040a98ebe 0xaec34b8b9d01e6 0x229425988a88157)) (q (w 0x3540718aaa8167 0x83c2e68136816f 0x16ac01982ff03f6 0x366259892c818f) (w 0xd0c65940ef9232 0x1e242ee40f389f2 0x140445889b9198a 0x2ac41e4151820e)))) (q (q (q (w 0x5f45fb85031952 0x34442d5834b04d2 0x2a407780b309c2 0xcc15d869702a2) (w 0x5c012806b00b6 0xe41f383ba80d7 0x1ac17980671e6a 0x153c7a640678602)) (q (w 0x19c09b86790c5a 0x175c0668091118a 0x5e1808017004a 0x377a012c4e50161) (w 0x32cc1a1806796d2 0xa1401284b30a4a 0xa7400080ef0066 0x4dc02d812b002e))) (q (q (w 0x1c425c893e80d7 0x5c14e80010c76 0x30a038c05b0256 0x1ae0358071095e) (w 0x3bc142834b00cd 0x4ac00b829d0002 0x12cc035803300b6 0x1ae0e08cf680cf)) (q (w 0x2b4416283431f69 0x2ecc0774091850a 0x4ac03380710002 0x19e00b829d00b6) (w 0x1452038c3250be9 0x21f44df84f50b42 0x235414d40a98d0e 0x193469581ff060e)))))) (q (q (q (q (q (w 0x1fe431784cf1bee 0xaec299871b087a 0x2a434385410066 0x403383c30982) (w 0x16c0958017053a 0x17c12881648157 0x7fc73380631c76 0x1fe43178df709a6)) (q (w 0x2a42a080330576 0x403383c30982 0x16c0958017053a 0x38e4048405f8156) (w 0x242031c43b0872 0x2ef42b1819d087e 0x266c38589a100c6 0xaec269864d0632))) (q (q (w 0x449685410066 0x16c0958017053a 0x15940dc82f880c7 0x18c318820f0b9e) (w 0xcc15d80ab00be 0x1a1c6a5862110fa 0x19c1e184c10a82 0x4ac00b829d0002)) (q (w 0x1fac0df405f80b6 0xe0c18c8c250696 0x341c328864903c2 0x17c2d0813f1b7a) (w 0xcc6a580a9026e 0x449680e50a82 0x1a1c3108017053a 0xf0c02d812b0982)))) (q (q (q (w 0x38d4683400180ce 0x2cfc5de405f8a82 0x17c67b84a50b46 0x19c1e183f7149a) (w 0x32430d85410002 0x5c14e829b0022 0x592008c0330576 0x9440ff8253094a)) (q (w 0x4542d089bf0ba6 0x32414d80c50022 0xcc00b829d0576 0x4668885410002) (w 0x39d2031c0a30d8d 0x85418d80511266 0x219c1b48a6d159a 0x1fcc39887210e2a))) (q (q (w 0x18c142834b1d42 0x8cc2508d2b0c46 0x4dc2e981ff0396 0x4fc4df81b302fe) (w 0x440db81150b42 0xa7402d80330a9a 0x150468885ab002e 0x16d2008c00100ce)) (q (w 0x18e1db868511f2 0x2461a5807110a1 0xcc4378f8d026e 0x441db854100b6) (w 0x5c00084af00c6 0x1ae03581148023 0x36f40fe89bf0351 0xaec008806b0b42))))) (q (q (q (q (w 0xf0c00b829d0066 0x18c2a0800100ce 0x174c08981148023 0xaec6de87af0b42) (w 0x150400b829d0066 0x242035c2070402 0x44c09b85d31a22 0x12bc00b805b0066)) (q (w 0x18c00882070a82 0x121c09640918002 0x4fc683819306f6 0x203404881150b42) (w 0xedc000801100d6 0x187c0f7401180c6 0x283418c82550c9a 0x83c318828514de))) (q (q (w 0x17c2d183b7049a 0x64c6c7803907e6 0x674406848702f2 0x7140198137177a) (w 0x4ac2578b630ac6 0x19c1e1854100b6 0x90400b829d0002 0x4ba02fc0630022)) (q (w 0xb1438f86cf0252 0x10f402f84ab01fa 0x2d8c5de8563033a 0xa7409585410022) (w 0x16c0198017050a 0x2bda000c001095e 0xd2c03840118636 0xf5c347405f909e)))) (q (q (q (w 0x8144cd870b1342 0x10341214063850a 0x116c2648951146a 0xa1409884e308f6) (w 0x1c2c4ce89a101ca 0x29c16240679422 0x1fcc3f687210ee6 0x1c2d58501080a)) (q (w 0xa1449788a71a22 0x446284b9002e 0x1ae019805b020e 0x1ac2a0832700c5) (w 0x4462805b0066 0x18e259884f002e 0x12cc25c83e5127d 0x213a035c001118a))) (q (q (w 0xe0c0ae40718966 0x5fc4a88d8f0a82 0x1534072806709c6 0x12e402d8033002e) (w 0x18c1e18001118a 0x1a9a031c84d00e2 0x18c45d87130d9e 0x5c00088c5050a)) (q (w 0x18e035805b0066 0x19e00084eb02b5 0x13c449784af1259 0x19e0008067044e) (w 0x2134271800110b9 0x1f9410c406b80ce 0x28ac38a85d90e52 0x1a5c4cd84ed09ba)))))))) (q (q (q (q (q (q (w 0xd2c31283270576 0x1ac257885080e3 0x19c427406b80ce 0x297c696406780d6) (w 0xc9c00b406b8c7e 0xb140288dc68123 0x1f9406987210da2 0x7e40488c5100d6)) (q (w 0xaec34b854d0afe 0xcc0838001050a 0x14602d8067002e 0x19c03183a91231) (w 0x229c07288be8147 0xaec34b88af0a82 0x19c0838017050a 0x1ada053c03300b6))) (q (q (w 0x270c69680c70662 0x4bc36486c71456 0x6bc7d586e707ea 0x37642b2804917ca) (w 0x38cc162819d0476 0xa1415d86970a9a 0x41c2488063002e 0x1504019805b00ce)) (q (w 0x4fc2d485448093 0x387c55a821102fe 0x4bc03780d30122 0x1c7c51586cf0266) (w 0xaec34b80490e32 0xcc0838001050a 0x19c05185d7019a 0x150400b80a700b6)))) (q (q (q (w 0x244070806a8093 0xcc2bc857f00a2 0x28c024805b002e 0x120c0a486988093) (w 0x119c0c18005048a 0x2d4c38187690dae 0x67c4ce82bb0d2e 0xa1408389a1058a)) (q (w 0x3b1423d8932800b 0xcc0338017050a 0x20941bf84f280a3 0x1a6c1b0877d02ea) (w 0x60c2c580d3164a 0x1cfc4cc8e6908d2 0x116c02880050642 0x26843ca88bb0f6e))) (q (q (w 0x1b1c3688a2b1352 0x12403f81330d92 0xaec34b854d0146 0x16c0338107050a) (w 0x446280170066 0x341400382f8800b 0xa7409582bb0ca6 0x89c0338033002e)) (q (w 0x4002897b00b6 0x1c1ed8136800f 0x41c0008017044e 0x1e019805b00ce) (w 0x5c024c34b069d 0x4dc0038033020e 0x2332003c05b00ce 0x19c003849100c6))))) (q (q (q (q (w 0x60028001112a 0x14d2002c2f30601 0x1e2f185eb0812 0xc060850b1231) (w 0x5e257891b1232 0xce142834b15ed 0x1f4a00bc4b9002d 0x16e001805189e2)) (q (w 0x1fea031c2251c41 0x1434105406788e6 0x13ac420406b8002 0x445a4091916e) (w 0x14a053c8ad0147 0x8dc3cd4053873a 0x36b41b7860d050e 0x1cbc15183d309b2))) (q (q (w 0x1b1c3678a2b133a 0x22a2054c3270d92 0x2e1c18040ab896e 0x2a627380a88183) (w 0xa8a062c2930601 0xdbc11b83d31a26 0x19fc6ad40c786d2 0x33637983008193)) (q (w 0xc02089c35d112d 0xba41804129856a 0x4c615b8300825b 0xc02099c2b90601) (w 0xb9c18040f581ea 0x4fe1478300826f 0xc020a4c29d0675 0xcdc18041518522)))) (q (q (q (w 0x5760c8830082b7 0xbe20b2c1950601 0xa740cd4175853a 0x64614e833c82fb) (w 0xc020cac2ab0601 0x290c18041978672 0x66e59a83008333 0xc020cfc8cb0601)) (q (w 0x2e4418041a98e2e 0x6ce5538300835f 0xc020dbcbf50601 0x2fac18041bf967a) (w 0x70e44e83008383 0xc020e2cc590601 0x2adc18041cd8d5e 0x78670e830083bb))) (q (q (w 0x38920e8c1d10601 0x3ccc18041f1853a 0x7de6c5830083e7 0xc020fccaed0601) (w 0xa7475c40d181a2 0x7fe14e86d283f7 0xc020c5c18b0601 0x3d3418042018436)) (q (w 0x83615683008417 0xc02109ccfb0601 0xec180421587f6 0x8663bf83008077) (w 0x2b3210dc5610601 0xa4013848f0c1a 0x8ce00089308453 0x10b428442379272)))))) (q (q (w 0x8ee312865b131e 0x8f6091811d0f59 0x2f7a120c07b0ad5 0x97450642439f0a) (w 0x1cc401b42458356 0x8dc001894084a3 0x98e593892684a7 0xfa049c31f0125)) (w 0x1c9c395899d174a 0x7f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,16979255381),(2,136901614182452),(3,61146779985817827149719789987451764780),(4,9445877012551230136485),(5,112163609419941),(6,207993875794555024665588318212),(8,279255616047169556),(10,119860593524869),(11,16711950408),(13,119860593524871),(15,119860593524883),(16,80273342496796),(18,139102583005269),(22,25388807397082652290990086),(23,34155733401252737667211269),(25,571990141716307988),(27,6490685544094578573011241157541941),(29,8892402629997193773108),(31,983021410957995747572787159065),(32,31435023117833409453522952),(35,945894393560867997995703713862),(36,572025875844210710),(38,12617996332615961337863),(39,1022421581367271574),(40,16912130077),(41,8377363106487111451337596804186152),(43,855785096552194183),(45,5839167517),(47,7895778467983055560729),(48,1148557009912316066),(49,107764019208325),(51,8892344068354401959952),(53,9445881520549575532763),(56,38388006936211197121699865),(65,178283314408939000453610389508),(66,139103255052384),(68,114859316620748507757060116),(70,136901479833684),(71,129755862302857),(72,138549740183592),(73,1842040974185308206),(74,2064481),(75,47193029724323313617874886896212115460),(76,3800358072196891090951),(77,4694687998155399335946552583354510439981719570),(78,3136225745947647672349),(80,539804728798110070748749037703),(81,15503523880),(82,1013423728363749521),(83,11275124776),(84,5699666615676275420161756730138644),(85,1121488676460347432),(87,16643792981),(88,16980295708),(89,1121488671963938856),(90,68723436609558),(91,2535563669437339004807910919413766),(92,136904297381912),(94,1842034377115516977),(96,1121500773102043188),(97,1121519466946756680),(98,12013690932),(99,53175367076025051668119190957935992852),(100,1148554810352066750),(101,572025878461530165),(102,1121499673590276148),(104,9408979025201693212724),(107,15503646772),(108,136902687244372),(109,14942159953224739758086),(116,21103786620225480697436294949458362421),(118,423386195406520339),(119,136894969708616),(120,2292184663154700393794777030926374),(121,1148557009911275583),(122,84122639949876),(123,4685896367176086364180),(124,34155954870293305093595158),(125,139103254085719),(134,1000293939306801620494588444716),(136,14362320982),(137,140754602909879),(138,131956026753228),(139,6510272597),(140,824242854582845526),(143,136353871487108),(144,1080982120351064196),(146,1117010917370028164),(148,828760198978109492),(150,136901614297140),(152,846774597487591476),(153,846777896022474804),(155,101717107744820),(156,1080990367828746281),(157,38388006967746290587762729),(158,7748766872050630666602952947908646),(159,12282388532),(160,122106193763037307189305397),(161,3468379737509561810964),(162,572025879400980528),(163,12618144960200965808201),(164,103916332482613),(166,633901773896086330136708382768),(167,16644833365),(168,12550823988),(169,1148555360644898999),(170,770030744179842629739735072788),(172,65799361937179488462671738836804452414),(173,139100906020916),(174,11342749748),(175,105016045478050),(176,38388006963242140734758953),(178,11611185204),(179,381133865190011815668130591493677708943378),(180,136902687326292),(182,1139543211977056432),(183,307041169597786376019986890780),(184,548888),(185,1445725305884565583),(186,833265997897203765),(187,1144037459110846549),(188,131951194325124),(189,2072739),(190,774711505958502453),(194,507587455961990950708201242668),(195,732948758678933967724783665156),(196,139646433157205),(197,10331005444217588883464),(199,428359293447726618612752400430),(200,16912982069),(202,103916265316404),(203,139100905906228),(204,140754199846964),(205,846777897297674292),(207,828762946817654836),(209,31435871731111196889497625),(212,140754199961652),(215,9445872477611964604468),(216,9445881510652964102334),(217,1139514621251829812),(219,828762948495392820),(223,828760197904244788),(224,1022420481855488052),(225,9408979020803176939572),(226,1139542110049198132),(227,819750800968704134),(228,1035923583082487942),(230,1121500773101920308),(232,100615582687284),(234,9187564017384837595190),(235,38387564200829984826531878),(238,828762947757178932),(239,139104932995240),(240,824254949345116212),(241,31133049917338539434254358),(248,12685008949),(249,103366375317556),(251,1148557009911881780),(252,9445881522747591639092),(253,105016045436981),(255,9334737104521325355032),(256,1148557009911996468),(257,4685936918815998140441),(258,26297272838395678129823769),(260,34156213156237184156172336),(261,9445872513895646904372),(262,1017911383931650100),(263,102266259734690),(265,132506319167540),(266,1139508573870653492),(268,828762947891413044),(269,132506654711860),(275,138555176222816),(276,841892317138354110433968857093),(278,14906410425567597281333),(281,16710942804),(283,835668),(285,63473212974266446591045718230008610878),(286,963870935705747542),(287,1261048029516038161),(288,10330505473189151449105),(289,1153060609002602684),(290,4685981958108659204143),(295,1139548160853377249),(296,8782597829307217330917280552861749),(297,139103657705574),(299,175930383654953),(300,126450683093077),(301,18611342099260499994968271632409772081),(304,828762946816958515),(305,10331293683938851233812),(311,1540284404982276118),(312,103669226418631032005124134),(315,1585320401457242185),(317,9445818463006959673489),(318,136901479268376),(326,37783101155903134801010710),(335,732891937578996597262670536712),(344,1540300898059345987),(345,2031741),(350,14906410433264648798261),(351,1072087508416986776079123554312),(370,139102583701558),(373,31133049917337438513209366),(381,423386198627786759),(385,572024230267813943),(393,860288146155643045),(394,1040455773166428295),(407,11363433064927097757716),(410,108202698242201285109932073),(415,255041945365640239257001074710),(423,562984041973194774),(424,14906410433264648798268),(425,105015642783906),(427,140200551743650),(432,1842008532686258180),(433,1261055727171215367),(440,923348437818286216),(443,115465033918153988346667033),(445,887298196832829572),(448,124804368744580),(453,1459208065542299652),(454,1459212463857246212),(458,112163609419908),(460,31435650401716857226207240),(464,108202919607636518232317959),(466,38387564205347329960124464),(468,109957001945160),(469,549711271832923659125763883158),(470,4169292956419257212948),(476,16980574422),(479,1035942826683719814),(480,1035945575865442438),(482,572019281995685929),(485,1819512527667970077),(486,279803768539683866969412804633),(488,446468079780826202061856875918296573591618),(489,1441321209106374676),(492,1148557009912471759),(493,4685909891718528278550),(495,126457260597391),(498,117656133574742),(501,99136086532888357612363801),(502,14906410433264178602025),(504,15053020595190753755202),(506,14499438108649850052614),(508,124826276812127629019258942),(511,3568500366793346710363912726053465708610904070),(517,14906410425567597223965),(519,111225344864159681416372293),(521,76775681912113108056670382),(528,1540282755446136851),(529,255041945365640247503338283028),(530,108211847831768195333365839),(532,980554900497293909559706402845),(536,4685981958111276752969),(548,1010191112170163810792387452994),(555,657599221734547553),(556,2535578531065335105675312960651280),(561,136899465904156),(564,2213857015963387609108),(567,2213848007114865426452),(571,886468435344661454830715985993),(585,2576138397908276694651119686049814),(586,132506319429828),(605,3210003715043230982169),(609,28412966764657727445843988),(613,28412966764657727714304022),(616,2213847999418284015624),(644,262472306053458114634320543810),(645,109959552081992),(647,140203907621009),(648,1148557008301645986),(651,4169459609948582821929),(654,136354408882380),(657,981897982156251301),(659,436896997912944662),(676,16980148387),(680,9445872514449899380905),(685,6896781913686355331643212455911444),(687,1121500773102272665),(699,2150190453584401461496005454520324),(706,1387137825576951828),(707,2693494877130267500564),(713,14610384314611207356482),(724,1135039063399170220),(728,108203030288100962167283753),(733,13503521126143398363182),(734,1080990367829262441),(739,3800421132487614603289),(740,591793068823685046524677890089),(744,77380661434356521609183406),(746,1144045712428351662),(751,38387564232378824537129022),(754,8377090783555639134359324038250583),(764,4685981958111478079561),(775,2576128491667288976621953020477446),(798,14906410425567597264951),(801,1261037034399662085),(810,1139543211977023664),(811,1261030437598470149),(816,1261037035473543173),(824,77078356174462170967818414),(829,175924880678941),(840,1751936540138848260),(841,38388006967746290453504048),(843,1491011),(845,1823994134176776196),(846,270242367599198228),(848,1010265461698437987236542169117),(850,18858098736),(852,11843318661460032880688),(853,136899466018900),(856,3318029),(857,4169459615996366520368),(858,1040432131183337622),(860,14647106643980540108804),(861,1139547611097268285),(863,15089733919008555704326),(864,3252503),(865,314473646274736963220564008998),(871,3514649),(872,3547417),(875,3318043),(876,3416349),(877,3514653),(878,3547421),(879,99135717629532080812924953),(880,3252517),(881,1153045214564843665),(882,3350821),(884,1153061709319864381),(886,423386197285609491),(890,34154847844943360432480276),(893,435607954930828453738943761955108021256198),(894,311992929976338370547801489474),(895,1445702215133593620),(896,1002816059322052934992117514246),(898,1842030525603495980),(899,14942340130748496445506),(902,4611924736697375596552),(906,3547445),(912,3547447),(920,3547457),(922,3800452665380647936007),(923,2576128490155799620174094440710188),(924,1144014372185038888),(925,3318085),(928,4685909891718528278553),(933,1148557008301703330),(934,633901773896662832674883518516),(935,3514697),(938,37480722203628425615786028),(941,876630),(942,140204713124028),(951,2810153),(953,3449175),(955,1153054009516957872),(957,25692699239116721896062996),(961,1265581320789745743),(962,34156213156237182746738736),(963,14647043593583743614985),(968,3514721),(969,9408924972110023606472),(971,80273342496852),(972,1134987379439861884),(974,139102583455768),(975,16912449632),(977,3449191),(978,3481959),(984,569519521387309359252769267859),(986,124826276857169123924820030),(989,202864056565808),(991,3481969),(992,1261021641102753799),(993,139102583586856),(995,1819512527802261548),(998,1008886589873487968),(999,1148557009375387855),(1000,562177046109385386655877040620124123095110),(1001,16912449621),(1002,51177427936563469212387987540404125700),(1003,51177427936563469212387987541813526534),(1005,14056927951404959334448),(1006,136354073264332),(1012,1842030525804879918),(1022,26297272838396777641328665),(1023,14093884491595690663998),(1024,13577312605488242360361),(1025,99136086636478846428848196),(1034,1679523),(1036,4685909891720541560857),(1037,8032705751221024314995693410861085),(1049,140203907670151),(1054,15053020599039514230850),(1057,123315045764145495258267714),(1060,115758705980227952252215369),(1067,1445725307562344510),(1072,3837107434709196111889),(1074,1121528810715447380),(1075,175930383720496),(1080,13423386765),(1082,314469717118186198947659767852),(1085,15237433991081509568537),(1087,6267579042081335271672296522612780),(1088,83023128240212),(1089,12618036865012607426579),(1092,175930249420817),(1093,117656133484629),(1094,123159664853065),(1096,131949784858709),(1099,140754602909886),(1101,123622995615119366364012552),(1105,123622995615123215393153049),(1117,11363757328498918924313),(1118,623991300413729154540505931863),(1120,257522661221276443965124845590),(1121,67798660490777699302040510613112242205),(1122,2064508),(1124,175930383761463),(1131,138550679707702),(1138,38388006967746290587762736),(1146,77075810226508334890238102),(1150,12214607926),(1152,1139547608412766262),(1153,24763662384),(1155,31434764813864688064708633),(1169,38388006954230545581228102),(1186,309517049676330112222436499502),(1207,10330568516986596392967),(1211,1396149973305188390),(1218,12618036868861838114889),(1223,1720444885033271358),(1224,1540282755446382614),(1227,3468379737509561810952),(1228,11363577188362718978073),(1229,11363577188362450542617),(1230,3383639),(1231,2810185),(1232,3383607),(1233,2547993),(1234,2287643992258225815572),(1236,3416445),(1240,14093884496544566927422),(1241,140754468946161),(1245,14093884496543895789647),(1247,140204713124076),(1249,3383679),(1252,1387154318519672857),(1253,309519165997544756919495245870),(1254,10268344392),(1255,5637734424),(1257,262474421489161483201370275844),(1259,6443040792),(1266,210562987049040),(1270,38386604889072259125649433),(1272,1148519072331612310),(1273,3416405),(1274,139104396001476),(1275,55617155427792797825417240),(1277,14020088513050473570349),(1278,115465033918161135642271766),(1279,16912228436),(1285,314470925970277392872976605222),(1289,8276134276314787336632057165553712),(1290,33853944816841031409844268),(1292,140754468872380),(1294,226505905651792),(1295,262470492037476332793191841836),(1297,38387195238940657974698025),(1301,3416373),(1303,1153060609002676412),(1306,25692699239112873404039188),(1308,101717107875892),(1309,1148522920622260386),(1312,140204713124024),(1315,3383655),(1316,1720444883154198590),(1317,1139543212849635536),(1321,1144045712428294318),(1322,4686036006804967112752),(1328,3991977687542609296293890848427492571015880708),(1329,140754199961769),(1330,139646433468513),(1331,279253416688271382),(1332,1121498017678393368),(1334,1396185707164614694),(1338,3837202016899514548232),(1341,1144051209650290712),(1342,138546787393621),(1344,3579091736498750930966),(1346,262463237744567271133242507268),(1347,175930249445405),(1348,1121496369216421942),(1349,1724930340168548422),(1351,3449161),(1352,31435650401713008532832264),(1353,1148557009912447198),(1356,123315045764138898188501058),(1358,2150190453584585897409895756611588),(1359,92365486989352),(1362,83571273113624),(1370,1387141674270367780),(1378,83569393967128),(1380,139103389196452),(1385,152458630924802334858062705820768063848457),(1389,3514711),(1393,139105067212964),(1394,1396185707164639270),(1401,11363757346091440709657),(1403,279256165802983444),(1404,1153054011731607725),(1407,123153691705429),(1408,8389402708),(1412,1024097),(1415,28412966809694825110355993),(1417,1441214007326769169),(1418,175925887311889),(1419,210015244632123),(1421,257515709381291302889053274120),(1425,34155733401264832295149588),(1426,1787965337157812228),(1428,1017933926738911410),(1429,3481897),(1435,126452226637909),(1436,3547433),(1442,16912982191),(1443,124258237055125),(1447,139646433239125),(1449,1783483730447679532),(1452,14610298737421724516418),(1454,1157565308677881968),(1455,1157562001888608368),(1456,13208364209916567248966),(1458,89464347903039054343880729),(1463,31433842382079911780335624),(1466,89464679944432381115809817),(1469,14508622639546173006970888),(1471,3481929),(1477,109957673033800),(1481,14093884496544566927454),(1482,1265559329550417942),(1485,117653516034101),(1487,4685981958111276490793),(1490,3449113),(1491,2629913),(1493,279249566853939220),(1497,117654254436437),(1498,1153061709319880894),(1503,1720444884831576111),(1506,272378244514514778272773226518),(1509,314470925933311840535187865622),(1510,314470321470415540720478142508),(1517,1544748417559986184),(1518,855785096552529959),(1520,1080990362929848404),(1521,16644022357),(1523,124255820914821),(1528,108202919607636519171989542),(1531,572017632124321840),(1536,279256163923705876),(1542,10201768071),(1546,132506319429833),(1548,1720444885033402430),(1549,77380661380303427791585442),(1551,138004548583588),(1553,9445881505701738938530),(1554,15384967400829514850324),(1558,14647012062339038109700),(1561,1069618581506773910340428619824),(1562,175929444237353),(1563,1657386792460812336),(1564,13577312602188096593959),(1567,61147003104704681136571173945312116802),(1569,1396149973036507155),(1579,1148557009375445182),(1582,60450460408816211336028227),(1583,38387896287281850679541840),(1586,210015244607582),(1587,128453054316015210472013865),(1592,108312969494662),(1594,14094897809208564785231),(1596,968378385771675814),(1601,1819512527466668073),(1606,140204712927415),(1608,176473294143496),(1610,139104395993252),(1613,1153060609002537147),(1619,122408425186410819356295234),(1620,119688342092277903713206338),(1623,1148536114828992690),(1625,1148557009912316094),(1626,2292169806060729590862042806558728),(1628,193520556818509),(1629,3579091732646768836616),(1635,3800308532600855928854),(1636,31435871618512959398289416),(1640,1720444885033402462),(1643,1396172513025081391),(1648,1711436586065690677),(1650,92367366037544),(1657,14093884491596093440062),(1666,140204444623032),(1670,139104932995256),(1679,1035925232349929606),(1683,136903626752024),(1688,140204444491960),(1695,1153061708514443439),(1698,4685968444013859700798),(1699,136894969708568),(1701,140754468749485),(1702,138550679609398),(1706,9445881516150522241214),(1707,1387155418031472669),(1715,139646433468501),(1720,139104396001444),(1722,309517049491862665987245850668),(1724,108207346826211459544408102),(1731,1616862088905768998),(1734,1153061707440586912),(1738,11437553330685045284889),(1739,1153061709319774398),(1742,1157562001754292308),(1746,139104395993276),(1747,17114833137),(1756,1720444885033271343),(1757,1139547611097129129),(1764,132504910110884),(1773,108202698242201285311119367),(1775,3136225748696426758169),(1777,999917328870719671),(1778,1261030437329993745),(1790,314474553079782138635239276582),(1791,262460819745340580137078677510),(1794,111225344864159682557190192),(1796,4169428084752130891798),(1803,140754468831411),(1805,3556974613),(1813,119687567288493311217205314),(1819,99135754491495030840434713),(1823,11437445230550093045801),(1827,138553498271829),(1833,112163609419925),(1836,15089828501747556081668),(1839,89464347903039054343864345),(1847,13577312605488242360365),(1848,2150175605558665667850484832387116),(1849,16912228437),(1853,12101532538946816909380),(1854,1819524075560099884),(1859,7261558255355645797758816974585919),(1861,13208422760010325221414),(1862,124826276857169123925016614),(1863,1022569908321486752808014635049),(1866,112163609419913),(1867,13577312602189103489072),(1868,8296352310013454361379438493581316),(1874,123315045764141647437348930),(1880,1153061709319626942),(1882,128452537793668148296753200),(1887,63477898356985088577031112086896042078),(1890,227056332455986),(1892,1387137825308483604),(1893,89464532510089730620424200),(1894,83568588398613),(1895,14093884491595489198127),(1904,140203907670182),(1911,1035947774888738918),(1912,1008889885857849365),(1925,981897982156013608),(1928,1139547611097268412),(1929,1153061709319471277),(1930,6957322111300870817965749740298334),(1947,4169292956418183430161),(1953,6267479994787901047274306755829780),(1972,32039854985043498058162180),(1975,83571273015320),(1979,8195039380925048233427537897537589),(1981,14094753694022032130095),(1989,1315084628981489668),(1993,9372026980363782176934),(1995,136349643087893),(1997,127005875380399),(2003,279256163923689480),(2007,1117019159009239113),(2019,1144051203006267464),(2032,1153061709319430239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2611072 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc1b4867b1cf9 0x136c280870716b2 0x36c076403f89d2 0x39f45a98363164a) (w 0x19ec12b8657068e 0xfc0b9878306d2 0x26a4044403f8a02 0x182c19a40899456)) (q (w 0x2d6206dca470582 0x3b60708b251972 0x3b2a135c0030fa5 0x36448d426d8302) (w 0x2504000894881b3 0xd0c6cb894c84ff 0x1c2c4d08e3f15ca 0x69434382851aae))) (q (q (w 0x3a2a147c0011282 0xa4636186071b0e 0x1c7436187a51d15 0xa4e1a58ae50b5a) (w 0xa660d2834b0d85 0x2ed214dc4bd1291 0x1cda14ec67906ba 0xaa61b482570cf6)) (q (w 0x351c14d84e5127d 0xa6e4a4812b109e 0x60c30585b10fa9 0xaae15382a30302) (w 0x152a156c10708d1 0x27f2157c59902ca 0x17aa15ac99d1386 0x2d8424b42b78eaa)))) (q (q (q (w 0x16bc1d1899d148e 0xac15342b989fe 0xae36c8a2b02ae 0xad628085ad0569) (w 0xa8a160c6831aa9 0x1f944fd40ed81da 0xb0e312871510fe 0xc741e5825d0219)) (q (w 0x111c38383510652 0x43639387890a5e 0x822162cce5114d 0x37fc455844f04ca) (w 0x11c02a84af0166 0x22d44578a471d1a 0x197c1a5834d162e 0x178a164c8a90b5a))) (q (q (w 0xc8c13282a1043a 0x1c2c6ab88408543 0x1ce409380c10592 0x2e4c32f86070686) (w 0x22a445a85ad0ca6 0x30e2164c8a704d6 0x2cc6ff88ab089e 0x3a2c2aa8055095e)) (q (w 0x16b445786030c56 0x317a02ac2bb1152 0x12bc05988ab089e 0x22d402a88a9116a) (w 0x1fbc3df87ed0f46 0xb14453826b0592 0xa0c2af881c80ab 0x30415382a101ca))))) (q (q (q (q (w 0x87c1b38343024e 0x15413285e3043a 0x1cc445488b50b5a 0x1fbc3df87f30e2a) (w 0xb14453826b0592 0x178c10f836680ab 0x9ac055421d84ca 0x2102055c81d114e)) (q (w 0x22bc26b84e1021a 0xda2086c8a71142 0x12e445288410136 0x87436887ed115e) (w 0x6ac05587211886 0x1efc32987391416 0x227c2d688b50fde 0xb243f9873100aa))) (q (q (w 0x4344554055858a 0xb1416489c300aa 0x153425985bc80ab 0x9ac45488b50bae) (w 0x15602a88a7058a 0x26e25780911155 0x11ec4c284b91149 0x26c04888a91156)) (q (w 0x229c3b988b503be 0x17da055c0551166 0x35d42c4888900ce 0x22ac34581a919c2) (w 0xd1c04885ab0b6e 0x22d43128cd10e72 0x1f0c1358db9131e 0x229c45088af1152)))) (q (q (q (w 0x11cc37140678ca6 0x6ae67288b6821b 0x2a7c45342a1914e 0xefc68f85fc858b) (w 0xb8c25684ab00ca 0x1ce42d58513024e 0x188c32e86590686 0x1a241278e170c26)) (q (w 0xa842ca82c51156 0x1cac3ef87ed00ce 0x22cc329854d0156 0x1684785405580aa) (w 0x1f0c4df85210a36 0x218c45a809100c2 0x1f0a032c0551172 0x22d2033c8630a22))) (q (q (w 0x93e45580ab895e 0x6aa11fc0e5047d 0x22e403288ab00ce 0x3b3a02ac8a700aa) (w 0x1540534065869a 0x22bc382883c80ab 0x3812033c8a71142 0x19c132821f0f76)) (q (w 0xdb2053c5ad0ada 0x1cc42708a1f04ca 0x1ce405385e10f8a 0x194c45388a1115e) (w 0x113c45685ad0ada 0x30419186b2814f 0x218c108826506a6 0x22844578e71024e)))))) (q (q (q (q (q (w 0x38120d5c8a7089e 0x19c132821f1206 0x22b42d6856d0356 0x13f428188b5014e) (w 0x19e0518055049e 0x1fbc3df84e1187d 0x140c048863b162e 0x2ac455844f09fa)) (q (w 0x16b42b688a71142 0x9743c240a7915a 0x22b42d6856d069a 0x28c0538067049e) (w 0x9742f4406780aa 0x26e0ef809a8147 0x3ac6ab860d0ab5 0x22cc04d88b4814f))) (q (q (w 0x8d4745406780ce 0x30541d5409b977e 0x2ae30886130c5e 0x22d2075cc710a89) (w 0x19e24880670166 0x22e404880611169 0x218c02a84f900ce 0x15425788aa80ab)) (q (w 0x33941354055916a 0x15602a88a9114e 0x287a033c3250065 0x246281852d0146) (w 0x2462051c0ad06dd 0x477740ad8b8e 0x41c0a140b38fba 0x43627c810c8357)))) (q (q (q (w 0x41c2d684930861 0x17440f8864c843f 0x1a6c1f642358c5a 0x270c09e424f8cc2) (w 0x15209ec5ad148e 0x2a746ed41f383e6 0xa1c14481830556 0x15c415182a70c16)) (q (w 0x24f4001894c84bb 0x8f41a982dc8543 0x4fc0cd80cd02ca 0x1a72155c12d10fa) (w 0x2c40db80df01fa 0x9a415583190366 0x24b40968d0d128e 0x9449642ab90fa))) (q (q (w 0x1514308864a804b 0x251a162c5950d0a 0xd2c000894103ae 0xb260e581de83af) (w 0x1b3c11f827b1011 0x6645cd899b0e26 0x15400b8595125a 0x1a1414d882b0592)) (q (w 0x77e6dd81de84f7 0x134213dc27b11ba 0x28d2039c0e100e6 0x11fc39d84e10716) (w 0x1cc12783ed0512 0x1ca4268807f00da 0xa9c38986cf1456 0x3c440ca8d0c80db))))) (q (q (q (q (w 0x1d4616881a8597 0x1e4409a812f09d2 0x57402a42cd8d9e 0x148c1c784c082bb) (w 0x18bc2a88d710a86 0x26cc2ca86850c22 0x15413d86850536 0xa7c0c5427b8592)) (q (w 0x1b4459c8c35026a 0x1fc28b8c330e62 0x1f1214fc269089e 0x9a4400820904a2) (w 0x5040c0806c8593 0x14b43838bf71cfa 0x138426b82c9088e 0x3942d682690ade))) (q (q (w 0xa7c07782ab00db 0x250c520894d0b5a 0x44a0856f11ee 0x20ac13d894700aa) (w 0x113c06c41418536 0x16b4134856f0412 0xa6c415805500da 0x250c47b80011282)) (q (w 0x2a3c1f580d8853f 0x200416487bd081a 0x250c036829f0a5a 0x20ac02a856f11ee) (w 0x9ec4a385ad0536 0x26fa14fc0011282 0xa742d5814d0b12 0x15413480d9089e)))) (q (q (q (w 0x19e4316827b128e 0x504096829f129a 0x154c75a86cc81b3 0x1fc59186f5026a) (w 0x3620a0c2690ade 0x97448d40d99766 0x291c51584b91d92 0x250c61a87270e52)) (q (w 0x394000894111ee 0x251c5cd829b1056 0x36449f805504f6 0xaac41540d9925a) (w 0x36606c80550536 0x24b4427828f03f1 0x75c4a6867910fa 0x9ec0008941034a))) (q (q (w 0x53606c88dd00aa 0x1fc48380f31969 0x5d431040f3889e 0x75c4a686790536) (w 0x1540008941034a 0x97613d80d911ba 0x152a079c26901e5 0x1d742d0838f032a)) (q (w 0x18847588897022a 0x6cc789428f8cf2 0x19e4147835f06ae 0x24fc12e80f31236) (w 0x6940eb894d029a 0x1542b780d911ba 0x20ac000894110fa 0x36613d89470536))))))) (q (q (q (q (q (q (w 0x7f410381490eb9 0x1ba20a4c0010ce2 0xd0c1ab8ddf0b46 0x237414286790292) (w 0x21f40fb8a63125a 0x36413d829b1056 0x66406c414d8cf2 0x30408e81788333)) (q (w 0x9449f41d7839a 0x24b2012c1990d0e 0x298c46e419989ca 0x17e49f868700be) (w 0x5c49f8199109d 0xa6c295888c802f 0x2534012805f002e 0xa6c41580d9029a))) (q (q (w 0x152012c949002f 0x314094405f83de 0x2e2c48c40c581ea 0x3d608d81e081b3) (w 0x2c6a08dc27d1271 0x7ac02a4129834a 0xd1c12f8704829b 0x95c3f4836906de)) (q (w 0x24bc04280508333 0x7862368a4a80a3 0x4520f5c689145d 0x27d208ac51b0a42) (w 0xe040bc859501d6 0x205425c839481d7 0x1f320f7c37b1126 0x35c43cc81ef08ae)))) (q (q (q (w 0x15240bc838118e2 0x1aa0bcc01d0f32 0x49c11e406b8d02 0x7de342824283df) (w 0x1ec2103c4ed04d5 0x15e450a423d890e 0x7e633e81f88487 0xe6212bc5711d1d)) (q (w 0x8e404d425d89fe 0x22619380888137 0x1162015c0e70055 0x18947bd40e789c6) (w 0x2ae0bd80aa8473 0x1520bdc0e30451 0x9e402a422985ee 0x9ee176805484f3))) (q (q (w 0x152139c27300a9 0x28e402a4087810e 0x6d60da8054851f 0x1520dcc1b900a9) (w 0x63402a41bd837a 0x64e0c98054831b 0x152045c08b00a9 0x1402a41bb8376)) (q (w 0x79e0f38054800b 0x1520f2c1e500a9 0x7a402a41ed83da 0x71e0e581c680ab) (w 0x5f20e4c1cb0391 0x72c17e417d8396 0x5d60e5817483d3 0x1e62079c57301e5))))) (q (q (q (q (w 0x5742a340eb81d6 0x71e12481c68397 0x1e5c07584f10041 0x3ae13d86208043) (w 0x9261a486a51135 0xe3c28e83dd0955 0x152c1c8811f0a96 0x25b4000895c823f)) (q (w 0x14bc281883c853b 0x9e4139820e853f 0x1fc43d3804684e7 0x34c14482a4808f) (w 0x1fc1348cc8854b 0x72416d42ab8ada 0x9a466342cf968a 0x146028885085a3))) (q (q (w 0xb8416f831303d9 0xb4e0da820e83db 0x23d451d829505c2 0x24bc57f826a85ab) (w 0xb9e2b68dfc85af 0xba6670887511c9 0x1d52161c5ad0585 0x3a1c3da42ed8896)) (q (w 0x772177c5ad148e 0x1f1c4bb41dd82ba 0x90a178c25f1906 0x7b40a642438822) (w 0x79a0f6c1bb010e 0x3062179c2db02be 0x25ba17ac34d0b72 0xbde08283a7172a)))) (q (q (q (w 0xa4e2b781a50525 0x5e2053c9f3014d 0x820bcc0130032 0x5600a801b003e) (w 0x150c6b8816d0015 0x26cc185861104e6 0x165431d81791432 0x6e022817c8017)) (q (w 0x7e2d1818d0a89 0x116112822b00bd 0x8c205ec0bd07e1 0x6342a588710322) (w 0x2fc20b6c2790b32 0x166c00a4179833a 0x4c00c80208323 0x6740f34013803a))) (q (q (w 0xb640af81e48033 0x79612581c8803b 0x2ca2112c1c1168d 0x123471b422b82a2) (w 0x792118c44f0282 0x20cc0e3405d80ba 0x1ec56941c79dc2 0x22c0c9805e80f7)) (q (w 0x92e1ff86fa83cb 0xa92139cb4f1279 0x32a437087871f16 0x66441e42a582f6) (w 0x4614380108333 0xb84108829505a5 0x1e44023428785ba 0x1c14281839b053e)))))) (q (q (q (q (q (w 0x11e2278265017a 0x11c61982510411 0xd341a3844f0b5a 0x2fdc22380bc808f) (w 0x4407b80e91a8a 0x4c292806081d3 0x28ac4f9817a8413 0x2eac1248729185a)) (q (w 0x2d6405e8a1f045a 0x138426b883d0e0e 0x377c19180e50022 0xc47b44011850a) (w 0x5ee5158c25054e 0x135c008850301d1 0x461a580e509c2 0x8b6398871507a5))) (q (q (w 0x1b3c515872f018d 0x16dc6a240c78d92 0x1092124c5030886 0x1e543d487f318ea) (w 0x43c5d287c084a3 0xda460082890e56 0xa9409a410f95ee 0x1cac51589f3174a)) (q (w 0x1b0401b810f0e52 0x138426b815901d2 0x3a6072844f0eb6 0x26fc03085a10229) (w 0x20bc2b68826821f 0x2324166872e82b3 0x1ac405d809684cb 0x8b415e812f0e02)))) (q (q (q (w 0x1d439886d10dba 0x14bc65d879500de 0x113c19280dd1e6e 0x216c272893880df) (w 0x9cc35d8032812f 0x2ee2598ecd0412 0x26fc030851b0321 0x24f20c8c0130f9e)) (q (w 0xc9470d819104ca 0x2ec42689331052 0x9ec114869711fa 0x2ee2598d0d01b2) (w 0x45411a85a703f5 0x26fc030875d0cf2 0x3a208ac0130002 0x12cc06c856d008e))) (q (q (w 0x216425b88170022 0x1384423885510a6 0x424884d709ca 0x4605d811504e6) (w 0x242023c0971a4e 0x270c3df8b171cde 0x1bc01b87270e5a 0x136c27480d9089e)) (q (w 0x11c25980d90ada 0x8dc49988f3126e 0x9cc0088be1109a 0x25c00080bb022a) (w 0xde0c881148023 0x39f2008c0110129 0x11e0098343050e 0xd4c107829505b9))))) (q (q (q (q (w 0x1b44127406f8026 0x3b2415b40918e62 0x1ca43968a2b0f7e 0x16bc40040bb84d2) (w 0x15bc39680bb0f7e 0x412c82368177 0x6c2a140e9812e 0x16544d986111ae2)) (q (w 0xa4c08d88da8037 0x24dc01b82731c36 0x25c58480111276 0xcbc50f411581d2) (w 0x111c2968065162e 0x1ca405d89c31456 0x136c192836f0e4e 0x2f84426826909d2))) (q (q (w 0x9cc49988f3126e 0x4408a893b006e 0x3a404b80011612 0x15bc22782c880cb) (w 0x66205dc4e10b5a 0x1b3c368872f04a2 0x2ec2318816822b 0x216401b885f00da)) (q (w 0x139404a884710aa 0x3a404b801100ca 0x18c46a5820e80cb 0x3c444d981f10c22) (w 0x24ec00986850966 0x19603280971612 0x4d200dc6850035 0x205c2b8807f022a)))) (q (q (q (w 0x139442a88471d9a 0x12cc13980d9096e 0x3a40328095006e 0x3afa008c011012e) (w 0x2c52032c7a10fd6 0x2ee11f806d974e 0xda2036c06d1bc9 0x11ac00a40d990ae)) (q (w 0x12bc49740e988c2 0x19243088d4a822b 0x46e342801b0b3a 0x255413485870185) (w 0x55a061c3250236 0x7d410b86d50296 0x335c09a807b0f0e 0x3fc4d086cf0db6))) (q (q (w 0x11bc3858713013a 0x237c142899b0696 0x12cc686891d04f6 0x44a788fb0bae) (w 0x6d4037407b864a 0x13e02782e1003e 0x1424393839b0f69 0x2762b680f706d2)) (q (w 0xe6c15182ef0e15 0x11c16e87070506 0x1244093809d0686 0xcc46f88fb12a2) (w 0x9ec259891d0ada 0x1ec4aa803311be 0x89c01b895b0186 0x137c27784f1064a)))))))) (q (q (q (q (q (q (q (w 0x44a78851105a 0x4408a84af1d9a 0x2e9c1314037896e 0x2f9c02a407b86da) (w 0x3e4c0108f9b0326 0x30e0de8541062a 0x1b243448a2b014d 0x24e4278826312fe)) (q (w 0x3740088957095a 0x29e01b885b106e 0x13c44bf86890015 0x216c05384ad1272) (w 0x2e01b801112ae 0xc942568587124d 0x255c42d883701ba 0x2c4bc82690022))) (q (q (w 0x4c3a540a7806e 0x25fc278893881ef 0x1f7207bc98101ee 0x64c30b84851592) (w 0xf7c11e80211bc6 0xd0c0b180a5013e 0x25b42488963013a 0x255c0b58927121a)) (q (w 0x27601988e9024e 0x150414b86b51f25 0x194c04e81bd0186 0xcc4748127095a) (w 0x216c192897912ae 0x13c479b897f1026 0x24e449384df09de 0x20dc06e8325095a)))) (q (q (q (w 0x444ab851310b6 0x29c01b800b12f2 0x444ab851301ee 0x255c258803710b6) (w 0x1f6a005c011006e 0x462c689fb0b0a 0x26ea019c013021d 0xb8a01bc44313ca)) (q (w 0xf7c6f1861b00ba 0x152c03185a880bb 0x4c107406383ca 0x27e0098a3a813b) (w 0x308a052c0130365 0x4c60d40a78026 0x3de009874c8187 0x7e207fc01306a5))) (q (q (w 0x4c068410f8026 0x46e009820a81a3 0x1820abc01302bd 0x4c00e40618026) (w 0x57e00982f2803b 0x70a0c8c01305a9 0x15dc0ed40138026 0x17602e81628327)) (q (w 0x1720b1c4b112ad 0x26c0ed405d824e 0x23446d409b8342 0x68600088528333) (w 0x17c2a584131d29 0x7f413c8599031a 0x24c42718964831b 0x23840b089648367))))) (q (q (q (q (w 0x291c0bc87d082c3 0x200a0bcc39d0b5a 0x291c3a787b9081e 0x130a0dec44b0f4e) (w 0xbec29383f10d7e 0x1bac02987888387 0x396434d8e2b0d42 0x40402080750f0e)) (q (w 0x37417584e9020a 0x14e1ce83cd089e 0x132a0f2c0a9025d 0x111c50e41f1864a) (w 0x1aa41b741f58572 0x267437e899083f3 0x2bcc102870b0746 0x29820fdc26b064e))) (q (q (w 0x182c0c18181148e 0x90438684d10d8e 0xccc06e857100fe 0x26744e489848417) (w 0x83e36486c71456 0x1e241168e7d07f1 0x1c043c384290f2a 0x374280820f026a)) (q (w 0x83e1758101020a 0x1afc03a80a90c85 0x139c1f881c31cb2 0x1894280803705f6) (w 0x2443bc4075864e 0x2a44080816f028e 0x9ac28082fb132e 0x1fc2b8825d073a)))) (q (q (q (w 0x1cbc1e982428123 0x1b243678a2b0112 0xd1c54240a9826a 0x1b7c1f785ba828f) (w 0x2a3c1c684f319a2 0x1c9c395858f1386 0x320c1f68e7d028a 0x1a6c3d9873d0f02)) (q (w 0x38406983f50d7e 0xd341a380a901ca 0x189419382fb01b2 0x4d40bd86c88153) (w 0xc9c063414581ca 0x9c014877a818f 0x514063812f1cb2 0xfc423d80e5064e))) (q (q (w 0x1cc405140c789da 0x51654586588147 0x1a6c01584db0295 0x108402686d7068a) (w 0x1cc44ce863d06d2 0x14bc3ca878b0f12 0x9aa015c325089e 0x52e49c804d97c6)) (q (w 0x5ee005816f9292 0x4a20e1c6b90b25 0x1c1a094c571073a 0x1fbc7bb84ed09ba) (w 0x212a10bc72d0fc2 0x2164429885f0bf2 0x236410788e0845b 0x1a5c06e806711c6)))))) (q (q (q (q (q (w 0x83e08382ea80cf 0x3a6210fc56d043d 0x272409a86a1004e 0x28ac3638789054e) (w 0xc940328f150bca 0x7c408080fd01ba 0xd0c02740278a02 0x14e2b68052809f)) (q (w 0x2c1f284eb0459 0x1302032c17b0002 0xf944a541f18016 0x19445e897a845b) (w 0x2c116817b0002 0x8b40328982845b 0x42fc825280cb 0x24dc005829b02f6))) (q (q (w 0xa84005829b0006 0xa6c00189190016 0xa6c16b80650016 0x522032c00b03e2) (w 0x37408389a50686 0x20c4015414983fe 0x18427c80f9020e 0x23820a4c6970292)) (q (w 0x524471882100a6 0x239a029c6970002 0x14c4b08835041e 0x2c0bd80170002) (w 0x2c000825280a7 0x19e47f0414982f6 0x2c4c134808083e3 0x1a441a18a130d5a)))) (q (q (q (w 0x16ac0148bb506c2 0x200c24084831392 0x2a3c3df898508ee 0x1cc438a899d148e) (w 0x1e243c6878f0096 0x3e40fa8a910f2a 0xc940f8852f18ba 0x113c0a4839d0ada)) (q (w 0x2c0bd8679002e 0xc49b806500a6 0xa6005817b002e 0x2464014800b0161) (w 0x5ec00580170006 0x13e4499802a8053 0x5c4001806500c2 0x2c00b80290256))) (q (q (w 0x24dc00582e502f6 0x5ec00580170006 0xc014808d0162 0x27340bd800b002e) (w 0x2c00b80030052 0x2c00b80fb02f6 0x142014c09502f6 0xa6014802b8016)) (q (w 0x252c1e184e301dd 0xa40bd800b002e 0x14e0c180728097 0x19609782b50d8d) (w 0x273a039c90111d5 0x23613580818786 0x9ac19284bb11b5 0x2360258029011a))))) (q (q (q (q (w 0x1942ef80fd009d 0x24cc4798501004e 0x24f4498893b17c2 0x9ac000827b126e) (w 0x230a013c0dd02f6 0x4140808e59164a 0xac448a404f89d2 0x4d40e98c37009e)) (q (w 0x2e943df8791054e 0x1cb4397899d1456 0x1a7439387290e56 0x14c06e8269186a) (w 0xfc4be40ef864a 0x9c077890912d2 0x5ec135827d064a 0x9ec520893a804f))) (q (q (w 0xdd41bc8d7881df 0x73c0e98c37009e 0x1efc3c882a7026a 0x1cbc5238a2b174a) (w 0x1c9c394872b0e5a 0x3741348c350d3a 0x24da027c32500a6 0x3bc000804f04d6)) (q (w 0x2040bd826b004e 0x12c014808d04d6 0x45c426402789d6 0xac013800b109e) (w 0xa614d882a804f 0x5c11384f11259 0xae295817b0016 0xc9402d82ad11b5)))) (q (q (q (w 0x12e013802b01ba 0x2462027c68701d5 0x89c135804f075a 0x5ec06e83250a56) (w 0x98445d404f8056 0xc94393870b06d2 0x5e4698893c8103 0x15b417580fd0102)) (q (w 0xeb402d827b0466 0xac0bd80dd064a 0xac02d89188103 0x24da015c04f0102) (w 0x12c015894700b6 0x20a2015c0270016 0x5ec02d804b897a 0x2c0158029004e))) (q (q (w 0x13e25e88348057 0xac01384b902f5 0x20625c884a8057 0x2c29580b1044d) (w 0x236015802702f6 0x214c1ce82050171 0xc9c040884d0002 0x1f6405e82e88163)) (q (w 0x5e428389990022 0x189421885ad0586 0x13b426e8d3110be 0xc9c42a88471c36) (w 0x4429856d04f6 0x211404080b9109a 0x5ec005884f0162 0xac42c8027011a))))))) (q (q (q (q (q (q (w 0x272c63382168023 0xd341a383a50a0a 0x9a419384310276 0x3a46c640b18ade) (w 0x205c05d87f702d6 0x217c340806b097a 0x211c00088530162 0x213442c832710aa)) (q (w 0x213c04680110102 0x5ec00580270056 0x5e00b894a8023 0x9e18c80cf0d39) (w 0xae04580870041 0x149c54086bf0891 0xa1408381ab0132 0x12608380488103))) (q (q (w 0x253a043c1771279 0x3b140fd408b8366 0x2bcc08386970e16 0x13b423d82bb050a) (w 0x664414408d89ba 0xde28180368163 0x5a05cc00b1259 0x2e40bd800b1116)) (q (w 0x2cac0c982a28173 0x1b2436681811456 0x99c11f886100a6 0x2ee03f857101ca) (w 0x24ba077c1071349 0x1c8456d87f306ee 0x3e605c8d950e3e 0x4005825312c9)))) (q (q (q (w 0x61400a40fb82f6 0x171410889710c66 0x19d40618cb30ce6 0xd2427c84fb09fe) (w 0x3bc0a18343068a 0x41c0bd86970022 0x2b8c4d941358172 0x4ac005888c8277)) (q (w 0x13e465c8a1e8287 0x1e5462b826f07a6 0xd24515899d0e5e 0x1b441d18343068a) (w 0x3bc36486c70d9e 0x1a5c008812f026a 0x24f470d80b9020e 0x3ec49d8933125e))) (q (q (w 0x6840bd40ef81f2 0x13fc0c780c281f7 0x28c04140c389f2 0x20454081ad0ef2) (w 0x30c587849d132e 0x225c00a840713a6 0x34c1a183490192 0xd3c05a84d901c2)) (q (w 0x24cc497893d03ca 0x4407783271262 0x2e407c81070d2e 0x20646d817b0002) (w 0x449882eb1099 0x20e05c810702f6 0x5ec051c4b91231 0x3ac46d80830102))))) (q (q (q (q (w 0x124046408182f6 0x138c00188df0116 0x5ec00080b904d6 0x9ac19389ec8107) (w 0x9ac2788845011b 0x2bca05ac0810172 0x39423d82851e86 0xc0b640c384d6)) (q (w 0x146469f80a70786 0x30c47680830022 0x2d405c80810d2e 0x30c13584e31512) (w 0x2e4040869702f6 0x89a040c17b01d6 0x1d205ac8eb0e82 0x12446d407589b2))) (q (q (w 0x1a1434580b50106 0x5ec05c80110102 0x1a2c33f8083127a 0x126008817b0102) (w 0x4404086851189 0x1a2c0a1408382f6 0x2d60bd80110102 0x96a075c0010115)) (q (w 0x1cc43f8836f1376 0x2a0424e877915b6 0x79407080d313a6 0xc9c27384d90c4a) (w 0x34e28080cb068e 0x1a6c14b80230041 0x4140f6804705ba 0x23cc06980fd0202)))) (q (q (q (w 0x32c1a184c11266 0x175c00584e30a02 0x20c05c827b0256 0x1a2c02480b501d6) (w 0x5ec00880810d0a 0x16dc1d189228047 0x11ec26e80c70a0e 0x8c47d8951125e)) (q (w 0x1a2c34280b501d6 0x2e4008817b0102 0x29944ad40238106 0x19fc345802316be) (w 0x442eb817b0102 0x238c03a80908047 0x1a5c033874111c2 0x34340b040478786))) (q (q (w 0x4ac0ba80110bae 0x1260bd80010046 0x39a033c26b11b5 0x2ec02080a90a0e) (w 0x175c46d80e509e2 0x15c403f86970022 0x19c19388e3073a 0x402380490b8e)) (q (w 0x1060bd80b90046 0x4005825302c1 0x11e00885d702f6 0x2e4101811711b5) (w 0x212023c023008e 0x12613582270146 0x254446f8071125d 0x2364046891880cf)))))) (q (q (q (q (q (w 0x11c02480670972 0x2e40bd800b0082 0x4468289668083 0x5d4020817b0002) (w 0x752023c12b0046 0x5ec00880470b8e 0x8c0ba80b90082 0x341404340478256)) (q (w 0x440ba80410172 0x106095802302f6 0x12e446c80c31231 0x5ec34b80470082) (w 0xc9401f40418172 0x1a6c0b983ec807f 0xfc048404787e2 0xac44cf86de807f))) (q (q (w 0x2124632404986e6 0xfa033c57b0afa 0x1404024806700ea 0x51c7d3403f8ae2) (w 0x374192858700a6 0x8e43eb404980fe 0x1c5404487f104da 0x1dc456d87311672)) (q (w 0x11a038c3270ef2 0x40408284e71cb2 0xc9c06984d900a6 0xfc129808a808f) (w 0x2e40bd80010016 0x6a01fc52b0046 0x11c49d8e7d0422 0x24c401f893311e6)))) (q (q (q (w 0x175c08b817b0002 0x6e05c80230022 0x1e44303862901d9 0x1cbc0b980d91456) (w 0x1a6c1f6801b0e52 0x1bb4479893300a6 0x408b89310e6a 0x2e4011850102f6)) (q (w 0xe44004817c8037 0x6c18c81f7058a 0x24ec6ce89190ca6 0xfc49988f3008e) (w 0x175c08b80011262 0x5ec05c80230022 0x40408280488013 0x2e4011884d05d6))) (q (q (w 0x23cc49980011262 0x13c407d401b82f6 0x2e400d803f84d6 0x183c0388984808f) (w 0x1262b8847b04d6 0x19c407868b0219 0xdcc024405392a2 0x108c17b810100a6)) (q (w 0x1b40238571067e 0x9ac23d80e5064e 0x440bd807f0036 0x6e00480230172) (w 0x5ec023c1691231 0xfc004c01b0012 0xe8c0a240498172 0x31a029c5070b6e))))) (q (q (q (q (w 0x12402984dd0036 0x2423d826b0c4a 0x13c442a88470172 0x2605c800904d6) (w 0x50a00dc23302f5 0x82c40340498a56 0x323428788c5109a 0x2e400d839d0046)) (q (w 0x24cc0088009127a 0x23cc024892f0082 0x12401f80b88093 0x19e004885e807f) (w 0x1254260861102a5 0x44c1ae80c9002a 0x440bd800b0cfe 0x1b61e180410256))) (q (q (w 0xb042e28af9013d 0xe0c036806680e3 0x394278803f0846 0x8c05c804904d6) (w 0x126004893c807f 0xf6400a859b137d 0x12433f80410226 0x11c4ff817b0022)) (q (w 0x5ea024c03f02f6 0x138c01f80091f8e 0x2602480b904d6 0x2e4135803f0a15) (w 0xf420e403f8092 0x37241c7822102fa 0xfc23285970eee 0xd7408980c9002a)))) (q (q (q (w 0x2433f80410046 0x2ad2004c17b0022 0x8e14282a3005a 0xfe4084810b0e16) (w 0x13ac193834b07b6 0x2c00480290a02 0x20a4058822910ca 0x44004801b127a)) (q (w 0x288c058402d82f6 0xb40bd80011262 0x24f400580090052 0x20a41148d04805b) (w 0x5ec0088009005a 0x2dfc27383d0807b 0x2a4c2e48c56807f 0x1c42020c17b0022))) (q (q (w 0xc9c2758023007e 0x5c427c8041118a 0x24cc1ce8571005a 0xf40f1810b0212) (w 0x5ec058801b050a 0xfe00580090052 0x231419384eb0045 0xfc12b870b1b4e)) (q (w 0xa140f181090216 0xb401e801b0162 0x24014801102f6 0x4600489cf0016) (w 0x1440bd80090095 0x9aa008c00b0022 0x2c00480291ede 0x138c16b401b8022))))))))) (q (q (q (q (q (q (q (q (w 0x2c004802904d6 0x5ec00d84bd0022 0x178c22280bc8013 0x944a5400b8bc2) (w 0x6e289805c8023 0x136c65382770e0d 0x1c40e3402389d2 0x1a0c3c9845f0362)) (q (w 0xf607f8c78805b 0x8ea01fc4e71085 0x1063f984ed09ba 0x8e01183cb0551) (w 0x12604e80090455 0x26c26d84e90045 0x2cac397879504a2 0x1b3c3688a471386))) (q (q (w 0x8e2b886c70d9a 0x176004815d1929 0x19e004815b1935 0x1b600480050c41) (w 0xa62038c1c10a89 0x268406d40758b5a 0xda427389448103 0x270c39782f51492)) (q (w 0x189401b86c70d9e 0x20e1348a86806f 0x79c0a6815700ad 0x15e00481bb051e) (w 0x2cac3968083109d 0x21614688528107 0x1a043c39d1181 0x1c9c3dc8c350656)))) (q (q (q (w 0x272c13481a510f6 0x41c70482d10692 0xfc04981f8800f 0x1e4e580070a5a) (w 0x1dc0ec803107a9 0x82018c7470dde 0xd744f8811d039a 0xfe004812d027e)) (q (w 0x1d203bc19d0279 0x11403840758ade 0x240ae805f0446 0x135c45183f0808b) (w 0x35c430b811e80e3 0x4c4a440898b2a 0x2449c826b12fe 0x24dc5348d0c8117))) (q (q (w 0x2b12046c009118a 0x2461358029096e 0x2c02046c097011a 0x12dc14d808d022e) (w 0x2360468aa5012e 0x369c00b82030541 0x26e11b893b0966 0x2a613584b3002d)) (q (w 0x23404b80730136 0x26e165813a80e7 0x2c60048d9d1276 0xc6405ac2250265) (w 0x1468688c48173 0x268c17840bb8012 0x138441e87071146 0x15c41248907017b))))) (q (q (q (q (w 0x135c4b28971034a 0x1a1404d40c38696 0x2e2c00080c3018f 0x26c4c140c38012) (w 0x4c53e409b8012 0x5c0618b5f0136 0x2405d80b104d6 0x26c06388ea8137)) (q (w 0x25c046869700e6 0x24da039cb090012 0x26e49b84e30152 0x1cac5d284e100e1) (w 0x1c405c836880e3 0x1b45af834b0492 0x2a6004815d000a 0x29d426b82490179))) (q (q (w 0x2c60d2807f0696 0x2c44be852501a1 0x25844b480a90272 0x25ec04d89250002) (w 0x2449b826b002e 0x25c04688e709c6 0x1ce03989370d2e 0x23611b85f90d55)) (q (w 0x16ac5da835f0235 0xe740d2826901e2 0x19e4316801700da 0x2464046893d096e) (w 0x23140048237097e 0x25c0398b011052 0x26e00480b4811b 0x2a61a581a50279)))) (q (q (q (w 0x138c04b80910119 0x1404d408d811a 0x25a048c00902ba 0x26e0468821096e) (w 0x23404d82e511ad 0x310c3ff8166811b 0x1cac4d089c3174a 0xd2c43384d70e4e)) (q (w 0x29044ff409b84d2 0x24b410180b1927a 0x25c002808d0966 0x138c00b40b58012) (w 0x1a3403640b99032 0x2f629582a10177 0x2e405e8a411ce5 0x12cc2eb8005016a))) (q (q (w 0x2404b8073011a 0x225c7588014816b 0x136400340158cf2 0x201c1b880151276) (w 0xd241a2806900f2 0xb445b783970686 0x24f40838e090346 0x9a42598933125a)) (q (w 0x1e1e2856f034a 0x138c00ac26b002d 0x23425980b5000e 0x1e34b809700e6) (w 0x250405ac05b10a5 0x12cc00380b99262 0x79a003c0970002 0xda412a872700ee)))))) (q (q (q (q (q (w 0x175c1a58be10f0a 0x448c80b10ada 0xc64002815d00e6 0x2404b80070122) (w 0x1394038884a80ef 0x1c9c4e1875b0ffe 0x1c618c834b06d2 0x1c41398a410129)) (q (w 0x244260849100ee 0x25c2958697000a 0x23400380730256 0x13ac00640778012) (w 0xbc5b7893b0206 0x24f40a0807f01e6 0x175c00081391232 0x241e281a504d2))) (q (q (w 0xafc3a88230801b 0xbe13482ab00fe 0x138c00a82091251 0xf14006802f1256) (w 0x434b80770272 0x1c03985d7012e 0x1c44b3400d811a 0x9ac00280911482)) (q (w 0x449884e312ca 0xcc4b3402f8012 0x259400a802f0136 0x3414e893109c6) (w 0x25c0008697000e 0x23f4039808d0bae 0x24bc0258938800f 0x24098400d800e)))) (q (q (q (w 0xce004813e805f 0x592025c00902a1 0x240ca40718012 0x1de004819680e7) (w 0x302046c0090335 0x240cf40958012 0x26e00480cc812f 0x6ba058c0090351)) (q (w 0x2405240bd8012 0x30600481b6814b 0x3da061c009037d 0x240e240c78012) (w 0x32e00481d08193 0x43a066c009030d 0x240c540d18012 0x366004820081a7))) (q (q (w 0x84a06dc0090419 0x2410a40dd8012 0x35e00480d681c3 0x86201dc0090075) (w 0x2410d40e58012 0x3ae004813681cf 0xaba076c0090259 0x240e540ef8012)) (q (w 0x3ce00482ca81e3 0x572002c0090009 0x240eb40f78012 0x3ee004828e81f3) (w 0x31207ac00901e9 0x240f940c58012 0x40e00481dc8203 0x58a004c0090025))))) (q (q (q (q (w 0x341358011096e 0x12bc41b4011800e 0x44416879d0027 0x255a008c8c5000e) (w 0x4360288105896e 0x434087c4bd17c5 0x1a2c036410d800e 0x43441688370227)) (q (w 0x46e008800d000e 0x42040c1a50101 0x20b2086c00d021a 0x4e003810d0026) (w 0xd2c04080310385 0x11ec0d2862500a6 0x2062b88087073a 0x13741b08e7b1d49))) (q (q (w 0x9c43a78031092e 0xcd41a187a7148e 0xe0c308853d0ce6 0x34fc05380ef01ba) (w 0x1a2c23d81a50a32 0x21c084810b073a 0x20441d40318ae2 0x20ac41b89d70062)) (q (w 0x434418882d0026 0x3400386970236 0x12f44bc40118022 0x4441a800712aa) (w 0x253c00089568023 0x272009c011000e 0xc6073803b0b86 0x9403384af12c6)))) (q (q (q (w 0x231413585950d12 0x4c008800d021e 0x20bc0008836801b 0x25e2006c011001a) (w 0x4400689610002 0x12cc079813a801b 0x464978e470d0a 0x1cc439082f106cd)) (q (w 0xfc4049823b0fe6 0x6942dc85b70e0e 0x4e27684dd0696 0x1c4aa801112ad) (w 0x24fc00382d68023 0x24ea008c0070022 0x1744bf403b80ba 0xaca02ec011095e))) (q (q (w 0x1740088081895e 0x2f4123809c80bb 0x1a2403381e10caa 0x137c2778bcc810f) (w 0x182c145825f0aae 0x291c5958a6d03b6 0x15c436386cd1342 0x21c493826300fe)) (q (w 0x24e44bf885b1f2e 0x12bc0f48697034a 0x19c01840878256 0x258c4bf85950d12) (w 0x2602018c4af010e 0x20425780310116 0xc6006801100ba 0xec11b85c70145))))))) (q (q (q (q (q (q (w 0x231401283b90006 0x55410380b6804b 0x41c3fe82c7074e 0x9408982b28077) (w 0x17600680110062 0x16ac2ff825514cd 0xb1c39087f31832 0x24b434581a5020e)) (q (w 0x11b41a58939046e 0x21e0d2803a8103 0x9402e8be30101 0x12e400680110062) (w 0x2b449640818022 0x15c400982988117 0x1c34b89431236 0x4e006808b0c4a))) (q (q (w 0x171c0298921010d 0x1a5c045801308f6 0x4e312834b001a 0x2e2043c0b5046d) (w 0x20415980010026 0x44018802500ba 0x1344a44013801a 0x206089816e80bb)) (q (w 0x258a049c4b902dd 0x249c4c085c7005a 0x171c1d4402d9292 0x408880870116) (w 0x4c0408093005a 0x440068031004a 0x442578978801b 0x16c42c4011801a)))) (q (q (q (w 0x340088947126e 0xd840d380cc801b 0x4607180d50dca 0x4e46f84af11d1) (w 0x220a012c007001a 0x2a641b08e5917b6 0xbdc2118387070a 0x1fc23d862500a6)) (q (w 0x443b78e98805b 0x4606a80e308f6 0x3532018c2071531 0x236c012808185ca) (w 0x1c082400d801a 0x87474b82ec804b 0x1ee440085e30c52 0x16b45cf80750e4e))) (q (q (w 0x15cc134834b0152 0x1c012882c810f 0x24742598956804b 0x181437f4093800e) (w 0x152c18183690706 0xc6432385ad1de2 0x2440028621129e 0x24c1e189570002)) (q (w 0x1c497800d0696 0x9607b80250256 0x255c00083c5129d 0x25640068025000e) (w 0x2ec4ab4025800e 0x1c31d86530bae 0x253a049c00d004a 0x24c4ab800100ea))))) (q (q (q (q (w 0x1c00680250c4a 0x24e0038050804b 0x12c441b4025804a 0x29e01284af0147) (w 0x216a054c4ad0049 0x92a056c025095e 0xe6c3da87270d8e 0x91404c84ef0a12)) (q (w 0x33cc4b68491015a 0xd2c4d886290c0e 0x258c05489271f5e 0x9425780a71272) (w 0x26634b8007001a 0xe8442d87010815 0x1c8436887a31886 0x2643f987ed0e62))) (q (q (w 0x29c4b686970696 0x249c7d789630b5a 0x94257800d0152 0x274025802e8133) (w 0x6e402480b2805f 0x15342b18565076a 0x3240dc802e8093 0x3e4c1238054805f)) (q (w 0x25fc00f8049005e 0xe5401c8b47095e 0x12b407b8545082e 0x342eb80250ca6) (w 0x7e04c854101e2 0xd2c53687210081 0xa0c0ce893912da 0x16a40fe80db1f26)))) (q (q (q (w 0x3c420b801f0c76 0x15042568b470a8a 0x1a5c07b84af0132 0x194c00685d7000e) (w 0x249a00fc491004a 0x258a017c827097a 0xba01cc82f096e 0x3434b8087095a)) (q (w 0xe601c801f004a 0x37c03f8c9110cd 0x24c442984ad123e 0x7c0068269078a) (w 0x28a01cc039004a 0x10601280390002 0x4ac49c8f9700f5 0x7c1a582690082))) (q (q (w 0x9401c84ad0002 0x13c40564039801a 0x189400f8075046e 0x24e200fc00d0072) (w 0x275a01cc9190972 0x541dc4041800e 0x7c02e4015918a 0x62024c0250072)) (q (w 0x1a4c01d801984aa 0x11ec18c80530696 0x246c4908091123e 0x12400080050972) (w 0xe402080150c4a 0x94006869701ee 0xf1411b403b803e 0x13c40d080488083)))))) (q (q (q (q (q (w 0x10400a862500ea 0xee00f800d0076 0xa42020c01f02dd 0x66349834b0032) (w 0x1260ac882f0b5a 0x9fc2d6856d0031 0x87c11b4019800a 0x16c10f88528097)) (q (w 0x231402480190096 0xc6403684bd0d0e 0x10400080050122 0x7c012800d01ee) (w 0x94a00cc03b0786 0x434b88c5010e 0x7c01d80190082 0x1d411b401f801a))) (q (q (w 0x403a8b36804b 0x640208625004a 0x1e7a00cc01f001a 0x260400380d109e2) (w 0x255c00c893910b6 0x2904723401f800e 0x7c002801912b6 0x24f2012c007125e)) (q (w 0x34c401dc94d0312 0x7c0028025095e 0x114c09440058032 0x13c44ac402580fa) (w 0x24bc00f885100c2 0x1c00c895b0a4a 0x29ea020c01f095e 0x104028801f0032)))) (q (q (q (w 0x3a429d4049800e 0x9a401287f502d6 0x12e4417802f0a32 0x124340806b097a) (w 0x175c00380510052 0x7c0008005001a 0x10404940258082 0x10400c803a8093)) (q (w 0xee1d4891a8033 0xec2e3808316e9 0x89c13481a50116 0x10401284b901a2) (w 0x12400c800d000a 0x21201dc01f000e 0xec13f891f020e 0x10400380d1044e))) (q (q (w 0x12400c84b9004a 0x3400f8001000a 0x1600380130003 0x4002808111b5) (w 0x2940da815e8003 0x3dc019893b000b 0x1e000810101f6 0x3dc019800512fd)) (q (w 0x16000810101f6 0x27418281270129 0x6d4052897b031a 0x2c4259815f16ba) (w 0x3dc06b8033000a 0x54000810101f6 0x3140104005800e 0x407d80f70196))))) (q (q (q (q (w 0x36584892e800f 0x1449b89390226 0x66657868c8027 0x2bfc00284e30025) (w 0x1200fc0050026 0x2242012c01317c6 0x4c00f80250226 0x29400c4005800a)) (q (w 0x4e058815f036a 0x40407b80331272 0x400285d701f6 0x49401a801c8033) (w 0x2940da80c105b6 0x40407b803312fe 0x7e00080fb0206 0xcc009814f0031))) (q (q (w 0x175c07d810101ee 0x72009c001000a 0x6d406082db1102 0x40c08080f70066) (w 0x24e200cc00101f6 0x7a00ec013095e 0x4c257801d17c6 0x40400c80a48027)) (q (w 0x8bc047401d8002 0x40407d80f7008a 0xf041b8401f8002 0x10c140806307e6) (w 0x220407c802580be 0x1a3400f8191013e 0x66405884c1181a 0x3dc15d80191272)))) (q (q (q (w 0x142eb80fb0206 0x7400080d70026 0x6f44e5800a8033 0x141c282834d068e) (w 0x16b4173855d0f72 0x5e4218819d0a7a 0x2d1c49e856d073a 0x12e4698803902be)) (q (w 0x7449d80191272 0x24cc4798931125a 0x40407b80d70066 0x1400080fb0206) (w 0x4c00a400b8026 0x13400540158016 0x9200cc0131292 0x27c05f80f90056))) (q (q (w 0x1a34260801f0322 0x142eb810301ae 0x2c400a863b0026 0x57c0da8057000e) (w 0xcc08080fb01ee 0x252003c0010032 0x2f2c17380fd0686 0x11ec02d884b073a)) (q (w 0x34c405c888b1ace 0x57c0ce80070972 0x4c00580150032 0x40407b80d70066) (w 0x16002800101f6 0x294046807100dd 0x32c075811901ea 0x24e2003c0010922)))))))) (q (q (q (q (q (q (w 0x24ec000893703be 0x33c09380968017 0x12cc49789190282 0x24e407684af04fa) (w 0x35c49880050016 0xd0c01b400b8002 0x24bc09380d3012a 0x1d6c68284af127a)) (q (w 0x35c49888f30922 0x12cc48c807f0016 0x24e413e800501da 0x48404b400b8002) (w 0x4e00080330186 0x4c06781410229 0x12cc48c800b126e 0x24c449c80ed04fa))) (q (q (w 0x2e000800501ae 0xdc41fe80e10141 0x294c2ea8c0d00b2 0x11c42fd824d0392) (w 0xcc12a82671026 0x1654002800101ae 0x1474055864e8027 0xb74039859506e2)) (q (w 0x1c407f81270066 0x17ea00ac0010112 0xec40e48275049a 0x1e44098471002a) (w 0x165400280d700d2 0xcc0448071007a 0x4c7cb8b7b0002 0x5fc038803d033a)))) (q (q (q (w 0x400280330112 0x2c00388370ca6 0x216c01182628027 0x249c03f890d1f2e) (w 0x38401e4015906e 0x29d403d819d019e 0x249c2b8807f0066 0x1400080d712c6)) (q (w 0x1400980148033 0x35c4b184910eb6 0x25fc00389570002 0x2602003c9790016) (w 0x1c4bc897f0012 0x2607f801a800f 0x22009ce53183d 0x3694409807702d6))) (q (q (w 0x400280d704ce 0x31c0f580128013 0xf40fe807701c2 0x2d9472f819d02fe) (w 0x15c43668b2b0012 0x19c41b892704c6 0x165425884ad1f2e 0x25e44b1897f0d12)) (q (w 0x2c00080d70066 0x2a003c005000e 0x1bd2004c957015e 0xd0c63c819d1f2e) (w 0x20dc25689270032 0xcc4bf80090962 0x1c134800b0002 0x2f8c0054007800a))))) (q (q (q (q (w 0x12dc6064007800e 0x25c07280c10392 0x3b400280d7024e 0x722003c001000e) (w 0x2522004c0c1181a 0x2404b400b800e 0x1406b803305be 0x24fa004c00101da)) (q (w 0x5c310868b09c6 0x24b44a3800b01da 0xc2009c0070002 0x1403f802d0022) (w 0x9ac312847b00a6 0x560a580128023 0x18846ce868b0019 0x400a80ed126e))) (q (q (w 0x1a2c08b8050801b 0x5407680070c42 0x5e009800d0002 0x4e44928011009d) (w 0x258408b89550972 0x35c00b89691212 0x340008015000a 0xb3c04d40118026)) (q (w 0xfc1ae800f0033 0xc008801712fa 0x4c00a80ed001a 0x1400080d70066) (w 0x2e0a5800a801b 0x3e04d80270185 0xa6c00480fd03de 0x9a400380330052)))) (q (q (q (w 0x2c0768005001a 0xeb402340118002 0x24c4008800d00ca 0x3f4002827d01ae) (w 0x30c067809b0632 0x24091811d0042 0x3b401982bb0332 0xb3a009c0010016)) (q (w 0x4c49e80d906ba 0x48c08e80210136 0xcc15d81990012 0x2c076800501ae) (w 0x2f745e240138002 0x29541ce80fd0686 0x12f441780090b5a 0x14425c8139005e))) (q (q (w 0x175c00380d70066 0x45c23d800504d2 0x4c135800b01da 0x560008011001a) (w 0x48c08e800f0041 0x26095800901fa 0x141348033002a 0x34000800b01da)) (q (w 0x4408b8012801f 0xd740918018802b 0xaec41d89f7007e 0x3b400280d70066) (w 0x4c00180010016 0x142001c00f0022 0x1c00184bd002a 0x2c07680090016)))))) (w 0x4019800d04d2 0xa 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h32 h44 h46 h58 h59 h64 h78 h79 h106 h108 h114 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3904,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1062 85),(R u101 Z1898 101),(R Z2911 u116 116)⟩,⟨⟨Z162,Z4000,Z162,Z162⟩,(R Z1232 u96 96),(R u57 Z2076 57),Z3296⟩,⟨⟨Z516,Z4090,Z516,Z516⟩,(R u21 Z1449 21),Z2388,Z3522⟩,⟨⟨Z894,(R Z4166 u60 60),Z894,Z894⟩,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),Z3749⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3924,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1103 85),(R u37 Z1959 37),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z333,Z4020,Z333,Z333⟩,(R (R Z1310 u28 28) u58 58),(R u108 Z2198 108),Z3331⟩,⟨⟨Z554,Z4108,Z554,Z554⟩,Z1507,Z2425,Z3579⟩,⟨Z943,Z1775,(R u114 Z2796 114),Z3786⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3943 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1154,Z2011,Z3186⟩,⟨⟨(R u65 Z437 65),(R Z4039 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1363 u28 28) u59 59),(R u108 (R Z2271 u106 106) 108),Z3425⟩,⟨⟨(R u108 Z606 108),Z4126,(R u108 Z606 108),(R u108 Z606 108)⟩,(R (R Z1552 u78 78) u96 96),(R u121 (R u114 Z2516 114) 121),Z3647⟩,⟨Z980,Z1817,Z2838,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3981,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1195,Z2046,(R Z3237 u59 59)⟩,⟨⟨Z473,Z4058,Z473,Z473⟩,(R Z1392 u123 123),(R u46 Z2340 46),Z3491⟩,⟨⟨(R u79 Z773 79),Z4150,(R u79 Z773 79),(R u79 Z773 79)⟩,(R Z1601 u96 96),Z2639,Z3689⟩,⟨Z1017,(R u108 Z1849 108),(R Z2880 u64 64),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3908,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1068 85),(R u46 (R u37 Z1907 37) 46),(R u57 Z2926 57)⟩,⟨⟨Z181,Z4006,Z181,Z181⟩,(R u57 Z1245 57),(R u121 Z2109 121),Z3304⟩,⟨⟨Z528,Z4095,Z528,Z528⟩,(R u85 Z1481 85),(R Z2404 u15 15),Z3546⟩,⟨Z920,Z1730,Z2753,Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3929 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1108 85),(R u37 Z1970 37),(R u57 Z3117 57)⟩,⟨⟨(R Z349 u69 69),Z4024,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1316,Z2211,Z3339⟩,⟨⟨Z558,Z4112,Z558,Z558⟩,(R u32 Z1514 32),Z2429,Z3615⟩,⟨Z953,Z1788,Z2803,Z3792⟩⟩,⟨⟨⟨Z88,(R Z3948 u78 78),Z88,Z88⟩,(R u85 Z1166 85),Z2022,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u65 Z449 65),Z4044,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1367 u59 59),(R u46 (R u37 Z2278 37) 46),Z3433⟩,⟨⟨(R (R Z642 u5 5) u15 15),(R Z4130 u60 60),(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R u32 Z1558 32),(R (R u114 Z2592 114) u122 122),Z3653⟩,⟨Z985,Z1822,Z2842,Z3835⟩⟩,⟨⟨⟨Z141,Z3985,Z141,Z141⟩,(R u32 Z1200 32),Z2051,Z3251⟩,⟨⟨Z477,(R Z4062 u60 60),Z477,Z477⟩,Z1424,(R u46 Z2344 46),Z3501⟩,⟨⟨(R u79 Z810 79),Z4154,(R u79 Z810 79),(R u79 Z810 79)⟩,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R Z2645 u116 116) u123 123),Z3712⟩,⟨(R Z1038 u116 116),(R Z1867 u116 116),(R Z2884 u64 64),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3914,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,(R u46 (R u37 Z1913 37) 46),(R u121 Z2939 121)⟩,⟨⟨Z187,(R Z4011 u60 60),Z187,Z187⟩,(R u121 Z1268 121),Z2170,Z3318⟩,⟨⟨(R u79 Z539 79),Z4099,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u85 Z1488 85),Z2414,Z3568⟩,⟨(R u114 Z924 114),(R u114 Z1754 114),(R Z2776 u50 50),Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3934,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1128,Z1983,(R u121 Z3138 121)⟩,⟨⟨Z400,Z4029,Z400,Z400⟩,(R Z1336 u122 122),(R u108 Z2256 108),Z3378⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4117 u106 106),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1518,(R u108 Z2467 108),Z3619⟩,⟨Z959,Z1800,Z2813,Z3816⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3952 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1170 85),Z2029,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z460,Z4048,Z460,Z460⟩,Z1372,(R u101 Z2317 101),Z3439⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4135,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,Z1571,Z2607,Z3660⟩,⟨Z996,(R Z1839 u44 44),Z2855,Z3854⟩⟩,⟨⟨⟨Z151,Z3991,Z151,Z151⟩,Z1214,Z2056,(R Z3259 u123 123)⟩,⟨⟨Z481,Z4080,Z481,Z481⟩,Z1434,(R u46 Z2348 46),Z3509⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4158,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1659,Z2657,Z3718⟩,⟨(R u21 Z1044 21),(R u37 (R Z1888 u5 5) 37),Z2889,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3920,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1080 21),(R u101 Z1938 101),(R u121 Z2943 121)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4015,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u121 Z1280 121),(R (R Z2193 u44 44) u59 59),Z3323⟩,⟨⟨Z546,(R Z4103 u106 106),Z546,Z546⟩,Z1500,(R u79 Z2418 79),Z3574⟩,⟨(R u114 Z929 114),Z1770,(R u114 Z2792 114),Z3769⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3938,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1133 21),(R u101 Z1996 101),Z3155⟩,⟨⟨(R u1 Z408 1),Z4033,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1340 u122 122),(R u108 Z2266 108),Z3412⟩,⟨⟨(R u108 Z595 108),(R (R Z4121 u60 60) u106 106),(R u108 Z595 108),(R u108 Z595 108)⟩,Z1544,(R u108 Z2480 108),Z3637⟩,⟨Z969,Z1811,Z2824,Z3826⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3957 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1189,Z2035,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z469,Z4053,Z469,Z469⟩,Z1384,(R u46 Z2332 46),Z3452⟩,⟨⟨(R u79 Z755 79),Z4139,(R u79 Z755 79),(R u79 Z755 79)⟩,(R u79 Z1596 79),(R Z2618 u59 59),Z3666⟩,⟨(R Z1013 u28 28),(R Z1844 u44 44),Z2863,Z3873⟩⟩,⟨⟨⟨Z158,(R Z3996 u106 106),Z158,Z158⟩,Z1221,Z2064,Z3291⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4084,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,(R Z1441 u96 96),Z2382,Z3515⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4162 u60 60),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37),Z3724⟩,⟨(R u21 Z1052 21),(R u101 Z1892 101),(R Z2907 u116 116),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3905,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1064 85),(R u101 Z1901 101),(R u57 Z2923 57)⟩,⟨⟨Z164,Z4003,Z164,Z164⟩,Z1235,(R u57 Z2080 57),Z3298⟩,⟨⟨Z520,Z4092,Z520,Z520⟩,(R u21 Z1452 21),Z2390,Z3524⟩,⟨⟨Z897,Z4167,Z897,Z897⟩,Z1712,(R u101 (R u85 Z2742 85) 101),Z3752⟩⟩,⟨⟨⟨Z35,Z3926,Z35,Z35⟩,(R u85 Z1104 85),(R u37 Z1960 37),Z3105⟩,⟨⟨(R u79 Z334 79),Z4021,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1311 u28 28) u58 58),(R u108 Z2200 108),Z3333⟩,⟨⟨(R u79 Z555 79),Z4109,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u32 Z1511 32),(R u79 Z2426 79),Z3602⟩,⟨Z944,Z1782,(R u114 Z2797 114),Z3787⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3944 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),Z2016,Z3188⟩,⟨⟨(R u65 Z441 65),Z4040,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1364 u28 28) u59 59),(R u108 (R Z2272 u106 106) 108),Z3427⟩,⟨⟨(R u108 Z610 108),Z4127,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1553,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3649⟩,⟨Z981,Z1818,Z2839,Z3831⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3982,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1196 32),Z2048,Z3239⟩,⟨⟨Z474,Z4059,Z474,Z474⟩,(R Z1393 u123 123),(R u46 Z2341 46),Z3495⟩,⟨⟨(R u79 Z775 79),(R Z4151 u60 60),(R u79 Z775 79),(R u79 Z775 79)⟩,(R u32 Z1608 32),(R (R Z2641 u116 116) u123 123),Z3707⟩,⟨Z1020,(R u108 Z1853 108),(R Z2881 u64 64),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3909,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1069 85),(R u37 Z1908 37),(R u57 Z2927 57)⟩,⟨⟨Z183,Z4007,Z183,Z183⟩,(R u57 Z1248 57),(R Z2112 u106 106),Z3307⟩,⟨⟨Z532,Z4096,Z532,Z532⟩,(R u85 Z1482 85),(R Z2406 u15 15),Z3563⟩,⟨Z921,(R Z1735 u50 50),Z2767,Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3930,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1109 85),(R u37 Z1971 37),(R u57 Z3118 57)⟩,⟨⟨Z353,Z4025,Z353,Z353⟩,Z1325,(R Z2222 u123 123),Z3341⟩,⟨⟨Z565,Z4113,Z565,Z565⟩,(R u32 Z1515 32),Z2435,Z3616⟩,⟨Z954,Z1796,Z2806,Z3794⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3949 u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1167 85),Z2023,(R Z3206 u122 122)⟩,⟨⟨(R u65 Z450 65),Z4045,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1368,(R u46 (R u37 Z2281 37) 46),Z3434⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4131,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u32 Z1560 32),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3654⟩,⟨Z989,Z1825,Z2849,Z3837⟩⟩,⟨⟨⟨Z146,Z3986,Z146,Z146⟩,Z1201,Z2052,Z3252⟩,⟨⟨Z478,Z4063,Z478,Z478⟩,Z1428,(R u46 Z2345 46),Z3505⟩,⟨⟨(R u79 Z812 79),Z4155,(R u79 Z812 79),(R u79 Z812 79)⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z2646 u123 123),Z3713⟩,⟨(R Z1039 u116 116),(R u37 Z1873 37),(R Z2885 u64 64),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3915 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1077 21),(R u101 Z1932 101),(R u121 Z2940 121)⟩,⟨⟨Z189,(R Z4012 u60 60),Z189,Z189⟩,(R u121 Z1271 121),Z2181,Z3319⟩,⟨⟨Z541,Z4100,Z541,Z541⟩,(R u85 Z1490 85),(R u79 Z2415 79),Z3569⟩,⟨(R u114 Z925 114),(R u114 Z1757 114),(R Z2778 u50 50),Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3935,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1129,(R u101 Z1985 101),(R u121 Z3143 121)⟩,⟨⟨Z402,Z4030,Z402,Z402⟩,(R Z1337 u122 122),(R u108 Z2257 108),Z3399⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z4118 u106 106),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1519,(R u108 Z2468 108),Z3620⟩,⟨Z962,Z1801,Z2814,Z3820⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3954 u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1171 85),Z2030,Z3211⟩,⟨⟨Z462,Z4049,Z462,Z462⟩,Z1375,(R u101 Z2320 101),Z3441⟩,⟨⟨(R u46 Z690 46),Z4136,(R u46 Z690 46),(R u46 Z690 46)⟩,(R u79 Z1591 79),Z2613,Z3661⟩,⟨Z1005,(R Z1840 u44 44),Z2856,Z3861⟩⟩,⟨⟨⟨Z155,Z3993,Z155,Z155⟩,Z1215,Z2057,(R Z3260 u123 123)⟩,⟨⟨Z484,(R Z4081 u106 106),Z484,Z484⟩,Z1435,(R u46 Z2351 46),Z3510⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4159,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),Z2666,Z3719⟩,⟨(R u21 Z1045 21),(R u101 Z1889 101),Z2894,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3921,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1081 21),(R u101 Z1941 101),(R u121 Z2944 121)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4016,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1282,(R (R Z2194 u44 44) u59 59),Z3325⟩,⟨⟨Z548,Z4104,Z548,Z548⟩,(R u32 Z1501 32),Z2420,Z3575⟩,⟨Z930,Z1771,Z2793,Z3773⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3939,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1140 21),(R u101 Z1997 101),Z3158⟩,⟨⟨(R u1 Z417 1),Z4034,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1341,(R u108 Z2267 108),Z3417⟩,⟨⟨(R u108 Z600 108),(R Z4122 u106 106),(R u108 Z600 108),(R u108 Z600 108)⟩,(R (R Z1547 u78 78) u96 96),(R Z2485 u110 110),Z3639⟩,⟨Z970,Z1812,Z2829,Z3827⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3958 u60 60) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1190 32),Z2042,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z470,(R Z4054 u106 106),Z470,Z470⟩,(R Z1389 u123 123),(R u46 Z2333 46),Z3456⟩,⟨⟨(R u79 Z758 79),Z4140,(R u79 Z758 79),(R u79 Z758 79)⟩,Z1597,(R Z2619 u59 59),Z3668⟩,⟨(R Z1014 u28 28),Z1845,Z2866,Z3874⟩⟩,⟨⟨⟨Z159,Z3997,Z159,Z159⟩,Z1227,(R u57 Z2067 57),Z3292⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4085,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,(R Z1443 u96 96),Z2383,Z3517⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4163,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z3742⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1894 101),(R Z2908 u116 116),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3906,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1065 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57)⟩,⟨⟨Z175,Z4004,Z175,Z175⟩,(R u57 Z1239 57),(R u121 Z2102 121),Z3301⟩,⟨⟨Z521,Z4093,Z521,Z521⟩,(R u85 Z1475 85),Z2394,Z3525⟩,⟨(R Z906 u50 50),Z1723,(R u101 (R u85 Z2745 85) 101),Z3754⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3927,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1106 85),(R u37 Z1961 37),(R u57 Z3106 57)⟩,⟨⟨(R u79 Z335 79),Z4022,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1312 u28 28) u58 58),(R u108 Z2201 108),Z3335⟩,⟨⟨(R u79 Z556 79),Z4110,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u32 Z1512 32),(R u79 Z2427 79),Z3613⟩,⟨Z945,Z1783,(R u114 Z2798 114),Z3789⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3945 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),Z2017,Z3193⟩,⟨⟨(R u65 Z446 65),Z4041,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1365 u28 28) u59 59),(R u108 (R Z2273 u106 106) 108),Z3430⟩,⟨⟨(R u108 Z611 108),Z4128,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u32 Z1554 32),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3651⟩,⟨Z982,Z1819,Z2840,Z3832⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3983,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1197 32),Z2049,Z3245⟩,⟨⟨Z475,Z4060,Z475,Z475⟩,Z1422,(R u46 Z2342 46),Z3496⟩,⟨⟨(R u79 Z776 79),Z4152,(R u79 Z776 79),(R u79 Z776 79)⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R Z2642 u116 116) u123 123),Z3708⟩,⟨Z1036,(R u108 Z1855 108),Z2882,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1073 85),(R u46 (R u37 Z1910 37) 46),(R u57 Z2928 57)⟩,⟨⟨Z184,Z4009,Z184,Z184⟩,(R u57 Z1251 57),(R u46 Z2135 46),(R Z3314 u96 96)⟩,⟨⟨(R Z533 u15 15),(R Z4097 u60 60),(R Z533 u15 15),(R Z533 u15 15)⟩,(R u85 Z1484 85),Z2411,Z3564⟩,⟨(R u114 Z922 114),(R Z1737 u50 50),Z2768,Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3931,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1110 85),(R u37 Z1972 37),(R u121 Z3132 121)⟩,⟨⟨Z372,Z4027,Z372,Z372⟩,Z1328,(R u108 Z2254 108),Z3351⟩,⟨⟨Z567,(R Z4114 u106 106),Z567,Z567⟩,(R u32 Z1516 32),(R u46 Z2437 46),Z3617⟩,⟨Z956,Z1797,Z2811,Z3795⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3950 u78 78) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1168 85),Z2025,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z455,Z4046,Z455,Z455⟩,Z1369,(R u37 Z2291 37),Z3436⟩,⟨⟨(R u79 Z656 79),Z4132,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u32 Z1562 32),Z2594,Z3656⟩,⟨Z990,Z1831,Z2850,Z3840⟩⟩,⟨⟨⟨Z149,Z3989,Z149,Z149⟩,(R u32 Z1202 32),Z2054,Z3257⟩,⟨⟨Z479,Z4064,Z479,Z479⟩,Z1429,(R u46 Z2346 46),Z3506⟩,⟨⟨Z830,(R Z4156 u60 60),Z830,Z830⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2653,Z3715⟩,⟨(R Z1040 u116 116),(R u37 Z1875 37),Z2887,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3917,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨⟨Z191,Z4013,Z191,Z191⟩,(R u121 Z1274 121),Z2188,Z3321⟩,⟨⟨(R u79 Z543 79),Z4101,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u85 Z1493 85),Z2416,Z3570⟩,⟨(R u114 Z927 114),(R Z1760 u106 106),(R u114 Z2790 114),Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3936,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1130 21),(R u101 Z1987 101),(R u121 Z3144 121)⟩,⟨⟨Z404,(R Z4031 u60 60),Z404,Z404⟩,(R Z1338 u122 122),(R u108 Z2258 108),Z3401⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z4119 u106 106),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1525,(R u108 Z2478 108),Z3632⟩,⟨Z967,Z1808,Z2815,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3955 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,Z2031,Z3227⟩,⟨⟨Z463,Z4051,Z463,Z463⟩,Z1378,(R Z2325 u110 110),Z3445⟩,⟨⟨(R u46 Z691 46),Z4137,(R u46 Z691 46),(R u46 Z691 46)⟩,Z1592,(R Z2615 u59 59),Z3663⟩,⟨(R Z1010 u28 28),(R Z1842 u44 44),Z2858,Z3866⟩⟩,⟨⟨⟨Z156,Z3994,Z156,Z156⟩,Z1218,Z2058,(R Z3262 u123 123)⟩,⟨⟨Z488,(R Z4082 u106 106),Z488,Z488⟩,Z1436,(R u46 Z2353 46),Z3512⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4160,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2669 u50 50) u60 60),Z3721⟩,⟨(R u21 Z1046 21),(R u101 Z1890 101),Z2900,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3922,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1083 21),(R Z1957 u110 110),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z300,Z4017,Z300,Z300⟩,Z1288,(R (R Z2195 u44 44) u59 59),Z3327⟩,⟨⟨(R u79 Z550 79),Z4105,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u32 Z1503 32),(R u79 Z2421 79),Z3577⟩,⟨Z936,Z1773,Z2794,Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3941 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R u46 Z3166 46)⟩,⟨⟨Z429,Z4036,Z429,Z429⟩,Z1355,(R u108 Z2268 108),Z3420⟩,⟨⟨(R u108 Z601 108),(R Z4123 u106 106),(R u108 Z601 108),(R u108 Z601 108)⟩,(R (R Z1549 u78 78) u96 96),Z2488,Z3641⟩,⟨Z971,Z1813,Z2832,Z3828⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3959 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1191 32),Z2044,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z471,Z4055,Z471,Z471⟩,(R Z1390 u123 123),(R u46 Z2335 46),Z3458⟩,⟨⟨(R u79 Z771 79),Z4148,(R u79 Z771 79),(R u79 Z771 79)⟩,(R u79 Z1598 79),(R Z2620 u59 59),Z3670⟩,⟨(R Z1015 u28 28),(R u108 Z1846 108),Z2869,Z3875⟩⟩,⟨⟨⟨Z160,Z3998,Z160,Z160⟩,(R Z1229 u96 96),(R u57 Z2070 57),Z3293⟩,⟨⟨Z512,Z4086,Z512,Z512⟩,(R Z1445 u96 96),Z2385,Z3519⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4164,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),Z3745⟩,⟨(R u85 Z1060 85),(R u101 Z1895 101),Z2909,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3907 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),Z1905,(R u57 Z2925 57)⟩,⟨⟨Z177,Z4005,Z177,Z177⟩,(R u57 Z1242 57),(R u121 Z2106 121),Z3302⟩,⟨⟨Z522,Z4094,Z522,Z522⟩,(R u85 Z1478 85),Z2399,Z3536⟩,⟨(R Z908 u50 50),Z1727,(R u101 (R u85 Z2746 85) 101),Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3928,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1107 85),(R u37 Z1969 37),(R u57 Z3112 57)⟩,⟨⟨(R u79 Z343 79),(R Z4023 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1314 u28 28) u58 58),(R u108 Z2205 108),Z3337⟩,⟨⟨(R u79 Z557 79),(R Z4111 u60 60),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u32 Z1513 32),(R u79 Z2428 79),Z3614⟩,⟨Z946,Z1785,Z2799,Z3791⟩⟩,⟨⟨⟨Z87,(R Z3947 u78 78),Z87,Z87⟩,(R u85 Z1159 85),Z2019,Z3199⟩,⟨⟨(R u65 Z447 65),Z4043,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1366 u28 28) u59 59),Z2276,Z3432⟩,⟨⟨Z612,Z4129,Z612,Z612⟩,(R u32 Z1557 32),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3652⟩,⟨Z983,Z1821,Z2841,Z3833⟩⟩,⟨⟨⟨Z139,Z3984,Z139,Z139⟩,(R u32 Z1199 32),Z2050,Z3246⟩,⟨⟨Z476,Z4061,Z476,Z476⟩,Z1423,(R u46 Z2343 46),Z3500⟩,⟨⟨(R u79 Z808 79),Z4153,(R u79 Z808 79),(R u79 Z808 79)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z2644 u116 116) u123 123),Z3710⟩,⟨(R Z1037 u116 116),(R u108 Z1859 108),(R Z2883 u64 64),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3912,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z186,Z4010,Z186,Z186⟩,(R u121 Z1265 121),(R (R Z2141 u44 44) u58 58),Z3317⟩,⟨⟨(R Z538 u15 15),(R Z4098 u60 60),(R Z538 u15 15),(R Z538 u15 15)⟩,(R u85 Z1487 85),(R u79 Z2412 79),Z3566⟩,⟨Z923,(R u114 Z1750 114),Z2773,Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3933,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1111 85),(R u37 Z1974 37),(R u121 Z3137 121)⟩,⟨⟨(R Z377 u16 16),Z4028,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1331,(R u108 Z2255 108),Z3359⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z4115 u106 106),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1517,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3618⟩,⟨Z957,Z1799,Z2812,Z3810⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3951 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1169 85),Z2028,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z459,(R Z4047 u60 60),Z459,Z459⟩,Z1370,(R u101 Z2313 101),Z3437⟩,⟨⟨(R u79 Z657 79),Z4134,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1566,Z2604,Z3658⟩,⟨Z992,Z1834,Z2851,Z3841⟩⟩,⟨⟨⟨Z150,Z3990,Z150,Z150⟩,Z1205,Z2055,(R Z3258 u123 123)⟩,⟨⟨Z480,Z4079,Z480,Z480⟩,Z1430,(R u46 Z2347 46),Z3508⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4157 u60 60),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2654,Z3716⟩,⟨(R Z1041 u116 116),(R u37 Z1879 37),Z2888,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3918 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1079 21),(R u101 Z1937 101),(R u121 Z2942 121)⟩,⟨⟨(R Z270 u5 5),Z4014,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1277 121),(R (R Z2191 u44 44) u59 59),Z3322⟩,⟨⟨(R u79 Z544 79),Z4102,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1496,(R u79 Z2417 79),Z3572⟩,⟨(R u114 Z928 114),Z1765,(R u114 Z2791 114),Z3767⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3937 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1131 21),(R u101 Z1995 101),(R u121 Z3150 121)⟩,⟨⟨Z405,Z4032,Z405,Z405⟩,(R Z1339 u122 122),(R u108 Z2259 108),Z3403⟩,⟨⟨Z593,(R Z4120 u106 106),Z593,Z593⟩,Z1533,(R u108 Z2479 108),Z3635⟩,⟨Z968,Z1810,Z2823,Z3825⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3956 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1187 32),Z2034,Z3231⟩,⟨⟨Z466,Z4052,Z466,Z466⟩,Z1381,(R u46 Z2330 46),Z3447⟩,⟨⟨(R Z692 u16 16),(R Z4138 u60 60),(R Z692 u16 16),(R Z692 u16 16)⟩,(R u79 Z1595 79),(R Z2616 u59 59),Z3665⟩,⟨(R Z1011 u28 28),(R Z1843 u44 44),Z2859,Z3868⟩⟩,⟨⟨⟨Z157,(R Z3995 u106 106),Z157,Z157⟩,Z1220,Z2059,(R Z3263 u123 123)⟩,⟨⟨Z499,Z4083,Z499,Z499⟩,Z1440,(R u46 Z2354 46),Z3514⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4161,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 (R u1 Z1677 1) 37),Z2700,Z3722⟩,⟨(R u21 Z1048 21),(R u101 Z1891 101),(R Z2906 u116 116),(R Z3896 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1085 21),Z1958,(R u108 Z3097 108)⟩,⟨⟨(R u79 Z331 79),Z4018,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1305,(R u108 Z2197 108),Z3328⟩,⟨⟨(R u79 Z551 79),Z4107,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u32 Z1504 32),(R u79 Z2424 79),Z3578⟩,⟨Z941,Z1774,Z2795,Z3784⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3942 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1145 21),(R u101 Z2000 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4038,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1358,(R u108 Z2269 108),Z3424⟩,⟨⟨(R u108 Z604 108),Z4124,(R u108 Z604 108),(R u108 Z604 108)⟩,(R (R Z1550 u78 78) u96 96),(R Z2511 u50 50),Z3645⟩,⟨Z972,Z1814,Z2837,Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3960 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1193 32),Z2045,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z472,Z4056,Z472,Z472⟩,(R Z1391 u123 123),(R u46 Z2336 46),Z3488⟩,⟨⟨(R u79 Z772 79),Z4149,(R u79 Z772 79),(R u79 Z772 79)⟩,(R u79 Z1599 79),Z2636,Z3680⟩,⟨Z1016,Z1848,Z2878,Z3876⟩⟩,⟨⟨⟨Z161,Z3999,Z161,Z161⟩,(R Z1230 u96 96),(R u57 Z2074 57),Z3295⟩,⟨⟨Z515,Z4089,Z515,Z515⟩,Z1447,Z2387,Z3521⟩,⟨⟨Z883,(R Z4165 u60 60),Z883,Z883⟩,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2720 21) 37),Z3746⟩,⟨(R u85 Z1061 85),(R u101 Z1896 101),(R Z2910 u116 116),Z3902⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
