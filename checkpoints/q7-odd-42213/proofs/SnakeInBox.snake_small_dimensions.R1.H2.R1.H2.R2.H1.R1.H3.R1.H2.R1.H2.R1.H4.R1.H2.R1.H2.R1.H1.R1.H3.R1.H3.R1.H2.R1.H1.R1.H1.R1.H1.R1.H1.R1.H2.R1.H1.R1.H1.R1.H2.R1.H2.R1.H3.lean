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
private def s2544077 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539313) (lf 57349) (lf 57349)) (lf 10920940892388331929636) (lf 1925327) (lf 140203773255855)) (node (node (lf 40134926082057) (lf 16912449564) (lf 40134926082057) (lf 40134926082057)) (lf 1450033) (lf 123709085556881) (lf 141304224768221)) (node (node (lf 29139004465157) (lf 126456051843126) (lf 29139004465157) (lf 29139004465157)) (lf 855785096552530086) (lf 16846119067) (lf 3457297)) (node (node (lf 999887088542466190) (lf 16644964464) (lf 999887088542466190) (lf 999887088542466190)) (lf 581699) (lf 1892455) (lf 3473729))) (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (lf 876589) (lf 14832738501) (lf 141303419363565)) (node (node (lf 1155085) (lf 15033172003) (lf 1155085) (lf 1155085)) (lf 132503030833321) (lf 1728709) (lf 1720444884026638398)) (node (node (lf 47832446984211) (lf 1925187) (lf 47832446984211) (lf 47832446984211)) (lf 1116994424628740264) (lf 16980386013) (lf 3277083)) (node (lf 1859747) (lf 13758931077) (lf 62129454243913) (lf 3162443))) (node (node (node (lf 13221798021) (lf 10200834072) (lf 13221798021) (lf 13221798021)) (lf 3288703013) (lf 100949364644900102929432590) (lf 1007667)) (node (node (lf 927837190414786694) (lf 98967321215016) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550824083) (lf 14967038151) (lf 141304358904033)) (node (node (lf 14429905047) (lf 16644636744) (lf 14429905047) (lf 14429905047)) (lf 9224227824150620029082) (lf 140202833862863) (lf 3424553)) (node (lf 12148056197) (lf 127008023109831) (lf 13429734148749316948012) (lf 3178845))) (node (node (node (lf 13355901063) (lf 139648178307096) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 62127843418185) (lf 8389615707)) (node (node (lf 82814444134824463330082835) (lf 13087703092) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 846777897163571364) (lf 16711950537) (lf 3293443)) (node (node (lf 14698111123) (lf 138553498501216) (lf 14698111123) (lf 14698111123)) (lf 12819325111) (lf 193520556818512) (lf 3391797)) (node (lf 127005338443943) (lf 12101532530700077023240) (lf 69826572574799) (lf 3457383)))) (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824421) (lf 5436448837) (lf 1974385)) (node (node (lf 92918464454791) (lf 12080021539) (lf 92918464454791) (lf 92918464454791)) (lf 3288703017) (lf 8855446076609906966728) (lf 141304224522429)) (node (node (lf 12147925139) (lf 16644489270) (lf 12147925139) (lf 12147925139)) (lf 855784546461073558) (lf 53332555816989) (lf 3277077)) (node (node (lf 999903581216882830) (lf 17047683198) (lf 999903581216882830) (lf 999903581216882830)) (lf 1630403) (lf 13208364209916567371846) (lf 3178821))) (node (node (node (lf 2483134469) (lf 83572547584016) (lf 2483134469) (lf 2483134469)) (lf 10994736881380318609442) (lf 14832738445) (lf 141303419363505)) (node (node (lf 112709673787525) (lf 876579) (lf 112709673787525) (lf 112709673787525)) (lf 1080961229026328744) (lf 1810581) (lf 141304358887615)) (node (node (lf 10268893331) (lf 2031683) (lf 10268893331) (lf 10268893331)) (lf 4228341811) (lf 1826911) (lf 3440925)) (node (lf 29139809902597) (lf 56630151028807) (lf 893035) (lf 3293515))) (node (node (node (lf 2617319431) (lf 100065759117336) (lf 2617319431) (lf 2617319431)) (lf 7315234829) (lf 14027448463) (lf 1666398938913718322)) (node (node (lf 10035389090457605734408) (lf 109962437656616) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 169328347856932) (lf 1843415) (lf 141303956250849)) (node (node (lf 153933305790484) (lf 126458199326806) (lf 153933305790484) (lf 153933305790484)) (lf 138551150198964) (lf 14967070935) (lf 3162411)) (node (lf 56628003282983) (lf 7896134315035445444742) (lf 16175177901) (lf 3318163))) (node (node (node (lf 13745036271623) (lf 12080021532) (lf 13745036271623) (lf 13745036271623)) (lf 7449468967) (lf 53331750363153) (lf 17114833147)) (node (node (lf 10403111059) (lf 126455917625396) (lf 10403111059) (lf 10403111059)) (lf 846777897163456660) (lf 1794139) (lf 3416479)) (node (node (lf 1279038238836817932) (lf 131956831289446) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 140200551833775) (lf 17248821457) (lf 3359031)) (node (lf 127005875364007) (lf 14027399367) (lf 110620845065368920025317422) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 6241755205) (lf 62129722695729)) (node (node (lf 84122371432581) (lf 548899) (lf 84122371432581) (lf 84122371432581)) (lf 7583703081) (lf 5839151123) (lf 1153060609606779068)) (node (node (lf 12147925125) (lf 13423370312) (lf 12147925125) (lf 12147925125)) (lf 101717107875993) (lf 68725987057693) (lf 3293463)) (node (lf 1335331) (lf 42336097181701) (lf 13208364209366475784230) (lf 3211591))) (node (node (node (lf 9463472261) (lf 100065222246416) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 5436465223) (lf 1153054011731837136)) (node (node (lf 112161729912964) (lf 16107044899) (lf 112161729912964) (lf 112161729912964)) (lf 3557187603) (lf 52232641470535) (lf 1153061709118423230)) (node (node (lf 14429659287) (lf 17046683715) (lf 14429659287) (lf 14429659287)) (lf 12685107379) (lf 69825498701911) (lf 3227941)) (node (lf 99517413531813) (lf 56630687948871) (lf 1941739) (lf 3178833))) (node (node (node (lf 4764917767) (lf 117657945423896) (lf 4764917767) (lf 4764917767)) (lf 11879686285) (lf 16040845519) (lf 1859795)) (node (node (lf 7674638256168252850316) (lf 11275165736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 169328347742228) (lf 16711950551) (lf 1157563659344281824)) (node (node (lf 12416393367) (lf 16644751446) (lf 12416393367) (lf 12416393367)) (lf 4228341815) (lf 17114587351) (lf 3309867)) (node (lf 30239724199943) (lf 1646665) (lf 16980484269) (lf 3473761))) (node (node (node (lf 40134925950983) (lf 13422362652) (lf 40134925950983) (lf 40134925950983)) (lf 12819243183) (lf 101553901350691461298487312) (lf 17114816699)) (node (node (lf 7748434236364146507923) (lf 16644472884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396149973036711958) (lf 6376087579) (lf 3547567)) (node (node (lf 1279072873654419468) (lf 16107044971) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 21475344432) (lf 13060772241828601151522) (lf 3506487)) (node (lf 8486322024707362447522) (lf 647245) (lf 132507192058063) (lf 3309935)))) (node (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (lf 828759099802173576) (lf 14027432133) (lf 13577312605488510992432)) (node (node (lf 92919001391241) (lf 13422362659) (lf 92919001391241) (lf 92919001391241)) (lf 97318524493969) (lf 14698602707) (lf 69826438225983)) (node (node (lf 47830433718291) (lf 15033983072) (lf 47830433718291) (lf 47830433718291)) (lf 136901614280873) (lf 12839492372788972978204) (lf 3473689)) (node (lf 811043) (lf 13490495621) (lf 130857387704486) (lf 3424585))) (node (node (node (lf 10000375941) (lf 131951059927056) (lf 10000375941) (lf 10000375941)) (lf 1532067) (lf 7449731143) (lf 1153054011731607728)) (node (node (lf 11745239183) (lf 16912449571) (lf 11745239183) (lf 11745239183)) (lf 12550840499) (lf 1540282755446358038) (lf 141304359002353)) (node (node (lf 14429642899) (lf 126457259802696) (lf 14429642899) (lf 14429642899)) (lf 12819325083) (lf 12913288357932669026382) (lf 3309863)) (node (lf 12148088997) (lf 127007486189767) (lf 1941613) (lf 3473751))) (node (node (node (lf 13355786375) (lf 15771828248) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 53331750412361) (lf 17249018041)) (node (node (lf 1543675923) (lf 138549740404776) (lf 1543675923) (lf 1543675923)) (lf 103916265447589) (lf 1843353) (lf 3219847)) (node (node (lf 1269787) (lf 15033262176) (lf 1269787) (lf 1269787)) (lf 8523341871) (lf 53332690051153) (lf 3211569)) (node (lf 88859811084653856798556166) (lf 57729796874249) (lf 1957999) (lf 3309923))) (node (node (node (lf 40134925950981) (lf 876572) (lf 40134925950981) (lf 40134925950981)) (lf 16040452263) (lf 123709085573265) (lf 1711436586065690716)) (node (node (lf 29139004465171) (lf 13087719478) (lf 29139004465171) (lf 29139004465171)) (lf 101717107957927) (lf 14832853203) (lf 3178765)) (node (node (lf 10403111055) (lf 16912449643) (lf 10403111055) (lf 10403111055)) (lf 21475344432) (lf 15839543460) (lf 3350935)) (node (lf 26940786663461) (lf 1679555) (lf 132507191861423) (lf 3441009))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (lf 10920940888539839889416) (lf 1794243) (lf 8855513644349823500462)) (node (node (lf 79790579942186610048679940) (lf 17046683676) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719401) (lf 132505178579089) (lf 139105067180221)) (node (node (lf 10182728842672787832836) (lf 12214689846) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 855785096552530070) (lf 9224371956933029675162) (lf 3522833)) (node (node (lf 999903581619568790) (lf 138554572243056) (lf 999903581619568790) (lf 999903581619568790)) (lf 680003) (lf 61029942616103) (lf 3506497))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (lf 385059) (lf 15906480325) (lf 132507192107217)) (node (node (lf 24740957888517) (lf 15033720928) (lf 24740957888517) (lf 24740957888517)) (lf 132503030833297) (lf 1728661) (lf 141304358985967)) (node (node (lf 47832446984199) (lf 1597547) (lf 47832446984199) (lf 47832446984199)) (lf 1116994424628641944) (lf 139103322218701) (lf 3293467)) (node (lf 1351717) (lf 1613957) (lf 62129454243881) (lf 3195211))) (node (node (node (lf 7231862348606289805445) (lf 10939990040) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288702989) (lf 14027448519) (lf 811091)) (node (node (lf 1187857) (lf 100066832859176) (lf 1187857) (lf 1187857)) (lf 6863008549520194945170) (lf 14430036119) (lf 141304224751857)) (node (node (lf 118209782145159) (lf 138551887888456) (lf 118209782145159) (lf 118209782145159)) (lf 139100906021045) (lf 15101321423) (lf 3457321)) (node (lf 6641602578041397330052) (lf 118211393151111) (lf 13429788191944845393964) (lf 3244381))) (node (node (node (lf 13356032135) (lf 286748) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 62128917192781) (lf 8389615675)) (node (node (lf 10134659219) (lf 109963242962996) (lf 10134659219) (lf 10134659219)) (lf 846777897163571348) (lf 16711950489) (lf 3318163)) (node (node (lf 14698373275) (lf 139653010145376) (lf 14698373275) (lf 14698373275)) (lf 140200551866551) (lf 193520556802128) (lf 3424565)) (node (lf 100616656707719) (lf 12101532530700077006856) (lf 69826572574767) (lf 3506535)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (lf 101716168335525) (lf 6241787981) (lf 62129856946257)) (node (node (lf 110510650499207) (lf 12080930868) (lf 110510650499207) (lf 110510650499207)) (lf 3288702993) (lf 8265082710607389065360) (lf 139104127525053)) (node (node (lf 99516071190661) (lf 138550679928886) (lf 99516071190661) (lf 99516071190661)) (lf 101717107974313) (lf 68725718605853) (lf 3211543)) (node (node (lf 10805780625) (lf 139654889193596) (lf 10805780625) (lf 10805780625)) (lf 1728707) (lf 13208364209916567371814) (lf 3227973))) (node (node (node (lf 2483200005) (lf 9663963152) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 15906480269) (lf 141303419347153)) (node (node (lf 112711552868493) (lf 1925155) (lf 112711552868493) (lf 112711552868493)) (lf 1466419) (lf 1613973) (lf 140204578824383)) (node (node (lf 100615582834835) (lf 2031811) (lf 100615582834835) (lf 100615582834835)) (lf 4228341787) (lf 53332690034775) (lf 3490077)) (node (lf 10773096719422698307588) (lf 56630687899719) (lf 909419) (lf 3342667))) (node (node (node (lf 4764803079) (lf 10201096216) (lf 4764803079) (lf 4764803079)) (lf 11068532859376786243596) (lf 14966972615) (lf 2056419)) (node (node (lf 6493974569610265067656) (lf 117659019165736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 169328347856916) (lf 1761481) (lf 1157564759124410592)) (node (node (lf 1261021641035644936) (lf 14362173526) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 138551150198956) (lf 17114587355) (lf 3195179)) (node (lf 30239321546759) (lf 8486430125394151096454) (lf 139104396091597) (lf 3375457))) (node (node (node (lf 40133315338247) (lf 12214255644) (lf 40133315338247) (lf 40133315338247)) (lf 7449600047) (lf 62127843385361) (lf 16980599003)) (node (node (lf 14161207443) (lf 12080472116) (lf 14161207443) (lf 14161207443)) (lf 1499191) (lf 6376104027) (lf 3449251)) (node (node (lf 10478164980977407000588) (lf 16644882534) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 17114325175) (lf 15101206689) (lf 3408183)) (node (lf 127005338427527) (lf 13490512009) (lf 110621361578709332567638062) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (lf 828759099802173604) (lf 7315497029) (lf 62129722499121)) (node (node (lf 92918464454789) (lf 1597475) (lf 92918464454789) (lf 92918464454789)) (lf 62125695639569) (lf 1761491) (lf 1139548160517701820)) (node (node (lf 810731505810817156) (lf 14362001475) (lf 810731505810817156) (lf 810731505810817156)) (lf 136901614297257) (lf 68725718491165) (lf 3375385)) (node (lf 303139) (lf 1459208065340948484) (lf 127008828350631) (lf 3227975))) (node (node (node (lf 10000343173) (lf 109960827043856) (lf 10000343173) (lf 10000343173)) (lf 1433763) (lf 6376005711) (lf 1153054011731837104)) (node (node (lf 1171471) (lf 16107462768) (lf 1171471) (lf 1171471)) (lf 3959873587) (lf 52232641470487) (lf 1153061708313116862)) (node (node (lf 100615582834823) (lf 17047249022) (lf 100615582834823) (lf 100615582834823)) (lf 12685107355) (lf 69825498701903) (lf 3309861)) (node (lf 95119098552453) (lf 56630687883271) (lf 1958123) (lf 3359063))) (node (node (node (lf 4765048839) (lf 123155503644696) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 16040714383) (lf 1859763)) (node (node (lf 7674638256168252850312) (lf 15771959336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101716973740197) (lf 16711868569) (lf 3162371)) (node (node (lf 10268876937) (lf 138552827412566) (lf 10268876937) (lf 10268876937)) (lf 8523341883) (lf 17114587343) (lf 3326251)) (node (lf 56628540203047) (lf 44535120453641) (lf 15906480301) (lf 3490145))) (node (node (node (lf 13745036271621) (lf 14362001436) (lf 13745036271621) (lf 13745036271621)) (lf 16040468655) (lf 132505178595529) (lf 16846119099)) (node (node (lf 1220629) (lf 138550545711156) (lf 1220629) (lf 1220629)) (lf 1396146124410372118) (lf 8255135771) (lf 3383707)) (node (node (lf 12819112091) (lf 16108052592) (lf 12819112091) (lf 12819112091)) (lf 21475344432) (lf 1892579) (lf 3522871)) (node (lf 8486285992611741450374) (lf 745549) (lf 132507192058031) (lf 3342703)))) (node (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (lf 828759099802157192) (lf 14832771277) (lf 13577312605488510795824)) (node (node (lf 110512261177481) (lf 13423108168) (lf 110512261177481) (lf 110512261177481)) (lf 132503030849705) (lf 14430134419) (lf 1720444884832075870)) (node (node (lf 30238247673863) (lf 15435874371) (lf 30238247673863) (lf 30238247673863)) (lf 136901614280857) (lf 15101305051) (lf 3490073)) (node (lf 1351843) (lf 13490495621) (lf 127008761233574) (lf 3457353))) (node (node (node (lf 11074117765) (lf 16644177936) (lf 11074117765) (lf 11074117765)) (lf 1925307) (lf 5302181903) (lf 1153054011597390000)) (node (node (lf 13892722831) (lf 16912769148) (lf 13892722831) (lf 13892722831)) (lf 12148170899) (lf 1540278906820018198) (lf 141304359002337)) (node (node (lf 118209782145171) (lf 13422649416) (lf 118209782145171) (lf 118209782145171)) (lf 16845889723) (lf 12913288357382577635406) (lf 3326247)) (node (lf 11342749829) (lf 113812943986823) (lf 68727060930637) (lf 3490135))) (node (node (node (lf 11208351879) (lf 131951596797976) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 62127843434569) (lf 17181909176)) (node (node (lf 3422724115) (lf 139649252048936) (lf 3422724115) (lf 3422724115)) (lf 103916265447573) (lf 2040009) (lf 3227907)) (node (node (lf 1270064576834273307) (lf 15772418144) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 69823216705591) (lf 1585320401457348688) (lf 3244337)) (node (lf 88859811120685952352403462) (lf 12101532530700077023300) (lf 69826572574823) (lf 3359079))) (node (node (node (lf 22541666230281) (lf 1925148) (lf 22541666230281) (lf 22541666230281)) (lf 12819226767) (lf 132505178595473) (lf 208915598884972)) (node (node (lf 15944596496389) (lf 109963377180726) (lf 15944596496389) (lf 15944596496389)) (lf 105015777091751) (lf 16846135515) (lf 3244301)) (node (node (lf 12819062935) (lf 16913358972) (lf 12819062935) (lf 12819062935)) (lf 2621488) (lf 15168209060) (lf 3375425)) (node (lf 57727649128487) (lf 1794253) (lf 140203773452495) (lf 3457393))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (lf 10920940892388331929608) (lf 1053962173398220994) (lf 9372026984762365821102)) (node (node (lf 79791760605864921497911300) (lf 11274616867) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719377) (lf 132505178546321) (lf 141304224653533)) (node (node (lf 10182836931262867980292) (lf 15772074038) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 828762948696850582) (lf 1810525) (lf 3358995)) (node (node (lf 999903581619568782) (lf 139654083887216) (lf 999903581619568782) (lf 999903581619568782)) (lf 811075) (lf 61029808365607) (lf 3522881))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (lf 876591) (lf 13758931085) (lf 132507192107185)) (node (node (lf 9887797121270329483268) (lf 15435874339) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030800529) (lf 14161584277) (lf 141304358985919)) (node (node (lf 10256632912558071889926) (lf 16107044931) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1116994424494424216) (lf 16980353229) (lf 3326235)) (node (lf 29140078370853) (lf 1630279) (lf 57731273269289) (lf 3244363))) (node (node (node (lf 1105927) (lf 92369177608216) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 14966989007) (lf 811059)) (node (node (lf 44533509398537) (lf 11274838056) (lf 44533509398537) (lf 44533509398537)) (lf 1482805) (lf 122609976533143) (lf 141304224751841)) (node (node (lf 1253401) (lf 139651399532616) (lf 1253401) (lf 1253401)) (lf 139100905971885) (lf 17114603743) (lf 3506473)) (node (lf 1368103) (lf 127007486173319) (lf 16980517101) (lf 3277149))) (node (node (node (lf 7305658333200028598407) (lf 1335324) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449485359) (lf 53331750395921) (lf 8523833435)) (node (node (lf 10403094675) (lf 117659824472116) (lf 10403094675) (lf 10403094675)) (lf 828761849185206420) (lf 16711753881) (lf 3326211)) (node (node (lf 119859250946194) (lf 15435915366) (lf 119859250946194) (lf 119859250946194)) (lf 17114325179) (lf 15101321425) (lf 3506485)) (node (lf 127005875314855) (lf 13490512069) (lf 69826438291535) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (lf 101716705222823) (lf 7315529805) (lf 62129856946225)) (node (node (lf 92919001325703) (lf 12214255651) (lf 92919001325703) (lf 92919001325703)) (lf 7583703085) (lf 1728595) (lf 1153060609606910172)) (node (node (lf 10268876933) (lf 139650191573046) (lf 10268876933) (lf 10268876933)) (lf 101717107974297) (lf 68725987057741) (lf 3227927)) (node (lf 15100813457) (lf 1859779) (lf 13208337187768711561254) (lf 3293509))) (node (node (node (lf 4630683653) (lf 92368640737296) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 8707854109071898083468) (lf 141303419347121)) (node (node (lf 112711552835717) (lf 1335403) (lf 112711552835717) (lf 112711552835717)) (lf 3691421747) (lf 120960373522580) (lf 1153061709118554334)) (node (node (lf 10268893319) (lf 16912449603) (lf 10268893319) (lf 10268893319)) (lf 8254873627) (lf 69825498701915) (lf 3522845)) (node (lf 10773132748219717271556) (lf 47833655336967) (lf 876643) (lf 3359055))) (node (node (node (lf 1543626759) (lf 13087473688) (lf 1543626759) (lf 1543626759)) (lf 11879686309) (lf 16040714439) (lf 2056403)) (node (node (lf 7674566190327676371080) (lf 123156577386536) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387137825643986964) (lf 2040023) (lf 1157564759124345056)) (node (node (lf 153933305790472) (lf 15772336214) (lf 153933305790472) (lf 153933305790472)) (lf 138551150149804) (lf 140202699579599) (lf 3244331)) (node (lf 56628540153895) (lf 8486466154191170060422) (lf 139104396091565) (lf 3408225))) (node (node (node (lf 22541666164743) (lf 548892) (lf 22541666164743) (lf 22541666164743)) (lf 7449468943) (lf 62128917192721) (lf 16980598971)) (node (node (lf 12013756563) (lf 15772057652) (lf 12013756563) (lf 12013756563)) (lf 34638307581975) (lf 6241869907) (lf 3482023)) (node (node (lf 1279072873654468628) (lf 138553901154406) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 17114325167) (lf 9445746397716005126304) (lf 3424567)) (node (lf 127005875298439) (lf 14027399305) (lf 110621361574202983892762670) (lf 3244399)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (lf 792726454291169416) (lf 7315628109) (lf 62129454063665)) (node (node (lf 110510650499205) (lf 1335363) (lf 110510650499205) (lf 110510650499205)) (lf 7583703057) (lf 1794259) (lf 1153060608667254972)) (node (node (lf 1237015) (lf 14362894422) (lf 1237015) (lf 1237015)) (lf 136901614297241) (lf 12839492374438441861196) (lf 3408153)) (node (lf 319523) (lf 13758963909) (lf 131407143297191) (lf 3375433))) (node (node (node (lf 11074084997) (lf 117657408552976) (lf 11074084997) (lf 11074084997)) (lf 1532079) (lf 7449747535) (lf 1085498367919390896)) (node (node (lf 1215997189231337478) (lf 2031651) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 3691405331) (lf 52232641372183) (lf 1148555359906676926)) (node (node (lf 118209782161559) (lf 117661166649416) (lf 118209782161559) (lf 118209782161559)) (lf 16845873339) (lf 69825364451415) (lf 3211559)) (node (lf 11611218085) (lf 98531217785703672605851654) (lf 1925347) (lf 3408215))) (node (node (node (lf 10134560903) (lf 126454038577176) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 8781650092566125265038) (lf 1728691)) (node (node (lf 7674638256168252833928) (lf 131952670539816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915996995749) (lf 1843401) (lf 3187075)) (node (node (lf 12416458905) (lf 139652339056726) (lf 12416458905) (lf 12416458905)) (lf 4228309039) (lf 9371954918371161194702) (lf 3391789)) (node (lf 56628540137479) (lf 44535120437257) (lf 139104127393965) (lf 3514795))) (node (node (node (lf 22541666164741) (lf 15033171996) (lf 22541666164741) (lf 22541666164741)) (lf 12819226791) (lf 114912858284177) (lf 9372081034554964132026)) (node (node (lf 15944596496403) (lf 139650057355316) (lf 15944596496403) (lf 15944596496403)) (lf 1396149973036613654) (lf 104576584825608357357961242) (lf 3178761)) (node (node (lf 10805764239) (lf 2031723) (lf 10805764239) (lf 10805764239)) (lf 2621502) (lf 15906660517) (lf 3277119)) (node (lf 8486322024707295297670) (lf 12175328519692063703106) (lf 140203907735759) (lf 3375473)))) (node (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (lf 368675) (lf 15906513101) (lf 13577312605488242360368)) (node (node (lf 7379382255801213173892) (lf 14362001443) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132503030849681) (lf 14698569875) (lf 1720444884832075838)) (node (node (lf 47830433718279) (lf 15436636262) (lf 47830433718279) (lf 47830433718279)) (lf 136901614182553) (lf 16980353243) (lf 3522841)) (node (lf 1368227) (lf 1679557) (lf 130857387475110) (lf 3490121))) (node (node (node (lf 13221601413) (lf 139647641436176) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430754) (lf 7449862223) (lf 1007715)) (node (node (lf 13892706439) (lf 17046683683) (lf 13892706439) (lf 13892706439)) (lf 12550856883) (lf 1540282755446259734) (lf 141304358969585)) (node (node (lf 12282159239) (lf 15772221512) (lf 12282159239) (lf 12282159239)) (lf 12550824091) (lf 140202833862875) (lf 3375401)) (node (lf 12148121765) (lf 127008023060679) (lf 68727060930605) (lf 3539287))) (node (node (node (lf 13355835527) (lf 16644243480) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 62128917192783) (lf 2056315)) (node (node (lf 1812127763) (lf 100067638165556) (lf 1812127763) (lf 1812127763)) (lf 101716973625493) (lf 1646745) (lf 3252619)) (node (node (lf 1270064576834265106) (lf 131956428636256) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 69823216672815) (lf 1585320401457348688) (lf 3326257)) (node (lf 100617059377319) (lf 12101424440460528091144) (lf 62129856897103) (lf 3408231))) (node (node (node (lf 40133852274697) (lf 16107044892) (lf 40133852274697) (lf 40133852274697)) (lf 16040583343) (lf 132505178579145) (lf 208915598884956)) (node (node (lf 29139004497941) (lf 117659958689846) (lf 29139004497941) (lf 29139004497941)) (lf 101717107859607) (lf 14967070875) (lf 3293453)) (node (node (lf 14966513807) (lf 17046683755) (lf 14966513807) (lf 14966513807)) (lf 1597507) (lf 129757540286628) (lf 3408193)) (node (lf 57727649128457) (lf 1695939) (lf 140203773452463) (lf 3482023))))) (node (node (node (node (node (lf 548871) (lf 3449251) (lf 548871) (lf 548871)) (lf 10920940892388331913224) (lf 1679437) (lf 9372022478413690945710)) (node (node (lf 84122371432583) (lf 11275624488) (lf 84122371432583) (lf 84122371432583)) (lf 7583703087) (lf 132506252353681) (lf 141304224653501)) (node (node (lf 10268876947) (lf 131953610063926) (lf 10268876947) (lf 10268876947)) (lf 855785096552431766) (lf 68725987057755) (lf 3178773)) (node (node (lf 999903581619536014) (lf 16913465468) (lf 999903581619536014) (lf 999903581619536014)) (lf 1614019) (lf 61029808136231) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (lf 483363) (lf 15906611405) (lf 141303419363537)) (node (node (lf 95117487743109) (lf 15436374118) (lf 95117487743109) (lf 95117487743109)) (lf 797232803100295312) (lf 1810629) (lf 141304358887647)) (node (node (lf 10256777044238822162438) (lf 16107724912) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1531963) (lf 1135030266232520908) (lf 3391773)) (node (lf 24741763391493) (lf 47834058006599) (lf 62129453998121) (lf 3260747))) (node (node (node (lf 1543577607) (lf 98966247473176) (lf 1543577607) (lf 1543577607)) (lf 7315234853) (lf 16040730831) (lf 679987)) (node (node (lf 10035389090457605750792) (lf 13087604776) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1387137825643986964) (lf 999917328870719638) (lf 141304224686305)) (node (node (lf 13745439023113) (lf 123159664394326) (lf 13745439023113) (lf 13745439023113)) (lf 103916332548268) (lf 140202699612375) (lf 3522857)) (node (lf 30239724216359) (lf 127008023044231) (lf 16175177933) (lf 3211615))) (node (node (node (lf 1122313) (lf 11274616860) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 62128917192777) (lf 8523833403)) (node (node (lf 14161191059) (lf 123157382692916) (lf 14161191059) (lf 14161191059)) (lf 846776247694688404) (lf 1117015867253129368) (lf 3350935)) (node (node (lf 51129237020685) (lf 15772467302) (lf 51129237020685) (lf 51129237020685)) (lf 12819292335) (lf 17248821471) (lf 3522869)) (node (lf 127004935774343) (lf 110514274869385) (lf 69826438291503) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (lf 101716705222821) (lf 5436448781) (lf 62129856716849)) (node (node (lf 110512261111943) (lf 12215148598) (lf 110512261111943) (lf 110512261111943)) (lf 3288670225) (lf 6107619411) (lf 1153060609606910140)) (node (node (lf 12147957909) (lf 13422362691) (lf 12147957909) (lf 12147957909)) (lf 136901614297269) (lf 53332555702301) (lf 3277079)) (node (lf 123156108083344) (lf 1613893) (lf 13208364209916567142438) (lf 3342661))) (node (node (node (lf 4630814725) (lf 98965710602256) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 1695823) (lf 132507057660081)) (node (node (lf 112161729937549) (lf 1925283) (lf 112161729937549) (lf 112161729937549)) (lf 3959857203) (lf 1761367) (lf 1153061709118554302)) (node (node (lf 12282175639) (lf 16913031292) (lf 12282175639) (lf 12282175639)) (lf 12819341499) (lf 53332690001999) (lf 3178789)) (node (lf 10773132750418740527108) (lf 56629748359175) (lf 1007723) (lf 3457359))) (node (node (node (lf 2617434119) (lf 109961363914776) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 13893165199) (lf 2056371)) (node (node (lf 7674638247921714299016) (lf 126455112319016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387137825643986964) (lf 1761433) (lf 1157564758855909600)) (node (node (lf 153933305774088) (lf 131955757547606) (lf 153933305774088) (lf 153933305774088)) (lf 1564735) (lf 14967038159) (lf 3260715)) (node (lf 56627600613383) (lf 8486466157489704943750) (lf 16980484301) (lf 3440993))) (node (node (node (lf 40133852209159) (lf 1597468) (lf 40133852209159) (lf 40133852209159)) (lf 11879702695) (lf 101553901283135817486237712) (lf 17114816731)) (node (node (lf 14161240211) (lf 131953475846196) (lf 14161240211) (lf 14161240211)) (lf 1396149973036711974) (lf 6241869851) (lf 3514795)) (node (node (lf 1279072873654468620) (lf 139653412798566) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 1144019321196298414) (lf 1859683) (lf 3473719)) (node (lf 6715398561535624495238) (lf 936859236700815496) (lf 140203907735783) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (lf 828755251310133384) (lf 7315496973) (lf 13577312605488510992464)) (node (node (lf 92919001325701) (lf 1597603) (lf 92919001325701) (lf 92919001325701)) (lf 91882494582086001678942224) (lf 1728659) (lf 2089087)) (node (node (lf 30238247673875) (lf 15033172035) (lf 30238247673875) (lf 30238247673875)) (lf 101716973658265) (lf 12839366271999406604316) (lf 3424537)) (node (lf 417827) (lf 1646789) (lf 130857387704518) (lf 3408201))) (node (node (node (lf 13221568645) (lf 123154966773776) (lf 13221568645) (lf 13221568645)) (lf 1925295) (lf 6375989319) (lf 9445818464107209818288)) (node (node (lf 9731956871) (lf 2031779) (lf 9731956871) (lf 9731956871)) (lf 12282405043) (lf 1540282755446358086) (lf 141304359002361)) (node (node (lf 12282159251) (lf 123158724870216) (lf 12282159251) (lf 12282159251)) (lf 12819325107) (lf 69825364418639) (lf 3227943)) (node (lf 99517145063557) (lf 98531217821735768159698950) (lf 2056427) (lf 3424599))) (node (node (node (lf 11208302727) (lf 10201423896) (lf 11208302727) (lf 11208302727)) (lf 15906218149) (lf 1712209) (lf 137454121795762)) (node (node (lf 1204243) (lf 16644374568) (lf 1204243) (lf 1204243)) (lf 99517816152213) (lf 2040033) (lf 3195139)) (node (node (lf 6789122479188201341064) (lf 126458870415456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8523341879) (lf 1843297) (lf 3178801)) (node (lf 88858040197222780681601030) (lf 57729259970569) (lf 9298240007368015970476) (lf 3539297))) (node (node (node (lf 40133852209157) (lf 15435874332) (lf 40133852209157) (lf 40133852209157)) (lf 11745419407) (lf 132506252353743) (lf 2072701)) (node (node (lf 29138736029715) (lf 12214362166) (lf 29138736029715) (lf 29138736029715)) (lf 11437260579116744491030) (lf 14967087323) (lf 3211529)) (node (node (lf 14966595727) (lf 2031851) (lf 14966595727) (lf 14966595727)) (lf 21475344432) (lf 15839543492) (lf 3326271)) (node (lf 1384489) (lf 1695949) (lf 140203907735727) (lf 3408241)))) (node (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (lf 483373) (lf 14027432077) (lf 13577312604388730732592)) (node (node (lf 7379454317793297612932) (lf 14362632278) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 97318390276241) (lf 1810643) (lf 1720444884831944766)) (node (node (lf 47832447000599) (lf 876611) (lf 47832447000599) (lf 47832447000599)) (lf 833265998702641304) (lf 15101305037) (lf 3162395)) (node (lf 1466531) (lf 13758931077) (lf 1071983720075411622) (lf 3539273))) (node (node (node (lf 11074183301) (lf 10200776728) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 7449731087) (lf 1007699)) (node (node (lf 13892968591) (lf 17046986878) (lf 13892968591) (lf 13892968591)) (lf 12282388627) (lf 14430134471) (lf 141304358969569)) (node (node (lf 14429642887) (lf 131954818023496) (lf 14429642887) (lf 14429642887)) (lf 16845856923) (lf 15101321435) (lf 3408169)) (node (lf 11611185285) (lf 127007083520135) (lf 68726792233005) (lf 3359067))) (node (node (node (lf 11208417415) (lf 138548666662936) (lf 11208417415) (lf 11208417415)) (lf 8707709976289488437388) (lf 53331750395977) (lf 8523849851)) (node (node (lf 5570224147) (lf 12080144436) (lf 5570224147) (lf 5570224147)) (lf 103915996881045) (lf 2039961) (lf 3260675)) (node (node (lf 12550627475) (lf 16644833376) (lf 12550627475) (lf 12550627475)) (lf 11732696719070832541742) (lf 193520556818524) (lf 3375413)) (node (lf 96218610196615) (lf 12101532526851584983048) (lf 62129856897071) (lf 3424615))) (node (node (node (lf 40134926016521) (lf 2031644) (lf 40134926016521) (lf 40134926016521)) (lf 16040452239) (lf 132506252353741) (lf 208915598770268)) (node (node (lf 29138736029701) (lf 123157516910646) (lf 29138736029701) (lf 29138736029701)) (lf 105015642841255) (lf 14698569883) (lf 3244303)) (node (node (lf 855771900466610318) (lf 17047576702) (lf 855771900466610318) (lf 855771900466610318)) (lf 565315) (lf 15839297700) (lf 3440961)) (node (lf 10920688686960707141640) (lf 1794255) (lf 131407143362735) (lf 3506545))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12da4c6c3ab096d 0x224c7c3b10a5e 0x1f3a4c8c1210246 0x265638b8993900e) (w 0xadc18149978abe 0x266e32f869e9333 0x12f24cec63f0d3d 0x267e38986f30f66)) (q (w 0x20743d949a1829a 0x12f44d2c7951347 0x269e1d585a507be 0x1c4c4d4c81d0ed1) (w 0xab40a482f11357 0x26be408880e935b 0x1d400449b18f9a 0x194c2cc49b380da))) (q (q (w 0x26de08f8148936b 0x1a324dcc5db0d39 0x26f633589bb8b8a 0x12e44dfc9a30e25) (w 0x1a7c32082f09383 0x1bbc41087711387 0x27163db87bb0dd6 0x23441d828f11ad)) (q (w 0x191c25c49c7810e 0x272e334868c9393 0x20344e6c81d1035 0x274607e82ca939f) (w 0xaf40b249d38c8e 0x1adc4e549d5857e 0x23c447988f513af 0x23c426d88e293b3)))) (q (q (q (w 0x137c26e894093b7 0x217426d884e93bb 0x204439349df93ba 0x1ca24f1c7cd13c3) (w 0x5c4394c763100e 0x20443be49e5858e 0x1e8a393c72713cf 0x19a434849e99016)) (q (w 0x27b640e87ca93d7 0x27c62b089ef9036 0x192637988030c91 0xc5e18b831b11ad) (w 0x1ee2401c8070ec5 0xc1a4f9c7e10ffa 0xdac0bf49f586d6 0x27e61b5830293ef))) (q (q (w 0x1eca4fdc5c50aed 0x15762ae89fd93da 0x1e0c4ffc7d50fa5 0x1d82501c5611403) (w 0xdc61b88a0593ce 0xcb6279832d02b9 0x12dc279c63f0d35 0x282640887cc940f)) (q (w 0xc5c460831d11e1 0x282e334868e862f 0x1dea506c3570d3d 0x1aec4f54a0f903a) (w 0x284e38581249423 0xbbc50ac9a90ef5 0x6c411e4a1786f2 0xb1e15682c69433))))) (q (q (q (q (w 0x1fd250dc10f1181 0x23c250ec7db103a 0x171434a4a1f821e 0x1b8e37187109443) (w 0x1fda388c6ef0e55 0x6e410d47f79022 0x28963e585609447 0x1f243d44a278de6)) (q (w 0x28a611483f50ea2 0x16cc515c5f70479 0x42415d82e2945b 0x28c6084801c945f) (w 0x10ee21d843f140d 0x10fe11486e70ea5 0xc1a3a9c99d096d 0xd3c1bc4a0783c6))) (q (q (w 0x1c36402870c9467 0xde251ac2b705c5 0x8f251bc5611402 0x20443b04a39849a) (w 0x22dc495801c9477 0x28f62e586949257 0xc1a51fc7d50ec9 0xd8c11e4a4183ba)) (q (w 0x290e507881a86c7 0x28141bd4a4586f2 0x292635b865a948f 0x85a525c3190cb5) (w 0x1f6a526c19b033a 0x199434f4a4f903a 0x294e2e2863094a3 0x140a52ac6550609)))) (q (q (q (w 0x1c440b44a578cd6 0x8a252cc2d10eca 0x148450847518ea2 0x296e0f382189423) (w 0x29762e682a10c75 0x12e252fca431371 0x14440b84a61933a 0xf041dc893494c7)) (q (w 0x299e50a837494cb 0x204a534c3a30039 0x19f416588039006 0x19f2535c0fd0a22) (w 0x4445184a6d9006 0x29be288867c9463 0x15e2538ca050595 0x29d60d18a738b72))) (q (q (w 0x19ea53bc28106f5 0x10742bb49cf939e 0x29ee2448a798832 0x29f6423830f1091) (w 0x29f418a831b11b9 0x80453a861e94fb 0x2a061ab82ee94ff 0xbba541c77b06e9)) (q (w 0x203a542c35714ce 0x2a1e1ba89e793ce 0x2a263b088110e7d 0x2a2e3a088070efd) (w 0x291c1644a8d86f6 0x2a4621185d6951f 0x112c549c4fd0aa9 0x15ea54ac18702fe)))))) (q (q (q (q (q (w 0x19cc32b4a97872e 0x2a6e37888189533 0x144454eca6d0591 0x14c435a8860953f) (w 0x1ecc17784b7069e 0xcfc0c44aa18ed2 0xfd44f487ea9547 0x2a9e1ac8aa58bd2)) (q (w 0x1bbc41087bb0ea5 0xbbc3b687710dd6 0x15e23a9c3570a62 0x201c3db4aa98346) (w 0x12dc556c8211557 0x19043238a0d155f 0x195a3a9c5310ea6 0x1ecc25b848d1546))) (q (q (w 0x8f41bd877b0de6 0x18e4318828104a6 0x29fa551c53110b2 0x1bac37687410ff6) (w 0x1e62376c77f0f02 0x2ac63e78a7f900e 0x2ad62b08ab387c2 0xa442d386ed06f5)) (q (w 0x2114551885b08ce 0xc4c0f482fb05f2 0x6743a9884905fa 0x2a6c33d46ed838a) (w 0xab41778a730ee6 0x7bc18c820b108e 0xbec13a885f1092 0x1acc32e8669069e)))) (q (q (q (w 0x67437688610d5a 0x19a435646ed838a 0x1db6403876c9537 0x1a7c1778aa39042) (w 0x1bb632c86ec956f 0x1b6a55cc07f1051 0x243a68abb900a 0x15ec12b85d6957b)) (q (w 0x95c10d4abf8aee 0x20fa560c5d704a6 0x19d432b4ac38a22 0x1a1c25582e8958b) (w 0x2b1e0dc85790af6 0x2122564c3450479 0x2b360f28acb8ea6 0x1d02567c1c5074a))) (q (q (w 0x2b4e3fc8ad1900e 0x16e40d1861f0402 0x12b256ac5770af6 0xd0c5644ad78a0a) (w 0x2b5256cc2e31593 0x21141488593038a 0x1bac3e7856095ab 0xe3c56dc3db0f32)) (q (w 0x2b3c42285a715aa 0xe9426d884f08ce 0x2b3e26688510a62 0x214429883a515b5) (w 0xfd4283855e95ab 0x17a43f586d90f46 0x20844cd869b06b2 0x14c442588570f9e))))) (q (q (q (q (w 0x2aec3d24adb8cbe 0x123c06f83f50012 0x12dc25e807100f2 0x1bac3cc87b707be) (w 0xe9456a845f15b6 0x14c442588571082 0xd642f44abb90a2 0x2b5632f899b0d36)) (q (w 0x275618189d50311 0x275417f83611589 0x210442c89911092 0x80a4c8c1151096) (w 0x1b7436d8991005e 0x123424783f50f4a 0x1d043db84b7097a 0x117c1ea8adb0dd6))) (q (q (w 0x1a5c4258857038a 0x2b6a1eac85f0a62 0x9c1c883e114fe 0x1bcc4068678958b) (w 0xfd440d84110826 0x1b743f587a515aa 0x264436b86db0db2 0x212c42b848d091e)) (q (w 0x2b5642f865f0d2e 0x1f2c56d84110ab5 0x1ecc3db86f30dd6 0x2b5425e4add8a62) (w 0xf545628add096e 0x214429883a51576 0x1d040ff43d590be 0xa3c2b087cf0dd6)))) (q (q (q (w 0x27c05880ce9577 0x2aec4148ad5003e 0x12f42e4862d0346 0x2b742bb857b096e) (w 0x7141d2838f07ae 0x217c42d853100c6 0x156a1ebc84f108a 0x14c43e78adb0a1a)) (q (w 0x2b164ff85609577 0x2436b86d91425 0x1b6406f84b68db3 0x12f403880790ea6) (w 0x1bac3cc87b707ba 0x7141d283d71576 0x14c4427884b1082 0x19d206fc84510be))) (q (q (w 0xafc32b83030676 0x264400f801d1596 0xfd43d286dd0db6 0x12f4246848f022a) (w 0x2b6c37587b7096e 0x21141ea80df08be 0x21640e2819d074a 0xfdc427884b10ae)) (q (w 0x110c227842f07fe 0x18c1c483c90896 0x217c42885310d2e 0xf5619f867481bf) (w 0x216c3618acd01bd 0x196c0e28581159e 0x113c221844b0dda 0x133442883890792))))))) (q (q (q (q (q (q (w 0x16542c984db109e 0x1ad206fc3a500c6 0x1a9418143d78c9e 0x19f236cc2bf0cae) (w 0x19f24c8c6e9101e 0x2b2e2b18abb9362 0x18fc41f8acd8a22 0x27b64f68768959f)) (q (w 0x158a56ac1650311 0x28641724ac39586 0x1bcc3b482f29433 0x2b761d18abe95b7) (w 0x217a56fc1370039 0x2b3e42d8467159e 0xb2236cc1370db1 0x6e44238ae1855a))) (q (q (w 0x211456085790346 0xf6c1ee85a700ce 0xe3c42d875f0f2a 0x2a82571c859157e) (w 0x211c11e82ad0ce2 0x2b9642c81b9036a 0x1974573c80f0cf5 0xab43cb8aa10dd2)) (q (w 0xba4033884707ba 0x15e42eb825b1582 0x6740f08ae514e6 0x2afc1c7885f038a) (w 0x119c57186f310b2 0x1d141004aa190b6 0x1e742bc86ef0346 0xa4411583db0bae)))) (q (q (q (w 0x2a8442281ef0b4e 0x128400e86d91092 0x2afc56e838f0956 0x7140ce83a50712) (w 0x21642c9859500c6 0xb9236cc85b08ce 0x2b3c36c4aa1856e 0x37c43086b70d7a)) (q (w 0x110c22586ed0cb6 0x21441e483f7089e 0xe2426d884f099a 0x164c2ca8063074a) (w 0x1b6629884b681bf 0x86a376c5b90aed 0xd5c50b4acf8126 0x2b8e15c823c942f))) (q (q (w 0x15e2572c5cf0aed 0xab41774ae98b9e 0x2bb60dc857895d7 0xdba577c9ef0d3d) (w 0xdbe0c381810672 0x3c2372c6e70dc9 0x18b454846e78576 0x15e410d857b04a6)) (q (w 0x8f2548c3190372 0xb94171836104aa 0x195a578c2b71332 0x6fc2bd4af3857a) (w 0x2bde3e6855e95eb 0x1dc43ddc7d50f75 0x2bee15e823c95f3 0x1ecc37987cb0abd))))) (q (q (q (q (w 0x2baa57fc4b715fb 0x68c2bd4b0186ae 0x197c33e4b038592 0x28265048760960b) (w 0x158a583c4670ac1 0x28041ba4b099362 0x19f2586c55f1617 0x28141ba4b0f950e)) (q (w 0x158a589c2cb1623 0x2aec2af4b1588ce 0x2c5e26086b29577 0x203c58cca730cf5) (w 0x2c6e1ba877d0dd2 0x9d417d81ef0416 0x1ab4359865d069e 0x196c26d83c90896))) (q (q (w 0x18c0ce8389099a 0x2c7e3798a82963b 0x19ea590ca6705e9 0x1ba440786ed8dda) (w 0x164c58e4b238efa 0x136c1e44b1d8b2a 0x9bc10681ee964b 0x2ca6338823c964f)) (q (w 0xdec595c9e70cf5 0xa04597c5b9165b 0x2a12598c6390c62 0xc644728b33855a) (w 0x7140ce88fd03de 0xa445468204966b 0x79446580810b4e 0x714598894f166a)))) (q (q (q (w 0x2aa41014a8d8cbe 0xf843ce86ef0e8a 0x175c04085a708ce 0x78431c88cb129e) (w 0x110c546822b04de 0x136c1e4893507ee 0xe941c48955129a 0x164c2ca8063038a)) (q (w 0x169c55a4a8d8cee 0x2cd61d284670102 0x12f459bcaf905e5 0x23ea59cc11f055a) (w 0x230c59a8b3b89b6 0x2cd62988b34967b 0x241a59fc5311671 0x110c31c8b418ea6))) (q (q (w 0xe941c484db0792 0x2d0c3a98b3c9687 0x6741d281ef04de 0x2cf62988063038a) (w 0x1a6c33d860b0ac1 0x1bbc40d880f0fa6 0x1df43c186f30dd2 0x2322305c65f0ef6)) (q (w 0xdec1488b4589b6 0x16f433d4b478c16 0xcfc22781889693 0x12dc24686570cea) (w 0x112c3e586f30f66 0xf242b083ff0802 0xe245a383d108ce 0x2d1e2988677074a)))))) (q (q (q (q (q (w 0x144443e8a770c71 0x2d2e3bd87cb0abe 0x12dc24683d50cad 0x6245a586f30f66) (w 0xffc20084430896 0xe941c483d10792 0x2cc449f43d58cee 0x2cc62ca84430772)) (q (w 0x2c92573c6e915cd 0x2cc603183891662 0xf441e4844f07a9 0xbf417c8b471662) (w 0x197c2988b3d05f6 0x2a342c980630712 0x26bc38a43d58b2a 0x3f4288814f0cfe))) (q (q (w 0xc3c44188f51663 0x18c413785b903de 0x1e725a3c19d0c72 0x2d363a28b4b8faa) (w 0x119c5a7c20507c2 0x26125a8c2910b4e 0x110c0408b51168e 0x236c26d83c9128a)) (q (w 0x7141d2838907aa 0x26121eac59500c6 0x110c31c8b439686 0x2d1e1c484db0792) (w 0x1a6c5a9c60d0cf5 0x1bcc374881b101e 0x15841bd87cb0f9a 0x1d4c47d84670c16)))) (q (q (q (w 0x182e26d85310cbe 0x5245aac0fd1105 0xbcc3b486f30e26 0x243447a811f055a) (w 0xc641068b470c16 0xe9454683d503ca 0xf562ca8063038a 0x53c305c6f10e39)) (q (w 0x37c26683d48e3b 0x158a1eac65b163a 0x1b6c0044a8d88ae 0x1c540a74b1d8dba) (w 0x265e4cb814e968f 0x53a280c50101e1 0x1ec0a64b578102 0x2d6e24c8a9896b3))) (q (q (w 0x18d25aec43f0fe5 0x19e25afc4570b72 0x1f9c2e04b618826 0x2d8e1fa87a10daa) (w 0xc0a5b2c4570c69 0x2d9e0ce81e915f6 0x1d025b4c2b705c1 0xcec32b47419326)) (q (w 0x67411e8b67057a 0x1bc43a3499383d2 0x1dce37887728e8f 0x8f25b5c2bb0039) (w 0x169c1f04b6d83c2 0x2dc60408b6f88ce 0x8a25b9c6f10ecd 0xc3c5504abd957a))))) (q (q (q (q (w 0x2dde558856296eb 0x2de60408b5111dd 0x8a25bdc46707b5 0x19141774b7d8e9a) (w 0xbbc1a786b496ff 0x2e0e04083de9703 0x2daa3d2c7a507e9 0x2dae17482e3036e)) (q (w 0x28625c2c9e70cfd 0x28662db864f066a 0x23525c3c4691079 0x1fea5c4c4670102) (w 0x2e2e3e887fb8ffa 0xf6a5c6c5630c3e 0x1af44c14b8f9562 0x1b0c4c24b918d6e))) (q (q (w 0x2d425c9cb911316 0x174c2bc4b958102 0x19c41058405047a 0xbec35681ef0cde) (w 0x196c58b84c104ea 0x2e5e031819d0712 0x2e663b088110e29 0x1e1430f86f11001)) (q (w 0x2e6e01f82e28de3 0xb8a5cec035013d 0x1ff43cd4b9f84aa 0xb0a5d0c7190f37) (w 0x2e840a740ed81da 0x2a043208a0c9747 0x1bcc5d2c7691036 0x2ea62b087cb174f)))) (q (q (q (w 0x2da25d5cb951185 0x17443494bad861e 0x2ec63bf8378975f 0x2ece0408ba316dd) (w 0x53c5dac9950ac5 0x2ee61878998976f 0x1a7a5ddc5d10af1 0x26ac0a64bbd8c82)) (q (w 0x1b4c00449ab85ea 0x1ff43a146d38daa 0x12ea5dfc7190dab 0x47c1568b37966e) (w 0x2f0e08a84bc9783 0x2f1608a834f1771 0x2f1e15b830f13f1 0x1ad2594c5b71651))) (q (q (w 0x2f2e3378bc98a96 0x2bde374852915ed 0x1c5a5e6c11b0299 0x2f463bf8bcf900e) (w 0x2f561bc8bd38292 0x2f5e2988afd0db1 0x2c9a5ecc6690d5d 0xe245924b27833a)) (q (w 0x232c5ca894e97b7 0x110c1e08a650c72 0x13345ed4a65874a 0x18c0e28a6517bb) (w 0x25125efc0df0b2a 0x2cf446d8be1972a 0x2cf625781c5074a 0xf2422186391686)))))))) (q (q (q (q (q (q (q (w 0x2f645ef84af09b6 0x9d413781e103d2 0x165403181c50712 0x96c1a34b4381be) (w 0x1a44346833317bf 0x2d725f1c657093e 0x1a7c13585e906a6 0x3f443e4b5d8d36)) (q (w 0x1bcc5f2c713029e 0x8f411f8b5d1036 0x6245f1865d0cda 0x23bc46a85310102) (w 0x24fc4b888b1130a 0x113c221844b0c72 0x136c1e48401085e 0x12bc2c985810712))) (q (q (w 0x2f6417c82fd061e 0x6745a181ef05f6 0x37c2ca865b00c6 0x2f9e148837a97c7) (w 0x2c945f4c3b91192 0x1dec3e5856108ce 0x15da5f5c0630712 0xf2420283e50baa)) (q (w 0x19b411e866b0712 0x2e6416645d58b6e 0x3fc0d4814f17db 0x1b7436d80091366) (w 0x276c44c82290e9a 0x1dc0a749b3972a 0x2438b80ff17df 0x1b743e786db0dd6)))) (q (q (q (w 0x8a4233874d0ac2 0x26cc44288c11192 0x8f411f85d50772 0xd642db866d0b56) (w 0x47432b869b06a6 0x18fc3238491133a 0x12dc25e8383091a 0x2fac37987b31036)) (q (w 0x164c0e283a50a62 0x7bc17c830f095e 0x37c32d8063033a 0x236c26d8be08bab) (w 0xe945f185d50db7 0xbec5ec80df038a 0x18c0ce8b4303de 0x2eea2eac5950cb6))) (q (q (w 0x110c52982a9049a 0x18c25783890792 0xdec50787b28dbb 0x164c26d86dc8e9b) (w 0x17562ea85951686 0x18e426d84430791 0x14c44c246dd8712 0xf242258b391536)) (q (w 0xe2426d890711de 0x283e25786dd074a 0x1bcc3af89d31105 0xab45a1c2f30ed2) (w 0x243447a811f1782 0x12dc4e9886a97c3 0x1bcc37487b30ec2 0x119c2b087cb0f9a))))) (q (q (q (q (w 0x14c43a988dd11f6 0xf242258a9b17c2 0x136c25783a50712 0x79418c820d141e) (w 0x165403181c50baa 0x2552106c65b01be 0x112c1568a9b150a 0x13345ed88fd11ca)) (q (w 0x8342ca8063038a 0x175632d831903ca 0x110c5ca8a53129d 0x13344658bdb126a) (w 0xe9410684db0baa 0x37c2ca8063038a 0x12f45e2899c841b 0x14c43d9881b0db2))) (q (q (w 0x239459988fc8bab 0x283e2668531038a 0x253c4658b951269 0x79426684db150b) (w 0x7141d28531141e 0x274c4334a0f8d86 0x1ba43d987610db2 0x15843e587cd0de6)) (q (w 0xe945ca84671182 0xd4c1ac89b2978b 0x206c36c899d0c8e 0x26ce08e81190f66) (w 0x264a5f0c77b17d1 0x12f424689b3047e 0x2f8437987b30db2 0x10042c981c5074a)))) (q (q (q (w 0x794464890f1276 0x4543a684bc9367 0x232414889b30e9b 0x7940e283a5178a) (w 0x26ce03183890792 0x45436c89bf0299 0xd8432b8b67091a 0x67411e866d057a)) (q (w 0x18fc5ae4bc583d2 0x1bcc3d9881b0db2 0x2045e2823f17ca 0x24fc4b888b111de) (w 0x10bc54289b311aa 0x133426d83c90802 0x16041d283890cb2 0x1b0c2c98063038a))) (q (q (w 0x79406f820d141e 0x24143a9894c9367 0x183e3078560978b 0x1ba43be87cd06f6) (w 0x18fc4e9869b0ec2 0x206e3d9881b0db2 0x21c443e84671751 0x2c7c5d24be190d6)) (q (w 0x133447e4b1f86ae 0x2e960e28a0f163e 0x241c2338a271035 0x2e9458f88dd11f6) (w 0x283c4d984db17c2 0x1b0c06f81c5074a 0x2d0c5e0481b841a 0xab42668955023e)))))) (q (q (q (q (q (w 0x23d40e283a5121a 0x37c106881b0d6e 0x283e26d89449367 0x2e4c4d981e50db5) (w 0x37c0e283a51036 0x206e10686b70cee 0x78418c8ac916d5 0x25fc36d89b3833a)) (q (w 0x19dc0e283a51726 0x6740318a310d6e 0x13341e446db8712 0x2cd45a04a278712) (w 0x2cd60e283a503d2 0x6740f782b715b1 0x2cd43a988fa95b3 0x2a1432c8ad903d2))) (q (q (w 0xe9426d8a270782 0x18c51886c3038a 0x206c36d8389033a 0x2b660fb80df041a) (w 0x2e5459ac4db1279 0x7141d28ad912e6 0x2b6610686c301be 0x2eac3e5881d0ba9)) (q (w 0x2a142988ba90ac2 0x232451384670782 0x7141d288d509b6 0x13345e245d580c6) (w 0x2b642ea81e51366 0x1b0c40d8a310db6 0x6741d28389041a 0x83606f8063038a)))) (q (q (q (w 0xaec25680370039 0x93c172821b0caa 0x17565188b6b0362 0x195c0db84970039) (w 0x17545718a3105ca 0xfdc1ff84010a4e 0x286426684db0792 0x164c0f0831916d6)) (q (w 0xe240ce80631462 0x125c0e0801c8bab 0x191c17946db8cae 0xe8c2bd481b8976) (w 0x286659e89829367 0x8d4115820d0695 0x2b6632384ba944f 0x1da63b487b31035))) (q (q (w 0x1acc53286dd1431 0x16540e2865907aa 0xe241e4844b041a 0x7236ec0df00c6) (w 0x195415d84ad0082 0x28c436e82e305d2 0x17541c4819d00c6 0x9bc13a8557041a)) (q (w 0x133451384db03d2 0xfdc2ab820d0a4e 0xe2426683c907fe 0x53236ec06309b6) (w 0x7fa40dc37b17a2 0xcd436d4a199516 0x136c1e48401047a 0x2dd41718255099a))))) (q (q (q (q (w 0x1b740f7830f056e 0x155c1c48a310baa 0x8342c98063033a 0x1b7608f87688db7) (w 0x289e32f8357161d 0x203433d8a750591 0x18fc3b486f30ebe 0x28c61568bc1023e)) (q (w 0x1ad2532c6970d99 0x3fc0a74a7586d6 0x19ec1408b5e95c7 0x1f2c406837b0ac2) (w 0x299c5754b3d8ef6 0x254c59f890a9683 0x2cfc53588729687 0x13345a1865f055a))) (q (q (w 0xe940e280df041a 0x191c535886a967f 0x1b325afc7b30db2 0x83434b85570c12) (w 0x2cf43798b5e96d7 0x23f42988b6b120e 0x13345a1865f167e 0x37c2ca81c5074a)) (q (w 0x190433e4b3d841a 0x1d844078b3f8596 0x2d7e3e68b438dd2 0x3f45b5c5110ac6) (w 0xee447d846710d6 0xdd25d2c90b120e 0x1ad4374834f0efa 0x29ac165865d0ec2)))) (q (q (q (w 0x33c4184bab81fa 0x31414084570142 0xdec2b18a6300ce 0x1df43e6872b029e) (w 0x205c37486ef0e2a 0x1d825e2c511101e 0x3f41658bab15ee 0x202438f4af78a22)) (q (w 0x13c4052815d0df2 0x5b4012828d08c6 0x158c2af82d114c6 0x1cac061814f06f6) (w 0x1c543be87cd0ec6 0x1bac37782770182 0x204c40b8bc50dd2 0xac4157867d101e))) (q (q (w 0x3f42888af70c82 0x1af44838ba510d6 0x1654031890b121a 0x30659e820d01be) (w 0xe941e08a3110e5 0x1bbe06f8593038a 0x1be61c484af1649 0x1bbc37c84cd10e5)) (q (w 0x2552377c0c100c6 0x18fc5e086f9899a 0xe943778af714d6 0xab459e8595038a) (w 0xb2a377c0df0182 0x15e238fc71b147e 0x274c440472b8412 0x47c3b486f30ebe))))))) (q (q (q (q (q (q (w 0x13344a98a319782 0x37c0e283a50dde 0x1582060c0c1041a 0x532377c4bd13fa) (w 0x191c5eb4a3f9742 0x2bde32f851114d6 0x12b259ec0cf031d 0x2bd400e4ba18746)) (q (w 0x8f432b84970942 0x275417f83610cea 0x25ec031819d0712 0x14c44d081150cb2) (w 0x2e540408b911726 0x113c1dc844b1286 0x164c0e283a507fe 0x79446c80df03d2))) (q (q (w 0x275610689530182 0x1ecc3b089d30db1 0x1c4c38a86f30dd2 0xe244ea8b2495eb) (w 0x2f6a4eac4cd00c6 0x1a9433a4b9180c6 0x16dc4c98303045e 0x2a124c9c64f0c9a)) (q (w 0x16e414084bb0c6a 0xb2c33d837b0c8e 0x1ecc3b0880f0efe 0x1c5c37986e90dd6) (w 0x4540a487130e2a 0x7141d286591326 0x110c1ff865d0b26 0x27542668b910772)))) (q (q (q (w 0x37c10680c103ca 0xe8c56f47618b2a 0x193428284ad0712 0x20d2542c65d0cfa) (w 0xb2406786470976 0x3142bd81a30076 0xe8c25685050ac6 0x19c1408137003a)) (q (w 0x1f343b1814d06f6 0x1bac3d987150efa 0x203c40986f30dd2 0xe2408a8a85101a) (w 0x264a374c64d074a 0x3cc37486eb8cb2 0xffc22784430ec2 0x164c031819d1722))) (q (q (w 0x275406f80c1041a 0x128455f46e9899a 0x1b3435a82ff0cae 0x190458142ff8aae) (w 0xa0431a85b90cf6 0x1d7c3bd880d06f6 0x1c5c5aa814e8de7 0x1c5e040877f100e)) (q (w 0x18d42dc8b311105 0x20438b837b0502 0x24d238bc8db128a 0x3f457b814f0102) (w 0xb2c07984ac8ec3 0x191c24685050ec7 0x1f3429886d90abe 0x1e1c3b3880f1022))))) (q (q (q (q (w 0x1d8443947679032 0x37c1dc83c1074a 0x19ec40788110e2a 0x1b3414086350b72) (w 0x16542218557041a 0x1d9c46589d50cbe 0xa0431a85b90cf6 0x1bcc40e87b306f6)) (q (w 0x83436687170cbe 0x110c1e083b90aae 0xe942c9859501be 0x1c5c32f8b2313aa) (w 0x155c2ca85930d9a 0x37c1dc8443041a 0x1ba417f46f393aa 0x16542c986f30d7a))) (q (q (w 0x112c1fb8401041a 0x14c446d42ff8182 0xafc32b46f39196 0x1ba45348717892e) (w 0xe240ce80c105fe 0x2aea17fc59300c6 0x21a2374c5310cbe 0x23d437487618a22)) (q (w 0x238c4608b790d7a 0x71417f88e511e6 0x1b6c10680df074a 0x1ad217fc3b90782) (w 0x1d842b1476786ca 0x23d435e88ef08ce 0x1da440e87cb0ea6 0x23cc47188dd023e)))) (q (q (q (w 0xbfc0f280c111ca 0x83406f83a5038a 0x3061dc83c10db6 0x254c0e28a311215) (w 0x3f457a814e85ff 0x1acc040898b1102 0xbfc18982fb11b2 0x196c47989531286)) (q (w 0xf041dc80c107aa 0x37c2ca83a50896 0x1f5a060c6db041a 0x83607980df8e3a) (w 0x30603180c117b9 0xbfe40b8765167d 0x158a060c4df0181 0x119c37743d59402))) (q (q (w 0x1c7604880cc8db7 0x34a3d9c81d0e79 0x2c4416449938132 0x28c627283c893ab) (w 0x195a534c5111575 0x28c2542c33f067a 0x27a43e34a318896 0x1d9a29dc53b07ea)) (q (w 0x1e0c1bd47678ce2 0x1f4e3e987d513d3 0xa3c1bd4adf8ac6 0xbdc57c84ba95eb) (w 0x2bde12a834a85ef 0xd2a57cc1c105c9 0x264a581c22b046a 0x8bc1a64993854a)))))) (q (q (q (q (q (w 0xc7432d43498692 0x2c5c51886b2869b 0x138c4b14a318712 0xc5418e81ee9623) (w 0x2c4451882750cb6 0x20da518c063033a 0x68c06781ff00f6 0x2c462bb857b0856)) (q (w 0x1da440e873d0522 0x251c31c811f12ba 0xfac42988cd11fe 0xf2427083e907ca) (w 0x1acc337844b080a 0x9dc13a8b170d5e 0x6740e281ef046e 0x18c5938389074a))) (q (q (w 0x20744068b189647 0x23fc4a3811f0ed2 0xd3c58d4b1990a6 0x13841e4844b0d66) (w 0x2c6e1c483a51632 0x2c6c598c4d712c1 0x18c0e2865d0cd2 0xde450a82f49637)) (q (w 0x112c27083c8942b 0x2c8c1058b1b0d5a 0xe242ca85930182 0x2ce44734b3f80c6) (w 0x2cfc42988ff128e 0x71458d86ad0a52 0x2c8c1058a4b074a 0x2c6e2c985950182)))) (q (q (q (w 0x154435685b7172d 0x16542c98b1b0782 0xf942e985769637 0x2ca422584050792) (w 0x1abc35985b70cde 0x2c6c0f482fb162e 0x164c0318389033a 0x258a58bc65b0b2a)) (q (w 0x28c458b8b1b89ae 0x196a518c5950182 0x1c640a74b17861e 0x8143a1c7430ffa) (w 0x108c2bc4b238b4e 0x2c6a59fc57b1673 0x164c55f4b798182 0xe3c1fb86b712b6))) (q (q (w 0x1d143ea879d07be 0x169c1488081040a 0xee449b86bd12ba 0x7141d284df10a6) (w 0x28c45bc86bf0182 0x1ad433786ea9723 0x2de435b85950b26 0x19645b346eb9462)) (q (w 0x10141ca85770ba6 0x18c1c483c90a96 0x1bac5c8895b0b26 0x3045188b790d7e) (w 0x45437584c1022a 0x21d2375cb7906d6 0xdac5bc4b9581fa 0x2e960608b94972f))))) (q (q (q (q (w 0x2e945d5cbd306f5 0x214c35e895d0522 0x28c45bc86bf09be 0x2c92375c6eb0182) (w 0x1bac4738bb90986 0x1afc0318389172e 0x2e440608a3116f2 0x2e7421580ce8dd7)) (q (w 0x11ac2bd8577106e 0xf7c1f0838f08ae 0x10143a287d50f3a 0x2042d3866f040a) (w 0xef426089370d6a 0x7dc4ad8389074a 0x2c4455f43bd90a6 0xfa41f2881d0e7a))) (q (q (w 0x251c1e486dd07d6 0x164c1c483a5077a 0x214c148895b0b2a 0x9bc47f8b9109be) (w 0x1bac0f7827504ee 0x71435e895d0d6e 0x1afc031819d03ee 0xef60608a3116f2)) (q (w 0xb2431f81a31631 0x1d7c47382ad1782 0x214c08f8769103a 0x137c2ea88ff128e) (w 0x25842c983a5038a 0xef446681e50d6e 0x3045188b790d7e 0x4bc18143bd899a)))) (q (q (q (w 0x107431943e9862a 0x20459145938c72 0x1b7604082048bab 0x190c2c446eb8b4e) (w 0xf823cec4bb0ed3 0x2e4069496188d6 0x2c462ed869a9463 0x166a58cc6c90cb5)) (q (w 0x2e6c5d64b238ae6 0x4ec4954b25856e 0x201c410899a96f3 0x1ec41947b78f6e) (w 0x151435848338102 0x18403183049723 0x2e6e2268604972f 0x2e762f285e71451))) (q (q (w 0x16625d2c6430b19 0x201c3fc4bc58ae6 0x162c3ef861917a7 0x2f8631e858897af) (w 0x1f6a3f0c7fd0fc1 0xe942cf47b38f66 0x2bda5f1c5d90fb7 0x2bde17282e3065e)) (q (w 0x12ea3cccbd30f31 0x2e9425d4bd3891a 0x2fa62e2868e97cb 0x2fae4a783ab127d) (w 0x166a51cc2711471 0x192c3574bf180b2 0x2fd632982e097e7 0x2c25fbc65305c9))))))))) (q (q (q (q (q (q (q (q (w 0x1b940044bf98856 0x2fee0f683048dcb 0x163a5fec03b01a9 0xda41b14bff8756) (w 0x300613c830086c7 0xda633483690d5e 0xadc4cc82750609 0x301652186a09807)) (q (w 0x176c30e879907c1 0x2e7c1724c0788d6 0x30263cc861c973f 0x302e0e2834f060d) (w 0x1fde40787f70c31 0x203e148828f1071 0x1e12606c10b15f1 0xd3c18047858f0e))) (q (q (w 0xc1c13b8186981f 0xd8c4cc4c1186ce 0x305612682a89827 0x216a578cc0315e1) (w 0x2b2260bc8290526 0xc0260cc2b706d2 0x201c3ef4c1b80be 0x201e23588288fbf)) (q (w 0x30762e383950aed 0x25aa60fc59f12d5 0x15cc2cb4c218b46 0x30964e7899a9847) (w 0x2ca2613c65f0d39 0x30a635986b10bee 0x1974178834f0d61 0x1e141bc4c2b8c82)))) (q (q (q (w 0x30be325857c985b 0xd943584c318d1a 0x7c2619cb29047a 0x67c16141f1833a) (w 0x19d62db86748587 0xf3a303c5b30c0d 0x16cc30143cf8712 0xf2e1c483ca8c07)) (q (w 0x7ba1e4c3890791 0x6740fa41ef833a 0x7ce0ce81f283eb 0x18121e6c3890799) (w 0x16c42eb46058b66 0x70e0cd81c28baf 0x28e2076c33d01d9 0x16cc5cd433d8336))) (q (q (w 0x170e2d485c29473 0x75a2e0c5a90b81 0x6540ed41d7832a 0x7660ca81d883b7) (w 0xeda1c9c37f0725 0xe041da43b78702 0x17ae2d585ea876b 0x17a22f6c5ab0bd9)) (q (w 0x16b42b845e98b56 0x6ae0c981aa8ae3 0x6b20d7c193035d 0xc3c59241ad8326) (w 0x2b062d88ac0964b 0x2e7221dc5370875 0x16846034b9b8b56 0x1b863708008973b))))) (q (q (q (q (w 0x2236bc6d70011 0x1c1407040098dbe 0x1b7e3a4822881c3 0x8a2382c74b0451) (w 0x1d5412542298e9e 0x1d263d083f48497 0xfd23a5c7a307e9 0x1ea41fa474f8f4e)) (q (w 0xfd63d583f48eab 0x11023d0c7ad0881 0x1efc27a44418f5e 0x15c63ec857089eb) (w 0x1e82070c81d01c1 0x207427a47a1903a 0x92e408824a89eb 0x1102380c7fd0e01))) (q (q (w 0x1f5438d44418ffa 0x1cb63c3872c8e37 0x1b7a381c7870e05 0x20243a446df9012) (w 0x1b5e40586d68e93 0x1d2a382c80b0e09 0x2014398474b9016 0x1cde40287368e63)) (q (w 0x1e4a3c3c8050f15 0x1fbc004478b900a 0x8a63f782288013 0x1bf23a7c7ef0e9d) (w 0x1f2439146fd8f92 0x1e363e4878c8e47 0x1d52370c7c90dc1 0x1de43bb47558f92)))) (q (q (q (w 0x1c963bc87248eef 0x1d7239dc7790e75 0xff400e475d8ef2 0xe2e1c5801c87fb) (w 0x721c3c3870039 0x248c00e47799126 0xdf61be801c8f27 0x721c4c3890039)) (q (w 0xfe400e438d871a 0x100e201801c87f3 0x723d1c8c70039 0x24bc00e47a79222) (w 0x1eae499801c8f53 0x723d6c9270039 0x23e400e47af922a 0x1f2648e801c8f7f))) (q (q (w 0x723eac84d0039 0x238400e47d99232 0x76437801c8fdf 0x101200dc01b0809) (w 0x4420247fd912e 0x5e00b84048023 0x3b2202c8af0ff9 0x6443bc40ed833e)) (q (w 0x1e4e45687928ef3 0xe321bec89506f9 0x6642b8438d8342 0x1e8e44387a28ae3) (w 0x1ea23d3c89b0f4d 0x22fc3d547a99176 0x1eb645987ac8f57 0x1efa3d7c89f0f5d)))))) (q (q (q (q (q (w 0x229c3e447bf911e 0x1f5642187d48f93 0x1fba3ecc8a30fb1 0x219400e47ef9116) (w 0x1ff65b38306803b 0x6a415882af1579 0x24aa402c2d10596 0x25dc00880170036)) (q (w 0x4cc095892a9013 0x20460f2859a9017 0x2076413877305e1 0x18ec33682a1068d) (w 0x21362e286950d1a 0x19c45cf834b05c5 0xaec172486f8c9e 0xd8c18148938372))) (q (q (w 0x238c1d588e8912f 0x12441d68b1c915f 0xb92463c4b9097a 0x7942cc48e1836e) (w 0x187a488c5ef11f3 0x11b4103891595a6 0x32a48cc29300f6 0xf8a13dc27104f6)) (q (w 0x2ddc1f1491d88ce 0x249e29484c69247 0x7260e481cf1579 0x1862497c6690d61) (w 0x2c72499c5b90bb2 0x14b45284abd822e 0x117423183f494a3 0x2d9e07d814e95a7)))) (q (q (q (w 0x2dde0a682ed0409 0x301e2ec85290d59 0x1a6630e86990ac1 0x30d60ca81930401) (w 0x30de24d813901e1 0x2dde3a3860b16ed 0x1a663eb88010d31 0x49e09380090e1d)) (q (w 0x1c3e3aa87e90b85 0x45c61cc2b505e1 0x30f6296855e9877 0xbc261fc5471011) (w 0x9cc60a4c418c8e 0x311633686909887 0x30f2384c0090e11 0x10940584c3d8a12))) (q (q (w 0x31260e6858c988f 0x2022625c4270d21 0x1b82626c54f0a92 0x72c1794c4f81ea) (w 0x2af608d8abc98a3 0x2b5a629c0810299 0x27344e14ad781e6 0x16bc33d89789387)) (q (w 0x16bc33c4c558b52 0x184e309856298af 0x24aa62cc6630cf9 0x2de209cc139027e) (w 0x99434e4b798286 0x9943504c5b84c6 0x3cc0a74c5d84c6 0x318636f875698bf))))) (q (q (q (q (w 0x11bc3d8c7490f61 0x318e35c8a9a88df 0x24ba632c36b125d 0x9e45644c678d72) (w 0xfd2634c19d0b66 0x16a462b475d8eba 0x416384810498af 0x1622028c0510b19)) (q (w 0x142384c437087a 0x2c743ad4051809e 0x31ae04082028eb7 0x1462636c4590f49) (w 0x1d3c58e87c501ea 0x193c3484c6f8f4a 0x16ac34d4c7185ce 0x199c34f4c738b5e))) (q (q (w 0x121431a4c7586a6 0x31e624984ac98ef 0x1a6a63dc08107c1 0x14cc2b08c7d886a) (w 0x32061a9837498ff 0xe1a641c0d90209 0x1b45e64c858082 0x321e0158202979b)) (q (w 0x1b42644c2450cfd 0x322e35886b50bde 0x81a646c1110f51 0x31fa647c14f177e) (w 0x66c6424c918c7a 0x324e0a08308990b 0x1a723f6c7ed0bd1 0x173450546678cce)))) (q (q (q (w 0x27aa64bc345192b 0x26540a649eb8d72 0xa0c14487509933 0x17cc0f485989937) (w 0x327e35c8c96993b 0x6c00880170f5d 0x2ac41f14ca1929a 0x1dd41af4ab18ac2)) (q (w 0xde454582048eeb 0x329632586b49947 0x131a653c78506e9 0x2acc2b14ca98926) (w 0xc240e282029567 0x317c63c4cab8e8e 0x2ac43eb838f0c16 0x31d45144c5f8ac2))) (q (q (w 0x2f3c3bf837498eb 0x32be1b0823c995b 0xde2658cbd1029d 0x26a44e14c05980a) (w 0x1c643cd83e29387 0x1ece3d982029967 0x80a65ac9cd0d3d 0x19ac4044cb7839a)) (q (w 0x32ee1ff85269973 0x1a3a543ca871609 0x9f46194cbd8cda 0x325e64b892f1536) (w 0xf7a65fcbbf0405 0x5c6424cc1871e 0x1ab432585989987 0x165a662c6bd0bde))))))) (q (q (q (q (q (q (w 0x17bc06086ad0c96 0x1f92662c6bd198a 0xdb46144cc78ee6 0x2c3e2888b0e9993) (w 0x1d52595cb2b06e9 0x1e92665c5330a5a 0x157a666c5330a5a 0x1adc5054a019402)) (q (w 0x2efe5df814c999f 0x1adc4974cd1840a 0x1e145bb837899a7 0xa442b087d716ef) (w 0x335e22686b499ab 0x158a66cc4430911 0x14442af446588ca 0x67c0cd82e099b7))) (q (q (w 0xede3c883b699bb 0x53c3c8c9950ac1 0x3386088801c99bf 0x338e3bd89a905e1) (w 0xdea672c1090711 0x33825c2c5bd170a 0xd5c4e14ce18212 0x165c13c81ee9387)) (q (w 0x2f3c5d84ce78b36 0x33a63bd83789763 0x2852675c3571386 0x7346514ced839a) (w 0x33c64e6869c99df 0x333a679c27d0c05 0x297c1bc4c4b9896 0x27bc34d4a5f8cbe)))) (q (q (q (w 0x197c34d49ef8abe 0x172c29289ca99eb 0x17dc1b686ae99ef 0x33ee05b80ca99f3) (w 0x5323aec75d052d 0x1c242b04cfd80de 0x318663082968e13 0x33fe1aa81d305dd)) (q (w 0x2af4680c1d505e5 0x340e3a88b7d0dc2 0x10d621a84310b11 0xf6c48747098e12) (w 0x342682c38106fe 0xdea683c0d30062 0xef42cc4d098516 0x343634b8d0b8b2e))) (q (q (w 0x18422584c50791 0x1a9419d8674898b 0x343e233855a8d4b 0x1582688c7e70b81) (w 0xc40584d1388d2 0xc1a018c0d101a6 0x112c1e74d15822a 0x3466363868c9a2f)) (q (w 0x1a8268dc7fb0c2d 0xeac5ce4d1d904a 0x2fc602b8bf0973b 0x12e268fc3ab1569) (w 0x27f425c4d218c7e 0x207a691c55f13fb 0x14444cd865f1322 0x349e31f8aba9a4b))))) (q (q (q (q (w 0x18c13c859503e5 0x34ae236861e9a53 0xea62ee83a90b11 0x158a696c5db0d41) (w 0x348a697c61d1716 0x19fa698cabb0c7e 0x28742c74b099612 0x34ce4da8300943b)) (q (w 0x15e25d2cba51319 0x166269ac5c9037a 0x3472060c5970182 0x34764c685db0f76) (w 0x196a69bc5730af1 0x15cc2bb4d398d7a 0x34f61c785b91a77 0x300269fc3a51645))) (q (q (w 0x44457c4c0184fa 0x44408487a29a83 0x35160f68b229a87 0x306e15b8c1b1771) (w 0x12f26a3c6c30cb5 0x17c0f94d498756 0x35360e283069a97 0x3026a7caef0abd)) (q (w 0x4743724d518ae6 0x1e941fa88c70232 0xe9c21d87a09aa7 0x10ee4e689a30bc2) (w 0x12f43d0c9f30b11 0x346e2dc8d1a9aab 0x16326abc7310f49 0x1f45ce49f393e6)))) (q (q (q (w 0x268c527879c9ab3 0x356e13781f28f3b 0x14ac6aec48f1a45 0x26c433f4d5f8a0e) (w 0x14342dd8d61962a 0x3596644837a9ac7 0x195a6b3c11f0975 0xab41654d698ae6)) (q (w 0x35b607e886c9ad7 0x5226b7c0fd0291 0x2044624d6d9ada 0x27126b8c319029a) (w 0x24c46b9c53106ae 0xe0c6b3811f0d6e 0x17646a84d758702 0x246c6bcc6a11aef))) (q (q (w 0x34763dd8d1d104a 0x35ee1c183811acd 0x61a6bec5f70d65 0x268c36c4d7f84fe) (w 0x360e243856c9b03 0xee42cb4d858d8e 0x32a6c4c5fb1b0f 0x15043594d8b853a)) (q (w 0x95c0e14d8d8bea 0xe141c08c489b1f 0x17d42a986b29b23 0x365639881aa9b27) (w 0xdea6cbcb730595 0x26fc0a44d998f0a 0x1ca40b649bf8976 0xa0410a47298596)))))) (q (q (q (q (q (w 0xb241bd81c50346 0x2dcc3c282ad1782 0x1ef4305814d00ce 0x47c1c083831ace) (w 0x36462d28d909b37 0x1ac2671cce306e9 0x283219fc33f0672 0xccc1a54d9d8cbe)) (q (w 0x367e09f84c68667 0x5926d0c5c50af1 0x174c0e14da38026 0x369e2ec859c9b4b) (w 0x36a6156835705e1 0x1dcc3058d7111be 0x1b6408f87bd0cb6 0x135c26f89171096))) (q (q (w 0x244c1c18381121e 0xa4460483da9ae3 0x17bc49284670b4e 0xc744628d510bb2) (w 0x138c48789170cb6 0x138e1bf838109ca 0x1c14294823f1865 0x76439a83510dde)) (q (w 0x17f4492846716e2 0x224449088950bde 0x1e6c2c08007123e 0x1dcc17882670f72) (w 0xe041c18d670f7a 0x6e41724007823e 0x36ae16c85789813 0x1ac26d6c07d0299)))) (q (q (q (w 0x1d4a679c6ad19e6 0xd344254daf839a 0x366c425434d9af6 0x14c46ce4d9b91be) (w 0x2ab435e89311b63 0x1b0c498892d0db2 0x2ab61c183810d7a 0x61a6d9c0f30595)) (q (w 0x131a059c34f0166 0x171465e43c38786 0x36d612e85d6997b 0x1a326dbc5730af5) (w 0x47c6d44db98c9a 0x36f612d85d69b77 0x24a26dfca7f0efd 0x268c1a64dc189ae))) (q (q (w 0x14c4498434d91ee 0x2f0408f80070dde 0xc7446f884b055a 0x246c6a8865b1496) (w 0xd343ca8d050b42 0xe0c1c0890f08ce 0x136c6e0891711ee 0x24c4271891a800f)) (q (w 0x35ec36c8d911096 0x34143ca89a3149e 0x136c48784670b4e 0xe0c1c08007118a) (w 0x1e6e0891711ee 0x244a1a6c2910c39 0x1e00384e3899a 0x243a5e0c7fb0c35))))) (q (q (q (q (w 0xe0427284b71a3a 0x35d442585310706 0x245c34b83570d9a 0x23dc00386091b82) (w 0x35ec26f884a9a0b 0x2a446cd4d1d91ee 0x246c462857309be 0xf742d085a700ce)) (q (w 0x34743dc879b07b6 0x1adc26d890f08ce 0x24841c08d051262 0x370448b88f706fe) (w 0x1632003c4e3000e 0x27c43504921949e 0x347625582e49a0b 0x2ab45258d6d11bd))) (q (q (w 0x182c08f8007124a 0x137c4258d7b0f7a 0x35b647b8dc1122e 0x35442f78d711261) (w 0x35b44628d911236 0x2ab46bd87b90fc2 0x1c49288f7095e 0x136c48784df1096)) (q (w 0x1e2718dc1122e 0x3182271c5ef1aa1 0x325a47bc91f1122 0x17e4319491f8d72) (w 0x31860dc8d36955b 0x15da003c0071251 0x85a64bc57b1b1e 0xa446cc4d6d83ca)))) (q (q (q (w 0x35d61b583089ae3 0x1a326bdc6c71441 0x364633485c50d72 0x366e2ec866914e9) (w 0x14844e5c6bb1395 0x370e0f283049b83 0x30b26e2c10f05c9 0x137c4944c2d869e)) (q (w 0x372615582ca9b8f 0x372e18581b91541 0x35d26e6c4ab0af5 0x16240e285d907ae) (w 0x272417943d78b1a 0x374613986049b9f 0x374e0dc82b905c1 0x375620a84eb07e9))) (q (q (w 0x375e1ad835d1451 0x9546ecc0410385 0x192c2bc8ddb8aee 0x1b0c2e28a210d1a) (w 0x163413481d69bbb 0x15cc4084ddf8b12 0xea62d083a89bc3 0x4400b801b0fa9)) (q (w 0x4243734de390b2 0xce40b24de5892e 0x379e1b18bd88673 0x26a408f89c905e1) (w 0xcbc11e4de99346 0x37ae348868d04b6 0x29ba19cc3390301 0xa7c10a4a6f8cbe)))))))) (q (q (q (q (q (q (q (w 0x6aa6f6c0930366 0x1b84398812318a2 0x180a6f7c75116fa 0x29826f8c27f08a6) (w 0x1d4a6f9c3570a62 0x65c16447538756 0x26a46744df58326 0x25c449877899d3)) (q (w 0x372c4424893811a 0xb8c07187789bef 0xc040ee8ac9164a 0x22ac0c88bb91836) (w 0x1de26fcc30f056e 0xadc099812b181a 0x32be0de8cae981b 0x6441b38ac905c2))) (q (q (w 0x37ee18782b71156 0x45407982911755 0x351c4588df9110a 0x37ec5dc8c0d1082) (w 0x4dc3bc4c0d861e 0xadc60d8c0d15f2 0x30361878dfb1772 0x4546fcccad0291)) (q (w 0xc3c60d834f01e6 0x37ec08887789bf7 0xcd45794dfb81c6 0x7a43bc823d01d6) (w 0x306c18081c10ae6 0xdd42d2834f114a 0x1c6c36a87830406 0x654040814d0e32)))) (q (q (q (w 0x2e7c0c988ab0322 0xc3c5ba82b705c6 0x37ec6fb81151bf6 0x37de26d889881d7) (w 0x119c55940eb81d6 0x2ee40848af69bf7 0xc3c15b80eb181a 0x1de4019821a9bfb)) (q (w 0x2bdc18281e31bfa 0x9541278c0d056e 0x6445dc832f047a 0x22ac18780eb1806) (w 0xeac490877a8067 0x226444e83750b4a 0x6640ca84db099a 0x4443bc81ed114a))) (q (q (w 0x2bdc01988850212 0xc3c15b8305181a 0xce0758bb9069e 0xb844558191195d) (w 0xc3c60182b70066 0x1632019c0eb1772 0x3ae0cc81950756 0xcc0c8c4df1081)) (q (w 0x6546354033916a 0x44447042e18326 0x23860f48bc48ef3 0x131a490c6c714a5) (w 0x13cc25c4a538282 0x183463b88b089e7 0x53a5e2c2810bb2 0xa4461a4c0d80f6))))) (q (q (q (q (w 0x31de2e28d3698d7 0x22d2657c65505c9 0x47c1794dfd89ae 0x38060de8bba9bff) (w 0x37da701c4cd1139 0x1dc438d814d0102 0x2104701811f05e6 0x65c0ca865b0636)) (q (w 0x292c4428033111a 0x38162f78bd88637 0x22d218dc31b1169 0x47c4204e078d6e) (w 0x133444e84df1be6 0x1dc43dd8dfd1142 0x65c5408773104e 0x22d4019888d032a))) (q (q (w 0xc6e18d8e07117a 0x249a6fec5b91a6d 0x196a493c115074a 0x14c45884e078d7e) (w 0x6546ff4e098cbe 0x2fdc5484e0b832e 0x53407980670cb6 0x382c3b8871b0292)) (q (w 0x6e418c831b1156 0x2234266889d023e 0x35dc4524e0d8066 0x2102707c69b1622) (w 0x1a6a708c4df1c1a 0x385632f8e138a62 0x119c70bc4e51131 0x2004705861d1082)))) (q (q (q (w 0x31ac39e87471352 0x2214019888d0522 0x227426b88a11c22 0x385c4204e19899a) (w 0x26a45278e0b01d6 0xcc4468c6b0e7a 0x133444e8e11110a 0x31ac6a888a498d7)) (q (w 0x135c4508e190bb2 0x21040a9889298d7 0x292c70685731522 0x168444288a50632) (w 0x31ac18d88ab0b4e 0x1af452541539bee 0x37cc04088bd110a 0x1c6c3dd8827029a))) (q (q (w 0x47c70587710ee6 0x136c44c84df1082 0x135c45081531162 0xcc44684cd113a) (w 0x54e28885628067 0x158a019c0331169 0x11341e4431b88d2 0xb2244ec5991127)) (q (w 0xcc4448a3b0326 0x3f44314193832e 0x22ae1cb84ac90c7 0x169c45284e31161) (w 0x138c4524c6b8b4a 0x136c45088990b4a 0x138e5f388b109ae 0x138e27182e11bed)))))) (q (q (q (q (q (w 0x13545e28e151141 0xb8414788991056 0x16e440f873f186a 0x2dcc40c865f0cf6) (w 0x20ae01988891bea 0xe9c29b8c7d07b9 0x1f9c69d8749071e 0x16942d385c1114a)) (q (w 0x87426d88990102 0x20ac2dc88a91122 0x192433d84ed082a 0x138c45e865f160a) (w 0x1cfc3be8199032e 0x20643af881f0f2e 0x64c45a8df516e6 0x2214271c0331112))) (q (q (w 0x2232276c8b50626 0x65c0ca84ed1bfe 0x22d20cbc1930ed6 0x65c42084ed89be) (w 0x7941a78d32832f 0x221439fc3750bb2 0x382c4158e15111a 0x196c45086bd117a)) (q (w 0x226407588a51632 0x1f743b5877d09b6 0x22d40cb8193103e 0x2992415c4ed1082) (w 0x65c26b865b0cee 0xfd2532c82b116a 0x141c1af852f0eee 0x2c541ba85611ac6)))) (q (q (q (w 0x119c532835f9c16 0x136c26b88991142 0x22a444882270446 0x21043e6876b0efa) (w 0x22d441588b109da 0x1cfc44644ed8326 0x1af445e8e0b1c2a 0x64c40f876b0efa)) (q (w 0x228432d84e3110a 0x1cfe45a819709ae 0x35442ec8e1506bd 0x228439f88b108ce) (w 0x2244113822309ae 0x1f343b5877d1152 0x89e45a8193103e 0x123c1bd850d0eb9))) (q (q (w 0x14c436c855f1a26 0x135c45e88a10bca 0x2244111821d1a72 0x164445883ab1152) (w 0x89c45285a10756 0x65427184db1132 0x1f343da877d0332 0x22d40cb81930fba)) (q (w 0x64e45a819109da 0xb220cbc5ef1a19 0x1b1c4dd419996e6 0x88e35c8be8843b) (w 0x522113c3130cb5 0x47c3b8871b10c6 0xd7e01988891c16 0x222438d8863029d))))) (q (q (q (q (w 0xb82271c0810066 0x138e271874518d6 0x1714276c4a71a75 0x22c4452873f9bba) (w 0xcc17085a70b4a 0xb8626d8899110a 0x119c2828ddd1161 0x1d144ff85610abe)) (q (w 0x138c45e853105c2 0xd7c4468313110a 0x137c42084db1132 0x64c45c80330cb6) (w 0x12b2019c4d71142 0xe9436c435f8c9a 0x22947078de10c7e 0x1b0c45880eb09c7))) (q (q (w 0xcc35b88bd0a62 0x135c45081931172 0x1f2c4e68a4f1346 0x3ac2d084e281d7) (w 0x1d1c4d189cd05c2 0x158444687d70f96 0x136c44c84671752 0x14c436188b1032a)) (q (w 0x22e401986b7117a 0x64426b88a10326 0x3ae20585188067 0x1b62019c0331169) (w 0x64663f84310c7e 0x64e25e8be309e5 0x18ea019c0331c05 0x2d920cac5cb08fe)))) (q (q (q (w 0xcc45a42e18bb2 0x138e6e3884a8067 0x36d22b8c3850ae1 0xc3c60d475d8856) (w 0x20ae35c8e048eef 0x21ba420c5a91ba9 0x19a4625484b8cd2 0x1c3e2d4870e90c7)) (q (w 0x2e12437c3f71975 0x14dc21d4885851a 0x218e35b88628877 0x20ea21dc45b0875) (w 0x313a444c8d70136 0x330a446c03301f6 0x2ae442748918036 0x1aec54d48339066))) (q (q (w 0x22863608d829133 0x373a452c4230d29 0x12ea454c9a91346 0xeac458c4910232) (w 0x22e61b586b0916b 0xcc14b88f70eb5 0x22f65bf858a8eb7 0x52a47bc3ab0b11)) (q (w 0x19a432b414b823e 0x17341a2869494cb 0x2d9608c84b89573 0x2dfe04681e3042d) (w 0x2e163a587c70a71 0x33925d4c3ab0975 0xf942564bc58222 0xad41794be3978a))))))) (q (q (q (q (q (q (w 0x9a42f642b58242 0x30d612081ae9837 0x2ba0d7c72f035d 0x2be25380430852) (w 0x195a214cbf71365 0x17f435a4c4b8d46 0x31ae35b8a9a989f 0x98613082690c39)) (q (w 0x1a6a134c9f11621 0x28a263ec6650a6a 0x32ee01985350a6e 0x1a32661c6bb18c9) (w 0x19442564ce58ba2 0x1584205855e9a67 0x2d760198b5c9b07 0x20125cdc0331735))) (q (q (w 0xcc0e448058066 0x1b4e01986d28393 0x1b5a004c0330011 0xcc37246d78066) (w 0x2c760198b1c8dcb 0x1d42370c0330dc1 0xcc21f47518066 0x2df60198b7c887f)) (q (w 0x1c1236fc0330dbd 0xcc11447058066 0x231e01988c68453 0x31d2093c033024d) (w 0xcc5144c758066 0x326e0198c9a9453 0x412637c03318dd 0xcc64141058066)))) (q (q (q (w 0x2af60198abc9907 0x354a681c0331a05 0xcc6eb4d538066 0xce0198dee9b6b) (w 0x25426e3c4570c75 0x21426eac85d099e 0x37566ea84cd09be 0x89a6ebc4df10b5)) (q (w 0x1ce40ec4def8d86 0x1d3c3e24df58dc2 0xb22075c0eb0e9f 0xa2c51447c5940a) (w 0x26d41824df788de 0x23e62b988f89bff 0x1bd2653cca7104d 0x1cca701c0850da6))) (q (q (w 0x75a702c1ab0dc2 0x242a705cb7d0e6e 0x1872706c90d18d6 0x5c3ec4e0f88ce) (w 0x38464ad801b0022 0x326a70bc6e507e9 0x38661ba837b06a2 0x1a32210c4211149)) (q (w 0x201c42748a58c9e 0x6745b6480790b6 0x3bc27f816496db 0x1d243e0851681df) (w 0xb2c0158e0489ff 0x6fc2bf4e058592 0x284e36b8a12837f 0x386e1158235068d))))) (q (q (q (q (w 0x2da2114c2290ee9 0x14ac3d247758616 0x77457d4b698a5e 0xc4c183830315f7) (w 0xc1c57d88969c3b 0x42c1868af895f7 0x2be61b186b48217 0x12b23bcc30b0ef1)) (q (w 0x194c1a04e1f8222 0x7143ed4e218c96 0xab408f82f09c47 0x389e5a682069c4b) (w 0x165a714c0590791 0x16cc715c59900c6 0x1e2c1da4e2d8b6a 0xf1c6cf43b58f4a))) (q (q (w 0x367e32f89b88f17 0x16d42d883970aed 0x16c455482009c5f 0x16f45144aa98b6a) (w 0x38ce32288f69c63 0xc0a71ac6af12fd 0xf6a6a5c3011a96 0xe3c4a68e378756)) (q (w 0x16d42d88577099a 0x38ee08f88a89c73 0x2f0a71ec11f0979 0x359a5e1c309074a) (w 0x15da71fc2f30c8e 0x8c46ecc5791bb2 0x10a720c5b50b62 0x48425c4e438746)))) (q (q (q (w 0x1b2424386309c8b 0x191c6d94e4792b6 0x14c408f8cea9b67 0x14c46b984bc99d7) (w 0x16d42d88aec9c93 0x256c060897695db 0x359a725c5b50b66 0x13841e44e4d9882)) (q (w 0x25dc716859709a2 0x392c2da84010b66 0x134624784b68803 0x333c35b8a4b068d) (w 0x8ee2d8823b0462 0x14a44bd8cdb10f5 0xd3c1b9878313fe 0x16cc2db86af0d5a))) (q (q (w 0x38e211dc23b0502 0x38bc49e84670b42 0xa041bd877f14fe 0x1af44b9840112ce) (w 0x1ab211dc9770476 0x8ec4ad86bf0a8a 0x8ee4bb85b30b6e 0xc1a270c4d712ed)) (q (w 0x26323a6c2810e9a 0x21ee4d189cd133a 0x1d341a783790ef6 0xeac67589050626) (w 0x253442c893d0a62 0x256c26684df09b6 0x10044b3828109c2 0x8ee11d897f12ee)))))) (q (q (q (q (q (w 0x328a270c30f1c81 0x1d4c4a64ca38102 0xd5c651885909a6 0x16942708905039a) (w 0x121c242895b127a 0x16c42d986590c62 0x234c20089670502 0x8dc11882a9054e)) (q (w 0x1d4e2988d1e89c3 0x1d4c667c4cd1299 0x20420089670b4a 0x1d4e26f8859127a) (w 0x1d341a78a451335 0x33ac29883ab120a 0x18c4361897b199e 0x16cc49e875308ae))) (q (q (w 0x10044b382810b62 0x137c42c88d309c2 0x8dc118823b0552 0x16c42d98e4709b6) (w 0x8c411d82a9054e 0xc223a6c977046e 0x18c23a9c34f022a 0x16c42d984870d82)) (q (w 0x29161d58ba492f7 0x2e961d9812317c9 0xd3c2948457146d 0x1af435786ad0c62) (w 0x25fc4bd895b12ee 0x8ec15382a90e9a 0x8dc2d985b70462 0x2e4211dc2810b62)))) (q (q (q (w 0xaac16442a786d6 0x25ee04082068e9b 0x29125f2c34f1a29 0x1caa522c9a3149e) (w 0x1cae11d85b50b62 0x28a268ac0630795 0x291439e4d1f8bbe 0x16940408531040a)) (q (w 0xa0426d893d199e 0x25fc364895b038a 0x137c42c89670d7a 0x8ec11b82310552) (w 0x1cac46989770802 0xbec2708e348463 0x7c42d985b70cb6 0x100411d82370e56))) (q (q (w 0x15e20f8c23112ee 0x3902118c5b50b62 0x7ba11dcb170626 0x8dc2d985991c5a) (w 0x299c71242378b6a 0xd3c1ab8e348553 0x333a17dc5b30b6e 0xc7442c82fb0552)) (q (w 0x8ec18c88ed120a 0x1dfc5688aa88803 0x7342d1829106f2 0x1004469823712ce) (w 0x7c4319897305f6 0x8ec48285b10b66 0x293c47b42378cb6 0x158413487cb0c7a))))) (q (q (q (w 0x14c42ed84670b42 0x272440e86a08477 0x14c408f83571ae6 0x259c11d8b3484d3) (w 0x25cc2da85b30182 0x256c35b897f0d86 0xbee66782370d8a 0x31ea200c9a31751)) (q (w 0x119c1d580811c4e 0x133426d894d127a 0x168c14884df10b2 0x2bb411888d30346) (w 0x16d42d98d0d12ce 0x1afc4ad86bd12e6 0xaac0cc44e1846e 0x38e40d186570f3e))) (q (w 0x16842bb82310942 0x23b426d893d08ce 0x259c2d885b709c2 0x256c2da85b31a1a) (w 0x8dc35e89730d7e 0x333 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1491011),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,80273342496796),(24,62871669684270893737582734),(25,3456759799952514301659015063176339587286056964),(40,13208337187768711176199),(87,66799497952341330402279557),(89,999887088273317903),(96,1121527164602957921),(111,194065480187912),(112,124824616366432827151122451),(117,2515281262251981717995589676318748),(118,100067639189659),(119,14161494171),(130,19949194611137382822494212),(133,824258249557745797),(147,25994340335139282386731012),(156,136353871487108),(165,10330568524683177787400),(169,1585335794821365789),(200,945892588104301574292467490895),(201,7748727289405614060789395989651478),(202,9445872508951267483824),(203,1148554810352263394),(204,17114800363),(213,1315075283132653572),(214,1315079681179164676),(215,1747425245675167748),(223,129755526832261),(225,810742502202318980),(228,2150190453584585897409895756611588),(235,10846928735012546469894),(236,10847144907794660253702),(237,10847144912193109417990),(247,819750800968704134),(248,1925297),(249,1035923583082487942),(250,1035927981531652230),(262,194073801728008),(270,1139548160853287132),(273,1148557009979580604),(275,140754199961769),(276,38085074311363111413989420),(280,1925284),(283,17181909227),(285,4685981958111478079561),(293,15385070972624821321740),(304,13577312602188096593959),(308,4685968444013389733913),(317,7047444454062500708488),(339,1153061709118447799),(340,391847256133115929),(346,1396163716931960851),(353,837769598330101906),(355,1387138925356941332),(368,1085497264380436561),(379,215426352397781691466688806934),(381,16980582635),(383,1927609366165757972),(395,101715093651496),(397,1585320401322975249),(406,155039394127890),(409,138551150084251),(412,67103426629303556386209934),(414,1053947328648847525),(415,1153061707239088283),(420,16912982196),(422,13577312605488242360361),(431,138003474841748),(433,9408893424920318804130),(436,77380661434325732129390767),(439,76774980719648480066453646),(440,20737146928),(446,80273342496835),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(457,178125984538628),(468,13208377720165357969481),(474,2150187984958800258232302042628102),(475,14462706768234515324934),(478,1121523314164293758),(481,8191322758109539254407),(484,963883583378350214),(485,1035941177416278150),(486,1035945575462789254),(487,1035945575865442438),(490,176478126571600),(491,59488125375526724659727937540952178758),(500,1121500773102272665),(506,15053020595190753755202),(508,923326993851793540),(510,932334193106534532),(512,15237474523479968129046),(513,986377388634980484),(514,119860593524899),(528,1153060606586691772),(532,828761848245551237),(538,13208337187768711651407),(541,15237582624165011775561),(543,1842030525603495980),(544,128452427041132916653998094),(562,1585320401323008017),(567,2271892346101135253292025345753104),(610,122608969900183),(616,1540282755714834502),(625,548888),(630,15839584477),(633,115465033918161135642271766),(634,124826092304153396034289690),(639,262472305979671133941301526556),(640,75868175800576053846638739),(669,311992929939422362203222278210),(686,1544788004811014224),(696,27112816739),(713,1153054011731583152),(736,1639371844329504812),(737,1639378441399271468),(746,34154847844943360432480276),(747,1135039063399170220),(756,13503521126143398363182),(757,13503584177088541343790),(758,13503584176538181550126),(769,1080995317645164718),(770,1144046262788145326),(771,1144045712428351662),(773,3547417),(775,12987016795678822875185),(777,12987016794579311231025),(804,1860053722890649650),(819,1720444884026376251),(826,1144052860663316666),(844,1069618581506773910340428619824),(850,1157563659545428159),(873,1751936540138848260),(874,3481897),(875,1769950938648330244),(876,12618144956902162448454),(877,34155733495849772466618390),(878,89464347903039054343880729),(879,1751958533056086060),(880,1823994134176776196),(881,3318039),(882,1842008532686258180),(883,7748447747163028619411),(884,572025878663102551),(885,89464679944432381115809817),(886,1711492116369088634),(887,3579091736498750930966),(888,11843318661460032880688),(889,9371909852130196578344),(892,139654687866966),(894,3318029),(896,3481873),(897,3547409),(898,1769972931565568044),(900,108211847831768195333365839),(902,3252503),(903,37480722203628425615786028),(904,3514653),(907,137454121574547),(909,3514649),(910,62870046267194771252543621),(911,154484940881940),(913,3318043),(914,3350811),(915,2629917),(916,3394439627832545198100),(918,3547421),(920,3252517),(923,3252519),(925,3350823),(927,9335174030110903140520),(928,2892073),(929,163279154610184),(931,3547433),(932,14352044320389790793794),(933,14499618272979467206722),(934,169336803598372),(935,12876304794493026664514),(936,1819512527466643500),(937,824256599484260375),(938,14942340130748496445506),(941,18610368442077862137924355328336510980),(942,138554573168781),(944,810716658913746996),(945,11364185256784979992626),(947,140203706269883),(948,13208364209916567248966),(950,3449143),(953,3547447),(954,846777347407683748),(955,1121500773102297223),(956,824258249557876869),(962,3547457),(963,3252549),(965,1040453574143393927),(966,3318085),(968,154487894032464),(969,80273342496875),(972,3023177),(973,3481929),(974,124825649627337670324174870),(976,12654961887705280823366),(977,756685010740740136),(978,14610298737421724516418),(979,900800198816596040),(980,1134987379439861884),(981,1143994578694602878),(982,1080944183911415920),(983,963850593599782998),(984,12433582936723997425730),(985,13245230641827243393032),(987,1544804499565822014),(989,3514711),(991,819735405523927094),(994,176475173437476),(996,1035908187637710950),(1001,2891824),(1002,684627416702812184),(1004,1008886589873487968),(1005,1071983720075149383),(1007,3449191),(1008,3481959),(1014,14610325770565971460142),(1015,810728206269186100),(1019,14056927951404959334448),(1021,3481969),(1022,70730683699002957085638806),(1025,3121461),(1026,6247244621162274576897001472032774),(1027,8855337958878606925848),(1028,136354073264332),(1029,1116993323170717828),(1031,131951059410985),(1032,1040455772025577641),(1037,26389956968456),(1038,1724912745834758166),(1045,1148557009375518910),(1049,900803498021822473),(1056,15053034108739421585474),(1061,1148555906038276244),(1062,77380587593326034649776297),(1073,1148557009912176828),(1079,138553499295951),(1085,124826276812127629019258942),(1090,68727060791341),(1092,1117003217700716560),(1094,14942159953224739758086),(1096,8634058124478226407589),(1097,1076477972109123718),(1099,631420148985217471730276384918),(1100,1148557009174143198),(1102,69823804974946436332699782),(1104,77077913344508114605703313),(1106,1153060608667254963),(1108,15237433991081509568534),(1109,120960373563540),(1111,8486403092793753395252),(1112,1540278906014343187),(1114,12618036865012607426579),(1116,1153061709118423223),(1118,886458763938104537795170590758),(1123,983027757818548728225922727940),(1136,130857387352239),(1147,108202919607636519910301769),(1148,130857387352233),(1160,9408924972110828724393),(1162,10957874945921974403120),(1164,279807093712985176152765308945),(1166,99136086640987943144554504),(1167,77078356138430074877026466),(1168,1139543212849635536),(1169,31435650392705809278074888),(1171,968389374981496855),(1173,136349240836228),(1175,1153061709319749822),(1177,13577880128860883583024),(1200,99136086640974748803276808),(1213,89464347903039054343864345),(1222,12618036868861838114889),(1223,12618036870511105556559),(1224,229256563998812),(1225,72845455238512379174199438),(1226,2892057),(1227,3579091739243838603272),(1228,855785096552554646),(1229,1720444885033271358),(1230,1720444882952806462),(1231,1265563178176659478),(1232,3468379737509561810952),(1233,3383639),(1234,2810185),(1235,255044061059611549399232200712),(1236,3383607),(1237,2287643984011888607240),(1238,2287643992258225815572),(1239,3416445),(1240,3121505),(1241,15167946885),(1242,130857387319462),(1243,1261055728110739476),(1244,14093884496544566927422),(1245,1153060609606951132),(1246,1153060609002799323),(1247,3210102802479491235860),(1248,1265563178176757782),(1249,1860056471401062422),(1250,12655038443398636167190),(1251,1116976829422428209),(1252,1540282755446104086),(1253,1148557009039925468),(1254,3383679),(1255,210564866326636),(1256,1387137825643929625),(1257,1387154318519672857),(1258,34088417640484),(1259,1148557009912430812),(1260,8707854093673433104436),(1261,12080185396),(1262,1253448),(1263,589848),(1264,3416349),(1265,2892061),(1266,27807249431208058754859020),(1267,3121473),(1268,3506224),(1269,1148557009375428796),(1270,2892087),(1271,4686022494356415168604),(1272,210562987049040),(1273,12654934865557425012774),(1274,1148519072331514006),(1275,9408663724294946341006),(1276,1148519072331612310),(1277,139104396001476),(1278,1589822351347433494),(1279,3514721),(1280,176478126587996),(1281,176478126587984),(1282,2629941),(1283,7010591510957722353799),(1284,2892085),(1285,1153061709319864508),(1286,1720444884831944759),(1287,139654687866952),(1288,140204712927420),(1289,19949268380100378662846468),(1290,279253416688271382),(1291,571987392601653286),(1292,11843025890646184722440),(1293,756688860037414952),(1294,13614192579538177277990),(1295,136349710721076),(1296,1153060609002799292),(1297,828761849051029640),(1298,226505905651792),(1299,69827377725495),(1300,262470492037476332793191841836),(1301,77077913407565104177053858),(1302,9408924976506190790818),(1303,103366442524819),(1304,7674638264415596716168),(1305,21476401200),(1306,846777897297813652),(1307,436900846270660656),(1308,1144046262788087982),(1309,3416373),(1310,9445872508950931939516),(1311,180871340670984),(1312,7010591510958125162646),(1313,3137857),(1314,124825428261900238379884582),(1315,2531376),(1316,140204713124024),(1317,140754199945385),(1318,101166412488840),(1319,3383655),(1320,1720444883154198590),(1321,999917328870719671),(1322,950360688727212182),(1323,9335052421375286984858),(1324,1955517017344461406220),(1325,8523224521153614774407),(1326,9445872508950126370985),(1327,4686036006804967112752),(1328,115465033918152339079282710),(1329,10478313637148706897932),(1330,1148557008368713906),(1332,563017030140936221),(1333,37783433305389451108917273),(1334,169882936098908),(1335,1711437685778554909),(1336,176475173437460),(1337,15167946861),(1338,1148555359906676919),(1339,2621617),(1340,15168315597),(1341,8855455092055700259016),(1342,1121498015665127448),(1343,3449161),(1344,1396185707164614694),(1345,3375166),(1346,124258908332187),(1347,69827377725502),(1348,2531625),(1349,2629929),(1350,193528073035868),(1351,29140413972516),(1352,636377351706853698213279768712),(1353,9371954918370892693659),(1354,628941247698974383220416757902),(1355,15168250020),(1356,1017933926403367090),(1357,1153061709319880926),(1358,4612235508163019161636),(1359,37783433305389451108974621),(1360,828762948898160788),(1361,3137847),(1362,2271904730338006202848682145497134),(1363,21103766337815877488550785764095967295),(1365,3449175),(1366,9445818463005751771311),(1367,1724930340168548422),(1368,31435650401713008532815880),(1369,31435650392705809278091272),(1370,31435650401713008532832264),(1371,38387896201690914952200230),(1372,9445872508950931742893),(1373,563017030140936284),(1374,14647012062339038109700),(1375,9298240005718211657924),(1376,76171182140342292813521032),(1377,12987192443760871604248),(1378,235851754487888),(1379,9482765988849597718697),(1380,9335106447525834768546),(1381,563017030140919888),(1382,563017030140821533),(1383,6789194545579271790725),(1384,3449129),(1385,123314603042287727034376258),(1386,67103426624814250410000526),(1387,115461875015701),(1388,1540278906014556182),(1389,1860016886029533206),(1390,9298240005718211657861),(1391,53332488618032),(1392,169328482099236),(1393,1261037034399662085),(1394,139103389196484),(1395,229256563998828),(1396,139103389196452),(1397,1396149973036736550),(1398,15772065961),(1399,1589840495638200382),(1400,70728949673533180319285396),(1401,1126024165750956215),(1402,21475172369),(1403,9298019301845659697300),(1404,631424986680973997978596769954),(1405,5172593862300327173842513933123734),(1406,188572754493532),(1407,3579091739247999860806),(1408,1396185707164639270),(1409,16912982191),(1410,208915733127260),(1411,1585329197751713865),(1412,563009333559525456),(1413,2891838),(1414,53332622934078),(1415,563017030140674077),(1416,14093884496544566927454),(1417,34088417640468),(1418,1585329197751697481),(1419,140754199961781),(1420,136905372737720),(1421,139654687866976),(1422,1787965337157812228),(1423,69825297047590),(1424,34088551759894),(1425,15503769766),(1426,1121499673590669445),(1427,833265998501306502),(1428,1148555905367113890),(1429,68727664902206),(1430,68727664902192),(1431,130300517498928),(1432,138555176222816),(1433,69822679785510),(1435,26297162157928486757777430),(1436,124258572869796),(1437,136901412061238),(1438,554660008236449400930075508872),(1439,15168282788),(1440,34088551882790),(1441,1878069770264682516),(1442,136900472537128),(1443,228700096462856),(1444,1711436586065731629),(1445,3514697),(1446,2695465),(1447,257515709381291302889053274120),(1448,34155733401264832295256072),(1449,14020088513050474045489),(1450,1143983578141630485),(1451,1261048030589820948),(1452,1261030437330010129),(1453,1017933926738911410),(1454,7748194942241286634894017040072748),(1455,1589839394112970772),(1456,14020088513049064480837),(1457,277331515939624790701357154348),(1458,12617996332616565071891),(1459,1261023840260128773),(1460,119687567288493311217205314),(1461,4612122911575264960532),(1462,8634116660276118233255),(1463,99136086609449551411879944),(1464,99136086609449551411879961),(1465,3547445),(1466,1121496924677243028),(1467,130870057143775310284791816),(1468,1117010917370028164),(1469,99136086640987943144570948),(1470,1783483730447679532),(1471,6789226070776663449735),(1472,767599902602380218662916603942),(1473,99135754459968184181399577),(1474,311992929976338370547801489474),(1475,9371594577066536345673),(1476,72541747719780215866728457),(1477,3023201),(1478,34156139369260889183748144),(1479,13023869734385554604100),(1480,1153061709118447806),(1481,1157562001888608368),(1482,1008859096646098965),(1483,896317493198864519),(1484,2531609),(1485,314470321470415540720478142508),(1486,314470925933311835585707646984),(1487,828761849185280148),(1488,120960373129349),(1489,180871340654600),(1490,886468435123296013547863326727),(1491,1860056471401062438),(1492,12618036865013211799574),(1493,26389956968468),(1494,1121499673590669476),(1495,1139548159443697837),(1496,18858098736),(1497,34155733401264832295149588),(1498,154487894016080),(1499,3579082725447514095624),(1500,1121500773102297238),(1501,139103388934308),(1502,1720444882952634419),(1503,163279154626568),(1504,15680241429891399680048),(1505,846811137941312940441556729943),(1506,896315842521899142),(1507,1148554806459539606),(1508,1148555359906652350),(1509,140203706245310),(1510,1261038134985170951),(1511,3449113),(1512,2629913),(1513,1540347076876484630),(1514,279249566853939220),(1515,279807698323500495343442067494),(1516,1153061709319880894),(1517,1121513968785481862),(1518,136903023714438),(1519,130304812990644),(1520,13208422760010325221446),(1521,66498668616648501276983430),(1522,828762947890700311),(1523,21475762217),(1524,1153060609606951100),(1525,8855401035659521876039),(1526,1265540635704983572),(1527,1261048029516038149),(1528,127008760733831),(1529,1153061708313157822),(1530,1022420481855627428),(1531,1022418282630906004),(1532,130303671771268),(1533,8523224525002509566087),(1534,62870636617056572025143429),(1535,108202919607636519171989542),(1536,1076461478293684399),(1537,828762948898250902),(1538,572017632124321840),(1539,1153061709117513823),(1540,828761849185247380),(1541,828762946816958503),(1542,1261030437329993745),(1543,828762948696850495),(1544,8191183131675536392342),(1545,631420148985217473379543826582),(1546,1080961229026295973),(1547,8855121781692070961176),(1548,5192928284428055190603983178080418),(1549,13503584176538181550119),(1550,132506319429833),(1551,9150657041529354633318),(1552,1117019159009239081),(1553,15973802182),(1554,4686036011753105244222),(1555,1720444885033402430),(1556,77380661380303427791585442),(1557,93701196901639459355156502),(1558,29059702832),(1559,138004548583588),(1560,9445872506202152796324),(1561,77380661348778229326250146),(1562,1315079681783144452),(1563,968371786755506323),(1564,1396149973036482579),(1565,1396149973036507155),(1566,1585336894333083677),(1567,9408956492909435797708),(1568,1396161518378606614),(1569,1080995314088083621),(1570,1153060607593251003),(1571,108313439215748),(1572,108202698242201285109932073),(1573,9482775003198496850098),(1574,136354408882380),(1575,9408965504507206680751),(1576,11437229051169969717255),(1577,1261048030589820950),(1578,25503432811),(1579,208915598762076),(1580,208915598639163),(1581,1720444884831576111),(1582,1720444882952527919),(1583,4462662458455910608499610438803464),(1584,129757875708073),(1585,1148557009375576286),(1586,1153061709319749815),(1587,1148557009375445182),(1588,1139542110049312935),(1589,1148557009912447198),(1590,980480551227314684194674253890),(1591,168797668150216573936684183442075429158916),(1592,77380587498732848476881044),(1593,210015244607582),(1594,63473212927221098099327446318045315116),(1595,139104396042404),(1596,120960709066900),(1597,99135754491495030974652441),(1598,1720444884026613847),(1599,14094897809210108289103),(1600,21475876923),(1601,19949194611138482535448580),(1602,108312969494662),(1603,89464347758918367367462917),(1604,1711436584051941421),(1605,631425591586668718407550746814),(1606,9297974246605583335548),(1607,31433842382078812268691464),(1608,14094897809208564785231),(1609,968378385771675814),(1610,9445881522748665594029),(1611,1017921280006226052),(1612,194065480204296),(1613,1819512527466668073),(1614,1085494518957400239),(1615,1148557009375109293),(1616,981902380337037398),(1617,31434764813864688064708633),(1618,1148548762098712766),(1619,3137598),(1620,122060220711062),(1621,8782753830911025701930268279209992),(1622,2302014),(1623,950360688592978068),(1624,176473294143496),(1625,10367538587771379154952),(1626,1860056473280430142),(1627,89464348038150891455676424),(1628,1139548711078707404),(1629,2576128491667288936085707345477676),(1630,1153060609002537147),(1631,10367538566328553340936),(1632,12101951378659562012680),(1633,1148557008301703351),(1634,9408961006405741690977),(1635,2941239),(1636,77380661380303426784952482),(1637,122408425186410819356295234),(1638,119688342092277903713206338),(1640,31433842382079911780335624),(1641,1148557009912316094),(1642,2292169806060729590862042806558728),(1643,9408965499558397796542),(1644,8855446076609772716231),(1645,1585335794821480477),(1646,103366442524835),(1647,3579091732646768836616),(1648,99515802632220),(1649,34088551858198),(1650,1153060609606779053),(1651,8523413684433464918150),(1652,20871364656),(1653,4685909891718528237593),(1654,3800308532600855928854),(1655,31435871618512959398289416),(1656,1860056473280561214),(1657,77380661420845722727334094),(1658,1720444885033402462),(1659,1153061709319905485),(1660,1153061709118578863),(1661,6493974569610130817159),(1662,1261048029516054535),(1663,1396172513025081391),(1664,11437445226701466550279),(1665,3456759802610970293228846808983953707041439748),(1666,4685968444013859700798),(1667,7674638256168252850309),(1668,21475205137),(1669,1121527164602957950),(1670,1148554810150936802),(1671,12987016787982040137801),(1672,1747458235386396716),(1673,1585320401457192977),(1674,1035941177416278183),(1675,1035950524204638342),(1676,9335178533710866424028),(1677,15680799877894595477584),(1678,887310293809905828),(1679,18777597050402363529304283675741339692),(1680,1540298698834763798),(1681,3579091739247999860758),(1682,4686035998008270110749),(1683,563003286044246099),(1684,131404995559591),(1685,111225344855152483302244369),(1686,14093884491596093440062),(1687,34156213156237184021954608),(1688,4612122919274464075798),(1689,124809335308436),(1690,132506319233197),(1691,15839584420),(1692,140204444623032),(1693,15839584452),(1694,15503040581),(1695,15503507527),(1696,101167217918085),(1697,815243901531111464),(1698,127006882062471),(1699,139104932995256),(1700,12618036868861838041110),(1701,69520245219352135872135336),(1702,855785096552300583),(1703,4686022487209388245054),(1704,136905171460193),(1705,465523892125557326400555437718122614956036),(1706,272378244514564324466885181462),(1707,10810269458237556883522),(1708,314470925933311835585707712529),(1709,1035925232349929606),(1710,3579091739248268337174),(1711,563003285842878486),(1712,4612194984565418983497),(1713,563012082338472009),(1714,1711543788650594349),(1715,12617964804669589348377),(1716,137454457340082),(1717,169328482099220),(1718,8523224525001905701000),(1719,1261037034668236822),(1720,29059063849),(1721,12655038445049581330454),(1722,1148518522240155798),(1723,136904700715105),(1724,115461603292147132962422846),(1725,1139543211977179324),(1726,9445881516150320775343),(1727,8818543570815791923350),(1728,15237582615368918777926),(1729,193520556818509),(1730,76473450434700800018350225),(1731,1071983720075485385),(1732,1148544913740783817),(1733,72844237712862870622011528),(1734,9445881516150522241214),(1735,1067452079008948356),(1736,140204713058524),(1737,1153061708514320574),(1738,1787953244006555652),(1739,238047824592916),(1740,3547184),(1741,1148557008100057199),(1742,1720444885033271351),(1743,14093884498193834369086),(1744,139104396001444),(1745,119859250946183),(1746,8744680027829260558468),(1747,127006881923183),(1748,1396185707164639254),(1749,1062973769558466741),(1750,1261048029516054545),(1751,38387195238940657773371433),(1752,14093884498192760496183),(1753,169334790578229),(1754,2576128490155799620174094440783916),(1755,15503753380),(1756,1153060608667254995),(1757,11437553330685045284889),(1758,1135039063399170237),(1759,2695489),(1760,140204713017569),(1761,8523224525002509721750),(1762,828761849185206425),(1763,1153054011597127761),(1764,169336803598356),(1765,100617462030484),(1766,15167946901),(1767,103374594981762691779313686),(1768,1144046262788145329),(1769,846779546632364201),(1770,704536),(1771,136905304703000),(1772,1062973768954380456),(1773,8707881120222623891621),(1774,9335174030110164943016),(1775,7261830578286269596025549368918022),(1776,127006882062505),(1777,981897982155882520),(1778,99516138307731),(1779,633902378470239620021729198242),(1780,15237433991081979469849),(1781,633901773896631326170330546338),(1782,779215655408902277),(1783,1139547611097129129),(1784,131957436235919),(1785,115465033918153988346667030),(1786,252559716987521837668862312452),(1787,152464114477142015958780081212700852887598),(1788,34086538362900),(1789,34155991763780352061521928),(1790,15503491181),(1791,8781690611767021191318),(1792,139103388999853),(1793,178283314408939000453610389508),(1794,762591013431397966705764483078),(1795,140204444491960),(1796,115457101809203891151839319),(1797,262460819745340580137078677510),(1798,75264413921088933163139126),(1799,111225344864159682557190192),(1800,1008926177124515936),(1801,14093884496544365551703),(1802,14093884498193632993367),(1803,262470492037476332790507159556),(1804,1819630178432114729),(1805,12685050031),(1806,616564868735153834017265303702),(1807,990907379897245829),(1808,1022421581635739802),(1809,1071983720074371111),(1810,11437373172956055117849),(1812,963883583378350217),(1813,130857387704455),(1816,20771479616327491572077834781940203566),(1817,108202919607636519171989555),(1819,99135754595085519656919108),(1821,15237433991081509568537),(1822,12617996332615760011289),(1823,846844681832268992830538719254),(1825,738671712145571973),(1826,12617996332616565317651),(1828,4685909891719534927894),(1830,846844681832268996679970267158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544077,get4 s2544077 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544077 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13866ef86e10e71 0x259c22b85a51561 0x30431a85310102 0x256c366894d127a) (w 0x16cc26b84cd09b6 0x8dc0f885b50b62 0x25fc26f885905f6 0x2bb42bb88d3071e)) (q (w 0x1afe0cc85b50b62 0x115c2b08a090591 0x195c31a85310556 0x12844ad86cd129a) (w 0x16cc2db84d7099a 0xbec4bf823703e2 0x68c2d885b50aee 0x66435f88ed0462))) (q (q (w 0x27242c38ab68333 0x9a42988d731c92 0x28920f8c11f06ae 0x14a4583423188ce) (w 0xbee2838b9a846f 0x16c64c6864311ed 0x38544108aab0fbe 0x28041bd45b38a62)) (q (w 0x16de3ce87128b6b 0x207235fccb106f5 0x1cae6ce89c51392 0x21661ab881d823e) (w 0x23da469caaf1621 0x208432188ed8fbe 0xeac2ed8b1111a6 0x24161ab8cee91a7)))) (q (q (q (w 0xdec49eca8b040d 0x256e06f8b14929b 0xdec52f87850d31 0x1741e5496788ce) (w 0x25fe01f81c292e7 0xb224e2c5311c79 0xacc1774a01855e 0x14cc2f2869a9413)) (q (w 0x1f9e36f87e694cf 0x11c2554c6e11935 0x10442b144718f62 0x199a3d8c45f07c6) (w 0x2041f14aaf86a6 0x2df40e58b1c87c7 0x2ade2488b1c8397 0x157c2b0850715a5))) (q (q (w 0x46408e86e495db 0x333e331867a966b 0x1582677c30b1331 0x12471f4d9d95a6) (w 0xdd2025c11f0096 0xd4c3a84e27869e 0x2f844dc4e2d86b2 0xf9e1f3857e97c3)) (q (w 0x38be18381c50b1d 0x2c4471ac63d0b15 0x7345224e398bb6 0x38fe206867e9c7b) (w 0x14342324e418ac6 0x391e0918b1c88cb 0x25da5d2c1d51749 0x151466141998332))))) (q (q (q (q (w 0x1b941d984ba92ef 0x15144504cc3966a 0xdac36086b29143 0x20aa725c5ef0a8a) (w 0x1ec1034e4f86d6 0x394e30b89709ca3 0x81272ac3570d39 0x19ea61ac203186a)) (q (w 0x2f6272bc5a90b5e 0x34b272cc5fd06da 0x166a605ce391816 0x8c6434e5b83da) (w 0x8c0158206990f 0x397e3998c349cbb 0xfd2730c1a505a1 0x9141034e638cca))) (q (q (w 0x284e2718a129ccb 0x308a032c0b700c9 0x17142bf4e678bde 0x36606c8a129cd3) (w 0xeac1fa873b03b5 0x1a2c2be4e6b874e 0x39be209867e9cdb 0x23ba738c32b02dd)) (q (w 0x39ce47a88f31b22 0x30a454d832f1455 0x2fa4734819b04aa 0xc02515c1990cd2) (w 0x12ea73ac19f033a 0x17bc2cc4e778242 0x163a73dc5731cf3 0x2940b44e7d839a)))) (q (q (q (w 0x3a0632585769cff 0x30e244cc5fd1131 0x17440e14c398242 0x3a16148861e9d07) (w 0x2b7211ec1990479 0x6643fe4add8332 0x2bc60cc8af08ffb 0x2afa548c1991521)) (q (w 0x66419e4abf8332 0xd8e0cc8362867b 0x30ca564c1991591 0x66460c4c338332) (w 0x304e0cc8c129833 0x4244bc199112d 0x66400b40118332 0x6e0cc801a802f))) (q (q (w 0x37aa48fc199123d 0x6646f34deb8332 0x22460cc88909bcf 0x2be270ec1991c39) (w 0x6645b64af98332 0x6660cc8afa96db 0x192633182b30c91 0x1fba57dcd4d0405)) (q (w 0xd543a84e878022 0x36d66da8b849d13 0x3a2e008801b0f7d 0x1f22746c01b0f51) (w 0x3a3e008801b002e 0x3a1e00d80171d0d 0x3a460da85c90af1 0x3a4e0da85c90afd)))))) (q (q (q (q (q (w 0x1e8a0ccc36b0331 0x185a74ac0110036 0x33e46194e978826 0x35f61b68d7c99f3) (w 0xdb411e4e999592 0x2f419c81869d37 0x17445054339825a 0x1460288dde9d3b)) (q (w 0x3a326efc6410591 0xdca746c011002e 0x3a7e1648e050482 0x12ea6efcddf0cf9) (w 0x66c1724ea1875a 0x1ae45154ea3833e 0x313e1b68c4e9457 0x3a82752c5d90d65))) (q (q (w 0x3a644f54ea18246 0x6e43ba49eb8d72 0x3a660dc8db68eeb 0x281a753c0690299) (w 0xa8411e41338266 0xffc56a4a078536 0x6aa56acdf10c06 0xd8411e4ea98e5e)) (q (w 0x5c00e4eab86ce 0x1a5200ec0110036 0x2b243484ead84aa 0x3ac620e83ee9d5f) (w 0x2baa759c2bf1b85 0x17b62f68c1b06aa 0x306e2f782a10c65 0x3a2a74ac0171d29)))) (q (q (q (w 0x194c4084e8b802e 0x99c0ec4eb59b86 0x99e15a8c3903b3 0x1f6275bca070431) (w 0x23e275cc137027a 0x3ada75dcde11472 0x3ad46e183eb057a 0xd3c7174eb583ca)) (q (w 0x3ade62d83729c5f 0x166451c83671afd 0x370c4534d7f9022 0x17147404ebd833e) (w 0x102c1ed4e819376 0x3b060978af09d7f 0x3b0e09e81371255 0x166244ec89d0b35))) (q (q (w 0x1b141134ec59472 0x2e2e5c5861c9d8f 0x2bda764c80b1825 0x86257bc2e31592) (w 0xa8475a8e299c52 0x9f451c844d047a 0x194c18389b51022 0x28a275ac305057a)) (q (w 0x35dc4744ecb847e 0x2eea766cb110d36 0xc2c4784ecf836a 0x4b44954ed18626) (w 0x17cc2cc4ed38252 0x11e424088089dab 0x3b664f98d669daf 0x202276dc5431011))))) (q (q (q (q (w 0x1a1c2bc4edd8a96 0x2fd45dd823c9dbf 0x86c1378ac91ba6 0x17f46864ee1842e) (w 0x15e421185d69dc7 0x3b9e58e8b689dcb 0x1662774c7851001 0x29347704eeb8bb2)) (q (w 0x1adc5254a4d8372 0x3bb61ac899a9dc3 0xba415c81b10479 0x12c0a64eef85c6) (w 0x11741d886ee9de3 0x16ec7184ef38a5e 0x3bd65f8889c9c63 0x25aa77bcee906f1))) (q (q (w 0x2ec40a64ef98b3a 0x3bee03e82951763 0x1ad24f6c9ed1629 0x32cc0a646018c02) (w 0x3bf63cd83e09967 0x15fa664ccc91865 0x202277fc5c7072a 0x8f2780c53d0a82)) (q (w 0x154c76e4f038572 0x3c162b981969dbb 0x3c1e11e8b6d1da9 0x1dcc3f08e3305e1) (w 0x38ce5d487bd0f72 0x334c635834f0bb2 0x3ade1ac8eb69e13 0x1ad2785c1e51d69)))) (q (q (q (w 0xb2a786c1871be2 0x2dcc74f4f0f9392 0x1ccc0d54e9f8f0a 0x3c4e0f2889c9e23) (w 0x3c566f080610ae6 0x3872476c8ed1041 0x1aa44da4e1d9d56 0x3c5e0f28dc3060e)) (q (w 0xe2278ccb990291 0x3a7c4134f1b972e 0x3c7e0e282f29e3b 0x3c8609b813d0f51) (w 0x26323f3c7e70b81 0x185a2aec4670aba 0x18f43d04d3d9a7a 0x1e8646983ab131a))) (q (q (w 0x158a791c5db0a62 0x20946054f2588da 0x1ee63dc87bb0fc2 0x1afa793c5c90c6d) (w 0xc22794c07d052a 0x32c41ba436786ce 0x3c4e09e8f129963 0x2da2795cd391219)) (q (w 0x6741094f2d8e6e 0xfac10c4f2f8336 0x385a1f5c1e51022 0x369a798c3b30762) (w 0x192c7674da7874a 0x3cd63cc86169e67 0x8f279bc0b90479 0x38b279cc29f0532))))))) (q (q (q (q (q (q (w 0xa341bd4f3b8dc2 0x34ae14a8d2a9e7b 0x3392744c3511d11 0x192c6d04ce58cd2) (w 0x3c745064f3f843a 0xd5c15689bb0cba 0xaf476a823c941b 0x3c7675583090ca6)) (q (w 0x19ac23b847f1121 0x87479f884d1d02 0x3d0e01282d09e83 0x14a42988c651311) (w 0x3c2e1898f0a9e8b 0x1e825cec2951739 0x154c74547a18bb6 0x36844594f478a96))) (q (q (w 0x17fc6f14f498336 0x1741e44f4b847a 0x1144229836e9e9b 0x454605436f8bfe) (w 0x268c52789cd0972 0x1abc228892e9e9f 0x224c6734f518cd2 0x3d4e3fd8e0e9127)) (q (w 0x3d561d281c51645 0x1a32402ce611009 0x3a746194f578b9e 0x3d66497836d1592) (w 0x70a272c4e51191 0x3a0c2bd4f5b84aa 0x7042bd4e838aee 0x17f42cc4f5d8736)))) (q (q (q (w 0xe6c0dd8db69ebf 0x293c4e68e388737 0x3d8613988e09c73 0x1e9a762cec50b35) (w 0x3d8e00d8011002e 0x25aa7b2cb9905a1 0x4540c44f678b42 0x306e2e68c1a9ed3)) (q (w 0x3d7e11e8b6d1ebd 0x196a572c39515c9 0x173411e4f6b863e 0x192c3368c9d0d2a) (w 0xd9411e4f6d8d22 0x173412786329edf 0x28c614e8a309ee3 0x361a6c0c3a51b01))) (q (q (w 0x2ef41664d878be2 0xc7c52488609ee7 0x2ef65218bbc9eeb 0x70a7bbcedd18c9) (w 0x9342bc4f798016 0x7146d3424d9bb2 0x1a6c1a98b9a9ef7 0xd9474d4b9b8d3e)) (q (w 0x36be1d58dae9d37 0x2f627beceab030d 0x14a46324f7f8c06 0x3e0e59a81489f03) (w 0x3e162a585531ec5 0x38b27c3c54b1d29 0x354442a4f898eaa 0x36727c5c5d90bb6))))) (q (q (q (q (w 0x1b40a64d9d887e 0x3e3e0408cde9f1b 0x3dfa7c8c54b1d1d 0xcbc1a34f7f9ea2) (w 0xd9e0f483669f27 0x2eea7cac0810d7d 0x56a756c5d11d5a 0x2d3448e415b89e2)) (q (w 0x2d360118e5d09e3 0x347a72ec5fd11c1 0x280c1bd4d1f8bba 0x3e660d282c89f2f) (w 0xdcc5decbbd1625 0xd5c1b882ca9f37 0x21c4954371855a 0x311e01e8c469f3b))) (q (q (w 0x42a3bcc2b70ef1 0xc44099410b856e 0x2dfe1888b7e8267 0x22820cac6c70329) (w 0x6847a448a1831a 0x247e2a8891e9e93 0x3bba78bc3131e2d 0x3a8c5784eef99ba)) (q (w 0xed61c083b49f3f 0xdba19cc0130671 0x16a4718436f8bf6 0x3cc61c08f309c63) (w 0x2ba68fc5ab1a3d 0x168446940af8952 0x2bde7518af691a7 0x1e82002c00504cd)))) (q (q (q (w 0xeb473542678b42 0x2d766398b5c8f43 0x1e8219cc3ff0671 0x16844b347a18702) (w 0x39ae5cb8d4492cf 0x52a751c081191d 0xdac6a5414b8102 0xadc18786b706d2)) (q (w 0x3e860de8eaa86d3 0x3e8e2e28dab17d1 0x15e43fd89330b31 0x17540d18719038a) (w 0x2042b98ea3029e 0xfa2499c2910b4e 0x16944b443e9856e 0xeec1f74ea38b4e))) (q (q (w 0xc7418988489f4b 0x3ea603e814e9f4f 0xc226bfc1e51afd 0x14fc76d4fab8c9e) (w 0x2d5e5ab88d68a7f 0x364276dccc70b19 0x168c1004fad8a0a 0x2b6e56d87129f5f)) (q (w 0x3dca200c40112d5 0x1dec3be89cd1476 0x2ef65de83749ee7 0x47c76c8645166d) (w 0xefc0f58b229db3 0x2ec603d8bb09f63 0x7fa4fec9fd0ac1 0x19c1f74fb39936)))))) (q (q (q (q (q (w 0x1adc58b4fb5829a 0x3d6635b8f589f6f 0x1802278c4f1040d 0x3b22300c55306da) (w 0xc3415b810b173e 0x17ec6864ec9916e 0x11e42b64fb98ae6 0x15b671a89b888f3)) (q (w 0x26a44d18bcf1de1 0xa34143843e9373 0x17347b8868e9de3 0x1ae441585ef06c6) (w 0x194c1814fbb8cd2 0x15cc6ed8d369f7b 0x20ac60d83629bb7 0x58c2814c1b8d72))) (q (q (w 0x306c0d089109f7f 0x66618881989223 0x1764184834f0d41 0x4542cd859d0ca6) (w 0x273436c84b9074a 0x1eaa60dc5311346 0x311411e4fc1827a 0x39e445f4c459592)) (q (w 0xe3273cc19d0342 0x3f0e00b801b0022 0x3d7a7e2c64b0d21 0xd8c1808653057a) (w 0x9f475d4fc783ca 0x3f2675583089d77 0x267434d8c7f154d 0x1f5c4138d8318e6)))) (q (q (q (w 0x24da553c3830c7e 0x52263fc94109ae 0x3f2e08a89c19382 0xde2562cad31589) (w 0x3c641664f739ee6 0x3f3615881191e33 0x1b847168a471cc1 0x1b42988fcd1ee6)) (q (w 0x4644e04a4780ea 0x38b47cd49c18922 0x1d452381a50dc2 0x14c44e0829100da) (w 0x267e4cf8148948f 0x26047b9c4d712b9 0x3f3e26b88cc9f37 0x31f46ce4fd191ae))) (q (q (w 0x28ec4e687d71cc2 0xd6438a87130c16 0x291c602814f06a6 0x11647c44a478a62) (w 0x31f47c786a11b06 0x1f5c38989cd0a62 0x3676040814f0c16 0x3e5419382831451)) (q (w 0x3ab443e823d0a12 0x157c6c184590a0a 0x261472e8f811f1e 0x1f5c7308d9d1726) (w 0x53c38a860b1476 0x25c445989070102 0x15cc33b893f124a 0x17527c0cd510bb2))))) (q (q (q (q (w 0x3e261488bb31eaa 0x2ba2523c291148d 0x31941688f850346 0x1adc1bd877d1476) (w 0x243c49d8a47128a 0x3e041488f8911f6 0x35442ec84db0e7e 0xe946604f818ae6)) (q (w 0x1cfc4998f9a9983 0x24ce7c084db18fe 0x31fe57984951011 0x165c11e83b90cda) (w 0x95c57288b711c2 0x15cc1cb8577152e 0x3e0624a8af291c3 0x39746c48c7f0479))) (q (q (w 0x176452389890cd2 0x95c2e2898111c2 0x2b941cb8a970aee 0x22dc49489750ae6) (w 0x36741708f8e91c3 0x3eec12689890a62 0x24a44ba85730b8a 0x13ac3d042e1916e)) (q (w 0x2c543d88f8f04c2 0x169c5d984670baa 0x398417089810522 0x28ec3cd87fb0fae) (w 0x53c38a87190c16 0x25d447089410102 0x376c6bd42e19212 0x1c6c4f447a18b8a)))) (q (q (q (w 0x1e844c0829116ae 0x257c29084d51282 0xb2a170c93305c2 0x2dcc4e6869b0c82) (w 0x1bcc2b087d70f96 0x3a523d0c4af11b6 0x3a523d8c51d0a4a 0x3ab42e7823d1f02)) (q (w 0x3ee435b87b10d1a 0x119c3d086691cba 0x232439f85d911aa 0x230c7e884db0182) (w 0x15cc17088d7110e 0x239c7c488ee85c3 0x136c26b88e30e7e 0xb8617088f11182))) (q (q (w 0x14a42988cd310c1 0x27fc1bc8561069e 0x187440087ff0f0a 0xa442d384670bb2) (w 0x1cfc429885b1aa2 0x211426d84d7109e 0x1582170c2e110ba 0x19ac38b461d9716)) (q (w 0x1ffe04580648f43 0x522470c5051629 0x27a62b08933932a 0x1ad2523c6e515a5) (w 0x2e2e1b58b578bf6 0x31fe0cf819d0609 0x1b620c8c1910ac1 0x1ffa6bdc3810706)))))))) (q (q (q (q (q (q (q (w 0xc223ffc1ed077e 0x14946f14d9d8556 0x38b41ba4ddb8a3a 0x3e2605d81869f03) (w 0x15cc54b4f9b8a86 0x61c22280d29fa3 0xd3c6ce4fd38176 0x3d1458682cb1b3b)) (q (w 0xdd27eac1e5044e 0x7943c282cb1b3a 0x3c5c75e8eb49b3b 0x3af60f285810626) (w 0x3af44048b8b1311 0x1f5c2af85290a62 0x4547ea86811b3a 0x149428e8505095e))) (q (q (w 0x36761138f449717 0x2e4c26d8b151289 0x2d5a7a2c6770d6e 0x20245abc9891c4e) (w 0x14c46ce86811e8a 0x1e0c3eb855f0a52 0x2e2c0a4871b0c16 0x2e2e282851d0a4a)) (q (w 0xc4c7a2cbbd1311 0x4547d58dc3069e 0x3f56334864f03ca 0x1c4c4d189cd0325) (w 0x3f5411389890292 0x3f143488d9d0cd2 0x136c78a419383ca 0x3f562578ebd1f8b)))) (q (q (q (w 0x2ef27ebcdc90611 0xd3c1b589890a62 0x2ef60f281151fae 0x18247ebc48f154d) (w 0x262436785310972 0x90414382289fb3 0xb445d58df9055e 0x260434b89750596)) (q (w 0x182c4d18fd91222 0x3f545de81490e26 0xb842c08b8b0326 0x147429288089717) (w 0x35d41a78f44977b 0xaac3238fcb0612 0x374410a4f458596 0x36741138f449f97))) (q (q (w 0x9c411e4fd583ca 0x3f543438d3684e3 0xb845c582d10346 0xaf45ef88a49717) (w 0x64c1ba834f0612 0x5242af81150a0a 0x5220c9c1e51b3a 0x22962578ebd022a)) (q (w 0x157c294853116ad 0x1a062828681177a 0x1b3c3048fd71835 0x2d5e0f285811312) (w 0x1ffc7af8ded1255 0x11b4233883b1282 0x260432982bd057e 0x15845ab89111aea))))) (q (q (q (q (w 0x8523ffc8b703ca 0x24460f2825704a6 0x1a4c12782550429 0x313c15e823d1222) (w 0x14c44c486691aea 0x45434087ff0a52 0x22dc0a7814900ce 0x27fc3be8193114a)) (q (w 0x1d9451d8b730e36 0xb840f28b8b0ebe 0x136c78a8eb48327 0x257c45183131492) (w 0xb840f284af0326 0x119c29889e88327 0x3ad44ed88f5022a 0x37bc1898a4911de))) (q (q (w 0x64c478888b11ce 0x64e17081e5095e 0x268c4e685d909e5 0x15841d287cb0b3a) (w 0x39a2340c5310dde 0x3cf47c047ff894e 0x1e14488c6e1114b 0x158466f87d700ee)) (q (w 0x141442649e988ce 0x21362b0855f08ae 0x9041a980770eb5 0xdd47d4814f18ba) (w 0x1e1430589cd06f6 0x7dc42687d70f96 0x1c48189e9120e 0x14742928e8a8eb7)))) (q (q (q (w 0x383449785fb1bd6 0x2434334888f0cee 0x3d1c2928f56909b 0x24343348e59109a) (w 0x23743ad82d096af 0xf4c2688d528eb7 0x360c2b0807708b2 0x268c38d89ff029e)) (q (w 0x14c43ad875f0eca 0x1c08c811d16ae 0xf4e26d88fb1206 0x241c268cdeb1055) (w 0x15842af84670a0a 0x243442686690a52 0x119c553475b911e 0x14c425c8561091e))) (q (q (w 0x39643ad484d8fae 0x268c3eb884d121a 0xf4c0a487130c16 0xf4e2c084db11f6) (w 0x1c08e89e91675 0x14c44e089071206 0x268c787475b921a 0x52438a87131476)) (q (w 0x2434298875b109b 0x23fc1e986b70d86 0xb840c9890911ba 0x65423b8cb88327) (w 0x96c1508a5d0d1a 0x22dc0f28f6d1e3a 0x14fc6bf41959d8e 0xb440d1857315d2)))))) (q (q (q (q (q (w 0xf4e7638977022a 0xdd403b828d1e75 0x1c6c3be814f06f6 0x35fa3adc7651476) (w 0x27a60c689770ae6 0x24a44ba875b07a5 0x25dc4c4811d0232 0x2604794883b031a)) (q (w 0x25040ca83d39d8e 0x454478852109aa 0x14847a041959d8e 0x1c5451d8f448eb7) (w 0x27a42948a5d8292 0x26040f28f291076 0x13544a08f151d8e 0x3b1c47884af0eb6))) (q (q (w 0xf4c4a04195832a 0x3b1c47886c709aa 0xc243298d7e87a7 0x37e452e834f0a52) (w 0x20ec0c686bb03ca 0x250436389811e52 0x13541e98f151d8e 0xf4e76388f1095e)) (q (w 0x11ac3adcefd0e31 0x6524f4cfa900fa 0x135c484419587a6 0x64e1708193032a) (w 0x65628e85250039 0xf4e0a4875306e9 0xf4a3a9c54b1d0d 0x6ec4d943d39b92)))) (q (q (q (w 0x26d45e14a5d8ae6 0x1a6c1a785d90b3a 0x14c460d863f133a 0x2042553c9cd1346) (w 0x23e2408c38d0712 0xaf41844b579d76 0xabc1654b8b86c6 0x167c32983009787)) (q (w 0x26741d285d9069e 0x273425c84bd09e6 0x1f6c25b4c1b9346 0x1f6e350899d0bb2) (w 0x218408a84670d01 0x216c4ef8ebd10a6 0x37bc1138ec71492 0x21240f2885d1f4e))) (q (q (w 0x64e25782e10326 0x13ca170c4911be9 0x1a064e288a91ef6 0x22a425c835d05c1) (w 0xbac00389a31bd2 0x9041bd42e1823e 0x28ec6b5435d85a2 0x31764db8c4f8e2a)) (q (w 0x27343404cb98326 0x1a06298811f1346 0x23ba6bfc11f1bf1 0xd3c415892f046e) (w 0x23d435b89db1afe 0x1c4c30586810fae 0x23c426b88e70292 0x8de0c9811f1972))))) (q (q (q (q (w 0x24da65ccbe71301 0x313c0a44d7f89b6 0x283e5248a0e989f 0x12f26cecf511779) (w 0x8dc42e4dc980a6 0xd5c2988d789bdb 0x28340d18fca9af3 0x22742268bf1059a)) (q (w 0x12bc2b98d511646 0x14c434b82eb000e 0x30e45b981f709b6 0x36a409182ad06ae) (w 0x209c3b98b01038a 0x14142af42cd9af2 0x35e441289ff059a 0x214c1758f6b0a62))) (q (q (w 0x8dc4238ded09ae 0x3e2c35042cd8326 0x214a506c3570a62 0x27fc4ef885b160e) (w 0x214c2988a0d104a 0x135c16686c310b6 0xb3611b81931bda 0xdb42fd8ddb1bd5)) (q (w 0x210c2948cd318d6 0x35a2506c6b70cd2 0x129c25086910662 0x15cc5dd8db71ebe) (w 0x1adc42182c70346 0x134442d4b018cd2 0x157c2b0850508ce 0x210c3b289ff1cb2)))) (q (q (q (w 0x2c047ba44d18cd2 0x213c42382eb09a2 0x218450686b709b6 0x64c26b8853059a) (w 0x36120c9c2371bda 0x6c1c34237831a 0xe8c1ce8405002e 0x3fc0368910859b)) (q (w 0x79455344d181ee 0x3fc08e8910954f 0xe0c25b491181ee 0x10e43f643818702) (w 0xe0e25e84f3118e 0x21fa21cc061060d 0xeb44d047ed81fa 0x1fb40c94b0180de))) (q (q (w 0x35e608e8f8c9873 0x26726c2c11d1601 0xe0c27984b904d6 0x376e61c88f08707) (w 0xca6f6c11f1be5 0x37241704033834a 0xb864d1811f1152 0x3f146e4cebd044d)) (q (w 0x3f44358ddb095e 0x135c5ca4df38326 0x206a5cacddb0326 0x35dc2794e0d8522) (w 0x3a2e4e689a30a62 0x232448884671405 0x3ad629888c511aa 0xdfc3eb87851221))))))) (q (q (q (q (q (q (w 0x14c42338ab10ac2 0x3f443885a7028e 0x21f429889cd18e6 0x27346398eb501fa) (w 0x2ac626d8e8b0a62 0x232449d890f09a1 0x15845c484db127e 0x1f2c389877b029a)) (q (w 0x2442268cab10a62 0x21f4233893b121e 0x1f2c268856109b6 0x14c407e8ab10ef6) (w 0x2e546f98ddb0326 0x13466f98ddb0e7e 0x36a46b98aa314c1 0xe0a488c53106ae))) (q (q (w 0x2e521c1c9a3139a 0x1346268811f1222 0xf8a551c4d710e9 0x223445243e38b4e) (w 0x1f2c3c28e8b023a 0x23ac23385610fae 0x239c434853111be 0x326a558c9db09ae)) (q (w 0x2e261bd837506a6 0x1b0c46e82270e7d 0x64c6ed8ab111de 0x11646374ab189a2) (w 0x15842af8d83187a 0x47c3408b010f96 0x276c43480fb1562 0x14c446f88eb0cee)))) (q (q (q (w 0x64c6ed84d711ce 0xab401944d189a2 0x220a019c2eb000e 0x2ac60c980fd09a2) (w 0x2f4a5cac0811c19 0x12d42b04bd3874a 0x36643cf87d716e2 0x37ce2338291172a)) (q (w 0x3f443e886710e2 0x135c07e8e4f10ea 0x393e35b822709b6 0x22a23c8c7910299) (w 0x15841aa87cb1bea 0x30cc29482a91602 0x31aa454c11f19ca 0x3a2e2fd8b018aa6))) (q (q (w 0x119c0ca8df31151 0x219443e886b10e2 0x3dc07f80fd0b02 0x21d426d8e59000e) (w 0x3a2c07e84d70d6e 0x39e40ca8dea9153 0x396474588a91056 0x393c35b866901fa)) (q (w 0x30e40c984d11562 0x2ac669985769153 0x3a1a61cc5251d0d 0x3394619854b0b9e) (w 0x23d4445867713b2 0x30e628e8c389c9f 0x1adc7458e591c9e 0x13444548ddb11ea))))) (q (q (q (q (w 0xf401b80cc89a3 0x10746dc84ac807b 0x123c25c4db98832 0x40a727c5351bb7) (w 0x40e27186d30e0e 0x158461e845d0ea9 0x1c1e41f88a51b06 0x31b2722c4911c89)) (q (w 0x31b66c18561187a 0x1c1a745c4d110b9 0x138c553877b0f96 0x135c429853110ae) (w 0x12f40278b508e0f 0x12e2553c3ad00e2 0x3ad608180d90922 0x2d362d3802d1699))) (q (q (w 0x3645308d990d31 0x14c44d189cd154e 0xa445a684670b4e 0x1fd47c5834c8d33) (w 0x216c2d384670d32 0x135c4298707108a 0x3a2c43082eb10b6 0x1b6234cc4d10326)) (q (w 0x267435081c51b4e 0x26a44d189cd1502 0x2894383c3570a62 0x214c23388610a62) (w 0x2124156885b09ae 0x3a2c26888470d32 0x1cfa34cc4d113be 0x1a6674586991bde)))) (q (q (q (w 0xab41ab87071505 0x214c42386991092 0x13444308e8b09ae 0x119c1488f968d33) (w 0x1c1c7dd885a8e0f 0x213c4218227108a 0x231a39fc6b709b6 0xa345be8b1d0246)) (q (w 0xdd41bd835106aa 0x1f5c3e587851346 0x20fc08080f90ac2 0x1cfc424885709c6) (w 0x216c2338847141a 0x213c0c984d710a6 0x1344745869909b6 0x1a4470d8dea8327))) (q (q (w 0x20ac1a78b0d0a0a 0x1adc33488430326 0x3a2c26b8853141a 0x35a20c9c4d10d32) (w 0xa544164699892a 0x4ac759473f8522 0xaf45ef482b8622 0x3eac18486910d1a)) (q (w 0x283605b80cc8d1b 0xb42530c12318a1 0x6aa544c2071512 0x3f44354aa78052) (w 0x1c7e38f814897bf 0xab408f8c5181fa 0x3a2e07e884c9b4f 0x61a759c643096d)))))) (q (q (q (q (q (w 0x2a4e7e9817f1526 0x250275dc11f16b1 0x195a75ec83b00fa 0x6842028ec7892a) (w 0x93c31b4efd833e 0x2c022e6c4450b9a 0x191c36c4b018bea 0x1d6e3ad814e9e1f)) (q (w 0x3f478acf65029d 0x28fe51f83e09e77 0xb32628c2ad18a1 0x3a064dd8e810cd6) (w 0x17c425389bd0599 0x26f62e28d511a76 0x2cdc17986431db5 0x3b6e03e883c966f))) (q (q (w 0x229a79ec4a70afd 0x2cda7a0c1a1032e 0x354276cced90c8e 0x114431b4f458bfa) (w 0x379c2e68a9a9eaf 0x154c6be45cd8bea 0x281c556823c9bcf 0x1714325866d1d9e)) (q (w 0x3b6608f8ed8955b 0xeac76c4f65839a 0xf142cf4f6b839a 0x3a920f5c5ff03d6) (w 0x44a752c79d069e 0x2fb40a54f6d81c6 0x37743258daa8297 0x17144dd8d471442)))) (q (q (q (w 0x2fb61d589569443 0x24e2202c4050715 0x36ae751893f0b46 0x26a44d183a51c99) (w 0x5340e287130b3a 0x31126eec11f1356 0x16947b54ab99572 0x364c6f38f6e988b)) (q (w 0x3dae2a98f909c9b 0xc27b7c45f0e95 0x38627bac22b053a 0x11642848f7b8eaa) (w 0x3e062b0855f1b06 0x117c7c5c50f0ac5 0x3e4614183789f1b 0x14bc2958f8d1ef5))) (q (q (w 0x3e064be88831f02 0x21aa7d3c0bb0061 0x387a7ddc88318ca 0xd647c843998732) (w 0x34412c80309f23 0x157c1a78aee8063 0x30c416f84ac81a3 0x30c614e823c95df)) (q (w 0x360c4528c3d0ea9 0x40e72281029f8b 0xb3400d838d1cd9 0x149428e80170022) (w 0x2c4431f8f4e9cdb 0x234c31f82669623 0x234e66e888a84cf 0x3376087830d1d81))))) (q (q (q (q (w 0xdec1ba828d1d11 0x53c01081689d83 0x3d3e396860b01f6 0x14627c5c4631f15) (w 0x1d459a45198e9e 0x2d9e03a8b669f97 0x6427eac07515c5 0x3dd20c8c9cd1346)) (q (w 0xa241bd4f758172 0x1a6c13585e89faf 0x17a631f899d04d7 0x3ed24cec6d30f11) (w 0x2e827dac3a5096a 0xc347cf4fd9891a 0x3f762878c6e9fb7 0x15842af850915a5))) (q (q (w 0x3f8622f83f49fbf 0x391a7f1c7551d81 0x16ac7294e478242 0xa0431d4e538b52) (w 0xf6c01383929fcb 0x1e1c5b44fe787c2 0xf6c2088fe99fce 0x1b5c2488e769fd7)) (q (w 0xf8401380830dee 0x138c1d58ba507b6 0x20e7c58fe2804f 0x14626b7c11f1add) (w 0x3dc3724e77891e 0xe5c1f74fed81fe 0x190c25885889fdf 0x2c464e68b108963)))) (q (q (q (w 0x21527e0c1371f81 0x3eb42af4ff18326 0x8547238f1e9f5b 0x3f41e94f1f96fa) (w 0x3ef4105830887a7 0x3cc1684ff38ca6 0x68454b4ff59a66 0xeac5c14ff78336)) (q (w 0xe4c59a878e9707 0x34027fccb67029a 0x3a245be86e11c8e 0xecc25e4d0186a2) (w 0x12445b24ffb823a 0x5244468ec096cb 0xeac45a84e09ffb 0x3ffe798879c89c3))) (q (q (w 0x400608e83b30f39 0x3dc62fa8f711f25 0x293c3ce82ed0b1d 0xe4403b83dea007) (w 0x14e45c287c70dae 0x12f424785ab087a 0x2e946b380070f3a 0xeac52782eb023e)) (q (w 0x2fba21ec9a3116a 0x1cd439c86d7111a 0x1f1e1498e508a73 0x165c2cc80630791) (w 0x2e9672388c6970b 0x2fbe4468bef0dc1 0x1d42728c11d0232 0xe8c2be500597de))))))))) (q (q (q (q (q (q (q (q (w 0x9cc10a50078382 0x402e03b86e0a013 0x1382806c2811755 0x1f2c270c9a3149e) (w 0x2ad42b0806f00ee 0x1b7c3ab500f8756 0x142457f4757852e 0x3ec59a83f5091e)) (q (w 0x12c466382f0a023 0x35cc6904cc78c8e 0x3486298811f03e2 0x2422809c3531451) (w 0x262445b835719ba 0x236c1ab88c299bb 0x16542268602a02b 0x19347d584c704f2))) (q (q (w 0x394a7d5c6b10d66 0x196a729c97108ce 0x25d278bc3131e2e 0x308a80bc94b099a) (w 0x1b0c4de4c238be2 0x72e0e381ca937b 0x273440c8b530d39 0xb2c1b8875f16e6)) (q (w 0xb221b8c65f055a 0xab43b98b730066 0x406e2d38e0ea033 0x162c0d1856f0af1) (w 0x80636a87e10402 0x3aca052c4170149 0xc1220bc4350866 0x2a4432d4435856e)))) (q (q (q (w 0x130c5cb83c89523 0x16642cd83050be2 0x72c55e82f2972f 0x3ace15680f701fe) (w 0x195a774cee90c35 0xc2280ec19f0342 0x3f4439501f80c6 0x408e2268636a043)) (q (w 0x3262812c5cf1941 0x38da64ccf8d0102 0x130c1e64e378b42 0x17ec1e08596a04f) (w 0x40ae2de8e04a053 0x8e0a680230291 0xece0ea83b31db1 0x1b924a6c2891299))) (q (q (w 0x26a45e78c3b0046 0x2df2816c77b0efe 0x1b3a817cd6518b2 0x40c634a86930cd2) (w 0x40ce73380631cf5 0x10a2081c1031d69 0x141c1fa44298382 0xa14143846e9d6b)) (q (w 0x32d665a877a850b 0x7a43fe827d1bfd 0x198471847fd8456 0x287480d50358cc6) (w 0xeac36d4a1d8b46 0x1e7460384bc8db7 0x14d44c64c079346 0x3cc7cf5037891e))))) (q (q (q (q (w 0x40e60a6814f022a 0x204281dc5371081 0x79410b8b7f012e 0x2ea2415c82b0622) (w 0x1c4c51d89a313a6 0x40f607e81490e2a 0x166a785cf171e15 0x22da81fc19d0342)) (q (w 0x1adc7bf504189be 0x210e8208842a087 0x4072820c2910f45 0x5444e50458926) (w 0x3afa823c1a1033a 0x19a48224ebf8822 0x3bf63378efca08b 0x41260d0819b0af1))) (q (q (w 0x28a2111c6690445 0x200c537504b88be 0x413e1e584c6a09b 0x1e72828c4430795) (w 0x27342ed8d9f17ca 0x6840cd8b3e97cb 0xd345bb8800967f 0xdd25bbc0810522)) (q (w 0x41226cfc3570f02 0x367c3fd86170b72 0x367e2d084670bb6 0x175a77bcef71c1d) (w 0x38b259fc579167e 0x3c49550539996 0x3bda82ac0150032 0x50463f83132082)))) (q (q (q (w 0x642d08d9f0f7e 0x3c2263fc015001e 0x47c82387c90b42 0x319480e87bf091a) (w 0x14c445f86690d6e 0x540078019095e 0x367e294884307a2 0x367c3d79045117d)) (q (w 0x540078019116e 0x3c242ed8c7e9e13 0x22dc6cf87af0f92 0x31fe00a8019001e) (w 0x3c260d0819d0b31 0x12fe33484bf2039 0x31fc784903f1472 0x643048d9f0f5e))) (q (q (w 0x22dc1198015001e 0x40fc25f88be98ff 0x3c242ec86a1208e 0x41143d744bf87a2) (w 0x19a480e848d131a 0x12fc3e48d2d117e 0x15843e589a3139a 0x54007801918fe)) (q (w 0x144443244bf88ce 0x12fc45d8b0b162a 0xd5c64987be897f 0x54007819f0032) (w 0x2cfa0cfc34f033a 0x67c45f855119a6 0x6840cd822d0c12 0x411c25f9055069e)))))) (q (q (q (q (q (w 0x234a0cfc3d1114e 0x268c45a41a18696 0x2da403b877b163a 0x1bbc7798a3f1fc6) (w 0x225408f83b31abe 0x358c1d58467115a 0x410c45d88430b42 0xd3c82a823b117e)) (q (w 0x67c2c08609097e 0xc4c73a419f8466 0x37cc443819f0f7e 0x210c00a800f0032) (w 0x67e25f9055069e 0x3c0cf84cd0f5d 0x67e82a80150032 0x8ce1ff83fb1df9))) (q (q (w 0x226a1adc35b0ccd 0x323a0cfc19f1fee 0x33a417844bf8522 0x8e411681a08ccf) (w 0x67c26b88a28343 0x5400c800f1256 0x8b60a08d74833f 0x338a350c29506f5)) (q (w 0xe3455f4865855a 0x67c1c3860907f2 0x226e266892a912b 0x1812453c2b714c9) (w 0x22b62cd859704f2 0x2afa469ce990f45 0xfe41c686090cee 0x1ea259fc19f070e)))) (q (q (q (w 0x380a63fcb3f1d06 0x14bc5144ce98232 0x24aa696c50d0a0e 0xff42018f6309b6) (w 0x12b26cfc19f07f2 0x3386282851119c2 0x1f2273ac2b70cad 0xe1c2d085a711a6)) (q (w 0xbca469cd9f033e 0xaac08f8ce113da 0x312c3ea87a91c22 0x71426f8a491c0e) (w 0x165c456865b0f7e 0xe343048811113a 0xf441c58389070e 0x226c65083191b3e))) (q (q (w 0x67c20183f907fa 0x1adc2948cf29023 0x8ec3d586db0cd2 0x47c44a84d71c22) (w 0x1f5440887c90c12 0x226c6508d9f09be 0x67c20183f907fa 0x2acc0338a9093db)) (q (w 0x1ea467084670632 0xe3411d87ab14ca 0x234c40887c90756 0x32846cf83870716) (w 0x100c1fc83fd1136 0x27b43df82b7033e 0x27b626b8e109023 0x100c1fc83fd1022))))) (q (q (q (q (w 0xe346734811833e 0x29960cf88110712 0x149c58a820d0959 0x22b2106c67719c2) (w 0x8343d448a7914e 0xe343048a65114e 0x20443d180810712 0xe1c1c584df0faa)) (q (w 0xff426b8e111b3e 0x8360cf840307f2 0x1f443d48ce11629 0x1eac3df879b06d2) (w 0xeac11d8f6507c2 0x3844233820d0f92 0x137c3ea808109ae 0x226c650838b070e))) (q (q (w 0x67c20183f907fa 0x20443d188d31b3e 0xda626f8192841b 0x38447918a490f55) (w 0xda43e485a109ae 0xff444d8ca1041a 0x367c0cf840307f2 0x47c81e801c8f47)) (q (w 0x1f543d183130f7e 0xda43e487ef09be 0x367c1068b3f0f52 0xfe41fe889b1942) (w 0x403a00ec19f0806 0x1b6c32184b3023e 0x137c67987d50a52 0x8ec3d586690d6e)))) (q (q (q (w 0x7dc1be860908ce 0xda43e485a1003a 0x226c650820d112a 0x67c20183f907fa) (w 0xff420189ed1b3e 0x83463f819f07f2 0x760cf8387071a 0x24aa106c5db11ed)) (q (w 0x18fc25d401d803a 0x12ee3378ec68967 0x8423d1c5a71301 0xfba185c30b03c6) (w 0x95c20e81c3006a 0x1922408cabf0aee 0x292c5104649891e 0x18245c9898b09a2))) (q (q (w 0x1e0c70c44d1828a 0x225608f814d0e36 0x251446d890d0102 0x229e26d8a4b162e) (w 0x19fa469c0f70dad 0x279c5f349ed935e 0x26bc6ef49e78cfe 0xd446964a659476)) (q (w 0xdd42b1856104c6 0x3cb47224a9186f6 0x14bc6e74b3f800a 0x34b62898a2898ff) (w 0x138603b806f09c1 0x367e45f8fc11c39 0x23d252dc08914b5 0x2a445c94dcf8372))))))) (q (q (q (q (q (q (w 0x25f440d8be70512 0x1c6c3c189891262 0x47c0a6860b0fae 0x2e4c6af8f7a9bbf) (w 0x377c233845908be 0x47c0a6871b0f06 0x25144b189550102 0x196c26d84d7099a)) (q (w 0x377e4c4893112fa 0x116422f87551129 0x357c26d89450102 0x381e08f893112fa) (w 0x377e16c8ddf11b5 0xcd43bb87170f55 0x3544600823d15ee 0xb5412a81c10ae6))) (q (q (w 0x243416c82df117e 0x2bde4c488611bbe 0x169c5f382911279 0x2bdc4b18b19130a) (w 0x136c4a280810346 0x236c430898905b2 0x2bc42148fc0927b 0x16941d58f65121a)) (q (w 0x136c266894512aa 0x25bc43088db117e 0x262416c82df127a 0x2bc632e8b0e927b) (w 0x28bc3d58fa10eed 0x3d94486830f164a 0x255445f85a50756 0x236c26d8945099a)))) (q (q (q (w 0x243465f89b695ef 0xc12592c1c503da 0x19f42684cbf9f82 0x12cc5b88559130a) (w 0x47c0408a3f1342 0x26bc4d1879b1a7e 0x26dc38a87130e32 0x258c5928cbf121a)) (q (w 0x134646d89450102 0x26146a886211a75 0x1eac26885a70cb6 0x12a425582dd05ae) (w 0x68c07981090222 0x258c26d894511b6 0x1346266895509ae 0x268c0fd8c7f0ea9))) (q (q (w 0x32646af88a71352 0x262c0a687131036 0x19644868cbd023e 0x8f415c82e3061e) (w 0x26140de8d510be6 0x24c44be88bf0b4e 0x13344aa84d712c6 0x7ee26d89450102)) (q (w 0x182c3c187d71f01 0x243408f814d0e36 0x229e0408931061e 0x32646af83a70ea9) (w 0x381c08f8895147e 0x196c15b8b93121a 0x25f430488a705c6 0x255426b89631262))))) (q (q (q (q (w 0x136c4a28081099a 0x1f5c470489591b6 0x5341c7860b095a 0xadc486811f1966) (w 0x119c04082e30caa 0x35dc5bb48a7930a 0x119c453830f121a 0x258c0fd8895130a)) (q (w 0x2514266895509ae 0x25bc26888db09b6 0x81a0fdc86115ee 0xe9c4d044d1977e) (w 0x14342b148958a5e 0x220a57bc45f114f 0x2043c841fb83f6 0xf061e08c228f23))) (q (q (w 0x7ea592cc451289 0x23d426f8dcf127a 0x311448641fb9312 0x20479d8882927b) (w 0xab40a54b778346 0x136c5bb89448297 0x32a5bbc8db10c2 0x1f32224c0d50892)) (q (w 0x31fe58a8bbf94ca 0x47c5708b990299 0x32662e385769733 0x3eba5bbcb771311) (w 0x169c77b4cb38522 0xf5457a4cbf8522 0xeac59b4d3f88d2 0x137c5bb4b37839a)))) (q (q (q (w 0x137c4c44b779312 0x255408f8f189aef 0x21840d182ad099a 0x377e113890c9b9f) (w 0x381e29784590ddd 0x75456dcadb0299 0x9942c841d580de 0x1dbc33386430fc2)) (q (w 0x74c67f835505ee 0x2d546e74265823e 0x2ea217bc8611bbe 0x2e4c042867b0c7e) (w 0x3b0437b8d09048a 0x37d437086d71a02 0x53401180f70096 0xab408f82f30292))) (q (q (w 0x1c6c3af89a31352 0x98c5b988190eca 0x28ec3be837506f6 0x2184498897d15c2) (w 0xbdc0fb81a30df2 0x6d46cf890d1aee 0x26240fd8b770376 0x7ee0408cb68097)) (q (w 0xed217bc0fd05a1 0x16f433f43b5886e 0x1bde4468e188ccf 0x1d6408e8ea7052d) (w 0x98c3a887050dc2 0x8a214bc37b06ea 0x1be61bd837504c6 0xb32382c4090725)))))) (q (q (q (q (q (w 0x20455a47598a92 0x2d5612082d08fc3 0x2c4a5bbc5731a15 0x295265bc2ad01fa) (w 0x10ac2bf4d01838a 0x3012684c0b1188e 0x1b6a30acd050c2a 0x239c2338b151fd6)) (q (w 0x301c3ca87cb09ae 0x237c47188af0b42 0x136c08f88e911d6 0x19a41b484df108e) (w 0x39cc602c8f30d6e 0x342e26688e50d2e 0x30144778f7117d1 0x19a46858c391ea2))) (q (q (w 0x133447288f30d6e 0x30e41b58f5097d3 0x3d443a94c058d6e 0x33942e7836319a6) (w 0x2fa446e8c0513b2 0x23cc35b86971116 0xc5c69088468ea7 0xda447449d983ee)) (q (w 0x351c477823b17d3 0x23cc4ed875311ea 0x117c80880de980b 0x2043f089a10abe) (w 0x30e44238869085e 0x1b0c51084df0a0a 0x169411d83ab11de 0x23d429888eb11be)))) (q (q (q (w 0x276c47988c10ea6 0x23a206fc8f317d2 0xc4c1b488dd13b2 0x23d44798c0501be) (w 0x2ed47d440df8ea6 0x28e46ff475388d2 0x44a3f0c4c30ffa 0x133447247fd8016)) (q (w 0x22f206fc0df11e7 0x356245ec7730fbe 0x135c47349d9852a 0x273476640df81be) (w 0x2fa606f865f0f96 0x1d62602cbf30181 0x22f441047598a9e 0x207245ec69d104e))) (q (q (w 0x18c593481d8a62 0x34ea593c5970b32 0x342e1668c398b8e 0x140a499c9330ac5) (w 0x1bc58e4d5981da 0x40cc1e44d7780ee 0xdac46e4d9f9cce 0x172469d4dcf823e)) (q (w 0x138431e867c9bbf 0x1f2c3e689af1566 0x263c5144dff8ac6 0x3a0e3c38fe69ce7) (w 0x176c52789cd17c1 0x1a4c310869097c3 0x17d42a68c629d4f 0x9ae135869e98c7))))) (q (q (q (q (w 0x1e9234fc0871419 0x14c42f2898d156e 0x1ff600987fc956f 0x30da766cccd18d9) (w 0x1c141ef4c3782c2 0xe8c63c43df87c2 0x33de35c8cf68e0b 0x1ac46f5827d1535)) (q (w 0x3bf635c8a9b8cd2 0xf0a516ca2d15f1 0x197c534413f827e 0x3c2626086b48787) (w 0x176c45e863d17ad 0x9f43024bd786ae 0x3c8e1ab83789e33 0x217a767c5731d9d))) (q (q (w 0x1d52796c8d9063a 0x19f429b8e2d082a 0x31f467a869d0cf6 0x1d7c5b989cd1032) (w 0x3fc469469d8cbe 0x105e218841691a7 0x9c20c8c5310321 0x2142138c32f049e)) (q (w 0x190c028432fa042 0x293c4d184bd096e 0xf242258cd68863 0xe7c054842c99af) (w 0x3e061df8e5a9ee3 0x1b9a24ec49d1531 0x1b9e15b82e305fa 0x4ec00d8c1d0791)))) (q (q (q (w 0x1664184844d1472 0xcec33980130b36 0xadc24b86571652 0x8bc11a80190ae6) (w 0x2a6408486e69533 0x125c32b8a85066a 0xb9a373c2b70ae6 0x15e412d8a998212)) (q (w 0x15cc0f4823d037a 0x3e863738019056e 0x1aac2bc85c91e31 0xc1432b823d05ba) (w 0x38c07383670612 0x11343738019056e 0x15cc7d085990b36 0x15e412d82e681c7))) (q (q (w 0x4dc1b340e7837a 0x1b9c07180e7047a 0x38e15b85730032 0x66c0cf8c771165) (w 0x2c5c49546e79176 0x3ebe2bb8fa18c42 0x3fae3108b17116d 0x5a810cff7208d)) (q (w 0x195c24a82cd1932 0xf2403083090676 0x34d411e82b70b2a 0x17c48108573193a) (w 0x7b40e0892a8677 0x15ec4d983868b2b 0x188458b8594a07f 0xcec2cd81ed207e)))))))) (q (q (q (q (q (q (q (w 0x15dc810857301c6 0x166c0f6903f190a 0x408407185730676 0xe240e0903e8677) (w 0x15cc2cc859703da 0x1eb22cad02101c6 0x40fc0e087ad803a 0x39c252857aa083)) (q (w 0x1aac1b18657037a 0x1841b383091472 0x15cc82081ed0b36 0x165481080e3056e) (w 0x3d741cb8fae81cf 0x1654073833b1f02 0x165a073c0e30ae6 0x32141c485771f42))) (q (q (w 0x38c81f90410382 0x3fac2cc40e38ae6 0x6740cf88b32092 0x396a071c57301c6) (w 0x39c071833b878e 0x67c45940e38ae6 0xd9e1488f9481cf 0x12960de834505cd)) (q (w 0x165633a83ff0c09 0x8a2355c5250d25 0x5a72dc287051a 0x23c225dc5fb0976) (w 0xc1c155834f13aa 0x2fee0f6815517f6 0x15da7aecd450f59 0x2e2c11e4fa1859a)))) (q (q (q (w 0x2e2e6db8e5d036a 0xb345c5832513e9 0x135c0f6806101c6 0x2e2e3d68f5d01ce) (w 0xb346db8d8f1a75 0x38c5c584e71b92 0x3d7403083bf078e 0x2fec4fb4b8b8f5a)) (q (w 0x70c11784df02ca 0x17403080e30346 0x15ec5c587ad1eba 0x25024fbc573059a) (w 0x2dfa3d1c8d70f46 0x2e2c4fb8199036a 0x1eb40738f5d00c2 0x3e846d28db68333))) (q (q (w 0x34ea4fbc573059a 0x406a212c42b084a 0x20cc60b8b6f0f32 0x33a215c84f10b6) (w 0x1764422842b1886 0xc1c15b83248857 0xaf419e4b6f8612 0x41c086892a867b)) (q (w 0x2fee1cb8dde96ff 0x19fc131840d1451 0x359462c837b06ea 0x310e07e814e982f) (w 0x15561fb83fb0aa9 0x363e5b38d791639 0x70417182bb0039 0x39e4459401d85d2))))) (q (q (q (q (w 0x67c7a448b3833e 0xbc40ec82f2833f 0x146c28f88089b4b 0x377e7a080e68a37) (w 0x409a052c2490149 0x106c6dc424980c2 0x39e60c68f9a9b73 0x3252214c1110851)) (q (w 0x67c5564c958d72 0x173635c85cc833f 0x832556c5a51705 0xe9c703420d8b42) (w 0x7ee2d281fa9707 0x2ec2463c381118d 0x3dc7e64bb1851e 0x1a5657786949c0f))) (q (q (w 0xa12075c40b01d5 0x169459b4225844a 0x75608d81d4850b 0x37da270c08109c1) (w 0x315c8174225844a 0x2cde1bf8ff895df 0x1eb260bcc57182d 0x30e21cdc2bf0736)) (q (w 0xd8c6144c39872a 0x2cd472b83f498af 0x3d0600887ac9bef 0x1fcc1fa853504d5) (w 0x13ac33e47f39cc6 0x47c6914e638cc2 0x8d43018af89e93 0x4ec8274f5d845e)))) (q (q (q (w 0x329c72a4f9b8026 0x10dc6da4ca786ae 0x268c6b38e250972 0x12e26dac11f1352) (w 0xed608f8d67076a 0x8f2712cd7716f9 0x3ef45208faf9d22 0x194c15e8fae9483)) (q (w 0xc0c15e8a409f5f 0xd5c6638e329483 0x2f5c2dc8200998f 0x168c2ed81cd0522) (w 0x22f43208a810ede 0x27e2100c5db0b46 0x2202540c2a70c9e 0x26741ef4bd79e76))) (q (q (w 0x38ce1878f9e933b 0x13ca7e6c3c91159 0xfac5cb4feb8b0e 0x14a445c43eb83ca) (w 0x182c3eb81909173 0xf246734b978e26 0x1af42f78c049ff3 0x19bc2a586b0980b)) (q (w 0x4740368cd0a04f 0x19cc34c502f839e 0x361c11e8e8d057a 0x2fec2b988bb193a) (w 0x2f8c4bf46999872 0x3ac42bb48bb9156 0x2da47ef497f872a 0x41458e86e517f7)))))) (q (q (q (q (q (w 0x361e26f89869873 0x53a4cbc081132d 0x229a746c1491f96 0x14bc29583f515a6) (w 0x14c477648a795da 0x3ac6126863295db 0x142c1598e311655 0x289c67185e30bc2)) (q (w 0x197c1ab811f194e 0x34e470688ee8bc7 0x178c4344eed8102 0x37c47a88df11de) (w 0x14c44738b1911ba 0x37c77688f510b2 0x7dc18f88dd023e 0x14c442c45e3828a))) (q (q (w 0x178e2f189da90b3 0x229a434c2b319c5 0x74458cc9ff205a 0xa1c1bc8a150f06) (w 0x2c643c141d1823e 0x1dec3bf89b9023e 0x37c46f88eb06ea 0xbc24dcc8dd023e)) (q (w 0xbc64d489a315b2 0x68c5918cc11b6d 0x2b44102897b038a 0x352a4bdc08114fe) (w 0xe3c5564a159802 0x2c661518c3095b3 0x2da23a0c7410f8d 0x320c80881191b1e)))) (q (q (q (w 0x23ac6bc814f18a6 0x20426b88e711be 0xd447188d609803 0x2cfc0824c3186aa) (w 0x1bc618850d0a22 0x1db40a4814d0046 0x237c4758aab179e 0x37c08f8d5f1706)) (q (w 0x1d52618c4d711ce 0x1f3c7608b150a1a 0x290c5764cc18efe 0x27fc0c84d4b9f22) (w 0x25320c8c77b0f06 0x28a455b81a7834e 0x3fec2d28ab508be 0x253636c848f0a62))) (q (q (w 0x18ca56fc51115bd 0x18fc4c84d618b92 0xd5c1ba49918f9a 0x3f2e7dc8d9e9ddb) (w 0x1ab42e4864b1d61 0x17d42a98de71866 0x23747898f169d63 0x30c4660501191ea)) (q (w 0x178c4dc8b831abe 0x237c47582eb023e 0x178e26b88e701be 0x17641a6897b0ff1) (w 0x169c14884671aa2 0x178c80888c11863 0x239c34b819711de 0x23942c0884711c6))))) (q (q (q (q (w 0x2fa458345e389ae 0x2c1e26b88e70a62 0x320401581db1f65 0x1cec42c8e8d1a96) (w 0x3c4c78540018002 0x354c6bb80011182 0x11641fa87550f4a 0x2aac4ff8b650ac2)) (q (w 0x14343c2860b0e8e 0x209c41088250a0e 0x3042ec8e1513de 0x197c42c853111ba) (w 0x222c47285e311ea 0x238c06f88df11d6 0x160426b88e7108e 0x3c5c2618de08003))) (q (q (w 0x626680008987 0x178e22c83a71569 0x626f85730001 0x1cee295848f15fd) (w 0x10c2270c4e10f95 0x20403b86d70e6a 0x361408c811f0f96 0x119c36d8561156a)) (q (w 0x1d846ff48e58b42 0x239c23380df11be 0x320a5f4c5a109ae 0x28fc56f902f169a) (w 0x119c04082911766 0x239c5f48d538b42 0x2fa646f80df09ae 0x5241408adf0209)))) (q (q (q (w 0x2aac5e78219116a 0x714660806700ee 0x47c1d98ed9147e 0x168423388eb17d2) (w 0x2304472852b0a5e 0x37c26b88e71aa6 0x12c46b3410591be 0x1acc55587df0bb2)) (q (w 0x23744dc834f1982 0x230408286590626 0x14a4297852b1aa6 0x37c46f88eb11ca) (w 0x4162d084d711ce 0x1c4c64c864b180d 0x169462982cd1d0e 0xdac4608eb1204e))) (q (q (w 0x23bc35e888b044e 0x371c37744b1820a 0x30a42bf8529041e 0xb347438e930b8e) (w 0x239c4458d93204e 0x1f7e35e8d3909ae 0xd3c472c2f11505 0x12c446e831f0fbe)) (q (w 0x211c08288ef1a72 0x7143d988f68963 0x68c3578d750bb2 0x15fc32586530ade) (w 0x171c64c80810b4a 0x89c1668e871182 0x373c46e8d93204e 0x1af42588115023e))))))) (q (q (q (q (q (q (w 0x416423810511de 0x30040a7802d1559 0x12c604087130f2a 0x268c43d83531299) (w 0x16cc22f84590962 0x2042d28d4b156a 0x37c46f88eb1182 0x135c4738531108e)) (q (w 0xd3c3b08d4e8963 0x135c473888b1482 0x1d8618980df0cbe 0x6ec41782a5159d) (w 0x4dc37787ef08d2 0x14c43b08115027a 0x12c418984d711ce 0x7c458388dd11de))) (q (q (w 0x22bc08288f50cbe 0x137c42388e301be 0x447484d711ce 0x37e2ef8d2e8003) (w 0x276a000c00111e5 0x20aa000c00107a2 0xdc0df4105836a 0xa7c12983e7013a)) (q (w 0x6d408282131ada 0x7946f080611f8e 0x8f45948af2813b 0x6fe2138abe820b) (w 0x1b420f8c1411f55 0x11642b043e78cd2 0x144460b85628963 0x31646b286f88bbf)))) (q (q (q (w 0x12f40118f308df3 0x156c20686788ec3 0x125c455440d8a1a 0x1b7e1aa86de8f67) (w 0x1a4a3efc50d0e95 0x2ea459f47ef9e66 0x20ae72386e50922 0x2fe2417c39307b9)) (q (w 0x15c0fa425d84ba 0x19cc7488f06908f 0x4478488b8ae6 0x22be22789728003) (w 0x107c24484450671 0x2dc04380d30196 0x107e32f8a9e8673 0x3282460c41116c1))) (q (q (w 0x323229ec53d0a82 0x176c30e45418212 0x237e08b8d0291bb 0x1ac2471c5731a69) (w 0x373417448e78cde 0x272467148e997ea 0x2442475cd730a62 0xa1c5b148ef823e)) (q (w 0x2c2c58a48f19452 0x23d62a68c3e91e7 0xc046e1809d16ad 0x38c000409d83ca) (w 0x25ce4258000929b 0x9324dcc65f1849 0x17bc5bb424d8c4a 0x276e5368f988c4b))))) (q (q (q (q (w 0x14c4691863f1a9d 0x2a7e82682f69483 0x3102081c02b0205 0x3d47734acf8ee6) (w 0x2c1e2a78a5295e7 0x4ee0a1813b0f59 0x2c2e02b8055060d 0x22aa59fc0fd10e1)) (q (w 0x143417d4b578a0a 0x2d862558db685f7 0x30431084ab0aed 0x196c2b986c911fe) (w 0x2fa6288886a96ef 0x135c47d88ff18fe 0x242c5bb890709b6 0x2d840dc80010346))) (q (q (w 0x23f45b081b906d2 0x2d867728db686d3 0x2fe60e18b778ae6 0x300618c8c311185) (w 0x30543df8bf1019d 0x28bc058818f1ba6 0x114c1b7823d11d2 0x9e463483f7088e)) (q (w 0x1b641d2859b115a 0x13cc70981150c7e 0x15843e589a3139a 0x2924214890d0a62) (w 0x17642ab888f1802 0x241c23388490182 0x23f40c98e01137a 0xdbe2b984df099a)))) (q (q (q (w 0x23ea600cc31120d 0x135c47f436f86de 0xdbe26d836f184b 0x61a593cb270c71) (w 0x1d340004c3f80c2 0x68c0dc888b1ad2 0x15e47d08b730942 0x17c431088270aee)) (q (w 0x223c48686cd1c2a 0x17642ab836f1216 0x23f42b98c250182 0x3ba41bd488b899a) (w 0x31665f48b089883 0x129c2508d591895 0x31642dc85771f42 0x1a9c7dc836f1216))) (q (q (w 0x119c2b980c10d46 0x19644458d39120e 0x1a8e26d88fb184a 0x2dde2bc825b16ed) (w 0x3b8c35181b91dde 0x19641b4888b1a72 0xda6266836f0ae6 0x242c483846718b1)) (q (w 0x273c70a46a38b72 0x1a8c0cb890d0cbe 0xb22351c90b0b72 0x20845b98aab1e1e) (w 0x409a445ce15104e 0x24347af84bb066e 0xe9422680171116 0x6d41058b23113a)))))) (q (q (q (q (w 0x15dc2bc839d0346 0x196c52580010d46 0x133447d88fd06d2 0xdbc485888f09b6) (w 0x15cc61280c10bb2 0x243429889ee866f 0x212447d8c01032e 0x3042ec84df09b6)) (q (w 0xcdc4618573184a 0x23ea1b4c4cd11fa 0x137c26d88491862 0x197c4868625120e) (w 0x30941b7890b06d2 0x247219bc3371186 0x176423385a71a7a 0xcda1b4c5730182))) (q (q (w 0x30941b7890b17d2 0x2abc7c8843e866f 0x27343c187f31cc2 0x1c6c5cb845f1476) (w 0x53c7c787150e26 0x1fca1b7c5310102 0x6444e689ff1b06 0x1b945c4877b0f06)) (q (w 0xdbc07f80f70dc2 0x13344a985311b0a 0x250a1b7c979125a 0xc5442f836f0d32) (w 0x1604113865b11b2 0x3042ec80e30002 0x15cc0cb898b0c12 0x68c0408bd686df)))) (w 0x18842bc86991286 0x42b980c106de 0x312c8d901c6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(2,93702598165064096694992915),(3,1491011),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,6936804533561963102321),(17,153933305790469),(19,3992298951315386838975187211220002973461708816),(24,62871669742819887916654734),(25,421967749017621098016838501415330152333316),(30,7674732831760427630725),(37,17047003262),(40,7261830578286269596025549368918039),(50,7305658333200229924999),(65,58492522465415955934092620724577951773),(78,72544072401402752992092322),(82,1207024624592855044),(87,8154235589885147807877),(89,999887088273317903),(96,1121527164602957921),(104,7047228260386444394588),(108,1992356458997481521156),(111,279805884750272101416670986287),(112,124824616366432827151122451),(113,15503646901),(115,1966243),(117,307041169708493862060008423452),(118,100067639189659),(119,14161494171),(129,846779399837861169223054827526),(130,77077359874610465344946338),(133,100617461899397),(147,25994340335139282386731012),(153,855784545856987271),(156,136353871487108),(157,1080982120351064196),(159,999917328870793351),(165,215423631761244696245591810068),(169,1585335794821365789),(173,1270067325613342747),(200,1445725305884565583),(201,1139537711398584407),(202,139103053660188),(203,1148554810352263394),(204,631421964108098477983595118724),(207,9445872514449899380905),(208,138550814466100),(211,468399103009685509),(213,1315075283132653572),(214,1315079681179164676),(215,1747425245675167748),(223,9298240007367479238852),(225,810742502202318980),(228,2150190453584585897409895756611588),(229,2150098843603716459575852614696964),(232,20771479608897131142536904881796931609),(234,3800358072196891090951),(235,10846928735012546469894),(236,10847144917140509089798),(237,10847144912193109417990),(245,1040455772629491847),(247,819750800968704134),(248,77380661375799829842084023),(249,1035923583082487942),(250,1035927981531652230),(253,89464311009554755215458329),(256,38387564200829984826531878),(262,108203546837467422681391177),(270,1139548160853287132),(273,140204713058492),(274,18611342099260499994968271632409772081),(275,140754199961769),(276,38085074311363111413989420),(278,1148536114761842854),(280,1855545175393943625),(281,17114554531),(283,9335137992517187502225),(285,4685981958111478079561),(286,102266259734690),(292,126457260597399),(293,15385070972624821321740),(294,8892407128095840411816),(302,15905955972),(304,13577312602188096593959),(306,31133049903827740552192025),(307,4685981958111276752969),(308,4685968444013389733913),(309,945896811412547764048678862926),(312,105016045478050),(317,7047444454062500708488),(322,31133049917338539434254358),(331,3568500366627193245553119452602600813567819780),(339,1153061709118447799),(340,391847256133115929),(346,1396163716931960851),(353,837769598330101906),(355,1387138925356941332),(358,14631420101),(368,8376949633909195151582347344945156),(376,15237402456538739040278),(379,1387137824704405529),(381,2576175538225075449395465035399212),(383,1927609366165757972),(389,55315034761450421757214855),(395,101715093651496),(397,1585320401322975249),(406,155039394127890),(407,963853888912793621),(409,138551150084251),(411,136904701296694),(412,594278926082371302174800093319),(413,1040455773166428295),(414,860288146155643045),(415,1153061707239088283),(420,16912982196),(422,13577312605488242360361),(429,1720444884026351671),(430,1441321209106374676),(431,138003474841748),(433,1148522920622260386),(435,508946892818948116),(436,7464738898073741101205731343147016),(439,633901471628314465609786032225),(440,38388006967723750129573908),(446,80273342496835),(448,188022797295683),(449,68623971425745345577507974570825662468),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(457,178125984538628),(460,990907380232790149),(461,72544072477963946724499590),(468,13208377720165357969481),(473,3837386685925652897799),(474,465523892287816603229916375061739807645702),(475,14462706768234515324934),(478,1121523314164293758),(480,132506655056079),(481,572025878663118877),(484,963883583378350214),(485,1035941177416278150),(486,1035945575462789254),(487,1035945575865442438),(489,792374722761754633654071697433),(490,176478126571600),(491,59488125375526724659727937540952178758),(495,99143871166973854233985028),(497,99136086532888357612363801),(499,9482775009797043257568),(500,1121500773102297241),(501,596756922740393121601631420585),(506,15053020595190753755202),(508,923326993851793540),(510,932334193106534532),(512,124830741496146770780561430),(513,986377388634980484),(514,65894242622850078675615876),(518,114860939934234693262360653),(523,108211478896886720404004943),(527,38388006895661207953637405),(528,1153060606586691772),(530,15503827085),(532,12349513861),(533,21925189782162931568489490078293553299195324579864),(536,8377363106487111451337596602859560),(538,828762948898177174),(540,7342659926432953974919),(541,15237582624165011775561),(542,68628048224738605458245576400566673433),(543,1842030525603495980),(544,128452427041132916653998094),(548,7637744768020833730696),(562,1585335794821341201),(567,2271892346101135253292025345753104),(568,2271892347914856037619194541916176),(572,77379554490089513927573649),(590,1017933924859789459),(594,1139510223473844372),(600,1585320401457242185),(601,1540298698364862486),(605,77077839584555615481380999),(607,34155991511547983381561352),(609,9408961000907109490857),(610,122608969900183),(616,31433842382078812268707848),(624,58654294939653462651035739978771669001),(625,548888),(626,1121488676460232744),(630,15839584477),(632,2292169806059954773563903186337800),(633,115465033918161135642271766),(634,124826092304153396034289690),(639,262472305979671133941301526556),(640,75868175800576053846638739),(652,307041169708493860410606764060),(653,136354543149262),(668,730469250679269274514310184966),(669,311992929939422362203222278210),(670,9408852910117939150934),(671,136354543165644),(672,1135006621899997308),(682,1144037465621446861),(686,279805582297442758076450619465),(694,7748766872050630666602952947908646),(696,27112816739),(713,1153054011731583152),(714,76776087835077566113726638),(728,886468435344661454830715985993),(729,314474552969101674194794111049),(730,53332622934064),(731,84931097580054907558871062),(736,1639371844329504812),(737,1639378441399271468),(742,77078356138415229255475362),(746,34154847844943360432480276),(747,1135039063399170220),(751,7708187255893969360900892949757981),(753,31435650401716857226207240),(756,945896811412502722554310058062),(757,13503584177088541343790),(758,906265805156997957200971751477),(768,140204511453359),(769,1080995317645164718),(770,1144046262788145326),(771,1144045712428351662),(773,3547417),(775,12987016795678822875185),(777,12987016794579311231025),(778,38387564232378824537129022),(782,34156213156237184156172336),(786,5111783787106088918006167784661017),(804,124826203002631686776643639),(819,1711436585461579821),(826,1144052860663316666),(832,124830113842983000930181145),(838,633901772789628503022449770646),(842,77380587570808036647272629),(846,765085332285319247030309634092),(847,7674566194725924208775),(848,21475762193),(850,1157563659545428159),(853,1139548160517578940),(863,26389956952072),(873,1751936540138848260),(874,3481897),(875,1769950938648330244),(876,12618144956902162448454),(877,34155954870293305093595158),(878,89464347903039054343880729),(879,14352044305545041469484),(880,1823994134176776196),(881,3318039),(882,1842008532686258180),(883,15503483004),(884,572025878663102551),(885,89464679944432381115809817),(886,1711492116369088634),(887,3579091736498750930966),(888,11843318661460032880688),(889,9371909852130196578344),(891,6490633536406168386434417777876998),(892,114859759347119225349832758),(894,3318029),(896,3481873),(897,3547409),(898,120960708673669),(899,508960090515644457),(900,108211847831768195333365839),(902,3252503),(903,37480722203628425615786028),(904,3514653),(907,137454121574547),(909,3514649),(910,62870046267194771252543621),(911,238718269719232532),(913,3318043),(914,3350811),(915,2629917),(916,3394439627832545198100),(917,38388006882169101574660118),(918,3547421),(920,3252517),(923,3252519),(925,436899747497435206),(927,92368641335345),(928,106691873013548586677510161),(929,163279154610184),(931,3547433),(932,14352044320389790793794),(933,14499618272979467206722),(934,169336803598372),(935,12876304794493026664514),(936,1819512527466643500),(937,3579082721599223398417),(938,14942340130748496445506),(939,277330607474187983474303238160),(940,14967038149),(941,31435023117833409453522952),(942,138554573168781),(944,465552803077886752121695516220810607116306),(945,11364185256784979992626),(947,140203706269883),(948,13208364209916567248966),(950,3449143),(953,3547447),(954,103366375415977),(955,1121500773102297223),(956,100617462030469),(962,3547457),(963,3252549),(965,1040453574143393927),(966,3318085),(968,29319919473868719998050326),(969,80273342496875),(972,3023177),(973,3481929),(974,124825649627337670324174870),(976,1139534965237014675),(977,1117024662406365289),(978,14610298737421724516418),(979,900800198816596040),(980,1134987379439861884),(981,1143994578694602878),(982,131951194325124),(983,963850593599782998),(984,1139532215585407016),(985,120959769149587),(987,1544804499565822014),(988,6957322111300870817965749740298334),(989,3514711),(991,819735405523927094),(994,176475173437476),(995,89464680084040120937947153),(996,1035908187637710950),(1001,2891824),(1002,684627416702812184),(1004,1008886589873487968),(1005,7748727289405614060789395989651518),(1007,973058653721318497156032217154),(1008,628946084029514202786691473574),(1011,33853944816841031409844268),(1014,136342998818837),(1015,9335115471767989493929),(1019,14056927951404959334448),(1021,3481969),(1022,98966248267911),(1023,139104395960484),(1025,3121461),(1026,762603103169222970812420751366),(1027,8855337958878606925848),(1028,136354073264332),(1029,1116993323170717828),(1031,131951059410985),(1032,5111761499650803220531328954204325),(1037,26389956968456),(1038,38388006895679900456771609),(1045,306086402193415388021812236582894224245934740002095108),(1047,812186591714419610799057207300),(1049,900803498021822473),(1056,15053034108739421585474),(1057,1335320),(1059,1035927981531652233),(1061,1148555906038276244),(1062,3468379728163712974868),(1068,4686035998007800291353),(1073,1148557009912176828),(1074,34088551882774),(1076,34088820334614),(1079,138553499295951),(1085,124826276812127629019258942),(1090,68727060791341),(1092,1117003217700716560),(1093,314474552969070140199497277476),(1094,14942159953224739758086),(1096,981897982156251301),(1097,591805162583386717836973244550),(1098,29319661214948087363190792),(1099,77075810226508334890238102),(1100,9408979015306290380975),(1101,118207298977924),(1102,8523413693230765883526),(1104,1148550411231920273),(1106,1819630179841876074),(1107,1010265462141191375150966825026),(1108,76473081297118850762317849),(1109,120960373563540),(1110,9372026980363782439110),(1111,126457260597391),(1112,1540278906014343187),(1113,15503483006),(1114,12618036865012607426579),(1116,1153061709118103647),(1117,4462650108375732367471811304374406),(1118,314473646274736963220564008998),(1120,1711436586065436741),(1123,119998505593084561550655492),(1129,14499438108649850052614),(1134,314470925970277394524391735344),(1135,3456759802610970293228846808983953707041480708),(1136,1585388572453380169),(1137,132506654777517),(1138,391851654649405462),(1139,1153061707239350462),(1140,103366442524836),(1141,4685909891718998056982),(1142,115758705980227952252215369),(1143,4685909891718528278553),(1144,2211045117290069552543043582042156),(1145,508960090381426750),(1146,1148554259388358860),(1147,108202919607636519910301769),(1148,130857387352233),(1154,38387232159432809294143496),(1160,4685909891718528278550),(1162,10957874945921974403120),(1164,279807093712985176152765308945),(1166,99136086640987943144554504),(1167,9408979020803177095330),(1168,1139543212849635536),(1169,31435650392705809278074888),(1171,968389374981496855),(1173,136349240836228),(1175,1153061709319749822),(1177,3579082725447514112020),(1182,628928550730809070446285496345),(1190,15503646772),(1197,34155733486834873408847880),(1200,99136086640974748803276808),(1203,38388006967746292936679472),(1209,1148555906038005812),(1211,140204712927415),(1213,127247965378616271093178393),(1215,1017926229218082952),(1222,12618036868861838114889),(1223,12618036870511105556559),(1224,194072191664211),(1225,72845455238512379174199438),(1226,2892057),(1227,29319919527911915526496276),(1228,855785096552554646),(1229,1720444885033271358),(1230,6652887863591398307536650763288580),(1231,3468379737509561810964),(1232,3468379737509561810952),(1233,3383639),(1234,2810185),(1235,255044061059611549399232200712),(1236,3383607),(1237,2287643984011888607240),(1238,2287643992258225815572),(1239,3416445),(1240,3121505),(1241,15167946885),(1242,130857387319462),(1243,1261055728110739476),(1244,572025879401316414),(1245,1153060609606951132),(1246,1139547611097522273),(1247,3210102802479491235860),(1248,423386195406520339),(1249,1860056471401062422),(1250,103367843486942513972305945),(1251,1116976829422428209),(1252,1540282755446104086),(1253,1148557009039925468),(1254,3383679),(1256,1387137825643929625),(1257,1387154318519672857),(1258,34088417640484),(1259,1148557009912430812),(1260,38387564200843729929707537),(1261,37783433282871452972195881),(1262,1253448),(1263,589848),(1264,3416349),(1265,2892061),(1266,27807249431208058754859020),(1267,563012083076792361),(1268,34155991655681863155089425),(1269,77078356138423477673042082),(1270,229256563884124),(1272,210562987049040),(1273,12654934865557425012774),(1274,1148519072331514006),(1275,69823509791015207464927364),(1276,1148519072331612310),(1277,139104396001476),(1278,3579091736498885230614),(1279,3514721),(1280,169328750534692),(1281,176478126587984),(1282,2629941),(1283,1085469776657326242),(1284,1396149973305188390),(1285,1153061709319864508),(1286,7674566190327542120583),(1287,1139547607271456840),(1288,140204712927420),(1289,1992356458997280194564),(1290,72241804080033096134967464),(1291,571987392601653286),(1292,11843025890646184722440),(1293,756688860037414952),(1294,2292184663154700393794777030926374),(1295,136349710721076),(1296,9445872513350387859624),(1297,828761849051029640),(1298,226505905651792),(1299,69827377725495),(1300,262470492037476332793191841836),(1301,1148557009375445188),(1302,631424986791600399434116333730),(1303,103366442524819),(1304,8892267488468502978696),(1305,21476401200),(1306,846777897297813652),(1307,436900846270660656),(1308,1144046262788087982),(1309,3416373),(1310,9445872508950931939516),(1311,31435023117833409453539336),(1312,4685909894469454905366),(1313,3137857),(1314,124825428261900238379884582),(1315,2292174757820739162940198124306436),(1316,140204713124024),(1317,140754199945385),(1318,1139511872942579848),(1319,3383655),(1320,1720444883154198590),(1321,999917328870719671),(1322,950360688727212182),(1323,9335052421375286984858),(1324,1955517017344461406220),(1325,8523224521153614848135),(1326,15503532165),(1327,4686036006804967112752),(1328,11437373169107428777991),(1329,10478313637148706897932),(1330,1878069770264682532),(1331,14093884496543895789647),(1332,563017030140936221),(1333,37783433305389451108917273),(1334,169882936098908),(1335,1711437685778554909),(1336,176475173437460),(1337,15167946861),(1338,1148555359906676919),(1339,2621617),(1340,15168315597),(1341,8855455092055700259016),(1342,1121498015665127448),(1343,3449161),(1344,9445881507351677558934),(1345,3375166),(1346,124258908332187),(1347,69827377725502),(1348,31434026881047496273068040),(1349,2629929),(1350,193528073035868),(1351,29140413972516),(1352,58492522495126516876928237622786449452),(1353,42207532655818064223419863250058199176),(1354,628941247698974383220416757902),(1355,15168250020),(1356,846776247694688403),(1357,9445881522747390787746),(1358,4612235508163019161636),(1359,38388006895661207014055961),(1360,828762948898160788),(1361,16710893596),(1362,2271904730338006202848682145497134),(1363,1315075283132653581),(1364,262463237744567271133242507268),(1365,3449175),(1366,99135717629532080812924953),(1367,210015244632123),(1368,129757137633428),(1369,31435650392705809278091272),(1370,31435650401713008532832264),(1371,31241013746371141844342455478259598410942477549572),(1372,77380587593326032837787810),(1373,563017030140936284),(1374,14647012062339038109700),(1375,1135039062660972740),(1376,76171182140342292813521032),(1377,12987192443760871604248),(1378,1062275868309898563590751469634),(1379,9482765988849597718697),(1380,1139514621721690274),(1381,563017030140919888),(1382,563017030140821533),(1383,1950104272545177622),(1384,3449129),(1385,123314603042287727034376258),(1386,4868370109736605151514842136494226),(1387,115461875015701),(1388,99139185689483229163495449),(1389,2029367048981818032136),(1390,1135039062660972677),(1391,563003285104361501),(1392,169328482099236),(1393,1261037034399662085),(1394,139103389196489),(1395,229256563998828),(1396,139103389196452),(1397,1396149973036736550),(1398,14093884498192760496175),(1399,14611532850166615474222),(1400,1130472232456798237),(1401,144295842390971137499199812168315419279364),(1402,21475172369),(1403,1585335794821341257),(1404,77078245444448234050519202),(1405,6004063715513162776193889242218504),(1406,188572754493532),(1407,3579091739247999860806),(1408,1148557009912471759),(1409,16912982191),(1410,208915733127260),(1411,968389382498730167),(1412,563009333559525456),(1413,855785096552194183),(1414,53332622934078),(1415,563017030140674077),(1416,8377090783555639134359324038250583),(1417,34088417640468),(1418,1585329197751697481),(1419,140754199961781),(1420,1085469776657268881),(1421,139654687866976),(1422,1787965337157812228),(1423,69825297047590),(1424,34088551759894),(1425,15503769766),(1426,628933990896997336276363714585),(1427,633898146676437117014570901686),(1428,1148555905367113890),(1429,68727664902206),(1430,68727664902192),(1431,130300517498928),(1432,138555176222816),(1433,69822679785510),(1434,15089828501747556081668),(1435,693272718940605442248134565896),(1436,124258572869796),(1437,136901412061238),(1438,554660008236449400930075508872),(1439,900759511449673749),(1440,34088551882790),(1441,1878069770264682516),(1442,136900472537128),(1443,228700096462856),(1444,1711436586065731629),(1445,3514697),(1446,34155733401252737667211269),(1447,257515709381291302889053274120),(1448,34155733401264832295256072),(1449,14020088513050474045489),(1450,1387137825576951828),(1451,115462211010653),(1452,1261030437330010129),(1453,1017933926738911410),(1454,945824577910313307724025806892),(1455,1589839394112970772),(1456,9298240004068943954084),(1457,277331515939624790701357154348),(1458,1540282755445891091),(1459,1261030437598470149),(1460,119687567288493311217205314),(1461,4612122911575264960532),(1462,1040433780048076967),(1463,74960411403106120388247702),(1464,99136086609449551411879961),(1465,3547445),(1466,1121496924677243028),(1467,9298240004068944093348),(1468,1117010917370028164),(1469,99136086640987943144570948),(1470,1783483730447679532),(1471,136349710721158),(1472,767599902602380218662916603942),(1473,436896997912944662),(1474,8781690634858846077128),(1475,9371594577066536345673),(1476,1819630179841818665),(1477,5172608729973542731641611615355012),(1478,34156139369260889183748144),(1479,13023869734385554604100),(1480,1153061709118447806),(1481,1157562001888608368),(1482,508946892818948118),(1483,1265581320789745743),(1484,3209981195944441618440),(1485,7748194942240954539450896461873196),(1486,38387564200843729929641992),(1487,828761849185280148),(1488,120960373129349),(1489,180871340654600),(1490,983027757818548728225922998276),(1491,1860056471401062438),(1492,12618036865013211799574),(1493,26389956968468),(1494,1121499673590669476),(1495,1139548159443697837),(1496,279245718563242001),(1497,34155733401264832295149588),(1498,154487894016080),(1499,3579082725447514095624),(1500,1121500773102297238),(1501,139103388934308),(1502,139104865722574),(1503,1589839394112970788),(1504,15680241429891399680048),(1505,169328750534676),(1506,896315842521899142),(1507,1148554806459539606),(1508,1148555359906652350),(1509,140203706245310),(1510,1261038134985170951),(1511,3449113),(1512,2629913),(1513,1540347084392816662),(1514,279249566853939220),(1516,1153061709319880894),(1517,1121513968785481862),(1518,136903023714438),(1519,819684822552354837),(1520,124826276857169123924820030),(1521,66498668616648501276983430),(1522,562177046109385386655877040620124123095110),(1523,21475762217),(1525,8855401035659521876039),(1526,8486511133005321936967),(1527,1002816059322052934992117514246),(1528,127008760733831),(1529,1153061708313157822),(1530,1022420481855627428),(1531,1022418282630906004),(1532,76171182113307500104450180),(1533,67798660490777699302040510613112242205),(1534,62870636617056572025143429),(1535,108202919607636519171989542),(1537,828762948898250902),(1538,9408961006405741428833),(1539,8377269068686498840691419730460694),(1540,828761849185247380),(1541,63477898356985088577031112086896042078),(1542,1261030437329993745),(1543,828762948696850495),(1544,8191183131675536392342),(1545,77075810226509984157679766),(1546,1080961229026295973),(1547,940931148534558578333876600898),(1548,633902378470018916152197423266),(1549,8377207150223629689048501349703702),(1550,132506319429833),(1551,9150657041529354633318),(1552,1117019159009239081),(1553,132506654990534),(1554,136901412257846),(1555,1720444885033402430),(1556,77380661380303427791585442),(1557,93701196901639459355156502),(1558,29059702832),(1559,138004548583588),(1560,75264155175732809044402201),(1561,9445881505701738938530),(1562,732948758678933967724783665156),(1563,986406527840714899),(1564,3925084980185476490402000250748499459504652292),(1565,1396149973036507155),(1566,1585336894333083677),(1567,8191250689517230866567),(1568,508967238280806448),(1569,1261037034668236808),(1570,3800421132487614603289),(1571,13221855373),(1572,108202698242201285109932073),(1573,9482775003198496850098),(1574,136354408882380),(1575,247727118241415188),(1576,247727118509875222),(1577,1261048030589820950),(1578,25503432811),(1579,77380661380303427321823394),(1581,1720444884831576111),(1582,391843407707971604),(1583,4462662458455910608499610438803464),(1584,129757875708073),(1585,1148557009375387855),(1586,1153061709319749815),(1587,1148557009375445182),(1588,1139542110049312935),(1589,1148557009912447198),(1590,8032705751221024315005589015511069),(1591,168797668150216573936684183442075429158916),(1592,77380587498732848476881044),(1593,210015244607582),(1594,63473212927221098099327446318045315116),(1595,139104396042404),(1596,120960709066900),(1597,99135754491495030974652441),(1598,1720444884026613847),(1599,37783101264017566357430308),(1600,21475876923),(1601,19949194611138482535448580),(1602,108312969494662),(1603,10920940888539839766533),(1604,1711436584051941421),(1605,631425591586668718407550746814),(1607,31433842382078812268691464),(1608,14094897809208564785231),(1609,968378385771675814),(1610,1148557009375166637),(1611,1017921280006226052),(1612,132506319429828),(1613,1819512527466668073),(1614,1085494518957400239),(1615,1148557009375109293),(1616,981902380337037398),(1617,31434764813864688064708633),(1618,1148548762098712766),(1619,69827176546359),(1620,122060220711062),(1621,8782753830911025701930268279209992),(1622,2302014),(1623,950360688592978068),(1624,34086538346504),(1625,10920981455021548027940),(1626,1445725307562344510),(1627,279253417023741977),(1628,175938505408553),(1629,2576128491667288936085707345477676),(1630,1153060609002537147),(1631,4169459609948582821929),(1632,69787005359715028778042311023429959735),(1633,8296352310013454361379438493581316),(1634,9408961006405741690977),(1635,2576138397908276694651119686049814),(1636,9445881516150320627874),(1637,122408425186410819356295234),(1638,119688342092277903713206338),(1639,208915598770235),(1640,31433842382079911780335624),(1641,1148557009912316094),(1642,2292169806060729590862042806558728),(1643,77078245336349749439611014),(1644,8855446076609772716231),(1645,1585335794821480477),(1646,1144050656941908031),(1647,3579091732646768836616),(1648,63475837468670134038831197),(1649,34088551858198),(1650,1153061709319733421),(1651,8523413684433464918150),(1652,14456814951072598404406563834676953092),(1653,4685909891718528237593),(1654,3800308532600855928854),(1655,855784546662424726),(1656,1860056473280561214),(1657,77380661420845722727334094),(1658,1720444885033402462),(1659,140204713058509),(1660,77380661420846271945867426),(1661,6493974569610130817159),(1662,1261048029516054535),(1663,1396172513025081391),(1664,950360688727080999),(1665,3456759802610970293228846808983953707041439748),(1666,4685968444013859700798),(1667,7674638256168252850309),(1668,94569006997636),(1669,1085494518420717773),(1670,1148554810150936802),(1671,12987016787982040137801),(1672,1747458235386396716),(1673,1585320401457192977),(1674,1035941177416278183),(1675,1035950524204638342),(1676,9335178533710866424028),(1677,15680799877894595477584),(1678,887310293809905828),(1679,279808000370424893023302664236),(1680,4685936918815998140441),(1681,3579091739247999860758),(1682,4686035998008270110749),(1683,563003286044246099),(1684,131404995559591),(1685,13577312604388730871825),(1686,20771337599841348607198328976205774877),(1687,34156213156237184021954608),(1688,4612122919274464075798),(1689,124809335308436),(1690,132506319233197),(1691,15839584420),(1692,140204444623032),(1693,15839584452),(1695,436899746289098769),(1696,101167217918085),(1697,815243901531111464),(1698,127006882062471),(1699,139104932995256),(1700,12618036868861838041110),(1702,855785096552300583),(1704,136905171460193),(1706,272378244514564324466885181462),(1707,10810269458237556883522),(1709,1035925232349929606),(1710,3579091739248268337174),(1711,563003285842878486),(1712,1153054011731345581),(1713,563012082338472009),(1714,1711543788650594349),(1715,12617964804669589348377),(1716,137454457340082),(1717,169328482099220),(1719,10330568524685056909337),(1720,29059063849),(1721,12655038445049581330454),(1722,1148518522240155798),(1723,14647043593583743614985),(1724,1261055727171215367),(1725,1540300898059345987),(1726,1153061708514443439),(1727,136904230830152),(1728,15237906891035434999890),(1729,193520556818509),(1730,423386198627786759),(1731,16912687228),(1732,1148544913740783817),(1733,72844237712862870622011528),(1734,9445881516150522241214),(1735,983009019209995691254937231378),(1736,140204713058524),(1737,1153061708514320574),(1738,1787953244006555652),(1739,238047824592916),(1740,3547184),(1741,1148557008100057199),(1742,9445881522749135626430),(1743,9408924972110023606472),(1744,139104396001444),(1745,119859250946183),(1746,767611684168060962188527058950),(1747,391843407708004377),(1748,1396185707164639254),(1749,1080990367828746281),(1750,1261048029516054545),(1751,38387195238940657974698025),(1752,14093884498192760496183),(1753,169334790578229),(1754,4605248179172709738345306038479912446600773657),(1755,15503753380),(1756,1153060606855192724),(1757,11437553330685045284889),(1758,1135039063399170237),(1759,2695489),(1760,140204713017569),(1762,828761849185206425),(1764,9187518997881305768086),(1765,100617462030484),(1766,15167946901),(1768,1144046262788145329),(1770,704536),(1771,136905304703000),(1772,1062973768954380456),(1773,1540282755714834454),(1774,71939609054679745840750600),(1775,140204443983974),(1776,127006882062505),(1777,981897982155882520),(1778,99516138307731),(1779,1153061708514320559),(1780,15237433991081979469849),(1781,77380587633858430155210914),(1782,115465033918153988346667033),(1783,1139547611097129129),(1784,131957436235919),(1785,4169401057655868694553),(1786,252559716987521837668862312452),(1787,63140865323839464507713281792051175428),(1788,34086538362900),(1789,34155991763780352061521928),(1790,15503491181),(1792,139103388999853),(1793,178283314408939000453610389508),(1794,762591013431397966705764483078),(1795,391842307055493139),(1796,115457101809203891151839319),(1797,262460819745340580137078677510),(1798,508929299559137288),(1799,111225344864159682557190192),(1800,1008926177124515936),(1803,262470492037476332790507159556),(1804,1819630178432114729),(1805,12685050031),(1806,9187302802008508219542),(1807,990907379897245829),(1808,1022421581635739802),(1809,1071983720074371111),(1810,2150116177182228783602249391816713),(1811,2621631),(1812,529900603873446858035872211110),(1813,130857387704455),(1814,1819524075560099884),(1815,7261558255355645797758816974585919),(1816,309519165997544756919495245870),(1817,1121496924677128340),(1818,13208422760010325221414),(1819,99136086636478846428848196),(1820,124826276857169123925016614),(1821,15237433991081509568537),(1822,1022569908321486752808014635049),(1823,1711436584052203597),(1824,14021110831814080692301),(1825,738671712145571973),(1826,1540282755446136851),(1827,14647106643980540108804),(1828,4685909891719534927894),(1829,1148550411634614455),(1830,9445881516149313994914),(1831,1540300897656692758),(1832,1002816059838593314594610159639),(1833,13577884560991651110985),(1834,1720444884832075831),(1835,25502392427),(1836,1153061709319823535),(1837,38085332759437676372213809),(1838,140203236188335),(1839,1000345016090395721732169203716),(1840,1387137825308483604),(1841,208915598663771),(1842,89464532510089730620424200),(1843,140203907670214),(1844,139104395755684),(1845,1040432681274720391),(1846,1139532215585579172),(1847,1711436584052170821),(1848,10478164999671319339020),(1849,3813571725788089097428966604677465285943738412),(1850,1126024165750923445),(1851,2515281262251871046538346673750044),(1852,1013423728363749521),(1853,140203907670182),(1854,108202919607636518030991401),(1855,5760867886269345381003490242985988),(1856,1153060609002799310),(1857,119997989129282645867962438),(1858,13577312604388730732585),(1860,1819512527802261548),(1861,3468379728163981434902),(1862,123622995624126564679229460),(1863,1035947774888738918),(1866,981897982156013608),(1867,111225344864159681416372293),(1868,127006747828393),(1869,140200551743650),(1870,1153061709319471277),(1871,1072076023584797942854734462982),(1872,12617964804669790674951),(1873,1080990361453142057),(1874,68626588210671336022206808027711397910),(1875,9335178533711067709628),(1876,1747420847360221188),(1877,105015642783906),(1878,1153060607996166317),(1879,77380587633858429484122274),(1881,540419908405385789073630399235132445892629),(1882,1010196854899879905402200621122),(1883,1720550988039798831),(1884,1008906931979452512),(1885,10330568524684251570193),(1886,1117002668414541833),(1887,12101532537847171063878),(1888,1819630178902294583),(1889,136351724003460),(1890,9372026980363782176934),(1891,137454121869490),(1892,9408956470916921106580),(1893,428359293447726618612752400430),(1894,8032705751221024314995693410861085),(1895,139103724478633),(1896,101717107875892),(1897,136349710737540),(1898,1085494518957334694),(1899,1117016417277452433),(1900,31435871731111196889497625),(1901,9371594577064925274121),(1902,140204377366732),(1903,1157564207623282852),(1904,1148557009911980201),(1905,1148554809681133743),(1909,127008760971375),(1910,21475876919),(1911,6936804533563708219540),(1912,1842034377115516977),(1913,4169428084752130891798),(1914,8523413693230765883529),(1915,34156213156237182746738736),(1916,1117023562760503398),(1917,4169292957517695074321),(1918,9408979020803647176866),(1919,132504910110884),(1920,1148554259522642124),(1921,815249950523097250),(1922,140204444623079),(1923,72846304045459243500118178),(1924,9408965508355027689662),(1926,631424986754742959875395158166),(1928,1819478441398149124),(1929,69823804974946435258982551),(1930,238710573137821704),(1932,1144046262788145343),(1933,60150848751903525773131908),(1934,72846303851796762539081878),(1935,231985618279807768216952967456761655953773283605053444),(1936,1135007721545826428),(1937,175930383720496),(1938,1585329197751697425),(1939,9445818464105330507949),(1940,508946891745165329),(1941,9187564017384837595190),(1942,9298280511169976664088),(1943,101166882300067),(1944,262474421489161483201370275844),(1946,12138466567739165966416),(1947,837764099563724943),(1948,837766848812695697),(1949,238710573406298120),(1950,15839502500),(1951,1139543211977179300),(1952,8855419053362740609158),(1953,1387137823630499845),(1954,1148554809680715873),(1955,1148540514217672758),(1956,29319919527919614859599897),(1957,4848067889464883355353859535077400),(1958,963883583378350223),(1959,1950074583315062789),(1960,1153061709319626942),(1961,128452537793668148296753200),(1962,15502729255),(1963,77380144848951916751347888),(1964,9408979025201693368482),(1965,851279296895164548),(1966,5172633491494854327308035040927906),(1968,127005875380399),(1969,981897982156275784),(1970,31435871731111196889522201),(1971,1117019159009239113),(1972,999903581216817175),(1973,1148544363783618662),(1974,810731505945059460),(1975,973052910991602402545413726274),(1976,8707854109071897665669),(1977,136905304703072),(1978,8892267504412428337297),(1979,9445881522749135487159),(1980,810742502202318983),(1981,792313664997628419433094897705),(1982,67102135271651103980306574),(1983,77380661434356521609183406),(1984,1040455772226904199),(1985,123622995624126563605446660),(1986,1148540514217820232),(1987,9408843893572164190248),(1988,8191286718314249896081),(1989,1585329197751574557),(1990,1585320400316342301),(1992,175930383654953),(1993,105016045502636),(1994,328789163828781076),(1995,53332622835760),(1996,1387137825644060713),(1997,569519521387309359252769267859),(1998,9150274191577006022788),(1999,828762948898046100),(2000,129757540466894),(2001,77380587633869977376202933),(2002,7674777890300112208007),(2003,62871780490838325389951121),(2004,1261048029516038161),(2006,12987656384900898758750),(2007,8892154900677781692578),(2008,127007083323527),(2010,693309293558906790051440025625),(2011,1148557009911996597),(2012,140204444541135),(2013,9445872498499262005276),(2014,1022421581367271574),(2015,9224371956933029675195),(2016,1144014920800567422),(2017,124809201172684),(2018,58492522500080392986340521343871107101),(2020,6752310066280509227158),(2021,9408961006405741625544),(2022,628946084029563750630406291590),(2023,136900472733736),(2024,15503794340),(2025,62568921720526574835605640),(2026,1261037035473543173),(2027,21475205161),(2028,120956212256851),(2029,824258247879999636),(2030,1382790498151249048521751127997607798269591556),(2031,1010265461698437987236542169117),(2032,1010191112170163810792387452994),(2033,792315781208162599688567537719),(2034,1153054011597389873),(2035,99143871166977702927867974),(2036,446468079780826202061856857903898064109634),(2037,7748727257969004527485739950465046),(2038,15089733919008555704326),(2039,114362699792520),(2040,9334863232799689334808),(2041,8375677594009993519254),(2042,11364216787479929724964),(2043,1646755),(2044,571996610354788228586070671494),(2045,12618036868861837647879),(2046,53174799185892145231804649095668350982),(2047,562164749188525324883156363724867061825540),(2048,124825649627337670323806215),(2049,1022571721747150195295640870967),(2050,381133864703174555897174829952797652434950),(2051,129757540163717),(2052,8818331890087829471368),(2053,122406432757867286043369478),(2054,97308456960020),(2055,1159778962943774404862602389654696778042507289),(2057,2576128490155799620174094440710188),(2058,1144014372185038888),(2059,876630),(2060,71946615422695656987404639681611186180),(2061,111225344864155832655675433),(2062,16778936483),(2063,7342659925882862485639),(2064,15503900835),(2065,77380144848943670346965168),(2066,9335119974269850337366),(2067,140754602909886),(2068,1148544913740849359),(2069,51177813418727112107888941999803482118),(2072,76473708756679523212951740),(2073,140203907670151),(2074,37783470270965980770877486),(2075,12618144960200965808201),(2076,10331005444226245926920),(2077,123315119564631490473680962),(2078,31133049917337438513209366),(2080,8855455068413045653638),(2081,77078356174462170967818414),(2084,1933475),(2085,17614238560735380225243086713983975468),(2088,1035942826683719814),(2089,314468810091802611547632033836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2544077 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4c1f5cfaf07d5 0x18a426f885f0c4a 0x327406086e706de 0x3cbc1f5436f8ae6) (w 0x327418982270c52 0x10e46a243eb8ae6 0x2754642834f03da 0x38c00082ab057e)) (q (w 0x33c43bd44398346 0x4dc181834f06ea 0x197c21c8e6b070e 0x15dc2bc80410096) (w 0x65c2ec86210cb2 0x1c5a020c5730182 0x224425584a10a02 0x18ec6428419026e))) (q (q (w 0xfac12685f10af2 0x9362b980c101c6 0xe1a20cc49d0035 0x171c11e84190746) (w 0x17c464e824d0b92 0x21ca126c5730182 0x15e40d1804b1116 0x19745958b0f0b72)) (q (w 0xe941a784a11ad2 0xcec6a280610612 0x65c2ec824d03da 0x38c00085730182) (w 0x19cc763424d8082 0x32642e48011047a 0x32741268d3b192e 0x15cc06083eb0be2)))) (q (q (q (w 0x107c439424d81c6 0x68c025833b1116 0xe942bb8579190a 0xbe411e8b230b92) (w 0x93415582bf057a 0x65c2ec80410cb6 0x42b980c1193a 0x1334810404181c6)) (q (w 0x29a441f40418082 0x137c430865f0a62 0xdba19dcdd5049b 0x30c446540418082) (w 0xb2c07b8e0486df 0xe3c53f83da8833 0xfec1a68abf0ff2 0x21145c584670b4e))) (q (q (w 0x137c6eb89df0676 0x1042b980c10bb2 0x35141d283c50026 0xc0c35486cc8677) (w 0x155c18a812b0cb6 0x4ae15f85730182 0x19bc7dc89f71bc5 0x4ac4288717049a)) (q (w 0x15cc071833b0f5a 0x137c42f412b8082 0xc567898dc8849b 0x15cc18a812b0499) (w 0x3ee44fb801a8257 0x15cc38b85950cde 0x38c5fc822f0456 0x152c32c88e68677))))) (q (q (q (q (w 0x2e2c20fc36b13ea 0x35141e280611472 0x8ac19d87ad03da 0xc54095814517f2) (w 0x1042b980c101c6 0xf162eb8dd88257 0x4aa21ccbbf0abd 0x1ac2095c4cd09b6)) (q (w 0x250a24ec3030cb2 0x1f12280c8d91862 0x1404596837b0c82 0x14044038c408a03) (w 0x16e406085d90e7e 0x46db81bb0346 0xe8469d84df01c6 0x140609580410ae6))) (q (q (w 0x20cc4078a1915e9 0x68c28088d51072 0x137c0e28db70376 0xfdc1e4859b0742) (w 0x133402085730016 0x5dc24e45018256 0x140406a80cf02ea 0x2ca41b18c150caa)) (q (w 0x166c45681e9020a 0x6ec01a84cd0792 0x29ec69d8db70ba6 0x15cc1fb84250742) (w 0x2c02080e70aae 0x1042b98add0256 0x397408240358256 0xd626d80348083)))) (q (q (q (w 0x378418a84c30fc1 0x4ae2b9831303ca 0x253c095836f1269 0x38c01a819310a2) (w 0xcdc26f84db099a 0xd619b8035137a 0x5d63cd87fb06d1 0x70c1fb800b1f99)) (q (w 0x34ec6db8abf04ae 0x197c59641778ae6 0xda6320867a862b 0xf146b4822f0ce9) (w 0x5dc1fb83ff0942 0xbe42b984db17ba 0x38c26b86cd0cb6 0x15cc2cc81ed0b2e))) (q (q (w 0x8ac5978dd882ef 0x233414885731472 0x2cc44b1865f12ba 0x1654250865686df) (w 0xfdc55f83c5045e 0x166c45681e905f2 0x135c366865b06de 0x5de071857302ee)) (q (w 0xe7456e833b0f59 0x1fe430c41e98ae6 0x16e449b85a712f6 0x7a469d8db71022) (w 0x176407185731a8a 0xbe64ae88cd0522 0x95c0e1800b17b5 0x3ee40718d3b1b6e)))))) (q (q (q (q (q (w 0x18420f82cc8677 0xbe4694833b03d2 0x5dc6868fb910a6 0xd426684d70ae6) (w 0x135c4a34177866e 0x5de26f817683d3 0x5dc26f819303d1 0xcdc01a80e3099a)) (q (w 0x68c79d887482ef 0x42b9857905f3 0xcee46689370102 0x2a140f680f1070d) (w 0x327411e8f1d057a 0xdbc2e4833a86df 0x12ac25083a31d72 0x214c2b984db1146))) (q (q (w 0xcee26b80e309be 0x20419d82f91b6d 0x136c4668853126e 0x38c00084df09ae) (w 0xbe6401867a81c7 0xcee33984f91ad1 0xd419b80e302ed 0x2747c0839a806b)) (q (w 0x23e41f580e70256 0x15cc19b80350626 0x93c12a8212806b 0x38e57e84bc813b) (w 0x1f1a095cccb1149 0x363a0bbc293122a 0xbe4165433796ca 0xb2a1b7c6470c7e)))) (q (q (q (w 0x2e0c3d2436986d2 0xe6e07b81471aee 0x2fca1d0ce8d114d 0x337a1e2c1970bde) (w 0x290c4cd43eb80fa 0x1276298841f86ea 0x2612261cbf10f55 0x2a6227cc9631862)) (q (w 0x12c7e845018576 0x165427c89448b2b 0x18961958a2889f3 0xa041528edb1035) (w 0x19c0e28ada8d33 0x1b3434c821b0426 0x47c16282ad0326 0xdc26146a390c2))) (q (q (w 0x86c1278b6c8987 0xae415d84c3042e 0x45fb82e505d2 0x12c01a86590d46) (w 0x130e26f8595128a 0x2eac4c28d630735 0x1c14086991036 0x47c6af897d05d6)) (q (w 0x3dc12082968d33 0x35ac164802306f6 0x28ec38d877b1982 0x1dac3b889a90eda) (w 0x357c5c182eb000e 0xab408f8ce306a2 0x28a422f8a908d47 0x182c12087830fae))))) (q (q (q (q (w 0x53440d8b990e36 0xbcc0e2821500ce 0xd541a886990d46 0xab44c58d5f19c6) (w 0x130c52580010326 0x137c430811f1706 0x25f4175800711b6 0x13344aa80350096)) (q (w 0x16544a289630956 0x26a40fc82f28987 0x5343898b991036 0xab44308081023e) (w 0x2da466d41f98002 0x137c0fc46999f1a 0x25142668955006a 0xb320fcc4c30b2a))) (q (q (w 0x19cc6b445958be2 0x1654471823d0572 0x128445f80c10be6 0x14ac6ed40c18ae6) (w 0x218406084f88b2b 0x258c26181f909be 0x7e608f881a8183 0x15e2060c4d70181)) (q (w 0x3046db44c38c42 0x36f447440c18096 0x15cc2bc8db7073a 0x10fc453829689f3) (w 0xb2462a837b0482 0x26bc38d89ff0ef6 0x1dac3b889a91476 0x19f22f8c0ff01ee)))) (q (q (q (w 0x12cc21f867b1082 0x14bc4d789a318aa 0x268438a87130482 0x14c0a68b991036) (w 0x17c41798df50092 0x1c154835506a2 0x3dc156811f05d6 0xd40fb888101fe)) (q (w 0xb1445480fd0b02 0xd408f8c4f028a 0xc640dc84f88093 0x10fc1aa81d080a7) (w 0x7461758007114e 0x3b8418c8d3900a5 0x26bc3c18d6489f3 0x21a22f8c7150e36))) (q (q (w 0x13e400046a386a2 0x2c0c32982e289f3 0x1aa618c8ee11dc6 0x126060804909f1) (w 0xd946f18a070b25 0x301418e854b0aa6 0x1af42f78d39198a 0xd962c08ddf1bae)) (q (w 0x2df227cc2951f2d 0xd44146802b174a 0xdec16582c906aa 0x1e145b989a306ea) (w 0x1c2b087d70f96 0x164e23382ad05d6 0x1b9e09183ad0979 0x338c589802b1c8d))))))) (q (q (q (q (q (q (w 0xab4175800713aa 0x1db656f883e8e7f 0x14343e2c5bb1611 0x1c297852b1fc6) (w 0x3c7a3f0c78505d6 0xd44140828d0136 0xdd41bd884f06aa 0x215c17580070b26)) (q (w 0xac0d187730f0a 0xab45b982cb0592 0x215c3f084f91052 0xd4060804906ca) (w 0x26c23389de8137 0x26e02480c106ca 0x26c3eb80491585 0x318204dc69708ce))) (q (q (w 0x20fc288867f0b72 0x205c4ff8ac28b27 0x119c04d80010b26 0x26e204dc4db109e) (w 0x48c0908b732056 0x43958827055a 0x1b3452583571b62 0x155c01a82eb000e)) (q (w 0x14c40fb86770c12 0x6e447445938182 0x214404d85928e57 0x135c429809b899a) (w 0x18843438dbc8b27 0x6e4395839d0af2 0x196c2b98d511d32 0x3a7a3f0c4d710a6)))) (q (q (q (w 0x2444413804f0242 0x3041ab8db11666 0xab442f859306ca 0x214c3f080010326) (w 0x1c266885109ae 0x164e0fb803505d6 0xb2416581230205 0x1dcc5b98aab1b52)) (q (w 0x36c469288271042 0xd94060853106ae 0xc640008035055a 0xd5c587883e8207) (w 0x37521b2c0c10cbe 0x3752081c6090206 0x7dc0818f2d0326 0x133442841038632))) (q (q (w 0x26c79647e18326 0x7dc081885b0fc2 0x214a04dc31d0632 0xc7404d810389ae) (w 0x26c26f85928137 0xc761ab83708137 0x39521b8c6d7076d 0xb046b443b7939a)) (q (w 0x40242cc42c18cda 0x40a2c9cb6d047a 0xfec4fb410389be 0x119c3b645998976) (w 0x26c4228291109e 0xd9236bc4db0206 0x40c01a8573032e 0x1a7a0cbc6d710b6))))) (q (q (q (q (w 0x18a406a43658316 0x1a7e0ac816e8c53 0x1b5e148846715bd 0x1db62fe8f031895) (w 0x65a3f0cb391b6d 0x32fc427419789be 0xae419d8de28fe7 0x2b24757823d10c6)) (q (w 0x29242fe831f1c02 0x35447dc86690d6e 0xbac26f885f0ae6 0x210c081809b006a) (w 0x129c6db433b832e 0xc7c24f8d6905a6 0xd404d865b05d6 0x32fc1f2884e900f))) (q (q (w 0xb646348db71646 0x3e8c42d88070d22 0x217c42280c106ae 0x35442ec8573032e) (w 0xbac32d831f0206 0x3d2a1f2c09b006a 0x210c1f2866b0cda 0xc7c70081031aa2)) (q (w 0x26c01a82eb0cb6 0xf962b9819710be 0x2ba469d82d90841 0x196c18f83e50b9e) (w 0x217c04d803505d6 0x10aa1f2c573032e 0xe3c2d384f100ce 0x29ec0d1827f074a)))) (q (q (q (w 0x18144568d3b109e 0x173c5728ae9084a 0x35442b9855707ee 0x1b0c42d82910206) (w 0x21140cb885f07ca 0xb5434944218136 0x19ac28e84951ad2 0xd5c1cb87f285ab)) (q (w 0x176404d8845006a 0x1b0c42d81031aa2 0x3040cb885f07ca 0x3ec424a88ba884b) (w 0x18144568cbf109e 0x15cc1ab884307fe 0x30442286c310b6 0x35442ec80350136))) (q (q (w 0xf943428db70206 0x217c2128d3b0ba2 0xfbc3f9442b832e 0x111c7628ce700ae) (w 0x10ac6f185ff089a 0x1b0c42d8421084a 0x15cc6a885d907ca 0x40c175884510be)) (q (w 0x3041ab81970136 0x26e26f80350676 0x612081c6b71535 0xed20cbc0b906da) (w 0x12443bd850d1346 0x16f43728be713ce 0xbac00381d1114e 0x1d408f8d5f0d46)))))) (q (q (q (q (q (w 0x383414887d300da 0xcee008840483a3 0x1ebc459811f1c91 0xe261d283890fb2) (w 0x326a1dac3571481 0xf961bd8be712e2 0xf944688ec111a9 0x314c42c894287cb)) (q (w 0x101608f86810e26 0x2c2210c65f194d 0x33606980cd04a2 0x1c4a128c0171e81) (w 0x47c1da44259386 0x94600d82508857 0x359a278c5e11a09 0x1dcc55582f51eaa))) (q (q (w 0xd5c72a88271042 0xbd601a809b023e 0x395417a8acf104d 0xd404d811f06ae) (w 0x19b62b987e085eb 0x30217ac65f05e9 0xd41a78357078a 0x165c23d8bdc878b)) (q (w 0xbac2b98b271c56 0xf145d888370cb6 0x13344a3811f119a 0x1f4e26b80350136) (w 0x3043e985d905e9 0x135c26689471e0a 0xbd42ec8ddc8fa7 0x1f4c35e80c106ae)))) (q (q (q (w 0x136c49b88cd0102 0xd404d84cd128e 0x347217ac4d712ba 0x3a640dc8f070662) (w 0xc642b988e30e56 0x2574451800105ea 0x13b451042f589ae 0x351c36183190b8a)) (q (w 0x44ae82f51662 0x409c70842f589ae 0xd3c0608ae91ea2 0x13441bc8f230346) (w 0xa442b9897b0efe 0x196446680810b4e 0x136c49b80010632 0x135c2668947023e))) (q (q (w 0x13b617a80350136 0x24dc395cb951199 0x13344a3811f09b6 0x26c26b82f5006a) (w 0x1f862b98ac68fa7 0x427687d31496 0xbcc1558c0889db 0x288a3e9c7131352)) (q (w 0x7143e9814d00ce 0x251c08f80011646 0x135c04d8035099a 0x1fce67e8ffc8fa7) (w 0xbac003877d0e2a 0x93c1de87d2900f 0x32bc686876d013a 0x1aa477781b917ee))))) (q (q (q (q (w 0x292c36686971146 0x135c27682f50c12 0x403452d409d8002 0x42479487ad106e) (w 0x404e80f30222 0x251c08f84db126e 0xd404d84d7099a 0x24dc39582f50c12)) (q (w 0x13344a3811f09b6 0xbd401a809b09ae 0x27418c872a813b 0x24dc4a3811f05ea) (w 0xd426b84db099a 0x30204ec0010136 0x1c6217acc050d02 0xef60408c5302ea))) (q (q (w 0x3542276cc310135 0x2742b981b90986 0xcea261c0011496 0x14c4060433b802e) (w 0xd46ee8de90bde 0xbd2354c09d0136 0x1c4c04086a9069e 0x26c08f809d18a6)) (q (w 0x47c1de42f5806a 0xef604e80350136 0x38647c685950ea9 0xbd41de897110fa) (w 0x182c4d187830fae 0x314c44a87130e36 0x27417580070102 0xbd601a809b023e)))) (q (q (q (w 0xbac003808311a9 0x1f5c38d878311a2 0x1af41e243bd8c16 0x3040a683bd0d52) (w 0x27340028ded1aee 0x1c2c089a91346 0x26c08f809d05d6 0x1639b8867006a)) (q (w 0x26dc0a680f51aed 0x1c3d280050e26 0xd404d811f05d6 0x3572002c86711a2) (w 0xf921e2c52b0a12 0xacc4e48529198a 0x1bc5f785391b4a 0x268c4db814d01ea))) (q (q (w 0x3043c287730c16 0x3e3421587d70f96 0x2e0c1e280050a1e 0x160408f82f510ce) (w 0x26c01a82eb000e 0x10844a94005813a 0x253c7e589bd0182 0x232c6a884ed0bb2)) (q (w 0xf4404e8035000a 0xace2618005899a 0x2742ab87e10d99 0x140008a4b0632) (w 0x14c00042f58566 0xacc17a8ee100a7 0x24fa002c001000a 0x3f2c06042b389b6)))))))) (q (q (q (q (q (q (q (w 0x232449a89bd080a 0x27401a84db099a 0x1415984c30136 0x24ec0e888c88567) (w 0xacc002858109b6 0xd404d811f013a 0xacc33b860900a6 0x136c266893480a7)) (q (w 0xbd63c28e2683a3 0x14e029800503a1 0x1016294834f19a5 0x3abc431851d1ec5) (w 0x136c72c8fb91592 0x30407380010cd2 0x108600282b30c12 0x1082261c4db1285))) (q (q (w 0x14c26180c10d6e 0xd40e8842b000a 0x1086002809d0136 0x270c67587cb0c1d) (w 0x74408f853104d2 0xacc002809b006a 0x3d147574269813a 0x9a406086b70cd2)) (q (w 0x14c21085050986 0x14159860901ce 0x942002c001013a 0x1adc431869109ee) (w 0x22a40e840538cd2 0x26c0a28005058a 0xbcc1a78f68813b 0x14f2134c2ad15d6)))) (q (q (q (w 0x227c4eb8a9b0b9e 0x3de40f742b38d8a 0x196c210cb230416 0x1744342844d0bfe) (w 0x149469d8db71942 0xd417584a70a3a 0x22a426b89471aa2 0x26c0a28005058a)) (q (w 0x11342ff84208857 0x14162803505d6 0x2c52e8ff88843 0xcc425d453d8ae6) (w 0x275c54d80530b9e 0x15cc756823d0c0a 0x12543358d688c1f 0x1aa48128fa08d53))) (q (q (w 0x4c30782350586 0x14f40e1820b113a 0xbac32d8ead0842 0xb14454889f006a) (w 0x15cc04d8145000a 0x22b413c8e288843 0xb0229ec6051ba2 0x8f40f383fd092e)) (q (w 0x14f422685ff1646 0x30c44658ecf0376 0xf4421086590d6e 0x35442b9889f013a) (w 0x135c4a389bd129e 0x51400282c51152 0x232a210c42b0136 0x1dbc0f3879b07c6))))) (q (q (q (q (w 0x2a141608269070e 0x17fc591823d038a 0xd4228844d08a6 0x253c2338d51113e) (w 0x135c4a3809d137a 0x51400282c51152 0x15cc5dd89b30136 0x10846db84a1071e)) (q (w 0x22a427688ca84d3 0x26c0a28005058a 0xcc402986048583 0x3bd42c94331846a) (w 0x295c160833116da 0x9a465086a901da 0x19b46db8bbb0942 0x26f44a7842b0842))) (q (q (w 0x15cc26b89471aa2 0x22a401a82eb113e 0x26c0a28005058a 0x276266809d07a2) (w 0x9a628e852504a1 0xb064398357196d 0x29aa198c51110e5 0x840048721065a)) (q (w 0x298c0b681170236 0x1c6c388814f0292 0x1c4e885110eca 0x3f401a82ad05d6) (w 0x251a196c09b000a 0x254a210c4d7099a 0x1334210809d065a 0x53407b8d768843)))) (q (q (q (w 0x30344ca8f248857 0x1334210887288a7 0x19ec4018d6a8843 0x14f63308db489db) (w 0x2c8c762844d0b31 0x2fe411782c30456 0x14162809d0016 0x12bc26d88930026)) (q (w 0xd417585730842 0x24dc19688708587 0x28922c9c4db09ae 0xd402486810a62) (w 0x313a2ccc4210136 0x1146d2873511a6 0x160417981c5113a 0x1415682eb000e))) (q (q (w 0x108408f84af09b6 0x17fe2b980350136 0x2b8411f81a316c1 0x52403780f71c0a) (w 0x1dc451d871b029a 0xbac00385ff0ed6 0xd408f809d055a 0x26c21085930c12)) (q (w 0x3822ffc573000a 0xcc463849102b6 0x3acc391814b0352 0xbac0038b7d0ea2) (w 0x26a417981c71346 0x2562019c2ad023e 0x52e72980e189ae 0x15c445386490a2d)))))) (q (q (q (q (q (w 0x2c7437086e50f86 0x6a433e85bb01ee 0x28043318ccf189e 0x3e64530814b0066) (w 0x26a43fd87d713a2 0x1c643058a3b135e 0x169c0a687150e26 0x16042c985ff0102)) (q (w 0x47c15682eb000e 0x182401a809b0842 0x14f43af4033800a 0x1c1b78d6b09da) (w 0x3cc699414b85d6 0xbcc0ba876e82b7 0x7dc04082c3038a 0xd408f8005055a))) (q (q (w 0x136c4a1809b0c12 0xcc5988d510842 0x166446c4175813a 0x250c598846702ea) (w 0xce04e84db0066 0x1a5c69c8049063d 0x14162814505d6 0x26c5988421006a)) (q (w 0x12604e80331306 0x2cc402489110181 0x108408f809d000a 0x21f2024c0350136) (w 0x126024832d0066 0x1404ec35710c9 0x10840608035023e 0x3f2c02440058136)))) (q (q (q (w 0x108400284af09b6 0x12bc26d8fca806b 0xd47b98421000a 0xc6400040058066) (w 0xab41ab8b128067 0x1260e68cb2806b 0x341a04dc3510dbd 0x15247df40c19632)) (q (w 0xcd433a41758932 0x286c4db8844838f 0x338400042c381e6 0xcb628888668633) (w 0x154c7c3433591b2 0x12662a98f888843 0x305a276ccdb10cd 0x119c5a245179cc6))) (q (q (w 0xeac218453d91ae 0x17141668d3a8863 0x164e67f8b7c8ae3 0x380a2ccc5511991) (w 0x53c06e80470042 0x1cb4531816d0292 0x2f1c37945ff8c16 0x52466d88c3022a)) (q (w 0x1e0c5e789ff136e 0x336a302c8cb0efe 0x17c451487d70a5e 0xd4416183c50c16) (w 0x98c3bb88c3023e 0x18141ba837b069e 0x350c42288670a22 0x234446280f31436))))) (q (q (q (q (w 0x230a307c0011196 0x192608a811f1c66 0x182c4d18b650ec1 0x234427687d70f96) (w 0x101c30786491abe 0x232c00288cf0002 0x2c0c51a88c289db 0x1af446a86031d82)) (q (w 0xdd41a786b50d62 0xfdc00288d11096 0x2344462852f0eaa 0x14a437986491abe) (w 0x2364203860f09da 0x196626688cb0002 0x3a2435e823f1851 0x1a8c1ba83e5069e))) (q (q (w 0x1d5432c830f1186 0x13b429486f30a5e 0x234446286491abe 0x183c00088cb110e) (w 0xf9646c8407099a 0xf94276c4df1089 0x3cc4259867c87cb 0x2344433851101ea)) (q (w 0x144678d5f080e 0x8c26688cb11b2 0x2f3c27686490292 0x1df43bf89a3135e) (w 0x430783e50ef6 0x1334465840711b2 0x1966283873a87cb 0x2c72258c52f0961)))) (q (q (q (w 0x47408c8b690042 0x5240a78cdb14c6 0xbfc38a87cd0e22 0x19b628880fd1686) (w 0x191c012898f1bed 0x2d0c16582d10a0e 0x1df44d18a3b135e 0x98c73946a98ef6)) (q (w 0xdd41bd8647055e 0x1e0c165835d0a0e 0x1c6c51d8b431346 0x219a36fc7150e26) (w 0x101c46888c50cda 0x14bc12186248e57 0x298c0b682630a56 0x1c441ba837b19b6))) (q (q (w 0x2d0c17f877d0f9a 0x1cac27646258a22 0x133446c83e51196 0x158c207817087cb) (w 0x2d0c17f87cd0e22 0x286c43385110c4a 0x3cc46c88d1118a 0x189426988ca8c4b)) (q (w 0x18965dc800089a7 0x230c35e83bd0585 0xdd41a78bb9204e 0x4307860507e2) (w 0x3cc43384e91196 0x11942ff88188e57 0x1df43e685df1f1a 0x19b45a183f10bff))))))) (q (q (q (q (q (q (w 0x13a443385110e56 0x3cc46588d1118a 0x2d0c1f985fe89d3 0x219c2ffc5110cda) (w 0x10bc07988d1118a 0xef435e833e8e57 0x62446181650586 0x18141ba834f1772)) (q (w 0x4241f98867017a 0x1cac000860f1a86 0x13a474a842f0aa6 0x183a05ec0f31196) (w 0x17fc0b88563081e 0x232c46888c50a22 0x1f5c38a89e101e6 0x14345a142c38c16))) (q (q (w 0x219a19fc7150dbe 0xcfc30783f10586 0x1446788d1118a 0x342161c0f31196) (w 0x43078bb90a1a 0xbe41ae40d18cbe 0x9444542f9848a 0x28a417d86e10762)) (q (w 0x1aa41bd82f91c5a 0xd4c1ac85070a1a 0x197c068849d0dd2 0x2f446188db0de6) (w 0x45408f811d0232 0x232c1618149029e 0x1446788d1118a 0x134c42284cd01e6)))) (q (q (q (w 0x1f1205ec3e511b2 0x2e7c62b40d188c6 0xb0e35e830f056e 0xbe66c990271d29) (w 0x217dc467171d 0x349c57f42bb8576 0x38c32484ec877b 0x1446788c90756)) (q (w 0x14a426d832d0002 0x21341cd89a0865b 0xfc636f814e8737 0x12c43e78a7f105d) (w 0x1e241f9c3f508b2 0xfc407f86d30dca 0x14341cd81191b0a 0x12761d58659077a))) (q (q (w 0x152c4d18ab711b5 0x3a543e587d10882 0x10bc22c84b1016a 0xdec37f87a504c6) (w 0x1aa403e8d7706ea 0x46424e8077028e 0xef46c2850d0736 0x232442283ab0cb2)) (q (w 0x234446284db09be 0x2d62948005119e 0xe6e33085071575 0xf9446c80b50659) (w 0x2d626688cb017a 0x364a196c87b1505 0xd3c578449d8d7a 0x17d435e849d0d5a))))) (q (q (q (q (w 0x134e4658d310de6 0x23241a783ab11c9 0xb0c26d86b11186 0x233c443866f0d7a) (w 0x1ba446d42c3800a 0x134c74a82c309d3 0x4052161c8cb0c92 0x1bcc20f834f07d2)) (q (w 0x211418b8d3911b6 0xb0e46a80010586 0x198c39f89a90b25 0x230c11f877b0c82) (w 0xdac74d8375161e 0x234435e82f9069e 0x13a400288cf110e 0x219c46588d50586))) (q (q (w 0x21142ae84e48587 0x2d0c33e80fd0c7e 0xbe600288cf135e 0xbe41f4c7cd19b5) (w 0x2d419a82c31196 0x133443383e5017a 0x3f42ff42f991b2 0x231417c852f09da)) (q (w 0x133443388cb11a2 0x184c33f42f991b2 0x1c5430589af0fae 0x158a269cbab0292) (w 0x18347ff44e58a7a 0xdec33f85bb0c22 0x1f343e58785135e 0x3ec07a84e50fae)))) (q (q (q (w 0x21143248d5f09a6 0xb0c17c800109be 0x232c05a833510ce 0x23441f280bd099a) (w 0x2d600288cf11b2 0x2f658786411625 0xd72161c36b204d 0x8437042f981fa)) (q (w 0x53c0b8811b022e 0x182c3968ec10292 0xcac11443358f0a 0xcd41bd8375050e) (w 0x1cb40b68785110a 0x6c60d88000866b 0x2172c2e50001 0xb8c00043e59332))) (q (q (w 0xc3e187800085c7 0x2087c10f0001 0xba400042e785ce 0x44e162811285d3) (w 0x2084c1090001 0x44400042db85b6 0xb7616e80008223 0x20dbc1b70001)) (q (w 0xadc000430d861a 0xd1e1628346856f 0x2169c2d30001 0xae400042d785ae) (w 0xd0e1a180008573 0x20dcc1b90001 0x70400041bd837a 0xc9616283248383)))))) (q (q (q (q (q (w 0xc8218fc2c5063d 0xb140e14321858a 0xd2616283488387 0x216cc2d90001) (w 0xd1400042df85be 0x134e5258000868b 0x2272cbad0001 0x2dd400044e99f3e)) (q (w 0x3b616280ec89db 0x229ecb170001 0x2b240004593973e 0x181660c80008bff) (w 0x2306cc130001 0x2fd4000460f9806 0x184e5fb80008c23 0x2324cc9f0001))) (q (q (w 0x31c400046a9923e 0x1b7e63480008d5b 0x237fc7770001 0x3794000472b9b8a) (w 0x1cde6e580008e6b 0x239fcaa10001 0x2f14000476197c6 0x1db63bc80008ed7)) (q (w 0x23b7ce1f0001 0xb1470d410b8216 0x1de667780008eef 0x23e1c9eb0001) (w 0x293400047758eea 0x1f4e7ac80008f8b 0x23f0ce010001 0xb1445448039d92)))) (q (q (q (w 0x1a36162868c901f 0x3fc2408c2c51f25 0x1a54000482f858a 0x20ce80380008d2b) (w 0x241ccab90001 0x3374000484ba072 0x10a6214800090c7 0x64a434cfb70001)) (q (w 0xb147b64193858a 0x224e73a80009123 0x244ec2c51eb5 0x28bc000430b8616) (w 0x22a68208000914f 0x2456cd350001 0xb143fe44a5894a 0x7600e8000858b))) (q (q (w 0x23fecd410001 0x32bc0004435886a 0x22ee7ed80009167 0x2469c8e90001) (w 0xe6400045018a02 0x15062a080008733 0x246cc8e30001 0x120c06a400185aa)) (q (w 0x81471183e085ab 0x4f409b87ae840b 0x1f603e8c42827b 0x285a471cba31239) (w 0x4aa473c1d3050e 0xe4447148e98f0a 0x340c51480ff00ee 0x26a44e68c3b06b6))))) (q (q (q (q (w 0x14b429982ad0b42 0x2a0c2ed84671a0a 0x16844738ef7051a 0xd6e15683570bb6) (w 0xf9e35a83e70d65 0x1ace33882b90cad 0xde2471c6130af5 0x2022059c0c70166)) (q (w 0x1fca20dc4f70836 0x2c543eb87850c16 0x17ec1f344f7823e 0x104c69580268fe7) (w 0xeac71b86431892 0x1fcc4b58ba90b42 0x25d47f18375069e 0x268c4c084671252))) (q (q (w 0x257c5c183c5149e 0x1e143e58bbd0aa6 0x1fec3e78a7f0fae 0x13dc23385630fa2) (w 0x26244ba89291302 0xed64af8505076a 0xcda209c4dd0f45 0x1dec3bf89a3179e)) (q (w 0x1d543d28b89066f 0x1e8e28785090a62 0x35e458e888d1381 0x2d9c1a98e2d16fa) (w 0x2e5c1ba8fd71f22 0x1e8e29887a30322 0x1f5c61e8d8318e9 0x1c4c3058b97139a)))) (q (q (q (w 0x2702473cf911fae 0x36444c048f981ea 0x261c2af850517ce 0x239c3eb898919b6) (w 0x25d419b8d8f0c16 0x29a219bc8f91252 0x39c45be48e78c7e 0x2d9c14186fb014a)) (q (w 0x2c3419b8fd715ea 0x25d43bc88d70b6a 0x1f5c396860b0f0a 0x4543e689af0cfe) (w 0x336c3e589a30972 0x239c7a4890906d6 0x29407e8b42814b 0x2ef2052ccdb0f9a))) (q (q (w 0x35bc3e186491c9a 0x1f5c632860b1212 0x33dc35c855f1dba 0xa0e45b80a5130e) (w 0xda651d89af06d1 0x8a4264814b12a1 0x2e443608981051a 0xdd41bd8263069e)) (q (w 0x197407e83690efa 0x262428986630b5e 0x19fc288895f0cbe 0x19044e88b731032) (w 0xbbc3228c488297 0x4d445d42ef949e 0x16be0d28e64826b 0xd5c6718641194d))))))))) (q (q (q (q (q (q (q (q (w 0x24d41e881d08c93 0x1de60dc857e8df7 0x1f0e0e683571179 0xd3245dc09b1d51) (w 0xdac5ec48bd8bb6 0x3f5c80949158d6e 0x375248ec3751f22 0x14445a1491f828a)) (q (w 0x3f0c2e28fa092f7 0x2ed460649998a4e 0x257c41d88d710ba 0x29940798b569373) (w 0x14744cc49bd85a2 0x125c24a833a9333 0xff40478fa48677 0x409c3108bc89383))) (q (q (w 0x15c02a83089387 0x2fc11e405587de 0x17d42a984550ece 0x1156030901e817f) (w 0x27262e481bd0afd 0x38ec4e28feb05c1 0x27344d18531023e 0x188631086b485c3)) (q (w 0x11444cc49cf99f2 0x28ac35c8d910c62 0x13541cb85c519ee 0x27be365863093d7) (w 0x32924fbc9c30a4d 0x152500cd170bea 0x28041e7405588aa 0x3fdc75580549403)))) (q (q (q (w 0x2a5c32983971392 0x216474d8988940f 0x13544af8ff7142f 0x254448483971392) (w 0xf444ef84cb09b6 0x1c5428889ec9433 0x238c079814910fe 0x5a4f6c57f0b72)) (q (w 0x27b419189c11386 0x47c50c88591312 0x4c0058a071212 0xf444ef84dd1fee) (w 0x136c4a884d512be 0xe5c2bf8eff0996 0x20224e0ca970c96 0x262450089c3017e))) (q (q (w 0x192c4a88859142e 0x1db4084892a9387 0x3b0c39a47378e6e 0x19dc49585010666) (w 0x14c44fb89888e6b 0x27fc1ba855f069e 0x19fc40c88170f0a 0x270c48487350732)) (q (w 0x25441e889df1fee 0x3f4433b89c90996 0x15fc2dc864b1dfe 0x136c4af89c10632) (w 0x2a5c328839709aa 0x2be05783988edb 0x286435788591311 0x192c26589511212))))) (q (q (q (q (w 0x277c2bf862b0c46 0x135426d895f07a2 0xe661cb8a970eda 0x27063eb878515e9) (w 0x1aba4e1c5310ac2 0x270c46b49ed86c6 0x27b44c487350616 0x18ac41d80af0732)) (q (w 0x12141f6862f0c46 0x192c328876d08ae 0x257c7fb8a970afe 0x132c26d895109aa) (w 0x7fa057c3971392 0x33d414782070b06 0x1f5c3e58747139a 0x25ac0d185310ac2))) (q (q (w 0x115c2658951129a 0x20ec03d84d512be 0x2bc0dc88d7090a 0xc2e1e889df09b6) (w 0x3b7457c862718ad 0x3fdc325830b1312 0x136c23e83971392 0x21fc28889b88617)) (q (w 0x2c221ccc95f01e6 0x16e41cc88ab0a0a 0x11cc19d830b0aee 0x137422b848508fa) (w 0xe5c26d84d512be 0x224a185c0af0372 0x197433c439989f6 0xfb63e689af1126)))) (q (q (q (w 0x135424f83990a4d 0x1ecc49543998cee 0x3b0c306805505ba 0x157c29889891d56) (w 0x272426589511fee 0x257c15b81c1072e 0xfb223ec4d509b6 0x3aac02a892b092e)) (q (w 0x16e41cc82b708fa 0x7041858c1d0aee 0x3fdc1cb89c9015e 0x144443f439989b6) (w 0x13544af839907db 0x356c31a439989b6 0x21fa23eca150602 0x27bc57c85290506))) (q (q (w 0x13544af89df1fee 0xf4432584cb12a2 0x3a4710428389b6 0x356c11e80e996de) (w 0x7cc074449f84e6 0x1b2c35385f7145a 0xb64141849f0c76 0x15418c892b08fa)) (q (w 0x135426d895f09ba 0x70433b83971392 0x194432582b7129a 0x6e418583990aea) (w 0x3fdc7558ff7015e 0x277a074c3971392 0xfb44af4283942e 0x28a2185c4db09aa)))))) (q (q (q (q (q (w 0xd544d787d71c82 0x26ac38a860b0be2 0x36643f24319829a 0xe947b2859103fa) (w 0x73418c806707de 0x15cc652896b0bb2 0x1a8c4ba89290ade 0x21644c4811f1abe)) (q (w 0x3ed445886e083fb 0x268c70c8bcd0046 0x206440687850c16 0x7f42bb85b90cfe) (w 0x21fc05285290a5e 0x24a442c89890616 0xa0c4ef811f12ea 0x242405781b911ae))) (q (q (w 0x25441cb89c901d2 0x136c26a895f0996 0x3be2052c3d11fee 0x2a320fec1c5039a) (w 0x20ec5ac860b0fae 0x6e446b80a5090a 0x3a4484811f015e 0x136c4af84cb12a2)) (q (w 0xfb41e889df09aa 0x29626a84db12be 0x2be45582df0d25 0xcdc7c88c8116f9) (w 0x157c3eb87851fae 0x21fc4f589890a62 0x2bc2828bbd08e6 0x1de4325865111ae)))) (q (q (q (w 0x261c2e28e690aee 0xf444ef8397014a 0x254426a895f12ea 0xbda052c4cb09b6) (w 0x14c42af87d716e6 0x11cc43f89eb1312 0xe5c7348bbd0346 0x13544af83d113be)) (q (w 0x29426584db12a2 0x14a44e740af8a0a 0x27fc1ba855f069e 0x206440b89890f0a) (w 0x3a62dc867f0dd2 0x2a5c2bf864b0b92 0x13544af83971fee 0x261c28284cb12a2))) (q (q (w 0x21fa141c4db015e 0x305c40c8b7305ee 0x1f34297852b0ac6 0x68c53284390efa) (w 0x141405789870506 0x257c49483d113be 0x132c26d895109aa 0x307419d40af814a)) (q (w 0x2bc1cb88ab1a66 0x15842328b688507 0x1a403989ff163a 0x3cc1688f150eca) (w 0x1214239883b0506 0x381c4ba892908ae 0x13544af83d113be 0x29426584db12a2))))) (q (q (q (q (w 0xfbc4d18bd280d3 0x3cc033875f1156 0x47c6278b9915c2 0x132c4a883971212) (w 0x29426d89df015e 0x1bb2034c06907a2 0xb244de86410ca2 0x2941cb8a3b135e)) (q (w 0x2dcc40c86f880e7 0x21fc2888a9f05ee 0x1a417580730efa 0xf444ef80a512ea) (w 0x1a626a84db12be 0x3b0c1ba834f1fe5 0xfc3be8909113a 0x34cc51d8d210d26))) (q (q (w 0x3fd44b589890c96 0x17144078d910aee 0x13741cb8069130e 0x13544af83d113be) (w 0x29426584db12a2 0x2cd201fc1a3015e 0xfc40a483f5004a 0x143419f87b5131e)) (q (w 0x3a41b4836f0a0e 0xf444ef8ff700d2 0x13544af89751252 0x25ac05284cb12a2) (w 0x136c73489871fa2 0x15fc2e485b90c96 0xfc54b8d3301e6 0x222201fc0af072e)))) (q (q (q (w 0x1c6c3c18be70d42 0x21fc03380fd029e 0xfc4c084dd10ba 0x1ce0fc890880d3) (w 0x22240478737052a 0x217401f898111ae 0x3c92047c06709ba 0x27fc60680c902ce)) (q (w 0x1e043c18bcf0e02 0x1a8423682910efe 0x2be7c58c38814b 0x3ec3a2811d13fe) (w 0x168c25f820709a2 0xc8c0d1894d12d6 0x25d449488a70a02 0x35c14881f710ba))) (q (q (w 0x53c6bc80ae81d3 0x1e0c5e789ff16ce 0x24ac06b8be70efe 0x29441d80950116) (w 0x19c4ba8929011e 0x260426e885d10fe 0x2622034c069007e 0x132c4a8408b9c12)) (q (w 0x257a034c069011f 0x1a6034809589aa 0x235a052c0f51871 0x359c0dc87bd1ae2) (w 0x2be24684a31166 0x7e63c187d70105 0x21fc38d860b0a56 0x22ac0798149133e))))))) (q (q (q (q (q (q (w 0x24a408f8ef3015e 0x254401f898112ea 0x217426a895f0996 0xadc78d40af89ba) (w 0xefc4b580af1212 0xe947fb80130016 0x34cc24b88a8815f 0x3fdc057876b0ec2)) (q (w 0x3082057c03f072e 0x16e474285ff03d6 0x15dc22b8abf04a2 0xe5c7fb83ef12fe) (w 0x2f9c3c087fb00d2 0x24ac46b803f1302 0x22cc3fe82e30372 0x194424b84950946))) (q (q (w 0x2fea0f5c0af0caa 0x183c48442839f16 0x17fc5d58115023e 0x35c440042e381e6) (w 0xb8c81885b90c3e 0xa442d18adf130e 0xb8e43f895f1302 0x1de43e2841d1581)) (q (w 0x165a185c03f072e 0x242467589890976 0x3f444a6897f05ae 0xa44171896b0ae6) (w 0xfbc22b830b11ae 0x1dbc45581091256 0x26041cb8ff703d6 0x1a426e885d007e)))) (q (q (q (w 0x132c4a884d512be 0x3b0c4fc40af815e 0x1ff42da85311312 0x118c79841eb856e) (w 0x26a44ff82b50ac6 0x16d43bd87830a56 0x1d40e6829117ce 0x168c7b281cd19a2)) (q (w 0x6fa15ac11f0522 0x15cc6c4857704d2 0xad4675896b1312 0x25d41cb81eb1212) (w 0x260414880af0a0a 0x217426a895f007e 0x2b020dfc08f09ba 0x235c3bc87c5084e))) (q (q (w 0xfc1cb80af037e 0x12a417340af80d2 0x7ae2138dbd037f 0x7ac0dfc68b037d) (w 0x6e43bc8a970ca6 0x261a0f5c03f072e 0xfc4c081bf13ce 0x16e40f588d70a0a)) (q (w 0x9b439c81da837f 0x223475d81ff0c36 0x1c0c3fd80c70b46 0x5dc229860b0e8e) (w 0x1f5c3e8807b0526 0x115c23a85631076 0x24a402283bb07de 0x20ec03d80e8818f))))) (q (q (q (q (w 0x21740f588d708ea 0x260426a895f09ba 0x1d4523407b807e 0xa040748b8d00da) (w 0x168c48c883b019e 0xee4227873b12d6 0x35c03d83ef074a 0x21fc12e80c71152)) (q (w 0x175c2658bbd12a2 0x7040de82d90aea 0xe5c7fb81bf0346 0x2174494803f1302) (w 0x2bc034897509ba 0x235c26a895f0a0a 0x1b621385b903d6 0x1ee32982d3152d))) (q (q (w 0x3d944848af90d9d 0x168c1d2844b089a 0x1d0441d40c79302 0xfbc22b84750ac6) (w 0x14145de868f018e 0x31e4c0895f0b46 0x106c3688cf30115 0x27343e3883b08ea)) (q (w 0x158c3eb87cb0e8e 0x25ac2d1850508ae 0x22e4c3898112be 0xd8c3bd8be11311) (w 0xf3c02a837b069e 0x21bc1d2896b1302 0xe947b289090522 0x2544063808b07de)))) (q (q (q (w 0xb644b584cb0b46 0x192c2b981a3037a 0x1ec03685770afe 0xfc4c083971fee) (w 0x2bc03484dd10ba 0x1560f588d709aa 0x1b66c780f51d19 0x1ee38d860b03f1)) (q (w 0x47c4db8ef3078a 0x21744ba89291212 0x31e3c18be68117 0xa0a074c9810e36) (w 0x4646c780c713fe 0x235c07481491d1a 0x3f444b5808b1da2 0x24a407982dd10fe))) (q (q (w 0x137442e80af12ea 0xfc4c084cb12a2 0x2cd46c78bfa8117 0x2be7c58b670232) (w 0x3e2c05780a50291 0x1f5a052cb671af2 0x2be01f89811ae2 0x24a405780e90149)) (q (w 0x25444ba84dd10ba 0x235c01f89810996 0x6e454b40a590fe 0xe5c0458d33014a) (w 0x19b202ac09500aa 0x2174494887f01a2 0xfb44c3898112ea 0x254402a8987007e)))))) (q (q (q (q (q (w 0x22e26e80950996 0x12da052c3ed130d 0xec44d18a4f0ed2 0x12da057c52f0bba) (w 0x3fbc1d280c793a6 0x268c3eb856108ae 0x1c54389860b1476 0x217402a809500d2)) (q (w 0xcac1ba40d189ba 0x3f7c277872502ba 0x27fc3be816902e2 0xb443b28a3b0e22) (w 0x3440a780250042 0x3fc00189751252 0x15404a885d10fe 0xe26e803f1302))) (q (q (w 0x157c068c9e302d9 0x1ee03d89b681d3 0x28ec0b4802905a1 0x8452c417793c2) (w 0x5dc38a814f004a 0xdac6f8818902b2 0x1ec4848ec314ea 0x3fc00f89751252)) (q (w 0x154407803f1302 0x14bc29484dd10ba 0x14c44c486690a56 0x21fc04580950006) (w 0x14c42794003811e 0x3652010c9cd1346 0x3e2c3d282d117ce 0x25d4494835d10fe)))) (q (q (q (w 0xfc4c08ef30006 0x1e0c38a8a3b12d6 0x165430587d70e36 0x2540a487131346) (w 0x22c02a880f022a 0x132c4a884dd10ba 0x137442e80550fda 0x1a8408e8ce880f7)) (q (w 0x3f40a4814f17ce 0x15449483d110fe 0x254426e885d0006 0x1dec01f89810996) (w 0x3e0c7ef408f8e26 0x3e2c6ab81aa837f 0xa3451d87d705a2 0x2eac38a860b0522))) (q (q (w 0x76e43f80fd0292 0x3bcc04789a30b2a 0x2544045880f12d6 0x15404a80030996) (w 0x24a426e885d12ea 0x3e2a0f5c03f1302 0x212068c50f01a2 0xfd40578cdf0b46)) (q (w 0x2da4074850915a6 0x21fc0c780c301a2 0x155c4ba892901e6 0x2a5a068c15910ba) (w 0x35d418183250416 0xe5c4558d330caa 0x3fba0fcc36b09ba 0x7e45de8447089a))))) (q (q (q (q (w 0x37c4786818901a2 0xf443348a7506d6 0x254034803f1302 0x22c02a880f12d6) (w 0x2c7459a808f00f6 0x1b4c37a811f1212 0x47449480030232 0x2174265895103d6)) (q (w 0x2b143c1407b89ba 0x3462ed88a518fa 0x1b8403d89890a62 0x7ac08e8119166a) (w 0x25d4494808f139a 0xfc4c080950006 0x132c4a8880f12d6 0x137442e808b00aa))) (q (q (w 0x7e46d9898e80f7 0x3b74203852507ea 0x2dcc08a811f1212 0x1b9456985610fae) (w 0x25ac7fd800316ca 0x24a40458055101e 0x254426e885d12ea 0x25401f89810996)) (q (w 0x76a047c07b0a52 0x26044ba808f1de6 0x25ac4948003007e 0x132c4a8808b101e) (w 0x137442e8055012a 0x1f5c6b88084811f 0x2162b084f919be 0x3cc04284571fdd)))) (q (q (q (w 0x242476e852503f2 0x12dc08a811f074a 0x2624047848f0b2a 0x1a44ba83d101a2) (w 0x1b944e6803f1302 0x2d9436986f50dc2 0x268c7fd89290006 0x22c02a880f12d6)) (q (w 0x132c4a8807b0a52 0x1a626e885d012a 0x24a443f80fd037d 0x1c4c001805512ea) (w 0xfc4c080690f96 0x137442e84cb12a2 0xe04a807b0a52 0x32a2034c6c11b19))) (q (q (w 0x133446b407b822a 0x23e2338d04810b 0x2dcc34e88191691 0x135c46b40958cbe) (w 0x13dc63288c281a3 0x137c26d88451192 0x14143d885f511aa 0x234435b8c6b1536)) (q (w 0x21446588c5110e 0x235c06888cd016a 0xd3c05d8188837f 0x2c3408a8159105a) (w 0x14143d880e90ea6 0x14f451080fd109a 0x8ec46188d50d86 0x136c42288c91a42)))))))) (q (q (q (q (q (w 0x232c00288cf09be 0x1bcc46d88d7016a 0x3444668085037e 0x6fe3618a2081a3) (w 0x235a068c0d110cd 0x149421041db89b6 0x8ec7e741eb81a2 0x232c0ed88c911b6)) (q (w 0x235c00288cf010a 0x275c2e78420810b 0x34446b808503d6 0x11142288630810b) (w 0x3442e28a210f62 0x235c04288d50d86 0x21405a8fce810b 0x91c30c408591ae))) (q (q (w 0x139205ac28d0592 0x183c2ff823d037a 0x116c30b40d1861e 0x7ae1308e3483b7) (w 0x145a0fccc850af1 0x3141bd41ff8866 0x9b62918a3c818b 0x2542141c54308f1)) (q (w 0x3a3a149c9411a92 0x267a15ac809000a 0x172c31b42c9823e 0x176c663826685a7) (w 0x3c0454d42d7823e 0x148435d8dc10b9e 0x3cc01a898885bb 0x22dc16e42e3943e)))) (q (q (q (w 0xc2e1568b1285bb 0x279218cc2ad14e1 0x28c1208d910a0a 0x28a44c08e191056) (w 0x20c5b4875507ea 0xb2c3b289ff1f1a 0xd54156852f0a56 0xc641bd830b06a2)) (q (w 0x268c4d4892912ea 0x171435c86328147 0x16442d085d91302 0x26341768643148a) (w 0x268c52780a30526 0xc2c1d583d1095e 0x28e18c837b0502 0x12c451485090e75))) (q (q (w 0x1d7c3e5835d1f1a 0xd541a883190146 0x25d449483ab0616 0x20c29585608147) (w 0x119c3bd87cb0962 0xbb60c583388107 0x260414082951076 0x310412385c28617)) (q (w 0x1d543f487f10bda 0x3e3425885630a12 0x1e0c51d89ff058e 0x26a4185837b0efa) (w 0x40cc4c084670106 0xf4433b80a312d6 0x11407989751252 0x287c08681071256))))) (q (q (q (w 0xb744af869710fe 0x1ae46ce40a385c6 0x2dc54942479b22 0x20ec4c082470316) (w 0x4cc0428af50522 0xdec1a78281138e 0x3df2123c4af06ea 0xd9406680ab0aaa)) (q (w 0x115c043818b016e 0x14c468985611076 0x202c45b84af1312 0x22e47d642dd92be) (w 0x383a171c6690d72 0x29d409985d90826 0x1584294830b06d6 0x19a4171898108ce))) (q (w 0x1e0c3fd89ff05ba 0x41c49583d10f02 0x257c08680a31212 0x202c083892b048e) (w 0x136408680a31212 0x147 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9335115477817383755828),(1,2031817),(2,2040039),(3,1491011),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,6936804515419081547828),(16,15237582622516415488022),(17,153933305790469),(19,3992298951315386838975187211220002973461708816),(24,62871669742819887916654734),(25,136901614182452),(26,69822679785492),(30,7674732831760427630725),(31,1974473),(32,77077544414123640489345186),(36,10920981455022487576612),(37,17047003262),(40,7261830578286269596025549368918039),(41,77078356174462170498187452),(42,16644644916),(50,7305658333200229924999),(52,1148550411231813822),(54,1012754948353606347544638758937),(57,9150404763524096270344),(61,122060220710935),(62,10330505473189151449105),(65,8356632563193479990599671699922973),(66,1376296),(69,16913465545),(71,38387564232374426289119294),(74,765085332285332760029490241602),(77,1751958533391704108),(78,69822679785494),(81,9335169478127260459081),(82,138555108892765),(87,124825760307802113252712527),(89,6491044579651192404832099579863048),(90,911216960371609822567739047981),(94,4612122901679660310548),(95,77077913267938673126899874),(96,596749969941091719748711989381),(98,175927296401417),(99,846844077627690171988894261273),(102,62871669612198455084646532),(104,76473745406944149534588980),(108,1992356458997481521156),(111,279805884750272101416670986287),(112,16710983776),(113,3579091739247999762454),(115,1966243),(116,3579091739244107087892),(117,307041169708493862060008423452),(118,100067571884085),(119,14161494171),(129,9408979025201693687970),(130,77077359874610465344946338),(132,10000425012),(133,100615582687284),(135,10268876852),(136,10000310324),(137,684629066775560245),(147,25994340335139282386731012),(149,792320012706857735963286274114),(154,968374535467466804),(156,136353871487108),(157,1080982120351064196),(158,963870935705747542),(159,999917328870793351),(165,74958013056127567571165209),(169,1585335794821365789),(173,124809335308309),(186,1126020867820282043),(187,15384823264198680281093),(200,1445725305884565583),(201,1139537709519003701),(202,139103053660188),(203,9408839372927153684625),(204,631421964108098477983595118724),(207,9445872514449899380905),(208,138550814466100),(211,468399103009685509),(213,1315075283132653572),(214,1315079681179164676),(215,1747425245675167748),(216,95119098552372),(219,92919806599220),(220,11342749748),(222,11611185204),(223,1139547611097432232),(224,11074052148),(225,774711505958502453),(227,1144052860663316669),(228,2150190453584585897409895756611588),(229,2150098843603716459575852614696964),(232,16710811720),(234,3800358072196891090951),(235,10846928735012546469894),(236,10847144917140509089798),(237,111225344864161882050256969),(244,136903559741526),(245,7464813136390581461053062255345711),(247,819750800968704134),(248,77380661375799829842084023),(249,1035923583082487942),(250,1035927981531652230),(252,1062973770095018118),(253,89464311009554755215458329),(254,9150657026126594252839),(255,114859759342599132108431426),(256,38387564200829984826531878),(258,446499651663900788226638423720145010892808),(262,108203546837467422681391177),(270,1139548160853287132),(273,140204713058492),(274,18611342099260499994968271632409772081),(275,140754199961769),(276,38085074311363111413989420),(278,1148536114761842854),(280,1855545175393943625),(281,17114554531),(283,9335137992517187502225),(285,4685981958111478079561),(286,102266259734690),(292,126457260597399),(293,15385070972624821321740),(294,138555176222744),(296,131956026753228),(302,15905955972),(304,13577312602188096593959),(306,31133049903827740552192025),(307,4685981958111276752969),(308,139104328851662),(309,945896811412547764048678862926),(310,9445872508951267483836),(312,105016045478050),(317,7047444454062500708488),(321,9445746396615620690065),(322,31133049917338539434254358),(329,103372308125991632708026390),(331,3568500366627193245553119452602600813567819780),(339,1153061709118447799),(340,391847256133115929),(345,77078356174453923959717974),(346,119860593524838),(347,12282388532),(348,12550823988),(349,12013690932),(352,7895778467983055560729),(353,140754602909879),(354,83572884037685),(355,1387138925356941332),(356,3468379737511575101460),(358,14631420101),(361,77380587593335930254631088),(362,72845344589573133771571336),(363,314470925970277389025424105497),(364,103916265316404),(365,103916265185332),(367,103914923008052),(368,1022576859423557065249462099972),(370,828760198978109492),(371,846774597487591476),(372,846777896022474804),(374,72543814219039465127682183),(375,8377402720568368475406257415856166),(376,15237402456538739040278),(378,3547327),(379,1387137824704405529),(380,11807303344999421419545),(381,106691873013579375486484548),(383,1927609366165757972),(390,101717107744820),(391,136901614297140),(394,69827377856560),(395,101715093651496),(397,1585320401322975249),(398,4686036006801745813524),(399,833265997897203765),(400,1116994424628641845),(402,1116994423688986677),(406,4685936917166730846270),(407,963853888912793621),(408,963839046244343894),(409,138551150084251),(410,71947021164987797618265267568275300372),(413,14161658060),(414,860288146155643045),(415,5699666615676275420161756730138644),(417,139100906020916),(418,139100905906228),(419,103916332482613),(420,16912982069),(422,13577312605488242360361),(429,21103786607845173868458687461235007513),(430,1441321209106374676),(431,138003474841748),(433,1148522920622260386),(435,508946892818948116),(436,1878069771338424340),(440,252565762797351157964002607108),(446,80273342496835),(448,188022797295683),(449,68623971425745345577507974570825662468),(451,887298196832829572),(452,4685791280266009529418188837019673),(453,950348591616016516),(454,124804368744580),(457,178125984538628),(461,68725987065947),(464,479164098140114835557433659434000065962004),(468,13208377720165357969481),(473,3837386685925652897799),(474,42041865998558596951581722268116688918),(475,1860056473280561207),(478,4612122919274464075846),(480,132506655056079),(481,572025878663118877),(482,436899197472710678),(484,963883583378350214),(485,1035941177416278150),(486,1035945575462789254),(489,792374722761754633654071697433),(490,176478126571600),(491,59488125375526724659727937540952178758),(495,99143871166973854233985028),(497,99136086532888357612363801),(498,855785096552300596),(499,77078171666487937311948990),(500,1873566170973192221),(501,29319919473868718924267537),(502,136347831246941),(504,170158797820741757707687475583432677031944),(505,4549793044062015217859128601297031881289695236),(506,15053020595190753755202),(508,923326993851793540),(510,932334193106534532),(512,124830741496146770780561430),(513,986377388634980484),(514,1148557009911275583),(518,114860939934234693262360653),(523,108211478896886720404004943),(524,762591013431397966705764540422),(527,69827377741886),(530,1265581320588156950),(532,12349120564),(533,983009018693486863787871092757),(536,8377363106487111451337596804186152),(538,828762947891413044),(540,4612122919274463797284),(541,15237582624165011775561),(542,68628048224738605458245576400566673433),(543,1842030525603495980),(544,128452427041132916653998094),(548,7637744768020833730696),(554,896320791733747847),(567,2271892346101135253292025345753104),(568,2271892347914856037619194541916176),(588,9408771827179080302737),(590,1148554810352066750),(594,1139508573870653492),(600,1585320400987480137),(601,1540298698364862486),(609,138555176222792),(610,122608969900183),(616,31433842382078812268707848),(617,140754199846964),(624,58654294939653462651035739978771669001),(625,548888),(626,1121499673590530100),(628,828762946817654836),(630,1121496923536261172),(632,38387564173825980926386238),(634,124826092304153396034289690),(639,262472305979671133941301526556),(640,103365100068916),(652,307041169708493860410606764060),(653,136354543149262),(668,730469250679269274514310184966),(669,311992929939422362203222278210),(670,140754199961652),(671,136354543165644),(672,1134989028707237940),(682,1144037465621446861),(686,279805582297442758076450619465),(694,7748766872050630666602952947908646),(696,1139543212379816142),(713,828760199582089268),(716,9445881516149850865826),(727,89464532510094128935411720),(728,886468435344661454830715985993),(729,314474552969101674194794111049),(730,53332622934064),(731,84931097580054907558871062),(736,1639371844329504812),(742,77078356138415229255475362),(746,34154847844943360432480276),(747,1135039063399170220),(751,7708187255893969360900892949757981),(753,31435650401716857226207240),(756,945896811412502722554310058062),(757,13503584177088541343790),(758,906265805156997957200971751477),(760,154489773064237),(767,1139514621251829812),(768,140204511453359),(769,1080995317645164718),(770,633902378470018916152197267508),(771,1144045712428351662),(773,3547417),(775,828762948495392820),(776,1022420481855488052),(777,1022418281489924148),(778,38387564232378824537129022),(782,34156213156237184156172336),(784,77682892875749930246586558),(786,1121500773102043188),(788,636374026791797746632246788232),(804,69826370789398),(812,563003285842878534),(819,1711436585461579821),(826,1144052860663316666),(832,124830113842983000930181145),(838,633901772789628503021510115381),(842,77380587570808036647272500),(844,8032705750616561405194426137460765),(847,1279107512498626572),(848,21475762193),(849,3959873558),(850,1157563659545428159),(852,9408979020803176939572),(853,1139548160517578940),(854,77380587498732847335899188),(857,1148542163887808564),(863,26389956952072),(873,1751936540138848260),(874,3481897),(875,4612194978516494000157),(876,12618144956902162448454),(877,34155954870293305093595158),(878,89464347903039054343880729),(879,1139542110049198132),(880,1823994134176776196),(881,3318039),(882,1842008532686258180),(883,12617996332615961337863),(884,572025878663102551),(885,89464679944432381115809817),(887,3579091736498750930966),(888,11843318661460032880688),(891,6490633536406168386434417777876998),(893,136903559659592),(894,3318029),(895,1121500773101920308),(896,3481873),(897,3547409),(898,120960708673669),(899,508960090515644457),(900,108211847831768195333365839),(902,3252503),(903,37480722203628425615786028),(904,3514653),(907,137454121574547),(909,3514649),(910,62870046267194771252543621),(911,238718269719232532),(913,3318043),(915,2629917),(916,3394439627832545198100),(917,828760198978150452),(918,3547421),(920,3252517),(927,828762947757178932),(929,163279154610184),(931,3547433),(932,14352044320389790793794),(933,14499618272979467206722),(934,169336803598372),(935,12876304794493026664514),(936,1819512527466643500),(938,14942340130748496445506),(939,277330607474187983474303238160),(940,14967038149),(941,31435023117833409453522952),(942,138554573168781),(945,11364185256784979992626),(947,140203706269883),(949,896305396288897076),(953,3547447),(954,103366375317556),(955,12685008949),(962,3547457),(963,3252549),(965,1040453574143393927),(966,3318085),(968,29319919473868719998050326),(969,80273342496875),(972,3023177),(973,3481929),(974,124825649627337670324174870),(976,1139534965237014675),(977,2576128492271973256361501207535641),(978,14610298737421724516418),(979,900800198816596040),(980,1134987379439861884),(981,1143994578694602878),(982,131951194325124),(983,963850593599782998),(987,1544804499565822014),(988,6957322111300870817965749740298334),(989,3514711),(991,819735405523927094),(993,38387896273771601955577897),(996,1035908187637710950),(1001,9408979025201693212724),(1002,684627416702812184),(1004,1008886589873487968),(1005,7748727289405614060789395989651518),(1007,973058653721318497156032217154),(1008,139103388934196),(1011,33853944816841031409844268),(1014,136342998818837),(1015,9335115471767989493929),(1017,631424382291837657262094672062),(1019,14056927951404959334448),(1021,3481969),(1022,101167016222772),(1023,139104395960484),(1025,9408956470915042017332),(1026,762603103169222970812420751366),(1027,1030000268750879038627995918358),(1028,136354073264332),(1029,1116993323170717828),(1031,9335092916379678318617),(1032,105016045436981),(1037,26389956968456),(1038,38388006895679900456771609),(1047,9334737104521325355032),(1049,129757539770420),(1052,77380587593326032367927348),(1056,15053034108739421585474),(1057,1335320),(1059,1035927981531652233),(1061,10331005444217588883464),(1062,3468379728163712974868),(1068,4686035998007800291353),(1073,1144050655062122548),(1074,34088551882774),(1076,1148557009911996468),(1079,138553499295951),(1085,124826276812127629019258942),(1090,68727060791341),(1093,314474552969070140199497277476),(1094,14942159953224739758086),(1096,684630166488514613),(1098,29319661214948087363190792),(1099,77075810226508334890238102),(1100,9408979015306290380975),(1101,118207298977924),(1104,1148550411231920273),(1106,1819630179841876074),(1108,8855455057966611349556),(1110,132506319167540),(1111,126457260597391),(1113,950360687451996212),(1114,12618036865012607426579),(1117,32038858757263131979063300),(1118,111225861386504545709457449),(1120,1711436586065436741),(1123,119998505593084561550655492),(1129,103366442385460),(1132,132506654711860),(1134,314470925970277394524391735344),(1135,3456759802610970293228846808983953707041480708),(1136,1585388572453380169),(1137,882806693041438772),(1138,391851654649405462),(1139,563003286044172317),(1140,1072094461585353678090488348738),(1141,4685909891718998056982),(1142,115758705980227952252215369),(1143,4685909891718528278553),(1144,2211045117290069552543043582042156),(1145,508960090381426750),(1146,1148554259388358860),(1147,108202919607636519910301769),(1148,423386195674996755),(1154,38387232159432809294143496),(1160,4685909891718528278550),(1162,1148557009912447159),(1166,792320012448531250890679009321),(1167,1253462),(1168,1139543212849635536),(1169,31435650392705809278074888),(1171,968389374981496855),(1173,136349240836228),(1175,1153061709319749822),(1177,3579082725447514112020),(1182,628928550730809070446285496345),(1190,15503646772),(1197,34155733486834873408847880),(1200,99136086640974748803276808),(1203,38388006967746292936679472),(1209,1148555906038005812),(1211,140204712927415),(1213,15385147560757058314260),(1222,12618036868861838114889),(1224,194072191664211),(1225,72845455238512379174199438),(1226,2892057),(1227,29319919527911915526496276),(1228,9335137991967364464844),(1229,1720444885033271358),(1230,6652887863591398307536650763288580),(1231,3468379737509561810964),(1232,3468379737509561810952),(1233,3383639),(1234,2810185),(1235,255044061059611549399232200712),(1236,3383607),(1237,2287643984011888607240),(1238,2287643992258225815572),(1239,3416445),(1240,3121505),(1241,15167946885),(1242,130857387319462),(1243,1261055728110739476),(1245,1153060609606951132),(1247,3210102802479491235860),(1248,23689764881),(1250,103367843486942513972305945),(1252,132504305901620),(1253,1148557009039925468),(1254,3383679),(1256,1387137825643929625),(1257,1387154318519672857),(1258,34088417640484),(1259,1148557009912430812),(1260,38387564200843729929707537),(1261,37783433282871452972195881),(1262,1253448),(1263,589848),(1264,3416349),(1265,2892061),(1267,563012083076792361),(1268,34155991655681863155089425),(1272,210562987049040),(1273,12654934865557425012774),(1274,1148519072331514006),(1276,1148519072331612310),(1277,139104396001476),(1278,3579091736498885230614),(1279,3514721),(1281,176478126587984),(1282,2629941),(1284,1396149973305188390),(1285,1153061709319864508),(1286,7674566190327542120583),(1287,1139547607271456840),(1288,140204712927420),(1289,1992356458997280194564),(1294,2292184663154700393794777030926374),(1298,226505905651792),(1299,69827377725495),(1300,262470492037476332793191841836),(1304,8892267488468502978696),(1305,21476401200),(1307,436900846270660656),(1309,3416373),(1311,31435023117833409453539336),(1312,4685909894469454905366),(1314,124825428261900238379884582),(1316,140204713124024),(1319,3383655),(1320,1720444883154198590),(1321,999917328870719671),(1322,950360688727212182),(1323,9335052421375286984858),(1327,4686036006804967112752),(1329,10478313637148706897932),(1330,1878069770264682532),(1331,14093884496543895789647),(1332,563017030140936221),(1334,169882936098908),(1335,1711437685778554909),(1337,15167946861),(1338,1148555359906676919),(1339,2621617),(1340,15168315597),(1342,1121498015665127448),(1343,3449161),(1344,9445881507351677558934),(1347,69827377725502),(1348,31434026881047496273068040),(1349,2629929),(1351,29140413972516),(1354,628941247698974383220416757902),(1357,9445881522747390787746),(1358,4612235508163019161636),(1361,16710893596),(1362,2271904730338006202848682145497134),(1363,1315075283132653581),(1364,262463237744567271133242507268),(1365,3449175),(1366,99135717629532080812924953),(1367,210015244632123),(1368,129757137633428),(1369,31435650392705809278091272),(1370,31435650401713008532832264),(1374,14647012062339038109700),(1381,563017030140919888),(1382,563017030140821533),(1384,3449129),(1386,4868370109736605151514842136494226),(1387,115461875015701),(1388,99139185689483229163495449),(1391,563003285104361501),(1393,1261037034399662085),(1395,229256563998828),(1396,139103389196452),(1398,14093884498192760496175),(1399,14611532850166615474222),(1401,144295842390971137499199812168315419279364),(1402,21475172369),(1403,1585335794821341257),(1405,6004063715513162776193889242218504),(1407,3579091739247999860806),(1408,1148557009912471759),(1409,16912982191),(1410,208915733127260),(1411,968389382498730167),(1412,563009333559525456),(1413,855785096552194183),(1414,53332622934078),(1415,563017030140674077),(1416,8377090783555639134359324038250583),(1417,34088417640468),(1418,1585329197751697481),(1420,1085469776657268881),(1421,139654687866976),(1422,1787965337157812228),(1423,69825297047590),(1424,34088551759894),(1425,15503769766),(1426,628933990896997336276363714585),(1428,1148555905367113890),(1429,68727664902206),(1432,138555176222816),(1434,15089828501747556081668),(1435,693272718940605442248134565896),(1437,136901412061238),(1438,554660008236449400930075508872),(1439,900759511449673749),(1440,34088551882790),(1441,1878069770264682516),(1443,228700096462856),(1444,1711436586065731629),(1445,3514697),(1446,34155733401252737667211269),(1447,257515709381291302889053274120),(1448,34155733401264832295256072),(1449,14020088513050474045489),(1450,1387137825576951828),(1453,1017933926738911410),(1454,945824577910313307724025806892),(1455,1589839394112970772),(1457,277331515939624790701357154348),(1459,1261030437598470149),(1460,119687567288493311217205314),(1461,4612122911575264960532),(1464,99136086609449551411879961),(1465,3547445),(1467,9298240004068944093348),(1468,1117010917370028164),(1469,99136086640987943144570948),(1470,1783483730447679532),(1471,136349710721158),(1472,767599902602380218662916603942),(1473,436896997912944662),(1474,8781690634858846077128),(1475,9371594577066536345673),(1476,1819630179841818665),(1481,1157562001888608368),(1482,508946892818948118),(1483,1265581320789745743),(1485,7748194942240954539450896461873196),(1486,38387564200843729929641992),(1488,120960373129349),(1491,1860056471401062438),(1493,26389956968468),(1495,1139548159443697837),(1497,34155733401264832295149588),(1499,3579082725447514095624),(1501,139103388934308),(1502,139104865722574),(1504,15680241429891399680048),(1505,169328750534676),(1509,140203706245310),(1510,1261038134985170951),(1511,3449113),(1512,2629913),(1514,279249566853939220),(1516,1153061709319880894),(1519,819684822552354837),(1520,124826276857169123924820030),(1522,562177046109385386655877040620124123095110),(1523,21475762217),(1525,8855401035659521876039),(1526,8486511133005321936967),(1527,1002816059322052934992117514246),(1528,127008760733831),(1534,62870636617056572025143429),(1535,108202919607636519171989542),(1539,8377269068686498840691419730460694),(1541,63477898356985088577031112086896042078),(1543,828762948696850495),(1544,8191183131675536392342),(1546,1080961229026295973),(1547,940931148534558578333876600898),(1549,8377207150223629689048501349703702),(1551,9150657041529354633318),(1553,132506654990534),(1554,136901412257846),(1555,1720444885033402430),(1556,77380661380303427791585442),(1557,93701196901639459355156502),(1558,29059702832),(1559,138004548583588),(1561,9445881505701738938530),(1562,732948758678933967724783665156),(1563,986406527840714899),(1565,1396149973036507155),(1566,1585336894333083677),(1567,8191250689517230866567),(1568,508967238280806448),(1570,3800421132487614603289),(1571,13221855373),(1572,108202698242201285109932073),(1574,136354408882380),(1575,247727118241415188),(1576,247727118509875222),(1577,1261048030589820950),(1578,25503432811),(1579,77380661380303427321823394),(1581,1720444884831576111),(1582,391843407707971604),(1583,4462662458455910608499610438803464),(1585,1148557009375387855),(1587,1148557009375445182),(1589,1148557009912447198),(1590,8032705751221024315005589015511069),(1591,168797668150216573936684183442075429158916),(1593,210015244607582),(1595,139104396042404),(1596,120960709066900),(1597,99135754491495030974652441),(1599,37783101264017566357430308),(1600,21475876923),(1601,19949194611138482535448580),(1602,108312969494662),(1603,10920940888539839766533),(1604,1711436584051941421),(1605,631425591586668718407550746814),(1607,31433842382078812268691464),(1608,14094897809208564785231),(1609,968378385771675814),(1610,1148557009375166637),(1612,132506319429828),(1613,1819512527466668073),(1616,981902380337037398),(1617,31434764813864688064708633),(1618,1148548762098712766),(1620,122060220711062),(1621,8782753830911025701930268279209992),(1622,2302014),(1624,34086538346504),(1626,1445725307562344510),(1628,175938505408553),(1629,2576128491667288936085707345477676),(1630,1153060609002537147),(1631,4169459609948582821929),(1633,8296352310013454361379438493581316),(1637,122408425186410819356295234),(1638,119688342092277903713206338),(1639,208915598770235),(1640,31433842382079911780335624),(1641,1148557009912316094),(1642,2292169806060729590862042806558728),(1643,77078245336349749439611014),(1644,8855446076609772716231),(1645,1585335794821480477),(1647,3579091732646768836616),(1649,34088551858198),(1650,1153061709319733421),(1654,3800308532600855928854),(1658,1720444885033402462),(1659,140204713058509),(1661,6493974569610130817159),(1663,1396172513025081391),(1664,950360688727080999),(1666,4685968444013859700798),(1667,7674638256168252850309),(1668,94569006997636),(1669,1085494518420717773),(1671,12987016787982040137801),(1672,1747458235386396716),(1673,1585320401457192977),(1674,1035941177416278183),(1676,9335178533710866424028),(1677,15680799877894595477584),(1679,279808000370424893023302664236),(1680,4685936918815998140441),(1681,3579091739247999860758),(1686,20771337599841348607198328976205774877),(1687,34156213156237184021954608),(1688,4612122919274464075798),(1689,124809335308436),(1691,15839584420),(1692,140204444623032),(1693,15839584452),(1695,436899746289098769),(1699,139104932995256),(1702,855785096552300583),(1706,272378244514564324466885181462),(1711,563003285842878486),(1712,1153054011731345581),(1713,563012082338472009),(1716,137454457340082),(1717,169328482099220),(1719,10330568524685056909337),(1721,12655038445049581330454),(1722,1148518522240155798),(1723,14647043593583743614985),(1724,1261055727171215367),(1725,1540300898059345987),(1726,1153061708514443439),(1727,136904230830152),(1728,15237906891035434999890),(1730,423386198627786759),(1731,16912687228),(1733,72844237712862870622011528),(1736,140204713058524),(1737,1153061708514320574),(1739,238047824592916),(1741,1148557008100057199),(1743,9408924972110023606472),(1744,139104396001444),(1745,119859250946183),(1747,391843407708004377),(1749,1080990367828746281),(1750,1261048029516054545),(1751,38387195238940657974698025),(1752,14093884498192760496183),(1756,1153060606855192724),(1757,11437553330685045284889),(1758,1135039063399170237),(1759,2695489),(1766,15167946901),(1768,1144046262788145329),(1770,704536),(1771,136905304703000),(1774,71939609054679745840750600),(1777,981897982155882520),(1779,1153061708514320559),(1781,77380587633858430155210914),(1782,115465033918153988346667033),(1783,1139547611097129129),(1784,131957436235919),(1785,4169401057655868694553),(1788,34086538362900),(1789,34155991763780352061521928),(1790,15503491181),(1794,762591013431397966705764483078),(1795,391842307055493139),(1797,262460819745340580137078677510),(1798,508929299559137288),(1803,262470492037476332790507159556),(1804,1819630178432114729),(1806,9187302802008508219542),(1810,2150116177182228783602249391816713),(1813,130857387704455),(1814,1819524075560099884),(1815,7261558255355645797758816974585919),(1816,309519165997544756919495245870),(1819,99136086636478846428848196),(1820,124826276857169123925016614),(1821,15237433991081509568537),(1822,1022569908321486752808014635049),(1823,1711436584052203597),(1825,738671712145571973),(1826,1540282755446136851),(1827,14647106643980540108804),(1829,1148550411634614455),(1830,9445881516149313994914),(1831,1540300897656692758),(1832,1002816059838593314594610159639),(1835,25502392427),(1837,38085332759437676372213809),(1839,1000345016090395721732169203716),(1840,1387137825308483604),(1843,140203907670214),(1846,1139532215585579172),(1847,1711436584052170821),(1851,2515281262251871046538346673750044),(1852,1013423728363749521),(1853,140203907670182),(1854,108202919607636518030991401),(1855,5760867886269345381003490242985988),(1856,1153060609002799310),(1857,119997989129282645867962438),(1858,13577312604388730732585),(1860,1819512527802261548),(1861,3468379728163981434902),(1867,111225344864159681416372293),(1869,140200551743650),(1870,1153061709319471277),(1872,12617964804669790674951),(1873,1080990361453142057),(1874,68626588210671336022206808027711397910),(1875,9335178533711067709628),(1877,105015642783906),(1882,1010196854899879905402200621122),(1883,1720550988039798831),(1884,1008906931979452512),(1886,1117002668414541833),(1887,12101532537847171063878),(1888,1819630178902294583),(1889,136351724003460),(1893,428359293447726618612752400430),(1894,8032705751221024314995693410861085),(1896,101717107875892),(1897,136349710737540),(1898,1085494518957334694),(1899,1117016417277452433),(1900,31435871731111196889497625),(1902,140204377366732),(1903,1157564207623282852),(1909,127008760971375),(1910,21475876919),(1912,1842034377115516977),(1917,4169292957517695074321),(1918,9408979020803647176866),(1920,1148554259522642124),(1924,9408965508355027689662),(1926,631424986754742959875395158166),(1928,1819478441398149124),(1930,238710573137821704),(1932,1144046262788145343),(1934,72846303851796762539081878),(1936,1135007721545826428),(1937,175930383720496),(1938,1585329197751697425),(1939,9445818464105330507949),(1940,508946891745165329),(1941,9187564017384837595190),(1944,262474421489161483201370275844),(1946,12138466567739165966416),(1947,837764099563724943),(1948,837766848812695697),(1949,238710573406298120),(1950,15839502500),(1951,1139543211977179300),(1953,1387137823630499845),(1955,1148540514217672758),(1956,29319919527919614859599897),(1958,963883583378350223),(1959,1950074583315062789),(1960,1153061709319626942),(1961,128452537793668148296753200),(1963,77380144848951916751347888),(1966,5172633491494854327308035040927906),(1968,127005875380399),(1970,31435871731111196889522201),(1971,1117019159009239113),(1973,1148544363783618662),(1975,973052910991602402545413726274),(1976,8707854109071897665669),(1977,136905304703072),(1978,8892267504412428337297),(1979,9445881522749135487159),(1981,792313664997628419433094897705),(1982,67102135271651103980306574),(1983,77380661434356521609183406),(1986,1148540514217820232),(1988,8191286718314249896081),(1989,1585329197751574557),(1990,1585320400316342301),(1992,175930383654953),(1994,328789163828781076),(1996,1387137825644060713),(1997,569519521387309359252769267859),(1998,9150274191577006022788),(2000,129757540466894),(2003,62871780490838325389951121),(2004,1261048029516038161),(2013,9445872498499262005276),(2014,1022421581367271574),(2016,1144014920800567422),(2018,58492522500080392986340521343871107101),(2020,6752310066280509227158),(2025,62568921720526574835605640),(2026,1261037035473543173),(2027,21475205161),(2028,120956212256851),(2030,1382790498151249048521751127997607798269591556),(2031,1010265461698437987236542169117),(2032,1010191112170163810792387452994),(2033,792315781208162599688567537719),(2034,1153054011597389873),(2035,99143871166977702927867974),(2036,446468079780826202061856857903898064109634),(2038,15089733919008555704326),(2043,1646755),(2046,53174799185892145231804649095668350982),(2048,124825649627337670323806215),(2049,1022571721747150195295640870967),(2050,381133864703174555897174829952797652434950),(2053,122406432757867286043369478),(2055,1159778962943774404862602389654696778042507289),(2059,876630),(2060,71946615422695656987404639681611186180),(2061,111225344864155832655675433),(2062,16778936483),(2065,77380144848943670346965168),(2067,140754602909886),(2068,1148544913740849359),(2072,76473708756679523212951740),(2073,140203907670151),(2074,37783470270965980770877486),(2075,12618144960200965808201),(2077,123315119564631490473680962),(2078,31133049917337438513209366),(2081,77078356174462170967818414),(2084,1933475),(2085,17614238560735380225243086713983975468),(2088,1035942826683719814),(2089,314468810091802611547632033836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2544077 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x311c01e8d8b0911 0x59425683ff07f6 0xf611a822b01de 0xec25681511165) (w 0x262413d8911188e 0x242408a8197030a 0x3b4c048818b025e 0x231a077c0b90456)) (q (w 0x290428787a51ae6 0x4ce1e28b8306ae 0x1b6c139826f183d 0x2a44c08d330196) (w 0x262476e8cf7073e 0x3bc29484c50266 0x25d449483d1007a 0x242409481150146))) (q (q (w 0x3b4c048801f025e 0x21fc0c584d912be 0x11ec7ba403d8172 0xf45de8525076a) (w 0x13640978909022a 0x262201ec87f0316 0x25ac1e68daf017e 0x214117803b18ee)) (q (w 0x11ec4c980c10e3a 0xf445de83b50176 0x13644af84af116e 0xcec25640bf8316) (w 0x30605380a9188e 0x3be1d185c51561 0xd3c2a987f30801 0x244443289890106)))) (q (q (q (w 0x12b40a8848d1166 0x29c623803b0182 0x3b4c08a89751252 0x21fc4af812f1212) (w 0x24444c4403b9302 0x305479c81b70ece 0x257c72180c1916e 0x1c740658445088e)) (q (w 0x4a6048818b0176 0x1c740bc817d14ad 0x12b41cf80110912 0x166c30141338316) (w 0x30660a80c10412 0x3a843fd901b03b1 0x268c3c0828d05e6 0x3f8c74485811352))) (q (q (w 0x21942ec86030106 0x9541a38767055a 0x36e435586cf0bfe 0x22dc06080d5083a) (w 0x1ce41cf80431302 0x25d449484070eaa 0x257c5c1887f078a 0x20c29489fc8107)) (q (w 0x193424686510676 0xec09483c90266 0x2fc077898108ce 0x13644af887f007a) (w 0x28c1e8818b0122 0x12bc0968ed3022a 0x1a4201dc12f1212 0xf63348f7f0eee))))) (q (q (q (q (w 0x20e7ea86e11711 0x21404980891255 0x28e14082910196 0x254205fcbe710b5) (w 0x3a0a01dc1310076 0x15b2060c7a508e2 0x3be2ed8a4f139a 0x1b4a094c7750109)) (q (w 0x1a3a096c1170236 0x171436185790c96 0x2524100894e8263 0x3c52099c357000a) (w 0xcba0a8c0ff00ea 0x2040e8417d923e 0x5f448f88511e2a 0x171479e81be82fb))) (q (q (w 0x7dc0be81a3030b 0x6160fb818482fb 0x6fe040874303f5 0x1e045e686f710e5) (w 0x6fc3a286d50e36 0x68c01f893503f6 0x5f429e88fd030a 0x144a489131296)) (q (w 0x5f648f88510d86 0x3e3403b8abd1d99 0x1c6c4ff814f0292 0x6fe0dc8084830b) (w 0x67c74041d982fa 0x214361819f9376 0x3bb44aa41fb82fa 0xb4451d877d1602)))) (q (q (q (w 0x149428e832f1942 0x23f40d181d903f6 0x247c0be80851bde 0x214361819f0ffe) (w 0x23a4400417d82fa 0x67e148834d0c3a 0x34bc0ecc4670df5 0x176c04282910b46)) (q (w 0x144a4817d129e 0x168c0ec861c83f7 0x252404285db0522 0xf8c37d41d9800a) (w 0x67c3fc841114fe 0x7ec0ec8559069a 0x2142d189131296 0x253c2ed891f10a2))) (q (q (w 0x67e002894902fa 0x34bc2dc850513ad 0x119c48a85d91882 0x144a485a30df6) (w 0x5f44a780850522 0x1c620cfc19f12aa 0x17540a785871ea6 0xa442d180811766)) (q (w 0x67e0cf81e883b3 0x73409982b312a9 0x2140be80051292 0x7ee290819f11fa) (w 0x204651840519a9 0xc7c32d420188ce 0x4cc4aa86b7123e 0x2140028949039a)))))) (q (q (q (q (q (w 0x8260be819f11fa 0x15fa100c2910401 0x14c2e7839505b2 0x3d44669902704a2) (w 0x3a72123c6b70cb6 0x91c1b68e9b0bfe 0x82410089350d6e 0x4cc4aa81fb128e)) (q (w 0x168c0cf88fd039a 0x144a4889f010a 0x5f44a7891f10a2 0x8d41a380528267) (w 0x410c7a88cd30456 0x410a0cfc6b7000a 0x334c02980050eee 0x14e35b8f5102fa))) (q (q (w 0x14846f541fb869e 0x14c35b889f06da 0x23cc4a342018cd2 0xdb46f585050402) (w 0x5f44a7889f00a6 0x136c49a86b70cd2 0x4cc35b84d303f6 0x7ee269813280a7)) (q (w 0x1bfc31281370f59 0xcc0dc82e88403 0x18446e642098266 0x4cc01982090372) (w 0xcc30985788413 0x91c255857e848f 0x7ec10486870372 0x3e3409541b98266)))) (q (q (q (w 0x38e40fdc7830fae 0x524389871b0c16 0xaf41808115038a 0x3f411e88111c3a) (w 0x8262d083130eee 0x53c38d860b03f5 0xa7c10d806719be 0x119c79488350412)) (q (w 0x252444f89131296 0x247c42880fd000a 0x24d410482550626 0x227c489894b09b6) (w 0x247c42880051292 0x7ec16088fc83f7 0x21cc4a7891f10a2 0x14c4aa813302fa))) (q (q (w 0x89c47e41fb8372 0x8264a386c50582 0x4cc48f885103f6 0x7ee0dc805312aa) (w 0x15fa123c5d10fdd 0xe8c0dd87191a36 0x387408a813d0292 0xcbc48f8851113e)) (q (w 0xd6c47e84670b42 0x1bec0dc894b1226 0x144a489550bb6 0x21440be894f00a6) (w 0x91a09ec133123e 0x4f42e881b51e7a 0x6e4104813303f6 0x2144099805312aa))))) (q (q (q (q (w 0x62c7c44053923e 0x4f610d80848267 0x20220bec5d90c69 0x190457341b988f6) (w 0x7ee1ba8ce30efa 0x2d3a046c08d0109 0x85c0424209839a 0xd4c144843e842f)) (q (w 0x86e7c8837506f6 0x23e4c4808f1301 0x91e1bd8bd118a5 0x164c0d18eab15f5) (w 0x9b212ac2b70e7e 0x1534128426d8d8e 0x30bc349427b8a8e 0x17140fc89fa8567))) (q (q (w 0x22da0fcc38d0f5a 0x2caa160c38709ae 0x84a16cc65f06ae 0x223c11383130c5a) (w 0x169404282d9044f 0x16e445b80050f92 0x6747fb90490f4e 0x32146d087a9070e)) (q (w 0x127216ec7ad071a 0x407432e8b2b069e 0x16e411984a1059a 0xb7445f88b70af2) (w 0xe343d68da10f52 0xb32119c387190a 0xd3c35e9027093a 0x16e416c82a9117e)))) (q (q (q (w 0x210c26687af0af2 0x32146d087a9070e 0x67411387ad071a 0xe343d68579070e) (w 0x2b9c3cb419d990a 0x1ebc80e8aad0cba 0x210c1c784cd0942 0x36843d480050f92)) (q (w 0xe343d685790b72 0xe1c7fb87a7190a 0x223a0cec19d010a 0x1eac0d08d21061e) (w 0xb043ec86bd033a 0x1ebc00287c91086 0xe346428da1099a 0x212113c7ad070e))) (q (q (w 0xcc3df8ed9039a 0x210c11981a10a7a 0x368426687af0756 0x1f243d6838d190a) (w 0xe1c7fb87a7000a 0x676495819d044e 0x5d2113c145101d 0xfdc68541758ce6)) (q (w 0xa0e0c682828467 0x1f9a160c49b1f35 0x1464542d98b52 0xb8e002886285bb) (w 0x38f2179c0e71151 0x16ac552430b8b4a 0x8e611c8f5c8633 0x23aa19bc5a916c5))))))) (q (q (q (q (q (q (w 0x14bc2f1433986ae 0xd96290899886b7 0x5da1b7c00507cd 0x197c75b41778202) (w 0xe5612288f0870f 0x21214fc29f0109 0x6cc04242a18542 0x6c60d880848367)) (q (w 0x212189c3130109 0xa6c04242a5854a 0xa6614c80848537 0x21204cc0990109) (w 0x24c0424097812e 0x22604480848127 0x2120dbc1b70109 0x3b4404243118622))) (q (q (w 0x7760ee8084872f 0x2120efc1df0109 0x79c04241e183c2 0x7960f2808483cf) (w 0x2120dac1b50109 0x83c04241bb8376 0x82e1058084841f 0x2120f1c1e30109)) (q (w 0x84c04240338066 0x84610880848427 0x21210cc2190109 0x7dc0f74085842a) (w 0x7ce0fb81f283df 0xc8a0e1c1f70385 0x7dc04f421583ee 0xc8e0fb8324813f)))) (q (q (q (w 0xc8218fc1f7063d 0x7e43d441f783ee 0xc862a88ca883f3 0x70a192c1bf0af5) (w 0x95e2bb857b04ae 0x196a1ccc1e50b35 0xfc21dac92b0416 0x12b43d280f31aee)) (q (w 0x222c282850d0bca 0x19640df8e070dd2 0xee626d87a70756 0x1b2435e87d90f56) (w 0xdf426687af076a 0x68c0ce81f90f26 0xff420182b50716 0x1eb4495819b07f2))) (q (q (w 0x1eac1dc87ae856b 0x1af426687c91bc6 0x1e4c1be800509be 0x68c0fc819d0f5a) (w 0xff420183f90716 0xb420cdc7d90336 0x1d8a1daca6515ae 0x19fc33d85050c82)) (q (w 0xed40d1857d0b72 0x9d40f743b9935e 0xe340ce832483df 0xefe26f892a8777) (w 0xf161c6819d04ad 0x15ea1e6c4d71255 0x6741e2865b0336 0x2c220cdc3cd071a))))) (q (q (q (q (w 0xf1622f850d0b7e 0x1b9437083f51d12 0x136c3d381d51706 0x31746af80ff01ee) (w 0x1efc156811f19c6 0x1f543c9837d0626 0x7e41e687d9077e 0x226c3d780050f92)) (q (w 0xe340ce82570336 0xc4c32d419b9256 0x95e0cd83ba833b 0x95c62284db0f4d) (w 0x143e483bf0faa 0x1efc0cd853c84af 0x7cc15a437d84ae 0x71c180823509ca))) (q (q (w 0x100c32b86a50cea 0xdf435e81a10716 0x95c3df82b7061e 0x7e433b838d0f5a) (w 0x24ac00283bf0faa 0x226c3d741a18336 0x316c3ab41a18342 0x7e63b98c2a838f)) (q (w 0x8d615081b50109 0x352028c53900a1 0x95e053829f0126 0x1c5c15ac1e30341) (w 0xdf61898fbd060e 0x21fa16ac2a505a9 0xdba1c6c85d18a2 0x25921b6c36d0bfa)))) (q (q (q (w 0x8f21ddc975000a 0x15fa1e6c2a10536 0xe321e7c5c7073a 0x11521f1c85d023e) (w 0x262478c80950e9a 0xf242ec80130332 0xf8c4848399170a 0x68c0dd81bf130e)) (q (w 0x15dc2bd85a70b9e 0xfdc11985731302 0x13244a8897507f6 0x250426c8929073a) (w 0x6221f3c4d709aa 0x3942b3827f04fa 0x224431a863b0c0e 0x20ec15288a10226))) (q (q (w 0xb443b2871b1f52 0x3cc23f885d07ee 0x6ec0df8fa11a66 0x9f61e785c70346) (w 0x25ac7b385a51302 0xfec1fb894107ce 0x135426c851f073a 0x3af44b0427f89ae)) (q (w 0x7ca1f3c9411076 0x56c64743ef816e 0xfdc4c082911f42 0x2504040839d07f6) (w 0x142c20b80c082b7 0x293c3cd817107c2 0x1c644c389e11346 0x53c13687150e26)))))) (q (q (q (q (q (w 0x155c20380f305be 0x2041d5892912ea 0x10cc060426d8c12 0x5c44c683e10a16) (w 0x1c644f089a30f36 0xeac0a787150e26 0x4540e28fc885bf 0x182c3a3814d0406)) (q (w 0x1b943c783df0f3e 0x11416f80fb01ea 0x123424b838b130e 0x9b41af84ad1a32) (w 0x70c15b815b0c12 0x9fc2ab84070346 0xeac49488b712ea 0x217462289090102))) (q (q (w 0x25ac26a894109b2 0x147c1ce84c912a2 0x2ac43f857f09ae 0xe747b8842d0142) (w 0x120406184d70a3e 0x2f3c59b8aac8187 0x2041bd877f14fe 0x73c017899c82b7)) (q (w 0x2b4445a86dd040e 0x2ab404083ab1556 0x56c43f41c394fe 0x30c2e389810522) (w 0x250426c885d080e 0x13244a8896b09aa 0x1dfc57a40c389ae 0x20ec0adc28f0386)))) (q (q (q (w 0x2174494827f0186 0x13244a8896b09b2 0x30e26b84d51282 0x13641fd83f704f9) (w 0x13544a0851f073a 0x4012101c0c309ae 0x47414682870656 0x5240b4837b06ea)) (q (w 0x1c443be887f116a 0x1d9451d89a30e36 0x24a44ba82d10ebe 0x1a820b4c0a110ba) (w 0x81e41d83e71b7e 0x68c0df87ed02d1 0x1420b4c94110ba 0x2f3c45a8149136e))) (q (q (w 0x1dec3bf89a3149e 0xe5c18140518756 0x194c08a811f1212 0x1e742598b5284db) (w 0x1c5438989af1346 0xdd41a7826d0292 0x684022805106f6 0x15bc1d589290212)) (q (w 0xd0479b405181e6 0x24240c68eab02fe 0x22441a48c5d01ca 0x2ac43f80510226) (w 0x3cc01c89e91076 0x15f461786531a66 0x217445b827f02d2 0x25444b583ab09b2))))) (q (q (q (q (w 0x260406184d51282 0x147c1ce84c90406 0x2ca01cc4d7130e 0x1e7c08a87850e06) (w 0x3af41f38295147e 0x15ac2b28ed71076 0x5aa028c94108ae 0x5640a7871513c2)) (q (w 0x21fc75580fb0306 0x2e7441d80ab031a 0x45408c8b351aee 0x1e9429480a1116e) (w 0x25d429b853507ea 0x217413384071252 0x3963bd88a48167 0x1f0428a80b30f3a))) (q (q (w 0x14d448487550e92 0xb5c2ed82670a6e 0xe433b89cb1312 0x25d42ab8407085a) (w 0x80c4c080511252 0x21744a0896b0756 0xe74264895109b2 0x135426b827f0a3e)) (q (w 0x320465d403987f6 0x2744094405184ce 0x8a419383290696 0xa1c028843d1212) (w 0x29fc1bd8375051a 0x2034409878516e6 0x21fc49489751032 0x2ce667898680a3)))) (q (q (q (w 0x1e3430b87991fcd 0x28a43a88d1f08b6 0xdec14682870166 0x76a059c92912ea) (w 0x3ec1ef41138bba 0x1e943c38d77029e 0x2f3c3fd88b50226 0x1dfc3c089a314fe)) (q (w 0x24a44ba80b30ef6 0x19fc285887f0756 0x155c4c3887f00a2 0x13244a884d910ba) (w 0x174c26b84d51282 0x101c01c85b90b9e 0x2604061896b04fe 0xc5201cc4d70406))) (q (q (w 0x66441d8989052a 0x16402e8013019e 0xfec1fb83990792 0x412009c9810ae6) (w 0x3d841078dd114aa 0x4c5c283c900c2 0xf8c48481e50732 0x1d742e981bb130e)) (q (w 0xc942bd85b90b9e 0x13541fb8fa114f2 0x13242b98951116e 0x136401c83fb0466) (w 0x1b72009c39d09ae 0x2b4448483b91a02 0x1dfc08a811f1476 0x261c5f38e0d0efa)))))))) (q (q (q (q (q (q (q (w 0x2042b98323044e 0x2e52028c29110ba 0x1444a68909023e 0x13244a8827f0026) (w 0x250426c885d073a 0xe4119898109aa 0x1f6a009c4d707f6 0xc1c182834f0ca6)) (q (w 0x268c0f28c1b022a 0x161c1eb4039939a 0x19145c040518b0a 0x293c73e8c490bb2) (w 0x4f202ec1cd1352 0x6ec4d94061854a 0xa4467640b38ae6 0xc1419e82188187))) (q (q (w 0x77411e4105860e 0xd8c15e83070227 0xa8409e4169912e 0x27d415f82b482d7) (w 0x176c04a419993f2 0x293c7178be083b7 0x6fc39f42038bb6 0x86626f895e841f)) (q (w 0xa2464d8e891411 0x9b620a82d8844f 0xf9213ec1e51645 0x6dc0d88eb91d56) (w 0x183c2ff41b79146 0x228c0db8eb909ca 0x9fc08884ec84ff 0x80c07241b7836e)))) (q (q (q (w 0x5a42548ce481cb 0x1b8407289630d6e 0x40f408a811d0232 0x2564451891710ea) (w 0x25742d0821910a6 0x136c49b83ab1a8e 0x7c0db800512ae 0x15fc3428d3284ff)) (q (w 0x6ec4d983a30cb6 0x394407241bb84fe 0x80c3898875207a 0x214c4ac89171d72) (w 0x3961d585a10432 0x258a101c08919f5 0x6dc0dd8a4901ca 0x351c26d895d126e))) (q (q (w 0x85a072c00512ae 0x9c41094105820a 0x24c03041b78602 0xd642f38c268377) (w 0x39618980e484ff 0x1d603a81a91511 0x27340778aaf0391 0xa4471683730ef6)) (q (w 0x20a077c5db0b46 0x1d9451d871b0efa 0x1d437080ef1cc2 0x24da03ac2910b46) (w 0x110c81140ef807e 0xa1e7ab84c68393 0x4f2147c3cb1951 0x77c02b823d0362))))) (q (q (q (q (w 0x6c602c808480af 0xa1a0efc03f1289 0x78476a42878392 0x5c00d81a0856b) (w 0xa8431d40118022 0x6fc2bf40178b92 0x25b4622890a8037 0x15e02b821285bf)) (q (w 0x34da180c0b907dd 0x15e218ac1b50b92 0x66a193c5d1036a 0x23615f808d012e) (w 0xe5c0f181430869 0x66e30281288287 0x7c62a8836b03e1 0x39e1cb80e70335))) (q (q (w 0x22ea0cdcef107e9 0xd7446f402b8056 0x166474d86208653 0xc9400d89c90c96) (w 0xea4718401b8aa2 0xd060e28bfe867b 0x421afc47f002d 0x1b040348373a04e)) (q (w 0x3c00a81a080d3 0x152c008400f8032 0x6610c8852802b 0x7ca1c5c5fd1c55) (w 0x115435a830904f2 0x9de13b81f28733 0x8f21dcc5cf1395 0xae45ad43d78d66)))) (q (q (q (w 0x51c3978c3487c3 0x39da096cc87025a 0xf964d1898d015e 0x6ba02dc05b04ed) (w 0x40cc0f741af8136 0xca40a441ef9cf6 0x1eb213bc2ad19fe 0x42194c0890126)) (q (w 0x318c77e83e78a3a 0xe8c00d43ef99ee 0x345402f84c687ef 0xfe60df808480bf) (w 0xff64578c3f0795 0x295c12885cf1f41 0x19a41348d6901da 0xafc0d040ed8ae6))) (q (q (w 0x4ec2638309078e 0x368c0c4425183ca 0x92645782490796 0x15cc46c81e107ad) (w 0x333a1ebc00f1cf6 0xefa10fc21f066e 0xb3463c43bf821a 0x100601f884e87ff)) (q (w 0x2472201c4671179 0xb62202c52d08be 0xaf408944139f32 0x44e1818307047e) (w 0xd7220dc53309e1 0x341220ec78516e6 0x108629984590bca 0x1f944138c910e11)))))) (q (q (q (q (q (w 0x33dc47a44278fae 0x317a216c00f1dfa 0x250441d8ebd08d2 0x10d611988088867) (w 0x10f62b9902901d9 0xc2432984c10b3d 0x794128813b0d4e 0x9461a882768277)) (q (w 0x9de23382fb0ac1 0x61677681850f05 0x192c30387771d4d 0xa941198fa10c6a) (w 0x153c21985cb0906 0x37542948c4d0a92 0x3df2119c42d095e 0x3c15282a1031e))) (q (q (w 0x11342e2863485f7 0x242452983cb20a2 0x5d41a386928867 0x17141ff82350cd6) (w 0xb1409f81e300b2 0x155c45782fb0866 0x6144848a530282 0x25d4494894101fa)) (q (w 0x21fc21689890926 0x79418a8f1c82eb 0x8cc0a0817582ea 0x133c07e81851212) (w 0x24a44ba84af1baa 0x250443f842d1312 0xf4a119c4cb001e 0x8d63c2860b16e6)))) (q (q (q (w 0xabc6bb819b0d7d 0x1df217dc7a50562 0x9441ba431582ee 0x1e143b9860b16e6) (w 0x158466f87d700ee 0x454628425181fa 0xdd445d82c6868f 0x1e145b9841d1e9e)) (q (w 0x295c5bd81590f3e 0xb1463c83ff071e 0x10dc2178347051e 0x25d44b582510a76) (w 0x119c2a880fd1252 0x375443f89811282 0x8cc4c484cb095e 0x10f426789090926))) (q (q (w 0x124c11989890aa2 0x97466c80ce84a3 0xca4005903107f6 0xa3c3bb82990492) (w 0x22bc30182390582 0x29d4226836b0282 0x2cc09d42398cd2 0x944529836b0472)) (q (w 0x3ca441d85511536 0x155c2578dd501fa 0x132c4a0849310fe 0x3c11989811312) (w 0x1bf406e8e7e8277 0x1074452814917de 0x1dc3c2860b0e5a 0x158466f87d700de))))) (q (q (q (q (w 0x8e623380fd1e52 0x1dfc1d28a7f1fcd 0x33340958a530f0e 0x119c48482390a52) (w 0x132c07e8941030a 0x24a44ba84af1baa 0x8cc4c0813b0926 0x82c181412b90fe)) (q (w 0x6d43298eab1926 0x153c2e583cf1f42 0x3c0a08c4d0a92 0x614484814102ea) (w 0x132c26780fd1282 0x24a44ba84af1baa 0x3c43f842d1312 0x40a402080ec8277))) (q (q (w 0x3c2b984930aa2 0x3aac0f2868c8083 0x1b3c0c289090272 0x15cc19380411312) (w 0x3f44a08f670166 0x155c2578dd50996 0x260443f892912ea 0xc4a04041801e)) (q (w 0x1020bacf6701db 0x143c284812b0276 0x106266850510fe 0x292095c42b1bf1) (w 0x38b2020c4cd0082 0x296007834f0226 0x3aac11e82bd0605 0xf0421a4113801e)))) (q (q (q (w 0x82e18f8d388277 0x8ce28884cd10fd 0x20e3c2860b0105 0x1694148846711b9) (w 0x31dc3c18cb88493 0x3c540a781a30e36 0x132c07e89410102 0x2624213891c84a3)) (q (w 0x1c6c305842d0f06 0x16940ec814f1302 0x24a44ba89410102 0x3f4128896b0006) (w 0x141443f850f0a12 0x10611989870082 0x104119c4af1ba9 0x9462a8836c8083))) (q (q (w 0x10214cc7071301 0x207c6054041899a 0x32d41ba42c18fba 0xc9c0ee8112858b) (w 0x257a163cfbd060e 0x133402083278992 0xd1e23483ea8083 0x16f45a48b550fed)) (q (w 0xbe017839287a7 0xe4e22c89f114cd 0xfae6bb8abd0299 0x81636a879b0409) (w 0xea468f81eb1451 0x198c2de8a4f0ff6 0x1f2c3e8863d0cc2 0x2c546b18acb1612))))))) (q (q (q (q (q (q (w 0x24a44ba894108ce 0xea65368d6a83d7 0x98c19580dd1c49 0x5b41bd8933029e) (w 0xcae07e837505f2 0x182c5b9872d10fe 0x10ae58a87d70f0a 0x257c4a0898108ce)) (q (w 0xc02089751252 0x914744442d90ba 0x1c540a58bef06f6 0xea408d81170efa) (w 0x261c1c680bd12f6 0x6144c4855107de 0x3f449489750082 0x2f6007885d10fe))) (q (q (w 0xdd42af8f8d20a5 0x28ec3c187d705f2 0x52e38a871b0c16 0x49c15880dd0e51) (w 0x5240a7804700ee 0xfba158c0fd0296 0x1f5c4c3855f0a52 0x10438a860b12f6)) (q (w 0x1c4417f438d801e 0x3741f7816d130e 0x10425781270aa2 0x11c03b800f1252) (w 0x26241c68149029e 0x25d402084af0562 0x21fc05e80fd1252 0x2504216895f10ba)))) (q (q (q (w 0x157c0ff85628083 0x182c4d787830fae 0x102023c7150e36 0x2bdc19b40418996) (w 0x195402d8308817b 0x8f202dc8af14a6 0x3c59440dd801e 0x7fe007836282db)) (q (w 0x30ca11ec00f0bfd 0x3c6144363801e 0xea6007876a871b 0x3c721f7c00f1d55) (w 0x3c3e9442d801e 0x10ce00785cc885f 0x3a6a21ac00f1071 0x3c77e4437801e))) (q (q (w 0x110e0078a9a887b 0x315a138c00f04e1 0x3c58c4445801e 0x40e0078102888f) (w 0x3932068c00f01a1 0x3c12a444d801e 0xf3600783cc84ab 0x6a02bc00f00ad)) (q (w 0x3c0db401b801e 0x5a60078168836f 0xfda228c00f0d51 0x1324020400f801e) (w 0xfde02d81868083 0x812020c4cf0081 0x1cb419542058bb2 0x5041fb432b96e6))))) (q (q (q (q (w 0x10165e8840487ef 0x2f62229c5d1086d 0x1f5c2ec87851466 0x2fa231c5631a5e) (w 0x133402040bf87aa 0x299401583748083 0x1f5c3e687851686 0x53a015c8850ac6)) (q (w 0x1443b43d5808e 0x84c423813c88cb 0x265c202814e88db 0x2045db84590102) (w 0x293c1a08be4880b 0x61a1a0c3ab0bb6 0x3afa17ec2fd0602 0xc0620a840b1e6a))) (q (q (w 0x13ac29b874f0a29 0x8ec1d582670602 0x25444ba89291282 0x25ac0ba80030bb6) (w 0x1044a889870326 0xbec4e8440b9312 0x281445242fb81fa 0x1d5427f82fb85f6)) (q (w 0x11d6289887e88e7 0x24a4275853108e6 0x25444c4898112ea 0x229223cc0411282) (w 0x1d5423984671406 0x11cc285887e88e7 0x25d4494847908ea 0x2624205885d1282)))) (q (q (q (w 0x19dc04544739302 0x2604205847308eb 0x10642d38c7a88e7 0x12f425b804d0c8e) (w 0x25041d3845b0882 0x22c02089511252 0x26bc5558a7f1692 0x33d440f88211046)) (q (w 0x11cc2f08537012a 0x24a420586770cbe 0x26244c0885d12ea 0xbea026c04112a2) (w 0x25643f808b8eaa 0x21744a082670a6e 0x261c0c9896b1302 0x25d44c4804112a2))) (q (q (w 0x3a5c71b42fb9252 0x1f8c5278b4b0fea 0x1c6c29c440b88c2 0x47408c876503ae) (w 0x21fc07e903d0596 0x217402089511252 0x3f41ac8b1283af 0x5d416b887f03ae)) (q (w 0x26040c9896b1282 0x75e020895110ba 0xa441a681c30ff1 0x162432281d7069b) (w 0xbec230840b0b1e 0x5d41d585db1252 0x261c0c9896b1282 0x254442e89811312)))))) (q (q (q (q (q (w 0x3b20ebc0030082 0x25ac0eb853504ce 0x26244c089870326 0x2520ebc04112a2) (w 0x203421d89751252 0x25444c08b051282 0x21fa04ac9890082 0x36ec48481e5046a)) (q (w 0x254458288190ee6 0x3a1217dc9890082 0x16ec23082fb0b4e 0x20543fd8981012a) (w 0x2564a08989160a 0xd3c0c180130a7d 0x393c4cd8159022a 0x25429a848f09ea))) (q (q (w 0x250458a895f031a 0x20344e689a30cbe 0x1a8441d881713fe 0x2c1440c89810f0a) (w 0x25602089511312 0x191419180b51c15 0xd04557900117fe 0x3d9c4b585db041a)) (q (w 0x26044ba8941012a 0x20543fd8a4f16e6 0x1e1440689cd070e 0x20643b98dbb1212) (w 0x21740eb804d160a 0x11d402089511312 0xeb451f404d83ae 0xfd407b8fed1aee)))) (q (q (q (w 0x119c5c18b6918ba 0x256295850d023e 0x66c3d28d771035 0x3b408f8d631706) (w 0x1a8c6af8c4f01ee 0x25d44948193130e 0x2174484811f1302 0x21fa05ac04112a2)) (q (w 0x25ac4a080eda07a 0x254442e8909023e 0x2d600180b50082 0x2e0c1fa8fed1099) (w 0x68c6fe419b9b0a 0x119c1f68c7f1612 0x64c4c389811282 0x25ac001804112a2))) (q (q (w 0x1ce421887ca83af 0x2cd43708b691fbe 0x4643ad80771aee 0x3f481e850f023a) (w 0x8361d58df308ce 0x29d428c85d90601 0xbee294852b0a5e 0x9dc3e5841107c9)) (q (w 0x24a410682fb0ac2 0x16040ba82eb12ea 0x1044a883ab08ce 0x24a421589870cd2) (w 0x25044c0846712ea 0xbee19f814884ef 0x28fc1fa806f1fda 0xc061d586591706))))) (q (q (q (q (w 0xfd46bb8fed07e1 0xeac32c852f16d2 0x51c3228d968683 0x158455a900f0fae) (w 0xc0408e81190682 0xeac6f982771ac6 0x25d4494894108ce 0x5d4175804112a2)) (q (w 0x289213bc5811302 0x9da057c0af08ba 0x217405a81d70006 0xf8c48440b5809a) (w 0x396a0ebc04112a2 0x1c7c6fc8bab055e 0x1a5c4c089750fda 0x75c175885d009a))) (q (q (w 0x6ae0d58a6484ef 0xa441918d4d0ba9 0x61c05b83c904fa 0x3ca441d818d1cf2) (w 0x2504020885d1302 0x1342a281d706d6 0x21743f680b512be 0xc4b58277022a)) (q (w 0x104076895084ef 0x4c40440ed9282 0x63473c8f0d0cde 0xdac07681150a8a) (w 0xeac103804d03ae 0x16040ba89511282 0x21744c0804104ee 0x13600180b512be)))) (q (q (q (w 0x344a05ac6f106f5 0x1342076cdad132a 0x2bb418c4175822a 0x1c4c5cb89cd0042) (w 0x268c4e9898c8043 0x75e38a87131476 0x1f2c20e8e2d10f5 0x2fbc6bb8c6d0fae)) (q (w 0x3f429881d7029e 0x75e81e8119023a 0x262435c8cf71eed 0x1344ba892903ae) (w 0x250481e811f1212 0x81e020895110ba 0x1a6213bcaf716d1 0x25ec0a787cd1aee))) (q (q (w 0x4641038987067e 0x25d449480fd207a 0x2174020894112a2 0x1dc19f8ae2840f) (w 0xfd40cd8b351fda 0x1ba41c98d850a1a 0x21fa13ec65f0a62 0x25ac4af8207840e)) (q (w 0x14ac40c8c16855f 0x336c2588153046a 0x24243be87cd03ca 0x3f46d3851112f6) (w 0x261c42e89411252 0x8d602089510326 0x21fa18cc50d0335 0x8d64af82af046a))))))))) (q (q (q (q (q (q (q (q (w 0x3ac1fa8fed132d 0x20c3de40eb88be 0x2ad408c80eb206e 0xeac2988d851342) (w 0x20e04085a506b6 0x261c0c9820712d5 0x3ae4af804112a2 0x314c51f8559008d)) (q (w 0x14441ea42078102 0x3ac43f82af81fa 0x257c4a082350102 0x5da075c92910ba) (w 0xd4c39186e102ba 0xbe44c48e2d0a6a 0x242451d878312ee 0x47408c87150e36))) (q (q (w 0x40f403e8cb1023e 0x25044ba892901fa 0x3af44a8819312d6 0x148429482371076) (w 0x217402680eb0082 0x31a11ac98710fe 0x1c543898a3b1346 0x181c169853e818f)) (q (w 0xa0c15282371462 0x20ec033818d090e 0x25dc063807d029e 0x3f481e811f1212) (w 0x1b1c290885d10fe 0x25ac1d5804d01d6 0x1044a889870326 0x53a11bc2351282)))) (q (q (q (w 0x254443f80fd018e 0x204063c85d0082 0x25ac1d58235046e 0x25044a889870326) (w 0x34b20c9c85d0082 0x14dc582838705f2 0x1c4c4e689af0a6a 0x3f45e1871b0f06)) (q (w 0x1a211ac7151476 0x1b04222836b06be 0x25d449482351312 0x242429480eb009a) (w 0x254443f80fd18ba 0x8de0c9885d0082 0x144c17f871102e1 0xa0e29a85370f4a))) (q (q (w 0x11141b580ab00d1 0x28414189890d82 0x121c1528d7701aa 0x20ec08c8067031a) (w 0x8dc03e8149029e 0x250402689751252 0x3174484852901d6 0x1044a8887f01fa)) (q (w 0x10fa03ec19310ba 0x32041bd8841048a 0x1e0c582867b04fe 0x1c4c38d89af139a) (w 0x53a11bc65f0e2a 0x24a443f80fd046a 0x64c020895112ea 0x21744a0807d0102))))) (q (q (q (q (w 0x25ac56c8c2e84ff 0x392c153879b0b92 0x68c4848719088a 0x3f479d8c5d029e) (w 0x14a4020895110fe 0x21744a0807d0102 0x13413f89890d82 0x8fc5ae407d81d6)) (q (w 0x392c1d3842d1312 0x19044b580c703ca 0x27344e989d1131a 0x1c543898a3b1346) (w 0x21340a78909022a 0x254443f80fd18ba 0x1044a0804d0c12 0x31e03e80eb10ba))) (q (q (w 0xda43c1835d04d9 0x1c5438d8a3b1686 0xd4c554426d829e 0xb147ca81a904ff) (w 0x3f479d88f91b0a 0x25044ba892910fe 0x2544063807d10ba 0xa0e0c9865f0082)) (q (w 0x213448481151501 0x254443f80fd18ba 0xc8c03e885d0082 0xa0c4c486c1018e) (w 0x5f2063c0eb009a 0x209c33d8cf50b72 0x1b84716841d1032 0x21fc07e88f9058a)))) (q (q (q (w 0x1bc03e89751252 0xa94075848700ee 0x31c040804d1d7a 0x1044a8885d1282) (w 0x146a037c1930cbe 0x634450836b0932 0x31744268909022a 0x1044a8887f01fa)) (q (w 0x21740638ebd00fa 0x3ac026806f1312 0x1bc01f804c80df 0x314207846e809b) (w 0x27fc3be8a6302a6 0xabc17f8b430e22 0x3f4295852f0a22 0x2a542278f4c80df))) (q (q (w 0x29bc4d88d0e80fb 0x103420940c58a22 0x20343af87cb0cf6 0xbb45bf8156818f) (w 0x26442ae40eb8132 0xb320bec4670ab6 0x169455a419382c2 0x169452242838756)) (q (w 0xbe65018eec85a7 0x117c08086651c2d 0xbe401a82c50322 0x4841ab85311dda) (w 0x21fc0c8c9110246 0x25444ba89291282 0xbe600180411312 0x1f2c38383110071)))))) (q (q (q (q (q (w 0x25ac23385310ac2 0x262402689810476 0x25444a082f91212 0x14c419640398082) (w 0xc14046810485ff 0xefa046c31103ca 0x55c05b8105820e 0x115c0c5809901a6)) (q (w 0x344c2b082811076 0x21ec3bd87cb06ee 0x34e4a089890a62 0xd3c0978311058d) (w 0x4bc046896b01a6 0x262429883c3130e 0x2424188804112a2 0x23643f804d05f2))) (q (q (w 0x34e03f84690505 0x155427e81b90199 0x24ac05b818702fe 0x3360c58107021a) (w 0x1b8c0d48c9b151d 0x191c24881251426 0x2914149898d039e 0x1340a289751346)) (q (w 0xd4c2d282f90a62 0x25444a0808d05fe 0xfd2083c9890082 0x86c7c68c3d0962) (w 0x344a0bfc77b0f96 0x3e409241b99382 0x12e432083ad0596 0x17a41358a3b0db2)))) (q (q (q (w 0x1c3448e87eb0efa 0x31b461e84b10e96 0x27344d185311f1a 0x364402421b82fe) (w 0xeb47ec84b681b3 0x2dcc00f838301b2 0x2ef406689a31f22 0x4bc1ba834f1fa6)) (q (w 0x1e141bd82811212 0x5fc083821b0fae 0x51417c80390c12 0x20ec0c5892912ea) (w 0x1344a0808d0372 0x14c42ab83c3130e 0x36602089511312 0x12b2032c1ed00c9))) (q (q (w 0xafc07881938326 0x36403281a1092e 0x261c0668fd3177a 0xdec140896b0786) (w 0x1e141ba834f00fa 0x5fc083821b0fae 0x25d40a280390c12 0xbe4484812f1252)) (q (w 0x2340dc883b0316 0x26244a885311282 0x1960208557009a 0x308c16687a10341) (w 0x21c2e28d3b0ae6 0xd3c03e80650122 0x86c3eb878506ea 0x25ac0dc883b0316))))) (q (q (q (q (w 0x261c097817f020e 0x5144ba89290786 0x24244c48531009a 0x1044a8894105f2) (w 0x23401c86090aae 0x1960488f9c8073 0xe6001803910fd 0x17b42b98a730c35)) (q (w 0x1fac0178e3712d6 0x68c5b4874b0f0e 0x1fec4ff82d11f1a 0x1e0c4d48a3b14fe) (w 0x1dec3be877f0f02 0x25d4494829506f6 0x14ac48480390d2e 0x11a402089510a5e))) (q (q (w 0xbd43eb402f9282 0x14145de831b1b26 0x2c7203ec6b9087a 0x59c5b480c900d6) (w 0x1c044ff8f251f1a 0x3e408087810f06 0x260414a802f06f6 0xe44ba892900fa)) (q (w 0x11a4294804112a2 0x40445d402f9282 0x1e145a18a6506ea 0xc6c14587d70f9a) (w 0xbc4c3851115be 0x2504234890912ea 0x61c14f8436805f 0x1ae0c580b705da)))) (q (q (q (w 0x3c32043c0b312d5 0xe7c244408d8316 0x29c0d984490086 0x232064c29f04ae) (w 0x21c2c080c9086e 0x41433480990316 0xbc41d803b00d6 0x25042ab80390a52)) (q (w 0x2ef40c94087809a 0x125c0c581330306 0x4047a183dc811b 0x2da42568b1d071e) (w 0x27fc2b18f8d0a0a 0x1dfc3c18a3b14fe 0xdd409184b50efa 0x125c046834f19c6))) (q (q (w 0x414043892b01ae 0x24a44c0846700d6 0xab42ab803912ea 0x20ec026803b0a52) (w 0x25444a08909005e 0xc464a403b8082 0x113423d80bb00d7 0x1ae467b843d177a)) (q (w 0x14a401c803b054a 0x134017883b0316 0x1444233802a8077 0x23605482d4810f) (w 0x115c12f85b91611 0x32612b80a70366 0x202405c816301b9 0x62c09981870306))))))) (q (q (q (q (q (q (w 0x36623d8fa6819b 0x2842b189e302dd 0x5e468380cb08ae 0x2ff404240cb82b2) (w 0x7d41c686b50c4e 0x19bc16e80cb032e 0x10dc06680d91012 0x155c005808d0192)) (q (w 0x261c28880990316 0x1c9c1ba400b854a 0x2841a7815902de 0x2dc10181870302) (w 0x202405582d4811b 0x2e40af816101ba 0x62c09981870306 0x28ec70240998132))) (q (q (w 0xdd411f81230efa 0x2641a7843719c6 0x3b4c04681a101ae 0x21c4c082a50016) (w 0xec4c383490a22 0x14a4017883b0316 0xe402689751252 0x25444a08909055a)) (q (w 0x14240b8400b8082 0x1cc41688aa702ba 0x1b845be810102ee 0x1c8c1aa8351051a) (w 0xdd41bd8e450dce 0x2dcc39689a31d82 0x1f5c3e687cb0f0a 0x364a017c4670ac2)))) (q (q (q (w 0x14145de8b0d069e 0x1ae467b8edd087a 0x9045b98e048077 0x10e43eb81210246) (w 0x144466d8d310b6a 0xbc4c0803b130e 0xe44ba89290016 0x25444a08909055a)) (q (w 0x1242f6400b8082 0x1d2c38787eb034a 0x1fec4ff901b1f1a 0x2b7c05a89a915a2) (w 0x1dec3bf87810f06 0x119c5f382910b4e 0x2ec151806a8133 0x2ef40c5844d08f6))) (q (q (w 0x33dc03e843d1076 0x276c825406b8d72 0xd5416e865d1596 0x2194351896b069e) (w 0xe44ba8929050a 0x155c02089511282 0x1f64c38511055a 0x1d5472383151c31)) (q (w 0x584404840716d2 0x564082815700ca 0x4cc0c38183016e 0x14ac29489751252) (w 0x62c02089510a5e 0x72a032c115009a 0x2d0411f86630352 0xd3c21b8b0f13aa))))) (q (q (q (q (w 0x20ec03e812100ca 0x1ac4c385111a7e 0x14ac29780991302 0x1344ba89290a52) (w 0x242415680390d2e 0x7dc02089511282 0x6a480c40658016 0x198c3eb812106aa)) (q (w 0x336c6988b0d0872 0xec4c3851114d2 0x2c03287071302 0x250401c89751212) (w 0x2b52005c04112a2 0x193c0b48a7502d6 0xdac18182bf057a 0xc444fa81dd03ca))) (q (q (w 0xe7c0214065825e 0x19476e80ad021a 0x6640b480970366 0x406a021c12f0622) (w 0x2b7c3fd89871b36 0x119c5f382910f02 0x120c3148a7480cb 0x1114066816d0152)) (q (w 0x4bc0c581870172 0x2f2a03ec09106d6 0x59406a82c30c4e 0x1f411782a3014e) (w 0x62c0c1800d0122 0xbf2006c36b025e 0xafc4fc8d751b3e 0x61c05b800d0342)))) (q (q (q (w 0x34fc41d818b0932 0x260403589870a22 0x10c097836b00ca 0x250402680390016) (w 0xa24114400d8082 0x2c342da866304c6 0xec4c3851114d2 0x3429487071302)) (q (w 0x25d400582eb0086 0x250401c8697009a 0x14444738afe8017 0xc005887e801b) (w 0x257c26c804c8007 0x13644af40038006 0x16941d582088017 0x25b411d898a8073))) (q (q (w 0x144a989830986 0x220c11d88708077 0x213a021c87d10ee 0x24d2026c85b0476) (w 0x253c4aa8873018a 0x23ec0eb890080cb 0x1c07e80351206 0x213c0c8884880d7)) (q (w 0x1f6003806b10ae 0x2434048c11f2079 0x1f4430896f128a 0x168416b407d8086) (w 0x258c04bc95711fe 0x1f400c895d126e 0xc002804100a6 0xcbc01a88fc8133)))))) (q (q (q (q (q (w 0x14020807d12aa 0x3f418e407d8006 0x258c43a88ff1662 0x26403e801912ba) (w 0x13442a407d8006 0x2c345f780a4809b 0x8e4189850f0296 0x246c4b289690e0e)) (q (w 0x25c40eb4099800a 0x45404c823b124a 0x14c4745811d0232 0x3f7c0128cc28133) (w 0x1f2c16889d3029e 0x1ee45888a3b0e26 0x46408a80fd0582 0xb1a050c5311d16))) (q (q (w 0xc4c0508615069e 0x24e449f85db00ea 0x47404c890f1276 0x3f474581150232) (w 0x140268531000a 0x1e14305832a809b 0x1d610685630fae 0x251423380998b42)) (q (w 0x25bc498897d130a 0x14021804d10c2 0x104029807d05d6 0xd9c072404d8006) (w 0x24dc43a80a181fa 0x14c026801912ba 0x13603e80030082 0x25bc4c2817d1289)))) (q (q (q (w 0x19402185110786 0x19600180050082 0x21cc49a84671599 0x29e298865f129e) (w 0x220c07e81d90339 0x21844b78985128a 0xec03286cd014e 0xc03e80050082)) (q (w 0x947884065809a 0x53c5f78461069a 0xbdc1e98119023a 0x40f411a81db0116) (w 0x197c13385350a6e 0x2cc407e85db0b42 0x245c4ac894710ea 0x257449b896312ae))) (q (q (w 0x10402680650032 0x37a012c003000a 0x198c81a85bb072a 0x1365668b090a5e) (w 0x1966b7811f0b6d 0x9403ec4df0005 0x26b41a7819e804b 0x22e41780fd023e)) (q (w 0x268c5278a7f004d 0x1f2c3e78291052a 0x141403285631a5e 0x119c63581030bb2) (w 0xba013c5a10756 0x47c3e588570616 0x9c29486db0ac2 0x9e23380070116))))) (q (q (q (q (w 0x240c42480991201 0x1c0028467004e 0x216c0488906804f 0x14c002802712d2) (w 0x9a2013c0410006 0xbe1b5803d1ea2 0x9c00186b7000a 0x9a401e4027804a)) (q (w 0x2384081403d8aa6 0x1b6c60385290f96 0x16841d586690d6e 0x3eec1b5803c80cb) (w 0x1a5c032811f10d6 0x21dc41f887d0d6e 0xc0208053000a 0x23ea013c025004e))) (q (q (w 0x213c4388da7005e 0x9435b8005004e 0x137c001804100a6 0x2444ab40278006) (w 0x28447f402f800a 0x257449b8875005e 0x10402980270032 0x119c5b540278006)) (q (w 0x247c1978953007b 0x2152032c041129e 0x2fc043408b9b4e 0x24442b885f0a22) (w 0x1f423380050116 0x21e01380650006 0x1940438da71bad 0x132043c003004e)))) (q (q (q (w 0x1684288817d0a56 0x241c480890b08ce 0x1c03280871206 0x1360138003000a) (w 0x21544b680fd0079 0x25e403a403d800a 0x2dac2d08467125a 0x1d623382eb01fa)) (q (w 0x293c3fd82610b15 0x1f442978e311a3e 0x198c2de85bb0f96 0x2c242b1817d0c7a) (w 0x217c2888acd0cb2 0xeac2d0807509c6 0x54a01ec467007a 0x1d62888ab309c2))) (q (q (w 0x3f4040897b168d 0x1f347c68340810f 0x344bd8119023a 0x2fac4b88925207a) (w 0xc00289690082 0xf44c1885b01fa 0x9c032804d0006 0x254015403d80fa)) (q (w 0x119c43c886d0db6 0x21dc2d08c45023e 0x2bc70b402b800a 0x4740cc8341003e) (w 0xc4c18081150232 0x21b432c8df31ac6 0x16841d5846710f2 0xac435800510ee)))))))) (q (q (q (q (q (w 0x21f4001804110e6 0x137c41f402b9102 0xc01e802b009b 0x177a015c027004a) (w 0xcd43be87cd1032 0x1a5c295852f12f6 0x24fc288893b121e 0xa4004403d81fa)) (q (w 0x1cb439082cf02e2 0x46408e815d16e6 0x3a43eb86410cc6 0x336c1cd8a691a62) (w 0x243c42780fd007a 0x27742888041126a 0x94015894310e2 0x24c09e4009804e))) (q (q (w 0x5a40cc829f0366 0x45441b83670626 0xeac07e903d13d2 0x257400289570b42) (w 0x251c43a802f11fe 0x940208019126e 0x542004c0090006 0x136c00140258352)) (q (w 0x47413f40098012 0x2142013cb0d0b6a 0x135c0014029923e 0x254a004c0090057) (w 0x3fb47f0402f80a6 0xb240ea8b830dde 0x2df201ec2ad023e 0x3dc58e8341078a)))) (q (q (q (w 0x75413286a301fe 0x14e156811f18ba 0x196286845f1565 0x16ac72b879d1019) (w 0x246592896e8117 0x682049c11f0139 0x14441584095826e 0x244c1978873006a)) (q (w 0x514001802f1296 0xe4a01ac041126a 0x136c01a40998a66 0x10400181e90006) (w 0x35dc1988aee806b 0xd543be881904da 0x45c51d8b7306a2 0x18246278d6b1626))) (q (q (w 0xbc15680091226 0x23f419780410006 0x135c0e88313128e 0x2401a89551a72) (w 0xd60018041028a 0x82a043c08710e5 0x21c49a409d85d6 0xc017803509b6)) (q (w 0x10400181e90082 0x2b2c0fc87d6806b 0x143422f8af70a52 0x2e0c6af83f5007a) (w 0x21d2043c11f0756 0x255c08f80a1a07a 0x1dcc4138ded000a 0xd46dd87710f76))))) (q (q (q (w 0x209c6f680ef0006 0x36ec3b887730f76 0x319a053c0350012 0x33dc432834f1ed6) (w 0xc002896d12de 0x2a601a811f0012 0xd408f903d1105 0xd3c58083728157)) (q (w 0xc01a80090552 0x1132056c00919ee 0x2fe16685f51ac2 0x40f405580ad1101) (w 0xd408f80a70152 0x2ae0ef80088153 0x21941a78f8518cd 0x2ac26d84c319ee))) (w 0xd408f80030012 0x54c0a70152 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9335115477817383755828),(1,2031669),(2,2040039),(3,1491011),(4,1966133),(5,16644251744),(6,4612122919274128392221),(7,9408924963308493504552),(8,14631420108),(9,1843405),(10,140202699505868),(11,1153054009718054952),(12,15033171992),(13,9408924963312721362984),(14,6936804515419081547828),(16,382498484449146448328761608760517162713110),(17,153933305790469),(18,29139809804293),(19,1416241615949065270598138597366701498682195972),(20,14362001432),(21,1843253),(23,136903559970902),(24,62871669742819887916654734),(25,136901613223976),(26,5771796505),(28,255041945181172799619887079432),(29,76776087826070365180756065),(30,1182079707976090671398692096252127385317974041),(31,1974473),(32,1761333),(33,76775645018622205146882076),(35,1265580221278158914),(36,10920981455022487576612),(37,17047003262),(38,16710336536),(40,59488125375526724659727941389310025767),(41,1393940871747516498951741232880505886798684185),(42,16644644916),(43,56221839806623085169639464),(45,4665503919204469264050269549879337),(46,8377266591294229977744454587965481),(47,569519521387309359252769136775),(48,8892159396029125427240),(50,37782769222615993248432136),(52,1148550411231789246),(53,4665449439866409051975173288468505),(54,1012754948353606347544638758937),(55,170159794802585827623804659338196069621785),(57,9150404763524096270344),(58,11419141320610622822853817081557168210559556100121),(61,122060220710935),(62,1253429),(65,1416266117775047627491371833609860220050440217),(66,792724804889280552),(67,37271146594432221930937914804191378754900679106585),(68,79723788034088),(69,37782879934619927488020502),(70,4503130735267066748876503308894237),(71,628948502212721891329805197374),(72,628943060570866151695617171481),(73,572004985123282969),(74,100615448477828),(75,4665508860988294822290912568746009),(76,4686022490508124348489),(77,1751958533391704108),(78,77078208564432394015645737),(79,7379382251952721133609),(80,554628270981872155311602868246),(81,614066621905435571060833394737),(82,1000311169082473475808432742440),(83,1008876139210776601),(84,9445741840229233762329),(87,34155991790804700014239823),(89,15503237160),(90,508966138500743216),(94,58488567393068270474153901433129812012),(95,9445881516150052397232),(96,3657474676673783328104095730006725926293356560),(97,4169428065508529610774),(99,560806112347872026632378566714546637357097),(104,9335173999871111905332),(105,31133418946813199529615377),(110,12483674284),(112,16710983776),(113,3579091739247999762454),(115,77380661434356518453936168),(117,337599989369199486082624728705217298833448),(118,3579091728798478155793),(119,132506184319048),(132,10000425012),(133,100615582687284),(135,10268876852),(136,10000310324),(137,828762948428464278),(147,25994340335139282386731012),(148,103366374359080),(149,983009018693486868737552490518),(150,49183545378065376905500901325257498645),(152,1139547611097170084),(154,968374535467466804),(156,136353871487108),(157,1117025214242963671),(158,828759099466383400),(159,999917328870793351),(161,968374534258720808),(169,1585335794821365789),(173,257522661221276441765161934865),(186,45640786829414907450171400),(191,8356667225514579981247368875286557),(194,2576128492271235292016912531398676),(200,2576128492271751832382222849450013),(202,139103053660188),(205,144295842370696158860698991028647724523542),(206,140754199961640),(208,9798992004),(211,468399103009685509),(213,1032530248960939395928740397060),(214,1315079681179164676),(215,32038858757267530294009860),(216,7342596866141290815528),(217,95118829854760),(218,11611185192),(219,57128534202866953104949288),(221,8892159396029125402664),(222,11611185204),(223,11073388584),(224,11074052148),(225,8539151965798574524923558423240729),(227,63473212966840620112853604467378290704),(228,9445818463005751959728),(232,16710811720),(234,3800358072196891090951),(235,21103644623548494313389134762993754137),(236,34155954870281757134102548),(238,100617059360808),(239,139654150996040),(240,127005338427432),(241,100616522227752),(243,127004801294376),(245,614078710388724330175499346012),(247,9408924972108479905833),(248,1153061708447277239),(249,1035923583015108649),(250,1035927981531652230),(253,563009331210412054),(254,9150657026126594252839),(255,140200551833772),(256,9187559517083812266036),(258,70619923072274548569651967543614971912),(259,20771297044927172590965619626489356310),(263,828762946682650664),(264,6789194543930004275240),(265,828759099600830504),(266,1116994424628510761),(267,828753601908244520),(268,15033639008),(270,1139548160853287132),(271,940872212921228005448501182523),(273,140204713058492),(274,18611342099260499994968271632409772081),(275,122112945239815046927032358),(278,1148536114761842854),(280,1855545175393943625),(281,1761304),(283,695760690085319935588718723138),(285,4685981958111478079561),(286,139100905914420),(291,328789163828781078),(292,38387564200849228897525801),(293,15385070972624821321740),(294,138555176222744),(296,9408920468511067398319),(298,6004048859929242402610869812142088),(302,15905955972),(307,4685981958111276752969),(310,309518861884355306962676776968),(312,12819341489),(315,8032705750616561405198825123553346),(317,1148549861341847756),(318,172884213733461341704850207277022378893337),(319,2576128482901691178553171251347460),(321,255044968012293734397047545864),(323,5192893616968319584908098972024982),(327,69521425950597087591841926),(331,3568500366627193245553119452602600813567819780),(332,9150665977803129298985),(333,132503030849576),(336,132503030833192),(338,132503030603816),(339,1153061709118447799),(343,37782510828574175773532168),(345,9335115471768526487716),(346,1085494518957334568),(347,12282388532),(348,12550823988),(349,12013690932),(353,140754602909879),(354,69827176415294),(358,14631420101),(361,124825391327875845083963430),(363,314470925970277389025424105497),(364,4132561606655657492524),(365,103916265185332),(367,623991299749632836744430034969),(368,1022576859423557065249462099972),(369,1144041309213286452),(370,828760198978109492),(371,846774597487591476),(372,846777896022474804),(375,8377402720568368475406257415856166),(376,15237402456538739040278),(377,1080988165181849652),(381,20771337624602265345131650651827388436),(383,4685936918815998287934),(390,101717107744820),(391,136901614297140),(393,136901614297128),(395,101715093651496),(396,1393940870750534649933390426936913484734210070),(399,833265996822650921),(400,140202162569366),(402,124257967702056),(403,16644759648),(404,1080944184649654312),(406,4685936917166730846270),(409,138551150084251),(411,33853944744784538091667500),(412,572010484828921878),(413,14161658060),(414,487305120910400206264725352912827751809070),(416,11419163621355655159412665086562149398967568449542),(417,139100906020916),(418,139100905906228),(419,3579091728798478139409),(429,3837359664329499680776),(433,1153061707238981804),(434,1139543211708629196),(435,508946892818948116),(438,9408920468511067455663),(439,77077876509571710413684926),(440,252565762797351157964002607108),(446,75567051060247575357587496),(448,188022797295683),(451,1720550988039823407),(452,4685791280266009529418188837019673),(453,1148544913740521607),(454,9445881516150320775340),(459,101717106917416),(460,42374213537564627163338301114913308713),(461,68725987065947),(464,479164098140114835557433659434000065962004),(468,109411407282228),(473,3837386685925652897799),(474,126041880835038178823282724),(475,1860056473280561207),(476,1148557008301686989),(477,876646),(478,4612122919274464075846),(480,132506655056079),(485,1035941177416278150),(486,132503634845736),(487,16174915748),(491,9408924972109753909288),(495,99143871166973854233985028),(496,1017933926738911284),(499,139103053660364),(500,1873566170973192221),(501,983009018693486864887382687748),(503,12819292332),(504,170158797820741757707687475583432677031944),(505,4549793044062015217859128601297031881289695236),(506,15053020595190753755202),(507,569519521387264314459261501481),(508,792724803009544232),(510,69521425910061392343842976),(511,990911779219030164),(512,132501352284184),(513,911162256478245238453016535081),(514,2576128492271936299822959005212692),(518,114860939934234693262360653),(523,108211478896886720404004943),(524,762591013431397966705764540422),(525,4685981954811802279998),(527,69827377741886),(528,4685936918815461417022),(530,1265581320588156950),(531,15938558894019246301263),(532,12349120564),(535,1148557009912315956),(537,9408979020802640289975),(538,9445872508950931685428),(539,17114325164),(545,1153061709319749852),(546,9445881516150320717996),(547,132503634845841),(550,1153061708514320556),(552,1148557009375387700),(553,140204713025727),(554,896320791733747847),(561,5192928284423590695684342276554800),(562,16710942748),(566,69520023849412203543560232),(568,2271892347914856037619194541916176),(590,1148554810352066750),(594,1139508573870653492),(609,138555176222792),(616,31433842382078812268707848),(625,548888),(626,1121499673590530100),(628,828762946817654836),(630,1121496923536261172),(640,103365100068916),(653,136354543149262),(670,140754199961652),(671,136354543165644),(672,1134989028707237940),(696,1139543212379816142),(727,89464532510094128935411720),(728,886468435344661454830715985993),(729,314474552969101674194794111049),(730,53332622934064),(736,1639371844329504812),(747,1135039063399170220),(757,13503584177088541343790),(760,154489773064237),(768,140204511453359),(769,1080995317645164718),(771,1144045712428351662),(773,3547417),(775,828762948495392820),(777,1022418281489924148),(786,1121500773102043188),(804,69826370789398),(812,563003285842878534),(819,1711436585461579821),(832,124830113842983000930181145),(842,77380587570808036647272500),(847,1279107512498626572),(849,3959873558),(854,77380587498732847335899188),(857,1148542163887808564),(874,3481897),(875,4612194978516494000157),(876,12618144956902162448454),(877,34155954870293305093595158),(879,1139542110049198132),(880,1823994134176776196),(884,572025878663102551),(885,89464679944432381115809817),(887,3579091736498750930966),(895,1121500773101920308),(898,120960708673669),(899,508960090515644457),(909,3514649),(917,828760198978150452),(918,3547421),(927,828762947757178932),(931,3547433),(932,14352044320389790793794),(936,1819512527466643500),(938,14942340130748496445506),(940,14967038149),(941,31435023117833409453522952),(962,3547457),(965,1040453574143393927),(968,29319919473868719998050326),(973,3481929),(977,2576128492271973256361501207535641),(978,14610298737421724516418),(987,1544804499565822014),(989,3514711),(993,38387896273771601955577897),(1007,973058653721318497156032217154),(1008,139103388934196),(1022,101167016222772),(1025,9408956470915042017332),(1027,1030000268750879038627995918358),(1028,136354073264332),(1029,1116993323170717828),(1038,38388006895679900456771609),(1049,129757539770420),(1061,10331005444217588883464),(1068,4686035998007800291353),(1076,1148557009911996468),(1079,138553499295951),(1094,14942159953224739758086),(1098,29319661214948087363190792),(1100,9408979015306290380975),(1110,132506319167540),(1111,126457260597391),(1114,12618036865012607426579),(1120,1711436586065436741),(1129,103366442385460),(1132,132506654711860),(1137,882806693041438772),(1138,391851654649405462),(1139,563003286044172317),(1142,115758705980227952252215369),(1143,4685909891718528278553),(1145,508960090381426750),(1146,1148554259388358860),(1147,108202919607636519910301769),(1148,423386195674996755),(1154,38387232159432809294143496),(1166,792320012448531250890679009321),(1167,1253462),(1168,1139543212849635536),(1169,31435650392705809278074888),(1171,968389374981496855),(1173,136349240836228),(1175,1153061709319749822),(1182,628928550730809070446285496345),(1190,15503646772),(1197,34155733486834873408847880),(1203,38388006967746292936679472),(1209,1148555906038005812),(1213,15385147560757058314260),(1226,2892057),(1229,1720444885033271358),(1231,3468379737509561810964),(1232,3468379737509561810952),(1233,3383639),(1234,2810185),(1235,255044061059611549399232200712),(1236,3383607),(1237,2287643984011888607240),(1239,3416445),(1241,15167946885),(1242,130857387319462),(1243,1261055728110739476),(1247,3210102802479491235860),(1250,103367843486942513972305945),(1252,132504305901620),(1254,3383679),(1259,1148557009912430812),(1260,38387564200843729929707537),(1262,1253448),(1263,589848),(1267,563012083076792361),(1273,12654934865557425012774),(1276,1148519072331612310),(1279,3514721),(1285,1153061709319864508),(1286,7674566190327542120583),(1287,1139547607271456840),(1288,140204712927420),(1289,1992356458997280194564),(1294,2292184663154700393794777030926374),(1299,69827377725495),(1300,262470492037476332793191841836),(1307,436900846270660656),(1311,31435023117833409453539336),(1314,124825428261900238379884582),(1316,140204713124024),(1319,3383655),(1320,1720444883154198590),(1321,999917328870719671),(1327,4686036006804967112752),(1331,14093884496543895789647),(1339,2621617),(1342,1121498015665127448),(1347,69827377725502),(1349,2629929),(1358,4612235508163019161636),(1361,16710893596),(1366,99135717629532080812924953),(1369,31435650392705809278091272),(1381,563017030140919888),(1391,563003285104361501),(1396,139103389196452),(1401,144295842390971137499199812168315419279364),(1403,1585335794821341257),(1408,1148557009912471759),(1409,16912982191),(1411,968389382498730167),(1412,563009333559525456),(1413,855785096552194183),(1414,53332622934078),(1415,563017030140674077),(1416,8377090783555639134359324038250583),(1418,1585329197751697481),(1421,139654687866976),(1422,1787965337157812228),(1423,69825297047590),(1424,34088551759894),(1429,68727664902206),(1432,138555176222816),(1434,15089828501747556081668),(1437,136901412061238),(1438,554660008236449400930075508872),(1439,900759511449673749),(1446,34155733401252737667211269),(1448,34155733401264832295256072),(1455,1589839394112970772),(1459,1261030437598470149),(1464,99136086609449551411879961),(1465,3547445),(1467,9298240004068944093348),(1468,1117010917370028164),(1473,436896997912944662),(1475,9371594577066536345673),(1476,1819630179841818665),(1481,1157562001888608368),(1482,508946892818948118),(1485,7748194942240954539450896461873196),(1488,120960373129349),(1491,1860056471401062438),(1495,1139548159443697837),(1499,3579082725447514095624),(1501,139103388934308),(1502,139104865722574),(1504,15680241429891399680048),(1510,1261038134985170951),(1511,3449113),(1514,279249566853939220),(1519,819684822552354837),(1523,21475762217),(1526,8486511133005321936967),(1527,1002816059322052934992117514246),(1528,127008760733831),(1543,828762948696850495),(1544,8191183131675536392342),(1554,136901412257846),(1558,29059702832),(1559,138004548583588),(1563,986406527840714899),(1565,1396149973036507155),(1566,1585336894333083677),(1570,3800421132487614603289),(1571,13221855373),(1572,108202698242201285109932073),(1574,136354408882380),(1577,1261048030589820950),(1578,25503432811),(1582,391843407707971604),(1589,1148557009912447198),(1590,8032705751221024315005589015511069),(1591,168797668150216573936684183442075429158916),(1593,210015244607582),(1595,139104396042404),(1596,120960709066900),(1601,19949194611138482535448580),(1604,1711436584051941421),(1609,968378385771675814),(1612,132506319429828),(1613,1819512527466668073),(1616,981902380337037398),(1618,1148548762098712766),(1621,8782753830911025701930268279209992),(1622,2302014),(1624,34086538346504),(1630,1153060609002537147),(1631,4169459609948582821929),(1633,8296352310013454361379438493581316),(1637,122408425186410819356295234),(1638,119688342092277903713206338),(1640,31433842382079911780335624),(1641,1148557009912316094),(1642,2292169806060729590862042806558728),(1643,77078245336349749439611014),(1644,8855446076609772716231),(1645,1585335794821480477),(1650,1153061709319733421),(1659,140204713058509),(1666,4685968444013859700798),(1668,94569006997636),(1672,1747458235386396716),(1680,4685936918815998140441),(1681,3579091739247999860758),(1687,34156213156237184021954608),(1689,124809335308436),(1691,15839584420),(1692,140204444623032),(1695,436899746289098769),(1699,139104932995256),(1706,272378244514564324466885181462),(1711,563003285842878486),(1716,137454457340082),(1723,14647043593583743614985),(1724,1261055727171215367),(1725,1540300898059345987),(1726,1153061708514443439),(1727,136904230830152),(1728,15237906891035434999890),(1730,423386198627786759),(1731,16912687228),(1736,140204713058524),(1743,9408924972110023606472),(1744,139104396001444),(1749,1080990367828746281),(1750,1261048029516054545),(1751,38387195238940657974698025),(1752,14093884498192760496183),(1758,1135039063399170237),(1770,704536),(1771,136905304703000),(1774,71939609054679745840750600),(1779,1153061708514320559),(1784,131957436235919),(1789,34155991763780352061521928),(1804,1819630178432114729),(1814,1819524075560099884),(1816,309519165997544756919495245870),(1821,15237433991081509568537),(1823,1711436584052203597),(1835,25502392427),(1839,1000345016090395721732169203716),(1840,1387137825308483604),(1843,140203907670214),(1846,1139532215585579172),(1847,1711436584052170821),(1852,1013423728363749521),(1860,1819512527802261548),(1861,3468379728163981434902),(1873,1080990361453142057),(1874,68626588210671336022206808027711397910),(1882,1010196854899879905402200621122),(1884,1008906931979452512),(1886,1117002668414541833),(1889,136351724003460),(1893,428359293447726618612752400430),(1897,136349710737540),(1900,31435871731111196889497625),(1902,140204377366732),(1903,1157564207623282852),(1909,127008760971375),(1910,21475876919),(1917,4169292957517695074321),(1920,1148554259522642124),(1924,9408965508355027689662),(1926,631424986754742959875395158166),(1936,1135007721545826428),(1937,175930383720496),(1939,9445818464105330507949),(1940,508946891745165329),(1941,9187564017384837595190),(1944,262474421489161483201370275844),(1949,238710573406298120),(1951,1139543211977179300),(1955,1148540514217672758),(1956,29319919527919614859599897),(1960,1153061709319626942),(1970,31435871731111196889522201),(1971,1117019159009239113),(1975,973052910991602402545413726274),(1977,136905304703072),(1978,8892267504412428337297),(1981,792313664997628419433094897705),(1986,1148540514217820232),(1989,1585329197751574557),(1990,1585320400316342301),(1994,328789163828781076),(2014,1022421581367271574),(2016,1144014920800567422),(2018,58492522500080392986340521343871107101),(2027,21475205161),(2030,1382790498151249048521751127997607798269591556),(2034,1153054011597389873),(2036,446468079780826202061856857903898064109634),(2038,15089733919008555704326),(2046,53174799185892145231804649095668350982),(2049,1022571721747150195295640870967),(2053,122406432757867286043369478),(2059,876630),(2067,140754602909886),(2072,76473708756679523212951740),(2073,140203907670151),(2075,12618144960200965808201),(2077,123315119564631490473680962),(2088,1035942826683719814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2544077 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeac0298d5f0079 0x1c4b7897d12c6 0x1194001403d823e 0x20645b9841880a7) (w 0x3fb404382211cae 0xab4003805303aa 0x3f443a80fd006a 0x1401a803d18ba)) (q (w 0x3b2c1c640538006 0x2cfa043c5290a5e 0xc0298c5d09b6 0x14e05380a9006a) (w 0x240400381d710d5 0x23fc0018903000a 0xfc47d40a7806a 0x29e00480a70153))) (q (q (w 0x31ac22185f507cd 0x33dc7a380ab99ee 0x2448580a7121a 0x2bda053c0530006) (w 0x4741a0850d16be 0x9da056c2fb0232 0x1e0c5e789ff0256 0x2b2062c3750efe)) (q (w 0x2404003803517be 0x136c47d8903000a 0x1e3c1f940c98006 0x32e07f8fed028e) (w 0x324066c00d10d5 0x29c26d88fb0756 0xd402988ff1202 0x6740158003000a)))) (q (q (q (w 0x23bc59840538006 0x24c48040a79216 0x3260018035000a 0x35e1d5865904f9) (w 0x24c48188ff0152 0x1b0c36480a7000e 0xc01a800900a6 0xf40ef40938192)) (q (w 0x140498b93121a 0x14c36486bd0c12 0xf601a80090006 0x136c4a181d71101) (w 0x2cc44b68979125a 0x2402986c3000a 0xdf2049c003006a 0xc0c370864f003e))) (q (q (w 0x45408c801f814a 0x3614286834f0336 0x14c4374841f0736 0x1448d896512ae) (w 0x35ec5cd40a78626 0x1d7c11f89a3139a 0xaf40ee82cb01ba 0x45418183070556)) (q (w 0x71a06cc531133e 0x20941bd867b048a 0x1eec0458785135e 0x3b41ec87bd0f6a) (w 0x197c37784bd1342 0x14c420f83530756 0x6cc01b813c8117 0xdf425683cd01ba))))) (q (q (q (q (w 0x193c32a82bd03ba 0x22c08a8303060e 0x14341a780d901e6 0x1ba432c841f0a0a) (w 0x197c18986090a62 0xf404980a70756 0xc02980090d92 0x10545434037806a)) (q (w 0x1b843d280a51656 0x8dc0a780771aee 0x1de32f85350a6e 0xd4c052900b04d9) (w 0x1de03b832d06b2 0xcb4595903b150d 0x3fc7f686e1014a 0x45408c811d00ee))) (q (q (w 0xdc48b89590142 0x14c3648609014e 0xf418980350012 0xde049865f0006) (w 0x1403bc4db1271 0xdec53382248117 0x1ef43dd8785104a 0x3dc79886ef097a)) (q (w 0xe6c32f82fb01fe 0x107c1a986e90a1a 0x286487893b0a62 0x45408c811d003d) (w 0x136c49d890f0142 0xdc04583130c12 0xd3c0018009007a 0xd40498531083e)))) (q (q (q (w 0x14c36480371afe 0xdf200fc0090006 0xc0c7de864f1366 0x3141a7804b0626) (w 0x2e4c01e84db128a 0x1b244b1897d0c12 0x14c35e801f1262 0xde01a80030012)) (q (w 0x14144d983a31a65 0x6ec41e8dad008e 0x25f417d80f30096 0x3f0401b40479262) (w 0x25bc26d8945008e 0x18245c98963000a 0x1b2401e8313003e 0xd400180530d7a))) (q (q (w 0xc6407140378012 0x19644be8931006e 0x2e4c26d89450756 0x25bc36489630c12) (w 0x14c35e8005003e 0xde01a80030012 0x1f3439985bf0355 0x117c57b86e11612)) (q (w 0x2b41a080ff0a1a 0x19c030883c808f 0x25f449883f1068e 0xeac1de850d0096) (w 0x11c1de850d0196 0x196401b8119023a 0x25f426d89450756 0x2e4c498896312de)))))) (q (q (q (q (q (w 0x1b2401e8313003e 0xc00280530d7a 0x7e01a80090c12 0x240448180d70105) (w 0xf44003806b11de 0x3246228c24806f 0xd400f8005006e 0x22c00140378006)) (q (w 0x2469080a8807b 0xf601b803d006a 0xf4023c4d701dd 0xde0018009006e) (w 0xf600882cd1931 0x140048d3912dd 0x7c18f80370006 0x31147954053828a))) (q (q (w 0xdc001800900a6 0x51400f831f006a 0x18669c81de80a7 0x24029831f006e) (w 0xde0a2801f0006 0x14e07e87a30809 0x7c48d896510ee 0x1ae0018005006a)) (q (w 0x1ac049c4d712ad 0x24e2035c003000a 0x24002806b007e 0x7144f9406b8006) (w 0x191432383090db2 0x14c04140a18556 0x35ec4d28aac80a7 0x23b4639408386fe)))) (q (q (q (w 0x14a052c5ab0b5a 0x14c404180a501ae 0x10243aa40538b4a 0x1e6c3c18aad1712) (w 0x28fc0a687190e36 0x14d41d585a50102 0x9fc65840a78a6e 0x20407e8f95004a)) (q (w 0x2a455180028153 0x29c08c811d0153 0xd400f806b00a6 0x268408c80a8814f) (w 0x2041d580a71b0a 0xd400f806b00a6 0x16bc1a982d8814f 0x19ec46083871336))) (q (q (w 0x1e143a389af104a 0x12f43de87b50f76 0x197c1d585a5134e 0xc26b89168153) (w 0x2b407080a6815b 0xd4001801f00a6 0x94013405380d6 0x14c474588f90f46)) (q (w 0xc26d8870804f 0xd400f802700a6 0x1ae01f890e804f 0x1ac01384db1275) (w 0x11c001800900a6 0x9e001800900a6 0x1e3c3a4848f1985 0x1e6c45a83df0f12))))) (q (q (q (q (w 0x1c6422f84591346 0x940a7875b0e26 0xeac2d2808101fa 0x25b4157887680a7) (w 0x1274161801119ee 0x1af448d803706d6 0x14004802712de 0x1ae00f80810006)) (q (w 0x29e04082071341 0x9c4be80531105 0x2b601a806b003e 0x4c46c88b011cd9) (w 0x3cec02989790346 0x1ac0408009055e 0x2b40018035003e 0x3644580819480a7))) (q (q (w 0x31600180091102 0x1944d78c5507e9 0x2cd43c783df0f2e 0x1964053802506b6) (w 0x312012c0810cee 0x16941d5802500a6 0x2b401a801f00d6 0x4542948050804b)) (q (w 0x314c1c085890b1a 0x1e5430589a3149e 0x24c4556836b0f3e 0xeac012837f070a) (w 0x7c01a806b0b4a 0x24a012c027006e 0x1460128003000a 0x162408a8cab0fc9)))) (q (q (q (w 0x68c29485d91aaa 0x15bc1e786b10d5e 0xf4008864b0ca6 0x1af41b582c3093a) (w 0xeac0138b1b0b4a 0x7c01b808100a2 0xc0128009006a 0x2401381df003f)) (q (w 0x1bc4bd83e8804b 0x21c4487893b01fa 0x12740088cf71286 0xd4304836b0586) (w 0xdc01286bd09b6 0x9600f80090006 0xc004801f008d 0x137c42a401f804a))) (q (q (w 0xc00f8025800a 0x7c0268002804f 0x21840ce88490322 0xc27184df10ae) (w 0xd6020801f0052 0xc361801f0499 0x137c43040378012 0x146006883e809b)) (q (w 0x137c43080538a62 0xeac0018035006e 0x10400f8029004e 0x18cc15e8446806b) (w 0x71408a85d90612 0x293c16984bd0b62 0xbfc0bf834f1346 0x215c27185c5107e))))))) (q (q (q (q (q (q (w 0x34c41483ab0b4a 0x21546d788490a62 0x7c0208029000a 0xde00480030d86) (w 0x2c7406380db1cc1 0x141c3d2821f066e 0x1f2c33e867b081a 0x1ed44d18b73135e)) (q (w 0x12f403880790f7a 0x138c00486090152 0x17942f3865f0a62 0x7c01483ab0b66) (w 0x2a72035c5a50082 0x4940d4870b0fbe 0x87a037c4e31426 0x20343e580c7081a))) (q (q (w 0x124403781cf05a6 0x2430490370db2 0x197c6d7853109c6 0xeac2d985e50bce) (w 0x1694020801f0052 0xd4c4cd406f80d6 0x268c3dd80c7104a 0x14c4004860900de)) (q (w 0xa42d985e70cbe 0x1be2d28041003e 0x28436c834f0f6d 0x1ac08a806f0c8e) (w 0x36bc424803710be 0x215442b85a50756 0x14c401a8003000a 0x1f4020801f0052)))) (q (q (q (w 0xc00f804c806b 0x2c0400a4035806a 0x5635e8cf70156 0xbc201bc0030012) (w 0x2340d0404d9d4a 0x5cc0bd81610a22 0x409c281848b107e 0x2fc250864b0bea)) (q (w 0x15e431984a70746 0x6d42e483cf0afe 0x35f41b182a1002e 0xf4401b885f0a52) (w 0xd435e84df0aae 0x1440018009003e 0x941d5803710be 0xd426f80410052))) (q (q (w 0xa00bc003003e 0xd92012c009013a 0x33dc6c882230866 0x1f745b983b4806f) (w 0x1abc2ec88f70fca 0x192c328856f0346 0xb34008803d079e 0xa41b582c3093a)) (q (w 0xc35e8041003e 0x2401b885f0012 0x7c01288490b4a 0x5c001803509be) (w 0xe00f89df004e 0x7c001802b0031 0x1784299869a8007 0x5e3c581a08013))))) (q (q (q (q (w 0xf6a00fcd7718d9 0x9622f850d1cde 0x2c1a013c3c10ae1 0x14941f340298392) (w 0xd61f78c928057 0x368201bc50d1d69 0xc0df83170c26 0x8f46f3802a807b)) (q (w 0x10635c82231b22 0x25ac2ec81e11369 0x14c411d83571a0a 0x3b7c497405188ce) (w 0xd140df84371dba 0x8f402889890006 0x2604484800b0006 0x184c57489dd09be))) (q (q (w 0xf439f82e505d2 0xc08781bf062e 0xf62828b0c8017 0x1dec0fe863f1b01) (w 0x3bb458f82c50be6 0xc1ab8531047a 0x1a4c32e82c480a3 0x14c44b5803d00a2)) (q (w 0x27746d783570b8a 0x19c12a403d8016 0x62c52281570e7a 0xbfc1a78307038a) (w 0x1694085880b061a 0x25344b580d31076 0x2424028c0030a62 0x43c4ee84df007a)))) (q (q (q (w 0x28da01ec0030016 0x119c11d896b05c6 0x13744a089810522 0xf429886970016) (w 0x262201ec4df0006 0xc01e84df0082 0x61c4198ed28083 0x8f421b80b9194a)) (q (w 0xa642949031068a 0x62c26e89410aae 0x6bc024406b8006 0x1e143a383791fae) (w 0x1ac28285630fae 0x176441d80b50b72 0xe450e807900fe 0x169c4ba83ab039a))) (q (q (w 0x250400584670522 0x2424020898109ba 0x43c01e89891006 0x17ec19d40398006) (w 0x10dc06e836f0d66 0x8f48188baf0b9e 0x155c14c852906da 0x12600185730cd2)) (q (w 0x17ec3eb8c2d06dd 0x149401585631dba 0xe44b580490a0a 0x26044c4829108ce) (w 0x155c00584dd1282 0x137c48f8041007a 0xe626c82188017 0xf82005cd870016)))))) (q (q (q (q (q (w 0xc9416680dd0006 0x15cc46c83c1056a 0x125c1c4403d8006 0x40cc73380b307ae) (w 0x1ff479040418006 0x12600182b713f2 0x1ae0f38bf10109 0xaec28086831ad1)) (q (w 0x4240d0406f8006 0xe5c0a1820f0ffa 0x31da038c003056e 0xc2e280270002) (w 0xe8c3ac80168003 0x311c59e40178926 0x414404f81f304de 0x294c1fb805b08aa))) (q (q (w 0x50424983a30eb2 0xc15b803507de 0x1e62668986804f 0x1e9203ec4cd1281) (w 0x27fc5288f8d07d6 0x3d407d89cd179e 0x6143bd877f0f06 0x25ac210887f06ea)) (q (w 0x25d44c08357007a 0x132c03e8071000e 0x24244c084511312 0x1f60018071099a) (w 0x3ec287811b18dd 0x14b40c288f30c92 0x25d44b585db011e 0x21fc23383570836)))) (q (q (q (w 0x242403e86090d2e 0x8cc26684cb1282 0x1c603c8071000e 0x34dc192806f002d) (w 0x6fc24980710ae6 0x282a038c00300f2 0xc8203fc92f08a6 0x24ac02f82730362)) (q (w 0x1c1430086b50272 0x174434280dd086e 0x133426581bf0926 0x40c202fc0030cd2) (w 0x1fc02f857d094e 0x194c15c8ae904f6 0x1404304855705ce 0xc266807d037e))) (q (q (w 0x180c1398b3c80bf 0x22bc02c8cd907fa 0x173c12e84371e12 0x4fc1598baf0642) (w 0x154425584a90272 0x140402f81111256 0x155c0df84930016 0x1c44c486690c12)) (q (w 0x133403c823300fa 0x2cf202fc0030996 0xc84786828f00b2 0xfec62381390912) (w 0x2c1ff8c790e0a 0x1ad46f884cd0996 0x20ea03fc551086e 0x3ca449582110112))))) (q (q (q (q (w 0x3cc084811105b6 0x2ef436f827300fe 0x154421b86010d6a 0x6fc02f8345047a) (w 0x182426585571282 0x2624334823300fa 0xc03c84cd00e2 0x3741c5892a80bf)) (q (w 0x2cc3598bbb00de 0x262402f85731a6e 0x6fc03c849300e2 0x13341938003099a) (w 0x3bb4545812c80bf 0xd5c4d5887f030a 0x2044948975039a 0x169422889890466))) (q (q (w 0x250403c800112d6 0x1be001805f00aa 0x7cc0c7829d019d 0xfdc02d9051013e) (w 0x31340588b07027e 0xfbc25685250056 0x7045bc8027006a 0x124c00582e7094a)) (q (w 0x42ab805500be 0x1bc48482b700f2 0x3e3448e405b8006 0x1e0c3eb8427187a) (w 0x1c62d2871b0c16 0x9bc01586890051 0x8f40138035095a 0x53c07984a500b6)))) (q (q (q (w 0x242415b887f00e2 0x44c4896b00de 0x124c00585c508a2 0x204494897500f2) (w 0x2504119855700be 0x2472000c00300aa 0x34bc400850f0f0a 0x176c20185330a5a)) (q (w 0x119c2d382910492 0x32fc10287808053 0x253448483571e46 0x21fc014896b0ae6) (w 0xa44040892912ea 0x25044c084670b4e 0x3342014c00300aa 0x73466a8b51124e))) (q (q (w 0x119c2d382910102 0x4541cc84c680b7 0x7fc38382470a52 0x16c48482b7094a) (w 0x124c4b581d901e6 0x19a414880551282 0x1ec268405b8006 0xba400e81a3078e)) (q (w 0x94411e401d8006 0x14a41b380f3003a 0x2534484821519aa 0x119c014898900b6) (w 0x44c082910b4e 0x20403c800b0aae 0x8cc02f80551282 0x626683270006)))))))) (q (q (q (q (q (q (q (w 0x42414d80571255 0x83c3fe823d0686 0x260415b83970252 0x2504690823b1212) (w 0x7600181bf00aa 0x24244c086810461 0x744b5894d18ee 0x6fc02a89410a62)) (q (w 0x6fc79f401d8006 0x3b0c60840298006 0x4a40c687fd047a 0x14a448482b7072e) (w 0x276413382d71076 0x1544a0896b1ece 0xc29080291302 0x24ac2b48a0c80b7))) (q (q (w 0x6fc28086ad0652 0xc0c685210052 0x19240f08eea80bf 0x6fc684805f047a) (w 0x1f844a689090166 0x28a02fc0030ae6 0x2f54684892b016e 0x6fc02f80f30212)) (q (w 0x6342b987e10166 0x24241ab8efb1076 0x14840148981129a 0x47c00180551282) (w 0x257c02d894d1212 0x2544005885d003a 0x7600189870002 0x2c02a855709cd)))) (q (q (q (w 0x3ff2014c0030002 0xecc026877b0e26 0x47c4b58f670756 0x260478089091132) (w 0xee411e80e710fe 0x148450886bb1b22 0x744c4802912be 0x1544a0892912ea)) (q (w 0x44a8800b10ba 0x3f7200ec003130e 0x28fc29580fb009e 0xa0c0ec8b511bf6) (w 0x169c1ad84670756 0x17e4490404f8102 0x19ac34a82cd08ee 0x1b1c10e84350c9a))) (q (q (w 0xa44af85210b8a 0x2f9a014c003130e 0x25ac02dc1c30efe 0x169c1488929129a) (w 0x44a880730006 0x217402a89410102 0xa44c082910016 0x150200ec003003a)) (q (w 0x4a410781b703c6 0xc01981bf056e 0x71403382168053 0xeac02fced9147e) (w 0x260c26184670b42 0x25b4690898b1a72 0xcc0df8b31000a 0xa44858003023e))))) (q (q (q (q (w 0x2c42f8001005e 0x12ac4e44029803a 0x13a4039c11300df 0x268403cc1150c1e) (w 0xfc4a183ab0102 0x242c18785310052 0x25b4000802f1a42 0x2c42f8b31000a)) (q (w 0x1a5c01d8003003a 0xee00e8b310002 0x12203dc4c30039 0xbc03d82df061e) (w 0x14005885f0002 0xa60018029003a 0xa6014803b1315 0xee00180331a8d))) (q (q (w 0x216c024c23b13bd 0x292400c88610076 0x1442a803309ae 0x36bc53e407b8006) (w 0x1b0c26b865b0032 0x1ec00288550802 0x12442a407d8006 0x1f442d8049800a)) (q (w 0x135c00c800b005e 0x1f60008029003a 0x14143578ce5086d 0x119c50e84630bb2) (w 0x168c14889df0756 0x21240e6801510b6 0x218435b866910d2 0x215403d801900fa)))) (q (q (q (w 0x401780050016 0xc014801d09ae 0x8f413a81b68017 0x6fc15b81290402) (w 0x23ea03dc0030066 0x1f649c89371a42 0x1f2c00f407f800a 0x271408f89a31342)) (q (w 0x99c1d58971120e 0x7e29888f9000e 0x1f2c305802305c1 0x47c23385610fae) (w 0x10c00f890112d2 0x257200fc6970a62 0x1ec03f801f012e 0xcc01d842909b6))) (q (q (w 0x4017800b000a 0xc014801d09ae 0xc1a18cbc803f 0x115c223863a80ff) (w 0x311406982831062 0x109462940898102 0x14c40448901023e 0x255c62288fe8113)) (q (w 0x14f403e807f0112 0x142e2803f0d86 0x3f1203fc00309ae 0x2bc588877b0f96) (w 0x36ac49f890f1276 0x2cec18784db0086 0x34842988697000a 0x35fc00280770006)))))) (q (q (q (q (q (w 0x1c4425408989ae 0x241c1878043011b 0x99c6228083014a 0x1475183d10d2e) (w 0x23e00185310102 0x2040028ea319a9 0x2654425409388ce 0x24c480830f0ac2)) (q (w 0x14c4047896908ce 0x23e0018081000a 0x3ae4312836101a1 0x23fc15b830f0ffa) (w 0x2240478957188a 0x2c002801f00fe 0x7426b8001005e 0x25ba00fc0030052))) (q (q (w 0x544a2853d127a 0x1401f86c30076 0xcc50740158006 0x173c4eb403b8006) (w 0x334c7a88f850056 0x24fc35b80c3069e 0x5408f84db128a 0x21a447d402b8076)) (q (w 0xee00184db128a 0x1401d802b00ed 0x1684233805e8057 0x6fc0198a49130a) (w 0xeac00a811f188a 0x1ec486403b8006 0xc01984291492 0x1e7c305884a80bf)))) (q (q (q (w 0x26144868b71061e 0x21aa03bc0030102 0x1c4818907009e 0xec02f807710d2) (w 0x7c01583ab002a 0x401780290016 0x196a01dc003003a 0x23fc622804f8066)) (q (w 0xec4b186b710d2 0x2c00f802b09ae 0x74000802f0052 0xc027403b8006) (w 0x1e44294842e809f 0x119c480811f009e 0x255c4b486b710d2 0x54015803b12de))) (q (q (w 0xa426b800b003e 0x400e8005005e 0x22b41a540018006 0x336c43f400b8006) (w 0x14c46d8882513fe 0x217448f80390002 0x7615d8c36802b 0x6fc000867716ed)) (q (w 0x62c075401f8006 0xa54419883b1da6 0xd2c56f824f04b6 0x25044c0846710fe) (w 0xba410c82b90016 0x136418b872b0c26 0x43c0008677037e 0xbba005c00309ba))))) (q (q (q (q (w 0x7341ba877b1352 0x1fac7b78aca8053 0x400c62485eb0c7a 0x16941758007149e) (w 0x28a2015c3ab0cb2 0x20343ca8fd7004a 0xd541a8802b0ef6 0x3432c852f0052)) (q (w 0x16941d5887f0a22 0x18244ba82eb000e 0xc0e089b2804b 0x61c0aa89728057) (w 0x113c66b802b1da6 0x40cc0f78d9f0896 0x944b585731cce 0x250408782eb0002))) (q (q (w 0x137425782191312 0x2b7c43f40258006 0x944c0829108ce 0x13744a080010432) (w 0x540058dd509b2 0x140400b400b90ba 0xb9200ac01f064a 0x5200bc2bb0212)) (q (w 0x2c3c43f40158ae6 0x257c000865f06ae 0x624121869e804b 0xdd41bd834f1d12) (w 0xbe28887850e5a 0x10dc17383330311 0x17042bc823f0ca6 0x206457b867f0b72)))) (q (q (q (w 0x1fa4255802f0fae 0x131c5f788af0036 0x19dc08a81170236 0x25044ba82eb000e) (w 0x23d401e80550926 0x144400581bf079e 0xc000898110fe 0x7d458185008037)) (q (w 0x4e426380631256 0x124c1758677001e 0x6fc1e788f5007a 0xfe2007c0030002) (w 0xc0338ebd054a 0xbc00d814c805f 0x2c02a8981001e 0xd5416c400f8006))) (q (q (w 0x19fc1ba8af706a2 0x17c44d787830fae 0x3c38a871b0c16 0x2504000887f0a22) (w 0x944c4800300aa 0x6fc00a400f92be 0x14440f540158006 0x547b3896b10fe)) (q (w 0x250400780010c12 0x1324001895f00aa 0x17c4514400f92a2 0x74c017814d00ca) (w 0xbac0038ed9038a 0x2e0c6af86a312ea 0x564a083ab023e 0x1e144d78c89052d))))))) (q (q (q (q (q (q (w 0x54c56f87d70f9a 0x8c0a483d901ea 0x1a8c1758007029a 0x19fa00dc511023e) (w 0x17c44d787d7017a 0x5400d87150c16 0x1044b5887f0a22 0x25d417580071302)) (q (w 0x357c42c8989095e 0x3c08f80011706 0x257c02a89410016 0x2bdc7f440158006) (w 0x14a402687950f96 0x3d9c4b583ab0db6 0x119c4ba82eb000e 0x94c035892a8037))) (q (q (w 0xc9421185d70a02 0x15cc69b80b3003e 0x5430486d10036 0x433b88591312) (w 0x3c08f8941037e 0xc4af800b00aa 0x5e0018016802b 0xd3c1ab80691311)) (q (w 0xeac08f88e48037 0x2c02a800f1282 0x540df83cf0036 0x47c0fd40238006) (w 0x8c4b58d370b72 0x6fc00083cf0036 0xc00a800b001e 0x293c19e867a802b)))) (q (q (q (w 0x1c4c31f8643091e 0xbac00389b7137e 0x6e1d5811f0d46 0x199c2de81670495) (w 0x1ccc3a881ad051a 0x26bc00d80fb111a 0x3b640e9887f100e 0x3d9c4b583b30756)) (q (w 0x25044ba82eb000e 0x54351898100aa 0x2c007811f0002 0x17645e0401b8006) (w 0x167438c846b052a 0xca402c814d1076 0xbcc0f3808500ce 0x108c2eb850104a6))) (q (q (w 0x34dc00f83250b72 0x433b801b0ae6 0x15408f8941037e 0x544c0800f0016) (w 0x2bdc665400f8006 0x26a45d389ff044e 0x53c096873d0e8a 0x16944828cad1356)) (q (w 0x2041758007039a 0x386200ac00306ae 0x1c3bd871317de 0x6e08d811705d6) (w 0x19bc4b9810902c9 0x62400d805d0ce2 0xe944578029069e 0x16942c081150642))))) (q (q (q (q (w 0x344200dc0030aa2 0x1f5c04d867f15ee 0x1c5430585f1135e 0x262400d814d1356) (w 0x5141758a27042a 0x14444a0808112ea 0x2c43f8001039a 0x6e001800f00aa)) (q (w 0xb444687471cbd 0x2edc49187d7075e 0x6c2338b151bf6 0xbac00381cd0b4a) (w 0x15400789410102 0x21fc00085110016 0x151c35a401b8006 0x4ec2f781ef0cde))) (q (q (w 0xea400e81a0803f 0x152409c878b098e 0x15cc249813b0056 0x241b8401d8006) (w 0x3ec30589cd179a 0x256c3eb87cb01ea 0x26042d38b151bf6 0xbac003865f003a)) (q (w 0x15400789410102 0x21fc00085110016 0xc4a8801b12d6 0x53408a83208013) (w 0x37ec3eb83a50c16 0x7c4c085a7162a 0x6c4b580091312 0x20417580010a22)))) (q (q (q (w 0x2c00780551282 0xc9c001895110fe 0x17641db400992a2 0x47c0a68ddd0e26) (w 0x25ac040865f06ae 0x1544a0800f188a 0xc000800b0012 0xea44b98cd68037)) (q (w 0x40cc73381ef042a 0x514175801b1312 0x24622896b095e 0x1544a0800f0016) (w 0x2e544c0401b8006 0x2504004811f0036 0xc005800f00aa 0xc08781348013))) (q (q (w 0x35e457983a08017 0x3e66d8f8b16ce 0x84c10b82711615 0x6e00181e3072e) (w 0x83c02a80511281 0x2c4a88989061a 0x24484810f1006 0x136400c400b8006)) (q (w 0x24aa005c85d0016 0x4a400b87fd0036 0x242415b81bf072e 0x181a00ec0030012) (w 0x17241518f27050e 0xadc4a681f3006a 0x9e431c401f8006 0x7c115829d006a)))))) (q (q (q (q (q (w 0x1141d78ab308ae 0x20ec07a8127022a 0x34fc0a78b6718a6 0x1b2c43f851100e2) (w 0x24a44ba86770d2e 0x742d28081056e 0x124c4a6896b1282 0x13244af80550016)) (q (w 0x4004890912a2 0x9c63c401f8006 0xea40f9886f0456 0x8b419084550796) (w 0x433b814106d6 0x51415b894d00aa 0x2448484c90016 0x260400f89890006))) (q (q (w 0x262200fc951003a 0xa44368896703e2 0x433b801f0c12 0x25344b58941003a) (w 0x24244a884c912be 0x7e00180550012 0x17c44d783370cfd 0x21fc288806d0e2a)) (q (w 0x19641fa87a50c12 0x25d449483ab00ca 0x25ac2d2800106b6 0x2c00e8081129a) (w 0x242402a8941003e 0x28fa011c0030012 0x7642338b4d166a 0xfd401189810522)))) (q (q (q (w 0x432c835b00ca 0x1694040892912ea 0x7c1d5800b003a 0x25344b580551282) (w 0x8e00180091212 0x56a012c1631011 0x39e401240278b4a 0x9629f818d0306)) (q (w 0x11c44d785131c7d 0x28fc38a85370a6a 0x372015c14d1342 0x27a012c3ef004a) (w 0x35428d833b1742 0xc412c80b70176 0x940de82a305ce 0xadc02a80131eea))) (q (q (w 0x2c0a280091212 0x4e001818d090e 0x105c06083911559 0x293c3cd86e1206e) (w 0x1c641a98c9b1346 0x32c47ca875b0e26 0x47400980f3029e 0x20ec01581150232)) (q (w 0x25d4000887f004e 0x742d280811252 0x250400f83ab0016 0x24244a6896b00aa) (w 0x1824011895f0012 0xe7403440138006 0x1724153836b185e 0x15143608445037a))))) (q (q (q (q (w 0x2448480131312 0x4e001802312be 0x4c4c0829100b5 0x250400e85a51252) (w 0x24484894d12d6 0xc0058055003e 0x542d587c28013 0x22005c65f0b4a)) (q (w 0xebc6414013899a 0x2d4456f8cd1169a 0x15a00ac46703b2 0x13c2bc82b90c5a) (w 0x32c4079861305ca 0x30ec57b8ccd1aee 0x1dec3c189a913fe 0x197c1ab82c506ea))) (q (q (w 0x44a58d3912aa 0xcc00b84290342 0x7600181bf0012 0x184c1ce8dbd0af1) (w 0xc000867711c6 0x2b7c140846c803f 0x119c43980239606 0xcc469801d129e)) (q (w 0x140008677037e 0x251c0e888fd000e 0x3754009800909ae 0x115c491401d8006) (w 0x2724151838f0c76 0x16d2012c0030b92 0x14a424185c71fca 0x11341c690271942)))) (q (q (q (w 0x34fc41a8025086e 0x435e88730a22 0x2400289490b4a 0x253c14880148057) (w 0x169400589550056 0x251c00e81cd0102 0x23f44a481d109ae 0x2400280010026)) (q (w 0x2e0018dd5000e 0x1442a835705fd 0x6426f84db109e 0x20fa009c00909ae) (w 0x34e442d84670046 0x213c00c801310c2 0x1400086771092 0x234c26d84df0016))) (q (q (w 0x2426b8033037e 0x2fb447240138006 0x47c1ab833900fa 0xa945c38ade802b) (w 0x220c581846d0502 0x19dc69c806112c6 0x135c46980050002 0xc0048033037e)) (q (w 0x11b43c18a76803b 0x3cc0a48b030e36 0x47c00a801d003e 0x2c00280010cee) (w 0x234c26b801309b6 0xc0048033037e 0xeac29880cc802b 0xc942b780748047))))))))) (q (q (q (q (q (q (w 0x12ac2d0846710d6 0x8c00e801f120e 0x240447d88ff0756 0x234c26b8013002a) (w 0x40df803309b6 0x24002800b000e 0x73459040138006 0x36bc00c4015823e)) (q (w 0x255a00ec9df10aa 0x7200fc07d188a 0x2400284df09ae 0x7a00ec0130016) (w 0x7440e84d709b6 0x24002800106ae 0x20fa00ec0130016 0xb344e4401f8dae))) (q (q (w 0xd3c1c6849d204e 0x20fc00680290a52 0x7443083ab0d7a 0x169400084d70032) (w 0x14009885513be 0xc005800909be 0x8c00f8dd68047 0x137c26b89df0032)) (q (w 0x6600980090002 0x101c04388e71e91 0x144424e90270022 0x54438834f06aa) (w 0x11c49d8d5f0d46 0x47c0038001188a 0x6401f80910d7a 0x140058013003a)))) (q (q (q (w 0x2bdc7bd40118012 0x1c6c30587830fae 0x20444a814d1abe 0x441dd808b12ae) (w 0x14003800109ae 0x6408f80130012 0x1dec5f340118016 0x2d200ac1cd1c76)) (q (w 0x38c400a89e70ab2 0x1a8c0618d5f06aa 0x24dc7b282910762 0x135c26d8dab127e) (w 0x140038001188a 0x6408f80130012 0x24e200ac0110016 0x25a414884db048e))) (q (q (w 0x6408f8011002a 0x4c00480050016 0x4426f88488023 0x69c71640158012) (w 0x1d541fa8b35058a 0x26432c80651342 0x16941d580810a62 0x1c61280198cbe)) (q (w 0x7600289011206 0x20c46be802506c5 0x144400680270a52 0x135c35e88ff10d6) (w 0xeac2d2801d121a 0x401f88fb0102 0x2404009800b000e 0x5400480050022))))) (q (q (q (q (w 0x28fc59a8036801b 0x119c1ad8ab3169a 0xa4404083ab03b2 0x1c0008b3b0b46) (w 0x240448180130016 0x241c00a8009000a 0x446128011001a 0x136c00440078012)) (q (w 0x21841d580528017 0x46ea840110aa 0xc3c69c84df000a 0x3600180070012) (w 0x4a400b801b0341 0xc3c15b87fd037e 0x21ca008c0030012 0x25544a48081011a))) (q (q (w 0xc4899017126a 0x348c08a86248027 0xb1428888e7069e 0x18432f853110e2) (w 0x1334008800d0026 0x1c187803f1a72 0xc0008009000a 0x20c0528018802b)) (q (w 0x1ca00bc5a50a62 0x13942768fc11606 0x19dc00a80170096 0x1334008800d0026) (w 0xadc3fe803f1a72 0x240028007061e 0x8200ac0030002 0x357c629879108be)))) (q (q (q (w 0x24e44b780790a62 0x3400980151236 0xfc30480050002 0x4418784cd1a72) (w 0x3600180070012 0x5d2009c6ff0341 0x3cc27684e90346 0x25244a7829103b2)) (q (w 0x2040028dab099a 0xc3c006800b03a2 0x1c6ea80110012 0x27fc00740158006) (w 0x2f9c3bf8783179e 0x243c49f893b10e2 0x4dc009400f909e 0xc3c15b836b13f2))) (q (q (w 0x3c00840138006 0x137c006800b002a 0x3e00080070012 0x216c024801310c1) (w 0x3400a82b70ffa 0x1c00484df061e 0x4c4c240198006 0x5e0028969002e)) (q (w 0x119c56f80130085 0x3c00c80170522 0x4415b87fd0002 0x340058015000a) (w 0xc0048007061e 0x13a403783ee801b 0x1ff426b8eb90c4a 0x1c004830f056e)))))) (q (q (q (w 0x1892007c003001a 0x297c1a786ff012a 0x1449c8945002b 0x5443040178006) (w 0x16001800510aa 0x1bac1bc81c5181d 0x1c6438d86d50f06 0x5c00280811096)) (q (w 0xadc3fe8f730522 0x34007830f0016 0x44000800909be 0x1ff40098003000e) (w 0x24003830f056e 0x6 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h15 h16 h28 h30 h32 h44 h58 h59 h64 h78 h79 h106 h108 h114 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2544077 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3832,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1011 u28 28),(R u101 Z1896 101),Z2852⟩,⟨⟨Z161,(R Z3959 u78 78),Z161,Z161⟩,Z1182,Z2052,Z3187⟩,⟨⟨Z476,Z4058,Z476,Z476⟩,(R Z1389 u123 123),(R u101 Z2322 101),Z3395⟩,⟨⟨(R u79 Z772 79),(R Z4162 u60 60),(R u79 Z772 79),(R u79 Z772 79)⟩,(R u37 (R u1 Z1672 1) 37),Z2594,Z3617⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1048 21),(R u101 Z1936 101),Z2887⟩,⟨⟨Z247,Z3999,Z247,Z247⟩,Z1221,(R u108 (R u106 Z2145 106) 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z528,Z4092,Z528,Z528⟩,(R Z1442 u96 96),(R u106 Z2367 106),Z3446⟩,⟨(R u85 (R u65 Z875 65) 85),(R u114 Z1757 114),Z2653,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3920,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1077 21),Z1983,(R u57 Z2925 57)⟩,⟨⟨(R Z349 u69 69),Z4017,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1280 121),(R u108 Z2201 108),Z3298⟩,⟨⟨(R u79 Z557 79),(R Z4111 u60 60),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1496,Z2416,Z3510⟩,⟨(R u114 Z929 114),Z1808,(R Z2776 u50 50),Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3939,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),Z2023,(R u57 Z3111 57)⟩,⟨⟨Z429,Z4037,Z429,Z429⟩,(R Z1336 u122 122),(R u108 Z2266 108),Z3325⟩,⟨⟨(R u79 Z657 79),Z4139,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u79 Z1591 79),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3564⟩,⟨Z969,(R Z1843 u44 44),Z2814,Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1016,(R u37 Z1906 37),Z2859⟩,⟨⟨Z173,Z3983,Z173,Z173⟩,(R u32 Z1193 32),Z2058,Z3200⟩,⟨⟨(R u106 Z495 106),(R Z4062 u60 60),(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1393 u123 123),Z2333,Z3417⟩,⟨⟨(R u79 Z776 79),(R Z4166 u60 60),(R u79 Z776 79),(R u79 Z776 79)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2615 u59 59),Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3895,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1940 101),Z2894⟩,⟨⟨Z286,Z4005,Z286,Z286⟩,(R Z1230 u96 96),(R u108 (R u106 Z2156 106) 108),Z3246⟩,⟨⟨(R u79 Z539 79),(R Z4097 u60 60),(R u79 Z539 79),(R u79 Z539 79)⟩,(R u21 Z1458 21),Z2382,Z3454⟩,⟨Z897,Z1771,(R u37 (R u21 Z2710 21) 37),Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3924,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1086 21),(R u101 Z1988 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z379 u16 16),Z4022,(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u108 (R u106 Z2250 106) 108),Z3307⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4126,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R (R Z1549 u78 78) u96 96),(R u79 Z2421 79),Z3517⟩,⟨Z943,Z1813,(R u114 Z2792 114),Z3756⟩⟩,⟨⟨⟨Z146,(R Z3944 u78 78),Z146,Z146⟩,(R u21 Z1142 21),Z2029,(R u121 Z3132 121)⟩,⟨⟨(R u65 Z443 65),Z4043,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1340 u122 122),Z2276,Z3331⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4150,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z1597,(R u108 Z2478 108),Z3572⟩,⟨Z980,(R u108 Z1849 108),Z2829,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1036,(R u37 Z1910 37),Z2872⟩,⟨⟨Z178,Z3989,Z178,Z178⟩,(R u32 Z1200 32),(R u57 Z2080 57),(R Z3207 u122 122)⟩,⟨⟨(R u106 Z505 106),Z4080,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1428,Z2345,Z3428⟩,⟨Z830,Z1725,(R Z2620 u59 59),Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3902,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R u37 Z1959 37),(R Z2906 u116 116)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4009,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u57 Z1245 57),Z2181,(R Z3260 u123 123)⟩,⟨⟨(R u79 Z545 79),Z4101,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u85 Z1478 85),Z2388,Z3491⟩,⟨Z920,Z1782,(R u101 (R u85 Z2736 85) 101),Z3689⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3930,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1105 85),(R u101 Z1998 101),(R u121 Z2942 121)⟩,⟨⟨Z403,Z4028,Z403,Z403⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u108 Z2255 108),(R Z3316 u96 96)⟩,⟨⟨(R u108 Z601 108),(R Z4130 u60 60),(R u108 Z601 108),(R u108 Z601 108)⟩,(R u32 Z1554 32),(R u79 Z2427 79),Z3524⟩,⟨Z953,Z1818,(R u114 Z2797 114),Z3761⟩⟩,⟨⟨⟨Z151,(R Z3949 u78 78),Z151,Z151⟩,(R u85 Z1157 85),Z2035,(R u121 Z3144 121)⟩,⟨⟨Z455,(R Z4047 u60 60),Z455,Z455⟩,(R (R Z1364 u28 28) u59 59),(R u37 Z2291 37),Z3339⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4154,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R Z2511 u50 50),Z3578⟩,⟨Z984,(R u37 Z1873 37),Z2838,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1040 u116 116),(R u101 Z1932 101),(R Z2881 u64 64)⟩,⟨⟨Z184,Z3993,Z184,Z184⟩,Z1214,(R u121 Z2102 121),Z3231⟩,⟨⟨Z516,Z4086,Z516,Z516⟩,Z1435,(R Z2354 u42 42),Z3436⟩,⟨(R u21 (R u1 Z849 1) 21),(R u106 Z1753 106),(R (R Z2642 u116 116) u123 123),Z3654⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3914,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1069 85),(R u37 Z1970 37),(R Z2910 u116 116)⟩,⟨⟨(R u79 Z334 79),Z4013,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1268 121),(R (R Z2193 u44 44) u59 59),Z3292⟩,⟨⟨(R u79 Z551 79),Z4107,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u85 Z1487 85),(R Z2406 u15 15),Z3505⟩,⟨(R u114 Z924 114),Z1797,Z2753,Z3721⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3935,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1110 85),Z2016,(R u108 Z3097 108)⟩,⟨⟨(R u1 Z408 1),Z4032,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1325,(R u108 (R u106 Z2262 106) 108),Z3320⟩,⟨⟨Z618,Z4135,Z618,Z618⟩,(R u32 Z1562 32),Z2437,Z3546⟩,⟨Z959,Z1837,Z2806,Z3773⟩⟩,⟨⟨⟨Z157,(R Z3955 u78 78),Z157,Z157⟩,(R u85 Z1168 85),Z2046,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z465,Z4052,Z465,Z465⟩,Z1369,(R u101 Z2307 101),Z3372⟩,⟨⟨(R u79 Z761 79),Z4158,(R u79 Z761 79),(R u79 Z761 79)⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3613⟩,⟨Z990,(R u101 Z1890 101),Z2842,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1013 u28 28),(R u101 Z1898 101),Z2855⟩,⟨⟨Z162,(R Z3960 u78 78),Z162,Z162⟩,(R u32 Z1187 32),Z2053,Z3193⟩,⟨⟨(R Z481 u42 42),Z4059,(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1390 u123 123),Z2325,Z3399⟩,⟨⟨(R u79 Z773 79),Z4163,(R u79 Z773 79),(R u79 Z773 79)⟩,(R u37 (R u1 Z1677 1) 37),Z2601,Z3618⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1049 21),(R u101 Z1937 101),Z2888⟩,⟨⟨Z264,Z4000,Z264,Z264⟩,Z1224,(R u108 (R u106 Z2147 106) 108),Z3239⟩,⟨⟨Z532,Z4093,Z532,Z532⟩,(R Z1445 u96 96),Z2369,Z3447⟩,⟨Z883,(R u114 (R u106 Z1758 106) 114),Z2654,Z3663⟩⟩,⟨⟨⟨Z87,Z3921,Z87,Z87⟩,(R u21 Z1079 21),(R u101 Z1985 101),(R u57 Z2926 57)⟩,⟨⟨Z353,Z4018,Z353,Z353⟩,Z1282,(R u108 Z2205 108),Z3301⟩,⟨⟨Z558,Z4112,Z558,Z558⟩,Z1533,(R u79 Z2417 79),Z3512⟩,⟨Z930,Z1809,(R Z2778 u50 50),Z3745⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3941 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),Z2025,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z434 65),Z4038,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1337 u122 122),(R u108 Z2268 108),Z3326⟩,⟨⟨(R u79 Z660 79),Z4140,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1592,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3566⟩,⟨Z970,(R Z1844 u44 44),Z2815,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1017,(R u37 Z1907 37),Z2862⟩,⟨⟨Z174,Z3984,Z174,Z174⟩,(R u32 Z1196 32),Z2059,Z3204⟩,⟨⟨Z499,Z4063,Z499,Z499⟩,Z1422,Z2339,Z3424⟩,⟨⟨(R u79 Z808 79),Z4167,(R u79 Z808 79),(R u79 Z808 79)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2616 u59 59),Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3898,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R u101 Z1941 101),Z2899⟩,⟨⟨Z289,Z4006,Z289,Z289⟩,Z1235,(R u108 (R u106 Z2158 106) 108),Z3252⟩,⟨⟨Z541,(R Z4098 u60 60),Z541,Z541⟩,(R u21 Z1461 21),Z2383,Z3456⟩,⟨(R Z906 u50 50),Z1773,(R u37 (R u21 Z2716 21) 37),Z3670⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3926,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1102 u30 30),(R u101 Z1995 101),(R u121 Z2939 121)⟩,⟨⟨Z400,Z4024,Z400,Z400⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u108 (R u106 Z2251 106) 108),(R Z3313 u96 96)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4127,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R Z1550 u78 78) u96 96),(R u79 Z2424 79),Z3519⟩,⟨Z944,Z1814,Z2793,Z3758⟩⟩,⟨⟨⟨Z148,(R Z3945 u78 78),Z148,Z148⟩,(R u21 Z1144 21),Z2030,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z447 65),Z4044,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1341,(R u37 Z2278 37),Z3333⟩,⟨⟨(R Z693 u16 16),(R Z4151 u60 60),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u79 Z1598 79),(R u108 Z2479 108),Z3574⟩,⟨Z981,(R u108 Z1853 108),Z2830,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1037 u116 116),(R u37 Z1911 37),Z2875⟩,⟨⟨Z179,Z3990,Z179,Z179⟩,Z1201,(R u121 (R u106 Z2093 106) 121),(R Z3209 u122 122)⟩,⟨⟨(R Z506 u78 78),Z4083,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1429,Z2349,Z3432⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1737 u42 42) u50 50),Z2636,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3906,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1065 85),(R u37 Z1960 37),(R Z2907 u116 116)⟩,⟨⟨Z300,Z4010,Z300,Z300⟩,(R u57 Z1248 57),Z2183,(R Z3262 u123 123)⟩,⟨⟨Z546,Z4102,Z546,Z546⟩,(R u85 Z1481 85),Z2390,Z3495⟩,⟨Z921,Z1785,(R u101 (R u85 Z2742 85) 101),Z3716⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3931,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),(R u101 Z2000 101),(R u121 Z2943 121)⟩,⟨⟨Z404,Z4029,Z404,Z404⟩,Z1316,(R u108 Z2259 108),Z3317⟩,⟨⟨(R u108 Z606 108),Z4131,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u32 Z1557 32),(R u79 Z2428 79),Z3525⟩,⟨Z954,Z1825,(R u114 Z2798 114),Z3762⟩⟩,⟨⟨⟨Z152,(R Z3951 u78 78),Z152,Z152⟩,(R u85 Z1159 85),Z2043,(R u121 Z3150 121)⟩,⟨⟨Z459,Z4048,Z459,Z459⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2296 37),Z3341⟩,⟨⟨(R u79 Z753 79),Z4155,(R u79 Z753 79),(R u79 Z753 79)⟩,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u121 (R u114 Z2516 114) 121),Z3579⟩,⟨Z985,(R u37 Z1875 37),Z2839,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1041 u116 116),(R u101 Z1933 101),(R Z2883 u64 64)⟩,⟨⟨Z186,Z3994,Z186,Z186⟩,Z1215,(R u121 Z2106 121),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z520,Z4089,Z520,Z520⟩,Z1436,(R u106 Z2356 106),Z3437⟩,⟨(R u85 (R u65 Z862 65) 85),(R u114 Z1754 114),(R (R Z2644 u116 116) u123 123),Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3915 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1073 85),(R u37 Z1971 37),(R Z2911 u116 116)⟩,⟨⟨(R u79 Z335 79),Z4014,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1271 121),(R (R Z2194 u44 44) u59 59),Z3293⟩,⟨⟨Z554,Z4108,Z554,Z554⟩,(R u85 Z1488 85),(R Z2408 u15 15),Z3506⟩,⟨(R u114 Z925 114),Z1798,Z2767,Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3936,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1111 85),Z2017,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z414 1),Z4033,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1326,(R u108 (R u106 Z2263 106) 108),Z3321⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4136,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1566,(R (R Z2456 u44 44) u64 64),Z3547⟩,⟨Z962,(R Z1839 u44 44),Z2811,Z3784⟩⟩,⟨⟨⟨Z158,(R Z3956 u78 78),Z158,Z158⟩,(R u85 Z1169 85),Z2047,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z470,Z4053,Z470,Z470⟩,Z1372,(R u101 Z2310 101),Z3375⟩,⟨⟨(R u79 Z762 79),Z4159,(R u79 Z762 79),(R u79 Z762 79)⟩,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3614⟩,⟨Z996,(R u101 Z1891 101),Z2849,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1014 u28 28),(R u101 (R Z1904 u69 69) 101),Z2856⟩,⟨⟨Z164,Z3981,Z164,Z164⟩,(R u32 Z1190 32),Z2056,Z3198⟩,⟨⟨(R Z484 u42 42),Z4060,(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1391 u123 123),Z2329,Z3401⟩,⟨⟨(R u79 Z774 79),Z4164,(R u79 Z774 79),(R u79 Z774 79)⟩,(R u37 (R u1 Z1678 1) 37),Z2607,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1052 21),(R u101 Z1938 101),Z2889⟩,⟨⟨(R Z270 u5 5),Z4003,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1227,(R u106 Z2152 106),Z3241⟩,⟨⟨(R Z533 u15 15),Z4095,(R Z533 u15 15),(R Z533 u15 15)⟩,(R Z1446 u96 96),(R u106 Z2372 106),Z3449⟩,⟨Z894,Z1765,Z2657,Z3665⟩⟩,⟨⟨⟨Z88,Z3922,Z88,Z88⟩,(R u21 Z1080 21),(R u101 Z1986 101),(R u57 Z2927 57)⟩,⟨⟨Z372,Z4020,Z372,Z372⟩,Z1288,Z2214,Z3302⟩,⟨⟨Z565,Z4113,Z565,Z565⟩,Z1544,(R u79 Z2418 79),Z3514⟩,⟨Z936,Z1810,(R u114 Z2790 114),Z3746⟩⟩,⟨⟨⟨Z139,(R Z3942 u78 78),Z139,Z139⟩,(R u21 Z1133 21),Z2026,(R u57 Z3117 57)⟩,⟨⟨(R u65 Z437 65),Z4040,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1338 u122 122),(R u108 Z2269 108),Z3327⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4148,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R u79 Z1595 79),(R u108 Z2466 108),Z3569⟩,⟨Z971,(R u108 Z1846 108),Z2823,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1020,(R u37 Z1908 37),Z2863⟩,⟨⟨Z175,Z3985,Z175,Z175⟩,(R u32 Z1197 32),Z2064,(R Z3205 u122 122)⟩,⟨⟨(R u106 Z500 106),Z4064,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1423,Z2343,Z3425⟩,⟨(R u79 Z812 79),(R u101 (R u65 Z1704 65) 101),(R Z2618 u59 59),Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3900,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),Z1957,Z2900⟩,⟨⟨Z292,Z4007,Z292,Z292⟩,(R u57 Z1239 57),(R (R u106 Z2168 106) u122 122),(R Z3258 u123 123)⟩,⟨⟨(R u79 Z543 79),Z4099,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u21 Z1467 21),Z2385,Z3458⟩,⟨(R Z907 u50 50),Z1774,(R u37 (R u21 Z2719 21) 37),Z3680⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3927,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1103 85),(R u101 Z1996 101),(R u121 Z2940 121)⟩,⟨⟨Z401,Z4025,Z401,Z401⟩,(R (R Z1312 u28 28) u58 58),(R u108 (R u106 Z2252 106) 108),(R Z3314 u96 96)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4128,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R (R Z1552 u78 78) u96 96),Z2425,Z3521⟩,⟨Z945,Z1815,Z2794,Z3759⟩⟩,⟨⟨⟨Z149,(R Z3947 u78 78),Z149,Z149⟩,(R u21 Z1145 21),Z2031,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z449 65),Z4045,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1358,(R u37 Z2281 37),Z3335⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4152,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u79 Z1599 79),Z2485,Z3575⟩,⟨Z982,(R u108 Z1862 108),Z2832,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1038 u116 116),(R u37 Z1913 37),Z2878⟩,⟨⟨Z180,Z3991,Z180,Z180⟩,(R u32 Z1202 32),(R u121 (R u106 Z2096 106) 121),(R Z3210 u122 122)⟩,⟨⟨Z512,Z4084,Z512,Z512⟩,Z1430,(R Z2350 u42 42),Z3433⟩,⟨(R u21 (R u1 Z842 1) 21),(R u114 Z1750 114),Z2639,Z3652⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3908,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1066 85),(R u37 Z1961 37),(R Z2908 u116 116)⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R Z4011 u60 60),(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u57 Z1251 57),Z2188,(R Z3263 u123 123)⟩,⟨⟨Z548,Z4104,Z548,Z548⟩,(R u85 Z1482 85),Z2394,Z3500⟩,⟨(R u114 Z922 114),Z1788,(R u101 (R u85 Z2745 85) 101),Z3718⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3933,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),Z2009,(R u121 Z2944 121)⟩,⟨⟨Z405,Z4030,Z405,Z405⟩,Z1319,(R u108 (R u106 Z2260 106) 108),Z3318⟩,⟨⟨(R u108 Z610 108),Z4132,(R u108 Z610 108),(R u108 Z610 108)⟩,(R u32 Z1558 32),Z2429,Z3528⟩,⟨Z956,Z1831,Z2799,Z3763⟩⟩,⟨⟨⟨Z155,(R Z3952 u78 78),Z155,Z155⟩,(R u85 Z1166 85),Z2044,Z3155⟩,⟨⟨Z460,Z4049,Z460,Z460⟩,(R (R Z1366 u28 28) u59 59),Z2299,Z3351⟩,⟨⟨(R u79 Z755 79),(R Z4156 u60 60),(R u79 Z755 79),(R u79 Z755 79)⟩,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R u114 Z2574 114),Z3610⟩,⟨Z988,(R u37 (R Z1888 u5 5) 37),Z2840,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3881,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1045 21),(R u101 Z1934 101),(R Z2884 u64 64)⟩,⟨⟨Z189,Z3997,Z189,Z189⟩,Z1218,(R u121 Z2109 121),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z521,Z4090,Z521,Z521⟩,Z1440,(R u106 Z2361 106),Z3439⟩,⟨(R u85 (R u65 Z868 65) 85),(R u114 (R u106 Z1755 106) 114),(R (R Z2645 u116 116) u123 123),Z3658⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3917,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1972 37),(R u57 Z2923 57)⟩,⟨⟨(R u79 Z344 79),Z4015,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u121 Z1274 121),(R (R Z2195 u44 44) u59 59),Z3295⟩,⟨⟨(R u79 Z555 79),Z4109,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u85 Z1490 85),Z2411,Z3508⟩,⟨(R u114 Z927 114),Z1799,Z2768,Z3724⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3937 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1112 85),Z2019,Z3105⟩,⟨⟨(R u1 Z417 1),Z4034,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1328,(R u108 (R u106 Z2264 106) 108),Z3322⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4137,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1571,(R (R Z2457 u16 16) u44 44),Z3551⟩,⟨Z967,(R Z1840 u44 44),Z2812,Z3786⟩⟩,⟨⟨⟨Z159,(R Z3957 u78 78),Z159,Z159⟩,(R u85 Z1170 85),Z2049,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z471,Z4055,Z471,Z471⟩,Z1375,(R u101 Z2317 101),Z3378⟩,⟨⟨(R u79 Z768 79),Z4160,(R u79 Z768 79),(R u79 Z768 79)⟩,Z1659,(R (R u114 Z2592 114) u122 122),Z3615⟩,⟨Z1008,(R u101 Z1894 101),Z2850,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3861,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1015 u28 28),Z1905,Z2858⟩,⟨⟨Z172,Z3982,Z172,Z172⟩,(R u32 Z1191 32),Z2057,Z3199⟩,⟨⟨(R u106 Z489 106),Z4061,(R u106 Z489 106),(R u106 Z489 106)⟩,(R Z1392 u123 123),Z2332,Z3412⟩,⟨⟨(R u79 Z775 79),(R Z4165 u60 60),(R u79 Z775 79),(R u79 Z775 79)⟩,(R u101 (R u65 Z1692 65) 101),Z2613,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1053 21),(R u101 Z1939 101),Z2893⟩,⟨⟨Z285,Z4004,Z285,Z285⟩,(R Z1229 u96 96),(R u108 (R u106 Z2154 106) 108),Z3245⟩,⟨⟨(R Z538 u15 15),Z4096,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1447,(R Z2379 u78 78),Z3452⟩,⟨Z895,Z1770,Z2666,Z3666⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3923,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1083 21),(R u101 Z1987 101),(R u57 Z2928 57)⟩,⟨⟨(R Z378 u16 16),Z4021,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1309 u28 28) u30 30),(R Z2222 u123 123),Z3304⟩,⟨⟨Z567,Z4124,Z567,Z567⟩,(R (R Z1547 u78 78) u96 96),Z2420,Z3515⟩,⟨Z941,Z1811,(R u114 Z2791 114),Z3752⟩⟩,⟨⟨⟨Z141,(R Z3943 u78 78),Z141,Z141⟩,(R u21 Z1140 21),Z2028,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z441 65),Z4041,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1339 u122 122),(R u108 Z2274 108),Z3328⟩,⟨⟨Z689,Z4149,Z689,Z689⟩,(R u79 Z1596 79),(R u108 Z2467 108),Z3570⟩,⟨Z972,Z1848,Z2824,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1026,(R u37 Z1909 37),Z2869⟩,⟨⟨Z177,Z3986,Z177,Z177⟩,(R u32 Z1199 32),(R u57 Z2076 57),(R Z3206 u122 122)⟩,⟨⟨(R u106 Z501 106),Z4079,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1424,Z2344,Z3427⟩,⟨(R (R Z829 u78 78) u96 96),Z1712,(R Z2619 u59 59),Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3901,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),Z1958,Z2901⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4008,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u57 Z1242 57),Z2170,(R Z3259 u123 123)⟩,⟨⟨(R u79 Z544 79),Z4100,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u85 Z1475 85),Z2387,Z3488⟩,⟨(R Z908 u50 50),Z1775,(R u37 (R u21 Z2720 21) 37),Z3684⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3928,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1104 85),(R u101 Z1997 101),(R u121 Z2941 121)⟩,⟨⟨Z402,Z4027,Z402,Z402⟩,(R (R Z1313 u30 30) u58 58),(R u108 (R u106 Z2253 106) 108),(R Z3315 u96 96)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4129,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1553,(R u79 Z2426 79),Z3522⟩,⟨Z946,Z1817,(R u114 Z2796 114),Z3760⟩⟩,⟨⟨⟨Z150,(R Z3948 u78 78),Z150,Z150⟩,(R u85 Z1156 85),Z2034,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z450 65),Z4046,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1363 u28 28) u59 59),(R u37 Z2285 37),Z3337⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4153,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R Z1601 u96 96),Z2488,Z3577⟩,⟨Z983,(R Z1867 u116 116),Z2837,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1039 u116 116),(R u37 Z1915 37),(R Z2880 u64 64)⟩,⟨⟨Z181,Z3992,Z181,Z181⟩,Z1205,(R u121 (R u106 Z2100 106) 121),Z3211⟩,⟨⟨Z515,Z4085,Z515,Z515⟩,Z1434,(R Z2351 u42 42),Z3434⟩,⟨(R u21 (R u1 Z847 1) 21),(R u114 (R u106 Z1752 106) 114),(R (R Z2641 u116 116) u123 123),Z3653⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3909,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1068 85),(R u37 Z1969 37),Z2909⟩,⟨⟨(R u79 Z331 79),(R Z4012 u60 60),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1265 121),(R (R Z2191 u44 44) u59 59),Z3291⟩,⟨⟨(R u79 Z550 79),Z4105,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u85 Z1484 85),Z2399,Z3501⟩,⟨Z923,Z1791,(R u101 (R u85 Z2746 85) 101),Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3934,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1109 85),Z2011,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z406,(R Z4031 u60 60),Z406,Z406⟩,Z1322,(R u108 (R u106 Z2261 106) 108),Z3319⟩,⟨⟨Z612,Z4134,Z612,Z612⟩,(R u32 Z1560 32),Z2435,Z3545⟩,⟨Z957,Z1834,Z2803,Z3764⟩⟩,⟨⟨⟨Z156,(R Z3954 u78 78),Z156,Z156⟩,(R u85 Z1167 85),Z2045,Z3158⟩,⟨⟨Z462,Z4051,Z462,Z462⟩,(R Z1367 u59 59),(R u101 Z2304 101),Z3352⟩,⟨⟨(R u79 Z759 79),(R Z4157 u60 60),(R u79 Z759 79),(R u79 Z759 79)⟩,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3612⟩,⟨Z989,(R u101 Z1889 101),Z2841,Z3827⟩⟩⟩,⟨⟨⟨⟨Z35,Z3882,Z35,Z35⟩,(R u21 Z1046 21),(R u101 Z1935 101),(R Z2885 u64 64)⟩,⟨⟨Z191,Z3998,Z191,Z191⟩,Z1220,(R u108 (R u106 Z2144 106) 108),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z522,Z4091,Z522,Z522⟩,(R Z1441 u96 96),(R u106 Z2366 106),Z3441⟩,⟨(R u85 (R u65 Z873 65) 85),(R u106 Z1756 106),(R Z2646 u123 123),Z3660⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3918 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R u37 Z1974 37),(R u57 Z2924 57)⟩,⟨⟨(R u79 Z346 79),Z4016,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u121 Z1277 121),(R u108 Z2198 108),Z3296⟩,⟨⟨(R u79 Z556 79),Z4110,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u85 Z1493 85),(R u79 Z2412 79),Z3509⟩,⟨(R u114 Z928 114),Z1801,Z2773,Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3938,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1128,Z2022,(R u57 Z3106 57)⟩,⟨⟨(R u1 Z421 1),Z4036,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1331,(R u108 (R u106 Z2265 106) 108),Z3323⟩,⟨⟨(R u79 Z656 79),(R Z4138 u60 60),(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z1579 u15 15),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3563⟩,⟨Z968,(R Z1842 u44 44),Z2813,Z3787⟩⟩,⟨⟨⟨Z160,(R (R Z3958 u60 60) u78 78),Z160,Z160⟩,(R u85 Z1171 85),Z2051,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z473,Z4056,Z473,Z473⟩,Z1378,(R u101 Z2320 101),Z3385⟩,⟨⟨(R u79 Z771 79),Z4161,(R u79 Z771 79),(R u79 Z771 79)⟩,(R u37 (R u1 Z1666 1) 37),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3616⟩,⟨(R Z1010 u28 28),(R u101 Z1895 101),Z2851,Z3831⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
