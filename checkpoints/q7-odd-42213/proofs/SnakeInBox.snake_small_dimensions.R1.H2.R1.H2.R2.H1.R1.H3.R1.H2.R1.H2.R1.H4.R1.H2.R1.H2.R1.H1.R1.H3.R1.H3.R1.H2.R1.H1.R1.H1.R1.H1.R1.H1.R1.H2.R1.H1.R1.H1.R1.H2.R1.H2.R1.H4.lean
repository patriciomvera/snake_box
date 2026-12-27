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
private def s2544077 : Store4 := (node (node (node (node (node (lf 57349) (lf 101716973658265) (lf 16175177901) (lf 2031644)) (node (lf 14161191059) (lf 113812943986823) (lf 16980599003) (lf 126456051843126)) (node (lf 12148056197) (lf 53331750363153) (lf 3473689) (lf 139654083887216)) (node (lf 12819226791) (lf 1135030266232520908) (lf 3359079) (lf 12819226791))) (node (node (lf 4630814725) (lf 1024053) (lf 110620845065368920025317422) (lf 14362632278)) (node (lf 30238247673863) (lf 13490512069) (lf 69826438225983) (lf 1925187)) (node (lf 127004935774343) (lf 1728709) (lf 3244331) (lf 127004935774343)) (node (lf 132503030849681) (lf 1843297) (lf 3449251) (lf 132503030849681))) (node (node (lf 13355901063) (lf 140200551866551) (lf 62129856716849) (lf 98967321215016)) (node (lf 1261021641035644936) (lf 6241755205) (lf 141304359002337) (lf 138551887888456)) (node (lf 101716168335525) (lf 14430036119) (lf 3522881) (lf 101716168335525)) (node (lf 1482805) (lf 1892455) (lf 10200776728) (lf 1482805))) (node (node (lf 110512261111943) (lf 1613893) (lf 811091) (lf 13087703092)) (node (lf 417827) (lf 14027448519) (lf 3252619) (lf 15435915366)) (node (lf 1417261) (lf 16711753881) (lf 3342667) (lf 1417261)) (node (lf 1396149973036613654) (lf 57731273269289) (lf 138548666662936) (lf 1396149973036613654)))) (node (node (node (lf 1106053) (lf 833265998702641304) (lf 16980484269) (lf 11275624488)) (node (lf 15944596496403) (lf 118211393151111) (lf 16846119099) (lf 16644489270)) (node (lf 56628003282983) (lf 114912858284177) (lf 3227941) (lf 56628003282983)) (node (lf 16040452239) (lf 53332690001999) (lf 3309933) (lf 16040452239))) (node (node (lf 13221798021) (lf 3557138461) (lf 132507192058031) (lf 15436374118)) (node (lf 47832446984199) (lf 12175328519692063703106) (lf 1720444884026638398) (lf 2031811)) (node (lf 6715398561535624495238) (lf 1810581) (lf 3391797) (lf 6715398561535624495238)) (node (lf 1080961229026328744) (lf 193520556818512) (lf 3416479) (lf 1080961229026328744))) (node (node (lf 40133852209159) (lf 17114325175) (lf 13577312605488242360368) (lf 109962437656616)) (node (lf 119859250946194) (lf 14832738501) (lf 141304224751857) (lf 14362173526)) (node (lf 828759099802173576) (lf 2040023) (lf 3227975) (lf 828759099802173576)) (node (lf 99517816152213) (lf 13208337187768711561254) (lf 98966247473176) (lf 99517816152213))) (node (node (lf 110512261111941) (lf 1646789) (lf 2056371) (lf 126455917625396)) (node (lf 1466531) (lf 16040714439) (lf 3350935) (lf 138553901154406)) (node (lf 15906250925) (lf 14832853203) (lf 3424599) (lf 15906250925)) (node (lf 101717107859607) (lf 876643) (lf 11274616860) (lf 101717107859607)))) (node (node (node (lf 1335431) (lf 12550824091) (lf 1957999) (lf 12215148598)) (node (lf 29138736029701) (lf 1646665) (lf 141304224768221) (lf 13423370312)) (node (lf 30239724199943) (lf 8855446076609906966728) (lf 3309863) (lf 30239724199943)) (node (lf 7583703087) (lf 69825364418639) (lf 3342703) (lf 7583703087))) (node (node (lf 2617434119) (lf 4228341815) (lf 140203773452495) (lf 16107044899)) (node (lf 118209782145171) (lf 1695939) (lf 140204578824383) (lf 17047249022)) (node (lf 26940786663433) (lf 1761367) (lf 3506487) (lf 26940786663433)) (node (lf 3691405331) (lf 1892579) (lf 3473791) (lf 3691405331))) (node (node (lf 40134925950981) (lf 565315) (lf 1153054011731837136) (lf 11275165736)) (node (lf 999887088542466190) (lf 15906480269) (lf 1157564759124345056) (lf 138552827412566)) (node (lf 1433773) (lf 1843401) (lf 3424585) (lf 1433773)) (node (lf 828761849185206420) (lf 131407143297191) (lf 109961363914776) (lf 828761849185206420))) (node (node (lf 10035389090457605750792) (lf 1630279) (lf 137454121795762) (lf 16644472884)) (node (lf 10773096719422698307588) (lf 1712209) (lf 3383707) (lf 2031723)) (node (lf 3288719399) (lf 53332555816989) (lf 3277149) (lf 3288719399)) (node (lf 828762948696850582) (lf 1925347) (lf 1597468) (lf 828762948696850582)))) (node (node (node (lf 873787397950718084) (lf 1024059) (lf 69826572574799) (lf 1597603)) (node (lf 12147925125) (lf 12101424440460528091144) (lf 140754468946140) (lf 15033983072)) (node (lf 88859811120685952352403462) (lf 1761491) (lf 3506473) (lf 88859811120685952352403462)) (node (lf 7583703081) (lf 140202699579599) (lf 3482023) (lf 7583703081))) (node (node (lf 13355786375) (lf 8523341871) (lf 8855513644349823500462) (lf 16912449571)) (node (lf 118209782145159) (lf 1053962173398220994) (lf 1153061708313116862) (lf 13422649416)) (node (lf 10920940888539839889416) (lf 1540278906820018198) (lf 3375425) (lf 10920940888539839889416)) (node (lf 12550856883) (lf 15839543460) (lf 100065222246416) (lf 12550856883))) (node (node (lf 40134926082057) (lf 1614019) (lf 1153054011597390000) (lf 138549740404776)) (node (lf 123156108083344) (lf 6375989319) (lf 3187075) (lf 131956428636256)) (node (lf 1433763) (lf 1646745) (lf 3195211) (lf 1433763)) (node (lf 34638307581975) (lf 130857387475110) (lf 10201423896) (lf 34638307581975))) (node (node (lf 7674638247921714299016) (lf 47833655336967) (lf 8523849851) (lf 13087719478)) (node (lf 99517145063557) (lf 53331750395977) (lf 3211543) (lf 17046683755)) (node (lf 7449600047) (lf 12839492372788972978204) (lf 3473761) (lf 7449600047)) (node (lf 101717107974297) (lf 68727060930605) (lf 15435874332) (lf 101717107974297))))) (node (node (node (node (lf 155655) (lf 136901614280873) (lf 139104396091597) (lf 16912449564)) (node (lf 12013756563) (lf 127008023060679) (lf 16980598971) (lf 12214689846)) (node (lf 6641602578041397330052) (lf 62127843385361) (lf 3490073) (lf 16913465468)) (node (lf 11745419407) (lf 1826911) (lf 3424615) (lf 11745419407))) (node (node (lf 11074084997) (lf 368669) (lf 110621361574202983892762670) (lf 15033172003)) (node (lf 47830433718279) (lf 14027399367) (lf 1720444884832075870) (lf 16107044931)) (node (lf 127005875364007) (lf 1728661) (lf 3260715) (lf 127005875364007)) (node (lf 132503030833321) (lf 53332690051153) (lf 3187075) (lf 132503030833321))) (node (node (lf 13356032135) (lf 17114325179) (lf 13577312605488510992464) (lf 100066832859176)) (node (lf 153933305790472) (lf 7315497029) (lf 141304358969585) (lf 139651399532616)) (node (lf 101716705222823) (lf 999917328870719638) (lf 3547567) (lf 101716705222823)) (node (lf 3557072917) (lf 61029808136231) (lf 10200834072) (lf 3557072917))) (node (node (lf 92918464454789) (lf 42336097181701) (lf 811059) (lf 109963242962996)) (node (lf 811043) (lf 14966989007) (lf 3260675) (lf 15772467302)) (node (lf 401453) (lf 1117015867253129368) (lf 3359055) (lf 401453)) (node (lf 11437260579116744491030) (lf 62129453998121) (lf 139648178307096) (lf 11437260579116744491030)))) (node (node (node (lf 1335429) (lf 1116994424628641944) (lf 15906480301) (lf 12080021539)) (node (lf 29138736029715) (lf 127008023044231) (lf 9372081034554964132026) (lf 138550679928886)) (node (lf 30239321546759) (lf 132505178595473) (lf 3309861) (lf 30239321546759)) (node (lf 1450033) (lf 69825498701911) (lf 3211631) (lf 1450033))) (node (node (lf 1105927) (lf 8389042205) (lf 140203907735759) (lf 1925155)) (node (lf 10256632912558071889926) (lf 1695949) (lf 141304358985967) (lf 16912449603)) (node (lf 8486322024707362447522) (lf 1613973) (lf 3359031) (lf 8486322024707362447522)) (node (lf 1466419) (lf 193520556802128) (lf 3359103) (lf 1466419))) (node (node (lf 40134925950983) (lf 17114325167) (lf 13577312604388730732592) (lf 117659019165736)) (node (lf 1946329101) (lf 15906480325) (lf 141304224751841) (lf 15772336214)) (node (lf 828759099802157192) (lf 1761433) (lf 3260743) (lf 828759099802157192)) (node (lf 101716973625493) (lf 13208364209916567142438) (lf 100065759117336) (lf 101716973625493))) (node (node (lf 7379454317793297612932) (lf 13490495621) (lf 1859795) (lf 12080472116)) (node (lf 1859747) (lf 13893165199) (lf 3449251) (lf 139653412798566)) (node (lf 15906218149) (lf 9224371956933029675162) (lf 3473751) (lf 15906218149)) (node (lf 105015642841255) (lf 1007723) (lf 12080021532) (lf 105015642841255)))) (node (node (node (lf 1597575) (lf 16845856923) (lf 69826572574823) (lf 548899)) (node (lf 10182836931262867980292) (lf 44535120437257) (lf 141304224653533) (lf 14362001475)) (node (lf 56628540203047) (lf 1728595) (lf 3375401) (lf 56628540203047)) (node (lf 3288703017) (lf 140202699612375) (lf 3375473) (lf 3288703017))) (node (node (lf 4765048839) (lf 8523341883) (lf 140203773452463) (lf 16107462768)) (node (lf 12282159239) (lf 1794255) (lf 1153061709118554334) (lf 117661166649416)) (node (lf 57727112241161) (lf 52232641470535) (lf 3522871) (lf 57727112241161)) (node (lf 12282405043) (lf 15906660517) (lf 3506559) (lf 12282405043))) (node (node (lf 22541666230281) (lf 581699) (lf 1153054011731837104) (lf 15771959336)) (node (lf 999903581619536014) (lf 1695823) (lf 1157564758855909600) (lf 139652339056726)) (node (lf 1417379) (lf 2040033) (lf 3457353) (lf 1417379)) (node (lf 99517749035156) (lf 130857387704518) (lf 117657945423896) (lf 99517749035156))) (node (node (lf 10035389090457605734408) (lf 47834058006599) (lf 17249018041) (lf 138550545711156)) (node (lf 10773132750418740527108) (lf 53331750412361) (lf 3457297) (lf 2031851)) (node (lf 4228259887) (lf 68725987057741) (lf 3318163) (lf 4228259887)) (node (lf 855785096552431766) (lf 2056427) (lf 13422362652) (lf 855785096552431766)))) (node (node (node (lf 1089541) (lf 3959857181) (lf 69826572574767) (lf 13422362659)) (node (lf 1237015) (lf 12101532526851584983048) (lf 139105000063196) (lf 15435874371)) (node (lf 127005338443943) (lf 1794259) (lf 3522857) (lf 127005338443943)) (node (lf 62125695639569) (lf 14967038159) (lf 3506545) (lf 62125695639569))) (node (node (lf 11208351879) (lf 69823216672815) (lf 9372026984762365821102) (lf 16912769148)) (node (lf 1253401) (lf 1679437) (lf 1148555359906676926) (lf 15772221512)) (node (lf 10920940892388331929608) (lf 1540282755446259734) (lf 3440961) (lf 10920940892388331929608)) (node (lf 12282388627) (lf 15168209060) (lf 109960827043856) (lf 12282388627))) (node (node (lf 92918464454791) (lf 1630403) (lf 1007715) (lf 139649252048936)) (node (lf 1335331) (lf 5302181903) (lf 3195139) (lf 16644833376)) (node (lf 1532079) (lf 2039961) (lf 3244363) (lf 1532079)) (node (lf 1396149973036711974) (lf 1071983720075411622) (lf 15771828248) (lf 1396149973036711974))) (node (node (lf 1204243) (lf 56630687948871) (lf 8523833435) (lf 109963377180726)) (node (lf 12148088997) (lf 62127843418185) (lf 3375385) (lf 17047576702)) (node (lf 7449468943) (lf 16980353243) (lf 3490145) (lf 7449468943)) (node (lf 136901614297269) (lf 13429788191944845393964) (lf 876572) (lf 136901614297269))))) (node (node (node (node (lf 548871) (lf 136901614280857) (lf 139104396091565) (lf 17046683676)) (node (lf 7748434236364146507923) (lf 127007083520135) (lf 17114816731) (lf 15772074038)) (node (lf 1368103) (lf 62128917192721) (lf 3522841) (lf 17047683198)) (node (lf 16040452263) (lf 53332690034775) (lf 3457383) (lf 16040452263))) (node (node (lf 13221601413) (lf 1024045) (lf 140203907735783) (lf 15033720928)) (node (lf 47832447000599) (lf 13490512009) (lf 1720444884832075838) (lf 16107724912)) (node (lf 127005338427527) (lf 14161584277) (lf 3309867) (lf 127005338427527)) (node (lf 132503030833297) (lf 1585320401457348688) (lf 3219847) (lf 132503030833297))) (node (node (lf 1122313) (lf 12819292335) (lf 13577312605488510992432) (lf 11274838056)) (node (lf 153933305774088) (lf 14027432133) (lf 141304358969569) (lf 123159664394326)) (node (lf 792726454291169416) (lf 1843415) (lf 3178821) (lf 792726454291169416)) (node (lf 1387137825643986964) (lf 13208364209916567371846) (lf 10939990040) (lf 1387137825643986964))) (node (node (lf 110510650499205) (lf 1459208065340948484) (lf 679987) (lf 117659824472116)) (node (lf 1351843) (lf 16040730831) (lf 3293443) (lf 131956831289446)) (node (lf 892973) (lf 6241869907) (lf 3244369) (lf 892973)) (node (lf 101717107957927) (lf 893035) (lf 286748) (lf 101717107957927)))) (node (node (node (lf 1597573) (lf 12819325083) (lf 139104127393965) (lf 12080930868)) (node (lf 15944596496389) (lf 7896134315035445444742) (lf 2072701) (lf 139650191573046)) (node (lf 56628540153895) (lf 132505178546321) (lf 3211559) (lf 56628540153895)) (node (lf 3288719401) (lf 69825498701903) (lf 3285391) (lf 3288719401))) (node (node (lf 2617319431) (lf 11658900732827557789724) (lf 140203907735727) (lf 1335403)) (node (lf 12282159251) (lf 1679555) (lf 141304358985919) (lf 16913031292)) (node (lf 8486285992611741450374) (lf 14832672917) (lf 3424567) (lf 8486285992611741450374)) (node (lf 3691421747) (lf 17248821457) (lf 3383707) (lf 3691421747))) (node (node (lf 22541666164741) (lf 1144019321196298414) (lf 141303419363565) (lf 123156577386536)) (node (lf 6241361941) (lf 13758931085) (lf 141304224686305) (lf 131955757547606)) (node (lf 385069) (lf 16711950551) (lf 3293511) (lf 385069)) (node (lf 101167217918116) (lf 13208364209366475784230) (lf 10201096216) (lf 101167217918116))) (node (node (lf 112161729912964) (lf 1679557) (lf 1859763) (lf 15772057652)) (node (lf 1351717) (lf 16040845519) (lf 3514795) (lf 16107044971)) (node (lf 15906218125) (lf 1810525) (lf 3490135) (lf 15906218125)) (node (lf 855785096552530086) (lf 1941739) (lf 12214255644) (lf 855785096552530086)))) (node (node (node (lf 1335443) (lf 483381) (lf 62129856897103) (lf 1597475)) (node (lf 12147925139) (lf 57729259970569) (lf 1153060609606910172) (lf 14362894422)) (node (lf 56628540137479) (lf 6107619411) (lf 3424553) (lf 56628540137479)) (node (lf 7583703085) (lf 14967070935) (lf 3441009) (lf 7583703085))) (node (node (lf 10134560903) (lf 4228309039) (lf 131407143362735) (lf 2031651)) (node (lf 14429642887) (lf 1925327) (lf 1153061709118554302) (lf 123158724870216)) (node (lf 10920688686960707141640) (lf 1540282755446358086) (lf 3277117) (lf 10920688686960707141640)) (node (lf 12550840499) (lf 15235326117) (lf 3539327) (lf 12550840499))) (node (node (lf 40133852274697) (lf 680003) (lf 1085498367919390896) (lf 131952670539816)) (node (lf 999903581216882830) (lf 5436465223) (lf 1157563659344281824) (lf 126458870415456)) (node (lf 1532077) (lf 1843353) (lf 3490121) (lf 1532077)) (node (lf 101167217803412) (lf 130857387704486) (lf 123155503644696) (lf 101167217803412))) (node (node (lf 6493974569610265067656) (lf 56630151028807) (lf 17181909176) (lf 139650057355316)) (node (lf 99517413531813) (lf 62127843434569) (lf 3522833) (lf 16912449643)) (node (lf 7449485359) (lf 53332555702301) (lf 3375457) (lf 7449485359)) (node (lf 855784546461073558) (lf 1941613) (lf 14362001436) (lf 855784546461073558)))) (node (node (node (lf 1409359877) (lf 434221) (lf 69826438291535) (lf 13423108168)) (node (lf 30238247673875) (lf 12101532530700077023240) (lf 140754468831452) (lf 15436636262)) (node (lf 100616656707719) (lf 1728659) (lf 3162411) (lf 100616656707719)) (node (lf 7583703057) (lf 17114587351) (lf 3539313) (lf 7583703057))) (node (node (lf 13355835527) (lf 11732696719070832541742) (lf 9372022478413690945710) (lf 17046683683)) (node (lf 13745439023113) (lf 5436448837) (lf 141304359002361) (lf 131954818023496)) (node (lf 10920940892388331913224) (lf 14430134471) (lf 3473729) (lf 10920940892388331913224)) (node (lf 12550824083) (lf 129757540286628) (lf 123154966773776) (lf 12550824083))) (node (node (lf 110510650499207) (lf 1728707) (lf 1007699) (lf 100067638165556)) (node (lf 303139) (lf 7449731087) (lf 3219847) (lf 138553498501216)) (node (lf 1925295) (lf 16711950537) (lf 3260747) (lf 1925295)) (node (lf 1396149973036711958) (lf 62129454243913) (lf 131951596797976) (lf 1396149973036711958))) (node (node (lf 5570224147) (lf 98531217785703672605851654) (lf 8523833403) (lf 117659958689846)) (node (lf 11342749829) (lf 62128917192781) (lf 3408153) (lf 16644964464)) (node (lf 11879702695) (lf 16980386013) (lf 3514795) (lf 11879702695)) (node (lf 136901614297257) (lf 16980517101) (lf 1925148) (lf 136901614297257))))) (node (node (node (node (lf 9518817198302440767492) (lf 136901614182553) (lf 16980484301) (lf 11274616867)) (node (lf 1220629) (lf 127008023109831) (lf 17114816699) (lf 131953610063926)) (node (lf 30239724216359) (lf 101553310987325458780586000) (lf 3178789) (lf 139654889193596)) (node (lf 16040583343) (lf 69825498701915) (lf 3539303) (lf 16040583343))) (node (node (lf 11074183301) (lf 1024029) (lf 132507192058063) (lf 15435874339)) (node (lf 47832446984211) (lf 936859236700815496) (lf 1720444884831944766) (lf 2031683)) (node (lf 127005875298439) (lf 1810629) (lf 3326251) (lf 127005875298439)) (node (lf 797232803100295312) (lf 193520556818524) (lf 3375485) (lf 797232803100295312))) (node (node (lf 22541666164743) (lf 140200551833775) (lf 13577312605488510795824) (lf 13087604776)) (node (lf 10268876937) (lf 15906513101) (lf 141304358904033) (lf 126458199326806)) (node (lf 828755251310133384) (lf 1761481) (lf 3227973) (lf 828755251310133384)) (node (lf 101716973740197) (lf 13208364209916567371814) (lf 92369177608216) (lf 101716973740197))) (node (node (lf 92919001325701) (lf 13758963909) (lf 2056419) (lf 123157382692916)) (node (lf 1368227) (lf 14966972615) (lf 3326211) (lf 16644882534)) (node (lf 11879686309) (lf 14967087323) (lf 3359063) (lf 11879686309)) (node (lf 105015777091751) (lf 909419) (lf 1335324) (lf 105015777091751)))) (node (node (node (lf 1204359) (lf 16845889723) (lf 9298240007368015970476) (lf 12214255651)) (node (lf 29139004497941) (lf 8486430125394151096454) (lf 1711436586065690716) (lf 13422362691)) (node (lf 56627600613383) (lf 132506252353681) (lf 3227943) (lf 56627600613383)) (node (lf 62125695688745) (lf 69825364451415) (lf 3309935) (lf 62125695688745))) (node (node (lf 4764803079) (lf 1564735) (lf 132507191861423) (lf 1925283)) (node (lf 14429642899) (lf 1794253) (lf 141304358887615) (lf 17046683715)) (node (lf 1384489) (lf 120960373522580) (lf 3473719) (lf 1384489)) (node (lf 3959873587) (lf 1859683) (lf 3441023) (lf 3959873587))) (node (node (lf 40133852209157) (lf 21475344432) (lf 141303419347121) (lf 126455112319016)) (node (lf 6241361933) (lf 15906611405) (lf 141303956250849) (lf 16644751446)) (node (lf 10994736881380318609442) (lf 16711868569) (lf 3375433) (lf 10994736881380318609442)) (node (lf 101167217918100) (lf 127008828350631) (lf 13087473688) (lf 101167217918100))) (node (node (lf 9731956871) (lf 1613957) (lf 1728691) (lf 131953475846196)) (node (lf 29139809902597) (lf 16040714383) (lf 3547567) (lf 16108052592)) (node (lf 1433647) (lf 68725987057755) (lf 3539287) (lf 1433647)) (node (lf 855785096552530070) (lf 1958123) (lf 548892) (lf 855785096552530070)))) (node (node (node (lf 1597587) (lf 483357) (lf 62129856897071) (lf 1335363)) (node (lf 12147957909) (lf 12101532530700077023300) (lf 140754468946156) (lf 15033172035)) (node (lf 88859811084653856798556166) (lf 5839151123) (lf 3457321) (lf 88859811084653856798556166)) (node (lf 3288670225) (lf 17114587355) (lf 3457393) (lf 3288670225))) (node (node (lf 11208302727) (lf 8523341879) (lf 140203773255855) (lf 2031779)) (node (lf 14429905047) (lf 1794243) (lf 1153061709118423230) (lf 126457259802696)) (node (lf 10920940892388331929636) (lf 1540282755446358038) (lf 3277119) (lf 10920940892388331929636)) (node (lf 12148170899) (lf 15839543492) (lf 83572547584016) (lf 12148170899))) (node (node (lf 40134926016521) (lf 811075) (lf 1153054011731607728) (lf 16644374568)) (node (lf 15100813457) (lf 7449747535) (lf 3162371) (lf 15772418144)) (node (lf 1925293) (lf 2040009) (lf 3539273) (lf 1925293)) (node (lf 1499191) (lf 127008761233574) (lf 126454038577176) (lf 1499191))) (node (node (lf 7674566190327676371080) (lf 56630687899719) (lf 2056315) (lf 12214362166)) (node (lf 11611218085) (lf 62128917192783) (lf 3277077) (lf 16913358972)) (node (lf 4228243495) (lf 68725987057693) (lf 3440993) (lf 4228243495)) (node (lf 101717107974313) (lf 68727060930637) (lf 15033171996) (lf 101717107974313)))) (node (node (node (lf 4630585349) (lf 434205) (lf 69826438291503) (lf 14362001443)) (node (lf 47830433718291) (lf 12101532530700077006856) (lf 2089087) (lf 876611)) (node (lf 127005875314855) (lf 1810643) (lf 3195179) (lf 127005875314855)) (node (lf 132503030849705) (lf 17114587343) (lf 3252619) (lf 132503030849705))) (node (node (lf 11208417415) (lf 12819325111) (lf 1974385) (lf 17046986878)) (node (lf 153933305790484) (lf 6241787981) (lf 141304359002353) (lf 16644636744)) (node (lf 97318121824421) (lf 14967038151) (lf 3506497) (lf 97318121824421)) (node (lf 6863008549520194945170) (lf 15839297700) (lf 16644177936) (lf 6863008549520194945170))) (node (node (lf 92919001325703) (lf 1859779) (lf 1007667) (lf 12080144436)) (node (lf 319523) (lf 100949364644900102929432590) (lf 3227907) (lf 139653010145376)) (node (lf 1053944579064430754) (lf 16711950489) (lf 3293515) (lf 1053944579064430754)) (node (lf 1396146124410372118) (lf 62129454243881) (lf 16644243480) (lf 1396146124410372118))) (node (node (lf 10134659219) (lf 127007486189767) (lf 17114833147) (lf 123157516910646)) (node (lf 12148121765) (lf 62128917192777) (lf 3424537) (lf 138554572243056)) (node (lf 16040468655) (lf 16980353229) (lf 3539297) (lf 16040468655)) (node (lf 136901614297241) (lf 16175177933) (lf 16107044892) (lf 136901614297241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a384c2770669 0x1802054c0a70152 0x16842bb470b843e 0xe9c387c4ff0e1b) (w 0x1c4e0d981ee8e23 0x129a38ac479094d 0x159c19d471788ba 0x30c38cc4fb09e2)) (q (w 0x1c762d685668e37 0x16b4295471f8a9e 0x774391c4fb0e43 0x1a392c1ad017e) (w 0xf52393c047009a 0x29405f472988da 0x1cb620984a48e57 0x1204397c3fd0929))) (q (q (w 0x1cce38e84fa8e63 0x117c0ee4735866e 0x16bc2988737894e 0x15a42b684eb09da) (w 0x1cee23283368e73 0x16aa39ec47f0929 0x6e4064473f8b5a 0x12f439e40c98376)) (q (w 0x19c433986750e83 0x19c41ab86628e87 0xd6c1ac86be8e8b 0x177c1ab85d08e8f) (w 0x16942ac47498e8e 0x1d3623f84988e97 0x16ac3a7c5ad0ae9 0x195a3a9c3a90ea3)))) (q (q (q (w 0x15aa100c201040a 0x7ba3aac5850b32 0xff41db47578492 0x1d6e3a785668eb3) (w 0x14fc3aec57d0af5 0x128a3b0c3a90ebf 0x1d9619a876388ba 0x80432082070ce1)) (q (w 0x1d9e23f84968403 0x14e23b4c237094d 0x13043a6476b8b5a 0x2ae27c80aa8983) (w 0x164a27cc7210a71 0x12722c9c5810b5a 0x11a424b476d87fa 0x1dc62ba83a88edf))) (q (q (w 0xaa429285730abd 0x6dc0e74773829e 0x25400c4775812a 0xb6c16e87648eef) (w 0x53c274852685b7 0x149e38b833485bb 0x93a3b2c22f049d 0x14a23afc3a90ebe)) (q (w 0x1aa400c47798b52 0x9040af46a98c6e 0x1dae3b585aa8483 0x12f423a477b849e) (w 0x1dfe10184748efb 0x1e0607280e7028d 0x129a2c0c5ad0b01 0xff4228478388f6))))) (q (q (q (q (w 0xdae240836a8f0b 0x1302292c525029d 0x1dac396478786fa 0x1e2e38b83368f13) (w 0x1e36143827f0d65 0xeda3bbc0990eed 0xb1618882c5058e 0x1e3e2e481fb0b95)) (q (w 0x1e3c0ff82050cb9 0x1e4611b81da8f1f 0x1e4e28a85a10a75 0xeea3cac2cb081d) (w 0x87c2e0479784d2 0xaa43a5858a8f33 0x15b4293474b8842 0x14c427584ed0b5e))) (q (q (w 0x8dc1c581db0a5a 0x1e6e07683b88a4f 0x16bc3cec5a10ad1 0x1da43d0c3350f3f) (w 0xe2c293845f08ca 0x1e8e2d085508a4f 0x1e9e14e87a58aee 0x1e643c747a98752)) (q (w 0x17223d5c1050a4e 0x178409482030442 0x12e423f81e70302 0x39c3d585e30966) (w 0x1eb623f84b28f57 0x14b62d785a10a59 0x1eaa3d7c4a703b6 0x15c2db47ab88e6)))) (q (q (q (w 0x1ece2cf84de8f63 0x103a3dac0070a42 0x1ede1db83bb02d6 0x103c0b4816b0295) (w 0x1eee24584708f73 0x1ef61dd832b03a9 0x149c2e547bf81f6 0x9c43e1c11f0f83)) (q (w 0x168428a47c5820a 0x4dc3e4c5950f8f 0xeec1fa80ed0896 0x6641e78105076e) (w 0x15dc1d447cb8b8e 0x1f3614b855109d6 0x171c1f187cb04c2 0xd5c2e882ff0f8a))) (q (q (w 0xd242e9838b04e2 0xe2c13887cc8f8b 0xdbc1d347cb8ba6 0x162c26e85590552) (w 0x1c5425182390842 0x17342ec85770b5e 0x156a2acc4790716 0x1f415480070f66)) (q (w 0xcec0258051062a 0x15442b4829b066a 0x1f2c17c855909d6 0x17342ec85c304e2) (w 0x10823d9c5d30716 0x11e438a84a30472 0x7bc06480d48f97 0x7ac11f87ba8193)))))) (q (q (q (q (q (w 0x176c05485cb0192 0x2a604d85cd0b86 0x137c05480210271 0xc54154855b09c2) (w 0x15a419a833b0626 0xa4c2ac84eb0a2a 0x17342ec810505f2 0x3262f0838b093e)) (q (w 0x98c14e87a30ab1 0x169c24741eb803e 0x16ac16082c309e2 0x162c2ad87cb0552) (w 0x136c26f84dd09c2 0x176418983150152 0x178423c849f0b9a 0x156416083a484c7))) (q (q (w 0x15a427884eb0aea 0xcea149c38b0ace 0x7ac149833504c6 0xe2c13887b30192) (w 0x4d2064c5e10ba6 0xea42bb84eb0a2a 0x1b403c41eb832e 0x16dc131801b00d6)) (q (w 0x100422780ed03d6 0xedc1dd83350676 0x9c413082950526 0x17741c58043020a) (w 0x7ae2e885c70bc2 0x15dc2ac83730749 0x137405542638716 0xcd2055c00709b6)))) (q (q (q (w 0x14429380ab00fa 0x15a414c833b0096 0x7ac13184eb0aa2 0x17342e1810504e2) (w 0x171c2f0838b0ba2 0x7bc107848a8097 0x643e081bb08e2 0x138426f80a90036)) (q (w 0xc5404d82a90ab6 0x15a419a833b0626 0x12c17c855909d6 0x39c13885c70192) (w 0x17342ec85db020a 0xb4c15982ab0ba2 0xa3417382e105d6 0xe2c24f804304b6))) (q (q (w 0x122a00dc5e10ba6 0x1f0c00d404b8426 0xf043e285dd0992 0xb9c3d58475020a) (w 0xd242e9825b051a 0x10c1e883cf06ae 0x89c2e0401b84e2 0x2a63a7852a80fb)) (q (w 0x2ae278852b03bd 0x742064c07d0bc1 0x12f406441bb8366 0x1eac23a801b0bc6) (w 0xd242e9828d05ce 0x10c138825b06ae 0xe2c19a401b87a2 0x7ae20383b68193))))) (q (q (q (q (w 0x76a131c4070771 0x3ec1dc4293835a 0xb0e3a884a6852b 0x34c068820d0499) (w 0x83627484e681a3 0x1e52042c1b70109 0x52c1dd8169089e 0x5a610180fb0772)) (q (w 0x11c2126c1b3039d 0x15f42b643a58372 0x57a247c531089f 0x15d41d344db8372) (w 0x137619a856709e2 0xeaa273c2ff0751 0xcfc25c44e985fe 0x15a611086648ab3))) (q (q (w 0x79c2b6c1290406 0xa3417384b90302 0x96c1a4847506ae 0x17aa2c5c04301ce) (w 0x80c2d3c221044e 0x6040f381290bb3 0x96c14682e70972 0x162c198804301ce)) (q (w 0x162e1e8835708ea 0x4a23a7c3570519 0x57a0a1c17d0286 0x7ec2b44795890e) (w 0x15a4073856c8ad3 0x14643cd81388ad3 0xbfc14e855509da 0x1b34207805907c6)))) (q (q (q (w 0x5f408d84570c96 0xaac170856902a2 0x1b2c1ab828d0d66 0x10c082827104b6) (w 0x13b624683cf07a2 0xbfc02c83e30f51 0x123c0ef456984e2 0x2940d6833b0adb)) (q (w 0x1ece1ab867a8f57 0x15a23ddc6430ad2 0x149c34345698716 0xa3417084570f83) (w 0x1f0e138825b06ae 0x5f43e185270f75 0x41407382710252 0x1d123ddc38b0086))) (q (q (w 0x8842f547c58442 0x1f2e2ba83a706ee 0xcd4189804b08e1 0x3543e584f10ace) (w 0xa3415982b505ce 0x1234138825b0522 0x1f14148828d05d6 0x79c0f481e503f6)) (q (w 0x10c12d838b0f76 0x12e1e884ed079e 0x15523e2c2270c09 0xa743e5c5190afa) (w 0xf8c17f87cd8276 0x12c3e247cf8332 0x1f0e3e187008097 0x1f1629382210cb9))))))) (q (q (q (q (q (q (w 0x13ec05f808f0c09 0x6b40ef852b09e2 0x1f143468675014a 0x13b4025811f0406) (w 0x1412025c10504e2 0x141606284ed89de 0x162c00d83490095 0x137c003404b88ea)) (q (w 0x1c44062458b89c2 0x1f1602980c28e23 0x7ba3e8c2dd0b21 0x136e073812309b6) (w 0x14523e9c1b30399 0x13bc28d45158e1a 0x13be27785328a37 0x57a299c1b70031))) (q (q (w 0xf8c14e470d8236 0x1f5e02c87d585fe 0x19ba3dac7b5029d 0x53a3ecc0590f9e) (w 0x118c0ed47db8a42 0x1f7e02c829a8fbb 0x14ca2adc55b0551 0x3e60ea81cf01f2)) (q (w 0x14ce17f80590ca9 0x15e42cbc5990b2d 0x1f8e1d5844b0fc3 0x1f9625e84c30dfd) (w 0x1f9438384c90e01 0x1f9e02c87ce8fcb 0xae40af840b0771 0x4a424284870282)))) (q (q (q (w 0xcfc0c081e70966 0x39c12d84750ab2 0x16a427e47e98086 0x87c2f945298a52) (w 0x1fae01381ce8b53 0x154a011c02300d5 0x1fb628085538b32 0x17f2041c083037d)) (q (w 0x1fb406245fd843e 0x1e4422f87688fdf 0x15d4278852b0b56 0x1f9c32147f18752) (w 0x1fd60fd87d28fe7 0x93a3fbc4090935 0x1fbc3ea47f98a76 0x1c3c1d547ef80b2))) (q (q (w 0x7ec38947fb818a 0x1ffe20483b88ffb 0x1c8e0f087230185 0x135e26c84d7000d) (w 0x140426cc5990a2d 0x15b62b683389003 0x1ff2401c0a5035a 0x1e52402c09b045e)) (q (w 0x87c2fa479587e6 0x202605080c2900f 0x13fa405c21f0c09 0x2fc29d880d8b42) (w 0x11fc25a480f849e 0x50e07381429023 0x1b32409c25b0e9d 0x1e3422b864b0fce))))) (q (q (q (q (w 0x1e3613882e1050e 0x1e3440ac3491025 0x6c1e88043020a 0x20663f386c2902f) (w 0x41413887bb0cb6 0x115c3e187bb8662 0xcc41ab828d05c2 0x46c0918811102e)) (q (w 0x41412d818102fa 0x46e00d83d10086 0x1f0e238831f0931 0x5e421082330fa1) (w 0x17fa3e8c4a3094e 0x205e27d80c5011e 0x5843e885ab09e2 0x1f0c23b848302be))) (q (q (w 0x19bc32a838b00b2 0x1af437686310e02 0xad416982e108ae 0xf0412d8357051a) (w 0x7940fd8331079e 0x46c09481e71022 0xf4423a804301ce 0x9fc2d447c38036)) (q (w 0xbfc3a2874f1037 0x7ec12d85750752 0x11d402180e70252 0xa8420683b6903b) (w 0x120412d828d0572 0x207e1f9848302be 0x3bc06285290389 0x137c00387270122)))) (q (q (q (w 0x186c0a7852109c2 0x312077c7e70e8a 0x13fc294c091009e 0x15dc26f84eb000e) (w 0xbfc29083a909c2 0x181c3208649029e 0x58440f827f01de 0xfcc24183e702be)) (q (w 0x11c425182330472 0x119418b87170146 0xcec12a831308ba 0x13c42b385ab066a) (w 0x414138838b103a 0x7940fd8331079e 0x11d402180e70252 0xd5c40c40ef8036))) (q (q (w 0x1f0c07781e58cb6 0x204400d810504e2 0x39c08d812903ce 0x3be1e884750086) (w 0x1e140d481670ffd 0xcc412d828d05c2 0x46c1e783570086 0xa32077c0ef07a2)) (q (w 0x96c22b835705c2 0x137e40586748237 0x1974270c21f0bd9 0x1eb426f852709d7) (w 0x9c412d828d05ce 0x47c10183570662 0xf44021810501de 0x201c33240ef88ea)))))) (q (q (q (q (q (w 0x80c077834909ff 0x1e14366452188ea 0x204c35982e10fce 0xd5c29083490c96) (w 0x10c082827101de 0x1c5a077c01b07a2 0x16ac064833b100a 0x13fa290c38b0ace)) (q (w 0x1aca27fc3490716 0x15de366864b0fce 0x1f9c320821f0bd1 0x206c3a2472784e2) (w 0xa3408f81050e4e 0x30a393c04304b6 0xc4c04d80c90e66 0x6e411f847109b6))) (q (q (w 0x48c073815f0906 0x32422e87d08e67 0x205c27885670b56 0x19bc02c873302c2) (w 0x195435e86ed0c62 0xad416985770e4e 0x11cc1a48357051a 0x4141e0827104b6)) (q (w 0x13fc26483cf0086 0x13c608f801b01de 0x1fc2220c4410751 0x17b42f985ff05fe) (w 0x19bc17f86628b57 0x1972393c7f1043e 0xd5c2d58727043e 0x132408284ff09e2)))) (q (q (q (w 0x12f426f44f181de 0x1b0a26fc0ef09e2 0x80c07c44f186ae 0x79427fc0e701f3) (w 0x123408282710fca 0x39c0218777097a 0xd2414641e584b6 0x15a43e045ab84b6)) (q (w 0x15a608282710246 0x1c9e073824d0251 0x48c2b485270cf5 0xa1c2bb84730e4e) (w 0x41413883570b56 0x39c02187770992 0x3bc26f81e504b6 0x1aea2b4c12f0036))) (q (q (w 0x16b4290472786ae 0x1fc41d487f30aea 0xbfc14385770716 0x19541ab86490b56) (w 0x13fc021810504e2 0x137c3bb81e50ad2 0x39c12d80ef0992 0x3e2077c01b0086)) (q (w 0x96c07380430eee 0xce423281de81f3 0x137e13783ba83cb 0x79227fc7bb0dfd) (w 0x13fa0f2c52b0ace 0x12c25c878d0236 0x3bc1e8810508e6 0x10c12d828d05ce))))) (q (q (q (q (w 0xa400c411b8036 0x75423781b7065e 0x10c3bb811b039e 0x60407c825b01ce) (w 0xd241ab812302fa 0xaac1d080ef0702 0x96c1a4828d0566 0x93208dc04306ae)) (q (w 0x3e408d812903f6 0x10c073825b0eee 0x13fe05281e48237 0x17d2290c0910189) (w 0x88434545678456 0x4fe09f83b88ad3 0x8842bbc21f0c05 0xea2399c0ef0b57))) (q (q (w 0x30a3bbc33b0eb6 0x1e406c47858fda 0x192c1c5865a8f1b 0x8942d987d08f77) (w 0x11e41d3857b0afa 0xddc2f5457b8716 0x130c33a857b0f83 0x198c32087d90fce)) (q (w 0x1994339860b0cd6 0x9c41e081050e66 0xb4c08d80ef0036 0xeaa2bdc27f050e) (w 0x130c33782ff0f82 0x16b42ba85270cea 0x198c32e80a503ca 0x47c39986650ce6)))) (q (q (q (w 0x6c13881050af6 0x9fc143811b01de 0x15ee2bb86728037 0x46c077801b0096) (w 0x12e282857e8037 0x6c40a40ef810e 0x1dda00dc35b0086 0x16b4289411b85fe)) (q (w 0xd8414645058a56 0x84c10884708a57 0x14ae173852a8427 0x78e0f1848f0671) (w 0x11d2247c10103a1 0x14ac25c4733840e 0x1b7a295c25b0ab2 0x81c09447c186be))) (q (q (w 0x14ac0c0847503fe 0x7fe02180e70f82 0x1e409a80530b79 0xedc1dd82d101da) (w 0x16b428981990a57 0x115c05286d903ca 0x1754326867f0d8a 0xd7415182a1054a)) (q (w 0x121417382b9051a 0x6042ac84b50972 0x414094815d0306 0x50c12d827101ce) (w 0x88433341e58086 0x1f0e1a986dc8f83 0x1f6623f87d18b4e 0x13e612784f903c1)))))))) (q (q (q (q (q (q (q (w 0x12cc173835d0519 0x6c0f2877f0fb2 0x10c12d83d1079e 0x1b143d586668fcf) (w 0xe0c3f385d50cfe 0x9c408287d90966 0xf4400d81e50efe 0xfcc3f441e5879e)) (q (w 0x794143839d0966 0xeda0f2c3d1079e 0xae414682a10816 0xfcc242879505ce) (w 0x79c2ac84b50972 0x96c07381e50246 0x11d41e883cf0086 0x15661a986de83cb))) (q (q (w 0xf4400d81ff03ca 0x7fe0fd847483cb 0x145c2cc85010189 0x1eae1f1813b0a2f) (w 0xeec3ecc2cb0771 0x156600d85588fcf 0x12f436b83cf0f6d 0x155414d82610556)) (q (w 0x16409d85190afa 0x130c36c83e30332 0xd6c2ea827f0d6a 0x131400d810504e2) (w 0x17da3f4c1e50ab2 0x9242ac47ed811e 0x12f411086dc8fe7 0x6c0f28559098a)))) (q (q (q (w 0x1ff41a0874e900b 0x96c3f988050cce 0x7942ac84c50086 0x1e23a7c7e90036) (w 0xedc2de802305a2 0x98417883030776 0x15f42aa829b053a 0x121409d82b90a32)) (q (w 0x1ad425d805907c6 0x96c1388283067e 0x8e2ea812f0dae 0x16b4289852b0f6d) (w 0x13fc15282a30542 0x9c401186c5051a 0x1b5c1e883cf04b6 0x1fa41ad85d50332))) (q (q (w 0x6040c1817d0cfe 0x1b6425e874f0252 0x39c09781050986 0x7942ac84c50086) (w 0x3e43e040238036 0x8c32684bd0dba 0x6c0f28559098a 0x3e602c87aa8047)) (q (w 0xf8c0f2c0590275 0xa8e23083c48507 0x104c25143038672 0x13fe2d085ae879f) (w 0x1fd2295c3b107ad 0x1aa22aac1b30fd6 0x14c2dd45598162 0x10c0f845bb80b2))))) (q (q (q (q (w 0xba421d46dd8082 0x1eae23083c88e9f 0x16523e0c3b107a9 0x160c22287e98b42) (w 0x13fc2c147eb878e 0x16162cc858489ff 0x10441edc27107b5 0x15463f485508fe7)) (q (w 0xf5a3f4c3fd092d 0x119c25a48058072 0x205e23681cc9027 0x1b240cc46d03a1) (w 0x834003481b85a2 0x9061238240841b 0x91c25a818503d9 0x6040f8424788fe))) (q (q (w 0x12a20c0c1b30e26 0x154422447138ed6 0x41411781f28ed7 0x207e2098444903b) (w 0x7b22a0c5430a81 0x59c0d44821845e 0x16dc0cd85dc9047 0x209601f81ec8b6f)) (q (w 0xeda2c1c5a10b05 0xf4a2d0c3ff04ce 0x10b43ca48278762 0x17ca216c4b9096e) (w 0x20ae3608829844e 0xef2416c541049d 0x90c25b482f88ce 0x4aa418c79502be)))) (q (q (q (w 0x3a40df412b81ce 0x122e1f9848a837f 0x10e221ec3ef0879 0x96c147443987de) (w 0xa3612d828c851f 0x4b2094c0e70251 0xfbc21d412d81ce 0x103e1f6840e8877)) (q (w 0x20a081c0e50205 0xfbc3a740838422 0xfee1f283fa8423 0x45a08cc0df0231) (w 0x944132411781be 0x9f6129827c84cb 0x1082211c3e70845 0x374078442187ce))) (q (q (w 0x3ce06e80f281e3 0x1ee22aac1fb0aa9 0xe4416d474f87da 0x1396272800685b7) (w 0x53a003c4e3000d 0x147c0a744e38a3a 0x53e291814e8a3b 0xaa228fc55d0551)) (q (w 0x158415445238abe 0x16b42b182de8553 0x13ce2cc84f285bf 0x13d2281c57d0a05) (w 0x168c27144f58a86 0x14762d2851c89c7 0x143a284c59f0a11 0x167c2a3450f8b3e)))))) (q (q (q (q (q (w 0x151e2cf85488a87 0x1a2a4c58d0a95 0x16340a740078b1a 0x147e2c6851e829f) (w 0x13922a5c5730a99 0x15cc29144e58ae6 0xac615880188a47 0x6212ec25d0031)) (q (w 0x185400c425984b2 0x96e12d80188a9b 0x6212fc25f0031 0xadc00c42ad855a) (w 0x15763238018856f 0x622afc6910031 0x1ac400c45618d5a 0x15ce35280188ac7))) (q (q (w 0x622bec6950031 0x1a7400c458d8cf2 0x167e2e780188b33 0x622d1c6990031) (w 0x17c400c45a58cc2 0x5e00b82b88033 0xae22d6c6190571 0x4c15c400d801a)) (q (w 0xae631785ac8027 0x1532041c0e90105 0x3ac12f454d81b6 0x1576304855c84bf) (w 0x15822afc61d0abd 0x18fc2b145618c76 0x15ce31985728ac7 0x16322bec6210af9)))) (q (q (q (w 0x18a42cc458d8c22 0x167e2e2859e8b33 0x16922d1c6250b45 0x179c00c45a58c1a) (w 0x136e26d81f28033 0x3400980170d51 0x47c1eb45ad8de6 0x16d427781dc8b9f)) (q (w 0x3ec0db81d08be3 0x198c13b866883a3 0xc5c13c858a8c2b 0x112a30cc3370676) (w 0xc1409e862f8f92 0xa7a323c19b00a6 0xe0c1a1466185fe 0x42408787b48cf3))) (q (q (w 0x1a5623f84b68d23 0x1a661fa84110889 0x1e0a34ec09d0b15 0xbf415446a5870e) (w 0x23406246ad85ee 0x30c0ec813a8d63 0x10441c184b283b3 0x112425083a88f07)) (q (w 0x37c06e81368943 0x146c27681d88f6b 0x15fc2ce84a083b3 0x148c2c483fa8943) (w 0x16260d881dc87f7 0xe1c1d3409d813a 0x1f2623281dc8f73 0x1262419c17f1045))))) (q (q (q (q (w 0x53c29a48358906 0x1c27b422d845a 0x13de1b887b8800f 0xf2229ac2cd00d9) (w 0xb3c24c47b9821a 0xe6c1ca85ac906f 0x20ee04484e49073 0x1a7241ec3f50885)) (q (w 0x164061469d8142 0x1cde39f8736907f 0x2be05780b50d51 0x12922acc0b90ab1) (w 0x1a52420c17302ea 0x5c40f048438492 0x1c049417382e6 0x24e02c8138800f))) (q (q (w 0xde2422c2f30ab5 0x147c2c585710112 0x11a424c48478ab6 0xf9c251484983a6) (w 0x11f425343eb87d6 0xc64197484b8466 0x213e02c829c909b 0xe341d482d70945)) (q (w 0x2146014825885af 0x4f2404c0471011 0x2142429c0c51002 0x2dc0fa485181ca) (w 0x11f623e84a490ab 0x1d3242bc4050ecd 0x16442104859897e 0x164638780c28843)))) (q (q (q (w 0x64e0c681930a49 0x216e214812307a9 0x5c00680130af9 0x1e9414f485d8d96) (w 0x14dc11e47a58752 0x93c3c9813a847b 0x1e4e11386008a6f 0xeaa42fc3190685)) (q (w 0x212c3b947a78f4e 0x218e11f815e90c3 0x93a432c73f0951 0x1c8439b47138e26) (w 0x14042a9829e8e6f 0x21a6086813890cf 0x20c2435c483092d 0x215c34a87ad030e))) (q (q (w 0x4e6400813890af 0x161a436c2610535 0xe1c291458789de 0xe1c2ad486f871a) (w 0x21942ba4387871a 0x21c625e876690cb 0x4ec400c8010185 0x21d625e869490e7)) (q (w 0x7662a081d9049d 0x21de0cc83a90afe 0xe9a188c2e10621 0x3940e6487986ee) (w 0x1c3c1d4487b81d2 0x6243fc0c510fb 0x25412d48818132 0x220604a88809107))))))) (q (q (q (q (q (q (w 0x4a239bc2370e6d 0x22161eb83d3030a 0x93a3fcc80d0ff1 0x8dc39b88878a72) (w 0x222e08684f89113 0x10e2446c10d0a6d 0x20dc438488f830e 0x11e43c4824e906f)) (q (w 0xe9c3a884a28f13 0x100c1bf873c8ea3 0x8d408981da8807 0x1a7408a81de83b7) (w 0x1cf629287db09ca 0x94c12882970d1d 0xf4c01183d49123 0x122a449c49f0047))) (q (q (w 0x110a256c4ad041e 0x16cc25448958b2e 0x201601b8804912f 0xcda44cc2770f51) (w 0x1d6c19b489b88ba 0x9d41e2475b874e 0x104c2544275882a 0x11243f083aa913b)) (q (w 0x225644a8578913f 0x1c221e5c5930795 0x3fc1dc45938f56 0x6c1ea47ab8802) (w 0x113c44b401b87a6 0xee244bc7090826 0x130c23a48a18762 0x22961d883b69147)))) (q (q (q (w 0x14aa453c26107ea 0x26424748a984e2 0x6cc41287fc891f 0x22ae2648474904b) (w 0xe9a456c03f0259 0xec400d42c38586 0x9cc16d82de915f 0xb6e39f871d0832)) (q (w 0xf2216fc7550789 0x160418147558eaa 0x153c14e43038e3a 0x22ce18a875a9163) (w 0xce245ac36f070a 0xec423848b7814a 0x17be04785ee9173 0x2fa45dc08f017d))) (q (q (w 0x16432245ef8bde 0x1ce245ec2030186 0x1abc45fc38b046e 0x95445b80a5097a) (w 0x104445748c184a6 0x16cc34d84a91187 0x22da44bc44f112e 0xf4a462c25504a6)) (q (w 0x1ee2463c43104fe 0x95e1f0825704a6 0xd0a3b4c4790ed1 0xff41dc47b9816a) (w 0x102e20581029193 0x772465c41107b1 0x197c466c1ad046e 0x11d427784ed117a))))) (q (q (q (q (w 0x173406480a50ade 0x1a3c1a9835b0d2e 0x22f6349825504a6 0xf8c0cc876b052d) (w 0x104421286a305fe 0x11d41038645115e 0xd841af868f0d2e 0x20c21afc25104a6)) (q (w 0x1ddc28e838302c2 0x1f5c08b850d0462 0x109421986a305fe 0x1a7c30986a10c2e) (w 0x15ac2a983c1000a 0x15bc27781dd02ee 0x2941298255116e 0x12cc44784b6800b))) (q (q (w 0x147608685268a1b 0x184e46287330b99 0x1da234fc2210cbd 0x1e7c26186af0716) (w 0x132435786ab0192 0x1cce12a82530986 0x21aa144c2890685 0xec41dd476b87fa)) (q (w 0x21ae05288cc8f3f 0x184a447c3530d4d 0x1aba309c6770e3a 0x29400287770716) (w 0x197c2e681ad1006 0x22bc23a877f040e 0x153c44883dd0d36 0x94c34782ff0c26)))) (q (q (q (w 0x223c34b867704aa 0xd7c34d400586ae 0x32412b85cd0d5e 0x153c38e8581118a) (w 0x1a3c17f83e31122 0x94c002864506ae 0x223c34b867704aa 0xd7e0cc8448800b)) (q (w 0x14309c3490d25 0xcd444b868e800b 0xe2c12a825306c2 0x8dc26888c10b9a) (w 0x10fc4478697093e 0x1732401c677000a 0x224633b88c506b6 0x19141d881690d3d))) (q (q (w 0xf741f180450d36 0x15ac2a982970532 0xd5c34782ff1122 0x200c35784bd0d56) (w 0x1a5c12886a104a6 0x163098005111e 0x1ccc3bf85ef0cbd 0x13b405280050d46)) (q (w 0xd6c2e688c50ade 0x17be33b888f0d2e 0x22bc21288bd0d5d 0x17bc32282570d36) (w 0x1ccc462856b0b0a 0x1435186770662 0xd5c347835b0b9a 0x16309888f0d2e)))))) (q (q (q (q (q (w 0x215a12bc425115d 0x10bc22945ef897e 0x1600286a6885f 0x7c2309c4cd0ed9) (w 0x8bc4164677823e 0x1a7e1ad86a68d2f 0x77a350c32b0775 0x5fc21d46ab8e76)) (q (w 0x3ec0da81cc8e67 0xa601481029007 0x173a416c4c90ed9 0xf7413a48578762) (w 0x4c00b859e84eb 0x772447c5db001a 0x1c7439080a50e76 0x225e16a827c9123))) (q (q (w 0x22f611b838b0f15 0x221a293c2770a4d 0x7442a648878e42 0x153202fc05f00ce) (w 0x20942aa81cf00fe 0x218a033c1b30ffa 0x36c12281cd01fe 0x19c0fd81b30c56)) (q (w 0x89c2f2406783f6 0x7461ab861a81b7 0xf222a6c2ff0f4d 0x38e07180df04ee) (w 0x18d2431c35b0b85 0x37c049406780ce 0x48c3e0409381ba 0x1f0605b834281bb)))) (q (q (q (w 0x3123b1c763066d 0x6643da48c180a6 0x22861fe88a08f6b 0x77a462c3530c69) (w 0x3fc3ff48cf814a 0x234e1a4861e91a3 0x140c061805903a1 0x234c05281df0a62)) (q (w 0x37c23a82050b86 0x181c033860f01c2 0x109440842058efe 0x816102863491ab) (w 0x170a46bc4bd0c69 0x187c1ad88bd014a 0x113c46286230692 0x1e4427785b50a62))) (q (q (w 0x19c30780df01c2 0x81446b863d0c6a 0x26c1388678840b 0x231626284748cf3) (w 0x38607080df119d 0x11423a881902d1 0x140c05f80c3010e 0x81431580e10a62)) (q (w 0x187c05280fb0406 0x233e033860f0692 0x128c1e788c30c4d 0xd6c46785c291af) (w 0x236e1c584a291b3 0xd8430d48dd88f2 0x11242e182ff06c3 0x146c390859d01c2))))) (q (q (q (q (w 0x183c0cc87b50a26 0x188c46c860700ce 0x237e1a4861f06a6 0x38407183610b85) (w 0x1ed428987210b02 0x236430380670c1e 0x189a1b0c3490c3e 0x237c2088361115e)) (q (w 0x17a1b0c3530c46 0xec40b485c3018e 0x189c101877f119e 0x18ac1f183dd0c0e) (w 0x17e0e88361040a 0x18f430384c30efd 0x16d406188bd00b2 0x14c42778503089e))) (q (q (w 0xd6c2e180a501c2 0x17c31883570c36 0xd2430f83530c46 0x17e31a80670c1e) (w 0xf54033c2e90519 0x74604785e4818f 0x18c2102c269065d 0xf841f1862704ae)) (q (w 0xd86055851284af 0x1cba2f2c4251125 0x7f423a44cd899a 0x140c0e880be8c3f) (w 0x182c07080a50a62 0x74406240e180be 0x16402f860b0a06 0x146412b809280bf)))) (q (q (q (w 0xc9c452405f80be 0x189c0e8c82d07fa 0x24c1f183e10c62 0x24e1ab861b0c0e) (w 0xbfc1b6882d0c61 0x14643ae83a9074e 0x17c31e838b0126 0x38430781fd0c0e)) (q (w 0xd6c2e183570c36 0x188c06d863908ea 0x9c4064405f86a6 0x189c46b885708ba) (w 0x132431880e301c3 0x17c25e863d0716 0xd4c31180db0c72 0x15d439f85810e3a))) (q (q (w 0x38c1ee80e081c7 0x146c38e873f0126 0xea4307857f0aea 0xd5c30d82ff0fe2) (w 0xe2c264863101be 0x18e402f84bd0c7a 0x218c1a9862301b6 0x24e15f837880bf)) (q (w 0x32202fc05f0c69 0x36e16b82d508ba 0x37e19d87f30ec5 0x10f202fc05f11a5) (w 0x386229845905ca 0x173202fc05f0c69 0x7ec41240e38d3e 0xb5625f88d484af))))))))) (q (q (q (q (q (q (q (q (w 0xfea16bc47f106d 0xe4416d43fb87ca 0xb5e25e82d685b7 0x1aa216dc2f505b5) (w 0x20ea030c65700c2 0x17421c8c05f011a 0x127221ec5bb0f62 0x1c7435545bb8596)) (q (w 0x27c19c45c38e42 0xf1a2e6c277062e 0x9dc1e246078fba 0x30605280c08c17) (w 0x1272307c47f08e1 0x27c19b461b880a 0x189e13b83388c47 0xcba315c0991105))) (q (q (w 0x77a150c62b0542 0x3ca0d8c0a70362 0x206426f45078a0e 0x12ae25584708c63) (w 0xf3a31ac4bd0f59 0xe3c25146398ea6 0x102424a447b88f6 0x11ae235832e8c7b)) (q (w 0x1a7e1d482bf074d 0x135a348c05f0d21 0x17c10644d780be 0x162e02f858a841b) (w 0x1492272c05f09c9 0x17c16e452580be 0x1aae02f87da85bb 0x53a271c05f09c5)))) (q (q (q (w 0x17c30c414f80be 0x1eb602f88608c33 0x64a3b9c05f0ee5 0x17c116419380be) (w 0x1ec602f8846845b 0x1a72003c05f000d 0x17c39e469d80be 0x177c1a586ce80bf)) (q (w 0xd241ad85d28697 0x132430f434b8696 0x139428881168e7b 0x24c28f85708f6b) (w 0x147e39481f08127 0x168a3edc2ff0891 0x1b5c00b800d0026 0xb2616485ba8fbb))) (q (q (w 0x8f22ddc0e70e19 0x7dc3e9414f829e 0xe241c2855a847b 0x1f4e12084ba8e1b) (w 0xf6a3f8c099065d 0x2940ee43db820a 0xfcc24b47f3835a 0x1f2c09e481987da)) (q (w 0x20b601c828c904b 0x20de1ea804307a5 0x1ee241dc3f107de 0x11e439647b98516) (w 0xfb43cd8136908f 0xfe43b9479b87e2 0x2186231860a87f3 0x7ba431c4b50df5))))) (q (q (q (q (w 0x170a441c1ed115a 0x29419d48ad814a 0x77c23288b6919f 0xee401483b691a7) (w 0x23561f883ed02ae 0x1b5c267830f08a1 0xe2c052888891af 0xe2c45f833a9113)) (q (w 0xfc41f6829491b3 0x1b5c00d86f2852b 0x22da46fc3f107de 0xd7414648e18f92) (w 0x1bcc41d83d3069a 0x237c1f882b507de 0xd3614a866c856b 0x19b21aec3ed10e1))) (q (q (w 0x8841a648718442 0xd36379835d0dee 0x19b21aec3530de5 0x17f60f681b30bfa) (w 0x1c7439f87170e11 0x17f4117824f0a72 0xe2c444868503fa 0xd5c36585db0d76)) (q (w 0xd7436b834906b6 0x1bcc15a86e30316 0x23521a6c34d0df6 0x16429b435d83f6) (w 0xd3c29386ca8a6f 0x43411b85370bb6 0x1aec1f0835d0d0a 0x1144187830d0dae)))) (q (q (q (w 0x62c1f683ef08e6 0x69c32982b50dc6 0xc360ae81570352 0x1b2a1a7c38b1131) (w 0xf841a7835d8692 0x1aec02c82b50dc6 0x1c521a7c35b0bb6 0x1a142fe822f0ef6)) (q (w 0x1bdc1ae88890716 0xd3c17884510992 0xc340c583ed07de 0x6a41ad85db0ca6) (w 0xd5c0ae8157069a 0x69c1f683ef11ae 0x5740ab834d0352 0x8641128772869f))) (q (q (w 0xd3e1a786f28a4f 0xfbc18784c708a1 0x9dc2c9430f87da 0xe0c178875e898f) (w 0x12d42598451045e 0xc3c36b86f30986 0x69c0d4834f0df6 0xfbc1f98157069a)) (q (w 0x69e0c583ed02ba 0x4da187c0590279 0x1604263434d8d22 0xfb409f434f8e3a) (w 0xa3a09fc1a707e2 0xd3c28944b38086 0xf8402c838b0276 0x62c1ab86bb06ba)))))) (q (q (q (q (q (w 0x1bec26786d7020a 0xd6c2ed86e30986 0x69c0ae81570352 0x4fc32986f3056a) (w 0x79c186886282af 0x4ac1f783f308ea 0xad40d3815d027e 0xee2095c1570de6)) (q (w 0x235209fc3f107da 0x4a20abc1ff03fa 0x1bda0d3c3d51076 0xfbc0d341a99032) (w 0x218a0aec3f102ba 0xfbc1f9822f046e 0x6a41018870834f 0x14ec3e3879a8353))) (q (q (w 0x4341ef8199049e 0x6a4329815d0dc6 0x4ac22986ef034e 0x55c34283ed07de) (w 0x1604305415788ea 0xea431c857508b6 0xe2c20982ff07ba 0x1cec2f884a882bb)) (q (w 0xe2c0528237117e 0x1b8c0ae8726834f 0x1bbc1f883ef0036 0x1b5c25e86fb0992) (w 0x6a61ae81570996 0x9dc02c8825109d 0xd5c36586bb05fe 0x6641ad85db0692)))) (q (q (q (w 0x4fc32980ed07be 0xfbc44986e3052a 0x1b5c26186ef07e2 0x1bdc4388157098a) (w 0xf843d2413f8352 0xe2c02c86e305e2 0x1b2c35d801b08aa 0xd241ab86d709a2)) (q (w 0xfc41f683ef06a6 0x176c0d481570256 0x194c13086fb06b6 0xfc41f68295076e) (w 0x88437b412b827e 0x4ae095866d0352 0x236439d83c30f5d 0x8dc0d3838b117e))) (q (q (w 0xbfc3b8413f814a 0x6a61c184e682af 0x160c38484610c15 0xe2c46e85af0f3a) (w 0x1ce439d85f083cf 0xa5611b80a50ed2 0x182a15ac7a1079d 0x16bc230830d8b06)) (q (w 0x9dc20983cf056a 0xd3e11b888c856b 0x40a01ec03d051d 0xe2c4674027804e) (w 0xe3420e84a286bb 0xa7e02c829e87db 0xe9c1d4836f0d59 0x27c051820c87df))))) (q (q (q (q (w 0xbc01688d287e3 0x8cc292402d814a 0x116c1e342338472 0x107620983cf07e7) (w 0x1bca229c36d0755 0xcc09d412b8256 0x4f2017c27d005e 0x8dc252427d80a6)) (q (w 0x10cc125881088ab 0x107440e889c8947 0x131609383d6883b 0xefa263c425104d) (w 0x11fc3f444cf87fa 0xec421283d489cf 0x14de23383b68a27 0x112a053c0a70b11))) (q (q (w 0x4ac0af45898332 0x136e09584da82bf 0x1eda0b4c12b02d1 0x4ac12045938256) (w 0x176e09588308483 0x4a006c12b0019 0x4ac00b40138256 0x17be09585ee802f)) (q (w 0x16ea2f8c12b0fa5 0x342d2412b8256 0x17f611a85248b77 0x16ee00b80130b75) (w 0x182e00680170ab9 0x1d9a329c24b02bd 0x874292466d8812 0x89c2f44685842a)))) (q (q (q (w 0x139e25f84e68d77 0x1e7a11ec0fb0479 0x68c0af46cb81f6 0x8fc0af419f833e) (w 0x4c00c46d7848a 0xa9a00cc00d002e 0x4c30546e3858e 0x19dc23685ce8c17)) (q (w 0x29c0bb81168ddf 0x67c0a446f38362 0x2b405985a28def 0xa940dc86f68b47) (w 0xa9608f86ef0cee 0x1bbe07486770c51 0x1cbc29bc3fd0a6d 0x31e06383d68def))) (q (q (w 0x187a37dc21107a9 0x1f8422447178996 0x52641681488e4f 0xba40af81a3054a) (w 0x1ca42e781870422 0x7c40dc846d03e6 0x3de07b87fe8347 0x7de0fe81f70ce1)) (q (w 0x16b2152c755116d 0x9cc4584739872e 0x1ffc0af42db85b6 0x52c0be8803102e) (w 0x10cc449414b828e 0xee4165840e8e77 0x1d562a0859c8597 0x52e07d87810295))))))) (q (q (q (q (q (q (w 0x57a38ac2390e29 0x73c0ea81b501ea 0xbdc13d877681eb 0xfdc1fc47698712) (w 0x1dee40280c687f3 0x11d23aac755049d 0x22ac33744cb8996 0x1e863fc80c28f37)) (q (w 0x93a02ac055033a 0x2a4274419d8322 0x10de21b84ba8153 0x1ce23d7c8670185) (w 0xec42f24739873e 0x161443081dc8f6f 0x189c2b7856b09de 0x18d411784110ad7))) (q (q (w 0x47c063462790ea 0x215c02083b10fa7 0xc3618685ae8fc3 0x19dc0f984af0e51) (w 0x1b7412d41f3823e 0x2b40598560895f 0x1ca645384428dbb 0x9dc384845b05bd)) (q (w 0xc141d542df856a 0x91612281f48ff3 0x232a3e9c0b30fa5 0x874078481984e2) (w 0x8c42fe40f1838a 0x17f623f863c838b 0x133626684671191 0xe0c1c588430e09)))) (q (q (q (w 0xb7e20982de8c7b 0x207607288c90c65 0x20960af8435111d 0x10d417682ef01a1) (w 0xcdc04d841c81a3 0x107638e85810e7e 0x11fc25a82ed0d29 0x19e0338884905b)) (q (w 0x14aa418c5970fb5 0x16ea41dc271020a 0x19b42ed484f86ce 0xeea430c6950496) (w 0xf5a135c26b0202 0x4c2af46fb8df6 0x1b9a431c017001a 0x26c06a486787ba))) (q (q (w 0x7ae13381ea81ab 0x2062438c0090205 0x90c3294819820a 0x147613b851c8487) (w 0x210a329c4391021 0x5bc3b9488d8706 0xe7c431489985a6 0xe5c30548a7872e)) (q (w 0x232e29182329163 0x20b416b884f0931 0x11fc127822f10ea 0x233e02380c2909f) (w 0x194a43fc05910fd 0x27c3484653905a 0x234e1fa85888d23 0x1272122c1230489))))) (q (q (q (q (w 0x14ac37548d58812 0x3e41388277020a 0x1a1246bc1990fde 0x1f2c33048d98322) (w 0x37621980dc8f97 0x14d246ec70b0ce1 0x3ac40e4025804a 0x17be1ce85ee8a6b)) (q (w 0x3d20f9c1fd03e5 0x10c406840f590f6 0xf961f283f881a3 0x1bca15ac3dd0569) (w 0xf7416f40038006 0xb6e17a82da85bf 0x30217ac05910a5 0x92444140c180b2))) (q (q (w 0x6cc0fd84bd048e 0xfe607f86d6848f 0xee42cb869907a9 0x3e40768501020a) (w 0x1641d882f5018a 0x1b9217ac19907c6 0x172a34cc3e307c2 0x7d2379c20703fa)) (q (w 0x161c1e4481d88d2 0x220e1ef81368793 0x15b2055c0ab09f5 0xa9605282a508c6) (w 0x49614281250a55 0x7fa231c0530f41 0x12f443047a1897a 0x1f2e3e5813c90c3)))) (q (q (q (w 0x10de1cf824b086d 0x224a46fc1f90499 0x1c4a449c3b10862 0x2cc2b1441b8836) (w 0x1c4e41a815e8167 0x1ad241ac4670931 0x2fa471c6bf06a6 0x8e434247358e6a)) (q (w 0x106c29248e589ca 0x27c39a441b8466 0x87420d4735862e 0x1c6405f4215842a) (w 0x225c1b283348e33 0x852473c54b0a46 0x28c19b421591b2 0xd9629188e706ca))) (q (q (w 0x1bf4473c3530db1 0x23ae1a9864c91d3 0xbcc46548ed8cae 0x11ec43f84a90d3e) (w 0x15fc27d873f0716 0x11ee02c80c509da 0x22341d3836d0931 0x11ec3f2870108fe)) (q (w 0x314276857f043a 0x1a8c376868700b2 0x22bc208848d0d7a 0x1fbc41d80f888f7) (w 0x11ec2d486a38332 0x21b223dc35703a2 0xbd4474486d84e2 0x11ec1ab88e303a2)))))) (q (q (q (q (q (w 0xe9618d83a485eb 0x239217ac2f50e15 0x31425480a3009e 0x15d4276873f017e) (w 0x1eec1d487350afe 0x194432283310cb6 0xdec1bf860a88f7 0x57c1d2860a8f77)) (q (w 0x1eec24a88d5080e 0x11fc06e8893097a 0x104432a82ff08f6 0xd5c00d864903a2) (w 0x195c304864311da 0x19ba06ec3b105ea 0x198c0e886670d46 0x19c4320835706a6))) (q (q (w 0x21d42f140dd81ba 0xea411783830716 0x166c2a0875d049e 0xbfc20884490b3a) (w 0x1774457819907c6 0xd4c2e881d10baa 0x3742ef85c706ae 0xbd639383a881bb)) (q (w 0x2fa1d2c36d09d1 0x1ab223dc3a90e1e 0x10c425d4495841a 0x19d2305c2490c13) (w 0x7c2351c249043e 0xea2393c0e901ce 0x95406440db81b6 0x2364127425384a6)))) (q (q (q (w 0xec43cb42338466 0x21fe30f870a84ab 0x7f40f987810345 0x314022870b023e) (w 0x1bbc0d1478189da 0x47c1e081fd03e6 0x16b430587048ddf 0xe9c1c1838b0dde)) (q (w 0x21fc24887810afe 0xdec1b683310136 0x187c31e460b86fe 0xd5c27486c28c7b) (w 0x1e0624684bd0fca 0x16b438286a30c11 0x18f424887810c02 0x15fc1d383830716))) (q (q (w 0xdfc30580bf09da 0xd92248c36d06f6 0xe9c34f83a905fe 0x1e743ae82d3042a) (w 0x16bc2d985ad0dfa 0x1b5c253840d080a 0x1bc435386370e0a 0x207433b822f03fa)) (q (w 0x11a408f83c10136 0x85623f848108ee 0x13ec38e873f01bd 0x85430f8705017e) (w 0x127424c863d08fe 0x1f8206fc11f106a 0xcc4377821586ae 0x37424880df0e16))))) (q (q (q (q (w 0xdec1bf85ac81bf 0xd5c3f081a286cb 0x1b6c31281fd0efa 0x37408f833101be) (w 0xbfc1c5847a81bf 0x68c3a286750136 0x1cf40fe877d0cde 0x37c338860d0cce)) (q (w 0x37e06e811f0662 0x1c7439f84110ec5 0xea4138857507b2 0x133a0d1c38b0eee) (w 0x37c2754405864e 0x103638b88dc81bf 0x37c20683530d11 0xdfc00c40df81ba))) (q (q (w 0xe5c2dd440d86f6 0xec407e84de88f7 0x97c12d85ce8923 0x85c1118524894f) (w 0x86c1148524899f 0x8cc0a686848437 0x68a114c4e5029b 0x17542f1809b05fe)) (q (w 0x1df42ee87490dde 0x1bcc39e861f0e2e 0x37c2e5811f0bbe 0x1ed206ec33101ba) (w 0x20643b140df862e 0x3720d1c35d0b86 0x1c8446642338e56 0x374052823309f6)))) (q (q (q (w 0xcdc11d80de89d7 0x1438e88910b86 0x1c1206fc0a503ae 0x13061be83530982) (w 0x20b41cb82d70fb9 0x149636f84bd10ea 0xeac13c82c10531 0x1dcc28782f9022e)) (q (w 0x18641c283890d56 0x143c08b8001005a 0x2940eb80050d56 0x21d40d486ec805b) (w 0x87401686f905aa 0x6b405281df0782 0x1fcc11a8231045e 0xa663f9822f0a4a))) (q (q (w 0x1c742a9857f0e16 0x13ec28084ed0e42 0x13ac260812f0e56 0x407844eb81ba) (w 0x1aac284850f022e 0x23340d681df0df2 0x1fcc11a8231014a 0x225c2a485708003)) (q (w 0xc5410f803306f2 0xcec1d3869f0752 0x443a8383066e 0x13043858525043a) (w 0x1fcc0ef88cd045e 0x1de4390871d0afe 0x8cc27e84fb09da 0x4bc05283c1091a)))))))) (q (q (q (q (q (q (q (w 0x627580dd035a 0x29438e873f0345 0x58c01640f18716 0x1c740ee81e1035e) (w 0x13b42bf85010aa6 0x2fc27d872102e6 0x6a4337402d814a 0xb411782d50d2a)) (q (w 0x19d425e884f0e8a 0x13b4078853f0afe 0x199c05f84fb0a06 0x4338866b06a6) (w 0x37405283c1025e 0x233411785248003 0x29427d87210fe6 0x45e1ab86b4805b))) (q (q (w 0xb6326802d0182 0x11d43be88d70fc9 0x154c38e848d0532 0x2334276857f0a02) (w 0x29405f84fb0e42 0x58e3be84f08183 0x13ec39088cd0182 0x132c052802d017e)) (q (w 0x3740eb82090e16 0x14fc427402d8002 0x2fc33a8503097a 0xd4c0cc86671112) (w 0x2940eb82090f36 0x401686410ce2 0xaec3b9400181ba 0xce019833a805b)))) (q (q (q (w 0x4060c7990b91 0x4c00b82588003 0x376137826d0572 0x22c04880470451) (w 0x244051822882e7 0x23c30041a38116 0x12413c871a8353 0x1cc27a857e835f)) (q (w 0x6a60d48000843b 0x6ba114c0a3119d 0x6a433841af8146 0x9e605288bc8467) (w 0x2942e1803301bd 0x1bbc30f40338e3a 0x8cc198821501bf 0x856000808f0bda))) (q (q (w 0x1fb20e1c1c30279 0xa66119800106a6 0x1c741c588c30ec5 0xbfc3b042bb8e7e) (w 0x191432a86490346 0x15040d142d58716 0x1e941d482510afe 0xf8c05e838b05fe)) (q (w 0x1cfc1f5808f0be6 0xb5404785ff0716 0xaec1c5873f07d6 0x1a3c0b940bd86ae) (w 0xd5c35e86490d72 0x14e406183a90a66 0x2f41c5857509f6 0x1ae434781a282e7))))) (q (q (q (q (w 0xea41ab85ff05fe 0x2f429c857502e6 0x8cc000838b011e 0x8cc0e88299042a) (w 0x69c2208888817b 0x14b43c541738716 0xe2c11b88cd117e 0x2f405282990347)) (q (w 0x8561a985f6817b 0x106a14cc3e3053d 0xa7e0cc8223042e 0x28c06f83910c82) (w 0xea42ba82bb0136 0x197c335833105fe 0xd4c33385eb0716 0x15d40b942bb8e8a))) (q (q (w 0x199c15d865d01e2 0x744337417386a6 0x2f4000823302e6 0x40478605017b) (w 0xaee43e80c282e7 0x10c416ac39f0c69 0x23c206874c86f3 0x40b98379097a)) (q (w 0xdfc2dd40018352 0xe5c20385ba811f 0x12343a185fd0bb6 0x23a0b9c6750c1a) (w 0x128c0b9808f86f6 0x8cc33a84bd06f2 0xcda05ec0bd0002 0x13dc4224173862a)))) (q (q (q (w 0x3020d4c69f0752 0xdd43b940bd817a 0x1de03780768183 0x1f12119c2dd0841) (w 0xc6c2384337814a 0xb5621582d486f3 0x37220dc7850539 0x108639786f70902)) (q (w 0x109c193873101b9 0x128e1fe88af114a 0x15b40ef84610791 0x57a152c2a508ca) (w 0x120c07b819f085e 0xa920cfc3fd08ce 0xf2608682a5814a 0x10be08682770549))) (q (q (w 0x1ada15cc2b904b9 0x130634c86bd07be 0x1c8438e827111c1 0x30c08284fb07b2) (w 0x10ba1ecc0a50e46 0x5bc26744cb87c2 0xdc4291861b0e26 0xe9c34f82f306da)) (q (w 0xdd41d5416f8752 0x93a278c2f909d7 0x133c11a84fd831a 0xe1427885230a13) (w 0x18fc302816f0712 0x210c2f6416f8df2 0x8e427e45258c0a 0x13f60d0815e8473)))))) (q (q (q (q (q (w 0x1a7c14f84f70a45 0xf3c22e841c853f 0xad422e82de879f 0xb7e43d860c856b) (w 0x13aa20ec09711bd 0x1341f842fd85fa 0x14b602686b089d7 0x36a290c04d0a41)) (q (w 0x151206dc73f0e3a 0xdd43d844d789ae 0xe9c1b886ac8a67 0x8d40ce45458752) (w 0x152629184cf033b 0xa7414b801f04c9 0x7c2a1870c803f 0x152200fc2970582))) (q (q (w 0x29445d429785fa 0x244045820c8a87 0x118419983c48adb 0xf1639f83ce8667) (w 0x1e5a059c0ad0165 0x1f7a1e7c0e501d6 0xe44267457184ee 0x16ee18b86228b67)) (q (w 0x9f22e1c5b3017d 0x5fc0a2427d8336 0xc541b884dc8b9f 0x176e04683f10552) (w 0x1194199858703b9 0x4fc45f889a8667 0x1a2209fc38b014a 0x10763828237083a)))) (q (q (q (w 0x7ce0fe81f308e9 0x119636483490de1 0x128a2c3c427104d 0xf8c3ed44a38992) (w 0x3b41d783b88c13 0x13642c28137078e 0xf1e0d981f0875f 0x11c20b4c16908e9)) (q (w 0x7d2305c0e901d6 0x101c42e46198086 0x164602c85908c37 0x1064254461f89e2) (w 0x7405f4419871a 0x274106801d8186 0x14e429d8721101a 0x126c23f84d28c47))) (q (q (w 0x10c289449d893a 0x4043184513898e 0x18f61b782a88c63 0x48c26d81870a3d) (w 0xf2c30444db82a2 0x9dc08d43cb87be 0xc0c3c1833a8237 0xe3c38443038e3a)) (q (w 0x21c126433b862a 0x3ac1eb4677818a 0xd6c31b46a381ce 0x194e25e86528d63) (w 0x15722e2c6b10b89 0xc6430546b18332 0x39c00880c68ddf 0x11fc37746f381d6))))) (q (q (q (q (w 0x3ac07283b88ddf 0xb86170828e8def 0x1f9a389c22105bd 0x167238bc0eb01ca) (w 0x1640cc835f03b2 0x9d427f841883b3 0x8b4294805e84eb 0x211c0ca845f052e)) (q (w 0x27439686a508fa 0x14042d88579049e 0x18b430b853d0a5e 0x1bda02fc2370b8a) (w 0x17c2cb844307ea 0x17e1ee82ff0826 0x18e204ec7550fb5 0x17c1c6827508b6))) (q (q (w 0x8dc209809d0322 0x103a02fc3dd05fe 0x1aa20cac3b90e2e 0x8b600880150016) (w 0x1c9c0fe86b10139 0xf7402f858d016e 0x17e008800b002a 0x1bcc2cc83dd0c4d)) (q (w 0x182c2c68313014a 0x18fc23f84bd1086 0x2c00a83310716 0xe0c2e282910022) (w 0x15f4377863e84eb 0x2c00a863704ea 0x104c02f44198022 0x9d42be85990832)))) (q (q (q (w 0x4400a800b0c6e 0x3ac07383d480bf 0x11fc19e860a8833 0x10643518211067b) (w 0x10fc13a857d00be 0x564008800b002a 0xcf431f405f8c6e 0x104425486f30d46)) (q (w 0x15f213ac2910832 0x182c18987090dde 0x166444e863f08fe 0x15d438e873f04ea) (w 0x2c00a805f0752 0x93a02fc2ff0022 0x2c00a82030d62 0x88430687130022))) (q (q (w 0x18ec31b857f0a82 0x10bc2ae427580be 0x13a41bb85e68627 0x17e02f863b04ea) (w 0x5411b88550b19 0x39c008800b01d2 0x21d40ca4275845e 0x10fc13a863f073a)) (q (w 0x8bc07580e502a6 0x18a4379805f045a 0xc4c2c640eb8522 0x2c00a81fb0406) (w 0x171430682df0022 0x194c31d83dd0442 0x8bc116815d0c7e 0x3ac1e0843f00be))))))) (q (q (q (q (q (q (w 0xd242be405f82b2 0x4400a800b00be 0x22040e9405f845a 0xf3c30e40eb8c1a) (w 0x664429405f80be 0x56644381dc82a7 0x3a4110822701d5 0x1892072c0e50022)) (q (w 0x2c354805f06a6 0x164a02fc011002a 0x96421f82ad04be 0xd2435440e980be) (w 0x6560d9860e81d7 0xf5c1e981850875 0x8b6365855c83bb 0xadc43183570d51))) (q (q (w 0x9d602f82ad0562 0xdb41bb8881065d 0xf8c11685988627 0x9d402f825907ba) (w 0xc4c05481de845b 0x15843ee81ab014a 0x1df446284ab0b3e 0x11d42c6810506b6)) (q (w 0x129c06383d303ba 0x96c12c825f087e 0x80c13a829104ba 0xab415880eb10ba) (w 0x1432054c05f056e 0x46c23f84bd0706 0xd4c3ee815d0ac6 0x166421f80a501d2)))) (q (q (q (w 0x9d41ad859f0152 0xab415880eb10ba 0x5a2074c05f056e 0xbfc10187a7008a) (w 0x158c30785610626 0x166413b825f02ba 0x96412e822d0152 0xac4075885d04ea)) (q (w 0x6cc02f82b7055a 0x1f72054c0e90b1a 0xab415880a906a6 0x2212054c05f056e) (w 0x17c054825b04be 0x13a4077832e81d3 0x3be24683130702 0x15820b4c19503b9))) (q (q (w 0x10fc074816901de 0x157402c825b04be 0x9741ad859f0152 0xd4c3ee827504b2) (w 0x17c15b82ad0562 0x158418984e881d3 0x16342a982470af2 0x5741e4829d0ac6)) (q (w 0xbfc074859904ee 0x167c02c83530fba 0x217412e825906b6 0xadc15682b101d6) (w 0x1574116827500be 0xd6c05e40a98152 0x169410f801881d3 0xadc15682b10152))))) (q (q (q (q (w 0xde200cc6a900be 0x1db438340a9890a 0x562077c43f0fca 0x73c0c981c50356) (w 0x5a60528219044a 0x1a0c9c097039d 0x75c00280a70fe6 0x65607d8674814f)) (q (w 0xbcc17c852302d1 0x1be445a83570d86 0x95a0e2c0a50d5e 0x15543ba856307f2) (w 0x9dc1e4868d03f6 0xd24369863f07c2 0x8b632d83570d86 0x49c34681390e55))) (q (q (w 0x2cc0f84139820a 0x1c0411380ee8167 0x14042a988a90fae 0x4e4059868d0e56) (w 0x196c36180590dbe 0x22bc22688a48167 0x2cc1f184750e02 0x72c0e486050ac6)) (q (w 0x25404c83290656 0x1b0c32d80ed010e 0x1b4c1a986df06ae 0x89c38340b38692) (w 0x73c239876b01df 0x22bc214815f036a 0x18fc1f1870101fe 0xd5c36183530dbe)))) (q (q (q (w 0x15fc0b780ee8273 0x30c28184ed0a7e 0x7ec239868d014a 0x148a077c0590d5e) (w 0x106c30f88b504e6 0x1a340e280a502d2 0x73c23a81b30fca 0x1abc37c843f01de)) (q (w 0xd2436983530dbe 0x196c1ab86c300b2 0xcbc2bf83a481df 0x1ebc061826109da) (w 0x11bc0d9868d014a 0x1c0417f8059039e 0x1a3446181d882d3 0x1c0417f816903f6))) (q (q (w 0xd4c36f813901de 0xd5c36183490da6 0x8b437580b30cb6 0x200409e40b38bc6) (w 0xe24139871a81df 0x5a61b983aa8273 0x2cc302416f85f2 0x71602c82ba8167)) (q (w 0x3820ecc2870b0d 0x3860a8816702d6 0x19d41ad81950165 0x132c34640b38e0a) (w 0x6561ff83b682cf 0x272116c1991105 0x1dda04ec19907c6 0x30a123c38905e6)))))) (q (q (q (q (q (w 0x2ae02481150156 0x11842c281750799 0x8d40f1852f02b2 0x456052811303b6) (w 0x21a2059c80b0165 0x1c34183415980b2 0x108c222844907ee 0x152c2a3858f0aca)) (q (w 0x43409882d9005e 0xc5c0d881770672 0x29400380a70b76 0x1422017c04d008e) (w 0xaf413240a78722 0x5de1ca80dc8263 0x8a0edc0590f51 0xb441df40238762))) (q (q (w 0x46a0f1c06d004a 0x199c17f84e9003e 0xc0c2a7857506a6 0x197c331861507ba) (w 0xd5c05286690cd6 0x11fc074835b0b92 0x19ba00fc673097a 0x12f423f801f0fd2)) (q (w 0x7e1a486650ce6 0x12f404782491059 0x21d4416847a8237 0x1d0c2fe84070482) (w 0x183400f865d0236 0x7e33984bd093e 0x4bc100813f0b91 0x99607486688237)))) (q (q (q (w 0x19d4455866f02ba 0x9d63398745003e 0xe9c17c85db0095 0xb4c02c81db0e36) (w 0xdb404785c90bd6 0x19bc264876d06b6 0x197c1f0815d04ee 0x7c33a838b0cd6)) (q (w 0x9943a286730c82 0x46c334404b8ce6 0x12c0fe80e90cba 0x7c33a867304ea) (w 0x136c108851e803f 0xd24332404b8682 0x166c41e401f803e 0x13bc2c18606811f))) (q (q (w 0x7c1a986668237 0x76e409801a803f 0x16ba0bbc39b02ed 0x46e25285b50236) (w 0xf4c1ea80430285 0x13c024858a8087 0x131c289828c8287 0x53e20b814e84cb)) (q (w 0xa6a13ac3870351 0x2132098c29d0262 0x12fc201428784de 0x2d605a82888537) (w 0x1faa144c33f0975 0x8dc209811b08b6 0x61e0c3843a855b 0x3da15dc237049d))))) (q (q (w 0x81c2f040f78762 0xe2c06d42bd8cb2 0xc1e14284c481b7 0x6cc0e781e90109) (w 0x5c2d0828c810b 0x7d417482110162 0x122400783d707aa 0xc742388795041e)) (w 0x56c00a83b10366 0x25404240b182aa 0xec418e82130162 0x10b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,76473081297118850762317849),(1,93702598165064096694992915),(2,1491011),(3,19949194611137382822494212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496881),(13,1121527164602957921),(14,153933305790469),(15,136901278269492),(17,136905171460222),(18,13221855373),(19,810742502202318997),(20,887308094182588581),(22,507587455961990950708201242668),(23,83235006773143131969366799118009822978748618340330381341011816485282748956681),(25,8376949633909195151582347344945156),(30,1035941177416278159),(33,8781690634856899723441),(37,628946084029514202786691473574),(42,4169292957517695074321),(47,1335409),(48,9150490364358582894632),(51,591805162583386717836973244550),(59,7674566190327542120583),(62,10201571352),(65,100067639189659),(66,1040434330542186643),(71,15791480342336852787280),(73,2515281262251981717995589676318748),(78,4169459609948582821929),(83,6490633536406168386434417777876998),(84,140202900938930),(85,31132533327436931817193479),(87,136353871487108),(89,17047003262),(90,999917328870793351),(94,1139537711398584407),(96,17614238568165740544017971682778382365),(99,8523413693230765883526),(100,12618144956902162448454),(104,8818584112558756855958),(106,999903581216817175),(109,15238595941778422685775),(110,14631420101),(111,9187518997881305768086),(112,9445877012551230136485),(113,548888),(114,1335421),(116,1139547610426015831),(117,118207298977924),(119,31433842382078812268707848),(120,124830113842983000930181145),(121,1315079681447600132),(122,828761848916811924),(123,139103724478633),(124,34154847844943360432480276),(129,810742502202318980),(138,31133049903827740552192025),(139,136904230830152),(140,10847144912193109417990),(141,314473646274736963220564008998),(146,127007083323527),(148,819750800968704134),(149,1040433780048076967),(150,1035923583082487942),(152,99143871166973854233985028),(156,29319661214948087363190792),(159,4685936918815998140441),(161,14647043593583743614985),(164,529900603873446858035872211110),(165,1139511872942579848),(166,14906410433264648798261),(167,2555863418060591637314467015344172),(169,34155991511547983381561352),(171,1855545175393943625),(172,732891939128613175295111102489),(174,4685981958111478079561),(175,102266259734690),(177,1139547607271456840),(179,628928550730809070446285496345),(180,1585335794821365837),(183,1585335794821341257),(185,1540282755714834454),(187,14967038149),(192,828762948898250902),(195,1144046262788145343),(201,101167217918105),(202,132506319429828),(206,175929444196399),(207,77380587638373575728373922),(209,4685909891718528278550),(211,4685968444013389733913),(212,8032705751221024315005589015511069),(215,423386198627786759),(216,1396163716931960851),(221,828762948898160788),(223,837769598330101906),(225,89464347812967061796331528),(226,29319919473868719998050326),(232,139104932995303),(236,132506655056079),(237,77380661416341023655182433),(238,9372026980363782439110),(241,94569006997636),(242,89464347903039054343880729),(243,314474552969101674194794111049),(245,139103389196489),(249,9408961000904961892502),(251,101717107875892),(255,140754199961781),(256,101715093651496),(258,120960373563540),(262,1842008532686258180),(264,1144046262788087982),(265,124258908332187),(266,16710893596),(269,1819512527131099165),(270,13023761630398553096200),(276,1261055727171215367),(278,10920981455021548027940),(281,277332120402588641210264829996),(284,175930383654953),(286,12282405033),(288,1148522920622260386),(289,140200551743650),(290,1040432131183337622),(291,3579060206902843064342),(294,101167352160404),(297,1540300898059345987),(298,15503794340),(299,1121500773102297223),(300,887298196832829572),(301,896305396087570564),(302,950348591616016516),(303,124804368744580),(305,139103389196452),(306,9408924972110023606472),(309,124258304303237),(314,8032705751221024314995693410861085),(316,115465033918153988346667033),(318,89464680084040120937947153),(321,89464679944432381115809817),(323,120960708673669),(324,9408965508355027689662),(326,963883583378350214),(327,1035941177416278150),(329,1396149973036736550),(330,4686035996358532849689),(331,58492522465415955934092620724577951773),(332,99136086532888357612363801),(333,140204713058509),(335,58488607960362451161718813303589117981),(336,66498668616648501276983430),(337,13208364209916567248966),(338,31435871731111196889497625),(340,15053020595190753755202),(342,314470926117855854009612894246),(344,932334193106534532),(346,4685981958111276752969),(347,986377388634980484),(348,65894242622850078675615876),(349,175930383720496),(350,9298280511169976664088),(353,4686022487209388245054),(354,8855455092055700259016),(356,140754468577477),(357,9298240001318218727588),(362,1148557009912471759),(363,140204713124045),(365,38387564205347329960124424),(366,1842030525603495980),(367,12349366324),(368,1035942826683719814),(378,34156213156237184156172336),(382,1585329197751574557),(385,8377269068686498840691419730460694),(387,1040455772226904199),(390,115758705980227952252215369),(391,89464347903039054343864345),(392,8855446076609772716231),(409,2231322579063200234040884197777430),(411,10330568524684251570193),(413,12618144960200965808201),(421,704536),(422,3300654586388159899674493626128887334977028100),(423,38387232159432809294143496),(430,103367843486942513972305945),(431,13577312605488242360361),(432,1337599329254555670),(434,139104865722574),(437,9335052421375286984858),(456,14942159953224739758086),(466,1585388572453380169),(471,1052320364074682623990981533734),(482,8377090783555639134359324038250583),(483,828762948898177174),(484,31435871731111196889522201),(485,2292184663154700393794777030926374),(487,1646755),(492,71939609054679745840750600),(493,1071983720074371111),(498,309519165997544756919495245870),(501,210015244607582),(502,14093884496543895789647),(503,1010265462141191375150966882370),(504,15089828501747556081668),(505,13208422760010325221414),(509,37480722203628425615786028),(514,139104395960484),(517,8744680027829260558468),(518,139103053660188),(519,1135039063399170220),(525,31435023117833409453539336),(526,1144050656941908031),(528,1153060609002799310),(534,77380661380303427791585442),(539,140204511453359),(540,1080995317645164718),(541,1144046262788145326),(542,900803498021822473),(544,12987016795678822875185),(551,3514711),(553,193528878342224),(554,1720444884832075831),(561,2287612460463764455441),(562,876630),(565,124809335308436),(581,1144052860663316666),(583,101167217918085),(584,15503532165),(586,2292174757820739162940198124306436),(590,9335169525961855860956),(592,1069618581506773910340428619824),(593,1139547611097522273),(598,1157563659545428159),(599,60150848751903525773131908),(601,1035941177416278183),(608,1080990367828746281),(610,1040455772025577607),(613,3800421132487614603289),(614,1139543211977179300),(615,222108462727197),(619,1463706163987136516),(620,3481897),(622,3579091739247999860806),(623,15167946885),(624,12214255669),(625,1751958533056086060),(626,1823994134176776196),(627,17114833137),(628,1585329197751697481),(629,123615875086324775648419849),(630,3547417),(631,3547447),(632,1585320400316342301),(633,3481873),(634,3547409),(635,1585336894333083677),(636,279253416688271382),(638,8892168410377017901201),(641,3514649),(642,2548009),(643,1747425245675167748),(644,14906410421715883859997),(647,3252519),(650,2892073),(651,163279154610184),(653,3547433),(654,38387195238940657974698025),(656,1261037035473543173),(657,14942340130748496445506),(658,9445872498499262005276),(659,37782842978067640652152878),(661,15503769766),(662,1261030437598470149),(665,1382790498151249048521751127997607798269591556),(666,16979878000),(667,139105067212996),(672,3547457),(673,10330568524685056909337),(674,1010265461698437987236542169117),(676,6490650879657268016648745268994077),(678,34155991763780352061521928),(680,3023177),(681,3481929),(684,1117010917370028164),(685,14610298737421724516418),(687,900800198816596040),(688,1134987379439861884),(691,117656133484597),(692,138550679355445),(693,2231322579062905063612209149960214),(694,15089733919008555704326),(696,812120101642940573180854870041),(697,1080944183911415920),(699,16912449589),(701,16912908412),(702,963850593599782998),(704,3383655),(708,13577312604388730732585),(709,1787965337157812228),(710,819735405523927094),(712,1589810803387867158),(713,1135039062660972740),(715,3481969),(716,1035908187637710950),(719,684627416702812184),(721,1008906931979452512),(723,1474685),(724,13422362677),(725,2064437),(726,136354073264332),(729,32038969397186930246066182),(731,8855121781692070961176),(733,1540282755445891091),(737,693278460969210140873755639814),(738,1335320),(742,12618036865012607426579),(743,8818331890087829471368),(748,136901614182525),(754,1148554810352263394),(759,1148557009375387810),(760,77078245444448234050519202),(766,1153061709319733421),(772,111225344864155832655675433),(775,1148557008368713906),(777,139104395993308),(780,7342659925882862485639),(781,9335119974269850337366),(785,1012731970867714610003559235590),(789,896315842521899142),(791,10957874945921974403120),(792,101167217672325),(794,1148557009912447198),(798,1010196854899879905402200621122),(803,279807093712985176152765308945),(816,99136086640987943144554504),(822,140754603188397),(827,10331005444226245926920),(828,968389374981496855),(834,222108462784558),(840,144296839149656700434263349706304727998468),(842,1153061709319749822),(843,29059702832),(844,1080990361453142057),(846,14647012062339038109700),(847,193520556818509),(848,15167946901),(852,136349240836228),(853,1783483730447679532),(854,123314603042287727034376258),(861,11275313192),(875,105015642783906),(878,1135007721545826428),(881,8744680039376146169992),(889,127007955943587),(891,1933475),(893,9372026980363782176934),(901,2031669),(902,119687567288493311217205314),(903,2892057),(904,3579091739243838603272),(906,1720444885033271343),(908,3468379737509561810964),(909,3468379737509561810952),(910,3383639),(911,2810185),(912,3383607),(913,2287643984011888607240),(914,2287643992258225815572),(916,111229698309275175898185797),(917,1261055728110739476),(919,1153060609606951132),(921,1144046262788145329),(922,423386195406520339),(923,1860056471401062422),(924,140204377366732),(925,1148554809681133743),(927,3383679),(928,1148557009912430812),(931,1253448),(932,589848),(933,2271904730338006202848682145497134),(934,140754603188444),(935,76171182140342292813521032),(936,4686022494356415168604),(937,210562987049040),(939,1148519072331612310),(940,139104396001476),(941,3579091739247999860758),(942,3514721),(943,436900846270660656),(945,115465033918161135642271766),(946,21476401200),(947,140754603188460),(948,4169428084752130891798),(949,140754468872379),(950,140754468872412),(951,140754468831411),(952,226505905651792),(954,12349513875),(957,8523413693230765883529),(958,140204713124024),(959,140754199945385),(963,17114833121),(964,4686036006804967112752),(966,554660008236449400930075508872),(967,1121498015665127448),(968,1396185707164614694),(969,2031741),(971,15168250020),(974,3449175),(975,15503753380),(976,1148557009911996597),(977,3449161),(979,31435650392705809278091272),(980,31435650401713008532832264),(981,132506319233197),(982,63473212927221098099327446318045315116),(985,136901412061238),(987,140204444623079),(988,1040453574143393927),(989,1139532215585407016),(990,124257163452580),(991,124257163452585),(992,999917328870719671),(993,138555176222816),(995,3449129),(996,1396161518378606614),(997,2292169806059954773563903186337800),(998,257515709381291302889053274120),(999,34155733401264832295256072),(1000,138555176681568),(1001,69823804974946435258982551),(1002,99136086609449551411879944),(1003,99136086609449551411879961),(1004,124258572869796),(1006,1008926177124515936),(1009,34156139369260889183748144),(1012,140754468946161),(1015,34155733401264832295149588),(1016,990907379897245829),(1018,136901480063140),(1019,139104999932077),(1020,1585329197751697425),(1021,3579082725447514095624),(1022,1121500773102297238),(1023,139103388934308),(1025,102816686710953),(1026,127008760733831),(1027,14362001461),(1028,1261038134985170951),(1029,17046683701),(1030,3449113),(1031,279249566853939220),(1032,1153061709319880894),(1033,1153061708313157822),(1034,136903023714438),(1035,124806919266468),(1037,130303671771268),(1039,111225861386506744800010288),(1040,828762948696850495),(1041,1080961229026295973),(1042,4848067889464883355353859535077400),(1044,13422796872),(1045,16913072200),(1046,1153061709319626942),(1047,138004548583588),(1048,128452537793668148296753200),(1049,1080995314088083621),(1051,130857387704455),(1052,136354408882380),(1053,15502729255),(1055,1261048030589820950),(1056,1720444884831576111),(1057,1153061709319749815),(1060,9445872497403442266260),(1061,210015244501051),(1064,108312969494662),(1066,968378385771675814),(1067,127006882062505),(1068,140204713058524),(1069,1085494518957400239),(1070,981902380337037398),(1071,122060220711062),(1072,1148557009912316066),(1073,981897982156275784),(1074,1589840494832894014),(1075,1117019159009239113),(1077,11437553330685045284889),(1078,12101960436988187844616),(1079,122408425186410819356295234),(1080,810742502202318983),(1081,31433842382079911780335624),(1082,1148557009912316094),(1083,2292169806060729590862042806558728),(1084,1585335794821480477),(1090,8523413684433464918150),(1092,4685909891718528237593),(1093,3800308532600855928854),(1095,981897982155882520),(1096,15237433991081979469849),(1097,140204444541135),(1098,13023910283277224443984),(1100,512560070679870683213390626860),(1103,34156213156237184021954608),(1104,139104396042404),(1105,140204444623032),(1106,15839584452),(1107,1148540514217820232),(1109,139104932995256),(1110,15237433991081509568537),(1111,136905171460193),(1112,9408843893572164190248),(1113,3579091739248268337174),(1114,563003285842878486),(1115,12617964804669589348377),(1116,137454457340082),(1120,1261030437329993745),(1123,1148544913740783817),(1124,139104396001444),(1128,139103388999853),(1129,13577871053491303743529),(1130,140754468700333),(1133,14093884496544365551703),(1135,100617461899412),(1139,136905304703072),(1141,136900472733736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544077,get4 s2544077 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544077 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc058c09503a5 0x540d9812302be 0x10040c34123810a 0x57c0e584b10772) (w 0x9140fa81f108e2 0x540d9807f0102 0xf541eb82e9010a 0x74a03fc3b10246)) (q (w 0x2b4122408181fe 0x21403f808102be 0x1aa203fc1b3002a 0xedc042c44d03fe) (w 0x11340ff86368247 0x7a61e786f2830f 0xc6c06e81950025 0x1040fa820f08e2))) (q (q (w 0x57c0d983d1051a 0x7a41d8885b0f56 0x4043544195884e 0x137c12c41f1824e) (w 0x7fc0f8420f8776 0xf5c093820f089a 0x7a41d8807f032a 0x49c1078851076e)) (q (w 0x1fc1d8819507ae 0x404107419583d2 0xf541e9812704b6 0x7c60f4807f0762) (w 0x404189c0190ae5 0xc941dd4317841e 0x90423880ff0102 0x9140fa82110962)))) (q (q (q (w 0xc5c09383d70082 0x7a403f81b30762 0x9a4091412783e2 0x49c0ca830704d6) (w 0x48e03f83b103e2 0x96c1db808507a5 0x83c18b810110a2 0xf5203fc3b100fe)) (q (w 0x17c31986f7030e 0x1fe1d8807f01ce 0x48c03f828b0989 0x2a4009407f8762) (w 0x3741db40858862 0x2a4205879e8153 0x2292073c3b101ba 0x1822091c2d1059a))) (q (q (w 0x10f42db87d50aa2 0x1e2093c5d10bba 0x10442e381271066 0x14b4114858a824f) (w 0x73c0db8018830f 0x14d200cc1d50202 0x264318405f80be 0x17e02f819e832b)) (q (w 0x8ca0cfc3e10ae1 0x9cc12341e987ce 0x5661f0815883e3 0x24a0cbc19708c5) (w 0x2840554093857e 0x83e00683128157 0x15aa108c59109d1 0xeba119c2370666))))) (q (q (q (q (w 0x4340cc82ad07ea 0x1e4429783df0826 0x104c1ef811b08be 0xa0c28281e08237) (w 0x4c626b81308483 0x1d8a122c3df103d 0x15fc06d42478786 0x221206dc4fb09da)) (q (w 0x10940ed425b851a 0xe5c25b41db8986 0xa84013426b890a 0x1b8c1db4027840a) (w 0x1c342a2426784ce 0x1c2c5820d051b 0xab61ad8702841b 0x31215fc0590e21))) (q (q (w 0x5a2166c0bf09d6 0xe241c282a90d5a 0xe2c38a416987de 0x7e2d3801e85a3) (w 0x5a214ac38b0529 0x14fc088875d0c46 0x2940c8824f09f2 0x14ac436879e8223)) (q (w 0x4ec187810501da 0x64602c87a30f8e 0x9f20d2c1a509f9 0x224c13243078a2a) (w 0xd7c0c8859484cb 0x66417f88af0822 0xd0442b432587c6 0x9cc3d441f383e6)))) (q (q (q (w 0xc5426e427385e6 0xb3c2c94315870a 0xce623f84d48667 0x138a19ec2f30751) (w 0x5b440d433f846a 0x7e00f867082db 0x1eaa01ec2eb0079 0x205c3de43418762)) (q (w 0xe0603f801e86f3 0xb0a011c4250045 0xe1e1c5875b08ba 0x1f021cac4ef0f91) (w 0xcac3cf439b8736 0xdde1bb85ec875f 0x3ec1e6c569003d 0xebc07d80e9075e))) (q (q (w 0xb2c3cf40e98cfa 0x190a165c1030762 0x1e21d7c203064a 0x200c411858d100a) (w 0xde43ba806d01b2 0xb9417780d102be 0xf5c0ee81850556 0x26c22e80c904e2)) (q (w 0x1c7439f876311b6 0x1a341c583a90aea 0x18441d7877d032a 0x172c00d84110742) (w 0x2344251868705fe 0xd6c1a4867d017a 0xc9434340c98762 0x326064867a81a3)))))) (q (q (q (q (q (w 0x3240cac3530cfd 0x10c22b40c986ae 0xebe02080d28087 0x11341dc80fb0b4d) (w 0xe84064868b09a2 0xf461d881950036 0x1cec07a80c90799 0xec423980e907a2)) (q (w 0x1dfc2d340e98692 0x3a6064868b01d2 0x1794346838b0ea1 0xd5c2e5867b01a2) (w 0x65400d841106b6 0x19f407486430762 0xc9433d40d18692 0x1a1c1ad83570b96))) (q (q (w 0x34423c868d0046 0x190c0ca80c90d16 0x1ca4330402381d2 0x6c20882ff07c6) (w 0xddc01140d18762 0x8e0ca80c90d16 0x15ea064c2390d09 0x1fc2d340e980fe)) (q (w 0x6561ad807c81eb 0x192a074c0f501d1 0x1f4c06f40f5864a 0x37c0f9804a81bf) (w 0xec40fe811f10ae 0x1d7422984988097 0x1aca06fc4470b36 0x174c366804b01ea)))) (q (q (q (w 0xd2403f80e9017a 0x128c011835b06ae 0x342025c02301d2 0x1f42068c5530b2e) (w 0x3a6011804b00fe 0x2f407ac3530d89 0x1fc1a480e906b6 0x17da011c0230096)) (q (w 0xda445c404b843e 0x21bc0a6407f8912 0x66c317827c81d3 0x5362dd8186823f) (w 0x204a0f9c22505b9 0x1c0213ec5e5084a 0x2c21b4c6df064a 0x2cc12a40b1836e))) (q (q (w 0x6dc1b486c2836f 0x2f41108706836f 0x7a1bbc1c106d3 0x11cc1bb81d583aa) (w 0x7a1bbc35b0166 0xddc3bf836986d2 0xd24369865b06b6 0xd6c1b443778656)) (q (w 0x3721b4c3490da6 0x122445c43cd884e 0xf341a0815f036a 0xc8431f801b0852) (w 0xe140b9401b8762 0x178c00d81b682e7 0x1b7c1bb836906b6 0x11341dc401b86a6))))) (q (q (q (q (w 0x2cc00d879e836f 0x70400085768037 0xde21b4c2210176 0xf36101837781f6) (w 0x5a416e82350221 0x7a088c1d7000a 0xda61b48169879a 0x176415e80bd0695)) (q (w 0x81e1038203025e 0x2f215ec3530ba9 0xd242f085d306ee 0x2f60ca820706b6) (w 0x6f624181bd1171 0x4ac0af85cf07a9 0xdde11385f6840f 0x39a15ec35b0579))) (q (q (w 0x1e7a073c085055e 0x2742e842af8fb2 0x6d403f888e87a3 0x234424c815f05ae) (w 0x12f43be84330412 0xec4457889308fe 0x8c0eb835b0bc2 0x6542e282bd017a)) (q (w 0x71c193879e80ff 0x75c104831f1172 0x126401180bd08ea 0x209218fc1950bc2) (w 0x171418f84810906 0x82446882bd115e 0x2f401181d708ea 0x8261d881950bc2)))) (q (q (q (w 0x82420382c91149 0x49a104c1950bc2 0x9841f187cb008a 0xb14076818904e2) (w 0x10ec0ee88a50ba2 0x101c0f582630246 0x22bc1d883a10556 0x13242ee8199057a)) (q (w 0x171c0ca85e10412 0xdec24d4123817a 0x9a41e841278902 0x2f42e38023046e) (w 0x177415e88af0822 0x6542f082090992 0xc6c01341898036 0x77404e85d1024a))) (q (q (w 0x8dc2e282b30876 0x171c26485dd0762 0x104401180bd0036 0x124c3cf82bd115e) (w 0x62445284090412 0xf42013c1950bc2 0x1bec4428037054e 0x223c21a82e905ca)) (q (w 0x17740918189004e 0x22bc20882090992 0x75c2e385e10762 0x8dc0ca80bd057a) (w 0xd6c011807f0036 0x1fe25e874c804f 0x2f610c82250221 0x1c01781330361))))))) (q (q (q (q (q (q (w 0x1c742cb8227017e 0x15e427784ed0a36 0x14c05e857f0aea 0x75c002804d008e) (w 0x15fc0884007814a 0x1c06184ed044a 0x3415c40078432 0x2f611b8386805f)) (q (w 0x1b02088c6bb0cb1 0x3c427d883f052a 0x89c2fa4123814a 0x4ce009820e824b) (w 0x2f20c4c73709f5 0x5c09940bd814a 0x78441d88b68267 0x16d42d784ef0f3a))) (q (q (w 0x9c052823708aa 0xe542da41958046 0x29411b8455032a 0xaba0cac023004e) (w 0x11e40ca41b18762 0x8dc13e801a832b 0x20520f0c023045e 0x10c41b83d30616)) (q (w 0x16f423a81d70762 0x29432681e1032e 0x8c01383490d8a 0x10440ca404386a6) (w 0x1b143db801b0086 0xf62021c3530692 0x6c11b81950822 0x193402c80430986)))) (q (q (q (w 0xd2436283570d6a 0xd4c36c8023004e 0x1f0a021c01f079a 0xd4c36c804303a2) (w 0x20b413587dc8087 0x3b4117801b04c6 0x14ec077824f0576 0xf8c0cc83b10322)) (q (w 0x80c239864d00b2 0x2941ab86b5003e 0x9c1a983490d8a 0xde20c8c0430046) (w 0xf8c0cc80ef01da 0xd5c35a864d00b2 0x8c1a486c5014a 0xd4c00f81910086))) (q (q (w 0xec43df4043804e 0x7c0c88043032b 0x1f0c1a983768087 0x3c400d40438086) (w 0x344280419183b6 0x9a0cbc059107e 0x6dc45741d1864a 0x1dfc02183b101f6)) (q (w 0x4c01741b7803e 0x10941c5801a805f 0x9c01183d91122 0x8bc0c841db8086) (w 0x20fc27d805903b6 0x8c01380a50086 0x9c05281968323 0x148a0cbc0430046))))) (q (q (q (q (w 0x17fc28484f102e6 0x15fc0c881970dda 0x140c276871d0a7e 0x16441f813909f6) (w 0x29402181d7000a 0x19520b9c023004e 0x19440eb8005052e 0x13b42bf85030a7e)) (q (w 0x76c26181e08323 0x50c00d80c30322 0x1c7439f800304f2 0x75c00283c10e42) (w 0x8c01380a50086 0x50a001c50f0bd2 0x13ec39580c30112 0x75c002855b0006))) (q (q (w 0x19440118027014a 0xdc445940038bd2 0x1eec3a64191870a 0x6c0888893097a) (w 0x6440018375017a 0x2940b985e903e2 0xe02180270046 0x1b3425181250da1)) (q (w 0x10c001864b03a2 0x80c0ca40038692 0x1af2001c003003e 0x99400d417386ae) (w 0x192435984a30246 0x10c01183570692 0xc0b981b7004e 0x1ae400386488247)))) (q (q (q (w 0x10c091800306ae 0xa540118027014a 0x5a401180270086 0xd5c1a486b2800f) (w 0x1e003800302d3 0x218a0b9c865074d 0x224c24c82d706f6 0xc00d847f06ae)) (q (w 0x65e1ab86c0832b 0x65c00d84bd0329 0x5a405e8003000e 0xc02180270046) (w 0x22242ba8440817b 0x2941c581a70e6e 0xc013802302d2 0x6a021c0430246))) (q (q (w 0xdb40cb804300fe 0xe0018007017a 0xb5c24c83670265 0x5a2003c47f097a) (w 0x2ec00181c10002 0x8bc06a4043804e 0x2f60d6829303be 0x14ac0a088710251)) (q (w 0xba421a847501ab 0x1e7c42e84090926 0xc9c1bd837f114a 0x1b14457802303ae) (w 0xc0e0800106a6 0x352091c0270176 0x8c0eb82e9086a 0x96a06ac0030382)))))) (q (q (q (q (q (w 0x4a61d880090922 0x22e20cac74d0875 0x2a20d3c31b0902 0x56c0df81a70c36) (w 0x504063800f032a 0x235406a81290206 0x401181d708ea 0x9c05d80030382)) (q (w 0x6140a440a98762 0x31e21d873303ba 0x484158831d0379 0xba421a852b02be) (w 0x192c07b80fd018e 0x2a423984bd064a 0xec431080430522 0x1b1425186cd115e))) (q (q (w 0xc0e0800106a6 0x2a609180270176 0x4842a982990c95 0x6f405e82590a5e) (w 0x14ac0af81050426 0xbb417482ef086a 0xbfc45786210046 0x1b1402184a30d9a)) (q (w 0xc0e0800106a6 0x1ffc26f80270176 0x1e7c19082610762 0x74432540bd8152) (w 0x2ec00181c10002 0x1c21d40c7804e 0x1dec10340d582b6 0xdac06380d50256)))) (q (q (q (w 0x2f442e81a70106 0x6c43cf87ff0642 0x128c36681230152 0xec41a986c5115e) (w 0x401181d70c42 0x9c05d80030382 0x61a480430522 0x10e1bd837f0265)) (q (w 0x4368822b0005 0x1c3c3fc40838692 0x20c2fa40a99182 0x88400140838692) (w 0x1bec17480e6817b 0x5540df81510a56 0x70400080090596 0xd5c033800f0006))) (q (q (w 0x75c1d880830662 0xda401340678046 0x34429740c78106 0x164033810503be) (w 0x29400181ad025e 0x1b04013843f0046 0x1f0c457808306ae 0x1962033c001017a)) (q (w 0x405e8067018e 0x19c3db86fe80cf 0x68c00d40678002 0x400187c300ce) (w 0x8c0138083014a 0x80c00f4001817a 0x6e086822c8007 0x22c2011c231067d))))) (q (q (q (q (w 0x3744524027873e 0xdbc18a406787fa 0x2f63fe801e8107 0x7a063c1cd003d) (w 0x7ec00f40d1839e 0x25e04b801e81ab 0x7a06ec1d3003d 0x26400f4095812a)) (q (w 0x39e0e5801e8133 0x7a07bc1f9003d 0x71c00f41218366 0x4a60e4801e8247) (w 0x7a095c1b5003d 0x3fc00f40fb81f6 0x406080801e81ff 0x7a081c1c10205))) (q (q (w 0x93400f41418fea 0x5460ff801e8293 0x7a0aac181003d 0x212400f4181902e) (w 0x65612b801e830b 0x7a0d1c1bb003d 0x70401441a78542 0x6c6315801e8053)) (q (w 0x7a0d9c7f1003d 0x52c00f41b5847a 0x6de468801e8297 0x7a0ddc8df003d) (w 0x107400f41bd8cee 0x7063d0801e837f 0x7a0c9c193003d 0xc5c00f41c78eea)))) (q (q (q (w 0x206040801e8393 0x7a00cc019003d 0xf1c00f41cb891e 0x73e1bc801e839b) (w 0x7a058c0b1003d 0xf6c14e401f8682 0x14dc3f441d18276 0x3a62a080e883a7)) (q (w 0x76e25d83390971 0x776243812b08e1 0x170a0f0c21903e5 0x13b40618049033a) (w 0x294274857f0a82 0x1c74406814c8093 0x1eb20a6c5390a76 0x1cfc2bf84f70d3e))) (q (q (w 0x88c27d84ed01b6 0x22439a419d8472 0x7ce42c86fc83d7 0x11141ef83810dcd) (w 0x126c16e83f502f2 0x93c10f82170d12 0x6642a282f70a92 0x1a7c1b6837103e6)) (q (w 0x11fc11183a70752 0x15fc38288790e06 0x1404276819d0b2e 0x1a9c378814d030e) (w 0xa440b4414d83d6 0x3ec1df41798d66 0x12f41248810833b 0x7e605d834a83e7)))))))) (q (q (q (q (q (q (q (w 0xba060c3710181 0x7d2017c31d0636 0xd61538037006a 0xefa01bc0410c31) (w 0xca020c40101fe 0x294456835d048e 0xce39f871d0716 0x1e4a01ac0370069)) (q (w 0x212c35541fb86ae 0x1cfc111814d0472 0xe9c2bf85750a82 0x180427387050716) (w 0x119c32b849b06da 0x1c0c1fe83b7033a 0xa443a4826903f6 0x1b3c1a886db0de2))) (q (q (w 0x1c2a0a6c34706ae 0x5360a681fb86ae 0x1a407d80b100c1 0x8743fc40618cae) (w 0x1a618280cd0196 0x140406784f300e5 0xc1403480c50152 0xbf410640698332)) (q (w 0x23428c80a30eba 0xf7c0a9813d01de 0x82c07683810dce 0x1bc435381c70162) (w 0x1ec0cc812f0bbe 0x19402e86a900e7 0x11403080690b7e 0x1bf41ac85df0c02)))) (q (q (q (w 0x1b3a02ec70b029a 0x17602e8061868e 0x174032c3510db5 0x1a6044820c80bb) (w 0x226237832301a1 0x28e29f857f052d 0x180428184ed070a 0x81404380bf0e32)) (q (w 0x1a9c05287690112 0x1b3c0a686fd0de2 0x177c1a886db068e 0x48425740cb86b2) (w 0xa1437380cb0d12 0x9c41e7800f0012 0x11ac18e81c88013 0xf3c00481b1034e))) (q (q (w 0xa32004c14d04d2 0x85c348400f85fa 0x146c11180bf026e 0x112c026859d09da) (w 0x127407683f502a6 0xf7c1138703039e 0x1bf437886a70332 0x1d3a065c601010e)) (q (w 0x9a40ce814b058e 0x2141e940cf829a 0x4a434488890e0a 0xec412a838104ce) (w 0x195c0cc80cb0dce 0x1aa415382f1019e 0x2240d98205012a 0x177c0a686fd04d2))))) (q (q (q (q (w 0xd4436d805d06b2 0x2600483470d9e 0x3b40d583610035 0x29408681d501a2) (w 0xedc0218332810b 0x1b9c38283b1118e 0x52434480851112 0x1bf40cc800904d2)) (q (w 0x177c1a886db029a 0x184004832906b2 0x52c167874e80c3 0x240308657033a) (w 0x2602e814d04d2 0x11b4030c32901b9 0x1c0a042c0fb0f2e 0x144408c40898f26))) (q (q (w 0xcdc09a844702f6 0x165c03883df0722 0x2a4276851b09ea 0x15e4029819b023e) (w 0xc241d585bf0afe 0xac14082a705e2 0x14c03940718d4e 0x21432b83090b7e)) (q (w 0xd4436d83590bbe 0x1252029c14d0dfa 0x1cc3f18047009a 0x191c2df80790316) (w 0xbac18a86e707be 0x14c153827104fe 0x5b403881c900f6 0xd1c1b286cf0c02)))) (q (q (q (w 0x40407f83b3081e 0x9a41e7806101da 0x177c353814d0dfa 0xdb402e86f106b2) (w 0x21432b83510db6 0x1e5a023c2cf07ea 0x134a026c46d0246 0xba41e486890be2)) (q (w 0x1bf41ef827105ce 0xeac18385be80a7 0x14c15382f10612 0xf7c1b68365092e) (w 0x1b3c04486fd0db6 0x3b407f86e7068e 0xedc1df84670762 0x9a41e7804d008e))) (q (q (w 0x1741ac85df029a 0x21432b83510012 0x140c27680a2808f 0x29439587690322) (w 0x177c37886a70d12 0x1114122814e809b 0x1c0c10b849d07ea 0x14fc113824f0446)) (q (w 0x1bc428085030b2e 0x1bf40cc83df0742 0x3cc10b834c80a7 0x6641ef85190446) (w 0x1843ae800e80c3 0x27c0c384e50a16 0x14c29680bf059a 0x1340eb81f70cae)))))) (q (q (q (q (q (w 0x1aa412a802b0dce 0x26404a80e70c02 0x2437886a7010e 0xd1c36783590bbe) (w 0x3e0a686fd008e 0x27c1f881870519 0x2fa015c2fd0a5a 0x8a417e802b00d2)) (q (w 0xbc401a402b8a5a 0xfd408085890d52 0x1c0c117849d01ba 0x15042cb8227049e) (w 0xe84134857f0af2 0x3c102831d08de 0x53437e8199008e 0xd4029802a806b))) (q (q (w 0x177c353820b03ae 0x1b3c00486f106b2 0x1b9c1ef8047068e 0x180432b814d0dfa) (w 0x99c172802e8013 0x7241428837054e 0xc740a68269079e 0x2407d87968057)) (q (w 0x3c102846b0056 0x194023805d04d2 0x160415183348013 0xe2420a827b0e3a) (w 0x1c741c58762801f 0x26c42f402b8e7e 0x11e1a48656806b 0x190a026c3530cad)))) (q (q (q (w 0x171c32480491086 0x10ac32a835b06ae 0x18d43a6836d0f76 0x192c3228651097a) (w 0x1343268111008e 0x87c0a840498cae 0x57432186550992 0xd5c2e38649027e)) (q (w 0x192c000864f06b6 0x12432d86570222 0x17a4026864d008e 0x1361ab86568093) (w 0x14e024837f004d 0x192432d815d11d5 0x193c023864b009a 0x9a023c6570002))) (q (q (w 0x11c0298741080e 0x1142013c0490cae 0x1db43dd82e305da 0x1954264804907fa) (w 0x9e0888657004e 0x5540af80ff0281 0x5c41f9404781aa 0x21441dc40499082)) (q (w 0x104c11982b4809b 0x13940644053814a 0x16c354405d8a42 0x66403a802700c6) (w 0x6d401340618316 0xee4233849680cb 0x1b32034c3fd0992 0x8dc00086c70236))))) (q (q (q (q (w 0x74c070802880e3 0x132400084e700d2 0x145c0ac4029825e 0x29c2fa407380b2) (w 0x1364281853d1012 0x1acc0ac80730a32 0x19f403480ed029a 0x1a4c364802902a2)) (q (w 0x174c26480010d8e 0x1a7413a402983f2 0x31405f84f1009e 0x9a027c5030eba) (w 0x201c014806981f6 0x1cbc02f842080eb 0x17c03a840480bf 0xa601480270992))) (q (q (w 0x146c06281c30379 0x16404e84a109da 0x167202fc19905fe 0x6641af82f501d2) (w 0x104c02f817880eb 0x1b1c1ef877d0da6 0xa436680270002 0x5e202fc1f90ba6)) (q (w 0xf7c44f807b85fe 0x1b3420980270332 0x21600086c70052 0x6641ef807b05e9) (w 0x436380270826 0x1e8c14c817880f7 0xd7c03a85950582 0x1b24042807b0746)))) (q (q (q (w 0x174c01383df0d26 0xa4366841303f2 0x1d0203ac0010d8e 0x37c44f83f506da) (w 0x5e417f81f30822 0x66400086c707be 0x11fc01486cd004e 0x35403a86d3097a)) (q (w 0x20c4280405f80be 0x1fbc07c80c50786 0x1d60cc83df00b2 0x21d202fc05f01e9) (w 0x1e25e882d000e 0x12f4003866d0485 0x19f408680710da6 0x1b1c310802700be))) (q (q (w 0x752003c0290002 0xa6003800301f6 0xa407d81810d41 0x1e40380070006) (w 0x1f32014c0ed018d 0x51c013405f821a 0xe4c1cc813280e3 0x216417849a80f7)) (q (w 0xc4c1fe804d0eb1 0x39412c404d84be 0x97c42888c90ac2 0x40df40898626) (w 0x29e1f3874a8147 0x122054c38904e5 0x40ed404982ea 0x31e0fe8026817f))))))) (q (q (q (q (q (q (w 0x9a031c063004d 0x7dc013405b80b6 0x32e07e80268193 0x9a067c11d004d) (w 0x51401340038006 0x346097812c804f 0x82a06fc12f0205 0x4bc03540e1825e)) (q (w 0x136026856080d7 0xeea072c39d10bd 0x5ac06f40e780d2 0x1a206fc3b70776) (w 0x64a074c04d0442 0x39a079c12101ee 0x1aa207ac25f0112 0x22406f40f786b6))) (q (q (w 0x3a41dd40df84be 0x22612f808901be 0x3d2063c0c708e9 0xd5c2af40df8112) (w 0x3dc2cf80df0996 0x54206fc0010b32 0x3d606f858d0112 0x56c0a080d101d1)) (q (w 0x11c4256848b03da 0x130c16f825d056e 0x163409080d501ea 0x123412f831301be) (w 0x2243548001009a 0x134075857c809b 0x92c21980be809b 0x1bc400086e08113)))) (q (q (q (w 0x127417f88d281bf 0x4c2074c6db0dfa 0x79409e810f0042 0x9dc3ce87c70b9a) (w 0x863d1819f00b2 0x32e1d880cb09bd 0xfea075c1991115 0xf84122844905f6)) (q (w 0x1a40d140f58826 0x3ee1ad86da81ef 0x132013c039004d 0x360068013002e) (w 0x1a2a009c069077d 0x73200bc6e90996 0x2e606480cf0172 0x5400580110099))) (q (q (w 0x461cb800c8017 0x20da00ac0fb0ba9 0x60c06840cf8866 0x8c283403b8076) (w 0x16c03183128047 0x18e1bd800c80b7 0xfe259803f0685 0x3f601e83af051d)) (q (w 0x126a07fc14d0ba1 0xd24385410388d2 0x57c0dc81ee821f 0x172088c00b0dae) (w 0xd2a02ec54109da 0x165c07441198662 0xf8c1d083a90af2 0x1b6a074c6fd05fe))))) (q (q (q (q (w 0x1d4c1f6411b868a 0x154c0e8411d85e6 0xec0fa411f89b2 0xee01e87c108de) (w 0x10b2091c00b02bd 0x2c36b41298016 0x4be0058860825b 0x692098c00b0485)) (q (w 0x2c02341338016 0x2e00585ee808f 0x47a069c03b01a5 0x2dc069411f8822) (w 0x424024813a81a7 0x42620481308093 0x10442a087651021 0x4d61d5889f0afe))) (q (q (w 0x29411d81070481 0xbdc3b84137831e 0x1e1c36d400f801e 0xac16880a68277) (w 0xae27d80db0e7e 0x24c154856d057d 0x1742b7409385f2 0x1ea404f80930676)) (q (w 0x9dc1c581af0e36 0x17602c83e10152 0x24e13b83e10f51 0x17a02bc0570602) (w 0x1c1a02fc3e104ee 0x1bfc0cb86e902ba 0x17ca04fc0010da2 0x17fc2fc860502ba)))) (q (q (q (w 0x14a06dc21f014f 0x4f636a867f07ba 0x43c003800101b5 0x29a06dc04b0e16) (w 0x408785670456 0x1c2c087809f0e16 0x8ac3e1414581b6 0x1c2c06d81450bee)) (q (w 0x1d34416804281b7 0x10c3a641458492 0xe9403f4043873e 0x11fc25e83030aea) (w 0x149203fc3dd04ee 0x127c03f80a50086 0x17e42e085ff097a 0x1c2c08780070002))) (q (q (w 0x86a021c0db043e 0x77c17e81130a46 0x6443b487210afe 0x150c05284fb09da) (w 0x51433d407f835a 0x1af42e885f300fe 0x10c34786b90d6e 0x1c06d84bd0002)) (q (w 0x1c2c1ad870b021e 0xd6c2e040438096 0x7ec02185aa80ff 0x36e1a9870a8087) (w 0x1c36840438086 0xdcc17c87a6800f 0x516056804c8227 0x472087c10f100d)))))) (q (q (q (q (q (w 0x294392411d871a 0x16d413c804a828f 0x21ac298844f09de 0x87c2fc404b821e) (w 0x320a5c70b0002 0x58437a8485005a 0x4a443a84b70856 0xe0c1c283890972)) (q (w 0x1c641178231046a 0x1c2c0028043028e 0x202c2fb810f014a 0x43c0a5821f04ee) (w 0x13942fd8684801b 0x9dc0d681150156 0x244045810f043e 0x12c0a58005001a))) (q (q (w 0x1c2c1ab85a8801b 0x18a006c221001a 0xa6c31a874d0856 0x3600684e0805b) (w 0x32025c2270bd9 0x3638580c701b6 0x10c00684c90aed 0x1ada006c2210e16)) (q (w 0x246000808b86ae 0x67a02ec21f00b9 0x2ae12882530e3e 0xf9c1f4830d07d5) (w 0x31c110805c818f 0x1761f0838b0156 0x17410f82150e15 0x36087800d0296)))) (q (q (q (w 0x3438583570be5 0x1032006c80b043e 0x10c301885905aa 0x34110821f0e16) (w 0x3403f870a801b 0xb54008400d843e 0x46261829b005a 0x6a2016c7b90099)) (q (w 0xcf429140438286 0x17627884f710de 0x18a033c1d900cd 0x4b442a406386fe) (w 0x36e1b9863c80ff 0x75202ec05d099d 0x3404b80690402 0x7a42a08238821f))) (q (q (w 0xb4c11182170afe 0xdb40318173074e 0x88c10b8898822b 0x16b4091837506e2) (w 0x11dc24084830586 0x9b430081150936 0x38c373801f114a 0xff421f838b0176)) (q (w 0x1d1c28e80df046e 0x1a2200fc00d021e 0x341ad801f01e6 0x1b9c051875e803f) (w 0x1bf40cc82ff02ba 0x127c08783590d7e 0xd6c006801f0716 0xd6c2738704803f))))) (q (q (q (q (w 0x85c06040a3803e 0x1272079c7e30446 0x8c00d41158742 0x150428d824f0446) (w 0x4541b683ab0afe 0x105c30080f307ea 0x17c1e58051082a 0x2ec0718277021a)) (q (w 0xbfc0cc83e30de2 0x1bf41ac86bf021e 0x25c0dd86890146 0x10c4017401b801a) (w 0x4c409180bf03ba 0x22424e87f7080e 0x11fc1d080e90706 0x2fa011c00d0762))) (q (q (w 0x1ce4218857f0d2e 0xdb41bf80630756 0xbfc00d86e70046 0x1afc37e87050332) (w 0x7c1d0810f06b2 0x6e1ad81f90146 0xab400d835501f5 0x1d5c0e586dc8037)) (q (w 0x37200fc00d0242 0x8e006849b065a 0x132017c00d0161 0x2e407b81cb012a) (w 0x14600681210192 0x17e1fe812700cd 0xc6413781770059 0x5f4012878c805b)))) (q (q (q (w 0xdc170806b01a2 0x5dc3e080d30076 0x4b405b831904de 0x96006812100fe) (w 0x8a01bc3490e05 0x4c464846708da 0x3403486fd07fa 0x225427440138692)) (q (w 0x6143b7836d07ea 0x8e00682ff01ba 0xca4027808f0109 0xbfc01180870656) (w 0x1bc437388670826 0xe8424f84d30c02 0x1afc3448013087e 0x1408c8349068e))) (q (q (w 0x3401b806900a2 0x39c017802c8047 0x3403480230762 0x1a5408487668047) (w 0x5fc01380e4805b 0x12ec05786a9007e 0x48c0988287086e 0x1a418c84090926)) (q (w 0x3423f8349068e 0xef4193849c804f 0x98c03d802d004e 0xe8406e846d0256) (w 0x4c03480b1087e 0x1e32013c00d0692 0xc4407e843902fe 0x4c4144803d0072))))))))) (q (q (q (q (q (q (q (w 0x1fdc072840702da 0xca405780b5010a 0x264354839d0656 0xc6400d80b1004e) (w 0x11fc21f83a100d2 0xdc00980230e0a 0x4e00683470692 0xbc09180cf0d51)) (q (w 0xec406581dd0ffe 0xc6401187050026 0x341a48069006e 0x1ca009c3490236) (w 0x6340ea80ed0b66 0x1c8c05083e1069e 0x3402c8237021a 0x1cc08180288047))) (q (q (w 0x3401180870652 0x6c0eb80e10c02 0xff408c86a70de2 0x17c373800b0e0a) (w 0x4c00486bf006e 0x68403c4023801a 0xb8403580d101b2 0xe6c05a80d30076)) (q (w 0xdfc031883900da 0x9403f812d065e 0x37404081010ab2 0x2400983190036) (w 0x48401b805f0742 0x8e00680230d12 0x13642bf804900b9 0x140427685810e7e)))) (q (q (q (w 0x8a012c3e109f6 0x180401280c5010e 0x2c02f87050dce 0x16435386f1006e) (w 0x2435f81190026 0x33444f400b801a 0xf8c0cc80750826 0x47c29e402385fe)) (q (w 0x1a2411b82bb013a 0x8c37383b10702 0xf8c0cc80590c02 0x2435f86fd05fe) (w 0x19e44394023801a 0x16408688770f9e 0x9e17f83e30332 0x14641b6875d09d1))) (q (q (w 0x3b41da830f065e 0x183c06e83e30332 0x21c01386890242 0x1afc18c86e700ea) (w 0x3ba013c00d0012 0x64076828b006a 0x30200cc00d03aa 0x85c11182d9020e)) (q (w 0x6643f780f90ff6 0xf8c17f805910ee 0xa404380188053 0x1a2407088770706) (w 0x1c1430080270702 0x6641f182ff0046 0xdc00d800b0dfa 0x1afc02c86a70de2))))) (q (q (q (q (w 0x3408c80130012 0x1a22005c3490236 0x3409f801380ca 0x1bf407881568033) (w 0x1b9c1c088a10d12 0x2435f838b0032 0x133200cc00d00d2 0x4a011c00d00d2)) (q (w 0x1afc373886700a6 0xdf401186fd0012 0xeb403b4013801a 0x2c40c2805b0d52) (w 0x35c1be802300d2 0x32c03481e3001a 0x9e00683b1036e 0x78c354806f00c1))) (q (q (w 0x9c0438095101e 0xec40db80cb00d2 0x8dc02a85bf01ae 0x8c37e83810d12) (w 0x3400486bf06fa 0x4c1c08689014a 0x6c2ef80190db6 0x34381800b0d9e)) (q (w 0x241d083628027 0x66006800b0036 0x1c0c00987050276 0x23401885328027) (w 0x1f3c2a6841b070a 0xbfc13b809300ea 0x8e02c83e30152 0x6436d837d0c25)))) (q (q (q (w 0x59407a40278e06 0x104c1c78595088a 0xe0437382b50042 0x16416d81990d4e) (w 0x203a010c00d07c6 0x904300810b0b66 0x1a240528237026e 0x1b3c35386f10042)) (q (w 0x177c00486bf0016 0x9c37e81990036 0x1c12004c00d0026 0x6436d80090f0e) (w 0x3403240098e06 0x41402280708027 0x9dc00cc2a50836 0x1bfc0cb82ff07ba))) (q (q (w 0x1ba409f87071146 0xc03487c30002 0x4c345800d014a 0x6c2f0800b000e) (w 0xcac02040218012 0x5540a48111004f 0x16438d80298136 0x840a686c104ee)) (q (w 0x4fc34580d50716 0x4374800b000e 0x2400d85e10f86 0x2c24f809f001a) (w 0x22016c0090f86 0x35400f402f832e 0x2c003802f002e 0x24000801b0bc2)))))) (q (q (q (q (q (w 0x1c1a00bc00d0042 0x22aa00bc017005a 0x1d2200fc00d0006 0x7c2ee802182ba) (w 0xd4c3be80150bc6 0x3400085d70006 0x5428e878e805b 0x3fc264835308ea)) (q (w 0x3401680010bae 0x401085d6805f 0x6c003802f0bba 0x5c0048353002a) (w 0x17f409840218016 0x4d4208836d096a 0x1d2413b82ff0796 0x442ee83df0332))) (q (q (w 0x11fc0e085cb021a 0x5401085e3097a 0x400d85d7005a 0x241a9800b000e) (w 0x19ea00ac00d002e 0x6e35b86b5027e 0x15d402140218002 0xd74052871d0e36)) (q (w 0xad413b86ed0d0e 0xb61c581eb000a 0x15d4276801d0065 0x29417f83a90afe) (w 0x29c01686810dca 0x1b6200ec49f0716 0x4c010801d027a 0x54000801f06ae)))) (q (q (q (w 0x241a9800b000e 0x4cc22c401d802e 0x15c04985b905e2 0x20fa010c0590996) (w 0x8434080a50312 0x132c33f40218716 0x6c3b580210daa 0xff40a684c902a2)) (q (w 0x6e00683530002 0x3c1e28575053d 0x130435e868f0d72 0x1ecc06a8357014e) (w 0x4fc1c5849f0002 0x45c000808b001a 0x940de400f86a6 0x1a1c06a80a70043))) (q (q (w 0xad426580ab018e 0x434c8291093e 0x96006838b00b2 0x164000869910ed) (w 0x1c3c0de402d85fe 0xb434080d50752 0xe2c01286e505fe 0x9600680590002)) (q (w 0x168c05e823f008d 0x19fc09080d50396 0x3c01286d50996 0x54000801d0036) (w 0x241a9800b000e 0x1baa007c00d002e 0x44361815102ce 0x40a684c9003e))))) (q (q (q (q (w 0xc0b14011801a 0x101c3a0401b801a 0x21d441688a700c6 0x1af425e80eb045e) (w 0x4405283570d86 0x70433d401b8036 0x7600683570d86 0x400e801b0115)) (q (w 0xf7417f80188037 0x1a4001877d0e02 0x9dc00880a50996 0x4c3464019801a) (w 0x7600680030efa 0x3542ab84ed0379 0x164380868d0fae 0x8c2f6401f801a))) (q (q (w 0x70400286830d0e 0x4400c801d003e 0x54007801b04ee 0x240058007002e) (w 0xc23a4019801a 0x70433f84cb003b 0xd4c00c86df097a 0x5c00a800f0036)) (q (w 0x34004800b000e 0x76006801c8033 0x740e28383025d 0x70417f8681014a) (w 0x1bac36a86e5097a 0x3c008801b0032 0x1c00b8353002a 0x3400580090002)))) (q (q (q (w 0x260f080da800f 0xd24005c793000d 0x1a400181ce801f 0x1a001c00d0016) (w 0x20aa007c00f024a 0x1f400340118996 0x4200ac00b06b6 0x540a68007091a)) (q (w 0x17e2008c00f0006 0x15fc0b785230a12 0x22d428184ed0a7e 0x1b5402c81390186) (w 0xd4c00880df0122 0x2c0008005000e 0x3c00a80a50006 0x1f8c0f086ac8023))) (q (q (w 0x22d411a83e50012 0x66413d821901d6 0x1af435c86b50792 0x132c1a983570982) (w 0x2c0008005000e 0x3c00a80a50006 0x41c00440178022 0x16410881f110e6)) (q (w 0xd5c36a84c10d6e 0x37c372819906a6 0x540528011002e 0x40078005000e) (w 0x149a001c0030016 0x4740418113083e 0xf8413b805903ce 0x12c003400588f2))))))) (q (q (q (q (w 0xd5c00540038006 0x16401085f48013 0x119435986d30d8e 0x20a2007c00d0d26) (w 0x12008c007029a 0xf841c580ab018e 0x140598140800b 0x4c00a800f0022)) (q (w 0x3540a688a30692 0x1c00580010006 0xbe40154005801a 0xe2c45a883f038a) (w 0x1a6c35b86eb0052 0x1c00a800f000a 0x228c0a6843f0002 0x2c00980d50692))) (q (q (w 0x132002c00d0006 0x21c0a4400f832a 0xd2436386cd00ea 0x35400281690002) (w 0xc1a580130016 0x2b40074011801a 0x35409082490eae 0x89c053800f801a)) (q (w 0x409081cb000e 0x35400280090022 0x16006800b0006 0x2f40a480270259) (w 0x4840e583530b46 0x14001800b01aa 0x51405e4011801a 0x563c4822f032a)))) (q (q (w 0x3400086b70d86 0x175c00a85e2802f 0x2082000c00d0002 0x14fc141824f020a) (w 0x6f4280850309b2 0x66400b800100b2 0x2409081cb11ce 0xd6c002801101aa)) (q (w 0xc00980070016 0x4840e5800f001a 0x34005800301aa 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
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
  have u94 := (R u30 Z1500 30)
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
  have good : Claims4 f s2544077 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1434,(R u114 Z2792 114),(R (R Z3958 u60 60) u78 78)⟩,⟨(R u65 Z441 65),Z1798,(R u121 Z3137 121),Z4058⟩,⟨(R u114 Z929 114),Z2029,Z3436,Z4164⟩,⟨(R u85 Z1166 85),(R Z2379 u78 78),Z3784,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z45 1),(R u32 (R u30 Z1513 30) 32),Z2829,Z3998⟩,⟨Z520,(R u108 Z1846 108),Z3231,Z4092⟩,⟨Z972,(R u108 (R u106 Z2145 106) 108),Z3521,Z972⟩,⟨Z1218,Z2435,Z3861,Z1218⟩⟩,⟨⟨(R u65 Z129 65),Z1592,Z2869,Z4017⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1910 37),Z3293,Z4112⟩,⟨Z1017,(R u108 Z2205 108),Z3619,Z1017⟩,⟨Z1288,Z2594,(R Z3918 u78 78),Z1288⟩⟩,⟨⟨Z177,Z1712,(R u57 Z2926 57),Z4037⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1985 101),Z3322,Z4148⟩,⟨Z1076,(R u108 Z2269 108),Z3670,Z1076⟩,⟨(R (R Z1366 u28 28) u59 59),Z2657,Z3938,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1441 u96 96),(R u114 Z2797 114),Z3982⟩,⟨Z460,Z1809,(R u121 Z3150 121),(R Z4062 u60 60)⟩,⟨Z943,Z2044,Z3491,Z943⟩,⟨(R u85 Z1171 85),Z2387,Z3816,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u30 Z1517 30),Z2839,Z4004⟩,⟨Z532,(R u37 (R Z1888 u5 5) 37),(R (R Z3236 u59 59) u64 64),(R Z4098 u60 60)⟩,⟨Z983,(R u108 (R u106 Z2156 106) 108),Z3564,Z983⟩,⟨(R Z1230 u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3875,(R Z1230 u96 96)⟩⟩,⟨⟨Z150,(R u79 Z1598 79),(R Z2884 u64 64),Z4022⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1936 101),Z3301,Z4127⟩,⟨(R Z1040 u116 116),(R u108 (R u106 Z2252 106) 108),Z3645,(R Z1040 u116 116)⟩,⟨Z1322,(R Z2618 u59 59),Z3923,Z1322⟩⟩,⟨⟨Z183,(R u114 (R u106 Z1752 106) 114),(R u121 Z2941 121),Z4043⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1996 101),Z3328,Z4152⟩,⟨(R u85 Z1106 85),(R u101 Z2307 101),Z3719,(R u85 Z1106 85)⟩,⟨Z1375,(R u37 (R u21 Z2719 21) 37),(R Z3943 u78 78),Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1490 85),Z2806,Z3986⟩,⟨Z473,Z1818,Z3187,Z4080⟩,⟨Z953,Z2058,Z3505,Z953⟩,⟨(R u32 Z1191 32),Z2399,Z3825,(R u32 Z1191 32)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1554 32),Z2849,Z4009⟩,⟨Z554,(R u101 Z1894 101),Z3252,Z4102⟩,⟨Z995,Z2170,Z3578,Z995⟩,⟨(R u57 Z1251 57),(R u121 (R u114 Z2516 114) 121),Z3884,(R u57 Z1251 57)⟩⟩,⟨⟨Z157,(R u37 (R u1 Z1666 1) 37),(R Z2906 u116 116),Z4028⟩,⟨(R u79 Z772 79),(R u101 Z1941 101),(R Z3314 u96 96),Z4131⟩,⟨(R u85 Z1060 85),(R u108 (R u106 Z2260 106) 108),Z3654,(R u85 Z1060 85)⟩,⟨(R Z1338 u122 122),Z2639,Z3928,(R Z1338 u122 122)⟩⟩,⟨⟨(R Z378 u16 16),Z1765,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4047 u60 60)⟩,⟨(R Z906 u50 50),Z2011,Z3341,(R Z4156 u60 60)⟩,⟨(R u21 Z1130 21),Z2333,Z3746,(R u21 Z1130 21)⟩,⟨(R Z1391 u123 123),(R u101 (R u85 Z2745 85) 101),(R Z3948 u78 78),(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 (R u30 Z1504 30) 32),Z2814,Z3992⟩,⟨(R u106 Z505 106),(R Z1840 u44 44),(R (R Z3207 u94 94) u122 122),Z4086⟩,⟨Z962,(R u121 (R u106 Z2093 106) 121),Z3514,Z962⟩,⟨(R u32 Z1200 32),Z2425,Z3830,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1562 32),Z2855,Z4013⟩,⟨Z558,(R u101 (R Z1904 u69 69) 101),(R Z3262 u123 123),Z4108⟩,⟨(R Z1013 u28 28),(R (R Z2194 u44 44) u59 59),Z3614,(R Z1013 u28 28)⟩,⟨(R u121 Z1274 121),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3902,(R u121 Z1274 121)⟩⟩,⟨⟨Z161,(R u101 (R u65 Z1692 65) 101),(R Z2911 u116 116),Z4032⟩,⟨(R (R Z829 u78 78) u96 96),(R u37 Z1969 37),Z3318,Z4137⟩,⟨(R u85 Z1065 85),(R u108 (R u106 Z2264 106) 108),Z3663,(R u85 Z1065 85)⟩,⟨Z1358,(R (R Z2645 u116 116) u123 123),Z3934,Z1358⟩⟩,⟨⟨Z402,Z1774,(R u57 Z3106 57),Z4052⟩,⟨Z923,Z2022,Z3424,Z4160⟩,⟨(R u21 Z1144 21),(R Z2354 u42 42),Z3761,(R u21 Z1144 21)⟩,⟨Z1423,Z2768,(R Z3954 u78 78),Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1435,Z2793,(R Z3959 u78 78)⟩,⟨(R u65 Z449 65),Z1799,(R u121 Z3138 121),Z4059⟩,⟨Z930,Z2030,Z3437,(R Z4165 u60 60)⟩,⟨(R u85 Z1167 85),Z2382,Z3787,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u32 (R u30 Z1514 30) 32),Z2832,Z3999⟩,⟨Z521,(R u108 Z1849 108),(R (R Z3232 u59 59) u64 64),Z4095⟩,⟨Z980,(R u108 (R u106 Z2147 106) 108),Z3522,Z980⟩,⟨Z1221,Z2437,Z3866,Z1221⟩⟩,⟨⟨(R u65 Z130 65),(R u79 Z1595 79),(R Z2880 u64 64),Z4018⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 Z1911 37),Z3295,Z4113⟩,⟨Z1020,(R Z2222 u123 123),Z3620,Z1020⟩,⟨(R u30 Z1305 30),Z2613,Z3920,(R u30 Z1305 30)⟩⟩,⟨⟨Z179,Z1725,(R u57 Z2927 57),Z4038⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1986 101),Z3323,Z4149⟩,⟨(R u30 (R u21 Z1078 21) 30),(R u108 Z2274 108),Z3680,(R u30 (R u21 Z1078 21) 30)⟩,⟨(R Z1367 u59 59),Z2666,Z3939,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1445 u96 96),(R u114 Z2798 114),Z3983⟩,⟨Z462,Z1811,Z3155,Z4063⟩,⟨Z944,Z2047,Z3495,Z944⟩,⟨Z1182,Z2388,Z3820,Z1182⟩⟩,⟨⟨Z88,(R u30 Z1519 30),Z2840,Z4006⟩,⟨(R Z533 u15 15),(R u101 Z1889 101),Z3239,Z4099⟩,⟨Z984,(R u108 (R u106 Z2158 106) 108),Z3572,Z984⟩,⟨Z1235,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3880,Z1235⟩⟩,⟨⟨Z151,(R u79 Z1599 79),(R Z2885 u64 64),Z4024⟩,⟨(R u30 Z688 30),(R u101 Z1937 101),Z3302,Z4128⟩,⟨(R Z1041 u116 116),(R u108 (R u106 Z2253 106) 108),Z3647,(R Z1041 u116 116)⟩,⟨Z1328,(R Z2619 u59 59),Z3924,Z1328⟩⟩,⟨⟨Z191,(R u114 Z1754 114),(R u121 Z2942 121),Z4044⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1997 101),Z3333,Z4153⟩,⟨(R u85 Z1109 85),Z2325,Z3721,(R u85 Z1109 85)⟩,⟨Z1378,(R u37 (R u21 Z2720 21) 37),(R Z3944 u78 78),Z1378⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1493 85),Z2811,Z3989⟩,⟨(R Z484 u42 42),Z1831,Z3198,Z4083⟩,⟨Z954,Z2064,Z3508,Z954⟩,⟨(R u32 Z1193 32),Z2420,Z3826,(R u32 Z1193 32)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1557 32),Z2850,Z4010⟩,⟨(R u79 Z555 79),(R u101 Z1895 101),(R Z3258 u123 123),Z4104⟩,⟨Z999,Z2181,Z3579,Z999⟩,⟨(R u121 Z1265 121),(R u114 Z2574 114),Z3885,(R u121 Z1265 121)⟩⟩,⟨⟨Z158,(R u37 (R u1 Z1672 1) 37),(R Z2907 u116 116),Z4029⟩,⟨(R u79 Z775 79),Z1958,(R Z3315 u96 96),Z4132⟩,⟨(R u85 Z1061 85),(R u108 (R u106 Z2261 106) 108),Z3656,(R u85 Z1061 85)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z2641 u116 116) u123 123),Z3930,(R (R Z1339 u94 94) u122 122)⟩⟩,⟨⟨(R Z379 u16 16),Z1770,(R u108 Z3097 108),Z4048⟩,⟨(R Z908 u50 50),Z2016,Z3395,(R Z4157 u60 60)⟩,⟨(R u21 Z1131 21),Z2343,Z3756,(R u21 Z1131 21)⟩,⟨(R Z1392 u123 123),(R u101 (R u85 Z2746 85) 101),(R Z3949 u78 78),(R Z1392 u123 123)⟩⟩⟩,⟨⟨⟨Z35,(R u30 Z1506 30),Z2815,Z3993⟩,⟨Z512,(R Z1842 u44 44),(R (R Z3209 u94 94) u122 122),Z4089⟩,⟨Z969,(R u121 (R u106 Z2096 106) 121),Z3515,Z969⟩,⟨Z1201,(R u79 Z2426 79),Z3831,Z1201⟩⟩,⟨⟨(R u65 Z126 65),Z1571,Z2856,Z4014⟩,⟨Z565,Z1905,(R Z3263 u123 123),Z4109⟩,⟨(R Z1014 u28 28),(R (R Z2195 u44 44) u59 59),Z3616,(R Z1014 u28 28)⟩,⟨(R u121 Z1277 121),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3906,(R u121 Z1277 121)⟩⟩,⟨⟨Z173,(R u101 (R u65 Z1698 65) 101),(R u57 Z2923 57),Z4033⟩,⟨Z830,(R u37 Z1971 37),Z3319,(R Z4138 u60 60)⟩,⟨(R u85 Z1066 85),(R u108 (R u106 Z2265 106) 108),Z3665,(R u85 Z1066 85)⟩,⟨(R (R Z1363 u28 28) u59 59),(R Z2646 u123 123),Z3935,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z406,Z1782,(R u57 Z3117 57),Z4053⟩,⟨(R u114 Z924 114),Z2023,Z3432,Z4161⟩,⟨(R u21 Z1145 21),(R u106 Z2361 106),Z3762,(R u21 Z1145 21)⟩,⟨Z1424,(R Z2778 u50 50),(R Z3955 u78 78),Z1424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1436,Z2794,(R Z3960 u78 78)⟩,⟨Z455,Z1801,(R u121 Z3143 121),Z4060⟩,⟨Z936,Z2031,Z3439,(R Z4166 u60 60)⟩,⟨(R u85 Z1168 85),Z2383,Z3789,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u32 (R u30 Z1515 30) 32),Z2837,Z4000⟩,⟨Z522,(R u108 Z1853 108),(R (R Z3233 u59 59) u64 64),Z4096⟩,⟨Z981,(R u106 Z2152 106),Z3524,Z981⟩,⟨Z1224,(R (R Z2456 u44 44) u64 64),Z3868,Z1224⟩⟩,⟨⟨Z141,(R u79 Z1596 79),(R Z2881 u64 64),Z4020⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 Z1932 101),Z3296,Z4124⟩,⟨(R Z1038 u116 116),(R u108 (R u106 Z2250 106) 108),Z3632,(R Z1038 u116 116)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2615 u59 59),Z3921,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z180,(R (R Z1737 u42 42) u50 50),(R u57 Z2928 57),Z4040⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1987 101),Z3325,Z4150⟩,⟨(R u30 (R u21 Z1085 21) 30),(R u37 Z2281 37),Z3691,(R u30 (R u21 Z1085 21) 30)⟩,⟨Z1369,(R u37 (R u21 Z2710 21) 37),(R Z3941 u78 78),Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1487 85),Z2799,Z3984⟩,⟨Z470,Z1813,Z3158,Z4064⟩,⟨Z945,Z2056,Z3500,Z945⟩,⟨(R u32 Z1187 32),Z2390,Z3823,(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z91 1),(R u30 Z1525 30),Z2841,Z4007⟩,⟨(R u79 Z550 79),(R u101 Z1890 101),Z3241,Z4100⟩,⟨Z985,(R u106 Z2161 106),Z3575,Z985⟩,⟨(R u57 Z1239 57),(R u108 Z2478 108),Z3881,(R u57 Z1239 57)⟩⟩,⟨⟨Z155,(R Z1601 u96 96),Z2887,Z4025⟩,⟨(R u30 Z690 30),(R u101 Z1938 101),Z3304,Z4129⟩,⟨(R u21 Z1044 21),(R u108 Z2255 108),Z3649,(R u21 Z1044 21)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z2620 u59 59),Z3926,(R (R Z1336 u94 94) u122 122)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u114 (R u106 Z1755 106) 114),(R u121 Z2943 121),Z4045⟩,⟨Z883,(R u101 Z1998 101),Z3337,Z4154⟩,⟨(R u85 Z1112 85),Z2329,Z3722,(R u85 Z1112 85)⟩,⟨(R Z1389 u123 123),(R u101 (R u85 Z2736 85) 101),(R Z3945 u78 78),(R Z1389 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 (R u30 Z1501 30) 32),Z2812,Z3990⟩,⟨(R u106 Z495 106),Z1834,(R Z3205 u122 122),Z4084⟩,⟨Z956,(R u57 Z2076 57),Z3510,Z956⟩,⟨(R u32 Z1197 32),(R u79 Z2421 79),Z3828,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1558 32),Z2851,(R Z4011 u60 60)⟩,⟨(R u79 Z556 79),(R u101 Z1896 101),(R Z3259 u123 123),Z4105⟩,⟨(R Z1010 u28 28),(R (R Z2191 u44 44) u59 59),Z3602,(R Z1010 u28 28)⟩,⟨(R u121 Z1268 121),(R u114 Z2577 114),Z3886,(R u121 Z1268 121)⟩⟩,⟨⟨Z159,(R u37 (R u1 Z1677 1) 37),(R Z2908 u116 116),Z4030⟩,⟨(R u79 Z776 79),(R u37 Z1959 37),(R Z3316 u96 96),Z4134⟩,⟨(R u85 Z1062 85),(R u108 (R u106 Z2262 106) 108),Z3658,(R u85 Z1062 85)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z2642 u116 116) u123 123),Z3931,(R (R Z1340 u94 94) u122 122)⟩⟩,⟨⟨Z400,Z1771,(R (R (R Z3100 u116 116) u122 122) u123 123),Z4049⟩,⟨Z920,Z2017,Z3399,Z4158⟩,⟨(R u21 Z1133 21),Z2344,Z3758,(R u21 Z1133 21)⟩,⟨(R Z1393 u123 123),Z2753,(R Z3951 u78 78),(R Z1393 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 (R u30 Z1511 30) 32),Z2823,Z3994⟩,⟨Z515,(R Z1843 u44 44),(R (R Z3210 u94 94) u122 122),Z4090⟩,⟨Z970,(R u121 (R u106 Z2100 106) 121),Z3517,Z970⟩,⟨(R u32 Z1202 32),(R u79 Z2427 79),Z3832,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1579 u15 15),Z2858,Z4015⟩,⟨Z567,(R u37 Z1906 37),Z3291,Z4110⟩,⟨(R Z1015 u28 28),(R u108 Z2198 108),Z3617,(R Z1015 u28 28)⟩,⟨(R u121 Z1280 121),(R (R u114 Z2592 114) u122 122),Z3909,(R u121 Z1280 121)⟩⟩,⟨⟨Z174,(R u101 (R u65 Z1703 65) 101),(R u57 Z2924 57),Z4034⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1974 37),Z3320,Z4139⟩,⟨(R u85 Z1068 85),(R u108 Z2266 108),Z3666,(R u85 Z1068 85)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2653,Z3936,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z421 1),Z1788,(R u57 Z3118 57),Z4055⟩,⟨(R u114 Z925 114),Z2025,Z3433,(R Z4162 u60 60)⟩,⟨(R u85 Z1156 85),(R u106 Z2367 106),Z3763,(R u85 Z1156 85)⟩,⟨Z1429,(R u114 Z2790 114),(R Z3956 u78 78),Z1429⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1440,(R u114 Z2796 114),Z3981⟩,⟨Z459,Z1808,(R u121 Z3144 121),Z4061⟩,⟨Z941,Z2033,Z3488,Z4167⟩,⟨(R u85 Z1170 85),Z2385,Z3792,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u32 (R u30 Z1516 30) 32),Z2838,Z4003⟩,⟨Z528,(R Z1867 u116 116),(R (R Z3234 u59 59) u64 64),(R Z4097 u60 60)⟩,⟨Z982,(R u108 (R u106 Z2154 106) 108),Z3525,Z982⟩,⟨(R Z1229 u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3873,(R Z1229 u96 96)⟩⟩,⟨⟨Z149,Z1597,(R Z2883 u64 64),Z4021⟩,⟨(R u108 Z606 108),(R u101 Z1934 101),Z3298,Z4126⟩,⟨(R Z1039 u116 116),(R u108 (R u106 Z2251 106) 108),Z3635,(R Z1039 u116 116)⟩,⟨Z1316,(R Z2616 u59 59),Z3922,Z1316⟩⟩,⟨⟨Z181,(R u114 Z1750 114),(R u121 Z2939 121),Z4041⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1995 101),Z3327,(R Z4151 u60 60)⟩,⟨(R u85 Z1103 85),(R u101 Z2304 101),Z3716,(R u85 Z1103 85)⟩,⟨Z1372,(R u37 (R u21 Z2716 21) 37),(R Z3942 u78 78),Z1372⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1488 85),Z2803,Z3985⟩,⟨Z471,Z1814,(R (R Z3179 u58 58) u64 64),Z4079⟩,⟨Z946,Z2057,Z3501,Z946⟩,⟨Z1189,Z2394,Z3824,Z1189⟩⟩,⟨⟨(R u1 Z92 1),Z1553,Z2842,Z4008⟩,⟨(R u79 Z551 79),(R u101 Z1891 101),Z3246,Z4101⟩,⟨Z989,(R (R u106 Z2168 106) u122 122),Z3577,Z989⟩,⟨(R u57 Z1248 57),Z2488,Z3883,(R u57 Z1248 57)⟩⟩,⟨⟨Z156,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2900,Z4027⟩,⟨(R u30 Z691 30),(R u101 Z1939 101),Z3307,(R Z4130 u60 60)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u108 Z2259 108),Z3652,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1337 u94 94) u122 122),Z2636,Z3927,(R (R Z1337 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z331 79),(R u114 (R u106 Z1758 106) 114),(R u121 Z2944 121),Z4046⟩,⟨Z897,(R u101 Z2000 101),Z3339,Z4155⟩,⟨Z1129,Z2332,Z3724,Z1129⟩,⟨(R Z1390 u123 123),(R u101 (R u85 Z2742 85) 101),(R Z3947 u78 78),(R Z1390 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 (R u30 Z1503 30) 32),Z2813,Z3991⟩,⟨(R u106 Z501 106),(R Z1839 u44 44),(R (R Z3206 u94 94) u122 122),Z4085⟩,⟨Z959,(R u57 Z2080 57),Z3512,Z959⟩,⟨(R u32 Z1199 32),(R u79 Z2424 79),Z3829,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1560 32),Z2852,(R Z4012 u60 60)⟩,⟨(R u79 Z557 79),(R u101 Z1898 101),(R Z3260 u123 123),Z4107⟩,⟨(R Z1011 u28 28),(R (R Z2193 u44 44) u59 59),Z3610,(R Z1011 u28 28)⟩,⟨(R u121 Z1271 121),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3895,(R u121 Z1271 121)⟩⟩,⟨⟨Z160,(R u37 (R u1 Z1678 1) 37),(R Z2910 u116 116),(R Z4031 u60 60)⟩,⟨(R u79 Z812 79),(R u37 Z1961 37),Z3317,Z4136⟩,⟨(R u85 Z1064 85),(R u108 (R u106 Z2263 106) 108),Z3660,(R u85 Z1064 85)⟩,⟨Z1341,(R (R Z2644 u116 116) u123 123),Z3933,Z1341⟩⟩,⟨⟨Z401,Z1773,Z3105,Z4051⟩,⟨(R u114 Z922 114),Z2019,Z3417,Z4159⟩,⟨(R u21 Z1140 21),Z2345,Z3760,(R u21 Z1140 21)⟩,⟨Z1422,Z2767,(R Z3952 u78 78),Z1422⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 (R u30 Z1512 30) 32),Z2824,Z3997⟩,⟨Z516,(R Z1844 u44 44),Z3211,Z4091⟩,⟨Z971,(R u108 (R u106 Z2144 106) 108),Z3519,Z971⟩,⟨Z1215,(R u79 Z2428 79),Z3854,Z1215⟩⟩,⟨⟨(R u65 Z128 65),(R u79 Z1591 79),Z2859,Z4016⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 Z1907 37),Z3292,(R Z4111 u60 60)⟩,⟨Z1016,(R u108 Z2201 108),Z3618,Z1016⟩,⟨Z1282,(R (R (R u114 Z2593 114) u116 116) u122 122),(R Z3915 u60 60),Z1282⟩⟩,⟨⟨Z175,(R u101 (R u65 Z1704 65) 101),(R u57 Z2925 57),Z4036⟩,⟨(R u21 (R u1 Z842 1) 21),Z1983,Z3321,Z4140⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u108 Z2268 108),Z3668,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2654,(R Z3937 u60 60),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z434 65),Z1797,(R u121 Z3132 121),Z4056⟩,⟨(R u114 Z927 114),Z2028,Z3434,Z4163⟩,⟨(R u85 Z1159 85),(R u106 Z2372 106),Z3764,(R u85 Z1159 85)⟩,⟨Z1430,(R u114 Z2791 114),(R Z3957 u78 78),Z1430⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
