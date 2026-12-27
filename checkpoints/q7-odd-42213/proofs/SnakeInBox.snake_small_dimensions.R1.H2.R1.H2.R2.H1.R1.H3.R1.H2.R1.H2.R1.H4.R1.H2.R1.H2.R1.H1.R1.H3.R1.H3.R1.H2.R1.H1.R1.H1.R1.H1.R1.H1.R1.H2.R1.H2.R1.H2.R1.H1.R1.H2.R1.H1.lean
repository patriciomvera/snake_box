import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2610896 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288670225) (lf 121510599237843) (lf 137454121795762)) (node (lf 13892968591) (lf 855785096552431766) (lf 12839492374438441861196) (lf 141304358969569)) (node (lf 119859250946194) (lf 4161241120) (lf 1859683) (lf 3342663)) (node (lf 468400752277372936) (lf 14832738445) (lf 16980484269) (lf 2080894))) (node (node (lf 10000343173) (lf 3959873587) (lf 51682885648406) (lf 17114816731)) (node (lf 12013707411) (lf 12819341499) (lf 69825498701911) (lf 3260675)) (node (lf 29140078370853) (lf 6912860231) (lf 495453140528414758) (lf 3277149)) (node (lf 1433773) (lf 16040730831) (lf 140203907735783) (lf 131953475846196))) (node (node (lf 11208302727) (lf 32988905898004) (lf 136903762043093) (lf 141304224653533)) (node (lf 117110136283283) (lf 8389107757) (lf 140202699612375) (lf 3326235)) (node (lf 1368103) (lf 4765294601) (lf 8121032807) (lf 3309933)) (node (lf 11611185293) (lf 7584096337) (lf 62129722499121) (lf 136353669906516))) (node (node (lf 2751602697) (lf 34088551858214) (lf 16846135515) (lf 141304358985951)) (node (lf 12282159239) (lf 69823216672815) (lf 141302345490649) (lf 3326251)) (node (lf 127005875314855) (lf 1794255) (lf 136905372803241) (lf 116557896908816)) (node (lf 11879702695) (lf 6107619411) (lf 9445818464107209818288) (lf 138553901154406)))) (node (node (node (lf 1106053) (lf 91882494582086001678942224) (lf 121510599237829) (lf 140754200363192)) (node (lf 7674638247921714299016) (lf 136901614297257) (lf 139103053766869) (lf 141304224686305)) (node (lf 999887088542466190) (lf 5704884293) (lf 15906709669) (lf 3260747)) (node (lf 101716705222823) (lf 5436465223) (lf 1957999) (lf 117659019165736))) (node (node (lf 11074117765) (lf 12550840499) (lf 119311441748167) (lf 2072701)) (node (lf 12013756563) (lf 12819325107) (lf 12913153249393756520526) (lf 3350935)) (node (lf 1315079681447600132) (lf 56630687948871) (lf 128108608413863) (lf 3244383)) (node (lf 1417261) (lf 16040845519) (lf 140203907735727) (lf 116560447045686))) (node (node (lf 11208417415) (lf 103916265447589) (lf 136354006221012) (lf 1153060609606910172)) (node (lf 1237015) (lf 139100905971885) (lf 14967038159) (lf 3309861)) (node (lf 56628540153895) (lf 7047094281) (lf 66528037642281) (lf 3244399)) (node (lf 15906218125) (lf 132506252353743) (lf 508967238280806448) (lf 126458199326806))) (node (node (lf 92918464454791) (lf 105015777091763) (lf 14698569883) (lf 140204578824415)) (node (lf 963870385950048390) (lf 17114325179) (lf 123709890961569) (lf 3309875)) (node (lf 127005338427527) (lf 6241787981) (lf 68727060930605) (lf 138548129792016)) (node (lf 12819226791) (lf 14698586323) (lf 1007699) (lf 139654083887216)))) (node (node (node (lf 1089541) (lf 132503030833321) (lf 990910679573217428) (lf 8523849851)) (node (lf 1204243) (lf 136351858475176) (lf 139103053717709) (lf 1157564759124345056)) (node (lf 999903581216882830) (lf 1459212463857246212) (lf 127558517031076) (lf 3211601)) (node (lf 8560118009301034123428) (lf 7449731143) (lf 69826572574799) (lf 136350717116456))) (node (node (lf 13221798021) (lf 12550824083) (lf 122609976631495) (lf 68727664902204)) (node (lf 3556941843) (lf 16845856923) (lf 140202833862875) (lf 3211543)) (node (lf 99517145063557) (lf 127008023109831) (lf 1071984270166999206) (lf 3342687)) (node (lf 4094009381) (lf 6510223439) (lf 131407143362735) (lf 131953610063926))) (node (node (lf 1122313) (lf 846777897163571364) (lf 6376104027) (lf 1153060608667254972)) (node (lf 5838659591) (lf 138551150149804) (lf 1843297) (lf 3227943)) (node (lf 56628540137479) (lf 57179973926920) (lf 16712016103) (lf 3342703)) (node (lf 4228259887) (lf 123709085556881) (lf 132507192107217) (lf 139652339056726))) (node (node (lf 112711552868493) (lf 105015777091735) (lf 53332555817045) (lf 1153061709118554302)) (node (lf 2214764553) (lf 17114325167) (lf 123709622460577) (lf 3277119)) (node (lf 1035927981531652230) (lf 7315628109) (lf 1639378441399271468) (lf 1490998)) (node (lf 16040452239) (lf 14698569875) (lf 679987) (lf 16040452239)))) (node (node (node (lf 2483200005) (lf 1466419) (lf 1761367) (lf 8523833403)) (node (lf 3422740499) (lf 4094124083) (lf 1826911) (lf 3187075)) (node (lf 6509830161) (lf 14295801989) (lf 61029808365607) (lf 3277139)) (node (lf 8560118009301034107016) (lf 7449731087) (lf 69826438291503) (lf 116560312827956))) (node (node (lf 4764803079) (lf 33538661720085) (lf 972895731106496662) (lf 141304224768221)) (node (lf 5704425477) (lf 8389107771) (lf 15101321431) (lf 3326231)) (node (lf 12148121765) (lf 117661570228358) (lf 1908841) (lf 3342691)) (node (lf 12685025453) (lf 6510223437) (lf 1974385) (lf 117661971955796))) (node (node (lf 1140924421) (lf 846777897163456660) (lf 8255168603) (lf 69827176546366)) (node (lf 10256777044238822162438) (lf 4228309039) (lf 53332622934096) (lf 3195179)) (node (lf 10847144912193109417990) (lf 745551) (lf 136904835915945) (lf 1179664)) (node (lf 7449468967) (lf 1728595) (lf 141303419347121) (lf 138553498501216))) (node (node (lf 113809185431687) (lf 105015642742935) (lf 68725987057749) (lf 141304359002361)) (node (lf 2147647496) (lf 4228259873) (lf 9445746397716005191840) (lf 3227973)) (node (lf 26940786647049) (lf 14832738501) (lf 139104396091597) (lf 1884262)) (node (lf 7583703087) (lf 50583239802948) (lf 2056371) (lf 7583703087))))) (node (node (node (node (lf 155653) (lf 7583703081) (lf 119311307530437) (lf 2039929)) (node (lf 927837190414786694) (lf 855784546461073558) (lf 12839492372788973043788) (lf 141304358904033)) (node (lf 10805764239) (lf 4161142816) (lf 23757373539) (lf 3162443)) (node (lf 468400752277356552) (lf 15906480269) (lf 15906480301) (lf 98967321215016))) (node (node (lf 11074084997) (lf 3691405331) (lf 47834259308566) (lf 17114816699)) (node (lf 14161191059) (lf 12685107379) (lf 69825498701903) (lf 3293443)) (node (lf 29139809902597) (lf 6912925767) (lf 468430992672604198) (lf 3293533)) (node (lf 1532077) (lf 14966972615) (lf 132507192058063) (lf 136351522422836))) (node (node (lf 13355786375) (lf 103916265447603) (lf 136904298930391) (lf 141304224653501)) (node (lf 117110136283269) (lf 68723570810925) (lf 14967070935) (lf 3178789)) (node (lf 30239724216359) (lf 7047094343) (lf 66527500754985) (lf 3342701)) (node (lf 15906218149) (lf 6510223377) (lf 508967238281003088) (lf 138552693194836))) (node (node (lf 139273) (lf 34088551858198) (lf 14832853147) (lf 141304358985919)) (node (lf 14429642887) (lf 11732696719070832541742) (lf 123710025179297) (lf 3178801)) (node (lf 127004935774343) (lf 14631420108) (lf 1117024664621465768) (lf 117657408552976)) (node (lf 12819243183) (lf 5839151123) (lf 9445818464106941382832) (lf 139653412798566)))) (node (node (node (lf 1204357) (lf 132503030849705) (lf 119311307415701) (lf 140754200232120)) (node (lf 7674638256168252850316) (lf 136901614280873) (lf 123709890928845) (lf 141303956250849)) (node (lf 999903581619568790) (lf 5167947781) (lf 15906414757) (lf 3293515)) (node (lf 101716168335497) (lf 6376005711) (lf 69826572574823) (lf 123156577386536))) (node (node (lf 13221601413) (lf 12148170899) (lf 119311441748119) (lf 68727731888189)) (node (lf 14161240211) (lf 12819325083) (lf 12913288357932669026382) (lf 3227925)) (node (lf 99517413531813) (lf 56630151012359) (lf 127008828350631) (lf 3277151)) (node (lf 3288703013) (lf 14966972559) (lf 132507191861423) (lf 117659958689846))) (node (node (lf 13355901063) (lf 103916265447573) (lf 136354476007638) (lf 1153060609606910140)) (node (lf 3691175955) (lf 103916332548268) (lf 17114587351) (lf 3326245)) (node (lf 56627600613383) (lf 57179973926980) (lf 7584161833) (lf 3260783)) (node (lf 8707709976289488437388) (lf 123709085573265) (lf 508967238012370992) (lf 131955757547606))) (node (node (lf 92918464454789) (lf 101717107957927) (lf 16846119067) (lf 140204578824383)) (node (lf 2214780949) (lf 12819292335) (lf 141302345474257) (lf 3277117)) (node (lf 127005875298439) (lf 7315529805) (lf 62129722466349) (lf 139647641436176)) (node (lf 11745419407) (lf 14295916691) (lf 1007667) (lf 138555109113976)))) (node (node (node (lf 1409359877) (lf 132503030833297) (lf 972894631594852500) (lf 8389615707)) (node (lf 1543675923) (lf 136351858458792) (lf 1008927827197329612) (lf 1157564758855909600)) (node (lf 1318945) (lf 14295867589) (lf 129757540286628) (lf 3293521)) (node (lf 8560081976655523119240) (lf 5302181903) (lf 69826572574767) (lf 138549740404776))) (node (node (lf 1105927) (lf 837769598330101906) (lf 118211661586583) (lf 68727664771132)) (node (lf 5704425491) (lf 9224227824150620029082) (lf 15101321435) (lf 3227927)) (node (lf 12148088997) (lf 118211393151111) (lf 1044962122311188646) (lf 3162467)) (node (lf 7315234853) (lf 7583965263) (lf 1080995317645164718) (lf 136351656640566))) (node (node (lf 2751537159) (lf 846777897163571348) (lf 6241869907) (lf 2089087)) (node (lf 5838921751) (lf 1564735) (lf 53332690051105) (lf 3309863)) (node (lf 10846928735012546469894) (lf 57179973910536) (lf 15638257833) (lf 3252619)) (node (lf 7449485359) (lf 132506252353681) (lf 132507192107185) (lf 126458870415456))) (node (node (lf 112711552835717) (lf 101717107859607) (lf 68725987057755) (lf 1153061709118423230)) (node (lf 2147663892) (lf 1144019321196298414) (lf 141302345441441) (lf 3326271)) (node (lf 1384489) (lf 14027432133) (lf 16980517101) (lf 1736788)) (node (lf 1450033) (lf 981902380739747986) (lf 67076786634802) (lf 1450033)))) (node (node (node (lf 4630683653) (lf 3691421747) (lf 52232641470535) (lf 17114833147)) (node (lf 3025491222364862709779) (lf 8254890043) (lf 53332690034775) (lf 3195139)) (node (lf 15100813457) (lf 116561924366468) (lf 56631493189671) (lf 3178845)) (node (lf 385069) (lf 4058707078566841466894) (lf 13503521126143398363182) (lf 117659824472116))) (node (node (lf 2617434119) (lf 32988906012708) (lf 999917878962077846) (lf 141304224768189)) (node (lf 5704687637) (lf 68723570860085) (lf 140202833862863) (lf 3162395)) (node (lf 11611185285) (lf 126457663250566) (lf 66528037642343) (lf 3178861)) (node (lf 11879686285) (lf 7583965261) (lf 62129856946257) (lf 123159530176596))) (node (node (lf 2751537157) (lf 1499191) (lf 6376087579) (lf 69827176415294)) (node (lf 12282159251) (lf 8523341879) (lf 53332622934048) (lf 3244331)) (node (lf 100617059377319) (lf 181425459019852) (lf 16712081641) (lf 92368640737296)) (node (lf 4228243471) (lf 5839167571) (lf 9445818464107210014928) (lf 139653010145376))) (node (node (lf 11745239183) (lf 855785096552530086) (lf 68725987057741) (lf 141304359002353)) (node (lf 155037179535378) (lf 4094042145) (lf 9445746397716005126304) (lf 3293509)) (node (lf 216195324652584968) (lf 15906480325) (lf 139104396091565) (lf 1966192)) (node (lf 3288703017) (lf 50583239802900) (lf 1859795) (lf 3288703017))))) (node (node (node (node (lf 155655) (lf 62125695639569) (lf 121510330785989) (lf 141303956054201)) (node (lf 44533509398537) (lf 101717107974313) (lf 123709890978005) (lf 141304224751857)) (node (lf 14966595727) (lf 4026925088) (lf 1892579) (lf 3195211)) (node (lf 97318121824421) (lf 8707854109071898083468) (lf 139104127393965) (lf 100066832859176))) (node (node (lf 13221568645) (lf 11289668611578937106450) (lf 51682885550102) (lf 16846119099)) (node (lf 12013723795) (lf 12685107355) (lf 69825364451415) (lf 3318163)) (node (lf 29140078338053) (lf 5839052807) (lf 495453140528185382) (lf 3342685)) (node (lf 1532079) (lf 16040714439) (lf 132507192058031) (lf 138550545711156))) (node (node (lf 11208351879) (lf 101716973740197) (lf 136904298930389) (lf 141304224522429)) (node (lf 98966046916740) (lf 11658900734477227950124) (lf 17114587355) (lf 3195173)) (node (lf 56628003282983) (lf 5436399625) (lf 7047274537) (lf 3162479)) (node (lf 12684992653) (lf 7583965201) (lf 508967238281003056) (lf 139652204838996))) (node (node (lf 2751602697) (lf 30239925518358) (lf 14967070931) (lf 141304358887647)) (node (lf 14429905047) (lf 12819325111) (lf 123709890961617) (lf 3211569)) (node (lf 100617059360903) (lf 1679437) (lf 1941613) (lf 123154966773776)) (node (lf 11879702671) (lf 12470404365078758055954) (lf 9445818463007429755056) (lf 136355548954736)))) (node (node (node (lf 1204359) (lf 132503030849681) (lf 121510330671253) (lf 136904768684216)) (node (lf 7674638256168252850312) (lf 101717040857256) (lf 139103322218709) (lf 1157564759124410608)) (node (lf 999903581619568782) (lf 5704818693) (lf 129757943185604) (lf 3342667)) (node (lf 101716168319113) (lf 7449747535) (lf 62129856897103) (lf 126455112319016))) (node (node (lf 11074183301) (lf 12550856883) (lf 122610110881991) (lf 68726792364093)) (node (lf 7748434236364146507923) (lf 16845889723) (lf 12913288357382577635406) (lf 3277077)) (node (lf 95119098552453) (lf 56630687883271) (lf 131407143297191) (lf 3293535)) (node (lf 4094042157) (lf 16040714383) (lf 140203773452495) (lf 123157516910646))) (node (node (lf 13356032135) (lf 101716973625493) (lf 136354476007636) (lf 1153060609606779068)) (node (lf 5838659603) (lf 138551150198964) (lf 17114587343) (lf 3162407)) (node (lf 56628540203047) (lf 468418346409820168) (lf 8121032745) (lf 3285391)) (node (lf 1433647) (lf 132505178595473) (lf 508966138500743216) (lf 136353804124246))) (node (node (lf 92368171745412) (lf 101717107957911) (lf 9224371956933029675162) (lf 140203773386943)) (node (lf 1543675913) (lf 140200551833775) (lf 141302345474209) (lf 3326269)) (node (lf 819750800968704134) (lf 6241755205) (lf 68726792233005) (lf 1376296)) (node (lf 16040452263) (lf 14698602707) (lf 811091) (lf 139654620758136)))) (node (node (node (lf 2483101701) (lf 132503030800529) (lf 990909030104334484) (lf 8389615675)) (node (lf 3422724115) (lf 1531963) (lf 1135030266232520908) (lf 1157563659344281824)) (node (lf 270353) (lf 117111747289221) (lf 129757942939812) (lf 3162451)) (node (lf 8560118005452542083208) (lf 7449862223) (lf 62129856700463) (lf 139649252048936))) (node (node (lf 1543577607) (lf 1482805) (lf 999917878962176198) (lf 68726725247036)) (node (lf 46732801122323) (lf 1548349) (lf 123710025162959) (lf 3277079)) (node (lf 11342749829) (lf 127007486173319) (lf 1071984270166769830) (lf 3228003)) (node (lf 7315365933) (lf 62128917192783) (lf 1144046262788145326) (lf 138550679928886))) (node (node (lf 73735) (lf 828761849185206420) (lf 8255152219) (lf 69826438225983)) (node (lf 47832446984211) (lf 4228341815) (lf 53332689952801) (lf 3326247)) (node (lf 10847144907794660253702) (lf 647245) (lf 136905372803303) (lf 3187075)) (node (lf 4228243495) (lf 1080987069898670284) (lf 132507191877809) (lf 131956428636256))) (node (node (lf 112161729912964) (lf 105015642841255) (lf 68725718605909) (lf 1153061708313116862)) (node (lf 1476558856) (lf 4228358193) (lf 9445746397716005191888) (lf 3350935)) (node (lf 26940786663461) (lf 14832771277) (lf 16175177933) (lf 1753174)) (node (lf 3288719401) (lf 1744981) (lf 2056419) (lf 3288719401)))) (node (node (node (lf 4630814725) (lf 3959857203) (lf 52232641372183) (lf 16980599003)) (node (lf 10134659219) (lf 4228341787) (lf 69825498701915) (lf 3227907)) (node (lf 15033704592) (lf 1630279) (lf 61029808136231) (lf 3195229)) (node (lf 483373) (lf 14027448519) (lf 13503584177088541343790) (lf 123157382692916))) (node (node (lf 4764917767) (lf 32988906012692) (lf 999917328870719638) (lf 139105067180253)) (node (lf 46732801122309) (lf 4094074925) (lf 15101321423) (lf 3195163)) (node (lf 12148056197) (lf 5436399685) (lf 7584161895) (lf 3244397)) (node (lf 15906250925) (lf 62128917192781) (lf 62129856946225) (lf 126458065109076))) (node (node (lf 73733) (lf 34638307680279) (lf 14967087323) (lf 69826371108926)) (node (lf 14429642899) (lf 8523341871) (lf 53332622835744) (lf 3260715)) (node (lf 127005338443943) (lf 1695949) (lf 16175145129) (lf 98965710602256)) (node (lf 7449600047) (lf 6107603027) (lf 9445818464107210014896) (lf 131956831289446))) (node (node (lf 13892722831) (lf 855785096552530070) (lf 68725718556749) (lf 141304359002337)) (node (lf 155037179789339) (lf 34088887386144) (lf 9445746397715736690848) (lf 3342661)) (node (lf 468400752277372964) (lf 13758931085) (lf 132507057627309) (lf 2031736)) (node (lf 62125695672361) (lf 46734747664404) (lf 1859763) (lf 62125695672361))))) (node (node (node (node (lf 141838207991812) (lf 7583703057) (lf 117112149942421) (lf 140754200363224)) (node (lf 7674566190327676371080) (lf 136901614297269) (lf 139103322218715) (lf 141304224751841)) (node (lf 855771900466610318) (lf 1613893) (lf 15906709701) (lf 3244363)) (node (lf 101716168335525) (lf 1695823) (lf 1135039063399170220) (lf 116559507521576))) (node (node (lf 10000375941) (lf 12282405043) (lf 122610110882003) (lf 1144052860663316666)) (node (lf 14161207443) (lf 16845873339) (lf 69825364418639) (lf 3326211)) (node (lf 1315075283132653572) (lf 6912794631) (lf 131407277777063) (lf 3211615)) (node (lf 12483674284) (lf 13893165199) (lf 140203907735759) (lf 139650057355316))) (node (node (lf 13355835527) (lf 101716973740181) (lf 123159866687700) (lf 139104127525053)) (node (lf 116558232961156) (lf 139100906021045) (lf 140202699579599) (lf 3227941)) (node (lf 30239321546759) (lf 5436383241) (lf 8121098345) (lf 3211631)) (node (lf 15906349229) (lf 101553901350691461298487312) (lf 4169459615997977296944) (lf 123159664394326))) (node (node (lf 335881) (lf 34088551759894) (lf 16846151899) (lf 141304358887615)) (node (lf 118209782145159) (lf 140200551866551) (lf 141302345474265) (lf 3309873)) (node (lf 127005875364007) (lf 5436448837) (lf 68727060930637) (lf 131951059927056)) (node (lf 16040468655) (lf 14430150867) (lf 1007715) (lf 138554572243056)))) (node (node (node (lf 9798992004) (lf 97318390276241) (lf 990910679573217476) (lf 2056315)) (node (lf 7674638256168252833928) (lf 136351858475188) (lf 139103322218701) (lf 1157564759124410592)) (node (lf 999903581619536014) (lf 46734412128261) (lf 129757943185572) (lf 3178833)) (node (lf 6789194545579406164104) (lf 6375989319) (lf 62129856897071) (lf 131952670539816))) (node (node (lf 13221666949) (lf 12282388627) (lf 119311441649815) (lf 68727664902236)) (node (lf 1220629) (lf 12550824091) (lf 123710025195735) (lf 3326229)) (node (lf 11611218085) (lf 12027736550504854511622) (lf 1071984270166999238) (lf 3318163)) (node (lf 7315267629) (lf 1712209) (lf 140203773452463) (lf 126456051843126))) (node (node (lf 7305658333200028598407) (lf 103915996881045) (lf 1794139) (lf 1139548160517701820)) (node (lf 3691175943) (lf 138551150198956) (lf 9371954918371161194702) (lf 3211559)) (node (lf 56628003266567) (lf 57179302821896) (lf 16175145191) (lf 3309935)) (node (lf 3288719399) (lf 132506252353741) (lf 141303419363565) (lf 138552827412566))) (node (node (lf 95117487743109) (lf 105015777091751) (lf 1810525) (lf 1153061709118554334)) (node (lf 2214780937) (lf 17114325175) (lf 141302345441489) (lf 3211583)) (node (lf 1035923583082487942) (lf 7315497029) (lf 1639371844329504812) (lf 1474612)) (node (lf 16040583343) (lf 14430134419) (lf 811059) (lf 139654889193596)))) (node (node (node (lf 4630585349) (lf 1080961229026328744) (lf 990910679573102740) (lf 8523833435)) (node (lf 1812127763) (lf 4228358203) (lf 1135028616763703500) (lf 3162371)) (node (lf 794657) (lf 13758931077) (lf 1892455) (lf 3227987)) (node (lf 8560118009301034123400) (lf 6375989263) (lf 69826438291535) (lf 100067638165556))) (node (node (lf 2617319431) (lf 29140480991253) (lf 999917878962176150) (lf 141304224768237)) (node (lf 3556941829) (lf 4094124085) (lf 140202833862871) (lf 3293463)) (node (lf 99517413499013) (lf 127008023044231) (lf 1071983720075411622) (lf 3309923)) (node (lf 11879686309) (lf 53331750412305) (lf 1144045712428351662) (lf 139650191573046))) (node (node (lf 2751537159) (lf 846776247694688404) (lf 6376087635) (lf 69827176546398)) (node (lf 47832446984199) (lf 8523341883) (lf 53332555735073) (lf 3162411)) (node (lf 10847144912192706764806) (lf 745549) (lf 132506789404841) (lf 3219847)) (node (lf 3154436111) (lf 1080978823360118928) (lf 141303419347153) (lf 136354475212896))) (node (node (lf 9731956871) (lf 100617327796375) (lf 53332555767885) (lf 1148555359906676926)) (node (lf 2147663880) (lf 4228358177) (lf 8302034753247350751392) (lf 3178821)) (node (lf 22542605918217) (lf 15906513101) (lf 16175177901) (lf 1835104)) (node (lf 62125695688745) (lf 51132995510293) (lf 2056403) (lf 62125695688745)))) (node (node (node (lf 9463472261) (lf 3557187603) (lf 51682885648454) (lf 16980598971)) (node (lf 10403094675) (lf 4501284810151336230938) (lf 53332690001999) (lf 3252619)) (node (lf 1351717) (lf 5839118407) (lf 495453140528414790) (lf 3244381)) (node (lf 163831125229612) (lf 14966989007) (lf 13503584176538181550126) (lf 126455917625396))) (node (node (lf 4765048839) (lf 29140413874196) (lf 123709622509781) (lf 139105067180221)) (node (lf 10182981059645083369476) (lf 8389107765) (lf 17114603743) (lf 3277083)) (node (lf 810742502202318980) (lf 7047012421) (lf 62129454243881) (lf 3260781)) (node (lf 12684992677) (lf 53331750395921) (lf 62129722695729) (lf 131955623329876))) (node (node (lf 2751537157) (lf 34638307581975) (lf 14832853203) (lf 141304358985967)) (node (lf 118209782145171) (lf 69823216705591) (lf 53332488618016) (lf 3309867)) (node (lf 100616656707719) (lf 1794253) (lf 16712016041) (lf 100065222246416)) (node (lf 4058562945784431820814) (lf 5704933395) (lf 8892402629997261095088) (lf 136354877866086))) (node (node (lf 11745222791) (lf 828762948696850582) (lf 12839366271999406669900) (lf 141304358969585)) (node (lf 14698111123) (lf 4161241136) (lf 9445746396616225063072) (lf 3293511)) (node (lf 468396903785332744) (lf 15906611405) (lf 16980484301) (lf 2064508)) (node (lf 7583703085) (lf 50583239688212) (lf 1728691) (lf 7583703085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3ca3f8c323083d 0x89c13e47f38176 0x1fde308865a8feb 0xfe23fcc3db0841) (w 0x196a3fdc62f0bd2 0x2ec11e47fd8bd2 0x10d2400c21b0fff 0xc8c2124803898e)) (q (w 0xb840a18260900b 0x1b0c36d8127033e 0x1a5c34e86990d3e 0x17f42984807800e) (w 0x202e06980f29013 0x95a406c58b0cb1 0x203e2ff84070266 0xd8c03a80790111))) (q (q (w 0x20462fb866e80f3 0x1874409c5730c91 0x205e2f58262902b 0x104240cc5f10841) (w 0x98a40dc6490bee 0x186c324481d8436 0x20861ed83fa903f 0x208e117822d0201)) (q (w 0x20960f4826f02e1 0x1f0a413c679103d 0x1c12414c7bf0ae6 0x1d3439f482b8eae) (w 0x20b630d864c8e7f 0x181a417c2f1034d 0x132c21b48318cf2 0x20d629d85ca9067)))) (q (q (q (w 0x9f241bc2ef0501 0x17a432b483985de 0x192a41ec41f1077 0x89c41c483f8c36) (w 0x210e16d865a9083 0x1af2422c67d1059 0x211e39386bd8eae 0x982424c12b034d)) (q (w 0x8fa0ebc1db03ae 0x159432741db8436 0x15cc328484b88de 0x1a9635286b6909b) (w 0xd6c36f872f0e15 0x16a40d346b7833e 0x2146060800e909f 0xe4e1c983991079))) (q (q (w 0x19321ccc2d304f9 0x1b82429c46f056a 0x1aca370c19f0d52 0x1aa435c46b38ea6) (w 0x21560db81a68d73 0x137242bc5790ca1 0x56c14048598942 0xb9e17381a690b7)) (q (w 0x182242ec6790c11 0xf6c1fe485f8516 0x218e30b865a90c3 0x9fa432c5730bb5) (w 0x187423648678bfe 0x21ae24784f490d3 0xff2436c5730bb9 0x1b7c0cf486f8be2))))) (q (q (q (q (w 0x11741bc83628dbf 0x15ec10885e490e3 0x21d63fe842090e7 0x3a43bc1a50465) (w 0x30c42848798632 0x21ee230860090a3 0x21f616d82030605 0x104a43fc5650a1d)) (q (w 0x21c420848818632 0x198431348718826 0x2202441c1a508ce 0xf9c06e800f0186) (w 0x221630886329103 0x221e1b983770a19 0x15d42ef488987aa 0x223616d83029117))) (q (q (w 0xd8c447c313081d 0x982449c6391123 0xafc442489585b6 0x226610d823a912f) (w 0x104244dc37b0b0d 0x180244ec6010c72 0x17ac319489f8c4a 0x228e2f8823c9143)) (q (w 0x1372452c4a1083d 0x22a625088a78782 0xbc455c09d001d 0x119c2078411086e) (w 0xa32456c3e708c2 0x20ac3a348af84d6 0x22ce2cd88b186b6 0x17ac42148b585ba)))) (q (q (q (w 0x128445cc895116f 0x22f610d82609177 0x1a7245fc61b0cdd 0x1c36d88c18ea6) (w 0x2316183850c9187 0x1bdc18848c78aca 0x23261ad87030d32 0x143428881c30b0d)) (q (w 0x6f40e181989197 0x102c12c48cd8b0e 0x4cc28785110c86 0xb1c16481a6919f) (w 0x1c1a469c25311a3 0x23061ad80071182 0x189a46ac5650c61 0x8bc300827d055a))) (q (q (w 0x2366158862691af 0x236e1158601015a 0x98246ec5f90ced 0x212412a48df85a6) (w 0x238618c88ca9093 0x952471c0db001d 0x159428648e5844e 0xfe4463862e91cf)) (q (w 0xabc1548110918f 0x23ae11481a691d3 0x1802476c57f0a1d 0x23c611888ef8c3e) (w 0xc5c097800f034e 0x23ce2bf850d0a1e 0x43c08482ab05e5 0x1a9e35486a685e7)))))) (q (q (q (q (q (w 0x226a354c22b0159 0x66428881bd0bb2 0x226e14581330a1e 0x1a4411986210c01) (w 0xc6c00585870346 0x226c1b188cb07da 0x23de05783fe91eb 0x18ba43fc87f0c5d)) (q (w 0x69a47cc6010c1e 0x95412982e5037e 0x180247dc2270fea 0x23141fc48fd845a) (w 0x22be12288ae918b 0x18ba47fc22d034d 0xb6c45e49018c22 0x241630e86009207))) (q (q (w 0x239e30888e70c5d 0x241e1fc83070a21 0xd8a484c5eb04c1 0x50444a490b8afe) (w 0x137a487c21b121b 0x80c18249118786 0x24560f983049227 0x11e448bc11709b5)) (q (w 0x10b422349198932 0xafc319491b8c0e 0x247e1e084de923b 0xd8a490c47910fd) (w 0x178c2ee839d0afa 0x5b40c389208afb 0x19d430781e90c12 0x14a402689190cde)))) (q (q (q (w 0x19d248cc52b0a5a 0xfd4268826f1236 0x178c0de85da9237 0x246448d86089243) (w 0x19ba48cc52d0a52 0x10b4303491b885a 0x110430349238cea 0x249e08b8300924b)) (q (w 0x24943cc8929857e 0x7a4137816d0516 0x134304892305a6 0x24b615f83009257) (w 0x5b414581170f36 0x19d416981e904de 0x24ac30483390746 0x34c133492b809a))) (q (q (w 0x24c64968797125f 0x9bc0b6828b022e 0xe8c33a82d303d2 0x106402681410672) (w 0x99a495c6091256 0x126421249338282 0x24de15f8304926b 0x24aa49cc1170406)) (q (w 0xce2495c5290a5a 0x24f6337893b8746 0x24fe0f0818902d9 0x24aa49dc93b0ce9) (w 0x188c0d349199232 0x250608b89369257 0x6240b682870f36 0x1e6a4a1c5e303e6))))) (q (q (q (q (w 0x1eac0b6828b1206 0x80c0c049458282 0x19c4a4c54b128f 0x25140b087891297) (w 0x250e0a089430f96 0x19c2a583c106a1 0x178c3c487cb128b 0xe744a181e102ba)) (q (w 0x13418e87d10672 0x25124a1c5290a5a 0x34c212494d863a 0x25464a68784929f) (w 0x34c4a9c21b04c9 0x255e250894e92ab 0x178c4acc8bb0f61 0x25424adc339073a))) (q (q (w 0x5b40f0895b1176 0x18c24a8c04d0282 0x2364300495d8ad2 0xe8c088841f07b2) (w 0x18a418e833906c2 0x9cc1358339074e 0x134250895104de 0x14a429689430a56)) (q (w 0x257e2a5818091b3 0x1fa246cc8d90f01 0xe742f1895b92b6 0x16f431849618672) (w 0x259608b88a692c7 0x25543d349678942 0x25844aac9670f6e 0x23640b0828b0312)))) (q (q (q (w 0x14b402681411286 0x86444a48d98a52 0x1dca4b0c6011287 0x246429488d9124a) (w 0x25a606480f691b3 0x236646c85290c11 0x21fa4b5c3af09bd 0x1e9c3088609030e)) (q (w 0x25b623c852b0a52 0x20024b7c61110fd 0x217c4b68971857e 0x25bc3db496d8a52) (w 0x14ac304818712da 0x25b6294816108f2 0x1a7634f869d000d 0x9042f5811f10fd))) (q (q (w 0x14a423c82bf047a 0x1a7e46c80bb0a56 0x189c4b7c46b0159 0x93409e8601001e) (w 0xa344b9c1a5048a 0x25d6304862902da 0x189a4bbc11701f1 0x4fc1af89798346)) (q (w 0x9ac143831b0c02 0x143c28689750062 0x18a4308862f0aca 0x159418387fa92eb) (w 0x25cc4bdc50f0a22 0x25d43d3828702da 0x10bc23c83f50c52 0x134430384470852))))))) (q (q (q (q (q (q (w 0x25b434f83f50a56 0x134294891911b2 0x21f234fc5290c12 0x34c211487d822e) (w 0xc6a4b6c3db1233 0x177c09e897386e6 0x25d631785650a1e 0x239a4bec0c904cd)) (q (w 0xfd4308828d12ea 0xc44b948e788f2 0x227a4bac50f0bbe 0x69c1b1897f87da) (w 0x14324c0c5770aea 0x9ac4c0897592ea 0x239e1fa88e702ce 0x6dc4c1c031027d))) (q (q (w 0x5b4287850d050e 0x1a4447381e10bb2 0x239e26886530c52 0x3ca4c2c6e10ea1) (w 0x1d5c34d49878192 0x26262cd80070e8e 0x210c32c80cf0946 0x134473498b84ce)) (q (w 0xcc4295852d0a52 0x17c448348e78d3e 0x61c3cb82db04c2 0x247447381610516) (w 0x184429585290282 0xdbc31748e788f2 0x1a6439d856e920f 0x9f24c6c35b0e06)))) (q (q (q (w 0x26460b3898f91fe 0x59c4c882751301 0x6140b649818aee 0x1594287897503c2) (w 0x14b4294804d0c5e 0x11e41fa86110a56 0x134432986290d22 0xc6c1af88d6830b)) (q (w 0x14342878031001e 0x6144bac98111af 0x134306842f0852 0xfd4198852b0a52) (w 0x134432986290d22 0x26061138250830b 0x264411682ad0c01 0x3a4c9c167034e))) (q (q (w 0x5740d349958456 0x1a7c4738184932f 0x10bc21488d6830b 0x2ec0ed48d78c1a) (w 0x230e461819e91cf 0xc6a4ccc06706a1 0x2676012899b86f6 0x4cc44d850f0a22)) (q (w 0x5b414388d6933f 0xd7c3008627034a 0x3c18d83ef0456 0x134286850f0062) (w 0x268614388e491af 0x25243b3820102f5 0x247c3c7417b80ce 0x784044811702f6))))) (q (q (q (q (w 0x188c33f81a703d6 0xdcc1be860111ae 0xc6c03683ef0456 0x47c0998139001e) (w 0x504286850f0062 0x8ac47c48d7809a 0x13409e800f07de 0x24443b548f98aca)) (q (w 0x19fc2eb8089022e 0x6840f581e10b0e 0xbc01589a102da 0x14441bd831b004a) (w 0x13446b899f11f2 0x25243d045d78c52 0x17ac11e476b80ce 0x247415f80bb11af))) (q (q (w 0x244610d823c91f3 0x8c430049a3857e 0x11e447c49a58c46 0x26a623c84de934f) (w 0x19fc3d089ab8782 0x175c4d387a7022e 0xfd42958529030a 0xd2a0c2c69f08f2)) (q (w 0x1b6c0cf45d78782 0x26b62f782608db7 0x3e24d7c067069d 0x1c1c1ad49b18226) (w 0x94c09889948e0f 0xa9c424499584b2 0x17a431948498bf2 0x1f9a4dac3f91367)))) (q (q (q (w 0x1fa24dbc6790cfe 0x26de4db87ef0d0a 0x246e30d891b0c0d 0x69c0b6861f11f9) (w 0x178c49081e10312 0x26ee2c1850e9373 0x188c0c38363034e 0x9bc337816d0c42)) (q (w 0x1824491842d03d2 0x23d24dec04d0c0e 0x62c287851106f6 0x9447a49bf830e) (w 0x143c288837b0636 0x3c4d281a691eb 0x10a447a8135025e 0x5840ae89bf0c1a))) (q (q (w 0x26dc33f894b0f26 0x50426887ef137a 0x14ac2968529009a 0xfbc47848f58662) (w 0x4d4097800f034e 0x269633c878091e3 0x1e024dfc3f511ea 0x14a447a89bf1236)) (q (w 0x4fa47ac3f50a5a 0xde43288249037e 0x26fe28680310636 0x26fa457c187115d) (w 0x18024dfc18707ea 0x15fc1b1861d115e 0x181c2148609137e 0x26fe198852b0a52)))))) (q (q (q (q (q (w 0x3e24e0c86f047d 0x19c3b589c38176 0x1dac453878e8ed7 0xa1c13984370932) (w 0x27160a08187022e 0xdcc1be806d0111 0x272628689c78062 0x1ec444682010ece)) (q (w 0x1d6a4e5c1171296 0x1e1444682071392 0x7ac0f089cb0f1e 0x18741b189c502da) (w 0x14ac294804d0c02 0x18140c288f50662 0x1a140c38117115e 0x14324e2c141137e))) (q (q (w 0x27141f7800f0062 0x27162958529009a 0x18dc30083ed1215 0xcc429588af138a) (w 0xb412948af937e 0x5044a5876c938b 0x272e0df82529393 0x18dc0b688770c01)) (q (w 0x4ec286813d1326 0x5ea43bc00b0062 0xd8c0f581e1138e 0x18dc30e816d0a1a) (w 0x8ac09c86011326 0x45c43b800f0ed6 0x1340a089c90f1e 0x1a1408f83310a56)))) (q (q (q (w 0x1834214842f137e 0x69a0bdc529115e 0x1dae095822b11de 0x574295804d11e1) (w 0x18ec300417b82f6 0x2ec3b7487784a2 0x187c4748600915f 0x2a6054823291d3)) (q (w 0x23be30086370a1d 0x11b430082af034d 0xd8c32086370b02 0xd8a236c8f30a1e) (w 0x23ce1f688f191da 0x14ac294804d08da 0xd8a236c15d0662 0x14ac23688ed0986))) (q (q (w 0x11b6294817b0662 0x217c3b889030edd 0x14a40a0816108da 0x2602236c18511ea) (w 0x160432749bf850e 0x272623689c8938f 0x273603380630eb5 0x1fd2478c61d11e1)) (q (w 0x160428749cf850e 0x274e18383fc93a3 0x15e41b1861d12c1 0x6e432849618bba) (w 0x1344dc83750afa 0x23c430049b98b0a 0x27444c948f184d6 0xcc4295852911e2))))) (q (q (q (q (w 0x183413588ee91e3 0x10bc47848ef8c0e 0x14ac29488f311de 0x250c43b48ef8662) (w 0x1ec416d88bd0f42 0x23c60a086090d0a 0x14b4302886d0ef5 0x23c4026816d03c2)) (q (w 0x5ec23689c911de 0x14a4295818511ea 0x21b62f5865a88db 0x22e424c897d086d) (w 0x181c34287b105b6 0x23bc294814108da 0x5ec4e4818511ea 0x14ac294817b11e6))) (q (q (w 0x27c46d417b8662 0x4400783ef01fe 0x7ac0f4898b0222 0x88c2f58653039a) (w 0x50413380c9112a 0x11dc1fc40ff85b6 0x3fc4cf816c88db 0x22e445e84990f4a)) (q (w 0xb6c1fa81410a2e 0x1a5c00348db8f6a 0x13446d46978d32 0x1a6647a852b0a52) (w 0x1e9442f80ff02d9 0x1a6445c88bd0932 0x50428b87b505b6 0x23d42958529009a)))) (q (q (q (w 0xa1c4e187a481ff 0x10a44ba469980ce 0x1e4c34c860d085e 0x13408b80ff02c2) (w 0xcc41fa852b0a52 0x3fe3f388f50ca6 0x1e9234cc9450f25 0x18243c9828b117a)) (q (w 0x1344348894b05b6 0x16e432985290282 0x236e47a87b501fe 0x3fc46d81610d31) (w 0x3fe18e818502f6 0x136a0bdc0bb1041 0x25b43b841858932 0x11e426d4699863a))) (q (q (w 0x19dc30788c691b7 0x1a6417788db0932 0xf6c295852d0a52 0x22943c0811708f2) (w 0x19da34cc3db063a 0x1f42463c621098a 0x33c07b48ef912a 0x3fc34c877491e3)) (q (w 0x240c3d546998efe 0x23d605780f291e7 0x19e418e88a50f01 0x108a34cc3db0d32) (w 0x1a643ba494387b6 0x186c338469981fe 0x25f6223860692eb 0xfd407f85290d32)))))))) (q (q (q (q (q (q (q (w 0x252c3e540ff89a2 0xcc42f186998f12 0x25843df498b873a 0x1f143c387a91296) (w 0x262c19c89250852 0x14ac296804d0282 0x2586294860701fe 0x25444cfc94b0f29)) (q (w 0x256c4a8c4190282 0x106419c839d0bc6 0x5740b3897512c2 0x1340a081e903c2) (w 0xb2a4adc5290a5a 0x19241528961838e 0xa9630084010c9a 0x7742cd82d71309))) (q (q (w 0x6a4200c6570cb6 0xa94307861f034e 0x178c3f484a10222 0xe1c1d3839d0746) (w 0x134428b84470672 0xa1c20c86070a56 0x9bc4ba826b04e6 0x1824026895b02da)) (q (w 0x3e2152c52d0a52 0x259c4cf49c3816e 0x9bc4ba8141054a 0x1824026895b02da) (w 0x2742152c52d0a52 0xe744328217036e 0x272602684190672 0x27224eac3d91149)))) (q (q (q (w 0x14b4294895b0a56 0xe7419c42a5854a 0x12843f449c98bc6 0xce41d1894f117e) (w 0x10644e4831d0f62 0xe8c45f895493af 0x6244eb84190672 0x50415281610516)) (q (w 0x14a4304852d009a 0x86c44a87c4854b 0x1ea422387991236 0x181c296814109a2) (w 0x1824145816101fe 0x22fc477491b8a52 0x1eac3cd83a30436 0x50448d84410672))) (q (q (w 0x181c152852d009a 0x14a4304828b02c2 0xd8c4dc81a691df 0x18043df861d0c3e) (w 0x111c19884291296 0x14a40a084d10f0e 0x5b4135852b0a5a 0x21943e5491b809a)) (q (w 0x1e2419c839d1296 0xa94477891b0882 0x14b4026814112b6 0x14a4304860701fe) (w 0x219648187a8854b 0xa9433c87c50282 0x1e1a477c0ff0f32 0x25560b0891b9296))))) (q (q (q (q (w 0x1a143df814111de 0x246a477c0ff054a 0x1efc0a088ef0516 0x23be07f82a50d0a) (w 0x21dc3b58131001d 0x1e1c0ae88950432 0x22ec3dc84291296 0x1f14295804d0282)) (q (w 0xa9434287bf0cf2 0x14a4477860d01fe 0x1dac4aa87a88ed7 0xa9434287bf0282) (w 0x5044aa476b81fe 0x3fc15286850f7e 0x1f143b5879910ca 0xa9433c80ff0282))) (q (q (w 0x504479879a8ed7 0x11bc20848658942 0x12241b14877815e 0x104c20883791177) (w 0x23ce24888ba91df 0x274007802f081e 0x11041f3843711de 0x219448dc04d0662)) (q (w 0x50434c48658932 0x256e1f3843692ab 0x14a4306827312aa 0x110434c495582c2) (w 0x1284432816112aa 0x219634281410932 0x187c11689d50c01 0x10024dcc167034e)))) (q (q (q (w 0x26e40d488a50bd2 0xce41c3869912ca 0x50428b831d0882 0x2194342852b009a) (w 0x26e60b082a50ed6 0x23a444e809f0201 0xc7445283d90222 0xce41d183a706c2)) (q (w 0x1874449489d8832 0x1a641d184310c02 0x1340a0889d12aa 0xa943b586850a56) (w 0x9ac137827302c2 0x224e29489b90c1a 0x45c45c88a70f61 0x1dac0a0868510ca))) (q (q (w 0x992432c2a51126 0x126448d87d101a6 0x5043db821b12ca 0x19e43d389b70ed6) (w 0x224e152862910ca 0x26dc4498161133d 0x19e4314814110ca 0x23444ca4865854a)) (q (w 0x267c449c15d0516 0x19e43148141136e 0x23ba44ec04d10a2 0x23a619c844107ce) (w 0x1a64250846f122d 0xfac43c48ef82e6 0x21444778411082e 0x2562477c141009a)))))) (q (q (q (q (q (w 0x246e0a08167129a 0x246c0b6822711a5 0xcc434c88ef0c0a 0x2144342814111d2) (w 0x1dac432889d009a 0x1a62469c173054a 0x23a41e0833110b2 0x21440a0878f022e)) (q (w 0x22744698893009a 0x1a143b5886510a2 0x3a152c04d054a 0x17fc1158415004a) (w 0x4ac0dc82550332 0x3a34cc851132a 0x1804098876b87d6 0x1a64475885104aa))) (q (q (w 0xce41ae8361092a 0x265430688490882 0x14ac294815d0516 0x3a34cc04d10a2) (w 0x18041f58849827a 0x108c2f8826490b3 0x224e24a841090cb 0x1f9a44ec3190a21)) (q (w 0xa9416748d392a2 0x2192474c1a50342 0x220421b48ef81a6 0xcc422083e710e2) (w 0x234a438c04d10a2 0x236433a898b1392 0x14b429481410c0a 0xce41d182a501fe)))) (q (q (q (w 0xc40074881809a 0x17fc1f5825711a7 0x23664288411082e 0x17fc11588d30829) (w 0x2364440825304b2 0xa9434c804d10a2 0x59c0f081e909a2 0xa9424a887111d2)) (q (w 0xce41b0835d09a2 0x2162438c04d10e2 0x94c0df81a7054e 0x5b414382271342) (w 0x1344428869910e2 0x1a66152852b009a 0xb3a42cc1170609 0x136a438c1c7054e))) (q (q (w 0x1a643b948818942 0xbbc33b469981fe 0x23a615f88d491b3 0x1dc207fc0ff0ee5) (w 0x8f248dc1411206 0x86411e48a19142 0x1aee3aa86ba929b 0xc7419888ef0ee9)) (q (w 0xc7447749518282 0x20ce064883292ab 0xc540e5837f081d 0x3c1b182cd00e6) (w 0x37431086231256 0xb4c26584370cee 0x5740c3883304ce 0xf9c306893f051a))))) (q (q (q (q (w 0x25444aa87750882 0x14a402681410f02 0x3fc34c82a50a5a 0x472039c7711236) (w 0xc6420b411d8112 0x246e152877e9067 0xd8c26d846f111d 0x10dc3008499115a)) (q (w 0xf9c306827304d6 0x14a402683310882 0x45c03980ff0a56 0x198423384ce911f) (w 0x13419c44cf8746 0x3c04f81108cc3 0x22b60268411005e 0x103a4a8c4d10929))) (q (q (w 0x9cc1378951115a 0x198c31348ad8c1a 0x17dc4c9827d0346 0x18144c386638bf2) (w 0x17dc08b852b115a 0xd841ae84d1099e 0x1cc4478661074e 0x133e29482a501fe)) (q (w 0x11bc20a831911c5 0xafc30786330bee 0x198c3028892915b 0xd8426780af115a) (w 0x13442fb866106ba 0x3fc152852b009a 0x133e447891b00e6 0x183430084031195)))) (q (q (q (w 0x1a4433b826f04ea 0x23542ef466189a2 0x45c15f830503e6 0xa9434887810c22) (w 0x14a4296839d09a2 0x133c33046639236 0x14ac29486630cfe 0xd7407f82a50a5a)) (q (w 0x1e52039c0730746 0x180207fc7890942 0x1dba267c3eb045e 0x19da039c69900e6) (w 0x1a7c3bf466185d2 0x1dba039c2a500e6 0x1cc34c8339111e 0x80c3bd4073809a))) (q (q (w 0xac41578600854b 0x15a416186308563 0x1a6610083048cc7 0x1a7e1ad882b0e4d) (w 0x188c330482b895a 0x223e0f580828cc3 0xb3a449c2070609 0x4f412a48ad837e)) (q (w 0x6840d282ce9237 0xb340d182d092a3 0x1eb447787c6859b 0x248e491893a85a3) (w 0x24ee026816d03d2 0x234237891d0eb9 0x24c4089811509f6 0x11bc08984fa923b))))))) (q (q (q (q (q (q (w 0x247445e879a9263 0x255448e87aa92ab 0xe741d3867505a6 0xc7416883390746) (w 0x24641ed87c285a3 0x1f643da87cf088a 0x183c30d860705a2 0x24f4026831d0282)) (q (w 0x24fc49d885f0316 0x134296852900e6 0x62c19889bc8317 0x62e296852b0a52) (w 0x1340c5826f1245 0x14a4304852d0a52 0x1f444b687c48317 0xc743038443088a))) (q (q (w 0x1cc0c587db0f6e 0xa1c30442d18a52 0x248e08f8240923b 0x1fbc15f89d30a22) (w 0x1f1405d85db0ae6 0x24ec4a487e89277 0x1f141ed839d00ce 0x110c22287d10672)) (q (w 0x1e5448e87a70c0e 0x62c3ed82d102c2 0x14ac294804d0282 0x257a0c5c0730a5a) (w 0x2ec43042d180ce 0x24ee1bd850e8a57 0x60249ec14105a1 0x1cc3bb495580ce)))) (q (q (q (w 0x257e4a587d492b3 0x25624c5c3e70825 0x62e0c587810d02 0x111a4acc4410c19) (w 0x17b428f49958662 0x182a4dcc423133f 0x17f428949bd8886 0x274e2c586569393)) (q (w 0x18224eac4450c15 0x14ca4ebc5550d16 0x276e2a889d98a0a 0x10d24eec5af034d) (w 0x27144df49df896a 0x12bc21a49c5844e 0xfbc21c49e187da 0x37c00749e381be))) (q (q (w 0x279e2a8860893cb 0x9fa4f4c4bf0ce5 0x16d24f5c04b009a 0x166435b49ed874a) (w 0x17b429149ef8b2e 0x27ce282853093e3 0x4024fac1490a49 0x179c28f49f788c6)) (q (w 0x27ee308865693f3 0x18324fec46f082d 0xa8445649ff8aa2 0xd4a456c25504a6) (w 0x14ca500c065078a 0x9ea501c141063a 0x27c42114a0582ce 0x256e21f895a93e3))))) (q (q (q (q (w 0x192a503c5650a25 0x78c42a4a098ae6 0x282e021853290ab 0x942506c58b13f5) (w 0xc1c1a94a0f8bfa 0x284e2fe82549423 0x1a50ac38300e9 0x12dc21d46a78d4e)) (q (w 0x14142a78532942f 0x286e03283529433 0x108a50ec16b04fd 0xc8c2924a1f8646) (w 0x288e03d810e9443 0x9ea173c2ed05cd 0xbb43388a2583da 0x7a413f4a278c36))) (q (q (w 0x952514c2270fea 0xb4c14049cb9396 0x28b62c585c49457 0x1d9a517c5890ced) (w 0x1802518c2030402 0x183c3274a33854e 0x28de0db8216946b 0x234247dca2911f5)) (q (w 0x182251cc227144e 0x240634a3b8ab6 0x12413d4a3d801a 0x29062468410947f) (w 0x1922521c5050a5d 0x184432c4a458a0e 0x19cc2d4892a948f 0x15cc40d4a498cea)))) (q (q (q (w 0x19844178a489497 0x17d42894a4d8b42 0x19ca528c649149f 0x294e49581a705d2) (w 0x2a2447c045111d 0x18fc43840a9855e 0x21c614389c4855f 0x1a1c9c4a70725)) (q (w 0x1a6c00346a38d46 0x1e35080068d37 0x67a350c6d7033d 0x1b740cf46d78db2) (w 0x8963748224833f 0xd6a36cc70306b5 0x1c241ad46dd8e0a 0x1c0e385835a8dd3))) (q (q (w 0xf921adc70d06b5 0x1c641f247058e2e 0xf9638a83e48e13 0x140a385c7350a05) (w 0x1cdc281470d8e72 0x140e39985028e2b 0x1d12366c7550d99 0x1d5435047178eaa)) (q (w 0x1b663aa86d88d43 0x140a1f2c75507c9 0x1d5c36245038eaa 0x1c663ab871c8d8b) (w 0x1b5a34dc7570d35 0x1d5c36e46d78eae 0x1aae3a986aa8dbb 0x1b42363c7530d8d)))))) (q (q (q (q (q (w 0x1d4c37c46d18ea6 0x1c163a987048df3 0x1d2a385c7530e15 0x1d34003471d8e9a) (w 0x67e3a6819e800f 0x1bea374c74d0dd1 0x1cbc37f46fb8e5e 0x1c4e39787128dff)) (q (w 0x1cb2391c72f0e45 0x1cbc351472d8e5e 0x1c0e39787028d47 0x1b2a379c6f50de5) (w 0x1bd436046cb8dea 0x1b5637a86d48d83 0x1bb2357c6f50d5d 0x264414046ed8dea))) (q (q (w 0x1cbe2a58a008deb 0x1e2399c55f1135 0x17bc11f40798012 0x1cde15f877e8e6b) (w 0x1ce610f821d1185 0x1d16120823d0246 0xb2a3a5c1610a65 0x19242f2861f0422)) (q (w 0x1d362ae85730ca2 0x1d4e25884bb06c5 0x9f23aac1c70c99 0xc8c3cf475785ce) (w 0x26462d085dc9137 0xf8c4e2c3250d39 0x952500c421084a 0xf2427a4a558262)))) (q (q (q (w 0x29662c4865894af 0x296e2fa860f0a6e 0x247a52ec21904c5 0xebc0474a5f822e) (w 0x298e15a830494c3 0x2302532c02d04a1 0xd4a533c3df07ba 0x21bc11e4a698782)) (q (w 0x29ae30d867290df 0x1482536c0cb0d39 0x12744314a6f8292 0xed41de835a90c7) (w 0x25e04b80fa94e3 0x10e2539c5f90c9d 0x212c2e64a758bee 0x97c0c0484b89be))) (q (q (w 0x12643374a7781ee 0x195426e4a798b12 0x36400386b494f7 0x3ac52e82568d6b) (w 0x1d042b84a5d815e 0x88c13147418e06 0x136a53fc0cb14fb 0x29aa540c471093a)) (q (w 0x13041b14a838996 0x2a1e2f88262950b 0x1baa544c61f0c99 0x1ab2375c2c5033e) (w 0xdf403a46ad800e 0x2a360a485229517 0x137a547c37f0c99 0x33c5364a91877a))))) (q (q (q (q (w 0x2a4e05f80f494db 0x18ca54ac06701ed 0x38c0074a978c2a 0x39c4f24a9981ba) (w 0x7440e9865893cb 0x95c11382909537 0x242454d4a9d84b2 0x1c3a484c1d1039e)) (q (w 0x19ec45f470f8db2 0x2a861778a6a953f 0x2342551c67b14d5 0x17bc2914aa583da) (w 0x7440e78266954f 0x2aae0d686349553 0x2fa54bc2b9152d 0xf429146ad8d5a))) (q (q (w 0x16c05c80f8955b 0xe3c1ca851e955f 0x2ab601d8aac9563 0x186c17784cb0ce5) (w 0x2ad626587ee9567 0x120a55bc5a10bc5 0x1ba434e87210166 0x186432d4ab98e0e)) (q (w 0x105255ec2d71577 0x19ec5414abf87ce 0x13741c686569507 0xb5c1804ac18946) (w 0x2b1604986ac9587 0x23c2563c06701f1 0x640bf4ac980a6 0x2aae0d78aaa9597)))) (q (q (q (w 0x19cc33b85a10d29 0x5de0bb8264959b 0x196a567c16b0505 0x3941414ad185a6) (w 0xc7424c843a95a7 0x2b5e251865a95ab 0x125256cc6190cb1 0x22fa56dc41306f2)) (q (w 0x15ec41f4add8b4e 0x19ec4164adf8592 0x2b8e0a0828295c3 0x2b961b3836b0ff5) (w 0x230a573c7510b35 0x184c3194ae98582 0x2b0e15c8ac295d7 0x2bb60fa81fb0dbd))) (q (q (w 0x14c2577c2dd0605 0xb8a578c5a502ce 0x17d433b46f18de2 0x2bd61f3843c95e7) (w 0x98a57bc3dd07f1 0x5240bf48b7916e 0x2bee30e836295f3 0x2bf604781030111)) (q (w 0x192a24ac3610929 0x7bc5294aff8c3e 0x2b7e56f8a6b117e 0x69c468857b0c95) (w 0x19bc2fa852e9603 0x2c161788a489607 0x2c1e251849d0e05 0x2c26251849d0e0d))))))))) (q (q (q (q (q (q (q (q (w 0x1042256c4510959 0x20e2585c3e70882 0x19e441f4b0d81ca 0x2c461d28676961f) (w 0x137a589c39d07a9 0xc7421e4b15877e 0x17ec2994b178192 0xb041824b19887a)) (q (w 0x22de16d88b69637 0x14cc29781ed02d9 0x2c7e24c84dc963b 0x16ca532ca6504a5) (w 0x2a3c5874b2183de 0x2c8e2308626951f 0x2c32592c3ef001d 0x124440f4b27844e))) (q (q (w 0xbc43384b298af2 0xbac5024b2b8b52 0x2cb633f8606940b 0x1802597c40d04ad) (w 0xe842da4b3188be 0xd2c1c784dc9667 0x15407b4b358762 0x2ce61a280f6966f)) (q (w 0x2cee108820b034d 0xd4c1a58055065d 0x2cfe0288192967b 0x2d0616c814d04c1) (w 0x1a8c536815104c9 0x147a5a1c6df0db6 0x22a5a2c38d0712 0x9ea5a3c08d003e)))) (q (q (q (w 0x130421a4b4982b6 0x14bc0c585309697 0x18c25a6c6530317 0xe9419d4b4f857e) (w 0xf0e1e184dc96a3 0x1d25a9c5730c9d 0x7e045808d003e 0x182a5aac0c90501)) (q (w 0x1a043054b578d0e 0x9c1c0807496b3 0xe06043808d0376 0x15cc5adc6890c91) (w 0x2d7e246841696bb 0x282a5b0c5650a29 0x14b40b74a0b8082 0x281a5b1c04d03da))) (q (q (w 0xe8c19d4a07860e 0xfbc21c8b65886e 0x1634190851e96cf 0x2dae2c5865c96d3) (w 0x143a5b6c5410f19 0x10525b7c5770272 0x17e42ff864f0a16 0x15543044b7184a6)) (q (w 0x14bc039853096e7 0x2dde282850e96eb 0x1fc25bcc67f1475 0x14142864b7b87b6) (w 0x7bc5124b7d8aa2 0x2dfe070800e944b 0x30c48d4b8181b6 0x2e161f384389707))))) (q (q (q (q (w 0x273a5c3c16b13b5 0x28ea51fc227147e 0x1240b74b898d0a 0x15442828b749717) (w 0x2e3e05d83fa971b 0x2e4606680d10d4d 0x2e4e383835b1402 0xc7c1c9c3930735)) (q (w 0x2894495439b8b22 0x2e5617386750ce6 0x24725cbc48d0ca1 0x39c5c24b998aa2) (w 0x11cc24d84da9737 0x2e7e23d891e973b 0x2e861608aab0609 0x2e8e228845707f5))) (q (q (w 0x18025d2c0bb07f9 0xbc2084ba78a0a 0x11e452f4ba9881e 0x2eb608b80f29757) (w 0x2e324b1c9630cb1 0x16a433a4baf8b12 0x2ece0f8810e9763 0x13ea4e4c9c904ad)) (q (w 0x2ede3448bb587a6 0x19d25dcc5a10cdd 0x2ef62d38bbb8976 0x4fa5dfc54d069d) (w 0x12fc33a4bc18386 0x169c26686749787 0x2f1e3638126978b 0x3e2595c61b1655)))) (q (q (q (w 0xe8c21c4bc980c6 0x110421b4bcb886e 0x2f3e05d880a979b 0xc025e8c67914d5) (w 0xde42094bd385b6 0x2b6c2084bd58822 0x2f5e2c4851e95b7 0x181a5ecc6111085)) (q (w 0x15443034bdb8aaa 0x2f7e16d880c97bb 0x13f25f0c6810c0d 0x12c21b4be38236) (w 0xf9c2208be5886a 0x5a41d485b497cf 0x2e325f4c5330a5e 0x296616d861114b2))) (q (q (w 0x181a5f5c0e30879 0x2fa45f6c4430d16 0x1242218a170876 0x143a50bc3370a66) (w 0x18445ef4bef8ae6 0x2fce124850e97e3 0x2fd6004800d0189 0x206c5af85070c0d)) (q (w 0x2d7e03180f69037 0x2fde3378b210ce5 0x3da5fcc0d304c5 0x12845ec4bfb81a6) (w 0xcce199843c97fb 0x2ffe23484630821 0x291a600c5f717c9 0x12fc27d4c038b16)))))) (q (q (q (q (q (w 0x2bfe2b98afe980b 0x161a603c1e30bc1 0x14142884c098392 0x303625788689817) (w 0x2572607c2db05fd 0xb6c131495d8582 0x34c609c21b1823 0x2f8e25f8be2982b)) (q (w 0x305e10383c50b95 0x2f9260cc1c70b0d 0x15643064c1b87da 0x2f3e08b8bce983b) (w 0x8ea60fc2030b95 0x8d41464c21857e 0x309623784de9847 0xc6c321802f04b1))) (q (q (w 0x2564288850f11da 0x2caa613c28b0266 0x19ec56f4b2b8cf6 0x30a615a830095bf) (w 0x178a615c5ab0bb9 0xcec21a4c2d8b4e 0x23444e381a6985f 0xfb426184369863)) (q (w 0x30d61f684369867 0xa0a61bc1610329 0xebc27d4c3985de 0x1a244264c3b8932) (w 0x17cc10c8282987b 0x15cc33d8648987f 0x1a143044c418c36 0x3116246840e9887)))) (q (q (q (w 0x9f2623c16104fd 0x11bc327494d929a 0x2b7625d8adc9893 0x4fa625c6d102b1) (w 0xa1412941c18382 0xa1409988e4989b 0x31462058510989f 0x5042c488dd1871)) (q (w 0x99246ec5230a3e 0xcdc5924c539032 0x16d2592c43b086e 0x11441ad4c5583ce) (w 0x168429a4c5786e2 0xb7c17086b698b3 0x3176222860698b7 0x260a62fc0d30ff1))) (q (q (w 0x143c630c50d037e 0x15cc42686490bea 0x7640a94c638d0a 0x1d2a632c51f0a46) (w 0xdb41a54c678a0a 0x31a62b383bb0c5e 0x31ae1a880ef09b9 0x1a9a5b4c53d16d1)) (q (w 0x26d2636c0b5017a 0x3043544c6f88f2 0xafc2b84c7187d6 0x121c1f68c0c98e7) (w 0xbac1728c30981b 0x31d615581009863 0x31de2a085470fb9 0x98a63cc2e712e9))))) (q (q (q (q (w 0x69a63dc0d31032 0x193432481c70542 0xb4010818e98fb 0x1ce639c823c98ff) (w 0x18ca5a5c3ed1695 0x160c2894c818586 0x319e2a98c669907 0x16ca642c1b30c69)) (q (w 0x8ea643c1f1075a 0x108a642c2c3190a 0x322606b8265007e 0x21d616d84a110e9) (w 0x31fa645c4a10ff1 0x45c54a4c7f8372 0x323e2c58520991b 0x2952648c46f1109))) (q (q (w 0x59c4f94a558186 0x20ee41d842093e7 0x1822649c13d0635 0x4e44e84c958abe) (w 0x32662d08974992f 0xd2a64dc13d11d9 0x126433a4c9d86de 0x157c3064c9f8b12)) (q (w 0x328e33f86089943 0x19dc652c5f70879 0x2d662218b58994f 0x195a654c6810c11) (w 0x322a655c6110942 0x15bc3184cad81a6 0x32c6064843c995f 0x14c4659c3a50671)))) (q (q (q (w 0x314a65bc74b196b 0x16845a64cb981a6 0x32f6144860c9977 0x2d4e1fc846f16a5) (w 0x3252548c4771521 0xc8c4a24c958512 0x33062048b7c997f 0x245a661c3690905)) (q (w 0x17a445249178942 0x2dca662cac10712 0x155465d4b738cfe 0x331e018831a9977) (w 0x33262bc83cf0bc9 0x332e1f3843f1481 0x28fa604c3831811 0xf9c5e64a3f850e))) (q (q (w 0x326633d8c98979b 0x2d9a666c4891029 0x186c5474b67801a 0x31ce0d88c72951f) (w 0xe6a24ac35d0929 0x157c613439b894e 0x2a3e33c8a8e984f 0x2b92631c55b18c5)) (q (w 0xecc1cd4ae588fa 0x11c423b835a8737 0x2db62a68b6c999f 0x974353870d0be5) (w 0x1fdc192832301aa 0xf6c186841f0842 0x5fa12ec3db07f2 0x22fa668c14b00a6))))))) (q (q (q (q (q (q (w 0x1a0c5da4cd38cfa 0x33561448608976b 0x3d266bc37b0ca1 0x336e0698cd980ce) (w 0x143c66ec379198d 0xf8c066842299bf 0x158466a4ce18646 0xa5c14c826099c7)) (q (w 0x26b64d6852099cb 0x147a673c1d303a2 0x34c07a4ce98646 0x33b60f38b3299d7) (w 0x1942677c61b0c01 0xfea678c57b0592 0x1c9c2554cf38bda 0xfb421e4cf58dba))) (q (q (w 0x354111826499ef 0x11f448383f899f3 0x18cc00d8ae899f7 0x167a574c3fb07f2) (w 0x6ac0944cfd83b2 0x340632f860099ff 0x14da681c5af0ced 0x19e445f49dd93ba)) (q (w 0xffc1868a669a0b 0x341e316856707f6 0x1362684c4b70879 0x172a685c45308ae) (w 0x3112686c1cf03b2 0x115c3844d0f887e 0x31361138c4c8e13 0x2c92688c2c10c65)))) (q (q (q (w 0x344e00584b901ba 0x345630b84a50cad 0x1ada68bc8170cb1 0x1ffa68cc4a5094e) (w 0x19f45504d1b843a 0x347e2c086489a3b 0x348626e836909b5 0x32f2691c6850c0d)) (q (w 0x1a143df4d258abe 0x1a146714d278f86 0x1a8c36981549a53 0x34b637487209a57) (w 0x34943b84d2f9986 0x34ce19385229a63 0x22941c883251311 0x202413f49898fe2))) (q (q (w 0x5842a985309a6b 0x16dc2ef4d378a0a 0x49c35186c88b6f 0x1b6c36881529a73) (w 0x1edc68287b49a77 0x2d5e2218b569a7b 0x2bb269fc3c10b95 0x3506180830505aa)) (q (w 0x192266bc37919ad 0x2ec3b94d438bf2 0x2ac23481009a8b 0x1b6438d847e9a8f) (w 0x2c9419d843a9a93 0x8f400c8d389a97 0xc7c20f4d4d8476 0x6941654d4f894e))))) (q (q (q (q (w 0x67c3784d518342 0x354e14289808de3 0x58c6aac3370a65 0x127c24d87069aaf) (w 0x356e0e9859a9ab3 0xa0413e815b11fd 0xb9c33b4d5d8512 0x358618488c09abf)) (q (w 0x105252ac28514a9 0x86c5fc4d638186 0x3596663850e97f3 0xce26b3c1410a6d) (w 0x153c2984d698086 0x14c4026852e9ad7 0x35be38587069adb 0x9825f5c33717d5))) (q (q (w 0x5240c04d718292 0x35c610d8d709ae7 0x3d26bac31b0a29 0xf9c6174d778176) (w 0x15a435b4d7997ce 0x35f60a489529af7 0x2e2e13d8b8b04f9 0x28426bfc31d0a69)) (q (w 0x260c2864d8180ce 0x1c2c2f949838a1e 0x361606a84209b07 0x22de25080d3116d) (w 0x2462436c86d04c1 0x361e0698a87950e 0x343a6c4c4430671 0xf9c5d44d0f87ce)))) (q (q (q (w 0x10741334d8b891a 0x363e15f82fe9b1b 0x9026c8c1170605 0x2a9c44a4d93857e) (w 0x48c0c14d958292 0xcb406b89f09b2f 0x366e36386da9b33 0x367630984750c5d)) (q (w 0x9826cfc2ef13d1 0x60a553c149154e 0xb4c5aa4da180ce 0x36546c6886c96ab) (w 0xcea6c6c14905b6 0x47c11d4da3809a 0x163e2c786b69b4b 0x18c26d3c2031b21))) (q (q (w 0x34c4dc4da98c22 0x10926d5c3230b16 0xf04191853d18d6 0x1fc42f68ce898d7) (w 0x36be05d886e9b5b 0xcea6d8c11f0305 0x80c17f4db3808e 0x36de1698bf89b6b)) (q (w 0x1b6a6dcc05d14d9 0xb409f4dbb94da 0x36fe06580f29b7b 0x9826e0c21d0475) (w 0x165c32b4dc38442 0xc426e3c4a31b8b 0x13da6e4c6a70dfa 0x2bda6e5c4b9087e)))))) (q (q (q (q (q (w 0x1a8439d4dcd88ea 0x374610f86b49b9f 0xf1a6e9c6a315d9 0xdb426f470f8e1e) (w 0x1b926eac3b906a6 0x82402e80550d36 0x376616b8ad89baf 0x6026edc06706a5)) (q (w 0xdc0be4ddd83aa 0x51c34e4ddf8306 0x11443174de18db6 0x3ac4104de38c26) (w 0x11cc5384de58ff2 0x1b6a6f3c4db09ba 0xa143fa4de98b26 0x37b602583389bd7))) (q (q (w 0x37be16081ff05fd 0x172c6f8c1af0b85 0x37d608f88e69be7 0x21926fbc47709bd) (w 0x37e60698039006e 0x1b3a07ec29d01f9 0xda42e6429d8dae 0x37f616983009bf7)) (q (w 0x159c31783690b85 0xe2c1c7834a9bff 0x380e072895a9c03 0x1b7a14ec29d02a9) (w 0x2032702c2dd05ae 0x33ea4fcc58b13f2 0x28ac4064e0787b6 0x18644064a2b8282)))) (q (q (q (w 0x382e1c8835a9c13 0x1482706c1410a49 0x11ec58a4e0f8bce 0xbfc0ba88bc962b) (w 0x2f1e5e386da9c23 0x14826ccc1511b31 0x34ca709c1d503ba 0x5d411d4d338296)) (q (w 0xc6a0bac2ff117a 0x11e43194e15804a 0x38660da85cc9c2f 0x1a7270dc55d0bbd) (w 0x34407a4e1d817a 0xfc0c04e1f80a6 0xe2c2e54e218072 0x12fc68e4e23872a))) (q (q (w 0x389600e81829a3b 0x1b7a713c67d14d5 0x1a8c0ea82970362 0xc0c18281810306) (w 0x38a607580ed01a2 0x2e44353832d0845 0x2bde2288af69c57 0x38b63b88c390f01)) (q (w 0x27ea717c4550be5 0x129c20f8e318722 0x1ba439084809c67 0x2e8c39284808dd3) (w 0xdb4211841f1722 0x38d61ed83fb07fa 0x2ed271bc3590901 0x38842114bb5897e))))) (q (q (q (q (w 0x19d2710cb910d4e 0x168425f82ef0d06 0x38ee1778c989c73 0x56271ec47515d5) (w 0x38fe0bf8183039e 0x38d438d838f0db1 0xff41b68ba30902 0x333a71ac3db07f6)) (q (w 0x134c24f80f31722 0x3d2720c3db07f6 0x390e5c886a700a6 0x14c211803f02fd) (w 0x1c6c2404e4581a2 0x4a40ce82249c8f 0x1b2422a8e3f0be6 0x19c18f8b930d9e))) (q (q (w 0x2e4434d86a30e1a 0x107c06880cd01a6 0x183c32b4e4986da 0x89c7164e4b8c9e) (w 0x7ec36d4e4d8ee2 0x38fc0c181cf0da2 0x392400b801d02fe 0x393e06880d3157a)) (q (w 0x3946191830d1c91 0x1adc39d8615195d 0x30e2657c4750db2 0x394e3da87ef044e) (w 0xff272ac6150c61 0x107c11a83fb1ca2 0x562728c7f907b6 0x33fc09481810336)))) (q (q (q (w 0x2bb47144e579c7e 0x33406886a3157a 0x6c417182fc9cb3 0x33fc094819d0336) (w 0x5fc0a08e4c85fb 0x1bbc3648e5905fa 0x3ac076869b0d46 0x32411a8e510172)) (q (w 0x1fe406880cd01a6 0x107c1918e489ca3 0x26641c5835a9c93 0x1b6272dc41d1722) (w 0x120438d8e4d094e 0x17ca72ec4d30c52 0x146614c8ad90a32 0x32be36c8caf1c8d))) (q (q (w 0x1aec3508097053d 0x179c318856f0e76 0x129c28f8e530bde 0x7ec17c8caf072a) (w 0x32472e82fb0406 0x73c0a084d3083a 0x740c1817f01a6 0xdb472d8aaf002e)) (q (w 0xf6c1fd83fd1746 0x129c72640979ca2 0x25c71f86cf0dba 0x5fc0a080d30192) (w 0xdb472d8017003a 0x39445d18e1f07f6 0x25e66c83db07fa 0x107407683f7069d)))))))) (q (q (q (q (q (q (q (w 0x186428c83008d77 0x33fc576817f05ae 0x394228cc4ab1c52 0xf1a35dc0970d76) (w 0xbf40c182010406 0x35641ac84a51332 0x1bbc34e841d1cb6 0x1a6c35186c90e22)) (q (w 0xbf611a80d301a2 0x395c39380eb0a31 0x1a6c36786a30d92 0x8d406980d101da) (w 0xd541ab836709be 0xf6c35d83f905fa 0x3ac05980b91ca2 0x391217ec09701da))) (q (q (w 0x1b2c71086a719fe 0xd6c1b48dda8a33 0x8d405c80b30a32 0xf6c17e8423071e) (w 0x25c1fb8e5108a2 0x1bbe16d86588d77 0x204c657c61b0f01 0x1b3c3648e569c43)) (q (w 0xc8c192869b0d46 0xc241ad4e4580ce 0x391e211838f094a 0x2e40598e450845) (w 0xf6c7234e4587b6 0x60c08f82549c8f 0x17cc10c822115da 0xc8c192870d0d46)))) (q (q (q (w 0x391c255845900ce 0x180c722825b0522 0x3944211838f015e 0x2cc17e85190e62) (w 0xfe411a80970172 0xbf464683db0d76 0x5fc67f8180812f 0x25e04b876c85fb)) (q (w 0x1466211834101e9 0x134c35dc01701f1 0xf6c1fe83fb1c82 0xf6c28c83fc99ff) (w 0x39164e28d589c83 0x1e9a723c8390f4d 0x1e5c3d2879d1a3a 0x1e04702865a8f4b))) (q (q (w 0x1ddc2408d1d08aa 0xd6a726c7710efe 0x38fc0908e4d08ea 0x39241a08323063e) (w 0x1a6c35187250d9e 0x34406680d31c86 0xff41b6841f0ff2 0x1972721c3db07f6)) (q (w 0x9043d28e4f0a3a 0x34c20f82f905f6 0xf6c1fe83fb0ff2 0x1d745da87a09c93) (w 0x1fdc12087a70f3a 0x45410182f905f6 0x5fc0c181131c92 0x390c00b801d155e))))) (q (q (q (q (w 0xf6c1fd83fd08de 0x1a0c10187a09c87 0x17e417789e91c52 0x1e7472c8e470f4e) (w 0x390c05d80b90f2e 0x33406980c90526 0x38a630180970ff2 0x17ca28cce5b0a31)) (q (w 0x2e8c28c4e43843e 0xf6c1fd83fd06da 0x1a8c11245199c52 0x1844703835a844b) (w 0x1462714c4a5094e 0xff228cc097115e 0x14641ed80b9061a 0xff41a089768a33))) (q (q (w 0xf6c20f876f0176 0x393608b84de9c93 0x25c72488af19fd 0x115470540978a32) (w 0x1a8c702865b0cba 0x382e04b876c8a33 0x39262d782f112e9 0x5f2727c6cb0e19)) (q (w 0xae472a4e518252 0xc3418f88c09cab 0x146635385189caf 0x3892625cc4b0db5) (w 0x5ac2994e25802e 0x183c568827c9cb3 0x2b2e0098aca95a3 0x396e00980190305)))) (q (q (q (w 0x397609082bd0481 0x1ba272fc1af0305 0x196c32e86170722 0x2aee16f8aba9cc3) (w 0x201e10d8121100d 0x196a731c077009d 0x171a732c619052e 0x171e0fb818103b2)) (q (w 0x399e2a785a11485 0x120438d831f0db1 0xc8c6b74e6986da 0x7dc36d4e6b863e) (w 0xdc42b84e6d83fa 0x11f423a87069cdf 0x370615d8dc09ce3 0x76a71bc3551c6d))) (q (q (w 0x18ba739c0bd0246 0xb9c5354e758bd6 0x204c32487b10b02 0x19ec3ea4e778c36) (w 0x5ba73bce770cfa 0x248c5284e79808a 0x30f43448e7b856a 0x39ec4264e7d8ae6)) (q (w 0xc9472b4e7b8ae6 0xdc46fd4e578612 0x34743b84dfb8dd2 0xa601481c09cff) (w 0x70671184511bf5 0x26a539c58114e5 0x16846b5409b81aa 0x15c1a74d6b8a0a)))))) (q (q (q (q (q (w 0x1bec3644dfb864a 0x3a0e2fa850c9d03 0x1432742c5af19a5 0x35453e4e878a9e) (w 0x3a26009835294fb 0x1732745c581027d 0x237c33a4e8d8406 0x27d429185890bde)) (q (w 0x14147434e8f8292 0x17340e9859e9d0f 0x6cc0944e918b86 0x3a560da856e9d27) (w 0x1b7a74bc38f19e9 0x5cc04b4e9985b2 0x7640ea8a46812f 0x322610d8c889d37))) (q (q (w 0x15dc2874e9d98da 0x145274fc55d025e 0x3a862ae812f0aee 0x3a8e1aa83570955) (w 0x23445d8c2f11761 0x3a9e2c0883e9d4b 0xf6c3cf80b31c55 0x3a761ed8e9c9d53)) (q (w 0xc0c34e80d71551 0x1b7a755c2d914fa 0x39142114ead9742 0x6c1ed80b31722) (w 0x127c24d836706b6 0x3ab654b8eac9c8b 0x39341ed8e4507f1 0x369428a4e459042)))) (q (q (q (w 0x369631985650bd6 0x3192755ceab1d59 0xafc31a4ead955a 0x3ac63cb87b51d5f) (w 0x381c31a82f7102d 0x1a9c01c84229d67 0x45c0598b9101ee 0xdbc7594eb587b6)) (q (w 0x8ea759c3db07f2 0xa147054eb78bd6 0x108c1a083f89d73 0x1b843864ebb87b6) (w 0x33e42f982d90a36 0x3aaa04ac09514fa 0x12ac75987290e5a 0xd5c1aa801b01a6))) (q (q (w 0xd4228dc3db07f2 0xe3c1c5842301da 0x208472283db19ea 0xad409989c89d57) (w 0x3aac6f18e3d0aca 0xfe41838821015e 0x24624e4ce0b07b6 0x172a759c3db071e)) (q (w 0x1cf40ec856f067a 0x99c01f869d15d2 0x3aec07b82f705f6 0x34440698423012a) (w 0x33d422c8de31c7a 0xc244e440959d66 0x302a4e4c3db07f2 0xc8c3f08eb38aa6))))) (q (q (q (q (w 0x24641fc83070266 0x27243da80970f26 0x154c3d749c987b6 0xe3c1ca85150a3e) (w 0x179c11d811f19ea 0x15943198e3d0bd6 0x1e143cb8eb1057e 0xfe41838e45012e)) (q (w 0x25275dc3db1392 0xf6c1fd83f90036 0x2567228ebb152e 0x2541b7851b1d61) (w 0x27241fc83fb1c8a 0x6ac17f409587b6 0x1b7a28dc23b1a9a 0x1dfa4e4c2b7057a))) (q (q (w 0x313c7054095812a 0x25441080af1d63 0x3af605d879c9d77 0x3aa4751c7311d45) (w 0x3a8a754c31d18ce 0x3abc75484231722 0x2547228eab06de 0x20841ed83f90036)) (q (w 0x1e7a751ce0b1d76 0xc7420e8c67143e 0x7542924ea987b6 0x7e42dd87150606) (w 0x2ba42b783510be6 0x3443a186a3044a 0x108c5c880eb01da 0x344405980bb1d52)))) (q (q (q (w 0x3a8c1ab84591bc6 0x2a5c04a825b1c16 0x20841ed83f90036 0x3adc31940959d76) (w 0x25604a877e844b 0x145222cc1150eb1 0x1de2574c55d0ae6 0x246409983231d66)) (q (w 0xfe4183877107b6 0x2e52688ce0b07b6 0x272c3bb87810cfa 0x3ae472283fb015e) (w 0x12641ed8d11044e 0xc942114095812a 0x344605d87a0972b 0xf6c04a88af07f5))) (q (q (w 0x340e1788d02812b 0x2e52722c5890ce9 0xaf435b4b9581ae 0x3aa605c8eb49d47) (w 0x3aae04a849f199e 0x2b8633d8ea515c1 0x354a752ceab19fd 0x24643b84d538266)) (q (w 0xf6c67a838f1d57 0x1dfc04a847d08a2 0x2cc5ca869c9d6b 0xdb439483fd0172) (w 0x25b41c786e90956 0x18a404a845107b6 0x25b67528eb50ee2 0x3aca75ac2b90601))))))) (q (q (q (q (q (q (w 0x3a943bb4ebb8266 0xe3c06489429d7f 0x89c2288cf51072 0x3b0604a847d1d72) (w 0x3b025a4c2e71691 0x2112752c96d1d4a 0x3ae43bf867d1472 0x11bc4b68ebf1d4a)) (q (w 0x1f4a4b6c76f012a 0x11e43bb4ea598ce 0x3f404d4ebf812a 0xff400e869d14fa) (w 0x322410d8e9d047e 0x25b204dc6c107b6 0x390207eccff0176 0xbec0e046c181a6))) (q (q (w 0x7407c82411cee 0x11bc24c8e35002e 0x1b041ed83fd0fb2 0x8d404a80fd1d7a) (w 0xff207ecebf12da 0x12ac1b6873118da 0x1c7a67fc45119ea 0x33fc71b87250136)) (q (w 0x26e1ed8c8908a2 0x6cc392c6c3024d 0x17ac00e86310d2e 0x3346d7823d0482) (w 0x322604b80bb01a2 0x33d41c782bf1286 0x3f4268896d08a2 0x77a67fc09508fa)))) (q (q (q (w 0xaf436686a102ae 0x87428f82fb05ee 0xe3c1cb83950e36 0x3e411f87350482) (w 0x7400086e90902 0xff471a836d002e 0x25c1ed8cff0176 0x13444b6809508a2)) (q (w 0x34743c2415781fa 0x33fc04d43978f26 0x55c07e84d1012a 0xb940d3409592da) (w 0x319c3f1409b85d6 0x25604a878081fb 0x136a0abc36d07f9 0x1aec1fe496d9bca))) (q (q (w 0x1aee1ed8ea91722 0x1aec26e8389199d 0x25b43fc841f022e 0x178235dc09507b6) (w 0xb1c4688b3b0b52 0x15e4324864b06ea 0x13341b1496d8c36 0x25b45708cff898a)) (q (w 0x6fc328496d8cf6 0x37962fc89e895c3 0x1dfa71ac8d10c99 0x21043b84e779cfe) (w 0x210604a87f90192 0x107c41b81611135 0x21043cb87f90192 0x2106705809507b6))))) (q (q (q (q (w 0x1dbc44dceb90ee1 0x210604a8c5f1082 0x39fe33e86830fcd 0x3a92644c2bf1911) (w 0x1eb420f831d0646 0x1e2c04a83db18be 0x1dfa35dc6bb012e 0x1dc43fc8c891a3a)) (q (w 0x317c04a88410d76 0x39c41fc46bb812a 0x168410885dc9083 0xc8c07e4c898aae) (w 0x1e5462f87b7063a 0x1aec1ed841f012e 0x89c6234095812a 0xb640fc830281fb))) (q (q (w 0x3a760ea81548d77 0xd6a754ccf914fa 0x2a046908b910712 0x128407580b909ba) (w 0x3af615981a69d73 0x70275fc0110d4d 0xc3c2cd83f903fe 0x1a6c36b87511c52)) (q (w 0x55436786d50dba 0x14740ec8221007e 0x108c68b826304ce 0xc346b04ec187b6) (w 0xff41dd8e889ac3 0x1a6c3a8830f0b36 0x55436786d50dba 0x185c1c8851d03b2)))) (q (q (q (w 0x210c06a865d10da 0x107c01e809705b6 0xc3e04a87f907b6 0x3a2605980b90d4d) (w 0x1dc2761c0fd0ef1 0x35841fe4eb19d62 0xf6c7148e891d8b 0x33404a84a7094a)) (q (w 0x25c7604e2981a2 0x29f425384a50942 0x3ac4069809505b6 0x38a67148e409d63) (w 0xdb425086e9015e 0xff425384a51042 0x3ac404a83db015e 0x3ac62c986589c83))) (q (q (w 0xc942118035069d 0x3b1e4688d529d83 0x32444d8ec30ee1 0xf6c20f87f90646) (w 0x302a44dce411c16 0xc3c44d4c0b8266 0x22bc1fe430f9c82 0x34da44dc30f07b6)) (q (w 0x1dba720cc6713da 0xdb4374430f861e 0x3b260d9823a9d87 0x381432c85bd05fd) (w 0x184415f86310cc6 0x19646ad82fe9d97 0x1a241e484fa9d9b 0x3b4654d82fe9d9f)))))) (q (q (q (q (q (w 0x9040d9801d024d 0x1712769c2bf0c62 0x2ec7144ed58b26 0x12847614e29861e) (w 0x226c04a84a7094a 0xc3c0bd8e299c52 0x27b41758bb29daf 0x39c25d9c74b0a62)) (q (w 0xfe405a80bd0d3a 0x1b1c7694ed987fa 0x3b6430883f71ce2 0x107c01e89fb0722) (w 0x2f44614ed387b6 0xfec6408e65016a 0xf40ee8ed3110a 0x1fdc3fc841f13f6))) (q (q (w 0x25404b83db0c22 0x3a0a04bced7061e 0x3206409855d0ae6 0xb745c88ae71a29) (w 0xc341b68e611cd2 0x6cc2e64e658646 0x146417b82f90482 0x398473280cd01f2)) (q (w 0xc3419e8d4f0682 0xf41b683f7012a 0x3b5c3fc83db083e 0x226c04b84d1061e) (w 0x3a942388b92812f 0x107c6a7831d0646 0x226c1b6830d07b6 0x25604a8ed7012e)))) (q (q (q (w 0x25c3d684711cad 0x2543fc80cd083e 0x5ec76b83db1136 0x49a04ace0b061e) (w 0xda41a540978362 0x2547148c5e82f7 0x25618783db171e 0xc3e2ac8cb50a65)) (q (w 0x325219ec9ed0a61 0x157c65445198d0e 0x1fe475c841e9137 0x2543be4b8f87b6) (w 0x382e23c8880996b 0x31fc04d4e29822e 0x323c3bd427984f2 0x66428885d90a02))) (q (q (w 0x1de42af8515123a 0x9e413d814102c2 0x21c40988021005e 0xfd4627809d018e) (w 0x338a13cccb5044e 0x300c3bd45d98d16 0x38a43bb85d918ff 0xb4c763877f0ef2)) (q (w 0x9e407e89cf1452 0x226c2234279996a 0x1e041fa84191a62 0x9e665a827904b6) (w 0x226e12988d11159 0x65a416c6791059 0x69c10881979ad2 0x1d2c0f789ed074a))))) (q (q (q (q (w 0x17f414085591012 0x1dba647c27f045a 0x1564304427984f2 0x34c609789d099c7) (w 0x9e414482850f45 0x16942984279812a 0xf2c1e883629caf 0x246459c84de87a3)) (q (w 0x3b3a59cc0d3022e 0x16ac2f04e61897a 0x399646886470416 0x39a62b9855d0a1d) (w 0x69a752c46f1041 0xde418d4eb98b02 0x3b4e4cd850e9d8f 0x34aa76bc69d1ab1))) (q (q (w 0x3b6632c805d0b26 0x338c399899d0a1d 0x4cc2af85051816 0x143c017899a8e67) (w 0x162c674499b8a22 0x1de41918eaa933b 0x1a1c1fa873307b6 0x157c306885f088e)) (q (w 0x32d413c841907ea 0x1cce33c885e84f3 0x2eb2605c5671af5 0x322c3c04d7b81a6) (w 0x3aae3b880d31917 0x287a76dca0b061d 0x9e43b74edd87b6 0x3b7e0698edc84f3)))) (q (q (q (w 0x1962770ccad0f2d 0xe342e24ee383b2 0xa2c65a4ee58b9a 0xc7c1a7427984f2) (w 0xf6c5ca8e8906b6 0x3b9e18d88ca972b 0x2d7a13cc2790edd 0x2c145294b5f822a)) (q (w 0x3ba61e48e64960b 0x334a775c55f10bd 0x14147344eed8b5a 0x3bc622e84929ddf) (w 0x187c0d389971cad 0x123c1b14ef38bea 0xb747684ef5890e 0x3bde46b8b4e9da3))) (q (q (w 0x7e476a4ef9857e 0x3bee02a80f49dab 0x323a77ec5890a69 0xc1c5b04eff82c2) (w 0x3c0615f8daf169e 0x19da781c5ad0671 0x146a782c10f190e 0xb6c60980d701aa)) (q (w 0xc3a06ac21b057e 0x3c1e28280d782c2 0x3c0088e430d4d 0x39ac06d80e106b6) (w 0x1844211831f064a 0x11d423e83db0192 0x1dc2721c27911f2 0x32413c8e431826)))))))))) (q (q (q (q (q (w 0x319c0258f069c87 0x390e72187809cd7 0x1eda784c01d10dd 0x18447804f0b92e2) (w 0x4bc04d8d5c9e03 0x1e0413c855f1e02 0x3543b84d5d8d02 0x3574785827902e6)) (q (w 0x32d434082791c86 0x162c19189b881ab 0x38478387e11abb 0x390e06487ef0832) (w 0x3247218c130f69 0x3b12721c7ef04f2 0xf6c4e984a7094a 0x3c1e2f38ce89e03))) (q (q (w 0x3b7406680d11e02 0xa2477f87e10b16 0x1fbc72180bb0832 0x30543da4e4384f2) (w 0x1fbc3f38e431dff 0x32d4340868b01aa 0x199c40440d584f2 0x390e0b08c470502)) (q (w 0x390a780c9eb001d 0x3543bb4e438ab2 0x3c2e1f98ba681ab 0x1dfc13c89a701a9) (w 0x11f423a86b681ab 0x373e6e7856e9e1b 0x224a787c3cf0635 0xbac1414893822a)))) (q (q (q (w 0x3c4e0b08e411e23 0x35a78ac2b51001 0x20043b840d781c2 0x3c6608980f29e2f) (w 0x3c6e65a80d51929 0x9e478ec2bf1e2d 0xbdc4054f1b9e36 0x32543da880117f2)) (q (w 0x35413c80bb1e36 0x15643ee40d5996a 0x5444614f1b8ac2 0x3bf618e8efc9e3f) (w 0x3c86252861713a5 0x8f411f82bd024d 0xff476183fa9e47 0xb5416c88c29d87))) (q (q (w 0x3c9e19c85369e4b 0x39a274cc2d51d31 0x69a794cb5d0bea 0xa0c2fe822d1cae) (w 0xf3c1b14f2b8136 0x1874797c3c91e5b 0x1fb2798cb5d0e9a 0x3cce24c84a11542)) (q (w 0x32d406a86870eed 0x32d425089a49e6b 0x1dea79bcf3501aa 0x229c06a8cb50d0a) (w 0x3cd679a8f37022e 0x9e2374c3bb0dd1 0x11bc73e4f378176 0x1eb41fe83fb060e))))) (q (q (q (w 0xf6c78d8cd50f62 0x3cd406a8cb51cfb 0x3c8a78dc2791e6e 0x3447624f398bde) (w 0xf6c78d8edd019a 0x305425284a71e6e 0x317c73e4f1b84f2 0x9e41ed8f1b0fe2)) (q (w 0x3cdc79a8cb501aa 0x1ec42b0897c9cfb 0x3cd420c83f5192a 0x317c73e84d1196a) (w 0x173273ece7d0942 0x325465a4f1b85f6 0xf6c7614f3b9e6a 0x3cdc25284a70c52))) (q (q (w 0xb2c3264ec381aa 0x27b41b181a50c3a 0x276c298830f066a 0x14442c0857f030e) (w 0xfec183846f16fa 0x15641ed841907fa 0x1ebc671c50519c6 0xf6c76187f11e76)) (w 0x32d406a8279046a 0x16e479b86531e6a 0x39f673e89671cfa 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(15,62871669684270893737582734),(20,98967322140813),(57,1121523314164293729),(60,539804728798110070748749037703),(74,66527433515093),(75,1315084628981489668),(77,12819292332),(84,100067639189659),(106,1135000021809946709),(107,75264155684703895750516887),(126,8523224525002711048342),(127,9371909852130196578344),(142,67707520536675951590867080),(171,418881500093194260),(186,2287666511357753573417),(187,2029367050631890780169),(189,468425493705179204),(194,122602056810528),(197,9187550532977523703934),(203,574468863360720706075104714918),(207,220455974060076),(224,37480869840641306955325488),(235,30239925592079),(237,30240126828564),(274,563000534983155748),(302,314474553411778489919564587063),(316,761165517469425716),(334,30829748429675369062522886),(338,16106528809),(343,16846266557),(344,124258908332187),(358,16912982196),(360,62125628530726),(371,140200551833772),(377,76774980719648480066453646),(382,88255421988844984502124548),(391,75264155684703894810968198),(409,8191322758109539254407),(414,628946084066479763372562038950),(429,224306412503116),(448,66800826099900788803485832),(457,38387453479846891496267846),(459,9408852879875328360488),(460,828762948696719423),(461,69826572378191),(481,53332622442513),(488,123709689569425),(498,14351972260597132320786),(512,38387896282777701094899756),(556,1179681),(566,436895898602676292),(586,138553499295951),(598,12913288357382778961998),(615,1126024165952250003),(641,26106183779),(652,1139547610023387305),(653,18740564052033868079972358),(661,47834460618805),(702,633898146676441616215547707565),(711,279808000370424894123485380652),(731,5152328797761643523430703074508974),(739,34156139369251540314693640),(747,508963939007643716),(748,1121528813467394217),(816,140203706269883),(817,563017031214342189),(843,213856219611140),(844,32988100558865),(845,216055242866692),(846,218254266122244),(847,192970331111500),(848,213858904293420),(849,222652312633348),(850,3318039),(851,224851335888900),(852,7748447747163028619411),(853,3252501),(854,3099287203109908037636),(855,3350805),(857,3252503),(858,3173083187703512612868),(859,3320765255823988736044),(860,3350807),(861,62126098341920),(862,3219739),(864,47834460512276),(866,3219749),(867,3252517),(869,3350821),(870,3186983),(872,3252519),(874,3350823),(875,216057927548972),(876,213861052039244),(877,217707194990636),(878,216060075294796),(879,222105241501740),(880,224854020571180),(884,37480869804610860333277262),(885,4575067281746565644332),(886,3350845),(887,69827176546359),(888,4648863265240792809516),(889,3350847),(890,8523251547150365327510),(892,3252549),(893,3318085),(895,3318087),(897,222657145061452),(898,14647120165776485146642),(899,217709342736460),(900,14757823148216879308818),(901,26643054691),(902,27381252195),(903,33853465129440271045066768),(905,3318097),(906,27112816739),(907,3187055),(908,3219805),(910,3285359),(913,3318109),(914,1747420847360221188),(918,3318111),(919,62126970707985),(921,9408979025202364457129),(922,54429382639636),(923,16911933493),(924,18135842856281024290144260),(927,3285357),(928,4575283472122610548780),(930,18135842856281025699545094),(933,8560329705973257527465),(934,77380587593326034649776297),(937,140202833862860),(938,9445872513899875238061),(939,9408668240540568223894),(949,117112149426308),(978,6641395388264651079732),(1016,56631157776466),(1017,46732801212438),(1018,855785096552554646),(1019,69827377741886),(1020,51682885672982),(1021,563009333223923780),(1022,69825297276990),(1023,46733271146546),(1024,46733271162933),(1025,9408812373322977894598),(1026,56631157776406),(1027,2576009637333004807194080471728132),(1028,1071984270166614182),(1029,47832447057940),(1030,572024230469492798),(1031,7859263343236157448361),(1032,1153061708313116883),(1033,1153060609606951132),(1034,1153060609002799323),(1035,67624126308374),(1036,51682885394454),(1037,633901773859697305627943149716),(1038,34088551882774),(1039,1153061709319864540),(1040,50583374045204),(1041,119859049816219),(1042,1035932930072174726),(1043,1148557009912430812),(1044,1067469668241768532),(1045,4649007398023202455628),(1046,1148557009912299708),(1047,140200551858348),(1048,1148557009912398040),(1049,990910679572709509),(1050,4464621033075656753200),(1051,1148519072331514006),(1052,1148519072331612310),(1053,572017632124526614),(1054,572017632124526662),(1055,1153061709319864508),(1056,14610384303066133938244),(1057,69827176415287),(1058,1148557008301686972),(1059,2875675),(1060,99516876472454),(1061,5132068656567198261872026636910624),(1062,1153060609002799292),(1063,1148550412171165868),(1064,117110136283270),(1065,1153060609605738557),(1066,105015844151461),(1067,9445872508950931939516),(1068,6510051376),(1069,7010591510958125162646),(1070,1148557009912398008),(1071,1153058409375244457),(1072,47834460618772),(1073,69825498669118),(1074,391851654179504150),(1075,950360688727212182),(1076,9335052421375286984858),(1077,77380587521269540660576461),(1078,572008833883758630),(1079,382843355748802580),(1080,1121499673590669445),(1081,77380587593332631719485609),(1082,572010484828921878),(1083,972894631594008597),(1084,117111210000518),(1085,1017935026519163058),(1086,572019281593032745),(1087,8560307153885360767068),(1088,572010485164728352),(1089,1157563659545469103),(1090,69827377725500),(1091,127558517137613),(1092,8855482114753982767310),(1093,8892402627796627202224),(1094,69822679744544),(1095,113260906021007),(1096,8117549295912521187534),(1097,7583793169),(1098,69822679760934),(1099,69827377725493),(1100,32989040255012),(1101,7047484998006234005652),(1102,1044959372659425413),(1103,1017933926403367090),(1104,563000534983155732),(1105,45633759518740),(1106,572010484829143110),(1107,62128917299232),(1108,572019281593294880),(1109,83023128215684),(1110,9298019301845659697300),(1111,12080291861),(1112,201766424133708),(1113,33854018585810625662386222),(1114,314470623997072400450039939135),(1115,69825498636343),(1116,69825297047590),(1117,1139532216055480524),(1118,34088551882790),(1119,1153061709319880926),(1120,3320765255821304053764),(1121,2140029502323630850052),(1122,8707908162155446968402),(1123,140203706245310),(1124,3320792278522472734724),(1125,9298240004618700030148),(1126,623994324093810174514053849224),(1127,5213205735924394144741580864921769),(1128,139100905971886),(1129,108312969494662),(1130,130300517498940),(1131,67623992074260),(1132,1148555359906676919),(1133,563003286044188704),(1134,5172564151739347282571593406758982),(1135,105007051849766),(1136,76171182117836391251017861),(1137,100615448477828),(1138,828762948898160788),(1139,46732935602212),(1140,130300517498933),(1141,99517816225964),(1142,1139538264241840292),(1143,47833453879334),(1144,30238717313031),(1145,139103053717710),(1146,9999482902),(1147,81919790981188),(1148,68725651447861),(1149,828762948898046100),(1150,1126024165750956215),(1151,100617327853740),(1152,69827377856604),(1153,69822679785510),(1154,1139534965237235890),(1155,563017029805252677),(1156,69822679752751),(1157,139104127500494),(1158,91817744195634),(1159,91817744195637),(1160,32989040254996),(1161,62126433837088),(1162,11878760480),(1163,69825498677335),(1164,47834259308599),(1165,828761849185075333),(1166,1153058409375260853),(1167,62128917282848),(1168,9445818464106941382829),(1169,90713736257556),(1170,1153058409375523029),(1171,6510067772),(1172,68725986803765),(1173,140204578291884),(1174,68723637919776),(1175,47832917008422),(1176,9445746397715198877729),(1177,91813382119446),(1178,122601385541654),(1179,68723033899040),(1180,563012082338275369),(1181,1044959372122824868),(1182,91816804614185),(1183,833265998501306502),(1184,68725986730032),(1185,47834460635158),(1186,62128917102633),(1187,508963935249285128),(1188,62125158744072),(1189,7583637542),(1190,57430765657755210121388052),(1191,51682885550135),(1192,16912982191),(1193,30240126844950),(1194,57177826205734),(1195,572010484829044791),(1196,1121523864994226360),(1197,1013431976379195542),(1198,68727664943149),(1199,1080987062314016806),(1200,130304812990644),(1201,38388007008284184792236081),(1202,7584096350),(1203,69826572460119),(1204,10133700616),(1205,114905475416096),(1206,9408979020803512639657),(1207,75868175800576053846638739),(1208,68725181440053),(1209,116562259910788),(1210,1153061709319880894),(1211,6509723656),(1212,1144052860663316653),(1213,8560307153885360521301),(1214,9445854489604888641748),(1215,1017933926738911410),(1216,846777897297813668),(1217,8707908162161353261224),(1218,201764276387884),(1219,10133700628),(1220,21103766337813157110295239067227537412),(1221,972895731307806868),(1222,4132561614353581309996),(1223,7010591510958058078358),(1224,77380661380311127192035504),(1225,571996610207115187458072174742),(1226,8523404687681584226503),(1227,1040433780048076967),(1228,57179973926953),(1229,1044959372592316565),(1230,4685981958661636636759),(1231,495453140528291910),(1232,1121496924677243028),(1233,68723168157716),(1234,141304224751742),(1235,68725986992181),(1236,563003285440167968),(1237,563012082338537504),(1238,4058752127206357917734),(1239,57179302821929),(1240,10804690952),(1241,68725651431484),(1242,563000536661000252),(1243,1157562001888608368),(1244,4058752127208035762198),(1245,1044959372122628260),(1246,1153058408905760952),(1247,1121499673590669476),(1248,382843355278901268),(1249,29139205685253),(1250,1787976885586771972),(1251,1139548159443697837),(1252,222105442885678),(1253,828761849185280148),(1254,11275468809),(1255,1121500773102297238),(1256,1139538264241578148),(1257,572024230469492830),(1258,1153058408905744568),(1259,1121528813870391480),(1260,127558852591782),(1261,136904701427878),(1262,77077544414117043620905126),(1263,8302007728900404797638),(1264,1013430327178879174),(1265,972895730301067411),(1266,118209782145156),(1267,140754200355000),(1268,1153061709118447806),(1269,896317493198864519),(1270,1144046262788087982),(1271,38387490413869084560539692),(1272,3837386685926659637270),(1273,1071984270166646959),(1274,4058752127206894788649),(1275,121508518387858),(1276,4685981958661636407358),(1277,69827377872990),(1278,972894630654935133),(1279,136904701575352),(1280,1787980734951243780),(1281,1044962122310148135),(1282,1040432681274720431),(1283,124255820685381),(1284,1153060609606951100),(1285,1044962122310688903),(1286,572025879736934494),(1287,1022420481855627428),(1288,108308875313160),(1289,1022418282630906004),(1290,130303671771268),(1291,75264192600716641195188359),(1292,132506654916774),(1293,468418346275381265),(1294,8523224525002509566087),(1295,56630687973398),(1296,495453140528324646),(1297,8191210148874247389329),(1298,1076461478293684399),(1299,77380661434325732129390767),(1300,828762948898250902),(1301,455617248347862556790955499559),(1302,4685981960860727042096),(1303,1148555358832672879),(1304,131951059410985),(1305,1017928977191755954),(1306,1139540462862303355),(1307,1080961229026295973),(1308,77380661434328480975610037),(1309,140754200436920),(1310,14228299911),(1311,1121500773102297223),(1312,9335065929974743187604),(1313,130857454854342),(1314,9445872513899606802629),(1315,69827377872958),(1316,9445881516150320775340),(1317,77380587593326035186917524),(1318,9445881516150925017260),(1319,138004548583588),(1320,9445872506202152796324),(1321,1153061707238981804),(1322,7859137233649826865285),(1323,77380144799411771899838671),(1324,9187518950048657055799),(1325,9261305965378909757502),(1326,56826191981866681509355541),(1327,7584096348),(1328,6493974569610130817105),(1329,12683968544),(1330,846777897163571333),(1331,3136320334185749331972),(1332,508963939007627272),(1333,1153061709319749822),(1334,218256749289476),(1335,4058752127208773836841),(1336,1837530776884428881),(1337,1139531664621723821),(1338,1130522268155822230),(1339,31434395847458016482033672),(1340,1153061709117513823),(1341,4685972947612547407904),(1342,47832917008403),(1343,4161200147),(1344,572010485097603104),(1345,1148557009375387838),(1346,1148540514956067020),(1347,391851654649405462),(1348,1153060607593251003),(1349,108313439215748),(1350,3837386691973973729321),(1351,1148557009912176828),(1352,508960089911697440),(1353,83418980840613072718594052),(1354,2751725590),(1355,8389361723),(1356,14429642884),(1357,69827176046639),(1358,9150431836806961201300),(1359,1148557009375576286),(1360,1153061709319749815),(1361,1148557009375445182),(1362,1139542110049312935),(1363,3837386676580274069545),(1364,30239858483222),(1365,68725651152941),(1366,468430992672219143),(1367,46731995906053),(1368,468430992672809039),(1369,1153061709319692471),(1370,1135029716073300092),(1371,77380661380308928101482672),(1372,307037240588845604124800106500),(1373,69825297080375),(1374,8523595835),(1375,990910129817288852),(1376,572024229395554336),(1377,69827377455136),(1378,3099287204209620992004),(1379,2751725588),(1380,30239321489415),(1381,468396903785209861),(1382,631425591586668718407550746814),(1383,8523251546600273789063),(1384,75866884406893704238850142),(1385,968378385771675814),(1386,972895727079120967),(1387,572024229395554366),(1388,69826370846779),(1389,76170591758970140204089492),(1390,9445881522748665897167),(1391,1148557009375445173),(1392,9445872506202152607909),(1393,855784546460942375),(1394,68725181653069),(1395,15053047628335000698926),(1396,1139543210030604452),(1397,68725651497020),(1398,222105241526313),(1399,69822209974304),(1400,8892375605650314944687),(1401,1148548762098712766),(1402,999917329072046230),(1403,52232909922372),(1404,3837386668332527419400),(1405,139105066926284),(1406,7674638251220450508936),(1407,1153060609002537147),(1408,77380587633869974691815598),(1409,77380661366798129219485894),(1410,1153061708514443436),(1411,1824027674583752780),(1412,1783495277937418316),(1413,1121517267924459668),(1414,1148536114828992690),(1415,1148557009912430780),(1416,9408965499558397796542),(1417,1080987069898653895),(1418,563003284902903825),(1419,999917328869679127),(1420,70126220933327874010955926),(1421,68722698330144),(1422,70126220951332925597876358),(1423,122602056712224),(1424,1080995317645164735),(1425,1144052860663341242),(1426,8523395679932774531204),(1427,1148536114828992693),(1428,9445881522748665798861),(1429,140204713058479),(1430,1148554810352271576),(1431,66801010733996155004666020),(1432,1126024166489415858),(1433,1144046262788169902),(1434,468427692862636064),(1435,2147663879),(1436,436899747228958775),(1437,132503634845865),(1438,98531291680774055686422596),(1439,8560081976655523119113),(1440,56628540227631),(1441,255033179546539802133392408580),(1442,468430992672694351),(1443,7674638256168252850309),(1444,77075810226508335091646633),(1445,1148538315999994054),(1446,9408961004756541432034),(1447,68727664902197),(1448,131407076188294),(1449,76473782548133020070199364),(1450,828762947890700311),(1451,1139547610023649464),(1452,1148554809278390456),(1453,9335178533710866424028),(1454,1139548160853287132),(1455,180241),(1456,127556503502957),(1457,131404995559591),(1458,69521204589670402033369222),(1459,1035946675980648595),(1460,62129319985231),(1461,572019281996005438),(1462,126455112474729),(1463,1085495068713197741),(1464,626464158657640977000998150292),(1465,1148554810352263352),(1466,9187550532977523703905),(1467,129757943226532),(1468,140204444623032),(1469,56631157776469),(1470,136905037242564),(1471,100615448576132),(1472,12282159236),(1473,959367887847833733),(1474,972895731307823254),(1475,1121523314097315975),(1476,139104932995256),(1477,69520245219352135872135336),(1478,136905171460193),(1479,4685909895568966721557),(1480,224855966539780),(1481,3468393257657849970692),(1482,2109593454284117957961669916401672),(1483,9445872506202488479932),(1484,1153058409308151989),(1485,7969961830873688367239),(1486,563003285842878496),(1487,563012082338471968),(1488,68725651120160),(1489,52232909922324),(1490,46734747664437),(1491,137454457340082),(1492,990910679573217413),(1493,68727060832341),(1494,6509740052),(1495,136904700715105),(1496,1153061708514443439),(1497,345766766337638051012813086252177701470358),(1498,9408924968811890999441),(1499,76473450434700800018350225),(1500,9445881521099398504670),(1501,9445881514501254799550),(1502,9445881516150522241214),(1503,544974042382540808),(1504,1067452079008948356),(1505,1153061708313141438),(1506,1153061708514320574),(1507,2140029502325107499012),(1508,2147647505),(1509,972895731106570390),(1510,1121518367436087446),(1511,436896998315450421),(1512,1148557009912316094),(1513,69823015346208),(1514,972894631594926228),(1515,1076417492459208774),(1516,69827377741879),(1517,1153058409979633880),(1518,140754200355032),(1519,572024230469492791),(1520,1148554809748234456),(1521,9445881507353825247377),(1522,999917878962176135),(1523,1121518367436087431),(1524,628946084066479763374172848263),(1525,1040453574143393927),(1526,1121528813937500375),(1527,1139543212446990500),(1528,572025879736934455),(1529,8707908162161957347509),(1530,12080816263),(1531,77380661420845722727334094),(1532,47832917008437),(1533,47832447057928),(1534,572025878663061559),(1535,986407079945396372),(1536,1130525566757953671),(1537,572025879736934462),(1538,9445881507354093682848),(1539,77380144857966262831538351),(1540,138554573168781),(1541,37783101318059662709833774),(1542,1139534415481462938),(1543,69823015346224),(1544,69822679760918),(1545,69822679785494),(1546,69824827285557),(1547,62129789796369),(1548,1135039063399170237),(1549,999919528296767623),(1550,1121523315305283753),(1551,508967238012370985),(1552,68723033915428),(1553,101717040758837),(1554,121502545084448),(1555,77682819084261787967070377),(1556,12684083232),(1557,77380144848956864486310063),(1558,77380661380308926557970608),(1559,69521425955105635693084806),(1560,9335178522162974089397),(1561,120411020517526),(1562,999919528296767638),(1563,70126220762173494038659208),(1564,1148518522240155798),(1565,9445746396612466040913),(1566,1139543211977179324),(1567,57430728687705873198104658),(1568,140204713058524),(1569,1139547611097530552),(1570,9335065929974743187652),(1571,8523224525002509721750),(1572,1139548160517439581),(1573,30829748465705265861550086),(1574,846777347407683732),(1575,100617462030484),(1576,8560307183028324827285),(1577,423386197419933718),(1578,1144046262788145329),(1579,1837528577726980174),(1580,9408924972660920205478),(1581,38386715538020300621275180),(1582,1153058409375604949),(1583,51682885673015),(1584,71335183664430754255143077),(1585,9335174030110164943016),(1586,727940178971584252433408524294),(1587,127006882062505),(1588,4612235519711314026566),(1589,508963389252026455),(1590,1842018980395655174),(1591,563003285440069692),(1592,959366236768223379),(1593,13429720619805472890917),(1594,119859586490514),(1595,131956831363177),(1596,9445881522748464226476),(1597,51682885484599),(1598,9445872513898734149806),(1599,1080933737946734654),(1600,9445872508950931865769),(1601,1017926228882333860),(1602,563000534513369133),(1603,131957436235919),(1604,77380661380311127124451497),(1605,1143967637505220630),(1606,6509895702),(1607,5152348603290450525030832210755734),(1608,121504558719036),(1609,954875284410507429),(1610,140754199961769),(1611,1139538264241643693),(1612,1148557009375518910),(1613,9335097460669155811461),(1614,490949539357368390),(1615,1153061705090981983),(1616,136903694680233),(1617,1148554810352271544),(1618,1130525566690705558),(1619,77077802650529023699435670),(1620,1148554809748234424),(1621,572025879535558743),(1622,572010484829167671),(1623,16980598910),(1624,999917328870719511),(1625,131406002446470),(1626,136346421878869),(1627,574474002033391384641664237702),(1628,51682885427238),(1629,1148554810352263394),(1630,1121523865061089449),(1631,508963389251969065),(1632,9187541525227841986773),(1633,12839492372788973043793),(1634,4685909891720273322016),(1635,116561924366501),(1636,77380587593332632860598448),(1637,1139534415213011092),(1638,1153060609002791125),(1639,1837521980522930254),(1640,468430988847120391),(1641,1148557009174143198),(1642,1153058409375260841),(1643,1153060606586691772),(1644,2751643668),(1645,47832447131668),(1646,121510263562405),(1647,8707908162164105052357),(1648,6912925715),(1649,348491351847973354072969413900500682317844),(1650,33539064520742),(1651,3837386668333064380454),(1652,495453140528414807),(1653,47832446959624),(1654,1144046262788169905),(1655,1148557008368713906),(1656,9445872508950931742893),(1657,54432000286740),(1658,4649011904371877331020),(1659,999919528229519510),(1660,47832447107091),(1661,563017029335531597),(1662,13503584176538181550119),(1663,17114587340),(1664,9482775003198496850098),(1665,1148555359436914863),(1666,1148557009912447198),(1667,309519165997522238921022537734),(1668,9408852905719624155286),(1669,53332421533776),(1670,508963937866604583),(1671,1139534415213011140),(1672,1080962874132307989),(1673,1040455223477985427),(1674,69826371084375),(1675,572017629976780822),(1676,38386900045993434027507756),(1677,46733271195701),(1678,140204712927415),(1679,1153060609606779053),(1680,53332622811168),(1681,1139547611097530584),(1682,136903694672041),(1683,9482747966750479745108),(1684,1139547611097129129),(1685,30829305680793252013326340),(1686,191870819483724),(1687,37480131907821365780660300),(1688,1139538264241578153),(1689,468430992672366599),(1690,71939646596753318401589398),(1691,130857387352233),(1692,1623493642813708484612),(1693,17531416839961858464342022),(1694,75264413921088933163139126),(1695,508967238012510256),(1696,1819487238497837088),(1697,1153060608667254963),(1698,14227513365),(1699,14161494171),(1700,3542193746401240399948),(1701,67103352950438941372235908),(1702,18135842874295424141901830),(1703,69824827506767),(1704,12685050031),(1705,103366375415977),(1706,8560329705974398238855),(1707,8560329705974398263431),(1708,1783478785128718412),(1709,13503521126143398363185),(1710,4685981958661636546582),(1711,9408965508355497320620),(1712,3320796782121629925382),(1713,8117526774614708363397),(1714,8707908162163501007045),(1715,1071983720075411495),(1716,117661570228361),(1717,140203907670182),(1718,1071984270166999175),(1719,459421593857802316),(1720,463904850171043881),(1721,3837386668332997222408),(1722,8707908154466382413956),(1723,46732801130504),(1724,75264118773202451481403598),(1725,53332152868884),(1726,463901001746030614),(1727,1071984270166507591),(1728,108308875313193),(1729,1787996129121157170),(1730,423386199232012307),(1731,47833453936695),(1732,9187491977934352736390),(1733,9335065929974877429893),(1734,4685941425714160394281),(1735,68723637919792),(1736,6510067760),(1737,68723033800724),(1738,4685941425713019543593),(1739,3837161484502867968005),(1740,468430991934283783),(1741,161082346160172),(1742,68726725238869),(1743,1153061709118447799),(1744,57177826205732),(1745,126457663250599),(1746,70124929224335269256724533),(1747,62128917037097),(1748,69827377856572),(1749,4685981958661636546615),(1750,495453140528382039),(1751,46733808074805),(1752,743151116342337544),(1753,126457663250575),(1754,62126568210473),(1755,105009199374389),(1756,218256749289481),(1757,2140070035821533782020),(1758,810742502202318997),(1759,30238717411347),(1760,68723436593188),(1761,34088820334630),(1762,572024229798330447),(1763,572024229798355023),(1764,3099395315889243996164),(1765,8302025743299115614368),(1766,68725584339012),(1767,4132561606655657492524),(1768,25993897608793307228454916),(1769,2140043011473245519876),(1770,468427692728123400),(1771,277313379838514095941117673481),(1772,8523726907),(1773,57179973910569),(1774,3837206520499544596488),(1775,468400752277356551),(1776,143617668984422448746939432964),(1777,68726725271643),(1778,1153061707440439475),(1779,15053106176229332729888),(1780,14610393325660497461292),(1781,855784546662424726),(1782,117661570228375),(1783,68727060545581),(1784,4169459613797343174701),(1785,508967238012370989),(1786,90715413995573),(1787,436895898468458528),(1788,47832446869511),(1789,468422194566078471),(1790,12818284576),(1791,4612235519711716900941),(1792,57180980633668),(1793,1013431976379195575),(1794,222109872152620),(1795,563017029469773901),(1796,572019281995743291),(1797,4686035998007800537120),(1798,752161617890566214),(1799,554003234286264358),(1800,2287666511357753499685),(1801,468430992672546863),(1802,116561924366473),(1803,563017030140862524),(1804,4169432579004164341805),(1805,8892402629995650220201),(1806,14647097629632178044934),(1807,47831507435527),(1808,1153060609002799230),(1809,508963938873499696),(1810,468412297619251205),(1811,1148557008301703358),(1812,572025878663061589),(1813,15089900570890291265540),(1814,801732003204415542),(1815,441403896880578610),(1816,572025878461669447),(1817,572025877991931983),(1818,9445872513898734067886),(1819,1567320846489067599),(1820,1148550411634614455),(1821,1148557009375518903),(1822,68725584339004),(1823,727940178934492589958258294790),(1824,9372026980360896495785),(1825,636378258401204875296668721302),(1826,1153061707239112815),(1827,55617340021349719261298740),(1828,1153061709319823535),(1829,76473265944723366846775390),(1830,6510313552),(1831,19663732835),(1832,722988416932649641539545645060),(1833,76169005104756330836492342),(1834,8389492795),(1835,8892375605650314879142),(1836,8560329705973257527431),(1837,468400752277233669),(1838,29140078370836),(1839,4021858607171692167176),(1840,9335137992517053178016),(1841,7305658333200229924999),(1842,5192923329040641060474117315535017),(1843,140203907670214),(1844,1139543212043870372),(1845,9187518997881305768087),(1846,1783487578738401321),(1847,1639378441399410732),(1848,1783494178157273166),(1849,382836208453361669),(1850,68726725247027),(1851,140202833051702),(1852,1035923583082487951),(1853,77380587593326033843429396),(1854,6235571511246948311094),(1855,1157565307067269232),(1856,2662693),(1857,138004548878532),(1858,9408979015306290380975),(1859,132506990731460),(1860,224855832305670),(1861,9335119953376042066052),(1862,508966138500743209),(1863,633902377325937933076073472041),(1864,906210194089666828644727259214),(1865,1315111018065862660),(1866,1639371844329504829),(1867,4649011904371877314631),(1868,222105577119788),(1869,69827377356839),(1870,10847144917140509089798),(1871,132506319167657),(1872,132504305901737),(1873,27203708975711765798494254),(1874,121501874036756),(1875,1153061709319471277),(1876,88859811269309687924940806),(1877,1144014367420506197),(1878,727940178971584252433408524311),(1879,68726725247029),(1880,572024230469156911),(1881,127006747730084),(1882,68723637968928),(1883,67623992074276),(1884,139104127238318),(1885,127006747828393),(1886,75564874335436931207626906),(1887,224859053506566),(1888,468422195505823751),(1890,27203967257159738794852358),(1891,121510263562372),(1892,490925348289396781),(1893,1819524076835577909),(1894,906210496653181138926179958844),(1895,76473450434700800018735264),(1896,69827176136751),(1897,8560307180278472016004),(1898,572019282331631663),(1899,29319956398883712532529156),(1900,21103969166862463760612204384528441350),(1901,616564265785070718620582330505),(1902,56630687997974),(1903,56630687998007),(1904,55012766192342647716880436),(1905,572024227046481959),(1906,508966138500735024),(1907,76171182117836391183908996),(1908,5192923329040788692973502147764393),(1909,140754199945385),(1910,9408979015306290381007),(1911,1139543212379414692),(1912,1008928926910283980),(1913,76473819441645366543745193),(1914,139103322218702),(1915,563009331076177940),(1916,68726724927508),(1917,1476558855),(1918,1044962118283944007),(1919,9297978738109106020405),(1920,7342632904285098229892),(1921,9408915964910768808070),(1922,631424986754742959875395158166),(1923,554003234286264407),(1924,3136216737647807332357),(1925,75566387103578757971460242),(1926,37782363340203724858834988),(1927,8892344070006422151300),(1928,824256600089084054),(1929,76775645023116464361906326),(1930,103909553528885),(1931,100061262872629),(1932,10804707348),(1933,4169450606598088532001),(1934,100063947431989),(1935,255033179546521786635035754500),(1936,572019281995980887),(1937,10773137257317103992836),(1938,2324537475457372700676),(1939,71939609680763667063554182),(1940,9335137992517052866724),(1941,72846340961463739788607638),(1942,1085491219885859022),(1943,132506252427473),(1944,77380587593328784234152105),(1945,633901773822614611312606175319),(1946,1157518019946799189),(1948,10773344424549230477316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610896,get4 s2610896 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610896 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b0e068832d1371 0x39f673e8c1504f1 0x16b47428ef518f9 0x34f43d7861b14d6) (w 0x3cde31487b70f5a 0x32d479a8c950ee1 0x1eb425f8f36996b 0x8f264acc950f6e)) (q (w 0x36dc535485390a6 0x32d462f84990f02 0x3cd406a82791cfa 0x12646db867281ab) (w 0x193265ac61b0ff2 0x2418d4e7d9e2a 0x201e09188069e6b 0x1f4a79bc8531041))) (q (q (w 0xee41a94f3b93ce 0x3cfe4f387789e7b 0x3d061d1839d09f5 0x16c41d483ad05e5) (w 0x3d0e2f7851e85e7 0x186c33883a914d5 0x3d1e6598b1c9e8b 0x2f1a305c4470c15)) (q (w 0x121c1b14bc78362 0x3cde10d8f369e93 0x32d27a5c1ed0501 0x15fc3244cb581a6) (w 0x3d3e0338d769e9b 0xbc44688ea714a5 0x15ec1734ea794d6 0x168c2ed4f519932)))) (q (q (q (w 0x143474585109ea7 0x3d5602485329d17 0x3d5e3b685490ef5 0x1e0a7acc5af0a61) (w 0x3bba7adc7a10a92 0x17d44624eef8266 0x15cc4268a0908de 0x3d760f389f2918b)) (q (w 0x208a19ec33d0a65 0x12ce08781070966 0x2002411c57f107d 0x4427afc8e7012e) (w 0x15ec6444f618192 0x69c4cb8f589913 0x19442bd81a69eb3 0x19342fa861f15e2))) (q (q (w 0x3d960f085dc9ec7 0x176a7b3c28d0c11 0x7b47b24f698b56 0x3dae0db85e49ecb) (w 0x2df27b6cea518c5 0x337e2ad850519be 0x4fa7b6c8af1ed9 0x3dac2874f6f8012)) (q (w 0x6dc2874f6b9306 0x50477e41b79306 0x20be174882e9ee3 0x17d430f8af1034d) (w 0x13947a98ef49ee7 0x335c6634f538c8e 0x28242fa850d0a1e 0x3dd62ad85730d0a))))) (q (q (q (q (w 0x2dda7b6cf6d0ef9 0x16cc4ba4b778a9e 0x3de624c8aa09eef 0x23c04381e5042d) (w 0x3dee04d86f483cb 0x186030811501f1 0x35c27bec6a31391 0x14fc5164f7f85b6)) (q (w 0x3e0e1b587409f03 0x2b1a7c2c05301ed 0x247a34f87822e 0x3e2e2c48c1e9f13) (w 0x3e361e0854b171a 0x1dec7c68b7b0ef1 0x3e3e1698d7096f7 0x12643c08f8b1a09))) (q (q (w 0x2dec3bd83c10a96 0x3e2e10e86b696f7 0xa325bdcb7b0ed9 0xfd44be4f919a3a) (w 0x18247c885510832 0x31f24bec7810aa2 0x7bc1ae83610926 0x12646828bd117ee)) (q (w 0xfd43e98323083e 0x1eba7c8c61b07b6 0x3dda7c9cc5f1a3a 0x1fc47c94f459e8a) (w 0xb2a7bbcf9107b6 0x211468f82cb8542 0x12645e88ea50c36 0x1e044578f911eee)))) (q (q (q (w 0x3c424becb7b12fa 0xc6c7454b7b82ce 0x3dde1838dfa9d4b 0xff41838db10a21) (w 0x14142a883db00ce 0x27426d8c2030a96 0x1dea570c58115c2 0x3346b04db19b62)) (q (w 0x3b747c8c34f01a2 0x144a7c9c32300ce 0x12947c94f95837e 0x152c3bc87f1094e) (w 0x25f46d883db0ef6 0xbfa4bec76d115e 0x152c69f4db19c0a 0x36c27cbc2031f27))) (q (q (w 0x1c0c4e48e5d0e06 0x11c47cb85930b22 0x1ddc101882108ee 0x1dec05d8687134a) (w 0x7e44e4497d92fa 0x1dbc4be876c934b 0x16bc4f9497d9eda 0x163e2c6858e9b63)) (q (w 0x1df27b6c1210475 0x11a41f94f9992fa 0x23f415980ab8156 0x15c0c04469845a) (w 0x3e7609086de9f37 0x20403f81f11e4d 0x2a2e0158a8a80ff 0x295267bc4c119ed)))))) (q (q (q (q (q (w 0x10fc6c54a55844e 0x3f614280fc9b17 0x332256ec67d15b9 0x46c5da4cc98d12) (w 0x2b7e2658ade976b 0x35ca516c53b1459 0x11046bc4d738a86 0x390e1448e429af3)) (q (w 0x1fa179c5ad05e5 0x184412e407f83d6 0x339e0a68ce684bb 0x3aa2568c5f915a1) (w 0x1a247744ea9800a 0x3c9e34389d49dd3 0x1e027cfc9eb170d 0x25f4143855110ba))) (q (q (w 0x29ac7428c7c9f43 0x8a459883629d0b 0x23440d38a8f0c9a 0x1eda598c6790c36) (w 0x16bc5984fa399b6 0x141464b8b4d0b5a 0x3d22598cfa30aa2 0x111c4688845151e)) (q (w 0x2f745a685ad0b5e 0x1e5433c85510a0a 0x10641fa8fa11662 0x27413e484592fa) (w 0x94c09c80c70136 0x89c143898110e2 0x289c1778b8a9663 0x289e11382870cf2)))) (q (q (q (w 0x32451488d11661 0x1f8c1438b31943e 0x25f41ed83f5144e 0x12647534a27908a) (w 0x2c061748b009e93 0x1fc27d0c4bf1d4d 0xf6c3d78fa39e92 0x3e963c08cdb0cf2)) (q (w 0x19e47d28fa30f19 0xf6c4228a270f02 0xa1c305484592fa 0x289e09c809a8c17) (w 0x2e227d1c3af183d 0x1dda7d2c771050e 0x1a1c5cc4fa79f0e 0x2cc43ee4b999f4e))) (q (q (w 0xa1c79f4b31850e 0x287c2528f909f53 0xe6c7d483230fe2 0x247429c8b991662) (w 0x1a1c03383db07ea 0x336c3b88fa51f4e 0x3a341a381829663 0x14342888565023e)) (q (w 0x2e66101854b060e 0x1f727c1cf830b95 0x1db27c8c54b0a8a 0x21164be88451662) (w 0x1f6a598c53901a9 0x2f3e33c87a7179e 0x35ec3ce8cb50fb5 0x3bd46204bcf979e))))) (q (q (q (q (w 0x14f464a4cb595ba 0x111c2688cb50f62 0x19e406a85390c0e 0x35620c83f50f6e) (w 0x111a64acb311979 0xfd406a8c950a32 0x3cdc3b740d58832 0x2f3c34387810c36)) (q (w 0x2f2206ac84501aa 0x1a1c2234519822a 0x2f3e14487709793 0x183422386870c11) (w 0x2f3e20c83f5179e 0x1a1c3038f531e61 0x338a64ac7a11eea 0x3b7c3cf8c950b72))) (q (q (w 0x3054770879d0d0e 0x157c1fa8bcf04b6 0x35642280d50ca6 0xa2c7758bc90c19) (w 0x21142af80d51793 0x2eca06ac41907ea 0x17e4141484582c2 0x35606a877c9767)) (q (w 0x193a5e7c3a51bd9 0x325623783071d06 0x346265ac1b50b89 0x234265ecc1f0776) (w 0xf3c66b85db0b4a 0x2ddc286813d0636 0x15cc344854f0a0a 0x338e4c2859e8bb7)))) (q (q (q (w 0x1dda6bdc123047d 0xa1c47d80c91916 0x376a645ceab015e 0x2e565cc8b950776) (w 0x3544be8c8b0eed 0x25260a489489733 0x182a5cccb990ef9 0x19e47a4460b8cf2)) (q (w 0x1064305877118be 0x182e5cc8f9907ea 0x1df25ccc6791d4d 0x16b45a6460b8c16) (w 0x1dea62fc5050aa2 0x14e40648f3f1aba 0xa1c48e88fb1712 0x1a1c05787810ee2))) (q (q (w 0x35761e584fa9917 0x152c3fc84a51729 0x176c28285510ef6 0x34c0338a1f0ef2) (w 0x1e043b683db07ea 0x25f430580d51916 0x1fe6101817c8bb7 0x25f42ed86871f41)) (q (w 0x19d22edc77d0c16 0x1a145ed460b83c6 0x35645780d492fb 0x35420c83f51791) (w 0x1df42ed855f0bb6 0x218464a83fa81ab 0x35404a853907b6 0x1e2c2a187d28bb7))))))) (q (q (q (q (q (q (w 0x2f262a18778972b 0x197246bc2f711ad 0x1284452886d1ee2 0x392c1c884009917) (w 0x183c1ed84a1114a 0x15243d84c958c9e 0xb6c6454e4b8f0a 0x6dc4c887809917)) (q (w 0x15cc06a80950a72 0x3dcc5a949918a0a 0x14341838c9711a2 0x3a0e2828af10ae6) (w 0x26463c0867b1321 0x2344753cf651cad 0x3aae2b98505118a 0x1e02770c54d0f15))) (q (q (w 0x26447558eeb8cf6 0x35404a853907b6 0x264606a809516da 0x6a40df8c951dc1) (w 0x11bc5bb85170b72 0x1414286830707f2 0xf6c04a85390ae6 0x1e1264ac0d51322)) (q (w 0x14e47418c8b0a9a 0x3b841ed80d5012a 0x14e42828c951306 0x26442b980d5012a) (w 0x32562fe827c9323 0x35404a899116d9 0x14146308b769323 0x15cc29c8b6d18c3)))) (q (q (q (w 0x3a0c7558b6c9d07 0xf6c4c88689118a 0x3d5c06a80950a72 0xb9a462c0d5012a) (w 0x264633d8c991912 0x131459d857d1eb1 0x16845dc82e90a5e 0xba630d867b1932)) (q (w 0x1d2c064831d1285 0x25429c81611e56 0xa0c169865c9913 0x14cc29a85fd0b12) (w 0x2294210831d0192 0x322c3ce4e838942 0xc1c2954c8b8f2e 0x14e428285730a1a))) (q (q (w 0x322a755c0d5012a 0xba475587a71912 0x23142828d3107b6 0xba606a80950a72) (w 0x1a24798848f0635 0x2ddc286813505d2 0x25429c83f50a0a 0xba62b988c501aa)) (q (w 0xc140f9896b0bc9 0x90408f8ae892d7 0x176c1fe82b5060e 0x2ec2b988c507b6) (w 0x176c2a0879e8bb7 0xba606a809505d2 0x22922edc3db1671 0x45c43080f90682))))) (q (q (q (q (w 0x274514434187b6 0x313c468802f018e 0x1e0259cc2851aa6 0xc1c5a988d11656) (w 0x4cc73485f515d2 0x2cae46282e907b6 0x2cac3b88cad0eed 0xfd40998ae91672)) (q (w 0x69a574c2e9118a 0xd8a544c8d11512 0x123c2fa8a091dd2 0x4cc7948e69090e) (w 0x23141748ae90d12 0x23162fa864c85d3 0x3532574c5470f61 0x1dea595c19d056e))) (q (q (w 0x2d4e04a8b398a8e 0x304a06ac0d505d2 0x2b0445a42e98192 0x8fa45ac7fd0cae) (w 0x38141814c89843e 0x1082645c9a5057a 0x1a1c62e4e6981a2 0x1e443c3878b1d57)) (q (w 0x318c66084469dc3 0x337a660c97d0ae6 0x15cc6318cc118ba 0x1dda660c5510d0a) (w 0x3547c387731d56 0xfa447e4cdf8aa2 0x15cc6308c3c9dd3 0x337c3be4f298a9e)))) (q (q (q (w 0x106407f84dc99bf 0x3ba41b140ff822e 0x1924570857f034e 0x36c462f867911e6) (w 0x1e3c1e080ff0c36 0x1e142a88ee11982 0x106466f87910f0e 0x105a07fc50501aa)) (q (w 0x337e18c889d005a 0x3b863df8e3b0f89 0x3ba618281790481 0x1e52568c4a115a1) (w 0x3cde48b84db1ef2 0x1d5630d8755103d 0x1d543ca8ad11a3d 0x3247bd8f3708de))) (q (q (w 0xa4c563878501e6 0x29c268fc0ff0c06 0xf844524f378d4e 0x347e08b8d1e914b) (w 0x334770849b1e6d 0x245c26d84df00b6 0x35470f80f901e6 0xbbc2d686769dc3)) (q (w 0x245c26d87810932 0x12442448f3786c6 0x3b8623786391dc2 0x364435182b715d9) (w 0x17e45688e470602 0x244c3d04ad185a6 0xad40df8b77047a 0x8642fc85810c9e)))))) (q (q (q (q (q (w 0x6fc5bb4e4784fa 0x2b44349857b0c9e 0x3b847bd8e4705de 0x16c70f8d1f09a2) (w 0x3cc06480cd01f2 0x1db407f86030526 0x331666284dc95a3 0x2b4608b8ad10ee1)) (q (w 0x2bba68fc167034d 0x27243e28e4783ea 0x1eec3518ee91a3a 0x3cfe24687769dc3) (w 0x17e413f85811325 0x231432686510bee 0x3b8479f8ee9056a 0x32414980d500b6))) (q (q (w 0x180c07c80d1019a 0x3b862c08b969327 0x71c1808d430731 0x3dec2468ee1056a) (w 0x3544c987870f16 0xe6630182930192 0x264e344867b0fb5 0x269618089a50605)) (q (w 0x1743514d439c0a 0x6a43ca878f1a86 0x1e2c7bd83970d12 0x18a407c8399158e) (w 0x32406880cd15a2 0xe6607f86030526 0x1dc41cc8ac70f05 0x16047bd439981e6)))) (q (q (q (w 0x34743c04ee1972e 0x7d439c4ee98eee 0x48c13e82d305fe 0xad411e82410432) (w 0x1dcc72e87771dc2 0x9fa770c6030526 0x80c0c0814114e6 0x29ce7bd8f570ef6)) (q (w 0x1ce479fc2dd1d61 0x9043bd85eb0246 0x1e0453982b5047a 0x1ddc246867d0d12) (w 0x29ce30182931cba 0x1dca71fc1231c7d 0x387c5688ee114e6 0x3241cc80ef01aa))) (q (q (w 0x1db466c876f01fe 0xc4c28940ff8ee2 0x3ccc26d43998afe 0x2b462ac8cd494e7) (w 0x390c6474a7394e6 0x1df4770c1610512 0x11bc20c80c914e6 0x2b447994a73822e)) (q (w 0x45c53980f29e67 0xa2432d87ec94e7 0x3245d98c4705a6 0x186c30785f902c2) (w 0x311e3268f33175a 0x1df420c8e6b1dc1 0x29ce07f8a73188e 0x261c623cdfd0505))))) (q (q (q (q (w 0x64a799c23d0432 0x45c7994f4998aa 0x78c0d34f3382c2 0x29cc15a8f3283c7) (w 0x39ac6474a7381fe 0x1f5c2ac828910ba 0x3fc0b0841914e6 0x1e8445487a694e7)) (q (w 0x34a4144811710ba 0x29cc3d1879d0ab2 0x11bc3a648a981fe 0x45c26e84db075e) (w 0x1d3625089650f62 0x16b4539c8f318f9 0x186c3148d3d14d6 0x12447a64a6b8f6e))) (q (q (w 0x186c7248a6b19fe 0x3543d4874d0f6e 0x12844b287b08e9b 0x1d3433c86850f6e) (w 0x3fc45487b30f5a 0x1df43438ad08e9b 0x25960b08cb69153 0x3aaa535cd511c81)) (q (w 0x22a43d987a90ab2 0x1d3607f80d50e9a 0x8f456082dd1d45 0x17c42f483e10ffa) (w 0x12847418abd1a42 0x86442984da8f67 0x186c5508c390932 0x3cc06487b30f8a)))) (q (q (q (w 0x3543cc87bb022e 0x1ddc48b87808f33 0x26447b1885388de 0x3e40f98b3e9153) (w 0x45c3bb4ad1860a 0x90408f8ad1167f 0x204a65bc161191f 0x11bc1d788731ee6)) (q (w 0x45c250891709ba 0x264465b879d0f4e 0x1f6a439c8a9056a 0x3cc08b82f70cb2) (w 0x27b40f78bb30192 0x183c298874b0b12 0x584429864d118a 0x1ddc08b8f369153))) (q (q (w 0x19341bf846f0912 0x1e64454861b107e 0x22a60b08c8f02c2 0x58445482b5191d) (w 0x26460ff8e049153 0xd8c248857f103d 0x1e9c55084cd098a 0x22a43ce87a112ce)) (q (w 0x1e6643981610f32 0x58408b87b30f01 0x207e4918ad08f67 0x1ece33d87b30eed) (w 0x3a0c2f483e11169 0x1e9c08b84a11a42 0x16e433d87b30f3a 0x3d623d9c1610a2e)))))))) (q (q (q (q (q (q (q (w 0x30e42fe822d1a62 0x45c07980c902c2 0x4d444e48738eee 0x36c00788a98a0a) (w 0x21cc34948b581c2 0x1d343cc86030f66 0x12347b1474d81fe 0x12343b947998ee6)) (q (w 0x7bc3cc89ec8f67 0x23145d985310e96 0x1e663d981610c9a 0x1d2c08f83a51e91) (w 0x8642fe8809047e 0x144789887382c2 0x207c15a87990d12 0x35407980f90192))) (q (q (w 0x12c4b2481f82c2 0x10643cc88c50e96 0x31f23ccc0d50f66 0xe946b448c58bea) (w 0x64c46285310e96 0x2dec16982ff03e6 0x33b23a5c1610506 0x64c27d85350baa)) (q (w 0x108c0288499063a 0x17562f880f51032 0x47c2ea80c90e95 0xad411e82410432) (w 0x5843d984190f32 0x282c4b245d581aa 0x106478985fd10e6 0x1d2c45a87728e97)))) (q (q (q (w 0x44c2ea868901aa 0x3fc3b78d1d103e 0x264418245d58e9a 0x154c2ea474b8602) (w 0x12fc74240ff81fe 0x27222eac61b0cfa 0x1d2e6a1874b0336 0x3fc3b8474d8d46)) (q (w 0x1e660708b7a81ff 0x2066173822d0505 0x9ea40fc21d0479 0x162416985370bfa) (w 0x109441d87fd063a 0x3b6467548738842 0x361c192826714fa 0x361a40bc0d3102e))) (q (q (w 0x34c68b85891afe 0x155c45ac0d31266 0x305416d88170f42 0x244240bc1730a2e) (w 0x86c13180f305ee 0x1ecc2ea48c581a6 0x3540698bad0f3a 0x3fc40b88c50f4e)) (q (w 0x6c414b829c902f 0x33ac48881d51bf2 0x86c0ed8bf904ca 0x3dc441d48c581a6) (w 0x2312491c95718a6 0x34c10d81db02ee 0x5dc66d878282ef 0x3fc28b881719d6))))) (q (q (q (q (w 0x34c5d6877681ff 0x9040d5830482ef 0x34c4914817857a 0x11145ee49238942) (w 0x255e2a889229267 0x24ca4c8c2bd1221 0x29ac3b849338d0e 0x2594025884494d7)) (q (w 0x21162a9850518ce 0x1932568c5470b85 0xe941b14a6b94d6 0x265c18985330a62) (w 0x17dc30f861d082a 0x2b8453585530a0a 0x123432985050aa6 0x123407f80af1e62))) (q (q (w 0x162441e4a6b8eee 0x20f66338d37063a 0x195438183bb0b95 0x8e409082ff1c0a) (w 0x3d5c10180670306 0x12943b6877d0ef6 0x46c5db4c8f894e 0x3fc7948c8e976f)) (q (w 0x3ac1824c8f891a 0x60c0a0823910e6 0x21ce101806712aa 0x1db43be877b1eae) (w 0xc4c1b14cb78ee2 0x32dc2468f2899db 0x323e07f8293191e 0x2dc07880530e99)))) (q (q (q (w 0x323c3bb40538162 0x29ae06a877314d6 0x128408b88a70ef5 0x214c2258a4a991f) (w 0x323c26886530832 0x1dcc53580ff015e 0x3ac3a6485381aa 0x1d3605880b701a2)) (q (w 0x194c20c81131089 0x3dc02a86a2908b 0x20f424c88450e96 0x2c405b877b0e9a) (w 0x32f241ec0ff0ee2 0xbfc16e82d70caa 0x14c0c182390242 0x21163b6877b0406))) (q (q (w 0x3d5c3b688730ef5 0xa4c07f8f57108a 0x34641b785c4908b 0x1a8c5008dfb0caa) (w 0xb7416b8e050db6 0x60c11c812105fe 0x392c3a6820300a6 0x2dc42287b10f0a)) (q (w 0x20f43be80ff0162 0x14c344877680a7 0xb744c4405390a6 0x2e4c1f08d1510c6) (w 0x1374690883d8762 0x2c405b84a1022e 0x194c26886930b72 0x20f6250883c908b)))))) (q (q (q (q (q (w 0x3fc429884500a5 0x10541dd8d8080a7 0x28041ec83e10e0e 0xd9c1a748458842) (w 0x21ce0688f8490a7 0x1dba4c4c0d1166d 0x154c45a405380a6 0x51c3564a4b85b6)) (q (w 0x80c1338a7d1cb6 0x1e8452587831eb6 0x292e16d80d301aa 0xb6c525854f1169) (w 0x14c07f8c150f46 0x15647708cd480a7 0x14c20c8e6b0f47 0x24cc3bb4a4b8ee2))) (q (q (w 0x20ea53ec05314d7 0x1dea41dc4a1175e 0x14c07f883b0e9a 0x14c20c8cc114fa) (w 0x1d3606a87731496 0x1d34029895714f9 0x2bb2029c0d50ee6 0x1d36182830105ae)) (q (w 0x1dc2029c0530edd 0x12342ea483b9dd2 0x14c3c0877712af 0x3a42525c0d50ee6) (w 0x1e0253ec74718ae 0x1a9c53e4b3780a6 0xc1c1ec8ec10d36 0x112c24f84170822)))) (q (q (q (w 0x151c1e08a5f114e 0x34aa53ec4d10832 0x3dc13282d91bf2 0x29f2647cbf9175f) (w 0x2dc0578517022e 0x29f63be877b0162 0x19dc65bcdb70ee1 0xd8c2d684cd11b2)) (q (w 0x186c53e84890922 0x32f62d68cec94fb 0x3fc0298a7d166d 0x3fe06a87731496) (w 0x3fc0298e3b0f01 0x2cdc65b8c9880a7 0x294a029c05301fe 0x341207fc755163e))) (q (q (w 0x292e2d68755899a 0xf04479811701fd 0x19e43bb8e490ef6 0x326207fca4b1266) (w 0x392452580ff14e6 0x14c59b86790c36 0x1dbc029c0d50ee6 0x24ce1d18e6681ff)) (q (w 0x1082525c1b30e81 0x29f62528a7387c2 0x17342e5856b1bd1 0x2cde3838e6d0776) (w 0x22f265bc3e31b09 0x1d6a660c2e10286 0x1e3a103c203040e 0x258266ac2071462))))) (q (q (q (q (w 0xa0c3268649045a 0xeb402749619766 0x296c19a8cec809f 0x13c29b4a5b8c3a) (w 0x2dec0d3404f866a 0x2b9e3708ae69a7b 0x12cc327807f1d71 0x14141418bb3045a)) (q (w 0x17e430f8d3c80ff 0x12ce328864d0b02 0x103a69ec55b1659 0x31826a1c48907d2) (w 0x107a630c5730a9e 0x2cbc2894d7f8bda 0x36061f48600965f 0xe7c2bd81b90bc1))) (q (q (w 0x1d562d387549b0b 0x14326dbc5f51411 0x18746764de98812 0x33b2640c8131902) (w 0x2df42d18409102a 0x20564be8573171a 0x37ee20a80af1cf5 0x3b3c71dc3a90bc1)) (q (w 0x36f420a4e418792 0x361445f4dbd8a26 0x2ee263cc5a718f2 0xc1c4d74d858962) (w 0x1f8c724c3231bf6 0x2db462087a70f2a 0x123440985f71e52 0x392e2668bb08f4f)))) (q (q (q (w 0x69a735c48d1c41 0x187c6988b3b1856 0x32042ae85730bea 0x23ba59dc48d1026) (w 0x14da615c1490646 0x32062d88169066a 0x361c4dc82d31c89 0x2740624e4581a6)) (q (w 0x318c2fa8bf29cf7 0x15cc4098b89109a 0xc8c3e94bf38ab6 0x31162fb8c4498c7) (w 0x206e222848d1035 0x291630e8a451a85 0x2e5c32685071889 0x11147558507891a))) (q (q (w 0x12ee25d8eec988b 0x39126a1ccf11511 0x7a49ac0d3126a 0x1dc2722c1a1041a) (w 0x1334550c7811542 0x2c02741c8f30f02 0x2c0630d8bc51c96 0x392e04581c5003d)) (q (w 0x1782742c323135d 0x137418283af03e6 0x128432b8589022e 0x294412784149d23) (w 0xad47488e20849f 0x15cc409884d0c1e 0x3a0c7c78bc49c43 0x1db43c088f30ef2))))))) (q (q (q (q (q (q (w 0x3a46710823518c2 0x15cc748883f0f01 0x245e710846f122e 0x1e043b78b0111e5) (w 0x392a580c9171c42 0x234404083cd041a 0x4643b788f30eb2 0x124423788810226)) (q (w 0x4e472281a68103 0x1d6459783cd00fa 0x44c08c876f11e6 0x2bfc2fa85f91102) (w 0x245c58080811412 0x15cc710846f0922 0x83610681a68103 0x1dda48bc3071d09))) (q (q (w 0x7742e240818102 0x432580c7410d6e 0x17a43f84b2f80fa 0x2043bd4e2193a6) (w 0xad4489876c9c8b 0x182a725c1171c8a 0x136a305c21703ce 0x159423785c5193e)) (q (w 0x1e0430d883f0c9a 0x327e101830305a6 0x7a657ccaf0c99 0x16043058e8d075e) (w 0x1f441f84cd0aca 0x124447987590f02 0x327c0898119195e 0x391472580810eda)))) (q (q (q (w 0x39144b380811eae 0x7fc74c401f8eee 0x120a040c3050602 0x16c5c8460b9a5a) (w 0x32be02d89c2993f 0x1002662c4a11989 0x20f43f88e5b03f6 0x45c26e8cc5158e)) (q (w 0x10062508421019a 0x20f632b81dd0b35 0x158a3fec5e90ffa 0x47c28985150a0a) (w 0x17340c183070aca 0x19610280651436 0x1092102c4a10f01 0x1fc419185ed1d5a))) (q (q (w 0x18a41d8860a9a5b 0x391669084dd01aa 0x115469084010f01 0x19ec26d8e4507c2) (w 0x134400f876d0ef6 0x12847754401914e 0x52467e4e458ef6 0x1d3c171817d0b8a)) (q (w 0x66c0d881b50de6 0xa5c5808a710e06 0xad430d884b077a 0x80c48986930606) (w 0x126c3b68e450b72 0x18a420084a1093e 0x45c268801f0c06 0xb8c2a6876c85c7))))) (q (q (q (q (w 0xef61dc835a85c7 0xf8436787191985 0x25aa200c7f11a5a 0x1bce504846f056a) (w 0x15cc30d8c410cf6 0xd2c00b83108e33 0x157438c484b86a2 0x212c37c8d588e33)) (q (w 0x137c4b5c34b06da 0x34b62fa85369603 0x49a38cc71905c5 0xc8c49a4e458032) (w 0x170c1b8860a9c97 0x2dc05886a69d23 0x13741a284249d47 0x1b7400d8f3c9d57))) (q (q (w 0x55402e86cf19d6 0xfc191831f1a56 0x2c061918b009d73 0x136c21083e11985) (w 0xf045804cc389ba 0x127c19189b90b3a 0x1a5c3a3871b1986 0xb646fc8d2b0d36)) (q (w 0x3dc13280b70162 0x18a40698bad17f2 0x194c171817301aa 0x25b2580c1170436) (w 0x19ec5e2876f11e6 0x1ab453f82d30ef6 0x2eb407b8df90026 0x3541718b0101a6)))) (q (q (q (w 0x330e74884de92db 0x29fc1698a2f0782 0x127c24d896d0d5a 0x37e40098eab0932) (w 0x18a40698bad01ee 0x45c580861b01aa 0x7541f08eb892db 0x314c65b84250842)) (q (w 0x34c171817318f6 0x23424b6c96d040a 0x89c14282c91692 0x17b420d851e945f) (w 0x35431484008837 0x13744b682e302e6 0xf8c356440189b6 0x108421280130072))) (q (q (w 0x1de2580c0f701e6 0x3ab25a4c0ff0802 0x10745c880150e6a 0x330a20ec0f301f2) (w 0x107239ac49b093e 0x2c4715441d8daa 0x1cd220ec41d016e 0x106c20e849b14e2)) (q (w 0x19ec7418c408837 0x1dec5a484a112da 0x10741028b48883b 0x126446c8770883b) (w 0x107420d85890c36 0xb8c0b9896d1692 0x2d24102862901aa 0x3e2c11e42058ede)))))) (q (q (q (q (q (w 0x3fc10287788837 0xb4c42d88d0840b 0x354c14282b5124e 0xc8c4b58a5e883b) (w 0x35438c87b10782 0x1d5a38cc96d0802 0x2604057812b130e 0xa141138a2f189a)) (q (w 0xb8c10287190e6b 0x29545c0841c8e33 0x100425087190f6e 0x1006102896d05c6) (w 0x1de220ec96d0ee1 0x35458080c901fa 0x81420e8401046a 0x2e0407e471985c6))) (q (q (w 0x1c6425087350fc6 0x814171841d14aa 0x3102102c1170802 0x100630d85730de6) (w 0x2eba20ec5410409 0x231440e80b70162 0x1e7c379c0d30436 0x5cc07f841d0f5e)) (q (w 0xe7c45f471985c6 0x28244798e650b4e 0xb8c33d861b1882 0xe7c43a87e2873f) (w 0xe7e1718eef01a6 0x10741cf8eef0f5d 0x8121cfc71905c6 0x203c300441d98ee)))) (q (q (q (w 0x186c7ac82c70452 0x248c2a387e90e6b 0x107475d8505192e 0x2ba4102853905c6) (w 0xe7e1028719073e 0xe7a38cceef01fd 0x15043f1439f822e 0xd0c4528d2e8f3f)) (q (w 0x331426d84dd1a42 0x15043bc43438942 0x333463c8362901f 0x15cc33d883f1652) (w 0x1e7c08b834290b7 0x81406a862910b6 0x10741718719073e 0x12c07e80fe840b))) (q (q (w 0x34dc63383a50672 0x1064171839f040a 0xc8c16d8d86840b 0xd0e3c6878505c7) (w 0x2e543d68d8d1325 0x8143e9801f0f16 0x390479684fa803f 0x303c42181f30932)) (q (w 0xad416d83010226 0x18743078689172e 0xe7e246857316b6 0x1e143d78e490f2d) (w 0x2db434487a7073e 0x12342b98b5b0bee 0x44c720439f803e 0xb6c607830103e6))))) (q (q (q (q (w 0x3a143d7441d8d12 0xc1c676841d0f0a 0x2db41cf8e6b049e 0x2d6c15a85f70c3a) (w 0x7c2468689172e 0x8046cb401f8ae6 0x1c4437c83c70622 0xd441b386dd0e0e)) (q (w 0x129c2528201869e 0x10761028776873f 0x17b41f08b450401 0x1d6a100c39f0fe2) (w 0xd3c73080630236 0xc8c6fd830719da 0x17dc344878d0f06 0xe7e2468b5d0c3a))) (q (q (w 0x1de2388cf951b79 0x17dc1cf8711122e 0x15cc61e8b5d0bea 0xe7e5b6841d091a) (w 0x2ecc2d581e10bc1 0x33c45c08d430136 0x93c18c8ced0792 0x30f45ae85f70c3a)) (q (w 0x123400f839f0ae6 0xe5a00fc41d0d12 0x3a2a127c629126a 0x14040a5835b1d7e) (w 0xd9c1cd8ce90a4a 0x3a146708999060e 0xe5e2c58d150646 0x14942f380c91455)))) (q (q (q (w 0xd0c2c58ce91372 0xc8c3c7824f0f2a 0x347410087e88687 0xc8c06a87a10f62) (w 0x52c0918dc88403 0xe5c16881830f4a 0x26641b382010406 0xd0c61580671d0a)) (q (w 0x354314832319c2 0x180c1498563040a 0x80600f8f57083a 0x2b841698a231511) (w 0x1404064811b101a 0x26e424c875b0bce 0x162c7108c1719d2 0x12343c7824f0f2a))) (q (q (w 0x3454525424f8646 0xecc2c58a2d0306 0xd9c3bd883b0406 0x30ac0338e851332) (w 0x8143148323049e 0x7c2b18f570402 0x1b72100c41d0c06 0x1b3c51685cb06d6)) (q (w 0xb6c69d815303fe 0xec40682d705ba 0x26e42928d150bce 0x1e541cd858b19d2) (w 0x3722127c3230f1e 0x60c1dd814b003a 0x19c742899905a2 0x1dec101832319c2))))))))) (q (q (q (q (q (q (q (q (w 0x19f47ab80d5049e 0x7e20e801f0402 0x376c2b2830714a1 0x7c3bc42019d1a) (w 0x93e2f78e12803f 0x28b21a1c0e10505 0x6c1a743978356 0x3441968424873f)) (q (w 0x26e412f8524865b 0x162c78386588b57 0x1c663448b3a8e23 0x7fc36e856b1459) (w 0xec0a98d3b0d9e 0xc8c1cd89b90a4a 0xb7416b858b1a2a 0x1954212456b8e22))) (q (q (w 0x19560698d871372 0x2caa3a9c57f0ea5 0x1741a7478d843a 0x15ac3bd430b8616) (w 0x7e47c18ed48ad7 0xc2c34d419b8336 0xe542558cf50e4e 0x24644dc842507c2)) (q (w 0x338419180d31b32 0x1e5e102883b0617 0x5cc3cb82e30ad5 0x31dc00f841d0e32) (w 0x7e00f841d0e32 0xb6c45a42e38ef2 0x1c665c08b7a8ad7 0x1e5e113824b1409)))) (q (q (q (w 0x1e523d2cc3b1089 0x17543c047a792ae 0x80c6d045d5891a 0x1e9c66d883a9087) (w 0xd0a3d3c2e3040a 0x3fc171434382d6 0x142e2858256908b 0x144a42dcb711539)) (q (w 0x18dc28948758632 0x9341698c3114b6 0x153c2b98ea6914b 0xa9460748b58a0a) (w 0x1074171876d0baa 0x175434488b48bab 0x211417182b511a2 0x96c148885b083a))) (q (q (w 0x1074422848d0c06 0x44c00c87a48bab 0xc140c1820101ea 0x80c1cd82490192) (w 0x20ec3bd8a0516f6 0x1db40338771044e 0x123410288b51eae 0x234415a85d505c6)) (q (w 0x21d2100c41d108a 0x89c38c4205827a 0x1e6400747198f0a 0x8143b88227099e) (w 0x234410086430c76 0x175417188450a0a 0x133c567800e8403 0x69c30f82e51702))))) (q (q (q (q (w 0x14143c28719044e 0xa940c1463b85c6 0x4e409e863b00ce 0x30f454e8f57023e) (w 0x123430185d50402 0x1db2100c41d108a 0xa9610080af19b6 0xb8c46887970ee1)) (q (w 0x229403f45d5908a 0x12cc0b5822704fe 0x44c06488510ee2 0x1db40338ac701ea) (w 0x2bc15285d50f4e 0x123428284190402 0x1fe171841d108a 0x2024100c1e70325))) (q (q (w 0xa964cb81a71416 0x1dc42a9856b0f01 0x8a4152800e883b 0x313c20e42a58456) (w 0x34c44228ebb0e6a 0xb8c282807f0aa6 0x143c31f86008967 0x154c6988133054a)) (q (w 0x354c20e42a58a0a 0x1cd42598407054a 0x141475d8d311152 0xb8c03f88450aa6) (w 0x82435086e280ff 0xb8e1d285b2854b 0x2ecc21e81ed0a5a 0x107633986750bee)))) (q (q (q (w 0x15641448e430c11 0x16ce2218be08967 0x28e44df8509161d 0x2ec7c345d5923a) (w 0x190e2a1851e8c77 0x1b8e1f3843f0869 0x3d238cc55b1a45 0x290a39ac43d0192)) (q (w 0x154429747978b46 0x1e9619d843c8f33 0x10ec21e83e70899 0x205634288148f4f) (w 0x15ba41dc1431bc1 0xe2c6bf436f86de 0x27ac19c4845968a 0x14cc13f85a3085e))) (q (q (w 0x29b4132485b8a62 0x86c05880b71076 0x14bc026816c90eb 0x2d741eb48a58a62) (w 0x13d430e835f06c2 0xf5e24384f90236 0x22d607b8b1706a1 0xd402e821b1ba1)) (q (w 0x245e07980f9047a 0x196249ac04d0505 0xe942f049579c1e 0x141468f853692d7) (w 0x261e1ce836292db 0xf5a27cc4b909f1 0xcc42974993895e 0x3bf420f4a058b5a)))))) (q (q (q (q (q (w 0x4c0794a2393f6 0x7ec58d4a2b81ee 0xb0415c8d18945f 0x292e25b8e269487) (w 0x1944327861b0d25 0x1444012819294a3 0x14143cc4a5b826a 0x399c0268d6a8f33)) (q (w 0x2c061618f6c959f 0x2f5258dc5571de5 0x284c44e4b2b8bfe 0x6c40be4b3b827a) (w 0xd400b8a66968b 0x3cc07c83ff07f6 0x8bc06f80ac9693 0x2aa418140ad87de))) (q (q (w 0x88401b88c29553 0x98c1338a2b01ee 0x2f72554ca7f1552 0xf140324b5b8d16) (w 0x1b843a1857080cb 0x2dc62508e20878b 0x34d25bdc5510a21 0x6840b386f503de)) (q (w 0x2e565bc87c48deb 0x29e64dc8a790849 0x1fc25d7c1150d31 0x23ea60bc3e1094a) (w 0x3dc07c80c9015e 0xa242ac8c369877 0x233601288cc986f 0x47c2f588e90a29)))) (q (q (q (w 0x23a615f8241047a 0x16de1ae83730b6d 0x313606a807f0f75 0x18ba629c4c71509) (w 0x15cc5bb4c7988f6 0xf84228841e98f7 0x33161b6817a9987 0x3522666c5c11095)) (q (w 0x1a7c2544cf186e2 0x347e25b8cd28d3f 0x144a68bc2db1a2d 0xeb46534d2f8afe) (w 0x3872653c10f074e 0xc9c2924d43816a 0xf7c1fd4d7f82a2 0x1e926cbc0b51b1b))) (q (q (w 0x19cc33a85f70b4e 0x36661ce833a8f4b 0x162c6018b551371 0x1a5430d86769b7b) (w 0x36e407c4dc98cea 0x284455f4db981e6 0x2b62508c0af01e2 0x159c3fd4dd185be)) (q (w 0x151c04a47fb8612 0x17ac315823c9bb7 0x378616989288c57 0x27b26fdc4b712b5) (w 0x15444ed853117c2 0x10547bb86ac9c3b 0x303a1ecc3d907c6 0x258e30882db12c6))))) (q (q (q (q (w 0x1a8c1f084a51cd1 0x2dc05d80b108fe 0x3d0419c4e278e46 0x3906067881c9c57) (w 0x1fea721c6791249 0x2e435147fb88fa 0x10fc2094e498166 0x14bc0f685b49cc3)) (q (w 0x11042094e658a66 0x1c7638e872a9cd3 0x25b2395c0af13f9 0x12bc5f249fd944a) (w 0x3a0e2f484229cd7 0xcc4300846b06c5 0x153c60c4e8b8a0a 0x4f41028a9d0a22))) (q (q (w 0x2a762828c4f0632 0xabe12482af0a25 0x313e63883eb0561 0xf5a6c0c6211b01) (w 0x16444fd43d78cfa 0x2c434d4e919c46 0x3aae61587b69d4f 0x1fba34cc1190d31)) (q (w 0x19c5fd4ead88f2 0x3afe23d84de9d73 0xcc43cb4ec18772 0x52429f87f89d9f) (w 0x3b662ba850c8ff3 0xafc44c4ee18ab6 0x3bae1018d8e9dd3 0x39a2776c49f0849)))) (q (q (q (w 0xb47344eef87ce 0x33b2016c3e70062 0x2c9421c845d0746 0xea421a4e6987ce) (w 0xea421d4ef38a5e 0x19c57c4efd874a 0x3c1e03388b495f3 0x3d5458e4f138932)) (q (w 0x277e19889de9e53 0x3cc61f384af086d 0x3cce0448105011d 0x3cde0da81af0609) (w 0x20ea478c05511e1 0x15343ca4f3d8576 0x3d260ea86f09e83 0x36827a6c1fb1b41))) (q (q (w 0x1d0c2b74f538a9a 0x3d5e1b383109eab 0x30d2374c3b30dd1 0x1a2c27a4f5b895e) (w 0xc1c4744f638792 0x254430853911d3 0x3db605d87ed1ecb 0x33b25bdc50516f5)) (q (w 0x3042084f718986 0x6ac1204f7787d6 0x14140c54f79835a 0x2ade3418ab68317) (w 0x3e1623c8ae509bd 0x10927c5c0330f49 0x280e0698cb91406 0x3dd265cc48506c5))))))) (q (q (q (q (q (q (w 0x27b469a4f8f856a 0x3a37ac42f0dea 0x2a645924d3581ba 0x3e666958ce49f2b) (w 0x36f2648cc9109f5 0x36ca6dec5250282 0xdec4664db3874e 0x233609a850f0a22)) (q (w 0x20ea7d2c0ab0561 0x13247b84fa78442 0x152c0fe85cc9ee3 0x14c40268e2a83fb) (w 0x3ea62a885050f32 0x14bc298804d127d 0x32c66588266927f 0x28421b84670c01))) (q (q (w 0x29430040a1813a 0x104420984611cd2 0x39a628283e70142 0x2d2e5a58c1b0675) (w 0x1a7260dc0e50879 0xce27d5c05d00aa 0x200a7d6ce67159e 0x3ebe1d0839d1022)) (q (w 0x212a5b0cb610c69 0x173c32646f98df2 0x13241b14fb18c9e 0x17fc13b843c9f67) (w 0x61623781849f6b 0x2a7e2d384c7153d 0x3b3a236c30908d9 0x20f432d4ecf8a9e)))) (q (q (q (w 0x128c1d884d8907b 0x14142a98d569f6f 0x10e619b84389aaf 0x9fa7dcc11717a5) (w 0x10da7ddc22f01be 0x22ac5e64b1f963e 0x6b418148ab97ce 0xb6c5548fb91f7b)) (q (w 0x3d5c1a74fbf822e 0x18845fb4fc186a2 0x3f1618c8abe9f87 0x2ca27e3c1ad1551) (w 0x7bc45f4b298cf6 0x3f2630d867318fa 0x11045d488ab1615 0x19ec7e44fcb87ce))) (q (q (w 0x213e4278d5e9f9b 0x255a199c0e30665 0x3f3e16d89578b16 0x34c27e8c1ef0b69) (w 0xc6a698c5050aa6 0x3a9a7e9c02b06fa 0xe244224ea7816e 0xa840dc81e28713)) (q (w 0x25742f58b0083c7 0x2dc00a81da908b 0x359a7ebc9c31fab 0x80c60f81810b12) (w 0x3f664e680f49acf 0x17fc18e8e0d15a5 0x383607284370876 0x2c4619c83a31621))))) (q (q (q (q (w 0x227a43dc3f110f5 0x9cc35443f187e2 0xa0a354c22704a6 0x59c4f981ef83de) (w 0x14146598532913f 0x94a659c3ef001a 0xa8611382a104de 0x1fd41248ed30a21)) (q (w 0x17dc005850508d2 0x29e05383ef07d6 0x29c1508cb30a61 0xce2053c5050146) (w 0x14c414183a501be 0x1804156800d0a66 0xa862828227014e 0x1fd4659c24d1335))) (q (q (w 0xa8435480c1013a 0x180415882a7055a 0x29e1138505014e 0x71c12b80c11335) (w 0x59c0d381390a1e 0xa8605382270a0a 0x19ac28785771fa1 0x9fc30081a7049a)) (q (w 0x274051889f0506 0x14cc1d280a7044e 0x27628282a10a62 0x4e428781c704ad) (w 0x69c06d889e8147 0x1414053809d0146 0x266c48d409d844e 0x5ac00740a7827a)))) (q (q (q (w 0x14140538f010a66 0x28ca150c09d044e 0xd8412b81a707e6 0x143c19c899b0aee) (w 0x1432354c009027a 0x15cc7b98fb11d8e 0xcd444f85b511a2 0x5ac29985310096)) (q (w 0x3c2828c97044e 0x153404a4a33813a 0x32ac3dd878b1d8f 0x38a43eb4f73850a) (w 0x1ada714cf730f82 0x127425182c11f0a 0x236c16b82dd0c66 0x1f1c08b8a4708f2))) (q (q (w 0x38a63088e290f72 0x1f147b9cec70fd9 0xa1471487d10f2a 0xce429942a18542) (w 0x23440b389f30b62 0x2409e899b04ae 0x28ce11385051466 0xd062508b8f0681)) (q (w 0x1fbc3e187cf0fb2 0x69a150c2a11466 0x28c12b8587058e 0x1444287899b062e) (w 0x5ac007813d0d52 0x1414298852f13e6 0x3af2354c09d044e 0x16bc17380ab11a2)))))) (q (q (q (q (q (w 0x325c5198cef0c36 0x28ce35482270a0a 0x161c4658c930a1d 0x24ac30083f306be) (w 0x28cc04e82270a0a 0x28a5c7c6a90b42 0x89c28281391336 0x173c2e884f49927)) (q (w 0x117c1af831b0a1a 0xab430083f308ca 0xa1c14184490542 0x14cc4f5804b13da) (w 0x274113850502d6 0x27400786a90b12 0x27ae6498b8f034e 0xd8c232845f09e9))) (q (q (w 0x168c2e785d10c02 0xa842248587054e 0x266c143831704ae 0x4f405385110a1e) (w 0x14140d38b8f13d6 0x28cc3548589044e 0x37b429940a79926 0x29c0b385b1113e)) (q (w 0x29e35482270a0a 0xfa46768ed906c5 0x12c14182ad0c02 0x69c113852d0672) (w 0x29c2828af116de 0x5ac42442a18b46 0x27ae44e800e8d53 0x14cc354c16b0d52)))) (q (q (q (w 0x29c282809d0542 0x3c09e89ea8543 0x1414354853093d7 0x1442354c0a7013a) (w 0x180409c80a3080e 0xa0c4f6866b05ce 0x5ac299804b113e 0x274113850513d6)) (q (w 0x1aa415086a9014e 0x141404e89ea814f 0x1aa60338bbe8543 0x161a519c3371cb1) (w 0x143c1b182c70b46 0xbc469831704ae 0x14425c7c505001e 0x69c4bf8b8f1092))) (q (q (w 0x14cc29781671926 0x28cc150809d044e 0x161a5c7c505014e 0x18040b38e570c7e) (w 0xd8c4bf83ed034e 0x143c4cd831704ae 0x324c007813d0a22 0x28cc150809d044e)) (q (w 0x29c5c783310a0a 0x2742a7877a813b 0x15fc1738626814f 0xa861af82ad0b06) (w 0x2b2513ca270a25 0xfb44824b8f849a 0xd8c18b8d2e920b 0x2bdc3834bbf827a))))) (q (q (q (q (w 0x1aa43ca8fab0cb6 0x2bde1a7834b0766 0xc1c57b89af0f21 0xb4c3078a270122) (w 0x180467783650afe 0x37c1f783630506 0x14144828bbf001e 0x154c2a88539044e)) (q (w 0xcdc04e8529063a 0x3c623c8c0a70662 0x7947ec49af815e 0x95c0578021135e) (w 0xabc604858306ee 0x180409e83170a26 0x32406f8433001e 0x89c282827b0506))) (q (q (w 0x274294854f0aa6 0x26a0f2c791066e 0x144a1bbc1e50b06 0x30e24d7c13d062e) (w 0x189c7dd822704e2 0x3c1f78601055a 0x89c2828377135e 0xd7c19b809d0a52)) (q (w 0x144a0f2c1e50f22 0x246c532802f1832 0x14147dd8f01027a 0x274294854f044e) (w 0x26be089830086ef 0x26bc27d83af0695 0x1134169868d056a 0x119c5698271086e)))) (q (q (q (w 0x180412b862108c2 0x144c1f68307005e 0x89c282813d06c6 0xc742a8854f0a72) (w 0xddc198809d0a52 0x144a017c79103ca 0xc6c1f78e8b171e 0x89c282802f001e)) (q (w 0x1e440f28377066e 0x2bdc0bd83fe805f 0xd1c4d884fa82f7 0x5ec4cc8377875e) (w 0x183c310868d0eda 0x130c3be844d05a6 0x284141860110f6 0x24406f83ef06c6))) (q (q (w 0x1d92050c0af044e 0x44c1d78377011e 0x2b1c4cc89450d52 0x119c346876d00ca) (w 0x1df4300862108c2 0x3c1b1802107da 0x6f412b80af0142 0x142460485871832)) (q (w 0x89c28281e5005e 0x153c2a985510a72 0xcdc04e8529063a 0xbe3c880a70662) (w 0x6c40948e811ead 0xbfc7a98999003a 0xa0c16982030d52 0x196113823501be)))))))) (q (q (q (q (q (q (q (w 0x2efc0d88da90f85 0x1b2c67e844f0252 0x1bdc37e87170db2 0x17147ab83bb0766) (w 0x15944aa8f531332 0x80c35483070a26 0x4411a85050a2e 0x1f04032800f027a)) (q (w 0xcc4053802f0f0e 0x154c2a88539066e 0xbe04e8529063a 0x1b645c883e10845) (w 0xeec1d986f70dfa 0x3d4c4cc801d1eae 0xc74032c2030d52 0x14e43c387c10f72))) (q (q (w 0xbc04e85530aa2 0x5ee06a87748143 0x1df40f2c0950ee9 0x2742a8853906ef) (w 0x1f32050c0a1005e 0x1f92261c7890d52 0x2843df87cb012a 0x15442a78539005e)) (q (w 0x12c471402f813a 0x4f409c809b0506 0x1943b640a1844e 0x27418e85530a72) (w 0x1df4053802f07ea 0x2a4a032c09d0aa2 0x7640ac80050076 0x159436686af0b8a)))) (q (q (q (w 0x3d5c28986f70dfa 0x36844cc811f003a 0x80c033830705a2 0x96c03287890986) (w 0x14e411a85050a2e 0xfd418e85530aa2 0x196053809d005e 0xd8a050c0a10a25)) (q (w 0x3f14102846106fe 0xc4c15080a088c3 0x37c63882831d16 0x21443008461001e) (w 0x19419b833107ce 0x89c2828529005e 0x132c313402f813a 0xf9c18984150922))) (q (q (w 0x10f42358fb308d6 0xbc06f8c71189e 0x141411383e70c02 0x18f41bf8c1880cb) (w 0x3f1409e820504ae 0xea43348fd08143 0x5ac21e85370506 0x30c05042a181ce)) (q (w 0x3c06080648143 0xf9c30082a10142 0x2742a782270a0a 0xb2412b4065805e) (w 0x59c0f740a18272 0xbc11381a712da 0xa86449875883df 0x23c15086330fcd))))) (q (q (q (q (w 0x1a5423784eb09da 0x1e3c5d7876688c3 0x13bc279808f0542 0x19d434a84611eee) (w 0x33b417785ad099a 0x6e40e2806d0a26 0x95c31382b5038e 0x11ac0f781390142)) (q (w 0x153c1138c71189e 0x2c04e85530aa2 0x133c30780c1001a 0x27f40d344618a0a) (w 0x36c23044c3854e 0x142631189dc88c3 0x14a631383610b69 0x14dc29486211979))) (q (q (w 0xabc102800f02d6 0x68c09c8257038e 0x153c11385050342 0xabe230802f013a) (w 0x189c1af8a9d16fd 0x89c300846103de 0x1bde04e85510a0a 0xa0c38bc13d16fd)) (q (w 0x1bdc15382ad04ae 0x1804230802f0a12 0x95a284c505044e 0x5ac4b682a71092) (w 0x27415785090a4e 0x89c3008461005e 0x124420a42af8a0a 0x69c2d88ced06c6)))) (q (q (q (w 0x187430f80a112da 0x89c300802f055e 0x130c12942af8a0a 0x141430082af1396) (w 0xd8a129c02f044e 0xfa412482cf0732 0xabc38b8256855f 0x7bc0d38a250b62)) (q (w 0xbc113850512da 0x1df2129c25308c2 0x3a32157c09d0aa2 0x1db43bd8d490766) (w 0x1dfc31a863108aa 0xdfc20b844b09a2 0x95c28982b50aca 0xc4c1b283f50a0a))) (q (q (w 0x251c3e542cf80fe 0x4e464143658f12 0x16d417383428733 0x89c0b5853708ab) (w 0xd74017809d0a9e 0xc4c1cc8253034a 0xb3c3ba44c38a0a 0x130c007813d055e)) (q (w 0x154c2a88539044e 0x1184032809d0a9e 0x89c0d28454859f 0x115407081ee88ab) (w 0x30c007816b0a6e 0xbc04e854f059e 0xc4c1cc835d08c2 0xb9c7e842cf8a0a)))))) (q (q (q (q (q (w 0xd8c6c08fd088ab 0x1e04523877e8987 0x1b440ac83648a13 0x1f2c59b80670336) (w 0x185c284807f0f12 0x1e045238dd90cb2 0x130c1c385ad055e 0x89c28b825b05a6)) (q (w 0xb3c2a785530a72 0x5ac29b85890066 0x274032802f0a0a 0xd8a032c2270686) (w 0x94a0acc5ad1b02 0x2a7412b8581058e 0x3c061813d040a 0x89c28282cf00ca))) (q (q (w 0x196230809d0aa2 0xac42358d090c4d 0x278c0568601089a 0x254113877507de) (w 0x154429c850501b6 0x2b6032802f013a 0x14e42a880e506ed 0x24f4141419b813a)) (q (w 0x95c15a82ff05a6 0xa0a102c203044e 0x504027853708aa 0x60c0be800f00a2) (w 0x141408f813d0272 0x2742a78539044e 0x2b40cd8205005e 0x1db2027c0a70406)))) (q (q (q (w 0x13c04e80ad8aa6 0x1f12027c0650ee6 0x30e42c482d3148e 0xb440a085370506) (w 0x19720bec2030f86 0x341c72987411746 0xb4c2e282ff0366 0xeec29b82830b12)) (q (w 0x359c01d81410766 0x19c07a82d11b42 0x2bc101822704b6 0x14143b6822702fa) (w 0x29c032802f0a72 0x29e027809d0aa6 0x1e1c04a80e50f11 0x2bc05380c919b2))) (q (q (w 0x2742a98539009e 0x2742a8877d00ca 0x29e0bd8772809f 0x5ee3c380d50f11) (w 0x13c03280e5014d 0x66e0f2877282fb 0xd8c1648cd70731 0x187c27084b503de)) (q (w 0x278c300843d089a 0x5f40cd890507de 0x15440178065055e 0x89c027809d0a72) (w 0x3f4414141ef8a0a 0x2efc007816b0a6e 0xabc0be819b120a 0x14e42a7802f00ca))))) (q (q (q (q (w 0x1414113804f013a 0x139c327420583de 0x160404d42538c96 0x16c414188d104a6) (w 0x10f42fb82270a4e 0x66c10284b50876 0xbc032804f02fa 0xb3e157809d0a72)) (q (w 0xd960338a310301 0xdde03e83cb0111 0xddc1b285190eb5 0x85c05780270042) (w 0x94c09e858104ae 0x59c0b588d1001e 0x17dc16785370282 0x66c25a843d0876))) (q (q (w 0xbc03282af02fa 0x27429c854f0aa6 0x7bc2828227009e 0x124c71a4027840a) (w 0x29d477e853702ce 0xd740138693089a 0x5f40cd8905040a 0x15440178065055e)) (q (w 0x13c04e85390a9e 0xa0a013c505044e 0x3c0b585370cda 0x66c48284c7177e) (w 0xbc03282af02fa 0x89c027809d0a72 0x81601381ef0a0a 0xb9c5df80c70141)))) (q (q (q (w 0x10ec2268a4b0976 0x24140f78027040a 0x13c157817d0336 0x14e42a8802f00ca) (w 0x9e2828227013a 0x13bc61c82ef1bc9 0xa02017c48b070a 0xf9c21e866d0526)) (q (w 0x14dc4ed802f0896 0x1414289802902d6 0xa0a017cc67004e 0xba027c6010cd6) (w 0x3c070836319da 0xa4c4338d08805f 0xdba032c449089a 0xbc032409d8e86))) (q (q (w 0x276c633802701c2 0xd0a017c00f02d6 0x160c0d382e7045a 0x141429b85af005e) (w 0xbe007836302d6 0x69a032cced0a19 0x3acc6d8812f1032 0xa4c41b417d8aa6)) (q (w 0x9c2248ced02fa 0x66e0b583370096 0x13c2fc826913d1 0x15445a683f313ce) (w 0x14140cd84450d02 0xbc025833702d6 0x2f045be419b801e 0x81667681ef96f6))))))) (q (q (q (w 0x66c22584470f46 0xbc0258337004e 0x5ac41b402f801e 0x7bc149419b8096) (w 0x1efa0cdc0270336 0x7be3c387bb128a 0x1d742a583c11435 0x94e3d087830f3a)) (q (w 0x94a134c2bf0d31 0x7be0f783db174a 0x1e6c3e789a70f8d 0x6dc04481ef0f72) (w 0x2f742a88be10cf2 0xc1c01385050526 0x20dc1be837b06e6 0xbc1b1816b0336))) (q (w 0x12c0218337063a 0x2caa0cdc00f008e 0x160c5be41ef97ea 0xa0c78082e70526) (w 0x9c0cd8ced03de 0x12c017836302d6 0x19b801e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(15,9335088446317437706327),(19,15503646901),(20,98967322140813),(22,1121514519010779269),(23,631419243545384495551876317316),(39,631421661692140092147467862166),(41,1139537711398051893),(48,2751627281),(50,8707908162163903733966),(57,1121523314164293729),(60,539804728798110070748749037703),(63,139102516093015),(64,1819516375891632160),(74,66527433515093),(75,1315084628981489668),(77,12819292332),(78,1837530227933749292),(80,1139510223473844372),(81,8560307163234766790804),(83,16980295892),(84,100067639189659),(85,117661972979867),(86,15638257704),(106,16979255381),(107,75264155684703895750516887),(126,1040432131384615062),(127,139103724535895),(142,67707520536675951590867080),(171,418881500093194260),(172,77077839584555616085573810),(186,2287666511357753573417),(187,123151141232660),(189,1139528367697362984),(190,77077544279000807321682070),(194,122610378350624),(197,1121527164670107774),(203,574468863360720706075104714918),(205,42374010715943262057680156990932926596),(207,220455974060076),(219,8707908162161353302184),(224,37480869840641306955325488),(235,30239925592079),(237,30240126828564),(241,12819341489),(242,117655865196629),(254,508966136889843753),(256,72241877799447149084442760),(258,616563963073941917854376198276),(259,92368641335345),(262,1085469776657350801),(274,563000534983155748),(295,468430990323638319),(302,38388006882171852031696951),(308,563003283292364817),(316,761165517469425716),(334,30829748429675369062522886),(336,9664602172),(338,33852062992223840661471248),(344,124258908332187),(357,105016045502636),(358,16912982196),(360,62125628530726),(369,1080995317645107374),(371,140200551833772),(372,83021651173429),(377,8818584112558756855958),(382,88255421988844984502124548),(389,4649047937567345532983),(391,75264155684703894810968198),(406,56631157776391),(409,999917328870793351),(414,76775645027646455489609894),(416,69825498636373),(429,224306412503116),(439,1639371844329447468),(448,66800826099900788803485832),(452,468430991934496847),(457,38387453479846891496267846),(459,38387859393796452441759781),(461,69826572378191),(463,468412845562855429),(478,1837521980321570894),(481,53332622442513),(482,4575283464424686731308),(488,123709689569425),(491,9408979012007554146520),(492,299483876587867760398740303694235078664196),(498,14351972260597132320786),(504,1017933924859789459),(512,77380661434357071498453024),(525,222852783929026279072388710420),(526,633902377990552206066352316566),(540,8523368657784918950023),(556,1179681),(564,619038331847659695132846284983),(566,53332018872397),(586,138553499295951),(598,12913288357382778961998),(601,9408961000904961892502),(605,1148557008704381135),(615,1126024165952250003),(636,9445746396616225120416),(641,26106183779),(643,77380587557299986947023036),(645,8744644003431160627348),(652,163857),(653,18740564052033868079972358),(660,76776087835077566113726638),(661,47834460618805),(693,1044962115666501687),(702,633898146676441616215547707565),(711,34156250045217882449068076),(725,33249297426088228964261943),(729,1148554809748234455),(731,5152328797761643523429053203087534),(739,34156139369251540314693640),(746,77380661434361466324443317),(747,508963939007643716),(748,1121528813467394217),(749,436899747228983351),(773,4575211414528975290444),(789,563017579627978772),(797,53332018634793),(801,4464607518428148318249),(810,4685941425714160517175),(816,140203706269883),(817,563017031214342189),(843,213856219611140),(845,216055242866692),(846,218254266122244),(847,3542202753600629358668),(848,213858904293420),(849,222652312633348),(850,3318039),(851,224851335888900),(852,66525151658025),(853,3252501),(854,3099287203109908037636),(855,3350805),(857,3252503),(858,3173083187703512612868),(859,3320765255823988736044),(860,3350807),(861,62126098341920),(862,3219739),(864,47834460512276),(866,3219749),(867,3252517),(869,3350821),(870,3186983),(872,3252519),(874,3350823),(875,216057927548972),(876,213861052039244),(877,217707194990636),(878,216060075294796),(879,222105241501740),(880,224854020571180),(881,1013431976379195590),(884,4575301489820661661777),(885,4575067281746565644332),(886,3350845),(887,69827176546359),(888,4648863265240792809516),(889,3763527634444456624160),(890,42207857218949957066952125215829057702),(892,14647183215071488213062),(893,3318085),(895,3318087),(897,222657145061452),(898,14647120165776485146642),(899,217709342736460),(900,14757823148216879308818),(901,26643054691),(902,27381252195),(903,33853465129440271045066768),(904,4685981958661636546622),(905,3318097),(906,27112816739),(908,139104932995288),(910,3006815),(913,3318109),(914,1747420847360221188),(917,972894630654484501),(918,3318111),(919,62126970707985),(921,9408979025202364457129),(922,8191322758108934209544),(923,16911933493),(924,18135842856281024290144260),(927,3285357),(930,18135842856281025699545094),(933,1819524076029780000),(934,1819524072472911904),(937,1148557009107034335),(938,1148557009912471759),(939,9408668240540568223894),(949,117112149426308),(966,265741517757497350),(971,1085495069048955078),(972,136905171460294),(975,1144040757646008425),(977,9187518997881305768086),(978,5192928280801130306443336580513926),(979,9150593988936689303702),(985,139103322218580),(1016,56631157776466),(1017,46732801212438),(1018,855785096552554646),(1019,69827377741886),(1020,508963386433019940),(1021,68727060734029),(1022,110621398472192531379150926),(1023,46733271146546),(1024,46733271162933),(1025,9408812373322977894598),(1026,56631157776406),(1027,314454301432251563378183651334),(1028,1071984270166614182),(1029,47832447057940),(1030,572024230469492798),(1031,15436030057),(1032,1153061708313116883),(1033,1153060609606951132),(1034,9335174030110903410785),(1035,29140078297108),(1037,9445872513349314060436),(1038,34088551882774),(1039,32989308690452),(1040,50583374045204),(1041,1153061709319610556),(1042,1035932930072174726),(1043,1148557009912430812),(1044,1067469668241768532),(1045,4649007398023202455628),(1046,1148557009912299708),(1047,17114325164),(1048,1148557009912398040),(1049,990910679572709509),(1050,4464621033075656753200),(1051,1148519072331514006),(1052,1148519072331612310),(1053,17531453724441157293981700),(1054,110621398517234025747955790),(1055,1153061709319864508),(1056,14610384303066133938244),(1057,62129386627108),(1058,563012079385419817),(1059,2875675),(1061,11953958580309893677126),(1062,1153060609002799292),(1063,77078245457959033134047404),(1064,117110136283270),(1065,468418896635412488),(1066,105015844151461),(1067,9445872508950931939516),(1068,6510051376),(1069,4888635188482085977067278801715366),(1070,1148557009912398008),(1071,1153058409375244457),(1072,47834460618772),(1073,69825498669118),(1074,391851654179504150),(1076,9335052421375286984858),(1077,77380587521269540660576461),(1078,572008833883758630),(1079,382843355748802580),(1080,1121499673590669445),(1081,47831507533831),(1082,119988027666791615414214677),(1083,972894631594008597),(1084,117111210000518),(1086,572019281593032745),(1087,8560307153885360767068),(1088,572010485164728352),(1089,1157563659545469103),(1090,69827377725500),(1091,127558517137613),(1092,8855482114753982767310),(1093,8892402627796627202224),(1094,69822679744544),(1095,113260906021007),(1096,8117549295912521187534),(1097,7583793169),(1098,69822679760934),(1099,69827377725493),(1100,32989040255012),(1101,7047484998006234005652),(1102,1044959372659425413),(1103,8560329682332415287446),(1104,563000534983155732),(1105,45633759518740),(1106,71939646596776408078729384),(1107,62128917299232),(1108,1044962121438535813),(1109,9187478466036428349572),(1110,9298019301845659697300),(1111,12080291861),(1112,201766424133708),(1113,33854018585810625662386222),(1114,67103316034376716024807432),(1115,69825498636343),(1116,69825297047590),(1117,1139532216055480524),(1118,34088551882790),(1119,1153061709319880926),(1120,3320765255821304053764),(1121,2140029502323630850052),(1122,3763527634444456624148),(1123,140203706245310),(1124,3320792278522472734724),(1125,9298240004618700030148),(1126,76171182117836389304574085),(1127,5213205735924394144741580864921769),(1128,139100905971886),(1129,108312969494662),(1130,130300517498940),(1131,553977392339886100),(1132,1148555359906676919),(1133,563003286044188704),(1134,5172564151739347282571593406758982),(1135,105007051849766),(1136,76171182117836391251017861),(1137,100615448477828),(1138,828762948898160788),(1139,46732935602212),(1140,1044903837657636884),(1141,99517816225964),(1142,1139538264241840292),(1143,47833453879334),(1144,3691249671),(1145,139103053717710),(1146,9999482902),(1147,81919790981188),(1148,68725651447861),(1149,828762948898046100),(1150,1126024165750956215),(1151,100617327853740),(1152,69827377856604),(1153,69822679785510),(1154,1139534965237276850),(1155,563017029805252677),(1156,69822679752751),(1157,139104127500494),(1158,91817744195634),(1159,91817744195637),(1160,32989040254996),(1161,62126433837088),(1162,11878760480),(1163,387342556859727892),(1164,47834259308599),(1165,828761849185075333),(1166,1153058409375260853),(1167,62128917282848),(1168,9445818464106941382829),(1169,8560329651540653170743),(1170,1153058409375523029),(1171,6510067772),(1172,68725986803765),(1173,140204578291884),(1174,68723637919776),(1175,47832917008422),(1176,9445746397715198877729),(1177,1148550411634598095),(1178,7342659925882862485639),(1179,68723033899040),(1180,563012082338275369),(1181,1044959372122824868),(1182,91816804614185),(1183,71939646596776408280121521),(1184,68725986730032),(1185,47834460635158),(1186,62128917102633),(1188,508963386433019912),(1189,7583637542),(1190,57430765657755210121388052),(1191,51682885550135),(1192,16912982191),(1193,30240126844950),(1194,57177826205734),(1195,4685981958661636341798),(1196,1121523864994226360),(1197,1013431976379195542),(1198,68727664943149),(1199,1080987062314016806),(1200,633901772789628503022449770646),(1201,572025879736582199),(1202,70126220951341721758015622),(1203,69826572460119),(1204,10133700616),(1205,77380144848943670346965168),(1207,75868175800576053846638739),(1208,68725181440053),(1209,116562259910788),(1210,1153061709319880894),(1211,6509723656),(1212,1144052860663316653),(1213,8560307153885360521301),(1214,1139547611097522392),(1215,1017933926738911410),(1216,846777897297813668),(1217,8707908162161353261224),(1218,201764276387884),(1219,119860794851527),(1220,5838733319),(1221,972895731307806868),(1222,4132561614353581309996),(1223,7010591510958058078358),(1224,30240126902292),(1225,9445872500154771898583),(1226,8523404687681584226503),(1227,1040433780048076967),(1228,57179973926953),(1229,1044959372592316565),(1230,4685981958661636636759),(1231,495453140528291910),(1232,1121496924677243028),(1233,68723168157716),(1234,1819516376025833504),(1235,68725986992181),(1236,563003285440167968),(1237,563012082338537504),(1238,4058752127206357917734),(1240,10804690952),(1241,68725651431484),(1242,563000536661000252),(1243,1157562001888608368),(1244,4058752127208035762198),(1245,1044959372122628260),(1246,1153058408905760952),(1247,1121499673590669476),(1248,382843355278901268),(1249,29139205685253),(1250,1787976885586771972),(1251,1139548159443697837),(1252,222105442885678),(1254,11275468809),(1255,1121500773102297238),(1256,1139538264241578148),(1257,572024230469492830),(1258,1153058408905744568),(1259,1121528813870391480),(1260,127558852591782),(1261,136904701427878),(1263,8523409190731657134287),(1264,1013430327178879174),(1266,118209782145156),(1267,140754200355000),(1268,1153061709118447806),(1269,8560307180827153940614),(1270,1144046262788087982),(1271,38387490413869084560539692),(1272,3837386685926659637270),(1273,1071984270166646959),(1274,4058752127206894788649),(1275,121508518387858),(1276,4685981958661636407358),(1277,69827377872990),(1279,136904701575352),(1280,1787980734951243780),(1281,8560329705966277419063),(1282,9408884439714182652111),(1283,124255820685381),(1284,1153060609606951100),(1285,1044962122310688903),(1286,572025879736934494),(1287,1022420481855627428),(1288,66498853138080200319574037),(1289,1022418282630906004),(1290,130303671771268),(1291,75264192600716641195188359),(1292,132506654916774),(1294,8523224525002509566087),(1295,56630687973398),(1296,495453140528324646),(1297,574473999819390250738065793106),(1300,828762948898250902),(1301,2147663877),(1302,4686017992406793510960),(1303,68722496970784),(1304,131951059410985),(1305,8560329705974398378119),(1306,1139540462862303355),(1307,1080961229026295973),(1308,77380661434328480975610037),(1309,140754200436920),(1310,14228299911),(1311,1121500773102297223),(1312,9335065929974743187604),(1313,38388006886672702141603886),(1314,77380587557297238369304789),(1315,69827377872958),(1316,9445881516150320775340),(1317,1148557008301646014),(1318,9445881516150925017260),(1319,138004548583588),(1320,76473708756679523212951740),(1321,1153061707238981804),(1322,959367338091946117),(1323,77380144799411771899838671),(1324,9187518950048657055799),(1325,8560307160485383684229),(1326,56826191981866681509355541),(1327,7584096348),(1328,6493974569610130817105),(1329,12683968544),(1330,846777897163571333),(1331,3136320334185749331972),(1332,508963939007627272),(1333,1139547610426286176),(1334,218256749289476),(1335,4058752127208773836841),(1336,1837530776884428881),(1337,51683154124822),(1338,1130522268155822230),(1339,31434395847458016482033672),(1340,633902378358955601204949336086),(1341,4685972947612547407904),(1342,69825095983126),(1343,4161200147),(1344,572010485097603104),(1345,1148557009375387838),(1346,1148540514956067020),(1347,391851654649405462),(1348,9445872497403442348204),(1349,13221855373),(1350,3837386691973973729321),(1351,1148557009912176828),(1352,508960089911697440),(1354,2751725590),(1355,8389361723),(1356,14429642884),(1357,69827176046639),(1359,1148557009375387855),(1360,1153060607726960694),(1361,1148557009375445182),(1362,1139542110049312935),(1363,3837386676580274069545),(1364,279253416419786774),(1365,68725651152941),(1366,468430992672219143),(1367,46731995906053),(1368,468430992672809039),(1369,1153061709319692471),(1370,1135029716073300092),(1371,77077913376038260135559344),(1372,307037240588845604124800106500),(1373,69825297080375),(1374,8523595835),(1375,990910129817288852),(1376,572024229395554336),(1377,69827377455136),(1378,3099287204209620992004),(1379,2751725588),(1380,30239321489415),(1381,468396903785209861),(1382,631425591586668718407550746814),(1383,140203907670151),(1384,544997684701659216),(1385,968378385771675814),(1386,972895727079120967),(1387,572024229395554366),(1388,69826370846779),(1389,76170591758970140204089492),(1390,1148557009375469775),(1391,1148557009375387829),(1392,9445872504003532390573),(1393,855784546460942375),(1394,68725181653069),(1395,33854018585804027250196524),(1396,1080963974248079414),(1397,68725651497020),(1398,222105241526313),(1399,69822209974304),(1400,8892375605650314944687),(1401,1148548762098712766),(1402,999917329072046230),(1404,468430989786685476),(1405,139105066926284),(1406,7674638251220450508936),(1407,1153060609002537147),(1408,562979093835259945),(1409,77380661366798129219485894),(1410,1153061708514443436),(1411,1824027674583752780),(1412,1783495277937418316),(1413,1121517267924459668),(1414,1148536114828992690),(1415,1148557009912430780),(1416,9408965495159814340742),(1417,1080987069898653895),(1418,563003284902903825),(1419,999917328869679127),(1420,70126220933327874010955926),(1421,9335183037310157815977),(1422,70126220951332925597876358),(1423,65289927304980062171430944),(1424,1080995317645164735),(1425,1144052860663341242),(1426,8523395679932774531204),(1427,1148536114828992693),(1428,1148557009375371469),(1430,1148554810352271576),(1431,8191286718314249928849),(1432,128104446746709),(1433,1144046262788169902),(1434,468427692862636064),(1435,980486898678226526699266719785),(1436,16107118697),(1437,8560248618089079537797),(1438,98531291680774055686422596),(1439,1835041),(1440,56628540227631),(1441,255033179546539802133392408580),(1442,3837197513300155637798),(1443,7674638256168252850309),(1444,3394583758416938008596),(1445,77077507502626044578029774),(1446,9408961004756541432034),(1447,68727664902197),(1448,131407076188294),(1449,131949516218453),(1450,828762947890700311),(1451,1139547610023649464),(1452,1148554809278390456),(1453,1121528813870391512),(1454,1139548160853287132),(1455,180241),(1456,8560172045896539406396),(1457,131404995559591),(1458,69521204589670402033369222),(1459,1035946675980648595),(1460,62129319985231),(1461,572019281996005438),(1462,126455112474729),(1463,1085495068713197741),(1464,572019281996030039),(1465,1148554810352263352),(1466,9187550532977523703905),(1467,132506990731428),(1468,140204444623032),(1469,136904701411492),(1470,136905037242564),(1472,12282159236),(1473,959367887847833733),(1474,972895731307823254),(1475,1121523314097315975),(1476,139104932995256),(1477,69520245219352135872135336),(1478,136905171460193),(1480,224855966539780),(1481,3468393257657849970692),(1482,9187564032778134601812),(1483,9445872506202488479932),(1484,1148557009912316085),(1485,7969961830873688367239),(1486,563003285842878496),(1487,563012082338471968),(1488,68725651120160),(1489,52232909922324),(1491,137454457340082),(1492,990910679573217413),(1493,68727060832341),(1494,6509740052),(1496,1153061708514443439),(1497,1130507972356915350),(1498,1148550411231920273),(1499,9335137992517187502225),(1500,9445881521099398504670),(1501,9445881514501254799550),(1502,9445881516150522241214),(1503,9335070434673412186245),(1505,1153061708313141438),(1506,1153061708514320574),(1507,2250764011062404882436),(1508,126451958226985),(1509,972895731106570390),(1510,1121518367436087446),(1511,131406002446487),(1512,1148557009912316094),(1513,69823015346208),(1514,972894631594926228),(1515,1076417492459208774),(1516,69827377741879),(1517,1153058409979633880),(1518,140754200355032),(1519,572024230469492791),(1520,1148554809748234456),(1521,9445881507353825247377),(1522,999917878962176135),(1523,1121518367436087431),(1524,628946084066479763374172848263),(1525,1040453574143393927),(1526,1121528813937500375),(1527,1139543212446990500),(1528,572025879736934455),(1529,9445872513350387859624),(1530,12080816263),(1531,77380661420845722727334094),(1532,47832917008437),(1533,47832447057928),(1534,572025878663061559),(1535,986407079945396372),(1536,1130525566757953671),(1537,572025879736934462),(1538,9445881507354093682848),(1539,77380144857966262831538351),(1540,138554573168781),(1541,37783101318059662709833774),(1542,1139534415481462938),(1543,69823015346224),(1544,69822679760918),(1545,69822679785494),(1546,69824827285557),(1547,69825901322327),(1548,1135039063399170237),(1549,999917328870719671),(1550,1121523315305283753),(1551,508967238012370985),(1552,68723033915428),(1553,101717040758837),(1554,121502545084448),(1555,77682819084261787967070377),(1556,12684083232),(1557,56630687752233),(1558,77380661380308926557970608),(1559,69521425955105635693084806),(1560,9335178522162974089397),(1561,120411020517526),(1562,999919528296767638),(1563,9187518980837935972488),(1565,828762948897079304),(1566,1139543211977179324),(1567,57430728687705873198104658),(1568,140204713058524),(1569,1139547611097530552),(1570,9445872513349314060476),(1571,6752310062980899766304),(1572,1139548160517439581),(1573,30829748465705265861550086),(1574,1139533859148005463),(1576,8560307183028324827285),(1577,140202699579596),(1578,1144046262788145329),(1579,1837528577726980174),(1580,9408924972660920205478),(1581,38386715538020300621275180),(1582,1153058409375604949),(1583,140204444541135),(1584,9335137995813507465384),(1585,1035951066040688711),(1586,727940178971584252433408524294),(1587,127006882062505),(1588,4612235519711314026566),(1589,508963389252026455),(1590,1842018980395655174),(1591,563003285440069692),(1593,13429720619805472890917),(1594,119859586490514),(1595,131956831363177),(1596,563017030879158349),(1597,139104396042404),(1598,9445872513898734149806),(1599,1080933737946734654),(1600,1040455772629491847),(1602,563000534513369133),(1603,131957436235919),(1604,29139474219027),(1605,14905541230836494802976),(1606,6509895702),(1607,16949421652082619508206716454617366532),(1608,633893310382759229058416877628),(1610,1022421581367271574),(1611,1139538264241643693),(1612,1148557009375518910),(1613,9335097460669155811461),(1614,490949539357368390),(1615,1842020079101992969),(1616,136903694680233),(1617,1148554810352271544),(1618,1130525566690705558),(1619,77077212323189069018562710),(1620,1148554809748234424),(1621,572025879535558743),(1622,572010484829167671),(1623,29139809861637),(1624,67103316034428391863541798),(1625,8560307180277666848917),(1626,4169459613796068098093),(1627,51682885427219),(1628,1013431426489106636),(1629,1148554810352263394),(1631,508963389251969065),(1632,571987392802971689),(1633,51133398310982),(1634,57180846399558),(1635,116561924366501),(1636,9335137996365679403184),(1637,1139534415213011092),(1638,802219301633189160023335944241),(1639,1837521980522930254),(1640,468430988847120391),(1641,1148557009174143198),(1642,131952670801969),(1645,47832447131668),(1646,121510263562405),(1647,8560307184677793996933),(1648,6912925715),(1649,38085258954455229361668140),(1650,33539064520742),(1651,468430989786751023),(1652,495453140528414807),(1653,47832446959624),(1654,119861063303365),(1656,4021822604766240997454),(1657,54432000286740),(1658,4649011904371877331020),(1659,1148538315932745878),(1660,47832447107091),(1661,563017029335531597),(1663,17114587340),(1664,9482775003198496850098),(1665,1148555359436914863),(1666,1148557009912447198),(1667,309519165997522238921022537734),(1668,9408852905719624155286),(1669,53332421533776),(1670,508963937866604583),(1671,1139534415213011140),(1672,1080962874132307989),(1673,1040455223477985427),(1674,69826371084375),(1675,69826370789398),(1676,38386900045993434027507756),(1677,46733271195701),(1678,140204712927415),(1679,1148557009174143191),(1680,53332622811168),(1681,1139547611097530584),(1682,136903694672041),(1683,9482747966750479745108),(1684,1139547611097129129),(1685,30829305680793252013326340),(1686,1130534363857469606),(1688,139103724478633),(1689,468430992672366599),(1690,118207634522244),(1691,130857387352233),(1692,1623493642813708484612),(1693,17531416839961858464342022),(1694,140204444623064),(1695,508967238012510256),(1696,1819487238497837088),(1697,1787975784867209222),(1698,14227513365),(1699,14161494171),(1700,3542193746401240399948),(1701,67103352950438941372235908),(1702,18135842874295424141901830),(1703,69824827506767),(1704,12685050031),(1705,103366375415977),(1706,8560329705974398238855),(1707,127008022798471),(1708,1783478785128718412),(1709,13503521126143398363185),(1710,77379554490089513927573649),(1711,9408965508355497320620),(1712,3320796782121629925382),(1713,8117526774614708363397),(1714,8707908162163501007045),(1716,117661570228361),(1717,140203907670182),(1718,1071984270166999175),(1719,459421593857802316),(1720,463904850171043881),(1721,4464575966839121977352),(1722,8707908154466382413956),(1723,46732801130504),(1724,9187514498681872752846),(1725,238718270792957957),(1726,463901001746030614),(1727,495453140528062471),(1729,1787996129121157170),(1730,77380661420846272550281435),(1731,47833453936695),(1732,9187491977934352736390),(1733,1139534415213011077),(1734,50583239294995),(1735,68723637919792),(1736,6510067760),(1737,68723033800724),(1738,4685941425713019543593),(1739,50583239565331),(1740,126457864577158),(1741,161082346160172),(1742,68726725238869),(1743,1153061709118447799),(1744,57177826205732),(1745,126457663250599),(1746,70124929224335269256724533),(1747,62128917037097),(1748,69827377856572),(1749,4685981958661636546615),(1750,495453140528382039),(1751,46733808074805),(1752,1148545463831945391),(1753,15436669071),(1754,62126568210473),(1755,1153060609002856636),(1756,218256749363220),(1757,2140070035821533782020),(1758,30575955898485086412284305518407376966),(1759,30238717411347),(1760,68723436593188),(1761,34088820334630),(1762,572024229798330447),(1763,572024229798355023),(1764,77078171666487937311948990),(1765,8302025743299115614368),(1766,68725584339012),(1767,4132561606655657492524),(1768,69826370822199),(1769,2140043011473245519876),(1770,468427692728123400),(1771,277313379838514095941117673481),(1772,8523726907),(1773,66528037494869),(1774,3837206520499544596488),(1775,468400752277356551),(1776,105011749855285),(1777,68726725271643),(1779,15053106176229332729888),(1780,8707908162164105093333),(1781,855784546662424726),(1783,68727060545581),(1784,4169459613797343174701),(1785,508967238012370989),(1786,90715413995573),(1787,436895898468458528),(1788,47832446869511),(1789,1148541614467752086),(1790,12818284576),(1791,4612235519711716900941),(1792,57180980633668),(1793,1013431976379195575),(1794,222109872152620),(1795,563017029469773901),(1796,572019281995743291),(1797,4686035998007800537120),(1798,549710667369923768267649646695),(1799,554003234286264358),(1800,2287666511357753499685),(1801,468430992672546863),(1802,116561924366473),(1803,563017030140862524),(1804,4169432579004164341805),(1805,8892402629995650220201),(1806,616566683636709953929399877798),(1807,47831507435527),(1808,572019281996005463),(1809,508963938873499696),(1810,468412297619251205),(1811,1002769818758124531896023425045),(1813,77379554481079015601078406),(1814,801732003204415542),(1815,441403896880578610),(1816,572025878461669447),(1817,572025877991931983),(1819,1567320846489067599),(1820,1148550411634614455),(1821,77380144848951916751347888),(1822,68725584339004),(1823,5963285945831363350983996258435077),(1824,34088551882759),(1825,9408979025202364735701),(1826,1315075283132653589),(1827,69822142816288),(1828,222656809050118),(1829,9445881440825787473975),(1830,6510313552),(1831,19663732835),(1832,722988416932649641539545645060),(1833,76169005104756330836492342),(1834,8389492795),(1835,8892375605650314879142),(1837,468400752277233669),(1838,29140078370836),(1839,4021858607171692167176),(1840,8302003224201265709204),(1841,7305658333200229924999),(1842,76775645027646455489872070),(1843,140203907670214),(1844,69823546729544850930294916),(1845,8302021240249378291847),(1846,1783487578738401321),(1847,1639378441399410732),(1848,1783494178157273166),(1849,382836208453361669),(1850,68726725247027),(1851,140202833051702),(1852,1035923583082487951),(1853,98966181159044),(1854,77380587633858423040696373),(1855,1157565307067269232),(1857,67625804152854),(1858,468430991934390313),(1859,132506990731460),(1860,224855832305670),(1862,508966138500743209),(1863,633902377325937933076073472041),(1864,4686036006805034360880),(1865,1315111018065862660),(1866,1639371844329504829),(1867,4649011904371877314631),(1868,222105577119788),(1869,69827377356839),(1870,10847144917140509089798),(1871,132506319167657),(1872,132504305901737),(1873,224853684822022),(1874,626467785914823264191076696196),(1875,216057591799814),(1876,10847144930335655264275),(1877,9371765713852779126825),(1878,9372080965826292457557),(1879,68726725247029),(1880,572024230469156911),(1882,68723637968928),(1883,67623992074276),(1884,47832447131680),(1885,127006747828393),(1887,563003285104599072),(1888,68725986926624),(1889,495453140528324615),(1890,27203967257159738794852358),(1891,66526292647977),(1892,490925348289396781),(1893,1819524076835577909),(1894,906210496653181138926179958844),(1895,132506655056079),(1896,69827176136751),(1897,8560307180278472016004),(1898,572019282331631663),(1899,29319956398883712532529156),(1901,616564265785070718620582330505),(1902,56630687997974),(1903,56630687998007),(1904,1121528813534683332),(1905,572024227046481959),(1906,508966138500735024),(1907,76171182117836391183908996),(1908,68723168157732),(1909,563012079989465129),(1910,436896997912920086),(1911,1121514519011033236),(1912,1008928926910283980),(1913,574474002033400409435856822470),(1914,139103322218702),(1915,563009331076177940),(1916,68726724927508),(1917,1476558855),(1918,1076479072627450006),(1919,9297978738109106020405),(1920,7342632904285098229892),(1921,9408915964910768808070),(1922,631424986754742959875395158166),(1923,67103316034376716024881184),(1924,3136216737647807332357),(1925,75566387103578757971460242),(1926,37782363340203724858834988),(1927,8892344070006422151300),(1928,824256600089084054),(1929,64987510905223869570031648),(1930,103909553528885),(1931,100061262872629),(1933,4169450606598088532001),(1934,100063947431989),(1935,255033179546521786635035754500),(1936,572019281995980887),(1937,10773137257317103992836),(1938,2324537475457372700676),(1939,1139547610023633080),(1940,70126220951332925597876375),(1941,72846340961463739788607638),(1942,1085491219885859022),(1943,132506252427473),(1944,8302021240249378316438),(1945,8228184702363708260488),(1946,116561924366471),(1947,7315234848),(1948,10773344424549230477316),(1949,9445854485204156858464),(1950,2535452245765937192140834678652932),(1951,69827176570927),(1952,1144006672785547369),(1953,495453140528185395),(1954,77380661434356521609183406),(1955,591805464999363113123472277638),(1956,4648863265240792793127),(1957,8818399452329718177942),(1958,57177624879140),(1959,46732801286166),(1960,9408979020804653899959),(1961,66523675041828),(1962,1837530227933806636),(1964,77077581330138582339649705),(1965,1013430327178879126),(1966,1044962119425335471),(1967,10773281375254831497220),(1968,999903581216817175),(1969,75264524615086170844102863),(1970,4612231001816760229908),(1971,9445854489602069790888),(1972,77380144848956864553672879),(1973,633898146602654644319360024744),(1974,76775939698111790896029749),(1975,810742502202318983),(1976,122609976647877),(1977,9372062951427111821353),(1978,1139547611097366716),(1979,990910679572979859),(1980,29140346839060),(1981,1040432681274671254),(1982,2250741493062791380996),(1983,572013781216305193),(1984,4685981960860659482665),(1985,2515298598551167526545801852878892),(1986,563003285440143392),(1987,6509895700),(1988,591805464999363113123472277637),(1989,5192928280801130306443336580513799),(1990,1121523308392357929),(1991,1139547611097366589),(1992,131956831232041),(1993,508967237542346793),(1994,1040453574210543748),(1995,62129789739049),(1996,2068956826090948387987620001529860),(1997,468400752277372935),(1998,14905230449475850674213),(1999,9187518981388631425159),(2000,1153061709319774389),(2001,941314451910230057),(2002,1017931177758515355),(2003,16624611785777595736539140),(2004,633900564528076345723970044064),(2005,26642366473),(2006,1148550411634524366),(2007,77380661294731738014687439),(2010,8191322751510859112615),(2011,69825498677327),(2012,69825498415159),(2013,968375087236694163),(2014,34088954470432),(2015,69825498374166),(2016,11953958580309222031364),(2017,77380661375804228358594766),(2018,990910129816895621),(2019,2287671014957112360982),(2020,1153061709319749852),(2021,1121518367771648213),(2022,1148557009375445212),(2023,4685981958661636284454),(2024,1144046262788145343),(2025,14228693133),(2026,30240126607365),(2027,30240126795781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610896 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d620f7cced02f9 0xdec116850f025e 0x154c282817d009e 0x66c0f783f31a6e) (w 0xd8c0b583370096 0xdf45be417d801e 0x694313419b8706 0x114445941ef93da)) (q (w 0x19640e985bd072a 0x2d3c1b882ff0cb6 0x94e15f88850c22 0x1ada157c48b06c5) (w 0xc0431a81d106d6 0xb3e5d08a97060a 0x15cc7438cdd18f5 0xd962f588948687))) (q (q (w 0x18c476683711161 0x18cc2288611110a 0x291c3fb83950c22 0x62e2a8818a86ef) (w 0x9921bec0eb0601 0x19da1c1c2631d3a 0xe1630785e717ae 0x26121ccc3c50b85)) (q (w 0x18c21e5cd5b1212 0x115616082ff035e 0x3314480836b1939 0x11ae2a988a888c3) (w 0x380a00fc517003d 0x12c41eb44c38972 0x139e343881a87af 0x2cea284c6871889)))) (q (q (q (w 0x153c3cb45278186 0x192e1f68e6a8a6f 0x3cc232dc3e71cc1 0x131c7d7466d887e) (w 0x1a662448a448d27 0x329a2eac6790ba9 0xcc477946f7899a 0x1d062a28e848e2f)) (q (w 0x1c423adc53d1339 0x141470e47118a7a 0x16de1bd85b68ebb 0x2be23c8c31f1dd9) (w 0x2c464447978a8a 0x16fe2df8ccc8f37 0xf623cec54b166d 0x15043f043d987ea))) (q (q (w 0xfdc6d28eae8f43 0x30fa40cc2bf060e 0x291c4a182d30192 0x35ba40dc3db0c22) (w 0x3454308881b1c0e 0x206e1ed841f094e 0x177c29881e11149 0x1a0c3108d849093)) (q (w 0x21ee2a187e090cf 0x2922420c69d1081 0x78429848a985ce 0x2482458c5f51256) (w 0x14e42d088671e5e 0x209433948b38d06 0x188425881930332 0xc6c0048363004a))))) (q (q (q (q (w 0x4bc2f283c9079e 0x2db410885771d42 0x209634185391166 0x292404a83f5105e) (w 0xfd441284bf0d06 0x151c3f348b3812a 0x2544598b38928f 0x25b66b785f29167)) (q (w 0x141475d81331da5 0x35846368860930b 0x381c71984a506b6 0x25429c83db1446) (w 0x3543bf821f0bd6 0x1fba4cec1630066 0x1dfa4d7c0d51eda 0x34dc18e85891036))) (q (q (w 0x206e28b80d518ce 0x353c51184a50e05 0x184470385f30e2a 0x267440d87b50e2b) (w 0xf6c30180d5135e 0x58c28b80950a72 0x14e41ed87149037 0x1dfa38ac517012a)) (q (w 0x58c38a899d81aa 0x1e04459881b0436 0xfd44c2876f1166 0x1c5600480950a72) (w 0xd6a40dc54d0f25 0x129412e49af9d12 0x381c01989af08ea 0x206c1ed8e330c22)))) (q (q (q (w 0x97638a809501aa 0x11d44b682231ac1 0x145c12e886107f6 0x38cc3088e070066) (w 0x25406a87151036 0x9c3c1425d87b6 0x206a3c1c54d0f0a 0x2543c180d51eca)) (q (w 0x20f4252835a8f0b 0x1e1463689af8ea2 0x381c719825d0f06 0x2d4c2dc83db0c22) (w 0x1c5440d80330a2e 0x1c547a0809501aa 0x3582019c8b3012a 0x11d44a1896d0132))) (q (q (w 0xf6c43083fb067e 0x250a04cc0951c0e 0x26212ec0d1064a 0x2661ed8e330c22) (w 0x145c04c8e89135d 0x184470383db1c66 0x26612e8b530b72 0xcfc05c80b31081)) (q (w 0x1edc48c86c1063e 0x153404c879512ca 0x25429c83db0832 0x97428280331166) (w 0x22cc2b587ee8133 0x106440d89650f6a 0xcc04a85390a0a 0x15043bc80d50132)))))) (q (q (q (q (q (w 0x6cc44c4033812a 0x18ca04cc2c31b52 0x3a2212ec61308a2 0xcfe07c80f7019e) (w 0x128c584835b1f56 0x1c561dc8df68d83 0x1545368ab91759 0x1c1c1ad833f00ba)) (q (w 0x11dc2388479022e 0x1a9c7448dbe8f07 0x1e1619f805d00aa 0xa6614c829704c5) (w 0x3b841b183350a6d 0x12dc5f247958a0a 0x21063448b969037 0x4f409989731091))) (q (q (w 0x153c7438b770a0a 0x22ce2ad8bec9093 0x3d24a1c28b1839 0x1ef24b2c05b0172) (w 0x1a7a4b6c0d500fe 0x300461749af9746 0x38c24e5c5f706ba 0xe2c4fd49dd871e)) (q (w 0x3a7c0d349e3871a 0x1dfa4fec5fd045a 0x149200fc773003e 0x2df20eec1d503ba) (w 0x16bc4954a1b86fe 0x14fc0a48fce9447 0xd961b28658944b 0x24ba179cf2905e5)))) (q (q (q (w 0x129c6b0492f8292 0x130c3da4a27894a 0x2a4e3408d9e948b 0x216a54ec3391cc9) (w 0x24773485b82c2 0x14147328b1d06ba 0x2bde19c8b1c9573 0x2be631084c50ce5)) (q (w 0xfec1ee83df1ac1 0x89c13f4b1d87fe 0x5246b587e09657 0x3f5c7be4b378282) (w 0x29c466284de9677 0x1bfc3a8832f1ab6 0x1b3c36986d50dba 0x33946ec8ad702aa))) (q (q (w 0x218c45b86eb0536 0x3efc0678b3b035a 0xb6c53f888d1212 0x1b4e28b81171f72) (w 0xf2c35b8c0b18f1 0x184452382b915ae 0x218c48485170da6 0x45c44681ad05b6)) (q (w 0x3e21e5c7791f72 0x3afa369c0f3193e 0x127c24d835b14e2 0x214c1a846d59bce) (w 0x1d1c3a486dd1f56 0x45c4d4459d8b3a 0xc5618a84168dbb 0x1b7a106c2130419))))) (q (q (q (q (w 0x3c3431742139c92 0x214e62f8fac8ea3 0x2cee05580a90c01 0x319a04ec6e10139) (w 0x1372217c4b3085e 0x262435344b38762 0xd6c2b78d9c96a7 0x3cdc6d44b6d8e86)) (q (w 0x26662a6899896ff 0x2e3e0d3892b11f9 0x19da20ec0e50839 0x72a296c43d0a5a) (w 0x15dc70d41cb9fa6 0xb3e16784de972f 0x2e967e68a9f11e5 0x11ec1a88fab1ab1))) (q (q (w 0x2db25d7ca5f0782 0xb643504bc18dc2 0x2fb6110829e97cb 0x28520fec56903f9) (w 0x1040b841c98392 0x307602e8352942b 0x18c261cc0cf1df5 0x30fe1dd85671e36)) (q (w 0x311631881ad0b89 0xe0a627c3611f85 0xb6c5234c6d8446 0x31e653383fc98e3) (w 0x241a641cc990f91 0x5241b2490786da 0x32c5a1436585b6 0x1e7634e879c9913)))) (q (q (q (w 0x2dba649c6171079 0x19ca64cc5050a9e 0x314412c4c9d8c42 0x1a244354c51941e) (w 0x327e013876e90d7 0x3e9a18ac48b0629 0x174c0db4ca78446 0x32f62d0818a8ba7)) (q (w 0x5fa666cf151ee9 0x33c40381db01da 0x22f46be82df0196 0x339c0ef4cd78292) (w 0xb840eb8599029a 0x77e7eb8a6c83af 0x336603f80d50f7d 0x3c7a66ecd2d0ced))) (q (q (w 0x86c40e826503aa 0x33f62608c3499df 0x41a696c4c91835 0xfea083c10b0756) (w 0x12dc454410b9e1a 0x34be6bb87c48757 0x1f12457c8af0ee5 0x1dca6b0c7d10066)) (q (w 0x1ef26b3c7750066 0x9026b7c7c90066 0xb0c6d48d818366 0x367e23c87729b0b) (w 0x36963e380950f75 0x1f1a4b6c96d0f91 0x346c44c4d989a 0x37963088b4e9b7f))))))) (q (q (q (q (q (q (w 0x2dec28783130b0d 0x1926f3c5510a0a 0x4fc6f3490b9216 0x37de689800e9bdb) (w 0x380e2da81a11305 0x34c458d83431025 0x386e1a18bf29637 0x3c3a70ec93f0bc5)) (q (w 0x13c470e4e298062 0x143c09e89829c63 0xd7446585870636 0x14bc0d081690672) (w 0x38ce28288a50a62 0x36240f8804b021d 0x38d61d289ed1fa2 0x1ed24c2c5511309))) (q (q (w 0x205470d4e59934e 0x39ae15b8d1a9cc3 0x1a8c72389c90e99 0xa244fe885a8e9b) (w 0x216e282855115e2 0x9c3b782191841 0x378413e49fd823e 0x27f47cf800f01b6)) (q (w 0x1814286850f0062 0x15442828b750b9e 0x133a4fec0270ede 0xd8c205840312de) (w 0x234c1b980db0636 0x168c28785e50062 0x2dd4013885b0ba6 0xd8a205c5510a0a)))) (q (q (q (w 0x25fc22343f187e2 0xfc4007831906c6 0x102c2bb8575034e 0x2dd42d18af109a2) (w 0x311a1f8c5510a0a 0xfc40b58b870096 0x9c3b78117057e 0x37943c043f193fa)) (q (w 0xfc45be85650817 0x9c3b785051976 0x28cc655877487e3 0x143428788d30f02) (w 0x8bc11681a70aee 0x2bc465d858907e2 0x1dfc2a8850516ea 0x10dc233862687e3))) (q (q (w 0x234c11783ef174e 0x32ac3ba8a3313ca 0x260c01881a30f02 0x2f742e7850d0a1e) (w 0x32ec3bf83f11a4a 0x14145ba8589004e 0x244c3df40318aa2 0x119e18c83f18f0e)) (q (w 0x286a2e9cf8d0f11 0x141466f88e10632 0x3e343df496f8aa2 0x34944b7878713fb) (w 0x9c3b789a70062 0xafc08b83f09437 0xfc6013876f134e 0x311e11e80b11a99))))) (q (q (q (q (w 0x5f40888bf517fd 0x3c5c380470096 0x349450d83f1099e 0x197c3338665004e) (w 0x317c2a8850516ea 0x13440188bdd0d22 0x133c4b7800e87e3 0x3e343c946678a0a)) (q (w 0x34941f887e70f27 0x20644da43f18062 0x35e06b87a29437 0x14a43108c5f0409) (w 0x68c0d08505099e 0x3272102c0271bda 0xbbc41b84c50c0a 0x12c4f6802f0f47))) (q (q (w 0x3c0b58b87066a 0x111c6f681a1040a 0x2dd4268802701ae 0xfc401885510a0a) (w 0x2ffe2c38982805f 0x13c33480730879 0x1804773835d0b6a 0x3c11783ef113e)) (q (w 0xbc2208a3313ca 0xc42a8850516ea 0x1814339402f87e2 0x10ac213804f84fa) (w 0x2e3c49582e70bfe 0x109e2a885051b62 0x19a63f389a70f7d 0x227e10389410f25)))) (q (q (q (w 0x31540f880890cd2 0x2dd422084270b6a 0xd74444819b07e2 0xc4282855109a2) (w 0x4d40118b7d0b06 0x1dbc017831716f6 0x4d444f4cab804e 0xc5c013876f16f6)) (q (w 0x9a43b3489f805e 0x4d444f87e70f1e 0xc5c013876f16f6 0x13a134c02f0062) (w 0x23c0448103020a 0xb9c51b85ff04d2 0x39940b38b8f1256 0x8c65583390a66))) (q (q (w 0x2df45bd8583026a 0xd740cd83171112 0xc426885510a0a 0x13e017800907e2) (w 0x111c3d183ed0a59 0x131404786210206 0x22241b185b505de 0x14145ba84d1075a)) (q (w 0xe841ea41038aa2 0x4140818088820b 0x13442a8850516ea 0xafc4d384668207) (w 0x238433481170f26 0x232c4698025186e 0xc42a88505009e 0x1dbc01780090016)))))) (q (q (q (q (q (w 0x36c45c7402f804e 0x35c21786f48063 0xa240b08d2518ce 0x1bd2027c5510a0a) (w 0x10ac7bd40d796c6 0x2744082c637174e 0x28cc4f388d30a1e 0x2c26889ff088e)) (q (w 0xbc02780271d4a 0x4120cdc5050aa2 0x3ed40cd8b7d0b02 0x14cc732835d0752) (w 0x27fc4f3844701ae 0x15442828b7509a2 0x172206bc04f005e 0x40e08182070782))) (q (q (w 0x15940148023146e 0x2dd42c48b7d16f6 0xbc02780271d4a 0x40a082c5050aa2) (w 0x143c4e88565042e 0x41446980250056 0xea421e8ea507de 0x59c139835d1dfa)) (q (w 0x2dd42c485331cca 0x35c013804f005e 0xae2a885051466 0x10b4088846312c1) (w 0x24141368c330c0a 0x7c44c1857f06c6 0x2d8c4f68fd10342 0x14145ba802b0662)))) (q (q (q (w 0x9c027802f0aa2 0x3e340bd402b81ae 0x16040df8b0e81af 0xac418842713a2) (w 0x1544282804f01ae 0x18ec3c7402b805e 0x35e013876f009e 0x1efa081c2731df9)) (q (w 0xae3b8802b01ae 0x3a06bc04f0ba5 0x18dc32084cf19be 0x1c5c2da81a11306) (w 0x11044928a3307ce 0x14142a88027009e 0x3fc06b87ca820b 0x41206bc027005e))) (q (q (w 0x2dd401580d71c86 0x1dc401785510a0a 0x1a146948e608057 0xae3b8802f0056) (w 0x9c6948c611ee9 0x8bc1f78ba6805f 0x15442828a3311a6 0x41642d8d2481af)) (q (w 0x1e1c3df872f0ec1 0xd740048a9c8337 0x2dec46581c3027e 0x6fe2a8850516fa) (w 0x364a103c54b1085 0x9a63b787bf1a22 0x9b615f80bb0481 0xb43bf820704d1))))) (q (q (q (q (w 0x2dec08f81c3027e 0x1e1a103c02716fa 0x1dbc3bf820704da 0x70c09f802d023e) (w 0x81e5bd802716fa 0x9a634384431325 0x224136c5190ec9 0x9a43dd88890176)) (q (w 0x69c7ae89f303e2 0xd8c30e83ed11fa 0xa43b785050afe 0x70c09f8023005a) (w 0x15445bd802716fa 0x10cc14142698662 0x9a410343d58bfe 0x1994139843a840f))) (q (q (w 0x14cc2138bdd13fe 0x9a628285510a5e 0x1eec3b280bb00c1 0x27fa030c4430f16) (w 0xeb404480610206 0x28dc1348e651666 0x81c299852f02ce 0x70c09f802d0046)) (q (w 0x14145be8b7b0052 0xa62a880270ede 0x1864828f5b0d21 0x9b2081c31706c5) (w 0x1a1c3dd80bb1e66 0x6dc4c181a30c4e 0x2c941f7837b0c02 0x3c18d806d12e6)))) (q (q (q (w 0x1846768fd30206 0x28cc5ee89ff04d6 0x39401480270ede 0x14bc1988b4d0a62) (w 0x1e2a030c5050aa2 0x504030844312be 0x1862a885050a62 0xd3c18e893d0a65)) (q (w 0x1f5410180670a96 0x154428284430f16 0x29d432f89ec836f 0x143c4c180d70342) (w 0x2f7401385510a0a 0xdec619836281af 0x1840db8efd01ae 0xac014830701ca))) (q (q (w 0x2ac08840298ee2 0xea41d686670c02 0x14a45c3826b04de 0x68c4f6875d0b6a) (w 0x1a1c5ff80618342 0x9c2a889ff0a0a 0x3fc34840d797ba 0xdec06b41b78f8e)) (q (w 0x35c030898281af 0x2f7428281b70d0e 0x186013855113fe 0x2f7403086810eed) (w 0x9cc5e789da80c3 0x6fa030c9ff00c2 0x25bc1af83f30062 0x2c2a885051196)))))))) (q (q (q (q (q (q (q (w 0x9c5be81c3027e 0x1a1c3e3403196f6 0x2c77340d781fe 0x189c300866707e6) (w 0xd741b08bff0346 0x2d340b5826b0672 0xc403085310a5e 0x14145ee89ff01ae)) (q (w 0x43a018c0270aa2 0x9dc13a89e709e6 0x189c300806184d6 0x2ffc00581a307e6) (w 0xd841d383a30636 0x11146c481bf06ba 0x14c40b5852f004e 0x2e9a06bc5050aa2))) (q (q (w 0x35c3bb41b792f2 0xe946c440d78062 0xfcc0308ba6840f 0x3b9c0d1800b0a52) (w 0xd841d483ad17fe 0x14cc732816706ba 0x111401385510a0a 0x260c1bd8bfe80c3)) (q (w 0x6fc03089ed0342 0x18601385510a0a 0x260c5ff837b037d 0x154428289ed0342) (w 0x1eec201860084d3 0xc1c0d1852b0a52 0x9ac1ae88cb17fe 0x9a42998e6502ce)))) (q (q (q (w 0x35c03086911e76 0xc42a885050a2e 0x3a030c0270ede 0x1eec18988e1040a) (w 0x154428283070a56 0x171206bc0270ede 0x35c5be85650a96 0x1e2c1018589170e)) (q (w 0x2419c41678faa 0x2df45bd81c3027e 0x33b20e1cc5f004e 0x35c223804b0f46) (w 0xc40b38b630386 0x14140308b4d18be 0xd7c0be40d78aa2 0x81c00680091dce))) (q (q (w 0x15442828b4d18be 0x12c464e4167888a 0x19c2a5817e8387 0x1efc6888860840b) (w 0x8142958786840f 0xc1c08f82070ede 0x24ac2c1850d0a1e 0x12fc34084450ce6)) (q (w 0x50413781c306c6 0x32a434081670a66 0x18462f8db101ae 0xa401885510a0a) (w 0x1863b880270056 0x160c6d8892b1525 0xc1c5be88cb037e 0xafc22287b91b5e))))) (q (q (q (q (w 0x154428280610f8e 0xa401880270ede 0xc6015877f0ee2 0x1f1a030c72f0ec9) (w 0x3fc3ba40d781aa 0x1dc401380290062 0x2fcc6f4802e8053 0x1414342857312fa)) (q (w 0x11143bb402f8aa2 0x3fe31284688063 0x2df42b2840b0edd 0x1dfc2828cbb004e) (w 0x38a47b54167805e 0x17447d441bf8a1e 0x1a2c22184e509e2 0xd8c13780fe8387))) (q (q (w 0x38ac16683a90a66 0x154428284fb1f52 0x44207fc009004e 0x168c1d3853104e6) (w 0x189415681030a6e 0x8162828fa50aa2 0x9bc1b08d8913b5 0x8145d382b307e6)) (q (w 0xbc07f84e3059a 0x24005822d13ae 0x3e940e185750636 0x1a2c0df8577034e) (w 0x110c2a88af1004e 0x117c5d340ff8a0a 0x3fc24b81c38c4a 0x15dc2ba81a7045a)))) (q (q (q (w 0x2bc4013868b037e 0x1ddc01785050aa2 0x1dda013c03102ce 0x1dc4014802716b6) (w 0x41402740278056 0x2d4a013c771004e 0x1d2a014c0b70162 0x17ec794402b960e)) (q (w 0xcc425a89df0876 0x13e0718438805f 0x1b4a07fc2c10dc1 0x11cc1d8835b0052) (w 0xa626d84dd1a42 0x3b47d587910e0d 0x32454a41058162 0x14d20b3c3c1163e))) (q (q (w 0x1ada0dfc5a30662 0x1a1470d420595ca 0x9a63438606840f 0x9ae11580c104ad) (w 0x9b6033811717f5 0x143a137c49b14e5 0x110420742738b9e 0x3064628427587ce)) (q (w 0x14142878b7b0626 0x45c0698c8e84ef 0x5cc05b80b10436 0x34c5d68517004e) (w 0x4cc13b42ad804e 0xace14589430ab2 0x3ad2166c56d0c69 0x2dcc15943a785aa)))))) (q (q (q (q (q (w 0x111c2ac87330516 0x134420c876f1286 0x2612156c781055a 0xace2ac8505119a) (w 0x22821f8c4cb1f29 0x102e23c82bf1436 0x130448282a917a1 0x187c1188ba6881f)) (q (w 0x69c1008530884f 0x50458c4201932e 0x10ae60989030192 0x96c70e84e51f51) (w 0x279c2a88505004e 0x35c3dd442f97ba 0x98c653826681af 0x6842da88a48873))) (q (q (w 0x118e2d68bba88bf 0xd320bac21b02e9 0xafc0ba432f865e 0xd361618f3c82eb) (w 0xb6c0ba44678476 0x16bc4758d0088d3 0x131649d8b7a892f 0x9c65d84690f01)) (q (w 0x139633c8fc888d3 0x13c603d82f10219 0x14a616d8cd50605 0x3ddc00780c31065) (w 0x18dc2e786908a57 0x9346808ba70a1e 0x18343038411048e 0x33b43ca45358a0a)))) (q (q (q (w 0x101c28545378b46 0x9345bd450b8bfe 0x142c327456d882e 0x5640d38691058e) (w 0x15b420383130146 0x17dc2ff83e90a6e 0x1e644ed81690a6a 0x154430686070a0a)) (q (w 0x33b42b641698a56 0x5a419a83e913fe 0x14d4298450b8a56 0x13428585050aa2) (w 0x379a0b4c52b02d2 0xfa40d08411049a 0xcd40268ced0eba 0x2d6c7bb850513d6))) (q (q (w 0x154413489ff0ada 0x91c0db8de68a17 0x6de4ff8411049a 0x28c10b80790a51) (w 0x44c0db85ff080e 0xd8464083a109ee 0x142c732879917d2 0x282c1348be10f02)) (q (w 0x27ac4ff856d0626 0x3ddc01385050aa2 0x1dbc0b48b5b1286 0x2e9c0d28b2280f3) (w 0x3c7a3822b114a 0x1544282802704b6 0x35b419a82f282d3 0x101467689df02d2))))) (q (q (q (q (w 0x14142a8896f1196 0x9c12d868109da 0x122c2428b5b1286 0x6ec03a4169891a) (w 0x2f72043c08d010e 0x5a63bb808d82d2 0x143c2028245174d 0x141431c864116fa)) (q (w 0x3ae43e541b78aa2 0x6ee08b80271f1a 0xf9c007822b174d 0x199432f81bb17ce) (w 0x2343488169171a 0x5a65ee81b712de 0x5a43c58a5f0f1d 0x5a64a1808d08de))) (q (q (w 0x1940d382450385 0x15542d285cf16ee 0x1dda0dbcc990a0a 0x12540db81bb971a) (w 0x27fc0b4897d17b6 0x1e63b78079011a 0x14147198f891dcd 0x1dfc5d58776811b)) (q (w 0x5a47c687ba82d3 0x1dbc4a180790eda 0x1f5413687ca82d3 0x250c3b6802702d2) (w 0x3e343e541698ede 0x6dc06a89fc836f 0x1e43b6816901ae 0x1bba06bc76f1286)))) (q (q (q (w 0x9c12d8e330b12 0x250c03c877f0c22 0x35c5f0878104d2 0x10ea06bc5510ede) (w 0x40c5bd41699e52 0x33f45928103827a 0x45c07b41b798be 0x1e2c03087d48387)) (q (w 0x2bf4030c9cd0386 0x30240de8307004a 0x8ac2878b7b001e 0x10cc24b8d010272) (w 0x5a40db83370192 0x317c5a688890cca 0x9c12d89430d02 0x22920dbc5050c0e))) (q (q (w 0xfbc5d3888303de 0x40c0078d4b0456 0x96c01786071eb6 0x141450b8943004e) (w 0x189c0d288a48387 0x8ac1af8ba703de 0x2ae4282800f1dce 0x161a123c02704b6)) (q (w 0x40c287835f08be 0x70c2198247027a 0x1a4455c802f142e 0x9c12d8505036e) (w 0x154403c86071286 0x1972017c0d70ede 0x2a5406588630d82 0x1efc38a811705b6))))))) (q (q (q (q (q (q (w 0x2e3408b8f8d0b12 0x20c43c0802700f2 0x1a7a081c551005e 0x40c3bb41b78c2e) (w 0x154401786070d0e 0x22406480608207 0xc1c7e98025186a 0x2c4c5df8c5503e2)) (q (w 0x326c19889ed16f6 0x12647ca8169027a 0x1e2c5c685890cba 0x9c12d82db0206) (w 0x20c43c0850501ae 0x1544303802f0d0e 0xbe3b7894300f2 0x9a030c58918e1))) (q (q (w 0x2f6c33f878114b2 0x1ddc017897d0efe 0x9a017c02f16b6 0x141465d878100c2) (w 0x96c718842e80c3 0x1a2c2a88505004e 0xa2c70d877f00c2 0x111c3b789d70d16)) (q (w 0x14142624061805e 0x7bc55c40798aa2 0x4e41228ba71446 0x2341af83f300f2) (w 0x14141458f47001a 0x236013825b0aa2 0x15fc24782490ca1 0x16c457d40d791da)))) (q (q (q (w 0x3c2a081ca890c9a 0x92408184870c7a 0xc6c5bd8b7d048a 0x240468c9701ae) (w 0x9c12d8f47001a 0x23614585510a0a 0x18f45d380ab0219 0x28c418140ab89d2)) (q (w 0x44c16d80750112 0x2df40558fa880eb 0x1b418d822b00ea 0x5ec49f818b001e) (w 0x7ac0f480d7192e 0xe8c1ce88a50a62 0x1e642828d6d1b12 0x111c302808d1c66))) (q (q (w 0x96c2a8828b005e 0x1d8a03ac76f004e 0x66c06a87cb0e5e 0xc1c7e980250112) (w 0xe7403a813d16f6 0x24fc0bd8d8903d6 0x1e646b688a50a62 0xa2c302808d1c66)) (q (w 0x14143b7802704b6 0x1d601784470aa2 0xacc55c8e351c65 0x32a434384f309c2) (w 0x111c030807513ce 0xbc3b7802704b6 0x110c3bb40618aa2 0x230a030c061005e))))) (q (q (q (q (w 0x391c53f8ac9155e 0x18203ac2db1586 0x233a018c02f0062 0x9cc5c640618a0a) (w 0x217c01885050266 0xc2046c5590ede 0x2ae01380d3191a 0x1db206bcfab01ed)) (q (w 0x31c43e740ab8156 0x1f2c42988150f02 0x1e245c68f8d0b12 0xbc01384470156) (w 0x1dfa055c03109a2 0x32f43bd410398e2 0x162401381030f02 0x40e0188f8d171a))) (q (q (w 0x110408182070ef5 0xc40558f8d005e 0x23604680ab8eda 0x14140308c27088d) (w 0xc4268802f0d22 0x15643b7885f0516 0xaca018c08d0156 0xa2c017813304ee)) (q (w 0xc439985590ede 0x1dbc0558559011a 0xc62c88c0a805f 0x2a3c326845d06c5) (w 0x3d82030c61b0cf2 0x86c45e826505a6 0x209c3a98fc8811b 0x36fc11940ab8d0e)))) (q (q (q (w 0x19345d38e650546 0xd8c30e846516ba 0x96c2718fa90752 0x1a1c2a88505004e) (w 0xbc11a84470156 0x11c7e881108207 0x39946c4804b1ada 0xd8c30e8b5d1676)) (q (w 0x1544282802704b6 0xbc11a84470156 0x39f401340478206 0xbc11a80530f72) (w 0x14c40ae828c8157 0x2ac30f81a70b62 0x279c013825b008e 0x1544282868715c2))) (q (q (w 0x11e0178235088e 0x194418382b510dd 0x2ec023857f16fa 0xbc11a80530f72) (w 0x2df2023c4470d0e 0x2ae2a885051aca 0x14c3dc8df5004d 0x41a081c02f046a)) (q (w 0x3a45d382330552 0xc6c005800907e6 0x18f459d810316f6 0x123c2748ef50156) (w 0x96c2238047090e 0x14140178235004e 0x61c7b7816c808f 0x16c44f380e993b6)))))) (q (q (q (q (q (w 0xd8c2c08641074a 0x12242488b7d16f6 0x2e34013825b0812 0x14c02384450f8e) (w 0x3a2081c02f046a 0x9c12d83a50b62 0x2bda074c02f046a 0x41e282800908d6)) (q (w 0x1842bf82a302b1 0x69c2da88271f92 0x4362a8850515c2 0x4f61f4861d174d) (w 0x6940acc2331216 0x61c187800d021a 0x2b840748107027e 0x8d4013825b13ce))) (q (q (w 0x3a62a88505005e 0x315473281ed032d 0xfac21341078b6a 0x4360d38163001e) (w 0x41c1d285b113b6 0x3e343c48d31026a 0x141407486050cf2 0x20543e58b8d0aa2)) (q (w 0x14c02384450f8e 0x3a6081802f046a 0x69c0a082b10119 0xe941d685b113b6) (w 0x1f1c5c680270752 0xbc11a8053088a 0x100c282855113a2 0x23602380e916f6)))) (q (q (q (w 0xbc11a80530ba5 0xa8c03085b4820f 0x3b6c1004061834a 0x21a40838061132e) (w 0x2341b1813d0152 0x1e45bd89d10806 0x20543e5810301d2 0x11c22287c7171a)) (q (w 0x9c12d85050aa2 0x11e017823500a6 0x10b42c0899713b5 0xd7c43480ab1d4a) (w 0x154428280470882 0x8cc00580a90bfe 0x9c12d802f046a 0x7c421681108017))) (q (q (w 0x209c2da8fd11cca 0x29400583630afe 0x8d412d80a90466 0x14140238027005e) (w 0x1bba005cb8d0aa2 0x39942148ba70c1e 0xd8c2bf88270f02 0x1624013800b120a)) (q (w 0x11c2a88505171a 0x1fcc0678b1c8017 0x297c3df4061822e 0x45c26d84a300c2) (w 0x9c6988f590f02 0x22bc23785510a0a 0x110401782350016 0x19047014061808e))))) (q (q (q (q (w 0x96c1468f6710ba 0x14140178235004e 0x2e3400580610aa2 0x1a1458d8e1a8017) (w 0x1dda030c0470882 0x11c22180610016 0x16d420783628017 0x96c4c188a50afe)) (q (w 0x14140178235004e 0x2360d281a30aa2 0x110c20785b50375 0x18400581a50a0a) (w 0xfbc21340a5808e 0xd8c03c8135001e 0x2c0468d57014a 0x276a005c061008e))) (q (q (w 0x26540138781121e 0xbc02384410886 0x2f74005c00b18be 0x3c7348cec808f) (w 0x340ac406184ea 0x39942da8339034a 0x43419e40798a0a 0x9c12d80790b62)) (q (w 0x2c4be802f046a 0x11ac69885510a0a 0x355c479806080f3 0x11ac03c83e70e2e) (w 0x15444ff8b8d051a 0x29ac02386790a0a 0xbc11a802704b6 0x12647ca40618016)))) (q (q (q (w 0x31540398a5b0cba 0x25f402987b91cca 0x8d412d828d0a0a 0x9c16d89ff005e) (w 0x2e342c488310f02 0x2c2a882690f76 0xea4215407380c2 0x1e045c680730662)) (q (w 0x154413488310f76 0x14c01380610f72 0x186005802f046a 0xcf2039c29d1205) (w 0x145c0a0829d039a 0x1fcc15b80cf117a 0x45c16d89910ffe 0x20c43c0828d02e6))) (q (q (w 0x96c282855113fe 0x25f411a80270436 0x18401780bb0016 0x2e02386870eee) (w 0x11e10d846704c9 0xba030c00b0efd 0x9d203cc061134e 0x33b41b1806506fe)) (q (w 0x11ac38b800f1cd2 0x1544282844107ce 0x23603c87731aae 0x1e1c7c684690cd1) (w 0x1544046828d12b2 0xbc11a825b0a0a 0x1e4030800b004e 0x141450b8df680c3))))))))) (q (q (q (q (q (q (q (q (w 0x143a03cc5510886 0xafc03c813511aa 0x1e043088505005e 0x27fc14685510b66) (w 0x1843bf87770886 0xbc11a802704b6 0x2f4a030c7750016 0x21d466d4079857e)) (q (w 0x34c13281430db6 0xb545fc408d8436 0x9c10d8b01011a 0x1db2046c02f00c2) (w 0x2342a88923055a 0x1dca046c061004e 0x1ddc2a8868118ba 0xafc60a88010f02))) (q (q (w 0x1840178027011a 0x18c2005c00b0efe 0x1b6a013c2c31d92 0x86c580891110ea) (w 0x186145876e805f 0x17142e683690b1d 0xfbc06e8436811b 0x2ae16a8be4814b)) (q (w 0x313a074c55b18b9 0x172a081c00b0962 0x3dc47e541079536 0x23cc6768274821b) (w 0x200c1d288be827b 0xc644c5413f898e 0x5a6532876e82b3 0x5ee02e80b701e9)))) (q (q (q (w 0x5460a681510425 0x378a0c3cb7f1c09 0x12aa0c5c6e11eaa 0xf3c435419784ba) (w 0x16a460386708337 0x70e2658b048377 0x22820f7c49f0965 0x273c3b741f1857e)) (q (w 0xd842608b4a8403 0x84e06e8878840f 0x3da115c22b0edd 0x106a082c0f3020a) (w 0xc0418281d1102e 0x91623984da8467 0x1dba123c67f1789 0xbbc57c424d90e2))) (q (q (w 0x41e2c9810684db 0x198c15d821d188d 0x150432a42738c22 0x6cc51642778646) (w 0x2d3c0d58eb68517 0xa3615e8f37060a 0xa8e48383bb06a5 0x1dba09bc1370edd)) (q (w 0x9443b7412b8256 0x95612a876e84a3 0x1dba154c7f50edd 0x95c3b74287850e) (w 0x96612c876e84af 0x1dba062c2350189 0x92c3b740c18182 0x30e061876e8497))))) (q (q (q (q (w 0x1dba098c1310edd 0x89c3b74285850a 0x90e121876e844f 0x1dba114c2290edd) (w 0x4cc3b742ad858e 0x4e609c876e8267 0xa3a149c2350525 0x9243b7428f846a)) (q (w 0xac6164876e8493 0x1dba159c9810edd 0x23ec3b742c7937e 0xbce4d0876e8593) (w 0x1dba054c2350151 0x22b43b7430f923a 0xdfe468876e866b 0x1dba1d0ca390edd))) (q (q (w 0x246c3b743a39452 0xeb6507876e8753 0x1dba1f5ca130edd 0x2b7c3b743ef94ba) (w 0x100e552876e87e7 0x1dba202c8510edd 0x2c9c3b74407947e 0x103e618876e8813)) (q (w 0x1dba20dc8e50edd 0x358c3b7442794aa 0x10ae11a8d508853 0x1dba216cdeb0edd) (w 0x3f43b7442f9ca6 0x10ce44d876e81fb 0x1dba22ecd530edd 0x2e643b7445f9f42)))) (q (q (q (w 0x14e11a805288cb 0x1dba165c2350595 0x149c3b744679876 0x11ae2ea876e88d3) (w 0x1dba248c2351cf5 0x28c3b7449793d6 0x12ae5b7876e8147 0x2fd2050c0a10edd)) (q (w 0x2e0c3b74235846a 0x12ce424876e8963 0x1dba262cb2b0edd 0x9ac3b744c798a2) (w 0x138664c876e84d7 0x2702271ccb30edd 0x1ef2276c017002a 0x1a7a27bc7c10016))) (q (q (w 0x184432c87f7072a 0x278c4ee83508a17 0x14a653680f48a4f 0x14ae05e8f090481) (w 0x1e2229ac1210481 0x144c2a9811f1ea6 0x1f24189850500ca 0x27ec50685650b7a)) (q (w 0x1f2a032c3631b52 0xb7c4034513923e 0x17941b9851485bf 0x2dc6bd43738aea) (w 0x154612e8c0a8a6f 0x154e27b80d50f91 0x155631182290c01 0x156621f83e71121)))))) (q (q (q (q (q (w 0x3fa2b6c3eb0a21 0x3e6c35140ff8572 0x366c74945a39076 0x62c4f745b18ad2) (w 0x98c28e822108c2 0x1fdc523859904ce 0x974678418b8a82 0x291a2d9c8851b52)) (q (w 0x15cc42045b598b6 0x1a7469087068b93 0x1f3a2e8c0b701d6 0x174e3e187d9148a) (w 0x343c5e58f5b19d9 0x1df22eac3e7087e 0x48472f46059ace 0x187637687428c1b))) (q (q (w 0x1e3428d82bd0539 0x2d3c1b8856e8a37 0x1ada312c2bf0c66 0x11e475746279582) (w 0x18f605587248c6f 0x17764ba81e30bb9 0x24d227ec9b109f9 0x4e428a46418096)) (q (w 0x72404446558aee 0x19147b4837e8113 0xca44cf841e8393 0x11aa20fc49f0b1a) (w 0x61c180446b850e 0x1f40108380830f 0x19163418bbc8703 0x189a32fc0390d4d)))) (q (q (q (w 0x11ec23981af1586 0x2d3c08b8ed1060a 0x6be30882bf110a 0x4f2239c49d0489) (w 0x6cc2e2413d827e 0x4fe15e81ff0476 0xb1a313c03f1a75 0xe8c1bf81a70272)) (q (w 0xadc40f42c7850e 0x17140da82fe8ccb 0x3c34575466783fe 0x2ec28c46918d6e) (w 0x2ec4748dae8d83 0x3eac07c46d3857e 0x36a42b486908ddb 0x1c5e1c58b6c8deb))) (q (q (w 0x170a392c3c115a1 0x47c4e0472f8766 0x2ec286850f060e 0x2784325833a8e67) (w 0x3434707464b8886 0xc02083c58b020e 0x272c4c347539f7a 0x1d762fb843509ea)) (q (w 0x1d9654d81cf1c1d 0x1d9e1c58df11c45 0x192e00583610c95 0x291a3b7cfab06a1) (w 0x381436f87878b32 0x13640fc8e228f13 0x1b643a183b10ade 0x49c36186cb0d42))))) (q (q (q (q (w 0x8942368eaf0a72 0x17a430986150816 0x7c405e82bf1c2e 0x11b42f58c8488db) (w 0x2d22236c2bf1c2e 0x95a26cc3ff06ce 0xf04374456f91ee 0x2c741c383628dd3)) (q (w 0xe1e237848f090e 0x215a3c5c54d1f35 0x12f46ae478f891e 0x27c1c080c68f27) (w 0x31e2d186de813f 0x19321c0c07f014d 0x168e30d8f450856 0xb861708ee31179))) (q (q (w 0x3a326ccaf0e99 0x1d363b6806b00d2 0x1e563ea89410fcd 0x37fc6ec82dd1a31) (w 0x25742c58c03141a 0x1c3c37c47998c22 0x129c1c946f98e0e 0x3c421c9c9e30b2e)) (q (w 0x1d420b2c0e702ca 0x34dc3b647519caa 0x1fd643b86328f47 0x207a22ec45d0ed9) (w 0xfde15c8a9707ee 0x383c6a1803f0a3d 0x18cc45086db0bce 0x8ea3ffc2bf152e)))) (q (q (q (w 0x350c093832b1e86 0x10da195c6c7017a 0x2d6425b82711022 0x2c82401c6810886) (w 0x2d6440182711dfa 0x197a138c00b0886 0x4e1a9834b0026 0x198232fc2db04a5)) (q (w 0x1dd43c085550862 0x32c06786968863 0x35dc01b83829007 0x1b0c366880312a6) (w 0x367c3bf40379ebe 0x14c478185328707 0x1b3610d80368a67 0xb6c403c1171851))) (q (q (w 0x20ce01e86b4902b 0x9267ba82491711 0x124a099c1330ed9 0x14d21aec35d06c2) (w 0x1c0c1818e051916 0x11dc2388c1f076a 0x162c08b82030a7e 0x3c9c05343618176)) (q (w 0x101c4718200876b 0x3fc54d8aee9083 0x11cc381835b030e 0x4663088119162a) (w 0x2f020c3c1990ed9 0x32843b6419999f6 0x210e2a4809488e7 0x21262c583231b79))))))) (q (q (q (q (q (q (w 0x252428c5430129 0x1fd4488453b8a76 0x157e2af876c8feb 0x21920cac1950ed9) (w 0x14bc298831d0282 0xa5c56c485381a6 0x216e1ca8ae690af 0xdac0db485f8dde)) (q (w 0x3b5468686591b22 0xfc69d81d503f2 0xdac1e24861871e 0x21ae00587c890cb) (w 0x21c623a847d0a15 0x89c0b489511715 0x21de03d8e7890eb 0x12fc177810f085a))) (q (q (w 0x89c12d84591c5a 0x45c3bb86530226 0x2d1c2138216885b 0x1a042758c870c0a) (w 0x69c52986610d06 0x4045974217897e 0x1814245848506c6 0x4de0d1813705e6)) (q (w 0x68e0d289f709e1 0x2bc20288210ee5 0x11bc0d18217026e 0x3c3ba82ef097e) (w 0x32a45988874826f 0x1dd43b98605050e 0x287c1ec80f48347 0x109c3b6853f00ce)))) (q (q (q (w 0x2ed43bd81a30186 0x1dd40078011026e 0x347407280e101b6 0x1ddc22c877905de) (w 0x44c08b842d0192 0x5ba0d1cc9f026f 0x21541594217993e 0x12f41b180710116)) (q (w 0x3840068c750212 0x1c603b82e50136 0xd7c043804104fd 0x384004822700e2) (w 0x307c430404180ee 0x27e44ab865d1bb2 0x1dec59c858b0e22 0x22a038c3af07a6))) (q (q (w 0x1c402081b9038a 0x11643c0877900ee 0xb4c59f811304b6 0x28740d1809b0352) (w 0x1de2020c0e1044e 0x1a2c3bf878118fe 0xb2451e89d51e4e 0x68c16980410efa)) (q (w 0x3841138a1d167e 0xea2020c0e10552 0x36c6b3800f080a 0x2cfc11382a901ca) (w 0x1fc6b340878082 0x4e4159408b8eea 0x2e5c3bd41b986fe 0x83c3bc80711806))))) (q (q (q (q (w 0x291c2c4821701fa 0x96c26281b90efe 0x26c0d482eb05a6 0x22c202833481fb) (w 0x39407e41b99ace 0x11643c080870372 0x10459f81a3044e 0x23c1e9877a810f)) (q (w 0x78c601806f0042 0x2544169809b0866 0x1de4113816910ea 0x9fc1d1816e8043) (w 0x843bf40fd844e 0x2c07e88e30016 0x328422287728043 0x17643bd853d04f2))) (q (q (w 0x1de43ba83b50042 0x349407e40218016 0x1e0401080e50886 0x21c3be800b08b2) (w 0x68c0898b3f0082 0xb7417b85508043 0x300c4e98a2d1bb2 0x3a4464f87790b16)) (q (w 0xa143b685490406 0x1df40d187810c22 0x373a020c021050e 0xbe416b8da10366) (w 0x38f4768847d0a16 0x10643088da9110a 0x3f61ab84a8810f 0x16642cb87511b9e)))) (q (q (q (w 0x1e2432c87f70e5a 0x21c15c82c105ee 0x21e2a184190c22 0x21c0dccc9f0ef1) (w 0x1db426187730082 0x1e0459f8117050a 0x84143877d0346 0x165c52185b28083)) (q (w 0x184432c87f70b32 0xbdc6618884810f 0x11841c980870df2 0x6e42a187990646) (w 0x1db402087750066 0x45459f8117050a 0xa1c3be81a30f02 0x21dc08740418042))) (q (q (w 0x138a043c0e50506 0x2edc20785f50ac6 0x130c25c8287050a 0x716113809b0142) (w 0xd8c03e809f0211 0x2840e2848f090e 0x21c04d84c301ca 0x1c411382850972)) (q (w 0x21c169809b0352 0x44c113825b0a2e 0x22c25c8459050a 0x1e0459f80410efe) (w 0x84143877d0346 0x16ec52340218372 0x324423782f71202 0x10608983af09f6)))))) (q (q (q (q (q (w 0x1e3a038cc9f0fa5 0x7e41cc40878d12 0x20ac15b8e23072a 0x137440b89170056) (w 0x2ec04a83c1022e 0x293c327408b8a8e 0x42634180e8813f 0x15ba0d1c25d0489)) (q (w 0x6e623c8c6f056a 0x1052062c0c50825 0x27220e2c0af11e6 0x10143b942179682) (w 0x40e340810284f3 0x2d9a13fc96d0aa5 0x2c6bc42a98016 0x7e4ce801e85d7))) (q (q (w 0x1e4a19ace0b1339 0x2d5c1da43578236 0xe660058bf686bf 0xeaa1d4ce071339) (w 0x2c56643ab8d06 0xf6633e845e876b 0x3722207c1d30ec9 0x164c01844138016)) (q (w 0x109e3088ed08063 0x722216c67b0bb9 0xca41c941c98c8e 0xe4e2b385be8653) (w 0x1db2219c0b909d9 0x83c3b6445f8ac2 0x846108876c841f 0x1db2096c12d0ed9)))) (q (q (q (w 0x15743b6412b8256 0x121e2ab876c890b 0x1db2144c2890ed9 0x82c3b64215842a) (w 0x6260c4876c8417 0x1db2035c06b0ed9 0x4c43b6406980d2 0xa16142876c8263)) (q (w 0x1db20adc15b0ed9 0x58c3b6415d82ba 0x5860b0876c82c7 0x1db2097c12f0ed9) (w 0x6343b64135826a 0x57e0af876c831b 0x1db2030c0610ed9 0x63c3b641918322))) (q (q (w 0x64e0c9876c831f 0x5ba0b6c17302d9 0x5cc148416f82e6 0x1b60b9806c8523) (w 0x308a149c1730525 0x3f1c180417382e6 0x18346d4448f8606 0x132c57a44bd8586)) (q (w 0x13ae099851089c7 0x13aa0b6c1e902d9 0x11ec16644ed890a 0xa9654d82a4859b) (w 0x137c1c5825d059d 0xc8c0bd8d2a89e3 0x121c0c944fb807e 0x27643d0450b82c2))))) (q (q (q (q (w 0x57c0b5887a8aa3 0x154e097819282d7 0x157679585578422 0x15442a6804b0086) (w 0x10e4a3816b0f42 0x3a025c0e50ab9 0x8e011818d1f76 0x3cac0b5c57716ed)) (q (w 0xce402580e50046 0x15342828531074a 0x8e4a387a10aa2 0x1a6c025c21f1e45) (w 0x366c791418d8d8a 0x83c035808e8673 0x57c007406b80de 0x325414084cf00df))) (q (q (w 0x10c011408f8512 0x20a021c1610047 0xcdc007810f00d6 0x13cc1d2829309de) (w 0x19dc5c784371836 0x8bc68183b513d2 0x10bc5d985fd0bfe 0x2c12d88370506)) (q (w 0x327a035c2ef0ca6 0x14b42fc827d0526 0x1ac0b082ef0016 0x27a44a58e7e8107) (w 0xbbc04185f7076a 0x1ae03581610282 0x20e17885af0825 0xbc67248d8d0d45)))) (q (q (q (w 0x69a209c4850bbd 0x3c92217c2110416 0x13be13288bd007a 0x5ba2a8c4b90f71) (w 0x1bf47e0407780ee 0x15862c6872e8abb 0x1064029807f04fd 0x3704722823c80a7)) (q (w 0x1b5c13fc2bb043a 0x2bc32d45638d8a 0xe401e80f48b67 0xf61f3813c8073) (w 0x4f64a8816f04f5 0x16242f788df0ced 0x16fe0a489f5151a 0x2e122ecc1f30325))) (q (q (w 0x4d444e45dd96ca 0x177e0568505026b 0x18365b58ad513f1 0x3a323c1d90539) (w 0xbca34dcf011736 0x1772016c0c3005a 0x7a40b742f387ce 0x8bc06f8fbb04fa)) (q (w 0x17760ad81a681bf 0x20e441b822f00dd 0x8be2af860880df 0x1c3a1b4c36919e9) (w 0x44c489460986ce 0x1c3e7c18f808df3 0xdda20dc1330835 0x76a388c2db12c6)))))))) (q (q (q (q (q (q (q (w 0x207a397c01d0036 0xe3c21047518576 0x338c2e144238846 0x3a646e141fd83fa) (w 0x20ea3b2c1fb15da 0x373a3b6c2b90582 0x2b44ec478986e2 0x117c621478f82c2)) (q (w 0x1e6622f8ca28f27 0x78e13d81e30321 0x1ce23c3c2dd0f0d 0x3eaa002c0050162) (w 0x1284196481f99c2 0x20862a087d2865b 0x10f21cec39d12d5 0xdd40dd48559c76))) (q (q (w 0x15e4411864906fe 0xcec3d341bb8c36 0x19261868d3886eb 0x1e9e2d386930bc5) (w 0x2fba411c0c91299 0xe7442a48618bea 0x121c0ae8e56873b 0x21d60a489ac90ab)) (q (w 0x14345f78cc9198d 0x204c15385f5085e 0xa9e2428573109a 0x2ab2286c4b514ad) (w 0x36dc5f7484d8bda 0x72624281330392 0x3d41fd884d1639 0x12ca426c54100ce)))) (q (q (q (w 0x179243bc573193e 0x21e624285770422 0xfb403181151169 0xf3c1e983630ed2) (w 0x14521e9c3c9075e 0x30ba43dc4850266 0x22c2441c4b71036 0x22262d08ab71242)) (q (w 0x16bc0d3812f1375 0x327433a862306c6 0x293a448c5050ce6 0x4ee2c1813b062e) (w 0x10142088bd51971 0x3244088d08862f 0x21d4133831d0b12 0x104625b81491d1e))) (q (q (w 0x2e4a03bc07b00ed 0x1fc42f883e10a6e 0x5ae097816a80f7 0x16042c1c12f0a1d) (w 0xace09582b28b03 0x204626582ef1e09 0x22a44dc6a31349 0x19041ba408b9746)) (q (w 0x236421d85ff074a 0x186c26582ef086e 0x1a540728603089a 0x22a44ec7710c06) (w 0x1ee44538a910176 0x182a045c1170f96 0xc8c24d889f998a 0x336420f88a714be))))) (q (q (q (q (w 0x45c314808b01aa 0x227462688a592da 0x2276301869518ee 0xa140af80e70989) (w 0xa1415882b281cf 0x56c1bf845c8567 0x89c15982e704f6 0x1a543b8889d050a)) (q (w 0x1b1c79c489d8c06 0x1adc36d8b690656 0x11e4236432b8b1e 0xe861d0845c88db) (w 0x1eae3d480950f55 0x144e04a84790a25 0x107626582ef0839 0x2292456c771113a))) (q (q (w 0x11b43dc48a598ee 0x31ac6708bae88db 0x11b404a87bd0646 0x31dc45286690efe) (w 0x11b663b88ad1b4a 0x10221d0c2850741 0x5044f84409850a 0x1ee413d80c90646)) (q (w 0x144c17788390f7a 0x1dfc0108da518ee 0xa1411383a1115a 0x31dc44e877108da) (w 0x11b60d68e188743 0x541ee86e906a5 0x1cbc0ed83ff07fa 0x4cc0c74015817a)))) (q (q (q (w 0x294416a8c28817b 0x1d9c2e18565078a 0x1144237882b072a 0x1c5445386bb09be) (w 0x63e1e080950c06 0x1dfa1eeca7f1135 0x31dc1d08653031e 0x385a0c7c77b167e)) (q (w 0xb4c17b86730c1e 0xf0459f84de8a27 0x2e8438b466988f2 0x1e1446d86dd0e2a) (w 0x63c23c8669022e 0xdc41e2418f8742 0x19dc2c485c31be6 0x126416982d505b2))) (q (q (w 0x1584662882a878b 0x193c21d8565063a 0x1d4c55482b50192 0x194c20c83c5124e) (w 0x114424c846f0782 0x19a630d8117114e 0x1ee4191841f113d 0x229c22887c30cd2)) (q (w 0x1bec0404669822e 0xe3c2b083930c5a 0x1a54725882b1c46 0x1144334862908f6) (w 0x1efc52f8117114e 0x31dc329818f0f7a 0x63e301844d0742 0x17dc6008b510869)))))) (q (q (q (q (q (w 0x1dda1d0c6730cea 0x13c426d418f831e 0x1cf221ac2bf08f2 0x1002278c1270d8e) (w 0x21ea200c67b090a 0x1002334c565060e 0x3222200c18f022e 0x10d43bf46dd902e)) (q (w 0x367221ac401022e 0x2544158dcd0cd2 0x137c26d838b1f0a 0x173c33b466988f2) (w 0x19542fa81c3105e 0x121426584eb10f6 0x1dfc08b86688b9f 0x63c3298401086a))) (q (q (w 0x114c717418f901e 0x63e0c787728803 0x1dda21ac3091b9d 0x114e73b818f831e) (w 0x2f1a334cd1d0fc1 0x76c4888e6b002a 0x86c5a080bb0ef6 0x114e229877918ee)) (q (w 0x15a42f78e130655 0x38f43a88ef9047a 0x16542e546e9857e 0x1b6435083b303f2) (w 0x9040d981270d86 0x1fec05d8e6b1df2 0x165615f8e3d0fba 0x1ba419581f91b1d)))) (q (q (q (w 0x3be412087fb0366 0x38f405d877b0ea2 0x165415f852b057e 0x31dc22982bf0a56) (w 0x15843168cf28657 0x159c2c7445396d2 0xf643bf45958ffe 0x34221ecc32b031e)) (q (w 0x3c1408785f71b66 0xc3400346d9896e 0x3ec07786bf06a6 0x88414f85c104c6) (w 0x29fc71e86151caa 0x1b6c190876e800f 0xecc2e545c199ce 0x1fec71e858f0d22))) (q (q (w 0x171428e82648b1f 0x25742b485eb070a 0xb6416a82d30b1e 0x17061d985c0870b) (w 0x32c2f485611d89 0x25742b480eb019e 0x38f4182858f070a 0x35fa1c2c2d905aa)) (q (w 0x1e72a80070b7a 0x1fec00385c10d21 0x7e453f83011bde 0x3924079400785fe) (w 0xbe40648e9911e2 0xb4c1c286d903fe 0x46c2048771000e 0x1de43bd88930eb2))))) (q (q (q (q (w 0x1dc2003cc77096e 0x39246dc43858812 0xbdc4788e990db6 0x3924376440985b2) (w 0x1aec47886df0db6 0x2c746ce808c8b1f 0x114e61c84531a0e 0x114c075815104cd)) (q (w 0x102453f858f05f6 0xe143bc82c10572 0x63c003877b18ee 0x63c6b383d90656) (w 0x5466fe827c800f 0x35da003c0070ee5 0x1b0c34b8055155a 0x9042f7821f024e))) (q (q (w 0x6a429580bb047a 0x3bd2195c6690756 0x15e41b143d995ba 0x1c1958f1688a7) (w 0xf64153432b831e 0x1c34187a10af3 0x1dd4195858f831e 0x1942195c18f0066)) (q (w 0x1a0c54f857b1dea 0x69c1558c0c8af7 0x21c2bd85a906c6 0x21e5258d1f153e) (w 0x1c19582b50e6e 0x63c0198775031e 0xcae27886248557 0x2ec47c82410c56)))) (q (q (q (w 0xeac0d482bf0a56 0x63c15580070b72 0x63c6b382ab1e3a 0xeae77a82a68557) (w 0xd8a278c6830af1 0xf4c43c457995f2 0x13c434181c3096e 0xf4e003818f0b1e)) (q (w 0xdcc1b183c91859 0x13c634184850266 0x8442bb81cb0b9d 0x4ae15a81c30256) (w 0x2fb21c2c2ab0709 0x1af436b80fb0c2a 0x13c22bdc2090dca 0x15ea2c7c68315f2))) (q (q (w 0xc0417f811519ce 0x1de42c782d314fe 0x38f40e181a90422 0xaac00386830b72) (w 0x4ac1e98385031e 0xaac0c780070d06 0x4ac41281c28257 0x18140c780070d06)) (q (w 0x3f22003c18f0c06 0x1c3b9412b9dea 0x63e0ec8d3a800f 0x29a2155c5771ae9) (w 0x39621c2c72f1faa 0x3ca1e9c695083a 0x1a5420e41df83be 0x18541958dc08af7))))))) (q (q (q (q (w 0x373c77c458f8de2 0x2dc2c745c18ea2 0x1b941048b150b82 0x216418081d10ac6) (w 0x163e15f8117051a 0x1d4411e824f0de1 0x5a40ad837e849f 0x1d5c17389e504f6)) (q (w 0x5a611382850566 0x367477282050b99 0xc1c2fe856e840b 0x159413dc5150a1e) (w 0x26d41838b608567 0x1f4c29d87c68adf 0xace15a82b28a77 0x1dc4366801107e1))) (q (q (w 0x1c28b8603089a 0x189657487aa8b97 0x25c4462808b0f8d 0x145c2e586250176) (w 0x47c2ec408b800e 0x14406c879b1a7e 0x634358877b006a 0x3e407980350866)) (q (w 0x162405d841904b6 0x14140b080ad0a62 0x2e3a0c6c117000e 0x14142c082e707aa) (w 0x58405689d91b62 0x269c4a3818c87ab 0x1f620c6c00707aa 0x2b41ea818d0da6)))) (q (q (w 0x1dd2045c08b000e 0x172e4d3818d933a 0x172c3e38ddb0fa9 0x25c400a408b8116) (w 0x145c2a387710d9a 0x1aa2e5c0070ef6 0x2b4369806b81ca 0x12dc2e5800707aa)) (w 0x5d98116 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2213848004917117214724),(3,1148544363044741160),(5,2040039),(9,15089905070640688439314),(10,37480869840635256956690437),(15,68177841938519),(16,12281348129),(17,76170886749221838834835561),(19,563017027187785773),(20,37782510954693658648322080),(21,38387564173826530413551648),(22,9187446939737511731252),(23,37781145733485025370161193),(24,38388006967750691788636218),(25,123703179010133),(27,30830744594392694498066436),(28,4764893191),(30,633902378470289150823752196309),(32,633893310382394418246206496801),(33,623991906020589296004755169320),(35,309501634506904309066553769988),(37,10773137251818203668484),(39,1040450275608510599),(41,1139477233024032821),(48,136901613223976),(50,296761785124608901901661215273974655270972),(52,79723788034088),(53,77078319199899333644705916),(54,75325540171817),(55,9408668240538688847912),(56,1008906928690823220),(57,2576118576963230126393683389775878),(58,38388006841619111534207008),(59,1035919733248090153),(60,572025875844210720),(61,31133308234818612279812137),(63,139102516093015),(64,1819516375891632160),(65,9408920468511067455663),(67,9408979020803848462524),(68,71636529450414700315607172),(69,631421963849816992618075562024),(70,2292179711696996158189207577559084),(71,619045283134129908060538306600),(74,66527433515093),(75,1315084628981489668),(76,572025875844210733),(77,12819292332),(78,4132561602807366795308),(79,9335115471768526487716),(80,1139508573870653492),(81,8560307161585163599924),(82,122060287959187),(83,16980295892),(84,100067571884085),(85,213859239911468),(86,15638257704),(94,6789194543928124538920),(96,117107988783156),(97,117107988668468),(98,65289853518029059389423669),(99,2109514216448831942524404567785476),(106,16979255381),(107,218255205777426),(111,69521167556555819269013545),(115,968374534258720808),(116,1153058409979584725),(126,12913153249393488019533),(127,224858516987950),(129,1148554810285105371),(130,29319771931442977786036246),(131,4685981958661636489263),(132,1148554810352214229),(133,309510702520629220342969499668),(134,1121517267924459717),(140,572025878662987793),(142,67707520536675951590867080),(149,9445881522747592130766),(150,95118829854760),(151,11611185192),(152,90718635196456),(153,11073388584),(154,1044959372659171368),(155,1148544361098018849),(156,11611185204),(157,138002468020357),(158,5111736729969242351478857626861609),(159,4169459613795531243565),(168,6789226075723525488672),(171,418881500093194260),(172,972895731307413637),(173,100617059360808),(174,127005338427432),(175,100616522227752),(176,127005875298344),(177,127004801294376),(178,968374537145409671),(179,65289927304959721205997600),(180,9408979006507377393704),(181,132506654711848),(182,860287595594170409),(183,1035923583015108649),(185,101717039816745),(186,562984041973194793),(187,123151141232660),(189,3556950021),(190,5172608729973542731650409788752004),(194,122610378350624),(195,8560118009300698333224),(196,101716705206312),(197,2576175541247722066829919339773974),(198,14362312789),(199,33549831559837081724575750),(200,8560118009300832780328),(201,8560081975006121230376),(202,8560118003803140194344),(203,105785658358789363949223996),(204,2535603291679103700820683603165228),(205,9335137992517187469517),(207,220455974060076),(209,563003285842657312),(215,69827377766453),(219,38387933104204405648506956),(220,53803250067910460447424564),(221,9445881522748665733172),(223,8892375605649576943782),(224,37480869840641306955325488),(225,1153061708514386092),(226,9335011883480209981461),(228,633901773564531379452405776424),(229,71334445664062866655125668),(235,4685941425712012869679),(237,30240126828564),(238,468430990793498671),(239,1787959292192882708),(241,574461306762619314506298589224),(242,117655865196629),(247,53332153065504),(248,68725651185684),(254,171523084407766836593014130278595991814185),(256,1121500773102043188),(258,2535581007550171734135710301929516),(259,1148544363515281623),(261,132503030849576),(262,132503634845841),(263,97318390079528),(264,132503030833192),(265,968391031094698118),(266,132503030603816),(267,14905433115857732935730),(274,563000534983155748),(275,12282388532),(276,12550823988),(277,12013690932),(279,140754199969832),(281,27203708975711215706963988),(282,10000326709),(289,103916265431092),(290,563003286044237856),(291,1148554810352066750),(292,9335174030109627949108),(293,103916265185332),(294,1121499673590276148),(295,20937876492335541792812127441509515284),(296,846777896962129972),(297,572025878998401077),(298,828760198978109492),(299,846774597487591476),(300,846777896022474804),(302,68725852823612),(308,1139547610493493464),(309,959370085729984564),(310,140754602909879),(311,53332421566486),(312,77078208559968937301237943),(313,38388006967722100727808006),(314,1121517267924459716),(315,572023680042459191),(316,81922609545268),(317,71335183493280218613456948),(319,10773461521438949605416),(322,101717106917416),(323,136901614297140),(324,136901614297128),(325,38387859393793699971702821),(326,68723033874464),(327,136351858475061),(328,136351858475049),(329,136351857418281),(332,33539064520726),(334,30829748429675369062522886),(336,9664602172),(337,4612235519711314026504),(338,314473646348316744244521140240),(339,77380587593328784234414120),(340,1121515068900688019),(341,72846340875906891807752324),(342,139100906020916),(343,1013431426824708302),(344,139100905906228),(345,70123748560647611488903220),(355,9335173999871111905332),(356,828762946817654836),(357,105016045436981),(358,563003284903133229),(359,37782510945688110338900000),(360,62125628530726),(367,314455812589526081664652034054),(368,572024226576769071),(369,1080995317645107374),(371,140200551833772),(372,83021651173429),(373,1121518367436087502),(376,1824008432324231172),(377,8486475169637701173382),(382,88255421988844984502124548),(389,4649047937567345532983),(391,1153058409375260724),(394,8302007727800557142149),(395,68010047306144916779876404),(404,572025879065714767),(405,309521886191152702397740261380),(406,572013784035155975),(407,6612323053149397517788560641556486),(409,999917328870793351),(410,572010484829167648),(412,143617064669095602870617800708),(414,76775645027646455489609894),(415,1842018980529963016),(416,69825498636373),(417,1139543212379840724),(422,309503447969474753250602401796),(427,1153045214430617745),(429,224306412503116),(430,123160135106767),(431,139104932864184),(432,314470925933356882579580952617),(434,572017632728244265),(436,38084705520616069168504910),(439,1639371844329447468),(441,9445818460806594298020),(442,614087780985317719877992235142),(443,4686036006255144190012),(446,34088887181333),(447,139100905914420),(448,139102583201879),(449,138552692973661),(450,4169432588349610565637),(451,9335065932714930765830),(452,468430991934496847),(457,97927603583770077453402161),(459,38387859393796452441759781),(460,77380661420850671200747726),(461,69826572378191),(462,5192893616968319584908098972024982),(463,468412845562855429),(464,77380661330763833635692734),(465,828762948495392820),(467,68723436609568),(468,67076048461901),(469,77380587593328783697494056),(470,1022420481855488052),(474,77078319285472674971369662),(478,1837521980321570894),(481,53332622442513),(482,42374213275088392100943918737272594487),(485,4685941425165075669032),(488,123709689569425),(489,42374254146955116969590851127990468661),(490,9408979015305618972712),(491,1148557008301678808),(492,1148557009375469789),(494,34154442048105532880896004),(498,14351972260597132320786),(501,1022418281489924148),(503,56825564333197164900786197),(504,1148544913069760644),(505,1148557009375387700),(507,562996687296487477),(512,53882311630898),(513,1139542110049198132),(514,117107988676660),(515,1121500773101920308),(516,3136230252846145527852),(517,1044903839536947253),(519,572014334193311791),(520,5192928275964873094176271323553833),(521,8892402629995650220072),(525,828762946682650664),(526,1153061708447277239),(527,4169432591650964299855),(529,47834259382294),(531,69827377463343),(532,8117526774614707970100),(533,12685008949),(534,77078356138432274840223933),(535,132503634845736),(536,71939425091710891252695092),(537,46732801024005),(538,33853944722261590944366636),(540,2287643987311497232388),(553,1139543212782469326),(554,68727664525357),(556,1179681),(558,103366374359080),(559,136905372803112),(560,572025879132741702),(561,9445881510652964102334),(562,1148557009912315956),(563,828762940240035848),(564,1044952223887433780),(565,1148557009911996468),(566,508963937866719277),(569,136903694680104),(578,16175145000),(579,132506789404712),(583,34088551710742),(584,83023128199221),(586,138553499295951),(587,8560307180824805031988),(597,1085495068713132084),(598,12913288357382778961998),(600,959367887646138420),(601,72846562344937013403631668),(605,1148557008704381135),(606,38388006927186405009727496),(609,123709488275639),(610,828762947891413044),(611,70125704383946569150660660),(615,1126024165952250003),(620,3394583760066339667988),(624,132506654711860),(625,1148536116775272598),(626,1148557009912316124),(627,1139547610023633044),(629,1044959371517657128),(630,1085491768163991592),(631,175804110264123776173214941188),(632,77077913344505912628772904),(635,116556286443604),(636,9445746396616225120416),(637,215423027224516386889220145170),(638,77379554490087314970279944),(641,26106183779),(643,77380587557299986947023036),(644,1139547610023633084),(645,72846303851798961427906600),(646,77380144799410672119767247),(649,633902377326032505370720067617),(652,163857),(653,2068959300157453761885490351587334),(659,572025879132758024),(660,1787959289978093572),(661,46733271146501),(662,5172633488774476053746941877870742),(665,77077581330138584218648710),(666,270245117720600596),(667,29140413915141),(669,69521499733023047719583829),(680,1013432525932642388),(681,8560081978854546145320),(682,1148542163887808564),(683,8892375573760450822184),(684,8302025744948517314766),(686,15053011584692426702852),(687,16712015912),(688,508966138500931663),(689,14499703821029274386472),(693,1044962115666501687),(694,8560172056894273388596),(695,8560027909265772159036),(700,1153061706165485758),(701,77078319276470423518896311),(702,633898146676441616215547707565),(704,1139538264241578024),(705,1062977070576279592),(711,38085775508335734594904104),(714,1393950400650853278743183086837787689486762028),(718,2555860942180439221039074365521938),(721,633902378470248625024443858997),(725,33249297426088228964261943),(728,309519165997400627436425879556),(729,1013428127954141205),(730,314474552969038610054706028588),(731,628946386297930151885222052014),(735,631424986090092654239806840873),(736,37783064275932384474791956),(739,34156139369251540314693640),(740,1139543211977121980),(741,631421963406960026860225208360),(743,9408924963312721362984),(744,1967626491485306554722645574828038),(745,9297717512285738139702),(746,1139534415213011094),(747,508963939007643716),(748,631421963517775599291303632936),(749,436899747228983351),(750,837770147548946472),(751,127007888285736),(770,136354543091924),(772,33853465129440271045009424),(773,4575211414528975290444),(774,534855082268683806469490794558),(782,2990397),(787,21460573363691889757585447),(789,563017579627978772),(795,563009333559468085),(797,53332018634793),(798,2324537475458849349636),(800,896320791733747847),(801,4464607518428148318249),(802,1148550411231813822),(803,33551454891329966674599942),(804,25692219515673418200662022),(805,136904298946775),(806,4685711708044612747270),(810,1085495066699866164),(813,1013428127954141332),(815,572025878998343733),(816,140203706269883),(817,563017031214342189),(818,3959857172),(819,508967238012223533),(822,1013430327111753878),(840,309510702373046261654355296300),(841,9445881502405955821775),(843,213856219611140),(844,9445872504552818409685),(845,534855084593230303423527796868),(846,218254266122244),(847,3542202753600629358668),(848,213858904293420),(849,222652312633348),(850,3318039),(851,224851335888900),(852,66525151658025),(853,3252501),(854,3099287203109908037636),(855,3350805),(857,3252503),(858,3173083187703512612868),(859,3320765255823988736044),(860,3350807),(861,62126098341920),(864,5704687633),(866,3219749),(867,3252517),(869,3350821),(870,3763518627245201883140),(872,3252519),(873,127551738126389),(874,15053106176229332672544),(876,631421964071236519981839810710),(877,217707194990636),(878,17114986961677228093904419464696463364),(879,222105241501740),(880,224854020571180),(881,1013431976379195590),(885,4575067281746565644332),(887,69827176546359),(888,4648863265240792809516),(889,3763527634444456624160),(890,2576175538828874190838386907365422),(891,9408807865323961450646),(892,88518269829161),(893,3318085),(895,3318087),(897,222657145061452),(898,14647120165776485146642),(899,217709342736460),(900,14757823148216879308818),(901,26643054691),(902,27381252195),(903,172884047721956069092577595777683147817001),(904,572025878998384695),(905,3318097),(906,53332018831392),(907,1010196855121231822689615314988),(908,139104932995288),(910,3006815),(913,3318109),(914,544997684701659233),(917,972894630654484501),(918,3318111),(919,37936842579973),(921,1062977070575558709),(922,8191322758108934209544),(924,18135842856281024290144260),(927,3285357),(928,56630687858729),(930,18135842856281025699545094),(933,1819524076029780000),(934,80274080735272),(936,68723436593172),(937,4161118240),(938,1148557009912471759),(941,572019281996038231),(942,5192918373956085552022920720220375),(946,1819484489316114470),(949,117112149426308),(950,37781182613454676386004996),(961,436900296850522167),(962,224855832584224),(963,69827377815599),(964,4132561616001506328620),(965,544961945942671367),(966,265741517757497350),(967,127006882062376),(968,53332153065494),(969,1139547611097137192),(970,9298240000213001871408),(971,56628540153892),(972,1148554810351878184),(973,3557064723),(974,2576145821316349534419402820206596),(975,1144040757646008425),(977,130857387352104),(978,5192928280801130306443336580513926),(979,633902378027490730761478856880),(985,139103322218580),(1016,56631157776466),(1017,46732801212438),(1018,534854480019374285745644036149),(1019,69827377741886),(1020,508963386433019940),(1021,68727060734029),(1022,110621398472192531379150926),(1024,46733271162933),(1025,213858702778372),(1026,56631157776406),(1027,12684369982),(1028,1071984270166614182),(1029,47832447057940),(1030,572024230469492798),(1031,15436030057),(1032,631424986754742956026634698902),(1033,1153060609606951132),(1034,103912372445239),(1035,29140078297108),(1036,8559852246888528388117),(1037,9408852906269715611783),(1038,34088551882774),(1039,218259971039241),(1040,1035951067718557792),(1041,57430765657705731628130324),(1043,1148557009912430812),(1044,1067469668241768532),(1045,4649007398023202455628),(1046,1148557009912299708),(1047,17114325164),(1048,1148557009912398040),(1049,3173159765939943784452),(1050,4464621033075656753200),(1051,1148519072331514006),(1052,1148519072331612310),(1053,17531453724441157293981700),(1054,110621398517234025747955790),(1055,1153061709319864508),(1056,1121500773101895732),(1057,544997683157966889),(1058,563012079385419817),(1059,2875675),(1060,455617247499303317252655079511),(1061,11953958580309893677126),(1062,36573806486999616899588116),(1063,77078245457959033134047404),(1064,544992185599828009),(1065,8781695141208056848439),(1066,1085494518957334568),(1067,69826370838587),(1068,6510051376),(1069,33854018585813373099032620),(1070,1148557009912398008),(1071,2576168110887034289502884068704300),(1072,1139548710609158308),(1073,69825498669118),(1074,4575283467173465800748),(1075,1148550411634614491),(1076,9335052421375286984858),(1077,136903559790678),(1078,572008833883758630),(1079,382843355748802580),(1080,38388006891179600975142974),(1081,47831507533831),(1082,4058752127206357917737),(1083,9335137999664616996916),(1085,1085497265722130472),(1086,572019281593032745),(1087,8560307153885360767068),(1088,572010485164728352),(1089,77077507516135194125549774),(1090,69827377725500),(1091,127558517137613),(1092,633902378396466153429483135184),(1093,8892402627796627202224),(1094,69822679744544),(1095,113260906021007),(1096,633902377695444837133010321448),(1097,7583793169),(1098,69822679760934),(1099,69827377725493),(1100,32989040255012),(1101,34154442039086787814539268),(1104,563000534983155732),(1105,45633759518740),(1107,62128917299232),(1108,9445881516150320717996),(1109,9187478466036428349572),(1113,136905372737751),(1114,67103316034376716024807432),(1115,69825498636343),(1116,69825297047590),(1117,1139532216055480524),(1118,34088551882790),(1120,3320765255821304053764),(1122,3763527634444456624148),(1123,140203706245310),(1124,3320792278522472734724),(1131,553977392339886100),(1132,1148555359906676919),(1133,563003286044188704),(1134,5172564151739347282571593406758982),(1139,46732935602212),(1142,1139538264241840292),(1143,47833453879334),(1144,3691249671),(1145,139103053717710),(1146,9999482902),(1148,68725651447861),(1151,100617327853740),(1152,69827377856604),(1153,69822679785510),(1154,1139534965237276850),(1156,69822679752751),(1157,9335097460670028488910),(1158,91817744195634),(1160,32989040254996),(1161,62126433837088),(1162,11878760480),(1163,387342556859727892),(1164,47834259308599),(1167,62128917282848),(1168,9445818464106941382829),(1171,6510067772),(1172,68725986803765),(1173,140204578291884),(1174,68723637919776),(1175,463918594536169513),(1176,9445746397715198877729),(1177,1148550411634598095),(1179,68723033899040),(1180,563012082338275369),(1182,91816804614185),(1186,62128917102633),(1187,1135039055815188585),(1188,508963386433019912),(1191,51682885550135),(1192,16912982191),(1193,30240126844950),(1194,57177826205734),(1195,4685981958661636341798),(1196,1121523864994226360),(1197,1013431976379195542),(1198,68727664943149),(1201,572025879736582199),(1202,46731995824133),(1203,69826572460119),(1204,10133700616),(1208,68725181440053),(1211,6509723656),(1213,8560307153885360521301),(1215,1017933926738911410),(1220,5838733319),(1221,972895731307806868),(1222,4132561614353581309996),(1223,7010591510958058078358),(1225,9445872500154771898583),(1228,66525822763049),(1229,1044959372592316565),(1230,8322211925),(1233,68723168157716),(1235,68725986992181),(1236,563003285440167968),(1237,563012082338537504),(1239,29017724939481407440912404),(1241,68725651431484),(1242,563000536661000252),(1243,1157562001888608368),(1244,4058752127208035762198),(1246,1153058408905760952),(1249,29139205685253),(1250,1787976885586771972),(1251,1139548159443697837),(1252,222105442885678),(1260,127558852591782),(1262,69827377619015),(1263,8523409190731657134287),(1264,1013430327178879174),(1266,118209782145156),(1271,38387490413869084560539692),(1276,4685981958661636407358),(1277,69827377872990),(1280,1787980734951243780),(1281,8560329705966277419063),(1282,9408884439714182652111),(1283,124255820685381),(1284,1153060609606951100),(1288,66498853138080200319574037),(1290,1035927981531652233),(1292,132506654916774),(1295,56630687973398),(1296,495453140528324646),(1298,572019281995685929),(1299,38386900045998382567800838),(1301,2147663877),(1302,4686017992406793510960),(1303,68722496970784),(1306,1139540462862303355),(1309,140754200436920),(1310,14228299911),(1312,9335065929974743187604),(1315,69827377872958),(1316,9445881516150320775340),(1317,1148557008301646014),(1318,9445881516150925017260),(1320,76473708756679523212951740),(1321,1153061707238981804),(1327,7584096348),(1328,6493974569610130817105),(1329,12683968544),(1331,3136320334185749331972),(1332,508963939007627272),(1334,218256749289476),(1335,4058752127208773836841),(1336,1837530776884428881),(1339,31434395847458016482033672),(1340,633902378358955601204949336086),(1341,4685972947612547407904),(1342,69825095983126),(1343,4161200147),(1344,572010485097603104),(1345,1148557009375387838),(1346,1148540514956067020),(1347,391851654649405462),(1349,13221855373),(1352,508960089911697440),(1353,1148555360644898999),(1354,2751725590),(1355,8389361723),(1356,14429642884),(1357,69827176046639),(1359,1148557009375387855),(1360,1153060607726960694),(1361,1148557009375445182),(1363,3837386676580274069545),(1365,68725651152941),(1366,468430992672219143),(1367,46731995906053),(1368,468430992672809039),(1369,1153061709319692471),(1370,1135029716073300092),(1373,69825297080375),(1374,8523595835),(1375,990910129817288852),(1376,572024229395554336),(1377,69827377455136),(1378,3099287204209620992004),(1379,2751725588),(1380,30239321489415),(1381,468396903785209861),(1383,140203907670151),(1385,968378385771675814),(1387,572024229395554366),(1389,76170591758970140204089492),(1392,9445872504003532390573),(1393,855784546460942375),(1395,33854018585804027250196524),(1396,1080963974248079414),(1398,222105241526313),(1399,69822209974304),(1400,8892375605650314944687),(1401,1148548762098712766),(1402,999917329072046230),(1407,1153060609002537147),(1408,562979093835259945),(1409,77380661366798129219485894),(1411,1824027674583752780),(1412,1783495277937418316),(1413,1121517267924459668),(1414,1148536114828992690),(1416,9408965495159814340742),(1419,999917328869679127),(1422,414377900196921350),(1428,1148557009375371469),(1430,1148554810352271576),(1434,468427692862636064),(1435,77078319244881443110068263),(1436,16107118697),(1438,98531291680774055686422596),(1439,1835041),(1440,56628540227631),(1441,255033179546539802133392408580),(1442,3837197513300155637798),(1447,68727664902197),(1450,828762947890700311),(1451,1139547610023649464),(1455,180241),(1460,62129319985231),(1461,572019281996005438),(1462,123315045791160495952724012),(1464,572019281996030039),(1467,132506990731428),(1468,140204444623032),(1472,12282159236),(1474,972895731307823254),(1476,139104932995256),(1479,9408857406568660320428),(1480,224855966539780),(1482,9187564032778134601812),(1486,563003285842878496),(1487,563012082338471968),(1490,9408979020803647135957),(1491,137454457340082),(1492,990910679573217413),(1493,68727060832341),(1494,6509740052),(1496,1153061708514443439),(1497,1130507972356915350),(1499,9335137992517187502225),(1500,9445881521099398504670),(1505,1153061708313141438),(1508,126451958226985),(1509,972895731106570390),(1510,1121518367436087446),(1513,69823015346208),(1515,1076417492459208774),(1516,69827377741879),(1519,572024230469492791),(1520,1148554809748234456),(1521,9445881507353825247377),(1523,1121518367436087431),(1525,1040453574143393927),(1527,1139543212446990500),(1528,572025879736934455),(1532,47832917008437),(1534,572025878663061559),(1537,572025879736934462),(1538,9445881507354093682848),(1540,138554573168781),(1541,37783101318059662709833774),(1543,69823015346224),(1544,69822679760918),(1545,69822679785494),(1546,69824827285557),(1547,69825901322327),(1548,1135039063399170237),(1549,999917328870719671),(1550,57179973910533),(1551,508967238012370985),(1552,68723033915428),(1554,121502545084448),(1556,12684083232),(1557,56630687752233),(1561,120411020517526),(1564,3691151367),(1566,1139543211977179324),(1567,4612235519711314026529),(1568,140204713058524),(1570,37783433377478385121165357),(1571,2213848007116140642310),(1572,1139548160517439581),(1573,30829748465705265861550086),(1574,1139533865389334624),(1577,140202699579596),(1579,1837528577726980174),(1580,9408924972660920205478),(1582,1153058409375604949),(1585,1035951066040688711),(1586,727940178971584252433408524294),(1588,4612235519711314026566),(1590,88859811125186252303917062),(1591,563003285440069692),(1593,13429720619805472890917),(1595,131956831363177),(1596,25692551701197325070286852),(1597,139104396042404),(1598,9445872513898734149806),(1601,77078356138419077612617814),(1606,6509895702),(1608,633893310382759229058416877628),(1609,110621398472192531379216462),(1615,15503646772),(1618,1130525566690705558),(1620,1148554809748234424),(1622,572010484829167671),(1623,29139809861637),(1624,67103316034428391863541798),(1626,4169459613796068098093),(1627,51682885427219),(1631,508963389251969065),(1632,571987392802971689),(1633,51133398310982),(1634,57180846399558),(1637,1139534415213011092),(1638,76473745654658066790408245),(1639,1837521980522930254),(1640,468430988847120391),(1641,1148557009174143198),(1643,4685941425712012894249),(1645,47832447131668),(1646,77077802691065268636467366),(1648,6912925715),(1650,33539064520742),(1651,468430989786751023),(1652,495453140528414807),(1653,47832446959624),(1654,119861063303365),(1655,255033179546553311831286497284),(1656,4021822604766240997454),(1658,4649011904371877331020),(1659,1148538315932745878),(1660,47832447107091),(1661,563017029335531597),(1663,17114587340),(1664,9482775003198496850098),(1665,1148555359436914863),(1666,1148557009912447198),(1669,53332421533776),(1670,508963937866604583),(1671,1139534415213011140),(1673,1040455223477985427),(1674,69826371084375),(1675,69826370789398),(1677,46733271195701),(1681,1139547611097530584),(1683,9482747966750479745108),(1686,968389382498730167),(1687,9371900821838244265992),(1689,468430992672366599),(1690,118207634522244),(1693,17531416839961858464342022),(1694,140204444623064),(1695,508967238012510256),(1696,1819487238497837088),(1697,1787975784867209222),(1698,14227513365),(1699,14161494171),(1700,3542193746401240399948),(1703,69824827506767),(1706,8560329705974398238855),(1708,1783478785128718412),(1709,13503521126143398363185),(1711,9408965508355497320620),(1712,9371959417022582866041),(1715,123709421158521),(1716,117661570228361),(1717,140203907670182),(1719,8486515701484524347494),(1720,463904850171043881),(1721,4464575966839121977352),(1726,463901001746030614),(1728,490925348289355796),(1729,1787996129121157170),(1730,572025875709927444),(1731,47833453936695),(1733,1139534415213011077),(1734,50583239294995),(1735,68723637919792),(1736,6510067760),(1738,4685941425713019543593),(1739,50583239565331),(1740,126457864577158),(1742,68726725238869),(1743,116556621946973),(1744,57177826205732),(1745,126457663250599),(1747,62128917037097),(1749,4685981958661636546615),(1750,495453140528382039),(1752,1148545463831945391),(1753,15436669071),(1754,62126568210473),(1757,2140070035821533782020),(1760,68723436593188),(1762,572024229798330447),(1763,572024229798355023),(1765,8302025743299115614368),(1766,68725584339012),(1767,4132561606655657492524),(1768,69826370822199),(1769,2140043011473245519876),(1770,468427692728123400),(1771,277313379838514095941117673481),(1772,8523726907),(1774,3837206520499544596488),(1775,468400752277356551),(1777,68726725271643),(1783,68727060545581),(1785,508967238012370989),(1788,47832446869511),(1789,1148541614467752086),(1792,57180980633668),(1794,222109872152620),(1796,572019281995743291),(1798,549710667369923768267649646695),(1799,554003234286264358),(1800,2287666511357753499685),(1801,468430992672546863),(1802,116561924366473),(1807,47831507435527),(1808,572019281996005463),(1809,508963938873499696),(1810,468412297619251205),(1811,1002769818758124531896023425045),(1819,1567320846489067599),(1820,1148550411634614455),(1822,68725584339004),(1823,5963285945831363350983996258435077),(1824,34088551882759),(1827,69822142816288),(1828,222656809050118),(1830,6510313552),(1831,19663732835),(1832,722988416932649641539545645060),(1834,8389492795),(1837,468400752277233669),(1838,29140078370836),(1841,7305658333200229924999),(1843,140203907670214),(1845,5704736821),(1846,1783487578738401321),(1847,1639378441399410732),(1848,1783494178157273166),(1849,382836208453361669),(1850,68726725247027),(1851,140202833051702),(1857,67625804152854),(1859,132506990731460),(1860,224855832305670),(1862,508966138500743209),(1863,633902377325937933076073472041),(1864,4686036006805034360880),(1866,1639371844329504829),(1867,4649011904371877314631),(1868,222105577119788),(1869,69827377356839),(1873,224853684822022),(1875,216057591799814),(1876,10847144930335655264275),(1877,9371765713852779126825),(1878,9372080965826292457557),(1880,572024230469156911),(1882,68723637968928),(1884,47832447131680),(1888,68725986926624),(1889,495453140528324615),(1891,66526292647977),(1893,1819524076835577909),(1895,132506655056079),(1898,572019282331631663),(1899,29319956398883712532529156),(1902,56630687997974),(1903,56630687998007),(1904,1121528813534683332),(1906,508966138500735024),(1908,68723168157732),(1909,563012079989465129),(1911,1121514519011033236),(1912,1008928926910283980),(1914,139103322218702),(1915,563009331076177940),(1916,68726724927508),(1918,1076479072627450006),(1919,9297978738109106020405),(1923,67103316034376716024881184),(1926,37782363340203724858834988),(1929,64987510905223869570031648),(1930,103909553528885),(1934,100063947431989),(1936,572019281995980887),(1937,10773137257317103992836),(1939,1139547610023633080),(1941,72846340961463739788607638),(1942,1085491219885859022),(1946,116561924366471),(1947,7315234848),(1948,10773344424549230477316),(1951,69827176570927),(1956,4648863265240792793127),(1957,8818399452329718177942),(1958,57177624879140),(1959,46732801286166),(1960,9408979020804653899959),(1961,66523675041828),(1969,75264524615086170844102863),(1976,122609976647877),(1977,9372062951427111821353),(1978,1139547611097366716),(1980,29140346839060),(1982,2250741493062791380996),(1983,572013781216305193),(1984,4685981960860659482665),(1986,563003285440143392),(1987,6509895700),(1989,5192928280801130306443336580513799),(1991,1139547611097366589),(1992,131956831232041),(1993,508967237542346793),(1994,1040453574210543748),(1995,62129789739049),(1996,2068956826090948387987620001529860),(1998,14905230449475850674213),(2001,941314451910230057),(2005,26642366473),(2006,1148550411634524366),(2010,8191322751510859112615),(2011,69825498677327),(2012,69825498415159),(2016,11953958580309222031364),(2018,990910129816895621),(2020,1153061709319749852),(2027,30240126795781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610896 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11241eb86d30efd 0x16b4006800902fa 0x2b44ec85310a66 0x1c0b086030a0a) (w 0x22e04585cb0bb2 0x31021ebc1df0db5 0x102c3bb44498686 0x22c22484870efe)) (q (w 0x10b441f440b800e 0x10b62d0867b1ea2 0x3cb22e5c9a70f59 0x2ee42fa8889140a) (w 0x17664338683096e 0x1764312c0330ee9 0x1c04584870816 0x102e64f87708117))) (q (q (w 0x25ea328c08b000e 0x952334c5050266 0x21544cd81a70452 0x121c28284e10266) (w 0x155404181a68d63 0x23b41b184c107da 0x14140998581140a 0xfb6003808b015a)) (q (w 0x3804183850509d5 0x229c23884771056 0x1f9c4a3811714be 0x194c05683ed0fb2) (w 0xfb620c808b000e 0xcfc74c80850605 0x45c1db835b0e06 0x2b43344085877e)))) (q (q (q (w 0x11e40458007076f 0x19a623c83b6877f 0xefe3bb83bf07d9 0xfb642a85f51a05) (w 0x138442a8431034d 0x106432985051cce 0xefc003808b0b42 0xefc053877e877f)) (q (w 0x10c604580070cd2 0x11f448c8e971405 0x327c1db87ad08ea 0x2541ed85390a0a) (w 0x10c43e38c4d0fb2 0xefc04580070ca6 0x327c42987ac876f 0x12ec09543bf8a0a))) (q (q (w 0x398a095c4b70cfa 0xcdc0b1806901c6 0xb4c064852c80d3 0x17fc0a0826104ca) (w 0x95c0c982190bf2 0x6f40e3831b004a 0x14444cd837b0b0e 0x141405681330a1e)) (q (w 0x12dc0958651000e 0x38e1db808b000e 0x38e0718d67076d 0x35ac27881890d61) (w 0x22c00380e310ce 0x9fc3704007876e 0x1b5414681f90d96 0x22e15f811710b2))))) (q (q (q (q (w 0x38e3688ea90d39 0x1dca0c4c1611ad5 0x18f46104007800e 0x10bc2be41c78436) (w 0x12fc3308a4d1606 0x1a0c43384870b42 0x167c38e84ac84cb 0x7cc530427f872a)) (q (w 0x30621dbc5c50b86 0x3d2c6af443186f6 0x3ed2176c1a105da 0xa0413e867705c6) (w 0x12ee0a5878a85c7 0x39426582ed05c5 0x180c149877105de 0x3543ba861b000e))) (q (q (w 0x12fe30183d285c7 0x3bac3e48e130de1 0x1f2a278c5491086 0x185427887dd10a2) (w 0x89431981210bce 0x12fc3bf8479057e 0x89617180070ca6 0x1eb43ea841d0a75)) (q (w 0x180c1718695044a 0x11c4737808c844b 0x1b6c6a18d8d0e76 0x48c01a84ef0156) (w 0x35cc2df82d50242 0x2d046b88d7d0ff2 0x186c314821b0292 0x1b6a01ac5490406)))) (q (q (q (w 0x2abc5368e5d0d76 0x2ec73581170fe6 0x132c01a8778811b 0x1dec0538007044a) (w 0x329433940358eee 0x3a3c16980c9063a 0x244a171cd711afa 0x1f8415f8eeb0a26)) (q (w 0x1a5411284cb05c6 0x1c2a48603006a 0x2d0454b8594883b 0xafc5808e3d0c6e) (w 0x10743bf87c908f2 0x89410d85491086 0x26d220ec035000e 0x2c0431b82d5086a))) (q (q (w 0x2d046b88479057e 0x86c20e87dd0fce 0x1ddc01a8007044a 0x2ecc03b888e806b) (w 0x39440886f7021e 0x17dc18e85be80ef 0x1ad2112c4370876 0x3bf41ba441d955a)) (q (w 0x17dc2ff86410cee 0x1da21ac4370876 0x39dc01a407785de 0x3bac05d824e88e3) (w 0x11c432982bf108a 0x1b62127c0070a86 0xb4c064822509e6 0x93c6b88d7d05c6)))))) (q (q (q (q (q (w 0x1c2a18035096e 0x5ba112c7790ef6 0x359c01a424f83d6 0x350c39c4035844a) (w 0x162426588d8844b 0x1c1018f930ee2 0xf4e30183d30c36 0x11c641b85ff0a59)) (q (w 0x1a1e9c3d30eed 0x20ea046c3d3011a 0xf4e4aa8f4f0196 0x3d3c16880cb0699) (w 0x1dec0468776869b 0x2340958034811b 0x12fc03587b4897f 0xd604684b7006a))) (q (q (w 0x346c035cf4912a9 0x17e4238408d8ca6 0x3baa238cb0d01ca 0x80c15f8845011a) (w 0xd601a80070a92 0x4841018e6b07a5 0xd410d88e70a6e 0x39b201ac0070a92)) (q (w 0x2367a7834d14da 0x1dd201ac0350ef5 0xd41a6c0071086 0x13be76387ca897f) (w 0xd60038035097e 0xb1225fc555034d 0x17140da85710c3a 0xb4c14b86770b12)))) (q (q (q (w 0x80c4898a910606 0xd40038549167e 0x6d626587770c36 0x34fc2c48ab50ce9) (w 0x1f6434a8d9105a6 0x194c3018203036a 0x6d64d580070a92 0xa5e6e68a071b39)) (q (w 0x6d63bb81170369 0x3a64102862d05e1 0x244c18182c10572 0x2abc56482030d76) (w 0x277c1b142058a92 0xbc61d6899a858b 0x6d425b8077000d 0x1de01a840b0ee2))) (q (q (w 0x1f84278c0671ae5 0x80c278877889e7 0x144e003807709e3 0x36d2296c22912fd) (w 0x32c12f80110eda 0x28f411580f5001e 0x14ee12c8251015e 0x16c47448ee506b5)) (q (w 0xb5412f896501ea 0xa5c29d82b51b6a 0x3d4c0a38143023e 0x1fec101850512aa) (w 0x4ac2a480670efe 0xa4401a81b50a26 0x180c003807704b6 0x1ad410184ba80ef))))) (q (q (q (q (w 0x2b1c07b87790166 0x10642788aaf00ce 0xa5e00380770226 0x102c08982050efd) (w 0x1dc01a82970256 0xd63bd8007036a 0x2b2403bce49158d 0x3ac786884c8257)) (q (w 0x98413383910442 0x4ac17c8875154e 0x25540fa81fb0eca 0x25520dac5430292) (w 0x2cc6a0876d0eca 0x4ae5638aaf0256 0x307a102c0350699 0x19c1d983510722))) (q (q (w 0xd410284ee852f 0xbf201ac773000e 0x2b2c40180ed0d86 0x7f62e381fc840b) (w 0x1082022c045049d 0x3a34772863506d2 0x25742b485e90c26 0x65a127c2030582)) (q (w 0x396c67541979c46 0x19c53b405b80b6 0x20ec65b819705ee 0x3a6439682d50406) (w 0x1a8a0cbc0d3049e 0x65c67c81811bf2 0x16c069824f1d32 0x16c21c85490406)))) (q (q (q (w 0x34c2a48203049e 0x93e641877e832f 0x1dfa1a6c54d000d 0x2aca1b4c7751506) (w 0xda401a440b8cf6 0x10e64ce82d306d3 0x10e2277c8871115 0x3942278c777134e)) (q (w 0x1bc45b681d50d96 0x236c1608f850716 0x216408b8aaf1352 0x16e43298479152e) (w 0x10e42788007006a 0x1c21c5c0070a9a 0xe2c3bb40718a86 0x45c72e83d68717))) (q (q (w 0xb6416a80070176 0x6ec54243d78716 0x6ee33d8aa3153e 0x216459b8b450dd5) (w 0xd41a683d70376 0xb6416a800705a6 0xdbc31a43d78716 0x137a1b7c47918de)) (q (w 0x10e67c284db0e2e 0x1b8439d836f05ee 0x11e416c82d50156 0x13c4160885889e3) (w 0xd42dc83d709e3 0x16e4278818d0716 0x1f4a1c5c38b006a 0x19dc1da858914de))))))) (q (q (q (q (q (q (w 0x373a1ebc60f0bce 0x13c6319863108fa 0x25521c5c38b0eed 0x17e409d89e515c6) (w 0x1ed4454862106c6 0x1a0c52584b70ce6 0xb4c01a8645000e 0xe2c01987750716)) (q (w 0xc1449886328277 0x144c15c806a8a27 0x183c09d80070ca6 0x19cc3108363079e) (w 0xb4c3228683096e 0xe2a035c0350716 0x942035c06b0c4a 0xafc30182910272))) (q (q (w 0xf3c12d8513056a 0x183c310836309e6 0x19d433985a10bf2 0x1a0c52584b71492) (w 0x1dd400380350c8a 0xe2c019806b05a6 0x1a0c25b8a4880d7 0xd3403581a91ace)) (q (w 0x1ae01a82d30716 0x4ee15f80210ee1 0x1ed2128c06b1b21 0x4ec17f438b85de) (w 0x2b3c0b6413b8606 0x9443bb416d9ad6 0xd4551877e84a3 0x21c1c543cf896e)))) (q (q (q (w 0xd41e782ff056a 0x2543ba825100d6 0x1de2043c06b0276 0x12dc34186750b42) (w 0x4ec0b687788277 0x96c01a86830822 0x1ac0038251010e 0x153c2ec406b83ca)) (q (w 0x39d467d8dce810f 0x1ae1a6806a8277 0x61655181851881 0x1dfa128c09506d1) (w 0xbfe01a87710816 0x18dc6378a970139 0xd3a04ec2bf08f2 0xdc44c681790642))) (q (q (w 0x395454b83f71b82 0xda615f8e3d03f6 0x13c411285e71a65 0x7ec0fa83690db6) (w 0x1702112c2bf0a56 0x2743bb436988fa 0xbfc0fd81f50b72 0x276003806b006a)) (q (w 0x113455a80c90869 0x1c3298603152a 0x2740dd87b5026e 0xbbc3b8409d806a) (w 0xbec21c409d813a 0x1a84370873b06de 0x1ddc0ddc479152e 0xd42dc81f503f6))))) (q (q (q (q (w 0x79404e806b000e 0x1dfa04ec0070a9a 0x35c416982f9030a 0x1de4003806b006a) (w 0x39240658bac830b 0x2cdc3b242ff8d46 0x45c5648aaf05fe 0x1ac01a818507e6)) (q (w 0x2743bb81e5000e 0x2aac0fa81ba830b 0x16e403581bb88f2 0x4ea0f2c007006a) (w 0x4ee2f585f10442 0xbd427884cb07ad 0x7ec31482d305aa 0x884786813a86df))) (q (q (w 0x21d455382610722 0x7ec673814906de 0x6140f287d30f8e 0x1ac01a85b9012a) (w 0x2761a68007013a 0xd4224838b04a1 0x13bc1b1413b813a 0x14140b68ecf118e)) (q (w 0x1ac0f980070a9e 0x96c01a809d0b42 0x5b412741858276 0x27428b8035030a) (w 0x1c09d825b012a 0x1c03581bb0277 0x374a0c2c0350b72 0xd3c0bc80571b82)))) (q (q (q (w 0x228202bc0b51032 0xafc295805706d2 0x153c7338c9f063a 0x1ac2dc81fb03ea) (w 0x1c04e80350276 0xafc1b78e1080af 0x1ac0fa813b1dd2 0x2543e380350b72)) (q (w 0x61402b87ad000e 0x188426083b4816b 0x5b4259857506c6 0x1b6a0bcc5a11d9e) (w 0x2d40bc41bb8a52 0x18a40c287c700ae 0x27400380950276 0x15e003854d006a))) (q (q (w 0x1dfa04ecc410efd 0x15c01a809d07b2 0x16e41128778813b 0x274003806b006a) (w 0xbbc0728f8a80d7 0x19c05980f70d6a 0x4dc0198aaf158e 0x1a0c0358771096e)) (q (w 0x1ae0038057006a 0x1ac01a808700ad 0x1de2035c0070a9a 0x1c035809d036a) (w 0x359c02b8035010e 0xba003c77300ae 0xbe16c82d5057e 0x226a02bc16d1785)))))) (q (q (q (q (q (w 0x19dc07982d30162 0x170c57a85890192 0x1546628371063a 0x1c1f388b500ba) (w 0x3cdc39f8e6e80d7 0x182c24185610e42 0x229c24c845100d6 0x1ebc1e08a5f022e)) (q (w 0x1c1fa87b10f5a 0x21e30d862918ee 0x388c38d81ff0155 0x1ac1ee860b0906) (w 0x229c26f845111e2 0x186c314800707ea 0x1dec59f83c1070a 0x2d0436e8bac80d7))) (q (q (w 0x1aa04ec1170436 0x21c265877718ee 0x1404121860080d7 0x20ac2018b69017a) (w 0x7cc2b2837114a2 0x180c2c48d3f0b86 0x114423783c118ee 0x20bc15889c68157)) (q (w 0x22d402880ab0cee 0x297c453846f0932 0x1eb43d783c1022e 0xf9c20c86530f62) (w 0x1ac003861b18ee 0x331428e8ce48157 0x15842e1860b0dd6 0xad40fc8a510aca)))) (q (q (q (w 0xf1418087530606 0x229c26f846f08a2 0x186c31483f50c06 0x31b205ac3c1000e) (w 0x1b6c35186d114da 0x19dc2c48df31d32 0x2f616982d505b2 0x1a8c0fc8f990dbd)) (q (w 0x29fc4938d910ea6 0x22d402a805d017a 0x1c1f383c1016a 0x2bd205ac1170c36) (w 0x4de18e834512d2 0x1dea09dc0631bad 0x1a54055806b016a 0x1ddc2658c770c06))) (q (q (w 0x3a6400286a280d7 0x162469f813f05ea 0xf7435d82d30cea 0x45c45384990436) (w 0x1bec190884a8157 0x37cc1b88e991056 0xb4c33a85890b86 0x4fe24c84510ca6)) (q (w 0x12b415c83550905 0x7e438f87290db6 0x249c6c887531f56 0x1c1fa865314fe) (w 0x5e608b88a708a2 0x3a641c786fb1095 0x183c760895d1056 0xb4c09f86730fc2))))) (q (q (q (q (w 0x1dc405580b502f2 0x126445a805500ba 0x297c1e088a708a2 0xf9c20c83f50ca6) (w 0x45c63b806b000e 0x175a035c7770ef6 0x8d405acabf060e 0xc741d288f306ea)) (q (w 0x180c0728c1b11b2 0x1c30d8c7707ce 0x15ec035877b02d2 0x1ddc265806b0c06) (w 0x5c002813a80d7 0x5e1d88b35116a 0x3f5c48882b70139 0x6ac74c409d822e))) (q (q (w 0x272449383051132 0x2d0404e80b10d46 0x1ed4478821b1fae 0x71a09fc1170fc2) (w 0x24a4146858f1fae 0x16e43298117027e 0x1ac0038ba50eee 0x5a65d28006827f)) (q (w 0x10f20bcc3190b9d 0x64a024cda30092 0xe7a0c2c133090a 0x3e445a8ac5026e) (w 0x1c1f383f501ee 0x12469a84e2836b 0x8540bc81851b46 0x104a0bcc3e70eb2)))) (q (q (q (w 0x3f141e6807d0112 0x101421784950eb2 0x5e42d383330cc2 0x23c40da805100c6) (w 0x5a400383e70a82 0x1ac3bc81170ee2 0x1fd2031c777027e 0xb4c33b860f057e)) (q (w 0x37ec0648771103a 0x1b8c1d28cd30efe 0x1ac21f83e71106 0x1ac00384c3000e) (w 0x1014109898a80fb 0x37ec21f881b00fa 0x1ae00383e700d6 0x1f618e84050169))) (q (q (w 0x45c47880bd07b9 0x1dc43bd83850782 0x1ddc035861b0a2e 0x1bc4002878c8113) (w 0x22d40fc805500ba 0xafc08b8859051a 0x1ec43da83c11252 0x22400383e70ca6)) (q (w 0x45c47880aa800b 0x2d634a80ab870a 0x5c35b40bd8c06 0x6ac0d18ec105aa) (w 0x3ba449482bf03a2 0x2f43f38795022e 0x224002800707ce 0x24b4075881c800b)))))))) (q (q (q (q (q (q (q (w 0x20c52981a90c7a 0x1f6477489a3016e 0x1a5403580050f5a 0x242a002c6030112) (w 0x23cc5d380a910d2 0x64200bc5050c36 0x69c097850f037a 0xa3c0078ba70462)) (q (w 0x14c419b85af0cd6 0x22f40648141087a 0x177c1f38603103a 0x22441698505000e) (w 0x141450280170d2a 0x180c002853915d2 0x16003806b07ce 0x254c169814119b9))) (q (q (w 0xcc421e80c9103a 0x5e00383e70b5a 0x10fc00385df07e1 0x16003800500d6) (w 0x180c2bd806b07aa 0x177c4f24083800a 0x1403580831bf6 0x7e413f4005800e)) (q (w 0x229c1e085cd0b86 0x3a041c11714be 0x10a400740898bbe 0x10f470080dd060e) (w 0x11441b8807d1056 0x297c453808308de 0x1428b86530832 0x1c03583e717d6)))) (q (q (q (w 0x1f63bd8777022e 0x10fc40d89df062d 0x58c6aa408387ce 0x2e9c115800f0153) (w 0x28142888ced0c42 0x14e42ef81330a0a 0x1ac002808300fa 0x254a002c00707ce)) (q (w 0x5ac0d3406b94da 0x142d083ed0cc2 0x57425f406380c6 0x1f66b5850509c2) (w 0x2bcc5d9813513c9 0x6942d4815b109e 0x140428f4083890a 0x19dc11685891a02))) (q (q (w 0x22a4041892b034e 0x1c00283e705ce 0x20c2bb85828107 0x1f8446e8501090a) (w 0xc741778005174a 0x1c1f380e51836 0x185400c832a8107 0xa343788dc10ea2)) (q (w 0xafc182830103a2 0x16e4089825b0ca6 0x306c6d9810f000a 0x394177800707ce) (w 0x140c480630106 0x140c4880f00c6 0x4c44f2408380c6 0x89c20282c904aa))))) (q (q (q (q (w 0x20c05ec0e7050a 0x1e9a031c00700c6 0x19bc311842f090a 0x10fc1f388830b4e) (w 0x121c2ec40838d06 0x1c00280630106 0x35f458b85be800b 0x18c7cb87dc80c7)) (q (w 0x186c04386770b12 0x142a6800707ce 0x1ed405a87e68107 0x369c3ee40b58c06) (w 0x21c041806305a6 0x1c1f380b50c36 0x18a041c0050a9a 0x1f643d687d30c36))) (q (q (w 0x153400383e70106 0x24e43d84063800a 0xb8c05587dc8107 0x20e002854d0106) (w 0x20c3d682e30fa5 0x142a686030d2a 0x3c1a031c0630c52 0x1ec4041c3c1022e)) (q (w 0x284439a408787ce 0x25140338f07063a 0x5c47983e70782 0x18c00280070a9a) (w 0x1c2a68087016a 0x24e43bb877b000a 0xbc0ba4017800a 0x1ddc00b877a805f)))) (q (q (q (w 0x1c1f38082802f 0x18e3bd80050a9a 0x25540a080e5106d 0x18c3ea82930406) (w 0x5c00286030a9a 0xec446486a8802f 0x3c1c09b8ec10346 0xfd415f8117195e)) (q (w 0x142a6800707ce 0x5c5d2877e80c7 0x5ba031c063000e 0x17e402682ed08e2) (w 0x39460d8b0d106e 0xbc3d6829305de 0x1f6400283e70c06 0x1c00b8ba500c6))) (q (q (w 0x2fc35786fc802f 0x24c09b80011f82 0x2b1c7838a95036a 0x1c1f383f5022e) (w 0x5c002854d00ce 0x16cc07a40178eee 0x143548067060e 0x1b8c18e8dfb0192)) (q (w 0x162658007002e 0x1e6a00bcced157d 0x2c243638fab012e 0xd1c63c402f8866) (w 0x18e26e83b1009b 0x20e56181190549 0x21e34e80931e45 0x1c5420c802f122d)))))) (q (q (q (q (q (w 0x1e0403180bb01f2 0x3e402e80550e2a 0xbe3b980051a8a 0x18e6cb864907fd) (w 0x25e32b88d70cb9 0x190a017c117005d 0x371c2cb83210bce 0x2d65808dce8157)) (q (w 0xa040d4822d0bb9 0xac26e40dd84fa 0x165c32e40e78782 0x24400741318946) (w 0x4de0e98ae6826b 0x209c272857f18a5 0x58e2b98412827f 0x209c27284c108a5))) (q (q (w 0x33343b94169953e 0x5d63c982890ee2 0x314c2d185850595 0x209c272882d0cf2) (w 0x2cfc07341798016 0x1e0426884770ef6 0x1dcc237817502f2 0x5a40bc40e78efa)) (q (w 0x5e622f8d2282eb 0x2ea4248823505e5 0x6261f384411616 0x11bc3be800b01ce) (w 0x68e056850e81cf 0x11bc086c10d04e9 0x39c3be8383036b 0xb4c06e8e0481cf)))) (q (q (q (w 0x436086838281bb 0x15dc09781cb0a29 0x26c4c741bd8422 0x17dc0248bb2838f) (w 0x39412386730f4a 0x12633f800b05de 0x11bc314810d0ef9 0x153c2b98732821b)) (q (w 0x2c3bc41cb8a0a 0x1dca0f2c77d03a7 0x1e020dac77d036a 0xe0c3bd817506c2) (w 0x39c23781b507ea 0x6220bac1e50efa 0x2b840d341b58016 0x204c21585f50c3e))) (q (q (w 0x1a140da8f750ab6 0x7e40c487c283f3 0x1df4086846f0016 0x132c024410d82ea) (w 0x18ec086404982e6 0x157c13440e781ce 0x5d63258f2c821b 0x13d4349875d0731)) (q (w 0x6263408103096e 0x18320fcc4010901 0x13d20fdc2db05d2 0x3406f41ff9f46) (w 0x1245bc40df8016 0x896186832a8427 0x626221800b0311 0x7fa118c28908e5))))) (q (q (q (q (w 0x6d43b941ff8aa2 0x19040b28c7c846b 0x10ec2fb85ff1b32 0x12e407284f5086e) (w 0x5cc34384430016 0x1ddc237877f16ae 0xb4c25c8e0c82cb 0x1dec29f8c030b16)) (q (w 0x110c4b887711166 0x5d2121c00b0ef2 0x12dc0c484f51ec6 0x1e020bac4430d02) (w 0x1ddc0ba81650486 0x4343bf416588de 0x6260b287770886 0x1dec5f882310ee1))) (q (q (w 0x6243bc87811166 0x1ddc221817502ca 0x2c073846f046a 0x264c286836281cf) (w 0x1df20b2c6890336 0x47c63d40e781ce 0x71c0ad828082eb 0x66e16185348313)) (q (w 0xc420e3cead0f89 0x2fac0444235803a 0x12d42ac424387ce 0xc3460e424f895e) (w 0x9d619084a884a3 0x9fe15d82c30db5 0xb6c60980cf07b9 0x17fc02282828597)))) (q (q (q (w 0x592022cdb31836 0x59621f848d049e 0x1dea087c045021d 0xa0e59f8777123e) (w 0xb6c3c2886306b5 0xa0e073828285c7 0x297a174c77d0886 0x39408742ed81ce)) (q (w 0x5142078180821f 0xc5e0a58524828b 0x181a176c2ed0ef5 0x3a195c6790abe) (w 0xd1e5f380a502b2 0xf610386790079 0x1f4c3ed853d03f5 0x157c14482690f5a))) (q (q (w 0xba4176800b08e6 0x4343ea434d8efa 0x434195834c821b 0x43617682e90efa) (w 0x1dfc195c8970f01 0xd562af8be0869b 0x6d424a84cb05d5 0x4341a683550efa)) (q (w 0x6d63be80e705d2 0x1f12175c8f90f79 0x23e43d4436191f2 0xa24175836117e2) (w 0x39c3bf800b08e6 0x6d43be810d05d2 0xbac47c87be85d7 0x6d4086877f01ce))))))) (q (q (q (q (q (q (w 0x2f8447c87ba85d7 0x1dfc0da82eb0abe 0xba43be80e7021a 0x3dc4062410d85da) (w 0x2f3415482f30012 0x1f6c7bf87ad01ca 0x3161f3800b0fa6 0x362c246824f1155)) (q (w 0xf9c0628a41036b 0x12d4157824e818b 0xaa6073832a849f 0x1dfa157c4c30ee1) (w 0xbb417480c50552 0x13f2062c10d0efa 0x1ecc0ff42a9875e 0x307a0ffc6870832))) (q (q (w 0x1a1c25c80670552 0x7fa154c1d30b16 0x74c2c582a90176 0x3e443bd87810efa) (w 0x43406287770016 0x74e3be82e905da 0x1dfc15f8d451141 0x31606280e703a6)) (q (w 0xe844de827102e5 0xa0c00584b70d02 0x1df4174810d018a 0x43644b877e818b) (w 0x38520e9cf711799 0x4bc0c385150b6e 0x7fe0d082110aee 0x9c60c88a15030d)))) (q (q (q (w 0xa0e0e18f150379 0xaa63f188970fc1 0x1747dc86a3042d 0x1fbc07980f90196) (w 0x7c410d811711e2 0x3bbc54c81d28197 0x110406580af02b2 0x126405783468197)) (q (w 0x1ed415f84db1142 0x2c22082a90196 0x4343ed40cb822e 0x25640bc82890196) (w 0x32e2ad88b30882 0x225c5e98f8f0fc1 0x1f12086c00b0fc6 0xef20bcc8011f72))) (q (q (w 0x393443181310f0a 0x45c3e187ef05b6 0x5e415a8f75057e 0x1dc2086c117021a) (w 0x32c08687930512 0x26c072818882f3 0x2c3da828903fe 0x22141b041898ab6)) (q (w 0x4340bc8189057e 0x32e45987770196 0x156c2208d230699 0x45c6a280f8821b) (w 0x32e08680cb00ce 0x32e06588b30eed 0x4363d485cb0f69 0x5e63e984c30f5d))))) (q (q (q (q (w 0x3143be80e70195 0x39e2208d3c8197 0x32467b80090675 0x145407984930636) (w 0x70c108812f06e6 0x5a46a28573153e 0x45c268867f0016 0x311a0b4c45f01ce)) (q (w 0x86c0d481bd056a 0x5a408688f10386 0x134433f8b790512 0x84c22f80e7022e) (w 0x4363be80c50196 0x19fc14482830f59 0x22cc3dd855b16f2 0x4340738b790092))) (q (q (w 0x1263be80c50196 0x3a8c7d5832506a1 0x3564405835b0162 0x34c1e084d30f22) (w 0x134c06b8d58818b 0x126c23d80c48197 0x35e75180f2818b 0x35a073c5050345)) (q (w 0x1e441a8835b00aa 0x35e1918117173a 0xd6c7d58ea312ed 0x45c5ce849f1ab2) (w 0x2e4402e89c2821b 0x371c23d835b020a 0x5a608b86111102 0x202432085f51621)))) (q (q (q (w 0x5841778c590a62 0xd6c7518ac68313 0x262426e8c170772 0x68e08b81ef0942) (w 0x18444428cf10c61 0x9040d9822483a7 0x7fe15f8ef910de 0x1452109c1611e55)) (q (w 0x4bc2bb81711e6a 0xaaa097c4850aae 0x2dc43c0417186e6 0x36aa10bc77b0ef2) (w 0x1f4c3d682258a7a 0xaa6144822e8507 0x1243ba800b042d 0x168a155c7770efa))) (q (q (w 0x29e2174c4cd11e6 0x14f4191861b0cf2 0x2a8417782e885d7 0x194c17580d30ee2) (w 0x1de43bd80a70cf2 0x1df402487750016 0x31426f42e98556 0x14f406983c1100a)) (q (w 0x31608b800b0ef2 0x1bc008841f1181 0x35c06480cd01a2 0x2e744a28b9f0512) (w 0x1de429e83230782 0x1dd406287710016 0x1dec08b877d0092 0x1ddc17482ab0efe)))))) (q (q (q (q (q (w 0xa24222847280df 0x40c1e88be2818b 0x3c8438740d78d02 0x1e02155c2030b16) (w 0x14f46d5855f1062 0x111400587790eea 0xd7c1448771014e 0x13fa174c77f0ef6)) (q (w 0x1a6415a83d10df2 0x14643ac82690a0e 0x2bc22287b30d0e 0x29c174877b09ce) (w 0x1243ba877f133a 0x1e02053c06f0efa 0x1de42228bf106aa 0x1df406287710016))) (q (q (w 0xafc4008772818b 0x32a4424878084d3 0x1de429e82890abe 0x31413487710016) (w 0x29c3be80490eea 0x74a062c77b00de 0x1e02134c39b1e42 0x224c3ac826901ae)) (q (w 0x2c3bc877b09a2 0x1dd415f844507ea 0x1df4053806f0092 0x12946058f8081af) (w 0x300c16e82d70736 0x3012134c2031c42 0x11bc3ac811b07a2 0x1a0408188f90d82)))) (q (q (q (w 0x2c3bc82690f02 0x31406b87730ef6 0x1240378775014e 0x111c118406f8efa) (w 0x43416686da814f 0xe9c05b80b10d3a 0x86c40588f11682 0x1ea2062c117057e)) (q (w 0x1243ba40a7814e 0x3a634580e881af 0x1e445ce8ec106b5 0x305406b410381a6) (w 0x8c64308812821b 0x2fe416987550af1 0x2ca43be80d700de 0x4343c0877f00de))) (q (q (w 0x1f14223883084d3 0x117c02482690f86 0x4363be810d00de 0x1f6c19180c5129d) (w 0x3a8c08140c58fc6 0x1ddc06b811711e2 0x40e08680d702ee 0x34147e485a71175)) (q (w 0x4365948cff1652 0x5a2081c1030ee1 0x1e020b4c4a1048a 0x117c2228b2d182a) (w 0x1dcc06b877d00de 0x117c62e41778206 0x5dc3d4806f0efa 0x40e3be82a90206))))) (q (q (q (q (w 0x40c06b8f1d1339 0x1eba081c77d0552 0x1df406b800b182a 0x1e40b487ac82ef) (w 0x40c342868b1dfe 0x5dc3be80d700de 0x45c60a87ac80f3 0x1bc081868b00f2)) (q (w 0x1eda03cc77d01ae 0x2c03c89b7018a 0x40c345867f0b72 0x1e606b806f0efa) (w 0x1bc08186850efd 0x4404740c58efa 0x37413e86a30bf2 0xb4c08280c9019a))) (q (q (w 0x24a4122898908f6 0x2c3e984a11102 0x208c07940dd8512 0x5a62508804820b) (w 0x69c0968025030d 0x56c0478415085e 0xa042fc85ff045a 0x2bc0b480c904fa)) (q (w 0x24a423782d3020a 0xafc144845f1102 0x1a2c03c80c501ba 0x35c3be810300de) (w 0x1bc081868b0eee 0x2ec0ff408f8efa 0x12404780a701bb 0x1bc081868b0b72)))) (q (q (q (w 0x18443be807904b6 0x40c3458b3f018a 0x19fc3c0877d00de 0x1e63be806f0206) (w 0x1dc2047ca270fe1 0x1e406b81771856 0xd8c6768ee0814f 0x1bc5bc87e2818b)) (q (w 0x5cc053877d0016 0x2de43db410380f2 0x1df403781031856 0x1e40b980d7014e) (w 0x156c62e8776814f 0x68c037877d0d0a 0x40e06b807903ca 0x2a5406680d10c99))) (q (q (w 0x129425381d2820b 0x56e16b8dce825b 0xafc07588a30fe1 0xafc082812d100a) (w 0x68c1fa81030efe 0x1dcc06b807903ca 0x3341ed808e8207 0x79476e87411c3e)) (q (w 0x1e406b81030176 0x40e2538dc4811f 0x32bc082cb910ab9 0xc8c08b8067191a) (w 0x35c03c81e50a8a 0x1ef408487d2825b 0x1df4037800b0fc6 0x1f6a084c12d011e))))))))) (q (q (q (q (q (q (q (q (w 0x19c2074c7c501d2 0x3142fa850117ae 0x19fc177826d048e 0xc8c04780e90a8a) (w 0x35c03c80a70212 0x3163be812d00de 0x1dca074c1d90a45 0x23c3c040c5818a)) (q (w 0x111c2fa8a92811f 0x91c1b18d3d1dc2 0x12433f826d05de 0xfd4053806f0efa) (w 0x169c49082e68093 0x124047406f8c8a 0x3140f28741060e 0x432024c07901ae))) (q (q (w 0xa7403540798cfe 0xb54478806b8db6 0x226418081ab03a2 0x8f2047cfd7060a) (w 0x6cc1cb40a786fa 0x8f400c80b11686 0x66024821b1132 0xf92062c1ad1969)) (q (w 0x1b0c28185f31a16 0x1e8c3b840d7824e 0xe41a841098ef2 0xdb459e403980aa) (w 0x1d2c01584a30dfe 0xf0452f8967114e 0x12459c877b022e 0xdc4015410d8f02)))) (q (q (q (w 0x162c52f88a70e4a 0x1e043bd81170092 0x229a015c777021a 0x4361e0854d1e26) (w 0x4b60fb8ddd1d61 0x1d4414b82bf0de9 0x184409682a30176 0x5a6024854d00ce)) (q (w 0x140b9c07f0ee9 0x2cf4009870082ef 0x1240bb80348027 0x1dd20bbc02b0efe) (w 0x22c0c3c049000a 0x22e3bd81770056 0x247a0b9c1730efd 0xc1c08b8ac70e56))) (q (q (w 0x14225803514d2 0x153403386030056 0x3b5a015c0490116 0x3b0443980290162) (w 0x1dea014ccaf158e 0x3640bd402b8056 0xf8467a408b8006 0x246421283b30776)) (q (w 0x254c0ea84fb06a2 0x34c5fc80b101e2 0x5de0248547118a 0x2662015c02b0eed) (w 0x1ed20d1c31f0766 0x2bc665831513ca 0x12d4064836301e6 0x10fc4f086e3170a))))) (q (q (q (q (w 0x746665877e8367 0x362c3f184b91f29 0x10fc7eb877f0596 0x1ad419b813483cb) (w 0x3cc02a805d02f2 0x332c6c580af01f2 0x7940d985d309a2 0x90a09ac3f509a2)) (q (w 0x20720bccd130972 0x24441a982f701de 0x332c68780af060e 0xac3bf80490a8e) (w 0xc7425c86e281df 0x174c68783070696 0x1242a384d101de 0x372a077c02b07ea))) (q (q (w 0x3bc1d7877f091a 0xac09a81130056 0xecc1dd804c81df 0xaf420487c4809b) (w 0x23c16583dd056e 0x7e209ac8f11fae 0x1b0c36485030e46 0x365c1fe836d024e)) (q (w 0x1ad410f879b07be 0x1242a382510072 0x17402640398176 0x3e440b803900aa) (w 0x4d43b980bb01e6 0xe6077802b09a2 0x151c10d8015006d 0x159439940158092)))) (q (q (q (w 0x162428280ad0b86 0x1de402485470212 0x162404b4037802a 0x26bc05d87810212) (w 0x5401b83b30776 0xe426887730176 0x563ba802b01de 0x32401bc31d1709)) (q (w 0x2bc18380f50d52 0x19c21f8ccb1a1e 0xad4183809e8073 0x17146da83fd0aca) (w 0x1ad40ec81d507be 0xec1e983871896 0x1dcc05d8f4f1cd6 0x48c090811f12aa))) (q (q (w 0x1242a382031ea6 0x13401c8774809b 0x1dfc024802b002a 0xb84139806a802b) (w 0x184433188f11fae 0xafc04782ae809b 0x30e4161806a811f 0x11bc27c406b9222)) (q (w 0xafc3468781110a 0x10fc31480490c06 0x27ea047c08f0226 0x16f437089dd18ae) (w 0x109c44286fb0726 0x3b2c5a789371586 0x27e3088663057e 0x3be04787d107ea)))))) (q (q (q (q (q (w 0x113c12e835700c9 0x1d8c391847f08de 0x3b2c61f868d110a 0x184407782bf022a) (w 0x180c1fa808f0fa2 0x18a4024854709a2 0x49c72785f280cb 0x1ad410f879b07be)) (q (w 0x3cc07c805500ba 0x27c30886630176 0x1b4a026c015009a 0x23e3f187c5015a) (w 0xac00a8065009a 0x113c1e88c90809b 0x1a440e985510ec2 0x109c17c82d71d22))) (q (q (w 0x4541298c3f0d1a 0x180c3088663057e 0x194314854709a2 0x44c024802b002a) (w 0x54032808f009a 0xdc354404d8056 0x1de201bc417060e 0x19b401b848b058a)) (q (w 0x3246a2843f07ce 0x12456380f7015e 0x1d440dd403780ce 0x11c0a382de80cb) (w 0x2c4075895304c6 0x11e10d853700ca 0x18440968663055e 0x134015803700ce)))) (q (q (q (w 0x1e040248547002a 0x1960b48772806f 0x1d44739808d1001 0x1bc4775408d8176) (w 0x18ac10f8d82811f 0x2c7435a8e7114ce 0x48c686803b0766 0x23c0fb8f5305a2)) (q (w 0x1d440cd87fb0a8e 0x34bc04680490176 0x5401b80650f8a 0x563ba804d00ce) (w 0x1b1c7d5821f010d 0x15402e88570db6 0x162c07c80f3122e 0x332c0fd85d2806f))) (q (q (w 0x151c2688037015e 0x13621f83f50092 0x245c2e980af1995 0x1340ce80c50032) (w 0x162c024854709a2 0x6dc5b5401987ea 0xb7479f83b30776 0xda026c547020e)) (q (w 0x1dcc05d8917018a 0x151c268804d0032 0x1ce200cc58b0092 0xde07c805500ba) (w 0x1247bc828b0481 0x19405781d080cb 0x162c0248547018a 0xac00c8774810f))))) (q (q (q (q (w 0x185c13a4019802a 0x162c16d86ef13f2 0x147c3138520811b 0x8f417b880c811f) (w 0x23404785ef0bce 0x376404b86df0e5a 0x1342c5808d8a8e 0x1dca047c04909a2)) (q (w 0x3ac60985d31996 0x134404780af0176 0x21c6a28064811f 0x1242a3808f018a) (w 0x23402440878b16 0xc9c7e0408d8b16 0x3c4077c6a3011f 0x23405d80b70162))) (q (q (w 0x37642a386df0df6 0x1dd2046c58b0092 0x6400a802b010e 0x19606280648033) (w 0x245a00cc0190f01 0x2ec04f4087857e 0x1e1c0464087810e 0x1e0404386110cc6)) (q (w 0x54015801909a2 0x21e19383168033 0x31ca032c58b00c9 0x80c60f8a2d0776) (w 0x1a943a180d90f36 0x1d1442b86df0dc2 0x335c03380f500ca 0x1342a3858b010e)))) (q (q (q (w 0x3d4a046c04909a2 0x1a8c1018dd91f3a 0x13404680b70162 0x151c2c5808709a2) (w 0x5401587810092 0x177c5c040158032 0x560c380148033 0x54026c0530efd)) (q (w 0x38fc34e40538092 0x9dc3f740878da2 0x1fba046c4190702 0x41e20c8d6100fe) (w 0x3cfc42b82ab1a75 0x3b0c2f785e7047a 0xe6c3ad80651442 0x14c04681070b16))) (q (q (w 0x12400a85470056 0x3eac2dd835280cb 0x1b6c11a847f1a2a 0x3b2c21386fb0e46) (w 0x12415f8547012a 0x1f8a046c5670ad2 0x87c08f808d01ce 0x7c411e82410aca)) (q (w 0x1d4426882bf1df2 0xb440ea8d8e811b 0x33404386db1cda 0x66c66d8e1f01ea) (w 0x151c0468067010f 0x1fc2046c0490ea2 0x17c45b4875b19ea 0x8f42b38cc30bde))))))) (q (q (q (q (q (q (w 0xc8c15f8ef903e2 0x1344032808d019b 0x1572032c0150056 0x26e4751808d81da) (w 0x14c191858b1d86 0x5404a802b020e 0x19405b80490a8e 0x1c1c4e2834e80a7)) (q (w 0x25415181079192 0x2212084c0490a8e 0x3b2c04f8c3f1c4e 0x1242a38095057e) (w 0x5dc379409f8c22 0xeec2b381fc8227 0x25408481070c2a 0x1240d180670a8e))) (q (q (w 0x134404f87808213 0x5403280530056 0xd420c817280a7 0x19600a80530092) (w 0x27e2b280e70ef1 0xfa45c7820f0aa5 0x16b46b4800d02fa 0x1e8c3c785331b62)) (q (w 0x58428285df015a 0x48e15f82a0801b 0x134432981130ee1 0x106400687788227) (w 0x48c0898049006a 0x19400a80530056 0x151c3a88086801b 0x1c3201ac0670092)))) (q (q (q (w 0x97421085f31722 0x8dc084861307c2 0x2dc0248f530472 0x3401a82030162) (w 0x19400a80530ca6 0x16346348d48801b 0x26e4741825d1366 0x151c04a8805143e)) (q (w 0x41201ac0490646 0x2dc046405381da 0xd406880cd1d46 0xc8c2a38095057e) (w 0x2dc02940358092 0xac2688034810f 0x360068065002a 0x11a00acbeb001d))) (q (q (w 0x343bd402b9982 0x1adc0ee8a46801b 0x305c2308d8513de 0x1d4419185410652) (w 0x207c08340358092 0x118401a8707016e 0xc8c2a08329182e 0x1752023c04919c2)) (q (w 0x1dda032cd8b13ca 0xbc3dc408d8796 0x1dc2066c0490f76 0x17243bf408d811a) (w 0xad405340d1801a 0x86c06882db1826 0x5d40ed408d811a 0x50410a819081a3))))) (q (q (q (q (w 0x1f0c36088950ed2 0x86c0ed811f01a2 0x1de41478d45090e 0x1240068603011a) (w 0x143e4408d8ee2 0x143c040d18fc6 0x1dd2082c04901db 0x426024810781da)) (q (w 0x844109408d811a 0x1ad43cd811f0a16 0x14402a805d0192 0x121c12d80f901e6) (w 0x3dc419834e8227 0x1c1c5848c928247 0xee40918fab0e92 0x7141838b350026))) (q (q (w 0x45c08980b70162 0xf9c3bb825b0b72 0x1de42438161037e 0x4e046800d0efe) (w 0x124009802f0eed 0x1942e940138eea 0x19612d84d107ea 0x5840df86890755)) (q (w 0x1943bf800d090e 0x1dd404680130ef2 0x1f3c21687d08027 0x1240688487020a) (w 0x4e006808d0026 0x29fc72081cf0a35 0x86c16d8903111a 0x222032c771167e)))) (q (q (q (w 0x10f419b86b50122 0xd2406484dd0932 0x3e4079805500ba 0x22612d83e7022e) (w 0x5c57888ff1209 0x5840df850502d6 0x23cc3bb8089015e 0x1940b08023037e)) (q (w 0x4c3bc80490a72 0x1f6200bc775001a 0x72c3e740238396 0x5c0668023005e) (w 0x5e00687790092 0x5e2011c1650ee9 0x10c3da402f887e 0x8c01787ce8087))) (q (q (w 0x1a241a182a68047 0xb8414a8072805f 0xff40de85e9034e 0x30e43978125056a) (w 0x14e4366880111ce 0x141442a80430176 0x5c011802f0f86 0x14e400680490ef2)) (q (w 0x24cc7d640138026 0x1430d867b1772 0x143e740178f02 0x34402480170fde) (w 0x13400680130092 0xc7450c40138092 0xc1c0bf86a90282 0x15cc63d8e87023e)))))) (q (q (q (q (q (w 0x3400bc0670a9a 0x1dfc3bc80490026 0x166c24e85b48027 0x18447608ac1107a) (w 0x2c426b80d68047 0x244444c8885016e 0xbe04c821b0c22 0x1c1438483590ff9)) (q (w 0xc058806a8087 0x67c38585f30086 0x8c01782bb04fe 0x26410d85630e8e) (w 0x77a017c61105c2 0x23c43a387491d4e 0x184417080990046 0xbe1fa802e8047))) (q (q (w 0x239c23c8c3900c5 0x26401780cd0176 0x342dc80130eee 0x6a46e7402f8ee2) (w 0x22141b880e50426 0x94c16e82d7169e 0x1f4c3e38487057e 0x342dc802f035e)) (q (w 0x8a017c0130c22 0x153403384bd0056 0x342dc87710092 0x8e3bb802f0026) (w 0x184454d8e9b0301 0xdc410c80b48057 0xa4c44282d304fa 0xafc12982d7169e)))) (q (q (q (w 0xac308860301ca 0x4c024854d00ce 0x6bc3e3800d0b72 0x8e009802f0046) (w 0xbe3b8865f0025 0x1dca021c61101b9 0x1362dc80430986 0xdc42138d851b9d)) (q (w 0xafc4428611169e 0x177c5c0821280c7 0x1ee43e4848702d6 0x16e40178043009a) (w 0x8e0118013001a 0x94c442837102b5 0x12f401582bf169e 0x16e4011854d00ce))) (q (q (w 0x1240098611001a 0xae0d787ac8047 0xdc42138d850b81 0x18445a782bf110a) (w 0x6a400c8f2a805f 0x1eec702848702c2 0x94c0d78e270fa6 0x2d3c15f888506e2)) (q (w 0xbc60a802b0c22 0x74a00cc5b90086 0x3ac2f88a7d1a9e 0x389c702828d004e) (w 0xdc412982d700c6 0x18445a782bf110a 0x10c00c84d1004f 0x25401340198b72))))) (q (q (q (q (w 0x8c00c854d035e 0x4c024800d0b72 0x24a47eb863c8033 0xafc77488590356) (w 0x640844023822e 0x121c2828852804f 0x32c500402b8b42 0x1c1c05b80b11722)) (q (w 0x3b04119835b059e 0x1f4c08b8b9d03de 0x8c2c74043857e 0xac0c487ac8047) (w 0x121c3c085a10046 0x4c00685b90086 0x8e01384190032 0x1de413280190f01))) (q (q (w 0xa2011c00d0046 0x38e402b4029822e 0x1ddc3c086830b42 0x9c01187790052) (w 0x4e00680130032 0x25a00cc58902c5 0xc8428e83c701fa 0x3eac3978353069e)) (q (w 0x2d0c389872d03be 0xadc4e4809d0db6 0x24444818a7f0362 0x86c0eb82db03b6) (w 0x8e02485190a82 0x9e20782dd1b21 0x1ad415b821f0671 0x205c0798023006e)))) (q (q (q (w 0x45c07c805d00aa 0xa60248541004e 0x3640008f391559 0x1242a08fab01ea) (w 0xc025402b8d8e 0x1b6c35286c70056 0x3c8a001c0130dbe 0x1cc436286b90116)) (q (w 0x2ac4254814f0e4e 0x17ac2f386171c1e 0x166416e865d0cb2 0x16e401480230a82) (w 0xc0248013001a 0x199400685b90046 0x12e45db40038026 0xfec23784590efe))) (q (q (w 0x343bb82af0ee6 0x205c3ba823d0be2 0xa40118003057a 0xe00685b90026) (w 0x2dc7dc88f11ef9 0x150401381170162 0x1bec18840238092 0x4ec7028dd50246)) (q (w 0x2dc05d8859124e 0x150401381170162 0x23a014c0490046 0x1b6c37d86a31f56) (w 0xa415b89c90057 0x9c05880b70176 0x29ea014c0490a82 0x54c6328521068a)))))))) (q (q (q (q (q (w 0x150402a8ea70d9e 0x107407b40378092 0x6ac11d85ef006e 0xa415e875310b2) (w 0x45c05880b70046 0x8e0248541004e 0x30447208f7d014d 0x2dc10d81d705b6)) (q (w 0x1bec07740278162 0xb74702813b0053 0xde2a08301060a 0xae2a0802b0dbd) (w 0x1504015840f15dd 0x1dca015c2b70092 0x9c3ba8777055e 0x8c05d80490a82))) (q (q (w 0x342dc80130006 0x1ddc1578d448007 0x15040d780270eea 0x4c0248003005e) (w 0x124083800d0b72 0x20142cb85d08007 0x1504250832d1b5a 0x8e0248c1719c2)) (q (w 0x9e0248035003d 0xae024802b006d 0x8ec2f88053143d 0xac15e83050356) (w 0x150404a80b719c2 0x1822015c0490646 0x20141a78351094e 0xac08a80eb01e2)))) (q (q (q (w 0x16e460b80270046 0x8e02483230a82 0x1a5c37d80551f81 0x63a013c6c30d92) (w 0x33a42918a1f0076 0x49c11f85ef0be2 0xae02483230a82 0x24440bd81b119dd)) (q (w 0x1d4467080d303b6 0x33a40c78522805f 0x90411f82c30bde 0x402e834f003a) (w 0x1243a883230a82 0xb0c6c08ef6803b 0xbc00e80270056 0x150404a83230ea2))) (q (q (w 0x12400f804919c2 0xe54074859c803b 0x287c4dc85ed07c2 0x33841918541100a) (w 0x2dc02980278092 0xc8c2dc8023003a 0xc0248541012a 0x3682001c013001a)) (q (w 0x12a200ec1211ef2 0x147404b86590c2e 0xbdc17d872d12aa 0xc9c19087451392) (w 0x19c0a2801d158e 0x8e7c380490a82 0x1d1411e85ef1559 0xf1c71b8d968057))))) (q (q (q (q (w 0x12ec712869d1f82 0x1b6c37d87130e46 0x146433289c905f6 0x8c4cc86a906ce) (w 0x5140158f87158e 0x150403380f5003a 0x51401582bf0092 0x150400e806701ea)) (q (w 0x12e4087401d8092 0x16e400e81068047 0xc0248013001a 0x150401486de803b) (w 0x2dc05d80670092 0x211c07d40298162 0xa7c2cb845b0952 0xb5c30c8dd9124e))) (q (q (w 0xae15b821d157a 0xac01481211e99 0x19c0248541028a 0x7402481070162) (w 0x7a00ec0030026 0x1242a08095008e 0x330c0f8801e8053 0x1ec56384d519ea)) (q (w 0x26641c4874106ce 0x12401483230a82 0x2540148027010e 0x1504001801d0646) (w 0x342dc80490026 0x118c037816c8007 0x1a0c7d6854f0792 0x4e04d8ad2801b)))) (q (q (q (w 0x1f1200ecbcb11e5 0x9943bd401f800e 0x1f8a013c7810ef2 0xc296402996ee) (w 0x33b4017c1a70057 0x1384767885509da 0x1baa01ac0030a0a 0xb6c7dc83cb1c12)) (q (w 0x9bc2ce40378006 0x361c16c85ab19c2 0x34c3c885410646 0x177c3b5807c8077) (w 0x1e72021c003159e 0x99c2c88299007e 0x303c53e8d8714fe 0x16c06982db1a2e))) (w 0x1fc5490406 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,53),(2,17114521721),(3,17114497145),(5,2040039),(6,9408924972110761869353),(9,968374537145385126),(10,8523395679382683140228),(11,1139543212379021353),(12,9335137983168250765352),(14,76472712524401606229901462),(15,116556689252436),(16,12281348129),(17,69521536631052732615360553),(19,1013379192907939880),(20,9372031486708027474022),(21,124259512541371),(22,9187446939737511731252),(23,1017933926738804908),(24,38388006967750691788636218),(25,123703179010133),(26,1085494518219448360),(27,2576173062949496681909485180387368),(28,9335065929424986644521),(29,38085627934386446339334199),(30,77078356174456672470360277),(31,4686017992405383831593),(32,633893310382394418246206496801),(33,1148550411634516008),(34,569519521387219274612482367529),(39,1040450275608510599),(41,31435281421790037154111492),(48,136901613223976),(52,1040449721154461736),(54,75325540171817),(56,67706597951743497194602537),(58,38388006841619111534207008),(59,1824004581080956934),(60,1148557009912471765),(63,139102516093015),(64,1819516375891632160),(65,21104030036377219028752585192215216160),(66,29319771922438527444680721),(74,66527433515093),(77,12819292332),(79,90167269179432),(80,1139508573870653492),(81,8560307161585163599924),(82,122060287959187),(84,8560329705974397984808),(85,4686017986908496977961),(86,15638257704),(94,968391030154362920),(96,117107988783156),(97,117107988668468),(98,508967238012215341),(99,2109514216448831942524404567785476),(104,1035897191648772182),(106,16979255381),(111,9187446923794593243177),(113,119989651124386389173518340),(115,129757875568680),(118,14429438073),(127,224858516987950),(129,572024229798273103),(131,8456708182),(133,309510702520629220342969499668),(134,64987510981794959980830752),(135,69521425950588290358050857),(140,572025878662987793),(142,67707520536675951590867080),(149,4612154439521569939488),(150,38387896287282397079478280),(151,4888630230978719378005962217553960),(152,572013784035090494),(153,11073388584),(155,33854018585804027250221100),(156,11611185204),(158,5111736729969242351478857626861609),(159,1148557009912299735),(168,6789226075723525488672),(171,418881500093194260),(172,972895731307413637),(174,127005338427432),(175,100616522227752),(178,1139543211977138389),(179,65289927304959721205997600),(183,1035923583015108649),(184,633898146454990592246996566148),(185,117662039375993),(194,8892123368331013423144),(197,2576175541247722066829919339773974),(198,14362312789),(201,8560081975006121230376),(202,8560118003803140194344),(203,311998673296399811814290284585),(204,2535603291679103700820683603165228),(218,9335174021313736646805),(220,53803250067910460447424564),(224,37480869840641306955325488),(225,1153061708514386092),(227,9372081013107238641757),(228,633901773564531379452405776424),(241,574461306762619314506298589224),(247,53332153065504),(256,1121500773102043188),(258,31434100686038189754998805),(259,1148544363515281623),(261,132503030849576),(262,132503634845841),(264,132503030833192),(267,1144046262183272535),(274,572019281995948087),(275,12282388532),(276,12550823988),(277,12013690932),(279,140754199969832),(280,9445872508951737368740),(292,9335174030109627949108),(293,103916265185332),(294,1121499673590276148),(295,1013432526336352469),(296,57180309553157),(298,828760198978109492),(299,846774597487591476),(300,846777896022474804),(309,959370085729984564),(311,53332421566486),(312,574473698252265859756737200168),(315,572023680042459191),(316,81922609545268),(317,71335183493280218613456948),(321,69521499588911158178611287),(322,101717106917416),(323,136901614297140),(328,136351858475049),(331,62129386938409),(338,314473646348316744244521140240),(342,139100906020916),(344,139100905906228),(345,70123748560647611488903220),(355,9335173999871111905332),(356,828762946817654836),(360,62125628530726),(369,38386973823963630330634272),(376,70125519803913641005326388),(382,88255421988844984502124548),(383,14942299595601526964228),(389,4649047937567345532983),(391,1153058409375260724),(407,6612323053149397517788560641556486),(409,999917328870793351),(410,572010484829167648),(414,76775645027646455489609894),(415,1842018980529963016),(416,69825498636373),(417,1139543212379840724),(429,224306412503116),(430,123160135106767),(434,572017632728244265),(441,9445818460806594298020),(443,4686036006255144190012),(447,139100905914420),(448,139102583201879),(462,5192893616968319584908098972024982),(465,828762948495392820),(468,67076048461901),(470,1022420481855488052),(475,396184641297983610593089519720),(479,71939646596775302795026484),(481,53332622442513),(485,4685941425165075669032),(501,1022418281489924148),(503,56825564333197164900786197),(505,1148557009375387700),(513,1139542110049198132),(514,117107988676660),(515,1121500773101920308),(525,828762946682650664),(529,47834259382294),(536,1135039063399112893),(554,68727664525357),(556,1179681),(558,103366374359080),(562,1148557009912315956),(563,828762940240035848),(564,1044952223887433780),(565,1148557009911996468),(566,508963937866719277),(569,136903694680104),(578,16175145000),(583,34088551710742),(587,8560307180824805031988),(597,1085495068713132084),(600,959367887646138420),(601,72846562344937013403631668),(610,828762947891413044),(611,70125704383946569150660660),(615,1126024165952250003),(620,3394583760066339667988),(624,132506654711860),(627,1139547610023633044),(629,1044959371517657128),(632,309521886191296826383117172780),(635,116556286443604),(644,1139547610023633084),(659,572025879132758024),(687,16712015912),(693,1044962115666501687),(694,8560172056894273388596),(695,8560027909265772159036),(704,1139538264241578024),(728,309519165997400627436425879556),(743,9408924963312721362984),(749,436899747228983351),(770,136354543091924),(774,534855082268683806469490794558),(800,896320791733747847),(803,33551454891329966674599942),(805,136904298946775),(810,1085495066699866164),(813,1013428127954141332),(819,508967238012223533),(845,534855084593230303423527796868),(846,218254266122244),(847,3542202753600629358668),(848,213858904293420),(851,224851335888900),(853,3252501),(854,3099287203109908037636),(857,3252503),(859,3320765255823988736044),(861,62126098341920),(867,3252517),(869,3350821),(872,3252519),(874,15053106176229332672544),(877,217707194990636),(879,222105241501740),(885,4575067281746565644332),(887,69827176546359),(897,222657145061452),(899,217709342736460),(902,27381252195),(904,572025878998384695),(906,53332018831392),(908,139104932995288),(928,56630687858729),(934,80274080735272),(937,4161118240),(946,1819484489316114470),(961,436900296850522167),(963,69827377815599),(964,4132561616001506328620),(971,56628540153892),(972,1148554810351878184),(975,1144040757646008425),(1019,69827377741886),(1020,508963386433019940),(1027,12684369982),(1030,572024230469492798),(1034,103912372445239),(1040,1035951067718557792),(1044,1067469668241768532),(1050,4464621033075656753200),(1052,1148519072331612310),(1056,1121500773101895732),(1057,544997683157966889),(1065,8781695141208056848439),(1066,1085494518957334568),(1069,33854018585813373099032620),(1070,1148557009912398008),(1071,2576168110887034289502884068704300),(1074,4575283467173465800748),(1077,136903559790678),(1078,572008833883758630),(1080,38388006891179600975142974),(1083,9335137999664616996916),(1085,1085497265722130472),(1086,572019281593032745),(1087,8560307153885360767068),(1088,572010485164728352),(1090,69827377725500),(1094,69822679744544),(1098,69822679760934),(1109,9187478466036428349572),(1113,136905372737751),(1115,69825498636343),(1116,69825297047590),(1143,47833453879334),(1145,139103053717710),(1146,9999482902),(1152,69827377856604),(1156,69822679752751),(1158,91817744195634),(1161,62126433837088),(1162,11878760480),(1175,463918594536169513),(1182,91816804614185),(1186,62128917102633),(1188,508963386433019912),(1192,16912982191),(1194,57177826205734),(1195,4685981958661636341798),(1197,1013431976379195542),(1201,572025879736582199),(1222,4132561614353581309996),(1229,1044959372592316565),(1230,8322211925),(1239,29017724939481407440912404),(1262,69827377619015),(1276,4685981958661636407358),(1284,1153060609606951100),(1298,572019281995685929),(1301,2147663877),(1303,68722496970784),(1306,1139540462862303355),(1309,140754200436920),(1310,14228299911),(1315,69827377872958),(1329,12683968544),(1336,1837530776884428881),(1343,4161200147),(1344,572010485097603104),(1347,391851654649405462),(1349,13221855373),(1354,2751725590),(1356,14429642884),(1367,46731995906053),(1373,69825297080375),(1374,8523595835),(1375,990910129817288852),(1376,572024229395554336),(1377,69827377455136),(1379,2751725588),(1380,30239321489415),(1385,968378385771675814),(1387,572024229395554366),(1389,76170591758970140204089492),(1395,33854018585804027250196524),(1398,222105241526313),(1407,1153060609002537147),(1411,1824027674583752780),(1412,1783495277937418316),(1413,1121517267924459668),(1422,414377900196921350),(1439,1835041),(1450,828762947890700311),(1455,180241),(1467,132506990731428),(1468,140204444623032),(1472,12282159236),(1476,139104932995256),(1482,9187564032778134601812),(1487,563012082338471968),(1491,137454457340082),(1493,68727060832341),(1494,6509740052),(1496,1153061708514443439),(1508,126451958226985),(1509,972895731106570390),(1516,69827377741879),(1519,572024230469492791),(1523,1121518367436087431),(1527,1139543212446990500),(1528,572025879736934455),(1534,572025878663061559),(1537,572025879736934462),(1540,138554573168781),(1541,37783101318059662709833774),(1544,69822679760918),(1548,1135039063399170237),(1549,999917328870719671),(1554,121502545084448),(1556,12684083232),(1557,56630687752233),(1561,120411020517526),(1566,1139543211977179324),(1570,37783433377478385121165357),(1572,1139548160517439581),(1585,1035951066040688711),(1595,131956831363177),(1615,15503646772),(1620,1148554809748234424),(1622,572010484829167671),(1624,67103316034428391863541798),(1631,508963389251969065),(1637,1139534415213011092),(1639,1837521980522930254),(1640,468430988847120391),(1648,6912925715),(1650,33539064520742),(1651,468430989786751023),(1675,69826370789398),(1683,9482747966750479745108),(1686,968389382498730167),(1694,140204444623064),(1696,1819487238497837088),(1699,14161494171),(1709,13503521126143398363185),(1712,9371959417022582866041),(1715,123709421158521),(1717,140203907670182),(1719,8486515701484524347494),(1721,4464575966839121977352),(1736,6510067760),(1738,4685941425713019543593),(1740,126457864577158),(1742,68726725238869),(1743,116556621946973),(1744,57177826205732),(1753,15436669071),(1754,62126568210473),(1757,2140070035821533782020),(1763,572024229798355023),(1766,68725584339012),(1768,69826370822199),(1772,8523726907),(1775,468400752277356551),(1777,68726725271643),(1783,68727060545581),(1788,47832446869511),(1807,47831507435527),(1810,468412297619251205),(1827,69822142816288),(1828,222656809050118),(1834,8389492795),(1847,1639378441399410732),(1860,224855832305670),(1862,508966138500743209),(1864,4686036006805034360880),(1866,1639371844329504829),(1868,222105577119788),(1877,9371765713852779126825),(1880,572024230469156911),(1882,68723637968928),(1884,47832447131680),(1888,68725986926624),(1895,132506655056079),(1898,572019282331631663),(1903,56630687998007),(1912,1008928926910283980),(1914,139103322218702),(1923,67103316034376716024881184),(1926,37782363340203724858834988),(1939,1139547610023633080),(1961,66523675041828),(1976,122609976647877),(1977,9372062951427111821353),(1978,1139547611097366716),(1984,4685981960860659482665),(1992,131956831232041),(2011,69825498677327),(2012,69825498415159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2610896 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc04079815f16a9 0x106c15a80af080a 0x11e010828508ba 0xc8c07b801b00a5) (w 0x6e0338741158e 0xb6c68b80c90c19 0x103412b40498b16 0x9ac31f8ba68097)) (q (w 0x12c327404d8456 0x2cfc180404b8006 0x12c15a816505b6 0x12145f785f50bfa) (w 0xc099857310f6 0x147c1d7801880a7 0x2a6421e831d0696 0x14c014879f1ee2))) (q (q (w 0xc64025837f0416 0x17d42fe8501060e 0x121401a8bef10f6 0x141f381330ae6) (w 0xdc3bd40058006 0xf2c6c8875319ce 0x1de200cc2db022e 0x9e43bd804f0092)) (q (w 0x643bb8ccb087e 0x6600183e707ea 0x125a014c0030099 0x141407380290152) (w 0xf9c099853918ee 0x6408340298006 0x1dfc002802900fe 0x6600180bc800b)))) (q (q (q (w 0xa61dd844f0d3d 0x1dd400280190ee1 0x52002c77f00fe 0x561f383191ee2) (w 0x5bc0f08a8b0239 0x1143208d9900da 0xc647b88c1b021e 0x4c04d80e507ce)) (q (w 0x133a00cc003044e 0x1404080839d0c72 0x148c08881a503c2 0xebc18e8db302de) (w 0x137c69684c90666 0x2afc237848911e6 0x26c00981410032 0x153411383e70142))) (q (q (w 0x6600180e50ae6 0x2a5410281490ef1 0xc2a68117158e 0x5c2688018806f) (w 0x45c56380af0efe 0xdc3b88779000a 0x5e3bf8005002e 0xf9c08b810d0ef5)) (q (w 0x1dda00bc005002e 0x5c002877f0072 0x184239400582e6 0x37c34d40178006) (w 0x661138287005a 0x1df4016c441002d 0xe60618158806f 0xf201bc005006d))))) (q (q (q (q (w 0x6d4665403d8016 0x16002877c808b 0x2c2a024c0671291 0x2a5405780c9003a) (w 0xf9c08b806701f2 0x643d6401d8882 0x2cfc3ea8203111a 0xf400e80450fb6)) (q (w 0x1dfc00284410e32 0x8c200cc003006e 0xc0998689090a 0x5040288194803b) (w 0x2e2201bc8ef06a2 0x142201ec00300c2 0xc2738f270496 0xdfc0f481e2808b))) (q (q (w 0x4cc113845d1082 0x12e001855f00c2 0x1f52026c653042d 0x11a4025804d0506) (w 0x2c030855f007a 0x1402280190eea 0x2bfa029c0030efe 0x179202bc003055a)) (q (w 0x13743af83af041a 0x1eba02dcc2b0786 0x16e250805b1d72 0x16c3e98c2b0f59) (w 0x156c1878b3f00ae 0x11400585730d0a 0x2c026405b8006 0x80417282c6809b)))) (q (q (q (w 0x89c14384b11702 0x1343e98c2b0f5a 0x1dd4005805300b6 0x1dfc00280450032) (w 0x3aac3f1404d8006 0x156c01e8079061e 0xf6001800b0d0a 0x1fa429e83c1006d)) (q (w 0x4cc030855f10ba 0xc191803d1856 0x217402587b6806f 0xc030855f08d2) (w 0x14e4a287e88097 0x14c2358cbf0f61 0xc8c01e80370096 0x643ba877f009a))) (q (q (w 0x8ba01bc003000a 0x1eb4615803d80c2 0xdc3ed867908d6 0x1dd43bf804d008a) (w 0x6600180050032 0x1de201bc0030079 0x16002800b0032 0x2b407384310a21)) (q (w 0xc09980050c52 0x46475a82a48033 0xb6c6c8811708aa 0x9ac00a403d8c22) (w 0x12022c01909d6 0x30412a403d807a 0x371c01e404b8456 0xf63bb80050c22)))))) (q (q (q (q (q (w 0xd43ea404d8796 0xf402680358fa6 0x20c6c8403d8eea 0xb6c08b845515ae) (w 0xd4002804d8c22 0x41c01e87750a82 0x14140568044806b 0x140998bf10ef2)) (q (w 0xd43ba80030b72 0x15ac3e94035820e 0x2ff43ea848504ee 0x38c383403d800a) (w 0x7bc07b8a2b00aa 0x9bc01d81171d82 0xd4002803d01a6 0x208418587d28077))) (q (q (w 0xec3ed87d50086 0x20201dc035007a 0x108c36a870301fe 0x28ac6fc86ad07c6) (w 0x2eb435d8b9f01ee 0xc069826f022e 0xec01a800507ea 0x256c3ba40358eee)) (q (w 0x115424c818b0192 0x1430882db17b2 0x1de403484588077 0x86412b82790eea) (w 0x4dc0ec888d04c2 0xddc15a82b915ce 0x115409983f50076 0x1844377839505b6)))) (q (q (q (w 0xc002810717b2 0xc01c403b806a 0x88419286468073 0x3044543845504ce) (w 0x184413b82db0dde 0x1504185403d81a6 0xf426880270087 0x9e01a803b000a)) (q (w 0x1cc4254809f1bc5 0x300c75880ff0b22 0xb6c4b18bd90dde 0xc00281330c22) (w 0xeda01dc4d1020e 0x30242c4826b0e9a 0x39c42980190aca 0x1de408d8505015a))) (q (q (w 0x2d7c2a386290eb2 0xf4099804301a6 0x134401d80050b72 0x1df401a80270006) (w 0x9e001804a8033 0x291c75a852715cd 0x5240a1825f01a2 0x19c56380f7040a)) (q (w 0xd6001854d145e 0x391c561885f17b1 0x35ac3c0403b8c22 0x2b1c07b82050282) (w 0x28bc01d854d00ce 0xc00280350a2e 0x1e2431840358ef6 0x9842f582210c66))))) (q (q (q (q (w 0x6ac0fa82f905f6 0x19c0a487971ae6 0x50c4aa403b8ef2 0x115415c82fb15ce) (w 0xb6c38886ef0a4e 0x153403381070c22 0xd4002803b0a2e 0x80c4468106806b)) (q (w 0x2f7c3bc403b806a 0xf600281070c22 0x5432d804f04f1 0x1ddc3ba83e7087e) (w 0xf47a9811f004e 0xd4101803b022e 0x6412d829107ea 0xfc0cb40158006))) (q (q (w 0xd66158778804f 0x153c3ed85a1077d 0x343c0403b8006 0xd42a7856b0076) (w 0x1dec75c81170832 0x5475c8117004e 0x263200ac019000a 0x81407c401986d6)) (q (w 0x19c0a4854504ce 0x9e00182db022e 0x1dc400ac0150ef9 0xf600180468077) (w 0x1acc05f800101b1 0x3dc36d80930d56 0x2b1c5178e471586 0x41c00180670042)))) (q (q (q (w 0xec01e800507ea 0x6c3bc4015802a 0xfd400a80030042 0xc01d803d193e) (w 0x1df401d803d0a9a 0x2f9c052800e802b 0x1de201dc64b049e 0x2b6a013c777004e)) (q (w 0x3e406480af1866 0x1eb408b8067152a 0xf9c0058629004e 0x1400a8441005a) (w 0x5422080390076 0x110469e8780804f 0x2b6a01fc027002a 0x1fa410384cb1156))) (q (q (w 0x11041f3800b0092 0x45c0b340438c52 0x11e3ee87d3008b 0x10c3d680450f61) (w 0x2c22083e7008e 0xe4013803f0076 0x540028441005a 0xb600b8014804f)) (q (w 0x143a013c0270ee9 0x15b41f583131832 0x1600180050c52 0xb6c7dc8c63150d) (w 0x1e643c0403981a6 0xee001801500c2 0xe401d88f50009 0xad4013800b01a6))))))) (q (q (q (q (q (q (w 0x4cc2638445167e 0x54030855f005a 0x9c61587710006 0x1dc400a800b0ef2) (w 0x9e0338466800b 0x20e406d8407001d 0xc143822705de 0x841438026805b)) (q (w 0x1401e80150006 0xc624827a800b 0x15cc5f785f5100e 0x15bc1598900802b) (w 0x143b940278006 0x137c19f8cce8073 0x178c0c283af00a2 0x339456085890282))) (q (q (w 0x1a3c375829b1ba2 0x7cc48481ad009a 0xb6c4468301002a 0x16e408b800709a2) (w 0x1401c84850266 0x563b881070006 0xee00388b70f89 0x3542ed8cad038d)) (q (w 0x1eda01dc0070076 0x1c01d87a90682 0x5245608d5a8077 0x2bb43b2829b1ba2) (w 0x45c16d888d0602 0xbfc083803d8e9e 0x45c01c8ac9155e 0x1401d80150b72)))) (q (q (q (w 0x162c10440158ee2 0x1b9c19f815500b2 0x2c1c66786d10d3a 0x37446728ac11612) (w 0x11dc375829b1576 0xfe00181ad08f2 0x392453886e70411 0x128c26c80851d12)) (q (w 0x33c01f84db09be 0xc0453f8909035a 0xb6c4468a81091e 0xfe01c8107022e) (w 0x45c44682030079 0xe343fc859e807b 0x3a64062846d0362 0x1aec2a482031b22))) (q (q (w 0x1d3c6a0803d0fd2 0xfc5648aaf05fe 0x45c00280070072 0x1401d80150ee2) (w 0x137c24e8018802b 0x21fa00ccac109b6 0xb0403a403b875a 0xea01ec117110a)) (q (w 0x1c54171403b8006 0x18ca01fc1171f6e 0x1f32021c62f1d2a 0x1f044ce87eb07e6) (w 0x1df2022c003000a 0xb6c6584015802a 0x119400487c50676 0xde477887b90636))))) (q (q (q (q (w 0x52461585fb06ba 0x1845f782310a2a 0x349c3e18b890492 0x2c26884f71052) (w 0xc002855b0c06 0x12e1788258808f 0x1f840988783007d 0x30a47ba403f85b6)) (q (w 0x1400582db007e 0xfcc3bf403f822e 0x26743ba803f0f02 0x543b88003008e) (w 0xf623c803c807f 0x184444282b50075 0x4cc03087990f02 0xc01c84790ab6))) (q (q (w 0xf601e87808077 0x12ac18385fd0371 0x111c0e181390caa 0xec01e8d3d0cfe) (w 0x142ad84d10072 0x1dc400a803f0006 0x14025403b8ef6 0x309409f403d8006)) (q (w 0x1842af803c807f 0x9c201ec0030266 0x1e0442e8951122a 0x157c01e82b5102a) (w 0x54005813300c2 0x2552023c003022e 0x80c2dc800b1f22 0xec00a80470292)))) (q (q (q (w 0x217440a87e2808f 0x1f84030855f007a 0x2c00287bd1756 0xfc3f1403d8006) (w 0x1f840c6803d10fa 0x11c3de83c11756 0x45c00a800b000a 0x95200ac7710076)) (q (w 0xc12b403b8006 0xfe0018226807b 0x4a2023c0030451 0xc158404b8006) (w 0x13e00182c8809b 0xdfa028c0030499 0xc1d140538006 0x16600183ee80ab))) (q (q (w 0x100a02dc0030dd5 0xc17e405d8006 0x19600180a280c7 0x12ca034c003193d) (w 0xc262406b8006 0x1be00184e080db 0x16c2039c003050d 0xc27540758006)) (q (w 0x186001806080f3 0x8203dc0030265 0xc14240218006 0x1fe001887680fb) (w 0x106a040c00308b9 0xc2e740838006 0x21e00181c8810b 0x1c2044c00307e5)))))) (q (q (q (q (q (w 0xc10240718006 0x17c411081988007 0x22543c389dd08aa 0x18440a48d9505b6) (w 0x14c51a408b8a86 0xd0c2c485a50cb2 0x1fe002857300fe 0x23601581cd034d)) (q (w 0x291c15c82c110b5 0x1ada047c3770fee 0x39541b1847d011a 0x15d41ca89011b3a) (w 0x1ac22a8bd90aca 0x1416d8a470b12 0x3b3c308806f0a0a 0x26bc0ab83fa80d7))) (q (q (w 0x24600a8776811b 0x17c411080030215 0x21a049c26104ce 0x1a2400e8ef50792) (w 0x9a00ec0910efe 0x54002877310e2 0x1ec20c802785b6 0x4ba043c01d090a)) (q (w 0x8440b88373004a 0x140e180851762 0x1a0c25b848500f6 0x145c04380ed0fda) (w 0xd8a042c0911166 0x2ddc0d385750056 0x14140378ecf10aa 0x41a015c07b0fbe)))) (q (q (q (w 0x74042802b004e 0x22cc20c807b090a 0x2343b9401d8122 0x99c44a80030be2) (w 0xd942a1859710da 0xb6c20c8015000a 0xe459877d0292 0xb6c3bc807f0efd)) (q (w 0x1143f640038006 0x22cc20c8003020e 0x1ac04587788007 0x7400180050ee6) (w 0x244459877d0122 0x762a6812a8007 0x9844cd82190075 0x25540bf82f9023e))) (q (q (w 0x3b2015c067000a 0x244459877d0006 0xee1c087748007 0x5242a187870125) (w 0x2f641ca861108aa 0x9a022c2db148e 0xaa013c07b090a 0x23c282854f0286)) (q (w 0x74022854d1ade 0x1dcc01980270522 0x358416d803b0efe 0x2440028603000e) (w 0x1a2c01b401d8006 0x24400e877d004f 0xee00e877c8057 0x1de416d892f0ee9))))) (q (q (q (q (w 0xac001803b0016 0x1401386048057 0x30ac00687de804f 0x1dd2006c7cd0fda) (w 0x3401ac00b006a 0xc00e802b004e 0x5a001c77b0122 0xc3b8400d8886)) (q (w 0x1a9c0a580628007 0x11d402140178d96 0x5a00ec74306b6 0x1a9a00bc0b90166) (w 0xc34184801d19c2 0x18440818e1f0e82 0x761d4801c804f 0x60c0a181b100b5))) (q (q (w 0x39bc1fc402b8302 0xeec184873b0b86 0xc840a686b70d42 0x27e44ab85e90c2e) (w 0x374416d8667101a 0x145f887730b16 0xc2dc8c770006 0x343be403b8ef2)) (q (w 0x311201dc03b0122 0xf2021cf0d1816 0x22e201ec1a7008e 0x5041a583630052) (w 0x14bc298831d0662 0xa620c85890b22 0x199c68b8dd11b75 0x151c16d8ed50052)))) (q (q (q (w 0x441838565002a 0x1ec287837b0636 0x2b403c8003000a 0xd8a008c03b0a0a) (w 0x14c4198815d005e 0x57401e40298a5e 0x79c0c9402f80ba 0x1604014802f067a)) (q (w 0x266c00680110fd6 0x143c1bd831b004a 0x244329800500f6 0x2b403c80030b72) (w 0x2432008c03b0a0a 0x684032833d0432 0xdec00886290b0e 0x2b44cd850f00f2))) (q (q (w 0x1403d803b0a0a 0x4632980030b72 0x440018a250ef1 0x1640e08b1c804b) (w 0xac0a3811f157a 0x19c1688da1052e 0x36d418182b50ee6 0xb6c00a80050a92)) (q (w 0x1df400880030406 0xcba014c0250016 0x31c000805f1c4a 0xc422b85f30446) (w 0x104380870d1d1a 0x37bc18182b901fe 0x3a442c984991b6a 0x1524523868d0fee)))))))) (q (q (q (q (q (w 0x106432985b90c06 0x80c16d86290122 0xa4308801117be 0x2c3be40018006) (w 0x10a000c001004a 0x9441ff8dcd0766 0x1f32008c30d0172 0x359c048402590d6)) (q (w 0xa63be80050002 0x963018bf10049 0x1dfc01282250ef1 0xa400580370d0e) (w 0x9600080910006 0x401280350051 0x7e00f87c08003 0x963e680070fa1))) (q (q (w 0xa600380330fb5 0x106401486050fad 0x1df400081068053 0x4014801e8057) (w 0x560158005002a 0x1f443e28edf0fc5 0x184048800d1952 0x1400a800b0abe)) (q (w 0x1de400180490002 0x63b880150016 0x37647c0801100e9 0x19c2a58183025a) (w 0xe30882030b16 0xfc07980c902a1 0x20c0578081056a 0x2e000802100fa)))) (q (q (q (w 0x2192006cd9f1101 0x376441a8f81018a 0x80c01089131c8e 0x162c00580010a7e) (w 0x1c5400b835a8023 0x150c0338ac70156 0xe40108a810016 0x1a43bc87770002)) (q (w 0x1e0200ac77d0002 0xa600a8005000e 0x1f943f580890fd9 0x2f2a00ac0150052) (w 0x8c77a85f709d2 0xad41698c3d1412 0xe72011c3050606 0x282477a85f70792))) (q (q (w 0xa62b98689187a 0x4441d78d471e0d 0x26c0f681eb0bc2 0xa402680530026) (w 0x2c010803f03e6 0x39434480570ae6 0x39401184b90002 0x843bf86890a9a)) (q (w 0x1dec00080690016 0x2b4a009c77d002a 0xfc18182d3127a 0x4c10180010042) (w 0x6448040138016 0x2a00ac61108f2 0xbd4047401980ee 0x1b7c00c8cd11bbe))))) (q (q (q (q (w 0x2abc36d86c70096 0x2b0c517861109e2 0x401080391c8e 0x2c0348bc90016) (w 0x377c00c40238002 0x12c01182030a92 0x2abc36d86df0d8e 0x845178ac31c8e)) (q (w 0x3b400580010072 0x28f2009c77d0026 0x1b402a816f000a 0x1a40728019809e) (w 0x400980730016 0x7c7b9800a8027 0x2e543df401f800a 0x8e0008073000a))) (q (q (w 0x62014c0130ee9 0x4039800b00d2 0x1ef42a1801a8033 0xa400287c100d2) (w 0x6e00580010042 0x254517801500e1 0x267400580010042 0x1f5a00ac0290036)) (q (w 0xa400d80150682 0x9c00b801c802b 0x1844081800b00ce 0xcc3be4017933a) (w 0x56014801b002a 0x5400f80070ef9 0x1eea003c029000a 0x28ec693868b001a)))) (q (q (q (w 0x8400287bf0046 0x400380730052 0x1a2c19a8776801b 0x1c03980211476) (w 0x56014800d0002 0x543ee8f91002d 0x34000800b00d2 0x2de43c040158052)) (q (w 0x54000800700e6 0x2409e8050802f 0x5c3f4802d05de 0x1cc00680d5002a) (w 0x1a401f8029000e 0x42003c00b0002 0x1f243e680250006 0x403480050f72))) (q (q (w 0xe00580070026 0xc00d88430ef9 0x142001c0070016 0x38406d800f14c6) (w 0x2c10180210032 0x380010006 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h32 h44 h58 h59 h64 h76 h78 h79 h96 h100 h114 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u36 := (R (R (R Z3949 u14 14) u78 78) u100 100)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2610896 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1199 32),Z2144,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u79 Z346 79),(R Z1392 u123 123),(R Z2353 u14 14),Z3296⟩,⟨(R (R Z669 u69 69) u78 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2488,Z3651⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1940 101),(R u114 Z2797 114),(R (R Z3960 u14 14) u78 78)⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1248 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨(R u65 Z440 65),(R u85 Z1475 85),Z2388,Z3323⟩,⟨Z894,(R u36 Z1771 36),(R (R Z2616 u59 59) u179 179),Z3746⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),Z2837,Z4046⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2252,Z3198⟩,⟨Z495,(R u32 Z1515 32),Z2420,Z3449⟩,⟨Z936,(R u36 Z1822 36),(R u36 Z2655 36),Z3816⟩,⟨(R u85 Z1108 85),(R u36 Z2028 36),Z2875,Z4121⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2310 101),Z3240⟩,⟨(R u79 Z555 79),Z1571,Z2467,Z3525⟩,⟨Z971,(R u101 Z1895 101),Z2691,Z3907⟩,⟨(R u85 Z1156 85),(R u57 Z2076 57),Z2909,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1205,Z2154,(R (R Z3100 u122 122) u123 123)⟩,⟨Z402,Z1429,Z2361,Z3304⟩,⟨(R u79 Z772 79),(R u36 Z1723 36),(R u114 Z2580 114),Z3666⟩,⟨Z1020,(R u37 Z1959 37),Z2806,Z4024⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1268 121),Z2198,Z3158⟩,⟨(R u65 Z449 65),(R u85 Z1484 85),(R Z2404 u15 15),Z3328⟩,⟨(R (R Z908 u17 17) u50 50),Z1782,Z2630,Z3753⟩,⟨Z1076,(R u101 Z1998 101),Z2841,Z4054⟩⟩,⟨⟨(R u65 Z128 65),Z1325,(R (R Z2273 u76 76) u100 100),(R Z3205 u122 122)⟩,⟨Z512,Z1544,(R u79 Z2426 79),Z3495⟩,⟨Z945,(R u36 Z1837 36),Z2665,Z3821⟩,⟨(R u85 Z1112 85),Z2045,(R (R Z2883 u64 64) u184 184),Z4126⟩⟩,⟨⟨Z173,Z1368,(R u101 Z2320 101),Z3251⟩,⟨(R Z562 u76 76),(R u79 Z1595 79),Z2474,Z3560⟩,⟨Z981,(R u37 Z1907 37),Z2768,Z3916⟩,⟨(R u85 Z1166 85),(R u121 Z2096 121),(R u57 Z2924 57),Z4164⟩⟩⟩,⟨⟨⟨Z35,Z1221,(R Z2166 u122 122),(R u57 Z3106 57)⟩,⟨Z406,(R (R Z1445 u76 76) u96 96),Z2372,(R Z3314 u96 96)⟩,⟨(R u79 Z776 79),(R (R Z1737 u33 33) u50 50),(R (R u114 Z2591 114) u122 122),Z3690⟩,⟨Z1037,(R u37 Z1970 37),Z2814,Z4031⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1280 121),Z2207,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z462 12),(R u85 Z1493 85),Z2411,Z3424⟩,⟨Z923,Z1808,(R Z2642 u123 123),Z3757⟩,⟨(R u21 Z1081 21),(R u36 Z2016 36),Z2851,Z4061⟩⟩,⟨⟨Z141,(R Z1336 u122 122),(R u37 Z2278 37),(R Z3210 u122 122)⟩,⟨(R u12 Z521 12),(R (R Z1552 u78 78) u96 96),Z2435,Z3501⟩,⟨Z956,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u114 Z2675 114),Z3825⟩,⟨(R u21 Z1131 21),Z2052,Z2888,Z4132⟩⟩,⟨⟨Z289,Z1373,Z2330,(R Z3259 u123 123)⟩,⟨(R u12 Z576 12),(R u79 Z1599 79),Z2479,Z3610⟩,⟨(R Z988 u81 81),(R u37 Z1913 37),(R (R Z2778 u50 50) u53 53),(R (R Z3945 u14 14) u78 78)⟩,⟨(R u85 Z1171 85),(R u121 Z2109 121),(R u57 Z2928 57),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1235,Z2170,(R u57 Z3118 57)⟩,⟨(R u1 Z420 1),(R u21 Z1452 21),Z2382,Z3318⟩,⟨(R u32 Z797 32),(R u114 Z1758 114),Z2607,Z3703⟩,⟨Z1041,(R u37 Z1974 37),Z2824,Z4039⟩⟩,⟨⟨(R u1 Z92 1),Z1305,(R Z2220 u123 123),Z3187⟩,⟨(R u12 Z474 12),(R u32 Z1504 32),(R u79 Z2415 79),Z3430⟩,⟨(R u114 Z927 114),(R (R Z1813 u97 97) u100 100),Z2647,Z3774⟩,⟨(R u85 Z1104 85),(R u36 Z2022 36),Z2859,Z4114⟩⟩,⟨⟨(R u12 Z152 12),(R Z1340 u122 122),(R u37 Z2290 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z538 u15 15),(R u32 Z1558 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3519⟩,⟨(R Z962 u17 17),(R u37 Z1879 37),Z2682,(R (R Z3896 u14 14) u78 78)⟩,⟨(R u21 Z1142 21),Z2064,Z2900,Z4139⟩⟩,⟨⟨Z333,Z1384,Z2341,Z3291⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u32 Z1614 32),Z2484,Z3635⟩,⟨Z1001,(R u101 Z1936 101),Z2793,(R (R Z3954 u14 14) u78 78)⟩,⟨(R u32 Z1191 32),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2941 121),(R u32 Z1191 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 Z1200 32),Z2145,Z3052⟩,⟨(R Z349 u69 69),(R Z1393 u123 123),(R Z2354 u14 14),Z3298⟩,⟨(R u79 Z755 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3661⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1941 101),(R u114 Z2798 114),Z4017⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1251 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨(R u65 Z441 65),(R u85 Z1478 85),Z2390,Z3325⟩,⟨Z897,(R u36 Z1773 36),(R (R Z2618 u59 59) u179 179),Z3747⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),Z2838,Z4047⟩⟩,⟨⟨(R u65 Z118 65),Z1315,Z2255,Z3199⟩,⟨Z505,Z1518,(R u79 Z2421 79),Z3488⟩,⟨Z941,(R u36 Z1824 36),Z2656,Z3817⟩,⟨(R u85 Z1109 85),(R u36 Z2029 36),(R (R Z2880 u64 64) u184 184),Z4122⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3241⟩,⟨(R u79 Z556 79),(R Z1579 u15 15),Z2468,Z3545⟩,⟨Z972,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2698 u100 100),Z3908⟩,⟨(R u85 Z1157 85),(R u57 Z2080 57),Z2910,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1215,Z2158,(R (R Z3101 u122 122) u123 123)⟩,⟨Z403,Z1435,Z2366,Z3307⟩,⟨(R u79 Z773 79),(R u36 Z1725 36),(R u114 Z2586 114),Z3668⟩,⟨Z1023,(R u37 Z1960 37),Z2811,Z4025⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1271 121),Z2200,Z3168⟩,⟨(R u65 Z450 65),(R u85 Z1487 85),(R Z2406 u15 15),Z3415⟩,⟨Z920,Z1784,Z2636,Z3754⟩,⟨(R u21 Z1077 21),(R u101 Z1999 101),Z2842,Z4055⟩⟩,⟨⟨(R u65 Z129 65),Z1326,(R (R Z2274 u76 76) u100 100),(R Z3206 u122 122)⟩,⟨(R u12 Z515 12),(R (R Z1547 u78 78) u96 96),(R u79 Z2427 79),Z3496⟩,⟨Z946,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u36 Z2666 36),Z3822⟩,⟨Z1128,Z2046,(R (R Z2884 u64 64) u184 184),Z4129⟩⟩,⟨⟨Z179,Z1369,(R u101 Z2322 101),Z3252⟩,⟨(R u12 Z566 12),(R u79 Z1596 79),Z2475,Z3602⟩,⟨Z982,(R u37 Z1908 37),Z2769,Z3917⟩,⟨(R u85 Z1167 85),(R u121 Z2100 121),(R u57 Z2925 57),Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1224,(R Z2167 u122 122),(R u57 Z3111 57)⟩,⟨(R u1 Z408 1),(R (R Z1446 u76 76) u96 96),(R Z2377 u78 78),(R Z3315 u96 96)⟩,⟨Z777,(R u114 Z1755 114),(R (R u114 Z2592 114) u122 122),Z3694⟩,⟨Z1038,(R u37 Z1971 37),Z2815,Z4032⟩⟩,⟨⟨Z88,(R Z1282 u81 81),Z2211,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z463 12),Z1496,(R u79 Z2412 79),Z3425⟩,⟨(R u114 Z924 114),Z1809,(R Z2644 u123 123),Z3765⟩,⟨(R u21 Z1083 21),(R u36 Z2017 36),(R Z2855 u117 117),Z4062⟩⟩,⟨⟨(R u12 Z149 12),(R Z1337 u122 122),(R u37 Z2281 37),Z3211⟩,⟨(R u12 Z522 12),Z1553,Z2439,Z3505⟩,⟨(R Z957 u17 17),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u114 Z2677 114),Z3854⟩,⟨(R u21 Z1133 21),Z2057,Z2889,Z4134⟩⟩,⟨⟨Z292,Z1375,Z2332,(R Z3260 u123 123)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z1601 u96 96),Z2480,Z3612⟩,⟨Z989,(R u101 Z1932 101),(R u114 Z2790 114),(R (R Z3950 u14 14) u78 78)⟩,⟨Z1182,(R Z2112 u97 97),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1239 57),Z2181,(R u121 Z3132 121)⟩,⟨(R Z429 u137 137),(R u21 Z1456 21),Z2383,Z3319⟩,⟨(R u79 Z812 79),(R (R Z1760 u97 97) u100 100),Z2610,Z3742⟩,⟨(R u21 Z1044 21),(R Z1983 u167 167),(R Z2829 u53 53),Z4040⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2221 u123 123),Z3188⟩,⟨(R u12 Z475 12),Z1507,Z2416,Z3441⟩,⟨(R u114 Z928 114),(R (R Z1814 u97 97) u100 100),Z2652,Z3810⟩,⟨(R u85 Z1105 85),(R u36 Z2023 36),Z2862,Z4115⟩⟩,⟨⟨(R u12 Z155 12),Z1341,(R u37 Z2291 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z550 79),(R u32 Z1560 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3521⟩,⟨Z967,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u114 Z2684 114),Z3900⟩,⟨(R u21 Z1143 21),(R u57 Z2067 57),Z2906,Z4140⟩⟩,⟨⟨(R u79 Z334 79),(R Z1389 u123 123),Z2343,Z3292⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u32 Z1620 32),Z2485,Z3639⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1937 101),Z2794,(R (R Z3957 u14 14) u78 78)⟩,⟨(R u32 Z1193 32),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2942 121),(R u32 Z1193 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1201,Z2148,Z3097⟩,⟨Z372,Z1422,Z2356,Z3301⟩,⟨(R u79 Z759 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u121 (R u114 Z2516 114) 121),Z3663⟩,⟨Z1016,Z1957,Z2799,Z4018⟩⟩,⟨⟨(R u65 Z65 65),(R Z1256 u17 17),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨(R u65 Z446 65),(R u85 Z1481 85),Z2394,Z3326⟩,⟨Z900,(R u36 Z1774 36),(R (R Z2619 u59 59) u179 179),Z3749⟩,⟨(R u85 Z1066 85),(R u101 Z1996 101),Z2839,Z4048⟩⟩,⟨⟨(R u65 Z126 65),Z1316,Z2261,Z3200⟩,⟨(R (R Z506 u76 76) u78 78),(R Z1525 u14 14),(R u79 Z2424 79),Z3489⟩,⟨Z943,(R u36 Z1825 36),(R u36 Z2657 36),Z3818⟩,⟨(R u85 Z1110 85),(R u36 Z2030 36),(R (R Z2881 u64 64) u184 184),Z4123⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2313 101),Z3245⟩,⟨(R u79 Z557 79),(R u79 Z1591 79),Z2472,Z3546⟩,⟨Z979,Z1905,Z2753,Z3909⟩,⟨(R u85 Z1158 85),(R Z2086 u33 33),Z2911,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1218,Z2161,(R (R Z3102 u122 122) u123 123)⟩,⟨Z404,(R (R Z1441 u76 76) u96 96),Z2367,(R Z3312 u96 96)⟩,⟨(R u79 Z774 79),(R u36 Z1727 36),(R (R u114 Z2588 114) u122 122),Z3670⟩,⟨Z1029,(R u37 Z1961 37),Z2812,Z4027⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1274 121),Z2201,Z3178⟩,⟨Z455,(R u85 Z1488 85),(R Z2408 u15 15),Z3417⟩,⟨Z921,Z1785,Z2639,Z3755⟩,⟨(R u21 Z1078 21),(R u101 Z2000 101),Z2849,Z4056⟩⟩,⟨⟨(R u65 Z130 65),Z1328,(R (R Z2275 u76 76) u100 100),(R Z3207 u122 122)⟩,⟨(R u12 Z516 12),(R (R Z1549 u78 78) u96 96),(R u79 Z2428 79),Z3498⟩,⟨Z954,(R (R u36 Z1841 36) u164 164),(R u36 Z2667 36),Z3823⟩,⟨Z1129,Z2047,(R (R Z2885 u64 64) u184 184),Z4130⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1370,Z2325,Z3257⟩,⟨(R u12 Z567 12),Z1597,Z2477,Z3604⟩,⟨(R Z983 u81 81),(R u37 Z1910 37),Z2773,(R (R Z3943 u14 14) u78 78)⟩,⟨(R u85 Z1168 85),(R u121 Z2102 121),(R u57 Z2926 57),Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1227,(R Z2168 u122 122),(R u57 Z3112 57)⟩,⟨(R u1 Z414 1),Z1447,(R Z2379 u78 78),(R Z3316 u96 96)⟩,⟨(R u32 (R u12 Z794 12) 32),Z1756,(R (R u114 Z2593 114) u122 122),Z3697⟩,⟨Z1039,(R u37 Z1972 37),Z2816,Z4033⟩⟩,⟨⟨(R u1 Z90 1),Z1288,(R Z2217 u123 123),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z469,Z1500,Z2413,Z3427⟩,⟨(R u114 Z925 114),Z1810,(R Z2645 u123 123),Z3769⟩,⟨(R u21 Z1085 21),Z2019,(R Z2856 u117 117),Z4063⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R Z1338 u122 122),(R u37 Z2284 37),Z3231⟩,⟨Z528,(R u32 Z1554 32),Z2444,Z3506⟩,⟨(R Z959 u17 17),(R u37 Z1873 37),Z2678,Z3866⟩,⟨(R u21 Z1140 21),(R Z2058 u100 100),Z2895,Z4137⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1378,Z2335,(R Z3262 u123 123)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u32 Z1608 32),Z2482,Z3613⟩,⟨Z990,(R u101 Z1933 101),(R u114 Z2791 114),(R (R Z3951 u14 14) u78 78)⟩,⟨(R u32 Z1187 32),Z2117,(R u121 Z2939 121),(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1242 57),Z2188,(R u121 Z3137 121)⟩,⟨(R u65 Z434 65),(R u21 Z1461 21),Z2385,Z3321⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),Z1765,Z2613,Z3743⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),(R Z2830 u53 53),Z4041⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2222 u123 123),Z3192⟩,⟨Z479,(R u32 Z1511 32),(R u79 Z2417 79),Z3443⟩,⟨(R u114 Z929 114),(R u36 Z1819 36),(R u36 Z2653 36),Z3813⟩,⟨(R u85 Z1106 85),Z2025,Z2863,Z4117⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1353,(R u101 Z2304 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z551 79),(R u32 Z1562 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3522⟩,⟨Z969,(R u101 Z1889 101),(R u114 Z2686 114),Z3901⟩,⟨(R u21 Z1144 21),(R u57 Z2070 57),Z2907,Z4150⟩⟩,⟨⟨(R u79 Z335 79),(R Z1390 u123 123),Z2346,Z3293⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2486,Z3641⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1938 101),Z2795,(R (R Z3958 u14 14) u78 78)⟩,⟨Z1195,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2943 121),Z1195⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u32 Z1202 32),Z2152,(R (R Z3099 u122 122) u123 123)⟩,⟨Z401,Z1424,Z2358,Z3302⟩,⟨(R u79 Z771 79),Z1712,(R u114 Z2579 114),Z3665⟩,⟨Z1017,Z1958,(R Z2803 u117 117),Z4023⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1265 121),Z2197,(R Z3155 u117 117)⟩,⟨(R u65 Z447 65),(R u85 Z1482 85),Z2399,Z3327⟩,⟨(R (R Z906 u17 17) u50 50),(R u36 Z1775 36),Z2627,Z3752⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1997 101),Z2840,Z4049⟩⟩,⟨⟨(R u65 Z127 65),Z1317,(R (R Z2271 u76 76) u100 100),Z3204⟩,⟨(R (R Z507 u76 76) u78 78),Z1533,Z2425,Z3491⟩,⟨Z944,(R u36 Z1831 36),(R u36 Z2664 36),Z3820⟩,⟨(R u85 Z1111 85),Z2035,(R Z2882 u184 184),Z4124⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2316 101),Z3246⟩,⟨Z558,Z1592,Z2473,Z3550⟩,⟨Z980,(R u37 Z1906 37),Z2767,Z3914⟩,⟨(R u85 Z1159 85),(R u121 Z2093 121),(R u57 Z2923 57),Z4163⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1220,(R Z2164 u122 122),Z3105⟩,⟨Z405,(R (R Z1443 u76 76) u96 96),Z2369,(R Z3313 u96 96)⟩,⟨(R u79 Z775 79),Z1730,(R (R u114 Z2589 114) u122 122),Z3689⟩,⟨Z1036,(R u37 Z1969 37),Z2813,Z4030⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1277 121),Z2205,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z459,(R u85 Z1490 85),Z2409,Z3420⟩,⟨(R u114 Z922 114),(R Z1791 u33 33),(R Z2641 u123 123),Z3756⟩,⟨(R u21 Z1080 21),Z2011,Z2850,Z4058⟩⟩,⟨⟨Z139,Z1331,Z2276,(R Z3209 u122 122)⟩,⟨(R u12 Z520 12),(R (R Z1550 u78 78) u96 96),Z2429,Z3500⟩,⟨Z955,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u114 Z2674 114),Z3824⟩,⟨(R u21 Z1130 21),Z2051,Z2887,Z4131⟩⟩,⟨⟨Z285,Z1372,Z2329,(R Z3258 u123 123)⟩,⟨(R u12 Z570 12),(R u79 Z1598 79),Z2478,Z3608⟩,⟨(R Z985 u81 81),(R u37 Z1911 37),(R (R Z2776 u50 50) u53 53),(R (R Z3944 u14 14) u78 78)⟩,⟨(R u85 Z1170 85),(R u121 Z2106 121),(R u57 Z2927 57),Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1230 u96 96),(R Z2169 u122 122),(R u57 Z3117 57)⟩,⟨(R u1 Z417 1),(R u21 Z1449 21),(R Z2380 u78 78),Z3317⟩,⟨(R u32 (R u12 Z796 12) 32),(R u114 Z1757 114),Z2594,Z3701⟩,⟨Z1040,(R u37 Z1973 37),Z2823,Z4034⟩⟩,⟨⟨(R u1 Z91 1),Z1296,(R Z2219 u123 123),Z3186⟩,⟨(R u12 Z473 12),(R u32 Z1501 32),Z2414,Z3428⟩,⟨Z926,Z1811,(R Z2646 u123 123),Z3773⟩,⟨(R u85 Z1103 85),Z2020,(R Z2858 u117 117),Z4064⟩⟩,⟨⟨(R u36 Z151 36),(R Z1339 u122 122),(R u37 Z2287 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z532,(R u32 Z1557 32),Z2450,Z3517⟩,⟨(R Z960 u17 17),(R u37 Z1875 37),Z2680,Z3868⟩,⟨(R u21 Z1141 21),(R Z2060 u100 100),Z2899,Z4138⟩⟩,⟨⟨(R u79 Z331 79),Z1381,Z2340,(R Z3263 u123 123)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u32 Z1609 32),Z2483,Z3632⟩,⟨Z992,(R u101 Z1934 101),(R u114 Z2792 114),(R (R Z3952 u14 14) u78 78)⟩,⟨Z1189,Z2135,(R u121 Z2940 121),Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u57 Z1245 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨(R u65 Z437 65),(R Z1470 u157 157),Z2387,Z3322⟩,⟨Z883,(R u36 Z1770 36),(R (R Z2615 u59 59) u179 179),Z3745⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1986 101),(R Z2832 u53 53),Z4043⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2250,Z3193⟩,⟨(R Z484 u14 14),(R u32 Z1513 32),(R u79 Z2418 79),Z3446⟩,⟨(R Z930 u81 81),(R u36 Z1821 36),Z2654,Z3814⟩,⟨(R u85 Z1107 85),Z2026,Z2872,Z4120⟩⟩,⟨⟨(R u36 Z157 36),Z1358,(R u101 Z2307 101),Z3239⟩,⟨Z554,Z1566,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3524⟩,⟨Z970,(R u101 Z1891 101),(R u114 Z2688 114),Z3902⟩,⟨(R Z1154 u151 151),(R u57 Z2074 57),Z2908,Z4151⟩⟩,⟨⟨(R u79 Z343 79),(R Z1391 u123 123),(R Z2351 u14 14),Z3295⟩,⟨(R u79 Z657 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2487,Z3649⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1939 101),(R u114 Z2796 114),(R (R Z3959 u14 14) u78 78)⟩,⟨(R u32 Z1197 32),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2944 121),(R u32 Z1197 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
