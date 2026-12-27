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
private def s2545636 : Store4 := (node (node (node (node (node (lf 57349) (lf 468418346611163204) (lf 3293515) (lf 57349)) (node (lf 14429642899) (lf 1835225) (lf 11275165736) (lf 14429642899)) (node (lf 1053944579064430754) (lf 62129454243913) (lf 14362173526) (lf 1053944579064430754)) (node (lf 4094009373) (lf 68727664902204) (lf 4094009373) (lf 4094009373))) (node (node (lf 2483200005) (lf 6241787981) (lf 3244397) (lf 2483200005)) (node (lf 2213753419977885646860) (lf 68725987057693) (lf 12214362166) (lf 2213753419977885646860)) (node (lf 4058562945784431820814) (lf 1958123) (lf 1925244) (lf 4058562945784431820814)) (node (lf 12819325111) (lf 3187075) (lf 12819325111) (lf 12819325111))) (node (node (lf 2751537157) (lf 53331750412361) (lf 548892) (lf 2751537157)) (node (lf 29139809902597) (lf 12913288357932669026382) (lf 14362894422) (lf 29139809902597)) (node (lf 3959857203) (lf 110620845065368920025317422) (lf 3959857203) (lf 3959857203)) (node (lf 565315) (lf 3178789) (lf 565315) (lf 565315))) (node (node (lf 5704491029) (lf 5839151123) (lf 1335363) (lf 5704491029)) (node (lf 127005875314855) (lf 9445746397716005126304) (lf 15435874376) (lf 127005875314855)) (node (lf 105015777091751) (lf 9445818463007429755056) (lf 105015777091751) (lf 105015777091751)) (node (lf 56630687899719) (lf 3178801) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 1335429) (lf 647245) (lf 3277149) (lf 1335429)) (node (lf 1543675913) (lf 8255152219) (lf 548916) (lf 1543675913)) (node (lf 7315267629) (lf 66528037642313) (lf 139652339056726) (lf 7315267629)) (node (lf 68723570810925) (lf 69827176546398) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 1105927) (lf 7315628109) (lf 3285391) (lf 1105927)) (node (lf 6509830173) (lf 105180088500219139439820828) (lf 117659958689846) (lf 6509830173)) (node (lf 3288719401) (lf 13429734148749316948012) (lf 139654083887216) (lf 3288719401)) (node (lf 140200551833775) (lf 3260675) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 79791760605864921497911300) (lf 62128917192781) (lf 14362001436) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 15101321431) (lf 876611) (lf 1368103)) (node (lf 92484965266054652776169490) (lf 1974385) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1614019) (lf 3326245) (lf 1614019) (lf 1614019))) (node (node (lf 46731190509573) (lf 46734747664404) (lf 15033720928) (lf 46731190509573)) (node (lf 8486322024707295297670) (lf 61029808136231) (lf 17046683720) (lf 8486322024707295297670)) (node (lf 1515702) (lf 811091) (lf 1515702) (lf 1515702)) (node (lf 56630151012359) (lf 3277119) (lf 56630151012359) (lf 56630151012359)))) (node (node (node (lf 1597575) (lf 745539) (lf 3293535) (lf 1597575)) (node (lf 1476558856) (lf 1810525) (lf 14362001460) (lf 1476558856)) (node (lf 7315365933) (lf 16175145191) (lf 131956428636256) (lf 7315365933)) (node (lf 4228341815) (lf 140754603065566) (lf 4228341815) (lf 4228341815))) (node (node (lf 2617434119) (lf 7449747535) (lf 3219847) (lf 2617434119)) (node (lf 15100813457) (lf 53332690034775) (lf 131953610063926) (lf 15100813457)) (node (lf 3288703017) (lf 69826572574823) (lf 3288703017) (lf 3288703017)) (node (lf 4228358177) (lf 3350935) (lf 4228358177) (lf 4228358177))) (node (node (lf 3025491222364862709779) (lf 123709085573265) (lf 1925148) (lf 3025491222364862709779)) (node (lf 56628540153895) (lf 53332690051105) (lf 1597560) (lf 56628540153895)) (node (lf 32988906012692) (lf 62129722695729) (lf 32988906012692) (lf 32988906012692)) (node (lf 46734143692805) (lf 3309863) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 3691175955) (lf 51682885648454) (lf 1335420) (lf 3691175955)) (node (lf 468400752277372936) (lf 495453140528185382) (lf 876628) (lf 468400752277372936)) (node (lf 4228341787) (lf 8523849851) (lf 4228341787) (lf 4228341787)) (node (lf 963883583311200390) (lf 3293509) (lf 963883583311200390) (lf 963883583311200390)))) (node (node (node (lf 1089541) (lf 1695939) (lf 3228003) (lf 1089541)) (node (lf 1270064576834273307) (lf 53332555767885) (lf 1925172) (lf 1270064576834273307)) (node (lf 7449485359) (lf 893035) (lf 15436054630) (lf 7449485359)) (node (lf 8523341871) (lf 141304358904033) (lf 8523341871) (lf 8523341871))) (node (node (lf 13356032135) (lf 6375989263) (lf 1335324) (lf 13356032135)) (node (lf 811043) (lf 69825498701903) (lf 1597512) (lf 811043)) (node (lf 7583703057) (lf 69826572574767) (lf 7583703057) (lf 7583703057)) (node (lf 4161241120) (lf 3277079) (lf 4161241120) (lf 4161241120))) (node (node (lf 46731190509587) (lf 5839167571) (lf 17046683676) (lf 46731190509587)) (node (lf 88858040197222780681601030) (lf 53332622835744) (lf 17047249022) (lf 88858040197222780681601030)) (node (lf 34088551858214) (lf 508967238012370992) (lf 34088551858214) (lf 34088551858214)) (node (lf 112163408068740) (lf 3244331) (lf 112163408068740) (lf 112163408068740))) (node (node (lf 5838921751) (lf 122060287959238) (lf 11274838056) (lf 5838921751)) (node (lf 385069) (lf 127558852591782) (lf 1015892) (lf 385069)) (node (lf 68723570860085) (lf 8523833403) (lf 68723570860085) (lf 68723570860085)) (node (lf 40136939708425) (lf 3162443) (lf 40136939708425) (lf 40136939708425))))) (node (node (node (node (lf 155655) (lf 468414498119122952) (lf 3342667) (lf 155655)) (node (lf 14429642887) (lf 1794139) (lf 11275305000) (lf 14429642887)) (node (lf 1417261) (lf 66527500755017) (lf 15772336214) (lf 1417261)) (node (lf 8389107757) (lf 68727664771132) (lf 8389107757) (lf 8389107757))) (node (node (lf 4630683653) (lf 7315529805) (lf 3309933) (lf 4630683653)) (node (lf 999903581619536014) (lf 68725718556749) (lf 13087719478) (lf 999903581619536014)) (node (lf 12819226791) (lf 1941613) (lf 17046683755) (lf 12819226791)) (node (lf 140200551866551) (lf 3195139) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 4899020805) (lf 62127843434569) (lf 1597468) (lf 4899020805)) (node (lf 10773096719422698307588) (lf 12913288357382577635406) (lf 15033172035) (lf 10773096719422698307588)) (node (lf 3557187603) (lf 140203907735783) (lf 3557187603) (lf 3557187603)) (node (lf 581699) (lf 3195173) (lf 581699) (lf 581699))) (node (node (lf 3556941829) (lf 51132995510293) (lf 1335368) (lf 3556941829)) (node (lf 127004935774343) (lf 13060772241828601151522) (lf 876616) (lf 127004935774343)) (node (lf 104465954168982) (lf 1007715) (lf 104465954168982) (lf 104465954168982)) (node (lf 47833655336967) (lf 3277107) (lf 47833655336967) (lf 47833655336967)))) (node (node (node (lf 1597573) (lf 745549) (lf 3293533) (lf 1597573)) (node (lf 2214780937) (lf 6376087635) (lf 1597492) (lf 2214780937)) (node (lf 4094009381) (lf 66528037642281) (lf 126458870415456) (lf 4094009381)) (node (lf 68723570810909) (lf 69827176546366) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 1543577607) (lf 1695823) (lf 3342703) (lf 1543577607)) (node (lf 6509830173) (lf 105181121531399715726917660) (lf 123157516910646) (lf 6509830173)) (node (lf 62125695688745) (lf 13429788191944845393964) (lf 1015928) (lf 62125695688745)) (node (lf 17114325175) (lf 3293443) (lf 17114325175) (lf 17114325175))) (node (node (lf 9887797121270329483268) (lf 62128917192777) (lf 15033171996) (lf 9887797121270329483268)) (node (lf 30239724216359) (lf 17114603743) (lf 1597547) (lf 30239724216359)) (node (lf 33538661834773) (lf 62129856946257) (lf 33538661834773) (lf 33538661834773)) (node (lf 1630403) (lf 3162407) (lf 1630403) (lf 1630403))) (node (node (lf 46732801187861) (lf 50583239688212) (lf 1335403) (lf 46732801187861)) (node (lf 1384489) (lf 495453140528414790) (lf 14362001492) (lf 1384489)) (node (lf 1515688) (lf 811059) (lf 1515688) (lf 1515688)) (node (lf 56630687883271) (lf 3350935) (lf 56630687883271) (lf 56630687883271)))) (node (node (node (lf 1335443) (lf 876635) (lf 3318163) (lf 1335443)) (node (lf 2147663880) (lf 53332555817045) (lf 15033172020) (lf 2147663880)) (node (lf 15906250925) (lf 15638257833) (lf 15033401440) (lf 15906250925)) (node (lf 8523341883) (lf 140754602934462) (lf 8523341883) (lf 8523341883))) (node (node (lf 4764917767) (lf 6375989319) (lf 9664102416) (lf 4764917767)) (node (lf 303139) (lf 69825498701915) (lf 12214829110) (lf 303139)) (node (lf 62125695672361) (lf 62129856897103) (lf 62125695672361) (lf 62125695672361)) (node (lf 4228259873) (lf 3211529) (lf 4228259873) (lf 4228259873))) (node (node (lf 1946329107) (lf 132506252353741) (lf 16107044892) (lf 1946329107)) (node (lf 56627600613383) (lf 53332622934096) (lf 1015875) (lf 56627600613383)) (node (lf 29140413874196) (lf 62129722499121) (lf 29140413874196) (lf 29140413874196)) (node (lf 46734412128261) (lf 3326247) (lf 46734412128261) (lf 46734412128261))) (node (node (lf 5838659603) (lf 51682885648406) (lf 17046986878) (lf 5838659603)) (node (lf 468400752277356552) (lf 131407143297191) (lf 1925204) (lf 468400752277356552)) (node (lf 4094124085) (lf 8389615707) (lf 4094124085) (lf 4094124085)) (node (lf 1035941177349128326) (lf 3342661) (lf 1035941177349128326) (lf 1035941177349128326)))) (node (node (node (lf 1409359877) (lf 1794243) (lf 3309923) (lf 1409359877)) (node (lf 1270064576834265106) (lf 68725987057749) (lf 16107044916) (lf 1270064576834265106)) (node (lf 4228243495) (lf 909419) (lf 139653412798566) (lf 4228243495)) (node (lf 69823216705591) (lf 17249059056) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 1122313) (lf 16040714439) (lf 11274616860) (lf 1122313)) (node (lf 1368227) (lf 69825364451415) (lf 688195) (lf 1368227)) (node (lf 91882494582086001678942224) (lf 62129856700463) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 4161142816) (lf 3293463) (lf 4161142816) (lf 4161142816))) (node (node (lf 46732801122323) (lf 6107603027) (lf 426019) (lf 46732801122323)) (node (lf 88859811084653856798556166) (lf 53332488618016) (lf 688200) (lf 88859811084653856798556166)) (node (lf 34088551858198) (lf 508966138500743216) (lf 34088551858198) (lf 34088551858198)) (node (lf 1630279) (lf 3260715) (lf 1630279) (lf 1630279))) (node (node (lf 47832446984211) (lf 122060287959190) (lf 11274879016) (lf 47832446984211)) (node (lf 876603) (lf 1071984270166769830) (lf 17046683732) (lf 876603)) (node (lf 4094074925) (lf 68727731888189) (lf 4094074925) (lf 4094074925)) (node (lf 57729259986953) (lf 3195211) (lf 57729259986953) (lf 57729259986953))))) (node (node (node (node (lf 9518817198302440767492) (lf 468418346611163144) (lf 3178845) (lf 9518817198302440767492)) (node (lf 14429905047) (lf 6376104027) (lf 139649252048936) (lf 14429905047)) (node (lf 3288703013) (lf 66527500754985) (lf 131955757547606) (lf 3288703013)) (node (lf 8389107741) (lf 68726725247036) (lf 8389107741) (lf 8389107741))) (node (node (lf 4630814725) (lf 6241755205) (lf 3342701) (lf 4630814725)) (node (lf 1318945) (lf 51132995575837) (lf 12214403126) (lf 1318945)) (node (lf 16040452239) (lf 68727060930637) (lf 17047576702) (lf 16040452239)) (node (lf 17114325179) (lf 3227907) (lf 17114325179) (lf 17114325179))) (node (node (lf 4899086345) (lf 53331750395977) (lf 589852) (lf 4899086345)) (node (lf 10773132750418740527108) (lf 140202833862875) (lf 15033983072) (lf 10773132750418740527108)) (node (lf 3959873587) (lf 140203773452495) (lf 3959873587) (lf 3959873587)) (node (lf 680003) (lf 3227941) (lf 680003) (lf 680003))) (node (node (lf 5704425477) (lf 50583239802948) (lf 1335380) (lf 5704425477)) (node (lf 127005875298439) (lf 129757942939812) (lf 16107044936) (lf 127005875298439)) (node (lf 855785096552431766) (lf 1007699) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 56629748359175) (lf 3244349) (lf 56629748359175) (lf 56629748359175)))) (node (node (node (lf 1204359) (lf 876621) (lf 3342685) (lf 1204359)) (node (lf 2214764553) (lf 8255168603) (lf 589876) (lf 2214764553)) (node (lf 3020201997) (lf 62129453998121) (lf 15033262176) (lf 3020201997)) (node (lf 95509714816837451367415836) (lf 69827176415294) (lf 95509714816837451367415836) (lf 95509714816837451367415836))) (node (node (lf 2617319431) (lf 5436465223) (lf 3252619) (lf 2617319431)) (node (lf 270353) (lf 105181121517887267174711324) (lf 126456051843126) (lf 270353)) (node (lf 3288719377) (lf 16175177901) (lf 17046683772) (lf 3288719377)) (node (lf 17114325167) (lf 3318163) (lf 17114325167) (lf 17114325167))) (node (node (lf 1543675923) (lf 62128917192721) (lf 15435874332) (lf 1543675923)) (node (lf 56628003282983) (lf 17114587351) (lf 16107044931) (lf 56628003282983)) (node (lf 33538661720085) (lf 62129856946225) (lf 33538661720085) (lf 33538661720085)) (node (lf 1613893) (lf 3211559) (lf 1613893) (lf 1613893))) (node (node (lf 46732801122309) (lf 1761367) (lf 16107462768) (lf 46732801122309)) (node (lf 468400752277372964) (lf 495453140528414758) (lf 15033172052) (lf 468400752277372964)) (node (lf 4228358203) (lf 679987) (lf 4228358203) (lf 4228358203)) (node (lf 98531217785703672605851654) (lf 3178821) (lf 98531217785703672605851654) (lf 98531217785703672605851654)))) (node (node (node (lf 1597587) (lf 12175328519692063703106) (lf 3342687) (lf 1597587)) (node (lf 2147647496) (lf 68725718605909) (lf 15435874356) (lf 2147647496)) (node (lf 3288719399) (lf 132506789404841) (lf 139653010145376) (lf 3288719399)) (node (lf 4228309039) (lf 1153061708313116862) (lf 4228309039) (lf 4228309039))) (node (node (lf 4765048839) (lf 7449731143) (lf 9664364560) (lf 4765048839)) (node (lf 319523) (lf 53332690001999) (lf 139650191573046) (lf 319523)) (node (lf 7583703085) (lf 62129856897071) (lf 7583703085) (lf 7583703085)) (node (lf 4094042145) (lf 3244301) (lf 4094042145) (lf 4094042145))) (node (node (lf 3556941843) (lf 123709085556881) (lf 983068) (lf 3556941843)) (node (lf 56628540203047) (lf 436900847076114464) (lf 1597564) (lf 56628540203047)) (node (lf 32988905898004) (lf 508967238281003088) (lf 32988905898004) (lf 32988905898004)) (node (lf 11953832472922519257092) (lf 3162411) (lf 11953832472922519257092) (lf 11953832472922519257092))) (node (node (lf 3691175943) (lf 47834259308566) (lf 11274715176) (lf 3691175943)) (node (lf 8560081976655523119240) (lf 130857454854342) (lf 16107044948) (lf 8560081976655523119240)) (node (lf 4094124061) (lf 8389615675) (lf 4094124061) (lf 4094124061)) (node (lf 44535120453701) (lf 3293511) (lf 44535120453701) (lf 44535120453701)))) (node (node (node (lf 2483101701) (lf 1053962173398220994) (lf 3342691) (lf 2483101701)) (node (lf 51131384569883) (lf 53332555767837) (lf 1015860) (lf 51131384569883)) (node (lf 7449468967) (lf 876643) (lf 16107044971) (lf 7449468967)) (node (lf 69823216672815) (lf 17248944352) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 2751537159) (lf 16040714383) (lf 426012) (lf 2751537159)) (node (lf 1351717) (lf 69825364418639) (lf 1597524) (lf 1351717)) (node (lf 132503030833321) (lf 69826438291503) (lf 132503030833321) (lf 132503030833321)) (node (lf 4026925088) (lf 3244315) (lf 4026925088) (lf 4026925088))) (node (node (lf 1946329093) (lf 5704933395) (lf 1335348) (lf 1946329093)) (node (lf 88859811120682653817520134) (lf 141302345441441) (lf 14362001480) (lf 88859811120682653817520134)) (node (lf 30239925518358) (lf 9445818464107210014928) (lf 30239925518358) (lf 30239925518358)) (node (lf 47834058006599) (lf 3309867) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 47832446984199) (lf 122060220711062) (lf 11274977320) (lf 47832446984199)) (node (lf 10994736881380318609442) (lf 1908841) (lf 123159664394326) (lf 10994736881380318609442)) (node (lf 4094074909) (lf 68726792364093) (lf 4094074909) (lf 4094074909)) (node (lf 44535120437257) (lf 3244363) (lf 44535120437257) (lf 44535120437257))))) (node (node (node (node (lf 1106053) (lf 468418346611146760) (lf 3244381) (lf 1106053)) (node (lf 2214780949) (lf 6241869907) (lf 12214255668) (lf 2214780949)) (node (lf 4094042157) (lf 57731273269289) (lf 14362312790) (lf 4094042157)) (node (lf 33538661785629) (lf 2089087) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 13221568645) (lf 7315497029) (lf 3211631) (lf 13221568645)) (node (lf 270365) (lf 68725718556701) (lf 12214501430) (lf 270365)) (node (lf 1450033) (lf 68727060930605) (lf 16107143280) (lf 1450033)) (node (lf 12819292335) (lf 3252619) (lf 12819292335) (lf 12819292335))) (node (node (lf 4899282953) (lf 62127843418185) (lf 688156) (lf 4899282953)) (node (lf 11611218085) (lf 140202833862871) (lf 15435874371) (lf 11611218085)) (node (lf 3691405331) (lf 8855513644349823500462) (lf 3691405331) (lf 3691405331)) (node (lf 811075) (lf 3309861) (lf 811075) (lf 811075))) (node (node (lf 5704687637) (lf 50583239802900) (lf 14362632278) (lf 5704687637)) (node (lf 6715398561535624495238) (lf 1892455) (lf 1015880) (lf 6715398561535624495238)) (node (lf 104465886920854) (lf 1007667) (lf 104465886920854) (lf 104465886920854)) (node (lf 56630687948871) (lf 3277117) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 1335431) (lf 745551) (lf 3211615) (lf 1335431)) (node (lf 2147663892) (lf 4501428942933745877018) (lf 688180) (lf 2147663892)) (node (lf 7315234853) (lf 66527500509225) (lf 15772418144) (lf 7315234853)) (node (lf 1564735) (lf 69826371108926) (lf 1564735) (lf 1564735))) (node (node (lf 4764803079) (lf 6376005711) (lf 3187075) (lf 4764803079)) (node (lf 794657) (lf 1826911) (lf 12214689846) (lf 794657)) (node (lf 7583703087) (lf 1957999) (lf 7583703087) (lf 7583703087)) (node (lf 4228358193) (lf 3326211) (lf 4228358193) (lf 4228358193))) (node (node (lf 3422740499) (lf 132506252353743) (lf 876572) (lf 3422740499)) (node (lf 30239321546759) (lf 1843297) (lf 16107724912) (lf 30239321546759)) (node (lf 32988906012708) (lf 62129856716849) (lf 32988906012708) (lf 32988906012708)) (node (lf 46734412161093) (lf 3227943) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 1237015) (lf 52232641372183) (lf 1335416) (lf 1237015)) (node (lf 468396903785332744) (lf 468430992672604198) (lf 15435874388) (lf 468396903785332744)) (node (lf 4228341811) (lf 67076786634802) (lf 4228341811) (lf 4228341811)) (node (lf 98531217821735768159698950) (lf 3260741) (lf 98531217821735768159698950) (lf 98531217821735768159698950)))) (node (node (node (lf 873787397950718084) (lf 1679555) (lf 3162467) (lf 873787397950718084)) (node (lf 1270046982634954770) (lf 51133398294557) (lf 876596) (lf 1270046982634954770)) (node (lf 4228259887) (lf 16175145129) (lf 131956831289446) (lf 4228259887)) (node (lf 8523341879) (lf 140203706269886) (lf 8523341879) (lf 8523341879))) (node (node (lf 13355901063) (lf 7449862223) (lf 286748) (lf 13355901063)) (node (lf 417827) (lf 69825498701911) (lf 589891) (lf 417827)) (node (lf 7583703081) (lf 69826572574799) (lf 7583703081) (lf 7583703081)) (node (lf 4161241136) (lf 3211543) (lf 4161241136) (lf 4161241136))) (node (node (lf 5704425491) (lf 132506252353681) (lf 1015836) (lf 5704425491)) (node (lf 56628540137479) (lf 53332622934048) (lf 17046683715) (lf 56628540137479)) (node (lf 1499191) (lf 508967238281003056) (lf 1499191) (lf 1499191)) (node (lf 11953868503918561476612) (lf 3195179) (lf 11953868503918561476612) (lf 11953868503918561476612))) (node (node (lf 5838659591) (lf 51682885550102) (lf 100066832859176) (lf 5838659591)) (node (lf 8560118009301034107016) (lf 130857454854310) (lf 983124) (lf 8560118009301034107016)) (node (lf 8389107771) (lf 8523833435) (lf 8389107771) (lf 8389107771)) (node (lf 57729259987013) (lf 3342663) (lf 57729259987013) (lf 57729259987013)))) (node (node (node (lf 4630585349) (lf 5436448837) (lf 3178861) (lf 4630585349)) (node (lf 51131384602653) (lf 68725987057741) (lf 17046683700) (lf 51131384602653)) (node (lf 7449600047) (lf 1007723) (lf 1015915) (lf 7449600047)) (node (lf 11732696719070832541742) (lf 3162371) (lf 11732696719070832541742) (lf 11732696719070832541742))) (node (node (lf 4899020807) (lf 1712209) (lf 12214255644) (lf 4899020807)) (node (lf 29140078370853) (lf 12913153249393756520526) (lf 14362001475) (lf 29140078370853)) (node (lf 3691421747) (lf 61029808201775) (lf 3691421747) (lf 3691421747)) (node (lf 1597507) (lf 3326235) (lf 1597507) (lf 1597507))) (node (node (lf 3557007381) (lf 6107619411) (lf 12215148598) (lf 3557007381)) (node (lf 88859811120685952352403462) (lf 8302034753247350751392) (lf 15033172040) (lf 88859811120685952352403462)) (node (lf 34088551759894) (lf 9445818464106941382832) (lf 34088551759894) (lf 34088551759894)) (node (lf 56630151028807) (lf 3326251) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 10256777044238822162438) (lf 1777878) (lf 126455112319016) (lf 10256777044238822162438)) (node (lf 1417379) (lf 66528037642343) (lf 126458199326806) (lf 1417379)) (node (lf 8389107765) (lf 68727664902236) (lf 8389107765) (lf 8389107765)) (node (lf 57729259970569) (lf 3260747) (lf 57729259970569) (lf 57729259970569))))))
set_option maxRecDepth 65536 in
private def p2545636 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23a297c1e104e1 0xdc41c6453180ce 0x14d612c82728a67 0x14de1bf836504c9) (w 0x4fc29cc06702a1 0x67406581588a77 0xf041ec80c301fa 0xe7c1d283a1074e)) (q (w 0xcc41c5453d800a 0x15061b3815a8a7f 0x99a2a1c13f02b5 0x17c0a8454584b2) (w 0x584074454782fa 0x10c41fd40e98246 0x15260d6810082c3 0x58a0b2c1ab02c9))) (q (q (w 0x65c1c641638356 0x153609f81528a97 0x10021d6c3ad0775 0x3f410a83dd0826) (w 0x3f41d883de8777 0x11bc268801687bf 0x68e0d1810088df 0x9a2268c25904d1)) (q (w 0xf7407e454f86da 0x15461b8838287bb 0x111a2a9c1970375 0x4fc0a745558156) (w 0x15661b383828aaf 0x109a2adc24b05b1 0x109e1a0821502c2 0x5622aec17d0379)))) (q (q (q (w 0x10b41d2455f827e 0x158e00283d90ac3 0x854002856107f9 0x159619183808ac3) (w 0xeba2b3c18f02b1 0xfb40ea43af8762 0x8541fc83b18742 0x15a61b8837e87db)) (q (w 0x99a2b5c1970abd 0x5622b6c29d00d6 0x4dc0de456f86ce 0x15ce0bf83828ae3) (w 0xd722bac24b05b5 0x6e2089c35f0226 0x61421e435d815e 0x15de064815e86bf))) (q (q (w 0x9da2bcc2a1088d 0x5fc0de457b855e 0x15fe09f815c8afb 0x3c22c0c3270701) (w 0x17c22c430d861a 0x1616030843c8b07 0x122c3c17f0a75 0x2521d2c3a7074a)) (q (w 0x1e413a43a7815e 0xdfa2c5c2590b13 0x107c194458d844e 0x163e10a83f90742) (w 0x10fa2c8c061087d 0x19c2a645938152 0x158e2b180fc8b2b 0x5422cbc0470409))))) (q (q (q (q (w 0x5fc033859986ce 0x4fc0a845738ae6 0x15ca2cec17f0b37 0xa6c16d459f8536) (w 0x168e12582008b43 0x5621ecc3d901f9 0xff410a45a586d6 0x169e1b2838287fb)) (q (w 0x153c0a945a984ca 0xa74030826a8b57 0x161603385848b5b 0x2522d7c17d08a1) (w 0xd9c1c645b180c2 0x16d614c82648b67 0xe861d0839f0009 0x115a2dbc29d04cd))) (q (q (w 0xec41cf45b98152 0xa7416b439f800a 0x16ee03385448763 0xb5a2dec185087d) (w 0x1d404945bf8536 0x170e12c82748b83 0x10fa2e2c17d0a75 0xa7422445c7853a)) (q (w 0x172e2db843c8b93 0x114a0f8c1cb03e1 0x18c04a45cd80be 0x174602180948b9f) (w 0x156a2e9c17d088d 0xd3c16c45d5815e 0x9d41b6815c869f 0x176605781bc8baf)))) (q (q (q (w 0x5422b2c17f0ac9 0x5fc0a845db8ab2 0xa842ac85dd80be 0x4fc2ee455982fe) (w 0x177e0d283968bbb 0x17860c5806b02a1 0x178e19381890701 0x58610a8161081d)) (q (w 0x4e40de42c38586 0x179e05384588bcb 0x1342186c0470619 0x11c07845e980ce) (w 0x17b602f844a8bd7 0x6f22f7c0a70895 0x15122f8c185014e 0xda417545f3854e))) (q (q (w 0x1842f945f584ea 0x17e615382668bef 0xbc22fdc2cb0725 0xd8c17545fd81a2) (w 0x18061b883888bff 0x180e187830509c1 0x12302c3310c01 0x6a40d143af875e)) (q (w 0x6a619883568347 0x12ca303c3710715 0x15241c945bd8b7a 0xe4a2a4c3430bbe) (w 0xd1a2efc101034a 0x72c0f943218642 0x7260e481d883e7 0x3a2073c0bb01cd)))))) (q (q (q (q (q (w 0xc6419540e98176 0xca618c832883b3 0x36206ec0b501b9 0x2d406f40d9816a) (w 0x2d605a80da81bf 0x75a06dc0b70291 0x7040ea41498382 0x75e0e181ee83ab)) (q (w 0xd020f6c1c303d9 0xc7417141ef8636 0x30e05980c285c7 0x14f2062c0b30189) (w 0xeac002432b8166 0xd1e1d180048683 0x3f2002c3a90009 0xf5c07e43a387aa))) (q (q (w 0x3f61ed80fc8753 0x85206dc3e301b5 0xfec10a43ab87f2 0xf5e1ff821487ab) (w 0x8521edc4010429 0x106417142158806 0xfe620e82e287c7 0xb8a1fdc41b05c5)) (q (w 0x10bc1e542e3882e 0xe8e21783a28797 0xb8a1d5c42f0755 0x10c41e142e3885e) (w 0xd1e21883468787 0xf521d4c4310751 0x10b41e243d58862 0xf3e21683ce878b)))) (q (q (q (w 0xfba1f1c42d07c5 0x10a400243ef8852 0x3f621480fc800b 0xfc21ebc42907ad) (w 0x104c1fa43f18826 0xffe209840a87eb 0xd02200c4130821 0x104c1ed43418826)) (q (w 0xf261f583c887b7 0xf4a1dfc3eb077d 0x86400b43d387d6 0xfae26580168433) (w 0x5a0dfc1bf002d 0x85c00b41cb8396 0x86e10d8016842f 0x5a201c4b9002d))) (q (q (w 0x135400b440b897a 0x104e26c80168823 0x5a20bc4cf002d 0x128c00b44198982) (w 0x107626280168837 0x5a214c48b002d 0x5410e40178886 0x2e005821c802b)) (q (w 0xfaa008c0110439 0x11840df421d88d6 0xfae05c83f8837f 0xb8a1fcc0b907f5) (w 0x2e41f142e38172 0xf8e23184028173 0x10421fdc4650815 0x11cc209440388e2))))) (q (q (q (q (w 0x104623684168817 0x106a209c4670831 0x11a420e441788be 0x106e22e84288833) (w 0x54a00bc439002d 0x5fc22b441d86d6 0x5042b1442982fa 0x544060842d8286)) (q (w 0x38417c442f82aa 0x12340f084948863 0x9840f183a48887 0xd7a22ec27304ee) (w 0x2bc2ba435f82fe 0x97412d856088bf 0x118e2a7815088c3 0x119e06680d30ac5))) (q (q (w 0xbb2234c0710749 0xc6c1ab446b81a2 0x141dc446d8632 0x51c0ad43b980fe) (w 0x56a245c07108e7 0x3f41f344a386da 0x14c1a043e7831a 0x2c008840a8973)) (q (w 0xcc417544bd8a4a 0x92612482da8983 0x147a234c07508d1 0x131618c831f0702) (w 0xe0a265c31f06fd 0x4641c544cf86ea 0x4542b784d5822e 0xdac17744d9822e)))) (q (q (q (w 0x45c08a815e8a7b 0x132e18c84ca8a9f 0x133a2b7c1070709 0xcc177457582ee) (w 0x10403280948c13 0x182601886088c17 0x102402b80530559 0x14e1fe83d7074a)) (q (w 0xab60c983790719 0x252306c1930371 0xf42e0460f808e 0x426084856e8c23) (w 0xe4c1cb83430739 0x184e1bc838a8adf 0x185610f82230a6d 0xe0a30bc42b03dd))) (q (q (w 0x5dc306461986e6 0x4a409883dc8c1b 0x2c00884128c37 0x67a209c503002a) (w 0x96c132419f87d2 0x140e0d6839287d3 0xace15c82b307b5 0x12f629280150979)) (q (w 0x75a292c08502c5 0x75e1038201007e 0xca40ea83f10845 0x99c08880230c3b) (w 0x65406a81588c3f 0x11a406b815c81ab 0x35e1ee83d90682 0xbaa310c17f0701))))))) (q (q (q (q (q (q (w 0xe3a311c33303be 0xc0c23f46258662 0x19c133447b88f6 0x1cc03b83ae88ff) (w 0x11761fe821508ba 0x4260c181090379 0xa2e142828b04cd 0x189e0e281c30b11)) (q (w 0x7040e2806704d1 0x5f402f859a8c53 0x18b6057808e8c57 0x168a317c13f06dd) (w 0x168e0e081c30612 0xe4212bc25705c1 0x70c13a43918686 0x5f40a84631838a))) (q (q (w 0xc3c101463380d6 0x12dc02381c10386 0x18de16583948c6b 0x122409f85470881) (w 0x11602280948a8f 0x6e231cc6290975 0xdc13d463b832e 0x1e40ad463d84f2)) (q (w 0x190605381b88c7f 0x190e0e081c30405 0x1602250c5470941 0x65c0ad45478306) (w 0x1e4322c13f0b03 0x192609b83588c8f 0x1302325c1ab02cd 0xfea260c1c70386)))) (q (q (q (w 0x13cc008800b002a 0x64402685628c9b 0x158e0ac80d502ba 0x193e11482850429) (w 0xb62328c0790a69 0x188a045c2050116 0x1b41d746238602 0xa6c2d4465380b6)) (q (w 0x195e0bf81d88cab 0x196618183090a2d 0xe0a216c42d02a1 0xc4c218465b8312) (w 0x197e08783848cbb 0x496092823d0641 0x8f60c4865f029d 0x1f40ae803504e9))) (q (q (w 0xc86053857080fb 0x23a32fc2910aa1 0xc141764661814e 0xbdc11d81f08cc7) (w 0x54c02f84368477 0x8ee11d8430886f 0x10da124c2990491 0x2ce22d80b3016e)) (q (w 0xfe205bc37706dd 0x71c05c43f9838e 0xfae0e383ea8173 0x193a0e3c1c705c5) (w 0x42c32b42e38632 0x10de15186148863 0x116e14982990429 0x176059805d0971))))) (q (q (q (q (w 0xe7a23dc60308f5 0xe6412b439f8166 0x1e4023809084af 0x98403982748973) (w 0x1694176461583c2 0x193e0f082ea8b4b 0x158232bc0790121 0x14d4138807303ce)) (q (w 0x103c16045618166 0x135c291840f87aa 0x1ec0a3815c8ccb 0xa8c2c682648ccf) (w 0x19ae08280c48cd3 0x9f2336c3c10189 0x4741ac466f858e 0x60c1c14671822a))) (q (q (w 0xddc15d83888ce7 0x15062a0838a8ceb 0x14e21fbc3f703d9 0x88416b45398282) (w 0x2cc217467785b2 0x119e0598466885f 0x121d0c0b30741 0x2cc1a340058166)) (q (w 0x11860598460868f 0xe921d7c0b3075d 0x2cc1a043a58166 0xf7605983dc8683) (w 0xf621efc0b307bd 0x2cc1d143d98166 0xea605983a88747 0xee207ec0b301f9)))) (q (q (q (w 0x2cc1dd43b98166 0x186e059861a8777 0x14a1f3c0b307cd 0x2cc23440538166) (w 0x35e05980d688d3 0x158a22ec0b308b9 0x2cc21645638166 0x2ce0598652885b)) (q (w 0x194e1a083d10169 0xbba33cc34107b9 0xc4c17b467b83ca 0xd041e3467d81c2) (w 0xf3c06c467f8186 0x92c1ac40d987b2 0x2c00884188d03 0x85220cc50f002a))) (q (q (w 0xdac176450f875e 0x111a341c0d102ba 0xaa2342c06700be 0x19fa343c3ab080a) (w 0x860a781510042 0x1a2615e81dd04e1 0xff207ec0fd033d 0x176a0cfc2b50562)) (q (w 0x143a345c2a700d6 0x4fc31f468d839e 0x1a3e18882f68c7f 0x562348c0b907f9) (w 0x344078469381a2 0x1a4e09f86928d2b 0x15fa34bc0670121 0x9341ac469981a2)))))) (q (q (q (q (q (w 0x1a6e0ed82fa849b 0xdba1fbc3af07ed 0x8bc28740b98172 0x1a7e2d981588d3b) (w 0x128e03c84a30b11 0x13cc290868b08a1 0x6da228c4990b5e 0x50c233449982fe)) (q (w 0x1bc0b344f38282 0xa541bf4521831e 0x6ac2fd45af86e6 0x1a860c786368bf7) (w 0x14f6068853d02b1 0x53a351c04701e5 0xcd41dd46a5817a 0x1aa60a681bc8d4f))) (q (q (w 0x9da355c3710701 0x92c0f083010116 0x9de03384628117 0x35a356c04308d1) (w 0x1c404746af80aa 0x1ace02a850e8d63 0x107a35ac14502b1 0x50c1dc46b78746)) (q (w 0x1aee0c986128d73 0xe9235ec11b01e1 0x1512067c3d9019e 0xeba2a2c535010e) (w 0x6da35fc07300ee 0xa6416d46c1826a 0xbc01685d68d87 0x5c404c45d780f2)))) (q (q (q (w 0x5c61d483cc8133 0xd52362c22106b5 0x886192837f0442 0xf720b8c1710169) (w 0x14fa1bfc1990326 0x19a22ffc3310bfe 0x8d410a466984b2 0x1b261b182ec8d8f)) (q (w 0x1b2e08d811f05d9 0x15b2366c29b0705 0xe92367c63306da 0x1dc04846d180da) (w 0x8bc1ac46d3807a 0x8cc13a46d5846e 0x42c1ee46d78a6a 0x3cc1a0811b02da))) (q (q (w 0x1dc0dd81bd01e2 0x9d236cc0870112 0x7ae35f83af03d6 0x1b6e21b832506b5) (w 0xc7c07d80db06dd 0x6e404386d681b7 0xdbc14a816f07fa 0xf741ba857502ee)) (q (w 0x19412c8341074a 0xa241b740fb80ae 0x5de11a860082df 0xaaa36bc2bd04e2) (w 0xaaa1ebc3d70812 0x9c435f828b081a 0x9a411281c104ea 0xaaa36ec25904ce))))) (q (q (q (q (w 0xb2c12b420f841e 0x36e18e80da84af 0x37a36fc2950c31 0x45607780f3022a) (w 0x1b7420282330755 0x9a4112828b0556 0x116a36ec25904ce 0xb4415a808f0d7e)) (q (w 0x242370c25904ce 0x1b8e35f83af007a 0x31407880f901bd 0x1b6206fc1150cd6) (w 0x1dc1a082ad0c36 0x8bc10a42ad80e6 0x141cf80db0b2e 0x1cc03c81c10d7e))) (q (q (w 0xd5428e400584de 0x99410f82da81b7 0x1b660cb838a8cd7 0xe7a16fc2df0a19) (w 0xfb2372c01f03f2 0x244119801f03f2 0x7c04a46e784ea 0x99c37082d10dd3)) (q (w 0x1b9a168c25904d2 0x9a411285350516 0x10ea370c25904ce 0x58c24f46eb80c2) (w 0xc6418f86208ddb 0x115c14a82148ddf 0x2540ee80a7089e 0x1cc37186e5073e)))) (q (q (q (w 0x9c40e1853500ee 0x9641338269044a 0x6d40aa849c8dc7 0x1bce04f81548de3) (w 0x124c21982570935 0x6d42998155093e 0x1bc405681370366 0x9430580f3014a)) (q (w 0x9a414886e3003e 0x1bb212bc25904ce 0x19424b8487055a 0x1bc0b5825700ce) (w 0x9c40e1853500f2 0x14373425784b2 0x160e086d3092e 0xc7c18e814306dd))) (q (q (w 0x9d404886e10dca 0x29416f8214855b 0x9fc04a823f045e 0x1afc1cf80470b2e) (w 0xabc136807304de 0x1415681c10da6 0x704148828b0da6 0x9641338269044a)) (q (w 0x19a410a400584ae 0x8fe15d82bd06e2 0x10f2002c5850009 0x74424642578be6) (w 0x1412c806504d2 0x9bc0da815484df 0x182c134802501e6 0x96400280650082)))))))) (q (q (q (q (q (q (q (w 0x10612c85ca800b 0x99416a821f073d 0x37c0f081e708b6 0xd1c1a083cd078e) (w 0x19404380890d7e 0x1cc03c84970082 0x9c40e1853500ee 0x77410a404184b2)) (q (w 0x1dc03986bf073e 0x1b941d340df8386 0x99c134829903cf 0x1dc0e1804100ce) (w 0x96429a827100e6 0x125c2c282d08083 0x9be00280410912 0x18a4033844f05a1))) (q (q (w 0x14020826f0ada 0xa24363400584b2 0xd041bf838d071e 0x37c14b843a8083) (w 0x10ea137c2250902 0x9bc0128155013e 0x1cc03b86e5012a 0x89423c853504e2)) (q (w 0x11d4033826704d2 0xaaa04fc00504b2 0x173c0aa80a702fe 0x1afc202801f004a) (w 0x121415e82150756 0x1bc03c847702c6 0x120423c816b0dc2 0x9641338269044a)))) (q (q (q (w 0x11d4033809f0516 0x1dc0f3409f800a 0xb4429a827100e6 0x99c1348225013e) (w 0x11d423c848100ce 0xfaa04fc259000a 0x77428741638792 0x4dc23641e783a2)) (q (w 0x1061d7804084df 0x1a414b82a50a1d 0xc7c18e836e84ff 0x2fc0bd81548513) (w 0xddc11a83d68523 0x10f214cc38d071e 0x2fc195406980d2 0x5b41c642ad827e))) (q (q (w 0xd0c17a42d586f2 0x7740ea42df8622 0x101420483ab07de 0xf6217ac2250556) (w 0xff2099c1330256 0x83a188c2a3052a 0x8941cf42098412 0x1532107c26704d2)) (q (w 0x79a195c06d0182 0x115a0f3c1cf03c6 0x8a4362437980d6 0xe7e36a828507ae) (w 0x1a3a028c07b00a1 0xfc41e343a78686 0x16602c827e87df 0x81a13fc07b08e5))))) (q (q (q (q (w 0x159c1ca44098036 0x17f4177832f06d6 0x114408042ef81a2 0x10ce22885488203) (w 0x177a0d1c4510345 0x1144005447388a2 0x4622880108017 0x147a00ac4510029)) (q (w 0x19a41dd44518996 0xf7223bc5750ce6 0x3ac0024479832a 0x143e01580f0800b) (w 0x1f202cc05904d1 0x1526059807d827e 0x114a2b3c0610895 0xcb4172456d80d6))) (q (q (w 0x4022cbc317018e 0x9642a441ad835a 0xd9c35282e48a93 0xe12191c3830646) (w 0xbc13a45cb82fe 0x15c35f8093075e 0x53a2efc259015e 0x5ec1ee45f386ce)) (q (w 0xde424e45fd82e6 0x1a960c2843a8d1f 0x99a2f9c5f30705 0x10fa362c2590b0a) (w 0xcbc1ca46c78d9e 0x177e03285de872b 0x1b14371c2a70879 0x76c32e84428dcf)))) (q (q (q (w 0x1b9e373849c8ddb 0x112a378c65d0a15 0x1bd6362829b054e 0xe9413f809900a1) (w 0x15240a98269004a 0xefc12c807d027e 0xefe03386e68133 0x1b9c1df862905a1)) (q (w 0xefe03c86e085a3 0xb4637a82d10a25 0x89420a80b304d1 0x1056142840f0582) (w 0x8242068099080d 0x96403e8285082a 0x43c1e080c28133 0xd9c01283810742))) (q (q (w 0x1cc13b815102aa 0x826002806700ee 0x103c119817f0b86 0xb4416786e7050a) (w 0x1b9c31486c50546 0xe8c06e8120881b 0x6d40d8817b0796 0x8dc202814105d6)) (q (w 0x10740aa82330472 0xf5c155809502a6 0x89400f80250002 0x19c31482690dba) (w 0xa140028259081a 0xb4416786e70d8a 0x12c096855c8003 0x26c050810d085a)))))) (q (q (q (q (q (w 0x941d283b5077a 0x5f4053853902aa 0x8cc13a807700e6 0x9643148269081e) (w 0x1ac16882cf050a 0x1b1400082a50dce 0x1b1420680988003 0x55c25082d1059e)) (q (w 0x19fa025c6e70002 0x9404e818700a2 0x1ac2a6815104d2 0x1f409f84a10096) (w 0x964373800102ae 0x402000c6c5000a 0x146a025c1a70342 0x151416b40518cba))) (q (q (w 0x1afc374826880d7 0x116a03ec2590bbe 0x2bc03e82d9045a 0x1ac29a82710386) (w 0x252035c00104b2 0x4400b407d8dca 0x3ea04cc00b002a 0xd641fc8327025e)) (q (w 0x854116823506aa 0x19435f83410ac2 0x96413880330386 0x110a04dc53500e6) (w 0x1bc138816501c2 0x412c84870a6a 0xdcc147409d813e 0x4bc36d809a8143)))) (q (q (q (w 0x2842a2810907b2 0x1941d283bd012e 0x15d413881c30066 0x14d4039826700c2) (w 0xe641c9409784b2 0x1b8c16580970936 0x5a4249849d0356 0x19440358001013a)) (q (w 0x79c02c406b8002 0x16614b825903ba 0x112a04bc17f0411 0x25a04dc13f0c66) (w 0x19c03540978c52 0x1f6053807c813b 0x1ac29a809708ad 0x894039807d0002))) (q (q (w 0x18a404e826704d2 0x14d412c82710066 0x992035c00100d6 0x784028407d8622) (w 0x194425a84e903b6 0x9641388005090a 0x6ea000c00100d6 0x2d2028c195025e)) (q (w 0x199c13f806b8236 0x16409a839e812f 0x74c0f681ef04ca 0xea41fa842b047e) (w 0xf441e983d5068e 0x51401a80b5079a 0x56c0af82e9023a 0x16612c82750a82))))) (q (q (q (q (w 0x102204ec1d10d19 0x7b40f78269048e 0xd1c1fa842b03a6 0xf341e883d307aa) (w 0x8d4174811d016a 0x1ec1c7869f06ee 0xcc00281970a96 0x429a825904e2)) (q (w 0x15c03283ae80f7 0xadc00280588143 0x9fc31382bd0576 0x16603c8001032e) (w 0xe2a06ec1c107d9 0xdfc19480fb8672 0x98c33984770ad2 0xdc433483db0846))) (q (q (w 0x2de1f580b68203 0x43612c858504d1 0x434244810104ad 0x127400082bb057a) (w 0x40437682708203 0x1423a8259090e 0x40402c807a8203 0x1ee2f480598912)) (q (w 0xdfc1c5834d036d 0xdc40bf83810bc6 0x43626a81b68203 0x55408780250185) (w 0x14090c17f0702 0xdc411f83c900b2 0x19c03d81c10002 0x1bcc2e7412d80b2)))) (q (q (q (w 0x1b8435f801f004a 0x89410a826300b2 0x70400082bd0576 0xaec15b822507ae) (w 0x1ec0e08001057a 0x1642dd812d825a 0x1b41d2831082cb 0x5a6134826500b6)) (q (w 0x98c18883c50241 0x180411a816906e2 0x96431482710066 0x16c03686788243) (w 0x1544133865b05aa 0x1804019811f0242 0x14cc314853504e2 0x4002825906e2))) (q (q (w 0x19d2002c16500b2 0xbd40cc86bf0c2e 0x74411281c10532 0xa5c06f412183c2) (w 0xd6a06fc1d1044a 0x6c40d98155021e 0x48403980950082 0x1a240fc80df0532)) (q (w 0x70400081d103ea 0x9c4019822504c6 0x1640b2853504b2 0x940d881548083) (w 0x1cc372820f012a 0x89413181c104b2 0x70414c80df8066 0x16ca090c2cf044a))))))) (q (q (q (q (q (q (w 0x104090863301be 0x9c416780590002 0x140b2853504b2 0xa4c22e400580f6) (w 0x1a240ed81e10de2 0x7040e8825904e2 0xa742224041844a 0x1403d804109be)) (q (w 0x1292000c00102ca 0x14255829303ce 0x429a807304e2 0x59412c807b0382) (w 0x604f80590b76 0x2da002c10b0185 0x1060e8809d075e 0x11fc000812d0ca1))) (q (q (w 0x125c000c05904b2 0x1ee310851e80b3 0x418c831f00b2 0x16611982c08003) (w 0xe2a04fc3310c9d 0x140c23940b7823a 0x4360cc810c81bf 0x4860bf85990c41)) (q (w 0x7c2096c32f05f5 0x4941cb4165868a 0x9423140a38146 0x12cc2e28456824b) (w 0xa8c14a83ba82d3 0x68635b8328830f 0x4b20d3c0ad0bc9 0x5ec061412d83b6)))) (q (q (q (w 0x11e20e9c15102a6 0x12c0b341e78322 0x59e00e81548097 0x74a0f6c24707ad) (w 0x6d41ad41f186d6 0x7e615b85d483eb 0xbaa104c0c10559 0x70404e420f86d6)) (q (w 0x8e60238696813b 0x54005801107c5 0x1654002853a847f 0x95e3178496800b) (w 0x6f20d2c1a50359 0x171422640ab8156 0x9fe09785fc835b 0x53a147c3330d4d))) (q (q (w 0x2fc1ee4297817e 0x9be185826e8533 0x6a20e2c1c508c1 0xc1434a41a985fe) (w 0xab60e183f6854b 0xa3a0e1c1c30dc9 0xc04b428f8636 0x1060e08040812f)) (q (w 0x1a2a0e1c02f0385 0x2b402242b78316 0x4460888356808b 0x166215ec0c102a5) (w 0xc3c26f42c18362 0x1254181848c85a3 0x12c418484a485ab 0x126c184848c85d3))))) (q (q (q (q (w 0x139417f84e085eb 0x54e0a1815285f7 0x6ea1a2c07704e5 0xdfc13fc1b904fe) (w 0xd6e0cc80fa86af 0x8ea08ac0c10229 0x14840dc423b81c2 0xdfa1cfc0a70cc2)) (q (w 0x5f41cf437f826a 0x5d40c083dc873f 0x6e41bf81bc82eb 0x60407c85fc8303) (w 0x5040a840f986ae 0xcbc34d84a28303 0x1e42bb80790a82 0x98414483a886af))) (q (q (w 0x5b405a8653079a 0x46c00e85d70216 0x18fc0ae86570b36 0x55c250813f0a9a) (w 0x94432640b580f2 0x55408281bc84a3 0xc241aa426182f6 0xea6044863086ff)) (q (w 0x3ca156c02f0559 0xad415640f38d52 0x13a2139c27304ea 0xb141c842758606) (w 0xbee32c82fa855b 0x128c2fa818f0729 0xe5603c857b00f2 0x6f40dc813503cd)))) (q (q (q (w 0x9be137851c876b 0x7be1c4811f03dd 0x36e18c831b01b5 0x5220bac1750769) (w 0x8061028201003e 0x114a1dec1e10729 0xe7a1e6c4450612 0x9d428d439f80be)) (q (w 0xf46181844c84eb 0xf041d084c90745 0x5040a180770186 0x23c1308155022e) (w 0x17c0de81b902a2 0x59c04a43d582fa 0x5f402f83d502cf 0xf5e19786a087ab))) (q (q (w 0x13321f6c36b0d95 0x29c1ea43f78982 0xd5e0cb835687ab 0x101602e85d10681) (w 0x147c2628185089d 0x36c12584e28813 0xc6403d40db8a3a 0xc6c331407b863e)) (q (w 0x32c067431b863a 0x33e15b843e8197 0x7ca206c2270651 0x4fc35c41f38c7a) (w 0x2540a8802b0086 0x4b4138440f811e 0x6c047412d8c02 0xe41d3401b8126)))))) (q (q (q (q (q (w 0x62414b403985be 0x105608580ec852f 0x19e220ec54f0375 0x6c0498145005a) (w 0x122c20e815b02be 0x10760e582788037 0x76200bc2a1002d 0xb920ecc3df084a)) (q (w 0x54405e83670aca 0x9c2150c17f02aa 0x802172c25f050a 0x8a4343435386a6) (w 0x5860b082be8847 0x99a221c05b0da1 0x118602d845d84ba 0x252239c5a704cd))) (q (q (w 0x14da23bc08f0d5a 0x223cc1cf064a 0xdec0a8447f8612 0x169c2fc437b86ce) (w 0x2143254493854e 0x105c2ee8438892b 0x24009800f08e2 0x2ec1cf84388937)) (q (w 0x2420d80bb8936 0xd12004c00f0026 0xaa41a0825f0576 0x18c033805f00aa) (w 0x1d42a1400f87fe 0x86c05380988027 0x97e00482170432 0xfec04780610131)))) (q (q (q (w 0x72c10d866f00de 0x97c00482170432 0x8fe22f823e8133 0x9f4157855b07c5) (w 0x8fa1a2c0090396 0x86404c8419002e 0x100c004821b042e 0xe3c1a78418802f)) (q (w 0x1bc13e82af0592 0x65c0dd81350036 0x72c10d81bf043a 0x97c00482170432) (w 0x11e200bc0170816 0xd1420c401b8546 0x86c042827d0592 0x2410b82190396))) (q (q (w 0x5e00b841704be 0x26602b80650681 0x104c184800107f5 0x86c10b8219002e) (w 0x5e1f1846f0012 0x6ee36a83370c01 0x5d6038840502e9 0x12620dfc18b08b1)) (q (w 0xfc2e04217826e 0x86e0bc80ca8433 0x876242830f09d1 0x1a8a11fc11b01f9) (w 0x87c0a4425f861e 0x7b612181ec866f 0xbf4150c1cd0541 0x19c1a2c00109a2))))) (q (q (q (q (w 0x41c0828154869f 0xa6c21b82da87c7 0x20c040841c87f7 0x197c170408184f6) (w 0x10c01f83a48107 0x6142c2847285c3 0x8c06e4403854e 0x10160e785b481bb)) (q (w 0x18ea0f7c1ef0719 0xcdc101440b815e 0xd9c14b4203840a 0x742a643378a8e) (w 0x111a209c5cf00c6 0x5c2084417830a 0x10463758492802f 0x13e409b85f1088d))) (q (q (w 0x141c2f084488833 0x192a20dc4eb0922 0x5e00b80e5006e 0xd3411b8285084d) (w 0x6dc1c6838b0232 0xdc43108229098a 0xeea01bc17f0aa2 0x6e41c281170446)) (q (w 0x3960848575037a 0x57208cc0870371 0x582035c15b00d6 0x7620adc6d5048e) (w 0xc0404f415d8632 0x54e02a8152813f 0x3920ecc35106a5 0xc0c28c40e58996)))) (q (q (q (w 0x70c2e1422389ce 0x96413382250122 0x95c25741c389a2 0x172a12bc31f063a) (w 0x5fc0e682630646 0x181c29085c284c7 0x1bc2cb804a8603 0x38426885c3039a)) (q (w 0x12e238865d03b6 0x99413384cb01b9 0x16bc30f83e881bb 0x96410582950dbe) (w 0x2c0e582de839b 0x4625e80150022 0x1f200ac3990559 0x68c1c9407d874a))) (q (q (w 0x93c12980108347 0xbf41a180150226 0x4607f8399070e 0x3d407b80e90725) (w 0x1c0058027058a 0xd8412782530392 0x4f41968597018e 0xe6417e801108f6)) (q (w 0x461e884448017 0x400580090349 0x2e16583990726 0x5627383090a4d) (w 0x541e682b705e9 0x2e000800b004f 0x31e144869106dd 0xc02013c0270001))))))))) (q (q (q (q (q (q (q (q (w 0x197433e81db065e 0x27405984d081d3 0x3a412b84a5042a 0x4b433486d70576) (w 0xd9c00082fd04b2 0x12a07bc6290286 0x3dc259804b8d1e 0x14b207bc0e30052)) (q (w 0xc0402540ff869e 0x197433e81db065e 0x44e15d83da8097 0xdbc1fc8689025a) (w 0x12cc25783710cd2 0x3dc02584a1094a 0x417e825901fe 0x12e07182e7004e))) (q (q (w 0xfe409686d70225 0xdc4334825706de 0xb9c00082fd04b2 0x10426840f78942) (w 0x4fc1e98549012e 0x96434481570942 0x73c1bc84d08083 0xfac3178377042a)) (q (w 0xa412c86890082 0x147c0ab84a101d6 0x38c17380f709ce 0x2c0258157027e) (w 0x1342020c00b01fe 0x51c1d7809d00d2 0x31c10a80e9090e 0x19a409686890576)))) (q (q (q (w 0x1274246848906e2 0x38c0208497093e 0x2c00082fd04b2 0x120a020c02905ce) (w 0x11d2025c4e7061e 0x12a034c48d061e 0x25e0008069068a 0xaec0a584c50429)) (q (w 0x10ac1f581ef06de 0x1a404b86290166 0x9641b886690dae 0xa417380270692) (w 0x87400080410096 0xa600580010082 0x170c063804f0139 0x134413381f7052a))) (q (q (w 0x106000866904b2 0x10ac10a82bb03dd 0x78c033848c809f 0xc03b85c30386) (w 0x1de2fb84448007 0x25e240823b095d 0xdc426881c10081 0x13a020c2590dae)) (q (w 0x1a411d84a10142 0x9b404b804100ce 0x418782e705fa 0xdc433482590dae) (w 0xd2400082fd06ae 0x1dc0018029004e 0x19402b807c8083 0x16241df81dd03ee))))) (q (q (q (q (w 0x135c242823b096a 0x1dc18780410a46 0x417e825904da 0xe00180290016) (w 0x12cc00583570a59 0xbf4136804b0476 0xe00180290002 0x88c16a82b70899)) (q (w 0xa600180010606 0x73406e82a70021 0xdc433486d70052 0xd2400182750446) (w 0x412c800b004e 0xdcc14283828007 0x24c03a80a08017 0x9143614011812a))) (q (q (w 0xebc05086b0804f 0x460088043007e 0x5da014c15d06a9 0x8bc30040418466) (w 0x29c22b404b8462 0x1a60f98278809f 0x11c22b80a70b61 0x1f6001852a80ef)) (q (w 0x134404a81ff09cd 0xa4c02940978002 0x14d416b8033045a 0x147c138867705b2) (w 0x1f4289825909a6 0x7ec139405380ca 0x1afc0f580930b86 0x852049c00104b2)))) (q (q (q (w 0xac4049845b0cd6 0x19402b8053056a 0x964269851f012e 0x144c2dc807d0a26) (w 0x97404e405380fa 0x15e135826704b6 0x32406883a70a31 0x24e05785a080fb)) (q (w 0x25e19a80cd05d9 0x109410a83290b5d 0x286201843c813b 0x2ce13e82f3072d) (w 0x28624780a10939 0x67a063c0e505b5 0x92c14f820505c2 0x6541d140cd88be))) (q (q (w 0x38e021820681bb 0x91c19281f50701 0x3a60e2826881cb 0x35a07bc2250b19) (w 0x14c27c40d780e2 0x22407740ff8a0e 0x1c403a82090a9a 0x3442af86990336)) (q (w 0x44e20984688113 0x1872096c179099d 0x99411e8385044e 0x1b342ed836500da) (w 0x1a7209ec13f0536 0x96c00f821f00ea 0x23c16d809504ba 0x1842db85ad0762)))))) (q (q (q (q (q (w 0x114c030c0a9053a 0x149c2ac84528153 0x52e16381a2828f 0x13ea0aec18b0d55) (w 0xadc22441778d2e 0x142400184fa8337 0x11240018446833f 0x13fc00184ee8347)) (q (w 0x1aac0878154834b 0xa6c2bc41c18312 0x13f400084ec8387 0x72e03186b28393) (w 0x820eec1730a71 0x16a2010c15100aa 0xadc22541e384c6 0x7be15980f883d7))) (q (q (w 0x176a040c2cd0101 0x78e14d817f03c6 0x55c25081890435 0x7d6352848283e7) (w 0x5820c2c1850891 0x18ac22541f786ee 0x7fe15b844483f7 0xd6206ec19101b9)) (q (w 0xb3406f420989aa 0x82e0bf85da81bf 0x82104c3390411 0xdc42f181790282) (w 0x85608781a88043 0x86e053805f04c1 0x81a10ec25504a1 0x16aa07bc0f7048e)))) (q (q (q (w 0x55200fc01f003a 0x68a092c06d024a 0x8b607f821f856e 0xaf2118c0bf02a9) (w 0x105c320423b80c6 0x68c22a4245888e 0x18841148328849f 0x172a128c17f0706)) (q (w 0x47c2af42538536 0x25c216411d823a 0x54405f80c106d6 0xd406c409782aa) (w 0x10ec0fa841081b3 0x186208fc48308fa 0x9da0fac3bb030e 0x9560bf80670542))) (q (q (w 0x95e355832703e9 0xdfa04ec22f0139 0x90c1aa42598496 0x82433886c884c7) (w 0xcf430342098662 0xb4c09786d484cb 0xeac21282410652 0x30c1e083c90746)) (q (w 0x17cc20285cb05fa 0xd941b9837503c6 0x82c036817f0d9a 0x9041b3823c8483) (w 0x7b211ec17f0d9a 0x2dc2af41ed8496 0xd417540b7833a 0xf641b186c90886))))) (q (q (q (q (w 0x5fc2ba83830bb6 0x7a4107814e8483 0xf1403684430186 0x25c233867a829f) (w 0xdac0a081430182 0x25e183815102aa 0x50603880750741 0x15fc34b802d00d5)) (q (w 0x141e083cb0282 0xb62e384a6800b 0x1ae17b816505f1 0x12ac25380030951) (w 0x1609f80048283 0x20b2c30b0001 0xbfc00041e9860a 0x9c60b68612841f))) (q (q (w 0x6e410d81170859 0x25404781bd0056 0x17ba10dc05f02fa 0x164c16d4273815e) (w 0x4bc01442758496 0xb0c0b986d5046e 0xb64130840f03de 0x19c000824b015e)) (q (w 0xb413a40298612 0x52e1cc814a846f 0x14a0d0c3190341 0xc642c741cd839a) (w 0x4361b8810c84eb 0x7a0ecc32503b1 0xc5c08f401f80ca 0x9de189811e80cb)))) (q (q (q (w 0x47a13cc315023d 0x3d408f40e181c2 0x39e07580e681eb 0x39a075c0eb02d5) (w 0x2c06340e78246 0x74a005c2db045e 0x31e1e183470286 0x17c0be81670435)) (q (w 0x147c091c0a7023f 0x6ac059416789a6 0x11741a040b38c96 0xb24275416b8132) (w 0x8be19982628437 0xff41f982430401 0x10c01f82e1075e 0x98e0bd86c08403))) (q (q (w 0xce01780330121 0x3c207ac12701e9 0x8c2a6412785a2 0x5e40c04023804a) (w 0x6061d3850a82f3 0x4c430d81e70d69 0x324068818084fb 0x9960cc82648303)) (q (w 0x1822144c0d10b49 0x244133805706d2 0x19ba133c303008e 0xbbc0af81db00de) (w 0x12c20edc2c701a2 0x8de25584a5046e 0xa4e16681ab0145 0xa213fc34104fd))))))) (q (q (q (q (q (q (w 0xb3413d40298516 0x92403380288517 0x12fc26e84eb0ab6 0x8f2014c0af0a0a) (w 0x7c2016c4b3005a 0xf64311814f078a 0x13720a7c28f0776 0x7c6000829b047a)) (q (w 0x8f625380010951 0xb34124c1ab0725 0xa8611b839d052b 0x7c625f81f109d5) (w 0x78404586150199 0x426d84bb09de 0x36c0a380ff03e2 0xbec15081c905f6))) (q (q (w 0x7b4103408b8142 0x9ac134801d04b6 0x128403680230a9a 0x122c13f402382ae) (w 0x111a036c1570942 0x8ac03440cd8c56 0xa0425083870586 0xabc013800101b6)) (q (w 0x92c16d855b050a 0x3fc17d808b02ae 0x36c25080a904e6 0x1a617d808b02ae) (w 0xb6a054c18f0725 0x51e14d824b04e6 0x24c01381090139 0x51c05780110b7e)))) (q (q (q (w 0x36c25080690536 0x4617d808b02ae 0x128400880610889 0xbec045815701b6) (w 0xdf41f883b48023 0x1b54119822f03b2 0xa7c1ce83bd0586 0x2bc2ad828509f2)) (q (w 0x136c27784f508be 0xbec1c380db0022 0x4604581570942 0x112c2b381750cc1) (w 0x14428681570942 0x9cc26f85110432 0x46045801109da 0xa6c005c00b05ad))) (q (q (w 0xb4252402782fe 0x30c1e28420805b 0x22e042828a80d3 0x354049c26101ad) (w 0xde40ee85310826 0x4fc31480270a32 0x7c407f4027815e 0x1ec013802d0116)) (q (w 0x28400082810c52 0xbf40f18222804f 0x5ba013c0270142 0x105c005402d850e) (w 0x2e2aa84bb0386 0x682013c02709f2 0x19412a408b839e 0x9c27680a10a26))))) (q (q (q (q (w 0x59c22b40118022 0xdac365814e804f 0x5e40908151064e 0xd62032c17f0dbe) (w 0xe8c121812f0676 0x43c06183c10756 0x19c0ee812102aa 0x1b7c31485170036)) (q (w 0x4bc24c40d782fe 0x6c0878065029e 0x114c0bc812102aa 0x1b7c15b862900ce) (w 0x35c0bf812502fe 0x9c377817f024a 0xc94147406585f6 0x7fc27340d78482))) (q (q (w 0x28a032c0a100ca 0x26423b40a3858e 0x86423681e707b2 0x12840ca81b1035e) (w 0x214051410982ae 0x10d40c780b1025f 0x4ba058c4f5034e 0x2c40dc80a50356)) (q (w 0x33606684a68163 0x19405085d30162 0xf5422340b18022 0x19405880a109d6) (w 0xfc304869680cb 0x50c06183c10742 0x19c0a8815506d6 0x52c0818629024a)))) (q (q (q (w 0x12ca058c5190176 0x4403280b10a76 0x10a407f822309ce 0x942067c0cf0163) (w 0x15cc0aa837b00d2 0x40c0bf812500ce 0x2ec03283490296 0x33a034c0110162)) (q (w 0x87c05880690b0e 0x124a034c0110162 0x282058c43f0b7a 0xe642fd406980d2) (w 0x1a403284a70177 0x11409d40cf8022 0x37410c83e100ba 0x29c2f8819503ce))) (q (q (w 0x37c0818447048a 0xe641a480cf09f2 0x13c4232801100ca 0x11603484db0976) (w 0x7841ca85fb094d 0x13bc181804509d6 0x1941cc806909b6 0x4e412640118022)) (q (w 0xe7414a86c6808b 0x19608f844a80bb 0x55c2508113011d 0x7541f780c280d3) (w 0x55423182a3021e 0x5fc2b98121024a 0x47c22340cf80ce 0x64409a86ae81bf)))))) (q (q (q (q (q (w 0x4fc1ae85d90b36 0x44e057841300a2 0x4be0bc81a10241 0x5e40a883ed01f9) (w 0x4e61538384826b 0x2c625985910161 0x4e612781850271 0x13f209dc4030345)) (q (w 0x144a0a3c50b041e 0x114a0a5c44b056e 0x64040414f8b8a 0x241408237000a) (w 0x66250801105ce 0x13f2040c2e90479 0x161c05a85010052 0xb9c00c808100ce))) (q (q (w 0x2f407a40198022 0x1fc02481530d02 0x7c015803b008a 0x31c1d983b708a6) (w 0xac1cf8629003e 0x9b40ab8095011e 0x9dc17b832f00ce 0x54057801101c2)) (q (w 0x95428940158b3e 0x640088277002a 0x14142e4845e802b 0x662cf805309ce) (w 0x137c27e847f0a21 0x12ca00ac0150032 0x8c222401984aa 0x171420981b508da)))) (q (q (q (w 0x6400285870a76 0x33c27340058942 0x9dc17380050612 0x140a784b0800b) (w 0x21405940058022 0xb1c00280110033 0x1c00b4015802a 0x9dc17c806b001a)) (q (w 0x1400a801101c2 0x1e03483d8800b 0x5a415b81e30895 0x141d380e104f2) (w 0xb1c1c8400d8022 0x38417b40158732 0x106a00bc2790686 0x12a409f80150006))) (q (q (w 0x3400a8003002e 0x160508011000a 0x44070839f088d 0x28400280cd000a) (w 0x13e400584ec800b 0x3636784528017 0x85c27f86cb01f9 0x1412008c30b02ca)) (q (w 0xdd4008851703d2 0xe0c05f831f06c6 0x3fc14d817f0be6 0x46002838700ba) (w 0x12ac2888295028d 0xf62008c39d0022 0x182c234829100a2 0x19c0ee80af0a62))))) (q (q (q (q (w 0x1a4a00bc1570942 0x2a410b401f8152 0x44166801f0a32 0x35a011c005073a) (w 0x1b7c12980d50aea 0x13fc14d817f052e 0xc2c0b2802301fe 0x9bc0ab84a1027e)) (q (w 0x4f2011c0050022 0x94c0c885a90116 0x1a4c14d817f052e 0x8c28b852701aa) (w 0x26c0028011027e 0x21414940118022 0x85c03381348047 0x9c1c3817f066e))) (q (q (w 0xa62048005060a 0x1bc13d82dd0145 0x1a4c34c801f031e 0x1400882c70052) (w 0x4bc19f82ec803f 0xa8c13a836b09e6 0x48409286df02a2 0xa44293817f0ae6)) (q (w 0x15b428e8629060a 0x8a00fc005003e 0x14640bf8571014a 0x8e00f80050a2e) (w 0x7c01181ad0959 0x7c1168010803f 0x7e02e814a8023 0x7c002826f002d)))) (q (q (q (w 0x8e403880ca802f 0x1c40f940238bd6 0x26a014c239061a 0x144200bc01f002e) (w 0x12ca006c017001a 0x3416380110032 0x14e411f85ea801b 0x14942048387094a)) (q (w 0x5fc0758337042e 0x34002830b026e 0x77401184e6801b 0x165411d80bf026e) (w 0x55c250813f0a3e 0x46002830b001a 0x32c1a0850f0afd 0x49402d819103ce))) (q (q (w 0x5fc2ce821704de 0xa5c0ab84a1026e 0xc2c006813f0022 0x11a4099400d800a) (w 0x55c25082390052 0x5e07585248023 0x149c00b85870961 0x66a006c005001a)) (q (w 0x3407f800502ca 0x418784e4802f 0x1400680170a0a 0x100c222400d8142) (w 0x184404c860e802f 0x21c0c382668033 0x5640af8235028a 0x640d982890a7a)))))))) (q (q (q (q (q (q (q (w 0x17ac094813104fa 0x192200cc30501a2 0x11c1218205046a 0x1420c84f4803f) (w 0xc3c273400d801a 0x2ac2894023800a 0x632014c45702fa 0xf140b583e5053a)) (q (w 0xf408580c5078e 0x125406480f101da 0x5b407f84d30966 0x1405785d90c16) (w 0xa601485130046 0x7ac014402b8b3e 0x1a014c0a10056 0x1403380af0522))) (q (q (w 0xa428f81950322 0x1f420a83e6800f 0x8c00385d900c2 0x55c250800d0a3e) (w 0xa40ca8191000a 0x8e11381a0800f 0xe12015c0dd0cd9 0xee14d8655081a)) (q (w 0xfec16b809d05b5 0xf7c20f803b0362 0x6440ab84a101ba 0xee14d8451032a) (w 0x1c01d81830bb1 0x1e014800d0692 0x15bc197846b0a15 0xaa01dc363072e)))) (q (q (q (w 0x60409380ed003a 0x14006834904a2 0xec28680dd083e 0xb340c78513000a) (w 0xb44003802909fa 0x16201ec007000a 0xc3c328858b039a 0x79c200803d0002)) (q (w 0x140068349070e 0xf601480070a1a 0xe04087818101d9 0x427e82cd0076) (w 0x144c0c18005001a 0x11616880048077 0x1c022803b0079 0xe4a003c18f0052))) (q (q (w 0x34014c399058e 0x1c01ec18f0077 0x1c05d800c808b 0xc02284a90093) (w 0x167407f4045800e 0xdac00e85630056 0xbbc17680ed005e 0xd0c0d282a501a2)) (q (w 0x14041658637065e 0x341cc818f0076 0x11400281570942 0x180a00ec0070006) (w 0x13740068005002a 0x3fa015c005061e 0x344076810f0272 0x5041658433034a))))) (q (q (q (q (w 0x7408180290092 0xb3c00183990056 0x14004818f000e 0xd7c0db4003801a) (w 0xe9c01c80e6800f 0x1c01380a08013 0x1b3c22b40038006 0x15d401140078a26)) (q (w 0x5fc14d82530caa 0x4a41a482b70896 0xc00680070262 0x139a001c0a1000a) (w 0x922003c00500ee 0x341cc80b1058e 0x5c003401d8006 0x34418d8018802f))) (q (q (w 0x100c22681570942 0x5c002801d000e 0x56001800d002a 0xc00a813b000d) (w 0x2ec003c00b0007 0x2e00184a7001a 0x1c1cc803d03b5 0x56002800b001a)) (q (w 0x1e434183d702bd 0xc068801509d6 0x1400680070732 0x2431b40158016) (w 0x55c00a84ef0686 0xe6400280030016 0x136a003c00d000e 0xc0028007061e)))) (q (q (q (w 0x354049862c8007 0x114a002c0af027e 0x262668007823e 0x104c2cd81730009) (w 0x11a42bf4005815e 0x562e6860e8017 0x5e02380f30c1d 0x74a00cc1fd01d1)) (q (w 0xe3a00ec3a5009a 0xe3a011c19d023a 0xaaa014c3890582 0xa9c27b402b805a) (w 0x8c2016c4550a56 0x7940e5402f8312 0x940a4403983be 0xee0e880e2804b))) (q (q (w 0x1b201ec1df057d 0x1160cb864500ea 0x17c01685db0a55 0xbc2016c45502fa) (w 0x108c1c0404981a6 0x80a026c3710aa2 0x5c40054035806a 0x2e0ab84a107b2)) (q (w 0x65c0c885230432 0x155c0dc8105022e 0x5c2029c413037a 0x10242a984d90026) (w 0x16605781970ad6 0x148c10c80510015 0x5ec0b980590a52 0x146057841300a6)))))) (q (q (q (q (q (w 0x56a02cc11902a1 0x13640118671051a 0x1640b9817106b6 0x191c2b5801304c6) (w 0x143418481970b02 0x4fc02885110a2a 0x4e01681570942 0x17f4089840b0a51)) (q (w 0x18c02a82190682 0x36c00280d5015e 0xc0c0ab84a1027e 0x41c0884005805a) (w 0x4c00281fa8047 0xfc0198204800b 0xfd411281d68027 0x156c07c81ef0572))) (q (q (w 0x168c125845f03f2 0x36c00480af005a 0x14740034009815e 0x2bc0048309099a) (w 0xe7c22c4007805a 0x1c28d84b501c2 0x8a40f74005800a 0xcc422f855b04b2)) (q (w 0x47c22980af005a 0xc0c06d83f7015e 0x47c22c4007805a 0x1c26b80af0013) (w 0xb4002830301b6 0x14342618064800b 0x52002c00504e6 0xc3c0578017026e)))) (q (q (q (w 0x183a003c02d000a 0x1c00282730bda 0x1e0c58320800b 0x562f58031085d) (w 0xfc41a0803501dd 0x4b41c183dd029a 0xce0168635061e 0xd609586bd01f5)) (q (w 0x5e400f817f04ad 0xd407b863500ce 0xb4187804706e2 0xb40068004803f) (w 0x90c1238018800b 0x5ec08484fa8033 0x14c022806d02e6 0xb418482190826))) (q (q (w 0x71c1ff802a808b 0x89406183c1078e 0x54c12e846104d2 0xec00983b90286) (w 0x4e033802d0612 0x4c01f80430031 0x19c047809504c2 0x47c0228447023e)) (q (w 0x4e0278005059e 0x131c070839f0881 0x5a009c0130942 0x10240098137009e) (w 0x103a009c02d0612 0x2a00bc05f0316 0x86420980b70042 0x1802005c3710bc6))))) (q (q (q (q (w 0xd341ef804105c6 0x4342a883f103b2 0x404310857d0c1a 0x661b885e302fe) (w 0x974061816306dd 0x10c1dc814302a6 0x19c0478095007e 0x2c00c83710bc6)) (q (w 0x952005c0130c72 0x8628d84fb04ee 0x20a005c0130016 0x86c21a8283043a) (w 0x64c0dd81f5009a 0x3941cd810d0366 0x5fc05380ad006e 0xc2416783710bc6))) (q (q (w 0xb400280130c72 0x4c010800b014a 0x7c00384468017 0xcac008853a800f) (w 0x85a008c06702f2 0x50c05c402181fa 0xee418881c506f6 0x19c4018824300ae)) (q (w 0x4ac12f830d0182 0x6c31a83090042 0xb40338179005e 0x1c27d81770022) (w 0x1e00580470026 0x24409b817f0029 0x11c01686350612 0x1e03d80068017)))) (q (q (q (w 0xf1417081430039 0xfc021827107b2 0xcc404a808f081e 0x91c0fb86248023) (w 0x8240cc835b0486 0x8c00840138612 0x4c06f8067081e 0xcc40168309059e)) (q (w 0xf8c10a81548023 0x440024015805a 0x1c016830907ee 0x17fc1bb803c8023) (w 0x6e19881970db2 0x7617580d905d9 0xd8c0a881b10a7d 0x100400d801d06d6))) (q (q (w 0xc2435d802907ba 0xb3c00983310037 0x19c27c401d805a 0x5200ec01d0043) (w 0xc2400e80230d0a 0xb200ec331005a 0x80a00dc3310036 0x154046834103ca)) (q (w 0xfc400d806700c6 0xb435d830907ba 0x74002401b8662 0x1c016830907ee) (w 0x8c00a40118022 0x179c26b8008802b 0x5fc20740098022 0x12c10082048023))))))) (q (q (q (q (q (w 0x88430281610072 0xb4184833106e2 0x6200ec05500ce 0x6a008c01100ce) (w 0x441b885e304ca 0x46016830907ee 0x4426b801708b1 0x2400885e7059e)) (q (w 0x260038005059e 0x52008c1e50091 0x91c21840158662 0x54c09b86490352) (w 0xf7c1d6842500fe 0x54217827107ba 0x4404480470122 0x18d400983090662))) (q (q (w 0x97a00ac02d059e 0xd0409b86bb0532 0x4c00a806300aa 0xcc40088635059e) (w 0x14296802d0612 0xca008c009000e 0x18c02a801d050a 0x178c01a801f0016)) (q (w 0x18d4184860506e2 0x25a005c02d008e 0xb431a802f037e 0x24008800b0b06) (w 0x10240038005059e 0x1c006802c800f 0xf3c08a83a4800f 0xb841a582068013)))) (q (q (q (w 0x9415482110cea 0x4341f883ff07b2 0x5fc18480010202 0xc94193802d0dde) (w 0x5540a183d5033e 0x5fc090820b02a2 0xb40bc826d059e 0x132c0ae82a88017)) (q (w 0xc6410682130a46 0xc3408d84988023 0x101c00883d90266 0x1b4c04880730012) (w 0x18d4023802f0972 0xc2400082cf0016 0x14ba004c02d02f2 0xdb4311809f0cca))) (q (q (w 0x54419282e506d6 0x7840bf81210416 0x1416780270012 0x2e0108009800e) (w 0x1542008c3a90c85 0x40400c80e5001e 0xc24008800102fe 0x17c2278371005a)) (q (w 0x17c00282cf08b2 0x3400380090016 0x48c2294001805a 0x600084cd0a3a) (w 0x8a408681c1025d 0xdc4310817f0aa2 0x41a480270d0a 0x1600184588003))))) (q (w 0x12003c0030a45 0xb400080070246 0x1400184d6800b 0x1112000c02d0002) (w 0x427180010246 0x508001096e 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2545636 : (runProg 5 (evenMask 217) (s2545636,get4 s2545636 0) p2545636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h32 h44 h58 h59 h64 h76 h78 h79 h96 h100 h114 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2545636 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1839 u44 44) u164 164),Z3668,(R u1 Z3 1)⟩,⟨(R u79 Z551 79),(R (R (R (R Z2275 u76 76) u100 100) u106 106) u124 124),Z4028,(R u79 Z551 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2653,Z4127,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u32 Z1514 32),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩,⟨⟨(R u1 Z43 1),(R u37 Z1907 37),Z3813,(R u1 Z43 1)⟩,⟨(R Z692 u142 142),Z2345,Z4051,(R Z692 u142 142)⟩,⟨(R Z1154 u151 151),(R u101 (R u85 Z2742 85) 101),(R Z4159 u126 126),(R Z1154 u151 151)⟩,⟨(R u79 Z1591 79),Z3318,(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩,⟨⟨(R u12 Z155 12),Z2016,(R Z3947 u78 78),(R u12 Z155 12)⟩,⟨Z897,(R Z2406 u15 15),Z4084,Z897⟩,⟨(R u57 Z1242 57),Z2829,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3488,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u12 Z472 12),(R u57 Z2080 57),Z3991,(R u12 Z472 12)⟩,⟨Z971,Z2485,(R Z4107 u100 100),Z971⟩,⟨Z1372,Z2911,Z1372,Z1372⟩,⟨Z1773,Z3545,Z1773,Z1773⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u37 Z1873 37),Z3746,(R u65 Z22 65)⟩,⟨(R u12 Z567 12),(R u37 Z2284 37),(R Z4036 u90 90),(R u12 Z567 12)⟩,⟨(R u21 Z1080 21),Z2664,Z4132,(R u21 Z1080 21)⟩,⟨Z1518,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1518,Z1518⟩⟩,⟨⟨Z88,(R u37 Z1913 37),Z3823,Z88⟩,⟨(R u12 Z790 12),Z2351,Z4055,(R u12 Z790 12)⟩,⟨(R u32 Z1187 32),(R Z2776 u50 50),Z4164,(R u32 Z1187 32)⟩,⟨Z1597,Z3323,Z1597,Z1597⟩⟩,⟨⟨Z164,Z2025,(R Z3951 u78 78),Z164⟩,⟨Z936,(R u79 Z2415 79),Z4091,Z936⟩,⟨Z1256,Z2859,Z1256,Z1256⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3496,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z477,(R (R (R Z2141 u44 44) u58 58) u170 170),Z4000,Z477⟩,⟨Z988,Z2613,(R Z4113 u100 100),Z988⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R u57 Z2926 57),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨Z1784,Z3610,Z1784,Z1784⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u37 Z1882 37),Z3755,(R u65 Z27 65)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2329,(R Z4040 u90 90),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1085 21),(R u114 Z2674 114),Z4137,(R u21 Z1085 21)⟩,⟨(R u32 Z1554 32),(R (R Z3258 u123 123) u125 125),(R u32 Z1554 32),(R u32 Z1554 32)⟩⟩,⟨⟨(R u1 Z102 1),(R u37 Z1961 37),Z3868,(R u1 Z102 1)⟩,⟨(R u79 Z812 79),Z2383,Z4061,(R u79 Z812 79)⟩,⟨(R u32 Z1193 32),Z2811,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u32 Z1609 32),Z3328,(R u32 Z1609 32),(R u32 Z1609 32)⟩⟩,⟨⟨(R Z429 u137 137),Z2046,(R Z3956 u78 78),(R Z429 u137 137)⟩,⟨Z945,Z2439,(R Z4098 u124 124),Z945⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2872,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨Z1727,Z3505,Z1727,Z1727⟩⟩,⟨⟨(R u12 Z515 12),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z4014 u126 126),(R u12 Z515 12)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z2619 u59 59) u179 179),(R Z4118 u106 106),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u21 Z1461 21),(R u57 Z3106 57),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z1813 u100 100),Z3639,(R Z1813 u100 100),(R Z1813 u100 100)⟩⟩⟩,⟨⟨⟨Z35,(R u101 Z1894 101),Z3769,Z35⟩,⟨(R (R Z642 u5 5) u15 15),Z2340,(R Z4045 u90 90),(R (R Z642 u5 5) u15 15)⟩,⟨(R u21 Z1133 21),(R u37 (R u21 Z2710 21) 37),(R Z4152 u126 126),(R u21 Z1133 21)⟩,⟨(R u32 Z1562 32),Z3298,(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1973 37),(R Z3942 u78 78),(R u65 Z130 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2390,(R Z4080 u100 100),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u32 Z1202 32),Z2815,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z3427,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨Z466,(R u57 Z2067 57),(R Z3960 u78 78),Z466⟩,⟨Z957,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4102,Z957⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2884 u64 64) u184 184),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R (R Z1760 u100 100) u106 106),Z3521,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z2217 u105 105) u123 123),Z4020,(R u12 Z522 12)⟩,⟨(R u21 Z1044 21),(R (R Z2644 u113 113) u123 123),(R (R Z4122 u106 106) u126 126),(R u21 Z1044 21)⟩,⟨Z1507,(R u57 Z3118 57),Z1507,Z1507⟩,⟨Z1822,Z3661,Z1822,Z1822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1842 u44 44) u164 164),Z3670,(R u1 Z9 1)⟩,⟨(R u79 Z556 79),Z2276,(R Z4032 u126 126),(R u79 Z556 79)⟩,⟨Z1076,Z2655,Z4128,Z1076⟩,⟨(R u32 Z1515 32),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨(R u1 Z44 1),(R u37 Z1908 37),Z3816,(R u1 Z44 1)⟩,⟨(R u79 Z775 79),Z2346,Z4052,(R u79 Z775 79)⟩,⟨(R u85 Z1166 85),Z2753,Z4160,(R u85 Z1166 85)⟩,⟨Z1592,Z3319,Z1592,Z1592⟩⟩,⟨⟨(R u12 Z156 12),Z2017,(R Z3948 u78 78),(R u12 Z156 12)⟩,⟨(R Z906 u50 50),(R Z2408 u15 15),Z4085,(R Z906 u50 50)⟩,⟨(R u57 Z1245 57),Z2837,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3489,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u12 Z473 12),Z2135,(R Z3994 u100 100),(R u12 Z473 12)⟩,⟨Z972,(R Z2511 u50 50),(R Z4108 u100 100),Z972⟩,⟨(R (R Z1390 u89 89) u123 123),(R u57 Z2923 57),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z1774,Z3559,Z1774,Z1774⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u37 Z1875 37),Z3747,(R u65 Z23 65)⟩,⟨(R u12 Z570 12),(R u37 Z2287 37),(R Z4037 u90 90),(R u12 Z570 12)⟩,⟨(R u21 Z1081 21),Z2665,Z4134,(R u21 Z1081 21)⟩,⟨Z1519,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1519,Z1519⟩⟩,⟨⟨(R u1 Z90 1),Z1958,Z3825,(R u1 Z90 1)⟩,⟨(R u32 Z793 32),Z2353,Z4056,(R u32 Z793 32)⟩,⟨Z1189,(R Z2778 u50 50),(R (R Z4165 u124 124) u126 126),Z1189⟩,⟨(R u79 Z1598 79),Z3325,(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩,⟨⟨(R Z270 u5 5),Z2028,(R Z3952 u78 78),(R Z270 u5 5)⟩,⟨Z941,(R u79 Z2418 79),Z4093,Z941⟩,⟨Z1294,Z2862,Z1294,Z1294⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3498,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z478,(R (R (R Z2143 u44 44) u58 58) u170 170),Z4007,Z478⟩,⟨Z989,(R (R Z2615 u59 59) u179 179),(R Z4114 u106 106),Z989⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R u57 Z2927 57),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨Z1785,Z3613,Z1785,Z1785⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 Z1885 37),Z3756,(R u65 Z31 65)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2330,(R Z4041 u90 90),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1106 85),(R u114 Z2677 114),(R Z4139 u126 126),(R u85 Z1106 85)⟩,⟨(R u32 Z1557 32),(R (R Z3260 u123 123) u125 125),(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩,⟨⟨(R u1 Z103 1),(R u37 Z1969 37),(R Z3901 u90 90),(R u1 Z103 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2385,(R Z4063 u126 126),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1195,Z2812,Z1195,Z1195⟩,⟨(R u32 Z1614 32),Z3352,(R u32 Z1614 32),(R u32 Z1614 32)⟩⟩,⟨⟨(R u12 Z460 12),Z2051,(R Z3957 u78 78),(R u12 Z460 12)⟩,⟨Z946,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4099 u126 126),Z946⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2875,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1730,Z3506,Z1730,Z1730⟩⟩,⟨⟨(R u12 Z516 12),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4016,(R u12 Z516 12)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2639,(R Z4119 u106 106),(R (R Z1015 u28 28) u148 148)⟩,⟨(R u32 Z1501 32),(R u57 Z3111 57),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z1814 u100 100),Z3641,(R Z1814 u100 100),(R Z1814 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 Z1898 101),Z3773,(R u1 Z37 1)⟩,⟨(R (R Z644 u5 5) u15 15),Z2341,(R Z4046 u90 90),(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 Z1140 21),(R u37 (R u21 Z2716 21) 37),Z4153,(R u21 Z1140 21)⟩,⟨Z1566,(R (R (R Z3312 u96 96) u124 124) u126 126),Z1566,Z1566⟩⟩,⟨⟨Z141,(R u101 Z1996 101),(R Z3943 u78 78),Z141⟩,⟨(R u85 (R u65 Z868 65) 85),Z2394,(R Z4081 u106 106),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1205,Z2816,Z1205,Z1205⟩,⟨(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z3428,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨Z469,(R u57 Z2070 57),(R Z3983 u90 90),Z469⟩,⟨Z959,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4103 u100 100) u106 106),Z959⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2885 u64 64) u184 184),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨Z1765,Z3522,Z1765,Z1765⟩⟩,⟨⟨Z528,(R (R Z2219 u105 105) u123 123),(R Z4022 u100 100),Z528⟩,⟨(R u21 Z1057 21),(R Z2645 u123 123),(R Z4123 u106 106),(R u21 Z1057 21)⟩,⟨(R u32 Z1511 32),Z3168,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z1828,Z3663,Z1828,Z1828⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1843 u44 44) u164 164),Z3742,(R (R u1 Z18 1) u5 5)⟩,⟨(R u79 Z557 79),(R u37 Z2278 37),Z4033,(R u79 Z557 79)⟩,⟨(R u21 Z1077 21),Z2656,Z4129,(R u21 Z1077 21)⟩,⟨(R u32 Z1516 32),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨(R u1 Z45 1),(R u37 Z1910 37),Z3817,(R u1 Z45 1)⟩,⟨Z777,Z2347,(R Z4053 u100 100),Z777⟩,⟨(R u85 Z1171 85),Z2767,Z4161,(R u85 Z1171 85)⟩,⟨(R u79 Z1595 79),Z3321,(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩,⟨⟨(R u12 Z159 12),Z2022,(R (R Z3949 u78 78) u100 100),(R u12 Z159 12)⟩,⟨(R Z908 u50 50),Z2411,Z4086,(R Z908 u50 50)⟩,⟨(R u57 Z1248 57),Z2849,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3491,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u12 Z474 12),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3996 u106 106),(R u12 Z474 12)⟩,⟨Z982,(R u114 (R Z2590 u113 113) 114),(R Z4110 u100 100),Z982⟩,⟨(R Z1392 u123 123),(R u57 Z2924 57),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z1775,Z3601,Z1775,Z1775⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u37 Z1876 37),Z3749,(R u65 Z25 65)⟩,⟨(R u12 Z576 12),(R u37 Z2290 37),(R (R Z4038 u90 90) u100 100),(R u12 Z576 12)⟩,⟨(R u21 Z1082 21),Z2666,Z4135,(R u21 Z1082 21)⟩,⟨Z1525,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1525,Z1525⟩⟩,⟨⟨(R u1 Z91 1),(R u37 Z1959 37),Z3854,(R u1 Z91 1)⟩,⟨(R u32 (R u12 Z794 12) 32),Z2354,Z4058,(R u32 (R u12 Z794 12) 32)⟩,⟨(R u32 Z1190 32),(R u114 Z2792 114),(R Z4167 u126 126),(R u32 Z1190 32)⟩,⟨(R u79 Z1599 79),Z3326,(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩,⟨⟨(R u1 Z408 1),Z2031,(R Z3954 u78 78),(R u1 Z408 1)⟩,⟨Z943,(R u79 Z2427 79),Z4095,Z943⟩,⟨Z1305,Z2863,Z1305,Z1305⟩,⟨Z1712,Z3500,Z1712,Z1712⟩⟩,⟨⟨Z479,Z2170,Z4010,Z479⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z2616 u59 59) u179 179),(R Z4115 u106 106),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u21 Z1449 21),(R u57 Z2928 57),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z1788,Z3632,Z1788,Z1788⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 (R Z1888 u5 5) 37),Z3757,(R u65 Z32 65)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z2335,(R Z4043 u90 90),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1130 21),Z2680,Z4140,(R u21 Z1130 21)⟩,⟨(R u32 Z1558 32),(R Z3262 u123 123),(R u32 Z1558 32),(R u32 Z1558 32)⟩⟩,⟨⟨(R u1 Z104 1),(R u37 Z1970 37),(R Z3907 u106 106),(R u1 Z104 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2387,Z4064,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u32 Z1197 32),Z2813,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u32 Z1620 32),Z3375,(R u32 Z1620 32),(R u32 Z1620 32)⟩⟩,⟨⟨(R u12 Z462 12),Z2052,(R (R Z3958 u78 78) u124 124),(R u12 Z462 12)⟩,⟨Z954,(R (R Z2457 u44 44) u176 176),(R Z4100 u126 126),Z954⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2880 u64 64) u184 184),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R Z1735 u50 50),Z3517,(R Z1735 u50 50),(R Z1735 u50 50)⟩⟩,⟨⟨(R u12 Z520 12),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z4017 u90 90),(R u12 Z520 12)⟩,⟨Z1038,(R (R Z2641 u113 113) u123 123),(R Z4120 u106 106),Z1038⟩,⟨(R u32 Z1503 32),(R u57 Z3112 57),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z1819,Z3649,Z1819,Z1819⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 (R Z1904 u69 69) 101),Z3774,(R u1 Z38 1)⟩,⟨Z681,Z2342,(R (R Z4048 u90 90) u126 126),Z681⟩,⟨(R u21 Z1142 21),(R u37 (R u21 Z2719 21) 37),Z4154,(R u21 Z1142 21)⟩,⟨Z1571,(R (R (R Z3316 u96 96) u124 124) u126 126),Z1571,Z1571⟩⟩,⟨⟨(R u12 Z149 12),(R u101 Z2000 101),(R (R Z3944 u78 78) u90 90),(R u12 Z149 12)⟩,⟨Z883,Z2399,(R Z4082 u106 106),Z883⟩,⟨Z1221,Z2824,Z1221,Z1221⟩,⟨(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z3445,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u12 Z470 12),(R u57 Z2074 57),(R Z3984 u90 90),(R u12 Z470 12)⟩,⟨Z960,Z2480,(R Z4104 u100 100),Z960⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2906,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨Z1770,Z3524,Z1770,Z1770⟩⟩,⟨⟨Z532,(R (R Z2222 u105 105) u123 123),(R Z4023 u106 106),Z532⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2647,Z4124,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u32 Z1512 32),Z3178,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z1831,Z3665,Z1831,Z1831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1844 u44 44) u164 164),Z3745,(R u65 Z19 65)⟩,⟨(R u12 Z566 12),(R u37 Z2281 37),(R Z4034 u90 90),(R u12 Z566 12)⟩,⟨(R u21 Z1078 21),Z2657,(R Z4131 u126 126),(R u21 Z1078 21)⟩,⟨Z1517,Z3211,Z1517,Z1517⟩⟩,⟨⟨(R u65 Z65 65),(R u37 Z1911 37),Z3820,(R u65 Z65 65)⟩,⟨(R u32 (R u12 Z789 12) 32),Z2348,(R Z4054 u106 106),(R u32 (R u12 Z789 12) 32)⟩,⟨Z1182,Z2768,(R Z4163 u126 126),Z1182⟩,⟨(R u79 Z1596 79),Z3322,(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩,⟨⟨(R u12 Z161 12),Z2023,(R (R Z3950 u78 78) u106 106),(R u12 Z161 12)⟩,⟨(R u114 Z922 114),Z2414,Z4089,(R u114 Z922 114)⟩,⟨(R u57 Z1251 57),Z2855,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3495,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u12 Z475 12),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3998,(R u12 Z475 12)⟩,⟨Z983,Z2594,(R (R Z4112 u100 100) u126 126),Z983⟩,⟨(R (R Z1393 u89 89) u123 123),(R u57 Z2925 57),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z1782,Z3602,Z1782,Z1782⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u37 Z1879 37),Z3752,(R u65 Z26 65)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z2299 u173 173),(R (R Z4039 u90 90) u106 106),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1083 21),Z2667,Z4136,(R u21 Z1083 21)⟩,⟨Z1553,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1553,Z1553⟩⟩,⟨⟨(R u1 Z92 1),(R u37 Z1960 37),Z3866,(R u1 Z92 1)⟩,⟨(R u32 (R u12 Z796 12) 32),Z2382,Z4059,(R u32 (R u12 Z796 12) 32)⟩,⟨(R u32 Z1191 32),Z2806,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u32 Z1608 32),Z3327,(R u32 Z1608 32),(R u32 Z1608 32)⟩⟩,⟨⟨(R u1 Z420 1),Z2045,(R Z3955 u78 78),(R u1 Z420 1)⟩,⟨Z944,Z2435,Z4096,Z944⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2869,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨Z1723,Z3501,Z1723,Z1723⟩⟩,⟨⟨Z512,Z2188,(R Z4012 u124 124),Z512⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z2618 u59 59) u179 179),(R Z4117 u106 106),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u21 Z1458 21),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨Z1791,Z3637,Z1791,Z1791⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 Z1890 101),Z3765,(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z639 u5 5) u15 15),Z2336,(R Z4044 u90 90),(R (R Z639 u5 5) u15 15)⟩,⟨(R u21 Z1131 21),(R u114 Z2686 114),Z4150,(R u21 Z1131 21)⟩,⟨(R u32 Z1560 32),(R (R Z3263 u123 123) u125 125),(R u32 Z1560 32),(R u32 Z1560 32)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 Z1972 37),(R Z3941 u78 78),(R u65 Z129 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2388,(R Z4079 u100 100),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u32 Z1200 32),Z2814,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z3424,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u12 Z463 12),Z2057,(R (R Z3959 u78 78) u126 126),(R u12 Z463 12)⟩,⟨Z956,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4101,Z956⟩,⟨Z1341,(R (R Z2881 u64 64) u184 184),Z1341,Z1341⟩,⟨(R Z1737 u50 50),Z3519,(R Z1737 u50 50),(R Z1737 u50 50)⟩⟩,⟨⟨(R u12 Z521 12),(R (R (R Z2195 u44 44) u59 59) u171 171),Z4018,(R u12 Z521 12)⟩,⟨Z1041,(R (R Z2642 u113 113) u123 123),(R (R Z4121 u106 106) u124 124),Z1041⟩,⟨(R u32 Z1504 32),(R u57 Z3117 57),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z1821,Z3651,Z1821,Z1821⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z1906 37),Z3810,(R u1 Z39 1)⟩,⟨Z687,Z2343,(R Z4049 u90 90),Z687⟩,⟨(R u21 Z1144 21),(R u37 (R u21 Z2720 21) 37),(R Z4158 u126 126),(R u21 Z1144 21)⟩,⟨(R Z1579 u15 15),Z3317,(R Z1579 u15 15),(R Z1579 u15 15)⟩⟩,⟨⟨(R u12 Z150 12),Z2011,(R Z3945 u78 78),(R u12 Z150 12)⟩,⟨Z894,(R Z2404 u15 15),Z4083,Z894⟩,⟨(R u57 Z1239 57),Z2825,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1659,Z3449,Z1659,Z1659⟩⟩,⟨⟨(R u12 Z471 12),(R u57 Z2076 57),Z3986,(R u12 Z471 12)⟩,⟨Z962,Z2483,(R Z4105 u100 100),Z962⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2910,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨Z1771,Z3525,Z1771,Z1771⟩⟩,⟨⟨(R Z538 u15 15),(R (R (R (R Z2273 u76 76) u100 100) u106 106) u124 124),Z4027,(R Z538 u15 15)⟩,⟨(R u85 Z1061 85),Z2652,Z4126,(R u85 Z1061 85)⟩,⟨(R u32 Z1513 32),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z1834,Z3666,Z1834,Z1834⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2545636 ok2545636)
