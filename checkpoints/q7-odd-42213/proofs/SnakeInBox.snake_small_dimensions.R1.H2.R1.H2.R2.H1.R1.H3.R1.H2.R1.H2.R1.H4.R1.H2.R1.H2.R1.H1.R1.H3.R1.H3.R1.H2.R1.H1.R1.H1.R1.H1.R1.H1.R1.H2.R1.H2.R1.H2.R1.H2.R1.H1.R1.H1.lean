import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2598534 : Store4 := (node (node (node (node (node (lf 57349) (lf 12685090977) (lf 8121032807) (lf 57349)) (node (lf 5704425491) (lf 7449731087) (lf 1085497268139327664) (lf 5704425491)) (node (lf 56627600613383) (lf 51682885648454) (lf 139104127525053) (lf 56627600613383)) (node (lf 11879702673) (lf 69825364451415) (lf 3162467) (lf 11879702673))) (node (node (lf 11074183301) (lf 5839118407) (lf 1117024664621465768) (lf 11074183301)) (node (lf 1252047976952643590) (lf 6510223437) (lf 2023603) (lf 1252047976952643590)) (node (lf 8560081976655523119240) (lf 136904298930391) (lf 1148553160883421374) (lf 8560081976655523119240)) (node (lf 1482805) (lf 17114587355) (lf 131951059927056) (lf 1482805))) (node (node (lf 2751537159) (lf 5436383241) (lf 1957999) (lf 2751537159)) (node (lf 6241624097) (lf 1008921229322190992) (lf 17114800375) (lf 6241624097)) (node (lf 15906250925) (lf 53332555817045) (lf 3211559) (lf 15906250925)) (node (lf 136901614280873) (lf 1013430876934635680) (lf 131953475846196) (lf 136901614280873))) (node (node (lf 113811198697607) (lf 14832771277) (lf 140203773452495) (lf 113811198697607)) (node (lf 29140078370853) (lf 51132995510293) (lf 8389615675) (lf 29140078370853)) (node (lf 12819226791) (lf 123709890978005) (lf 3178821) (lf 12819226791)) (node (lf 16980091067) (lf 495453140528414758) (lf 139652204838996) (lf 16980091067)))) (node (node (node (lf 1204359) (lf 104466222547104) (lf 66528037642281) (lf 1204359)) (node (lf 696341) (lf 16040730831) (lf 811091) (lf 696341)) (node (lf 127005338443943) (lf 119311441748167) (lf 1139548160517701820) (lf 127005338443943)) (node (lf 11879686289) (lf 12913288357382577635406) (lf 3309933) (lf 11879686289))) (node (node (lf 4764803079) (lf 6912794631) (lf 1639371844329504812) (lf 4764803079)) (node (lf 1543675913) (lf 6510223377) (lf 1859763) (lf 1543675913)) (node (lf 1433773) (lf 136354476007638) (lf 3195139) (lf 1433773)) (node (lf 32988905898004) (lf 17114587343) (lf 1376296) (lf 32988905898004))) (node (node (lf 73733) (lf 57179973910536) (lf 69826572574799) (lf 73733)) (node (lf 999903581619536014) (lf 1728595) (lf 17114783959) (lf 999903581619536014)) (node (lf 15906349229) (lf 6241869909) (lf 3162411) (lf 15906349229)) (node (lf 12819341499) (lf 15906709701) (lf 1736788) (lf 12819341499))) (node (node (lf 7674638256168252850316) (lf 15906480325) (lf 1144046262788145326) (lf 7674638256168252850316)) (node (lf 1315079681447600132) (lf 50583239688212) (lf 16980599003) (lf 1315079681447600132)) (node (lf 16040452239) (lf 139103322218709) (lf 3162439) (lf 16040452239)) (node (lf 16980091053) (lf 127008828350631) (lf 131956428636256) (lf 16980091053)))) (node (node (node (lf 4630585349) (lf 5704884293) (lf 16712016103) (lf 4630585349)) (node (lf 5704687637) (lf 13893165199) (lf 2023669) (lf 5704687637)) (node (lf 1384489) (lf 9076798002144061571270) (lf 69827176546398) (lf 1384489)) (node (lf 16174686377) (lf 123710025162959) (lf 3285391) (lf 16174686377))) (node (node (lf 11208302727) (lf 127008023109831) (lf 16175177901) (lf 11208302727)) (node (lf 2147663892) (lf 132506252353743) (lf 16712114389) (lf 2147663892)) (node (lf 3288703013) (lf 6241869907) (lf 3293443) (lf 3288703013)) (node (lf 6936804533563976614036) (lf 53332622934096) (lf 131952670539816) (lf 6936804533563976614036))) (node (node (lf 335881) (lf 1794255) (lf 13503521126143398363182) (lf 335881)) (node (lf 794657) (lf 6107619411) (lf 1121531563521933496) (lf 794657)) (node (lf 4228259887) (lf 6510321749) (lf 3326251) (lf 4228259887)) (node (lf 4094124085) (lf 1099008067021586596) (lf 1966192) (lf 4094124085))) (node (node (lf 3422740499) (lf 1695823) (lf 508967238281003056) (lf 3422740499)) (node (lf 12148088997) (lf 9003002018649834406084) (lf 16846119099) (lf 12148088997)) (node (lf 26941055115281) (lf 1135030266232520908) (lf 3260747) (lf 26941055115281)) (node (lf 1564859) (lf 8781695141208057757862) (lf 136355548954736) (lf 1564859)))) (node (node (node (lf 9463472261) (lf 13758931077) (lf 16712081641) (lf 9463472261)) (node (lf 116558232961156) (lf 1712209) (lf 2007219) (lf 116558232961156)) (node (lf 101716168335525) (lf 9076798002144061472918) (lf 1148555360443678942) (lf 101716168335525)) (node (lf 1378133375302656018) (lf 15101321423) (lf 3219847) (lf 1378133375302656018))) (node (node (lf 11208417415) (lf 126457663250566) (lf 16980484301) (lf 11208417415)) (node (lf 12550627475) (lf 123709085556881) (lf 16980549813) (lf 12550627475)) (node (lf 7315234853) (lf 14967087323) (lf 3277079) (lf 7315234853)) (node (lf 9002857884217955877012) (lf 1013431976714764496) (lf 1474612) (lf 9002857884217955877012))) (node (node (lf 112161729912964) (lf 7315529805) (lf 132507192058031) (lf 112161729912964)) (node (lf 15100813457) (lf 14698586323) (lf 1121530463204868280) (lf 15100813457)) (node (lf 7449600047) (lf 68725718556749) (lf 3244351) (lf 7449600047)) (node (lf 68723570810925) (lf 1099008067021340836) (lf 126458065109076) (lf 68723570810925))) (node (node (lf 7748434236364146507923) (lf 6375989319) (lf 1085498367919587536) (lf 7748434236364146507923)) (node (lf 12148056197) (lf 9003002017000365523092) (lf 68727664902236) (lf 12148056197)) (node (lf 11216124826914795126800) (lf 69825498701915) (lf 3162451) (lf 11216124826914795126800)) (node (lf 2089151) (lf 1908841) (lf 139654889193596) (lf 2089151))))) (node (node (node (node (lf 141838207991812) (lf 855787295642878112) (lf 66527500754985) (lf 141838207991812)) (node (lf 46732801122323) (lf 4058707078566841466894) (lf 1007715) (lf 46732801122323)) (node (lf 1324083581899038726) (lf 51682885648406) (lf 1139548161054703836) (lf 1324083581899038726)) (node (lf 16174686383) (lf 69825364418639) (lf 3228003) (lf 16174686383))) (node (node (lf 13221666949) (lf 6912860231) (lf 1941613) (lf 13221666949)) (node (lf 14429642899) (lf 7583965261) (lf 2056419) (lf 14429642899)) (node (lf 8560118009301034107016) (lf 136904298930389) (lf 9408965512754617893054) (lf 8560118009301034107016)) (node (lf 32988906012708) (lf 140202699579599) (lf 138548129792016) (lf 32988906012708))) (node (node (lf 73735) (lf 57179973926980) (lf 69826572574823) (lf 73735)) (node (lf 855771900466610318) (lf 1080978823360118928) (lf 16712130791) (lf 855771900466610318)) (node (lf 12684992677) (lf 68725987057755) (lf 3227943) (lf 12684992677)) (node (lf 16711622825) (lf 1859683) (lf 136351522422836) (lf 16711622825))) (node (node (lf 927837190414786694) (lf 15906513101) (lf 140203773452463) (lf 927837190414786694)) (node (lf 29139809902597) (lf 50583239802948) (lf 8523833435) (lf 29139809902597)) (node (lf 11745419407) (lf 139103322218715) (lf 3227973) (lf 11745419407)) (node (lf 139100906021045) (lf 468430992672604198) (lf 126458199326806) (lf 139100906021045)))) (node (node (node (lf 9798992004) (lf 104465954111648) (lf 7584161833) (lf 9798992004)) (node (lf 3556941829) (lf 14027448463) (lf 811059) (lf 3556941829)) (node (lf 127004935774343) (lf 122610110881991) (lf 9335178535360133824700) (lf 127004935774343)) (node (lf 16174686381) (lf 123710025195735) (lf 3342701) (lf 16174686381))) (node (node (lf 2617434119) (lf 56630687948871) (lf 1639378441399271468) (lf 2617434119)) (node (lf 2214764553) (lf 7583965201) (lf 9224480056518695862450) (lf 2214764553)) (node (lf 1532077) (lf 136354476007636) (lf 3227907) (lf 1532077)) (node (lf 101716973740197) (lf 1843297) (lf 116559507521576) (lf 101716973740197))) (node (node (lf 2751602697) (lf 181425459019852) (lf 69826572574767) (lf 2751602697)) (node (lf 999903581216882830) (lf 5839167571) (lf 16577781975) (lf 999903581216882830)) (node (lf 8707709976289488437388) (lf 8389369947) (lf 3195179) (lf 8707709976289488437388)) (node (lf 16845873339) (lf 15906709669) (lf 1753174) (lf 16845873339))) (node (node (lf 7674638256168252850312) (lf 13758931085) (lf 1974385) (lf 7674638256168252850312)) (node (lf 99517413531813) (lf 121510599237829) (lf 16980598971) (lf 99517413531813)) (node (lf 8781505959783715618958) (lf 139103322218701) (lf 3162443) (lf 8781505959783715618958)) (node (lf 139100905971885) (lf 131407143297191) (lf 138553498501216) (lf 139100905971885)))) (node (node (node (lf 2483200005) (lf 5704818693) (lf 15638257833) (lf 2483200005)) (node (lf 117110136283283) (lf 16040845519) (lf 2056437) (lf 117110136283283)) (node (lf 468396903785332744) (lf 8191327264458147414166) (lf 69827176546366) (lf 468396903785332744)) (node (lf 16174686353) (lf 140202833862871) (lf 3342703) (lf 16174686353))) (node (node (lf 13355786375) (lf 118211393151111) (lf 139104396091597) (lf 13355786375)) (node (lf 1476558856) (lf 123709085573265) (lf 16712114357) (lf 1476558856)) (node (lf 4094042157) (lf 8255152219) (lf 3326211) (lf 4094042157)) (node (lf 9002857885867424759972) (lf 53332622934048) (lf 136350717116456) (lf 9002857885867424759972))) (node (node (lf 92918464454791) (lf 14631420108) (lf 13503584177088541343790) (lf 92918464454791)) (node (lf 6509830161) (lf 5839151123) (lf 1121531563521802424) (lf 6509830161)) (node (lf 7449485359) (lf 68725987057741) (lf 3178801) (lf 7449485359)) (node (lf 68723570860085) (lf 1062977070576468132) (lf 2031736) (lf 68723570860085))) (node (node (lf 10134659219) (lf 5436465223) (lf 508967238012370992) (lf 10134659219)) (node (lf 11342749829) (lf 8117540287063797563540) (lf 1144052860663316666) (lf 11342749829)) (node (lf 62125695672361) (lf 1135028616763703500) (lf 3293515) (lf 62125695672361)) (node (lf 17114325179) (lf 9076843046387410583718) (lf 138554572243056) (lf 17114325179)))) (node (node (node (lf 10000343173) (lf 14295801989) (lf 16175145129) (lf 10000343173)) (node (lf 1237015) (lf 6510223439) (lf 2056439) (lf 1237015)) (node (lf 101716705222823) (lf 9076798001593970114710) (lf 1148555360443678910) (lf 101716705222823)) (node (lf 12550840499) (lf 17114603743) (lf 92368640737296) (lf 12550840499))) (node (node (lf 13355901063) (lf 7047012421) (lf 16980484269) (lf 13355901063)) (node (lf 119859250946194) (lf 132505178579089) (lf 2007253) (lf 119859250946194)) (node (lf 7315365933) (lf 16846119067) (lf 3178789) (lf 7315365933)) (node (lf 9002857885867424645268) (lf 1013431976714764448) (lf 116560312827956) (lf 9002857885867424645268))) (node (node (lf 9731956871) (lf 6241755205) (lf 140203907735759) (lf 9731956871)) (node (lf 1843361) (lf 14698602707) (lf 2056315) (lf 1843361)) (node (lf 11879702695) (lf 6241820749) (lf 3277119) (lf 11879702695)) (node (lf 8389107765) (lf 1892455) (lf 131955623329876) (lf 8389107765))) (node (node (lf 1220629) (lf 7449731143) (lf 1085498367919587504) (lf 1220629)) (node (lf 810742502202318980) (lf 9003002018649834291348) (lf 68727664902204) (lf 810742502202318980)) (node (lf 11879702697) (lf 53332690001999) (lf 3211615) (lf 11879702697)) (node (lf 17114325179) (lf 66528037642343) (lf 17114325179) (lf 17114325179))))) (node (node (node (node (lf 1106053) (lf 104466222612656) (lf 7047274537) (lf 1106053)) (node (lf 172037) (lf 14027448519) (lf 1007699) (lf 172037)) (node (lf 1324114368627269638) (lf 47834259308566) (lf 1139548161054703804) (lf 1324114368627269638)) (node (lf 11879686313) (lf 12913153249393756520526) (lf 3342691) (lf 11879686313))) (node (node (lf 13221798021) (lf 6912925767) (lf 68727060930637) (lf 13221798021)) (node (lf 14429642887) (lf 62128917192781) (lf 2056403) (lf 14429642887)) (node (lf 483373) (lf 123159866687700) (lf 3162371) (lf 483373)) (node (lf 32988906012692) (lf 14967038159) (lf 139647641436176) (lf 32988906012692))) (node (node (lf 2751537159) (lf 57179302821896) (lf 62129856897103) (lf 2751537159)) (node (lf 999903581619568790) (lf 1080987069898670224) (lf 16712130775) (lf 999903581619568790)) (node (lf 15906218149) (lf 6510321755) (lf 3309863) (lf 15906218149)) (node (lf 136351858458792) (lf 23757373539) (lf 138550545711156) (lf 136351858458792))) (node (node (lf 6493974569610265067656) (lf 14027432077) (lf 140203773255855) (lf 6493974569610265067656)) (node (lf 29140078338053) (lf 50583239802900) (lf 8523833403) (lf 29140078338053)) (node (lf 16040452263) (lf 139103053766869) (lf 3293509) (lf 16040452263)) (node (lf 12685058221) (lf 495453140528185382) (lf 131955757547606) (lf 12685058221)))) (node (node (node (lf 1089541) (lf 103366442483872) (lf 8121032745) (lf 1089541)) (node (lf 5704425477) (lf 14966972615) (lf 679987) (lf 5704425477)) (node (lf 95668787273862) (lf 119311441649815) (lf 1139544861982818492) (lf 95668787273862)) (node (lf 132503030833297) (lf 140202833862875) (lf 3211631) (lf 132503030833297))) (node (node (lf 4764917767) (lf 56630687883271) (lf 16980517101) (lf 4764917767)) (node (lf 17593662603272) (lf 62128917192721) (lf 16980582645) (lf 17593662603272)) (node (lf 1532079) (lf 1794139) (lf 3252619) (lf 1532079)) (node (lf 103916265447573) (lf 53332690051105) (lf 123156577386536) (lf 103916265447573))) (node (node (lf 139273) (lf 1695949) (lf 69826438291535) (lf 139273)) (node (lf 1318945) (lf 6107603027) (lf 2039929) (lf 1318945)) (node (lf 1433647) (lf 53332555767885) (lf 3244331) (lf 1433647)) (node (lf 12550824091) (lf 15906414757) (lf 1835104) (lf 12550824091))) (node (node (lf 1204243) (lf 15906611405) (lf 62129722499121) (lf 1204243)) (node (lf 11611218085) (lf 119311307415701) (lf 17114816731) (lf 11611218085)) (node (lf 1450033) (lf 139103053717709) (lf 3195211) (lf 1450033)) (node (lf 1564735) (lf 9076870068535266394310) (lf 131956831289446) (lf 1564735)))) (node (node (node (lf 4630683653) (lf 1459212463857246212) (lf 136905372803303) (lf 4630683653)) (node (lf 117110136283269) (lf 16040714383) (lf 2007267) (lf 117110136283269)) (node (lf 468400752277372936) (lf 9076798002144061571222) (lf 69827176415294) (lf 468400752277372936)) (node (lf 3959857203) (lf 15101321431) (lf 3252619) (lf 3959857203))) (node (node (lf 10134610055) (lf 127008023044231) (lf 139104396091565) (lf 10134610055)) (node (lf 2147663880) (lf 132505178595473) (lf 2072821) (lf 2147663880)) (node (lf 7315267629) (lf 6376087635) (lf 3350935) (lf 7315267629)) (node (lf 9002857885867424759956) (lf 53332622835744) (lf 138549740404776) (lf 9002857885867424759956))) (node (node (lf 92918464454789) (lf 5436448837) (lf 140203907735783) (lf 92918464454789)) (node (lf 6509830161) (lf 12470404365078758055954) (lf 9187586568371679461560) (lf 6509830161)) (node (lf 4228243495) (lf 6510321741) (lf 3309875) (lf 4228243495)) (node (lf 8389107771) (lf 1099005867595432100) (lf 2064508) (lf 8389107771))) (node (node (lf 10403111059) (lf 6376005711) (lf 508966138500743216) (lf 10403111059)) (node (lf 12148121765) (lf 9003002018649834406036) (lf 2072701) (lf 12148121765)) (node (lf 62125695639569) (lf 1826911) (lf 3342667) (lf 62125695639569)) (node (lf 1564847) (lf 9076870068535266164902) (lf 139654083887216) (lf 1564847)))) (node (node (node (lf 13221568645) (lf 116561924366468) (lf 16712016041) (lf 13221568645)) (node (lf 5838659603) (lf 7583965263) (lf 2023651) (lf 5838659603)) (node (lf 6789194545579406164104) (lf 123709622509781) (lf 1148555360443547838) (lf 6789194545579406164104)) (node (lf 12148170899) (lf 140202699612375) (lf 1179664) (lf 12148170899))) (node (node (lf 13356032135) (lf 4765294601) (lf 15906480301) (lf 13356032135)) (node (lf 4093911061) (lf 132506252353681) (lf 2007221) (lf 4093911061)) (node (lf 11879686309) (lf 9224371956933029675162) (lf 3227941) (lf 11879686309)) (node (lf 12416622761) (lf 1013431976714698912) (lf 123157382692916) (lf 12416622761))) (node (node (lf 11745239183) (lf 7315497029) (lf 140203907735727) (lf 11745239183)) (node (lf 15100813457) (lf 14430134419) (lf 8523849851) (lf 15100813457)) (node (lf 12819243183) (lf 8389369941) (lf 3309887) (lf 12819243183)) (node (lf 8389107757) (lf 61029808136231) (lf 136353669906516) (lf 8389107757))) (node (node (lf 172051) (lf 5302181903) (lf 1085498367919390896) (lf 172051)) (node (lf 1368103) (lf 1761367) (lf 68727664771132) (lf 1368103)) (node (lf 97318524493969) (lf 69825498701911) (lf 3293535) (lf 97318524493969)) (node (lf 17114325167) (lf 7584161895) (lf 17114325167) (lf 17114325167))))) (node (node (node (node (lf 1204357) (lf 104466222612640) (lf 8121098345) (lf 1204357)) (node (lf 434197) (lf 14966989007) (lf 1007667) (lf 434197)) (node (lf 96218610196615) (lf 51682885550102) (lf 1139548161054572732) (lf 96218610196615)) (node (lf 132503030833321) (lf 12913288357932669026382) (lf 3178861) (lf 132503030833321))) (node (node (lf 1543577607) (lf 5839052807) (lf 68727060930605) (lf 1543577607)) (node (lf 2214780949) (lf 7584096337) (lf 2056371) (lf 2214780949)) (node (lf 163831125229612) (lf 136354006221012) (lf 3187075) (lf 163831125229612)) (node (lf 29140413874196) (lf 17114587351) (lf 98967321215016) (lf 29140413874196))) (node (node (lf 2751537157) (lf 57179973926920) (lf 62129856897071) (lf 2751537157)) (node (lf 999903581619568782) (lf 1080987069898653840) (lf 17114783975) (lf 999903581619568782)) (node (lf 12684992653) (lf 68725718605909) (lf 3326247) (lf 12684992653)) (node (lf 4228358203) (lf 1892579) (lf 139650057355316) (lf 4228358203))) (node (node (lf 7674566190327676371080) (lf 14832738501) (lf 1080995317645164718) (lf 7674566190327676371080)) (node (lf 1315075283132653572) (lf 46734747664404) (lf 17114833147) (lf 1315075283132653572)) (node (lf 16040583343) (lf 123709890928845) (lf 3342661) (lf 16040583343)) (node (lf 16980091061) (lf 128108608413863) (lf 139652339056726) (lf 16980091061)))) (node (node (node (lf 2483101701) (lf 1613893) (lf 16175145191) (lf 2483101701)) (node (lf 5704687637) (lf 16040714439) (lf 67076786634802) (lf 5704687637)) (node (lf 126455515504774) (lf 118211661586583) (lf 2089087) (lf 126455515504774)) (node (lf 11879653521) (lf 15101321435) (lf 3244399) (lf 11879653521))) (node (node (lf 10134560903) (lf 12027736550504854511622) (lf 16175177933) (lf 10134560903)) (node (lf 17593662603272) (lf 101553901350691461298487312) (lf 2040053) (lf 17593662603272)) (node (lf 12483674284) (lf 6376104027) (lf 3260675) (lf 12483674284)) (node (lf 101716973625493) (lf 53332689952801) (lf 126455112319016) (lf 101716973625493))) (node (node (lf 2751602697) (lf 1794253) (lf 69826438291503) (lf 2751602697)) (node (lf 270353) (lf 5704933395) (lf 1121531563521933528) (lf 270353)) (node (lf 3288719399) (lf 68725987057749) (lf 3309867) (lf 3288719399)) (node (lf 1548349) (lf 1099008067021586628) (lf 1884262) (lf 1548349))) (node (node (lf 1543675923) (lf 14832738445) (lf 508967238281003088) (lf 1543675923)) (node (lf 99517145063557) (lf 121510330671253) (lf 17114816699) (lf 99517145063557)) (node (lf 62125695688745) (lf 1008927827197329612) (lf 3244363) (lf 62125695688745)) (node (lf 174826577149998) (lf 9076870068535266394278) (lf 139653412798566) (lf 174826577149998)))) (node (node (node (lf 4630814725) (lf 14295867589) (lf 132506789404841) (lf 4630814725)) (node (lf 98966046916740) (lf 8781650092566125265038) (lf 2007251) (lf 98966046916740)) (node (lf 468400752277356552) (lf 9076770979996205891734) (lf 69826371108926) (lf 468400752277356552)) (node (lf 3557187603) (lf 140202833862863) (lf 3187075) (lf 3557187603))) (node (node (lf 13355835527) (lf 117661570228358) (lf 132507057627309) (lf 13355835527)) (node (lf 2147647496) (lf 132506252353741) (lf 16980549845) (lf 2147647496)) (node (lf 4094009381) (lf 8255168603) (lf 3227927) (lf 4094009381)) (node (lf 9002839869819446395028) (lf 53332488618016) (lf 139649252048936) (lf 9002839869819446395028))) (node (node (lf 79174032212100) (lf 6241787981) (lf 132507192058063) (lf 79174032212100)) (node (lf 1319057) (lf 14430150867) (lf 1121531562716496056) (lf 1319057)) (node (lf 7449468967) (lf 8389402717) (lf 3211583) (lf 7449468967)) (node (lf 4094074925) (lf 1099008066618687652) (lf 2080894) (lf 4094074925))) (node (node (lf 12013756563) (lf 7449747535) (lf 132507191877809) (lf 12013756563)) (node (lf 11611185285) (lf 9002984002601856041108) (lf 68726792364093) (lf 11611185285)) (node (lf 11215841098488869093392) (lf 53332690034775) (lf 3178833) (lf 11215841098488869093392)) (node (lf 17114325167) (lf 9076870067985174806694) (lf 138555109113976) (lf 17114325167)))) (node (node (node (lf 13221601413) (lf 1630279) (lf 136905372803241) (lf 13221601413)) (node (lf 5838659591) (lf 62128917192783) (lf 2023635) (lf 5838659591)) (node (lf 8560118009301034123428) (lf 136903762043093) (lf 1148555359906676926) (lf 8560118009301034123428)) (node (lf 102266662445202) (lf 14967070935) (lf 123154966773776) (lf 102266662445202))) (node (node (lf 1122313) (lf 5436399625) (lf 1135039063399170220) (lf 1122313)) (node (lf 6241394709) (lf 1080987069898670284) (lf 16443416757) (lf 6241394709)) (node (lf 11879686285) (lf 1810525) (lf 3309861) (lf 11879686285)) (node (lf 16711622837) (lf 1013431976446263456) (lf 126455917625396) (lf 16711622837))) (node (node (lf 11745222791) (lf 14027432133) (lf 132507191861423) (lf 11745222791)) (node (lf 1351717) (lf 1744981) (lf 8389615707) (lf 1351717)) (node (lf 16040468655) (lf 8389369933) (lf 3350935) (lf 16040468655)) (node (lf 12685107381) (lf 495453140528414790) (lf 138552693194836) (lf 12685107381))) (node (node (lf 3556941843) (lf 7449862223) (lf 1085498367650955440) (lf 3556941843)) (node (lf 56628003282983) (lf 52232641372183) (lf 68726725247036) (lf 56628003282983)) (node (lf 132503030849705) (lf 69825498701903) (lf 3318163) (lf 132503030849705)) (node (lf 12819341497) (lf 62129454243881) (lf 12819341497) (lf 12819341497))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17422fdc2250601 0x6ea2fec5cf07f6 0x14520d8c1b10932 0xb2c18141bb89ba) (w 0x13e424282e28bff 0x180e0fb812e8c03 0x124c28441f383e6 0x23c0d245098a1a)) (q (w 0x13241d183108a1b 0x181e11283068c0b 0xf4e1e9849507b1 0xf6624f84a50a31) (w 0xc0a304c42d0a05 0x125c179460b891a 0x129417a42f385f6 0x140a17dc4b70a06))) (q (q (w 0xb9224bc4b709ce 0x127c18c460d8596 0x10b42e243138626 0x10b42ef43198b82) (w 0x126c28145c58bb6 0x7c40fa812e8bbf 0x183e273850683e3 0x135e26c849109ad)) (q (w 0x183a26cc5990ad9 0x184e0f386118972 0x147230ac4b1099d 0x12b4269461783f2) (w 0xc0424285108c33 0x187627385048c37 0x142230fc185025d 0x129c2824621885a)))) (q (q (q (w 0x15fc2b944998932 0x188e093824b0a9e 0x7840f4845d025d 0x189e26284d28c4b) (w 0x18a6049819d0369 0x9f613e82810c35 0x141a140c1910409 0x154230dc4b903ce)) (q (w 0x3222a8c1270a6a 0x13ac097462b83f2 0x14de2ca85368c5b 0x1342317c4c109a1) (w 0xb2c17346318382 0x18d627185148c67 0xee219ec4e90679 0x10b423d463786d6))) (q (q (w 0x18ee24682e68c73 0x134a2a7c54f024d 0xe6c315463d8982 0x4b40cf462b81b6) (w 0x18fe0e181bf021a 0x19061ab81db09f9 0x13f2321c42307a1 0x98c1e7464589ba)) (q (w 0x12bc26a464784be 0x13c627884aa8c93 0xc02325c48709f9 0xa9c1da464d86fa) (w 0x322328c37d0c9f 0x13642c64653819a 0x146232ac4510496 0x1654295465789ce))))) (q (q (q (q (w 0x196e001854d0cb3 0x15ac29385610429 0x514091465d8496 0x4ba0a2c43f0282) (w 0x15ba0f1c1e303d6 0x196612580030cb2 0x32a32fc357076d 0x108c1e746618176)) (q (w 0x199610782e28cc7 0x14ca333c0f50365 0x70c0a245338a6a 0x14d603d82e8828b) (w 0x13e2321c64309f1 0xcec27946698846 0xc3c26a863f0956 0x31c0648075061a))) (q (q (w 0x137427c430f807a 0x19b627484aa8cd7 0x1342337c09105c9 0x130c25786718386) (w 0x12340d3467387ce 0xeda33ac2e5011e 0x50423c4677854e 0x12bc268467988fe)) (q (w 0x19f618585188cf7 0x19fe26884d70926 0x146c1858493099d 0xc7c26746818a42) (w 0x70c08646838962 0xf433f868102c2 0xa340fc85208cff 0xfac01e867f046e)))) (q (q (q (w 0x432146c4c307ce 0xc9208dc15b0236 0x19fe26884d70962 0x91a342c4ef025d) (w 0x144343c40b054e 0x16a4345c21f0d13 0xa1423f85d08d1b 0x56c346c68d046e)) (q (w 0x452347c03d021a 0xfac34746918816 0x16ea347c1c307ce 0x178426e81bf0c82) (w 0xf9c261868f0d06 0x130c33d45bb851a 0x18c22ddc5bb07ce 0x14ac00146318966))) (q (q (w 0x12bc321452b8a5a 0x12bc1e7452d81be 0x1a4e14685d68d1f 0x16ec047834f0ce9) (w 0xd3c1f483e70a5a 0x14b634984dd0b76 0x2c279833b00f1 0x6ac0d780f90956)) (q (w 0xcec0654079825a 0x1c31f84ab09e6 0x58c0b0807901f6 0x13d40868129025a) (w 0x108c1e884af09a2 0x18020d5c4dd09f2 0xf441ea8423041e 0x6ac2e3810d00f2)))))) (q (q (q (q (q (w 0xc2c186834f09ea 0x130c26783250612 0x14b416f83e90756 0xf9c14685bb0ce6) (w 0x130c33d84af007a 0xb6c278407987ce 0xa3612e84f88357 0x15ac29385870851)) (q (w 0x42409743098496 0x13ce32d812689e3 0x169a296c051048d 0x23c33a45bb8d12) (w 0xa9c1a783b68c7f 0x19ce15382428cb7 0x13e22a6c54d024d 0x91234ac2e5090a))) (q (q (w 0x33405b469780a2 0x15be2b7824a8d33 0x4ba031c0d700c5 0x121427e469b83be) (w 0x133a34fc2e30d3b 0x19f625684e70cfa 0x4bc350c43d07a1 0x13b4277811904a6)) (q (w 0xc2c0b08519021a 0xf426784d10d02 0x740a24119895e 0xf441ea8269043a) (w 0x4642fc4145895e 0xfa41f583e70986 0x19f42eb41198462 0xfac1f384c30232)))) (q (q (q (w 0x19f631d81a68233 0x6d2340c08f016d 0x23c0d346a38286 0x19c625686708d4b) (w 0x19c203bc077033d 0x2da353c3e70986 0x1aa602880d10112 0x2dc028804d0b35)) (q (w 0x194c04780c901ae 0x4340b181610b76 0x1344185830d037e 0xf4261821f099e) (w 0x16ee35384ad07ce 0xf42025c04b016d 0x83c17346ab8876 0x12b426184d08d5b))) (q (q (w 0x170432986808d5f 0x18e42d88051037e 0x58c1f5830b061a 0xf4086815b02c2) (w 0xf9c35385bb0d5e 0x18e624385148b77 0xf9c26185bb099d 0x149400145bb895a)) (q (w 0x35c18745258a4e 0x11ec23f842f0582 0x4b40b1816102b6 0x134418581c3021a) (w 0xeac26184af099e 0xfa41f583e7007a 0x17cc08c850f0462 0x31403180ca8233))))) (q (q (q (q (w 0x2c09781f10172 0xf40a280f301da 0x8c416f83e907ce 0xc2c084811908d6) (w 0xf9c26184d5061a 0x2e634485b480c7 0x18e08c821f00c6 0x87c03181c30171)) (q (w 0x1e42dd84af0232 0x2e61a882e480c7 0x80a062c6ad07a9 0xd4430640cb839e) (w 0xd441d94119811e 0x58e06883b2828b 0x1752160c08f0c19 0x155c0f7407980f2))) (q (q (w 0x92c2b685990617 0xc3e1658304861b 0x133a1f4c4e70a35 0x130c03c84ad064a) (w 0xeac16f806307ce 0x135604580b680c7 0x12b4267831f0d19 0x176c2e2847a8a4f)) (q (w 0x46c29385ab0d12 0x130c10f84d10ce2 0x18c1f583e7007a 0xf52031c4ad09ea) (w 0x6fc268411b8436 0xfae32581a487cf 0x149e04381db0349 0x1e22d5c1fb0a45)))) (q (q (q (w 0x99415f406380c6 0xc52032c06b00ca 0x76427d407985ae 0x13642bd4265884e) (w 0xe261c484d98496 0x1a6a2d5c4ef0b55 0x37c0d445bb83ca 0x194e02886908b8b)) (q (w 0x11d2338c08f0c65 0x14408a468d8556 0x1a6e16b82f68d23 0x11ea353c35d0c19) (w 0xc92131c47f04c6 0x12241ef46ad8462 0x6042dd46af860a 0x1a9a358c20b040e))) (q (q (w 0xf2c0d946a78112 0x126c25083cb8a0a 0x1ace25984d709a6 0x81c106818903e5) (w 0x189e19086268d6b 0x1414253813d0365 0xd7417246b78282 0x1aee22185108d73)) (q (w 0x1af6258832309a5 0xc4235fc4b30c4d 0xe2c18846c18722 0x104426846c385b6) (w 0x1b1e1cd851c8d8b 0x1b12364c0890d71 0xdcc1dc46c58986 0x1b3614784688d97))))))) (q (q (q (q (q (q (w 0x1b3e226844f0c45 0x1442368c1830415 0xe541df46d389ba 0xac41c883be8dab) (w 0x1b6615582488daf 0x16ec0f8815b0415 0x6240f846db83ca 0x5aa36ec207041a)) (q (w 0x7c40c086df80ba 0x1b740f285bb0db6 0x1b1625786c48db7 0xf5a03cc31d00f1) (w 0x10b428246e18846 0x1b9601983f28dc7 0x1082373c4430da5 0x12a40d946e987ee))) (q (q (w 0x83c12446eb892a 0x125425481b68ddb 0x14ce29980028ddf 0xf1c20784cb07e5) (w 0x1bce02782488de3 0x1bd62fa81750b49 0x135a37bc2250609 0x8941f246f98832)) (q (w 0xaac22184728df7 0x1a8e35181b68dfb 0x146a37fc44308e1 0x7c410547018d0a) (w 0x1064268470381b6 0x1c1e1b482f48e0b 0x1c260f481e1025d 0xfb2385c0910d71)))) (q (q (q (w 0x1374289470d878e 0x189e25786268e1f 0x148428e845d0d09 0x11542d586030e23) (w 0x62c10645ab898e 0x128c1eb460383ca 0x147238ac5030e27 0x1c5e342812f03f6)) (q (w 0x147e28f849b0a41 0x1da290c4c50d05 0x12d43554077839a 0x46e25d811a839b) (w 0x1ada341c4b50e29 0x35c36e46ab83d6 0x9f61c1827c8d6f 0x1bf236dc0d70db5))) (q (q (w 0x14c400146dd87fa 0x14a629480028a63 0x49a001c52f0005 0x152c093452f8a92) (w 0x6662aa8198824f 0x92a2a4c56b0495 0x15c4125454b8ada 0x15ae2b9824a8aab)) (q (w 0xb52125c5750495 0x160c1e242d58af2 0x15c62c283c48adb 0x15a21e2c5810789) (w 0x165c29745698b2e 0x15262cb85488a5f 0xf1216ac59705a9 0x166429443c58b2e))))) (q (q (q (q (w 0x49e2cc81268a53 0x14f22a5c5990a95 0x16542a1453d8b2a 0x158e2ca85628a87) (w 0xa2b6c5950ad9 0x16442aa40038b22 0x15962bf85648aab 0x14c22b9c57f0af9)) (q (w 0x15fc2b545318afe 0x151e2af85468ad7 0x69a2afc4b90d55 0x65427945758916) (w 0x6a40d280e3032e 0x10bc15b847889e7 0x15f60a485068af3 0x14aa2bfc2250b7d))) (q (q (w 0xc1c1698581844e 0xac41dc45838606 0x1646203868c8b0b 0x19622cac4410a25) (w 0x9222cbc2cf059a 0x18ec0d24599854e 0x141c0a0862c8c77 0xc7c269462d8a12)) (q (w 0x1472346c4c50962 0x60409746ab89ce 0xde431a46fd8312 0xa7c152824a8c6b) (w 0x1c5604280b6853f 0x14e238cc6fd0b39 0x10aa001c0a10006 0xb92215c56b0b12)))) (q (q (q (w 0xde41d94539859a 0x1aaa38ec3410e37 0x7e42eb471f8992 0x1c8e27585068e43) (w 0xe9c392c1f90e3d 0xd161a2871a8e4f 0x141a38dc3750a29 0xd94129426d84da)) (q (w 0x1cae03e85308e53 0x11ba396c33f05c9 0x7e4104472f8846 0x1cce02880b48e63) (w 0x13f239ac07b05e9 0x1ce60ea873789c2 0x1cee05180a50015 0x1cf60a881530a25))) (q (q (w 0x1cfe0a881530a2d 0x5e43a0c52f0aa5 0x15de2a4857682f3 0xf8a3a1c0d70e61) (w 0x17e23a2c02b005a 0x115423f4747874e 0x15bc03e852a8e93 0x6e425385068e97)) (q (w 0x115428f474d8972 0x1d4616b82f88e9f 0xdfc1da82770a21 0x1d561d385d68ea7) (w 0x2a3abc29b048d 0x14405b4759804a 0x1d7610787508eb7 0x185e2fc87470c2d)))))) (q (q (q (q (q (w 0x18723afc4e50a25 0x7ae25c81eb086a 0x13f23b0c59308a1 0xb5c18d476389be) (w 0x1d9e16682e28ecb 0x1c02388c1f30e21 0x1c060c5818303e6 0x1da60c980d70411)) (q (w 0x14121b8c25106e1 0xde42b5476b89d6 0xde42b7476d86fe 0xc7c17a476f86fe) (w 0xa1415f477185ae 0x1ac40b385ba857f 0x1b6e06b86b70db6 0x1dce0c58183025d))) (q (q (w 0x6da0f5c1eb03e5 0x87c18d4775894e 0xd3c2ea47778136 0x1dee049800a8ef3) (w 0xfcc1f681650219 0x1dfe1ba83b48efb 0x195c3c0c16708cd 0x9b430e471f8e3e)) (q (w 0x1e0e16e800a84db 0x1e16219836d092d 0x11a23c3c2ef0371 0x10c11747898512) (w 0xf7a117c2490486 0xfba3c5c27704e6 0x143c349c3ed0d26 0xa3c11c478d8982)))) (q (q (q (w 0x35415483b48f1f 0x1ac00c80588f23 0xda4179401980d2 0x131c22a870085e7) (w 0x1e4e21183d28e03 0xbda372c0310dc9 0xab423a47958976 0x1e661ba83b08f2f)) (q (w 0xf7a370c20f0dc1 0x145a3cdc4450446 0x7cc103479d8886 0x10042d7479f8c06) (w 0x10c407a83d08f43 0x1e9620385b08f47 0xfba1e6c3cd05f1 0xf42031c3ed00c6))) (q (q (w 0xf1c34747a7878e 0xb5c18b47a98822 0x1dee04a877a862f 0x14ca3d5c16d08e1) (w 0x160c3d6c09d013e 0xa0a2c1c56f0496 0x1124110827d84fa 0x10b42ef87048507)) (q (w 0x14f42b745df895e 0x199e0f286668f5f 0x14223d8c04d0db1 0xddc1d947b386d2) (w 0xcd417247b58686 0xf1c25547b7865e 0xbc401182f48f73 0xeda3dec4b10f77))))) (q (q (q (q (w 0x6743ac47bf81a2 0x2c23acc1b1036a 0x1f0e06887c1810e 0x147a3acc75905f1) (w 0x5a4064445d88ba 0x36c1dd47c58a3e 0x131c22a85188f8f 0x10b425a85028f93)) (q (w 0x1f361cb851e8f97 0x103412247cf88b6 0x3c40de81b08fa3 0x1f561cd851e8fa7) (w 0x116c3ebc3a90a3d 0x139c0f485048fb3 0x39a3edc43b096a 0x12dc38347dd8a7a))) (q (q (w 0x1f8602680b68fbf 0xc523f1c2b3077d 0x1c1a3f2c4c5063e 0xbda3f3c4ad0646) (w 0x1c1217bc2f504ce 0x10442674705895e 0xc4401d83148fd3 0x29411983128077)) (q (w 0xb5c18f803a8fd7 0x29418d47ed898a 0x131419084ce8fdf 0x1fce21683d08fe3) (w 0x1fa626184af0fd1 0xbcc24f83c9099d 0x2d2179c7e705f6 0x1e0428e42fb809a)))) (q (q (q (w 0x1f9e26087818a32 0x2ea3fac2330635 0xea19dc4eb0676 0x1c3a3fbc49b094a) (w 0x64424047f98886 0x1ff601880568ff7 0xf523b5c42d0ed5 0xe2c19e47ff878e)) (q (w 0x1b8e25a86e2867b 0x10fa400c2ab08e5 0x80428348038292 0x201619f83b68403) (w 0xf9a403c4e70dc5 0x117c23d43e78966 0x202e11c83109013 0x182625a84e70c11))) (q (q (w 0x20361b484b705e1 0xf52407c369092d 0x8d43c142ed85da 0x1e0e2658313062a) (w 0x2046078819b0365 0xfb230fc17b0c3d 0xc8c30a4813898e 0x205601280fa8c2b)) (q (w 0x128c1e8868f0286 0x205e21686210a06 0xf7c1f181570205 0x1e6e1fe879a9033) (w 0xcf61b182db0679 0x140c0a481c9025d 0x6c08e41498a0e 0xa54233401b8042)))))))) (q (q (q (q (q (q (q (w 0x131c1f4416982d2 0xa5612e82428393 0x206e22083750a3d 0x144240ec2690439) (w 0x197a40fc4dd06fa 0x77c40848218552 0x2da408c1bd097a 0x7cc3684823819e)) (q (w 0x180e3cf86030b76 0x133a368c2250d11 0x9410e479f8832 0x12dc18e8706904b) (w 0x136c28e470785ae 0x1dc62588770904f 0xf9a3f2c2d70fc9 0x64c3a148298982))) (q (q (w 0x18e26180628327 0x1daa3a1c4c10a39 0x139c136476b896a 0x1c7e264871e84db) (w 0x205a3acc4bf0eb1 0x9341b84817895e 0xa0e1c1828286e3 0xb16163824d0589)) (q (w 0xb1e1f8849d07e9 0x205a1f8c4c10e09 0xa7414143f58832 0xd041a6824a8507) (w 0x216042872a902f 0x14243a684a50799 0x10343d043cd8a0e 0x10d40c684808e57)))) (q (q (q (w 0x1d361348508831b 0x20923d0c0510165 0xf3c1e8882b84ce 0xc12416c42d0bbe) (w 0xb4e11282d3013a 0xf7a193c3270775 0x57c3c443df844a 0x1e2624482e482bf)) (q (w 0xe1e2a5857b070d 0xb8e1ac828d05c5 0xc6a2bdc13101d1 0xec2417c4c90726) (w 0x11ca198c331066a 0x203219ac14f02ae 0x7e43634831863a 0xe401e83128d8f))) (q (q (w 0xbc01983129067 0x138c1c085108627 0x14360ca850c906b 0xace15c82b304a5) (w 0xae61da82570765 0x14fa41bc5450205 0x40a41cc0e70a62 0x195a41dc54d0a86)) (q (w 0xc8430c483d8982 0x21061538472907f 0x210e26084c30bdd 0xfa23a6c2670e99) (w 0x4c41c43e98c4a 0x11ba41cc1a3034a 0x2116224851104ea 0x15ba1f9c23507e5))))) (q (q (q (q (w 0xfaa423c37b06ee 0x1962048c35d0122 0x25417c48498422 0x103c1f7484b897e) (w 0x15b62b6856e909b 0x2ca11ac2350fdd 0x109c31147ef811e 0x214624583de909f)) (q (w 0x6a2429c0dd0781 0x8c10e4855810e 0xf4440a83ce90af 0x198601b866090b3) (w 0x20c2348c40d0d21 0xb5c3dd483185ae 0x13e23ddc369096e 0x6ca42dc4df068e))) (q (q (w 0x45a42ec4910942 0xf411c485f80a2 0x218e26e84fa90c3 0xec2432c0d1016d) (w 0x18ea433c2a706fa 0x34433b4869811e 0xde01b823890d7 0xec2010c02101f5)) (q (w 0x1134288486d8686 0xd1c3b3486f86fe 0x21c60cb80028ecf 0xeda157c577055d) (w 0x15de150824904b6 0x11ca185c1270615 0x14412448738892 0x21de0aa811490eb)))) (q (q (q (w 0x21e626f832f09f1 0x21ee2ff80a70c19 0x11ba43ec1330c45 0x58a43fc473026a) (w 0xd341db488186ae 0x13e412b846e869b 0x9e41214883884a 0xb8a442c20f04ea)) (q (w 0x120c1f042e38596 0x22260278246910f 0xf823eec7dd0a99 0x11d21f0c15502b2) (w 0x27c059488b8276 0x9d4239488d8082 0x5c08b488f84fe 0x224e13d86d29123))) (q (q (w 0x1d8a44ac3830602 0xcbc3a54763868e 0x45c0a781048e97 0x1eb440b48978226) (w 0xb941d6837b0162 0x4940cc48178596 0xccc44b848f01d2 0x8842c185410a7e)) (q (w 0x14a4298857100a2 0xc0404f809d0f5a 0x138427d412584b6 0xcce16585fa8333) (w 0x68419982130249 0xb2c17282e70bfe 0x9d412541258112 0x138617f87ad0a5a)))))) (q (q (q (q (q (w 0x96c09287b70426 0x1e8416582e505ce 0x44c2bd8114824b 0x49604481248af7) (w 0x2266182823d0165 0x205c1d68011016d 0xeb616582e705ca 0x205e165889905cd)) (q (w 0x6a2092c1250b51 0xd242c1489b8182 0xb9c12d83010442 0x7ba44ec2cb05ca) (w 0x1b4c0dd81c702b2 0x2276044889c913f 0x2286046821305cd 0x226244ec2cb113a))) (q (q (w 0xb9c12d87b709c2 0x22444e82cb05ca 0x138416588a089c3 0x1eb4110824a89c3) (w 0x227612d83491133 0x2dc44e80171135 0xb9c2ff8301047a 0xb2c2d3808f05ca)) (q (w 0xc9a11ec4e1024a 0x8f41ba832781b6 0xcfc17e82df0b5a 0x13842d3808f05ca) (w 0x8f626681250596 0x18e413d81590619 0x73c30785b70a22 0x1a940d48487032a)))) (q (q (q (w 0x16d444c84b5002e 0xd041a785ff0602 0xcfc12d823d075a 0x169c04782e505ce) (w 0x496165812509c2 0x8f610982210cb1 0x2242186c1e70419 0x150444b43418022)) (q (w 0x9ec271824a89c3 0x145213dc5170a2a 0x204a2d3c4e5038e 0x16b62078455078e) (w 0x16d60b9816f0a99 0x18840e785c50d05 0x89c11e45c5885a 0x97423a423d8422))) (q (q (w 0x10aa14fc29f0496 0x75c0d4465984ba 0x1154426468381c2 0x1732426c4c7078e) (w 0x4e408b489186f6 0x227625183ce9133 0x3ea450c40f079d 0xf1c45048a38876)) (q (w 0x81c0ef861e9143 0x7ca452c1f90416 0x22430648a783ca 0x3b421883d28c1b) (w 0x7ac14048a98836 0x204430f41eb83ce 0x7f422e4281861a 0x2062455c1e308bb))))) (q (q (q (q (w 0x104c3ff48198e8a 0x22b604785bc8fff 0x7ec28f81690191 0x7ee38b812f098e) (w 0x7ee0fd81fd0f89 0xd3c19f86130ba9 0x22ac30847178c1a 0x18341ae85d48c23)) (q (w 0x9d413f872e8f8b 0x18441c385030ba2 0x139c197837506b6 0x183419f87c50972) (w 0x3c43ff435b8e2e 0xd6c2dc4611897a 0x5fc0c3812e86b7 0xeb4047835a8e2f))) (q (q (w 0x96c4488386875b 0xb2c1d688ad05ce 0xd6c0d0860d065e 0xbf416f832686b7) (w 0xd6c19f8375099a 0xeca1adc5d70c1a 0x16e21d6c35110f6 0xd6c1d6460d837a)) (q (w 0x16e406d88a486b7 0x4941ad860d0b9a 0xd6e1ad85cc875b 0xcfc17e839b064d) (w 0x133416582df05ca 0xc9e1d6835b011e 0x175a1adc44708e5 0x9cc1254327864e)))) (q (q (q (w 0xed438e82b90f5a 0x17fc1be80a7011a 0xb2c193864d06fa 0x1732053c2cb0172) (w 0xa042ea40b981b6 0x49405386a70172 0x29e092860d0b72 0x1c0a092c18503e1)) (q (w 0xa060f481e10c3e 0x2122006c00d0a65 0x23429943ad8426 0x112c28944478102) (w 0x19c633880a68a67 0x11c238ec2b10779 0x226c26a472f8896 0x205c3d68011002e))) (q (q (w 0x96c12582e1014e 0x19bc19383830702 0xb8633880a70596 0x106c21684b51139) (w 0x6540f744d58f96 0x15c42ac848f02b2 0x14ac271883504f6 0x84c11e82250f5a)) (q (w 0xc9c04f809d0596 0xc042ff867104b6 0xb0417082cb014e 0x4dc07340a7814e) (w 0x8f612b8242826f 0xfba0e6c0ed0399 0xe6438e425788b2 0xb0622f847c84f7))))))) (q (q (q (q (q (q (w 0xb86216841b07a1 0x10ec00d8161025d 0x129c0ce85050132 0x187c0d881b3040a) (w 0x12f416f81e71022 0x1a9c05385f701e2 0xf44011881c8037 0x110c1ef402387aa)) (q (w 0x128401181b68133 0x3c43188327893a 0x6c25982df083a 0x12ce212884e8037) (w 0x36c38181430419 0x15c616586f68ab3 0x16e22fbc16d0db9 0x7e43a1401b8036))) (q (q (w 0x18be256862e8c3f 0x6a318c4650a45 0x70c00d466f837a 0x6e053866f0b86) (w 0x170e23084c70cad 0x8a337c33906dd 0x2172338c7d30dd6 0x1eb412546a781e2)) (q (w 0x3240b485228dbb 0x1d0e1d682e68e3b 0xf02324c41d0c91 0x83c43447d3856e) (w 0x19ee20e867a8fff 0x1672408c32509ad 0xb2c3a145f78bee 0xa641214743813a)))) (q (q (q (w 0x31606f80c4902f 0x8b604f822d0d5d 0x20761d083a904a5 0xa041068125040d) (w 0x6c08c85cd01b6 0x574316401b8386 0x5763ed81f2824b 0x139c28d82930d55)) (q (w 0x81c2af81f08503 0x66c1e54293861a 0xf2e2af812f09d6 0x134a28dc0d50095) (w 0xb7c2dc81bf064a 0x46425683ab05fa 0xf441b588248abf 0xfd621683f50f52))) (q (q (w 0xbf416f8325078e 0x133c20a81a1095a 0x16d220ac4ad082a 0x65444b81170a86) (w 0x17fc04f83db0d4a 0xf1c2e880c500a2 0x12b420a808f0596 0x1fbc04f8742818b)) (q (w 0x3141c1838100a2 0x3162d48411011e 0x10561c183810759 0x27c04e82450666) (w 0x173c11280510dee 0x16a406283338596 0xc940df8618818b 0x7d41e544cf8b7a))))) (q (q (q (q (w 0x79c06d830d040e 0x133c2dc81bf07ce 0x31425682fd05be 0x2052062c01b0abe) (w 0x1b8c34783d103d2 0x130c19941f5885a 0x6e00d85a9018a 0x13ca062c33904a5)) (q (w 0xc94359430d8d06 0xa040624333837e 0x183c3ed81f30d56 0x12b419985c704da) (w 0xcce0f385b8818b 0x6c17e82df018a 0x175a062c1190756 0x6c06281198982))) (q (q (w 0xce60df85b8818b 0x175c1e5c4e70d8d 0x464062801b0b9a 0x1443f7401b8036) (w 0x102c1fa85d0818b 0xb7c2e685cf078e 0xf9c2d483f9095a 0x12b42af84d10386)) (q (w 0x16a208cc01b07f2 0x13440e18119080a 0x46600d83f9095a 0x1414102843503e1) (w 0x133e256882c87eb 0x17422afc4c30b9d 0x127424d84ad03ea 0xfe41ff81c3037e)))) (q (q (q (w 0x7d60e185a90abe 0xb7c26783fd0ba1 0xfe40fa855f093a 0x1d3200dc01b0232) (w 0x9440a821d03d2 0x10b420783cf07a2 0xf5208cc3c7096a 0x7d625a83cf1146)) (q (w 0x3e4267c74d0439 0x16d60f481f08abf 0x1fca2dec76b0ee5 0x10242fa45ff896a) (w 0x118c0e446198b6e 0x157a0e4c15d0e12 0x4641e883cf03ce 0x16c425a83c7085a))) (q (q (w 0xf3a08cc3f90e56 0xb8421680f3099e 0xc32267c4b5078e 0x1cb426a455f813e) (w 0x1a961658633041e 0x174a186c14d0619 0x1164384401b8036 0xc640c884cf08f6)) (q (w 0xfe427a85c10b7e 0x46435285d08633 0xb7c0538407081a 0x100408c8319011e) (w 0x6c053840d080e 0x3c4338431985be 0x12e416f8119037a 0xfe4203840d03ce)))))) (q (q (q (q (q (w 0x6e18c801b014e 0x94a08cc4330901 0x10d4097431988ae 0x11e622f84788867) (w 0x4f642c813d07a1 0x2162267c40f0f4d 0x2d22dfc5030946 0x8740fa40418082)) (q (w 0x1a1e02286868ce3 0x9b2022c0450229 0x131441f46a5895a 0x1cb618e87ba8d67) (w 0xb820f5c1bd03d5 0xfec37f42e1896a 0xc9e24883268dff 0x127c17883c909ad))) (q (q (w 0x126c1b485030646 0x242248c4ad0d7a 0xa141f6409183b6 0x1af606082e8893f) (w 0x141c28484eb0865 0xb8607882e08867 0x69a3a1c13b08e1 0x7f4318474d81c6)) (q (w 0x11843c646318752 0x16c23c6c3c70822 0x1e921fdc3fb0806 0x50c42c4403881a) (w 0x4ba0a1c3c7099e 0x1c8e25c81e30e46 0x1e9625184950a0d 0x17023d3c4070ba1)))) (q (q (q (w 0x65c0d347a9880e 0xd941b682528f77 0x172430a85cc8fb7 0x14443247ef8986) (w 0x16a420887ef0fe7 0x72430747ef8036 0x8240c0862c902b 0x1fbe3f785d28c5b)) (q (w 0x12dc273857d092d 0x160c168864c892f 0x15f6024829b047e 0xc360e7830d0e11) (w 0x146c446859d0d6e 0x13342d485b9038a 0x60c104464d8fde 0xd8c1b58252904b))) (q (q (w 0x10e410b83d6905b 0x4c423a483f896e 0x49410648498272 0xc3405c8125840e) (w 0x173444684b706d2 0x16a42dc85c9038a 0x19343f784cd0036 0xb1c23b815e841b)) (q (w 0xdd410f8121077a 0x2cc3058305007e 0x75c2a7415f891a 0xdb440e42c783a2) (w 0x1c8426388150d56 0x37c0af43058bae 0x7840d281a909e2 0x57e05880cd039e))))) (q (q (q (q (w 0x7340af81f10411 0x1342ce818f078e 0x12dc1b488150826 0x334059801b0b92) (w 0x7bc38d415f8162 0x17424381950192 0x73c38481a5029a 0x39409344778c5a)) (q (w 0x6a40a68529032a 0x73c3848557034a 0x1f82072c62d08ee 0x7c4072859d019e) (w 0x175c20983c7039a 0x172425b8369102a 0xeac05c809b0036 0x3960af809f013a))) (q (q (w 0x49e07280d10b99 0x15f20afc4b70609 0x49c05b83b50572 0x3942e6815f06fa) (w 0x83400d85b90b92 0x49e0ca81a481cb 0x94a0afc40708dd 0x14a4270420d842e)) (q (w 0x39604380e4860b 0x10223bc2550489 0x3942dc4041813e 0x13c6068865089c3) (w 0x4921d4c3a91079 0x1d82186c5a9061a 0x12d426745578aa2 0x15f60ae8280899f)))) (q (q (q (w 0xe8430786250a3d 0x1e1425b82530fb6 0x50a305c1f90fb2 0xc020a1c42d081e) (w 0x21c2af46258912 0x16922afc0870162 0x21c28d87210ed2 0x534068855e8a37)) (q (w 0x812326c1cf0e12 0x174238dc191037a 0x3ac0d947618c16 0xaa444447ef837a) (w 0xf5a40ec7690b4a 0x7c407a87878f0e 0x129c17085b7103a 0x188437182250946))) (q (q (w 0x79c25b8401085a 0x129c3f742e18b8e 0x6f438d83f503e2 0xc621fac1e70322) (w 0x16f423d836506da 0x17bc216840f0c42 0x1d842e381e705c2 0xc660de86a685c3)) (q (w 0xdb60f481f307d1 0x19ea16cc2d90955 0xdb440343e98386 0xea622d83a886db) (w 0x30a2f7c43904a5 0x128c371405f80be 0x177c175868e8187 0x13a410642eb885a))))))))) (q (q (q (q (q (q (q (q (w 0x171226ac7cb09aa 0x177e25b82f900f6 0x861eb802105f1 0x78438487730581) (w 0xbe61c687c88583 0x1f62219c7090865 0x202409746a783f2 0x128c27581cd0e2e)) (q (w 0x1f320e6c41b085a 0x33c17d41f783ee 0x1f2c0e684d485f7 0x11043eb41cd86d2) (w 0x1c6e40d86ae8e2f 0xc3218cc1e70631 0x16a404380b9111a 0x184c2dc84b706d2))) (q (q (w 0xda430981c506d2 0x7de23281f6861b 0x12dc1b4860f0e12 0x31c03a80ba88cb) (w 0x110442840758192 0x21c2e7851f034a 0x12dc2dc881503e6 0x17f224bc613092e)) (q (w 0x17bc1c68497102a 0x12dc407860f039e 0x129c0d9449786d2 0x79c0de861b01e2) (w 0x6f6252880c8367 0xbca2f7c49b0c29 0xbce1918369096e 0x1ecc28383c90379)))) (q (q (q (w 0x141c2f78369096e 0x6f61918369096e 0xf261588399077d 0x146a2e1c3970b85) (w 0x11ac170451b8c9a 0x17be1aa83b685c3 0x182c2db464d8542 0xb0411288168faf)) (q (w 0x16bc107820d07f2 0x79c0a180210b7e 0x128c25284e903d2 0x10b425b87cb0c42) (w 0x1f6619f81628b7f 0x16fe3eb837d0b7e 0x171a28dc60b0a35 0xb8228dc51b0c16))) (q (q (w 0x1d2170c51b0342 0xa2c14383b5019a 0x177c10682c10532 0x13a427584a5085a) (w 0x136c28a81ed0c42 0x1d6170837d0f96 0x83c23e857f102d 0x7a40a180210ee6)) (q (w 0x188421684b703ce 0x1f2c27584a50946 0x136c288844100ea 0x1d6170837d0f96) (w 0x6603481470031 0xb841be87d900e9 0x7a40f3885880eb 0x10b43e586210946))))) (q (q (q (q (w 0xcfc1be8162828f 0xb8403a83f9028e 0x1a5a03ac4b70b7e 0x1d42e64147844a) (w 0x58e066873080eb 0x157a143c7190411 0xa2e0e78709029a 0x3442d481e70b72)) (q (w 0x11043d582088583 0xdd42cd851f01ae 0xb861db83b3055a 0x58c0b6871708e1) (w 0x131c2d783fb05c2 0x108c19f87db0502 0x16dc0ae861d0c1e 0x16720b1c4b70b62))) (q (q (w 0x11c40b6820901ae 0xab40fc851f0882 0x108c1d983b706ea 0x139c283833f0c3a) (w 0x58c3b08409096e 0xa0606880750582 0x17d437a87970b49 0xab406b862c855b)) (q (w 0x1424211843b03e2 0xab419f8676855b 0x58c2fa8619096e 0x1d4160828101a2) (w 0xa0627885b082c7 0xdf4145864f0b81 0x58c06881e70502 0x12142fd428180ea)))) (q (q (q (w 0x19442d8428b8d76 0xca439a875a855b 0xcfc28384a5099a 0xdf425b82fd0766) (w 0x1d40b18281055a 0x12dc1e6407581a2 0x1d603a85cc82c7 0x1c52140c2a50bdd)) (q (w 0x5642284047808e 0xeac03a42a58a22 0xf4c1e38420855b 0x83c21180df07ae) (w 0x13c3798475022e 0x206418342c182ea 0xb862fd82250912 0x11c12587ad0169))) (q (q (w 0x21bc2b7430780a2 0xb8424282d10a86 0x201426a43298bf6 0x1fec23d82990512) (w 0xf36216841b0322 0x91c12180110429 0xfee32787608487 0xab408883290bad)) (q (w 0xab215cc3fb0572 0x193c2f64329879a 0x138415c8329079b 0x3c2ba88188573) (w 0x2c405b82ff0f5a 0x211c1258543010e 0x1744140837706f6 0x175c15681110c16)))))) (q (q (q (q (q (w 0x173c15c837d0b72 0x7ac2e842b989c2 0x7ae32782ad0572 0xab425b83f50ba1) (w 0x19442eb43298572 0x1aaa0f5c1eb0652 0xdd42eb87210632 0xae415681eb06fa)) (q (w 0x173c20081eb81a2 0x12dc1fa42b989c2 0x7ac3d382b9055a 0x8413d820c83d7) (w 0x128c3d981e901b6 0x10b428184a509d2 0x79c03a8369096e 0x8603a842d0f66))) (q (q (w 0x9ee0f584cd0619 0x404125800d03e9 0xa0c1ef83e50786 0xb4c296820f04aa) (w 0x110c41a8225028e 0x100c13d85d70ba2 0x133401084210b9e 0x31a006c5a900ea)) (q (w 0x144c1ba80db03da 0x1c8c221828b00c2 0xda42db82530ef6 0xf540d7812480c3) (w 0x51c3ad820f019a 0x18403d81e70f4a 0x10ec2e880930176 0x108425b81630872)))) (q (q (q (w 0x13ac26d8613099a 0x186c0f387b309d2 0x100c03a800d06d2 0xef2006c5cf0042) (w 0x119424b402181b2 0x1d60f585cc80c3 0x1d42eb81cd00c1 0xa8c024824680c3)) (q (w 0x40c2a0854b0a52 0xf94241851302aa 0xa0c116883507be 0xb4c03085d10886) (w 0x1d40e68111044a 0x1d40e685fd001a 0x3627085cf001a 0x341b481e702c5))) (q (q (w 0x7c402f406180ea 0x334059809b0016 0x10ec097875b00a2 0x186c28484eb0676) (w 0x25403d85a903ce 0x341b480610126 0x6cc006405f80ea 0x12dc03a836900be)) (q (w 0xb5c18e8310801b 0x18622b870c80bf 0xbc203ac2390635 0x97421440bb841a) (w 0x1e2c13a8624818f 0x9443e582c28207 0x3641dc84e9049e 0x91a092c3630776))))) (q (q (q (q (w 0x21c20b1c0b50eee 0x2dc0d280270092 0x7a428441af8162 0x25c3ef41b3886a) (w 0x25e16b831d0e5a 0x73610f84410dd1 0x69429e81d701cd 0x84424682cd0ade)) (q (w 0x19d417482e50426 0x94a0f5c27103af 0xe443f141f5850a 0x4961c58124849f) (w 0x9ee1bf84490a2d 0xab623082311025 0xae626483930d55 0x2132161c32f0711))) (q (q (w 0x46a01ec5ad007a 0x92a186c0f90dde 0x442cb43198686 0x2dc17482e5004e) (w 0x6c2e440278162 0xaac16043298b96 0xcee1be828a8583 0x207a1fac41107a9)) (q (w 0x17ea1fdc0630882 0x133a21ac2d10702 0x96c11e4451885a 0x115e26c8384847b) (w 0x20c232c2cf05c9 0x129422d80748107 0x1d6264851d0a3e 0x1d4223dc69d05c9)))) (q (q (q (w 0x2ae03d80ab0dda 0x1802242c74102ed 0x1e224bc211084a 0x8041dd44cf8726) (w 0x98613083ba8403 0xeea26ac08908f5 0xd7423d44d986c2 0xd661ac849688f7)) (q (w 0x206040808d0a61 0x1b7224bc31d0f29 0x21c1f5437786ee 0x21e418043eb83b6) (w 0xe2c01d430185a2 0x13ae20585f089d3 0x154425981dd09f5 0x140e15e885289e3))) (q (q (w 0x7740b8889909f5 0xa841a983b682e3 0x186118806083bb 0x141e04381db0351) (w 0x146e028808710c9 0x14a620c842f079d 0xefc1b0836703e9 0xac05a43bb8776)) (q (w 0x1440b145418086 0x132c11886c08a87 0x15d61b387d28abf 0x20822bfc40d10bd) (w 0x95410a40d381a6 0x12bc1e383f48b37 0xe7e1cf820c87eb 0x6a22d2c1e71005))))))) (q (q (q (q (q (q (w 0x1a4a098c1330262 0xae22d7c3c71086 0xaec08c42b982ba 0x16c6051800a8233) (w 0xda2dbc73b0f05 0xe941cf40378522 0x102c0b984748523 0x60c38485bc82e7)) (q (w 0x18626580608307 0xe7e106842f1141 0x10be02480430a55 0x11d62d6803d046d) (w 0xa2414283d90c09 0xc7c16b8310850b 0x1e4c27f45ad898a 0x90e2b182428b7b))) (q (q (w 0x622bec4c90af9 0x660c080d700ba 0x116c1d184c90cad 0x18620780608b7f) (w 0xec2152c2a50a29 0x1c4228ac37f0536 0x1dfc18a45c18992 0x1f94039800a8b8f)) (q (w 0x157444f40738fda 0x166c122455d8ad6 0x13b43c0459b848e 0x5240b386568bbf) (w 0x1dc20a4c4e70a3a 0xb5c18f87bd00e6 0x59e25b814880e7 0x872273c0a50fe9)))) (q (q (q (w 0x40a00fc01f04d6 0x12f43d1410384e6 0x9ce08d800a84d7 0x3e613980f90015) (w 0x19b2139c0510fa1 0x1a641de45ed85b6 0xa6629682990482 0xf3a26ac35d09a9)) (q (w 0x13ac2d945ef841a 0x12ec2f744038806 0x16ce1b3825289d7 0xa4a127c0dd049d) (w 0x208a0f3c0db03ce 0x1042954293810e 0x20ac22845ef808e 0x16ba2f8c42d1142))) (q (q (w 0x12ec3dc45af8822 0x133e26484ce8c03 0x8f433582590529 0xa560ac86d2847b) (w 0xf6c2d746058376 0x182e0df86be8b5f 0xc32307c4bf0c51 0xb6c274430d812a)) (q (w 0x13a6257879e85b7 0x125a294c4af0a51 0xe8c142449785ae 0x50e25a8142850b) (w 0x2620a3c405028d 0x12f43c3409987fa 0x101603f87ba87fb 0x173a160c1110581))))) (q (q (q (q (w 0x6c2ea46138802 0xbe627682f88c33 0xfba30dc01b0f89 0x131c251868502b6) (w 0xfbe15b825282b7 0xbe433c861d8562 0x482312c3f908aa 0x874002801d021e)) (q (w 0x22a40768481056e 0x189439581870862 0x184a090c3f90252 0xb7c090839b0b56) (w 0x101c2f94121814e 0x1ea433286108b57 0x17f426684030122 0xb2c201c5ab06ba))) (q (q (w 0x48605381210036 0x100a2b6c56d091d 0x100e16580a70036 0x164c15283810495) (w 0x15b403883ac854b 0xb9411d8347061e 0x29c17182cb0c66 0x27c113830e80e3)) (q (w 0x225426e8070813f 0x111c15240718596 0xb2c44a83db00e2 0x100c23584dd05c6) (w 0x186409085d7013e 0x27e30980a680e3 0x1374278407180e2 0xcbc27e41218496)))) (q (q (q (w 0xa841a6422789be 0x10b438986e28477 0xe4c01d42a5896a 0x10643f842e38992) (w 0xe5413086d4861f 0x6c00685d884c3 0xd363db8456868f 0x126c12687f71015)) (q (w 0x9e44494403894a 0x2f405f8644888f 0x9dc13a86d289e3 0x5540ac83e484ef) (w 0x13661c784d88adb 0x1df20dfc1bf0d89 0xe8428e4237846e 0x130433d459389da))) (q (q (w 0x9bc03445ab8386 0x9be249877480d3 0xb9416682cf0759 0x1a9433742cf85d2) (w 0x18461be8604875b 0x152c2178477048d 0x114e229858d0b1e 0xc5223bc2210ead)) (q (w 0xc3a2a5c09b0592 0xa6c1da430f895e 0x119c34285228b1b 0x14b6206852c88cf) (w 0x50e0a185f10c41 0xa9c2c7c3570f7d 0x13ae21e84ea8c4b 0xd4c1d8825909f1)))))) (q (q (q (q (q (w 0xf5c07984208c53 0x109c0b943d7879e 0x18ce353847482e7 0x922087c031021d) (w 0x9442ef46658092 0x11cc09a84848bbf 0x165c173413588de 0x165e2dd85b8890b)) (q (w 0x175212dc25b0519 0x103c135428d801a 0x116436f426b878e 0x7940c4820888b3) (w 0x131c276851c8313 0x1bac17681b08b77 0x72c09742ed897e 0x188c29983088397))) (q (q (w 0x19b60dd851304fe 0x16ba337c39d0bbd 0x74c39b45af88aa 0x76c1ab864a8ceb) (w 0x19ee2f9864b8a4e 0x1782349c1db10c5 0xc222f3c5e700e2 0xb94174825b059a)) (q (w 0x1a5634a84fd0276 0x218c34bc1390351 0xd1c2f1469983b2 0xf4410b843e868f) (w 0x10441e384af07ea 0x2442e440fb81f6 0xfd62758252842f 0x1382275c81f0bad)))) (q (q (q (w 0x130c18f85cb07ce 0x17b2270c7e90822 0x1b34129812d033e 0x1c002877d0d5a) (w 0x1e19483c70ce2 0x10e4234812910b1 0x1e1e38007049a 0x20540e483ad0d55)) (q (w 0x4b625784c302ba 0xf9c0968143000d 0xeac25784c307d2 0x138420883c700c6) (w 0xc8419440078fd2 0x1fa400385cd0646 0x6fc38585b8800f 0xc842e485cb0596))) (q (q (w 0x17543f485cd0646 0x130c1f4412d800e 0x1a1427683f48287 0xfd40cf82d882bb) (w 0x2400280fb0256 0x12bc261815d046e 0x143c2d78143000e 0x4b403184630f1a)) (q (w 0x16e410b8411078e 0x85a002c0070baa 0x16e43f48005063e 0xfea002c0070baa) (w 0x142eb8411078e 0x3ee09680070baa 0x93412f848108d1 0x21640128129043a))))) (q (q (q (q (w 0x19a4257868f027a 0xc7c2e4834f0c86 0x175c26e80fb0b96 0x17543f484af000a) (w 0xf1c0968063000e 0x1722002c1430822 0x4b43f4831f0d52 0x13aa012c1430b52)) (q (w 0x1401285cb1052 0x4b41e380630882 0x1600385d50822 0x1e0d2807f1071) (w 0x175a012c3210249 0x18e1ba837d0c3e 0x3ee11883a50635 0xa9c2e3809b0e65))) (q (q (w 0x4f630585b8825b 0x50e0ce80930371 0x12c416b831f05e1 0x67e1d385b682bb) (w 0x1ac20dfc4610f99 0x45a10ec6b5114e 0x4fc02c411782ea 0x115a02cc06b00ce)) (q (w 0xe8c32b406789c6 0x20a42dc406b88c2 0x8de22484b2827f 0x9e1bf8281004d) (w 0xf0212fc7db1029 0x37412782b3105a 0x93414486ca85b3 0xbc62ef87810a32)))) (q (q (q (w 0xc520e0c1c10b71 0x1b0a16ec2dd0146 0xf241294315898a 0x16b21d1c4d90aea) (w 0x177a1d6c3210776 0xe3600284c1071a 0x1ca1ddc73d08e5 0x86c34d40738522)) (q (w 0x12404580b28523 0x112c39f84728793 0xfd615b863687d3 0x16e21bdc37b0b19) (w 0xd0c1d9419d833a 0x1046249871287f7 0xeea1cfc4bb073d 0x65400343bb8896))) (q (q (w 0x4e609c86fe88c3 0x92612d82a30491 0x16e2075c0eb0b71 0x6d42dc41b7836e) (w 0x77e0ef85b8836b 0x16e20f2c1e50b71 0x6c42dc41b98372 0x96e25e85b88363)) (q (w 0x16e2049c0930b71 0x2542dc41ad835a 0x11a625c85b8812b 0x16e2259c4bf0b71) (w 0x66c2dc40ef81de 0x3c607885b88337 0x71207ac0f50b71 0x68403b41c58342)))))))) (q (q (q (q (q (q (q (w 0x12e635185b880ef 0x16e20f1c1e30b71 0x1bbc2dc44bd8dd6 0x130e36d85b8897f) (w 0x16e2270c6030b71 0xf9c2dc44e38eb2 0x13ae3bd85b887cf 0x16e22bac84b0b71)) (q (w 0xc9c2dc45ad90ba 0x3960d080e4864f 0x16e21fec3fd0b71 0x68404b430d861a) (w 0x6862d285b8812f 0x16e22d2c60f0b71 0x3e42dc41e783ce 0x9be13785b881f3))) (q (q (w 0x16e20c4c1890b71 0x50c2dc42ed85da 0x9ae13585b88287 0x16e210ec21d0b71) (w 0x3c33e45af8cce 0x142ec400f8022 0x102408b40118bba 0x6ec13f8456822f)) (q (w 0x91a2dbc4dd0a26 0xf4a2dcc277088e 0x91c24a80fd039a 0x83c06f842308e6) (w 0x164415582c1022a 0x5d402786d9022e 0x444203846b099a 0x45e0268292809f)))) (q (q (q (w 0x1d320bac4f10169 0x1cf443e41cd8116 0x21142388879038e 0x220c369870f10c6) (w 0x6c2f1447189ba 0x66c25540118022 0x12ec05d447389de 0x165a05dc31d05ae)) (q (w 0x13243b240198032 0x13b41ce8518892b 0x215c0dc44ab8992 0x1b8c1528267094e) (w 0x99e12d83330c42 0xbf4152c00d0651 0x1a442d445918baa 0x16743d388008b8f))) (q (q (w 0x8240c8818f0ba2 0x17542e380b90e12 0x5340a8815502b2 0x126c3e5414d83da) (w 0x55610d857482a3 0xd6a0acc48709f5 0x11e40f141ed82de 0x60402e806883c7)) (q (w 0x6606b85970032 0x14bc3b682950c69 0x14542c385890612 0x19dc09d84f70852) (w 0x1ce4326866b09fa 0x1a626e835701a2 0x57a010c2bd0041 0xa74237415f854e))))) (q (q (q (q (w 0x83c06f867c8303 0x86e04783cf07a2 0xc8418a82db0471 0xcd44434295898a) (w 0x7d216dc4430776 0x129418883b90806 0x1cf40a7888683eb 0x141288294829f)) (q (w 0xb3410887ae84a3 0xb94174801701ce 0x6e214ac08f0c7e 0x9c412942e98a6a) (w 0xcfc1b58363059e 0x1162068044862b 0x10ec07a84110a09 0xcd619981f108d2))) (q (q (w 0x144c28b83370709 0xcf403b85ec866f 0xa26144849e80ef 0xa5a19ec0891045) (w 0xabc12142978882 0xe0c13e42438ade 0x172213bc277089a 0xd442e4427d8ef2)) (q (w 0x3c607885a886b7 0x7c437e80d70415 0xdae2ca847c86c7 0x6d2091c1230b51) (w 0x16a20dac493094e 0x102405343838c92 0x100e2d585a8879f 0x16a2204c6270b99)))) (q (q (q (w 0x98c129441d883a 0x11542558061081e 0x1d7a131c6330e02 0x62c0a54429838e) (w 0x62e13f85568297 0x172a23cc14d0a65 0xd6c43542a5854a 0x89e11383fa893f)) (q (w 0xdb21fdc60d0b51 0x12cc0a1436d8992 0xe961d287ea8287 0x19ba008c3470021) (w 0x9341cf43478992 0x1ae263806a849b 0x1f9a1cfc25b0b5d 0x12d42f844ab800a))) (q (q (w 0x7b61ff81ec89f7 0x53a16cc12505b1 0x112c11b414f82a6 0x78e28081e282a7) (w 0x3a115c22b04ed 0x126c0fa400f811a 0x12e40e581b4811b 0x16a20dac4a70926)) (q (w 0x6142d441cb883e 0x61e0c385a8830b 0x16a2075c0eb0b51 0x63c2d4417b82f6) (w 0x6460c885a8831f 0x16a20fac41b0b51 0x105c2d442378826 0x70e0e185a884ef)))))) (q (q (q (q (q (w 0x16a20bfc17f0b51 0x1542d4417d82fa 0x14e02985a880ab 0x16a2077c0ef0b51) (w 0x4242d44107820e 0x42e08585a88213 0x16a2076c0ed0b51 0x7042d440f381e6)) (q (w 0x47e08f85a88383 0x43208ec11d0b51 0x444210410d8222 0x44608881c487ff) (w 0xf520e2c46b0581 0x432160c25b01e2 0x7d4160416182c2 0x72c0e1867e8827))) (q (q (w 0x7e43a78074882f 0x6e625981b880eb 0xfb41fb810d04ed 0x4363e484550946) (w 0x20604084650a61 0x4ba102c3fb0409 0x166a0bfc18702fe 0x11140c041878ace)) (q (w 0x39400680108303 0xd84129401185fa 0xd8603d849681cb 0xa6014802d0165) (w 0x8dc1e380f30235 0x67407881b681e7 0xfb620e84d08237 0x10ba093c1d3024d)))) (q (q (q (w 0x7e410241d385a6 0x4bc0758122840b 0x1252075c1070062 0x164c05284ef0cc2) (w 0x2430b874703f2 0x1d1c03a40098992 0xa1423f40758136 0x128c2ff40a588b6)) (q (w 0x9dc08482568837 0x12dc035825e84af 0x16fc416860880d7 0x107e1c8858484bf) (w 0x1ffa210c4890e89 0x23c31085c5039e 0x30e06185fe888b 0x10861728421059d))) (q (q (w 0x11960fa80f107a5 0x13241c982e31015 0x103e207857888ff 0x11543a4867902b5) (w 0x87606e821c82b7 0x118c09780ed0d41 0x147c24984ef04a6 0x124e1e3851d0b76)) (q (w 0x10420c4c0dd0311 0x3de21e80f70432 0x13ac0fb81b50a31 0x17c23f82e3051e) (w 0xe4c26482d7063a 0x7de085811e836b 0x13ac17a82f701c9 0x18ec0e7814a81cb))))) (q (q (q (q (w 0x10c41e9820f003e 0x172404781f501da 0x15e0838056803f 0x20ba075c0eb023d) (w 0x131c08683f70072 0x1f24251845507b2 0x10dc23e40ed8726 0x3b41188253056e)) (q (w 0x136436b825281db 0xc7406d810784c2 0x41e18e8106821b 0x123416881cd0b05) (w 0xe64129414b8bf6 0x12c2ce41cd89b2 0x172a025c5c90112 0x222a10cc5c9014e))) (q (q (w 0x3c408e42318266 0x1fdc3c7831084c3 0x132428e851f094a 0x60427b8788851f) (w 0xdc41741818f36 0xe4c38e80c9094a 0x164c12940c98992 0x20b40a442b78f9e)) (q (w 0xbde0ab883a85eb 0xcac0fc83a7051d 0xae42ea4311899a 0x1082195c0910573) (w 0xd7406780af0302 0x1674044804d09aa 0x87415c85cf0ba2 0x2be2fe832b07f6)))) (q (q (q (w 0x73c27e81f9104d 0x2be05783108303 0x2bc1c9801f0b81 0x794102401f8622) (w 0x170400f8191040b 0x17241888393015e 0x7c04f85ca803f 0x12a4174401f8b92)) (q (w 0x96c1e983d1041e 0x83c2de409f8846 0x9b412940af8d3e 0xccc2be84b5068e) (w 0x27e0e7809e8573 0x862174c3a104a5 0xab41f743118f4e 0xe4c3e484a302b6))) (q (q (w 0x1c9c2ea432b85f2 0xe741b743478122 0x12d4392881504da 0xd1c18841c98392) (w 0x6c2136c01f04c6 0xf5401182690342 0x8dc078825b07a2 0x9b4011c3fb078e)) (q (w 0x7e00f8263003e 0x131c23485c305e9 0x7c2e441a18726 0x6fc11b8492803f) (w 0x1740be816a84c7 0x176231810903fa 0x1120b5c2691005 0x8a434340458202))))))) (q (q (q (q (q (q (w 0x6c39385ca82fb 0x6c04885d48037 0x14ac33a854c8037 0x175400d82b883fb) (w 0x196a0e4c5d50392 0x216a0e4c1c901a2 0x1732136c7670dc2 0x1c8406441c98392)) (q (w 0x22402880b30136 0x3260e4801f0a1e 0x96c3908473050d 0x73c16480cf078e) (w 0x175423d86b90eb6 0x684264850f0112 0x7c0e4801b0192 0x3260cd81aa8037))) (q (q (w 0x174400d80db0391 0x174400f83cf0b96 0x1f42f7401b8b92 0x36e354801e80fb) (w 0x172c06d836d0bd5 0x12a06dc01b0c32 0x1d540c080d10326 0x132400d801f0a1e)) (q (w 0x213401e81608097 0x13f409d84f8807b 0x6c12f85d482c3 0xd3c02540918122) (w 0x29c2e585cd01b6 0x3b2025c01f081a 0x36e094845505f2 0x7e00f80510679)))) (q (q (q (w 0x143c2e087210311 0xe4c048801f0b3a 0x6c02580710b96 0xe4c06d85c0803f) (w 0xbe420782528097 0x7c2e4407188aa 0x1c040258632803f 0x14c02a800a8097)) (q (w 0x16fc394816680a7 0xc6a02ac4c90f0a 0x119a048c8610072 0x36e0c2817b03f2) (w 0x8e4430803304c1 0x244017826081db 0xa5a048c0ed0636 0x5b40c78841058a))) (q (q (w 0xe401a802f04c2 0xb5c26482330636 0xbe1fd85fd003e 0x1342d180d700c9) (w 0xdc11c82470066 0x17f42f582a7043e 0xc6c04d87c28067 0x7c16b85eb0066)) (q (w 0xce26480db0e3e 0xcc01ac64b0b99 0xde33d85e88067 0x19da019c71f0066) (w 0x344140864f0586 0x9c428782fd0bd6 0xdc01a80330afa 0xa3a019c0330afa))))) (q (q (q (q (w 0x143c019831d0e42 0x24c08d4033803e 0x741eb40378966 0x594237811d0846) (w 0x12fc2cb85230882 0x25407781b104de 0x24418d80a30016 0x132426680db01da)) (q (w 0x7c25985fd05ae 0x19ca00ec1f907f6 0x12cc10f84eb0eba 0x9bc31885968073) (w 0x2c04a80ef09c6 0xdc401c831b0146 0x1324153801d005e 0xae40da85fd05ae))) (q (q (w 0xbe019801f07f6 0x7415584c30b3d 0x7600f83fb036a 0x139c1b881550015) (w 0x13240178037003a 0xfec15c81b505ae 0x89a00ec01f0066 0xe240c780d70196)) (q (w 0x193432f85a104ea 0x7e406880d31102 0xbf400e85e90be6 0xfec15c81b50a1e) (w 0x175200ec033003e 0x7c00e806b006a 0x7c079819e805f 0x7c017801d063a)))) (q (q (q (w 0xce2178244805f 0xde0b6803f0239 0xd543a888850711 0x193c1db832f067e) (w 0x143c17e84eb01a2 0xbc153801f0966 0x7c16b801d046a 0x165c10140398992)) (q (w 0xfec0c780d700ba 0xaac0b1403f83f2 0xe42cf804d019e 0xfc00f82d70992) (w 0x17ca01cc01d005e 0xe42d085e901a6 0x7c00e806b007e 0x157c0724039805e))) (q (q (w 0x12cc16b831d05c6 0x2c08583f2807f 0x8342768601033a 0x3c41e382ad07aa) (w 0xfc01c83f901e6 0x132400e802f0966 0x1f0a00ec01f05ae 0x7c287800900ea)) (q (w 0x147426d86410013 0x132400f805503f2 0x1c42017c5cd003a 0x742648191040a) (w 0x7d4052402f805e 0x116c28c84ef02fe 0x132418e82d708fe 0xe413b832a8073)))))) (q (q (q (q (q (w 0x7600f801d005e 0xbe2ea857d0e3d 0x2ac03f833f03f9 0xc6c04d83c90166) (w 0x5cc2a181ed0976 0x5f41538051043e 0xb5c2e885cf0d12 0x7420684c9003e)) (q (w 0xa42017c02f0b9a 0x3442a140398976 0x103416b84c9054e 0x17ca01fc01d003e) (w 0x7c017803f00d6 0xfc03585ea807f 0xbe01a801f005e 0x7c01780550011))) (q (q (w 0x1752004c5cd0c96 0x18942e8402f8e4a 0x14fc074403f805e 0x64c069859c80ab) (w 0x24264871103ca 0x262e6803f005e 0x2ca017c5410005 0x9cc028820f06c2)) (q (w 0x87c267809b003a 0x7c264800900be 0x1db43274009874e 0xfe1a885e0803b) (w 0x14f421781370809 0x1212007c00f0ede 0x1761da829b0482 0x8ec17e800f035d)))) (q (q (q (w 0x3e02e808f016e 0xfc167829b076d 0x124021823b001e 0x17240048087016e) (w 0xfe15a8252801f 0x3a02ec5a70a19 0x8dc1e8400f81a2 0xcfc039815c80bf)) (q (w 0x1ae25783ec80cb 0x12aa039c25107dd 0xe4c1dc8285011a 0x1d61908005071a) (w 0x1d41dc858500e5 0x94a039c3210726 0x1d61fa8125083e 0x13a2048c0d50fc1))) (q (q (w 0x70c26b40a3898a 0xd6a055c1cb014b 0xe0a032c5cd00ca 0x70c03540cb8386) (w 0x34e00b821480d7 0x2ea032c0650ba5 0x199205dc38b0722 0x131403540db8426)) (q (w 0xe54046820081cb 0xc8425686b3004a 0xc843e34025800a 0xe5403285d3067e) (w 0x21c056406580ca 0xda405d8074811b 0x3f401b4075863a 0x2b607285d2806f))))) (q (q (q (q (w 0x173a074c86b0bb5 0x53c08a40ed800a 0x4041f240ef81fe 0x40604787f281ff) (w 0xc84056851b0b99 0x1314065410b8ba6 0xb92065c10b0ba6 0x1e642e480c50a96)) (q (w 0x3a404784c5054e 0x13143458316818b 0xdd43f685b081d3 0x2cc03d80390762) (w 0xa9c02880e90136 0x19406585d1018a 0x232032c10b0ba6 0x1f941d6809b019a))) (q (q (w 0xe442d980ba811b 0x94402885d3011a 0x32c2e980650b9a 0x93c149859c811b) (w 0x174c0288025105a 0x42c03280cb0b9a 0x9410b85d4804b 0x43c0914025811a)) (q (w 0x10640124065823e 0x4042e4408d8ba6 0x174c056808d0a42 0x23418785cc811b) (w 0xca012c0250ba6 0x149c283819701a6 0xce1af856f0ac6 0x141a046c0870f41)))) (q (q (q (w 0x23604687ad01c6 0x2b61a5835f0496 0x160c045812703dd 0x15542ad86050376) (w 0x31617f80b28177 0xe040dd86050615 0xf1c25d805e8197 0x82c0bd870880bf)) (q (w 0x7c441240e3840e 0x10fa074c1b30866 0x40609183d1030a 0x174401286510b95) (w 0x1ada085c5d701a2 0x38e0e180e30b6a 0x100a085c10b0b99 0x42c06880870eb6))) (q (q (w 0x1cba085c5cd0ba6 0x172a087c42b02de 0xd9c0e6411b804a 0x136415983bf0782) (w 0x167430d85c90646 0x46c1d581170172 0x1f52085c10b0ba6 0x175c390862b02d2)) (q (w 0x1c0c0948064824b 0x35c07141298ab2 0x38c048859c81c7 0x21c2e985d50b9a) (w 0x18541b4815081c7 0x72c07185d50b92 0x2202071c5d30216 0x105c24d85cd00c6)))))))))) (q (q (q (q (q (w 0x942e9810b0236 0xc8c2e4406381c6 0x18c08585d30156 0x72c002812880c7) (w 0x9416f80ab064a 0x42c0c885d30386 0x106c3e5402580c6 0x52422d872880c7)) (q (w 0x1e1426084b1107a 0x38e07685d28157 0x344043875b0049 0x4a619183a281db) (w 0x2e409486810b91 0x42c01285cd00a2 0x33409440b98ba6 0x27420a85fa8253))) (q (q (w 0x23c2b88147111a 0x2e409485c90596 0x9408580e30b9a 0x2e607685d30236) (w 0x1b1c15b84a30a51 0x13040a3820f0e42 0x3b407185cd0bae 0x2e408d810b0ba6)) (q (w 0x1eb40c34025804a 0x38e0ab83e28173 0x1c1424e82eb09ad 0x2ac1d482e881db) (w 0x193400e40ab8f0a 0x42e0998742803b 0x2cc12380290141 0x65c31c842f06fa)))) (q (q (q (w 0x28629b82a7034a 0x166406a8177053d 0x28403f842f0aee 0x154c31a827b0ad6) (w 0x153c2a8852f0616 0x442ea40a18a9a 0xb5208dc0250023 0x14ec1e2848f0662)) (q (w 0x694009807f01ce 0x13940ca850d0346 0x1442009c2a70142 0x2ea03fc44906fe) (w 0x219c08d886d06a6 0x139403f801306fa 0x1662009c2a70142 0x137400380430cb2))) (q (q (w 0x57c1bc837f090e 0x4c22583e90776 0x2152003c2a7004a 0x1e15380071092) (w 0x4e2a780d10039 0x7602480170b31 0xa60218029048d 0x1c11881d10025)) (q (w 0x8ba03fc44b054e 0x39c12e853b0ad2 0x121c0d3801d0856 0xfa41dd837906fe) (w 0xa9c118811b0026 0x76012842902be 0x137438783bb0615 0x8c403f8429003a))))) (q (q (q (q (w 0x174404382a7000e 0x58a003c0250f4e 0x175a00ec79106ea 0x10c1234007800e) (w 0x1184050407f8452 0x1fc221887f05b6 0x1fe0128401054e 0x21fc03f84290025)) (q (w 0x1004153844305b6 0x1c2eb85d1004a 0x7a41b140078b9a 0x1a009c6b703c2) (w 0x30404140078a36 0xfa406d84f30006 0x21c05986830052 0xa6012840d00a2))) (q (q (w 0x1fe04386bd10d1 0x21da003c0070b99 0xd2c336830b02de 0x21c1f58693024e) (w 0x14426e824904ca 0x14ca041c025081a 0xa92050c16f10ee 0x1c2ea80250012)) (q (w 0x9400485ca800f 0x1e01a800681b7 0x46e110829d0a59 0x181a056c0ad07d5) (w 0x173a094c2250e36 0xb642ce41338996 0x83c3d84137863a 0x17540a4c831026e)))) (q (q (q (w 0x53e0038025080e 0x546284843b03e1 0x23c0d781cf0412 0x1f842ce80dd031e) (w 0x2dc0218315011e 0x175400385c9011e 0xa241294155829e 0xf1c11b80770c8e)) (q (w 0xcfc0eb4157896a 0x94c1388391077a 0x55c10d80770872 0x173c25a83c7046e) (w 0x4cc06685c9011e 0x53c0aa80070baa 0x4c2ce40778b96 0x13340998111009e))) (q (w 0x1de03b85cb004a 0x14b401482790699 0x23c3ad807f0422 0x43c3114029804a) (w 0x3341a48538819b 0xa414e834d00ba 0x101c341807f0422 0xa6012808f0eb6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,387322213545590788),(2,2040039),(3,16107962421),(4,17114521721),(6,139102516093015),(7,7933054781343073214504),(8,558512881093238837),(9,16980050065),(12,995409879542931508),(13,140203840405625),(14,4990005140187646527237740166258696),(15,17114497145),(16,1085491220154384529),(17,1080990918389432360),(18,983093),(19,314470925711986945946055606292),(20,314474250848291196836084359209),(23,3173015638657240023044),(25,309516445324154816944486793269),(26,15033409589),(27,6789140436404723310601),(28,972895731307413637),(29,9076798002144061571207),(30,1148550411634335785),(31,1085487370991141009),(32,47831507533831),(34,544992182982221831),(35,2751725573),(37,140203907670241),(39,1107952036370259985),(41,80274080735272),(42,1819482839713095684),(43,6457112606110146134056),(44,62871669612198455084646532),(47,1062976519947976744),(48,132506655056079),(49,1139543212446941348),(50,70126183868681498664402984),(51,38387933104204405648506956),(52,8523849825),(53,16712122408),(56,1148550411634614478),(57,1148554809278431447),(58,1139543211977138389),(59,76473413086289158931660853),(60,9076811516241478590614),(62,1787976883573620757),(63,46733808017441),(64,1824008432324231172),(65,572025879736524841),(66,27179261958),(70,1842040972910174249),(72,6509723665),(73,117107988783156),(74,117107988668468),(75,9335065929424986849333),(76,572019281996038231),(79,70123748560647611488903220),(80,38387896287282397079478280),(81,136905372664023),(82,136904768684072),(83,66527433515093),(85,1148557009912471765),(86,562997787412045865),(87,8560027909265772159036),(92,31435281421790037154004996),(93,314474552378742804643937091637),(97,1139543212446679204),(98,427889798120898568),(99,1639371844329447468),(100,74357940935341591244529716),(101,4686035994709265432620),(105,1459212463857246245),(109,17113464885),(113,4095645615356193062959),(114,16711868456),(116,9335151512112028156064),(117,574460400068223070638363279400),(118,9335174030110970519736),(119,4685941425711475925000),(120,11073388584),(121,127007888285736),(122,11611185204),(123,138002468020357),(124,8560307180824805031988),(125,9076838533990616522902),(127,4058752127206894673927),(128,41875631369449485897420702778634862632),(129,468430991934496847),(131,1085491219684565152),(132,127005338427432),(133,508967238012215341),(134,132506252402901),(139,434193),(140,9335137996364336988305),(141,544997683157917737),(142,6789194543930004275240),(143,8560118009300832780328),(144,314474553079719074496963362862),(145,8560118009300698333224),(146,1080990369506836606),(147,68723436593172),(148,9408695218702589288470),(150,609131789255712054971575115808),(152,29140346839060),(153,16577650790),(154,279807698175818431620207411216),(155,1139534415213010960),(156,38387859393793699971702821),(158,136904298913844),(159,140204444549172),(161,959370085729984564),(162,53332622876704),(163,56630687858729),(164,9335065929424986579048),(165,31133308234818612279812137),(166,558512880690389039),(168,139102986428604),(169,38388006967750691788636218),(172,68726724984883),(173,9408970013605063614672),(176,68727664771117),(181,1135039063399112893),(184,37783433336910249849921544),(186,572025873629356040),(188,4132331908230449299472),(189,11879702568),(193,16980517041),(196,1013414381374021684),(197,33854018585813373099032620),(198,9335137996364538290321),(200,16174686248),(204,68726724984891),(206,12013690932),(214,103916265185332),(215,387342556859727892),(216,846777896022474804),(219,9002839868169239298100),(220,7859159749997756579892),(221,69827377741886),(222,1139547610023633084),(223,1148544913673674942),(224,136901613223976),(226,9150684000998402629649),(233,218259971039241),(238,68725986926624),(239,12685107252),(241,626470506219318860588716105780),(243,139103321915444),(245,7637366424414273732628),(248,1564844),(249,17114325164),(250,16175145000),(251,70126220762169645412180008),(253,9408920463559774961814),(262,119861063303365),(268,117661972242536),(270,1148541612386820148),(277,572025879065714767),(278,495453140528324615),(283,15638257704),(286,572025879132741702),(289,2271887396154698909608893827563536),(294,1085494518420775117),(296,136904298946775),(299,9076883578784056729640),(301,2007092),(305,77078097838972098867347496),(306,563017031214342189),(307,1139543211104305204),(309,132506654711860),(310,9003029011654389751893),(313,66525151658025),(315,132506789404712),(318,138552692973661),(321,69826572378191),(325,572019281996005463),(326,117106310848599),(327,9408875427566454497470),(329,3556909064),(330,3394583758415394603048),(332,557140121178445540904789155860),(338,16980295801),(343,33853465129440271045066768),(351,1080987069898653895),(352,1044959371517657128),(355,222105442885678),(361,6912925715),(365,4685981958661636489263),(366,1108007568621101203),(368,10847153946333620658216),(374,70125704383946569150660660),(376,42374254151908691105825228902404653268),(377,1139547610023633044),(379,4095438417333848432646),(381,180241),(384,563009333156831302),(386,257522357292554423749882986500),(387,3320805789321354616864),(388,4132561614353581309996),(389,34638508965932),(390,1044952223887433780),(391,136905372737751),(393,999917878961578119),(394,9335065932714930765830),(396,15053106167432971141196),(403,9113736524086650372148),(404,16980295892),(409,16980090932),(410,139101375815732),(411,105785695184723516353790014),(412,16711622708),(413,572019281996030039),(414,5704392712),(416,468412297619251205),(418,69825498669088),(422,29017724939481407440912404),(428,68727060734029),(429,14227873885),(437,72846488431829686724542526),(443,29319956398884815936610308),(445,53332153065504),(451,4649011904371877331020),(463,101167016550452),(466,118761685901447),(485,140204713099489),(486,8855473039376483336224),(495,495453140528414807),(496,468430992672546863),(499,136905708339252),(501,8389361717),(504,140204444623032),(509,12415565864),(510,584376011005927966967048994868),(511,1117024664621465641),(516,136903627571296),(521,1085491768163991592),(526,16712015912),(532,69826370838587),(535,26642366473),(538,69825901322327),(546,1139543211640528949),(547,69827377619015),(552,139104396042404),(553,2555860942180439221039074365521938),(555,3542202753600629358668),(556,72846303883324159557943441),(558,140203907596463),(562,1085497265722130472),(568,4686036006805437251688),(570,1148550411634524366),(571,468427693399597064),(572,38387970114800438842490927),(584,1139547610023633080),(588,139104060145843),(591,14228004961),(597,9408965514404019552462),(606,1022420481855488052),(609,12349218868),(618,8389304380),(624,1148550408479965236),(632,69827377242133),(633,18135842856281025699545094),(637,1139543212379840724),(641,1085491220020134033),(644,139104060407996),(646,46733271195701),(653,6509994025),(658,213856219611140),(659,8389042226),(662,66525822763049),(675,3350823),(676,213861052039244),(679,222105241501740),(686,38388006882170751916015677),(690,3318085),(693,222657145061452),(694,468430990793498671),(695,217709342736460),(697,3318111),(701,88255421988844984502124548),(703,66523675041828),(704,1787976885586771972),(710,53332622827552),(711,8389402704),(712,8322490455),(715,12685000756),(717,11953958580309222031364),(722,959370087072161844),(726,1112492474402897972),(731,38388006891177951707627582),(732,572025879132758024),(755,9371959417022582866041),(763,797216307405529191),(767,1139543212446990500),(770,69827377741871),(771,56631157776406),(776,572025878663061551),(777,15436030057),(781,712789),(782,132506252427473),(785,3320765255823988736044),(788,563017030140936269),(790,76473561092629649805279377),(791,1148557009912398008),(798,1148554810553467064),(802,69827377725500),(805,8389402677),(806,6510190624),(807,62128917299232),(809,62125628530726),(810,33854018585810625662386222),(814,3320792278522472734724),(817,1099005867595432045),(821,69827377856604),(827,62128917282848),(836,62128917102633),(838,136903627808952),(841,69827377856565),(842,37783433372964888345427988),(843,490925348289355796),(844,572025875709927444),(846,68725651431484),(852,6510256169),(855,4058752127208035762198),(861,572024230469492830),(868,8389304402),(871,38387490413869084560539692),(872,508963389251969065),(873,69827377872990),(881,139105000104124),(882,9076843046387410083975),(883,572025879736934494),(888,1085494518219325606),(891,56630687973398),(892,136905372663992),(893,495453140528324646),(897,123707407597740),(899,1139534415213011092),(900,16980091054),(903,69827377872958),(912,1564798),(921,2751725590),(924,8389361723),(926,69827176046639),(930,468430992672219143),(933,28715419661567706661961732),(937,572024229395554336),(941,2751725588),(945,68725584339004),(948,132503903371409),(949,139104395690171),(950,1824027674583752780),(974,572019281996005438),(979,16107118697),(986,563003285842878496),(992,3557031958),(994,16912146517),(996,1148555360108077278),(1005,139103053717710),(1006,2140029502325107499012),(1008,2147647505),(1019,1130525566757953671),(1020,572025879736934462),(1022,91818885718148),(1025,1135039063399170237),(1032,9187523506980572004536),(1039,572025879535558743),(1046,139103322218702),(1049,999917878961823879),(1051,1819479540909793286),(1053,2140029502325107515398),(1055,1139534964834541732),(1071,57177826205732),(1073,69827377856572),(1079,572024229798355023),(1081,4685981958660092977200),(1082,57179973910569),(1084,68726725271643),(1088,8389402718),(1094,47831507435527),(1095,508963938873499696),(1099,88859885123832280323784710),(1104,1099010816069132484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598534,get4 s2598534 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598534 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1e202ec0770ba9 0x223c22b4077872a 0x54c18586d30e7a 0x49c212834b0b6e) (w 0x1374043869307d6 0x9420384dd04ca 0x17400383ab00f3 0x1b404b405d8bae)) (q (w 0x10c02485d50006 0xe04387c1016e 0x1e72036c7070ba9 0x11e414e82a300ce) (w 0x19e20382db029a 0x4d441d823f07c9 0x6bc3f0844303a2 0x9405b8043080e))) (q (q (w 0x172404781af0216 0x101c1d580670006 0x6a2001c443004a 0x25e01281310272) (w 0x172a05bc10b010e 0xe02e80070006 0x6a2066c1370ba9 0x4d2087c50d0fba)) (q (w 0x3042148295053a 0x172403f8213021e 0x110c2038117019a 0x19e01283ab00ce) (w 0x1ec047806d0b91 0x9420380b700ce 0x17400385cb0886 0x42c04b40038006)))) (q (q (q (w 0xe00185d680bb 0xeac00180790bad 0x8a407f4003800e 0x33401485c880cf) (w 0xa62e583ab022e 0x175a02ec44300b9 0xa600180070052 0xc01480830bad)) (q (w 0x94008800381b6 0x179c00685f88053 0x10a4185406d85fa 0x120c0d284790a26) (w 0x110c04c805d0916 0x1c1d5802900da 0xa60128003080e 0x2ec019842f0189))) (q (q (w 0x69421281970ade 0x101c053864510c6 0x32c0ed80250506 0xce2eb81270d32) (w 0x176012811b0159 0xa600180330051 0x19742b785810489 0xa604380288067)) (q (w 0xa4012828d0035 0x45c2ce401b8006 0xe6c0fc826280db 0x1c01485cf098e) (w 0x1fe02f85ce80f3 0x1e2041c1590349 0x6e001801b00ba 0x7e4092809b0251))))) (q (q (q (q (w 0xf6c2878025080e 0x1c01480030036 0x1e04d81248007 0x22c00dc0a90171) (w 0x6ec0c5870e8053 0xc2e8405d8616 0x188c2b6870e8007 0x10d411e86990d9e)) (q (w 0x49c11284010456 0x74c0194079804a 0x8f403c856f0116 0x894200822b086a) (w 0x632019c02505a6 0x3a40f88365007e 0xfe25b80d70ed2 0x7606a82a90039))) (q (q (w 0x1c240ff810908b1 0x64408c803f0026 0x3c048859d04ee 0x17542e78087004a) (w 0x4e00185cd0b96 0xc741b4850300d9 0x172427d844480f3 0x172c2ea85cf00f2)) (q (w 0x175a009c0030026 0x94a04bc5cb0012 0x4400940a9849a 0x87c3784013804a) (w 0x83c089827301fa 0x10b422888a101be 0x94028840d096a 0x4c00185cf0b96)))) (q (q (q (w 0x4601280110baa 0x49c02e4013806a 0xcfc01040358d32 0xdd40ed806d0c8a) (w 0x4c04380350c0a 0x46008800308d6 0x9200ec04d0039 0x12c2eb4035812e)) (q (w 0x4400180130b9e 0x6bc0e7803e8023 0x1204068859d0576 0x17540fa8191085a) (w 0x862009c0870122 0x10040018013001e 0x30a007c0250022 0x3c2e6401383ea))) (q (q (w 0xcfc0f5882c801f 0x1e42e4808f088a 0x3c2e585d50006 0xfe2e6864b001f) (w 0x21e4211861d06d5 0x15cc2268385065a 0xc2c2a7870f0376 0x149a025c3ab09ba)) (q (w 0x113c38783e10916 0x100434c81270096 0xfc0438191004a 0xd400780110006) (w 0x9414685c8801f 0x10040538033006b 0xa942ea4033804a 0x1594021859a807f)))))) (q (q (q (q (q (w 0x10e29d853f0a4a 0xf8c37b802b05ed 0x69c245848d07be 0x94112840101ce) (w 0x100405380348057 0xbdc1f14035804a 0x69c0ec848b07be 0x12412280170352)) (q (w 0x49c11284010002 0x1a5c0414001804a 0x4021802b03b2 0x10040538225024e) (w 0x601a802505a6 0xb4413f80e308a5 0x181c37b86af0912 0x9416982250802))) (q (q (w 0x4045801b002f 0x29c112846b0066 0xc00780250802 0x4c442f40018022) (w 0xf7419b400f81c2 0x5e41858573022a 0x146c08b81d1058e 0x3c11484f30446)) (q (w 0x94200805101de 0x69424587448057 0x204069403389e6 0x15942bf80450682) (w 0x74416380c102f2 0x3c019875b022e 0x95420080510166 0x3bc01282730a5a)))) (q (q (q (w 0x94015840100a2 0xc012846b012e 0xae04380010022 0x10d41be8293055d) (w 0x9540a5805108d6 0x10042968103028e 0x162a019c025044a 0x164418080c7011a)) (q (w 0xe1c007802508d6 0x9540a5875b075e 0x10042968103028e 0xa40128033044a) (w 0x8940538033002e 0x4420080010056 0x6001846b004a 0xd143b6858d0ad5))) (q (q (w 0xf40df40038c9a 0x242fa400f88ea 0xd4c18c40098bca 0x5e1c383028023) (w 0xac41cb815b0f91 0x4064402580e2 0x95c209820d025e 0x132c1e3826b00c2)) (q (w 0x6a014c00104b6 0x1d6c11280b5002a 0x2a00ac051028e 0x200c08085a50dca) (w 0x17c07982c104d2 0x96c26583c7046e 0x6e00083fb01e2 0xaf401080190ed1))))) (q (q (q (q (w 0x142c17781b88033 0x128c25483330002 0x10b423281f50bfe 0x86000825b01e2) (w 0x1641ba82bf0635 0x16c32780530136 0x1674058800b01ae 0x7403d809501a2)) (q (w 0x12f42d681b1107e 0xccc1fd85cd0286 0x842e887a70292 0x407885d505ae) (w 0xad42ce4021807e 0x3d4097845f08fa 0x128c3ed801d07fa 0x1b8c24c85090936))) (q (q (w 0xb5c0c183330ed6 0x10342ea8001085a 0xbc2bd401d8042 0x1d6c399853f00de) (w 0x3406880470006 0xe000840d00a2 0x19dc01682790e95 0x19343ad87330c9e)) (q (w 0x2434480d1008e 0x1754006801d0006 0x1d42e640038042 0x1742004c5d50006) (w 0x103400185cd0292 0xfc00485d50042 0x26068812c8007 0x174a006c0950071)))) (q (q (q (w 0x132c07d40038006 0xc19c868c803b 0x7d403140218002 0x6f2015c00101e2) (w 0x41798491035a 0xdf414585d0805b 0xbe1be80d1079a 0x420c833901d9)) (q (w 0x1734002802e8067 0xb401085cb0066 0x175a017c5d50006 0x18bc2eb40338156) (w 0xd600081c1083a 0xcc01a86d10ba1 0x842e585d5005e 0x175401685cd0006))) (q (q (w 0xc00285cf0006 0x48c06e80568007 0x41c186811f00ca 0x3c401481f50322) (w 0x2a2010c00107f6 0xf52014c399071e 0x96c11b805f02d6 0x4078800309ea)) (q (w 0x4740bd8596805b 0xec18988330b5a 0x24c0db402f8002 0x8f41214033833a) (w 0x36000800c806b 0x4ac0a083fb01d5 0x9a40a1843f01f2 0x8dc02f802d0582))))))) (q (q (q (q (q (q (w 0x3c400184f5078e 0xca016c00108d6 0x96418440338002 0x10941af866a8073) (w 0xf623688748077 0xb8201fc0010439 0xd0c2a386550802 0xecc1bd86110022)) (q (w 0x13741be881f0c52 0xc03480968023 0x193c00840438b9a 0x35c270401186fa) (w 0xfec2e8859d0bae 0x34433b82a90022 0xc02183570b1e 0x1cca008c0010b9a))) (q (q (w 0x2204150804706ee 0x14423b858f01a2 0x17340088043081a 0x842e840118006) (w 0xdd401740218b96 0xcc2e7800b0d76 0x8423583fb0036 0x137407884f504b6)) (q (w 0x172c18e800d05ae 0x404b80030022 0xc34018800a801b 0xcc00dc123023e) (w 0x96c0fa83fb0322 0x1bea010c00101e2 0x15ac2b6822d106e 0x10d411287f90886)))) (q (q (q (w 0xa0c01d802d0b9e 0x8600180210ba2 0x48c08f830d0ff9 0x7d41fd8191007e) (w 0x401085d701e2 0x1c17d859c805f 0x174401683fb007e 0x401085d7005e)) (q (w 0xfec0c881f6800f 0x218c0e781430016 0x3cc01284230bae 0x10043d3861300fe) (w 0x3c4006800707f2 0x1e00080110006 0xc2a006c10d0b95 0x115c213834b0e72))) (q (q (w 0x1fe422186bb08e2 0x2ca010c03b09ba 0x4cc03b809b02ea 0x342e880a10042) (w 0x137420680510b72 0xeac00180970b96 0xd2006c0070022 0x541128435019e)) (q (w 0xc12010c0510b72 0x10404e808500aa 0xbec0b8875b008e 0x960008051019e) (w 0x7c401280190b39 0x842e7826b0052 0xc1d582df09ba 0x1da200cc00108d6))))) (q (q (q (q (w 0x33c2ce87210b2e 0xe6c22e85cf002a 0xb7c00c85d7001e 0x198a007c00105fa) (w 0xffc10784710786 0xf6c0a384430132 0x1d6a00ac00104b6 0x34c01e401980fa)) (q (w 0x223408288970ca6 0x7540cc801909e2 0x15bc09085450ac2 0xec08d856b0a92) (w 0x6602884dd0142 0x6ec39c81610615 0x5400c83810696 0x14416f84dd0142))) (q (q (w 0x34008800f0ba2 0x5a00ac003000e 0x13fc34e84df084a 0x2d405e80bf09fa) (w 0x6240fd809b0166 0x542eb87210736 0x71408d859d01ae 0x96c028800f0ba2)) (q (w 0x3400380110756 0x1c20680010006 0x7d40c8801a800f 0x412d80f10066) (w 0x1ed40ee8306801b 0x3e26e80d110de 0x28a003c0070ba5 0x462e58007063e)))) (q (q (q (w 0x77c2cb817b01d5 0xc3400580a505da 0x3c40e0841d0066 0x56000800704b6) (w 0x174419c80090811 0x1c16b831f098a 0x172c00080150022 0xfc400785d68013)) (q (w 0x142e78003001a 0x400480070672 0x1304344806a8007 0x1744112833b0bae) (w 0x142e780090006 0x17dc3814003800e 0x134c250839f0986 0x1be431e85d10bae))) (q (q (w 0xce400185cd0646 0x1c002825b0b9e 0x27c33540038002 0xe2003c001015e) (w 0x1d4c1d983b706f2 0x1914335813b01a2 0x11ac2ea827d09ba 0x26001801f0bae)) (q (w 0x2413386a901e1 0x2600080030b92 0x22406880270289 0x17242eb85d106b6) (w 0x174c001801f0012 0xf9c26288108013 0xc20c80010672 0xf9a006c0090756)))))) (q (q (q (q (q (w 0xc078841d064e 0x2600080090672 0x176c00480890eb5 0x26068800d0006) (w 0xe9c1d287f70955 0x24001849e801b 0x3e000825a8013 0xcca008c00101e9)) (q (w 0x425e40158002 0x66000813e802f 0x79a00dc0010279 0x413340218002) (w 0x9e00081e2804b 0xcd2014c00101e1 0x41fd402d8002 0x60008022805f))) (q (q (w 0x9a011c35d0d29 0xac009882d0562 0x1a009c1f50052 0x7d400985d506ba) (w 0x174400185c90052 0x1672003c0090b9a 0x4419e81f10ed2 0x1754012801500a2)) (q (w 0x462e880030b92 0x10342dc80890045 0x1c00884dd00a2 0xc2e4830f0ba6) (w 0x1e00485cd0ba2 0x1c19487c50b95 0x62003c0030b92 0x175c00f85d30832)))) (q (q (q (w 0x1e00185d1000e 0x83c19f802d0c59 0x5400782e705ca 0x73c00b401181ae) (w 0x4e007876304da 0x71200bc29d10e5 0x2a00cc40b001e 0x7cc178837301ee)) (q (w 0x5c01b83e48017 0x110c22b84470b72 0x173c37383590026 0xbc01080010baa) (w 0x3942e980970f4e 0x1724003846b0052 0xbf400485cd0006 0xc540a8862c8003))) (q (q (w 0x172400780150112 0x242e680d90006 0xc2c0e38762801f 0x11c421385b908ae) (w 0x17543fc86e706b2 0x19c077859d001e 0x2417e84cd0032 0x14420580030b92)) (q (w 0x3e00384430002 0x1734007801b0ba5 0x34005400f8012 0x94403982dd051e) (w 0x13241e585d30642 0xe5400785d7012e 0x1c235800307b6 0x2e17e80090b9a))))) (q (q (w 0x87c416829904e5 0x26c164831b003a 0x102c04480b30022 0x4cc027859d00a2) (w 0x174c00185c9000e 0x400585cf000a 0x3600485cd072a 0x1b241a682cd0ab9)) (q (w 0x16e41ac808909aa 0x174c04b800d0baa 0x14400585cf000a 0x1c17e80010816) (w 0x600480030b92 0x42e4861b0b95 0x6 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h44 h58 h59 h64 h76 h78 h79 h91 h96 h100 h114 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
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
  have u14 := (R (R (R Z3945 u27 27) u78 78) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u36 := (R (R (R Z4053 u27 27) u91 91) u100 100)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2598534 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 Z1644 96),(R u36 Z2655 36),(R u1 Z3 1)⟩,⟨(R u12 Z463 12),(R u37 Z1974 37),(R Z2911 u128 128),(R u12 Z463 12)⟩,⟨Z946,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3204,Z946⟩,⟨(R u96 Z1216 96),Z2394,Z3765,(R u96 Z1216 96)⟩⟩,⟨⟨(R u65 Z69 65),(R u36 Z1770 36),(R Z2698 u100 100),(R u65 Z69 65)⟩,⟨(R (R Z538 u15 15) u27 27),(R u36 Z2022 36),(R u121 Z2938 121),(R (R Z538 u15 15) u27 27)⟩,⟨Z1038,Z2255,(R Z3262 u128 128),Z1038⟩,⟨Z1288,(R u79 Z2424 79),Z3914,Z1288⟩⟩,⟨⟨(R u12 Z149 12),(R u36 Z1831 36),Z2806,(R u12 Z149 12)⟩,⟨(R u14 Z687 14),(R Z2059 u100 100),(R u121 Z3026 121),(R u14 Z687 14)⟩,⟨(R u85 Z1106 85),Z2330,Z3500,(R u85 Z1106 85)⟩,⟨Z1435,(R Z2487 u128 128),Z4046,Z1435⟩⟩,⟨⟨Z345,(R u101 Z1933 101),Z2849,Z345⟩,⟨Z894,Z2135,(R u57 Z3112 57),Z894⟩,⟨(R u85 Z1166 85),Z2356,Z3632,(R u85 Z1166 85)⟩,⟨(R u96 Z1530 96),(R (R Z2616 u59 59) u179 179),Z4123,(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u96 Z1656 96) u128 128),Z2665,(R u65 Z25 65)⟩,⟨(R u14 (R u12 Z472 12) 14),(R u101 Z1987 101),(R u57 Z2926 57),(R u14 (R u12 Z472 12) 14)⟩,⟨Z969,Z2198,(R Z3208 u128 128),Z969⟩,⟨(R u96 Z1222 96),(R Z2408 u15 15),Z3816,(R u96 Z1222 96)⟩⟩,⟨⟨(R u1 Z92 1),(R u36 Z1775 36),(R (R Z2776 u50 50) u53 53),(R u1 Z92 1)⟩,⟨(R u12 Z567 12),(R u36 Z2029 36),(R u121 Z2943 121),(R u12 Z567 12)⟩,⟨(R u85 Z1060 85),(R (R Z2274 u76 76) u100 100),Z3319,(R u85 Z1060 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2428 79),(R (R Z4018 u27 27) u91 91),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2814,(R u36 (R u12 Z156 12) 36)⟩,⟨(R u79 Z775 79),Z2064,(R u121 Z3037 121),(R u79 Z775 79)⟩,⟨(R u85 Z1111 85),(R u14 Z2336 14),Z3517,(R u85 Z1111 85)⟩,⟨(R u85 Z1475 85),(R u114 Z2579 114),(R (R Z4054 u27 27) u91 91),(R u85 Z1475 85)⟩⟩,⟨⟨Z403,(R u101 Z1937 101),(R Z2856 u117 117),Z403⟩,⟨(R (R Z908 u17 17) u50 50),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3137 121),(R (R Z908 u17 17) u50 50)⟩,⟨(R u85 Z1171 85),Z2367,Z3642,(R u85 Z1171 85)⟩,⟨(R u96 Z1541 96),Z2636,Z4137,(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u36 Z1723 36),(R u114 Z2675 114),(R u1 Z39 1)⟩,⟨(R u14 Z478 14),(R u101 Z1997 101),(R u121 Z2930 121),(R u14 Z478 14)⟩,⟨Z989,Z2217,(R (R (R Z3232 u59 59) u64 64) u191 191),Z989⟩,⟨(R u96 Z1226 96),Z2413,Z3823,(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z117 65),Z1808,(R u114 Z2792 114),(R u65 Z117 65)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z2045,(R u121 Z2975 121),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1077 21),(R u37 Z2281 37),Z3325,(R u21 Z1077 21)⟩,⟨Z1335,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4030,Z1335⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u101 Z1895 101),(R Z2829 u53 53),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u14 (R u12 Z790 12) 14),(R u57 Z2076 57),(R Z3100 u128 128),(R u14 (R u12 Z790 12) 14)⟩,⟨(R u21 Z1131 21),(R u14 Z2342 14),Z3525,(R u21 Z1131 21)⟩,⟨(R u14 Z1506 14),(R u114 Z2589 114),(R (R Z4061 u27 27) u91 91),(R u14 Z1506 14)⟩⟩,⟨⟨(R u1 Z420 1),Z1958,(R (R Z2881 u64 64) u184 184),(R u1 Z420 1)⟩,⟨(R u114 Z924 114),Z2164,(R u121 Z3150 121),(R u114 Z924 114)⟩,⟨Z1194,(R Z2379 u78 78),Z3666,Z1194⟩,⟨(R u96 (R u79 Z1582 79) 96),Z2643,Z4162,(R u96 (R u79 Z1582 79) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u114 Z1757 114),(R u114 Z2684 114),(R u65 Z62 65)⟩,⟨(R (R Z507 u76 76) u78 78),Z2011,(R u121 Z2934 121),(R (R Z507 u76 76) u78 78)⟩,⟨Z1017,Z2221,(R Z3258 u128 128),Z1017⟩,⟨(R (R Z1256 u17 17) u27 27),(R u79 Z2417 79),Z3868,(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1814 u97 97) u100 100),(R u114 Z2796 114),(R u65 Z128 65)⟩,⟨(R u79 Z656 79),Z2052,(R u121 Z2979 121),(R u79 Z656 79)⟩,⟨(R u21 Z1083 21),(R u101 Z2304 101),Z3427,(R u21 Z1083 21)⟩,⟨Z1339,(R Z2482 u128 128),(R (R Z4034 u27 27) u91 91),Z1339⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u37 Z1908 37),Z2839,(R (R Z298 u69 69) u78 78)⟩,⟨(R u79 Z812 79),(R u121 Z2096 121),(R Z3104 u128 128),(R u79 Z812 79)⟩,⟨(R u21 Z1144 21),Z2346,Z3609,(R u21 Z1144 21)⟩,⟨Z1518,(R u114 Z2593 114),Z4117,Z1518⟩⟩,⟨⟨Z455,(R u37 Z1969 37),(R Z2906 u128 128),Z455⟩,⟨(R u114 Z929 114),Z2168,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u114 Z929 114)⟩,⟨(R Z1206 u32 32),Z2385,Z3697,(R Z1206 u32 32)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z2647,Z4167,(R u96 (R u79 Z1589 79) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u96 Z1653 96),Z2656,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z469,(R Z1983 u167 167),(R u57 Z2923 57),Z469⟩,⟨(R (R Z957 u17 17) u27 27),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3205 u128 128),(R (R Z957 u17 17) u27 27)⟩,⟨(R u96 Z1217 96),Z2399,Z3769,(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z70 65),(R u36 Z1771 36),Z2753,(R u65 Z70 65)⟩,⟨(R u79 Z551 79),(R u36 Z2023 36),(R u121 Z2939 121),(R u79 Z551 79)⟩,⟨Z1041,Z2261,Z3263,Z1041⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2425,Z3916,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2811,(R u36 (R u12 Z150 12) 36)⟩,⟨(R u79 Z771 79),(R Z2060 u100 100),(R u121 Z3027 121),(R u79 Z771 79)⟩,⟨(R u85 Z1107 85),Z2332,Z3501,(R u85 Z1107 85)⟩,⟨(R u96 Z1438 96),Z2488,Z4047,(R u96 Z1438 96)⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z1934 101),Z2850,(R Z349 u69 69)⟩,⟨Z897,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3117 57),Z897⟩,⟨(R u85 Z1167 85),Z2358,Z3635,(R u85 Z1167 85)⟩,⟨Z1533,(R (R Z2618 u59 59) u179 179),Z4126,Z1533⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R u96 Z1657 96) u128 128),(R u36 Z2666 36),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u12 Z473 12),(R u101 Z1988 101),(R u57 Z2927 57),(R u12 Z473 12)⟩,⟨Z972,Z2201,Z3209,Z972⟩,⟨(R u96 Z1223 96),Z2409,Z3817,(R u96 Z1223 96)⟩⟩,⟨⟨(R u1 Z102 1),Z1782,(R (R Z2778 u50 50) u53 53),(R u1 Z102 1)⟩,⟨(R u12 Z576 12),(R u36 Z2030 36),(R u121 Z2945 121),(R u12 Z576 12)⟩,⟨(R u85 Z1062 85),(R (R Z2275 u76 76) u100 100),Z3321,(R u85 Z1062 85)⟩,⟨Z1316,Z2435,Z4023,Z1316⟩⟩,⟨⟨(R u12 Z158 12),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2815,(R u12 Z158 12)⟩,⟨(R u79 Z776 79),(R u57 Z2067 57),(R u121 Z3039 121),(R u79 Z776 79)⟩,⟨Z1128,(R u14 Z2339 14),Z3519,Z1128⟩,⟨(R u85 Z1482 85),(R u114 Z2580 114),(R (R Z4055 u27 27) u91 91),(R u85 Z1482 85)⟩⟩,⟨⟨Z404,(R u101 Z1938 101),Z2859,Z404⟩,⟨Z920,Z2154,(R u121 Z3138 121),Z920⟩,⟨Z1180,Z2369,Z3661,Z1180⟩,⟨Z1544,Z2639,Z4139,Z1544⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u36 Z1727 36),(R u114 Z2677 114),(R u1 Z43 1)⟩,⟨Z495,(R u101 Z1998 101),(R u121 Z2931 121),Z495⟩,⟨(R (R Z1013 u28 28) u148 148),Z2218,(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u96 Z1228 96),Z2414,Z3825,(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z118 65),Z1809,Z2793,(R u65 Z118 65)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2046,(R u121 Z2976 121),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1078 21),(R u37 Z2284 37),Z3327,(R u21 Z1078 21)⟩,⟨Z1336,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4031,Z1336⟩⟩,⟨⟨Z173,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2830 u53 53),Z173⟩,⟨(R u14 Z792 14),(R u57 Z2080 57),(R Z3101 u128 128),(R u14 Z792 14)⟩,⟨(R u21 Z1133 21),Z2343,Z3545,(R u21 Z1133 21)⟩,⟨Z1507,(R u114 Z2590 114),(R (R Z4062 u27 27) u91 91),Z1507⟩⟩,⟨⟨(R u65 Z434 65),(R u37 Z1959 37),(R (R Z2884 u64 64) u184 184),(R u65 Z434 65)⟩,⟨(R u114 Z925 114),Z2165,(R Z3155 u117 117),(R u114 Z925 114)⟩,⟨Z1195,(R Z2380 u78 78),Z3668,Z1195⟩,⟨(R u96 Z1583 96),Z2644,Z4163,(R u96 Z1583 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u114 Z1758 114),(R u114 Z2686 114),(R u65 Z63 65)⟩,⟨Z512,(R u36 Z2016 36),(R u121 Z2935 121),Z512⟩,⟨Z1020,Z2222,(R Z3259 u128 128),Z1020⟩,⟨(R u121 Z1268 121),(R u79 Z2418 79),Z3900,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z129 65),(R u36 Z1821 36),(R u114 Z2797 114),(R u65 Z129 65)⟩,⟨(R (R Z669 u69 69) u78 78),Z2053,(R u121 (R u114 Z2980 114) 121),(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 Z1085 21),(R u101 Z2322 101),Z3488,(R u21 Z1085 21)⟩,⟨Z1340,(R Z2484 u128 128),Z4039,Z1340⟩⟩,⟨⟨(R u79 Z331 79),(R u37 Z1910 37),Z2840,(R u79 Z331 79)⟩,⟨(R u96 (R u79 Z813 79) 96),(R u121 Z2102 121),Z3105,(R u96 (R u79 Z813 79) 96)⟩,⟨(R u85 Z1156 85),(R u14 Z2347 14),Z3610,(R u85 Z1156 85)⟩,⟨(R u14 Z1519 14),Z2594,Z4120,(R u14 Z1519 14)⟩⟩,⟨⟨Z459,(R u37 Z1970 37),(R Z2907 u128 128),Z459⟩,⟨(R Z930 u81 81),Z2169,(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z930 u81 81)⟩,⟨(R u96 Z1213 96),Z2387,Z3752,(R u96 Z1213 96)⟩,⟨(R u79 Z1595 79),Z2652,(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u96 Z1654 96) u128 128),(R u36 Z2657 36),(R u65 Z19 65)⟩,⟨(R u14 (R u12 Z470 12) 14),(R u101 Z1985 101),(R u57 Z2924 57),(R u14 (R u12 Z470 12) 14)⟩,⟨(R (R Z962 u17 17) u27 27),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3206 u128 128),(R (R Z962 u17 17) u27 27)⟩,⟨(R u96 Z1219 96),(R Z2404 u15 15),Z3774,(R u96 Z1219 96)⟩⟩,⟨⟨(R u65 Z71 65),(R u36 Z1773 36),Z2767,(R u65 Z71 65)⟩,⟨(R u79 Z556 79),Z2025,(R u121 Z2940 121),(R u79 Z556 79)⟩,⟨(R u21 Z1046 21),(R (R Z2271 u76 76) u100 100),Z3317,(R u21 Z1046 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2426 79),Z3917,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2812,(R u36 Z151 36)⟩,⟨(R u79 Z773 79),(R Z2062 u100 100),(R u121 Z3028 121),(R u79 Z773 79)⟩,⟨(R u85 Z1109 85),(R u14 Z2333 14),Z3505,(R u85 Z1109 85)⟩,⟨(R (R Z1444 u76 76) u91 91),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4048,(R (R Z1444 u76 76) u91 91)⟩⟩,⟨⟨Z400,(R u101 Z1935 101),Z2852,Z400⟩,⟨Z900,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3118 57),Z900⟩,⟨(R u85 Z1168 85),Z2361,Z3639,(R u85 Z1168 85)⟩,⟨(R u96 Z1537 96),(R (R Z2619 u59 59) u179 179),Z4129,(R u96 Z1537 96)⟩⟩⟩,⟨⟨⟨Z35,(R (R u96 Z1658 96) u128 128),(R u36 Z2667 36),Z35⟩,⟨(R u12 Z474 12),(R u101 Z1995 101),(R u57 Z2928 57),(R u12 Z474 12)⟩,⟨(R (R Z983 u81 81) u91 91),Z2205,(R Z3210 u128 128),(R (R Z983 u81 81) u91 91)⟩,⟨Z1224,Z2411,Z3820,Z1224⟩⟩,⟨⟨(R u1 Z103 1),Z1785,(R u114 Z2790 114),(R u1 Z103 1)⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z2031,(R u121 Z2973 121),(R (R (R u12 Z586 12) u28 28) u140 140)⟩,⟨(R u85 Z1066 85),Z2276,Z3322,(R u85 Z1066 85)⟩,⟨Z1326,Z2439,Z4025,Z1326⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u101 Z1889 101),Z2823,(R u36 (R u12 Z159 12) 36)⟩,⟨Z777,(R u57 Z2070 57),Z3052,Z777⟩,⟨Z1129,Z2340,Z3521,Z1129⟩,⟨(R u85 Z1490 85),(R u114 Z2586 114),(R (R Z4056 u27 27) u91 91),(R u85 Z1490 85)⟩⟩,⟨⟨Z406,(R u101 Z1939 101),Z2875,Z406⟩,⟨(R u114 Z922 114),Z2158,(R u121 Z3143 121),(R u114 Z922 114)⟩,⟨Z1182,Z2372,Z3663,Z1182⟩,⟨Z1553,Z2641,Z4150,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1737 u33 33) u50 50),Z2678,(R u1 Z44 1)⟩,⟨Z505,(R u101 Z2000 101),(R u121 Z2932 121),Z505⟩,⟨(R (R Z1014 u28 28) u148 148),Z2219,(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u57 Z1242 57),(R u79 Z2415 79),Z3854,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z125 65),Z1811,Z2794,(R u65 Z125 65)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2047,(R u121 (R u114 Z2977 114) 121),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1080 21),(R u37 Z2287 37),Z3328,(R u21 Z1080 21)⟩,⟨Z1337,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4032,Z1337⟩⟩,⟨⟨Z179,(R u37 Z1906 37),Z2837,Z179⟩,⟨(R u12 Z795 12),(R Z2086 u33 33),Z3102,(R u12 Z795 12)⟩,⟨(R u21 Z1140 21),(R u14 Z2344 14),Z3560,(R u21 Z1140 21)⟩,⟨(R u14 Z1510 14),(R u114 Z2591 114),(R (R Z4063 u27 27) u91 91),(R u14 Z1510 14)⟩⟩,⟨⟨(R u65 Z443 65),(R u37 Z1960 37),(R (R Z2885 u64 64) u184 184),(R u65 Z443 65)⟩,⟨(R u114 Z927 114),Z2166,Z3158,(R u114 Z927 114)⟩,⟨Z1201,Z2382,Z3670,Z1201⟩,⟨(R u96 (R u79 Z1587 79) 96),Z2645,Z4164,(R u96 (R u79 Z1587 79) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1760 u97 97) u100 100),(R u114 Z2688 114),(R u65 Z65 65)⟩,⟨(R u12 Z516 12),(R u36 Z2017 36),(R u121 Z2936 121),(R u12 Z516 12)⟩,⟨Z1036,Z2250,(R Z3260 u128 128),Z1036⟩,⟨(R u121 Z1271 121),Z2420,(R (R Z3902 u27 27) u91 91),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z130 65),(R u36 Z1822 36),(R u114 Z2798 114),(R u65 Z130 65)⟩,⟨(R u14 Z683 14),Z2057,(R u121 (R u114 Z2981 114) 121),(R u14 Z683 14)⟩,⟨(R u85 Z1103 85),Z2325,Z3491,(R u85 Z1103 85)⟩,⟨(R u96 Z1431 96),(R Z2485 u128 128),Z4041,(R u96 Z1431 96)⟩⟩,⟨⟨(R u79 Z334 79),(R u37 Z1911 37),Z2841,(R u79 Z334 79)⟩,⟨(R u96 Z823 96),(R u121 Z2106 121),(R u57 Z3106 57),(R u96 Z823 96)⟩,⟨(R u85 Z1157 85),(R u14 Z2348 14),Z3611,(R u85 Z1157 85)⟩,⟨(R u14 Z1520 14),Z2613,Z4121,(R u14 Z1520 14)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R u37 Z1971 37),(R Z2909 u128 128),(R u14 (R u12 Z460 12) 14)⟩,⟨Z936,Z2170,(R (R (R Z3181 u58 58) u64 64) u190 190),Z936⟩,⟨Z1214,Z2388,Z3755,Z1214⟩,⟨(R u79 Z1599 79),(R u36 Z2653 36),(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u96 Z1655 96) u128 128),(R u36 Z2664 36),(R u65 Z21 65)⟩,⟨(R u14 (R u12 Z471 12) 14),(R u101 Z1986 101),(R u57 Z2925 57),(R u14 (R u12 Z471 12) 14)⟩,⟨Z968,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3207 u128 128),Z968⟩,⟨Z1221,(R Z2406 u15 15),Z3810,Z1221⟩⟩,⟨⟨(R u1 Z90 1),(R u36 Z1774 36),Z2768,(R u1 Z90 1)⟩,⟨(R u12 Z566 12),(R u36 Z2028 36),(R u121 Z2941 121),(R u12 Z566 12)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2273 u76 76) u100 100),Z3318,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2427 79),Z4017,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u12 Z155 12),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2813,(R u12 Z155 12)⟩,⟨(R u79 Z774 79),(R Z2063 u100 100),(R u121 Z3036 121),(R u79 Z774 79)⟩,⟨(R u85 Z1110 85),Z2335,Z3506,(R u85 Z1110 85)⟩,⟨(R u21 Z1449 21),(R u121 (R u114 Z2516 114) 121),Z4049,(R u21 Z1449 21)⟩⟩,⟨⟨Z401,(R u101 Z1936 101),(R Z2855 u117 117),Z401⟩,⟨(R (R Z906 u17 17) u50 50),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3132 121),(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1170 85),Z2366,Z3641,(R u85 Z1170 85)⟩,⟨(R u96 Z1539 96),Z2630,Z4132,(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1712,(R u114 Z2674 114),(R u1 Z38 1)⟩,⟨(R u12 Z475 12),(R u101 Z1996 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u12 Z475 12)⟩,⟨(R (R Z988 u81 81) u91 91),Z2211,Z3211,(R (R Z988 u81 81) u91 91)⟩,⟨(R u96 Z1225 96),(R u79 Z2412 79),Z3821,(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1791 u33 33),(R u114 Z2791 114),(R u65 Z116 65)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z2035,(R u121 (R u114 Z2974 114) 121),(R (R (R u12 Z587 12) u44 44) u140 140)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2278 37),Z3323,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1328,Z2444,Z4027,Z1328⟩⟩,⟨⟨(R u36 Z160 36),(R u101 Z1891 101),Z2824,(R u36 Z160 36)⟩,⟨(R u14 (R u12 Z788 12) 14),(R u57 Z2074 57),(R Z3099 u128 128),(R u14 (R u12 Z788 12) 14)⟩,⟨(R u21 Z1130 21),Z2341,Z3524,(R u21 Z1130 21)⟩,⟨Z1500,(R u114 Z2588 114),(R (R Z4058 u27 27) u91 91),Z1500⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1940 101),(R (R Z2880 u64 64) u184 184),(R u1 Z408 1)⟩,⟨Z923,Z2161,(R u121 Z3144 121),Z923⟩,⟨Z1189,(R Z2377 u78 78),Z3665,Z1189⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z2642,Z4153,(R (R (R Z1574 u15 15) u27 27) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u114 Z1755 114),Z2680,(R u1 Z45 1)⟩,⟨(R (R Z506 u76 76) u78 78),Z2009,(R u121 Z2933 121),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2220,(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z1015 u28 28) u148 148)⟩,⟨(R u57 Z1245 57),Z2416,Z3866,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1813 u97 97) u100 100),Z2795,(R u65 Z127 65)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z2051,(R u121 Z2978 121),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1081 21),(R u37 Z2290 37),Z3425,(R u21 Z1081 21)⟩,⟨Z1338,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4033,Z1338⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u37 Z1907 37),Z2838,(R (R Z189 u76 76) u100 100)⟩,⟨(R u96 (R u79 Z811 79) 96),(R u121 Z2093 121),(R Z3103 u128 128),(R u96 (R u79 Z811 79) 96)⟩,⟨(R u21 Z1142 21),(R u14 Z2345 14),Z3608,(R u21 Z1142 21)⟩,⟨(R u14 Z1517 14),(R u114 Z2592 114),(R (R Z4064 u27 27) u91 91),(R u14 Z1517 14)⟩⟩,⟨⟨(R u65 Z449 65),(R u37 Z1961 37),Z2895,(R u65 Z449 65)⟩,⟨(R u114 Z928 114),Z2167,Z3178,(R u114 Z928 114)⟩,⟨(R Z1203 u32 32),Z2383,Z3689,(R Z1203 u32 32)⟩,⟨(R u96 Z1588 96),Z2646,Z4165,(R u96 Z1588 96)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1765,Z2691,(R u65 Z68 65)⟩,⟨(R u12 Z521 12),Z2019,(R u121 Z2937 121),(R u12 Z521 12)⟩,⟨Z1037,Z2252,(R Z3261 u128 128),Z1037⟩,⟨(R (R Z1282 u81 81) u91 91),(R u79 Z2421 79),Z3909,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨Z141,(R u36 Z1825 36),(R Z2803 u117 117),Z141⟩,⟨(R u14 Z684 14),(R Z2058 u100 100),(R u121 Z2982 121),(R u14 Z684 14)⟩,⟨(R u85 Z1105 85),Z2329,Z3495,(R u85 Z1105 85)⟩,⟨(R u96 Z1433 96),(R Z2486 u128 128),Z4043,(R u96 Z1433 96)⟩⟩,⟨⟨(R u79 Z343 79),(R u101 Z1932 101),Z2842,(R u79 Z343 79)⟩,⟨Z883,Z2117,(R u57 Z3111 57),Z883⟩,⟨(R u85 Z1159 85),(R u14 Z2349 14),Z3613,(R u85 Z1159 85)⟩,⟨(R u96 Z1527 96),(R (R Z2615 u59 59) u179 179),Z4122,(R u96 Z1527 96)⟩⟩,⟨⟨(R u12 Z462 12),(R u37 Z1972 37),(R Z2910 u128 128),(R u12 Z462 12)⟩,⟨Z943,Z2188,(R (R (R Z3184 u58 58) u64 64) u190 190),Z943⟩,⟨Z1215,Z2390,Z3756,Z1215⟩,⟨(R u96 Z1633 96),Z2654,(R u96 Z1633 96),(R u96 Z1633 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
