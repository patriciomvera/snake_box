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
private def s2614024 : Store4 := (node (node (node (node (node (lf 57349) (lf 16980091061) (lf 132507057627309) (lf 139654083887216)) (node (lf 3556941843) (lf 7449731143) (lf 16712114389) (lf 3556941843)) (node (lf 56627600613383) (lf 9076798002144061571222) (lf 3293443) (lf 56627600613383)) (node (lf 16174686383) (lf 53332622934096) (lf 3309923) (lf 16174686383))) (node (node (lf 13221666949) (lf 14295801989) (lf 132507192058031) (lf 13221666949)) (node (lf 1252047976952643590) (lf 7583965263) (lf 2023639) (lf 1252047976952643590)) (node (lf 101716168319113) (lf 6376087635) (lf 3227941) (lf 101716168319113)) (node (lf 1532083) (lf 1099008067021586596) (lf 126453501706256) (lf 1532083))) (node (node (lf 2751537159) (lf 5436399685) (lf 508967238012370992) (lf 2751537159)) (node (lf 14698373275) (lf 6107603027) (lf 17114816731) (lf 14698373275)) (node (lf 4094009381) (lf 139103053766869) (lf 3326257) (lf 4094009381)) (node (lf 9002857885867424645268) (lf 9076870068535266394310) (lf 117659019165736) (lf 9002857885867424645268))) (node (node (lf 113811198697607) (lf 6241787981) (lf 2056437) (lf 113811198697607)) (node (lf 1351717) (lf 9003002018649834406084) (lf 69827176546398) (lf 1351717)) (node (lf 11879702695) (lf 15101321435) (lf 3195211) (lf 11879702695)) (node (lf 12416622761) (lf 8121032745) (lf 139652204838996) (lf 12416622761)))) (node (node (node (lf 1204357) (lf 12685090993) (lf 1957999) (lf 1204357)) (node (lf 5704425477) (lf 4058707078566841466894) (lf 16980549813) (lf 5704425477)) (node (lf 127005338443943) (lf 123709622509781) (lf 3178765) (lf 127005338443943)) (node (lf 16174686381) (lf 1013431976714764496) (lf 3342701) (lf 16174686381))) (node (node (lf 4764803079) (lf 6912860231) (lf 140203773452495) (lf 4764803079)) (node (lf 1237127) (lf 62128917192781) (lf 1121531563521802424) (lf 1237127)) (node (lf 8560118009301034123400) (lf 53332555817045) (lf 3227943) (lf 8560118009301034123400)) (node (lf 33538661720085) (lf 1099008067021340836) (lf 1376296) (lf 33538661720085))) (node (node (lf 73733) (lf 5436383241) (lf 1085498367919587504) (lf 73733)) (node (lf 87971266216078) (lf 12470404365078758055954) (lf 68727664902236) (lf 87971266216078)) (node (lf 15906250925) (lf 1826911) (lf 3309885) (lf 15906250925)) (node (lf 101167016493206) (lf 9076870068535266164902) (lf 136350717116456) (lf 101167016493206))) (node (node (lf 2951695233922430500872) (lf 7315628109) (lf 2056439) (lf 2951695233922430500872)) (node (lf 1315079681447600132) (lf 9003002018649834291348) (lf 1148555360443678942) (lf 1315079681447600132)) (node (lf 16040452239) (lf 140202833862863) (lf 3342667) (lf 16040452239)) (node (lf 16845873339) (lf 132506789404841) (lf 138552827412566) (lf 16845873339)))) (node (node (node (lf 4630585349) (lf 12617908384) (lf 69826572574799) (lf 4630585349)) (node (lf 117110136283269) (lf 14027448463) (lf 16712130791) (lf 117110136283269)) (node (lf 15503581351) (lf 123159866687700) (lf 3293463) (lf 15503581351)) (node (lf 8855234388183685070992) (lf 1013430876934635680) (lf 3342703) (lf 8855234388183685070992))) (node (node (lf 10134560903) (lf 56630687948871) (lf 1080995317645164718) (lf 10134560903)) (node (lf 2214780949) (lf 132506252353743) (lf 8523849851) (lf 2214780949)) (node (lf 163831125229612) (lf 68725987057749) (lf 3195179) (lf 163831125229612)) (node (lf 32988905898004) (lf 56631493189671) (lf 1835104) (lf 32988905898004))) (node (node (lf 335881) (lf 57179973910536) (lf 1007715) (lf 335881)) (node (lf 122056126677134) (lf 14430134419) (lf 139105067180221) (lf 122056126677134)) (node (lf 1433647) (lf 69825498701911) (lf 3350935) (lf 1433647)) (node (lf 135252279607446) (lf 7584161895) (lf 126455917625396) (lf 135252279607446))) (node (node (lf 3422740499) (lf 14027432077) (lf 2056419) (lf 3422740499)) (node (lf 11342749829) (lf 51682885648454) (lf 140204243271902) (lf 11342749829)) (node (lf 62125695688745) (lf 17114587355) (lf 3277149) (lf 62125695688745)) (node (lf 1548349) (lf 1117024664621465768) (lf 138553498501216) (lf 1548349)))) (node (node (node (lf 10000343173) (lf 5704818693) (lf 13503521126143398363182) (lf 10000343173)) (node (lf 116560313360516) (lf 16040845519) (lf 17114783959) (lf 116560313360516)) (node (lf 468400752277372964) (lf 1794139) (lf 3293473) (lf 468400752277372964)) (node (lf 1378133375302656018) (lf 15906709701) (lf 1179664) (lf 1378133375302656018))) (node (node (lf 11208417415) (lf 127008023044231) (lf 62129722499121) (lf 11208417415)) (node (lf 2147663892) (lf 1080987069898670284) (lf 8523833403) (lf 2147663892)) (node (lf 1417261) (lf 12839492374438441861196) (lf 3326251) (lf 1417261)) (node (lf 9002857885867424759972) (lf 468430992672604198) (lf 2064508) (lf 9002857885867424759972))) (node (node (lf 1207006484530044932) (lf 1794253) (lf 811059) (lf 1207006484530044932)) (node (lf 1319057) (lf 50583239802948) (lf 1139548160517701820) (lf 1319057)) (node (lf 4228243495) (lf 12913153249393756520526) (lf 3342661) (lf 4228243495)) (node (lf 16711622837) (lf 7047274537) (lf 126458065109076) (lf 16711622837))) (node (node (lf 14161207443) (lf 5436465223) (lf 1728691) (lf 14161207443)) (node (lf 810742502202318980) (lf 122610110881943) (lf 3195139) (lf 810742502202318980)) (node (lf 11216124826914795126800) (lf 17114587343) (lf 3293535) (lf 11216124826914795126800)) (node (lf 12685107381) (lf 1639371844329504812) (lf 138553901154406) (lf 12685107381))))) (node (node (node (node (lf 155653) (lf 16980091053) (lf 16980484301) (lf 139654620758136)) (node (lf 5704425491) (lf 5302181903) (lf 16712114357) (lf 5704425491)) (node (lf 1324083581899038726) (lf 9076770979996205891734) (lf 3318163) (lf 1324083581899038726)) (node (lf 11879686313) (lf 53332622934048) (lf 3342691) (lf 11879686313))) (node (node (lf 13221798021) (lf 116561924366468) (lf 140203907735759) (lf 13221798021)) (node (lf 1237139) (lf 62128917192783) (lf 2039929) (lf 1237139)) (node (lf 6789194545579406164104) (lf 14698569883) (lf 3309861) (lf 6789194545579406164104)) (node (lf 1466515) (lf 1062977070576468132) (lf 136349106503696) (lf 1466515))) (node (node (lf 73735) (lf 7047012421) (lf 508966138500743216) (lf 73735)) (node (lf 119859250946194) (lf 5704933395) (lf 17114816699) (lf 119859250946194)) (node (lf 7315234853) (lf 123709890928845) (lf 3309875) (lf 7315234853)) (node (lf 12416508055) (lf 9076870068535266394278) (lf 123156577386536) (lf 12416508055))) (node (node (lf 13892968591) (lf 7315529805) (lf 2007267) (lf 13892968591)) (node (lf 29140078370853) (lf 8117540287063797563540) (lf 69827176546366) (lf 29140078370853)) (node (lf 16040468655) (lf 123710025162959) (lf 3244363) (lf 16040468655)) (node (lf 16711622825) (lf 16175145191) (lf 123159664394326) (lf 16711622825)))) (node (node (node (lf 1204359) (lf 103366442483872) (lf 69826572574823) (lf 1204359)) (node (lf 5704687637) (lf 14027448519) (lf 2007253) (lf 5704687637)) (node (lf 11342766215) (lf 136903762043093) (lf 3162391) (lf 11342766215)) (node (lf 11879653521) (lf 1013431976714764448) (lf 3211631) (lf 11879653521))) (node (node (lf 2617434119) (lf 6912925767) (lf 140203773452463) (lf 2617434119)) (node (lf 14429642887) (lf 7584096337) (lf 1121531562716496056) (lf 14429642887)) (node (lf 8560118009301034107016) (lf 68725987057755) (lf 3309863) (lf 8560118009301034107016)) (node (lf 32988906012708) (lf 1892455) (lf 1474612) (lf 32988906012708))) (node (node (lf 2751602697) (lf 57179973926980) (lf 1085498367919390896) (lf 2751602697)) (node (lf 122056529363094) (lf 14430150867) (lf 68727664902204) (lf 122056529363094)) (node (lf 12684992677) (lf 53332690034775) (lf 3211583) (lf 12684992677)) (node (lf 135252279705766) (lf 9076870067985174806694) (lf 138549740404776) (lf 135252279705766))) (node (node (lf 6493974569610265067656) (lf 14027432133) (lf 2023651) (lf 6493974569610265067656)) (node (lf 95119098552453) (lf 1761367) (lf 140204511772910) (lf 95119098552453)) (node (lf 1071953480082833550) (lf 15101321423) (lf 3162451) (lf 1071953480082833550)) (node (lf 12550824091) (lf 16712081641) (lf 139652339056726) (lf 12550824091)))) (node (node (node (lf 2483200005) (lf 12349472928) (lf 69826572574767) (lf 2483200005)) (node (lf 98966046916740) (lf 14966972615) (lf 16712130775) (lf 98966046916740)) (node (lf 15503515783) (lf 136354006221012) (lf 3178785) (lf 15503515783)) (node (lf 1466419) (lf 1859683) (lf 3252619) (lf 1466419))) (node (node (lf 13355786375) (lf 56630687883271) (lf 1144046262788145326) (lf 13355786375)) (node (lf 1543675913) (lf 123709085573265) (lf 8389615707) (lf 1543675913)) (node (lf 1433773) (lf 68725987057741) (lf 3244331) (lf 1433773)) (node (lf 103916265447589) (lf 61029808136231) (lf 1884262) (lf 103916265447589))) (node (node (lf 92368171745412) (lf 647245) (lf 1007699) (lf 92368171745412)) (node (lf 1318945) (lf 981902380739747986) (lf 1139548161054703836) (lf 1318945)) (node (lf 3288719399) (lf 69825498701903) (lf 3178821) (lf 3288719399)) (node (lf 135251876954262) (lf 62129454243881) (lf 131953475846196) (lf 135251876954262))) (node (node (lf 5570224147) (lf 14832738501) (lf 2056403) (lf 5570224147)) (node (lf 12148121765) (lf 51682885648406) (lf 1148555360443678942) (lf 12148121765)) (node (lf 62125695672361) (lf 140202699579599) (lf 3293533) (lf 62125695672361)) (node (lf 68723570860085) (lf 1941613) (lf 139653010145376) (lf 68723570860085)))) (node (node (node (lf 11074084997) (lf 1459212463857246212) (lf 13503584177088541343790) (lf 11074084997)) (node (lf 1237015) (lf 16040714383) (lf 2089207) (lf 1237015)) (node (lf 468396903785332744) (lf 6376104027) (lf 3326241) (lf 468396903785332744)) (node (lf 1482931) (lf 15906709669) (lf 92368640737296) (lf 1482931))) (node (node (lf 13355901063) (lf 117661570228358) (lf 508967238281003088) (lf 13355901063)) (node (lf 1476558856) (lf 1080978823360118928) (lf 17114833147) (lf 1476558856)) (node (lf 3288703013) (lf 12839492372788973043788) (lf 3178801) (lf 3288703013)) (node (lf 9002857885867424759956) (lf 495453140528185382) (lf 2080894) (lf 9002857885867424759956))) (node (node (lf 112161729937549) (lf 1794255) (lf 679987) (lf 112161729937549)) (node (lf 15100813457) (lf 50583239802900) (lf 9335178535360133824700) (lf 15100813457)) (node (lf 3154436111) (lf 12913288357932669026382) (lf 3162439) (lf 3154436111)) (node (lf 1515689) (lf 8121098345) (lf 131955623329876) (lf 1515689))) (node (node (lf 14161240211) (lf 6376005711) (lf 9224480056518695862450) (lf 14161240211)) (node (lf 1368103) (lf 119311441649815) (lf 3227907) (lf 1368103)) (node (lf 11879702697) (lf 1843297) (lf 3318163) (lf 11879702697)) (node (lf 16980091067) (lf 1639378441399271468) (lf 139653412798566) (lf 16980091067))))) (node (node (node (node (lf 141838207991812) (lf 139100905971885) (lf 16980484269) (lf 139654889193596)) (node (lf 46732801122323) (lf 7449862223) (lf 2072821) (lf 46732801122323)) (node (lf 1324114368627269638) (lf 9076798002144061472918) (lf 3326211) (lf 1324114368627269638)) (node (lf 132503030833321) (lf 53332622835744) (lf 3178861) (lf 132503030833321))) (node (node (lf 7231862348606289805445) (lf 1630279) (lf 140203907735727) (lf 7231862348606289805445)) (node (lf 14429642899) (lf 6510223437) (lf 1121531563521933528) (lf 14429642899)) (node (lf 8560118009301034123428) (lf 9224371956933029675162) (lf 3162407) (lf 8560118009301034123428)) (node (lf 1482805) (lf 1099005867595432100) (lf 138548129792016) (lf 1482805))) (node (node (lf 2751537159) (lf 4765294601) (lf 132507057856721) (lf 2751537159)) (node (lf 10805797015) (lf 6107619411) (lf 2072701) (lf 10805797015)) (node (lf 7315365933) (lf 139103322218709) (lf 3178813) (lf 7315365933)) (node (lf 16577405095) (lf 8781695141208057757862) (lf 126455112319016) (lf 16577405095))) (node (node (lf 927837190414786694) (lf 6241755205) (lf 2007251) (lf 927837190414786694)) (node (lf 29139809902597) (lf 9003002018649834406036) (lf 69827176415294) (lf 29139809902597)) (node (lf 11745419407) (lf 140202833862871) (lf 3260747) (lf 11745419407)) (node (lf 4228358203) (lf 16712016103) (lf 126458199326806) (lf 4228358203)))) (node (node (node (lf 9798992004) (lf 12617973936) (lf 62129856897103) (lf 9798992004)) (node (lf 46732801122309) (lf 14966989007) (lf 2007221) (lf 46732801122309)) (node (lf 15503532199) (lf 136904298930391) (lf 3227927) (lf 15503532199)) (node (lf 16174686377) (lf 1013431976714698912) (lf 3244399) (lf 16174686377))) (node (node (lf 4764917767) (lf 5839052807) (lf 131407143362735) (lf 4764917767)) (node (lf 1761431) (lf 6510223377) (lf 1121530463204868280) (lf 1761431)) (node (lf 385069) (lf 68725718605909) (lf 3326247) (lf 385069)) (node (lf 32988906012692) (lf 61029808365639) (lf 1736788) (lf 32988906012692))) (node (node (lf 139273) (lf 57179302821896) (lf 1085498367650955440) (lf 139273)) (node (lf 122056529363086) (lf 14295916691) (lf 68727664771132) (lf 122056529363086)) (node (lf 15906349229) (lf 69825498701915) (lf 3277119) (lf 15906349229)) (node (lf 135252279705750) (lf 1908841) (lf 139649252048936) (lf 135252279705750))) (node (node (lf 7674638256168252850312) (lf 14832771277) (lf 2023635) (lf 7674638256168252850312)) (node (lf 11611218085) (lf 52232641470535) (lf 140204511772894) (lf 11611218085)) (node (lf 1450033) (lf 17114603743) (lf 3277139) (lf 1450033)) (node (lf 16845856923) (lf 16175145129) (lf 126458870415456) (lf 16845856923)))) (node (node (node (lf 4630683653) (lf 1613893) (lf 69826438291535) (lf 4630683653)) (node (lf 116558232961156) (lf 16040714439) (lf 2040055) (lf 116558232961156)) (node (lf 1035923583082487942) (lf 136354476007638) (lf 3211553) (lf 1035923583082487942)) (node (lf 3959857203) (lf 23757373539) (lf 3187075) (lf 3959857203))) (node (node (lf 11208351879) (lf 12027736550504854511622) (lf 1974385) (lf 11208351879)) (node (lf 2214780937) (lf 132506252353741) (lf 8389615675) (lf 2214780937)) (node (lf 1532077) (lf 68725718556749) (lf 3260715) (lf 1532077)) (node (lf 101716973625493) (lf 495453140528414790) (lf 1966192) (lf 101716973625493))) (node (node (lf 92368641532038) (lf 745549) (lf 1007667) (lf 92368641532038)) (node (lf 6509830161) (lf 1744981) (lf 1139548161054703804) (lf 6509830161)) (node (lf 4228259887) (lf 69825364451415) (lf 3227973) (lf 4228259887)) (node (lf 1515701) (lf 8121032807) (lf 138550545711156) (lf 1515701))) (node (node (lf 10134659219) (lf 15906480325) (lf 2056371) (lf 10134659219)) (node (lf 11611185285) (lf 47834259308566) (lf 3162371) (lf 11611185285)) (node (lf 62125695639569) (lf 14967038159) (lf 3342685) (lf 62125695639569)) (node (lf 68723570810925) (lf 68727060930637) (lf 131956831289446) (lf 68723570810925)))) (node (node (node (lf 13221568645) (lf 14295867589) (lf 13503584176538181550126) (lf 13221568645)) (node (lf 5838659603) (lf 1712209) (lf 16577781975) (lf 5838659603)) (node (lf 468400752277372936) (lf 6241869907) (lf 3178789) (lf 468400752277372936)) (node (lf 12550840499) (lf 15906414757) (lf 116557896908816) (lf 12550840499))) (node (node (lf 13356032135) (lf 126457663250566) (lf 508967238281003056) (lf 13356032135)) (node (lf 2147663880) (lf 1728595) (lf 16980599003) (lf 2147663880)) (node (lf 4094042157) (lf 123709890978005) (lf 3211569) (lf 4094042157)) (node (lf 9002839869819446395028) (lf 128108608413863) (lf 98967321215016) (lf 9002839869819446395028))) (node (node (lf 11745239183) (lf 14631420108) (lf 67076786634802) (lf 11745239183)) (node (lf 1843361) (lf 46734747664404) (lf 1139544861982818492) (lf 1843361)) (node (lf 7449468967) (lf 123710025195735) (lf 3342663) (lf 7449468967)) (node (lf 2039993) (lf 66528037642281) (lf 136353669906516) (lf 2039993))) (node (node (lf 7748434236364146507923) (lf 7449747535) (lf 16980582645) (lf 7748434236364146507923)) (node (lf 25841275035655) (lf 9076798002144061571270) (lf 3252619) (lf 25841275035655)) (node (lf 132503030849705) (lf 53332690051105) (lf 3162467) (lf 132503030849705)) (node (lf 139100906021045) (lf 16980517101) (lf 136355548954736) (lf 139100906021045))))) (node (node (node (node (lf 1106053) (lf 174826577149998) (lf 15906480301) (lf 1106053)) (node (lf 3556941829) (lf 7449731087) (lf 16980549845) (lf 3556941829)) (node (lf 11745435815) (lf 9076798001593970114710) (lf 3350935) (lf 11745435815)) (node (lf 11879686289) (lf 53332488618016) (lf 3309933) (lf 11879686289))) (node (node (lf 1105927) (lf 5839118407) (lf 132507191861423) (lf 1105927)) (node (lf 14429642899) (lf 7583965261) (lf 1121531563521933496) (lf 14429642899)) (node (lf 8560081976655523119240) (lf 1810525) (lf 3211559) (lf 8560081976655523119240)) (node (lf 29140480991253) (lf 1099008066618687652) (lf 139647641436176) (lf 29140480991253))) (node (node (lf 2751537157) (lf 5436399625) (lf 1085498367919587536) (lf 2751537157)) (node (lf 14966595735) (lf 5839151123) (lf 68727731888189) (lf 14966595735)) (node (lf 12685025453) (lf 139103053717709) (lf 3277117) (lf 12685025453)) (node (lf 12013854871) (lf 9076843046387410583718) (lf 131952670539816) (lf 12013854871))) (node (node (lf 44533509529617) (lf 7315497029) (lf 2007219) (lf 44533509529617)) (node (lf 1315075283132653572) (lf 9003002017000365523092) (lf 69826371108926) (lf 1315075283132653572)) (node (lf 16040452263) (lf 15101321431) (lf 3293515) (lf 16040452263)) (node (lf 8254890043) (lf 15638257833) (lf 131955757547606) (lf 8254890043)))) (node (node (node (lf 1089541) (lf 12617973920) (lf 62129856897071) (lf 1089541)) (node (lf 117110136283283) (lf 16040730831) (lf 17114800375) (lf 117110136283283)) (node (lf 11745419399) (lf 136904298930389) (lf 3277079) (lf 11745419399)) (node (lf 16174686353) (lf 1013431976446263456) (lf 3285391) (lf 16174686353))) (node (node (lf 4765048839) (lf 6912794631) (lf 140203773255855) (lf 4765048839)) (node (lf 14429642887) (lf 7583965201) (lf 2056315) (lf 14429642887)) (node (lf 483373) (lf 53332555767885) (lf 3162411) (lf 483373)) (node (lf 29140413874196) (lf 61029808365607) (lf 1753174) (lf 29140413874196))) (node (node (lf 2751602697) (lf 57179973926920) (lf 1085497268139327664) (lf 2751602697)) (node (lf 122056529330318) (lf 14698602707) (lf 68726725247036) (lf 122056529330318)) (node (lf 15906218125) (lf 53332690001999) (lf 3326271) (lf 15906218125)) (node (lf 1107986675349635222) (lf 66528037642343) (lf 123157382692916) (lf 1107986675349635222))) (node (node (lf 5570207763) (lf 15906513101) (lf 2023603) (lf 5570207763)) (node (lf 12148088997) (lf 52232641372183) (lf 140204511707358) (lf 12148088997)) (node (lf 26941189333009) (lf 14967070935) (lf 3178845) (lf 26941189333009)) (node (lf 1126003273486450842) (lf 16712016041) (lf 131956428636256) (lf 1126003273486450842)))) (node (node (node (lf 4630814725) (lf 5704884293) (lf 69826438291503) (lf 4630814725)) (node (lf 116560313360530) (lf 13893165199) (lf 17114783975) (lf 116560313360530)) (node (lf 1384489) (lf 136354476007636) (lf 3244321) (lf 1384489)) (node (lf 3557187603) (lf 1892579) (lf 3219847) (lf 3557187603))) (node (node (lf 13355835527) (lf 127008023109831) (lf 62129856946257) (lf 13355835527)) (node (lf 2214764553) (lf 123709085556881) (lf 8523833435) (lf 2214764553)) (node (lf 12483674284) (lf 12839366271999406669900) (lf 3309867) (lf 12483674284)) (node (lf 6936804533563976614036) (lf 495453140528414758) (lf 2031736) (lf 6936804533563976614036))) (node (node (lf 92368641532036) (lf 181425459019852) (lf 811091) (lf 92368641532036)) (node (lf 158336117121040) (lf 51132995624981) (lf 1139548161054572732) (lf 158336117121040)) (node (lf 7449485359) (lf 69825364418639) (lf 3293509) (lf 7449485359)) (node (lf 12416622761) (lf 66527500754985) (lf 123159530176596) (lf 12416622761))) (node (node (lf 10403111059) (lf 15906480269) (lf 1859763) (lf 10403111059)) (node (lf 12148056197) (lf 51682885550102) (lf 3187075) (lf 12148056197)) (node (lf 11215841098488869093392) (lf 17114587351) (lf 3211615) (lf 11215841098488869093392)) (node (lf 1423205656064114732) (lf 68727060930605) (lf 136354877866086) (lf 1423205656064114732)))) (node (node (node (lf 11074183301) (lf 13758931077) (lf 140203907735783) (lf 11074183301)) (node (lf 5838659591) (lf 6510223439) (lf 2023655) (lf 5838659591)) (node (lf 468400752277356552) (lf 8255152219) (lf 3195173) (lf 468400752277356552)) (node (lf 12148170899) (lf 1099008067021586628) (lf 123154966773776) (lf 12148170899))) (node (node (lf 22541129293831) (lf 126458200121478) (lf 4169459615997977296944) (lf 22541129293831)) (node (lf 2147647496) (lf 5839167571) (lf 16980598971) (lf 2147647496)) (node (lf 7315267629) (lf 139103322218715) (lf 3309873) (lf 7315267629)) (node (lf 9002857884217955877012) (lf 131407143297191) (lf 116559507521576) (lf 9002857884217955877012))) (node (node (lf 11745222791) (lf 5436448837) (lf 2023669) (lf 11745222791)) (node (lf 15100813457) (lf 50583239688212) (lf 2089087) (lf 15100813457)) (node (lf 7449600047) (lf 140202833862875) (lf 3162443) (lf 7449600047)) (node (lf 16711622825) (lf 7584161833) (lf 138552693194836) (lf 16711622825))) (node (node (lf 1220629) (lf 6375989319) (lf 2040053) (lf 1220629)) (node (lf 56628003282983) (lf 8191327264458147414166) (lf 3260675) (lf 56628003282983)) (node (lf 11879702673) (lf 53332689952801) (lf 3228003) (lf 11879702673)) (node (lf 12685058221) (lf 16175177901) (lf 138554572243056) (lf 12685058221))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x742303c22b05e1 0x7020e4c1c908de 0x7320dbc1b708ce 0x12c427241c18336) (w 0x182615f82f283a3 0x182e264845305b1 0x1362306c45309c9 0x6b226cc4dd08c2)) (q (w 0x8ac17b44dd8116 0xe8c23183a88c1f 0xea60b480648747 0x184623784770785) (w 0x121c25e83fd09a5 0xba423282e28c27 0x134c23982e485c7 0x12ec26942e9890e))) (q (q (w 0xafc16d4465890e 0xbfc23683048c2b 0x68c0d080c285ff 0x174c1fe85d4860b) (w 0x185e06e85f08bab 0x12aa30cc4bb09ad 0x1582255c4ad08be 0x122430c44ad8b2e)) (q (w 0x1204252461b8402 0x187624d81cc894b 0x138230fc47d0951 0x188e178862188a6) (w 0x4da312c4bb09a9 0xff426c46278306 0x140e28185108c53 0x144623e84870bb9)))) (q (q (q (w 0x95c29b857b0acd 0xa1c311462b8262 0x80426b42838506 0x141c29c42878912) (w 0x42c0e445398262 0x18b60d181cc8c47 0x1432317c4bf026d 0x41c0e4450d8b26)) (q (w 0x18ce15f82dc8c63 0xc9231ac4b709c9 0x116c16e4325897a 0x14de29b81308c6f) (w 0x133231cc46709a5 0x116c0d6463b88aa 0x18fe1a882f08c7b 0x13ea320c2ab0709))) (q (q (w 0x1429986438b26 0x13dc2a9821a8c8b 0x4da323c2570abe 0x158a0fec1fd040a) (w 0x81612b80050c86 0x1412321c3f3073d 0x67c03e45058a0e 0x141e0d0847a80fb)) (q (w 0x1322324c1a1026d 0xaac1c0464b8962 0x22c22d81ae8c9b 0x7c4108464f85b6) (w 0x194e15583868ca3 0x1124145840104b9 0x524223428b889a 0x11fc2534401889a))))) (q (q (q (q (w 0x19562618136889b 0x1441ef82ab049d 0x19661ef811c8caf 0x13ee27e84fb0009) (w 0x84227ec1610419 0x26c05c465b82c2 0x197e13384c88cbb 0x157c27b858507f1)) (q (w 0x19240e6466184ae 0x6e2332c1110cc7 0x42409b46678336 0x191632281308213) (w 0x4c2334c051049d 0x114c26445338a66 0x144126466b85b6 0x19be06980be8cdb))) (q (q (w 0x4da2b1c56304ad 0x114c266467183f2 0x774253467385b2 0x19de31b81ae8ceb) (w 0x6ea33cc01f0375 0x22c0d7467b8296 0x19fe04585aa8cfb 0x166a340c1d90ccd)) (q (w 0x19d22cdc051009a 0x12c05f44918922 0x19d623e86748097 0xe82341c1d90381) (w 0x11542724685880a 0x13dc27a80048d0f 0x13de04d82f689eb 0xe0a344c08b0c29)))) (q (q (q (w 0x364105468b8692 0x1a3e2a582068d1b 0x13aa348c2bf05e9 0x21c05f46938976) (w 0x88611083a48d2b 0x6b231dc63b0359 0x89427b46978326 0x1a6604d80ce89ef)) (q (w 0x17062e083510b99 0x1b403582710571 0x1b6165830080d7 0x7ae0f681eb08f5) (w 0x7b61fb81f50995 0x9c612b84ad0aed 0x19c2032c16500c9 0x3dc0de42b983fe))) (q (q (w 0x19c607081b0895b 0x18ca32cc0510cb1 0xabc221469b8116 0x1a7e028811c8d3b) (w 0xbd4350c4570769 0x83c0bf82b88d47 0x1d404a46a58426 0x1aa6157824e8d4f)) (q (w 0x12a2355c40b09c1 0xbf2356c481061e 0x19e434046af86c6 0xd9427646798336) (w 0xf9425346818942 0x1ace1b684ec8d63 0x18aa35ac2950865 0xee235bc415082e)))))) (q (q (q (q (q (w 0x11fc25446b988ae 0x1af625884e08d77 0xe3e1588363071d 0x84a35fc2af04a1) (w 0x1740b546c182c2 0x135c1a2809482d7 0x1b0e24d81ca812b 0xe9a036c30900d9)) (q (w 0xff426a46c587e6 0x1b2620586bc8d8f 0x6e2365c3cb07e1 0x942366c46308ee) (w 0x141400246cf842a 0xf8c24e83c68a0b 0x13c12846d1872e 0x1b560c082b88da7))) (q (q (w 0x12b2360c6c10395 0x8ac17a44ad891a 0x1b6611583ba8daf 0x13ac36dc1670395) (w 0x110236ec49b0976 0x70236fc2af0816 0x19ec0de46e1893e 0x1b8e07d81c88cf7)) (q (w 0x722372c40b0879 0x12bc26d46e782c2 0x126c0e044db87e6 0x66c36e81fc8dd3) (w 0x1bae32a84ea8dbb 0x1bb62ce81750bb5 0x129a377c0dd0425 0xe40e543eb87d6)))) (q (q (q (w 0x1bce1a282e48de3 0x4da37ac1630ca9 0x1a4a37bc20303f6 0x84a37cc6f702c6) (w 0x12c427146e78dce 0x13b421286548df7 0xff417446fd89e2 0x84c36a820e85d3)) (q (w 0x1c0623883a68dff 0x804107470389a6 0x13bc23484f08e0b 0xa6e14d83a889df) (w 0x1a0a01ac03500c9 0x7543744065892a 0x13c605486228753 0x19e2311c4850d09))) (q (q (w 0x122c110467983b2 0x1a0e24287028443 0xa0a332c49f0cc9 0xf4436f428386ae) (w 0x140628080048d0b 0x1227cc4f90009 0x14bc098400589fe 0x14be298813089ff)) (q (w 0x662098c5350261 0x157c12b41998a86 0x14d62b082568a63 0x95a2a1c56504ad) (w 0x15a412b455f8ace 0x15862b682c884af 0xe52164c56b0591 0x160c1ca45658afe))))) (q (q (q (q (w 0x15a62c083948acf 0x142a1cac57d0729 0x1654292450b8b2a 0x156e2ca855a8a4b) (w 0x14c227fc59509fd 0x165416445318b2a 0xe562ca83948593 0x13e228fc5970a3d)) (q (w 0x165c29744f98b2e 0x14d62cb85348a5f 0x14a2290c5930a41 0x164c2aa45298b26) (w 0x15962c985648aab 0x4c2002c58f0009 0x163c2a141318b1e 0x14662bd85188a87))) (q (q (w 0x15ca2abc57b0aad 0x15ec2bc456b8af6 0x14062bd85008adb 0x153a2afc57b0abd) (w 0x1544296454f8aa2 0x146e2a8851a8a5b 0x13c22a0c5510a81 0x120c33c44f183b6)) (q (w 0x154633281c88907 0x3940cb81950c89 0xf1a2b9c1b1035a 0x15ee0868579893e) (w 0x13ea2bec22b0ba1 0xbdc163857f845a 0xf6c34e458185e6 0x13bc0a386f48b07)))) (q (q (q (w 0xddc109820f09da 0x1be4109458f8932 0x1bdc0bf82128b27 0x164c1074595841e) (w 0x165e20484e28b27 0x812332c01f0371 0x94233cc2c30582 0x18dc0d6469d8556)) (q (w 0x135c0a4862e8c6f 0x404322414989b2 0x12ec276462f81fe 0x61c0bf81368c8b) (w 0x18d61a686348dbf 0xa8e15182a904ad 0xaa605080050a1d 0xfee2af858707f5))) (q (q (w 0x754287c0ad0399 0x1972374c4a10336 0x12fc26b465d81a6 0x136e26d84e08deb) (w 0x73237cc32705b5 0x14405e470383aa 0x1c26205843a8e0f 0x1332385c07f05c9)) (q (w 0x1264279470d896a 0x294055800c8e1f 0x5540ab84e2814b 0x5540ab84e68157) (w 0x5e427f853a8e23 0x66c0ea81ba8e27 0x8340ff86fc8e2b 0x4f4267471783aa))))))) (q (q (q (q (q (q (w 0x14fe2ab853e8e33 0x16e238dc02d0771 0x80438a471d8402 0xac38d471f8912) (w 0x122410086668e37 0x81c271472183aa 0xc7403782c88e47 0x11d426b406f85ae)) (q (w 0x1c9624481bf05af 0xb9a393c41f09dd 0x66c38147298596 0x1cae14f824e8e07) (w 0x74a396c051017d 0x4fc38c472f8222 0x1cc625087028e33 0x138a399c0910019))) (q (q (w 0x164420c47358972 0x108408883c28e6f 0x1c5c0c486fc8e73 0x29418047178936) (w 0x604375473b8942 0x12fc26a46eb8312 0xd4c1a6855e89ab 0xb2c18582e48e7b)) (q (w 0x6240c081368e7f 0x62604787328303 0x8d2332c6650375 0x1cce128824b0086) (w 0xed23a0c5570b0d 0xeda3a1c27d04f2 0x12bc22884f30812 0xa5411e4745899a)))) (q (q (q (w 0x1d2604d81c88e8f 0x164a3a5c49b0d25 0x60410945938936 0x1baa3a6c20f03f6) (w 0x8f2375c497083e 0xa4e18183010526 0x17123a7c40b09cd 0x61c105475187aa)) (q (w 0x1ae635c8606830f 0x183c04d81c901f6 0xb9a3a9c22b07aa 0xe5c1d0439d873a) (w 0x1d5e04884ac8eab 0x192181c2cb0605 0x1bc60cd84950de2 0x72c03a80390019))) (q (q (w 0x22c16d4039839a 0x1d6e20884e08eb3 0x1d7604e809f0a09 0x1d7e2b182570b02) (w 0x89c141c2830511 0x1b7c10542898822 0xd1426c476181b2 0x1aa602686a88ec7)) (q (w 0xb6a3b2c0df0b29 0xb923b3c31b0642 0x12043b4c2e10042 0x1db606e838a8ed7) (w 0x1dbe180845f05c9 0x13a624b841f09d1 0x1dc61fe848509a5 0x108c1b4c36909dd))))) (q (q (q (q (w 0x1dd61f0824c8ee7 0x6de07781e1036d 0x1dde211837909dd 0xc02026c04d017d) (w 0xfaa3bcc4930616 0xec18043eb88fe 0xb2c185830185fa 0x2c061477b8926)) (q (w 0x1c00580928efb 0x11a423983008127 0x1dfe20586fa8603 0x113a3c0c36d0719) (w 0xff426a4783831a 0xc961ae832489ab 0x134a363c4850d8d 0x9bc170878588e6))) (q (q (w 0xe1a135c48704d6 0x12ec363426f864e 0x1e2614784488f0f 0x13ca3c5c4a103a5) (w 0x121c170478d8936 0xd14232478f868a 0x1e4e08681ce8f23 0x1e560cd848d0379)) (q (w 0x1e523cbc1d70375 0x10ca3ccc1d701de 0x6740dc443382c6 0x5ec313419d81de) (w 0x189e24f81ca8373 0x95a3cdc4970781 0x141a3cec2690636 0xc3c2524507893e)))) (q (q (q (w 0x1e7e01180f8894b 0xed41dc815d0205 0x1e861cb857a8207 0x1e8e12780b50709) (w 0x14122c7c0dd0b1d 0x19ca3d2c085011a 0xb3c19246738662 0xf6c2fa4325867e)) (q (w 0x14143ce47a787aa 0x13340d684cb0026 0x64091479d8356 0x7d426647a9803e) (w 0x1e861f387a08f57 0xbca3d6c0ef0e41 0xfbc25346218c42 0x1ec624b86928f5f))) (q (q (w 0x88a3d9c2670495 0xcc430a47b584ea 0x12340fc819c8f6f 0x34c345419d83c2) (w 0xf0c14a823a8d17 0x77c3d747b98af6 0x8ac32b41df892a 0x109621286f68f5f)) (q (w 0x1ac23ddc28d0721 0x1bca358c1dd08fa 0x1bce16584870612 0x1bc239fc4810e7d) (w 0xb2c3bc46f183b2 0x9ae136826a8ef3 0x184a136c48509a9 0x75437f44d58682)))))) (q (q (q (q (q (w 0xa261ab82888c27 0x1e02a800700ad 0x15604b80090131 0x15e1e2846b0791) (w 0x95a04bc2a10511 0xe7204cc329065e 0x135c26c872508e6 0xe761f087508513)) (q (w 0xf1608080410235 0xbd213ac27509b1 0xf2611582c7013a 0x1912189c3130715) (w 0x8ac1da446b8936 0x14d42bb835a8dff 0xcd432f82d88e4b 0x1ef609d80e88ea3))) (q (q (w 0xe023ddc7bb0715 0xd9418347bf8662 0x76c0e447c18932 0xc7419083808f87) (w 0x54c0ae84408f8b 0x1d6e229875a8f8f 0x1e5a2b0c3210ac1 0xd5427047978336)) (q (w 0x65426e47c9896e 0xe14130838289bb 0x1f362a185708f97 0xe5c08683e70785) (w 0x39c28085228f9f 0x1f4e15584408fa3 0x1a4a139c27304e9 0x119c3624275884a)))) (q (q (q (w 0x11d431c442588ee 0x1b1604585ac8c73 0x14c6298856f066d 0x6ac0d680130fa1) (w 0x138413d843a8adf 0x75c33347d18822 0xd3c1a585628ccf 0x187408386488fab)) (q (w 0x53c02d46498392 0x53e10b820480b7 0x1f3a3c9c49f0f25 0xcc416d47d7893e) (w 0xce019823a8fb3 0x158a3edc3e30785 0x22c05d47dd8aca 0x1f861fb862a8fbf))) (q (q (w 0x1f8e0e4809b0d45 0x13aa3f2c22b0495 0x37406747e7892e 0x1fae02886ce8fd3) (w 0xf2c27bc4f703a5 0x1e7c1cf47ed893e 0xb1c22e47ef8742 0x1fc62b2845c858f)) (q (w 0x1da23f9c3e10d3d 0x1da61a284870596 0x72a306c60d0c0d 0x8ac35c446788ce) (w 0x1fd6028811e8d73 0x132a3fbc5390b21 0x1e8c17b47f98962 0x1e8e155822b07a2))))) (q (q (q (q (w 0x14ae08185010a55 0x1fee30384570dfd 0x1ff615583510701 0x8f231bc08b0c6d) (w 0x7c07c47ff806e 0x200e19583809003 0x8123a9c3510ea5 0x6540d548058102)) (q (w 0xd4c20a84e0900f 0x202e27f85849013 0xa941288265070d 0x9e43ad82f0901b) (w 0x14dc28c80d68eb7 0x14be297868e8a33 0x472347c05104a1 0xc6c264480f82b2))) (q (q (w 0x2c430a48118966 0x7cc26548138c12 0x4f431544cb896a 0x205e01d823a902b) (w 0x2066220813f0875 0x10ea40dc1db0425 0x13261fa84c904c2 0x1a5a036c0ad00d9)) (q (w 0x1284036469783e2 0x1d4615f875080db 0x15ca40ec2af0f8d 0xeda40fc1b101c6) (w 0x102c355882188a2 0x5640af83b69047 0x209e19884cc904b 0x13ea414c1450885)))) (q (q (q (w 0x27c05d482b811a 0xdb4235482d8082 0x20c600b811e905f 0x1af2419c31f08b9) (w 0xd5c17888358502 0x150c2b88338906f 0xea61d485ba8ae3 0x41241cc49f0e05)) (q (w 0x20ee08d811f02a6 0xd3c05c875d0131 0x20f615f82db06fa 0x1174074812f0331) (w 0x149c291831f1076 0x159c02882270ebe 0x2743ae84f90a02 0x66613282f1013e))) (q (q (w 0x3a408e812d0209 0x662074c83b0f7a 0x7220ccc2f10456 0x5c08d80fb03aa) (w 0xb740cc85678022 0x182404d81a505b6 0x8ac07447bd857e 0x13e428085270a46)) (q (w 0x27c3de80890166 0xafc30482f1013a 0x9ec12b47bd834a 0x20fe177875d0cd2) (w 0x1ef43b3809b0ace 0xafc16d82dd04ca 0x210602880ba8acf 0xd541d445678ace)))))))) (q (q (q (q (q (q (q (w 0x842421c09b107e 0x1c7c2dc484582da 0x192c13382d8908f 0xafc1ad8847066a) (w 0xe1a1adc25504a6 0xd6c04c82d904be 0x14142bb884304a6 0x1fc3de82bf09f2)) (q (w 0x2c404f80830112 0x148c07442538ace 0x8b427c85010a4e 0x20c17a80510456) (w 0x94c15f81a50112 0x91405d40838ace 0x4405f40e985ea 0xb7416d883d06fa))) (q (q (w 0x20c2d44253857e 0x7dc09885468107 0x4740ad80688263 0x11740ca853702de) (w 0xce402c80d7063e 0x9042b4883b01c6 0x66412280bf0456 0x14543ae85750a02)) (q (w 0x13d428484f90a4e 0x182404f82f1013a 0xafc16d82dd04ca 0xcb4113875e80b3) (w 0xb6c16e826500b2 0x16633f82bf05e2 0x1a6044821905b9 0x16604182bf00b2)))) (q (q (q (w 0x9943b3883f01d1 0x16415f82db05ba 0x12c43a8825680b3 0x162044c35506ae) (w 0x1a202cc0830cfe 0x95a02cc059057e 0x4c2034c75d044e 0x47c0ca813d02a6)) (q (w 0x5c33e81b10236 0xcbc198824500d2 0x22c16d82dd0652 0xafc30482f10b56) (w 0x1a433f825280d3 0x74a02cc0590106 0x84423481490cb6 0x16a2034c48509ae))) (q (q (w 0x374189408380b2 0x864113820481d3 0x6660f3845c82b7 0x208a102c0111061) (w 0x44c1e342418dc6 0x4fe09f811e863f 0x1a6034848505ad 0xb5e25c81e509c9)) (q (w 0x5c408e815d087d 0x107c1cb879a8673 0x8ac3ee435b87c6 0x5c4299437d844e) (w 0xcb42b1443f82e6 0x7cc4034509866a 0x95c29681048a4f 0x16aa082c2270456))))) (q (q (q (q (w 0x19c434143a98752 0x14b61fe862903e2 0x151e10b822d02b5 0x17ca2b3c2670885) (w 0x159c12b457588d6 0x99c1fd42a38546 0xe5c20f87da8acf 0x126c2764577892e)) (q (w 0xd5c2ba85f08cb7 0xe7a2bac349069e 0xf8c1cf467188e2 0x3e620280f88cfb) (w 0x72233ec3970cf9 0x45c02c46838152 0x5740ac86fa80b3 0x13ce36d84f28dc7))) (q (q (w 0x16620b5c42102d5 0x63440d479b81b2 0x6f421284ce8f7b 0x6dc077848d03e2) (w 0x1c740db442583c2 0x1f6e06e85b08e3b 0xafc16c82150849 0x1fc38e807f0106)) (q (w 0x185433f86150106 0x3b41ff83a2884b 0x126c37e461587da 0x201e06e820e8e3b) (w 0x84a411c1fb0371 0x20c610781fb0372 0x4dc0d080c503dd 0x1c6c08140c58c92)))) (q (q (q (w 0x19260eb80828207 0x13ca2e7c08b0b9d 0x1e5c0fe84bb0936 0x199a279c4890336) (w 0x1fc129466781de 0xd2404185b909e6 0x13ce32484250662 0x1a4241ec61b0b71)) (q (w 0x1c9430e827f0136 0xcd4324819b0636 0x1862279c4f3084a 0x19242dc84890dba) (w 0x16ac212832709e6 0x19263d085ec89e7 0x5f60be8185026d 0x1b7621283310b61))) (q (q (w 0x94e129808b09e5 0xb7413285750e49 0xc6c15f82530b9e 0x1b7427981a5084a) (w 0xbac16a80e884a7 0x94c19383490946 0x12343334253884a 0x13ce3d085fa884b)) (q (w 0x206a129c2530b75 0x15d640380dd1046 0x20f22e7c8130705 0x173c2d58331064e) (w 0x60c06245cf84a6 0x56a062c20d02f6 0x27415f82f1013e 0xafc045860905ba)))))) (q (q (q (q (q (w 0x173c344832f0652 0x52c26c415b84a6 0x173e129860885bb 0xea2333c4750d65) (w 0x19221d4c5cf0136 0xafc17882250456 0x56c02c85c304a6 0xbac1b680e882b7)) (q (w 0xafc16a82db064e 0xea40ad808b0946 0x89411584f281d3 0xea6207844082b7) (w 0xbc402c815b0b99 0x16612980e9057e 0x15ea074c19b0f25 0x11720adc79308ee))) (q (q (w 0x222129c32d06fa 0x1e6404140898eba 0x103e03a800c86fb 0x6e408387c30f52) (w 0x13c421281f90572 0xdf62d5808306fa 0xdf4279c1e10b55 0x3c282437d8106)) (q (w 0x53e10c814e801f 0x94a2bdc41309c5 0x1f3a129c2bf0962 0x173e24f87a10d6a) (w 0xe32324c69b06f9 0x65c129469b8562 0x22417a42538a8e 0x1d441aa821904a6)))) (q (q (q (w 0x10f2044c2bf0962 0x22432442538826 0xdf43ac805906fa 0x9942b84089857e) (w 0x1641ab835506a2 0xdf434480890c92 0x22637b820e80b3 0x56a1bec10d0b65)) (q (w 0xdf40e4415b87d2 0x151e3a685b486fb 0xfb41fe84850ce1 0x76c1be45718ee2) (w 0xafc178809b0456 0x17fc30b87bc86fb 0xdf4304461786f6 0x654103405980b2))) (q (q (w 0x164041437d8a9e 0x6b40a080e680b3 0x9841254083835e 0x1926051800c84c3) (w 0x4a2338c6b50785 0x11fc0ef40338066 0x1a26076862283bf 0xace15982b704b9)) (q (w 0x112a15bc36b0d35 0xfb41d0436b884e 0x1ed41d0442787fa 0x94e05582528d6b) (w 0xe941d080210f69 0x1b7620586fe8043 0x1b5a3acc3f50fc1 0x5b43424799857e))))) (q (q (q (q (w 0x6dc36680208f53 0xa540be8032836f 0x1e4c0ad81a10c22 0x10a411d4033821a) (w 0x102c11586a282b7 0xcd4196862a82fb 0x1e4e40583f88d9b 0x18da3dac2b50721)) (q (w 0xfbc2264637842a 0x1f3e147825c889b 0xf2a3f0c29d0495 0x76c2ba48078476) (w 0x7940a081308aeb 0x20c425d80c48283 0x8cc35140c583b6 0x26c120480b813e))) (q (q (w 0x1b9c044481385e6 0x13ac14c86448113 0x35402546458976 0x77418884a88097) (w 0x11f417582d51037 0x3642ca482386f6 0x26c06e808881b3 0x21022cac6090113)) (q (w 0x53c12646098116 0x182404f809d05de 0x1442ca835706aa 0x12a417582d50622) (w 0x1b5a2cac47d03ba 0x17142e180898112 0xafc35881dd0b2a 0x206e23e881a8b2b)))) (q (q (q (w 0x73241ec0890ba1 0x66c38f84830d4e 0xb54358883d0402 0x165440d81dd057e) (w 0x77c17582d51046 0x59c0e441df892a 0x165624a88228907 0x129c1f280890bf5)) (q (w 0x22623e85f303ba 0x206c04484bb0d65 0x77c15f82eb05aa 0x10c2044c4950b2a) (w 0xf3433a41df82ce 0x9ca044c4950112 0x8c3cf82230406 0xff41f1839f0742))) (q (q (w 0xe92011c397090a 0x3e6242839f01f2 0x3dc2cac2730445 0x1a9e37b82108ceb) (w 0x16d2136c26d0301 0x1ec2358c5a907ba 0x492359c6f70856 0x3bc34481b90212)) (q (w 0x19d2084c397033a 0x8c1d0839f0402 0x171c242839707fa 0xe7a0cec3cd073a) (w 0x109c1fe80f10b2a 0xf340dcc485072e 0x165633883c6884f 0x33c06483610609))))))) (q (q (q (q (q (q (w 0x20c432e86308193 0x180606286008cbb 0x18cc10a86f90ae1 0x76c32e4671857e) (w 0x22604485b68cbb 0x6e422484210ded 0x174c2e885d5031a 0x173a0dcc3cd098a)) (q (w 0x137c33887a70cba 0x1641ed83e1033a 0x6740dc808b05aa 0x1641f083db07aa) (w 0x6da262c2d50112 0x6740dbc1e101de 0xf84100848905aa 0x22402c83cd07b6))) (q (q (w 0x3142fd44c5898a 0x6741ea8601084e 0x1641ed83e1098a 0x1bda062c2d50112) (w 0x6e404580c50cba 0xf6c1f0819d07aa 0x31616a808900b2 0x3142448201036d)) (q (w 0xf841ed83cd033a 0x22616a808900b2 0x1a4a062c3e30ea9 0xd24235419d8862) (w 0x6e61bc825c836f 0x109e26984710fdd 0x2f2262c26307f5 0x19140ce40418082)))) (q (q (q (w 0x101416e8622833b 0x17461ef87d285bb 0xb4a2e9c49f0e5d 0x6b203dc07b0646) (w 0x1ec0f742d38d0e 0x47203dc1a10a0e 0x5a44034045808a 0x16a02fc06300be)) (q (w 0xc243b4405b84ee 0x3a60eb80e880c7 0x1b920b4c49f0e71 0x76c41841d7879e) (w 0x4261f3810883df 0xca02fc16500bd 0x8b4082403387d2 0x9de13d875a820b))) (q (q (w 0x11b417083990955 0x11a41a284d3061e 0x422191c47d0d5a 0xf642fa410983c2) (w 0x11d40e941e187be 0xa5440b44ab88d2 0xce3eb87a10066 0x7f22eac1450879)) (q (w 0xad413984470842 0x3141cf80f70446 0xff424483e3072e 0xe7e3fb841c84e7) (w 0x17ba20ec0e5035d 0x1fba210c5c307ba 0x52e1cb80c50296 0x26c1e3847703a5))))) (q (q (q (q (w 0x127c31f82f3044a 0x1bd409b444786a2 0x135a0fec48903fa 0x6ba244c47108c6) (w 0x27c1794601832e 0xff40a586288c47 0xd1c12e465d87c6 0x77419146718682)) (q (w 0x170233ac5ef0bb6 0x12422e0c34908d6 0x1acc30c43e587ca 0x8440bf81488923) (w 0x1acc243861882ff 0x1d7c162863e8c33 0x1734024829f048e 0x1f2c1c283270922))) (q (q (w 0x121c2e080bf0706 0x224175872d0b7e 0x1bdc088816a8b83 0x16642da818f0422) (w 0x19143fe85ba82d7 0x16b41a3834104ba 0x224193849f02d6 0x11d41a887ec831f)) (q (w 0x135c2d381630222 0x12240bf82110292 0x54440f41638922 0x58c0f886f70b56) (w 0x2242d68487105a 0x16a406a80d3031e 0x44409b41638b82 0x169e072883a831f)))) (q (q (q (w 0x145428984f90a4a 0x170604485ac8a4b 0x135c0a481110955 0x58c2d841498422) (w 0x11dc02f80c882c7 0x17e0a486f70ba6 0x121c24f82eb0136 0x3742d48841068a)) (q (w 0x1ee2064c5c102c6 0x1f0a0a4c10d093e 0x76c0194163821a 0x15c30884f68067) (w 0x111c22984e10812 0x16b202bc49f06a2 0x26c0b14447868a 0x3240f780d30172))) (q (q (w 0x4341f380568193 0x58e0ca81ac80af 0x10241e584770c4d 0x127c17b8621044a) (w 0xb7616e842689ef 0x1842213c3db0875 0x972222c639088a 0xc54174421d843a)) (q (w 0x17063ed81ee85d3 0x35c13381750b05 0x2f427d85250ac6 0x1a3c33482ef045a) (w 0xd543ed838d053a 0xbbe04b80510692 0x158c17382a70fd5 0xbcc2c082bd058a)))))) (q (q (q (q (q (w 0x26c3ed805e857b 0x111c04b82ef057a 0xbac2d485b10b6a 0x127c24383ab0112) (w 0x21c03f85c10d62 0x197202fc0c90102 0x121c04485b1088e 0xaf202fc05f0b82)) (q (w 0x25c3fe80b1064e 0x1ac41a8807f0c82 0x121c04385a90b6a 0x15e064805f00ae) (w 0xaf61bd82eb05d1 0xe0c06980d502d5 0x10d41a882bd064e 0x32403f805f00ae))) (q (q (w 0x15e2db80890b5a 0x93202fc0b704a1 0x27c02040c984be 0x15e02b85aa8083) (w 0x15e02b847d07c9 0x16ea0b5c3df0d1d 0xde43c6405780ae 0xd041a3825d0852)) (q (w 0x16b402b84bb0c32 0xb1417940578112 0x14e439b42bd86aa 0xbbe24280c485d3) (w 0x18c2179c49b0c89 0x11ac0ed819d018e 0x9d2063c49b03de 0xf8c0a5419d8936)))) (q (q (q (w 0x11e40e5414b87fa 0x115c178437988da 0x6760ce8786888f 0x97213ac2750f0d) (w 0x12f410e446d8806 0x14b2292c7710ae2 0x15c624382e700fe 0xac434d82990895)) (q (w 0xe9c40082e68533 0x1bdc0c0836a85cf 0xd7c274436b83f6 0x1606338852489d3) (w 0x1d2c1a484090ff5 0x121c24885ed08d6 0x108417985f30ce2 0x124406344218be6))) (q (q (w 0x10842f984870ce2 0x11b41af846a8843 0x1dc061446b8f22 0x12a203bc0cf019a) (w 0x1e3a248c49503ba 0x11a425244a988e6 0x135c1cc84a8894b 0x12a61a284870ec6)) (q (w 0x87423687850f1d 0x12922e0c345090e 0xd1424384d70952 0xf442e244a5861e) (w 0x8a254c1e10b8e 0x6742dd402384e6 0xe14069807684e7 0xdac14e8291051a))))) (q (q (q (q (w 0x11cc1fe8571043a 0x1dc431484bd097e 0x1f8203bc27306a2 0x60410a844b0afa) (w 0x804101814b05ce 0x11c431483fd090e 0x1dc3b884bf08e6 0x1dc425784e10812)) (q (w 0x19c203bc27306a2 0x9b4225414b86d6 0x1b1c25784e10812 0xa741a883fd0296) (w 0x1dc193814b8702 0x1fba03bc27306a2 0x18a423882030402 0x52a0c0c3fd0ee2))) (q (q (w 0xf340c0832706a2 0x1de243827300ee 0x16c20a5c22b0cd9 0x10bc277407780ee) (w 0x102c2da41818dee 0x11b2139c0570b66 0x12ec32d82f306e2 0x16aa146c5bb08ca)) (q (w 0x60412e436b8402 0x16ec1a383410372 0xbcc12e4181851a 0x135c1a086250806) (w 0x16ec0c084870976 0x6e61a886408303 0xa361a886410b69 0x188422a80b10359)))) (q (q (q (w 0x7c41a8827309c2 0x604146836b0402 0x114c409427380ee 0x114c303428d8d56) (w 0x6e42e343418d56 0xc54385872c8373 0xc9c26b84730946 0xd4424382eb0706)) (q (w 0x1dc0c082730372 0xd1e08986268373 0x13641f988450885 0xf7415587fd064e) (w 0x60403b85b50b52 0x1de0dc80d304e6 0x16c20c0c4870511 0x1f3419d407780ee))) (q (q (w 0x9ce023875c8373 0x1062023c0470d29 0x1da144c4e102be 0xe5c1f8433b86f6) (w 0xfcc07083a70746 0x1b4c221811f042a 0x145a1b5c175009e 0x114c355438389f6)) (q (w 0x115c08182f6874f 0x158a081c6070456 0x114c16285291012 0x1492081c6070206) (w 0x112414e828f04de 0xff41f6818d0f06 0x92c008821a84df 0x2042824011849e))))))))) (q (q (q (q (q (q (q (q (w 0x674063428f810e 0x115c17683b4818f 0xbb60ed8592833b 0x31e02b80c70675) (w 0xcec08b81030b75 0xcea063c0c70f96 0x19042fa410384de 0x31e02b80c70206)) (q (w 0x31c1a881b70b75 0x40e11283ba818f 0x31e19d87ad018d 0x31c06982ed0675) (w 0x76c0698546836f 0x16ea137c0c70676 0x6dc13781db051a 0x34c17641b78676))) (q (q (w 0x16ca137c3510b76 0xcec02b826f036e 0x13c40c440c7818e 0x121c06382010f2e) (w 0x6de3d380c78676 0x1f3a137c3db0b69 0x1e0c22484d504d6 0x128c18a83fd031a)) (q (w 0xcec1bd82eb079a 0x15a063c1b7018e 0xa5411d803b01d2 0xcec06387d70f42) (w 0xadc10e40c785d6 0x1d8c10180dd05ce 0x134c23984bd08e2 0x1dc1a2848707fa)))) (q (q (q (w 0x1dc1fe87630402 0xb741f9842681d3 0x3741c68393053a 0xd0420583490dfe) (w 0x17142e3882f0b9a 0x3a41f886b1090e 0x6de03b83450946 0x3e2135c2f308d5)) (q (w 0xe4c0808257001e 0x97c04b86ff0776 0x52c1e48669042a 0x16d420587c90456) (w 0x16cc358826b0b76 0x1dc25180e907e2 0x374066400f836e 0x7f41a080610692))) (q (q (w 0xd142e6825d0312 0xe940da820e80c3 0x52c396821501a6 0x18403f82010912) (w 0x10142da808f0186 0xfc424381810806 0x12f425f861b0946 0xd1414382010ec6)) (q (w 0x3a43588077001e 0x2ec04d870280c3 0x1714028818100fe 0x804143846900c2) (w 0x3e0078077068a 0xbda030c0a903a5 0x14aa054c09f0466 0x1f0a061c22b0792))))) (q (q (q (q (w 0x3361dd809b01f6 0x6343c187890b01 0x1082074c3ed07fa 0x3e606385f305e6) (w 0x67411580cd0dad 0x76c07c840b051a 0xf5406380e90bde 0x17b2066c00f0aea)) (q (w 0x3c06380cd0aea 0x31e0c5868c801f 0x3a030c11300c1 0x42402b40cd80ae) (w 0x60203bc077001e 0x1dc06683450402 0x66c0ea803880ef 0x33403b8091093e))) (q (q (w 0xa54218400f801e 0xc1c0b383bf0073 0x13b427784730956 0xa2c09b40778936) (w 0x130426181690782 0x107c37587e708e2 0x33623f83e48123 0x1242074c3d70769)) (q (w 0xc1a07cc30d08fa 0x11fc2484109847a 0x5a6250850e82cf 0x7320c0c2cb062d) (w 0x18f416d418983ba 0x6de13383f8833b 0x7f63a1827b088d 0x8ce10786d50ddd)))) (q (q (q (w 0x96412d87710575 0xe2c06d8389097a 0x128c18940db867e 0x3742d7800f067e) (w 0x9ac18485ac84d7 0x5943f440db81b6 0xf40e9416583a6 0x17436f86a684d7)) (q (w 0xa6c222878a8517 0x8f414582bb006a 0x2b40678307006e 0x128412c825b0182) (w 0xcfc1c68325059e 0x119a01ac0dd06ba 0xd7c32d403788be 0x33e1b080da8183))) (q (q (w 0x1a1201ac0350b5d 0x1d342ce86750dda 0x17742ec85e10eca 0x17f206dc08906f6) (w 0x1d3410985a30f52 0xc8c2fb86030eca 0x1a640be40db81b6 0xe3415d828b02fb)) (q (w 0xf642fe83410692 0x7742fb86030ee2 0x30412c825b01b6 0x144426b81fb01ba) (w 0xcfc14380570112 0x172206dc035097a 0x7bc2df41fb83de 0x12540ee861f061e)))))) (q (q (q (q (q (w 0x22406e80db03f6 0xd404480cf006a 0x33e0ea8704806b 0xd241c6829102f9) (w 0x17dc2fe86030682 0xbcc3dd830f0952 0xd143b884d308da 0x33c02b85ad001e)) (q (w 0x36e0f78035090a 0x82410e829907e1 0x1b0417382dd03ba 0xd410186f709a2) (w 0x11c4230846903de 0x11cc1a280cf08ea 0x8443d485a282fb 0x17dc30185fd02fe))) (q (q (w 0xd140be84a50c52 0x15c25d8461001e 0x37406d85ad019e 0x11a403a8094819f) (w 0x64427e81cb0392 0x804079820d04da 0x1c7c390801f0336 0x170200fc1d50eca)) (q (w 0xc24031873b06c6 0x16b401a85af0596 0x2242d74063819e 0x1024365409580c6) (w 0x13f40e540cf844a 0x25407c85b681b7 0xe5c0c783ca81f3 0x5fe2cd80be82fb)))) (q (q (q (w 0x1a418281650ded 0xd9c06e80ad0196 0xd604a84a1006a 0x15d4242801f0b55) (w 0x47401582a880d3 0x844028816d0176 0x116c16181ad03e2 0x16a432780e505b6)) (q (w 0x7c01a867f064e 0x18c0448575090a 0x8c1ce403580d2 0x37c0bf40238d62) (w 0x19fc011803501a6 0x15d416a8485003e 0x139a00fc06301f2 0x1f92011c3530822))) (q (q (w 0xbec11f403587a2 0xd6c01e857680c7 0x1a6157836a807b 0x181a04ac3510681) (w 0x702065c2c506aa 0x1ef207cc0bd0136 0x3c2eb416581ba 0xff4177416d8112)) (q (w 0xb1418d82f082ff 0x6461328260831f 0x20aa0e0c27106b1 0xb0c16d41ef810a) (w 0x102c3f14085810a 0x2dc367872883f7 0xfd430540b780fe 0x131c0d64201842e))))) (q (q (q (q (w 0xd54311421188aa 0x20419b8501058a 0x85e2b580870116 0x80211fc0dd0f01) (w 0x1b6c0be4201866a 0xb1440882f082fb 0x96e22982f484b3 0x30a130c08109f1)) (q (w 0xe1a061c0490086 0x1242136c2a50666 0xfaa138c30f0902 0xc1a143c49503ba) (w 0x8dc357428b8942 0xcf43b74291893a 0x1ed214cc2cb06ba 0xf842e6429b8686))) (q (q (w 0xaee1f087f4856f 0x872167c25f0435 0x4ec0d8421d86de 0xcf412e413b827a) (w 0xac415a825c85bb 0xe2c1c8835d05cf 0xeec07d81fa85db 0xa5e14b87fe83f7)) (q (w 0xbb41c7829b05b9 0xdd410e429b8612 0x12540568188843b 0xf7c0b984428313) (w 0xa2e056828a82e7 0xb76024804309f5 0xf61ad803d0475 0x71e23c81c7060d)))) (q (q (q (w 0x13920c3c1870aa1 0xa0412542898512 0x92e1a9829f09c2 0xa061a9829f0701) (w 0x73a14fc4990df9 0x68e25081a3014e 0x73e3bd840f0ef1 0xbb612782cf0499)) (q (w 0x1cfa177c4c109d9 0xb2c185876b039e 0xbce16e8562839f 0x32130c08704c1) (w 0xc603a80190062 0xb3a0fec27903f9 0x5c0a181b70e82 0x6ec0e1807c84f3))) (q (q (w 0x1ad41d2407d8336 0xe5c03d86e10366 0xb342398009091a 0x8ea004c07905a2) (w 0xf0c0e98295014e 0xe5c0cd800b0af2 0x6d40104079893e 0x1f404780750dc2)) (q (w 0x11ec0f581e900f2 0x66c1cb849f0012 0x23c0104009891a 0x3cc1d0814d037e) (w 0x66c1cb8111026e 0x74a03cc009091a 0x127c03c819b00ea 0xe840a681be80f3))))))) (q (q (q (q (q (q (w 0x174a03dc48d01e6 0x1e403d81370146 0x260cd83970012 0x123407b80210959) (w 0xe5c0ea8347001a 0x162010c0090336 0x1ee301807987c2 0x44c2bc803b03a5)) (q (w 0x3dc110800c80fb 0x66c1cb807d001a 0x2624f80210012 0xc7a010c0510ee9) (w 0xe3203ec49f0472 0x28e14e82490cde 0xef40cd81d50c4d 0x5f415c40098012))) (q (q (w 0x75438a867b03f2 0x24246819b093e 0x18624f806081e7 0x7fc0be40f78336) (w 0x3433281f90572 0x3cc07b883900ea 0x12340cd849f03aa 0x98c3d940098012)) (q (w 0x1af203ac1910c96 0x18a079c1d102be 0xd9c03640638076 0x30626080c080db) (w 0x185a07bc3090531 0x126c0484111803e 0x44e1ec814a8123 0x18020a5c3d10db9)))) (q (q (q (w 0x144061414d8102 0x1a608b80688187 0x5f62ff83cf0bf1 0x10020c8c4c109d1) (w 0xf3420f819105ce 0x4ac0e284ec8323 0x74260835f024e 0xac415a822304ba)) (q (w 0xffc30a80ed089e 0xf340c8839d030a 0x741b6871c803b 0x16413782d500b2) (w 0x3b63ee845c803b 0xca093c26f00b1 0x172a019c12705d6 0x242de412b87c2))) (q (q (w 0x64c030418587c2 0xeac16d832d01da 0x4ac41b84b10ea2 0x18602c82bf0112) (w 0x1644144835504ad 0x20dc0c280610f4a 0x10d415f84b10ea2 0x4ac01383ab024e)) (q (w 0xadc02c80890066 0x9e00e80590066 0x1a440768071029d 0x18cc16d8243065a) (w 0xce02c8751057e 0x18604f822d0d21 0xafc41b84b10065 0x22c0a481848067))))) (q (q (q (q (w 0xeac1e682eb0066 0x1840138059072e 0xcc0a485cc8067 0x1641e682eb07c2) (w 0x761cb8027003a 0xe5c17581490255 0x740138059079a 0xf542d9401d8112)) (q (w 0x133200ec01d00b2 0x422013c4b30636 0x2e250800b014e 0x1b1a019c1d50395) (w 0x18624283fd0e02 0x1c6044800f0bb1 0x20d2053c7670381 0x9ec35e40ed84fe))) (q (q (w 0x3c2df410984fa 0x57c1dd41278b96 0x1b42f4414982b2 0x13041b884ec830b) (w 0x78c247844c8323 0xb04161814e8327 0x2fa0a7c2df05b6 0x93a0d9c0b904e6)) (q (w 0x163429a82dd0192 0x1caa064c41b0b16 0x122c06241b5844e 0x6ee1f08668818b) (w 0x141a048c3e30121 0x1da0dfc1370caa 0x55c1dd4077815a 0xfdc0b941c382a6)))) (q (q (q (w 0xf63bb803c82e7 0x9420e2c34d0eb1 0xae42d541d38092 0x7ae132865e83d3) (w 0x16aa0fcc49705dd 0x1edc2dc40098012 0x6dc16f41ff8112 0x88e0f9870c8443)) (q (w 0xb1a0eac1d50b55 0xd9438e4239832e 0x9263ef85e08487 0x95e2f5801d0bc1) (w 0x98e2d7801d0b59 0x16aa137c6130b55 0xb0433042738e2e 0x51416d82df03d6))) (q (q (w 0x516258866b099a 0x18ba13dc6e90b55 0x50c0d8427d840a 0x16b213fc1f50ff2) (w 0x1c42f242898662 0xa5629781d080e3 0x15ba14cc0871009 0x7e214ec1ad0102)) (q (w 0xc2c17041f986be 0xda2158c4810596 0xc6c0dc42b58852 0x5d408f42b7870a) (w 0xae625b81c0823f 0x110215fc34b1005 0x8740e742c18156 0x6060c082fe839f)))))) (q (q (q (q (q (w 0x87602480870175 0xb0e20987110881 0xbca11cc4b50471 0x1942d542c78792) (w 0x67e0cf85aa80cb 0xb02166c4610e01 0x65414e42c18826 0x12c40f681f305c3)) (q (w 0x50e0a181d685df 0x75e0f582a704a1 0x16aa0dec1bd0b55 0x12342d541d983b2) (w 0x23e04785aa84a3 0x16aa0cdc19b0b55 0x1a942d540ef81de 0xbd639885aa85e7))) (q (q (w 0x16aa17bc6f10b55 0x69402a42fb8f2a 0xc1621285aa80ab 0x16aa02bc1a500ad) (w 0x8cc2d540f981f2 0x24e0d280928467 0x16aa0d2c7570b55 0x3342ec40338066)) (q (w 0xf7408f43078bba 0x3ec06783a2823f 0xfcc220824f08c6 0x1a408e821501c2) (w 0x1afc08f8583055e 0x10d42518175009e 0x6c2027c11707b6 0x21c20e40cf81c6)))) (q (q (q (w 0x7940558814823f 0x1fe43e8843d1022 0x12c426486bd0df6 0xc1c04485e482eb) (w 0x13ec3e58562860f 0x5b2058c0870162 0x6142f8430f803e 0x7c2d841858bbe)) (q (w 0x1a7c0934313830a 0x110413b84c4824f 0x9de18987c9087a 0x17c413b8111024d) (w 0x5f2088c313061e 0x44409581650b9e 0x137c189830f0be2 0x22604485b88223))) (q (q (w 0x49e00f87f30b85 0x82c069808b0099 0x31c331859f0306 0x128405682f503b6) (w 0x49c00f85e30dee 0x57c08885b90112 0x544096815502b2 0x446071813e818f)) (q (w 0x712093c26907f1 0x49c265412b8582 0x3741194127825e 0x4fe0b883a8825b) (w 0x7220a8c03b04d5 0x104147415583aa 0x1a8417840418366 0x57e1a7840d0462))))) (q (q (q (q (w 0x109a0b2c2ab0f7d 0x1f1c410417d8556 0x20820d9c40b0582 0x1120e2c0ab02a6) (w 0xd5c141404587c2 0x16a2119c109082a 0xc142d4426b8fae 0xa0e198866a84ef)) (q (w 0xf1a144c2890b71 0xaa20adc3c302b6 0x3bc2d442f1805a 0xbdc324806481df) (w 0xc162cb844a80cb 0x7ea187c3dd00b1 0x16a20fdc40b0456 0xfbc2d441938326))) (q (q (w 0xc560f287348627 0x15ea174c28505d1 0xfd4384431f818e 0x76e0ed85a88647) (w 0xc1a13ac49904e9 0x11bc0e3407180e2 0xce0cd8032838f 0x4fa005c2d10015)) (q (w 0x55c0e2413f87a6 0x56e24b815a838b 0x16a2118c2310465 0x3ac2d441838306) (w 0x5ee0bd85a881d7 0x16a20c5c18b0b51 0xf9c2d4418d831a 0xb461f485a88467)))) (q (q (q (w 0x16a20f1c1e30b51 0x41c2d4430789e6 0x43608685a8820f 0x16a2078c0f10b51) (w 0x42c2d441218242 0x49609285a88217 0x16a2091c1230b51 0x45c08a41298252)) (q (w 0x1e08b8006822b 0x14a192c11707e1 0x10d40344053822e 0x7d408887f880d3) (w 0x45e0c681288223 0x138a094c10d078d 0x4a2196c417104a 0x76c0e44129893e))) (q (q (w 0x76c1094335821a 0x9ba19ec18d0677 0x75407c833f81a6 0x68c00640f98936) (w 0x45a00dc01b0242 0x76c361411783b6 0xec2a84121821a 0x8ee09481db0476)) (q (w 0xbce06f81d505e5 0x421a0c55905d9 0x14142b185590542 0x46024804305ba) (w 0xbba00cc01900a5 0x7cc00080870ae6 0x15c00780708003 0x1d2427b405385d6)))))))) (q (q (q (q (q (q (q (w 0x3c40924057821a 0x42c05781c880e3 0xa401680ba81e3 0xb618984a68053) (w 0x58a17dc0ef05f5 0xe7c21d416383e6 0xf2416e431382e6 0x2a61a880a8868b)) (q (w 0xca1a3c3d50bd9 0x3c2019c1e9020e 0x7c431b434f83b6 0xd6e04586290a5a) (w 0x101c07a821f0599 0xad40fc825c81eb 0x125c333812083f3 0x2bc0a887c0843f))) (q (q (w 0x11d412180f5001a 0xd94340800b08e6 0x3043b9825d0936 0xb1408f875e8017) (w 0x9da07ac60708b6 0x69405240338066 0x90e1bb807682a3 0xbf215ac13d1051)) (q (w 0x13bc23983010e8e 0x20ca166c49909da 0x64412e42fd863a 0xddc16641918ee6) (w 0x163a180c4a3062e 0xd1a180c30103b6 0x16bc02c808b03fe 0xc0413185ad0602)))) (q (q (q (w 0x7fc24d803283ff 0x93c0f582c68067 0x8ac155815f006a 0x60c0758124806b) (w 0x8cc308842b037e 0xdc1bc8477001a 0x434090834f0346 0x4a201bc03303b6)) (q (w 0x56a075c12108ee 0x4340e480eb0076 0x8cc090847703b6 0xce01b80330077) (w 0xde13687d50c81 0x71a075c4830f19 0x72430e870f0072 0x11608080448073))) (q (q (w 0xe623a80eb0071 0x3ae0f984b5104d 0x21427d82230a65 0xc3c12185ae8203) (w 0x1e42f341218066 0x48601982430242 0x16b20adc29104b9 0xafc08241218242)) (q (w 0x13d2082c2ab0f8e 0x154c27f83950472 0x46c0b880e50436 0x5cc02881050cb2) (w 0x416116822b0556 0xfd426583390625 0x1a3c0da822b020a 0x41615580510cae))))) (q (q (q (q (w 0x19da0afc01f0bbd 0x6d6072808d040a 0x2242d782750b71 0x1a2c13740898242) (w 0x133a0dfc12104e6 0x7fe1988673036e 0x81619882210505 0xee2005c00b0241)) (q (w 0xb6c16f8457048a 0x46408e87450352 0x2140da80eb0c5e 0x1c9c01985b30662) (w 0x16c419881bf0242 0x16bc1bb80890932 0xa7c2d7411980b2 0x4e42d783770242))) (q (q (w 0x2a08cc0590232 0xd9409084ef083e 0x46402c800b8b5e 0x4641f080328233) (w 0x18bc01f811a8233 0x2340d481ef0b66 0x1c4c2c2820503fe 0x48421a853309fe)) (q (w 0x88c08c8719010a 0x16ca01fc3310066 0x21619884cd1042 0xb640d482450235) (w 0xedc0e184570fb2 0x16cc0ab81530662 0xfc0a98157010a 0xcc40df80330232)))) (q (q (q (w 0xcc1f085b10112 0x2a019c1210122 0x2e2d68033003a 0x7624c80390399) (w 0xe1a019c2dd0499 0x1df40684039856e 0xfe14b8063047a 0x18e09786610995)) (q (w 0x1bf409a803f0515 0xb3432d84c10932 0xb2c27784230e4e 0xfe1bb800b00ee) (w 0x1de052862d0019 0xb4a042c2d709b9 0x153c3158207056a 0xcbc194808b0132))) (q (q (w 0x1bda044c2c3010a 0x434149408d820e 0x128405681c908f2 0xc5c0ed816901e2) (w 0x492048c37b0946 0x63408b807d0036 0x59200dc39703b6 0x16d425882ab0256)) (q (w 0xcc4075864b0502 0x29618a81308133 0x4c2068c4db02f9 0xb0c04281ad01c6) (w 0xaa41a48197029a 0x894014821905fe 0x182432b816b015a 0xdec25183170116)))))) (q (q (q (q (q (w 0xbac15585bb0132 0x2162da803f0122 0x1054114845101d1 0xd6c14440919012) (w 0x16e2074c085064e 0x85407081f100c2 0xb7c327819d028a 0x10d407482810116)) (q (w 0x18601f80850b76 0x21620981710ba1 0x3a60d68141035d 0x19842ab821b0495) (w 0x49c293858701ca 0xccc258812f0996 0x1c6c05040f18656 0xc9c0e782b0822f))) (q (q (w 0x49623f802c8233 0x16c2026c0d50099 0xf44127412b8512 0x36e0ee80da826b) (w 0x4da016c1e30059 0x11d425f840501b6 0x36e23e84d709b2 0xe6c087802500ed)) (q (w 0x724003805b0732 0x62405680d90c72 0x1bdc23e81dd094e 0xb402a849301b6) (w 0x124c193847d0232 0x960fa80ce800f 0x1e00381190255 0x11d436d81150d85)))) (q (q (q (w 0x7432d84ef015e 0x760ee8493019a 0x72423a81df09d5 0xbe435d402d8c3a) (w 0x77400e8373005a 0xa6200ec493019a 0x492016c229045e 0x1c2db405583c6)) (q (w 0x5e00b821a800f 0x86c00b8087035d 0x342198070802f 0x1f40d183c3046e) (w 0x12841cb810d0252 0x1c610c81d280b7 0x15202dc23300b5 0xc343b640558926))) (q (q (w 0xd9c00385b7064e 0x1740354007800e 0x724046820c80bb 0x1ae0c681db015a) (w 0x1d6203bc7130239 0x1542db407d83e6 0x16640ee80d880ab 0x2be1a683fa811b)) (q (w 0x16b4045804b0119 0x6843b0408d8616 0x33e0f8818903ba 0x3342fc85a10c76) (w 0x33c0ce40d98116 0x33e045804b0b4a 0x18ec404834d00f9 0x33c25886c90e12))))) (q (q (q (q (w 0x12c04680d9027e 0xc2c2d681e10116 0x472025c0cd0556 0x16d203ec0ff038a) (w 0x8bc0a7404b8096 0x8a4334408d826a 0x17b40458051011a 0xc3418585d7019a)) (q (w 0x22c17580a6811b 0xe9c16d40cf8bae 0x22c15082a7019e 0x23418585d70bda) (w 0xc342f780cd03c2 0x1c02a85bb0096 0x7402a40078b6e 0x16dc0b385b7000e))) (q (q (w 0x17b2003c5b7050e 0x10b411d401d80da 0x4342ca83c30266 0x12e1cb8233093e) (w 0x81a020c0d70081 0x7443af808702c6 0x1562a1854d01e6 0xd540e880f30a5d)) (q (w 0x33e0c18136811b 0x16d42d980950b75 0x16dc06680070b5e 0x19a40c940958b62) (w 0x16cc1e8822b0556 0x16dc00385af019a 0x2562d880950b6a 0x83c10981470cc5)))) (q (q (q (w 0x12540ee87db0dce 0x3342d987990136 0x16bc1bd82710b5a 0x1e04a85b7000e) (w 0xd340f6802d0ae5 0x8bc155813f0962 0x16dc1438006812b 0x3363ae8340800f)) (q (w 0xbb206cc15d0771 0x1d439e40db805e 0x43e09e85d481ff 0x2ec12780290141) (w 0x65c34382dd06a2 0x46628682ab035a 0x1a7406a81770545 0x46404082dd101a))) (q (q (w 0x14ec31a80230abe 0x14dc29c84ff0a5e 0x76c02b40238a66 0x1c02983510bf2) (w 0x11743e282c88233 0x204073851d072a 0x13740d581ad0026 0xaac01184b9032a)) (q (w 0x10441a984e08027 0x200c1998054824b 0x4c1a887fd0232 0xaac01184b9024a) (w 0x10c2b3869c8027 0xd4c22a84b1053a 0xb0c160817d069a 0xaac00380130826))))))) (q (q (q (q (q (q (w 0x15613585b28027 0x152092c04b0bc9 0x4c40c80558812 0xa412740138556) (w 0xb0429740298086 0x1cca094c4b10df6 0xd4c39e855b04ce 0x7dc16185450a92)) (q (w 0xaac15a81190262 0x1540be83150252 0x1c1558013056a 0x15605683348027) (w 0x16a009c0130b69 0x1e9c025c04b03b6 0x17ea009c0070026 0x93a009c0130096))) (q (q (w 0x8a02dc22f0086 0x102c40c81b305c2 0x1c1ea82ab00b6 0x4c4297877e8047) (w 0x6cc40c8023062a 0x1c1ea82ab0816 0x4e00985bb0b6a 0x8e009804b0bd9)) (q (w 0xd2407d8103038d 0x5a405682410392 0xf6c0fd85e30816 0x8c2f781db000e) (w 0x6e2009c0130be6 0x2034045834d06a6 0xf8439686410ca6 0xa2a011c051000e)))) (q (q (q (w 0x1bda025c0ad0302 0x3a202ec20900ba 0x8d431a855d06fa 0x17406884110372) (w 0x1ca401480930032 0x195c16a8487016e 0x14c0698085042a 0x8c06a85990556)) (q (w 0x1a743268265064e 0x66003805107c2 0x17600380610b59 0x642a88203030d) (w 0x12c1a4837500ba 0x128c2d98599015a 0x3540698657044a 0x16bc00383e10046))) (q (q (w 0x4c2dc800700a6 0x600086468033 0x19340e8832b0a5e 0xaac0b980850d3a) (w 0x12c41f0805103ae 0x8e003865701da 0x8c1a680010c55 0x5cc04c81d701da)) (q (w 0xaac32b80190962 0x21402883e10d3a 0x16d42dd80070026 0x22425b81b88003) (w 0x8a415586ab0c9a 0x102c0be82670cae 0x1c02883e10d3a 0x5f440c8267015e))))) (q (q (q (q (w 0x144155869d0816 0x1c32b822907c2 0x79404a40198b76 0x1dfc36483230a5e) (w 0x5cc1f0813f0cae 0x642dd80070556 0x16c42da80130002 0x140406d811a8003)) (q (w 0x133429b81a90aae 0x4e00383e10446 0x660b8880f0af5 0x7b404581630a31) (w 0xf8402884b10032 0x4240dd4023800e 0x4c18d802d0a62 0x11c396808b0102))) (q (q (w 0x11e258800700a2 0x42d9803f0075 0x3c2d7403b800e 0xfc090804b8b72) (w 0x16ba02ec0070002 0xb5426f805d020a 0xf84000803f0242 0xee2da80070076)) (q (w 0xd401b80b504b5 0x1e8c127834b068a 0x8ac00383d50556 0xfc02e85af0b6a) (w 0x6003803b0002 0xe00180a10439 0x6ea01ac38301ad 0x16c201bc2270542)))) (q (q (q (w 0x1bcc2dc40018002 0x17600f80008077 0xc0a030c01f0bd1 0x1742dc4085844a) (w 0xdec02a801c80bb 0x1542d9401d824a 0x3b4366810080ab 0x1aa403882c10052)) (q (w 0x12c40f683db055e 0xa6003808b02c6 0x400e805504c5 0x214010401d800e) (w 0xb8c172821508be 0x56c2d940558596 0xb2c07b80550686 0x1fc04d86c50612))) (q (q (w 0x144003872d017a 0x1b6036800080ab 0x16b4011c0290045 0xbf2014c00106f6) (w 0xbc19b811b034e 0x159427d856b05da 0xf6c29985370aaa 0x4c0408051000e)) (q (w 0xf6c02881d703da 0x1fc2017c081000e 0x142433c8211032e 0xac150814f0552) (w 0xaec32c80e50f8e 0xf6c027851902e2 0x22c0b180250402 0x1784124849d000e)))))) (q (q (q (q (q (w 0x15403680290bf6 0x14402e800106f6 0x61200ec5af003a 0xae43a740298de6) (w 0x31c18f82a1054e 0x6c2015c3db0366 0x156003813b0286 0x43c02a807f0075)) (q (w 0xee205800707b6 0x11540ca852f09c5 0xac20580a5035a 0x57a015c00706f6) (w 0x1fc045837b0052 0x1b1402a40298056 0xf6c014810f0076 0xbb2014c40b000e))) (q (q (w 0xee280802b845e 0x74000802900c1 0x15608780548053 0x4014801f0c09) (w 0x6cc1238148803f 0xf6c0b180bf0a5e 0x1c25881ed0efe 0x424008824e8053)) (q (w 0x132436481c1005a 0x1c1ed840b0962 0x2f202ec0810116 0x52411782470552) (w 0x9c0f9852f0366 0xa4043808100ba 0x7b4364877f07b6 0x39a014c0070962)))) (q (q (q (w 0x147c28580038006 0x35c0d785150a26 0x5241578459045e 0x1dfc29781b3104a) (w 0xf6c01484b103da 0xd2036c00702c6 0x6cc0a482af045e 0x17401381f30a5e)) (q (w 0xa403680870102 0x1dfc36484b103da 0xdec2dd800707b6 0x9e00e8001003e) (w 0x57a014c40b00a9 0x14ba01ac0610de6 0xc6c009405582c6 0x154043808100ba))) (q (q (w 0x6426480470046 0x1b24258840b03da 0x1c02883db0efe 0xdec013801f0b76) (w 0x16ba00ec01d0002 0x7600e8007007e 0x13ea00fc18b0675 0x16e2011c5290b4e)) (q (w 0x1c00e802780a6 0x95c0078604808f 0xc54297400f85d6 0x11440d6831f09c6) (w 0x102c0a5802908b2 0x41bd8047001e 0xa6003801d07b6 0x82c0d0817b019d))))) (q (q (q (q (w 0x72a029c1db0396 0x3740ed80530d2e 0x14e2d9849f021a 0x10fc06b881d0cb1) (w 0x145c00383db0a66 0x20b405d809d0046 0x14c028872d004a 0x1c0b183db06f6)) (q (w 0x9fc0a4852e8047 0x8ac2dd81630efe 0xa4011800707b6 0xd02011c01d0002) (w 0x202c351828f0166 0x3c023822b0816 0xf6c00e80590002 0xa60118087000e))) (q (q (w 0x191c2b1857f0499 0x23404f82ee808f 0x14e25881ed057a 0xf6c02c81d7008d) (w 0xfd41294055800e 0xb7417785630a66 0x12c40f683db0086 0x12c40298055000e)) (q (w 0x15a417e4043812e 0x1540178217032a 0x20404380590026 0x75c00c81ed012e) (w 0x1c1ed84b100a2 0x16ec04080870086 0x8c014800106f6 0x4402a4019803a)))) (q (q (q (w 0x12c404b80cb00ea 0x1c11583db00b2 0x20401480190b76 0x4600e8023010e) (w 0x48400cc2eb0095 0x8e003801d0022 0x7a014c21f0b65 0xa4008401f81be)) (q (w 0x125c02740298002 0xa400385b30b32 0xd0c11f40298022 0x16cc06082b303f2) (w 0x1c00881210052 0x7c2cc40298002 0xa411586a90002 0x7e00383db003a))) (q (q (w 0x21c017c0b30199 0x88c13e86d88087 0x63c0f684370872 0x3d439284b304b2) (w 0x44c01b81bb054e 0xa411583c9003e 0x7400884df0046 0x1c000837b07b6)) (q (w 0x74417486fa8003 0x42da40118a5e 0x69c07e879c8003 0xd5c15d811d0352) (w 0x1c1f080f30156 0x76258808100a2 0x49c13482170b0d 0x14400980110996)))))))))) (q (q (q (q (w 0x742588081010e 0x14400383e10222 0x18ac0a486fa8027 0x32c03a827f0d6e) (w 0x58c11583d50462 0xd14023401d800e 0x1d400e8563010e 0x8ac1ea82310196)) (q (w 0x17e200fc0070792 0xb4400d402380d6 0xbc4126401b821a 0x6c0114029817a) (w 0x1c01385af0002 0x3ec11286d08047 0x38410a811b0042 0x12141fe817f0cfa))) (q (q (w 0x8c000805107c2 0x16e42d785b3000e 0x16ba011c007004e 0x6e00085b30036) (w 0x12c405586e30239 0x88c07580f0804f 0x14401381110022 0x175a01bc00707c2)) (q (w 0x137407083f3018a 0x440f985270996 0xf8402880270222 0x10d401b85ed000e) (w 0x11e3ed829a806f 0x16141ca806f08b9 0x6540b18223024e 0x9c08884b10022)))) (q (q (w 0x10d400383e100a2 0x6e00d80230002 0x4613f81630021 0x16c42d9835100ad) (w 0x1bba025c01b03b6 0x4025818d03b6 0x16400980108097 0x1c1f08051004e)) (w 0x8c025803706f6 0x4600084350036 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1966133),(1,723041006460203992918964609030),(2,220453289377796),(3,983093),(4,1892404),(5,17114497145),(7,9371959368638165622871),(8,8523661365),(11,11953868503918561370162),(12,117106310848599),(14,4686036001306335158292),(15,4686036001306335412277),(16,66525151658025),(18,562979093499682836),(20,31435244456223404640501764),(21,97926828775469236382392324),(22,3800434644936837996565),(23,31435281421790037154111492),(24,10134659209),(25,1787986231368908818),(26,9335065892585374138452),(28,37480279454750158468251680),(29,1002829358649933491905344110596),(30,140203907670230),(31,17114521721),(32,123623290812575686355918864),(33,31435281421790039167393813),(34,544992182982221831),(35,1085491219684565088),(38,6509723665),(44,66527433515093),(45,57181517512711),(47,468418346275315733),(49,37783064338996525166714933),(50,16711188532),(52,9150684000998402629649),(53,139104395911208),(59,2271887384668280129627101616799752),(60,66526292647977),(61,9372062951427111821353),(62,4685941425711475925000),(65,10773137257317103992836),(71,117107988783156),(72,4686017986908496977961),(81,8302034753238289915924),(82,4686031501553253597228),(83,29017724939481407440912404),(84,572013784035155975),(88,1967626491485306554722645574828038),(97,468430992672743433),(100,2555860942180439221039074365521938),(101,69825901322327),(108,4095645615356193062959),(116,4575076286196907098132),(119,11073388584),(122,31133308234818612279812137),(124,140203906203656),(127,122408425271983060701405254),(131,11745419304),(133,11208286248),(137,56630687858729),(138,1035923583015108649),(139,84024181849908702689288210),(143,29140413915141),(145,6789194543930004275240),(147,13429792697192867651637),(150,132506252148788),(152,558479892791279660),(157,29140346839060),(164,468430990793498671),(165,572019281996038231),(166,3557064723),(168,7933059319582753480756),(170,11141300276),(175,123709286219860),(177,68723436593172),(182,1139533859148005463),(186,4686036006805437251688),(189,11879702568),(194,1134975282261442644),(198,16174686248),(200,1148553161084772556),(204,441397847553171506),(205,1466420),(207,12013690932),(210,959367887646138420),(219,1639371844329447468),(221,66525822763049),(222,9002839868169239298100),(224,3542202753600629358668),(226,572014334193311791),(232,69827377741886),(234,1515572),(236,16711622708),(237,1515560),(244,12685000756),(245,68727664648261),(254,468430991934496847),(273,68725651234869),(296,2007092),(300,563009333156831302),(304,216057591799814),(310,68725986926624),(315,12616892456),(316,4132561611055247695909),(317,1761332),(319,572025875709927444),(326,55615273684231603673088087),(327,224853684822022),(330,4686035996356586618924),(340,387322213545590788),(359,1459212464192790532),(363,69825297096763),(366,26642366473),(371,132506252427473),(374,11953958580309222031364),(377,15100682292),(378,14429634612),(379,16711213108),(381,101165002293288),(386,72846488431829686724542526),(387,12415565864),(402,1117024664621465641),(406,4686022491058282971183),(414,16174546984),(415,16173662241),(482,468430988847120391),(484,6912925715),(584,16712106200),(634,213856219611140),(640,222652312633348),(641,3318039),(653,3350817),(656,3252517),(663,34638508965932),(665,217707194990636),(667,222105241501740),(671,2662705),(672,3350833),(683,3318085),(688,14757823148216879308818),(689,217709342736460),(694,3318111),(697,18135842856281025699545094),(774,572013783833829438),(775,56631157776406),(791,31131979875570177766735876),(799,572010484829143110),(801,1099005867595432045),(803,3320792278522472734724),(808,11812470845),(833,12349390983),(849,4058752127208035762198),(860,468430992404308006),(862,69827377872990),(875,56630687973398),(887,15101001904),(893,69827377872958),(899,2751725590),(905,4132331908230449299472),(909,468430992672219143),(913,11732701255109542625326),(914,4649011904371877331020),(918,2751725588),(926,1824027674583752780),(937,6788973842805157535831),(969,4132561606655657492524),(973,1318928),(981,563017029805056045),(983,508963389251969065),(1005,1319008),(1018,57177826205732),(1021,495453140528382039),(1028,572024229798355023),(1030,468427692728123400),(1032,68726725271643),(1042,468430992672546863)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614024,get4 s2614024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x4e2d7803f0b75 0x442dd401b800e 0x8e2d78007007e 0xbac2d9803d0001) (w 0x4600885bb0046 0x42d7806b0b71 0xa9402d80028047 0x140c29081d10e7a)) (q (w 0xf5429b85330a5e 0xe003827f02c6 0x140c16e81170175 0x116419685370a66) (w 0x1c1ea814d035e 0x7c40ed820a804f 0xc1968459035a 0x12c41ea879b004e))) (q (q (w 0x58c0268001031a 0x1c011801104fe 0x74411780fe8007 0xf5429b852f0a02) (w 0x9b40f5805e804f 0xd340164037854a 0x105c37d86bd0292 0x1c1ea84b1006e)) (q (w 0x88c1958062807b 0x158c3238032807f 0x20243d5832b005a 0xdc04080870116) (w 0x9c00383d50962 0x21c404803d007e 0xf5425880370102 0x8c0018027800e)))) (q (q (q (w 0x16c400084350022 0xfcc17383048007 0x10541ac83191022 0x14dc37d81d10ada) (w 0xb61bd84b10a5e 0x11640d687db0ca1 0xb420b86fb104a 0xf5413f816306f6)) (q (w 0x16b2016c18d000e 0x16bc016808b008e 0x44000800306f6 0xaa001c01b0046) (w 0x14cc2ab850105ba 0x8e2ab803a8037 0x6e1ea801b0a6d 0x183422d815901d1))) (q (q (w 0xf541a8863f0d72 0xb6003822b003a 0x57a019c16d0be1 0xb400cc0330032) (w 0x1c1ea8059003a 0x183c20a80b0803b 0xf541a880a90ff6 0xb600380cb0792)) (q (w 0xb400f8019000d 0x1c1ea8059003a 0x116429180828033 0x27c02480c30a02) (w 0xf241ea80b9017e 0x34c19e401d800e 0x364064401d803a 0x1a8c22b82c5050a))))) (q (q (q (q (w 0x8ac1ea860f0dae 0xbc00fc0070792 0x10d400c801d010e 0x1c1ea80590456) (w 0xe00880010006 0x6540e2813b0261 0x39408f87f50362 0x66200ec00707aa)) (q (w 0x38c0528131075a 0x65c0a68073035a 0x1f405d801d0552 0x8bc00383d500a2) (w 0x4741d986fa803b 0x58c01287130a5e 0xf54028807d003a 0x6b2012c007009a))) (q (q (w 0x1c6c389845905ae 0xb600383d5008a 0xb42b982d70261 0x38c09d87f4805b) (w 0xb40b18294806f 0x13401281bb06fe 0x1f401b80bb0e5a 0x9600383d500a2)) (q (w 0x15cc0d684590e35 0x35c033811c805b 0x156422e851b075e 0x29c0e082cf0642) (w 0x6540f382d7023e 0x1cb40528131082a 0xdc03e802d004a 0x97c1ea80510176)))) (q (q (q (w 0x1c00e80210376 0x9543c98810803b 0x138c2b6841506b2 0x12c429b852f09ca) (w 0x94016801d03e6 0xdc02880bb00fa 0x10d4009800707aa 0xc0088001000e)) (q (w 0x5c29f8178803b 0xaa401482ad008a 0x6c40681950072 0xf54028807d0e0e) (w 0x1da00bc0070122 0x158422e401b8c5e 0x4741d983b109c2 0x984002853d02f2))) (q (q (w 0x12e40ca808b045e 0x21c040807d0036 0x1600383d500a2 0x13d42a081790089) (w 0x1417685530ab2 0x22c013801701aa 0x14403e8081010e 0x14da002c00707aa)) (q (w 0x14400383d50046 0x5e04080870116 0x1fc0c280350b61 0x1621a80050116) (w 0x161c27a85570055 0x1411181270b0a 0x21c0458435002e 0xf54028807d0102)))))) (q (q (q (q (q (w 0xecc3914005800e 0x15642a5845505da 0x4f414782610356 0x38c3fa83c50236) (w 0x21c0458005025e 0x1c1ea805100fa 0x400e80070026 0x642002c0030022)) (q (w 0x57c051849b0686 0x102007c033001e 0x58c3c9851b02de 0x6dc13c85890fea) (w 0x16421a800f04b2 0x1c9401b825f000e 0x3d41a4872d06fe 0x6ec0fe811304be))) (q (q (w 0x1c00c822b07aa 0x16400c801f0086 0xf5400180050456 0x421a80070022) (w 0xe0af85d68003 0xba002c00b0bc1 0x1cb411580bd002a 0x192003c0510226)) (q (w 0x3e0cd81d9034a 0x6f2008c0010259 0x4e000819f011e 0x8540ba83930c85) (w 0x44c205814b064a 0x5600082510756 0x4c006810b0d05 0x66c18381a504a2)))) (q (q (q (w 0xbd2006c00101de 0x66c2d781d502a2 0x1d4c2dd40138002 0x16cc2da81d501f2) (w 0x1442d987af0002 0x4004800d0026 0x16d419f8006802f 0x2416a80010b66)) (q (w 0xbcc2cc40078002 0x412880690b62 0x340098017000e 0x3c2db800d07c2) (w 0x40ea40078002 0x3e0008250801b 0x7a2009c0010335 0x413d40178002))) (q (q (w 0x6e00082f68033 0x762004c0010011 0x40aa401d8002 0x8600080ee803f) (w 0xbea011c00104ed 0x142ee40018002 0x48c018801e800b 0x8400b817b020e)) (q (w 0x60ed80010046 0x16003800500f6 0x175a00bc0190b5d 0x342ed80110ea6) (w 0x1c2ec800b000a 0xa008c0170012 0x10d41468351002a 0x242ec83d70022))))) (q (q (w 0x2c0028001001a 0x403c8017000e 0x1242001c5b7002e 0xc003800f0622) (w 0x584377801705d6 0x7400d81cb022a 0x240008003092a 0x26)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h44 h58 h59 h64 h76 h78 h79 h91 h96 h100 h114 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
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
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u36 := (R (R (R Z3949 u14 14) u78 78) u100 100)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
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
  have good : Claims4 f s2614024 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 Z1539 96),Z2795,Z4164⟩,⟨(R u12 Z462 12),(R u37 Z1970 37),(R u121 Z2975 121),(R u12 Z462 12)⟩,⟨Z946,Z2219,Z3325,Z946⟩,⟨(R u96 Z1217 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3773,(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z70 65),(R u114 Z1758 114),Z2839,(R u65 Z70 65)⟩,⟨(R (R Z538 u15 15) u27 27),(R u36 Z2017 36),(R u121 (R u91 Z3041 91) 121),(R (R Z538 u15 15) u27 27)⟩,⟨Z1029,(R u37 Z2287 37),Z3491,Z1029⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u114 Z2589 114),Z3911,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u12 Z149 12),(R u36 Z1819 36),(R (R Z2884 u64 64) u184 184),(R u12 Z149 12)⟩,⟨(R u79 Z660 79),(R u57 Z2070 57),(R u121 Z3143 121),(R u79 Z660 79)⟩,⟨(R u21 Z1081 21),Z2361,Z3551,(R u21 Z1081 21)⟩,⟨Z1340,Z2641,Z4024,Z1340⟩⟩,⟨⟨Z345,(R u37 Z1907 37),(R u121 Z2931 121),Z345⟩,⟨Z883,Z2164,(R (R (R Z3232 u59 59) u64 64) u191 191),Z883⟩,⟨(R u85 Z1156 85),(R u79 Z2412 79),Z3663,(R u85 Z1156 85)⟩,⟨(R u96 Z1431 96),(R u36 Z2667 36),Z4123,(R u96 Z1431 96)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u96 Z1643 96),Z2806,(R u65 Z21 65)⟩,⟨(R u12 Z474 12),(R Z1983 u167 167),(R u121 Z2979 121),(R u12 Z474 12)⟩,⟨Z969,Z2250,Z3372,Z969⟩,⟨(R u96 Z1223 96),(R Z2482 u128 128),Z3817,(R u96 Z1223 96)⟩⟩,⟨⟨(R u1 Z92 1),(R u36 Z1771 36),Z2849,(R u1 Z92 1)⟩,⟨(R u91 (R u79 Z555 79) 91),Z2025,(R Z3101 u128 128),(R u91 (R u79 Z555 79) 91)⟩,⟨Z1040,Z2330,Z3501,Z1040⟩,⟨Z1305,(R u114 Z2593 114),(R (R Z3943 u14 14) u78 78),Z1305⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u36 Z1831 36),(R Z2907 u128 128),(R u36 (R u12 Z156 12) 36)⟩,⟨(R (R u79 Z771 79) u95 95),(R Z2086 u33 33),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R u79 Z771 79) u95 95)⟩,⟨(R u85 Z1106 85),Z2382,Z3603,(R u85 Z1106 85)⟩,⟨(R (R u91 Z1388 91) u95 95),Z2645,Z4031,(R (R u91 Z1388 91) u95 95)⟩⟩,⟨⟨(R Z376 u136 136),(R u37 Z1913 37),(R u121 Z2935 121),(R Z376 u136 136)⟩,⟨(R (R Z908 u17 17) u50 50),Z2169,(R Z3258 u128 128),(R (R Z908 u17 17) u50 50)⟩,⟨(R u85 Z1171 85),Z2416,Z3670,(R u85 Z1171 85)⟩,⟨(R u85 Z1482 85),Z2680,Z4131,(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2814,(R u1 Z39 1)⟩,⟨Z505,(R u101 Z1988 101),(R u121 Z3027 121),Z505⟩,⟨(R u91 Z980 91),(R (R Z2271 u76 76) u100 100),Z3428,(R u91 Z980 91)⟩,⟨Z1231,(R Z2487 u128 128),Z3825,Z1231⟩⟩,⟨⟨(R u65 Z116 65),Z1782,(R Z2855 u117 117),(R u65 Z116 65)⟩,⟨(R u12 Z566 12),Z2045,(R u57 Z3106 57),(R u12 Z566 12)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2341,Z3519,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2610,(R (R Z3952 u14 14) u78 78),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u57 Z2923 57),(R u36 (R u12 Z161 12) 36)⟩,⟨(R (R u79 Z776 79) u95 95),(R u121 Z2106 121),Z3193,(R (R u79 Z776 79) u95 95)⟩,⟨Z1129,Z2388,Z3613,Z1129⟩,⟨(R (R u91 Z1392 91) u95 95),(R u36 Z2653 36),Z4043,(R (R u91 Z1392 91) u95 95)⟩⟩,⟨⟨(R u1 Z420 1),(R u101 Z1935 101),(R u121 Z2939 121),(R u1 Z420 1)⟩,⟨(R u114 Z925 114),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3262 u95 95) u128 128),(R u114 Z925 114)⟩,⟨Z1189,(R u79 Z2424 79),Z3746,Z1189⟩,⟨Z1500,(R Z2698 u100 100),Z4139,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u36 Z1727 36),(R Z2829 u53 53),(R u65 Z63 65)⟩,⟨(R (R Z511 u76 76) u78 78),(R u101 Z1998 101),(R u121 Z3037 121),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2276,Z3473,(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R Z1256 u17 17) u27 27),(R u114 Z2579 114),(R (R Z3896 u14 14) u78 78),(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z128 65),Z1811,Z2875,(R u65 Z128 65)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z2058 u100 100),(R u57 Z3118 57),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z1076,(R Z2353 u14 14),Z3525,Z1076⟩,⟨Z1336,(R (R Z2618 u59 59) u179 179),(R (R Z3959 u14 14) u78 78),Z1336⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u101 Z1891 101),(R u57 Z2927 57),(R (R Z272 u5 5) u14 14)⟩,⟨(R u96 (R u79 Z811 79) 96),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3208 u128 128),(R u96 (R u79 Z811 79) 96)⟩,⟨(R u21 Z1140 21),(R Z2404 u15 15),Z3641,(R u21 Z1140 21)⟩,⟨(R u91 Z1424 91),(R u36 Z2657 36),Z4117,(R u91 Z1424 91)⟩⟩,⟨⟨(R u65 Z447 65),(R u37 Z1959 37),(R u121 Z2944 121),(R u65 Z447 65)⟩,⟨(R Z930 u81 81),Z2203,Z3319,(R Z930 u81 81)⟩,⟨(R Z1206 u32 32),(R u79 Z2428 79),Z3755,(R Z1206 u32 32)⟩,⟨(R u96 Z1527 96),(R (R Z2776 u50 50) u53 53),Z4152,(R u96 Z1527 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u96 Z1541 96),(R u114 Z2796 114),Z4166⟩,⟨(R u12 Z463 12),(R u37 Z1971 37),(R u121 Z2976 121),(R u12 Z463 12)⟩,⟨(R (R Z957 u17 17) u27 27),Z2220,Z3326,(R (R Z957 u17 17) u27 27)⟩,⟨(R u96 Z1219 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3774,(R u96 Z1219 96)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1760 u97 97) u100 100),Z2840,(R u65 Z71 65)⟩,⟨(R u91 (R u79 Z550 79) 91),Z2019,Z3052,(R u91 (R u79 Z550 79) 91)⟩,⟨Z1036,(R u101 Z2320 101),Z3495,Z1036⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u114 Z2590 114),Z3915,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u36 Z1821 36),(R (R Z2885 u64 64) u184 184),(R u36 (R u12 Z150 12) 36)⟩,⟨(R (R Z669 u69 69) u78 78),(R u57 Z2074 57),(R u121 Z3144 121),(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 Z1083 21),Z2366,Z3560,(R u21 Z1083 21)⟩,⟨(R u91 Z1375 91),Z2642,Z4025,(R u91 Z1375 91)⟩⟩,⟨⟨(R u79 Z346 79),(R u37 Z1908 37),(R u121 Z2932 121),(R u79 Z346 79)⟩,⟨Z894,Z2165,(R (R (R Z3233 u59 59) u64 64) u191 191),Z894⟩,⟨(R u85 Z1159 85),Z2413,Z3665,(R u85 Z1159 85)⟩,⟨(R u96 Z1438 96),(R u114 Z2674 114),Z4124,(R u96 Z1438 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 (R Z1653 u95 95) 96),Z2811,(R u65 Z25 65)⟩,⟨(R u12 Z475 12),(R u101 Z1985 101),(R u121 (R u114 Z2980 114) 121),(R u12 Z475 12)⟩,⟨(R u91 Z970 91),Z2252,Z3422,(R u91 Z970 91)⟩,⟨(R u96 Z1225 96),(R Z2484 u128 128),Z3820,(R u96 Z1225 96)⟩⟩,⟨⟨(R u1 Z102 1),(R u36 Z1773 36),Z2850,(R u1 Z102 1)⟩,⟨(R u79 Z556 79),(R u36 Z2028 36),(R Z3103 u128 128),(R u79 Z556 79)⟩,⟨Z1041,Z2332,Z3505,Z1041⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2594,(R (R Z3944 u14 14) u78 78),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R u36 Z1839 36) u44 44) u164 164),(R Z2909 u128 128),(R u12 Z158 12)⟩,⟨(R (R u79 Z773 79) u95 95),(R u121 Z2093 121),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R u79 Z773 79) u95 95)⟩,⟨(R u85 Z1107 85),Z2383,Z3608,(R u85 Z1107 85)⟩,⟨(R (R u91 Z1389 91) u95 95),Z2646,Z4032,(R (R u91 Z1389 91) u95 95)⟩⟩,⟨⟨Z400,(R u101 Z1932 101),(R u121 Z2936 121),Z400⟩,⟨Z921,Z2170,(R (R Z3259 u95 95) u128 128),Z921⟩,⟨(R Z1180 u95 95),(R u79 Z2417 79),Z3697,(R Z1180 u95 95)⟩,⟨(R u85 Z1490 85),(R u114 Z2684 114),Z4132,(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2815,(R u1 Z43 1)⟩,⟨(R (R Z506 u76 76) u78 78),(R u101 Z1995 101),(R u121 Z3028 121),(R (R Z506 u76 76) u78 78)⟩,⟨(R u91 Z982 91),(R (R Z2273 u76 76) u100 100),Z3469,(R u91 Z982 91)⟩,⟨Z1235,Z2488,Z3854,Z1235⟩⟩,⟨⟨(R u65 Z118 65),Z1785,(R Z2856 u117 117),(R u65 Z118 65)⟩,⟨(R u12 Z567 12),Z2046,(R u57 Z3111 57),(R u12 Z567 12)⟩,⟨(R u85 Z1060 85),Z2343,Z3521,(R u85 Z1060 85)⟩,⟨Z1325,Z2613,(R (R Z3954 u14 14) u78 78),Z1325⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u37 Z1873 37),(R u57 Z2924 57),(R (R Z191 u76 76) u100 100)⟩,⟨Z777,(R Z2112 u97 97),(R Z3205 u128 128),Z777⟩,⟨(R u21 Z1130 21),Z2390,Z3632,(R u21 Z1130 21)⟩,⟨(R (R u91 Z1393 91) u95 95),Z2654,Z4046,(R (R u91 Z1393 91) u95 95)⟩⟩,⟨⟨(R u1 Z421 1),(R u101 Z1936 101),(R u121 Z2940 121),(R u1 Z421 1)⟩,⟨(R u114 Z927 114),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3263 u95 95),(R u114 Z927 114)⟩,⟨Z1195,Z2425,Z3747,Z1195⟩,⟨Z1507,Z2753,Z4140,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1737 u33 33) u50 50),(R Z2830 u53 53),(R u65 Z64 65)⟩,⟨Z512,(R u101 Z2000 101),(R u121 (R u91 Z3038 91) 121),Z512⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z2278 37),Z3475,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u114 Z2580 114),Z3900,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1813 u97 97) u100 100),(R (R Z2880 u64 64) u184 184),(R u65 Z129 65)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R Z2060 u100 100),(R u121 Z3132 121),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1077 21),(R Z2354 u14 14),Z3545,(R u21 Z1077 21)⟩,⟨Z1337,(R (R Z2619 u59 59) u179 179),(R (R Z3960 u14 14) u78 78),Z1337⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R u101 Z1895 101),(R u57 Z2928 57),(R (R Z297 u69 69) u78 78)⟩,⟨(R u79 Z812 79),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3209,(R u79 Z812 79)⟩,⟨(R u21 Z1141 21),(R Z2406 u15 15),Z3642,(R u21 Z1141 21)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R u36 Z2664 36),Z4120,(R u96 (R u91 Z1425 91) 96)⟩⟩,⟨⟨(R u65 Z450 65),(R u37 Z1960 37),(R u121 Z2945 121),(R u65 Z450 65)⟩,⟨Z936,Z2205,Z3321,Z936⟩,⟨(R u96 Z1213 96),Z2435,Z3756,(R u96 Z1213 96)⟩,⟨(R u96 Z1530 96),(R (R Z2778 u50 50) u53 53),Z4153,(R u96 Z1530 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1544,(R u114 Z2797 114),Z4167⟩,⟨Z469,(R u37 Z1972 37),(R u121 (R u114 Z2977 114) 121),Z469⟩,⟨(R (R Z962 u17 17) u27 27),Z2221,Z3327,(R (R Z962 u17 17) u27 27)⟩,⟨Z1221,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3810,Z1221⟩⟩,⟨⟨Z87,Z1765,Z2841,Z87⟩,⟨(R u79 Z551 79),(R u36 Z2022 36),(R Z3099 u128 128),(R u79 Z551 79)⟩,⟨Z1037,Z2325,Z3498,Z1037⟩,⟨Z1288,(R u114 Z2591 114),Z3916,Z1288⟩⟩,⟨⟨(R u36 Z151 36),(R u36 Z1822 36),Z2897,(R u36 Z151 36)⟩,⟨(R u79 Z751 79),(R u57 Z2076 57),Z3158,(R u79 Z751 79)⟩,⟨(R u21 Z1085 21),Z2367,Z3598,(R u21 Z1085 21)⟩,⟨(R u91 Z1376 91),Z2643,Z4027,(R u91 Z1376 91)⟩⟩,⟨⟨(R Z349 u69 69),(R u37 Z1910 37),(R u121 Z2933 121),(R Z349 u69 69)⟩,⟨Z897,Z2166,(R (R (R Z3234 u59 59) u64 64) u191 191),Z897⟩,⟨(R u85 Z1167 85),Z2414,Z3666,(R u85 Z1167 85)⟩,⟨(R u21 Z1449 21),(R u114 Z2675 114),Z4126,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2812,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z479,(R u101 Z1986 101),(R u121 (R u114 Z2981 114) 121),Z479⟩,⟨(R u91 Z971 91),Z2255,Z3425,(R u91 Z971 91)⟩,⟨(R u96 Z1226 96),(R Z2485 u128 128),Z3821,(R u96 Z1226 96)⟩⟩,⟨⟨(R u1 Z103 1),(R u36 Z1774 36),Z2851,(R u1 Z103 1)⟩,⟨(R u91 (R u79 Z557 79) 91),(R u36 Z2029 36),(R Z3104 u128 128),(R u91 (R u79 Z557 79) 91)⟩,⟨(R u21 Z1044 21),Z2335,Z3506,(R u21 Z1044 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2606,(R (R Z3950 u14 14) u78 78),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R (R u36 Z1842 36) u44 44) u164 164),(R Z2910 u128 128),(R u36 (R u12 Z159 12) 36)⟩,⟨(R (R u79 Z774 79) u95 95),(R u121 Z2100 121),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R u79 Z774 79) u95 95)⟩,⟨(R u85 Z1111 85),Z2385,Z3610,(R u85 Z1111 85)⟩,⟨(R (R u91 Z1390 91) u95 95),Z2647,Z4033,(R (R u91 Z1390 91) u95 95)⟩⟩,⟨⟨Z404,(R u101 Z1933 101),(R u121 Z2937 121),Z404⟩,⟨(R u114 Z922 114),Z2181,(R (R Z3260 u95 95) u128 128),(R u114 Z922 114)⟩,⟨Z1182,(R u79 Z2418 79),Z3703,Z1182⟩,⟨(R u85 Z1493 85),(R u114 Z2686 114),Z4134,(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1712,Z2823,(R u1 Z44 1)⟩,⟨(R (R Z507 u76 76) u78 78),(R u101 Z1996 101),(R u121 (R u91 Z3029 91) 121),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z985 u81 81),(R (R Z2274 u76 76) u100 100),Z3470,(R Z985 u81 81)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3866,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1791 u33 33),Z2859,(R u65 Z126 65)⟩,⟨(R u12 Z570 12),Z2051,(R u57 Z3112 57),(R u12 Z570 12)⟩,⟨(R u85 Z1062 85),Z2346,Z3522,(R u85 Z1062 85)⟩,⟨Z1328,(R (R Z2615 u59 59) u179 179),(R (R Z3957 u14 14) u78 78),Z1328⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u37 Z1875 37),(R u57 Z2925 57),(R (R Z192 u76 76) u100 100)⟩,⟨(R u12 Z795 12),Z2117,(R Z3206 u128 128),(R u12 Z795 12)⟩,⟨(R u21 Z1131 21),Z2394,Z3635,(R u21 Z1131 21)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R u36 Z2655 36),Z4048,(R u96 (R u91 Z1421 91) 96)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1937 101),(R u121 Z2941 121),(R u65 Z434 65)⟩,⟨(R u114 Z928 114),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3317,(R u114 Z928 114)⟩,⟨Z1201,(R u79 Z2426 79),Z3749,Z1201⟩,⟨Z1518,Z2767,Z4150,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u114 Z1755 114),(R Z2832 u53 53),(R u65 Z65 65)⟩,⟨(R u12 Z516 12),Z2011,(R u121 Z3039 121),(R u12 Z516 12)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z2281 37),Z3488,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u121 Z1268 121),(R u114 Z2586 114),Z3907,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1814 u97 97) u100 100),(R (R Z2881 u64 64) u184 184),(R u65 Z130 65)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2064,(R u121 Z3137 121),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1078 21),Z2356,Z3546,(R u21 Z1078 21)⟩,⟨Z1338,Z2630,Z4017,Z1338⟩⟩,⟨⟨(R u79 Z334 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u79 Z334 79)⟩,⟨(R u96 (R u79 Z813 79) 96),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3210 u128 128),(R u96 (R u79 Z813 79) 96)⟩,⟨(R u21 Z1142 21),Z2409,Z3651,(R u21 Z1142 21)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z2665,Z4121,(R u96 (R u91 Z1427 91) 96)⟩⟩,⟨⟨Z455,(R u37 Z1961 37),(R u121 Z2973 121),Z455⟩,⟨Z942,Z2217,Z3322,Z942⟩,⟨Z1215,Z2439,Z3765,Z1215⟩,⟨Z1533,(R u114 Z2790 114),Z4162,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1574 u15 15) u27 27) u32 32),(R u114 Z2798 114),(R u65 Z19 65)⟩,⟨(R u12 Z473 12),(R u37 Z1974 37),(R u121 Z2978 121),(R u12 Z473 12)⟩,⟨(R u91 Z967 91),Z2222,Z3328,(R u91 Z967 91)⟩,⟨(R u96 Z1222 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3816,(R u96 Z1222 96)⟩⟩,⟨⟨Z88,(R u36 Z1770 36),Z2842,Z88⟩,⟨(R u91 Z554 91),(R u36 Z2023 36),(R Z3100 u128 128),(R u91 Z554 91)⟩,⟨Z1038,Z2329,Z3500,Z1038⟩,⟨Z1296,(R u114 Z2592 114),Z3917,Z1296⟩⟩,⟨⟨(R u12 Z155 12),(R u36 Z1825 36),(R Z2906 u128 128),(R u12 Z155 12)⟩,⟨(R u79 Z757 79),(R u57 Z2080 57),Z3168,(R u79 Z757 79)⟩,⟨(R u85 Z1104 85),Z2372,Z3602,(R u85 Z1104 85)⟩,⟨(R u91 Z1381 91),Z2644,Z4030,(R u91 Z1381 91)⟩⟩,⟨⟨Z373,(R u37 Z1911 37),(R u121 Z2934 121),Z373⟩,⟨(R (R Z906 u17 17) u50 50),Z2168,(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1168 85),(R u79 Z2415 79),Z3668,(R u85 Z1168 85)⟩,⟨(R u21 Z1456 21),(R u114 Z2677 114),Z4129,(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨Z35,(R (R u96 (R Z1655 u95 95) 96) u128 128),Z2813,Z35⟩,⟨Z495,(R u101 Z1987 101),(R u121 Z3026 121),Z495⟩,⟨(R u91 Z979 91),Z2261,Z3427,(R u91 Z979 91)⟩,⟨(R u96 Z1228 96),(R Z2486 u128 128),Z3823,(R u96 Z1228 96)⟩⟩,⟨⟨(R u1 Z104 1),(R u36 Z1775 36),Z2852,(R u1 Z104 1)⟩,⟨(R u91 Z558 91),(R u36 Z2030 36),Z3105,(R u91 Z558 91)⟩,⟨(R u21 Z1046 21),Z2340,Z3517,(R u21 Z1046 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2607,(R (R Z3951 u14 14) u78 78),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R u36 Z1843 36) u44 44) u164 164),(R Z2911 u128 128),(R u36 Z160 36)⟩,⟨(R (R u79 Z775 79) u95 95),(R u121 Z2102 121),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R u79 Z775 79) u95 95)⟩,⟨(R u85 Z1112 85),Z2387,Z3612,(R u85 Z1112 85)⟩,⟨(R u91 Z1391 91),Z2652,Z4041,(R u91 Z1391 91)⟩⟩,⟨⟨(R u1 Z415 1),(R u101 Z1934 101),(R u121 Z2938 121),(R u1 Z415 1)⟩,⟨(R u114 Z924 114),Z2188,(R (R Z3261 u95 95) u128 128),(R u114 Z924 114)⟩,⟨Z1188,(R u79 Z2421 79),Z3742,Z1188⟩,⟨(R Z1496 u95 95),(R u114 Z2688 114),Z4137,(R Z1496 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u36 Z1723 36),Z2824,(R u1 Z45 1)⟩,⟨(R (R Z508 u76 76) u78 78),(R u101 Z1997 101),(R u121 Z3036 121),(R (R Z508 u76 76) u78 78)⟩,⟨Z989,(R (R Z2275 u76 76) u100 100),Z3471,Z989⟩,⟨(R u57 Z1245 57),(R u121 (R u114 Z2516 114) 121),Z3868,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z127 65),Z1808,Z2862,(R u65 Z127 65)⟩,⟨(R u12 Z576 12),Z2052,(R u57 Z3117 57),(R u12 Z576 12)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2351 u14 14),Z3524,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1335,(R (R Z2616 u59 59) u179 179),(R (R Z3958 u14 14) u78 78),Z1335⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2926 57),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z2124,(R Z3207 u128 128),(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u21 Z1133 21),Z2399,Z3639,(R u21 Z1133 21)⟩,⟨(R u91 Z1422 91),Z2656,Z4115,(R u91 Z1422 91)⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1941 101),(R u121 Z2943 121),(R u65 Z443 65)⟩,⟨(R u114 Z929 114),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3318,(R u114 Z929 114)⟩,⟨(R Z1203 u32 32),(R u79 Z2427 79),Z3752,(R Z1203 u32 32)⟩,⟨(R (R Z1524 u14 14) u32 32),Z2768,Z4151,(R (R Z1524 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u114 Z1757 114),Z2837,(R u65 Z69 65)⟩,⟨(R u12 Z521 12),(R u36 Z2016 36),(R u121 (R u91 Z3040 91) 121),(R u12 Z521 12)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z2284 37),Z3489,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u121 Z1271 121),(R u114 Z2588 114),Z3909,(R u121 Z1271 121)⟩⟩,⟨⟨Z147,(R (R Z1815 u97 97) u100 100),(R Z2882 u184 184),Z147⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u57 Z2067 57),(R u121 Z3138 121),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1080 21),Z2358,Z3550,(R u21 Z1080 21)⟩,⟨Z1339,Z2639,Z4023,Z1339⟩⟩,⟨⟨(R u79 Z343 79),(R u37 Z1906 37),(R u121 Z2930 121),(R u79 Z343 79)⟩,⟨(R u96 Z823 96),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3211,(R u96 Z823 96)⟩,⟨(R u21 Z1144 21),Z2411,Z3661,(R u21 Z1144 21)⟩,⟨(R u91 Z1429 91),(R u36 Z2666 36),Z4122,(R u91 Z1429 91)⟩⟩,⟨⟨Z459,(R u37 Z1969 37),(R u121 (R u114 Z2974 114) 121),Z459⟩,⟨Z943,Z2218,Z3323,Z943⟩,⟨(R u96 Z1216 96),Z2444,Z3769,(R u96 Z1216 96)⟩,⟨(R u96 Z1537 96),(R u114 Z2792 114),Z4163,(R u96 Z1537 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
