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
private def s2614024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643981379) (lf 57349) (lf 57349)) (lf 7449485359) (lf 51132995510293) (lf 1085497268139327664)) (node (lf 92368641532038) (lf 16577257623) (lf 8389369947) (lf 2072701)) (node (lf 14429642887) (lf 46734143692805) (lf 123709890961617) (lf 3309875)) (node (lf 10846892702916925472774) (lf 15906611405) (lf 876643) (lf 1597603))) (node (node (node (lf 1409359877) (lf 117661971955796) (lf 1409359877) (lf 1409359877)) (lf 11216124826914795126800) (lf 1761367) (lf 2023603)) (node (lf 7674638256168252850316) (lf 16711622825) (lf 139103322218701) (lf 2089087)) (node (lf 4093911061) (lf 98530627489893313900199942) (lf 15906414757) (lf 3244363)) (node (lf 468400752277372936) (lf 16040730831) (lf 139104396091565) (lf 16644333688))) (node (node (node (lf 1105927) (lf 139652339056726) (lf 1105927) (lf 1105927)) (lf 1466419) (lf 9076798001593970114710) (lf 2007221)) (node (lf 7748434236364146507923) (lf 68723570810925) (lf 12913153249393756520526) (lf 3195139)) (node (lf 6509830161) (lf 468418346611163204) (lf 131407277777095) (lf 3342691)) (node (lf 876603) (lf 62128917192777) (lf 140203907735783) (lf 136350717116456))) (node (node (node (lf 1122313) (lf 16643981419) (lf 1122313) (lf 1122313)) (lf 32988905898004) (lf 14967087323) (lf 9187586568371679461560)) (node (lf 117110136283283) (lf 12617973936) (lf 14967038159) (lf 3326245)) (node (lf 29139809902597) (lf 1794243) (lf 66528037642281) (lf 9664266256)) (node (lf 3020201997) (lf 1080978823360118928) (lf 62129856946225) (lf 589891)))) (node (node (node (node (lf 9518817198302440767492) (lf 17046683715) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 50583239688212) (lf 811091)) (node (lf 94567664820356) (lf 1107986675349635222) (lf 68725987057741) (lf 68727664771132)) (node (lf 2214764553) (lf 117111747289221) (lf 8302034753247350751392) (lf 3326271)) (node (lf 11342766215) (lf 1695823) (lf 1925347) (lf 14228414548))) (node (node (node (lf 4630683653) (lf 15772319828) (lf 4630683653) (lf 4630683653)) (lf 16174686383) (lf 51682885648454) (lf 1859795)) (node (lf 1543675923) (lf 4228341811) (lf 1135030266232520916) (lf 69827176415294)) (node (lf 270233571573268492) (lf 118211393151111) (lf 1099005867595432100) (lf 3178833)) (node (lf 128104984289445) (lf 13893165199) (lf 15906480301) (lf 17046986878))) (node (node (node (lf 2617434119) (lf 131956428636256) (lf 2617434119) (lf 2617434119)) (lf 1482931) (lf 136904298930389) (lf 16712130775)) (node (lf 5704425491) (lf 16980091067) (lf 140202833862875) (lf 3293443)) (node (lf 15100813457) (lf 647245) (lf 9076870068535266394310) (lf 3211631)) (node (lf 1532077) (lf 101553310987325458780586000) (lf 140203907735727) (lf 13087703092))) (node (node (node (lf 1140924421) (lf 17046683755) (lf 1140924421) (lf 1140924421)) (lf 103915996881045) (lf 14967070931) (lf 8523849851)) (node (lf 116560313360530) (lf 103366442483872) (lf 53332690051153) (lf 3309863)) (node (lf 95119098552453) (lf 5436448837) (lf 16712016103) (lf 126453501706256)) (node (lf 12685025453) (lf 5704933395) (lf 508967238281003056) (lf 14362001475)))) (node (node (node (node (lf 1597573) (lf 15033172040) (lf 1597573) (lf 1597573)) (lf 16040452239) (lf 119311307415701) (lf 2023669)) (node (lf 11745239183) (lf 12416622761) (lf 6241820749) (lf 139105067180221)) (node (lf 1476558856) (lf 1630279) (lf 1013430876934635680) (lf 3293509)) (node (lf 15503581351) (lf 6375989319) (lf 68727060930605) (lf 15435874339))) (node (node (node (lf 11074084997) (lf 139652204838996) (lf 11074084997) (lf 11074084997)) (lf 132503030833321) (lf 122610110881991) (lf 16980582645)) (node (lf 10134659219) (lf 12550824091) (lf 1826911) (lf 1148555360443678942)) (node (lf 122056529363094) (lf 1035941177349128326) (lf 61029808365639) (lf 3211615)) (node (lf 8560118009301034123428) (lf 53331750412361) (lf 62129856897103) (lf 11274879016))) (node (node (node (lf 11208302727) (lf 15435915366) (lf 11208302727) (lf 11208302727)) (lf 1466515) (lf 136354476007636) (lf 2089207)) (node (lf 434197) (lf 16980091053) (lf 15101321431) (lf 3162391)) (node (lf 417827) (lf 12175328519692063703106) (lf 1908841) (lf 3342703)) (node (lf 1925295) (lf 123709085573265) (lf 131407143362735) (lf 123157382692916))) (node (node (node (lf 4899086345) (lf 139654083887216) (lf 4899086345) (lf 4899086345)) (lf 9002839869819446395028) (lf 16846119067) (lf 8523833403)) (node (lf 5838659591) (lf 680003) (lf 53332622934096) (lf 3244331)) (node (lf 11342749829) (lf 7315497029) (lf 16712081641) (lf 138548129792016)) (node (lf 11611185293) (lf 14430150867) (lf 132507192107185) (lf 15435874371)))) (node (node (node (node (lf 1335443) (lf 16107044936) (lf 1335443) (lf 1335443)) (lf 26941055115281) (lf 9003002018649834406036) (lf 2007219)) (node (lf 13892968591) (lf 16711622825) (lf 139103322218715) (lf 1139548161054572732)) (node (lf 14698111123) (lf 47833655336967) (lf 15235326117) (lf 3227975)) (node (lf 1384489) (lf 7449731087) (lf 16980517101) (lf 1925283))) (node (node (node (lf 11074183301) (lf 15772336214) (lf 11074183301) (lf 11074183301)) (lf 16174686377) (lf 8191327264458147414166) (lf 2072821)) (node (lf 10403111059) (lf 4094124085) (lf 69825498701911) (lf 140204243271902)) (node (lf 1318945) (lf 44535120453641) (lf 495453140528414758) (lf 3342687)) (node (lf 8560118009301034107016) (lf 53331750395977) (lf 69826438291535) (lf 126455112319016))) (node (node (node (lf 13355835527) (lf 138553901154406) (lf 13355835527) (lf 13355835527)) (lf 33538661720085) (lf 8255152219) (lf 2039929)) (node (lf 5704687637) (lf 12685090993) (lf 140202699612375) (lf 3178789)) (node (lf 1466531) (lf 1925325) (lf 66527500755017) (lf 10939924496)) (node (lf 3288703013) (lf 132505178579089) (lf 9372022478413690945710) (lf 131953475846196))) (node (node (lf 92918464454791) (lf 12416508055) (lf 68725987057755) (lf 17114816731)) (node (lf 14429642899) (lf 1728707) (lf 53332488618016) (lf 3178801)) (node (lf 6641602578041397330052) (lf 15906513101) (lf 1117024664621465768) (lf 12080021539)) (node (lf 15906218125) (lf 14430134419) (lf 1085498367919587504) (lf 1597547))))) (node (node (node (node (node (lf 155653) (lf 16644595832) (lf 155653) (lf 155653)) (lf 4228243495) (lf 50583239802948) (lf 1007715)) (node (lf 92368641532036) (lf 101167016493206) (lf 53332555767885) (lf 68726792364093)) (node (lf 2214780949) (lf 11953832472922519257092) (lf 123709890961569) (lf 3211583)) (node (lf 10847144907794593103878) (lf 14832738445) (lf 1007723) (lf 589859))) (node (node (node (lf 2483101701) (lf 123159530176596) (lf 2483101701) (lf 2483101701)) (lf 11879702697) (lf 52232641470535) (lf 2056419)) (node (lf 7674638256168252850312) (lf 1531963) (lf 139103053717709) (lf 69826438225983)) (node (lf 6241394709) (lf 98531217785703672605851654) (lf 1099008067021586628) (lf 3260747)) (node (lf 468400752277356552) (lf 14027448463) (lf 132507057627309) (lf 16912449571))) (node (node (node (lf 1543577607) (lf 126458870415456) (lf 1543577607) (lf 1543577607)) (lf 3959857203) (lf 123709622509781) (lf 16443416757)) (node (lf 1220629) (lf 8389107765) (lf 12913288357932669026382) (lf 3227907)) (node (lf 1319057) (lf 468414498119122952) (lf 131407277777063) (lf 3178861)) (node (lf 10994736881380318609442) (lf 53331750363153) (lf 132507192058063) (lf 138549740404776))) (node (node (node (lf 2751537159) (lf 16644923512) (lf 2751537159) (lf 2751537159)) (lf 103915996995749) (lf 14832853203) (lf 1121531562716496056)) (node (lf 117110136283269) (lf 12617973920) (lf 17114587351) (lf 3211559)) (node (lf 10773096719422698307588) (lf 1925339) (lf 62129453998121) (lf 116557896908816)) (node (lf 7315234853) (lf 1728595) (lf 62129856716849) (lf 1597512)))) (node (node (node (node (lf 1106053) (lf 17047249022) (lf 1106053) (lf 1106053)) (lf 16040468655) (lf 121510599237843) (lf 811059)) (node (lf 112161729937549) (lf 135252279607446) (lf 6510321741) (lf 563017030879117372)) (node (lf 17593662603272) (lf 13758931077) (lf 1013431976714764448) (lf 3350935)) (node (lf 15503532199) (lf 5436465223) (lf 2056427) (lf 14362001443))) (node (node (node (lf 4630814725) (lf 131955623329876) (lf 4630814725) (lf 4630814725)) (lf 132503030849681) (lf 51682885648406) (lf 1859763)) (node (lf 3422724115) (lf 8254906427) (lf 1135030266232520908) (lf 69826371108926)) (node (lf 10805797015) (lf 127007486173319) (lf 1099008066618687652) (lf 3211601)) (node (lf 101716168319113) (lf 16040845519) (lf 9298240007368015970476) (lf 98967321215016))) (node (node (node (lf 4764917767) (lf 136354475212896) (lf 4764917767) (lf 4764917767)) (lf 12550840499) (lf 123159866687700) (lf 2040055)) (node (lf 3556941843) (lf 139100906021045) (lf 15101321435) (lf 3326211)) (node (lf 1335331) (lf 647235) (lf 9076870068535266394278) (lf 3244399)) (node (lf 1925293) (lf 101553901283135817486237712) (lf 132507191861423) (lf 12080185396))) (node (node (node (lf 2751537157) (lf 17047576702) (lf 2751537157) (lf 2751537157)) (lf 6936804533563976614036) (lf 16846151899) (lf 8389615707)) (node (lf 116560313360516) (lf 1597507) (lf 53332690051105) (lf 3326247)) (node (lf 11611218085) (lf 6241787981) (lf 15638257833) (lf 9664552976)) (node (lf 11879686285) (lf 6107619411) (lf 508967238012370992) (lf 14362894422)))) (node (node (node (node (lf 1204359) (lf 15435874376) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 121510330671253) (lf 2056437)) (node (lf 13892722831) (lf 16711622837) (lf 8389369941) (lf 139105067049149)) (node (lf 2147663880) (lf 47834058006599) (lf 1859683) (lf 3342661)) (node (lf 127005338427527) (lf 7449731143) (lf 62129722466349) (lf 15436374118))) (node (node (node (lf 13221568645) (lf 123159664394326) (lf 13221568645) (lf 13221568645)) (lf 11879686289) (lf 122610110881943) (lf 2040053)) (node (lf 10403094675) (lf 16845856923) (lf 53332690034775) (lf 140204511772910)) (node (lf 122056529363086) (lf 1035945575395639430) (lf 56631493189671) (lf 3277151)) (node (lf 8560081976655523119240) (lf 62127843434569) (lf 62129856897071) (lf 116559507521576))) (node (node (node (lf 13355786375) (lf 15772467302) (lf 13355786375) (lf 13355786375)) (lf 12550824083) (lf 1794139) (lf 16577781975)) (node (lf 696341) (lf 139100905971885) (lf 140202833862863) (lf 3227927)) (node (lf 811043) (lf 1695949) (lf 66528037642343) (lf 3252619)) (node (lf 1532067) (lf 132505178595473) (lf 140203773255855) (lf 126455917625396))) (node (node (node (lf 40134926016521) (lf 138555109113976) (lf 40134926016521) (lf 40134926016521)) (lf 9002857884217955877012) (lf 9224371956933029675162) (lf 17114833147)) (node (lf 1252047976952643590) (lf 811075) (lf 436900847076114464) (lf 3260715)) (node (lf 12148121765) (lf 7315628109) (lf 16175145129) (lf 139647641436176)) (node (lf 15906218149) (lf 14698586323) (lf 132507057856721) (lf 15436636262)))) (node (node (node (node (lf 1597587) (lf 16643981384) (lf 1597587) (lf 1597587)) (lf 62125695672361) (lf 9002984002601856041108) (lf 2056439)) (node (lf 927837190414786694) (lf 12416622761) (lf 139103053766869) (lf 1139548160517701820)) (node (lf 14698373275) (lf 56629748359175) (lf 15906709701) (lf 3342663)) (node (lf 26940786663461) (lf 4058707078566841466894) (lf 16175177933) (lf 16107044899))) (node (node (node (lf 13221666949) (lf 131955757547606) (lf 13221666949) (lf 13221666949)) (lf 132503030800529) (lf 9076798002144061571222) (lf 16980549845)) (node (lf 12013723795) (lf 68723570860085) (lf 69825498701903) (lf 1148555360443678942)) (node (lf 270353) (lf 57729259986953) (lf 468430992672604198) (lf 3162467)) (node (lf 385069) (lf 62127843418185) (lf 69826438291503) (lf 11275165736))) (node (node (node (lf 11208417415) (lf 139653412798566) (lf 11208417415) (lf 11208417415)) (lf 32988906012708) (lf 6376087635) (lf 1121531563521933528)) (node (lf 3556941829) (lf 12685090977) (lf 14967070935) (lf 3195173)) (node (lf 1859747) (lf 1695939) (lf 66527500754985) (lf 92368640737296)) (node (lf 4094042157) (lf 132506252353681) (lf 1974385) (lf 136351522422836))) (node (node (lf 92918464454789) (lf 16577405095) (lf 6510321755) (lf 17114816699)) (node (lf 1237127) (lf 1859779) (lf 123710025212121) (lf 3244337)) (node (lf 1368103) (lf 14027432077) (lf 1925227) (lf 12080930868)) (node (lf 1433647) (lf 8043744303020015894674) (lf 8892402629997261095088) (lf 1925315))))) (node (node (node (node (node (lf 548869) (lf 16912449603) (lf 548869) (lf 548869)) (lf 7449468967) (lf 50583239802900) (lf 1007699)) (node (lf 112709673787525) (lf 135252279705766) (lf 68725987057749) (lf 68727664902236)) (node (lf 1543675913) (lf 11953868503918561476612) (lf 123709890896033) (lf 3277119)) (node (lf 11745435815) (lf 15906480269) (lf 1941739) (lf 1335368))) (node (node (node (lf 4630585349) (lf 126458065109076) (lf 4630585349) (lf 4630585349)) (lf 132503030849705) (lf 47834326425623) (lf 2056403)) (node (lf 7674638256168252833928) (lf 4228358203) (lf 9298167940976811344076) (lf 69827176546398)) (node (lf 6241624097) (lf 98531217821735768159698950) (lf 1099008067021586596) (lf 3293515)) (node (lf 128104447402149) (lf 14966972615) (lf 16980484301) (lf 16912769148))) (node (node (node (lf 2617319431) (lf 15033262176) (lf 2617319431) (lf 2617319431)) (lf 3557187603) (lf 136903762043093) (lf 17114800375)) (node (lf 172051) (lf 8389107757) (lf 12913288357382577635406) (lf 3252619)) (node (lf 15100813457) (lf 468418346611163144) (lf 128108608413863) (lf 3309933)) (node (lf 1433773) (lf 62127843385361) (lf 132507192058031) (lf 139649252048936))) (node (node (node (lf 4899020807) (lf 16912449643) (lf 4899020807) (lf 4899020807)) (lf 103916265447589) (lf 16846135515) (lf 1121530463204868280)) (node (lf 98966046916740) (lf 12617908384) (lf 17114587343) (lf 3227943)) (node (lf 10773132750418740527108) (lf 1053962173398220994) (lf 66527500509225) (lf 117657408552976)) (node (lf 7315365933) (lf 5839167571) (lf 62129722499121) (lf 14227767363)))) (node (node (node (node (lf 1204357) (lf 14227767368) (lf 1204357) (lf 1204357)) (lf 11745419407) (lf 121510599237829) (lf 679987)) (node (lf 112161729912964) (lf 135251876954262) (lf 8389402717) (lf 68726725247036)) (node (lf 17593662603272) (lf 14295801989) (lf 1013431976714698912) (lf 3178821)) (node (lf 127004935774343) (lf 6376005711) (lf 1941613) (lf 14362632278))) (node (node (node (lf 9463472261) (lf 136353669906516) (lf 9463472261) (lf 9463472261)) (lf 11879686313) (lf 47834259308566) (lf 1728691)) (node (lf 5570207763) (lf 12685107355) (lf 1135028616763703500) (lf 572024230268092478)) (node (lf 14966595735) (lf 127008023044231) (lf 1099008067021340836) (lf 3342673)) (node (lf 128105521160357) (lf 16040714383) (lf 1957999) (lf 11274838056))) (node (node (node (lf 4765048839) (lf 138553498501216) (lf 4765048839) (lf 4765048839)) (lf 12148170899) (lf 136354006221012) (lf 17114783975)) (node (lf 46732801122323) (lf 12685058221) (lf 123710025162959) (lf 3350935)) (node (lf 303139) (lf 876623) (lf 9076843046387410583718) (lf 3285391)) (node (lf 1433763) (lf 101553901350691461298487312) (lf 140203773452495) (lf 116560312827956))) (node (node (node (lf 4899020805) (lf 136355548954736) (lf 4899020805) (lf 4899020805)) (lf 9002857885867424759972) (lf 14967070875) (lf 8389615675)) (node (lf 1237015) (lf 565315) (lf 53332689952801) (lf 3162411)) (node (lf 99517145063557) (lf 7315529805) (lf 132506789404841) (lf 15771762704)) (node (lf 15906250925) (lf 5839151123) (lf 508966138500743216) (lf 15033172035)))) (node (node (node (node (lf 1335431) (lf 876616) (lf 1335431) (lf 1335431)) (lf 62125695688745) (lf 9003002018649834406084) (lf 2007267)) (node (lf 11745222791) (lf 1515689) (lf 8389369933) (lf 1139548161054703836)) (node (lf 2147647496) (lf 56630151028807) (lf 13060772241828601151522) (lf 3162439)) (node (lf 15503515783) (lf 5302181903) (lf 13429734148749316948012) (lf 1925155))) (node (node (node (lf 10000375941) (lf 126458199326806) (lf 10000375941) (lf 10000375941)) (lf 16174686381) (lf 119311441649815) (lf 16712114389)) (node (lf 12013707411) (lf 1126003273486450842) (lf 69825498701915) (lf 140204511772894)) (node (lf 122056529330318) (lf 44535120453701) (lf 61029808136231) (lf 3293535)) (node (lf 8560118005452542083208) (lf 44535523123217) (lf 69826572574799) (lf 117659019165736))) (node (node (node (lf 10134610055) (lf 131956831289446) (lf 10134610055) (lf 10134610055)) (lf 1482805) (lf 6376104027) (lf 2023655)) (node (lf 3556941829) (lf 1135011022429913260) (lf 15101321423) (lf 3277079)) (node (lf 1351843) (lf 1679555) (lf 62129454243913) (lf 3187075)) (node (lf 1925307) (lf 132506252353741) (lf 8855513644349823500462) (lf 12080472116))) (node (node (node (lf 4899282953) (lf 139654620758136) (lf 4899282953) (lf 4899282953)) (lf 9002857885867424645268) (lf 1810525) (lf 16980599003)) (node (lf 1237139) (lf 1614019) (lf 53332622934048) (lf 3309867)) (node (lf 11611185285) (lf 14027432133) (lf 16712016041) (lf 11274616867)) (node (lf 12684992653) (lf 14295916691) (lf 132507057856689) (lf 876611)))) (node (node (node (node (lf 873787397950718084) (lf 16912449608) (lf 873787397950718084) (lf 873787397950718084)) (lf 62125695639569) (lf 9003002017000365523092) (lf 2023651)) (node (lf 7674566190327676371080) (lf 16711622837) (lf 123709890928845) (lf 9335178535360133824700)) (node (lf 119859250946194) (lf 56630687948871) (lf 15906709669) (lf 3162443)) (node (lf 468400752277372964) (lf 14027448519) (lf 16175177901) (lf 16107462768))) (node (node (node (lf 13221798021) (lf 136353804124246) (lf 13221798021) (lf 13221798021)) (lf 16174686353) (lf 9076770979996205891734) (lf 16980549813)) (node (lf 14161207443) (lf 8389107771) (lf 69825364451415) (lf 3162371)) (node (lf 794657) (lf 44535120437257) (lf 495453140528185382) (lf 3228003)) (node (lf 483373) (lf 44535388905489) (lf 110620845065368920025317422) (lf 15771959336))) (node (node (node (lf 13355901063) (lf 16107044971) (lf 13355901063) (lf 13355901063)) (lf 32988906012692) (lf 8255168603) (lf 1121531563521933496)) (node (lf 5704687637) (lf 12416589985) (lf 17114587355) (lf 3227941)) (node (lf 1351717) (lf 1794255) (lf 57731273269289) (lf 98965710602256)) (node (lf 7315267629) (lf 1080987069898670284) (lf 62129856946281) (lf 138550545711156))) (node (node (lf 79174032212100) (lf 16577405079) (lf 68725718605909) (lf 16846119099)) (node (lf 14429642887) (lf 1613893) (lf 123710025179345) (lf 3227955)) (node (lf 56628003282983) (lf 14832738501) (lf 893035) (lf 1597475)) (node (lf 3288719399) (lf 1744981) (lf 1085498367919390896) (lf 16107044931))))) (node (node (node (node (node (lf 548871) (lf 16913031292) (lf 548871) (lf 548871)) (lf 7449600047) (lf 46734747664404) (lf 1007667)) (node (lf 112711552868493) (lf 135252279705750) (lf 6510321749) (lf 68727664902204)) (node (lf 2214780937) (lf 14295867589) (lf 1013431976714764496) (lf 3309887)) (node (lf 127005338443943) (lf 8707854109071898083468) (lf 1958123) (lf 14227767331))) (node (node (node (lf 2483200005) (lf 14227955796) (lf 2483200005) (lf 2483200005)) (lf 11879702673) (lf 52232641372183) (lf 2056371)) (node (lf 1204243) (lf 4094124083) (lf 1008927827197329612) (lf 69827176546366)) (node (lf 6241624085) (lf 127008023109831) (lf 1062977070576468132) (lf 3342667)) (node (lf 128104984289447) (lf 16040714439) (lf 16980484269) (lf 17046683683))) (node (node (node (lf 4764803079) (lf 15772418144) (lf 4764803079) (lf 4764803079)) (lf 11289668610479358230546) (lf 136904298930391) (lf 16712130791)) (node (lf 3556941843) (lf 12685107381) (lf 123710025195735) (lf 3260675)) (node (lf 1843361) (lf 468418346611146760) (lf 131407143297191) (lf 3342701)) (node (lf 1417379) (lf 62128917192721) (lf 140203907735759) (lf 12080144436))) (node (node (node (lf 40134925950983) (lf 16913358972) (lf 40134925950983) (lf 40134925950983)) (lf 101716973625493) (lf 14832853147) (lf 2056315)) (node (lf 116558232961156) (lf 12349472928) (lf 1843297) (lf 3260711)) (node (lf 99517413531813) (lf 1679437) (lf 16175145191) (lf 123154966773776)) (node (lf 11879686309) (lf 6107603027) (lf 508967238281003088) (lf 14228676692)))) (node (node (node (node (lf 1335429) (lf 14362001480) (lf 1335429) (lf 1335429)) (lf 16040452263) (lf 134705007239381) (lf 67076786634802)) (node (lf 9731956871) (lf 1515701) (lf 68725718556749) (lf 139105067180253)) (node (lf 2147663892) (lf 954875284410613892) (lf 1013431976446263456) (lf 3227973)) (node (lf 11745419399) (lf 7449747535) (lf 68727060930637) (lf 15033720928))) (node (node (node (lf 10000343173) (lf 138552693194836) (lf 10000343173) (lf 10000343173)) (lf 97318390276241) (lf 51682885550102) (lf 9224480056518695862450)) (node (lf 3422740499) (lf 16845873339) (lf 1135030266232471756) (lf 140204578824415)) (node (lf 87971266216078) (lf 963883583311200390) (lf 1892455) (lf 3162451)) (node (lf 6789194545579406164104) (lf 1712209) (lf 69826572574823) (lf 13087604776))) (node (node (node (lf 10134560903) (lf 139653010145376) (lf 10134560903) (lf 10134560903)) (lf 1532083) (lf 136354476007638) (lf 17114783959)) (node (lf 172037) (lf 16980091061) (lf 140202833862871) (lf 3178761)) (node (lf 319523) (lf 876635) (lf 9076870067985174806694) (lf 3309935)) (node (lf 1532079) (lf 132506252353743) (lf 140203773452463) (lf 117659824472116))) (node (node (node (lf 2751602697) (lf 138554572243056) (lf 2751602697) (lf 2751602697)) (lf 9002857885867424759956) (lf 14698569883) (lf 8523833435)) (node (lf 5838659603) (lf 581699) (lf 53332555735073) (lf 3195179)) (node (lf 12148088997) (lf 6241755205) (lf 136904835915945) (lf 136349106503696)) (node (lf 12684992677) (lf 102157552558725185994768402) (lf 132507192107217) (lf 15033983072)))) (node (node (node (node (lf 1597575) (lf 1925192) (lf 1597575) (lf 1597575)) (lf 62125695688721) (lf 8117540287063797563540) (lf 2007251)) (node (lf 113811198697607) (lf 2039993) (lf 123709890978005) (lf 1139548161054703804)) (node (lf 1269787) (lf 56630687899719) (lf 1892579) (lf 3211591)) (node (lf 8486285992611741450374) (lf 7449862223) (lf 13429788191944845393964) (lf 1335403))) (node (node (node (lf 11074117765) (lf 14362173526) (lf 11074117765) (lf 11074117765)) (lf 11879653521) (lf 9076798002144061571270) (lf 16712114357)) (node (lf 14161191059) (lf 1548349) (lf 53332690001999) (lf 140204511707358)) (node (lf 122056126677134) (lf 40136939708425) (lf 495453140528414790) (lf 3318163)) (node (lf 8560118009301034123400) (lf 62128917192783) (lf 69826572574767) (lf 123156577386536))) (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 33538661834773) (lf 6241869907) (lf 2023639)) (node (lf 5704425477) (lf 174826577149998) (lf 17114603743) (lf 3326231)) (node (lf 1368227) (lf 1794253) (lf 62129454243881) (lf 3219847)) (node (lf 1053944579064430754) (lf 123709085556881) (lf 9372026984762365821102) (lf 15772057652))) (node (node (node (lf 79791760605864921497911300) (lf 139654889193596) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12416606359) (lf 53332555817045) (lf 16980598971)) (node (lf 14429642899) (lf 1630403) (lf 53332622835744) (lf 3326251)) (node (lf 12148056197) (lf 14832771277) (lf 136905372803241) (lf 11275624488)) (node (lf 15906349229) (lf 14698602707) (lf 1085498367919587536) (lf 1925187)))) (node (node (node (node (lf 1089541) (lf 17046683720) (lf 1089541) (lf 1089541)) (lf 11215841098488869093392) (lf 9003002018649834291348) (lf 2023635)) (node (lf 7674638247921714299016) (lf 136901614280873) (lf 139103322218709) (lf 1139544861982818492)) (node (lf 4093911067) (lf 56630687883271) (lf 15637979301) (lf 3195211)) (node (lf 468396903785332744) (lf 14966989007) (lf 139104396091597) (lf 16643981347))) (node (node (node (lf 7231862348606289805445) (lf 138552827412566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8855234388183685070992) (lf 9076798002144061472918) (lf 2007253)) (node (lf 14161240211) (lf 4094074925) (lf 69825364418639) (lf 3187075)) (node (lf 6509830161) (lf 57729259970569) (lf 495452590436827174) (lf 3309923)) (node (lf 876591) (lf 62128917192781) (lf 110621361578709332567638062) (lf 131952670539816))) (node (node (node (lf 13356032135) (lf 16108052592) (lf 13356032135) (lf 13356032135)) (lf 29140413874196) (lf 4501428942933745877018) (lf 1121531563521802424)) (node (lf 46732801122309) (lf 103366442483872) (lf 140202699579599) (lf 3309861)) (node (lf 29140078370853) (lf 1925327) (lf 66528037642313) (lf 13087408144)) (node (lf 4094009381) (lf 1008921229322190992) (lf 62129856946257) (lf 139650057355316))) (node (node (lf 92368171745412) (lf 12013854871) (lf 6241869909) (lf 9372081034554964132026)) (node (lf 1761431) (lf 46734412161093) (lf 123710025179297) (lf 3277107)) (node (lf 56627600613383) (lf 15906480325) (lf 909419) (lf 1335363)) (node (lf 4228259887) (lf 51132995624981) (lf 1085498367650955440) (lf 16107724912))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa2a43cc3170851 0x9d2141c2830c42 0xa1a135c26b0c32 0x19a435442758492) (w 0x21ee1f2842a8517 0x21f634286050805 0x1a6a43fc6050d51 0x97234dc69f0c26)) (q (w 0x137c21b469f81b2 0xc5c21748818c9e 0x149c30a852c9107 0x14b6108809a8a4f) (w 0x2216310862b0a95 0x221e30f86250d61 0x19d4444c5990d29 0x132c1b2488b8c76))) (q (q (w 0x1834215488d89aa 0x107c30b8416911f 0x107e3398694882f 0xf9420248918c76) (w 0x2256327843a9127 0x10e621c861f087d 0x10fe128824f0239 0x107a373c74d0dcd)) (q (w 0x1f6c3ee87df0c62 0x1f642cc87dc883f 0x226630d8694912f 0x6d244dc1471099) (w 0x19cc34c489d82de 0x22860a3884a913f 0x198a451c3e50851 0x1c7a331c6650c22)))) (q (q (q (w 0x18f444f46658eae 0x18d432d48a5859e 0x22a626b850a914f 0x154c2f548ab828e) (w 0x22be3288286915b 0xa1a458c5990a45 0x18c432f48b38cae 0x22de30286a4916b)) (q (w 0x19cc34b48b98852 0x22f6310826e9177 0x1f7245fc22d03ad 0x1a6a460c6370c62) (w 0x189c34b48c38b32 0x18ec41648c58c32 0x18ec3e648c78c62 0x1cdc39248c98c7a))) (q (q (w 0x232e0e183510dea 0xb442c385c903ad 0x192432f48cd8592 0x23460c48288919f) (w 0x9ba469c64b0cbd 0x22e246ac0e1049a 0x17e21cac3950732 0xb3c34c43998b92)) (q (w 0x1b3437b48b98c7a 0x62414146f78386 0x236616782e091af 0x75a46dc251050d) (w 0x1d4c36948dd8cee 0x1b5e36686d68da7 0x200e3d088030039 0x197246fc1850505))))) (q (q (q (q (w 0x55c0da48e1853e 0xf9420348e382aa 0x239e33786a891cb 0x17e2474c67508e5) (w 0x183420348eb8b32 0x1bd637a81c291db 0x142a477c6450cbd 0xe9c2ec48f188ce)) (q (w 0x23d630c869491e7 0x23de0a384d70269 0x56447cc6570511 0xb0c34448fb82ae) (w 0x11d434448fd891a 0x2406334868891ff 0x1052481c6670d11 0x18cc3304905860e))) (q (q (w 0x242610482de920f 0x1a22485c67d0c5d 0x183412e490d8c0e 0x244625c8428921f) (w 0x1d22489c3c109ed 0x24562de83510cca 0x1bc448bc7530d85 0x1c3418249198012)) (q (w 0x246e1a8871d0d7e 0x148c29481f30b55 0x7b40f981b8923b 0xb4c0eb491f8b56) (w 0x245c39042d38596 0x4da48bc3510012 0x23404f4921887e 0x249624684f89247)))) (q (q (q (w 0x1a1a493c11d026d 0x9241384929856e 0x24b62c685229257 0x1492497c2fd0805) (w 0x5cc13649318b4a 0x1b2e36686ca9267 0x1022366c24d0181 0x93c31749358186)) (q (w 0x24e609c84f8926f 0x24ee35f870d0605 0x75a49ec3510e3a 0x19a4342493f849e) (w 0x121c06e84049283 0x251617e85289287 0x97a4a3c2a10cb9 0x252620280d90c1a))) (q (q (w 0x13e24a5c2b705c9 0x168c1b2494d8782 0xbdc2ff85f9073a 0x17fc0f685f6929f) (w 0x254e319865c92a3 0xd124aac67b03ad 0x1d44abc5630782 0x256e068811492b3)) (q (w 0x13da4aec5630341 0x191c4a9495f878e 0x23824b0c2970a8a 0x1b0c00448e18c6e) (w 0x18cc29146c38d8a 0x258e10482e08d8b 0xb921efc3df0bed 0xa4c3ef49658412)))))) (q (q (q (q (q (w 0x25a6037811292cf 0x17ea485c3f71215 0x3b4087496b8b1a 0x25be1b8868492db) (w 0x1c7435f87430b29 0x24fc143497186a2 0x9b24b9c1570322 0x61c0eb49758492)) (q (w 0x25e606c840892ef 0xd1248cc9190385 0xa4c495497b80ea 0x1ec44a687be9257) (w 0x25fe06c894892fb 0x18ba4a2c15d1289 0x13e24c0c67b04a6 0x26161e08983890a))) (q (q (w 0x70a4c3c3c10681 0x181434246f18de2 0x1d41a14989880a 0x263609c81149317) (w 0x75a390c72106a1 0x1814344498f858e 0x19724c9c4031323 0x23b412f4995852e)) (q (w 0x9ba4ccc0d9132f 0x34c204499b8072 0x7bc137499d890e 0x268606c825e933f) (w 0x4f44d1c0d30229 0xa4c4ba49a580ea 0x26a62d3869c934f 0x26ae03a80710eb5)))) (q (q (q (w 0x4524d6c6471329 0x18c44ca49af80de 0x26c61498274932b 0x101a4d9c5a70a49) (w 0x191c32e49b585fa 0x26e630386a8936f 0x1afe35f86bd0011 0x1af24ddc4870809)) (q (w 0xb7a35ec0091276 0x121c27a493b856e 0x26fe09e84f4937b 0x13d24e0c0d91125) (w 0x162c4aa49c38962 0x271624284f492ab 0xb5a4e3c14305bd 0x1c7c3ab89c98e06))) (q (q (w 0xf9421649cb86a2 0x273e33986b2939b 0x452197c2f7065d 0x1b408a49d181aa) (w 0x275648987b093a7 0x13d24ebc30d0a51 0x12c435d49d98972 0x2776486825c93b7)) (q (w 0x18bc4efc24104b9 0x344161825c93c3 0x23f633488fc93c7 0x1f124f2c0ed0269) (w 0x18ba4f3c7b50972 0x224a4f4c3f504a2 0x27b606e89eb890e 0x10124f7c2c30d3d))))) (q (q (q (q (w 0xfc421d49f18186 0xacc158862e93e7 0x164416086868563 0xd4433287308567) (w 0x26a262c4c50ccb 0xb344c749f5841a 0x27de0bb8270931f 0x1a924fcc0bd07f5)) (q (w 0x1bc3b349fb8b6e 0x18dc149865c93fb 0x28060ae826093ff 0x23924aec07512b9) (w 0xdfc2924a0381b2 0xe742844a058a52 0x28261e285ec940f 0x1a22505c0750341))) (q (q (w 0x224a506c2c30926 0x284606e8a0f8926 0x284e2ff83790bf1 0x16243fd89f90c5d) (w 0x2924fcc58b06c6 0x182429b4a158272 0x263a50cc42d142f 0x286e17382e3044e)) (q (w 0x39a50ec0d3141d 0x111c4674a1f8162 0x28861e28344919f 0x28a511c4930809) (w 0x16bc3524a258122 0x18d4224865e944f 0x15a428b854c9453 0x173c0eb4a2b8c8e)))) (q (q (q (w 0x28be31b88ce945b 0x269a518c4cd086d 0x10da4cdc2491336 0x10f2519c3f7098e) (w 0x28d632b80f907f2 0x28de32b84cf0d69 0x28e603a806f0ec1 0x28ee1678867131d)) (q (w 0x1ad251ec5690cb9 0xbf42954a3f89ae 0x290e2b887d89483 0x25d405880391005) (w 0x175a522c24904de 0x16ec4654a47874e 0x182429d4a498b72 0x2936319865e9497))) (q (q (w 0x14e2527c5170a95 0x180c29b4a5182f6 0x295633486a494a7 0x22363e487d71119) (w 0x143a52bc4d10a1d 0x106a52cc3cf099a 0xc442a74a5b8a3e 0x191c2b4890694bb)) (q (w 0x29861e2834694bf 0xa1a531c20905cd 0x6441424a6581da 0x29a6249890094cf) (w 0x4c34c849f01cd 0x19441424a6b8016 0x27ce22189f294db 0x29be2b2855b1025))))))) (q (q (q (q (q (q (w 0x1a5a538c58d0a55 0x16bc4124a738b32 0x159c2fc4a759056 0x29e6029854c94ef) (w 0x153a53dc5af14a9 0x153c2bc4a7d8a2e 0x153c31186b294ff 0x18ac1364a818c9a)) (q (w 0xbf41a34a838c2a 0x18543158270950b 0x2a261bc8510950f 0x22545c3850119) (w 0x19342a546cb8d96 0x159c329854c951b 0x7b42954a8f8a2e 0x2a4e03983469523))) (q (q (w 0xa1254ac229131d 0x8743b94a9794c6 0x19044fb4a9990e2 0x2a6e18b842c93ef) (w 0xa1254ec3170a79 0x19cc3598a9f841e 0x16bc2f54aa18ca2 0x195413a4aa3878a)) (q (w 0x2a9e2cd85fc954b 0xa0a4cfc99f04e1 0x16bc2f44aa982f6 0x2ab6157862e9557) (w 0x2abe141820d0269 0x9d2558c2090505 0x16bc54e4ab38ca2 0x92455082d2956b)))) (q (q (q (w 0x2ade4aa86b29543 0x20aa469c63711a5 0x1d8255cc763043a 0xb9a55dc819043a) (w 0x15c432e4abd828e 0x4c00580e6957f 0x2b0e02d82849583 0x2552562c49f0831)) (q (w 0xb240eb4ac78416 0x18e434b4ac985a2 0x7140e782d49597 0x2b2410589ce959b) (w 0x2b4631386b2959f 0xb9a569c5170a91 0x19a43534ab19562 0x1ad42e4895495ab))) (q (q (w 0x158440c4ad78d72 0x2a541714ad98aca 0x188c2954a9585ce 0xb8a56ec69515b7) (w 0x186c35c4adf859e 0xeb429646b78d6e 0x1ae602b89f48a5b 0x176233fc58b0cfd)) (q (w 0x161c2ea45d98b0e 0xcc617b83308bab 0xc3a1fdc2f907f5 0x55c0cb430f85ea) (w 0xcce17b8332832f 0x16aa2ebc5870bad 0x5540bc45ab8b0a 0x23ce2c388f282f3))))) (q (q (q (q (w 0x26c24d3c637134d 0x18dc49549b18c96 0x27d632589fe9257 0x291a4ffc28f1565) (w 0x15f42cb4a478b0e 0x16562be85948b2f 0x60a0c0c14f0301 0x5441234183829e)) (q (w 0xfbe17883ee848f 0xc0a182c2ed0609 0xbbc190430385da 0xc9617783248643) (w 0x16fa191c2ef0645 0x15fc2de45bf8afe 0x14562c085148b7b 0x5920b1c14d02c5))) (q (q (w 0x3ec46b4165829a 0x24c631c893091af 0x266a4d9c6391365 0x18fc4eb499b8526) (w 0x234e14e88d293af 0x25ca559c63915b9 0x72c4a749738caa 0x247e2c2891e929f)) (q (w 0xe5256ec14305c5 0x15fc5244395897e 0x2a8e2aa8aa29493 0x22364c6c90011) (w 0x1b1c00446c18d82 0x1b1e37681c28013 0x70a376c6ef0385 0x1bf412341c38de6)))) (q (q (q (w 0x1bce37f82468ddf 0xd42123c701048d 0x1c7c1a846fd8e3a 0x1c0639183508dff) (w 0xd4238ec72506a1 0x1cbc1f743518e4e 0x1c7e39e851487df 0x1452391c7410a29)) (q (w 0x1cec28a47258e7e 0x1b463aa86d08a2b 0x1b1a38ac7550e29 0x1d5437e46c78eaa) (w 0xfbe3aa83ee8dfb 0x1b6a28ac7550a29 0x1d5c36046db8eae 0x1bb63ab86ec8d83))) (q (q (w 0x1b7237fc7570dfd 0x1d4c37246dd8ea6 0x1c3e3a9870e8dcb 0x1bba38cc7530e31) (w 0x1d4c38f46ef8ea6 0x263a680088e3f 0x1c020e1c74d0385 0x1cdc38847018e9a)) (q (w 0x1c9e39b87348e23 0x1c72364c7370d91 0x1c2c384471d8e6e 0x1b8638586e08e13) (w 0x72375c70b0dd5 0xd6c00e470b8ff6 0xbe617c801c86b7 0x7217ac2f50039)))))) (q (q (q (q (q (w 0x1fe400e472f8efa 0xbae175801c8e6b 0x7217bc2f70039 0xd5400e42fb85f6) (w 0xd861b0801c86ab 0x7239bc7af0039 0x1f9c00e473b8fc6 0x1cfe403801c8e7b)) (q (w 0x723a0c80b0039 0x1fac00e474d8ffe 0x1d563f9801c8ea7 0x723abc7ef0039) (w 0x1d7c00e477d8f92 0x6e00d8364803b 0xd923afc78106c9 0x5c1b240118022))) (q (q (w 0xd963cc875e802f 0x1cba385c7990e15 0x1e5c39a472f8296 0xbae3bf82ea8e6b) (w 0x235a17dc15b05f5 0x18dc4cd475f852a 0x1c8e0a987228f03 0x1452392c1530e49)) (q (w 0x54c38f451582a6 0x1cde3bb87368e3f 0x1cf23ccc7850e75 0x1e9439f473d8f12) (w 0x1d063d487408e7f 0x1d4a3a6c79d0e99 0x1e4c3aa47538f1a 0x1d5e3c787568eab)))) (q (q (q (w 0x723bec77b0ef9 0x25cc141401d8eb2 0x1ebe14d88d88eb3 0x1a323e4c60b04bd) (w 0x90c48c47e394e2 0x9740b087e7848a 0x6c40147eb84c2 0x1fbe4318011002e)) (q (w 0x62c3f9c6550a99 0x166c1ea85f68ff3 0x1f2c18b87d28ff7 0xfb418c86c28fff) (w 0x1f4a403c42b085e 0x9c2405c7d90b5e 0x15b444248d782da 0x157c50448d98b82))) (q (q (w 0x266e03781a292e7 0x1adc0f4c1e9158d 0x138c17382e30d6a 0x8744cd4a098c9e) (w 0x29c656782e69337 0xb8c564822705cd 0x29c653882e2959f 0x9b2570c5ad0d4d)) (q (w 0xf9c48b4ae38072 0xf041a3491787d2 0x23b6476825c95cb 0x1a6c34c81ed11b9) (w 0x18d4222865e91bb 0x5fc48c4ae78c92 0x19cc35a491982fa 0x5740bd819c95d3))))) (q (q (q (q (w 0x8cc11381d695d7 0x239e25a88e68467 0x2bb61db83bf06a1 0x276a577c0cf0229) (w 0x15fc2f44af18b5a 0x2436a4af38afa 0x1d142cb46d581e6 0xf9c2024af58e3a)) (q (w 0x2be607f828695ef 0x2bee32b8249051e 0x13d257ec13912d9 0x2c0623b8aff896a) (w 0x25d2581c64f15d1 0x19dc34c4b05851e 0x2c262718b02960f 0x1fba57fc47b15fd))) (q (q (w 0x22ec34c83810936 0x3143644b0b8ce6 0x4400b8740961b 0x11d42024b0f90d6) (w 0x2c4e2c685e69623 0xb7a58ac5af0a6d 0xa3c1434b17851e 0x2c6e1df84f89633)) (q (w 0x179a58ec0750225 0x1a1c4324b1f8b5e 0x1062590c57d0b06 0x160c3424b238186) (w 0x2c9e3368688964b 0x193c35d4b29857a 0x3dc07e88029657 0x7fc10086a6965b)))) (q (q (q (w 0x7fc10086aa965f 0x2cce06181149663 0x88611086c70df1 0xf2c394c6fd0e51) (w 0x924147826e8797 0xb841668ad6966b 0x3e439f4b37851e 0x15f45924b398202)) (q (w 0x53c0a6819e964b 0x2cf60a182e49677 0x45259fc04b0a75 0x14da5a0c06b01ae) (w 0xb3c59a4b43872e 0x12459f4b458c7a 0x2d1e03a819e967f 0x25d25a4c3b10e41))) (q (q (w 0x2d2e147863d059e 0x2d3639080c50d85 0xffc22b80ad07dd 0xffe3138698815b) (w 0x18f41678b4f84e6 0x160c2bf86a496a3 0x2194452886896a7 0x2d3e31e8b4e96ab)) (q (w 0x20ba5abc5c10d6d 0xfc420e4b598c86 0x2d762c6869496b7 0x12ec27b838f0d49) (w 0x2c661248b1896bf 0x4525b0c03d05e9 0xf0c1a34b6380ea 0x2d9e0c8828c96cb)))))))) (q (q (q (q (q (q (q (w 0x2c625acc63d16b1 0x38c39f4b698cae 0xb3c3d28a3a96d7 0x2d860aa8b609477) (w 0x2db618884b10871 0x2dbe3b9823d10e1 0xa325b8c6710d4d 0xdb443e4b7382f6)) (q (w 0x7944b84b7586d2 0x2de63a885bc96ef 0x152a5bdc66b0d11 0x2b5a5bec5c50322) (w 0x2cde3288b37046a 0x6c00880170ea5 0xa3c1704b7f9072 0x195c596843a9703))) (q (q (w 0x2e160bd819e9707 0x2ada5c3c3e70805 0x2e1255bc2350452 0x8f459e4b8982ba) (w 0x2e361ae84aa9717 0xd0a5c7c6770d2d 0x5c5b04b9185fa 0x2e5624684f49727)) (q (w 0x2e5e25d84b50e39 0x2e6625d84b50e41 0x2c3e435801b161d 0x2e6e1f884450831) (w 0x75a5cec1431435 0x9b25cfc2350452 0x11025d0c15902aa 0x2e960768ba38622)))) (q (q (q (w 0x1d325d3cb990d49 0x2ea642f801b002e 0x13da5d5c4e1086d 0x2b8c1374bad8962) (w 0x2ebe1fc82f895c7 0x2ec62cf84a31121 0x9ca5d9c6450cb5 0x1c45b244138826)) (q (w 0xd041c884f696cb 0x1940894bb58762 0x2d0e18a8b42976f 0xd1c1a080650649) (w 0x2eee38887449773 0x2ef61c7838b0a6d 0x2825dfc2410c1d 0xa125e0c0a3005a))) (q (q (w 0x136421b4bc3830a 0x2f1e1d38330978b 0x2f41fd4bc98a82 0x12bc1ab84a89797) (w 0x12be3a185948953 0x2f360a083c309ed 0x284051802d0119 0x2f3e0768282805b)) (q (w 0xe0c0464bd182f6 0x27405181eb006a 0x7ae31a841a813b 0x29c25e9c651139d) (w 0x2e7c1734a718ca2 0x2ada5eac2e30592 0x29e255bc64d0b82 0x18fc20d405180a2))))) (q (q (q (q (w 0x2f5e31988ee94f3 0x13c25ecc3c70bd9 0xe941984bdb8962 0x14da5eec43d0876) (w 0x1aaa5efc5b1062a 0x15643dc4be18b5e 0x18742944be38f62 0x292c43c4be58c22)) (q (w 0x220c076828302f6 0x2f9e18b85591497 0x10725f4c55f0f7d 0x25842a54beb8a42) (w 0x145c2924bed8a92 0x15a428b86c497df 0x3ec39b4bf18b1a 0x38c4fb4bf381ea))) (q (q (w 0x2fde1f8843c97eb 0x2fe607180e10e6d 0x9243258ac31361 0x2fee1d785fc9587) (w 0x6442e78ad114d9 0x2ffe02d819697fb 0x1cda600c2130bd1 0xa1c14280b100b6)) (q (w 0x15a428b8bec9807 0x16d43524c058c8e 0x3bc07886ca980f 0x30263908351100e) (w 0xe6a605c1ed05c1 0x16d41898395872a 0x166444c8abe8737 0x1b743904c0d8c66)))) (q (q (q (w 0x304618b8344981f 0x2afa609c64515d1 0x2a7c4aa4c158c62 0x24ca60bc6b70d6a) (w 0x8cc16f4933859a 0x8240cb4c198286 0x307624f869a9837 0x2b3a60fc0711441)) (q (w 0x4045fb4acf8292 0x11e425984f497ef 0x115422d84049843 0xbc406c84069847) (w 0xec20c4c2585da 0x30a631a8c27882a 0x34c615c13d021d 0x30be09e84f8985b))) (q (q (w 0x4f4618c0d1021d 0x30162d68c049867 0x106261ac5c90d6d 0x18e434c4c378c7e) (w 0x30ee0a3850a9873 0x30f621d86110831 0xbb4177855f130d 0x30fe0a28508930f)) (q (w 0x1ac2620c3db0a19 0x2442621c64d0b82 0x281a622c2f105de 0xbbc2164a07899a) (w 0x18e434a4c4785e2 0x134c35b4c498b32 0x4d2626c5c71897 0xd0a627c50f0746)))))) (q (q (q (q (q (w 0xbb41778c518aca 0x31560f9817898a7 0x315e0b7829b04d5 0x3072629c07518a5) (w 0x1f8262cc49f17d6 0x135c35b4c5b98a6 0x317e3208ae298bb 0x171c630c4e50d6d)) (q (w 0x319636e816298c7 0x452633c63b1589 0xf442874c6980e2 0x10ec1d2843c98d7) (w 0x1924222843a98db 0x31c661287e498df 0x106a639c29d04dd 0x2afa63ac41906fa))) (q (q (w 0x15a432d4abf8c66 0x10dc02e843a98ef 0x19241f8844518f3 0x31f607e844098f7) (w 0x14a263fc5990a49 0x4c08e4c81861e 0x191c3198c769907 0xbc4177842898ef)) (q (w 0x321e1328524990b 0x3226005801301c9 0x31ca645c0710225 0x5044af4c738c6e) (w 0x19dc238811c991b 0x186c3128c7888e3 0x2a26544869a991f 0x2b52236c46d11e1)))) (q (q (q (w 0x135c28648f18b5e 0x324e11c86009923 0x16aa64ac599171d 0x145c2944c9783f2) (w 0x23a626388e89933 0x326e17682ef0685 0x1ada539c63914e5 0xbda64ec39f0742)) (q (w 0x18ec4824c9f98f2 0x32863128694920b 0x18ec1ba8379082a 0x32960b281a29947) (w 0x29ca653c47509f1 0xe842fc4ca98ce6 0x32b62e585f89957 0x10ea657c331086d))) (q (q (w 0x10ea658c3f709b6 0x31542914cb387ee 0x32d630b86290a52 0x143265bc18b0369) (w 0x32ee2588cb9875e 0x2c52458c6391161 0xa3258ac2f305de 0x19cc4444cbd8cae)) (q (w 0x8142df48898c72 0x330632886ba997f 0xa1a661c6310cb9 0x18ec20a4cc58c5a) (w 0x127c4484cc7893e 0x332e0c582889993 0x22ea666c9df050d 0x19041384c0b9816))))) (q (q (q (q (w 0x1ac2668c249199f 0x7c40bc4cd3899e 0x335e2ac853699ab 0x334266cc6510519) (w 0x1cf266dc29102de 0x20a400b80110036 0x10ec1968bae99bb 0x175a5d7c6530872)) (q (w 0x92c1364cdf8416 0x88c45f4ce182de 0x338e32a8284917f 0xd42672c64d0a91) (w 0x24da673c37308aa 0x112445349378caa 0x33a601e8178914f 0x188c29286c503de))) (q (q (w 0x33ae2cc88c30d2a 0x14dc29d82050301 0x33be28b87f899db 0x41e1a2810709ed) (w 0x28225efc55517bd 0x37c3654a09828e 0x12144c940df819a 0x12641fb88e89327)) (q (w 0x15642af885491d3 0x217c0088ba899e3 0xe401781ae9753 0x1f9e3f3825c99e7) (w 0x2f1632783f71789 0x33ba67ac5a90a55 0xeb42ea4cef8ad6 0x12e443d4cf78422)))) (q (q (q (w 0x1cbc167878099f3 0xa4c4d88ac30162 0x33f607a872e99f7 0x9245618cfb13ee) (w 0x2cea67dc2931362 0x33fe3c18b3b80ea 0x24ac02d817719f9 0x283c07f878a9257)) (q (w 0x2c439780e30f0e 0x33ec3d1892b0186 0x192c124828500b6 0xbf429347878526) (w 0x1e1e3c389b08f17 0x289a3d1c5af0a71 0x1e8c3c8492b8972 0x11d448047918f36))) (q (q (w 0x15ac2b987908f37 0x53c3c18b3b0eea 0x235a0a7c55102a6 0x23420a9c64301c6) (w 0x33fc3ba47918202 0x23462a882910f47 0x6140d2898f04d9 0x234453687950296)) (q (w 0x1e8c124814f0f4e 0x2d2a0a7c5510c82 0xa4413a41a582de 0x5b401781b48f4f) (w 0x1cbc4c78c5e91a3 0x2c4142805b030a 0x9243ca814b0f4e 0x13c44e47a78522))))))) (q (q (q (q (q (q (w 0x2c414088d10e5e 0x53e3d38291029e 0x5bc13688df131d 0xa4412487950296) (w 0x336c0a787a70c22 0x53e0c88a4e8297 0x12c4140c0ff0881 0x1dd42b287828e5f)) (q (w 0x1dd63c3879f0296 0x1e8a3c1c8b70855 0xc3a0a5c7750296 0x15d432e477582ee) (w 0x1e560b989b28f0f 0x17043cfc64d139d 0x8441d685d68f47 0xdc41a043ad826a))) (q (q (w 0x22761bf830e8f4f 0x1a9245bc6691255 0x2492468c6690972 0x1214449492b8786) (w 0x293e32686b4941f 0xa6c32082c719c1 0x317e09d81149677 0xcba4e1c1391385)) (q (w 0x67a670c54b074e 0x16b42f34cfb8aca 0x33fe068825e99fb 0xa12680cce10ff1) (w 0xa643304d03849e 0x120c58d4d058c96 0x192c14c87869637 0x5340a88cfe8f0f)))) (q (q (q (w 0x25620a5c14b0ef2 0x189420e414d862e 0x1de62e48ac882a3 0x4d2683c39f0a21) (w 0x18144884d0981f6 0x53a685cb5f0716 0x18c451e414f8caa 0x15c432d4a3d852e)) (q (w 0x343e24289dc9a1b 0x1802688c03d061d 0x2a22689c59f07aa 0x110c5624a898942) (w 0x16aa562c3f10c76 0xbcc3924d158702 0x1c7e179871e8e4b 0x1452391c2f30e45))) (q (q (w 0xe1464b451585e6 0x345e31888ba992f 0x2b0a5cdc6351735 0xfc46374ac38526) (w 0x2fb63238bec98df 0x328a533c65514cd 0x191435a4ca386ee 0x325631c8c949a33)) (q (w 0x1e425fbc65717ed 0x15f467347918cae 0x222e24d888a99cf 0x2c2a68dc28f1529) (w 0x15f457a4b0b8c76 0x2ff632a8bfc95eb 0x2e32675c63319d5 0x12fc1cd4b8d86a6))))) (q (q (q (q (w 0x305e3288c168737 0x20a62cc63b18b1 0x3aa040c0810016 0x2afa041c0e9001a) (w 0x15c467540e98c8a 0x2dd62478b7481d7 0x2d2a1cdc3b30735 0x120c1a84ceb82ce)) (q (w 0x33c5864d1d88ee 0x18945f54b0d8296 0x2d3e34c869b169e 0x2f8a5c9c01b1725) (w 0x18c0cf4be394de 0x52c35e4beb82fe 0x251e32589468d7b 0x1a6a661c5771985))) (q (q (w 0xebc1a24d1f86fe 0x348e03a81109a43 0x10b2692c37d1a21 0xc5c693c3ed01de) (w 0x34ae226850a9a53 0x14da696c65115d1 0x19cc5274d2f862e 0x19cc328862e949f)) (q (w 0x34ce30484049a63 0x10aa69ac0450301 0x1cc42614d3781de 0x11f42014d398dfe) (w 0x52c36586bd06a2 0x123c4b784029a77 0x34fe0ec81649a7b 0x19342a785871459)))) (q (q (q (w 0x103468a8522945b 0x4400d801c9a2b 0x142a6a0c76d002e 0x12142784d079a0e) (w 0x102418089169a87 0x52c341858f080a 0x193c26784409a8b 0x352614a82829a8f)) (q (w 0x116e22b845b09e1 0x352e0fe82050bd5 0x331a603c605180d 0x77457a4d4d8886) (w 0x10e26a7c5e70bd6 0x2eba6a8c04f00a6 0x6400684d101ee 0x19bc25e86a49aa7))) (q (q (w 0x355e38d83229aab 0x52c25e84bf1195 0x356e121869e9ab3 0x357630a86290839) (w 0x357e27b836b09e9 0x1faa524c14b1491 0x52c48c47eb8296 0x1afe0a586be9233)) (q (w 0x1b02004c14b0011 0x52c48b46c18296 0x1b2e0a586ca922f 0x1b22361c14b0d85) (w 0x52c37a46c98296 0x1bde0a586f68deb 0x1b1a378c14b0de1 0x52c37646c78296)))))) (q (q (q (q (q (w 0x70e0a581c28ddb 0x1b52403c14b100d 0x52c46546d58296 0x8860a582209197) (w 0x30225a6c14b1699 0x52c3f34c098296 0x37e0a580de8fcf 0x14ea0a5c5751a09)) (q (w 0x15ac2a54d058636 0x75a6b0c5170316 0x189c33b8289030a 0x1afc3674d638c36) (w 0x1b2436f407780ee 0x1b940c046cf82c6 0xf042f54d658de2 0x4400b87569acf))) (q (q (w 0xd426b4c8470036 0x15cc2fc4d6b8d96 0x195c07c843a9adb 0xdf468f4d6f87f2) (w 0x1de63bc89ce9a3f 0x25da47ac62711e9 0xcc421c497782ae 0x9c3674d71975e)) (q (w 0xb92367c25b04ba 0x149a6b9c1f703da 0x9743ef4d7582ea 0x35de34486070cd2) (w 0x16d4352838d0bcd 0x12fc18984289af3 0x25d614889749af7 0x194c0c6832d0a99)))) (q (q (q (w 0x12dc25987209afb 0x22bc0c2893e9aff 0x3744ee493f8506 0x7e40454d818926) (w 0x361617f8d6a9b07 0x54a665c6551995 0x5ec52e41538522 0x361e0c5854e94bb)) (q (w 0x362642f82390f79 0x2b2e2c2858b1595 0x34462918d110a49 0x362e2c4858506b2) (w 0x161c4bd8a5d12b9 0x362252ec8170b12 0x35826c6c5650abe 0x1a6c4334d8f8caa))) (q (q (w 0x36462c28475090a 0xcba6c9c8931071 0x363440b4d9580a6 0x36662b3854a9b2f) (w 0x9bc31780b70e15 0x19042c4858b15c6 0x1c8438c8322816f 0x1c7e38f87208647)) (q (w 0x68a63ec32d18f9 0x18f434b4d9b80e6 0x20a26cec5850b16 0x2a8c40b4d939b26) (w 0x368631886969b3f 0xd642c3823d07bd 0x36221efc58506be 0x36826c4c5530ab6))))) (q (q (q (q (w 0x205a6d0c5850b16 0x11246c54da392ba 0x33a414e866307be 0x18cc2b886c50a4a) (w 0xf7e2c485850396 0x29026cdcd9b102d 0x68c1a38a4182ba 0xf0c6d2c5890b0a)) (q (w 0x3fc5bf4da780e6 0xbf41418343062e 0x6840ae817b0a56 0xd8c1af83590346) (w 0x205c03985890b0a 0x8f46a087bd0426 0x36241ac836306be 0x205a6d4c3df10c6))) (q (q (w 0x3643eb4da79b4e 0x5fc48b8b35080e 0x36941da83bd0342 0xc3c039801f0076) (w 0x1fdc2bd82fd102e 0xd8c1af8d410f7a 0x366a1dac82906b2 0xed41dec52b02ba)) (q (w 0x35043de85890b0a 0xed61ac836306be 0x16242c282130779 0xd8c1af823d1a82) (w 0x28d438543bd86b2 0xc5c5bf844317ee 0xd7c1ac83430622 0x211c40b807306c6)))) (q (q (q (w 0xef417e8da7061a 0x84c6d482d9076a 0xd7c11e8d410f7a 0x218c6c4835906c6) (w 0x36408843b587be 0xa3451ac0ed077b 0x366e03981a102f6 0x205a6d3c17b0509)) (q (w 0x18fc3eb88291b36 0xed430886190c82 0x35041ef88631b12 0xd7c1ac8213047a) (w 0xf221dac7bd06c6 0xfc465743df8e52 0x2b72657c64918f6 0x1aca6c4c901056e))) (q (q (w 0x36a64358d9b8ca2 0x161c2c584851b12 0x129c34a4d899052 0x139c6c488670c72) (w 0x16141b183590b16 0x36ae2c38c5c9b13 0x9043058da70a71 0x224c5bf865704ba)) (q (w 0x3746d5886b0b5e 0xb3c34a87d708ea 0xd7c1ac858b0c72 0xadc2ab858506c6) (w 0xd8c1ac84ac9b4f 0x17ac65d86a49b5b 0x36ac43585af0cd2 0xb8c6d388671b5a))))))))) (q (q (q (q (q (q (q (q (w 0x155c6c488470292 0x9646a24cbb9052 0x19040d1817f0fae 0x15e46c5807512ba) (w 0x143423a8689102e 0x1a941d784b1071a 0x16bc3348aab0bd6 0x1fdc2bd8dab10d6)) (q (w 0x1ef442f85570a5e 0x18c19042599052 0x1c640be81a10a7a 0xedc25a8b991196) (w 0x1a942c78591054a 0x240446885eb1ace 0x16bc33488f11556 0x35162ab87f70af6))) (q (q (w 0x9646b48d911b52 0xb7416c8acb10ce 0x162c10988291976 0xd8c1af83590b0e) (w 0x217c0e881cb047e 0x149212cc7bd076a 0x18fc2c485850af2 0x161c2c58d9a85bb)) (q (w 0xefc3618ba69977 0x17ac0bf80cb0c0e 0x35a40ce826104b6 0x1f5c0bc849f003e) (w 0x2b2c1678695056e 0xd7c1ac858b0396 0x1fdc2c2857b06c6 0x57431f87bd0aae)))) (q (q (q (w 0x13a46a24ba78b5e 0x16bc2ab86a50bd6 0x15e468a4d458cd2 0x12c41d7850f0a1a) (w 0x72c0a486a50bd6 0x19a442f863f0b12 0x35146b44d1590ce 0x16bc5d388671a2a)) (q (w 0x96416e8cbb10d6 0xd8c1af83590426 0x7440e5823f0a5e 0x1ef41da885f0aae) (w 0x2e9e6b3881684b3 0x16444654d158426 0x1ef42ab8d149a8b 0x34561da885f0b5e))) (q (q (w 0x18cc6c4c297119d 0x16bc2ab853c9b17 0xa0c0768a189b23 0xc5c6c8817b1b4f) (w 0x362c41c8297102e 0x1ef42ab8d15108e 0xed442f85af04b2 0x21ac32286b2876b)) (q (w 0x162c12c83b51a2b 0x2ffc14342598b0e 0x2ffc14243b5850a 0x9725ffc2491632) (w 0x28ec6ce4d8b81a2 0x367a6c8c1d110ce 0xd7c11b8d410426 0x32ec435835906c6))))) (q (q (q (q (w 0x96612c823910be 0x18ba6cec3170681 0x16242c583f10cae 0x36a632182491b3f) (w 0x9826d6c1490a21 0x15a44294daf81a2 0x16242c38bed04b2 0x1aca5f6c25910a6)) (q (w 0x8dc3b64db18c9a 0x25ec1a287bd00e2 0x36365f688631b1a 0x1e2a6d9ca0b0f79) (w 0x1d40d1834302ba 0xf143b682370f7a 0x36341d785f710be 0x161c2c28213102e))) (q (q (w 0x2fb44318d970622 0x1e2c32a85488f17 0x161c12c88530b12 0x2fb60a381348f17) (w 0x2a126cbc06f0341 0x69c6d94db580ea 0x1544109881702f6 0x355e3658d56834f)) (q (w 0x20a26d2c0751b49 0x18fc14687d7146a 0xbf429586190c82 0x1d40d1834302ba) (w 0xc442c28213102e 0x19542c481a70a9e 0x15442c3825910a6 0x363251ac78b0f7a)))) (q (q (q (w 0x350442f8817078a 0xc4451a82370472 0xd8c3c581a70a9e 0x16242c3835906be) (w 0x69e12c88530caa 0x1d40d18a410685 0x15442c48585102e 0x12141ef42598f7a)) (q (w 0x1e2e3fb857b08fa 0x16142c586310d29 0x14946748522946b 0x16242c281cb1483) (w 0x36ce1f6860e9b1b 0x36de15b8a691475 0x100a6dcc4051051 0x15ec25d84e9122e))) (q (q (w 0x159450544e98fee 0x161c2c589da9b77 0x162c31d869493b7 0xfc46a64dbd8b0a) (w 0x18ec1f88c269a9b 0x19546c34dbf893e 0x334a6c3c5890b0e 0x334a6e0c5870b16)) (q (w 0x334e2c3858b0c9e 0x18dc12489f90511 0x3fc14149f98c96 0x28d651a88669b87) (w 0x10e26e2c6190509 0x18fc2924dc781fe 0x372e076828c9b93 0x28d623a84851469)))))) (q (q (q (q (q (w 0x3736335847d0d09 0x68a6e7c651147d 0x17c1984dd180ea 0x37562d988ca9ba7) (w 0xa7415086331b19 0x375e33486869b1b 0x36366c6864b12a5 0xc5c2aa8107085d)) (q (w 0xf8c2024dd98782 0xc5c4bd4ddb8876 0x377e36486e89bbb 0x4f408a4de199da) (w 0x11242238d929bc7 0x1ef403a8de3108e 0x197c06888170aea 0x161434a84751b1a))) (q (q (w 0xb3c3eb86310b16 0x34526c9c64b1b42 0x14e268ac5870b16 0xb541704da18336) (w 0x37960d381d50396 0x15a442988b71a29 0x219c6c6857110be 0x4f44a64d159b26)) (q (w 0x37a650687d69bcf 0x11144148a351bcd 0x15c442f8d151072 0x18cc32f8d8d102e) (w 0x65c00983fa946b 0x162c12489f90c5e 0x15d42c4836303a2 0x37943198d8d0ad2)))) (q (q (q (w 0x28d44238a29119e 0x27e632586331b26 0x28d643c86091a5d 0x232a68ac4b114a9) (w 0x12e42784d8d854a 0x23b26f2c3c11b27 0x12ac20a4deb81b2 0x37be47e88669bdb)) (q (w 0xcc24fcc29713f1 0x161c53b4df180b2 0x37ce15b8d8a94ef 0xebc423813d1249) (w 0x16142c38d6c924b 0x24946c84d6d834e 0x161453b885e924b 0x9046cf4a77834e))) (q (q (w 0x2b2c6248df3094e 0xd8c1ac858b0c72 0x161c2fe89250fae 0x1f5c6f781a70b0a) (w 0x25ec18b8839124a 0x211c40b8d6d0f7a 0x17e42a88cbb10d6 0x217c2c385fd075e)) (q (w 0xd6642981a70b0a 0xd1418b8afb1071 0x1c41d785f90aa2 0x17f440b83db0eda) (w 0x217c0d385850b0e 0x249601c817886c7 0x110c1f8852b0836 0x16242c281cb0c7e))))) (q (q (q (q (w 0xb9415b825c9b3f 0x45409c86d5048a 0x20a406c83010222 0xbf441c8d6d1b3e) (w 0xd141a3831b062e 0x1db403883630fae 0x214c1ac83db102e 0x17f42a883af14ee)) (q (w 0x1fdc2c285870bf2 0x13c21acc85f034e 0xc441a2436388f2 0x2f9a53bc07510bf) (w 0xa3c5ff4be78972 0x29c047870a97ff 0x367e48b84049adb 0x1a926f7c24304b5))) (q (q (w 0xc126fac4bb0b72 0x14226fbc6cb0e26 0x10a26fcc4d10886 0x1d0a6fdc3eb097a) (w 0x91436a4dfd8d8e 0xf3639483cc9bff 0x18c0518d6d0d95 0x69c3fb806100d6)) (q (w 0xd1c1b784f88e53 0x301c2144d6d8772 0x127c6dc4c078716 0x34431c869508ea) (w 0x1f5c5658df30c1a 0x16142c586811b22 0x232c1528ad49597 0x36966d288169b73)))) (q (q (q (w 0x34c2024e018c7e 0xa9434188cb07ce 0x38044148a691c07 0x15ec2f685910b1e) (w 0x16d42db828b0fee 0x218c2b086690d4a 0x1e2a702c35913f2 0x77c0d1807500de)) (q (w 0x1fdc2bd847d1196 0x494343478b86d6 0x38142ef8e078d0a 0x2b2c43386690d4a) (w 0x38163de8359108e 0x308c46582bb1ab5 0x369432087d701b2 0x163c2db85b51052))) (q (q (w 0x17b42f58e010b22 0xd642b087f70af6 0x219a6d2c9f910c6 0x211c704cacb14d2) (w 0x42406c8ca49c17 0x2e1c61186d90052 0x1fdc2bd88cb0d8e 0x18c0848d9e970f)) (q (w 0x2e1c10181a100d6 0xa942f485910d06 0x15843fb857b0d46 0x2e1e4fc886306b2) (w 0x1cc430783e50981 0x1c7437f82a70e4a 0x177c34284550f16 0x382c5c38ad50b6e))))))) (q (q (q (q (q (q (w 0x19a43fb857b16ea 0x2b2c4338da5071a 0x27e44318561108e 0x19542a742a786b2) (w 0x149412c831116eb 0x1d40bd81a302ba 0x20a431f881712ba 0x161c4298e05054e)) (q (w 0x218c2b085890b0a 0x9663de835913f2 0x2b2c4338b871c15 0x1ca2153c38d108e) (w 0xf24052872d006e 0x18403a806f0eda 0x20a416e815d0346 0x163c1d7838d054e))) (q (q (w 0x2aac51388ad11e2 0x69c12c852f0b5e 0x2b2c43386690bb6 0x27e44318561108e) (w 0x96609c87bd06b2 0x1a1c23e848f1b19 0x1a942da85e10d0a 0x19a43fb857b0516)) (q (w 0xb760698c22854f 0x15ec15287299196 0x494342472d8fee 0x29a43968ad50bc2) (w 0x85410d82a70cd2 0xd644238acb10ce 0xe444bd88168e5b 0x163c2478684970f)))) (q (q (q (w 0xa9c5c3872d194b 0x211c56588670cd2 0x8544fc88630ac2 0x2dd2153c3590436) (w 0x14ac0ae819f02f6 0x25ec1a3831105fa 0x20a431f881700ea 0x16142c38853054e)) (q (w 0x27e443185610b12 0x2bec3eb42a786b2 0x2dd66ee88168e5b 0x115437f87310982) (w 0x1ef43fb857b1202 0x272637689c89b3f 0x15ec6cf8ddd854a 0x23c42f3858f170e))) (q (q (w 0x19a415385af144e 0x15844238acb10ce 0x86c10a89f910c6 0xa9e1ac87bd04b2) (w 0x96415385e51c0d 0x211c56588670cd2 0x380c704425986b2 0xa2c3fb857b0b22)) (q (w 0x19a435285b50b6e 0xa9e1ac8acb10ce 0x1a1c2f682a50f15 0x218c1ac85610d0a) (w 0x163c153478b93f2 0x1a942db85b50f16 0x2b2c43386690516 0x2ca439442a786b2))))) (q (q (q (q (w 0x16442db8e0b0d06 0x1fdc2bd85ed0bd6 0xd642b08acb10ce 0x211c15389f910c6) (w 0x367e03783c88f17 0x1ca63fb857b0e51 0x34ec3eb80c70809 0x18c0a38b17122e)) (q (w 0x1ca410181a112ba 0x382c15b8683054a 0x15ec2c885df15aa 0x2b2c43381a70fee) (w 0x218c1ac8561108e 0x124c342472993f2 0x219c334878b0e52 0x211c1538b411596))) (q (q (w 0xe342da85ea8e53 0x1e2c65287288f17 0x2b2c4338669054e 0x27e44318561108e) (w 0x177c70042a786b2 0x27e443183590ac2 0x1d409381148e53 0x1a143438817024f)) (q (w 0x219c33486a50e52 0x2c5e41487bd1596 0x68c01380d102c9 0x1d46cf4ca5822a) (w 0x1bfc370872b194a 0x1fdc2bd845519ce 0x339e2bd89c8994b 0xa9467382031b45)))) (q (q (q (w 0x2b542f58ca51202 0x219c2c8858f0e52 0x2c5c3c588291596 0x15844238259054e) (w 0xd644fc88630f7a 0xaf416288ca994b 0x17b422a85b706d6 0x329434286870bd2)) (q (w 0x15ec1538b170f16 0x2b2c43386690fee 0x27e44318561108e 0x96612c87bd06b2) (w 0x183c40b842312f5 0xaa42608b750e4a 0x1c7437f88cb0e62 0x1fdc2bd890108aa))) (q (q (w 0x163c2f2821b042a 0x9642f086a515aa 0x211c56588670cd2 0x218c1ac87bd0ac2) (w 0x8542bd8ddd13f2 0x9642f08ad50436 0xd644238acb10ce 0x17943528b870f7a)) (q (w 0x2b2c43386690bc2 0x27e44318561108e 0xa9e3de825906b2 0x219c3348ddd0d0d) (w 0xd1a392c57b1596 0x2c5e40b878b80ea 0x86c10a87250515 0x1ef41ac8acb10ce)))))) (q (q (q (q (q (w 0x15ec15e88ca8e4b 0xdac58b4b758fee 0x1c9422a8b7506de 0xa9c6bc86850d0e) (w 0x19a412c82150436 0x1ef42b08acb10ce 0x211c4fc886306b2 0x101406b893c84b3)) (q (w 0x1a94302866f0806 0xf041df83b70bbe 0xd643fb857b09e2 0x1c9610181a0854f) (w 0x672565c48709f1 0x13a458bc1a3008a 0xefc57a893d03c6 0x26f425d8acb0782))) (q (q (w 0x15ec09e8b011682 0x218c1ac85610fee 0x4f412c44e993f2 0x1f5a565c25909ee) (w 0x102406180d9168a 0xdcc27c4b7589d6 0x12ec6a7837116ea 0x17842f28acb096a)) (q (w 0x158412c87f709d2 0x27e443183590f7a 0x37cc3eb44e990ce 0x1a743528a3b0c0e) (w 0x13d427b84750bbe 0xd642c281d10b16 0x2b2e433813d0c76 0x16bc429865314b9)))) (q (q (q (w 0x218c1ac85610bd6 0xf0440b4a5d93f2 0x12e441c8a5d16eb 0x297641483591596) (w 0x2dc43eb82a91be5 0xdcc34e88cb1476 0x17842f284f908ea 0x12ec52e82150436)) (q (w 0x18ec09e8acb096a 0x7442c584e91052 0x9643fb85850af6 0x13a643383590f7a) (w 0xd642b08b750bd9 0x232a52ec9f910c6 0x178c352866f0ce2 0x1fdc2bd83bf076e))) (q (q (w 0x2e1e09e84f69597 0x297410d82151596 0x2e242954acb86b2 0x1e2c18882fd0a9e) (w 0x194c40b807512f6 0x161c2f385af10a6 0xd642b085890b0a 0x1cb22c4c9f910c6)) (q (w 0x232c5b882a51ab6 0x18e42c483bf0bc6 0x12d425d84b91072 0x297410a821b1596) (w 0x219c1ac87f70af6 0x27ec0af86f68e5b 0x181c1218aed04c2 0x1f5c6f98aff01a2))))) (q (q (q (q (w 0x11d434e82b71476 0x7442c584f509ee 0xd643fb85850af6 0x1cb4414813d0c76) (w 0x162441c49fb90ce 0x18ec4fd84b916ea 0x219c274872d1052 0x13a61ac87bd04b2)) (q (w 0x36941e38b3d0ed9 0xa9c48082b7034e 0x36e22c4c359090a 0x12ec2c482150bc2) (w 0x121448082a7096a 0x163c2c887f70af6 0x178439442a786b2 0x162633483590d4a))) (q (q (w 0xd642b08729174d 0x27e443182a71052 0x110453b88168e53 0x1ca42f2865701fe) (w 0x12c425c883907e2 0x158415388290b12 0xa9e4fc886306b2 0xa9c2c4c48d0d09)) (q (w 0x1ef412c84e90cd2 0x96465d886a84b3 0x19ac22a868484b3 0x21ec0818892854f) (w 0x13dc23c8aec89d3 0x3c4365472989ea 0xaec343472d81de 0x1ef6465876d8cda)))) (q (q (q (w 0xa1a4fdc49f1b79 0x1a5447a82950c22 0x21ec20280ed08ea 0x27ec41483e501b2) (w 0x16142c58d910fae 0x1616433884704b2 0x43a2c5cd6110a5 0x37cc09c824114ca)) (q (w 0xa5432b82e105ce 0x36452ec259034e 0x36444fd87d71052 0x16dc3784a6590ce) (w 0x161453288389597 0x76c4654585908e 0x2dd602e832e94cb 0xd7c0c58d870506))) (q (q (w 0x2e266d5886a86bf 0xa541af885314f6 0xd642c2884704b2 0x289c2c5435f8842) (w 0x19a41ac82590b0e 0x211c32b8dc110d6 0xd7e2c2835f1072 0x21aa2c2c63f184d)) (q (w 0x161c6b0458b99a6 0x7742f3458784b2 0xbf44724ba78bd6 0x334e2af8816994b) (w 0x205c673c13d1225 0x232a1afc35906be 0x12344df4d3b8906 0x368e14a82e69b0f)))))))) (q (q (q (q (q (q (q (w 0x369612c81a70272 0x3bc07880250d95 0xd446d2810f022a 0x1fdc2bd84bf097a) (w 0x34c5c4836f06be 0x34c4728893108e 0x1fde18c86c28af7 0x15ec4fdc9fb1051)) (q (w 0x1f5a2bdc84710ce 0x20e40698d9114ba 0x211c43389fb0af6 0x21ac32889da8af7) (w 0x120c27c48678972 0x18b45d1853c93b7 0x35242d7828702f6 0x195c2c3885301fe))) (q (q (w 0xa5465d883910d6 0xd7c258825910ce 0x218c669857b06b2 0x336a2bdc35913f2) (w 0x15ec51182590186 0x161e3eb883907ca 0x1c2a41cccdb04b1 0x20e40a980e10ebe)) (q (w 0x161c41482590492 0xb5416f45878fae 0x1a141b585e685ab 0x51c16a470b8b1e) (w 0x69c0ea81cb052a 0x15ec423868104b2 0x36da0d3c58704aa 0x1e4441480b703a2)))) (q (q (q (w 0xa6c1248da90cae 0x211c2c581a704b2 0x3fc4f940b7834e 0x74615b89de8397) (w 0x15ec33480b71bd1 0x72e32b81ca816f 0x20a4423835f0962 0x69c2c581a7016e)) (q (w 0x12344a640b7908e 0x205c0eac13d034f 0x2de1ac857b016e 0x34f212cc6b90269) (w 0x195414642d587ca 0xd7e0bd853c86b3 0x14e22bdc3db0bf9 0x16bc51385878c06))) (q (q (w 0x1e4603983448b17 0x14e23ebcc650de1 0x1a2240bc203040e 0x7942f64829890a) (w 0x18c07881109073 0xe5c1c685ea908f 0x218e26b8d2c90a7 0x10b2433c02b0345)) (q (w 0x21ae39686cb063e 0x160c0e086f30c1d 0x277e1c98a548de7 0x31024fcc4bf0852) (w 0x160437949fb89ae 0x297622a8b4c8de7 0x60a5c4c6551631 0x2e8e0cf81a303fa))))) (q (q (q (q (w 0x2d145a5803901cd 0x43c3968d1c98cb 0xf9420284eb096e 0x10b4026819e9977) (w 0x1f0a669c0f100c6 0x6f41234d919172 0x11645d1860f02ca 0xc4c60486e30dbe)) (q (w 0x1b04364872300ea 0x3c4077872d0d7a 0x1bcc1b7842905de 0xbbc07880ef0012) (w 0x19b434342478852 0x6840dd818288b3 0x36965d18d3f02ca 0x3bc12383170d79))) (q (q (w 0xdbc21482ef01e2 0x36a61478282848f 0x94015819f02f6 0x101420382471b57) (w 0xf9443d80ed04aa 0xe341a84db781a6 0x2435e86f312f6 0x109c07782ed0e5a)) (q (w 0x9540768dab0013 0xdbc4238db71846 0x1bce1f28405080e 0x24f26d5c5e710b9) (w 0xe4403a806b102a 0xdbc379842d0222 0x10142038c2305da 0xb92379cdb707ca)))) (q (q (q (w 0xda427c4db78426 0x21126dec4031b73 0x34fc0d04dc18a12 0x34c3794d3f833e) (w 0x9419b86bc8de7 0x9419b893c9bbb 0x37a621681110722 0x13ac700c0250229)) (q (w 0xf9420384051976 0x21ec6118de889d7 0xf94202840706de 0x288c30d8d909977) (w 0x32ec076828f04ea 0x1eb41f2840508ea 0x1bce06986f30f76 0xa2432a865110b5))) (q (q (w 0x1f4443187de9b23 0x4941304e038fba 0x218c35688689c0b 0x15fc422886505ae) (w 0x30246ad8583037e 0x454189847f024a 0x1c0c1238ddd0d7a 0x10a417780ef0d82)) (q (w 0x101c1b7887b01e2 0x21a2123c3e5080a 0x15fc4228a551152 0xc4c6048139089a) (w 0x11f46ee86bd022a 0x101c23a836f048e 0x10841fe8659080a 0xbbc43d80f101de)))))) (q (q (q (q (q (w 0xb5a123c3e50852 0x295414582a5040e 0x91e06982468d5b 0xc040158e050f95) (w 0x35c5a08405080e 0x91e37983e5048e 0x211c3ea80091bd1 0x914307400985da)) (q (w 0x32ec6ee85830b02 0xd42454c42d0222 0xebc1c681391b82 0x1d44bd844d022a) (w 0x3bc213872d0d7a 0xbb442384b10842 0x211c1fe80091152 0xdbc17684751846))) (q (q (w 0x1bcc1f28405080e 0x2606982470cb2 0x35c20383010f95 0x22a600486f307ca) (w 0xe5c37185371745 0x68c0fe88cb0dda 0xd644284dc1833e 0x76c6e0857f0a6e)) (q (w 0x984120860b0486 0x68c0bd88a91342 0xac0768427033e 0x101c611811106de) (w 0x406b806b080a 0xf941238009000a 0x13cc1b486bc800b 0xc5c18e8d1d0806)))) (q (q (q (w 0x1b2437186df1b4a 0x40c082872d0d82 0x3bc3ea89eb01ae 0x10a4177887b01e2) (w 0xc4c1a8400987ca 0x3c4077872d0d7a 0x250c004424785de 0x34c275400987ca)) (q (w 0x1bcc00487c70faa 0xf940028943000a 0x1eec23f8246800b 0x2594146400986de) (w 0x1a64172861b11ba 0x38121acc0b70c72 0x377408a80090056 0x21ec21480ef01e2))) (q (q (w 0x1014203836f0f5a 0x1bcc1f287ab01b2 0x51c6954009800a 0x1edc00484b109e7) (w 0x101423a842107fa 0xf9400287ab01b2 0x272a004c6590de6 0x1a944dc8393040e)) (q (w 0x90c15b889f0f8a 0xac4d082610c0e 0x10a43e182470c72 0x13ac23b848510f6) (w 0x101c23a836f0012 0x1eb43dd80d9080a 0xf9437980050f56 0x91e16788c28013))))) (q (q (q (q (w 0x219a379c2cf05d1 0x2aa42c54867804a 0x25960ca854c9153 0x183a4e5c61b050d) (w 0x179a6d2c5830b02 0x34fa6e0c38b0726 0xd426eec6c90dbe 0x7740d14de98cde)) (q (w 0xd6431c83fe9c0f 0x19c415286a887ff 0x170428b8ce49c13 0x8543784e0b8ace) (w 0x11f43904e0d8436 0xaec6f74e0f891e 0xd4437581829bdf 0x1f52708c313062e))) (q (q (w 0x2d143ef4b5596aa 0x15c0cb4e1390ee 0x28065008ab29c2b 0x385e2cc88c3056e) (w 0x213a70cc3710bd9 0xdc66a4e1b9a5a 0x38641a84cd58a56 0xdc457a4e1995da)) (q (w 0x5640ab82849c3b 0x57c15f82609c3f 0x145c2e08d989c43 0x194435a4d998c9a) (w 0x21345a587d09c47 0x12fc70d884c9c4b 0x68a70dc4b1096e 0x34b43ef4e2783c6)))) (q (q (q (w 0x38ae31185229c53 0x1f62716c5670a45 0x38be3ef87d31b32 0x38b2718c5a702f1) (w 0x1f6431c8e2d8a2e 0x75a719c7d3112e 0x2dc3ac41d7816e 0x247605b891c8eb3)) (q (w 0x346a4c7c0b7131d 0x2dc5644d1b816e 0xb4e05b82d29593 0x286a550c0b71541) (w 0x2dc0084a1b816e 0x237605b88dc8023 0x5a119c0b70465 0x2dc00d4017816e))) (q (q (w 0x2e7605b8b9c8037 0x2a525cfc0b7173d 0x2dc5ea4a95816e 0x29c605b8a7097ab) (w 0x2b3a60cc0b71831 0x2dc45f4acf816e 0x2e4e05b8b92917f 0x1de24bbc0b712ed)) (q (w 0x2dc49f4779816e 0x2de05b8d62927f 0x358e3ef8a4f0fa5 0x1e4a71acb2510c9) (w 0x55c3d4879d1b32 0x194454b83b49c6f 0x2aa40cf4e398492 0x38ee10982de9553))))))) (q (q (q (q (q (q (w 0xa0a71ec0110ef9 0x124c5924e3f81f6 0x160cc80049c83 0x390e102820315a9) (w 0x1cfa714ce290fb9 0x5c3aa4e458036 0x368a723c0110036 0xb1c45f4e498472)) (q (w 0x2af2725c2e705c6 0x34c4494e4d8472 0x6c00b8e3c9c9f 0x5ac2ce85249c7b) (w 0x333a729c5731ca3 0x149a667c15902aa 0x39562b9816b0b3a 0x2b5a3f1c2b70fc5))) (q (q (w 0x51c1714e578ca2 0x1ebc12588be9cb3 0x18f41678ba104de 0x1ebe16488be8497) (w 0x396e008801b0e6d 0xb8c16488bf05cd 0x1bcc59d88be9cbb 0x22f630888bc8de7)) (q (w 0x75c127812b0569 0x2cfc676412b927e 0x398614880089cbf 0x391264cc56b1931) (w 0x1f42722c011002e 0x16642934e6381b2 0x5541384e658ae6 0x5bc4ba4e6782b2)))) (q (q (q (w 0x19040b78c989cd3 0x22943d28e4a9cd7 0x39be07688ae9cdb 0x39b41248139021e) (w 0x28740048e6101a6 0x1f72730ce4f08ea 0x39843288a1d15d2 0x33bc4214e618962)) (q (w 0x89411881d69cdb 0x39c606c8e60844b 0x39847388c2509d5 0x1fb470d8d389ce3) (w 0x39c4731840706de 0x954727845507ca 0x1cfa70dca1d1cc2 0x13ca730c7c30ebe))) (q (q (w 0x12c432c842107fa 0x386e7278e1b08ea 0x39a2731cd2d0f85 0x33bc42d4e698c82) (w 0x2dc0588c649ce3 0x1f7c7098ceb1172 0x21dc3d4847507fa 0x1ebc6d140b7852a)) (q (w 0x213c3d7ce59028e 0xa5405b80d909d6 0x202400287c51c9e 0x386c50e88770f52) (w 0x121c27484f4816f 0x8b409544e9816e 0x1a6a095c2e10446 0x3b44ff44eb83de))))) (q (q (q (q (w 0x384e3138a3e99d7 0x21ec67584931c05 0x380e27480b71c9e 0x1df270dc66b08bd) (w 0xc5c7364e4f84a2 0xf9421483111022 0x13a400287b7016e 0x108426b84f289d3)) (q (w 0xf941fe840508ea 0x380c27480d90cb2 0x13ce00b8e5a89d3 0x380e18883171ce1) (w 0x207a72cc5b30bd5 0x10a400287c51c06 0x2de05b84e907ca 0x1fe2274c2491995))) (q (q (w 0xd42701cccb0c56 0x2c046af872d0716 0x12e408180d709ee 0x244425c887b05de) (w 0xf944dd83e5016e 0x396e0c58ce29603 0x226a738c0b10ef9 0x2d144264e73968a)) (q (w 0xa1c07a8e609ceb 0x22f40b68adf0492 0x235c73048bd84d6 0x36a414280f50c22) (w 0xb3c51d81850492 0x22f60028e73117a 0x1e9246bc1a51135 0x3982739c1551696)))) (q (q (q (w 0x6146d48cf30162 0x39a41638a3b117e 0x235c0028e730de6 0x245808a1d117a) (w 0x1f443d787dc917b 0x2c0400488bd0ef6 0x22f60048295143a 0x29a246bc2b503ad)) (q (w 0x7c3654b01856e 0x36161808d8499e7 0x398607a80fb0ead 0x39de06480d70d95) (w 0x1a9a49ec2ed1279 0x15ac0da4e798b6e 0x291c6b0418d831a 0x22f20dac65519de))) (q (q (w 0x55c6a44a039406 0xf3c2864d618f5e 0x55473287a49cf7 0x39f62db85e89ccb) (w 0x274273fca111179 0x1cb4012802b1c0a 0xd4420088bd1976 0x2dc25f84bd06de)) (q (w 0x22f44e08a0305da 0x3a0656482e29c0b 0x38aa701c56d1c05 0x31242b985990c72) (w 0x3996732879c9c57 0xc046bd847f1811 0x3a0e1f2836f05da 0x139c437889b1c91)))))) (q (q (q (q (q (w 0x3b414a8d611d0b 0x77433889c89ac3 0x17ac35286ab1662 0xc8c1c583931b82) (w 0x11fc6b082951152 0x3b4214804b1d06 0x381405b83e510f6 0x280c1b782ed1cfe)) (q (w 0x35860b1825e8647 0xc5c73684771811 0xf942148d7b0622 0x35ee1b782ed0602) (w 0x280c6bd84871021 0x2de05b8e050646 0x2702191c6e50e41 0x2600488bd016e))) (q (q (w 0x97c12e81df02c5 0xdae1b58340816f 0x2bca45ecb9f05c9 0x2c8442e82b71c76) (w 0xa6c0a386f31c9a 0x1e5c35284b9108a 0x243dd857f0b06 0x1bce00487d5000a)) (q (w 0x5ec0c5853910a1 0x92a4e0c5810afe 0x2d54432847513e2 0x143dd83e51c82) (w 0xa6c00486f30faa 0x2400287bb0faa 0x377a379c0dd0497 0xc7c0888d35004a)))) (q (q (q (w 0x214407685370a72 0x15fc0df8ce30506 0x1eec4e087f50b02 0x1412286f3080e) (w 0x16042c1860f0482 0xa5400483e50496 0x1600480050f76 0x2607d80f51005)) (q (w 0x152a125cce10a99 0x2f0c4c746f3948e 0x27c651188728feb 0x6400780e71ccd) (w 0x291e5a289f09407 0xff40588c6513e1 0x27c61f28005148e 0x2c625aac8df131d))) (q (q (w 0x2cc4014ce18c22 0xa0c0eb8189056a 0x59c143861b11be 0x2d546708ae312ea) (w 0xf943d08a4713e2 0x31ca0b3c249000a 0x25d632582490fea 0x39a3fac2490fe9)) (q (w 0x25d405887f50f02 0x280c0b3864b07fa 0xa1c0b3863707fa 0x34c12481670c96) (w 0x25d667b813282cf 0x1f6a4f8cd95036d 0x1f6c31980050f0e 0x18cc3c34a03800a))))) (q (q (q (q (w 0x59e0b38a028f0f 0x26ca2b7c56f136d 0xa443ed49b782d6 0x59e00281670532) (w 0x1fba14cc5c50a95 0x1fba501c3d107ae 0x135473d4a4789aa 0x31ce2e585fc96ab)) (q (w 0x1492529c5af14a5 0x224a670c5990ae6 0xdf41874d7b88ea 0x636028818c9b2b) (w 0x1492702c5770cc5 0x1b0c6bf4e41913a 0x24c6498830e9c9b 0x14a4292803b1139))) (q (q (w 0x399e2d78d2e913b 0x1874310889d04e1 0x15d40b788e11cdb 0x35162c78d4491c3) (w 0x2a6a086c13b0219 0x84c5514e7f87ca 0x2236446850c9d07 0x2272253c461094d)) (q (w 0x2382541cc571506 0x38f2470c637053e 0x27c262bc4990942 0x93c44283a7044a) (w 0x27c60c58ccb1c06 0x144398a1102cd 0x380e2e6832e9997 0x1aee09a8cf70d75)))) (q (q (q (w 0x3a1e2d783171431 0x3a2607a80fb0e7d 0x232a65bc56b196d 0x241a745c48f08fa) (w 0x37f42ca49078aea 0x165c3388dfc9d1b 0x3a3e0c5828c9bfb 0x14424bac64d12e9)) (q (w 0x25d451f4e9187aa 0x32743f7867908da 0x51c285850f06ee 0x254a236c4d70d6e) (w 0x55c0d849758aea 0x1e1c6654e9382aa 0x3a563378a269997 0x19547474e97897a))) (q (q (w 0x126425087ee9d1f 0x3a6e1d087ee9d33 0x1fba74ec3af0681 0xcbc2a74e9f8932) (w 0x93c14c81d69d43 0x3a8e32a828d0c56 0x1e843d7c2950f5d 0x1442580051996)) (q (w 0x3a9611c82e09997 0x19cc0954ea7852a 0x332a095c2951cba 0x59c1f280d91376) (w 0x3aa61e183449997 0x3aae078831f1431 0x3ab60aa8ce10f39 0x22a2757c61b12e9)))))))))) (q (q (q (q (q (q (w 0x1972758c42b01da 0x2ac47404eb38c96 0x3ade2e786b29d6b 0x19cc35983ab15d1) (w 0x25a60a089689d73 0x26ba75dc23305c9 0x112c32f4ebd8282 0x10841fe8ebf852e)) (q (w 0x3832760c4e70c62 0x3b0e5d181a30dca 0x1d451c8785159d 0xb9c16482329d8b) (w 0x3ad2763c14305c6 0x3b263c98eb5828e 0x3a02765c7851d69 0x21e47654e819c3e))) (q (q (w 0xf9443d80ed1d92 0x36476281109d93 0x36161768d849d9b 0x3bc2138ecb0686) (w 0x12f476680ed01e2 0x112c7628ec9097e 0x197c51e842107fa 0x3a02762c631052e)) (q (w 0x3b4558c1471562 0x1edc3d88e819536 0x28f414b8ec50f72 0x18c475f4ec587ca) (w 0x1f4c74087ca9d7f 0x1e0450f82869d03 0x3a041678249168a 0xa5c1f283fd147a)))) (q (q (q (w 0xff47608ec51d7e 0x287e32587870842 0x28f614289630769 0x1faa740c20f0505) (w 0x192c7604ec59c42 0x2a6c0768eb49d93 0x19742b4881f10b6 0x18c43d4884f052e)) (q (w 0x3ad43398a3e9d6b 0xf9421083fd1d7e 0x287e3258ec9143e 0xef275ac5a50d29) (w 0x83c2ea4ebf80ea 0x15a454d88509d93 0xf9414b865d102a 0xa5c5584ecb8c62))) (q (q (w 0x3b044228ecb01da 0x265250fc64b143e 0x26563258a1f0aa2 0x347a50fc1ef02f1) (w 0xf4674830f05a2 0x16642b385230a4a 0x14a2558c5170c72 0x33a631c85231c62)) (q (w 0x5dc718cd1f061d 0x3b2e56482e49d83 0x23aa766c22305c1 0x2e7a475cac90b8a) (w 0x18e463f4ecf992a 0x31fe2a8815502b6 0x6da768cad90f61 0x21c2471c8e3117e))))) (q (q (q (q (w 0x38da769c7c50ac2 0x33a276ac7770ac2 0x5c00d801105ea 0x3b545748eb908c2) (w 0x193444f88bb0702 0x2ac431c85171da6 0x2e7c4754ed78aa2 0x23ae164855118fe)) (q (w 0x1e7e56485cf0f3d 0x3b5c4758ed31daa 0x3b5e3d1881e91d7 0xe6276cc5cf0a95) (w 0x29cc1648ac9173e 0x15442b088550b32 0x1eaa1ccc6730f26 0x6c276dc7d90ac2))) (q (q (w 0x5bc4db88bf12ee 0x1ee276ec5171676 0x3b021ccc85b0732 0x2ac42928523059e) (w 0x3b0631c85170b32 0x3b7e2a88be30f7e 0x16640b88e310a45 0x38c631c851719c2)) (q (w 0x158442a4ee18aa2 0x30c4da4ee38f72 0x3b96105814e936b 0x1532773c9ed1141) (w 0x228472e4ee98de6 0x10fa775c29513da 0x4be09a812f0996 0x206a776c06f18bd)))) (q (q (q (w 0x27b43ed4eef932a 0x3bce0788ec49de3 0x2bf672e8afd11bd 0x6644098ab115b1) (w 0xbbc4514ef58ab6 0x158463f879c9147 0xff412a8ef498ff 0x30c5a24ef7800a)) (q (w 0x272a77ccef70f96 0x3b445c8627051e 0xf94202887b08ea 0x272e77c8ef70f96) (w 0x2b6464a81471179 0x272c25c881118fe 0x293c43848bd800a 0x12c445e83991dae))) (q (q (w 0x156c2b081991396 0x23ac1cc48bd800a 0x22f41678ef48733 0x1f2a45ec00507fa) (w 0x22f43d848eb93da 0x293e09c82e49397 0x6c00880170f31 0x180424c83cf1daf)) (q (w 0x204468985991186 0x142a889cb0472 0x1efc3d788489397 0x23ac45e89cb1a27) (w 0x3a9614d8ea491d7 0x39a43df4ef58f62 0x23ae45e88eb1dea 0x1e7411c82951d25)))))) (q (w 0x142a888eb0eee 0x7c35e48eb917a 0x33a41b780f101de 0x239417e840510f6) (w 0x1eac77180d90a2e 0x142a883e50f5a 0x1d27 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66527433515093),(4,136349576364152),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(22,62871669684270893737582734),(40,9076843046387410083975),(59,178283314408939000453610389508),(64,11275468937),(65,14228553877),(78,66800826099900788803485832),(86,1751951388109856789),(91,10773137257317103992836),(111,15089819494550180372486),(116,140204444623032),(117,9335174030110164943016),(131,31435650401713008532832279),(134,12095970222088),(147,418874901613846560),(149,1148557005818241186),(151,1013408333187694734),(165,136905573990569),(166,4169428084752130842665),(167,130857454854319),(168,9261364524271848161428),(169,959366238378991749),(177,1315075283132653572),(178,1315079681447600132),(179,761165517469425716),(188,810742502202318980),(192,1324083581899038726),(193,1324114368627269638),(198,609136625549358420478513152135),(203,1035923583082487942),(210,16980025513),(211,563012082338439200),(218,1144046262251012265),(225,1806001728584532012),(229,123709958054101),(232,103915861745684),(234,68727060832329),(235,102266259734690),(244,9408970012502665863330),(245,9187451443338951557268),(272,33853833920188962826453008),(274,1085469776657326242),(281,102266460979345),(291,139104395952309),(293,74357498236005668575559814),(300,8191282202070238806160),(309,846777897163456660),(314,135252279730326),(320,1108007568553951430),(321,12349390998),(325,69827377741886),(332,74357830281905344559308966),(339,68726725271643),(344,9076897086833086128283),(345,563017031214342189),(361,1139514621721690274),(362,563017029469773901),(366,6376087637),(373,80273342496835),(378,887298196832829572),(379,896305396087570564),(380,950348591616016516),(381,124804368744580),(385,1459208065542299652),(386,1459212463857246212),(391,116561924366468),(400,12027664488512367419398),(401,10884056434532395089986),(402,12027736550504854511622),(407,117661570228358),(408,126457663250566),(409,126458200121478),(424,15053020595190753755202),(426,923326993851793540),(428,76472675504792324856348822),(429,932334193106534532),(431,752161617890566214),(432,986377388634980484),(433,563003286044237904),(434,119860593524899),(437,3837341644433029382212),(458,38387453479846891496267846),(460,626461739588426534995406692454),(461,572019280922140745),(470,9372026984761560137878),(474,9076834013346411167912),(478,46732801130504),(485,2271892346101135253292025345753104),(486,2271892347914856037619194541916176),(495,2150173129678439523142843855552528),(503,14351972260597132320786),(509,981902380739747986),(511,9335043396580020584598),(521,604181540181999570305777287332),(523,990910679573102740),(527,71334740735372763992096820),(540,999917878962077846),(543,14631198875),(556,68726724984891),(557,53332421533776),(566,9408956502255955804280),(568,139105066508434),(595,1008928926910283980),(596,138553499295956),(599,1747458235386396716),(610,311992929939422362203222278210),(628,1040432681140428950),(629,1139540462862180517),(633,981897982156013608),(650,26106183779),(659,129757942939812),(662,131401304367238),(695,1121530463137497257),(701,8892402629996791070865),(706,990910679573217413),(707,554003234286264358),(708,68727664902241),(709,4685981958661636603942),(714,1639371844329504812),(715,1639378441399271468),(725,1135039063399170220),(734,13503521126143398363182),(735,13503584177088541343790),(746,1080995317645164718),(747,1144046262788145326),(748,1144045712428351662),(817,136904768684216),(818,12950091770787864870978),(831,1144052860663316666),(845,139104060407996),(847,46733271146546),(854,1432214508881559613),(859,17114710238),(860,113260906021007),(861,631424986976148929156377477270),(862,22972247214609227875139588),(863,1751936540138848260),(864,1769950938648330244),(865,1787965337157812228),(866,1121526065158439108),(867,1751958533056086060),(868,1823994134176776196),(869,1842008532686258180),(870,7748447747163028619411),(871,163426221028544491710826299398),(872,3186967),(873,3252503),(874,3173137230899041058820),(875,3350807),(877,3219749),(878,3252517),(880,3350821),(882,3252519),(883,3285287),(885,3350823),(886,1769972931565568044),(887,1787960941393371154),(888,1783483730447679532),(889,5152341178370962201361576002699430),(890,1819512527466643500),(891,1842030525603495980),(894,14352044320389790793794),(895,14499618272979467206722),(896,14794766178158820032578),(900,3350847),(901,4612235519711716900941),(903,3252549),(904,3318085),(906,3187015),(908,3252551),(910,14942340130748496445506),(911,32040297801484556246286402),(912,14610298737421724516418),(913,27381252195),(914,3837206520499544596488),(915,3318111),(916,1010196855158174857030877593632),(918,1842020080779714564),(919,1108003719927611487),(922,80273342496875),(923,756685010740740136),(925,729663412976517192),(926,954843394345042004),(927,1134987379439861884),(928,1143994578694602878),(934,1080944183911415920),(937,963850593599782998),(938,1035908187637710950),(939,1008886589873487968),(940,127005942448278),(943,1384583),(950,68726724976693),(954,954875284410507429),(956,9408979023553701060770),(958,810728206269186100),(960,136901815607429),(961,572017632124526614),(963,2039977),(965,468418346611146793),(968,3837283095438648746001),(970,1139538264241643693),(972,80273342496840),(973,121504558719036),(975,1148557008704086178),(977,140204713058535),(979,4021858626415561875526),(983,139103321792674),(990,20771378196846996932004104412875571244),(996,54429382639636),(1003,32038674249289998237212676),(1009,73752813807623138194727004),(1011,2150098844208105591415719610859524),(1013,2150098844208105591415721020260358),(1015,1117012568181407864),(1017,1044962122311188646),(1018,9076649365761890263202),(1019,119989097659022580941733892),(1020,1044962122311188649),(1021,1085498367651094733),(1023,1035926876180766772),(1025,1116972980930379896),(1027,119989355976491107170304004),(1029,8855473082259450224692),(1035,468430992672546863),(1044,563017030140862524),(1052,4169432579004164341805),(1059,47831507435527),(1065,508963938873499696),(1071,896273505820680200),(1073,17114833121),(1075,468412297619251205),(1077,123616465476733269268643844),(1084,463922444504809545),(1085,51682885672982),(1086,563009333223923780),(1087,69825297276990),(1088,9408812373322977894598),(1089,463922444504735766),(1090,1071984270166614182),(1091,140203706269907),(1092,140204713058524),(1093,139104395944149),(1094,68010194857576208039936052),(1095,51682885394454),(1096,1148557009039884501),(1097,50583374045204),(1098,9408839395470833500310),(1099,1067452076055724084),(1100,1139546511787262172),(1101,138549270642784),(1102,9003056067342853505173),(1103,1148557009576755388),(1104,136350247354464),(1105,51682885673027),(1106,140204712886453),(1107,1121531562716569813),(1108,55616122297514336965156958),(1109,140202833838296),(1110,4464621033075656753200),(1111,140200082030742),(1112,1139543212446990532),(1113,118209849475222),(1114,1139547611432943800),(1115,4686036006804967399511),(1116,139104999932085),(1117,1148557009576886460),(1118,9334597484686405599273),(1119,102266461036706),(1120,136905640345652),(1121,139104395952316),(1122,139104060145843),(1123,139104663568468),(1124,139104663273524),(1125,262470492037476332793191841836),(1126,9408979020804787773602),(1127,1121530462735098040),(1128,572025879535558743),(1129,16711876789),(1130,9002970478057333629075),(1131,75564800503422440938160282),(1132,9408924972107674493094),(1133,135252279476371),(1134,76473561092628549555568802),(1135,101166815191190),(1136,136903426220201),(1137,8560127020898335375496),(1138,47834460618772),(1139,69825498669118),(1140,1139534415481462938),(1141,76471494611394143493726280),(1142,382843355748802580),(1143,1148554810553467064),(1144,572025879736934462),(1145,1144045712428294318),(1146,139104060407987),(1147,140202833264782),(1148,968375086901149846),(1149,118209849352342),(1150,69827377766453),(1151,121504424476732),(1152,69827377725500),(1153,137997098647612),(1154,9335043411976606335181),(1155,1121531561642492073),(1156,846777896760828064),(1157,74357940935341591244529842),(1158,68725651243059),(1159,45633759518740),(1160,572010484829143110),(1161,508960090515644448),(1162,2271904730338006202848682145497134),(1163,262468981064678267941168398340),(1164,2150190453584585897409895756611588),(1165,262470492258846274375257702404),(1166,76171329727821077353693380),(1167,623994324093810174514053849224),(1168,999918976057393294),(1169,515044718053547153251739172996),(1170,810742502202318997),(1171,8191336255710456594574),(1172,103912238432364),(1173,563003284634468369),(1174,1099005867595432045),(1175,108308070047826),(1176,76473118397805573772181636),(1177,1098979476296319149),(1178,81919790981188),(1179,9224471042172615540923),(1180,88517196349520),(1181,101166882226237),(1182,32039854985043498058162180),(1183,9408668234492650209430),(1184,69827377856604),(1185,53332018872373),(1186,1099005867594391589),(1187,136905574121641),(1188,414377898519330836),(1189,11812470845),(1190,508960090381426720),(1191,72846562326915467196104877),(1192,1085498367650955437),(1193,136905708339384),(1194,1148555905367113890),(1195,4169401049959085973512),(1196,508960089106333737),(1197,3557031944),(1198,508946893288841254),(1199,508960090515308561),(1200,136904701436071),(1201,103366442475687),(1202,9076843046387410583687),(1203,1144051206965936180),(1204,53329065590801),(1205,8892402627796626964589),(1206,10133700628),(1207,563017029805252677),(1208,277331515939624790701357154348),(1209,4464621031974131597329),(1210,136905707946153),(1211,1040433780048076967),(1212,50583239688245),(1213,468418346611163177),(1214,8855193813450471309344),(1215,50583239565348),(1216,77078097897519442973646995),(1217,563003285440167968),(1218,4612194978517299568672),(1219,544997683828957251),(1220,563009333223923732),(1221,468414498119122985),(1222,10804690952),(1223,103915996954786),(1224,68725651431484),(1225,563003285440069692),(1226,139104931733589),(1227,382843355278901268),(1228,46733808017444),(1229,508963935249268753),(1230,6510256196),(1231,9002839869819446468756),(1232,46732801359908),(1233,5704515592),(1234,53332018798633),(1235,136901815607460),(1236,9335178535359059820717),(1237,92368641007625),(1238,136905574121703),(1239,22542136016913),(1240,16711590038),(1241,1139538264241578148),(1242,108311895253074),(1243,1139538264241578153),(1244,69825297104947),(1245,53332018872340),(1246,53332622876704),(1247,6510329948),(1248,92919940604008),(1249,122606351818844),(1250,563003286044188704),(1251,103366442483857),(1252,477416199010238508),(1253,626470504595554960558833442888),(1254,47834460635158),(1255,140204713099502),(1256,29139205685253),(1257,40134322061317),(1258,6198614968856924717088),(1259,1044959372659425413),(1260,572010485164728352),(1261,436895898468458528),(1262,563000534983155732),(1263,572025878461669447),(1264,619044377583625474082601345044),(1265,8389042226),(1266,122056529264663),(1267,9371909852130196578344),(1268,9224480056518695886995),(1269,53332153114644),(1270,53332153114677),(1271,68725181423666),(1272,596757225156450574533993447574),(1273,9076811516241478590614),(1274,16712007861),(1275,828761849185075333),(1276,572025877991931983),(1277,9408924968811890999441),(1278,1008885487810977801),(1279,17114243222),(1280,76473265944727760396525588),(1281,9150598490336890331256),(1282,1099005867595505828),(1283,68010194893611054185111712),(1284,1148541614467514530),(1285,468414496642506790),(1286,68727664713781),(1287,563003285574426644),(1288,68725315903541),(1289,1085498367650930864),(1290,7674638247921580048417),(1291,495453140528291910),(1292,4058752127208035762198),(1293,828761848111431825),(1294,8389320789),(1295,851279296895164548),(1296,4169432575156477370376),(1297,68725181661204),(1298,7674638264415596716168),(1299,572024230469492830),(1300,1121531562246709432),(1301,136904701427878),(1302,631419243840446821342454792354),(1303,1121520016703291573),(1304,74357239914028594649227462),(1305,9076811514592278274246),(1306,4058752127208505663561),(1307,140204511600855),(1308,9664012297),(1309,103915996954748),(1310,9076834015545837109416),(1311,140204511772897),(1312,73753182904654541010337960),(1313,1121524412400402484),(1314,614092010897349642291787120760),(1315,9150598493086273863800),(1316,314470321470415540720478142508),(1317,55614425088962718127956038),(1318,136905708208312),(1319,12617908257),(1320,752161617890566242),(1321,4686026999605779816518),(1322,69827377872990),(1323,1013428677844271264),(1324,8892344072205848141984),(1325,73753072152125359902728340),(1326,2150170654704944627616123445100548),(1327,136904701575352),(1328,4169432575156343152648),(1329,101166815174816),(1330,2150158270771006118243477641109550),(1331,127005942497455),(1332,69827377668156),(1333,76473782561664166830186631),(1334,140200082030758),(1335,126451958226985),(1336,1148557005549748384),(1337,139105000104124),(1338,8855473099851636269140),(1339,896273505820680233),(1340,972894631594852500),(1341,572025879736934494),(1342,1108016365720617126),(1343,5030646720749273548753976197185702),(1344,1148548762366951590),(1345,604184864691069487792918962340),(1346,887266306565939208),(1347,1022418282630906004),(1348,9335065929974206136480),(1349,130303671771268),(1350,9408911461862038323366),(1351,1085494518219325606),(1352,9003029029250066129060),(1353,3837283095438514528273),(1354,1085468677414076576),(1355,1107986675349708960),(1356,9372026932528314458153),(1357,463918595878494230),(1358,4058752127208035786790),(1359,1108016912322150575),(1360,9408978992213794398370),(1361,4685981958109867147281),(1362,127005942522006),(1363,1085498366040318128),(1364,6789077416246576971784),(1365,4685981960860727042096),(1366,74357940935336641697374386),(1367,999900284091367574),(1368,9335137995815050969256),(1369,1139540462862368932),(1370,38387564205356126590017574),(1371,1148550411634221218),(1372,8855391997672062066729),(1373,1080943080238358569),(1374,15101001904),(1375,136905708413112),(1376,14228299911),(1377,16711590023),(1378,1139534415213011092),(1379,9408970012501860516002),(1380,139100905914530),(1381,119688342123810798424244268),(1382,138551150149807),(1383,1139534413132218513),(1384,140204243271859),(1385,1108016365787996358),(1386,69827377872958),(1387,9408947495606255190178),(1388,131949516365865),(1389,1130537662727880868),(1390,12617973905),(1391,139100570427552),(1392,131400163344446),(1393,9002857885867424759941),(1394,4169432588350818648072),(1395,136903627808952),(1396,140204713099486),(1397,752191854459879465),(1398,123314603042287727034376258),(1399,2147549189),(1400,1148555360442638431),(1401,62129588469808),(1402,37480722203628425615786028),(1403,50583642480660),(1404,135254360129714),(1405,1761461),(1406,9334881259847079444500),(1407,69825498669088),(1408,103912372674645),(1409,140204712902871),(1410,134153036538020),(1411,1139544860908814523),(1412,17114833111),(1413,77078356169943726322843768),(1414,222655533981702),(1415,1144034165945630846),(1416,121501739794452),(1417,1067415241476603984),(1418,572019282063188035),(1419,468400752277356551),(1420,16510263446),(1421,508960089911697440),(1422,40134926139414),(1423,4685981960860727042128),(1424,16912310332),(1425,9003002018649834405909),(1426,8389484636),(1427,68725651243067),(1428,8389361723),(1429,1148555359906676951),(1430,1117010915222388856),(1431,69827176046639),(1432,69825296998447),(1433,9999482888),(1434,134153036538004),(1435,1148550411030274210),(1436,1135025313731870844),(1437,12550840489),(1438,12617908369),(1439,468430992672219143),(1440,46731995906053),(1441,3837386691975651647561),(1442,16980025492),(1443,468414496172720164),(1444,980480551227314684194674253890),(1445,16980025508),(1446,262470492037476332790708486148),(1447,76473561092642294189170836),(1448,1139531664151838868),(1449,8523702366),(1450,1085491220020060320),(1451,140203907670238),(1452,134702322122836),(1453,9003002018100078477460),(1454,1139548161054572653),(1455,572024229395554336),(1456,108312969494662),(1457,40134926139412),(1458,468427692459982865),(1459,1108012513872961686),(1460,14429888662),(1461,76170185763930494244798588),(1462,972895727079120967),(1463,1144011620587798544),(1464,69826370846779),(1465,135251876823079),(1466,117661570228375),(1467,277331515939624790701357154365),(1468,15053047628335000698926),(1469,68725651497020),(1470,9076883579334148505775),(1471,981902380337037398),(1472,12617949360),(1473,74961592143371466978656376),(1474,752158315127275528),(1475,6510329936),(1476,15503630486),(1477,16174776465),(1478,138553499295951),(1479,1139544861982556347),(1480,887266306096152584),(1481,981897982156251301),(1482,68725987065888),(1483,122408425186410819356295234),(1484,119688342092277903713206338),(1485,1121517267924459668),(1486,101167217787025),(1487,132503634845858),(1488,1098981675520925859),(1489,88859885123832280323784710),(1490,9076798001593969074199),(1491,508967238012370989),(1492,1080983771162443888),(1493,9076770979996205965510),(1494,122602056712224),(1495,69823657410009289765077124),(1496,1148557009375371469),(1497,1148554810553598168),(1498,3837359659931050475552),(1499,40134322077703),(1500,807168341448901064183173947460),(1501,2990405),(1502,468430992672694351),(1503,98414478770258),(1504,7674638256168252850309),(1505,1107986675349708969),(1506,1148538315999994054),(1507,131407076188294),(1508,131407277514886),(1509,981902380739747991),(1510,53332622778385),(1511,12349390871),(1512,12348350487),(1513,17114833134),(1514,1139543209225240736),(1515,140204444418232),(1516,4169450606599229276177),(1517,122602056810576),(1518,74357424381469331744276614),(1519,508963389319012425),(1520,572019281996005438),(1521,126455112474729),(1522,135805256892580),(1523,55615273720259850533527625),(1524,8855193826645483528232),(1525,468430988847120391),(1526,123709957521550),(1527,1099008067021627556),(1528,136904701411437),(1529,92369111253032),(1530,959367887847833733),(1531,972895731307823239),(1532,7859128219301800099880),(1533,1085498367919128657),(1534,140203236196527),(1535,1108011964318466216),(1536,797199263834407016),(1537,74355727109851922008408104),(1538,16711999599),(1539,4685981953163004616783),(1540,2150168177918503742550628840783876),(1541,9408979022450632622253),(1542,1139547611097432248),(1543,10810269458237556883522),(1544,3837386685927331012616),(1545,140204713124062),(1546,1139547611433148600),(1547,9408839377876164116642),(1548,846778996876394641),(1549,1035925232349929606),(1550,1139540463198052540),(1551,508963937397030929),(1552,563003285842878496),(1553,52232909922324),(1554,5704802357),(1555,9003002018649834406021),(1556,9187469459386929922181),(1557,6509740052),(1558,6510256150),(1559,6510313552),(1560,3557031958),(1561,6509994006),(1562,140203907596463),(1563,990910679573217428),(1564,139104999932092),(1565,123709958095064),(1566,549711876332749477534313398420),(1567,8302034753247350751377),(1568,8892344075504718184593),(1569,1148555360108077278),(1570,69825498636355),(1571,5839020054),(1572,139105000104156),(1573,140203706294479),(1574,140203907621071),(1575,8302034751047723122838),(1576,4464440867097980248072),(1577,66525352976425),(1578,1067452079008948356),(1579,9335065932723052249140),(1580,76472860084840646567043220),(1581,8120721449),(1582,17114710241),(1583,1342316552),(1584,17114710223),(1585,17114734799),(1586,139102449475730),(1587,9335065929974743187604),(1588,40134322061329),(1589,8302034751047723122833),(1590,9076770979996205965462),(1591,1121518367436087446),(1592,14227628085),(1593,8892393607403165581487),(1594,9002984002601856114836),(1595,16711999704),(1596,9076798002144061571207),(1597,1121518367436087431),(1598,9076838537839242788999),(1599,1139500324043431977),(1600,73753035303672658598854788),(1601,119859250946183),(1602,6308945987),(1603,73753182904654541614424245),(1604,12080816263),(1605,40134322077713),(1606,62128917299217),(1607,1130525566757953671),(1608,1148541614803255456),(1609,1085497268139327657),(1610,139104395690171),(1611,138554573168781),(1612,1099005315826131108),(1613,57179504140296),(1614,17114472655),(1615,4990022473165680938140083596443780),(1616,1139544861982818515),(1617,1139529467276435661),(1618,108307734503444),(1619,121502545084448),(1620,140204713058492),(1621,8892393620597439586480),(1622,8892393620597305114799),(1623,75264118773202451481403598),(1624,1108005919353659542),(1625,9076798003793396162710),(1626,8560239617486827618436),(1627,1040432680335081608),(1628,1013431976714305617),(1629,3911101603527679721492),(1630,118209446723734),(1631,13503584177088541343783),(1632,140204511707358),(1633,9335174032860353331369),(1634,135254091694230),(1635,9335065929974743187652),(1636,1148557009039925461),(1637,1116985623300464725),(1638,9076626829063934615572),(1639,101167217795220),(1640,101167217803412),(1641,3837314625581896466439),(1642,73753182877616450571665549),(1643,4464607518428148342854),(1644,140199679279254),(1645,12148088980),(1646,981901280825409620),(1647,1144046262788145329),(1648,9335151512112430653604),(1649,127005942497446),(1650,9408911461862038323398),(1651,62128917299273),(1652,76473118397796776538341508),(1653,17114243095),(1654,88859885128367218314510342),(1655,15503769769),(1656,1080990362527146057),(1657,1842045369547112454),(1658,9003029034199143522468),(1659,131957436235919),(1660,572010484829167638),(1661,4464440851153048338440),(1662,1076422440597127248),(1663,3557179428),(1664,609136625549358436971187585158),(1665,135252481081510),(1666,3837386691974174916615),(1667,1013430876934627488),(1668,122056529264775),(1669,4685909891720273322016),(1670,1121531563522007256),(1671,4612122914324513988628),(1672,9003074085040837787852),(1673,9335133454275560865832),(1674,122604070346862),(1675,1148557009912430780),(1676,140204511797470),(1677,132503299178656),(1678,123314344747336099095494722),(1679,139101979844796),(1680,941309501624598536),(1681,40134926057492),(1682,121510263562405),(1683,5839044627),(1684,56630687899667),(1685,74961702850860256048349344),(1686,17114833118),(1687,4058752127208774099017),(1688,9408979022453182972082),(1689,54432000286740),(1690,1324083581899038729),(1691,51682885648403),(1692,311992929976338370547801489474),(1693,17614238568165740802326436309092384812),(1694,563017029335531597),(1695,88255421988844984502124548),(1696,981897982155816976),(1697,563003286044188752),(1698,2535581007852476998544656895000622),(1699,9408852905719624155286),(1700,11342758038),(1701,508963937866604583),(1702,1139534415213011140),(1703,2515298598550982996049172416266306),(1704,999917878961578119),(1705,1040455223477985427),(1706,69826371084375),(1707,252563344724350999821138575364),(1708,2576128491667288936085707345477676),(1709,46733271195701),(1710,1022438075987951764),(1711,53332622811168),(1712,88253540411943916274876420),(1713,9335052399378812420148),(1714,32038674249289998237229062),(1715,4169459613798484222000),(1716,1008926177124515936),(1717,262470492037476332790507159556),(1718,3837359658831538552840),(1719,122060287959187),(1720,549710667369995814319500083332),(1721,15906218144),(1722,1062977068563013765),(1723,9371756706103030153236),(1724,4686022496006420889679),(1725,121501874036756),(1726,8560329705974398263431),(1727,119687567288493311217205314),(1728,68725181481013),(1729,130305819279501),(1730,262470492295739760873408970758),(1731,8389402718),(1732,136905574064343),(1733,4026966066),(1734,2150158270771006118244577354039340),(1735,15973802153),(1736,6789203551128319410278),(1737,572010485164728400),(1738,121510263562372),(1739,468400752277372945),(1740,140203907670182),(1741,17114808558),(1742,3837386685927331012676),(1743,831924723608170158330560716809),(1744,33249297426094274868748325),(1745,11812544672),(1746,7181320242),(1747,55616712516758554135945286),(1748,12148064406),(1749,8854932610720404930640),(1750,1013430876934635665),(1751,4026966052),(1752,140204511707367),(1753,549493036447842323),(1754,887266306565939241),(1755,12617777201),(1756,436899746557763616),(1757,544975690307805222),(1758,3579082728200118837280),(1759,9335065929974877429893),(1760,508966138500735047),(1761,14429913254),(1762,135256373395622),(1763,122060287959238),(1764,1062977070576607396),(1765,135251876954135),(1766,68726725238869),(1767,17114808545),(1768,468414496642506788),(1769,126457663250599),(1770,18777597050402363529304283675741339692),(1771,69827377856572),(1772,4169428084752600719433),(1773,609133602681357503401523060756),(1774,2109534022582507853437706254204932),(1775,1328598175166021636),(1776,2109625644049131934415444317880324),(1777,6509723656),(1778,4685981954812607651913),(1779,62128917282889),(1780,123315119627687931564097602),(1781,46733808074805),(1782,5111771402567281864138860839665860),(1783,68723436593188),(1784,126457663250575),(1785,12684009522),(1786,572024229798355023),(1787,25390246427791075900964868),(1788,8302025743299115614368),(1789,69825095983174),(1790,314474251217284636099943448620),(1791,25994340330651076257693700),(1792,37935298805765),(1793,9408915964910768808070),(1794,1121528812863422633),(1795,4021858607171692167176),(1796,69825297096763),(1797,140203907670214),(1798,14610330271413866733609),(1799,119688268305299409180672066),(1800,17614096576439003086086871210206224390),(1801,140204243165363),(1802,1035923583082487951),(1803,9335137989766662234132),(1804,67792919959790646135736381902550482992),(1805,4612109407376003186714),(1806,37480722203628425146023980),(1807,16510288035),(1808,29140078370836),(1809,17114808542),(1810,1008896484806754356),(1811,4021858608821228085256),(1812,999898081779482676),(1813,1139543211641438377),(1814,1099010816069132484),(1815,6641575533350331662388),(1816,76473450466230944675627177),(1817,76471790025018299609038900),(1818,16912310364),(1819,89618654298214),(1820,9408875406673384374432),(1821,103366442352689),(1822,981897982156111924),(1823,12349390983),(1824,73753035303672658129092740),(1825,69827377356839),(1826,1135026966690889852),(1827,1035947774888738918),(1828,16174620832),(1829,828761848581210272),(1830,2150175607069896720337864199553028),(1831,810746348211044404),(1832,9003096603038974320809),(1833,1099010815397568681),(1834,132504305901737),(1835,1148550411030200482),(1836,4169432591649823129647),(1837,127005942497449),(1838,1139511872137216160),(1839,88859885128367218314510359),(1840,123155436830816),(1841,1148539962045464616),(1842,882798446636925040),(1843,38387564205356127328329801),(1844,12617949353),(1845,127006747828393),(1846,74660172417262995931308196),(1847,140200082030615),(1848,6641507992001781465140),(1849,12148039804),(1850,1008905832266432608),(1851,1842018981268070406),(1852,572024230469156911),(1853,8892344075504718569632),(1854,4685981960860726591535),(1855,463918596079820822),(1856,131403988983958),(1857,6530719421375177105425),(1858,1135030812497903728),(1859,38387564205356126590017558),(1860,138548599619708),(1861,2535563671855448907461402672087084),(1862,33853944816841031409844268),(1863,127005539770518),(1864,8892344074404938490016),(1865,344405635815112985585392383535397894422568),(1866,572019281996005467),(1867,572019281995980887),(1868,9335169517714511872120),(1869,9150661540731674001528),(1870,941309501624598596),(1871,76473708689117281257095288),(1872,609138438938087858917432672390),(1873,72846340961457692071968918),(1874,132503769096361),(1875,16174776489),(1876,3837359656632313847816),(1877,495453140528324615),(1878,9335151503862268190832),(1879,138005420900521),(1880,455600322021225297289937608786),(1881,136905574121656),(1882,1139548161054572749),(1883,1148555360443621551),(1884,140204713099471),(1885,846778995399983249),(1886,53329065574417),(1887,382846104058011670),(1888,9335137996366082113704),(1889,2292174759936801965527034092388358),(1890,262463237818372264576912883718),(1891,139100570271889),(1892,1080995317645164711),(1893,1139507474426249376),(1894,103366442475689),(1895,1139543209493799074),(1896,1080956277666685000),(1897,9372026945722454581353),(1898,6198840164783024316518),(1899,119860593524808),(1900,77078097843478997297914022),(1901,8855247895680609230900),(1902,76473118420308177672544418),(1903,76472380266783813518827560),(1904,76473450461716898077024361),(1905,8855473075661977755750),(1906,127558852419759),(1907,9150310206076481085493),(1908,628947897750361596845895303334),(1909,626472619514947672137787940917),(1910,2751627281),(1911,1139476682261569608),(1912,9150395774470072229973),(1913,2150150839503402592752539382505492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614024,get4 s2614024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4c14a8ecd0369 0x380435e4ecd81b2 0x12442024e0191ca 0x3c407783e51c02) (w 0x397409c8491821e 0x3a4c76688a3052a 0x142a985db0d42 0x228c73487b09147)) (q (w 0x38060da87929147 0x154c45181cd0eee 0x1435088eb0bb6 0x32a440f48a3917a) (w 0x3a4e095887091d7 0x23ae47587bf0f3a 0xe64766c12b103d 0x14475855307fa))) (q (q (w 0x154476e885a9deb 0x3bd43d8812b0536 0x3bd600288eb0aa6 0x1a64317846307f5) (w 0x1e4c339864d0c72 0x640ac815b0f52 0x228c47585531dea 0x22f4002842107fa)) (q (w 0x228c25c89ca9147 0x228c25c88bd1a26 0x3b9458888dc91d7 0x1edc31c814705ca) (w 0x12424e5c5511dc6 0x397409c88e505da 0xf9406989cb052a 0x176c45184b9117a)))) (q (q (q (w 0x124647580050aa6 0x34c31c8ca50a51 0x56c0aa80050aa2 0x398c3e244918922) (w 0x228c25888bd0d02 0xb82475ceef0922 0x124476649cb852a 0x1ea2475c8eb1dde)) (q (w 0x228c25888eb1a5a 0x38aa248ceef0922 0xf9447282fd1622 0x23ae14a8afc9147) (w 0x2bf60698ac90f62 0x3ab467085531c01 0x56c0e687770c72 0x143508afd02aa))) (q (q (w 0x17243df4afd917a 0x1f141cc855317a6 0x141fe8ac911d6 0x2bf416780d3117a) (w 0x29b21ccceef0922 0x1ea43bb8ca5852a 0x2bf41cc815902ae 0xe6677788bd0922)) (q (w 0x313a248c1fb1d89 0x3a7c1ff48bd89aa 0x2b22544c7a11512 0x2184248c2b70922) (w 0x2a2257ec7a11002 0x2bf4778884b117a 0x113443d80ed01e2 0x364773842107fa))))) (q (q (q (q (w 0x142a45ec9950fb6 0x12c425c884b1af6 0x22f421083fd089a 0x26543ed80d91dce) (w 0x22f477587c0917b 0x22f64ca87a10fb6 0x2a262fc85c51591 0x1f4c44b82391c62)) (q (w 0x1544340877b0fb2 0x56c4988e6495fb 0x24c6340800f02aa 0x228c67888eb0369) (w 0x159476f89310d42 0xff4002855f0aa2 0x156476f8afd01b2 0x22f400285650abe))) (q (q (w 0xb8a451c39907fa 0xa3c03a82cf131a 0x228c1cc80d3117b 0xa6c0b78a829263) (w 0x1f0466585511507 0xb3c31e83fd1262 0x3b7a498c9951146 0xb3c31e83fd1506)) (q (w 0x142a8855f0aca 0x228e1cc88a31262 0x36443189eb1095 0x2b0452249318fb6) (w 0x18f41478b4513fe 0xff443a8931059e 0x216a498c8a3132a 0x38dc7498ee10256)))) (q (q (q (w 0x15944518edf0ab2 0x24c400283990abe 0x23ac564412b87fa 0x38dc57e80d90256) (w 0x15944518edf0ab2 0x24c400283990abe 0xb3c541412b87fa 0x154476f812b0c7a)) (q (w 0x24c400285650abe 0x3b62095c3fd0732 0xe6632681d712ee 0x228e2e085c3161d) (w 0x28922d0c5a103ad 0x79c30048eb8456 0x29040f785249263 0x18e430d861d14e6))) (q (q (w 0x14924cac5710b32 0x1492498ca411262 0x75a522ca4103ce 0x2a0e311867716fa) (w 0x273a560c56717dd 0x12c46964afd8baa 0x13742728ba897df 0x188c5204c4f9a5a)) (q (w 0xedc57a4ccb8d2a 0x35ee1b68af49a27 0x2bf2700c0630225 0x13ac4d94afd9d72) (w 0x7bc29544eb8b4e 0x255e03389569367 0x3752718c5cf029d 0x19545b34dd58b62)))))) (q (q (q (q (q (w 0x2fc23783fa9ccb 0x93c49b82b5017f 0x19e03381a088df 0x26404a82111d41) (w 0x360e1c28d82812b 0x36fa0a9c24902a5 0xa442744dbf8886 0x27ee0a289fa89d3)) (q (w 0x3ab2670c63919c1 0x19545be4e9382b6 0x245e178891696fb 0x1af274fc5531555) (w 0x111465746bd85da 0x38ce3408e32995f 0x1fd26abc2ef1aad 0xa6c72547f58536))) (q (q (w 0x397614a8e5c9c97 0x39b271cc28f1c71 0x15f46a24e6d8c22 0x3a862b58edc9a8b) (w 0x2526eac57f1ba9 0x15b44f84095841a 0x384618c8e1093e3 0x3862603c38d180d)) (q (w 0x146c3314e1985da 0x1a54224861f082a 0x18c4514861b093e 0x3a4e31c8e929d5b) (w 0x3a826c0c2c31b01 0xbbc7084ea18536 0x38465798e1885df 0x215270cc1250811)))) (q (q (q (w 0x1682766c5630aba 0x168634c869b0cee 0xa32670c16f19c1 0x291a76cc61b0c4e) (w 0xe9c5ba4a478996 0x27c66c78cef13e2 0xb4a76ec1e50bd1 0xf5468f85f70b8a)) (q (w 0x2b042918177061e 0x166431e85670a2e 0x347e0b0825e8b8b 0x206a76fc9950cb5) (w 0x156c4214ee1929a 0x156c3df4ee58f6e 0x15844244ee78aa6 0x156c42d4eeb8f6e))) (q (q (w 0x2fa47684eef8f8a 0x31fc3bb4be995b2 0xdd61ba830e98ff 0x3b4630e862b050d) (w 0x145c56081ef1481 0x3bc608d847283df 0x1f2a77ac0fb0e81 0x75a77bc7d30ab2)) (q (w 0x2c1e31e82d3160e 0x56c3d485c11519 0x185434c4a8d82ae 0x93c1cc4ef98c46) (w 0x3bee0c58ce30c56 0x3bf63ec85530fa5 0x3bfe3ec855f0f95 0x3c0640c85531025))))) (q (q (q (q (w 0x43a781c24504bd 0x3c40874f0581de 0x3c2603a880c9e0f 0x206a785c0450305) (w 0x7bc4614f0d96c6 0x13ca787c5670b32 0x358a788c49b0946 0x3ab2789c4b10972)) (q (w 0x21244158f15852e 0x334e6698ec29e2f 0x1e3c09d8ec70ecd 0x1f3478a87d09e33) (w 0x12c469689e69e37 0x26b62b489ac9e3b 0x227a78fc12b118e 0x3c343e04f218f3e))) (q (q (w 0x3c9678f813d1e47 0x89e172822711b9 0x3b404a812f1cc9 0x108411381111592) (w 0x127c32a87a1118e 0x1d4425812b105a 0x4ec3b74f279036 0x145c09c8f271e53)) (q (w 0x3c7c3e08f251e46 0x20ac3d188309e3f 0x12e4696881e9e47 0x3c965b184f50962) (w 0x207c3d1879d1e41 0x2b223d1cf230c76 0x8f40a18227144a 0x1e1440c87610c76)))) (q (q (q (w 0x12e427b83af101a 0x3af408a80610f46 0x2bb23d1cb630256 0x244417883eb0d96) (w 0x2d4c27b83b71aae 0x18ec44f4a258972 0x20343c2881f0f3e 0x43c03580ef144a)) (q (w 0x4ac3d18847022a 0x3c9423a8b630a5e 0x30241f589108f47 0x1ec403683b10672) (w 0x13dc23a8f210f8a 0x3c7408a84f51abe 0x1eec3bb87b30c76 0x4ac21087a30f5a))) (q (q (w 0x55c14447a3827a 0x342c27b4f1d82b2 0x3b0c121825e9a17 0x3c8e120828c9d87) (w 0x3c8a792c3931aad 0xadc564825d0322 0x6440eb4f278caa 0x1eac5b187ca9e57)) (q (w 0x3cbe0b08ba29e5b 0x223c21683911aad 0x4d2798c60d048a 0x3372799c4d50126) (w 0x203279ac4990942 0x3cde09587b316c6 0x33741eb844d0a21 0x3ccc79a8d2b0996))))))) (q (q (q (q (q (q (w 0x4ec3b14f398cb2 0x4ac21080ed1e72 0x3c240884f398272 0x1ecc4118f371e72) (w 0x2d8c4084f098256 0x2dcc4ae4f378f6e 0x8cc4088849049e 0x19541728213047a)) (q (w 0xc1c2954b738f1e 0x1d9a79cc63b0b4a 0x1e3c79387b716e6 0x64476c4b738fa2) (w 0x3cee172869911ba 0x3b479b813b16e5 0x1d44084b738f46 0x27f408a4f378222))) (q (q (w 0x3cdc5b981390286 0x3b624fec7a30f6e 0x2dce34c8f3b02ae 0x3c9c0ac81570519) (w 0x3b4793c65516e6 0x3cee24f863b1e6f 0x127c31d8785044d 0x97415b8a391e7b)) (q (w 0x44403a806b1e62 0x3cc6423852f1e76 0x39943158095025d 0x10840768b731592) (w 0x1dec24f863b0caa 0x44403a87ca812b 0x1ec2097cf31012a 0x18ec113875b00e2)))) (q (q (q (w 0x17b25b9c777093e 0xcec798c1e303b2 0x355c3f387bf075e 0x1d6c0238c410a1a) (w 0x4ec21684b10722 0x7ec3068245111e 0xadc564825d04c2 0x3c9c5f9801f16e6)) (q (w 0x1ddc3dd87ad0a5e 0x44431d849f1e6e 0x4bc3d58f37021e 0x27f40a3849f0c76) (w 0x4be78f87a31e12 0x34023d1c4a31d69 0x35224fec18b0caa 0xa544f84b738316))) (q (q (w 0x340626e8e3c93e3 0x3ad625185a51121 0x3c2628b817113ad 0x1fe2028c05113f9) (w 0x117a3fcc2fb05ee 0x117e25e83eb0cde 0x3c7e15c82bf0de9 0x4e408780ed16e5)) (q (w 0x1747274b739cba 0x33bc784828319c6 0x2dca727c2950316 0x4bc32a82951c3e) (w 0x2dce127828c825f 0x338a793c24304b9 0xc442d6854f0c56 0x3cde32a842f0f06))))) (q (q (q (q (w 0x153a275c4eb1995 0x157c2f34f3b8742 0x23d42f988849e7f 0x5c00d82f49e83) (w 0x3d0e186830706ca 0x311a787c49f1e1d 0x11c6ab4f45820a 0x10741dd8db49aaf)) (q (w 0x201c1f183eb0e42 0x34409748078856 0x3d1e08483469b6b 0x3c927a4c3690685) (w 0x10bc3c1807500c6 0x3c470047838226 0x2ede0788bb69c03 0x1dec78987af0fa1))) (q (q (w 0x3d2e3bd87ae9e4b 0x1f447a6c9130f95 0x3c962978f251e96 0x3c9409e8f4b0fa1) (w 0x10741f98e3c9e4b 0x1d7417e83d107ae 0x44c1d7813b0f16 0x12c40a380950a1a)) (q (w 0x4ac3e6849f1192 0x51c04a4f4b80ea 0x1f2c1cd8f4b100e 0x1f1c3ea87cd093e) (w 0x1eac3ec812b1192 0x1e0c0788a24812b 0x1f44789813d1226 0x3c943d58edb012a)))) (q (q (q (w 0x30c29780c5019e 0x36d43ec87db025e 0x1f342b68e4e812b 0x3c3c3e648078256) (w 0x289609588071192 0x3c45a683b10f95 0x357c27b8aff0f06 0x1f5406280cf027a)) (q (w 0x3c4c40387ab0f8e 0x25451287d10a5e 0x26b204ac12f1b6a 0x355a04ac0950c62) (w 0x4be215842d096e 0x1f7a3c1c7a31c79 0x1dec46480951e42 0x358a3d1cdb50256))) (q (q (w 0x126c2518e3d09ca 0x2543ef852f0f46 0x2566da812b0f9a 0x1e8e24d84a31c79) (w 0x2b2a403c3eb0855 0xeec2f685eb0b26 0x2d222c9c7211c1a 0x28966af84f715fe)) (q (w 0x2b02565c6f716f1 0xb446654b498c72 0x355e3288eb896f3 0x237a6b1c5711765) (w 0x34b414a8afd025a 0x313a727c6511cba 0x233435b4eb59d6a 0x13cc78884dd113e)))))) (q (q (q (q (q (w 0x23366318bb10c76 0x7ba787c6510ef1 0xa120f7c5990ace 0x207a30fc61f0c5a) (w 0x18242144f138ab2 0xa544b688de9e4b 0x1ea456480d1027a 0x3d2e11c89cb12db)) (q (w 0x43c779c0d11de5 0x2e2c3b94f4f81a2 0x32a27a8c0d11d7a 0x126c4444f0f9e1e) (w 0x318c5d88f0f06ca 0x7ec09e8f4e9113 0x21a43d482b71592 0x137461a4f539012))) (q (q (w 0xb243bd8e3d03ae 0x32a463182cf05a2 0x128c6274bb19762 0x313e5d887d9114a) (w 0x2e2c3b983c30f21 0x104e209852a9eab 0x188c6708f550f89 0x3c4c40f8a73062e)) (q (w 0x228a670c7df059e 0x3b3c2fc849b0946 0x216c2cc85671186 0x1f7c3d482cf19c2) (w 0x1c440d4c4f989e 0xfcc3174ce18ede 0x3d560ac815b06ca 0x32a27abc2a112e9)))) (q (q (q (w 0x39420e4f598ef2 0x4400b82f91eb7 0x16947a183650036 0xa5c70f4f5d8c76) (w 0x303420686c49ebf 0x330c30e8f618b32 0x19d47a14cc39c0a 0x330a702cc491c56)) (q (w 0x211c7624cc38aee 0x2fec1a04e2b81a2 0x14ac6b482fd0b96 0xc5c6d7815d1e72) (w 0x312431186751022 0xb6415b87d10b32 0x3b94421878f1592 0x1e425fdc63b03de))) (q (q (w 0xf4c4088767062e 0x35a42e585fd075e 0x3b945fd849b0946 0x7bc16c8ac91086) (w 0x1edc3c785990c76 0x1d452781148f23 0x1e444088ecf01a2 0x1f4442587b70f1e)) (q (w 0xb9c09c8f4e8f23 0x1f443db88450fda 0x7ec1648b9f056e 0xb825fdc78f1592) (w 0x1e3c3c88bfb1d9e 0x10740618e168f23 0xeac2fe4bfb8c76 0x1072772c3cf1cf6))))) (q (q (q (q (w 0x31ca492c52b124a 0x3d8e1648ac9173e 0x210a621c4c91885 0x17f42b383af1822) (w 0x1e3c0eb85cb0bf2 0x35a403a841302e6 0x188c31386750946 0x3b3c64a88c30aca)) (q (w 0x18ec167881114e6 0x16827b2c5990f1e 0x128c6b445a19592 0x3da67028f678936) (w 0x26dc1128cad03ad 0x15cc2cc86230cee 0x322e09d8c8a844b 0x564167829b04d9))) (q (q (w 0x8947024cad82aa 0x89624f8e931892 0x28d2749c78f1c9d 0x34b45e984b10b5a) (w 0x18ec3c78f211086 0x3dae4278f671022 0x3daa630c5ad18c1 0x3dae4278eeb1aae)) (q (w 0x18ec7b38f211d25 0x3a4e7b5884f0f1e 0x22947ae84c91a59 0x38aa664ccc9093e) (w 0x2b243ec8e2b83f6 0x19d434c88b9056e 0x1ff43df849f0c76 0x24927b6c79d10ba)))) (q (q (q (w 0xb4416786230c4a 0x3d0c2d28c1d0d2a 0x127c31d8f6d1752 0x2b2471587de9753) (w 0x18ec34c88b9056e 0x1ea44048869093e 0x3db62e98c4a9c57 0x2e609980b90239)) (q (w 0x135404c8f6f826a 0xd741648ac9028e 0x3b41ac40998f3a 0x34408a81110272) (w 0x189c3ce87d906b3 0x18ec34c881900ea 0x2d427b8c7bf093e 0x127c34c862518b2))) (q (q (w 0xcac2a74b518c76 0x28f20c9c5d10326 0x3841ad8193051e 0x75c7b88b5101c6) (w 0x169c30d86270cee 0x26460e86991df2 0x26624f863b0f3a 0x7ec0688ef30221)) (q (w 0xadc1678ac90fbe 0x28f63d4880910d2 0x189c3d483590fbd 0x38ac40f8075147a) (w 0x32921acc7c5093e 0x286251ec15902ae 0x33c47804b518b5a 0x5bc313826c98b3)))))))) (q (q (q (q (q (q (q (w 0x3296167829b1172 0x227c7b68a3d1591 0x392678c49f0c76 0x188c6434e2b8162) (w 0x312460688c301d6 0x197a075c5710b32 0x331a32fc64b052e 0x186c4534c0d8c4a)) (q (w 0x127c2b88c49114f 0x1a6428d8c0c990f 0x303624f863b183a 0x3d0c7ae8ca1198d) (w 0xbe2650c49f0c76 0x30344534ef386ca 0x112424f863b0d32 0x20642ab8812914f))) (q (q (w 0x15543dc4c0d9d9a 0x3b3660687bf0f62 0x3c061e784d50a1d 0x194411c87791395) (w 0x17162e28ab09397 0x23327b6c3cf1ec5 0x3d4c7a848cd8eee 0x313e2ed8c4e9ea3)) (q (w 0xee4245c48b09f1 0xf2c03486ca9ee3 0x4547828f0706a2 0x13dc6af8aff01a2) (w 0x23343e240698972 0x3d8c18b8e9c8797 0xbf47a185510f62 0x7bc4928ccb0f72)))) (q (q (q (w 0x189433a82d1059e 0x18ec62488c30c46 0x26fa466c7770b32 0x12e44668f0788ea) (w 0x22247a843cb8796 0x23345d887de919b 0x233412a8c4e919b 0x17f416c8e1e919b)) (q (w 0x4e47b74bb19ec6 0xebc1d1839f09ee 0x16645fd8f431762 0x19d433b86250c36) (w 0x199c35285ad1186 0x2ec646684b91892 0x17f43e587ff1d39 0x1dec4928b9f05fa))) (q (q (w 0x18ec16782d103de 0x189431188c30b32 0x16b45d88c490cee 0x12e462486670d4a) (w 0x7d40164bb1919a 0x3c1c5d84bfb8142 0x29025d8c8cd0972 0x230c31182d1059e)) (q (w 0x26fa627c5991892 0x154462784750972 0x18ec1e588cd1762 0x233618b898a8797) (w 0x1edc32c8f650f21 0x3c2c0ce43cb8796 0x27542588e628f23 0x262e34087bf0f8a))))) (q (q (q (q (w 0x2ec61e58eb510e1 0x398e56481fb1e9d 0x3d7274ec5ad17a5 0x19cc7118d5709ba) (w 0x50c5fd4f0b9122 0x3c2e1678f0a97f7 0x3c2c1678f530fbd 0x2fee1198bfa9e17)) (q (w 0x262e1e58f0b1315 0x2fea785cbef09e9 0x2c3c3b982c90126 0xebc1e38f0b0f52) (w 0x11d424d84a309f2 0x262e09e8bb11316 0x50c2d68c0105c9 0xf1c258875b0d6e))) (q (q (w 0x17a25d8c4f909ea 0x2ec4527821318c2 0x3ae432687b91dce 0x227c2c684751e22) (w 0x18ec3df87c51176 0x11d409e8f0a949f 0x262c31d86730d32 0x2a645ec87729763)) (q (w 0x50c1134a9990e2 0x1a6c2c68a9917b3 0xf0440f4a998f52 0x18ec54c847509f2) (w 0x4f452788711da6 0x262e1e5898b1762 0x4f44eac4b913a9 0x1e747314a4f8f7e)))) (q (q (q (w 0x12e462282b716a6 0x289c15582d69533 0x2d4c7a74bb197c2 0xadc0fd84b9188a) (w 0x2fec3c28ac897f7 0x2a6625c8a991226 0x12e454c8f4d0fb1 0x2d72527c2cf149e)) (q (w 0x4f45274a998cce 0x3ac2527c3cb1316 0x21e25aeca270c0a 0x1efa5fdca270c0a) (w 0x2c8c5b149d593aa 0x189432c8819089e 0x108427a84750d32 0x293c4ea84b90c76))) (q (q (w 0x2f624eac3cb1316 0x2c8e31d87690f26 0xb845d08a6711b9 0x289c5918095051e) (w 0x11d434c86270cce 0x18ec4ea84f512be 0x2376527898b0972 0x257e1e3821d0bd9)) (q (w 0x23724c5c19519c5 0x2e843bd48dd827a 0x293e589889093ab 0x1c12533c63b169d) (w 0xf2c7b54b238386 0x2a6474f4b4f91ba 0x15e46654a99944e 0x18ec2978e9f0b1a)))))) (q (q (q (q (q (w 0xc5c4084ba18cb2 0x66e6d7819b0a7a 0x25442185af1742 0x2d3c16882cf0fa2) (w 0xf2c7758849056e 0x1b2a5ecc8dd0f6e 0x67406580db02fe 0xd4457a815f1c42)) (q (w 0x3a7c6aa85eb06da 0x16bc0cd80cb8b5e 0x3d9c1c480951086 0x1a0416787d117b2) (w 0x3bac3db88450fda 0xadc1e588dd1092 0x2cf43b340db969e 0x2e840cdc213043a))) (q (q (w 0x1a6c2d380951086 0xf2c46e88490f6e 0x32a59ecb4f01b6 0xe2404a88430336) (w 0x1a0412a8b3d1ece 0x3bac3db88450fda 0x36c1e588dd1092 0x2f44087419b969e)) (q (w 0x5740618f19033a 0x1a047128e75051e 0x84c5c04b3d8fa2 0x1edc0cd87d1167a) (w 0x237406d83cb1dd6 0x66e1208e6e81b7 0x9821e5c3bf0915 0x1cb2245c1250246)))) (q (q (q (w 0x1ac57748dd80d6 0x274603589d095df 0x21a259ec08f1a11 0x80c5d84b4f96a6) (w 0x16f25d0c58b17c2 0x36a2dec6a5040e 0x145c2bc4bd189ce 0x16340ae852b0a4e)) (q (w 0x2a4c2f681a305fa 0x289a2f6c21d00e6 0x397c2174a938c0a 0x2f6643c83170c12) (w 0x2bbc1a8872d0225 0x5d42954c0180ea 0x13d423d8aec988b 0x37d43904c6189ee))) (q (q (w 0x2f6430283eb0dca 0x38125eccb5310f2 0x17e41d783a1194e 0x16642b982391926) (w 0x15f42bf8daa994f 0xd0401283049a13 0x222475a4dab868a 0x35406386ca9c4b)) (q (w 0x3ac67a58bd09cc7 0x3362444c8891c9d 0x14ce0bd8533177e 0x2efe30484230a6d) (w 0x44c1f680d500ed 0xc7c642842b021e 0x375429c4eb5885e 0x182c12182bf0a66))))) (q (q (q (q (w 0x8c12f82610c0e 0x34423d811500ee 0x3c40768199084a 0x15fc191407781de) (w 0x18241f585371cbe 0xf1c75a80770852 0x357c7128913076e 0x66464284f709ea)) (q (w 0x272c727407797a2 0x2545e880770ef6 0x6645ec8f4a80ef 0x1a2212cc8517a2) (w 0x357c2128eb11a16 0x109603b8c85169e 0x21c46858bd900d1 0x357c5e88199084a))) (q (q (w 0x1a66428077169e 0x16bc3818d550dfd 0x25b416f44259742 0x1dcc14a82370286) (w 0x1a41db83c7084a 0x32145a784f71abe 0x2f42034c07717a2 0x2d743ec43c7994e)) (q (w 0x1a43ef8295078e 0x2f42034cbd100ee 0x204a03bc7931112 0x1a41e388551226) (w 0x1f2472f4069812a 0x454213872d0046 0xd4437280d1021e 0xf1e25984b71afe)))) (q (q (q (w 0xf1a212ceb110e1 0x12e440488690796 0x1a047148bef084a 0x12e42588bd10332) (w 0x32fc29d43c780d2 0x1dc42d4425977e 0x25403484b9078e 0x1de188853c80d3)) (q (w 0x1a65e881a500d1 0x1a21e3c0f51de9 0x157c40f4069827a 0x14ce62c806888f7) (w 0x148a23dc47b10e1 0x3d0c008801705f6 0x222c65183a10036 0x18ec11c8c930bf2))) (q (q (w 0x196422787c98b32 0x2f4427384210aa2 0x3c4c42d406980d2 0x1a603485329113) (w 0xcbc02e84e90129 0x1a46c78cef074e 0x3d0a034c42117a2 0xb440a3892516aa)) (q (w 0x189433a8623183a 0x127c31d85990d2a 0x166460e82cf01b6 0x26cc49244e981b6) (w 0x25b62588bfa8a67 0xebc275858d1e7d 0x34bc0a3850d0a26 0x1f145fd85af0962))))))) (q (q (q (q (q (q (w 0x1ee43d887bf10c6 0x13a42bc8be90c76 0x272e06d849f0cb2 0x2ea25aacd571991) (w 0x33cc67440998132 0x1604289817f06a2 0xda41cd8d2f0a7a 0x2334694897b05fa)) (q (w 0x16bc6aa8c53062e 0x19c410d8b229753 0x289c54c8ba102fa 0x2de460e4a998b16) (w 0x14341d785e70b1a 0x20540a38a990962 0xd6404c85af1752 0x127c5f4863b16aa))) (q (q (w 0x30740fa8cca86b3 0x391c27e85a5070e 0x13542658ca11e86 0x3b1254cc49f0c76) (w 0xadc56481fb01a2 0x17b418c8769044e 0x1fc428683af12f6 0x51c42a879310a2)) (q (w 0x1f4c24f863b1532 0x15e45f483591026 0x272c06d865909d2 0x12c40a3813286b3) (w 0x2fe45838bfb012e 0x1ddc3d887c509e6 0x99c1714097893e 0x2d8c17e81390a52)))) (q (q (q (w 0x30c1678ef9119a 0x2aec0a48f3c9397 0x25c4e5881f1d3e 0x169c04c80e1023a) (w 0x15e431d8a670b4a 0x19d433b88a50cb2 0x22e41678c1d0b1a 0x2fa406d8359093e)) (q (w 0x3b458c409789d2 0x1d453380c30222 0x186c04b87b91026 0x36c24f82cf1172) (w 0x514286409786b2 0x5fc0158df68133 0x25ec4ae81a30776 0xc5c6948075119a))) (q (q (w 0x1cac6cf81a286b3 0x301c57a86ff03c6 0x355474f85eb06da 0x368412f44e98b5e) (w 0xb5c35386070c06 0x3b1415c86ed0e06 0xa324e5c0d1108e 0x1ea43d74a9981f6)) (q (w 0x3c418f842e9577 0x2c8e1f68d36863f 0x2d5618b8d291bc1 0x8925bccb150ff9) (w 0x33c466442258bb6 0x2ea60bd8d489743 0x3da25e8c53d01da 0x166411c8c931956))))) (q (q (q (q (w 0x355c7494bd98ae6 0x2a6a5f7c069109e 0x2efc408831717a2 0xa545f785af16ba) (w 0x2f460348bd91092 0x2f445ecc5591021 0x2e8455d4bd180d2 0x1e743d74abb97a2)) (q (w 0xeec03683449743 0x60437186ff0d82 0x180c2c086a70406 0x3aac6aa8d2f0a7a) (w 0x2de45d085af0736 0x66418b8d291576 0x1eba55dcbd1044a 0x25c5e88abb0f0a))) (q (q (w 0x25c5e8822518b2 0xd143738d34844b 0x34e426183bb0e66 0x2a6c30483eb0a76) (w 0x16cc2d883171106 0x2a6c50c82f10afe 0x2c344e942f1862e 0x130e37186e90d82)) (q (w 0x89442187930f5d 0x271a04bc09700d2 0x65454c4225846e 0x1cce04a80968dcf) (w 0x1e3c04b8ea10129 0x299a034c0db00d2 0x1a4399849f059e 0x271e186852a81b7)))) (q (q (q (w 0x1954124828f1805 0x36c07180c3117a 0x2c1a06dc0970e66 0x169c3cc8ed70326) (w 0x19d407080e30b4a 0x22e4533869b0c36 0x1ccc06d8785059e 0x1a424f80970a2e)) (q (w 0x36e0bb89c6812f 0x127c04b8ca50e65 0x1be2034c63b00d2 0xe9c2ea40978d8e) (w 0x110410785470327 0x1ad435b86251db2 0x253c0eb47338ca2 0x19e433d8b7d0a92))) (q (q (w 0x170455b8db10c46 0x21742af8814917b 0x195c3cb8551117a 0xb9415b8b20929f) (w 0x1dac26781491a5a 0x20541e083c5108a 0x21745798d090426 0x20dc4348851129e)) (q (w 0x1dac2b388bc8ed7 0x34241e088148ed7 0xa440d8494f90ba 0x195c3cb876a938f) (w 0x1dae41b886910a2 0x26b24e9c29711dd 0x1dac4304a678c66 0x20da3b5c85114ce)))))) (q (q (q (q (q (w 0x29441414a9981fe 0x16042bf88150ab2 0x179a528c76b1532 0x3a442e8a998782) (w 0x21a42bf857d102a 0x195c2a889529577 0x31e45e449539576 0x184c30b86b1086e)) (q (w 0x111c26788ef0cc6 0x155454c48ef8cae 0x269c28e8d169533 0x21124d3c9f51542) (w 0x294443088ef12a6 0x38d2477c869106e 0x21a45848865091a 0xef44134953906e))) (q (q (w 0x2054076844300ea 0x14dc1888d47086e 0x1f543dd86250ab6 0xa3c14a8a3710c2) (w 0x195c2c0857f052e 0x10da1dec845099e 0xef2528c3f10886 0x21a441b88ef12a6)) (q (w 0x331421d43bd8ed6 0xd741d489268ed7 0x249e076811091df 0x3cca4a9c6310cbd) (w 0x111c4a94aa181fe 0x2b4e2e18ad29577 0x1ce2579c617086d 0xd3426082d70e12)))) (q (q (q (w 0x6fe1a781bf0382 0x2d3a0e0c3310881 0x15fc2c186a7037e 0x6fe1de84e70d42) (w 0x197a1a6cf430829 0x121c413434f8c66 0x1ce632b8af88b07 0x214257ccafb106d)) (q (w 0x27060c589c10ab2 0x2c1e2c0857f19ad 0x205407f89c11a91 0x2c360688b629383) (w 0x1a845a7897b09da 0xfc42284b7d8aca 0xc4421c84411743 0x20544e087bb16fa))) (q (q (w 0x19645a784b101fe 0x1f5442286a10cae 0xef441b81bf15f2 0x270614b8286877b) (w 0x12c4222858309e9 0x18b409e8441087a 0x218432b80ff1382 0x258429f88508b07)) (q (w 0x15fc14b828302f6 0x101229fc3110b02 0x3fc29f4581921e 0x371a29fc8610b06) (w 0xef429f45838962 0xef641b81bf108a 0x3c9229fc3710b29 0x2e7a487cbbd071a))))) (q (q (q (q (w 0x2be61718abd058e 0xd5c1ae8c4907c1 0x142c0a285070cea 0x2e941a24b4f8932) (w 0x31244154b7d8226 0x237a5d2c80d0abe 0x1b46ff4bd1852a 0x43c08a825d0086)) (q (w 0x4d403a892697df 0x1d943d780910f6a 0x75c0a38bef0276 0x11cc15b82ad03ee) (w 0x34434c8695101e 0x1fa43e7863b07e6 0x126433a878d1042 0x126432c8d2a924f))) (q (q (w 0x22e40a3892700d2 0x4a2493c4990cea 0x1b43f3826103c2 0x34461881150086) (w 0x30e415b8ac903f6 0x209c40688b90f9a 0x1eca094c7e50f12 0x3fc6d1844114ee)) (q (w 0xebc08d82330cae 0x4e409d850d0ec6 0x45c3c48ba50252 0xfdc4748443101a) (w 0x2d3c24c8675124e 0xa341068bec8253 0x249e0a28d2a83c3 0x29de0ac815b0c5d)))) (q (q (q (w 0x75a5d2c05f0519 0x8cc7654b6796ce 0x3d0465e4bed8122 0x2fb41f086b90a5a) (w 0x4d422080590662 0xd5c1ae811b01fe 0x143447483f70cae 0x29da296c4c70932)) (q (w 0x195c33a852d0c72 0x1f3a296c14707ee 0x3712474c7cd0256 0x13247114c038c22) (w 0x1d8c038880c9873 0x1a4095873c990b 0x18e42488698994b 0x1fa43c6811500c6))) (q (q (w 0x329e45c87cf01a2 0x12641fe84cb1a55 0x4a626581289957 0x14b414b883d1956) (w 0x1ed409d8ca69957 0x39740df86750932 0x1e346558acf0eca 0x2032296c1470a5a)) (q (w 0x1d8c78b8ab91546 0x20944188acf17aa 0x4ac2738789105a 0x1dbc741886c9573) (w 0x21d45678bd505ce 0x3ab43d0881b10ae 0x27947434ca79572 0x14341f08bed1957))))))))) (q (q (q (q (q (q (q (q (w 0x15744368bfb0962 0x215c43a881b1892 0xd7465382970f42 0xb240a38c3906ae) (w 0x25409588c70d32 0x14b433a84991172 0x1e8472e87c087c3 0x387c72e87b28933)) (q (w 0x192c14b88b50892 0x4ac0a383e10932 0x14b409581290a5a 0x3c6c03487da8253) (w 0x16647b643e18f9a 0x8544e5449994e6 0x3442ad8e210196 0x20b414b8ab88197))) (q (q (w 0x22d653a80cb0a5b 0x355c41884991056 0x1f943408f350712 0xf8472e87b3104e) (w 0x126604a882509ce 0xe246ab88b51061 0x1a5441585a519ba 0xf8441284991892)) (q (w 0x4a434084e7012a 0x1ecc41387e50c72 0xa3c56f44999cba 0x14341d18caa916b) (w 0x21b443a8bfb0962 0x112440d8ecd10ae 0x1a547ae8d571a0e 0x1264034849f1892)))) (q (q (q (w 0x4a431c88b5012a 0x3b942bc44999cba 0x13ac14b82d91e86 0x2b243488a97124a) (w 0x186c72e812905a2 0x22d431386230c26 0x1dba275c625093e 0x21b411382e51d06)) (q (w 0x230c42b88751036 0x1a424f84eb114e 0x22d404a86730c26 0x156c55184e889d7) (w 0x8cc416882b0ec6 0xb9414b82131d9e 0x209c3f2868105c6 0x14b2274ce5d0f66))) (q (q (w 0x12fc065452d8ce6 0x1a044158a75144e 0x1ecc41288270fca 0x32e45a83e11cba) (w 0x13a417e86931c2d 0x32c40680d1119a 0x20c4412852d0ab6 0x2541f084eb0f66)) (q (w 0x199c72e84e7116a 0x32e24c86770ce6 0x1e240348f150f41 0x126645f82e087c3) (w 0x32e1f081470195 0x195c0588a6b0ea5 0x258c14282830c36 0x5cc1708ecf047e))))) (q (q (q (q (w 0x2d2c01c8249059e 0x39cc1478acf168a 0x1a045ac823f8d02 0x39463343e18196) (w 0x13a61f884431b7e 0x13ae00c878d0f12 0x1d8a296c4cd1cf5 0x4e409d80ed1e66)) (q (w 0x3cd406881150222 0xf442f687628d27 0x39ec286882b075e 0x1ecc2b286590c72) (w 0x22e609c895a916b 0x209245ac4cd1169 0x3b140768b3f16ce 0x3440fd860b0222))) (q (q (w 0xadc1688ac91be6 0x1a5447a869b0cee 0x22e445a8cdd0b4a 0x20342b280750d26) (w 0x1ecc3f286390252 0x20b2349c6570f9a 0x6fc41086931b12 0x18e406583e109d6)) (q (w 0x2e0c2668ca08d27 0x20f41f884431b7e 0x29446b78c9e916b 0x110c6df8ca1099a) (w 0x1d92463c65707e2 0x20ec1d783d10bda 0x45409c8e7b0a1a 0x18e4407856500ea)))) (q (q (q (w 0x34426a87b5093e 0x231c78a88b50f9e 0x189429948b58252 0x169434a8c1d0c46) (w 0x231c45a8f4316fe 0x13ac31c8693093e 0xf86065812907c2 0x2b2446f80ed1861)) (q (w 0x1f3c72e8139052a 0x19dc24c4533834a 0x13ac46385330d32 0xa540658129034a) (w 0x69631d849f07c2 0x4e45678c850229 0x1f3406882951cba 0x3e414344998f12))) (q (q (w 0x195c24c824918ca 0xf8414a81a51042 0x237c56440cb8196 0x3fc47d41a5852a) (w 0x17f21f0c2950f5e 0x1e343d74499874e 0xf861f080cb0256 0x30c06c8b450f9d)) (q (w 0x18f411f44eb8256 0x14ce065812b07c2 0xb6616c8b8f0465 0x13ac08a8075101d) (w 0x32c09583e10f6a 0x122e24589488d27 0xbf43068b111565 0xb9415b88ed04ba)))))) (q (q (q (q (q (w 0x122c0ae863905b2 0x4ec3b281390f1a 0x4ec3b28acf0256 0x14cc3e784eb0f1a) (w 0x122e34980cb0256 0x18bc74f85171069 0x9dc016868f0426 0x24c4938bcb04fa)) (q (w 0x2b3c1e884d51e66 0x4e41fe813b0eca 0x169c31c86590d26 0x21042cc883b0f1a) (w 0x16342d28b7f1aae 0x32c09581290916 0x2b3c09d8764805b 0x1a4c016883d052e))) (q (q (w 0xb6065812b0f1a 0x9de18885ad14fd 0xa1213ec6b91db1 0x34c776448b92c6) (w 0xb455d876f0196 0x83c2fe857889ab 0x2b2476c8b671996 0x23d434a82c905a2)) (q (w 0x18e42d2869b05b2 0x144426684330fde 0x52432b83e10a1a 0x2b3c14781291406) (w 0xb455d87a109aa 0xb645508e9885b3 0xb455d84d50292 0x135648c81a085b3)))) (q (q (q (w 0x2aec1f082d90f81 0x134428642d9805a 0x1a64312828089d7 0x55c79545338cae) (w 0xa02347c5170a9e 0xbf40ae803f196a 0x1a3c2bc88ed04c2 0xadc16482d10116)) (q (w 0xe841ce80810a66 0x195c296850d07a2 0x34c1fe80831576 0x4ac1f08639047e) (w 0xb426683530196 0x26ac51c87b08117 0x22a299c1150a5b 0xbf4500408b828e))) (q (q (w 0x1a4e34d82b71bd6 0x16946a0813b0a65 0x278235cc0d30d26 0xbec11382b70d22) (w 0x5c00d801105f2 0x52434985a506ca 0x195c094808b0d72 0xf8431c80d3005a)) (q (w 0x784564408b8196 0x3fc09883ff087e 0x22c3bd84d1028e 0x8fc01686570252) (w 0x32c09583e10c72 0x4ec799875c8117 0x1d408a814701fe 0xb43d58c570f96))))) (q (q (q (q (w 0x18e411f808b01a6 0x89e065812b07c2 0x4440d080490da9 0x3ccc76b423f8426) (w 0xb9411f8a3900ea 0x18341f4825d056e 0x25240b08c25080a 0x1b7415f8162847f)) (q (w 0x18341f3872104ba 0x1024202830105fe 0x1ec43d683891292 0x3fc11f43ff89e6) (w 0xb40df812907fe 0x22c06984a108ea 0x89c065812b07c2 0x2fa42e28be2805b))) (q (q (w 0x524299408b98fe 0x22c01681298272 0xb641f083fd01a6 0x4ac66e402d8196) (w 0x5c198408b96fe 0x133463540cb873a 0x89e3088898837f 0x2bca11fc4c7169d)) (q (w 0x16d435542d98c22 0x15546ce43e18976 0x128621a833287ff 0x171608080f905e9) (w 0x43a349c5910d9d 0x2ba2010c1130042 0x6ca35cc64f099e 0x1ebe0b885290066)))) (q (q (q (w 0x17e705805f1b31 0x3d0c44cc49d0829 0x231e31f8ed7116b 0x23b630c862d18e9) (w 0x23ee0bb8a8713ad 0x10140218025122d 0x249608781150812 0x2fea2f6c3c50bd9)) (q (w 0x19ac6a249278972 0x258e2468b290d12 0x272e50c8af1085d 0x192c142854318b9) (w 0x27864fa82930492 0x28061f584bd10f1 0x29ae08980ed04e9 0x247a53ac1471c91))) (q (q (w 0x1a4411491f8066 0x56c2a64a7f8256 0x1a44744a8782ae 0x31543624a978f9e) (w 0x1b162b886330a52 0x92a550c5991691 0x92e0ad8157002a 0x2a8e1f584550851)) (q (w 0x36aa1b5c36f06d5 0x19942604ab38bca 0x2ae633c8f548ccb 0x2b3e0ad81551b91) (w 0x2b7e5de83150681 0x55431c85990a55 0xfa42024ae982b6 0xd12066c0cd15e3))))))) (q (q (q (q (q (q (w 0x12c421b4af38ab2 0xcc45284b1189e2 0x2d3e1ce83309693 0x10125acc5af1b4d) (w 0x55450249919322 0x14942d58a0582b6 0x2e0e07f8cbc96cf 0x14aa5c7c15702b2)) (q (w 0x153c2d6863f1626 0xc5c17e87930caa 0x1cdc4ac878b0622 0x56c0ab8155052a) (w 0x157c002873d0782 0x6400788030f1a 0x249c3d44b13802a 0x646718a6d0eaa))) (q (q (w 0x55c00a800f02b2 0x2c4a5decb8f0f1a 0x2c4e5c78bbd052e 0x56c0aa81c716cd) (w 0x4245428b5a96cf 0x25c10f4a858186 0x10dc5e486b6812f 0x16347a1852a977b)) (q (w 0x2ae25e5c5e70b9a 0x2f2a55cc35d06ae 0x18fc0ad81550b5a 0xbfc2c7887c9797) (w 0x2fb603a873690fb 0x387a589cb130f09 0x295a60ec655051e 0x10dc5a78c49828e)))) (q (q (q (w 0x31963258f5e98ab 0x2d8a633c3770a15 0x3d0c3cc8d070272 0x110c24f8d4d047e) (w 0x1cdc13980c301ce 0x5540ac8cad1476 0x1a04589878f039a 0x200c65287530c7a)) (q (w 0x5400c800f18ca 0xadc0698990847f 0x8fc3d287890926 0x31fe2a88b6698d7) (w 0x1e2c09c83af1bf1 0x15ac3cc873716c6 0x105406182fd16ce 0x1e9434484750832))) (q (q (w 0x2c4c3c78443056e 0x64007823f18fe 0x29dc33385db002a 0x31ac1f886430ca6) (w 0x327e24b850a990b 0x131c5a44ca1898e 0x133c62a4b4986ba 0x74c30d8b490cfe)) (q (w 0xfc4589878f0886 0x321432b8a77002a 0x8fc635864307e2 0x1d5418b8b5883a7) (w 0x55c45587a9183a 0x2c4c3c7868908ea 0x56414782710822 0x56c0aa852b0f32))))) (q (q (q (q (w 0x1e3415b86870b1a 0x190c63f87a503a6 0x54007823f0bb6 0x29b43d44b498032) (w 0x5641478b490cd2 0x2d2611f87a502ae 0x2c1260ec64118fd 0x140aa873d0c86)) (q (w 0x640078c651006 0x1439e8b49002a 0x3194401823f183a 0x176c00a8019001e) (w 0x543278bbc9693 0x2ef61f8844309a2 0xbf41d7878b0f31 0x104c295850918d7))) (q (q (w 0x2ef43d489410b1a 0x9cc073844316ce 0x1e940ad815502b2 0x542688139183a) (w 0x1e3c320800f0032 0x2d243a981d31626 0x6400a85db047e 0x31ac20a4509801e)) (q (w 0x110c32183f11bf2 0x142423a84930e7a 0x1d4c589878f0272 0x8fc60e87a51692) (w 0x5400c800f0bb6 0x14265b18784847f 0x34c13986430e79 0x3c0ac80190186)))) (q (q (q (w 0x39a5b3c155002a 0x644ea826b0c86 0x9ae12a8155001e 0xa6c39b823f0a11) (w 0x1d4c0e98b6704d6 0x5400c800f1692 0x8fe249899083a7 0x1e4c30886f3150d)) (q (w 0x176c2a8855318fe 0x200c0e6815b02ae 0x5400c800f18ca 0x355410182ee84d7) (w 0x177c0d0834315aa 0x1cdc3c580750bca 0x1e5c0e685db036a 0x14ac3cc82fd0b1e))) (q (q (w 0x16340ad81550c7e 0x9ac3d480050e7a 0x31944018ca50f4a 0x73600a8019001e) (w 0x15e418b829516b1 0x2b3c3cc81cd0eaa 0x55c2ed86870b1a 0x1cf43d287a90cd2)) (q (w 0x200c652826b000a 0x5400c800f18ca 0x1e940e9877d0586 0x3c6328803194a) (w 0x28620e6c0150032 0x3b41ac897b0bc6 0xc5c51e8cd90e6e 0x1dfc0ab81590aa6)))))) (q (q (q (q (q (w 0x6400a8c651006 0x2f2a135c1cd001e 0xd92177c63f1572 0x32421b2c49d092e) (w 0x18fc63f4509828e 0x102c3338a768c23 0x134c2878689081e 0xb0c284847506ca)) (q (w 0x3c0a38ca50f4a 0x3cea1b2c019002a 0x102e0ad8157073a 0x102c19782ef0a9d) (w 0x1e4c3268365075e 0xff4308879904d6 0x1e3c0ad81570bb6 0x10840e9877d1626))) (q (q (w 0x3c6328803194a 0x74e0e680150032 0x142a98a3d1da9 0x73435081d30f12) (w 0x3c00a8c651006 0x193c62a41cd8032 0x2e0c3a941d3899e 0x540ac8157039a)) (q (w 0x10da0e6c00f0032 0xa02135c649088e 0x734177c2f905ee 0x12c4489879886cb) (w 0x73417c82f70882 0x92431e8d308817 0x123e247887c8c23 0x1992379cbdf1195)))) (q (q (q (w 0x1b223bfc3bb0766 0x1cea3cbc0c901ae 0x1144588473b839a 0x275627383fd0802) (w 0x1c346e087150649 0xac29583050b1a 0x40c1b78ec302ba 0xff4205863f09e2)) (q (w 0x2c6422884b10efa 0x3b4025843d0882 0xbdc17a873505f6 0x1d40e6842105f2) (w 0xc963cc83c109ce 0x3fc23a8bdb0881 0x275439e863f150a 0x2b9419281110226))) (q (q (w 0xbe417b83c112b2 0x1e6403a8657039a 0x27562218a78864b 0x30c4ea80d30e79) (w 0x3b42688440947b 0xc946b48a3d0222 0x15ac3cc873700ea 0xbdc17a85510ad2)) (q (w 0xd541b0835b05f2 0xc962978657039a 0x15342a4820f0bad 0xbec2ed8325147b) (w 0x1a840e6835b05ee 0x1cbc52a43258cae 0x195c0e682f905ee 0x29de19287550b5e))))) (q (q (q (q (w 0x29de53b802d0e7d 0xbbe0e6865705dd 0x1bb4576821b1159 0x352438187090e6e) (w 0xbac39a80ff1762 0xaac513866f0b5e 0x162c513817b0406 0x29dc6b482ef0962)) (q (w 0xd541ad83610aa6 0xaae1928755039a 0x370a381cf570e6d 0x1d542ab858b02f6) (w 0xaac3f78297064a 0x7341b0835506b6 0xaac3f786570e06 0x7341b0835506b6))) (q (q (w 0xbe417b86570e5e 0x15a451e42ab839a 0x1c0e2218414864b 0x34ea397ce6b0e6d) (w 0x2fb408848ad83be 0x3b40c580d90f32 0x16b43aa84410a9e 0xa2c56a88f10962)) (q (w 0xbdc17d802d0e7e 0x195c15581cd05f2 0x97251ecafb0efa 0x10142db89a1115a) (w 0x21fc35589b90ce2 0x36417784b10d52 0x2bec3be82eb0e6a 0x28f46b488e707c2)))) (q (q (q (w 0x7341b0835506b6 0x4f420542ef8556 0x1cfc6a68d6901fe 0xd6c17a84b10516) (w 0xbbc39e835506c2 0xd940e682ab0cae 0x138c68c42ab8cae 0xd96267826a85df)) (q (w 0xa0415584e30e81 0x193c0e682f905ee 0xa1a140c2ab0e82 0x191414b8e230c4e) (w 0xb9c0f482e28557 0x1cbc3aa41e98d6e 0x73417a85550ac6 0x18dc2b7440b8e76))) (q (q (w 0x15d448e456f853e 0x21fe0ea873e8e5f 0xbec49387411a62 0xbe42b787550c6e) (w 0xd6c1408b7f0e76 0x9240e6836106aa 0x35a4224814a8adf 0x2dfc0b3873d0ade)) (q (w 0xd841aa835b0502 0x102c31b8255039a 0x59e22488d28297 0xc922b7ca9f0d1d) (w 0x176c43f86470c22 0x1cec17c82f705f6 0xd541ad81671ad2 0x1d52308c1cd06c2)))))))) (q (q (q (q (q (q (w 0x35a41e086111822 0xa045bf807502ce 0x7341b0835506b6 0x52c39b840b0e76) (w 0x2dfc0a6873a82cf 0xd841aa835b0502 0x73c1da4611839a 0x92426b8c16839f)) (q (w 0xed4073899e876b 0x18446b481cf0cfe 0x22c0a587370eaa 0xd541b0828102ce) (w 0x924317829306b6 0xbec0e682f90c96 0x59e4f0814b8c6e 0x73e1e08c050bcd))) (q (q (w 0x73c6b481670649 0x176c325814b17e2 0x102c17b82f505f6 0xd6c1aa83610e76) (w 0x28443be414b839a 0x2dfc095873f0296 0xd841aa835b0502 0x79c5484167839a)) (q (w 0x176c340872e839f 0x7341aa82f505f6 0x79e0b3873d0c6a 0x249c6b48449198d) (w 0x1d547ab86450e82 0xbd40f3873f012a 0xd6c1408b7f05f2 0x1cec0e6836106aa)))) (q (q (q (w 0x79e0b3873d0296 0x11240a580e503d5 0xbd417c81670e7a 0x5343aa41eb839a) (w 0x1a0448e814d8ad2 0x18d417a82fb0bb6 0xa045bf81eb1ad2 0x1cf40f387370e76)) (q (w 0xd841ad835502ce 0x5346744167839a 0x7ac6b481670e7e 0xbec0a581e70e6e) (w 0xd6c1408b7f05ea 0x1cec0e6836106aa 0xbd42278dec8297 0x157c002873d05f2))) (q (q (w 0xd6c1408b7f194a 0x200c0e6836106aa 0x27720a6c73b0296 0x11d40b3c2c301a2) (w 0x9540f5cf5b03cf 0x1439e82f905ea 0x2dfc652873f0abe 0xd841aa835b0502)) (q (w 0x1cec0a58803039a 0x5ec1488282864b 0x2efc54d853d01da 0x157c18b85af144e) (w 0x329439f86690e76 0xa045bf814b1006 0x7341b0835506b6 0x102e7358754876b))))) (q (q (q (q (w 0xed60e682f5076a 0x1cdc0e682f50815 0x157c73782f08817 0xd541ad828116fe) (w 0x52c40181cd06c2 0x92414887410e76 0xc943be83b50816 0x5360a684e70e6e)) (q (w 0x3b45ce8c8b0039 0x1cec0e689ff051e 0xbc40f5877c85e3 0x1439e82f905ea) (w 0x2dfc652873f0abe 0xd841aa835b0502 0x1cec0a58803039a 0x1d540bd8ab483d7))) (q (q (w 0xa3c0768aa50506 0x157c06180e50222 0x53403a81eb0e82 0xd541ad828116fe) (w 0x52c40181cd06c2 0xadc59a414d8e76 0x11d40f389010efa 0xbe417a814d083a)) (q (w 0x1cec2af80050e7a 0x329439f81eb0e82 0xa045bf814b1006 0x7341b0835506b6) (w 0xfac1538428829b 0x1cf431f814c83cf 0xa045bf855f000a 0x7341b0835506b6)))) (q (q (q (w 0x52e39d814b1006 0x31e20a6c4cd18f1 0x181421641eb898e 0xbc62b1886c8503) (w 0xc961488189035d 0xed63ed80d91059 0x102e42985b514a9 0x1bdc6a282c50d0d)) (q (w 0x18461ed8dac8ad3 0xb1410c8e270d0d 0x27fc02d8a6c8433 0x2d52323c249051e) (w 0xf1a347c06d00ca 0x98c325827513ee 0x98e43a826504d2 0xee4397c48909f1))) (q (q (w 0x21fe1938ad28e77 0x23543c08ac30e81 0x18d43ef826312ce 0x197a131c83110ea) (w 0x982456c4490c6a 0x574469c0d10586 0x1d40688de292cf 0x213c3e2881f1343)) (q (w 0x2afa4f0c875115a 0x213a51ec64b052e 0x1e1c4f04a779342 0x3f43a0478790ea) (w 0x1e1c13149e181ee 0x5c43a042639062 0xa1c12781d68f0f 0x145c6be87c4950b)))))) (q (q (q (q (q (w 0x207c2a888890aca 0x3d0c44c8b0e9523 0x18fc1f884cd098e 0x2a443c387c49133) (w 0x32f23c3c81f0aca 0x2a4607c82510316 0x2d8c09c8e3b0345 0x1e1c40f807502ba)) (q (w 0x38413382690f8a 0x98c061883102de 0x2ae616187de84d3 0xa1a569c03901c9) (w 0x4f45b187c5052a 0x2b4c058802d109e 0x9841208ab910ee 0x9a43ef865704be))) (q (q (w 0x9a6061881f02ba 0x143c24b849d0195 0xe947a14ab98a16 0xfc45d7843d08c2) (w 0x21fc7a14ad38ca6 0x2b4c05d862f08ca 0x222423d87870ca6 0xf431f83f10f52)) (q (w 0x244c438447b8a32 0x106c01e89e08a33 0x20c431f826907e2 0x176c5b785fa93c3) (w 0xe9c1d584389623 0x1dcc1e98b109627 0xd045b684f087a7 0x2346a8809e9693)))) (q (q (q (w 0x71411582111ae2 0x2c4c5c985d908c2 0xebc1e088711622 0x207c5b287731692) (w 0x11d429082fd18ea 0x2b4c1318a5b08f6 0x106c20c803d13c2 0x20c431f826907e2)) (q (w 0x195c4f9409f8f52 0x278404f884f1132 0x184491409f9062 0xd0c0e2822b0422) (w 0x1102108c31111e6 0x846108822b8cae 0x19403680a70d85 0xcb439083430e82))) (q (q (w 0x228c22084530622 0x21c458882110ca6 0x25345da8f71075e 0x21a409e848d09f2) (w 0x21dc5b287731012 0x29c6b54211909e 0x1b41d883b908a6 0xd045c9874100ca)) (q (w 0xc44193832d0686 0x202443486530882 0x84223dc03d05fa 0xc1c290803d05fa) (w 0xfc440f809f0886 0x89c220403d9062 0x148417e83430622 0xfc440f809f081a))))) (q (q (w 0xc8a01ec03d1062 0x2e4c0fd818108a6 0x16b41d388f30a7a 0xee4438823b0bf6) (w 0xd041d783b10782 0x21a432b84410622 0x1f1442d82fd1012 0x148401e807500ca)) (w 0x11ec17e8b650ee6 0x27c221884f060e 0xf641883f1103e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(4,136349576364152),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(16,2147663877),(22,2072801),(30,42207694934909490626507699751459029076),(40,74357498236005668575584393),(47,140203907670151),(51,3837251556495415623687),(52,139102516093015),(59,896276805966422054),(64,11275468937),(65,14228553877),(69,9335034403677772824780),(74,139103724535895),(75,32038674262801896899411984),(76,1013431976714698897),(78,66800826099900788803485832),(79,9371918885172538228820),(86,1751951388109856789),(91,10773137257317103992836),(92,8191336255711127724174),(95,117661972979867),(101,1035947775090065607),(102,50583239565331),(109,9003074081741430235269),(111,15089819494550180372486),(116,140204444623032),(117,9335174031760841998504),(131,31435650401713008532832279),(134,12095970222088),(147,418874901613846560),(148,123706333732884),(149,16979255381),(151,2069045966237253913933491984211972),(165,80273342496881),(166,74357239914028594649227399),(167,130857454854319),(168,9261364524271848161428),(169,117110136447109),(177,1315075283132653572),(178,1315079681447600132),(179,8389361717),(188,810742502202318980),(193,1324114368627269638),(198,609136625549358420478513152135),(201,1080995317645107374),(203,1035923583082487942),(205,140200080990231),(210,1139514620916285590),(211,563012082338439200),(218,1144046262251012265),(223,8302007728900203085969),(224,609136020754357694537386868870),(225,1806001728584532012),(229,123709958054101),(230,1335409),(231,1099002567047127213),(232,103915861745684),(233,77077507516135194125549702),(234,68727060832329),(235,102266259734690),(240,9076811516238995251350),(243,563009333156831302),(244,9408970003156481360032),(245,74357239927539943622721671),(247,76473561187227782035701928),(268,37783433336910249849921544),(272,33853833920188962826453008),(274,103366442426513),(277,999917328870719638),(281,102266460979345),(287,68725181480980),(291,139104395952309),(293,1108013067185864867),(300,8191282202070238806160),(305,1144005023518097492),(308,9371914354084046422100),(309,9187491980683735875782),(314,135252279730326),(315,5030646720749089049756153724919879),(318,1130516766235164815),(320,67625804152854),(321,12349390998),(325,69827377741886),(332,74357830281905344559308966),(339,68726725271643),(341,140204444467350),(344,9076897086833086128283),(345,563017031214342189),(361,1139514621721690274),(362,563017029469773901),(364,1103503968993730758),(366,6376087637),(373,80273342496835),(375,140204511797463),(376,9150665990448251215913),(378,887298196832829572),(379,896305396087570564),(380,950348591616016516),(381,124804368744580),(385,1459208065542299652),(386,1459212463857246212),(391,116561924366468),(399,56631157776391),(400,12027664488512367419398),(402,6678514081137014407303),(407,117661570228358),(408,126457663250566),(409,126458200121478),(422,73752592545788292178264270),(423,2040024),(424,15053020595190753755202),(426,923326993851793540),(428,2292169807873860083891250426937385),(429,932334193106534532),(431,752161617890566214),(432,986377388634980484),(433,563003286044237904),(434,9408960997608574828742),(437,468425493705203782),(442,116562259910788),(458,38387453479846891496267846),(460,631419546256495266526410383522),(461,572019280922140745),(470,9372026984761560137878),(474,1117009267901005845),(478,876630),(483,139648111247486),(485,62128917159968),(486,2271892347914856037619194541916176),(489,628946386519318117211578548240),(495,2150173129678439523142843855552528),(496,572019281593229374),(503,14351972260597132320786),(509,981902380739747986),(511,4169428079254102941764),(517,4686036006805034360880),(521,4949492319302013511410096564224164),(523,990910679573102740),(527,71334740735372763992096820),(530,498194322785074921205992951625526486351942),(540,999917878962077846),(543,14631198875),(556,68726724984891),(557,53332421533776),(559,572007736318550042),(566,9408956502255955804280),(567,619043772641100323060790558907),(568,139105066508434),(581,1107988874775642287),(583,563012081533165641),(584,5131917620024129192405389661077510),(588,8892393607403165769904),(592,1035947224662728838),(595,1008928926910283980),(596,138553499295956),(599,1747458235386396716),(609,10883907802547464847366),(610,311992929939422362203222278210),(618,144297005627674727207321776929830883885060),(628,9335065929424987127954),(629,1013430876867526816),(633,981897982156013608),(644,140202833838288),(650,26106183779),(652,76775644550191218850078752),(659,129757942939812),(662,11275468809),(665,92368640671764),(671,1639371844329447468),(692,67959316887795806112162140191086559278),(695,609136322100238263971898319020),(701,8892402629996791070865),(704,414377898989232148),(705,118761685827679),(706,990910679573217413),(707,554003234286264358),(708,68727664902241),(709,4685981958661636603942),(713,539028372989374371601827059867854607695913),(714,1639371844329504812),(715,1639378441399271468),(720,9335151512112028041378),(725,1135039063399170220),(734,906210496653181138927253831743),(735,13503584177088541343790),(738,968382232652865668),(746,1080995317645164718),(747,1144046262788145326),(758,5030641768986533322563523380060177),(776,1085491220020134033),(783,14161477798),(803,17114243207),(815,16712106200),(817,136904768684216),(818,262472306053458114634320543810),(831,1144052860663316666),(839,257522661627167865631523799049),(841,20771479616315401206964439781539463174),(845,139104060407996),(847,46733271146546),(854,1432214508881559613),(859,17114710238),(860,140204712927447),(861,631424986976148929156377477270),(862,2804229396311381688324),(863,1751936540138848260),(864,1769950938648330244),(865,1787965337157812228),(866,75264524619575474135564420),(867,1751958533056086060),(868,1823994134176776196),(869,1842008532686258180),(870,7748447747163028619411),(871,163426221028544491710826299398),(872,3186967),(873,3252503),(874,3173137230899041058820),(875,3350807),(877,3219749),(878,3252517),(880,3350821),(882,3252519),(883,135255433822343),(885,3350823),(886,1769972931565568044),(887,1787960941393371154),(888,1783483730447679532),(889,153825244208539188248218461430575914139692),(890,1819512527466643500),(891,1842030525603495980),(894,14352044320389790793794),(895,14499618272979467206722),(896,14794766178158820032578),(897,73752777022235678772707524),(900,3350847),(901,4612235519711716900941),(903,3252549),(904,3318085),(906,3187015),(908,3252551),(910,14942340130748496445506),(911,32040297801484556246286402),(912,14610298737421724516418),(913,27381252195),(914,3837206520499544596488),(915,3318111),(916,1010196855158174857030877593632),(918,1842020080779714564),(919,563003285104599072),(921,1148549861274738838),(922,80273342496875),(923,756685010740740136),(924,14429913266),(925,563003284903239712),(926,954843394345042004),(927,1134987379439861884),(928,1143994578694602878),(934,1080944183911415920),(937,963850593599782998),(938,1035908187637710950),(939,1008886589873487968),(940,127005942448278),(943,1384583),(949,9076798002144061358230),(950,68726724976693),(954,954875284410507429),(956,9408979023553701060770),(958,810728206269186100),(959,2292174757518692216020673917165634),(960,136901815607429),(961,626473226745121343223218208820),(963,76774722388654859022704745),(965,468418346611146793),(968,727940178934465571109608914953),(970,1139538264241643693),(971,1824004582758588422),(972,80273342496840),(973,121504558719036),(975,1148557008704086178),(977,9335047913926496256052),(979,4021858626415561875526),(983,73753035303652865040760965),(990,20771378196846996932004104412875571244),(996,9335137996365075488937),(1003,32038674249289998237212676),(1009,73752813807623138194727004),(1011,2150098844208105591415719610859524),(1013,2150098844208105591415721020260358),(1015,1117012568181407864),(1017,1044962122311188646),(1018,1107989424330055842),(1019,119989097659022580941733892),(1020,70126220694607953212260484),(1021,1085498367651094733),(1023,1035926876180766772),(1025,1116972980930379896),(1027,51683154124822),(1029,8855473082259450224692),(1035,468430992672546863),(1044,563017030140862524),(1052,4169432579004164341805),(1059,47831507435527),(1065,508963938873499696),(1071,896273505820680200),(1073,17114833121),(1075,468412297619251205),(1077,123616465476733269268643844),(1084,463922444504809545),(1085,51682885672982),(1086,4612194975768520532041),(1087,9076883579334148415695),(1088,9408812373322977894598),(1089,463922444504735766),(1090,1071984270166614182),(1091,140203706269907),(1092,1144040757646008425),(1093,139104395944149),(1094,68010194857576208039936052),(1095,51682885394454),(1096,1148557009039884501),(1097,50583374045204),(1098,9408839395470833500310),(1099,1067452076055724084),(1101,138549270642784),(1102,9003056067342853505173),(1103,1148557009576755388),(1104,136350247354464),(1106,140204712886453),(1107,1139547610023633084),(1108,55616122297514336965156958),(1109,140202833838296),(1110,16711950549),(1111,140200082030742),(1112,1139543212446990532),(1113,118209849475222),(1114,604182749292372207810809282765),(1115,4686036006804967399511),(1116,10804961288),(1117,1148557009576886460),(1118,9408947495606926762146),(1119,102266461036706),(1120,136905640345652),(1121,139104395952316),(1122,139104060145843),(1123,68010121106633660036661320),(1124,139104663273524),(1125,262470492037476332793191841836),(1126,3837386685926861209641),(1127,1121530462735098040),(1128,572025879535558743),(1129,8389042212),(1130,9002970478057333629075),(1131,75564800503422440938160282),(1132,9408924972107674493094),(1133,135252279476371),(1134,15089828501748629823497),(1135,101166815191190),(1136,136903426220201),(1137,8560127020898335375496),(1138,47834460618772),(1139,69825498669118),(1140,1139528367697461300),(1141,8892267488468502978696),(1142,972894631259168916),(1143,8191286723263797051538),(1144,572025879736934462),(1146,139104060407987),(1147,140202833264782),(1148,968375086901149846),(1149,8560248618089079537797),(1150,69827377766453),(1151,121504424476732),(1152,69827377725500),(1153,137997098647612),(1154,9335043411976606335181),(1155,1121531561642492073),(1156,846777896760828064),(1157,74357940935341591244529842),(1158,68725651243059),(1159,3837386685927398170694),(1160,572010484829143110),(1161,508960090515644448),(1162,2271904730338006202848682145497134),(1163,32039670540121858879045636),(1164,2150190453584585897409895756611588),(1165,262470492258846274375257702404),(1166,76171329727821077353693380),(1167,5111761502976492949626276965326981),(1168,999918976057393294),(1170,32039928803546090067722260),(1171,4685981958111478079561),(1172,103912238432364),(1173,563003284634468369),(1174,1099005867595432045),(1175,108308070047826),(1176,604187585659805517721781043368),(1177,1098979476296319149),(1178,81919790981188),(1179,9224471042172615540923),(1180,88517196349520),(1181,101166882226237),(1182,32039854985043498058162180),(1183,9408668234492650209430),(1184,69827377856604),(1185,53332018872373),(1186,1099005867594391589),(1187,136905574121641),(1188,414377898519330836),(1189,11812470845),(1190,508960090381426720),(1191,131948576833633),(1192,1085498367650955437),(1193,16980582616),(1194,1148555905367113890),(1195,4169401049959085973511),(1196,508960089106333737),(1197,3557031944),(1198,508946893288841254),(1199,4169450606599229218833),(1200,136904701436071),(1201,309519165997576282116886855726),(1202,9076843046387410583687),(1203,11073986613),(1204,53329065590801),(1205,8892402627796626964589),(1206,8227819876156455968841),(1207,563017029805252677),(1208,277331515939624790701357154348),(1209,4464621031974131597329),(1210,136905707946153),(1211,1040433780048076967),(1212,50583239688245),(1213,468418346611163177),(1214,8855193813450471309344),(1215,50583239565348),(1216,77078097897519442973646995),(1217,563003285440167968),(1218,4612194978517299568672),(1219,544997683828957251),(1220,563009333223923732),(1221,127005942497415),(1222,10804690952),(1223,103915996954786),(1224,563000536660934676),(1225,563003285440069692),(1226,9335174033410109112488),(1227,382843355278901268),(1228,46733808017444),(1229,508963935249268753),(1230,6510256196),(1231,9002839869819446468756),(1232,53331213328425),(1233,5704515592),(1234,53332018798633),(1235,9408979025199143231650),(1236,9335178535359059820717),(1237,92368641007625),(1238,16712106215),(1239,22542136016913),(1240,16711590038),(1241,9003074081740289450157),(1242,108311895253074),(1243,1139538264241578153),(1244,69825297104947),(1245,53332018872340),(1246,53332622876704),(1247,6510329948),(1248,136905707896982),(1249,122606351818844),(1250,563003286044188704),(1251,8560104498502152011940),(1252,477416199010238508),(1253,631424986975536369779006291990),(1254,47834460635158),(1255,140204713099502),(1256,29139809861637),(1257,140204444647640),(1258,8302003224201265709204),(1259,1044959372659425413),(1260,572010485164728352),(1261,436895898468458528),(1262,563000534983155732),(1263,572025878461669447),(1265,8389042226),(1266,122056529264663),(1267,9371909852130196578344),(1268,9224480056518695886995),(1269,53332153114644),(1270,53332153114677),(1271,68725181423666),(1272,1085494518151979170),(1273,9076811516241478590614),(1274,16712007861),(1275,828761849185075333),(1276,572025877991931983),(1277,1148550411231920273),(1278,8560329705974331154566),(1279,17114243222),(1280,572013783632502857),(1281,9150598490336890331256),(1282,134155989524643),(1283,68010194893611054185111712),(1284,1148541614467514530),(1285,468414496642506790),(1286,68727664713781),(1287,563003285574426644),(1288,68725315903541),(1289,1085498367650930864),(1290,7674638247921580048417),(1291,495453140528291910),(1292,4058752127208035762198),(1293,828761848111431825),(1294,8389320789),(1295,851279296895164548),(1296,4169432575156477370376),(1297,68725181661204),(1298,980486898419940586668629180448),(1299,572024230469492830),(1300,1121531562246709432),(1301,136904701427878),(1302,631419243840446821342454792354),(1303,1121520016703291573),(1304,74357239914028594649227462),(1305,9076811514592278274246),(1306,4058752127208505663561),(1307,140204511600855),(1308,9664012297),(1309,103915996954748),(1310,2040049),(1311,140204511772897),(1312,73753182904654541010337960),(1313,1121524412400402484),(1314,73753182904654541010378920),(1315,1117016417612955768),(1316,314470321470415540720478142508),(1317,55614425088962718127956038),(1318,136905708208312),(1319,631425892711161286776475942992),(1320,9076811516241478590662),(1321,4686026999605779816518),(1322,69827377872990),(1323,1013428677844271264),(1324,8892344072205848141984),(1325,73753072152125359902728340),(1326,2150170654704944627616123445100548),(1327,136904701575352),(1328,4169432575156343152648),(1329,101166815174816),(1330,2150158270771006118243477641109550),(1331,2040039),(1332,69827377668156),(1333,1107986675549863944),(1334,140200082030758),(1335,126451958226985),(1336,1148557005549748384),(1337,139105000104124),(1338,16175079593),(1339,9371954865035115143209),(1340,972894631594852500),(1341,572025879736934494),(1342,1108016365720617126),(1343,1139533859148005463),(1344,1148548762366951590),(1345,626473529050466816413817733282),(1346,9076626842265591234710),(1347,1108013067185733795),(1348,626470506366942365417469247650),(1349,130303671771268),(1350,1085495069048594558),(1351,1085494518219325606),(1352,127008022798483),(1353,572019281996005459),(1354,1085468677414076576),(1355,1139528365549494324),(1356,4169459615997910327369),(1357,463918595878494230),(1358,4058752127208035786790),(1359,1108016912322150575),(1360,139104396042404),(1361,51133398310982),(1362,127005942522006),(1363,1085498366040318128),(1364,6789077416246576971784),(1365,4685981960860727042096),(1366,74357940935336641697374386),(1367,999900284091367574),(1368,9335137995815050969256),(1369,6571780518979085598911168256720945),(1370,38387564205356126590017574),(1371,1148550411634221218),(1372,69521536662592225671700640),(1373,139104932864215),(1374,15101001904),(1375,136905708413112),(1376,1099010816069132452),(1377,16711590023),(1378,1139534415213011092),(1379,9408970012501860516002),(1380,139100905914530),(1381,277332120402588641210264829996),(1382,138551150149807),(1383,129757943079075),(1384,140204243271859),(1385,4685783853230827324530024399421572),(1386,69827377872958),(1387,9408947495606255190178),(1388,131949516365865),(1389,1130537662727880868),(1390,12617973905),(1391,3837386691974577856580),(1392,131400163344446),(1393,9002857885867424759941),(1394,4169432588350818648072),(1395,136903627808952),(1396,139104395755683),(1397,752191854459879465),(1398,123314603042287727034376258),(1399,2751725573),(1400,50583239294995),(1401,4464575980584695283720),(1402,37480722203628425615786028),(1403,50583642480660),(1404,8892344054611380027552),(1405,1761461),(1406,9408979023553634287790),(1407,69825498669088),(1408,103912372674645),(1409,140204712902871),(1410,134153036538020),(1411,544994385696727110),(1412,17114833111),(1413,77078356169943726322843768),(1414,40135731519520),(1415,1144034165945630846),(1417,1076479072627450006),(1418,572019282063188035),(1419,468400752277356551),(1420,16510263446),(1421,508960089911697440),(1422,40134926139414),(1423,4685981960860727042128),(1424,16912310332),(1425,6308945939),(1426,8389484636),(1427,68725651243067),(1428,8389361723),(1429,1148555359906676951),(1430,1117010915222388856),(1431,69827176046639),(1432,69825296998447),(1433,9999482888),(1434,134153036538004),(1435,1148550411030274210),(1436,1135025313731870844),(1437,12550840489),(1438,122056529289351),(1439,468430992672219143),(1440,46731995906053),(1441,3837386691975651647561),(1442,16980025492),(1443,468414496172720164),(1445,16980025508),(1446,262470492037476332790708486148),(1447,126457864577158),(1448,8818012098225100079126),(1449,8523702366),(1451,140203907670238),(1452,455612109564515906935264567366),(1453,9003002018100078477460),(1454,55615273684231603673088087),(1455,572024229395554336),(1456,108312969494662),(1457,40134926139412),(1458,468427692459982865),(1460,14429888662),(1461,76170185763930494244798588),(1464,69826370846779),(1465,135252480934038),(1466,117661570228375),(1467,277331515939624790701357154365),(1468,1080933736537448515),(1469,68725651497020),(1470,4990022472863264538348701790502920),(1471,981902380337037398),(1472,12617949360),(1473,14429864102),(1474,752158315127275528),(1475,6510329936),(1476,15503630486),(1477,16174776465),(1478,138553499295951),(1479,1761443),(1480,887266306096152584),(1481,981897982156251301),(1482,68725987065888),(1483,122408425186410819356295234),(1484,119688342092277903713206338),(1485,1121517267924459668),(1486,101167217787025),(1487,132503634845858),(1488,1117015867454578899),(1489,88859885123832280323784710),(1490,1107994921686712455),(1491,508967238012370989),(1492,11342626855),(1493,9076770979996205965510),(1494,122602056712224),(1495,69823657410009289765077124),(1497,1148554810553598168),(1499,47833655017479),(1500,807168341448901064183173947460),(1501,2990405),(1504,7674638256168252850309),(1505,1107986675349708969),(1506,1148538315999994054),(1507,131407076188294),(1508,131407277514886),(1510,53332622778385),(1511,12349390871),(1512,11745435798),(1513,17114833134),(1514,1139543209225240736),(1515,140204444418232),(1516,1008872844031746144),(1518,74357424381469331744276614),(1519,508963389319012425),(1520,572019281996005438),(1521,126455112474729),(1522,135805256892580),(1523,55615273720259850533527625),(1524,131952670613609),(1525,468430988847120391),(1527,25994598643619853163036692),(1529,92369111253032),(1530,959367887847833733),(1531,972895731307823239),(1532,7859128219301800099880),(1533,4685981958111276752969),(1534,140203236196527),(1535,1108011964318466216),(1536,2150158273491163044395282002681888),(1537,16443179174),(1539,572019280922157135),(1540,2150168177918503742550628840783876),(1541,9408979022450632622253),(1542,131956831232041),(1543,10810269458237556883522),(1545,140204713124062),(1546,1139547611433148600),(1547,9408839377876164116642),(1548,846778996876394641),(1549,1035925232349929606),(1551,508963937397030929),(1552,563003285842878496),(1553,52232909922324),(1554,5704802357),(1555,9003002018649834406021),(1556,9187469459386929922181),(1557,6509740052),(1558,6510256150),(1559,6510313552),(1560,3557031958),(1561,6509994006),(1562,140203907596463),(1563,990910679573217428),(1564,140204511600859),(1565,123709958095064),(1566,549711876332749477534313398420),(1567,8302034753247350751377),(1568,8892344075504718184593),(1569,9408965510005369086171),(1570,9003074081740289319045),(1571,5839020054),(1572,123709555400912),(1573,140203706294479),(1574,140203907621071),(1575,9335151512112833724584),(1576,4464440867097980248072),(1577,66525352976425),(1579,9335065932723052249140),(1580,131956831363177),(1581,8120721449),(1582,17114710241),(1583,1342316552),(1584,123314603042287727302688800),(1585,17114734799),(1587,8302034751047857709216),(1588,40134322061329),(1590,9076770979996205965462),(1591,1121518367436087446),(1592,14227628085),(1593,8892393607403165581487),(1594,9002984002601856114836),(1595,16711999704),(1597,1121518367436087431),(1598,9076838537839242788999),(1600,73753035303672658598854788),(1601,119859250946183),(1603,1139547611097473237),(1604,12080816263),(1605,4899127313),(1606,62128917299217),(1607,1130525566757953671),(1608,1148541614803255456),(1609,1085497268139327657),(1610,139104395690171),(1611,138554573168781),(1612,1099005315826131108),(1613,57179504140296),(1614,17114472655),(1615,8302034752697594978464),(1616,8302021240249378316448),(1617,1139529467276435661),(1620,140204713058492),(1623,9187514498681872752846),(1624,1108005919353659542),(1625,9076798003793396162710),(1627,1040432680335081608),(1628,1013431976714305617),(1629,3911101603527679721492),(1630,118209446723734),(1632,140204511707358),(1633,9335174030109695213737),(1638,9076626829063934615572),(1639,101167217795220),(1640,101167217803412),(1641,18777495633402282771693279241564356616),(1642,73753182877616450571665549),(1644,140199679279254),(1645,12148088980),(1647,1144046262788145329),(1648,136349106503689),(1649,127005942497446),(1650,9408911461862038323398),(1651,62128917299273),(1653,17114243095),(1654,88859885128367218314510342),(1655,15503769769),(1658,9003029034199143522468),(1659,131957436235919),(1660,572010484829167638),(1661,4464440851153048338440),(1662,1076422440597127248),(1663,3557179428),(1664,9408843893572164288564),(1665,135252481081510),(1666,3837386691974174916615),(1670,1121531563522007256),(1671,4612122914324513988628),(1672,9003074085040837787852),(1673,2515298598248493286729032810381356),(1674,122604070346862),(1676,140204511797470),(1677,132503299178656),(1678,123314344747336099095494722),(1679,238718270792957957),(1680,941309501624598536),(1681,40134926057492),(1682,121510263562405),(1683,5839044627),(1684,56630687899667),(1685,74961702850860256048349344),(1686,17114833118),(1687,4058752127208774099017),(1688,9408979022453182972082),(1689,54432000286740),(1690,1324083581899038729),(1692,311992929976338370547801489474),(1694,563017029335531597),(1695,88255421988844984502124548),(1697,563003286044188752),(1698,309519165997544756919495245870),(1699,9408852905719624155286),(1700,11342758038),(1701,508963937866604583),(1703,2515298598550982996049172416266306),(1705,1040455223477985427),(1706,69826371084375),(1707,17114833103),(1708,2576128491667288936085707345477676),(1709,46733271195701),(1710,1022438075987951764),(1711,53332622811168),(1712,88253540411943916274876420),(1713,1148554810553671896),(1714,32038674249289998237229062),(1715,4169459613798484222000),(1716,1008926177124515936),(1718,3837359658831538552840),(1719,122060287959187),(1720,549710667369995814319500083332),(1721,15906218144),(1722,1062977068563013765),(1723,9371756706103030153236),(1724,4686022496006420889679),(1725,37480722203630075017445420),(1726,8560329705974398263431),(1727,119687567288493311217205314),(1728,8389304373),(1729,15905980557),(1730,262470492295739760873408970758),(1731,8389402718),(1732,136905574064343),(1733,4026966066),(1734,2150158270771006118244577354039340),(1735,15973802153),(1736,6789203551128319410278),(1737,572010485164728400),(1738,121510263562372),(1739,468400752277372945),(1741,17114808558),(1746,7181320242),(1748,12148064406),(1749,97926828689898649003040838),(1751,4026966052),(1752,140204511707367),(1753,549493036447842323),(1754,1139537711398051893),(1755,12617777201),(1756,436899746557763616),(1757,544975690307805222),(1758,3579082728200118837280),(1760,508966138500735047),(1763,122060287959238),(1765,135251876954135),(1766,68726725238869),(1767,17114808545),(1768,468414496642506788),(1769,126457663250599),(1770,279808000370424893023302664236),(1771,69827377856572),(1772,4169428084752600719433),(1773,609133602681357503401523060756),(1774,2109534022582507853437706254204932),(1775,1328598175166021636),(1777,6509723656),(1778,4685981954812607651913),(1779,62128917282889),(1780,123315119627687931564097602),(1781,46733808074805),(1783,68723436593188),(1784,126457663250575),(1786,572024229798355023),(1787,25390246427791075900964868),(1788,8302025743299115614368),(1789,69825095983174),(1790,314474251217284636099943448620),(1792,47831507533831),(1793,9408915964910768808070),(1794,9335137989767804338345),(1795,4021858607171692167176),(1796,69825297096763),(1797,140203907670214),(1798,14610330271413866733609),(1799,119688268305299409180672066),(1800,1010193228048634083570570797104),(1801,140204243165363),(1802,1035923583082487951),(1804,382843355815747604),(1805,4612109407376003186714),(1806,37480722203628425146023980),(1807,16510288035),(1808,29140078370836),(1809,17114808542),(1812,999898081779482676),(1813,98966181159044),(1814,1099010816069132484),(1815,6641575533350331662388),(1816,140203303690415),(1817,9334935305787561263156),(1818,16912310364),(1819,89618654298214),(1820,1148544360964751520),(1821,103366442352689),(1822,981897982156111924),(1823,12349390983),(1824,73753035303672658129092740),(1825,69827377356839),(1826,1135026966690889852),(1827,1035947774888738918),(1829,99517145039008),(1830,2150175607069896720337864199553028),(1832,9003096603038974320809),(1833,1099010815397568681),(1834,132504305901737),(1835,1148550411030200482),(1836,4169432591649823129647),(1837,127005942497449),(1839,88859885128367218314510359),(1840,123155436830816),(1841,1842008535035191302),(1842,127005539819670),(1843,38387564205356127328329801),(1844,12617949353),(1845,127006747828393),(1846,9113736524086650511524),(1847,140200082030615),(1848,6641507992001781465140),(1850,1008905832266432608),(1851,1842018981268070406),(1852,572024230469156911),(1854,4685981960860726591535),(1855,463918596079820822),(1856,131403988983958),(1858,1135030812497903728),(1860,138548599619708),(1861,2535563671855448907461402672087084),(1862,33853944816841031409844268),(1863,127005539770518),(1864,8892344074404938490016),(1866,572019281996005467),(1867,572019281995980887),(1869,9150661540731674001528),(1870,17114833007),(1871,4686017992406793510960),(1873,72846340961457692071968918),(1874,132503769096361),(1875,16174776489),(1876,3837359656632313847816),(1877,495453140528324615),(1878,1139547610023633080),(1879,138005420900521),(1881,136905574121656),(1883,1148555360443621551),(1884,140204713099471),(1885,846778995399983249),(1886,53329065574417),(1887,382846104058011670),(1888,9335137996366082113704),(1890,262463237818372264576912883718),(1891,139100570271889),(1892,1080995317645164711),(1894,131956831748201),(1895,1139543209493799074),(1896,15235219606),(1899,119860593524808),(1900,16845684886),(1901,8855247895680609230900),(1902,4169459613796068098093),(1903,626472924513770032803385606312),(1904,9150125554644139343904),(1905,8855473075661977755750),(1907,1080956277666685031),(1908,628947897750361596845895303334),(1911,9371981909726180876393),(1912,9224371956933029675195),(1913,65894242622850078675615876),(1915,1035926878462746676),(1917,77077581330115491655917730),(1918,8855473082259047522356),(1919,1080962874736451636),(1920,1085491219751624864),(1921,29139474219027),(1922,47830903455763),(1923,14831853662),(1924,1044962121438535813),(1926,1116958681037275156),(1927,140204713058466),(1928,9335047913926496157736),(1930,139104932864213),(1934,135252279582870),(1935,1819512527668027438),(1936,9408979022453518598306),(1937,135251071516723),(1939,32989308690452),(1940,136349106503713),(1942,810740295393345556),(1943,727940178934488086356751859717),(1944,508963937866588197),(1945,1013423726350483601),(1947,69822255232231323395088406),(1948,1139534964834541732),(1951,4464621033075992297545),(1953,119861063303365),(1954,47833252274185),(1955,3837283095438514462741),(1956,3837287601237500936200),(1963,16712122537),(1964,1148557009711145122),(1966,76473302838228012712444084),(1968,626472924403049032666014458040),(1969,76473450484232698465853602),(1971,9335061429123894853728),(1976,53331481927712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e4a0c0c3ab07a5 0x14620c0c18109b6 0x2d942908181027a 0xf442784b105fa) (w 0x20c41838443103e 0x189c060403d813e 0x159454887c48183 0xf40c0c8890f0e)) (q (w 0x207a01ec263103e 0x2cd43ef41818302 0x21dc34682b70586 0x2d6c23a858d0b32) (w 0x20c401e82690c7e 0x19402481128423 0x1d443758ced044f 0x14ec29b82050b7e))) (q (q (w 0x12c45a184410622 0xfc40cc813d09ea 0x32f2191c5db08ea 0x1f1403a819f02f6) (w 0x18ac289885b0646 0x8442918e2d0c3a 0x2d6c0c0881f02ba 0x213c01e82690c7e)) (q (w 0x20c4131809f0886 0x6046f388708303 0x18fc01e8b5b08ea 0x110c427881f04d2) (w 0x213a01ec831013e 0x20c404f8443027a 0xa40548df68303 0x2d8c5f583430226)))) (q (q (q (w 0x11043e2831100ea 0xee443884b10ae6 0x202427c894d09ea 0x213c40f83f102ba) (w 0x11d42a8809f0886 0x18fc01e851f16b6 0x195c0c082691062 0x12c403a8b7c8423)) (q (w 0x21c428c87c50782 0x9a62a885670ad6 0x195c134821110b5 0x207c1f8803d0302) (w 0x20c404f8443109e 0xc9c518403d81fe 0x125c61e409f8ca6 0x3a420c0c3f1098e))) (q (q (w 0x2eb45be4211893a 0x1d02134c337066a 0xf1a191c8d50312 0x145c3f9433782ee) (w 0x238c1278e5a87a7 0x21da23dc2950316 0x1f7c420806912ce 0x98c01e83370a33)) (q (w 0x1d440f43379062 0xa0c777817b033e 0x1464147815d154a 0x263c191451f8f8a) (w 0x147c0b688df0506 0xcdc28c8643051e 0xf413188310f52 0x5b62b2881e807b))))) (q (q (q (q (w 0x164434642638f8a 0x15946e84323858a 0x4fe09f892a866f 0x32ca28cc3690609) (w 0x136c7a1451f898e 0x17662b88ede8a43 0x131c059861b08e5 0x6061f881810a3e)) (q (w 0x1e1e0ed81d904c1 0x309c715818101c9 0x18fc24b84430832 0xadc5c5418187ee) (w 0xe7c1bb8e3c8f53 0x125c71e489988c2 0xf5c1e88e3c9147 0x191475c87a291ab))) (q (q (w 0x304c75c8d008f47 0x19643d1841f0b4a 0x107e3ee86450d42 0x1f7420f8b0911d1) (w 0x1bfc5cc8e94883f 0x1a9a38cc7170e32 0x2543e947a38c06 0x30543ec892711bf)) (q (w 0x1f743e5841f0fbe 0x1f6449387d291c7 0x249c66187d891e7 0x1f7c3e580950fa6) (w 0x1f7421088e9083e 0x2544ca88f29247 0x107c3ef892311c6 0x3aa471c7dd0f96)))) (q (q (q (w 0x230449387d91e0e 0x1f7420f87df0972 0xa843ee88df0f96 0x19247ab40eb91c6) (w 0x2eaa46fc0eb0f9e 0x237c79648e3864e 0x10da479c0d3027a 0xfc4222864910be)) (q (w 0x1f642b183c1175a 0x237c3d587cb00ea 0x11142ec80eb0f9e 0x1f7409e88f30f9a) (w 0x237c07587cf1182 0xf3c1ea8e3c81d7 0x12c416d850a8bb3 0x321c45387d917f6))) (q (q (w 0x23a4224849f1d5a 0x1f2c20f87df0f9e 0x2aec07587d10fba 0xb6e3ee80eb0fa2) (w 0x31da20fc0c90da9 0x1f4c04a87cf088e 0x1f7407587d105b6 0x144426385d881d7)) (q (w 0x31dc40542db8a16 0x9ac63b83308a23 0x143c46a83f703d6 0x8743ae8149037e) (w 0x9ae2b186490bd6 0xf1428781490eb9 0x1444135485f875e 0x1f6442f82a10f56)))))) (q (q (q (q (q (w 0x144626786b684d7 0x233c3e584d104d5 0x9ae2ed84470c66 0x18946478bc906c9) (w 0x2ecc35a84cf088e 0x133c22386490c66 0x9ac52143658a22 0x111c32486330cb6)) (q (w 0x14461ed8c4884d7 0x192c5148a1d0f99 0x3ac13587cf052e 0x196e14b8eb284d7) (w 0x229e3ae807315e5 0x25042f384751971 0x1ffc55983589183 0x23043e987c70f96))) (q (q (w 0x12c425f87210e1e 0x202c3858a7b1aaa 0x19a43ea87c70fb2 0x1f743e9855b000a) (w 0x229a1acc421152e 0xebc1ed87cb0ffe 0x34bc3e548a78fa6 0x17dc52285130b5a)) (q (w 0x143e6863f0c02 0x22322fbc7ab0ab6 0x16342cd894108ea 0x51c1ac88a70bee) (w 0x2a5c3ee87d30f56 0xd6613587db0842 0x18042c6892905c9 0x108454b87dd0cd2)))) (q (q (q (w 0xd6411c826b0fb6 0x1d740388af28bef 0xebc1ed87cb0ffe 0x9ac3ed87d30bee) (w 0x1541d1809a8bef 0x295425881330262 0x88c11b88bf055a 0x1563bd82e705c6)) (q (w 0x345404dc79b0a19 0xa541718055056e 0x2a5c3ee85f71016 0xd6413587db0842) (w 0x5ec5ac4055828e 0xea46f841338a7a 0xa340f08e1486b3 0x4d41ac84410c5a))) (q (q (w 0x1f3c0a3865701fe 0x1f643e98a7b0962 0xb43ee41e180aa 0x84445141e183c2) (w 0xb6e22182db14b2 0x205c56a45f7828e 0xdc43a18a490d8e 0xb1430483e70a7e)) (q (w 0x288c34284091652 0x1f1c06984931322 0x156c2ed86690faa 0x7842fb87cd0f56) (w 0x1f6c3e980550f9e 0x3b3c30045f784d6 0x313c62b83cf1ec6 0x17dc3ee88970c72))))) (q (q (q (q (w 0x7863bd81e10bb6 0x5243ae80d3135d 0xdfc48f45f78272 0x1e6e0b885250a52) (w 0x22361e08d4301d5 0x1f6244bc0e90fb5 0x1f4424688971bce 0x1f2c3ed80eb06ca)) (q (w 0x12344a687ca912f 0x228e3e8813d01d6 0x358a460c7db06ca 0x1f6c46087d90c66) (w 0x233e4d287cc9183 0x1eac46084450f96 0xd943e888970542 0x287407543658fb6))) (q (q (w 0x1f341b287cf0fb6 0xd9422488a286cb 0xa5c3ed43658fb6 0xd943ec80e9112f) (w 0x8746cb43658fb6 0xd9414b8bd69147 0x138429043658fb6 0x12c407f876a8a43)) (q (w 0x192c07f89c08ed7 0x223644687cc9183 0x10f42a28a7b0fa5 0xa0c30c862d0cc2) (w 0x3ac3b580ff1382 0x192c44b83650fbe 0x202c46846618fb6 0x225c52f85db01d6)))) (q (q (q (w 0xd943ef86610f9e 0x2afc3ec46618fb6 0x225c3ed864b0cc2 0x15dc319865a8cc3) (w 0x15c432d45778fb6 0x1eac46787db0c6a 0x37922bbc7cb0aee 0x248232dc7cf091a)) (q (w 0x25846e9835d0752 0x3fc31682830882 0x111444684b11182 0x225c2bb87d90cc2) (w 0x1f7c32d87db0c96 0x15dc3ec80eb06ca 0x2952075c7cb0fb6 0x9ac3ef45778b5a))) (q (q (w 0x1f6c07587d106ca 0x4ac50e87dc81d7 0x9ac27187ce84d7 0x34c49243658fbe) (w 0x4e44e28983071a 0x121434482b705ca 0xdf44d9465b8faa 0x17dc1ea850d05ca)) (q (w 0xd9c2d1865b0fa2 0x199c33c85c71c7a 0x38a435b86130c46 0x1dec1b28e571c46) (w 0xd9456b45a38fbe 0x193c3bd85a3046a 0x9ae13587cf0fbe 0x3b3a1b2c65716e5))))))) (q (q (q (q (q (q (w 0x38f22d1c2291592 0x106232dc63f116a 0x196c24b851f0162 0x1eac6be8f090efa) (w 0x194c28b809f0c7e 0x110c3e58ef70aca 0x18ba330c55107e2 0x2c405a843b08d6)) (q (w 0x2b4c05d862e816b 0x2d420c841b08ca 0x145c329863f07e2 0x2ee329887e816b) (w 0x11967a1859b1c59 0x1df405a80bb1c7a 0x1eac3ec8d7d1e12 0x3bdc2b2855f0a2e))) (q (q (w 0x18fc2a8877b0f96 0x464060847288d7 0x10442068f4309b6 0x19a42c440c187e2) (w 0x38cc29187dd0b1a 0x156406081198c7e 0x3c243be80f70176 0x15943d585511afa)) (q (w 0x145c3e5855f0fb2 0xe62208c46b1dee 0x10443ef446b9302 0x3c243be8e5108d6) (w 0x18fc3d587d91afa 0x15942af86530a2e 0xfc43bd87cb1dee 0x19843e844118aa2)))) (q (q (q (w 0x309c73844118822 0x125c28f81eb0832 0x18fc1f8809f0cb6 0x3405a451f8ca6) (w 0x19861968bf68b13 0x1f2c09e8b630f55 0x30c01c8c990ed7 0x19843be830d0836)) (q (w 0x18fc1f8877b0b12 0x1daa330c51f0fa2 0x30c1c085230ad6 0x38f47a18c75082a) (w 0x145c31f83f10cc2 0xfc4471851f0fa2 0x4f413446618ca6 0x1eac03a895915ca))) (q (q (w 0x1f2c329841107e2 0x1f6433084430fa2 0xeac27185d684d3 0x10c42a68549030e) (w 0xeae2b585170ca6 0x94c1b3890b1c79 0x152c38689771b56 0x1b403285ad0d7e)) (q (w 0xff43e383451e7e 0x29c3ec83c10822 0x163464c816b0622 0x110419380c10a46) (w 0xeac07b83f10ca6 0x1df43e584430fa2 0x145c3308d7d1e12 0x94e134856b0c7e))))) (q (q (q (q (w 0x464060c0f70181 0x176c29784430fa2 0x194c23587df0176 0x35f4784877d07e2) (w 0x94c31f85671ca2 0x462134c77b0a2e 0x147c05a87d11e86 0x2ec2ed852f04d2)) (q (w 0xfc4329846b0fbe 0x39446be8f090efa 0x145c129863f0ace 0x3042c440b58ef6) (w 0x166c2948e3d0183 0x18fc3bd8a4102f2 0x94c2b380bb0a2e 0x3d0a08cc00d016a))) (q (q (w 0x4642ce85230182 0x2ec28b863f0ef6 0xd0a060c2530ace 0xc4403a819f128a) (w 0x38bc705817b0f96 0x176c28b852f0fbe 0xe420e41198ace 0x25040bc84750073)) (q (w 0x14a43ee858d0b3a 0x14bc31f8e331c5a 0x9a62b385db0a2e 0x1df41968195151d) (w 0x3041f88269061a 0x94c05a87ab0232 0x1df205ac4110c7e 0x1dec2e240c181ee)))) (q (q (q (w 0x10441a183110872 0x8aa07bc07505fa 0x194361411981fe 0xf6c77f422b80da) (w 0x11d41d78c2e84a7 0x3b409d810e8757 0x10e43e680d30eba 0x1f44280849f07a2)) (q (w 0x2a5c1ce88990756 0x11ae61787d08863 0x11d41d7843118ae 0x382c02f832e8863) (w 0x147e1ee8ef700bf 0x1f3a254c4310951 0x1f3421887dd143a 0x32cc0768c8a8b13))) (q (q (w 0x1f2c2af87d90bb2 0x94c3ae85890ca6 0x226425485011dee 0x125c2ec8efe84a7) (w 0xddc25544a984a6 0x1f7a255c4a90862 0x12ac1ae851f1b26 0x1f441bb8475075e)) (q (w 0x94c20887cf0952 0xd7405a84a484a7 0x1296218837707ba 0x12a632980ff0875) (w 0xfdc71e839d1b8d 0x226425285010952 0x279464544a586ee 0x38f446a83a30eba)))))) (q (q (q (q (q (w 0xddc44c8505092e 0x12943e780050f9a 0xf721d1c7cb04a6 0xddc1d183dd971a) (w 0x1c41a243a38862 0x194c21b8311094b 0x118c3e680050f9e 0x17643e5875d092e)) (q (w 0x22641d7850107b6 0x1f421d1c3a304a6 0x36121d1c3a30756 0xd141f4831b062a) (w 0x34c03884050812 0xb6c3ae84530f9a 0x1f4428283db0bb2 0x11d41d787d50756))) (q (q (w 0x1f2c1d187d304a6 0x14dc0698d3285b7 0x252c48043ab8622 0x84c1d58bc50fbe) (w 0x2ca41918dd50bd6 0x114c24b87cd10fa 0x94c23a83af0f8e 0x1f4c3e582db0fb2)) (q (w 0x141421887dd0746 0x12a644388808757 0x202c15b8db70bd5 0xe8425487df1202) (w 0x14141d58e3d0196 0xddc44c8475075e 0xe8c16d87d904a6 0xddc1ee84310fba)))) (q (q (q (w 0xf721d5c43105b6 0xddc16d83ab0a02 0x327471e42db8862 0x143e68377092e) (w 0x11ac12982db0f9e 0x17621d5c475075e 0x85c6ac43dd892e 0x1d74513858f0bd6)) (q (w 0x23543ec880b1652 0x364c3e8849707ba 0x19a4480894103ca 0x143e683ab0fbe) (w 0xe8c3e982db0f9e 0x1f1c21887dd04a6 0x3ac23a83af0faa 0x11141f88436842f))) (q (q (w 0x167471642538c92 0xe8e3878daa85b7 0x38f21d5cdd50a6d 0x3ae21eec4db09c2) (w 0x193c35a44318c9e 0x18b413f844088d7 0x2ee2b380ba84ff 0xd02254c5bd0d51)) (q (w 0x12ec1d886a50726 0x12ec1d884f08727 0x14060fa808c8957 0x141628b856b1af9) (w 0x147e54b813f0fb9 0x162628782170a15 0x100e06b89170805 0x2b5a2dec1430145))))) (q (q (q (q (w 0x14143d545c58c9e 0x1f22330cef70aca 0x16f2354c7d90ae6 0xf0c3ec875d047a) (w 0x1d41a28959075e 0xc44330875f0f56 0xa2202cc05300b2 0xa2632b825101f2)) (q (w 0x10ea2bdc23d0af5 0x2c417b45bd975a 0x19861298c7b18de 0x1f6a3b5c65901d5) (w 0x12c478347c9816a 0x21fe24e8e3c90fb 0x118443e87d1099a 0x30607e80c090fb))) (q (q (w 0x3f61f8887d186d 0x1f7461783c10d51 0xcc2354c7cb08ea 0x304589843900b2) (w 0x1f6c11d85730bf6 0x363202cc7cb0fa2 0x23c42c784b503fe 0x1f644058a7b1ace)) (q (w 0x25042c681e500b2 0x1eac3ae86a91202 0x1f2c07b8b650956 0x1f1c05a830d0fa6) (w 0x1dac3ed84110faa 0x1f4410b847505fa 0x29e41f88c3701fa 0x85c624405987e2)))) (q (q (q (w 0x30fc3ae40c180b2 0xd0c1a08071075e 0xb6417e83110f96 0x1640608419082e) (w 0x1dac3ed841107e2 0x195c21d405981fa 0x13d425880ff0183 0x11d424e87d1027a)) (q (w 0x1c1c35640f787e2 0x12c46c340fd8e3a 0xfc432b843b05b3 0x24143ee45fb8fa2) (w 0x196c07b83f10bf6 0x3de1ab835307e2 0xd5c1a983f10cb5 0x17ec61587d08bf7))) (q (q (w 0x16406180f701da 0x3b41f880c081ef 0x164061813d021e 0x38f2060c0f707ba) (w 0x37e22fdc4c7099a 0x1d7446a8093013a 0x44409c813b00c2 0x281a32dc0c3021e)) (q (w 0x1c43ae8145013a 0x2761d4839d00c2 0x27408a81390269 0x3b421c83a90f96) (w 0x16471e80c30cb6 0x3dc06087d10bf6 0x16606087d10302 0xfc41a083110231)))))))) (q (q (q (q (q (q (q (w 0x11143ed84110f96 0x62c0d9409d80b2 0x1c3c18240c18ada 0x45427b8b9900da) (w 0x1f543e3813d1ee2 0x110c3e887cb07fa 0x30204ec09d00b2 0x24c3be8331006e)) (q (w 0x8ec05280a3011e 0x1b0c05381190286 0x1eac021806100da 0x2d8c08781150e42) (w 0x1f543e3813d15fe 0xec41dc83af07e2 0xf0c3ae83c10fb2 0x1f2c22187d1013a))) (q (q (w 0x694170409d80b2 0x94447783308183 0x1d7c459818b049e 0x2e6451240f79a92) (w 0x1940628f710d86 0x1f1c09e80210226 0x1f4404e87cb0faa 0xd0a010c0590886)) (q (w 0x12c0c0c3450a32 0x1f1c5cc870f0d86 0x35b405483fd0faa 0x2740108103020a) (w 0x1f6c20884430fa2 0x69602c87cb088a 0x18ec0258b9116b5 0x289423a87dd0d86)))) (q (q (q (w 0x1f543e384f51b0e 0x110c3e884110f96 0x69402c84450fb6 0x41405480c3019e) (w 0x8604e80210206 0x2d6a04ec29501ed 0x83c76c40cf9912 0x167c2d085fd0d2a)) (q (w 0x361c3ee40f78c76 0x1dec23a823d01ee 0x12c42198bcd0eba 0x1f641d7802107ba) (w 0x1f2c22187d10782 0x110c3e889bf00b2 0x2e1c01084b100b2 0x110c3e880210962))) (q (q (w 0x13647ae402180b2 0x19cc34a8b031d72 0x193c24687dd0c76 0x16623a80210fbe) (w 0xebc18884a50f95 0x19e435a40f78eba 0x141c0a480f6834b 0x110c2678a510b12)) (q (w 0x104401087df0c9e 0x1643e840eb81d6 0x2e6a02cc47501d6 0xfc42228c290cc2) (w 0x83e24b887e81ef 0x15ac4db40eb81d6 0x13c39e423b8a2e 0x243a1d4c0b1005e))))) (q (q (q (q (w 0x5ec53e43dd8716 0xd0c2f183110342 0x104603a85630f16 0x1abc6738a3f1045) (w 0x37f435244a58962 0x33541c3458994aa 0x14b629681108b3f 0x163438681e70df9)) (q (w 0x57401585270a32 0x2eec28c45e385fa 0x146601581e30a7e 0x10bc21486091cbd) (w 0xc2404283868bf7 0x201403487e4810b 0x9bc13c86cc8cb7 0x3904294426f8492))) (q (q (w 0x145c2378aa504ca 0xfd4312800d0c82 0xcba05ec0bd07f2 0x152c14683a701f2) (w 0x145c12480130fe6 0x99c44e42658caa 0x9bc07080b1154a 0x18bc15882af04ca)) (q (w 0x92428b8655017a 0x38444e40bd8c82 0x5cc29281f704e6 0x92428b819103ae) (w 0x99605e80190c82 0x99412480b10519 0x7dc13942658caa 0x7de32081730a4a)))) (q (q (q (w 0x7dc0eb80f51cc9 0x145c00c80bd04ca 0x22744fb40bd8492 0x2ab2132c64102ee) (w 0xd7413981d707f6 0x1494197889d0b3a 0x99e320800b02ee 0x2a0c34c8d950a45)) (q (w 0x39942eb82d30b32 0x1fcc2a5805d0656 0x19041248655032a 0x1d4a137c5170f2a) (w 0x2f4137873d0256 0x1d5c0768cf884df 0x99439e87530e82 0x145c147898b154a))) (q (q (w 0x1213cc0bd0492 0x1fca0b6c87502da 0x6440a785d1065e 0x5dc44e827305a6) (w 0x92428b826f0016 0xb2c0eb426f8c82 0xc2c0fb82730b56 0x99c2948525113a)) (q (w 0x55c0ca82f702ee 0x19542a58549029e 0x2f432082490a2e 0x2fc16988d684cf) (w 0x9bc69886730b9e 0x190412485170f2a 0x1dd429240bf84ce 0xfec1ab85ab123a)))))) (q (q (q (q (q (w 0x145c32a89550c5e 0x2fc05e86410492 0x7da137c2670b82 0x92428b8173113a) (w 0x17414641f78c82 0xcae0ca87f305a7 0xd7612485170caa 0x141fdc5650f31)) (q (w 0x1d4c39b89f51006 0x2f41ae87f90e7a 0x11a4231850686bb 0x170c2f7862f0022) (w 0x9e422685ab055e 0x2274149830b04e6 0x5dc13285290a4a 0x19540eb826f06ba))) (q (q (w 0x99c32082490a2e 0x1fca05fc1f7017e 0x6442e88e6516ea 0x99c1248517017e) (w 0xc446e589cc817f 0x55c3c68789150e 0x2fe1248655017e 0x9242a382d3065d)) (q (w 0x2d1a132c5c30caa 0x1e6439b88030aca 0x5ec0ae817704cf 0x275c17a426f832a) (w 0x27d413742798a52 0x15340ca827919de 0x145c32080bd04ca 0x99632a80bf0496)))) (q (q (q (w 0x65417b817704f1 0x190428b854b0a92 0x195405f824b017a 0xb4e0a5874c84df) (w 0xd76320827902ee 0x2f412485170656 0x99432a80bf0496 0x33ec40140bf84de)) (q (w 0x2a3c0bd807513ea 0x5dc39b82f70f32 0x9e41ae815d02de 0x190428b80bf017a) (w 0x99603a8c508497 0x1e8413289c70e6d 0x17c418882fd13ea 0x2a1c3c285290a96))) (q (q (w 0x55c0e6879d159e 0x2f4125800f02aa 0x92e32086550a2e 0x9be32a832d12c9) (w 0x4416585c30b55 0x2d8418582730a4a 0x190428b82f50076 0x5dc4fa82668077)) (q (w 0x242c01d852902ba 0x5ec0c881f703ae 0x15346778549150e 0x2f432082490caa) (w 0x145c05f826f0496 0xa6434885aa8077 0xfdc0eb862f0322 0xc2c13980111216))))) (q (q (q (q (w 0x5dc2948525113a 0x92432a81f705ee 0x9bc12580bd0c82 0x2fc01d83270a2e) (w 0x5545028c808077 0x9bc125803b001e 0xee3208517017e 0x143205ec1cd0f39)) (q (w 0x2fe1d7833d131a 0x1514124828f19c5 0xac5d141f78076 0x1b8c38683050002) (w 0x263a125c6ff0dfa 0x2cd44cf82c70ade 0x19041248655051e 0x7dc01d8567017a))) (q (q (w 0x9e633d8a2c84cf 0x33d2165c6550dcd 0xb2a195c64102e6 0xb342b7433d8492) (w 0xb4c57182c7131e 0x99c19e8b890162 0x19041248655051e 0x7dc01d8567017a)) (q (w 0x1ecc09587b48077 0x99e7098cd883ef 0x212a05accff0169 0x2d440d886d129a) (w 0xb9409c80cf08ea 0x1104357862f0482 0x28ac133844f07e2 0x5740ca86550a9e)))) (q (q (q (w 0xec31f85170a56 0x14ac50f8179039e 0x33bc01d863f1e86 0x2d616980fb0a2e) (w 0x18b42268d4708a1 0x28ac07d80b5051a 0x2d616981950caa 0x16a40eb824f0595)) (q (w 0x19542a785cf016a 0xb4c00b81950a2e 0x3d0c29140b5817a 0x75c22685a9019f) (w 0x93c14b85410b9e 0xa3414186b30c32 0x73e28b86551db2 0x38c40b58b7303ad))) (q (q (w 0x99e32a856b1932 0x5c196805d039d 0x27bc41f41cf832a 0x2072166c8210f9e) (w 0x20ea19ec80d13de 0xd76415886f1422 0xb4c05a80bd039d 0x1f04178881a816b)) (q (w 0x143e741cf97d2 0x33a178c7cd0fb6 0x186466c40cf8c7e 0x20b4095883c88c7) (w 0x11be2a08db088d3 0x20b41da88e51079 0xcf400284a4876b 0x36c41da835d059a))))))) (q (q (q (q (q (q (w 0x73c17882411c46 0x3b64141832d052e 0x186405e8f210076 0x17432a8195051a) (w 0x18642cf82fd05a6 0x75c2d485170076 0xa341278ed91d6e 0xb4c02e8655032a)) (q (w 0x150435942cd817a 0xcb628b837d0a46 0xb341ba846f0a45 0x3adc0eb85a9065a) (w 0x3b641468619049e 0x65405e85170caa 0xb36169805d002e 0xa34196cc8911d9))) (q (q (w 0x65401d8655059a 0xb4c02e80b5002e 0x14940b58398859b 0x99c146837f049e) (w 0x118c2b585170caa 0x65405e805d059a 0x386a133c2d3002e 0x13ca166c3e708fa)) (q (w 0x6fa19ec497093a 0x34462f41bf8292 0x2bbc70086c286bb 0x38b46928aa086eb) (w 0x156471b437f8b32 0x1f8c13941cd839a 0x364200877b0c82 0x56c0aa81590186)))) (q (q (q (w 0xa545e1415b85fa 0x37342f0895c8733 0x6d4332817b0f56 0x18a47328d3d0a9e) (w 0x3fc08c862d07c6 0x139c2ed87c70faa 0xed625885ad0cae 0x289a200c4030811)) (q (w 0x3b46a387df0cca 0x1f443e387d50222 0x101c30283e308ae 0x19641fe82f1000a) (w 0xeec18a83110abe 0x100e1e083350672 0x383c06480d70d85 0xeec19a84010806))) (q (q (w 0xc5418d87c70faa 0x25041b687a6866b 0x81c52a436b86d6 0x1fba201c28b0803) (w 0x2f222bc497093a 0x2ba405e4463951a 0x12967738ee288df 0x128224fc49f1ecd)) (q (w 0xa7451744a180ba 0x72e26881ca8adf 0x36a2cfc1451e65 0x38c47d40db8c82) (w 0x178633c8c388b57 0x34320f5c3f703d5 0xfc44ea45ef8c66 0x18a60168e848be3))))) (q (q (q (q (w 0x22f20f7c63903dd 0x1574466462f8ca2 0x1a462aa8e668cc3 0x2b2a13cc62304f1) (w 0x190420946a98afe 0x1ab60638f028827 0xcca347c0750d1d 0x158c2c941d383a6)) (q (w 0x3f65a980fc8667 0x21622c9c1990bd9 0x21622f6c81d0ab2 0x6c2357c86f0aa6) (w 0x382a366c239052a 0x6c00b801105ee 0x19e462146e7961e 0x336c4da85268e0f))) (q (q (w 0x16346eb474d82de 0x39a43a6875f856e 0xf3c1ea86e68e9b 0x15442e0870712a2) (w 0x1ad2373c1c70d42 0x13240d981b904f6 0xc3c00880330cf2 0x5ac30083cf07aa)) (q (w 0x2f8c118859d1caa 0x1e120d9c5510dce 0x135c72b41b9839a 0x140d986a10372) (w 0x156476b41b387fa 0x157c43741cd9c8e 0x24bc7354231903a 0x19640e78d811dfe)))) (q (q (q (w 0x8c6118849318b2 0x140d9812b07ca 0x9ee00882d28367 0xc3e6d2871f0c1d) (w 0xf94002812b0461 0x8c421089f08463 0x15943e146e7802a 0xec3e5471f903a)) (q (w 0x1e5601d87aa8eeb 0xb2a3bac7750aca 0xbb423e830f0482 0xb5429788e5080a) (w 0x4ac38f89f90cd2 0xd42176c00507ca 0x183c25e82571642 0x37c3a887230952))) (q (q (w 0x27e43ba82ed184a 0x176c1f2866905aa 0x1c7c020852f0462 0x98c002812b0dce) (w 0x1060d980050dce 0x1d441a884bd0951 0x27f438f40df9bd2 0x142a885170842)) (q (w 0x1060958a1d0082 0x2f8c3a68d811ded 0x4ac2f683e50aa2 0x10400281b31112) (w 0xd4433485688083 0x19ac22a86888367 0x95e1dc89da8463 0x195c00980f90381)))))) (q (q (q (q (q (w 0x98e14782848383 0x18e42cc8adb14e5 0x125c24e8ed685ab 0x13446338a5685db) (w 0x4ac034882488ab 0x15a6611866488fb 0x24022f6c39113bd 0x2952090c1210246)) (q (w 0x14a2091c38f071a 0x394c0eb46e79aba 0x7323a6c62b049e 0xe8470284a30936) (w 0x15442cc8c930bf2 0x73662c8be30472 0xe863e180690f65 0x1e7610182070a79))) (q (q (w 0x143a3d3c4cb193d 0x1f0a3f1c50b06ee 0x1f0c2ba8633128e 0x1fe62e789548fe7) (w 0x21f624b849d1c89 0x21fe6e78627115d 0x2fea440cabf10dd 0x22041d98d85097a)) (q (w 0x192c43f887712f6 0x198443283170aba 0x3bc07882970fe6 0x20fc42c8e7f01da) (w 0x26b4224882f088e 0x1fce1a7881d0c66 0x6c243fc1cb107d 0xa6c0b78b3b117e)))) (q (q (q (w 0x104439429b8ae6 0xcfc40e48818fe6 0x21cc00288e5022a 0xe2c23b8b4c867f) (w 0x13dc43d84f50096 0x201443284291abe 0x35c440884d07ca 0x273419d812e8717)) (q (w 0xf94396886b0226 0x36f41a8412f800a 0x12dc259812f1a3a 0xcfc06b80c90716) (w 0x21341f2880510ca 0x213409e88731102 0x112c4e940c99102 0xff4210863301af))) (q (q (w 0x2132064c0c91102 0x12e44de8881027a 0x220442680c910ee 0x19e426e86b48193) (w 0xcee493881c825f 0x2c6c49e433f90b2 0xa8432289748717 0xfdc26d811887cb)) (q (w 0x21ae51d8b0488ef 0x292a43dcd7f18c1 0x3612440c3170972 0x102420283e707d2) (w 0x222612488f8910f 0xc92446c487105d 0x13e5e8873f009e 0x452168c2d11815))))) (q (q (q (q (w 0x1cba192c10f11ba 0x12dc259835115da 0x18643a647298e52 0x225e25c84028e5f) (w 0x1d7426287a916f5 0x25341dc83c30fb2 0x8421087c70faa 0x4f427c84f5071a)) (q (w 0x1e0a02cc7cb00b2 0x2324235843109b2 0x843ef867307fa 0x109202cc0590fba) (w 0x199c66044258c12 0xee41a083710d0a 0x1f543a486ff0912 0x12cc25b84b10f8e))) (q (q (w 0x1ada218c4b90fbe 0x11ae25c87df0962 0xa343d5863f0e99 0x16b429e817b02fa) (w 0x1f643bd81fb08d6 0x196421082f1062e 0x12e43ef86510ab2 0x5ec76c86b488d7)) (q (w 0x12c42ac85ad0a7a 0xc5c3288a9b01da 0x3b62262c4b90fbe 0x10c466085bf06be) (w 0x2a6c076846b098a 0x108454b87dd0ab2 0x1f7c25b84b1062e 0xee41a2435f8972)))) (q (q (q (w 0x1d243a586ff0456 0x12dc259835f084a 0x15643e387d50972 0x26fa1afcd29062e) (w 0xa42fd8b6309de 0x1c8460483430dca 0x41c1ee83b90d1e 0x21e4217860907d6)) (q (w 0x15643e387d506be 0x8644b84107862e 0x17ec1a28dd7079a 0x1c84372822b01fa) (w 0x1f1c3ea836b0b72 0x18142108a970fba 0xc5c29b83ed07d6 0xd121afc5590c12))) (q (q (w 0x1d2c37f822b1e92 0x34d2212c5bf0e92 0x9403286c10dc6 0xe3c56f834512f6) (w 0x1f1c3ea835f084a 0x14dc10283ed07d6 0x156430483170a76 0x16cc0be853886bf)) (q (w 0xfb61d884f6871f 0x1d1c1a885951b99 0x12a42ef8dd68863 0x12e433488d101fa) (w 0x1c743a7848908f2 0x1f1c3ea84f716be 0x11e425c86690a5e 0x13d404a87dd0912))))))))) (q (q (q (q (q (q (q (q (w 0x18fc560446b8972 0x1f7c09e846a898b 0x13be2b2897a88d7 0x1dac3ed87ab0f96) (w 0x62c442828c89ef 0x10bc07684f70ada 0x29542f681230b5a 0x12fc04a87dd0caa)) (q (w 0x18ac14c874c89ef 0x15b432a877b0c32 0xb2c4fe45b38316 0x16cc28b856d0842) (w 0x114c2ec45b38fb2 0x16341b985fd122a 0xa9422c8b9f1202 0x16b438482d70546))) (q (q (w 0x12a42018a550ea2 0x19a43e387d50ef6 0xbf413444a98fb2 0xebc2ec878b07e6) (w 0x1f443ec80410f9a 0x1eac3b587db0aca 0x12c4254828a84d3 0x51c3e582690a1a)) (q (w 0x2543ee87d10a5e 0x9a63ec84f70b66 0x18fc28b85671261 0x2543ee89410b1a) (w 0x1dac3ed80410f9a 0x85c10785c31b1e 0x1f343ec826908ea 0x1dac3ed87d10082)))) (q (q (q (w 0x15ac028847a842f 0x14621086550a2e 0x44415480ab0ddd 0x108c2138721061e) (w 0x29546aa86a70e16 0x1f54188854f0b5a 0x1f74334852f0f8e 0x92a055c517012a)) (q (w 0x1d4132836b1bf6 0x10440158ddc8497 0x1f1c5918a550b5a 0x2543ee8075033e) (w 0x9a63b587db0abe 0x109c08981210221 0xc64055817b04d2 0x1443d580750496))) (q (q (w 0x1f1c3ea855f0736 0x2543ee86550a5e 0x1dac3ed87d10082 0x1f2c3ef846b042e) (w 0x9443d7877c80a3 0x1414747820b0c32 0x145c6c781b50ad6 0x1443e780ff0316)) (q (w 0x1344228843c8157 0xa643978b82842f 0x62c055856d0a2e 0x1443e786550ef6) (w 0x3a8c30c82da8157 0xd0c17e80ff1706 0x1f2c3ba831100ea 0x1eac3ed877b07a6))))) (q (q (q (q (w 0x2b02125c5670ed6 0x166c3be8a4102ea 0x46471e861707f2 0x159c13780bb08ee) (w 0x1f7452a84b10a2e 0x8412585471562 0x160c2c4424b8b5a 0xc4417f82150436)) (q (w 0x25645728d670bce 0x1f543e884510782 0x1d43b580210f9a 0x3fc1d642698f96) (w 0x17dc3ee8a550962 0x1f6476d8269005a 0x843e685ad0496 0x1f6c3ef80510f9e))) (q (q (w 0x92e3b580ab0f56 0xecc3328453087d 0x153c5c1831109de 0x145c32a87c70faa) (w 0x1f2c3d5876b0fb6 0x199216dc4e70f9e 0xc3e1d985e51b9a 0x163408c86170a55)) (q (w 0x1e2c2f3831105fa 0x67c0ae830f068a 0x4c416d817b12ba 0x139c2fb84b101fe) (w 0x1f1c3ea826914aa 0x123c3d580750a2e 0x843e687750f96 0xb6e3b587db0f9e)))) (q (q (q (w 0x373418885df09dd 0x1f1c3ea8665076a 0x1f2c24786690f56 0x1f6c3e780210f9a) (w 0x92c16d85b50ed6 0x139c3ef80510156 0xb3407e8a68861f 0x3fc2688131022e)) (q (w 0x123c3e385f7061e 0x1f643d582db0b6a 0x843e6824b0f96 0x2ac3ef80510f9e) (w 0x26fc188858281fb 0x1f44228848512b2 0x1f343e587ab01fa 0x1f7c02887cf0042))) (q (q (w 0x3f63ec876b0156 0x13c469f86e11a39 0xc042a7858302f6 0x256457285b50622) (w 0x1f4422882690782 0x1f6407e87dd005a 0x145c32a87c70faa 0x1dd43e587ab00ea)) (q (w 0x1f3c01087cd0496 0x2ac3ed87df00a2 0x48c21840fd8ed6 0x2a840b287dd0dc2) (w 0x5740ec82ff0602 0x67c0d084ef0686 0x152c2a4817b0622 0x1d407e85db0ace)))))) (q (q (q (q (q (w 0x145c12587cb0eea 0x1f3432a87c70faa 0x1f7c02887cf0042 0x1dac05587ab0fb6) (w 0x2ae31c89a880a3 0x1e6c0b5818d0ef9 0x94446c856b0476 0x364449f86190c56)) (q (w 0x1a8432a852f0ef6 0x35d207ec18b00a2 0x8bc0f6807d0066 0x3bec0b581b1196e) (w 0x62c677856b00ba 0xa54028877b01fa 0x3f62b3862e80fb 0x67c1d983bb0bc5))) (q (q (w 0x1403a84ef04ca 0x152c188817b0f96 0x19543e387d519ca 0x1f6428b87ab00a2) (w 0x1f3c3ed8a970fba 0x99a08bc07d0ed6 0x4c00587d10bc2 0x1eac188832f12b2)) (q (w 0x14407e87d900fa 0x27a2005c7cb0ef6 0x275c7a1877d0cf2 0x6540cf815d0a52) (w 0x1d400583d302f6 0x195408b85cd0f96 0x14407e85170f56 0x1dac178863f0ef6)))) (q (q (q (w 0x3d4146411780fa 0x59632a877d04a2 0x2d471e832d0595 0x2cf2009c01300a2) (w 0x59400984dd0286 0x164c3ae85430b9a 0x3f43ec81170f96 0xbc431f877b00a2)) (q (w 0x4e03e87ab0ed6 0x18fc7a18cf51c79 0x1a1c0928126816b 0x49e3ee858d0d0a) (w 0xbf45728c4b0fa1 0x255405a81270a56 0x5744f486670cf2 0x6440ca819f0efa))) (q (q (w 0x1954009854f02f6 0x1f643e580750a2e 0x14407e87db152e 0x1dac178863f0ef6) (w 0x49a009c07d0f56 0x1b6429586c70cda 0x34fc0ae82150436 0x153c0bd819f12ba)) (q (w 0x1f6428b87d50b9a 0x7c03a863f0fba 0x189451f40b5861a 0x49e20b841d089e) (w 0x30c0178a150229 0x16b45404127824e 0x84c4ae85e902f6 0x16341c08379024e))))) (q (q (q (q (w 0x1f2c03a876b05e2 0xa8c1f18cd2824f 0x5ec13c8a2d126e 0x14bc0ae8175033e) (w 0x7543e841658a2e 0x49c71e8679147e 0x2d40b2852b192e 0x19543ea8013061a)) (q (w 0x164c3ae80750a2e 0x2a5c3ee87d90f96 0x14407e87cf0fb6 0x1dac178863f0ef6) (w 0x1ada009c07d0f56 0x4c2a0800b074a 0x3f476d8051022e 0x1443b587db0ef6))) (q (q (w 0x255449b400b80fa 0x1dac3e4401383ae 0x1ccc21a885e816b 0x256427787d1099e) (w 0x2c3e587d90622 0x1f6c03e87ab00a2 0x3fc399407d8ed6 0x14400584cf01fb)) (q (w 0x11442718dc6822f 0x2d43b5807d022e 0x1445ab80510016 0x2e005805109c6) (w 0x1f3a028c35f10f1 0x1f618887ff14a2 0x2d60fe82010a79 0x1224278836d0d09)))) (q (q (q (w 0x16424387cc822f 0x1f2c1e1851f09f2 0x1f6c09c81430eba 0x16454b41278ed6) (w 0x121c24687cd0fba 0x1f6a0b2c76b0fb6 0x2c3e9876b020e 0x6362288438820f)) (q (w 0x4d4049808f0662 0x41c3e7805901fe 0x12c41e183c10eba 0x2c0b284f509f2) (w 0x4f4093876b09ce 0x29d43d540598f96 0x1f6c00587d30ab6 0x29d43e841078ed6))) (q (q (w 0x83c286412780b2 0x108417884d718c6 0x41c0058147114e 0x1dac3ed80590fa2) (w 0xcda0b2c1270f56 0x1a1417285190426 0x143404d8475056e 0x12c4028409b8cd2)) (q (w 0xc5c330897b0136 0x1f7c45380410bb6 0x1f743e9814702ca 0x41c09387ab005a) (w 0x1f6c00580590fa2 0xd92028c7cb0ed6 0x84c5cf81a102f6 0x26c58082e48137))))))) (q (q (q (q (q (q (w 0x29d407f87ab00ea 0xb43ee81070ef6 0x843e687cb0fa2 0x26e02c80510f9e) (w 0x5240698c690eb9 0x1f4404d81078272 0x843e687cb00b2 0x1eaa04dc0510f9e)) (q (w 0x1f32093c26b1ca6 0x395c2e3812701d6 0x133c30986230d6e 0x1f3c04d87df146e) (w 0x1643e8877b00a2 0x1f3c221885e80a3 0x3b43d58a9b12f6 0x5ec536828d052a))) (q (q (w 0x189c29b853d0c12 0x1adc711807d0b5a 0x3bf43e587d90ca2 0x1f4400587d300a2) (w 0x1f63b587db00b2 0x14f40768ba90af1 0x1f3c3ff8a1900aa 0x14477e80211016)) (q (w 0x1643e8800b0fa6 0x1f2010c76b0fb6 0x1f4401087df09ae 0x41c3e8402180b2) (w 0x1f2c01087cd00b2 0x2ca41f383aa80ab 0x124c5118d330646 0x1f624787c701a6)))) (q (q (q (w 0x16b44058c5d0fbd 0x2c02880590fa2 0xb403e87dc8137 0x3bf43ec80590fa2) (w 0x1f2c01087cd00a2 0x1dac3ed800b0fa6 0x84c02a82e680fb 0x1f7403e83350bd6)) (q (w 0x1f3402c87d1005a 0x26c3e987cb0042 0x2c0288efd0fb2 0x44202ac76b0fb6) (w 0x135c39980ed01a6 0x15e403a81e10fbe 0xbc402a82950f56 0x1f443e580210f9a))) (q (q (w 0x2c0288efd00b2 0x17a005c76b0fb6 0x12dc278402198c6 0x7e45454051876e) (w 0x166036834680ab 0x179c2f581dd012d 0x25e4c7800a80fb 0x25ba04dc2cf0015)) (q (w 0x134c5bf40eb86de 0x38402741078992 0x190c66d815310d6 0x5bc3d28b3b117e) (w 0x2d1c40e404f80d2 0x21ac0ae87c30e3e 0x36a2093c64302f6 0x2b8c09381659d12))))) (q (q (q (q (w 0xa3c3d28643131e 0x2fd40b241278492 0x20720b2c249051e 0x2e143e181d980ea) (w 0x78638f87c302ba 0x9c20f6c0e116d5 0x9240c781ed03c2 0x49c0b2828f0c86)) (q (w 0x9d45fa8e88824f 0x21cc3258249051e 0x53400b4127824e 0x110c650414d83d6) (w 0x69632681a482cb 0xe5c4658e7912e1 0x22520f0c28b0d4e 0x7b626b81310a06))) (q (q (w 0x289a01dc03b0015 0x32441741f994a6 0x364687420f907e 0x8ee75e8764845f) (w 0x20aa125ca3d1031 0x2c9a133c0690256 0x31472642698576 0xb0c246890c84d7)) (q (w 0x9e6437827593c6 0x375c35f8373095d 0xb0c4238d771c42 0x2a165c00b01a2) (w 0x9146d942cd851e 0xb6e30689e2859f 0xb4a178c28f1111 0x395a186c10101f2)))) (q (q (q (w 0xb0c6eb430f899e 0xcd6037835c865b 0xd7e42080411061 0x2c4f182450595) (w 0x2a165c8d302c2 0x10441243659a36 0x2cdc00543a5906a 0x2e2c3af857a8757)) (q (w 0x1d8451c835c875b 0x207c52a85ad075a 0x143400584b109ae 0x29d40a387b11a36) (w 0xf54016881d0f0a 0x3b5a1dac819093a 0x1ec21dbc5e1189a 0xedc40f8a750596))) (q (q (w 0x203c016881d0fc2 0xed40a38d1b0016 0x3b5a165c7851032 0x110c52c821102ca) (w 0x35bc2c2879882cb 0x5341768ed7098e 0xbb61f884430cae 0x2ca410980c509a9)) (q (w 0x16342fe810b0432 0x1ec45f18a391282 0x204c3b088150fc2 0x1634196410b8cd2) (w 0x8e40a985fd0016 0x11d400f881f0216 0x3b43cc81d3074e 0x27c6b78a510a0e)))))) (q (q (q (q (q (w 0xbb41e784cd18da 0x195c016881d029a 0x52409c83f10886 0xd5c463409f82ca) (w 0x110c1f8809f06a6 0x207204fc8190596 0x42e406802d1b02 0x42c0a6cafb0015)) (q (w 0x27c4068041101e 0x54e43389188217 0x159c2cc85a30c01 0x27607f809c82cb) (w 0x50c5c588eb1591 0x454030809d0a66 0x1e141f8811901a2 0x376a0e9cafb0016))) (q (q (w 0x74c406845101b2 0x195c07f8afb0016 0x12c425c83af101e 0x204409e84f509f2) (w 0x74c787881e83a7 0x124446141d38f0a 0x20543f087850f62 0xa5411c80c08433)) (q (w 0x45407680430432 0x34409e8785021e 0x74c23a82470016 0x78c13040439022) (w 0x74e1608dd70183 0x10c10cc2751039 0x42c408824b1032 0x2cdc09689fe848f)))) (q (q (q (w 0x203a165c28f152a 0x207c57d8d870972 0x2074123800b0596 0x92c3c288110086) (w 0x49a021c10b1032 0x13e41f820f009e 0xb847528ab71835 0x91e23e8834824f)) (q (w 0x1b3a125ca7f1065 0x42165c25d018e 0x1fcc42642ed8616 0x69626481a4874f) (w 0x2c721dac3250e51 0xede1e085bd01da 0x25640e8095101d 0x18d41f884450829))) (q (q (w 0x104615987bc8787 0x312a20ac1430269 0x4477944238b9a 0x10fe10e81a28863) (w 0x9ee00d801704f5 0x10c2235c66f0cc9 0x16d46a24477802e 0x11f6230827a88f7)) (q (w 0x124624d84a304f5 0x2a254c14708a9 0x1924519429f853e 0x1d6c4d58ea8895f) (w 0xfdc26d8ef08993 0x134e157867e87ef 0x1e9c1088f0109e5 0x28743e14211828e))))) (q (q (q (q (w 0x22b43d944d58256 0x2ae412944dd89aa 0x14b2129c44714ce 0x10e427980ed037e) (w 0x2c22380d9095e 0x7ac5a741bf8ade 0x94c3d981bf0196 0x111c62484d10952)) (q (w 0x299c26e87b50c92 0x2cbc2f541bf828e 0x6fc6f387b683d7 0x1ecc2438a3d0f7e) (w 0x1edc49387b5088a 0x1efc53387b9037e 0x293a129c7b1147a 0x1acc75c85ad0922))) (q (q (w 0x94c3e286450ce6 0x1ec41e08a671d9a 0x28f43df81bf0f6e 0x12a40ea87c28953) (w 0x28f43df87b30f62 0x1354254c1bf0f6e 0x82c49c82e6895f 0x3464313893312aa)) (q (w 0xf0427186370d6e 0x1f1425787b50f62 0x28f43df877704a6 0x12a40df87b7090a) (w 0x13746c0800a89bb 0x2c243e144dd8952 0x1ed412987c509ba 0x2c243e244dd895e)))) (q (q (q (w 0x13de25787b504a6 0x1d6c177867b0465 0x261409c814105ca 0x13dc3e1822f056e) (w 0x1ec426e829d0016 0x1f1425484af0f6a 0x28f43df877704a6 0x1eda129c1bf0f6e)) (q (w 0x25f214ec1bf027a 0x6fc3db8485147a 0x18d44e942ef853a 0x12a612982ef0f66) (w 0x32ba257c52101ed 0x12c44f380f7171a 0x1a043bb848d09ea 0x12a414e8a670f6e))) (q (q (w 0x3de17787b3037e 0x1f0a0dfcbdf110d 0x3de12980f712a6 0x2f8a129cba10871) (w 0xa762a881cf0c5e 0x2c243da806903ed 0x1cda0fbc0f70f82 0x191c12480f917ea)) (q (w 0x9d4005828f16d2 0xbbc61687b285df 0x9d40058b6901da 0x2a177c1f70f86) (w 0x27dc5f944a995c6 0x191c12489ff17f2 0x9d43d9800b051e 0x1ed40fb87c3143a)))))))) (q (q (q (q (q (w 0x189420d41f785de 0x7dc3e242ef8c26 0xcac56382e483ef 0xdf40058991056e) (w 0x1ecc2568a0d01a6 0x11d431186670cf2 0x1adc35a87c30886 0x193c35c850f0a1a)) (q (w 0x7dc3db8777099e 0x144c48e432b8f8a 0x108c3dc85791a5e 0x103420787b117d2) (w 0x143c286849d067a 0xe8434087b30bb6 0x1f121bec7c10082 0x10360fb87b709ae))) (q (q (w 0x103435b85ad06f9 0x1edc19587b50f8a 0x2df2195c0f703ee 0xf5c3ad89ab0276) (w 0x3274097862509e6 0x193c3d88be9146e 0x1f0402087b5099e 0x1f140fb87b701ee)) (q (w 0xdf619583af0bb6 0x388c0ae8f4315b5 0xa3c00588d30bc2 0x84c2c682e70c7e) (w 0x1adc2d685eb0bce 0x13f41d787c5193a 0xe842ed8be90656 0x3dc3e084430f6a)))) (q (q (q (w 0xdf43d981f70f6e 0x327419e88aa881b 0x103419581f70f6e 0x51c3e2837d0f66) (w 0x3482195c1f70f6e 0xcf43dc850d062e 0x51c26b8c6316ae 0x1ed419587bf0f8a)) (q (w 0x7dc4d587b70886 0x546309815086fb 0xdf4626833d13f5 0x3dc3e08777053a) (w 0x1efc3e281f70f6e 0x1edc10887b10656 0x84619587bf03ee 0x704286811d03d9))) (q (q (w 0x189427983d501fe 0x28dc6318b57025e 0x17140e4864f028e 0x1043da84cf0eee) (w 0x3dc3e082110f66 0x1efc3e281f70f6e 0x36e4492411d8656 0x1eec069899d090e)) (q (w 0x57415b82d483db 0x2cc42f541f785fa 0xc446d542118b6e 0xf2c5cc870f0232) (w 0xff43dd87ad027a 0x1ec41e085db17d2 0xfc425880f70f82 0xa7608e86a113ce))))) (q (q (q (q (w 0x50c0518bc100fd 0x8f41ac8329073a 0x136c1ec80ca85ab 0x1740a181350146) (w 0x8f416a833100a6 0xc443d883590992 0x12ec0f687b280a7 0x28e09e81f9053a)) (q (w 0x279c0028d870741 0x47402986a10f6a 0x1efa029c0f70f82 0xc443dc80530146) (w 0x143da4053823a 0x39dc4dd40a38f66 0x12d425d8351122e 0xbfc180806519ce))) (q (q (w 0x1eec1e08341068a 0x2502065c11d0f5a 0x12141b5882916ee 0x7b625d84b50cd2) (w 0x159c0f68ec10f85 0x1ec408e87bb0f5a 0x25aa16ac7bf07fa 0x1f0c52a89410b5a)) (q (w 0x121c27883af02ca 0x1efc11e82d50ace 0x1ec426487770196 0x14e188811d00a6) (w 0x2a065c4e315ad 0x93400541659362 0xb563c0800a849b 0x1192194c61315b5)))) (q (q (w 0x1c2c1a8432b8c7e 0x1bd420185b7097a 0x1b2436f81631bde 0xacc07880ef0e5a) (w 0xac469433d8cd2 0x1b420184270686 0x109c1b58d588683 0x70c38282d70516)) (q (w 0x116412186928387 0xcf41a081c30576 0x19a41cd855f0566 0x1ee20e1c0f101de) (w 0xa0c552817b156a 0x1f042af811d051e 0x28f81ee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,66527433515093),(4,136349576364152),(5,1474612),(8,119860593524869),(9,631423173033954123608208277666),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(16,140203907670230),(22,2072801),(28,73752592523266994365309061),(29,1892404),(30,139649050722388),(32,123703179010133),(33,8121090120),(39,1135024765989257337),(40,508960090381541455),(41,7342560803254914687016),(42,15905955972),(44,468418346611146757),(47,1148550411634524366),(51,3837251556495415623687),(52,139102516093015),(59,896276805966422054),(62,2292184664061653044441381033279504),(64,11275468937),(65,14228553877),(66,71334740884036637108084869),(69,9335034403677772824780),(74,1040449173747368008),(75,103915527094324),(76,1013431976714698897),(77,16980090932),(78,122060220719273),(79,1013427022267809864),(81,7896161319035788394536),(85,1139548159443697837),(86,1751951388109856789),(90,468430990793383983),(91,10773137257317103992836),(92,8191336255711127724174),(93,132506655056079),(94,1966243),(95,68010268698528071260086292),(96,490925348289355796),(100,138546787311701),(101,9408947495605785428130),(102,50583239565331),(103,8707908162163903733966),(107,9408961008054539305172),(109,1062973771169046661),(111,8275537588913694137928542201675842),(116,140204444623032),(117,68727664648261),(123,16711483432),(126,140203840487639),(131,9408852910117939150934),(133,123703179214920),(134,12095970222088),(139,563017030140936269),(140,122060220809414),(142,11275321384),(144,69827377242133),(145,69827377635407),(147,631422264752980255169567801478),(148,123706333732884),(149,16979255381),(151,17114775771),(153,455600322021252319438061625414),(159,68725986893841),(165,80273342496881),(166,1761332),(167,130857454854319),(168,1130524467044843668),(169,144297005627682157265778081338262139756562),(173,734155464442945557),(177,1315075283132653572),(178,16711335988),(179,8389361717),(182,9372062951427111821353),(188,810742502202318980),(192,97926828689894800309157892),(193,1324114368627269638),(198,74961665957369359715844246),(201,1080995317645107374),(203,1035923583082487942),(205,140200080990231),(210,140203236532443),(211,563012082338439200),(217,21104030014092484674631916113218715694),(218,1144046262251012265),(220,89618654371945),(223,2292174759634423089817366191833094),(224,8486502191235264528531),(225,172884214037722247280383321855958570041367),(229,15101255893),(230,1139537163857109097),(231,136355549347945),(232,103915861745684),(233,572025875709927444),(234,68727060832329),(235,102266259734690),(236,138546786934793),(240,172884214057994753363831403212948371882028),(243,563009333156831302),(244,9408970003156481360032),(245,38387896287285699439886383),(246,172884213855163229082874416880382829445186),(247,9335137995813507465384),(251,1139543201506893861),(252,4685981958661636603974),(263,138552828133500),(264,4685981958661032509487),(267,614092616651671163400881750166),(268,138544975249461),(272,33853833920188962826453008),(274,103366442426513),(275,40134791921671),(277,1787969188669833225),(279,563003285440004149),(280,68725852823612),(281,102266460979345),(285,7895855035226115088404),(287,68725181480980),(291,1139537163924217958),(293,1139533865389334624),(294,12013690932),(297,74961665957369359648735382),(299,436895898267099168),(300,8191282202070238806160),(305,135252078379174),(306,544975691784421417),(307,1139542655241158743),(308,68725651234869),(309,2150175607069896720337864400879620),(311,1044962122311327879),(314,8389402677),(315,5030646720749089049756153724919879),(316,1135039055009685557),(317,131956026753228),(318,1130516766235164815),(319,9076798001593164652711),(320,67625804152854),(321,12349390998),(324,118209849376915),(325,69827377741886),(327,54710092119172808916410408),(332,74357830281905344559308966),(333,1085467027341361314),(334,7859069642266584539176),(335,136901614182452),(339,68726725271643),(341,140204444467350),(344,9076897086833086128283),(345,563017031214342189),(357,19949489871648497523294214),(358,1515572),(359,549493036447866899),(360,1148557009576460461),(361,131951194325124),(362,136901815214132),(364,14966300769),(365,8389287989),(366,6376087637),(373,80273342496835),(374,119860593467525),(375,1130522268021588116),(376,118209648050326),(378,887298196832829572),(379,896305396087570564),(380,950348591616016516),(381,124804368744580),(385,1459208065542299652),(386,1459212463857246212),(390,131955824976004),(391,9408924968811555553442),(399,56631157776391),(400,12027664488512367419398),(401,68727060791341),(402,15089828501748629897236),(404,138004548583588),(405,8892371094902989766861),(406,69827377856565),(407,117661570228358),(408,126457663250566),(409,65799361937179488204363274760380432425),(410,3557105681),(411,544975690307805220),(413,76167012667224843346518103),(415,76170812710020874381303895),(422,73752592545788292178264270),(423,2040024),(424,15053020595190753755202),(426,923326993851793540),(428,15436669071),(429,932334193106534532),(430,3556909064),(431,9371959417022582866041),(432,986377388634980484),(433,563003286044237904),(434,132502024093748),(437,4686036001855420047430),(442,14647106643979600658450),(447,9335151512112766623956),(453,18777495616067495370434128510565220356),(455,4169432591651031081001),(457,38387896246746154290192452),(458,38387453479846891496267846),(460,135251877028009),(461,572019280922140745),(464,6198664521646495924264),(465,119989724897865631441428550),(466,8486515701484524347494),(467,138555176222816),(468,954846144130785364),(469,1148550411030118452),(470,8892402623944108007549),(474,2535581006945450578922960612229140),(475,4990007617582793154327145496256544),(478,876630),(481,1121517267924459716),(483,139648111247486),(485,62128917159968),(486,2271892347914856037619194541916176),(489,127558852591782),(494,468430991934496847),(495,2150173129678439523142843855552528),(496,572019281593229374),(498,17114800297),(502,436900846203641888),(503,14351972260597132320786),(507,1126020867820282043),(509,5387052824449145184297),(511,4169428079254102941764),(512,572025878461538351),(513,69827377741871),(517,4686036006805034360880),(520,170161456479584663999728471862468642512942),(521,584376011005927966967250436260),(522,122055858200718),(523,990910679573102740),(527,25995041365457279079464964),(529,140203236532431),(530,1405099412452998472800808536927540671334957074),(536,8043730788922128744582),(540,999917878962077846),(543,4169432557562009624584),(554,1013428677844246688),(555,9150598491986426708088),(556,68726724984891),(557,53332421533776),(559,572007736318550042),(561,127558852305022),(564,1139547059529613432),(565,2576170584953502769928000296812610),(566,9408956502255955804280),(567,16980148387),(568,139105066508434),(571,981900731069595794),(573,2576175538829833561149505236582446),(574,1080986520948162764),(581,1107988874775642287),(583,563012081533165641),(584,1139542661952872654),(588,8892393607403165769904),(591,1139532216055480416),(592,126458401448087),(594,1080990365681393769),(595,1008928926910283980),(596,9002857885867223064628),(597,572010485164662857),(599,9187469458837174001826),(609,10883907802547464847366),(610,1085497268072259748),(617,1144052860663316669),(618,92364815900712),(628,9335065929424987127954),(629,1013430876867526816),(631,544979540276461609),(633,981897982156013608),(640,112162870763652),(644,140202833838288),(648,1085491219751690385),(650,26106183779),(659,129757942939812),(662,92368640589844),(671,1639371844329447468),(692,2150173131189781296628164591108116),(699,131400163369054),(701,1085498367919530129),(704,414377898989232148),(707,554003234286264358),(709,4685981958661636603942),(713,614092012815491228047604260881),(714,1639371844329504812),(715,1639378441399271468),(719,123708950888593),(720,9335151512112028041378),(721,139104395600034),(725,1044952223887827077),(735,13503584177088541343790),(746,1080995317645164718),(747,1144046262788145326),(752,17114603739),(758,69827377619015),(759,136905708413144),(760,1013428127954141332),(765,88859885128365020432351272),(776,1085491220020134033),(783,14161477798),(788,123706400538736),(791,1148550411701772450),(803,17114243207),(813,558512880086581315),(815,16712106200),(816,463918595274473513),(817,136904768684216),(818,262472306053458114634320543810),(839,31435871780660139847598089),(840,4685981958111545188425),(845,139104060407996),(847,46733271146546),(852,33854018585804027250196524),(854,3557064723),(855,9298240003512342618217),(859,17114710238),(861,631424986976148929156377477270),(862,2804229396311381688324),(863,1751936540138848260),(864,1769950938648330244),(865,1787965337157812228),(866,75264524619575474135564420),(867,1751958533056086060),(868,1823994134176776196),(869,1842008532686258180),(870,1085495064887869604),(872,3186967),(873,3252503),(874,3173137230899041058820),(875,3350807),(877,3219749),(878,3252517),(880,3350821),(882,3252519),(883,73753035276651610053574804),(885,3350823),(886,1769972931565568044),(888,1783483730447679532),(889,153825244208539188248218461430575914139692),(890,1819512527466643500),(891,1842030525603495980),(894,14352044320389790793794),(895,14499618272979467206722),(896,14794766178158820032578),(897,73752777022235678772707524),(899,1148550411634614491),(900,3350847),(901,4612235519711716900941),(903,3252549),(904,3318085),(906,3187015),(908,6632662411320140293001569326694466),(910,14942340130748496445506),(911,1134999473396588649),(912,14610298737421724516418),(913,27381252195),(914,3837206520499544596488),(915,3318111),(918,1842020080779714564),(922,80273342496875),(924,14429913266),(925,563003284903239712),(926,954843394345042004),(927,1134987379439861884),(928,1143994578694602878),(937,963850593599782998),(938,1035908187637710950),(939,1008886589873487968),(940,127005942448278),(950,68726724976693),(956,9408979023553701060770),(959,2292174757518692216020673917165634),(963,29140346839060),(965,468418346611146793),(968,727940178934465571109608914953),(970,127004867723304),(971,1824004582758588422),(972,80273342496840),(974,468430990793498671),(975,1148557008704086178),(977,69826371149886),(979,1013430327178862752),(1003,32038674249289998237212676),(1009,1013431976446238880),(1011,2150098844208105591415719610859524),(1013,2150098844208105591415721020260358),(1015,1117012568181407864),(1017,138555177050236),(1018,1107989424330055842),(1019,119989097659022580941733892),(1020,9408970012505484394658),(1021,1085498367651094733),(1025,1116972980930379896),(1027,51683154124822),(1035,468430992672546863),(1044,563017030140862524),(1052,4169432579004164341805),(1059,47831507435527),(1065,508963938873499696),(1073,17114833121),(1075,468412297619251205),(1084,463922444504809545),(1085,8276203600957061104902096953032736),(1086,9298172444576103121020),(1087,1135030815450693718),(1088,55615273643698656868229193),(1089,463922444504735766),(1090,1071984270166614182),(1091,32039928803546089866297350),(1093,139104395944149),(1094,1135023662652203101),(1095,51682885394454),(1096,1148557009039884501),(1097,50583374045204),(1099,572025878663061551),(1101,138549270642784),(1103,1148557009576755388),(1104,136350247354464),(1105,508963935249285137),(1106,140204712886453),(1108,55616122297514336965156958),(1110,16711950549),(1111,140200082030742),(1112,1139543212446990532),(1115,4686036006804967399511),(1116,10804961288),(1117,1148557009576886460),(1120,16711868594),(1121,139104395952316),(1122,139104060145843),(1125,262470492037476332793191841836),(1128,572025879535558743),(1129,8389042212),(1133,135252279476371),(1136,136903426220201),(1139,69825498669118),(1144,572025879736934462),(1146,139104060407987),(1147,140202833264782),(1150,69827377766453),(1151,121504424476732),(1152,69827377725500),(1153,137997098647612),(1155,1121531561642492073),(1156,846777896760828064),(1160,572010484829143110),(1161,508960090515644448),(1163,32039670540121858879045636),(1164,2150190453584585897409895756611588),(1165,262470492258846274375257702404),(1166,76171329727821077353693380),(1171,4685981958111478079561),(1174,1099005867595432045),(1177,1098979476296319149),(1178,81919790981188),(1181,101166882226237),(1184,69827377856604),(1185,53332018872373),(1188,414377898519330836),(1190,508960090381426720),(1191,131948576833633),(1194,1148555905367113890),(1195,4169401049959085973511),(1196,508960089106333737),(1197,3557031944),(1198,508946893288841254),(1199,4169450606599229218833),(1201,309519165997576282116886855726),(1203,11073986613),(1204,53329065590801),(1206,8227819876156455968841),(1208,277331515939624790701357154348),(1209,4464621031974131597329),(1212,50583239688245),(1213,468418346611163177),(1215,50583239565348),(1219,544997683828957251),(1220,563009333223923732),(1222,10804690952),(1225,563003285440069692),(1227,382843355278901268),(1228,46733808017444),(1229,508963935249268753),(1232,53331213328425),(1233,5704515592),(1234,53332018798633),(1235,9408979025199143231650),(1237,92368641007625),(1244,69825297104947),(1247,6510329948),(1249,122606351818844),(1250,563003286044188704),(1252,477416199010238508),(1253,631424986975536369779006291990),(1255,140204713099502),(1256,29139809861637),(1259,1044959372659425413),(1260,572010485164728352),(1262,563000534983155732),(1265,8389042226),(1268,9224480056518695886995),(1269,53332153114644),(1270,53332153114677),(1272,1085494518151979170),(1273,9076811516241478590614),(1275,828761849185075333),(1277,1148550411231920273),(1279,17114243222),(1280,572013783632502857),(1281,9150598490336890331256),(1283,68010194893611054185111712),(1284,1148541614467514530),(1285,468414496642506790),(1287,563003285574426644),(1288,68725315903541),(1289,1085498367650930864),(1291,495453140528291910),(1292,4058752127208035762198),(1293,828761848111431825),(1294,8389320789),(1296,4169432575156477370376),(1297,68725181661204),(1299,572024230469492830),(1306,4058752127208505663561),(1307,140204511600855),(1308,9664012297),(1310,2040049),(1311,140204511772897),(1315,1117016417612955768),(1316,314470321470415540720478142508),(1318,136905708208312),(1322,69827377872990),(1324,8892344072205848141984),(1325,73753072152125359902728340),(1326,2150170654704944627616123445100548),(1328,4169432575156343152648),(1329,101166815174816),(1330,2150158270771006118243477641109550),(1331,2040039),(1333,1107986675549863944),(1334,140200082030758),(1335,126451958226985),(1336,1148557005549748384),(1337,139105000104124),(1338,16175079593),(1339,9371954865035115143209),(1341,572025879736934494),(1343,1139533859148005463),(1346,9076626842265591234710),(1348,626470506366942365417469247650),(1351,1085494518219325606),(1353,572019281996005459),(1356,4169459615997910327369),(1357,463918595878494230),(1358,4058752127208035786790),(1359,1108016912322150575),(1360,139104396042404),(1361,51133398310982),(1362,127005942522006),(1363,1085498366040318128),(1364,6789077416246576971784),(1365,4685981960860727042096),(1367,999900284091367574),(1371,1148550411634221218),(1374,15101001904),(1375,136905708413112),(1377,16711590023),(1378,1139534415213011092),(1380,139100905914530),(1382,138551150149807),(1384,140204243271859),(1386,69827377872958),(1387,9408947495606255190178),(1388,131949516365865),(1390,12617973905),(1392,131400163344446),(1394,4169432588350818648072),(1395,136903627808952),(1397,752191854459879465),(1399,2751725573),(1400,50583239294995),(1402,37480722203628425615786028),(1403,50583642480660),(1404,8892344054611380027552),(1406,9408979023553634287790),(1407,69825498669088),(1408,103912372674645),(1410,134153036538020),(1411,544994385696727110),(1413,77078356169943726322843768),(1414,40135731519520),(1418,572019282063188035),(1419,468400752277356551),(1420,16510263446),(1422,40134926139414),(1423,4685981960860727042128),(1424,16912310332),(1426,8389484636),(1428,8389361723),(1429,1148555359906676951),(1430,1117010915222388856),(1431,69827176046639),(1433,9999482888),(1436,1135025313731870844),(1439,468430992672219143),(1440,46731995906053),(1442,16980025492),(1445,16980025508),(1448,8818012098225100079126),(1451,140203907670238),(1453,9003002018100078477460),(1454,55615273684231603673088087),(1456,108312969494662),(1457,40134926139412),(1460,14429888662),(1464,69826370846779),(1468,1080933736537448515),(1469,68725651497020),(1472,12617949360),(1473,14429864102),(1477,16174776465),(1479,1761443),(1482,68725987065888),(1483,122408425186410819356295234),(1486,101167217787025),(1487,132503634845858),(1489,88859885123832280323784710),(1490,1107994921686712455),(1491,508967238012370989),(1495,69823657410009289765077124),(1499,47833655017479),(1500,807168341448901064183173947460),(1507,131407076188294),(1511,12349390871),(1513,17114833134),(1514,1139543209225240736),(1516,1008872844031746144),(1518,74357424381469331744276614),(1519,508963389319012425),(1520,572019281996005438),(1521,126455112474729),(1522,135805256892580),(1523,55615273720259850533527625),(1527,25994598643619853163036692),(1529,92369111253032),(1530,959367887847833733),(1534,140203236196527),(1535,1108011964318466216),(1536,2150158273491163044395282002681888),(1537,16443179174),(1539,572019280922157135),(1540,2150168177918503742550628840783876),(1542,131956831232041),(1543,10810269458237556883522),(1547,9408839377876164116642),(1548,846778996876394641),(1551,508963937397030929),(1552,563003285842878496),(1553,52232909922324),(1554,5704802357),(1555,9003002018649834406021),(1558,6510256150),(1559,6510313552),(1560,3557031958),(1561,6509994006),(1562,140203907596463),(1565,123709958095064),(1568,8892344075504718184593),(1570,9003074081740289319045),(1571,5839020054),(1574,140203907621071),(1575,9335151512112833724584),(1577,66525352976425),(1580,131956831363177),(1581,8120721449),(1582,17114710241),(1584,123314603042287727302688800),(1585,17114734799),(1588,40134322061329),(1592,14227628085),(1593,8892393607403165581487),(1598,9076838537839242788999),(1601,119859250946183),(1604,12080816263),(1605,4899127313),(1606,62128917299217),(1607,1130525566757953671),(1608,1148541614803255456),(1610,139104395690171),(1611,138554573168781),(1613,57179504140296),(1617,1139529467276435661),(1620,140204713058492),(1624,1108005919353659542),(1629,3911101603527679721492),(1630,118209446723734),(1632,140204511707358),(1638,9076626829063934615572),(1639,101167217795220),(1640,101167217803412),(1647,1144046262788145329),(1648,136349106503689),(1649,127005942497446),(1651,62128917299273),(1653,17114243095),(1659,131957436235919),(1662,1076422440597127248),(1665,135252481081510),(1666,3837386691974174916615),(1672,9003074085040837787852),(1673,2515298598248493286729032810381356),(1676,140204511797470),(1679,238718270792957957),(1681,40134926057492),(1683,5839044627),(1684,56630687899667),(1685,74961702850860256048349344),(1686,17114833118),(1687,4058752127208774099017),(1689,54432000286740),(1692,311992929976338370547801489474),(1695,88255421988844984502124548),(1697,563003286044188752),(1698,309519165997544756919495245870),(1699,9408852905719624155286),(1700,11342758038),(1701,508963937866604583),(1703,2515298598550982996049172416266306),(1705,1040455223477985427),(1706,69826371084375),(1707,17114833103),(1709,46733271195701),(1710,1022438075987951764),(1711,53332622811168),(1712,88253540411943916274876420),(1714,32038674249289998237229062),(1716,1008926177124515936),(1718,3837359658831538552840),(1720,549710667369995814319500083332),(1721,15906218144),(1724,4686022496006420889679),(1725,37480722203630075017445420),(1727,119687567288493311217205314),(1728,8389304373),(1729,15905980557),(1730,262470492295739760873408970758),(1731,8389402718),(1732,136905574064343),(1733,4026966066),(1735,15973802153),(1741,17114808558),(1751,4026966052),(1754,1139537711398051893),(1755,12617777201),(1757,544975690307805222),(1760,508966138500735047),(1766,68726725238869),(1767,17114808545),(1768,468414496642506788),(1770,279808000370424893023302664236),(1771,69827377856572),(1772,4169428084752600719433),(1775,1328598175166021636),(1777,6509723656),(1778,4685981954812607651913),(1779,62128917282889),(1781,46733808074805),(1783,68723436593188),(1786,572024229798355023),(1792,47831507533831),(1793,9408915964910768808070),(1795,4021858607171692167176),(1796,69825297096763),(1797,140203907670214),(1798,14610330271413866733609),(1800,1010193228048634083570570797104),(1801,140204243165363),(1804,382843355815747604),(1806,37480722203628425146023980),(1807,16510288035),(1808,29140078370836),(1809,17114808542),(1813,98966181159044),(1814,1099010816069132484),(1818,16912310364),(1820,1148544360964751520),(1821,103366442352689),(1823,12349390983),(1825,69827377356839),(1826,1135026966690889852),(1829,99517145039008),(1836,4169432591649823129647),(1839,88859885128367218314510359),(1840,123155436830816),(1841,1842008535035191302),(1844,12617949353),(1846,9113736524086650511524),(1847,140200082030615),(1850,1008905832266432608),(1851,1842018981268070406),(1852,572024230469156911),(1854,4685981960860726591535),(1856,131403988983958),(1860,138548599619708),(1861,2535563671855448907461402672087084),(1862,33853944816841031409844268),(1867,572019281995980887),(1869,9150661540731674001528),(1870,17114833007),(1871,4686017992406793510960),(1873,72846340961457692071968918),(1874,132503769096361),(1875,16174776489),(1877,495453140528324615),(1878,1139547610023633080),(1879,138005420900521),(1884,140204713099471),(1885,846778995399983249),(1886,53329065574417),(1887,382846104058011670),(1890,262463237818372264576912883718),(1891,139100570271889),(1892,1080995317645164711),(1896,15235219606),(1900,16845684886),(1902,4169459613796068098093),(1904,9150125554644139343904),(1908,628947897750361596845895303334),(1922,47830903455763),(1926,1116958681037275156),(1928,9335047913926496157736),(1930,139104932864213),(1934,135252279582870),(1935,1819512527668027438),(1937,135251071516723),(1939,32989308690452),(1940,136349106503713),(1943,727940178934488086356751859717),(1944,508963937866588197),(1947,69822255232231323395088406),(1948,1139534964834541732),(1951,4464621033075992297545),(1953,119861063303365),(1954,47833252274185),(1955,3837283095438514462741),(1964,1148557009711145122),(1968,626472924403049032666014458040),(1976,53331481927712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b414781c30015 0x1f0408e87bb0f5a 0x16dc0f541c381ee 0xcf612182ca83d7) (w 0xd0633482b30576 0xdf64328069104d 0xd1a0f1c1e31d3d 0x2a1ecc0eb0776)) (q (w 0x9c4005426d84da 0xa4e149800a84e3 0x2a163c2c70015 0x954072427384e6) (w 0x1036320800a81cb 0x2a070c0e10015 0x18f400540e381c6 0x106e321800a881f))) (q (q (w 0x2a148c2910015 0x5bc00542498492 0x5ce0b9800a82df 0x5e20bbc1770015) (w 0x27fc005417984aa 0x13264fb800a88cb 0x2b3226eca1b0015 0x2c6400544f184aa)) (q (w 0x13f65b4800a89ef 0x2a281cb450015 0x2e0400545059696 0x143e582800a8a0f) (w 0x2a28cc8a50015 0x2b0c005451f973a 0x14ce668800a8a43 0x2a041c2550105)))) (q (q (q (w 0x39d4005454197fe 0x151e552800a8a87 0x2a2a7ce390015 0x33ac005456f8fea) (w 0x1616734800a8b07 0x2a2c4ce4b0015 0x39b400545b3999e 0x1716470800a8b7b)) (q (w 0x2a2ecc2551b69 0x9540f744138826 0x178e752800a83df 0x2a06dc0db0015) (w 0x16ac00545f794d6 0x185e57c800a8b57 0x1b1230cc9a70015 0x954715463584aa))) (q (q (w 0x13a612a84e88c6f 0x322231ec6470015 0x2fd4005464184aa 0x98e131800a8c87) (w 0x2a027c04f0015 0x95404a4127824e 0x95614d800a812b 0x2a14dc2f10015)) (q (w 0xa3c00542f19266 0x20b453388248017 0x10fe2b0843e851f 0xa2c323c3970cc9) (w 0xd12337c6690d4e 0x8fa33fc1230bda 0x3604107423f8186 0x1ae6410802d0d27))))) (q (q (q (q (w 0x18540bd82770a4d 0x5742c685eb068a 0xf142c981a105fa 0x1cc530843f12e6) (w 0x157c2ed8659043a 0x35e420840738332 0x98210ec6691b9a 0x3d43a9427782be)) (q (w 0x84c575441181f6 0xa0c252826d0f6a 0xec206858505be 0x2abc04b82cd0492) (w 0x151c41a8a7b0962 0x83c3c6846506be 0xb342ed8147005a 0xadc11f426d8d72))) (q (q (w 0x104420684a90992 0x1ae412482cd04da 0x8fe016820f1042 0x8fc41d8d8106c9) (w 0x2084016820f028e 0x1c41ae423f8f1a 0xf6c21fc76504db 0x15ec2bb8840894b)) (q (w 0x14342c684b1020e 0x1d9423a86870292 0x278c13689dd0c0e 0x20fc16184a501a2) (w 0x32444204107805a 0x15ec25885ad14aa 0x1a1c0a4858d0a1a 0x278c13686070eca)))) (q (q (q (w 0xf54016883f0586 0x27c41d8107093a 0x27c43da4107847e 0x1e342ac8565106a) (w 0x5740768aa8894b 0x2d8c06182711916 0x12a603882cd0492 0x178c04b818504a9)) (q (w 0x5243b284a90f6a 0x41c20d83650272 0x8fc3c6809f094a 0x2534407409f9076) (w 0x35468f41079076 0xa945978a6484ab 0x375c6bc85e9054e 0x19a43858a5515aa))) (q (q (w 0xa3c0958834894b 0xfc431f834c8953 0xddc3f7434d8886 0x314782437788c2) (w 0x19e426c86b088c3 0x357c39044c98c9e 0x136606a81030d86 0x21322a3c02d14fd)) (q (w 0x1d9a2bbc82f10fe 0x1edc1e28295044a 0xf162af895d0bd6 0x21245c5826d0ecd) (w 0x3fc27e8811078a 0xb43c788331592 0x18a438f43c58aee 0x282c1d0457b8abe)))))) (q (q (q (q (q (w 0x17ac6038d7a8bc7 0xf1432d8d550bd2 0x18a42f1810a8c2b 0xf142a3884d0c2a) (w 0x29d40da86ae8bc7 0x151c42685e30e3e 0x3220dac6a1078a 0x15ec40e40c98256)) (q (w 0x1ce404e827e878b 0x3fc32b82951a92 0x7640d0409d89a2 0x21341e2809d0f86) (w 0x1afa04ec3fd041e 0x374031840707d2 0x1d0c3a287110606 0x17ac0b0836d0b2e))) (q (q (w 0x15840d0819d0bd2 0x3fc27e8dbb0086 0xb43f688330f6e 0x31a440840638192) (w 0x8b416f813901b2 0xa541128a850ece 0x2b2432b80ff09fa 0x18c016878f1066)) (q (w 0x81c0da809d0192 0x7ec0dd81ff0406 0x2760af8e0680c7 0x159432c85931075) (w 0x7662c684c4836b 0x20ca0ffc3730b29 0x80e1fe8485047e 0x3a2103c22905c1)))) (q (q (q (w 0x7fc3b640e9852e 0x9d441f41ff837a 0x892114cca9044b 0x8a4112c78d1592) (w 0x8a632885c10a82 0xc0e32882750a81 0x20fc18182750075 0x20cc3288229139e)) (q (w 0x30d416c88328453 0x20fc41d809f0452 0x20ec11485c917a6 0x2b441cc4229813e) (w 0x3a9c2b782250b92 0x27c32888330452 0x20f2112c83b0f1a 0x3a641d822501d2))) (q (q (w 0x1e34112c1470c2d 0xb6630386868453 0x584305838f0fcd 0xc0e130825d02be) (w 0x21d21c7c2151cb1 0xfcc23b4399865a 0x1745d243c587ea 0x101e25c8d8687e7)) (q (w 0xb34141447790ea 0x151e18684fc8a83 0xc961ba80c50649 0x10a22b7c48d10e5) (w 0x12dc2d8831d142e 0x12de07b87c08853 0x4722bdc2930c31 0x2c3df45978d42))))) (q (q (q (q (w 0xb34321822517e6 0x2e3d887770492 0x3241d045b18f6e 0x9b40a383648743) (w 0xeb42f1c7770eb6 0x1edc08e8a550b5a 0xeb63d883a11b0e 0x178c64581c30f7d)) (q (w 0x2a2f1c75b0f62 0x72c3da83a10586 0x37c38482d68017 0x70c40381b281bf) (w 0x1eb41d0811d01be 0x37e18b83130f76 0x6cc2f18c410f7d 0x11d406f84b10462))) (q (q (w 0x19a43448373028e 0xe8408e800b1bae 0x1ec418987bb0f5a 0xd9206fc1cb0f6a) (w 0x17a63bb87bf1b16 0xaa42f483410b61 0xe8408e800b028e 0x1ed418c87ad09ce)) (q (w 0x4422f4c7b10396 0x7ac2d8833901a2 0x1ec420184270abe 0xe8408e866909ce) (w 0x8c44b881cb0f6a 0x17a406f81bb0806 0x19a434483730626 0x1ec408e800b1bae)))) (q (q (q (w 0x1eb40e587b50742 0xf6c2f140df8f76 0x178e23a84b10a1a 0x70c21682db0b61) (w 0x1ed41d087b109ce 0x178c1d641c38396 0x51c06f81c30f7e 0x47400586690d12)) (q (w 0x37e0e587b50742 0x16c437a83190681 0x1efc2c885b70386 0x8c425f85e30e3a) (w 0x51c06f828b0d4e 0x2c6eb868906e6 0xe843d8811d0cd2 0x1eec27381cb0f6a))) (q (q (w 0x101c1d0400b8f5a 0x37e08e800b0f6e 0x1b1c5cb840111cd 0x12ac3a1874512e2) (w 0x70e0f286830b2a 0x3dc44a08689129a 0x1eec246813d1652 0x1ec408e86690f5a)) (q (w 0x1efa118c00b0f6e 0x1d6c5f782b71716 0xb6e3d6826d01a2 0x5cc1d78c7303ad) (w 0x11d42098f1109f2 0x325446186230c4e 0x1efc2cc85a314e6 0x26c00587b70eee))))))) (q (q (q (q (q (q (w 0x244a118c2310f86 0x1edc09e87b1053a 0x37c16d429d8016 0x1ec409e829d0462) (w 0x2fba005c00b0f6e 0x12da06fc0d1027a 0x1c64190400b8016 0x179c6e083c1077e)) (q (w 0x26a118c5530b5e 0x8c42c6869d1286 0x1814026802d0f6e 0x162c51381f90cce) (w 0x1eec07b87c10aa6 0x18e400587b30f5a 0x1ecc53d80c90f86 0xf6c04c404d8016))) (q (q (w 0x143406981288133 0x28c3d984cd079e 0x4a600580f70f82 0x1ecc28680d31319) (w 0x2bc29641f98016 0xd446c2860f1cee 0xbfc18d8531122e 0x114c1a383450602)) (q (w 0xf541ed84f31356 0x1ecc3d687bb075e 0x26aa057c7b10016 0x1ec428681f90292) (w 0x4a405784d103f3 0x1f0c3348a550b72 0x14bc5f180a3005a 0x1f04005804d0f7e)))) (q (q (q (w 0xa940e1404d81ee 0x20a42428941022e 0x26fa051c6690516 0x1ecc02687b7090e) (w 0x2dea026c11d0016 0x1eca057c8cb1d16 0x2ba08bc00b1b02 0x2bdc23d40af9ab6)) (q (w 0x8740578e090d06 0x123c0e985b70b6a 0x1f0a057c0d914aa 0xec05781c3805a) (w 0x2c3d987ad0f76 0x73c2cb87c50f72 0x1ee453387b10f7e 0x339c3db40af809a))) (q (q (w 0x2be3d887bf015e 0x2bc2b38639189d 0x47210ec04d0f72 0x1ecc3d687bb0146) (w 0x13443da40a38016 0x8c600587b30082 0x15242a5843504b1 0x14341ed8a550b5a)) (q (w 0x194c28b811d0a16 0x1043da80bb0462 0x1f0c2ed80a30f6e 0x1ec40578567043a) (w 0x299c3e0800b0f66 0x13ca026c04d0f72 0x159c2e087070ff6 0x1ecc02087b50176))))) (q (q (q (q (w 0x8c653387c10016 0x4e40a489ab1345 0x1f0c05187b7009a 0x1ec405785db043a) (w 0x350a026c00b0f66 0x360401d40a38782 0x2be3e1800b0f66 0x353c2c683671a21)) (q (w 0x1efc0e783c11e7e 0x47462784b50976 0x1f043d8804d0f5a 0x87631c86810016) (w 0x87212cc3c11e7d 0x2bc53385170b5a 0x102406e803a843b 0x18e429182fd090e))) (q (q (w 0x2c3d980af0a2e 0xfdc0a781d6853b 0x169c2d284f30cea 0x8742a48327053a) (w 0x194c28b8777015e 0x12946e68646815f 0x1eec01687c306d6 0x1edc210804d0f5a)) (q (w 0x1ec43df81cf0b1a 0x474533800b0f66 0x145c2a48311015e 0x124c4a0414f8ca6) (w 0x166411887c30f8a 0x2c3d9858d029e 0xea0a7c0af0f6e 0x149417e815d1332)))) (q (q (q (w 0x2c3d9814f0a46 0x36043e1414f8a2e 0x8c62068639043b 0x53e00587b3029e) (w 0x8c600582310f65 0x265a0f7c1ef1185 0x148c29282fd02ba 0x1dfc2f3429d81b2)) (q (w 0x364611829d0b1a 0x1ecc3d887ad0f76 0x7bc3df81cf0016 0x108402681170f86) (w 0x16b40578a670a2e 0x1eda057c231029e 0x2bc01d4117805a 0x18b40298118815f))) (q (q (w 0x14e00587b31706 0x1edc02985450319 0x154453384b10016 0xec016821c80a7) (w 0x3fc029800b0f66 0x2b92029c0af009a 0xbfc12b84090212 0x9646a28d4f0906)) (q (w 0x12d425d80f70f82 0x2c3d987ad0782 0x2be3dc85af0aaa 0x17ac2f381dd0dd9) (w 0x199426083bb0e62 0x155421087ad0f76 0xb74026414f8b5e 0x53c0c6c00b0f66)))))) (q (q (q (q (q (w 0x14c3dc804d015e 0x7740228d64815f 0x214c29e83450bce 0x1eec05783910766) (w 0x1ee42d78555009a 0x1a7c0a6404580a6 0x1ecc5b882a50552 0x2be3dc85af0016)) (q (w 0x53e0f58d4b0b0d 0x1ee42d785550782 0x53e2d7814e83bb 0xe341dd818d0cc9) (w 0x10843d687bb029e 0x1140ee87b90aaa 0x1160268053015e 0xadc04d80dd0b01))) (q (q (w 0x2c3d988c3090e 0x2be08b80450f7e 0xd1c1c882ff0cc9 0x13cc4d58453068a) (w 0x7e41d783d507b6 0x12c43d687bb0252 0x1f042ac8421009a 0x1ee402287bf01ee)) (q (w 0x139c00587b300a6 0xee47a38256822f 0x794443897105fe 0x20a40f689410636) (w 0x156425a84bb090a 0x45c3db41298cd2 0x1f0405787c30252 0x1eb43dd804501ee)))) (q (q (q (w 0x1ee4026800b0f66 0x7f42c3404580a6 0x1143d8404d965e 0x13543d94045823a) (w 0x11602287b50016 0x205a029ca1d0191 0x38b474687b917c6 0x2be2c687bb0bb6)) (q (w 0x1ee208bc8170de5 0x1efc0e781170f2a 0xbf417f81e1015e 0x288c204860907ce) (w 0x19a434482c5057a 0x1eb43dd8989023a 0x3604206804508ea 0x1ecc07b87c10f62))) (q (q (w 0x2c3d980d30016 0x303a069c1c3015f 0xac0b183e705fe 0x25fc202840901ef) (w 0x12ac07b411781b2 0x16040ef89430812 0x1eb43dd80dd1292 0x34c3db804508ea)) (q (w 0x1f1400587b30f62 0x5343da40458b2e 0x1ecc02280af0192 0x24d4139400b8016) (w 0x19e2b28066808b 0x1a9c355845d0981 0x20ac2c98762815f 0x3de1e2841c81a7))))) (q (q (q (q (w 0x19442e985cd15f9 0xf341d1411d97a6 0x12fc1ca41298e42 0x2a091c1230b72) (w 0x1614005418d9b1e 0xc0c48c8d048387 0x182c121824502c2 0x73e2ae825d04c2)) (q (w 0xa3a0eec4851311 0x14bc5338873090a 0x7b6246888c83bf 0x7be418812b1081) (w 0x7e62a58e030a99 0x7f63b1812b0ec9 0x257a0b7c16f0015 0x2b743b2421d8aae))) (q (q (w 0x20d434d858d043a 0xa5c51e883b14ce 0x8cc0a182e6843b 0xa5c3c6823b0463) (w 0x87404d82c901a2 0x41a10ec00b1066 0x11d4419813d147a 0xf94083c02d043a)) (q (w 0x20cc6f3880e843b 0xa7c51e883b1d5a 0x41c2e28475020e 0x8ee2e281068467) (w 0x3ab44198a99101d 0x8cc34a858d0476 0x87442085af0c62 0x299c41a8a3d1076)))) (q (q (q (w 0xa7c7578107053e 0x3d41694107820e 0x1d9210ec52102ca 0xb2414b826d0462) (w 0x8ce40781070f1a 0x8cc0838add087d 0x14e2083c80f052e 0x3b14305817f1d3a)) (q (w 0xadc3f4883704ba 0x1e7c1238ac903f6 0x34407485610f1a 0x227c6ab84908467) (w 0x8cc07485db0c76 0xe042538d2c8477 0x8cc31c88bb113e 0x17f2119c02d0476))) (q (q (w 0xe0445d423b95c2 0x95e207809b0a32 0x4fe3cc813f0039 0x2a147c4871019) (w 0x1444b1429d920e 0x12028c48d0d1a 0x16242a742a98ac2 0x16bc18b8132858b)) (q (w 0xb262a980048267 0x2a0f4c1e91a31 0x15d400542db87ca 0x2adc1ce85fe85bb) (w 0x159c70585c100be 0x159c5098d6880bf 0x2adc2e084c90176 0x1e3c02f43038f1e)))))))) (q (q (q (q (q (q (q (w 0xa945b843038606 0x138426d8d68854b 0xd1e1cb86a88633 0x68a1b9c0631cf1) (w 0x163c58f438d8f22 0x15542af8856872b 0x4417b81188743 0x1a40f743a38862)) (q (w 0x8ac59f8110875b 0xfa417f8721110e 0x10142048c2317be 0x22c21dfc55f1a66) (w 0x2e3c17a43e58ae6 0x1d5418b826487d3 0x15cc2b388030016 0xfde17e82d30ae2))) (q (q (w 0xc4418b83d30f25 0x2c51e880304ca 0xbd40ab82fd05a6 0x1b341f4875307ee) (w 0xb4c17a815716c2 0xfa43a9879907ee 0xfa651e82d285eb 0x12144c982b70089)) (q (w 0x1160ac848512f2 0x11ba0acc2950015 0x3d6214ac73f05ea 0x12c41d143f78c9e) (w 0x39420e847509ea 0xd841ad82f905ea 0x141a1d1c13d06aa 0x26c16982950b46)))) (q (q (q (w 0x18ec14a83a30e7e 0x1a43a9802d0eae 0xfa43f743a38e7e 0xd541ad83610746) (w 0xf9431a43a3852a 0xd8407f808a87cb 0xa541ad83550e7e 0x195c21e44018746)) (q (w 0x22c17c82f70802 0xd6c1aa873f06c2 0x139c1d18451052a 0xb43ab44018cb2) (w 0x1fba200c73f0802 0xbec169840107ca 0xd5439f836105ea 0x196a1f2c29506b6))) (q (q (w 0x3241be44018192 0xa5600c829486fb 0xdda208c0ff0821 0x91c2544377873e) (w 0x10c6328812e873f 0x9fa18cc4d10631 0xd4c195427f8c42 0xbc620682f08657)) (q (w 0x98a1bfc63906fd 0xfe40e042638492 0xfe678e8a848383 0xe3a065c64f0195) (w 0x15f44b8438f8aae 0x136100804c886b 0x7e221ec5b708f5 0xc7409141f98c9a))))) (q (q (q (q (w 0x49e0ab81268247 0x2a116c22d0015 0x88c005416982d2 0x8de11b800a8447) (w 0x2a11cc2390015 0x15ac005431d8ae6 0x11762b6800a887f 0x2a150c2a10015)) (q (w 0x1ec00541a98352 0x1e603c800a80f7 0x2a148c2910015 0x61400541ad835a) (w 0x61e0c3800a830b 0x2a0c5c18b0015 0x5c4005416b82d6 0x6ae0d5800a82e3))) (q (q (w 0x2a0c4c1890015 0x6c4005429f853e 0x6be0d7800a8363 0x65a005c1b70015) (w 0x6640bc41978332 0x2060cc808082f3 0x1fa0dbc1990af1 0x176c2c9407f8332)) (q (w 0x10962bf84248333 0x4620f0c57d03c1 0x15c432b8411042e 0xbd417d85990a46) (w 0xbdc1f2840f05a6 0x22c39e812b05f2 0xd541d1835b06c2 0x1d02045c73f052a)))) (q (q (q (w 0x3942f8412b9282 0xb0404e8dd6842f 0x12c46c38318813b 0xd5417c82f70232) (w 0x5bc29442958116 0x36040454355881a 0x148c0f9817886b7 0x8e400541f38a52)) (q (w 0xd860c5854c8017 0xf962dd88170d4d 0x11be18e863f0a51 0xb4c23dc31d06a9) (w 0x4aa241c2fb05ea 0x19541b0412b9c16 0x118c17b854886c3 0x1d0417d82d30b82))) (q (q (w 0x62c0ac828288c7 0x124613a808a891f 0x118e169845d08c5 0x12443ab82f5042d) (w 0x1d0210bc35b0e7a 0x22c161890109ae 0xbd4072841708ea 0x2404711874086b7)) (q (w 0x105c17782c308ea 0xbd4045835b01ca 0xbbe0ac82e681cb 0x17d4295435b8472) (w 0x8e411a81f302f2 0x375c2848740882f 0x14a4295858d0be6 0xb9415b826102ba)))))) (q (q (q (q (q (w 0xbec17a863f082e 0x3440a382d30116 0x1a2c2c68328882f 0x234c303815d1c46) (w 0xb0c480874113c6 0x39420b847509f6 0x1d5a072c08b05ea 0x14aa072c0e50922)) (q (w 0x74c4e444178c7e 0x1f9c078888e8923 0x193423144a784ba 0x1044f6875688c7) (w 0x39439e82170ea6 0x85e1f4880281cb 0xfa624180e581ca 0x110417c81570535))) (q (q (w 0x55e072865709a2 0x3c74148815b04c9 0x27cc18882f70e7a 0x44c07684d102ae) (w 0x22c32b8799022a 0x11ea0abc21701ca 0xbec17a82d300ea 0x55e3cc815701ca)) (q (w 0xff411280e70b65 0x232073c0e505a6 0x26414a8383038e 0x13441ed823d014a) (w 0x55c09c813b003a 0x39c0ac807f05a6 0x4ec288801c811b 0x55c046873d0886)))) (q (q (q (w 0x4f43ab401d85a6 0x15420b408d803a 0x55411e8143014a 0xfa414a813f00fe) (w 0xbec17a82d30116 0x13e41d7801d0eae 0x1d5c045848d011a 0x77202ac73d003a)) (q (w 0x114295858d02b6 0xbd4206829502aa 0x1d5c04580e505f6 0x4aa022c055003a) (w 0x5542c6875505ee 0x11ec29485230ab6 0xbec17a82d3081a 0x1214002855101ca))) (q (q (w 0x1d4c10b80410eae 0x1d0202ac08b008a 0x4e41b2408b88c6 0x19441668e1f0bee) (w 0x4a409d8374811b 0x1d045f38a010e42 0xda41ee82cd011a 0xc5c3308d29068a)) (q (w 0x1cd4175803b0eaa 0xfec3cc80750296 0xbec072847b00aa 0x1143a982d305ea) (w 0x117c19940e7842e 0x444011825e8257 0xa24022413f81aa 0x2a022c0310356))))) (q (q (q (q (w 0x514177400b82b2 0x36006807e8297 0x129c2cd837310dd 0x34412e86071c42) (w 0x21dc04b880510ca 0xad425884d7056e 0x21cc27387a50262 0x106c13941558fe6)) (q (w 0x85473e887682af 0x166c378886f0a12 0x44442380ef0d86 0xab40ab80d11c42) (w 0xa8c41f880510ca 0x55e2c6820f093a 0x3b408880d1012d 0x5440ab82b502aa))) (q (q (w 0xc4019802f010a 0x127400683a3003e 0x23c41f8145041e 0x2440eb824f00c2) (w 0x19f4239400d8f4a 0x391424b84cb0236 0x1e940eb800d078a 0x360498091041e)) (q (w 0x3da08dc417041d 0x357408d863f0b52 0x83c0188033005e 0x52c006807f014a) (w 0x284049808f014a 0x284049887d028a 0x1b22006c20f028a 0xb82019c79715e2)))) (q (q (q (w 0x7ac465407f82b2 0x62c0ac8a6c8127 0x166c18385268143 0x46e1f8870281ef) (w 0x516294896706a9 0x154456c8c590a2e 0x46c4078069103a 0x52e24e83070c7e)) (q (w 0x52e0a585db0215 0xf542cd82390c01 0x52c2b2855102a3 0x145c0a2886e82ab) (w 0x55441d885500d2 0x52c2ac855f0aca 0x154424e83070236 0x1743ac41458c7e))) (q (q (w 0x52e1b08159065e 0x16a424e811b06a6 0xd5c195886d0ac6 0x154428b85231036) (w 0x51422483070c7e 0x15740a8886c82ab 0x206c0aa88570742 0x5162248551028a)) (q (w 0x54611c831d0c01 0x34bc43a85ad0d65 0x188c30e883d0d22 0x338451041558a26) (w 0x55406741578ede 0x215c0a2835706a6 0x1274183863f0236 0xdec0a8886d1036))))))) (q (q (q (q (q (q (w 0x5520adc449070a 0xc1c31f811b028a 0x544436881b093a 0x556224838506f6) (w 0x105c0d681a91579 0xe14183885702aa 0x206a0aac15b0892 0x25b4098415782ae)) (q (w 0x2cc058850910ea 0x21b41fa841d0163 0x1ec03c859b01ce 0x8dc1eb80a5070e) (w 0x18fc08d883d0292 0x112440d849d060e 0xf542cd815080f3 0x12740aa838680f7))) (q (q (w 0x280c0ab4151860e 0xc5c0a2835702a2 0x18fc08d883d10ae 0x21b440d849d060e) (w 0x55a0a8c44900f6 0x1e440d8857062e 0x21b40a885a5192e 0x46c41e814500f6)) (q (w 0x215c24e83070c7e 0xb3426e40798892 0x1ee0a484490f42 0x52440d80b101cd) (w 0x20f40f98d5d0c82 0x1b9a058c63f0236 0xbe31f8031005e 0x14241098aab10e9)))) (q (q (q (w 0x1ec058802f014a 0x55c22488570292 0xde464b886d036e 0xc5c0a2858d0b36) (w 0x215c40d8079005a 0xc1c31f811b107a 0x222017c449093a 0xd40444031806e)) (q (w 0x18fc018852b1aba 0x7d4136850e8063 0xf541c3803103e2 0x5143b7815710da) (w 0x20f442b881b062e 0x1274183863f0236 0x65a018c02f0892 0xb94320828d09e2))) (q (q (w 0x357411e83650c6e 0x14ac0db861d0c56 0xb4224863f0a4e 0x5e403d40358292) (w 0x2141c38087006a 0x1e4017803107ae 0x112424e83070f42 0xc63898180805f)) (q (w 0xd60c480090505 0x1ad203cc03b005d 0x206a03dc6b70ff2 0x9f2042c449163a) (w 0x142451f88f71406 0xd5c1a9808501da 0xbc224849d0caa 0x5ec6db895c810b))))) (q (q (q (q (w 0x2572043c4d31db2 0x22643082a31c1a 0x2240eb85a91889 0x644073801f0d86) (w 0x1e84183817b032a 0xd5c195886d1002 0x145c32a863f13d2 0x18b4599841c803f)) (q (w 0x2284043801f051a 0x139c07680f101de 0x176440d865500ea 0x18fc08d883d00f2) (w 0xcac436849d060e 0x44c2248357005e 0x112440d8075010a 0x33c2d4814a803f))) (q (q (w 0xd4c00f8079887e 0x1274183863f0236 0x7e017851706ae 0x145c1ab835300f1) (w 0x216284839880f3 0x21cc1c3858d0892 0x18fc08d883d0bb2 0xbc224849d060e)) (q (w 0x14ac0f88178810f 0x1e428b8087070a 0xc1c31f811b005e 0xdc2954079893a) (w 0x16340424087870a 0x145c03c8087070e 0x46c41e85d910e6 0x112424e83070c7e)))) (q (q (q (w 0x280c7944079805e 0x112400f835700f2 0x7c401b8178803f 0xea01bc52b070e) (w 0x13aa00fc02f003e 0xe7a017c4e71136 0x1e621085d900d2 0x2160c58bcf1e6d)) (q (w 0x6c2043c0691019 0x404141408982e2 0x12c08840a58312 0x124c4ee4047808e) (w 0x145c0b889d68163 0x309c31b411b887e 0xa0c0c281d6828b 0x85a0a8c8af049e))) (q (q (w 0x22bc14182510312 0x55e16e865c82ab 0x3c9a0adc16f0a65 0xe4421541718576) (w 0x19446814179885a 0x62c21f83d28303 0x656694822a8323 0x210a0d4c4b9063d)) (q (w 0x3b479141ab97b2 0x71e1ce8498835b 0x1fac40882011415 0x57c29d8539008e) (w 0x22bc146815902f6 0x97413082410c16 0xc0c42188450fda 0xadc32781dd81a2)))))) (q (q (q (q (q (w 0x2c740c241f181fe 0x25c131813901da 0x7c4021836508ca 0x7c632785db0f1e) (w 0x92431e81270509 0x16c0cb4127859a 0x2e7c11a818107f2 0x16e17082070472)) (q (w 0x1e3c0cb81c50195 0x6b44f141818606 0x16c0ac81811862 0x1e3c181864f024e) (w 0xb9411a80ca8303 0x772065c78f0272 0x32c0c081010586 0x213432781f1024e))) (q (q (w 0x25c0c282628197 0x16e0ac805a8303 0xc820d6c1590149 0x1af438b853b0692) (w 0x2bc436086091232 0x25240b089430812 0x3742c082bf0572 0x269440e41dd8ab6)) (q (w 0x3440768ccc83e3 0xdfc46141f59866 0x168c2b385991512 0x81e13687728403) (w 0x61e22e81870531 0x85e207809b0d2d 0xca211ac14909b9 0x5d62d481750616)))) (q (q (q (w 0x14a40f9849d0071 0x18fc3118625123a 0x108c0d2827a8073 0x193470980a0834b) (w 0x5c00880e683e7 0x5e1e780118036 0x39200dc0ed1395 0x351a128c00f002a)) (q (w 0x5d4072810107e6 0x18943138251061e 0x19442678a370382 0x5d62f08c4d0022) (w 0x25c5cf85c9154d 0xb340938e1f058e 0x6412841278ca2 0x1e9c52c80108383))) (q (q (w 0x110c0a3825188aa 0x946221825084c7 0x18341f582551811 0x6040e1425590f2) (w 0x8e40c0807e84e7 0x9ee3218b3880ff 0x5ae0b5859d0989 0x145c07b89d70a01)) (q (w 0x5741ed800d0ace 0x34413682610ee2 0x3612882e5056e 0x3f207bc4670959) (w 0x76c41c425189c6 0x323c5e38436851b 0x193c35a86b70c4a 0x31340978010852b))))) (q (q (q (q (w 0x3c00a801c8533 0xefc051401d8032 0x114427182948147 0x74504429b8cb2) (w 0x28a00ec29b02b2 0x7f2051c8370406 0x28c1078ec704da 0x30940e0815901b2)) (q (w 0x14407883b106a 0x14419801d18b2 0x6aa051c01d18b2 0x3a400280d913d6) (w 0x28e00e80a30bb6 0x253410f81090f0d 0x35fc708836f016a 0x19425986cb0df6))) (q (q (w 0x37646938071032a 0x10a41ff8345004a 0x208c3f288270782 0x7d2012c559062e) (w 0x19440ac805b056e 0x208441180251056 0x74051880d104a 0x255400d40258382)) (q (w 0xb9c116822307f2 0x7040ac81470ca2 0x1044068559062e 0x7401283a5047e) (w 0x9632882728037 0x1fa02dc01b017a 0x15440dc816f0b7a 0x16c2ed80e9000a)))) (q (q (q (w 0x6c0ac801d0d42 0x743c48024803b 0x5402a401b8036 0x8fa00ec019001e) (w 0x66c08740558082 0x4f41e5405b84ba 0x28e13a882e80ff 0x6c200ec01d0f11)) (q (w 0x173c009822d02d2 0x18ac045843f110a 0x6b41448c030c3e 0x1a840ac818b0142) (w 0xd82045c01b003a 0x4a05ac0a10c56 0x300c30f862b05a2 0x5640c580a117fa))) (q (q (w 0x2d402e81f88027 0x18ac0ac818b0506 0x6c050c43f0142 0x3a04660401b8116) (w 0x2cac0c9827e8117 0x19a05ac283115e 0x22c05a406782fe 0x2d618d89568117)) (q (w 0x65a045c6270115 0x19b441440bd841a 0x94411941938576 0x944349801b0552) (w 0x142b288188337 0x6c128819b1076 0x20620d5c14d0337 0x3b461641ad934a))))))))) (q (q (q (q (q (q (q (q (w 0x66c154883308ca 0x6ac02a801b0356 0x156c01d88548373 0x6ac0dc883b000a) (w 0x3b120cdc01b0336 0x50c06882e5056e 0xc7c0fd820b0ec6 0x355c25885d5191a)) (q (w 0x176403c8d2d17a6 0x208441187e5104e 0x66c00d882b04a2 0x6ae0cd88230146) (w 0x355c12b847d0a31 0x20bc0d581b99a5a 0xadc02841c18336 0x1463f281fb1212))) (q (q (w 0x7d6061813d0769 0xba20fcc2cd0a65 0x84c0a18051012e 0x7d40fc815d033a) (w 0x3b40bd89690ec6 0x92423282cd050a 0x7042b0801d0ca2 0x94441088230356)) (q (w 0x6c41387e51056 0xb441740518336 0x6ae0cd8051033b 0x23fa05ec0570179) (w 0x19647118d2b0cce 0x6ae02881ab04a2 0x6ac33d82b71d75 0x20320d5c01d1c46)))) (q (q (q (w 0x51c30981ab01a6 0x196432884d7147e 0x66c41580510ac2 0x3141ba40518036) (w 0x3a41fb81f0818b 0x7402880c90bb6 0xfdc42640d38036 0x324074801d01a6)) (q (w 0xd92069c0510bb6 0x14400e83ab1386 0x740ba83aa8337 0x1a120d5c4cf00a2) (w 0x6aa0e0c68903ca 0x133c02886b70b82 0x10a0d5c5db01d2 0x36040cd41e58bb6))) (q (q (w 0x1a0406580d3090a 0x14074805101a6 0x6c53780510bb6 0x159c00e862e8197) (w 0x6aa065c0510196 0x32e02880cb0082 0x1d8a069c4cf16ad 0x1de45c580d11d7a)) (q (w 0x6c02880a3003a 0x4b423240a38196 0x194405183ab06ca 0x32c4118051003a) (w 0xf540ba81268147 0x5d62f08c4d0022 0x12c43f181391619 0xc5c27783dd04aa))))) (q (q (q (q (w 0x49c0ba8821089a 0x3134008836707aa 0x20942ad810b0bc2 0x1f9441385db0cb2) (w 0x32c051801b00a2 0x6c069805e8037 0x6e00e80a300a2 0x39a00ec49b0021)) (q (w 0x3e00c800f002a 0x56327808b050d 0x4da00cc22b0685 0xd6425083311906) (w 0x193c56b81c90232 0x2d5c14a8e230cf2 0x17e00786b70b8e 0x22e00d80fd07e2))) (q (q (w 0x22a051c2270da9 0x236c072408b89c6 0x2e5c48940cb861a 0x396243883081a7) (w 0x3f63518e3b0bd5 0x2b22093ce091ab5 0x62c5ee4137830a 0x195c07f82830c5a)) (q (w 0x11440ac8739014a 0x6c2052c4e70cb2 0x8e4005826f008a 0x6fa022c51702b2) (w 0x21c442d8d33016a 0x2d640f80e501ba 0xf9c15c82ff0125 0x160420484ab0c0a)))) (q (q (q (w 0x3742438e211286 0x24e05a8c5b0782 0xae417f83e51195 0x1024699860507ce) (w 0x38844a184ab0b02 0x24c42a848701ba 0x14e2049c0b518b6 0x7742d7860902fe)) (q (w 0xa3c40c88131286 0xef405a8c5b0126 0x24e04580a50842 0x29205ac2411979) (w 0x4f41c540e5934a 0x18e4295858d1af2 0xbf40ae81610a2e 0x252440e860507ce))) (q (q (w 0x20646c089430812 0x39440f828f01ba 0xef4052808b0126 0x7dc40e40938842) (w 0x360420489490b02 0x24c072828f01ba 0x1c4418283928127 0x37bc3a28161086a)) (q (w 0x19a40de876d03fe 0x206a06ec4790912 0x12bc1e140e58742 0x55a0bac475001e) (w 0xf5c008417f8c66 0x51420c419b87a2 0x6ae0a08c68828b 0xe9a0dec1ed1045)))))) (q (q (q (q (q (w 0x6f60de81ed0926 0x122a0dfc5550689 0xa840ab41c9852e 0x169c0e481d682af) (w 0x1a6434d86270cee 0x32a0e4c00f0c62 0x146c28e818f007e 0x23d414180811b06)) (q (w 0x197446080ff1d8e 0x7245648631052e 0x55c041800f0c92 0x192423a863102ea) (w 0xa8414e403f947a 0x21bc242882a8103 0x32e16082768107 0xfe01f81750379))) (q (q (w 0x189c54f819714d9 0x5471186b70202 0x5614b864914ce 0xa0c3138ec90d65) (w 0x10cc5264157915e 0xa5c00a84df02ae 0x5fa00ac64914ce 0x34478641758542)) (q (w 0x5fe01f884b027a 0x2aa0c7c02b0609 0x93c0c281d71592 0x3fc39c82830c4e) (w 0x11d40dec00f02b2 0x39a0bfc17f0393 0xfc43298c7d0236 0x212c0bf856e8237)))) (q (q (q (w 0x2284503403f807e 0x51432084391ae2 0x139c23a8c270832 0x124c416844307e2) (w 0x3c01f802d10e6 0x21cc249882d0c7e 0xd320a2c03f005a 0x20b423a84c7099a)) (q (w 0x51401688730926 0x337c0444145807e 0xa242a5832701ce 0x145c0c5836104de) (w 0xc0402c40898cae 0x22621f808880b3 0x5d20bfc17d1391 0x111c61d41dd8c92))) (q (q (w 0x134401f814508ea 0x4f4770803f807e 0x206a0a2c84b10da 0x4dc17041ed9bce) (w 0x56407f81378506 0x56409b41f1801e 0x8e40f84137801e 0x21d4271805e83e3)) (q (w 0x56439c862d11fa 0x51442581f110e6 0x344425813d1e1a 0x21ca0a2c1cb00bf) (w 0x20b402f802d1b02 0x2f465e405f828a 0x2f61ac81190c5a 0x25a0a2c00f03ad))))) (q (q (q (q (w 0x3c5644097801e 0x7d60078bd483af 0x305a0fbc00f14e1 0x3c60c41f9801e) (w 0x82e0078bae83fb 0x3a8a106c00f1d8d 0x3c2d04213801e 0x946007857a844f)) (q (w 0x168a12bc00f0c5d 0x3c28f426f801e 0x896007822484e7 0x7a213bc00f0589) (w 0x3c11841e9801e 0x9600780248463 0x4a100c00f0401 0x3c11a4013801e))) (q (q (w 0x6060078180846b 0x1ea0a8c00f02a1 0x524173400f801e 0x2f605e813480f7) (w 0x20320eec1dd00bd 0x832144c82b1bce 0xe3c465428f852e 0x3af41478760852b)) (q (w 0x379c222828901b2 0x12ec25a82948537 0x2f214aca7b072a 0x2714258829d81fe) (w 0xa842768a7a8543 0x8bc15d82c1052a 0x1d840a1829b103a 0x205440980d91d7a)))) (q (q (q (w 0x299c6068de70fc2 0x682117c4450512 0x6b2026c17d009a 0x5f62228289045e) (w 0x6b60df831b110d 0x1d40d6831512f5 0x299c421884501b2 0x6b622384451046)) (q (w 0x21143f684210ad1 0x10120dfc82301b2 0x5fc5f0422f9526 0xeec0df822e82ff) (w 0x208c42180d90766 0x30340d684451022 0x111c424881114ce 0x1d46f1417d82fa))) (q (q (w 0x213c40f883101b2 0x111401f81dd02fa 0x77201fc05f088e 0xd3c02f803f002a) (w 0x5602f8a3d00be 0x6201fc1cb1085 0x278c4698245031e 0x6624a87210e1e)) (q (w 0x152c0e285d10295 0x10fc32a818b1dd2 0xe84099405f8a2e 0x206c41e805f10ae) (w 0x5644368875002a 0x1dbc670810c8297 0x215c493884a821b 0x5441e85d9005a))))))) (q (q (q (q (q (q (w 0x6b60688d2282fb 0x6b4396816111a5 0x120424a835102c3 0x21b443a839b037f) (w 0x20044308015107a 0x21b443a817d10e6 0x29520a5c81b0296 0x206a0e2c5b5097e)) (q (w 0x21d4436887302fa 0x3540b882d682fb 0x1c14201828b1812 0x109c08841dd8e02) (w 0x19a40a58688845f 0x5f20a5c87502fa 0x27220a5c14b0586 0x5f625e828b0806))) (q (q (w 0x22442c68cfd17a5 0xf0400a846908ea 0x253440d802d1096 0xb4072884b027a) (w 0x21b441e88730bb2 0x39600a881b0296 0x212c0d2801f08d9 0x215c0a580e5091a)) (q (w 0x77c236884a8513 0x1a0400a8289089a 0x77e0a5885701ca 0x77e0ef816701c9) (w 0x21b4425848d03d9 0x228405c88f683db 0x1ad433d85e109ce 0x14bc35b8cf70ca2)))) (q (q (q (w 0x52c07281df03da 0x52c07281ed09ae 0x62c21f854a8173 0x30cc42540e58a2e) (w 0x101c439414b805a 0x77e00a883d0296 0x562086c0d10219 0x43411e807b1a46)) (q (w 0x212c40d80b901a2 0x1ad2086c87503be 0x194421784b11206 0x20f418b848d0586) (w 0x14220efc81b002a 0x7b6631845707aa 0x1fbc0f681df1095 0x21cc0868c630862))) (q (q (w 0x43605c88570296 0x20f42ec847710e5 0x2e4010810d002a 0xd6a086c10d002a) (w 0x2e408688a1035a 0x200465d410d9036 0x5441e80d910c2 0x4da086c10d105a)) (q (w 0x5a423741378472 0x5540a887ef0612 0x21d46318651025e 0x21cc246813d13b2) (w 0x2e40ac8ed1026e 0x5441e810d01da 0x291a097c81b1342 0x115c04c8611003e))))) (q (q (q (q (w 0x2e4136876f0b3e 0x3b4097884b1036 0x14c41e401f821a 0x5400f882d0133) (w 0x5640c581b0803f 0x18046518e9a8173 0x84a086c88b0bf2 0x8b40a2412f8316)) (q (w 0xb9c11181d6826f 0x108c13e414b85c6 0x65c76c41519b9e 0x5a6325817482ab) (w 0x4e40b48a3912b5 0x23f44204175803e 0x5d60a18174835b 0x21ba0d6c1ad107d))) (q (q (w 0x299c25c8b95067e 0x6b600a81ad003e 0x21c440f81a710ed 0xa5c09941a7835a) (w 0x213c42188330aaa 0x4520d6c8491022 0xa5c106814b1472 0x5d4068813d0297)) (q (w 0x52c00f41df803e 0xa3c3b3414b81a2 0x7c0ef814b0276 0x6b409e81a702ea) (w 0x52e00f8a67002a 0x355c0fb812d02ad 0x19145338e23052e 0x4b600f814b0ce6)))) (q (q (q (w 0x4f40688b6305b5 0x366a0abc01f0296 0x13c427282af0baa 0x5d617181e90462) (w 0x55e09681570431 0xaac35b80ed16a1 0x210c2588555062e 0x2044419884914ce)) (q (w 0x55c00f814b002a 0x6b612089e2834f 0x45426180750bf5 0x3443f68bb708c2) (w 0x299c4218555062e 0x204441981a71092 0x69e0ab801f002a 0x4ec3b3829702e9))) (q (q (w 0x4b40ab81a70272 0x4b600f8a670296 0x52e57a82151cf9 0x3bc39686c310f5) (w 0x20820abc3cb01e2 0x20fc16188ad0162 0x34400f8015020e 0x139c01683a6802b)) (q (w 0x5a60b4801e8163 0x20c20baca111049 0xa1c3138a111b9e 0x5d408880ed0266) (w 0x192c0688a6700ea 0x20320bac297115a 0x2c4456817500a6 0x540b48a67181a)))))) (q (q (q (q (q (w 0x14c41540b1803e 0x7c00a80b1115a 0x41c41f4015825a 0x3d407d80e68163) (w 0x7c51e801481f7 0x7e3968030802b 0x198a018c2050a75 0x41e55f861d1ec2)) (q (w 0x3b72069cf7101a5 0x11c079412d83b6 0x8ac25c8111068a 0x261c12e82451372) (w 0x5a636980150782 0x2b940a0821f1c21 0x5a4063822b1ada 0x1be447383e10e3a))) (q (q (w 0x1bd437b86c71392 0x5a600a89870de2 0x12e442c81590109 0xfba042c01500f2) (w 0x1b6428a860f08b6 0x97401380c702c6 0x19c41218d5b04b6 0x1a92013c3c102d2)) (q (w 0x772063c5b50976 0x379404283630912 0x19c406380270972 0xf0400a898702d2) (w 0x19470e8ae4804f 0x12ec30386690596 0x8440f58259096a 0x544c380270b6e)))) (q (q (q (w 0x17c41a40278782 0x9c7988dae818f 0x4f406940278782 0x2b92069c9870dea) (w 0xd12015c06d0056 0x34a0bac065008e 0xf04013828d0572 0x2ee20d3c5b7002a)) (q (w 0x58c1b886d90e2a 0x181c12f802b15ea 0x8440f584b50976 0xa344c3808501a6) (w 0x5415282590782 0x2b540f589c88057 0x69c152802b0cd2 0x3441e08027051a))) (q (q (w 0xae07f848e804f 0x23f404280891075 0x9e013885502b2 0x17e02f81590111) (w 0x253c013408598b2 0x216a013c015010a 0x9e013808580be 0x22618d80650689)) (q (w 0x2e9c0a7833d02d1 0x15641e080890b5e 0xa940694089802a 0x16bc0a78ba70112) (w 0x22600a85590782 0x34e0de8475185d 0x292429b879d0f45 0xae415f83391e3e))))) (q (q (q (q (w 0x2bfc06f81150e3a 0xee41d880d1027a 0x2204437883b01a6 0x253c044815911fa) (w 0x22600a855916f2 0x21c409e81c91299 0xeb442040d390ee 0x9d400a887701a6)) (q (w 0x210a013c0270112 0x9fa044c02700be 0xa0c258817b00ee 0x16bc39c80ff1152) (w 0x157c099883300ef 0x2244248159002a 0x462013c027109e 0x9a044c0ff04a6))) (q (q (w 0x2cc23840d39342 0x51417e80ab16b6 0x244132849f03ae 0x4d418883270562) (w 0x194c32c80890262 0x92c1f8863b0a2e 0x67c0bd80b48157 0xc6479c815d04be)) (q (w 0x444076824b0156 0x542b2807501a2 0xecc2b440ab8a2e 0xc4413284ef05fe) (w 0x316c32c84b10112 0x541258a7f108a 0x169423a80368167 0x13bc0088405075e)))) (q (q (q (w 0xc4419382ed07c6 0x1964044820b0876 0x194c65886390a2e 0x5403a811101da) (w 0x1b5409280cc8113 0x5d410880590fd6 0x1d406881111c42 0x16600a856518b6)) (q (w 0x2d60688e191bd5 0xdc0ae84751291 0xebc05a82fd0a56 0x22418c85a500b2) (w 0x18e422888230166 0x196406885170156 0x1cc3b38a7f108a 0x2124421824b0ca6))) (q (q (w 0x213400a8b0d0272 0x226069884f004e 0x2f4258817f0b15 0x73c09c80ed0572) (w 0x3445b18e210222 0x21142b2852f00ea 0x92c044801518b6 0x213c4248027109a)) (q (w 0x1c92044c01501a6 0x12040f089c9042a 0x3440b3832d02e2 0x19a41ec82b318b6) (w 0x2ae00a856500ea 0x39e2059c849108a 0x22205ec2150e4a 0x9c069884f0166)))))))) (q (q (q (q (q (q (w 0x22c0098246804f 0x1b40ab4013802a 0x261c0688c33022a 0x20fc09e8089802a) (w 0x253c013808b0026 0x282009c0150abe 0x9d400940a18116 0x20ec03c82788027)) (q (w 0x54013808b0026 0x2ce12388588027 0x5404580690465 0x4e4d08012819b) (w 0x12c40448d2d107d 0x253c013808b1226 0x4f400a80130ab2 0x20ec034886e8027))) (q (q (w 0x9c04580510026 0x52009c275002a 0x4c01388430142 0xc4c1d984ee8113) (w 0x34e0df81668143 0x92c42687ed108a 0x22c41980890142 0x540098849004e)) (q (w 0x344161805a8113 0x22c125884d02b2 0x39bc54d405b802a 0x1a1a06fc2410c1a) (w 0x286414083450bbe 0x37c12e81030212 0x8dc0ac82e9056e 0x157c18b8c1f0ece)))) (q (q (q (w 0x22c419824b109a 0x16c09c80151092 0x16e00980270112 0x2840b384810031) (w 0x2134044831700b6 0x1fb4419824b0abe 0xff40098849108a 0x54013808b00a2)) (q (w 0x354c268811a8027 0xb402f8858804f 0xb4009405b8026 0x40e016883e8113) (w 0x13bc02c83910ad1 0x2d8c05a82ff18b6 0x232a02cc01501b2 0x11fc57b41098296))) (q (q (w 0xecc2b481270212 0x388405a82ff00b2 0x316c06c8b630abe 0x21fc4178059802a) (w 0xef402d887709ce 0x2fba02dc0890026 0x1992084c0d10586 0x272452a8b2f10a6)) (q (w 0x163c240866f087a 0x344196816702e2 0xac01f41198cd2 0x462015c0c709ce) (w 0x19a41598c710abe 0x4c273802b002a 0x4a015c08500b6 0x3604418403f8396))))) (q (q (q (q (w 0x16c01f80ab010b 0x2ac420403f8056 0xef402d802b007e 0x1b5405384e88057) (w 0x454032806d0aee 0xff427380d11862 0x16e5628576807f 0xecc1dd846b17c1)) (q (w 0x157c0a7806306e6 0x359419c853c80c7 0x31a42d782b900fa 0x454032855f17de) (w 0x3645f7812d002a 0x139c031803f033a 0xfe2d780150abe 0x543c381e304c1))) (q (q (w 0x29e09680d100cb 0x2de4009803f0205 0xfe01580150abe 0x139c1fe802d0aed) (w 0x356c3eb8260818f 0x45c1d9807c8237 0xc0408d8125054a 0x9b4063819d016a)) (q (w 0x139c03185af0abe 0x16c0ce4063802a 0x18c06180d909ce 0x16bc00a855f014e) (w 0x157c5bc80130206 0xfe01f802b002a 0x21da02dc12d00c9 0x4c01f8063805a)))) (q (q (q (w 0x19a41598118807f 0x157c5bc80150abe 0x20240844065802a 0x9fa03ec4e700ca) (w 0x4d4141828706b2 0x14bc32b815901fe 0x210403e84d10272 0x4c273803f00ca)) (q (w 0x1640ce403f8056 0x16a02cc4e7018e 0x164031405b8b5e 0xa7202cc03f0026) (w 0x4e4297806389a2 0x2104068806596c6 0x4c01f80590156 0xda015c3bd0056))) (q (q (w 0x3d0c0cd8d73093a 0x19342f0800f034a 0x167c007c63f0a2e 0x3b431f81b50eca) (w 0x1d45b181110272 0x54028808b03e6 0x344015801309ae 0x54015808b106a)) (q (w 0x22c431883e806f 0x8dc177403f802a 0x444038876500b3 0x317467b88f701da) (w 0x14bc00a808b028e 0x32c16181ce80fb 0x20dc009803f00fa 0xdc015808b0fd2)))))) (q (q (q (q (q (w 0x1dc2015c0d1002a 0x97403882b703fa 0x3b4120824f0222 0x62c0ac848f19c6) (w 0xac03c84210166 0x181c1b94037802a 0xfe00a825d1d8a 0x1c63728f2f0d85)) (q (w 0x49408f82b90255 0x54200837d007e 0x211c08880ef00e2 0xe6c01b807516c6) (w 0x4c273807910ee 0x5401584010abe 0xd7c0348876807f 0xa944e4407d8842))) (q (q (w 0x180c12e83730d4e 0x16bc348805b0c16 0x139c1be803f00fa 0x54015855f0026) (w 0x64115822e807f 0x163c122872103ba 0x144808dd704ba 0xb0c00a839b0abe)) (q (w 0x216c3f881d302fa 0x88c09b401982e2 0x56414282df049e 0x16c0e8828480b7) (w 0x19540c5814702b2 0x16a00cc019014f 0x19540c58147056e 0x1a0400c88511642)))) (q (q (q (w 0x28462d80d28033 0xcb4434405b802a 0x6402d80ab8afa 0x74c3ce89c88033) (w 0x375205ac17111e2 0x182c1598d2f1012 0x59c24a84810c0e 0x2c1c0b880b513c6)) (q (w 0x6400a855f062e 0x660158013007e 0x246c39087f70685 0x31e7a28c9a807f) (w 0x14200cc0d10031 0x167c26b8015001e 0x44409c877101da 0xdc03a8b6300e6))) (q (q (w 0x108400980b30c9a 0xac00c805100d2 0x226c02c4037802a 0x54028806909ce) (w 0x157c18b8c1f0ee2 0x1ce00a805100d2 0x1aec048808f02a9 0x3b412a84b1026a)) (q (w 0x44409c86510776 0x1d40508b6309de 0xc5c60f877100e6 0x157c00980370a5e) (w 0xdf400c805100d2 0x34400a802b0802 0x1ce1368768806f 0x52402c408f83e6))))) (q (q (q (q (w 0x1660098019011e 0x2c82047c2d904b9 0x2d8c02d8b25024a 0x1a401b805901a2) (w 0x64015801500a2 0x17840cd850880a3 0x56406f89e280b3 0x14401b801900b7)) (q (w 0x41400f40918056 0x2a72069c0d5003f 0x177c2f2826902a6 0x19ac0f38aa30566) (w 0x13bc1dd82551a72 0x24462d86610142 0x14418b8d29160e 0xac00c86a1006e))) (q (q (w 0x5400984e70abe 0x36040e5882a8033 0xa2c1a38ad48057 0xac43740379392) (w 0x64009802b805a 0x344053885480a3 0x1c82048c0130032 0x100c25f842706d6)) (q (w 0x542053c6f102fa 0x23dc26b8423001e 0x3bc03880a710e2 0x32c088813901da) (w 0x21545b1884702e2 0x1d42b280411056 0x217400a826710de 0x20ec04880d10ffa)))) (w 0x3e00c801300a2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,66527433515093),(4,136349576364152),(5,1085495064686297128),(6,343044673535472747604760989571499350892597),(7,131948241035317),(8,14631420108),(9,131956428316725),(10,983093),(11,1085491219885859020),(12,131948979232821),(13,17114497145),(14,1139532216055480524),(15,2109586025736745132088580188053508),(16,140203907670230),(18,17113186344),(19,8523409190731657158696),(21,1080987620056367157),(22,2072801),(23,9298172444026481541244),(24,4095645615356193062959),(25,14942277077604128309252),(26,9150413797117268000808),(27,314474553042897657136513663020),(28,5111788738564051687287685699248169),(29,1892404),(30,139649050722388),(31,1182081067942341867115518555442037328109961220),(32,123703179010133),(33,8121090120),(34,8892375605649576607784),(35,4764893191),(38,4685941425711475925000),(39,1135024762164027444),(41,712789),(42,1013427578130604117),(44,140202833838225),(45,77073633150369632549773352),(47,139654084747304),(49,1035951623783055401),(50,8302003163718930997268),(51,4464575976734726627335),(52,139102516093015),(56,8052374135007928126508332841238534),(57,1035907085978116149),(59,7932928683853115883623),(60,1139477233024032821),(61,123707407597713),(62,9371959368638165622871),(63,7584096333),(64,136905708208168),(65,9298239993615932465245),(66,1144030862041391157),(67,1139477232017375304),(68,139104327639093),(69,17114521721),(70,140203906203656),(71,563009331076177940),(73,64987584768766307017072693),(74,1040449169988845621),(75,12685000756),(76,136353804124245),(77,16980090932),(78,38388006927186405009727496),(79,1013427572023623766),(80,4464621020429662363689),(81,212947752088439249973945712644),(82,968390476238168104),(85,139646366212149),(86,1751951388109856789),(87,105785695184723516353790014),(88,136903559970902),(89,1035945570361876582),(90,2576175538829649071197917098188820),(91,10773137257317103992836),(92,1044962118955466792),(93,132506655056079),(94,38387896287282397079478280),(95,68010268698528071260086292),(96,490925348289355796),(98,14647106643979600658453),(99,468422194901835797),(100,8322211925),(102,1148557007495012393),(103,8707908162163903733966),(105,2109586025736745132088582201335829),(107,9408961008054539305172),(109,1062973771168653364),(110,1416267479901456590495330038045893100382363689),(112,117107988783156),(113,117107988668468),(114,135255904018472),(115,9798992004),(116,140202094755926),(117,68727664648261),(123,1135028616360984731),(125,1237124),(126,3813548615782689826187074207350847),(129,123709420437590),(131,9335174030110970519736),(133,123703179214920),(134,5132063720829846705813078326771832),(140,21104030014092485191221820467936927788),(142,140204713050319),(144,69827377242133),(145,572025879065714767),(148,1248986028123200653214962993826795935578472464),(151,8892375605646690795560),(153,55615273684231603673030729),(159,29140413759493),(162,12483674284),(166,1761332),(171,279806488991775929553597423620),(172,1515560),(173,101165002293288),(176,123617277133467564686876713),(177,1315075283132653572),(178,16711335988),(179,8389361717),(181,1085494518084902952),(182,9372062951427111821353),(183,11073388584),(184,68723436593172),(185,11611185204),(187,11074052148),(188,47834259382294),(190,38388006936214497804107820),(192,135252614217768),(193,1324114368627269638),(194,11745419304),(195,9076883578784056729640),(196,11208286248),(197,15503515688),(198,15973802024),(199,1459212463857246245),(200,15503769640),(201,563003285439995957),(202,14647178713120658440201),(203,1035923583015108649),(204,74962403336178916489764881),(206,123709286219860),(212,572013784035155975),(213,53331213058065),(214,12013510709),(215,6789194543930004275240),(216,8560118009300832780328),(217,21104030014092484674631916113218715694),(218,604187282616193898287754190865),(219,1117024664621465641),(220,140204713050164),(224,68727664771117),(225,12616892456),(226,572025879736803407),(227,1085497266461532336),(229,15101255893),(230,1139537163857109097),(233,572025875709927444),(234,68727060832329),(236,1085494518084829293),(242,16174227528),(243,563009333156831302),(245,4686022496006152257583),(247,1144053407936053374),(248,139104395911208),(249,140203236532264),(250,139104395657376),(252,1148539963119648940),(255,13429792697192867651637),(256,139104396042452),(257,7895769480027804713045),(259,1143993478645620789),(262,16980050065),(263,138552828133500),(267,139105000063028),(270,136905304866868),(272,33853833920188962826453008),(273,11879702568),(274,132506252148788),(275,1139544862318362798),(276,8892344071104255148084),(282,123707407343668),(284,16174686248),(285,72846488431829686724542526),(287,1013427578130604118),(292,1466420),(293,1139533865389334624),(294,12013690932),(296,140204713123892),(298,17614360265098335838291609188156481577),(299,140203907678439),(305,132506252402901),(306,544975691784421417),(307,1139542655241158743),(308,68725651234869),(309,2150175607069896720337864400879620),(310,4899381265),(311,16980517041),(312,9002839868169239298100),(313,12349218868),(314,8389402677),(315,140203168890932),(317,623986767421777680465673551924),(325,69827377741886),(328,12415565864),(329,16711622708),(332,1148553161084772556),(335,136901613223976),(339,68726725271643),(340,544997683157966889),(345,563017031214342189),(356,544997684231725141),(358,1515572),(359,549493036447866899),(362,136901815214132),(366,16712015912),(376,101167016550452),(398,16175145000),(400,12027664488512367419398),(401,68727060791341),(402,15091224629179664637984),(407,117661570228358),(410,3557105681),(411,544975690307805220),(413,76167012667224843346518103),(416,314474553079610977659002355718),(423,2040024),(424,15053020595190753755202),(429,16174546984),(430,3556909064),(431,9371959417022582866041),(437,4686036001855420047430),(443,1117015317967151224),(446,68177841971287),(454,88859885123836129285840932),(466,8486515701484524347494),(467,138555176222816),(468,954846144130785364),(474,2535581006945450578922960612229140),(475,4990007617582793154327145496256544),(478,876630),(483,139648111247486),(485,62128917159968),(486,2271892347914856037619194541916176),(494,468430991934496847),(495,2150173129678439523142843855552528),(502,436900846203641888),(512,68177841807427),(513,69827377741871),(517,4686036006805034360880),(518,2007092),(520,10134519894),(521,584376011005927966967048994868),(522,122055858200718),(527,25995041365457279079464964),(530,171520924371698959144977193805694269505554),(538,33853944744784538091667500),(556,68726724984891),(558,132506789404712),(562,17113989172),(564,1139547059529613432),(584,314474552821343049278430756884),(594,314474553079809162984198832194),(610,1085497268072259748),(620,144295842370696156140246871918623695454214),(631,544979540276461609),(635,16510009396),(638,14429634612),(641,16979755060),(642,16979886132),(643,12617908276),(650,26106183779),(652,140204712886324),(656,16711213108),(671,1639371844329447468),(672,11141300276),(673,1008887688713732148),(675,131955824820276),(692,2150173131189781296628164591108116),(705,17113186327),(714,1639371844329504812),(725,1044952223887433780),(735,13503584177088541343790),(747,1144046262788145326),(752,17114603739),(758,69827377619015),(759,136905708413144),(763,1107986666892820488),(801,959367887646138420),(815,16712106200),(816,463918595274473513),(818,262472306053458114634320543810),(831,4686036001855554265096),(839,31435871780660139847598089),(840,4685981958111545188425),(854,3557064723),(868,1823994134176776196),(872,3186967),(875,3350807),(877,3219749),(878,3252517),(880,3350821),(885,3350823),(888,1783483730447679532),(890,1819512527466643500),(891,1842030525603495980),(894,14352044320389790793794),(895,14499618272979467206722),(901,4612235519711716900941),(904,3318085),(910,14942340130748496445506),(912,14610298737421724516418),(913,27381252195),(915,3318111),(924,14429913266),(925,563003284903239712),(950,68726724976693),(963,29140346839060),(965,468418346611146793),(974,468430990793498671),(1013,2150098844208105591415721020260358),(1025,1116972980930379896),(1035,468430992672546863),(1059,47831507435527),(1075,468412297619251205),(1087,1135030815450693718),(1089,463922444504735766),(1097,50583374045204),(1099,572025878663061551),(1101,138549270642784),(1105,508963935249285137),(1108,55616122297514336965156958),(1111,140200082030742),(1115,4686036006804967399511),(1116,10804961288),(1120,16711868594),(1121,139104395952316),(1122,139104060145843),(1125,262470492037476332793191841836),(1128,572025879535558743),(1133,135252279476371),(1144,572025879736934462),(1150,69827377766453),(1152,69827377725500),(1160,572010484829143110),(1161,508960090515644448),(1171,4685981958111478079561),(1174,1099005867595432045),(1181,101166882226237),(1184,69827377856604),(1190,508960090381426720),(1191,131948576833633),(1196,508960089106333737),(1198,508946893288841254),(1204,53329065590801),(1229,508963935249268753),(1232,53331213328425),(1234,53332018798633),(1247,6510329948),(1252,477416199010238508),(1256,29139809861637),(1265,8389042226),(1270,53332153114677),(1277,1148550411231920273),(1280,572013783632502857),(1287,563003285574426644),(1292,4058752127208035762198),(1306,4058752127208505663561),(1308,9664012297),(1310,2040049),(1311,140204511772897),(1316,314470321470415540720478142508),(1322,69827377872990),(1325,73753072152125359902728340),(1326,2150170654704944627616123445100548),(1329,101166815174816),(1331,2040039),(1335,126451958226985),(1339,9371954865035115143209),(1341,572025879736934494),(1343,1139533859148005463),(1351,1085494518219325606),(1357,463918595878494230),(1360,139104396042404),(1367,999900284091367574),(1374,15101001904),(1386,69827377872958),(1395,136903627808952),(1399,2751725573),(1407,69825498669088),(1408,103912372674645),(1411,544994385696727110),(1413,77078356169943726322843768),(1418,572019282063188035),(1419,468400752277356551),(1422,40134926139414),(1428,8389361723),(1430,1117010915222388856),(1431,69827176046639),(1439,468430992672219143),(1440,46731995906053),(1454,55615273684231603673088087),(1457,40134926139412),(1468,1080933736537448515),(1483,122408425186410819356295234),(1489,88859885123832280323784710),(1522,135805256892580),(1523,55615273720259850533527625),(1527,25994598643619853163036692),(1536,2150158273491163044395282002681888),(1542,131956831232041),(1552,563003285842878496),(1553,52232909922324),(1561,6509994006),(1571,5839020054),(1577,66525352976425),(1581,8120721449),(1582,17114710241),(1584,123314603042287727302688800),(1585,17114734799),(1592,14227628085),(1610,139104395690171),(1649,127005942497446),(1673,2515298598248493286729032810381356),(1684,56630687899667),(1687,4058752127208774099017),(1692,311992929976338370547801489474),(1695,88255421988844984502124548),(1709,46733271195701),(1712,88253540411943916274876420),(1714,32038674249289998237229062),(1727,119687567288493311217205314),(1728,8389304373),(1731,8389402718),(1732,136905574064343),(1768,468414496642506788),(1771,69827377856572),(1775,1328598175166021636),(1777,6509723656),(1783,68723436593188),(1786,572024229798355023),(1792,47831507533831),(1808,29140078370836),(1814,1099010816069132484),(1818,16912310364),(1823,12349390983),(1825,69827377356839),(1839,88859885128367218314510359),(1840,123155436830816),(1841,1842008535035191302),(1847,140200082030615),(1854,4685981960860726591535),(1860,138548599619708),(1867,572019281995980887),(1877,495453140528324615),(1884,140204713099471),(1886,53329065574417),(1887,382846104058011670),(1930,139104932864213),(1935,1819512527668027438),(1976,53331481927712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2614024 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x64009802b1075 0x232c3ce8ad48057 0x28041b581d31492 0x5c418b85590246) (w 0x16c4374051802a 0xfa02dc01504ce 0x14439080d5032a 0x15640918a0106d6)) (q (w 0xfe00a8d29062e 0x21bc01f805b10e1 0x4c01582670082 0x3c00c885d0ffa) (w 0xe451f402b802a 0x20ac17e88710ca2 0x20ec020866100a2 0x6dc42e87fd00ca))) (q (q (w 0x21bc00a86590a5e 0x3c015808901a2 0x20d2007c0130032 0x2102009c85b0116) (w 0x7c442c401981d2 0x62c22e80448057 0xae007802b0073 0x2c0fa80611171)) (q (w 0x3c22e883f02b2 0x5401580b30316 0xae01688588017 0x4ba013c443004d) (w 0x6442e1832f00ba 0x83c0b5865501ca 0x5421080b308ba 0x1ec1368770808b)))) (q (q (q (w 0x11202dc23902b2 0x54005800f00f2 0x210a022c9a10017 0x2a3a015c0450056) (w 0x67c132817b0622 0x2a84716815d05fa 0x1d42b286390b32 0xac00a800b001e)) (q (w 0xac4d0824a8057 0xae016800b002a 0x2c01589a11099 0x4c41c080f6808b) (w 0x8f4268802f0c02 0x4e4136877107b6 0x3b403a80d9022a 0x159c43f882f1d7e))) (q (q (w 0x2164022800f107e 0x32015c00b0056 0x9b43b8889b047a 0x108410780150aca) (w 0x108405989a1109a 0x2c03c800f002a 0x20ca005c0150056 0x3c47e88430072)) (q (w 0x390c0d0400d8016 0x372015c669165e 0x316c01b82690326 0x159403a802b013a) (w 0x1314411402f802a 0x1db46ad815d0b1a 0x27401b82bb1bde 0x542b280750056))))) (q (q (q (q (w 0x2c2ed802f1086 0x3600683bd001e 0x3c2ed809f0029 0xe403d8072805f) (w 0x3c017823902b2 0x2b4307400d801a 0x9a40ff87430a2a 0x19a401b824302e2)) (q (w 0x159403a802b013a 0x3c2ed83bd002a 0xda006c00d0016 0x338a017c1d302e2) (w 0x225c421818b035a 0x2344422403782b2 0x34401740458afe 0x1142ed8037005f))) (q (q (w 0x36007800d0016 0xde11c81591579 0xba006c00f001a 0x542b280750056) (w 0x1a84005800d0156 0x2102006c00f0bb6 0x268422e82570072 0x2c13180848057)) (q (w 0x3c00a808b001a 0x64045802b109e 0x34009800f0bb6 0xf405c4013802a) (w 0x213a015c85b13da 0x117411c802b006e 0x9d4421402b90b6 0x86010800e805f)))) (q (q (q (w 0x4c210800b005e 0x34007802b006e 0x2684421402b8026 0xbc0108a76805f) (w 0xac00680130842 0x1cc24e89fa8043 0xe9463185e10022 0x23a008c01510b6)) (q (w 0xf406882c303b2 0x3172017c01506be 0x84008802f0b82 0x1084006800b001e) (w 0x540158565000a 0x24ec5f7400b8026 0x1dc409e81590286 0x8e40d581f1100a))) (q (q (w 0x8343b2400d81a2 0x3441f826d02b2 0x7c4419400d801e 0x36007800d109a) (w 0x34007802d00b5 0x1ce2008c275001b 0x444198159035a 0xf5400b4011801a)) (q (w 0x114c153858d0476 0xa2c39385b90982 0x19a44e486f515aa 0x278a009c3bd09ce) (w 0x16ec56a88170c16 0x15640e981710026 0x440688239002a 0x46006800b001e)))))) (q (q (q (q (q (w 0x9d4427807b040d 0x64045823902b2 0x3400880150bb6 0x1a3c6f1400d801e) (w 0xc5c2ac89110c12 0x29fc4264011802a 0x674034805a8027 0x14400880178026)) (q (w 0xc5c5838559000a 0x16e426c4011802a 0x12e40d48a351106 0xc5c5838d290ab2) (w 0x52010c0151402 0x44010803f002e 0xc5c5838559000a 0x1b7c05b4011802a))) (q (q (w 0x1b434786c90c16 0x1564087811501e2 0xd6a00bc0151a52 0x23a00bc0170272) (w 0x1092010c2c10182 0x18241f583970062 0x15644418a9b1432 0xae00a8d29062e)) (q (w 0x4400b80d5003e 0x156400283170bb6 0x74c2df4011802a 0x8143758d650ea2) (w 0x34bc29d8e5f02e2 0xbcc2008c47018e 0x2c1c008834b000e 0x3c2ed800d062e)))) (q (q (q (w 0x1e00a800b0ab2 0x360af87871ba1 0x1c9c0d08535015d 0xae478f82211392) (w 0x1fac18a89a104da 0x1d4026800d0636 0x542ac8c5b077a 0x9743058b3e8023)) (q (w 0xcc0c740178fd6 0x1c4419b806710ce 0xae478f81250442 0x3400b8b6304da) (w 0x156462d80750222 0x5413284ef06d2 0x156403a83bd009a 0x213a008c0150022))) (q (q (w 0x6404589a100c6 0x445b181390a5e 0x2c00780150bb6 0xf32008c0d1000e) (w 0x176c50084b906ba 0x19841b4825500ea 0x156427783dd18b6 0x5e00a8317160e)) (q (w 0x2fc328849d0531 0x4e009807d033a 0x79c29f81610e8d 0x1462d85db0026) (w 0x13b469c800d002a 0xda412a84b116c6 0x156427783dd0cc2 0x316c00b8317160e))))) (q (q (q (q (w 0x5c01580d3002a 0x316c0088317000a 0x540058559000e 0x1c72003c00f0bb6) (w 0x3dc457f8b9707da 0x33c24d82268017 0x2ec28b8599030e 0x80431d865308ba)) (q (w 0x195c07c88da801b 0x46251801c801f 0x401180f30221 0x98412e8163048a) (w 0x3cc09f400181a2 0x90c15c825c8027 0x1bd45cb8c60802f 0x4f403f80170dee))) (q (q (w 0x40c419401781a2 0x8e0ce8822803b 0x204a001c0030025 0x22c4384013800e) (w 0x22c40f402b9076 0x17a018c015005f 0xce00a85db0116 0xcc40c800d1039)) (q (w 0x2042006c013000e 0x1c4074013805a 0x254059400d801a 0x3400384210067) (w 0x344c2f5400d802a 0x2bfc10a85b71cfa 0xef409e80170796 0x108400bc0150ac2)))) (q (q (q (w 0x204400a80430fc2 0xde003800d005a 0xc201fc0931019 0x377a018c007006e) (w 0x68c1c68b1700d6 0x6ec00a821b0ac2 0x1c3f0804302be 0x340af80150d5a)) (q (w 0xcc003881d0062 0x55a006c007002a 0xc6619813d13a2 0x207c021815900ed) (w 0x203c052808b039a 0x1c00680150a5e 0xcc06480868067 0x5a019c015000e))) (q (q (w 0x2c5400bc0d11c42 0x1a400680330ab6 0x540038043002a 0x1c01980cd103e) (w 0x156c01f8014806f 0x340198037002a 0x31c400b400d800e 0xef200bcc710062)) (q (w 0x5c021403186fa 0x6c018800d03de 0x1c00a8033006e 0x1c40e80070026) (w 0x1242009c275001b 0xbc407401782e2 0xc600d8830805f 0x210c41a81cb1049))))))) (q (q (q (q (q (q (w 0x7ec1c485d7031a 0x2b5452a80170cca 0x24042ee858f0902 0x360416181191bae) (w 0xbc01086a10fc2 0x4c00685db002a 0x1b840004033800e 0x16543a187470da2)) (q (w 0x203c01c88128003 0xce00380331032 0x204440780271019 0x36400980071026) (w 0xc0b140278066 0x1c6c12f86db0dae 0x205c190860b0e2e 0x2d400b85ed008e))) (q (q (w 0x542a988f10042 0x2001c015005e 0xb0c4808dd7092a 0x5401780030042) (w 0x9c003800d01a2 0x176c02f88128003 0x7cc40f40038d42 0xe00188111026)) (q (w 0xc013c10b1021 0xe0038013002a 0x109c305813f1ac1 0x398c37b80b5102e) (w 0x1c841a883410dba 0xacc5bc870b1d56 0x23c474b85af14f6 0x48c33485db0aa6)))) (q (q (q (w 0x9c00a4033802a 0x34e421540338066 0x120424a8e6f02f2 0x278c0b382410c1a) (w 0xcc3f0881f02b2 0x3400380010006 0x600388150026 0xe00381cb101d)) (q (w 0x1c9c61185b50981 0x272437a828b15aa 0x295438585688027 0x4c10a85b70816) (w 0x205433480270ac2 0x540b880210fc2 0x139c001880d01b2 0xe0068001000e))) (q (q (w 0xc009c2751021 0x1c2001c00d000e 0x1c8c16786c900d6 0x1bd437b86f111e2) (w 0x211c0b88561002e 0x5e00a86690566 0x12fc037870b07bd 0x100c05e85b703d6)) (q (w 0x15840b8817d002e 0x5e33480150566 0x56003810b0029 0x1f8440a84e7002d) (w 0x4001801501a2 0x1c0098007001a 0x11d402c4003801a 0x3419a81670ec2))))) (q (q (q (q (w 0x1c001881f0002 0x6003800d0026 0x92445786431d11 0xa400f40038002) (w 0x19845b183170226 0xb3413d400780ea 0x20fc32b824909ee 0x1084027400d8002)) (q (w 0x1412006c001001a 0x4006801382de 0x5e0718546802b 0x400681e50a06) (w 0x9bc04d8506803f 0x34fa010c00d0002 0x2c7436f80a90146 0x4f4577800b16c6))) (q (q (w 0x253c62d807500d2 0x2972005c0010aca 0x244c4a6804b0722 0x2bbc7b88b63163a) (w 0x2c0158959027a 0x340348021129e 0x5400f856518b6 0x400b85428017)) (q (w 0x84006800b005a 0x15c25884148017 0x43c07685411152 0x266c073813d0eca) (w 0x5740bb80c301c2 0x2cc2828503059a 0x8441d85610076 0x34034800b002a)))) (q (q (q (w 0x6e442040158002 0x340348021002a 0x2c00e80010016 0xeda005c00d00d2) (w 0xfc42f7886f027a 0x1924040881d074e 0x360058873088a 0x17f41bb8b2d0881)) (q (w 0x104c0b981450b96 0x186c31181c701b6 0x325410b88c50022 0xfc42cc826f1186) (w 0x151a00ac0010136 0x54000850502ee 0x2b9a006c00b001a 0x4a006c00d052e))) (q (q (w 0x30c52d40138002 0x189409e841316c6 0x85c462810d0c46 0x10342cc826f1186) (w 0xb4425809b1036 0xec42b40158002 0x2c2a00bc001124e 0x21b400b8875023a)) (q (w 0x212c2278013002a 0x206c41e809b005a 0x4006800b10e6 0x2c14980028017) (w 0xcec43740038002 0x21640018877147a 0x2c0588a67074e 0xa7c0834003801a)))))) (q (q (q (q (q (w 0x87200ac00105ba 0x5400bc5ab0002 0xc005829f05ba 0xa5c08340158002) (w 0x2d7440c401d8ae2 0x12e45338293181a 0x204453388130002 0x4f42fb401f9e2a)) (q (w 0x403a864b0526 0x190c73081648043 0x7c01082490526 0x340588015003a) (w 0x4001800b1e2a 0x146475c8010802b 0x46000881f0c8a 0x414f82dd002d))) (q (q (w 0x9444ac8870802f 0x4418b8a3d002e 0x340588003002a 0x213a006c0010016) (w 0x5478a800d04a2 0x36000800b0006 0x54006825110b5 0x40058a670006)) (q (w 0x2e00082248007 0x3612680e104e1 0x32008c36b0251 0x3ac3c5400d8002) (w 0x25040e0843506da 0x250200ac5650cd2 0x1e2a00bc58f092a 0x411a401d8bca)))) (q (q (q (w 0x26fc25a8014803f 0x562b280750cfe 0x2bbc700826b0769 0x8609e8d8700fe) (w 0xc5c500813b0021 0x4603a867f000e 0xbf425285131259 0x19842d78691036e)) (q (w 0x9e000840d0a5e 0x72014c0c516c5 0x60c5d1895d031e 0x11640148121108e) (w 0x6cc374870d057a 0x28438e86fd0e42 0x1d433480bd002e 0x39c0c48e3e803b))) (q (q (w 0xa44321840d001a 0xae000816f0492 0x204c01782cd00ed 0x79440c803b101e) (w 0x404073402d8002 0xb3427e800f0c86 0x3b427e8018801f 0x123409e8b1d002a)) (q (w 0x3a00ac00118b6 0x8a2007c0010492 0x540078833059a 0x6600080030bb6) (w 0x7a00ac1d50029 0x6d44198765059a 0xb400c8015001e 0x40158003081a))))) (q (q (q (q (w 0x311c2c18808801f 0x361c71a84b90042 0xc0158681091a 0x5600081e51032) (w 0x15043b3817b1145 0xb343218e6104e6 0x79440c802b0492 0x66000800f002a)) (q (w 0x3f404b80fb155d 0x51c192813b0792 0xd4425886430e56 0x29ec16686ff0e42) (w 0x204c40a8e9711e2 0x71400b80190fc2 0x5401582490076 0x3c00181e51032))) (q (q (w 0x28e408940178002 0x9dc00f8e6f0272 0x5c408881f059a 0xac124803b002a) (w 0x35fa00ac001001e 0x4f40148f711c6a 0x314c340848d1b0e 0xc015800f002a)) (q (w 0x44046884e802f 0x314c42188451092 0xc03a83fd0076 0xb3411240198002) (w 0xa600c80218002 0x440a3827710e1 0x64014885510ba 0x314c001803b07fa)))) (q (q (q (w 0x398423240118002 0xb340138643109e 0x314c1248843108a 0xec00b80110bb6) (w 0xc007802b002a 0xc8c0be40198002 0x214400e84811652 0x4462982cd0266)) (q (w 0x541fe803b002e 0x4001802b001e 0xf1c5f284f6803b 0x4e417e8277007a) (w 0x314c01d80070cc2 0x7c3b440078002 0x741668643000e 0x176c0cc81b70032))) (q (q (w 0x3c00a80170022 0x92401d83fd081a 0xac53780010056 0x200a003c0010076) (w 0xa440068643006a 0x1c124840d02de 0x190c596400d8002 0x20f432b82cd050e)) (q (w 0x3e00080070492 0x37d4610873b1801 0x21b2008c669027a 0x4442580210266) (w 0x157440088610006 0x215c40d800f001a 0x400382cd0076 0x21d400484648007)))))))) (q (q (q (q (q (w 0x92416686430006 0x39a001c001000e 0x192c27b80f50a42 0xc14982490c86) (w 0x12420f40038002 0x228c75e89691682 0x32405840078282 0x3600082cc8013)) (q (w 0x922007c0010819 0x416a40118002 0x5e0008096802b 0x141200cc0010299) (w 0x4290401d8002 0x86000803a803f 0xa4a014c00105e1 0x4139402b8002))) (q (q (w 0xbe0008540805b 0x13da019c00102dd 0x401240358002 0xde00081c2804b) (w 0x60201cc00102b5 0x2423440018002 0xc44164009841e 0x5c0c281b08063)) (q (w 0x20ac18e803b8472 0xdc0ac80330006 0xfe0008036807b 0xfc32b801d041d) (w 0x200ec0330006 0xea01fc0370cae 0xdc019831d02b2 0x20ec04188928077)))) (q (q (q (w 0x30c001803b1092 0x7434081590072 0x21b200ec03f007a 0x20ec02080010c96) (w 0xf401f801d0076 0xea4017401d806e 0x5c1118185035e 0xe401b80330006)) (q (w 0x80c480401782b2 0x21d2017c83d1082 0xce164884b116e 0xbc0198a0f1085) (w 0x30c01b82b70042 0x83c00e81590072 0x5c001803f0026 0x15404c4013804a))) (q (q (w 0x5c01f80030026 0x4c32580008027 0xc40b68001806e 0x6441040138006) (w 0x44d280178006 0x64001823f1066 0x1c0168764803b 0x156c419801d0086)) (q (w 0x643f48835047e 0x40108003001a 0x6441e4007802e 0x2f9c4114007800e) (w 0x3441580430016 0xc412801b0026 0x2032005c0070042 0x2d7425c8023004e))))) (q (q (q (w 0x20942ad800b0bb6 0x3401088270fca 0xc00d80130002 0x1594021400b800e) (w 0x400582a9000a 0x14c4164005800e 0x160038003000a 0x10440048b010029)) (q (w 0x196400188c1002e 0x44002864b006a 0x2606b8840800f 0x21040fc84ff14c5) (w 0xa40078d89069e 0x192c0158285032e 0x7c00080210022 0x22005c007000a))) (q (w 0x3c003800b1182 0x1e00280110006 0xc007844b0cbd 0x2af40038421000a) (w 0x7c14281970412 0x4002864b0056 0x110042 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  intro h12 h14 h15 h27 h28 h44 h58 h59 h64 h76 h78 h79 h91 h96 h100 h114 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2614024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4097,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1133 21),Z2135,(R Z2911 u128 128)⟩,⟨(R (R Z192 u76 76) u100 100),(R u91 Z1387 91),(R u14 Z2339 14),Z3158⟩,⟨(R u91 Z558 91),Z1727,Z2472,Z3560⟩,⟨(R Z957 u27 27),(R u101 Z1939 101),(R u37 (R u21 Z2719 21) 37),Z3992⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4114,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1206 u32 32),Z2170,(R u121 Z2938 121)⟩,⟨Z403,(R u96 Z1438 96),Z2369,Z3211⟩,⟨(R u14 Z683 14),Z1787,(R u114 Z2586 114),Z3665⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1987 101),Z2794,Z4012⟩⟩,⟨⟨⟨Z88,Z4132,Z88,Z88⟩,Z1235,Z2222,(R u121 (R u114 Z2981 114) 121)⟩,⟨Z455,Z1518,(R Z2404 u15 15),Z3319⟩,⟨(R u12 Z795 12),(R (R Z1839 u44 44) u164 164),Z2626,Z3774⟩,⟨(R u21 Z1057 21),Z2028,Z2837,Z4031⟩⟩,⟨⟨⟨Z141,Z4156,Z141,Z141⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3102⟩,⟨Z495,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u79 Z2426 79),Z3496⟩,⟨Z897,(R u101 Z1898 101),Z2665,(R Z3906 u100 100)⟩,⟨(R u21 Z1082 21),(R Z2060 u100 100),Z2863,(R Z4079 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4101,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1156 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨(R (R Z294 u69 69) u78 78),(R u91 Z1391 91),Z2343,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z576 12),Z1756,Z2483,Z3612⟩,⟨(R u91 Z970 91),Z1958,(R u101 (R u85 Z2745 85) 101),Z3996⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4119,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u96 Z1217 96),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨(R u1 Z408 1),(R u21 Z1458 21),(R Z2378 u78 78),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R u14 Z692 14) u142 142),Z1809,(R u114 Z2591 114),Z3689⟩,⟨Z1028,(R u101 Z1997 101),(R u114 Z2798 114),Z4016⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4137,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 (R u91 Z1265 91) 121),Z2261,(R u121 Z3028 121)⟩,⟨(R u12 Z463 12),(R u96 Z1530 96),Z2411,Z3325⟩,⟨(R u96 Z823 96),(R u37 Z1873 37),Z2641,Z3820⟩,⟨(R u85 Z1062 85),Z2033,Z2841,Z4037⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4160,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1331,(R u101 Z2313 101),(R u57 Z3106 57)⟩,⟨(R (R Z508 u76 76) u78 78),(R (R u96 Z1658 96) u128 128),Z2437,Z3505⟩,⟨Z921,(R u37 Z1906 37),(R u114 Z2675 114),Z3911⟩,⟨(R u85 Z1104 85),(R u57 Z2074 57),(R (R Z2881 u64 64) u184 184),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4105 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1171 85),Z2158,(R u121 Z2930 121)⟩,⟨(R u79 Z334 79),(R u91 Z1422 91),(R u14 Z2347 14),Z3193⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1765,(R Z2487 u128 128),Z3639⟩,⟨(R u91 Z980 91),(R u37 Z1969 37),Z2768,Z4003⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4123,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1221,Z2201,(R u121 Z2973 121)⟩,⟨(R u65 Z434 65),(R u85 Z1490 85),Z2382,(R Z3258 u128 128)⟩,⟨(R (R u79 Z773 79) u95 95),(R Z1814 u100 100),Z2606,Z3752⟩,⟨Z1037,Z2016,Z2812,(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4148,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 (R u91 Z1277 91) 121),(R (R Z2275 u76 76) u100 100),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u14 (R u12 Z471 12) 14),(R u96 Z1541 96),(R u79 Z2415 79),Z3422⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R Z1888 u5 5) 37),Z2647,Z3825⟩,⟨(R u85 Z1068 85),Z2046,Z2851,Z4041⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4164,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1338,(R u101 Z2322 101),(R u57 Z3118 57)⟩,⟨(R u12 Z521 12),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3521⟩,⟨(R u114 Z925 114),(R u37 Z1911 37),(R u114 Z2684 114),Z3916⟩,⟨(R u85 Z1108 85),(R u121 Z2093 121),Z2889,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4110 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1194,Z2166,(R u121 Z2934 121)⟩,⟨(R u79 Z346 79),(R u91 Z1429 91),Z2358,(R Z3207 u128 128)⟩,⟨(R u79 Z657 79),Z1774,(R u114 Z2577 114),Z3645⟩,⟨Z989,(R u37 Z1974 37),(R u114 Z2790 114),Z4008⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4128,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z1226 96),Z2218,(R u121 (R u114 Z2977 114) 121)⟩,⟨(R u65 Z443 65),(R u14 Z1506 14),Z2388,(R (R Z3262 u95 95) u128 128)⟩,⟨Z777,Z1825,(R (R Z2616 u59 59) u179 179),Z3757⟩,⟨Z1041,Z2022,Z2823,Z4027⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4152,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1305,(R u37 Z2284 37),Z3052⟩,⟨(R u12 Z475 12),(R u96 Z1643 96),Z2420,Z3488⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1892 101),Z2655,Z3899⟩,⟨(R u21 Z1077 21),Z2053,Z2858,Z4046⟩⟩,⟨⟨Z173,(R u91 Z1375 91),Z2332,(R u121 Z3143 121)⟩,⟨(R u91 Z554 91),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3545⟩,⟨Z930,(R u101 Z1934 101),(R Z2698 u100 100),Z3983⟩,⟨(R u85 Z1112 85),(R u121 Z2106 121),(R Z2907 u128 128),Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4098,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1140 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨(R (R Z193 u76 76) u100 100),(R (R u91 Z1388 91) u95 95),Z2340,Z3178⟩,⟨(R u12 Z566 12),(R Z1735 u50 50),Z2474,Z3608⟩,⟨(R Z962 u27 27),(R u101 Z1940 101),(R u37 (R u21 Z2720 21) 37),(R Z3993 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4115,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z1213 96),Z2181,(R u121 Z2939 121)⟩,⟨Z404,Z1447,Z2372,Z3231⟩,⟨(R u14 Z684 14),Z1788,(R u114 Z2588 114),Z3666⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1988 101),Z2795,Z4013⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4134,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1242 57),Z2250,(R u121 Z2982 121)⟩,⟨Z459,(R u14 Z1519 14),(R Z2406 u15 15),Z3321⟩,⟨(R u96 (R u79 Z811 79) 96),(R (R Z1842 u44 44) u164 164),Z2627,Z3810⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2029,Z2838,Z4032⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4157,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1319,(R u101 Z2307 101),(R Z3103 u128 128)⟩,⟨Z505,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R u79 Z2427 79),Z3500⟩,⟨(R Z906 u50 50),(R u101 Z1901 101),Z2666,Z3907⟩,⟨(R u21 Z1083 21),Z2064,Z2869,(R Z4080 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4102,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1159 85),Z2144,(R u57 Z2927 57)⟩,⟨(R (R Z297 u69 69) u78 78),(R (R u91 Z1392 91) u95 95),(R u14 Z2344 14),(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u114 Z1757 114),(R Z2484 u128 128),Z3613⟩,⟨(R u91 Z971 91),(R u37 Z1959 37),(R u101 (R u85 Z2746 85) 101),Z3997⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4120,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1218,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨(R u1 Z414 1),(R u21 Z1462 21),(R Z2379 u78 78),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z751 79),Z1810,(R u114 Z2592 114),Z3690⟩,⟨Z1029,(R u101 Z1998 101),Z2803,Z4017⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4138,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1268 121),(R (R Z2271 u76 76) u100 100),(R u121 (R u91 Z3029 91) 121)⟩,⟨(R u14 Z465 14),Z1533,(R u79 Z2412 79),Z3327⟩,⟨Z830,(R u37 Z1878 37),Z2642,Z3821⟩,⟨(R u85 Z1064 85),Z2034,Z2842,(R Z4038 u100 100)⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4161,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1335,(R u101 Z2316 101),(R u57 Z3111 57)⟩,⟨(R (R Z511 u76 76) u78 78),Z1659,Z2439,Z3506⟩,⟨(R u114 Z922 114),(R u37 Z1907 37),(R u114 Z2677 114),Z3912⟩,⟨(R u85 Z1105 85),(R u57 Z2076 57),(R (R Z2884 u64 64) u184 184),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4107 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,Z2161,(R u121 Z2931 121)⟩,⟨(R u79 Z335 79),(R u91 Z1424 91),(R u14 Z2348 14),Z3194⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1770,Z2488,Z3641⟩,⟨Z981,(R u37 Z1970 37),Z2769,Z4004⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4124,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 Z1222 96),Z2203,(R u121 (R u114 Z2974 114) 121)⟩,⟨(R u65 Z437 65),(R u85 Z1493 85),Z2383,(R (R Z3259 u95 95) u128 128)⟩,⟨(R (R u79 Z774 79) u95 95),(R Z1815 u100 100),Z2610,Z3754⟩,⟨Z1038,Z2017,Z2813,Z4023⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4149,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1280 121),Z2276,(R u121 Z3039 121)⟩,⟨(R u14 (R u12 Z472 12) 14),Z1544,Z2416,Z3425⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1889 101),Z2652,Z3854⟩,⟨(R u85 Z1069 85),Z2047,Z2852,Z4043⟩⟩,⟨⟨⟨Z160,Z4165,Z160,Z160⟩,Z1339,Z2325,(R u121 Z3132 121)⟩,⟨(R (R Z538 u15 15) u27 27),(R u37 (R u1 Z1678 1) 37),(R (R Z2457 u44 44) u176 176),Z3522⟩,⟨(R u114 Z927 114),(R u37 Z1913 37),(R u114 Z2686 114),Z3917⟩,⟨(R u85 Z1109 85),(R u121 Z2096 121),Z2897,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4111 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1195,Z2167,(R u121 Z2935 121)⟩,⟨(R Z349 u69 69),(R u96 Z1431 96),Z2361,(R Z3208 u128 128)⟩,⟨(R u79 Z660 79),Z1775,(R u114 Z2579 114),Z3651⟩,⟨Z990,(R Z1983 u167 167),(R u114 Z2791 114),Z4009⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4129,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1227,Z2219,(R u121 Z2978 121)⟩,⟨(R u65 Z446 65),Z1507,Z2390,(R Z3263 u95 95)⟩,⟨(R u14 (R u12 Z788 12) 14),Z1828,(R (R Z2618 u59 59) u179 179),Z3765⟩,⟨(R u21 Z1044 21),Z2023,Z2824,Z4028⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4153,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2287 37),(R Z3099 u128 128)⟩,⟨(R u14 Z476 14),(R u96 Z1644 96),(R u79 Z2421 79),Z3489⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1894 101),Z2656,Z3900⟩,⟨(R u21 Z1078 21),Z2057,Z2859,Z4047⟩⟩,⟨⟨Z179,(R u91 Z1376 91),(R u14 Z2333 14),(R u121 Z3144 121)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u101 (R u65 Z1704 65) 101),Z2462,Z3547⟩,⟨Z936,(R u101 Z1935 101),Z2700,Z3984⟩,⟨Z1129,Z2112,Z2908,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4099,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1142 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2924 57)⟩,⟨Z286,(R (R u91 Z1389 91) u95 95),Z2341,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z567 12),(R Z1737 u50 50),Z2476,Z3610⟩,⟨(R u91 Z967 91),(R u101 Z1941 101),(R u101 (R u85 Z2736 85) 101),(R Z3994 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4117,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1215,Z2185,(R u121 Z2940 121)⟩,⟨Z405,(R u21 Z1449 21),Z2376,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z687 14),Z1791,(R u114 Z2589 114),Z3668⟩,⟨Z1019,(R u101 Z1995 101),(R u114 Z2796 114),Z4014⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4135,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1245 57),Z2252,(R u121 Z3026 121)⟩,⟨(R u14 (R u12 Z460 12) 14),(R u14 Z1520 14),(R Z2408 u15 15),Z3322⟩,⟨(R u79 Z812 79),(R (R Z1843 u44 44) u164 164),Z2630,Z3816⟩,⟨(R u85 Z1060 85),Z2030,Z2839,Z4033⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4158,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1325,(R u101 Z2310 101),(R Z3104 u128 128)⟩,⟨(R (R Z506 u76 76) u78 78),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R u79 Z2428 79),Z3501⟩,⟨(R Z908 u50 50),(R u101 (R Z1904 u69 69) 101),Z2667,Z3908⟩,⟨(R u21 Z1085 21),(R u57 Z2067 57),Z2875,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4103 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1167 85),Z2154,(R u57 Z2928 57)⟩,⟨(R (R Z298 u69 69) u78 78),(R (R u91 Z1393 91) u95 95),(R u14 Z2345 14),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u114 Z1758 114),(R Z2485 u128 128),Z3632⟩,⟨Z972,(R u37 Z1960 37),Z2753,Z3998⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4121,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u96 Z1219 96),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2944 121)⟩,⟨(R u1 Z415 1),(R u85 Z1481 85),(R Z2380 u78 78),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u79 Z757 79),Z1811,(R u114 Z2593 114),Z3696⟩,⟨Z1030,(R u101 Z2000 101),Z2806,Z4020⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4139,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1271 121),(R (R Z2273 u76 76) u100 100),(R u121 Z3036 121)⟩,⟨Z469,(R u96 Z1537 96),Z2413,Z3328⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1880 37),Z2644,Z3823⟩,⟨(R u85 Z1065 85),Z2035,Z2849,Z4039⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4162,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1336,(R u101 Z2317 101),(R u57 Z3112 57)⟩,⟨Z512,(R u37 (R u1 Z1666 1) 37),Z2444,Z3517⟩,⟨Z923,(R u37 Z1908 37),Z2680,Z3913⟩,⟨(R u85 Z1106 85),(R u57 Z2080 57),(R (R Z2885 u64 64) u184 184),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4108 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1189,Z2164,(R u121 Z2932 121)⟩,⟨(R u79 Z343 79),(R u96 (R u91 Z1425 91) 96),(R u14 Z2349 14),(R Z3205 u128 128)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1771,(R Z2511 u50 50),Z3642⟩,⟨(R u91 Z982 91),(R u37 Z1971 37),(R Z2776 u50 50),Z4006⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4126,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u96 Z1223 96),Z2205,(R u121 Z2975 121)⟩,⟨(R u65 Z440 65),(R Z1496 u95 95),Z2385,(R (R Z3260 u95 95) u128 128)⟩,⟨(R (R u79 Z775 79) u95 95),Z1819,Z2613,Z3755⟩,⟨Z1039,Z2018,Z2814,Z4024⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4150,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1288,(R u37 Z2278 37),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u12 Z473 12),(R Z1551 u78 78),(R u79 Z2417 79),Z3427⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1890 101),Z2653,Z3866⟩,⟨(R u85 Z1073 85),Z2051,Z2855,Z4044⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4166,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1340,Z2329,(R u121 Z3137 121)⟩,⟨(R u91 (R u79 Z550 79) 91),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3524⟩,⟨(R u114 Z928 114),(R u101 Z1932 101),(R u114 Z2688 114),Z3981⟩,⟨(R u85 Z1110 85),(R u121 Z2100 121),Z2898,Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4112 u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1201,Z2168,(R u121 Z2936 121)⟩,⟨Z401,(R u96 Z1433 96),Z2366,Z3209⟩,⟨(R (R Z669 u69 69) u78 78),Z1782,(R u114 Z2580 114),Z3661⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1985 101),(R u114 Z2792 114),Z4010⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4130,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1228 96),Z2220,(R u121 Z2979 121)⟩,⟨(R u65 Z447 65),(R u14 Z1510 14),Z2394,Z3317⟩,⟨(R u14 (R u12 Z790 12) 14),Z1831,(R (R Z2619 u59 59) u179 179),Z3769⟩,⟨(R u21 Z1046 21),Z2024,Z2829,Z4029⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4154,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2290 37),(R Z3100 u128 128)⟩,⟨(R u14 Z478 14),(R u96 Z1649 96),(R u79 Z2424 79),Z3491⟩,⟨Z883,(R u101 Z1895 101),Z2657,Z3901⟩,⟨(R u21 Z1080 21),(R Z2058 u100 100),Z2860,Z4048⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u91 Z1377 91),Z2335,(R u121 Z3150 121)⟩,⟨(R u79 Z556 79),Z1712,Z2466,Z3557⟩,⟨Z943,(R u101 Z1936 101),(R u37 (R u21 Z2710 21) 37),Z3990⟩,⟨(R u21 Z1130 21),Z2117,(R Z2909 u128 128),Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4100,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1144 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨Z289,(R (R u91 Z1390 91) u95 95),(R u14 Z2342 14),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z570 12),(R u114 Z1755 114),(R Z2482 u128 128),Z3611⟩,⟨Z969,Z1957,(R u101 (R u85 Z2742 85) 101),Z3995⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4118,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z1216 96),Z2188,(R u121 Z2941 121)⟩,⟨Z406,(R u21 Z1452 21),(R Z2377 u78 78),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z690 14),Z1808,(R u114 Z2590 114),Z3670⟩,⟨Z1022,(R u101 Z1996 101),(R u114 Z2797 114),Z4015⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4136,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1256 u27 27),Z2255,(R u121 Z3027 121)⟩,⟨(R u12 Z462 12),(R u96 Z1527 96),Z2409,Z3323⟩,⟨(R u96 (R u79 Z813 79) 96),(R (R Z1844 u44 44) u164 164),Z2639,Z3817⟩,⟨(R u85 Z1061 85),Z2031,Z2840,Z4036⟩⟩,⟨⟨⟨Z151,Z4159,Z151,Z151⟩,Z1328,(R u101 Z2311 101),Z3105⟩,⟨(R (R Z507 u76 76) u78 78),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2435,Z3503⟩,⟨Z920,Z1905,(R u114 Z2674 114),Z3909⟩,⟨(R u85 Z1103 85),(R u57 Z2070 57),(R (R Z2880 u64 64) u184 184),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4104 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1168 85),Z2155,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u79 Z331 79),(R u96 (R u91 Z1421 91) 96),Z2346,Z3192⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z1760 u100 100),(R Z2486 u128 128),Z3635⟩,⟨(R u91 Z979 91),(R u37 Z1961 37),Z2767,Z4000⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4122,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1220,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2945 121)⟩,⟨(R u1 Z420 1),(R u85 Z1482 85),(R Z2381 u78 78),Z3251⟩,⟨(R (R u79 Z771 79) u95 95),(R Z1813 u100 100),Z2594,Z3697⟩,⟨Z1036,Z2011,Z2811,Z4021⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4140,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2274 u76 76) u100 100),(R u121 Z3037 121)⟩,⟨(R u14 (R u12 Z470 12) 14),(R u96 Z1539 96),Z2414,Z3351⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1885 37),Z2646,Z3824⟩,⟨(R u85 Z1066 85),Z2045,Z2850,Z4040⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4163,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1337,(R u101 Z2320 101),(R u57 Z3117 57)⟩,⟨(R u12 Z516 12),(R u37 (R u1 Z1672 1) 37),Z2450,Z3519⟩,⟨(R u114 Z924 114),(R u37 Z1910 37),Z2682,Z3915⟩,⟨(R u85 Z1107 85),Z2086,Z2888,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4109 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1192,Z2165,(R u121 Z2933 121)⟩,⟨Z345,(R u96 (R u91 Z1427 91) 96),Z2356,(R Z3206 u128 128)⟩,⟨Z618,Z1773,(R u121 (R u114 Z2516 114) 121),Z3644⟩,⟨Z985,(R u37 Z1972 37),(R Z2778 u50 50),Z4007⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4127,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1225 96),Z2217,(R u121 Z2976 121)⟩,⟨(R u65 Z441 65),Z1500,Z2387,(R (R Z3261 u95 95) u128 128)⟩,⟨(R (R u79 Z776 79) u95 95),Z1822,(R (R Z2615 u59 59) u179 179),Z3756⟩,⟨Z1040,Z2019,Z2815,Z4025⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4151,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1294,(R u37 Z2281 37),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u12 Z474 12),(R (R (R Z1574 u15 15) u27 27) u32 32),(R u79 Z2418 79),Z3430⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1891 101),Z2654,Z3868⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2052,Z2856,Z4045⟩⟩,⟨⟨⟨Z164,Z4167,Z164,Z164⟩,(R u91 Z1370 91),Z2330,(R u121 Z3138 121)⟩,⟨(R u79 Z551 79),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u114 Z929 114),(R u101 Z1933 101),Z2691,Z3982⟩,⟨(R u85 Z1111 85),(R u121 Z2102 121),(R Z2906 u128 128),Z4092⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4113 u100 100),Z35,Z35⟩,(R Z1203 u32 32),Z2169,(R u121 Z2937 121)⟩,⟨Z402,Z1435,Z2367,(R Z3210 u128 128)⟩,⟨(R u14 Z674 14),Z1785,(R u114 Z2583 114),Z3663⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1986 101),Z2793,Z4011⟩⟩,⟨⟨⟨Z87,Z4131,Z87,Z87⟩,Z1231,Z2221,(R u121 (R u114 Z2980 114) 121)⟩,⟨(R u65 Z450 65),(R u14 Z1517 14),Z2399,Z3318⟩,⟨(R u14 Z792 14),Z1834,(R (R Z2620 u59 59) u179 179),Z3773⟩,⟨(R u21 Z1052 21),Z2025,Z2830,Z4030⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4155,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2299 u173 173),(R Z3101 u128 128)⟩,⟨Z479,(R u96 (R Z1653 u95 95) 96),Z2425,Z3495⟩,⟨Z894,(R u101 Z1896 101),Z2664,Z3905⟩,⟨(R u21 Z1081 21),(R Z2059 u100 100),Z2862,Z4049⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u91 Z1381 91),(R u14 Z2336 14),Z3155⟩,⟨(R u91 (R u79 Z557 79) 91),Z1723,Z2468,Z3559⟩,⟨Z946,(R u101 Z1937 101),(R u37 (R u21 Z2716 21) 37),Z3991⟩,⟨(R u21 Z1131 21),Z2124,(R Z2910 u128 128),Z4096⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
