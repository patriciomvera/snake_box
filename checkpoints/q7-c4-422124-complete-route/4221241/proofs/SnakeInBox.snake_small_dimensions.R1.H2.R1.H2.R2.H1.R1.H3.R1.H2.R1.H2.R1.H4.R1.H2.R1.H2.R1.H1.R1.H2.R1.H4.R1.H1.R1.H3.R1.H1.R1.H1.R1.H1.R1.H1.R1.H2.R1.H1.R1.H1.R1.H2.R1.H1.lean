import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2754596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 57349) (lf 57349)) (lf 1333122667527847972) (lf 8781650092566125265038) (lf 1007715)) (node (node (lf 86321394720901) (lf 98966650126366) (lf 86321394720901) (lf 86321394720901)) (lf 16174686381) (lf 104576584825608357357961242) (lf 1139548161054572732)) (node (node (lf 99516339626131) (lf 16913031292) (lf 99516339626131) (lf 99516339626131)) (lf 12685058221) (lf 140202699579551) (lf 3522845)) (node (lf 990878240020267148) (lf 8486466157489704943750) (lf 1925227) (lf 3490127))) (node (node (node (lf 2483200005) (lf 83572547584016) (lf 2483200005) (lf 2483200005)) (lf 1532067) (lf 132506252353681) (lf 2056419)) (node (node (lf 87420906365063) (lf 14362001443) (lf 87420906365063) (lf 87420906365063)) (lf 1387141674136125460) (lf 6510321693) (lf 9408965512754617893054)) (node (node (lf 963857191810515078) (lf 131956428636256) (lf 963857191810515078) (lf 963857191810515078)) (lf 12819325087) (lf 123709958095056) (lf 3195179)) (node (lf 18144022470681) (lf 745551) (lf 110016382146554406048989228) (lf 3490139))) (node (node (node (lf 4765048839) (lf 10200834072) (lf 4765048839) (lf 4765048839)) (lf 15906218149) (lf 186923151294484) (lf 2039929)) (node (node (lf 936828446616682632) (lf 16912769148) (lf 936828446616682632) (lf 936828446616682632)) (lf 16711622837) (lf 1135030266232406172) (lf 3252619)) (node (node (lf 972878684850651272) (lf 139653412798566) (lf 972878684850651272) (lf 972878684850651272)) (lf 12752191664) (lf 1892455) (lf 3408183)) (node (lf 1351843) (lf 7315529805) (lf 140203907735783) (lf 3342691))) (node (node (node (lf 1677795333) (lf 10940022812) (lf 1677795333) (lf 1677795333)) (lf 12819226791) (lf 9076798001593970114710) (lf 8523833403)) (node (node (lf 1677893651) (lf 14362894422) (lf 1677893651) (lf 1677893651)) (lf 9224227824150620029082) (lf 105785658228184424664121374) (lf 3522833)) (node (lf 837756402579759250) (lf 13758931077) (lf 1908841) (lf 3178821)) (node (lf 385063) (lf 5436465223) (lf 7584194609) (lf 3211631)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (lf 385069) (lf 15101206735) (lf 811059)) (node (node (lf 95118293049477) (lf 123155906297886) (lf 95118293049477) (lf 95118293049477)) (lf 1466419) (lf 14967070931) (lf 2089087)) (node (node (lf 99516339626117) (lf 14362116182) (lf 99516339626117) (lf 99516339626117)) (lf 16980091053) (lf 9371950412022486253726) (lf 3178785)) (node (lf 1302559) (lf 15637995657) (lf 1007723) (lf 3375445))) (node (node (node (lf 9463472261) (lf 13087408144) (lf 9463472261) (lf 9463472261)) (lf 3288703013) (lf 679955) (lf 1859763)) (node (node (lf 113810124972175) (lf 819235) (lf 113810124972175) (lf 113810124972175)) (lf 9002857885867424759972) (lf 105181121531399715726917660) (lf 8523817073)) (node (node (lf 1261025489527668744) (lf 15435874404) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 17114325151) (lf 6913040483) (lf 3326251)) (node (lf 53328528793617) (lf 1695949) (lf 132507057627309) (lf 3277151))) (node (node (node (lf 11208302727) (lf 13087473688) (lf 11208302727) (lf 11208302727)) (lf 8707709976289488437388) (lf 188022327492678) (lf 136905641238713)) (node (node (lf 1204243) (lf 13087703092) (lf 1204243) (lf 1204243)) (lf 1531963) (lf 53332690034719) (lf 3350935)) (node (node (lf 50029859676187) (lf 16644923512) (lf 50029859676187) (lf 50029859676187)) (lf 581699) (lf 13208337187768711561254) (lf 3522871)) (node (lf 1351717) (lf 7315628109) (lf 140203907735727) (lf 3457381))) (node (node (node (lf 9731907719) (lf 117658213859356) (lf 9731907719) (lf 9731907719)) (lf 16040452239) (lf 16711885015) (lf 16980598971)) (node (node (lf 29139004497941) (lf 1597540) (lf 29139004497941) (lf 29139004497941)) (lf 68723570860061) (lf 123710025195679) (lf 3227925)) (node (lf 981886983952621714) (lf 56630151012359) (lf 66528037642343) (lf 3162439)) (node (lf 6912532487) (lf 6375989319) (lf 132507192107185) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (lf 10994736881380318609442) (lf 123709085573265) (lf 2056437)) (node (node (lf 918828892453707908) (lf 131951999451166) (lf 918828892453707908) (lf 918828892453707908)) (lf 483379) (lf 9224371956933029675162) (lf 69826438225983)) (node (node (lf 87421443301523) (lf 131955757547606) (lf 87421443301523) (lf 87421443301523)) (lf 139100905906333) (lf 6510338081) (lf 3227941)) (node (lf 10551960966121102983182) (lf 972891882010476680) (lf 2056427) (lf 3490133))) (node (node (node (lf 10000375941) (lf 126453501706256) (lf 10000375941) (lf 10000375941)) (lf 4094009357) (lf 14698602707) (lf 16712114357)) (node (node (lf 113811198828687) (lf 1925155) (lf 113811198828687) (lf 113811198828687)) (lf 9002857885867424645268) (lf 139103322218701) (lf 8389599329)) (node (node (lf 1261025489527668744) (lf 16643981412) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12819341497) (lf 59930162520133) (lf 3260721)) (node (lf 53328528744465) (lf 1695939) (lf 1080994218401956012) (lf 3440993))) (node (node (node (lf 13355835527) (lf 126454038577176) (lf 13355835527) (lf 13355835527)) (lf 7449485359) (lf 122610110881943) (lf 1121531563521802424)) (node (node (lf 10403094675) (lf 126455917625396) (lf 10403094675) (lf 10403094675)) (lf 4228341787) (lf 69825498701903) (lf 3547567)) (node (node (lf 87421711769747) (lf 17047576702) (lf 87421711769747) (lf 87421711769747)) (lf 1630403) (lf 128108608413863) (lf 3326269)) (node (lf 6778429477) (lf 14027432077) (lf 140203773255855) (lf 3457383))) (node (node (node (lf 10268778629) (lf 10469859356) (lf 10268778629) (lf 10268778629)) (lf 7583703087) (lf 15101272217) (lf 2072701)) (node (node (lf 3556974613) (lf 1925187) (lf 3556974613) (lf 3556974613)) (lf 68723570745373) (lf 140202833862863) (lf 3473689)) (node (lf 33537319477269) (lf 14430101703) (lf 7584161893) (lf 3293511)) (node (lf 3288653861) (lf 100949364644900102929432590) (lf 132507057856689) (lf 3359091)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 1925293) (lf 123709085556881) (lf 2056439)) (node (node (lf 43432789811215) (lf 12080021539) (lf 43432789811215) (lf 43432789811215)) (lf 837768498751226002) (lf 8389369947) (lf 1148555360443678910)) (node (node (lf 118207768879239) (lf 15033204832) (lf 118207768879239) (lf 118207768879239)) (lf 4228243487) (lf 123709890961617) (lf 3408169)) (node (lf 122606218076311) (lf 1044953874766004360) (lf 68727060930637) (lf 3473751))) (node (node (node (lf 13221666949) (lf 138548129792016) (lf 13221666949) (lf 13221666949)) (lf 11879686285) (lf 1531274456344330260) (lf 16712130775)) (node (node (lf 26940249612297) (lf 16107462768) (lf 26940249612297) (lf 26940249612297)) (lf 20804157478) (lf 1135030266232520908) (lf 3162371)) (node (node (lf 828746454143238280) (lf 15772467302) (lf 828746454143238280) (lf 828746454143238280)) (lf 104466222612656) (lf 13134568226422340206660) (lf 3473717)) (node (lf 303139) (lf 1925339) (lf 62129856897103) (lf 3162467))) (node (node (node (lf 7305658333200028598407) (lf 136349643374616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702695) (lf 8191327264458147414166) (lf 2056315)) (node (node (lf 14161240211) (lf 136351522422836) (lf 14161240211) (lf 14161240211)) (lf 12685107355) (lf 52232909938719) (lf 3178765)) (node (node (lf 120407060603027) (lf 138555109113976) (lf 120407060603027) (lf 120407060603027)) (lf 6778626117) (lf 8781695141208057757862) (lf 3277119)) (node (lf 99517413499013) (lf 14832738445) (lf 7584211053) (lf 3195245))) (node (node (node (lf 24740152582149) (lf 138548935098396) (lf 24740152582149) (lf 24740152582149)) (lf 11216124826914795126800) (lf 1794139) (lf 139105067180253)) (node (node (lf 3556941829) (lf 16107724912) (lf 3556941829) (lf 3556941829)) (lf 16980091067) (lf 122610245099679) (lf 3375389)) (node (lf 85837127663781805736230924) (lf 15503777927) (lf 16175145191) (lf 3244363)) (node (lf 7046750217) (lf 14966972615) (lf 8892402629997261095088) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (lf 1333122666856742920) (lf 1712209) (lf 1007699)) (node (node (lf 95118293082253) (lf 10603749406) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 14967087323) (lf 1139548160517701820)) (node (node (lf 86321931657349) (lf 17046683715) (lf 86321931657349) (lf 86321931657349)) (lf 12685058205) (lf 140202699514015) (lf 3440927)) (node (lf 990895282651873428) (lf 14564335815) (lf 893035) (lf 3178833))) (node (node (node (lf 4630683653) (lf 10939924496) (lf 4630683653) (lf 4630683653)) (lf 1925307) (lf 1728595) (lf 2056403)) (node (node (lf 96216999387271) (lf 14362632278) (lf 96216999387271) (lf 96216999387271)) (lf 1387137825643986964) (lf 8389369933) (lf 8523849849)) (node (node (lf 1253401) (lf 136354475212896) (lf 1253401) (lf 1253401)) (lf 17114325179) (lf 123709958062288) (lf 3244331)) (node (lf 18144022470673) (lf 876623) (lf 110016824881924623630434348) (lf 3277149))) (node (node (node (lf 9666409167489381498887) (lf 10939990040) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 12684992653) (lf 1761367) (lf 25233924200)) (node (node (lf 936845489248256140) (lf 17046683683) (lf 936845489248256140) (lf 936845489248256140)) (lf 136901614280857) (lf 1826911) (lf 3260675)) (node (node (lf 1269787) (lf 16107044971) (lf 1269787) (lf 1269787)) (lf 12617973936) (lf 61029808365639) (lf 3424567)) (node (lf 1368227) (lf 6241755205) (lf 132507192058063) (lf 3375461))) (node (node (node (lf 1677860873) (lf 98966515908636) (lf 1677860873) (lf 1677860873)) (lf 16040452263) (lf 15101272279) (lf 8255135803)) (node (node (lf 29139004465171) (lf 15033172035) (lf 29139004465171) (lf 29139004465171)) (lf 1548349) (lf 105785658223678075989245982) (lf 3358995)) (node (lf 981871590655615122) (lf 112163408068740) (lf 62129454243941) (lf 3227973)) (node (lf 319495) (lf 6376005711) (lf 111225344864161882050265136) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (lf 483373) (lf 16174948559) (lf 679987)) (node (node (lf 112710479093893) (lf 10604019742) (lf 112710479093893) (lf 112710479093893)) (lf 434227) (lf 14967070875) (lf 8523735103)) (node (node (lf 702645114753925252) (lf 126458199326806) (lf 702645114753925252) (lf 702645114753925252)) (lf 16980091037) (lf 1843297) (lf 3211553)) (node (lf 52231030448159) (lf 15638077577) (lf 1941739) (lf 3391829))) (node (node (node (lf 10000343173) (lf 117657408552976) (lf 10000343173) (lf 10000343173)) (lf 4094042157) (lf 6107619411) (lf 1728691)) (node (node (lf 113811198713999) (lf 1335396) (lf 113811198713999) (lf 113811198713999)) (lf 9002857885867424759956) (lf 139103322218715) (lf 8523817057)) (node (node (lf 153933775577108) (lf 876644) (lf 153933775577108) (lf 153933775577108)) (lf 140200551866527) (lf 106993846205060452603936802) (lf 3178801)) (node (lf 18143888220177) (lf 1679555) (lf 139104127393965) (lf 3318163))) (node (node (node (lf 13355786375) (lf 117657945423896) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 188022797295686) (lf 136904835801273)) (node (node (lf 3422724115) (lf 117659824472116) (lf 3422724115) (lf 3422724115)) (lf 4228358203) (lf 53332690001999) (lf 3416479)) (node (node (lf 50029859659795) (lf 16912449643) (lf 50029859659795) (lf 50029859659795)) (lf 680003) (lf 13208364209916567142438) (lf 3359035)) (node (lf 3557138469) (lf 14027432133) (lf 132507191861423) (lf 3539301))) (node (node (node (lf 10268778631) (lf 123155772080156) (lf 10268778631) (lf 10268778631)) (lf 8781505959783715618958) (lf 14564384921) (lf 17114816731)) (node (node (lf 1946361877) (lf 15435874371) (lf 1946361877) (lf 1946361877)) (lf 33538661785629) (lf 123710025162959) (lf 3375385)) (node (lf 1286173) (lf 56630687883271) (lf 7584161895) (lf 3211591)) (node (lf 95668720124038) (lf 7449731143) (lf 132507192074449) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (lf 1433773) (lf 15101206733) (lf 2007267)) (node (node (lf 1171471) (lf 136350046027806) (lf 1171471) (lf 1171471)) (lf 417811) (lf 1810525) (lf 14093884496544365527102)) (node (node (lf 118207768879251) (lf 136353804124246) (lf 118207768879251) (lf 118207768879251)) (lf 1564735) (lf 6510321697) (lf 3309861)) (node (lf 10551960982613844549658) (lf 1044949476048404616) (lf 1941613) (lf 3539285))) (node (node (node (lf 11074117765) (lf 15771762704) (lf 11074117765) (lf 11074117765)) (lf 7315365933) (lf 14430134419) (lf 16980549813)) (node (node (lf 927837191354318991) (lf 1335403) (lf 927837191354318991) (lf 927837191354318991)) (lf 4228276263) (lf 123709890863261) (lf 8389533793)) (node (node (lf 101715094462613) (lf 16912449636) (lf 101715094462613) (lf 101715094462613)) (lf 12819341489) (lf 55531981545509) (lf 3375413)) (node (lf 10625756950164884652056) (lf 1794255) (lf 1135037413930401964) (lf 3490145))) (node (node (node (lf 11208417415) (lf 10201423896) (lf 11208417415) (lf 11208417415)) (lf 4228243495) (lf 122609976631495) (lf 9187586568371679461560)) (node (node (lf 14161191059) (lf 12080472116) (lf 14161191059) (lf 14161191059)) (lf 8254906427) (lf 53332689936415) (lf 3383707)) (node (node (lf 102815008792731) (lf 136355548954736) (lf 102815008792731) (lf 102815008792731)) (lf 1728707) (lf 131407143297191) (lf 3162431)) (node (lf 6778298373) (lf 14832738501) (lf 8855513644349823500462) (lf 3506535))) (node (node (node (lf 10268844169) (lf 15771861020) (lf 10268844169) (lf 10268844169)) (lf 3288702993) (lf 136904298930329) (lf 8389615677)) (node (node (lf 29139004465157) (lf 1597547) (lf 29139004465157) (lf 29139004465157)) (lf 11658900734477227884572) (lf 123710025097375) (lf 3490073)) (node (lf 33537050976269) (lf 15503843527) (lf 8121032805) (lf 3342663)) (node (lf 2617548809) (lf 14027448519) (lf 132507057660081) (lf 3391859)))) (node (node (node (node (lf 873787397950718084) (lf 3178881) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433763) (lf 16175079633) (lf 2023651)) (node (node (lf 25840603750407) (lf 12080930868) (lf 25840603750407) (lf 25840603750407)) (lf 1482805) (lf 6241869853) (lf 1148555360443547838)) (node (node (lf 118208171532435) (lf 126458870415456) (lf 118208171532435) (lf 118208171532435)) (lf 8523341871) (lf 1013431976714764496) (lf 3457321)) (node (lf 999903581552459926) (lf 647245) (lf 68727060930605) (lf 3490135))) (node (node (node (lf 13221798021) (lf 139647641436176) (lf 13221798021) (lf 13221798021)) (lf 15906250925) (lf 186923151409172) (lf 17114783975)) (node (node (lf 82208726765350394861289480) (lf 16643981347) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 20804255782) (lf 1008927827197264028) (lf 3187075)) (node (node (lf 972861642219094152) (lf 131956831289446) (lf 972861642219094152) (lf 972861642219094152)) (lf 104466222612656) (lf 13134568226422340206628) (lf 3506485)) (node (lf 319523) (lf 1053962173398220994) (lf 62129856897071) (lf 3195235))) (node (node (node (lf 1122313) (lf 138548666662936) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 9076798002144061571222) (lf 8523849851)) (node (node (lf 7748434236364146507923) (lf 138550545711156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819325083) (lf 69825364418639) (lf 3211535)) (node (node (lf 120409073885339) (lf 139654620758136) (lf 120409073885339) (lf 120409073885339)) (lf 5167947781) (lf 9076843046387410583718) (lf 3326271)) (node (lf 94569074278532) (lf 15906480269) (lf 62129856946225) (lf 3244397))) (node (node (node (lf 24740957921293) (lf 139648446742556) (lf 24740957921293) (lf 24740957921293)) (lf 11879702673) (lf 6376104027) (lf 139104127525053)) (node (node (lf 83417800140907063963435012) (lf 16643981379) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103916399665309) (lf 140202699612319) (lf 3391773)) (node (lf 121508719730843) (lf 127008023109831) (lf 16712016103) (lf 3260747)) (node (lf 3288637449) (lf 16040714439) (lf 1085498367919390896) (lf 3375481))))) (node (node (node (node (node (lf 155655) (lf 3539321) (lf 155655) (lf 155655)) (lf 1333122667527847944) (lf 12396716473473078771788) (lf 1007667)) (node (node (lf 112710479126669) (lf 13087522846) (lf 112710479126669) (lf 112710479126669)) (lf 16174686353) (lf 16846135515) (lf 9335178535360133824700)) (node (node (lf 99516339658901) (lf 17047249022) (lf 99516339658901) (lf 99516339658901)) (lf 16980091061) (lf 8265145767599913156766) (lf 3490079)) (node (lf 990895282651873420) (lf 15638077639) (lf 909419) (lf 3244369))) (node (node (node (lf 4630814725) (lf 98965710602256) (lf 4630814725) (lf 4630814725)) (lf 1053944579064430754) (lf 712787) (lf 2056371)) (node (node (lf 113809185431687) (lf 15033172003) (lf 113809185431687) (lf 113809185431687)) (lf 1387141674136010772) (lf 6241755165) (lf 8523849841)) (node (node (lf 18143619751945) (lf 138553498501216) (lf 18143619751945) (lf 18143619751945)) (lf 12819226783) (lf 123709823844560) (lf 3260715)) (node (lf 18144022437905) (lf 876635) (lf 139104396091597) (lf 3342685))) (node (node (node (lf 9597689991) (lf 98966247473176) (lf 9597689991) (lf 9597689991)) (lf 15906349229) (lf 1540282755446358086) (lf 136905775456441)) (node (node (lf 936845489248256136) (lf 17046986878) (lf 936845489248256136) (lf 936845489248256136)) (lf 16711622809) (lf 53332690034775) (lf 3293443)) (node (node (lf 17044376608787) (lf 16108052592) (lf 17044376608787) (lf 17044376608787)) (lf 1597507) (lf 13208364209916567371846) (lf 3473719)) (node (lf 1466531) (lf 7315497029) (lf 132507192058031) (lf 3391845))) (node (node (node (lf 9739988966106397196292) (lf 10469531676) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12819226767) (lf 136904298930391) (lf 17114833147)) (node (node (lf 1946329107) (lf 15033983072) (lf 1946329107) (lf 1946329107)) (lf 33539064504349) (lf 123710025195735) (lf 3490067)) (node (lf 981886983952629915) (lf 1630279) (lf 66527500755045) (lf 3260741)) (node (lf 843815) (lf 7449747535) (lf 132507192107241) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (lf 876589) (lf 14027448465) (lf 1666398938913718322)) (node (node (lf 918820095555379332) (lf 126454441230366) (lf 918820095555379332) (lf 918820095555379332)) (lf 3959857203) (lf 14698569883) (lf 8523604031)) (node (node (lf 810731505810817156) (lf 14362173526) (lf 810731505810817156) (lf 810731505810817156)) (lf 139100905971885) (lf 6510338141) (lf 3178789)) (node (lf 52231030431759) (lf 15638143113) (lf 1958123) (lf 3424597))) (node (node (node (lf 11074084997) (lf 123154966773776) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 5839151123) (lf 9224480056518695862450)) (node (node (lf 96217938911367) (lf 15435874339) (lf 96217938911367) (lf 96217938911367)) (lf 9002839869819446395028) (lf 123709890977949) (lf 8523751521)) (node (node (lf 153933305774088) (lf 1925220) (lf 153933305774088) (lf 153933305774088)) (lf 140200551768223) (lf 1053968771877191842) (lf 3211569)) (node (lf 53328528777241) (lf 1794253) (lf 1135039063399416012) (lf 3342687))) (node (node (node (lf 10134610055) (lf 123155503644696) (lf 10134610055) (lf 10134610055)) (lf 3288719399) (lf 1540282755446358086) (lf 1121531563521933528)) (node (node (lf 10109185075051814354963) (lf 123157382692916) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 4094124083) (lf 69825498701911) (lf 3457285)) (node (node (lf 10404368998033204142098) (lf 16913358972) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 811075) (lf 13208364209366475784230) (lf 3178813)) (node (lf 6778363941) (lf 14832771277) (lf 140203773452495) (lf 3359079))) (node (node (node (lf 84122371432581) (lf 10469802012) (lf 84122371432581) (lf 84122371432581)) (lf 1450033) (lf 136903762043033) (lf 17114816699)) (node (node (lf 29138736029701) (lf 15436636262) (lf 29138736029701) (lf 29138736029701)) (lf 68723570810925) (lf 140202833862871) (lf 3408153)) (node (lf 33537051025429) (lf 12027664488512300269574) (lf 8121032807) (lf 3227975)) (node (lf 126455515504802) (lf 7449862223) (lf 132507192074417) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (lf 1417379) (lf 16174948557) (lf 2007251)) (node (node (lf 17043571204103) (lf 138549069316126) (lf 17043571204103) (lf 17043571204103)) (lf 12550840499) (lf 6510321755) (lf 140203773386943)) (node (node (lf 87421443301511) (lf 138552827412566) (lf 87421443301511) (lf 87421443301511)) (lf 4228341791) (lf 12986944728738600452128) (lf 3326245)) (node (lf 10551960982613844549646) (lf 1044953874094915720) (lf 68727060930661) (lf 3359063))) (node (node (node (lf 13221601413) (lf 131951059927056) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 6241689621) (lf 17114800375)) (node (node (lf 927837191354310790) (lf 1925283) (lf 927837191354310790) (lf 927837191354310790)) (lf 170428463464486) (lf 139103322218653) (lf 8121098337)) (node (node (lf 101715094446217) (lf 17046683748) (lf 101715094446217) (lf 101715094446217)) (lf 12819308721) (lf 57731139018789) (lf 3391797)) (node (lf 10625756950164884652048) (lf 1925327) (lf 1957999) (lf 3514795))) (node (node (node (lf 13355901063) (lf 15771828248) (lf 13355901063) (lf 13355901063)) (lf 4228243471) (lf 122609976533143) (lf 1121531562716496056)) (node (node (lf 10403111059) (lf 15772057652) (lf 10403111059) (lf 10403111059)) (lf 94905178124558541550665754) (lf 69825498701855) (lf 3490055)) (node (node (lf 120407194837147) (lf 138554572243056) (lf 120407194837147) (lf 120407194837147)) (lf 1859779) (lf 9076870068535266394310) (lf 3211583)) (node (lf 55528894275589) (lf 15906480325) (lf 9372022478413690945710) (lf 3539303))) (node (node (node (lf 684626317392527492) (lf 131951865233436) (lf 684626317392527492) (lf 684626317392527492)) (lf 7583703085) (lf 16711884953) (lf 68727731888189)) (node (node (lf 1946329093) (lf 1925315) (lf 1946329093) (lf 1946329093)) (lf 12685107381) (lf 140202833862815) (lf 3522841)) (node (lf 85837127663781805736280084) (lf 15503909063) (lf 8121098345) (lf 3162443)) (node (lf 7046750245) (lf 14966989007) (lf 1085498367919587536) (lf 3506547)))) (node (node (node (node (lf 1409359877) (lf 3211649) (lf 1409359877) (lf 1409359877)) (lf 1532079) (lf 15101206673) (lf 2023635)) (node (node (lf 43432789794823) (lf 1335363) (lf 43432789794823) (lf 43432789794823)) (lf 33538661720085) (lf 6510321741) (lf 1148555359906676926)) (node (node (lf 118208171532423) (lf 15033262176) (lf 118208171532423) (lf 118208171532423)) (lf 8523341855) (lf 1013431976714764496) (lf 3522857)) (node (lf 999903581552459918) (lf 745549) (lf 68726792429645) (lf 3539287))) (node (node (node (lf 2617319431) (lf 85772107743256) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 186922480205844) (lf 17114783959)) (node (node (lf 82209907429036952849072140) (lf 16644333688) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 170428463464486) (lf 1135030266232520860) (lf 3195139)) (node (node (lf 972878684850667668) (lf 136354877866086) (lf 972878684850667668) (lf 972878684850667668)) (lf 12752224440) (lf 13134550210374361710628) (lf 3522869)) (node (lf 417827) (lf 1679437) (lf 69826438291503) (lf 3228003))) (node (node (node (lf 1140924423) (lf 139648178307096) (lf 1140924423) (lf 1140924423)) (lf 11879702671) (lf 9076770979996205891734) (lf 8389615707)) (node (node (lf 1220629) (lf 139650057355316) (lf 1220629) (lf 1220629)) (lf 12550824091) (lf 52232641437727) (lf 3244303)) (node (node (lf 102815008776339) (lf 139654889193596) (lf 102815008776339) (lf 102815008776339)) (lf 6778560517) (lf 9076870068535266164902) (lf 3350935)) (node (lf 98967120789636) (lf 8707854109071898083468) (lf 7584210993) (lf 3342701))) (node (node (node (lf 42333143965709) (lf 10603487262) (lf 42333143965709) (lf 42333143965709)) (lf 16174686383) (lf 6376087635) (lf 1139548161054703836)) (node (node (lf 86321931657363) (lf 16644595832) (lf 86321931657363) (lf 86321931657363)) (lf 139100906021045) (lf 140202699579599) (lf 3440925)) (node (lf 121506572181645) (lf 118211393151111) (lf 16712081641) (lf 3293515)) (node (lf 7046733833) (lf 16040845519) (lf 1085498367650955440) (lf 3408249))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333122667527831560) (lf 12396716465226540220432) (lf 811091)) (node (node (lf 112711552868493) (lf 117658348077086) (lf 112711552868493) (lf 112711552868493)) (lf 1080961229026328720) (lf 14832853147) (lf 1139544861982818492)) (node (node (lf 99516071190661) (lf 123159664394326) (lf 99516071190661) (lf 99516071190661)) (lf 12684992669) (lf 9371954918371161129118) (lf 3522847)) (node (lf 990895282651824268) (lf 15638143175) (lf 876643) (lf 3342673))) (node (node (node (lf 78582687194285503361908741) (lf 9664225296) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1417261) (lf 745555) (lf 1859795)) (node (node (lf 96217938927759) (lf 15033720928) (lf 96217938927759) (lf 96217938927759)) (lf 6936804533563976614036) (lf 8389369885) (lf 8523849825)) (node (node (lf 1261025489527668744) (lf 139653010145376) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 17114325167) (lf 1859683) (lf 3309867)) (node (lf 53328528793625) (lf 12175328519692063703106) (lf 139104396091565) (lf 3211615))) (node (node (node (lf 10134560903) (lf 10201096216) (lf 10134560903) (lf 10134560903)) (lf 15906218125) (lf 188022797295698) (lf 136905641238745)) (node (node (lf 936845489248239752) (lf 12080144436) (lf 936845489248239752) (lf 936845489248239752)) (lf 136351858458776) (lf 69825498701915) (lf 3326211)) (node (node (lf 32437673631771) (lf 16643981419) (lf 32437673631771) (lf 32437673631771)) (lf 565315) (lf 13208364209916567371814) (lf 3506487)) (node (lf 1859747) (lf 5167947789) (lf 140203907735759) (lf 3424613))) (node (node (node (lf 84122371432583) (lf 13087506460) (lf 84122371432583) (lf 84122371432583)) (lf 16040583343) (lf 123709622509721) (lf 16980599003)) (node (node (lf 3556941843) (lf 819267) (lf 3556941843) (lf 3556941843)) (lf 68723570860085) (lf 140202833862875) (lf 3178773)) (node (lf 981886983818403986) (lf 56630687948871) (lf 7047274597) (lf 3342661)) (node (lf 6912532487) (lf 5436465167) (lf 132507192107217) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (lf 876591) (lf 132506252353743) (lf 2023669)) (node (node (lf 918828891648401540) (lf 15771877406) (lf 918828891648401540) (lf 918828891648401540)) (lf 3557187603) (lf 16846119067) (lf 69827243532351)) (node (node (lf 810733704834072708) (lf 15772336214) (lf 810733704834072708) (lf 810733704834072708)) (lf 139100905971869) (lf 53332690051105) (lf 3195173)) (node (lf 10551816850933027127310) (lf 1044953874766020804) (lf 1925347) (lf 3473749))) (node (node (node (lf 13221568645) (lf 9664495632) (lf 13221568645) (lf 13221568645)) (lf 4094009381) (lf 6107586579) (lf 16980582645)) (node (node (lf 113810124955783) (lf 15436374118) (lf 113810124955783) (lf 113810124955783)) (lf 9002857884217955877012) (lf 139103053766813) (lf 8389599345)) (node (node (lf 153933775577096) (lf 16107044964) (lf 153933775577096) (lf 153933775577096)) (lf 1144019321196232862) (lf 59930430972003) (lf 3244337)) (node (lf 53328528777233) (lf 1925325) (lf 1135039063399415980) (lf 3375457))) (node (node (node (lf 11208351879) (lf 10201366552) (lf 11208351879) (lf 11208351879)) (lf 4228259887) (lf 122610110881991) (lf 1121531563521933496)) (node (node (lf 10134659219) (lf 12080414772) (lf 10134659219) (lf 10134659219)) (lf 8254890043) (lf 53332690001951) (lf 3514795)) (node (node (lf 10404369013426366930962) (lf 17046683755) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1614019) (lf 131407277777095) (lf 3277117)) (node (lf 3557072901) (lf 15906513101) (lf 140203773452463) (lf 3408231))) (node (node (node (lf 9731907717) (lf 126454307012636) (lf 9731907717) (lf 9731907717)) (lf 3288719377) (lf 16711950553) (lf 16846119099)) (node (node (lf 1677893637) (lf 876611) (lf 1677893637) (lf 1677893637)) (lf 68723570810909) (lf 123710025162911) (lf 3424537)) (node (lf 51131384569883) (lf 12027736546106338197510) (lf 66528037642341) (lf 3260743)) (node (lf 126455045701766) (lf 6375989263) (lf 132507191877809) (lf 3539313)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 1532077) (lf 132506252353741) (lf 2007219)) (node (node (lf 25840603766799) (lf 139648580960286) (lf 25840603766799) (lf 25840603766799)) (lf 12148170899) (lf 68725987057755) (lf 1148555360443678942)) (node (node (lf 118208171548823) (lf 139652339056726) (lf 118208171548823) (lf 118208171548823)) (lf 8523341883) (lf 123710025212121) (lf 3375401)) (node (lf 105014032031895) (lf 1044953874766020744) (lf 62129722662957) (lf 3408215))) (node (node (node (lf 11074183301) (lf 136349106503696) (lf 11074183301) (lf 11074183301)) (lf 12685025453) (lf 186923151409220) (lf 16712130791)) (node (node (lf 1187857) (lf 16107044899) (lf 1187857) (lf 1187857)) (lf 20804255794) (lf 139103053652125) (lf 1729451534465237088)) (node (node (lf 119309428007061) (lf 15435915366) (lf 119309428007061) (lf 119309428007061)) (lf 12685090993) (lf 59930162274341) (lf 3424565)) (node (lf 1335331) (lf 1794243) (lf 69826572574823) (lf 3539297))) (node (node (node (lf 13356032135) (lf 131951596797976) (lf 13356032135) (lf 13356032135)) (lf 7449600047) (lf 9076798002144061571270) (lf 1121530463204868280)) (node (node (lf 12013756563) (lf 131953475846196) (lf 12013756563) (lf 12013756563)) (lf 12819341499) (lf 69825364451415) (lf 3178761)) (node (node (lf 102814874558611) (lf 139654083887216) (lf 102814874558611) (lf 102814874558611)) (lf 1613893) (lf 9076870068535266394278) (lf 3244351)) (node (lf 88255274414894044026257412) (lf 15906611405) (lf 1974385) (lf 3178861))) (node (node (node (lf 15944059559941) (lf 136349911810076) (lf 15944059559941) (lf 15944059559941)) (lf 7583703057) (lf 1117015867454570648) (lf 14020088513050138345532)) (node (node (lf 3557007381) (lf 16107044931) (lf 3557007381) (lf 3557007381)) (lf 12685107357) (lf 140202699612375) (lf 3277083)) (node (lf 85837127663781805736280076) (lf 14430036103) (lf 136905372803303) (lf 3195211)) (node (lf 3288653833) (lf 16040730831) (lf 1085498367919587504) (lf 3539315)))) (node (node (node (node (lf 4630585349) (lf 3342721) (lf 4630585349) (lf 4630585349)) (lf 1925295) (lf 16174948497) (lf 2023603)) (node (node (lf 9961593105864873598982) (lf 1597603) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1387141674136125476) (lf 8389402717) (lf 1148553160883421374)) (node (node (lf 711652314142883974) (lf 15772418144) (lf 711652314142883974) (lf 711652314142883974)) (lf 11732696719070832476190) (lf 123709958095064) (lf 3162411)) (node (lf 999903581552427150) (lf 876621) (lf 68726792429613) (lf 3359067))) (node (node (node (lf 4764803079) (lf 86871619387416) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 1531274456344330260) (lf 16577781975)) (node (node (lf 792713258540826760) (lf 16912449571) (lf 792713258540826760) (lf 792713258540826760)) (lf 12416622745) (lf 1135028616763637916) (lf 3227907)) (node (node (lf 972878684850667656) (lf 138553901154406) (lf 972878684850667656) (lf 972878684850667656)) (lf 12752224432) (lf 13134568226422339960868) (lf 3359031)) (node (lf 811043) (lf 5436448837) (lf 110621361578709332567638062) (lf 3309923))) (node (node (node (lf 1677795335) (lf 86871887822876) (lf 1677795335) (lf 1677795335)) (lf 16040468655) (lf 9076798002144061472918) (lf 8389615675)) (node (node (lf 29138736029715) (lf 14362001475) (lf 29138736029715) (lf 29138736029715)) (lf 16845856923) (lf 69825364418591) (lf 3457297)) (node (lf 120409073901723) (lf 11953940561512599404548) (lf 9076870067985174806694) (lf 3547567)) (node (lf 1368103) (lf 1695823) (lf 7584194641) (lf 3162479))) (node (node (node (lf 9887797121271134789636) (lf 10940039198) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879686289) (lf 8255168603) (lf 1139548161054703804)) (node (node (lf 99516071190675) (lf 16912449603) (lf 99516071190675) (lf 99516071190675)) (lf 139100906021021) (lf 122609976598687) (lf 3490077)) (node (lf 846763051944411276) (lf 127008023044231) (lf 136355549880550) (lf 3342667)) (node (lf 1333091880531165192) (lf 16040714383) (lf 1085497268139327664) (lf 3449251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9e15386170561 0x8924afc425088d 0x1f124b0c323064e 0x18443414963901e) (w 0x133c22546838d0e 0xa2c07882a08d0f 0x18f427e845692cb 0x25a640a879492cf)) (q (w 0x25ae2a486090571 0x1bac4b6c8150e7d 0xa2c09582b712df 0x20324b9c0f112e3) (w 0x78415a480d901e 0x1b0439182110636 0x1a5a4bac0070d7e 0x5a24bbc61d0c46))) (q (q (w 0x6060c0818705b2 0xeea4bcc9690dd5 0x111a4bdc4f309d2 0xa2c15b497d8c16) (w 0x2606212843a92ff 0x117a4c1c63d08b5 0xdc422cc4590c3a 0x3a4150445f89d6)) (q (w 0x18c431989588c3b 0x261e30c867c930b 0x262619083250449 0x248a4c5c5290a89) (w 0x21324c6c47508e2 0x26364c6885908de 0x1a0237dc80f0df5 0x20543c4498f8cca)))) (q (q (q (w 0x19fc4ae49918f2a 0x264e32886190c6a 0x19524cac5c904d5 0x1dda32bc6570c1e) (w 0xc144c749979012 0x266e319898e9333 0x264421e499d860a 0x26862128445133f)) (q (w 0x1fc636987f10c19 0x147a4d1c62f0c99 0x15ec32649a589ea 0x246c49189a78c6e) (w 0x1cde3ff87369353 0x26ae238846b120d 0x1a6a02cc37700b1 0x1fb43cc49ad8652))) (q (q (w 0x25b439949af8fa2 0x26ce407878a9363 0xa8a3d9c7b50f65 0x11724dac6cb0e6a) (w 0x18bc32849b786ea 0x1e363ff878c9373 0x249a4ddc4ef08b5 0x109421c49bd88e2)) (q (w 0x26fe332867e8873 0x195a4e0c37708b1 0x187c15549c38afa 0x271e23a88d8938b) (w 0x14924e4c73f0569 0xa2c15149cb8836 0x18d431c8916939b 0x18c431788da939f))))) (q (q (q (q (w 0x185c312867e93a3 0x1bfe36786fe93a7 0xe9c39387ab0ef9 0x18e432849d58422) (w 0x18cc31788d893af 0x276e182868093b3 0xca41a049dd8c66 0x844364872893bf)) (q (w 0x278630a845c8e53 0x278e39a880f0ff9 0x279618786330d01 0xe5a4f3c6690449) (w 0x8921e5c3950796 0x203c39a49e9846a 0x22f447e801a93d7 0x27b630a868091fb))) (q (q (w 0x27be25b85a50d05 0x1e444f8c7b50e75 0x10f44fac2a313e7 0x11ac23a891293ef) (w 0x1f243f6878e93f3 0x27f629e89fb887a 0x193a4ffc7b50f21 0x127c42d4a018c6a)) (q (w 0x28162c986829407 0x10f4503c9b30ff9 0x282e11d82249413 0x1f32192c3250642) (w 0x12c428d4a0d902a 0x284625783ba941f 0x842509c60b0879 0x18d432847278e4e)))) (q (q (q (w 0x285e27a8522942b 0x279250cc4870a3d 0xf4c1dd4a1b896a 0x148c29283f90906) (w 0x21fc442801a943b 0x287e1858342910b 0x204239bc7371021 0xa2c14f4a218ffe)) (q (w 0x98412c83389447 0x1cd44078718944b 0x502514c201144f 0x1b443ce4a2b8206) (w 0x18b2516c749089a 0x199434b466f8cde 0x1d0e3ff8742945f 0x1c8c518c7f90d7d))) (q (q (w 0xc341124a33800e 0x28c43bc42fd85fa 0x1de2518c3a7000e 0x13342224a358ff2) (w 0x5542578490946f 0x28ee14582b49473 0xbfe17f83110449 0x14f2188c4b71421)) (q (w 0x1b243634a1183a2 0x10dc30385388d8f 0x1b26365878b0f8a 0x1d1c3e2c7b50f35) (w 0x28fe0e88200947b 0x290625080f70875 0x19a41dd85ab0449 0xbfc34186810cce)))))) (q (q (q (q (q (w 0xc2c19f43118622 0x70c188826104b2 0x1a9c42d431190aa 0xd441b983111487) (w 0x1b4c3c48a41107a 0xd9426684450f2a 0x18bc5214311884a 0x193a188c3111487)) (q (w 0x291e3188a458582 0x154431b8311108a 0x292635688568623 0x217418883751095) (w 0x292e12c81ea8623 0x1a64526c26103d5 0x1a7a528c611149f 0xe0c2fe4a4d949a))) (q (q (w 0x1acc42b81eb04b2 0x15c0e186370c9a 0x7aa529c5530aa2 0x98402b8a558386) (w 0x18dc5288a5294af 0xc442a980570386 0x293e3328a4e94a3 0x216a529c0570386)) (q (w 0x18dc1888a5314a2 0x1acc48843118aa6 0xcfa529c42514a3 0x70c0f58a5984b2) (w 0x1cec14582a105c6 0x3c421d87910d9e 0x9642fe8a5294b7 0x127c0e18a5b03d6)))) (q (q (q (w 0x296e35988d694a7 0x10942224a5d8582 0x9642fe8a5c94bf 0x113c1c18a5303d6) (w 0x1a64308864d0c9e 0x15c0e1863714ae 0x293418885530aa2 0x154c02b81c30c6e)) (q (w 0x17f411d85f4949b 0x1844227869694a7 0x193252bc64f0cae 0x1a7c34c844f0c22) (w 0x17d452985b2889f 0x2976336822494a7 0x112c530ca3d0571 0x1b4437a4a638516))) (q (q (w 0xd0418389888deb 0x3ac4314a658686 0x1e363c6881094cf 0x1afe36086bf000d) (w 0x24d2360c6d31391 0xdd448b481183a2 0x1b3c3c8843b084a 0xa2c40882a30e76)) (q (w 0xc44526849f01e2 0x20460e889088f23 0x109421d8991146d 0x29a6305843a9393) (w 0x98452c4a6b8546 0x1e46353879094b3 0x17dc2fe83cf0b65 0x66e0a9819a94db))))) (q (q (q (q (w 0x29be31886a711b9 0x1a9c538c2c111b9 0x29343c88a6f0c9e 0x4ba3c8c5510c6e) (w 0x10c43374a4d80c6 0x29be39487e68cdf 0x1d2238ec6d10e39 0x3c44e647498da2)) (q (w 0x1b46368873c94e7 0x84239eca2503d5 0x1c8c1084a259466 0x1de63bc83a68e47) (w 0x1faa519c2f50449 0x203c37647eb8fda 0x29d609887358e6a 0xa8a11ec23d0555))) (q (q (w 0xc744b94a7781e2 0x299e0788a6694f3 0x61a53dc0d70531 0xa241574a7d8102) (w 0x1b2c3c5844094ff 0x2a0e31b864e9503 0x1bb2542c96f025d 0x1ae40034a879366)) (q (w 0xc7415d46b98d76 0x2a260e889328d77 0x1e2c21d4a8b93a2 0xc0c39e46cb8d96) (w 0x1cf60e181ad10f2 0xaac3c5c30310f1 0x1cf409580dd01d6 0x1d1c15c82890582)))) (q (q (q (w 0x1e6c36986cf0dd6 0x77c1b284490f2a 0x2454188842500ae 0x25a4399473d86ea) (w 0x29cc547c449151b 0x1fb438d4a91884a 0x2a42549c6f10e37 0x25e42244a9186ca)) (q (w 0x2a4254ac4250256 0x236c1ba89151512 0x1122188c3110e7a 0x2a5e145873d94c2) (w 0x2454212831113a2 0xc461ba81df06ca 0x4aa52ec59114b9 0x2a6e21d8a99950e))) (q (q (w 0x20aa54eca870875 0x1e441884a9f80c6 0x1bbe3ff86ee8623 0x292a3c8c6650d31) (w 0xc4c15d47ff8386 0xc4c3c88a709497 0x1e6c36787470576 0x1b3e2128a970892)) (q (w 0x70c3678a4f122d 0x1b3e317864f03be 0x133453186ad11ad 0x1ab4488479b83be) (w 0x193c160879b149f 0x1b3c3ff85fd0c5e 0xc44317864d0706 0x15c31b836506ea))))))) (q (q (q (q (q (q (w 0xae2188c5530aa2 0x182c15c43838516 0x1e6e18182aa8d9f 0xae2538c0ed0261) (w 0x30a369c6d30e7e 0x27c41504aa18106 0x12844e449f18de6 0x205438b49c981ee)) (q (w 0x2a960aa81829547 0x194a553c2c50cad 0x265c3d34aa988ea 0x28ca4cbc4e3074e) (w 0x11d45534a338602 0xc462a883111557 0x2332553c473154d 0x11bc4838a630582))) (q (q (w 0x1a7c30884c30c9a 0x7ac130844f0d32 0x15c1b281c303be 0x2ab64d882a0889f) (w 0x154c2a88637089d 0x298c466444f8622 0x1a5c261846f120e 0x195452b86110c62)) (q (w 0x18dc0ef844f0c9e 0xc442a9855106ca 0x109454b88dc889f 0x11bc48b864d0c62) (w 0x249c1b2863706ea 0x1544188844f03be 0x154638e8200889f 0x1cfc2a9c8150f85)))) (q (q (q (w 0x1cfe304853a8cab 0xf3c2fb4a578546 0x9ec5194a638bfa 0x260254bc341067a) (w 0x2ac60758aaf894e 0xcf41a1827f12c1 0x275e23289d69567 0x19fc31282350551)) (q (w 0x129c21d4ab58476 0x51c0a489d4956f 0xe5420d857e828f 0x193a55cc4630722) (w 0x89255dc6370aee 0x8dc1434abd8b9e 0x2afe1a0833d04be 0x1f1a560c63113ad))) (q (q (w 0x139422b47c79442 0x8d41534a218862 0x25345194ac38686 0x1e2421d4ac5860a) (w 0x299c3ca84a7102a 0x2b1e431842512be 0xbde17b83070449 0x4a2564c4f50d35)) (q (w 0x26bc2244129953a 0xaa254ec54b135f 0x2b2e10b829503b6 0x194a566c6070a91) (w 0x12409f4acf8af6 0x50401682ac95a3 0x182c2264ad3820e 0xaf63a28799057a))))) (q (q (q (q (w 0x19da56ac27d0681 0x137c15e4ad78bb2 0x104c29242bd863a 0x5242404ad98962) (w 0x10fc3c6867695b7 0x14ea3c6c3590b3a 0x167c0e686770f8e 0x2b762be89448f8f)) (q (w 0x1be256fc5930cfd 0x2b6c0ba879f102a 0x22020a4c42b0292 0x1be646488d512f6) (w 0xcf41a182811311 0x1f463f687d08f3f 0x148a4bdc40f0a45 0x7942a44adb89de))) (q (q (w 0x1f1e17887c695c3 0x2b8e20784eb0a45 0x147a572c4b30a49 0x1f32573c4e5095a) (w 0x1c451547cd9546 0x2a8e04b81469457 0x2252574c6050d25 0x2bae48a895d09be)) (q (w 0x1f22576c9f3087d 0xac09e47c98fda 0x15dc32b4aef827e 0x262412c834095e3) (w 0x262212cc3011466 0x2bce19e834304fe 0x262413d80a704d5 0x2bcc1808a3304b2)))) (q (q (q (w 0x1a0431282aa84b3 0x2bd611d834284d7 0x19fc34083d70b62 0x2b36566844895ef) (w 0xb821eec35707b9 0xb41534af982a6 0x281c21d402b8056 0x98402981ea940f)) (q (w 0x98633f894c83d7 0x1e5257dc4251215 0x96c4f445538aa6 0x27a6025855a8f2b) (w 0xaac15882950f29 0x2b40cf42b18686 0x2bf62b88930815b 0x2bfe4c0899112bd))) (q (q (w 0x1492580c6210d31 0x1b1c0034b03879e 0x5e403d81468d8f 0x155a582c1a302ea) (w 0x139422c4b078c76 0x51c1788b049613 0x6540c98099012e 0x25e0d186fd0e06)) (q (w 0xcf20a3c63f0ab5 0x1c0e17186fd8626 0x2c2e2ba8573125d 0x1a62586c0a10189) (w 0x14a42a34b0f8b6a 0x8f611e82ac9623 0x16c24c1c4ed1305 0x19fc34082410962)))))) (q (q (q (q (q (w 0x194430f82a90c32 0xcc0c34b138c62 0x2c5e2948548962b 0x2086410827710ad) (w 0x255258cca5d0d31 0xe5a58dc83904ee 0x2fa58ec41b0af2 0xd0258fc049009e)) (q (w 0x130c28f4b219312 0xc2417c82249647 0x2c9e07b8ab6964b 0x2c8a383c75f0e0d) (w 0x11bc4e14b298926 0x2c761bc8b1c9657 0x1a7c34d85c914b9 0x157c47683ba965b))) (q (q (w 0x1a5c2c886210cd6 0xadc189869a965f 0x1d8a598c6050cb2 0x1d8e1af83a7146a) (w 0x28d618082810685 0x2974112832b0d35 0x18942c5867e8657 0xc1419e82ab0562)) (q (w 0x1abc354895c8563 0x1a7430c869e9667 0xcc11f81da8d3b 0x183c193869a847f) (w 0x70c0f5469f8c22 0x8fe0e0823e83d7 0x7b20f7c1c303dd 0x71414c41ed8386)))) (q (q (q (w 0x17562c685d48533 0x174a1c0c3510701 0xd5429645d38b1a 0xd8e1a783628a5b) (w 0x16b222fc46308bd 0x162c2d845ad8b16 0x16be2c585ae8b63 0x76a2d9c58b0b65)) (q (w 0x7040ee41db8382 0x2a2e3178a8a83bb 0x1e5253dc2dd14f5 0x160c2d147958382) (w 0x16862c185a08b47 0xdb21afc34706bd 0xd241b7436d8692 0x16fe2c285be86df))) (q (q (w 0x75a295c5870a55 0xc3455a41d78372 0x28761a78a1c956b 0x1e32565c2211595) (w 0x13640a4478d8946 0x2b1e3188ac68293 0x1a4bac1b912e9 0x1af400346c58d8a)) (q (w 0x1e36180068d7b 0x10a013c6cd004d 0x1b8c06640438daa 0x33637280cc8d87) (w 0x842366c71f0421 0x1c9410846d58e42 0xb563a582d48423 0xe9a371c775074d))))) (q (q (q (q (w 0x1dec1d346e58eee 0x1c863be83a68e3f 0xfc21d3c77f074d 0x1e8424043f18f02) (w 0x1c963de852a8903 0x14aa3a5c7c10a55 0x1efc29547758f76 0x14ae3dc852a8eef)) (q (w 0x18323bdc7f30c19 0x1fd4306477d8fee 0x1b0e40a86c28c1b 0x1dea16ac81505a9) (w 0x1fb436f477b901e 0x9e3f680268dbf 0x1c12379c7b50de5 0x1ed402147058f6a))) (q (q (w 0x3363da80cc8087 0x12021f8c7b507e1 0x1d7c38044818f6a 0x1b863af86e08e03) (w 0x1da23a9c8070ea5 0x201c3ef475f900e 0x1b3640386cc8ed3 0x14aa371c8070dc5)) (q (w 0x2024387452b900e 0x1dfe40487d88e1f 0x1b5235ec8090d79 0x202437246d59012) (w 0x1dd640487748dcb 0x1c42374c7f90dd1 0x1fe43b647118ff2 0x1c963fc87248edb)))) (q (q (q (w 0x1cc23b2c7e30ec9 0x1f8c3b747318fc6 0x1e3f180068edf 0x1c7a108c7e30421) (w 0x1eac3b8471f8fc6 0x1b163d586c48ee3 0x1d6a390c7ab0e41 0x1d7438a475b8eba)) (q (w 0x1d463ae87508e2b 0x6a3aec8f50035 0xd4c00d43b18762 0xd3e1a7801a86a7) (w 0x6a3c0c8f30035 0xd4400d4345868a 0xd561aa801a86a3 0x6a1d5c3ab0035))) (q (q (w 0x23a400d43b7876e 0x1eae480801a8f43 0x6a3dac9050035 0x238400d47b991f2) (w 0x1ef6476801a8f77 0x6a3dfc8490035 0x232400d47c191ca 0x1f7e414801a8fb3)) (q (w 0xeea00dc8670035 0x227c1dd40198032 0x3e00783ba8fc7 0x1f8a00ac0150775) (w 0x22d43ae43bb916a 0x14b60e3852c8ebb 0x1e023f1c1c514f5 0x22741a247819166)))))))) (q (q (q (q (q (q (q (w 0xd560e38354868b 0x1dda3a5c1bf0e95 0x6fc2954777837e 0x1dd60df87748a57) (w 0x1e82392c1bf0e49 0x23043d547a19156 0x1ed646287b48f57 0x1eea3dcc8b90f71)) (q (w 0x22bc3de47bb9146 0x1efe42187be8f7b 0x1f623e0c8a70f81 0x208c3ef47d99136) (w 0x6e430801a8fbf 0x27423f6c6331569 0x74452b47f3958e 0x1fde0358b1c8feb))) (q (q (w 0xab411e802d03b5 0x5400c88fc8ff3 0x14ea403c949001e 0x1d2415b480992c6) (w 0x139c2788014901f 0x16c41228680902b 0x20a64f182a09047 0x2752424ca090c85)) (q (w 0x14f42c1822d078a 0x16dc46848678a76 0x15bc49d489f91ae 0x208c33e48c98aca) (w 0x2386207851a9047 0x1b0e14781450d85 0x2640c98aa30329 0x2ab44bf48e5832a)))) (q (q (q (w 0x1f2429d48e98516 0x23ce30088ed8e72 0x31a47ac3270681 0x99405f48f9848e) (w 0xdc15440bf84b6 0x241656582951203 0xcf43f6825b044a 0x61a504c2b10686)) (q (w 0x29ee1538a57847e 0x2a8e21484271461 0x1102556c73f056d 0x3ac0988a87950e) (w 0x9042d84ab58942 0x1a041548ac787ae 0x2b2e30c861f0cfe 0x27ac4d98a130541))) (q (q (w 0x1a0411d89e69427 0x199434d49e78d06 0xc143198a08963b 0xdc12081da9413) (w 0x1a0431282a90556 0x241415540378d06 0x9ec1124905852a 0x16c0634b3584fe)) (q (w 0x2cde0e4823f040e 0x2ce6304829110cd 0x14a42db81e50a8d 0x2cf6311845c9677) (w 0x2be259fc1e51621 0x2cd43348b41852a 0x6e41004b43867e 0x10c451c4b458376))))) (q (q (q (q (w 0x36a51cc66709f2 0xa5c06dc4330236 0x20da5a3c10102a2 0x2d2645e8949166a) (w 0x4aa5a5c3750abd 0x17c3634b4d81c2 0x2d340978b4f80c2 0x1ca414882b696a3)) (q (w 0x81c10281cd03c2 0x2d5614982b696a7 0x2d3e5aa8b4f16a5 0x2bf25a9c0dd0879) (w 0x140458e4afd8aea 0x18f458e4b578c7a 0x2d6e2c989be96b3 0x2d7633f83d70b61))) (q (q (w 0x2d7e19f83291125 0x13dc4034b61834e 0x1e445ac83fd16c7 0x5a40bf4b658c7a) (w 0xabc43b8297095e 0x2d9e31980dd01d6 0x10ec5b4c60b056d 0x1bb437589b312da)) (q (w 0xca45b38b6b8256 0x8ec5b08b650626 0x16c410b8241048e 0x26fc34083d70926) (w 0x244c356895b0cca 0x2d8631985d70d6a 0x2d9606e81c9055d 0x2d625b3c6690d01)))) (q (q (q (w 0x2dbe2808b6d8652 0x1a0211ac23503b5 0xdc44b34b7187ae 0x13fc27c880696e7) (w 0x2d861828b6096eb 0xae259cc1f11671 0x1d245bbc1bb037a 0x2dee0f182b896f3)) (q (w 0x254400780150f69 0x20403780c696fb 0x2060348b0c80df 0x9a586c329067d) (w 0x74c03080ef06ba 0x2dfe02f812e804f 0x6e40df853b1151 0x270608e89c09703))) (q (q (w 0x23fc5c1c5950a71 0x2e161a3834d11ce 0x2e1e07780e10d7d 0x1d625c4c0a10f55) (w 0x1d66165831f0422 0xd941ba898b127d 0x2e36189833e9717 0x23f227fc4ff08b1)) (q (w 0x25625c7c06f0102 0x2d8435a8b918d66 0x2d061918b4096c3 0x2e4e1a58347086d) (w 0x47402c8083163d 0x1ed44c480690142 0x20ec20f806f1686 0xc3c4ab88c512a2)))))) (q (q (q (q (q (w 0x2043d540a1968e 0x2c7e5a3841f00de 0x2861878b0d0141 0x9e25cac5a7137d) (w 0x2d62106c20d041e 0x26fc2d38b9792c2 0x2e6e2d389609733 0x21e444a8b1f1071)) (q (w 0x2c7e0d681a70362 0x9e42d1877f0e59 0x168a396c22d0782 0x1dfe2c186e30fae) (w 0x1caa5cec37d0029 0x1e0a5cfc2790d9a 0xad23c1c4070dc6 0xdd422b4ba1862e))) (q (q (w 0x8b42d14ba38c7e 0x2e861488ba0974b 0x1d2409781f70571 0x1cc41064ba78dea) (w 0x83627189970f52 0x1dec271c1c914fd 0x14ea398c9630a76 0x93415d49978b0e)) (q (w 0x93c15a4a7f849e 0x16741ac86c89753 0x9441268b108b3b 0x2e7c1488ba684a3) (w 0x2574050887a9757 0x25542e0893e8143 0x2841948b590d3a 0x1840778130975b)))) (q (q (q (w 0x1d2453f8baa975f 0x20025d5c643100a 0x14a4321853b0f92 0x223c43f8b969763) (w 0x3ac5d68895112e 0x258c29d86070876 0x2ec432187fd1366 0x9b4113822d0452)) (q (w 0x230c5b6887c972f 0x23bc106487d917e 0x2eac1d1839f074a 0x8362618b9710fa) (w 0x10ec22083591545 0x384518487d9726 0x2e4c21b843b06b2 0x1bd44d98baf16fe))) (q (q (w 0x219a477c8050ffa 0x2e4c0fd88ef041e 0x4bc304860b0522 0x1bd45d389b312c6) (w 0x83e32188050ffa 0x22dc31983051731 0x6dc45888bf1186 0x1e2e182878a91df)) (q (w 0x83426484d3041d 0x1aac26188ef0a22 0x2932106cb610d62 0x83e32188050dea) (w 0x190c09786f51009 0x1444107820c91df 0x10ec0fb86ce841b 0xc7c556420f825a))))) (q (q (q (q (w 0x9e4105822d0452 0x144653f87570e5e 0x1caa367cb87041d 0xa4413c831f0ea6) (w 0xaec10182b90452 0x83c367812503c6 0x2de45c98a7f0a22 0x1c7437a87490362)) (q (w 0x1824396853a841f 0x4bc5d38a7f03f6 0x225a13cc6f50e92 0x140444a40a18142) (w 0x1ff44b182788a23 0x1cc2367c643100a 0x18243028633060a 0x14444ae472b8c16))) (q (q (w 0x26cc10786ce8a23 0x20143fe89630d56 0xad2367c6b10c86 0xdd40a3472d8626) (w 0x21fc5cd41478af2 0x26fc194858b1122 0xc7a397c63316b2 0x17042fe473185a6)) (q (w 0x28c629485388ea7 0x83c28a8a4d0d9d 0x1bd44d989630f66 0x190c40287fd1006) (w 0xe74203420f8d56 0x18c13c44078742 0x1ecc13cc12f0a2a 0x1ff440186f512c6)))) (q (q (q (w 0x83c0d38643100a 0x8365b086b1041a 0x83e1e183c90a7d 0x1a0229fc5a71311) (w 0x18cc18282af0c4a 0x14e41828a048d9f 0x2e9439487dc949b 0x26744a74aad8b06)) (q (w 0x144c1064b6d9296 0xf261e4853896f3 0x2e1e24a849d074d 0x14445cbc5c10d39) (w 0x2e664aa895d127e 0x2e6434e85b5167d 0x257444a85110652 0x7ee0fd88ee9733))) (q (q (w 0x4ac30484350a79 0x1ff44b186f5174e 0x2de40fd8643100a 0x267446141fb841a) (w 0x2674481420d917e 0xdd42aa48ef91fe 0x2e6e2e0857916f3 0x15e41ba841f0725)) (q (w 0x2e9e4ab89411076 0xd3a4cbc583132d 0x169c0ed4bab8076 0x2ece5b28130975b) (w 0x80a5dac6ab1269 0x543d040218042 0x13dc5dbc00f0032 0x25843c88b1d07fa))))))) (q (q (q (q (q (q (w 0x18f44df85a50b4e 0x24cc49a8633060a 0x24b445586b10d56 0x7ec5ddc92f1773) (w 0x18410341fb96c2 0x7cc15c4bbd83a6 0x107c2bc8392977f 0x255441c893f1716)) (q (w 0x4c454982069717 0xc144608ac49783 0x18f42e0855c958b 0xd3452688fe9787) (w 0x9941124a4d868e 0x190a5e2c0c5067e 0x1eaa5e3c71b1002 0xa5414b82250146))) (q (q (w 0x4aa051c94d1182 0x28c1578bc981ba 0x2cdc06280c70106 0x20e420f828500de) (w 0x16c3c5895510f2 0x295c36740a380c6 0x1c740518bc90d9f 0x1e2c32188050dea)) (q (w 0x295c355887a94af 0x1bd43c580a3131e 0x295e32188050e3a 0x53a59bcb471711) (w 0x134c0c8819505a2 0x3140498b37112a 0x1de420f828500de 0x25544a588791072)))) (q (q (q (w 0x16c0318a570c66 0x1c37b86bf0e0e 0x2ebc38e8b45169a 0x190c40286f516fe) (w 0x1bd44b18a4d025e 0x125432188050ffa 0x2d8424f849d0942 0x2c7a049c49303f6)) (q (w 0x6c44aa8839050a 0x24e2898092829f 0x1b220c8c1c11755 0x2f121e0c3bf0782) (w 0x19a42d3841f050a 0x20ec4ab88c512a2 0x28c4c786810d06 0x28e031805b0f16))) (q (q (w 0x2e2c364c3050e5d 0x134c1f68b3f174e 0x3ac220887d06ae 0x1c744d98a0d0146) (w 0x83440287fd0ff6 0x17c02d8baf16da 0x1cbe32184c300c6 0x15145d389991715)) (q (w 0x181c1f283e106ae 0x3ac21d887d0882 0x28343d980a30a2a 0x1fec401871d1366) (w 0x2db410688050ffa 0x18c02f805b175e 0x28e097872f0c86 0x83637988030c85))))) (q (q (q (q (w 0x20c4b040a38146 0x1e2c43c80c7067e 0x26b21f0c94d1182 0xf964ae88950a22) (w 0x20e420f828507c1 0x4ac02d806301d6 0x257410683e1825e 0x1aac051863312aa)) (q (w 0x24c0fd8b610d62 0x20ec14289568127 0x263c050c0a10147 0x1aac3c5814f0c66) (w 0x6c40d381ad0d62 0xada049cb610126 0x2c742c983130e56 0x53e182863d137e))) (q (q (w 0x138e10084e30571 0x1ef41a885791785 0x3c00a80190f72 0x13f42c583d70776) (w 0x2002395c483137e 0x2666321872f8fa2 0x26b6319830d1729 0x2212526c3d7137d)) (q (w 0xf5c00780150032 0x120c27e85010b16 0xc1431986c9137e 0x25541f0895c8d93) (w 0x18cc395814e87c3 0x107c0378362829f 0x28c41d8ba7096e 0x7940a7895710f6)))) (q (q (q (w 0xf8431984e303be 0x3ac02d80630f16 0x1c74095812f01ba 0x20143fe87490dea) (w 0x2d8435886ab0c86 0x8920a7c09303f6 0x1b2405041fb920a 0x190c3fd8a0d1732)) (q (w 0x6b40498b610d62 0x1aac0a781b1034e 0x28600c83508127 0xca45968281067d) (w 0xf863b68778829f 0x24e5b080931775 0x14fe19f853f0bfd 0x24c2b98bb91615))) (q (q (w 0x21a4187899a8127 0x1b2624f84a1122a 0x1704395cb3f1215 0x266e2b98a2f0b6a) (w 0x1caa364c4930d91 0x266c34e863b0b6a 0x543dd472b8ae6 0x266e4878019001e)) (q (w 0x1ecc39584c304f1 0x200c37a8963141a 0x190c40287fd0ff6 0x26b44b086c90ae6) (w 0x245448788a31222 0x15cc4cc872a84f3 0x243c45189ad12c2 0x4ac06e84e28d93)))))) (q (q (q (q (q (w 0x7943a486f50e3a 0x18ec321890b100a 0x120c4cd85c70d32 0x25841eb82790d92) (w 0x267433289ad137e 0x1ac448a8633060a 0x15cc451890f1222 0x1aac48b42799212)) (q (w 0x24c5b0827909c7 0xa1458684e284f3 0x21a4443882b0606 0x9e40d681a70362) (w 0x24e5b080931222 0x170423086270aa9 0x1a8213cc57906ea 0x9e42aa81eb0c42))) (q (q (w 0xdd431f85c11786 0x138e213843684f3 0x2cb20fdc2fd03f5 0x1f3410246c992c2) (w 0x9f44b08b188e57 0x9f419f47b38502 0xadc53f8b3894af 0x9e62bc82789633)) (q (w 0x171c33583bd100d 0xc6434e869b13aa 0x251c45d8313062a 0x23e42fd4b1f91f6) (w 0x1d143e88b3f0b6a 0x134c58f82bb166f 0x107c58688930992 0x89c02d8063106e)))) (q (q (q (w 0x130c36482810602 0x7944a988bd1292 0x1c745d982029673 0x189459f87d50dea) (w 0x1a7434d85b50c22 0x18f436483010652 0x24f40f288bd1292 0x244c261895b04f2)) (q (w 0x2a1654282ba9713 0x224c26484d3163e 0x1b241138b391712 0x79445e89490c7a) (w 0x130c4ad8279127a 0x24f42b3891312a6 0x254c489895b04f2 0x199c40344c98986))) (q (q (w 0x26242d380870cfe 0x22f44ac8985067e 0x1a9c043c2851292 0x31405380a91466) (w 0x20dc142841f018e 0x252445e805b00c6 0x102c20044d392a6 0x201c2e580b106e2)) (q (w 0x169c3348667044a 0x22f434186810b4a 0x2c645a740b19292 0x258c4b6871b0576) (w 0x2d4437686eb0de2 0x23ec4a388bb074e 0x25b45b484368b97 0x4bc37686eb1366))))) (q (q (q (q (w 0x134434685cb06b2 0xc140588493098e 0x254c26184d51126 0xaec3488b3e8163) (w 0x1a36142833e8b97 0x1a9c4ac89850161 0x2a8a058c4c91226 0x149c05d877b00f2)) (q (w 0x78c159855b013e 0x9cc0e681ff03be 0xc5c347831b0e4e 0x1c9c03c80268177) (w 0x7840f186bf0522 0x2ec15d8b55056e 0x14fa013c71b0dbe 0x9a03cc285083e))) (q (q (w 0x1bb437586f112da 0xe9c39086db16a2 0x251c45d87790dca 0x9e1ba863f11f6) (w 0x1574200804f0ffd 0x201c20585c30bfa 0xd6455a88771472 0x1e441b8027077a)) (q (w 0xdd43538959060a 0x15842b3893d0c7e 0x135444984d30162 0x130c26484d1098e) (w 0x244c4988949117a 0x9e5b0809312a6 0x159c59f83eb0a91 0x2892058c1e50a52)))) (q (q (q (w 0xaec14882930632 0x107c59b80bb8572 0x18402f8063106e 0x23ec4a388bb00b6) (w 0x7942b38281044e 0x254c45e89490d92 0x1a6c30882ae83ff 0xa2418980dd0392)) (q (w 0xae415d81270406 0xace3a486f50e3a 0x16d434e83131509 0x7fc15987d5167e) (w 0x252431e86c90602 0x24f40f28567117a 0xa045af895304f2 0x252445e86c90602))) (q (q (w 0x298a0ffc9530c7a 0x14ea159c5790b82 0x2ec0e68201045a 0x1f3c3a4871d12c6) (w 0x120430640bb8faa 0x10bc32e84970296 0x1af437289590526 0xdb42fd876b0b4a)) (q (w 0x2cfc2a480b10b6a 0x23ec4a388bb0176 0x159c0f28529077a 0xa14159893d0297) (w 0x18402f8063106e 0x1ecc15943eb882a 0xda4021442f8b82 0x9b40e9814b013a))))))))) (q (q (q (q (q (q (q (q (w 0x1f4c38e82050406 0x10e0f280b10faa 0xc642df81cd14dd 0xaec59f82030522) (w 0x25b4506871b0572 0x10c0f286eb0de2 0x10bc49e812f0ace 0x224c403841507d6)) (q (w 0x7fc27b850109fa 0x22ec45e895b0c7a 0x244c4988949128e 0x9c5b0809312a6) (w 0xe401d82ae8087 0x16941128363052a 0x17fc1c985c50b4e 0xee2bc83750bfa))) (q (q (w 0x89440380ab0189 0x169c2d286690cce 0x22f424986830d02 0xdb204ec2851292) (w 0x2d4405885490ee6 0x1edc3d786f5141a 0x1522055c1e50a52 0x1e0c1b683c10f9e)) (q (w 0x1e1c20387730a52 0x224c04380c68297 0x22ec1ef80b10176 0xc1414288fb128e) (w 0x21e0f2852912b2 0x38437689b310f9 0x21c0a586c716a2 0x79404e80ab0a2a)))) (q (q (q (w 0x2614182803b127a 0x22ec45e86a712b2 0x24c447d8949128e 0x16c0218913004e) (w 0x107c142805f00c2 0x24c4a98063106e 0xd4063403b96c2 0xe4c2ff83d506c6)) (q (w 0x15842b3893d06ea 0x20dc142841f0076 0x254c498805b00c6 0xd65b080931226) (w 0x1aea01dc49f12b1 0x892043c12f12de 0x19a42ad855504c6 0x1a0c34085a70c42))) (q (q (w 0x2ae1898b6a813b 0xa5443b82e101d6 0x201c11284af090e 0x169433c85c30b8a) (w 0x22f42ff85fd0b4e 0x2ee24983051292 0x19a42ae85e90cfd 0x9f4102822503be)) (q (w 0x14520a5c26d0502 0x1ec405d81ff8806 0x1bc4377871b0296 0xdd404e8493025e) (w 0x252445e863f0af2 0x1a2c15d414b860a 0x1bac4b68a0d167e 0x24f41b4c1e5025e))))) (q (q (q (q (w 0x1a9c4ac89850296 0x29520a5c9531226 0x201c2ae8401009e 0x19fc24385a50bd2) (w 0xcd4334829505c2 0xa0413e81fb044a 0x1ec428a84030176 0x274249812f0dde)) (q (w 0x1a9c4ac8985060a 0x159c49e863f06ea 0x22f401a814b0ac2 0x254c48989311292) (w 0x10c0138b610126 0x13e1ba8396804f 0x1054403414b8af2 0x77c04341fb8816))) (q (q (w 0x17a45ba855d1126 0x894334867f0b4a 0x7ec05d828104fa 0x2614182809d0906) (w 0x15e41ba86a712b2 0x21e4a488bd0c7e 0x21c49e856706d1 0x254c0138931006a)) (q (w 0x10c049891316c2 0xa1420f8b8e804f 0x21dc4498837168e 0x9c0d681a70362) (w 0x2d84049891312a6 0xbf42d3867e804f 0x2ebc35f4035844a 0x155a021cb7f169a)))) (q (q (q (w 0x15dc2e086970c42 0x1a5c3108554810f 0x21c2e083110127 0x1d243ea40878aee) (w 0xcb61968b2c8177 0x2df21b4c6c10e2d 0x220a1e0c9510032 0x15221f5c9030a02)) (q (w 0x159c29481e50e56 0x101e549812e8803 0x3ac5b54481840a 0x2a5c1338a32892f) (w 0x89212ccaf304b2 0x2542263c28104fa 0xaa2264c5910d2e 0x1322268c1c50382))) (q (q (w 0x1a9c49944c98b1a 0x14fe36986ea89a7 0x258233cc49f127d 0x189415646c1935a) (w 0x1e0e14283428dbf 0x1e1e4a282591069 0x2861b883770141 0x251400c80150f71)) (q (w 0xf2c1b183948f63 0x15541318a548f6f 0x9dc20042638ab6 0x14b62c7852c8803) (w 0xbe1cb802f071d 0xaaa4b7c363071d 0x99c2e949019202 0x28965ac8a2f04cf)))))) (q (q (q (q (q (w 0x2b7a51ccb71137d 0x2ec15d4a6f85c6 0x2ad621983529527 0x194256fc3630721) (w 0x18e43188af38582 0x294a58cc02708d2 0x172434c4b1f8b8e 0x2ce631a864c966f)) (q (w 0x273a5a3c365072d 0xb04318864f0d4e 0x9644154b4f804e 0x9c2be8b4e96a3) (w 0x24045d682a8969f 0x2d7e30c861f0cfe 0xc145af857d0c9d 0x2c643188b4f122a))) (q (q (w 0x221a5a7c0270582 0x2d460d381b116a2 0x2d8658c8b4f14a1 0x2d46451890f16a1) (w 0xa9c18980dd16d5 0x16c43f682410676 0x124c33289bf1472 0x2da61608631060a)) (q (w 0x2da45b8c6ad122d 0x24541828b51006e 0xb045a7891116c2 0x9e01386311632) (w 0xdb2054c0a9100d 0x7a415c4b4f8082 0x2d8627b845696a3 0x2da62e085790aa9)))) (q (q (q (w 0x11025bec63d1735 0x155a5bfc35d01de 0x18d43448555089e 0x2e2606a8168889f) (w 0x2e2e31c846d0ca1 0x12f626083ad0979 0x30c06280290121 0x2e3e20485228983)) (q (w 0x5f40484b9589e6 0x31411c803107b2 0xfe41c040318182 0x1c4083814082fb) (w 0x25841808ac28473 0xac631982b09587 0x1eca5ccc4930a3d 0x26ea5cdc63b0b82))) (q (q (w 0x27a25d3c467022e 0x17a44df49e98092 0x1e442e48b250676 0xcf4192867e8677) (w 0x174a192ca650616 0x1a7c34b83fb0a9e 0x153e30a861108ae 0x117234fc06b06a5)) (q (w 0x45409f4bab8712 0x2ebe12f8286975b 0x2ece51a89610679 0x5025afcb5f1595) (w 0xd7a5dcc13d008e 0x76a5ddc6b90ec2 0x2bfa11ec2ad047a 0xca419e4bc581ee))))) (q (q (q (q (w 0x155418885569793 0xcee360833a9797 0x2e0a5e6cb350685 0x97c17b4b838a52) (w 0x2994194833d0d3a 0x2f4631a8b1c979f 0x5d2567c469159d 0x106c2ff41758286)) (q (w 0x14a42b1853a97a7 0x2f5e20d852297ab 0x11f421d4bd988c6 0x6f415a447d88f6) (w 0xb6c3ca4bdb8376 0x4ba5eec343067a 0x220c5efc063034a 0x131c1428153104e))) (q (q (w 0x1fea413c8f1113a 0x11a422d4be192da 0x18e4245848d01aa 0x2f9628f88e297c7) (w 0x1e4c37a812b035a 0x3a41a3834b087a 0x116c08f815510ca 0xb144238be308d2)) (q (w 0x18e4243848b091a 0x2f8e16088c6891b 0x2a1c095448d891a 0x121c245851e950f) (w 0x195c2be854e97cf 0x240a2a7c639142a 0x23fc2a78be98d4e 0x11a45f388e31372)))) (q (q (q (w 0x123624686390916 0x231a2a7c49f1725 0xb045f5c2e312ca 0x2fbe074812a97db) (w 0x147a5f8c0f10879 0x122c2438bf388de 0x3ac250844097eb 0x1a044f28bea97ef)) (q (w 0x2fdc47f88650c5e 0x1e5c36889b30a9e 0x2fd447184490f3a 0x123c1a3834b0692) (w 0x208a5f5c8df090e 0x18bc23a864d0afa 0x2fd61d6848f090e 0x11225fcc78f0a9d))) (q (q (w 0x153c3c48bfb92d2 0xd2c1a48bf511fe 0x12345f5884711be 0x211c23988e317eb) (w 0x2f925f5c48d17d6 0x121c2458beb17ea 0xd2c1a4844897cb 0xd2c075843c97d7)) (q (w 0x4243cd4bf5868e 0xc744bf88c70582 0x5540ac8883068a 0x1d244d98bf510ca) (w 0x1e6e5f5879d0f2e 0x147a5fac4a71725 0x27244324bfd88e6 0x1a044ed830b118e))))))) (q (q (q (q (q (q (w 0x1e5c4d9854f11fe 0x211c5fe88e3146e 0x187c31a89030f36 0x123446f8be50c1e) (w 0x122c247834b0692 0x27cc150448d890e 0x2f9607b8a410f37 0xc9c5ffc5c90d39)) (q (w 0x1ad4600c90311ee 0x2f944324c038d56 0xa2c1a582e30616 0x23fc243848f0d02) (w 0x2f944ed88c697cb 0x2f9647f8487091e 0x23dc602c5a70d91 0x1aac35a86831206))) (q (q (w 0x1e4c36882a105c6 0xd2c478889d087a 0x300c1124c07868e 0xd14044889d11e2) (w 0x5640ad830b030e 0x301c06e80f710ca 0x183c31988c70516 0x121c24588ff17ca)) (q (w 0x11c428f4be58d62 0x23ec5f288e3180f 0x2f962458487091a 0x1a8c3578c010449) (w 0xd140c388ff0112 0x5640ad830313ca 0x10f406e80eb10ca 0xd2c478889d0f12)))) (q (q (q (w 0x121c245848f068e 0x22431e86c882b7 0x1abc0c3890311ee 0xd1447f81090d46) (w 0x22740ac830313ca 0x121c245848f11e2 0x220c0d08b6a8113 0x18f434d83130652)) (q (w 0x3ac35184a71206 0x5644ee88fe82b3 0x122c247808910ca 0x25a45f588df090e) (w 0x1fec321408982b6 0x118c28d415992d2 0x15bc47b815b8836 0x2fac32188df11ce))) (q (q (w 0x1e244d989690ffa 0xd1c1a580f1087a 0x302622488de9803 0x231c243848b1801) (w 0x23ec5f288470112 0x183c6024089891a 0x23dc59286810d06 0x1ad4601890311fe)) (q (w 0x22447186ab0d62 0x122c24788f1113a 0x22624688fb090e 0x1552246c4210a41) (w 0x15cc29e4be586e6 0x18ec2e086969807 0x3c0458180980b 0x22e478834502c6))))) (q (q (q (q (w 0x1a720c0c63f16f1 0x26445c94b7989e2 0x13b42914c0b97d6 0xd12606cc0b11be) (w 0x103c607c019001e 0x304e47883cd1823 0xcf260ac1d111cd 0x2f741534c17857e)) (q (w 0x237a60cc2bf17bb 0x18fc22e4c1b9816 0xd1c0e88c02983b 0x15cc4734c03869a) (w 0x30861858682983f 0x11ac611cbeb11bd 0x502612c7fb12d2 0x4f406a834500e2))) (q (q (w 0x26de31f89b6984f 0x30a61a6834915c1 0x231c615cc0311cd 0x258c61382bf185b) (w 0x26cc5a987fd184a 0x2d4e1a3834b0ffa 0x2d4c60fcc1f0c85 0x304620b8c1096a7)) (q (w 0x23be35886ab11dd 0x15cc612c1590891 0x286c47188e7004e 0x189414a829702ce) (w 0x211c1a58349055e 0xc14319808916a6 0x30be3fe8642984f 0xd1c2b9853d12c6)))) (q (q (q (w 0x309c47381c9069a 0x106c5cd8752984f 0x1fec5068c289863 0x30ce47385650c86) (w 0x238c48185791861 0x1abc35886a311ee 0x23c444e8c3311d6 0x13d434e4c3191fe)) (q (w 0x309e6138c309867 0x26cc60fc7fd183d 0xd2c61380dd087a 0xbc4b74c27868e) (w 0x1e3c3e48c0292df 0xd2c47380f1087a 0x231c5a98847068e 0x203c3ce4b53984e))) (q (q (w 0x309e2bd88ea9807 0x30c61a683471421 0x10dc3c787c911ce 0x30d62b083470696) (w 0x1fc261bc5510f95 0x30e61a6834b0cb2 0x40c0c380290275 0xb040848bdc8053)) (q (w 0x24023f1c30b0fc6 0x30d43274c3b8582 0xb6c0b483250c32 0x23c444e8493067a) (w 0x279a192c30b0c5e 0x5a4532833d04b6 0x227419286810cd2 0xc96185862f11e2)))))) (q (q (q (q (q (w 0x3c461c87890879 0x30d614583470696 0x1e4c3688c1514ed 0xb1442380f1087a) (w 0x30ec463828b064a 0xd2c478830b0fc6 0xd143178089068e 0x148a192cb5311f6)) (q (w 0x305415147e38822 0x3dc21f87930da2 0x124c43283470696 0x1b443e54c158516) (w 0x4aa61ec2a31873 0x30544634c3f92f2 0xb6416f8c3b0d02 0xd14192816705ba))) (q (q (w 0x2d4c47d862f0112 0x116c1fc845c864b 0x6841a38a86982b 0xb1419e4a8781d6) (w 0x220c4328a87108e 0x124c16d815d02ae 0xb14239813c82af 0xd0c12d8a0a82bb)) (q (w 0x282e478889d067a 0x2a043cb4a87858a 0x124c1a380e917d6 0x69c0788a949503) (w 0x54425a888311c6 0x2a061a48a8110ca 0x237c31c84691829 0x282c16088c71502)))) (q (q (q (w 0x640ab8a87108e 0x23c4340867f07ae 0x55e06a80d90c5e 0x2ce2505c2c30555) (w 0x1ccc1504a818afa 0x30fc2264a878fe2 0x211c46381ad01d2 0xd2c1a482c50582)) (q (w 0xaac4e488c6987f 0x18bc1a484cd187e 0x30fe16082aa9393 0x57461acc35108d) (w 0x199448189c911c6 0x27263178c3f118e 0x30d24ddc4651375 0x310630c89b9058a))) (q (q (w 0x237c620846d1869 0x231c06a88651392 0x18bc06880d7187e 0x30d61628b8a9393) (w 0x25fc620c77b0e81 0xc74145834d0696 0x231c4e481511106 0x19643328903187e)) (q (w 0x35c068862f02ae 0xb1423a813c81af 0x272631b864c82af 0xd2c07b8aed0541) (w 0x3440ab4aed868e 0x284c3cb415781aa 0x310e074834717d6 0x26ec47184a115d9))))) (q (q (q (q (w 0xa2c62188df0c72 0xc144328165118e 0xb640ab88470616 0x36406a80d705c6) (w 0x2d4c47d8089064a 0x36614587f081af 0x23fc2348b7317d1 0x55e5a988fb01ae)) (q (w 0x238a0b2c6311875 0xa2c463415782ae 0xb6c34d43258ef6 0xb6c19481689377) (w 0x188c31c84fd0d36 0x2240ab8be90866 0x23fc4718b5311f6 0x23fa0abc8df01ae))) (q (q (w 0x1acc47b4be98d4e 0x26ee16f89ba9877 0x310e47385671851 0x23fc61d808711d6) (w 0x237c5f489030c72 0x238c2a78789141a 0xb1409e4c3b91fe 0x311e423846d188b)) (q (w 0xcfa624c0d1034e 0x64c189834117da 0x23dc2638c470286 0x2e240688c490d66) (w 0x1c1c478889d02d2 0x220c2a787930da2 0x15360f2854c97db 0x1acc47b85c111d6)))) (q (q (q (w 0xb7c16d86990b6a 0xd341a4850717da 0x153c3c48a0d0c72 0xb7e26188ff11c6) (w 0xb7c0c48be907d5 0xb7e46f88e31876 0xb7a1f5c6311415 0x2d4c47d808902ae)) (q (w 0x15c45c2415781ae 0x2faa505c8e705bf 0x2fa62a7878912d2 0x238c0ab8bed91fe) (w 0x23c4608415781ae 0x2e240688c449823 0x3a61dc47302d2 0x23c40a88345172a))) (q (q (w 0x147c622c3cd097e 0x11cc4dd8c3b142e 0x22c20980189877 0x10dc06e84930a4a) (w 0x2fac3cb89b3087a 0x13d427884ed11be 0xd1c1a588f11876 0x3540ae408b88e6)) (q (w 0x1d0415b4c3b81a2 0xfac463828b0ef6 0x5a408182dd05b2 0xd341a58c3b068a) (w 0xb76441831d0cb6 0xb7616e8c3b02c5 0xb140688aef0689 0x11cc16e819902ba)))))))) (q (q (q (q (q (q (q (w 0x147c622852281a3 0x240c06882dd08e6 0x2faa045c8ff0116 0x16dc2a287d30f8a) (w 0x148c60988f702bb 0x11cc1a6834917fa 0x240c46f88eb01a2 0x22c31a86390c6e)) (q (w 0x1584553408b91fe 0x3643e1408b8116 0x18c4068cb85118e 0x22a06cc34d0696) (w 0x35c5a988fb0112 0xa2c3bd408b82ae 0x1f3c16083248333 0x30a432d834d0696))) (q (q (w 0x1e643e88c2885bb 0x195c23288df088a 0xd2c1a4857d05ba 0x1f0c61842dd8986) (w 0x231c473828b0fe2 0x15dc237864d0c62 0xd2c16e88eb0c6e 0x148216ec65b069a)) (q (w 0xfae5c983258926 0x237c22487971366 0x2bbe1a5834908ca 0x304e31b85770c99) (w 0x304416e8aef0a45 0x1e5c4b18b8485bb 0xd2423288df0892 0x5744754aef8696)))) (q (q (q (w 0x19444eb863711be 0x196c06c834d0692 0x34206ccaef11fe 0x196c1a6834b0582) (w 0x23dc06c80d191fe 0x23fc044815705ba 0x3665a988fb01ae 0x195a0aec4651811)) (q (w 0x2bbe2b082dd88de 0x572604c57111cd 0x11320aec34b0692 0x25fa61dc34b0692) (w 0x13bc4418c45863a 0x1f143a48c3b11be 0xd2c145860d0efa 0x311e261865b069a))) (q (q (w 0x311c46382c11655 0x1832624cc0911ee 0x196c1a6834b0516 0x231c1608aee8c1b) (w 0x148a306c7c50c1a 0x302447b4aef9822 0x18340ae8aef1813 0x23ec04480d91892)) (q (w 0x55c06b88ff16a6 0x1a6c0cb811e8113 0x3664c184ed01aa 0x237c0aec99f17d5) (w 0x184430a80f101b2 0x211c1a3834b0c9a 0x22448186350116 0x3665a988fb02ae))))) (q (q (q (q (w 0x237c5f580f1133d 0x65e1a3834b08ca 0x183661881d11879 0x3642b080f111ce) (w 0x211c463828b032e 0x2d4c47d81570116 0x2e142be88f68117 0x23ac61487cf12c6)) (q (w 0x193206cc5610af6 0x18d406c819788de 0x224481808b0c62 0x2d4c47d80d702ae) (w 0x115c02a845a8113 0x238c58c88468117 0x35e221846508da 0x231c14580f10c19))) (q (q (w 0x239c23680d7108e 0x4741be845881af 0x12d42588163002a 0xb144dc41578022) (w 0xae41458be286fb 0x11a40f286391372 0x158461487d50e92 0x267e06c857b11d6)) (q (w 0x1932577c4690c99 0x1c143a34b198c2a 0x1854025845c96a7 0x11b41628653027e) (w 0x1832608c6390232 0x183647380f10ace 0x195c16088c70516 0x224608884708d2)))) (q (q (q (w 0x18e45774c11933e 0x5261ec62f15df 0x117422c83f50862 0x18e423483970796) (w 0x23c4624c04900a6 0x11943264c4b86fe 0x1a9c4714c4d8c72 0x2f0c3098903189a)) (q (w 0x23fc6048c4b0ab6 0x2f0e1bf8639187a 0x184c31c80d70c99 0x35c58c845c9813) (w 0x2f0c604855b00a6 0x267c60888eb06fe 0x117206bc6390112 0x26442a7499f80a6))) (q (q (w 0xd2431788ff14be 0x297e2498b928a9f 0x193430989e90f6d 0x18dc004857b06f2) (w 0x2fc258cc08913d3 0x2f8c5e1c3470696 0x18dc2bd8a4497e3 0x26cc5e14a458c62)) (q (w 0x11d442384490f2e 0xd2c1a48a45118e 0x2c6606b8b1911be 0x122c1fa84170029) (w 0x1a6a604c51f0a4a 0x18d4608c69704ce 0x312e3188c3e987b 0x2c4a2a6c5b70a99)))))) (q (q (q (q (q (w 0x2c4e16083051656 0x11243cc87d11885 0x35c46f834b0692 0x89206bcb1911d6) (w 0x23c444e8989015a 0x19a42478166815b 0x124c4778c2c9633 0x307c4d989631726)) (q (w 0x27b631189ec91df 0x307e06b88ef11f5 0xac2616c5e9067d 0x3ac0ae4c43857e) (w 0x572626c3470696 0x30620aec3470696 0x37407b88c7060a 0x313442388f102ba))) (q (q (w 0x15d4321415d90ca 0x239c2b985389833 0x1a0c2c9834d068e 0x1e5c4b184b50616) (w 0xd2c1a4815d0892 0x307c47180d711f6 0x11841e78b9c82bb 0x5a4277811d0a42)) (q (w 0x18643118669091e 0xf6c00a4b9d8022 0x30040c3848b09d6 0x2e7450d88c7021a) (w 0x23c425a830b0d06 0x43642380090022 0x2e7624584ef02c5 0xcfc1e785f30b61)))) (q (q (q (w 0xb6416d85210d06 0x231a2f9c167042e 0x300634086331802 0x4740af80ad0612) (w 0x58416c8c00815b 0x2e7458c85f3015a 0x2bc0cf40ad8022 0x59c00a811d05b6)) (q (w 0x2b424384b102c6 0x44478810d173a 0x35c47d8089108e 0x57446f8c1f11c6) (w 0x64c5a982b6815b 0x4365818682815f 0x5a400a84b505b2 0x122c27784eb173a))) (q (q (w 0x586233801111e2 0x119c47881570a3d 0x2b423381611432 0x238c044815d11be) (w 0x13bc4e040ad983e 0x57614582a082af 0x149428f84131029 0x3034204801482c3)) (q (w 0x2f9c0b084930966 0x240a0b0c47111e2 0x43a0b0c1610d46 0x64e09f813b057e) (w 0x129c0c981191835 0x1ac238816110ca 0x209a0b0c0090022 0xcfc47b879d0dea))))) (q (q (q (q (w 0xd2c1a486af0892 0x14720c9c2db05b2 0x5ec58642db8826 0x23dc4818c09098e) (w 0x23c444e86af0d46 0x17bc19f417b82a6 0xca434e82d90a46 0x23dc481816709ea)) (q (w 0x5ec35786a317ce 0x2f9c0b1417b8022 0x13b431e89ba85b3 0x64c46f86a31206) (w 0xb645f3819382d2 0x584423801102f6 0x307c47180ad11fe 0x5ee06b88fb0112))) (q (q (w 0x64e245819302c5 0x23dc16cc41b0a41 0x237c60586af0926 0x23fc423819308c6) (w 0x13d41f5419391f6 0x23dc48189b30836 0x112435786a30f2e 0x5ec0c9846311be)) (q (w 0x238c05688ff02c2 0x4406b88fb183e 0x2261a583490112 0x231c056c3030305) (w 0x297c21e8bc301ba 0x31343cb88651366 0xd2423188df0892 0x35e04483470696)))) (q (q (q (w 0x21920b0c4f50a41 0x37407588c7015a 0x2e4c21e8bc30926 0x211a056c3470696) (w 0x2b206bc0d708e2 0x2243fe80ad9366 0x64e2b9864282f7 0x2e4a06bc0d71395)) (q (w 0x303a1f5c7fd1366 0xfac0c9451d802a 0x35e06b849311ce 0x17ea1f5c8f10a39) (w 0xd2c424451d84b6 0x23dc2b780dd068e 0x23fa2f9c8e701ae 0x23dc44e86af1886))) (q (q (w 0x190a2f9c5f301ae 0x15bc2f9884702f6 0x5ee06b88f711ce 0x30aa2f9c9b3185d) (w 0x37421e878f0f92 0x209e46383470696 0x212627284eb07d5 0xc2c4ddc6af11fd)) (q (w 0x5ec41380890306 0x26ea413c0d711ee 0x35c47b8827096a 0x26cc3fe8c18904f) (w 0xd1c1a580f7087a 0x26ec41388649377 0x5ec46380d711ee 0x139c335849081af))))))) (q (q (q (q (q (q (w 0xfd41fb869c82f7 0x13cc27483ea904f 0x27061778aec9377 0x12cc47f8a1990ca) (w 0xe4252fc4930962 0xdd42ae4aed80e2 0xa2c4e04b198c7e 0x26445fa49c191fe)) (q (w 0xb0c4eb88df088a 0x21944e088c70c62 0x124c25884b311fe 0x148c261834b0692) (w 0x12c429244458a4a 0x30ec05687969323 0x311c48184ed11be 0x146c47f80890986))) (q (q (w 0x211c145899114be 0x2b606b88fb088a 0x2fac46f82c113ad 0x3ac21f878912d2) (w 0x149424984b310ca 0x111442383470696 0x23ec05688c70c62 0x30a461340ad81ae)) (q (w 0x283406b88fb088b 0x153447549918ac2 0xd2431a86371206 0x158c614454d869a) (w 0x12b450c49c1941a 0xfac0bd8a198926 0x1fc20bdc44f0b9a 0x23ac0bd89030cb6)))) (q (q (q (w 0x23fc473828b1382 0x1854318862f118e 0x26442a6864d0c26 0x2241a6834b141a) (w 0x5ee05680d711f6 0x18dc326862f1415 0x239a4c8c0d711f6 0x27063178b850ac6)) (q (w 0x23ac4e0854d0c99 0x23ec0bd87c31322 0x79415c4a0b81ae 0x282c3ea874914bf) (w 0x1f0c4c888eb0516 0x23ec32b8be302f6 0x1d2415c499181ae 0x79461487d51417))) (q (q (w 0x285416088c70516 0x26442b087c31382 0x240c06b88fb02f6 0x2e161458a5e96a7) (w 0x15143ea8b938e92 0x26442b08b530b6e 0x23ec5f1834d0692 0x26ec2914b9d81ae)) (q (w 0xd240f282bd1106 0x1f445ce89d711be 0x27045a985b70a8a 0x35c47d834d0692) (w 0x15840bd87c3015a 0x23ec4c88c271322 0x28b44bf417b81ae 0xaf64818883063a))))) (q (q (q (q (w 0xd2c1a484e709d2 0x13c415e49918986 0xd244c883eb09e6 0x212446f84c30696) (w 0x23ec056852317c6 0x5ec47b8b2b01ae 0x22a056c0d711f6 0x364326417b8862)) (q (w 0xaf633880d711f6 0x3424ddc40907d5 0x36447b86570ad6 0x18dc48188eb0836) (w 0x2b406b88fb0c6a 0xa2c50c40d18ce2 0x18543188491118e 0x26ec06882bd0c22))) (q (q (w 0x2b406b88fb0112 0x147c25589ba8113 0x22604488ff015a 0x15f429c85d911ed) (w 0x18dc32688e70ac2 0x79430288eb0d26 0x258c40b82bb056e 0x1e743cb87c50e92)) (q (w 0x220c318831d089a 0x139c27488c71206 0xfd446f83eb1322 0xd2404484c31092) (w 0x23ec1a683470696 0x2b420980ad01ae 0x22606b88fb08de 0x2b62b087d10889)))) (q (q (q (w 0xb0c4238beb004d 0x1942068c08911c6 0x2d7a06bc63908d2 0x308a06cc651060a) (w 0x30c446380d101ae 0x239c61487cf12c6 0x1e642b0857b11d6 0x153432740ad815a)) (q (w 0x1e644d987d117e2 0x2aac4238beb0f2e 0x2bbc46f40d1815a 0xb7a056c0ad01a2) (w 0x2b431788e70f92 0x238c31788ff17f2 0x26da056c0ad0112 0x31242ad40d18866))) (q (q (w 0x15ec1ba863904c6 0x18c41608652857b 0x18e405688f70afa 0x183447542df88d2) (w 0x195c1628847057a 0x15f4478864d0c26 0x11a431c80ad11ee 0xb7e16f88c70516)) (q (w 0x237c0448be911c5 0x2fc432743eb85be 0x2b447b857d0c5e 0x237c5f587971366) (w 0x18d45f6844585be 0xb7c46f808911c6 0x124c06e84388923 0x21944ed8303187e)))))) (q (q (q (w 0x187c5e18bf7118e 0xfac47f84450c32 0x124448184cd0a9e 0xd1c5f587971366) (w 0xb7c46f808911c6 0xb7c555884685bf 0x2b605688f70afa 0xe4216fc40b0bf9)) (q (w 0x46422c806b07ea 0x10e6035813a87d7 0x155a222c1f30575 0x23bc471449194aa) (w 0x22605688fb0112 0xe62056c43108b5 0x1ac09f454d8836 0xd2c1a48c248a9f))) (q (w 0x211e1d685068c1b 0xaba424c4ed0d2d 0xf541b14883861e 0x4aa473c38f005e) (w 0x103c58f48eb81e2 0x8ef8752 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(16,10920940886889431367685),(19,99512312578073),(20,66498889919007499012456581),(21,846777897163235461),(23,1044953874766020741),(24,8154397711225463095432),(26,5132068673496882688476591332638882),(27,9335151500565008548021),(29,1135043453593067613),(33,14647975838707213402137),(39,8560329700476840444040),(44,7932847631706153353351),(55,936845490053587077),(60,626470506293155365481318965393),(64,936845490187804807),(67,77078208586999332232478817),(68,67),(69,9076798002144061571207),(73,77078097870501145153880262),(75,38365811920806453636391324482660552923475228131345),(78,344406634034364812308690808682165185249442),(80,70730204196258027511496836),(81,1144011620587798544),(84,74961444515344891086233720),(85,860238108510330900),(86,9076798003793396162710),(87,3468267136524231106586),(88,196819494412367),(93,2941239),(95,860283745827127432),(102,15827675737901775355923),(104,1040450275608019091),(107,136905573982392),(108,9335174031759163982005),(109,7932901679850289528979),(134,9335065932173967728828),(148,3394570222325865807880),(163,1085494518957662374),(164,2474681780119004701627357191184404),(165,8892371093803612373128),(167,77078097884006443591680159),(171,1013428677843869831),(172,23019331688),(173,1085491220154384599),(174,169328817643540),(176,1148541614803255455),(178,1121499673456427141),(186,85839452097665674579779604),(189,9076798003793396162695),(190,1035950524204638342),(192,1071984270166999255),(200,108312969494662),(201,25233924197),(203,1121531563521933537),(204,1878068121400131637),(205,8191210155471250104470),(235,10773348927599370608644),(237,11544076420),(238,12080947332),(245,12819161239),(246,15436464295),(247,15436406918),(253,1117025213370474616),(255,12987449133546267705376),(262,18858582120),(263,13134550210374026240036),(264,14794766160564486242338),(282,11879620740),(284,972878686729740421),(286,9002839869819446263940),(287,1351821),(296,13208337187768912715823),(300,8633904988344181579921),(304,9224471044921998409852),(305,9076843046387410583686),(307,1080995317645164735),(309,76473561092628550025388180),(316,1148550411634589911),(332,102266662445202),(339,846777897163456660),(344,1139511872942522516),(345,1148550411634450608),(350,1121524965579702487),(362,124826092160020613624643610),(364,132506252460252),(365,1013431976714764493),(366,136904768757944),(367,1085498367650947248),(379,1053946228331790493),(382,9335106447525834768546),(383,9335106447525364908189),(392,1121523314164293729),(402,123709957996637),(405,631423777607526361175199858847),(406,631423777865780778756889395359),(413,5172640920948995363429477946663074),(418,80273342496835),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(431,1459221259950268420),(433,13691822212),(436,163281637883942),(438,1468220762757849094),(439,1468229558850871302),(446,1139547611432943769),(448,1035945575865442438),(449,20804182054),(467,15053020595190753755202),(469,923326993851793540),(472,932334193106534532),(475,986377388634980484),(477,119860593524899),(480,1144034165945630846),(484,107598235323386772811522116),(485,1044953874564694152),(494,8707854109071897624645),(496,12064648055249806393410),(498,76171551115762207072157726),(501,65289927291495658212761735),(504,129661352860747545828704270),(512,4169428086950012788744),(515,163279624413192),(535,77078097884013043547480226),(540,972861642219094151),(546,170428463357961),(551,9408961004756541432034),(556,999917878962077846),(559,123709488226454),(574,186923352809492),(576,3837138961006569136136),(582,1085491220154384529),(584,74357719601440902301991046),(587,414365252726267929),(606,138553499295900),(608,62871669684270893469147278),(611,1085496165540438178),(612,135255702618238),(616,1098981675520925859),(617,138546988744801),(625,186923151482948),(639,7969961827575153287318),(648,9298163434072474353694),(654,8892402629995650343087),(661,1751956336851836994),(662,1884387),(671,18858000422),(678,8892375602351109079176),(679,972878684850667655),(680,1950115816477605924),(681,2924887),(718,15385147564608570753101),(720,13429734148748914294828),(721,13429788193594314162220),(726,138554573168844),(727,138554573168812),(728,131957301805228),(729,138554371571884),(735,13503584177088541343790),(741,886458764565293836303912919078),(745,1080995317645164718),(746,1144045712428351662),(761,22885113960),(774,66527433515075),(782,11363464594523139842073),(810,2924855),(811,136904768684216),(823,74357940935341591244529842),(828,1135033556780458077),(833,139104060407996),(835,1540284404713701407),(838,132503903371409),(846,140203706269886),(847,7785255666367503343748),(860,14351864145614343290884),(861,170432825442335),(862,14499438098204019703812),(863,14647012050793696116740),(864,77078356138430072796651682),(865,124824616379946375282065427),(866,14942159955973048942596),(867,15089733908562725355524),(868,77078097884013042943230114),(869,229254349078548),(870,14352044302795457003554),(871,9335043396581295628436),(872,3547445),(873,27716370470),(874,14499618255385133416482),(879,9261364504478491115668),(880,3547409),(881,14352044320389790793794),(882,14499618272979467206722),(884,3252501),(887,3449113),(889,3514649),(890,3547417),(892,8302039248048467902494),(893,3416349),(894,12617973823),(895,3514653),(896,3547421),(897,12348547133),(898,3514655),(899,3547423),(903,3219749),(904,3252517),(906,3350821),(909,3481897),(910,3547433),(911,14794766178158820032578),(912,14942340130748496445506),(913,14610298719827390726178),(914,1787985133870800962),(915,14905446625006743552034),(916,15089914065743839068194),(917,1616849444052189192),(918,170437120507942),(919,3088743),(920,11732696752056516853790),(922,2531609),(923,3121461),(926,391858252256002086),(927,13134568226422339821604),(929,3449143),(932,3547447),(933,1837524729771876418),(936,3350845),(937,9408924972660920287408),(940,311992928758700115104102629406),(941,3350847),(942,129202415255684),(943,3187015),(945,262473514794756239832709087236),(946,3285317),(948,3187055),(950,3252551),(951,3285319),(952,3318087),(954,1769970735361318978),(955,1819510331262394434),(956,14610298737421724516418),(957,1878068121400131634),(958,1945622115810689074),(959,307042983687519092713074475052),(960,80273342496875),(961,132503769120913),(963,72542338393937479264501776),(965,103915996545052),(966,37783433323419794349195284),(968,1148557009711120574),(970,1053947328648847525),(973,1535760461839351828),(975,8892384589207250944159),(976,80273342496868),(981,1134987379439861884),(984,8855419053362740494448),(985,77078097884015242771832994),(986,1143994578694602878),(987,1044953874094424196),(988,1080944183911415920),(989,963850593599782998),(990,1035908187637710950),(991,684627416702812184),(992,1008886589873487968),(994,3514711),(995,309521885896220999690804895773),(996,3481957),(998,2941225),(1000,3481959),(1004,810728206269186100),(1007,657604719426961424),(1009,1013431976446255249),(1013,3481969),(1014,1139511872942645421),(1016,1860053722890649650),(1017,75264671878220008560951321),(1018,107605761626497342771732500),(1019,8892371098751481356423),(1020,9002839869819446263945),(1023,11879637126),(1027,1117012568181407864),(1028,15385071003414905503780),(1030,3416445),(1031,29058646066),(1032,117653515968549),(1034,9408893443614701092999),(1040,1080947483116707864),(1041,9335178535360402260172),(1043,140201759989950),(1044,1697890048424689684),(1059,9371954918370355814558),(1060,9408965512754617917655),(1075,3969674219586581375372662935562599130225475618),(1086,6896281739058667942238757245206532),(1089,76473560916982665657426068),(1090,711649014467035166),(1103,8855473082259450224692),(1124,1080990362527146085),(1136,8892344075504718643407),(1138,3189150858733424164177580376735061221398781969),(1139,1067480669532848326),(1140,34088887427092),(1141,153935184920601),(1142,11400574283493642354724),(1143,77078319244941928129372367),(1145,11400641839687277518884),(1146,140200082014383),(1148,8744693536429454794888),(1150,1116972980930379896),(1152,9002857885867424759941),(1154,1098981675722277045),(1199,22952001623),(1200,1148546560659128482),(1201,3416421),(1202,169328817643545),(1203,9408812373322977894598),(1204,3383639),(1205,13209264929842041241638),(1206,3383607),(1207,1044953874766069958),(1208,279252316102795284),(1209,34088417493017),(1210,421971238626495623837598853285389619216388),(1211,140203706269907),(1212,2810137),(1213,1085491220154351823),(1214,188022797295667),(1215,20804255797),(1216,186923151450132),(1217,9408852906269715611798),(1218,134702322122872),(1219,1139546511787262172),(1220,1053947327709200543),(1221,13208364209916567396422),(1222,119305065463832),(1223,1148557009576755388),(1225,616567892746951952956283404412),(1226,77077913186856835860447374),(1227,1603340298196131876),(1228,24093073512),(1229,981902380337037398),(1230,140204712886453),(1231,74356907868128918665224327),(1232,423386198426812436),(1233,1139547611433074904),(1234,1148541614803320991),(1235,136905574113496),(1236,9003020033042101878880),(1237,119307280056406),(1238,1148557009375109293),(1239,197368176328774),(1240,2548021),(1241,3416405),(1242,1878030185027371028),(1243,1040450275608510614),(1244,1139547611432943800),(1246,1144033612632408160),(1247,1148557009576886460),(1249,136905372663992),(1250,9113790554088039424148),(1251,977380085454536756),(1252,1121530463204991192),(1253,132506252443864),(1254,169328347742228),(1255,136905774579798),(1256,136905640345652),(1257,139104060145843),(1258,2150158270771006118241827568320546),(1259,1121530462735098040),(1260,139104663568436),(1262,139104999932085),(1263,140200082014367),(1264,9076901584935490994326),(1265,3088693),(1266,1139548159443640477),(1267,626471412987466033258678304930),(1268,136904701575303),(1269,3416373),(1270,139102986592444),(1271,1139543210634739869),(1272,1265544484197122068),(1273,2793781),(1274,1535756613347213332),(1275,3025572302003441532948),(1276,119307280253014),(1277,196268329041940),(1278,31435797993681095894532116),(1279,3514709),(1280,1148554810553598136),(1281,1134990675491397656),(1282,139102986403949),(1283,207264116523028),(1284,1139539360934699170),(1285,29058547750),(1286,3383655),(1287,9335065933273479381197),(1288,13134550210374361710645),(1289,1878038432035807252),(1290,1148554810553467064),(1291,1148541614534819999),(1293,1139548159779184797),(1294,8634089655173444591813),(1295,139100570386589),(1296,9076811514592278274246),(1297,169328817643556),(1298,631425893670513640128258957518),(1299,2531625),(1300,1391669462683664420),(1301,972878685119127685),(1303,1148557009711120606),(1304,13134568226422474448964),(1305,1053946228801650850),(1306,132503500660909),(1307,12618144956902162448454),(1308,9408979025752925774012),(1309,170428463489062),(1310,2810167),(1311,10920940921526195453990),(1312,1531277205123276829),(1313,9187582014187469807640),(1314,16711999669),(1315,136905708339381),(1316,1080947481976250392),(1317,20805312550),(1318,9408979022452847386812),(1319,1080981566836711510),(1320,1080981566702493782),(1321,76171219038350535755956428),(1322,11678310534),(1323,132503903371439),(1324,12617900199),(1325,1080962875004821556),(1326,1148555905367113890),(1327,20804591666),(1328,23018749990),(1329,1085498367650930864),(1330,8633904985595402510493),(1331,98966515687445),(1332,186923151155220),(1333,12545173129388817154068),(1334,76171219038350535755694252),(1335,1139548161053663293),(1336,10330415389651463372805),(1337,169328347742233),(1338,1391629878721413128),(1339,1387137825643986969),(1340,571986291881926681),(1341,8117414170329366110356),(1342,8117414155483744444549),(1343,20804149295),(1344,1148554810553671896),(1345,1121530463204991160),(1346,279244069765586952),(1347,36875853429412795251048468),(1348,138546787033125),(1349,136905640345637),(1350,2810165),(1351,169880385634374),(1352,896264158159601689),(1353,24092590118),(1354,391851652635893780),(1355,8633932011592488337553),(1356,187468880224276),(1357,414376247842512916),(1358,33249297426088229769625638),(1359,963849490866053129),(1360,7674638263315883761806),(1361,262468376417292007190525165572),(1362,8117553784115361456276),(1363,136904768757913),(1364,9187586568371679199385),(1365,16712007833),(1366,2515296122367639808584604935618594),(1367,1531292598621413396),(1368,1531292598621413401),(1369,9408893423271118389393),(1370,968389929234120836),(1371,1531292598285869076),(1372,74961887331809042173034632),(1373,1121530463808970936),(1374,77077839598069161934553250),(1375,1080995314960629904),(1376,1121520016703291573),(1377,77077654936947802003226772),(1378,103915996954748),(1379,131957301944485),(1380,9408965512753745215647),(1381,76473671881207970910372021),(1382,108211478896886720403914790),(1383,9187586568371612344504),(1384,7969822193993452273799),(1385,73752444818694071368491141),(1386,132503903338671),(1387,114852565098909483380998204),(1388,139103322177741),(1389,1013428677844271263),(1390,136904970150000),(1391,7969930300728494063748),(1392,1612345848116297798),(1393,1085491219751690447),(1394,1013428677374484637),(1395,1013430327178879133),(1396,14093884489946221756467),(1397,9372081014208897974367),(1398,7969930297429825101957),(1400,1121528813870317752),(1401,1121531563521802421),(1402,130304745865389),(1403,76473782561672416254722232),(1404,75564874335441879278280861),(1405,126458199326803),(1406,16643924073),(1407,51683221233684),(1408,1148553160883462334),(1409,1067476821510652109),(1410,25942836127355921462632720756362311845709443399697),(1411,9408911461862038323366),(1412,8302021240249378193558),(1413,16107118697),(1414,140200350449823),(1415,1148555360443285615),(1416,13208364209916567396390),(1417,9335174026262210085045),(1418,8117414159882394960005),(1419,13208337187768912887846),(1420,1071984270166909094),(1421,1135039057157390385),(1422,1148557009710989502),(1424,8633904985596073623711),(1425,123709823844447),(1426,1139539361270186146),(1427,1531292598286065693),(1428,123709554417757),(1429,136905372737720),(1430,77078097884006443725979810),(1431,5172623587369781914494649096257638),(1432,1396256088727994491),(1433,139654889152625),(1434,1053944579265675409),(1435,9408965512754818957487),(1436,1148554810553598168),(1437,13208440776058102145125),(1438,9261373529272213880982),(1439,1612349146718330981),(1440,77078245219249011094184093),(1441,5132029043093171397934511622955153),(1442,162734700625955),(1443,1044953874765512775),(1444,1116994974048518160),(1445,9076870067985174945958),(1446,153933775577107),(1447,1468220762757849127),(1448,170431214927879),(1450,20804255763),(1451,1148557007630352543),(1452,1148557008100319422),(1453,1148557009576493165),(1454,76473782561672415382306988),(1455,9335165024558030192821),(1456,77078097784923955066978502),(1457,77078171589914098054824056),(1458,9002857884217954836501),(1459,1139544860908814523),(1460,9408947495606859612358),(1461,414365252726235156),(1462,990891432280555627),(1463,140204712845471),(1464,1144031960680374358),(1465,1148536666665402575),(1466,9150589481488032718968),(1467,2539555),(1468,1148548761964372158),(1469,20804157447),(1470,1148550411634622679),(1471,1531279404817391621),(1472,195720318353443),(1473,107599010140684363347304516),(1474,20804591669),(1475,15053020599040051101762),(1476,981886983952621719),(1477,1121530462063755417),(1478,12617908287),(1479,123709958062287),(1480,1135043453593198689),(1481,29058981941),(1482,123709555335327),(1483,1148550411634589886),(1484,123709958062173),(1485,9408924973760431661218),(1487,277330607474187983474303189008),(1488,170432825614374),(1489,1040453574210543826),(1490,13429788193594314162225),(1491,9076811512392851906713),(1492,1396143375564267558),(1493,74357535061933774001586313),(1494,7969822189595405648007),(1495,1080995314088116368),(1496,4464598511778985189412),(1497,77077913385021817138618530),(1498,139646097719393),(1499,1053962173398220900),(1500,972878684850651271),(1501,247610979993596671374374518788),(1502,10920940921525859721221),(1503,170427658051593),(1504,31433842359558615108583432),(1506,423388948346609693),(1507,19932323944),(1508,140200350515359),(1509,75264709141079201391853665),(1510,8633923005492946550929),(1511,77077655076559389176619165),(1512,1148557009912316094),(1513,1085497268139466928),(1514,13134590746619634556964),(1515,132506252460248),(1516,132506252460247),(1517,20804255779),(1518,8633923004393233539220),(1519,153933708468241),(1520,3088695),(1522,9076870068535266394319),(1523,123709756735643),(1527,1261037034869596185),(1529,136904298971356),(1531,1531277204183556121),(1533,227054990278726),(1534,1121520017173348505),(1535,1148550411030347951),(1537,23018848306),(1538,1148555360108077278),(1539,123709958095001),(1544,77078245480486929828659406),(1545,1121530463808970968),(1546,9076770979996205965462),(1547,104466222588057),(1550,8523368657784919343254),(1552,139104060407965),(1554,544992735355617350),(1558,1085498917742166204),(1561,1148548761964232863),(1562,136905573982361),(1563,1607842244797448228),(1564,2924853),(1566,77078245493997728710770894),(1568,1400686560898859058),(1569,1139510222399938708),(1570,170432825565215),(1573,1121499673456427156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754596,get4 s2754596 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754596 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ad247bc97d0571 0x18fc22c845b06fe 0x11d431786529323 0xe41b146538c6e) (w 0x270631d85549377 0x276e2e0863b0ab9 0x286618b831b13a9 0x1b1a06bc63101ad)) (q (w 0x1efa516c0e701f2 0x215400780150032 0x10242098014956b 0x25b44be82b695df) (w 0xb5c112497d92d2 0x2c7e340867d048a 0x1ec64a2800f0f61 0x2d825a9c1a117dd))) (q (q (w 0x1b125b0c63d0862 0x174a5cec72716f6 0x11225e1c26907fe 0x1d244b482b90082) (w 0x257a5f1c8050ff6 0x25fc5f4c7470f8a 0x836106812a97d7 0x2852225c3650895)) (q (w 0x26bc2a44bed88de 0x2fbe2ca853a935f 0x151a5f8c4731429 0xd5c55c4bf58b6e) (w 0x2fe620f83989573 0x4c22fcc41b0bf1 0x18fc1314c0180c6 0x302e2b988a89813)))) (q (q (q (w 0x22da606c7d10a8d 0x6ec2a385b70afa 0xae2607c561037e 0x6ec60cc64317c2) (w 0x22a42b98c1b837a 0x22c42378b12983f 0x257a589cc1f1176 0x22842668c1f94c2)) (q (w 0x193c31a86391186 0x308e16081bd0376 0x2c4e58988a50c66 0x22b445b85dd0a8d) (w 0x1f445a2857b0afa 0x6ec15c87450e36 0x309e2b081bf037a 0x9c4204b139626))) (q (q (w 0x1fec0c988a89853 0x22ec15c896d1857 0x2c4e0de81bb1626 0x1704617c63b0f21) (w 0x30ee1898bda9863 0x2e2a60dcc1b1175 0x1a725c5c6310586 0x30a261fc5b50986)) (q (w 0xb04328844308da 0x2292614c6390c62 0x18c41608c2913ae 0x6f421287f09853) (w 0x2a0c4564c47837e 0x1f0c29d8bd50ac2 0x6fc0dc8595188e 0x196c5f688c2988f))))) (q (q (q (q (w 0x2c4c45f88a9188e 0x30a661488a10c62 0x2d14189826d0681 0x2f6e3a4871d17b6) (w 0x30a66148b2b116d 0x6f4623c4250ef5 0xb046144c49837e 0x14ec50587ca9853)) (q (w 0x15f445b88a90b2a 0x6fc0dc81bd0376 0x282e2b08b13117e 0x2fd2404c8090e31) (w 0x291a589c1bf0376 0x308c4524bf58c6a 0x22963188a0b1852 0x1a6a4c0c49f1301))) (q (q (w 0x229460d4a0b8c76 0x22a445288bb0ae6 0x28cc4b08ad4914b 0xb7a56acbb3146a) (w 0x106c50b42df8b8e 0x230c58988ac942f 0x113a5d9c6350c6e 0x11d432b4c1b8b82)) (q (w 0x3124339829e9847 0x285e2388a169853 0x2ddc3a089eb1851 0x229444c81b9037a) (w 0x29cc4d88b769853 0x2dde45288990372 0x9b41718c3b067d 0x1c743688b45053e)))) (q (q (q (w 0x6e46058643100a 0x229444c81bd12da 0x302e23889ca968b 0x16c2502c2e31409) (w 0x30ee0c383db048e 0x2d1445d4c498d06 0x22b245dc8bb1856 0x230c3e78b130af6)) (q (w 0x6f432c86650ef6 0x2c920dec561037e 0x16d433f8791064e 0x151c5d985931186) (w 0x1f2c3ea8b81181e 0x6f42bd88ad17b6 0x6ec2b0857d116e 0x10940df88b1036e))) (q (q (w 0x30a445f88bb0c5e 0x2ddc42088bb1846 0x22ec5bb8841058a 0x6f625a8680836f) (w 0x149232cc5c91649 0x184c22748b787ea 0x113e2bb85c10c9e 0x195a45fc5771835)) (q (w 0x230e0db88a108d2 0x2c4e0db84691141 0xd5c02d83650729 0x159c29e82030a92) (w 0x184c45482bd115a 0x1c6c3e48b130c9a 0x29cc3998739141a 0x6ec46182c51082)))))) (q (q (q (q (q (w 0x18e40df81b91162 0x229444c81b71142 0x44c06841b7984e 0x6e623589b681a3) (w 0x148a086c4b10219 0xc2c4f741bb8842 0x21061718342837f 0x1dda0dbc1b71175)) (q (w 0xd343924777869a 0x1d2e1a6874a8e4b 0x1dd2295c34d0a55 0xf4c4dd434d869a) (w 0x226631789be8eeb 0x26e20abc46302ad 0x18ec22748a18c6a 0x34623580d0889f))) (q (q (w 0x2c5a3fbc4710fed 0x159458848a58aca 0x22b61428b0c9153 0x2f2a043c63b010d) (w 0x18dc56748b18c6e 0x230e31a869a9177 0x1b0a329c57b0ca5 0x15ac59d46c381c6)) (q (w 0x2b3e2b28bb09377 0xac251cc6651471 0xed44774b138582 0x2b2e3078aca91df) (w 0x2892217c63b085d 0x183c5af4a258c7a 0x1e1e45c8786962f 0xd0a01bc633006d)))) (q (q (q (w 0x18cc01a4b3b8606 0x156430d855c806b 0x15762b38b3e8ab3 0x1672217c3af085d) (w 0x18cc19d459d8946 0x186e1858b428677 0xe61ca80390f6d 0x1ede2b685731251)) (q (w 0x1ff2508c5291421 0x190a509c6431426 0xda410048299052 0x7942b3825104ae) (w 0x1b4c38b42518aba 0x1b4e0f2828b06d3 0x1b1432e84290ef9 0x7c1e285db174a))) (q (q (w 0x1f2c29e853b10ce 0x80c100803f1726 0x1c9c36687d70da6 0x159c2a480b10112) (w 0xa2c128852903ca 0x6dc2ae858503a2 0x197c551877c84a3 0xf160db83c50efe)) (q (w 0xf1433184270ef9 0x14ec2ed822d04a2 0x2245c987cb0a7a 0x8042ae85850162) (w 0x159c2a48203007e 0x1fc21e2c52903ca 0x75415144298e96 0x198e0db8bba8bb7))))) (q (q (q (q (w 0xb8c21d89f30549 0x1b3633e867f0926 0x1df633384af13c9 0x23da3bfc3d50d05) (w 0x11223ebc96d12d2 0x30e429e4867885a 0x25e44af48f78546 0xad24f2c12b12f3)) (q (w 0x255a166c2cb059a 0x27ce59989550d46 0x282a599cbb51231 0x24b45db4a0b8cca) (w 0x169c1868682967f 0xc2c25a8c48861b 0x44004810e9687 0x1b943d384e0821f))) (q (q (w 0x2d7e481894f168b 0x3ea5bbc2930571 0x2e060db86b90dce 0x4f20ebc22903ad) (w 0x1fea5d8c11301fe 0x257a5d9c1930fae 0x133c48b415982b2 0x133444b4bb589aa)) (q (w 0x111a5dacbb5110e 0x9825dbc53b0c0e 0x2552130c58b0d62 0x2af25ddc6b10d6a) (w 0x2af631d855f0b1a 0x5400780190fbd 0x22dc28f4bcb9066 0x105c2598520916f)))) (q (q (q (w 0x1024278852097b7 0x2b261948ac8981f 0x147c56c84e71335 0x1fd260dc9071356) (w 0x12c22c4c2792c6 0xdd45104047808e 0x13642234c298c7e 0x30e63b9836e9857)) (q (w 0x4ac01f80ef0d8e 0x2d360db8b4d025e 0x1af4077835b0879 0x1041b7876b0dca) (w 0x2d340c582bb16aa 0x1bd44d989690892 0x1ff43fd84d90e92 0x10943218159100a))) (q (q (w 0x136c4ea435b836e 0x268a5a6c1b709ae 0x6dc04b49a38c72 0x2c160db8b04812f) (w 0x1a35cc1b70d71 0x6dc35e4007836e 0x2a8e0db8aa28d7b 0x1afa363c1b70d8d)) (q (w 0x6dc36246bf836e 0x1c9e0db87268d8b 0x1ca2472c1b711c9 0x6dc3914729836e) (w 0x1b560db86d48e47 0x21f2108c1b70421 0x6dc4ea487d836e 0x2e7e0db8b9e93ab))))))) (q (q (q (q (q (q (w 0x2ab2021c1b70085 0x6dc3ac4aad836e 0x28660db8a188eb3 0x2e72516c1b71459) (w 0x40c47e41b7836e 0x120c2834b9d81fa 0x313e3628726989b 0x28ba36bc6b90dad)) (q (w 0x11944dc4c518c6a 0x18d431b894098a7 0x3c00a87c098ab 0xe9a62bc91f0032) (w 0x12bc55a4c598d8e 0xbdc1a14c5b896e 0x15241b5887c98bb 0xff455a4c5f8162))) (q (q (w 0x1b243c88c618906 0x18cc4df899d07ae 0x215442186c1060a 0x37462f4c63935a) (w 0x1fec15789b3141a 0x190c0e481d30ffa 0x216442581e5159e 0x318c30f86350c7a)) (q (w 0x30c442885670a52 0x210c42988550d82 0x26fc2c9899d0926 0x317e42783050c66) (w 0x2c742e684831569 0x26741eb863b0f22 0x318e1828633137e 0xf5c3c88c611639)))) (q (q (q (w 0xc1431989bf133a 0x319635a885698c3 0x283415c86090a8d 0x1fec634c74918cf) (w 0x190c0f28c6b900a 0x8045b2843a98db 0x20143fe871d1366 0xcfc136864303ca)) (q (w 0x124c1828633084a 0x212c42b85690c3e 0x216462f899d0c7a 0x318c4288c610c6a) (w 0x318635a884c96cb 0x190a631cc5f18c9 0x187c15780dd140e 0x2ad2503c4250c66))) (q (q (w 0x281c2558a2f09e2 0xf5c2498c63109a 0x18cc4df8241133a 0x317c42b856f060a) (w 0x210c5b28961109e 0x13f455a4a0790aa 0x319631e8a2f0906 0x281c42c82c10685)) (q (w 0x26741eb8c651096 0x210c5b289610476 0xc1431989bf10aa 0x18cc1608af6940f) (w 0x1cbc2ae4af7860a 0x158c57b88590c86 0x199455a85cd10a2 0x317c42b899d07ae))))) (q (q (q (q (w 0x213c1828633137e 0x319650385b510aa 0x216406e82c1054d 0x21342678c6315fe) (w 0x26742498c650956 0xc1431989bf0482 0x2d944b08329107e 0x2bda41fc8551086)) (q (w 0x12ac6304af78cca 0x16c55c4c6190ae 0x1ad41028539109a 0x1f543e7871d12c6) (w 0x14a40f2855d1042 0xfdc1ff88510186 0x318455a85cd07f6 0x212c57b88590ade))) (q (q (w 0x213c50385b5107e 0x2d944b0823b048e 0xf5c2c98c5f10ae 0x18cc182899d137e) (w 0x190a29cc84310aa 0xf4c3bf482197c2 0x20fe0e882a28eff 0x19643c84a078516)) (q (w 0x91411d833e8cb3 0x2ae615f8238848b 0x2bde26584c50ef1 0x2d96310862905c1) (w 0x317e55a802718ad 0xebc221846d08ca 0x111a630c3b9076a 0x1d244bf4c6389be)))) (q (q (q (w 0x2532632c3130f26 0x191c4a2867f0d66 0x16342c888b10aee 0x247a323c58f0b16) (w 0x191e199864708de 0x191c637c57b0cad 0x1abc4a24647866a 0x1b444d98a6a98e3)) (q (w 0x190c535c8050ffa 0x31d64a481d118e7 0x1cc06a808f02fd 0x2ee40a0813d0eba) (w 0x3dc42a88731456 0xebc10c80dd01e2 0x107420d8286811f 0x86463a84930a4a))) (q (q (w 0x191c4a48573043e 0x31de19a8333011e 0x162c2c6841b0be9 0x31de63b892c98f3) (w 0x252463dc5731259 0x1a0c4a64c7d8c8e 0x31fe2c58493093e 0x31f463f8c751259)) (q (w 0xebc63b8c57011e 0xccc19a83b9076a 0xa144a2408f8c8e 0x7444964c779066) (w 0x77c63fc20118fb 0x32062c7858d0aae 0x2544641c6a31299 0x3216307863b0cfe)))))) (q (q (q (q (q (w 0x190c402871d1902 0x2152640c58b0b22 0x3c40f580dd0272 0x124c307855f18ea) (w 0x1abc4a686830cfe 0xe1c1c68b3f128a 0x16342c88c810af2 0x162c1dc83b5075e)) (q (w 0xcd413689490b1e 0x25240478c7b0666 0x15c2aa408f8c8e 0x4e62c7858d0aae) (w 0xdfc48784251849 0x1d2415d438786ca 0x157c0ef8643100a 0xc4c2c7858d070e))) (q (q (w 0xe1e4a481390ac2 0x18cc4a6857918e1 0x34c3ae4c259292 0x164448082ab0c5a) (w 0x309424840d38b1e 0x23542c7821f0b1a 0xe1c0698647011e 0x23c46a83350666)) (q (w 0x1db41b7408f8c8e 0x321404740d38ef2 0x2524199858b0b22 0x1ac462b408f8c8e) (w 0x190c4078804870f 0xa241898c7b0923 0x23e3238949011e 0x15460c985511009)))) (q (q (q (w 0xed41d78471070d 0xe1e23a89490772 0x191e307861f1201 0x5041c3c3871299) (w 0x22d401581070562 0x1644319867e8563 0x17cc557480f8b16 0x17ce06e810510e6)) (q (w 0x254426483290a09 0xe1a612c3b9076a 0xa9a1c3c333101e 0x2cfc2b285f303b6) (w 0xee41da83af0432 0x24e4407894d0562 0x17ce19a8333011e 0x187c638c1db0551))) (q (q (w 0xac410c86310ca2 0x31d61c383350666 0x2ec43ae81190a9d 0x31d44a485f31336) (w 0xed41d782b1070e 0xac619983350772 0xe1e09f80cf0281 0x74415b89b10545)) (q (w 0x31d6317867e8be7 0x794136856118fd 0xa2c15b87450e36 0x25242b68c7e9903) (w 0x1d1438d8c810cae 0x9b414581e5056e 0x23c49c83350626 0xa8a158c2b111aa))))) (q (q (q (q (w 0x28a614581e51452 0x79451d4c7f83a2 0x190c40287491903 0x3092643c313190b) (w 0x315c35582610c1e 0xee41da83af0b22 0x266a130c4710886 0xed41d7826108d6)) (q (w 0x98615883330772 0x2522158c4750561 0x29aa130c2b104c2 0x1a0c2498b3f03a2) (w 0x162c1dc83b5075e 0x29ae0f282ba8563 0x190c644c8050e92 0x23c49c83131917))) (q (q (w 0xac61588642991b 0x23c49c856d1919 0x309e4f58c26991b 0xc4c4bf874101e2) (w 0xed41dc8261156a 0x11bc6124c8f875e 0x19444a8863518c2 0xcd464788d50c62)) (q (w 0x254464689490c6a 0x31d2612c5950d4a 0x31c2630c58b0b22 0x320414488d502ca) (w 0x81438b896d056a 0x18c189821903ca 0x7440788a2882cb 0x2f2c0b2863111aa)))) (q (q (q (w 0x9b46128945050a 0xee41308ab5066a 0x23c49c83af076a 0x32344a48c61129a) (w 0x23c49c85670666 0x4643ae408f925a 0x4b20b2c387027e 0x166c4ea42618dea)) (q (w 0x166e31a86988667 0x130c48781e51765 0x252434c869d0c7a 0x16442c6808f0b36) (w 0x794102475d925a 0x2ece35589509453 0x159c5144c258eba 0x31d6354894498e3))) (q (q (w 0x25440318833050a 0x31fc46a4c8d8eba 0x5040b280dd020e 0x16c646885508ce) (w 0x596496856704da 0x247c0b28bc718e1 0x266c2b3826d184a 0x24b41d783b50772)) (q (w 0x235407882b082cb 0x159c64182b1901e 0xcdc496875d12a2 0x30963558c56978f) (w 0x15725e3cbc702c9 0x25b45068c810d16 0x744100868b8e2e 0x31fe46a8c7183ca)))))))) (q (q (q (q (q (q (q (w 0x5945e38855057e 0x2544496856704da 0x1b4c10041658eba 0xb0446a81e503a2) (w 0x1b4e496856704da 0x24b43ae868b12a1 0x2f1c0f28200978f 0x24b42b3826d03a2)) (q (w 0x30de61b853a978f 0x18c45c589d718bd 0xebc1da83b91336 0x275c5e388d493af) (w 0x5960b289490da6 0x87c4a68ac518c1 0x1a9456e86568da7 0x275e3ae89510da6))) (q (q (w 0x25b450685cb0fad 0x159c03182050e2e 0x1a9c62b45cb83ca 0x275c2e5885508e6) (w 0x1a944a282851796 0xed41d7826d0da6 0x1d744a8892d0772 0xa4462349d782ca)) (q (w 0xdac35f87230cc2 0x2ddc58885490b7a 0x74c0e68749141a 0x154440287fd0ff6) (w 0x23c42c081e50326 0x24b413685670a52 0x25240b2875d12a2 0x159c1368c7f13ae)))) (q (q (q (w 0x16063ae8951125a 0x23c62b3826d18e1 0x25342e586a518ed 0x235415f880f156a) (w 0x5942c08337178e 0x9b4496875d12a2 0x5961dc83b5075e 0x87c4a68ac5101d)) (q (w 0x1d763568c568b03 0xee41d7846f0975 0x15ec3ff8556901f 0x18dc2c7858d13d2) (w 0xa7a4ebc1651272 0x7441458207144e 0x247c23789d6944f 0x163c2c6857b1162))) (q (q (w 0x1a624ebc1651272 0x1aa44a84bc78c76 0x23c0b28939178e 0x31e44a285910b1a) (w 0x252461289d71292 0xebc1da83b913ae 0x59449c8bc712a2 0xed62c8858d011e)) (q (w 0x30e25e5c0630409 0x15e463a4c258d8e 0x2f1c4a889d71292 0x163404781651272) (w 0x2952047c3b50b22 0x182c22441398272 0x11cc4dc41658572 0xb8c63e829e876b))))) (q (q (q (q (w 0x4e609c855693af 0x2952623c57b154d 0x14c5684c5f80a6 0x2b4602a838080a7) (w 0x31d611782330a75 0x16342c8863d1091 0x31c62b38c709093 0x2b32032c6d700c9)) (q (w 0x187c15446d786d6 0x15c4cf4acd8c1e 0x16fc39487e6933f 0x31e62dd89d498ef) (w 0x1f3651f87cd1621 0x163431a83310d31 0x4e2588c59118c2 0x26ec49c81398c6e))) (q (q (w 0x7441528733141a 0x2154439892d01d2 0x1b4c162830b11aa 0x17dc4a2858f043e) (w 0xb8c2c5858d011e 0x2534588895118c2 0x87c2c681388da7 0x28342ae41398b1e)) (q (w 0x30dc2ee87c31623 0x7442ca852917aa 0x24e40f2856b125a 0x1b4c16088d50272) (w 0x163404785f7128a 0xc2c40741398b16 0x25343178c610cfa 0x4e432b858b0b22)))) (q (q (q (w 0x243c5f588d48273 0x21245fa84c30626 0x247c31a86970b36 0x4e435286b312a2) (w 0x23c2fb89450b22 0x15ec09cc58b0b1a 0x1ccc4b68c808da7 0xd0418980f70542)) (q (w 0x1b4c49c8873011e 0x2354145830b05c6 0x3202407cc61060a 0x2b7409c46558caa) (w 0x203c4a686b315bb 0x247c237865098ff 0x23c1a04c7f98fe 0x74432a8bd4991b))) (q (q (w 0x2b742ca8c8d0626 0x18c446a86d31272 0x1956407894d18fe 0x18d44a886a515b9) (w 0x24b4407894d0caa 0x203e50689ba8cab 0xa7a63fc9b1053d 0x74463f4c8d83a2)) (q (w 0x7442ca8bb698ff 0x13242618561125a 0x1d1c3e2874112c6 0x247c424890f12fe) (w 0xcc4630894d0d66 0x254434c831315ba 0x16342c881390c8a 0x4e632a82c111aa)))))) (q (q (q (q (q (w 0x132629481d117dd 0x1b4c49c89bb1259 0xb8c4b28733141a 0x4e4352894d18c2) (w 0x2b7432a82c111aa 0x4e632a82c510aa 0x191603181b1025d 0x201437a841f1066)) (q (w 0x17dc2b085fb0c86 0x25242c5858d011e 0x106c48f46558272 0x162c2c685fb0caa) (w 0x195642a8945011e 0x14f2369c49909c5 0x229229ec1d306ba 0xe9a0f3c1e706d6))) (q (q (w 0x3c4509483389b6 0x3a463e82a4925b 0xac4171830b10e6 0x2524338858111aa) (w 0x78c35f42b18272 0x1b441584a138e46 0x19542ba8643100a 0xac609c894910aa)) (q (w 0x195415886af1299 0x1a0a158c1391292 0x10ec150849305c6 0x164431e86988cab) (w 0xf40b248558b1a 0x1074290403d807e 0x253617182a682cb 0x4e44a486a30b01)))) (q (q (q (w 0x2ede25a8c2095bb 0x1ff436889b30ca9 0x162c3218425100a 0x195614581391292) (w 0xa2c09c88291291 0x2e9a5f7cadd11aa 0x19fc197860f0c2a 0x243c5f782e3067e)) (q (w 0x2edc43980f70caa 0x162c111821f0b22 0x2b7446a8689011e 0x252448f8c830562) (w 0x11c4158421f8272 0x56425f8b228cab 0x4e44a483b9075e 0xafc1a183030ce2))) (q (q (w 0x160432a82b1011e 0xc4c4bf42b1923e 0xee621085fa875f 0xebc5e38a5f1271) (w 0x2084145858d0b22 0xac446a81391292 0x243a158c21f12a2 0x87c4a882b11092)) (q (w 0x17e44a2421f923e 0x23c2c5858d0aea 0x158448f81391292 0x25245d9821f843e) (w 0x18042a342b18272 0x77c2258abc8b17 0x163c11188b50432 0x88e03980c48433))))) (q (q (q (q (w 0x24e2225c4c513a9 0x133c3eb81e50432 0x8663fd8969043e 0x23542c0c6b10b01) (w 0x164610f81391292 0xa2c04789d71619 0x86444788050da2 0x4e44a485910c86)) (q (w 0x95c2a3408f8562 0x21544a8421984a6 0x87c09c89490d56 0x4e42c089488563) (w 0x18fc5a5421f843e 0x16340ef81e51272 0xac41898a3b0b1e 0x243c32188050e92))) (q (q (w 0x252410f88d5011e 0x4e44a48c7b0272 0x4e602f812c811f 0xfc10fc0410409) (w 0x11243b982b186de 0x1af22c0c05f0d8e 0x16043b5820503c6 0x3844af83e90562)) (q (w 0x224212844901de 0x163633184368b03 0x163e363836b0891 0xe9c1af847b09c5) (w 0xf2421b44e38ece 0x1e8c25443c986b2 0xe8425445918e3e 0x112402f821e8bf3)))) (q (q (q (w 0x1ea4270421f8d8e 0x1c7e1ac84368cab 0x3162410cb87074e 0x7942ae8b770b0a) (w 0x7cc4cb86e49093 0x30941b78b770ed6 0xf0c1ae803d1092 0x10ec21e812d08fa)) (q (w 0x26cc40286f50e92 0x22450687fd12c6 0x257c212844907d2 0xf632187fb12d2) (w 0x38407783e91849 0x21ce3328a1a90ab 0x80a447c063040d 0x17c22480418082))) (q (q (w 0x1d54615831e916b 0x95c34883a70522 0x163c1e482b90d7a 0x7940f38c890aba) (w 0x26cc40287490a52 0xfa450687fd12c6 0x25a44af84250892 0x38407786430ff6)) (q (w 0x1d5418f458f807a 0xf2436a8b4d11ab 0x8140e6835b049e 0x22d415d86090522) (w 0x21540f18be300be 0x201438e87490b1e 0xf43fe89631366 0x257c212844907d2))))))) (q (q (q (q (q (q (w 0x163e32187fb12d2 0x78c1368b8d0575 0x157418188550b02 0x3ac2c7858510e2) (w 0x224224803d12be 0x1d2438e8969141a 0x109432188050ff6 0xde18280368b03)) (q (w 0x215625a82d91891 0x1d8a487c3291415 0x4b41f480611256 0x11f41a383c30892) (w 0x1604212843b087a 0x1ff44d988050dea 0x56432187fb12d2 0x24e6136833e923f))) (q (q (w 0x87c36381d71169 0x75c101421f8e2a 0x309438981e51452 0x215449947138d8a) (w 0x12a245ac86d1232 0x22d24a2c7a50d46 0x251425188b58f16 0xfa423d84e10986)) (q (w 0x183410f87ad0892 0x201438e87fb12d2 0x374212829b0c86 0x251607780e101d6) (w 0xe7427086a31169 0x11241f484c306be 0x183410f87ad0ece 0x201438e87fb12d2)))) (q (q (q (w 0x1ff44d984370536 0x3744a284250c86 0x251607780e101d6 0x252610181d70409) (w 0x151c2df86af1169 0x29ac15c83190c12 0x1d24495835b03ca 0x183410f87e7141a)) (q (w 0x201438e87fb12d2 0x137c21286430536 0x3ac06e84c3128a 0x3bc070844907d2) (w 0x109432187fb12d2 0x8ec2f48bae843f 0x26fc19f869d0c36 0x24d449983290c66))) (q (q (w 0x1e2c43688ab1116 0x95c18f435b811e 0x133c358835a8c1b 0x247c075821f099a) (w 0x87e2c081590986 0x1d8a2c0c01f0cc5 0x112409683e9003e 0xf0c4af847d116b)) (q (w 0x247e212843b087a 0x84617982110e9d 0xd1c4b488d31169 0x161c14787f08e9f) (w 0x4b448f85810b12 0x11f409c89690e9e 0x10ec21e83c3068e 0x201437a803d084a))))) (q (q (q (q (w 0x190c3fd87fd1366 0x215201ec159043e 0xc1c596474f8616 0x231c2c7414f829e) (w 0x3c446780f111a6 0x4b201ec21f007a 0x163e077821f80c2 0x23aa42ac2c70679)) (q (w 0x216a45ac43b0a1e 0x213442e883d10e6 0x106c1c74945908a 0x104c3d849518af2) (w 0x282e148872693af 0x4fc07f806b0f55 0xdc2388ab9027a 0xc0c53d4abd857e))) (q (q (w 0x80a53dc2bf020a 0x16040f28663004a 0x2b7618283428b03 0xaa419e86690f29) (w 0x216c29c885c9647 0x267443d4539908a 0x2cb629c8a7b10f2 0x31625a5ca7b10d9)) (q (w 0x126e07a849b094a 0x1fc2010c01d0041 0x276a5d3c5890b0e 0x79461249db8af2) (w 0x2ece1378722975f 0x249256ec2bf15b9 0x1a8c4a54bef8d46 0x31ee05e806498c3)))) (q (q (q (w 0x2241158231040e 0x27c0e5829f0457 0x320418d83170e46 0xd7c1cd83bf184a) (w 0x1afc36e8a2d0ece 0x2e9c04480e701f2 0x25d2118c4250516 0x236a36ec28b0396)) (q (w 0x1d941af4c7d8d46 0x1d961e184a90f46 0x1d8c3b083670a55 0x1d9433a87f106be) (w 0x302c497452b8786 0x1c8a3d1c919109e 0x1de2641c27504e2 0x2eca644c4a30932))) (q (q (w 0x12d44364bb384e6 0x1941014c8f9232 0x1afc3918bb3049a 0xba433b424d8112) (w 0xe6c2fc42e98cbe 0x22463d82048bf3 0x10f41e1866298f7 0x17e42c64c918876)) (q (w 0xc2c19e458d8736 0x2254624885e9927 0x2574624887a992b 0x325619f8c950652) (w 0x325e44a84b510bd 0xca44ae84b510f5 0xca44444c97992e 0xcfc64a8c97124e)))))) (q (q (q (q (q (w 0x1fc429885e304da 0x1adc17985d7059e 0x73c4e64c9585c6 0x1e942c64c9781f2) (w 0x95404f458d8d8e 0x326e12787229933 0x249c466899d1249 0x327e2df855c993b)) (q (w 0xb4e15a82d30fe1 0x5da5b6cb6d11a5 0xa4416682b505a2 0x79403280b91766) (w 0xe6c1e38c250e26 0x22435f84350cc6 0x5de4ee88ce8173 0x235c44083291861))) (q (q (w 0xafc15342d191a2 0x32862388bd68e27 0x102651c4b51815 0x1f6a020c449007e) (w 0x3346484ca58d7e 0x2f8c64b880302de 0x109421d828b0542 0x201436887fd1366)) (q (w 0x132c3b1416f8c86 0x11f41e1816f0eca 0x1ff44d9843b087a 0x2e9c40286d1192e) (w 0x1094321828b0ff6 0x1d965d782b882df 0x109426e8baf8892 0x138a653c0e70516)))) (q (q (q (w 0x2e9c1d0c3a1073a 0x1382654c4250516 0x3dc1d087ad0b1a 0x2e9c65380e7145a) (w 0xe864b484250516 0x25d418b866105a9 0xa7614581cb053a 0x79464086910a95)) (q (w 0x82404f822a85ab 0x1d2c3f882cf05e6 0xefc14e829f05aa 0x135c26d814d074e) (w 0x329c0d983a10462 0xa2c5d38a0d12d2 0x1c2451680f7084a 0x1c37b86b90e9a))) (q (q (w 0x22407386bd0db6 0x25a42128bae829b 0x10a2104c0e70516 0xae415b81e50d1e) (w 0x10dc2fc82088463 0x1b8438e8749029a 0x3dc3fd87fd1366 0x5640b78a2d0f4a)) (q (w 0x2f8c40286d1192e 0x22421286430516 0x17045e3414d807a 0x5342658bae8413) (w 0x564044816f01ce 0x1b4464b89690e92 0xa2c5f187fb100a 0x32520a6c4250c86))))) (q (q (q (q (w 0x1c240d9874d0456 0x246a0b7c0890d72 0x18ec340886f096a 0x8ae332869b0c1e) (w 0xa2c4b48089175d 0xfb40b7429d884a 0x329c14e83e307de 0x744212828b12d2)) (q (w 0x28b440f80f701ba 0x12a20b7c08901ce 0x20ca107c20f08f6 0x10dc1ac816f09ae) (w 0x10941458ba7041e 0x28b43d280f703a2 0x2e1c38f416f8112 0x1afc0b784cb15ee))) (q (q (w 0x273414f80e7145a 0x2e9c5f1814d03a2 0x224212828b192e 0x1d243fd8159007a) (w 0x201437086d10e3a 0x1fac3fe89631366 0x11220a6c6431002 0x11f4150849f0a56)) (q (w 0x2c9c4b4843b087a 0x1b4464b87fd1366 0xa2c3fd8ba7100a 0x152a0b7c4250c86) (w 0x93c63d420f83ca 0x1fc0db81e11476 0x1ae436c828b0396 0x19d414f407f8112)))) (q (q (q (w 0x1d2c3f8865f00fe 0xfb426e81b3041e 0x32241f483e307de 0x1c743a4849f0946) (w 0x26cc5938a0d0dc2 0x28b43fd8ba70ffa 0x39c35c87090d7e 0x10941458be302de)) (q (w 0x20143688c970112 0x26cc654407f8c86 0x28b440286d1192e 0x1fec1458be302de) (w 0x6ce32187fd084a 0xa763d686b109c1 0x6cc14e839b06bd 0x1a8c03f8437194e))) (q (q (w 0x2240b78a2d0ece 0x25a43a48159007a 0x325c3fe89b3029a 0x2f8c3fd88050da2) (w 0x1fe21286430516 0x78451f824f1475 0xb9c17686c50e4e 0x7444e6829f01ce)) (q (w 0x325c5d38be300fe 0x1c74368814d0516 0x190c40287fb0e92 0x215a03fc089084a) (w 0x3320a6c84d05b2 0xfa422440cd828a 0x60008763028b 0x5be26c84dd18b2))))))))) (q (q (q (q (q (q (q (q (w 0x126a0d9cca110e9 0xa4c066429d81ca 0x1a3c3f840cd82de 0x23346038844859f) (w 0x10ec24984c305ab 0x190c3fe89b3084a 0xc2c0836e8743 0x164437280cd0ed6)) (q (w 0x13742248b6d0002 0x25a4402871d09be 0x124c23e88030ff6 0x109421d843d0786) (w 0x33632187fd1366 0x2d521f1c99d1269 0x1122167c293059e 0x25a421283ed86de))) (q (q (w 0x7c10143ef89b6 0x10a65bb86c7004a 0x1dac21481e507dd 0x41f7c6e5074e) (w 0x136c4b48089084a 0x2b7415f8b228953 0x2e9c144830513ba 0x18cc1f184a910a6)) (q (w 0x201438e87490742 0xf0c249847d0ff6 0x26cc212843b087a 0xe8604786430ffa) (w 0x1fec4b481451689 0x136c1f743e39296 0xe844a5800107c6 0x10f423e83c3019a)))) (q (q (q (w 0x1d2404484250876 0x1ff44d988050e3a 0x33632187fb12d2 0x310a1d0c0231849) (w 0xcf21f1c85d118a 0xfbe04782bf1586 0x14e418282bf09a2 0x137c46783e30c66)) (q (w 0x12a649980cd01ba 0x78c295c03f1291 0x78c29584488a97 0xdba295c70f0d7a) (w 0x10a43af858d83ca 0xd7c38a87610a96 0xd7e1ce83a509c6 0x16d4304872d0d39))) (q (q (w 0x138e0f2820f0a92 0x1e9c2c8c35f09c1 0x25a404484250a56 0x18ec18288d08bf3) (w 0x2372115cb1d0456 0xc4c11543e387c6 0x130c2fc80e516aa 0x8ae06e83e30046)) (q (w 0x2ddc003835f0ca9 0x22411581e506d6 0x25a421284490046 0x1e4b48425028a) (w 0x892115c08f12c1 0x23c50e4225811e 0x195604789888bf3 0x29b2330c08f14c9))))) (q (q (q (q (w 0x23c17f468f811e 0x1b660478a3285ff 0x294a17bc08f05ed 0x23c3cf46f7811e) (w 0x1c5604787948e13 0x2c9238fc08f1641 0x23c17e472d811e 0xcae047832a85fb)) (q (w 0x3a3a6c08f152d 0x23c504400f811e 0x1d860478ab28ebf 0x279a30dc08f0c35) (w 0x23c59a4767811e 0x5604780148f2b 0x205200cc08f0031 0x23c03c479f811e))) (q (q (w 0x276047809c80f3 0xd23d2c08f0f65 0x23c3644035811e 0xcee047833a8d93) (w 0x131a12cc08f04b1 0x23c56a44c7811e 0x1b0604786c08f67 0x282401c08f1735)) (q (w 0x23c5ee40a1811e 0x207e0478bce902b 0x2c7a419c08f1799 0x23c15e4961811e) (w 0x25d60478aee857b 0x19624c4c08f18b9 0x310c429408f811e 0x8a45cf46599166)))) (q (q (q (w 0xa443888a7f1766 0x2f8c020854b0562 0x1094295876b0742 0x25a4402871d0e92) (w 0xdba114c0230ff6 0x1416787770ee2 0x109446786590452 0x20143a487fb0112)) (q (w 0x320a3b8c4db01ba 0x152c15882910e22 0x14ac1d0876b17c6 0x25a4402871d084a) (w 0x1dc21d0c0230ff6 0x33425480070d52 0x1d2438e87fd1366 0x152e32187fb100a))) (q (q (w 0x199421b849302ed 0x1d2421283e3000e 0x1ff44d988050e3a 0x37425486430ff6) (w 0x56403f8671019a 0x1aa43d14007807a 0x10dc2498007007a 0x109432187fd1366)) (q (w 0xf8e14887f082ef 0x1940fb8ba11765 0x11220fbc0890d7e 0x25a421281770a96) (w 0xf403f86430ff6 0x83a0bbc1590ce2 0xa243b282b50d22 0x8040e48305055e)))))) (q (q (q (q (q (w 0x374319865903ee 0x1c344a4800709b6 0x25a450686d70d72 0x1d245bb80890ff6) (w 0x334011817703ca 0x1c7401e815900fe 0x152e3388643100a 0x1aa4388cca111ad)) (q (w 0x130c2a588cd108a 0x564003803d00fe 0xa7432c88d28a97 0x152c21b80211702) (w 0x5dc0f28b770dae 0x33406e800709b6 0x22403f8159084a 0x201438e8749007a))) (q (q (w 0x28344b487fd1366 0x1e33886430ff6 0x8a20bbc29105a5 0x1fc21284490742) (w 0x190c3fd89690112 0x24ac0ac80070996 0x237448788d085a7 0x1cc43f843a19102)) (q (w 0x1dcc1a6875b0a97 0x11240f0836f0ed6 0x140658b7716aa 0x20143a4842505a6) (w 0x133c32187fb12d2 0x56400384cd0996 0x182412b82b485a7 0x79410785490b7e)))) (q (q (q (w 0xaec64c8c7a856b 0x6bc35a82b50172 0xe9c1df83c700ca 0x132c26786e10e02) (w 0x56400384c5099a 0x1b6c21487e71702 0x1c344a484250a56 0x25a450686d70d72)) (q (w 0x2243a48b770ff6 0x8c0f2807f007a 0xad632188050e3a 0x1b5c15a839f0b01) (w 0x22416981e516ee 0x25a4402871d0e92 0xad632187fb141a 0x3ea169c67106b5))) (q (q (w 0xe821cfcb770042 0xe7c169c1e505a6 0x12745b686e30dce 0xad421b84930942) (w 0xf4044807f084a 0x201438e87490986 0x19c432187fd1366 0x131426684cb099e)) (q (w 0x10a215ac159000e 0x2db40008b8705a6 0x10f424984a1093a 0x1fc21282b50876) (w 0x1c743a484c30112 0x25a43fe89b3100a 0x133c33886430ff6 0x1c26284cd0996))))) (q (q (q (q (w 0x152c5aa400782b2 0x10a436381e10196 0x24ca15ac75b0046 0x1122169c0070d62) (w 0x75e02081d70562 0x5b60b68171031d 0x1094000835f0891 0x1d24044807f02b2)) (q (w 0x1ff44d988050e3a 0x63e32187fb12d2 0x198a1afc329172d 0x3940a28089031e) (w 0x1fec4b48159084a 0x1682214c0230c86 0x82c16586770d5e 0x1c943ad87db063e))) (q (q (w 0x2d1423f87f10e96 0x2ddc5aa81e10d46 0xfa40c78b810196 0x56421284290892) (w 0xb4c01e808900fe 0x1ff440688050e92 0x10d432187fb12d2 0xb8c1f7418f8046)) (q (w 0x234c630867716be 0x16241d183a510a6 0xf40c785831166 0x374003807f02b2) (w 0x190c3fe880d05a6 0x173c562418f886a 0x82e194869d067a 0x1de43638725059d)))) (q (q (q (w 0x135c26d8001074e 0x225415f820b12ba 0x252c46d885b127e 0x22403f8425031e) (w 0x1c0ac84c3007a 0x1fec4b488050e92 0xad2000c0230c86 0x1c3c1a6876f03ae)) (q (w 0x13843d387a90f5a 0x1eaa0c7c02312d2 0x2ae45dc813d0222 0x216c49282bf08e2) (w 0x1a243518aeb11b6 0x41cd839d031e 0x1fc0ac84250886 0x374003803d0112))) (q (q (w 0x1c743a487fb05a6 0x1b62000c643100a 0xafc1f7834104be 0x1a74598863b10a2) (w 0x75e181833c831f 0x63c42e887b057e 0xd343f8418f9156 0xdbc189876b031e)) (q (w 0x1407280cb16aa 0x1d2426180890452 0x24ac26e84df100a 0x422480dd02b2) (w 0x109432187fb12d2 0x12a2065c03d00fe 0x56416980010d5e 0x233a000c03d00fe))))))) (q (q (q (q (q (q (w 0x603f80010196 0x22544ae82bf0415 0x128c4a288db127e 0x130c0448b45094a) (w 0x1a8c49940cb88f6 0x1fc0ac803d0196 0x421b82d3000e 0x109432187fd1366)) (q (w 0x1fec4b48159028a 0xf8a065c4250c86 0x78c069418f8cbe 0x3224374839f0453) (w 0x12a422484a70946 0x22403f80cb09ba 0x1c743a482d3007a 0x11ec3fd8969100a))) (q (q (w 0x1ff44d98001086e 0x24ac0ac84250c86 0x72413682008003 0x2f2065c2a70672) (w 0x1944aa81af04ee 0xefc1e387b3013e 0xe9c10d824b1292 0x2b1436d870d086e)) (q (w 0x2e0435c849b0d8e 0x1b5c01080cb0a56 0x79415f832916ee 0x236c42d889512ba) (w 0x25a450686b11296 0x1d2438e86e11366 0x190c40287fd0ff6 0x133c26584cd098a)))) (q (q (q (w 0x22403f8159084a 0x406e8007007a 0x2f626184e2813f 0x27c05e83e90b21) (w 0x564351852b0f4e 0x845c084a7086e 0x1fc01e80890e3a 0x1fec4b48a0d0dae)) (q (w 0x1d2400081e516ee 0x190c3fe89b3100a 0x2e463d40bd884a 0xefc1e3818b031a) (w 0x10940b782bb0892 0x2e04370870102b2 0xf4044871d0042 0x25a450686d700fe))) (q (q (w 0x1d240f28b770ff6 0x50205cc643100a 0x217446e82bf137a 0x10dc02d80b9017a) (w 0x1c3425386a31292 0x1b5c01086b91702 0x1fc21281e516ee 0x406e803d0112)) (q (w 0x201438e8749013e 0x28344b487fd1366 0x2e649586430ff6 0x252402d84710281) (w 0x8436b86b90e1a 0x1c744b48a0d16ee 0x190c40287fb0e92 0x216c49281e5057e))))) (q (q (q (q (w 0x404f80b911b6 0xf4044807f01ba 0x2abc5a54001800e 0x1ff44d9843b0926) (w 0x213c00084250c86 0x3c3ec4007807a 0x124c00382d4813f 0x190c3fe89b30876)) (q (w 0xf403f84250d62 0x1e00081590986 0x1ff44d9850d0875 0x109400380cd0c86) (w 0x401e807f02b2 0x112412782b08003 0x1afc04d81e702da 0x1de45a289d50eda))) (q (q (w 0x26e3888844800f 0x21344668a7b10d5 0x8fc40a817e8173 0x2f60828303054e) (w 0xc7c29882cb0ced 0x11fc26b875b056a 0x7940698c3909b2 0x145bb8b5503c2)) (q (w 0x1c743a487fb0112 0x10ec2ce880d100a 0x64c3fe89b3086e 0x5641f484250002) (w 0x73464d82048197 0x10401f82910576 0x2e043748be303c6 0xd7422480cb01f6)))) (q (q (q (w 0x1fc212843b086e 0x1c743a4803d0112 0x25a43fe89b3100a 0x32e00081930ff6) (w 0x28644ea83151689 0x53453d81b2819b 0x56426186af0136 0x1fc24f84930172)) (q (w 0x154204dc0cb007a 0x32e126872303c2 0x1fec298859f031e 0x1afc0c988050e3a) (w 0x1c7406540fb8112 0x22435f8193100a 0x180417886768197 0x3ec174853b0196))) (q (q (w 0x258c402871d0082 0x1fec4b487fd101a 0x95463d40cb8326 0x10140f08a7f0576) (w 0x19dc357817102e6 0x1c743a4877908fe 0x203429b88050dc2 0x5642ce8af70f0a)) (q (w 0x63c04486bf0e46 0x32c0e687fb0a66 0x10dc55b80e501ea 0x129c0c987fd1366) (w 0x4212803d0136 0x1fec4b48159028a 0x3ee0008193084a 0x29fc00384d90eb1)))))) (q (q (q (q (q (w 0xfc33b82050d62 0x112415d860507d2 0x1a8c07d8be303c6 0x7342998537031e) (w 0x10dc07280f50196 0x109404d84a7156e 0x1d2401e808902b2 0x26cc40287070e3a)) (q (w 0x25a43fe859d101a 0x40c987fb141a 0x19dc06e894c800f 0x2f443884a7156e) (w 0x234c4cb82bf0392 0x1c2c1858910a6 0x26cc03f803d084a 0x64c3fe880d12c6))) (q (q (w 0x21241f640078002 0x93c393409b800a 0xa4415d81cd0562 0x78c02081e70892) (w 0x1db404d86bf17c6 0x132c2628af70e42 0x25a4402871d0e92 0x2f60c987fb141a)) (q (w 0x236a065c78b182d 0x251406580f58742 0xfa406984d909ae 0x39422481e50626) (w 0x10940028b7716aa 0xaea002c4c30112 0x15740f281770c1a 0x24fa065ca0d0a52)))) (q (q (q (w 0x39644a895d0416 0x18cc07dc4d10ebd 0xafc0728145860a 0x109406580f50a72) (w 0x20143a487fb0986 0x13643bc40e58326 0x2243ab80e509ba 0x1d54072414d86b2)) (q (w 0x93c06686d509b2 0xaec0e683e90562 0x1040f384490522 0x1db435f8be303c6) (w 0x14506871d029a 0xd64044835d017a 0x1ff44d9843b086e 0x1d243fd8969084a))) (q (q (w 0x1c0008193100a 0x33601e815900fe 0xaec0e6831b1699 0x2f8c0f180410522) (w 0x135c26d87790d7e 0xd6405e8005019a 0x25a421d843706ba 0x1fec3a4871d1366)) (q (w 0x10940c988050ffa 0xf4044807f02b2 0x2ae2002c0070002 0x3d205ec7ab08e2) (w 0x2e1c3ad80cb165a 0x133c26584cd0942 0xf4044807f084a 0x1424980070986))))) (q (q (q (q (w 0x20143a487fb02b2 0x301a065c0010326 0xf429c81590986 0x1424980cb193a) (w 0x2f2066c07f000e 0x2bac55e8111022a 0x1c221885b124a 0x33434480050926)) (q (w 0x2f601e80cb02b2 0x10414481c90551 0x25a4402871d17c6 0x26c35f40e58ff6) (w 0x39414e843d06ba 0xafc25287790eda 0x1fc212884d0172 0x11ec249803d0112))) (q (q (w 0x26cc4028749000a 0x1fec50689690ffa 0x136c06580010326 0x18cc1828159019a) (w 0x102455a4001817a 0x14843418667079e 0x401b89dd057e 0x124c26180bd060a)) (q (w 0xb5401e8159000a 0x124c261803d00fe 0x60ac80cb000a 0x3c002c0190f55) (w 0xde209840912ea 0x3c00c80150f79 0x22cc15f875e8137 0x1fc469803d10a6)))) (q (q (q (w 0x600380011296 0x8aa003c5b50bf9 0x5404f403d8602 0x14ea05cc01900ff) (w 0x183c4e240bd8a52 0x33601f84488197 0x1600780150009 0x39642680f11199)) (q (w 0x3d60e281c10559 0x53642b80f111ad 0x299c41e80f71089 0x5b6078884e82b3) (w 0x2c743c883fd0a09 0x6400a801a82df 0x2141b1401b801e 0x5ce2c9853a82e3))) (q (q (w 0x636319830504d5 0x1b1a0d7c4710871 0xf220d9c0e101de 0x79e4b189b30a52) (w 0x82e27484f30171 0x313a11fc40f0a41 0xcfa125c0e701f2 0x3ac42c424d898e)) (q (w 0x3ac42e424f90ee 0x3ac426425590f6 0x2f0c0ce426b90d6 0x44408a88fc853b) (w 0xad625688068563 0xb2e1128a5d1681 0x13c427384b3100d 0x109454c843c859f)))))))) (q (q (q (q (q (q (w 0xb56267895e85a7 0x201a174c4210a49 0x13ec40342f189e6 0x1bcc3e2891e863f) (w 0xd363a087471366 0xdbe4118b030cf9 0xe6e51c85b11131 0x1e721cec1b3074d)) (q (w 0x127c54d426184c2 0xcce2cc8332873f 0xe8625684b30031 0x22041d1c3291185) (w 0xf8e3178a00874b 0x24f21f6c30b10c5 0x7c21e44058ab2 0xcae196832a881f))) (q (q (w 0xcb62e6863b145d 0x201a15ac4b30569 0xc7a214c4e709e2 0x2fc44ab431f8a06) (w 0x6ac54d44359242 0x11ee2e4868e8873 0xe9223fc2f7060e 0x27a1d2c4c3099e)) (q (w 0x12cc25683a10f3e 0x12b41d0807e813f 0x12ac25880b880ff 0x136c01f80d28937) (w 0x1e5c096895f0892 0x201a01fc4250dda 0x27fc48f44a98826 0x1ccc39d89690de6)))) (q (q (q (w 0x94e129875889c3 0x149214ec63b0539 0x69441b44e3882e 0x129c0d08a9a89f7) (w 0x143617189648a07 0x2b22295c4150bfd 0x201c3358be7053a 0x147c29183cd104e)) (q (w 0xa7619484f50d3a 0x2ad2299c4e7100d 0x11bc5eb45378966 0x154639a89648a97) (w 0x31622c0c2ed04a5 0x10f22c8c36b06ce 0x26cc1518c91004a 0x300c4af402593d6))) (q (q (w 0x1e5c066812c8b33 0x2e6421d40cd8dda 0x12ac25888068b43 0x12ac1fb88068c03) (w 0x263456c851f0a46 0x12ac403460d9246 0x263456c851f172a 0x7a41b5873c8cb3)) (q (w 0x248c4c68ad88d73 0x2e5427488068daf 0x196632c89228db7 0x263432c86d70db5) (w 0x8bc10846599246 0x12840d68a9a8db7 0x1b2e36587408dc3 0x263a371c4730a45))))) (q (q (q (q (w 0x3dc43d46e785c6 0x1c3632a833c8dd3 0x1e7434086d10a19 0x109457f84470926) (w 0x143c365450d81e2 0x1a6c189897312fe 0x199431a850d0986 0x1436078862f084a)) (q (w 0xd74365ca0d0789 0x1a2c15188f70e66 0x1c3e14581d10a52 0x111a36ec1cf0db9) (w 0x2ec0fb471194c2 0x31c43458203078a 0x1c960f2828b03a2 0x109426681e50e21))) (q (q (w 0xf0c3b147318516 0x9421d843d0006 0x1d041b384d71366 0x1ae415c873d0e22) (w 0xa2c04484250e1e 0xc2438f400383ca 0x287c1a1886110be 0x137c38d820504da)) (q (w 0x16c15c87110e8a 0x1ae4392884f0282 0x37407b80f901ce 0x1cc44c681e50006) (w 0xe1458641084a 0x10ea398c25b0ecd 0x25a44ff84471652 0x1d2e21287330e76)))) (q (q (q (w 0x21bc3aac30b0379 0x18bc1da86190c6e 0x7444fa843a876b 0x3dc49484930eaf) (w 0x2b641da8b2b1046 0x186431b88511236 0x18bc320898d0ca2 0x27fc52043b58516)) (q (w 0x194e329886e8eb3 0x1d6e428857b1505 0x12841898c930ca5 0x13341458aff0b32) (w 0xcf418985988ec7 0x1d8c07b86530616 0xc1da84cd0eb6 0xe145862f084a))) (q (q (w 0xed63688a07109d 0x2634266895f0f3a 0x18dc317857b0c9a 0x190400182c510a2) (w 0x123c1b98ab48ca7 0x60c34081bf013a 0x123e18588431892 0x149c62d83730ab5)) (q (w 0x8cc427853b091e 0x1afc36e8723053e 0x78c3a486d112c6 0xc6c3ce879703be) (w 0x16644af8711062e 0x37407c80e702b2 0x19344c684cd0ca6 0x22431784250af6)))))) (q (q (q (q (q (w 0x18dc320828b0536 0x194e00182c510a2 0x15540ef83650e79 0xcc0bf47638aae) (w 0x3e4392884e8067 0x39c212828b0d72 0x7dc4ff840e8ecb 0xa8c10082030e76)) (q (w 0x1c6464083170dba 0xa2c04480250e82 0x2132012c70f03ca 0x13344d9898d0b42) (w 0x2ddc38887410986 0x1ae43208765004a 0x194c0f284250516 0x1662001c003058a))) (q (q (w 0x7de51783130986 0x18d442885cd0d32 0x564185898f18b6 0xa2c332862f0536) (w 0x1f0c38e86ca881f 0x14a40e8853b0f96 0x3e420785a18516 0x18bc18589bf0b26)) (q (w 0x103e14d8159109e 0x20f4329c30b131d 0x1b2e21d8a410926 0xc240478ad90b61) (w 0x26344c7867d0662 0x10ec3658493109a 0x190421283b50f26 0x18d433288430c5e)))) (q (q (q (w 0x2f542c986cc876b 0x74442b878f0f92 0x2634427857d0d96 0xed450a83e30eb6) (w 0x19943178641084a 0xc42e840f076b 0x1b2e23a837c881f 0x16c22f6c5ed0f49)) (q (w 0x1a042f8823b096e 0xc2c50f89930cae 0x186431a887b08ea 0xb1431786710d96) (w 0x8ac2e786988be3 0xc2c43788610e5a 0x17c236ec6650612 0x164c3fa45f181ee))) (q (q (w 0x1a5c2f28c3c8eb7 0x263c25d83b30906 0x199431789bf1472 0xd742c985a08bcb) (w 0x14a40e889fd0d9a 0x186431a8c55126a 0x17c431784250d96 0x5da001c003081e)) (q (w 0xff458e440f92da 0x2b1a2f8c6650d32 0x1894523867f0afa 0x6341538c4b0196) (w 0x18bc42282c1060a 0xa9e57a85b0831b 0xf5c32b86cd8afa 0x312c340867f138e))))) (q (q (w 0x1d96162862f0c82 0x126c35d8b951101 0x1d2435688cd06de 0x235c0f289bb0faa) (w 0x195c2be88dd119e 0x1d9418288d1138e 0x1b2c30c861f0c6e 0x190406e818d058a)) (w 0xc6c0030c5e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8121024599),(1,76473745046612743601692696),(2,1135026966690889852),(3,1085495067505197167),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,981897982155915292),(16,1333122666856620037),(18,21103644626026187596131781434952269830),(19,99512312578073),(20,66498889919007499012456581),(21,846777897163235461),(23,1044953874766020741),(24,8154397711225463095432),(25,6936718951975306297477),(26,76473782548131927001776290),(27,1135030815786934396),(28,1044953874094530696),(29,1135043453593067613),(30,1148522921024987298),(31,69122431909309408410848387979232354324),(32,103374078517964625997496327),(33,1788082988123422745),(35,999917878961578119),(39,8560329700476840444040),(41,972878685790216327),(44,7932847631706153353351),(50,19948161548430509430849540),(55,936845490053587077),(60,76473450466207301819949201),(63,68010231742057156204273716),(64,936845490187804807),(67,9408961006405741690977),(68,67),(69,9076798002144061571207),(71,77078356160951919157158050),(73,77078097870501145153880262),(75,4683326650489069047411050351887272877389676561),(77,1035947774888738918),(78,42041825443648048303734247538453610658),(79,631417430341140528743518019636),(80,8043748802220791185540),(81,1144011620587798544),(84,74961444515344891086233720),(85,860238108510330900),(86,9076798003793396162710),(87,3468267136524231106586),(88,196819494412367),(92,981897982156111924),(93,2941239),(94,13134568226422474448932),(95,860283745827127432),(101,1112492474403037332),(102,15348082927575582801927),(104,127008022667411),(105,262474119257666047147430658054),(107,136903627571381),(108,9335174031759163982005),(109,7932901679850289528979),(114,1008905282778824725),(122,1098979476296196244),(125,1139544858761298101),(134,1139534415280054460),(135,98966516703367),(148,3394570222325865807880),(156,153933305774087),(162,16980050101),(163,1085494518957662374),(164,2474681780119004701627357191184404),(165,8892371093803612373128),(166,1080962876816883733),(167,631423777865780787002555490461),(171,123709487833223),(172,98966516727829),(173,1085491220154384599),(174,169328817643540),(176,1148541614803255455),(178,123709958094993),(182,83569595031573),(183,631425893670441575936614187166),(184,887295447986708612),(185,13135149190774271000612),(186,85839452097665674579779604),(187,15238406774650147659814),(189,9076798003793396162695),(190,1035950524204638342),(192,1071984270166999255),(198,628950013702019792392356560917),(199,1860055372158091323),(200,108312969494662),(201,25233924197),(203,1121531563521933537),(204,1878068121400131637),(205,8191210155471250104470),(215,1013394038865428615),(217,1842008533156143110),(219,6287809440369762403201131292540932),(220,1040449725516685462),(221,1085491220154351761),(222,9335178535359395365021),(223,139104395829405),(235,104465954152605),(237,11544076420),(238,12080947332),(243,15385052988466640076877),(245,12819161239),(246,15436464295),(247,15436406918),(251,77078356160950269955989554),(253,1117025213370474616),(255,12987449133546267705376),(260,1148555360108077246),(261,8302039248048468779060),(262,544992731664162836),(263,1612349146718330950),(264,37480611392548597035008028),(268,13208337187768711503919),(271,153933305774085),(273,936845489785151630),(274,102266259734690),(276,262474119257666047147430658087),(277,140200551743650),(280,1022661794320878137077052096562),(282,11879620740),(284,972878686729740421),(286,9002839869819446263940),(287,1085491220154384591),(290,15906357421),(293,262463237744585288282276012038),(294,1085471976418918562),(295,1116978479696379925),(296,13208332683066888069164),(297,38085074311364760010285086),(298,1144000077460652053),(300,828761848111423633),(304,188567922049032),(305,9076843046387410583686),(307,1080995317645164735),(309,1008892088639291413),(316,1148550411634589911),(332,102266662445202),(334,77078171666480789948981368),(339,1080994216388559032),(344,9150301217023463555192),(345,1148550411634450608),(346,9150598491985956544632),(350,136904701657303),(357,631406246227570903356657623197),(358,170428396429350),(359,77078171598925696362324088),(360,77078355863643419344011294),(361,391850553124266004),(362,188022998622239),(364,132506252460252),(365,1013431976714764493),(366,136904768757944),(367,1148550411701575856),(372,1085491220020134033),(376,74961702855362755492569208),(379,103915527094429),(382,1139514621721690274),(383,1139514621251829917),(390,1139543211641315501),(392,1121523314164293729),(399,9408956492908697215096),(402,123709957996637),(405,77078097884006442517938335),(406,1148557008704356559),(409,2535581007852476998544656895000622),(413,77078356160951918754439330),(418,80273342496835),(422,93997893635188840680595476),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(429,67102061277488331534614556),(431,1148550411634589855),(433,13691822212),(436,19931742246),(438,1468220762757849094),(439,76473782561672415651004632),(446,1139547611432943769),(448,1035945575865442438),(449,20804182054),(451,972878684850643080),(461,77078356174464370662146220),(462,262470492037476332790977044486),(463,4612122912673367269396),(464,1013431426018943123),(465,1148555360644874399),(466,631424987086559104494945886260),(467,15053020595190753755202),(469,923326993851793540),(471,20805312565),(472,932334193106534532),(474,631425893780797709176883314708),(475,986377388634980484),(476,8892402629996791070865),(477,119860593524899),(480,1144034165945630846),(482,886454532439467931273647128580),(484,107606942200102012205023309),(485,1044953874564694152),(494,8707854109071897624645),(496,12064648055249806393410),(497,1148557009912398008),(498,76171551115762207072157726),(501,65289927291495658212761735),(502,1139514621653581852),(503,9408686253838492180628),(504,129661352860747545828704270),(512,4169428086950012788744),(514,74962182511230070920511590),(515,163279624413192),(519,1860040527677186086),(532,9408956494009484279928),(535,1148550411634450594),(538,616567892894381771112538046560),(540,3394570220676598366225),(546,170428463357961),(549,17614238573116594006839822205619388460),(551,1148554810352263352),(556,999917878962077846),(559,123709488226454),(573,77078319244940824859238572),(574,186923352809492),(575,631425591254555244393774989469),(576,3837138961006569136136),(582,1085491220154384529),(583,42041825443645328183697052241786732568),(584,66527433310258),(587,414365252726267929),(589,9335065932723052249140),(596,9150598490336890830968),(606,138553499295900),(608,62871669684270893469147278),(611,132503634845858),(612,107599010140684363347304501),(616,1098981675520925859),(617,138546988744801),(624,93393430725381526093242388),(625,1085491220020134093),(637,9150233644879191466009),(639,7969961827575153287318),(641,4612055330641208877076),(646,77078356174383546288742425),(648,9298163434072474353694),(654,8892402629995650343087),(661,1085497268139303088),(662,1884387),(665,77078171598925695356076152),(667,68010231796101449700802584),(668,684616420914790424),(670,1603338648727339013),(671,18858000422),(677,136905372737758),(678,8892375602351109079176),(679,972878684850667655),(680,154485410668569),(681,2924887),(684,1071984270166769830),(686,196819964190821),(704,311998672742772290377899892766),(709,13208422760010325221414),(710,1468216364241313798),(711,18790686725),(712,2150190460839210870385628521054212),(716,51682885484594),(717,1148555360645005502),(718,1878069771070382157),(720,3984965150914136940548),(721,13429788193594314162220),(726,138554573168844),(727,138554573168812),(728,131957301805228),(729,138554371571884),(735,13503584177088541343790),(741,38387195256955054806212625),(745,1080995317645164718),(746,1144045712428351662),(749,11363649242107861958661),(754,5172640921855763479085751308091548),(758,9408947495606993428642),(760,1148557009710866622),(761,454897650782060564),(764,1013428677374435525),(768,9335169517714511872120),(774,76473708752168220023848984),(781,76471568668613908597285009),(782,11363464594523139842073),(802,153938137653265),(803,1112492474403037317),(809,1148557009576755357),(810,105014904504479),(811,136904768684216),(812,9335169481423849259032),(816,828759099332354205),(817,30225949706249592599789572),(823,74357940935341591244529842),(828,1135033556780458077),(833,139104060407996),(835,1540284404713701407),(837,1337638915230441525),(838,132503903371409),(839,9298244511517264707756),(846,140203706269886),(847,7785255666367503343748),(860,463918595878305799),(861,170432825442335),(862,1769950938648330244),(863,1787965337157812228),(864,9408979020801566482594),(865,15237379929192672763923),(866,1823994134176776196),(867,1842008532686258180),(868,9408947495606255190178),(869,139104933036185),(870,9187546029925839896760),(871,9335043396581295628436),(872,3547445),(873,186925366075460),(874,1769972931565568044),(875,9335169506712616697880),(876,103915996954786),(877,37480611392548597034950684),(878,9408979023550210687004),(879,9261364504478491115668),(880,436894245778038804),(881,1121520017173250201),(882,14499618272979467206722),(883,1148557009576755261),(884,1144000075715223573),(887,3449113),(889,3514649),(890,3547417),(891,9298244511517264969932),(892,8302039248048467902494),(893,3416349),(894,12617973823),(895,3514653),(896,3547421),(897,12348547133),(898,3514655),(899,3547423),(900,1085470876638658719),(902,846777896559460511),(903,4685941425715099901972),(904,423386199231971366),(905,846776246755074196),(906,105015844151461),(909,3481897),(910,3547433),(911,828759100003467423),(912,14942340130748496445506),(913,1783483730447679532),(914,21103644626026188297108056235780915204),(915,1819512527466643500),(916,1842030525603495980),(917,1616849444052189192),(918,139100905914530),(919,3088743),(920,76473561092630199561232546),(922,2531609),(923,3121461),(926,391858252256002086),(927,13134568226422339821604),(929,3449143),(932,3547447),(933,1391735994411835412),(934,855785096418181265),(935,1139534415682314388),(936,3350845),(937,9408924972660920287408),(938,1139548161054613661),(939,3726656679138581430292),(940,1932097571959250973),(941,107605762207461694702526484),(942,8265123243004034801777),(943,139100570427554),(944,1148521271421845649),(945,609138438975003871652071751730),(947,76473561092628549555568802),(948,3187055),(950,3252551),(954,14832672917),(956,14610298737421724516418),(957,1878068121400131634),(958,139102919237789),(959,139101979844796),(960,80273342496875),(961,132503769120913),(963,8855265917228494487568),(965,103915996545052),(966,37783433323419794349195284),(968,1148557009711120574),(970,102266460979345),(973,1535760461839351828),(975,1148541615004549255),(976,80273342496868),(978,9408947495607328972962),(981,1134987379439861884),(984,1080983771162443888),(985,1148550408480137378),(986,1143994578694602878),(987,15436030057),(988,1080944183911415920),(989,963850593599782998),(990,1035908187637710950),(991,684627416702812184),(992,1008886589873487968),(994,3514711),(995,309521885896220999690804895773),(996,3481957),(998,33249297426095924404682790),(1000,3481959),(1003,227055460081702),(1004,810728206269186100),(1007,657604719426961424),(1009,1013431976446255249),(1013,3481969),(1014,1139511872942645421),(1017,75264671878220008560951321),(1018,107605761626497342771732500),(1019,1085494518890045575),(1020,9002839869819446263945),(1023,11879637126),(1025,1148550411634221218),(1027,1117012568181407864),(1028,10957852425724613115940),(1031,1860056472676524133),(1032,117653515968549),(1039,9408839377875090268317),(1040,8276064949556856490546619770060866),(1041,9335178535360402260172),(1043,140201759989950),(1044,4464580473187864035348),(1049,846778996876394641),(1055,1387164214124494868),(1056,12349472829),(1059,9371954918370355814558),(1060,59489240613398294120775651435850285060),(1066,1116997173810462872),(1075,188022327394323),(1081,1148557008301367453),(1086,841831266974935051541877407748),(1089,76473560916982665657426068),(1090,711649014467035166),(1095,10920940892387996278801),(1100,1148557009912430780),(1103,8855473082259450224692),(1104,1148557009912266936),(1106,13208413748962578186278),(1108,13208413752811003355174),(1110,1148550408748392593),(1112,9187550532977523703905),(1114,841883855100527848321420828692),(1115,123709823844559),(1117,1121530463137751224),(1119,1148554810352263394),(1121,1148555360644874430),(1124,1080990362527146085),(1130,14462814841979846115358),(1136,8892344075504718643407),(1138,389300641935232441916208542080817074249745),(1139,1067480669532848326),(1140,34088887427092),(1141,153935184920601),(1142,11400574283493642354724),(1143,9408974517204690936015),(1144,797206959945982005),(1145,11400641839687277518884),(1146,140200082014383),(1147,257522057164172478927826354196),(1148,8744693536429454794888),(1150,1116972980930379896),(1152,9002857885867424759941),(1154,1098981675722277045),(1174,4464580477586380333081),(1180,12752224305),(1192,8892371098751481725124),(1199,22952001623),(1200,76473782561661418252648610),(1201,3416421),(1202,169328817643545),(1203,9408812373322977894598),(1204,3383639),(1205,13209264929842041241638),(1206,3383607),(1207,1044953874766069958),(1208,279252316102795284),(1209,34088417493017),(1210,123709689569415),(1211,140203706269907),(1212,18858360919),(1213,1085491220154351823),(1214,227055460081726),(1215,20804255797),(1216,1531292599292977172),(1217,9408852906269715611798),(1218,134702322122872),(1219,1139546511787262172),(1220,828759100137685149),(1221,13208364209916567396422),(1222,119305065463832),(1223,1148557009576755388),(1224,69823657410009289765077124),(1226,77077913186856835860447374),(1228,24093073512),(1229,981902380337037398),(1230,140204712886453),(1231,9076770979996205637767),(1232,423386198426812436),(1233,1139547610493419735),(1234,1148541614803320991),(1235,136905574113496),(1236,9003020033042101878880),(1237,119307280056406),(1238,1148557009375109293),(1239,31435871780660140451610662),(1240,2548021),(1241,3416405),(1242,1878030185027371028),(1243,1040450275608510614),(1244,1139547611432943800),(1245,1612358493171146853),(1247,1148557009576886460),(1248,9408911461862038323398),(1249,136905372663992),(1251,977380085454536756),(1252,1121530463204991192),(1253,132506252443864),(1254,169328347742228),(1255,136905774579798),(1256,136905640345652),(1257,139104060145843),(1258,262470492037476332793191841836),(1259,8855450585157538005104),(1260,139104663568436),(1261,1148550411634393254),(1262,139104999932085),(1263,140200082014367),(1264,9076901584935490994326),(1265,3088693),(1266,423386195876323348),(1268,136904701575303),(1269,3416373),(1270,139102986592444),(1271,1139543210634739869),(1272,1265544484197122068),(1273,139654890127481),(1274,1535756613347213332),(1275,3025572302003441532948),(1276,119307280253014),(1277,196268329041940),(1279,3514709),(1281,1134990675491397656),(1282,139102985756733),(1283,169331569106964),(1285,1819512526996881452),(1286,3383655),(1287,9335065933273479381197),(1288,13134550211474074665013),(1289,262463237744553761985037221892),(1290,1148554810553467064),(1291,1148550411231420569),(1293,1139548159779184797),(1295,139100570386589),(1296,9076811514592278274246),(1297,169328817643556),(1298,77078356133924276226678990),(1299,3837377663882857152520),(1300,1333122671218917384),(1301,972878685119127685),(1302,1842008535035191302),(1303,1148557009711120606),(1304,13134568226422474448964),(1306,132503500660909),(1307,12618144956902162448454),(1308,1148557009576632508),(1309,170428463489062),(1310,2810167),(1311,10920940921526195453990),(1312,1531277205123276829),(1313,9187582014187469807640),(1314,16711999669),(1315,136905708339381),(1316,1080947481976250392),(1317,20805312550),(1318,9408979022452847386812),(1319,1080981566836711510),(1320,1080981566702493782),(1322,11678310534),(1323,132503903371439),(1324,12617900199),(1325,1080962875004821556),(1326,1148555905367113890),(1327,20804591666),(1329,1085498367650930864),(1331,98966515687445),(1332,186923151155220),(1333,20804591678),(1335,1139548161053663293),(1336,10330415389651463372805),(1337,169328347742233),(1338,1391629878721413128),(1339,1387137825643986969),(1340,571986291881926681),(1341,120958427046041),(1342,8117414155483744444549),(1344,1148554810553671896),(1346,279244069765586952),(1347,36875853429412795251048468),(1348,138546787033125),(1349,136905640345637),(1350,2810165),(1351,169880385634374),(1352,896264158159601689),(1353,24092590118),(1354,391851652635893780),(1357,414376247842512916),(1358,33249297426088229769625638),(1359,963849490866053129),(1360,7674638263315883761806),(1361,32039596730626465721270276),(1362,8117553784115361456276),(1363,136904768757913),(1364,9187586568371679199385),(1365,16712007833),(1366,307042983687456031321362907180),(1367,1531292598621413396),(1368,1531292598621413401),(1370,981897982155882520),(1372,118759403757701),(1373,1121530463808970936),(1375,1080995314960629904),(1376,1121520016703291573),(1378,103915996954748),(1380,1148555360443572383),(1381,9335165022359006937269),(1382,1112492474403037348),(1383,544994935452770340),(1384,1035945575865442455),(1385,73752444818694071368491141),(1387,114852565098909483380998204),(1388,139103322177741),(1389,1013428677844271263),(1391,7969930300728494063748),(1392,1612345848116297798),(1393,1085491219751690447),(1394,1013428677374484637),(1395,1013430327178879133),(1396,14093884489946221756467),(1398,7969930297429825101957),(1400,1121528813870317752),(1401,1121531563521802421),(1404,75564874335441879278280861),(1405,126458199326803),(1406,16643924073),(1407,51683221233684),(1408,1148553160883462334),(1410,3166850113202627131669033295454382120826470417),(1411,9408911461862038323366),(1412,8302021240249378193558),(1413,16107118697),(1414,140200350449823),(1415,1148555360443285615),(1416,227056533954661),(1417,1139547607070425236),(1418,8117414159882394960005),(1419,1139546508028739765),(1420,1071984270166909094),(1421,1135039057157390385),(1422,1148557009710989502),(1427,1531292598286065693),(1429,136905372737720),(1431,5172623587369781914494649096257638),(1433,139653010104420),(1435,9408965512754818957487),(1436,1148554810553598168),(1437,101167217901725),(1438,9261373529272213880982),(1439,119860593524836),(1441,1139542662220849300),(1443,1044953874765512775),(1444,1116994974048518160),(1447,1468220762757849127),(1448,170431214927879),(1449,1261037034802487321),(1450,20804255763),(1451,1148557007630352543),(1452,1148557008100319422),(1453,1148557009576493165),(1454,76473782561672415382306988),(1456,1148538315999994054),(1457,77078171589914098054824056),(1458,1022421581635739802),(1459,1139544860908814523),(1460,9408947495606859612358),(1461,414365252726235156),(1463,140204712845471),(1464,1144031960680374358),(1465,1148536666665402575),(1466,9150589481488032718968),(1467,20804059155),(1468,1148548761964372158),(1469,20804157447),(1470,1148550411634622679),(1471,1531279404817391621),(1473,107599010140684363347304516),(1474,20804591669),(1476,981886983952621719),(1477,136903627546777),(1478,12617908287),(1479,123709958062287),(1480,1135043453593198689),(1481,29058981941),(1482,123709555335327),(1483,1148550411634589886),(1486,9150292209824074612856),(1487,33853833920188962826453008),(1489,1040453574210543826),(1490,13429788193594314162225),(1491,227056332455986),(1492,1396143375564267558),(1493,74357535061933774001586313),(1494,7969822189595405648007),(1496,7969961814929628668051),(1497,1783483730447704081),(1498,1144031963700273247),(1499,139104060448925),(1500,972878684850651271),(1501,138554572218465),(1502,10920940921525859721221),(1503,170427658051593),(1504,31433842359558615108583432),(1505,131957436235919),(1506,423388948346609693),(1507,1148555359906750654),(1508,140200350515359),(1509,10920940892388130496529),(1512,1148557009912316094),(1513,1085497268139466928),(1516,132506252460247),(1517,1085491220154261661),(1519,153933708468241),(1520,3088695),(1522,9076870068535266394319),(1524,20871626839),(1525,51682885484597),(1526,1148554810553540792),(1527,1135030259923492960),(1528,9408961008054606168217),(1529,136904298971356),(1530,140204444549301),(1531,1531277204183556121),(1532,8892375597401964159112),(1533,227054990278726),(1534,1121520017173348505),(1535,1148550411030347951),(1536,1261025489527668753),(1538,1148555360108077278),(1540,8560329705974398500998),(1541,132506252443801),(1542,15680227915793647288358),(1543,140202833838287),(1544,77078245480486929828659406),(1545,1121530463808970968),(1546,9076770979996205965462),(1548,66527433211942),(1549,631425892711165841506279620694),(1550,8523368657784919343254),(1551,51682885386278),(1552,139104060407965),(1553,136904768422041),(1554,30830486412040401280090116),(1555,15385071003414905135124),(1556,1040455223679320279),(1557,1540281106178916383),(1558,1085498917742166204),(1559,1148557009174192318),(1560,1148557009375518910),(1561,1148548761964232863),(1562,136905573982361),(1563,32644834507279760959520804),(1565,8855504629451168391316),(1566,77078245493997728710770894),(1567,140200484135007),(1568,1400686560898859058),(1570,170432825565215),(1571,136904701649049),(1572,9335133486166498844820),(1573,1121499673456427156),(1574,9371954918371362455710),(1576,1148557009912447198),(1577,9335174032859279843512),(1578,136905774579814),(1579,1008926177124515936),(1581,9335047910074916995096),(1583,11678310551),(1585,1540300897388216351),(1586,22885687349),(1587,15238406781248694181926),(1588,15976740414958695407654),(1589,1697917539638370342),(1590,66527836307559),(1591,136904701575352),(1592,572013784303312944),(1593,4464580490780049965076),(1594,13134550210374361653293),(1595,311994743918519647700338982956),(1596,18777597050402363529304283675741339692),(1598,1135006070667681844),(1599,1400675013476393010),(1600,170431215026229),(1602,544992736429195317),(1603,860254056261410869),(1605,66527433646142),(1606,1387164214594281522),(1607,1139532208471277596),(1608,841829452885112229320869330948),(1615,906280312266837836901995102254),(1616,132506252460185),(1617,1139543211976663193),(1618,1643850149081956356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754596 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193c4c6857d1491 0xb0431786411372 0x21141608305162e 0x235a3b2c6710a72) (w 0x10ec2be8789101e 0x233c46889c70cae 0x124c31b8641162e 0x109430c862f0d02)) (q (w 0x2c5c46e476f858a 0x1dbe36582c50ede 0x124c250836f1199 0x151c3e789b30876) (w 0x233c2be8529113e 0x23744e381e50cae 0xc2c182886311a2 0x1b2c30c86370ede))) (q (q (w 0x10940c68765058a 0x636001862f0c82 0x1b2a1b7c30501f5 0x97c1a047658c6a) (w 0x1dc6115876f8d32 0x63434487650a71 0x2902001c0030ce2 0x2bfa0c6c0f713ea)) (q (w 0x3c426689e50a26 0xc4c57482b68a27 0x16d42e2872d067e 0x2094142841f0bfa) (w 0x1d2437a88170c8a 0x226c4af879d0f8a 0x144c3b2c57b099a 0x144c46b47738006)))) (q (q (q (w 0x1dce00187730eef 0x9fc3348b5d0ecd 0x1e1619f879504f6 0x15ec52386ad0ee5) (w 0x1dde35687768ee7 0x1b4409681f314e5 0x257c388879d0dea 0x1e8e07884250516)) (q (w 0xa3d3c1b11801 0x15f452347a98a26 0xa1420f80068f5b 0x19142be88250a8e) (w 0x1f5c38886eb0c12 0x257c3cc87d103ca 0x10943d688d1000f 0x1e1c35d88908fb7))) (q (q (w 0x1bac3ce86450e92 0xb040f287d712be 0x133435687771276 0x182460687988eef) (w 0x227c0f2871112be 0x1dda3f3c42511a2 0x1dcc3d484cd0fb6 0xd6421e47738006)) (q (w 0x1cec4f589ff007e 0x744539403f94e6 0x1dde3a0834d13d6 0xfa3f8c0f112fe) (w 0xfe078842503a2 0x29cc37a81f30259 0x257c27087110f3a 0x203607884250516))))) (q (q (q (q (w 0x1baa130c26112bd 0x7cc394812d0462 0xc6c15c8a730396 0x1fc41a684e1062e) (w 0x7ce07884250516 0x20320cbc57b032d 0x1c3c01f423183e6 0x3c43d184d703e6)) (q (w 0x291c46641f38112 0x1d7a406c57b032e 0x2334453880f8582 0x2ddc29e8590902b) (w 0x1f3c3a4896303ce 0x2a7426b85290faa 0x1f9c46781e50aba 0xb042be88d1113e))) (q (q (w 0x205423789b90c9a 0x7cc3178425101a 0xb041b748158112 0xc3b9881486df) (w 0x234400387e68ee7 0x2c5a003c4cd084a 0x1c3f3c2c1060a 0x1ea43b980030c6e)) (q (w 0x137c0d089e4800f 0x7ce0f980028f53 0x2bfc20484c30a45 0x6f4249849b14ce) (w 0x6f6237862f0d02 0x82c5ca849b0a3d 0x82e440846f15b2 0xc2c53388630f52)))) (q (q (q (w 0x18643f388cd037a 0x137c18e8598837b 0x1dcc0de8002902b 0x22d2003c1f3000e) (w 0x29cc39d86f313fe 0x1e8c286893503a2 0x1fd20dec0f1084a 0x1e4c3c786d10f92)) (q (w 0xc00381bc83e7 0x23741828c4a8ee7 0x1e12312c6250cca 0xb4444085d70652) (w 0x100c47c42d19136 0x145419a822b00b6 0x6240d3816f025e 0x1ebc322882505a2))) (q (q (w 0x12bc3ce89690dea 0xe9444d8a67088e 0x109422182c111ba 0x1a04249867f0a16) (w 0x5be06e86250c5e 0x15040b7857b0c9d 0x1d2452542d18c5e 0x111c1cd879d048a)) (q (w 0x23741d281e50fb6 0x19fc21282c102de 0xb4431780dd0c4a 0x5be00180070ee6) (w 0xf5c0b786cd0c9d 0x189431786810cfe 0x5be003877301ba 0x5bc185830514cd)))))) (q (q (q (q (q (w 0x2314407416f8006 0xe9457f462591ba 0x15ec59d85e48d9b 0x1eb41cd85e58476) (w 0x124c36682c1148e 0x142c31789bf131e 0x1284366439b8cca 0xe6c185830510c6)) (q (w 0x1c0b786250cca 0x17942d8416f8ee6 0x23722f2ca39137e 0x18d40de86cd8fce) (w 0x5be003800302de 0x65c4b68a5f1281 0x24d40e88a730e66 0x1e8c2618b1d124e))) (q (q (w 0x1fc4189828b0c5e 0xc0b780070112 0x1d5631787548ee7 0x25b4506836b1091) (w 0x13641ac835d11a2 0xb4c40686eb07d2 0x6840958a9513ca 0x22043aa886314ce)) (q (w 0x18bc46688cf1592 0x18941b786650112 0x1c00182d38c5e 0xae21b7c77302de) (w 0x1b34312c28b0eee 0x7943aa887b01d6 0x18d462a8903124e 0x1c001836f0c32)))) (q (q (q (w 0x258c3ad400382de 0x1e743cb86830da2 0x109457f84470926 0xa9450287f4800f) (w 0xdbe078862482df 0x26fc19e823b0455 0x234a312c30b143e 0x1ab428989430f5a)) (q (w 0x143442946cd90a6 0xc36586cd129e 0x291c19d85e48a1b 0x143446982c1060a) (w 0x18bc36586cd129e 0x143628580031166 0x29ca2f2c47306f9 0x1ccc3a0812d177e))) (q (q (w 0xa2c5d3877b0dd6 0x1b2e07885870b12 0x1b362f28853084a 0xb043adc46f1371) (w 0x1b344694773923a 0xc286891d0ee6 0x1b363cb84468a1b 0xb0406580dd0875)) (q (w 0x234c18289dd0926 0x133436689b30332 0x18642c38589084a 0x2fca065c635129e) (w 0x1e24261843b0926 0x66407b8ba70d9a 0x161c2c484250516 0xb0431780fa8b0f))))) (q (q (q (q (w 0x161c4698589860a 0x32c48e875510e2 0xe001850d0c32 0x32e1b985c30ab1) (w 0x123c2b88c5b10ae 0xe4a286c561109e 0x126024855986c6 0x215c52a840b0012)) (q (w 0x316c25b831114b2 0x213c247850d0ae2 0x1584317864f058a 0x193c16288510616) (w 0x213a188c5610c5e 0x564188848f8ace 0x193c1628a4701ba 0x272188c5610c5e))) (q (q (w 0x10ec18583650926 0x25a44ff883d146e 0x1ccc39d818d10ae 0x109450381d10ae2) (w 0x193c162828b1086 0xc18885610c5e 0x193c1628851109e 0x123c00185610c5e)) (q (w 0x1584317864f058a 0x235a188c5130006 0x159c2b888d10eca 0x193c1628845119e) (w 0xc442b08a470c5e 0x200c16f43118006 0x15c462d885110ae 0xc2c427898f0ace)))) (q (q (q (w 0x210c42e83b502b2 0x158431786710a72 0x169c11543b58006 0xc440de83b4891f) (w 0x291c317864f058a 0xb420dec0030ac2 0x234446e80eb0dba 0xb460018561148e)) (q (w 0x27940d686dd0735 0x237433283a505a2 0xb460018561148e 0x6f41688567119d) (w 0x193c1628311076a 0xc2b0862f148e 0x29cc29a843c837b 0x1e743cb86d11366))) (q (q (w 0xb46078842512be 0xfa188c6411319 0x22401fc2d109ae 0xe6e23788cc85a3) (w 0xe6c16880890461 0x6f4523864d0622 0xb4600185610c5e 0x159c04482310735)) (q (w 0x193432082d1131a 0x158431781bd148e 0x1cd409642318006 0x7440fc8a7305a3) (w 0x22416980f106de 0x8c61188003037a 0xdbc27081f514e5 0x8c4169c08901e2))))))) (q (q (q (q (q (q (w 0x1584317864d0622 0x8c44678003037a 0x6f4523864d0622 0x6f600185610c5e) (w 0x18dc2b08aab10a1 0x8c60de80030ace 0x213a1cdc2c5109d 0xe6c2b0865708ea)) (q (w 0x2342118c2310006 0x18dc62a85130fce 0xb0401f88d08737 0x31541cd891b05ba) (w 0x22431b80030ac2 0x235a01fc231037a 0xfa16ec8cd1656 0x233a01fc0030ace))) (q (q (w 0x8c401f82d30fce 0x2aaa01fc1bd0006 0x1b2c46941bd8ac2 0x8c62128637148e) (w 0x8c449b85671255 0x158401f81bd10a6 0x17a43b140038006 0x31d433485270cfe)) (q (w 0x1b1414f84c70e4e 0x39c3688963067e 0xc5c18d81e301f2 0x1c3ce87970626) (w 0x13344af85990e22 0x1e0e8828b084a 0xfe618848f137d 0x131c0dec5c30bf9)))) (q (q (q (w 0x199c334880703f6 0x1c4ad4231917a 0x63443b830b007e 0x74414588bd084a) (w 0x1e00082bf11b2 0x21dc24984c31789 0x328c605841b0a46 0x2240038923131a)) (q (w 0x442c82bf11b2 0x30841898c2c800f 0x201c26684af0b32 0x1d8c2e085c312b6) (w 0xfe0df830b084a 0xcfc169caf9098d 0x63401f8876862f 0xafc46c828b084a))) (q (q (w 0xfe4131403f8c26 0x12ac3fb8ca1100e 0xfc4918c0b0962 0x744003803f8c26) (w 0x442c82bf11b2 0x1562003c0030af2 0x98c1fb800900d6 0x12dc40383730aaa)) (q (w 0x1d2c151439b895e 0x3dc5a18876876b 0x1ab44a944e181ba 0x17340fb85f08a1b) (w 0x144e28681f792b6 0x201c49e86ad03ed 0x63443b84af096e 0xc21281d10516))))) (q (q (q (q (w 0xafc46c81f78002 0x14d6001800110b2 0xf3c2d883af0489 0x10f44b683570722) (w 0x23f40f9873306f2 0x4dc07e85930546 0x1a0c06e81350206 0x21dc18585351892)) (q (w 0xa2c49e8425031a 0x216415f88d903a2 0x3f6001800112a6 0x248c4c684e10769) (w 0xa2c49e800701fa 0x216415f88d903a2 0x449880030002 0xb4c2fe40078006))) (q (q (w 0x169c0fd85c30caa 0x22f435689530af2 0xc2c40a8893127a 0x21dc25b84af100e) (w 0x10940e8828b031a 0x19fc34080fd8006 0x10940c688770616 0x256c30f86190c1e)) (q (w 0xa2c49e80070c76 0x216415f88d903a2 0x224c32c80030002 0x1c31d895b102a) (w 0xafc46c828b127a 0x24c4001800110b2 0x1432003c0030002 0x22f440a88930e12)))) (q (q (q (w 0xa2c0c688770616 0x4d6001842503a2 0x254c11d81f71841 0x256c401863b0456) (w 0xc2c50f833d026a 0x1094145818d10ee 0xc000893d117a 0x236209bc00703a2)) (q (w 0x445e81370ebe 0x312209bc0070006 0x1b7443b84b51946 0x256c06e80f70c76) (w 0x24f41458815076a 0x248c4c686591126 0x23640e8800110b2 0x445e81370ebe))) (q (q (w 0x2052003c0070006 0x1c49841378516 0x922003c0030002 0x18a41cd41f783ba) (w 0x19fc34080fd0c3e 0x21dc0df82310616 0xa2c49881d1031a 0xc49e842510b2)) (q (w 0x3f4307803e81fb 0x216449e893103a2 0x2bf44a9403f8006 0x1c2b0803f01fb) (w 0xc49881350006 0x196409b8892807f 0x17da01fc003007e 0x200c2e08c31091e)))))) (q (q (q (q (q (w 0xfc4ad80fd026b 0x24f445e80070ac2 0x22f43af403f8006 0xfc46c8859057e) (w 0x15cc427403f8006 0x8ee003803f031b 0x6da169c573191d 0x73c5bb8a3b0636)) (q (w 0xa84117828b03ea 0x1e4c3a486d1139a 0x124c16980f70876 0x9f426387670592) (w 0x2f4a0dbc28b084a 0x222c48c86550b4e 0x73e2b0833f0ae6 0x302c2588b95167d))) (q (q (w 0x222c48c815f08e2 0x19a430b82e10ae6 0x73c19a84c7036e 0x2e541dd415f826e) (w 0x11c460584b10956 0x4dc0af88a710fe 0xfc11d86ab0112 0x15cc48c415f800e)) (q (w 0x15842fe841b036f 0x302c33d8bd2839f 0x73c2e2872d114e 0x15840af83370d56) (w 0x57e003803f0476 0x15cc38681371115 0x15cc45541f58502 0x57c0fa8342845f)))) (q (q (q (w 0x57e003803f045e 0x131c2e286ab039d 0x8bc0af82f90e5a 0x1c585803f000e) (w 0xfc00387b7007e 0x7d62b9893482bf 0x1584117823b826a 0x173c617439b9616)) (q (w 0xe6e1cd87b6876b 0x57e01f800702be 0xafc247c573119d 0x2414263834289c3) (w 0x138424785358c66 0xfc003818d045e 0xfc0038b0b02be 0x634182848e831b))) (q (q (w 0x1e0af803f000e 0x24aa01fc5610475 0xc4a380010ae6 0x39c3924007800e) (w 0x79438786b90042 0xafc46c868b0516 0x57e4a38859084a 0x1c3a0c6c8f1143d)) (q (w 0x57c0c6887701ee 0x7fe3d781fe831b 0x6344ec80fb11b1 0xf120afc93102be) (w 0x258c38d87d10a7a 0x74429487410e8a 0x79415c818d8516 0x216415f88d90516))))) (q (q (q (q (w 0x1bf4640423b9262 0x2c5c19d44e1831a 0x256c11d84e111b2 0x57e45e893102be) (w 0x94211dc4e11261 0x1c5c2cb8a0d02ee 0xcfc1368a3f186e 0x7440c68c810626)) (q (w 0xafc46c84250a52 0x183434e417783ca 0x94638884c3099e 0x254c42c81771261) (w 0x5de11d815f82be 0x23644ec815f01f5 0x159c498415f82ee 0xc003815f02ef))) (q (q (w 0x8ee2b6800082bf 0x2dda0afc00702be 0xa84012873312da 0x10940f2828b0d72) (w 0x1962012c94701ee 0xa84449873b0eb2 0x10940f2828b04a2 0x944ad822b01ee)) (q (w 0x22f418482e3000e 0xc1446c830b10ee 0x1c0bb800302be 0x1f458240258006) (w 0x8ec012407d82f2 0x1bd43d34007800e 0xa6c16340258f26 0x1c091800302bf)))) (q (q (q (w 0xcf418987f084a3 0x4d219dc8fb128e 0x94419d41358af2 0x239a128c003000e) (w 0x19fc50d837308ee 0x6fc0fd8231100e 0x248a118c77d0af2 0x37462484b50d5a)) (q (w 0x8c44a98123049e 0xcee0918443049e 0x2a6c261849305b1 0x20dc03181ab04c2) (w 0x1b84449892300f2 0x15e411888770f52 0x22f409184250886 0x8c600180070676))) (q (q (w 0x112410283590451 0x26cc4b4871b087a 0x135c37686eb0de2 0x18c130812d09b6) (w 0xcfc3c2826d106e 0x22f447d8947084a 0x1d24222853a89c3 0x16643ce87c30c12)) (q (w 0x130c4af826112fa 0x40447e89750a42 0x12d42c98c490212 0x23e2222c77d176e) (w 0x16c41b8683083a 0x2bfc13081ab0926 0x2a4062455993ca 0x59420e84ab0962)))))))) (q (q (q (q (q (q (q (w 0x2a602d8063106e 0xaec22484a50451 0x26cc4b689690876 0x2a409686ed0dd6) (w 0x156426184db09ae 0x21dc3d488930caa 0xcd43568923088a 0x8c44a984e10626)) (q (w 0x23ec4a384250676 0x23644ec893d117a 0x2a6003800304a2 0x8a641b861b10ed) (w 0x2a219dc0031261 0x24f419d823101fa 0xc12888d913b2 0x94446c89d901f6))) (q (q (w 0x144c49140a98006 0x1df44398289100e 0x18ec06e824f055e 0x26741eb85b10482) (w 0x2d5461240fb937e 0x1124189806107d2 0x25a40668245025a 0x1e244d987490dea)) (q (w 0x109421d8aff0f26 0x124c1eb85b101f6 0x256c4ce8135137e 0x23ec00381230152) (w 0x23644ec893d117a 0xb1a054c00304a2 0x4c2066c123060a 0x18c0d580fb8aa2)))) (q (q (q (w 0x195406683411692 0xc2417187a91126 0x21dc53388bd05f2 0x2a418288d90616) (w 0xed2066c0070006 0x3f639683090456 0x2a407e80cd12b5 0x2a6001893d117a)) (q (w 0x2364066c1e506dd 0xc47d8947000e 0x20dc13982008463 0x1b1430d81c90e4e) (w 0x374077824f055e 0x22f447d89470246 0x9f43b342418c66 0x90457f833f0926))) (q (q (w 0xc4c18d85b712a6 0xaec2a3836b1126 0x1d243e885490d76 0xa2430482910526) (w 0x1c443ce87990e2e 0x22f4212895f0fae 0x79400386330006 0x3743a7824e8483)) (q (w 0xaec348854684a3 0x1e4c3c48749141a 0x254c13b85ca8677 0x124c0b282d9106e) (w 0x1094294833b0876 0x133449184c303ca 0x133449182511262 0x1c09182410986))))) (q (q (q (q (w 0x906118800302ee 0x1034101805b0721 0x20dc1ab81c906ca 0x191421b82af0a92) (w 0x1e2414486090fa2 0x1c443cc86eb0e2e 0x11dc0f2895f0fae 0x1df443988071246)) (q (w 0x109422180dd049e 0xf5c24981770246 0x2bfc4ce8633137e 0xb2a19dc99d0926) (w 0xcfc12285b104fa 0x248c26788930652 0xf5c45e824f04a2 0x130c4ce8633137e))) (q (q (w 0x1b840d88228848b 0x133c44983291536 0x267424988bd084a 0x1e4c63487888453) (w 0x1bcc09542518876 0xaec44987470342 0x16d434e83130652 0x248c439887704a2)) (q (w 0xcec26182450452 0x124c0bb8123084a 0x9044ad81e5133a 0x2a400380030462) (w 0x23ec4a380cc82ef 0x236400380a9019b 0xe0018177060a 0x29dc044828f1921)))) (q (q (q (w 0x17c0fe86d11366 0x9843ce879700c2 0x42b9842512be 0xd1c4d040a981e2) (w 0x1b3c43641778692 0x1aac0fec57305a6 0xfc49742298002 0x3ac114803f8f6e)) (q (w 0x8bc2ba857301ba 0x2a600080a9091e 0x1d244d98b771921 0x1e5c030805f03f2) (w 0x10944af82610f3a 0x2a40bb80010ae6 0x1334267835a8153 0x3ac078848f03fa))) (q (q (w 0x42b9867101ba 0x10e416941778986 0x1e416c882f0926 0x130c2b084251116) (w 0x133448c84df02ee 0x42b9822f0152 0x42b98575125e 0x8bc2ba8573007e)) (q (w 0x17140e7403f8002 0x15cc3db892f098e 0x4355822f0aea 0xfc17c872d0736) (w 0xc0038001045e 0x24bc2b489288007 0xfe20581bc800f 0x2f92054c5a70449)))))) (q (q (q (q (q (w 0x63464041778b86 0x2f62b380bc837b 0x73e33384af0d09 0x1c3a0fcc4b5131d) (w 0x174c3c841fd8ace 0x65e31b81968453 0x10638c87970081 0x8a2117ca3d088d)) (q (w 0x16e463c42298be2 0x906299851e8463 0x29f20e5c1cb053d 0x18bc51c42458206) (w 0xa3e2318c2884a3 0x32a165c63918a5 0x159c50840cb8af2 0x5de2bc817685a7))) (q (q (w 0x2ab219dc34b1545 0x10ac615434b845a 0xd1e1a3866286b7 0x1921b7c56d1451) (w 0x158c26440658112 0x34e1a480d28737 0x1642199c5830665 0x161411843498692)) (q (w 0xed62b387cc8463 0x16820a7c329029d 0x7441e2440d8ace 0x10ae0d188e4878b) (w 0x632222c0eb0f51 0xc2c23f418d8ace 0x11fe317819688ef 0x1a0434186690151)))) (q (q (q (w 0x14f41e240a985fe 0xa2c506871b0f92 0xf1217fc7330e72 0x19fa252ca0d0e36) (w 0xf4c33e42a7854e 0xbc627482f08993 0x3a26dc05b168d 0x1522270c4130812)) (q (w 0x1ffc01f45138176 0xe42299c5790196 0x9022a8c1410eea 0x13c45c74241916e) (w 0x1b5c12086010ab3 0x14cc00742419246 0x182439e45858012 0x2a4c4dd4587935e))) (q (q (w 0x3ac430459183ca 0x16d42ae45999086 0x137c11786ba8b43 0x16c607b886e845f) (w 0x8920a2c2bf0289 0x172e31982fd16ce 0x17a64558565115d 0x71c46285c1160d)) (q (w 0x232400346018386 0x18843098680800f 0x22e42b788aa8c1b 0x18a627387b08c37) (w 0x7444f5896302dd 0x19660e88bc082df 0x2a2331c0fd131d 0xd0a054c30b14ae))))) (q (q (q (q (w 0x89233dc33d0e62 0xbac393469184b6 0x2b6455a46cb85ca 0x1b3e14285fc8d9b) (w 0x209233dc30b0cf5 0x78451d46d78356 0x3cc362431b8636 0x3232365c6cb01c6)) (q (w 0xb1442e46dd8516 0x235c35688dc8dc3 0x1bf607985da8de3 0x7441da85d9186d) (w 0x1ab44ad45d98a52 0x1ad44ab470f92a6 0x1f5a387c70f0d56 0x3cc1e2471983ca))) (q (q (w 0x27ac38d87d1107e 0x3ce14587410e8a 0x1c96095873502b9 0x3062398c0a71329) (w 0x1d2e145856d03ca 0x1d3e2c981d1159d 0xcba3aacc6b0c85 0x23a109c213042e)) (q (w 0x2262047c3090456 0x18d4047822b0b4e 0x1b44010883e8eb3 0x103405e87cb0e3a) (w 0x794145856703a2 0x845378c8c8043 0x17842ec440d8516 0x144a2ecc1e50042)))) (q (q (q (w 0x144e39e82b90c0e 0x17860e388bf115d 0x144e2c3860b0a25 0xaec05dc0bb0ab9) (w 0x2f4462883130b6a 0xb0406c473d83ca 0x1d7e2738c0481b3 0x144a3b1c32716f1)) (q (w 0x17443b1476583ca 0x67406a81668ba3 0x1aa446240d5833e 0x102428d41679172) (w 0x263c0478822833f 0x1baa3b1c6650c6a 0xc742c847678fae 0xcb6278832c8b23))) (q (q (w 0x1762186c30d0b95 0x9f439645cb8ae2 0x1dce1898c3e8bb3 0x1dd643781ad10a1) (w 0x130201fc579007d 0xfb2121c0c30486 0x1cc1c843ed860a 0x1dde1368b8c8983)) (q (w 0x31b23bdc4d11135 0x18453845b78b6e 0x3b406f86c68f0b 0x102c20a800e8f1f) (w 0x18a627886288f53 0xc323d6c277111d 0x12e2110c221043a 0x5fc1e68519090e))))))) (q (q (q (q (q (q (w 0x115a28cc0c7030e 0x2ce23e5c4ed08c6 0x11b445047cd88ca 0x1f9e30a84568fb7) (w 0xd3a3f8c18b0255 0x78450947f5805e 0x186430f8af8901b 0xa8439b8676901f)) (q (w 0x1cde17780f7094e 0x131a411c4df12bd 0x1c2438f884985ea 0x1e6c593471f946a) (w 0x13d440f479b81ee 0x217e255851e90a7 0x169c430c3090d05 0x21fe00188ca90e7))) (q (q (w 0x115a447c0031225 0x13ac0cf489f86e2 0x22d6476883e833f 0x227e2758463113d) (w 0x239623184eb171d 0x26c1a780a112a1 0x5400c800f0f62 0xc45148ed88c6)) (q (w 0x244c2b9890891e3 0x240e001899a91f3 0x18fc22b86270abd 0x247e5f08a3a921f) (w 0x30d2495c63d145d 0x13ac3f149378c5e 0x251630789868fc7 0x1f9a4a4c4e510bd)))) (q (q (q (w 0x1aa440347e78c1e 0x2394233894915b2 0x2b641e087b1126e 0x253647284671292) (w 0x25343e5c63d0f95 0x641dd83530142 0x252456c800f002a 0x28ea4a6c8e508ce)) (q (w 0x221405c80f3063a 0x13bc0a28b3f03ca 0x328c65088ed0036 0x1f2c1e0894d0bae) (w 0x6400a83530142 0x2b6447283bb001e 0x16da00dc4671292 0x13bc08f40f38ad2))) (q (q (w 0x18fc4db8457028b 0xc7453545b788c6 0x1ec23e5c4ef110a 0x25243e580f317b2) (w 0x6c2db87bd08c6 0xe3c20d87b081e7 0x1fec32185610ad2 0x118c4a480f312da)) (q (w 0x3ce00d85b70f7a 0x18e422b814508b9 0x1ed41d880f3100e 0x2524050801b069e) (w 0x11c56f40f388c6 0x5164ba801509d6 0x118c4a480a101e6 0x16de47283ba81e7))))) (q (q (q (q (w 0x284079814506a5 0x3ce23189490b6e 0x19f20a2c6191679 0x16de0a2894513c2) (w 0x3ce2318ad901e5 0x47a30cc019001e 0x1a9c4ac47cb8012 0x122428349458006)) (q (w 0x12e2283c45908ba 0x27024a6c66b0cca 0x144a4c3c5cd06f6 0x31a289c1e906d6) (w 0x2c72141c41f0506 0x23624c9c63d09da 0x1cc4124995858a 0x26861848654932f))) (q (q (w 0x85e10b821d050d 0x115a0e5c2ed0395 0x115a315c61f0c56 0x2a6a4dec35106a6) (w 0x25724e0c4a7084a 0x71c2ad49c5810e 0x18fc1ba89c78386 0x13dc05c49d99146)) (q (w 0x9e613c89e189fa 0x11ac1c7899f0fe9 0x1fd61ba863f01a2 0x308a165c2cb11e1) (w 0xc0c08548f18afa 0x1dac20786d4933f 0x2f4116820093cf 0x258c402871d039a)))) (q (q (q (w 0xa4436a40bd8ffa 0x1d242df87e10572 0x86415d46d5900a 0x148a3f0c74903ca) (w 0x13b449549f588ce 0xb6e25982da93fb 0x190c500cb931009 0x281e2b68642940b)) (q (w 0xa2c15c818d1155 0x16540104a0983ca 0xeec24286969423 0xb1447844858ba6) (w 0x286635888c09427 0x239428f83cd0909 0x229c276852317b2 0x1ed431e846b1432))) (q (q (w 0x150410d88c10d46 0x34421823b0f76 0x1dea242c013002e 0x1dee44d83050c66) (w 0x22e450cc6a51189 0x18c423a8a13142a 0x1dec4608485117a 0x210c504889b057e)) (q (w 0x282635988c0890b 0x23f24fac4ed13e9 0x31bc4574a1b8d6a 0x28764218485058a) (w 0x3c42cc88831135 0x48c0e081c501ba 0x22741f0836c8b33 0x2d3c2a243e19166)))))) (q (q (q (q (q (w 0x18cc44d45458a8e 0x1dea2ccc0f10b32 0x286a441c89b057e 0x22760098017001a) (w 0x176a459c3031895 0x7544f589630e7e 0x754376821e83ab 0x1dea0eac8ab01da)) (q (w 0x75444d821f8582 0x75644e86b31182 0x227410fc29b043d 0x1dec2ca88c08ef7) (w 0x4c00680170f42 0xb442ed41d583aa 0x1e8403080ed0516 0x3400b81d50fb2))) (q (q (w 0x129439c40618026 0x27620eac28b0e66 0x29ca168c57b0006 0x1ef445581d103aa) (w 0x5c10f87d905a2 0x22745048013001a 0x11d450e406180c2 0x227403082d19086)) (q (w 0x1842b887a080c3 0x186009800d002e 0x18dc4ec8a9104c5 0x1ef2252c013038e) (w 0xb4425285db8b96 0x3416087d903a2 0x176a168c0170026 0xb043ec82d10af6)))) (q (q (q (w 0xb4600b8013001a 0x1ef41658a111181 0x11bc16886570af6 0x3400b8061114e) (w 0x2fb450c44a58026 0x2304252889b0c62 0x18445382d10596 0x4c00680170f42)) (q (w 0xb461e6851e8597 0xaba252c7ad0fbd 0x71456288830216 0x19c414d821b0382) (w 0x42e00b800d0c66 0x4c16586af11f9 0x230410dc00d002e 0x2085c10b0ef7))) (q (q (w 0x3416588fd0c36 0x186e2eb8013002e 0x18cc18781f902cd 0x229c2eb821b1182) (w 0xb2c47e810b00c2 0x42e0098017001a 0x34165857511f9 0x20fcc013002e)) (q (w 0xa2c248421b8aea 0x1dec4c98313061f 0x1f6430d87bb03f2 0x229c16588fd0216) (w 0x5c006801300c2 0xb2c47e85d702ce 0x1860098017001a 0x42e31c846508ad))))) (q (q (q (q (w 0x1b120b3c6a911f9 0x1eaa0fcc0e101de 0x117408f89370d4a 0xd44085846509de) (w 0xb2e31c806106a6 0xb0415b828b0fb1 0xec4165875c8923 0x59c03083ab076e)) (q (w 0xb2e0d388ea82cf 0x1d8c25d830b054d 0xedc0b387b50bae 0x1eaa25dc0610756) (w 0x142c25d861b8d66 0x98c325845c8977 0x166c28085d3023e 0xa6410e83230d36))) (q (q (w 0x18b425d863d0582 0xd4c1a883550bae 0x1ed431e80610762 0x186a10ec12302ce) (w 0x59c3da821d0cca 0x874317861a843b 0xa66276810a843b 0x2ad416287db0c35)) (q (w 0xd4414c8c57043a 0xeac1db83b106a6 0x8760b387b500c2 0xec427686b518ad) (w 0x1ed403083ab076e 0x12ee10e88fd02ce 0x1eac2338b6f023d 0x118435a86af18ae)))) (q (q (q (w 0x87447e84bb08ae 0xedc0b387b50c7a 0xd4c1d583b106a2 0x18445f6416780c2) (w 0xd4e2bd8262843b 0xd542eb821d187a 0x18d43598c5706a2 0x1a943da86af100e)) (q (w 0x59c4cd80030f56 0x1841db83ab0762 0x74420e84a4843b 0x11bc3d085230ae2) (w 0x1abc40386b318ae 0x59c4cd80030f56 0x1841db83ab0762 0xc4c24887450e36))) (q (q (w 0x1abc40382c10fb2 0x59c4cd80030f56 0x1841d583b70762 0x65c2ed87a08923) (w 0x1f6424888c30c22 0x1acc62b821d0582 0x1a943da86af100e 0x59c4cd80030f56)) (q (w 0x1841db83ab0762 0xd4c3de421d8f7e 0xd5416087d90042 0xe6c2a9895e8923) (w 0x18c42bd87d90f7a 0x16542488bed0cae 0x18d41a8846f0f42 0x87426186af100e))))))))) (q (q (q (q (q (q (q (q (w 0x1acc62b86a50f6a 0x59c4cd80030f56 0x1841db83ab0762 0x15ec01087bc843b) (w 0x18c43d087d90b2a 0x8741628bf1154e 0x1acc3da880718ae 0xc3d586a50d5e)) (q (w 0xeac1d881671336 0x28520b3c061076e 0x18dc1a9421d88ea 0xe6e001895886a7) (w 0x19e03680670f75 0x59a036c0df0d79 0x6406fc7b1001e 0x139c248c41312ea))) (q (q (w 0x11bc28f88b70a4a 0x10945478964894b 0x154e177879a8977 0x25722edc5770bf9) (w 0x81a30dc003093e 0x14a461b4207880e 0x13e4056440783ca 0xfec1fe845889f3)) (q (w 0x18b629488f687f7 0xa9607482ef0549 0x34a325c2e71019 0x133c129475d87d2) (w 0x18b60e8862c8ec7 0x268a3bdc37512a1 0x24c23cdc4690afa 0x16a429547ad8c5e)))) (q (q (q (w 0x16a64cc898a8a57 0x3a3ecc11308b9 0x2e2050c0a106e2 0x120c1fa87db879a) (w 0x149420b86f88fbf 0xb1416e489d8a3e 0x237216ec50b0bae 0x1a9446b48ab8d4a)) (q (w 0x104405c42dd85ba 0x24dc43f49518832 0x40c09d498b91b6 0x9a613480b49327) (w 0x13ac27284e30171 0x129423984e29347 0x1c142154a0991ba 0x101c15d81cd0e8e))) (q (q (w 0x231c2bd88d103ca 0x1a62215c56111a6 0xc4c2154705957e 0x265450a86110e0a) (w 0x190446b859504ee 0x2dc467863508e6 0x2de1de857d10c6 0xe4406080510701)) (q (w 0x2dc41289970af6 0xf6446d8aa708e6 0x126c3ef84b307a6 0x13c444080b91412) (w 0x237427a84e709da 0x2de4c582dd0986 0x15ec13342dd97fa 0x1a5c46183f704cf))))) (q (q (q (q (w 0x195c31a8bf10c22 0x235c37188ab08e6 0x2de16288db016e 0x2dc24d88e510fd) (w 0x2de1628b2b05ba 0xa4c5bb842d1881 0x173425780b885bb 0x1cf45b588d102b2)) (q (w 0x21140d38c510926 0x220449b8313119e 0x1994193896116de 0xc2443f825113c2) (w 0x274446d889b0456 0x126c1fb85228703 0x31441c088cd08ca 0xc244b0825113c2))) (q (q (w 0x274444d822b064e 0xc2646d887f0cca 0x6840958b110dd5 0xfb442288d102b2) (w 0x226c49b80fd0616 0x18d43c885b5119e 0x27841288b571102 0x236c43f830917a2)) (q (w 0x233c2c888d08613 0x23744e8864d0af6 0x235c23486390612 0x1bc21c0c8db0f36) (w 0x236c43f879b0612 0x236c1c0820a8613 0x236c43f8309119a 0x47408d89bc8417)))) (q (q (q (w 0x3bc5e0411d9322 0x1f8c36b430983a6 0xe0625a849b10c6 0x254444081a51049) (w 0xe0428f852509de 0x12cc05c43819292 0x2f6c03f851e87db 0x268c28f407f95c6)) (q (w 0x10ac27283ec8857 0x82a03fcae300fe 0x10ae46b83ed8d4a 0x148c28f83f30fb5) (w 0x1a5c4bb866b0216 0x184c45f410b89da 0x27c292449b9826 0xdc41ba8c10813f))) (q (q (w 0x13b43e687e70c22 0x29aa36bc63908c6 0xaf418988d10176 0x13b430886130d36) (w 0x119431c810b0b6a 0xc4c53546f1919e 0x209403184008e7b 0xe241c2825f018a)) (q (w 0x227c14c85d306ca 0x1d2439e88c30c46 0x2f0c468855d0faa 0x2ce4540819711ae) (w 0x2dc42288cf0de2 0x18e408585b509da 0x15f446b410b88ca 0x18e4326829987da)))))) (q (q (q (q (q (w 0x2cac215438988ca 0x49a1c4c3890c92 0x1f44379854909b6 0x68435d87450e8e) (w 0x56420d8adb1102 0x159c46b807f10c6 0x14a41c483ed03ca 0x21144688465119e)) (q (w 0xf4c44e407f816e 0x8bc1b2838f12de 0x11bc20d81e50eca 0x232c4678567084a) (w 0x1fc14c86a511ae 0x175203fc8d10416 0x2bfa14cc5f504fa 0x1acc1054389899a))) (q (q (w 0x2541ac839c87db 0x65421b851507ce 0x25a438389b30f5e 0x257c23c879d0f2e) (w 0x14ac16f80b915fe 0xca411584c71102 0x6c419e83130646 0x234c4638783104a)) (q (w 0x232c21288cd1136 0x18d4193876e812b 0x15f404a41958c22 0x127c57f86b3029a) (w 0xbdc467820b119a 0x232c422889b032a 0x22045ef8824812b 0x1bd404a88530ec2)))) (q (q (q (w 0x65417b895f0f3a 0x232c42288d91136 0xe9c5aa86c6812b 0xc242ce896d03c6) (w 0x15c437686eb150a 0x235c0d28bdf00c6 0x137426c826d104a 0x22044c48833098e)) (q (w 0x1a6c40f83130646 0x231c42280950986 0x184431a820b11a6 0x232c0ca82f7119e) (w 0x296a04ac89b11b2 0x233419e8323098e 0xbdc04a80b71312 0x2364105889b032a))) (q (q (w 0x5362f68a5a812b 0x18d4105889b0686 0xc261f688d8832b 0x236431a81950c9d) (w 0x6545f688cc832b 0x2fb446c419591b2 0x82c0a68340873b 0xc9c46c86350c9e)) (q (w 0x233444d819505ee 0x22c204ac095073a 0xcfa0a6c6351602 0x31a4405419585ee) (w 0x15c4467439d9026 0x1006148880c87cf 0x74c4b682b716aa 0x2f7c1038a850dd6))))) (q (q (q (q (w 0x10de13b8063034a 0x11e615d8401056d 0x18240e988091779 0x74e15b8b5508f2) (w 0x11e602d841d018d 0x5a42d6800b03ed 0x61c0bf84ad0966 0x74c0f8873e82ff)) (q (w 0x258c4b682bb056e 0x37409686ed0dd6 0x2094041847902fe 0x8ac4408227086e) (w 0xcc419a83230652 0x226c46988c70626 0xf9c16288450ce2 0x23344678595012a))) (q (q (w 0x236410585d70612 0x13c4413852282ff 0x129425684b30172 0xc24466817f08de) (w 0x27a0bfc5d711b2 0x11bc2a5841b09e2 0x27e0bf88d711b2 0x1414123848b0309)) (q (w 0x2c342fb87df07ea 0x15dc34785db08ee 0x226c2e080871006 0x74e466820b0ce2) (w 0x19ac32283a50ecd 0x107c20a80b9104a 0x6520f8c8d90816 0x209434c82850b92)))) (q (q (q (w 0x1bac3a486450e7a 0xe944af87d70f3a 0x79446686351136 0x235c04f81d311a2) (w 0xb1442288cb02fe 0x29720cac8d9012a 0x17f405c85c90a56 0x19b433584c705be)) (q (w 0x15f40f881951136 0x23340e988d103ca 0x21140bf88d7013e 0x23644658095058a) (w 0x27e280814e812b 0x283439e8b0f0ab9 0x5c41cc417f92da 0xa1420f806f018e))) (q (q (w 0x1914097882500b6 0x2344467817f0dd6 0x69c2be84690936 0x27c440810b119a) (w 0x226c46c8635012a 0x15dc53189e082e3 0x226c2e080871006 0x2a020cac10b119a)) (q (w 0x5c430881d388d2 0x26220b8c8d9012a 0x195c2f681f191ea 0x5c4422899508da) (w 0x25446c86351136 0x42c35988cc82e3 0x5c446b809503ef 0x296a04ac8d90416))))))) (q (q (q (q (q (q (w 0x42c46684691386 0x82a0b8c8d90416 0x2fe20fbc8d903ee 0x2fdc02d882506ae) (w 0x1bac3c481310f4e 0x184432488cf02fe 0x218c0d6815903a6 0x5c41628845012a)) (q (w 0x234431a810b119a 0x23640fb88d7032a 0x2702098c8d908d2 0x23344228159035a) (w 0x2364105846f08ea 0x4c4465809510c6 0x18441d287f282e3 0x270c16288451502))) (q (q (w 0x232c46c8171012a 0x5fc3c441958262 0x10940ac88cf0876 0x15f459c8611094e) (w 0x23440ca88cd016e 0x236431a820b0936 0x4c4465809510c6 0x56454d417f82e2)) (q (w 0x65642288cb084a 0x6520e9c2771795 0x218c56488810342 0x21140988635012a) (w 0x12fa0cac8d9016e 0x130c2528523079a 0x654335815915fe 0x5c404a820b0ce2)))) (q (q (q (w 0x2dc09888cb02fe 0x236410584a711b2 0xfb4466809510c6 0x25646c817f11ae) (w 0x237446c86a70415 0xa642ff4131812a 0xc1c2e2868e82e3 0x5540ce417f85ee)) (q (w 0x1c2413e82f682ab 0x15c3ff41958cc2 0x152a02bc5550aae 0x22743f984b30df2) (w 0x15dc05b88451392 0x82c35288d708de 0x236404a88dd00fe 0x7de0c48131119a))) (q (q (w 0x1a4c2da841b0bb5 0x257c3e28817063a 0x235c32d81f71102 0x237403f820b0d4a) (w 0x4c446688d9012a 0x12b42e180b883ef 0x2d940c180570966 0x564190815305ee)) (q (w 0x2f7c096888101ba 0x15dc4af879d0dea 0x131c13e807f0c6e 0xa1441280631136) (w 0x4c446680b7108a 0x82c35288d703ee 0x15e04a88dd11b2 0x304c05bc6130579))))) (q (q (q (q (w 0x4c4466807f08ca 0x10ac46c809511ba 0x1fe46c809511ba 0x23720fbc46f18dd) (w 0x25646c80950856 0x232c02b84c30a95 0x233446c809500fe 0x123c00040578262)) (q (w 0xacc13c407f80ae 0x1b5204ac89b1006 0x4c62ae80b10fc2 0x20143fd80bd141a) (w 0x234c46785290c86 0x23442b681e50bae 0x1fc46588dd012a 0xffc134407f80ae))) (q (q (w 0x9a603f88d6812b 0x259a13cc3b30971 0xfdc1f9829992ee 0x82c24788d88567) (w 0x29c12143078ce2 0x1ac1c8424384f6 0xe962768a248613 0x114c1c883d50991)) (q (w 0x1c434f43e78c2a 0x67c56c80b887db 0x21fc2318949096a 0xc1c0ac820c8173) (w 0x6c42284630702 0x19c410588d910fe 0x1ad446640b98172 0x19c410588d90172)))) (q (q (q (w 0xc1e1d48846833f 0x23320cfc19f04d1 0x1aac0cf40b98172 0x2e4338820b11b2) (w 0x171c27e892a8173 0x9a634a85fa833f 0x30721c0c63d0d91 0xa141dc437f86fe)) (q (w 0xfce3358c108773 0x1a42036c0ed00d9 0x47a16bc2d7046e 0x3a443443f58866) (w 0x10ae46583ff9096 0x10f421d83c3068d 0x10de0b387b8868f 0x10da229c0611171))) (q (q (w 0x212a23bc1010212 0x10942a944798006 0x255443a8911091f 0x32c1b980488973) (w 0x12629985790b0a 0x85c143825d01a9 0xa1e2d5886081ab 0x29ac4b687fb140d)) (q (w 0xc4c5be88af0993 0x71e03088b9038e 0x18445c85790c01 0x158430085e889b7) (w 0x1a240e388a30002 0x18611580611172 0x114a0cec1530339 0x18bc44741c78bc2)))))) (q (q (q (q (q (w 0x14561608ac08a0b 0x2c4a295c4e710bd 0x10cc3ec421f843e 0x155e231877a8a93) (w 0x362159c4fd0565 0x12d433d40d98c5e 0x47631f811c8aef 0xf1214cc4fd0531)) (q (w 0x263412043c58516 0x16161dd88ec8483 0x2f20e1c1c30fe9 0x159c31640bd8ace) (w 0x101e2b384068b57 0x270204ec9c70139 0x188c1f345ad81d6 0x1f60d1807c87cf))) (q (q (w 0x31c060825d0169 0x174e585800084bb 0x175642d80f111b5 0xd36145834d0571) (w 0x302a2edc66b0ebd 0x14822f0cca10906 0x2ad22fac4ad09d2 0x2300c85d05be)) (q (w 0x15cc499462d8f6e 0x193e40187528c93 0x106c26d856103ea 0x198435186488cc3) (w 0x18b42e980010006 0x13bc270811c8c5b 0x476147846315b6 0x802330c0031211)))) (q (q (q (w 0xbbc30e467b9752 0x44c08c87c08c3b 0x1a4608387128d1f 0x75400f801d11ed) (w 0x7943458a230406 0x760e885290516 0x22e31e84ed0115 0x128c24c81e50eb9)) (q (w 0x2dec15c8449088e 0x26cc4b689690876 0xa2c21286ed0dd6 0x1d74223469581e2) (w 0xb040eb469f8892 0x10c1ad877883af 0x1d1c2ce86f30f8a 0xb4456d40438e82))) (q (q (w 0x6f449d42d189de 0x1c0c150435b925e 0x194236ac28b056e 0x82c4e886f18586) (w 0x1c1e162885a8df3 0x288438383850cad 0x1b8c1e682b3000a 0x119427686350a3e)) (q (w 0x2ac34d438590b6 0x124c1e684bf0cd6 0x21e40d0851f0a46 0x3c427684650c72) (w 0xace15985228157 0x147c25684b3000a 0x2ac383c4ed08ca 0x1c1e38384be8157))))) (q (q (q (q (w 0x14541f280ab0215 0x19ac1c286890c72 0x13b4232851f0e0e 0x147c1e685228157) (w 0x2ae23284ed0156 0x124c2598bc510f1 0x1be405589150a4a 0x139c00284c30c6a)) (q (w 0x139c01b847309e2 0xfdc2f58266806f 0x1a6c34b86570dc6 0x18d42398a150c22) (w 0x1eaa01bc037058a 0x31c408a820b0472 0x24cc49f8387027e 0x195c0fb8b1b0716))) (q (q (w 0x11cc162841b083a 0x24fa055c03712ba 0x25740fb893303fa 0x21e446d80f7006e) (w 0x13a427980050966 0x11cc05585250dc6 0x1eac07f87f88157 0x2b4c0358641130a)) (q (w 0x1be432089850c3e 0x42e23980ab0536 0xe1c09f81150f55 0x1be430f8ad30216) (w 0x1904055829b130a 0x2b42055c2c508e6 0x4fc2a8845507f2 0x107403986e30a4a)))) (q (q (q (w 0x2252085c1f708e6 0x255449980ab0b22 0x7dc49f803712ba 0x264a01bc2c51656) (w 0xf4c4b740ab80e2 0x3b41e24115871e 0x1c6c3a089eb107e 0x2bca076c7450fa2)) (q (w 0xae20fbc20b13a2 0x7dc145826781da 0x79401b885b1266 0x1cac4dd438588de) (w 0x2c6c499856100c6 0x1c7c32b883912aa 0xa2c10582c10e9a 0x1aec15c8313112a))) (q (q (w 0xdc42d88c10576 0x18d44ae846f03ca 0x26ec499438b870a 0x18d44ae8b2b12aa) (w 0xe2c3a287d1070a 0xa2c0768932870b 0xe2c1c282c111b6 0x2fea1c2c03710b6)) (q (w 0xd9448a8733084a 0x2a2c1a982bd14e6 0x65c4f481f70c26 0x18dc01b885b08de) (w 0x25aa01bc385127e 0x20143fd8749141a 0x7de2b681e5140e 0xed21a9c31d1129)))))))) (q (q (q (q (q (q (w 0x20c141438583ca 0xdc31689588507 0x256432480008717 0x25fc5fa820a871f) (w 0xc4c4af879d0e92 0x21c2e084c3029a 0x2494499857112aa 0x5362b0838f0716)) (q (w 0x24ca105c1e50699 0x5360a6893f0ace 0xa2c4af8a8d107d 0x284c52388db0baa) (w 0x5344ae84cd0ac2 0x24fc31b838b124a 0x2554499838f0ace 0x5342b88932829b))) (q (q (w 0xe2c3568924829b 0xb141d7833c869b 0x1d24368829f05c6 0xa2c1c7829f8f3a) (w 0xebe54487a310b6 0x257417182c51791 0xebe1d7895e876b 0x29cc64683b510b5)) (q (w 0x133c44a828b071e 0x24cc0e8838b124a 0x34c22443b5875e 0x109451689f706b2) (w 0x27fc02088210516 0x1ccc39d89eb12d2 0x131449981d1076a 0x252c1a683af0996)))) (q (q (q (w 0xe2c492842511fe 0x752020c8db029a 0x63415c434d86ba 0xd1a1d7c28b03ca) (w 0x27fc5bb8203003e 0x1ce439d896d0e36 0x7944fb82a30e66 0x7e212828b0d72)) (q (w 0x80c100827700c9 0x3e4073836900cb 0x5341d7801f01e2 0xa2c02086b903ca) (w 0x236c544842511b6 0x1060c68932803f 0xa2c0f282b911b6 0x132c069434791b6))) (q (q (w 0x34e212844912be 0x249426184cd1389 0x34a1b4c38f0716 0x27fc21d8495093a) (w 0xa8c399873b12d2 0xe2c49284251296 0xa7c4af40d38516 0xe3c0f180d30baa)) (q (w 0x236c49f83690516 0xda414584250e22 0x7c4aa8347127e 0x7e46d8a8911b6) (w 0x18dc00f857b148d 0x2aa2069c38f127e 0x112a0f1c6370af6 0x1f5c207821904e6))))) (q (q (q (q (w 0x2a1424081e7141a 0x6c403186ed0dd6 0x10942c383670c8a 0x1b1a139c52903ca) (w 0x25b429e83a716ee 0x1bb4375896303ce 0xa7e29481e5084a 0x23521a3c1cd080d)) (q (w 0x2ddc15d86bd0432 0x7944b68a0d081e 0x143c09543698a52 0xf241d381b30876) (w 0x163c1b487890f86 0x133c26684c5053e 0x10942c383670a26 0x2e920d9c52903ca))) (q (q (w 0x73429d82010b2e 0x1b1410c87dd0e4e 0x1f442c782bb0d8e 0x1c5c3e1874903ce) (w 0x1e6414982910dd6 0x1c443eb879d0f2e 0x24cc29481b312be 0x109447f894b0a26)) (q (w 0x7940a6838b124a 0x1945d241b381a6 0x1c9c0e6853b0402 0x1f4436282bb0432) (w 0x1e6414982910e92 0x252c4af87110f3a 0x1c5c0d981e511fe 0x14f421287890792)))) (q (q (q (w 0x34c294814d0f86 0x1941498ca480cb 0x79421288ff0e22 0x14a40a687c30a7a) (w 0x26ba032c0d31266 0x1f5c032420186d6 0x79449985290402 0x196212814d01a6)) (q (w 0xcf4335823701a9 0x9644ef881f0f66 0x22544ae83291186 0x19426184cf099a) (w 0x7c0d9885b0586 0xe3c1c589251182 0x1961ec80c2803f 0x34e51186cb1399))) (q (q (w 0x153a06ac6110dbd 0x1eaa0a6c11908d6 0xafc55c814d1762 0x6ce00f891508d6) (w 0x16ca10cc2970479 0x15a11bc24707b6 0x2e446d423d8c82 0xa7c3578056853f)) (q (w 0x9e61d4827880af 0x206142841f0101 0x31f202bc05711ad 0x1fc11e88d90172) (w 0x2e61d983f280ff 0x28202bc07f00ad 0x3ac42b407f8776 0xf44048423d90ea)))))) (q (q (q (q (w 0xb5c13280bf018a 0x245a048c6d90602 0xd0c3b08285149e 0x3fc0338091057e) (w 0x41448381071146 0xa143528910817f 0x2fc41a181b3122e 0x228c04880bf0b12)) (q (w 0x41c0828631057e 0x228c3a680ff00ce 0xc1419e4067857e 0xcf442483408123) (w 0xc144518534817f 0x1c7433d4265857e 0x25ea14fc1e10e92 0xafc3d942c389e2))) (q (q (w 0x14ac2ac890285af 0x1dac1df86e486d3 0x16d413685450bc6 0x237c486869d067e) (w 0xe2e18982b686d7 0x17c41b5860f16b5 0x182c30384270716 0x28343f584410876)) (q (w 0x1fec40087491366 0x3ac32188050ffa 0x1cb448588690ad2 0x17441968493096a) (w 0x228c1ef8c0f09e2 0x20a430786e6865b 0x139c2a085690172 0x15bc106436b8956)))) (q (q (q (w 0x2b244438909034a 0x3c41b5890b0c76 0x267441580570516 0x266c27384ab02ca) (w 0xda4238884b065a 0x2152196c6651222 0x267432088a301fa 0xda43a5890a86d3)) (q (w 0x306c4ce822b00ae 0xcb41d484b1050e 0x572143c9071146 0xa1c48b432d81ee) (w 0x1ad435786a9122a 0x4d448542879222 0x16fa1b4c8a3026b 0x2834058855d0fc2))) (q (q (w 0x14a450388050ff6 0xda434485d71212 0x206c3b483690ada 0x1a2414385d70d6e) (w 0x15a1b4c6710a16 0x228c217436b85ae 0x95c18a8c76871f 0x7342ae8a6b0162)) (w 0x20143fd8749141a 0x24342c98643159e 0x24242b286890bae 0x4af)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8121024599),(1,2072663),(2,1135026966690889852),(3,131956831363177),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,139103322169497),(14,4685941425715099959349),(15,16912449623),(16,59380540940341),(18,1535780800925171729),(19,99512312578073),(20,66498889919007499012456581),(21,846777897163235461),(23,1044953874766020741),(24,8154397711225463095432),(25,6936718951975306297477),(26,76473782548131927001776290),(27,138555177050236),(28,1044953874094530696),(29,1135043453593067613),(30,1148522921024987298),(31,132506654990512),(32,1400758030899666997),(33,423332035787274527902787587721293279256601),(35,999917878961578119),(36,8892371094902654230732),(39,8560329700476840444040),(41,972878685790216327),(43,1474612),(44,7932847631706153353351),(48,140200551743609),(50,8154397742013869072526),(51,75263528292709869007544406),(54,14499438108649850052614),(55,936845490053587077),(60,76473450466207301819949201),(62,386578382959305066761281567924922548912145),(63,981902930092851399),(64,132501822644359),(67,9408961006405741690977),(68,67),(69,9408852906269715611783),(71,9408979023553701060770),(72,139100973105333),(73,77078097870501145153880262),(74,131402243891334),(75,4683326650489069047411050351887272877389676561),(77,1035947774888738918),(78,5132058769976568396451934513971388),(79,77078097884002593556127901),(80,981902929958592674),(81,1144011620587798544),(84,76473561187221734788710557),(85,972863841443692677),(86,9076798003793396162710),(87,3468267136524231106586),(88,196819494412367),(91,136905641222359),(92,9408947495057036656859),(93,170981440938085),(94,1697913691145871398),(95,1085471976150442146),(101,132506654990502),(102,9150125549145909796889),(104,127008022667411),(105,762603103169222970812085280774),(106,1130504673687797908),(107,136903627571381),(108,139104932790453),(109,7932901679850289528979),(111,8855419053362740609158),(114,1008905282778824725),(118,11474338740137854648345),(121,9372085523859664683140),(122,1098979476296196244),(125,2213847997219260760072),(126,1148557008704086178),(133,1121520014622662801),(134,1139534415280054460),(135,98966516703367),(138,1044956624082043078),(142,1040455223410442399),(148,3394570222325865807880),(152,4828624540776705357661040369386823549368762406),(154,77078356138419075733569622),(155,69824827269151),(156,153933305774087),(162,1130522268155822230),(163,1085494518957662374),(164,2474681780119004701627357191184404),(165,8892371093803612373128),(166,118209849270407),(167,77078097884006441846825117),(170,8191340761509711290510),(171,123709487833223),(172,98966516727829),(173,1085491220154384599),(174,169328817643540),(175,136351858229301),(176,1148541614803255455),(178,123709958094993),(179,80273342496881),(182,83569595031573),(183,126039851738175487900819476),(184,76775681939149551442723022),(185,13135149190774271000612),(186,85839452097665674579779604),(187,1108018014988288207),(189,9076798003793396162695),(190,1035950524204638342),(191,623994626140793125587750502557),(192,1071984270166999255),(198,170980971159605),(199,1860055372158091323),(200,108312969494662),(201,25233924197),(202,1085468676138983581),(203,136905574113505),(204,1878068121400131637),(205,8191210155471250104470),(206,8191210155471250104462),(207,1148557009375387855),(215,1013394038865428615),(217,138550613057660),(219,123153423343712),(220,1040449725516685462),(221,1085491220154351761),(222,468430992873865269),(223,139104395829405),(225,70126220901799928511389849),(227,140204443983974),(229,1387177408264028205),(231,9335151509363181977757),(233,10920981455571102408721),(234,1391668916484743172),(235,136901949825181),(237,11544076420),(238,12080947332),(241,1121530463137497241),(243,15385052988466640076877),(245,12819161239),(246,15436464295),(247,15436406918),(248,1148519071861719197),(249,12581165904211053289492),(250,139646433435753),(251,8121016390),(252,1823994134646661126),(253,1117025213370474616),(254,572013784303312916),(255,15201058422391413899296),(256,31435871780660140451348487),(259,3837138959907057508360),(260,1148555360108077246),(261,262474421858096359176795267092),(262,544992731664162836),(263,1612349146718330950),(264,37480611392548597035008028),(265,139650795937950),(267,131953946140816),(268,9002839869817432989828),(269,8121098327),(270,1148554810553204889),(271,139104932503700),(272,1139543211641364661),(273,936845489785151630),(274,102266259734690),(276,77078356160951372085706926),(277,140200551743650),(279,572004986935099423),(280,279808000370424893023302664236),(282,11879620740),(283,16913375373),(284,972878686729740421),(285,8121016407),(286,1080949682677350421),(287,1085491220154384591),(288,9408979024645091754008),(289,62871669742819338093822097),(290,8117414155484079988869),(293,262463237744585288282276012038),(294,1085471976418918562),(295,1116978479696379925),(296,1148557009912176828),(297,38085074311364760010285086),(298,1144000077460652053),(299,631422266560896249392280551455),(300,828761848111423633),(302,62871743390167550533894278),(304,423386195406520328),(305,9076843046387410583686),(306,9335137986467121537110),(307,3800484171886945943577),(308,77077913394048259457540272),(309,1008892088639291413),(313,2150192940648814958312175272402961),(316,138553499295951),(321,1085462628489371784),(323,131955757621334),(327,127008694296791),(332,9408911453064871403718),(334,77078171666480789948981368),(335,1950115816611897380),(338,11363757328497979400217),(339,76473782561672414241456312),(344,9150301217023463555192),(345,9408852909568317645007),(346,9150598491985956544632),(350,136904701657303),(353,1148550411231887567),(357,1261061225534709785),(358,170428396429350),(359,77078171598925696362324088),(360,1013428677844246687),(361,1603338098971279413),(362,188022998622239),(363,1148550408278655129),(364,132506252460252),(365,1013431976446238877),(366,549493036447744019),(367,1148550411701575856),(372,1085491220020134033),(376,9150598493085333971064),(379,103915527094429),(382,1139514621721690274),(383,11400556268545377058869),(387,1144037465621373086),(388,7969930297429825101959),(390,9335137989765656592546),(391,66527433310261),(392,136903761068056),(395,619042864433931441464321237149),(397,170432825565231),(399,9408956492908697215096),(402,123709957996637),(405,77078097884006442517938335),(406,169328817643549),(409,309519165997544756919495245870),(413,3911083585281550499844),(418,80273342496835),(419,486445391383232557),(420,262474421489161483201370275844),(421,37480832969660160073408558),(422,1391668916484874293),(423,887298196832829572),(424,896305396087570564),(425,1134993976039800895),(426,124804368744580),(429,8855473044874510975029),(431,1148550411634589855),(433,13691822212),(436,9408979012007016472662),(437,1148550407003512884),(438,1468220762757849094),(439,1333132017067753480),(446,1139547611432943769),(447,8523368657784918950023),(448,9408924967162288111778),(449,20804182054),(450,495452590638014512),(451,972878684850643080),(452,572010485164728340),(453,20805312562),(455,9408924972110023598166),(461,136347764326487),(462,1715931938147852326),(463,4612122912673367269396),(464,1013431426018943123),(465,1148555360644874399),(466,77078356133924276428005582),(467,15053020595190753755202),(469,923326993851793540),(471,6913040437),(472,932334193106534532),(475,986377388634980484),(476,1085498367919530129),(477,119860593524899),(480,1144034165945630846),(482,13209201878897367883780),(484,107606942200102012205023309),(485,1044953874564694152),(494,8707854109071897624645),(496,49267047950581860596768774),(497,1148557009912398008),(499,626465065462807764450294734984),(501,65289927291495658212761735),(502,950348592085876873),(503,9408686253838492180628),(504,129661352860747545828704270),(506,7933050298088102748294),(509,1076479072627450006),(511,7895909108658213396501),(512,32038969419713175659626500),(514,74962182511230070920511590),(515,486445391383232548),(518,93096623288861797659746357),(532,9408956494009484279928),(533,7896017197252722999317),(535,1148550411634450594),(538,616567892894381771112538046560),(539,131951194325124),(540,3394570220676598366225),(546,572004983512473625),(551,1148554810352263352),(553,1966243),(556,999917878962077846),(559,123709488226454),(571,1080963426908545158),(572,139102583455768),(573,77078319244940824859238572),(574,186923352809492),(575,139104932913377),(576,3837138961006569136136),(578,10939588632),(582,1085491220154384529),(583,562997785734299677),(584,1080987620258488526),(587,414365252726267929),(589,1148554810352263384),(594,1148554810285105372),(596,9150598490336890830968),(604,76171182036733108272144434),(605,391851654515171353),(606,138553499295900),(608,7969930297429825101969),(611,132503634845858),(612,8121016382),(616,1098981675520925859),(617,138546988744801),(621,15503483006),(624,123709689569413),(625,1085491220020134093),(636,9076784491345179041942),(637,9150233644879191466009),(639,7969961827575153287318),(641,4612055330641208877076),(642,139104664338552),(643,5152341173534668555024111376777366),(646,1117024657507024993),(648,9298163434072474353694),(649,57181517570055),(650,136904298913973),(652,5111704542923278284822045606903944),(654,8892402629995650343087),(661,1148557008301678808),(662,1884387),(665,132506654990470),(666,9335137972173671932066),(667,68010231796101449700802584),(668,684616420914790424),(671,18858000422),(676,9076770979995400216723),(677,136905372737758),(678,8892375602351109079176),(680,66801121464005690922311816),(681,562995036955230237),(683,1085494518890553540),(684,140202833805519),(686,196819964190821),(699,9335151503313519001757),(704,311998672742772290377899892766),(706,68010121102126211715170406),(708,16980582581),(709,13208422760010325221414),(710,1468216364241313798),(711,18790686725),(716,139099159863317),(717,1148555360645005502),(718,1878069771070382157),(720,196828621234277),(721,13429788193594314162220),(724,4464607518978239930438),(725,3800484180133484576788),(726,562997784324841497),(727,138554573168812),(728,1035913683047718933),(731,76473265944738765915865238),(741,62129320009781),(744,140202833731759),(745,16107118679),(746,1135006072345427989),(748,1139543209560907938),(749,1148550411634614491),(752,132506252435609),(754,1139547611433017497),(756,126454776930409),(758,9408947495606993428642),(760,1148557009710866622),(761,454897650782060564),(762,1013430326641549469),(764,1013428677374435525),(768,596757224676790188222083743768),(774,139103456428220),(780,76776124611460026982842572),(781,1143983581094977623),(782,11363757328498918924313),(786,9408979022450364006557),(788,9408920465212465315952),(789,999917878962077875),(790,15100485719),(802,153938137653265),(803,1112492474403037317),(805,2535563663694314068745031096877060),(807,9408924972660920287394),(809,1148557009576755357),(810,105014904504479),(811,136904768684216),(812,257522055503875428754869354504),(816,16980295780),(817,9408979022453518598306),(823,74357940935341591244529842),(828,1135033556780458077),(833,139104060407996),(835,1540284404713701407),(837,1337638915230441525),(838,132503903371409),(839,8265109703064537825376),(840,846776246755074181),(842,10367633177658144497689),(846,140203706269886),(847,846783027168961058541601914886),(860,463918595878305799),(861,170432825442335),(862,1769950938648330244),(863,1787965337157812228),(864,9408979020801566482594),(865,15237379929192672763923),(868,9408947495606255190178),(870,76472860107361944446631960),(871,1085498367650955409),(872,3547445),(873,186925366075460),(874,1396285221623996436),(875,9408961005856053010647),(876,103915996954786),(877,37480611392548597034950684),(878,169331569164341),(880,1144051206965936152),(884,1144000075715223573),(887,3449113),(888,9187586568370605432985),(889,3514649),(890,3547417),(891,9298244511517264969932),(893,3416349),(894,11363649242107862032389),(895,3514653),(896,3547421),(897,12348547133),(898,77078245480486927143993488),(900,1085470876638658719),(902,846777896559460511),(903,139654621692001),(904,423386199231971366),(905,846776246755074196),(906,105015844151461),(908,227056064118871),(910,3547433),(911,1085468677414076575),(912,14942340130748496445506),(913,1783483730447679532),(914,270245116848054292),(915,1819512527466643500),(916,1842030525603495980),(918,139100905914530),(919,3088743),(920,631422264826731199368785027217),(922,2531609),(923,4612235516959112183837),(929,3449143),(932,3547447),(933,8121016373),(934,855785096418181265),(935,1067419639053328437),(936,3350845),(938,544996035031523366),(939,3726656679138581430292),(940,9408979025202968518818),(941,1139547611433017528),(944,1148521271421845649),(945,2555846082668395372912200869314599),(946,57181517570118),(950,3252551),(952,77078245480456139811684514),(953,140195182403647),(954,8486204919017993150497),(955,12616982577),(958,139102919237789),(959,139101979844796),(960,80273342496875),(962,1261037034869563397),(963,8855265917228494487568),(965,103915996545052),(966,37783433323419794349195284),(967,15089733919008555704326),(968,1148557009711120574),(970,102266460979345),(973,139104932995287),(975,1148541615004549255),(976,80273342496868),(977,51682885410841),(978,9408947495607328972962),(979,1261061223655571473),(980,132505782591621),(981,1134987379439861884),(982,139104663568484),(984,1080983771162443888),(985,1148550408480137378),(986,1143994578694602878),(987,15436030057),(989,963850593599782998),(990,1035908187637710950),(991,684627416702812184),(992,1008886589873487968),(994,3514711),(995,309521885896220999690804895773),(996,3481957),(997,711652314142883973),(1000,3481959),(1003,227055460081702),(1008,15976492713680587997231),(1009,1013428677844263057),(1011,1103503968993730758),(1014,1139511872942645421),(1016,10330604557878645956628),(1019,1085494518890045575),(1020,9002839869819446263945),(1023,11879637126),(1025,1148550411634221218),(1027,1117012568181407864),(1030,32038969451238373051219972),(1031,9113547359708362563741),(1032,117653515968549),(1034,69824827244575),(1041,188025011888159),(1044,4464580473187864035348),(1049,846778996876394641),(1055,1387164214124494868),(1056,12349472829),(1075,188022327394323),(1081,139104395952301),(1086,841831266974935051541877407748),(1089,139099160911924),(1090,711649014467035166),(1095,139104865665144),(1100,1148557009912430780),(1104,1148557009912266936),(1106,13208413748962578186278),(1108,13208413752811003355174),(1110,1148550408748392593),(1112,9187550532977523703905),(1113,1121495824964231316),(1114,267426484283635804529978802196),(1115,123709823844559),(1117,1121530463137751224),(1124,1080990362527146085),(1136,8892344075504718643407),(1138,15101255887),(1139,1067480669532848326),(1140,34088887427092),(1141,153935184920601),(1143,9408974517204690936015),(1144,136905372401817),(1145,11400641839687277518884),(1148,136353804001366),(1150,1116972980930379896),(1152,9002857885867424759941),(1153,1139530566855147724),(1154,1098981675722277045),(1159,71939609662750368669941926),(1167,207262103019558),(1174,4464580477586380333081),(1179,139104932782233),(1180,12752224305),(1186,1116962534630105175),(1188,1139534415481471191),(1190,1148555908722958540),(1199,22952001623),(1201,3416421),(1202,169328817643545),(1204,3383639),(1206,3383607),(1207,1044953874766069958),(1208,279252316102795284),(1209,34088417493017),(1210,123709689569415),(1211,140203706269907),(1212,18858360919),(1214,227055460081726),(1215,20804255797),(1216,1531292599292977172),(1217,9408852906269715611798),(1218,134702322122872),(1219,9408884439714182652111),(1220,828759100137685149),(1222,119305065463832),(1223,1148557009576755388),(1224,69823657410009289765077124),(1228,24093073512),(1229,981902380337037398),(1230,140204712886453),(1231,6973684494967648698500),(1232,1139515721770090655),(1234,1148541614803320991),(1235,136905574113496),(1236,9003020033042101878880),(1237,119307280056406),(1238,1148557009375109293),(1240,2548021),(1241,3416405),(1242,1878030185027371028),(1243,1040450275608510614),(1244,1139547611432943800),(1246,609133602681357510002217107588),(1247,1148557009576886460),(1249,136905372663992),(1252,1121530463204991192),(1253,132506252443864),(1254,169328347742228),(1255,136905774579798),(1257,139104060145843),(1258,262470492037476332793191841836),(1259,8855450585157538005104),(1260,127558852304982),(1261,1148550411634393254),(1262,139104999932085),(1265,3088693),(1266,423386195876323348),(1267,1022637306046628744474680197158),(1268,136904701575303),(1269,3416373),(1270,139102986592444),(1271,1139543210634739869),(1272,1265544484197122068),(1273,139654890127481),(1274,1148541614467711129),(1275,3025572302003441532948),(1276,119307280253014),(1277,196268329041940),(1278,1148557009174143191),(1279,3514709),(1280,25300885557),(1281,1134990675491397656),(1282,66527433646133),(1283,25233924199),(1285,1819512526996881452),(1286,3383655),(1287,9335065933273479381197),(1288,563012082741321781),(1289,16712081561),(1290,1148554810553467064),(1291,1148550411231420569),(1295,139100570386589),(1299,3837377663882857152520),(1301,972878685119127685),(1303,1148557009711120606),(1304,13134568226422474448964),(1306,132503500660909),(1308,1148557009576632508),(1311,10920940921526195453990),(1313,9187582014187469807640),(1314,16711999669),(1315,136905708339381),(1318,9408979022452847386812),(1320,1080981566702493782),(1322,11678310534),(1324,12617900199),(1326,1148555905367113890),(1327,20804591666),(1329,1085498367650930864),(1331,98966515687445),(1332,186923151155220),(1333,20804591678),(1337,169328347742233),(1338,1391629878721413128),(1339,1387137825643986969),(1340,571986291881926681),(1341,120958427046041),(1346,279244069765586952),(1347,36875853429412795251048468),(1351,169880385634374),(1357,414376247842512916),(1359,963849490866053129),(1360,7674638263315883761806),(1362,8117553784115361456276),(1363,136904768757913),(1367,1531292598621413396),(1368,1531292598621413401),(1370,981897982155882520),(1372,118759403757701),(1373,1121530463808970936),(1380,1148555360443572383),(1381,9335165022359006937269),(1382,1112492474403037348),(1383,544994935452770340),(1387,114852565098909483380998204),(1388,139103322177741),(1389,1013428677844271263),(1392,1612345848116297798),(1394,1013428677374484637),(1395,1013430327178879133),(1398,7969930297429825101957),(1400,1121528813870317752),(1405,126458199326803),(1406,16643924073),(1407,51683221233684),(1412,8302021240249378193558),(1413,16107118697),(1414,140200350449823),(1418,8117414159882394960005),(1420,1071984270166909094),(1422,1148557009710989502),(1429,136905372737720),(1431,5172623587369781914494649096257638),(1433,139653010104420),(1435,9408965512754818957487),(1439,119860593524836),(1448,170431214927879),(1449,1261037034802487321),(1452,1148557008100319422),(1456,1148538315999994054),(1457,77078171589914098054824056),(1460,9408947495606859612358),(1461,414365252726235156),(1463,140204712845471),(1464,1144031960680374358),(1465,1148536666665402575),(1466,9150589481488032718968),(1467,20804059155),(1468,1148548761964372158),(1469,20804157447),(1470,1148550411634622679),(1471,1531279404817391621),(1473,107599010140684363347304516),(1474,20804591669),(1476,981886983952621719),(1477,136903627546777),(1479,123709958062287),(1480,1135043453593198689),(1481,29058981941),(1482,123709555335327),(1483,1148550411634589886),(1486,9150292209824074612856),(1487,33853833920188962826453008),(1489,1040453574210543826),(1491,227056332455986),(1493,74357535061933774001586313),(1494,7969822189595405648007),(1496,7969961814929628668051),(1497,1783483730447704081),(1498,1144031963700273247),(1500,972878684850651271),(1501,138554572218465),(1503,170427658051593),(1504,31433842359558615108583432),(1505,131957436235919),(1507,1148555359906750654),(1508,140200350515359),(1516,132506252460247),(1517,1085491220154261661),(1519,153933708468241),(1524,20871626839),(1525,51682885484597),(1526,1148554810553540792),(1527,1135030259923492960),(1528,9408961008054606168217),(1530,140204444549301),(1535,1148550411030347951),(1538,1148555360108077278),(1540,8560329705974398500998),(1541,132506252443801),(1544,77078245480486929828659406),(1545,1121530463808970968),(1546,9076770979996205965462),(1551,51682885386278),(1552,139104060407965),(1555,15385071003414905135124),(1558,1085498917742166204),(1560,1148557009375518910),(1561,1148548761964232863),(1565,8855504629451168391316),(1570,170432825565215),(1571,136904701649049),(1572,9335133486166498844820),(1574,9371954918371362455710),(1579,1008926177124515936),(1583,11678310551),(1585,1540300897388216351),(1586,22885687349),(1587,15238406781248694181926),(1590,66527836307559),(1591,136904701575352),(1592,572013784303312944),(1593,4464580490780049965076),(1594,13134550210374361653293),(1599,1400675013476393010),(1600,170431215026229),(1602,544992736429195317),(1603,860254056261410869),(1605,66527433646142),(1606,1387164214594281522),(1615,906280312266837836901995102254),(1616,132506252460185),(1617,1139543211976663193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754596 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee44258bdf1055 0x157402b85b505ae 0x283437a88a31726 0x242450388050ff6) (w 0x221c1c7890b04ae 0xa1c20b852109ea 0x8fe278823e84af 0x8fc4cd84e705b1)) (q (w 0x57211fc28704ae 0xb1a12bc0f705de 0xc8c26389891356 0x171c2e885230d3a) (w 0x12cc256899b09e2 0xb1e28586411146 0xb1c43480f718e5 0x204414d841b0926))) (q (q (w 0x1904143823f11f2 0x24340f28130858f 0x4c63fd8a0d100a 0x242c2ed842f097d) (w 0x180c30387c70262 0x228c43480eb0876 0x124c4d986890bae 0x4c648a81930ffa)) (q (w 0xc4c16cca6b1215 0x171c477869d0af2 0x12cc256899b09e2 0x64c40287490262) (w 0xb1c02b82d71096 0x228c484823f11f2 0x4c61b482870c82 0xdba11fc38b067d)))) (q (q (q (w 0xb1e1368285153e 0x4d216bc6d900ad 0x15c48488f9037a 0x190445183130d82) (w 0xda648f8642826b 0xdbe13280271095 0x15b41b78a0500ad 0x245409a8c311216)) (q (w 0xa1c09889070d62 0x4d607b88688263 0x12d453b8c0b1095 0x2014368883f026a) (w 0xa2c48488110326 0x240c06582d8826b 0xc3433385a514b2 0xc1445189dd0d06))) (q (q (w 0x182c5a842d98626 0x3ac485887d0876 0x240c43483df007e 0x12ac25a84b116fe) (w 0x243419f82d90926 0xfe132884b060a 0x12ac25880491205 0x131c16382211216)) (q (w 0x1c744d9841b007e 0x64c40287fd0e92 0x99442588a31212 0x241c48a813500ae) (w 0x4c448b86ab0d46 0x129c24b403f850e 0x106c2bc864e8093 0x4d618280568263))))) (q (q (q (q (w 0x64e180827f067d 0x88631d866b0d35 0x1e5413f86550339 0xb1e27e8b62850f) (w 0x100216cc11906fd 0x23c44ab42938526 0x23c4448430d858a 0x210400e436f858a)) (q (w 0x24ea1bfcc7104da 0x24bc2bd8057075e 0xb1450a86570c62 0x24ea1c5ca1308ea) (w 0x15842bd892f06fe 0xc3450982c50cae 0x2eb21c7c4750716 0x44421b43b580d6))) (q (q (w 0x3fc10c4111876a 0x25a10cc631058a 0x1aec3c683bf8e86 0x42c41a81e5125e) (w 0x1a9c25384251242 0x2ee448880dd09be 0x22410c8437029a 0x18c40f1893b1286)) (q (w 0xb1402b82391426 0x2b320f1c65b063a 0xd0c19e89050e2a 0xb1410cc6310ca2) (w 0xc0c0f1887487a3 0xf4402b8a1305c6 0xc1456541e380ae 0x78c1b743d19372)))) (q (q (q (w 0xe2c18683b503c7 0xe3c02b83d112aa 0xdbe50982c508ea 0x3fc09e811103c5) (w 0xc3411c836f086e 0x15c1e889550716 0x284c1628475071e 0x78e35389208223)) (q (w 0x222426f8be914d5 0x2452186c9071236 0xc34353836f803e 0xe2e1828534861b) (w 0x2bfc06e88b304a9 0x249c30d8897099e 0x18c455d830d122e 0x2fc32a83130f66))) (q (q (w 0xe2c523861f146a 0x11bc234857d0582 0x3d205fc2c11386 0x5c00684d1133e) (w 0x2fe31882c1017e 0x21d411e81ad073d 0xc00f842510ae 0x24bc139893a81eb)) (q (w 0x1d842b0857b106a 0x250c22982c117ea 0x9cc353895684e7 0xc00f80f50606) (w 0x11bc23489211222 0x86207ac85700ae 0x6ac3c342198582 0x10942228a9b1122)))))) (q (q (q (q (q (w 0x78c16085151222 0xc0c43a823d094e 0xf444ab89550432 0x18c416080f5142a) (w 0x22405f885700ae 0x12e205fc11100ae 0x3d6221828b0006 0x12b43d84219817e)) (q (w 0x2e5428f82db04e7 0x20543d188910986 0x215c05f82190516 0x1ec210cc46f0222) (w 0x12b4186c629171e 0x129407a838f8966 0x11bc05f821912ae 0x104c05c87b081eb))) (q (q (w 0x13b436b85230af6 0x86631c88e508de 0x8644ab81fd125d 0x184c131421981d2) (w 0x27a40cb83db86ea 0xf7e31c846f0af6 0x147c29284e513ad 0x12cc13943e591ca)) (q (w 0x24ec1f2821910ea 0x3d448888e507be 0x44442b80bf08de 0x86627b80b881eb) (w 0xa2c41f834d0b55 0xa2c0f2826684e7 0xd360318b9e84cf 0x15ec4f483db134d)))) (q (q (q (w 0x18e449782671276 0x109424f875687b7 0xc497895501e2 0x215c1ed89110516) (w 0x1b443a486d487b7 0x1d8c15c43f38f26 0x25fc4b281cb0712 0x1d24368828b0f46)) (q (w 0x109424f843b0f26 0x24440788003003e 0x215c4a183db08d2 0x127c21d41cb9242) (w 0x44407a81ca87b7 0x6c453c40f5817e 0x72e4158887122e 0xb8c18980f111d1))) (q (q (w 0x2faa1fbc3410686 0xc8c19081cb176a 0x9cc48441cb8626 0x10ec4c08afb0643) (w 0x3c40ae873b13fe 0x944c04323893e 0xc8e2278322804b 0xc8c48b80250145)) (q (w 0xbe41b786a701e2 0xa140e5833d05c6 0x270c23483f7098e 0x7c1f98980804b) (w 0x9445180f10006 0x94a012c9c308d2 0xae42238ba70fe2 0x5744bf82ed0712))))) (q (q (q (q (w 0x1d24212849f0516 0x25a43c986d10dea 0x28e07889810f12 0x8fa0aec81114e5) (w 0x17fc2c9867705c6 0x20ac3018285083e 0x27fc40987a70876 0x1cec368896d0de6)) (q (w 0x28c145815d0e66 0x72e078857d093e 0x23c3c88c2d1131 0x245c4e7823f8eb2) (w 0x1e441542539146 0x1bcc62287a7110e 0x29cc399873b12da 0xc45180f11022))) (q (q (w 0x6b437988ea80f3 0xc2c15088690e76 0xa2c129807905c6 0x3c40e5836f0006) (w 0x18d411f40798afa 0x2fc03c80f48397 0xc6c166834c80f3 0x741018583045a)) (q (w 0x84638868b01da 0x79414581d10ace 0x185c3088316803b 0x8fe00e84d2845b) (w 0xe12129c2671269 0x14fc32242cd84da 0xb34417828b03ca 0x99c59f42cd850a)))) (q (q (q (w 0x16d416685ff082a 0x184434d859b09ee 0x15f4326861516e6 0x3202166c4690c72) (w 0x25ca17cc28b01da 0x107c17c882f0362 0xb3418983350bfe 0x12c04a42cd8afa)) (q (w 0x30c2fe88e7018e 0x20bc142841f115a 0x1bcc4b287a705c6 0xae43a0874713d6) (w 0x8414581e501e2 0x94c1668593046e 0x15f4234879b047e 0x2c344a04025804a))) (q (q (w 0x30c35382e3012a 0x164c11b83770cee 0x107c2fe85ff11ce 0xf6c4188603050a) (w 0x1bcc4ff88130f4e 0x127c41f873b0da2 0x24a449f80f10516 0x184c15e879b004a)) (q (w 0x18e42be84690c9a 0x25628083a2804b 0x3d405f802500f1 0x1e619b817e804b) (w 0x5fe32686391215 0x8fe0888025109d 0x66407c87cf0789 0x14a4139868b0cb6))))))) (q (q (q (q (q (q (w 0x2144370842506de 0x18dc31a884b08f2 0x290c32642cd8c72 0xb8c49c838485f3) (w 0x7542cd8c8d0b6a 0x9cc0de80f90626 0x217424d88510ace 0xb34326861105f2)) (q (w 0xb362be89c30516 0x120c24582370309 0x21c03c86010bee 0x17042178803089e) (w 0x154c41e83af10a2 0x10942be88430516 0x11e41b786a710ba 0x8fc16684691096))) (q (q (w 0x3d405f8111004a 0x2a1c2978a26804b 0x17fc177873704da 0xf5c02d883d02b2) (w 0x17e455a854d0966 0x120c14d811507f2 0x213c145841b0a4a 0x11e421280370cb6)) (q (w 0x1e6425854b0afa 0xf7c55a83d702e1 0x15f4344807911ca 0x152c20d85250906) (w 0x21441d7884e80f3 0x15f403c885d0c9e 0x210c426898d0836 0x12c2a640798c82)))) (q (q (q (w 0x12e20d85f902fa 0x12c24d87a3122d 0x149408a854b0986 0x2502025c57d0836) (w 0x12c1ba84ed04a6 0x106c2a58525022a 0x9cc48c404b8afa 0x249c24d80f11236)) (q (w 0xa0c416404b8096 0x4b444481a500b6 0x21ac0a786c911d6 0x24942a984c30d2a) (w 0x72c07884250f46 0x247449389070c6a 0x12c2378469114e 0x3d401280790516))) (q (q (w 0x2bfa025c111017e 0x149424984c301e2 0x21e2a5846f0836 0x1bfc0d5817505c1) (w 0x1cec41586110c2e 0xa1419b84c71826 0x5c4177861d066a 0xdc434842b0bfe)) (q (w 0xea456c84b307ae 0x124c595857d0536 0x228c237841b0a4a 0x5f60d2812682eb) (w 0x16c3a3882b0de6 0xe5c0788c45050a 0xff41fc88870bfa 0x21c0ba899b172a))))) (q (q (q (q (w 0x120c145857d0d12 0x152c237841b0a4a 0x5c41eb807e810f 0x21c47283df022a) (w 0x106c2a585250906 0x1fe2be868908de 0x184c00e82bd1235 0x15f431c864d1232)) (q (w 0xae40768918803b 0x20fa043c28b03ca 0x10941b28171951e 0x184c48c826301e2) (w 0x246c31b8c1313d2 0x15f400e8907010e 0x32435e401d8516 0x204037870b0f82))) (q (q (w 0x20b40da8285083e 0x23ac09c812d00c6 0x154c34a886b0b1e 0xc2128889124a) (w 0x11a4483813701e2 0xa2c03f891d003a 0x3d401280790112 0x760258111017e)) (q (w 0x24fa012c60b1535 0x26d2025c93304ce 0x23ac1cf86ed0c16 0x184c4d3406f81e2) (w 0x1fe23482bd00f3 0x2fe49d874b12a5 0x2524472810d0f61 0xe3c1f240c988c6)))) (q (q (q (w 0x7405f40f588c6 0x184c526860c817f 0x17c42ad84f70f62 0xae418981df163a) (w 0x1bac2b0896d056e 0x22440d3812b041a 0x24445b780f106ea 0x114c5dd800301fa)) (q (w 0x18ec145801d12a6 0x2c2c106410d817e 0x21d444880e90342 0x3d622980f5023a) (w 0x3d40bac62d1221 0x744a9810d1242 0x1a8c4aa40f5817e 0xa3c275858515b2))) (q (q (w 0x255c2a0862d1222 0x6ae2318174821b 0x10cc08f89750a45 0x474147845908ae) (w 0x18b4488863f06ea 0x6ac0918453021a 0x4343558920821b 0x254c05f80f512ae)) (q (w 0x2eec4a940bf803a 0xc2421b40f5803a 0x43623580d106ea 0x2ac09d806b086d) (w 0x2841fd82988157 0x2b20dac4530f62 0xd6a0e5c63d09ee 0x24441ba8313000e)))))) (q (q (q (q (q (w 0x744a980f50006 0x24bc00385a8846f 0x8dc3c885b51276 0x1c3c31e836506ea) (w 0x254c07a80031222 0xf3c2db4237803a 0xf9c22c423f879a 0x11742a483ed047e)) (q (w 0x114c0e581b5046e 0x1c3c31e885708d6 0x3d40018911017e 0x1b4419641b5803a) (w 0x201417188750397 0xf3c32186831842 0xf2c1c88561079a 0x23241ad423786c2))) (q (q (w 0xa6449783130b9a 0x2d8411b87b10be2 0xc488863d08d6 0x1154608423780e2) (w 0x10dc11b837506e2 0x19940da81190226 0xc488870f0c7a 0x215c00e895301ea)) (q (w 0x8643d840f5817e 0x24844fa863d0826 0x6c1ba837113e6 0x174c48841b59242) (w 0x27ca0dac1b5046f 0x18b4488801b16c2 0xc3211fc85708e2 0x6c4f989f50826)))) (q (q (q (w 0x8fc238862d1222 0x3d44908857036a 0x2fe00e8953017e 0x8e45d8814d086d) (w 0xafc238823701eb 0x18b44a941b580ae 0x23943d84239803a 0x684003820c847f)) (q (w 0x21d411e80db1122 0x215c14784ad090e 0x1e1f2823f052e 0x36e0d0831d0091) (w 0x13b443a825392ae 0x255429285230966 0x32214cc41310ae 0x260c12940c9860a))) (q (q (w 0x1c23b80cf10ea 0x10cc06489550532 0x260c4f9400790ae 0x10cc00388910236) (w 0x86425f40078192 0x18f44d282d1023a 0x255422986a312ae 0x46e573823e819f)) (q (w 0xabc0c8802d0721 0x1ec43f3862b0812 0x28621b84530142 0xb6c05084ad1549) (w 0x13bc067830308ee 0x7da050c0070192 0xa3c584893b06ca 0x47c14c845f001e))))) (q (q (q (q (w 0x1c21b80a11122 0x15c11c89110192 0x744a980bf036a 0x32414c811a800f) (w 0x108c04589568143 0x129c0248a9b063a 0x215c43a81a1047a 0x55c4aa88910142)) (q (w 0x5d40da80570192 0x744a980bf000e 0x1e00e89530356 0x12600e823712a5) (w 0x22e15f846b01e9 0x15c045802710ad 0x110c0038921017e 0x297417040078092))) (q (q (w 0xba024c22500c2 0x1492050c57906ea 0x245a05fc5230906 0x18b445140c98c5a) (w 0x3d63168868819f 0x276208dc4e502b5 0xd402b411d8af2 0x55e0d9885a806b)) (q (w 0xfa0adc1d90d21 0xc48541758006 0x6ae00189068323 0x8820dac0371249) (w 0x106429241d989ce 0x2de05b88ba83ef 0x21a211bc8f30ced 0x29d441f42398006)))) (q (q (q (w 0x1ab4359895c847b 0xa942538236847f 0x11a44d4423785de 0x94e492862f0c82) (w 0xa6605f85370a49 0xa9600180a3003d 0x107429142bd90ba 0x11bc09680631076)) (q (w 0x1e8c49384c30d2a 0x253c42e80f1057a 0x15c48b8003003e 0x1acc00342bd948a) (w 0x7c3708af1059b 0xc15e84750246 0x311c49342d1922e 0x1fe03f82bd05a2))) (q (q (w 0x25fc15c85810541 0xa8614587470e76 0xaf64258aa7120d 0x10da05bc2c5016d) (w 0xf7c42642d18232 0xc4463742db816e 0xbe642682c505c3 0x1294182c6a500fd)) (q (w 0xa642098ab5095a 0x10942eb8553107a 0x27a413183730516 0x65c30986370af6) (w 0xb14160884b00ae 0x7417c82db05c2 0x6aa0cbc641131a 0x213214cc5e5126e)))))))) (q (q (q (q (q (q (q (w 0x65c0da829908fe 0xa4c15d41978c6e 0x2de2149c089056e 0x18c437842998b9a) (w 0xb46168899085b7 0xb8604482ed0c95 0xb4616881131321 0x7217cc11709fd)) (q (w 0xc360cb83098d66 0xdbc1be800313f1 0x2de05b86370c82 0xf63b0803d0e99) (w 0xb8205bc30d016d 0x212a073c0e701f2 0x18bc00189c908d2 0x216a07cc0b70af6))) (q (q (w 0x2dc00e80f90d66 0x138401740b7832e 0x37e00a80de805f 0x3e625983a1095a) (w 0x28ba06fc01901bd 0x15a0cbc5cd09fa 0x11a41b742e1948a 0x1f240b989be861b)) (q (w 0x22c439c83310a4e 0x15ec41f857107c6 0x18bc14589091022 0x18dc3c882e10006) (w 0xb8403f80f108d2 0x6b45b54173816e 0x120c11082390626 0x124c12880df095e)))) (q (q (q (w 0x1734234866301fa 0x2dc078862f02e6 0x1fc2a081c705c2 0x120c06f407f8bae) (w 0x199431782510d02 0x1fe03f801c82e7 0x71e001846f120d 0x1fc0e3846504a5)) (q (w 0x7203fc6710a82 0x1ab400e42518bae 0x1fc23481c704a7 0x71e0d38a7880ff) (w 0xc4625784b701bd 0x1fe317807f134d 0x15ec31b89e904c5 0x5c62128170862f))) (q (q (w 0xa2c483891901e2 0xd941ba836f0612 0x1fc05b82e1062e 0xc1401b407980f2) (w 0xc1603c801d00fe 0x742eb80f90949 0x7442b88236862f 0xa2c30e86d11026)) (q (w 0xdc2ca80b705c2 0x8de00e807f00f2 0xbbc11b84bb1211 0x1fc01b82e1016e) (w 0x27a4131836507be 0x1e44d386130c6e 0x5c443642378af6 0xc5c533823710d2))))) (q (q (q (q (w 0x98c1b28373060a 0xf7c4d389e90c26 0xa2c14d863700f2 0x1e62bd80b705c2) (w 0x27dc21d83c30d3d 0x10945bd847d123a 0x3c414587a30146 0x27fc399896912da)) (q (w 0x241a0b8ca730e76 0x2dc2a081710612 0x1e4186846908de 0x5c617081d100fe) (w 0x8de03c84691212 0x2dc17080a31231 0x1fc03c830d08de 0x3e203cc23702e2))) (q (q (w 0x1fe23784a50ab2 0x2de27682b30749 0x24fc317800302fd 0x2abc00f417180f2) (w 0x12cc0fb417f8006 0x8de31e80b883ef 0x1eca131c30300ad 0xb0402b42b38582)) (q (w 0x109407584388583 0x18d427380b881d7 0x158c5c140b980f2 0xc0e480805685c3) (w 0x2c62182c4c71619 0x176419e43098af2 0xdc41f5430d8682 0xc6e147802e862f)))) (q (q (q (w 0x1a62191c4eb11c1 0xcaa198c5c90a3a 0x41402b432b8a02 0xa5e14b8056820b) (w 0x15a15fc2bf00ad 0xab402b42a98552 0xaae1558056855b 0x15a17ac2f500ad)) (q (w 0xabc02b43018602 0x4260848056855f 0x15a080c10100ad 0x41c02b40ff81fe) (w 0xcde3188056820f 0x15a1a6c63300ad 0xbec02b4295852a 0x77614d81dc85f7))) (q (q (w 0x15a1adc98500ad 0xac02b4377946a 0xdf63f680568057 0x15a17ec2fd00ad) (w 0x26b402b43858ff2 0xe3e4ce80568713 0x15a1cbc78b00ad 0x96402b4027804e)) (q (w 0xe7e360805684b3 0x15a1d0c9dd00ad 0x2e2c02b421f843e 0x35e06b80568747) (w 0x15a1d2c77d00ad 0xa6c08743c39762 0xf6e55c8056821f 0x15a1efcacd00ad)))))) (q (q (q (q (q (w 0xfbc02b43e38c8e 0xf9e53d805687cb 0x562072c29b01c9 0x162402b41598536) (w 0x36606c805687d7 0x15a1f7c71f00ad 0x145402b43f38e26 0xa6e14d85d487ef)) (q (w 0x15a0ebc1d700ad 0x35402b41b38366 0x22e045805681ab 0x15a0abc15700ad) (w 0x99402b438b8716 0x19e033805684cb 0x15a0c9c19300ad 0x56c02b40918122))) (q (q (w 0xf461e8805682b7 0x15a16dc2db00ad 0xacc02b403d807a 0xace01f891280af) (w 0xb021fcc2270525 0x1e448581e50706 0xe0c07689088707 0x1e448582c10516)) (q (w 0x7435289ce81db 0x15dc1ff83208707 0x48c4518383122a 0x183c07680791216) (w 0xfee076875a8707 0x124205bc463016d 0x118c02743fd8812 0x3dc17788e8809f)))) (q (q (q (w 0xff4147823687ff 0x8de276852317b2 0xad457384a90a49 0xb5a200c8e508c6) (w 0x2bb408642438486 0x3f4341410d86ea 0x1a82207c8bd12b2 0x11642e6890f03d6)) (q (w 0xdd431f84570c46 0x108e4b68a6a83d7 0x2b6a1b6c36d15c1 0x1b72213c4630836) (w 0x13dc34b442b93c6 0x7a219c63d0cd6 0x187c156401f8006 0x3d443b42ad8c1e))) (q (q (w 0x10e615f803c81eb 0x124c25383e710ed 0x11064f8812a87cf 0xea41d984bf116d) (w 0x11ac08c813a8753 0x1d443ee413b80d6 0x212a179c5a305e6 0x1c22076c0ed058a)) (q (w 0x72186c30d1342 0xdfc1f589150d4a 0x3b448480791216 0x48c28582bd0ac2) (w 0xc64125437f9226 0x2dec139859f062a 0x221c010818d037a 0x184448a828b1592))))) (q (q (q (q (w 0x273c50a88a105b6 0xaf42b0837f122e 0x237c486890901da 0x142c03c890b0246) (w 0xf120dec91308e6 0xa2c41f82d30046 0x96c10b82248047 0x4d4033834306fa)) (q (w 0x228c10f809104ca 0x2452033c91301da 0x6f4483806714a2 0x85e35389168123) (w 0x241c451809100ae 0x244c0338915037a 0x246359890680cf 0x187c19b83850281))) (q (q (w 0x3dc190421f85b6 0x244c03c890b00ce 0x7c410b89148497 0x7448941f1943e) (w 0x241c45181f0842f 0x92c43480ed037a 0x31c448441f19226 0x9b448980791216)) (q (w 0x141431241f183e2 0x996359891484b7 0x228c0f8891704b6 0x244c07681bd120e) (w 0x19c10b824b10d2 0x1c120f8c03f00cf 0xaca10bc0d5055a 0x1a8c493424b803a)))) (q (q (q (w 0x1ac44ae425b924a 0x101212dc25b0d56 0xe6a136c1df03ca 0x29c03242bd8d66) (w 0x19616b824304f6 0x146a053c4290a45 0x118c276852b07fa 0x190c4f189cc8487)) (q (w 0x12c42e680de84f7 0x90e12189fd016e 0x25244728ad90781 0x3c4de42d388c6) (w 0x283c00c83bb002a 0xb4c31e84ed033e 0xb6e23189490836 0x252416d824305a5))) (q (q (w 0xc48b424388c6 0xc07642d38486 0x5d4282888f17da 0x6f2121c24305a6) (w 0x6f623c800302ea 0x118c4a488e50d99 0x2bf20dec1bd0036 0x5c62b0856b02e2)) (q (w 0x1862169c46315b1 0xe4216dc4631292 0x3cc1b1801100ea 0xb6c20483710fc6) (w 0x2c3e5407588c6 0x102422f8adb00ea 0x90c34482d305b6 0x1d623181bd0246))))))) (q (q (q (q (q (q (w 0xe0c1fd40f382ea 0x3cc44781bd0006 0x223c23780d900ea 0x24a203ac07501e6) (w 0x57c18640d980f2 0x6f60af834281e7 0x20f2121c6a7003d 0x1e40c842d38942)) (q (w 0xb6e330856711f2 0x258c61383c90695 0xa3413b826f1366 0x2f0437686090c16) (w 0x74407887a7047a 0xb6c0d88063004e 0x92a11ec6710cc2 0x19a4153424b8bae))) (q (q (w 0x12dc11e882b1066 0x92c32080671096 0x18bc2bb89070616 0x2dc211ec0ed1146) (w 0x15dc483823d131e 0x244431788a30616 0x2422076c0ed0496 0x1cec379878503aa)) (q (w 0x212c03c890b02ba 0x6b4013864100ce 0x212c0768869120e 0x3b603a864100ce) (w 0x248a0aec6af1241 0x8f635181d58746 0x502125c7a90721 0x249a137c107057e)))) (q (q (q (w 0xb5c0d9823d0ee2 0x35415681350602 0xafc137802d0056 0x572015c107001a) (w 0x26ac01540d586d6 0x119c1ed402b83e2 0x1ef2015c1f10056 0xdac0308b97090a)) (q (w 0xfdc47e812309da 0xafc1e1843706ee 0x1a8c3da415d88ce 0x6cc47e815d047b) (w 0xfdc00d84670786 0x4d4155415d857e 0x354493426f869a 0x9bc0d988a70d46))) (q (q (w 0xafc3e080ff052e 0x7540f8802b02ba 0xae0f8802b02ba 0x248a06ac363062d) (w 0x1aa4490415d8d46 0x4d4526838e83ab 0xf541e7839084df 0x9be1a6826e851b)) (q (w 0x7c401582bf0299 0xa5e13e83428057 0x22ba155c6a512a5 0x1ac401542ad890a) (w 0x56e180815a85b7 0x220c15f838b0115 0x22e0f882db0366 0xa9e332826f054d))))) (q (q (q (q (w 0xafc38788bd0715 0x256c01586a70366 0x46447e42db8116 0xc1c06a430d8226) (w 0xe8c16d40d58a0e 0x1acc4a942db83e2 0x1acc1b58952860f 0xac09a81b3117a)) (q (w 0x22c0f882db0746 0xc8645e836a862f 0xd6c153434b8746 0x254c35982bf0366) (w 0xb6c18b834b0746 0xae0f8802b0116 0x2045c5ed04d1 0x20f8c7a10ae6))) (q (q (w 0xaf44914269836e 0xfcc0e083e4854f 0xc5e00f802a85b7 0x249a0f1c1e312ad) (w 0x78c1a5c6a50d66 0xce20f1c31705b6 0xb411a81db0426 0xb6c1f982bf0282)) (q (w 0xd0a016c1e308e2 0x78e1f982bf046a 0xafc0f1815b0e19 0xb601683f30382) (w 0x284c353815d124d 0x256a0adc2db005a 0xb4509815b04b6 0xac00f867105b6)))) (q (q (q (w 0x11c41ed8234805b 0xafc1f9802d0686 0x56e1d48508805b 0x110c090801706d6) (w 0x11c413181350056 0xac2090c5e11942 0x284c09083ef019e 0xf6c0158443057e)) (q (w 0x8d410b40cf88e2 0x1a944ad83270682 0x4d40d9802b0c5a 0xb5c003814100e6) (w 0xb409e80cf08a6 0x11c415f8bb907b6 0x33e15f8471043e 0x872090c6b31275))) (q (q (w 0xa9a09ec2bf066e 0xa9a0a0c02b0aea 0x4f400381410002 0x4f419041418056) (w 0x11ec16b415d8282 0x7061808561026a 0x7020f1c4db0559 0x57400081e3098e)) (q (w 0xbd401581230282 0x50634480cf005a 0x33c0a086a5124d 0x1acc01681350366) (w 0x57601681350366 0x1ac40e0c01d12b5 0x7449141e3924e 0x78c35386a30427)))))) (q (q (q (q (q (w 0x33c01681350366 0x256a016c15d0282 0x17840ad40cf8d4e 0x18b401541419942) (w 0xaec381807c82b7 0x1d2438085bb0b72 0x8c203ec813073a 0x10fc2c583c700f6)) (q (w 0x1bec4d987d102f2 0x19cc15c87410e8a 0x129c302865d0cbe 0xd5c2bf839482bb) (w 0x78e3a089b3087e 0x2641b383f10fa5 0x177c19985470986 0x52433b8ad70d3a))) (q (q (w 0xd0417182d704be 0xc6418a8609067a 0x78c15d82b90626 0x4fc02a807d02ba) (w 0x129c44981a300d6 0x251c41b829d03ca 0xafc0448bf101ea 0x56c2a080dd0886)) (q (w 0x59c2eb801f084a 0x15ac21c810701fe 0xb40828123090a 0xefc15d40998056) (w 0x224c18981e5077a 0x20dc1f384c30852 0x2b2438280f5128e 0x183c30883371822)))) (q (q (q (w 0xafc04483a90132 0x150408280dd0886 0xac001801f02b6 0x121421c802d0bae) (w 0x142c091898d0246 0x57433b409982b6 0x68c1ef807d05c6 0x165420388970392)) (q (w 0x22413b8935076a 0x3fc0b3842501ba 0x11cc19b8651020e 0x7c082887b094e) (w 0xac553856103ca 0x56c04c895b129e 0x20ea03ec2bf005a 0x2644ad807d0216))) (q (q (w 0x70203ec2bf02b6 0x10d204cc07d02b6 0x2641b58953066e 0x48c24282bf00fa) (w 0x50203ec15b0a16 0x223c4a983ef08e2 0xac22182bf003a 0x48c242802d020a)) (q (w 0x26603e868902b6 0x56c44786a50365 0x1f404c802b0886 0xfac3528036827f) (w 0x1f603e8099027e 0x11d41e8834b0365 0x175c03e82bf027a 0x435989228133))))) (q (q (q (q (w 0x2642b5807d0056 0x7a04cc02b003e 0xdac067413d8d4a 0x44409184851246) (w 0xac00f807d000e 0x1f604c802b0476 0x18b40db86b1003d 0xdac4ad40998056)) (q (w 0xac15e8945000e 0xe2067c099117a 0x1ac1bc80cf131a 0x41c47e85610246) (w 0x26449e802d01fe 0x1544292403980fa 0xd7421f409988e2 0x1fa43a489b30526))) (q (q (w 0x8ac2f182270fde 0x2cbc11085b50626 0x100c20983fd0f3e 0x24c413b85950132) (w 0x14c1d48439106e 0x109400180dd08e2 0x21dc2538947117a 0x1ac15f801f020a)) (q (w 0x3fc08388fd06f2 0x449e863b005a 0x175c03e802b0072 0xac01c8001054e) (w 0x14c1b5800680a7 0xac01c8001117a 0x1fdc353892280a7 0x23f403e893d003e)))) (q (q (q (w 0x256c01680ff020e 0xac01c800100a6 0x26409e89528133 0xe4000805312b6) (w 0x1a9449d40018056 0x2504411888d07de 0xab419b82bf17e2 0x5fc3c489690246)) (q (w 0x110c0c881b301ba 0x414000807910de 0xb6015807d005a 0x110c0c886a70365) (w 0x1f4016891b0056 0x48201cc00100f2 0x246c01c894100ae 0xab40c881b3005a))) (q (q (w 0x110c03e800100f2 0xffa000c1230056 0x1c14437802b8626 0x1acc48d810b00fe) (w 0x175c23a8a150c22 0xb1403c80010222 0x2844000402d8c6a 0xac436402d805a)) (q (w 0x2464085807f0e0a 0x175c31a8001005a 0x11d41628a150c22 0xae08886b30222) (w 0x21ea016c28b091d 0xebc49a40398d4a 0xac00080791282 0xac35281108057))))))))) (q (q (q (q (q (q (q (q (w 0x44c5d583868057 0x24dc35681b480a7 0xac320801f00ce 0x24fc139800080af) (w 0x19c49b893300f2 0x1f60158641003e 0x1f451580f710f1 0x1854029814d086e)) (q (w 0x15c4ae8a150cae 0x11b416280010bae 0x7c03389370c72 0xae08886410056) (w 0x3012029c3cd0bf5 0x15e27e89870c42 0x18842308c5f0abd 0x2e5c6028977064e))) (q (q (w 0x18ec2e084fd06f6 0x1f42178c5680fb 0x1f645385c10866 0x248c03e8269120d) (w 0x19a4263407f80f2 0x31d204cc5ff0cfe 0x1b6c10882a30c12 0x5dc1e58c56819f)) (q (w 0x229c313848907da 0x2c41b640ff8af2 0x169462b41058a52 0x26fc27b85f10452) (w 0x185c30f8927163a 0x922083c1c50e5a 0x8ac19f410b8502 0xac0a68b9c8223)))) (q (q (q (w 0x20ac31688368227 0x54408081828243 0x5062bc8c08827f 0x10dc0a083af0135) (w 0xd4400187bb06aa 0x1e841d583b70762 0x50620f84c08137 0x9ea04dc09b0001)) (q (w 0x15cc01381d101e2 0x52403a87c08293 0x23f43d087bf0886 0x2d420a6c4370f36) (w 0x1f841f087290522 0x2f405888a5074e 0x1b4c3d0859d0a52 0x1fec3a489b3141a))) (q (q (w 0x15b432188050ffa 0x7941ab83450f02 0x110c21b811d0f7a 0x7445e40bd869e) (w 0xd3c0b380bd02a3 0xab4091814d0f56 0xd3c2218437023a 0x1eec3168150817b)) (q (w 0x2f61a78167017a 0x23f20adc1670039 0x24b20aec15b03e2 0x23043bf838f05c6) (w 0x17a435586b1118a 0x23f40ae811d055a 0x10dc1b183d302b6 0x2f43e0834f06ae))))) (q (q (q (q (w 0x15844ec85e8817b 0x59c3558150823b 0x5fe3d580750f82 0x69c2cc811d0419) (w 0x2dbc44280750f82 0x4760b381510f76 0xac618806111f9 0x85421b8843055a)) (q (w 0x54400f811c82a3 0x4763d5817f118a 0x240a04dc7ab0136 0xec41d583b7029a) (w 0x26e04d87ab023a 0x4720a6c41b07f9 0x429c411d802e 0x5fe355894482a3))) (q (q (w 0xaf20c8cab1003d 0x18f410c41b38d6a 0x65e31d81968383 0x8da0e2c4fd03d5) (w 0xc9c59b41e388c6 0x84622982d083d7 0x43210ac63d0655 0x7a4100410d88d6)) (q (w 0x8061ff801e83d3 0xbca032c26300c9 0x16b400f42178466 0x876351809a8433) (w 0x2da210fc6550459 0x181c29d42218c76 0x10dc2ab82ac8453 0x7c43dd8123017a)))) (q (q (q (w 0x87427687b48463 0x26f431e823c843b 0x26c2338231043a 0x1f0210ec1f10f76) (w 0x87604d821d0d62 0x87610e802b11f9 0x1e8410e82670f7d 0x155c5be825a8463)) (q (w 0x19c41aa80bd086e 0x1ef403c88fd0136 0x7c43dd40bd8462 0x7447e40bd817a) (w 0x23f205ec167017a 0x2f6421b415b82b6 0x26c35187b509da 0x2f4013409b82b6))) (q (q (w 0x1efc04d87c10886 0x5743dd409b843a 0x1dcc15d409b8136 0x190c39788a8817b) (w 0x106c027415b9266 0x258c114843a809f 0x181c45a415d9366 0x7440f9843b0c16)) (q (w 0x1e4015885082cf 0x7ce232832283e3 0x11606380450185 0x1b72061c62d007d) (w 0x31e2aa860d05c6 0x1a24349825b0b6a 0x8762bc83750c7e 0x15e41ba863f018d)))))) (q (q (q (q (q (w 0x179c3968682818f 0x31e45380c70b8a 0x206410e865b124a 0x130c626831d13d6) (w 0x115c48c87410e92 0x102c3d48431188a 0x11ac0c486890142 0x2860ea83750c7e)) (q (w 0x1a3c0dc80ff1321 0xdd406881d50142 0x28623588a70c7e 0xc2c2f883111891) (w 0x6262058c5681ff 0x1e448d80870581 0x1e4139891a810f 0x16842fd41d59232))) (q (q (w 0x110c0d58bee843b 0x246a114c02b1246 0x8c601589230476 0x2484015821b1245) (w 0x8a4493823100fe 0x11241f484468437 0x249c03e891a8453 0x9ac21d407d9242)) (q (w 0xe841d2860b0926 0x1d244d9897f056e 0xc4c32188050ffa 0x13dc5b08b591356) (w 0x8c60d586650006 0x34c06e80ff10d5 0xc645bd81d1107e 0x247447182b70626)))) (q (q (q (w 0x24645b788890c7a 0x1d24368828b0356 0x315c1378643100a 0x6ac0cb83750462) (w 0x24943548927036e 0x31b207fc9210d5e 0x315c27e8a2f0b6a 0x65e0d5863d04de)) (q (w 0x65c118c5cb1231 0x3fc48d81ab0382 0x1abc49286a9124e 0x20a207fc1b71242) (w 0xc5418c806d019e 0xa2c4bf8b5316a2 0x201436886f50e92 0x1b632187fd12c6))) (q (q (w 0xd40cb81070cdd 0x14b4036834d073e 0x22240f5881d1232 0x2dbc31e807d0d6e) (w 0x238c344807f0cca 0x175c0db88a7123a 0xd60d5867101fe 0x169413583a518ad)) (q (w 0x1884249867f0876 0x15e40658147013a 0xadc0ef860b06ea 0x1d244d9863f0d76) (w 0x322c40287fd1236 0x48c0d5831d0c86 0x246a036c135069a 0x19a42bc84c7043a))))) (q (q (q (q (w 0xd34453867f0132 0x5da067c1351232 0x14ec48d85270c7e 0x102c0678593159e) (w 0x27bc1d281c918ae 0x6ac06e826b055e 0x258c09a8919069a 0x190c3fd8a0d0ffa)) (q (w 0x5745df812c820f 0x26cc21d860b0b26 0x199c20a8188828f 0x51c33f809902bb) (w 0xdd42bc809d0926 0x24641a688a70c7e 0x5740674099826a 0x27609a834d0cfe))) (q (q (w 0x41419d85bd13cd 0x7340f280b10aba 0x28c41ac835d0272 0x26448d8529159e) (w 0x6ac001891d020e 0x1bd43a489190246 0x164c3fe8963100a 0x190c3fd8a0d013a)) (q (w 0x26414a824c8133 0x283404e85a70caa 0x222445386430ff6 0x2462036c13500da) (w 0x1b44078828b107e 0x249c0368643100a 0xd607f81b7006a 0x26ac17c80a11111)))) (q (q (q (w 0xc2578c5706f6 0x31c473406d8356 0x1a0c4d583750af2 0x27bc011891b00da) (w 0x1b4438e81ab0006 0x28343fe8963100a 0x6dc32189190ff6 0x3fc01a884d0002)) (q (w 0x80c02e8b9e8047 0x34c071880d147e 0x20fc14f82eb05ca 0x1bf438e86dd03a2) (w 0x8c435828b0da2 0x238c32188051232 0x3fc2eb81b7123a 0x8e01a884d0002))) (q (q (w 0x6dc0118a0500f9 0x40d580ff0bae 0x23a011c035109a 0x72c402405d8c7a) (w 0x21ac17180010c86 0xd442680230616 0x281448d4023836e 0x83201ac00100fe)) (q (w 0x21ac44481a104d6 0x229c1808263042a 0x246c3a58035109a 0x18f404f403580fe) (w 0xc4c3d2833e80db 0x1d2463682bb0b6a 0x229c0f28643100a 0xd431e807f1236))))))) (q (q (q (q (q (q (w 0x1d2405e87d6806b 0x20143fd81e518da 0x241c03f891b0c86 0x6dc011825b006a) (w 0xf34198402381fe 0x169451c867d05fa 0x47201ac34d0cca 0x31ca03ec00d0026)) (q (w 0x7442b980f70942 0x281c10b842a80ff 0x30c4164886f159e 0x7440858061044a) (w 0x7ac436807d03ba 0x9bc0df83bd0cca 0x23e2d2868307b2 0x23c03f8c6d1251))) (q (q (w 0x30c43db87910b6a 0x9bc0ee810b00c2 0x1742d2868307b2 0x6f2030c63d00fa) (w 0x42c046841f0446 0x12bc140864103ba 0xe041cf88730b4e 0x18400c84f716b2)) (q (w 0x2dbc0f5805d016a 0x67c31e86650136 0x1edc321406180fa 0xc4c4bf896d0ff6) (w 0x1c4125408d96b2 0x1144007811f06c2 0x23427b850108aa 0xc01f800b033e)))) (q (q (q (w 0x69c078820c8017 0x297c4468851011b 0xa2c32188050e92 0x20fa047c5010f6e) (w 0x214449486d101e2 0xda432181e5100a 0x23c5ac83130f6e 0x17451c408f8516)) (q (w 0x2b422d800f0c2a 0x1f4235819f0c7a 0x6fc03f886e8133 0x16d44cc820f1252) (w 0x1edc1b2808b0f22 0x1ea41b0824b0732 0x169431e807108d6 0x2640cf84f7001e))) (q (q (w 0x18403e800b011e 0x1ad43588003007e 0x13dc1c0400b8046 0x2c1c48035001e) (w 0x18403e819f0c7a 0x1ad43588003007e 0x14c341400b8046 0x1c62d2805d1006)) (q (w 0x2c2e08433001e 0xfc0cf86b500c2 0x8c358807d0006 0x10cc03880148017) (w 0x42a030c19f0b82 0x58c1ec804903ba 0xd40df868313a6 0x7ac5b783ad0b4a))))) (q (q (q (q (w 0xd602e863d0cca 0x16c4428877516d5 0x126187856508d6 0x1243db8c851251) (w 0xe7c4398493095e 0x2d641c0817b0626 0x18f401a801509ee 0x1840048011033e)) (q (w 0x1f4001803f0016 0x55a004c0230d62 0xd600f800b804e 0xdbc036808d1129) (w 0x1ac02c403f80fa 0x9f4059804983da 0x3204189833f0d1a 0x1d2401f885b0232))) (q (q (w 0x1b42b68a07100a 0xfe49f807d06de 0x2534029c3d700a5 0x16613e85c903d6) (w 0x200c21980530029 0x16417b803f0b82 0x1f425e8279006a 0x83201ac36f0c7a)) (q (w 0xcfa01fc85b0536 0x14e358893f190e 0x16d42e08c6d127d 0x1ac42ff85fb0ac2) (w 0x102c00a4059882a 0x24ca02ec4330bf6 0x11ac42d80618292 0x171c00a84f702f6)))) (q (q (q (w 0x18f400f805900ba 0x8c358800906de 0x1ac400f806080b3 0x10bc219801480bb) (w 0x15b402940618b82 0x18449f805d02a2 0x1ac41b7807d0d56 0x91c0b4818480a7)) (q (w 0x13f434b83810cda 0x18f400883b30b8e 0x1f402c805300da 0x1ac4004803506de) (w 0x46402440118046 0xfe01f8026806b 0x15b40d4803510b6 0x24fc2e388390166))) (q (q (w 0x9f440187a5050a 0x225431e801f0022 0x1ac403e836f00da 0x17ea008c0090046) (w 0x105449f89330e9e 0x10cc00a807d00c2 0xc9c2e48bff09fa 0x4417b839704fa)) (q (w 0x241b7807d02d6 0x2a008c0230d62 0x21e400f893300fe 0x8c00486b10022) (w 0x4626787d68017 0x17045e3862116f9 0x2954184403586de 0xdbc2e08035064e)))))) (q (q (q (q (q (w 0xd43a5893e806b 0x7940ad403582a2 0x16d42e0893f0ada 0x298c2b0803e8093) (w 0x13f42888005034e 0x1243d284330d3a 0xdbc31e801f00fa 0x25cc01340058246)) (q (w 0xc4c1948895034e 0x1aac01a801f000a 0x2c01180090d62 0xc2c196887a800b) (w 0x17bc184400985c6 0x25bc189833f0ffe 0x15e41ba813b061e 0x250406e81bf08d6))) (q (q (w 0x1fc500883f10f6 0x201436880091666 0x5d4000828b0c86 0x8c355800504b6) (w 0x8c355800503ea 0xc0a48b328013 0x14004885d04b6 0x1a002c0230d56)) (q (w 0x1601180050d6a 0x132449f400980ea 0xa640ec80de8017 0x54007809a806b) (w 0x1a8c1b7400f8032 0x5600480050192 0x24fc44a831d1901 0x1a8c42e401992ba)))) (q (q (q (w 0x2a01fc00910b6 0x30a005c95d06a6 0x3a024c00503c6 0x239405f852507ae) (w 0x10449f405388c6 0x9cc4a040198032 0x6435186e9126a 0x3c25983d30aae)) (q (w 0x109c47280bf0a4a 0x27cc20d801508c6 0x6602480050012 0x1bd41dc8bdf1075) (w 0x1d5440285b500a6 0x25040f2856d140e 0x106c00586a3112e 0x244f98015084e))) (q (q (w 0x4024803f000a 0x454292400b8032 0x118c005857906ea 0x1244f980150836) (w 0x241a002c009000a 0x29406f40098436 0x2e02280c5010a 0x2c20c841101bd)) (q (w 0x34009809a8017 0x24426400d802e 0x4e20b800e8013 0x17042198057001d) (w 0x5e14a82a8802b 0xaba00cc63b0125 0x1c8a01fc109162a 0x10614983150632))))) (q (q (q (q (w 0x1a12024c0830a31 0x9cc49840578c2a 0x4e08d801280b3 0x2e4276814d0a35) (w 0x2384009405d88ca 0x1194276805d0a36 0x21cc32a80a88027 0x7f448c405d801a)) (q (w 0x94c07280791236 0x24d4329886c80c3 0x2504329886e80d7 0x1284078806b04e6) (w 0x1ae31780790926 0x1ac42e865305a5 0x24ca035c4930c5e 0x19e4078849f04e6))) (q (q (w 0x1840358a0300f2 0x213407881d480c3 0x1434491406180c2 0x172038c06100d7) (w 0x34439830b043e 0x1740e3889280bb 0x21dc42c849300e2 0x1c603089230942)) (q (w 0x21cc0df82c70701 0x1bb4165407d801a 0x254c57e816f00ff 0x2dbc3d6889300fa) (w 0x21dc038895b0ca6 0x248c24984a101e2 0x2752038c06110b2 0x1c944b882e70632)))) (q (q (q (w 0x1c92045c3a70f1e 0xe9c045878f05da 0x248c038803a8117 0x1a944ad403b80c2) (w 0xec03a895900c3 0x1c601d81e312a6 0x1c424984631395 0xe443a40718076)) (q (w 0x1d401b8013094e 0x4e01d80710926 0x4c2928ae70299 0xec249807108ca) (w 0x46c271800e8027 0x4c232849303e6 0x27e2009c03b00e2 0x15a01bc0130886))) (q (q (w 0x6e41f6828d028a 0x8445ba80d106ea 0xc2c24981170052 0x3400984a110ee) (w 0x4cc06a82108053 0x18fc0898103173a 0x19a45c4403986ea 0x30ec0558685039e)) (q (w 0xc2c32980390306 0x2e74624403981a2 0xa401c861505b2 0x24c41d7893d006e) (w 0x124c25088770616 0xa64ac89230026 0x305422d848b100d 0x9140d488368073)))))))) (q (q (q (q (q (q (w 0x50c01c830d015e 0x27b416c8b9d0306 0x8449e863f006e 0x224c18e84d50516) (w 0x1f402e859312b6 0x21dc18581bf1842 0x256401489310942 0x127c49180130926)) (q (w 0x129c4ac40299246 0xde01480130036 0xa401b840110ed 0x20fa009c0130056) (w 0xa64f589b314d2 0x24c457e859502cd 0xc2c0af8760806f 0xa403f4039801a))) (q (q (w 0x15e449803b9262 0xea02ec00d01e5 0x2dbc449801301d2 0x1c3c4a986b312b2) (w 0x18c32c403b9246 0x20dc4988afd04ee 0xec43b803901e2 0x25645b78893034e)) (q (w 0x21644a9870f0d66 0x1bb447540399246 0x6b400989310052 0x2164491887701d2) (w 0x4c02e80568053 0x2164491803901e2 0x24c40e8806e8077 0x256c0368893034e)))) (q (q (q (w 0x216401d89590d4e 0x3401480391246 0xbbc07480fa8053 0x3c401b89528073) (w 0x1d44ac801310b2 0x3411540138052 0xee0068654806f 0xb5a02bc00d14b9)) (q (w 0x3417b405d801a 0x1be006842e80db 0x200a038c00d098d 0x344c8407d801a) (w 0x236006814e80ff 0xfb2047c00d01f9 0x340ca4093801a 0x27600682868133))) (q (q (w 0x8b204fc00d0261 0x3412c40a1801a 0xf6006803c8153 0xfba055c00d0609) (w 0x3403240ad801a 0x36006811080cb 0x2e12057c06302f9 0x2ce12b80b19362)) (q (w 0x2cc02d814b1279 0x256443b81a10072 0x224c20d846300ea 0x21640148013084e) (w 0xc6a009c0290802 0x16449e402986ea 0x103a01cc87701ee 0x1dfc08683cf079a))))) (q (q (q (q (w 0x7140478b61100e 0xe41ba806b12b6 0x166009846b0ce2 0x248c02c830712b1) (w 0x25640f1806080b3 0x16400989530036 0x1ec03b880c8037 0x7ec049814a80b3)) (q (w 0x11ac08b84f9136e 0x24c2030c0d10c7e 0xa2c18e80f70be6 0x256c030889310ee) (w 0x186009801b0072 0x2d8431381fb0385 0x184035c22113b6 0x6c01c857906ea))) (q (q (w 0x248a00dc01308d6 0x63449840398e1e 0x2e72030c93d170a 0xc4462489ed05b2) (w 0x1841858039038a 0x2e44009801b08d6 0x6a01cc92312a6 0x60201cc0390802)) (q (w 0x12bc610860d0bce 0xc2c0df896f03f6 0x25642bc837508d6 0xe400d895b0d4e) (w 0x6e491801300c2 0x15e41ba846b00d5 0x1fdc01788fc80d7 0x15e4035801b051e)))) (q (q (q (w 0x11ac06883750072 0x5ca009c01300c2 0xc4c1718b1d0be2 0x69c14589710882) (w 0x25042e589348037 0x1d4118891a805f 0xbc35686a5036a 0xbe003801300f2)) (q (w 0x74453987350595 0x222a01cc929111a 0x103200dc16d0036 0xe400d852905fe) (w 0x254332862f00f2 0x11a431c81710cca 0x12a00dc671000e 0x6c00380790d66))) (q (q (w 0x21442e5884e8037 0x21a01cc00700f2 0x11a403c88a1016e 0x1860f189188097) (w 0x165401081e31235 0x1e402581b500c2 0xe400d8039000e 0x4c0158013005e)) (q (w 0x244a009c01304a2 0xaac00dc013003e 0x28c4ac402192b6 0x224a017c0131226) (w 0xc4c1948973034a 0x5942098837006a 0xe642c80210a42 0x3e421d8c650531)))))) (q (q (q (q (w 0x154c43b80390926 0xc4ac80f1084a 0x216414580131226 0x130c3d140398042) (w 0x216401789230072 0x4c489893d0006 0x2f0c0aa814c805f 0xe627a8c3302c2)) (q (w 0x3c44a388fb0415 0xe2025c0131226 0x13ec04540398652 0x23ec26184dd02ca) (w 0x244c0518923128e 0x2592030c8590026 0x1e5c36881990cea 0x224c030895f0f3a))) (q (q (w 0x21dc02585290072 0x128c24c89230d72 0x124c0518425091e 0xbc00d828b0a82) (w 0x216401080131226 0xa843f8897e805f 0x1e4c4ff87490dea 0x3c4212843b15fe)) (q (w 0x21644a3801b005e 0x4c48980210d12 0x244c1528858805f 0x57c04c40398026) (w 0xc4ac848f10ee 0xbc00989130516 0x4c06689128097 0x256a030c93d10b2)))) (q (q (q (w 0x224c030809f026e 0xbc00989130096 0x244a017c0391246 0xe64a980130366) (w 0x130c266835f12b5 0x27ac36e89308097 0x12c49e8b850e82 0x4c48984cf1126)) (q (w 0x1bc18f8b968097 0x79460f40618652 0x1ae14580131226 0xc4c4bf8c7f1261) (w 0xb7c403866b0412 0x24f42bc807d00de 0x5fc4ad828b00d6 0xe400989130096))) (w 0x97 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1253428),(1,2072663),(2,121),(3,1966192),(4,123159664394264),(5,594279228977908990835833241735),(6,140200350449836),(7,14631420108),(8,1860039978256744479),(9,14429388853),(10,9408924972660920344780),(11,9002857887516893413428),(12,9408911461862038290630),(13,136347764326453),(14,2039920),(15,1015895),(16,1144050660901060661),(17,15033376864),(18,414359205412282388),(19,53332085735449),(20,8560329705424709935237),(21,2039961),(22,68725315641373),(23,136349643374645),(24,8154397711225463095432),(25,6936718951975306297477),(26,9408920468511134417086),(27,17114325164),(28,1117024657037074485),(29,12819202207),(30,140200081760308),(31,73752592410659408877494324),(32,14611217480539519049732),(33,423332035787274527902787587721293279256601),(34,936845489248239751),(35,999917878961578119),(36,5111704542923278356884587648524424),(37,1116958684795600949),(39,8892375605650248097928),(41,130307229147344),(43,140204578291884),(44,262463237744522228539899125773),(46,12685000756),(48,9408956502806113804408),(50,8154397733216635199540),(51,117658012811350),(54,12685000861),(55,140203907670221),(56,16174760113),(58,2072801),(60,2040039),(62,140203907670193),(63,8523395679932774531204),(64,132501822644359),(68,67),(70,9408947495606255083677),(72,1008923972664696918),(75,4683326650489069047411050351887272877389676561),(77,9798992004),(78,8191151593282797183118),(79,140203907670241),(80,9039990068094098989213),(83,77078171598921847199596664),(84,101165741252660),(85,1148550408748613791),(86,132503500480564),(87,1261024939771854865),(88,20737482805),(93,170981440938085),(101,132506654990502),(107,136903627571252),(108,16710942820),(109,572025874233401369),(114,1008889885857587221),(115,4612163433526550913045),(117,414378996420255761),(118,139104932773974),(122,1117016417008582684),(124,1080987620459790493),(128,86321663205428),(132,86321663090740),(135,85771907293237),(138,1044956624082043078),(144,1117016417008484368),(148,3394570222325865807880),(158,8523751511),(159,8117414156583860068404),(160,8892303529912321646737),(166,15101280465),(172,85772107948053),(176,1148541614803255455),(199,1860055372158091323),(200,186922815430681),(201,104465215660084),(204,1878068121400131637),(205,8191210155471250104470),(206,8191210155471250104462),(215,1013394038865428615),(217,136347025940567),(218,138555176222816),(221,1085491220154351761),(233,10920981455571102408721),(235,136901949628468),(237,11544076420),(241,17114603735),(243,15385052988466640076877),(244,3837386691975114801159),(247,15436406918),(248,16710942744),(251,1013428677172764817),(252,1823994134646661126),(255,15201058422391413899296),(256,47832916992029),(259,3837138959907057508360),(261,262474421858096359176795267092),(265,123153356292192),(268,47830903529497),(276,188022327492687),(279,572004986935099423),(282,11879620740),(284,139102583488540),(287,139654889087073),(288,9408979024645091754008),(289,8523620439),(295,1116978479696379925),(296,2040049),(298,1144000077460652053),(299,169333179719709),(302,62871743390167550533894278),(304,423386195406520328),(305,12684861492),(306,1135024761425633366),(310,9150657044827889139751),(321,1085462628489371784),(329,1396174162762235908),(330,12550823988),(331,132503769120943),(332,1148544913673674942),(334,77078171666480789948981368),(338,53332152852505),(343,9002857882567748780084),(345,16644751446),(346,9150598491985956544632),(352,16711622708),(353,1148550411231887567),(358,16107151457),(359,77078171598925696362324088),(362,188022998622239),(366,549493036447744019),(368,13134644792563942072388),(372,1085491220020134033),(376,9150598493085333971064),(381,103916399468596),(385,9002857885867223064628),(402,123709957996637),(411,16712114228),(419,486445391383232557),(420,262474421489161483201370275844),(439,16913186940),(443,132503500595252),(467,15053020595190753755202),(468,1135030815652700316),(476,1085498367919530129),(494,8707854109071897624645),(495,1112492474402897972),(497,1112492474402644020),(506,7933050298088102748294),(507,136904298913844),(508,1396210999354703876),(512,1117016417075699832),(515,486445391383232548),(529,27716804670),(531,132506252402847),(532,9408956494009484279928),(576,3837138961006569136136),(582,1085491220154384529),(641,4612055330641208877076),(649,57181517570055),(665,132506654990470),(671,18858000422),(686,196819964190821),(710,1468216364241313798),(711,18790686725),(718,1878069771070382157),(727,138554573168812),(744,140202833731759),(752,132506252435609),(762,1013430326641549469),(782,11363757328498918924313),(790,15100485719),(802,153938137653265),(835,1540284404713701407),(838,132503903371409),(846,140203706269886),(863,1787965337157812228),(865,15237379929192672763923),(871,1085498367650955409),(887,3449113),(889,3514649),(890,3547417),(891,9298244511517264969932),(895,3514653),(904,423386199231971366),(908,227056064118871),(912,14942340130748496445506),(915,1819512527466643500),(916,1842030525603495980),(920,631422264826731199368785027217),(923,4612235516959112183837),(932,3547447),(946,57181517570118),(950,3252551),(955,12616982577),(977,51682885410841),(994,3514711),(1000,3481959),(1019,1085494518890045575),(1031,9113547359708362563741),(1075,188022327394323),(1095,139104865665144),(1110,1148550408748392593),(1143,9408974517204690936015),(1199,22952001623),(1204,3383639),(1206,3383607),(1207,1044953874766069958),(1212,18858360919),(1214,227055460081726),(1215,20804255797),(1241,3416405),(1261,1148550411634393254),(1266,423386195876323348),(1277,196268329041940),(1279,3514709),(1285,1819512526996881452),(1288,563012082741321781),(1291,1148550411231420569),(1333,20804591678),(1346,279244069765586952),(1347,36875853429412795251048468),(1357,414376247842512916),(1360,7674638263315883761806),(1394,1013428677374484637),(1406,16643924073),(1407,51683221233684),(1414,140200350449823),(1467,20804059155),(1471,1531279404817391621),(1479,123709958062287),(1482,123709555335327),(1489,1040453574210543826),(1497,1783483730447704081),(1505,131957436235919),(1508,140200350515359),(1517,1085491220154261661),(1519,153933708468241),(1526,1148554810553540792),(1541,132506252443801),(1561,1148548761964232863),(1585,1540300897388216351),(1587,15238406781248694181926),(1615,906280312266837836901995102254),(1616,132506252460185),(1617,1139543211976663193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2754596 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x4c489824312b5 0x2ac407808c80d7 0x130c26788930652 0x2bfc073871080ef) (w 0x1dc1458425093e 0x6c177887700d6 0x251c02582e30072 0x12200dc0131226)) (q (w 0xa640368037066a 0xcd40cd40398ba2 0x11405a404980e2 0x2562022c0831542) (w 0x14c4498404b80ea 0x2a1c39d89ff087e 0x109407b82570e6e 0x244c1458c0b0926))) (q (q (w 0x256432d887705de 0x6c4918021111e 0x1ae4ad8013005e 0xbc00d8ca11245) (w 0x1b457282f080db 0x248c035841b08e2 0x1b601780210036 0x150c49e87f70a65)) (q (w 0x1f1440c844d0d26 0x1d043a387490332 0x142418e897f084a 0x224c26f8ca10bc2) (w 0x328c4ac865b00da 0x248c017802100d6 0x4c489895b0036 0xbc238829c8043)))) (q (q (q (w 0x1ae010801b1246 0x1bfc15c805902f1 0x1cec18a896d0d86 0x129c12b82010e66) (w 0x2564177842501ee 0x251c47d828b00ea 0x6c49180131226 0x1ac02cc8930346)) (q (w 0xe42036c877106e 0xf4c12e80c100a2 0x149405383a907b2 0x1ac039841d08e2) (w 0xbc091806d0482 0x146010801b1246 0x11c428f8b8f01f1 0x10a42098ae480d7))) (q (q (w 0xc2035c47100d6 0x1ac0284031814a 0x8400d8923005e 0x14450b805880a3) (w 0x6c491802f0042 0x1540d7405990ee 0xf4c12e8141021e 0x9041d4842907b2)) (q (w 0x20dc0398c0b0376 0x106c238812300b2 0x84028802f142e 0x328202ac01b1246) (w 0x14402a8c0b059e 0xbc00d89230042 0x8601588568037 0x6c00980ed04c9))))) (q (q (q (q (w 0x213a017c0131222 0x7c01740518056 0x2c430e402f859a 0x1e448d828b003e) (w 0xbc004890710d6 0x6d2017c01b0026 0xbc285801b00ea 0x242c5088908805f)) (q (w 0x15600d80790026 0x1460f88a1100a1 0xbc003802d00a9 0xbe508820a805b) (w 0x20f411c887902b2 0x21bc00988690056 0x21c4432801b00f2 0x2452015c02d10ea))) (q (q (w 0x4c016c01f01da 0x1acc00440598036 0x16400980908013 0xba036c2a500d7) (w 0x246c471891d01ca 0x1e4091806b00da 0x162017c0590036 0xbe017801b00a2)) (q (w 0x244400d82a50041 0x4e01789210026 0x532010c05500b1 0x130c28f8523095a) (w 0x6c015846f0f46 0x6c02880210026 0x6c128800700b2 0xca46194013800a)))) (q (q (q (w 0xadc0f08a0a8037 0xc6439440218576 0xe9c3908021062a 0x8a42c640218112) (w 0x1afc2168b7710ce 0xf2015c0890eda 0x25b4633402f8026 0x212a028c5b5007b)) (q (w 0x14fa02ac0130002 0x5a012c12b004a 0xb0200bc01305f6 0x4c15740598026) (w 0x1b6009833680d7 0x172039c0130529 0x4c1bb405d8026 0x9e009802680ef))) (q (q (w 0x35a03cc0130605 0x4c1ef407b8026 0x21e00983e28107 0x75a045c01307ed) (w 0x4c080408d8026 0x24600980a8811f 0x422049c01304c5 0x4c05640958026)) (q (w 0x19600980648133 0x4fa000c0130001 0x4c0c940a38026 0x4e009803e814b) (w 0x26201fc2c30569 0x25404d40a980b2 0x3e5ca800e812b 0x108434680650919)))))) (q (q (q (q (q (w 0x16d421086ce80cb 0x205c5ef8693106e 0x318c4be87c50dd6 0x3a055c31d09be) (w 0x6d44ac400f8bea 0x9d41388726815b 0x2ce04588588163 0x223a05ac08b1279)) (q (w 0x26a016c36f005a 0x14491409b8146 0x2de00288588147 0x1a7434d85cf00ad) (w 0x6942404037806e 0x3d4127850280af 0x244c212802d0246 0x15e13b80568173))) (q (q (w 0x76a007cae5001d 0x5e039801700f2 0x241a03cc08f0129 0x248a047c055004e) (w 0x40028859004e 0x25402c807a812b 0x241c013884a817b 0x25432080bd00ce)) (q (w 0x76a04ac24300cf 0x25401140338066 0x19a011c0950426 0x24c2011c023027a) (w 0x242401180050116 0x256316802280cf 0x74498406780ce 0x4059406780ce)))) (q (q (q (w 0x1560118055000a 0x142c00280750159 0x11c1fa40ad8046 0xee2023cba300fe) (w 0x2bc2da883700a6 0x1d1c3e886f30aba 0x93c20d8a6b0e8a 0x109c44981230802)) (q (w 0x20dc377809680a7 0xef417481270986 0x25bc08a805b008e 0x15e40148375009e) (w 0x68418e8053016a 0x21dc1278893094e 0x118c20d8401084e 0x251c04481230046))) (q (q (w 0x2b4002805500ce 0xcba014c0230116 0x23414b8077002e 0x1b434480590126) (w 0x5e01480051226 0x5c237841b001d 0x8c01480051226 0x2b406d8886801f)) (q (w 0xa4007886900aa 0xa400289130152 0x140458952801f 0x3e00789110046) (w 0x19418983f90075 0xa604a800e802f 0x11e014800110b1 0x8bc0f285791279))))) (q (q (q (q (w 0x3c44984250156 0x1d44ac865b008e 0x26a027c0290046 0x9b415a801306f2) (w 0xec2bc80cb0142 0x79411385b5127a 0xa4c349828903be 0x1d2440b82b70576)) (q (w 0x1bac3ce87c50b1e 0x196c4a3897d12be 0x24c011807512b2 0x79c5bf83488027) (w 0xb7415d87411366 0x14a42b3876503ca 0x170c37b403b884a 0xad401d893d0af2))) (q (q (w 0x135c2908bdb0926 0x251c00780130986 0x1d44ac865b008e 0x106c014804f00ce) (w 0xcc03540138046 0x124026819c8067 0x37403c82610986 0x18c03981530066)) (q (w 0xcfc09080710502 0x26422180a10d1a 0xc4c00940338126 0x3c011804f0066) (w 0x163c00b4013808e 0x1d2437a88370986 0x129c3c980eb15fe 0x4c43b824f0322)))) (q (q (q (w 0x8c03a8959009e 0x48c0148947001e 0x25e4097400f808e 0x279402f81f88027) (w 0x7400740178026 0x74c090400f800e 0x3c35280ac8047 0x24f41b289da801f)) (q (w 0x4438c868703be 0x2172008c969099e 0x362014c00f0002 0xee57e85710ad6) (w 0xda023c0270145 0x7dc0534037814a 0xe344774049800a 0x29ac1b38042809b))) (q (q (w 0x327a021c5670eca 0x5c18c87d10fca 0x133c0d380430f32 0x159c3b2836705aa) (w 0x3bc0154017801e 0x25b44b4818f1766 0x6c437584810252 0xae212864500c6)) (q (w 0x11a027c0051261 0x256c05b891303c6 0x42eb801d000a 0x1cc402e4053801e) (w 0xca4456828503de 0xac44988370102 0x1504044849f002e 0x144a3895b03ca))))))) (q (q (q (q (q (q (w 0x10942b381e9003e 0x2dc029804f0a52 0x400785d7003a 0x256c01f8524802f) (w 0x130c192402b801e 0x112012c9e5004a 0x341938283009a 0x24c20d82850d1a)) (q (w 0x12043bb8a84801b 0x340908063034a 0x13c2b381e51126 0x14c001844312b6) (w 0x106c0158093016e 0x7400280171246 0x36000800f0bae 0x256c00683290065))) (q (q (w 0x5c49180b700a6 0x3c2eb801d000a 0x194090400d8002 0x224c07584f50652) (w 0x3407a80b9094e 0x110c00f80171246 0x2dc002895b00a6 0x400785d7003a)) (q (w 0x5e002895a801b 0xae00785d7003a 0x44016849f03fd 0x11c2fe84cf034e) (w 0x15e444980151246 0x1bc04f807d0b82 0xac002893d00c2 0x175c00e80b7001a)))) (q (q (q (w 0x3c00b400d8002 0x340d980068023 0x1405b80471246 0x440f180158002) (w 0xec0318056802f 0x1c9c0588346803b 0x9418a831903f2 0x16540f280890086)) (q (w 0x108a012c03b0a26 0x4b413086eb0316 0x177405d80408057 0x25b4020402d84ea) (w 0x8142038717039a 0x38407786bf005a 0x16540f280890056 0xb82015c03b0a26))) (q (q (w 0x4941c9835713f6 0x1074012802b00b6 0x251c027801d0242 0x12c2a0857f03ca) (w 0xd942128005002a 0x2dc00b82b30eca 0x400680070076 0x27438b8022803b)) (q (w 0x2c342da8bc3007a 0x7444984f50036 0x34003803b0126 0x540f28541000a) (w 0x405b80170022 0x1e24028801a803b 0x3d405c81911126 0x5400b82b3003a))))) (q (q (q (q (w 0x34003803b03ca 0x40088005016e 0x16744b68020802f 0x1bac26e84d9039a) (w 0x2f7c00982070dda 0xec0318277034a 0x61c04284288027 0x7604980050a42)) (q (w 0x17341b9838d0031 0x7428b82b50072 0x124017800500ea 0xf7421e4019883a) (w 0x1e5c13f89b30b5e 0x139c4af80850016 0x1d429084c30852 0xad2005c425000a))) (q (q (w 0x1e4034800b0062 0x1420e801901ba 0x3e420981608017 0x6c19485cd006a) (w 0x2c09080131126 0x12c4a3804f000e 0x24f400a81e30566 0x340088005002e)) (q (w 0x482005c001016e 0x3ac27a8329006e 0x3d405c84a71126 0x12c0f182b30016) (w 0x5c49e863b002a 0x405b8011000a 0x9c0458926800b 0x2e0078029122e)))) (q (q (q (w 0x2c5f6807b011d 0x2e002805900da 0x340038003047d 0x21c11a40038016) (w 0x4604983430106 0x20ec0d08091112d 0x21ec25380eb1536 0x11bc328801104aa)) (q (w 0x1b40148003124e 0x7c212800500b2 0x6000800f0016 0x110c0068009000d) (w 0x45f6800b003e 0xe002805900da 0x3400386b31231 0x45f6800b003e))) (q (q (w 0x26002805900da 0x20b2007c6b3003d 0x24007891d0026 0x2c00f800d000e) (w 0x164036800117da 0xb32004c003000a 0x46005801f001a 0x440498bc91111)) (q (w 0x45f6802f0012 0x26002805900da 0x3c43581a10431 0x129c075882c801f) (w 0x44444886b0122 0x2fb40018009001e 0x164005801f0002 0x34003800500da)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h11 h20 h27 h28 h32 h36 h42 h44 h58 h59 h64 h80 h96 h100 h106 h114
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2754596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R u20 Z1011 20) u28 28),Z2009,(R u57 Z2923 57)⟩,⟨⟨Z284,Z3964,Z284,Z284⟩,(R u96 Z1223 96),Z2299,(R Z3207 u128 128)⟩,⟨⟨Z491,Z4100,Z491,Z491⟩,(R u96 Z1537 96),Z2427,Z3458⟩,⟨(R Z719 u80 80),Z1817,Z2700,Z3686⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3895,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1069 85),Z2057,(R u121 Z2939 121)⟩,⟨⟨Z331,Z3997,Z331,Z331⟩,(R (R Z1311 u28 28) u58 58),(R u42 Z2342 42),Z3263⟩,⟨⟨(R Z564 u91 91),Z4137,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u96 Z1582 96),(R (R Z2485 u80 80) u128 128),Z3519⟩,⟨Z778,(R u37 Z1879 37),Z2776,Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3920,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1109 85),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3052⟩,⟨⟨(R Z401 u80 80),Z4014,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1433 96),(R Z2381 u106 106),Z3322⟩,⟨⟨(R Z617 u80 80),Z4153,(R Z617 u80 80),(R Z617 u80 80)⟩,(R (R u96 (R Z1657 u80 80) 96) u128 128),Z2594,Z3574⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1908 37),Z2837,Z3774⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3942,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u85 Z1166 85),Z2222,(R u57 Z3118 57)⟩,⟨⟨(R u42 Z463 42),Z4084,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1496,Z2406,Z3399⟩,⟨(R Z665 u69 69),(R u100 Z1751 100),Z2647,Z3632⟩,⟨(R u27 (R u20 Z941 20) 27),(R u37 Z1959 37),(R u64 Z2874 64),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1044 21),(R u100 Z2042 100),(R u57 Z2927 57)⟩,⟨⟨Z290,Z3972,Z290,Z290⟩,Z1235,(R u101 Z2313 101),Z3211⟩,⟨⟨Z502,(R Z4125 u114 114),Z502,Z502⟩,(R u96 Z1541 96),Z2434,Z3469⟩,⟨Z724,(R u100 Z1854 100),(R u37 (R u21 Z2720 21) 37),Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3905,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1077 21),(R u57 (R u42 Z2074 42) 57),(R u121 Z2943 121)⟩,⟨⟨Z335,(R Z4001 u114 114),Z335,Z335⟩,Z1336,Z2353,(R u64 Z3269 64)⟩,⟨⟨(R (R Z587 u11 11) u44 44),(R Z4141 u114 114),(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,(R u96 Z1589 96),(R u57 Z2490 57),Z3525⟩,⟨Z786,(R u101 Z1889 101),Z2795,Z3754⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3927,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1128,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3093⟩,⟨⟨Z406,Z4037,Z406,Z406⟩,Z1447,Z2386,Z3328⟩,⟨⟨Z622,Z4157,Z622,Z622⟩,(R u37 (R u1 Z1672 1) 37),(R Z2618 u59 59),Z3579⟩,⟨Z883,(R u37 Z1913 37),Z2841,Z3780⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3951,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1171 85),(R u100 Z2257 100),(R u121 Z3138 121)⟩,⟨⟨Z471,(R Z4088 u114 114),Z471,Z471⟩,Z1510,Z2412,Z3415⟩,⟨(R Z670 u69 69),Z1784,Z2652,Z3642⟩,⟨(R u27 Z956 27),(R u37 Z1969 37),Z2889,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2046,(R u121 Z2931 121)⟩,⟨⟨(R Z298 u69 69),Z3977,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 (R u27 Z1248 27) 57),Z2325,Z3231⟩,⟨⟨Z539,Z4129,Z539,Z539⟩,Z1546,(R u64 Z2445 64),Z3491⟩,⟨(R Z746 u11 11),(R u100 Z1866 100),(R u101 (R u85 Z2746 85) 101),Z3713⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3911,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1084 21),(R u121 Z2102 121),(R u121 Z2976 121)⟩,⟨⟨Z346,Z4006,Z346,Z346⟩,Z1340,Z2369,(R u64 Z3276 64)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4145 u114 114),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u96 Z1633 96),Z2547,Z3548⟩,⟨Z795,(R u101 Z1894 101),(R Z2802 u114 114),Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3933,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1133 21),Z2203,(R Z3101 u128 128)⟩,⟨⟨(R u65 Z437 65),Z4043,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1461 21),Z2390,Z3339⟩,⟨⟨Z645,Z4161,Z645,Z645⟩,(R u101 (R u65 Z1698 65) 101),Z2630,Z3604⟩,⟨(R u20 Z898 20),(R u101 Z1935 101),Z2852,Z3789⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3955,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u20 Z1189 20),(R u100 Z2267 100),Z3158⟩,⟨⟨(R u42 Z475 42),Z4092,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1520,Z2416,Z3436⟩,⟨Z683,(R u100 Z1796 100),(R u20 Z2660 20),Z3649⟩,⟨(R u20 Z990 20),Z1983,Z2898,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1064 85),Z2052,(R u121 Z2935 121)⟩,⟨⟨Z309,Z3983,Z309,Z309⟩,(R Z1282 u91 91),(R u42 Z2335 42),(R Z3259 u128 128)⟩,⟨⟨Z547,(R Z4133 u114 114),Z547,Z547⟩,(R u27 Z1570 27),Z2472,Z3509⟩,⟨Z763,(R u100 Z1870 100),Z2767,Z3721⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3916,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1105 85),(R (R u42 Z2139 42) u44 44),(R u121 Z3028 121)⟩,⟨⟨Z370,Z4010,Z370,Z370⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R Z2376 u106 106),Z3317⟩,⟨⟨(R Z612 u80 80),Z4149,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u96 (R Z1653 u80 80) 96),(R Z2562 u58 58),Z3568⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1901 101),Z2812,Z3765⟩⟩,⟨⟨⟨Z139,Z3937,Z139,Z139⟩,(R u85 Z1156 85),Z2218,Z3105⟩,⟨⟨(R u65 Z450 65),Z4047,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1481 85),Z2395,Z3372⟩,⟨⟨Z651,Z4165,Z651,Z651⟩,(R u42 Z1729 42),Z2643,Z3610⟩,⟨Z926,(R u101 Z1940 101),(R u64 Z2861 64),Z3811⟩⟩,⟨⟨⟨Z259,Z3959,Z259,Z259⟩,(R Z1206 u32 32),Z2276,Z3192⟩,⟨⟨(R u42 Z479 42),Z4096,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u96 Z1530 96),Z2421,Z3451⟩,⟨Z697,(R u100 Z1801 100),(R u100 Z2679 100),Z3665⟩,⟨(R u20 Z999 20),(R u101 Z1995 101),Z2908,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R u20 Z1013 20) u28 28),Z2011,(R u57 Z2924 57)⟩,⟨⟨Z287,Z3967,Z287,Z287⟩,Z1224,(R u101 Z2304 101),(R Z3208 u128 128)⟩,⟨⟨Z496,Z4101,Z496,Z496⟩,(R u96 Z1538 96),Z2428,Z3463⟩,⟨(R Z720 u80 80),(R u100 Z1849 100),(R u37 (R u21 Z2710 21) 37),Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3899,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1073 85),Z2064,(R u121 Z2940 121)⟩,⟨⟨Z332,Z3998,Z332,Z332⟩,(R (R Z1312 u28 28) u58 58),(R u42 Z2346 42),(R u64 Z3265 64)⟩,⟨⟨Z565,Z4138,Z565,Z565⟩,(R u96 Z1583 96),(R (R Z2486 u80 80) u128 128),Z3521⟩,⟨Z779,(R u37 Z1880 37),Z2777,Z3746⟩⟩,⟨⟨⟨(R Z113 u11 11),Z3921,(R Z113 u11 11),(R Z113 u11 11)⟩,(R u85 Z1110 85),Z2170,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R Z403 u80 80),Z4015,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1436,Z2382,Z3323⟩,⟨⟨Z618,Z4154,Z618,Z618⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2606,Z3575⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1910 37),Z2838,Z3775⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3944,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u85 Z1168 85),(R u100 Z2254 100),(R u57 Z3124 57)⟩,⟨⟨Z465,Z4085,Z465,Z465⟩,Z1500,Z2408,Z3401⟩,⟨(R Z666 u69 69),(R (R Z1763 u106 106) u114 114),Z2648,Z3635⟩,⟨(R u27 (R u20 Z944 20) 27),(R u37 Z1960 37),Z2882,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1046 21),(R u100 Z2043 100),(R u57 Z2928 57)⟩,⟨⟨Z291,(R Z3973 u114 114),Z291,Z291⟩,(R u57 (R u27 Z1239 27) 57),(R u101 Z2317 101),(R u64 Z3220 64)⟩,⟨⟨(R Z507 u106 106),Z4126,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u96 Z1542 96),Z2435,Z3470⟩,⟨Z734,(R u100 Z1863 100),(R u101 (R u85 Z2736 85) 101),Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3908,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1078 21),(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨⟨Z336,(R Z4002 u114 114),Z336,Z336⟩,Z1337,Z2358,(R u64 Z3270 64)⟩,⟨⟨(R (R (R Z588 u11 11) u28 28) u44 44),(R Z4142 u114 114),(R (R (R Z588 u11 11) u28 28) u44 44),(R (R (R Z588 u11 11) u28 28) u44 44)⟩,Z1595,Z2511,Z3545⟩,⟨Z788,(R u101 Z1890 101),Z2799,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3930,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3098⟩,⟨⟨(R u1 Z414 1),Z4040,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1449 21),Z2387,Z3331⟩,⟨⟨Z631,Z4158,Z631,Z631⟩,(R u37 (R u1 Z1677 1) 37),(R Z2619 u59 59),Z3589⟩,⟨(R u20 Z894 20),(R u101 Z1932 101),Z2842,Z3783⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3952,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1180,(R u100 Z2258 100),(R u121 Z3143 121)⟩,⟨⟨(R u42 Z472 42),Z4089,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1517,Z2413,Z3432⟩,⟨Z671,Z1785,(R u20 Z2654 20),Z3644⟩,⟨(R (R Z983 u84 84) u91 91),(R u37 Z1970 37),Z2891,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1060 85),(R u100 Z2048 100),(R u121 Z2932 121)⟩,⟨⟨Z300,Z3978,Z300,Z300⟩,(R u57 (R u27 Z1251 27) 57),Z2329,(R Z3237 u59 59)⟩,⟨⟨Z542,Z4130,Z542,Z542⟩,Z1553,(R u64 Z2451 64),Z3495⟩,⟨(R Z747 u11 11),(R u100 Z1867 100),Z2753,Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3913,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1085 21),(R u121 Z2106 121),(R u121 Z2979 121)⟩,⟨⟨(R Z350 u69 69),Z4007,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u27 Z1352 27),Z2370,(R u64 Z3278 64)⟩,⟨⟨Z594,(R Z4146 u114 114),Z594,Z594⟩,(R u96 Z1634 96),Z2551,Z3563⟩,⟨(R Z800 u32 32),(R u101 Z1895 101),(R Z2804 u114 114),Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3934,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1140 21),Z2207,Z3102⟩,⟨⟨(R u65 Z441 65),Z4044,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1462 21),Z2391,Z3341⟩,⟨⟨Z647,Z4162,Z647,Z647⟩,(R u101 (R u65 Z1703 65) 101),Z2639,Z3606⟩,⟨(R u20 Z899 20),(R u101 Z1936 101),Z2855,Z3791⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3956,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u20 Z1194 20),Z2268,(R u64 Z3162 64)⟩,⟨⟨Z476,Z4093,Z476,Z476⟩,(R Z1524 u32 32),Z2417,Z3437⟩,⟨Z688,(R u100 Z1797 100),(R u20 Z2662 20),Z3651⟩,⟨(R u20 Z992 20),(R u101 Z1985 101),Z2901,Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3887,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1065 85),(R u100 Z2054 100),(R u121 Z2936 121)⟩,⟨⟨Z317,Z3984,Z317,Z317⟩,Z1288,(R u42 Z2336 42),(R Z3260 u128 128)⟩,⟨⟨Z551,Z4134,Z551,Z551⟩,(R u27 Z1571 27),(R Z2482 u128 128),Z3512⟩,⟨(R Z773 u80 80),(R u37 Z1873 37),Z2768,Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3917,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1106 85),(R (R (R u42 Z2140 42) u44 44) u58 58),(R u121 Z3036 121)⟩,⟨⟨Z374,Z4011,Z374,Z374⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R Z2377 u106 106),Z3318⟩,⟨⟨(R Z613 u80 80),Z4150,(R Z613 u80 80),(R Z613 u80 80)⟩,(R (R u96 Z1654 96) u128 128),(R Z2563 u58 58),Z3569⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R Z1904 u69 69) 101),Z2813,Z3767⟩⟩,⟨⟨⟨Z141,Z3938,Z141,Z141⟩,(R u85 Z1157 85),Z2219,(R u57 Z3106 57)⟩,⟨⟨Z455,Z4048,Z455,Z455⟩,(R u85 Z1487 85),Z2399,Z3384⟩,⟨⟨Z654,Z4166,Z654,Z654⟩,(R u42 Z1730 42),Z2644,Z3612⟩,⟨(R (R Z932 u84 84) u114 114),(R u101 Z1941 101),Z2863,Z3813⟩⟩,⟨⟨⟨Z261,Z3960,Z261,Z261⟩,(R u96 Z1216 96),(R u37 Z2278 37),Z3204⟩,⟨⟨Z480,Z4097,Z480,Z480⟩,Z1532,Z2424,Z3452⟩,⟨Z707,Z1808,(R u100 Z2681 100),Z3666⟩,⟨(R u20 Z1001 20),(R u101 Z1996 101),(R Z2909 u128 128),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u20 Z1014 20) u28 28),(R Z2032 u36 36),(R u57 Z2925 57)⟩,⟨⟨Z288,Z3968,Z288,Z288⟩,(R u96 Z1228 96),(R u101 Z2310 101),Z3209⟩,⟨⟨Z497,Z4102,Z497,Z497⟩,(R u96 Z1539 96),Z2430,Z3465⟩,⟨(R Z721 u80 80),(R u100 Z1850 100),(R u37 (R u21 Z2716 21) 37),Z3691⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3901,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 (R u42 Z2067 42) 57),(R u121 Z2941 121)⟩,⟨⟨Z333,Z3999,Z333,Z333⟩,(R (R Z1314 u28 28) u58 58),(R u42 Z2347 42),(R u64 Z3266 64)⟩,⟨⟨Z576,Z4139,Z576,Z576⟩,(R u96 Z1587 96),(R (R Z2487 u80 80) u128 128),Z3522⟩,⟨Z782,(R u37 Z1885 37),Z2793,Z3749⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3923,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1111 85),(R (R Z2191 u44 44) u59 59),Z3087⟩,⟨⟨(R Z404 u80 80),Z4016,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1439 96),Z2383,Z3325⟩,⟨⟨Z619,Z4155,Z619,Z619⟩,Z1659,(R Z2615 u59 59),Z3577⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1911 37),Z2839,Z3776⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3947,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1169 85),Z2255,(R u121 Z3132 121)⟩,⟨⟨(R u42 Z466 42),Z4086,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1506,Z2409,Z3408⟩,⟨(R Z668 u69 69),Z1765,Z2649,Z3637⟩,⟨(R u27 (R u20 Z945 20) 27),(R u37 Z1961 37),Z2886,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1048 21),(R u100 Z2044 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z295 u69 69),Z3974,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 Z1242 57),(R u101 Z2320 101),(R u64 Z3221 64)⟩,⟨⟨(R Z509 u106 106),Z4127,(R Z509 u106 106),(R Z509 u106 106)⟩,Z1544,(R u64 Z2438 64),Z3488⟩,⟨Z744,(R u100 Z1864 100),(R u101 (R u85 Z2742 85) 101),Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3909,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),(R u57 Z2080 57),(R u121 Z2945 121)⟩,⟨⟨Z343,Z4003,Z343,Z343⟩,Z1338,Z2359,(R u64 Z3272 64)⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),(R Z4143 u114 114),(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,Z1599,(R Z2537 u114 114),Z3546⟩,⟨Z790,(R u101 Z1891 101),(R Z2800 u114 114),Z3757⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3931,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1130 21),(R (R Z2196 u11 11) u59 59),(R Z3099 u128 128)⟩,⟨⟨(R Z429 u11 11),Z4041,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u21 Z1452 21),Z2388,Z3334⟩,⟨⟨(R Z640 u5 5),Z4159,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2620 u59 59),Z3598⟩,⟨(R u20 Z896 20),(R u101 Z1933 101),Z2849,Z3784⟩⟩,⟨⟨⟨Z178,(R Z3953 u114 114),Z178,Z178⟩,Z1182,Z2259,(R u121 Z3144 121)⟩,⟨⟨Z473,Z4090,Z473,Z473⟩,Z1518,Z2414,Z3433⟩,⟨Z677,(R Z1787 u36 36),(R u20 Z2656 20),Z3645⟩,⟨(R (R Z984 u84 84) u91 91),(R u37 Z1972 37),Z2892,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1061 85),(R u100 Z2049 100),(R u121 Z2933 121)⟩,⟨⟨Z305,Z3979,Z305,Z305⟩,(R u121 Z1268 121),(R u42 Z2330 42),Z3257⟩,⟨⟨Z543,Z4131,Z543,Z543⟩,(R u27 Z1565 27),(R Z2457 u44 44),Z3496⟩,⟨(R Z749 u11 11),(R u100 Z1868 100),Z2764,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3914,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1103 85),(R u42 Z2135 42),(R u121 Z3026 121)⟩,⟨⟨(R Z352 u69 69),Z4008,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2371,(R u64 Z3281 64)⟩,⟨⟨Z605,(R Z4147 u114 114),Z605,Z605⟩,(R u96 Z1637 96),Z2557,Z3564⟩,⟨(R Z801 u32 32),(R u101 Z1896 101),Z2806,Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3935,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1143 21),Z2214,(R Z3103 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4045,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1470,Z2392,Z3347⟩,⟨⟨Z648,Z4163,Z648,Z648⟩,(R u101 (R u65 Z1704 65) 101),Z2641,Z3608⟩,⟨Z903,(R u101 Z1937 101),Z2858,Z3792⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3957,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u20 Z1195 20),(R u100 Z2269 100),Z3168⟩,⟨⟨(R u42 Z477 42),Z4094,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u96 Z1527 96),Z2418,Z3439⟩,⟨Z694,(R u100 Z1799 100),(R u20 Z2665 20),Z3661⟩,⟨(R u20 Z993 20),(R u101 Z1986 101),(R Z2906 u128 128),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3888,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1066 85),(R u100 Z2055 100),(R u121 Z2937 121)⟩,⟨⟨Z318,Z3991,Z318,Z318⟩,Z1305,(R u42 Z2340 42),(R Z3261 u128 128)⟩,⟨⟨Z556,Z4135,Z556,Z556⟩,(R u27 Z1572 27),(R Z2483 u80 80),Z3515⟩,⟨(R Z774 u80 80),(R u37 Z1875 37),Z2770,Z3724⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3918,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),(R (R (R u42 Z2141 42) u44 44) u58 58),(R u121 Z3037 121)⟩,⟨⟨Z377,Z4012,Z377,Z377⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),(R Z2378 u106 106),Z3319⟩,⟨⟨(R Z614 u80 80),Z4151,(R Z614 u80 80),(R Z614 u80 80)⟩,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z2565 u58 58),Z3570⟩,⟨(R u21 (R u1 Z847 1) 21),Z1905,Z2824,Z3769⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3939,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u85 Z1158 85),Z2220,(R u57 Z3111 57)⟩,⟨⟨Z459,Z4049,Z459,Z459⟩,(R u85 Z1490 85),Z2400,Z3385⟩,⟨⟨Z656,Z4167,Z656,Z656⟩,(R u42 Z1732 42),Z2645,Z3613⟩,⟨(R (R Z933 u84 84) u114 114),Z1957,(R u64 Z2868 64),Z3817⟩⟩,⟨⟨⟨Z262,Z3961,Z262,Z262⟩,(R u96 Z1217 96),(R u37 Z2287 37),(R Z3205 u128 128)⟩,⟨⟨Z486,Z4098,Z486,Z486⟩,Z1533,Z2425,Z3454⟩,⟨Z715,Z1809,(R u100 Z2690 100),Z3668⟩,⟨(R u20 Z1005 20),(R u101 Z1998 101),(R Z2910 u128 128),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R u20 Z1015 20) u28 28),(R Z2034 u36 36),(R u57 Z2926 57)⟩,⟨⟨Z289,Z3971,Z289,Z289⟩,(R Z1231 u84 84),(R u101 Z2311 101),(R Z3210 u128 128)⟩,⟨⟨Z499,Z4124,Z499,Z499⟩,(R u96 Z1540 96),Z2432,Z3467⟩,⟨(R Z723 u80 80),(R u100 Z1852 100),(R u37 (R u21 Z2719 21) 37),Z3696⟩⟩,⟨⟨⟨Z61,Z3904,Z61,Z61⟩,Z1076,(R u57 (R u42 Z2070 42) 57),(R u121 Z2942 121)⟩,⟨⟨Z334,Z4000,Z334,Z334⟩,Z1335,(R u42 Z2348 42),(R u64 Z3267 64)⟩,⟨⟨(R (R Z586 u11 11) u28 28),Z4140,(R (R Z586 u11 11) u28 28),(R (R Z586 u11 11) u28 28)⟩,(R u96 Z1588 96),Z2488,Z3524⟩,⟨Z784,(R u37 (R Z1888 u5 5) 37),Z2794,Z3752⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3926,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1112 85),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3092⟩,⟨⟨(R Z405 u80 80),Z4036,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1444 u84 84) u91 91),Z2385,Z3327⟩,⟨⟨Z621,Z4156,Z621,Z621⟩,(R u37 (R u1 Z1666 1) 37),(R Z2616 u59 59),Z3578⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1912 37),Z2840,Z3778⟩⟩,⟨⟨⟨Z172,Z3948,Z172,Z172⟩,(R u85 Z1170 85),Z2256,(R u121 Z3137 121)⟩,⟨⟨(R u42 Z469 42),(R Z4087 u114 114),(R u42 Z469 42),(R u42 Z469 42)⟩,Z1507,Z2411,Z3412⟩,⟨(R Z669 u69 69),Z1782,(R u20 Z2651 20),Z3641⟩,⟨(R u20 Z946 20),(R u37 Z1962 37),Z2888,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1052 21),Z2045,(R u121 Z2930 121)⟩,⟨⟨(R Z296 u69 69),Z3976,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1245 57),(R u101 Z2322 101),Z3227⟩,⟨⟨(R Z510 u106 106),Z4128,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1545,Z2439,Z3489⟩,⟨(R Z745 u11 11),(R u100 Z1865 100),(R u101 (R u85 Z2745 85) 101),Z3712⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3910 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1081 21),(R u57 Z2083 57),(R u121 Z2973 121)⟩,⟨⟨Z344,Z4004,Z344,Z344⟩,Z1339,Z2365,(R u64 Z3275 64)⟩,⟨⟨(R (R (R Z590 u11 11) u28 28) u44 44),(R Z4144 u114 114),(R (R (R Z590 u11 11) u28 28) u44 44),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,(R Z1605 u91 91),Z2542,Z3547⟩,⟨Z792,(R u101 Z1892 101),(R Z2801 u114 114),Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3932 u114 114),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1131 21),Z2201,(R Z3100 u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z4042 u114 114),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1456 21),Z2389,Z3337⟩,⟨⟨(R Z643 u5 5),Z4160,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u101 (R u65 Z1692 65) 101),Z2626,Z3602⟩,⟨(R u20 Z897 20),(R u101 Z1934 101),Z2850,Z3786⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3954,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u20 Z1188 20),(R u100 Z2266 100),(R u121 Z3150 121)⟩,⟨⟨(R u42 Z474 42),Z4091,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1519,Z2415,Z3434⟩,⟨Z681,(R Z1788 u36 36),Z2658,Z3647⟩,⟨(R (R Z986 u84 84) u91 91),(R u37 Z1973 37),Z2895,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1062 85),Z2051,(R u121 Z2934 121)⟩,⟨⟨Z308,Z3980,Z308,Z308⟩,(R u121 Z1271 121),Z2332,(R Z3258 u128 128)⟩,⟨⟨Z545,Z4132,Z545,Z545⟩,(R u27 Z1566 27),Z2462,Z3508⟩,⟨Z762,(R u100 Z1869 100),Z2766,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3915,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1104 85),(R (R (R u42 Z2138 42) u44 44) u58 58),(R u121 Z3027 121)⟩,⟨⟨Z353,Z4009,Z353,Z353⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2375,(R u64 (R Z3288 u32 32) 64)⟩,⟨⟨Z607,Z4148,Z607,Z607⟩,(R u96 Z1643 96),Z2560,Z3566⟩,⟨Z830,(R u101 Z1898 101),Z2811,Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3936,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1144 21),Z2217,(R Z3104 u128 128)⟩,⟨⟨(R u65 Z449 65),Z4046,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1475 85),Z2394,Z3351⟩,⟨⟨Z650,Z4164,Z650,Z650⟩,Z1712,Z2642,Z3609⟩,⟨Z908,(R u101 Z1939 101),Z2859,Z3810⟩⟩,⟨⟨⟨Z258,Z3958,Z258,Z258⟩,(R u20 Z1201 20),(R Z2272 u106 106),(R Z3183 u58 58)⟩,⟨⟨(R u42 Z478 42),Z4095,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u96 Z1529 96),Z2420,Z3446⟩,⟨Z695,(R u100 Z1800 100),Z2678,Z3663⟩,⟨(R u20 Z995 20),(R u101 Z1987 101),(R Z2907 u128 128),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3892,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1068 85),(R u100 Z2056 100),(R u121 Z2938 121)⟩,⟨⟨(R Z326 u5 5),Z3992,(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R Z1310 u28 28) u58 58),(R u42 Z2341 42),(R Z3262 u128 128)⟩,⟨⟨(R Z559 u91 91),Z4136,(R Z559 u91 91),(R Z559 u91 91)⟩,(R Z1577 u32 32),(R (R Z2484 u80 80) u128 128),Z3517⟩,⟨(R Z775 u80 80),(R u37 Z1876 37),Z2771,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3919,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),(R (R u42 Z2142 42) u58 58),(R u121 Z3039 121)⟩,⟨⟨(R Z400 u80 80),Z4013,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 Z1432 96),(R Z2380 u106 106),Z3321⟩,⟨⟨(R Z616 u80 80),Z4152,(R Z616 u80 80),(R Z616 u80 80)⟩,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z2567 u58 58),Z3572⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1906 37),Z2830,Z3773⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3940,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u85 Z1159 85),Z2221,(R u57 Z3112 57)⟩,⟨⟨Z462,Z4083,Z462,Z462⟩,(R u85 Z1493 85),Z2401,Z3395⟩,⟨Z660,(R Z1735 u36 36),Z2646,Z3620⟩,⟨Z936,Z1958,(R u64 Z2873 64),Z3818⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3962,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u96 Z1222 96),(R u37 Z2290 37),(R Z3206 u128 128)⟩,⟨⟨Z488,Z4099,Z488,Z488⟩,Z1536,Z2426,Z3456⟩,⟨(R Z718 u80 80),Z1811,(R (R Z2695 u84 84) u114 114),Z3670⟩,⟨(R (R u20 Z1010 20) u28 28),(R u101 Z2000 101),(R Z2911 u128 128),Z3861⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
