import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2743184 : Store4 := (node (node (node (node (node (lf 57349) (lf 3691405331) (lf 1153045214564942032) (lf 123155503644696)) (node (lf 7674638256168252850312) (lf 33538661785629) (lf 1007715) (lf 7674638256168252850312)) (node (lf 828750302635278472) (lf 1630279) (lf 17249034479) (lf 828750302635278472)) (node (lf 3691372583) (lf 941365585509941392) (lf 3522881) (lf 3691372583))) (node (node (lf 13221568645) (lf 846777897163571348) (lf 13208400242012121219142) (lf 1294366)) (node (lf 99516339626131) (lf 139101174472861) (lf 8389599349) (lf 99516339626131)) (node (lf 122606352326807) (lf 128106595147913) (lf 17249018081) (lf 122606352326807)) (node (lf 162730942431240) (lf 6510272537) (lf 3391845) (lf 162730942431240))) (node (node (lf 13355901063) (lf 9076653869361651925142) (lf 15638249672) (lf 109964048269376)) (node (lf 47832447049751) (lf 106115691405495) (lf 2023655) (lf 47832447049751)) (node (lf 53330676293661) (lf 14027432133) (lf 3383707) (lf 53330676293661)) (node (lf 1433647) (lf 139103322218715) (lf 3539313) (lf 1433647))) (node (node (lf 110511187435657) (lf 1116998273120780440) (lf 16040714415) (lf 123159664394326)) (node (lf 118208171532423) (lf 1441187619047702576) (lf 2072827) (lf 118208171532423)) (node (lf 123705863938193) (lf 16040845519) (lf 3326251) (lf 123705863938193)) (node (lf 4362477613) (lf 123710025195679) (lf 3383707) (lf 4362477613)))) (node (node (node (lf 1204357) (lf 12550856883) (lf 1153045214564843680) (lf 86871887822876)) (node (lf 14161191059) (lf 95509714816837451367415836) (lf 111830139851395718072385586) (lf 14161191059)) (node (lf 120407194837147) (lf 12027736546106405347334) (lf 17248936127) (lf 120407194837147)) (node (lf 56628540203047) (lf 119861130453138) (lf 3342663) (lf 56628540203047))) (node (node (lf 7231862348606289805445) (lf 1499191) (lf 131407277777095) (lf 138549069316126)) (node (lf 99516339626117) (lf 139100905906333) (lf 8389566517) (lf 99516339626117)) (node (lf 8191210140627843072142) (lf 1044949476249747592) (lf 141304224751809) (lf 8191210140627843072142)) (node (lf 1532079) (lf 8120967241) (lf 3359079) (lf 1532079))) (node (node (lf 1677795335) (lf 106115288719541) (lf 893005) (lf 126456722931776)) (node (lf 100615582834835) (lf 12953575599) (lf 16577781943) (lf 100615582834835)) (node (lf 87046200935750735069642768) (lf 15906480325) (lf 3490073) (lf 87046200935750735069642768)) (node (lf 7449600047) (lf 123709890863261) (lf 3408249) (lf 7449600047))) (node (node (lf 86321394720901) (lf 12685107355) (lf 202317522370640) (lf 136354475212896)) (node (lf 7895918115861830975622) (lf 1441187618913386528) (lf 2072701) (lf 7895918115861830975622)) (node (lf 123708011454617) (lf 6510223439) (lf 3506485) (lf 123708011454617)) (node (lf 4362477585) (lf 15101321423) (lf 100065222246416) (lf 4362477585)))) (node (node (node (lf 1409359877) (lf 11363716799950764785700) (lf 7315431461) (lf 1277980)) (node (lf 29138736029715) (lf 103916399665309) (lf 2023603) (lf 29138736029715)) (node (lf 121508719730843) (lf 118210990497927) (lf 1153058960071049406) (lf 121508719730843)) (node (lf 127005338427527) (lf 1108007568553951430) (lf 3342667) (lf 127005338427527))) (node (node (lf 2617434119) (lf 11437512780695877238806) (lf 9076870068535266394310) (lf 123157382692916)) (node (lf 30238247673875) (lf 35738356244535) (lf 8121147447) (lf 30238247673875)) (node (lf 35736342749213) (lf 1695949) (lf 3227907) (lf 35736342749213)) (node (lf 11879686309) (lf 14967087323) (lf 3539303) (lf 11879686309))) (node (node (lf 4899086345) (lf 136902151184567) (lf 139104127393965) (lf 126457259802696)) (node (lf 118208171548823) (lf 12819325087) (lf 141303956185273) (lf 118208171548823)) (node (lf 88521357598865) (lf 5436465223) (lf 3408169) (lf 88521357598865)) (node (lf 16040468655) (lf 1008927827197264028) (lf 3506553) (lf 16040468655))) (node (node (lf 112710479093893) (lf 68723839311931) (lf 202317387923504) (lf 112710479093893)) (node (lf 101715094462613) (lf 141300197728433) (lf 14020088513050138345532) (lf 101715094462613)) (node (lf 3557138469) (lf 6510223377) (lf 3522871) (lf 3557138469)) (node (lf 97318457409680) (lf 14967038159) (lf 136349106503696) (lf 97318457409680)))) (node (node (node (lf 4630683653) (lf 103916265447603) (lf 1603345246266621988) (lf 136349911810076)) (node (lf 29139004465157) (lf 106115557138589) (lf 1859795) (lf 29139004465157)) (node (lf 1302559) (lf 1035941177416278150) (lf 1126035162746568894) (lf 1302559)) (node (lf 3288653861) (lf 1108007568553853078) (lf 3408225) (lf 3288653861))) (node (node (lf 11208302727) (lf 100617327796375) (lf 9076870068535266164902) (lf 117659958689846)) (node (lf 47832447000599) (lf 35738356146207) (lf 2040055) (lf 47832447000599)) (node (lf 53330676293663) (lf 1679437) (lf 3326211) (lf 53330676293663)) (node (lf 11611185293) (lf 1810525) (lf 3408241) (lf 11611185293))) (node (node (lf 110511187370119) (lf 136901614280857) (lf 7449927727) (lf 1835104)) (node (lf 100615985488019) (lf 12819226783) (lf 136905708339384) (lf 100615985488019)) (node (lf 88521223381137) (lf 14966989007) (lf 3162411) (lf 88521223381137)) (node (lf 16040583343) (lf 52232909938719) (lf 3416479) (lf 16040583343))) (node (node (lf 927837191354310790) (lf 35738221977629) (lf 958515) (lf 927837191354310790)) (node (lf 6789122479188201341064) (lf 1613893) (lf 1153060609606910140) (lf 6789122479188201341064)) (node (lf 303109) (lf 123709085556937) (lf 3408193) (lf 303109)) (node (lf 3691421747) (lf 1843297) (lf 105563317338136) (lf 3691421747))))) (node (node (node (node (lf 155655) (lf 12282405043) (lf 1013431976714698912) (lf 126454038577176)) (node (lf 7674638256168252833928) (lf 68723570810925) (lf 1007667) (lf 7674638256168252833928)) (node (lf 828750302635262088) (lf 56630687948871) (lf 17249034463) (lf 828750302635262088)) (node (lf 3691307015) (lf 5839151123) (lf 3547567) (lf 3691307015))) (node (node (lf 11074117765) (lf 828761849185206420) (lf 13208400242012121219110) (lf 117658348077086)) (node (lf 86321931657349) (lf 103915996946589) (lf 991349) (lf 86321931657349)) (node (lf 87421577519247) (lf 1044949476249747652) (lf 17249018049) (lf 87421577519247)) (node (lf 163831125229612) (lf 8120885321) (lf 3424613) (lf 163831125229612))) (node (node (lf 13356032135) (lf 9076626847213796245654) (lf 16644907208) (lf 1572928)) (node (lf 47832446984199) (lf 12953575611) (lf 2023639) (lf 47832446984199)) (node (lf 35736342700049) (lf 14832771277) (lf 3178761) (lf 35736342700049)) (node (lf 3288719399) (lf 123709890977949) (lf 3391859) (lf 3288719399))) (node (node (lf 900799099506311300) (lf 4228358203) (lf 131407076245678) (lf 136353804124246)) (node (lf 118209782210711) (lf 1441187619047702560) (lf 16980599003) (lf 118209782210711)) (node (lf 123708011454621) (lf 14966972559) (lf 3375413) (lf 123708011454621)) (node (lf 4362477585) (lf 123710025162959) (lf 83572547584016) (lf 4362477585)))) (node (node (node (lf 1204359) (lf 12282388627) (lf 1153045214430625952) (lf 100066027552796)) (node (lf 10403111059) (lf 106115557187765) (lf 2056439) (lf 10403111059)) (node (lf 981886983952629915) (lf 118211393167559) (lf 17248805055) (lf 981886983952629915)) (node (lf 56628540137479) (lf 1761367) (lf 3162443) (lf 56628540137479))) (node (node (lf 1105927) (lf 11437260579116744491030) (lf 131407277777063) (lf 109963242962996)) (node (lf 702645114753925252) (lf 9298023808194401632412) (lf 958517) (lf 702645114753925252)) (node (lf 8191210140077751713934) (lf 1044949476249731208) (lf 141304224555201) (lf 8191210140077751713934)) (node (lf 12483674284) (lf 6510157849) (lf 3408231) (lf 12483674284))) (node (node (lf 1140924421) (lf 101717107974297) (lf 8389501005) (lf 138551351017536)) (node (lf 118207768879251) (lf 12953575583) (lf 16577650871) (lf 118207768879251)) (node (lf 88521357631641) (lf 15906611405) (lf 3293473) (lf 88521357631641)) (node (lf 11879702695) (lf 139103322218653) (lf 3424633) (lf 11879702695))) (node (node (lf 95117487743109) (lf 9224227824150620029082) (lf 202317522370608) (lf 136354877866086)) (node (lf 1253401) (lf 106115691421873) (lf 14020088513050675347548) (lf 1253401)) (node (lf 123708011454609) (lf 6510223437) (lf 3522869) (lf 123708011454609)) (node (lf 106114751783057) (lf 123710025097375) (lf 105562780467216) (lf 106114751783057)))) (node (node (node (lf 2483101701) (lf 11363716799950764785684) (lf 1603345246266867780) (lf 117658213859356)) (node (lf 29139004465171) (lf 139100906021045) (lf 2056419) (lf 29139004465171)) (node (lf 6936696433977169445004) (lf 127007083520135) (lf 1153058960070918334) (lf 6936696433977169445004)) (node (lf 127005875298439) (lf 999917328870719638) (lf 3178833) (lf 127005875298439))) (node (node (lf 4764917767) (lf 11437512784544503480342) (lf 9076870068535266394278) (lf 105565330604086)) (node (lf 30238650343447) (lf 35738356244511) (lf 7986798679) (lf 30238650343447)) (node (lf 18144022437905) (lf 1794253) (lf 3252619) (lf 18144022437905)) (node (lf 12685025453) (lf 16846135515) (lf 3285391) (lf 12685025453))) (node (node (lf 4899151881) (lf 136901614297241) (lf 15906472108) (lf 136352864600136)) (node (lf 100615582834823) (lf 105015642808479) (lf 140754200477928) (lf 100615582834823)) (node (lf 106113677910169) (lf 7449747535) (lf 3424553) (lf 106113677910169)) (node (lf 12819226791) (lf 1135028616763637916) (lf 3539321) (lf 12819226791))) (node (node (lf 96217938927759) (lf 33539064504349) (lf 974965) (lf 96217938927759)) (node (lf 88520954929289) (lf 9445602264933595545760) (lf 114852565098911132447113276) (lf 88520954929289)) (node (lf 368677) (lf 101553310987325458780586000) (lf 3277117) (lf 368677)) (node (lf 105564995960976) (lf 14967038111) (lf 85772107743256) (lf 105564995960976)))) (node (node (node (lf 9463472261) (lf 101716973740181) (lf 1892455) (lf 138548935098396)) (node (lf 10182728842672787832836) (lf 139101174472885) (lf 1859763) (lf 10182728842672787832836)) (node (lf 34636831121431) (lf 1646665) (lf 17249050873) (lf 34636831121431)) (node (lf 162730942447652) (lf 9076798001593970114710) (lf 3490145) (lf 162730942447652))) (node (node (lf 13355786375) (lf 105015642742935) (lf 9076870067985174806694) (lf 123157516910646)) (node (lf 30238650327059) (lf 34638576148511) (lf 16712130791) (lf 30238650327059)) (node (lf 35736342732825) (lf 5436448837) (lf 3350935) (lf 35736342732825)) (node (lf 15906218149) (lf 68725987057755) (lf 3441009) (lf 15906218149))) (node (node (lf 84122371432581) (lf 136902151184537) (lf 1648378493358686254) (lf 1884262)) (node (lf 118208171532435) (lf 7084410014100092207262) (lf 2056315) (lf 118208171532435)) (node (lf 106113677893785) (lf 16040730831) (lf 3244331) (lf 106113677893785)) (node (lf 16040452239) (lf 52232641437727) (lf 3441021) (lf 16040452239))) (node (node (lf 6493974569610265067656) (lf 68723839311925) (lf 1007735) (lf 6493974569610265067656)) (node (lf 720660063086346376) (lf 1459208065542299652) (lf 1153060609606779068) (lf 720660063086346376)) (node (lf 99517413499013) (lf 114912724066449) (lf 3440961) (lf 99517413499013)) (node (lf 3959857203) (lf 6510321697) (lf 109961363914776) (lf 3959857203))))) (node (node (node (node (lf 141838207991812) (lf 12550840499) (lf 1153045214564941984) (lf 136349643374616)) (node (lf 1543675923) (lf 68723570810909) (lf 811059) (lf 1543675923)) (node (lf 87421711769747) (lf 56630687883271) (lf 17249034431) (lf 87421711769747)) (node (lf 6912663591) (lf 14698602707) (lf 3178821) (lf 6912663591))) (node (node (lf 11074183301) (lf 846776247694688404) (lf 13208400238163494748198) (lf 123155906297886)) (node (lf 99516339658901) (lf 139100905971885) (lf 8121131061) (lf 99516339658901)) (node (lf 8191210140627843104918) (lf 936859236700815496) (lf 17248821441) (lf 8191210140627843104918)) (node (lf 1433773) (lf 5839069209) (lf 3457381) (lf 1433773))) (node (node (lf 1122313) (lf 9076653869361651826838) (lf 1941613) (lf 117660629778496)) (node (lf 84023517438318590189256710) (lf 106115691372719) (lf 2023607) (lf 84023517438318590189256710)) (node (lf 53330676293657) (lf 15906513101) (lf 3178773) (lf 53330676293657)) (node (lf 4228259887) (lf 139103053766813) (lf 3252619) (lf 4228259887))) (node (node (lf 900803498022609030) (lf 12819341499) (lf 7449976913) (lf 138552827412566)) (node (lf 118209782145159) (lf 11806208975238779502624) (lf 2056411) (lf 118209782145159)) (node (lf 106113677861009) (lf 16040714383) (lf 3391797) (lf 106113677861009)) (node (lf 532529) (lf 15101321431) (lf 85771570872336) (lf 532529)))) (node (node (node (lf 9798992004) (lf 1482805) (lf 843875) (lf 105563585773596)) (node (lf 7748434236364146507923) (lf 106115557187741) (lf 2023651) (lf 7748434236364146507923)) (node (lf 981886983818403986) (lf 127007486189767) (lf 16040845503) (lf 981886983818403986)) (node (lf 10847144912193109417990) (lf 103367511432038389123694614) (lf 3244363) (lf 10847144912193109417990))) (node (node (lf 2617319431) (lf 11437512784544503578662) (lf 128108608413863) (lf 1474612)) (node (lf 810733704834072708) (lf 9298010295745849426076) (lf 8121147495) (lf 810733704834072708)) (node (lf 1318945) (lf 745549) (lf 141303956119745) (lf 1318945)) (node (lf 1417261) (lf 8120967193) (lf 3424615) (lf 1417261))) (node (node (lf 1677795333) (lf 136901614297269) (lf 8389500973) (lf 1638472)) (node (lf 87421443301511) (lf 105015911309471) (lf 2039929) (lf 87421443301511)) (node (lf 88521357631633) (lf 14832738445) (lf 3227943) (lf 88521357631633)) (node (lf 12819243183) (lf 139103053652125) (lf 3449251) (lf 12819243183))) (node (node (lf 95118293082253) (lf 1548349) (lf 1657385143260282928) (lf 138553901154406)) (node (lf 10330320810210796666888) (lf 106115691389089) (lf 14020088513050675347516) (lf 10330320810210796666888)) (node (lf 7084274890716363292816) (lf 6510223433) (lf 3359031) (lf 7084274890716363292816)) (node (lf 106114751766673) (lf 15101321375) (lf 109960827043856) (lf 106114751766673)))) (node (node (node (lf 4630585349) (lf 11363716796102272647188) (lf 1603345246266867748) (lf 123155772080156)) (node (lf 29139004497941) (lf 139100906021021) (lf 2056403) (lf 29139004497941)) (node (lf 8117288054694580748428) (lf 127008023109831) (lf 1153058959534047422) (lf 8117288054694580748428)) (node (lf 100067236438150) (lf 1108007568553951382) (lf 3359063) (lf 100067236438150))) (node (node (lf 4765048839) (lf 105015777091735) (lf 8781695141208057757862) (lf 109963377180726)) (node (lf 47830836387863) (lf 35738356211759) (lf 7986798647) (lf 47830836387863)) (node (lf 35736342749209) (lf 1794255) (lf 3260675) (lf 35736342749209)) (node (lf 15906250925) (lf 14832853147) (lf 3342703) (lf 15906250925))) (node (node (lf 79791760533807327459983364) (lf 106115288703129) (lf 1957999) (lf 138551887888456)) (node (lf 118207768879239) (lf 12819292335) (lf 1153058410315186360) (lf 118207768879239)) (node (lf 123705863954585) (lf 7449731143) (lf 3457321) (lf 123705863954585)) (node (lf 11745419407) (lf 1826911) (lf 3187075) (lf 11745419407))) (node (node (lf 113811198828687) (lf 68723570860085) (lf 1007733) (lf 113811198828687)) (node (lf 101715631349911) (lf 9445602264933327044768) (lf 14020088509751603462204) (lf 101715631349911)) (node (lf 3557072901) (lf 123709085573321) (lf 3277119) (lf 3557072901)) (node (lf 105564995944592) (lf 14966972575) (lf 86871619387416) (lf 105564995944592)))) (node (node (node (lf 10000343173) (lf 103916265447589) (lf 56631493189671) (lf 105563719991326)) (node (lf 86321931657363) (lf 106115557073053) (lf 1728691) (lf 86321931657363)) (node (lf 52231030448159) (lf 4899512329) (lf 17249050849) (lf 52231030448159)) (node (lf 162730271342600) (lf 6510272585) (lf 3514795) (lf 162730271342600))) (node (node (lf 11208351879) (lf 7010591510958326464662) (lf 136904835915977) (lf 136351656640566)) (node (lf 47832446984211) (lf 34638307647519) (lf 16712130775) (lf 47832446984211)) (node (lf 35736342732817) (lf 6241787981) (lf 3416479) (lf 35736342732817)) (node (lf 15906349229) (lf 68725987057741) (lf 3457393) (lf 15906349229))) (node (node (lf 110510650499205) (lf 864792845495992472) (lf 16040911055) (lf 2031736)) (node (lf 118209782145171) (lf 1581121) (lf 8389615707) (lf 118209782145171)) (node (lf 123705863938201) (lf 14027448463) (lf 3260715) (lf 123705863938201)) (node (lf 8781505959783715618958) (lf 123710025195735) (lf 3473789) (lf 8781505959783715618958))) (node (node (lf 7674566190327676371080) (lf 68723839311917) (lf 974947) (lf 7674566190327676371080)) (node (lf 828750302635278484) (lf 112713432342661) (lf 1139548160517701820) (lf 828750302635278484)) (node (lf 11544076420) (lf 123709085556881) (lf 3473729) (lf 11544076420)) (node (lf 3557187603) (lf 12986944728738600452128) (lf 1245208) (lf 3557187603))))) (node (node (node (node (lf 1106053) (lf 12148170899) (lf 9445746397716005126304) (lf 138548666662936)) (node (lf 10134659219) (lf 68723570745373) (lf 679987) (lf 10134659219)) (node (lf 102815008792731) (lf 12027664488512367419398) (lf 17248936159) (lf 102815008792731)) (node (lf 6912532487) (lf 14430134419) (lf 3342661) (lf 6912532487))) (node (node (lf 13221666949) (lf 846777897163456660) (lf 13208400242012120989734) (lf 136350046027806)) (node (lf 99516071190661) (lf 139100905971869) (lf 1024117) (lf 99516071190661)) (node (lf 8191210140627843104910) (lf 1044945627757707400) (lf 141304224751841) (lf 8191210140627843104910)) (node (lf 1532077) (lf 8120885273) (lf 3539301) (lf 1532077))) (node (node (lf 1140924423) (lf 9076653868811560468630) (lf 1024109) (lf 123158187999296)) (node (lf 87421443301523) (lf 12953575607) (lf 16577781975) (lf 87421443301523)) (node (lf 53330676293649) (lf 14832738501) (lf 3277079) (lf 53330676293649)) (node (lf 7449485359) (lf 139103322218701) (lf 3375481) (lf 7449485359))) (node (node (lf 900803498022609028) (lf 12685107379) (lf 7449976881) (lf 126458870415456)) (node (lf 6715326495144419672198) (lf 1441187619047604256) (lf 2056379) (lf 6715326495144419672198)) (node (lf 123705863905425) (lf 1712209) (lf 3473717) (lf 123705863905425)) (node (lf 401425) (lf 123710025162911) (lf 86871082516496) (lf 401425)))) (node (node (node (lf 1089541) (lf 11363464594523139899412) (lf 1884387) (lf 109961632350236)) (node (lf 1220629) (lf 139101174472891) (lf 2023635) (lf 1220629)) (node (lf 981886983952621714) (lf 127008023060679) (lf 1153058960071049438) (lf 981886983952621714)) (node (lf 127005875364007) (lf 118211661586583) (lf 3293515) (lf 127005875364007))) (node (node (lf 4764803079) (lf 11437512784544503578646) (lf 131407143297191) (lf 117659824472116)) (node (lf 1237015) (lf 1564735) (lf 8121147479) (lf 1237015)) (node (lf 18144022470681) (lf 181425459019852) (lf 1157563659344150720) (lf 18144022470681)) (node (lf 4094042157) (lf 8120770585) (lf 3457383) (lf 4094042157))) (node (node (lf 1677860873) (lf 106115288719513) (lf 8389501005) (lf 117661166649416)) (node (lf 100615985504407) (lf 12819325111) (lf 206716307161204) (lf 100615985504407)) (node (lf 123705863954589) (lf 15906480269) (lf 3375401) (lf 123705863954589)) (node (lf 11879702671) (lf 1135030266232520908) (lf 3473785) (lf 11879702671))) (node (node (lf 112710479126669) (lf 35738222026805) (lf 202317522141232) (lf 112710479126669)) (node (lf 88520954929301) (lf 141300197744801) (lf 14020088513050675216444) (lf 88520954929301)) (node (lf 1351717) (lf 5436416017) (lf 3473719) (lf 1351717)) (node (lf 105564995961004) (lf 14967070935) (lf 1179664) (lf 105564995961004)))) (node (node (node (lf 2483200005) (lf 11363716799950764670996) (lf 1603345245595533348) (lf 126454307012636)) (node (lf 29138736029701) (lf 106115557138605) (lf 2056371) (lf 29138736029701)) (node (lf 8117414157133615890572) (lf 127008023044231) (lf 1153056760510791870) (lf 8117414157133615890572)) (node (lf 126455515504774) (lf 1108003719927611542) (lf 3318163) (lf 126455515504774))) (node (node (lf 10134560903) (lf 101717107859607) (lf 9076843046387410583718) (lf 1490998)) (node (lf 30238247673863) (lf 35738356211743) (lf 7986667575) (lf 30238247673863)) (node (lf 35736342749201) (lf 14631420108) (lf 3293443) (lf 35736342749201)) (node (lf 12684992677) (lf 9224371956933029675162) (lf 3375473) (lf 12684992677))) (node (node (lf 110510650499207) (lf 136902151184565) (lf 7449927759) (lf 1753174)) (node (lf 118209782161559) (lf 12819292319) (lf 140754200477880) (lf 118209782161559)) (node (lf 123708011454623) (lf 14027448519) (lf 3522857) (lf 123708011454623)) (node (lf 16040452263) (lf 53332690001951) (lf 3391869) (lf 16040452263))) (node (node (lf 927837190414786694) (lf 35738221977645) (lf 958563) (lf 927837190414786694)) (node (lf 88520954912905) (lf 9445602263833815416992) (lf 1153060609606910172) (lf 88520954912905)) (node (lf 434213) (lf 123709085573265) (lf 3375425) (lf 434213)) (node (lf 1466419) (lf 8265145767599913156766) (lf 100065759117336) (lf 1466419)))) (node (node (node (lf 11074084997) (lf 846777897163571364) (lf 61029808136231) (lf 109961766567966)) (node (lf 99516071190675) (lf 139101174472877) (lf 1126035161941164210) (lf 99516071190675)) (node (lf 105014166282391) (lf 128107132035271) (lf 17249050817) (lf 105014166282391)) (node (lf 162730942447624) (lf 8120967255) (lf 3375461) (lf 162730942447624))) (node (node (lf 11208417415) (lf 9076653869361651925158) (lf 16644907238) (lf 138550679928886)) (node (lf 30238650327047) (lf 11732412989545260630046) (lf 16712130743) (lf 30238650327047)) (node (lf 53328528777233) (lf 7315497029) (lf 3547567) (lf 53328528777233)) (node (lf 15906218125) (lf 68725987057693) (lf 3482023) (lf 15906218125))) (node (node (lf 110511187370117) (lf 1116998273120780468) (lf 16040911023) (lf 2064508)) (node (lf 100615985488007) (lf 11806208975238779502624) (lf 8389615675) (lf 100615985488007)) (node (lf 106113677893777) (lf 16040714439) (lf 3309867) (lf 106113677893777)) (node (lf 1450033) (lf 15101321435) (lf 3539325) (lf 1450033))) (node (node (lf 7674638247921714299016) (lf 68723839311901) (lf 974899) (lf 7674638247921714299016)) (node (lf 828746454143238280) (lf 13691822212) (lf 1153060608667254972) (lf 828746454143238280)) (node (lf 1368103) (lf 123709085524113) (lf 3506497) (lf 1368103)) (node (lf 3959873587) (lf 141302345474257) (lf 117657945423896) (lf 3959873587))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1962337c3a90c99 0x19ce32b8671873e 0x8f611e84910489 0x2a40bd82a3044d) (w 0x19d61018240848b 0x19de0db81b90225 0xb0e16182c90355 0x168233cc5250815)) (q (w 0x19ee2dc85a18bb2 0x19f626183f10721 0x15b22cac5e10b29 0x17642eb467f8bc2) (w 0x1de0ed80768d03 0x1a0e24784950a1d 0x45408b8269021d 0x1a160fc822e84d3))) (q (q (w 0x138427b46878182 0x1a2e26183948d13 0x334006468d81a2 0x123c1cc40c7818e) (w 0xf8c18583938726 0x1a4634085b88d1f 0x1a22349c0950425 0x147c27d46898a36)) (q (w 0x17642bc469589c2 0x148c28d864a8d2f 0x1a6e27084fa8d33 0x136234ec29b0d29) (w 0x101234fc43d0976 0x146c26946a18a4a 0x131416b82408d47 0x166e2ce859a8d4b)))) (q (q (q (w 0xb7c353c6970ac9 0x1aa6187839685bf 0x13e2355c3e70729 0xc441cc46ad89c2) (w 0xe4a1ccc4c307e6 0x19fc2bb46af8622 0x1ace24882208d63 0x8522b6c56d0459)) (q (w 0x11e410746b583f2 0x12e426b420f842e 0x16a42f085b6842f 0x157c2cb858e8d6f) (w 0x135a35cc1a3065e 0x12fc26b46bb897a 0x1afe188800c8d7b 0x1b060a982cb05e9))) (q (q (w 0x15860d1853b0ac1 0x105a361c4c50481 0xabc17346c5890a 0x1a361f9868c8d8f) (w 0x1844364c0a50c59 0xc9c1a083288d97 0x1b3e0d881aa8d9b 0x882368c5d90ac9)) (q (w 0xb3c0d546d3854e 0x1b5e35382e88dab 0x1b6632c81690c85 0x172a36dc44509fd) (w 0x1b762bd85cb8b9a 0x17842d446df899e 0x90a371c59f0dc3 0x90a372c48f093a))))) (q (q (q (q (w 0x157c0d146e7898a 0x5541f684088abf 0x56c05281028dd3 0x1bb606386208dd7) (w 0x1b4a377c4cb0485 0xa8417b46d38406 0x1ac417146f182b6 0x1bd629186408de7)) (q (w 0x5dc0f286d7041d 0x195a37bc2790daf 0xeac32686f9861e 0x1bf60f282e88df7) (w 0x40209fc13f07f9 0x16e423846ff80c2 0x14f41b681e5088e 0x12ac13d82110aca))) (q (q (w 0x7e428d866502ee 0x96431c86450c5e 0x1364269825304b6 0x1bf2317c64f0bfe) (w 0x1c0e29e87018af2 0x842382c4950a31 0x15e429e856502ee 0x18840f282b705ce)) (q (w 0x12a431081390c5a 0x1a32383c62d04f6 0x197c38383f30e0a 0x18b2382c5fd04b2) (w 0x175a383c5fd04b2 0x7e438347038e06 0x8a40ca81d30e0a 0x94c31b47058086)))) (q (q (q (w 0x146c38287098bfa 0x1c2e0f2819a8e0b 0x8442b2853d0aa2 0x1c1638284d88e1b) (w 0x1c14387c5230c85 0x10bc37d86f90c5e 0x175a317c4bb085a 0x1be617186978d2e)) (q (w 0x10b425d862f09a5 0x15942ec85508c5f 0x1c160bb870c8df7 0x13b2386c0a30205) (w 0x17342bd4711888e 0x9ec38247138aa6 0x96c0fc84a90c86 0x197c26c87090e0e))) (q (q (w 0x18bc1d085fd02fe 0x134c28d84bb085a 0x84a317c42d0976 0x4e42fa4709890e) (w 0x1c5e0b7819a8e2b 0x14c238cc4e10a1d 0x1c6e002855b0b8a 0x154a38ec2a50355)) (q (w 0x1c7e2dd85538b9a 0x842149c2930e39 0x120420a471d83f2 0x1c8e10182228e43) (w 0x6aa392c1f90459 0x105a393c2950552 0x14ec29c472982ee 0x14ee104849e8a73)))))) (q (q (q (q (q (w 0x13ba395c1770335 0x10b426946f98df2 0x12dc343442d8976 0x1cb627381aa8d0f) (w 0x134a397c44d09d9 0x14c400247318976 0x15042b645318a66 0x150608381248a67)) (q (w 0x9c42b6c5610b69 0x80c10f45b584fa 0x155e29f85568e67 0x15aa2b8c53f0ae1) (w 0x1c6c0d1453f8a7e 0x1c6e12687228ad7 0x8b22adc55b0345 0x12042094723890a))) (q (q (w 0x16362c6832e8e6b 0x6aa39bc28b0355 0x13d2148c2a30522 0x16fc2de47398d2e) (w 0x1cee24b82248b7b 0x882395c1e50e55 0x6dc110473d804a 0xdb41b885ec836f)) (q (w 0x1d0612687328e7f 0x15523a1c24d0ce9 0xadc11945558b7e 0x13842884745896e) (w 0x8cc23f822a8e8f 0x8ce0fc82308457 0x1c9223fc2d70a31 0x120c27746f38de6)))) (q (q (q (w 0x14f42b285d70426 0x159616885188a7b 0x153a2ebc05b00f9 0xadc39245e18bc2) (w 0x113414184ec8e93 0x159627385648e97 0x1cda3a6c25909b1 0x10c0ca4737852e)) (q (w 0xb9c358822a8e9f 0x1d4e12684d48ea3 0x66a3aac44508d5 0x4ec17447578aae) (w 0x18bc32c475984fe 0x902216c42d0a42 0x1052317c253019e 0x75403c475b890a))) (q (q (w 0xbcc0f587368ebb 0x7b4161475f85ea 0x87a3b0c2f305ee 0x6d427c84970362) (w 0x1d9603a81268ec7 0x45a3b3c52d09ad 0x117c0d5476980da 0x7440d981f08ed7)) (q (w 0x1aea3b6c2f505e6 0x1cf43a0476f8a5a 0xf741c8473d8406 0xe1c1cb4771870a) (w 0x89a3b9c4cb01ba 0x144a0d8c2f70362 0x1dd626582c707ca 0xa36146829d0355))))) (q (q (q (q (w 0x87a3bbc3ed0a25 0x1de60d3820502fa 0x1dee02080430485 0x16ea3bec3d30801) (w 0x16b62d6846b0b9a 0x1b9412081d3032d 0x16b421145bb893a 0x1dfe01c81008b5b)) (q (w 0x11aa3c0c4870719 0xb1414647838cf6 0x10823c2c2f505ee 0xde420544218902) (w 0x17342d14787878e 0x173622284f88b47 0x102a2d7c5bf0b5d 0xf0c20247898792))) (q (q (w 0x17842d4478b87ba 0x72c06981968b53 0x1c322f0c23f0482 0x10ac11f470d80be) (w 0x16923c6c2c70a22 0x7407e45a58b7e 0x29411345bf8202 0x1e460e582f48f1f)) (q (w 0x6aa3c9c18f047d 0x41c13542c18582 0x1314163823e820f 0x7400f822684d7) (w 0x1dd629287748f2b 0x6523cbc4a10cbd 0x8ee0e9823b007e 0x89c10281cd0d9d)))) (q (q (q (w 0x1442367c2f70442 0x1e6616182f503a2 0x123cdc3450815 0xf941c945398a72) (w 0xb143c8823e8f3b 0x1e7e0c982428f23 0x8fa36ac2d50da9 0xb5428887a183ae)) (q (w 0x90a3d1c4c509c2 0x74e101867503a6 0x1e4a3d2c40d0845 0x6dc11147938992) (w 0x1e9e1f2868a836f 0x14623d4c1e70bd5 0x160c2c047ab88aa 0xdbe1b784708b03))) (q (q (w 0x160e26286d50ce9 0x1eb616384c50ce9 0x1e8e10187a30525 0x8fa3d7c1e70bdd) (w 0xa3c0d547b1807e 0x6a4156428f853e 0x7443a341a9834a 0x125c28842ad851e)) (q (w 0x111c39c82e48f67 0x1ed636e82e685cb 0x1ede10180cf0d49 0x1cb40d582d10a25) (w 0xa6c36782f28f73 0x145424585168d9f 0x8c0dc817c8a2b 0x1de1b280768373))))))) (q (q (q (q (q (q (w 0x1d0a28bc03d0eb9 0x12fc3a94743897e 0x1d7612487ac8ea7 0x1ad23d6c24b0f6d) (w 0x3841cc46b5894a 0x1bae12a86ea8733 0x18ba39ec24d0e79 0x12ac394462f897e)) (q (w 0x1d1606087448e53 0x16ea3b1c2a50ec5 0x129c17245bb891e 0xab617882ac85cb) (w 0x12178c4c50f19 0x14d400245378a6e 0x14d62ac81a2800b 0xcba0d1c55d0345))) (q (q (w 0x163c19745598b16 0xcbe2c8832e8abb 0x12262ec85c30911 0x14d22a4c59d0a91) (w 0x17542ac45358baa 0x15362e2854c8ab3 0x68a002c5b30009 0x165c2a541a38b66)) (q (w 0x14de2cb85368a97 0x1c122aec5970ab9 0xbac156458b8956 0xbae36f82e8855b) (w 0x84220cc1770831 0x15aa2c7c1770d8a 0x84c0ba81fd03f6 0x7c0be41fb841e)))) (q (q (q (w 0x163a2c8c223036e 0x163e25586d10b42 0x165e06980c90019 0x14fc2d1875b0421) (w 0x111c27685df0bb6 0x8ba2cec4a902ee 0x1c422d1c2b70182 0x6f427d45b3894e)) (q (w 0x1b5436145c388a6 0x175636e82e28b8b 0x133a2ecc27905d5 0x111c1b745d58baa) (w 0xe8c326436f83d2 0xf6c1ec855c8bb7 0x170e2e184f687b3 0xdc40d0871f08e1))) (q (q (w 0x1052362c1e7009e 0x84424085670b4a 0x111c0bb84ab0b3a 0xab416482f48dbf) (w 0x7b4160428f851e 0xab617b82f303d6 0x1b7a147c28f05e5 0x87a160c59d0906)) (q (w 0x1de41028025804a 0xbcc3b181cd0356 0xbea0e6c6cf05ee 0x104c2ac81790b0a) (w 0xef41b68369082a 0x13d4238848109ba 0x168434085bd0b66 0x129c17485790afa))))) (q (q (q (q (w 0x45a2acc1e5088e 0x13aa2cec2270372 0x168434084150902 0x6ec22946cf894e) (w 0x1c160a285588dbf 0x13ec10f834b0dbd 0x87e245849109f2 0x73236fc4e10a25)) (q (w 0x7ac0d541cd8536 0xdac197471183da 0x6143d2436b86d2 0x41e10281068e3f) (w 0x232102c3ad0cb9 0x414103838701b6 0x804117475b8142 0x1e362aa85ce8ef3))) (q (q (w 0x114a3dbc4c30dbd 0xfbc19b47bb8696 0xa240d185728f7b 0xfcc16587b68513) (w 0xfcc1c845738a3e 0x1f060c284248f7f 0x19f23e1c34b09f5 0x60c11847c58616)) (q (w 0x1f2628f86de8f8f 0x1aba3e5c2490481 0x111c20946af81c2 0x1f3e26185188f9b) (w 0x9823e8c51f0d59 0x1f4e11382250406 0x1f56263830f0721 0x161e17d85390b0d)))) (q (q (q (w 0xb5c36f47d78032 0x1f6e0e2822c8fb3 0x113c19d873509d5 0xce0198424889f) (w 0x70e0e381c30f49 0x8b2018c0310065 0x80c3e54033855e 0x1cd600b819c838f)) (q (w 0x6823d2c52f0a25 0x71a026c179009a 0x1e340d041798996 0xa260b98288838f) (w 0xafa3c6c0b30461 0x1c4c0cf42bf8aea 0x124c28c457585ce 0x1f2e25a871e8e27))) (q (q (w 0x13ca2d4c5a9033d 0x5f2240c4150902 0x5f612687330e7a 0x13ce11685710b61) (w 0x1be61df827f0df1 0x1882299c5330a9d 0x16a421247dd87e6 0x16a620684b5030a)) (q (w 0x1ab2352c0e30d49 0xeac32647df8a36 0x1f8e24b82228fc3 0x135a3f2c25709ad) (w 0x1fa625e87e78a46 0xcda3f5c1450c85 0x12d43e047ed8616 0x1c1613f87048f83)))))) (q (q (q (q (q (w 0x1fbe11281b90225 0x15641b485b508b5 0x11c423581850302 0x15f433f85bd0456) (w 0x79422382e70aee 0x1fc605982b70b6b 0x146c31b865f0c86 0x814310824d0fe7)) (q (w 0x15dc33f822e8feb 0x18cc382863e8fef 0xdec17e832a8e0b 0x44c08b8109079e) (w 0x3402e80a900d2 0x182c136814d0eb6 0x18fc2f487050ab2 0x16b2195c3f90c66))) (q (q (w 0x103425a818508ae 0xef41dd865b065e 0x136c27545e9888e 0x16ac22a86810a32) (w 0x12d40c284250b5a 0x196c22384a7081a 0x16ac2b085e88b57 0xad40f2855904fa)) (q (w 0x2bc2da82af0562 0xac415a82888b57 0x155c17382e90336 0x61421285b10b02) (w 0x16ac336840d096a 0xe541c88301061e 0xa260f283f3041a 0xc3c21b845f0329)))) (q (q (q (w 0x11ec38f865a8b57 0x15842d585e909d6 0x1a0437082e904fa 0x17042dc85b70b02) (w 0xad428c845508d6 0x129c0f282af0562 0x137427545ab888e 0x11c429c836b0bd2)) (q (w 0x154c2de830f009a 0x15ec2be83930d02 0x2bc05880b70af2 0x7942d585b505ce) (w 0x126432f8447094e 0xfcc144804d892a 0x1ce417440b18732 0xdae13e844d016f))) (q (q (w 0x134412684bd0161 0x134419586430a36 0x1fd41cc851b049a 0x2da058c2050fc2) (w 0x129c22383bf04fe 0xe4a05bc1e50cbe 0x2dc321432b861e 0x2c6102851b0162)) (q (w 0xc9e36682ff064d 0x10dc21881d70329 0x16ae1268636832b 0x8419145b1840a) (w 0xbfc19140218652 0x16de3f986208647 0xe4428d84bd0099 0x196a026c643097a))))) (q (q (q (q (w 0xc04187804f0b52 0x79c1f98399009a 0x134405887f50b62 0x13610287e1049a) (w 0xadc058c1850ea1 0x16c6314866d0b53 0x342ac826d0e79 0x1d0a2f4c0e50cbe)) (q (w 0x17a231fc3930a16 0x81431f87730a36 0x154c38b45e98c86 0xba4054857b0e36) (w 0x69439e826d0556 0x3740bf8197001a 0x139c2828395047e 0x80c25e849f0a06))) (q (q (w 0xe3c2dd463f8a36 0x103c0f2863e871f 0x111c36245bb871e 0x5bc2dd85eb0c96) (w 0x1c4054807f0e36 0x72c39e83370556 0x65c28b800d034a 0x13941ca823f01ba)) (q (w 0x127c28184e70a0a 0xc44190831f071e 0x146c35285e90616 0x13426c843d081e) (w 0x80c3f08205097a 0xaae10285b70397 0x197a012c0250441 0x34012826d0ab2)))) (q (q (q (w 0xa22012c49d070e 0x146c25e80b7816e 0x1f840e582ab0c6e 0x146c0268025040a) (w 0x8143f082ab0732 0x2cc2d840258c86 0x2cc2d4404d8c52 0xa260ec84628397)) (q (w 0x1f7a155c7b70e32 0x16ac26b431f8f86 0xe3e1028025097a 0x79402687f10c41) (w 0x134c21e80b7009b 0x8143f08025097a 0x19b205bc643071e 0x2bc11581850b6a))) (q (q (w 0xc2c2bb83930cfe 0x764157846305ce 0x1341f986830a26 0x2dc321849503ca) (w 0x9425e84d3087a 0x1361c782050fc2 0x8641f7831f066d 0x135c3e2849f0556)) (q (w 0x138425e84d3087a 0x196c0e58620816f 0x79425e84d3087a 0x9410287e1071e) (w 0x16f43aa87de8397 0x170c1e8857d054e 0xabc22a833105ce 0xfcc3db87190556)))))))) (q (q (q (q (q (q (q (w 0x13841fc81e50396 0x103c02680b7070a 0x9425e84d3087a 0x9632182050fc2) (w 0xe4a026c26d0b99 0x3205bc31101ca 0xbfc19241cb870e 0xe3e12b87e68433)) (q (w 0x9610284bd004a 0x12f4012838f0fd5 0x1e8c0be4025840a 0xeac327417d849a) (w 0xe3e0128656840b 0x5f427c81bb0e81 0x93428d84e10f46 0xe6625c86a282fb))) (q (q (w 0x135a281c0b30c45 0x8b210fc29b043e 0x62625a82b50312 0xe420c5c18b0461) (w 0xadc115450587de 0x10b421945178166 0xc62216c4b90862 0x16c621485ab86be)) (q (w 0x10222dac59b0ba1 0x16ee1f585b786ea 0x85a2e6c52709ad 0x29c08145d18a42) (w 0xa5c0d845e980be 0x1d1a0d8c5250586 0x1314147463f898a 0x13243cf428f858e)))) (q (q (q (w 0x1a8e06b80fc8cdb 0x85a352c5b10a1d 0xe407f47058a46 0x35c1ca47178486) (w 0xa3e28f828e8e3f 0x40a39cc51f0e8d 0x14a426b473d80b6 0x35c37283968e83)) (q (w 0xd7c21484628dcb 0x1d561b884708e8f 0xa7614e87990519 0x4023b9c0590019) (w 0xdc08140cd819a 0x7643d0479981fa 0x12fc3d887428f3f 0x1ecc13547a18406))) (q (q (w 0x65a3d8c18f08be 0x129c3e647b3807e 0x12e436f47cd881a 0x144c3cf872c8fcf) (w 0x1b3a3cfc6d50a2a 0x103420a47eb82de 0x1fce13d82c08fe3 0x3ea3fac52d0809)) (q (w 0x1c413447f980b6 0x1ff60f482e68ff7 0x14523ffc25f01f9 0xd74094480187d2) (w 0x131c1cb48038812 0x1aa626386a8900b 0xc8a403c3ed0a29 0x1d5c2d343238042))))) (q (q (q (q (w 0x138416c87768eaf 0x1022404c5270972 0x95c110480b86ee 0x1f9e28d87e6901b) (w 0x1c12407c43d0e61 0x83412e481184b6 0x14b412d82169027 0x20562c085a6842f)) (q (w 0x205e1b383b90805 0x206629084b909a5 0x206e1c880410729 0x207615b813905cd) (w 0xe4c1ac8385066d 0x12f419486cd072e 0x144a1cbc039007e 0x12e4144c50f0512))) (q (q (w 0x7e425482128d9b 0x208613c8212903f 0x208e24584951035 0x1aba412c79b09fd) (w 0x83412f482787ce 0x20a60fc821284bf 0x232415c3790805 0x32c04f8207070e)) (q (w 0x20b62e384ce811b 0x20be057804501f5 0x20c61ac835b0a29 0x1cba419c05f0649) (w 0x53c201472f84fa 0xe1440d48358792 0x20e60f2846e906f 0x10da41dc3870d51)))) (q (q (q (w 0xc3c25e8195072e 0x95c26a4195887a 0x10de1c28394872f 0x40226ac4e10ee9) (w 0x20fe069883d80b2 0x135a38bc0d30e2d 0xb1c11e48418a36 0x21161c387a69087)) (q (w 0x132c01c803b0dc9 0x211e2c880fe8dcb 0x91a23fc4c508fd 0x41a424c4c505ae) (w 0x29c006410785a2 0xc5c0e5484b813e 0x72e2638393072a 0x1be1e4806f0229))) (q (q (w 0x8c415880850ad5 0xbfa08ac22d0312 0x132429d4027804e 0x51c09c85e685ff) (w 0x14ee0a28714828f 0x11ce23c8473045d 0xdd423cc379066d 0x18fe36a863e8e2b)) (q (w 0x13dc0de82650355 0xe1428241bd89f6 0x35c1c945058986 0x1f1e06187c6909b) (w 0x118a427c55f0a6e 0x1e420edc1db06ca 0xbcc146829d092e 0x131412782c70a4a)))))) (q (q (q (q (q (w 0xd461a88308853b 0x135a1b2c2b70ae9 0x214612684bf0a42 0x175235ec24d0d79) (w 0x21322eac27f0262 0x1b94080484d87ca 0x214e12c86ba8dcb 0x135a42ac4950735)) (q (w 0x148c1cb485784b2 0x1b6e13686da872f 0x6fe1a781bf08a5 0x170a1a7c3590815) (w 0xb1c39c435989c6 0x9443824453898a 0x1d0612d87408e73 0x209241dc0cb1075))) (q (q (w 0xf941c84825878e 0x9e1a3802690b3 0x21021a3c24d0f41 0x12e41cb47a18972) (w 0x1aae25e86aa872f 0x168a037c16100dd 0x12ac20c45a3896e 0xc7e270831e8833)) (q (w 0xaaa37cc1410df1 0x13243d842ab8986 0xa760ad829c8f63 0x113a2ecc4a50bb1) (w 0x7841b5444f894e 0x1e7e262879e86d7 0x19a3d2c4c10f49 0x7d2032c065000e)))) (q (q (q (w 0x10e2033c1f3034a 0xc7a0f9c435091a 0xb543d841f58a36 0x10d619e844e863f) (w 0x45a21cc40d0e51 0x113e27f81bf837e 0x98c04280310ad5 0x66c10a8211038a)) (q (w 0x155c29f87250462 0x61425a81f90ae2 0x66c0d78210838b 0x7e42ab853f038a) (w 0x14cc0cd41af830a 0x61425a81c30392 0x21429b41c38f96 0x105c11880190062))) (q (q (w 0x1b442d0867f042a 0x7e425585510a9e 0x6140bb84b5081a 0x6bc00882148033) (w 0x1052018c1f90a7e 0xc601885a708ce 0x157c00c819d0336 0x70c20681850956)) (q (w 0x663e5817703f2 0x66c3e584ab0061 0xc62068185033a 0x1260c380490339) (w 0x1f62042c51d0e31 0x1c8c2114187898a 0x2c00380ac835f 0x4ac0a5810c8017))))) (q (q (q (q (w 0x80411840ad8252 0x29c39e410d817a 0x32c04f80fc8257 0x12bc25886388387) (w 0x98e22f8518838b 0x71431e84b70cc5 0x119e39085b2838b 0x14ce260876b0875)) (q (w 0x1c621a7c34f0809 0xf2c27e456b8a36 0x198e16587768c73 0xb82390c2d90ec9) (w 0x10c1c947238fee 0xec1c94729807e 0xc3c3b8403b806e 0x15c10c473d898e))) (q (q (w 0xddc19b4057800e 0x14740c3476586fa 0xfde1d883f6830f 0xcba2b5c4b90ad5) (w 0x3741ca432f8a72 0x8523b5c3870996 0xebc32e421582ee 0x1ec604a86108ee3)) (q (w 0x74a3ecc1690815 0xec07d41d38496 0x93c12047f781aa 0x123e24e848f01ae) (w 0x16c388806b00f5 0x210612a85e880f7 0x195a42dc6d50a31 0x5dc0d0485d8bb6)))) (q (q (q (w 0x21860c2872490bf 0x67a431c44d0d71 0x1ecc1204865830a 0x1d5c20a47b3847e) (w 0x68437d82108eaf 0x1bee255817703f2 0x1d9a244c3830911 0x1dfa12dc4bb04b6)) (q (w 0x93c351477f807e 0x219e04e800c8d47 0x21a60ac80fb0146 0xca2435c6a705c1) (w 0x14e42c4432980c2 0x133a183c355060e 0xb5c3bb45398946 0x14c0d0486d898a))) (q (q (w 0x116622c86b890df 0x5dc3f886e30031 0x111c160828304ea 0x16fc0e540198952) (w 0x842371c15501a2 0x14c2438c1770956 0xb82439c55b0306 0x784170487583ca)) (q (w 0xcf4234487784fa 0x1724340844b09d6 0x1ae2234c5cf0b7a 0x30c29843bb8776) (w 0x1c940cc82108187 0x16042b8853f05c2 0x13ae25885388333 0x61a29cc24f1085))))))) (q (q (q (q (q (q (w 0x147436f418787da 0xf40ea81968e4b 0x53c42482d70252 0x182c42486089087) (w 0x210e1f6884290f3 0x13b243dc04f0341 0x1eb4312487d89be 0x18d43d6861e90ff)) (q (w 0x29412586d29103 0x21fe43f863a8da7 0x21f2373c24b0dcd 0x14ac17b488384e2) (w 0xb1c12042f78536 0x4439a4241849e 0x4400b81a08e6b 0x5e10186e68023))) (q (q (w 0xbde12a816905ed 0x91a373c4c50481 0xae42ad4885898a 0x95411348878566) (w 0xf601e81969113 0x33c33184970481 0xb1c2894241898a 0x6142134663898a)) (q (w 0x21fe43f8600884f 0xbca3bcc0bd0ef1 0x222e12a81690362 0x131416387910f65) (w 0x21fc31847918406 0x182c3d686088c63 0x22360f2847090ff 0xb0a447c2b50abd)))) (q (q (q (w 0x16f42354891852e 0x225616c81aa9127 0x9be13782770abd 0x4a213bc1430bc9) (w 0xb6413145e583b6 0x115428a42638982 0x178e09b85e2912f 0x76c23183350159)) (q (w 0xb4c16681aa815b 0x284054800c859b 0x36406f800c8143 0xb342a081aa9133) (w 0xde417e8324859b 0x1c06980aa8a83 0x76c09340ab810e 0x1a6e28d869a9137))) (q (q (w 0x41e0d5872d020d 0x89a3c7c2a70f1d 0x170244ec0a50522 0x1154219489f8b02) (w 0x218e22588629143 0x228e1e183c9066d 0x2296238835308d5 0xe22453c4610a31)) (q (w 0x130404240898112 0xec41e8438988ba 0x22ae1b384709153 0x76e09481db0a31) (w 0x157a3bdc77b0019 0xb4c123454b8a96 0x22b61ef833685a7 0xcba317c2d70c5d))))) (q (q (q (q (w 0xcda182c3050606 0x22be1e0832f878e 0x223a0f4c1e90ea9 0x1b84018488f8562) (w 0x10542d3859f0aae 0x1a522cfc40d02ee 0xd8436f46958542 0x113a458c4e10a22)) (q (w 0x75c11e48b382c6 0x1cee0dc873a916b 0x1ab417981b50585 0x6d6150815b0de2) (w 0x200a378c1d708c5 0x4ec30a480387d6 0xb461688894916f 0xaa431f845f0e4d))) (q (q (w 0x13dc3cd85c2912b 0x1e0e3c187f08f37 0x20c03e81cf03dd 0x9be29b826e83df) (w 0x170a45cc5970201 0x57420545c3868a 0x13de2e184f69177 0x22320c7c18f05a5)) (q (w 0x115c22c42d38cf6 0x33c2f2847e88b3 0x22b420245c385ae 0x8460b882108bcb) (w 0x63a33dc13b0dad 0xfd4390418f8992 0x43625b810c8daf 0x20a2390c4b70ef1)))) (q (q (q (w 0x12842674779894a 0x216e262885a9053 0x109a430c4b510c1 0x12a43a54427896a) (w 0x41e14881068e97 0x222a371c3e70dc5 0x9243c8488b8a4a 0x6d628f81b48f23)) (q (w 0x452018c1770061 0x12dc4274115896a 0xa3e127828e909f 0x167a03dc16500f5) (w 0x149c407459f8956 0x111423b85ac915b 0x1b842aa803088ef 0x12fc12885cc8b5b))) (q (q (w 0x1f0e3e186ac917b 0xc9222dc56d08b5 0x15b60818027804e 0x16da2f2c34f0bc9) (w 0x179445788bf87d2 0x5040a285f28bcb 0x5360a685f09183 0xb661fa82d9114d)) (q (w 0x18e21fac14f080d 0xf2c0df81170e76 0x9540e641bf854e 0x14c32641cd82d2) (w 0xe6421e864c880f 0x18e62fe865d074a 0x22c21bbc3770805 0x94426b4403858e)))))) (q (q (q (q (q (w 0x48c3b2807c8e77 0xdf420541238212 0x17f41d38638914f 0x68e0d182be8c73) (w 0x48a15fc3cb0c21 0x157a091c069029e 0x852139c2730502 0xe9432642158956)) (q (w 0x7e40b8884e8503 0x24c04c853682e3 0x21ac438427384e6 0x230e0fc887090d7) (w 0x1f5a201c4c50805 0xc2107c20f03fa 0xc62b785550b5e 0xb6a2b7c4410731))) (q (q (w 0x1e822d7c1a5034e 0x13443847d784a2 0x87a026c1f90b3e 0x5a433c421f84ae) (w 0x23161ba84008cf3 0x231e0c280310461 0xe2239dc4bf0e75 0x7240d1438987d2)) (q (w 0x21c4107858e8347 0x1eac235420f82ee 0x18ae440862a8b1f 0x85205ec0bd0185) (w 0x37c12340c3811e 0x220613686ac8f57 0x156c29b80bd0315 0x21ea0c5c2b1111e)))) (q (q (q (w 0x64c3d5487b83ce 0x85413988708f57 0xb4e16987f09193 0x17ee1ce83a10bf5) (w 0x9e417486a710e1 0xd7c23146a78282 0x233606b86a89197 0x132c3ba849510b1)) (q (w 0x1fd60b187f490b3 0xdda439c18110e5 0x794353437787d6 0x233e223846a87d7) (w 0x10c6219874f0861 0x13da3a7c51d0555 0xf0420083c109c6 0x11b644f846c89c7))) (q (q (w 0x179a44fc89f1119 0x17aa468c143026a 0x4ce468861d0266 0x138a021c043048d) (w 0xa7c27f45eb87ba 0x13fe1d385fc853f 0x197230ec3df0cc5 0x195a27fc4ff117a)) (q (w 0x231226ac4ff09aa 0xf8c2db44ff87c6 0x13540b4828e8b6f 0xe4424c843a851f) (w 0x130c04244d5898e 0x198e1ab8336810b 0x214164835b08c5 0x14ac204852b0f6e))))) (q (q (q (q (w 0xf8c45742c982d2 0xe2445742c98592 0x1ebc37d42c98592 0x18dc412805104da) (w 0x193419b85ef0c5a 0x10141ee834f051e 0xb24412c52b02d2 0x14ac45783e31016)) (q (w 0xdf419b42c982d2 0x10141a783dd104a 0x5a429582c90fb2 0xf8e1f1880a8593) (w 0x73629581cd0591 0x7343c385b7066d 0x73629581690bd6 0x13d210cc03b0431))) (q (q (w 0x1c8a164c4f108ea 0xf943924475911e 0x5ac04044f18986 0x84614182108103) (w 0xa0e248849d0721 0x19fc2e58473099d 0x174227ac5770af6 0x142c394472384a6)) (q (w 0x90c3a186bb1096 0x12fc129820301ae 0x1c940db86d48e4b 0x94c32b80d70e86) (w 0x1fc2f747258406 0xb4c0ea836706e2 0x10f432d85e1032e 0x129c223839d0c9a)))) (q (q (q (w 0x8fc0068023003e 0x1b54387865f0192 0x1c8c32c851b0b06 0x6dc35e874d0e4a) (w 0x88c0b784bf0e2e 0xb92011c20304a6 0x197c0f2827f077e 0x4b417786430a36)) (q (w 0xd1c12182af0efe 0x1b2c052884b0156 0x94c25f86bd0046 0x1c8c32c8203041a) (w 0x1fe3f986428047 0x1e8438280ab8cbe 0x8e12980230c5a 0x6ac396826705e1))) (q (q (w 0xc7c17a82f30366 0x13744314267858e 0x1fcc32f42d389be 0x1e7c0d2819685df) (w 0x8c1d285fc85e3 0x3a604380e889bf 0x1ef22f0c2510c85 0x9ec170470f87e2)) (q (w 0x2161f280848e2f 0x1022391c3c91055 0xb02392c52507ca 0x16b42b34729850a) (w 0x1a4446745ad8ac6 0xe42348c1e50b66 0x1cdc4064743897a 0xf943a147bd8406))))))))) (q (q (q (q (q (q (q (q (w 0xf761ee881a8e87 0x138a350c1690d41 0xa1c27647d98a3a 0x1d7401f826a850f) (w 0x11e201fc2030492 0x10141a7840b07be 0x1c0c164434f8a42 0x13b613f813b08f3)) (q (w 0x1c0e0f1813705d1 0x1d5e0c2840d0ead 0xa32119c1850465 0x79438b41eb83d6) (w 0xd7c1b08392851b 0x21c045811286c3 0x43e1da810e8e2f 0x24404b827510e5))) (q (q (w 0x8c435a871d0422 0x7e425085710a7e 0x25e0e384ce8123 0x71e13f813d05d1) (w 0x1ff213ac24f0dc9 0x10a43ce43b5826e 0xf94289850f046a 0x16c411a85148dcb)) (q (w 0x125441187a70e86 0x148425f880f0dca 0x118a25fc5d107ca 0x118e16a823506c2) (w 0x16c619983c90ff5 0x1442372c0a301f5 0x47c20447438eda 0x38406d800c8edb)))) (q (q (q (w 0x7fc43940db8396 0x7fe418840881c3 0x125426987470721 0xab23a3c4b90a26) (w 0xc620f5c78503d6 0x1c7a156c505106e 0x226c28c471f8996 0x19f6341867c8f0b)) (q (w 0x22321abc35b06ae 0xcd41e747fb888e 0x1fee2de87fa879f 0xe6a09fc371027d) (w 0xc9211cc49d0472 0xf943a7437180b2 0x1ff602f87728e9f 0x90a402c3171009))) (q (q (w 0x90e265820b01ba 0x1c62405c4e50511 0x138428981bd03b2 0x7401b800c837b) (w 0x1dc42fe401d810e 0x1e741c380e6901b 0x39e26183e50722 0x12a439784830421)) (q (w 0x172434085d30a7e 0x11ac0bf88a0870f 0xacc29a4825833e 0x9fc30842b38572) (w 0x139c299482b8c86 0x132626487aa9063 0x19b23d5c1350c11 0x6dc2e2486381a6))))) (q (q (q (q (w 0x7943d445c58406 0x10ec28682468f53 0x71e0f181c6848f 0xa7a0f1c16b07c5) (w 0x12fc40c429f88a2 0x100a21dc4df0cae 0x95c3b744038a3e 0x12fe1ef87d888a3)) (q (w 0x1c9203dc1a700f5 0x139430e450d82d2 0xf761c283dc8c3b 0x1f1a1abc3f106ad) (w 0x12a41084725896e 0x2600485b08423 0x19f213ac0d304e9 0x124c41845b187e2))) (q (q (w 0x13d625884f48cfb 0x62a107c6d1041d 0x73c03c418b8966 0xfd203ec08300fa) (w 0x6f20e7c3c307c2 0x66a1fac3e50a3a 0xa14349476f8fb6 0x29c44446938952)) (q (w 0x130c1f2881a8f8f 0xe441bc83188fb3 0x122c19884011046 0x215c3164319892a) (w 0x1f6e1ab840886f3 0x206e20283430811 0x1b92418c45f0e59 0x1f9431646e580be)))) (q (q (q (w 0x2146428862c8fcb 0xede08483c3076d 0x1e120c5c1890315 0x1ad2084c4e50212) (w 0x9ce252871d04e6 0x80c053809f0ef5 0x1dee06a883c8787 0x2112377c2030ddd)) (q (w 0x1b741da47858196 0xed615b84b1099e 0x1bf236ec1650dfd 0x53c3c446ff902a) (w 0x1a9626886a48f13 0x2056188806110d1 0x18721e7c331079d 0x1cb417f461d8a4a))) (q (q (w 0x10bc28c42ff8356 0x28c3fc439b8736 0x14d615a8534885f 0x1dba396c3351015) (w 0x1dbe0c085710aae 0x1de22f2c7870bc9 0x1cdc3164779850a 0x138e1ef84e28e6f)) (q (w 0x144a14dc29b0c59 0x20f6260880b89ca 0x382422c24b0b89 0x16406640e18402) (w 0x8061f7872c819b 0x196a434c03110c1 0x18e405c84b7118e 0x226e31b865703f2)))))) (q (q (q (q (q (w 0x22860fc84b5118d 0xeda413c8270019 0x5dc04843b787c2 0xdc400640918962) (w 0x3ea1b8c83b061e 0x10da1f0c6e50ee6 0x3221bc4c307de 0x1b962f481c30ef6)) (q (w 0x1b923b9c7990019 0x1b920a9c25502a6 0x924316477b84aa 0x7f60fe84888493) (w 0xcc419a83d309fd 0x13fe3d8862c8913 0x102a3d8c3a70cad 0x8f245ec4090762))) (q (q (w 0x65a01bc039006e 0x5ec3e348c59076 0x231e1df86108f8f 0x17f2462c8c50019) (w 0x11b417443ad875a 0x234e01185fc88db 0x20f246ac5270bd5 0xc542d8483d87be)) (q (w 0x9442fc45b188ba 0x19b400645f984a6 0x80c053809f0b2e 0x158613e85608cdb) (w 0x1d9a46bc8d30c6d 0x18dc25d807f04a2 0x18323b3c63710a2 0x10ec32648d98fe6)))) (q (q (q (w 0x1d9c32f8637115a 0x145409080e88877 0x9ac133842b0f7a 0xe5c01f82c7063e) (w 0x80c126875d0a46 0x3a616a8792807f 0x1992090c2c50f25 0x812133c7f30742)) (q (w 0x81631682670c72 0x17fc3f986390c0d 0xe8432b42678bf2 0x934316825304ce) (w 0x117428742678c6e 0x178431b431f87e2 0xf1418f8336872f 0x138444a81f509f6))) (q (q (w 0x99c31b84bb0a36 0xc7e22287de84cf 0x1bdc308442b84da 0xe5c0a2826709fe) (w 0x235c31b824d0c5a 0xe5e3f9865484cf 0x99c12680ab0c59 0x18b2055c63704a2)) (q (w 0x1e841cb4267871e 0x9431683ab0c82 0x1fa4055869f11ae 0x148c0f543978156) (w 0xa142f6860f02be 0x195422382c10d8a 0xeac320864f0c72 0x18dc075820502ee))))) (q (q (q (q (w 0x234c10683970156 0x57e055869f0c6e 0xd1c189850903e5 0x20ac11080a10326) (w 0x5143a9855904da 0xfc3268643087a 0x80c469802309be 0x16e201fc17d0cbe)) (q (w 0x184c44683bf0d9e 0x193c0b7829106da 0x19b434f871b0442 0x19941c784470bfe) (w 0x3a439c803f0c8a 0x57c316820302fa 0xfe31b80ab072e 0x129c2d0868108cd))) (q (q (w 0x43c08940ab888e 0x9e404a867a82bf 0x10ec01f865882fb 0x7ae24c86a8807f) (w 0x8161e283cd066d 0xfaa160c1e5119d 0xa14240434783f2 0x36a1cbc4ab088e)) (q (w 0x35400643c587e6 0x96e12d85fc8877 0x96e12d88110c01 0x144c22a84db0d21) (w 0xad422d44678a2a 0x8bc070822a8903 0x137e22e880081c3 0x119a2acc3ed0c41)))) (q (q (q (w 0x15643f3865f04f6 0x190c15b88570c5a 0xabc01f84bb0a42 0x119e12d85fd0cb2) (w 0x4c413c82df10e1 0x7940fc886a85bf 0x17b622e83368bc3 0x211a0ccc1f90331)) (q (w 0x191624e81cb014e 0x15640f282df0c21 0xcbc0de84f71176 0x12ec293837903f2) (w 0x12fc2708389007e 0x10ee21d81ca85bf 0x215c27bc7f30c59 0x12ec16f865f0a42))) (q (q (w 0xb7e2fe865908ce 0x102440d8357066d 0x96c16f864288cf 0x1dbc39288c884b7) (w 0x5dc0fc85710a7e 0x10ec06581ca85bf 0x70c3ca87728397 0x56c37580a50532)) (q (w 0xb7e25b82de8877 0x12de3b088910ebd 0x96a2acc8110c85 0x95c3824665873a) (w 0x1a462ac85fc8cf7 0x96c34f839d0c99 0x96427b46c58cae 0x1b1634885fd0d8a))))))) (q (q (q (q (q (q (w 0x70c052812b0ee5 0x18240a384f704b2 0x50409686c50bea 0x1b12052c25b0d22) (w 0x13dc3484147878a 0xc3c24c87be89ef 0xfc11484bb032a 0x16fc1e246f78d8a)) (q (w 0x13dc2fe80d104b2 0x296052812d0d8a 0x96434683f30c89 0xb921e2c6c501a2) (w 0x14640f288c7055e 0x13642df84290296 0x1a4413d825b0976 0xe4c34684950c5a))) (q (q (w 0xb9636280d107e6 0x79439f844708d9 0x1c02214c27b02a2 0x3ec04782130da2) (w 0x10a4094807700b6 0x134421684550a12 0xfc0fc80d104b6 0x1c254869104f6)) (q (w 0x1b14346849907e6 0x1dc352873080ef 0x1c31684bb05ca 0xfcc1c9868d092a) (w 0xf140a386c501a2 0x17f405286210dee 0x9ec2f0803e80ef 0xfc15b86910c5a)))) (q (q (q (w 0xb9a052c69100ee 0x19340f2836d113e 0x17f412c869f088e 0x1a4409c803f056e) (w 0x1de03b80a504b6 0xfc11481eb0329 0xfbc41b86a4814b 0x1dc32f41478a0a)) (q (w 0xcdc1e6868880ef 0x104c0a385b1088a 0xe643d084e10a36 0x12ec0fc822f08fa) (w 0xde20f5c03f08e6 0x2bc0f5822f8a36 0x1a4415b80770976 0x16842bb867f007e))) (q (q (w 0x201403141eb8af2 0x8840ac801f093a 0xa9c3c780fd01fe 0x644299406384b2) (w 0x7d439382a9052a 0xc5c40283370932 0x9b44614191886e 0x4e417385790da2)) (q (w 0x16c419b4259856e 0x96428d843703ea 0xb9c0f580630c5a 0x1a4412d82b70272) (w 0x7943108077007e 0xc740d041eb8d22 0x7941b6888d0822 0xa5628d81bc84b3))))) (q (q (q (q (w 0x154c2de82590c99 0x4e4173857b0afa 0x79401f825b056e 0x7ae0f586210d22) (w 0x9b42e0831f1119 0x79442f86fb0aae 0x96c1b6803f0d22 0x3ec31680450c9a)) (q (w 0x7ac068814b00c6 0x12ec117406380ee 0x7e41f5861083d7 0x96c03b803f03d6) (w 0x32031c0630d22 0x3c404e80a30322 0x184428d85b10f42 0x146c1bc81f90d4e))) (q (q (w 0x1dc01f84bb03ca 0x18e348825b00c6 0x18c32b86650c99 0xe6403b40638bfa) (w 0xe84031c063087a 0x148432c40778cae 0x1d4203bc80f00ee 0x141c0f981e502fe)) (q (w 0xfcc31282b7026a 0x2bc21e80630c8e 0x65424c8391014a 0x12ec187803f0452) (w 0xe2c1c78062813b 0x28c40c809c8147 0x136412b880f00ee 0x1de31684bb087a)))) (q (q (q (w 0x198204ec0b90a05 0xe3c32c40a3871e 0x29631680630716 0x28c078c3a10cb1) (w 0x2963168063014a 0x4b409d81bf0c21 0x19341d280628323 0xcbc0de419580ee)) (q (w 0x6fe1f2852111aa 0x7ae28a845f0e8d 0x4b417387fb0af9 0x794200840506ce) (w 0xf24276861083e7 0x8be1dc8337088e 0x7cc11783b3028d 0x18c25d81bf0cbe))) (q (q (w 0xf9429085b10ba2 0x14841f281eb055e 0x6fe0b088a6828f 0x6fc3c583e3066d) (w 0x51c32b41bf82c2 0x29403b81950c86 0x28c078806280ef 0x1dc40c862d00c6)) (q (w 0x9440c86588147 0x18b403b80a300c6 0x1d52012c62d0cf6 0xec419b4077888e) (w 0x138428d81f509f6 0x12ec12e84d68147 0x18c075803f0452 0x146c052c025041a)))))) (q (q (q (q (q (w 0x14a440787e0828f 0x102a0a3c14700c6 0x5ac0f18765115e 0x13fc15f88b2832b) (w 0x1b4410a808f012a 0x21ec37d855104da 0x5dc0ca85ef0f5e 0x149c32680a500a6)) (q (w 0x195c32c88d5115a 0x83431c803f03f2 0x51c03180eb004a 0x3ac114825c814b) (w 0x18c01f8025041a 0x10f429184bb09b2 0xcec2384147901e 0x51c3f041958832))) (q (q (w 0x51c20341e380c6 0x1a942e841f380c6 0x12540a384bb1032 0x36c3558393000e) (w 0x2bc059862107ce 0xe5a06dc03f00c6 0xf9c20281770772 0x4bc32186210a5a)) (q (w 0x36c076812d0276 0x177c0f986590cae 0x15a429f85a50a92 0x78c32f86930ace) (w 0x254052803f03f2 0xb2201fc02500c6 0xf943fa40db888e 0x184429685b11146)))) (q (q (q (w 0x16f41b740ed8cb2 0xb8c2be864d0bde 0xabc096864304f6 0x228c0f58405037e) (w 0x9429083e50b62 0x197c0768611028e 0xfc0f18659014a 0x193403183a50cae)) (q (w 0x22fc4514025828e 0xd8201fc521069e 0x1d3c04283570eda 0xd6c3be406387ca) (w 0x1cb4144850f0662 0x11c419e8458814b 0x4ec13b40ed88d6 0x51e012865a825f))) (q (q (w 0x14d20dfc1850e15 0x130c39641e38562 0x7ce14c862c83d7 0xd620fac2570c59) (w 0xf7c39642158666 0x100212bc0250972 0xc4401d8715004e 0x148442b402787ba)) (q (w 0x5b402b80e684b3 0x5b6254853c80af 0xb620a8c1510ff1 0xab212dc7c5092a) (w 0x18b212ec33507de 0x9543164207840e 0x1434292835684ab 0xa26151862c84ef))))) (q (q (q (q (w 0x18b20bdc17b0c59 0x91431642238446 0xa6633a862c848b 0x18b2110c2210c59) (w 0xa2c316424d849a 0xa5e14b862c8517 0x18b2112c2250c59 0x2a43164227844e)) (q (w 0x27e04f862c8153 0x18b2053c0a70c59 0x80c316424b8496 0x86e10d862c8407) (w 0x18b210ec21d0c59 0x1bac31642a3854a 0xa9e399862c854b 0x18b2148c2910c59))) (q (q (w 0x1e5431642ad8e9a 0xb963d6862c85c7 0x18b2188c7630c59 0xa4c31641b7836e) (w 0xc5e3d1862c8527 0x6a218ec5830c59 0x1d6c31641a9841a 0xcbe2c8862c863f)) (q (w 0x18b20bcc1790c59 0x1a7431643338fa6 0x6c60d8862c8677 0x18b219ec59d0c59) (w 0x17a431643598fde 0x236046862c86df 0x18b21c7c8530c59 0x70c31643979096)))) (q (q (q (w 0x4ae095862c8387 0x18b2005c20d0015 0x74c31643999082 0xbde17b862c83a7) (w 0x18b21d8c6d30c59 0x5c31643b39116 0xf163c8862c802f 0x18b2083c1070c59)) (q (w 0x1acc31643c990fe 0xf7644e862c879b 0x18b210fc21f0c59 0x222431643e38d7a) (w 0xfae228862c87cf 0x18b21f7c5c50c59 0x1bbc31640a18142 0x101e3f1862c880b))) (q (q (w 0x18b21e1c3c30c59 0x1dec31644118cda 0x10a6372862c8827 0x18b20a9c1530c59) (w 0x8343ff442d908a 0x10f63e3862c841b 0x18b221dc43b0c59 0x6443164451896e)) (q (w 0x96612c862c8323 0x25a22cc1470cb9 0x2c3cc41e783ce 0xaec15e855e8017) (w 0x1429b8547018a 0xb1c29281fe800b 0x9fc23c40c587d2 0x15e176805683ff)))))))) (q (q (q (q (q (q (q (w 0x13c43a782350d1d 0x1114440820e88db 0x10e43f88049067e 0x15e42bd85a10aa6) (w 0x116409a81e505ce 0x5dc25585210c42 0x169c2c082e8867f 0x4b40f284450fe2)) (q (w 0xf1c3c3865b0d12 0x22c4051833704da 0x5dc19f82af0dbe 0xf8c43686430956) (w 0x148412b80250e76 0xcfe27084b90636 0xadc22c81e50161 0x27416e88130322))) (q (q (w 0x226c3f2409d8c42 0x61427987ca8323 0x8940fb8459096a 0xabc3ef84550376) (w 0x1ddc3dc82930ad6 0x190c04e880907da 0x173429081911026 0x27632f84e10972)) (q (w 0x16dc1af83cb00ad 0x2140de833106ea 0x13c41f2874f00c6 0x173419f8637013a) (w 0x9429084b90cbe 0x1c10c40578bfa 0xcc403183e501ce 0x14743a7835f06ea)))) (q (q (q (w 0x1972031c4f1010a 0x13c432405780ae 0x1bf40b68578813b 0x148403f83e28323) (w 0x79405a85a880ff 0x116431086570c6e 0x8bc32140b58c86 0x10041e98331037b)) (q (w 0x1c5427480b507da 0x15c03f852104ae 0x6f4200407f8bfa 0x13a403f83e50912) (w 0x15c29082570e2a 0xfa40de407f8bfa 0x1fc096834f0812 0x95c38a80570bfa))) (q (q (w 0x13c1b2407f8a42 0x17bc31087a9030a 0x1fcc42884590c6e 0x4b40b0814f0c86) (w 0x15c2fe807f007e 0x89c1dc87ea809f 0x9b40554057867a 0x1ae202bc44700ae)) (q (w 0x22340e48353086a 0x41a03fc4470582 0x197205ac2910ed2 0xadc1734161809e) (w 0x72618f8826837b 0x7aa0fbc6b10a2d 0xf9420487150e7a 0x86616e816083d7))))) (q (q (q (q (w 0x143c218852f0886 0x21ec0a6422f85ba 0x17042dc855700ae 0x98c1178455119e) (w 0x80c31e87570cd6 0x8841e684970936 0x9fc30c84e903ca 0x9ec199816f0c0a)) (q (w 0x111c25382dd04da 0x5fc44c884880af 0x117c17f819b02f6 0x1e0c2e0866b0aae) (w 0x111c2538455119e 0x15420a6c16f0406 0x45c43783b90d9e 0x14bc10c814f0ca6))) (q (q (w 0x5bc0dc814d0a2a 0xb7424984950666 0x9ec13684e903ca 0x111c302827f0c32) (w 0x5bc199414d85ae 0x1704329855710de 0x115429788cf0432 0xb5c0a6847f0a26)) (q (w 0x13a40f282dd098a 0x536302827b04da 0xb740a6826100ad 0x536138856080af) (w 0x866187883306e1 0x117426a823b0a31 0x131c1c884950726 0x5b42e4422f861e)))) (q (q (q (w 0x254142816d899e 0xf041e387ec8477 0x8b424287c085ff 0x174c2e385710dc2) (w 0xcfe31c865a863f 0x193419f86d90bc9 0x11641fc86570746 0xfd219fc52b05ba)) (q (w 0x131c1c4834f915e 0xcfe19f865b06a7 0xa0c1c980f50445 0xd7e06b842c8507) (w 0x1f6a1b2c4910445 0x12d418f437187ca 0x225c213431f830a 0x171c18f86e1055e))) (q (q (w 0xdd612a8450863f 0x8c20afc15f022d 0x1a821e0c183017e 0xf361f2850d0686) (w 0x40a1e9c27b0de5 0xde61bc8491065e 0xf8e20383650e85 0x1c4a020c0410085)) (q (w 0x1b542884043891a 0x10b613686fc87eb 0xb2427784650841 0xa440bd83328843) (w 0x10c60bd82248667 0x100221cc4a51041 0x12e414a44518e2a 0xb4426d858e852b)))))) (q (q (q (q (q (w 0x6b4397844d03c2 0x1a4054811683c3 0x100418c866285a3 0x114218cc4950722) (w 0x11461f2851d097e 0x21403183c70bd9 0x14ac11485eb08a2 0x226c10f43c781d6)) (q (w 0x1ec432e80eb0a56 0x179210fc229078e 0x87c29585fd02d2 0x17f40e6885c843f) (w 0x85c32e43c7843e 0x116210bc3c70bfa 0x85c05983c79142 0x2bc15788028167))) (q (q (w 0x18840ab88a110d2 0x2ce29580b308b2 0x193405983af042d 0xb0c3db40b3843e) (w 0x203210bc52b07ca 0x119632683af899a 0x134a239c4e3066d 0xa7c10b44798882)) (q (w 0x2cc29588af08e6 0xa061408656842f 0x85e10f82170bfa 0x85c0e6821f10b9) (w 0x5a4245879a839b 0x197429588af0e82 0x2ce10b80b3039a 0xbdc17983110585)))) (q (q (q (w 0xa6c295816904aa 0xe9432b41cd8166 0x87c32681cd0bfa 0x17f43b8864c842f) (w 0x2cc10b83eb039a 0x11242c340b3843e 0x5620b8415002a 0x85e27c87bb09f5)) (q (w 0x1a2a10fc4a10ba9 0x17441f282350d06 0x942e884630a42 0x7e404a8438853f) (w 0xbde463865e812b 0xf420e3c1c70bdd 0x127a188c331066a 0x148c1c740898112))) (q (q (w 0x14940d88512866b 0x7c203836507ca 0x29c32c81690206 0x320d8c65704aa) (w 0x70e12a81690386 0x19621b2c4c31015 0x6c60d886570386 0xa6c19d834b0fa1)) (q (w 0xd241a283248387 0x4041f2803a864b 0x6c406a865902d2 0x10ea01dc65704aa) (w 0x1843d741b184aa 0x2321a2c03b0cde 0xf9c145800d0216 0x104c07980f7086e))))) (q (q (q (q (w 0x17c02c81530362 0x128404b816f0cde 0x195c1a280450962 0xea431a408d8076) (w 0x35c163817881e7 0xb1446240f381e6 0x18dc06b840502f2 0x234079805f00b2)) (q (w 0x23601d865704aa 0xf0c208843f064d 0x132c06b80ff014e 0x3ce32b84cd04aa) (w 0x1da07bc2970879 0x16f403bc5ef0f5e 0x59425084cf0b9e 0x3cc31b84b10732))) (q (q (w 0x32c006803b011a 0x4fa065c65701aa 0x1b2c2f788290b6a 0x231c35f839307aa) (w 0x1b7407f80a7013e 0x3cc31b84b10196 0xec32b8255054a 0x19bc01d408d811a)) (q (w 0x3dc0e5408d811a 0x22a410087b70586 0x70c0da8311066e 0x197c261851f0676) (w 0xfe432b8255011a 0xcd432e403b8076 0x88201dc03b0cae 0x19c401d408d892e)))) (q (q (q (w 0x95438240cb8766 0x32e065865d01ab 0x3ce32c83d70c41 0x1e64081801f0019) (w 0xb0c29283e281ef 0x12843d7809702de 0xe2c0e2865d012f 0xa6c32f82970076)) (q (w 0x32c0818061008a 0xde2085c25502d2 0x95408581538a5a 0x9540a9410b82d2) (w 0x5a41ba415382d2 0x1974028809682f3 0xa5c12a85ef0c9a 0x5a4065829b0cbe))) (q (q (w 0xe2c0a981c50216 0x14629281790076 0x4fc2cc868101b5 0x3cc04bc5ef118e) (w 0x9b401d86590c22 0x59414d865f03e6 0x14412a86c105ea 0x36e06582970586)) (q (w 0xf5432c80970c21 0x36c38881d10a2a 0x7cc13687370586 0xa6c32f828b052e) (w 0x196204bc0510196 0x197401d839f00a2 0x1972028c0970a46 0x25e02880eb11a6))))))) (q (q (q (q (q (q (w 0x196404b839f0075 0x36e29283c4812f 0x25c0b487370242 0x95406580510406) (w 0x5a420d80da80a3 0x111c143855a812f 0x8c415d82bd0906 0x40405786ed0456)) (q (w 0x2194022804b0a62 0x15c42ab8681021a 0x1ebc0c285d30b92 0x14941ba88290bde) (w 0x18dc0e6865f0942 0x18441cb802b012e 0x14436480a704aa 0xae0b4803b0966))) (q (q (w 0x95401585d10cb9 0xec338865c8057 0xae06a802b008b 0x22aa04bc56d0815) (w 0xdd404b87af088e 0x20a42e785bd0a4a 0x1164257833f0cbe 0xc4c02c82550076)) (q (w 0xac028865b072e 0xe7c36c4045808a 0x116401d82dd008a 0x11641c5885d0056) (w 0xac0a3802b0076 0x20c1ae80788057 0x5940d281ed00f6 0x20ec006403b80b6)))) (q (q (q (w 0x35c125831c808b 0x17f4172862080a3 0x1c5c0af405b8272 0x1b60d3828900da) (w 0x74c00b877f032d 0x3203dc24b098a 0x1ec06980c90256 0x4b409e81310bce)) (q (w 0x25e2fe824b05ca 0x214431583a30c4d 0x324311800d0e1a 0x182403d80d701a6) (w 0x92c17282290c4a 0x165c09585ee80f7 0x1ec065c1370496 0x17f4096805b012e))) (q (q (w 0xe436580f880b7 0x16c0e98017032e 0x4b42fe824b012e 0x1cc01e4017898a) (w 0x21e41f682d70252 0x80c114812f0c12 0x5c09d8135025a 0xe442186208073)) (q (w 0x196400b81350406 0x10c201cc017028a 0xcda01ec1070522 0x118401e405b9036) (w 0x2a41f6880700b6 0x7740918066807b 0x7c083835900ea 0x16e054822502f6))))) (q (q (q (q (w 0x1b5c033811106ed 0x16c148807503ba 0xccc083405b8a02 0xb74054805b05b2) (w 0x3ac1f68109007a 0x194014403d825a 0x2a441a837d0682 0x1742f7405b80e2)) (q (w 0x87402d82fd0052 0xcdc4518071022e 0x80c1268237007a 0x36400681090152) (w 0x19641f684c501be 0x3ac0a181450072 0xa616b812d002e 0x49c19781230bdd))) (q (q (w 0xa411f87b303aa 0x37c06c800d0152 0x131410183ed05ae 0x50c0a280390cb2) (w 0x4d4310812d002e 0xe9c30c4029802e 0x1824071861310a2 0x4ec01c86590052)) (q (w 0x5e00b8145026a 0xb02014c13b0c21 0x5cc17088830346 0x2ac2c086810b7a) (w 0x7942e985c90b9e 0x12bc414844704fe 0x197c2ff85f30942 0x46411480290c0a)))) (q (q (q (w 0xa600b8025030e 0x15940e083330355 0x220c452845508b6 0x79416e84470582) (w 0x1a042de84c503c2 0x12bc41485c90b9e 0xfb405080250836 0xe610182d70992)) (q (w 0x136c1dc82630169 0xf622385b30592 0xb0441284550085 0x177c2ee85570b7a) (w 0x194c2218053007a 0x17c402b8161088e 0xb7426281e50072 0x13241f680a1004a))) (q (q (w 0x197c253820305ae 0x17f40a18657030e 0x38c06c800d0052 0x80c06782d70992) (w 0x188a014c017025a 0x9409a8627074e 0xe62fe8029002e 0x1b2407480f707b9)) (q (w 0x4b410180390496 0x19dc1134039802e 0x8d416a86d50522 0x1c5c0dc8226807b) (w 0x21c10180e90522 0xc34391833680a7 0x139433e84330886 0x10e01285190086)))))) (q (q (q (q (q (w 0x1bc09985e30be9 0x10c1ef83e9066e 0xd64144829108be 0x22c01e8053046e) (w 0x80c01c80870192 0x5c262812d05ba 0x4c42fa40398052 0x1eac2f9403d8276)) (q (w 0x4b4065403d807a 0x10e0148039007a 0x3409e812b0bcd 0x10c01e812d0792) (w 0xf412588630192 0x5c10182290072 0xffc0f740398052 0x1e7c148833d05c6))) (q (q (w 0x10e034820301d2 0x43c22e84e70a31 0x1a416881131146 0x19f418a833680a7) (w 0xa4422f851909ca 0x10e021823700a6 0xe406b81350bf9 0x1b436a804280a7)) (q (w 0x3446880a90012 0x39401e80530bea 0xe406b83e501ba 0x131409682dd0052) (w 0x4d43004009802e 0x38c014c53b0c4a 0xe9c330403981ae 0xe401281450cd2)))) (q (q (q (w 0x18c201ec0170012 0xf430285ff073e 0x9411480290232 0xa60048039002e) (w 0x44c3d282cf021d 0xcf41e781b907ee 0x3a414883dd011a 0x92c06483b10d92)) (q (w 0xb74101802905ca 0xe400b8025025a 0x4e430440298012 0x4c430a40398282) (w 0x3ac17280390c62 0xe601480090452 0xe446088b70c01 0x17f2004c0090052))) (q (q (w 0x32014c6110276 0xa4405081050862 0x63c1f68125059a 0x188410182d70992) (w 0x5c09a812d0012 0x1962014c0290bfa 0xa601485fd028a 0x92c431839707dd)) (q (w 0x80c00b80090052 0x5e0dd82a68013 0x95a014c4e10f85 0x124411c40398a42) (w 0x10e2588684807b 0x802029c159085d 0x130c12e40578986 0x1761f8822e80b7))))) (q (q (q (q (w 0xf0a032c0250d99 0x130c12d40678496 0x1b626283f480d3 0xea037c1350379) (w 0xb0c1b24007800e 0x1c6260839a8077 0x5c2027c4cd009d 0x11240ca407382ea)) (q (w 0x1ee245831880eb 0x1c2043c1f908e9 0x123c29c86e7092e 0x180c408864880e3) (w 0x1ac440e408b804a 0x23615b81e510c2 0x144a04bc27b103d 0x32050c5151062))) (q (q (w 0x219a01bc8b9006e 0x56c35185bf04ea 0x65a054c0d7049e 0x82c12186c305aa) (w 0x17c02c800d1076 0xe4a02cc0d701fe 0xc3c24e8499048e 0x2d606b84c3119a)) (q (w 0x18ea065c02508f1 0x15cc32f40d384a6 0x167c3c684470c4a 0x7e425a81850062) (w 0x199c12881f50c76 0x2f404340d5804a 0x1374225858d0aba 0x9ec25484ef0592)))) (q (q (q (w 0x1ce1588072810f 0x6fa05ec4a502d9 0x8b4086818900e6 0x158c2b3867f0aaa) (w 0x1ce0c281f9096a 0x115424280330f9d 0x19fc37084270f82 0x3b2019c185096a)) (q (w 0x13b443e84dd02e6 0x129c22385b30156 0x16f42bc868103ca 0x9fc09d86fd0afa) (w 0x3660fa87048157 0x1a06dc0bb04dd 0x82c373400780d6 0x37622d846880d7))) (q (q (w 0x522035c0c900d5 0x32613f82710a96 0xb6c2d78265042d 0x15c40c281ae81bf) (w 0x3962e386e10ba6 0x18da033c06706bd 0x2ce32180b3051e 0x138413b884d01bd)) (q (w 0x47c04288af03b2 0x13c422882ff0f3a 0xb2c00340df83d6 0xcdc1c0883d0076) (w 0x9dc28683cd0396 0x20f419b400787ca 0x31419b403b89be 0xbb40db40e98c3a)))))))))) (q (q (q (q (q (w 0x1f64411849d0a26 0x7ac26183e5004e 0x3b61f985c2804f 0xe42079c66f0cb1) (w 0x145424a88230b56 0xeda07bc4c30a26 0x37a07cc4e5070a 0x19c42640df8a3a)) (q (w 0x22d442d40678986 0xf2080c1a505aa 0x8f436187cf1196 0x2154289403d8202) (w 0xc7c15780af0602 0x174c2b888610466 0x1bc429c41058986 0xd6c191410988a6))) (q (q (w 0x1c6421f83310616 0x42e28f84c30556 0xe4c24a83010065 0x1762019c4c3072a) (w 0x75c0cb410f8262 0x1060208519110a 0x44611980af0065 0x44e28e83710e9d)) (q (w 0x1c208bc49d0081 0x662038c0d7058e 0xadc0c0804301b6 0x7e42b883c10e92) (w 0x7ac00340db8962 0x11aa003c52502d2 0x47e0f288750db6 0x2406b86c70d85)))) (q (q (q (w 0x76a090c2030496 0x1bf443a812d055e 0x2dc053800c8247 0x49612580590ed6) (w 0x12c415b887701c1 0x9a4131829081c3 0x7c00d88a3044a 0x3ec24a849d062a)) (q (w 0x343d384370726 0x1e141f286c90fee 0x28616180a08037 0x1e9c3ce84950081) (w 0x39a020c3e50986 0xbc41354027804e 0x18dc24b88230492 0x130c266810b014a))) (q (q (w 0x9a073c52507ca 0x130c18780a110b2 0xcda013c52507ca 0x8640e5850505fa) (w 0x542050c30f00ba 0x5c10b40fb81a2 0x147427083170d5a 0x42e1aa8838802f)) (q (w 0x193440a843f0651 0x22342f7836706da 0x1882093c4cd03d2 0x3b6096813901da) (w 0x130c38f81170725 0x81427e411781ae 0x49c222811707e2 0x176413682af0c22))))) (w 0x16f407682eb05ce 0x133c2e985cf0b02 0x13840f2865b095a 0x76c4a501ae)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1744443222983347055652775141621764),(3,1040455223410696345),(4,100609676443681),(5,6789122480837670002741),(8,162730942308357),(10,881448370435845697386903052294),(11,1139534413132390452),(12,68726389399605),(13,571996308160019623851890753588),(14,10134659209),(16,1044949476249747589),(17,16711606425),(18,2040039),(19,571996308160204291228157804596),(20,140754468577468),(21,12953264180),(24,170980970782773),(25,15238010522208933044279),(27,57430765657760713921413252),(28,16711950555),(29,1153048513301020862),(30,619039541068640725739987460246),(31,1121520015763570845),(32,69521536631052732615508118),(33,11437526295343385714710),(34,8523364146484884848772),(36,1333122116966621191),(38,93096733982840337333674037),(39,9187491969137319805076),(40,968374536742576180),(41,707149264204210309),(43,140752925188311),(44,7933005276387560595604),(45,126458535796936),(46,127008023109833),(49,76473044606327328842629272),(50,1153058960272244942),(51,1013428125940523060),(52,968387732828446879),(53,106115154256019),(54,1153058959533727916),(55,11806208971389683359769),(56,8523395679381542592665),(57,11400551756147240394805),(58,1657520381109903408),(59,202319804211297),(61,633901168695811224612172939479),(62,515045321926098099812703469702),(63,7708226880855558838062410000449580),(64,68009752068149049088393352),(66,139104194666711),(67,4237311748512258001059706525580171659876597764),(68,75566940541931965434445973),(69,136896043286552),(70,3800466164085841895455),(72,130870832204267830588416022),(74,93091752515156500069720089),(75,11363757335096324431892),(78,10920936392637464911889),(79,84122639949876),(80,8523395679382549373081),(81,1139547609889358012),(82,633901471665230471208405549212),(83,84122639835188),(84,968380035038945433),(85,563006582632456217),(86,39715351877986009869311789911239737490),(88,31132238211059700178616342),(89,16980385856),(90,8523364146486898376857),(91,999917328266616967),(94,37783396506498337012621332),(97,169334790332466),(98,1013423728565346464),(99,87421443301508),(100,20771134706411903997629874393642631184),(101,140754200477896),(102,7416419867934277705863),(105,9187487456738981707830),(106,75263897380735723177246745),(108,16711688244),(109,1072092648307120049911698284548),(110,62642404904657049167283626586348568620),(111,1139534415212912793),(112,6491138633776287739220771719004164),(114,13909376516813083885623),(115,4665511346844741883316019891978292),(116,1013422079297904800),(118,5132019147128458893919673960112181),(120,15033098265),(121,15034024057),(123,9445768915713806368958),(124,1013430327111311517),(125,7932816108158431928453),(128,9224371937139404169366),(130,933484169064954771066145136693),(131,783720903834050612),(132,76473044520746840086487190),(133,1657368648639635521),(134,1396163716931960851),(135,36574359767707044047740957),(136,1022632172392066948352740614197),(137,1139537164663185568),(138,51509674085803495879067913687473897476),(143,911220592425481550058408648766),(144,96721998493364877894516784),(145,6490990117545601634260709129330748),(146,8191322753160126341172),(163,2039910),(166,1842040971433844782),(190,35737684910105),(197,51509674140275880401838574466934915076),(200,37782326356633688952012820),(212,1135011021691519029),(223,1333122118913024036),(227,1441231053984899101),(228,68010010358585532997468212),(229,1040453574142926980),(231,9445746396065931976861),(241,1751935993403334700),(243,4464643554367831678984),(245,1153045214095024288),(251,11843102459536431374361),(253,762606125262411078501044224006),(254,1032478869355459468289835966483),(255,4612172457769041133597),(257,12282388532),(258,139103053660317),(259,12013690932),(262,614076294640225621443714646069),(263,15384926870631891771398),(264,1387177408264028205),(266,140754468700379),(268,8523364150336397279385),(269,101716839276596),(271,37783396506483493739683869),(273,828760198978109492),(274,846774597487591476),(277,1396149973036613654),(281,11437512807084491972630),(285,309521584181342480790636961817),(288,9445746381770603094169),(290,828757449729155124),(293,101717107744820),(300,1121531562246217780),(303,1116998273120780341),(307,53332085735449),(313,762607636235218156049880293382),(320,14362935321),(321,549710364511162460422177718324),(326,1441220604597878837),(329,139100905914420),(330,139104932839644),(332,9076653869361651695668),(334,1013416031312650393),(335,1121520016703348919),(337,139100905906228),(341,9445872502903752286414),(342,1121531562715979828),(345,1751935993403244575),(351,139103322218524),(352,202318529019969),(356,1711436585126035516),(361,563017580701925422),(367,1950106471098654749),(370,100615985504308),(373,36574359997397222918848544),(375,16911966261),(379,138548934877277),(383,9335065932723656401095),(386,31133160660864922755940356),(387,33550864658584844682444804),(402,1067465825119158408),(405,1040453574143320214),(419,436884901674262557),(423,1139545960756207822),(424,12027736547755672788998),(425,139103724904663),(427,140751918473423),(432,131406069620886),(437,4612208486566060204064),(439,7416419867933874888756),(440,1153045214095073440),(451,1697925783357923373),(452,139103724904655),(457,122060220711062),(459,84122639843380),(470,10201538657),(471,10201538633),(474,4464634519132305612817),(477,309514329703916443748513726508),(480,11437512780695877181447),(483,65974389088278),(489,309520675531379683284700413984),(492,1824010081726464031),(496,60754426100887967289737362),(513,139102114029751),(524,195720318058549),(528,63145591211942288674074855209918054460),(531,1612349146650951735),(532,7933005276386017091636),(533,139104931913789),(534,175934544551968),(538,1711563579859804237),(551,77380587498732847067537556),(552,1139534415548571849),(556,983142),(562,13423018105),(563,9445746397715870965920),(566,76473044606327328842653879),(571,71633208770749810510004262),(572,1153058410315169992),(575,1126030763625996447),(576,274853519207739438184538759212),(583,7933050317332106633369),(607,16980386011),(618,8781690632659889864870),(623,1153048513301045438),(629,25233924151),(632,139103322169534),(634,1445722005000609814),(642,14698602694),(664,218254266122244),(667,222652312633348),(671,3547445),(672,8301958181607116439685),(678,3252519),(681,3449129),(682,3481897),(683,3547433),(684,16711360576),(687,222105241501740),(695,139104932905160),(696,3547447),(697,139102650900639),(698,2398355979149968146440),(704,3547457),(709,292766964685094950),(714,3383639),(715,100615582834820),(717,3514721),(719,59380540563509),(720,3416421),(721,11437373174605322534943),(726,169881459154997),(733,9445746389468392456351),(734,3481969),(741,3449209),(744,16711950520),(747,62870046267194771252543621),(749,13422764119),(764,1121498024322269208),(765,109961364119639),(782,123709756547255),(791,1121496924475875481),(799,1153060608801169580),(823,13422764129),(825,15034138745),(828,1013430876397641881),(831,3383607),(832,3416445),(835,11437373172956055117855),(836,139104932954332),(838,118211594150041),(840,16710631448),(842,139102986444957),(843,3121473),(844,141303955292224),(845,139104932823228),(852,1040449725517078678),(854,140754468831420),(855,999917328266420359),(858,11363739315200122454036),(859,3023207),(861,140754200223928),(868,86321931657268),(869,84122639171612),(876,88520954478656),(880,3383655),(881,8523409190179820527769),(883,869295345343078550),(884,1153045213624918169),(886,84122774044702),(890,1157562006854238272),(892,37783433390982034291671069),(894,175926223011872),(895,196267188125728),(897,1441187618913247249),(899,136901613223960),(900,11363716812595618291732),(903,14967038156),(906,123709689569481),(910,11363716799950899028004),(912,1396163717401862163),(913,8302034745000006516893),(914,1396163716932059143),(916,8389042205),(917,162732083421222),(922,162730271219717),(924,16711688375),(926,1040455223679312073),(930,11437373174605322436639),(933,1711436586065240109),(939,4280131070488912199716),(940,11806479192864883712025),(949,122060220588179),(951,15975411822828427010084),(954,1126023616330735799),(956,93091900341310668878880788),(960,103367511432038388318232598),(962,123709487784083),(964,9445746390018416697501),(971,16912425077),(974,123709488152726),(976,16980582584),(983,1179697),(984,14362288153),(986,1697892797807722528),(996,1139545960554700990),(998,195721459195972),(1002,1040453574143393993),(1003,139104932602039),(1006,14967037982),(1016,1603345246266908708),(1017,8389140533),(1019,8191322730618124664967),(1022,110511187443849),(1027,1153052361591603359),(1032,16711688345),(1033,864792845495762997),(1035,1013431972687224913),(1037,1153045214564819104),(1038,11806353092075787255839),(1044,206716575621238),(1045,105563586273341),(1046,226507516461172),(1047,720660062951104521),(1052,202317522141249),(1053,1040449724912705683),(1054,1153048513301143742),(1055,7416419880578728534151),(1063,6287762396230307239056984519098372),(1064,136904298651700),(1072,1396172513494884405),(1081,2140070034721686568964),(1083,1441220604597878829),(1091,1783461190794838047),(1095,1819489987813892140),(1097,233653603762224),(1105,123709890871453),(1106,202317387915312),(1111,139103322218702),(1112,1153060609338237118),(1117,9445746396615687774361),(1118,1153045214363517088),(1123,85770296369245),(1126,8523364151435908800665),(1129,16711606296),(1131,16710549528),(1132,864776898751143964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743184,get4 s2743184 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743184 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x155427e857d0859 0xbf410c872b0686 0x1c3c0228139064a 0x5fc0c987fd0fba) (w 0x20ec05a830f0656 0x11606b84e101da 0xa8c387850b0051 0x92c02881250532)) (q (w 0xeb433780d7008a 0x196431b84c30cbe 0x20a423d86f88053 0x1642e582af0d96) (w 0x484125857b0532 0xeb433780d70fe6 0x130c0f280290942 0x422014c6590c6e))) (q (q (w 0x19bc06b848f119a 0x1161638403075a 0x93c16380710079 0xf606b86e7092e) (w 0x23c32d84ad0179 0x231c02c86a9050a 0x35c127848f0c22 0xeb433780a90056)) (q (w 0x190c16380450cbe 0xa631b86590052 0x130c0428361069d 0x19c06b82ef008b) (w 0x10fa028c0290c6e 0x22bc17f80210712 0x3425f84510e2a 0x861f2876b016e)))) (q (q (q (w 0xa4028846505de 0x20a202cc4cd0c6e 0x10425682af0f6a 0x7943ce830f0cb6) (w 0x14423280210cbe 0x2410184cd0052 0xbea020c63700b2 0x1fc3e68585065a)) (q (w 0x1a042de82e70566 0x9f413885810b42 0xbac2e985c90b9e 0x240f284ad1052) (w 0xb02033c0e30c42 0x1bf422a857d0b7a 0x89411b826d09aa 0x150400e801f0446))) (q (q (w 0x174187873d066e 0x2402080670cb6 0x1e5c32f80590406 0x2dc006800f0042) (w 0x13340288465075e 0x18dc01483e50ed6 0x39c1dc823a803b 0x58c20084ad0c22)) (q (w 0x1f540f587150cb6 0x197c24a85fd08ca 0x1dd430e803d0f2e 0x7432180b30a4a) (w 0x7631b802907ca 0x196c01984a31059 0x7e00e84b10656 0x188440e82b709e9))))) (q (q (q (q (w 0x13aa010c0af01a2 0x1f7440e857b0b96 0x743378021003e 0x19641d681e50cb2) (w 0x2bc19580f2803f 0x414157865b0086 0x15c428f84c30f92 0x12c425284cf0ba6)) (q (w 0x7400f86430056 0x814061844e8043 0xa601582a102b6 0x14fc0fc876f04e5) (w 0x12c425284cf0ba6 0xfc4014861102ee 0x15c429f83c10042 0x12940fc84cf0ba6))) (q (q (w 0x147c00e84b10056 0x7c32185730c42 0x1da010c659075a 0x174282833706f6) (w 0x44432d80a1061e 0x1cd435a40298cbe 0x61405d800502ea 0x14fc2ab88610466)) (q (w 0x15c40fc84b10782 0x106417c8218800b 0x196c03b844706f6 0x19bc014870f000a) (w 0x15c42e386590716 0x173c2de85c90b42 0xac0fc821101d6 0x14fc32f801f0c86)))) (q (q (q (w 0x843cb84cf0ba6 0x3ca002c01d0962 0xac00287dd0052 0x171c00f86430cb2) (w 0x173c2de85d30ae2 0x12c40108797099e 0x1632c83ad003a 0x3c37180db0c41)) (q (w 0x1c0e5864304be 0x8a426681110cb6 0x15c42e3800507ca 0x12c425284cf0ba6) (w 0xafc08f4007803a 0x13c404a8455055e 0x1428e80b3010a 0x16f42e9853f0b02))) (q (q (w 0x12c425284cf0b9e 0x7e00385fd003a 0xc3c3ce80af0121 0x197c23281110cb6) (w 0x15c400385fd003e 0x129426785d30b8e 0x141f2801d0962 0x133c23b86ac800f)) (q (w 0x196c0728293030a 0x79422a82af03b2 0x2cc04284f106a6 0x74258865f0a3a) (w 0x184200fc007000a 0x6c05380fb038e 0x344019865b0396 0xac32183e502aa)))))) (q (q (q (q (q (w 0x14c05780e08037 0x1b2c3fb800d001e 0x17bc10f81670c22 0x6c31083b5056e) (w 0xf943c2802b0c86 0x171c2508007000a 0x20a42e985710b02 0x6e00e84b1003e)) (q (w 0x272010c1e500dd 0x196c0b585ef0f5e 0x190c292802703d6 0x1c00281190042) (w 0x20a42e985570b02 0x17f400e84b1003e 0x41a013c01b08ca 0x1c8c122833700d2))) (q (q (w 0x184407c814f0392 0xb740f2875904c2 0x141f28229099a 0x20a42e98581000e) (w 0x17f400e84b1003e 0x9c310801b08ca 0x14940ab81ea800f 0x9c31080070c86)) (q (w 0x16002801b08ca 0x92c00b40078ce6 0x184415f88ba802f 0x30427a82e68037) (w 0x4c400b8637056e 0x1ba4310801b021e 0x176c25f85fd0e2a 0x147405981e50f62)))) (q (q (q (w 0x1432b84af0cbe 0xd9c3744017800e 0x6e403845508de 0x111c16088a50901) (w 0x190c15881e5030a 0xb4c235401d8056 0x1074181841f03fa 0xc1c1818d071a)) (q (w 0x84c01a8780803f 0x7ea013c09b0a62 0x9a000c0010022 0xe32008c54d003e) (w 0xc017809b0e12 0x4008819f00aa 0x1bf4381811b023a 0x1724250827b021e))) (q (q (w 0x174c29f85570b02 0x173c2de85c70b2a 0x221c15c84af1052 0xe15985450a86) (w 0x165c415815d06dd 0x92c00482990dfa 0x174c2c082dd0006 0x18dc2fe84af1052)) (q (w 0xd3403e4003855e 0x6a433c805f03e2 0x20fc38a800d0366 0x31412782f505e6) (w 0x1874035829d01d2 0x190c36c85250056 0x1c1fc81190006 0x176c1d1801709d2))))) (q (q (q (q (w 0x143d885fd0cae 0xe1578637098a 0x902008c7f305c9 0x4600886430a4a) (w 0xe1c13e80090df9 0x1d2a00fc5d30b02 0x1494015806d09b6 0x11ac22a801f0c86)) (q (w 0x172434081ad089a 0x188200fc5cf0b7a 0x18dc00f80030022 0x12bc41487b10bfa) (w 0x1c00b80050cae 0xa3400482e68007 0x175c00880788013 0x6cc0d4834d03e2))) (q (q (w 0x2c17a82f30cf2 0x3141278715006e 0xb1c035829d01d2 0x1b64292802b0c3a) (w 0x2e27483f90c86 0x2c0f280030011 0x20a42e985810c6e 0x176c2578007002e)) (q (w 0x143d885fd0cae 0x40c02f86ec8007 0x25c12f808f041a 0x17f2004c2dd0452) (w 0x42c184400b803a 0x10d41b9401186a2 0x111c02388a508e2 0x66c0cf80130a6e)))) (q (q (q (w 0x223c2c9800b021a 0xb22005c3f903c6 0x113413e8471102e 0xfb40aa80090016) (w 0x15c426682b70c42 0x16842e9853f0aae 0x173c2de85c90d02 0x12bc00380171052)) (q (w 0x17f432b85db0746 0x2600180050f62 0x1de40008093109d 0x19e44518611050a) (w 0x196c41e84df0e2a 0x30415e82bb0466 0xabc2ed85570942 0x7e410885710a4a))) (q (q (w 0x20a42e9853f0006 0x5c0038657095e 0x17f400486430056 0x1882000c0050f62) (w 0x190c29280010036 0x173c2de82af0012 0x12bc00380171052 0x143d885fd0cae)) (q (w 0xf6c06e83d88003 0x157c2c48011071a 0x6040c28183029a 0x168c3a28483090e) (w 0x16542e985710182 0x9c42e785bd0b8e 0x5bc10382248013 0x12c37681e707c2))))))) (q (q (q (q (q (q (w 0x60443980c9001e 0x9c4136812d0942 0x17f416e882b0d92 0x8ac417819e8017) (w 0x20ac36480090016 0xa3417382e1025a 0x160425082dd10ee 0x15c439085fd0aae)) (q (w 0x2625788290ba6 0xfb4165881b0075 0x2184343865b0c42 0x190c36c85250056) (w 0x15c41fc80010012 0x1c00b88290ba6 0x195c2ed83a3095e 0xc00287b10bfa))) (q (q (w 0xd8c1a683368003 0x20c33c8409117a 0x1841bf85250102 0x7943d786430db2) (w 0x176c2fe800103be 0x195c00383f90f62 0x7e41084001800a 0x12ac37f87f08007)) (q (w 0x1f74136813902ee 0x1a2414a869b088a 0x19743f983b90cbe 0x1ec032400588b2) (w 0xe41f2840106ae 0xee432c80250a42 0x18da002c65d000a 0x1a2422287d70b3e)))) (q (q (q (w 0x141dc864308b2 0x18dc00c865e800f 0x9432d87390013 0x197400280070c86) (w 0x1e004865a800b 0x17da004c0250add 0x13643f980190bf2 0x12f400486070882)) (q (w 0x19741d580250c06 0x26004865c8017 0x110426987f30de9 0x2432a84bd004a) (w 0x2e32c865d0016 0xa7c40982ed08cd 0xf9429080f70d76 0x1974005802500b6))) (q (q (w 0x3e01186368017 0x4625e851b0195 0x15dc091827b0cbd 0x1a341f984950066) (w 0x1964046862101a2 0x9425e80110cb6 0x112008c00f0ab2 0xdc200bc11301ea)) (q (w 0x136c052806502ba 0xa342bc868109de 0x197c254864304f6 0x3dc35d82af002e) (w 0x9400883e50a42 0x2c0028811097a 0x16b402640058cba 0x146c27080250cb6))))) (q (q (q (q (w 0x1ce4321400b8c6e 0x1a00bc00b0023 0x1e0088017004a 0x1e8403180d51025) (w 0x1e841774011804a 0x5e00382dd1026 0xfc445882350725 0x12432d401b8616)) (q (w 0x15ec0bb820f0aa6 0x51401286fd0af2 0xcdc051833904da 0x1e8402b801b0556) (w 0xc6c25e80250a36 0x1c1778007002e 0x6e29086ba802f 0x6c33380190c75))) (q (q (w 0x9400888130cbe 0x1e8423686588023 0xb7400b8011004a 0x17f400382ef000e) (w 0x1caa003c65d000a 0x3441f980330a9e 0x18a2008c147030a 0x1fcc2cf858b0856)) (q (w 0x7e40c2808d0022 0x642008c00f028e 0x442ac401784f6 0x162c215865e8023) (w 0x6140fc87f30b3e 0x37c0694019828e 0x643f9865f0f42 0x1400385590022)))) (q (q (q (w 0x1a5c04340058cba 0x83a003c27b05d2 0x1d439581a1005a 0x15f42d085530b7a) (w 0x9e437e85790af6 0x460bb81e50282 0x17ec32783ab0bfd 0x6e00286568033)) (q (w 0x2b423f401d873a 0x125c104820b0202 0x7e31782d7019e 0x24c04c867f0315) (w 0x1bf400b83d30aee 0x19040a0836b030a 0x12cc0fc80191022 0x193c32e80250ca2))) (q (q (w 0xefc14284a9000a 0x7400486550c1e 0x6600280188047 0xf541eb801f0c3d) (w 0x108200fc253004a 0x13bc1fe84dd060a 0x15fc37086810b36 0x26422585770af2)) (q (w 0x5c0ff86fd0126 0x20443208141003e 0xefc01186350032 0x183c25984a9050a) (w 0x74328864f0caa 0x2432e8025000a 0x204432540098cb2 0x540ce40178c0e)))))) (q (q (q (q (q (w 0x43439285a70aaa 0x5dc01882df0ace 0x614255840d009a 0x22c34c801709c2) (w 0x19741a381f90636 0x20440088632802b 0x19741d080150bee 0x5600d80090636)) (q (w 0x442fc87a1002d 0x5418d865d0742 0x26394801b0012 0x6142cf842b0b15) (w 0x183401286170c36 0x7e432e85f31022 0x19742f9881111b2 0x94c3d0861a8023))) (q (q (w 0x2044008860b11b2 0x184c32e83a10be6 0x2632c8009000a 0x2600480b30cbd) (w 0x196c0fc81850b15 0x9e432e80250c6e 0x5f446940118012 0x1ca4004865d0022)) (q (w 0x100c00540098c22 0x197c3218695040a 0x224a005c65d0012 0x1bf431f857d08aa) (w 0x1a2413682a9088a 0x4628d81e50d36 0x5600280f10cad 0x1cc270851b0099)))) (q (q (q (w 0x196c00a85fd001e 0x197432b80250cbe 0x42005c00b000a 0x3e38a840b025a) (w 0xf1a008c0050501 0x85400740178172 0x2cc00880170c6e 0x241e580050cae)) (q (w 0x2c32e865f0a4e 0x12e401f80ca801f 0x149c00785fd02ba 0x2432e800b0cbe) (w 0x15c439281148017 0xeea007c0870bbe 0x1c15882b5077a 0xfec007400787a6))) (q (q (w 0x25c38e8175000e 0x7e40c280730006 0x12cc0f2827b0952 0x197400a86908007) (w 0x20e435b8426800f 0xc1b484570606 0x9432d88d30c6e 0x1432b800b0cba)) (q (w 0xe00380150cb2 0x58c1d2803f0c99 0x1432b86910c86 0xe00180090cba) (w 0x400187f30015 0x109418384228007 0x8b40df84850026 0x2ec33f86e10aa6))))) (q (q (q (q (w 0x15d42bb857b017e 0x4e415b881d0162 0x160c284b503ca 0x86a003c003013d) (w 0xc38340098006 0x3e00182ac8017 0xdba008c00304cd 0xc42840138006)) (q (w 0x5e0018428802b 0x96200cc003072d 0xc141401b8006 0xe00180d8803b) (w 0x3f200dc4b90035 0x4c063800d000e 0x16ec19b4007819a 0x1972006c14f039e))) (q (q (w 0x7dc01040138002 0x363c4800c803f 0xe4a010c14b000d 0x2c200ec01d01de) (w 0x42011c2b70182 0x6c2fe4027874a 0x148423c401b8026 0x8a014c0250972)) (q (w 0x3c400840238272 0x6419080fe8023 0x1884357801d01a2 0x195c00287dd002e) (w 0x196425c800f0c9a 0x1164223875702de 0x1e8432f84a70002 0x235c0f285fd0016)))) (q (q (q (w 0x4b40ff40058026 0x84003861105ee 0x111c00280230c42 0x2c46b87a10cbe) (w 0x116432686590bfa 0x6c0f280130002 0x1e32c8011000b 0x103c03184e10111)) (q (w 0x184400686208017 0x2c32f80ab003e 0x2438a8637030a 0x13c01c85d1002a) (w 0x9425c80070a42 0x4c00084590c9a 0x616e800501d6 0x12e4013800f0bf9))) (q (w 0x4c01284410cb2 0xa2002c0010636 0x4c00280010636 0x4c00186428003) (w 0x2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h20 h28 h42 h44 h52 h56 h63 h64 h106 h108 h114 h122 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u50 := (R (R (R Z4116 u42 42) u106 106) u114 114)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2743184 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1251 57),(R Z2482 u108 108),Z3931⟩,⟨Z404,Z1517,(R u57 Z2923 57),Z404⟩,⟨(R Z616 u108 108),Z1765,(R u127 Z3239 127),(R Z616 u108 108)⟩,⟨(R u20 Z941 20),(R Z2060 u120 120),Z3619,(R u20 Z941 20)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1337 u122 122),(R Z2615 u52 52),(R (R Z3970 u42 42) u106 106)⟩,⟨Z491,Z1542,(R u57 Z2947 57),Z491⟩,⟨Z757,Z1854,(R u127 Z3296 127),Z757⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R u44 Z2230 44),Z3776,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z129 65),Z1390,(R (R (R Z2696 u84 84) u114 114) u120 120),Z4067⟩,⟨Z531,Z1580,(R u127 (R u121 Z3036 121) 127),Z531⟩,⟨Z793,(R u101 Z1932 101),Z3341,Z793⟩,⟨Z1129,Z2358,Z3832,Z1129⟩⟩,⟨⟨Z185,(R Z1445 u84 84),(R u127 Z2852 127),Z4124⟩,⟨Z556,(R (R Z1628 u28 28) u64 64),(R u127 (R u121 Z3132 121) 127),Z556⟩,⟨Z818,(R u101 Z1998 101),Z3525,Z818⟩,⟨(R u56 Z1197 56),Z2412,Z3881,(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z1274 121),(R Z2486 u108 108),Z3940⟩,⟨(R u65 Z441 65),Z1525,(R u57 Z2929 57),(R u65 Z441 65)⟩,⟨Z648,(R Z1788 u33 33),(R u127 Z3246 127),Z648⟩,⟨Z954,(R (R Z2112 u97 97) u106 106),Z3651,Z954⟩⟩,⟨⟨Z87,Z1341,Z2626,Z3979⟩,⟨Z502,Z1546,(R u57 Z2953 57),Z502⟩,⟨Z775,(R Z1869 u108 108),Z3303,Z775⟩,⟨(R u85 Z1066 85),(R u44 Z2240 44),Z3784,(R u85 Z1066 85)⟩⟩,⟨⟨(R u20 Z149 20),Z1421,(R u56 (R u50 Z2765 50) 56),Z4072⟩,⟨Z541,(R u127 Z1588 127),(R u121 Z3040 121),Z541⟩,⟨Z799,(R u101 Z1937 101),Z3437,Z799⟩,⟨(R u21 Z1144 21),Z2370,Z3859,(R u21 Z1144 21)⟩⟩,⟨⟨Z284,(R u85 Z1481 85),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4138⟩,⟨Z560,(R (R Z1632 u28 28) u64 64),Z3158,Z560⟩,⟨Z822,(R u56 Z2019 56),Z3569,Z822⟩,⟨(R u56 Z1202 56),(R u127 Z2416 127),Z3902,(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1310 u28 28),(R u50 Z2560 50),(R (R Z3950 u42 42) u106 106)⟩,⟨Z462,Z1532,(R u121 Z2938 121),Z462⟩,⟨Z707,Z1800,(R u127 Z3259 127),Z707⟩,⟨Z981,(R Z2217 u108 108),Z3670,Z981⟩⟩,⟨⟨(R u1 Z102 1),(R Z1365 u28 28),Z2641,Z4041⟩,⟨Z515,Z1554,(R u57 Z3003 57),Z515⟩,⟨Z780,(R u101 Z1889 101),Z3321,Z780⟩,⟨(R u85 Z1103 85),(R u101 Z2304 101),Z3792,(R u85 Z1103 85)⟩⟩,⟨⟨(R u20 Z160 20),Z1427,Z2799,Z4107⟩,⟨Z545,(R u127 Z1595 127),Z3096,Z545⟩,⟨Z808,(R u37 Z1959 37),Z3509,Z808⟩,⟨(R u85 Z1159 85),(R Z2377 u106 106),Z3863,(R u85 Z1159 85)⟩⟩,⟨⟨Z291,Z1504,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z291⟩,⟨Z594,Z1647,(R Z3182 u64 64),Z594⟩,⟨(R u20 Z894 20),(R u56 Z2031 56),Z3579,(R u20 Z894 20)⟩,⟨(R (R Z1231 u84 84) u120 120),(R u127 Z2425 127),Z3915,(R (R Z1231 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1315,(R (R u50 Z2567 50) u52 52),Z3958⟩,⟨Z476,Z1538,(R u121 Z2942 121),Z476⟩,⟨Z724,(R Z1814 u97 97),(R u127 Z3263 127),Z724⟩,⟨(R u20 Z990 20),(R Z2221 u108 108),Z3759,(R u20 Z990 20)⟩⟩,⟨⟨(R u65 Z117 65),Z1381,Z2645,Z4055⟩,⟨Z522,Z1561,(R u127 (R u121 Z3026 121) 127),Z522⟩,⟨Z787,Z1905,Z3327,Z787⟩,⟨(R u85 Z1108 85),Z2329,Z3827,(R u85 Z1108 85)⟩⟩,⟨⟨Z176,Z1436,(R u56 Z2813 56),(R (R Z4115 u42 42) u106 106)⟩,⟨Z550,(R u127 Z1599 127),(R (R Z3102 u108 108) u122 122),Z550⟩,⟨Z814,(R u101 Z1986 101),Z3517,Z814⟩,⟨(R u85 Z1170 85),Z2395,Z3875,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1512,(R u57 Z2918 57),(R Z352 u69 69)⟩,⟨Z612,Z1712,(R Z3206 u122 122),Z612⟩,⟨(R u50 (R u20 Z899 20) 50),Z2048,Z3615,(R u50 (R u20 Z899 20) 50)⟩,⟨(R u57 Z1239 57),Z2435,Z3925,(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z1265 121),(R Z2483 u108 108),Z3933⟩,⟨Z405,Z1518,(R u57 Z2925 57),Z405⟩,⟨(R Z617 u108 108),Z1782,(R u127 Z3240 127),(R Z617 u108 108)⟩,⟨(R u20 Z944 20),(R u57 Z2080 57),Z3620,(R u20 Z944 20)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1338 u122 122),(R Z2616 u52 52),Z3971⟩,⟨Z496,Z1543,(R u57 (R u50 Z2948 50) 57),Z496⟩,⟨Z761,(R Z1865 u108 108),(R u127 Z3297 127),Z761⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u44 Z2231 44),Z3778,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z130 65),Z1391,(R (R (R Z2699 u84 84) u114 114) u120 120),(R (R Z4068 u42 42) u106 106)⟩,⟨Z532,(R u127 Z1583 127),(R u127 (R u121 Z3037 121) 127),Z532⟩,⟨Z794,(R u101 Z1933 101),Z3351,Z794⟩,⟨(R u21 Z1130 21),Z2359,Z3835,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z190 u84 84),(R u21 Z1449 21),(R (R Z2855 u117 117) u120 120),Z4130⟩,⟨Z557,(R (R Z1629 u28 28) u64 64),(R u121 Z3137 121),Z557⟩,⟨Z819,(R u101 Z1999 101),Z3563,Z819⟩,⟨(R u20 Z1199 20),Z2413,Z3895,(R u20 Z1199 20)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1277 121),(R Z2487 u108 108),Z3945⟩,⟨(R u65 Z443 65),Z1527,(R u121 Z2935 121),(R u65 Z443 65)⟩,⟨(R Z668 u69 69),Z1796,(R u127 Z3247 127),(R Z668 u69 69)⟩,⟨Z956,Z2170,Z3661,Z956⟩⟩,⟨⟨Z88,(R Z1362 u28 28),Z2627,Z4038⟩,⟨(R Z507 u106 106),Z1550,(R u57 (R u50 Z2955 50) 57),(R Z507 u106 106)⟩,⟨Z776,(R Z1870 u108 108),Z3306,Z776⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u44 Z2241 44),Z3786,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u20 Z153 20),Z1423,(R u56 Z2767 56),Z4077⟩,⟨Z542,(R u127 Z1589 127),(R u121 Z3041 121),Z542⟩,⟨Z804,(R u101 Z1939 101),Z3473,Z804⟩,⟨(R u85 Z1156 85),Z2371,Z3860,(R u85 Z1156 85)⟩⟩,⟨⟨Z285,Z1496,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4151⟩,⟨Z565,Z1634,(R Z3179 u64 64),Z565⟩,⟨Z823,(R u56 Z2025 56),Z3570,Z823⟩,⟨Z1216,Z2417,Z3903,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1311 u28 28),(R (R u50 Z2562 50) u52 52),Z3951⟩,⟨Z465,Z1533,(R u121 Z2939 121),Z465⟩,⟨Z718,Z1801,(R u127 Z3260 127),Z718⟩,⟨Z982,(R Z2218 u108 108),Z3689,Z982⟩⟩,⟨⟨(R u1 Z103 1),(R Z1366 u28 28),Z2642,Z4050⟩,⟨Z518,Z1556,(R u57 Z3013 57),Z518⟩,⟨Z782,(R u101 Z1891 101),Z3322,Z782⟩,⟨(R u85 Z1104 85),(R u101 Z2310 101),Z3823,(R u85 Z1104 85)⟩⟩,⟨⟨(R u20 Z161 20),Z1430,(R (R (R Z2802 u114 114) u117 117) u120 120),Z4111⟩,⟨Z546,Z1596,(R (R Z3099 u108 108) u122 122),Z546⟩,⟨Z809,(R u37 Z1961 37),Z3510,Z809⟩,⟨(R u85 Z1166 85),(R Z2380 u106 106),Z3864,(R u85 Z1166 85)⟩⟩,⟨⟨Z334,Z1506,(R u57 Z2914 57),Z334⟩,⟨Z596,Z1655,Z3183,Z596⟩,⟨(R u50 (R u20 Z896 20) 50),Z2033,Z3602,(R u50 (R u20 Z896 20) 50)⟩,⟨(R (R Z1233 u84 84) u120 120),(R u127 Z2427 127),Z3918,(R (R Z1233 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1317,Z2594,Z3959⟩,⟨(R Z481 u42 42),Z1539,(R u121 Z2943 121),(R Z481 u42 42)⟩,⟨Z730,Z1818,(R u127 Z3291 127),Z730⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),Z2222,Z3762,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z118 65),Z1384,Z2646,Z4056⟩,⟨Z524,Z1565,(R u121 Z3027 121),Z524⟩,⟨Z789,(R u37 Z1906 37),Z3328,Z789⟩,⟨(R u85 Z1109 85),Z2332,Z3828,(R u85 Z1109 85)⟩⟩,⟨⟨Z178,Z1439,(R (R Z2832 u53 53) u63 63),(R (R Z4117 u42 42) u106 106)⟩,⟨Z551,Z1600,Z3105,Z551⟩,⟨Z815,(R u101 Z1987 101),Z3521,Z815⟩,⟨(R u85 Z1171 85),Z2400,Z3876,(R u85 Z1171 85)⟩⟩,⟨⟨Z400,Z1513,(R u57 Z2919 57),Z400⟩,⟨(R Z613 u108 108),(R (R Z1734 u33 33) u42 42),(R Z3207 u122 122),(R Z613 u108 108)⟩,⟨Z926,Z2050,Z3616,Z926⟩,⟨(R u57 Z1242 57),(R u44 Z2448 44),Z3928,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u121 Z1268 121),(R Z2484 u108 108),Z3937⟩,⟨(R u1 Z408 1),Z1519,(R u57 Z2927 57),(R u1 Z408 1)⟩,⟨Z645,Z1785,(R u127 Z3241 127),Z645⟩,⟨(R u20 Z945 20),(R u121 Z2102 121),Z3632,(R u20 Z945 20)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1339 u122 122),(R Z2618 u52 52),Z3972⟩,⟨Z497,Z1544,(R u57 Z2950 57),Z497⟩,⟨Z773,(R Z1866 u108 108),(R u127 Z3300 127),Z773⟩,⟨(R u85 Z1060 85),(R u44 Z2232 44),Z3780,(R u85 Z1060 85)⟩⟩,⟨⟨Z141,Z1392,Z2753,Z4069⟩,⟨Z534,Z1584,(R u127 (R u121 Z3038 121) 127),Z534⟩,⟨Z796,(R u101 Z1934 101),Z3412,Z796⟩,⟨(R u21 Z1131 21),Z2365,Z3854,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z192 u84 84),(R u85 Z1475 85),(R u56 Z2862 56),Z4131⟩,⟨Z558,(R Z1630 u64 64),(R u127 (R u121 Z3143 121) 127),Z558⟩,⟨Z820,(R u101 Z2000 101),Z3564,Z820⟩,⟨(R u56 (R u20 Z1200 20) 56),(R u127 Z2414 127),Z3896,(R u56 (R u20 Z1200 20) 56)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1288,(R u57 (R u50 Z2490 50) 57),Z3946⟩,⟨Z455,Z1529,(R u121 Z2936 121),Z455⟩,⟨(R Z669 u69 69),Z1797,(R u127 Z3257 127),(R Z669 u69 69)⟩,⟨(R Z962 u17 17),Z2196,Z3665,(R Z962 u17 17)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1363 u28 28),Z2630,(R (R Z4039 u42 42) u106 106)⟩,⟨(R Z510 u106 106),Z1551,(R u57 Z3001 57),(R Z510 u106 106)⟩,⟨Z777,(R u37 Z1875 37),Z3309,Z777⟩,⟨Z1076,(R u44 Z2242 44),Z3787,Z1076⟩⟩,⟨⟨(R u20 Z155 20),Z1424,(R u56 Z2768 56),(R (R Z4103 u42 42) u106 106)⟩,⟨Z543,Z1591,Z3052,Z543⟩,⟨Z805,(R u101 Z1940 101),Z3501,Z805⟩,⟨(R u85 Z1157 85),Z2375,Z3861,(R u85 Z1157 85)⟩⟩,⟨⟨Z287,Z1500,(R (R u56 Z2883 56) u64 64),Z4152⟩,⟨(R Z586 u28 28),Z1638,(R Z3180 u64 64),(R Z586 u28 28)⟩,⟨Z824,(R u56 Z2028 56),Z3572,Z824⟩,⟨Z1222,(R u127 Z2418 127),Z3906,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1312 u28 28),(R (R u50 Z2563 50) u52 52),Z3952⟩,⟨Z471,Z1536,(R u121 Z2940 121),Z471⟩,⟨Z719,Z1808,(R u127 Z3261 127),Z719⟩,⟨(R (R Z983 u81 81) u84 84),(R Z2219 u108 108),Z3716,(R (R Z983 u81 81) u84 84)⟩⟩,⟨⟨(R u1 Z104 1),Z1373,Z2643,Z4053⟩,⟨Z519,Z1558,(R u57 Z3014 57),Z519⟩,⟨Z783,(R u101 Z1895 101),Z3323,Z783⟩,⟨(R u85 Z1106 85),(R u101 Z2311 101),Z3825,(R u85 Z1106 85)⟩⟩,⟨⟨Z163,Z1432,Z2806,Z4112⟩,⟨Z547,(R u127 Z1597 127),(R Z3100 u122 122),Z547⟩,⟨Z810,(R u37 Z1970 37),Z3512,Z810⟩,⟨(R u85 Z1167 85),Z2382,Z3866,(R u85 Z1167 85)⟩⟩,⟨⟨Z346,Z1507,(R u57 Z2915 57),Z346⟩,⟨Z597,Z1657,(R Z3184 u64 64),Z597⟩,⟨(R u20 Z897 20),Z2042,Z3610,(R u20 Z897 20)⟩,⟨(R (R Z1234 u84 84) u120 120),(R u127 Z2428 127),Z3919,(R (R Z1234 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1325,Z2610,Z3966⟩,⟨Z486,Z1540,(R u121 Z2944 121),Z486⟩,⟨Z734,(R u44 Z1833 44),(R u127 Z3293 127),Z734⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u44 Z2228 44),Z3763,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z126 65),Z1388,Z2681,Z4062⟩,⟨Z528,Z1570,(R u121 Z3028 121),Z528⟩,⟨Z791,(R u37 Z1907 37),Z3331,Z791⟩,⟨(R u85 Z1111 85),Z2343,Z3829,(R u85 Z1111 85)⟩⟩,⟨⟨Z180,(R Z1441 u84 84),(R u127 Z2849 127),(R (R Z4121 u42 42) u106 106)⟩,⟨Z554,Z1606,(R u57 Z3111 57),Z554⟩,⟨Z816,(R u101 Z1988 101),Z3522,Z816⟩,⟨Z1180,Z2409,Z3877,Z1180⟩⟩,⟨⟨Z401,Z1515,(R u57 Z2920 57),Z401⟩,⟨(R Z614 u108 108),Z1751,(R Z3209 u122 122),(R Z614 u108 108)⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),Z2052,Z3617,(R (R (R Z932 u81 81) u84 84) u114 114)⟩,⟨(R u57 Z1245 57),(R Z2459 u64 64),(R (R Z3929 u42 42) u106 106),(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1271 121),Z2485,Z3938⟩,⟨(R u65 Z434 65),Z1520,(R u57 Z2928 57),(R u65 Z434 65)⟩,⟨Z647,(R Z1787 u33 33),(R u127 Z3245 127),Z647⟩,⟨(R u20 Z946 20),(R u121 Z2106 121),Z3641,(R u20 Z946 20)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1340 u122 122),(R Z2619 u52 52),Z3978⟩,⟨Z499,Z1545,(R u57 (R u50 Z2951 50) 57),Z499⟩,⟨Z774,(R Z1868 u108 108),Z3302,Z774⟩,⟨(R u85 Z1062 85),(R u44 Z2233 44),Z3783,(R u85 Z1062 85)⟩⟩,⟨⟨(R u20 Z147 20),Z1393,(R u56 (R u50 Z2764 50) 56),Z4070⟩,⟨Z539,(R u127 Z1586 127),(R u121 Z3039 121),Z539⟩,⟨Z797,(R u101 Z1936 101),Z3427,Z797⟩,⟨(R u21 Z1133 21),Z2369,Z3858,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z193 u84 84),(R u85 Z1478 85),(R u56 Z2863 56),Z4134⟩,⟨Z559,(R (R Z1631 u28 28) u64 64),(R u127 (R u121 Z3144 121) 127),Z559⟩,⟨Z821,Z2011,Z3568,Z821⟩,⟨(R u56 (R u20 Z1201 20) 56),Z2415,Z3897,(R u56 (R u20 Z1201 20) 56)⟩⟩⟩,⟨⟨⟨Z35,(R Z1309 u28 28),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3949⟩,⟨Z459,Z1530,(R u121 Z2937 121),Z459⟩,⟨(R Z670 u69 69),Z1799,(R u127 Z3258 127),(R Z670 u69 69)⟩,⟨Z980,Z2211,Z3668,Z980⟩⟩,⟨⟨(R u1 Z92 1),(R Z1364 u28 28),Z2639,Z4040⟩,⟨Z512,Z1553,(R u57 Z3002 57),Z512⟩,⟨Z778,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3316 u120 120),Z778⟩,⟨(R u21 Z1078 21),(R u44 Z2243 44),Z3789,(R u21 Z1078 21)⟩⟩,⟨⟨(R u20 Z158 20),Z1426,(R u50 Z2770 50),Z4104⟩,⟨Z544,(R u127 Z1592 127),(R (R (R Z3074 u28 28) u52 52) u64 64),Z544⟩,⟨Z807,(R u101 Z1941 101),Z3508,Z807⟩,⟨(R u85 Z1158 85),(R Z2376 u106 106),Z3862,(R u85 Z1158 85)⟩⟩,⟨⟨Z288,Z1501,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z288⟩,⟨Z592,Z1642,(R Z3181 u64 64),Z592⟩,⟨Z883,(R u56 Z2030 56),Z3577,Z883⟩,⟨(R (R Z1230 u84 84) u120 120),(R u127 Z2420 127),(R (R Z3907 u42 42) u106 106),(R (R Z1230 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1314 u28 28),(R (R u50 Z2565 50) u52 52),Z3954⟩,⟨Z473,Z1537,(R u121 Z2941 121),Z473⟩,⟨Z723,Z1811,(R u127 Z3262 127),Z723⟩,⟨(R (R Z985 u81 81) u84 84),(R Z2220 u108 108),Z3756,(R (R Z985 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z116 65),Z1375,Z2644,(R (R Z4054 u42 42) u106 106)⟩,⟨Z520,Z1559,(R u57 Z3015 57),Z520⟩,⟨Z785,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3325,Z785⟩,⟨(R u85 Z1107 85),Z2325,Z3826,(R u85 Z1107 85)⟩⟩,⟨⟨Z174,Z1433,(R u56 Z2812 56),(R (R Z4114 u42 42) u106 106)⟩,⟨Z548,(R u127 Z1598 127),(R (R Z3101 u108 108) u122 122),Z548⟩,⟨Z813,(R u101 Z1985 101),Z3515,Z813⟩,⟨(R u85 Z1168 85),Z2389,Z3874,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1511,(R u57 Z2916 57),(R Z349 u69 69)⟩,⟨Z602,Z1658,(R Z3205 u122 122),Z602⟩,⟨(R u50 (R u20 Z898 20) 50),Z2046,Z3614,(R u50 (R u20 Z898 20) 50)⟩,⟨Z1235,Z2430,Z3924,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1336 u122 122),Z2613,Z3969⟩,⟨Z488,Z1541,(R (R u121 Z2945 121) u122 122),Z488⟩,⟨Z756,Z1850,(R u127 Z3294 127),Z756⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u44 Z2229 44),Z3775,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z128 65),Z1389,(R (R (R Z2695 u84 84) u114 114) u120 120),Z4063⟩,⟨Z529,(R Z1579 u63 63),(R u121 Z3029 121),Z529⟩,⟨Z792,(R u37 Z1911 37),Z3339,Z792⟩,⟨(R u85 Z1112 85),Z2345,Z3830,(R u85 Z1112 85)⟩⟩,⟨⟨Z182,(R Z1442 u84 84),(R u127 Z2850 127),(R (R Z4122 u42 42) u106 106)⟩,⟨Z555,(R Z1627 u28 28),(R u57 Z3112 57),Z555⟩,⟨Z817,(R u101 Z1996 101),Z3524,Z817⟩,⟨Z1182,(R u127 Z2411 127),Z3879,Z1182⟩⟩,⟨⟨Z402,Z1516,(R u57 Z2922 57),Z402⟩,⟨(R Z615 u108 108),(R (R (R Z1763 u97 97) u106 106) u114 114),(R Z3210 u122 122),(R Z615 u108 108)⟩,⟨Z936,Z2055,Z3618,Z936⟩,⟨(R u57 Z1248 57),Z2475,Z3930,(R u57 Z1248 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
