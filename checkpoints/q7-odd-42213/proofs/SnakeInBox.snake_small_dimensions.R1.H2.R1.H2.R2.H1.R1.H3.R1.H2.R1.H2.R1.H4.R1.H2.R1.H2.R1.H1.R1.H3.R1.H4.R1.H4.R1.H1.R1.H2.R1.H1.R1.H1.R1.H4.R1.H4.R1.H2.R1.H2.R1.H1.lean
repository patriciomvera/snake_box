import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125359358771296) (lf 57349) (lf 57349)) (lf 1433647) (lf 46734747664404) (lf 16577650871)) (node (lf 9887797121270329483268) (lf 1482921) (lf 139103053717709) (lf 3211529)) (node (lf 14429905047) (lf 1614019) (lf 8707908163813707907236) (lf 3252619)) (node (lf 125905424130181) (lf 6241755205) (lf 69826438291535) (lf 116560312827956))) (node (node (node (lf 2483101701) (lf 17046683755) (lf 2483101701) (lf 2483101701)) (lf 26941189333009) (lf 531472590289027094) (lf 68727731888189)) (node (lf 7674638247921714299016) (lf 8389107771) (lf 123710025195735) (lf 3326247)) (node (lf 4093911061) (lf 125908377182341) (lf 9076870068535266164902) (lf 15771762704)) (node (lf 96218610196615) (lf 6376005711) (lf 60480388137008) (lf 126456051843126))) (node (node (lf 1105927) (lf 3959873587) (lf 14967087323) (lf 69827243663455)) (node (lf 7748434236364146507923) (lf 69823216672815) (lf 9371954918371161194702) (lf 3178821)) (node (lf 1318945) (lf 8486466157489704943750) (lf 15638241449) (lf 14362001443)) (node (lf 15637749927) (lf 16040714383) (lf 2007251) (lf 14227767363))) (node (node (lf 7305658333200028598407) (lf 34638307680279) (lf 53332555767885) (lf 141304359002305)) (node (lf 954862087049461892) (lf 17114325167) (lf 1153045214430625952) (lf 3293521)) (node (lf 811043) (lf 876635) (lf 8389500973) (lf 12886278184)) (node (lf 1417261) (lf 1728595) (lf 16443416757) (lf 17047249022)))) (node (node (node (node (lf 1106053) (lf 138553498501216) (lf 1106053) (lf 1106053)) (lf 4228243495) (lf 1098999269653364932) (lf 8389615675)) (node (lf 113809185431687) (lf 4228358203) (lf 1135030266232520908) (lf 3211543)) (node (lf 1319061) (lf 1613893) (lf 1892455) (lf 3342715)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 140203773452463) (lf 126455917625396))) (node (node (lf 4630814725) (lf 3288703017) (lf 1108007568553951430) (lf 68727664771132)) (node (lf 1204243) (lf 8389107757) (lf 140202833862871) (lf 3260715)) (node (lf 6241296397) (lf 56630687883271) (lf 7047274597) (lf 11275624488)) (node (lf 127005875364007) (lf 5302181903) (lf 974931) (lf 139650191573046))) (node (node (lf 2617434119) (lf 12148170899) (lf 16846151899) (lf 572024230805094494)) (node (lf 46732801122323) (lf 140200686117051) (lf 53332689952801) (lf 3162439)) (node (lf 1843361) (lf 14027382921) (lf 909419) (lf 15302156388)) (node (lf 483373) (lf 6510223437) (lf 2023603) (lf 15033172035))) (node (node (lf 92918464454791) (lf 531458844581576742) (lf 6510321741) (lf 141304157438144)) (node (lf 1252030384766599174) (lf 12953559217) (lf 15504023779) (lf 3342687)) (node (lf 1859747) (lf 1794253) (lf 110016824868412175078228012) (lf 117659019165736)) (node (lf 4094009381) (lf 6107619411) (lf 974903) (lf 126458065109076)))) (node (node (node (node (lf 1204359) (lf 138553766936676) (lf 1204359) (lf 1204359)) (lf 12819226791) (lf 9003002017000365523092) (lf 114248139091603012690067514)) (node (lf 11745222791) (lf 8254906427) (lf 69825498701915) (lf 3277083)) (node (lf 1270064576834265106) (lf 11953940561512599404548) (lf 4353927054535982596134) (lf 100065222246416)) (node (lf 56628003282983) (lf 15906480325) (lf 1076488969238724782) (lf 139650057355316))) (node (node (lf 13221568645) (lf 97318390276241) (lf 1108007568553853078) (lf 139104127525053)) (node (lf 3025491222364862709779) (lf 106115557138605) (lf 17114603743) (lf 3326257)) (node (lf 10805797015) (lf 15503843527) (lf 7047274537) (lf 12215148598)) (node (lf 8486285992611741450374) (lf 14966989007) (lf 1007667) (lf 14362869846))) (node (node (lf 10134560903) (lf 33538661834789) (lf 9224371956933029675162) (lf 572022031244836926)) (node (lf 46732801122309) (lf 140200686117039) (lf 53332622934048) (lf 3293511)) (node (lf 12953329809) (lf 127556637982856) (lf 1958123) (lf 1335403)) (node (lf 1417379) (lf 15101206735) (lf 1859795) (lf 15435874371))) (node (node (lf 11342520455) (lf 105015642742935) (lf 8389369941) (lf 3227907)) (node (lf 1237127) (lf 17248559281) (lf 55531981545509) (lf 3309923)) (node (lf 29139809902597) (lf 1925327) (lf 1067481769849749676) (lf 11275165736)) (node (lf 11879686285) (lf 14295916691) (lf 7986798679) (lf 139652204838996)))) (node (node (node (node (lf 1597587) (lf 138553901154406) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 52232641372183) (lf 17114816731)) (node (lf 26940249612297) (lf 12550824091) (lf 69825364451415) (lf 3309861)) (node (lf 2214813717) (lf 15369674949) (lf 9076870068535266394310) (lf 116557896908816)) (node (lf 56628540203047) (lf 15906480269) (lf 7449976881) (lf 116560447045686))) (node (node (lf 11074183301) (lf 1466419) (lf 8255152219) (lf 9445872513899808129212)) (node (lf 10403111059) (lf 864795044787683500) (lf 140202699579599) (lf 3277119)) (node (lf 999903581619568790) (lf 15503777927) (lf 860201) (lf 1335363)) (node (lf 468400752277372964) (lf 16040714439) (lf 549504032302579762) (lf 1572971))) (node (node (lf 13355835527) (lf 29140413874196) (lf 6510321755) (lf 9445881521099197104318)) (node (lf 12147925125) (lf 17114325179) (lf 1153045214564942032) (lf 3244363)) (node (lf 1335331) (lf 745549) (lf 8389501029) (lf 17046683683)) (node (lf 1925295) (lf 14027432081) (lf 16980549845) (lf 1925315))) (node (node (lf 1122437) (lf 12953510057) (lf 139103053766869) (lf 3318163)) (node (lf 14429905047) (lf 565315) (lf 468429893160960036) (lf 3211631)) (node (lf 55528894275589) (lf 1679437) (lf 7449927759) (lf 100067638165556)) (node (lf 15906218149) (lf 51132995624981) (lf 17114783959) (lf 14362173526))))) (node (node (node (node (node (lf 155653) (lf 126458870415456) (lf 155653) (lf 155653)) (lf 3288719399) (lf 50583239688212) (lf 2056315)) (node (lf 112161729912964) (lf 1581225) (lf 9298167940976811344076) (lf 3178765)) (node (lf 118209782145159) (lf 1630403) (lf 9003056068993060733092) (lf 3162491)) (node (lf 125906229502117) (lf 7315497029) (lf 69826438291503) (lf 117659824472116))) (node (node (node (lf 4630585349) (lf 17047576702) (lf 4630585349) (lf 4630585349)) (lf 3288719401) (lf 531476438915268630) (lf 68726792364093)) (node (lf 7674638256168252850316) (lf 4094074925) (lf 140202833862875) (lf 3162411)) (node (lf 6241394709) (lf 1630279) (lf 9076870067985174806694) (lf 138548129792016)) (node (lf 127005338443943) (lf 7449747535) (lf 60480119504944) (lf 12214689846))) (node (node (lf 1543577607) (lf 3691405331) (lf 14832853203) (lf 69827243532351)) (node (lf 1220629) (lf 1432179320012849198) (lf 1843297) (lf 3227973)) (node (lf 6509830161) (lf 14027382981) (lf 128108541542568) (lf 14362632278)) (node (lf 15637815465) (lf 8781650092566125265038) (lf 2056439) (lf 14228676692))) (node (node (lf 1122313) (lf 30239992635415) (lf 68725987057749) (lf 141304358772929)) (node (lf 1237015) (lf 141300197744829) (lf 1859683) (lf 3211615)) (node (lf 1351843) (lf 12175328519692063703106) (lf 7315497005) (lf 11274838056)) (node (lf 3288703013) (lf 5839167571) (lf 1040503) (lf 117661971955796)))) (node (node (node (node (lf 1204357) (lf 139653010145376) (lf 1204357) (lf 1204357)) (lf 7449468967) (lf 990909030104334484) (lf 8523833435)) (node (lf 11745239183) (lf 4094124083) (lf 1135030266232471756) (lf 3277079)) (node (lf 1220745) (lf 55531042086981) (lf 61029808365639) (lf 10939924496)) (node (lf 8412526037914533249156) (lf 14832771277) (lf 131407143362735) (lf 12080472116))) (node (node (lf 9463472261) (lf 3288670225) (lf 999917328870719638) (lf 563017030879117372)) (node (lf 1543675923) (lf 106115557187765) (lf 15101321431) (lf 3309867)) (node (lf 6241624085) (lf 12027664488512300269574) (lf 57731273498665) (lf 12080021539)) (node (lf 127005338427527) (lf 7449862223) (lf 974899) (lf 1572931))) (node (node (lf 4764917767) (lf 12550824083) (lf 14967070875) (lf 572024230805094462)) (node (lf 3556941829) (lf 12953575607) (lf 53332555735073) (lf 3211591)) (node (lf 12953329809) (lf 127557309087940) (lf 876643) (lf 15435874339)) (node (lf 876603) (lf 5436448785) (lf 2056419) (lf 15033983072))) (node (node (lf 9731907719) (lf 531458844581576726) (lf 8389402717) (lf 3162371)) (node (lf 1252047976952643590) (lf 17248559293) (lf 8634112179769926238370) (lf 3162467)) (node (lf 1351717) (lf 1925325) (lf 139104127590605) (lf 123156577386536)) (node (lf 7315234853) (lf 5839151123) (lf 8523800679) (lf 14227955796)))) (node (node (node (node (lf 1335431) (lf 139653278580836) (lf 1335431) (lf 1335431)) (lf 11745419407) (lf 1098999269653250196) (lf 17114833147)) (node (lf 13892706439) (lf 12819341499) (lf 53332690001999) (lf 3178789)) (node (lf 14698111123) (lf 14295867589) (lf 4353900032388126785574) (lf 12886081552)) (node (lf 30239321546759) (lf 13758931085) (lf 1144045712696787118) (lf 12886392886))) (node (node (lf 10000375941) (lf 106114751766673) (lf 9076798001593970114710) (lf 9445872513900345131228)) (node (lf 10134659219) (lf 139101174472885) (lf 140202699612375) (lf 3277107)) (node (lf 12819112087) (lf 13893165191) (lf 860261) (lf 1572899)) (node (lf 1384489) (lf 16040730831) (lf 811091) (lf 15033958496))) (node (node (lf 11208302727) (lf 33538661720085) (lf 1810525) (lf 9445881521099734106334)) (node (lf 12147925139) (lf 17114341567) (lf 53332622835744) (lf 3342663)) (node (lf 15100813457) (lf 127557309087880) (lf 1925347) (lf 1925283)) (node (lf 1925293) (lf 14027448465) (lf 1728691) (lf 15436636262))) (node (node (lf 9731907717) (lf 9076653868811560468630) (lf 8389369933) (lf 3252619)) (node (lf 1499287) (lf 17248559265) (lf 59930162274341) (lf 3342691)) (node (lf 55528894308389) (lf 1794243) (lf 1135037413930401964) (lf 15771959336)) (node (lf 15906250925) (lf 14698602707) (lf 7986798647) (lf 123159664394326)))) (node (node (node (node (lf 873787397950718084) (lf 139653412798566) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452239) (lf 531476438915366982) (lf 17114816699)) (node (lf 44532435656713) (lf 1548349) (lf 69825364418639) (lf 3326245)) (node (lf 4093911067) (lf 14295801989) (lf 9076870068535266394278) (lf 117657408552976)) (node (lf 56628540137479) (lf 8707854109071898083468) (lf 7449747505) (lf 117659958689846))) (node (node (lf 13221666949) (lf 3691421747) (lf 6376087635) (lf 9335178535360133824700)) (node (lf 12013723795) (lf 1135011022429913260) (lf 14967038159) (lf 3309887)) (node (lf 999903581619568782) (lf 127008023109831) (lf 15638257893) (lf 1597603)) (node (lf 468396903785332744) (lf 13893165199) (lf 2023669) (lf 1925312))) (node (node (lf 11208417415) (lf 32988905898004) (lf 68725718605909) (lf 9445881518900173848766)) (node (lf 14295408773) (lf 12819292335) (lf 1013431976714698912) (lf 3260747)) (node (lf 303139) (lf 876621) (lf 7315693645) (lf 17046986878)) (node (lf 1532067) (lf 123709085556881) (lf 16980549813) (lf 16912449603))) (node (node (lf 11342520453) (lf 1581239) (lf 123709890928845) (lf 3326211)) (node (lf 14429642899) (lf 581699) (lf 486445941139210276) (lf 3285391)) (node (lf 88255274378863047984037892) (lf 5436448837) (lf 7449927727) (lf 12886376500)) (node (lf 12684992653) (lf 51132995510293) (lf 17114783927) (lf 15772336214))))) (node (node (node (node (node (lf 155655) (lf 15033262176) (lf 155655) (lf 155655)) (lf 4228259887) (lf 121510330785941) (lf 8523849851)) (node (lf 1216014783430647814) (lf 105565331554472) (lf 1008927827197329612) (lf 3326221)) (node (lf 1237141) (lf 1728707) (lf 9003074083391570215076) (lf 3187075)) (node (lf 125905692565637) (lf 5167947789) (lf 110621361574202983892762670) (lf 123157382692916))) (node (node (node (lf 2483200005) (lf 139654889193596) (lf 2483200005) (lf 2483200005)) (lf 3288719377) (lf 4353854987594686316566) (lf 68727664902236)) (node (lf 7674638256168252850312) (lf 68723570810925) (lf 15101321435) (lf 3195179)) (node (lf 6241624097) (lf 56630687948871) (lf 1908841) (lf 139647641436176)) (node (lf 127005875314855) (lf 6375989319) (lf 59380607877168) (lf 15772074038))) (node (node (lf 2617319431) (lf 92484965266054652776169490) (lf 16846135515) (lf 69826975227999)) (node (lf 3556941843) (lf 1432213954964701230) (lf 53332690051153) (lf 3293509)) (node (lf 1319057) (lf 13356277897) (lf 1925227) (lf 15033720928)) (node (lf 15637749897) (lf 1712209) (lf 2023651) (lf 14362001475))) (node (node (lf 22541129293831) (lf 34638307581975) (lf 6510321749) (lf 141304224555201)) (node (lf 47832446984211) (lf 12953575601) (lf 6913040483) (lf 3277151)) (node (lf 1368227) (lf 1695949) (lf 68726792429645) (lf 13087604776)) (node (lf 4094042157) (lf 6107603027) (lf 974951) (lf 123159530176596)))) (node (node (node (node (lf 1335429) (lf 126459138850916) (lf 1335429) (lf 1335429)) (lf 7449600047) (lf 1098999269653364884) (lf 8523833403)) (node (lf 13892722831) (lf 8254890043) (lf 1826911) (lf 3293463)) (node (lf 87970997764232) (lf 55531042021381) (lf 56631493189671) (lf 92368640737296)) (node (lf 1368103) (lf 15906513101) (lf 140203773255855) (lf 15772057652))) (node (node (lf 10000343173) (lf 11215841098488869093392) (lf 1108007568553951382) (lf 68726725247036)) (node (lf 3422724115) (lf 139101174472891) (lf 140202833862863) (lf 3326251)) (node (lf 414364153214615572) (lf 12027736546106338197510) (lf 860263) (lf 12080930868)) (node (lf 127005875298439) (lf 6375989263) (lf 1007715) (lf 1597632))) (node (node (lf 4765048839) (lf 6863008549520194945170) (lf 14698569883) (lf 572024230804963390)) (node (lf 5704425477) (lf 140200686117047) (lf 53332622934096) (lf 3227975)) (node (lf 15100813457) (lf 114362498449544) (lf 1007723) (lf 15436374118)) (node (lf 10994736881380318609442) (lf 6510223377) (lf 2056403) (lf 15301640259))) (node (node (lf 11342520455) (lf 531454995955236886) (lf 68725718556749) (lf 3187075)) (node (lf 1237139) (lf 141300197728417) (lf 1876069) (lf 3195235)) (node (lf 29140078370853) (lf 1695939) (lf 139104127590573) (lf 125355600674856)) (node (lf 7315365933) (lf 14430150867) (lf 8523800663) (lf 15772319828)))) (node (node (node (node (lf 1597575) (lf 15435915366) (lf 1597575) (lf 1597575)) (lf 16040452263) (lf 1761367) (lf 16980599003)) (node (lf 927837190414786694) (lf 12685107355) (lf 69825498701911) (lf 3195173)) (node (lf 14698373275) (lf 15369609413) (lf 4353927054535982366758) (lf 9664225296)) (node (lf 56628540153895) (lf 15906611405) (lf 7449976937) (lf 12214362166))) (node (node (lf 11074117765) (lf 864788446912544936) (lf 1794139) (lf 9445872513900345131196)) (node (lf 10403094675) (lf 139101174472877) (lf 14967070935) (lf 3211583)) (node (lf 855771900466610318) (lf 15503909063) (lf 7047258153) (lf 1573027)) (node (lf 26940786663461) (lf 14027448463) (lf 811059) (lf 15302393956))) (node (node (lf 13355786375) (lf 32988906012708) (lf 53332555817045) (lf 9445881521099734106302)) (node (lf 14295408787) (lf 12819325111) (lf 53332488618016) (lf 3162443)) (node (lf 15101075617) (lf 127557309071496) (lf 2056427) (lf 16912449571)) (node (lf 1433763) (lf 123709085573265) (lf 9224480056518695862450) (lf 1925187))) (node (node (lf 9731907717) (lf 12953510069) (lf 123709890978005) (lf 3260675)) (node (lf 1761431) (lf 9445602264933595480224) (lf 486445941139456068) (lf 3309933)) (node (lf 55528088969221) (lf 1925339) (lf 1957999) (lf 138549740404776)) (node (lf 12684992677) (lf 14430134419) (lf 7986667575) (lf 125358687682646)))) (node (node (node (node (lf 1089541) (lf 16912449643) (lf 1089541) (lf 1089541)) (lf 8781505959783715618958) (lf 423386199232135190) (lf 2072701)) (node (lf 2951695242168969052172) (lf 4094124085) (lf 12913288357932669026382) (lf 3227943)) (node (lf 4093861909) (lf 15369543813) (lf 8781695141208057757862) (lf 123154966773776)) (node (lf 88859811084653856798556166) (lf 1695823) (lf 7315529777) (lf 123157516910646))) (node (node (lf 13221798021) (lf 3959857203) (lf 8255168603) (lf 9445872510601273245884)) (node (lf 12013756563) (lf 1564735) (lf 17114587351) (lf 3326271)) (node (lf 999903581619536014) (lf 127007486173319) (lf 128108608659625) (lf 14227767331)) (node (lf 468400752277372936) (lf 16040845519) (lf 2056437) (lf 16913006716))) (node (node (lf 13355901063) (lf 9002857884217955877012) (lf 6241869909) (lf 9408965512754617893054)) (node (lf 14295670933) (lf 140200551833775) (lf 1153045214564941984) (lf 3293515)) (node (lf 319523) (lf 745551) (lf 7315693613) (lf 98967321215016)) (node (lf 1925307) (lf 15101206673) (lf 16443547861) (lf 16913031292))) (node (node (lf 1187977) (lf 1499305) (lf 139103322218709) (lf 3350935)) (node (lf 118209782145171) (lf 680003) (lf 9003074085041039229124) (lf 3309935)) (node (lf 88255274414894044026257412) (lf 6241787981) (lf 8523735119) (lf 12080144436)) (node (lf 15906349229) (lf 50583239802948) (lf 16577781975) (lf 138552827412566))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15772418144) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449485359) (lf 121510330671253) (lf 8389615707)) (node (lf 9731956871) (lf 1531963) (lf 1135030266232520916) (lf 3244303)) (node (lf 1237129) (lf 1859779) (lf 9003074085041038983332) (lf 3219847)) (node (lf 125906229436549) (lf 7315628109) (lf 140203773452495) (lf 125356405981236))) (node (node (lf 4630683653) (lf 26941055115281) (lf 118211661586583) (lf 68727664902204)) (node (lf 7674638256168252833928) (lf 8389107765) (lf 123710025162959) (lf 3244331)) (node (lf 4093812749) (lf 56630151012359) (lf 7047274597) (lf 11274616867)) (node (lf 127004935774343) (lf 7449731143) (lf 1007735) (lf 138550679928886))) (node (node (lf 4764803079) (lf 12282405043) (lf 14832853147) (lf 69826438225983)) (node (lf 5704425491) (lf 12953575611) (lf 53332690051105) (lf 3342661)) (node (lf 1581217) (lf 15638077639) (lf 893035) (lf 15301640227)) (node (lf 385069) (lf 6510223439) (lf 2023635) (lf 14362894422))) (node (node (lf 1188959098322862084) (lf 279253416822489110) (lf 68725987057741) (lf 141304291655872)) (node (lf 47832446984199) (lf 17248559295) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 1466531) (lf 1679555) (lf 68726792429613) (lf 116559507521576)) (node (lf 7315267629) (lf 5704933395) (lf 974935) (lf 125358553464916)))) (node (node (node (node (lf 1597573) (lf 15772450916) (lf 1597573) (lf 1597573)) (lf 16040468655) (lf 1098995421161226388) (lf 8255135803)) (node (lf 113811198713999) (lf 4228341787) (lf 53332690034775) (lf 3326231)) (node (lf 1269787) (lf 11953868503918561476612) (lf 4353927054535982596166) (lf 98965710602256)) (node (lf 30239724216359) (lf 14832738501) (lf 1144045712696983758) (lf 138550545711156))) (node (node (lf 11074084997) (lf 106114751783057) (lf 1108003719927611542) (lf 141304224653533)) (node (lf 3422740499) (lf 139100906021045) (lf 15101321423) (lf 3211569)) (node (lf 414364153214615564) (lf 14430101703) (lf 7047274537) (lf 12214255651)) (node (lf 6715398561535624495238) (lf 14027448519) (lf 1007699) (lf 14228652116))) (node (node (lf 9597689991) (lf 1482805) (lf 16846119067) (lf 572024230268092478)) (node (lf 5704687637) (lf 12953575599) (lf 436900847076114464) (lf 3260743)) (node (lf 15101075617) (lf 1044949476048404616) (lf 1941739) (lf 1925155)) (node (lf 1433773) (lf 12396644407632502292496) (lf 2056371) (lf 15302418532))) (node (node (lf 1122439) (lf 531458844581478422) (lf 6241820749) (lf 3195139)) (node (lf 14429642899) (lf 12953460897) (lf 59930162520133) (lf 3228003)) (node (lf 55528357437477) (lf 1794255) (lf 130307497500845) (lf 126455112319016)) (node (lf 12685025453) (lf 14698586323) (lf 8523800631) (lf 138552693194836)))) (node (node (node (node (lf 1335443) (lf 15772467302) (lf 1335443) (lf 1335443)) (lf 12819226767) (lf 52232641470487) (lf 16980598971)) (node (lf 1187857) (lf 12819325083) (lf 69825498701903) (lf 3227941)) (node (lf 119859250946194) (lf 13758931077) (lf 131407143297191) (lf 13087408144)) (node (lf 56627600613383) (lf 14832738445) (lf 7449976913) (lf 13087719478))) (node (node (lf 13221601413) (lf 797232803100295312) (lf 6376104027) (lf 9445872513900345000124)) (node (lf 12013707411) (lf 139100905971885) (lf 17114587355) (lf 3244351)) (node (lf 999887088542466190) (lf 14430036103) (lf 7047258153) (lf 1597475)) (node (lf 22542605918217) (lf 14966972615) (lf 679987) (lf 15436611686))) (node (node (lf 11208351879) (lf 32988906012692) (lf 68725987057755) (lf 9445881521099733975230)) (node (lf 117110136283283) (lf 140200551866551) (lf 141302345474257) (lf 3195211)) (node (lf 123708011454609) (lf 647245) (lf 1941613) (lf 16912769148)) (node (lf 1532079) (lf 15101206733) (lf 16980549861) (lf 1597547))) (node (node (lf 11342520453) (lf 1499317) (lf 139103322218715) (lf 3293443)) (node (lf 14429642887) (lf 1597507) (lf 486445941139456036) (lf 3342701)) (node (lf 55528894341157) (lf 1053962173398220994) (lf 8523735143) (lf 139649252048936)) (node (lf 11611185293) (lf 1744981) (lf 17114783975) (lf 126458199326806)))) (node (node (node (node (lf 1409359877) (lf 16913358972) (lf 1409359877) (lf 1409359877)) (lf 1450033) (lf 531476438915366934) (lf 68727732019261)) (node (lf 7674566190327676371080) (lf 68723570860085) (lf 12913288357382577635406) (lf 3309863)) (node (lf 6241624091) (lf 125908377247941) (lf 9076843046387410583718) (lf 125353990062096)) (node (lf 88859811120685952352403462) (lf 5436465223) (lf 60480388137040) (lf 125356540198966))) (node (node (lf 7231862348606289805445) (lf 3557187603) (lf 4501428942933745877018) (lf 2089087)) (node (lf 14161240211) (lf 69823216705591) (lf 17114587343) (lf 3350935)) (node (lf 999903581216882830) (lf 127008023044231) (lf 15638257833) (lf 14228414548)) (node (lf 468400752277356552) (lf 14966972559) (lf 2007267) (lf 17047224446))) (node (node (lf 13356032135) (lf 1499191) (lf 8389369947) (lf 141304359002337)) (node (lf 117110136283269) (lf 17114325175) (lf 1153045214564843680) (lf 3342667)) (node (lf 417827) (lf 876623) (lf 8389501005) (lf 100066832859176)) (node (lf 1053944579064430754) (lf 1008921229322190992) (lf 16443547829) (lf 17046683715))) (node (node (lf 1384585) (lf 1581237) (lf 139103322218701) (lf 3178761)) (node (lf 14429642887) (lf 811075) (lf 9003074085041039229092) (lf 3342703)) (node (lf 125905692598437) (lf 7315529805) (lf 8523735087) (lf 13087703092)) (node (lf 15906218125) (lf 50583239802900) (lf 16577781943) (lf 139652339056726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x106a308c54d0c21 0x1932413c3250926 0xf8c20f48298c0a 0x18942d783fc9057) (w 0xb2416881de905b 0x16a42d7864c8593 0x20c633184e0905f 0x107621185a90839)) (q (w 0x108e31e85bd0c71 0x18e62fc84b90851 0x18f628985b504d9 0x140628085bf0a0d) (w 0xb04283c18f04d1 0x1a4c353817b039a 0x19ac338866d0ce6 0x192a419c5ef000e))) (q (q (w 0x22405048358aee 0x194a044c3770106 0xdda41bc5c70b9a 0x107a41cc4af094a) (w 0x102a41dc5ab0b6e 0x1032205c4130b82 0x104e2ec86330b9a 0x18ca41ec23b04d5)) (q (w 0xffa41fc5d90c26 0x17e4216484187c6 0x18a2422c0f51087 0x3c400d48478c0a) (w 0x171c218484981da 0x129c197842b8856 0x37c18d840e8863 0xa0413f87609097)))) (q (q (q (w 0xb1c16781de909b 0x213e272850e858f 0x21463ae82830ef5 0x214e30986610c6d) (w 0x1b5a42ac0dd0819 0x184c31b48578e0e 0xacc2ed885290b3 0x217633184dc90b7)) (q (w 0x21860a7885f8962 0x197c30982b70c6d 0x219629685a290c7 0x1ed2433c33700c1) (w 0x13f2434c7610a82 0x9f43c9486b8a82 0xa0c3af486d8ec2 0x21c6436886f84f6))) (q (q (w 0x10ba439c3350a3d 0x18143244875866a 0x21e611d825890ef 0x102243dc4ab0859) (w 0x184c31a487d8626 0x21562f0885490ff 0x2162440c3370855 0x178c32548598cbe)) (q (w 0x221634480e89107 0x102a443c68901d5 0x155c31d48898626 0x19e4346488b88a6) (w 0x1a3642688508cf3 0x22363c880dd0fe1 0xd8c35586e70db9 0xcdc00d488f839a))))) (q (q (q (q (w 0x224e15986369123 0x1ab60e6867d0d59 0x100244ac3ed0819 0x16d427c489787c6) (w 0x226e30b81de9133 0xd4a422c4bd1089 0x1a3a44ec3510712 0x9f43d1468f8cfa)) (q (w 0xcdc217489f8ee2 0xb5e16b81de9143 0x228e3c281550ef5 0x10ba448c3031121) (w 0x139427c48a58ba6 0x22a62ab8422914f 0x10aa455c4a11101 0x182c32648ad8956))) (q (q (w 0x22c630a8450915f 0x137a355c6ab0399 0x1942459c1490962 0x15dc28748b58aee) (w 0x1f1c42448b789ca 0x212245cc0f50e86 0x18a2424c7c30e7e 0x22f623588bb854e)) (q (w 0x43245fc5590c59 0xc8420748c180fa 0xedc22584c09187 0x140a462c13d026a) (w 0x16dc12b48c78632 0x232e30986529193 0x1c35387010ce1 0x140c0fc8572919b)))) (q (q (q (w 0xadc0ef48cf89fa 0x8ec12a48d1855e 0x235638086d891a7 0x106a46bc5ad09ed) (w 0x13f246cc5ed092a 0x15ac27f48db8ad6 0x92c30b85d491bb 0x237e11d82688497)) (q (w 0x30233dc67d0cf5 0x16cc27a467d8492 0x165c32448e187fa 0x23960b981b891c7) (w 0x17b420d48e78a6a 0x181431248e987c6 0x23b630a85d491d7 0x1194477c0cf07fd))) (q (q (w 0xf8c2fa841a91e3 0x186e30d81de91e7 0x1a47ac3cd09a5 0xffa338c6730ce2) (w 0x1892339c2590b6e 0x68c0ef48f78706 0x233646681cc8347 0x73247cc5b104ad)) (q (w 0x16d413446a78d4e 0xffc2d7862491f7 0x23fe2d684f491fb 0x77a36cc6d906c5) (w 0x16bc31442ab8556 0xfd4125490187fa 0x2f605e824c8497 0x1932481c56d09fd)))))) (q (q (q (q (q (w 0x19ac00349058b62 0x11941ff466b8cda 0x241e23284d08cdb 0x1072474c49511d1) (w 0x155430d490981c6 0x242e30986548c37 0x99e13785ab04cd 0x8ec136426f857a)) (q (w 0x243e1908502921b 0x1972488c5590c49 0x16c4314491385be 0x102248bc257122b) (w 0x30c2084919872a 0x1da424a87769237 0x247e2328840923b 0x247a039c073013d))) (q (q (w 0x17d42104921819e 0x249606782569247 0xfb42164927854e 0x158415286269253) (w 0xd8c42b86e29257 0x84c04a449f893e 0x215e07184208427 0x45a496c5af0835)) (q (w 0x24be09e813b01da 0x1922155c2b10555 0x12ac26d42b18afe 0x140c1c884fe9263) (w 0x24d6184840a9267 0x13da49bc3ed081d 0x24ee12c89398b6a 0x143a49ec4711081)))) (q (q (q (w 0x192249fc4210b66 0x11c41ff49418aee 0x25162c481de9287 0x10a24a3c4a70851) (w 0x10ba4a4c3f30942 0x180407e894b87ea 0xacc40f82aa929b 0x253e25886568557)) (q (w 0x164a4a8c4e50a21 0x16cc28949538772 0x255e2bb895092ab 0x143a4acc5770a21) (w 0xf5c270495b8b5a 0x18d24afc47f12bb 0x1e3441c49618aae 0x12ac26f48398efe))) (q (q (w 0x25962ac862692c7 0x10824b3c4530815 0x15d4324495592aa 0x25ae184834c92d3) (w 0x6ba4b6c5e31051 0x846108827100b6 0x147a138c5e31169 0x179c41548b580aa)) (q (w 0x25be06e840e9057 0x148a4b8c57710ed 0xfb44b749738bfa 0x19ec00349758bc2) (w 0x25de250842a8cf7 0x1c924bcc4a90855 0x22c09e497b8456 0xb5e16e82d692fb))))) (q (q (q (q (w 0xd4a16ec3230835 0x15dc2d0497f8672 0x260e27285129303 0x26162ab86030c75) (w 0x1c7a4c3c22b0e31 0x11f420649898456 0xad415681de9317 0x263e0678942931b)) (q (w 0x1b0a4c8c22b0e25 0xc4446ac36311aa 0x26562ac855f1327 0x18cc4cbc5cb0a09) (w 0x77c16c86569333 0x170c32d461b8c36 0x15c10946598cb2 0x8460b2821080af))) (q (q (w 0x163a109c1670499 0xc0c1a0424d8aa2 0x163e2a885908683 0x6ba275c30709d5) (w 0x5940d841af82ca 0x16462a885928363 0x15ca2b8c54f0ae1 0x58c0c445738a9e)) (q (w 0x62e0b1818a8313 0x254a05ec2990179 0x151c2b442998aa2 0x67e0ae819e8ad3) (w 0x9120cec15d0339 0xbe4188424582be 0xcae17d832a8623 0xc3a196c2fb0659)))) (q (q (q (w 0x15242c2430f85f2 0x139e2a584e68b0b 0x5f20bdc15b02f5 0x176c431417d82b6) (w 0x196e2eb88dc8b27 0x240a431c5dd118d 0x177448748c78bae 0x240e2f0896e91bb)) (q (w 0x209a487c5eb1069 0x175c4cc48278be2 0x255e293895692a7 0x2224b7c5471329) (w 0x56c4194089802a 0x19de33b80069067 0x1a337c66f000d 0x1a8c0e640078cea))) (q (q (w 0x1a8e35281cc8ceb 0x9120e6c6a90399 0x1b541b142458d66 0x1aa636b83628d4b) (w 0xd8a359c6db06c5 0x1b7c1b146d58dba 0x1b5e37784e686c7 0x139a36dc6f309cd)) (q (w 0x1bc427346dd8dda 0x139e37584e68dbf 0x1842375c7090c21 0x1c1436446118e06) (w 0x19d638286748d93 0x139a352c7050d49 0x1c1430844e78e0a 0x1a5638386948c23))))))) (q (q (q (q (q (q (w 0x1a8a337c7070cdd 0x1c1c35446a38e0e 0x1b7638386dc8d53 0x1a7234bc7010d2d) (w 0x1c04361469d8e02 0x1b3638086cc8d87 0x1b3a36bc7010dad 0x1bec00346cf8df6)) (q (w 0x73637d81cc800f 0x1b12359c6fb0d65 0x1b9c36846c58dce 0x1b8637386e08da3) (w 0x1b5233bc6e70ced 0x1afc35e46d58dce 0x1a6e35f869a8d7b 0x1a12350c6bf0d41))) (q (q (w 0x1afc35846858d7e 0x1afe3ec801a8d63 0x6a1b6c36d0035 0xc0400d4305860a) (w 0x1b9e39b801a8603 0x6a376c7d70035 0xc0c00d42f785ee 0xc1e183801a8607)) (q (w 0x6a1b3c3670035 0x1d9400d437386e6 0x1bc63e7801a8ddf 0x6a379c7c30035) (w 0x1f7400d46fb8f5a 0x1c0e3f0801a8e03 0x6a382c7c70035 0x1f4c00d47078f2e)))) (q (q (q (w 0x1cde3e5801a8e13 0x6a3b2c77f0035 0x641bb401b8e2e 0x1c5e39d83768033) (w 0xdda007c00f06ed 0x1d4c38b4015802a 0x1afe3a986be86ef 0x2f2275c16909d5)) (q (w 0x56437340bd82ce 0x1b9e3a886ec82b3 0xc1a17bc73905ed 0x58436d430782d2) (w 0x1b7e0b086de8db7 0x1b72273c16109cd 0x58436b46dd82c2 0x1bb639486ee8daf))) (q (q (w 0x1bca377c7490de1 0x1cd437d46f18e7e 0x1bee3ab87008de7 0x1c12380c75b0e05) (w 0x1cc438347038e86 0x1c1e3a687088e0b 0x1d92384c7450e6d 0x1c2c00d47178e5a)) (q (w 0x1c2e2f589568037 0x22239bc2f912dd 0x5cc49d40898012 0x18b42ab85048e77) (w 0x102c20784530ba2 0x5cc27d47658bba 0x5cc44c82548eff 0xfc418d83048f2f))))) (q (q (q (q (w 0x176423e840d0816 0x8fc11e88cc8f5b 0x1f0e12d825702e2 0x1f1e0d285ff0a3d) (w 0x1f2e25184ad0029 0x15c43e7c1fd0c6d 0x102c1c885cd0fa7 0x11f420985d9081a)) (q (w 0x1f5e11d82568827 0x1bb23ecc0cf0801 0x1e223eec0d501b6 0x14cc3c347e18aee) (w 0x24ee29988129133 0x18ca4abc5331021 0xfc418047d38fa6 0x1f4a4b7c40b10aa))) (q (q (w 0x20fc30984090722 0x9524cac47d0bb2 0xc24208499982e6 0x25942d889989337) (w 0x267e360830e933b 0x268627b85ad0c49 0x226a4d1c3c909a9 0x226e211863703e6)) (q (w 0x26960c881971199 0x16824d3c6130cad 0x8bc0ef49a98aea 0x65428849ab8466) (w 0x148a4d6c4e50aee 0x124445749af866a 0xf1c1e483629363 0x26d6305843e9367)))) (q (q (q (w 0x16924dbc19512a1 0x1682445c4d51116 0x6e24dcc5470a92 0x26aa4ddc15d02b6) (w 0x26f638887a50e62 0x15a24dfc46509a9 0x9aa37ac6d50dea 0x30c20049c18486)) (q (w 0x271624884d09387 0x271e278819f0371 0x21fa4e4c5f9134d 0x1f343ef84f50aae) (w 0x1ea24e5c2f905fe 0x15c2165c2cb05a6 0x143a4e6c635072a 0x23405149cf8bca))) (q (q (w 0x274e043813c93a3 0x27224d1c4611345 0x272633084bd05a6 0x26cc4e2c4591389) (w 0xe4e1c9808293ab 0x13944ebc1950a25 0x276e169865893b3 0x26b24eec3330699)) (q (w 0xe5431b49ad8bde 0x2786197863893bf 0x1bca4f1c48110f9 0x279600780150032) (w 0x26162cf89850c91 0x1c024f3c19304d9 0x27a6411800f002a 0xffa4f5c661134d)))))) (q (q (q (q (q (w 0xb4c17a49ed88a6 0x1af430682c293df 0x151c2a4859e93e3 0x58427b874693e7) (w 0x3fc44049f582b6 0x1f6c2ac84f493ef 0x27e617c82ff0f9a 0x26ca4fdc60512c9)) (q (w 0x73435c49fd8c0e 0x18924ffc289058a 0x3fc4504a018a9a 0x280e12085b89143) (w 0x18a2502c4bb0855 0x1972503c2a10c12 0x17844254a098bf2 0x15ec0c885109097))) (q (q (w 0x814103864a9417 0xbf417c83fc941b 0x8141038650941f 0x284e330887e9423) (w 0x13ea50ac2c705e9 0xcd42144a17804e 0x19ec3634a198bfa 0x286e17c8027061e)) (q (w 0x13da50ec2df134d 0x21c3794a1f8a96 0x81410182669443 0x289610282689447) (w 0x6ea500c5471401 0x2382513c15d02b6 0x1892514c5650616 0x15941bd8a2b91fe)))) (q (q (q (w 0x28be25e87be945b 0x2542518c04b0a25 0x13da519c2070406 0xeac2874a3589ca) (w 0x1245184a37874a 0x28e61bd830e9463 0x208c392814b1429 0xaf41344a158eb6)) (q (w 0x28f614882c49477 0x285a51fc4e509e9 0x4041394a1782ea 0x18da521c6011483) (w 0x1922522c25d0b9e 0x1922523c54d0a92 0x216c4104a498b5a 0x13d2525c81d0f72))) (q (q (w 0x176c5224a4d870e 0x293e19a8518948b 0x18ca4c1c5e51305 0x151c50f4a518aae) (w 0x23fe47f8626943f 0x6ea529c3f90b71 0x543774a55804a 0x21d252bc00f0032)) (q (w 0x17944a84a5987da 0xacc3ab82aa94b7 0x297615e864c8557 0x38c52fc48d0855) (w 0x298e040812e94c3 0x13ea4f2c7bb13c9 0x6544c14a6582d6 0x297e1918a5e94cf))))) (q (q (q (q (w 0x152c27a4a6981c6 0x18343254a6b8a8e 0x446088812e94db 0x20b2537c0190605) (w 0x18a2538c37b06fe 0x5d427c4a738c0e 0x29de2f489b694eb 0x6400780150e05)) (q (w 0x40c2174a798ff6 0x10fa53dc601066e 0xf941fe411d823a 0x19442d3864e94fb) (w 0x19460a582f48c9f 0x14ac4db83a70a25 0x26de0ca85f309ca 0x286253fc1e709ed))) (q (q (w 0xdbc2444a8187da 0x125c24886d49507 0x125c24886d8950b 0x208c00c89e8950f) (w 0x2a260b784f893d3 0x193a545c4bd0fe1 0x12f43ef4a8d8aea 0x12d425d89e4951f)) (q (w 0x2a4e2f989d69523 0x192254ac5590b49 0x15644704a97950e 0xcdc5374a9988c6) (w 0x35c1814a6f865e 0x2a7618b83549537 0x10aa54fc6070c49 0x12ec2144aa1866a)))) (q (q (q (w 0x6ba552c32f1547 0x2a9e28f8519042a 0xd2a275c55309d5 0x6e2554c3530062) (w 0x8642c74aab832a 0x2abe028834c955b 0x1d418b83d90699 0x2ace1fa83049563)) (q (w 0x164255ac08b0145 0x283c3e04ab78766 0x28de51b84d29573 0x20b255dc04d0655) (w 0x9b2416c5650616 0xe7c2874abd8336 0x28de51b8abf8746 0x2b06052802b0145))) (q (q (w 0x121a561c4b30851 0x3a2243c48b06d2 0x20a245c0070d16 0xae05180a50056) (w 0x2b1603e8083014d 0x12bc563c3d109bd 0x4dc10b80949593 0x17ac4b842178272)) (q (w 0xcc1cb808292e3 0x20e04f80a503e2 0x242a565c3b70681 0x123420d4acd8bf6) (w 0x2b4623e840a959f 0x22d243dc0f510f5 0x3e421648b580a6 0x2b56299876c95a7)))))))) (q (q (q (q (q (q (q (w 0x242a56bc0e3083d 0xf342d24ad98cc2 0x2b76037830495b7 0x107a56fc3cd09a9) (w 0x1b041884ae18bce 0x14b44c04ae38cd6 0x15fc306888e95cb 0x106c327864d074e)) (q (w 0x2ba6306864c95cf 0x1682575c3ed085d 0x15f43244aed843e 0x25062f5894095df) (w 0x1022578c3ed0811 0x40c5754af38632 0x139429384f695eb 0x220e302888295ef))) (q (q (w 0x10ee21b843b07fd 0x2be60ae815f04d1 0x2bee3e6853313f1 0x1f6a57ec47107f9) (w 0x198c33287df0c0a 0x1032580c4dd15ff 0x283a581c4090076 0x2d417b4b0588c6)) (q (w 0x2c2611d85b8960f 0x4f2585c2ff05fa 0x2c1a586c6590436 0x9fc3be4b0781b6) (w 0xbe417e8400961f 0x2c4e3be8b11819e 0x1f5a58ac61d15f5 0x119455c4b17854e)))) (q (q (q (w 0x13d258cc7c11573 0x2c6e17f82f90a66 0x5361ee814d09b5 0x1c5258ec5591635) (w 0xbec42b4b1f80fa 0xcc428c485785fa 0x2c8e2fb85871643 0x13e255cc3f71571)) (q (w 0xbec46c4b258a6e 0xfb44224b2785fa 0x136a595c7c11653 0x1fc1424b2d878a) (w 0x3c17b4b2f821a 0x114c5074b318032 0xc642074a0f8f82 0x215a59ac0bf1667))) (q (q (w 0x1e408648578bd2 0x10ba59bc2f7028e 0x5cc5924b398bfa 0x2cca592c2ff05f2) (w 0x2c943e68b338bba 0x2c1c1f687630efa 0x1eac1418a0f04fe 0x2cf60fc81889677)) (q (w 0x2cda3b2c3190ec9 0x1f3407185dd166a 0xbf417d8b250842 0x9fc3be8b070bd2) (w 0x1e545078b3b0f8a 0x283e3d582830ec6 0x1f3459282830ec5 0x102c13f877d0632))))) (q (q (q (q (w 0x17f443a4b07960e 0xbfc17d89d690eb 0x2c062548b0093af 0x1f04589c27f1625) (w 0x283e3d58a0f160e 0x102c1c483b11661 0x1f540aa84e109ba 0x2c962588658960f)) (q (w 0x18d259ac4bf0cb1 0x15b42eb8613056a 0x2cee1538256966f 0x1f7a59fc5d91315) (w 0x180c30985b90bde 0x248a5a0c2ff05fa 0x2302491c2fd05f6 0xe3c2074b43828a))) (q (q (w 0x1742164b45881a 0xe442b84b478852 0x187e30f84f49693 0x14640d583bd0b21) (w 0xec400a4b4b8a3e 0x2d3e02d842e969b 0x2ab63298aad0cad 0x95a5a8c31909f9)) (q (w 0x50c0964b538186 0x1df438a846b054e 0x43413f80870186 0x12341698147027a) (w 0xbec491841b01c6 0x1f6c03785e905fa 0x1eac59387df0cc2 0x4b63ca8a0f021e)))) (q (q (q (w 0x278a5aac4bb0029 0x2d5e1f689e38bb2 0x113e30b844f022d 0xbe417e89c30219) (w 0x270e07b806f028e 0x2d5c215844b16a9 0x270c3e08b55866e 0x270e3d580f70faa)) (q (w 0x2c2a179c2f30219 0x18145878b0b8bd2 0x1f143d589c30fb6 0x3dc5aa49c38fbe) (w 0xcdc547842a961f 0x1f144e1863f01ee 0x4b63ca8a0f025a 0x1f6a4e1cab91655))) (q (q (w 0x1df45858605161e 0x270c3ef87d504fe 0x1e5450787ab1632 0x120404980149387) (w 0xb4c31b813d088e 0xa9c3ed87ab0bb2 0x2c2c12b86030536 0x30c06e877d0476)) (q (w 0x2a3e07887d5021a 0x2a3c587c1470f55 0x23643ef806f0f82 0xbec2f4841b091a) (w 0x270c3e28ab905fa 0x4b60968795141e 0xd424e1c4bb13ed 0x215c09e4a8f8672)))))) (q (q (q (q (q (w 0xb3c048844b029e 0x18dc14a898d022e 0x11f42ec87ab0cca 0x1f243ca87d50e72) (w 0x283c008844f025a 0x1f0458987aa90af 0x137242bc8571627 0x17a417e82fb159e)) (q (w 0x13741c88b4c959f 0x1372595c63309c2 0x22025a6c66502aa 0x1f145aac0f70956) (w 0x4b43e48a0f10ae 0x2d66078810c90af 0x38c07b89230f89 0x37458b877c96b7))) (q (q (w 0x1bc0aa8b590186 0x43413f80e096b3 0x1bc5ac8b5b16bb 0x2d66004801102aa) (w 0xd325adc3d709b5 0x220a5afc3d7062a 0x2d643d54b618aee 0x4b43e488570fb6)) (q (w 0x102a096c795141e 0x283e06e88578632 0x275a5acc14909c1 0xfd406049d78bd2) (w 0x30607780d30492 0x92621888ab0029 0x1d8a455c0151661 0x22aa4ebc7d113ae)))) (q (q (q (w 0x2d7c12448ab8faa 0x92603780f7066e 0x149429d854113ad 0x2cc6061810c93af) (w 0x140a5afc3f11665 0x12bc26d4b6389d2 0x2c7658e87da96cb 0x1eaa5b3c4a11161)) (q (w 0x19944494b6984fe 0x2dae58887c09127 0x2db6251861908a1 0x2dbe1d883b30cb1) (w 0x5545678b010f89 0x5545958b06959f 0x30c205898b07de 0x176431b829b04ae))) (q (q (w 0x2b3c3ef86050fb6 0x1eac301823b0faa 0x2bfc3d5498b9616 0x1df45858b131316) (w 0x2bea4c5c79516d2 0x954061816b0eca 0x11f43ed82a704ae 0x1e5411d8b131316)) (q (w 0x18ca3b2cb690efa 0xe241c684090b9a 0x30c58b498b8bb2 0x2bfe03c834c959f) (w 0x21d2580c15509bd 0x17f45524b0787ea 0xbec29988b70fa2 0x27843ef87950bd2))))) (q (q (q (q (w 0x1bc4eb83508fa3 0x2ccc06d80d506da 0xcbc3e887cd0632 0x22ac1f687950e72) (w 0xd4a3e8c48108f2 0xb4c3d549e18662 0x4fc1e086589627 0x1eaa09fc12d1626)) (q (w 0x1234071813f0cc2 0x236420d89230fbe 0x1e542f482fd05f6 0x1f443e287650f92) (w 0x4fe24084791156 0x10ac03783b10699 0x3bc17b47d181ee 0x4fc58e48ab81ee))) (q (q (w 0x22ac06d88c2963b 0x17741f685f9085a 0x13541e687149187 0x2c4c09c8141028a) (w 0x230c3e2892301c6 0x1d943e4812d091a 0x1e5458586050fbe 0xf3458f83548e2b)) (q (w 0xc6438a84cd078a 0x1f2458e87cd13ae 0x4fc3ed84530eca 0x3d4086413f8f2a) (w 0xc403782f68e2b 0x50406089750e2a 0xbec20d84d10f8a 0x1d943e4812d05fa)))) (q (q (q (w 0x1c5606e87950bd2 0xbda461c06f0219 0x30442588ab1102 0x1c54246812d07da) (w 0xbdc1f8867c8183 0x4dc086804f00f2 0x1f1449180e3161e 0x123406e812d0182)) (q (w 0x1df4027c7950e2a 0x1f02060c453027e 0xbf422980c107fa 0x118c1fe40c185f2) (w 0x1d9458287c8827f 0x19f402787c08cfb 0x1f6c3b287c908d6 0x13c567877c809f))) (q (q (w 0x2c52027c7db0f2a 0x13c060840b0632 0x1f243ed8b050f82 0x51c09c404f8eca) (w 0x38c24687ab05a6 0x2364491841b0fbe 0x17a409682fd05f6 0x4b63b287c90f2a)) (q (w 0x249233ec5571635 0x176444a47158476 0x30c47887c11103 0x1f2417e829b0fae) (w 0x4b43e2804f0eca 0x2daa455c7950182 0x304455863b0bb2 0x1e54027823b1682))))))) (q (q (q (q (q (q (w 0x2ae43e4467d8cfa 0x37444a47958eca 0x19f43be85db1632 0x3043b287c90f9a) (w 0x19f609687c5009e 0x2bc23b2c7950f81 0x175c3b287958632 0x4b43e2867d009e)) (q (w 0xaf4139404f8182 0x4b61f9842c8183 0x19f61f984b50859 0x17442818b3d09f9) (w 0x3545af47658b82 0x13c13d87aa8f9b 0x22ae3008272912b 0x1022489c5fb1225))) (q (q (w 0x20fa491c47d0bb2 0x24a2492c47d0cbe 0x7dc0c449d78c02 0x2c1629f87c69573) (w 0x9b2585c0750699 0x643784b0f9076 0x2c4e3f68015001e 0x10ac216833f1565)) (q (w 0x83c2c84ab38bfa 0xe1c21b8362962b 0x29662fe8a58870f 0x2c6615f82c1111d) (w 0x1f1a58ec03d0311 0x34433d47c789d2 0x118c4804b1f8192 0x11dc1f98b669203)))) (q (q (q (w 0xa5e14b81169657 0x2cf61e883d70029 0x77a566c2d71599 0x18dc31981fd0526) (w 0x9433d83869683 0x95431482570c4e 0x1e562ee879496bf 0x2b0e2fc83f31585)) (q (w 0x22f25b3c297026d 0xa9431448bd8c0a 0x8fc014848a96d3 0xfec12b825b0476) (w 0x1f1e29e87c68917 0x5ea43ec47b10f9 0x19dc34b80e713ce 0x18b25b5c6ab0d4e))) (q (q (w 0xf042c74b7183d6 0x2dc412a421b8436 0x1342104b71854a 0xcb25b9c0e704da) (w 0xc8c20e4b75873e 0x2de62ac89a096ef 0x2925bdc5390e4d 0x18c513415382a6)) (q (w 0x5400c815896fb 0x9fc3994b7f801e 0x2e0e1f68b329703 0x293a5c2c68f1365) (w 0x114c2664a4f89d2 0x2e260a188f4970f 0x2e2e32e85cd0865 0x25625c6c48d1281))))) (q (q (q (q (w 0x195a4acc16102ba 0xef400a4b8f8bee 0x2e04153872a9723 0x1cac0ad815f04aa) (w 0x15d42cf4b939702 0x177418c8410972b 0x2e660618258972f 0x9625cdc38d09f9)) (q (w 0x2e760ad815f019e 0x1caa454c29b1151 0x9625cecb81173a 0x2e04395815b02be) (w 0x24d60618934973f 0x51c17a829b04a9 0x2e04395815b02be 0x2e8610f8733057a))) (q (q (w 0x1c9c5d1c2830e65 0x26ee57c8ba11376 0x2be60a484b109b9 0x1ccc4dd828316f5) (w 0x289c03182f29377 0x30c14187270a72 0x1fc0864ba1973e 0x26ec5d08732974b)) (q (w 0x57c0ae826d01c6 0x1cbc13d87329377 0xec4270472f9376 0x17ec1668ad89377) (w 0x1cbe2f3872e9743 0x1cf25d3c32306a1 0x2dfa39ec5d9173a 0x14a44c14b7f8e9e)))) (q (q (q (w 0xc7403c83509307 0x2c1e0778b06973b 0x10ac44e83f31721 0x56407b88b510ea) (w 0xcd428c8b9d160e 0x1d043a785fd09d2 0x17944ac41598e5e 0x17a4136474f8a5a)) (q (w 0x1cbc07a874092b3 0x14dc0ac87469723 0x51c5be810c82b3 0x57c0ac8b990e8f) (w 0x5665c0872b02b6 0x5660ac82830e4d 0x2e7c06185310e8d 0x5643a582830e4e))) (q (q (w 0x25820accb910e66 0x14ec43a89f50b9a 0x57c12a873d0536 0x1cac397874102b6) (w 0x2e440ac85251702 0x12cc25c8b7e8e8f 0x18dc43f8653072a 0x954288829b0aea)) (q (w 0x5840ad815f02ba 0x5642928b810e56 0x1cbc3a085f90bca 0x1d2c3a787590c26) (w 0x2e4c3aa873d0e8e 0x576067887882b3 0x1cca0b0cba316f5 0x289c0318b9105e6)))))) (q (q (q (q (q (w 0x1c9c0ac82590186 0x2e04395815f1746 0x1b7a0acc16102b6 0xbfc36b415b85fe) (w 0x58617f86da82bf 0x1b72273c2ff09cd 0x198459b42ff85fe 0x1b5e2948a5a8ca7)) (q (w 0x262a36dc5dd15e5 0x180457a46dd8716 0x1c9e2ed88928dbf 0x26b21c3c547070d) (w 0x149c45b472b8a5e 0x1cbe236882c8a4f 0x25ba399c65f1329 0x151c37a473d81ba))) (q (q (w 0x17c62f8893e8deb 0x2a0a3a0c5f516e5 0x17d4587474786ca 0x14742e285208e97) (w 0x14862958a768a3b 0x28a2293c5eb0a4d 0xdf4516474f88da 0x1d662368a708eab)) (q (w 0x21e2416c0b31295 0x5cc27c489382e6 0x233245bc52909ca 0x81414480ab1462) (w 0x9b40dc825904aa 0x6542f9823b11be 0x79412a48cd82b2 0x65411d88cd0372)))) (q (q (q (w 0x233400f8258919b 0x6ec12f804f0476 0x13940ca852b119b 0x24fe290854902e6) (w 0x9624a5c1610b71 0x564571496182f2 0x262e32f88ca92df 0x108a4cac19504d9)) (q (w 0x17ec50e49ad8722 0xa24145826893eb 0x23ee47d85108517 0x1daa50ec207040a) (w 0x289e3ce88030a42 0x28a63098661171d 0x1c02516c80f14ad 0x1dda52bc0f701de))) (q (q (w 0x240704a5b8a6e 0x1b8c24e40098022 0x37c54d4a718d52 0x116c1fe4a77881a) (w 0x56433d896f06c6 0x394121826c9507 0x11b447b83fc9537 0x2b8e0f1817c91ef)) (q (w 0x1ea257ac14309a9 0x1e6a587c5e30bd2 0x2bda59bc5e70bd2 0x162432e4b738ab2) (w 0x235e46b896496f7 0x17dc29185511289 0x3c00c801a928b 0x137200dc721002a))))) (q (q (q (q (w 0x82c2d149bb9376 0x16a45774b7d8406 0xb4c4a74b7f8b5e 0x168c0f386f4929f) (w 0x1240754b818b3e 0x10aa075c26b04d2 0x10aa5c7c05b00be 0x2aca5c8c05100aa)) (q (w 0x5c00584ab01f6 0xe0c2ae888e9727 0x2e660ac84f909ee 0x2e762fe83351291) (w 0x1922585c31b1615 0xcb25cfc60b0932 0x27b426d4ba38da6 0x126424d888e93db))) (q (q (w 0xf540074ba982b2 0x197c4fa4bab87b6 0x134c1be84d0975b 0x1f0e0ac87c2975f) (w 0x19aa4d2c1591349 0x564003466b82b2 0x19be0ac866e800f 0x19c233dc1590cf5)) (q (w 0x56433b467182b2 0x1aae0ac86aa8cef 0x1a9a356c1590d59 0x56433a46a782b2) (w 0x1a8e0ac86a28ceb 0x223a0e6c1590399 0x56450d488f82b2 0x27fe0ac89fe9437)))) (q (q (q (w 0x2c62573c15915cd 0x5642454b1982b2 0x2d7e0ac8b5e8917 0x2daa58fc159163d) (w 0x16ac482415982b2 0x24162ad85a48b57 0x1aaa527c53b149d 0x14f428d4b6b8cee)) (q (w 0x1da20d2c4e9034a 0x19fa5d8c7f502e6 0x19dc34c467f8cd6 0x126c3274bb382f6) (w 0x3c00a8708976b 0xd8a5dbc8070032 0x16d42884bb98cf6 0x2ef60ca8bbb84da))) (q (q (w 0xfd430080fd0859 0xe3e1c789ac977f 0x18ca4d6c17304b1 0x2f06309890b0b76) (w 0x2f0e2f185e51035 0x45a0d1c1650345 0x219a05fc0bf089a 0x113607b8b8f1722)) (q (w 0x2eca433c0f913ad 0x275e12a8257004a 0x2e3e0fe81f305e9 0x15f432483a10b3d) (w 0x22163378884978b 0x2f1e0e781d70571 0x17f40d3833f0a3d 0x124c24786d89793))))))))) (q (q (q (q (q (q (q (q (w 0x2f362f689b09797 0x2f3e23880cf122d 0x102a5e8c2d70cb9 0xd325e9c31b01b6) (w 0x2f5618d840b005a 0x153c2aa85d70c69 0x2f6623183fe97af 0x114c2318423103d)) (q (w 0x14ec5a84bdb8a9e 0x2d462a9854f0bba 0x153c2aa85d90c69 0x82c33a86c097bb) (w 0x168401183fb1472 0x6fc39d84fb0b4a 0xa9414f89a111ce 0x13ee0b98559133a))) (q (q (w 0x154428d805f0a31 0x1b341964bdf8aa6 0x6541344be18db2 0x2f960ca81bc97c7) (w 0x17945f1c23b17c5 0x2cee0618b3a97cf 0x26fa41ac6051069 0x2aac3d249bf8286)) (q (w 0x2fa62a88b249557 0x19241e2848d09bd 0x15dc3028beb8b46 0x17942978be91046) (w 0x9ec3d24bed8ee6 0xf1c2488b1917df 0x168c324855f0ac2 0x15dc30288351302)))) (q (q (q (w 0x179429787d50a8a 0xff40138a82906b 0x65454d80e70792 0x13341f188271082) (w 0x12343fd87a51056 0x195432c85f90bf6 0x2edc5ed88351046 0xba45eb881f17da)) (q (w 0x155410f87ed05de 0xdd41b8836b0aa2 0x203c17287d50a8a 0xbbe2f282f10ee6) (w 0x153c420c3190a09 0x2aaa4c0c5dd0aa6 0x15442aa86550bf6 0x19c454b4aab8a5e))) (q (q (w 0x65c06285b10792 0x6e412d82550b46 0x62423e801d176e 0xacc319829b0f1a) (w 0xdac2aa81d317ae 0x153c2a2837506e2 0x17943b9852f0faa 0x2a5e2bb816b0bba)) (q (w 0x207c302815717d5 0x55c41a8bb682af 0x208c2bb8a97103e 0xbbc4c0816b1556) (w 0xdc41b5821f0bca 0x74c11b82e506ea 0x1dcc407852f03b2 0x1584447415785e2))))) (q (q (q (q (w 0x20d613f878c85df 0x1afa54bc3231305 0x6545f74aab81aa 0x14ac10f81730372) (w 0xa0c41a81570ee6 0x20d62ac8ada82af 0x19525ebc0c3172d 0xafc0ac4bdb8bee)) (q (w 0x2e8e33d8ba297d7 0x207a4d7c5fd135d 0xc8c4844bed89f6 0x2fbe2ff852304e6) (w 0x146c40785bb09fd 0x6fc0c6816b02e6 0x154c2a78551037a 0x13fc58e84fc97e3))) (q (q (w 0x2c762a9854f03a6 0x14e45f9c2830ee5 0x2f7c13d81ae97eb 0x5ac40784ff0b76) (w 0x7640c681b911ce 0x6be2a987730a9e 0xa6c178863517d9 0x28b411d817304aa)) (q (w 0x16ec2ff8b1d0f4a 0xa0c3b981af0a36 0x15442aa821f17ea 0x15141ba837106d6) (w 0x55c40b85530a9e 0x3243f641af849e 0x1a045ee866f163b 0x7c27d8067103e)))) (q (q (q (w 0x15140b98893037e 0x13ee3b985250faa 0x13ec340c53b101d 0x13ee3b988170326) (w 0x5b40b882c117d5 0x6e447382691536 0x14943ea854509f6 0x13ee11d85e90ee6)) (q (w 0x25c27d89af14f1 0x15440e9821f046e 0xdd41b8836b03b2 0x1e9441188170aa6) (w 0xbc4174827b17b6 0x205c17285510aaa 0x16e20ecc1af02ae 0x43c09c42378c86))) (q (q (w 0xfac20f80b1091a 0x1a021b8c5ef01ca 0x7640c681b902e6 0x55c40b821f0ee6) (w 0x107a0ecc1af0a4a 0x17dc56c44fb81ca 0x6bc29f81d88d03 0x9fc3c68157102e)) (q (w 0xec05a830282af 0x6be44284208077 0x19c422e846f0db1 0x15542ec863283b3) (w 0x16ac1344bdb8a9e 0x55e0ab87ba97bb 0x99a555c0db1555 0x13da5efc9830832)))))) (q (q (q (q (q (w 0xd4a5f5c1e903da 0x180443d4bed80fa 0x19ec3694bf587da 0x221e337888697ef) (w 0x2552033c67f00cd 0x1a9a33fc32901ce 0x116c31249558d2e 0x38c5984bf98c0e)) (q (w 0x2cc61f1882b07fe 0x22125fdc0f50855 0x17c5a74bfd8192 0x1bfe35686fe969f) (w 0x2bda5ffc57b111d 0x189a600c55902e6 0x5ac12d4c038c0a 0x301e24a84cc980b))) (q (q (w 0x30262ae855b111d 0x622605c16b0a09 0x8f412a4c0d8072 0x125c2c08648981f) (w 0x5d418684f89823 0x65c19489829827 0xe7c5bf841a982b 0x293e2fe8a4e982f)) (q (w 0x306635381930ce1 0x2fa260dc5d70c75 0x18925f4c66305a6 0x189a60ec607086e) (w 0x2f6a60fc609053e 0xa6c2114bdb88fa 0x30861ff825708a6 0x167a611c1e5111d)))) (q (q (q (w 0x11a426a4c2583ce 0xdf42cf4c278792 0x243a1bec55f0c4a 0x19c2487c57712b6) (w 0xf8c47b4c298042 0x30ae13f87ba91ef 0x1f0a616c5c110f5 0x3082617c25b02da)) (q (w 0x308611d854f07c6 0x30c661587d70f19 0xa6c31a85bb1859 0x33c61087fb1862) (w 0x2f6c3f6827b0f4a 0x1e342a785550cca 0xafc5f14bdb9856 0x1d0433b883302b6))) (q (q (w 0x15141f180c90b72 0x9411d85e30faa 0x215c3f64c2182e6 0x18140b9880f1842) (w 0x7ac5f980c308a6 0x18a43eb862704aa 0x2f6c40f823b0c0a 0x9ec3d28c2b0f1a)) (q (w 0x1e345ed881f054e 0xd240864c219856 0x1f5c22980c309b6 0xa9c21581550c52) (w 0x30843fd84ab01ea 0x207c302827b0f4a 0x30ac3c687bb17b6 0x63428a4349900e))))) (q (q (q (q (w 0x201c5f487ba97b7 0x14421a4c3491046 0x2fa64a088078b5a 0x2d4458e4c218aee) (w 0x5cc0b6880f02b2 0x15143eb8255004a 0x2c7611d85e70faa 0x224c1b8817102b1)) (q (w 0x1f542a2812110f2 0xafc15e823b0bce 0x275426943718582 0x151415186ad06e2) (w 0x1e341a484950faa 0x208c16082bf1856 0x5640ca8a9a86e3 0x940b9816d102e))) (q (q (w 0x15143eb8255163a 0x275611d85e70faa 0x64c1f5801d16d5 0x9b420f86bf0546) (w 0xdc407180ed01e2 0x12542f387d50a8a 0x8ec3dd81470692 0xb0415f8c2b0f1a)) (q (w 0xafc4ea43719046 0x1e3441183710582 0x5cc5cc43719856 0x1f542a2853b101e) (w 0x275609187d68d7f 0xc8c1d386bf0a39 0x23642d6860d102e 0x19345f1818d031e)))) (q (q (q (w 0x237c417864f179a 0x154413d87a506e2 0xd2441184950bce 0x1dcc3dd8c2b0f1a) (w 0x1eea1b8c7bb0506 0x2ddc4a246bf84f6 0x1d4c0e9818d04ca 0x2923a9c55303ba)) (q (w 0x30ac3c6482380fa 0x6543a98816928b 0x26064c0880e8ea7 0x954242816b02e6) (w 0x198417a8bc10536 0x153c1ba836b0aa2 0x1dcc1a484c302ae 0x2c76073867082af))) (q (q (w 0x1f542d183cd00cd 0x11ac1a44b518692 0x13344fe862896ef 0x1d2c073867b16ee) (w 0x179c3ea85451536 0x14ec5f849fd8692 0x6540db81b5102e 0x26740b8880f13fa)) (q (w 0x1afc3d2823b04aa 0x5c45a841b7928a 0x83407381bd0372 0x27fc54d874b0446) (w 0x18fc2f385450ea6 0xdc435f87a5128a 0x251415381b68ea7 0x2d464ff8b5e93fb))))))) (q (q (q (q (q (q (w 0x144c28a85ad041a 0x19fc54d826d0832 0x17dc40b8be3032a 0x124c263865d16e2) (w 0x15442aa89fd091a 0x18fc2f387d50a8a 0x1afc3d289450476 0x1ab24fec34906e2)) (q (w 0xa7c15287530a0e 0x6dc22b83c706c6 0x151426884d3175e 0x1e9411d85e70faa) (w 0x6de1a489450d7e 0x16b4106892b16a1 0x9b420c85130a2a 0x2f8c0ca867f1536))) (q (q (w 0x124c32e85f7102e 0x207c4fe81b7091a 0x1eec169814702ae 0x1f542a285510aaa) (w 0x1dcc11d863f0bce 0x1afc3d28349128a 0x66c33f415786e2 0x8241068510836f)) (q (w 0x55c14187ba86e3 0x3ac003868a82af 0x23040a187208a0f 0x30c345c1410692) (w 0x1c840a888c08ea7 0xd243a984d3079a 0x1e343eb80f50186 0x1eec35f87a504fe)))) (q (q (q (w 0x205a390c1570ff6 0x15440c68195135e 0x306c40f45518aa6 0xdac2aa8485054e) (w 0xd24261854f06ea 0xdae0b9880f0536 0xfdc11d80c304b2 0x153e3908c2b0f1a)) (q (w 0x1e942a7868b120d 0x13321a4c3490d7e 0x6244c0454f88ca 0x74c06180db1126) (w 0x23320e9c7730f1a 0x203c2a9c17309ca 0x1e942a881d31666 0x151443a881704f6))) (q (q (w 0xd243f683ed0f76 0x1e343b981570ff6 0x55c3fd80f51856 0x95a0e9c7bb0506) (w 0x8ec067887906d6 0x30ac3c6827b0f4a 0xd263b983f70f76 0x16ec20783450219)) (q (w 0x10ac21687bb028e 0x12341a487ed07da 0xd160e981570ff6 0x2aac08b8059026d) (w 0x1eec0a3834501aa 0x7741a487ed0856 0x12340ab87fb06ea 0x3d43dd828303a6))))) (q (q (q (q (w 0x19c20abc1570ff6 0x14e40ab41d381a2 0x168a0abc7bb17e6 0x1340de41dd874e) (w 0x168a1a2c32d008e 0x271a1a4c3ab0742 0x182c5cf85b90afe 0x19bc35486a1015e)) (q (w 0xbe41a286cb0da6 0x12c45d6436b8096 0x151601481be86eb 0x1b4c1a28b7503b9) (w 0x20ac20d804b0cf6 0x2dd22a8c3e30bce 0x3942a8455597ee 0x19ea345c8951056))) (q (q (w 0x197c4d346a181ce 0xc4421b8a7c8d7f 0xff2390c6c706c6 0x16e23a9c30b149a) (w 0x9162a681cb048a 0x29ca3b9cb750835 0x15245dc478d88b6 0x1e960ca85211536)) (q (w 0x1ecc3c983750f7d 0x6fc101819e8f77 0x1340dd419f8376 0x1fb62c2859e8fab) (w 0x2e7a3fdc2d31451 0x180c324480f8bce 0x182431348178c76 0x233617c896e903f)))) (q (q (q (w 0x6545f28ae30375 0x24ae33b8ba30d32 0x25160dd8ae30379 0xb124c0cb950cb1) (w 0x8c4b749af841a 0x27f600c8716938f 0x21dc52383a7111d 0x23dc1b14a2985f6)) (q (w 0x293624c849b0c0a 0x29ce007801513f9 0x28a24c2c3a71309 0x28a643b896d041a) (w 0x394555c2770f25 0x5bc53f81b896a3 0x183413282c10d56 0x2aac3248bb50b5a))) (q (q (w 0x19dc33d8363074e 0x106c025889516a2 0x29fe18683e30bce 0x11743bd882b0702) (w 0x2d7e1f1840107fe 0x242a4fec00f13f9 0x2dde2fb858905c2 0x2be63df865f15f1)) (q (w 0xffc2298b958f7a 0x24f43d983e316be 0x15dc345836a96bf 0x106c41585a3074e) (w 0xdae18683e30bce 0x1e443e584a313f9 0xf74387822b06d6 0x257c27089bb078a)))))) (q (q (q (q (q (w 0x1e3c4518665169a 0xdae0ab827f0f0a 0xe042298b5f127a 0x1a2e1f1840107fe) (w 0x1c12287a51745 0xd842a585b9015e 0xc34345854d06be 0xffc2008381112a)) (q (w 0xf8c2f3841b0096 0x2d444b740af9056 0x225402583810ef6 0xf8c2f3841b1056) (w 0x14ec546851c848b 0x1e4c13281950f6e 0xc8c3bd87b504ee 0x6341f185e70836))) (q (q (w 0x8c014835f8376 0x1eca122c82b048a 0x1b440ad468b972a 0xd7421c832d0b72) (w 0x914229868a86bb 0x27f60be81b8848b 0x6544b780290375 0x24f41224a8d938e)) (q (w 0x2bc1f183ff0802 0x8a42b4859e848b 0x2d7e13d877896a3 0xe9c5da4b9584fe) (w 0x994131835d17c2 0x179c4b780290376 0x12c0728a8d138e 0x179c20d8b950702)))) (q (q (q (w 0xc421aec82b07c6 0x2d324e3c6990d8a 0x1e143c787910962 0x114c44a835d04fe) (w 0xffc2008245127a 0x1ee2057c0af07c6 0xd763c5824584fe 0x64444740af815e)) (q (w 0x8c2a24b95864a 0xffc23280ae8a8b 0x6b428f40af87c6 0x29142ab8a64975b) (w 0x3340ec4a458846 0x7641cf898483b3 0x2bc0558453112a 0xf8c2f3841b0096))) (q (q (w 0x1a9a4c2c5db1056 0x192415f85ad1512 0x80433883a7176a 0x261446880cd03b2) (w 0x2bc05583fb112a 0x20ac1f1841b0096 0x55c39a85e7148e 0x7c012835e930b)) (q (w 0x2d442d1435f9056 0x76437b839f074e 0x22541af867b08de 0xf8c20d804b0156) (w 0x26142f38a471056 0x29521afc0af0c3a 0x11c43de4985803e 0x9dc3c9835f14ab))))) (q (q (q (q (w 0x2254066888486bf 0x179c20d804b0156 0x6fa544c82b07c6 0x2be25a8c01f004a) (w 0x295652a87b308a6 0x2be62a6854b0b71 0x167a1afc35f14a9 0xd7a5f1c39f074e)) (q (w 0x22121afc24f04fe 0x2fc62f3841b0096 0x2d0c4c84bf3912a 0x306e0318b3097ef) (w 0x2fde41580e317ed 0x19ec3638a7f0621 0xd7c1fe80270156 0xf8c20d804b112a))) (q (q (w 0x179c12780af1056 0xd5c5d14a7f8f72 0x2f9413288af14fe 0x52460d8bf7037a) (w 0x106c0258bf30f66 0xff401388950bce 0x30c41580ab06be 0xd7e1f1824f015e)) (q (w 0x225441583e317e1 0x88611086a6915f 0x20721afc27f06bd 0x2ff253fc54711d6) (w 0x9c5d14bf181a2 0x2fde1af877a97e7 0x2ff60b681e504b5 0x19341d3860b06c5)))) (q (q (q (w 0x22544424c2b8c9e 0x13a429d8502910b 0x264a616c5d70612 0x2e7e1928577173e) (w 0x1ed45cf8c2d0f6d 0x9640b581730bce 0x106c44a88af047e 0x10041c085e7148e)) (q (w 0x25ba616c3e307fe 0x39443c8c3182e6 0x20ac2f3841b0096 0xf8c1ff84010702) (w 0x30b644a8c2d1867 0x1a9c34e8941033d 0x16c411e81e50406 0x96412d81bf0376))) (q (q (w 0x5c40118879186b 0x106c0258401185a 0x179c523882b07c6 0x30b40678bf6985b) (w 0x11dc5394c2d97ee 0xc2c1b5895f1592 0x228c332878b0c3a 0x24aa539c1570f0a)) (q (w 0xc441ab8b3100c6 0x9c33d86c714e6 0x106c025889507f6 0x20ac05583e30bce) (w 0x30b405788a316be 0x8ac2a846c786be 0x7641928b430e1e 0x106c02580e3112a)))))))) (q (q (q (q (q (q (q (w 0x30c3c583e30bce 0xff4066882b0156 0xd7c1f180af0d8e 0x21e40b88c328d8f) (w 0x30ce13d879e9663 0x19340af82890d4d 0x18dc30185b90562 0xa6c5cf8c330bae)) (q (w 0x96412b817302da 0x106c44a88af047e 0x10041c084530cca 0x179c52383e307fe) (w 0x5c40118c34973f 0x106c0258a47173e 0xf8c200882b0bce 0x193a5cfc8951662))) (q (q (w 0x2740334c358afe 0x2ba261bc1bf013b 0x5b44194c39857e 0x33c5cf48338476) (w 0x1e725cfc6c7185a 0x22545988c3b84f6 0x20ce0b98832987b 0x1b1c5cf80cf1879)) (q (w 0x26145d146c7985a 0x99413085b90a16 0x25b443b83a716be 0x1e3c0558bf70c0a) (w 0x12c1af8895015e 0x20ac1f185e70836 0xa7c514435f8d8e 0x95c3de850b88b6)))) (q (q (q (w 0x5c40b688af047e 0xffc20083810836 0x28a25afc5e707c6 0x8f43de845b054a) (w 0x106c5af825904b6 0xffc20083810bce 0x9ec3d34a2987c6 0x8fc12b850b16bf)) (q (w 0x10041c085e70836 0x142e51483e307fe 0x28a62a488771039 0x1a740cf845d1729) (w 0x67e1018bfd0d4e 0x9640dd81bf047a 0x106c02581710046 0x10041c0882b0bce))) (q (q (w 0x142a34ec3e307fe 0x22bc11f825902da 0x179c51488950d3a 0x106c025889517e2) (w 0x142e2f3882b07c6 0x2cc234ec08700c1 0x1b1c1af850b019e 0x1cac5ba435f912a)) (q (w 0xff4266837b12de 0x225433d84650da6 0xf8c2f3841b0096 0x142e544882b0156) (w 0x30ac30682290d59 0x284413284610c9a 0x945a881bb07fa 0x2a24285801f004e))))) (q (q (q (q (w 0x106c4158895015e 0xd7c2f38a4707c6 0x1834144864c803f 0xf8c478801e8a17) (w 0x5c4618401f86be 0x15421afc381112a 0x88c22e81b9172a 0x19c44b78beb0d4e)) (q (w 0x12c1ff84010702 0x20ac1f185e70836 0x96411e85b504b6 0x6ec0cf81be8aa3) (w 0x96411e85510046 0x10041c0889506be 0x179c20d804b07fe 0x16e20cfc82b07c6))) (q (q (w 0xc94308835f82b6 0xc444c986c10d8a 0x5cc4c7845d053a 0xc11f825904ae) (w 0x10041c08895033e 0xf8c2f3841b07fe 0x67e13d87b88007 0x2bc00185518f46)) (q (w 0xb3439a4003803e 0x55c2fd890b159a 0xb3439a82d68c23 0x88c35342d782ae) (w 0x116c36c46c78452 0x89c110445b88da 0x80c03381ba8443 0x225433886a70442)))) (q (q (q (w 0x11b614f8c0e844f 0x22be30482a10c55 0x76204ec09d0379 0x2ac4424a118f16) (w 0xe54480029453 0x16e204ec8950139 0x63c3534acd8c1e 0xe044b74b318372)) (q (w 0x1baa5cfc3ff0802 0x1412146c439051a 0x21e221cc5d70c62 0x2e7a5f5c0d102e2) (w 0x2fc65f583e31126 0x18b25fbc895186d 0x116c54183fd0706 0x33c5f8445b8ce2))) (q (q (w 0x2a0e07380e5112a 0xdec04e81411835 0x7640ca83fd12de 0x106c5d1892b010a) (w 0x19c434383e30bce 0x225441580e701ca 0x1a1e2fb894e810b 0x2b325f8c7850f12)) (q (w 0x2b362bd86a70482 0x2ff60718b430e45 0x202c3c2885b1011 0x2a0c1b5868a981f) (w 0xdae00f80031056 0x306e13482910b71 0x30b612081b509e2 0x11fc4f2827f14e5)))))) (q (q (q (q (q (w 0x2bc0618bfd08ee 0x29ce001882b1506 0x1ecc5fec27f0f09 0xd74539836a9863) (w 0xc4158a831862 0x6540e389fc86d7 0xd6c1c28ba3010a 0x179c20d896f06ae)) (q (w 0x39433b869907c6 0x21641580e7112a 0x1baa525ca4b0f15 0x98c0be85b90392) (w 0xc9404e8bf702b6 0x292c0ec839f0752 0x114c094845d0246 0x179c20d808507fa))) (q (q (w 0x19dc34c867b07c6 0x20ac073889501ca 0x9a4147812e810b 0x26411082410516) (w 0x2e8c495819500ce 0xfec4b78357070a 0x1a1a04cc8950ce2 0x1e3c30981298cc6)) (q (w 0x9fc19287910f12 0x2641fe8a5503b2 0x2254042835d1862 0x2a0c05780e701ca) (w 0x20ac1f185e70836 0x472042c003003e 0x11c41f1878d0c0e 0x65415489fc823b)))) (q (q (q (w 0x2641ab834508b6 0x11c41fe8a0112de 0x106c54180af010a 0x19ec36983e30bce) (w 0x225407286770d32 0x216001882b01ce 0x6e42a4816f1599 0x65429084e50f4a)) (q (w 0x39407386711746 0xf8c2f3841b112a 0x21418580031056 0x4be1cf81dc8133) (w 0xf8c2f3841b0132 0x29ac09781d88133 0x2bc042809907fa 0xf8c2f3841b1506))) (q (q (w 0xc41580e501ce 0x30b457b4099912a 0x8a42a485990d4e 0x19c45d185211466) (w 0xe74115836a8393 0x106c042830b0392 0x39407383e30bce 0x26444a80031056)) (q (w 0x51c42f87908133 0x114c52a8c3104fe 0x7c541809907fa 0x7e001882b07c6) (w 0x11c4500812f06c5 0x39444a80e70cf6 0x106c397811d1056 0x189204cc3e30bce))))) (q (q (q (q (w 0x4be134811d8b62 0x280450386c70131 0x19c4042801f08e2 0x2bc07380e5112a) (w 0x334001882b1506 0xc4158a83015e 0xa00fc9210007 0x9c514408588ca)) (q (w 0x50c03340998096 0xd5c1bd892b099e 0x12c04c889512de 0x2ac1fe841b004e) (w 0xc1f185e71056 0x266042801f015e 0x2dd403381c917c9 0x13442668143073e))) (q (q (w 0xc3433d86d31512 0xc44a808507fa 0x7c05780ab0132 0xf8c2f3841b0096) (w 0x11c3ea40039056 0x12402181ba803f 0x2ae200fc01f0842 0x2662828085806a)) (q (w 0x2be2fd82cd13d5 0x18da0e4c79f0f6a 0x72630981c90bae 0x8fc11e89a50a21) (w 0x1e840b8816d0b6a 0x17dc2ba825b04ae 0x27ac32c829b0bf6 0x9ec3d441c98392)))) (q (q (q (w 0x1eec16581c903bb 0x1ef20e4c48d112a 0x114c0e4822196be 0xdae332880a8393) (w 0x20221c2c7bb0cc2 0xe1441287bd0cc6 0x15441f183ff0392 0x198432f87b28393)) (q (w 0xe141b587be870b 0x72606781c886d7 0x184c33089130f25 0x116e4fa87928753) (w 0xf8c2f388f10391 0x52426e41c98006 0x125424687b308bb 0x9ec5a6879c899f))) (q (q (w 0x133e24a848d099e 0x22545c083c513d9 0xe0424d8499091a 0x5241f183ff0802) (w 0x96a343c4950f66 0x16e2397c16d0546 0x15dc5d4815f047a 0x1b64343857f0c82)) (q (w 0x10041c0872f0f72 0x126424d83e307fe 0x30ea343c5e7112a 0x114c26786870cca) (w 0xc24a83e307fe 0x72611080cf0392 0xc341c3823f0cf5 0xffc200873b04b2))))))) (q (q (q (q (q (q (w 0xe940d744cf82e6 0x964267830d047e 0x5cc44a83e30802 0x7240b9801f019e) (w 0x6be00183e30bce 0x2e7c058c0e50161 0x95c3a08beb023e 0x7261f183ff0476)) (q (w 0x9ac0ca86431295 0x33c0e444cf84da 0x5720e4c1af112a 0x6bc0e4815d82e6) (w 0x14520d7c3e3131e 0x15dc1af41c9832a 0x1b1434c435f8c82 0x1244e389448c83))) (q (q (w 0x41d284210086 0x1eee00089930d0f 0x264a3eac27f1555 0x13f242fc027112a) (w 0x31c0ec49218b96 0x252e13d877a9257 0x271e0d787d50ef2 0x17ec16f89eb0ef5)) (q (w 0xff24fac7910ef2 0x2d343bd49fd88ca 0x114c2468a298f0a 0x262a519c3e307fe) (w 0x295646885f70b12 0x1eda4e0c0e51381 0x216c42c873514aa 0x1efa52ac1570bb6)))) (q (q (q (w 0x2a0e52a8a73969a 0x2a0c405885b0f65 0x29c41d283ab0392 0x2a0e24688951496) (w 0x8de12182371381 0x6ec19682630841 0x16e433d80290046 0x126c1f1815b046e)) (q (w 0xa401181ba84c7 0x6fa544ca9b0cf6 0x2ea401480230452 0x98c11b860d0cf6) (w 0x2a240c7819502b6 0x1b5435483630d96 0x126c44a83e30f76 0x179c5198a83048a))) (q (q (w 0x10041c084530876 0x1ef2131c3e307fe 0x98c519c78f04fe 0x2a0e13f87be84c7) (w 0x64c023c0471289 0x64c02384209573 0x11e34a866f01ce 0xcb2566c56d0311)) (q (w 0x2a243648b5f832a 0xc4434d86c11572 0x1a6e1ac83610e42 0x1a6a364c5571815) (w 0x1c8601388950bce 0x15d42da8a3b0cb1 0x2dd60ca81c90a26 0x108405580e712dd))))) (q (q (q (q (w 0xf8c2f383590e42 0x9c0d78003112a 0x2a6c5af84208e43 0x11c367800501ca) (w 0x1c8424e86e30dca 0xc44a83e30bce 0x25ba390c027035e 0xe9434384210156)) (q (w 0x1272390c72106ae 0x2a0c3c84b5f8d36 0x22541f187209507 0x55c1644721804e) (w 0x77e0ab81de8593 0xb1a044c1570111 0x55c46742c782ae 0x26360ab898c919f))) (q (q (w 0x186a468c15711a1 0x55c007461b82ae 0x226e0ab889a801f 0x524d5c1571355) (w 0x55c00c401582ae 0x1f2e0ab87ca8033 0x922537c15714dd 0x55c5a0424982ae)) (q (w 0x2cf60ab8b3c9683 0x2f425d5c1571755 0x55c0d14bd182ae 0x68e368832c82af) (w 0xd1412086970d8d 0x1a5e36587411572 0x9c1f1804717e6 0x126c3c580c71573)))) (q (q (q (w 0x1b542b185a097e7 0x56c0af86a70d8e 0x8dc0c78647057e 0x91455c8a9b1382) (w 0x126444a83e317e6 0x179c13187210936 0x1a2c42d8bf082b7 0x114c541861306d6)) (q (w 0x6bc131872107fa 0x18744e385e70006 0xe940ec423787c6 0x6545ba8a9b0cfe) (w 0xff42298a4b046e 0xf8c1b58a830e42 0x98c24688950bce 0xc0d7861d138e))) (q (q (w 0x2ac44a8a10846f 0x9140ec472181ce 0x108405580e70e42 0x6bc13188950bce) (w 0xff400182370936 0x7661f1861d138e 0x1aac17f860d1405 0x288c11486cb0da2)) (q (w 0x1c860008b51065a 0x1c8402386971745 0x8dc24d88950bce 0x9140ec841907c6) (w 0x6bc30e89c704c6 0x6bc13180c70006 0x28a4001861d138e 0x12341f183fd08a6)))))) (q (q (q (q (q (w 0x1b1a0ecc003035e 0x167c2d2835f0482 0x1a5e1b1837b0706 0x19c433d8721848a) (w 0x225401380ab0cee 0x1a5e3c5869690b7 0x19ec338867710b6 0x56c21080ab01ce)) (q (w 0x179c1f181d9004e 0x6bc4e38263112a 0x8dc24d84990c3a 0xf8c390415b8006) (w 0x2a2411b849b0932 0x225433f86770ce2 0x56c0ca85e71536 0xc0d78263004e))) (q (q (w 0x19dc34b861d138e 0xf8c0138a890ce2 0x12640d78263112a 0x2a6c00182370936) (w 0x271c0ad81950cfe 0x24aa0ecc5e70c3a 0x19fc0ec83fd06ba 0x8dc24d815b032a)) (q (w 0xc2f383e304c6 0x18744e38895035e 0x7661208c1a82b7 0x167c2d282070b09) (w 0x19ec1b1837b0706 0x56c24784950926 0x9c02386f90006 0xf8c44a81af138e)))) (q (q (q (w 0x2ae421042378bce 0x179c1f1823701ce 0x124c4e38895035e 0x8de122800302b6) (w 0x1dec3c887fb0f11 0x1a5e51e85b8848b 0x1b2c36982ff0d7a 0x2704210818f065a)) (q (w 0x1407280ad1536 0x179c1f18245046e 0x124c4e3848d035e 0x8de001815b092a) (w 0xd8c1bd8af500cd 0xc0ad848f0926 0x1a4c4a28a8907f6 0x179c54d867f0cd6))) (q (q (w 0x9c0ca81af112a 0xd6c5464721938e 0x65454d867f0e42 0x271c44a85e7046e) (w 0x19b40ad83e313fa 0x233a0adc15b07c6 0x177c18483790a76 0x1a5c4e0423789d2)) (q (w 0x2a2433d818f015a 0x1eec056c6bd004e 0x124c1b18bcb02be 0x20621adc48f092a) (w 0x8de3c78811046e 0x1a5e316812109a9 0x6bc1bd8383046e 0x207211bc3fb02b6))))) (q (q (q (q (w 0x8dc1ad47219402 0x6bc00185e707c6 0x56c1fd8721112a 0xdec1c18696846f) (w 0x8de11b89c686b7 0x27f20bec1eb02f9 0x251211bc3e3046e 0xd1421080490086)) (q (w 0x108234bc01f15c6 0x88c2d24721865a 0x10823fdc59f0b0a 0xf8c07387bb0d36) (w 0x22540d780030bce 0x25ba34dc89512de 0xf8c063869b0d0e 0xc44a81af0bce))) (q (q (w 0xfec5008027138e 0x1a1e0ad81af1466 0xbfc36786970159 0x1b8c37286e90d2a) (w 0x28ca056c027093a 0xd641c180ad11d6 0x179c1f1868706ae 0x56c44a81af0006)) (q (w 0x2bf41fd89c7046e 0x56c0d78a3307c6 0x8de3048a02815b 0x124c44a835b1325) (w 0x9c2318003091e 0x6bc1ae83e3027e 0x4fe0ad81af1466 0x196417fc21b0279)))) (q (q (q (w 0x3cc16f866306b3 0x1de43bd88a30f22 0x12340d787d50f0a 0x4fc05685090006) (w 0x181447b885e86b7 0xff41ad84990936 0xd6e00183e308e2 0x281c134857b0589)) (q (w 0x6540e485130b6a 0x12741d28b5e893b 0x11c37186b5027e 0xff4001867b149a) (w 0x6bc44a898508e2 0x2b40ca8a9b0cfe 0xd741f185e706b6 0x56c0d78a33035e))) (q (q (w 0x168a056c93d008f 0x3c38b413f8d8e 0x271c336826282b7 0x6bc00183e3015a) (w 0x11c45004047808e 0x98e02181bc815b 0x2cc21adc5b10c4d 0x159c11b8227844e)) (q (w 0x127644a867109de 0x89e44a8671044d 0x89c2d682a90c55 0x7c24e88af09ee) (w 0x307436c42278bce 0x19c4001874f09e6 0x31c0668227112a 0xf8c23883fd1286)))))))))) (w 0x24ec9c7008e 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,468426044132204585),(3,1805979735667294212),(4,116560313360519),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,981897982155816976),(15,35667148993257142550298631),(21,62871669684270893737582734),(29,7342691439533838475398),(35,468429342667087913),(39,1491011),(43,113260906021007),(51,2435051291319650533380),(57,7674566190327676371077),(65,66800826099900788803485832),(66,98967322140813),(68,539804728798110070748749037703),(76,604186074244249544311061151885),(78,141570757892725433503970415326413419757572),(86,8389484629),(87,1148557008100139191),(88,26297162090371741957390355),(94,100067639189659),(95,14161494171),(96,9076622340864584368191),(117,84024698282161779601981458),(136,698225990771489792647470661644),(142,68726725247027),(148,1148555359436939457),(150,1108007568822427798),(151,37783285780997898615840806),(159,119687714902983244872368169),(166,123709958094993),(169,8301971678658546483336),(171,1040433780048076967),(172,10779756650938334606390874889960962898313741484036),(173,65894058146388948185825332),(174,454910295300022313),(175,218259904036963),(176,224307217989731),(189,10773348923201055662084),(190,10773389486384832880644),(196,810742502202318980),(197,1026919682362613892),(206,10847144907794660253702),(207,1499243),(209,1824013929413140486),(210,9076870067985376010409),(215,468422195707027497),(216,1035923583082487942),(219,4353900032387388465159),(228,35667370430758767548620841),(230,1806001728584532012),(233,119989023840511190087385094),(236,4353872999242873102374),(238,139650929770550),(239,102266259734690),(264,105014636109975),(265,837769598330101906),(267,67102983767830900373586054),(269,16040902799),(272,16912449590),(275,11419163622717449180247084400638194383544880611332),(283,4612217497064990793783),(290,9335052399378812420148),(292,125909182636167),(293,76473634987712128721838227),(294,139654017630414),(305,3837138962656239214599),(307,34088551759894),(311,105007051751446),(312,69825901346878),(325,531458295094239270),(326,15053110685878018875453),(331,119859586490514),(332,139654017376430),(341,869298644079460476),(344,572024230804963375),(355,106115691282594),(356,1148524020670759074),(357,106115690905654),(363,140200551833772),(366,896281203341713490),(375,2535571103424878000936832075251758),(377,1157531217173840008),(379,80273342496835),(383,8818579617206003564694),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(391,1459212463857246212),(392,1459221259950268420),(405,1468220762757849094),(406,1468229558850871302),(416,1035945575865442438),(418,98531291680769657035685929),(420,57180980633648),(428,77380661330763831890411670),(429,68726724984883),(430,876596),(431,1000293939491291582530839003186),(433,15053020595190753755202),(435,923326993851793540),(437,141304223744096),(438,932334193106534532),(440,4353900032388126728239),(441,986377388634980484),(442,140204712927415),(443,119860593524899),(446,563017031013433421),(450,141304359002208),(451,15053034108739421585474),(455,1153060606586691772),(457,108313439215748),(468,9482775010895883649078),(517,120960574849172),(521,9445872501804441968788),(526,51682885550102),(529,1153060608667254972),(533,122060220711062),(536,123709488226454),(540,76473007717346079250292900),(541,52232909922324),(550,122060220252295),(551,139105066508434),(557,9445881522747390558262),(558,140752589668572),(566,68723436593188),(579,138553499295956),(581,230282539526695494737429979142),(590,309517050192879483631557746694),(591,311992929939422362203222278210),(615,67793203943234449202328811394956599318),(627,213861857525859),(629,15436906723),(637,4353854987594686193683),(640,1062977070777794724),(643,2393537278867217863065048172249092),(645,572022030170824763),(654,1071984270166769830),(656,495452590638030889),(659,69825901404230),(674,468412297619251205),(679,53332622876752),(680,876598),(681,262474724200294771623815618598),(682,30830597092504843537399812),(692,13429788191944442740780),(696,130307430383788),(697,138554371571884),(706,13503584176538181550126),(711,131407076245678),(712,139654017433774),(713,9408979012007419617453),(725,69825297104947),(760,4058752127208035762198),(776,9445881522748464226476),(781,77380661402821424854696098),(783,37783470230429187420225597),(796,1148536116574019782),(798,35667149065308140458000406),(800,2662693),(807,69826371108926),(808,9445602264933595480209),(809,1148557008569901229),(812,1153061708313116862),(813,9335097462319832735908),(821,1751936540138848260),(822,53332018872340),(823,1769950938648330244),(824,1787965337157812228),(825,414377898519330836),(826,1751958533056086060),(827,1823994134176776196),(828,3318039),(829,1842008532686258180),(830,135254628819094),(832,9408979019154983493822),(834,3350797),(837,990897479594508384),(838,426024),(839,3350807),(846,7305658333200229924999),(848,123615875086332472095555588),(849,1769972931565568044),(850,14352044320389790793794),(851,1783483730447679532),(852,14499618272979467206722),(853,1819512527466643500),(854,1842030525603495980),(856,3350833),(857,14794766178158820032578),(862,3350847),(863,9408979023552627589310),(865,3252549),(866,3318085),(867,1783483730447704105),(868,9003042556542897201189),(870,3252551),(872,3318087),(874,14942340130748496445506),(875,60480052568102),(876,14610298737421724516418),(877,125908847075538),(878,1153060607123661005),(879,968391031162069127),(880,3318097),(883,80273342496875),(885,15053110685878018850874),(886,756685010740740136),(887,1026900988382969956),(888,954843394345042004),(889,105562915258500),(890,307042076661112988414421516332),(893,1134987379439861884),(895,1652879341253935148),(896,1143994578694602878),(897,963850593599782998),(898,819735405523927094),(899,1035908187637710950),(900,1008886589873487968),(901,69825901404198),(906,46733271162933),(907,810728206269186100),(912,807172572689274220084423999494),(915,9335178524913699397813),(917,572013784303329321),(919,29140078370836),(921,9408979013657022865618),(923,4612176960270029594628),(925,3984965149811403989012),(926,8117526758669507674244),(928,391858251249369095),(931,138553499295951),(933,423386197419933718),(937,3837377684775725842509),(938,563007134804615245),(940,68725181653069),(946,70126147096801536703266948),(953,807172572689305748030863581190),(959,3984965149812410720297),(966,68725584339004),(970,125908847091925),(971,3837377668281373466665),(978,1315884179831807271071589527514254725945016324),(982,9335065928322052685958),(993,2150098844208105591415721020260358),(995,1040457421293019305),(997,1148541615004549255),(998,15369674899),(999,77380587633871627382128813),(1000,968387732627292295),(1001,77380587633871626778149068),(1003,32989040254996),(1004,46734747664437),(1006,959359089606967336),(1008,1035926878865449012),(1014,906210193905181372408134221870),(1021,906210193905181372408134221865),(1027,4538430527368699109414),(1031,69826371084375),(1035,5132053815797784654234915712122974),(1039,68726724984891),(1041,936845490254913678),(1043,463924093772251215),(1044,572025880072405054),(1045,51682885672982),(1046,1108003719121903763),(1047,69825297276990),(1048,9408852908468268966048),(1049,172881056005563541084963187352185109266436),(1050,4612154448320481591313),(1051,1153061708313116883),(1052,1013432525396541492),(1053,51682885394454),(1054,531458844581601302),(1055,9445881522748330311893),(1056,9003074083391570354340),(1057,1148539965200285846),(1058,17114521810),(1059,69827377725500),(1060,116558367064148),(1061,117112082702469),(1062,1482792),(1063,4353927054535982620742),(1064,12080021544),(1065,9408979022452780179644),(1066,120960574963893),(1067,125908847075476),(1068,9408979022453115945148),(1070,9408852909568585900192),(1071,32040223973969267557703701),(1072,140202833838273),(1073,1044961022799683748),(1074,60480052396080),(1075,122060220833975),(1076,128105990357032),(1077,9003074083391570215081),(1078,12885344296),(1079,12952453160),(1080,442408),(1081,9076843046387410722982),(1082,127008023134358),(1083,572025880072536158),(1084,30240126828564),(1085,135255031472338),(1086,1099002018432434381),(1087,9445881522748867313852),(1088,1139531666433941652),(1089,69827377872958),(1090,243207025469734916),(1091,3173137230899041058820),(1092,120960574922900),(1093,5132068673494926748087891515539488),(1094,1143996227424780340),(1095,262470492037476332793191841836),(1096,968383332164452484),(1097,454893802491289620),(1098,67),(1099,47834460618772),(1100,125356406022196),(1101,633901773675207329297907171490),(1102,127557107761288),(1103,7181090856),(1104,135254360342663),(1105,98966851813428),(1106,1108003719122149526),(1107,468430992873914404),(1108,1153060607592603709),(1109,7932955736241568268438),(1110,123709488152726),(1112,9335052421375286984858),(1113,140754602959056),(1114,9076843046387410083975),(1115,463926291520200745),(1116,10134519894),(1117,68727664771125),(1118,69827377766453),(1119,68726255484988),(1120,87970997764241),(1121,87970997764231),(1122,628941247698974383220416757902),(1123,9335097462319832473764),(1124,45633759518740),(1125,9445881522749001547998),(1126,3689691126247949647876),(1127,76171329691790631067287748),(1128,1139514621721690274),(1129,32989040255012),(1130,11990861078954968186946),(1131,4612172464368527048740),(1132,572010484829143110),(1133,76473561146694288360972484),(1134,8560320698775009263749),(1135,531458844581601318),(1136,3984965149814021595204),(1137,4686022498755266986065),(1138,3837377660034230853670),(1139,454892702644117542),(1140,572010484829167686),(1141,69827377856604),(1142,76473634987712128990462130),(1143,50583239802933),(1144,53332018872373),(1145,423386199433461815),(1146,53332622442513),(1148,67623992074260),(1149,35667370430758767011749926),(1150,563009333223923732),(1151,4612172464368527114300),(1152,563003285440069692),(1153,117112082825397),(1154,468429891953074224),(1155,53332622876704),(1156,83019436843078),(1157,9445881522749001547966),(1158,531454996156563478),(1159,4686004476659773259838),(1160,68727664844892),(1161,1148555359906676919),(1162,68725651243059),(1163,563000534983155732),(1164,9003078578194030895300),(1165,9003002017000365522965),(1166,9371909852130196578344),(1167,53332153114644),(1168,9261364533069216522436),(1169,1139534415078768836),(1170,1148557009039925461),(1171,68725181423666),(1172,1108007568553975958),(1173,32039965697034236815646726),(1174,554007631661555782),(1175,8191336257911895883918),(1176,1013430876867526816),(1177,9003056068993060806820),(1178,120960573808661),(1179,1098996520874180756),(1180,486445941139071012),(1181,139653278580841),(1182,68725315903508),(1183,463926290647785513),(1184,69827176489054),(1185,68725181661204),(1187,9076811512392852299974),(1188,1108009218089869510),(1189,12282396724),(1190,118210789040275),(1191,9445881521099733999809),(1192,4353927054535982620710),(1193,77380587570812985120686244),(1194,1319612968828518444),(1195,138553766936681),(1196,30239925518358),(1197,4538430527368699109446),(1198,1153045214430601376),(1199,1153060607928934560),(1200,454892702778163205),(1201,1153045214095081632),(1202,68727664844860),(1203,117111142907997),(1204,1076430138118160478),(1205,114362497957957),(1206,69827377741886),(1208,69827377815646),(1209,8781690634858913120422),(1210,118211795779765),(1211,1013430327111630998),(1212,1148541614467629206),(1213,1143993478645424169),(1214,8191210148874247389329),(1215,1044962121102721159),(1216,77380661294717437182017616),(1217,56631627399206),(1218,468396903785209861),(1219,954842291477291049),(1220,1026899886588960809),(1221,9408979023553500029150),(1222,1139516821281816738),(1223,68725181661237),(1224,105562780344361),(1226,4353895502396998885398),(1227,9261364533069014925476),(1228,454896551270432809),(1229,9003002017000365129797),(1230,563005482785480745),(1231,1747442840008957956),(1232,4612172464368527310884),(1233,53332018831392),(1234,2150190453584585897409895756611588),(1235,9445881522749001416894),(1236,131398888128560),(1237,869296994543485073),(1238,454892702778335252),(1239,1432213958185967674),(1240,572022030372397118),(1241,15053020599039849799746),(1242,4685896383670841393178),(1243,463926292258414633),(1244,7181500464),(1245,1153045214430617760),(1246,7121280982050014674960),(1247,53332018855953),(1248,531472588946726931),(1249,14430101639),(1250,69825498669088),(1251,468422195707035689),(1252,140204712845505),(1253,633901773675243358091503009859),(1254,633901773896676366566664143020),(1255,495453140528414790),(1256,7674777876553801015436),(1257,8191210140627239051399),(1258,418867754385711137),(1259,2028404386586195586886435954900998),(1260,35667149065325183895003177),(1261,1153061708313116865),(1262,936862535100989575),(1263,77380587633871627382005948),(1264,1044962121103302792),(1265,139102516822221),(1266,119860593524928),(1267,4353679326865501896711),(1268,1144034165945630846),(1269,9408979023552426025150),(1270,68010268644528307246350356),(1271,9445881489759759892640),(1272,15090008677071282683950),(1273,7181500496),(1274,9335052399378812026932),(1275,14899929223),(1276,138553766772803),(1277,69827377799228),(1279,4649056922774018572332),(1280,8389484636),(1282,118211393142934),(1283,8389361723),(1284,9408965508355497582782),(1285,4353900032388126597161),(1286,572024230804594735),(1287,125908847075509),(1289,9408979022453853921468),(1290,633902074024950215651345022992),(1291,3984965149810598518789),(1292,127008492937426),(1293,3099395315889445421062),(1294,35667149065299893718212646),(1295,58830852235300),(1296,864771402535919748),(1298,4353679326866038972454),(1299,69521499588933697965695072),(1301,4612172464368527310916),(1302,1026940575633997924),(1303,122609976475774),(1304,4353900032388126400519),(1305,16912449588),(1306,486445941273698340),(1307,35667149065323536439697440),(1308,1459212464192790532),(1309,860252403705200678),(1311,486445941273698372),(1312,9076766462650871070886),(1313,968378385771675814),(1314,5192923322692562900758818080989252),(1315,69826908086366),(1316,572022031244877918),(1319,130857387729111),(1320,9445872513900345000045),(1321,36876591371251481760382997),(1322,77078356066365883635114086),(1323,1144032512986611838),(1324,127008023158934),(1325,1144006672785416293),(1326,860257356004376670),(1327,118207567093831),(1328,118210788319255),(1329,5435913577717680563731221784428548),(1330,743153319124181060),(1331,3837386693623241170985),(1332,118203875909655),(1333,58830852235332),(1334,572022031244574779),(1335,8043748802220791185540),(1336,311992929976338370547801489474),(1337,9372085523860135051390),(1338,3837377684774584655877),(1339,604181237950603219490953248902),(1340,981902380337037398),(1341,118211594346631),(1342,50583642480708),(1343,138546988802140),(1344,127008492937429),(1345,17046683700),(1346,122408425186410819356295234),(1347,119688342092277903713206338),(1348,67959174866354879753200827082698178566),(1349,1004420928631717972),(1351,1044962120297414791),(1352,122609976574144),(1353,3837386691973973729321),(1354,563007134804607024),(1355,109408320004134),(1356,4612154448320481894468),(1357,531472588476825619),(1358,1044949476517675141),(1359,68726725247067),(1360,127008492937366),(1361,1108003719927685318),(1362,135254360342735),(1363,609136625549358428175966994566),(1364,127557309087877),(1365,12886384694),(1366,77380661420849021262217422),(1367,936857587298787463),(1368,112713230590085),(1369,8523395679379461947524),(1370,7674638264415596716172),(1371,139654017458350),(1373,1468220762757849127),(1374,4353895502396998729735),(1375,4353900032388126875727),(1376,7674638256168252850309),(1377,140202431144134),(1378,62871669684270893737582724),(1379,1153045214564835488),(1380,140752589545632),(1381,1035950524204638342),(1382,76473302878739515617616004),(1383,81922005327925),(1384,1139534415078654100),(1385,1108007568553951415),(1386,125355600715816),(1387,680108421227929682),(1388,9408979023553499766974),(1389,486445940870610961),(1390,950348591616041092),(1391,53332488224785),(1392,51682885648406),(1394,69826236964912),(1395,172883050658942744867023392294504266973228),(1396,572022030170832955),(1397,1108003720128938134),(1398,97314161918056),(1399,572024230804963407),(1400,1098999269787607236),(1401,1099004217925476562),(1402,53332488618001),(1403,59380540940324),(1404,64878367359026),(1405,16913301571),(1407,114362498449541),(1408,1153045214564843713),(1409,1098999269653364869),(1410,1040455772025577641),(1411,15503909011),(1412,4501537032622733451317),(1413,959381083127947397),(1414,77380661294717441678770326),(1415,17047142519),(1416,5704802357),(1417,981901280825409620),(1418,139654017433777),(1419,68723168157716),(1420,2576128490155799620174094440783916),(1421,7248584771),(1422,119989097627488584571437060),(1423,15089819494550180372486),(1424,9076870068535266394319),(1425,1148545463832297679),(1426,1153061708313141438),(1427,69825498636355),(1428,17114521813),(1429,1139534415481462938),(1430,1013431976714305617),(1431,7084369478403434397844),(1433,125908377288852),(1434,1153061708312993982),(1435,14362787959),(1436,1040449725517054102),(1437,81922005311538),(1438,123709689569415),(1439,1139534415078768788),(1440,633901773896676362166604251298),(1441,10067542161),(1442,1098995421161300116),(1443,1108007568553951367),(1444,130307430326444),(1445,628947897455209185317934907527),(1446,1139534415682830529),(1447,1108003719927357575),(1449,81917643235378),(1450,15101255815),(1451,139102651064525),(1452,140752589652176),(1453,1013431976714674336),(1454,64080189603446211696722052),(1456,69827377815614),(1457,9003056070092773687460),(1458,1013430876397756576),(1459,67103426629303556386209934),(1460,563017029805056045),(1461,262463237744553761983627837444),(1462,9408852908469007302810),(1463,1153061706366836926),(1464,563000534513369133),(1465,68726389776420),(1467,1153061709319823535),(1468,563007134804705316),(1469,77078245480481981489201327),(1470,57179973738535),(1471,69825297277007),(1472,2515291169097210980392989583048770),(1473,125908511531156),(1474,10293760628022785482818),(1475,121502545199184),(1476,6510329873),(1477,631423777755100336306609701014),(1478,122604070322279),(1479,9445800424966601416864),(1480,122060220211335),(1481,127008694263955),(1482,144296839210555928168030771995941166981159),(1483,1031445275242807444),(1484,17614380564842425028692158333682303012),(1485,73753035317191154398240964),(1486,127008694296791),(1487,247613700556306142509884555268),(1488,1148557009173881015),(1489,30830486412040401280090116),(1490,92919471194260),(1491,127556503273543),(1492,2576128491667288936085707345477676),(1493,1013429776952729733),(1494,74357498236005667501957255),(1495,53332622811168),(1496,8412679160296561352741),(1497,247607956756593339174915981316),(1498,572017631654699070),(1499,1008926177124515936),(1500,262470492037476332790507159556),(1501,35667370430758766541848598),(1502,35667370430758766541873174),(1503,122060220588179),(1504,77380661434355422500454590),(1505,17047535735),(1506,4686022498755199959119),(1507,105565801316527),(1508,8560329705974398263431),(1509,119687567288493311217205314),(1510,572010485097619518),(1511,68725181481013),(1512,631424986976139917556459077794),(1513,14765695109),(1514,990909029970133125),(1515,1031445275242807317),(1516,563003285440184340),(1517,6161744005855139651654),(1518,4686004471159463534630),(1519,31133566525269388095316006),(1520,262474119257666047147430658054),(1521,59380607868999),(1522,3837386668332997222408),(1523,463904850171043881),(1524,38387748699819012279484454),(1525,382836208453361669),(1526,127557309087889),(1527,4827785482278566801817606686490711),(1530,123709488275639),(1532,68726725238869),(1533,14899929286),(1534,123158255108148),(1535,2251609940426824538008949281472556),(1536,563006585048571945),(1537,69827377856572),(1538,90713736257556),(1539,572010485164728400),(1540,269902968825080357342314709038),(1541,9003074083391570214949),(1542,810742502202318997),(1543,67707963335075671623598132),(1544,4686022498754864357455),(1545,3837377684775725506565),(1546,463926292795170823),(1547,4686004471161141469263),(1548,17613609726801645310645872814238875652),(1550,68726725271643),(1551,68726724976693),(1552,4686004476659773456422),(1553,2150158270771006118243477641109550),(1554,495453138984509485),(1555,6510190624),(1556,14647012052442963582982),(1557,8275537590727082831315641160974398),(1559,262463237818372264576912883718),(1560,15033172020),(1561,125357278396470),(1562,69825297104943),(1564,572022030170808375),(1565,123158255108150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ba277c4710c59 0x484093809d040a 0x12741d083ad09de 0x225433886a7031e) (w 0x13c411b816f0006 0x33411384f30bce 0xf8c1fe8943018e 0x27602389c708e2)) (q (w 0x13cc04e811d0e81 0xff406380cd044e 0x271c1f184711286 0x1dea04ec0ad008e) (w 0x1e9439040ad9556 0x1aaa002c00501ca 0x99c0b78345040a 0x7c60a84210482))) (q (q (w 0x19c407387410326 0x2f2c36a86cd000a 0x49e2f38493091e 0x2f7a097c2450f1d) (w 0x14840ca81d9135e 0x4ba0ecc5e709ca 0x2b244f2412f84fe 0xdac23b847f0292)) (q (w 0x4bc3de868b0f66 0x4be24683e303b2 0x1ad409741d98d6e 0xe941a282050d46) (w 0x1084120826702de 0x1d040c9801f182a 0x764366867101ce 0xc3409380c70bce)))) (q (q (q (w 0xffc1fe830b112a 0x2744e3804707c6 0x2ea2093c003035e 0x904133816f0582) (w 0x39c3a08193003e 0x126c36c8671025f 0xc2c06381270932 0x271c1ff83fd061a)) (q (w 0x225400185e707c6 0x303c3d940c7808e 0x7664fa878e824f 0x1e14113cb4d0f1d) (w 0x119405683ad84fe 0x274001848d035e 0x31a24ec0c708a6 0x9fc11344ef88ca))) (q (q (w 0x13bc0938003091a 0x6bc04e80c708a6 0x1d4c60987a4844f 0xf8c27289b7182a) (w 0x148602388950bce 0x1dec3de8a550f7d 0x12340d78127044e 0x14842778453013a)) (q (w 0xc0638437093a 0x4be097892a824f 0x27424681af0759 0xc27780c708a6) (w 0x1940c981bc813b 0x14389867b0456 0xd8c4f686cd07ba 0xc3418583fb0db2))))) (q (q (q (q (w 0x123444a85e707c6 0x11c24e80c7086e 0xc09381490936 0x16277809d0f66) (w 0x31c44a85e7025d 0x100400181270936 0x11c24e83e3000a 0x1c12001c0c708de)) (q (w 0x1c1a002c00f0032 0x11e0078019002a 0x1f4a032c65f09b9 0x6bc1ae409d871a) (w 0x14fc1a540038006 0x49e11d8740818f 0x4be00c801502b5 0x56e00780190dd9))) (q (q (w 0x6be2fd82d70cad 0x3c40498b670279 0xf8c477868c8127 0x16c412a42278006) (w 0xc3629e8b6285af 0x18a20cec50d0339 0xb641ac42d785ae 0xd6630d81df0bee)) (q (w 0x19621aec2e11619 0x2e9c21043ad85c2 0xb845bd43dd81c6 0x15d432c42e18bee) (w 0xd661ae8358893b 0x89a1aecadf0e1d 0xa043b544ef88ca 0x164c1ac45218006)))) (q (q (q (w 0xa0439487750cbe 0x14840a4842101c6 0x11c42378a71074a 0x123400185e707c6) (w 0x13bc113843708a6 0x89a237c277009e 0x11943c2452188e2 0x11722b3c46f044e)) (q (w 0x14843c7845d8cbe 0x159c1138453091a 0xa0c3d9446f88de 0x13bc2c9c76b0acf) (w 0x18ae0a4861b8006 0xdd63ba83750ebd 0x1dd43af80af0ec1 0x1a1e00188708cff))) (q (q (w 0x1e9a1bac00306e9 0x18ac1ba827d00ca 0x89c229848d08e2 0x6742dc40658c36) (w 0x16e4278817a833b 0x19ec33586eb0d26 0xa7408f82a30162 0x21e412b84010052)) (q (w 0x8ec02780cf08e2 0x11bc032825f024e 0x10dc00185e707c6 0xb540ef4065844e) (w 0x29cc40542d585b6 0x194290882509de 0x196246822708a6 0x19ec278828d0b71)))))) (q (q (q (q (q (w 0x12dc25f89e4844f 0x95c4b08226851b 0x182113c40104b2 0x1a320d0c1a10122) (w 0xdd606782db8006 0xa40f482271765 0x21e412b83ff0802 0x8ec093882b01ca)) (q (w 0xf8c1ba85210d0e 0xb6c03280030bce 0x540ad4065912a 0x1600a800482b7) (w 0x1c1a113c57b0b45 0xb040ce4375960a 0x676135826d0c86 0xdd221bc2bd0279))) (q (q (w 0x15fc3254375860e 0x1f1c14c81a488df 0x15fc2d041a58bfe 0x148610489f089df) (w 0x186e35186b50585 0x1b442dc850d0659 0x9b4135869f0c86 0x67624d8419033a)) (q (w 0x9641c080291771 0x108407280cf0802 0x179c24c849b033a 0xf8c093823b0006) (w 0xb6c032825f009e 0xb04615419d8d0e 0x7a433d86710d4e 0x122c12c850b0052)))) (q (q (q (w 0x3943ec83fb0702 0x179c0ce88f31056 0x13c1f181270476 0x1a1c16d806504be) (w 0x19616d83e311de 0x16e411d8003113d 0x152c1f1854d0bce 0x2be2001c06505b6)) (q (w 0xa6428d40658476 0xa662ac8786833b 0x256a0bfc17f118d 0xe345ac42db8aee) (w 0x1462196c7d30c66 0x28342774381962a 0x122e0f185a087f7 0x13be2bd81990a21))) (q (q (w 0x1c5a177c55f05dd 0x70c052450d81da 0x17dc4c541c3838a 0x110424241c58b0e) (w 0x152e19980148a37 0x16e609e821b0cb9 0x15040c0831d0a01 0x16ec2e285028c57)) (q (w 0x9b410489fe8c87 0x1a2e3b984cc8d0f 0x2ee2310c62107fd 0x1002194c329064a) (w 0x1a5612c8b9f0052 0x5ea34bc08b03bd 0x2484319469b92aa 0x1a7e2eb856b062a))))) (q (q (q (q (w 0x1ade07680f10de5 0x1b3e25b84bf0009 0xb22371c1711065 0xef44d346e58ca6) (w 0x226a32ac6130caa 0x8bc1198617139a 0x1cea374c2f51356 0x622375c25b1152)) (q (w 0x2b3428141f583ea 0x147a390c5d709fa 0x2c7c369474f80b6 0x179c1f183ff0d16) (w 0x16ec2df83808da7 0x180c0a0863705ea 0x2ed432484d3057a 0x2f841ce83a7073e))) (q (q (w 0x1b4c229846108aa 0x236441583230096 0x18fc2f383e3092a 0xe9e29c8ad48703) (w 0x56c30a84770c6d 0x14e43b5895f1592 0xe040a383a70bae 0xe060018525112a)) (q (w 0x225c1848c050a05 0x13a41c0829b019e 0xc29283a70bae 0x14e43b743818506) (w 0xe04230c28308ab 0x296c40943818006 0x1d4e29c87768da7 0x1c823b9c5390e51)))) (q (q (q (w 0x5400c800f0602 0x1b944d386550882 0x214c43f83950ee6 0x175c27487530bee) (w 0x1a023d2c525074e 0x1b944c685898b12 0x1e941d387530ee6 0xe04230824f0506)) (q (w 0x14e43ae43818006 0xe04001827f08c3 0x12c2aa43818506 0x20ac26680ab019a) (w 0x12541f183ff11b2 0x199429c876b08ca 0xc44a86610ea6 0x60418640ab8702))) (q (q (w 0x47c058430d863a 0x33c1ff869504ae 0x8ec3a0823b07c6 0xa0c055411f87c6) (w 0x14e414187708157 0xa055c0ab0006 0x2ae05583818a5a 0x263415a82c90b11)) (q (w 0x16262d689408aab 0x2792340c52d1019 0xa34ac47708fe 0x1eac08f47a58a66) (w 0xc29c877b10e2 0x236a055c0ab0f4a 0x14e4426411f862a 0x28d2055c0030156))))))) (q (q (q (q (q (q (w 0x163c485452b8a56 0xf4425784d88f4b 0x1f1e37182548f77 0x1e923eac37f0de9) (w 0xa4c15c47a58caa 0x27604e86328527 0x244a3ecc57917fd 0xbfe16f80f305fe)) (q (w 0x140a415c16d04a9 0x1e418e810d0072 0xe4e01b83929067 0x2a6a42dc663129d) (w 0x17d44e048978bea 0x22a62988be4913f 0x19a457c5fb17a1 0xbec5d14067912a))) (q (q (w 0x7262f981c8918f 0x3042058c2430161 0x17cc27748db8bd6 0x23be2f08a7689df) (w 0x6da479c5ef17b9 0xbec5f041b78bea 0x24e008809291ef 0xbba032c5e900c9)) (q (w 0x151c60442ef8a8e 0xca617d83289243 0x1f62495c5eb1841 0x66450e47d98a92) (w 0xd7e322835e8333 0x305a322c2fb1729 0x41c1ee49458742 0xf7650f8b98820f)))) (q (q (q (w 0x5624a7c5ed15cd 0xfac05841598bea 0x25561538bce8163 0x662049c36f0125) (w 0x17b44a241998be6 0xc24191834a928b 0x25be0a48ac892b7 0x2f9a4c9c3af0a31)) (q (w 0x11dc19649a7857a 0x173c13949af8c2a 0xed42c849c18b86 0x1840d083530a3a) (w 0x16820d0c339034e 0xf4400743b583da 0x277c43f49c787ae 0x1bfe37f8584939b))) (q (q (w 0x4ba4efc5770391 0x14e43b549ed897e 0x11dc25284dc93e3 0x27f61e88b6493eb) (w 0x206a501c3390605 0x1d32508c8130a52 0x1a0250ec7490a52 0x16fc31b46818a66)) (q (w 0x14cc3a44a238b96 0xb5616a82729453 0x29f251ac52d0f11 0x3c42864a3d8622) (w 0x1bae0b986ea8a1b 0x20e2525c80f111d 0xe456848398dba 0x14ec18c88630e42))))) (q (q (q (q (w 0x12040ad4a4d89d2 0xc4c4f24a5588f2 0x29c6035869c94b7 0x912166c2cd0ca9) (w 0x214a122c48d092a 0xe42054a738aaa 0xbd4117889a94ef 0x184c3e7883e951b)) (q (w 0xfa44d947cf8bb2 0x29c2345c4cd0d16 0x205a538c1ad0672 0x221240bc5570b2e) (w 0x14dc39d4885803e 0x4f255cc5571537 0x11fc5894acd811a 0xc3c27c4ad588ee))) (q (q (w 0x14ec431430f8b6a 0xc7c2824adf89d2 0x2002571c5d90ad6 0xebc2914ae795be) (w 0x60446e4ab7956e 0xe0c5d44afd89d2 0x16ac23784f909ee 0x8f42d885b504a2)) (q (w 0x26d2128c25b04b2 0x1aaa24cc49907d2 0x1b3a27cc29d0546 0x17dc53989eb0902) (w 0x176439887a90596 0x1a6034869c8d9f 0x39c136804d0839 0xecc291469d8bea)))) (q (q (q (w 0x180c4b48bee936b 0x29742f685cb0b9e 0xc022e7c6030bda 0xc7c1bb80150032) (w 0x6a42e749698642 0x5cc0b681588353 0x56612f804f0476 0x173e23c8481025d)) (q (w 0x27a14ac2950571 0x13ea4f5c0370062 0x4844cc44fb87d6 0xb040c788de94bb) (w 0x2c36234888e960b 0x94611c80c104a1 0x1bca030c3c100c1 0x9ec3df4b1584f6))) (q (q (w 0xcf403085229663 0x26b429c825080c3 0x293439787b502e6 0x2cc413d87b90ec2) (w 0x6b413e85ff112a 0x35406d80c3162a 0x52128c5e701e6 0x6b4037831300c2)) (q (w 0x2f4c58a40618bfe 0x1744568847d00c2 0x3cc59f83ef07e2 0x36c384406184a2) (w 0x9ec3d941ad81aa 0x27a030c94b00c2 0x14fc0d04251810e 0x180c15881588343)))))) (q (q (q (q (q (w 0x123431b817109f6 0x2d3414d829d0dda 0x21e43eb86650506 0x1c1438086e70de6) (w 0xac408581a08563 0x11f406180d501b6 0x29344d7410b8bb2 0x13844dd86dd002a)) (q (w 0xac408582850cca 0x11f42f385d90212 0x18406d80d50186 0x104c4dd89688217) (w 0x43401886f30cca 0xfbc1f88ad108fa 0x524086806f167e 0x20e427040318216))) (q (q (w 0x1dec4518665169a 0x52018c03108fa 0x26d2085c3890766 0x8ec136800f031a) (w 0x136c3c986b70712 0x10842468323169a 0x11f40a480e3083e 0x17441f085c715a2)) (q (w 0x179c0828b3f07de 0x1c5a082c03100c2 0x11f407680f117a6 0x1ab2018c031020a) (w 0x227c27d84cf0412 0x1b8c1f580e5112e 0x1f5c0f4823b1126 0xa0c3b5410590f2)))) (q (q (q (w 0x1f5c020829d020a 0x201444a80c3035a 0x39e07389e68343 0xd7a082c23b020a) (w 0x227c0c984170cee 0xa2c536850b04d6 0x224c0b88105057e 0xd7a082c23b10f2)) (q (w 0x29b4135864d082e 0x1b8c33b82bf0c1a 0x1c720d6c23b01ce 0x94c0df822b00fa) (w 0x1dac4028895020a 0x51c08680630506 0x26640b58ae68517 0x1dac4f8828b04aa))) (q (q (w 0xa2e0d0823b0506 0xe7409381a30841 0x103c5db83e109f2 0x2f4c18d84790902) (w 0x9ac16088050bb2 0x133c27d41a38476 0x5b40ac86ad07d6 0x954141876b1332)) (q (w 0xb0415f801d0346 0x38c076826b0e12 0x8ec40285090516 0x230a0d1c7b30342) (w 0x51c0d081a301e2 0x1e14405879d0f66 0xc603085e70062 0x5cc030c9391331))))) (q (q (q (q (w 0x68e061899a8343 0xa2e2ec86eb0f2e 0x5cc3cb893504b5 0x31406586768563) (w 0xe26073835f89f2 0xb3220bc23b1331 0x32c4b042cd8bf6 0x96c11f8a1a899f)) (q (w 0x20e61f784088dcf 0x27fa44fc5d908f2 0x8ec4ca48c38546 0x24e61418728926b) (w 0x4f409a844b022d 0x103406a83010122 0x1302048c4091606 0xefe09c8135077e))) (q (q (w 0x38c04880bf0269 0x24610e818d04da 0x1cb20d1c1a30efd 0xf3438f44c184fe) (w 0x1f4c1c8840a936b 0x279e30985d9107e 0x30ea573c3090efd 0x21e258ac2550476)) (q (w 0x17b411d8b050712 0x2cc62e684088713 0x2cfe2828c0d0821 0x2eda4cdc99b1489) (w 0x227a522c4790902 0x15ac5db8b518632 0x2d664058a45107e 0x38c0a384bf06b1)))) (q (q (q (w 0x179c3a2823b04da 0x15d459a4b5f832a 0x200c5af8bfc96c7 0x1e743b586550bee) (w 0x1d143728b59059a 0x2d663d9880b0ca6 0x279e23e80dd13cd 0x3c00c83051245)) (q (w 0x128c3e5896906ee 0x24942b5847d169a 0x2db442a82948f97 0x176423e885907de) (w 0x541808408852b 0x36c06a86dd06ee 0x104c27089af0b9a 0x11f42ec8155065a))) (q (q (w 0x26be0aa89ba865b 0x21541494b4d88fa 0x13641d98b6f106e 0xcf42914b5f895a) (w 0x286a0d5c58b0356 0x2ac3eb81b7018a 0x22ca19ec4e509ea 0x11f42ec8613013a)) (q (w 0x286e1e884d88b17 0xcb25b2c5c70821 0x2d4a5b3c47d135e 0x176431b840d0536) (w 0x2db61bb830496a7 0x1f3c1498bc70f49 0xa4e23e85d910b2 0x154a0e2c4ad0389)))))))) (q (q (q (q (q (q (q (w 0x1b9c4cc4553832a 0xe0c2ab8a130536 0x5cc60a88b709ee 0x154a3d2c0ab09ca) (w 0xe222a9c173143e 0x112c09e4b75912a 0x9840484135826a 0x8740c688f30e96)) (q (w 0x8762d988d88123 0x103408683f115b9 0xa6c2ab80608897 0x5cc2ec8637107e) (w 0x2f4c22540618c26 0x3c407683008897 0x1d2e5e9844b0816 0x1d2a479c7a51005))) (q (q (w 0x6d436b4b7b81ba 0xc6459f46d78a56 0x13ec15f87c6967f 0x1b8a3e3c23b01ce) (w 0x1f1c12a80e715d2 0x1b8e523823b09f6 0x7ee05181fb0055 0x134c51c845911a9)) (q (w 0x5e433f848d09a2 0x2bdc19e8a3709ea 0x1d74539876f09ca 0x1ca43b887610eee) (w 0x2ac30e87630eda 0xe9c14d85e70bb2 0x7f42b883790aae 0x2b640618b6482f3)))) (q (q (q (w 0x1ed43cf82c90fae 0x1862ec80610c22 0x2624050c07d0141 0x15d410d820f0b42) (w 0x204c030898d14e6 0x17640d087490f6a 0xe342ab83a70536 0x7f42b883910732)) (q (w 0x83e2e3840880c3 0x1cb43bd82c915b2 0x168219ec7910bb2 0x1e2419e85750dae) (w 0x1dec396879114e6 0x17640bc80610f0e 0x15c41c88557074e 0x26ac55a417983fa))) (q (q (w 0x26340a1870d067b 0x5043948761055a 0x50c19e870e8f8f 0x1dec39682ad131a) (w 0x5043e38061067b 0x15c41cc838d02f2 0x52c051406183fa 0x1c340bcc9ab0116)) (q (w 0x1d8447a82ad131a 0x1ed246ac4950e52 0x68437189899866 0x125414d85e714e7) (w 0x1c3a55ac3a7164e 0x23d4156898d02f2 0x235455a877b0e5a 0x15c41cc838d0aae))))) (q (q (q (q (w 0x5e6030849503fa 0x2c9c24a829b14e5 0x5e40a087c7067a 0x15c41c6839900c2) (w 0xe9c2f3855703fa 0x1ddc145879080c3 0x278c0ad41799026 0x134c2cb8ab4867b)) (q (w 0x278c0974399892a 0x235613d87b48f8f 0xa6c371828b1311 0x2c9c19e87c70517) (w 0x173430a8179092a 0x1764030883f0c66 0x1861d3829b0bce 0xeb219ec0dd0815))) (q (q (w 0xe4419e47c7891a 0x2b942bb86d69313 0xadc4c4857094e7 0x2794189833c856f) (w 0xacc15b86330c2a 0xaa030c5d900c2 0xade4d5808f02a2 0x23d4269870d078a)) (q (w 0xaa4c4c72906ca 0x2ad64d5808f07a6 0x26240a081430e1a 0x1ca43b082b5131a) (w 0x1c3a4c4c49506ca 0xf3415a898d056e 0x134c3bd872d078a 0x179c32489890732)))) (q (q (q (w 0xa6c2e68179092a 0x1f4c30186170c26 0xade1d385d906ca 0x26340a18ab50e1d) (w 0xa2c3bd872d056a 0x2c9c4c482b70282 0xa6c2f38179092a 0x184c30b85cd074e)) (q (w 0x5e62ec83650fa6 0xc241a2821d09e9 0x166c36c833d0d9a 0x2ebc26989c50b2e) (w 0x87624a87b90f56 0x250410e814116f5 0x1d843df84950c92 0x5e415987b50e6a))) (q (q (w 0xe743e986030c26 0x179c2ec806106ca 0x163459a4061874e 0x23c015417985a2) (w 0xf14386821d9356 0x134426681410286 0xad44c68179123a 0x1ca43b08a55055a)) (q (w 0x5e62408453082a 0x27a43d28555008d 0xa2e5168377025e 0x2634164858d0cb1) (w 0x105c39842b7856a 0xb3415b87490e5a 0x8041ee42cd8536 0x26644c685b5047a)))))) (q (q (q (q (q (w 0x1d6c3ef879102e6 0xa6c14582cd1026 0x266411d845a85a3 0xb443da877b0f7e) (w 0x123424a8493091e 0x12fc16642d18536 0x20ec0658884859b 0x96c2db823b047e)) (q (w 0x1e4419ec1731332 0x179c14582cd1026 0xcf43bd428b8536 0x16c447142cd8f6a) (w 0x28b409789990342 0x20ec0138884867b 0x266412d85b7047e 0xd16371879702e6))) (q (q (w 0xad4156821d1319 0xf34387872d043b 0x8744da4399878a 0xcf41cc83450e92) (w 0xf14166828b164e 0xb4426884cd0282 0xeb2145c29b0bce 0x212a168c58d051a)) (q (w 0x38c35b8ae107c2 0x1c4c06e8b43067b 0x1efc24a84d10286 0x1cd44f288d105a2) (w 0x12040bc828b0566 0x1764030845308f2 0x5044f74061874e 0x1c340a589d08517)))) (q (q (q (w 0xa2c26a83c5079a 0x29542b881f303fe 0x21fc429839508a6 0x54454643998bb2) (w 0xeb45c4870c875b 0x193415e87290bb2 0x179c2ec86370c06 0x10541cc891d0eee)) (q (w 0xb9617280a489eb 0x165e374808d00fa 0x5040a183c50e1a 0x114c52a84d1099a) (w 0x1d841cc891d09ea 0xe662ec84150e52 0x68e2ec81a30dd5 0x68c27ac27f0f21))) (q (q (w 0x18dc40985570b9a 0x1e962ec88530846 0x21fc2b882d3171d 0x1c92425c1410bb2) (w 0x1d6c4f483cd0b2e 0x13340a083c51096 0x19ea2cbc5d909a2 0x16cc1b1801f018a)) (q (w 0x287c27b8a1706f6 0x179c0b98a9b0efe 0xbd200fc48f0926 0x7cc27bc2d3028e) (w 0x212e43f877f8ae2 0x6fc374806305c9 0x1c942ce808d0296 0x1e440b983cd003e))))) (q (q (q (q (w 0x212c409875b13d2 0xb961d389cb078a 0xb2c11d8a5d1125 0x1e440a187250dd2) (w 0x50442588130eb6 0x17642cb82e509aa 0x1e94240847908a6 0xb9613f83a70732)) (q (w 0x484268801f09a9 0x1c4a2cbc1a11536 0x5040a183c513a2 0x2823d2c4d1099a) (w 0xf141e68713011a 0x172446540a189aa 0x167c06e857504ba 0x1e9424680a10992))) (q (q (w 0x7cc4f285970ef6 0x7e40ff845308f2 0x18dc2ab83950ae2 0x1eac3df861310fe) (w 0xe9c2ec82e50f6a 0xeb438f40a18732 0xb9624a874911ea 0x1cb447a83ad0e1d)) (q (w 0x108c2ab82e50346 0xe9c32682bd0b9a 0x18dc30184950bce 0xe3c20442e58bb2) (w 0xb940a08b8f0ae2 0x12542f3864d057a 0x18dc30185cd0846 0x2841cc827f0bb2)))) (q (q (q (w 0x2e3c2b842e580c2 0x26c5ba89bc8b93 0x2c9c1a28173037e 0x87c2f38495148e) (w 0xf34374870e8137 0x1ba44da43458e5a 0x185c1a2809b0e92 0xbd413d85c90c6a)) (q (w 0xf244a7409b8282 0x180c31a857103c2 0x2c9c32689b1105e 0x26a0f0c495148e) (w 0x134426681e1057a 0x120413f84950bce 0xe9c2ec82e508a6 0x26e03080a10732))) (q (q (w 0x68c3bd80dd1335 0x108c31b85570b9a 0x18d20f0c7b50bb2 0xe4c2b8840f0b9a) (w 0x27c052808303e2 0xf14389807d011a 0x13344f281410286 0x114c23c848109a2)) (q (w 0x28424a809b03c2 0xe9c2ec80610732 0xf8416e834c80c3 0x1f5a04dc9e300fa) (w 0x242c3af85c71236 0x96a050c5d90c22 0xfbc0f184110186 0x16342d0815b045a))))))) (q (q (q (q (q (q (w 0xc6435880a10aea 0x134c22c83cd1366 0x1dc43b185d909a2 0x8043b087290dca) (w 0x28641f856b0aae 0x954062848b13ad 0x8ec3eb81b70aea 0x284246867f0cb2)) (q (w 0x14b40bc883f0aae 0x1b942aa875d0ede 0x1ddc4c682b50566 0x18743b187290ec2) (w 0x19ea050c29b09da 0x8ec3eb80e70196 0x242a0f0c5e709f6 0xb2418c81f1841e))) (q (q (w 0x26cc0f087930e62 0x26e42ba8611009e 0x134c14d85d90b42 0x116441f85570f9e) (w 0x2e5a107c53909a2 0x30c4d9806507c2 0x19644a87d703c2 0x1c440a88bd31589)) (q (w 0xa1c44741e18f26 0x782143c7b90572 0x20fc2b587cf04f6 0xb263e78287043e) (w 0xb7617d82fd0835 0x19411182290591 0xf145d7829b041e 0xb7426983cd078e)))) (q (q (q (w 0x83e26884590bce 0x7ea0f8c5d903e1 0x7c410d82c98296 0xc6437285551356) (w 0x1dec396870f055a 0x134c1e683c5041e 0x6ba0f8c83f0ad6 0x7c2107c793051a)) (q (w 0x1940ee41f1941e 0x1efc159879108b2 0xa6c26884d303e2 0x8a44ed828683e3) (w 0x16942348575040e 0x13c29c84d50b3e 0x442143c613035e 0x1a444d980810396))) (q (q (w 0x19ac003867b0d06 0x39c06580c502da 0x179c11d87d704aa 0xb22003c3cd0792) (w 0x196410d80819356 0x1b3c3988711055a 0xf3400387930596 0xa6c14383c5098a)) (q (w 0x6bc027848f0926 0x2eea088c48d0c26 0x15d40d7c1c90832 0x76437281950cb2) (w 0x4443bd872d048a 0x123429c85e70c3a 0x15d40ca81ae8223 0x77c5bb87c70f6e))))) (q (q (q (q (w 0xacc157873508b6 0x20fc2ab856b0222 0x123429c85e70f9e 0x1f5c061874a8223) (w 0x51c0ee875b035f 0x1efc15987910397 0x7c414d85d90222 0x1a088c0610142)) (q (w 0x123c26a829b112a 0xadc002400789a2 0x76622d80af0e62 0xacc39682b7025d) (w 0x279416888d083e3 0x7c4122c7350ef6 0x134424681d9000e 0xab40468080800f))) (q (q (w 0x1efc3ad89e90e4a 0x13541e283cd000e 0x44422984790902 0x6ba003c0610142) (w 0x1d7413d875f02f2 0x176439487610566 0x20600381410536 0x183c5f383710d55)) (q (w 0xfa421f868b0b5a 0x48c266806506c2 0x19dc0b687d70232 0x13ec33786cb0cf6) (w 0x39c12a8171112a 0x1962f385390476 0x81c2c289a70cb1 0x1bf42cf85a50aea)))) (q (q (q (w 0x19dc24684930992 0x1f5c44a80c500ca 0x9540b885e701ce 0x155c14d85390476) (w 0x12c20d40a1907e 0x81c2db883b0f86 0x169412b872f0a92 0xb7426581230b3e)) (q (w 0x4664de81e08223 0x44426683c504f6 0x20fc2ab87cf0286 0x26020f0c2ad0536) (w 0x78424684c90596 0x284107883f0aae 0x1f3c30985390bce 0x20e2050c83f0ad6))) (q (q (w 0xac5b7812f0632 0x1b944c689ab0116 0xab4159872d0e1e 0x20fc2b587cf0bb2) (w 0x784507877a83c3 0x2860a080a10286 0x3b405f844f16a5 0x194246813d0276)) (q (w 0xb1c13d87a90476 0x1e440a187250116 0xab415a82b3131a 0xa6c05087bf0eb6) (w 0xc1c21c40658282 0x5400789690032 0x2102050c48108f2 0x176425f82b702d2)))))) (q (q (q (q (q (w 0x5ac050c0a10c62 0x3b614d823b04aa 0x28425f800f0311 0xad4240847903b2) (w 0x286127806101da 0x1eda076c1ef0469 0xaf44658be70bee 0x3b40fd8b6f0766)) (q (w 0x1c4c146808d03b2 0x2845e389e50286 0x120423c8141049e 0xacc4f681f08143) (w 0x120423c80a1048a 0xb3c1d8892e8143 0x50c392808b043a 0x1d6c4f482ad131a))) (q (q (w 0x11e424080a10f7e 0x1c0a0806100ca 0x2bb417a40078102 0x1c3432c814b0aea) (w 0x135426883cd091a 0x87c5b185a080cb 0x1dbc29680650516 0x114c52a86550bee)) (q (w 0x1b9443f88530aae 0x176439487610eee 0x168410f84f680cb 0x20616986590aea) (w 0x28629c84d1091a 0x23411a81450055 0x2844f2871305a2 0x28626a83c5079a)))) (q (q (q (w 0x6c03e83030699 0x5400789690032 0x13341e284bf06ee 0x2040a18453091a) (w 0x11e443f856b0aae 0x6e2ec86130c6e 0x23401582d916dd 0xb44389823503be)) (q (w 0x6c39a89e50286 0x19405081410a72 0x21fc2b5856d0aae 0x18dc23c845300c2) (w 0x6e00385d90c26 0xeb44bd8adb0e49 0x108c2ab856d058e 0x65c33840818eb6))) (q (q (w 0x742d983eb0a26 0xccc18184211036 0x15d41e183230662 0x185c31a85570b42) (w 0x87c4d580e30172 0xb1c50a813d0276 0x2340a587df0eb6 0x7dc28240a18e4a)) (q (w 0x8cc31a80a30b96 0x52c04680a10ada 0x12345e587250632 0x27a41e283c9079a) (w 0x11e424084d509a2 0x179c2ec808108a6 0x1943ef88210ea6 0x242446240a18f7e))))) (q (q (q (q (w 0xc6403e834d0646 0x155c2d283c50992 0x87c4d586170c6a 0x176420a82c7142a) (w 0x1c9404681410eb6 0x11e424089e90286 0x63455b88228147 0xaf45f388df1036)) (q (w 0x18d417a85c30b96 0x28c0e7856d0466 0x1c94046827b0f52 0x11e424089e90286) (w 0x2a0c0a085d90102 0x6c3a987bf0142 0x1842f3800700ca 0x6e03e8354800f))) (q (q (w 0x2b042b5818912a5 0x8bc045814b03f6 0xf14386831900cb 0x263424a84d311ea) (w 0xacc0bc82b50e52 0x6bc43840818ec2 0x1d740bc80810282 0x176439487610566)) (q (w 0xc7c04d40818536 0x9ec08c87110143 0x250414882c28147 0x1b8c051411984e2) (w 0xf142688453164e 0x12542f388f509a6 0x28e14d82b5055a 0x9c449585211281)))) (q (q (q (w 0x194387417986c6 0x134c47a8453078a 0x1cb44c6831909a2 0xad404084950146) (w 0x16c457740658566 0x116439782570dea 0x125423481230222 0xf1441140a3964e)) (q (w 0x26f404580a3099a 0x50424a81430e22 0xab414d861d04f6 0x9ec3984111931a) (w 0x2c9c37185390222 0x44614d84950bce 0x2942048c08b0121 0x19242cf81cf8c06))) (q (q (w 0x133422980910aea 0x24624a85e70bb2 0x2441e280a103f5 0x22c167827b0ef2) (w 0x50c4c6870f045e 0x179c088872d08c2 0xab4040849509da 0x1c03281410566)) (q (w 0xccc4f2406580c2 0x2f4c44f834d0de6 0xc6403e87cd0136 0x114c1e280918e26) (w 0x179c26884d311ea 0xeec4f240a1892a 0x227c04d834d014a 0x13341e2831900fa))))))))) (q (q (q (q (q (q (q (q (w 0x3b40a180a30e26 0x179c30e824f178e 0x50414d849509da 0x20403285390142) (w 0x2b5a040c061000e 0x2ccc5a180ed87c2 0x50c38980dd0223 0x12542f380810ef6)) (q (w 0x18400380650142 0x206598863680cb 0xc642ec84d108a6 0x1840038065092a) (w 0x4141298b748143 0x12545238b270dc6 0x8ac2d241058bce 0x2062ec808083b3))) (q (q (w 0x78659983e111b1 0x2341a680830646 0xf3438681ef80fa 0x114c52a84cd078a) (w 0x50424a83190102 0xf340f7871083e3 0x12042668005078a 0xc6444f808108a6)) (q (w 0x41413d8141092a 0xc6404041f183e2 0x1c3c18c81ee83ef 0x50413f81ef825e) (w 0xf341e2848108f2 0x7dc24a8453099a 0x65449541f183e2 0x1c0f8806083ef)))) (q (q (q (w 0x2c82050c0a100ca 0x27943db85750a76 0x180c30a89410c92 0x18dc511856b0b86) (w 0x7c626884530846 0x4143bd80dd1665 0x77c3db81a90f26 0x173430186171282)) (q (w 0x176421186370ada 0x4420d4c735092a 0x1c4c03e808d0106 0x13344f283c5079a) (w 0x6a422984790902 0x179c24a81f10282 0x19405087610bb2 0x56a003c061000e))) (q (q (w 0x227c376834d0666 0x1f345e9807d0136 0x134c22983c50632 0x1ae2030c5e709a2) (w 0x23cc3c24065839a 0x1dac3a282b30aaa 0x27c42ec88010f66 0x1c4058b59000e)) (q (w 0x6a60b98b148143 0x7364a081cf15c9 0x18cc2e585cd167d 0x73e2ec8ae50aae) (w 0x4ec12b80bf17ad 0x24ac288848d0b6a 0x22c0a58b15036a 0x73c115871d058e))))) (q (q (q (q (w 0x18fc01888030aee 0x179c0d48801055a 0x1d144c682b30f0a 0x27c414d80a1056a) (w 0x19ea05fc0070ed6 0x6e406280cb032e 0xd8c37a816d0e5e 0x2b9440785a306fe)) (q (w 0xf4c0fd416d8aee 0x8ac38e808f0296 0xc4401816d043e 0x2fc2408a45073a) (w 0xacc4c687850352 0x1d1440287c90c3a 0xa6c00389f10ed6 0x1c3d980a10c7e))) (q (q (w 0x2fe01888028143 0x15c40f984f70f65 0x18dc43f839516b2 0x2842ec880b0c26) (w 0x68c5fe41a9800e 0x108c31b85570b9a 0x2004050876b0bb2 0x2fa0d1c00713e2)) (q (w 0x8f411f8027134a 0x26643cb825b0aba 0x93c40287c90342 0xf720efc17311ce) (w 0x15dc2728191101e 0x239c0ef829d017e 0x93c1ce863f0f92 0x8f452540bf82e6)))) (q (q (q (w 0x6844cc855b0b32 0x30ea0d0c2290446 0x5cc05f81a10712 0xe743d988050f92) (w 0x20040d18a4517fa 0x1ecc0d489f10ed6 0x194438e40bf800e 0x192c10f822b057a)) (q (w 0xc44018577039e 0x108c31b856d0c06 0x1c3b585e70bb2 0x6860d4863f0142) (w 0x6a431f80070061 0xbd44d3879c8347 0x8ac38e815104f6 0x68c401816d043e))) (q (q (w 0x93c0d08a45073a 0x1dac40287c90c3a 0x6a4050800713e2 0x15dc5de40a189da) (w 0x2fc0508c308343 0x6ba003c0070f66 0xb0461a40a18e52 0x30c4b0867709f2)) (q (w 0x13ec0a380a10e96 0x1d8c2f3823b0d3a 0x1d843b887290eda 0x21c420a891d0eee) (w 0x2fe17880a48143 0x1c340d1c08d00fa 0x13441e283cd0282 0x2842298a55099a)))))) (q (q (q (q (q (w 0x1054330891d0bb2 0x28626180070ec2 0x286050884d0eb9 0x1e5c12d80cb1471) (w 0x224c0ee41a982e6 0x1b0c27a81a90256 0x6be44a88210db2 0x3b620680ed0895)) (q (w 0x1c5c05fc087017d 0x1cb403e80ed01aa 0x176413f8bd30e1e 0x54413f870e839f) (w 0x2a6a0efc5e7039e 0x6a414d812b102e 0x291c36c86c303be 0x179c2ec80ab035e))) (q (q (w 0xf142298895074e 0x41461941af8cc2 0x204c38f8151039e 0x19841e383cd035e) (w 0x28426180070bce 0x134422c8453175e 0x18ea0d7c4d3078a 0x6a414d812b1572)) (q (w 0x514076412b88a6 0x1b0c095877b01ba 0xf3430986d90e26 0x1cd43dc8667078e) (w 0x114c22c81af0f6a 0x2ac5d784d109a6 0x130c00385e70bb2 0x4ae44a83a70142)))) (q (q (q (w 0x48e092812304b5 0x5cc4cc86e70f2d 0x3a421f8b84835f 0x16c42db823f1076) (w 0x48408d89ad1126 0x23940df8045035e 0x13342cb83c90b3a 0x22540b98a1f0246)) (q (w 0x176426080ec808b 0x4bc173813481d3 0xf641e9808701e2 0x36c06a870f0e2e) (w 0x179c0ef80e901ba 0x50c0a084c3000e 0x2ac050812b008a 0x3a61d384cd08a6))) (q (q (w 0x1cd416680dd01d9 0x1334229812501d2 0xe9c05085e70bb2 0x4ba074c12b0282) (w 0x120413f870f0346 0x432091c1df08f2 0x1dec03e80dd067a 0x3a41e281230e26)) (q (w 0x130c00380ab008a 0x50c0a083a70142 0x9fc3c340458256 0x204c13d879f020a) (w 0x1c02287b50cc2 0x19c2022c0a10986 0x8ec06280cb01ce 0x772074c5e71126))))) (q (q (q (q (w 0x8f44cc41058cc2 0x167c11184f91242 0x288404141238b46 0x51431d80db01aa) (w 0x1c4c14d807d1686 0x7c1e685570352 0x3cc2ba8123078a 0x199c3c986130752)) (q (w 0x1b5436180e9020a 0x2ac0b98a1f0db2 0x123444a84c30bb2 0x7e24a848f0926) (w 0x3a624a866109e9 0x18ec11185570fd9 0x1edc17088d11116 0x135422986130e6a))) (q (q (w 0x225c53a832881e7 0x30540ca85131512 0x2c2a082c5e709ca 0x11e4240800f0662) (w 0x5145a1874b0d6e 0x3cc1e283cd0e26 0x2aac37e81050f6e 0x1dec1b186d501ba)) (q (w 0x3a439a87b90cce 0x130c2ec8c27003e 0x123c249848d112a 0x156c2cb40f3892a) (w 0x3cc2638895003e 0x150a00fc4c3000e 0xf4c1a683550662 0x120435b89e50636)))) (q (q (q (w 0x1d2c03e8b4308f2 0x1cd43bd871301ba 0x5040a1801f01d2 0xe9c05085d901e6) (w 0x7e2618007008a 0x7c3da86611025 0x130c0038045092a 0xb7427d86a0803f)) (q (w 0x11441d869c808b 0x179c27d82dd0cf6 0xf2423484cc808b 0x15e4192884e8143) (w 0x416523882081e7 0x24ac13882090231 0x23d4030870c8233 0x1054330891d003e))) (q (q (w 0x18626180070ec2 0xc645078bd30e41 0x13a427e862f0247 0x2f4c3b284088257) (w 0x68e2a5834c826b 0x1f404d889f0e02 0x1c9418c8bd30f9a 0x1ae40fb81188353)) (q (w 0x116426983c70d66 0x12c47b41bf89a2 0x2bca0e7c41b083e 0x6a40df81cf07c2) (w 0xf1c0488661020a 0x114c22c83c5079a 0x179c2ec84d109a6 0x71c37a4091912a))))))) (q (q (q (q (q (q (w 0x72a0d4c7fb0b0a 0x176433080e909f2 0x13e43eb40e9892a 0x283c205877b0186) (w 0x3a433383a90632 0x2e0422985750af6 0x13b424684c309aa 0x225424786d50c3a)) (q (w 0x2b02074c0910926 0x1c041a083bb05e2 0x1f3403e80bf069a 0x198439281470632) (w 0x22a461481b8837f 0x6dc0ca859b112e 0xbfc19187930392 0xc6403e8145069a))) (q (q (w 0x6fc33387130c26 0x142407483c5079a 0x125424684c3082a 0x244249848f0db2) (w 0x6a45c040e9912a 0x14ec18c801a8353 0x19840df87250397 0x1c4c0e587b6837f)) (q (w 0x6a41e283cd037e 0x105435486f901d2 0x24424a8493091e 0x3a630e84ed112a) (w 0x3a43dc86611041 0x130c0038091092a 0x2466138061003e 0x176422a83190255)))) (q (q (q (w 0x24429880e98a4a 0x7c261800700c2 0x4942f380a280c3 0xf641e9815a8123) (w 0xc8c3ee81e08147 0x1f4051834d017e 0xc640a081430e1a 0x198418c8777113e)) (q (w 0x4ae26180070ec2 0x6a61ec83d313d1 0x107406d80e305e5 0xd3405f83230606) (w 0x1f3403e889f0352 0x19843ad87250632 0xaf408783be817f 0x73c21a8bcd0932))) (q (q (w 0x130c20a84cd078e 0x43e20f80e3020a 0xf140f784f904ad 0x83422980c3099a) (w 0x278c20789030daa 0x2dfc417864915e6 0x16dc2d783e107d2 0x28444a85e70bb2)) (q (w 0x5e20e5c319113e 0x15dc0fb8827101e 0x1e24048810e82f3 0x2bcc50787650a76) (w 0x50427685e717a6 0x43a048c3190142 0x72c0bc809108a6 0x187408280a1017e))))) (q (q (q (q (w 0x22540a085e70bb2 0x1c330801f0256 0x24603081430986 0x1c9418c889f0351) (w 0x50c0488495037e 0x1984030801f082a 0x26a048c4c3000e 0x29c417f828d07b2)) (q (w 0x36c37986b7050a 0xc642f3811101ba 0xa1204dc6130f9a 0x1adc043813d05be) (w 0x1f345e98a0f0de6 0xd42e88504817f 0x27c04186f31666 0x27941e9808d0126))) (q (q (w 0x123405f84810c5e 0x50c389807d0136 0x1c33381410bb2 0xc6444f87cd0986) (w 0x186030801f0122 0x3a2048c53b09f9 0x24e26180070a5a 0x18204dc5390ec1)) (q (w 0x231a00fc01f0126 0x63413740618652 0x27e09289d48127 0x134c26884591365) (w 0x954065830e817f 0x7a074c17704b6 0x6cc346410f8506 0x4960d988708223)))) (q (q (q (w 0x30c4b08045017d 0x4440a2823b0e96 0x1ee43da83cd0e26 0x225400f85d90e6a) (w 0x134422984d3021e 0x182022c01f024a 0x7434e83c707d2 0x8ec266841f083a)) (q (w 0x1a3422980e30d6e 0x13ec0d980ed1686 0x763dc87350bce 0x70c118839306a9) (w 0x13341e28251014a 0x1dec379809f010e 0x7406e80db01aa 0x50c389807f0142))) (q (q (w 0x7c2ec801d8282 0x7c0928045021e 0xc642a08354808b 0x134c1e2806180fe) (w 0x72022c045003e 0x7c2ec80450506 0x2c7200ec01f024a 0x19844ed404581ca)) (q (w 0x28614187b6813f 0x19ec1f880410609 0x1f5c06180c5081a 0x9b413582091186) (w 0x2f2c1b184cf008a 0x124c24a85e708d2 0x2f4c229823b091e 0x27cc14187b50e6a)))))) (q (q (q (q (q (w 0x7c2ec84d508a6 0x298a05fc01d112a 0x230c16280e9051e 0x114136826b0412) (w 0x1af434286c3099e 0x1ed43dc89b31796 0x13141e683c90506 0x22542f380ab017e)) (q (w 0x7424a823b091e 0x2c433b40bf803e 0x2c63eb811b09f2 0x1abc1b1822d1209) (w 0x954337867b02ee 0x13bc0588121018a 0x133c4f981b709ca 0xce403440b18476))) (q (q (w 0x1adc06a86f3034e 0x39639a8bd30e96 0x12044f283d313c1 0x28429f80e508f2) (w 0x1fc0a187130162 0x50426482830f6a 0x22540d985d9017e 0x7c00e848f0926)) (q (w 0x2862e8811e803b 0xebc22989e515e6 0xf1444f835109aa 0x21a403f80610632) (w 0x7c0d985d90506 0xf4c4f240b189da 0xc64389889f07b2 0x2c4141814300c2)))) (q (q (q (w 0x6cc346801f003a 0x49400f401d803e 0x2c6296801d803a 0x1f3418c8a0306a1) (w 0x1ed405fcafd00fe 0x1edc39a85250a66 0x7400f80b1021e 0x7e0618856803b)) (q (w 0x2c656f8163017d 0xd0400a80a113c5 0x18444f8351075e 0x28618c85d900fe) (w 0x1eda05fc00f0609 0x14cc3da40e58a5a 0x3b60a7876081d3 0x192087cb4d0f95))) (q (q (w 0x4640c8860d0452 0x1964958941039a 0x15ac5af829513c9 0x176449288590f9e) (w 0x27d4023411188fa 0x5544d784e10dba 0x374209411988fa 0xd601a81888237)) (q (w 0x257c0ad8b510659 0x11f43328155135e 0x279c2e38292824b 0x1d82095c65f0e66) (w 0x49600e876b024a 0x1e145368289035d 0x15742ad82750c8a 0x149c5138951101e))))) (q (q (q (q (w 0x1ecc1b5857714e6 0x1c60a88050156 0x49429685e7003a 0x2afa0bcc01d1002) (w 0x5b42d1849b0b12 0x2220b6c5770bce 0x15ac2b6859f078a 0x30bc14d863b0aae)) (q (w 0x87c11582230e3a 0x1f2430e857702da 0xdac02084ed100a 0x1e1406185cd00de) (w 0x283c42b8af30e12 0x1f3400e85d917a6 0x292044c319113e 0x5441e9834d0776))) (q (q (w 0x87c115871d00fa 0xdac13f878502da 0x20143e4861d0f66 0xc640448a45003a) (w 0x494296817909da 0x2d9a044c01d000e 0x2d9c3da40a58cca 0x2d9c08d877a82f3)) (q (w 0x104c06181790dd6 0x1dea08dc47d0a5a 0x9dc5368289035e 0x254440787930c8a) (w 0x156c60a85270e56 0x1ed42bb8a730aba 0x46c332836b0f72 0x14b400e85e70156)))) (q (q (q (w 0x5208dc089024a 0x43c08841798f76 0x1efc4d789e8821f 0x4140fb80648223) (w 0x167c1e284d9091a 0x43c08885770bce 0x176431985570ad6 0x173418c889f0a5a)) (q (w 0x1c4a032c47d0db6 0x87c115805902a6 0x1bc59e816d069a 0x2f4c50786f30ef6) (w 0x194332836b0f72 0x14b400e861d112a 0xfc418c889f09da 0x22408d847d0db6))) (q (q (w 0x7d431d4065824a 0xccc00a856b15c6 0x1c5c0378b3d069a 0x227c2ec8bd3141e) (w 0xfc42e885cd0632 0x1c1a044c47d0db6 0x2041c7861502f2 0xacc39380df01ae)) (q (w 0x104c06186eb0f12 0x203423e876f0cca 0x74032880308aa 0x11a040c0650f6e) (w 0x1994319856b0f76 0x173418c889f0bb2 0x200c23e80810db6 0x1943db801d00ca)))))))) (q (q (q (q (q (q (w 0x19600e8566808f 0xf2c2cf4081808e 0x1a444789210e26 0x95c3798177053a) (w 0x13bc06180d504b2 0x1adc3c98ba50476 0xc8c0c6827d0292 0x3cc2938951101e)) (q (w 0x1ee423e8bd30bce 0x1efc3da857709ca 0x294095868d014a 0x20444a80470366) (w 0x150405040698d02 0x17c413285148103 0x11c20a8080814b 0x199408c404780d2))) (q (q (w 0x11c00e88030f6e 0x20632f858a80d3 0x74034824f0061 0x1c1c2801d17fa) (w 0x196032801d0f66 0x174c1848a6504b9 0x18ec42a840b0aae 0xc206bc0dd0bb2)) (q (w 0x194034801d0102 0x1eb40d589e4803b 0x1ed406b88d10626 0x37456880690e6a) (w 0x1c9c1f785d10b8e 0x7423e88550b9a 0xa041d3403180ca 0x141200ec031003a)))) (q (q (q (w 0x1a018c1870642 0x2934003c1230c5e 0x13a42ec831909fa 0x74034853b0162) (w 0x13f4044800680cb 0x2c427485d90632 0x93c00e80690a76 0xd7c4cc400780ca)) (q (w 0xee42c7401d935a 0x270421982150a2e 0x17ec32b86590b9a 0x1a607c887480cb) (w 0x147a040c4a90851 0x273a044c3350a7e 0x170421440d78a62 0x3ce46483fe81bf))) (q (q (w 0x237c087c18f1831 0x1682088c5a70c12 0x233a08cc5590a6a 0x1eba08dc5bb0b8a) (w 0xdca091c0ab000e 0x4b43218163030e 0x2d542158343068e 0x1364091809d0f62)) (q (w 0x45415c81310226 0x18cc0fe84dd029e 0x44e30a84770c6e 0x48c0898b2b0f61) (w 0x44e23b84dd029e 0x1144098842d0f61 0x48c08985bb0b82 0x11dc26e8615029e))))) (q (q (q (q (w 0x1ebc00387b08227 0x4962fc885a8247 0x4ae0b381690ba9 0x4c63c080ab0f05) (w 0x54e00380ab0de1 0xd20b3c32f0851 0xe6c2118953056a 0x19941eb83150ad6)) (q (w 0x5b62538a1a806b 0x59a0bcc8070c95 0x11fc01a4167894e 0x6a62538ac6806b) (w 0x6ae53c80ab1625 0x17f421485d10a45 0x6fe2e88428835f 0x21920e1c5f91315))) (q (q (w 0x25620e5c5770456 0x128408941cd8476 0x37e2dd80de8227 0x2020eec3af17f5) (w 0x298413640818bf2 0x17f4383819503ee 0x4bc29c823b10f6 0x17a4141827f02b6)) (q (w 0x2044f4827b000a 0x641bb830514de 0x44c4af800f002a 0x1633281550352) (w 0x29ba0efc14f0351 0x78641689290882 0x7be2b0855913ad 0x7c62fc84a90d7d)))) (q (q (q (w 0x10220f9c07d0e1d 0x20aa0fec96908f6 0xc142144207854a 0x2ac3cc420f8606) (w 0xc3d8421d8f36 0x1ab437b85688463 0x18a430382ee8467 0x1f9211ac46b140e)) (q (w 0x96a11fc0ab000e 0x2bcc06185d11816 0x189c229855710ae 0x91618c85dd0c52) (w 0x9960b281690a3d 0x9be3a185fd066a 0xa1e25c84b3025d 0x4c63c180070261))) (q (q (w 0xa2e0b4816512e5 0x4ae1f685d90255 0x12a40e1428d8c26 0xa2e19a828a8387) (w 0xa3e20584530c59 0x4c00680170de5 0xa4e001873e8523 0xa3e18484f3051d)) (q (w 0xa3214ac4bb06ed 0x1494431428d8bf2 0x1412157c16902c6 0x5a40b183150ad6) (w 0x12e41bb42b58bae 0x34428342b78966 0x2e2a15cc23b0192 0xb162fc83bb0782)))))) (q (q (q (w 0xadc2fc812d06ed 0xb16162813c856f 0x74a163c3e701d5 0xf9c1ff41d38192) (w 0x12ec08b81388593 0x51c0ed801706de 0x230208bc2bd0522 0x12d409e809501c2)) (q (w 0x3400b811706ee 0x51c12781d50026 0x45e15e83f70522 0x16cc1f28371111d) (w 0x7a447887510e72 0x8ec3eb82590512 0xde429680cf0be6 0x3438188b9022e))) (w 0x8bc013002e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,139103322169537),(3,16980287575),(4,116560313360519),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,127557309071505),(14,262473816140654823666065154054),(15,125908847075349),(21,62871669684270893737582734),(24,73753182891143744342892677),(26,76473007712833683328499880),(29,7342691439533838475398),(34,14647106643980540108804),(35,1139537163856961623),(39,1491011),(43,113260906021007),(48,125908377272489),(50,77380661294731186580938902),(51,81073589989720068),(52,127008023134391),(57,7674566190327676371077),(64,1148541614467727558),(65,66800826099900788803485832),(66,98967322140813),(68,9076838540038265708710),(72,9003074084491283415236),(73,105014568083478),(76,604186074244249544311061151885),(77,12886278249),(78,77380587633871626778149073),(79,1148557009174118593),(80,76473118415829319271751849),(81,981899629007347752),(82,292187098568775833105157578807),(85,16979255381),(86,12885344308),(87,1148557008100139191),(88,1044962122512638121),(94,100067639189659),(95,65894242622850079749456006),(96,9076622340864584368191),(99,1040445876421034153),(107,495452590436827177),(111,134705074331846),(114,15436611689),(115,4353823444802960957447),(116,15302393961),(117,84024698282161779601981458),(118,123706333732904),(121,414377898989232148),(130,139645896450142),(131,8560172038749244022866),(133,1076480171736342663),(135,2150098843603716459575852614696964),(136,170161622491003269625875519473963753422852),(137,1153060607929049303),(139,3306287810362939415924320216997941),(140,563010433339228201),(141,9298271529816292950212),(142,68726725247027),(143,9335151507164830122189),(145,139102583783508),(146,1148555359034204353),(147,391858251249393671),(148,1148555359436939457),(149,9335178536458236108963),(150,1108007568822427798),(151,981897982156111924),(152,139102583685172),(154,604184865318402917431044898984),(159,119687714902983244872368169),(166,123709958094993),(169,1139490979067232343),(171,1040433780048076967),(172,17614035657403322253988199937570127876),(173,981897982156013608),(174,454910295300022313),(175,218259904036963),(176,224307217989731),(179,1108009217821393103),(182,1153045214430683343),(188,38387748699819012279222310),(189,10773348923201055662084),(190,10773389486384832880644),(191,9335097462319832473769),(196,810742502202318980),(197,1026919682362613892),(204,468430989786751023),(206,628947897455209185316324098214),(207,1499243),(208,38387748672796861537787926),(209,8043717277023198052487),(210,9371986446864738533545),(212,1153045214095073440),(213,9335034403677772824780),(214,1416257950998180652974289447206087668671856644),(215,8781690632659889864870),(216,1035923583082487942),(219,468430991934283783),(223,1108010317802823878),(225,1148557009174143191),(226,1148557008704381135),(228,4058752127206894788649),(229,572013782893928465),(230,30240126844950),(231,2393586807350302404074756339515468),(233,14647097636781151133702),(236,486445939729702929),(238,122060220801231),(239,1153045214095073473),(240,40878243815287169830565004342834913412),(247,2535571091334512887541831674511366),(248,1148557008301646014),(249,98965240840208),(250,851279296895164548),(251,4685941425714630156329),(253,62871669742819887916654734),(254,604183958476455246671172452557),(259,562979093835259945),(263,74357129229031411410845828),(264,105014636109975),(265,837769598330101906),(267,67102983767830900373586054),(269,16040902799),(270,1139528367697477686),(272,16912449590),(275,468430991464464431),(280,117660629925973),(281,307042076882518952194490089516),(282,37782953690057279629918254),(283,4612217497064990793783),(287,139103254085719),(290,8449568121207269064757),(292,125909182636167),(293,76473634987712128721838227),(294,139654017630414),(296,7674566190327542120583),(305,3837138962656239214599),(306,1108013067185733795),(307,34088551759894),(311,127558852304982),(312,69825901346878),(323,9408843898519966613556),(325,130857387614371),(326,1148557007630540963),(327,64380760693730304969900069),(328,1573027),(329,116559172141143),(330,1004422578101125283),(331,119859586490514),(332,1026919679476473908),(341,869298644079460476),(343,125908376903785),(344,66498778860209895488528425),(346,139103590523043),(347,9408807864775145185430),(348,2393537284609763111715074948112390),(354,77077212323189069018562710),(355,688330328327572896684830023730),(356,50583239294995),(357,106115690905654),(362,74355690216365974753656982),(363,563000534983155748),(365,4686027002354558885958),(379,80273342496835),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(390,1099005318040723589),(392,1459221259950268420),(405,1468220762757849094),(416,1035945575865442438),(420,57180980633648),(428,77380661294707545201705110),(429,68726724984883),(430,6641476438214268321824),(431,32038969464754120205443078),(433,15053020595190753755202),(435,923326993851793540),(438,932334193106534532),(440,4353900032388126728239),(441,986377388634980484),(442,59848580340443732211957862),(443,119860593524899),(446,563017031013433421),(448,6912925781),(451,15053034108739421585474),(467,15302197353),(474,495453137709432877),(509,4686022498755199959087),(517,120960574849172),(523,454896551404675113),(526,51682885550102),(533,122060220711062),(536,123709488226454),(539,999887088273965119),(541,52232909922324),(550,122060220252295),(554,126455112343654),(558,1148557008301703388),(560,98967321649204),(566,68723436593188),(567,572024230804701231),(579,138553499295956),(590,1153061707239112815),(591,311992929939422362203222278210),(608,12953346100),(615,55528894382085),(627,213861857525859),(629,15436906723),(631,468430992672481327),(635,1153061705292939440),(636,1819512527668027438),(637,531476438915145747),(640,1062977070777794724),(645,572022030170824763),(646,98966181019700),(653,1008928926910283980),(654,1071984270166769830),(659,69825901404230),(661,486445391383175204),(674,468412297619251205),(679,53332622876752),(680,876598),(681,3837386693622234521641),(682,9408979015304142626978),(696,130307430383788),(697,138554371571884),(712,139654017433774),(713,15033172008),(725,69825297104947),(732,631424986976103888759909777558),(743,9335047913926496256052),(781,3910993502292410744876),(783,37783470230429187420225597),(784,4612240007916302082068),(789,129757741392005),(796,1148536116574019782),(798,35667149065308140458000406),(800,2662693),(807,69826371108926),(809,1148557008569901229),(812,1153061708313116862),(813,9335097462319832735908),(822,53332018872340),(823,1769950938648330244),(824,1787965337157812228),(825,414377898519330836),(826,1751958533056086060),(827,1823994134176776196),(828,3318039),(829,1842008532686258180),(830,135254628819094),(835,2555875795948240607453007583739926),(838,426024),(839,3350807),(842,1139534415615606976),(843,837764099563724943),(845,262473513614020486333089488900),(847,9445872504003733717197),(849,1769972931565568044),(850,14352044320389790793794),(851,1783483730447679532),(852,14499618272979467206722),(853,1819512527466643500),(854,1842030525603495980),(865,3252549),(866,3318085),(867,1783483730447704105),(868,9003042556542897201189),(870,3252551),(872,3318087),(873,1144039660952993897),(874,14942340130748496445506),(875,4058770141607484596265),(876,14610298737421724516418),(877,125908847075538),(879,968391031162069127),(880,3318097),(882,9408979014204631015586),(886,756685010740740136),(887,1026900988382969956),(888,954843394345042004),(890,307042076661112988414421516332),(893,1134987379439861884),(895,311994441502579288907440308268),(896,1143994578694602878),(897,963850593599782998),(898,819735405523927094),(899,1035908187637710950),(901,69825901404198),(906,46733271162933),(907,810728206269186100),(917,572013784303329321),(919,29140078370836),(923,4612176960270029594628),(925,3984965149811403989012),(926,8117526758669507674244),(928,391858251249369095),(931,138553499295951),(935,74357498236005667501695111),(938,563007134804615245),(940,68725181653069),(946,70126147096801536703266948),(953,11275624553),(959,77380661362292328756682940),(966,68725584339004),(970,125908847091925),(982,9335065928322052685958),(993,2150098844208105591415721020260358),(998,15369674899),(999,9445881522747256512685),(1000,968387732627292295),(1001,77380587633871626778149068),(1002,307042076661112990063823175724),(1003,32989040254996),(1004,33551491928950896100589612),(1006,959359089606967336),(1008,1035926878865449012),(1027,4538430527368699109414),(1031,69826371084375),(1039,68726724984891),(1043,463924093772251215),(1044,572025880072405054),(1046,1108003719121903763),(1047,69825297276990),(1048,9408852908468268966048),(1049,73753035317191151109456005),(1050,4612154448320481591313),(1051,1153061708313116883),(1054,531458844581601302),(1055,9445881522748330311893),(1056,9003074083391570354340),(1057,1148539965200285846),(1058,17114521810),(1059,69827377725500),(1060,116558367064148),(1062,1482792),(1064,12080021544),(1065,9408979022452780179644),(1066,120960574963893),(1067,125908847075476),(1070,9408852909568585900192),(1071,32040223973969267557703701),(1072,140202833838273),(1074,60480052396080),(1075,122060220833975),(1076,128105990357032),(1077,9003074083391570215081),(1078,12885344296),(1079,12952453160),(1080,442408),(1081,9076843046387410722982),(1082,127008023134358),(1083,572025880072536158),(1084,30240126828564),(1085,135255031472338),(1086,1099002018432434381),(1088,1139531666433941652),(1089,69827377872958),(1091,3173137230899041058820),(1092,120960574922900),(1094,1143996227424780340),(1095,262470492037476332793191841836),(1096,968383332164452484),(1097,454893802491289620),(1098,67),(1099,47832447107091),(1100,125356406022196),(1101,633901773675207329297907171490),(1102,127557107761288),(1104,135254360342663),(1105,98966851813428),(1106,1108003719122149526),(1107,468430992873914404),(1108,463901001410486280),(1109,7932955736241568268438),(1110,123709488152726),(1111,77078245444448234050519202),(1112,9335052421375286984858),(1113,140754602959056),(1114,9076843046387410083975),(1115,463926291520200745),(1116,10134519894),(1117,68727664771125),(1118,69827377766453),(1119,68726255484988),(1123,3763487110841554223108),(1125,9445881522749001547998),(1126,3689691126247949647876),(1127,76171329691790631067287748),(1129,32989040255012),(1130,15302320228),(1131,4612172464368527048740),(1133,572024229798355023),(1134,8560320698775009263749),(1135,531458844581601318),(1136,3984965149814021595204),(1138,3837377660034230853670),(1140,572010484829167686),(1141,69827377856604),(1142,76473634987712128990462130),(1143,66498779337645340180627590),(1144,53332018872373),(1148,67623992074260),(1149,35667370430758767011749926),(1150,563009333223923732),(1151,4612172464368527114300),(1152,563003285440069692),(1153,117112082825397),(1155,53332622876704),(1158,531454996156563478),(1159,4686004476659773259838),(1160,68727664844892),(1161,1148555359906676919),(1162,68725651243059),(1163,563000534983155732),(1164,9003078578194030895300),(1166,9371909852130196578344),(1167,53332153114644),(1169,1139534415078768836),(1171,68725181423666),(1172,1108007568553975958),(1173,572014334193680422),(1174,554007631661555782),(1176,1013430876867526816),(1177,9003056068993060806820),(1178,4353895502397200211990),(1179,1098996520874180756),(1180,12953346088),(1181,139653278580841),(1182,68725315903508),(1183,463926290647785513),(1184,69827176489054),(1185,68725181661204),(1186,69824827498575),(1187,9076811512392852299974),(1188,1108009218089869510),(1189,12282396724),(1190,118210789040275),(1193,77380587570812985120686244),(1194,8389304373),(1195,138553766936681),(1197,127557308047429),(1198,1153045214430601376),(1199,1153060607928934560),(1201,1153045214095081632),(1202,68727664844860),(1203,117111142907997),(1204,1031444175731146949),(1205,114362497957957),(1206,69827377741886),(1207,17181712591),(1208,69827377815646),(1210,118211795779765),(1211,1013430327111630998),(1212,1148541614467629206),(1214,8191210148874247389329),(1215,1044962121102721159),(1217,56631627399206),(1218,468396903785209861),(1219,954842291477291049),(1222,1139516821281816738),(1223,68725181661237),(1224,105562780344361),(1225,74357719601440902302277839),(1226,4353895502396998885398),(1227,9261364533069014925476),(1228,454896551270432809),(1230,563005482785480745),(1231,1747442840008957956),(1232,4612172464368527310884),(1233,53332018831392),(1234,2150190453584585897409895756611588),(1236,131398888128560),(1237,869296994543485073),(1238,454892702778335252),(1241,15053020599039849799746),(1243,463926292258414633),(1245,1153045214430617760),(1247,53332018855953),(1248,1130507972356915350),(1249,14430101639),(1251,123709689569413),(1252,140204712845505),(1254,77380661434362020106969276),(1257,8191210140627239051399),(1259,2028404386586195586886435954900998),(1260,35667149065325183895003177),(1262,936862535100989575),(1263,4685941425713019543593),(1265,139102516822221),(1266,119860593524928),(1269,7674732831760427630725),(1273,7181500496),(1274,1153060607929049248),(1275,14899929223),(1276,138553766772803),(1277,69827377799228),(1278,123709823770784),(1279,4649056922774018572332),(1280,8389484636),(1282,118211393142934),(1283,8389361723),(1284,9408965508355497582782),(1285,4353900032388126597161),(1286,572024230804594735),(1287,125908847075509),(1288,1144040764491153513),(1289,9408979022453853921468),(1292,127008492937426),(1294,126459139350633),(1298,4353679326866038972454),(1300,15302156393),(1301,4612172464368527310916),(1302,1026940575633997924),(1303,122609976475774),(1304,4353900032388126400519),(1305,16912449588),(1306,126455917649972),(1307,35667149065323536439697440),(1309,860252403705200678),(1310,97926681151980904263548932),(1311,486445941273698372),(1312,9076766462650871070886),(1313,968378385771675814),(1315,69826908086366),(1316,572022031244877918),(1319,130857387729111),(1321,36876591371251481760382997),(1322,9335047913926496157736),(1323,1144032512986611838),(1324,127008023158934),(1325,981901830581166272),(1327,118207567093831),(1331,3837386693623241170985),(1332,118203875909655),(1333,58830852235332),(1334,572022031244574779),(1335,8043748802220791185540),(1337,572016533216993321),(1339,990909029164556421),(1340,981902380337037398),(1341,118211594346631),(1342,50583642480708),(1343,138546988802140),(1344,127008492937429),(1345,17046683700),(1346,122408425186410819356295234),(1347,119688342092277903713206338),(1349,1004420928631717972),(1351,1044962120297414791),(1352,122609976574144),(1353,3837386691973973729321),(1354,563007134804607024),(1355,109408320004134),(1356,4612154448320481894468),(1357,486444288650321940),(1358,1044949476517675141),(1359,68726725247067),(1360,127008492937366),(1361,1108003719927685318),(1362,135254360342735),(1363,609136625549358428175966994566),(1364,127557309087877),(1366,77380661420849021262217422),(1367,936857587298787463),(1368,112713230590085),(1369,8523395679379461947524),(1373,1468220762757849127),(1374,4353895502396998729735),(1377,140202431144134),(1380,140752589545632),(1381,1035950524204638342),(1382,8191286718314249896081),(1383,81922005327925),(1385,1108007568553951415),(1386,9335065932723455115348),(1389,486445940870610961),(1390,950348591616041092),(1391,127008962683044),(1394,69826236964912),(1395,7268503610982702424105),(1397,1108003720128938134),(1400,1098999269787607236),(1402,53332488618001),(1403,59380540940324),(1404,64878367359026),(1405,16913301571),(1406,8560329707623531487365),(1407,114362498449541),(1408,1153045214564843713),(1409,1098999269653364869),(1410,4686004449718382747689),(1411,15503909011),(1412,4501537032622733451317),(1414,2150175606465544500002193808932908),(1415,17047142519),(1416,5704802357),(1419,68723168157716),(1420,2576128490155799620174094440783916),(1421,7248584771),(1423,15089819494550180372486),(1425,1148545463832297679),(1426,1153061708313141438),(1428,17114521813),(1429,1139534415481462938),(1430,1013431976714305617),(1431,7084369478403434397844),(1433,125908377288852),(1435,14362787959),(1436,1040449725517054102),(1437,81922005311538),(1438,123709689569415),(1440,633901773896676362166604251298),(1441,10067542161),(1442,1098995421161300116),(1443,1108007568553951367),(1444,130307430326444),(1445,628947897455209185317934907527),(1447,1108003719927357575),(1450,15101255815),(1451,139102651064525),(1453,1013431976714674336),(1454,64080189603446211696722052),(1456,69827377815614),(1460,563017029805056045),(1461,262463237744553761983627837444),(1462,65894242622850078675615876),(1463,1153061706366836926),(1464,563000534513369133),(1465,68726389776420),(1468,563007134804705316),(1470,57179973738535),(1472,2515291169097210980392989583048770),(1473,125908511531156),(1475,121502545199184),(1478,122604070322279),(1480,122060220211335),(1481,127008694263955),(1485,73753035317191154398240964),(1486,127008694296791),(1488,1148557009173881015),(1490,92919471194260),(1492,2576128491667288936085707345477676),(1493,1013429776952729733),(1494,74357498236005667501957255),(1496,8412679160296561352741),(1500,262470492037476332790507159556),(1501,35667370430758766541848598),(1503,122060220588179),(1504,77380661434355422500454590),(1505,17047535735),(1506,4686022498755199959119),(1508,8560329705974398263431),(1513,14765695109),(1514,990909029970133125),(1516,563003285440184340),(1517,6161744005855139651654),(1521,59380607868999),(1523,463904850171043881),(1524,38387748699819012279484454),(1525,382836208453361669),(1526,127557309087889),(1530,123709488275639),(1532,68726725238869),(1533,14899929286),(1536,563006585048571945),(1537,69827377856572),(1539,572010485164728400),(1550,68726725271643),(1551,68726724976693),(1553,2150158270771006118243477641109550),(1554,495453138984509485),(1559,262463237818372264576912883718),(1564,572022030170808375),(1565,123158255108150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeec04a80e11685 0x5c255813d0856 0x2560ea8013001a 0xaf404a81170e89) (w 0x1c0c1488147049e 0x3445c8013002e 0xeec09b409587ee 0xa42070c42b042e)) (q (w 0x2545f381179272 0x14241578a1c812b 0xa5625a8294842f 0x1412157c32313bd) (w 0x12ec14a89691232 0x1bb4157842b096a 0x5a40b185dd0506 0x85c594875b07da))) (q (q (w 0x4c00b800d0522 0x1bbc2a98938852b 0xa4410b8295055f 0x1bc40098017001a) (w 0x5c38188b9012a 0x45a04ac013001a 0x44208bc2170aa6 0x275c35585ad06e2)) (q (w 0x11ac5b88a070c52 0x32c33b823b0ea2 0x17cc15387d7018a 0xafc3ad41118e72) (w 0x66417a86ab0cc6 0x81c45482bd043e 0x434376806317ce 0x19dc08887450506)))) (q (q (q (w 0xa9c3eb80c50196 0x3400b81d10576 0x1d4439c81db0026 0x2cec1488147049e) (w 0x45c11d8757042e 0x14240238217036e 0xa0c4ca86ec808f 0x17cc009800d002e)) (q (w 0x25402380e30476 0x14c449c40638522 0x1cfc088c2910006 0xaba031c09500c6) (w 0x4c00680171706 0x1bc459d82170522 0x8ec009800d002e 0x11ec1e88376812b))) (q (q (w 0x45e26e84df08ea 0xddc0ccc47b12b9 0x198c08b84ad0946 0x18c13d8704822f) (w 0xa44009800d002e 0x1332031c2910982 0x18c04a8463078e 0x10740718046812b)) (q (w 0x1d0c08883250de2 0x4c0068017012a 0xe94524404780c6 0x17940ca81c90a22) (w 0x9ec38280630b02 0xa4414186ed0a62 0x2560098017001a 0x1d1415a80470ead))))) (q (q (q (q (w 0xe943818979056e 0x1c041ce8323064a 0x8ec13680e3012a 0x17940ca827f0e2e) (w 0xa0c37689b70e92 0x34148827b0e0a 0x11e03180170026 0x18c02385790a29)) (q (w 0x1bb429881950bca 0xa4413d87050506 0x11e0068013002e 0x18e33184a909bd) (w 0x15cc0b481631265 0x5a40b181d109fe 0x44615f8a6c812b 0x6de14583bd1501))) (q (q (w 0x1c0c0db80470e0d 0x4c00b800d02a6 0xaac3eb8716836f 0x180431d87050536) (w 0x4ac06185710cce 0x185444087950fa6 0xa340db837708f2 0x7540e88b570bb2)) (q (w 0x54c381861d0986 0x4ae0098017001a 0x6de2888abb0a1d 0x13020e8c4650ce5) (w 0xa4413d870502ba 0x14fc29d86ed0dde 0x1cfc023874d04de 0x5c00681530256)))) (q (q (q (w 0xa4c137412b8026 0x5760b1853b15be 0x1d5c13f82a70e2d 0x3400b82910256) (w 0x267426041db8026 0x14e40ae86ef03b6 0x11c3a682830dda 0x4c00b800d0522)) (q (w 0x18b2095c12b0eae 0x115c54f415d88d6 0x85e0a7896283b7 0x9be12784c10e69) (w 0x25629280951451 0x992145c47509b9 0x2543a685bb033a 0x5a40b285250a5a))) (q (q (w 0x1774420409583aa 0x259431387490aae 0x1d6c302816902c6 0x25400186f10eae) (w 0x4c00b800d02a6 0x1d5c1378717054e 0x4c00b800d02a6 0x1d140a78116812b)) (q (w 0x25604a82910256 0x1cfc00182830ee5 0x21ea04ac291012a 0x255439f411787da) (w 0x4c38185fd022e 0x1d343ab8017001a 0x4ac3a28047000a 0x254381826f0e2e)))))) (q (q (q (q (q (w 0xa440098017001a 0x4e07a88ac801b 0xc0c45c84bd0865 0x342fc8415060a) (w 0x7dc14186ec802f 0x17f438287070a5a 0xc14181842f0c02 0xd9c1b9836d13ca)) (q (w 0x10ac24680f5001a 0x256006830301ea 0xe0c0db85b307f9 0x146410a8590822f) (w 0x1814488412b8a3e 0x1b6436681b682c7 0x5a629781f682cb 0x149429988cf1459))) (q (q (w 0x6742ef8a2c833b 0x5c380419d8a66 0x23e41224017812a 0x1bc459980c3054e) (w 0x26840618966812b 0x1bbc2ac81731536 0x14e400186f1012a 0x5c53c83050602)) (q (w 0x341b9836706da 0x5c53c81530df6 0x341b9836706da 0x15040a988ce812b) (w 0x1f620eac3070bba 0x167c0bb860708e6 0x2bdc60f89650c5a 0x1c1c0bbc2a70ab2)))) (q (q (q (w 0xd341a883c50a7e 0x176437d853300fe 0xbdc0ea86ef0812 0x29e418283030602) (w 0xd9c1b68373002e 0x75604a86ed001a 0x5c53c81530911 0x341b3836d06e6)) (q (w 0x5dc37741d583aa 0xd441e285250a82 0x248c37d807f069a 0xc0c18082f703aa) (w 0x3404a86ed060a 0x14fc03f835082ef 0xc0c18081770e0e 0x5de04a86ed001a))) (q (q (w 0x1c140eac23b124d 0xc0c001852d06ea 0x29e437880950dda 0x5c0bb81ab0df6) (w 0x341b6836706e6 0xc48186f0812b 0xc041838153033a 0xdcc00b8a79060a)) (q (w 0x1c5c006836706da 0x8245d44017812a 0x25628a8b6106fa 0xa8415483fb111d) (w 0x54e4b2847308be 0x2d1a0bbc4531175 0x12845a3419d894e 0x9160aa885c8357))))) (q (q (q (q (w 0x9961a58b9b119d 0xe340c4802f069d 0x62646784fd03f2 0x54a0fcc0db081d) (w 0x156430288eb178a 0x946035825082a7 0x29da137c9151331 0x29ec3d4428d807a)) (q (w 0x22343e688790e02 0xe406183ed02d6 0x2092148c7f11706 0x2cc0f08481054e) (w 0x1ea43008a7b0e02 0xfb43ad825b10f2 0xedc4b441e18186 0xfb4559842f0882))) (q (q (w 0x1d3c55342938bfa 0x17f419d8946852b 0xabe15382d68557 0x176420742b588a6) (w 0x5ac3c882b5104a 0xa3401c803d07da 0x295c15ac03d12ea 0x21d4453881a856f)) (q (w 0x5ac0c589750612 0xadc369881307da 0x1fc415a87f10522 0x206c50888a68317) (w 0x204c1f6816b10ea 0xa4401e8a570612 0x2de4412403d8fe2 0xad620784530bb2)))) (q (q (q (w 0xfb40b58039051a 0x16fc416840e8073 0xec4038812b0e02 0x2a0429f80c706a2) (w 0x1c61f685fd066a 0x2092146c2b50815 0x78444642b596e6 0xa3415a85d90812)) (q (w 0x5ac01c80711036 0xf449d881307da 0xe63f882910316 0x18b201ec29f021d) (w 0x158431640718242 0x1a1c13541218552 0x1ea415388d28317 0x1c412816b04f6))) (q (q (w 0xe43df8a830ffe 0x128409640398fe2 0x7e618d81f883c3 0x187a146c309116d) (w 0x78c12d42918b5a 0x1d6426a42b583ca 0x2a1435542b788c6 0x35403787168577)) (q (w 0xcbc00742cd805a 0x92c0ab42cf94de 0x17f40bf80890e2e 0x175c274830d1792) (w 0x149444c8461146a 0xec41c5812e8113 0xf5409741578882 0x3bc38b417f87b6))))))) (q (q (q (q (q (q (w 0x182c4a0424b81ee 0x1b2c36686a9150e 0xc8c452827285a3 0xb5e288850f031a) (w 0x5964d18a3702c9 0x24a425a82cf085d 0xb6608083ed16ae 0x2acc07f80fb041d)) (q (w 0x83e2ac8a7281ff 0x2bda0b6c16d025d 0x78e2ae8ae503c6 0xb763c080db0a19) (w 0xc8c19a85270f11 0x906120810e85c3 0x21da0dbc2d1036d 0x228c03142e58aea))) (q (q (w 0x7f409742e78f0a 0x11242ea41fd8bba 0x2de05980b7085a 0x111414980bb0ba9) (w 0xfb405b840d081e 0x2de27485fd0bba 0x2a0419a81570695 0x149418c8795146a)) (q (w 0x2c05b40bb9132 0x16440eb82128017 0xa1c29186df0baa 0x2d3c5a3833f0892) (w 0x2de1b485fd07da 0x1c5c58184411501 0xfb4396800b016e 0x242005c4e90bba)))) (q (q (q (w 0x4bc4b48409072a 0x13a42ee83ed0016 0x2c19d8aa28017 0x210a005c5fd07da) (w 0x18042194091850e 0xc3c040b78202 0x55c0ee41d78f06 0x72434641dd8262)) (q (w 0xc8c19a87890fc2 0x3d44e487910856 0x84e09881570ef6 0x1de430080f90259) (w 0x4bc09881570426 0x2b4a0eec1dd0716 0x22409842138c02 0x121c0eec1dd0113))) (q (q (w 0xa4e29c868c850f 0xbbe1e88b9d025d 0x233a179c38b0911 0x226418c85dd09d2) (w 0xf4424442f58a4a 0xbde0ee838b025e 0xb742cf8b330531 0xb4c32e81390aea)) (q (w 0x133424a87910bee 0x1e1426a81410ef6 0xfbc23a8445088e 0xfdc540878305ee) (w 0xa4c0ab8453078a 0xa1a17bc1dd0f1e 0x1e04001878305de 0xa1e1c5829305ee))))) (q (q (q (q (w 0x16dc1f3810f04d9 0x155c27e829885ef 0x1e442dd85c511d6 0x110c07a8091025a) (w 0x1cb41678343068e 0x1e3c1c5815708a6 0x2460ab8bfb03ba 0x18e214cc087026d)) (q (w 0xb4c5b742fb906e 0xe2c26b8475025e 0x2443c180030f02 0x103a17fc77b0526) (w 0xb7432e831b0b76 0x4ec09c821b0a1a 0x111c221814105a6 0x1e1424484d5088a))) (q (q (w 0x114c1e2877b05fe 0x1e04143838b02ae 0xa4c04887830006 0x8945d4413983ba) (w 0x1c3c4a0855f0b46 0x11d40bf87e1140e 0x23ac0f68c070f0a 0x4e43c88605108e)) (q (w 0x2443c180030f02 0x1e3c14982870f12 0xf143c5877d03ba 0xebc17d409188a6) (w 0x11ac3c241398766 0x55e5188abc8277 0x77625a84bb025d 0x19941ef80f512fa)))) (q (q (q (w 0x18cc176898d05c6 0xdbc1b486150c76 0x2443bd81310e5a 0x8963f087908437) (w 0x4bc16783b117f5 0x1c3a143c1310e5a 0xf5c1ec8785137e 0xf142eb821b050e)) (q (w 0x4c404887950f02 0x15d452787e08437 0x3d443a82248527 0x224098859f1392) (w 0xa1c3bd813107e6 0xf1410d8557071a 0x44c34f816c8437 0x2fea0b6c1310cca))) (q (q (w 0xa1e098822583ba 0xb76098872d059e 0x1a7c2e582eb0c75 0xb8e2eb856b023e) (w 0x8bc0a5808b03f5 0x7ee3bd872d131a 0x22c401581150d2d 0x168410f81dd0296)) (q (w 0x1e442ab856d0526 0x1cb40fd88530c76 0xfcc2eb877b0112 0x26fa015c6150262) (w 0xb74015870f079a 0x1e040b6878505c6 0x86c3bd81310f2a 0x1a3414981c88057)))))) (q (q (q (q (q (w 0x1de419187910f12 0x2fb407a89c910ea 0x50c38781158426 0x86c3bd808909aa) (w 0x110409883f308a6 0x22408a414b8056 0x4c41f9821b0ef6 0xf34387802b0882)) (q (w 0x6dc3c441158296 0x121408f84e309d2 0x10543c5877d07ee 0x178c26185d70112) (w 0xf1c1e481310526 0xc64167834a8297 0x6c387416d96ae 0x52c18a84d50286))) (q (q (w 0x1e042618453090a 0x6e396813102da 0x52e1fe885f07fd 0x6c0b6c9c90f21) (w 0x86c3bd8131022a 0x199410b401b8056 0x4c410d801b0f0a 0x77c097401b8ef6)) (q (w 0x4c433280350226 0xae00d85410ef6 0xa1a01ac2cd0699 0x44e1b28131065e) (w 0x4563bd89c90261 0xaf4300810105ad 0x250432787790b5a 0x1794044813103ee)))) (q (q (q (w 0x4c42e7879483bb 0x16cc262814a83bf 0x52e4d181651702 0x30c0b2c0f51685) (w 0xe0c387840303f7 0x168c2cf8b810456 0x125c0a584c9098e 0x77c3c081dd0922)) (q (w 0x10543c5877d0226 0x15043ae84ed0112 0x6c29d87890bca 0x1e44149802b0f0a) (w 0x6e30e8131022a 0x16cc21483230a1d 0x85428f402b87c2 0x17f419a84e90a76))) (q (q (w 0xd32089c24d0b22 0x24404e411580de 0x1e603c8adc813b 0x52e08680c30cd9) (w 0xfd41f0872d00f2 0x50409883ed0f02 0x2d720eec13101ea 0x77e1f683f50496)) (q (w 0x23c17482f11135 0x27ac053812f090a 0xd343878317006e 0x109c26a83c5079a) (w 0x17043bd81df0296 0x77426183f307c2 0x119439683f500f2 0xde09883ed0f02))))) (q (q (q (q (w 0x119401b815106b9 0x4c41f687810ef6 0x27410b403783ba 0x170401b87850cca) (w 0x1dec00d81310b9a 0x1dec0028130806f 0x8941708790811f 0x6c3c381311392)) (q (w 0x125c2a7409d8ef6 0x1e443f081b7078e 0x1df43c484e51392 0xde43bd84150f16) (w 0x1e0400d87870112 0x1e14098809d16ae 0x3d443a401b811e 0x6e09880370036))) (q (q (w 0x4c400d85e302d9 0x24426e401b8ef6 0xb4c4e9403789be 0x23e19f8b388113) (w 0x12a401bc663006d 0x9a402c8436813b 0x36c06a85b50e2e 0x51c0ca810d0a26)) (q (w 0x52e191877b10a2 0x7220b6c01b0f1d 0x1e243f081f714be 0x21440a987870016) (w 0x1de407a878b0efa 0x2ca43c885e31296 0x4ba005c16d0176 0x142c16140bb88f6)))) (q (q (q (w 0x18143268877041a 0x11420eec6d50d76 0x5b201dc4090076 0x186455641df88d6) (w 0x2d0410c88ca83ef 0x2ea10ac6130cae 0x55c0f740bb88ea 0x314314862d0b5a)) (q (w 0x8ec2f4852d0fae 0xf6412841ef854e 0x26604c839a842f 0x174c1918bdb1481) (w 0x866080842d0856 0x86e3ed80070f81 0x8962ff833f1759 0x18ea117c3f311d9))) (q (q (w 0x2ac3b4424d8902 0x25543de42518ece 0x1e0c49387fc850f 0x36c1b642cd8fc6) (w 0x11ec0ad42d781aa 0x36c00b42dd88ea 0xe5446742e181aa 0xb8e18c813509fa)) (q (w 0x2eaa174c3f50e2d 0x14b422a42eb83c2 0xbc623e8ad485db 0x47a17dc53d15f9) (w 0x17d427d411f8bae 0x2c62a080b085ff 0x18a018c5df0061 0x17bc61c406382aa)))))))) (q (q (q (q (q (q (q (w 0x6ae1f981aa860f 0x4e2088c5ef0221 0x176412641398972 0x39e2fa80e6849b) (w 0x8ca162c4bf0589 0x17f407f42338a8e 0xbbe1eb82ee81ff 0x282186c00d06b1)) (q (w 0x14c40e440a18162 0xc3e2f5890e8163 0x29218fc5f31775 0x177409a40a58be6) (w 0x55e2f98156826b 0x682015c5a90055 0x14cc0a941a18a5e 0xae644a82b882a7))) (q (q (w 0x77217bc2fd05ed 0x17bc0d641dd948e 0xbf629c8774835b 0x2ac1418461131e) (w 0xc9613f800307c6 0x26a194c52d1031 0x41a04dc003064a 0x30c1fe8ba50612)) (q (w 0x14941f1893d08e2 0x41e04d85e70006 0x2ac08382810f1d 0x2ac19282870136) (w 0x280442f409b8292 0x5a083c3fd07fe 0x7ac4694281801e 0x300a192c2a51806)))) (q (q (q (w 0x2ac3f3432d8552 0x1ebc04d87b08677 0xcfe51281b8867b 0xd1629d831d0a05) (w 0x17f4274853b10e5 0x2ac00387e8869f 0x1c3b343598fee 0x83428a435d8eea)) (q (w 0x129414543618412 0x29e1cb80a68517 0x179429881950c79 0xfbc23a86da86d3) (w 0xdd607a8aa086d7 0xc17e82830f79 0x234c1af887886ef 0x10cc05b829486f3))) (q (q (w 0x2de1f985fd096a 0xc640c4438589d2 0x6262ee84e915be 0xe261f7847510a9) (w 0x3aa1c7c529147d 0xf9c1b18b190d1e 0x1e3a1b1c5b707ca 0x181c0e7439388d6)) (q (w 0xf1c1c986250b5e 0x179c3c585a50792 0xfbc36d41cf8f1e 0xf4c04883d9025e) (w 0xe4e18c807d069a 0x1e143bd88a3006d 0xe5e352899e806f 0x18b40ba86070522))))) (q (q (q (q (w 0x156429a89a11222 0xe662f181528523 0x1c447e439b8f22 0xea60a9879080e3) (w 0xeb63be878b02a5 0x136c3c8845311d5 0xefe3c288a3006e 0x12341df84c50521)) (q (w 0xf142ac877d0f16 0xefe29a816d0eaa 0x14d43aa80030521 0x114c41883a88523) (w 0x73c3c288a30522 0x16941d183c5077e 0x1e2c2f380030232 0x156430e85350efa))) (q (q (w 0x1e020e7c16d0ef6 0x73c3c1800b08e2 0x7cc4b5429182da 0xcd417383cd11c2) (w 0x14d414881630f22 0x5b43bd87890ab2 0x73c3c1800b0f02 0xcd41a641cf878a)) (q (w 0xf3454c81f30612 0xa461e2800b0f02 0x156429a81cf0b49 0x2741cd41cf82da) (w 0x5440b6877d0f16 0x75c0e7822b0e1e 0xe6e29a877b07ee 0x118c148807109a9)))) (q (q (q (w 0xfdc0eb839b0f0a 0x5b43c485590a6a 0x1de4022826c8523 0x6d4304827b0d8e) (w 0x2684488811d02ea 0x156429a877d0f16 0x2c3c185e7039e 0x5b43bd82910f02)) (q (w 0x5fa0efc1df0737 0x54441882450946 0x77c3c283a902ff 0x1e0c2f3839b08a6) (w 0x1c3c14887810016 0x1e2c3bd81cf0456 0x4ea0e7c16d0efa 0x83c3c8845302fe))) (q (q (w 0x46209dc16d039e 0xd420bfc5590dae 0x16940f981b5152e 0x181c30487d90eaa) (w 0x1df404b813b1222 0x14240d985430a6a 0x5bc1c7830909da 0x73c0bf855915ee)) (q (w 0x154565409782da 0xd2c1aa88a3013a 0x16943c283c5006e 0x25c387822b15b6) (w 0xe3c10783090f22 0x14d40d984ed0a86 0x73c284816d0ab2 0x1563c380378ef6)))))) (q (q (q (q (q (w 0x25e18e807b06a9 0x2a7204ec38d0a01 0xdbc241407b80f6 0x54c3c3413b86ca) (w 0x3e42558aa082df 0x75c2ee82e282ff 0x1a2098c13108c2 0x40403240698ba2)) (q (w 0x13341bf862480cb 0x2ec5ad41cf88ce 0x9c18841df825e 0xa462db82c6841f) (w 0x21dc160837d0575 0x118c30288eb0ac2 0xa4c3c788830222 0x17a43be878b0036))) (q (q (w 0x1e1c0eb87810ef2 0x1d743c28461006e 0x19040be42bb9296 0x6e453e80210622) (w 0x63c1a4849f037a 0x18940f689ff0446 0x1de43be878b0c52 0x118c4a58003006e)) (q (w 0x1b1a163c01b0f1e 0x9c1a483110d86 0x18241ff83fd020e 0x85a171c5af0c0e) (w 0x1404553812f010a 0xcd429d84e9016e 0x2c40a0870f0f12 0xd241d284d50456)))) (q (q (q (w 0x1e1c3bc839d078e 0x2164a5875d006e 0x127c05bc1fb0875 0x8ac387877d0f16) (w 0x1cda097c75d0006 0xf343878545016e 0xc24042812f0b46 0x18942ab87910bf2)) (q (w 0x118c3c5803705c6 0x1d74230801b0f1e 0x6541a78788810b 0x2de4a58779031a) (w 0x214466859904c5 0x90c1ff83fd004e 0xb1c13482670b6e 0x17a43c582e30c4a))) (q (q (w 0x118c4a584610ef2 0x1e1c05b801b0f1e 0x1c2042c75d006e 0x1c623182b70abe) (w 0x2fe431285af020d 0x1a943628a3c825f 0x840be86930d32 0x4bc2ce81bd0372)) (q (w 0x1c404284cd078e 0x6c3c78463016e 0xdc3c3877d0f16 0x75c15d875d08c2) (w 0x863c2878108c2 0x4c2038c53b0311 0xd2042c53b09d2 0x2ccc54980910646))))) (q (q (q (q (w 0x1de42e884e30db6 0xd618c894b0eba 0x8ac2d286c90371 0x12340a540b7879a) (w 0x2a4c07185b30836 0x7cc1c9832306d2 0x65401a80b70e1e 0x177418c80850f12)) (q (w 0x1d743bc85e90f0e 0xdc00587831296 0x11843ae87850042 0x1e1a010c77b0506) (w 0x6c3c781630526 0xf1c24984cc806b 0x21630c8124806f 0x2de01088610ef5))) (q (q (w 0x12b4580412f8122 0x1dec33180b70176 0x1e0c04d8781025e 0x1e42097c7910042) (w 0x7da048c091016e 0xb9c3bd40b786de 0x1e4401084c30122 0x11c401a4091825e)) (q (w 0x244005878102da 0x2441498898806b 0x1d740388054825f 0x841eb8313018e) (w 0xeb202ac16d0c3a 0x2444a587790bd2 0x18741418070818f 0x840b6809b0f02)))) (q (q (q (w 0x1e2c0b780350f06 0x252c3bc85e90efa 0xd6048877b02da 0x5b430e805505e9) (w 0x25c174816680ab 0x17f45e482ef0256 0x1543c0809b0f06 0x1494230889909d2)) (q (w 0x156048863f0042 0x2aa40b1853b0f0d 0xbbc49880ff08a6 0x5b404880210e5a) (w 0x840a783f703ae 0x15443b848d0ef6 0x17a401a816d0122 0xcb2038c94b0ef2))) (q (q (w 0x2c3c18ba90ac2 0x21dc03881318f02 0x220c1be82bf0582 0x1df43c5803500aa) (w 0x18144a587790bd2 0x4c201ac09102da 0xdf402ac77d0f16 0x220c16082bf0c0a)) (q (w 0x2443f08a3510ee 0x1c64a587790bd2 0x1c41fb801303ad 0x5b40108035146a) (w 0x77c1b5816e806b 0x17a43be878b0662 0xd4048894b0ef2 0x75c3bd814f0042))))))) (q (q (q (q (q (q (w 0x2444b6848d0042 0x1e1a038c035066a 0x106c1f086db018e 0xcc43c181d70176) (w 0xd41918021066a 0x1de403886470bd2 0x1c5a038c0911296 0xbec1b581fd07e2)) (q (w 0xce43c1809b0f02 0x226409780bb8662 0xd4010807108c2 0x226419a80ba80e3) (w 0x2ee01a802108c2 0x17a4048805510ed 0x75a02ac94b0ef2 0xb0402a83f7066a))) (q (q (w 0x1c4441837d057e 0x2444a587790c0a 0x1560b680bb006a 0x46c167824b03c1) (w 0xd1c1eb83430c56 0x192c05287830036 0x167c3c385ad0aae 0x2c43ae85270a1e)) (q (w 0x252c3bc85e90e5a 0x1e2401a83230042 0x15451a80910fc2 0x3344664071878a) (w 0xdf405483fd07fe 0x24c43c7871708a6 0x6c2a0809716aa 0x1e1c058875d00e2)))) (q (q (q (w 0x16cc28a819b0a4e 0x1e043bd8021029e 0x192c05287830016 0xc8c2f4850f0b5a) (w 0x28d43c487e1006a 0x2444a5877900aa 0xa8c1d18b188017 0xdec3eb882f0c92)) (q (w 0x23c420185af07ca 0x119426685e3019e 0x860c7833e8037 0xd64af89f514f1) (w 0x29e202ac1290fed 0x2a038c47708fe 0x67400a40918566 0x65418f40978356))) (q (q (w 0x17dc30c8656814b 0x2c6003833a8153 0x192c1d5846f111d 0xb6c4a040bb9052) (w 0x23e07b808e818f 0x296a08dc2430481 0x4a6206840b07de 0x4be3fe83770fdd)) (q (w 0x5a098c4b3016d 0x114c137414b96aa 0x188c573840a82db 0x45400b416f88a6) (w 0x27f208acb07066a 0x11ec444417782ee 0x2a0c4c0dd02fb 0x3ec218419b84fe))))) (q (q (q (q (w 0x6ae1768002833b 0xd320ebc2750015 0x5a029c05f00a6 0x300a02fc10301fa) (w 0x17943fb4103854e 0x25543f141df8bce 0x1ffc04d87f083e7 0x25340f082ce83ef)) (q (w 0x2a07ec60101fa 0xb3c21941fb84ee 0xb6016836c83fb 0xb6210bc23f0fe5) (w 0x2ec4295423f8c02 0x942120c7690fea 0x1c0588af702e6 0x1fd2120c3590482))) (q (q (w 0xc7413240b18162 0x2a2121c4e9066a 0x30c0b7424b8946 0x5be0b989a10e76) (w 0x12ac08082eb09b5 0x5b60b682b084c7 0x28aa132c55911ad 0x42c1a9426f8ab2)) (q (w 0xae213ac3510a3a 0x8ec13582690092 0x9ac08d826684ef 0x7208dc25f009e) (w 0x97c027802101ce 0xf200ec1730476 0xf612f804f054a 0x7213fc0f51409)))) (q (q (q (w 0x34401e401d8bea 0xa3c132403d8192 0x25fa132c55911fe 0x271c554428f916a) (w 0xf5c1e889e48527 0xf4459e80be8563 0x22d41a840bf87ae 0x3c5b642b38672)) (q (w 0x14402d8274856f 0x6400a828080b7 0x6fc14a842a84eb 0x1ebc05587b0837f) (w 0xa5600a82b68503 0xae623c848104e9 0x2c0c22880b50601 0xf5c13a42bb8812))) (q (q (w 0xf5c250815a858f 0x6a60d484e109ba 0x103205bc5f9016d 0x185423c85d90076) (w 0xb664b484088077 0x12e431c83b91195 0x25a45a442db8bf2 0x8543e784090966)) (q (w 0xfb416d8a55107e 0x1c2ec87690bf2 0x1dda16dc7290cc2 0x22fc3b642e3897a) (w 0x1f7407f89370642 0x2c15381ef0ede 0x11ac3948763109a 0xfb45a382db0eea)))))) (q (q (q (q (q (w 0xa9c45f42e78bf2 0x17842ee800b0eda 0x1dd423582e305ce 0x1b62171c77705b6) (w 0x1d0433889d70aca 0x16bc30380c50196 0x2dc431487d70c5a 0xdc173c23b054e)) (q (w 0x1d8c426800b05d3 0xb6c3ba846b0ee2 0x18a41cf892c85b7 0xb9e2f482a705ce) (w 0x1ddc17182db0ed1 0xddc4aa868c85b7 0x25540cd42e38156 0xbac4e4877485d7))) (q (q (w 0xb6c3b382e30ed2 0xb9c0cd42db8eee 0x11ac3b88763099a 0xb9e13d875e85c7) (w 0x21ba177c4bf1599 0x12c43bb42db85b6 0x198c26f82db0ed6 0xbd616d876b0eee)) (q (w 0xe2c09c808502b5 0x26c3b482f50cc6 0x6a43bb82db0ed6 0x1dac331809b0ed2) (w 0x2182042c77705b6 0x198c1698b6f05ba 0x1d9c17a82db0ed6 0x1dac0768777010a)))) (q (q (q (w 0x26c3b3408585b6 0x9fe197827e8353 0x185425a89f70575 0xfb45ab888102b6) (w 0xd7452a85d90ed2 0xb6e3b387290eea 0x1a3452c81ef0edd 0xb8a17ac76301ea)) (q (w 0x18fc17a8769123a 0xb8e438846b010a 0x40a17ac25f10dd 0x2c3b682fb8ab2) (w 0xb745e9873d10ae 0x1dac3ee80850e52 0x5dc00542dd85c6 0xb8c3b580850c0a))) (q (q (w 0x1dac0aa82dd109a 0x2b3c346417785c6 0x5dc03780f1021a 0x1d7c171876b02aa) (w 0xfdc16d817785ea 0xd744e1876885b7 0xb6c3ee83f702ee 0xd743b487751102)) (q (w 0x10aa16dc3f702ee 0x9fc3b440fb81f6 0xb6c52a83f706ba 0x1f420bbc1770eea) (w 0x14940df42db865e 0x44c1de85fd066a 0x18fc1d382ed149e 0xfd437641bf810a))))) (q (q (q (q (w 0x2aa4394805f03fa 0xdbc0df822503fb 0x44c1de83b306ca 0xcd42fe8a4f09d2) (w 0x18fc29283a705da 0xecc0fe41bf810a 0x8941b2836f077a 0x21431f812b0a32)) (q (w 0x1a603483350c02 0x41e231837d020d 0x7f63b380030ed1 0x265a09ac3190269) (w 0x28342d142258b7a 0x1c3f542dd8afe 0x25bc17842e3903a 0x7ae0f58ae485e3))) (q (q (w 0x4e603186630271 0x2a06ec0dd0015 0x34c005425d84ba 0x36606c800a81a7) (w 0x2a17ac5db0015 0x177c005431f8bc2 0x91e123800a8643 0x2a0c1c1830015)) (q (w 0x93c1424187830e 0x2f612780bc850b 0x2a196c9030015 0x93c3b24339941e) (w 0xcfe477800a8677 0x2a004c24f0011 0x93c59740318062 0x7d612781f48687)))) (q (q (q (w 0xb3204cc24f0131 0xe2400542cd849e 0x2e0c4800a86db 0x1c209ac24f0269) (w 0xd12038c6651592 0x26ec01a418989d2 0xd60a7866500e2 0xc32038c43b0175)) (q (w 0x4ba05dc0e30962 0x93e3f1803508e2 0x9b21a2c1f3025d 0x8ec01e81d30086) (w 0x100c011831083a7 0x8e302862903a6 0x5c412983110805 0x21e401e81ba83a7))) (q (q (w 0x1b040cd802303a6 0xb0415f86750d4e 0x7b43cd87c50ff2 0x1da429c86050c52) (w 0x23ac2af81630506 0x4bc3f18b37049e 0xf40384023806a 0x7b430288df053e)) (q (w 0x157c011819b1052 0x1814127862911d6 0xd409787c50ff2 0x1da43f18b370f36) (w 0x60c05d40238506 0x198c19084e90a0a 0x1c42ac87f480e3 0x53c01a812f0612))))))))) (q (q (q (q (q (q (q (q (w 0x1c62ab802303ee 0x2ee01a8a07025d 0x100c1f380cd021d 0x1f143fc807107fa) (w 0x1fdc0f680bb0fc6 0xa0c3b4879b032a 0xf414883fe80e3 0x2cdc01a812f00e2)) (q (w 0x63c35586790fc6 0x1fe43cd82830ed2 0x250a038c0bb03da 0x9ac08d85b7019a) (w 0xd409787f900e2 0x1da43f18b370f36 0x66a038c1ed0506 0x2cdc3cd807111be))) (q (q (w 0x9a40ca805480e3 0x1c4312811d0c06 0x2cdc3cd8035025e 0x8c0fb82830ed2) (w 0x1f8c01a812f08e2 0x8dc1fc86288047 0x19ec08781610c12 0x32410384170326)) (q (w 0x237c5f387d701a2 0x1fe4011819b0476 0x1e6c01a812f0f8a 0xa0c3b487e3166e) (w 0x18a40b08a528047 0x64c0ca8609163e 0x81c20b826d021e 0x8ec3eb80d10192)))) (q (q (q (w 0x4bc3e287f90336 0x1f8c59b879b006a 0x2c2202ac2830ed2 0x57c0b882f70c42) (w 0xf4353889310f2 0x8240cd8195054a 0x1e6c01a812f0ff2 0xa0c3b487e3166e)) (q (w 0xf601180550512 0xf4136823b0335 0x66a01ecb370f36 0x8c01e8261059a) (w 0xd12011c0350f36 0x8e01181d7006a 0x30741448a0d1845 0x220c6018bc50b42))) (q (q (w 0x18142f1837d10ee 0x18a42a682e8807b 0xa9c12f804f08d6 0x1c61e882c680ab) (w 0x137c0388b9d016d 0x177416c40bb8952 0x169c40340cd87da 0xcd457f81148237)) (q (w 0x6bc108865c822b 0x10ac59185870a7e 0x17f421485d10b9a 0x7d42824161866a) (w 0x102420585d101b6 0xf62ac803c81b7 0x60e5ea894900e1 0x40c40d8663016d))))) (q (q (q (q (w 0xec40c85590f6e 0xfb404b8949067e 0x12843a68795101a 0x2d5415d40b7973a) (w 0x2dc2dd85c3081a 0xfb45ce84a10e9a 0x2cc5aa8706816f 0xcbc5ea85bb081a)) (q (w 0x10c41e882ab02ce 0x53c498410387da 0x74e1eb87b7035f 0x2de08180b704e9) (w 0x14400b410383a6 0xcd40c180b3069a 0x21f42dd810314b2 0x2dc1eb831302fa))) (q (q (w 0x2abc575405187da 0x11c1b340b3866e 0x16ec0598bd301aa 0xf5c18983ed10fa) (w 0x52059c05102fa 0x5619b843112ee 0x2cc1f68097002d 0x5205bc0d517a6)) (q (w 0x16ec204830101ee 0x2f4c06a8047016e 0x56059805107da 0xc6c02880470601) (w 0x10342dd80970816 0x11e05983ed002a 0x128409680b908a1 0x16f40b380470032)))) (q (q (q (w 0x2cc00a840d0b76 0x67400c401587da 0x6600a847b08ea 0x101c1a68b910059) (w 0x103c18d814a805b 0xb3c25380df005a 0xfb4006827500e2 0x6400a847b08ea)) (q (w 0x11dc23f82ce802b 0x9a42da8a928033 0x87413d8122805b 0x1e9a023c415000e) (w 0x1fbc40487fd17ea 0x1ebc5fa812280a3 0x543cd409784f6 0x25e04b80b38f32))) (q (q (w 0x1fcc3f2823f0f39 0x14602880970e8a 0x16842d189450fa9 0xd7451988e5101e) (w 0x9e402880470436 0x14402387a70f7a 0xca40d28956812f 0x11c3d3809705fa)) (q (w 0xdda023c63f00a2 0x1401a40518156 0x11c11080511876 0x6c40e0807a806b) (w 0xadc19a85d31156 0x10ac21683050562 0x2d542188bbf025a 0x1ecc25586010202)))))) (q (q (q (q (q (w 0xd439a87930502 0x83402383f70442 0x71c16082050412 0x279201ac2bd0402) (w 0x11ba023c47b08ea 0x55c443407b8bc6 0x25e2db83e704da 0xb60ca85f30059)) (q (w 0xb415e849d0391 0x18c1c58244816f 0x3dc08640638952 0xe0c1b140b980de) (w 0x1ec206ac3ff0806 0x16cc04b41038336 0x82c10688de812f 0x88c2d181238bd2))) (q (q (w 0x18c42b9412d8a72 0x1f5c4c288868297 0x1fdc19589de82cf 0xae456f86d1073a) (w 0x1ff4020816b09f2 0x2b3c38182590fae 0x2ccc36d81f90186 0x1f342ee823b0ff2)) (q (w 0x1b341e2813e82fb 0xc8c025832b069a 0x44428a890d092e 0x4fe2bb819502d2) (w 0xd541c5833114f1 0x1fdc29d813506a2 0x5f41f78079027e 0x1da43a187f9160a)))) (q (q (q (w 0xa1209fc7cd0632 0x7fc01f417d85a6 0x5f201fc1850a0a 0xde20bec65d115e) (w 0x8ec48680210326 0x11b45b480948307 0x1e9c21285770c0a 0x29fc0c1879b0f42)) (q (w 0x2561f683e1112a 0x38c08681550911 0x14140b58039012a 0x114c1f783f70ae6) (w 0x2cdc2ee85d1007e 0x4fc3ff409587da 0x1eb400382170f36 0xc8c2928177012a))) (q (q (w 0x17341f6817d166e 0x17742e8803f0b8e 0xccc16b830310ae 0xd941a683b9076e) (w 0x1e403083550a76 0xa1400683190f9a 0xabc3de409580c2 0x15cc282816b027f)) (q (w 0x114c2ee87b1000e 0x174401f885706ca 0xccc16b83030bba 0x1f3403c8319069a) (w 0x25413d800d07da 0xc40a5825c812b 0x215c01f8095030e 0xd9419982d70606))))) (q (q (q (q (w 0xd342e885d30bba 0xc643e6800d00f2 0x13542cd81b88063 0x1ecc3c981950392) (w 0x66c0b588690f6e 0xe5408685050282 0xce406e800b08a6 0x17442ee84ed03f6)) (q (w 0xfbc14a83230a4a 0xfb4018834100ba 0xc641a683550a76 0x2e3e6800d00f2) (w 0x101408681470509 0xfc13d813e807f 0xe54282816b08a6 0xfb41a0805d0902))) (q (q (w 0xc641a683550a76 0x1774005800d00f2 0x1f341f78031052a 0x1e9a01fc0610ba2) (w 0x2563eb825706b6 0x56209fc2a70f4d 0xb414e889706c2 0x5c43fe8819032a)) (q (w 0x8ec43c8af9159e 0xf84142813f02ee 0x2541f681df0186 0x30c2e985c705aa) (w 0x2642ab856f0ad6 0x174005803f10ae 0xc414a834100a6 0xd34292853b0646)))) (q (q (q (w 0xc642ee806106aa 0x1e41f683ef0ba2 0x3a005c7cd001a 0x2fc179400f875e) (w 0x1f341f7800d0016 0x1f0c2da8a0a805b 0xa9c018c72f04ae 0xfe3b58803100a)) (q (w 0x245a029c223044d 0xfc04ac2a708d6 0x3c4044409983be 0x50c24688250e46) (w 0x13542668c070282 0x22422c8b0c8113 0xc4029829d0f7a 0x2064404872f104e))) (q (q (w 0x26440e87fd0eea 0x149429d804103be 0x215c09a83050186 0xf8444a802d17a6) (w 0x2c05f83c507da 0xb63e683ef001a 0xd441c683af0529 0xc642ee854110d6)) (q (w 0x3403c83ef0ba2 0x3a029c00b0f9a 0x17441a8833b023e 0xe3406d824c801f) (w 0x17342ee82950572 0x15dc01c408987de 0x8ac3d885a30cc2 0x1c1ac87690e36))))))) (q (q (q (q (q (q (w 0x177428283ed07ee 0x72c38d40998ba2 0xe400383590ed2 0xfdc28280991196) (w 0xfb42e885c70bba 0x1da40ec871a8073 0xe42ab8099800e 0x2241d983d30762)) (q (w 0xb400785250a76 0xf1403c83ed0632 0x1f341f7800d0016 0x1c179400f80a6) (w 0x2fc00783390206 0x341f783ed0016 0x15dc3ff400b8f9a 0xa6c3d885a31426))) (q (q (w 0x1c6c2ab80310456 0x1c1ac80990ed2 0xe2c4f983df0e8e 0x2bd2007c1df078a) (w 0xb604a8723079a 0xae4016803f1011 0x114c007834d0666 0x68a007c1df0082)) (q (w 0xc641b5847b167a 0x1f3400b806f0db6 0xb62ee800b03f2 0x20a018c3d313b9) (w 0xa6201cc34d00b2 0xbcc220844701e2 0xc415c81450072 0x1bc0618895001e)))) (q (q (q (w 0xc629d8a8e801f 0xd3415c844105e5 0x3dc19b82db0856 0xbb4007403980de) (w 0x42409b400f8072 0x17402c8441088e 0x284030835105e6 0x2ccc196800f0a82)) (q (w 0xb401c806f0062 0x17740fc87cd002e 0x2e18c800b0db6 0x1d82007c1cf03b9) (w 0x48c325402d82ee 0xe64d9859e8063 0x2f8c1e482d10655 0xfe29685770b3e))) (q (q (w 0x155c31d88f10121 0x134002876b007e 0x250406386030b5e 0x1d8c3b8852d1256) (w 0x1da42f5802d0ece 0x1443ba85d70ec2 0xfe016876712e2 0x1d82020c3e10801)) (q (w 0xfe01f804d810a 0xf045538b4b0899 0x293c19a80690226 0x13a412885fd00a7) (w 0x21431f802d0a76 0x178c1728a4e80b3 0x17602c8775010a 0x118c47585950c91))))) (q (q (q (q (w 0x1da40fe809b0ed6 0x1643ba860500ba 0xb43b380850bc6 0xfc3b7876100b3) (w 0x2a9c18a80fc807f 0xa4c147834b0dda 0x13a43948b9d00e2 0x17619a85fd0a76)) (q (w 0x17f4008894d154d 0xbc04e83de8023 0x2aa41a880a30766 0x42c147402f863a) (w 0x4401786ed0566 0x293c2fe853b09d2 0xe12008c05d066a 0x4600883350a76))) (q (q (w 0x17ac16e8b7d0235 0x11c43b3402f8aee 0xb9c3b0405d805a 0x7bc34640618582) (w 0x1a8c35a87630586 0x180410c40698ee2 0xa24030806880df 0x181431481ed16c2)) (q (w 0x443b7805d11d6 0x1b2c55d811a80bb 0x29b4351864b061e 0x80c08d40618bd6) (w 0x1daa034c5eb141a 0x1abc11683cd000a 0x1a403082890d46 0x2b942cf81e50742)))) (q (q (q (w 0x15dc3ba84150ee2 0xe1c08b40838ec2 0x1a8c35682330d96 0x24608882e68113) (w 0x1dac04cc0ed1261 0x8b41e283cd013b 0x2243578ae50b3e 0x1d8c3b080910d46)) (q (w 0x17ac01687670aee 0x1d82044c771082a 0xe842cf82330122 0x2262bb808906ae) (w 0x2461d08c250691 0x16cc1fe820f07fd 0x131454381b70d86 0x274050c5770bd6))) (q (q (w 0x158c0f38865078a 0x24420a87630ee2 0x27601687670aee 0x2643b583c90141) (w 0x24404e859f078a 0x1d9c20a87630ee2 0x192a048c577005a 0x1bd4050843d006a)) (q (w 0x1a41d08ae506fe 0x15dc0488089005e 0x1d9c20a87630ee2 0xfc27685eb005a) (w 0xbb402e80110ede 0x132008c04d0022 0xfc04d876b092a 0xb43b380110ed2)))))) (q (q (q (q (q (w 0xbe01681a88023 0xfe46f80491079 0x15dc2d78b8d0055 0xb43b3808511e2) (w 0x14a015c761037e 0x21431f84e90a76 0x1dbc015868c8093 0x20a015c7610092)) (q (w 0x6c151849701aa 0x1d7c0cd80cf0e2a 0xac2fe86010ede 0x114c3b187710c3a) (w 0x1d9c04285e30022 0x1d843b481bf005a 0x12442d981068057 0x15dc4b888db036e))) (q (q (w 0x44c2af8a4f0ede 0x1dd409d860511d6 0x1dc43b481bf0056 0x4422984ed0ec6) (w 0x2142f1863f0986 0xae01687670ec2 0xac24a80590355 0xb43b38761010a)) (q (w 0xac017876a8057 0x1bb418e8afe805f 0x56c1e8843101de 0x1ca423f84770032) (w 0xac3b582490022 0x1d82008c02f0ed2 0x1dd4016876705d6 0xae1d380118022)))) (q (q (q (w 0xbe016841503fa 0x1172024c3350025 0x33c0cd404d8952 0x143b584650806) (w 0xbc3b4802d0ece 0x443b681530eea 0x2142f187710ec6 0xdc403d40538ec2)) (q (w 0x21d4447876f00b3 0x16bc1f083e5178a 0xa7415184f109e6 0x33c079867311e2) (w 0x1dac232819b01ea 0x1dd40178769000a 0x1dc43b1802b02a6 0xc2c3b080850bc6))) (q (q (w 0x1db401680530ece 0x1c3f840118022 0xae00287ff0156 0xb61fb80ab0045) (w 0x199427089f500e1 0xb433282f102aa 0xa0c008402d800a 0x2cac05e822e805f)) (q (w 0x1761d9899280a7 0xc616085ef0061 0x1e62034c4650f31 0xcd4040407b92aa) (w 0xae425f80b68107 0x3143f181670096 0x1f5c38a819504da 0x1f1413d879b0476))))) (q (q (q (q (w 0xd6414d85390cc2 0x2e82042c7430aaa 0x1e6c0cb85110aea 0x95c3eb8c2f0b6a) (w 0x80414d87c50ff2 0x15540ef8359131a 0x902044c5390e86 0x1f8c41f8557003e)) (q (w 0x77c0428089019e 0x19840d987430aaa 0x1984005877e803f 0x17644298a13072a) (w 0x43c2884085803e 0x2a42ba879b06b2 0x146c2428659015e 0x1b945098853072a))) (q (q (w 0x5c45d8829d0bae 0x3cc2d485b307ce 0x1194336872f0ce6 0x6cc3a187c50ff2) (w 0x1f8c00f87f30cc2 0x33c29c802d010a 0x1f9a00fc0850fc6 0x21638c8987106a)) (q (w 0xa044c48d170d 0xdc11a40918a72 0x4204cc46b0c5a 0x2c3cf406d80da) (w 0x286153815c813b 0xde2051cb07002d 0xec16740a98042 0xee19b83ed16ae)))) (q (q (q (w 0x872057c6131399 0x30205bc79b000e 0x14417140bd8c02 0x3062f78b04817f) (w 0x582063c5f90261 0x3407f40db8972 0x3be2a486fe81db 0xe5a01fc5e9007d)) (q (w 0x17ac0d040f185f2 0x3f6300826281ef 0x2de2083c53b0485 0x5c40ac41098a66) (w 0x43e44a88868217 0x42088c16f02d9 0x14fc00841178a7a 0x1fe03f80108237))) (q (q (w 0x4203bc0770021 0x69c008411f84fa 0x460c080108247 0x150a098c1b30361) (w 0x6cc14241358366 0x4ee03f8350826f 0x1eba02cc5e300b1 0x43a09fc7b50016)) (q (w 0x21c09840438086 0x4c6012817a810f 0x5a088c5590221 0x44c1d9828f1552) (w 0x17f4527853b09d2 0x14dc0884113866a 0x16e20a2c8010283 0x28ec504414b8b9a)))))))) (q (q (q (q (q (q (w 0x72454985750b6a 0x3720a9c1950be6 0x9944b280c311f2 0x1f5c061826482b3) (w 0x13a400888dc82b7 0x2c1c0894011822e 0xa401388788227 0x1f940058144804f)) (q (w 0x85c404819b0122 0xa63d9802f082a 0x7420a2c9c9042d 0xcaa0aec173019e) (w 0x2334365851306ae 0xb2433785b3134a 0x19cc0b888f10806 0x33c07982a3053a))) (q (q (w 0x23ea0b0c5310bca 0x11dc13a4167832a 0xb43d7416f88fe 0x64099897882ef) (w 0x2ec0f8800d009a 0x31c0318274809b 0x9d4169824a8177 0x21a031c13900c6)) (q (w 0x12bc13a40878116 0x11d4038408b8516 0x12c4063c4df09ba 0x1b403b80168267) (w 0x12f416f85b880db 0x8c43d740778bf6 0x5f601487f282f7 0x6063cc80030f35)))) (q (q (q (w 0x19625e82df00c9 0x8520c1c3270a1d 0x15d4504416f82de 0x13bc0ab8b6a830b) (w 0x16cc151829d004e 0x23c438a82c90806 0x1ee43db80cf08ca 0x21b40abc8950476)) (q (w 0x132072c0e50f66 0x1c4498404d8cbe 0x3940268286830f 0x196334806481cb) (w 0x4ba072c0e50f5d 0x394140819d92aa 0x396017868d0f5e 0x16b446685790305))) (q (q (w 0x18b4314855f0e6e 0x60e23189010f1a 0x8a0d0c9551011 0x12dc13a41a38136) (w 0x4ec18e80a2834b 0xd3c09183350236 0x36c44e82748147 0xcd408d807f1586)) (q (w 0x1543c9412381ca 0xa043d887bd023e 0xc12091c1230f66 0x25e414983f500b6) (w 0x16e5ce83350106 0x3408d8123067a 0x18a091c02f01ca 0x48c34640638cc6))))) (q (q (q (q (w 0xbd40e2816e8247 0x4ee25485f70cbe 0x1ba0b7c9c90f5d 0x1e4c48982df0aea) (w 0x184c2f289c9097a 0x1eda037c1230a72 0x1ec2037c06f1392 0x14e40ab401f803e)) (q (w 0x48c055801f00de 0x48c055801f1392 0x1ec4032879280df 0x196091809100de) (w 0x51c07a814b1089 0x12f431f82cb0bf2 0x270404380568157 0x40403b82c5027a))) (q (q (w 0x674055806480ef 0x255440c406580de 0x17341918152810f 0x2ae2fc842d0856) (w 0x14e449a80e3097a 0x21c03281230bd2 0x324164408780de 0x2f640b880968193)) (q (w 0x6542f48b1110f2 0x12c1b089fe8203 0x404068810f0306 0x8ec1038c010122) (w 0x3242f4893517ce 0x1fdc3fc853908c6 0x2440328087025e 0x12e03781230c7e)))) (q (q (q (w 0x12c0d081450f65 0x52416f80768097 0x48c02684a90f4e 0x2ea026c9550096) (w 0x2aa032c1390cc6 0x134037c93501c6 0x14c42f2804b0952 0x1943db404d8246)) (q (w 0x1ec2026c04b009a 0x12c04d804d0346 0x1360ae879e8097 0x12e25e83750095) (w 0x6740918091003e 0x3d4055404b8096 0x29415e818480cb 0x19203bc19504ce))) (q (q (w 0x18fc3db80ad145e 0x12c0cd81230a72 0x18fc0cd8a2f06ea 0x24c29140658096) (w 0x17442e685f91412 0x24e0cd8792810f 0x1dc19185cd0101 0x2ac07184a906d2)) (q (w 0x5fc3c940778952 0x2b0c18b82748103 0xcd406d811501da 0x2440258102814b) (w 0x1eba025c0650246 0x196025879904f6 0x2a62f4823b0151 0x212055c04b02dd)))))) (q (q (q (q (w 0x2b0c083827507b2 0xcd406d80ed01be 0x1fbc03787e9014a 0x1ebc0cd863f1516) (w 0x1942f487e50156 0x216091804b0a72 0x1bc3f48063026d 0x14e404284a904be)) (q (w 0x1942f481230096 0xaf40b387e880c7 0x70c0f8813b0aea 0x12c29c800d0fde) (w 0x21409180650bd2 0x26444d4406380c6 0x49455880870ab2 0x173413a80e30fce))) (q (q (w 0x36c07f89790a76 0xcd402d8083173a 0x14e400680770fd2 0x19403180850952) (w 0x27a02dc1230096 0x15d41698bc10112 0xf3456d85a30aae 0x1f9429c8719130e)) (q (w 0x18e330804b0246 0xab44a989ab014d 0xf64057856b062a 0xc32037c5d70cc2) (w 0x1fa203bc2ef034a 0x38c42489350312 0x175c329806f00ee 0x2a400e816b0fce)))) (q (q (q (w 0x18c0a882d300fa 0x343f787af0cc2 0x39c29c87c10fd6 0x179c09180650476) (w 0x18e02d804b0fc6 0x19a037c2a70131 0x181c5dc406782e2 0x18a401280c50abe)) (q (w 0x25405082af006e 0x1fac03182a708d6 0x8ec07387e50f82 0x12c3f1812300ca) (w 0x66c3d7402580b6 0x96025802500b7 0x15d42d183c51165 0x1ebc33182d3164a))) (q (w 0x48c02580250a72 0x7340718b4280c7 0x1f5c46980c3036a 0x9ec3cc84f70536) (w 0x1ebc3318987043e 0x94025812300c6 0x4b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,6980034645),(2,139103322169537),(3,16980287575),(4,116558232870965),(5,1876181),(6,163),(7,172884214058017033564603082934562710855734),(8,1040457422299242536),(9,15101255878),(10,15101255893),(11,9798992004),(12,9335065932723656384674),(13,314468810091798112895806922805),(14,32040371597466399528099881),(15,9408979005951112028201),(16,35667148849124362691092516),(17,1013427578131193942),(18,17114497077),(19,37936842579973),(20,15033172055),(21,1144053408674095230),(22,16980385985),(23,1581096),(24,572024226576769071),(26,572025328839942191),(27,53332488675407),(28,1010192321501883865282869149762),(29,9335052418626105172130),(30,38388006954237143792001090),(31,34088551882759),(32,116004181540884),(33,387322213545615364),(34,14647106643980540108804),(35,1013431426489106624),(36,15503990999),(37,17114497109),(38,68915486769772589958471721),(39,1491011),(40,8322211925),(41,5132058769976014962597928430387253),(42,4612122915423690072104),(43,113260906021007),(44,4686022491058282971183),(45,14227767348),(46,9076843046387410673871),(47,118209782145156),(48,21103725760616665366321801553984733228),(51,16019779909550963639263238),(52,954863183070994486),(54,9799016488),(55,4612122915424428269614),(56,15101280465),(57,7674566190327676371077),(60,116009349562505),(61,954863184949723189),(63,1122344),(64,1040455223410688054),(69,9445746398265291145376),(71,127008023134343),(72,5839167529),(73,12214255668),(75,19608222563467932033285623397015142404),(77,15100207189),(78,117110202990646),(81,127008962699304),(84,262474722835028543486132781062),(88,139103523487844),(89,1013409977488539702),(91,139102583701558),(92,118208238616711),(94,7932924208294592167999),(95,8322375767),(96,571987392802971689),(99,1153045214564884640),(100,50583239565331),(102,8449599697538193727694),(105,10000425012),(106,1416257951496762858236700938436683053010354196),(107,495452590436827177),(108,10000310324),(110,14295408692),(112,67103315809224227145515142),(114,140203169316904),(115,391843407506776071),(116,15302393961),(117,84024698282161779601981458),(118,127008492937348),(119,38085258954455229361668140),(120,32039855012066195602448388),(121,414377898989232148),(123,572013781216206870),(125,122060220711059),(126,68010194889089859217137797),(129,14362001460),(130,139645896450142),(132,68726255484964),(133,2150150837085366486082543937691666),(136,7858875982535073374249),(137,139653480751319),(139,128108608659496),(140,563010433339228201),(141,15638257704),(142,68726725247027),(143,1499176),(144,8389361709),(147,391858251249393671),(148,9003002017000097054868),(149,76775866388575340004491462),(150,360318210316558377),(151,138552828133500),(152,10773348923201055662101),(153,1153061707440627872),(154,128108541542441),(155,105565330513961),(159,12885721172),(160,959335446885081129),(166,123709958094993),(172,959335447086800956),(173,64379912048927321551724597),(174,454916894383054889),(175,218259904036963),(176,144296839413404787841589950194431218229254),(177,69827377799260),(178,14429618321),(180,572013783833567273),(182,64379912048927321551708201),(187,139103322144852),(188,38387748699819012279222310),(189,117661972824168),(190,15034138720),(192,963886880704495670),(195,1013430877068910752),(197,311996557122578954278853246998),(204,1153045213960839328),(205,1581108),(207,1499243),(214,172881056695237271456018378784256697712644),(215,1013430876867526849),(228,4058752127206894788649),(230,30240126844950),(234,68725181440053),(235,12953509940),(237,68726725288027),(240,1108009218089869462),(241,69825901404205),(245,572013780746477605),(249,963886876879142965),(251,1144038014773264510),(253,1499188),(265,122060220809399),(267,139103255052384),(274,1130533264211607716),(279,76473634987712128990503090),(291,12282388532),(294,9335178530960543686844),(302,9002857882567748780084),(311,563007134804705348),(312,69825901346878),(314,14631420108),(315,35666484901452295575085077),(319,1761487),(320,139102583947456),(326,887265758219247657),(331,119859586490514),(341,1040455223410835663),(346,29140346839060),(348,139103053717710),(359,981902929958592674),(368,14295408774),(378,16980549684),(381,69827377799221),(383,51682885427219),(387,69825297080375),(392,1459221259950268420),(399,16443416628),(402,572025875844210733),(414,123709421158592),(417,7084369467407647014965),(420,57180980633648),(431,32038969464754120205443078),(433,172883050658922936315089959724831226650668),(438,123709756710964),(441,986377388634980484),(448,6912925781),(455,59380540940356),(460,572025879267156034),(474,495453137709432877),(533,122060220711062),(615,55528894382085),(627,213861857525859),(629,15436906723),(659,69825901404230),(680,876598),(713,15033172008),(725,69825297104947),(781,3910993502292410744876),(813,9335097462319832735908),(822,53332018872340),(823,1769950938648330244),(825,414377898519330836),(830,135254628819094),(838,426024),(842,1139534415615606976),(845,262473513614020486333089488900),(851,1783483730447679532),(853,1819512527466643500),(854,1842030525603495980),(866,3318085),(867,1783483730447704105),(880,3318097),(901,69825901404198),(906,46733271162933),(917,572013784303329321),(938,563007134804615245),(1003,32989040254996),(1039,68726724984891),(1049,73753035317191151109456005),(1075,122060220833975),(1078,12885344296),(1080,442408),(1082,127008023134358),(1084,30240126828564),(1085,135255031472338),(1088,1139531666433941652),(1096,968383332164452484),(1097,454893802491289620),(1098,67),(1099,47832447107091),(1102,127557107761288),(1104,135254360342663),(1118,69827377766453),(1123,3763487110841554223108),(1129,32989040255012),(1130,15302320228),(1140,572010484829167686),(1141,69827377856604),(1144,53332018872373),(1155,53332622876704),(1167,53332153114644),(1176,1013430876867526816),(1178,4353895502397200211990),(1181,139653278580841),(1183,463926290647785513),(1190,118210789040275),(1194,8389304373),(1197,127557308047429),(1205,114362497957957),(1217,56631627399206),(1224,105562780344361),(1238,454892702778335252),(1249,14430101639),(1260,35667149065325183895003177),(1265,139102516822221),(1273,7181500496),(1275,14899929223),(1276,138553766772803),(1277,69827377799228),(1280,8389484636),(1292,127008492937426),(1305,16912449588),(1313,968378385771675814),(1315,69826908086366),(1324,127008023158934),(1331,3837386693623241170985),(1332,118203875909655),(1333,58830852235332),(1352,122609976574144),(1354,563007134804607024),(1360,127008492937366),(1362,135254360342735),(1364,127557309087877),(1397,1108003720128938134),(1400,1098999269787607236),(1405,16913301571),(1411,15503909011),(1412,4501537032622733451317),(1415,17047142519),(1419,68723168157716),(1421,7248584771),(1428,17114521813),(1430,1013431976714305617),(1435,14362787959),(1441,10067542161),(1442,1098995421161300116),(1450,15101255815),(1451,139102651064525),(1481,127008694263955),(1486,127008694296791),(1503,122060220588179),(1505,17047535735),(1506,4686022498755199959119),(1524,38387748699819012279484454),(1525,382836208453361669),(1530,123709488275639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x96012804b00b5 0x1ed2025c755079d 0xa6c126405b8336 0x102406183910fae) (w 0x18e2ec8481168a 0x1ed2032cb290049 0x11943f8407782da 0x100c013866e8107)) (q (w 0xfc07582770d12 0xfe064823b112a 0x21611c80bd0b55 0x21e1ea83db04e9) (w 0x1ebc3d984630f79 0x128425380cc8113 0xa7c15286a6812b 0x27e33e82748133))) (q (q (w 0xb3a050c00d06e5 0x3403c40a5801a 0x66006801880f3 0xea053c00d1121) (w 0xa7434d400d801a 0x1c5412c80310546 0x9d201dc23b019e 0x256253809508f6)) (q (w 0x10c0dd40ab90ce 0x2b633181328087 0x2be12a835f04b1 0xed205dc00b1021) (w 0x125c32440bd83ca 0x2043db40cd8afa 0x36e01687b08103 0x37e15a81eb04b5)))) (q (q (q (w 0x1ff2071c1770fdd 0x2f406f40db81b6 0x1943fb40bd8aee 0x1943d440df9036) (w 0x1943fe40eb8f36 0x1943d840ff904a 0x19440541018f7e 0x25543d741078fe6)) (q (w 0x2de05b87a6821f 0x4563eb81e910f1 0x48e46981310fad 0x49611e829d04ad) (w 0x1f92098c0db0fe5 0xac405413381c6 0xae07f813100ca 0x10a41a983f500d9))) (q (q (w 0x17f45ce80710956 0x1fd207fc3350236 0x1fe209cc81300ca 0xa3420440bf817e) (w 0x26c00380e28277 0xc420a2c2170262 0x186c362806106ae 0xd40bc414b8d56)) (q (w 0x14c42f285830322 0xae0158100806b 0x15dc138834900c1 0x202c00a87f080c3) (w 0x6445f4415180ca 0x66404541538b06 0x943f8408b818e 0x198c0a7808a818f))))) (q (q (q (q (w 0x31c3f987ff0117 0x1ec20a7c10102a2 0x3ec00b40238046 0xc6c05284bb1386) (w 0x220420784790572 0x4aa052c5d907da 0x3b42e88aa900ba 0x17619a85fd1432)) (q (w 0x72207dc2a702b5 0x5a449a812b94d2 0x2965ab80a482a3 0x5245c9806d0219) (w 0x128404a406d81ea 0x1fa2008c01101da 0x2c011409592aa 0x1b6061806c81db))) (q (q (w 0x55e3d380050f25 0x1ed20b3c02f0f61 0x3fc0b3416f85f6 0x1417d881882e3) (w 0x59c0b8880d0f6e 0x5c407f80de82e3 0x3b40b3c59302ce 0x1ee03d815681db)) (q (w 0x57c34980990245 0x21ec1f08b0909ce 0x181401883250f72 0x1ec2fe802f0bc6) (w 0x1041554031823e 0x196c28182750612 0x175c274887902d6 0x1ef42eb805300da)))) (q (q (q (w 0x1ec27485fd022e 0x13b401880e3023e 0xbc0b380ed0022 0xc401787b68063) (w 0x1fc44aa802a8063 0x19401880df0022 0x200a008c16701da 0x59c008817d0146)) (q (w 0xbc0b787bc8023 0x4ca018c011000e 0x26c01887e705f6 0x3a2018c0110052) (w 0x1ef2020c93b0116 0x10401787b501f6 0xc4063800710e2 0x2c00880290136))) (q (q (w 0xc4017833c8063 0xc60088029082a 0x14cc0ad404180aa 0x156017810080a7) (w 0x1c020802f0f79 0x21c428480550083 0x106284804080ab 0x142401888bd00a9)) (q (w 0x106020887080ab 0xb842068aa50571 0x17641f685fd011e 0x15402087bd0f62) (w 0x943df4041805e 0x49c06888c680ab 0xf8c474891f0192 0x3343d780890f62)))))) (q (q (q (q (q (w 0x17a430e80550c0a 0xa0409740558986 0x1424018805500db 0x2a4402e40318082) (w 0x46c19a889d004a 0xbc020803100fe 0x27a018c02f10da 0x14a020c0f504fe)) (q (w 0x1ef41fb813f054e 0xbc3d8802f000e 0x9ec3d8405390e2 0x1fc41c0881a80ab) (w 0x22f4018805301ca 0x17419e817c80bb 0xbc029806d00a6 0x17402981f280bb))) (q (q (w 0x4bc017828080bb 0x402029c05300ba 0x17645e8053082a 0x278c548800d0855) (w 0x1ef402983ed01ea 0x543d9400d80ba 0xea006c053001a 0x16bc1b180270616)) (q (w 0x23c408a84970806 0x2254067801b08ca 0x1ee40188bc3082a 0x1e4c02980650f7e) (w 0x1ed2013c00d0f5e 0x16ec2e288330a4e 0x2d40f080a1068e 0x53407081871262)))) (q (q (q (w 0x3d45aa80190686 0x4c19184ab0292 0x9c00887b30f7a 0x10540808053082a) (w 0x34087401180a6 0x19b2006c02f0022 0x241c246821307c2 0x3608f800c8023)) (q (w 0x2140574019826e 0x260c0a9818d032e 0x296409f87b702e6 0x178c12f8551112a) (w 0x219c24683f7001a 0x3e43008aeb0646 0x33c00840278032 0x3e45a187130286))) (q (q (w 0x89433386348023 0xc2414d85d70ad6 0x100c07987b502d6 0x11940ae87bd0ce6) (w 0x10400880c3117a 0x6430080650f5e 0x4043d98027001a 0x1e40864011882a)) (q (w 0x84c07a8bbf0292 0xeec02b40278956 0x38414b813d1486 0x2ac03b402f977e) (w 0x3415389550f5e 0x4407c860103c2 0x1cc04686948063 0xbc01980fd010e))))) (q (q (q (q (w 0x243de80170ba6 0xc45df821303c2 0x643008bf5004e 0x4c07a81490956) (w 0x14e400640098022 0x32004c0090023 0x2ea013c57702a2 0x30c13a89ad00c6)) (q (w 0x27dc05c85c3096a 0x240a3800d1142 0xbe1f6823b04fe 0x3440c893f1021) (w 0x2c01782e1014a 0x191c01c402f917a 0x124401f86ad01aa 0x119408a8125092e))) (q (q (w 0x30444a80cf0036 0x1fa440a8031801a 0x10540138803005e 0xae42ec813a805f) (w 0x9fc00683ed013a 0x402c814a8067 0x49420185af0b66 0x33c3368161017a)) (q (w 0x105444a84ed00d2 0xcc3cc85770f46 0xcc3cc804d001a 0x1e7445e800d0f4e) (w 0x194587802f0f42 0x20c04b83fe8003 0x65420a8895019e 0x3403287f117d6)))) (q (q (q (w 0x3ac49f81390016 0x1054000880b1036 0x60328b0f001a 0x200409c801b0fcd) (w 0x105400688951126 0x2a84246810514b2 0x51c08680c300ca 0x1e444e853b0012)) (q (w 0xcd458380f510ea 0x1e6200dc5fd0082 0xf8400d879d11e2 0x3d4000887514b2) (w 0x2062000c065161e 0x7540a7401b812a 0x9e20a80270056 0x9c0ab89550165))) (q (q (w 0x4c00a83350036 0x105400084c3000a 0x9ec0328b0f0012 0x2ba000c0090022) (w 0x1ffa002c2ff0216 0xc1c0024009803e 0x2fc44a80e7092a 0x34060823b0002)) (q (w 0x64c02181cc800b 0x224c26780af018a 0x225400580b102e6 0x1ff411d8001001a) (w 0x2fc00680c1000a 0x7405d40138002 0x2fc00687fd002b 0x2200dc001016e))))))) (q (q (q (q (q (q (w 0x34009801b000e 0x52004c001016e 0x40988145017e 0x405b8009001a) (w 0x2c08887f48013 0x19a009c001001a 0x840de83cd112e 0x39c111812d031e)) (q (w 0x1ba00ac00d0476 0x560098015112a 0x2a406280cb0359 0x8ec0738895162e) (w 0x34088801b801a 0x114c2468b2c803f 0x7c5008a4713e6 0x400a817d02aa))) (q (q (w 0x2c40940138026 0x4440098155015a 0x6400a817d001a 0x2740048001166e) (w 0x2600680090282 0x5f40c08b370061 0x943ff87e30ff2 0x12009c0010012)) (q (w 0x4c04887f1117a 0x604012800d02fa 0x8c002c0010012 0x6a009c0010012) (w 0x1fac01281f7003a 0x14009809101c6 0x3400080090302 0x140008054800b)))) (q (q (q (w 0x1413d87bc8013 0x4fa009c009000e 0x4c153816d04f6 0x340048003000a) (w 0x1413d817a8007 0x600880010006 0x40fd40038d1a 0x40cd8100800b)) (q (w 0x3600081028013 0x15dc0b4812b01ed 0x2c01281130f6e 0xc000819b0a72) (w 0x400680090126 0x1ebc048868c8013 0x24000800b0336 0x1ac03a80168013))) (q (q (w 0x46000825c8017 0x362009c00101a5 0x417a40158002 0x66000831e802f) (w 0x75a00dc001048d 0x4519401d8002 0x86000836c803f 0x66a011c00101b9)) (q (w 0x402d40278002 0x600080928057 0x1aaa008c2390021 0x41a017c2290446) (w 0x1400440318052 0xce01180a48013 0x1ed401983990f79 0x1ebc3d880090f72))))) (q (q (q (q (w 0x25aa019c005009e 0x4c00a8403014e 0x1c4c0b2807d0186 0x13442668143078a) (w 0x299c3db401388ca 0x12342158aa10646 0x2407a87b50026 0x1e4c3da80030a6e)) (q (w 0x1400480330f66 0x1ed2009c0270f62 0x1c00f40158012 0x4c02887af0026) (w 0x13c3dc83988067 0xcc00a825f0073 0x27ec0ed800e8077 0x17b457d8533178a))) (q (q (w 0x1564302861d092a 0x4c01d80150012 0x4c01480270066 0x4e0a2801e801f) (w 0x1ed200ac0270f71 0xa60048811005a 0xc06d872b02ad 0x1eda019c00f0052)) (q (w 0x3c00f802d0092 0xb6019800f01b6 0x9cc4c882bd00c1 0x2aa44a6805f0016) (w 0x6c007807106a6 0x8bc12f85510c02 0x6c29a87bd002e 0x130c01a80db0c02)))) (q (q (q (w 0x142409a84eb03c6 0xa4385818d0646 0x35c00e8009001e 0xc016857709ca) (w 0x202005c00f0052 0xb412f800b003a 0xf2005c00f01b6 0x14b42bb87b50f72)) (q (w 0x2c02780270012 0x203407f800e802f 0xe6200bc009002e 0xe6400b401b802a) (w 0x2bc200ec00b009e 0x29ac3f583090032 0x15644758453003a 0x11c400580170a66))) (q (q (w 0x2c00b855911d6 0x76004802a802f 0xe62014c0390015 0xb600e800b009e) (w 0xb44f983c5035d 0x740b184530052 0x2c00780170a72 0xa600488d5002f)) (q (w 0xa42ac8b1b0731 0x5c12f85510016 0x1fe43e28398802f 0x2400580170fea) (w 0x3c26180128017 0x6c005c00b082a 0xe62007c01d009e 0x7429c861d13f2)))))) (q (q (q (q (w 0x67c004800b0006 0x9c3df400b801e 0x4e150881e801f 0x5e00c80470251) (w 0xa007c00b001d 0x1b1c54a401b8a72 0x3c40c583c9008a 0x484316811d02ea)) (q (w 0x4c084803704de 0x179c00d81db08d6 0x400580030ab2 0x7c00a802b112a) (w 0x3c032800d000e 0x240058031018e 0x4d44ad401d800a 0x6c284838f13b2))) (q (q (w 0x167a014c0090006 0xbc07786e10096 0x156400d82230456 0x42016c0030016) (w 0x8340dc826902d6 0xb408c80ef031e 0xa6c154839d0052 0x840ac801700e2)) (q (w 0x5400c80270046 0x179c00e80130986 0x7c01585590036 0x3c032800d000e) (w 0x240058003018e 0xc00280008007 0x2c3df400187ee 0x138001004a)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h44 h56 h58 h60 h64 h76 h79 h92 h100 h108 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4133,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1129,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3041 121)⟩,⟨(R Z270 u5 5),(R u92 (R u76 Z1434 76) 92),Z2372,Z3352⟩,⟨(R u79 Z557 79),(R u101 (R u65 Z1692 65) 101),Z2590,Z3854⟩,⟨Z925,(R u37 Z1910 37),Z2823,Z4039⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4160,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1188,(R (R Z2194 u44 44) u171 171),Z3168⟩,⟨Z402,(R u14 Z1510 14),Z2409,Z3506⟩,⟨(R u14 Z683 14),Z1758,Z2645,Z3913⟩,⟨Z968,(R u37 Z1960 37),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4058⟩⟩,⟨⟨Z88,(R u57 Z1248 57),(R u101 Z2304 101),Z3225⟩,⟨Z455,Z1571,Z2429,Z3632⟩,⟨Z777,Z1817,(R u100 Z2689 100),Z3997⟩,⟨(R u92 Z1024 92),(R u101 Z2000 101),(R u121 Z2933 121),Z4081⟩⟩,⟨⟨Z139,Z1353,Z2340,Z3294⟩,⟨(R Z510 u78 78),(R u79 Z1599 79),(R Z2487 u108 108),Z3694⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1885 37),(R u56 Z2768 56),(R Z4019 u32 32)⟩,⟨Z1076,Z2064,(R u121 Z2982 121),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4139,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1140 21),(R Z2164 u108 108),(R u57 Z3112 57)⟩,⟨Z333,(R u21 Z1449 21),(R Z2379 u78 78),Z3424⟩,⟨(R u92 (R u76 Z603 76) 92),Z1712,Z2594,Z3872⟩,⟨Z930,(R u101 Z1932 101),Z2850,Z4043⟩⟩,⟨⟨(R u1 Z45 1),(R u56 Z1195 56),(R Z2217 u108 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z406,(R u14 Z1520 14),Z2414,Z3522⟩,⟨(R u14 Z689 14),Z1785,(R u60 Z2649 60),Z3982⟩,⟨Z980,(R u37 Z1971 37),(R u57 Z2921 57),Z4064⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1271 121),(R u101 Z2316 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z469,Z1583,Z2444,Z3642⟩,⟨(R u79 (R u76 Z810 76) 79),(R u100 Z1851 100),(R u37 (R u21 Z2716 21) 37),Z4002⟩,⟨(R u21 Z1046 21),(R u56 Z2025 56),(R u121 Z2938 121),Z4085⟩⟩,⟨⟨Z173,(R (R Z1363 u28 28) u155 155),(R u14 Z2344 14),(R (R Z3316 u120 120) u124 124)⟩,⟨(R (R Z533 u12 12) u15 15),(R u92 Z1643 92),(R u121 Z2516 121),Z3757⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1891 101),Z2778,Z4024⟩,⟨(R u21 Z1081 21),(R u57 Z2076 57),(R u60 (R u57 Z3003 57) 60),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4146,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1166 85),Z2168,Z3129⟩,⟨(R u79 Z343 79),(R u21 Z1462 21),Z2385,Z3446⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1735 u36 36),(R Z2616 u179 179),Z3902⟩,⟨Z943,(R u101 Z1937 101),(R Z2855 u120 120),Z4049⟩⟩,⟨⟨(R u65 Z65 65),Z1220,(R Z2221 u108 108),Z3204⟩,⟨(R Z429 u137 137),Z1537,(R u79 Z2418 79),Z3551⟩,⟨(R u79 Z751 79),(R u100 Z1797 100),(R u60 Z2656 60),Z3986⟩,⟨Z985,(R u101 Z1986 101),(R u57 Z2925 57),(R Z4069 u32 32)⟩⟩,⟨⟨(R u65 Z116 65),Z1293,Z2325,(R (R Z3236 u64 64) u191 191)⟩,⟨Z479,Z1588,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3649⟩,⟨(R u76 Z820 76),(R (R u100 Z1868 100) u108 108),(R u101 (R u85 Z2742 85) 101),Z4007⟩,⟨(R u85 Z1061 85),(R u100 Z2042 100),(R u121 Z2942 121),Z4089⟩⟩,⟨⟨(R u100 Z177 100),Z1384,(R u14 Z2348 14),Z3321⟩,⟨(R u79 (R u76 Z543 76) 79),(R u92 Z1650 92),Z2551,Z3773⟩,⟨Z897,(R u101 Z1896 101),(R Z2802 u120 120),Z4028⟩,⟨(R u85 Z1105 85),(R u121 Z2100 121),(R u57 Z3013 57),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4152,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1170 85),Z2188,(R u121 Z3143 121)⟩,⟨Z370,(R u85 Z1490 85),Z2394,Z3495⟩,⟨(R u14 Z672 14),(R u100 Z1752 100),Z2641,Z3907⟩,⟨Z954,(R u101 Z1941 101),(R u56 Z2863 56),Z4054⟩⟩,⟨⟨(R u65 Z69 65),Z1235,(R u37 Z2284 37),Z3208⟩,⟨(R u65 Z443 65),(R Z1547 u78 78),Z2425,Z3610⟩,⟨(R u79 Z773 79),(R u100 Z1801 100),(R u60 (R u56 Z2665 56) 60),Z3991⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1996 101),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4073 u32 32)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u14 Z2333 14),Z3261⟩,⟨(R u76 Z499 76),(R u79 Z1595 79),(R Z2482 u108 108),Z3665⟩,⟨Z830,(R u37 Z1875 37),(R u56 Z2764 56),Z4015⟩,⟨(R u85 Z1068 85),(R u100 Z2050 100),(R u121 Z2978 121),Z4094⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u92 Z1425 92),Z2361,Z3326⟩,⟨(R u76 Z548 76),(R u37 (R u1 Z1666 1) 37),(R (R Z2565 u58 58) u178 178),Z3820⟩,⟨Z903,Z1905,(R u56 Z2812 56),Z4034⟩,⟨(R u85 Z1109 85),Z2124,(R u121 Z3037 121),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4134,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1130 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3105⟩,⟨(R (R Z298 u69 69) u78 78),(R u92 (R u76 Z1437 76) 92),Z2376,Z3372⟩,⟨Z558,(R u101 (R u65 Z1698 65) 101),Z2591,Z3865⟩,⟨Z927,(R u37 Z1911 37),Z2824,Z4040⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4161,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u56 Z1189 56),(R (R Z2195 u44 44) u171 171),Z3178⟩,⟨Z403,(R u14 Z1517 14),Z2411,Z3517⟩,⟨(R u14 Z684 14),Z1765,Z2646,Z3916⟩,⟨Z969,(R u37 Z1961 37),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4059⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1251 57),(R u101 Z2307 101),Z3227⟩,⟨Z459,(R (R Z1574 u15 15) u32 32),Z2435,Z3635⟩,⟨(R u14 Z792 14),(R u100 Z1845 100),(R (R Z2695 u120 120) u124 124),Z3998⟩,⟨(R u92 Z1033 92),Z2009,(R u121 Z2935 121),Z4082⟩⟩,⟨⟨Z141,Z1355,Z2341,Z3300⟩,⟨Z512,Z1636,Z2488,Z3752⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R Z1888 u5 5) 37),(R u56 Z2769 56),Z4020⟩,⟨(R u21 Z1077 21),(R u57 Z2067 57),(R u60 (R u57 Z3000 57) 60),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4140,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1142 21),(R Z2165 u108 108),(R u57 Z3117 57)⟩,⟨(R u79 Z334 79),(R u21 Z1452 21),(R Z2381 u78 78),Z3427⟩,⟨(R u92 (R u76 Z605 76) 92),Z1729,Z2606,Z3899⟩,⟨Z933,(R u101 Z1933 101),Z2851,Z4044⟩⟩,⟨⟨(R u65 Z62 65),(R u56 Z1201 56),(R Z2218 u108 108),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u1 Z408 1),Z1527,(R u79 Z2415 79),Z3524⟩,⟨(R u14 Z690 14),(R Z1787 u36 36),Z2651,Z3983⟩,⟨Z981,(R u37 Z1972 37),(R u57 Z2922 57),(R Z4065 u32 32)⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1280 121),(R u101 Z2317 101),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u14 Z476 14),(R u79 Z1585 79),Z2450,Z3644⟩,⟨(R u79 Z811 79),(R (R u100 Z1865 100) u108 108),(R u37 (R u21 Z2719 21) 37),Z4003⟩,⟨(R u21 Z1057 21),(R u56 Z2027 56),(R u121 Z2939 121),Z4086⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1364 u28 28) u155 155),(R u14 Z2345 14),Z3317⟩,⟨(R (R Z534 u12 12) u15 15),(R u92 Z1645 92),Z2537,Z3765⟩,⟨Z883,(R u101 Z1892 101),Z2796,Z4025⟩,⟨(R u21 Z1083 21),(R u57 Z2080 57),(R u57 Z3010 57),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4147,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1167 85),(R Z2169 u108 108),(R u121 Z3132 121)⟩,⟨(R u79 Z344 79),(R u85 Z1475 85),Z2387,Z3488⟩,⟨(R u79 Z657 79),(R u100 Z1749 100),(R Z2618 u179 179),(R Z3903 u32 32)⟩,⟨Z944,(R u101 Z1938 101),(R Z2856 u120 120),(R Z4050 u32 32)⟩⟩,⟨⟨(R u65 Z66 65),Z1222,Z2222,Z3205⟩,⟨(R u65 Z434 65),Z1539,Z2420,Z3559⟩,⟨(R u79 Z756 79),(R u100 Z1798 100),(R u60 (R u56 Z2658 56) 60),(R Z3987 u32 32)⟩,⟨Z989,(R u101 Z1987 101),(R u57 Z2926 57),(R Z4070 u32 32)⟩⟩,⟨⟨(R u65 Z117 65),Z1305,Z2329,Z3258⟩,⟨(R u76 Z488 76),(R u79 Z1589 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3651⟩,⟨(R u76 Z821 76),(R (R u100 Z1869 100) u108 108),(R u101 (R u85 Z2745 85) 101),Z4008⟩,⟨(R u85 Z1064 85),(R u100 Z2044 100),(R u121 Z2944 121),Z4090⟩⟩,⟨⟨(R u76 Z178 76),Z1393,(R u14 Z2349 14),Z3322⟩,⟨(R u79 (R u76 Z544 76) 79),(R u92 Z1651 92),Z2560,Z3774⟩,⟨Z898,(R u101 Z1898 101),(R Z2803 u120 120),Z4029⟩,⟨(R u85 Z1106 85),(R u121 Z2102 121),(R u57 Z3014 57),Z4124⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4153,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1171 85),(R (R Z2191 u44 44) u171 171),(R u121 Z3144 121)⟩,⟨Z371,Z1500,Z2399,Z3496⟩,⟨(R u14 Z674 14),(R u100 Z1753 100),Z2642,Z3908⟩,⟨Z956,Z1957,(R u56 Z2869 56),Z4055⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1239 57),(R u37 Z2287 37),Z3209⟩,⟨(R u65 Z446 65),(R Z1551 u78 78),(R u79 Z2426 79),Z3611⟩,⟨(R u79 Z774 79),Z1808,(R u100 Z2676 100),Z3992⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1997 101),(R u121 Z2930 121),(R Z4074 u32 32)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2335,Z3262⟩,⟨(R u76 Z500 76),(R u79 Z1596 79),(R Z2483 u108 108),Z3666⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1876 37),(R u56 Z2765 56),Z4016⟩,⟨(R u85 Z1069 85),Z2052,(R u121 Z2979 121),Z4099⟩⟩,⟨⟨(R u100 Z183 100),(R u92 (R u76 Z1426 76) 92),Z2366,Z3327⟩,⟨(R u79 Z551 79),(R u37 (R u1 Z1672 1) 37),(R (R Z2567 u58 58) u178 178),Z3823⟩,⟨Z906,(R u37 Z1906 37),(R u56 Z2813 56),(R Z4035 u32 32)⟩,⟨(R u85 Z1110 85),Z2135,(R u121 Z3038 121),Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4135,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1131 21),Z2150,(R u57 Z3106 57)⟩,⟨(R (R Z326 u5 5) u15 15),(R (R u92 Z1442 92) u124 124),(R Z2377 u78 78),Z3380⟩,⟨(R u92 (R u76 Z594 76) 92),(R u101 (R u65 Z1703 65) 101),Z2592,Z3866⟩,⟨Z928,(R u37 Z1912 37),Z2832,Z4041⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4167,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u56 Z1192 56),(R Z2196 u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z404,Z1518,(R u79 Z2412 79),Z3519⟩,⟨(R u14 Z687 14),Z1782,Z2647,Z3917⟩,⟨Z971,(R u37 Z1969 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4060⟩⟩,⟨⟨(R u1 Z91 1),Z1256,(R u101 Z2310 101),Z3228⟩,⟨(R u14 Z465 14),(R (R Z1577 u15 15) u32 32),Z2437,Z3639⟩,⟨(R u79 (R u76 Z808 76) 79),(R u100 Z1848 100),Z2700,Z4000⟩,⟨(R u92 Z1035 92),Z2011,(R u121 Z2936 121),Z4083⟩⟩,⟨⟨Z147,Z1358,(R u14 Z2342 14),Z3306⟩,⟨Z528,(R u92 Z1637 92),(R u57 Z2490 57),Z3754⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1889 101),Z2770,Z4021⟩,⟨(R u21 Z1078 21),(R u57 Z2070 57),(R u60 (R u57 Z3001 57) 60),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4141,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1144 21),(R Z2166 u108 108),(R u57 Z3118 57)⟩,⟨(R u79 Z335 79),(R u21 Z1456 21),Z2382,Z3428⟩,⟨(R (R u76 Z613 76) u108 108),Z1732,Z2610,Z3900⟩,⟨Z936,(R u101 Z1934 101),Z2852,Z4045⟩⟩,⟨⟨(R u65 Z63 65),(R Z1203 u32 32),(R Z2219 u108 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z414 1),Z1530,Z2416,Z3525⟩,⟨(R (R u14 Z694 14) u142 142),(R Z1788 u36 36),(R u60 (R u56 Z2652 56) 60),Z3984⟩,⟨Z982,(R u37 Z1973 37),(R u57 Z2923 57),(R Z4066 u32 32)⟩⟩,⟨⟨(R u1 Z104 1),Z1282,(R u101 Z2320 101),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u14 Z477 14),Z1586,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3645⟩,⟨(R u79 Z812 79),(R (R u100 Z1866 100) u108 108),(R u37 (R u21 Z2720 21) 37),Z4004⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u56 Z2031 56),(R u121 Z2940 121),Z4087⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1365 u28 28) u155 155),Z2346,Z3318⟩,⟨(R u79 (R u76 Z539 76) 79),Z1648,Z2541,Z3767⟩,⟨Z894,(R u101 Z1894 101),Z2797,Z4026⟩,⟨(R u21 Z1085 21),(R u121 Z2093 121),(R u57 Z3011 57),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1168 85),Z2170,(R u121 Z3137 121)⟩,⟨(R Z349 u69 69),(R u85 Z1481 85),Z2388,Z3489⟩,⟨(R u79 Z660 79),(R u100 Z1750 100),(R Z2619 u179 179),Z3904⟩,⟨Z945,(R u101 Z1939 101),(R u56 Z2860 56),Z4051⟩⟩,⟨⟨(R u65 Z67 65),(R Z1230 u120 120),Z2276,Z3206⟩,⟨(R u65 Z437 65),Z1541,(R u79 Z2421 79),Z3608⟩,⟨(R u79 Z771 79),(R u100 Z1799 100),(R u56 Z2660 56),(R Z3988 u32 32)⟩,⟨Z990,(R u101 Z1988 101),(R u57 Z2927 57),(R Z4071 u32 32)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2330,Z3259⟩,⟨(R u76 Z489 76),(R u79 Z1591 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3661⟩,⟨(R u76 Z822 76),(R (R u100 Z1870 100) u108 108),(R u101 (R u85 Z2746 85) 101),Z4013⟩,⟨(R u85 Z1065 85),Z2046,(R u121 Z2945 121),Z4092⟩⟩,⟨⟨(R u100 Z180 100),(R u92 Z1421 92),Z2356,Z3323⟩,⟨(R u79 (R u76 Z545 76) 79),Z1656,(R (R Z2562 u58 58) u178 178),Z3816⟩,⟨Z899,(R u101 Z1901 101),Z2806,Z4032⟩,⟨(R u85 Z1107 85),(R u121 Z2106 121),(R u57 Z3015 57),Z4125⟩⟩⟩,⟨⟨⟨⟨Z35,Z4158,Z35,Z35⟩,Z1180,(R (R Z2192 u44 44) u171 171),Z3158⟩,⟨(R Z377 u136 136),(R u14 Z1506 14),(R Z2406 u15 15),Z3501⟩,⟨(R u14 Z677 14),(R u100 Z1754 100),Z2643,Z3909⟩,⟨Z959,Z1958,(R u56 Z2875 56),Z4056⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1242 57),(R u37 Z2290 37),Z3210⟩,⟨(R u65 Z449 65),Z1553,(R u79 Z2427 79),Z3612⟩,⟨(R u79 Z775 79),Z1810,Z2677,Z3995⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1998 101),(R u121 Z2931 121),(R Z4077 u32 32)⟩⟩,⟨⟨(R u65 Z129 65),Z1339,(R u14 Z2336 14),Z3263⟩,⟨(R u76 Z501 76),Z1597,(R Z2484 u108 108),Z3668⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1879 37),(R u56 Z2766 56),Z4017⟩,⟨(R u85 Z1073 85),(R u100 Z2055 100),(R u121 Z2980 121),Z4100⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u92 (R u76 Z1428 76) 92),Z2367,Z3328⟩,⟨Z554,(R u37 (R u1 Z1677 1) 37),Z2588,Z3824⟩,⟨Z908,(R u37 Z1907 37),(R u56 Z2814 56),Z4036⟩,⟨(R u85 Z1111 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3039 121),Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4136,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1133 21),Z2161,(R u57 Z3111 57)⟩,⟨(R u79 Z331 79),Z1447,(R Z2378 u78 78),Z3385⟩,⟨(R u92 (R u76 Z599 76) 92),(R u101 (R u65 Z1704 65) 101),Z2593,Z3868⟩,⟨Z929,(R u37 Z1913 37),Z2849,Z4042⟩⟩,⟨⟨(R u1 Z44 1),Z1194,Z2211,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z405,(R u14 Z1519 14),Z2413,Z3521⟩,⟨(R u14 Z688 14),Z1784,(R u56 Z2648 56),Z3981⟩,⟨Z972,(R u37 Z1970 37),(R u57 Z2919 57),Z4063⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1265 121),(R u101 Z2311 101),Z3231⟩,⟨(R u14 Z466 14),(R u79 Z1582 79),Z2439,Z3641⟩,⟨(R u79 (R u76 Z809 76) 79),(R u100 Z1850 100),(R u37 (R u21 Z2710 21) 37),Z4001⟩,⟨(R u21 Z1044 21),(R u56 Z2019 56),(R u121 Z2937 121),Z4084⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z1362 u28 28) u155 155),Z2343,(R (R Z3315 u120 120) u124 124)⟩,⟨Z532,(R u92 Z1639 92),Z2511,Z3756⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1890 101),Z2771,Z4023⟩,⟨(R u21 Z1080 21),(R u57 Z2074 57),(R u60 (R u57 Z3002 57) 60),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4143,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1159 85),(R Z2167 u108 108),(R u57 Z3124 57)⟩,⟨Z336,(R u21 Z1461 21),Z2383,Z3430⟩,⟨Z618,(R Z1734 u36 36),(R Z2615 u179 179),Z3901⟩,⟨Z941,(R u101 Z1936 101),(R Z2853 u120 120),Z4048⟩⟩,⟨⟨(R u65 Z64 65),Z1216,(R Z2220 u108 108),Z3198⟩,⟨(R u1 Z420 1),Z1533,(R u79 Z2417 79),Z3546⟩,⟨(R (R u14 Z695 14) u142 142),(R u100 Z1796 100),(R u56 Z2654 56),Z3985⟩,⟨Z983,(R u101 Z1985 101),(R u57 Z2924 57),(R Z4068 u32 32)⟩⟩,⟨⟨(R u65 Z115 65),Z1288,(R u101 Z2322 101),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u14 Z478 14),(R u79 Z1587 79),(R (R Z2457 u44 44) u176 176),Z3647⟩,⟨(R u79 Z813 79),(R u100 Z1867 100),(R u101 (R u85 Z2736 85) 101),Z4006⟩,⟨(R u85 Z1060 85),(R Z2033 u36 36),(R u121 Z2941 121),Z4088⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R (R Z1366 u28 28) u155 155),(R u14 Z2347 14),Z3319⟩,⟨(R u76 Z542 76),(R u92 Z1649 92),Z2547,Z3769⟩,⟨Z896,(R u101 Z1895 101),Z2798,Z4027⟩,⟨(R u85 Z1104 85),(R u121 Z2096 121),(R u57 Z3012 57),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4149,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1169 85),Z2183,(R u121 Z3138 121)⟩,⟨Z353,(R u85 Z1487 85),Z2390,Z3491⟩,⟨(R (R Z669 u69 69) u78 78),(R u100 Z1751 100),Z2639,Z3905⟩,⟨Z946,(R u101 Z1940 101),(R u56 Z2862 56),Z4052⟩⟩,⟨⟨(R u65 Z68 65),(R Z1231 u120 120),(R u37 Z2278 37),Z3207⟩,⟨(R u65 Z440 65),Z1544,(R u79 Z2424 79),Z3609⟩,⟨(R u79 Z772 79),(R u100 Z1800 100),(R u60 Z2662 60),Z3990⟩,⟨Z992,(R u101 Z1995 101),(R u57 Z2928 57),(R Z4072 u32 32)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2332,Z3260⟩,⟨Z495,Z1592,Z2475,Z3663⟩,⟨Z823,(R u37 Z1873 37),Z2753,Z4014⟩,⟨(R u85 Z1066 85),(R u100 Z2048 100),(R u121 Z2977 121),Z4093⟩⟩,⟨⟨(R u76 Z181 76),(R u92 (R u76 Z1423 76) 92),Z2358,Z3325⟩,⟨(R u76 Z547 76),Z1659,(R (R Z2563 u58 58) u178 178),Z3817⟩,⟨Z901,(R u101 (R Z1904 u69 69) 101),(R u56 Z2811 56),Z4033⟩,⟨(R u85 Z1108 85),Z2117,(R u121 Z3036 121),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4159,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1182,(R (R Z2193 u44 44) u171 171),Z3167⟩,⟨Z401,Z1507,(R Z2408 u15 15),Z3505⟩,⟨(R u14 Z681 14),Z1755,Z2644,Z3910⟩,⟨Z962,(R u37 Z1959 37),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4057⟩⟩,⟨⟨Z87,(R u57 Z1245 57),(R Z2299 u173 173),Z3211⟩,⟨(R u65 Z450 65),Z1566,(R u79 Z2428 79),Z3613⟩,⟨(R u79 Z776 79),Z1811,(R u100 Z2683 100),Z3996⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1999 101),(R u121 Z2932 121),(R Z4078 u32 32)⟩⟩,⟨⟨(R u65 Z130 65),Z1341,(R u14 Z2339 14),Z3293⟩,⟨Z505,(R u79 Z1598 79),(R Z2486 u108 108),Z3670⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1880 37),(R u56 Z2767 56),Z4018⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2061 u120 120),(R u121 Z2981 121),Z4101⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u92 (R u76 Z1432 76) 92),Z2369,Z3351⟩,⟨(R u79 Z556 79),(R u37 (R u1 Z1678 1) 37),Z2589,Z3825⟩,⟨Z922,(R u37 Z1908 37),(R u56 Z2815 56),Z4037⟩,⟨(R u85 Z1112 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3040 121),Z4132⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
